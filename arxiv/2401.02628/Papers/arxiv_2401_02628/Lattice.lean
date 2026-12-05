module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bochao Chen, Yixian Gao, Zhaosheng Feng,
   Huiying Liu, "Quasi-periodic response solutions of nonlinear plate models with nonlocal
   energy damping", arXiv:2401.02628 (v3), https://arxiv.org/abs/2401.02628. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Hamiltonian.ActionAngle
public import PaperLib.Dynamics.Hamiltonian.Diophantine
public import Mathlib.Analysis.Fourier.AddCircle

import Mathlib.MeasureTheory.Integral.Pi

/-!
# Torus Geometry, Frequency Weights, and Lattice Summability for Nonlocal Plate Models

This module develops the geometric and frequency-lattice infrastructure for quasi-periodically
forced nonlinear plate models on $\mathbb{T}^\nu \times \mathbb{T}^d$ (`arXiv:2401.02628v3`,
Section 2):

- $2\pi$-periodic torus `TwoPiTorus`, Euclidean covering map `toTwoPiTorus`,
  product Haar volume `volume_twoPiTorus_univ`, and closed complex strip
  `beamStrip`.
- Spatial Euclidean lattice norms (`spatialFreqSq`, `spatialFreqNorm`), Japanese
  frequency brackets (`angleBracket`, `spatiotemporalBracket`), the critical
  Sobolev regularity index `beamCriticalOrder`, and Peetre submultiplicative inequalities.
- Exponential and polynomial lattice summability on $\mathbb{Z}^\nu$ and
  $\mathbb{Z}^\nu \times \mathbb{Z}^d$.
- Weighted $\ell^2$ membership and norm-square identities used by `BeamAngleSpace`,
  `BeamSpace`, and `BeamZeroMeanSpace`.

## Main declarations

- `TwoPiTorus`, `toTwoPiTorus`, `volume_twoPiTorus_univ`,
  `beamStrip`
- `spatialFreqSq`, `spatialFreqNorm`, `angleBracket`,
  `spatiotemporalBracket`, `beamCriticalOrder`
- `angleBracket_rpow_two_mul_le`, `spatiotemporalBracket_rpow_two_mul_le_angle`,
  `spatiotemporalBracket_add_rpow_two_mul_le`
- `summable_exp_neg_intL1Norm`, `summable_exp_neg_spatiotemporal`,
  `summable_angleBracket_rpow_neg`, `summable_spatiotemporalBracket_rpow_neg`

## Source correspondence

From `arXiv:2401.02628v3` (`main.tex`):
- Section 2 (lines 198–235): complex horizontal strip $\mathbb{T}^\nu_\rho$ (`beamStrip`),
  Japanese brackets $\langle k \rangle$ (`angleBracket`) and $\langle k, j \rangle$
  (`spatiotemporalBracket`), and critical regularity order
  $s_0 = \lfloor (\nu + d)/2 \rfloor + 1$ (`beamCriticalOrder`).
-/

@[expose] public section

namespace Papers.arxiv_2401_02628

open Dynamics

open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal NNReal Topology

/-! ### Part 1 — Two-pi torus, covering map, Haar volume, and closed complex strip -/

section TorusAndStrip

/-- Positivity fact $0 < 2\pi$ for `AddCircle (2 * Real.pi)`. -/
scoped instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- The $m$-dimensional torus $\mathbb{T}^m = (\mathbb{R} / 2\pi\mathbb{Z})^m$. -/
abbrev TwoPiTorus (m : ℕ) : Type := Fin m → AddCircle (2 * Real.pi)

/-- Covering map $\mathbb{R}^m \to \mathbb{T}^m$ on `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def toTwoPiTorus {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) : TwoPiTorus m :=
  fun i ↦ (x.ofLp i : AddCircle (2 * Real.pi))

lemma toTwoPiTorus_def {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    toTwoPiTorus x = fun i ↦ (x.ofLp i : AddCircle (2 * Real.pi)) := rfl

@[simp, grind =] lemma toTwoPiTorus_apply {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    toTwoPiTorus x i = (x.ofLp i : AddCircle (2 * Real.pi)) := rfl
@[simp] lemma toTwoPiTorus_zero {m : ℕ} :
    toTwoPiTorus (0 : EuclideanSpace ℝ (Fin m)) = 0 := by ext i; simp [toTwoPiTorus]
@[simp] lemma toTwoPiTorus_add {m : ℕ} (x y : EuclideanSpace ℝ (Fin m)) :
    toTwoPiTorus (x + y) = toTwoPiTorus x + toTwoPiTorus y := by ext i; simp [toTwoPiTorus]
@[simp] lemma toTwoPiTorus_neg {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    toTwoPiTorus (-x) = -toTwoPiTorus x := by ext i; simp [toTwoPiTorus]
@[simp] lemma toTwoPiTorus_sub {m : ℕ} (x y : EuclideanSpace ℝ (Fin m)) :
    toTwoPiTorus (x - y) = toTwoPiTorus x - toTwoPiTorus y := by ext i; simp [toTwoPiTorus]

@[simp]
lemma toTwoPiTorus_twoPiLatticeVec {m : ℕ} (k : Fin m → ℤ) :
    toTwoPiTorus (twoPiLatticeVec k) = 0 := by
  ext i
  change (((2 * Real.pi) * (k i : ℝ) : ℝ) : AddCircle (2 * Real.pi)) = 0
  rw [mul_comm (2 * Real.pi) (k i : ℝ), ← zsmul_eq_mul, AddCircle.coe_zsmul,
    AddCircle.coe_period, smul_zero]

/-- `toTwoPiTorus` is invariant under shifts by `Dynamics.twoPiLatticeVec`. -/
lemma toTwoPiTorus_add_twoPiLatticeVec {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) (k : Fin m → ℤ) :
    toTwoPiTorus (x + twoPiLatticeVec k) = toTwoPiTorus x := by
  rw [toTwoPiTorus_add, toTwoPiTorus_twoPiLatticeVec, add_zero]

/-- Continuity of `toTwoPiTorus`. -/
theorem continuous_toTwoPiTorus {m : ℕ} : Continuous (toTwoPiTorus (m := m)) :=
  continuous_pi fun i ↦
    (AddCircle.continuous_mk' (2 * Real.pi)).comp
      ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _))

/-- Surjectivity of `toTwoPiTorus`. -/
theorem surjective_toTwoPiTorus (m : ℕ) : Function.Surjective (toTwoPiTorus (m := m)) := by
  intro φ
  refine ⟨WithLp.toLp 2 (fun i ↦ (AddCircle.equivIco (2 * Real.pi) 0 (φ i) : ℝ)), ?_⟩
  ext i; simp only [toTwoPiTorus_apply]; exact AddCircle.coe_equivIco

/-- The product Haar volume of `TwoPiTorus m` is $(2\pi)^m$. -/
theorem volume_twoPiTorus_univ (m : ℕ) :
    (volume : Measure (TwoPiTorus m)) Set.univ = ENNReal.ofReal ((2 * Real.pi) ^ m) := by
  change (Measure.pi fun _ : Fin m ↦ (volume : Measure (AddCircle (2 * Real.pi)))) Set.univ = _
  rw [Measure.pi_univ]
  simp only [AddCircle.measure_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow Real.two_pi_pos.le m]

@[scoped simp]
theorem measureReal_twoPiTorus_univ (m : ℕ) :
    (volume : Measure (TwoPiTorus m)).real Set.univ = (2 * Real.pi) ^ m := by
  rw [Measure.real, volume_twoPiTorus_univ,
    ENNReal.toReal_ofReal (pow_nonneg Real.two_pi_pos.le m)]

/-- Integral of a constant vector over `TwoPiTorus m`. -/
theorem integral_const_twoPiTorus {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (m : ℕ) (c : E) :
    (∫ _ : TwoPiTorus m, c) = ((2 * Real.pi) ^ m) • c := by
  rw [MeasureTheory.integral_const, measureReal_twoPiTorus_univ]

/-- Closed complex horizontal strip $\{z \in \mathbb{C}^n : \forall i,\, |\mathrm{Im}(z_i)| \le
\rho\}$. -/
def beamStrip (n : ℕ) (ρ : ℝ) : Set (Fin n → ℂ) := {z | ∀ i, |(z i).im| ≤ ρ}

lemma beamStrip_def (n : ℕ) (ρ : ℝ) : beamStrip n ρ = {z | ∀ i, |(z i).im| ≤ ρ} := rfl
@[simp, grind =] lemma mem_beamStrip_iff {n : ℕ} {ρ : ℝ} {z : Fin n → ℂ} :
    z ∈ beamStrip n ρ ↔ ∀ i, |(z i).im| ≤ ρ := Iff.rfl

/-- Monotonicity of `beamStrip` in $\rho$. -/
lemma beamStrip_mono {n : ℕ} {ρ₁ ρ₂ : ℝ} (h : ρ₁ ≤ ρ₂) :
    beamStrip n ρ₁ ⊆ beamStrip n ρ₂ := fun _ hz i ↦ (hz i).trans h

/-- `beamStrip` is closed in `Fin n → ℂ`. -/
theorem isClosed_beamStrip (n : ℕ) (ρ : ℝ) : IsClosed (beamStrip n ρ) := by
  have heq : beamStrip n ρ = ⋂ i : Fin n, {z : Fin n → ℂ | |(z i).im| ≤ ρ} := by ext z; simp
  rw [heq]
  exact isClosed_iInter fun i ↦
    isClosed_le (continuous_abs.comp (Complex.continuous_im.comp (continuous_apply i)))
      continuous_const

end TorusAndStrip

/-! ### Part 2 — Frequency weights, Peetre inequalities, and lattice summability -/

section FrequencyWeights

/-- Squared Euclidean norm $|j|_2^2 = \sum_{i=1}^d j_i^2$ of $j \in \mathbb{Z}^d$. -/
def spatialFreqSq {d : ℕ} (j : Fin d → ℤ) : ℝ := ∑ i : Fin d, (j i : ℝ) ^ 2

lemma spatialFreqSq_def {d : ℕ} (j : Fin d → ℤ) :
    spatialFreqSq j = ∑ i : Fin d, (j i : ℝ) ^ 2 := rfl
@[simp] lemma spatialFreqSq_nonneg {d : ℕ} (j : Fin d → ℤ) : 0 ≤ spatialFreqSq j :=
  Finset.sum_nonneg fun i _ ↦ sq_nonneg (j i : ℝ)
@[simp, grind =] lemma spatialFreqSq_zero {d : ℕ} : spatialFreqSq (0 : Fin d → ℤ) = 0 := by
  simp [spatialFreqSq]
@[simp, grind =] lemma spatialFreqSq_neg {d : ℕ} (j : Fin d → ℤ) :
    spatialFreqSq (-j) = spatialFreqSq j := by simp [spatialFreqSq]
@[simp, grind =] lemma spatialFreqSq_eq_zero_iff {d : ℕ} {j : Fin d → ℤ} :
    spatialFreqSq j = 0 ↔ j = 0 := by
  rw [spatialFreqSq_def, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (j i : ℝ))]
  simp [funext_iff]

/-- Every nonzero spatial frequency satisfies $1 \le |j|_2^2$. -/
lemma one_le_spatialFreqSq_of_ne_zero {d : ℕ} {j : Fin d → ℤ} (hj : j ≠ 0) :
    1 ≤ spatialFreqSq j := by
  obtain ⟨i, hi⟩ : ∃ i : Fin d, j i ≠ 0 := by by_contra h; push Not at h; exact hj (funext h)
  have h1 : (1 : ℝ) ≤ |(j i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
  have hi_sq : (1 : ℝ) ≤ (j i : ℝ) ^ 2 := by nlinarith [sq_abs (j i : ℝ)]
  exact hi_sq.trans (Finset.single_le_sum (fun i' _ ↦ sq_nonneg (j i' : ℝ)) (Finset.mem_univ i))

/-- Euclidean norm $|j|_2 = \sqrt{\sum_{i=1}^d j_i^2}$ of $j \in \mathbb{Z}^d$. -/
noncomputable def spatialFreqNorm {d : ℕ} (j : Fin d → ℤ) : ℝ := Real.sqrt (spatialFreqSq j)

lemma spatialFreqNorm_def {d : ℕ} (j : Fin d → ℤ) :
    spatialFreqNorm j = Real.sqrt (spatialFreqSq j) := rfl

private noncomputable def spatialFreqVec {d : ℕ} (j : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ (j i : ℝ))

private lemma norm_spatialFreqVec {d : ℕ} (j : Fin d → ℤ) :
    ‖spatialFreqVec j‖ = spatialFreqNorm j := by
  rw [EuclideanSpace.norm_eq, spatialFreqNorm_def, spatialFreqSq_def]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [spatialFreqVec]

@[simp, grind =] lemma spatialFreqNorm_zero {d : ℕ} :
    spatialFreqNorm (0 : Fin d → ℤ) = 0 := by simp [spatialFreqNorm]
@[simp, grind =] lemma spatialFreqNorm_neg {d : ℕ} (j : Fin d → ℤ) :
    spatialFreqNorm (-j) = spatialFreqNorm j := by simp [spatialFreqNorm]
@[simp] lemma spatialFreqNorm_nonneg {d : ℕ} (j : Fin d → ℤ) :
    0 ≤ spatialFreqNorm j := Real.sqrt_nonneg _
@[simp] lemma sq_spatialFreqNorm {d : ℕ} (j : Fin d → ℤ) :
    spatialFreqNorm j ^ 2 = spatialFreqSq j := Real.sq_sqrt (spatialFreqSq_nonneg j)
@[simp, grind =] lemma spatialFreqNorm_eq_zero_iff {d : ℕ} {j : Fin d → ℤ} :
    spatialFreqNorm j = 0 ↔ j = 0 := by
  rw [spatialFreqNorm_def, Real.sqrt_eq_zero (spatialFreqSq_nonneg j), spatialFreqSq_eq_zero_iff]

/-- Every nonzero spatial frequency satisfies $1 \le |j|_2$. -/
lemma one_le_spatialFreqNorm_of_ne_zero {d : ℕ} {j : Fin d → ℤ} (hj : j ≠ 0) :
    1 ≤ spatialFreqNorm j := by
  rw [spatialFreqNorm_def, Real.le_sqrt zero_le_one (spatialFreqSq_nonneg j), one_pow]
  exact one_le_spatialFreqSq_of_ne_zero hj

/-- Triangle inequality $|j_1 + j_2|_2 \le |j_1|_2 + |j_2|_2$ for `spatialFreqNorm`. -/
theorem spatialFreqNorm_add_le {d : ℕ} (j₁ j₂ : Fin d → ℤ) :
    spatialFreqNorm (j₁ + j₂) ≤ spatialFreqNorm j₁ + spatialFreqNorm j₂ := by
  have hvec : spatialFreqVec (j₁ + j₂) = spatialFreqVec j₁ + spatialFreqVec j₂ := by
    ext i; simp [spatialFreqVec]
  rw [← norm_spatialFreqVec, ← norm_spatialFreqVec, ← norm_spatialFreqVec, hvec]
  exact norm_add_le _ _

/-- Each coordinate magnitude $|j_i|$ is bounded by $|j|_2$. -/
lemma abs_coord_le_spatialFreqNorm {d : ℕ} (j : Fin d → ℤ) (i : Fin d) :
    |(j i : ℝ)| ≤ spatialFreqNorm j := by
  rw [spatialFreqNorm_def, Real.le_sqrt (abs_nonneg _) (spatialFreqSq_nonneg j), sq_abs]
  exact Finset.single_le_sum (fun i' _ ↦ sq_nonneg (j i' : ℝ)) (Finset.mem_univ i)

/-- Bound $|j|_2 \le |j|_1$ on $\mathbb{Z}^d$. -/
lemma spatialFreqNorm_le_intL1Norm {d : ℕ} (j : Fin d → ℤ) :
    spatialFreqNorm j ≤ (intL1Norm j : ℝ) := by
  rw [spatialFreqNorm_def, Real.sqrt_le_iff]
  refine ⟨Nat.cast_nonneg _, ?_⟩
  rw [cast_intL1Norm, spatialFreqSq_def]
  have hsum : ∑ i : Fin d, (j i : ℝ) ^ 2 = ∑ i : Fin d, |(j i : ℝ)| ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ (sq_abs (j i : ℝ)).symm
  rw [hsum]; exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg (j i : ℝ)

/-- Cauchy-Schwarz bound $|j|_1 \le \sqrt{d}\,|j|_2$ on $\mathbb{Z}^d$. -/
lemma intL1Norm_le_sqrt_mul_spatialFreqNorm {d : ℕ} (j : Fin d → ℤ) :
    (intL1Norm j : ℝ) ≤ Real.sqrt d * spatialFreqNorm j := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin d))
    (fun _ ↦ (1 : ℝ)) (fun i ↦ |(j i : ℝ)|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, sq_abs] at hcs
  rwa [← cast_intL1Norm, ← spatialFreqSq_def, ← spatialFreqNorm_def] at hcs

/-- Japanese bracket $\langle k \rangle = \max\{1, |k|_1\}$ on $\mathbb{Z}^\nu$. -/
def angleBracket {ν : ℕ} (k : Fin ν → ℤ) : ℝ := max 1 (intL1Norm k : ℝ)

lemma angleBracket_def {ν : ℕ} (k : Fin ν → ℤ) : angleBracket k = max 1 (intL1Norm k : ℝ) := rfl
@[simp, grind =] lemma angleBracket_zero {ν : ℕ} : angleBracket (0 : Fin ν → ℤ) = 1 := by
  simp [angleBracket]
@[simp, grind =] lemma angleBracket_neg {ν : ℕ} (k : Fin ν → ℤ) :
    angleBracket (-k) = angleBracket k := by simp [angleBracket]

/-- Lower bound $1 \le \langle k \rangle$. -/
lemma one_le_angleBracket {ν : ℕ} (k : Fin ν → ℤ) : 1 ≤ angleBracket k := le_max_left 1 _

/-- Strict positivity $0 < \langle k \rangle$. -/
lemma angleBracket_pos {ν : ℕ} (k : Fin ν → ℤ) : 0 < angleBracket k :=
  zero_lt_one.trans_le (one_le_angleBracket k)

/-- Bound $|k|_1 \le \langle k \rangle$. -/
lemma intL1Norm_le_angleBracket {ν : ℕ} (k : Fin ν → ℤ) : (intL1Norm k : ℝ) ≤ angleBracket k :=
  le_max_right 1 _

/-- Subadditivity $\langle k_1 + k_2 \rangle \le \langle k_1 \rangle + \langle k_2 \rangle$. -/
lemma angleBracket_add_le {ν : ℕ} (k₁ k₂ : Fin ν → ℤ) :
    angleBracket (k₁ + k₂) ≤ angleBracket k₁ + angleBracket k₂ := by
  refine max_le (by linarith [one_le_angleBracket k₁, one_le_angleBracket k₂]) ?_
  have htri : (intL1Norm (k₁ + k₂) : ℝ) ≤ (intL1Norm k₁ : ℝ) + (intL1Norm k₂ : ℝ) := by
    exact_mod_cast intL1Norm_add_le k₁ k₂
  exact htri.trans (add_le_add (intL1Norm_le_angleBracket k₁) (intL1Norm_le_angleBracket k₂))

/-- Spatiotemporal bracket $\langle k, j \rangle = \max\{1, |k|_1, |j|_2\}$. -/
noncomputable def spatiotemporalBracket {ν d : ℕ} (k : Fin ν → ℤ) (j : Fin d → ℤ) : ℝ :=
  max 1 (max (intL1Norm k : ℝ) (spatialFreqNorm j))

lemma spatiotemporalBracket_def {ν d : ℕ} (k : Fin ν → ℤ) (j : Fin d → ℤ) :
    spatiotemporalBracket k j = max 1 (max (intL1Norm k : ℝ) (spatialFreqNorm j)) := rfl
/-- The spatiotemporal bracket at `(0, 0)` is `1`. -/
@[grind =] lemma spatiotemporalBracket_zero {ν d : ℕ} :
    spatiotemporalBracket (0 : Fin ν → ℤ) (0 : Fin d → ℤ) = 1 := by simp [spatiotemporalBracket]
@[simp, grind =] lemma spatiotemporalBracket_zero_right {ν d : ℕ} (k : Fin ν → ℤ) :
    spatiotemporalBracket k (0 : Fin d → ℤ) = angleBracket k := by
  simp [spatiotemporalBracket, angleBracket]
/-- Joint negation invariance of `spatiotemporalBracket`. -/
@[grind =] lemma spatiotemporalBracket_neg {ν d : ℕ} (k : Fin ν → ℤ) (j : Fin d → ℤ) :
    spatiotemporalBracket (-k) (-j) = spatiotemporalBracket k j := by simp [spatiotemporalBracket]
@[simp] lemma spatiotemporalBracket_neg_left {ν d : ℕ} (k : Fin ν → ℤ) (j : Fin d → ℤ) :
    spatiotemporalBracket (-k) j = spatiotemporalBracket k j := by simp [spatiotemporalBracket]
@[simp] lemma spatiotemporalBracket_neg_right {ν d : ℕ} (k : Fin ν → ℤ) (j : Fin d → ℤ) :
    spatiotemporalBracket k (-j) = spatiotemporalBracket k j := by simp [spatiotemporalBracket]

/-- Lower bound $1 \le \langle k, j \rangle$. -/
lemma one_le_spatiotemporalBracket {ν d : ℕ} (k : Fin ν → ℤ) (j : Fin d → ℤ) :
    1 ≤ spatiotemporalBracket k j := le_max_left 1 _

/-- Strict positivity $0 < \langle k, j \rangle$. -/
lemma spatiotemporalBracket_pos {ν d : ℕ} (k : Fin ν → ℤ) (j : Fin d → ℤ) :
    0 < spatiotemporalBracket k j := zero_lt_one.trans_le (one_le_spatiotemporalBracket k j)

/-- Bound $|k|_1 \le \langle k, j \rangle$. -/
lemma intL1Norm_le_spatiotemporalBracket {ν d : ℕ} (k : Fin ν → ℤ) (j : Fin d → ℤ) :
    (intL1Norm k : ℝ) ≤ spatiotemporalBracket k j := (le_max_left _ _).trans (le_max_right 1 _)

/-- Bound $|j|_2 \le \langle k, j \rangle$. -/
lemma spatialFreqNorm_le_spatiotemporalBracket {ν d : ℕ} (k : Fin ν → ℤ) (j : Fin d → ℤ) :
    spatialFreqNorm j ≤ spatiotemporalBracket k j := (le_max_right _ _).trans (le_max_right 1 _)

/-- Bound $\langle k \rangle \le \langle k, j \rangle$. -/
lemma angleBracket_le_spatiotemporalBracket {ν d : ℕ} (k : Fin ν → ℤ) (j : Fin d → ℤ) :
    angleBracket k ≤ spatiotemporalBracket k j :=
  max_le (one_le_spatiotemporalBracket k j) (intL1Norm_le_spatiotemporalBracket k j)

/-- For $j \ne 0$, $\langle k, j \rangle \le |k|_1 + |j|_2$. -/
lemma spatiotemporalBracket_le_add_of_ne_zero {ν d : ℕ} (k : Fin ν → ℤ) {j : Fin d → ℤ}
    (hj : j ≠ 0) :
    spatiotemporalBracket k j ≤ (intL1Norm k : ℝ) + spatialFreqNorm j := by
  have hj1 : 1 ≤ spatialFreqNorm j := one_le_spatialFreqNorm_of_ne_zero hj
  have hk0 : (0 : ℝ) ≤ intL1Norm k := Nat.cast_nonneg _
  refine max_le (by linarith) (max_le ?_ ?_) <;> linarith

/-- Subadditivity of `spatiotemporalBracket`. -/
lemma spatiotemporalBracket_add_le {ν d : ℕ} (k₁ k₂ : Fin ν → ℤ) (j₁ j₂ : Fin d → ℤ) :
    spatiotemporalBracket (k₁ + k₂) (j₁ + j₂) ≤
      spatiotemporalBracket k₁ j₁ + spatiotemporalBracket k₂ j₂ := by
  refine max_le
    (by linarith [one_le_spatiotemporalBracket k₁ j₁, one_le_spatiotemporalBracket k₂ j₂]) ?_
  refine max_le ?_ ?_
  · have htri : (intL1Norm (k₁ + k₂) : ℝ) ≤ (intL1Norm k₁ : ℝ) + (intL1Norm k₂ : ℝ) := by
      exact_mod_cast intL1Norm_add_le k₁ k₂
    exact htri.trans (add_le_add (intL1Norm_le_spatiotemporalBracket k₁ j₁)
      (intL1Norm_le_spatiotemporalBracket k₂ j₂))
  · exact (spatialFreqNorm_add_le j₁ j₂).trans (add_le_add
      (spatialFreqNorm_le_spatiotemporalBracket k₁ j₁)
      (spatialFreqNorm_le_spatiotemporalBracket k₂ j₂))

/-- Critical Sobolev order $s_0 = \lfloor (\nu + d) / 2 \rfloor + 1$. -/
def beamCriticalOrder (ν d : ℕ) : ℕ := (ν + d) / 2 + 1

lemma beamCriticalOrder_def (ν d : ℕ) : beamCriticalOrder ν d = (ν + d) / 2 + 1 := rfl

/-- Strict supercriticality $(\nu + d) / 2 < s_0$. -/
theorem half_add_lt_beamCriticalOrder (ν d : ℕ) :
    ((ν + d : ℝ) / 2) < (beamCriticalOrder ν d : ℝ) := by
  have hnat : ν + d < 2 * beamCriticalOrder ν d := by rw [beamCriticalOrder_def]; omega
  have hreal : (ν + d : ℝ) < 2 * (beamCriticalOrder ν d : ℝ) := by exact_mod_cast hnat
  linarith

/-- Strict angle supercriticality $\nu / 2 < s_0$. -/
theorem half_nu_lt_beamCriticalOrder (ν d : ℕ) :
    (ν : ℝ) / 2 < (beamCriticalOrder ν d : ℝ) := by
  have hle : (ν : ℝ) / 2 ≤ ((ν + d : ℝ) / 2) := by
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  exact hle.trans_lt (half_add_lt_beamCriticalOrder ν d)

private lemma rpow_le_two_rpow_mul_add_rpow {a b c p : ℝ} (hc0 : 0 ≤ c) (ha0 : 0 ≤ a)
    (hb0 : 0 ≤ b) (hp : 1 ≤ p) (hc : c ≤ a + b) :
    c ^ p ≤ 2 ^ (p - 1) * (a ^ p + b ^ p) := by
  have h1 : c ^ p ≤ (a + b) ^ p := Real.rpow_le_rpow hc0 hc (zero_le_one.trans hp)
  let f : Fin 2 → ℝ := ![a, b]
  have hf : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ f i := fun i _ ↦ by
    fin_cases i <;> assumption
  have h2 := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (Finset.univ : Finset (Fin 2)) hp hf
  simp only [Fin.sum_univ_two, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, f,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h2
  exact h1.trans h2

/-- Peetre inequality on the angle frequency lattice for $s \ge 1/2$:
$\langle k \rangle^{2s} \le 2^{2s - 1} (\langle k - l \rangle^{2s} + \langle l \rangle^{2s})$. -/
theorem angleBracket_rpow_two_mul_le {ν : ℕ} {s : ℝ} (hs : 1 / 2 ≤ s) (k l : Fin ν → ℤ) :
    angleBracket k ^ (2 * s) ≤
      2 ^ (2 * s - 1) * (angleBracket (k - l) ^ (2 * s) + angleBracket l ^ (2 * s)) := by
  have hsub : angleBracket k ≤ angleBracket (k - l) + angleBracket l := by
    simpa [sub_add_cancel] using angleBracket_add_le (k - l) l
  exact rpow_le_two_rpow_mul_add_rpow (angleBracket_pos k).le (angleBracket_pos _).le
    (angleBracket_pos _).le (by linarith) hsub

/-- Mixed angle-spatiotemporal Peetre inequality for $s \ge 1/2$:
$\langle l, j \rangle^{2s} \le
2^{2s - 1} (\langle l - k \rangle^{2s} + \langle k, j \rangle^{2s})$. -/
theorem spatiotemporalBracket_rpow_two_mul_le_angle {ν d : ℕ} {s : ℝ} (hs : 1 / 2 ≤ s)
    (k l : Fin ν → ℤ) (j : Fin d → ℤ) :
    spatiotemporalBracket l j ^ (2 * s) ≤
      2 ^ (2 * s - 1) *
        (angleBracket (l - k) ^ (2 * s) + spatiotemporalBracket k j ^ (2 * s)) := by
  have hsub : spatiotemporalBracket l j ≤ angleBracket (l - k) + spatiotemporalBracket k j := by
    simpa [sub_add_cancel] using spatiotemporalBracket_add_le (l - k) k (0 : Fin d → ℤ) j
  exact rpow_le_two_rpow_mul_add_rpow (spatiotemporalBracket_pos l j).le
    (angleBracket_pos _).le (spatiotemporalBracket_pos k j).le (by linarith) hsub

/-- Spatiotemporal Peetre inequality for $s \ge 1/2$:
$\langle k_1 + k_2, j_1 + j_2 \rangle^{2s} \le
2^{2s - 1} (\langle k_1, j_1 \rangle^{2s} + \langle k_2, j_2 \rangle^{2s})$. -/
theorem spatiotemporalBracket_add_rpow_two_mul_le {ν d : ℕ} {s : ℝ} (hs : 1 / 2 ≤ s)
    (k₁ k₂ : Fin ν → ℤ) (j₁ j₂ : Fin d → ℤ) :
    spatiotemporalBracket (k₁ + k₂) (j₁ + j₂) ^ (2 * s) ≤
      2 ^ (2 * s - 1) *
        (spatiotemporalBracket k₁ j₁ ^ (2 * s) + spatiotemporalBracket k₂ j₂ ^ (2 * s)) :=
  rpow_le_two_rpow_mul_add_rpow (spatiotemporalBracket_pos _ _).le
    (spatiotemporalBracket_pos _ _).le (spatiotemporalBracket_pos _ _).le (by linarith)
    (spatiotemporalBracket_add_le k₁ k₂ j₁ j₂)

private lemma summable_int_pow_natAbs {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun m : ℤ ↦ r ^ m.natAbs :=
  Summable.of_nat_of_neg (by simpa using summable_geometric_of_lt_one hr0 hr1)
    (by simpa using summable_geometric_of_lt_one hr0 hr1)

private lemma summable_pow_intL1Norm :
    ∀ (m : ℕ) {r : ℝ}, 0 ≤ r → r < 1 → Summable fun k : Fin m → ℤ ↦ r ^ intL1Norm k
  | 0, _, _, _ => Summable.of_finite
  | m + 1, r, hr0, hr1 => by
    let e : ℤ × (Fin m → ℤ) ≃ (Fin (m + 1) → ℤ) := Fin.consEquiv (fun _ ↦ ℤ)
    have hprod : Summable fun p : ℤ × (Fin m → ℤ) ↦ r ^ p.1.natAbs * r ^ intL1Norm p.2 :=
      (summable_int_pow_natAbs hr0 hr1).mul_of_nonneg (summable_pow_intL1Norm m hr0 hr1)
        (fun _ ↦ pow_nonneg hr0 _) (fun _ ↦ pow_nonneg hr0 _)
    have heq : (fun k : Fin (m + 1) → ℤ ↦ r ^ intL1Norm k) =
        (fun p : ℤ × (Fin m → ℤ) ↦ r ^ p.1.natAbs * r ^ intL1Norm p.2) ∘ e.symm := by
      ext k; simp only [Function.comp_apply, intL1Norm_def, Fin.sum_univ_succ, pow_add]; rfl
    rw [heq]; exact e.symm.summable_iff.mpr hprod

/-- Exponential lattice summability $\sum_{k \in \mathbb{Z}^\nu} e^{-\rho |k|_1} < \infty$ for
$\rho > 0$. -/
theorem summable_exp_neg_intL1Norm {ν : ℕ} {ρ : ℝ} (hρ : 0 < ρ) :
    Summable fun k : Fin ν → ℤ ↦ Real.exp (-ρ * (intL1Norm k : ℝ)) := by
  have hr0 : 0 ≤ Real.exp (-ρ) := Real.exp_nonneg _
  have hr1 : Real.exp (-ρ) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hρ)
  convert summable_pow_intL1Norm ν hr0 hr1 with k
  rw [← Real.exp_nat_mul, mul_comm]

/-- Exponential spatiotemporal lattice summability
$\sum_{(k,j)} e^{-\rho (|k|_1 + |j|_2)} < \infty$ for $\rho > 0$. -/
theorem summable_exp_neg_spatiotemporal {ν d : ℕ} {ρ : ℝ} (hρ : 0 < ρ) :
    Summable fun p : (Fin ν → ℤ) × (Fin d → ℤ) ↦
      Real.exp (-ρ * ((intL1Norm p.1 : ℝ) + spatialFreqNorm p.2)) := by
  set M : ℝ := max 1 (Real.sqrt d)
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left 1 _)
  have hprod : Summable fun p : (Fin ν → ℤ) × (Fin d → ℤ) ↦
      Real.exp (-ρ * (intL1Norm p.1 : ℝ)) * Real.exp (-(ρ / M) * (intL1Norm p.2 : ℝ)) :=
    (summable_exp_neg_intL1Norm hρ).mul_of_nonneg (summable_exp_neg_intL1Norm (div_pos hρ hM))
      (fun _ ↦ Real.exp_nonneg _) (fun _ ↦ Real.exp_nonneg _)
  refine Summable.of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) (fun p ↦ ?_) hprod
  rw [mul_add, Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _)
  have hcs : (intL1Norm p.2 : ℝ) ≤ M * spatialFreqNorm p.2 :=
    (intL1Norm_le_sqrt_mul_spatialFreqNorm p.2).trans
      (mul_le_mul_of_nonneg_right (le_max_right 1 _) (spatialFreqNorm_nonneg p.2))
  have hdiv : (intL1Norm p.2 : ℝ) / M ≤ spatialFreqNorm p.2 := (div_le_iff₀' hM).mpr hcs
  have hmul := mul_le_mul_of_nonneg_left hdiv hρ.le
  linarith [show ρ * ((intL1Norm p.2 : ℝ) / M) = (ρ / M) * (intL1Norm p.2 : ℝ) by ring]

private def dyadicBox (m : ℕ) : ℕ → Finset (Fin m → ℤ)
  | 0 => {0}
  | r + 1 => Fintype.piFinset fun _ : Fin m ↦ Finset.Icc (-((2 ^ r : ℕ) : ℤ)) ((2 ^ r : ℕ) : ℤ)

private lemma dyadicBox_mono (m : ℕ) {a b : ℕ} (hab : a ≤ b) :
    dyadicBox m a ⊆ dyadicBox m b := by
  induction hab with
  | refl => exact Finset.Subset.refl _
  | @step b _ ih =>
    refine ih.trans ?_
    cases b with
    | zero => intro k hk; rw [dyadicBox, Finset.mem_singleton] at hk; subst hk; simp [dyadicBox]
    | succ r =>
      intro k hk; simp only [dyadicBox, Fintype.mem_piFinset, Finset.mem_Icc] at hk ⊢; intro i
      have hpow : ((2 ^ r : ℕ) : ℤ) ≤ ((2 ^ (r + 1) : ℕ) : ℤ) := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ r)
      exact ⟨by linarith [(hk i).1], by linarith [(hk i).2]⟩

private lemma card_dyadicBox_succ_le (m r : ℕ) :
    ((dyadicBox m (r + 1)).card : ℝ) ≤ (3 : ℝ) ^ m * ((2 : ℝ) ^ m) ^ r := by
  rw [dyadicBox, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Int.card_Icc]
  have hcard : (((2 ^ r : ℕ) : ℤ) + 1 - -((2 ^ r : ℕ) : ℤ)).toNat ≤ 3 * 2 ^ r := by
    have hpow : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide); omega
  have hpow_le :
      ((((((2 ^ r : ℕ) : ℤ) + 1 - -((2 ^ r : ℕ) : ℤ)).toNat) ^ m : ℕ) : ℝ) ≤
        ((3 * 2 ^ r : ℕ) ^ m : ℝ) := by exact_mod_cast Nat.pow_le_pow_left hcard m
  calc ((((((2 ^ r : ℕ) : ℤ) + 1 - -((2 ^ r : ℕ) : ℤ)).toNat) ^ m : ℕ) : ℝ)
      ≤ ((3 * 2 ^ r : ℕ) ^ m : ℝ) := hpow_le
    _ = (3 : ℝ) ^ m * ((2 : ℝ) ^ m) ^ r := by push_cast; rw [mul_pow, pow_right_comm]

private lemma half_two_pow_le_angleBracket_of_notMem_dyadicBox {m r : ℕ} {k : Fin m → ℤ}
    (hk : k ∉ dyadicBox m r) : (2 : ℝ) ^ r / 2 ≤ angleBracket k := by
  cases r with
  | zero => calc (2 : ℝ) ^ 0 / 2 = 1 / 2 := by norm_num
    _ ≤ 1 := by norm_num
    _ ≤ angleBracket k := one_le_angleBracket k
  | succ r =>
    simp only [dyadicBox, Fintype.mem_piFinset, Finset.mem_Icc, not_forall] at hk
    obtain ⟨i, hi⟩ := hk
    have habs : 2 ^ r < (k i).natAbs := by omega
    have hl1 : 2 ^ r ≤ intL1Norm k :=
      habs.le.trans (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (k j).natAbs) (Finset.mem_univ i))
    have hreal : ((2 : ℝ) ^ r) ≤ (intL1Norm k : ℝ) := by exact_mod_cast hl1
    calc (2 : ℝ) ^ (r + 1) / 2 = (2 : ℝ) ^ r := by ring
      _ ≤ (intL1Norm k : ℝ) := hreal
      _ ≤ angleBracket k := intL1Norm_le_angleBracket k

/-- Polynomial lattice summability $\sum_{k \in \mathbb{Z}^\nu} \langle k \rangle^{-2s} < \infty$
for $s > \nu / 2$. -/
theorem summable_angleBracket_rpow_neg {ν : ℕ} {s : ℝ} (hs : (ν : ℝ) / 2 < s) :
    Summable fun k : Fin ν → ℤ ↦ angleBracket k ^ (-(2 * s)) := by
  classical
  set p : ℝ := 2 * s
  have hp : (ν : ℝ) < p := by linarith
  have hp0 : 0 < p := (Nat.cast_nonneg ν).trans_lt hp
  set q : ℝ := (2 : ℝ) ^ ((ν : ℝ) - p)
  have hq0 : 0 ≤ q := Real.rpow_nonneg zero_le_two _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.mpr hp)
  have hgeom : Summable fun r : ℕ ↦ q ^ r := summable_geometric_of_lt_one hq0 hq1
  set C : ℝ := 1 + (3 : ℝ) ^ ν * (2 : ℝ) ^ p * ∑' r : ℕ, q ^ r
  refine summable_of_sum_le (c := C) (fun k ↦ Real.rpow_nonneg (angleBracket_pos k).le _)
    fun u ↦ ?_
  set R : ℕ := u.sup intL1Norm
  have hu_sub : u ⊆ dyadicBox ν (R + 1) := by
    intro k hk; simp only [dyadicBox, Fintype.mem_piFinset, Finset.mem_Icc]; intro i
    have hi1 : (k i).natAbs ≤ intL1Norm k :=
      Finset.single_le_sum (fun j _ ↦ Nat.zero_le (k j).natAbs) (Finset.mem_univ i)
    have hbound : (k i).natAbs ≤ 2 ^ R :=
      (hi1.trans (Finset.le_sup (f := intL1Norm) hk)).trans (Nat.le_of_lt Nat.lt_two_pow_self)
    omega
  have hmono : ∀ ⦃a b : ℕ⦄, a ≤ b → dyadicBox ν a ⊆ dyadicBox ν b :=
    fun _ _ h ↦ dyadicBox_mono ν h
  have hsplit : ∑ k ∈ dyadicBox ν (R + 1), angleBracket k ^ (-p) =
      ∑ k ∈ dyadicBox ν 0, angleBracket k ^ (-p) +
        ∑ r ∈ Finset.range (R + 1),
          ∑ k ∈ dyadicBox ν (r + 1) \ dyadicBox ν r, angleBracket k ^ (-p) := by
    have hstep : ∀ n : ℕ, ∑ k ∈ dyadicBox ν n, angleBracket k ^ (-p) =
        ∑ k ∈ dyadicBox ν 0, angleBracket k ^ (-p) +
          ∑ r ∈ Finset.range n,
            ∑ k ∈ dyadicBox ν (r + 1) \ dyadicBox ν r, angleBracket k ^ (-p) := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ← add_assoc, ← ih,
          ← Finset.sum_sdiff (hmono (Nat.le_succ n)), add_comm]
    exact hstep (R + 1)
  calc ∑ k ∈ u, angleBracket k ^ (-p)
      ≤ ∑ k ∈ dyadicBox ν (R + 1), angleBracket k ^ (-p) :=
        Finset.sum_le_sum_of_subset_of_nonneg hu_sub
          fun k _ _ ↦ Real.rpow_nonneg (angleBracket_pos k).le _
    _ = ∑ k ∈ dyadicBox ν 0, angleBracket k ^ (-p) +
          ∑ r ∈ Finset.range (R + 1),
            ∑ k ∈ dyadicBox ν (r + 1) \ dyadicBox ν r, angleBracket k ^ (-p) := hsplit
    _ ≤ 1 + ∑ r ∈ Finset.range (R + 1), (3 : ℝ) ^ ν * (2 : ℝ) ^ p * q ^ r := by
        have h0 : ∑ k ∈ dyadicBox ν 0, angleBracket k ^ (-p) = 1 := by simp [dyadicBox]
        rw [h0]
        gcongr with r _
        have hterm : ∀ k ∈ dyadicBox ν (r + 1) \ dyadicBox ν r,
            angleBracket k ^ (-p) ≤ (2 : ℝ) ^ p * ((2 : ℝ) ^ (-p)) ^ r := by
          intro k hk
          have hlb := half_two_pow_le_angleBracket_of_notMem_dyadicBox (Finset.mem_sdiff.mp hk).2
          have hrp := Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < (2 : ℝ) ^ r / 2)
            hlb (neg_nonpos.mpr hp0.le)
          calc angleBracket k ^ (-p) ≤ ((2 : ℝ) ^ r / 2) ^ (-p) := hrp
            _ = (2 : ℝ) ^ p * ((2 : ℝ) ^ (-p)) ^ r := by
              rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
                Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv,
                ← Real.rpow_natCast (2 : ℝ) r, ← Real.rpow_mul zero_le_two,
                mul_comm (r : ℝ) (-p), Real.rpow_mul zero_le_two, Real.rpow_natCast, mul_comm]
              simp [Real.rpow_neg zero_le_two]
        calc ∑ k ∈ dyadicBox ν (r + 1) \ dyadicBox ν r, angleBracket k ^ (-p)
            ≤ ∑ _k ∈ dyadicBox ν (r + 1) \ dyadicBox ν r,
                (2 : ℝ) ^ p * ((2 : ℝ) ^ (-p)) ^ r := Finset.sum_le_sum hterm
          _ = ((dyadicBox ν (r + 1) \ dyadicBox ν r).card : ℝ) *
                ((2 : ℝ) ^ p * ((2 : ℝ) ^ (-p)) ^ r) := by simp
          _ ≤ ((dyadicBox ν (r + 1)).card : ℝ) * ((2 : ℝ) ^ p * ((2 : ℝ) ^ (-p)) ^ r) := by
              gcongr; exact Finset.sdiff_subset
          _ ≤ ((3 : ℝ) ^ ν * ((2 : ℝ) ^ ν) ^ r) * ((2 : ℝ) ^ p * ((2 : ℝ) ^ (-p)) ^ r) := by
              gcongr; exact card_dyadicBox_succ_le ν r
          _ = (3 : ℝ) ^ ν * (2 : ℝ) ^ p * q ^ r := by
              have hqr : (((2 : ℝ) ^ ν) ^ r) * (((2 : ℝ) ^ (-p)) ^ r) = q ^ r := by
                rw [← mul_pow, ← Real.rpow_natCast (2 : ℝ) ν, ← Real.rpow_add two_pos,
                  ← sub_eq_add_neg]
              calc ((3 : ℝ) ^ ν * ((2 : ℝ) ^ ν) ^ r) * ((2 : ℝ) ^ p * ((2 : ℝ) ^ (-p)) ^ r)
                  = (3 : ℝ) ^ ν * (2 : ℝ) ^ p *
                      ((((2 : ℝ) ^ ν) ^ r) * (((2 : ℝ) ^ (-p)) ^ r)) := by ring
                _ = (3 : ℝ) ^ ν * (2 : ℝ) ^ p * q ^ r := by rw [hqr]
    _ ≤ C := by
        rw [← Finset.mul_sum]
        refine add_le_add_right ?_ 1
        exact mul_le_mul_of_nonneg_left
          (Summable.sum_le_tsum _ (fun r _ ↦ pow_nonneg hq0 r) hgeom) (by positivity)

/-- Polynomial spatiotemporal lattice summability
$\sum_{(k,j)} \langle k, j \rangle^{-2s} < \infty$ for $s > (\nu + d) / 2$. -/
theorem summable_spatiotemporalBracket_rpow_neg {ν d : ℕ} {s : ℝ}
    (hs : ((ν + d : ℝ) / 2) < s) :
    Summable fun p : (Fin ν → ℤ) × (Fin d → ℤ) ↦
      spatiotemporalBracket p.1 p.2 ^ (-(2 * s)) := by
  have hs_pos : 0 < 2 * s := by
    have h0 : (0 : ℝ) ≤ (ν + d : ℝ) / 2 := by positivity
    linarith
  have hs_sum : ((ν + d : ℕ) : ℝ) / 2 < s := by simpa [Nat.cast_add] using hs
  let e : (Fin ν → ℤ) × (Fin d → ℤ) ≃ (Fin (ν + d) → ℤ) :=
    (Equiv.sumArrowEquivProdArrow (Fin ν) (Fin d) ℤ).symm.trans
      (Equiv.arrowCongr finSumFinEquiv (Equiv.refl ℤ))
  have hdom : Summable fun p : (Fin ν → ℤ) × (Fin d → ℤ) ↦ angleBracket (e p) ^ (-(2 * s)) :=
    e.summable_iff.mpr (summable_angleBracket_rpow_neg hs_sum)
  set K : ℝ := 1 + max 1 (Real.sqrt d)
  have hK : 0 < K := by positivity
  refine Summable.of_nonneg_of_le
    (fun p ↦ Real.rpow_nonneg (spatiotemporalBracket_pos p.1 p.2).le _)
    (fun p ↦ ?_) (hdom.mul_left (K ^ (2 * s)))
  have hl1_eq : intL1Norm (e p) = intL1Norm p.1 + intL1Norm p.2 := by
    have hcomp : intL1Norm ((e p) ∘ finSumFinEquiv) = intL1Norm (e p) :=
      intL1Norm_comp_equiv finSumFinEquiv (e p)
    rw [← hcomp, intL1Norm_def, Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [e, Equiv.sumArrowEquivProdArrow]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [e, Equiv.sumArrowEquivProdArrow]
  have hab_le : angleBracket (e p) ≤ K * spatiotemporalBracket p.1 p.2 := by
    refine max_le ?_ ?_
    · have h1 : (1 : ℝ) ≤ K := by
        have : (0 : ℝ) ≤ max 1 (Real.sqrt d) := le_trans zero_le_one (le_max_left 1 _)
        linarith
      nlinarith [one_le_spatiotemporalBracket p.1 p.2]
    · rw [hl1_eq, Nat.cast_add]
      have hk := intL1Norm_le_spatiotemporalBracket p.1 p.2
      have hj : (intL1Norm p.2 : ℝ) ≤ max 1 (Real.sqrt d) * spatiotemporalBracket p.1 p.2 :=
        (intL1Norm_le_sqrt_mul_spatialFreqNorm p.2).trans (mul_le_mul (le_max_right 1 _)
          (spatialFreqNorm_le_spatiotemporalBracket p.1 p.2) (spatialFreqNorm_nonneg p.2)
          (zero_le_one.trans (le_max_left 1 _)))
      linarith
  have hrp := Real.rpow_le_rpow_of_nonpos (div_pos (angleBracket_pos _) hK)
    ((div_le_iff₀' hK).mpr hab_le) (neg_nonpos.mpr hs_pos.le)
  calc spatiotemporalBracket p.1 p.2 ^ (-(2 * s)) ≤ (angleBracket (e p) / K) ^ (-(2 * s)) := hrp
    _ = K ^ (2 * s) * angleBracket (e p) ^ (-(2 * s)) := by
      rw [div_eq_mul_inv, Real.mul_rpow (angleBracket_pos _).le (inv_nonneg.mpr hK.le),
        Real.inv_rpow hK.le, Real.rpow_neg hK.le, inv_inv, mul_comm]

end FrequencyWeights

/-! ### Part 3 — Weighted $\ell^2$ and torus Fourier helpers -/

section WeightedL2Helpers

/-- Angle exponential-Sobolev weight $e^{\rho |k|_1} \langle k \rangle^s$. -/
noncomputable abbrev angleWeight {ν : ℕ} (ρ s : ℝ) (k : Fin ν → ℤ) : ℝ :=
  Real.exp (ρ * (intL1Norm k : ℝ)) * angleBracket k ^ s

/-- Spatiotemporal exponential-Sobolev weight
$e^{\rho (|k|_1 + |j|_2)} \langle k, j \rangle^s$. -/
noncomputable abbrev spaceWeight {ν d : ℕ} (ρ s : ℝ) (p : (Fin ν → ℤ) × (Fin d → ℤ)) : ℝ :=
  Real.exp (ρ * ((intL1Norm p.1 : ℝ) + spatialFreqNorm p.2)) * spatiotemporalBracket p.1 p.2 ^ s

lemma angleWeight_def {ν : ℕ} (ρ s : ℝ) (k : Fin ν → ℤ) :
    angleWeight ρ s k = Real.exp (ρ * (intL1Norm k : ℝ)) * angleBracket k ^ s := rfl

lemma spaceWeight_def {ν d : ℕ} (ρ s : ℝ) (p : (Fin ν → ℤ) × (Fin d → ℤ)) :
    spaceWeight ρ s p =
      Real.exp (ρ * ((intL1Norm p.1 : ℝ) + spatialFreqNorm p.2)) *
        spatiotemporalBracket p.1 p.2 ^ s := rfl

lemma spaceWeight_zero_right {ν d : ℕ} (ρ s : ℝ) (k : Fin ν → ℤ) :
    spaceWeight ρ s (k, (0 : Fin d → ℤ)) = angleWeight ρ s k := by
  simp [spaceWeight, angleWeight]

lemma angleWeight_sq {ν : ℕ} (ρ s : ℝ) (k : Fin ν → ℤ) :
    angleWeight ρ s k ^ 2 =
      Real.exp (2 * ρ * (intL1Norm k : ℝ)) * angleBracket k ^ (2 * s) := by
  rw [angleWeight_def, mul_pow, ← Real.exp_nat_mul,
    ← Real.rpow_natCast (angleBracket k ^ s) 2, ← Real.rpow_mul (angleBracket_pos k).le]
  push_cast
  rw [← mul_assoc 2 ρ, mul_comm s 2]

lemma spaceWeight_sq {ν d : ℕ} (ρ s : ℝ) (p : (Fin ν → ℤ) × (Fin d → ℤ)) :
    spaceWeight ρ s p ^ 2 =
      Real.exp (2 * ρ * ((intL1Norm p.1 : ℝ) + spatialFreqNorm p.2)) *
        spatiotemporalBracket p.1 p.2 ^ (2 * s) := by
  rw [spaceWeight_def, mul_pow, ← Real.exp_nat_mul,
    ← Real.rpow_natCast (spatiotemporalBracket p.1 p.2 ^ s) 2,
    ← Real.rpow_mul (spatiotemporalBracket_pos p.1 p.2).le]
  push_cast
  rw [← mul_assoc 2 ρ, mul_comm s 2]

lemma angleBracket_rpow_le_angleWeight {ν : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (s : ℝ) (k : Fin ν → ℤ) :
    angleBracket k ^ s ≤ angleWeight ρ s k := by
  have hexp : 1 ≤ Real.exp (ρ * (intL1Norm k : ℝ)) :=
    Real.one_le_exp (mul_nonneg hρ (Nat.cast_nonneg _))
  simpa [angleWeight_def] using
    mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg (angleBracket_pos k).le s)

lemma exp_le_angleWeight {ν : ℕ} (ρ : ℝ) {s : ℝ} (hs : 0 ≤ s) (k : Fin ν → ℤ) :
    Real.exp (ρ * (intL1Norm k : ℝ)) ≤ angleWeight ρ s k := by
  have hbr : 1 ≤ angleBracket k ^ s := Real.one_le_rpow (one_le_angleBracket k) hs
  simpa [angleWeight_def] using mul_le_mul_of_nonneg_left hbr (Real.exp_nonneg _)

lemma spatiotemporalBracket_rpow_le_spaceWeight {ν d : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (s : ℝ)
    (p : (Fin ν → ℤ) × (Fin d → ℤ)) :
    spatiotemporalBracket p.1 p.2 ^ s ≤ spaceWeight ρ s p := by
  have hexp : 1 ≤ Real.exp (ρ * ((intL1Norm p.1 : ℝ) + spatialFreqNorm p.2)) :=
    Real.one_le_exp (mul_nonneg hρ (add_nonneg (Nat.cast_nonneg _) (spatialFreqNorm_nonneg _)))
  simpa [spaceWeight_def] using
    mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg (spatiotemporalBracket_pos p.1 p.2).le s)

lemma exp_le_spaceWeight {ν d : ℕ} (ρ : ℝ) {s : ℝ} (hs : 0 ≤ s)
    (p : (Fin ν → ℤ) × (Fin d → ℤ)) :
    Real.exp (ρ * ((intL1Norm p.1 : ℝ) + spatialFreqNorm p.2)) ≤ spaceWeight ρ s p := by
  have hbr : 1 ≤ spatiotemporalBracket p.1 p.2 ^ s :=
    Real.one_le_rpow (one_le_spatiotemporalBracket p.1 p.2) hs
  simpa [spaceWeight_def] using mul_le_mul_of_nonneg_left hbr (Real.exp_nonneg _)

lemma spaceWeight_add_le_exp_mul_rpow {ν d : ℕ} {ρ s ρ_add s_add N : ℝ}
    (hρ : 0 ≤ ρ_add) (hs : 0 ≤ s_add) {k : Fin ν → ℤ} {j : Fin d → ℤ}
    (hbr : spatiotemporalBracket k j ≤ N) :
    spaceWeight (ρ + ρ_add) (s + s_add) (k, j) ≤
      (Real.exp (2 * ρ_add * N) * N ^ s_add) * spaceWeight ρ s (k, j) := by
  have hsum_le : (intL1Norm k : ℝ) + spatialFreqNorm j ≤ 2 * N := by
    have hk := (intL1Norm_le_spatiotemporalBracket k j).trans hbr
    have hj := (spatialFreqNorm_le_spatiotemporalBracket k j).trans hbr
    linarith
  have hexp : Real.exp ((ρ + ρ_add) * ((intL1Norm k : ℝ) + spatialFreqNorm j)) ≤
      Real.exp (2 * ρ_add * N) *
        Real.exp (ρ * ((intL1Norm k : ℝ) + spatialFreqNorm j)) := by
    rw [add_mul, add_comm, Real.exp_add]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left hsum_le hρ; linarith
  have hrpow : spatiotemporalBracket k j ^ (s + s_add) ≤
      N ^ s_add * spatiotemporalBracket k j ^ s := by
    rw [add_comm, Real.rpow_add (spatiotemporalBracket_pos k j)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (spatiotemporalBracket_pos k j).le hbr hs)
      (Real.rpow_nonneg (spatiotemporalBracket_pos k j).le s)
  calc spaceWeight (ρ + ρ_add) (s + s_add) (k, j)
      ≤ (Real.exp (2 * ρ_add * N) * Real.exp (ρ * ((intL1Norm k : ℝ) + spatialFreqNorm j))) *
          (N ^ s_add * spatiotemporalBracket k j ^ s) :=
        mul_le_mul hexp hrpow
          (Real.rpow_nonneg (spatiotemporalBracket_pos k j).le _) (by positivity)
    _ = (Real.exp (2 * ρ_add * N) * N ^ s_add) * spaceWeight ρ s (k, j) := by
        rw [spaceWeight_def]; ring

lemma spaceWeight_tail_le_exp_mul {ν d : ℕ} {ρ ρ' s N : ℝ} (hρ : ρ' ≤ ρ)
    {k : Fin ν → ℤ} {j : Fin d → ℤ} (hj : j ≠ 0) (hlt : N < spatiotemporalBracket k j) :
    spaceWeight ρ' s (k, j) ≤ Real.exp (-(ρ - ρ') * N) * spaceWeight ρ s (k, j) := by
  have hN_lt : N < (intL1Norm k : ℝ) + spatialFreqNorm j :=
    hlt.trans_le (spatiotemporalBracket_le_add_of_ne_zero k hj)
  have hexp : Real.exp (ρ' * ((intL1Norm k : ℝ) + spatialFreqNorm j)) ≤
      Real.exp (-(ρ - ρ') * N) * Real.exp (ρ * ((intL1Norm k : ℝ) + spatialFreqNorm j)) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hmul := mul_le_mul_of_nonneg_left hN_lt.le (sub_nonneg.mpr hρ); linarith
  rw [spaceWeight_def, spaceWeight_def, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hexp
    (Real.rpow_nonneg (spatiotemporalBracket_pos k j).le s)

lemma angleWeight_pos {ν : ℕ} (ρ s : ℝ) (k : Fin ν → ℤ) : 0 < angleWeight ρ s k :=
  mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (angleBracket_pos k) s)

lemma angleWeight_neg {ν : ℕ} (ρ s : ℝ) (k : Fin ν → ℤ) :
    angleWeight ρ s (-k) = angleWeight ρ s k := by simp [angleWeight]

lemma spaceWeight_pos {ν d : ℕ} (ρ s : ℝ) (p : (Fin ν → ℤ) × (Fin d → ℤ)) :
    0 < spaceWeight ρ s p :=
  mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (spatiotemporalBracket_pos p.1 p.2) s)

lemma spaceWeight_neg {ν d : ℕ} (ρ s : ℝ) (p : (Fin ν → ℤ) × (Fin d → ℤ)) :
    spaceWeight ρ s (-p) = spaceWeight ρ s p := by
  change Real.exp (ρ * ((intL1Norm (-p.1) : ℝ) + spatialFreqNorm (-p.2))) *
    spatiotemporalBracket (-p.1) (-p.2) ^ s = _
  simp [spaceWeight]

lemma angleWeight_mono {ν : ℕ} {ρ ρ' s s' : ℝ} (hρ : ρ' ≤ ρ) (hs : s' ≤ s)
    (k : Fin ν → ℤ) : angleWeight ρ' s' k ≤ angleWeight ρ s k :=
  mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hρ (Nat.cast_nonneg _)))
    (Real.rpow_le_rpow_of_exponent_le (one_le_angleBracket k) hs)
    (Real.rpow_nonneg (angleBracket_pos k).le _) (Real.exp_nonneg _)

lemma spaceWeight_mono {ν d : ℕ} {ρ ρ' s s' : ℝ} (hρ : ρ' ≤ ρ) (hs : s' ≤ s)
    (p : (Fin ν → ℤ) × (Fin d → ℤ)) : spaceWeight ρ' s' p ≤ spaceWeight ρ s p :=
  mul_le_mul
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hρ
      (add_nonneg (Nat.cast_nonneg _) (spatialFreqNorm_nonneg p.2))))
    (Real.rpow_le_rpow_of_exponent_le (one_le_spatiotemporalBracket p.1 p.2) hs)
    (Real.rpow_nonneg (spatiotemporalBracket_pos p.1 p.2).le _) (Real.exp_nonneg _)

lemma memℓp_weighted_add {ι : Type*} {w : ι → ℝ} {c₁ c₂ : ι → ℂ}
    (h₁ : Memℓp (fun i ↦ c₁ i * (w i : ℂ)) 2) (h₂ : Memℓp (fun i ↦ c₂ i * (w i : ℂ)) 2) :
    Memℓp (fun i ↦ (c₁ i + c₂ i) * (w i : ℂ)) 2 := by
  convert h₁.add h₂ using 1; ext i; exact add_mul (c₁ i) (c₂ i) (w i : ℂ)

lemma memℓp_weighted_neg {ι : Type*} {w : ι → ℝ} {c : ι → ℂ}
    (h : Memℓp (fun i ↦ c i * (w i : ℂ)) 2) : Memℓp (fun i ↦ -c i * (w i : ℂ)) 2 := by
  convert h.neg using 1; ext i; exact neg_mul (c i) (w i : ℂ)

lemma memℓp_weighted_sub {ι : Type*} {w : ι → ℝ} {c₁ c₂ : ι → ℂ}
    (h₁ : Memℓp (fun i ↦ c₁ i * (w i : ℂ)) 2) (h₂ : Memℓp (fun i ↦ c₂ i * (w i : ℂ)) 2) :
    Memℓp (fun i ↦ (c₁ i - c₂ i) * (w i : ℂ)) 2 := by
  convert h₁.sub h₂ using 1; ext i; exact sub_mul (c₁ i) (c₂ i) (w i : ℂ)

lemma memℓp_weighted_smul_real {ι : Type*} {w : ι → ℝ} (r : ℝ) {c : ι → ℂ}
    (h : Memℓp (fun i ↦ c i * (w i : ℂ)) 2) : Memℓp (fun i ↦ (r • c i) * (w i : ℂ)) 2 := by
  convert h.const_smul r using 1; ext i; simp [Complex.real_smul, mul_assoc]

lemma isClosed_conjSymm_zeroLocus {ι : Type*} (inv : ι → ι) (Z : Set ι) :
    IsClosed {f : lp (fun _ : ι ↦ ℂ) 2 | (∀ i, f (inv i) = star (f i)) ∧ ∀ i ∈ Z, f i = 0} := by
  have h1 : IsClosed {f : lp (fun _ : ι ↦ ℂ) 2 | ∀ i, f (inv i) = star (f i)} := by
    have heq : {f : lp (fun _ : ι ↦ ℂ) 2 | ∀ i, f (inv i) = star (f i)} =
        ⋂ i : ι, {f | f (inv i) = star (f i)} := by ext f; simp
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_eq (lp.lipschitzWith_one_eval 2 (inv i)).continuous
      (continuous_star.comp (lp.lipschitzWith_one_eval 2 i).continuous)
  have h2 : IsClosed {f : lp (fun _ : ι ↦ ℂ) 2 | ∀ i ∈ Z, f i = 0} := by
    have heq : {f : lp (fun _ : ι ↦ ℂ) 2 | ∀ i ∈ Z, f i = 0} =
        ⋂ i : ι, ⋂ (_ : i ∈ Z), {f | f i = 0} := by ext f; simp
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
      isClosed_eq (lp.lipschitzWith_one_eval 2 i).continuous continuous_const
  exact h1.inter h2

private lemma norm_weighted_rpow_two_gen (z : ℂ) {ρ A B s : ℝ} (hB : 0 < B) :
    ‖z * ((Real.exp (ρ * A) * B ^ s : ℝ) : ℂ)‖ ^ ((2 : ℝ≥0∞).toReal) =
      ‖z‖ ^ 2 * Real.exp (2 * ρ * A) * B ^ (2 * s) := by
  have hw : 0 ≤ Real.exp (ρ * A) * B ^ s :=
    mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg hB.le s)
  rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw,
    mul_pow, mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat,
    ← Real.rpow_natCast (B ^ s) 2, Nat.cast_ofNat, ← Real.rpow_mul hB.le, mul_comm s 2,
    ← mul_assoc 2 ρ A, ← mul_assoc (‖z‖ ^ 2)]

lemma weighted_lp_norm_sq_eq_tsum {ι : Type*} {ρ s : ℝ} {A B : ι → ℝ}
    (hB : ∀ i, 0 < B i) (f : lp (fun _ : ι ↦ ℂ) 2) (c : ι → ℂ)
    (hfc : ∀ i, f i = c i * ((Real.exp (ρ * A i) * B i ^ s : ℝ) : ℂ)) :
    (Summable fun i ↦ ‖c i‖ ^ 2 * Real.exp (2 * ρ * A i) * B i ^ (2 * s)) ∧
      ‖f‖ ^ 2 = ∑' i, ‖c i‖ ^ 2 * Real.exp (2 * ρ * A i) * B i ^ (2 * s) := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hsum_lp := (lp.memℓp f).summable hp
  have hterm : (fun i ↦ ‖f i‖ ^ (2 : ℝ≥0∞).toReal) =
      fun i ↦ ‖c i‖ ^ 2 * Real.exp (2 * ρ * A i) * B i ^ (2 * s) := by
    ext i; rw [hfc i]; exact norm_weighted_rpow_two_gen (c i) (hB i)
  refine ⟨hterm ▸ hsum_lp, ?_⟩
  have hnorm := lp.norm_rpow_eq_tsum hp f
  rw [ENNReal.toReal_ofNat, Real.rpow_two] at hnorm
  rw [hnorm]
  refine tsum_congr fun i ↦ ?_
  have hti := congr_fun hterm i
  simpa [ENNReal.toReal_ofNat] using hti

/-- Continuous Fourier character $e^{\mathrm{i} k \cdot \varphi}$ on `TwoPiTorus m`. -/
noncomputable def torusFourier {m : ℕ} (k : Fin m → ℤ) : C(TwoPiTorus m, ℂ) where
  toFun φ := ∏ i : Fin m, fourier (T := 2 * Real.pi) (k i) (φ i)
  continuous_toFun := continuous_finsetProd Finset.univ fun i _ ↦
    (fourier (T := 2 * Real.pi) (k i)).continuous.comp (continuous_apply i)

lemma torusFourier_def {m : ℕ} (k : Fin m → ℤ) :
    (torusFourier k : TwoPiTorus m → ℂ) =
      fun φ ↦ ∏ i : Fin m, fourier (T := 2 * Real.pi) (k i) (φ i) := rfl

lemma torusFourier_apply {m : ℕ} (k : Fin m → ℤ) (φ : TwoPiTorus m) :
    torusFourier k φ = ∏ i : Fin m, fourier (T := 2 * Real.pi) (k i) (φ i) := rfl

@[simp]
lemma torusFourier_zero {m : ℕ} (φ : TwoPiTorus m) : torusFourier (0 : Fin m → ℤ) φ = 1 := by
  simp [torusFourier]

lemma torusFourier_neg {m : ℕ} (k : Fin m → ℤ) (φ : TwoPiTorus m) :
    torusFourier (-k) φ = star (torusFourier k φ) := by
  simp only [torusFourier, ContinuousMap.coe_mk, Pi.neg_apply, fourier_neg]
  exact (map_prod (starRingEnd ℂ) (fun i ↦ fourier (T := 2 * Real.pi) (k i) (φ i))
    Finset.univ).symm

lemma torusFourier_toTwoPiTorus {m : ℕ} (k : Fin m → ℤ) (x : EuclideanSpace ℝ (Fin m)) :
    torusFourier k (toTwoPiTorus x) =
      Complex.exp (Complex.I * (freqPairing k x.ofLp : ℂ)) := by
  simp only [torusFourier, ContinuousMap.coe_mk, toTwoPiTorus_apply, fourier_coe_apply]
  rw [← Complex.exp_sum, freqPairing_def]
  congr 1; push_cast; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne'
  field_simp [hpi]

lemma norm_torusFourier {m : ℕ} (k : Fin m → ℤ) (φ : TwoPiTorus m) :
    ‖torusFourier k φ‖ = 1 := by
  obtain ⟨x, rfl⟩ := surjective_toTwoPiTorus m φ
  rw [torusFourier_toTwoPiTorus, Complex.norm_exp_I_mul_ofReal]

lemma integral_torusFourier {m : ℕ} (k : Fin m → ℤ) :
    (∫ φ : TwoPiTorus m, torusFourier k φ) = if k = 0 then ((2 * Real.pi) ^ m : ℂ) else 0 := by
  split_ifs with hk
  · subst hk
    simp_rw [torusFourier_zero]
    rw [MeasureTheory.integral_const, measureReal_twoPiTorus_univ]
    simp [Complex.real_smul]
  · simp only [torusFourier, ContinuousMap.coe_mk]
    rw [MeasureTheory.integral_fin_nat_prod_volume_eq_prod]
    obtain ⟨i, hi⟩ : ∃ i : Fin m, k i ≠ 0 := by by_contra h; push Not at h; exact hk (funext h)
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    exact integral_eq_zero_of_add_right_eq_neg
      (μ := (volume : Measure (AddCircle (2 * Real.pi))))
      (fun x : AddCircle (2 * Real.pi) ↦ fourier_add_half_inv_index hi Real.two_pi_pos x)

lemma summable_norm_mul_inv_of_summable_sq {ι : Type*} {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    {c : ι → ℂ} (hc : Summable fun i ↦ ‖c i‖ ^ 2 * w i ^ 2)
    (hwinv : Summable fun i ↦ (w i) ^ (-2 : ℝ)) :
    Summable fun i ↦ ‖c i‖ := by
  have hle : ∀ i, ‖c i‖ ≤ (‖c i‖ ^ 2 * w i ^ 2 + (w i) ^ (-2 : ℝ)) / 2 := fun i ↦ by
    have hpos : 0 < w i := hw i
    have hsq : 0 ≤ (‖c i‖ * w i - (w i)⁻¹) ^ 2 := sq_nonneg _
    have hinv_sq : ((w i)⁻¹) ^ 2 = (w i) ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hpos.le, Real.rpow_two, inv_pow]
    have hcancel : ‖c i‖ * w i * (w i)⁻¹ = ‖c i‖ := by
      rw [mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]
    nlinarith [mul_pow ‖c i‖ (w i) 2]
  exact Summable.of_nonneg_of_le (fun i ↦ norm_nonneg _) hle ((hc.add hwinv).div_const 2)

lemma im_tsum_eq_zero_of_conj_symm {ι : Type*} (inv : ι ≃ ι)
    {a : ι → ℂ} (hsum : Summable a) (hconj : ∀ i, a (inv i) = star (a i)) :
    (∑' i, a i).im = 0 := by
  have hstar : star (∑' i, a i) = ∑' i, a i := by
    calc star (∑' i, a i) = ∑' i, star (a i) := by
          simpa using (hsum.hasSum.map Complex.conjCLE Complex.conjCLE.continuous).tsum_eq.symm
      _ = ∑' i, a (inv i) := tsum_congr fun i ↦ (hconj i).symm
      _ = ∑' i, a i := inv.tsum_eq a
  exact Complex.conj_eq_iff_im.mp hstar

end WeightedL2Helpers

end Papers.arxiv_2401_02628
