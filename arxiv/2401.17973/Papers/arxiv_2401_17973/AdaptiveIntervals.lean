module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Guillemot, Pierre Lairez,
   "Validated numerics for algebraic path tracking", arXiv:2401.17973 (v1),
   https://arxiv.org/abs/2401.17973, DOI: https://doi.org/10.1145/3666000.3669673. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17973.BoxMetrics

/-!
# Adaptive-Precision Interval Arithmetic Model and Concrete Realizations

Formalizes the adaptive-precision interval arithmetic model (`AdaptiveIntervalModel`) from
Section 3.3 of *Validated numerics for algebraic path tracking*
(`arXiv:2401.17973v1`), complex/vector/matrix interval operations, Lipschitz and rounding
distance estimates, and the concrete `rationalExactModel` realization over $\mathbb{Q}$.

## Main declarations

- `Papers.arxiv_2401_17973.AdaptiveIntervalModel`: precision-parameterized interval arithmetic
  structure satisfying soundness, representability preservation, and eqs (6)--(7).
- `Papers.arxiv_2401_17973.AdaptiveIntervalModel.boxMul_eq7`: equation (7) derived from
  `boxMul_bound`.
- `Papers.arxiv_2401_17973.AdaptiveIntervalModel.boxCAdd`,
  `Papers.arxiv_2401_17973.AdaptiveIntervalModel.boxCSub`,
  `Papers.arxiv_2401_17973.AdaptiveIntervalModel.boxCMul`,
  `Papers.arxiv_2401_17973.AdaptiveIntervalModel.boxVecAdd`,
  `Papers.arxiv_2401_17973.AdaptiveIntervalModel.boxMatMulVec`,
  `Papers.arxiv_2401_17973.AdaptiveIntervalModel.boxMatMul`: complex, vector, and matrix
  interval arithmetic operations.
- `Papers.arxiv_2401_17973.rationalExactModel`: concrete exact rational model witnessing
  non-vacuity of `AdaptiveIntervalModel`.

## Source correspondence

- Section 3.2--3.3, `\label{eq:7}` (`path-continuation.tex:404-480`):
  `AdaptiveIntervalModel`, `boxMul_eq7`, `rationalExactModel`.

## Formalization Notes

None.
-/

public section

open Filter Metric NumericalAnalysis Set Topology
open scoped Matrix NNReal

namespace Papers.arxiv_2401_17973

noncomputable section

section AdaptiveModel

/-- Adaptive-precision interval arithmetic model over representable numbers `F ⊆ ℝ`
(Section 3.2--3.3). -/
structure AdaptiveIntervalModel (F : Set ℝ) where
  /-- Zero is representable. -/
  zero_mem : (0 : ℝ) ∈ F
  /-- One is representable. -/
  one_mem : (1 : ℝ) ∈ F
  /-- Representables are closed under negation. -/
  neg_mem : ∀ {x : ℝ}, x ∈ F → -x ∈ F
  /-- Representables are closed under halving (`x / 2`). -/
  half_mem : ∀ {x : ℝ}, x ∈ F → x / 2 ∈ F
  /-- Representables are closed under doubling (`2 * x`). -/
  two_mul_mem : ∀ {x : ℝ}, x ∈ F → 2 * x ∈ F
  /-- Representables are closed under scaling by `5 / 4` (Section 6 step growth). -/
  five_quarter_mul_mem : ∀ {x : ℝ}, x ∈ F → (5 / 4 : ℝ) * x ∈ F
  /-- Interval addition at unit roundoff `u ∈ (0, 1)`. -/
  boxAdd : (u : ℝ) → 0 < u → u < 1 → RealInterval → RealInterval → RealInterval
  /-- Interval multiplication at unit roundoff `u ∈ (0, 1)`. -/
  boxMul : (u : ℝ) → 0 < u → u < 1 → RealInterval → RealInterval → RealInterval
  /-- Enclosure of `r⁻¹` for `r > 0` at unit roundoff `u ∈ (0, 1)`. -/
  boxInvPos : (u : ℝ) → 0 < u → u < 1 → ℝ → RealInterval
  /-- Representable midpoint selector `mid(I) ∈ I`. -/
  boxMid : (u : ℝ) → 0 < u → u < 1 → RealInterval → ℝ
  /-- Unchecked approximate matrix inverse `M⁻¹` at working precision `u ∈ (0, 1)`. -/
  approxMatInv : ∀ {n : ℕ} (u : ℝ), 0 < u → u < 1 →
    Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ
  /-- Representability preservation for `boxAdd`. -/
  rep_boxAdd : ∀ {u} (hu0 : 0 < u) (hu1 : u < 1) {I J : RealInterval},
    IsRepReal F I → IsRepReal F J → IsRepReal F (boxAdd u hu0 hu1 I J)
  /-- Representability preservation for `boxMul`. -/
  rep_boxMul : ∀ {u} (hu0 : 0 < u) (hu1 : u < 1) {I J : RealInterval},
    IsRepReal F I → IsRepReal F J → IsRepReal F (boxMul u hu0 hu1 I J)
  /-- Representability preservation for `boxInvPos`. -/
  rep_boxInvPos : ∀ {u} (hu0 : 0 < u) (hu1 : u < 1) {r : ℝ},
    0 < r → r ∈ F → IsRepReal F (boxInvPos u hu0 hu1 r)
  /-- Representability preservation for `boxMid`. -/
  rep_boxMid : ∀ {u} (hu0 : 0 < u) (hu1 : u < 1) {I : RealInterval},
    IsRepReal F I → boxMid u hu0 hu1 I ∈ F
  /-- Representability preservation for `approxMatInv`. -/
  rep_approxMatInv : ∀ {n : ℕ} {u} (hu0 : 0 < u) (hu1 : u < 1) {M : Matrix (Fin n) (Fin n) ℂ},
    IsRepComplexMatPt F M → IsRepComplexMatPt F (approxMatInv u hu0 hu1 M)
  /-- Soundness of interval addition. -/
  mem_boxAdd : ∀ {u} (hu0 : 0 < u) (hu1 : u < 1) {I J : RealInterval} {x y : ℝ},
    I.mem x → J.mem y → (boxAdd u hu0 hu1 I J).mem (x + y)
  /-- Soundness of interval multiplication. -/
  mem_boxMul : ∀ {u} (hu0 : 0 < u) (hu1 : u < 1) {I J : RealInterval} {x y : ℝ},
    I.mem x → J.mem y → (boxMul u hu0 hu1 I J).mem (x * y)
  /-- Soundness of positive reciprocal enclosure. -/
  mem_boxInvPos : ∀ {u} (hu0 : 0 < u) (hu1 : u < 1) {r : ℝ},
    0 < r → (boxInvPos u hu0 hu1 r).mem r⁻¹
  /-- Membership of `boxMid u I` inside `I`. -/
  mem_boxMid : ∀ {u} (hu0 : 0 < u) (hu1 : u < 1) (I : RealInterval),
    I.mem (boxMid u hu0 hu1 I)
  /-- Adaptive precision addition bound: for `M ≥ 1` and `I, J ⊆ [-M, M]`,
  `boxAdd u I J ⊆ [I.lo + J.lo - M * u, I.hi + J.hi + M * u]`. -/
  boxAdd_bound : ∀ {u} (hu0 : 0 < u) (hu1 : u < 1) {M : ℝ}, 1 ≤ M →
    ∀ {I J : RealInterval}, (∀ x, I.mem x → |x| ≤ M) → (∀ y, J.mem y → |y| ≤ M) →
      I.lo + J.lo - M * u ≤ (boxAdd u hu0 hu1 I J).lo ∧
        (boxAdd u hu0 hu1 I J).hi ≤ I.hi + J.hi + M * u
  /-- Relative-precision multiplication bound (yielding `\label{eq:7}` when `M₁ = M₂ = M ≥ 1`
  and `O(u)` scaling on `s⁻¹ * O(s)`). -/
  boxMul_bound : ∀ {u} (hu0 : 0 < u) (hu1 : u < 1) {M₁ M₂ : ℝ}, 0 ≤ M₁ → 0 ≤ M₂ →
    ∀ {I J : RealInterval}, (∀ x, I.mem x → |x| ≤ M₁) → (∀ y, J.mem y → |y| ≤ M₂) →
      (I.mul J).lo - max 1 (M₁ * M₂) * u ≤ (boxMul u hu0 hu1 I J).lo ∧
        (boxMul u hu0 hu1 I J).hi ≤ (I.mul J).hi + max 1 (M₁ * M₂) * u
  /-- Relative accuracy bound for positive reciprocal enclosure. -/
  boxInvPos_bound : ∀ {u} (hu0 : 0 < u) (hu1 : u < 1) {r : ℝ}, 0 < r →
    ∀ z, (boxInvPos u hu0 hu1 r).mem z → |z - r⁻¹| ≤ r⁻¹ * u
  /-- Unchecked matrix inverse error bound as `u → 0`. -/
  approxMatInv_bound : ∀ {n : ℕ} {u} (hu0 : 0 < u) (hu1 : u < 1)
    {M : Matrix (Fin n) (Fin n) ℂ}, IsUnit M.det →
    realInfMatNorm (approxMatInv u hu0 hu1 M - M⁻¹) ≤ u

namespace AdaptiveIntervalModel

variable {F : Set ℝ} (m : AdaptiveIntervalModel F)

/-- Exact equation (7) derived from `boxMul_bound` at `M₁ = M₂ = M ≥ 1`. -/
theorem boxMul_eq7 {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {M : ℝ} (hM : 1 ≤ M)
    {I J : RealInterval} (hI : ∀ x, I.mem x → |x| ≤ M) (hJ : ∀ y, J.mem y → |y| ≤ M) :
    (I.mul J).lo - M ^ 2 * u ≤ (m.boxMul u hu0 hu1 I J).lo ∧
      (m.boxMul u hu0 hu1 I J).hi ≤ (I.mul J).hi + M ^ 2 * u := by
  have hM0 : 0 ≤ M := by linarith
  have hmax : max 1 (M * M) = M ^ 2 := by
    rw [← sq, max_eq_right (one_le_pow₀ hM)]
  simpa only [hmax] using m.boxMul_bound hu0 hu1 hM0 hM0 hI hJ

/-- Exact containment `I.add J ⊆ m.boxAdd u I J`. -/
theorem exactAdd_subset_boxAdd {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (I J : RealInterval) :
    (m.boxAdd u hu0 hu1 I J).lo ≤ (I.add J).lo ∧
      (I.add J).hi ≤ (m.boxAdd u hu0 hu1 I J).hi :=
  ⟨(m.mem_boxAdd hu0 hu1 I.mem_lo J.mem_lo).1, (m.mem_boxAdd hu0 hu1 I.mem_hi J.mem_hi).2⟩

/-- Exact containment `I.mul J ⊆ m.boxMul u I J`. -/
theorem exactMul_subset_boxMul {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (I J : RealInterval) :
    (m.boxMul u hu0 hu1 I J).lo ≤ (I.mul J).lo ∧
      (I.mul J).hi ≤ (m.boxMul u hu0 hu1 I J).hi := by
  have h1 := m.mem_boxMul hu0 hu1 I.mem_lo J.mem_lo
  have h2 := m.mem_boxMul hu0 hu1 I.mem_lo J.mem_hi
  have h3 := m.mem_boxMul hu0 hu1 I.mem_hi J.mem_lo
  have h4 := m.mem_boxMul hu0 hu1 I.mem_hi J.mem_hi
  rw [RealInterval.mem_def] at h1 h2 h3 h4
  rw [RealInterval.mul_lo, RealInterval.mul_hi]
  exact ⟨le_min (le_min h1.1 h2.1) (le_min h3.1 h4.1),
    max_le (max_le h1.2 h2.2) (max_le h3.2 h4.2)⟩

/-- Subtraction on real intervals via `boxAdd u I J.neg`. -/
@[expose]
def boxSub (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (I J : RealInterval) : RealInterval :=
  m.boxAdd u hu0 hu1 I J.neg

/-- Definitional expansion of `boxSub`. -/
theorem boxSub_def (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (I J : RealInterval) :
    m.boxSub u hu0 hu1 I J = m.boxAdd u hu0 hu1 I J.neg := rfl

/-- Soundness of `boxSub`. -/
theorem mem_boxSub {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {I J : RealInterval} {x y : ℝ}
    (hx : I.mem x) (hy : J.mem y) : (m.boxSub u hu0 hu1 I J).mem (x - y) := by
  rw [sub_eq_add_neg]
  exact m.mem_boxAdd hu0 hu1 hx (RealInterval.mem_neg hy)

/-- Representability preservation for `boxSub`. -/
theorem rep_boxSub {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {I J : RealInterval}
    (hI : IsRepReal F I) (hJ : IsRepReal F J) : IsRepReal F (m.boxSub u hu0 hu1 I J) :=
  m.rep_boxAdd hu0 hu1 hI ⟨m.neg_mem hJ.2, m.neg_mem hJ.1⟩

/-- Complex rectangular addition in `m`. -/
@[expose]
def boxCAdd (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (Z W : ComplexRectInterval) :
    ComplexRectInterval :=
  ⟨m.boxAdd u hu0 hu1 Z.re W.re, m.boxAdd u hu0 hu1 Z.im W.im⟩

/-- Real part of `boxCAdd`. -/
@[simp]
theorem boxCAdd_re (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (Z W : ComplexRectInterval) :
    (m.boxCAdd u hu0 hu1 Z W).re = m.boxAdd u hu0 hu1 Z.re W.re := rfl

/-- Imaginary part of `boxCAdd`. -/
@[simp]
theorem boxCAdd_im (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (Z W : ComplexRectInterval) :
    (m.boxCAdd u hu0 hu1 Z W).im = m.boxAdd u hu0 hu1 Z.im W.im := rfl

/-- Complex rectangular subtraction in `m`. -/
@[expose]
def boxCSub (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (Z W : ComplexRectInterval) :
    ComplexRectInterval :=
  ⟨m.boxSub u hu0 hu1 Z.re W.re, m.boxSub u hu0 hu1 Z.im W.im⟩

/-- Real part of `boxCSub`. -/
@[simp]
theorem boxCSub_re (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (Z W : ComplexRectInterval) :
    (m.boxCSub u hu0 hu1 Z W).re = m.boxSub u hu0 hu1 Z.re W.re := rfl

/-- Imaginary part of `boxCSub`. -/
@[simp]
theorem boxCSub_im (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (Z W : ComplexRectInterval) :
    (m.boxCSub u hu0 hu1 Z W).im = m.boxSub u hu0 hu1 Z.im W.im := rfl

/-- Complex rectangular multiplication in `m`. -/
@[expose]
def boxCMul (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (Z W : ComplexRectInterval) :
    ComplexRectInterval :=
  ⟨m.boxSub u hu0 hu1 (m.boxMul u hu0 hu1 Z.re W.re) (m.boxMul u hu0 hu1 Z.im W.im),
    m.boxAdd u hu0 hu1 (m.boxMul u hu0 hu1 Z.re W.im) (m.boxMul u hu0 hu1 Z.im W.re)⟩

/-- Real part of `boxCMul`. -/
@[simp]
theorem boxCMul_re (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (Z W : ComplexRectInterval) :
    (m.boxCMul u hu0 hu1 Z W).re =
      m.boxSub u hu0 hu1 (m.boxMul u hu0 hu1 Z.re W.re) (m.boxMul u hu0 hu1 Z.im W.im) := rfl

/-- Imaginary part of `boxCMul`. -/
@[simp]
theorem boxCMul_im (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (Z W : ComplexRectInterval) :
    (m.boxCMul u hu0 hu1 Z W).im =
      m.boxAdd u hu0 hu1 (m.boxMul u hu0 hu1 Z.re W.im) (m.boxMul u hu0 hu1 Z.im W.re) := rfl

/-- Representable midpoint of a complex rectangle. -/
@[expose]
def boxCMid (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (Z : ComplexRectInterval) : ℂ :=
  ⟨m.boxMid u hu0 hu1 Z.re, m.boxMid u hu0 hu1 Z.im⟩

/-- Definitional expansion of `boxCMid`. -/
theorem boxCMid_def (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (Z : ComplexRectInterval) :
    m.boxCMid u hu0 hu1 Z = ⟨m.boxMid u hu0 hu1 Z.re, m.boxMid u hu0 hu1 Z.im⟩ := rfl

/-- Real part of `boxCMid`. -/
@[simp]
theorem boxCMid_re (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (Z : ComplexRectInterval) :
    (m.boxCMid u hu0 hu1 Z).re = m.boxMid u hu0 hu1 Z.re := rfl

/-- Imaginary part of `boxCMid`. -/
@[simp]
theorem boxCMid_im (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (Z : ComplexRectInterval) :
    (m.boxCMid u hu0 hu1 Z).im = m.boxMid u hu0 hu1 Z.im := rfl

/-- Real scalar enclosure multiplication `(r : ℂ) * Z` via `boxMul` on real and imaginary parts. -/
@[expose]
def boxSmulRealInterval (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1)
    (I : RealInterval) (Z : ComplexRectInterval) : ComplexRectInterval :=
  ⟨m.boxMul u hu0 hu1 I Z.re, m.boxMul u hu0 hu1 I Z.im⟩

/-- Real part of `boxSmulRealInterval`. -/
@[simp]
theorem boxSmulRealInterval_re (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1)
    (I : RealInterval) (Z : ComplexRectInterval) :
    (m.boxSmulRealInterval u hu0 hu1 I Z).re = m.boxMul u hu0 hu1 I Z.re := rfl

/-- Imaginary part of `boxSmulRealInterval`. -/
@[simp]
theorem boxSmulRealInterval_im (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1)
    (I : RealInterval) (Z : ComplexRectInterval) :
    (m.boxSmulRealInterval u hu0 hu1 I Z).im = m.boxMul u hu0 hu1 I Z.im := rfl

/-- Soundness of `boxCAdd`. -/
theorem mem_boxCAdd {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {Z W : ComplexRectInterval} {z w : ℂ}
    (hz : Z.mem z) (hw : W.mem w) : (m.boxCAdd u hu0 hu1 Z W).mem (z + w) :=
  ⟨m.mem_boxAdd hu0 hu1 hz.1 hw.1, m.mem_boxAdd hu0 hu1 hz.2 hw.2⟩

/-- Soundness of `boxCSub`. -/
theorem mem_boxCSub {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {Z W : ComplexRectInterval} {z w : ℂ}
    (hz : Z.mem z) (hw : W.mem w) : (m.boxCSub u hu0 hu1 Z W).mem (z - w) :=
  ⟨m.mem_boxSub hu0 hu1 hz.1 hw.1, m.mem_boxSub hu0 hu1 hz.2 hw.2⟩

/-- Soundness of `boxCMul`. -/
theorem mem_boxCMul {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {Z W : ComplexRectInterval} {z w : ℂ}
    (hz : Z.mem z) (hw : W.mem w) : (m.boxCMul u hu0 hu1 Z W).mem (z * w) := by
  refine ⟨?_, ?_⟩
  · rw [Complex.mul_re]
    exact m.mem_boxSub hu0 hu1 (m.mem_boxMul hu0 hu1 hz.1 hw.1) (m.mem_boxMul hu0 hu1 hz.2 hw.2)
  · rw [Complex.mul_im]
    exact m.mem_boxAdd hu0 hu1 (m.mem_boxMul hu0 hu1 hz.1 hw.2) (m.mem_boxMul hu0 hu1 hz.2 hw.1)

/-- Soundness of `boxSmulRealInterval`. -/
theorem mem_boxSmulRealInterval {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    {I : RealInterval} {Z : ComplexRectInterval} {c : ℝ} {z : ℂ}
    (hc : I.mem c) (hz : Z.mem z) :
    (m.boxSmulRealInterval u hu0 hu1 I Z).mem ((c : ℂ) * z) := by
  refine ⟨?_, ?_⟩
  · dsimp only [boxSmulRealInterval]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact m.mem_boxMul hu0 hu1 hc hz.1
  · dsimp only [boxSmulRealInterval]
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact m.mem_boxMul hu0 hu1 hc hz.2

/-- Membership of `boxCMid u Z` in `Z`. -/
theorem mem_boxCMid {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (Z : ComplexRectInterval) :
    Z.mem (m.boxCMid u hu0 hu1 Z) :=
  ⟨m.mem_boxMid hu0 hu1 Z.re, m.mem_boxMid hu0 hu1 Z.im⟩

/-- Representability preservation for `boxCAdd`. -/
theorem rep_boxCAdd {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {Z W : ComplexRectInterval}
    (hZ : IsRepComplex F Z) (hW : IsRepComplex F W) :
    IsRepComplex F (m.boxCAdd u hu0 hu1 Z W) :=
  ⟨m.rep_boxAdd hu0 hu1 hZ.1 hW.1, m.rep_boxAdd hu0 hu1 hZ.2 hW.2⟩

/-- Representability preservation for `boxCSub`. -/
theorem rep_boxCSub {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {Z W : ComplexRectInterval}
    (hZ : IsRepComplex F Z) (hW : IsRepComplex F W) :
    IsRepComplex F (m.boxCSub u hu0 hu1 Z W) :=
  ⟨m.rep_boxSub hu0 hu1 hZ.1 hW.1, m.rep_boxSub hu0 hu1 hZ.2 hW.2⟩

/-- Representability preservation for `boxCMul`. -/
theorem rep_boxCMul {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {Z W : ComplexRectInterval}
    (hZ : IsRepComplex F Z) (hW : IsRepComplex F W) :
    IsRepComplex F (m.boxCMul u hu0 hu1 Z W) :=
  ⟨m.rep_boxSub hu0 hu1 (m.rep_boxMul hu0 hu1 hZ.1 hW.1) (m.rep_boxMul hu0 hu1 hZ.2 hW.2),
    m.rep_boxAdd hu0 hu1 (m.rep_boxMul hu0 hu1 hZ.1 hW.2) (m.rep_boxMul hu0 hu1 hZ.2 hW.1)⟩

/-- Representability preservation for `boxCMid`. -/
theorem rep_boxCMid {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {Z : ComplexRectInterval}
    (hZ : IsRepComplex F Z) : IsRepComplexPt F (m.boxCMid u hu0 hu1 Z) :=
  ⟨m.rep_boxMid hu0 hu1 hZ.1, m.rep_boxMid hu0 hu1 hZ.2⟩

/-- Representability preservation for `boxSmulRealInterval`. -/
theorem rep_boxSmulRealInterval {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    {I : RealInterval} {Z : ComplexRectInterval}
    (hI : IsRepReal F I) (hZ : IsRepComplex F Z) :
    IsRepComplex F (m.boxSmulRealInterval u hu0 hu1 I Z) :=
  ⟨m.rep_boxMul hu0 hu1 hI hZ.1, m.rep_boxMul hu0 hu1 hI hZ.2⟩

/-- Componentwise box vector addition. -/
@[expose]
def boxVecAdd {n : ℕ} (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1)
    (X Y : Fin n → ComplexRectInterval) : Fin n → ComplexRectInterval :=
  fun i ↦ m.boxCAdd u hu0 hu1 (X i) (Y i)

/-- Coordinate evaluation of `boxVecAdd`. -/
@[simp]
theorem boxVecAdd_apply {n : ℕ} (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1)
    (X Y : Fin n → ComplexRectInterval) (i : Fin n) :
    m.boxVecAdd u hu0 hu1 X Y i = m.boxCAdd u hu0 hu1 (X i) (Y i) := rfl

/-- Componentwise box vector subtraction. -/
@[expose]
def boxVecSub {n : ℕ} (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1)
    (X Y : Fin n → ComplexRectInterval) : Fin n → ComplexRectInterval :=
  fun i ↦ m.boxCSub u hu0 hu1 (X i) (Y i)

/-- Coordinate evaluation of `boxVecSub`. -/
@[simp]
theorem boxVecSub_apply {n : ℕ} (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1)
    (X Y : Fin n → ComplexRectInterval) (i : Fin n) :
    m.boxVecSub u hu0 hu1 X Y i = m.boxCSub u hu0 hu1 (X i) (Y i) := rfl

/-- Componentwise box vector negation. -/
@[expose]
def boxVecNeg {n : ℕ} (X : Fin n → ComplexRectInterval) : Fin n → ComplexRectInterval :=
  fun i ↦ (X i).neg

/-- Coordinate evaluation of `boxVecNeg`. -/
@[simp]
theorem boxVecNeg_apply {n : ℕ} (X : Fin n → ComplexRectInterval) (i : Fin n) :
    boxVecNeg X i = (X i).neg := rfl

/-- Componentwise midpoint of a complex box vector. -/
@[expose]
def boxVecMid {n : ℕ} (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1)
    (X : Fin n → ComplexRectInterval) : Fin n → ℂ :=
  fun i ↦ m.boxCMid u hu0 hu1 (X i)

/-- Coordinate evaluation of `boxVecMid`. -/
@[simp]
theorem boxVecMid_apply {n : ℕ} (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1)
    (X : Fin n → ComplexRectInterval) (i : Fin n) :
    m.boxVecMid u hu0 hu1 X i = m.boxCMid u hu0 hu1 (X i) := rfl

/-- Soundness of `boxVecAdd`. -/
theorem memVecBox_boxVecAdd {n : ℕ} {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    {X Y : Fin n → ComplexRectInterval} {x y : Fin n → ℂ}
    (hx : memVecBox X x) (hy : memVecBox Y y) :
    memVecBox (m.boxVecAdd u hu0 hu1 X Y) (x + y) :=
  fun i ↦ m.mem_boxCAdd hu0 hu1 (hx i) (hy i)

/-- Soundness of `boxVecSub`. -/
theorem memVecBox_boxVecSub {n : ℕ} {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    {X Y : Fin n → ComplexRectInterval} {x y : Fin n → ℂ}
    (hx : memVecBox X x) (hy : memVecBox Y y) :
    memVecBox (m.boxVecSub u hu0 hu1 X Y) (x - y) :=
  fun i ↦ m.mem_boxCSub hu0 hu1 (hx i) (hy i)

/-- Soundness of `boxVecNeg`. -/
theorem memVecBox_boxVecNeg {n : ℕ} {X : Fin n → ComplexRectInterval} {x : Fin n → ℂ}
    (hx : memVecBox X x) : memVecBox (boxVecNeg X) (-x) :=
  fun i ↦ ComplexRectInterval.mem_neg (hx i)

/-- Membership of `boxVecMid u X` in `X`. -/
theorem memVecBox_boxVecMid {n : ℕ} {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (X : Fin n → ComplexRectInterval) : memVecBox X (m.boxVecMid u hu0 hu1 X) :=
  fun i ↦ m.mem_boxCMid hu0 hu1 (X i)

/-- Representability preservation for `boxVecAdd`. -/
theorem rep_boxVecAdd {n : ℕ} {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    {X Y : Fin n → ComplexRectInterval}
    (hX : IsRepComplexVec F X) (hY : IsRepComplexVec F Y) :
    IsRepComplexVec F (m.boxVecAdd u hu0 hu1 X Y) :=
  fun i ↦ m.rep_boxCAdd hu0 hu1 (hX i) (hY i)

/-- Representability preservation for `boxVecSub`. -/
theorem rep_boxVecSub {n : ℕ} {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    {X Y : Fin n → ComplexRectInterval}
    (hX : IsRepComplexVec F X) (hY : IsRepComplexVec F Y) :
    IsRepComplexVec F (m.boxVecSub u hu0 hu1 X Y) :=
  fun i ↦ m.rep_boxCSub hu0 hu1 (hX i) (hY i)

/-- Representability preservation for `boxVecNeg`. -/
theorem rep_boxVecNeg (m : AdaptiveIntervalModel F) {n : ℕ} {X : Fin n → ComplexRectInterval}
    (hX : IsRepComplexVec F X) : IsRepComplexVec F (boxVecNeg X) :=
  fun i ↦ ⟨⟨m.neg_mem (hX i).1.2, m.neg_mem (hX i).1.1⟩,
    ⟨m.neg_mem (hX i).2.2, m.neg_mem (hX i).2.1⟩⟩

/-- Representability preservation for `boxVecMid`. -/
theorem rep_boxVecMid {n : ℕ} {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    {X : Fin n → ComplexRectInterval} (hX : IsRepComplexVec F X) :
    IsRepComplexVecPt F (m.boxVecMid u hu0 hu1 X) :=
  fun i ↦ m.rep_boxCMid hu0 hu1 (hX i)

/-- Deterministic fold sum of `n` complex rectangular intervals via `boxCAdd`. -/
@[expose]
def boxCSum (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (n : ℕ)
    (f : Fin n → ComplexRectInterval) : ComplexRectInterval :=
  Fin.foldl n (fun acc j ↦ m.boxCAdd u hu0 hu1 acc (f j)) (ComplexRectInterval.singleton 0)

/-- Soundness of `boxCSum` against `∑ j, v j`. -/
theorem mem_boxCSum {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (n : ℕ)
    {f : Fin n → ComplexRectInterval} {v : Fin n → ℂ}
    (hv : ∀ j, (f j).mem (v j)) :
    (m.boxCSum u hu0 hu1 n f).mem (∑ j : Fin n, v j) := by
  unfold boxCSum
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc]
    exact m.mem_boxCAdd hu0 hu1 (ih (fun j ↦ hv j.castSucc)) (hv (Fin.last k))

/-- Representability preservation for `boxCSum`. -/
theorem rep_boxCSum {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (n : ℕ)
    {f : Fin n → ComplexRectInterval} (hf : ∀ j, IsRepComplex F (f j)) :
    IsRepComplex F (m.boxCSum u hu0 hu1 n f) := by
  unfold boxCSum
  induction n with
  | zero =>
    simpa only [Fin.foldl_zero] using
      complexRectInterval_singleton_rep (z := 0) ⟨m.zero_mem, m.zero_mem⟩
  | succ k ih =>
    rw [Fin.foldl_succ_last]
    exact m.rep_boxCAdd hu0 hu1 (ih (fun j ↦ hf j.castSucc)) (hf (Fin.last k))

/-- Matrix-vector product in interval arithmetic `M *ᵥ X`. -/
@[expose]
def boxMatMulVec {n : ℕ} (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1)
    (M : Matrix (Fin n) (Fin n) ComplexRectInterval) (X : Fin n → ComplexRectInterval) :
    Fin n → ComplexRectInterval :=
  fun i ↦ m.boxCSum u hu0 hu1 n (fun j ↦ m.boxCMul u hu0 hu1 (M i j) (X j))

/-- Coordinate evaluation of `boxMatMulVec`. -/
@[simp]
theorem boxMatMulVec_apply {n : ℕ} (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1)
    (M : Matrix (Fin n) (Fin n) ComplexRectInterval) (X : Fin n → ComplexRectInterval)
    (i : Fin n) :
    m.boxMatMulVec u hu0 hu1 M X i =
      m.boxCSum u hu0 hu1 n (fun j ↦ m.boxCMul u hu0 hu1 (M i j) (X j)) := rfl

/-- Soundness of `boxMatMulVec` against `A *ᵥ v`. -/
theorem memVecBox_boxMatMulVec {n : ℕ} {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    {M : Matrix (Fin n) (Fin n) ComplexRectInterval} {X : Fin n → ComplexRectInterval}
    {A : Matrix (Fin n) (Fin n) ℂ} {v : Fin n → ℂ}
    (hM : memMatBox M A) (hv : memVecBox X v) :
    memVecBox (m.boxMatMulVec u hu0 hu1 M X) (A *ᵥ v) := by
  intro i
  exact m.mem_boxCSum hu0 hu1 n (fun j ↦ m.mem_boxCMul hu0 hu1 (hM i j) (hv j))

/-- Representability preservation for `boxMatMulVec`. -/
theorem rep_boxMatMulVec {n : ℕ} {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    {M : Matrix (Fin n) (Fin n) ComplexRectInterval} {X : Fin n → ComplexRectInterval}
    (hM : IsRepComplexMat F M) (hX : IsRepComplexVec F X) :
    IsRepComplexVec F (m.boxMatMulVec u hu0 hu1 M X) :=
  fun i ↦ m.rep_boxCSum hu0 hu1 n (fun j ↦ m.rep_boxCMul hu0 hu1 (hM i j) (hX j))

/-- Matrix-matrix product in interval arithmetic `M₁ * M₂`. -/
@[expose]
def boxMatMul {n : ℕ} (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1)
    (M₁ M₂ : Matrix (Fin n) (Fin n) ComplexRectInterval) :
    Matrix (Fin n) (Fin n) ComplexRectInterval :=
  fun i j ↦ m.boxCSum u hu0 hu1 n (fun k ↦ m.boxCMul u hu0 hu1 (M₁ i k) (M₂ k j))

/-- Entrywise evaluation of `boxMatMul`. -/
@[simp]
theorem boxMatMul_apply {n : ℕ} (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1)
    (M₁ M₂ : Matrix (Fin n) (Fin n) ComplexRectInterval) (i j : Fin n) :
    m.boxMatMul u hu0 hu1 M₁ M₂ i j =
      m.boxCSum u hu0 hu1 n (fun k ↦ m.boxCMul u hu0 hu1 (M₁ i k) (M₂ k j)) := rfl

/-- Soundness of `boxMatMul` against `A * B`. -/
theorem memMatBox_boxMatMul {n : ℕ} {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    {M₁ M₂ : Matrix (Fin n) (Fin n) ComplexRectInterval}
    {A B : Matrix (Fin n) (Fin n) ℂ} (hA : memMatBox M₁ A) (hB : memMatBox M₂ B) :
    memMatBox (m.boxMatMul u hu0 hu1 M₁ M₂) (A * B) := by
  intro i j
  exact m.mem_boxCSum hu0 hu1 n (fun k ↦ m.mem_boxCMul hu0 hu1 (hA i k) (hB k j))

/-- Representability preservation for `boxMatMul`. -/
theorem rep_boxMatMul {n : ℕ} {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    {M₁ M₂ : Matrix (Fin n) (Fin n) ComplexRectInterval}
    (h₁ : IsRepComplexMat F M₁) (h₂ : IsRepComplexMat F M₂) :
    IsRepComplexMat F (m.boxMatMul u hu0 hu1 M₁ M₂) :=
  fun i j ↦ m.rep_boxCSum hu0 hu1 n (fun k ↦ m.rep_boxCMul hu0 hu1 (h₁ i k) (h₂ k j))

/-- Real-interval Lipschitz/width estimate for `boxAdd` on `[-M, M]`. -/
theorem realIntervalDist_boxAdd_exact {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    {M : ℝ} (hM : 1 ≤ M) {I J : RealInterval}
    (hI : ∀ x, I.mem x → |x| ≤ M) (hJ : ∀ y, J.mem y → |y| ≤ M) :
    realIntervalDist (m.boxAdd u hu0 hu1 I J) (I.add J) ≤ M * u := by
  have hsub := m.exactAdd_subset_boxAdd hu0 hu1 I J
  have hb := m.boxAdd_bound hu0 hu1 hM hI hJ
  rw [realIntervalDist_def]
  refine max_le ?_ ?_
  · rw [abs_of_nonpos (sub_nonpos.mpr hsub.1), neg_sub, RealInterval.add_lo]
    linarith [hb.1]
  · rw [abs_of_nonneg (sub_nonneg.mpr hsub.2), RealInterval.add_hi]
    linarith [hb.2]

/-- Real-interval Hausdorff estimate for `boxMul` on bounded factors `|x| ≤ M₁, |y| ≤ M₂`. -/
theorem realIntervalDist_boxMul_exact {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) {I J : RealInterval}
    (hI : ∀ x, I.mem x → |x| ≤ M₁) (hJ : ∀ y, J.mem y → |y| ≤ M₂) :
    realIntervalDist (m.boxMul u hu0 hu1 I J) (I.mul J) ≤ max 1 (M₁ * M₂) * u := by
  have hsub := m.exactMul_subset_boxMul hu0 hu1 I J
  have hb := m.boxMul_bound hu0 hu1 hM₁ hM₂ hI hJ
  rw [realIntervalDist_def]
  refine max_le ?_ ?_
  · rw [abs_of_nonpos (sub_nonpos.mpr hsub.1), neg_sub]
    linarith [hb.1]
  · rw [abs_of_nonneg (sub_nonneg.mpr hsub.2)]
    linarith [hb.2]

/-- Exact real interval addition is `1`-Lipschitz in `realIntervalDist`. -/
theorem realIntervalDist_exactAdd_le (I₁ I₂ J₁ J₂ : RealInterval) :
    realIntervalDist (I₁.add J₁) (I₂.add J₂) ≤
      realIntervalDist I₁ I₂ + realIntervalDist J₁ J₂ := by
  rw [realIntervalDist_def]
  refine max_le ?_ ?_
  · rw [RealInterval.add_lo, RealInterval.add_lo]
    calc
      |(I₁.lo + J₁.lo) - (I₂.lo + J₂.lo)| = |(I₁.lo - I₂.lo) + (J₁.lo - J₂.lo)| := by ring_nf
      _ ≤ |I₁.lo - I₂.lo| + |J₁.lo - J₂.lo| := abs_add_le _ _
      _ ≤ realIntervalDist I₁ I₂ + realIntervalDist J₁ J₂ := by
          rw [realIntervalDist_def, realIntervalDist_def]
          exact add_le_add (le_max_left _ _) (le_max_left _ _)
  · rw [RealInterval.add_hi, RealInterval.add_hi]
    calc
      |(I₁.hi + J₁.hi) - (I₂.hi + J₂.hi)| = |(I₁.hi - I₂.hi) + (J₁.hi - J₂.hi)| := by ring_nf
      _ ≤ |I₁.hi - I₂.hi| + |J₁.hi - J₂.hi| := abs_add_le _ _
      _ ≤ realIntervalDist I₁ I₂ + realIntervalDist J₁ J₂ := by
          rw [realIntervalDist_def, realIntervalDist_def]
          exact add_le_add (le_max_right _ _) (le_max_right _ _)

/-- Exact real interval multiplication is `(M₁ + M₂)`-Lipschitz on bounded intervals. -/
theorem realIntervalDist_exactMul_le {M₁ M₂ : ℝ} {I₁ I₂ J₁ J₂ : RealInterval}
    (hI₁ : ∀ x, I₁.mem x → |x| ≤ M₁) (hJ₂ : ∀ y, J₂.mem y → |y| ≤ M₂) :
    realIntervalDist (I₁.mul J₁) (I₂.mul J₂) ≤
      M₁ * realIntervalDist J₁ J₂ + M₂ * realIntervalDist I₁ I₂ := by
  have hM₁ : 0 ≤ M₁ := le_trans (abs_nonneg _) (hI₁ I₁.lo I₁.mem_lo)
  have hM₂ : 0 ≤ M₂ := le_trans (abs_nonneg _) (hJ₂ J₂.lo J₂.mem_lo)
  have hend : ∀ (a₁ a₂ b₁ b₂ : ℝ), |a₁| ≤ M₁ → |b₂| ≤ M₂ →
      |a₁ - a₂| ≤ realIntervalDist I₁ I₂ → |b₁ - b₂| ≤ realIntervalDist J₁ J₂ →
      |a₁ * b₁ - a₂ * b₂| ≤ M₁ * realIntervalDist J₁ J₂ + M₂ * realIntervalDist I₁ I₂ := by
    intro a₁ a₂ b₁ b₂ ha₁ hb₂ ha hb
    calc
      |a₁ * b₁ - a₂ * b₂| = |a₁ * (b₁ - b₂) + (a₁ - a₂) * b₂| := by ring_nf
      _ ≤ |a₁ * (b₁ - b₂)| + |(a₁ - a₂) * b₂| := abs_add_le _ _
      _ = |a₁| * |b₁ - b₂| + |a₁ - a₂| * |b₂| := by simp [abs_mul]
      _ ≤ M₁ * realIntervalDist J₁ J₂ + realIntervalDist I₁ I₂ * M₂ :=
          add_le_add (mul_le_mul ha₁ hb (abs_nonneg _) hM₁)
            (mul_le_mul ha hb₂ (abs_nonneg _) (realIntervalDist_nonneg I₁ I₂))
      _ = M₁ * realIntervalDist J₁ J₂ + M₂ * realIntervalDist I₁ I₂ := by ring
  set D := M₁ * realIntervalDist J₁ J₂ + M₂ * realIntervalDist I₁ I₂
  have hlo12 : |I₁.lo - I₂.lo| ≤ realIntervalDist I₁ I₂ := by
    rw [realIntervalDist_def]; exact le_max_left _ _
  have hhi12 : |I₁.hi - I₂.hi| ≤ realIntervalDist I₁ I₂ := by
    rw [realIntervalDist_def]; exact le_max_right _ _
  have hlo34 : |J₁.lo - J₂.lo| ≤ realIntervalDist J₁ J₂ := by
    rw [realIntervalDist_def]; exact le_max_left _ _
  have hhi34 : |J₁.hi - J₂.hi| ≤ realIntervalDist J₁ J₂ := by
    rw [realIntervalDist_def]; exact le_max_right _ _
  have hp₁ := hend I₁.lo I₂.lo J₁.lo J₂.lo (hI₁ _ I₁.mem_lo) (hJ₂ _ J₂.mem_lo) hlo12 hlo34
  have hp₂ := hend I₁.lo I₂.lo J₁.hi J₂.hi (hI₁ _ I₁.mem_lo) (hJ₂ _ J₂.mem_hi) hlo12 hhi34
  have hp₃ := hend I₁.hi I₂.hi J₁.lo J₂.lo (hI₁ _ I₁.mem_hi) (hJ₂ _ J₂.mem_lo) hhi12 hlo34
  have hp₄ := hend I₁.hi I₂.hi J₁.hi J₂.hi (hI₁ _ I₁.mem_hi) (hJ₂ _ J₂.mem_hi) hhi12 hhi34
  have min4_diff {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ}
      (h1 : |a₁ - a₂| ≤ D) (h2 : |b₁ - b₂| ≤ D) (h3 : |c₁ - c₂| ≤ D) (h4 : |d₁ - d₂| ≤ D) :
      |Min.min (Min.min a₁ b₁) (Min.min c₁ d₁) - Min.min (Min.min a₂ b₂) (Min.min c₂ d₂)| ≤ D := by
    rw [abs_le] at h1 h2 h3 h4 ⊢
    constructor
    · refine le_sub_iff_add_le.mpr ?_
      have ha : Min.min (Min.min a₂ b₂) (Min.min c₂ d₂) ≤ a₂ :=
        (min_le_left _ _).trans (min_le_left _ _)
      have hb : Min.min (Min.min a₂ b₂) (Min.min c₂ d₂) ≤ b₂ :=
        (min_le_left _ _).trans (min_le_right _ _)
      have hc : Min.min (Min.min a₂ b₂) (Min.min c₂ d₂) ≤ c₂ :=
        (min_le_right _ _).trans (min_le_left _ _)
      have hd : Min.min (Min.min a₂ b₂) (Min.min c₂ d₂) ≤ d₂ :=
        (min_le_right _ _).trans (min_le_right _ _)
      have hmin : Min.min (Min.min a₂ b₂) (Min.min c₂ d₂) - D ≤
          Min.min (Min.min a₁ b₁) (Min.min c₁ d₁) :=
        le_min
          (le_min (by linarith [ha, h1.1]) (by linarith [hb, h2.1]))
          (le_min (by linarith [hc, h3.1]) (by linarith [hd, h4.1]))
      linarith [hmin]
    · refine sub_le_iff_le_add.mpr ?_
      have ha : Min.min (Min.min a₁ b₁) (Min.min c₁ d₁) ≤ a₁ :=
        (min_le_left _ _).trans (min_le_left _ _)
      have hb : Min.min (Min.min a₁ b₁) (Min.min c₁ d₁) ≤ b₁ :=
        (min_le_left _ _).trans (min_le_right _ _)
      have hc : Min.min (Min.min a₁ b₁) (Min.min c₁ d₁) ≤ c₁ :=
        (min_le_right _ _).trans (min_le_left _ _)
      have hd : Min.min (Min.min a₁ b₁) (Min.min c₁ d₁) ≤ d₁ :=
        (min_le_right _ _).trans (min_le_right _ _)
      have hmin : Min.min (Min.min a₁ b₁) (Min.min c₁ d₁) - D ≤
          Min.min (Min.min a₂ b₂) (Min.min c₂ d₂) :=
        le_min
          (le_min (by linarith [ha, h1.2]) (by linarith [hb, h2.2]))
          (le_min (by linarith [hc, h3.2]) (by linarith [hd, h4.2]))
      linarith [hmin]
  have max4_diff {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ}
      (h1 : |a₁ - a₂| ≤ D) (h2 : |b₁ - b₂| ≤ D) (h3 : |c₁ - c₂| ≤ D) (h4 : |d₁ - d₂| ≤ D) :
      |Max.max (Max.max a₁ b₁) (Max.max c₁ d₁) - Max.max (Max.max a₂ b₂) (Max.max c₂ d₂)| ≤ D := by
    rw [abs_le] at h1 h2 h3 h4 ⊢
    constructor
    · refine le_sub_iff_add_le.mpr ?_
      have ha : a₁ ≤ Max.max (Max.max a₁ b₁) (Max.max c₁ d₁) :=
        (le_max_left _ _).trans (le_max_left _ _)
      have hb : b₁ ≤ Max.max (Max.max a₁ b₁) (Max.max c₁ d₁) :=
        (le_max_right _ _).trans (le_max_left _ _)
      have hc : c₁ ≤ Max.max (Max.max a₁ b₁) (Max.max c₁ d₁) :=
        (le_max_left _ _).trans (le_max_right _ _)
      have hd : d₁ ≤ Max.max (Max.max a₁ b₁) (Max.max c₁ d₁) :=
        (le_max_right _ _).trans (le_max_right _ _)
      have hmax : Max.max (Max.max a₂ b₂) (Max.max c₂ d₂) ≤
          Max.max (Max.max a₁ b₁) (Max.max c₁ d₁) + D :=
        max_le
          (max_le (by linarith [ha, h1.1]) (by linarith [hb, h2.1]))
          (max_le (by linarith [hc, h3.1]) (by linarith [hd, h4.1]))
      linarith [hmax]
    · refine sub_le_iff_le_add.mpr ?_
      have ha : a₂ ≤ Max.max (Max.max a₂ b₂) (Max.max c₂ d₂) :=
        (le_max_left _ _).trans (le_max_left _ _)
      have hb : b₂ ≤ Max.max (Max.max a₂ b₂) (Max.max c₂ d₂) :=
        (le_max_right _ _).trans (le_max_left _ _)
      have hc : c₂ ≤ Max.max (Max.max a₂ b₂) (Max.max c₂ d₂) :=
        (le_max_left _ _).trans (le_max_right _ _)
      have hd : d₂ ≤ Max.max (Max.max a₂ b₂) (Max.max c₂ d₂) :=
        (le_max_right _ _).trans (le_max_right _ _)
      have hmax : Max.max (Max.max a₁ b₁) (Max.max c₁ d₁) ≤
          Max.max (Max.max a₂ b₂) (Max.max c₂ d₂) + D :=
        max_le
          (max_le (by linarith [ha, h1.2]) (by linarith [hb, h2.2]))
          (max_le (by linarith [hc, h3.2]) (by linarith [hd, h4.2]))
      linarith [hmax]
  rw [realIntervalDist_def, RealInterval.mul_lo, RealInterval.mul_hi, RealInterval.mul_lo,
    RealInterval.mul_hi]
  exact max_le (min4_diff hp₁ hp₂ hp₃ hp₄) (max4_diff hp₁ hp₂ hp₃ hp₄)

end AdaptiveIntervalModel

end AdaptiveModel

section ConcreteModels

/-- Subfield `ℚ(i) ⊆ ℂ` of complex numbers with rational real and imaginary parts. -/
private def ratComplexSubfield : Subfield ℂ where
  carrier := {z : ℂ | IsRepComplexPt (Set.range ((↑) : ℚ → ℝ)) z}
  zero_mem' := ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
  one_mem' := ⟨⟨1, by simp⟩, ⟨0, by simp⟩⟩
  add_mem' := by
    rintro z w ⟨⟨zr, hzr⟩, ⟨zi, hzi⟩⟩ ⟨⟨wr, hwr⟩, ⟨wi, hwi⟩⟩
    exact ⟨⟨zr + wr, by push_cast; simp [hzr, hwr]⟩,
      ⟨zi + wi, by push_cast; simp [hzi, hwi]⟩⟩
  neg_mem' := by
    rintro z ⟨⟨zr, hzr⟩, ⟨zi, hzi⟩⟩
    exact ⟨⟨-zr, by push_cast; simp [hzr]⟩, ⟨-zi, by push_cast; simp [hzi]⟩⟩
  mul_mem' := by
    rintro z w ⟨⟨zr, hzr⟩, ⟨zi, hzi⟩⟩ ⟨⟨wr, hwr⟩, ⟨wi, hwi⟩⟩
    exact ⟨⟨zr * wr - zi * wi, by push_cast; simp [Complex.mul_re, hzr, hzi, hwr, hwi]⟩,
      ⟨zr * wi + zi * wr, by push_cast; simp [Complex.mul_im, hzr, hzi, hwr, hwi]⟩⟩
  inv_mem' := by
    rintro z ⟨⟨zr, hzr⟩, ⟨zi, hzi⟩⟩
    refine ⟨⟨zr / (zr ^ 2 + zi ^ 2), ?_⟩, ⟨-zi / (zr ^ 2 + zi ^ 2), ?_⟩⟩
    · simp [Complex.inv_re, Complex.normSq_apply, ← sq, hzr, hzi]
    · simp [Complex.inv_im, Complex.normSq_apply, ← sq, hzr, hzi, neg_div]

private def ratBoxInvPos (u : ℝ) (_ : 0 < u) (_ : u < 1) (r : ℝ) : RealInterval := by
  classical
  exact if _ : 0 < r then
    if _ : ∃ qr : ℚ, (qr : ℝ) = r then RealInterval.singleton r⁻¹
    else RealInterval.ofMidRad r⁻¹ (r⁻¹ * u / 2) (by positivity)
  else RealInterval.singleton 0

private def ratApproxMatInv {n : ℕ} (u : ℝ) (_ : 0 < u) (_ : u < 1)
    (M : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ := by
  classical
  exact if IsUnit M.det then M⁻¹ else 0

/-- Exact rational arithmetic model (`F = Set.range ((↑) : ℚ → ℝ)`) with zero roundoff, proving
`AdaptiveIntervalModel` is nonempty and inhabited by exact intervals. -/
def rationalExactModel : AdaptiveIntervalModel (Set.range ((↑) : ℚ → ℝ)) where
  zero_mem := ⟨0, by simp⟩
  one_mem := ⟨1, by simp⟩
  neg_mem := by rintro _ ⟨q, rfl⟩; exact ⟨-q, by simp⟩
  half_mem := by rintro _ ⟨q, rfl⟩; exact ⟨q / 2, by simp⟩
  two_mul_mem := by rintro _ ⟨q, rfl⟩; exact ⟨2 * q, by simp⟩
  five_quarter_mul_mem := by rintro _ ⟨q, rfl⟩; exact ⟨(5 / 4 : ℚ) * q, by push_cast; ring⟩
  boxAdd _ _ _ I J := I.add J
  boxMul _ _ _ I J := I.mul J
  boxInvPos := ratBoxInvPos
  boxMid _ _ _ I := I.lo
  approxMatInv := @ratApproxMatInv
  rep_boxAdd := by
    rintro _ _ _ _ _ ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ⟨⟨c, hc⟩, ⟨d, hd⟩⟩
    rw [IsRepReal_def, RealInterval.add_lo, RealInterval.add_hi]
    exact ⟨⟨a + c, by push_cast; rw [ha, hc]⟩, ⟨b + d, by push_cast; rw [hb, hd]⟩⟩
  rep_boxMul := by
    rintro _ _ _ _ _ ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ⟨⟨c, hc⟩, ⟨d, hd⟩⟩
    rw [IsRepReal_def, RealInterval.mul_lo, RealInterval.mul_hi, ← ha, ← hb, ← hc, ← hd]
    have mem_min {x y : ℝ} (hx : x ∈ Set.range ((↑) : ℚ → ℝ))
        (hy : y ∈ Set.range ((↑) : ℚ → ℝ)) : Min.min x y ∈ Set.range ((↑) : ℚ → ℝ) := by
      rcases min_choice x y with h | h <;> rw [h] <;> [exact hx; exact hy]
    have mem_max {x y : ℝ} (hx : x ∈ Set.range ((↑) : ℚ → ℝ))
        (hy : y ∈ Set.range ((↑) : ℚ → ℝ)) : Max.max x y ∈ Set.range ((↑) : ℚ → ℝ) := by
      rcases max_choice x y with h | h <;> rw [h] <;> [exact hx; exact hy]
    exact ⟨mem_min (mem_min ⟨a * c, by push_cast; rfl⟩ ⟨a * d, by push_cast; rfl⟩)
        (mem_min ⟨b * c, by push_cast; rfl⟩ ⟨b * d, by push_cast; rfl⟩),
      mem_max (mem_max ⟨a * c, by push_cast; rfl⟩ ⟨a * d, by push_cast; rfl⟩)
        (mem_max ⟨b * c, by push_cast; rfl⟩ ⟨b * d, by push_cast; rfl⟩)⟩
  rep_boxInvPos := by
    rintro u hu0 hu1 r hr ⟨qr, rfl⟩
    classical
    have hex : ∃ qr' : ℚ, (qr' : ℝ) = (qr : ℝ) := ⟨qr, rfl⟩
    dsimp only [ratBoxInvPos]
    rw [IsRepReal_def, dite_eq_left_of_eq_true (eq_true hr),
      dite_eq_left_of_eq_true (eq_true hex)]
    exact ⟨⟨qr⁻¹, by push_cast; rfl⟩, ⟨qr⁻¹, by push_cast; rfl⟩⟩
  rep_boxMid := fun _ _ _ hI ↦ hI.1
  rep_approxMatInv := by
    rintro n u hu0 hu1 M hM
    classical
    dsimp only [ratApproxMatInv]
    by_cases h : IsUnit M.det
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
      let A : Matrix (Fin n) (Fin n) ratComplexSubfield := fun i j ↦ ⟨M i j, hM i j⟩
      have hmap : ratComplexSubfield.subtype.mapMatrix A = M := by
        ext i j; rfl
      have hdet_eq : ratComplexSubfield.subtype A.det = M.det := by
        rw [← hmap, RingHom.map_det]
      have hdet : IsUnit A.det := isUnit_iff_ne_zero.mpr fun h0 ↦ by
        apply h.ne_zero
        rw [← hdet_eq, h0, map_zero]
      have hmul : M * ratComplexSubfield.subtype.mapMatrix A⁻¹ = 1 := by
        rw [← hmap, ← map_mul ratComplexSubfield.subtype.mapMatrix A A⁻¹,
          Matrix.mul_nonsing_inv A hdet, map_one]
      have hinv_eq : M⁻¹ = ratComplexSubfield.subtype.mapMatrix A⁻¹ :=
        Matrix.inv_eq_right_inv hmul
      intro i j
      rw [hinv_eq]
      exact (A⁻¹ i j).2
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
      exact fun _ _ ↦ ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
  mem_boxAdd := fun _ _ _ _ _ _ hx hy ↦ RealInterval.mem_add hx hy
  mem_boxMul := fun _ _ _ _ _ _ hx hy ↦ RealInterval.mem_mul hx hy
  mem_boxInvPos := by
    intro u hu0 hu1 r hr
    classical
    dsimp only [ratBoxInvPos]
    rw [dite_eq_left_of_eq_true (eq_true hr)]
    by_cases hex : ∃ qr : ℚ, (qr : ℝ) = r
    · rw [dite_eq_left_of_eq_true (eq_true hex)]
      simp
    · rw [dite_eq_right_of_eq_false (eq_false hex)]
      exact (RealInterval.mem_ofMidRad_iff _ _ _ _).mpr
        (by simp only [sub_self, abs_zero]; positivity)
  mem_boxMid := fun _ _ I ↦ I.mem_lo
  boxAdd_bound := by
    rintro u hu0 _ M hM I J _ _
    rw [RealInterval.add_lo, RealInterval.add_hi]
    have hnonneg : 0 ≤ M * u := mul_nonneg (by linarith) hu0.le
    exact ⟨by linarith, by linarith⟩
  boxMul_bound := by
    rintro u hu0 _ M₁ M₂ _ _ I J _ _
    have hnonneg : 0 ≤ max 1 (M₁ * M₂) * u :=
      mul_nonneg (le_trans zero_le_one (le_max_left _ _)) hu0.le
    exact ⟨by linarith, by linarith⟩
  boxInvPos_bound := by
    intro u hu0 hu1 r hr z hz
    classical
    dsimp only [ratBoxInvPos] at hz
    rw [dite_eq_left_of_eq_true (eq_true hr)] at hz
    by_cases hex : ∃ qr : ℚ, (qr : ℝ) = r
    · rw [dite_eq_left_of_eq_true (eq_true hex)] at hz
      simp only [RealInterval.mem_singleton] at hz
      subst hz
      simpa using (mul_pos (inv_pos.mpr hr) hu0).le
    · rw [dite_eq_right_of_eq_false (eq_false hex)] at hz
      rw [RealInterval.mem_ofMidRad_iff] at hz
      linarith [mul_pos (inv_pos.mpr hr) hu0]
  approxMatInv_bound := by
    intro n u hu0 hu1 M hdet
    classical
    dsimp only [ratApproxMatInv]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hdet), sub_self, realInfMatNorm_def,
      complexMatCLM_zero, norm_zero]
    exact hu0.le

/-- `rationalExactModel.boxAdd` computes exact interval addition `I.add J`. -/
@[simp]
theorem rationalExactModel_boxAdd (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (I J : RealInterval) :
    rationalExactModel.boxAdd u hu0 hu1 I J = I.add J := by rfl

/-- `rationalExactModel.boxMul` computes exact interval multiplication `I.mul J`. -/
@[simp]
theorem rationalExactModel_boxMul (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (I J : RealInterval) :
    rationalExactModel.boxMul u hu0 hu1 I J = I.mul J := by rfl

/-- `rationalExactModel.boxMid` selects the lower endpoint `I.lo`. -/
@[simp]
theorem rationalExactModel_boxMid (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (I : RealInterval) :
    rationalExactModel.boxMid u hu0 hu1 I = I.lo := by rfl

/-- On positive rational inputs `(q : ℝ)`, `rationalExactModel.boxInvPos` returns the exact
singleton `(q : ℝ)⁻¹`. -/
@[simp]
theorem rationalExactModel_boxInvPos_rat (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) {q : ℚ}
    (hq : 0 < (q : ℝ)) :
    rationalExactModel.boxInvPos u hu0 hu1 (q : ℝ) = RealInterval.singleton (q : ℝ)⁻¹ := by
  classical
  have hex : ∃ qr : ℚ, (qr : ℝ) = (q : ℝ) := ⟨q, rfl⟩
  dsimp only [rationalExactModel, ratBoxInvPos]
  rw [dite_eq_left_of_eq_true (eq_true hq), dite_eq_left_of_eq_true (eq_true hex)]

/-- On nonsingular matrices, `rationalExactModel.approxMatInv` returns the exact inverse `M⁻¹`. -/
theorem rationalExactModel_approxMatInv_of_isUnit {n : ℕ} (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1)
    {M : Matrix (Fin n) (Fin n) ℂ} (hM : IsUnit M.det) :
    rationalExactModel.approxMatInv u hu0 hu1 M = M⁻¹ := by
  classical
  dsimp only [rationalExactModel, ratApproxMatInv]
  exact ite_eq_left_of_eq_true _ _ (eq_true hM)

end ConcreteModels

end

end Papers.arxiv_2401_17973
