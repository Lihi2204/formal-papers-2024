module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Dahinden, Liang Jin, "On the causal
   discontinuity of Morse spacetimes", arXiv:2402.16571, https://arxiv.org/abs/2402.16571v1, DOI:
   https://doi.org/10.4310/ATMP.250611221012. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lorentzian.MorseSpacetime.Causality
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Notation

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace

/-!
# Two-Dimensional Morse Spacetime Situation (`subsec:TwoDim`)

Formalizes Section 2.3 (`subsec:TwoDim`, `ll. 426--448`, `2DCones.png`), 2D scaling invariance
(`c^2 f` / `λ f`, `ll. 256, 430`), `lem:zetatheta` (`ζ = 2`, `θ = π / 4`), and the AM--GM
thresholds (`two_mul_sqrt_div_add_one_le_one`, `two_mul_sqrt_div_add_one_eq_one_iff`) of
`main.tex` on `EuclideanSpace ℝ (Fin 2)`.

* **Source discrepancies (`main.tex:436`)**: writes `A_±`'s charpoly as `b - λ cos θ (b + 1) + λ^2`
  (matching `(-A_±).charpoly`) and discriminant `cos^2 θ (b + 1) - 4 b` (witnessed at `b = 8`).
-/

@[expose] public section
noncomputable section

open Bundle Filter Lorentzian Manifold Matrix Polynomial Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace Papers.arxiv_2402_16571

/-! ### 1. Two-Dimensional Quadratic Morse Model, Scaling, and Cone Angle -/

/-- The 2D quadratic Morse function `x ↦ (-1 / 2) * (x 0 ^ 2 + b * x 1 ^ 2)` (`main.tex:429`). -/
def twoDimMorseFun (b : ℝ) : EuclideanSpace ℝ (Fin 2) → ℝ := Lorentzian.quadraticMorseFun ![-1, -b]
theorem twoDimMorseFun_def (b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    twoDimMorseFun b x = Lorentzian.quadraticMorseFun ![-1, -b] x := rfl
@[simp] theorem twoDimMorseFun_apply (b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    twoDimMorseFun b x = (-1 / 2 : ℝ) * (x 0 ^ 2 + b * x 1 ^ 2) := by
  rw [twoDimMorseFun_def, quadraticMorseFun_apply, Fin.sum_univ_two]; simp; ring
theorem contDiff_twoDimMorseFun (b : ℝ) {k : ℕ∞ω} : ContDiff ℝ k (twoDimMorseFun b) :=
  contDiff_quadraticMorseFun ![-1, -b]
theorem mgradient_twoDimMorseFun (b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    mgradient (𝓡 2) (twoDimMorseFun b) x = !₂[-x 0, -b * x 1] := by
  rw [twoDimMorseFun, mgradient_quadraticMorseFun]
  change (WithLp.toLp 2 (fun i : Fin 2 ↦ ![-1, -b] i * x i) : EuclideanSpace ℝ (Fin 2)) = _
  ext i; fin_cases i <;> simp
theorem mgradient_twoDimMorseFun_eq_mulVec (b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    mgradient (𝓡 2) (twoDimMorseFun b) x = WithLp.toLp 2 (-(!![(1 : ℝ), 0; 0, b] *ᵥ x.ofLp)) := by
  rw [mgradient_twoDimMorseFun]; change (!₂[-x 0, -b * x 1] : EuclideanSpace ℝ (Fin 2)) = _
  ext i; fin_cases i <;> simp [dotProduct, Fin.sum_univ_two]
private theorem inner_fromTangentSpace_self {x : EuclideanSpace ℝ (Fin 2)}
    (v : TangentSpace (𝓡 2) x) : inner ℝ v v =
      (NormedSpace.fromTangentSpace x v) 0 ^ 2 + (NormedSpace.fromTangentSpace x v) 1 ^ 2 := by
  rw [inner_tangentSpace_vectorSpace, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [Fin.isValue, RCLike.inner_apply, conj_trivial]; ring
private theorem norm_sq_mgradient_twoDimMorseFun (b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖mgradient (𝓡 2) (twoDimMorseFun b) x‖ ^ 2 = x 0 ^ 2 + (b * x 1) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fromTangentSpace_self, mgradient_twoDimMorseFun]
  change (-x 0) ^ 2 + (-b * x 1) ^ 2 = x 0 ^ 2 + (b * x 1) ^ 2; ring
theorem mvfderiv_twoDimMorseFun_apply (b : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (v : TangentSpace (𝓡 2) x) : mvfderiv (𝓡 2) (twoDimMorseFun b) x v =
      -(x 0 * (NormedSpace.fromTangentSpace x v) 0 +
        b * x 1 * (NormedSpace.fromTangentSpace x v) 1) := by
  rw [twoDimMorseFun, mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, fderiv_quadraticMorseFun_apply, Fin.sum_univ_two]; simp; ring
theorem isBoundaryFreeMorse_twoDimMorseFun {b : ℝ} (hb : b ≠ 0) :
    IsBoundaryFreeMorse (𝓡 2) (twoDimMorseFun b) :=
  isBoundaryFreeMorse_quadraticMorseFun fun i ↦ by fin_cases i <;> [norm_num; simp [hb]]

/-- Index and coindex at `0`: `(2, 0)` for `0 < b` (cap) and `(1, 1)` for `b < 0` (trousers). -/
theorem manifoldMorseIndex_twoDimMorseFun_zero_of_pos {b : ℝ} (hb : 0 < b) :
    manifoldMorseIndex (𝓡 2) (twoDimMorseFun b) 0 = 2 := by
  rw [twoDimMorseFun, manifoldMorseIndex_quadraticMorseFun_zero,
    show {i : Fin 2 | (![-1, -b] : Fin 2 → ℝ) i < 0} = univ by ext i; fin_cases i <;> simp [hb],
    ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
theorem morseCoindex_twoDimMorseFun_zero_of_pos {b : ℝ} (hb : 0 < b) :
    morseCoindex (𝓡 2) (twoDimMorseFun b) 0 = 0 := by
  rw [twoDimMorseFun, morseCoindex_quadraticMorseFun_zero,
    show {i : Fin 2 | (0 : ℝ) < ![-1, -b] i} = ∅ by ext i; fin_cases i <;> simp [hb.le],
    ncard_empty]
theorem manifoldMorseIndex_twoDimMorseFun_zero_of_neg {b : ℝ} (hb : b < 0) :
    manifoldMorseIndex (𝓡 2) (twoDimMorseFun b) 0 = 1 := by
  rw [twoDimMorseFun, manifoldMorseIndex_quadraticMorseFun_zero,
    show {i : Fin 2 | (![-1, -b] : Fin 2 → ℝ) i < 0} = {0} by ext i; fin_cases i <;> simp [hb.le],
    ncard_singleton]
theorem morseCoindex_twoDimMorseFun_zero_of_neg {b : ℝ} (hb : b < 0) :
    morseCoindex (𝓡 2) (twoDimMorseFun b) 0 = 1 := by
  rw [twoDimMorseFun, morseCoindex_quadraticMorseFun_zero,
    show {i : Fin 2 | (0 : ℝ) < ![-1, -b] i} = {1} by ext i; fin_cases i <;> simp [hb],
    ncard_singleton]

/-- Scaling invariance (`c^2 f` / `lam • f`, `main.tex:256, 430`) and `lem:zetatheta` (`ζ = 2`). -/
theorem isMorseFutureTimelikeVector_const_sq_smul_twoDimMorseFun_iff {b ζ c : ℝ} (hc : c ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) (v : TangentSpace (𝓡 2) x) :
    IsMorseFutureTimelikeVector (𝓡 2) (c ^ 2 • twoDimMorseFun b) ζ x v ↔
      IsMorseFutureTimelikeVector (𝓡 2) (twoDimMorseFun b) ζ x v :=
  isMorseFutureTimelikeVector_const_sq_smul_iff hc v
theorem mem_morseFuture_const_sq_smul_twoDimMorseFun_iff {b ζ c : ℝ} (hc : c ≠ 0)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    y ∈ morseFuture (𝓡 2) (c ^ 2 • twoDimMorseFun b) ζ x ↔
      y ∈ morseFuture (𝓡 2) (twoDimMorseFun b) ζ x := mem_morseFuture_const_sq_smul_iff hc x y
theorem isMorseFutureTimelikeVector_pos_smul_twoDimMorseFun_iff {b ζ lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin 2)) (v : TangentSpace (𝓡 2) x) :
    IsMorseFutureTimelikeVector (𝓡 2) (lam • twoDimMorseFun b) ζ x v ↔
      IsMorseFutureTimelikeVector (𝓡 2) (twoDimMorseFun b) ζ x v :=
  isMorseFutureTimelikeVector_pos_smul_iff hlam v
theorem isMorseFutureTimelikeVector_neg_smul_twoDimMorseFun_iff {b ζ lam : ℝ} (hlam : lam < 0)
    (x : EuclideanSpace ℝ (Fin 2)) (v : TangentSpace (𝓡 2) x) :
    IsMorseFutureTimelikeVector (𝓡 2) (lam • twoDimMorseFun b) ζ x v ↔
      IsMorsePastTimelikeVector (𝓡 2) (twoDimMorseFun b) ζ x v :=
  isMorseFutureTimelikeVector_neg_smul_iff hlam v
theorem isMorseTimelikeVector_twoDimMorseFun_zeta_two_iff_angle (b : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (v : TangentSpace (𝓡 2) x) :
    IsMorseTimelikeVector (𝓡 2) (twoDimMorseFun b) 2 x v ↔
      InnerProductGeometry.angle v (mgradient (𝓡 2) (twoDimMorseFun b) x) < Real.pi / 4 ∨
        3 * Real.pi / 4 < InnerProductGeometry.angle v (mgradient (𝓡 2) (twoDimMorseFun b) x) :=
  isMorseTimelikeVector_zeta_two_iff_angle (twoDimMorseFun b) x v
theorem isMorseFutureTimelikeVector_twoDimMorseFun_zeta_two_iff_angle (b : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (v : TangentSpace (𝓡 2) x) :
    IsMorseFutureTimelikeVector (𝓡 2) (twoDimMorseFun b) 2 x v ↔
      InnerProductGeometry.angle v (mgradient (𝓡 2) (twoDimMorseFun b) x) < Real.pi / 4 :=
  isMorseFutureTimelikeVector_zeta_two_iff_angle (twoDimMorseFun b) x v

/-! ### 2. Tilted Boundary Matrix, Characteristic Polynomial, Discriminant, and Errata -/

/-- The tilted boundary matrix `A_± = -Rot(±θ) diag(1, b)` (`main.tex:434`). -/
def twoDimTiltMatrix (θ b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  -(!![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] * !![(1 : ℝ), 0; 0, b])
theorem twoDimTiltMatrix_def (θ b : ℝ) : twoDimTiltMatrix θ b =
    -(!![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] * !![(1 : ℝ), 0; 0, b]) := rfl
@[simp] theorem twoDimTiltMatrix_apply_zero_zero (θ b : ℝ) :
    twoDimTiltMatrix θ b 0 0 = -Real.cos θ := by rw [twoDimTiltMatrix_def]; simp
@[simp] theorem twoDimTiltMatrix_apply_zero_one (θ b : ℝ) :
    twoDimTiltMatrix θ b 0 1 = b * Real.sin θ := by rw [twoDimTiltMatrix_def]; simp [mul_comm]
@[simp] theorem twoDimTiltMatrix_apply_one_zero (θ b : ℝ) :
    twoDimTiltMatrix θ b 1 0 = -Real.sin θ := by rw [twoDimTiltMatrix_def]; simp
@[simp] theorem twoDimTiltMatrix_apply_one_one (θ b : ℝ) :
    twoDimTiltMatrix θ b 1 1 = -b * Real.cos θ := by rw [twoDimTiltMatrix_def]; simp [mul_comm]
theorem twoDimTiltMatrix_mulVec (θ b : ℝ) (v : Fin 2 → ℝ) : twoDimTiltMatrix θ b *ᵥ v =
    ![-Real.cos θ * v 0 + b * Real.sin θ * v 1, -Real.sin θ * v 0 - b * Real.cos θ * v 1] := by
  ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg, mul_assoc]
@[simp] theorem trace_twoDimTiltMatrix (θ b : ℝ) :
    (twoDimTiltMatrix θ b).trace = -((b + 1) * Real.cos θ) := by
  rw [Matrix.trace_fin_two, twoDimTiltMatrix_apply_zero_zero, twoDimTiltMatrix_apply_one_one]; ring
@[simp] theorem det_twoDimTiltMatrix (θ b : ℝ) : (twoDimTiltMatrix θ b).det = b := by
  rw [Matrix.det_fin_two, twoDimTiltMatrix_apply_zero_zero, twoDimTiltMatrix_apply_zero_one,
    twoDimTiltMatrix_apply_one_zero, twoDimTiltMatrix_apply_one_one]
  linear_combination b * Real.cos_sq_add_sin_sq θ

/-- Characteristic polynomials of `twoDimTiltMatrix θ b` and `-twoDimTiltMatrix θ b`. -/
theorem charpoly_twoDimTiltMatrix (θ b : ℝ) : (twoDimTiltMatrix θ b).charpoly =
    Polynomial.X ^ 2 + Polynomial.C ((b + 1) * Real.cos θ) * Polynomial.X + Polynomial.C b := by
  rw [Matrix.charpoly_fin_two, trace_twoDimTiltMatrix, det_twoDimTiltMatrix, map_neg, neg_mul,
    sub_neg_eq_add]
theorem charpoly_neg_twoDimTiltMatrix (θ b : ℝ) : (-twoDimTiltMatrix θ b).charpoly =
    Polynomial.X ^ 2 - Polynomial.C ((b + 1) * Real.cos θ) * Polynomial.X + Polynomial.C b := by
  rw [Matrix.charpoly_fin_two, Matrix.trace_neg, trace_twoDimTiltMatrix, neg_neg, Matrix.det_neg,
    Fintype.card_fin, neg_one_pow_two, one_mul, det_twoDimTiltMatrix]

/-- The discriminant `(b + 1) ^ 2 * cos θ ^ 2 - 4 * b` of `charpoly_twoDimTiltMatrix`. -/
def twoDimTiltDiscriminant (θ b : ℝ) : ℝ := (b + 1) ^ 2 * Real.cos θ ^ 2 - 4 * b
theorem twoDimTiltDiscriminant_def (θ b : ℝ) :
    twoDimTiltDiscriminant θ b = (b + 1) ^ 2 * Real.cos θ ^ 2 - 4 * b := rfl

/-- AM--GM thresholds `2 * √b / (b + 1) ≤ |cos θ|` and `< |cos θ|` (`main.tex:437--438`). -/
theorem twoDimTiltDiscriminant_nonneg_iff {θ b : ℝ} (hb : 0 < b) :
    0 ≤ twoDimTiltDiscriminant θ b ↔ 2 * Real.sqrt b / (b + 1) ≤ |Real.cos θ| := by
  rw [twoDimTiltDiscriminant_def, sub_nonneg,
    show 4 * b = (2 * Real.sqrt b) ^ 2 by rw [mul_pow, Real.sq_sqrt hb.le]; norm_num,
    ← sq_abs (Real.cos θ), ← mul_pow, div_le_iff₀ (by linarith), mul_comm |Real.cos θ|]
  exact sq_le_sq₀ (by positivity) (by positivity)
theorem twoDimTiltDiscriminant_pos_iff {θ b : ℝ} (hb : 0 < b) :
    0 < twoDimTiltDiscriminant θ b ↔ 2 * Real.sqrt b / (b + 1) < |Real.cos θ| := by
  rw [twoDimTiltDiscriminant_def, sub_pos,
    show 4 * b = (2 * Real.sqrt b) ^ 2 by rw [mul_pow, Real.sq_sqrt hb.le]; norm_num,
    ← sq_abs (Real.cos θ), ← mul_pow, div_lt_iff₀ (by linarith), mul_comm |Real.cos θ|]
  exact sq_lt_sq₀ (by positivity) (by positivity)
theorem two_mul_sqrt_div_add_one_le_one {b : ℝ} (hb : 0 < b) : 2 * Real.sqrt b / (b + 1) ≤ 1 := by
  rw [div_le_one (by linarith)]; linarith [sq_nonneg (Real.sqrt b - 1), Real.sq_sqrt hb.le]
theorem two_mul_sqrt_div_add_one_eq_one_iff {b : ℝ} (hb : 0 < b) :
    2 * Real.sqrt b / (b + 1) = 1 ↔ b = 1 := by
  rw [div_eq_one_iff_eq (by linarith : b + 1 ≠ 0)]
  refine ⟨fun heq ↦ ?_, fun h ↦ by subst h; norm_num⟩
  have hs : Real.sqrt b = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [Real.sq_sqrt hb.le]))
  nlinarith [Real.sq_sqrt hb.le]
theorem twoDimTiltDiscriminant_pi_div_four (b : ℝ) :
    twoDimTiltDiscriminant (Real.pi / 4) b = (b ^ 2 - 6 * b + 1) / 2 := by
  rw [twoDimTiltDiscriminant_def, Real.cos_pi_div_four, div_pow, Real.sq_sqrt zero_le_two]; ring
theorem twoDimTiltDiscriminant_pi_div_four_pos {b : ℝ} (hb : 3 + 2 * Real.sqrt 2 < b) :
    0 < twoDimTiltDiscriminant (Real.pi / 4) b := by
  rw [twoDimTiltDiscriminant_pi_div_four]
  have hsq := sq_lt_sq' (by linarith [Real.sqrt_nonneg 2]) (by linarith : 2 * Real.sqrt 2 < b - 3)
  nlinarith [show (2 * Real.sqrt 2) ^ 2 = 8 by rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num]
theorem twoDimTiltDiscriminant_pi_div_four_pos_of_ge_eight {b : ℝ} (hb : 8 ≤ b) :
    0 < twoDimTiltDiscriminant (Real.pi / 4) b :=
  twoDimTiltDiscriminant_pi_div_four_pos
    (by nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2])
/-- Distinct real eigenvalues and linearly independent eigenvectors of `twoDimTiltMatrix θ b`. -/
theorem exists_distinct_eigenpairs_twoDimTiltMatrix {θ b : ℝ} (hb : 0 < b)
    (hcos : 2 * Real.sqrt b / (b + 1) < |Real.cos θ|) :
    ∃ (μ₁ μ₂ : ℝ) (v₁ v₂ : Fin 2 → ℝ), μ₁ ≠ μ₂ ∧ (twoDimTiltMatrix θ b).charpoly.IsRoot μ₁ ∧
      (twoDimTiltMatrix θ b).charpoly.IsRoot μ₂ ∧ twoDimTiltMatrix θ b *ᵥ v₁ = μ₁ • v₁ ∧
      twoDimTiltMatrix θ b *ᵥ v₂ = μ₂ • v₂ ∧ v₁ ≠ 0 ∧ v₂ ≠ 0 ∧ LinearIndependent ℝ ![v₁, v₂] := by
  have hdisc := (twoDimTiltDiscriminant_pos_iff hb).2 hcos
  have hb_ne : b ≠ 1 := by rintro rfl; have := Real.abs_cos_le_one θ; norm_num at hcos; linarith
  have hli : ∀ {l₁ l₂ : ℝ} {w₁ w₂ : Fin 2 → ℝ}, l₁ ≠ l₂ → twoDimTiltMatrix θ b *ᵥ w₁ = l₁ • w₁ →
      twoDimTiltMatrix θ b *ᵥ w₂ = l₂ • w₂ → w₁ ≠ 0 → w₂ ≠ 0 → LinearIndependent ℝ ![w₁, w₂] := by
    intro l₁ l₂ w₁ w₂ hl hw₁ hw₂ hw₁0 hw₂0; rw [Fintype.linearIndependent_iff]; intro c hc
    have h1 : c 0 • w₁ + c 1 • w₂ = 0 := by simpa [Fin.sum_univ_two] using hc
    have h2 : c 0 • (l₁ • w₁) + c 1 • (l₂ • w₂) = 0 := by
      simpa [mulVec_add, mulVec_smul, hw₁, hw₂] using congrArg (twoDimTiltMatrix θ b *ᵥ ·) h1
    have hsub : (c 0 * (l₁ - l₂)) • w₁ = 0 := by
      rw [show (c 0 * (l₁ - l₂)) • w₁ = c 0 • (l₁ • w₁) + c 1 • (l₂ • w₂) -
        l₂ • (c 0 • w₁ + c 1 • w₂) by ext i; simp; ring, h2, h1, smul_zero, sub_zero]
    have hc0 := (mul_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hw₁0)).resolve_right
      (sub_ne_zero.2 hl)
    have hc1 : c 1 = 0 := (smul_eq_zero.mp (by simpa [hc0] using h1)).resolve_right hw₂0
    intro i; fin_cases i <;> assumption
  have hroot : ∀ μ : ℝ, μ ^ 2 + (b + 1) * Real.cos θ * μ + b = 0 →
      (twoDimTiltMatrix θ b).charpoly.IsRoot μ := fun μ hμ ↦ by
    rw [Polynomial.IsRoot, charpoly_twoDimTiltMatrix]; simpa using hμ
  by_cases hsin : Real.sin θ = 0
  · have hcos_sq : Real.cos θ ^ 2 = 1 := by
      have := Real.cos_sq_add_sin_sq θ; rw [hsin] at this; linarith
    have hc0 : Real.cos θ ≠ 0 := fun hc ↦ by rw [hc] at hcos_sq; norm_num at hcos_sq
    have he1 : twoDimTiltMatrix θ b *ᵥ ![1, 0] = (-Real.cos θ) • ![1, 0] := by
      ext i; fin_cases i <;> simp [twoDimTiltMatrix_mulVec, hsin]
    have he2 : twoDimTiltMatrix θ b *ᵥ ![0, 1] = (-b * Real.cos θ) • ![0, 1] := by
      ext i; fin_cases i <;> simp [twoDimTiltMatrix_mulVec, hsin]
    have hne : -Real.cos θ ≠ -b * Real.cos θ := fun h ↦ hb_ne <|
      sub_eq_zero.mp ((mul_eq_zero.mp (by linarith : (b - 1) * Real.cos θ = 0)).resolve_right hc0)
    have hv1 : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by simpa using congrFun h 0
    have hv2 : (![0, 1] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by simpa using congrFun h 1
    exact ⟨_, _, _, _, hne, hroot _ (by nlinarith), hroot _ (by nlinarith), he1, he2, hv1, hv2,
      hli hne he1 he2 hv1 hv2⟩
  · let Δ := twoDimTiltDiscriminant θ b
    let μ₁ := (-(b + 1) * Real.cos θ - Real.sqrt Δ) / 2
    let μ₂ := (-(b + 1) * Real.cos θ + Real.sqrt Δ) / 2
    have hΔsq : Real.sqrt Δ ^ 2 = (b + 1) ^ 2 * Real.cos θ ^ 2 - 4 * b := Real.sq_sqrt hdisc.le
    have hμne : μ₁ ≠ μ₂ := fun h ↦ by dsimp [μ₁, μ₂] at h; linarith [Real.sqrt_pos.mpr hdisc]
    have hμ₁ : μ₁ ^ 2 + (b + 1) * Real.cos θ * μ₁ + b = 0 := by dsimp [μ₁]; nlinarith [hΔsq]
    have hμ₂ : μ₂ ^ 2 + (b + 1) * Real.cos θ * μ₂ + b = 0 := by dsimp [μ₂]; nlinarith [hΔsq]
    have heig : ∀ μ, μ ^ 2 + (b + 1) * Real.cos θ * μ + b = 0 →
        twoDimTiltMatrix θ b *ᵥ ![μ + b * Real.cos θ, -Real.sin θ] =
          μ • ![μ + b * Real.cos θ, -Real.sin θ] := fun μ hμ ↦ by
      ext i; fin_cases i <;> dsimp <;>
        simp only [twoDimTiltMatrix_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
        [nlinarith [hμ, Real.cos_sq_add_sin_sq θ]; ring]
    have hv : ∀ μ, (![μ + b * Real.cos θ, -Real.sin θ] : Fin 2 → ℝ) ≠ 0 :=
      fun μ h ↦ hsin (by simpa using congrFun h 1)
    exact ⟨μ₁, μ₂, _, _, hμne, hroot μ₁ hμ₁, hroot μ₂ hμ₂, heig μ₁ hμ₁, heig μ₂ hμ₂, hv μ₁,
      hv μ₂, hli hμne (heig μ₁ hμ₁) (heig μ₂ hμ₂) (hv μ₁) (hv μ₂)⟩
theorem exists_distinct_eigenpairs_twoDimTiltMatrix_pi_div_four {b : ℝ}
    (hb : 3 + 2 * Real.sqrt 2 < b) :
    ∃ (μ₁ μ₂ : ℝ) (v₁ v₂ : Fin 2 → ℝ), μ₁ ≠ μ₂ ∧
      (twoDimTiltMatrix (Real.pi / 4) b).charpoly.IsRoot μ₁ ∧
      (twoDimTiltMatrix (Real.pi / 4) b).charpoly.IsRoot μ₂ ∧
      twoDimTiltMatrix (Real.pi / 4) b *ᵥ v₁ = μ₁ • v₁ ∧
      twoDimTiltMatrix (Real.pi / 4) b *ᵥ v₂ = μ₂ • v₂ ∧
      v₁ ≠ 0 ∧ v₂ ≠ 0 ∧ LinearIndependent ℝ ![v₁, v₂] :=
  have hbpos : 0 < b := by linarith [Real.sqrt_nonneg 2]
  exists_distinct_eigenpairs_twoDimTiltMatrix hbpos
    ((twoDimTiltDiscriminant_pos_iff hbpos).1 (twoDimTiltDiscriminant_pi_div_four_pos hb))
theorem exists_distinct_eigenpairs_twoDimTiltMatrix_pi_div_four_of_ge_eight {b : ℝ} (hb : 8 ≤ b) :
    ∃ (μ₁ μ₂ : ℝ) (v₁ v₂ : Fin 2 → ℝ), μ₁ ≠ μ₂ ∧
      (twoDimTiltMatrix (Real.pi / 4) b).charpoly.IsRoot μ₁ ∧
      (twoDimTiltMatrix (Real.pi / 4) b).charpoly.IsRoot μ₂ ∧
      twoDimTiltMatrix (Real.pi / 4) b *ᵥ v₁ = μ₁ • v₁ ∧
      twoDimTiltMatrix (Real.pi / 4) b *ᵥ v₂ = μ₂ • v₂ ∧
      v₁ ≠ 0 ∧ v₂ ≠ 0 ∧ LinearIndependent ℝ ![v₁, v₂] :=
  exists_distinct_eigenpairs_twoDimTiltMatrix_pi_div_four
    (by nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2])

/-- Erratum witnesses (`main.tex:436`): charpoly linear sign and missing `(b + 1)^2` square. -/
theorem erratum_twoDim_charpoly_sign_false : (twoDimTiltMatrix (Real.pi / 4) 8).charpoly ≠
    Polynomial.X ^ 2 - Polynomial.C (9 * Real.cos (Real.pi / 4)) * Polynomial.X +
      Polynomial.C 8 := by
  intro h; have hc := congrArg (fun p : ℝ[X] ↦ p.coeff 1) h; rw [charpoly_twoDimTiltMatrix] at hc
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    Polynomial.coeff_C_mul_X] at hc; norm_num at hc; nlinarith [Real.sqrt_pos.mpr zero_lt_two]
theorem erratum_twoDim_discriminant_missing_sq_false :
    Real.cos (Real.pi / 4) ^ 2 * (8 + 1) - 4 * 8 < 0 ∧
      0 < twoDimTiltDiscriminant (Real.pi / 4) 8 := by
  refine ⟨?_, twoDimTiltDiscriminant_pi_div_four_pos_of_ge_eight le_rfl⟩
  rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt zero_le_two]; norm_num

/-! ### 3. Tilted Cone Spanning and the `b = 1` Logarithmic Spiral -/

private theorem cos_pos_of_Ioo {θ : ℝ} (hθ : θ ∈ Ioo 0 (Real.pi / 2)) : 0 < Real.cos θ :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
private theorem sin_pos_of_Ioo {θ : ℝ} (hθ : θ ∈ Ioo 0 (Real.pi / 2)) : 0 < Real.sin θ :=
  Real.sin_pos_of_mem_Ioo ⟨hθ.1, by linarith [Real.pi_pos, hθ.2]⟩
private theorem zeta_two_pi_div_four_setup {b : ℝ} (hb : 3 + 2 * Real.sqrt 2 < b) :
    1 < b ∧ Real.pi / 4 ∈ Ioo 0 (Real.pi / 2) ∧ (1 : ℝ) / Real.cos (Real.pi / 4) ^ 2 = 2 := by
  have hrt : 1 < Real.sqrt 2 := by nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
  refine ⟨by linarith, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
  rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt zero_le_two]; norm_num

/-- Future-timelike vectors are strictly positive combinations of `A_- x` and `A_+ x`
(`main.tex:434--435`). -/
theorem isMorseFutureTimelikeVector_twoDimMorseFun_iff_pos_comb {b θ : ℝ} (hb : 0 < b)
    (hθ : θ ∈ Ioo 0 (Real.pi / 2)) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0)
    (v : TangentSpace (𝓡 2) x) :
    IsMorseFutureTimelikeVector (𝓡 2) (twoDimMorseFun b) (1 / Real.cos θ ^ 2) x v ↔
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ NormedSpace.fromTangentSpace x v =
        c₁ • WithLp.toLp 2 (twoDimTiltMatrix (-θ) b *ᵥ x.ofLp) +
          c₂ • WithLp.toLp 2 (twoDimTiltMatrix θ b *ᵥ x.ofLp) := by
  have hc := cos_pos_of_Ioo hθ; have hs := sin_pos_of_Ioo hθ
  have hg : 0 < (-x 0) ^ 2 + (-b * x 1) ^ 2 := by
    by_contra hle; have hsq : (-x 0) ^ 2 + (-b * x 1) ^ 2 = 0 :=
      le_antisymm (not_lt.mp hle) (by positivity)
    exact hx (by ext i; fin_cases i <;> simp [show x 0 = 0 by nlinarith [sq_nonneg (-b * x 1)],
      (mul_eq_zero.mp (show b * x 1 = 0 by nlinarith [sq_nonneg (-x 0)])).resolve_left hb.ne'])
  have h1 : ∀ (c s g0 g1 w0 w1 : ℝ), 0 < c → 0 < s → c ^ 2 + s ^ 2 = 1 → 0 < g0 ^ 2 + g1 ^ 2 →
      (((g0 ^ 2 + g1 ^ 2) * (w0 ^ 2 + w1 ^ 2) - (1 / c ^ 2) * (g0 * w0 + g1 * w1) *
          (g0 * w0 + g1 * w1) < 0 ∧ 0 < g0 * w0 + g1 * w1) ↔
        ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
          w0 = c₁ * (c * g0 + s * g1) + c₂ * (c * g0 - s * g1) ∧
          w1 = c₁ * (-s * g0 + c * g1) + c₂ * (s * g0 + c * g1)) := by
    intro c s g0 g1 w0 w1 hc' hs' hcs hgg
    let ip := g0 * w0 + g1 * w1; let cp := g0 * w1 - g1 * w0
    let d₁ := c * cp + s * ip; let d₂ := s * ip - c * cp; let D := 2 * s * c * (g0 ^ 2 + g1 ^ 2)
    have hD : 0 < D := by positivity
    have hbil : c ^ 2 * ((g0 ^ 2 + g1 ^ 2) * (w0 ^ 2 + w1 ^ 2) - (1 / c ^ 2) * ip * ip) =
        -(d₁ * d₂) := by
      have : (g0 ^ 2 + g1 ^ 2) * (w0 ^ 2 + w1 ^ 2) = ip ^ 2 + cp ^ 2 := by dsimp [ip, cp]; ring
      rw [this]; field_simp [hc'.ne']; dsimp [d₁, d₂]; linear_combination ip ^ 2 * hcs
    have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc'
    refine ⟨fun ⟨hl, hip⟩ ↦ ?_, fun ⟨c₁, c₂, hc₁, hc₂, hw0, hw1⟩ ↦ ?_⟩
    · have hmul : 0 < d₁ * d₂ := by linarith [mul_neg_of_pos_of_neg hc2 hl]
      have hsum : 0 < d₁ + d₂ := by
        rw [show d₁ + d₂ = 2 * s * ip by dsimp [d₁, d₂]; ring]; positivity
      have hd1 : 0 < d₁ := by
        by_contra h; exact (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) (by linarith)).not_gt hmul
      have hd2 : 0 < d₂ := pos_of_mul_pos_right hmul hd1.le
      refine ⟨d₂ / D, d₁ / D, div_pos hd2 hD, div_pos hd1 hD, ?_, ?_⟩ <;>
        (field_simp [hD.ne']; dsimp [D, d₁, d₂, ip, cp]; ring)
    · have hd1 : d₁ = c₂ * D := by dsimp [d₁, D, ip, cp]; rw [hw0, hw1]; ring
      have hd2 : d₂ = c₁ * D := by dsimp [d₂, D, ip, cp]; rw [hw0, hw1]; ring
      have hmul : 0 < d₁ * d₂ := by rw [hd1, hd2]; positivity
      have hip_pos : 0 < ip * (2 * s) := by
        rw [show ip * (2 * s) = d₁ + d₂ by dsimp [d₁, d₂]; ring, hd1, hd2]; positivity
      exact ⟨neg_of_mul_neg_right (by linarith [hbil]) hc2.le,
        pos_of_mul_pos_left hip_pos (by positivity)⟩
  rw [isMorseFutureTimelikeVector_iff, morseLorentzianBilin_apply, norm_sq_mgradient_twoDimMorseFun,
    inner_fromTangentSpace_self, mvfderiv_twoDimMorseFun_apply,
    show -(x 0 * (NormedSpace.fromTangentSpace x v) 0 +
      b * x 1 * (NormedSpace.fromTangentSpace x v) 1) =
      -x 0 * (NormedSpace.fromTangentSpace x v) 0 +
        -b * x 1 * (NormedSpace.fromTangentSpace x v) 1 by ring,
    show x 0 ^ 2 + (b * x 1) ^ 2 = (-x 0) ^ 2 + (-b * x 1) ^ 2 by ring,
    h1 (Real.cos θ) (Real.sin θ) (-x 0) (-b * x 1) ((NormedSpace.fromTangentSpace x v) 0)
      ((NormedSpace.fromTangentSpace x v) 1) hc hs (Real.cos_sq_add_sin_sq θ) hg]
  refine exists₂_congr fun c₁ c₂ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [PiLp.ext_iff, Fin.forall_fin_two]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, twoDimTiltMatrix_mulVec, Real.cos_neg,
    Real.sin_neg, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> rintro ⟨ha, hb'⟩ <;> exact ⟨by linarith, by linarith⟩
theorem isMorseFutureTimelikeVector_twoDimMorseFun_zeta_two_iff_pos_comb {b : ℝ} (hb : 0 < b)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) (v : TangentSpace (𝓡 2) x) :
    IsMorseFutureTimelikeVector (𝓡 2) (twoDimMorseFun b) 2 x v ↔
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ NormedSpace.fromTangentSpace x v =
        c₁ • WithLp.toLp 2 (twoDimTiltMatrix (-(Real.pi / 4)) b *ᵥ x.ofLp) +
          c₂ • WithLp.toLp 2 (twoDimTiltMatrix (Real.pi / 4) b *ᵥ x.ofLp) := by
  simpa only [show (1 : ℝ) / Real.cos (Real.pi / 4) ^ 2 = 2 by
      rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt zero_le_two]; norm_num] using
    isMorseFutureTimelikeVector_twoDimMorseFun_iff_pos_comb
      (θ := Real.pi / 4) hb ⟨by positivity, by linarith [Real.pi_pos]⟩ hx v

/-- The logarithmic spiral integrating `twoDimTiltMatrix θ 1` at `b = 1` (`main.tex:438`). -/
def twoDimLogSpiral (θ r₀ t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (r₀ * Real.exp (-Real.cos θ * t)) • !₂[Real.cos (-Real.sin θ * t), Real.sin (-Real.sin θ * t)]
theorem twoDimLogSpiral_def (θ r₀ t : ℝ) : twoDimLogSpiral θ r₀ t = (r₀ * Real.exp
    (-Real.cos θ * t)) • !₂[Real.cos (-Real.sin θ * t), Real.sin (-Real.sin θ * t)] := rfl
theorem hasDerivAt_twoDimLogSpiral (θ r₀ t : ℝ) : HasDerivAt (twoDimLogSpiral θ r₀)
    (WithLp.toLp 2 (twoDimTiltMatrix θ 1 *ᵥ (twoDimLogSpiral θ r₀ t).ofLp)) t := by
  have hamp : HasDerivAt (fun s ↦ r₀ * Real.exp (-Real.cos θ * s))
      (-Real.cos θ * (r₀ * Real.exp (-Real.cos θ * t))) t := by
    simpa [mul_comm, mul_assoc, mul_left_comm] using
      (((hasDerivAt_id t).const_mul (-Real.cos θ)).exp).const_mul r₀
  have harg : HasDerivAt (fun s ↦ -Real.sin θ * s) (-Real.sin θ) t := by
    simpa using (hasDerivAt_id t).const_mul (-Real.sin θ)
  refine ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv).hasFDerivAt
    |>.comp_hasDerivAt t (hasDerivAt_pi.mpr fun i ↦ ?_); fin_cases i <;> dsimp
  · exact ((hamp.mul harg.cos).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by simp))
      |>.congr_deriv (by simp [twoDimTiltMatrix_mulVec, twoDimLogSpiral_def]; ring)
  · exact ((hamp.mul harg.sin).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by simp))
      |>.congr_deriv (by simp [twoDimTiltMatrix_mulVec, twoDimLogSpiral_def]; ring)
theorem contDiff_twoDimLogSpiral (θ r₀ : ℝ) {k : ℕ∞ω} : ContDiff ℝ k (twoDimLogSpiral θ r₀) := by
  rw [show twoDimLogSpiral θ r₀ =
      fun t ↦ (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv
        ![(r₀ * Real.exp (-Real.cos θ * t)) * Real.cos (-Real.sin θ * t),
          (r₀ * Real.exp (-Real.cos θ * t)) * Real.sin (-Real.sin θ * t)] by
      ext t i; fin_cases i <;> simp [twoDimLogSpiral_def]]
  have hamp : ContDiff ℝ k (fun t ↦ r₀ * Real.exp (-Real.cos θ * t)) :=
    contDiff_const.mul (contDiff_const.mul contDiff_id).exp
  refine (ContinuousLinearEquiv.contDiff _).comp (contDiff_pi.mpr fun i ↦ ?_); fin_cases i
  · exact hamp.mul (contDiff_const.mul contDiff_id).cos
  · exact hamp.mul (contDiff_const.mul contDiff_id).sin
theorem twoDimLogSpiral_norm_sq (θ r₀ t : ℝ) :
    ‖twoDimLogSpiral θ r₀ t‖ ^ 2 = (r₀ * Real.exp (-Real.cos θ * t)) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp only [Fin.isValue, Real.norm_eq_abs, sq_abs, twoDimLogSpiral_def, PiLp.smul_apply,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [Real.cos_sq_add_sin_sq (-Real.sin θ * t)]

/-- At `b = 1`, `twoDimLogSpiral θ' r₀` is a Morse future-timelike arc (`main.tex:438`). -/
theorem isMorseFutureArcOn_twoDimLogSpiral {ζ θ' r₀ a b : ℝ} (hcos : 0 < Real.cos θ')
    (hcone : 1 < ζ * Real.cos θ' ^ 2) (hr₀ : r₀ ≠ 0) (hab : a < b) :
    IsMorseFutureArcOn (𝓡 2) (twoDimMorseFun 1) ζ (twoDimLogSpiral θ' r₀) a b := by
  refine IsMorseFutureArcOn.of_contMDiffOn hab
    (contDiff_twoDimLogSpiral θ' r₀ (k := ∞)).contMDiff.contMDiffOn fun t ht ↦ ?_
  rw [show curveVelocityWithin (𝓡 2) (twoDimLogSpiral θ' r₀) (Icc a b) t =
        (NormedSpace.fromTangentSpace (twoDimLogSpiral θ' r₀ t)).symm
          (WithLp.toLp 2 (twoDimTiltMatrix θ' 1 *ᵥ (twoDimLogSpiral θ' r₀ t).ofLp)) by
      rw [curveVelocityWithin_eq_derivWithin,
        ((hasDerivAt_twoDimLogSpiral θ' r₀ t).hasDerivWithinAt (s := Icc a b)).derivWithin
          (uniqueDiffOn_Icc hab t ht)]; rfl,
    isMorseFutureTimelikeVector_iff, morseLorentzianBilin_apply, norm_sq_mgradient_twoDimMorseFun,
    inner_fromTangentSpace_self, mvfderiv_twoDimMorseFun_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  set x := twoDimLogSpiral θ' r₀ t
  set w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (twoDimTiltMatrix θ' 1 *ᵥ x.ofLp)
  have hxpos : 0 < x 0 ^ 2 + x 1 ^ 2 := by
    rw [show x 0 ^ 2 + x 1 ^ 2 = ‖x‖ ^ 2 by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs],
      twoDimLogSpiral_norm_sq]
    exact sq_pos_of_ne_zero (mul_ne_zero hr₀ (Real.exp_ne_zero _))
  rw [show x 0 ^ 2 + (1 * x 1) ^ 2 = x 0 ^ 2 + x 1 ^ 2 by ring,
    show w 0 ^ 2 + w 1 ^ 2 = x 0 ^ 2 + x 1 ^ 2 by
      simp only [w, twoDimTiltMatrix_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
      nlinarith [Real.cos_sq_add_sin_sq θ'],
    show -(x 0 * w 0 + 1 * x 1 * w 1) = Real.cos θ' * (x 0 ^ 2 + x 1 ^ 2) by
      simp only [w, twoDimTiltMatrix_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
      ring,
    show (x 0 ^ 2 + x 1 ^ 2) * (x 0 ^ 2 + x 1 ^ 2) - ζ * (Real.cos θ' * (x 0 ^ 2 + x 1 ^ 2)) *
        (Real.cos θ' * (x 0 ^ 2 + x 1 ^ 2)) =
        (1 - ζ * Real.cos θ' ^ 2) * (x 0 ^ 2 + x 1 ^ 2) ^ 2 by ring]
  exact ⟨mul_neg_of_neg_of_pos (sub_neg.mpr hcone) (sq_pos_of_pos hxpos), mul_pos hcos hxpos⟩
theorem isMorseFutureArcOn_twoDimLogSpiral_of_lt {θ θ' r₀ a b : ℝ}
    (hθ : θ ∈ Ioo 0 (Real.pi / 2)) (hθ' : θ' ∈ Ioo 0 θ) (hr₀ : r₀ ≠ 0) (hab : a < b) :
    IsMorseFutureArcOn (𝓡 2) (twoDimMorseFun 1)
      (1 / Real.cos θ ^ 2) (twoDimLogSpiral θ' r₀) a b := by
  have hcos_θ := cos_pos_of_Ioo hθ
  have hcos_lt : Real.cos θ < Real.cos θ' :=
    Real.strictAntiOn_cos ⟨hθ'.1.le, (hθ'.2.trans hθ.2).le.trans (half_le_self Real.pi_pos.le)⟩
      ⟨hθ.1.le, hθ.2.le.trans (half_le_self Real.pi_pos.le)⟩ hθ'.2
  exact isMorseFutureArcOn_twoDimLogSpiral (hcos_θ.trans hcos_lt)
    (by rw [one_div, inv_mul_eq_div, one_lt_div (sq_pos_of_pos hcos_θ)]
        exact sq_lt_sq' (by linarith) hcos_lt) hr₀ hab
theorem isMorseFutureArcOn_twoDimLogSpiral_zeta_two {θ' r₀ a b : ℝ}
    (hθ' : θ' ∈ Ioo 0 (Real.pi / 4)) (hr₀ : r₀ ≠ 0) (hab : a < b) :
    IsMorseFutureArcOn (𝓡 2) (twoDimMorseFun 1) 2 (twoDimLogSpiral θ' r₀) a b := by
  obtain ⟨-, hθ, hzeta⟩ := zeta_two_pi_div_four_setup (b := 9)
    (by nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2])
  simpa only [hzeta] using isMorseFutureArcOn_twoDimLogSpiral_of_lt hθ hθ' hr₀ hab
theorem twoDimLogSpiral_period_scaling (θ r₀ t : ℝ) (hsin : Real.sin θ ≠ 0) :
    twoDimLogSpiral θ r₀ (t + 2 * Real.pi / Real.sin θ) =
      Real.exp (-Real.cos θ * (2 * Real.pi / Real.sin θ)) • twoDimLogSpiral θ r₀ t := by
  rw [twoDimLogSpiral_def, twoDimLogSpiral_def,
    show -Real.sin θ * (t + 2 * Real.pi / Real.sin θ) = -Real.sin θ * t - 2 * Real.pi by
      field_simp [hsin]; ring, Real.cos_sub_two_pi, Real.sin_sub_two_pi, smul_smul,
    show -Real.cos θ * (t + 2 * Real.pi / Real.sin θ) =
      -Real.cos θ * (2 * Real.pi / Real.sin θ) + -Real.cos θ * t by ring, Real.exp_add]
  congr 1; ring

/-! ### 4. Positive Boundary Slopes, Slope Monotonicity, and Trapping Cones (`b > 1`) -/

/-- Lower positive boundary slope `m₁` of the eigenspace rays for `twoDimTiltMatrix (-θ) b`. -/
def twoDimLowerSlope (θ b : ℝ) : ℝ :=
  ((b - 1) * Real.cos θ - Real.sqrt (twoDimTiltDiscriminant θ b)) / (2 * b * Real.sin θ)
/-- Upper positive boundary slope `m₂` of the eigenspace rays for `twoDimTiltMatrix (-θ) b`. -/
def twoDimUpperSlope (θ b : ℝ) : ℝ :=
  ((b - 1) * Real.cos θ + Real.sqrt (twoDimTiltDiscriminant θ b)) / (2 * b * Real.sin θ)
theorem twoDimLowerSlope_def (θ b : ℝ) : twoDimLowerSlope θ b =
    ((b - 1) * Real.cos θ - Real.sqrt (twoDimTiltDiscriminant θ b)) / (2 * b * Real.sin θ) := rfl
theorem twoDimUpperSlope_def (θ b : ℝ) : twoDimUpperSlope θ b =
    ((b - 1) * Real.cos θ + Real.sqrt (twoDimTiltDiscriminant θ b)) / (2 * b * Real.sin θ) := rfl
theorem det_twoDimTiltMatrix_neg_slope (θ b m : ℝ) :
    Matrix.det (Matrix.of ![![1, m], twoDimTiltMatrix (-θ) b *ᵥ ![1, m]]) =
      b * Real.sin θ * m ^ 2 - (b - 1) * Real.cos θ * m + Real.sin θ := by
  rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    twoDimTiltMatrix_mulVec, Real.cos_neg, Real.sin_neg]; ring
theorem twoDimLowerSlope_pos {θ b : ℝ} (hb : 1 < b) (hθ : θ ∈ Ioo 0 (Real.pi / 2))
    (hdisc : 0 < twoDimTiltDiscriminant θ b) : 0 < twoDimLowerSlope θ b := by
  have hcos := cos_pos_of_Ioo hθ; have hsin := sin_pos_of_Ioo hθ
  have hsq : Real.sqrt (twoDimTiltDiscriminant θ b) ^ 2 < ((b - 1) * Real.cos θ) ^ 2 := by
    rw [Real.sq_sqrt hdisc.le, twoDimTiltDiscriminant_def]
    nlinarith [Real.cos_sq_add_sin_sq θ, show (0 : ℝ) < b * Real.sin θ ^ 2 by positivity]
  exact div_pos (sub_pos.mpr (lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq)) (by positivity)
theorem twoDimLowerSlope_lt_twoDimUpperSlope {θ b : ℝ} (hb : 1 < b)
    (hθ : θ ∈ Ioo 0 (Real.pi / 2)) (hdisc : 0 < twoDimTiltDiscriminant θ b) :
    twoDimLowerSlope θ b < twoDimUpperSlope θ b :=
  have hsin := sin_pos_of_Ioo hθ; have hrt := Real.sqrt_pos.mpr hdisc
  div_lt_div_of_pos_right (by linarith) (by positivity)
theorem twoDimLowerSlope_mul_twoDimUpperSlope {θ b : ℝ} (hb : 0 < b)
    (hθ : θ ∈ Ioo 0 (Real.pi / 2)) (hdisc : 0 < twoDimTiltDiscriminant θ b) :
    twoDimLowerSlope θ b * twoDimUpperSlope θ b = 1 / b := by
  have hsin := sin_pos_of_Ioo hθ
  have hnum : ((b - 1) * Real.cos θ) ^ 2 - Real.sqrt (twoDimTiltDiscriminant θ b) ^ 2 =
      4 * b * Real.sin θ ^ 2 := by
    rw [Real.sq_sqrt hdisc.le, twoDimTiltDiscriminant_def]; nlinarith [Real.cos_sq_add_sin_sq θ]
  rw [twoDimLowerSlope_def, twoDimUpperSlope_def, div_mul_div_comm,
    show ((b - 1) * Real.cos θ - Real.sqrt (twoDimTiltDiscriminant θ b)) *
        ((b - 1) * Real.cos θ + Real.sqrt (twoDimTiltDiscriminant θ b)) =
      4 * b * Real.sin θ ^ 2 by linarith]
  field_simp [hb.ne', hsin.ne']; ring
theorem twoDimSlopeQuad_eq_factor {θ b : ℝ} (hb : 0 < b) (hθ : θ ∈ Ioo 0 (Real.pi / 2))
    (hdisc : 0 < twoDimTiltDiscriminant θ b) (m : ℝ) :
    b * Real.sin θ * m ^ 2 - (b - 1) * Real.cos θ * m + Real.sin θ =
      b * Real.sin θ * (m - twoDimLowerSlope θ b) * (m - twoDimUpperSlope θ b) := by
  have hsin := sin_pos_of_Ioo hθ
  rw [show b * Real.sin θ * (m - twoDimLowerSlope θ b) * (m - twoDimUpperSlope θ b) =
    b * Real.sin θ * (m ^ 2 - (twoDimLowerSlope θ b + twoDimUpperSlope θ b) * m +
      twoDimLowerSlope θ b * twoDimUpperSlope θ b) by ring,
    show twoDimLowerSlope θ b + twoDimUpperSlope θ b = (b - 1) * Real.cos θ / (b * Real.sin θ) by
      rw [twoDimLowerSlope_def, twoDimUpperSlope_def]; field_simp [hb.ne', hsin.ne']; ring,
    twoDimLowerSlope_mul_twoDimUpperSlope hb hθ hdisc]
  field_simp [hb.ne', hsin.ne']
theorem twoDimSlopeQuad_eq_zero_iff {θ b : ℝ} (hb : 1 < b) (hθ : θ ∈ Ioo 0 (Real.pi / 2))
    (hdisc : 0 < twoDimTiltDiscriminant θ b) (m : ℝ) :
    b * Real.sin θ * m ^ 2 - (b - 1) * Real.cos θ * m + Real.sin θ = 0 ↔
      m = twoDimLowerSlope θ b ∨ m = twoDimUpperSlope θ b := by
  have hb0 : 0 < b := by linarith
  rw [twoDimSlopeQuad_eq_factor hb0 hθ hdisc m, mul_assoc, mul_eq_zero,
    or_iff_right (mul_pos hb0 (sin_pos_of_Ioo hθ)).ne', mul_eq_zero, sub_eq_zero, sub_eq_zero]
/-- In `{0 < x 0 ∧ m₁ * x 0 ≤ x 1 ≤ m₂ * x 0}`, future-timelike `v` have `x 0 * v 1 < x 1 * v 0`. -/
theorem twoDim_cross_neg_of_mem_intermediateWedge {θ b : ℝ} (hb : 1 < b)
    (hθ : θ ∈ Ioo 0 (Real.pi / 2)) (hdisc : 0 < twoDimTiltDiscriminant θ b)
    {x : EuclideanSpace ℝ (Fin 2)} (hx0 : 0 < x 0)
    (hx1_lo : twoDimLowerSlope θ b * x 0 ≤ x 1) (hx1_hi : x 1 ≤ twoDimUpperSlope θ b * x 0)
    {v : TangentSpace (𝓡 2) x}
    (hv : IsMorseFutureTimelikeVector (𝓡 2) (twoDimMorseFun b) (1 / Real.cos θ ^ 2) x v) :
    x 0 * (NormedSpace.fromTangentSpace x v) 1 -
      x 1 * (NormedSpace.fromTangentSpace x v) 0 < 0 := by
  have hb0 : 0 < b := by linarith
  have hcos := cos_pos_of_Ioo hθ; have hsin := sin_pos_of_Ioo hθ
  obtain ⟨c₁, c₂, hc₁, hc₂, hv_eq⟩ := (isMorseFutureTimelikeVector_twoDimMorseFun_iff_pos_comb
    hb0 hθ (fun h ↦ by have : x 0 = 0 := congrArg (· 0) h; linarith) v).1 hv
  have hx1_pos : 0 < x 1 := lt_of_lt_of_le (mul_pos (twoDimLowerSlope_pos hb hθ hdisc) hx0) hx1_lo
  let u_lo := twoDimTiltMatrix (-θ) b *ᵥ x.ofLp; let u_hi := twoDimTiltMatrix θ b *ᵥ x.ofLp
  have hcross_lo : x 0 * u_lo 1 - x 1 * u_lo 0 ≤ 0 := by
    rw [show x 0 * u_lo 1 - x 1 * u_lo 0 = x 0 ^ 2 * (b * Real.sin θ * (x 1 / x 0) ^ 2 -
        (b - 1) * Real.cos θ * (x 1 / x 0) + Real.sin θ) by
        simp only [u_lo, twoDimTiltMatrix_mulVec, Real.cos_neg, Real.sin_neg, Matrix.cons_val_zero,
          Matrix.cons_val_one]; field_simp [hx0.ne']; ring,
      twoDimSlopeQuad_eq_factor hb0 hθ hdisc (x 1 / x 0)]
    have hfac := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ((le_div_iff₀ hx0).2 hx1_lo))
      (sub_nonpos.mpr ((div_le_iff₀ hx0).2 hx1_hi))
    nlinarith [show (0 : ℝ) ≤ x 0 ^ 2 * (b * Real.sin θ) by positivity]
  have hcross_hi : x 0 * u_hi 1 - x 1 * u_hi 0 < 0 := by
    rw [show x 0 * u_hi 1 - x 1 * u_hi 0 = -(b * Real.sin θ * x 1 ^ 2 +
        (b - 1) * Real.cos θ * x 0 * x 1 + Real.sin θ * x 0 ^ 2) by
      simp [u_hi, twoDimTiltMatrix_mulVec]; ring]
    linarith [show 0 ≤ b * Real.sin θ * x 1 ^ 2 by positivity,
      show 0 ≤ (b - 1) * Real.cos θ * x 0 * x 1 by positivity, mul_pos hsin (sq_pos_of_pos hx0)]
  rw [show (NormedSpace.fromTangentSpace x v) 0 = c₁ * u_lo 0 + c₂ * u_hi 0 by
      simpa [u_lo, u_hi] using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hv_eq,
    show (NormedSpace.fromTangentSpace x v) 1 = c₁ * u_lo 1 + c₂ * u_hi 1 by
      simpa [u_lo, u_hi] using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hv_eq,
    show x 0 * (c₁ * u_lo 1 + c₂ * u_hi 1) - x 1 * (c₁ * u_lo 0 + c₂ * u_hi 0) =
      c₁ * (x 0 * u_lo 1 - x 1 * u_lo 0) + c₂ * (x 0 * u_hi 1 - x 1 * u_hi 0) by ring]
  linarith [mul_nonpos_of_nonneg_of_nonpos hc₁.le hcross_lo, mul_neg_of_pos_of_neg hc₂ hcross_hi]
theorem twoDim_cross_neg_of_mem_intermediateWedge_zeta_two {b : ℝ}
    (hb : 3 + 2 * Real.sqrt 2 < b) {x : EuclideanSpace ℝ (Fin 2)} (hx0 : 0 < x 0)
    (hx1_lo : twoDimLowerSlope (Real.pi / 4) b * x 0 ≤ x 1)
    (hx1_hi : x 1 ≤ twoDimUpperSlope (Real.pi / 4) b * x 0) {v : TangentSpace (𝓡 2) x}
    (hv : IsMorseFutureTimelikeVector (𝓡 2) (twoDimMorseFun b) 2 x v) :
    x 0 * (NormedSpace.fromTangentSpace x v) 1 -
      x 1 * (NormedSpace.fromTangentSpace x v) 0 < 0 := by
  obtain ⟨hb1, hθ, hzeta⟩ := zeta_two_pi_div_four_setup hb
  exact twoDim_cross_neg_of_mem_intermediateWedge hb1 hθ
    (twoDimTiltDiscriminant_pi_div_four_pos hb) hx0 hx1_lo hx1_hi (hzeta ▸ hv)
/-- Slope `t ↦ (γ t) 1 / (γ t) 0` strictly decreases along arcs in the intermediate wedge. -/
theorem strictAntiOn_slope_of_isMorseFutureArcOn {θ b : ℝ} (hb : 1 < b)
    (hθ : θ ∈ Ioo 0 (Real.pi / 2)) (hdisc : 0 < twoDimTiltDiscriminant θ b)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {a b₀ : ℝ}
    (harc : IsMorseFutureArcOn (𝓡 2) (twoDimMorseFun b) (1 / Real.cos θ ^ 2) γ a b₀)
    (hwedge : ∀ t ∈ Icc a b₀, 0 < (γ t) 0 ∧
      twoDimLowerSlope θ b * (γ t) 0 ≤ (γ t) 1 ∧ (γ t) 1 ≤ twoDimUpperSlope θ b * (γ t) 0) :
    StrictAntiOn (fun t ↦ (γ t) 1 / (γ t) 0) (Icc a b₀) := by
  let proj : Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj
  refine strictAntiOn_of_deriv_neg (convex_Icc a b₀)
    (((proj 1).continuous.comp_continuousOn harc.continuousOn).div
      ((proj 0).continuous.comp_continuousOn harc.continuousOn) fun t ht ↦ (hwedge t ht).1.ne')
    fun t ht ↦ ?_; rw [interior_Icc] at ht
  set v := NormedSpace.fromTangentSpace (γ t) (curveVelocity (𝓡 2) γ t)
  have hvel : HasDerivAt γ v t :=
    (by dsimp only [v]; rw [curveVelocity_eq_deriv]; rfl : v = deriv γ t) ▸
      (mdifferentiableAt_iff_differentiableAt.mp ((harc.contMDiffOn.contMDiffAt
        (isOpen_Ioo.mem_nhds ht)).mdifferentiableAt (by simp))).hasDerivAt
  have hmem := hwedge t (Ioo_subset_Icc_self ht)
  have hd : HasDerivAt (fun s ↦ (γ s) 1 / (γ s) 0)
      (((γ t) 0 * v 1 - (γ t) 1 * v 0) / (γ t) 0 ^ 2) t :=
    (((proj 1).hasFDerivAt.comp_hasDerivAt t hvel).div
      ((proj 0).hasFDerivAt.comp_hasDerivAt t hvel) hmem.1.ne').congr_deriv (by simp [proj]; ring)
  rw [hd.deriv]; exact div_neg_of_neg_of_pos (twoDim_cross_neg_of_mem_intermediateWedge hb hθ hdisc
    hmem.1 hmem.2.1 hmem.2.2 (harc.vel_Ioo ht)) (sq_pos_of_pos hmem.1)
private theorem one_way_slope_barrier {θ b m : ℝ} (hb : 1 < b)
    (hθ : θ ∈ Ioo 0 (Real.pi / 2)) (hdisc : 0 < twoDimTiltDiscriminant θ b)
    (hm : m = twoDimLowerSlope θ b ∨ m = twoDimUpperSlope θ b)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {a b₀ : ℝ}
    (harc : IsMorseFutureArcOn (𝓡 2) (twoDimMorseFun b) (1 / Real.cos θ ^ 2) γ a b₀)
    (hx0 : ∀ t ∈ Icc a b₀, 0 < (γ t) 0) (hstart : (γ a) 1 ≤ m * (γ a) 0) :
    ∀ t ∈ Ioc a b₀, (γ t) 1 < m * (γ t) 0 := by
  let proj : Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj
  let φ : ℝ → ℝ := fun t ↦ (γ t) 1 - m * (γ t) 0
  have hφ_cont : ContinuousOn φ (Icc a b₀) :=
    ((proj 1).continuous.comp_continuousOn harc.continuousOn).sub
      (continuousOn_const.mul ((proj 0).continuous.comp_continuousOn harc.continuousOn))
  have hderiv_neg : ∀ t ∈ Icc a b₀, φ t = 0 → ∃ d < 0,
      (t < b₀ → HasDerivWithinAt φ d (Ici t) t) ∧ (a < t → HasDerivWithinAt φ d (Iic t) t) := by
    intro t ht hφt; have hxt0 := hx0 t ht
    have hne : mvfderiv (𝓡 2) (twoDimMorseFun b) (γ t) ≠ 0 := fun h0 ↦ by
      have hm0 := congrArg (fun L ↦ L ((NormedSpace.fromTangentSpace (γ t)).symm !₂[1, 0])) h0
      rw [mvfderiv_twoDimMorseFun_apply, zero_apply] at hm0
      change -((γ t) 0 * 1 + b * (γ t) 1 * 0) = 0 at hm0; linarith
    have hmk : ∀ s, ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ s t → HasDerivWithinAt γ
        (NormedSpace.fromTangentSpace (γ t) (curveVelocityWithin (𝓡 2) γ s t)) s t := fun s hc ↦
      (show NormedSpace.fromTangentSpace (γ t) (curveVelocityWithin (𝓡 2) γ s t) =
          derivWithin γ s t by rw [curveVelocityWithin_eq_derivWithin]; rfl) ▸
        (mdifferentiableWithinAt_iff_differentiableWithinAt.mp
          (hc.mdifferentiableWithinAt (by simp))).hasDerivWithinAt
    have hvg : ∃ v, IsMorseFutureTimelikeVector (𝓡 2) (twoDimMorseFun b)
        (1 / Real.cos θ ^ 2) (γ t) v ∧
        ((t < b₀ → HasDerivWithinAt γ (NormedSpace.fromTangentSpace (γ t) v) (Ici t) t) ∧
         (a < t → HasDerivWithinAt γ (NormedSpace.fromTangentSpace (γ t) v) (Iic t) t)) := by
      rcases (isMorseFutureArcOn_iff _ _ _ _ _).1 harc with ⟨-, -, hsm, hvel, ha, hb'⟩
      rcases eq_or_lt_of_le ht.1 with rfl | hat
      · obtain ⟨hc, hv⟩ := ha hne; exact ⟨_, hv, fun _ ↦ hmk _ hc, fun h ↦ absurd h (lt_irrefl _)⟩
      · rcases eq_or_lt_of_le ht.2 with rfl | htb
        · obtain ⟨hc, hv⟩ := hb' hne
          exact ⟨_, hv, fun h ↦ absurd h (lt_irrefl _), fun _ ↦ hmk _ hc⟩
        · have hd := hmk univ (hsm.contMDiffAt (isOpen_Ioo.mem_nhds ⟨hat, htb⟩)).contMDiffWithinAt
          rw [curveVelocityWithin_univ] at hd
          exact ⟨_, hvel t ⟨hat, htb⟩, fun _ ↦ hd.mono (subset_univ _),
            fun _ ↦ hd.mono (subset_univ _)⟩
    obtain ⟨v, hv, hR, hL⟩ := hvg; have hxt1 : (γ t) 1 = m * (γ t) 0 := sub_eq_zero.mp hφt
    have hmlt := (twoDimLowerSlope_lt_twoDimUpperSlope hb hθ hdisc).le
    have hcross := twoDim_cross_neg_of_mem_intermediateWedge hb hθ hdisc hxt0
      (by rcases hm with rfl | rfl <;> simp [hxt1, mul_le_mul_of_nonneg_right hmlt hxt0.le])
      (by rcases hm with rfl | rfl <;> simp [hxt1, mul_le_mul_of_nonneg_right hmlt hxt0.le]) hv
    have hlin : ∀ {s}, HasDerivWithinAt γ (NormedSpace.fromTangentSpace (γ t) v) s t →
        HasDerivWithinAt φ ((NormedSpace.fromTangentSpace (γ t) v) 1 -
          m * (NormedSpace.fromTangentSpace (γ t) v) 0) s t := fun h ↦
      ((proj 1).hasFDerivAt.comp_hasDerivWithinAt t h).sub
        (((proj 0).hasFDerivAt.comp_hasDerivWithinAt t h).const_mul m)
    exact ⟨_, neg_of_mul_neg_right (by rw [hxt1] at hcross; convert hcross using 1; ring) hxt0.le,
      fun htb ↦ hlin (hR htb), fun hat ↦ hlin (hL hat)⟩
  have hneg_after : ∀ s ∈ Ico a b₀, φ s < 0 → ∀ t ∈ Ioc s b₀, φ t < 0 := by
    intro s hs hφs t hst; by_contra hge; push Not at hge
    let S : Set ℝ := Icc s t ∩ φ ⁻¹' Ici 0; have hS_bdd : BddBelow S := ⟨s, fun _ hr ↦ hr.1.1⟩
    let r₀ := sInf S
    have hr₀_mem : r₀ ∈ S :=
      ((hφ_cont.mono (Icc_subset_Icc hs.1 hst.2)).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Ici).csInf_mem ⟨t, right_mem_Icc.mpr hst.1.le, hge⟩ hS_bdd
    have hr₀_lt : s < r₀ :=
      lt_of_le_of_ne hr₀_mem.1.1 fun h ↦ not_lt.mpr (show 0 ≤ φ s from h ▸ hr₀_mem.2) hφs
    have hr₀_Icc : r₀ ∈ Icc a b₀ := ⟨hs.1.trans hr₀_lt.le, hr₀_mem.1.2.trans hst.2⟩
    have hless : ∀ r ∈ Ico s r₀, φ r < 0 := fun r hr ↦ by
      by_contra hnr; exact (csInf_le hS_bdd ⟨⟨hr.1, hr.2.le.trans hr₀_mem.1.2⟩, not_lt.mp hnr⟩)
        |>.not_gt hr.2
    have hr₀_eq : φ r₀ = 0 := le_antisymm (le_of_tendsto
      ((hφ_cont.continuousWithinAt hr₀_Icc).tendsto.mono_left <| le_inf nhdsWithin_le_nhds <|
        le_principal_iff.mpr <| mem_of_superset (Ico_mem_nhdsLT hr₀_lt) fun r hr ↦
          ⟨hs.1.trans (Set.mem_Ico.mp hr).1, (Set.mem_Ico.mp hr).2.le.trans hr₀_Icc.2⟩)
      (by filter_upwards [Ico_mem_nhdsLT hr₀_lt] with r hr; exact (hless r hr).le)) hr₀_mem.2
    obtain ⟨d, hd, -, hL⟩ := hderiv_neg r₀ hr₀_Icc hr₀_eq
    obtain ⟨r, hr_sl, hr_Ico⟩ := ((((hasDerivWithinAt_iff_tendsto_slope.mp
      (hL (hs.1.trans_lt hr₀_lt))).eventually (Iio_mem_nhds hd)).filter_mono
        (nhdsWithin_mono r₀ (show Iio r₀ ⊆ Iic r₀ \ {r₀} from fun _ hx ↦ ⟨hx.le, hx.ne⟩))).and
        (Ico_mem_nhdsLT hr₀_lt)).exists
    rw [slope_def_field, hr₀_eq, sub_zero] at hr_sl
    exact (show 0 < φ r by simpa [div_mul_cancel₀ _ (sub_neg.mpr hr_Ico.2).ne] using
      mul_pos_of_neg_of_neg hr_sl (sub_neg.mpr hr_Ico.2)).not_ge (hless r hr_Ico).le
  intro t ht; refine sub_neg.mp ?_
  rcases (sub_nonpos.mpr hstart : φ a ≤ 0).lt_or_eq with hlt | heq
  · exact hneg_after a (left_mem_Ico.mpr harc.lt) hlt t ht
  · obtain ⟨d, hd, hR, -⟩ := hderiv_neg a (left_mem_Icc.mpr harc.lt.le) heq
    obtain ⟨s, hs_sl, hs_Ioo⟩ := ((((hasDerivWithinAt_iff_tendsto_slope.mp
      (hR harc.lt)).eventually (Iio_mem_nhds hd)).filter_mono
        (nhdsWithin_mono a (show Ioi a ⊆ Ici a \ {a} from fun _ hx ↦ ⟨hx.le, hx.ne'⟩))).and
        (Ioo_mem_nhdsGT ht.1)).exists
    rw [slope_def_field, show φ a = 0 from heq, sub_zero] at hs_sl
    exact hneg_after s ⟨hs_Ioo.1.le, hs_Ioo.2.trans_le ht.2⟩
      (by simpa [div_mul_cancel₀ _ (sub_pos.mpr hs_Ioo.1).ne'] using
        mul_neg_of_neg_of_pos hs_sl (sub_pos.mpr hs_Ioo.1)) t ⟨hs_Ioo.2, ht.2⟩
private theorem twoDim_symmetric_barrier {θ b m : ℝ} (hb : 1 < b)
    (hθ : θ ∈ Ioo 0 (Real.pi / 2)) (hdisc : 0 < twoDimTiltDiscriminant θ b)
    (hm : m = twoDimLowerSlope θ b ∨ m = twoDimUpperSlope θ b)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {a b₀ : ℝ}
    (harc : IsMorseFutureArcOn (𝓡 2) (twoDimMorseFun b) (1 / Real.cos θ ^ 2) γ a b₀)
    (hx0 : ∀ t ∈ Icc a b₀, 0 < (γ t) 0) (hstart : |(γ a) 1| ≤ m * (γ a) 0) :
    ∀ t ∈ Ioc a b₀, |(γ t) 1| < m * (γ t) 0 := by
  let R : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ !₂[x 0, -x 1]
        map_add' := fun x y ↦ by ext i; fin_cases i <;> simp; ring
        map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }
  have hR_sm : ContMDiff (𝓡 2) (𝓡 2) ∞ R := R.contDiff.contMDiff
  have hR0 : ∀ z, (R z) 0 = z 0 := fun _ ↦ rfl; have hR1 : ∀ z, (R z) 1 = -z 1 := fun _ ↦ rfl
  have hstep : ∀ s t, UniqueDiffWithinAt ℝ s t → MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡 2) γ s t →
      IsMorseFutureTimelikeVector (𝓡 2) (twoDimMorseFun b) (1 / Real.cos θ ^ 2) (γ t)
        (curveVelocityWithin (𝓡 2) γ s t) →
      IsMorseFutureTimelikeVector (𝓡 2) (twoDimMorseFun b) (1 / Real.cos θ ^ 2) ((R ∘ γ) t)
        (curveVelocityWithin (𝓡 2) (R ∘ γ) s t) := fun s t hu hmd hv ↦ by
    change IsMorseFutureTimelikeVector (𝓡 2) (twoDimMorseFun b) (1 / Real.cos θ ^ 2) (R (γ t)) _
    rw [show curveVelocityWithin (𝓡 2) (R ∘ γ) s t = (NormedSpace.fromTangentSpace (R (γ t))).symm
          (R (NormedSpace.fromTangentSpace (γ t) (curveVelocityWithin (𝓡 2) γ s t))) by
        rw [curveVelocityWithin_map ((hR_sm _).mdifferentiableAt (by simp)) hu hmd,
          show mfderiv (𝓡 2) (𝓡 2) R (γ t) = R by rw [mfderiv_eq_fderiv]; exact R.fderiv]; rfl,
      isMorseFutureTimelikeVector_iff, morseLorentzianBilin_apply, norm_sq_mgradient_twoDimMorseFun,
      inner_fromTangentSpace_self, mvfderiv_twoDimMorseFun_apply,
      ContinuousLinearEquiv.apply_symm_apply]
    rw [isMorseFutureTimelikeVector_iff, morseLorentzianBilin_apply,
      norm_sq_mgradient_twoDimMorseFun, inner_fromTangentSpace_self,
      mvfderiv_twoDimMorseFun_apply] at hv
    simpa only [hR0, hR1, neg_sq, mul_neg, neg_mul, neg_neg] using hv
  have hrefl : IsMorseFutureArcOn (𝓡 2) (twoDimMorseFun b) (1 / Real.cos θ ^ 2) (R ∘ γ) a b₀ := by
    have hreg : ∀ x, mvfderiv (𝓡 2) (twoDimMorseFun b) (R x) ≠ 0 →
        mvfderiv (𝓡 2) (twoDimMorseFun b) x ≠ 0 := fun x hx h0 ↦ hx <| by
      ext v; have hRv := congrArg (fun L ↦ L ((NormedSpace.fromTangentSpace x).symm
        (R (NormedSpace.fromTangentSpace (R x) v)))) h0
      rw [mvfderiv_twoDimMorseFun_apply, zero_apply, ContinuousLinearEquiv.apply_symm_apply] at hRv
      rw [mvfderiv_twoDimMorseFun_apply, zero_apply]
      simpa only [hR0, hR1, mul_neg, neg_mul, neg_neg] using hRv
    rw [isMorseFutureArcOn_iff] at harc ⊢; rcases harc with ⟨hab, hcont, hsm, hvel, ha, hb'⟩
    refine ⟨hab, hR_sm.continuous.comp_continuousOn hcont, hR_sm.comp_contMDiffOn hsm,
      fun t ht ↦ ?_, fun hfa ↦ ?_, fun hfb ↦ ?_⟩
    · simpa only [curveVelocityWithin_univ] using hstep univ t uniqueDiffWithinAt_univ
        ((hsm.contMDiffAt (isOpen_Ioo.mem_nhds ht)).mdifferentiableAt
          (by simp)).mdifferentiableWithinAt (by simpa [curveVelocityWithin_univ] using hvel t ht)
    · obtain ⟨hca, hva⟩ := ha (hreg _ hfa)
      exact ⟨((hR_sm _).contMDiffWithinAt (s := univ)).comp a hca (fun _ _ ↦ trivial),
        hstep _ a (uniqueDiffWithinAt_Ici a) (hca.mdifferentiableWithinAt (by simp)) hva⟩
    · obtain ⟨hcb, hvb⟩ := hb' (hreg _ hfb)
      exact ⟨((hR_sm _).contMDiffWithinAt (s := univ)).comp b₀ hcb (fun _ _ ↦ trivial),
        hstep _ b₀ (uniqueDiffWithinAt_Iic b₀) (hcb.mdifferentiableWithinAt (by simp)) hvb⟩
  exact fun t ht ↦ abs_lt.mpr ⟨neg_lt.mp (one_way_slope_barrier hb hθ hdisc hm hrefl hx0
    (neg_le.mp (abs_le.mp hstart).1) t ht),
    one_way_slope_barrier hb hθ hdisc hm harc hx0 (abs_le.mp hstart).2 t ht⟩

/-- **Trapping in the horizontal red cone** (`2DCones.png`): future-timelike arcs in `{x 0 > 0}`
starting in `{|x 1| ≤ m₁ * x 0}` stay strictly in `{|x 1| < m₁ * x 0}` while `x 0 > 0`. -/
theorem isMorseFutureArcOn_enters_horizontalCone {θ b : ℝ} (hb : 1 < b)
    (hθ : θ ∈ Ioo 0 (Real.pi / 2)) (hdisc : 0 < twoDimTiltDiscriminant θ b)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {a b₀ : ℝ}
    (harc : IsMorseFutureArcOn (𝓡 2) (twoDimMorseFun b) (1 / Real.cos θ ^ 2) γ a b₀)
    (hx0 : ∀ t ∈ Icc a b₀, 0 < (γ t) 0)
    (hstart : |(γ a) 1| ≤ twoDimLowerSlope θ b * (γ a) 0) :
    ∀ t ∈ Ioc a b₀, |(γ t) 1| < twoDimLowerSlope θ b * (γ t) 0 :=
  twoDim_symmetric_barrier hb hθ hdisc (Or.inl rfl) harc hx0 hstart
/-- **One-way exit from the vertical light-blue cone** (`2DCones.png`): future-timelike arcs in
`{x 0 > 0}` ending in `{m₂ * x 0 ≤ |x 1|}` stayed strictly in `{m₂ * x 0 < |x 1|}` earlier. -/
theorem isMorseFutureArcOn_exits_verticalCone {θ b : ℝ} (hb : 1 < b)
    (hθ : θ ∈ Ioo 0 (Real.pi / 2)) (hdisc : 0 < twoDimTiltDiscriminant θ b)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {a b₀ : ℝ}
    (harc : IsMorseFutureArcOn (𝓡 2) (twoDimMorseFun b) (1 / Real.cos θ ^ 2) γ a b₀)
    (hx0 : ∀ t ∈ Icc a b₀, 0 < (γ t) 0)
    (hend : twoDimUpperSlope θ b * (γ b₀) 0 ≤ |(γ b₀) 1|) :
    ∀ t ∈ Ico a b₀, twoDimUpperSlope θ b * (γ t) 0 < |(γ t) 1| := by
  intro t ht; by_contra hle; push Not at hle
  linarith [twoDim_symmetric_barrier hb hθ hdisc (Or.inr rfl) (harc.mono ht.1 ht.2 le_rfl)
    (fun s hs ↦ hx0 s ⟨ht.1.trans hs.1, hs.2⟩) hle b₀ ⟨ht.2, le_rfl⟩]
theorem isMorseFutureArcOn_enters_horizontalCone_zeta_two {b : ℝ}
    (hb : 3 + 2 * Real.sqrt 2 < b) {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {a b₀ : ℝ}
    (harc : IsMorseFutureArcOn (𝓡 2) (twoDimMorseFun b) 2 γ a b₀)
    (hx0 : ∀ t ∈ Icc a b₀, 0 < (γ t) 0)
    (hstart : |(γ a) 1| ≤ twoDimLowerSlope (Real.pi / 4) b * (γ a) 0) :
    ∀ t ∈ Ioc a b₀, |(γ t) 1| < twoDimLowerSlope (Real.pi / 4) b * (γ t) 0 := by
  obtain ⟨hb1, hθ, hzeta⟩ := zeta_two_pi_div_four_setup hb
  exact isMorseFutureArcOn_enters_horizontalCone hb1 hθ
    (twoDimTiltDiscriminant_pi_div_four_pos hb) (hzeta ▸ harc) hx0 hstart
theorem isMorseFutureArcOn_exits_verticalCone_zeta_two {b : ℝ}
    (hb : 3 + 2 * Real.sqrt 2 < b) {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {a b₀ : ℝ}
    (harc : IsMorseFutureArcOn (𝓡 2) (twoDimMorseFun b) 2 γ a b₀)
    (hx0 : ∀ t ∈ Icc a b₀, 0 < (γ t) 0)
    (hend : twoDimUpperSlope (Real.pi / 4) b * (γ b₀) 0 ≤ |(γ b₀) 1|) :
    ∀ t ∈ Ico a b₀, twoDimUpperSlope (Real.pi / 4) b * (γ t) 0 < |(γ t) 1| := by
  obtain ⟨hb1, hθ, hzeta⟩ := zeta_two_pi_div_four_setup hb
  exact isMorseFutureArcOn_exits_verticalCone hb1 hθ
    (twoDimTiltDiscriminant_pi_div_four_pos hb) (hzeta ▸ harc) hx0 hend

end Papers.arxiv_2402_16571

end
