module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kapil Goswami, Gagan Anekonda Veereshi,
   Peter Schmelcher, Rick Mukherjee, "Solving The Travelling Salesman Problem Using A Single
   Qubit", arXiv:2407.17207v1, https://arxiv.org/abs/2407.17207, DOI:
   https://doi.org/10.1088/2058-9565/ae1e9a. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17207.Brachistochrone
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Bloch-Sphere Encoding, Pauli Rotations, and Quantum Time Functional

Formalizes Section 2.3 (Steps I, II, III(a)) of *Solving The Travelling Salesman Problem Using A
Single Qubit* (`arXiv:2407.17207v1`, `main.tex:144–212`), including verified formalization notes on
the literal phase factor in Eq. `eqn_psi` and the literal rotation angle in Eq. `U`.

## Main results

* `norm_blochState`, `blochVector_blochState`: every `blochState ξ φ` is a unit vector whose
  Pauli expectation vector is `![sin ξ * cos φ, sin ξ * sin φ, cos ξ]`.
* `paperBlochState_blochVector_ne`: formal counterexample showing literal Eq. `eqn_psi`
  (`main.tex:161`, with `e^{i φ / 2}`) fails to recover the Cartesian Bloch vector at `(π/2, π)`.
* `blochGeodesicDist_cityState`, `inner_cityState_self_eq_cos_half`: along each meridian,
  `arccos (r(P_{ii}) · r(P_{ij})) = B i j` and `⟨P_{ij}|P_{ii}⟩ = cos(B i j / 2)`.
* `pauliRotOp_mem_unitaryGroup`, `det_pauliRotOp`, `blochVector_pauliRotOp_mulVec`: `pauliRotOp`
  lies in `SU(2)` and acts on Bloch vectors by the exact Rodrigues rotation formula.
* `pauliRotOp_up_cityState`: the meridian rotation `U(B i j, meridianAxis φ_i)` maps `|P_{ii}⟩`
  to `|P_{ij}⟩` exactly.
* `pauliRotOp_half_angle_ne`: formal counterexample showing literal Eq. `U` (`main.tex:180`,
  `δ = arccos ⟨P_{ij}|P_{ii}⟩ = s_{ij}/2`) rotates `|P_{ii}⟩` only halfway to `|P_{ij}⟩`.
* `blochOptimalTime_self`, `blochOptimalTime_orthonormal`, `blochOptimalTime_cityState`,
  `blochTourTime_eq_div`, `blochOptTime_eq_div`, `isMin_blochTourTime_iff`: exact universal
  one-to-one correspondence `T = D / (2 |ω|) = (v / (2 |ω|)) Q` (`main.tex:200–211`).
-/

public section

open Matrix Complex
open scoped ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2407_17207

/-! ### Bloch States and Bloch Vectors -/

private theorem conj_mul_exp_I (φ : ℝ) :
    conj (Complex.exp (Complex.I * ↑φ)) * Complex.exp (Complex.I * ↑φ) = 1 := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
  have h : -Complex.I * (φ : ℂ) + Complex.I * (φ : ℂ) = 0 := by ring
  rw [h, Complex.exp_zero]

private theorem exp_I_mul_conj (φ : ℝ) :
    Complex.exp (Complex.I * ↑φ) * conj (Complex.exp (Complex.I * ↑φ)) = 1 := by
  rw [mul_comm]
  exact conj_mul_exp_I φ

/-- Every standard Bloch-sphere state `blochState ξ φ` has unit Euclidean norm. -/
theorem norm_blochState (ξ φ : ℝ) : ‖blochState ξ φ‖ = 1 := by
  have hsq : ‖blochState ξ φ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [blochState_apply_zero, blochState_apply_one, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [mul_comm Complex.I (φ : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul, sq_abs]
    exact Real.cos_sq_add_sin_sq (ξ / 2)
  nlinarith [norm_nonneg (blochState ξ φ)]

/-- The Pauli expectation vector of `blochState ξ φ` is the standard spherical coordinate point
`(sin ξ cos φ, sin ξ sin φ, cos ξ)` on `S²`. -/
theorem blochVector_blochState (ξ φ : ℝ) :
    blochVector (blochState ξ φ) =
      ![Real.sin ξ * Real.cos φ, Real.sin ξ * Real.sin φ, Real.cos ξ] := by
  have hsin : Real.sin ξ = 2 * Real.sin (ξ / 2) * Real.cos (ξ / 2) := by
    simpa [mul_div_cancel₀ ξ (two_ne_zero' ℝ)] using Real.sin_two_mul (ξ / 2)
  have hcos : Real.cos ξ = Real.cos (ξ / 2) ^ 2 - Real.sin (ξ / 2) ^ 2 := by
    simpa [mul_div_cancel₀ ξ (two_ne_zero' ℝ)] using Real.cos_two_mul' (ξ / 2)
  have hexp : Complex.exp (Complex.I * ↑φ) = ↑(Real.cos φ) + ↑(Real.sin φ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I]
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  ext k
  fin_cases k
  · have hk : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
    rw [hk]
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, blochVector_apply, dotProduct,
      Matrix.mulVec, Fin.sum_univ_two, TauCeti.pauli_apply, hexp, hsin]
    ring
  · have hk : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
    rw [hk]
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, blochVector_apply, dotProduct,
      Matrix.mulVec, Fin.sum_univ_two, TauCeti.pauli_apply, hexp, hsin]
    ring
  · have hk : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
    rw [hk]
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, blochVector_apply, dotProduct,
      Matrix.mulVec, Fin.sum_univ_two, TauCeti.pauli_apply, hexp, hcos]
    have hcs := Real.cos_sq_add_sin_sq φ
    linear_combination -(Real.sin (ξ / 2) ^ 2) * hcs

/-- **Formalization note (`main.tex:161`, Eq. `eqn_psi`)**: the literal formula
`|P⟩ = cos(ξ/2)|0⟩ + e^{i φ / 2} sin(ξ/2)|1⟩` with half-azimuth phase `e^{i φ / 2}` does not
recover the Cartesian Bloch vector `(sin ξ cos φ, sin ξ sin φ, cos ξ)` at `(ξ, φ) = (π/2, π)`
(it produces `(0, 1, 0)` instead of `(-1, 0, 0)`). -/
theorem paperBlochState_blochVector_ne :
    blochVector (paperBlochState (Real.pi / 2) Real.pi) ≠
      ![Real.sin (Real.pi / 2) * Real.cos Real.pi,
        Real.sin (Real.pi / 2) * Real.sin Real.pi,
        Real.cos (Real.pi / 2)] := by
  rw [paperBlochState_eq_blochState, blochVector_blochState]
  intro h
  have h0 := congrFun h 0
  simp [Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi] at h0

/-- The Bloch vector of any `blochState ξ φ` is a unit vector in `ℝ³`. -/
theorem blochVector_blochState_dot_self (ξ φ : ℝ) :
    blochVector (blochState ξ φ) ⬝ᵥ blochVector (blochState ξ φ) = 1 := by
  rw [blochVector_blochState]
  simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  have h1 := Real.cos_sq_add_sin_sq φ
  have h2 := Real.cos_sq_add_sin_sq ξ
  nlinarith

/-! ### Meridian City-State Encoding (Step I) -/

/-- Bloch vector of an equator city state `|P_{ii}⟩` (`main.tex:164`). -/
theorem blochVector_cityState_self {N : ℕ} (B : Fin N → Fin N → ℝ) (i : Fin N) :
    blochVector (cityState B i i) =
      ![Real.cos (equatorAzimuth N i), Real.sin (equatorAzimuth N i), 0] := by
  rw [cityState_self, blochVector_blochState]
  simp [Real.sin_pi_div_two, Real.cos_pi_div_two]

/-- Bloch vector of an auxiliary meridian state `|P_{ij}⟩` (`i ≠ j`, `main.tex:166`). -/
theorem blochVector_cityState_ne {N : ℕ} (B : Fin N → Fin N → ℝ) {i j : Fin N} (hij : i ≠ j) :
    blochVector (cityState B i j) =
      ![Real.cos (B i j) * Real.cos (equatorAzimuth N i),
        Real.cos (B i j) * Real.sin (equatorAzimuth N i),
        Real.sin (B i j)] := by
  rw [cityState_ne B hij, blochVector_blochState]
  simp [Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]

/-- The dot product between the Bloch vectors of `|P_{ii}⟩` and `|P_{ij}⟩` is `cos(B i j)`. -/
theorem blochVector_cityState_dot {N : ℕ} (B : Fin N → Fin N → ℝ) {i j : Fin N} (hij : i ≠ j) :
    blochVector (cityState B i i) ⬝ᵥ blochVector (cityState B i j) = Real.cos (B i j) := by
  rw [blochVector_cityState_self, blochVector_cityState_ne B hij]
  simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, zero_mul, add_zero]
  have h := Real.cos_sq_add_sin_sq (equatorAzimuth N i)
  linear_combination Real.cos (B i j) * h

/-- For `0 ≤ B i j ≤ π/2`, the spherical geodesic distance on the Bloch sphere between `P_{ii}`
and `P_{ij}` equals `B i j` exactly (`main.tex:166–168`). -/
theorem blochGeodesicDist_cityState {N : ℕ} (B : Fin N → Fin N → ℝ) {i j : Fin N} (hij : i ≠ j)
    (hlo : 0 ≤ B i j) (hhi : B i j ≤ Real.pi / 2) :
    Real.arccos (blochVector (cityState B i i) ⬝ᵥ blochVector (cityState B i j)) = B i j := by
  rw [blochVector_cityState_dot B hij]
  exact Real.arccos_cos hlo (by linarith [Real.pi_pos])

/-- Inner product of two Bloch states sharing the same meridian azimuth `φ`. -/
theorem inner_blochState_same_azimuth (ξ₁ ξ₂ φ : ℝ) :
    ⟪blochState ξ₁ φ, blochState ξ₂ φ⟫_ℂ = ↑(Real.cos ((ξ₁ - ξ₂) / 2)) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [Pi.star_apply, RCLike.star_def, blochState_apply_zero, blochState_apply_one,
    map_mul, Complex.conj_ofReal]
  have hmul :
      Complex.exp (Complex.I * ↑φ) * ↑(Real.sin (ξ₂ / 2)) *
          (conj (Complex.exp (Complex.I * ↑φ)) * ↑(Real.sin (ξ₁ / 2))) =
        ↑(Real.sin (ξ₁ / 2) * Real.sin (ξ₂ / 2)) := by
    calc Complex.exp (Complex.I * ↑φ) * ↑(Real.sin (ξ₂ / 2)) *
            (conj (Complex.exp (Complex.I * ↑φ)) * ↑(Real.sin (ξ₁ / 2)))
        = (Complex.exp (Complex.I * ↑φ) * conj (Complex.exp (Complex.I * ↑φ))) *
            (↑(Real.sin (ξ₁ / 2)) * ↑(Real.sin (ξ₂ / 2))) := by ring
      _ = 1 * (↑(Real.sin (ξ₁ / 2)) * ↑(Real.sin (ξ₂ / 2))) := by rw [exp_I_mul_conj]
      _ = ↑(Real.sin (ξ₁ / 2) * Real.sin (ξ₂ / 2)) := by push_cast; ring
  rw [hmul]
  have hsub : (ξ₁ - ξ₂) / 2 = ξ₁ / 2 - ξ₂ / 2 := by ring
  rw [hsub, Real.cos_sub]
  push_cast
  ring

/-- Along each meridian (`i ≠ j`), `⟨P_{ij}|P_{ii}⟩ = cos(B i j / 2)` (real). -/
theorem inner_cityState_self_eq_cos_half {N : ℕ} (B : Fin N → Fin N → ℝ)
    {i j : Fin N} (hij : i ≠ j) :
    ⟪cityState B i j, cityState B i i⟫_ℂ = ↑(Real.cos (B i j / 2)) := by
  rw [cityState_ne B hij, cityState_self, inner_blochState_same_azimuth]
  have h : (Real.pi / 2 - B i j - Real.pi / 2) / 2 = -(B i j / 2) := by ring
  rw [h, Real.cos_neg]

/-- The equator states `P_{ii}` and `P_{jj}` (`i ≠ j`) have distinct Bloch vectors for all `N`. -/
theorem blochVector_cityState_self_injective {N : ℕ} (B : Fin N → Fin N → ℝ) :
    Function.Injective (fun i : Fin N => blochVector (cityState B i i)) := by
  intro i j hij
  dsimp only at hij
  have hdot : blochVector (cityState B i i) ⬝ᵥ blochVector (cityState B j j) = 1 := by
    rw [hij, blochVector_cityState_self]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, mul_zero, add_zero]
    have h := Real.cos_sq_add_sin_sq (equatorAzimuth N j)
    nlinarith
  rw [blochVector_cityState_self, blochVector_cityState_self] at hdot
  simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, add_zero] at hdot
  have hcos : Real.cos (equatorAzimuth N i - equatorAzimuth N j) = 1 := by
    rw [Real.cos_sub]
    linarith
  have hdiff : equatorAzimuth N i - equatorAzimuth N j =
      2 * Real.pi * ((i.val : ℝ) - (j.val : ℝ)) / (N : ℝ) := by
    simp only [equatorAzimuth_eq]
    ring
  rw [Real.cos_eq_one_iff] at hcos
  rcases hcos with ⟨k, hk⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hk_eq : (i.val : ℝ) - (j.val : ℝ) = (k : ℝ) * (N : ℝ) := by
    have hmul : (k : ℝ) * (2 * Real.pi) * (N : ℝ) =
        2 * Real.pi * ((i.val : ℝ) - (j.val : ℝ)) := by
      have := congrArg (fun t => t * (N : ℝ)) hk
      rw [hdiff, div_mul_cancel₀ _ hNpos.ne'] at this
      linarith
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    nlinarith
  have hlt1 : -(N : ℝ) < (i.val : ℝ) - (j.val : ℝ) := by
    have hi : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
    have hj : (j.val : ℝ) < (N : ℝ) := Nat.cast_lt.2 j.isLt
    linarith
  have hlt2 : (i.val : ℝ) - (j.val : ℝ) < (N : ℝ) := by
    have hi : (i.val : ℝ) < (N : ℝ) := Nat.cast_lt.2 i.isLt
    have hj : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
    linarith
  have hk0 : k = 0 := by
    have hk_gt : (-1 : ℝ) < (k : ℝ) := by nlinarith
    have hk_lt : (k : ℝ) < 1 := by nlinarith
    have hk_int1 : (-1 : ℤ) < k := by exact_mod_cast hk_gt
    have hk_int2 : k < 1 := by exact_mod_cast hk_lt
    omega
  rw [hk0] at hk_eq
  simp only [Int.cast_zero, zero_mul, sub_eq_zero] at hk_eq
  exact Fin.ext (Nat.cast_injective hk_eq)

/-! ### Pauli Axis-Angle Rotation Operators (Step II) -/

/-- The conjugate transpose of `pauliRotOp δ nvec` is `pauliRotOp (-δ) nvec`. -/
theorem pauliRotOp_conjTranspose (δ : ℝ) (nvec : Fin 3 → ℝ) :
    (pauliRotOp δ nvec)ᴴ = pauliRotOp (-δ) nvec := by
  rw [pauliRotOp_eq, pauliRotOp_eq, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_one, (TauCeti.isHermitian_pauli nvec).eq]
  simp [-Complex.ofReal_cos, -Complex.ofReal_sin, neg_div, Real.cos_neg, Real.sin_neg]

/-- For any unit vector `nvec`, `pauliRotOp δ nvec` is unitary. -/
theorem pauliRotOp_mem_unitaryGroup (δ : ℝ) {nvec : Fin 3 → ℝ} (hn : nvec ⬝ᵥ nvec = 1) :
    pauliRotOp δ nvec ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hstar : star (pauliRotOp δ nvec) = (pauliRotOp δ nvec)ᴴ := rfl
  rw [hstar, pauliRotOp_conjTranspose, pauliRotOp_eq, pauliRotOp_eq]
  have hself : TauCeti.pauli nvec * TauCeti.pauli nvec = 1 := by
    rw [TauCeti.pauli_mul_self, hn]
    simp
  have hcs : Real.cos (δ / 2) ^ 2 + Real.sin (δ / 2) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (δ / 2)
  have hcsC : ((Real.cos (δ / 2) : ℝ) : ℂ) ^ 2 + ((Real.sin (δ / 2) : ℝ) : ℂ) ^ 2 = 1 := by
    exact_mod_cast hcs
  set c : ℂ := ((Real.cos (δ / 2) : ℝ) : ℂ)
  set s : ℂ := ((Real.sin (δ / 2) : ℝ) : ℂ)
  simp only [neg_div, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, mul_neg, neg_smul,
    sub_neg_eq_add, sub_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, hself, smul_smul]
  have hI : Complex.I * s * (Complex.I * s) = -(s ^ 2) := by
    calc Complex.I * s * (Complex.I * s) = Complex.I ^ 2 * s ^ 2 := by ring
      _ = -1 * s ^ 2 := by rw [Complex.I_sq]
      _ = -(s ^ 2) := by ring
  have hc1 : c * c = c ^ 2 := by ring
  have hc2 : c * (Complex.I * s) = Complex.I * c * s := by ring
  have hc3 : Complex.I * s * c = Complex.I * c * s := by ring
  rw [hI, hc1, hc2, hc3]
  have hcancel :
      c ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (Complex.I * c * s) • TauCeti.pauli nvec +
          ((Complex.I * c * s) • TauCeti.pauli nvec - -(s ^ 2) • 1) =
        (c ^ 2 + s ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [neg_smul, sub_neg_eq_add, add_smul]
    abel
  rw [hcancel, hcsC, one_smul]

/-- For any unit vector `nvec`, `det (pauliRotOp δ nvec) = 1`, so `pauliRotOp δ nvec ∈ SU(2)`. -/
theorem det_pauliRotOp (δ : ℝ) {nvec : Fin 3 → ℝ} (hn : nvec ⬝ᵥ nvec = 1) :
    (pauliRotOp δ nvec).det = 1 := by
  rw [pauliRotOp_eq, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, TauCeti.pauli_apply,
    smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_ne_zero, zero_ne_one, ite_true, ite_false,
    mul_one, mul_zero, zero_sub]
  have hnorm : (nvec 0 : ℂ) ^ 2 + (nvec 1 : ℂ) ^ 2 + (nvec 2 : ℂ) ^ 2 = 1 := by
    have h : nvec 0 * nvec 0 + nvec 1 * nvec 1 + nvec 2 * nvec 2 = 1 := by
      simpa [dotProduct, Fin.sum_univ_three] using hn
    have hC : ((nvec 0 * nvec 0 + nvec 1 * nvec 1 + nvec 2 * nvec 2 : ℝ) : ℂ) = 1 := by
      exact_mod_cast h
    push_cast at hC
    linear_combination hC
  have hcs : ((Real.cos (δ / 2) : ℝ) : ℂ) ^ 2 + ((Real.sin (δ / 2) : ℝ) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (δ / 2)
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]
    norm_num
  have hgoal :
      (((Real.cos (δ / 2) : ℝ) : ℂ) - Complex.I * ↑(Real.sin (δ / 2)) * ↑(nvec 2)) *
          (((Real.cos (δ / 2) : ℝ) : ℂ) - Complex.I * ↑(Real.sin (δ / 2)) * -↑(nvec 2)) -
        -(Complex.I * ↑(Real.sin (δ / 2)) * (↑(nvec 0) - ↑(nvec 1) * Complex.I)) *
          -(Complex.I * ↑(Real.sin (δ / 2)) * (↑(nvec 0) + ↑(nvec 1) * Complex.I)) =
        (((Real.cos (δ / 2) : ℝ) : ℂ) ^ 2 + ((Real.sin (δ / 2) : ℝ) : ℂ) ^ 2) -
          ((Real.sin (δ / 2) : ℝ) : ℂ) ^ 2 *
            (1 - ((nvec 0 : ℂ) ^ 2 + (nvec 1 : ℂ) ^ 2 + (nvec 2 : ℂ) ^ 2)) := by
    linear_combination
      -(((Real.sin (δ / 2) : ℝ) : ℂ) ^ 2 * ((nvec 0 : ℂ) ^ 2 + (nvec 2 : ℂ) ^ 2) * hI2) +
      ((Real.sin (δ / 2) : ℝ) : ℂ) ^ 2 * (nvec 1 : ℂ) ^ 2 * hI4
  rw [hgoal, hcs, hnorm]
  ring

private theorem cross_anticomm (x y : Fin 3 → ℝ) :
    x ⨯₃ y = -(y ⨯₃ x) := by
  ext i
  fin_cases i <;> simp [crossProduct] <;> ring

private theorem cross_cross_self (n r : Fin 3 → ℝ) :
    n ⨯₃ (n ⨯₃ r) = (n ⬝ᵥ r) • n - (n ⬝ᵥ n) • r := by
  ext i
  fin_cases i <;>
    simp [crossProduct, dotProduct, Fin.sum_univ_three] <;>
    ring

private theorem dot_cross_self (n r : Fin 3 → ℝ) :
    n ⬝ᵥ (n ⨯₃ r) = 0 := by
  simp [crossProduct, dotProduct, Fin.sum_univ_three]
  ring

/-- Conjugating `TauCeti.pauli r` by `pauliRotOp δ nvec` produces `TauCeti.pauli` of the
Rodrigues-rotated vector `cos δ • r + sin δ • (nvec ⨯₃ r) + (1 - cos δ) (nvec ⬝ᵥ r) • nvec`. -/
theorem pauli_conjugate_pauliRotOp (δ : ℝ) {nvec : Fin 3 → ℝ} (hn : nvec ⬝ᵥ nvec = 1)
    (r : Fin 3 → ℝ) :
    pauliRotOp δ nvec * TauCeti.pauli r * (pauliRotOp δ nvec)ᴴ =
      TauCeti.pauli (Real.cos δ • r + Real.sin δ • (nvec ⨯₃ r) +
        ((1 - Real.cos δ) * (nvec ⬝ᵥ r)) • nvec) := by
  rw [pauliRotOp_conjTranspose, pauliRotOp_eq, pauliRotOp_eq]
  simp only [neg_div, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, mul_neg, neg_smul,
    sub_neg_eq_add]
  set c : ℂ := ((Real.cos (δ / 2) : ℝ) : ℂ)
  set s : ℂ := ((Real.sin (δ / 2) : ℝ) : ℂ)
  have hNRN : TauCeti.pauli nvec * TauCeti.pauli r * TauCeti.pauli nvec =
      (2 * ((nvec ⬝ᵥ r : ℝ) : ℂ)) • TauCeti.pauli nvec - TauCeti.pauli r := by
    rw [TauCeti.pauli_mul_pauli, add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul,
      TauCeti.pauli_mul_pauli, dotProduct_comm (nvec ⨯₃ r) nvec, dot_cross_self,
      cross_anticomm (nvec ⨯₃ r) nvec, cross_cross_self, hn]
    simp only [Complex.ofReal_zero, zero_smul, zero_add, map_neg, smul_neg, map_sub,
      map_smul, Complex.coe_smul, one_smul]
    rw [smul_smul, Complex.I_mul_I]
    simp only [neg_one_smul, neg_neg, sub_eq_add_neg]
    have htwo : ((nvec ⬝ᵥ r : ℝ) : ℂ) • TauCeti.pauli nvec +
        ((nvec ⬝ᵥ r : ℝ) : ℂ) • TauCeti.pauli nvec =
        (2 * ((nvec ⬝ᵥ r : ℝ) : ℂ)) • TauCeti.pauli nvec := by
      rw [← add_smul]; ring_nf
    have hassoc :
        ((nvec ⬝ᵥ r : ℝ) : ℂ) • TauCeti.pauli nvec +
            (((nvec ⬝ᵥ r : ℝ) : ℂ) • TauCeti.pauli nvec + -TauCeti.pauli r) =
          (((nvec ⬝ᵥ r : ℝ) : ℂ) • TauCeti.pauli nvec +
            ((nvec ⬝ᵥ r : ℝ) : ℂ) • TauCeti.pauli nvec) + -TauCeti.pauli r := by
      abel
    simp only [← Complex.coe_smul]
    rw [hassoc, htwo]
  have hcomm : TauCeti.pauli r * TauCeti.pauli nvec - TauCeti.pauli nvec * TauCeti.pauli r =
      (-2 * Complex.I) • TauCeti.pauli (nvec ⨯₃ r) := by
    rw [TauCeti.pauli_mul_sub_mul_pauli, cross_anticomm r nvec, map_neg, smul_neg, ← neg_smul]
    ring_nf
  have hcos : Real.cos δ = Real.cos (δ / 2) ^ 2 - Real.sin (δ / 2) ^ 2 := by
    simpa [mul_div_cancel₀ δ (two_ne_zero' ℝ)] using Real.cos_two_mul' (δ / 2)
  have hsin : Real.sin δ = 2 * Real.sin (δ / 2) * Real.cos (δ / 2) := by
    simpa [mul_div_cancel₀ δ (two_ne_zero' ℝ)] using Real.sin_two_mul (δ / 2)
  have h1mcos : 1 - Real.cos δ = 2 * Real.sin (δ / 2) ^ 2 := by
    have h := Real.cos_sq_add_sin_sq (δ / 2)
    linarith [hcos]
  have hexpand :
      (c • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (Complex.I * s) • TauCeti.pauli nvec) *
          TauCeti.pauli r *
          (c • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (Complex.I * s) • TauCeti.pauli nvec) =
        (c ^ 2) • TauCeti.pauli r +
          (Complex.I * c * s) •
            (TauCeti.pauli r * TauCeti.pauli nvec - TauCeti.pauli nvec * TauCeti.pauli r) +
          (s ^ 2) • (TauCeti.pauli nvec * TauCeti.pauli r * TauCeti.pauli nvec) := by
    simp only [sub_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      smul_smul, smul_sub]
    have hI : Complex.I * (s * (Complex.I * s)) = -(s ^ 2) := by
      calc Complex.I * (s * (Complex.I * s)) = Complex.I ^ 2 * s ^ 2 := by ring
        _ = -1 * s ^ 2 := by rw [Complex.I_sq]
        _ = -(s ^ 2) := by ring
    have hc1 : c * c = c ^ 2 := by ring
    have hc2 : c * (Complex.I * s) = Complex.I * c * s := by ring
    have hc3 : Complex.I * (s * c) = Complex.I * c * s := by ring
    simp only [mul_assoc, hI, hc1, hc2, hc3, neg_smul]
    abel
  rw [hexpand, hcomm, hNRN, map_add, map_add, map_smul, map_smul, map_smul, h1mcos, hcos, hsin]
  simp only [← Complex.coe_smul, smul_smul, smul_sub, Complex.ofReal_sub,
    Complex.ofReal_pow, Complex.ofReal_mul]
  have h1 : Complex.I * c * s * (-2 * Complex.I) = 2 * s * c := by
    calc Complex.I * c * s * (-2 * Complex.I) = -2 * Complex.I ^ 2 * s * c := by ring
      _ = -2 * (-1) * s * c := by rw [Complex.I_sq]
      _ = 2 * s * c := by ring
  rw [h1]
  have h2 : (↑(2 : ℝ) : ℂ) = 2 := by norm_num
  simp only [h2]
  change (c ^ 2) • TauCeti.pauli r + (2 * s * c) • TauCeti.pauli (nvec ⨯₃ r) +
      ((s ^ 2 * (2 * ↑(nvec ⬝ᵥ r))) • TauCeti.pauli nvec - s ^ 2 • TauCeti.pauli r) =
    (c ^ 2 - s ^ 2) • TauCeti.pauli r + (2 * s * c) • TauCeti.pauli (nvec ⨯₃ r) +
      (2 * s ^ 2 * ↑(nvec ⬝ᵥ r)) • TauCeti.pauli nvec
  rw [sub_smul]
  have hcoeff : s ^ 2 * (2 * ↑(nvec ⬝ᵥ r)) = 2 * s ^ 2 * ↑(nvec ⬝ᵥ r) := by ring
  rw [hcoeff]
  abel

private theorem pauli_blochVector_eq {ψ : EuclideanSpace ℂ (Fin 2)} (hψ : ‖ψ‖ = 1) :
    TauCeti.pauli (blochVector ψ) =
      (2 : ℂ) • Matrix.vecMulVec ψ.ofLp (star ψ.ofLp) - 1 := by
  have hnorm : (star ψ.ofLp ⬝ᵥ ψ.ofLp : ℂ) = 1 := by
    have hsq : ‖ψ‖ ^ 2 = 1 := by rw [hψ]; norm_num
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
    simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def,
      Complex.conj_mul'] at hsq ⊢
    exact_mod_cast hsq
  have hnorm_re : (ψ.ofLp 0).re ^ 2 + (ψ.ofLp 0).im ^ 2 +
      (ψ.ofLp 1).re ^ 2 + (ψ.ofLp 1).im ^ 2 = 1 := by
    have h := congrArg Complex.re hnorm
    simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def,
      Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.one_re] at h
    linarith
  have htr : ((2 : ℂ) • Matrix.vecMulVec ψ.ofLp (star ψ.ofLp) - 1).trace = 0 := by
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one]
    simp only [Fintype.card_fin, Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, smul_eq_mul]
    have hsum : ∑ i : Fin 2, ψ.ofLp i * star (ψ.ofLp i) = 1 := by
      simpa [dotProduct, mul_comm] using hnorm
    rw [hsum]
    norm_num
  have hherm : ((2 : ℂ) • Matrix.vecMulVec ψ.ofLp (star ψ.ofLp) - 1).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one]
    have h2 : star (2 : ℂ) = 2 := by simp
    rw [h2]
    congr 1
    ext i j
    simp [Matrix.vecMulVec_apply]
  rw [← TauCeti.pauli_pauliCoord hherm htr]
  congr 1
  ext k
  fin_cases k
  · have hk : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
    rw [hk]
    simp [blochVector_apply, TauCeti.pauliCoord_apply, TauCeti.pauli_apply,
      Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      RCLike.star_def]
    ring
  · have hk : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
    rw [hk]
    simp [blochVector_apply, TauCeti.pauliCoord_apply, TauCeti.pauli_apply,
      Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      RCLike.star_def]
    ring
  · have hk : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
    rw [hk]
    simp [blochVector_apply, TauCeti.pauliCoord_apply, TauCeti.pauli_apply,
      Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      RCLike.star_def]
    linarith

/-- **Action of `pauliRotOp` on Bloch vectors (Rodrigues' formula)**: for any unit qubit state `ψ`
and unit axis `nvec`, applying `pauliRotOp δ nvec` rotates `blochVector ψ` around `nvec` by
angle `δ`. -/
theorem blochVector_pauliRotOp_mulVec (δ : ℝ) {nvec : Fin 3 → ℝ} (hn : nvec ⬝ᵥ nvec = 1)
    {ψ : EuclideanSpace ℂ (Fin 2)} (hψ : ‖ψ‖ = 1) :
    blochVector (WithLp.toLp 2 (pauliRotOp δ nvec *ᵥ ψ.ofLp)) =
      Real.cos δ • blochVector ψ + Real.sin δ • (nvec ⨯₃ blochVector ψ) +
        ((1 - Real.cos δ) * (nvec ⬝ᵥ blochVector ψ)) • nvec := by
  set U := pauliRotOp δ nvec
  have hUmem := pauliRotOp_mem_unitaryGroup δ hn
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 hUmem
  have hUstarU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.1 hUmem
  have hnorm_Uψ : ‖WithLp.toLp 2 (U *ᵥ ψ.ofLp)‖ = 1 := by
    have hsq : ‖WithLp.toLp 2 (U *ᵥ ψ.ofLp)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hdot : (star (U *ᵥ ψ.ofLp) ⬝ᵥ (U *ᵥ ψ.ofLp) : ℂ) = 1 := by
        rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hUstarU,
          Matrix.vecMul_one]
        have hsq0 : ‖ψ‖ ^ 2 = 1 := by rw [hψ]; norm_num
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq0
        simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def,
          Complex.conj_mul'] at hsq0 ⊢
        exact_mod_cast hsq0
      have hre := congrArg Complex.re hdot
      simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.conj_mul',
        Complex.one_re] at hre
      rw [← hre]
      simp only [Fin.sum_univ_two, Complex.add_re, ← Complex.ofReal_pow, Complex.ofReal_re]
    nlinarith [norm_nonneg (WithLp.toLp 2 (U *ᵥ ψ.ofLp))]
  apply TauCeti.pauli_injective
  rw [pauli_blochVector_eq hnorm_Uψ, ← pauli_conjugate_pauliRotOp δ hn,
    pauli_blochVector_eq hψ]
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUU, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  congr 1
  ext i j
  dsimp only [U]
  simp only [Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.mulVec, Matrix.conjTranspose_apply,
    dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def, map_add, map_mul]
  ring

/-- Along any meridian of azimuth `φ`, `pauliRotOp s (meridianAxis φ)` shifts the polar angle of
`blochState ξ φ` from `ξ` to `ξ - s` with zero phase error. -/
theorem pauliRotOp_meridian_mulVec (s ξ φ : ℝ) :
    WithLp.toLp 2 (pauliRotOp s (meridianAxis φ) *ᵥ (blochState ξ φ).ofLp) =
      blochState (ξ - s) φ := by
  have hexp_pos : Complex.exp (Complex.I * ↑φ) = ↑(Real.cos φ) + ↑(Real.sin φ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I]
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hcos_sub : Real.cos ((ξ - s) / 2) =
      Real.cos (s / 2) * Real.cos (ξ / 2) + Real.sin (s / 2) * Real.sin (ξ / 2) := by
    have h : (ξ - s) / 2 = ξ / 2 - s / 2 := by ring
    rw [h, Real.cos_sub]
    ring
  have hsin_sub : Real.sin ((ξ - s) / 2) =
      Real.sin (ξ / 2) * Real.cos (s / 2) - Real.cos (ξ / 2) * Real.sin (s / 2) := by
    have h : (ξ - s) / 2 = ξ / 2 - s / 2 := by ring
    rw [h, Real.sin_sub]
  ext i
  fin_cases i
  · have hi : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
    rw [hi]
    simp only [blochState_apply_zero, blochState_apply_one, pauliRotOp_eq, meridianAxis_eq,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, TauCeti.pauli_apply, smul_eq_mul, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.isValue, zero_ne_one, ite_true, ite_false, mul_one, mul_zero, zero_sub]
    rw [hexp_pos, hcos_sub]
    have hcs : ((Real.cos φ : ℝ) : ℂ) ^ 2 + ((Real.sin φ : ℝ) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq φ
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_zero, Complex.ofReal_neg]
    linear_combination ((Real.sin (s / 2) : ℝ) : ℂ) * ((Real.sin (ξ / 2) : ℝ) : ℂ) * hcs -
      ((Real.sin (s / 2) : ℝ) : ℂ) * ((Real.sin (ξ / 2) : ℝ) : ℂ) *
        (((Real.cos φ : ℝ) : ℂ) ^ 2 + ((Real.sin φ : ℝ) : ℂ) ^ 2) * hI2 -
      ((Real.sin (s / 2) : ℝ) : ℂ) * ((Real.sin (ξ / 2) : ℝ) : ℂ) *
        ((Real.sin φ : ℝ) : ℂ) * ((Real.cos φ : ℝ) : ℂ) * hI3
  · have hi : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
    rw [hi]
    simp only [blochState_apply_zero, blochState_apply_one, pauliRotOp_eq, meridianAxis_eq,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, TauCeti.pauli_apply, smul_eq_mul, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.isValue, one_ne_zero, ite_true, ite_false, mul_one, mul_zero, zero_sub]
    rw [hexp_pos, hsin_sub]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_zero, Complex.ofReal_neg]
    linear_combination ((Real.sin (s / 2) : ℝ) : ℂ) * ((Real.cos (ξ / 2) : ℝ) : ℂ) *
      ((Real.cos φ : ℝ) : ℂ) * hI2

/-- The up-rotation `U^u_{ii-ij} = U(B i j, meridianAxis φ_i)` maps the equator city state
`|P_{ii}⟩` to the auxiliary state `|P_{ij}⟩` (`main.tex:181–184`). -/
theorem pauliRotOp_up_cityState {N : ℕ} (B : Fin N → Fin N → ℝ) {i j : Fin N} (hij : i ≠ j) :
    WithLp.toLp 2
      (pauliRotOp (B i j) (meridianAxis (equatorAzimuth N i)) *ᵥ (cityState B i i).ofLp) =
      cityState B i j := by
  rw [cityState_self, cityState_ne B hij]
  exact pauliRotOp_meridian_mulVec (B i j) (Real.pi / 2) (equatorAzimuth N i)

/-- **Formalization note (`main.tex:180`, Eq. `U`)**: using the literal rotation angle
`δ = arccos ⟨P_{ij}|P_{ii}⟩ = s_{ij}/2` in `U(δ, n)` moves `|P_{ii}⟩` only halfway along the
meridian (`z`-coordinate `sin(s_{ij}/2)` instead of `sin(s_{ij})`), so the rotated state does not
equal `|P_{ij}⟩` whenever `0 < s_{ij} ≤ π/2`. -/
theorem pauliRotOp_half_angle_ne {N : ℕ} (B : Fin N → Fin N → ℝ) {i j : Fin N} (hij : i ≠ j)
    (hpos : 0 < B i j) (hhi : B i j ≤ Real.pi / 2) :
    let δ := Real.arccos (⟪cityState B i j, cityState B i i⟫_ℂ).re
    blochVector (WithLp.toLp 2
      (pauliRotOp δ (meridianAxis (equatorAzimuth N i)) *ᵥ (cityState B i i).ofLp)) ≠
      blochVector (cityState B i j) := by
  intro δ
  have hδ : δ = B i j / 2 := by
    simp only [δ, inner_cityState_self_eq_cos_half B hij, Complex.ofReal_re]
    exact Real.arccos_cos (by linarith) (by linarith [Real.pi_pos])
  rw [hδ, cityState_self, pauliRotOp_meridian_mulVec, blochVector_blochState,
    blochVector_cityState_ne B hij]
  intro h
  have h2 := congrFun h 2
  simp [Real.cos_pi_div_two_sub] at h2
  have hlt : Real.sin (B i j / 2) < Real.sin (B i j) :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) hhi (by linarith)
  linarith

/-! ### Quantum Optimal Time Functional `T` (Step III(a)) -/

/-- `τ(ψ, ψ) = 0` for any unit qubit state `ψ` (`main.tex:211`). -/
theorem blochOptimalTime_self (ω : ℝ) {ψ : EuclideanSpace ℂ (Fin 2)} (hψ : ‖ψ‖ = 1) :
    blochOptimalTime ω ψ ψ = 0 := by
  rw [blochOptimalTime_eq]
  have h : (⟪ψ, ψ⟫_ℂ).re = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hψ]
    simp
  rw [h, Real.arccos_one, mul_zero]

/-- `τ(ψ, φ) = (π/2) / |ω|` for any orthonormal states `ψ, φ` (`main.tex:211`). -/
theorem blochOptimalTime_orthonormal (ω : ℝ) {ψ φ : EuclideanSpace ℂ (Fin 2)}
    (horth : ⟪φ, ψ⟫_ℂ = 0) :
    blochOptimalTime ω ψ φ = Real.pi / (2 * |ω|) := by
  rw [blochOptimalTime_eq, horth, Complex.zero_re, Real.arccos_zero]
  ring

/-- Along each meridian (`i ≠ j`) with `0 ≤ B i j ≤ π/2`, `τ_{ii-ij} = B i j / (2 |ω|)`
(`main.tex:208`, Eq. `tau`). -/
theorem blochOptimalTime_cityState (ω : ℝ) {N : ℕ} (B : Fin N → Fin N → ℝ)
    {i j : Fin N} (hij : i ≠ j) (hlo : 0 ≤ B i j) (hhi : B i j ≤ Real.pi / 2) :
    blochOptimalTime ω (cityState B i i) (cityState B i j) = B i j / (2 * |ω|) := by
  rw [blochOptimalTime_eq, inner_cityState_self_eq_cos_half B hij, Complex.ofReal_re,
    Real.arccos_cos (by linarith) (by linarith [Real.pi_pos])]
  ring

/-- For any `(n + 1)`-city TSP with `n ≥ 1` and `0 ≤ B i j ≤ π/2` (`i ≠ j`), the Bloch-sphere
time functional along every Hamiltonian cycle `σ` satisfies `T(σ) = D(σ) / (2 |ω|)`
(`main.tex:202, 211`, Eq. `T`). -/
theorem blochTourTime_eq_div {n : ℕ} (hn : 1 ≤ n)
    {B : Fin (n + 1) → Fin (n + 1) → ℝ} (ω : ℝ)
    (hB : ∀ i j, i ≠ j → 0 ≤ B i j ∧ B i j ≤ Real.pi / 2)
    (σ : Equiv.Perm (Fin n)) :
    blochTourTime B ω σ = tourCost B σ / (2 * |ω|) := by
  rw [blochTourTime_eq_sum, tourCost_eq_sum]
  have hterms :
      ∑ k : Fin (n + 1),
          blochOptimalTime ω (cityState B (tourCity σ k) (tourCity σ k))
            (cityState B (tourCity σ k) (tourCity σ (k + 1))) =
        ∑ k : Fin (n + 1), B (tourCity σ k) (tourCity σ (k + 1)) / (2 * |ω|) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have hne := tourCity_ne_succ hn σ k
    exact blochOptimalTime_cityState ω B hne (hB _ _ hne).1 (hB _ _ hne).2
  rw [hterms, ← Finset.sum_div]

/-- Universal one-to-one correspondence between minimum Bloch time `T` and minimum TSP cost `D`:
`T = D / (2 |ω|)` for all `n ≥ 1`, `ω ≠ 0`, and `0 ≤ B i j ≤ π/2` (`main.tex:202, 211`). -/
theorem blochOptTime_eq_div {n : ℕ} (hn : 1 ≤ n)
    {B : Fin (n + 1) → Fin (n + 1) → ℝ} {ω : ℝ} (hω : ω ≠ 0)
    (hB : ∀ i j, i ≠ j → 0 ≤ B i j ∧ B i j ≤ Real.pi / 2) :
    blochOptTime B ω = tspOptCost B / (2 * |ω|) := by
  rw [blochOptTime_eq_heldKarp, tspOptCost_eq_heldKarp]
  have hoff : ∀ i j : Fin (n + 1), i ≠ j →
      blochOptimalTime ω (cityState B i i) (cityState B i j) = (1 / (2 * |ω|)) * B i j := by
    intro i j hij
    rw [blochOptimalTime_cityState ω B hij (hB i j hij).1 (hB i j hij).2]
    ring
  rw [heldKarp_congr_offDiag hn hoff, heldKarp_const_mul B (by positivity)]
  ring

/-- A Hamiltonian cycle minimizes the Bloch-sphere time functional `T` if and only if it minimizes
the classical TSP cost `D` (`main.tex:211, 365`). -/
theorem isMin_blochTourTime_iff {n : ℕ} (hn : 1 ≤ n)
    {B : Fin (n + 1) → Fin (n + 1) → ℝ} {ω : ℝ} (hω : ω ≠ 0)
    (hB : ∀ i j, i ≠ j → 0 ≤ B i j ∧ B i j ≤ Real.pi / 2)
    (σ : Equiv.Perm (Fin n)) :
    (∀ τ, blochTourTime B ω σ ≤ blochTourTime B ω τ) ↔
      (∀ τ, tourCost B σ ≤ tourCost B τ) := by
  have hpos : 0 < 2 * |ω| := by positivity
  simp_rw [blochTourTime_eq_div hn ω hB]
  constructor
  · intro h τ
    exact (div_le_div_iff_of_pos_right hpos).1 (h τ)
  · intro h τ
    exact (div_le_div_iff_of_pos_right hpos).2 (h τ)

/-- Exact correspondence between the Bloch-sphere time functional `T` and the classical discrete
Brachistochrone time functional `Q`: `T(σ) = (v / (2 |ω|)) * Q(σ)` (`main.tex:211`). -/
theorem blochTourTime_eq_brachistochrone_mul {n : ℕ} (hn : 1 ≤ n)
    {B : Fin (n + 1) → Fin (n + 1) → ℝ} {Δx v ω : ℝ}
    (hΔx : 0 < Δx) (hv : 0 < v) (hBΔx : ∀ i j, i ≠ j → Δx ≤ B i j)
    (hBhi : ∀ i j, i ≠ j → B i j ≤ Real.pi / 2)
    (σ : Equiv.Perm (Fin n)) :
    blochTourTime B ω σ = (v / (2 * |ω|)) * brachistochroneTourTime B Δx v σ := by
  have hB : ∀ i j, i ≠ j → 0 ≤ B i j ∧ B i j ≤ Real.pi / 2 := fun i j hij =>
    ⟨le_trans hΔx.le (hBΔx i j hij), hBhi i j hij⟩
  rw [blochTourTime_eq_div hn ω hB, brachistochroneTourTime_eq_div hn hΔx hBΔx]
  field_simp [hv.ne']

end Papers.arxiv_2407_17207
