module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Florentin Münch, Melchior Wirth, Haonan Zhang, "Intertwining Curvature Bounds for Graphs and
Quantum Markov Semigroups", arXiv:2401.05179 (v1), https://arxiv.org/abs/2401.05179v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2401_05179.QMS.FODCProp

import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# Alicki-Type Quantum Markov Semigroup Generators

Formalizes the Alicki Lindblad-form generator
$\mathcal{L}(A) = \sum_{j=1}^d \big(e^{-\omega_j/2} v_j^* [v_j, A] -
e^{\omega_j/2} [v_j, A] v_j^*\big)$ (`alickiGenerator`), relates it to Alicki's original paired
representation (`alickiGenerator_eq_alicki_form`) and the tracially symmetric self-adjoint form
(`alickiGenerator_zero_eq_selfAdjoint_form`), proves its GNS symmetry with respect to $\sigma$
when $\sigma v_j \sigma^{-1} = e^{-\omega_j} v_j$ (`alickiGenerator_isGNSSymmetric`), and proves
that it generates a quantum Markov semigroup via the Lie–Trotter product formula
(`alickiGenerator_isQMSGenerator`).

## Main declarations

- `QuantumMarkovSemigroup.alickiGenerator`: Alicki-type QMS generator.
- `QuantumMarkovSemigroup.alickiGenerator_eq_alicki_form`: equivalence with Alicki's paired form
  $\sum_{j=1}^d e^{-\omega_j/2}(v_j^* [v_j, A] - [v_j^*, A] v_j)$.
- `QuantumMarkovSemigroup.alickiGenerator_zero_eq_selfAdjoint_form`: specialization at
  $\omega = 0$ with Hermitian $v_j$ to $\sum_{j=1}^d (v_j^2 A + A v_j^2 - 2 v_j A v_j)$.
- `QuantumMarkovSemigroup.modularPower_conj_eq_exp_smul`: modular eigenoperator formula
  $\sigma^z M \sigma^{-z} = e^{-\omega z} M$ from $\sigma M \sigma^{-1} = e^{-\omega} M$.
- `QuantumMarkovSemigroup.alickiGenerator_isGNSSymmetric`: GNS symmetry of `alickiGenerator`.
- `QuantumMarkovSemigroup.alickiGenerator_isQMSGenerator`: unitality and complete positivity of
  $e^{-t \mathcal{L}}$ via Lie–Trotter.

## Source correspondence

Formalizes `Draft_2024_01_09_f.tex`, Section 3 (lines 927–945,
1020–1036, and 1246–1279): Alicki's representation (`[Ali76]`), tracially symmetric form, and
generator properties used in `lem:Alicki_fodc` and `thm:intertwining_QMS_very_commuting`.

## Formalization notes

None.
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder Matrix

namespace Papers.arxiv_2401_05179

namespace QuantumMarkovSemigroup

section AlickiSetup

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Alicki-type GNS-symmetric QMS generator
`L(A) = ∑ j, (exp (-ω j / 2) • (v j)ᴴ * [v j, A] - exp (ω j / 2) • [v j, A] * (v j)ᴴ)`. -/
noncomputable def alickiGenerator {d : ℕ} (v : Fin d → Matrix ι ι ℂ) (ω : Fin d → ℝ) :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun A := ∑ j : Fin d,
    (((Real.exp (-ω j / 2) : ℝ) : ℂ) • (v j)ᴴ * (v j * A - A * v j) -
     ((Real.exp (ω j / 2) : ℝ) : ℂ) • (v j * A - A * v j) * (v j)ᴴ)
  map_add' A B := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    noncomm_ring
    simp only [smul_add]
    abel
  map_smul' c A := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [RingHom.id_apply, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, smul_sub, smul_smul, mul_comm c]

lemma alickiGenerator_apply {d : ℕ} (v : Fin d → Matrix ι ι ℂ) (ω : Fin d → ℝ)
    (A : Matrix ι ι ℂ) :
    alickiGenerator v ω A = ∑ j : Fin d,
      (((Real.exp (-ω j / 2) : ℝ) : ℂ) • (v j)ᴴ * (v j * A - A * v j) -
       ((Real.exp (ω j / 2) : ℝ) : ℂ) • (v j * A - A * v j) * (v j)ᴴ) := rfl

/-- Under a pairing permutation `inv` satisfying $v_{\mathrm{inv}(j)} = v_j^*$ and
$\omega_{\mathrm{inv}(j)} = -\omega_j$, the generator equals Alicki's paired form
$\sum_{j=1}^d e^{-\omega_j/2}\big(v_j^*[v_j, A] - [v_j^*, A]v_j\big)$. -/
lemma alickiGenerator_eq_alicki_form {d : ℕ} (v : Fin d → Matrix ι ι ℂ) (ω : Fin d → ℝ)
    (inv : Equiv.Perm (Fin d)) (hv_star : ∀ j, v (inv j) = (v j)ᴴ)
    (hω_neg : ∀ j, ω (inv j) = -ω j) (A : Matrix ι ι ℂ) :
    alickiGenerator v ω A = ∑ j : Fin d, ((Real.exp (-ω j / 2) : ℝ) : ℂ) •
      ((v j)ᴴ * (v j * A - A * v j) - ((v j)ᴴ * A - A * (v j)ᴴ) * v j) := by
  rw [alickiGenerator_apply, Finset.sum_sub_distrib]
  have hsecond :
      ∑ j : Fin d, ((Real.exp (ω j / 2) : ℝ) : ℂ) • (v j * A - A * v j) * (v j)ᴴ =
      ∑ j : Fin d, ((Real.exp (-ω j / 2) : ℝ) : ℂ) • (((v j)ᴴ * A - A * (v j)ᴴ) * v j) := by
    rw [← Equiv.sum_comp inv (fun j ↦
      ((Real.exp (ω j / 2) : ℝ) : ℂ) • (v j * A - A * v j) * (v j)ᴴ)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hω_neg j, hv_star j, Matrix.conjTranspose_conjTranspose, neg_div, Matrix.smul_mul]
  rw [hsecond, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.smul_mul, ← smul_sub]

/-- For $\omega = 0$ and Hermitian jump operators $v_j^* = v_j$, `alickiGenerator v 0` reduces
to the tracially symmetric form $\sum_{j=1}^d (v_j^2 A + A v_j^2 - 2 v_j A v_j)$. -/
lemma alickiGenerator_zero_eq_selfAdjoint_form {d : ℕ} (v : Fin d → Matrix ι ι ℂ)
    (hv : ∀ j, (v j).IsHermitian) (A : Matrix ι ι ℂ) :
    alickiGenerator v 0 A =
      ∑ j : Fin d, (v j ^ 2 * A + A * v j ^ 2 - (2 : ℂ) • (v j * A * v j)) := by
  rw [alickiGenerator_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.zero_apply, neg_zero, zero_div, Real.exp_zero, Complex.ofReal_one, one_smul,
    (hv j).eq, pow_two]
  rw [show (2 : ℂ) • (v j * A * v j) = v j * A * v j + v j * A * v j from by
    rw [← one_add_one_eq_two, add_smul, one_smul]]
  noncomm_ring

/-- If $\sigma M \sigma^{-1} = e^{-\omega} M$ for a positive definite matrix $\sigma$, then
$\sigma^z M \sigma^{-z} = e^{-\omega z} M$ for every $z \in \mathbb{C}$. -/
lemma modularPower_conj_eq_exp_smul {σ : Matrix ι ι ℂ} (hσ : σ.PosDef)
    {M : Matrix ι ι ℂ} {ω : ℝ} (hmod : σ * M * σ⁻¹ = ((Real.exp (-ω) : ℝ) : ℂ) • M) (z : ℂ) :
    modularPower σ z M = Complex.exp (-((ω : ℂ) * z)) • M := by
  let u := hσ.isHermitian.eigenvectorUnitary
  let lam := hσ.isHermitian.eigenvalues
  let E' : ι → ι → Matrix ι ι ℂ := fun a b ↦
    Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) u (Matrix.single a b 1)
  have hE' : ∀ (w : ℂ) (a b : ι), modularPower σ w (E' a b) =
      Complex.exp (w * ((Real.log (lam a) : ℂ) - Real.log (lam b))) • E' a b := fun w a b ↦ by
    have hmul : Matrix.diagonal (fun i ↦ Complex.exp (w * (Real.log (lam i) : ℂ))) *
        Matrix.single a b 1 *
        Matrix.diagonal (fun i ↦ Complex.exp (-w * (Real.log (lam i) : ℂ))) =
        Complex.exp (w * ((Real.log (lam a) : ℂ) - Real.log (lam b))) • Matrix.single a b 1 := by
      ext i j; simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.single_apply,
        Matrix.smul_apply, smul_eq_mul]
      by_cases hia : i = a
      · subst hia; by_cases hjb : j = b
        · subst hjb; simp [← Complex.exp_add]; congr 1; ring
        · simp [Ne.symm hjb]
      · have h0 : (∑ x : ι, if a = x ∧ b = j then
            if i = x then Complex.exp (w * (Real.log (lam i) : ℂ)) else 0 else 0) = 0 :=
          Finset.sum_eq_zero fun x _ ↦ by
            by_cases hxa : a = x
            · subst hxa; simp [hia]
            · simp [hxa]
        have h1 : ¬(a = i ∧ b = j) := fun h ↦ hia h.1.symm
        simp [h0, h1]
    rw [modularPower_def, matrixCpow_eq_of_posDef hσ, matrixCpow_eq_of_posDef hσ]
    change Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) u _ *
        Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) u (Matrix.single a b 1) *
        Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) u _ = _
    rw [← map_mul, ← map_mul, hmul, map_smul]
  have hE'1 : ∀ a b : ι, modularPower σ 1 (E' a b) = ((lam a / lam b : ℝ) : ℂ) • E' a b :=
    fun a b ↦ by
      rw [hE' 1 a b, one_mul, ← Complex.ofReal_sub, ← Complex.ofReal_exp,
        ← Real.log_div (hσ.eigenvalues_pos a).ne' (hσ.eigenvalues_pos b).ne',
        Real.exp_log (div_pos (hσ.eigenvalues_pos a) (hσ.eigenvalues_pos b))]
  have hE'_conj : ∀ p q : ι,
      Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) (star u) (E' p q) = Matrix.single p q 1 := by
    intro p q; simp only [E', ← Unitary.conjStarAlgAut_mul_apply, Unitary.star_mul_self, map_one]
    rfl
  let c : ι → ι → ℂ := fun k l ↦ Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) (star u) M k l
  have hM : M = ∑ k : ι, ∑ l : ι, c k l • E' k l := by
    have hA : M = Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) u
        (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) (star u) M) := by
      rw [← Unitary.conjStarAlgAut_mul_apply]; simp
    conv_lhs => rw [hA, matrix_eq_sum_single (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) (star u) M)]
    simp only [map_sum, map_smul, E', c]
  have hM1 : modularPower σ 1 M = ((Real.exp (-ω) : ℝ) : ℂ) • M := by
    rw [modularPower_one hσ]; exact hmod
  have hcoeff : ∀ k l : ι, c k l * ((lam k / lam l : ℝ) : ℂ) =
      c k l * ((Real.exp (-ω) : ℝ) : ℂ) := fun k l ↦ by
    have hL : Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) (star u)
        (modularPower σ 1 M) k l = c k l * ((lam k / lam l : ℝ) : ℂ) := by
      conv_lhs => rw [hM, ← modularPowerLin_apply]
      simp only [map_sum, map_smul, modularPowerLin_apply, hE'1, hE'_conj, Matrix.sum_apply,
        Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
      rw [Finset.sum_eq_single k (fun p _ hp ↦ Finset.sum_eq_zero fun q _ ↦ by simp [hp])
        (fun hk ↦ absurd (Finset.mem_univ k) hk)]
      rw [Finset.sum_eq_single l (fun q _ hq ↦ by simp [hq])
        (fun hl ↦ absurd (Finset.mem_univ l) hl)]
      simp [mul_comm]
    have hR : Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) (star u)
        (((Real.exp (-ω) : ℝ) : ℂ) • M) k l = c k l * ((Real.exp (-ω) : ℝ) : ℂ) := by
      simp [c, mul_comm]
    rw [← hL, ← hR]; exact congrFun (congrFun (congrArg _ hM1) k) l
  have hcexp : ∀ k l : ι,
      c k l * Complex.exp (z * ((Real.log (lam k) : ℂ) - Real.log (lam l))) =
      c k l * Complex.exp (-((ω : ℂ) * z)) := fun k l ↦ by
    by_cases hckl : c k l = 0; · simp [hckl]
    have hratioR : lam k / lam l = Real.exp (-ω) :=
      Complex.ofReal_inj.mp (mul_left_cancel₀ hckl (hcoeff k l))
    have hlogC : (Real.log (lam k) : ℂ) - Real.log (lam l) = -(ω : ℂ) := by
      exact_mod_cast (by
        rw [← Real.log_div (hσ.eigenvalues_pos k).ne' (hσ.eigenvalues_pos l).ne',
          hratioR, Real.log_exp])
    rw [hlogC, show z * -(ω : ℂ) = -((ω : ℂ) * z) by ring]
  conv_lhs => rw [hM, ← modularPowerLin_apply]
  simp only [map_sum, map_smul, modularPowerLin_apply, hE' z, smul_smul, hcexp]
  conv_rhs => rw [hM, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by rw [smul_smul, mul_comm]

lemma alickiGenerator_isGNSSymmetric [Nonempty ι] {σ : Matrix ι ι ℂ} (hσ : σ.PosDef)
    {d : ℕ} (v : Fin d → Matrix ι ι ℂ) (ω : Fin d → ℝ) (inv : Equiv.Perm (Fin d))
    (hv_star : ∀ j, v (inv j) = (v j)ᴴ)
    (hω_neg : ∀ j, ω (inv j) = -ω j)
    (hmod : ∀ j, σ * v j * σ⁻¹ = ((Real.exp (-ω j) : ℝ) : ℂ) • v j) :
    IsGNSSymmetric σ (alickiGenerator v ω) := by
  rw [isGNSSymmetric_iff_gnsAdjoint_eq hσ, eq_comm, eq_gnsAdjoint_iff hσ]
  intro A B
  have hdet : IsUnit σ.det := (Matrix.isUnit_iff_isUnit_det σ).mp hσ.isUnit
  have hσvσ : ∀ j, σ⁻¹ * v j * σ = ((Real.exp (ω j) : ℝ) : ℂ) • v j := fun j ↦ by
    have h1 := congrArg (fun M ↦ σ⁻¹ * M * σ) (hmod j)
    simp only [Matrix.mul_smul, Matrix.smul_mul] at h1
    have hlhs : σ⁻¹ * (σ * v j * σ⁻¹) * σ = v j := by
      calc σ⁻¹ * (σ * v j * σ⁻¹) * σ
          = (σ⁻¹ * σ) * v j * (σ⁻¹ * σ) := by simp only [Matrix.mul_assoc]
        _ = v j := by rw [Matrix.nonsing_inv_mul σ hdet, Matrix.one_mul, Matrix.mul_one]
    rw [hlhs] at h1
    have h2 := congrArg (fun M ↦ ((Real.exp (ω j) : ℝ) : ℂ) • M) h1.symm
    rw [smul_smul, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      Complex.ofReal_one, one_smul] at h2
    exact h2
  have hmod_star : ∀ j, σ * (v j)ᴴ * σ⁻¹ = ((Real.exp (ω j) : ℝ) : ℂ) • (v j)ᴴ := fun j ↦ by
    rw [← hv_star j, hmod (inv j), hω_neg j, neg_neg]
  have hterm : ∀ j : Fin d,
      normTrace ((((Real.exp (-ω j / 2) : ℝ) : ℂ) • (v j)ᴴ * (v j * A - A * v j) -
        ((Real.exp (ω j / 2) : ℝ) : ℂ) • (v j * A - A * v j) * (v j)ᴴ) * B * σ) =
      normTrace (A * (((Real.exp (-ω (inv j) / 2) : ℝ) : ℂ) •
          (v (inv j))ᴴ * (v (inv j) * B - B * v (inv j)) -
        ((Real.exp (ω (inv j) / 2) : ℝ) : ℂ) •
          (v (inv j) * B - B * v (inv j)) * (v (inv j))ᴴ) * σ) := fun j ↦ by
    have hs1 : (v j)ᴴ * (v j * A) * B * σ =
        ((v j)ᴴ * v j) * (A * B * σ) := by simp only [Matrix.mul_assoc]
    have hinv1 : σ⁻¹ * σ = 1 := Matrix.nonsing_inv_mul σ hdet
    have hmid : (v j)ᴴ * v j = (v j)ᴴ * (σ⁻¹ * (σ * (v j * (σ⁻¹ * σ)))) := by
      rw [hinv1, Matrix.mul_one, ← Matrix.mul_assoc σ⁻¹ σ (v j), hinv1, Matrix.one_mul]
    have hcomm_vv : σ * ((v j)ᴴ * v j) = ((v j)ᴴ * v j) * σ := by
      calc σ * ((v j)ᴴ * v j)
          = σ * ((v j)ᴴ * (σ⁻¹ * (σ * (v j * (σ⁻¹ * σ))))) := by rw [hmid]
        _ = (σ * (v j)ᴴ * σ⁻¹) * (σ * v j * σ⁻¹) * σ := by
            simp only [Matrix.mul_assoc]
        _ = (((Real.exp (ω j) : ℝ) : ℂ) • (v j)ᴴ) * (((Real.exp (-ω j) : ℝ) : ℂ) • v j) * σ := by
            rw [hmod_star j, hmod j]
        _ = ((v j)ᴴ * v j) * σ := by
            rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add,
              add_neg_cancel, Real.exp_zero, Complex.ofReal_one, one_smul]
    have h1 : normTrace ((v j)ᴴ * (v j * A) * B * σ) =
        normTrace (A * (B * (v j)ᴴ * v j) * σ) := by
      rw [hs1, normTrace_mul_comm ((v j)ᴴ * v j) (A * B * σ)]
      congr 1; simp only [Matrix.mul_assoc, hcomm_vv]
    have h2 : normTrace ((v j)ᴴ * (A * v j) * B * σ) =
        normTrace (A * ((Real.exp (ω j) : ℝ) : ℂ) • (v j * B * (v j)ᴴ) * σ) := by
      calc normTrace ((v j)ᴴ * (A * v j) * B * σ)
          = normTrace (A * v j * B * σ * (v j)ᴴ) := by
            rw [Matrix.mul_assoc (v j)ᴴ (A * v j) B, Matrix.mul_assoc (v j)ᴴ,
              normTrace_mul_comm (v j)ᴴ]
        _ = normTrace (A * v j * B * (σ * (v j)ᴴ * σ⁻¹) * σ) := by
            congr 1; simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul σ hdet, Matrix.mul_one]
        _ = normTrace (A * ((Real.exp (ω j) : ℝ) : ℂ) • (v j * B * (v j)ᴴ) * σ) := by
            simp only [hmod_star j, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    have h3 : normTrace ((v j * A) * (v j)ᴴ * B * σ) =
        normTrace (A * ((Real.exp (-ω j) : ℝ) : ℂ) • ((v j)ᴴ * B * v j) * σ) := by
      calc normTrace ((v j * A) * (v j)ᴴ * B * σ)
          = normTrace (A * (v j)ᴴ * B * σ * v j) := by
            rw [Matrix.mul_assoc (v j) A (v j)ᴴ, Matrix.mul_assoc (v j),
              Matrix.mul_assoc (v j), normTrace_mul_comm (v j)]
        _ = normTrace (A * (v j)ᴴ * B * (σ * v j * σ⁻¹) * σ) := by
            congr 1; simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul σ hdet, Matrix.mul_one]
        _ = normTrace (A * ((Real.exp (-ω j) : ℝ) : ℂ) • ((v j)ᴴ * B * v j) * σ) := by
            simp only [hmod j, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    have h4 : normTrace ((A * v j) * (v j)ᴴ * B * σ) =
        normTrace (A * (v j * (v j)ᴴ * B) * σ) := by
      simp only [Matrix.mul_assoc]
    have hL : normTrace ((((Real.exp (-ω j / 2) : ℝ) : ℂ) • (v j)ᴴ * (v j * A - A * v j) -
          ((Real.exp (ω j / 2) : ℝ) : ℂ) • (v j * A - A * v j) * (v j)ᴴ) * B * σ) =
        ((Real.exp (-ω j / 2) : ℝ) : ℂ) * normTrace (A * (B * (v j)ᴴ * v j) * σ) -
        ((Real.exp (ω j / 2) : ℝ) : ℂ) * normTrace (A * (v j * B * (v j)ᴴ) * σ) -
        ((Real.exp (-ω j / 2) : ℝ) : ℂ) * normTrace (A * ((v j)ᴴ * B * v j) * σ) +
        ((Real.exp (ω j / 2) : ℝ) : ℂ) * normTrace (A * (v j * (v j)ᴴ * B) * σ) := by
      simp only [mul_sub, sub_mul, Matrix.smul_mul, normTrace_sub, normTrace_smul]
      rw [h1, h2, h3, h4]
      simp only [Matrix.mul_smul, Matrix.smul_mul, normTrace_smul]
      have ha1 : ((Real.exp (-ω j / 2) : ℝ) : ℂ) * ((Real.exp (ω j) : ℝ) : ℂ) =
          ((Real.exp (ω j / 2) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 1; ring_nf
      have ha2 : ((Real.exp (ω j / 2) : ℝ) : ℂ) * ((Real.exp (-ω j) : ℝ) : ℂ) =
          ((Real.exp (-ω j / 2) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 1; ring_nf
      rw [← mul_assoc ((Real.exp (-ω j / 2) : ℝ) : ℂ), ha1,
        ← mul_assoc ((Real.exp (ω j / 2) : ℝ) : ℂ), ha2]
      ring
    have hR : normTrace (A * (((Real.exp (-ω (inv j) / 2) : ℝ) : ℂ) •
          (v (inv j))ᴴ * (v (inv j) * B - B * v (inv j)) -
        ((Real.exp (ω (inv j) / 2) : ℝ) : ℂ) •
          (v (inv j) * B - B * v (inv j)) * (v (inv j))ᴴ) * σ) =
        ((Real.exp (-ω j / 2) : ℝ) : ℂ) * normTrace (A * (B * (v j)ᴴ * v j) * σ) -
        ((Real.exp (ω j / 2) : ℝ) : ℂ) * normTrace (A * (v j * B * (v j)ᴴ) * σ) -
        ((Real.exp (-ω j / 2) : ℝ) : ℂ) * normTrace (A * ((v j)ᴴ * B * v j) * σ) +
        ((Real.exp (ω j / 2) : ℝ) : ℂ) * normTrace (A * (v j * (v j)ᴴ * B) * σ) := by
      rw [hω_neg j, hv_star j, Matrix.conjTranspose_conjTranspose]
      simp only [neg_neg, neg_div, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        normTrace_sub, normTrace_smul, Matrix.mul_assoc]
      ring
    rw [hL, hR]
  rw [alickiGenerator_apply, alickiGenerator_apply, Finset.sum_mul, Finset.sum_mul, normTrace_sum,
    Matrix.mul_sum, Finset.sum_mul, normTrace_sum]
  rw [← Equiv.sum_comp inv (fun k ↦ normTrace (A * (((Real.exp (-ω k / 2) : ℝ) : ℂ) •
      (v k)ᴴ * (v k * B - B * v k) -
    ((Real.exp (ω k / 2) : ℝ) : ℂ) • (v k * B - B * v k) * (v k)ᴴ) * σ))]
  exact Finset.sum_congr rfl fun j _ ↦ hterm j

section LieTrotterAndQMS

private lemma norm_clm_exp_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (X : E →L[ℂ] E) :
    ‖NormedSpace.exp X‖ ≤ Real.exp ‖X‖ := by
  let _ : NormedAlgebra ℚ (E →L[ℂ] E) := NormedAlgebra.restrictScalars ℚ ℂ _
  have hsum : HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • X ^ n) (NormedSpace.exp X) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) X
  have hnorm_sum : Summable (fun n : ℕ ↦ ‖(n.factorial : ℂ)⁻¹ • X ^ n‖) :=
    NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) X
  have hreal_sum : HasSum (fun n : ℕ ↦ ‖X‖ ^ n / (n.factorial : ℝ)) (Real.exp ‖X‖) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ‖X‖
  rw [← hsum.tsum_eq, ← hreal_sum.tsum_eq]
  refine (norm_tsum_le_tsum_norm hnorm_sum).trans
    (hnorm_sum.tsum_le_tsum (fun n ↦ ?_) hreal_sum.summable)
  rcases n with _ | n
  · have h1 : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    simpa using h1
  · rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (norm_pow_le' X (Nat.succ_pos n)) (by positivity)

private lemma norm_clm_exp_sub_one_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (X : E →L[ℂ] E) :
    ‖NormedSpace.exp X - 1‖ ≤ ‖X‖ * Real.exp ‖X‖ := by
  let _ : NormedAlgebra ℚ (E →L[ℂ] E) := NormedAlgebra.restrictScalars ℚ ℂ _
  have hsum : HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • X ^ n) (NormedSpace.exp X) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) X
  have htail : HasSum (fun n : ℕ ↦ ((n + 1).factorial : ℂ)⁻¹ • X ^ (n + 1))
      (NormedSpace.exp X - 1) := by
    have h1 := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • X ^ n) 1).mpr hsum
    simpa [Finset.sum_range_one] using h1
  have hreal : HasSum (fun n : ℕ ↦ ‖X‖ * (‖X‖ ^ n / (n.factorial : ℝ)))
      (‖X‖ * Real.exp ‖X‖) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp ‖X‖).mul_left ‖X‖
  have hstep : ∀ n : ℕ, ‖((n + 1).factorial : ℂ)⁻¹ • X ^ (n + 1)‖ ≤
      ‖X‖ * (‖X‖ ^ n / (n.factorial : ℝ)) := fun n ↦ by
    rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul, ← mul_assoc, mul_comm ‖X‖]
    have hfac : ((n + 1).factorial : ℝ)⁻¹ ≤ (n.factorial : ℝ)⁻¹ :=
      inv_anti₀ (by exact_mod_cast Nat.factorial_pos n)
        (by exact_mod_cast Nat.factorial_le (Nat.le_succ n))
    calc ((n + 1).factorial : ℝ)⁻¹ * ‖X ^ (n + 1)‖
        ≤ ((n + 1).factorial : ℝ)⁻¹ * ‖X‖ ^ (n + 1) :=
          mul_le_mul_of_nonneg_left (norm_pow_le' X (Nat.succ_pos n)) (by positivity)
      _ ≤ (n.factorial : ℝ)⁻¹ * ‖X‖ ^ (n + 1) :=
          mul_le_mul_of_nonneg_right hfac (by positivity)
      _ = (n.factorial : ℝ)⁻¹ * ‖X‖ * ‖X‖ ^ n := by rw [pow_succ', mul_assoc]
  have hns : Summable (fun n : ℕ ↦ ‖((n + 1).factorial : ℂ)⁻¹ • X ^ (n + 1)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hstep hreal.summable
  rw [← htail.tsum_eq, ← hreal.tsum_eq]
  exact (norm_tsum_le_tsum_norm hns).trans (hns.tsum_le_tsum hstep hreal.summable)

private lemma norm_clm_exp_sub_one_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (X : E →L[ℂ] E) :
    ‖NormedSpace.exp X - 1 - X‖ ≤ ‖X‖ ^ 2 * Real.exp ‖X‖ := by
  let _ : NormedAlgebra ℚ (E →L[ℂ] E) := NormedAlgebra.restrictScalars ℚ ℂ _
  have hsum : HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • X ^ n) (NormedSpace.exp X) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) X
  have htail : HasSum (fun n : ℕ ↦ ((n + 2).factorial : ℂ)⁻¹ • X ^ (n + 2))
      (NormedSpace.exp X - 1 - X) := by
    have h1 := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • X ^ n) 2).mpr hsum
    simpa [Finset.sum_range_succ, Finset.sum_range_one, sub_sub] using h1
  have hreal : HasSum (fun n : ℕ ↦ ‖X‖ ^ 2 * (‖X‖ ^ n / (n.factorial : ℝ)))
      (‖X‖ ^ 2 * Real.exp ‖X‖) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp ‖X‖).mul_left (‖X‖ ^ 2)
  have hstep : ∀ n : ℕ, ‖((n + 2).factorial : ℂ)⁻¹ • X ^ (n + 2)‖ ≤
      ‖X‖ ^ 2 * (‖X‖ ^ n / (n.factorial : ℝ)) := fun n ↦ by
    rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul, ← mul_assoc, mul_comm (‖X‖ ^ 2)]
    have hfac : ((n + 2).factorial : ℝ)⁻¹ ≤ (n.factorial : ℝ)⁻¹ :=
      inv_anti₀ (by exact_mod_cast Nat.factorial_pos n)
        (by exact_mod_cast Nat.factorial_le (by omega))
    calc ((n + 2).factorial : ℝ)⁻¹ * ‖X ^ (n + 2)‖
        ≤ ((n + 2).factorial : ℝ)⁻¹ * ‖X‖ ^ (n + 2) :=
          mul_le_mul_of_nonneg_left (norm_pow_le' X (by omega)) (by positivity)
      _ ≤ (n.factorial : ℝ)⁻¹ * ‖X‖ ^ (n + 2) :=
          mul_le_mul_of_nonneg_right hfac (by positivity)
      _ = (n.factorial : ℝ)⁻¹ * ‖X‖ ^ 2 * ‖X‖ ^ n := by
          rw [pow_add, mul_comm (‖X‖ ^ n), ← mul_assoc]
  have hns : Summable (fun n : ℕ ↦ ‖((n + 2).factorial : ℂ)⁻¹ • X ^ (n + 2)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hstep hreal.summable
  rw [← htail.tsum_eq, ← hreal.tsum_eq]
  exact (norm_tsum_le_tsum_norm hns).trans (hns.tsum_le_tsum hstep hreal.summable)

private lemma tendsto_clm_lieTrotter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (A B : E →L[ℂ] E) :
    Filter.Tendsto (fun n : ℕ ↦
        (NormedSpace.exp (((n : ℝ)⁻¹ : ℂ) • A) *
          NormedSpace.exp (((n : ℝ)⁻¹ : ℂ) • B)) ^ n)
      Filter.atTop (nhds (NormedSpace.exp (A + B))) := by
  let _ : NormedAlgebra ℚ (E →L[ℂ] E) := NormedAlgebra.restrictScalars ℚ ℂ _
  let M : ℝ := ‖A‖ + ‖B‖
  let C : ℝ := (‖A‖ ^ 2 + ‖A‖ * ‖B‖ + ‖B‖ ^ 2 + ‖A + B‖ ^ 2) * Real.exp M
  have hpow_le : ∀ {K : ℝ}, 1 ≤ K → ∀ (w : E →L[ℂ] E), ‖w‖ ≤ K → ∀ m : ℕ, ‖w ^ m‖ ≤ K ^ m := by
    intro K hK w hw m
    rcases m with _ | m
    · have h1 : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      simpa using h1
    · exact (norm_pow_le' w (Nat.succ_pos m)).trans (pow_le_pow_left₀ (norm_nonneg w) hw _)
  have hdiff_pow : ∀ {K : ℝ}, 1 ≤ K → ∀ (u v : E →L[ℂ] E), ‖u‖ ≤ K → ‖v‖ ≤ K → ∀ m : ℕ,
      ‖u ^ m - v ^ m‖ ≤ (m : ℝ) * K ^ m * ‖u - v‖ := by
    intro K hK u v hu hv m
    induction m with
    | zero => simp
    | succ m ih =>
      have hid : u ^ (m + 1) - v ^ (m + 1) = u * (u ^ m - v ^ m) + (u - v) * v ^ m := by
        simp only [pow_succ', mul_sub, sub_mul]; abel
      rw [hid]
      have h1 : ‖u * (u ^ m - v ^ m)‖ ≤ K * ((m : ℝ) * K ^ m * ‖u - v‖) :=
        (norm_mul_le _ _).trans (mul_le_mul hu ih (norm_nonneg _) (by linarith))
      have h2 : ‖(u - v) * v ^ m‖ ≤ ‖u - v‖ * K ^ m :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hpow_le hK v hv m) (norm_nonneg _))
      have hKm : K ^ m ≤ K ^ (m + 1) := by
        rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hK
      have h3 : ‖u - v‖ * K ^ m ≤ K ^ (m + 1) * ‖u - v‖ := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right hKm (norm_nonneg _)
      calc ‖u * (u ^ m - v ^ m) + (u - v) * v ^ m‖
          ≤ ‖u * (u ^ m - v ^ m)‖ + ‖(u - v) * v ^ m‖ := norm_add_le _ _
        _ ≤ K * ((m : ℝ) * K ^ m * ‖u - v‖) + K ^ (m + 1) * ‖u - v‖ :=
            add_le_add h1 (h2.trans h3)
        _ = ((m + 1 : ℕ) : ℝ) * K ^ (m + 1) * ‖u - v‖ := by
            push_cast; rw [pow_succ]; ring
  have hbound : ∀ n : ℕ, 1 ≤ n →
      ‖(NormedSpace.exp (((n : ℝ)⁻¹ : ℂ) • A) * NormedSpace.exp (((n : ℝ)⁻¹ : ℂ) • B)) ^ n -
        NormedSpace.exp (A + B)‖ ≤ (Real.exp M * C) / (n : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hn_le1 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn)
    let r : ℝ := (n : ℝ)⁻¹
    let rA : E →L[ℂ] E := (r : ℂ) • A
    let rB : E →L[ℂ] E := (r : ℂ) • B
    let u := NormedSpace.exp rA * NormedSpace.exp rB
    let v := NormedSpace.exp ((r : ℂ) • (A + B))
    have hvn : v ^ n = NormedSpace.exp (A + B) := by
      have hsc : n • ((r : ℂ) • (A + B)) = A + B := by
        rw [← Nat.cast_smul_eq_nsmul ℂ n, smul_smul, show ((n : ℂ) * (r : ℂ)) = 1 by
          dsimp [r]; push_cast; exact mul_inv_cancel₀ (by exact_mod_cast hn_pos.ne'), one_smul]
      rw [← NormedSpace.exp_nsmul n, hsc]
    have hnorm_r : ∀ X : E →L[ℂ] E, ‖(r : ℂ) • X‖ = r * ‖X‖ := fun X ↦ by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hr_le : ∀ X : E →L[ℂ] E, ‖(r : ℂ) • X‖ ≤ ‖X‖ := fun X ↦ by
      rw [hnorm_r X]; exact mul_le_of_le_one_left (norm_nonneg _) hn_le1
    have hrAB_le : ‖(r : ℂ) • (A + B)‖ ≤ M :=
      (hr_le (A + B)).trans (norm_add_le A B)
    let K := Real.exp (r * M)
    have hK_ge1 : 1 ≤ K := Real.one_le_exp (by positivity)
    have hu_le : ‖u‖ ≤ K := by
      calc ‖u‖ ≤ ‖NormedSpace.exp rA‖ * ‖NormedSpace.exp rB‖ := norm_mul_le _ _
        _ ≤ Real.exp ‖rA‖ * Real.exp ‖rB‖ :=
            mul_le_mul (norm_clm_exp_le rA) (norm_clm_exp_le rB) (norm_nonneg _)
              (Real.exp_pos _).le
        _ = K := by
            rw [← Real.exp_add, hnorm_r A, hnorm_r B, ← mul_add]
    have hv_le : ‖v‖ ≤ K := by
      refine (norm_clm_exp_le _).trans (Real.exp_le_exp.mpr ?_)
      rw [hnorm_r (A + B)]
      exact mul_le_mul_of_nonneg_left (norm_add_le A B) (by positivity)
    have hKn : K ^ n = Real.exp M := by
      dsimp [K]
      rw [← Real.exp_nat_mul, show (n : ℝ) * (r * M) = M by
        dsimp [r]; field_simp [hn_pos.ne']]
    have huv_eq : u - v = (NormedSpace.exp rA - 1 - rA) * NormedSpace.exp rB +
        rA * (NormedSpace.exp rB - 1) + (NormedSpace.exp rB - 1 - rB) -
        (NormedSpace.exp ((r : ℂ) • (A + B)) - 1 - (r : ℂ) • (A + B)) := by
      simp only [u, v, rA, rB, smul_add]; noncomm_ring
    have huv_le : ‖u - v‖ ≤ r ^ 2 * C := by
      have ht1 : ‖(NormedSpace.exp rA - 1 - rA) * NormedSpace.exp rB‖ ≤
          r ^ 2 * ‖A‖ ^ 2 * Real.exp M := by
        have ha : ‖NormedSpace.exp rA - 1 - rA‖ ≤ r ^ 2 * ‖A‖ ^ 2 * Real.exp ‖A‖ := by
          have hexpA : Real.exp (r * ‖A‖) ≤ Real.exp ‖A‖ := by
            rw [← hnorm_r A]; exact Real.exp_le_exp.mpr (hr_le A)
          refine (norm_clm_exp_sub_one_sub_le rA).trans ?_
          rw [hnorm_r A, mul_pow]
          exact mul_le_mul_of_nonneg_left hexpA (by positivity)
        have hb : ‖NormedSpace.exp rB‖ ≤ Real.exp ‖B‖ :=
          (norm_clm_exp_le rB).trans (Real.exp_le_exp.mpr (hr_le B))
        calc ‖(NormedSpace.exp rA - 1 - rA) * NormedSpace.exp rB‖
            ≤ ‖NormedSpace.exp rA - 1 - rA‖ * ‖NormedSpace.exp rB‖ := norm_mul_le _ _
          _ ≤ (r ^ 2 * ‖A‖ ^ 2 * Real.exp ‖A‖) * Real.exp ‖B‖ :=
              mul_le_mul ha hb (norm_nonneg _) (by positivity)
          _ = r ^ 2 * ‖A‖ ^ 2 * Real.exp M := by
              rw [mul_assoc, ← Real.exp_add]
      have ht2 : ‖rA * (NormedSpace.exp rB - 1)‖ ≤ r ^ 2 * (‖A‖ * ‖B‖) * Real.exp M := by
        have hb : ‖NormedSpace.exp rB - 1‖ ≤ r * ‖B‖ * Real.exp ‖B‖ := by
          have hexpB : Real.exp (r * ‖B‖) ≤ Real.exp ‖B‖ := by
            rw [← hnorm_r B]; exact Real.exp_le_exp.mpr (hr_le B)
          refine (norm_clm_exp_sub_one_le rB).trans ?_
          rw [hnorm_r B]
          exact mul_le_mul_of_nonneg_left hexpB (by positivity)
        calc ‖rA * (NormedSpace.exp rB - 1)‖
            ≤ ‖rA‖ * ‖NormedSpace.exp rB - 1‖ := norm_mul_le _ _
          _ ≤ (r * ‖A‖) * (r * ‖B‖ * Real.exp ‖B‖) := by
              rw [hnorm_r A]; exact mul_le_mul_of_nonneg_left hb (by positivity)
          _ ≤ r ^ 2 * (‖A‖ * ‖B‖) * Real.exp M := by
              have hB_le : Real.exp ‖B‖ ≤ Real.exp M :=
                Real.exp_le_exp.mpr (le_add_of_nonneg_left (norm_nonneg A))
              calc (r * ‖A‖) * (r * ‖B‖ * Real.exp ‖B‖)
                  = r ^ 2 * (‖A‖ * ‖B‖) * Real.exp ‖B‖ := by ring
                _ ≤ r ^ 2 * (‖A‖ * ‖B‖) * Real.exp M :=
                    mul_le_mul_of_nonneg_left hB_le (by positivity)
      have ht3 : ‖NormedSpace.exp rB - 1 - rB‖ ≤ r ^ 2 * ‖B‖ ^ 2 * Real.exp M := by
        have hexpB : Real.exp (r * ‖B‖) ≤ Real.exp M := by
          rw [← hnorm_r B]
          exact Real.exp_le_exp.mpr ((hr_le B).trans (le_add_of_nonneg_left (norm_nonneg A)))
        refine (norm_clm_exp_sub_one_sub_le rB).trans ?_
        rw [hnorm_r B, mul_pow]
        exact mul_le_mul_of_nonneg_left hexpB (by positivity)
      have ht4 : ‖NormedSpace.exp ((r : ℂ) • (A + B)) - 1 - (r : ℂ) • (A + B)‖ ≤
          r ^ 2 * ‖A + B‖ ^ 2 * Real.exp M := by
        have hexpAB : Real.exp (r * ‖A + B‖) ≤ Real.exp M := by
          rw [← hnorm_r (A + B)]; exact Real.exp_le_exp.mpr hrAB_le
        refine (norm_clm_exp_sub_one_sub_le _).trans ?_
        rw [hnorm_r (A + B), mul_pow]
        exact mul_le_mul_of_nonneg_left hexpAB (by positivity)
      have htri : ‖(NormedSpace.exp rA - 1 - rA) * NormedSpace.exp rB +
            rA * (NormedSpace.exp rB - 1) + (NormedSpace.exp rB - 1 - rB)‖ ≤
          ‖(NormedSpace.exp rA - 1 - rA) * NormedSpace.exp rB‖ +
            ‖rA * (NormedSpace.exp rB - 1)‖ + ‖NormedSpace.exp rB - 1 - rB‖ :=
        (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
      rw [huv_eq]
      calc ‖(NormedSpace.exp rA - 1 - rA) * NormedSpace.exp rB +
            rA * (NormedSpace.exp rB - 1) + (NormedSpace.exp rB - 1 - rB) -
            (NormedSpace.exp ((r : ℂ) • (A + B)) - 1 - (r : ℂ) • (A + B))‖
          ≤ ‖(NormedSpace.exp rA - 1 - rA) * NormedSpace.exp rB +
              rA * (NormedSpace.exp rB - 1) + (NormedSpace.exp rB - 1 - rB)‖ +
            ‖NormedSpace.exp ((r : ℂ) • (A + B)) - 1 - (r : ℂ) • (A + B)‖ := norm_sub_le _ _
        _ ≤ (‖(NormedSpace.exp rA - 1 - rA) * NormedSpace.exp rB‖ +
              ‖rA * (NormedSpace.exp rB - 1)‖ + ‖NormedSpace.exp rB - 1 - rB‖) +
            ‖NormedSpace.exp ((r : ℂ) • (A + B)) - 1 - (r : ℂ) • (A + B)‖ :=
            add_le_add_left htri _
        _ ≤ r ^ 2 * ‖A‖ ^ 2 * Real.exp M + r ^ 2 * (‖A‖ * ‖B‖) * Real.exp M +
              r ^ 2 * ‖B‖ ^ 2 * Real.exp M + r ^ 2 * ‖A + B‖ ^ 2 * Real.exp M := by
            linarith [ht1, ht2, ht3, ht4]
        _ = r ^ 2 * C := by dsimp [C]; ring
    have hgoal : (NormedSpace.exp (((n : ℝ)⁻¹ : ℂ) • A) *
        NormedSpace.exp (((n : ℝ)⁻¹ : ℂ) • B)) ^ n - NormedSpace.exp (A + B) = u ^ n - v ^ n := by
      rw [hvn]; dsimp only [u, rA, rB, r]; simp
    rw [hgoal]
    calc ‖u ^ n - v ^ n‖ ≤ (n : ℝ) * K ^ n * ‖u - v‖ := hdiff_pow hK_ge1 u v hu_le hv_le n
      _ ≤ (n : ℝ) * Real.exp M * (r ^ 2 * C) := by
          rw [hKn]; exact mul_le_mul_of_nonneg_left huv_le (by positivity)
      _ = (Real.exp M * C) / (n : ℝ) := by
          dsimp [r]; field_simp [hn_pos.ne']
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((Real.exp M * C) / ε)
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
  have hnN : N ≤ n := le_trans (le_max_left N 1) hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hN_lt : (Real.exp M * C) / ε < n := hN.trans_le (by exact_mod_cast hnN)
  have hdiv : (Real.exp M * C) / (n : ℝ) < ε := (div_lt_iff₀ hn_pos).mpr <| by
    rw [← div_lt_iff₀' hε]; exact hN_lt
  rw [dist_eq_norm]
  exact (hbound n hn1).trans_lt hdiv

private lemma semigroupExp_one_eq_one_of_map_one_eq_zero
    {L : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (h1 : L 1 = 0) (t : ℝ) :
    semigroupExp L t 1 = 1 := by
  open scoped Matrix.Norms.L2Operator in
  let _ : NormedAlgebra ℚ (Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  let ev := (ContinuousLinearMap.apply ℂ (Matrix ι ι ℂ) (1 : Matrix ι ι ℂ)).restrictScalars ℝ
  have hsum : HasSum (fun k : ℕ ↦
        ev ((k.factorial : ℂ)⁻¹ • ((-t : ℂ) • L.toContinuousLinearMap) ^ k))
      (ev (NormedSpace.exp ((-t : ℂ) • L.toContinuousLinearMap))) := by
    simpa [Function.comp_def] using
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ)
        ((-t : ℂ) • L.toContinuousLinearMap)).map ev ev.continuous
  have hpow : ∀ k : ℕ, 1 ≤ k →
      (((-t : ℂ) • L.toContinuousLinearMap) ^ k) (1 : Matrix ι ι ℂ) = 0 := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
    rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      smul_apply, LinearMap.coe_toContinuousLinearMap', h1, smul_zero, map_zero]
  have hzero : HasSum (fun k : ℕ ↦ if k = 0 then (1 : Matrix ι ι ℂ) else 0) 1 :=
    hasSum_ite_eq 0 (1 : Matrix ι ι ℂ)
  have hfun : (fun k : ℕ ↦ ev ((k.factorial : ℂ)⁻¹ • ((-t : ℂ) • L.toContinuousLinearMap) ^ k)) =
      fun k : ℕ ↦ if k = 0 then (1 : Matrix ι ι ℂ) else 0 := funext fun k ↦ by
    rcases k with _ | k
    · simp [ev]
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      change ((k + 1).factorial : ℂ)⁻¹ •
          (((-t : ℂ) • L.toContinuousLinearMap) ^ (k + 1)) (1 : Matrix ι ι ℂ) = 0
      rw [hpow (k + 1) (Nat.succ_pos k), smul_zero]
  rw [hfun] at hsum
  exact hsum.unique hzero

end LieTrotterAndQMS

lemma alickiGenerator_isQMSGenerator [Nonempty ι]
    {d : ℕ} (v : Fin d → Matrix ι ι ℂ) (ω : Fin d → ℝ) (inv : Equiv.Perm (Fin d))
    (hv_star : ∀ j, v (inv j) = (v j)ᴴ)
    (hω_neg : ∀ j, ω (inv j) = -ω j) :
    IsQMSGenerator (alickiGenerator v ω) := by
  have hinvj : ∀ j : Fin d, (v (inv j))ᴴ = v j := fun j ↦ by
    rw [hv_star j, Matrix.conjTranspose_conjTranspose]
  let K : Matrix ι ι ℂ := ∑ j : Fin d, ((Real.exp (-ω j / 2) : ℝ) : ℂ) • ((v j)ᴴ * v j)
  let Ψ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
    { toFun := fun A ↦ ∑ j : Fin d, ((Real.exp (-ω j / 2) : ℝ) : ℂ) • ((v j)ᴴ * A * v j)
      map_add' := fun A B ↦ by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        ext i k; simp [mul_add, add_mul]
      map_smul' := fun c A ↦ by
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        ext i k; simp; ring }
  have hK_herm : Kᴴ = K := by
    simp only [K, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hΨ_cp : IsCompletelyPositive Ψ := by
    have hsum : Ψ = ∑ j : Fin d, (Real.exp (-ω j / 2) : ℝ) •
        (sandwichLinearMap (v j) : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) := by
      ext A i k; simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply,
        LinearMap.smul_apply, sandwichLinearMap_apply, Matrix.sum_apply, Matrix.smul_apply]
      rfl
    rw [hsum]
    have hcp_finset : ∀ s : Finset (Fin d),
        IsCompletelyPositive (∑ j ∈ s, (Real.exp (-ω j / 2) : ℝ) •
          (sandwichLinearMap (v j) : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)) := by
      intro s; induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty]
        exact fun m A B ↦ by simp [Matrix.PosSemidef.zero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact ((isCompletelyPositive_sandwich (v a)).smul (Real.exp_pos _).le).add ih
    exact hcp_finset Finset.univ
  have hL_eq : alickiGenerator v ω =
      (LinearMap.mulLeft ℂ K + LinearMap.mulRight ℂ K) - (2 : ℂ) • Ψ := by
    refine LinearMap.ext fun B ↦ ?_
    change alickiGenerator v ω B = K * B + B * K - (2 : ℂ) • Ψ B
    rw [alickiGenerator_apply]
    have hsum1 : ∑ j : Fin d, ((Real.exp (-ω j / 2) : ℝ) : ℂ) • (v j)ᴴ * (v j * B - B * v j) =
        K * B - Ψ B := by
      simp only [mul_sub, Matrix.smul_mul, Finset.sum_sub_distrib, K, Ψ, Finset.sum_mul,
        Matrix.mul_assoc]
      rfl
    have hsum2 : ∑ j : Fin d, ((Real.exp (ω j / 2) : ℝ) : ℂ) • (v j * B - B * v j) * (v j)ᴴ =
        Ψ B - B * K := by
      rw [← Equiv.sum_comp inv (fun j ↦ ((Real.exp (ω j / 2) : ℝ) : ℂ) •
        (v j * B - B * v j) * (v j)ᴴ)]
      simp only [hω_neg, neg_div, hv_star, Matrix.conjTranspose_conjTranspose, sub_mul,
        Matrix.smul_mul, smul_sub, Finset.sum_sub_distrib, Ψ, K, Matrix.mul_sum, Matrix.mul_smul,
        Matrix.mul_assoc]
      rfl
    rw [Finset.sum_sub_distrib, hsum1, hsum2, two_smul]
    abel
  have hL_one : alickiGenerator v ω 1 = 0 := by
    rw [alickiGenerator_apply]
    simp only [mul_one, one_mul, sub_self, Matrix.mul_zero, Matrix.zero_mul, smul_zero,
      Finset.sum_const_zero]
  intro t ht
  refine ⟨semigroupExp_one_eq_one_of_map_one_eq_zero hL_one t, ?_⟩
  open scoped Matrix.Norms.L2Operator in
  let _ : NormedAlgebra ℚ (Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  let L0 : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ :=
    -(LinearMap.mulLeft ℂ K + LinearMap.mulRight ℂ K).toContinuousLinearMap
  let P2 : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ := ((2 : ℂ) • Ψ).toContinuousLinearMap
  have hnegL : (-t : ℂ) • (alickiGenerator v ω).toContinuousLinearMap =
      (t : ℂ) • L0 + (t : ℂ) • P2 := by
    apply ContinuousLinearMap.ext; intro X
    change (-t : ℂ) • alickiGenerator v ω X =
      (t : ℂ) • (-(K * X + X * K)) + (t : ℂ) • ((2 : ℂ) • Ψ X)
    rw [hL_eq]; simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, LinearMap.smul_apply]
    simp only [neg_smul, smul_sub, smul_neg]; abel
  have hexp_L0_cp : ∀ s : ℝ, IsCompletelyPositive (NormedSpace.exp ((s : ℂ) • L0)).toLinearMap := by
    intro s
    let _ : NormedAlgebra ℚ (Matrix ι ι ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
    let lK : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ :=
      (LinearMap.mulLeft ℂ (-(s : ℂ) • K)).toContinuousLinearMap
    let rK : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ :=
      (LinearMap.mulRight ℂ (-(s : ℂ) • K)).toContinuousLinearMap
    have hsL0 : (s : ℂ) • L0 = lK + rK := by
      apply ContinuousLinearMap.ext; intro X
      ext i k
      change ((s : ℂ) • (-(K * X + X * K))) i k =
        ((-(s : ℂ) • K) * X + X * (-(s : ℂ) • K)) i k
      simp; ring
    have hcomm : Commute lK rK := ContinuousLinearMap.ext fun X ↦ by
      change (-(s : ℂ) • K) * (X * (-(s : ℂ) • K)) = ((-(s : ℂ) • K) * X) * (-(s : ℂ) • K)
      rw [Matrix.mul_assoc]
    have hlK_exp : ∀ X : Matrix ι ι ℂ,
        NormedSpace.exp lK X = NormedSpace.exp (-(s : ℂ) • K) * X := fun X ↦ by
      let ev := (ContinuousLinearMap.apply ℂ (Matrix ι ι ℂ) X).restrictScalars ℝ
      let lm := (ContinuousLinearMap.mul ℂ (Matrix ι ι ℂ)).flip X |>.restrictScalars ℝ
      have h1 : HasSum (fun k : ℕ ↦ ev ((k.factorial : ℂ)⁻¹ • lK ^ k))
          (ev (NormedSpace.exp lK)) := by
        simpa [Function.comp_def] using
          (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) lK).map ev ev.continuous
      have h2 : HasSum (fun k : ℕ ↦ lm ((k.factorial : ℂ)⁻¹ • (-(s : ℂ) • K) ^ k))
          (lm (NormedSpace.exp (-(s : ℂ) • K))) := by
        simpa [Function.comp_def] using
          (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (-(s : ℂ) • K)).map lm lm.continuous
      have hpow : ∀ k : ℕ, (lK ^ k) X = ((-(s : ℂ) • K) ^ k) * X := by
        intro k; induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih]
          change (-(s : ℂ) • K) * (((-(s : ℂ) • K) ^ k) * X) =
            (((-(s : ℂ) • K) ^ (k + 1)) * X)
          rw [← Matrix.mul_assoc, ← pow_succ']
      have hfun : (fun k : ℕ ↦ ev ((k.factorial : ℂ)⁻¹ • lK ^ k)) =
          fun k : ℕ ↦ lm ((k.factorial : ℂ)⁻¹ • (-(s : ℂ) • K) ^ k) := funext fun k ↦ by
        change (k.factorial : ℂ)⁻¹ • (lK ^ k) X = ((k.factorial : ℂ)⁻¹ • (-(s : ℂ) • K) ^ k) * X
        rw [hpow k, Matrix.smul_mul]
      rw [hfun] at h1; exact h1.unique h2
    have hrK_exp : ∀ X : Matrix ι ι ℂ,
        NormedSpace.exp rK X = X * NormedSpace.exp (-(s : ℂ) • K) := fun X ↦ by
      let ev := (ContinuousLinearMap.apply ℂ (Matrix ι ι ℂ) X).restrictScalars ℝ
      let rm := (ContinuousLinearMap.mul ℂ (Matrix ι ι ℂ) X).restrictScalars ℝ
      have h1 : HasSum (fun k : ℕ ↦ ev ((k.factorial : ℂ)⁻¹ • rK ^ k))
          (ev (NormedSpace.exp rK)) := by
        simpa [Function.comp_def] using
          (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) rK).map ev ev.continuous
      have h2 : HasSum (fun k : ℕ ↦ rm ((k.factorial : ℂ)⁻¹ • (-(s : ℂ) • K) ^ k))
          (rm (NormedSpace.exp (-(s : ℂ) • K))) := by
        simpa [Function.comp_def] using
          (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (-(s : ℂ) • K)).map rm rm.continuous
      have hpow : ∀ k : ℕ, (rK ^ k) X = X * ((-(s : ℂ) • K) ^ k) := by
        intro k; induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih]
          change (X * ((-(s : ℂ) • K) ^ k)) * (-(s : ℂ) • K) =
            X * ((-(s : ℂ) • K) ^ (k + 1))
          rw [Matrix.mul_assoc, ← pow_succ]
      have hfun : (fun k : ℕ ↦ ev ((k.factorial : ℂ)⁻¹ • rK ^ k)) =
          fun k : ℕ ↦ rm ((k.factorial : ℂ)⁻¹ • (-(s : ℂ) • K) ^ k) := funext fun k ↦ by
        change (k.factorial : ℂ)⁻¹ • (rK ^ k) X = X * ((k.factorial : ℂ)⁻¹ • (-(s : ℂ) • K) ^ k)
        rw [hpow k, Matrix.mul_smul]
      rw [hfun] at h1; exact h1.unique h2
    let U := NormedSpace.exp (-(s : ℂ) • K)
    have hU_herm : Uᴴ = U := by
      have hM : (-(s : ℂ) • K)ᴴ = -(s : ℂ) • K := by
        rw [Matrix.conjTranspose_smul, hK_herm, Complex.star_def, map_neg, Complex.conj_ofReal]
      let ct : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ :=
        { toFun := Matrix.conjTranspose
          map_add' := Matrix.conjTranspose_add
          map_smul' := fun r M ↦ by
            simp only [Matrix.conjTranspose_smul, star_trivial, RingHom.id_apply]
          cont := continuous_pi fun i ↦ continuous_pi fun j ↦
            Complex.continuous_conj.comp ((continuous_apply i).comp (continuous_apply j)) }
      have h1 : HasSum (fun k : ℕ ↦ ct ((k.factorial : ℂ)⁻¹ • (-(s : ℂ) • K) ^ k))
          (ct (NormedSpace.exp (-(s : ℂ) • K))) := by
        simpa [Function.comp_def] using
          (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (-(s : ℂ) • K)).map ct ct.continuous
      have h2 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (-(s : ℂ) • K)
      have hfun : (fun k : ℕ ↦ ct ((k.factorial : ℂ)⁻¹ • (-(s : ℂ) • K) ^ k)) =
          fun k : ℕ ↦ (k.factorial : ℂ)⁻¹ • (-(s : ℂ) • K) ^ k := funext fun k ↦ by
        change ((k.factorial : ℂ)⁻¹ • (-(s : ℂ) • K) ^ k)ᴴ =
          (k.factorial : ℂ)⁻¹ • (-(s : ℂ) • K) ^ k
        rw [Matrix.conjTranspose_smul, Complex.star_def, map_inv₀, Complex.conj_natCast,
          Matrix.conjTranspose_pow, hM]
      rw [hfun] at h1; exact h1.unique h2
    have hsand : (NormedSpace.exp ((s : ℂ) • L0)).toLinearMap = sandwichLinearMap U := by
      refine LinearMap.ext fun X ↦ ?_
      change (NormedSpace.exp ((s : ℂ) • L0)) X = Uᴴ * X * U
      rw [hsL0, NormedSpace.exp_add_of_commute hcomm, mul_apply_eq_comp,
        hrK_exp X, hlK_exp, hU_herm, Matrix.mul_assoc]
    rw [hsand]; exact isCompletelyPositive_sandwich U
  have hexp_P2_cp : ∀ s : ℝ, 0 ≤ s →
      IsCompletelyPositive (NormedSpace.exp ((s : ℂ) • P2)).toLinearMap := by
    intro s hs
    have hP_cp : IsCompletelyPositive ((s : ℂ) • P2).toLinearMap := by
      change IsCompletelyPositive ((s : ℂ) • ((2 : ℂ) • Ψ))
      rw [smul_smul, show (s : ℂ) * (2 : ℂ) = ((2 * s : ℝ) : ℂ) by push_cast; ring]
      exact hΨ_cp.smul (by positivity)
    have hpow_cp : ∀ k : ℕ, IsCompletelyPositive (((s : ℂ) • P2) ^ k).toLinearMap := by
      intro k; induction k with
      | zero => exact isCompletelyPositive_id
      | succ k ih =>
        rw [pow_succ', ContinuousLinearMap.mul_def]
        exact hP_cp.comp ih
    have hpart_cp : ∀ N : ℕ,
        IsCompletelyPositive
          (∑ k ∈ Finset.range N, (k.factorial : ℂ)⁻¹ • ((s : ℂ) • P2) ^ k).toLinearMap := by
      intro N; induction N with
      | zero => exact fun m A B ↦ by simp [Matrix.PosSemidef.zero]
      | succ N ih =>
        rw [Finset.sum_range_succ, ContinuousLinearMap.toLinearMap_add]
        refine ih.add ?_
        have hfac : (N.factorial : ℂ)⁻¹ = (((N.factorial : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
        change IsCompletelyPositive ((N.factorial : ℂ)⁻¹ • (((s : ℂ) • P2) ^ N).toLinearMap)
        rw [hfac]
        exact (hpow_cp N).smul (by positivity)
    have htend := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((s : ℂ) • P2)).tendsto_sum_nat
    exact isCompletelyPositive_of_tendsto (fun X ↦
      ((ContinuousLinearMap.apply ℂ (Matrix ι ι ℂ) X).continuous.tendsto _).comp htend)
      (Filter.Eventually.of_forall hpart_cp)
  have htrot := tendsto_clm_lieTrotter ((t : ℂ) • L0) ((t : ℂ) • P2)
  rw [← hnegL] at htrot
  have hcp_seq : ∀ n : ℕ, 1 ≤ n → IsCompletelyPositive
      ((NormedSpace.exp (((n : ℝ)⁻¹ : ℂ) • ((t : ℂ) • L0)) *
        NormedSpace.exp (((n : ℝ)⁻¹ : ℂ) • ((t : ℂ) • P2))) ^ n).toLinearMap := by
    intro n hn
    have hn_pos : (0 : ℝ) ≤ (n : ℝ)⁻¹ * t := mul_nonneg (by positivity) ht
    have hstep : IsCompletelyPositive
        (NormedSpace.exp (((n : ℝ)⁻¹ : ℂ) • ((t : ℂ) • L0)) *
          NormedSpace.exp (((n : ℝ)⁻¹ : ℂ) • ((t : ℂ) • P2))).toLinearMap := by
      have ha : (((n : ℝ)⁻¹ : ℂ) • ((t : ℂ) • L0)) = (((n : ℝ)⁻¹ * t : ℝ) : ℂ) • L0 := by
        rw [smul_smul]; push_cast; rfl
      have hb : (((n : ℝ)⁻¹ : ℂ) • ((t : ℂ) • P2)) = (((n : ℝ)⁻¹ * t : ℝ) : ℂ) • P2 := by
        rw [smul_smul]; push_cast; rfl
      rw [ha, hb]
      exact (hexp_L0_cp ((n : ℝ)⁻¹ * t)).comp (hexp_P2_cp ((n : ℝ)⁻¹ * t) hn_pos)
    have hpow : ∀ k : ℕ, IsCompletelyPositive
        ((NormedSpace.exp (((n : ℝ)⁻¹ : ℂ) • ((t : ℂ) • L0)) *
          NormedSpace.exp (((n : ℝ)⁻¹ : ℂ) • ((t : ℂ) • P2))) ^ k).toLinearMap := by
      intro k; induction k with
      | zero => exact isCompletelyPositive_id
      | succ k ih => rw [pow_succ', ContinuousLinearMap.mul_def]; exact hstep.comp ih
    exact hpow n
  refine isCompletelyPositive_of_tendsto (fun X ↦ ?_)
    (Filter.eventually_atTop.mpr ⟨1, hcp_seq⟩)
  exact ((ContinuousLinearMap.apply ℂ (Matrix ι ι ℂ) X).continuous.tendsto _).comp htrot

end AlickiSetup

end QuantumMarkovSemigroup

end Papers.arxiv_2401_05179
