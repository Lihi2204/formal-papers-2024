module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhong-Xia Shang, "Pauli quantum computing:
   $I$ as $|0\rangle$ and $X$ as $|1\rangle$", arXiv:2412.03109,
   https://arxiv.org/abs/2412.03109. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.Fourier
public import Papers.arxiv_2412_03109.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Brassard–Høyer–Mosca–Tapp Quantum Amplitude Estimation (Section 3.2 Prerequisite)

This module provides a self-contained formalization of Brassard–Høyer–Mosca–Tapp (BHMT) quantum
amplitude estimation using `Cslib.Quantum.qft`, supporting Section 3.2 (`main.tex:210-238`) of
Zhong-Xia Shang, *"Pauli quantum computing: $I$ as $|0\rangle$ and $X$ as $|1\rangle$"*
(`arXiv:2412.03109`).

## Main definitions

* `projReflection`, `stateReflection`, `groverIterate`: the reflection operators
  $S_\Pi = I - 2\Pi$, $S_\psi = 2|\psi\rangle\langle\psi| - I$, and Grover iterate
  $Q = S_\psi S_\Pi$.
* `ctrlQ`, `qaeState`, `qaeProb`, `qaeEstimate`: controlled powers of $Q$, the QAE circuit
  output state on `ZMod M × ι` built from `Cslib.Quantum.qft`, the measurement probability
  distribution on `ZMod M`, and the sine-squared estimate $\tilde{a}(y) = \sin^2(\pi y / M)$.

## Main results

* `groverIterate_mem_unitaryGroup`, `ctrlQ_mem_unitaryGroup`: unitarity of $Q$ and
  $\mathrm{c}\text{-}Q$.
* `qaeProb_eq_dirichlet`: exact Dirichlet-kernel formula for `qaeProb`.
* `bhmt_amplitude_estimation`: with $M - 1$ controlled calls to $Q$ ($M \ge 1$), the estimate
  $\tilde{a}(y) = \sin^2(\pi y / M)$ satisfies $|\tilde{a}(y) - \langle\psi|\Pi|\psi\rangle| \le
  \pi / M$ with probability at least $8 / \pi^2 > 4 / 5$.
-/

public section

namespace Papers.arxiv_2412_03109

open Matrix Finset Cslib.Quantum
open scoped Kronecker ComplexOrder

/-! ### Reflections and Grover iterate -/

/-- Reflection $S_\Pi = I - 2\Pi$ about an orthogonal projector $\Pi$. -/
noncomputable def projReflection {ι : Type*} [DecidableEq ι] (P : Matrix ι ι ℂ) :
    Matrix ι ι ℂ :=
  1 - (2 : ℂ) • P

/-- Reflection $S_\psi = 2|\psi\rangle\langle\psi| - I$ about a unit state $|\psi\rangle$. -/
noncomputable def stateReflection {ι : Type*} [DecidableEq ι] (ψ : EuclideanSpace ℂ ι) :
    Matrix ι ι ℂ :=
  (2 : ℂ) • pureState ψ - 1

/-- Grover iterate $Q = S_\psi S_\Pi = (2|\psi\rangle\langle\psi| - I)(I - 2\Pi)$. -/
noncomputable def groverIterate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : EuclideanSpace ℂ ι) (P : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  stateReflection ψ * projReflection P

theorem projReflection_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hHerm : P.IsHermitian) (hIdem : P * P = P) :
    projReflection P ∈ unitaryGroup ι ℂ := by
  have hstar : star (projReflection P) = projReflection P := by
    rw [Matrix.star_eq_conjTranspose, projReflection, conjTranspose_sub, conjTranspose_one,
      conjTranspose_smul, hHerm.eq]
    have h2 : star (2 : ℂ) = 2 := by norm_num
    rw [h2]
  have hmul : projReflection P * projReflection P = 1 := by
    simp only [projReflection, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, hIdem]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [Matrix.mem_unitaryGroup_iff']
  rw [hstar, hmul]

private theorem pureState_mul_self {ι : Type*} [Fintype ι]
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    pureState ψ * pureState ψ = pureState ψ := by
  have hdot : star ψ.ofLp ⬝ᵥ ψ.ofLp = 1 := by
    have hsq : ∑ x : ι, ‖ψ.ofLp x‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, hψ, one_pow]
    rw [dotProduct]
    have hterm : ∑ x : ι, star (ψ.ofLp x) * ψ.ofLp x =
        ((∑ x : ι, ‖ψ.ofLp x‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Complex.star_def, Complex.conj_mul']
    simp only [Pi.star_apply]
    rw [hterm, hsq, Complex.ofReal_one]
  ext y x
  rw [Matrix.mul_apply]
  simp only [pureState_apply]
  calc
    ∑ k : ι, (ψ.ofLp y * star (ψ.ofLp k)) * (ψ.ofLp k * star (ψ.ofLp x))
      = ψ.ofLp y * (∑ k : ι, star (ψ.ofLp k) * ψ.ofLp k) * star (ψ.ofLp x) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
    _ = ψ.ofLp y * star (ψ.ofLp x) := by
        change ψ.ofLp y * (star ψ.ofLp ⬝ᵥ ψ.ofLp) * star (ψ.ofLp x) = _
        rw [hdot, mul_one]

theorem stateReflection_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    stateReflection ψ ∈ unitaryGroup ι ℂ := by
  have hHerm : (pureState ψ).IsHermitian := (isDensityMatrix_pureState hψ).posSemidef.isHermitian
  have hstar : star (stateReflection ψ) = stateReflection ψ := by
    rw [Matrix.star_eq_conjTranspose, stateReflection, conjTranspose_sub, conjTranspose_one,
      conjTranspose_smul, hHerm.eq]
    have h2 : star (2 : ℂ) = 2 := by norm_num
    rw [h2]
  have hmul : stateReflection ψ * stateReflection ψ = 1 := by
    simp only [stateReflection, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, pureState_mul_self hψ]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [Matrix.mem_unitaryGroup_iff']
  rw [hstar, hmul]

theorem groverIterate_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1)
    {P : Matrix ι ι ℂ} (hHerm : P.IsHermitian) (hIdem : P * P = P) :
    groverIterate ψ P ∈ unitaryGroup ι ℂ :=
  Submonoid.mul_mem _ (stateReflection_mem_unitaryGroup hψ)
    (projReflection_mem_unitaryGroup hHerm hIdem)

/-! ### Controlled-$Q$ and the QAE circuit state -/

/-- Controlled powers of $Q$: $|j\rangle|x\rangle \mapsto |j\rangle Q^j |x\rangle$ for
$j \in \mathrm{ZMod}\,M$. -/
noncomputable def ctrlQ (M : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℂ) : Matrix (ZMod M × ι) (ZMod M × ι) ℂ :=
  fun p q => if p.1 = q.1 then (Q ^ p.1.val) p.2 q.2 else 0

theorem ctrlQ_mem_unitaryGroup (M : ℕ) [NeZero M] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℂ} (hQ : Q ∈ unitaryGroup ι ℂ) :
    ctrlQ M Q ∈ unitaryGroup (ZMod M × ι) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext ⟨j₁, x₁⟩ ⟨j₂, x₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.one_apply, Prod.mk.injEq, Matrix.star_eq_conjTranspose, conjTranspose_apply,
    ctrlQ]
  rw [Finset.sum_eq_single j₁ (fun k _ hk => by
    rw [Finset.sum_eq_zero fun y _ => by simp [hk]]) (by simp)]
  simp only [↓reduceIte]
  by_cases hj : j₁ = j₂
  · subst hj
    simp only [↓reduceIte, true_and]
    have hpow : Q ^ j₁.val ∈ unitaryGroup ι ℂ := Submonoid.pow_mem _ hQ _
    have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hpow) x₁) x₂
    rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply] at h
    simpa only [conjTranspose_apply] using h
  · simp [hj]

/-- Quantum amplitude estimation output state on `ZMod M × ι` before measuring the phase register:
$(\mathrm{QFT}_M^\dagger \otimes I)\,\mathrm{c}\text{-}Q\,(\mathrm{QFT}_M |0\rangle \otimes
|\psi\rangle)$. -/
noncomputable def qaeState (M : ℕ) [NeZero M] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : EuclideanSpace ℂ ι) (P : Matrix ι ι ℂ) : EuclideanSpace ℂ (ZMod M × ι) :=
  WithLp.toLp 2
    ((((qft M : Matrix (ZMod M) (ZMod M) ℂ)ᴴ ⊗ₖ (1 : Matrix ι ι ℂ)) *
      ctrlQ M (groverIterate ψ P)) *ᵥ
      fun p : ZMod M × ι => (((Real.sqrt M)⁻¹ : ℝ) : ℂ) * ψ.ofLp p.2)

theorem qaeState_apply (M : ℕ) [NeZero M] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : EuclideanSpace ℂ ι) (P : Matrix ι ι ℂ) (y : ZMod M) (x : ι) :
    (qaeState M ψ P).ofLp (y, x) =
      ((M : ℂ)⁻¹) * ∑ j : ZMod M,
        Complex.exp (-2 * Real.pi * Complex.I * (y.val : ℂ) * (j.val : ℂ) / M) *
          ((groverIterate ψ P ^ j.val) *ᵥ ψ.ofLp) x := by
  have hsqrt : (((Real.sqrt M)⁻¹ : ℝ) : ℂ) * (((Real.sqrt M)⁻¹ : ℝ) : ℂ) = (M : ℂ)⁻¹ :=
    sqrt_inv_mul_sqrt_inv M
  change ((((qft M : Matrix (ZMod M) (ZMod M) ℂ)ᴴ ⊗ₖ (1 : Matrix ι ι ℂ)) *
      ctrlQ M (groverIterate ψ P)) *ᵥ
      fun p : ZMod M × ι => (((Real.sqrt M)⁻¹ : ℝ) : ℂ) * ψ.ofLp p.2) (y, x) = _
  rw [← mulVec_mulVec, mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [kroneckerMap_apply, Matrix.one_apply, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hinner (j : ZMod M) :
      (ctrlQ M (groverIterate ψ P) *ᵥ
          fun p : ZMod M × ι => (((Real.sqrt M)⁻¹ : ℝ) : ℂ) * ψ.ofLp p.2) (j, x) =
        (((Real.sqrt M)⁻¹ : ℝ) : ℂ) * ((groverIterate ψ P ^ j.val) *ᵥ ψ.ofLp) x := by
    rw [mulVec, dotProduct, Fintype.sum_prod_type]
    simp only [ctrlQ]
    rw [Finset.sum_eq_single j (fun k _ hk => by
      rw [Finset.sum_eq_zero fun z _ => by simp [Ne.symm hk]]) (by simp)]
    simp only [↓reduceIte, mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => by ring
  simp_rw [hinner]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [conjTranspose_apply, qft_apply_eq_exp, Complex.star_def, map_div₀, ← Complex.exp_conj]
  simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast, map_ofNat]
  rw [div_eq_mul_inv]
  have hexp :
      (2 * (Real.pi : ℂ) * -Complex.I * (j.val : ℂ) * (y.val : ℂ) / (M : ℂ)) =
        (-2 * (Real.pi : ℂ) * Complex.I * (y.val : ℂ) * (j.val : ℂ) / (M : ℂ)) := by ring
  rw [hexp]
  have hinv : (((Real.sqrt M : ℝ) : ℂ))⁻¹ = (((Real.sqrt M)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_inv]
  rw [hinv]
  calc
    Complex.exp (-2 * Real.pi * Complex.I * (y.val : ℂ) * (j.val : ℂ) / M) *
        (((Real.sqrt M)⁻¹ : ℝ) : ℂ) *
        ((((Real.sqrt M)⁻¹ : ℝ) : ℂ) * ((groverIterate ψ P ^ j.val) *ᵥ ψ.ofLp) x)
      = ((((Real.sqrt M)⁻¹ : ℝ) : ℂ) * (((Real.sqrt M)⁻¹ : ℝ) : ℂ)) *
          (Complex.exp (-2 * Real.pi * Complex.I * (y.val : ℂ) * (j.val : ℂ) / M) *
            ((groverIterate ψ P ^ j.val) *ᵥ ψ.ofLp) x) := by ring
    _ = (M : ℂ)⁻¹ *
          (Complex.exp (-2 * Real.pi * Complex.I * (y.val : ℂ) * (j.val : ℂ) / M) *
            ((groverIterate ψ P ^ j.val) *ᵥ ψ.ofLp) x) := by rw [hsqrt]

/-- Measurement probability of obtaining phase outcome `y : ZMod M` in QAE. -/
noncomputable def qaeProb (M : ℕ) [NeZero M] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : EuclideanSpace ℂ ι) (P : Matrix ι ι ℂ) (y : ZMod M) : ℝ :=
  ∑ x : ι, ‖(qaeState M ψ P).ofLp (y, x)‖ ^ 2

theorem qaeProb_nonneg (M : ℕ) [NeZero M] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : EuclideanSpace ℂ ι) (P : Matrix ι ι ℂ) (y : ZMod M) :
    0 ≤ qaeProb M ψ P y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- BHMT amplitude estimate $\tilde{a}(y) = \sin^2(\pi y / M)$ associated with outcome
`y : ZMod M`. -/
noncomputable def qaeEstimate (M : ℕ) (y : ZMod M) : ℝ :=
  Real.sin (Real.pi * (y.val : ℝ) / (M : ℝ)) ^ 2

theorem qaeEstimate_neg (M : ℕ) [NeZero M] (y : ZMod M) :
    qaeEstimate M (-y) = qaeEstimate M y := by
  unfold qaeEstimate
  by_cases hy : y = 0
  · subst hy; simp
  · have hpos : 0 < y.val := Nat.pos_of_ne_zero fun h0 => hy (by
      rw [← ZMod.natCast_zmod_val y, h0, Nat.cast_zero])
    have hlt : y.val < M := y.val_lt
    have hneg_val : (-y).val = M - y.val := by
      have h1 : (-y).val = (M - y.val) % M := by
        have hM : 0 < M := NeZero.pos M
        have hcast : ((-y : ZMod M) : ZMod M) = ((M - y.val : ℕ) : ZMod M) := by
          rw [Nat.cast_sub (le_of_lt hlt), ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
        rw [hcast, ZMod.val_natCast]
      rw [h1, Nat.mod_eq_of_lt (by omega)]
    rw [hneg_val, Nat.cast_sub (le_of_lt hlt)]
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
    have harg : Real.pi * ((M : ℝ) - (y.val : ℝ)) / (M : ℝ) =
        Real.pi - Real.pi * (y.val : ℝ) / (M : ℝ) := by
      field_simp [hM0]
    rw [harg, Real.sin_pi_sub]

theorem sum_qaeProb_eq_one (M : ℕ) [NeZero M] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1)
    {P : Matrix ι ι ℂ} (hHerm : P.IsHermitian) (hIdem : P * P = P) :
    ∑ y : ZMod M, qaeProb M ψ P y = 1 := by
  have hQ : groverIterate ψ P ∈ unitaryGroup ι ℂ :=
    groverIterate_mem_unitaryGroup hψ hHerm hIdem
  have hU1 : ((qft M : Matrix (ZMod M) (ZMod M) ℂ)ᴴ ⊗ₖ (1 : Matrix ι ι ℂ)) ∈
      unitaryGroup (ZMod M × ι) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    rw [Matrix.star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_conjTranspose,
      conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one]
    have hqft : (qft M : Matrix (ZMod M) (ZMod M) ℂ) * (qft M : Matrix (ZMod M) (ZMod M) ℂ)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp (qft M).2
    rw [hqft, one_kronecker_one]
  have hU : (((qft M : Matrix (ZMod M) (ZMod M) ℂ)ᴴ ⊗ₖ (1 : Matrix ι ι ℂ)) *
      ctrlQ M (groverIterate ψ P)) ∈ unitaryGroup (ZMod M × ι) ℂ :=
    Submonoid.mul_mem _ hU1 (ctrlQ_mem_unitaryGroup M hQ)
  let init : EuclideanSpace ℂ (ZMod M × ι) :=
    WithLp.toLp 2 fun p : ZMod M × ι => (((Real.sqrt M)⁻¹ : ℝ) : ℂ) * ψ.ofLp p.2
  have hinit_norm : ‖init‖ = 1 := by
    have hsq : ‖init‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      simp only [init, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        inv_pow, Real.sq_sqrt (Nat.cast_nonneg M), ← Finset.mul_sum,
        ← EuclideanSpace.norm_sq_eq, hψ, one_pow, mul_one, Finset.sum_const, Finset.card_univ,
        ZMod.card, nsmul_eq_mul]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne M))
    nlinarith [norm_nonneg init]
  have hstate : qaeState M ψ P = unitaryEquiv ⟨_, hU⟩ init := by
    ext p; exact (congrFun (unitaryEquiv_apply ⟨_, hU⟩ init) p).symm
  have hnorm : ‖qaeState M ψ P‖ = 1 := by
    rw [hstate, LinearIsometryEquiv.norm_map, hinit_norm]
  rw [show ∑ y : ZMod M, qaeProb M ψ P y = ‖qaeState M ψ P‖ ^ 2 by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]; rfl, hnorm, one_pow]

/-! ### Exact Dirichlet-kernel distribution -/

/-- Squared Dirichlet kernel $D_M(\delta) = \left|\frac{1}{M} \sum_{j=0}^{M-1}
e^{2\pi i j \delta}\right|^2$. -/
noncomputable def dirichletProb (M : ℕ) (δ : ℝ) : ℝ :=
  ‖((M : ℂ)⁻¹) * ∑ j ∈ Finset.range M,
      Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (δ : ℂ))‖ ^ 2

theorem dirichletProb_nonneg (M : ℕ) (δ : ℝ) : 0 ≤ dirichletProb M δ :=
  sq_nonneg _

theorem dirichletProb_neg (M : ℕ) (δ : ℝ) : dirichletProb M (-δ) = dirichletProb M δ := by
  unfold dirichletProb
  rw [← Complex.norm_conj, map_mul, map_inv₀, map_natCast, map_sum]
  have hsum :
      ∑ x ∈ Finset.range M,
          (starRingEnd ℂ) (Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * ((-δ : ℝ) : ℂ))) =
        ∑ x ∈ Finset.range M, Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (δ : ℂ)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, map_natCast, map_ofNat,
      Complex.ofReal_neg]
    ring
  rw [hsum]

theorem dirichletProb_add_int (M : ℕ) (δ : ℝ) (k : ℤ) :
    dirichletProb M (δ + k) = dirichletProb M δ := by
  unfold dirichletProb
  have hsum :
      ∑ x ∈ Finset.range M,
          Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * ((δ + k : ℝ) : ℂ)) =
        ∑ x ∈ Finset.range M, Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (δ : ℂ)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.ofReal_add, Complex.ofReal_intCast, mul_add, Complex.exp_add]
    have h1 : Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ)) = 1 := by
      have heq : 2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (k : ℂ) =
          ((j * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [heq, Complex.exp_int_mul_two_pi_mul_I]
    rw [h1, mul_one]
  rw [hsum]

theorem dirichletProb_int (M : ℕ) [NeZero M] (k : ℤ) : dirichletProb M (k : ℝ) = 1 := by
  have h0 : dirichletProb M 0 = 1 := by
    unfold dirichletProb
    have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hM0, norm_one, one_pow]
  simpa using (dirichletProb_add_int M 0 k).trans h0

private theorem norm_exp_two_pi_I_sub_one (x : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) - 1‖ = 2 * |Real.sin (Real.pi * x)| := by
  have hfac : Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) - 1 =
      Complex.exp (Real.pi * Complex.I * (x : ℂ)) *
        (Complex.exp (Real.pi * Complex.I * (x : ℂ)) -
          Complex.exp (-(Real.pi * Complex.I * (x : ℂ)))) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    congr 2; ring
  have hsin : Complex.exp (Real.pi * Complex.I * (x : ℂ)) -
      Complex.exp (-(Real.pi * Complex.I * (x : ℂ))) =
      2 * Complex.I * (Real.sin (Real.pi * x) : ℂ) := by
    rw [show (Real.sin (Real.pi * x) : ℂ) = Complex.sin ((Real.pi * x : ℝ) : ℂ) by
      rw [Complex.ofReal_sin], Complex.sin]
    have h1 : ((Real.pi * x : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I * (x : ℂ) := by
      push_cast; ring
    have h1' : -((Real.pi * x : ℝ) : ℂ) * Complex.I = -(Real.pi * Complex.I * (x : ℂ)) := by
      push_cast; ring
    rw [h1, h1']
    have h2 : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
    field_simp [h2]
    ring_nf
    simp only [Complex.I_sq]
    ring
  rw [hfac, hsin, norm_mul]
  have hnorm1 : ‖Complex.exp (Real.pi * Complex.I * (x : ℂ))‖ = 1 := by
    rw [show Real.pi * Complex.I * (x : ℂ) = ((Real.pi * x : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  rw [hnorm1, one_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs]

theorem dirichletProb_eq_sin_div (M : ℕ) [NeZero M] {δ : ℝ} (hδ : Real.sin (Real.pi * δ) ≠ 0) :
    dirichletProb M δ =
      Real.sin (Real.pi * (M : ℝ) * δ) ^ 2 / ((M : ℝ) ^ 2 * Real.sin (Real.pi * δ) ^ 2) := by
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (δ : ℂ))
  have hz_ne : z ≠ 1 := by
    intro h1
    have h0 : ‖z - 1‖ = 0 := by rw [h1, sub_self, norm_zero]
    rw [norm_exp_two_pi_I_sub_one] at h0
    have : |Real.sin (Real.pi * δ)| = 0 := by linarith
    exact hδ (abs_eq_zero.mp this)
  have hpow (j : ℕ) : Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (δ : ℂ)) = z ^ j := by
    rw [← Complex.exp_nat_mul]
    congr 1; ring
  unfold dirichletProb
  simp_rw [hpow, geom_sum_eq hz_ne]
  have hzM : z ^ M = Complex.exp (2 * Real.pi * Complex.I * ((M : ℝ) * δ : ℝ)) := by
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  rw [hzM, norm_mul, norm_div, norm_inv, Complex.norm_natCast,
    norm_exp_two_pi_I_sub_one ((M : ℝ) * δ), norm_exp_two_pi_I_sub_one δ]
  have harg : Real.pi * ((M : ℝ) * δ) = Real.pi * (M : ℝ) * δ := by ring
  rw [harg]
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hsin_abs : |Real.sin (Real.pi * δ)| ≠ 0 := abs_ne_zero.mpr hδ
  field_simp [hM0, hsin_abs]
  simp only [sq_abs]
  ring

/-! ### Eigen-decomposition of Grover powers and `qaeProb_eq_dirichlet` -/

private theorem proj_expect_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1)
    {P : Matrix ι ι ℂ} (hHerm : P.IsHermitian) (hIdem : P * P = P) :
    let u₁ : ι → ℂ := P *ᵥ ψ.ofLp
    let u₀ : ι → ℂ := (1 - P) *ᵥ ψ.ofLp
    let a : ℝ := (star ψ.ofLp ⬝ᵥ u₁).re
    (star u₁ ⬝ᵥ u₁ = (a : ℂ)) ∧
      (star u₀ ⬝ᵥ u₀ = ((1 - a : ℝ) : ℂ)) ∧
      (star u₀ ⬝ᵥ u₁ = 0) ∧
      0 ≤ a ∧ a ≤ 1 := by
  intro u₁ u₀ a
  have hnorm_dot : star ψ.ofLp ⬝ᵥ ψ.ofLp = 1 := by
    have hsq : ∑ x : ι, ‖ψ.ofLp x‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, hψ, one_pow]
    rw [dotProduct]
    have hterm : ∑ x : ι, star (ψ.ofLp x) * ψ.ofLp x =
        ((∑ x : ι, ‖ψ.ofLp x‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Complex.star_def, Complex.conj_mul']
    simp only [Pi.star_apply]
    rw [hterm, hsq, Complex.ofReal_one]
  have hu1_sq : star u₁ ⬝ᵥ u₁ = star ψ.ofLp ⬝ᵥ u₁ := by
    calc
      star (P *ᵥ ψ.ofLp) ⬝ᵥ (P *ᵥ ψ.ofLp)
        = (star ψ.ofLp ᵥ* Pᴴ) ⬝ᵥ (P *ᵥ ψ.ofLp) := by rw [star_mulVec]
      _ = star ψ.ofLp ⬝ᵥ (Pᴴ *ᵥ (P *ᵥ ψ.ofLp)) := by rw [← dotProduct_mulVec]
      _ = star ψ.ofLp ⬝ᵥ ((P * P) *ᵥ ψ.ofLp) := by rw [hHerm.eq, mulVec_mulVec]
      _ = star ψ.ofLp ⬝ᵥ (P *ᵥ ψ.ofLp) := by rw [hIdem]
  have hu1_real : (star u₁ ⬝ᵥ u₁).im = 0 ∧ 0 ≤ (star u₁ ⬝ᵥ u₁).re := by
    rw [dotProduct, Complex.im_sum, Complex.re_sum]
    constructor
    · refine Finset.sum_eq_zero fun x _ => ?_
      simp [Complex.conj_mul', ← Complex.ofReal_pow]
    · refine Finset.sum_nonneg fun x _ => ?_
      simp only [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.ofReal_re]
      exact sq_nonneg _
  have hu1_eq : star u₁ ⬝ᵥ u₁ = (a : ℂ) := by
    apply Complex.ext
    · simp [a, hu1_sq]
    · simp [hu1_real.1]
  have horth : star u₀ ⬝ᵥ u₁ = 0 := by
    have h1P : (1 - P)ᴴ = 1 - P := by
      rw [conjTranspose_sub, conjTranspose_one, hHerm.eq]
    have hprod : (1 - P) * P = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, hIdem, sub_self]
    calc
      star ((1 - P) *ᵥ ψ.ofLp) ⬝ᵥ (P *ᵥ ψ.ofLp)
        = (star ψ.ofLp ᵥ* (1 - P)ᴴ) ⬝ᵥ (P *ᵥ ψ.ofLp) := by rw [star_mulVec]
      _ = star ψ.ofLp ⬝ᵥ ((1 - P)ᴴ *ᵥ (P *ᵥ ψ.ofLp)) := by rw [← dotProduct_mulVec]
      _ = star ψ.ofLp ⬝ᵥ (((1 - P) * P) *ᵥ ψ.ofLp) := by rw [h1P, mulVec_mulVec]
      _ = 0 := by rw [hprod, zero_mulVec, dotProduct_zero]
  have hsum : u₀ + u₁ = ψ.ofLp := by
    simp [u₀, u₁, sub_mulVec, one_mulVec]
  have hu0_eq : star u₀ ⬝ᵥ u₀ = ((1 - a : ℝ) : ℂ) := by
    have h1 : star (u₀ + u₁) ⬝ᵥ (u₀ + u₁) = 1 := by rw [hsum, hnorm_dot]
    have horth' : star u₁ ⬝ᵥ u₀ = 0 := by
      have h := congrArg star horth
      simpa [dotProduct, map_sum, mul_comm] using h
    rw [Pi.star_def, show (fun x => star ((u₀ + u₁) x)) = star u₀ + star u₁ by
      funext x; simp, add_dotProduct, dotProduct_add, dotProduct_add, horth, horth',
      add_zero, zero_add, hu1_eq] at h1
    rw [Complex.ofReal_sub, Complex.ofReal_one]
    linear_combination h1
  have hu0_nn : 0 ≤ (star u₀ ⬝ᵥ u₀).re := by
    rw [dotProduct, Complex.re_sum]
    refine Finset.sum_nonneg fun x _ => ?_
    simp only [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re]
    exact sq_nonneg _
  have ha_ge : 0 ≤ a := by
    have := hu1_real.2
    rwa [hu1_eq, Complex.ofReal_re] at this
  have ha_le : a ≤ 1 := by
    rw [hu0_eq, Complex.ofReal_re] at hu0_nn
    linarith
  exact ⟨hu1_eq, hu0_eq, horth, ha_ge, ha_le⟩

private theorem groverIterate_pow_mulVec_open {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1)
    {P : Matrix ι ι ℂ} (hHerm : P.IsHermitian) (hIdem : P * P = P)
    (ha_pos : 0 < (star ψ.ofLp ⬝ᵥ (P *ᵥ ψ.ofLp)).re)
    (ha_lt : (star ψ.ofLp ⬝ᵥ (P *ᵥ ψ.ofLp)).re < 1) :
    let a := (star ψ.ofLp ⬝ᵥ (P *ᵥ ψ.ofLp)).re
    let θ := Real.arcsin (Real.sqrt a)
    let e₀ : ι → ℂ := ((Real.cos θ)⁻¹ : ℂ) • ((1 - P) *ᵥ ψ.ofLp)
    let e₁ : ι → ℂ := ((Real.sin θ)⁻¹ : ℂ) • (P *ᵥ ψ.ofLp)
    (star e₀ ⬝ᵥ e₀ = 1) ∧ (star e₁ ⬝ᵥ e₁ = 1) ∧ (star e₀ ⬝ᵥ e₁ = 0) ∧
      ∀ j : ℕ, (groverIterate ψ P ^ j) *ᵥ ψ.ofLp =
        (Real.cos ((2 * (j : ℝ) + 1) * θ) : ℂ) • e₀ +
          (Real.sin ((2 * (j : ℝ) + 1) * θ) : ℂ) • e₁ := by
  intro a θ e₀ e₁
  obtain ⟨hu1_sq, hu0_sq, horth, ha_ge, ha_le⟩ := proj_expect_bounds hψ hHerm hIdem
  have hsin : Real.sin θ = Real.sqrt a := Real.sin_arcsin
    (by linarith [Real.sqrt_nonneg a]) (by rw [Real.sqrt_le_one]; exact ha_le)
  have hcos : Real.cos θ = Real.sqrt (1 - a) := by
    rw [Real.cos_arcsin, Real.sq_sqrt ha_ge]
  have hsin_pos : 0 < Real.sin θ := by rw [hsin]; exact Real.sqrt_pos.mpr ha_pos
  have hcos_pos : 0 < Real.cos θ := by rw [hcos]; exact Real.sqrt_pos.mpr (by linarith)
  have hsin_ne : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hsin_pos)
  have hcos_ne : (Real.cos θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hcos_pos)
  have hsin_sq : (Real.sin θ : ℂ) ^ 2 = (a : ℂ) := by
    rw [hsin, ← Complex.ofReal_pow, Real.sq_sqrt ha_ge]
  have hcos_sq : (Real.cos θ : ℂ) ^ 2 = ((1 - a : ℝ) : ℂ) := by
    rw [hcos, ← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
  have he0_norm : star e₀ ⬝ᵥ e₀ = 1 := by
    simp only [e₀, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      star_inv₀, Complex.star_def, Complex.conj_ofReal, hu0_sq]
    change ((Real.cos θ : ℂ))⁻¹ * (((Real.cos θ : ℂ))⁻¹ * ((1 - a : ℝ) : ℂ)) = 1
    rw [← hcos_sq]
    field_simp [hcos_ne]
  have he1_norm : star e₁ ⬝ᵥ e₁ = 1 := by
    simp only [e₁, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      star_inv₀, Complex.star_def, Complex.conj_ofReal, hu1_sq]
    change ((Real.sin θ : ℂ))⁻¹ * (((Real.sin θ : ℂ))⁻¹ * (a : ℂ)) = 1
    rw [← hsin_sq]
    field_simp [hsin_ne]
  have he01 : star e₀ ⬝ᵥ e₁ = 0 := by
    simp only [e₀, e₁, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, horth, mul_zero]
  have he10 : star e₁ ⬝ᵥ e₀ = 0 := by
    have h := congrArg star he01
    simpa [dotProduct, map_sum, mul_comm] using h
  have hψ_eq : ψ.ofLp = (Real.cos θ : ℂ) • e₀ + (Real.sin θ : ℂ) • e₁ := by
    simp only [e₀, e₁, smul_smul, mul_inv_cancel₀ hcos_ne, mul_inv_cancel₀ hsin_ne, one_smul,
      sub_mulVec, one_mulVec, sub_add_cancel]
  have hPe0 : P *ᵥ e₀ = 0 := by
    simp only [e₀, mulVec_smul, mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, hIdem, sub_self,
      zero_mulVec, smul_zero]
  have hPe1 : P *ᵥ e₁ = e₁ := by
    simp only [e₁, mulVec_smul, mulVec_mulVec, hIdem]
  have hSP_e0 : projReflection P *ᵥ e₀ = e₀ := by
    simp [projReflection, sub_mulVec, one_mulVec, smul_mulVec, hPe0]
  have hSP_e1 : projReflection P *ᵥ e₁ = -e₁ := by
    ext x
    simp only [projReflection, sub_mulVec, one_mulVec, smul_mulVec, hPe1, Pi.sub_apply,
      Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    ring
  have hpure_mul (v : ι → ℂ) : pureState ψ *ᵥ v = (star ψ.ofLp ⬝ᵥ v) • ψ.ofLp := by
    funext y
    simp only [mulVec, dotProduct, pureState_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
      Pi.star_apply]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hstar_ψ : star ψ.ofLp = (Real.cos θ : ℂ) • star e₀ + (Real.sin θ : ℂ) • star e₁ := by
    rw [hψ_eq, star_add, star_smul (Real.cos θ : ℂ) e₀, star_smul (Real.sin θ : ℂ) e₁,
      Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
  have hdot_e0 : star ψ.ofLp ⬝ᵥ e₀ = (Real.cos θ : ℂ) := by
    rw [hstar_ψ, add_dotProduct, smul_dotProduct, smul_dotProduct, he0_norm, he10,
      smul_eq_mul, smul_eq_mul, mul_one, mul_zero, add_zero]
  have hdot_e1 : star ψ.ofLp ⬝ᵥ e₁ = (Real.sin θ : ℂ) := by
    rw [hstar_ψ, add_dotProduct, smul_dotProduct, smul_dotProduct, he01, he1_norm,
      smul_eq_mul, smul_eq_mul, mul_zero, mul_one, zero_add]
  have hcs : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add,
      Real.cos_sq_add_sin_sq, Complex.ofReal_one]
  have hQe0 : groverIterate ψ P *ᵥ e₀ =
      (Real.cos (2 * θ) : ℂ) • e₀ + (Real.sin (2 * θ) : ℂ) • e₁ := by
    rw [groverIterate, ← mulVec_mulVec, hSP_e0, stateReflection, sub_mulVec, smul_mulVec,
      one_mulVec, hpure_mul, hdot_e0, hψ_eq]
    ext x
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Real.cos_two_mul, Real.sin_two_mul]
    push_cast
    ring
  have hQe1 : groverIterate ψ P *ᵥ e₁ =
      (-(Real.sin (2 * θ) : ℂ)) • e₀ + (Real.cos (2 * θ) : ℂ) • e₁ := by
    rw [groverIterate, ← mulVec_mulVec, hSP_e1, stateReflection, sub_mulVec, smul_mulVec,
      one_mulVec, hpure_mul, dotProduct_neg, hdot_e1, hψ_eq]
    ext x
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
      Real.cos_two_mul', Real.sin_two_mul]
    push_cast
    linear_combination -e₁ x * (Complex.cos_sq_add_sin_sq (θ : ℂ))
  refine ⟨he0_norm, he1_norm, he01, fun j => ?_⟩
  induction j with
  | zero =>
    simp only [pow_zero, one_mulVec, Nat.cast_zero, mul_zero, zero_add, one_mul, hψ_eq]
  | succ j ih =>
    rw [pow_succ', ← mulVec_mulVec, ih, mulVec_add, mulVec_smul _ _ e₀, mulVec_smul _ _ e₁,
      hQe0, hQe1]
    ext x
    have harg : (2 * ((j + 1 : ℕ) : ℝ) + 1) * θ = (2 * (j : ℝ) + 1) * θ + 2 * θ := by
      push_cast; ring
    rw [harg, Real.cos_add, Real.sin_add]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring

theorem qaeProb_eq_dirichlet (M : ℕ) [NeZero M] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1)
    {P : Matrix ι ι ℂ} (hHerm : P.IsHermitian) (hIdem : P * P = P) (y : ZMod M) :
    let a : ℝ := (star ψ.ofLp ⬝ᵥ (P *ᵥ ψ.ofLp)).re
    let θ : ℝ := Real.arcsin (Real.sqrt a)
    qaeProb M ψ P y =
      2⁻¹ * dirichletProb M (-(θ / Real.pi) - (y.val : ℝ) / (M : ℝ)) +
        2⁻¹ * dirichletProb M (θ / Real.pi - (y.val : ℝ) / (M : ℝ)) := by
  intro a θ
  obtain ⟨hu1_sq, hu0_sq, _, ha_ge, ha_le⟩ := proj_expect_bounds hψ hHerm hIdem
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hsum_zmod (f : ℕ → ℂ) : ∑ j : ZMod M, f j.val = ∑ j ∈ Finset.range M, f j := by
    refine Finset.sum_bij (fun (j : ZMod M) _ => j.val)
      (fun j _ => Finset.mem_range.mpr j.val_lt)
      (fun j₁ _ j₂ _ h => by rw [← ZMod.natCast_zmod_val j₁, ← ZMod.natCast_zmod_val j₂, h])
      (fun k hk =>
        ⟨(k : ZMod M), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩)
      (fun _ _ => rfl)
  by_cases ha0 : a = 0
  · have hu1_zero : P *ᵥ ψ.ofLp = 0 := by
      have hsq : ∑ x : ι, ‖(P *ᵥ ψ.ofLp) x‖ ^ 2 = 0 := by
        have h := congrArg Complex.re hu1_sq
        change (star (P *ᵥ ψ.ofLp) ⬝ᵥ P *ᵥ ψ.ofLp).re = (a : ℂ).re at h
        rw [ha0, Complex.ofReal_zero, dotProduct, Complex.re_sum] at h
        simpa [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow] using h
      funext x
      have hx : ‖(P *ᵥ ψ.ofLp) x‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsq x (Finset.mem_univ _)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
    have hQψ : groverIterate ψ P *ᵥ ψ.ofLp = ψ.ofLp := by
      have hSP : projReflection P *ᵥ ψ.ofLp = ψ.ofLp := by
        simp [projReflection, sub_mulVec, one_mulVec, smul_mulVec, hu1_zero]
      have hpure : pureState ψ *ᵥ ψ.ofLp = ψ.ofLp := by
        funext x
        have hdot : star ψ.ofLp ⬝ᵥ ψ.ofLp = 1 := by
          have hsq : ∑ k : ι, ‖ψ.ofLp k‖ ^ 2 = 1 := by
            rw [← EuclideanSpace.norm_sq_eq, hψ, one_pow]
          rw [dotProduct]
          have hterm : ∑ k : ι, star (ψ.ofLp k) * ψ.ofLp k =
              ((∑ k : ι, ‖ψ.ofLp k‖ ^ 2 : ℝ) : ℂ) := by
            push_cast
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Complex.star_def, Complex.conj_mul']
          simp only [Pi.star_apply]
          rw [hterm, hsq, Complex.ofReal_one]
        calc
          (pureState ψ *ᵥ ψ.ofLp) x = ψ.ofLp x * (star ψ.ofLp ⬝ᵥ ψ.ofLp) := by
            simp only [mulVec, dotProduct, pureState_apply, Finset.mul_sum, Pi.star_apply]
            refine Finset.sum_congr rfl fun k _ => by ring
          _ = ψ.ofLp x := by rw [hdot, mul_one]
      rw [groverIterate, ← mulVec_mulVec, hSP, stateReflection, sub_mulVec, smul_mulVec,
        one_mulVec, hpure]
      ext x; simp; ring
    have hQpow (j : ℕ) : (groverIterate ψ P ^ j) *ᵥ ψ.ofLp = ψ.ofLp := by
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ', ← mulVec_mulVec, ih, hQψ]
    have hθ : θ = 0 := by simp [θ, ha0]
    simp only [qaeProb, qaeState_apply, hQpow, hθ, zero_div, neg_zero, zero_sub]
    have hfac (x : ι) :
        ((M : ℂ)⁻¹ * ∑ j : ZMod M,
            Complex.exp (-2 * Real.pi * Complex.I * (y.val : ℂ) * (j.val : ℂ) / M) * ψ.ofLp x) =
          (((M : ℂ)⁻¹ * ∑ j ∈ Finset.range M,
            Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * ((-(y.val : ℝ) / (M : ℝ)) : ℂ)))) *
            ψ.ofLp x := by
      rw [← Finset.sum_mul, ← mul_assoc]
      congr 2
      rw [hsum_zmod fun j => Complex.exp (-2 * Real.pi * Complex.I * (y.val : ℂ) * (j : ℂ) / M)]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1; push_cast; field_simp [hM0]
    simp_rw [hfac, norm_mul, mul_pow, ← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq, hψ,
      one_pow, mul_one, ← mul_pow, ← norm_mul]
    have hdir :
        ‖(M : ℂ)⁻¹ * ∑ j ∈ Finset.range M,
          Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (-(y.val : ℝ) / (M : ℝ) : ℂ))‖ ^ 2 =
        dirichletProb M (-((y.val : ℝ) / (M : ℝ))) := by
      unfold dirichletProb
      push_cast
      have hsum :
          ∑ j ∈ Finset.range M,
              Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (-(y.val : ℂ) / (M : ℂ))) =
            ∑ j ∈ Finset.range M,
              Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * -((y.val : ℂ) / (M : ℂ))) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1; ring
      rw [hsum]
    rw [hdir]
    ring
  · by_cases ha1 : a = 1
    · have hu0_zero : (1 - P) *ᵥ ψ.ofLp = 0 := by
        have hsq : ∑ x : ι, ‖((1 - P) *ᵥ ψ.ofLp) x‖ ^ 2 = 0 := by
          have h := congrArg Complex.re hu0_sq
          change (star ((1 - P) *ᵥ ψ.ofLp) ⬝ᵥ (1 - P) *ᵥ ψ.ofLp).re = ((1 - a : ℝ) : ℂ).re at h
          rw [ha1, sub_self, Complex.ofReal_zero, dotProduct, Complex.re_sum] at h
          simpa [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow] using h
        funext x
        have hx : ‖((1 - P) *ᵥ ψ.ofLp) x‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsq x (Finset.mem_univ _)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
      have hPψ : P *ᵥ ψ.ofLp = ψ.ofLp := by
        have h := sub_eq_zero.mp (by simpa [sub_mulVec, one_mulVec] using hu0_zero)
        exact h.symm
      have hQψ : groverIterate ψ P *ᵥ ψ.ofLp = -ψ.ofLp := by
        have hSP : projReflection P *ᵥ ψ.ofLp = -ψ.ofLp := by
          ext x
          simp only [projReflection, sub_mulVec, one_mulVec, smul_mulVec, hPψ,
            Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
          ring
        have hpure : pureState ψ *ᵥ (-ψ.ofLp) = -ψ.ofLp := by
          funext x
          have hdot : star ψ.ofLp ⬝ᵥ ψ.ofLp = 1 := by
            have hsq : ∑ k : ι, ‖ψ.ofLp k‖ ^ 2 = 1 := by
              rw [← EuclideanSpace.norm_sq_eq, hψ, one_pow]
            rw [dotProduct]
            have hterm : ∑ k : ι, star (ψ.ofLp k) * ψ.ofLp k =
                ((∑ k : ι, ‖ψ.ofLp k‖ ^ 2 : ℝ) : ℂ) := by
              push_cast
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Complex.star_def, Complex.conj_mul']
            simp only [Pi.star_apply]
            rw [hterm, hsq, Complex.ofReal_one]
          calc
            (pureState ψ *ᵥ (-ψ.ofLp)) x = -(ψ.ofLp x * (star ψ.ofLp ⬝ᵥ ψ.ofLp)) := by
              simp only [mulVec, dotProduct, pureState_apply, Pi.neg_apply, Finset.mul_sum,
                Pi.star_apply, mul_neg, Finset.sum_neg_distrib]
              congr 1
              refine Finset.sum_congr rfl fun k _ => by ring
            _ = -ψ.ofLp x := by rw [hdot, mul_one]
        rw [groverIterate, ← mulVec_mulVec, hSP, stateReflection, sub_mulVec, smul_mulVec,
          one_mulVec, hpure]
        ext x; simp; ring
      have hQpow (j : ℕ) : (groverIterate ψ P ^ j) *ᵥ ψ.ofLp = ((-1 : ℂ) ^ j) • ψ.ofLp := by
        induction j with
        | zero => simp
        | succ j ih =>
          rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hQψ, pow_succ', smul_neg]
          ext x; simp
      have hθ : θ / Real.pi = 2⁻¹ := by
        simp only [θ, ha1, Real.sqrt_one, Real.arcsin_one]
        field_simp [ne_of_gt Real.pi_pos]
      simp only [qaeProb, qaeState_apply, hQpow, hθ, Pi.smul_apply, smul_eq_mul]
      have hfac (x : ι) :
          ((M : ℂ)⁻¹ * ∑ j : ZMod M,
              Complex.exp (-2 * Real.pi * Complex.I * (y.val : ℂ) * (j.val : ℂ) / M) *
                ((-1 : ℂ) ^ j.val * ψ.ofLp x)) =
            (((M : ℂ)⁻¹ * ∑ j ∈ Finset.range M,
              Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) *
                (((2⁻¹ : ℝ) - (y.val : ℝ) / (M : ℝ)) : ℂ)))) * ψ.ofLp x := by
        rw [show ∑ j : ZMod M,
              Complex.exp (-2 * Real.pi * Complex.I * (y.val : ℂ) * (j.val : ℂ) / M) *
                ((-1 : ℂ) ^ j.val * ψ.ofLp x) =
            (∑ j : ZMod M,
              Complex.exp (-2 * Real.pi * Complex.I * (y.val : ℂ) * (j.val : ℂ) / M) *
                (-1 : ℂ) ^ j.val) * ψ.ofLp x by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring]
        rw [← mul_assoc]
        congr 2
        rw [hsum_zmod fun j =>
          Complex.exp (-2 * Real.pi * Complex.I * (y.val : ℂ) * (j : ℂ) / M) * (-1 : ℂ) ^ j]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hneg1 : (-1 : ℂ) ^ j = Complex.exp (Real.pi * Complex.I * (j : ℂ)) := by
          rw [show Real.pi * Complex.I * (j : ℂ) = (j : ℂ) * (Real.pi * Complex.I) by ring,
            Complex.exp_nat_mul, Complex.exp_pi_mul_I]
        rw [hneg1, ← Complex.exp_add]
        congr 1; push_cast; field_simp [hM0]; ring
      simp_rw [hfac, norm_mul, mul_pow, ← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq, hψ,
        one_pow, mul_one, ← mul_pow, ← norm_mul]
      have hper : dirichletProb M (-(2⁻¹ : ℝ) - (y.val : ℝ) / (M : ℝ)) =
          dirichletProb M ((2⁻¹ : ℝ) - (y.val : ℝ) / (M : ℝ)) := by
        have h := dirichletProb_add_int M (-(2⁻¹ : ℝ) - (y.val : ℝ) / (M : ℝ)) 1
        have heq : -(2⁻¹ : ℝ) - (y.val : ℝ) / (M : ℝ) + (1 : ℤ) =
            (2⁻¹ : ℝ) - (y.val : ℝ) / (M : ℝ) := by push_cast; ring
        rw [heq] at h
        exact h.symm
      rw [hper]
      have hdir :
          ‖(M : ℂ)⁻¹ * ∑ j ∈ Finset.range M,
            Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) *
              (((2⁻¹ : ℝ) - (y.val : ℝ) / (M : ℝ)) : ℂ))‖ ^ 2 =
          dirichletProb M ((2⁻¹ : ℝ) - (y.val : ℝ) / (M : ℝ)) := by
        unfold dirichletProb
        push_cast
        rfl
      rw [hdir]
      ring
    · have ha_pos : 0 < a := lt_of_le_of_ne ha_ge (Ne.symm ha0)
      have ha_lt : a < 1 := lt_of_le_of_ne ha_le ha1
      obtain ⟨he0_norm, he1_norm, he01, hQpow⟩ :=
        groverIterate_pow_mulVec_open hψ hHerm hIdem ha_pos ha_lt
      let e₀ : ι → ℂ := ((Real.cos θ)⁻¹ : ℂ) • ((1 - P) *ᵥ ψ.ofLp)
      let e₁ : ι → ℂ := ((Real.sin θ)⁻¹ : ℂ) • (P *ᵥ ψ.ofLp)
      change star e₀ ⬝ᵥ e₀ = 1 at he0_norm
      change star e₁ ⬝ᵥ e₁ = 1 at he1_norm
      change star e₀ ⬝ᵥ e₁ = 0 at he01
      let vPlus : ι → ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (e₀ + Complex.I • e₁)
      let vMinus : ι → ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (e₀ - Complex.I • e₁)
      have h2inv : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 2⁻¹ := by
        rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
      have h2sq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = 2⁻¹ := by rw [sq]; exact h2inv
      have he10 : star e₁ ⬝ᵥ e₀ = 0 := by
        have h := congrArg star he01
        simpa [dotProduct, map_sum, mul_comm] using h
      have hvP_norm : star vPlus ⬝ᵥ vPlus = 1 := by
        simp only [vPlus, star_smul, star_add, smul_dotProduct, dotProduct_smul, add_dotProduct,
          dotProduct_add, smul_eq_mul, he0_norm, he1_norm, he01, he10, Complex.star_def,
          Complex.conj_ofReal, Complex.conj_I]
        ring_nf
        simp only [Complex.I_sq, h2sq]
        norm_num
      have hvM_norm : star vMinus ⬝ᵥ vMinus = 1 := by
        simp only [vMinus, star_smul, star_sub, smul_dotProduct, dotProduct_smul, sub_dotProduct,
          dotProduct_sub, smul_eq_mul, he0_norm, he1_norm, he01, he10, Complex.star_def,
          Complex.conj_ofReal, Complex.conj_I]
        ring_nf
        simp only [Complex.I_sq, h2sq]
        norm_num
      have hvPM : star vPlus ⬝ᵥ vMinus = 0 := by
        simp only [vPlus, vMinus, star_smul, star_add, smul_dotProduct, dotProduct_smul,
          add_dotProduct, dotProduct_sub, smul_eq_mul, he0_norm, he1_norm, he01, he10,
          Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
        ring_nf
        simp only [Complex.I_sq]
        ring
      have hvMP : star vMinus ⬝ᵥ vPlus = 0 := by
        have h := congrArg star hvPM
        simpa [dotProduct, map_sum, mul_comm] using h
      have hQpow_pm (j : ℕ) :
          (groverIterate ψ P ^ j) *ᵥ ψ.ofLp =
            ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.exp (-Complex.I * ((2 * (j : ℝ) + 1) * θ : ℝ))) •
              vPlus +
            ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * ((2 * (j : ℝ) + 1) * θ : ℝ))) •
              vMinus := by
        rw [hQpow j]
        ext x
        simp only [vPlus, vMinus, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        set α : ℝ := (2 * (j : ℝ) + 1) * θ
        have hexp_p : Complex.exp (Complex.I * (α : ℂ)) =
            (Real.cos α : ℂ) + (Real.sin α : ℂ) * Complex.I := by
          rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        have hexp_m : Complex.exp (-Complex.I * (α : ℂ)) =
            (Real.cos α : ℂ) - (Real.sin α : ℂ) * Complex.I := by
          rw [show -Complex.I * (α : ℂ) = (-(α : ℂ)) * Complex.I by ring,
            Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
            ← Complex.ofReal_cos, ← Complex.ofReal_sin]
          ring
        rw [hexp_p, hexp_m]
        have hfac1 (z : ℂ) : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * z) = 2⁻¹ * z := by
          rw [← mul_assoc, h2inv]
        calc
          (Real.cos α : ℂ) * e₀ x + (Real.sin α : ℂ) * e₁ x
            = 2⁻¹ * (((Real.cos α : ℂ) - (Real.sin α : ℂ) * Complex.I) *
                (e₀ x + Complex.I * e₁ x) +
                ((Real.cos α : ℂ) + (Real.sin α : ℂ) * Complex.I) *
                  (e₀ x - Complex.I * e₁ x)) := by
              ring_nf; simp only [Complex.I_sq]; ring
          _ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((Real.cos α : ℂ) - (Real.sin α : ℂ) * Complex.I) *
                ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (e₀ x + Complex.I * e₁ x)) +
              (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((Real.cos α : ℂ) + (Real.sin α : ℂ) * Complex.I) *
                ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (e₀ x - Complex.I * e₁ x)) := by
              rw [mul_add, ← hfac1, ← hfac1]; ring
      let cPlus : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) *
        ((M : ℂ)⁻¹ * ∑ j ∈ Finset.range M,
          Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) *
            ((-(θ / Real.pi) - (y.val : ℝ) / (M : ℝ)) : ℂ)))
      let cMinus : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
        ((M : ℂ)⁻¹ * ∑ j ∈ Finset.range M,
          Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) *
            ((θ / Real.pi - (y.val : ℝ) / (M : ℝ)) : ℂ)))
      have hstate_y : (fun x => (qaeState M ψ P).ofLp (y, x)) =
          cPlus • vPlus + cMinus • vMinus := by
        funext x
        rw [qaeState_apply]
        simp_rw [hQpow_pm]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
        congr 1
        · dsimp only [cPlus]
          simp_rw [← mul_assoc]
          rw [← Finset.sum_mul]
          rw [show (M : ℂ)⁻¹ *
              ((∑ j : ZMod M,
                Complex.exp (-2 * Real.pi * Complex.I * (y.val : ℂ) * (j.val : ℂ) / M) *
                  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
                    Complex.exp (-Complex.I * ((2 * (j.val : ℝ) + 1) * θ : ℝ))) * vPlus x) =
              (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) *
                ((M : ℂ)⁻¹ * ∑ j : ZMod M,
                  Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) *
                    ((-(θ / Real.pi) - (y.val : ℝ) / (M : ℝ)) : ℂ))) * vPlus x by
            rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hexp :
                Complex.exp (-2 * Real.pi * Complex.I * (y.val : ℂ) * (j.val : ℂ) / M) *
                  Complex.exp (-Complex.I * ((2 * (j.val : ℝ) + 1) * θ : ℝ)) =
                Complex.exp (-Complex.I * (θ : ℂ)) *
                  Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) *
                    ((-(θ / Real.pi) - (y.val : ℝ) / (M : ℝ)) : ℂ)) := by
              rw [← Complex.exp_add, ← Complex.exp_add]
              congr 1; push_cast; field_simp [hpi, hM0]; ring
            calc
              (M : ℂ)⁻¹ *
                  (Complex.exp (-2 * Real.pi * Complex.I * (y.val : ℂ) * (j.val : ℂ) / M) *
                    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
                      Complex.exp (-Complex.I * ((2 * (j.val : ℝ) + 1) * θ : ℝ)) * vPlus x)
                = (M : ℂ)⁻¹ * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
                    (Complex.exp (-2 * Real.pi * Complex.I * (y.val : ℂ) * (j.val : ℂ) / M) *
                      Complex.exp (-Complex.I * ((2 * (j.val : ℝ) + 1) * θ : ℝ))) * vPlus x := by
                  ring
              _ = (M : ℂ)⁻¹ * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
                    (Complex.exp (-Complex.I * (θ : ℂ)) *
                      Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) *
                        ((-(θ / Real.pi) - (y.val : ℝ) / (M : ℝ)) : ℂ))) * vPlus x := by
                  rw [hexp]
              _ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) *
                    ((M : ℂ)⁻¹ *
                      Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) *
                        ((-(θ / Real.pi) - (y.val : ℝ) / (M : ℝ)) : ℂ))) * vPlus x := by
                  ring]
          rw [hsum_zmod fun j =>
            Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) *
              ((-(θ / Real.pi) - (y.val : ℝ) / (M : ℝ)) : ℂ))]
          ring
        · dsimp only [cMinus]
          simp_rw [← mul_assoc]
          rw [← Finset.sum_mul]
          rw [show (M : ℂ)⁻¹ *
              ((∑ j : ZMod M,
                Complex.exp (-2 * Real.pi * Complex.I * (y.val : ℂ) * (j.val : ℂ) / M) *
                  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
                    Complex.exp (Complex.I * ((2 * (j.val : ℝ) + 1) * θ : ℝ))) * vMinus x) =
              (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
                ((M : ℂ)⁻¹ * ∑ j : ZMod M,
                  Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) *
                    ((θ / Real.pi - (y.val : ℝ) / (M : ℝ)) : ℂ))) * vMinus x by
            rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hexp :
                Complex.exp (-2 * Real.pi * Complex.I * (y.val : ℂ) * (j.val : ℂ) / M) *
                  Complex.exp (Complex.I * ((2 * (j.val : ℝ) + 1) * θ : ℝ)) =
                Complex.exp (Complex.I * (θ : ℂ)) *
                  Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) *
                    ((θ / Real.pi - (y.val : ℝ) / (M : ℝ)) : ℂ)) := by
              rw [← Complex.exp_add, ← Complex.exp_add]
              congr 1; push_cast; field_simp [hpi, hM0]; ring
            calc
              (M : ℂ)⁻¹ *
                  (Complex.exp (-2 * Real.pi * Complex.I * (y.val : ℂ) * (j.val : ℂ) / M) *
                    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
                      Complex.exp (Complex.I * ((2 * (j.val : ℝ) + 1) * θ : ℝ)) * vMinus x)
                = (M : ℂ)⁻¹ * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
                    (Complex.exp (-2 * Real.pi * Complex.I * (y.val : ℂ) * (j.val : ℂ) / M) *
                      Complex.exp (Complex.I * ((2 * (j.val : ℝ) + 1) * θ : ℝ))) * vMinus x := by
                  ring
              _ = (M : ℂ)⁻¹ * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
                    (Complex.exp (Complex.I * (θ : ℂ)) *
                      Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) *
                        ((θ / Real.pi - (y.val : ℝ) / (M : ℝ)) : ℂ))) * vMinus x := by
                  rw [hexp]
              _ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
                    ((M : ℂ)⁻¹ *
                      Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) *
                        ((θ / Real.pi - (y.val : ℝ) / (M : ℝ)) : ℂ))) * vMinus x := by
                  ring]
          rw [hsum_zmod fun j =>
            Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) *
              ((θ / Real.pi - (y.val : ℝ) / (M : ℝ)) : ℂ))]
          ring
      have hprob_eq : qaeProb M ψ P y = ‖cPlus‖ ^ 2 + ‖cMinus‖ ^ 2 := by
        have hdot :
            ((qaeProb M ψ P y : ℝ) : ℂ) =
              star (cPlus • vPlus + cMinus • vMinus) ⬝ᵥ (cPlus • vPlus + cMinus • vMinus) := by
          unfold qaeProb
          rw [← hstate_y, dotProduct, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        have heval :
            star (cPlus • vPlus + cMinus • vMinus) ⬝ᵥ (cPlus • vPlus + cMinus • vMinus) =
              ((‖cPlus‖ ^ 2 + ‖cMinus‖ ^ 2 : ℝ) : ℂ) := by
          simp only [star_add, star_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
            dotProduct_smul, smul_eq_mul, hvP_norm, hvM_norm, hvPM, hvMP, mul_one, mul_zero,
            add_zero, zero_add]
          rw [Complex.star_def, Complex.mul_conj', Complex.mul_conj',
            Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_pow]
        exact Complex.ofReal_injective (hdot.trans heval)
      have hcP : ‖cPlus‖ ^ 2 = 2⁻¹ * dirichletProb M (-(θ / Real.pi) - (y.val : ℝ) / (M : ℝ)) := by
        dsimp only [cPlus]
        rw [norm_mul, norm_mul, mul_pow, mul_pow]
        have h1 : ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)‖ ^ 2 = 2⁻¹ := by
          rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
            Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        have hexp : ‖Complex.exp (-Complex.I * (θ : ℂ))‖ = 1 := by
          rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
        rw [h1, hexp, one_pow, mul_one]
        unfold dirichletProb
        push_cast
        rfl
      have hcM : ‖cMinus‖ ^ 2 = 2⁻¹ * dirichletProb M (θ / Real.pi - (y.val : ℝ) / (M : ℝ)) := by
        dsimp only [cMinus]
        rw [norm_mul, norm_mul, mul_pow, mul_pow]
        have h1 : ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)‖ ^ 2 = 2⁻¹ := by
          rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
            Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        have hexp : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
          rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
            Complex.norm_exp_ofReal_mul_I]
        rw [h1, hexp, one_pow, mul_one]
        unfold dirichletProb
        push_cast
        rfl
      rw [hprob_eq, hcP, hcM]

/-! ### Elementary trigonometric bounds and the BHMT $8 / \pi^2$ theorem -/

private theorem sin_ge_sub_cube (x : ℝ) (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  have h0Ici : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := le_rfl
  have h1 : ∀ t : ℝ, 0 ≤ t → Real.sin t ≤ t := fun t ht => Real.sin_le ht
  have h2 : ∀ t : ℝ, 0 ≤ t → 1 - t ^ 2 / 2 ≤ Real.cos t := by
    intro t ht
    have hd (s : ℝ) : HasDerivAt (fun u : ℝ => Real.cos u - (1 - u ^ 2 / 2))
        (-Real.sin s + s) s := by
      have h := (Real.hasDerivAt_cos s).fun_sub
        ((hasDerivAt_const s (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 s).div_const 2))
      exact h.congr_deriv (by norm_num)
    have hmono : MonotoneOn (fun s : ℝ => Real.cos s - (1 - s ^ 2 / 2)) (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (Real.continuous_cos.sub (by fun_prop)).continuousOn
        (fun s _ => (hd s).differentiableAt.differentiableWithinAt)
        (fun s hs => by rw [(hd s).deriv]; linarith [h1 s (le_of_lt (by simpa using hs))])
    have h0 := hmono h0Ici ht ht
    norm_num at h0
    linarith
  have hd (s : ℝ) : HasDerivAt (fun u : ℝ => Real.sin u - (u - u ^ 3 / 6))
      (Real.cos s - (1 - s ^ 2 / 2)) s := by
    have h := (Real.hasDerivAt_sin s).fun_sub
      ((hasDerivAt_id s).fun_sub ((hasDerivAt_pow 3 s).div_const 6))
    exact h.congr_deriv (by norm_num; ring)
  have hmono : MonotoneOn (fun s : ℝ => Real.sin s - (s - s ^ 3 / 6)) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (Real.continuous_sin.sub (by fun_prop)).continuousOn
      (fun s _ => (hd s).differentiableAt.differentiableWithinAt)
      (fun s hs => by rw [(hd s).deriv]; linarith [h2 s (le_of_lt (by simpa using hs))])
  have h0 := hmono h0Ici hx hx
  norm_num at h0
  linarith

private theorem cos_ge_poly6 (x : ℝ) (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  have h0Ici : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := le_rfl
  have h4 : ∀ t : ℝ, 0 ≤ t → Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
    intro t ht
    have hd (s : ℝ) : HasDerivAt (fun u : ℝ => (1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u)
        (Real.sin s - (s - s ^ 3 / 6)) s := by
      have h := (((hasDerivAt_const s (1 : ℝ)).fun_sub
        ((hasDerivAt_pow 2 s).div_const 2)).fun_add
        ((hasDerivAt_pow 4 s).div_const 24)).fun_sub (Real.hasDerivAt_cos s)
      exact h.congr_deriv (by norm_num; ring)
    have hmono :
        MonotoneOn (fun s : ℝ => (1 - s ^ 2 / 2 + s ^ 4 / 24) - Real.cos s) (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        ((by fun_prop : Continuous fun s : ℝ => 1 - s ^ 2 / 2 + s ^ 4 / 24).sub
          Real.continuous_cos).continuousOn
        (fun s _ => (hd s).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [(hd s).deriv]
          linarith [sin_ge_sub_cube s (le_of_lt (by simpa using hs))])
    have h0 := hmono h0Ici ht ht
    norm_num at h0
    linarith
  have h5 : ∀ t : ℝ, 0 ≤ t → Real.sin t ≤ t - t ^ 3 / 6 + t ^ 5 / 120 := by
    intro t ht
    have hd (s : ℝ) : HasDerivAt (fun u : ℝ => (u - u ^ 3 / 6 + u ^ 5 / 120) - Real.sin u)
        ((1 - s ^ 2 / 2 + s ^ 4 / 24) - Real.cos s) s := by
      have h := (((hasDerivAt_id s).fun_sub ((hasDerivAt_pow 3 s).div_const 6)).fun_add
        ((hasDerivAt_pow 5 s).div_const 120)).fun_sub (Real.hasDerivAt_sin s)
      exact h.congr_deriv (by norm_num; ring)
    have hmono :
        MonotoneOn (fun s : ℝ => (s - s ^ 3 / 6 + s ^ 5 / 120) - Real.sin s) (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        ((by fun_prop : Continuous fun s : ℝ => s - s ^ 3 / 6 + s ^ 5 / 120).sub
          Real.continuous_sin).continuousOn
        (fun s _ => (hd s).differentiableAt.differentiableWithinAt)
        (fun s hs => by rw [(hd s).deriv]; linarith [h4 s (le_of_lt (by simpa using hs))])
    have h0 := hmono h0Ici ht ht
    norm_num at h0
    linarith
  have hd (s : ℝ) :
      HasDerivAt (fun u : ℝ => Real.cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720))
        ((s - s ^ 3 / 6 + s ^ 5 / 120) - Real.sin s) s := by
    have h := (Real.hasDerivAt_cos s).fun_sub
      ((((hasDerivAt_const s (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 s).div_const 2)).fun_add
        ((hasDerivAt_pow 4 s).div_const 24)).fun_sub ((hasDerivAt_pow 6 s).div_const 720))
    exact h.congr_deriv (by norm_num; ring)
  have hmono :
      MonotoneOn (fun s : ℝ => Real.cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720))
        (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (Real.continuous_cos.sub (by
        fun_prop : Continuous fun s : ℝ => 1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720)).continuousOn
      (fun s _ => (hd s).differentiableAt.differentiableWithinAt)
      (fun s hs => by rw [(hd s).deriv]; linarith [h5 s (le_of_lt (by simpa using hs))])
  have h0 := hmono h0Ici hx hx
  norm_num at h0
  linarith

private theorem bhmt_sin_lower_bound {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 2⁻¹) :
    r * (1 - r) * (3 + 4 * (r * (1 - r))) ≤ Real.sin (Real.pi * r) := by
  have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_lt : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  by_cases hsmall : r ≤ 0.1
  · have hsin := sin_ge_sub_cube (Real.pi * r) (by positivity)
    have hpi2 : Real.pi ^ 2 < 9.87 := by nlinarith
    have hpi3 : Real.pi ^ 3 < 31.02 := by
      have : Real.pi ^ 3 = Real.pi ^ 2 * Real.pi := by ring
      nlinarith
    have hdiff : 0 ≤ r * ((Real.pi - 3) - r + (8 - Real.pi ^ 3 / 6) * r ^ 2 - 4 * r ^ 3) := by
      have hinner : 0 ≤ (Real.pi - 3) - r + (8 - Real.pi ^ 3 / 6) * r ^ 2 - 4 * r ^ 3 := by
        have h1 : 0 ≤ (8 - Real.pi ^ 3 / 6 - 4 * r) * r ^ 2 := by nlinarith [sq_nonneg r]
        nlinarith
      exact mul_nonneg hr0 hinner
    have halg : Real.pi * r - (Real.pi * r) ^ 3 / 6 -
        r * (1 - r) * (3 + 4 * (r * (1 - r))) =
        r * ((Real.pi - 3) - r + (8 - Real.pi ^ 3 / 6) * r ^ 2 - 4 * r ^ 3) := by ring
    linarith
  · push Not at hsmall
    let u : ℝ := 2⁻¹ - r
    have hu0 : 0 ≤ u := by dsimp [u]; linarith
    have hu4 : u ≤ 0.4 := by dsimp [u]; linarith
    have hsin_cos : Real.sin (Real.pi * r) = Real.cos (Real.pi * u) := by
      rw [show Real.pi * r = Real.pi / 2 - Real.pi * u by dsimp [u]; ring,
        Real.sin_pi_div_two_sub]
    have hcos := cos_ge_poly6 (Real.pi * u) (by positivity)
    have hpi2 : Real.pi ^ 2 < 9.87 := by nlinarith
    have hpi4 : 97.39 < Real.pi ^ 4 := by
      have hsq : 9.869 < Real.pi ^ 2 := by nlinarith
      have hpow : Real.pi ^ 4 = (Real.pi ^ 2) ^ 2 := by ring
      nlinarith
    have hpi6 : Real.pi ^ 6 < 962 := by
      have h4 : Real.pi ^ 4 < 97.42 := by
        have hpow : Real.pi ^ 4 = (Real.pi ^ 2) ^ 2 := by ring
        nlinarith
      have h6 : Real.pi ^ 6 = Real.pi ^ 4 * Real.pi ^ 2 := by ring
      nlinarith
    have hpoly_eq : r * (1 - r) * (3 + 4 * (r * (1 - r))) = 1 - 5 * u ^ 2 + 4 * u ^ 4 := by
      dsimp [u]; ring
    have hdiff :
        0 ≤ u ^ 2 * ((5 - Real.pi ^ 2 / 2) + (Real.pi ^ 4 / 24 - 4) * u ^ 2 -
          Real.pi ^ 6 / 720 * u ^ 4) := by
      have hu2 : u ^ 2 ≤ 0.16 := by nlinarith
      have hu4' : u ^ 4 ≤ 0.0256 := by
        have hpow : u ^ 4 = (u ^ 2) ^ 2 := by ring
        nlinarith [sq_nonneg u]
      have ht1 : 0 ≤ (Real.pi ^ 4 / 24 - 4) * u ^ 2 := mul_nonneg (by linarith) (sq_nonneg u)
      have ht2 : Real.pi ^ 6 / 720 * u ^ 4 ≤ 962 / 720 * 0.0256 := by
        have hpi6_nn : 0 ≤ Real.pi ^ 6 / 720 := by positivity
        have hu4_nn : 0 ≤ u ^ 4 := by positivity
        nlinarith
      have hinner :
          0 ≤ (5 - Real.pi ^ 2 / 2) + (Real.pi ^ 4 / 24 - 4) * u ^ 2 -
            Real.pi ^ 6 / 720 * u ^ 4 := by linarith
      exact mul_nonneg (sq_nonneg u) hinner
    have halg : (1 - (Real.pi * u) ^ 2 / 2 + (Real.pi * u) ^ 4 / 24 - (Real.pi * u) ^ 6 / 720) -
        (1 - 5 * u ^ 2 + 4 * u ^ 4) =
        u ^ 2 * ((5 - Real.pi ^ 2 / 2) + (Real.pi ^ 4 / 24 - 4) * u ^ 2 -
          Real.pi ^ 6 / 720 * u ^ 4) := by ring
    linarith

private theorem bhmt_pair_lower_bound {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    8 / Real.pi ^ 2 ≤
      Real.sin (Real.pi * r) ^ 2 / (Real.pi * r) ^ 2 +
        Real.sin (Real.pi * (1 - r)) ^ 2 / (Real.pi * (1 - r)) ^ 2 := by
  have hcore : ∀ t : ℝ, 0 < t → t ≤ 2⁻¹ →
      8 / Real.pi ^ 2 ≤
        Real.sin (Real.pi * t) ^ 2 / (Real.pi * t) ^ 2 +
          Real.sin (Real.pi * (1 - t)) ^ 2 / (Real.pi * (1 - t)) ^ 2 := by
    intro t ht0 ht1
    have hsym : Real.sin (Real.pi * (1 - t)) = Real.sin (Real.pi * t) := by
      rw [show Real.pi * (1 - t) = Real.pi - Real.pi * t by ring, Real.sin_pi_sub]
    rw [hsym]
    set s : ℝ := t * (1 - t)
    have hs_pos : 0 < s := by dsimp [s]; nlinarith
    have hs_le : s ≤ 4⁻¹ := by dsimp [s]; nlinarith [sq_nonneg (t - 2⁻¹)]
    have hsin_lb : s * (3 + 4 * s) ≤ Real.sin (Real.pi * t) :=
      bhmt_sin_lower_bound (le_of_lt ht0) ht1
    have hsin_sq : (s * (3 + 4 * s)) ^ 2 ≤ Real.sin (Real.pi * t) ^ 2 := by
      have hnn : 0 ≤ s * (3 + 4 * s) := by positivity
      nlinarith
    have hcomb :
        Real.sin (Real.pi * t) ^ 2 / (Real.pi * t) ^ 2 +
          Real.sin (Real.pi * t) ^ 2 / (Real.pi * (1 - t)) ^ 2 =
        Real.sin (Real.pi * t) ^ 2 * (1 - 2 * s) / (Real.pi ^ 2 * s ^ 2) := by
      have hpi0 : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
      have ht0' : t ≠ 0 := ne_of_gt ht0
      have ht1' : 1 - t ≠ 0 := by linarith
      have hs0 : s ≠ 0 := ne_of_gt hs_pos
      field_simp [hpi0, ht0', ht1', hs0]
      dsimp [s]; ring
    rw [hcomb]
    have hpoly : 8 ≤ (3 + 4 * s) ^ 2 * (1 - 2 * s) := by
      have hid : (3 + 4 * s) ^ 2 * (1 - 2 * s) - 8 = (1 - 4 * s) * (1 + 10 * s + 8 * s ^ 2) := by
        ring
      have hnn : 0 ≤ (1 - 4 * s) * (1 + 10 * s + 8 * s ^ 2) :=
        mul_nonneg (by linarith) (by positivity)
      linarith
    have hdenom_pos : 0 < Real.pi ^ 2 * s ^ 2 := by positivity
    rw [div_le_div_iff₀ (by positivity) hdenom_pos]
    have h12 : 0 ≤ 1 - 2 * s := by linarith
    have hstep1 :
        8 * (Real.pi ^ 2 * s ^ 2) ≤ (s * (3 + 4 * s)) ^ 2 * (1 - 2 * s) * Real.pi ^ 2 := by
      have halg : (s * (3 + 4 * s)) ^ 2 * (1 - 2 * s) * Real.pi ^ 2 =
          ((3 + 4 * s) ^ 2 * (1 - 2 * s)) * (Real.pi ^ 2 * s ^ 2) := by ring
      rw [halg]
      exact mul_le_mul_of_nonneg_right hpoly (le_of_lt hdenom_pos)
    have hstep2 :
        (s * (3 + 4 * s)) ^ 2 * (1 - 2 * s) * Real.pi ^ 2 ≤
          Real.sin (Real.pi * t) ^ 2 * (1 - 2 * s) * Real.pi ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsin_sq h12) (sq_nonneg Real.pi)
    exact le_trans hstep1 hstep2
  by_cases hle : r ≤ 2⁻¹
  · exact hcore r hr0 hle
  · have h := hcore (1 - r) (by linarith) (by linarith)
    rw [show 1 - (1 - r) = r by ring, add_comm] at h
    exact h

private theorem abs_sin_sq_sub_le (α β : ℝ) :
    |Real.sin α ^ 2 - Real.sin β ^ 2| ≤ |α - β| := by
  have hid : Real.sin α ^ 2 - Real.sin β ^ 2 = Real.sin (α - β) * Real.sin (α + β) := by
    rw [Real.sin_sub, Real.sin_add]
    have h1 : Real.cos α ^ 2 = 1 - Real.sin α ^ 2 := by linarith [Real.sin_sq_add_cos_sq α]
    have h2 : Real.cos β ^ 2 = 1 - Real.sin β ^ 2 := by linarith [Real.sin_sq_add_cos_sq β]
    nlinarith
  rw [hid, abs_mul]
  calc
    |Real.sin (α - β)| * |Real.sin (α + β)| ≤ |α - β| * 1 :=
      mul_le_mul (Real.abs_sin_le_abs) (Real.abs_sin_le_one _) (abs_nonneg _) (abs_nonneg _)
    _ = |α - β| := mul_one _

/-- **Brassard–Høyer–Mosca–Tapp (BHMT) Quantum Amplitude Estimation**:
given a normalized state $|\psi\rangle$ and orthogonal projector $\Pi$ with target amplitude
$a = \langle\psi|\Pi|\psi\rangle$, running phase estimation with $M \ge 1$ grid points ($M - 1$
controlled calls to $Q$) outputs $y \in \mathrm{ZMod}\,M$ such that
$|\sin^2(\pi y / M) - a| \le \pi / M$ with probability at least $8 / \pi^2 > 4 / 5$. -/
theorem bhmt_amplitude_estimation (M : ℕ) [NeZero M] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1)
    {P : Matrix ι ι ℂ} (hHerm : P.IsHermitian) (hIdem : P * P = P) :
    let a : ℝ := (star ψ.ofLp ⬝ᵥ (P *ᵥ ψ.ofLp)).re
    (4 / 5 : ℝ) < 8 / Real.pi ^ 2 ∧
      8 / Real.pi ^ 2 ≤
        ∑ y ∈ Finset.univ.filter (fun y : ZMod M => |qaeEstimate M y - a| ≤ Real.pi / (M : ℝ)),
          qaeProb M ψ P y := by
  intro a
  have hpi_gt45 : (4 / 5 : ℝ) < 8 / Real.pi ^ 2 := by
    have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  refine ⟨hpi_gt45, ?_⟩
  let S : Finset (ZMod M) :=
    Finset.univ.filter (fun y : ZMod M => |qaeEstimate M y - a| ≤ Real.pi / (M : ℝ))
  obtain ⟨_, _, _, ha_ge, ha_le⟩ := proj_expect_bounds hψ hHerm hIdem
  change 0 ≤ a at ha_ge
  change a ≤ 1 at ha_le
  let θ : ℝ := Real.arcsin (Real.sqrt a)
  have hθ_ge : 0 ≤ θ := Real.arcsin_nonneg.mpr (Real.sqrt_nonneg a)
  have hθ_le : θ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hsin_sq : Real.sin θ ^ 2 = a := by
    rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg a]) (by rw [Real.sqrt_le_one]; exact ha_le),
      Real.sq_sqrt ha_ge]
  let ω : ℝ := θ / Real.pi
  have hω_ge : 0 ≤ ω := div_nonneg hθ_ge (le_of_lt Real.pi_pos)
  have hω_le : ω ≤ 2⁻¹ := by
    dsimp [ω]
    rw [div_le_iff₀ Real.pi_pos]
    linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hS_neg : ∀ y : ZMod M, y ∈ S ↔ -y ∈ S := by
    intro y
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, qaeEstimate_neg]
  have hsum_sym :
      ∑ y ∈ S, qaeProb M ψ P y =
        ∑ y ∈ S, dirichletProb M (ω - (y.val : ℝ) / (M : ℝ)) := by
    simp_rw [qaeProb_eq_dirichlet M hψ hHerm hIdem, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hinv :
        ∑ y ∈ S, dirichletProb M (-ω - (y.val : ℝ) / (M : ℝ)) =
          ∑ y ∈ S, dirichletProb M (ω - (y.val : ℝ) / (M : ℝ)) := by
      refine Finset.sum_bij (fun y _ => -y)
        (fun y hy => (hS_neg y).mp hy)
        (fun y₁ _ y₂ _ h => neg_injective h)
        (fun y hy => ⟨-y, (hS_neg (-y)).mpr (by simpa using hy), neg_neg y⟩)
        (fun y _ => ?_)
      rw [← dirichletProb_neg]
      have harg : -(-ω - (y.val : ℝ) / (M : ℝ)) = ω + (y.val : ℝ) / (M : ℝ) := by ring
      rw [harg]
      by_cases hy : y = 0
      · subst hy; simp
      · have hpos : 0 < y.val := Nat.pos_of_ne_zero fun h0 => hy (by
          rw [← ZMod.natCast_zmod_val y, h0, Nat.cast_zero])
        have hlt : y.val < M := y.val_lt
        have hneg_val : (-y).val = M - y.val := by
          have hcast : ((-y : ZMod M) : ZMod M) = ((M - y.val : ℕ) : ZMod M) := by
            rw [Nat.cast_sub (le_of_lt hlt), ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
          rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        rw [hneg_val, Nat.cast_sub (le_of_lt hlt)]
        have hshift : ω + (y.val : ℝ) / (M : ℝ) =
            (ω - ((M : ℝ) - (y.val : ℝ)) / (M : ℝ)) + (1 : ℤ) := by
          push_cast; field_simp [ne_of_gt hM_pos]; ring
        rw [hshift, dirichletProb_add_int]
    rw [hinv]
    ring
  rw [hsum_sym]
  by_cases hM1 : M = 1
  · subst hM1
    have h0S : (0 : ZMod 1) ∈ S := by
      dsimp only [S]
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [qaeEstimate, ZMod.val_zero, Nat.cast_zero, mul_zero, Real.sin_zero,
        zero_pow (by norm_num : 2 ≠ 0), zero_sub, abs_neg, abs_of_nonneg ha_ge, Nat.cast_one,
        div_one]
      linarith [Real.pi_gt_three]
    have hle := Finset.single_le_sum (fun y _ => dirichletProb_nonneg 1 (ω - (y.val : ℝ) / 1)) h0S
    have hdir1 : dirichletProb 1 (ω - ((0 : ZMod 1).val : ℝ) / 1) = 1 := by
      unfold dirichletProb
      simp
    have h8le1 : 8 / Real.pi ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [Real.pi_gt_three]
    linarith
  · have hM2 : 2 ≤ M := by have := NeZero.pos M; omega
    let k : ℕ := Nat.floor ((M : ℝ) * ω)
    have hk_le : (k : ℝ) ≤ (M : ℝ) * ω := Nat.floor_le (by positivity)
    have hk_lt : (M : ℝ) * ω < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hk_lt_M : k < M := by
      have : (k : ℝ) < (M : ℝ) := by nlinarith
      exact_mod_cast this
    by_cases hint : (k : ℝ) = (M : ℝ) * ω
    · let y₁ : ZMod M := (k : ℕ)
      have hy1_val : y₁.val = k := ZMod.val_natCast_of_lt hk_lt_M
      have hy1_S : y₁ ∈ S := by
        dsimp only [S]
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [qaeEstimate, hy1_val]
        have harg : Real.pi * (k : ℝ) / (M : ℝ) = θ := by
          rw [hint]; dsimp [ω]; field_simp [ne_of_gt Real.pi_pos, ne_of_gt hM_pos]
        rw [harg, hsin_sq, sub_self, abs_zero]
        positivity
      have hdir : dirichletProb M (ω - (y₁.val : ℝ) / (M : ℝ)) = 1 := by
        rw [hy1_val, hint, mul_div_cancel_left₀ _ (ne_of_gt hM_pos), sub_self]
        simpa using dirichletProb_int M 0
      have hle := Finset.single_le_sum
        (fun y _ => dirichletProb_nonneg M (ω - (y.val : ℝ) / (M : ℝ))) hy1_S
      have h8le1 : 8 / Real.pi ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith [Real.pi_gt_three]
      linarith
    · let r : ℝ := (M : ℝ) * ω - (k : ℝ)
      have hr_pos : 0 < r :=
        lt_of_le_of_ne (by dsimp [r]; linarith) (fun h => hint (by dsimp [r] at h; linarith))
      have hr_lt : r < 1 := by dsimp [r]; linarith
      have h1mr_pos : 0 < 1 - r := by linarith
      have hk1_lt_M : k + 1 < M := by
        by_cases hM2eq : M = 2
        · have hlt1 : (2 : ℝ) * ω < 1 := by
            by_contra hge
            push Not at hge
            have hω_eq : ω = 2⁻¹ := by linarith
            have hk1 : k = 1 := by
              dsimp [k]; rw [hM2eq, hω_eq]; norm_num
            exact hint (by rw [hk1, hM2eq, hω_eq]; norm_num)
          have hk0 : k = 0 := by
            have : (k : ℝ) < 1 := by rw [hM2eq] at hk_le; push_cast at hk_le; linarith
            exact Nat.lt_one_iff.mp (by exact_mod_cast this)
          omega
        · have hM3 : 3 ≤ M := by omega
          have hk_half : (k : ℝ) ≤ (M : ℝ) / 2 := by nlinarith
          have : ((k + 1 : ℕ) : ℝ) < (M : ℝ) := by
            push_cast
            have : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM3
            linarith
          exact_mod_cast this
      let y₁ : ZMod M := (k : ℕ)
      let y₂ : ZMod M := ((k + 1 : ℕ) : ZMod M)
      have hy1_val : y₁.val = k := ZMod.val_natCast_of_lt hk_lt_M
      have hy2_val : y₂.val = k + 1 := ZMod.val_natCast_of_lt hk1_lt_M
      have hy_ne : y₁ ≠ y₂ := fun h => by
        have := congrArg ZMod.val h; rw [hy1_val, hy2_val] at this; omega
      have hy1_S : y₁ ∈ S := by
        dsimp only [S]
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [qaeEstimate, hy1_val, ← hsin_sq]
        have h1 := abs_sin_sq_sub_le (Real.pi * (k : ℝ) / (M : ℝ)) θ
        have hdiff : Real.pi * (k : ℝ) / (M : ℝ) - θ = -(Real.pi * r / (M : ℝ)) := by
          dsimp [r, ω]; field_simp [ne_of_gt Real.pi_pos, ne_of_gt hM_pos]; ring
        rw [hdiff, abs_neg, abs_of_pos (div_pos (mul_pos Real.pi_pos hr_pos) hM_pos)] at h1
        have h2 : Real.pi * r / (M : ℝ) ≤ Real.pi / (M : ℝ) := by
          rw [div_le_div_iff_of_pos_right hM_pos]; nlinarith [Real.pi_pos]
        exact le_trans h1 h2
      have hy2_S : y₂ ∈ S := by
        dsimp only [S]
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [qaeEstimate, hy2_val, ← hsin_sq]
        have h1 := abs_sin_sq_sub_le (Real.pi * ((k + 1 : ℕ) : ℝ) / (M : ℝ)) θ
        have hdiff : Real.pi * ((k + 1 : ℕ) : ℝ) / (M : ℝ) - θ = Real.pi * (1 - r) / (M : ℝ) := by
          dsimp [r, ω]; push_cast; field_simp [ne_of_gt Real.pi_pos, ne_of_gt hM_pos]; ring
        rw [hdiff, abs_of_pos (div_pos (mul_pos Real.pi_pos h1mr_pos) hM_pos)] at h1
        have h2 : Real.pi * (1 - r) / (M : ℝ) ≤ Real.pi / (M : ℝ) := by
          rw [div_le_div_iff_of_pos_right hM_pos]; nlinarith [Real.pi_pos]
        exact le_trans h1 h2
      have hpair_le :
          dirichletProb M (ω - (y₁.val : ℝ) / (M : ℝ)) +
            dirichletProb M (ω - (y₂.val : ℝ) / (M : ℝ)) ≤
            ∑ y ∈ S, dirichletProb M (ω - (y.val : ℝ) / (M : ℝ)) := by
        have hsub : ({y₁, y₂} : Finset (ZMod M)) ⊆ S := by
          intro y hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl <;> assumption
        calc
          dirichletProb M (ω - (y₁.val : ℝ) / (M : ℝ)) +
              dirichletProb M (ω - (y₂.val : ℝ) / (M : ℝ))
            = ∑ y ∈ ({y₁, y₂} : Finset (ZMod M)), dirichletProb M (ω - (y.val : ℝ) / (M : ℝ)) := by
              rw [Finset.sum_pair hy_ne]
          _ ≤ ∑ y ∈ S, dirichletProb M (ω - (y.val : ℝ) / (M : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => dirichletProb_nonneg _ _
      have harg1 : ω - (y₁.val : ℝ) / (M : ℝ) = r / (M : ℝ) := by
        rw [hy1_val]; dsimp [r]; field_simp [ne_of_gt hM_pos]
      have harg2 : ω - (y₂.val : ℝ) / (M : ℝ) = -((1 - r) / (M : ℝ)) := by
        rw [hy2_val]; dsimp [r]; push_cast; field_simp [ne_of_gt hM_pos]; ring
      have hd1 : Real.sin (Real.pi * r) ^ 2 / (Real.pi * r) ^ 2 ≤
          dirichletProb M (r / (M : ℝ)) := by
        have hlt_pi : Real.pi * (r / (M : ℝ)) < Real.pi := by
          have : r / (M : ℝ) < 1 := by
            rw [div_lt_one hM_pos]
            have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
            linarith
          nlinarith [Real.pi_pos]
        have hsin_pos : 0 < Real.sin (Real.pi * (r / (M : ℝ))) :=
          Real.sin_pos_of_pos_of_lt_pi (by positivity) hlt_pi
        rw [dirichletProb_eq_sin_div M (ne_of_gt hsin_pos)]
        rw [show Real.pi * (M : ℝ) * (r / (M : ℝ)) = Real.pi * r by
          field_simp [ne_of_gt hM_pos]]
        have hsin_le : Real.sin (Real.pi * (r / (M : ℝ))) ≤ Real.pi * (r / (M : ℝ)) :=
          Real.sin_le (by positivity)
        have hden_le : (M : ℝ) ^ 2 * Real.sin (Real.pi * (r / (M : ℝ))) ^ 2 ≤
            (Real.pi * r) ^ 2 := by
          have hsq : Real.sin (Real.pi * (r / (M : ℝ))) ^ 2 ≤ (Real.pi * (r / (M : ℝ))) ^ 2 := by
            nlinarith
          have hmul := mul_le_mul_of_nonneg_left hsq (sq_nonneg (M : ℝ))
          convert hmul using 1
          field_simp [ne_of_gt hM_pos]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden_le
      have hd2 : Real.sin (Real.pi * (1 - r)) ^ 2 / (Real.pi * (1 - r)) ^ 2 ≤
          dirichletProb M (-((1 - r) / (M : ℝ))) := by
        rw [dirichletProb_neg]
        have hlt_pi : Real.pi * ((1 - r) / (M : ℝ)) < Real.pi := by
          have : (1 - r) / (M : ℝ) < 1 := by
            rw [div_lt_one hM_pos]
            have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
            linarith
          nlinarith [Real.pi_pos]
        have hsin_pos : 0 < Real.sin (Real.pi * ((1 - r) / (M : ℝ))) :=
          Real.sin_pos_of_pos_of_lt_pi (by positivity) hlt_pi
        rw [dirichletProb_eq_sin_div M (ne_of_gt hsin_pos)]
        rw [show Real.pi * (M : ℝ) * ((1 - r) / (M : ℝ)) = Real.pi * (1 - r) by
          field_simp [ne_of_gt hM_pos]]
        have hsin_le : Real.sin (Real.pi * ((1 - r) / (M : ℝ))) ≤ Real.pi * ((1 - r) / (M : ℝ)) :=
          Real.sin_le (by positivity)
        have hden_le : (M : ℝ) ^ 2 * Real.sin (Real.pi * ((1 - r) / (M : ℝ))) ^ 2 ≤
            (Real.pi * (1 - r)) ^ 2 := by
          have hsq : Real.sin (Real.pi * ((1 - r) / (M : ℝ))) ^ 2 ≤
              (Real.pi * ((1 - r) / (M : ℝ))) ^ 2 := by nlinarith
          have hmul := mul_le_mul_of_nonneg_left hsq (sq_nonneg (M : ℝ))
          convert hmul using 1
          field_simp [ne_of_gt hM_pos]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden_le
      rw [harg1, harg2] at hpair_le
      linarith [bhmt_pair_lower_bound hr_pos hr_lt]

end Papers.arxiv_2412_03109
