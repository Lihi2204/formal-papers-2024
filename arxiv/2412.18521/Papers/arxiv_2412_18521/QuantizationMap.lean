module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Romain Murenzi, Aidan Zlotak, Jean Pierre
   Gazeau, "Weyl-Heisenberg covariant quantization for the discrete torus", arXiv:2412.18521
   (v1), https://arxiv.org/abs/2412.18521v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_18521.QuantizationOperators

/-!
# Symplectic DFT, Quantization Map, Covariance, and Specializations

Formalization of Sections 4.2–4.4 (`\label{genform}`, lines 859–1065) of *Weyl-Heisenberg
covariant quantization for the discrete torus* (`arXiv:2412.18521v1`) inside
`namespace Papers.arxiv_2412_18521`, under standard Lean axioms.

## Main declarations

* `phaseParityOp`, `symplecticDFT`, `conjSymplecticDFT`: $\mathsf{P}_2$, $F_s, \overline{F_s}$,
  involutions, and $\overline{F_s} F_s = F_s \overline{F_s} = \mathsf{P}_2$.
* `quantMap`, `quantMapOdd`: $A^{\mathfrak{w}}_f$, Weyl expansions, kernels, normalization
  (`quantMap_one`), and covariance (`quantMap_covariant`, `heisenbergRepZ_conj_quantMap`).
* Separable, momentum-only, and position-only quantizations (`conjSymplecticDFT_sep`,
  `quantMap_sep_kernel`, `conjSymplecticDFT_momentum`,
  `conjSymplecticDFT_momentum_eq_unitaryDFT`, `quantMap_momentum_kernel`,
  `quantMap_momentum_eq_sum_cyclicConv`, `conjSymplecticDFT_position`,
  `quantMap_position_kernel`, `quantMap_position_apply`, `quantMap_position_eq_cyclicConv`).
* Probability quantizations & density operators (`generalQuantMap`, `isDensityOperator_quantMap`,
  `isDensityOperator_quantMap_iff`, `isDensityOperator_quantMap_csWeight`).

## Source correspondence & errata notes

* Eq. (882) uses `quantKernel` (all $d \ge 1$) and `quantKernelOdd` (odd $d$); Eqs. (1001)–(1008)
  yield `fourierVec d k` ($e^d_k$, repaired from $e^d_{-k}$) via `ZMod.dft`; Eq. (1033) carries
  prefactor $d^{-1/2}$; Eq. (1051) $\sum_n f(m, n) = 1$ gives $d^{-1} \sum_{(m,n)} f(m, n) = 1$.
-/

@[expose] public section

namespace Papers.arxiv_2412_18521

open scoped BigOperators InnerProductSpace ComplexConjugate ZMod

private lemma inv_sqrt_mul_inv_sqrt (d : ℕ) :
    (Real.sqrt d : ℂ)⁻¹ * (Real.sqrt d : ℂ)⁻¹ = (d : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg d),
    Complex.ofReal_natCast]

private lemma dft_const_one (d : ℕ) [NeZero d] (m : ZMod d) :
    𝓕 (fun _ : ZMod d ↦ (1 : ℂ)) m = if m = 0 then (d : ℂ) else 0 := by
  rw [ZMod.dft_apply, show (∑ j : ZMod d, ZMod.stdAddChar (-(j * m)) • (1 : ℂ)) =
    ∑ j : ZMod d, ZMod.stdAddChar ((-m) * j) from
      Finset.sum_congr rfl fun j _ ↦ by rw [smul_eq_mul, mul_one, mul_comm j m, neg_mul],
    sum_stdAddChar_mul]; simp

private lemma isPositive_smul_of_re_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {c : ℂ} (hre : 0 ≤ c.re) (him : c.im = 0) {T : E →ₗ[ℂ] E}
    (hT : T.IsPositive) : (c • T).IsPositive := by
  rw [LinearMap.isPositive_iff_complex] at hT ⊢; intro x; obtain ⟨hEq, hNonneg⟩ := hT x
  simp only [RCLike.re_to_complex] at hEq hNonneg ⊢
  rw [LinearMap.smul_apply, inner_smul_left, Complex.conj_eq_iff_im.mpr him]
  rw [show c * ⟪T x, x⟫_ℂ = ((c.re * (⟪T x, x⟫_ℂ).re : ℝ) : ℂ) from by
    have hcre : (c.re : ℂ) = c := Complex.ext rfl him.symm
    conv_lhs => rw [← hcre, ← hEq, ← Complex.ofReal_mul], Complex.ofReal_re]
  exact ⟨rfl, mul_nonneg hre hNonneg⟩

private lemma conj_unit_smul_op {d : ℕ} [NeZero d] (u : ℂ) (hu : u * star u = 1)
    (U A : EuclideanSpace ℂ (ZMod d) →ₗ[ℂ] EuclideanSpace ℂ (ZMod d)) :
    (u • U) ∘ₗ A ∘ₗ (u • U).adjoint = U ∘ₗ A ∘ₗ U.adjoint := by
  rw [map_smulₛₗ, starRingEnd_apply]; simp_rw [← Module.End.mul_eq_comp]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm (star u) u, hu, one_smul]

private lemma exp_I_mul_star (r : ℝ) :
    Complex.exp ((r : ℂ) * Complex.I) * star (Complex.exp ((r : ℂ) * Complex.I)) = 1 := by
  change _ * starRingEnd ℂ _ = 1
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]; simp

private lemma inv_sum_eq_one_of_sum_snd {d : ℕ} [NeZero d] {f : ZMod d × ZMod d → ℂ}
    (hmarg : ∀ m : ZMod d, ∑ n : ZMod d, f (m, n) = 1) :
    (d : ℂ)⁻¹ * ∑ p : ZMod d × ZMod d, f p = 1 := by
  rw [Fintype.sum_prod_type]; simp_rw [hmarg]
  simp [inv_mul_cancel₀ (Nat.cast_ne_zero (R := ℂ).mpr (NeZero.ne d))]

/-! ### Phase Parity and Symplectic Discrete Fourier Transforms (Eqs. 887–896) -/

section SymplecticDFT

/-- Phase-space parity reflection $(\mathsf{P}_2 f)(m, n) = f(-m, -n)$ (Eq. 896). -/
def phaseParityOp (d : ℕ) (f : ZMod d × ZMod d → ℂ) (q : ZMod d × ZMod d) : ℂ := f (-q.1, -q.2)
/-- Definitional formula for `phaseParityOp`. -/
theorem phaseParityOp_def (d : ℕ) (f : ZMod d × ZMod d → ℂ) :
    phaseParityOp d f = fun q ↦ f (-q.1, -q.2) := rfl
/-- Pointwise evaluation of `phaseParityOp`. -/
@[simp, grind =] theorem phaseParityOp_apply (d : ℕ) (f : ZMod d × ZMod d → ℂ)
    (q : ZMod d × ZMod d) : phaseParityOp d f q = f (-q.1, -q.2) := rfl
/-- `phaseParityOp d` is an involution: $\mathsf{P}_2^2 = \mathbbm{1}$. -/
theorem phaseParityOp_involutive (d : ℕ) (f : ZMod d × ZMod d → ℂ) :
    phaseParityOp d (phaseParityOp d f) = f := by ext ⟨m, n⟩; simp

/-- Symplectic discrete Fourier transform $F_s[f](m, n)$ (Eq. 887). -/
noncomputable def symplecticDFT (d : ℕ) [NeZero d] (f : ZMod d × ZMod d → ℂ)
    (q : ZMod d × ZMod d) : ℂ :=
  (d : ℂ)⁻¹ * ∑ p : ZMod d × ZMod d, f p * ZMod.stdAddChar (-(p.1 * q.2 - q.1 * p.2))
/-- Definitional formula for `symplecticDFT`. -/
theorem symplecticDFT_def (d : ℕ) [NeZero d] (f : ZMod d × ZMod d → ℂ) :
    symplecticDFT d f = fun q ↦
      (d : ℂ)⁻¹ * ∑ p : ZMod d × ZMod d, f p * ZMod.stdAddChar (-(p.1 * q.2 - q.1 * p.2)) := rfl

/-- Conjugate symplectic discrete Fourier transform $\overline{F_s}[f](m, n)$ (Eq. 891). -/
noncomputable def conjSymplecticDFT (d : ℕ) [NeZero d] (f : ZMod d × ZMod d → ℂ)
    (q : ZMod d × ZMod d) : ℂ :=
  (d : ℂ)⁻¹ * ∑ p : ZMod d × ZMod d, f p * ZMod.stdAddChar (p.1 * q.2 - q.1 * p.2)
/-- Definitional formula for `conjSymplecticDFT`. -/
theorem conjSymplecticDFT_def (d : ℕ) [NeZero d] (f : ZMod d × ZMod d → ℂ) :
    conjSymplecticDFT d f = fun q ↦
      (d : ℂ)⁻¹ * ∑ p : ZMod d × ZMod d, f p * ZMod.stdAddChar (p.1 * q.2 - q.1 * p.2) := rfl

section
variable {d : ℕ} [NeZero d]

/-- Pointwise evaluation of `symplecticDFT`. -/
@[simp, grind =] theorem symplecticDFT_apply (f : ZMod d × ZMod d → ℂ) (q : ZMod d × ZMod d) :
    symplecticDFT d f q =
      (d : ℂ)⁻¹ * ∑ p : ZMod d × ZMod d, f p * ZMod.stdAddChar (-(p.1 * q.2 - q.1 * p.2)) := rfl
/-- Pointwise evaluation of `conjSymplecticDFT`. -/
@[simp, grind =] theorem conjSymplecticDFT_apply (f : ZMod d × ZMod d → ℂ)
    (q : ZMod d × ZMod d) : conjSymplecticDFT d f q =
      (d : ℂ)⁻¹ * ∑ p : ZMod d × ZMod d, f p * ZMod.stdAddChar (p.1 * q.2 - q.1 * p.2) := rfl

private lemma symplectic_kernel_comp (ε₁ ε₂ : ZMod d) (hε₁ : ε₁ * ε₁ = 1)
    (f : ZMod d × ZMod d → ℂ) (a b : ZMod d) :
    (d : ℂ)⁻¹ * ∑ q : ZMod d × ZMod d, ((d : ℂ)⁻¹ * ∑ p : ZMod d × ZMod d,
        f p * ZMod.stdAddChar (ε₁ * (p.1 * q.2 - q.1 * p.2))) *
        ZMod.stdAddChar (ε₂ * (q.1 * b - a * q.2)) = f ((ε₁ * ε₂) * a, (ε₁ * ε₂) * b) := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  rw [show (∑ q : ZMod d × ZMod d, ((d : ℂ)⁻¹ * ∑ p : ZMod d × ZMod d,
      f p * ZMod.stdAddChar (ε₁ * (p.1 * q.2 - q.1 * p.2))) *
      ZMod.stdAddChar (ε₂ * (q.1 * b - a * q.2))) = (d : ℂ)⁻¹ * ∑ p : ZMod d × ZMod d, f p *
        ((∑ m : ZMod d, ZMod.stdAddChar ((ε₂ * b - ε₁ * p.2) * m)) *
          (∑ n : ZMod d, ZMod.stdAddChar ((ε₁ * p.1 - ε₂ * a) * n))) from by
    simp_rw [mul_assoc (d : ℂ)⁻¹, ← Finset.mul_sum, Finset.sum_mul]; congr 1
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Fintype.sum_prod_type]; simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [mul_assoc (f p), show ZMod.stdAddChar (ε₁ * (p.1 * n - m * p.2)) *
        ZMod.stdAddChar (ε₂ * (m * b - a * n)) = ZMod.stdAddChar ((ε₂ * b - ε₁ * p.2) * m) *
          ZMod.stdAddChar ((ε₁ * p.1 - ε₂ * a) * n) from by
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]; congr 1; ring],
    ← mul_assoc]; simp_rw [sum_stdAddChar_mul]
  have h1 (p₂ : ZMod d) : ε₂ * b - ε₁ * p₂ = 0 ↔ p₂ = (ε₁ * ε₂) * b :=
    ⟨fun h ↦ by linear_combination -(p₂ * hε₁ + ε₁ * h),
     fun h ↦ by rw [h]; linear_combination -b * ε₂ * hε₁⟩
  have h2 (p₁ : ZMod d) : ε₁ * p₁ - ε₂ * a = 0 ↔ p₁ = (ε₁ * ε₂) * a :=
    ⟨fun h ↦ by linear_combination -(p₁ * hε₁ - ε₁ * h),
     fun h ↦ by rw [h]; linear_combination a * ε₂ * hε₁⟩
  rw [Finset.sum_eq_single (((ε₁ * ε₂) * a, (ε₁ * ε₂) * b))]
  · simp only [(h1 _).mpr rfl, (h2 _).mpr rfl, ↓reduceIte]; field_simp [hd]
  · intro p _ hp; by_cases hp2 : p.2 = (ε₁ * ε₂) * b
    · simp [mt (h2 p.1).mp (fun hp1 ↦ hp (Prod.ext hp1 hp2))]
    · simp [mt (h1 p.2).mp hp2]
  · exact fun hm ↦ absurd (Finset.mem_univ _) hm

/-- `symplecticDFT d` is an involution: $F_s^2 = \mathbbm{1}$ (Eq. 893). -/
theorem symplecticDFT_symplecticDFT (f : ZMod d × ZMod d → ℂ) :
    symplecticDFT d (symplecticDFT d f) = f := by
  ext ⟨a, b⟩; simpa only [symplecticDFT_apply, neg_mul, one_mul, neg_neg] using
    symplectic_kernel_comp (d := d) (-1) (-1) (by ring) f a b
/-- `conjSymplecticDFT d` is an involution: $\overline{F_s}^2 = \mathbbm{1}$ (Eq. 893). -/
theorem conjSymplecticDFT_conjSymplecticDFT (f : ZMod d × ZMod d → ℂ) :
    conjSymplecticDFT d (conjSymplecticDFT d f) = f := by
  ext ⟨a, b⟩; simpa only [conjSymplecticDFT_apply, one_mul] using
    symplectic_kernel_comp (d := d) 1 1 (by ring) f a b
/-- Composition $\overline{F_s} \circ F_s = \mathsf{P}_2$ (Eq. 895). -/
theorem conjSymplecticDFT_symplecticDFT (f : ZMod d × ZMod d → ℂ) :
    conjSymplecticDFT d (symplecticDFT d f) = phaseParityOp d f := by
  ext ⟨a, b⟩; simpa only [conjSymplecticDFT_apply, symplecticDFT_apply, neg_mul, one_mul,
    mul_one, phaseParityOp_apply] using symplectic_kernel_comp (d := d) (-1) 1 (by ring) f a b
/-- Composition $F_s \circ \overline{F_s} = \mathsf{P}_2$ (Eq. 895). -/
theorem symplecticDFT_conjSymplecticDFT (f : ZMod d × ZMod d → ℂ) :
    symplecticDFT d (conjSymplecticDFT d f) = phaseParityOp d f := by
  ext ⟨a, b⟩; simpa only [symplecticDFT_apply, conjSymplecticDFT_apply, one_mul, neg_mul,
    phaseParityOp_apply] using symplectic_kernel_comp (d := d) 1 (-1) (by ring) f a b

/-- Conjugate symplectic DFT of `1`: $\overline{F_s}[1](m, n) = d\,\delta_{m,0}\delta_{n,0}$
(L923). -/
theorem conjSymplecticDFT_one (m n : ZMod d) :
    conjSymplecticDFT d (fun _ ↦ 1) (m, n) = if m = 0 ∧ n = 0 then (d : ℂ) else 0 := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  rw [conjSymplecticDFT_apply, Fintype.sum_prod_type,
    show (∑ m' : ZMod d, ∑ n' : ZMod d, (1 : ℂ) * ZMod.stdAddChar (m' * n - m * n')) =
      (∑ m' : ZMod d, ZMod.stdAddChar (n * m')) *
        (∑ n' : ZMod d, ZMod.stdAddChar ((-m) * n')) from by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m' _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n' _ ↦ ?_
      rw [one_mul, ← AddChar.map_add_eq_mul]; congr 1; ring,
    sum_stdAddChar_mul, sum_stdAddChar_mul]
  by_cases hm : m = 0 <;> by_cases hn : n = 0 <;> simp [hm, hn, ← mul_assoc, inv_mul_cancel₀ hd]

/-- Symplectic DFT of `1`: $F_s[1](m, n) = d\,\delta_{m,0}\delta_{n,0}$. -/
theorem symplecticDFT_one (m n : ZMod d) :
    symplecticDFT d (fun _ ↦ 1) (m, n) = if m = 0 ∧ n = 0 then (d : ℂ) else 0 := by
  rw [show symplecticDFT d (fun _ ↦ (1 : ℂ)) (m, n) =
      conjSymplecticDFT d (fun _ ↦ 1) (-m, -n) from by
    simp only [symplecticDFT_apply, conjSymplecticDFT_apply]; congr 1
    exact Finset.sum_congr rfl fun p _ ↦ by congr 2; ring, conjSymplecticDFT_one]
  simp only [neg_eq_zero]

/-- Shift equivariance of `conjSymplecticDFT` under phase-space translation by `(m₀, n₀)`. -/
theorem conjSymplecticDFT_shift (f : ZMod d × ZMod d → ℂ) (m₀ n₀ : ZMod d)
    (q : ZMod d × ZMod d) :
    conjSymplecticDFT d (fun p ↦ f (p.1 - m₀, p.2 - n₀)) q =
      ZMod.stdAddChar (-(q.1 * n₀ - m₀ * q.2)) * conjSymplecticDFT d f q := by
  rw [conjSymplecticDFT_apply, conjSymplecticDFT_apply, mul_left_comm (ZMod.stdAddChar _)]
  congr 1; rw [Finset.mul_sum]; refine Fintype.sum_equiv (Equiv.subRight (m₀, n₀)) _ _ fun p ↦ ?_
  simp only [Equiv.subRight_apply, Prod.fst_sub, Prod.snd_sub]
  rw [mul_left_comm (ZMod.stdAddChar _), ← AddChar.map_add_eq_mul]; congr 2; ring

end
end SymplecticDFT

/-! ### Quantization Map $A^{\mathfrak{w}}_f$, Kernels, and Covariance (L865–942) -/

section QuantizationMapSection

/-- Covariant integral quantization map $A^{\mathfrak{w}}_f = d^{-1} \sum_{(m,n)} f(m,n)
\mathsf{M}^{\mathfrak{w}}(m, n)$ on $L^2(\mathbb{Z}_d)$ (Eq. 869). -/
noncomputable def quantMap (d : ℕ) [NeZero d] (w f : ZMod d × ZMod d → ℂ) :
    EuclideanSpace ℂ (ZMod d) →ₗ[ℂ] EuclideanSpace ℂ (ZMod d) :=
  (d : ℂ)⁻¹ • ∑ p : ZMod d × ZMod d, f p • transportQuantOp d w p.1 p.2
/-- Definitional formula for `quantMap`. -/
theorem quantMap_def (d : ℕ) [NeZero d] (w f : ZMod d × ZMod d → ℂ) :
    quantMap d w f = (d : ℂ)⁻¹ • ∑ p : ZMod d × ZMod d, f p • transportQuantOp d w p.1 p.2 :=
  rfl

/-- Odd-dimension modular quantization map using `transportQuantOpOdd`. -/
noncomputable def quantMapOdd (d : ℕ) [NeZero d] (w f : ZMod d × ZMod d → ℂ) :
    EuclideanSpace ℂ (ZMod d) →ₗ[ℂ] EuclideanSpace ℂ (ZMod d) :=
  (d : ℂ)⁻¹ • ∑ p : ZMod d × ZMod d, f p • transportQuantOpOdd d w p.1 p.2
/-- Definitional formula for `quantMapOdd`. -/
theorem quantMapOdd_def (d : ℕ) [NeZero d] (w f : ZMod d × ZMod d → ℂ) :
    quantMapOdd d w f =
      (d : ℂ)⁻¹ • ∑ p : ZMod d × ZMod d, f p • transportQuantOpOdd d w p.1 p.2 := rfl

section
variable {d : ℕ} [NeZero d]

/-- Action of `quantMap d w f` on a vector `ψ`. -/
theorem quantMap_apply (w f : ZMod d × ZMod d → ℂ) (ψ : EuclideanSpace ℂ (ZMod d)) :
    quantMap d w f ψ = (d : ℂ)⁻¹ • ∑ p : ZMod d × ZMod d, f p • transportQuantOp d w p.1 p.2 ψ := by
  simp [quantMap_def]
/-- Action of `quantMapOdd d w f` on a vector `ψ`. -/
theorem quantMapOdd_apply (w f : ZMod d × ZMod d → ℂ) (ψ : EuclideanSpace ℂ (ZMod d)) :
    quantMapOdd d w f ψ =
      (d : ℂ)⁻¹ • ∑ p : ZMod d × ZMod d, f p • transportQuantOpOdd d w p.1 p.2 ψ := by
  simp [quantMapOdd_def]

/-- Weyl expansion $A^{\mathfrak{w}}_f = \mathsf{M}^{\mathfrak{w} \cdot \overline{F_s}[f]}$
(Eq. 907). -/
theorem quantMap_eq_sum_conjSymplecticDFT (w f : ZMod d × ZMod d → ℂ) :
    quantMap d w f = quantOp d (fun p ↦ w p * conjSymplecticDFT d f p) := by
  rw [quantMap_def, quantOp_def]; simp_rw [transportQuantOp_eq_sum, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p' _ ↦ ?_
  rw [conjSymplecticDFT_apply]; simp_rw [Finset.mul_sum]; rw [Finset.sum_smul]
  exact Finset.sum_congr rfl fun p _ ↦ by
    congr 1; rw [show p.1 * p'.2 - p'.1 * p.2 = -(p'.1 * p.2 - p.1 * p'.2) from by ring]; ring

/-- Weyl expansion of `quantMapOdd d w f` via the conjugate symplectic DFT. -/
theorem quantMapOdd_eq_sum_conjSymplecticDFT (w f : ZMod d × ZMod d → ℂ) :
    quantMapOdd d w f = quantOpOdd d (fun p ↦ w p * conjSymplecticDFT d f p) := by
  rw [quantMapOdd_def, quantOpOdd_def]
  simp_rw [transportQuantOpOdd_eq_sum, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p' _ ↦ ?_
  rw [conjSymplecticDFT_apply]; simp_rw [Finset.mul_sum]; rw [Finset.sum_smul]
  exact Finset.sum_congr rfl fun p _ ↦ by
    congr 1; rw [show p.1 * p'.2 - p'.1 * p.2 = -(p'.1 * p.2 - p.1 * p'.2) from by ring]; ring

/-- Integral kernel representation of `quantMap d w f` for all $d \ge 1$ (Eq. 882). -/
theorem quantMap_apply_eq_sum_kernel (w f : ZMod d × ZMod d → ℂ)
    (ψ : EuclideanSpace ℂ (ZMod d)) (l : ZMod d) : quantMap d w f ψ l =
      ∑ l' : ZMod d, quantKernel d (fun p ↦ w p * conjSymplecticDFT d f p) l l' * ψ l' := by
  rw [quantMap_eq_sum_conjSymplecticDFT, quantOp_apply_eq_sum_kernel]

/-- Modular integral kernel representation of `quantMapOdd d w f` for odd $d$ (Eq. 882). -/
theorem quantMapOdd_apply_eq_sum_kernel (hd : Odd d) (w f : ZMod d × ZMod d → ℂ)
    (ψ : EuclideanSpace ℂ (ZMod d)) (l : ZMod d) : quantMapOdd d w f ψ l =
      ∑ l' : ZMod d, quantKernelOdd d (fun p ↦ w p * conjSymplecticDFT d f p) l l' * ψ l' := by
  rw [quantMapOdd_eq_sum_conjSymplecticDFT, quantOpOdd_apply_eq_sum_kernel hd]

/-- Quantization of `1` equals `w (0, 0) • 1` (Eq. 930). -/
theorem quantMap_one (w : ZMod d × ZMod d → ℂ) : quantMap d w (fun _ ↦ 1) = w (0, 0) • 1 := by
  rw [quantMap_eq_sum_conjSymplecticDFT, quantOp_def, Finset.sum_eq_single ((0 : ZMod d), 0)]
  · simp only [conjSymplecticDFT_one, and_self, ↓reduceIte, weylOp_zero_zero, smul_smul]
    congr 1; field_simp [Nat.cast_ne_zero.mpr (NeZero.ne d)]
  · rintro ⟨p₁, p₂⟩ _ hp; rw [conjSymplecticDFT_one,
      ite_eq_right_iff.mpr (fun ⟨h1, h2⟩ ↦ absurd (Prod.ext h1 h2) hp), mul_zero, zero_smul]
  · exact fun hm ↦ absurd (Finset.mem_univ _) hm

/-- When `w (0, 0) = 1`, `quantMap d w (fun _ ↦ 1) = 1` (Eq. 930). -/
theorem quantMap_one_eq_one {w : ZMod d × ZMod d → ℂ} (hw : w (0, 0) = 1) :
    quantMap d w (fun _ ↦ 1) = 1 := by rw [quantMap_one, hw, one_smul]

/-- Odd-dimension quantization of `1` equals `w (0, 0) • 1`. -/
theorem quantMapOdd_one (w : ZMod d × ZMod d → ℂ) :
    quantMapOdd d w (fun _ ↦ 1) = w (0, 0) • 1 := by
  rw [quantMapOdd_eq_sum_conjSymplecticDFT, quantOpOdd_def, Finset.sum_eq_single ((0 : ZMod d), 0)]
  · simp only [conjSymplecticDFT_one, and_self, ↓reduceIte, weylOdd_zero_zero, smul_smul]
    congr 1; field_simp [Nat.cast_ne_zero.mpr (NeZero.ne d)]
  · rintro ⟨p₁, p₂⟩ _ hp; rw [conjSymplecticDFT_one,
      ite_eq_right_iff.mpr (fun ⟨h1, h2⟩ ↦ absurd (Prod.ext h1 h2) hp), mul_zero, zero_smul]
  · exact fun hm ↦ absurd (Finset.mem_univ _) hm

/-- Weyl covariance of `quantMap` (Proposition `qmapV`, Eq. 939):
$U(m_0, n_0) A^{\mathfrak{w}}_f U(m_0, n_0)^\dagger = A^{\mathfrak{w}}_{\mathcal{V} f}$. -/
theorem quantMap_covariant (w f : ZMod d × ZMod d → ℂ) (m₀ n₀ : ZMod d) :
    weylOp d m₀ n₀ ∘ₗ quantMap d w f ∘ₗ (weylOp d m₀ n₀).adjoint =
      quantMap d w (fun p ↦ f (p.1 - m₀, p.2 - n₀)) := by
  rw [quantMap_eq_sum_conjSymplecticDFT, quantMap_eq_sum_conjSymplecticDFT, quantOp_def,
    quantOp_def, ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, smul_mul_assoc,
    mul_smul_comm, Finset.sum_mul, Finset.mul_sum]
  refine congrArg (α := EuclideanSpace ℂ (ZMod d) →ₗ[ℂ] EuclideanSpace ℂ (ZMod d)) _
    (Finset.sum_congr rfl fun p' _ ↦ by
      rw [smul_mul_assoc, mul_smul_comm, ← mul_assoc, weylOp_conj, smul_smul,
        conjSymplecticDFT_shift]; congr 1; ring)

/-- Representation covariance under `heisenbergRepZ` (Proposition `qmapV`, Eq. 939). -/
theorem heisenbergRepZ_conj_quantMap (g : DiscreteHeisenbergZ) (w f : ZMod d × ZMod d → ℂ) :
    heisenbergRepZ d g ∘ₗ quantMap d w f ∘ₗ (heisenbergRepZ d g).adjoint =
      quantMap d w (fun p ↦ f (p.1 - (g.m : ZMod d), p.2 - (g.n : ZMod d))) := by
  let θ : ℝ := (2 * Real.pi * g.s - Real.pi * (g.m : ℝ) * (g.n : ℝ)) / d
  let c : ℂ := Complex.exp ((θ : ℂ) * Complex.I) * star (halfPhase d g.m g.n)
  have hu : heisenbergRepZ d g = c • weylOp d (g.m : ZMod d) (g.n : ZMod d) := by
    rw [heisenbergRepZ_def, weylZ_def, weylOp_def, smul_smul, smul_smul, ← Complex.exp_add,
      show 2 * Real.pi * Complex.I * (g.s : ℂ) / d +
        -Complex.I * Real.pi * (g.m : ℂ) * (g.n : ℂ) / d = (θ : ℂ) * Complex.I from by
          simp only [θ]; push_cast; ring]
    congr 1; dsimp only [c]; rw [mul_assoc, star_halfPhase_mul, mul_one]
  have hunit : c * star c = 1 := by
    simp only [c, star_mul']; rw [mul_mul_mul_comm, exp_I_mul_star θ, star_star,
      star_halfPhase_mul, mul_one]
  rw [hu, conj_unit_smul_op _ hunit, quantMap_covariant]

/-- Weyl covariance of `quantMapOdd`. -/
theorem quantMapOdd_covariant (w f : ZMod d × ZMod d → ℂ) (m₀ n₀ : ZMod d) :
    weylOdd d m₀ n₀ ∘ₗ quantMapOdd d w f ∘ₗ (weylOdd d m₀ n₀).adjoint =
      quantMapOdd d w (fun p ↦ f (p.1 - m₀, p.2 - n₀)) := by
  rw [quantMapOdd_eq_sum_conjSymplecticDFT, quantMapOdd_eq_sum_conjSymplecticDFT, quantOpOdd_def,
    quantOpOdd_def, ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, smul_mul_assoc,
    mul_smul_comm, Finset.sum_mul, Finset.mul_sum]
  refine congrArg (α := EuclideanSpace ℂ (ZMod d) →ₗ[ℂ] EuclideanSpace ℂ (ZMod d)) _
    (Finset.sum_congr rfl fun p' _ ↦ by
      rw [smul_mul_assoc, mul_smul_comm, ← mul_assoc, weylOdd_conj, smul_smul,
        conjSymplecticDFT_shift]; congr 1; ring)

end
end QuantizationMapSection

/-! ### Separable, Momentum-Only, and Position-Only Quantizations (L961–1047) -/

section SpecialQuantizations
variable {d : ℕ} [NeZero d]

/-- Conjugate symplectic DFT of a separable function $f(m, n) = g(m) h(n)$ (Eq. 971). -/
theorem conjSymplecticDFT_sep (g h : ZMod d → ℂ) (m n : ZMod d) :
    conjSymplecticDFT d (fun p ↦ g p.1 * h p.2) (m, n) =
      ((Real.sqrt d : ℂ)⁻¹ * 𝓕 g (-n)) * ((Real.sqrt d : ℂ)⁻¹ * 𝓕 h m) := by
  rw [conjSymplecticDFT_apply, Fintype.sum_prod_type,
    show (∑ m' : ZMod d, ∑ n' : ZMod d, (g m' * h n') * ZMod.stdAddChar (m' * n - m * n')) =
      𝓕 g (-n) * 𝓕 h m from by
      rw [ZMod.dft_apply, ZMod.dft_apply, Finset.sum_mul]; refine Finset.sum_congr rfl fun m' _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n' _ ↦ ?_
      simp only [smul_eq_mul, mul_neg, neg_neg]
      rw [show m' * n - m * n' = m' * n + -(n' * m) from by ring, AddChar.map_add_eq_mul]; ring,
    ← inv_sqrt_mul_inv_sqrt d]; ring

/-- Unitary DFT form of `conjSymplecticDFT_sep` (Eq. 971). -/
theorem conjSymplecticDFT_sep_eq_unitaryDFT (g h : ZMod d → ℂ) (m n : ZMod d) :
    conjSymplecticDFT d (fun p ↦ g p.1 * h p.2) (m, n) =
      ZMod.unitaryDFT d (WithLp.toLp 2 g) (-n) * ZMod.unitaryDFT d (WithLp.toLp 2 h) m := by
  rw [conjSymplecticDFT_sep, ZMod.unitaryDFT_apply, ZMod.unitaryDFT_apply]

/-- Kernel factorization for a separable observable $f(m, n) = g(m) h(n)$ (Eq. 977). -/
theorem quantKernel_sep (w : ZMod d × ZMod d → ℂ) (g h : ZMod d → ℂ) (l l' : ZMod d) :
    quantKernel d (fun p ↦ w p * conjSymplecticDFT d (fun q ↦ g q.1 * h q.2) p) l l' =
      ZMod.unitaryDFT d (WithLp.toLp 2 g) (-(l - l')) *
        quantKernel d (fun p ↦ w p * ZMod.unitaryDFT d (WithLp.toLp 2 h) p.1) l l' := by
  rw [quantKernel_apply, quantKernel_apply, mul_left_comm (ZMod.unitaryDFT _ _ _)]
  congr 1; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [conjSymplecticDFT_sep_eq_unitaryDFT]; ring

/-- Integral kernel representation for a separable observable (Eq. 977). -/
theorem quantMap_sep_kernel (w : ZMod d × ZMod d → ℂ) (g h : ZMod d → ℂ)
    (ψ : EuclideanSpace ℂ (ZMod d)) (l : ZMod d) : quantMap d w (fun p ↦ g p.1 * h p.2) ψ l =
      ∑ l' : ZMod d, ZMod.unitaryDFT d (WithLp.toLp 2 g) (-(l - l')) *
        quantKernel d (fun p ↦ w p * ZMod.unitaryDFT d (WithLp.toLp 2 h) p.1) l l' * ψ l' := by
  rw [quantMap_apply_eq_sum_kernel]; simp_rw [quantKernel_sep]

/-- Odd-dimension modular kernel factorization for a separable observable (Eq. 977). -/
theorem quantKernelOdd_sep (w : ZMod d × ZMod d → ℂ) (g h : ZMod d → ℂ) (l l' : ZMod d) :
    quantKernelOdd d (fun p ↦ w p * conjSymplecticDFT d (fun q ↦ g q.1 * h q.2) p) l l' =
      ZMod.unitaryDFT d (WithLp.toLp 2 g) (-(l - l')) *
        quantKernelOdd d (fun p ↦ w p * ZMod.unitaryDFT d (WithLp.toLp 2 h) p.1) l l' := by
  rw [quantKernelOdd_apply, quantKernelOdd_apply, mul_left_comm (ZMod.unitaryDFT _ _ _)]
  congr 1; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [conjSymplecticDFT_sep_eq_unitaryDFT]; ring

/-- Odd-dimension modular kernel action for a separable observable (Eq. 977). -/
theorem quantMapOdd_sep_kernel (hd : Odd d) (w : ZMod d × ZMod d → ℂ) (g h : ZMod d → ℂ)
    (ψ : EuclideanSpace ℂ (ZMod d)) (l : ZMod d) : quantMapOdd d w (fun p ↦ g p.1 * h p.2) ψ l =
      ∑ l' : ZMod d, ZMod.unitaryDFT d (WithLp.toLp 2 g) (-(l - l')) *
        quantKernelOdd d (fun p ↦ w p * ZMod.unitaryDFT d (WithLp.toLp 2 h) p.1) l l' * ψ l' := by
  rw [quantMapOdd_apply_eq_sum_kernel hd]; simp_rw [quantKernelOdd_sep]

/-- Conjugate symplectic DFT of a momentum-only function $f(m, n) = g(m)$ (Eq. 983). -/
theorem conjSymplecticDFT_momentum (g : ZMod d → ℂ) (m n : ZMod d) :
    conjSymplecticDFT d (fun p ↦ g p.1) (m, n) = if m = 0 then 𝓕 g (-n) else 0 := by
  have hsep := conjSymplecticDFT_sep g (fun _ ↦ 1) m n
  simp only [mul_one, dft_const_one] at hsep
  by_cases hm : m = 0
  · subst hm; simp only [↓reduceIte] at hsep ⊢
    rw [hsep, mul_assoc, mul_left_comm (𝓕 g (-n)), ← mul_assoc, inv_sqrt_mul_inv_sqrt,
      mul_left_comm, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne d)), mul_one]
  · rw [hsep]; simp [hm]

/-- Unitary DFT form of `conjSymplecticDFT_momentum`:
$\overline{F_s}[g](m, n) = \sqrt{d}\,\hat{g}(-n)\,\delta_{m, 0}$. -/
theorem conjSymplecticDFT_momentum_eq_unitaryDFT (g : ZMod d → ℂ) (m n : ZMod d) :
    conjSymplecticDFT d (fun p ↦ g p.1) (m, n) =
      if m = 0 then (Real.sqrt d : ℂ) * ZMod.unitaryDFT d (WithLp.toLp 2 g) (-n) else 0 := by
  rw [conjSymplecticDFT_momentum]
  by_cases hm : m = 0
  · subst hm; simp only [↓reduceIte, ZMod.unitaryDFT_apply]
    have hs : (Real.sqrt d : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))).ne'
    rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul]
  · simp [hm]

/-- Integral kernel of a momentum-only quantization $f(m, n) = g(m)$ (Eq. 989). -/
theorem quantMap_momentum_kernel (w : ZMod d × ZMod d → ℂ) (g : ZMod d → ℂ) (l l' : ZMod d) :
    quantKernel d (fun p ↦ w p * conjSymplecticDFT d (fun q ↦ g q.1) p) l l' =
      (d : ℂ)⁻¹ * 𝓕 g (l' - l) * w (0, l - l') := by
  rw [quantKernel_apply, Finset.sum_eq_single (0 : ZMod d)]
  · rw [conjSymplecticDFT_momentum]; simp only [↓reduceIte, halfPhase_zero_left, mul_one,
      zero_mul, AddChar.map_zero_eq_one, show -(l - l') = l' - l from by ring]; ring
  · exact fun m _ hm ↦ by
      rw [conjSymplecticDFT_momentum, ite_eq_right_iff.mpr (fun h ↦ absurd h hm)]; simp
  · exact fun hm ↦ absurd (Finset.mem_univ _) hm

/-- Unitary DFT kernel form of a momentum-only quantization (Eq. 989). -/
theorem quantMap_momentum_kernel_eq_unitaryDFT (w : ZMod d × ZMod d → ℂ) (g : ZMod d → ℂ)
    (l l' : ZMod d) : quantKernel d (fun p ↦ w p * conjSymplecticDFT d (fun q ↦ g q.1) p) l l' =
      (Real.sqrt d : ℂ)⁻¹ * ZMod.unitaryDFT d (WithLp.toLp 2 g) (l' - l) * w (0, l - l') := by
  rw [quantMap_momentum_kernel, ZMod.unitaryDFT_apply, WithLp.ofLp_toLp, ← mul_assoc,
    inv_sqrt_mul_inv_sqrt]

/-- Pointwise action of a momentum-only quantization $A^{\mathfrak{w}}_g$ (Eq. 996). -/
theorem quantMap_momentum_apply (w : ZMod d × ZMod d → ℂ) (g : ZMod d → ℂ)
    (ψ : EuclideanSpace ℂ (ZMod d)) (l : ZMod d) : quantMap d w (fun p ↦ g p.1) ψ l =
      (Real.sqrt d : ℂ)⁻¹ * ∑ l' : ZMod d,
        ZMod.unitaryDFT d (WithLp.toLp 2 g) (l' - l) * w (0, l - l') * ψ l' := by
  rw [quantMap_apply_eq_sum_kernel, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l' _ ↦ by rw [quantMap_momentum_kernel_eq_unitaryDFT]; ring

/-- Cyclic convolution expansion of a momentum-only quantization via `fourierVec d k`
(repaired Eq. 1008). -/
theorem quantMap_momentum_eq_sum_cyclicConv (w : ZMod d × ZMod d → ℂ) (g : ZMod d → ℂ)
    (ψ : EuclideanSpace ℂ (ZMod d)) (l : ZMod d) : quantMap d w (fun p ↦ g p.1) ψ l =
      (Real.sqrt d : ℂ)⁻¹ * ∑ k : ZMod d,
        g k * ZMod.cyclicConv (fun t ↦ w (0, t) * fourierVec d k t) (WithLp.ofLp ψ) l := by
  rw [quantMap_apply_eq_sum_kernel]; simp_rw [quantMap_momentum_kernel, ZMod.dft_apply]
  rw [show (∑ l' : ZMod d, ((d : ℂ)⁻¹ * (∑ k : ZMod d, ZMod.stdAddChar (-(k * (l' - l))) • g k) *
      w (0, l - l')) * ψ l') = (d : ℂ)⁻¹ * ∑ k : ZMod d, g k * ∑ t : ZMod d,
      (w (0, t) * ZMod.stdAddChar (k * t)) * ψ (l - t) from by
    rw [Finset.mul_sum]; simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Fintype.sum_equiv (Equiv.subLeft l) _ _ fun l' ↦ ?_
    simp only [Equiv.subLeft_apply, sub_sub_cancel, smul_eq_mul,
      show -(k * (l' - l)) = k * (l - l') from by ring]; ring,
    ← inv_sqrt_mul_inv_sqrt d, mul_assoc]; congr 1; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; simp only [ZMod.cyclicConv_apply, fourierVec_apply]
  rw [mul_left_comm (Real.sqrt d : ℂ)⁻¹, Finset.mul_sum]; congr 1
  exact Finset.sum_congr rfl fun t _ ↦ by ring

/-- Momentum-power instantiation $g(m) = m^L$ (Eqs. 998–1008). -/
theorem quantMap_momentum_pow_eq_sum_cyclicConv (w : ZMod d × ZMod d → ℂ) (L : ℕ)
    (ψ : EuclideanSpace ℂ (ZMod d)) (l : ZMod d) :
    quantMap d w (fun p ↦ (p.1.val : ℂ) ^ L) ψ l = (Real.sqrt d : ℂ)⁻¹ * ∑ k : ZMod d,
      (k.val : ℂ) ^ L * ZMod.cyclicConv (fun t ↦ w (0, t) * fourierVec d k t) (WithLp.ofLp ψ) l :=
  quantMap_momentum_eq_sum_cyclicConv w (fun m ↦ (m.val : ℂ) ^ L) ψ l

/-- Conjugate symplectic DFT of a position-only function $f(m, n) = h(n)$. -/
theorem conjSymplecticDFT_position (h : ZMod d → ℂ) (m n : ZMod d) :
    conjSymplecticDFT d (fun p ↦ h p.2) (m, n) = if n = 0 then 𝓕 h m else 0 := by
  have hsep := conjSymplecticDFT_sep (fun _ ↦ 1) h m n
  simp only [one_mul, dft_const_one, neg_eq_zero] at hsep
  by_cases hn : n = 0
  · subst hn; simp only [↓reduceIte] at hsep ⊢
    rw [hsep, show ((Real.sqrt d : ℂ)⁻¹ * (d : ℂ)) * ((Real.sqrt d : ℂ)⁻¹ * 𝓕 h m) =
        ((Real.sqrt d : ℂ)⁻¹ * (Real.sqrt d : ℂ)⁻¹) * (d : ℂ) * 𝓕 h m from by ring,
      inv_sqrt_mul_inv_sqrt, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne d)), one_mul]
  · rw [hsep]; simp [hn]

/-- Integral kernel of a position-only quantization $f(m, n) = h(n)$ (repaired Eq. 1033). -/
theorem quantMap_position_kernel (w : ZMod d × ZMod d → ℂ) (h : ZMod d → ℂ) (l l' : ZMod d) :
    quantKernel d (fun p ↦ w p * conjSymplecticDFT d (fun q ↦ h q.2) p) l l' =
      if l = l' then
        (Real.sqrt d : ℂ)⁻¹ * ∑ m : ZMod d,
          ZMod.unitaryDFT d (WithLp.toLp 2 h) m * w (m, 0) * ZMod.stdAddChar (m * l)
      else 0 := by
  rw [quantKernel_apply]; by_cases hll' : l = l'
  · subst hll'; simp only [sub_self, halfPhase_zero_right, mul_one, ↓reduceIte,
      conjSymplecticDFT_position, ZMod.unitaryDFT_apply]
    rw [← inv_sqrt_mul_inv_sqrt d, mul_assoc, Finset.mul_sum]; congr 1
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  · have hsub : l - l' ≠ 0 := sub_ne_zero.mpr hll'
    rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hll'), Finset.sum_eq_zero (fun m _ ↦ by
      rw [conjSymplecticDFT_position, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hsub)]; simp),
      mul_zero]

/-- Pointwise multiplication-operator action of a position-only quantization (Eq. 1038). -/
theorem quantMap_position_apply (w : ZMod d × ZMod d → ℂ) (h : ZMod d → ℂ)
    (ψ : EuclideanSpace ℂ (ZMod d)) (l : ZMod d) : quantMap d w (fun p ↦ h p.2) ψ l =
      ((Real.sqrt d : ℂ)⁻¹ * ∑ m : ZMod d,
        ZMod.unitaryDFT d (WithLp.toLp 2 h) m * w (m, 0) * ZMod.stdAddChar (m * l)) * ψ l := by
  rw [quantMap_apply_eq_sum_kernel]; simp_rw [quantMap_position_kernel]; simp

/-- Cyclic convolution form of a position-only quantization using `(ZMod.unitaryDFT d).symm`
(Eq. 1045). -/
theorem quantMap_position_eq_cyclicConv (w : ZMod d × ZMod d → ℂ) (h : ZMod d → ℂ)
    (ψ : EuclideanSpace ℂ (ZMod d)) (l : ZMod d) : quantMap d w (fun p ↦ h p.2) ψ l =
      ((Real.sqrt d : ℂ)⁻¹ * ZMod.cyclicConv h
        (WithLp.ofLp ((ZMod.unitaryDFT d).symm (WithLp.toLp 2 fun m ↦ w (m, 0)))) l) * ψ l := by
  rw [quantMap_position_apply]; congr 1
  simp only [ZMod.cyclicConv_apply, ZMod.unitaryDFT_symm_apply, ZMod.invDFT_apply,
    ZMod.unitaryDFT_apply, ZMod.dft_apply, smul_eq_mul]
  simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  have hs0 : (Real.sqrt d : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))).ne'
  have hfac : (Real.sqrt d : ℂ)⁻¹ * ((Real.sqrt d : ℂ) * (d : ℂ)⁻¹) =
      (Real.sqrt d : ℂ)⁻¹ * (Real.sqrt d : ℂ)⁻¹ := by
    rw [← mul_assoc, inv_mul_cancel₀ hs0, one_mul, inv_sqrt_mul_inv_sqrt]
  rw [show ZMod.stdAddChar (m * (l - k)) = ZMod.stdAddChar (-(k * m)) * ZMod.stdAddChar (m * l)
    from by rw [← AddChar.map_add_eq_mul]; congr 1; ring]
  linear_combination (h k * w (m, 0) * (ZMod.stdAddChar (-(k * m)) *
    ZMod.stdAddChar (m * l))) * hfac.symm

end SpecialQuantizations

/-! ### Probability Distribution Quantization and Density Operators (L1048–1065) -/

section ProbabilityQuantization

/-- General covariant quantization map built from an arbitrary operator $\rho_0$ (L1064). -/
noncomputable def generalQuantMap (d : ℕ) [NeZero d]
    (ρ₀ : EuclideanSpace ℂ (ZMod d) →ₗ[ℂ] EuclideanSpace ℂ (ZMod d))
    (f : ZMod d × ZMod d → ℂ) : EuclideanSpace ℂ (ZMod d) →ₗ[ℂ] EuclideanSpace ℂ (ZMod d) :=
  (d : ℂ)⁻¹ • ∑ p : ZMod d × ZMod d, f p • transportOp d ρ₀ p.1 p.2
/-- Definitional formula for `generalQuantMap`. -/
theorem generalQuantMap_def (d : ℕ) [NeZero d]
    (ρ₀ : EuclideanSpace ℂ (ZMod d) →ₗ[ℂ] EuclideanSpace ℂ (ZMod d)) (f : ZMod d × ZMod d → ℂ) :
    generalQuantMap d ρ₀ f =
      (d : ℂ)⁻¹ • ∑ p : ZMod d × ZMod d, f p • transportOp d ρ₀ p.1 p.2 := rfl

section
variable {d : ℕ} [NeZero d]

/-- Action of `generalQuantMap d ρ₀ f` on a vector `ψ`. -/
theorem generalQuantMap_apply (ρ₀ : EuclideanSpace ℂ (ZMod d) →ₗ[ℂ] EuclideanSpace ℂ (ZMod d))
    (f : ZMod d × ZMod d → ℂ) (ψ : EuclideanSpace ℂ (ZMod d)) :
    generalQuantMap d ρ₀ f ψ =
      (d : ℂ)⁻¹ • ∑ p : ZMod d × ZMod d, f p • transportOp d ρ₀ p.1 p.2 ψ := by
  simp [generalQuantMap_def]
/-- `generalQuantMap d (quantOp d w) f` coincides with `quantMap d w f`. -/
theorem generalQuantMap_quantOp (w f : ZMod d × ZMod d → ℂ) :
    generalQuantMap d (quantOp d w) f = quantMap d w f := rfl
/-- Normalization `generalQuantMap d ρ₀ (fun _ ↦ 1) = 1` whenever `Tr(ρ₀) = 1`. -/
theorem generalQuantMap_one {ρ₀ : EuclideanSpace ℂ (ZMod d) →ₗ[ℂ] EuclideanSpace ℂ (ZMod d)}
    (hρ : LinearMap.trace ℂ (EuclideanSpace ℂ (ZMod d)) ρ₀ = 1) :
    generalQuantMap d ρ₀ (fun _ ↦ 1) = 1 := by
  simpa [generalQuantMap_def] using sum_transportOp_eq_one_of_trace hρ

/-- Exact Weyl conjugation of `transportOp` for all $d \ge 1$ (wrap-around phases cancel). -/
theorem weylOp_conj_transportOp
    (ρ₀ : EuclideanSpace ℂ (ZMod d) →ₗ[ℂ] EuclideanSpace ℂ (ZMod d)) (m₀ n₀ m n : ZMod d) :
    weylOp d m₀ n₀ ∘ₗ transportOp d ρ₀ m n ∘ₗ (weylOp d m₀ n₀).adjoint =
      transportOp d ρ₀ (m + m₀) (n + n₀) := by
  simp only [transportOp_def, ← Module.End.mul_eq_comp, mul_assoc]
  rw [← mul_assoc (weylOp d m₀ n₀), Module.End.mul_eq_comp (weylOp d m n).adjoint,
    ← LinearMap.adjoint_comp, ← Module.End.mul_eq_comp, weylOp_mul_eq, map_smulₛₗ,
    starRingEnd_apply]; simp_rw [smul_mul_assoc, mul_smul_comm]; rw [smul_smul]
  set r : ℝ := Real.pi * ((m₀.val : ℝ) * (n.val : ℝ) - (n₀.val : ℝ) * (m.val : ℝ)) / d
  rw [show Complex.I * Real.pi * ((m₀.val : ℂ) * (n.val : ℂ) - (n₀.val : ℂ) * (m.val : ℂ)) /
      (d : ℂ) = (r : ℂ) * Complex.I from by simp only [r]; push_cast; ring,
    show ∀ k : ℕ, ((-1 : ℂ) ^ k * Complex.exp ((r : ℂ) * Complex.I)) *
      star ((-1 : ℂ) ^ k * Complex.exp ((r : ℂ) * Complex.I)) = 1 from fun k ↦ by
        rw [star_mul', star_pow, star_neg, star_one, mul_mul_mul_comm, exp_I_mul_star r, mul_one,
          ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow],
    one_smul, add_comm m₀ m, add_comm n₀ n]

/-- Weyl covariance of `generalQuantMap` (L1064). -/
theorem generalQuantMap_covariant
    (ρ₀ : EuclideanSpace ℂ (ZMod d) →ₗ[ℂ] EuclideanSpace ℂ (ZMod d))
    (f : ZMod d × ZMod d → ℂ) (m₀ n₀ : ZMod d) :
    weylOp d m₀ n₀ ∘ₗ generalQuantMap d ρ₀ f ∘ₗ (weylOp d m₀ n₀).adjoint =
      generalQuantMap d ρ₀ (fun p ↦ f (p.1 - m₀, p.2 - n₀)) := by
  rw [generalQuantMap_def, generalQuantMap_def, ← Module.End.mul_eq_comp,
    ← Module.End.mul_eq_comp, smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum]
  refine congrArg (α := EuclideanSpace ℂ (ZMod d) →ₗ[ℂ] EuclideanSpace ℂ (ZMod d)) _
    (Fintype.sum_equiv (Equiv.addRight (m₀, n₀)) _ _ fun p ↦ by
      rw [smul_mul_assoc, mul_smul_comm]; simp only [Module.End.mul_eq_comp]
      rw [weylOp_conj_transportOp]
      simp only [Equiv.coe_addRight, Prod.fst_add, Prod.snd_add, add_sub_cancel_right])

/-- Positivity of `generalQuantMap d ρ₀ f` when `ρ₀` is positive and `f` is nonnegative real. -/
theorem generalQuantMap_isPositive
    {ρ₀ : EuclideanSpace ℂ (ZMod d) →ₗ[ℂ] EuclideanSpace ℂ (ZMod d)} (hρ : ρ₀.IsPositive)
    {f : ZMod d × ZMod d → ℂ} (hf : ∀ p : ZMod d × ZMod d, 0 ≤ (f p).re ∧ (f p).im = 0) :
    (generalQuantMap d ρ₀ f).IsPositive := by
  have hdre : 0 ≤ ((d : ℂ)⁻¹).re := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]; positivity
  rw [generalQuantMap_def]; exact isPositive_smul_of_re_nonneg hdre (by simp)
    (LinearMap.isPositive_sum Finset.univ fun p _ ↦
      isPositive_smul_of_re_nonneg (hf p).1 (hf p).2 (isPositive_transportOp hρ p.1 p.2))

/-- Trace of `generalQuantMap d ρ₀ f`. -/
@[simp] theorem trace_generalQuantMap
    (ρ₀ : EuclideanSpace ℂ (ZMod d) →ₗ[ℂ] EuclideanSpace ℂ (ZMod d)) (f : ZMod d × ZMod d → ℂ) :
    LinearMap.trace ℂ (EuclideanSpace ℂ (ZMod d)) (generalQuantMap d ρ₀ f) =
      (d : ℂ)⁻¹ * LinearMap.trace ℂ (EuclideanSpace ℂ (ZMod d)) ρ₀ *
        ∑ p : ZMod d × ZMod d, f p := by
  rw [generalQuantMap_def, map_smul, map_sum, smul_eq_mul]
  simp only [map_smul, smul_eq_mul, trace_transportOp, ← Finset.sum_mul]; ring

/-- For any density operator `ρ₀` and normalized nonnegative `f`, `generalQuantMap d ρ₀ f` is a
density operator (L1064). -/
theorem isDensityOperator_generalQuantMap
    {ρ₀ : EuclideanSpace ℂ (ZMod d) →ₗ[ℂ] EuclideanSpace ℂ (ZMod d)}
    (hρ : QuantumInformation.IsDensityOperator ρ₀) {f : ZMod d × ZMod d → ℂ}
    (hf : ∀ p : ZMod d × ZMod d, 0 ≤ (f p).re ∧ (f p).im = 0)
    (hsum : (d : ℂ)⁻¹ * ∑ p : ZMod d × ZMod d, f p = 1) :
    QuantumInformation.IsDensityOperator (generalQuantMap d ρ₀ f) :=
  (QuantumInformation.isDensityOperator_iff _).mpr ⟨generalQuantMap_isPositive hρ.isPositive hf,
    by rw [trace_generalQuantMap, hρ.trace_eq_one, mul_one, hsum]⟩

/-- General density-operator criterion under Eq. (1051) marginal normalization. -/
theorem isDensityOperator_generalQuantMap_of_sum_snd
    {ρ₀ : EuclideanSpace ℂ (ZMod d) →ₗ[ℂ] EuclideanSpace ℂ (ZMod d)}
    (hρ : QuantumInformation.IsDensityOperator ρ₀) {f : ZMod d × ZMod d → ℂ}
    (hf : ∀ p : ZMod d × ZMod d, 0 ≤ (f p).re ∧ (f p).im = 0)
    (hmarg : ∀ m : ZMod d, ∑ n : ZMod d, f (m, n) = 1) :
    QuantumInformation.IsDensityOperator (generalQuantMap d ρ₀ f) :=
  isDensityOperator_generalQuantMap hρ hf (inv_sum_eq_one_of_sum_snd hmarg)

/-- Positivity of `quantMap d w f` when `quantOp d w` is positive and `f` is nonnegative real. -/
theorem quantMap_isPositive {w f : ZMod d × ZMod d → ℂ} (hw : (quantOp d w).IsPositive)
    (hf : ∀ p : ZMod d × ZMod d, 0 ≤ (f p).re ∧ (f p).im = 0) :
    (quantMap d w f).IsPositive := generalQuantMap_isPositive hw hf

/-- Trace of `quantMap d w f` equals $d^{-1} \mathfrak{w}(0, 0) \sum_{(m,n)} f(m, n)$. -/
@[simp] theorem trace_quantMap (w f : ZMod d × ZMod d → ℂ) :
    LinearMap.trace ℂ (EuclideanSpace ℂ (ZMod d)) (quantMap d w f) =
      (d : ℂ)⁻¹ * w (0, 0) * ∑ p : ZMod d × ZMod d, f p := by
  rw [← generalQuantMap_quantOp, trace_generalQuantMap, trace_quantOp]

/-- `quantMap d w f` is a density operator when `quantOp d w` is positive, `w (0, 0) = 1`, `f` is
nonnegative real, and $d^{-1} \sum_{(m,n)} f(m, n) = 1$ (L1053–1056). -/
theorem isDensityOperator_quantMap {w f : ZMod d × ZMod d → ℂ} (hw : (quantOp d w).IsPositive)
    (hw0 : w (0, 0) = 1) (hf : ∀ p : ZMod d × ZMod d, 0 ≤ (f p).re ∧ (f p).im = 0)
    (hsum : (d : ℂ)⁻¹ * ∑ p : ZMod d × ZMod d, f p = 1) :
    QuantumInformation.IsDensityOperator (quantMap d w f) :=
  (QuantumInformation.isDensityOperator_iff _).mpr
    ⟨quantMap_isPositive hw hf, by rw [trace_quantMap, hw0, mul_one, hsum]⟩

/-- Density-operator criterion under marginal normalization $\sum_n f(m, n) = 1$ (Eq. 1051). -/
theorem isDensityOperator_quantMap_of_sum_snd {w f : ZMod d × ZMod d → ℂ}
    (hw : (quantOp d w).IsPositive) (hw0 : w (0, 0) = 1)
    (hf : ∀ p : ZMod d × ZMod d, 0 ≤ (f p).re ∧ (f p).im = 0)
    (hmarg : ∀ m : ZMod d, ∑ n : ZMod d, f (m, n) = 1) :
    QuantumInformation.IsDensityOperator (quantMap d w f) :=
  isDensityOperator_quantMap hw hw0 hf (inv_sum_eq_one_of_sum_snd hmarg)

/-- Necessary and sufficient quadratic-form criterion for `quantMap d w f` to be a density
operator when `w (0, 0) = 1` and $d^{-1} \sum_{(m,n)} f(m, n) = 1$. -/
theorem isDensityOperator_quantMap_iff {w f : ZMod d × ZMod d → ℂ} (hw0 : w (0, 0) = 1)
    (hsum : (d : ℂ)⁻¹ * ∑ p : ZMod d × ZMod d, f p = 1) :
    QuantumInformation.IsDensityOperator (quantMap d w f) ↔
      ∀ ψ : EuclideanSpace ℂ (ZMod d), ψ ≠ 0 →
        0 ≤ (⟪ψ, quantMap d w f ψ⟫_ℂ).re ∧ (⟪ψ, quantMap d w f ψ⟫_ℂ).im = 0 := by
  rw [QuantumInformation.isDensityOperator_iff, trace_quantMap, hw0, mul_one, hsum,
    and_iff_left rfl, LinearMap.isPositive_iff_complex]
  refine ⟨fun hpos ψ _ ↦ ?_, fun hq ψ ↦ ?_⟩
  · obtain ⟨hEq, hNonneg⟩ := hpos ψ
    simp only [RCLike.re_to_complex] at hEq hNonneg
    have hconj : ⟪ψ, quantMap d w f ψ⟫_ℂ = ((⟪quantMap d w f ψ, ψ⟫_ℂ).re : ℂ) :=
      (inner_conj_symm _ _).symm.trans
        ((congr_arg (starRingEnd ℂ) hEq.symm).trans (Complex.conj_ofReal _))
    rw [hconj, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨hNonneg, rfl⟩
  · by_cases hψ : ψ = 0
    · subst hψ; simp
    · obtain ⟨hre, him⟩ := hq ψ hψ
      simp only [RCLike.re_to_complex]
      have hz : ((⟪ψ, quantMap d w f ψ⟫_ℂ).re : ℂ) = ⟪ψ, quantMap d w f ψ⟫_ℂ :=
        Complex.ext (by simp) (by simp [him])
      have hsym : ⟪quantMap d w f ψ, ψ⟫_ℂ = ((⟪ψ, quantMap d w f ψ⟫_ℂ).re : ℂ) :=
        (inner_conj_symm _ _).symm.trans
          ((congr_arg (starRingEnd ℂ) hz.symm).trans (Complex.conj_ofReal _))
      exact ⟨by rw [hsym, Complex.ofReal_re], by rw [hsym, Complex.ofReal_re]; exact hre⟩

/-- Positivity of `quantMap d (csWeight d φ) f` for any `φ` and nonnegative real `f`. -/
theorem quantMap_csWeight_isPositive (φ : EuclideanSpace ℂ (ZMod d))
    {f : ZMod d × ZMod d → ℂ} (hf : ∀ p : ZMod d × ZMod d, 0 ≤ (f p).re ∧ (f p).im = 0) :
    (quantMap d (csWeight d φ) f).IsPositive :=
  quantMap_isPositive (isPositive_quantOp_csWeight φ) hf

/-- Trace of `quantMap d (csWeight d φ) f`. -/
theorem trace_quantMap_csWeight (φ : EuclideanSpace ℂ (ZMod d)) (f : ZMod d × ZMod d → ℂ) :
    LinearMap.trace ℂ (EuclideanSpace ℂ (ZMod d)) (quantMap d (csWeight d φ) f) =
      (d : ℂ)⁻¹ * ((‖φ‖ ^ 2 : ℝ) : ℂ) * ∑ p : ZMod d × ZMod d, f p := by
  rw [trace_quantMap, csWeight_zero_zero]

/-- Expectation value of `quantMap d (csWeight d φ) f` as a phase-space average of the Husimi
overlap $|\langle U(m, n)\phi \mid \psi \rangle|^2$ (L1055–1062). -/
theorem inner_quantMap_csWeight_self (φ ψ : EuclideanSpace ℂ (ZMod d))
    (f : ZMod d × ZMod d → ℂ) : ⟪ψ, quantMap d (csWeight d φ) f ψ⟫_ℂ =
      (d : ℂ)⁻¹ * ∑ p : ZMod d × ZMod d,
        f p * ((‖⟪coherentState d φ p.1 p.2, ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  rw [quantMap_apply, inner_smul_right, inner_sum]
  refine congrArg ((d : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun p _ ↦ ?_)
  have h := husimi_eq_inner_transportQuantOp φ ψ p.1 p.2
  rw [LinearMap.smul_apply, inner_smul_right] at h
  rw [inner_smul_right, mul_left_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne d))) h]

/-- For unit fiducial vector `‖φ‖ = 1` and normalized nonnegative `f`,
`quantMap d (csWeight d φ) f` is a density operator (L1058–1062). -/
theorem isDensityOperator_quantMap_csWeight {φ : EuclideanSpace ℂ (ZMod d)} (hφ : ‖φ‖ = 1)
    {f : ZMod d × ZMod d → ℂ} (hf : ∀ p : ZMod d × ZMod d, 0 ≤ (f p).re ∧ (f p).im = 0)
    (hsum : (d : ℂ)⁻¹ * ∑ p : ZMod d × ZMod d, f p = 1) :
    QuantumInformation.IsDensityOperator (quantMap d (csWeight d φ) f) :=
  isDensityOperator_quantMap (isPositive_quantOp_csWeight φ)
    (by rw [csWeight_zero_zero, hφ]; simp) hf hsum

/-- Coherent-state density-operator criterion under Eq. (1051) marginal normalization. -/
theorem isDensityOperator_quantMap_csWeight_of_sum_snd {φ : EuclideanSpace ℂ (ZMod d)}
    (hφ : ‖φ‖ = 1) {f : ZMod d × ZMod d → ℂ}
    (hf : ∀ p : ZMod d × ZMod d, 0 ≤ (f p).re ∧ (f p).im = 0)
    (hmarg : ∀ m : ZMod d, ∑ n : ZMod d, f (m, n) = 1) :
    QuantumInformation.IsDensityOperator (quantMap d (csWeight d φ) f) :=
  isDensityOperator_quantMap_of_sum_snd (isPositive_quantOp_csWeight φ)
    (by rw [csWeight_zero_zero, hφ]; simp) hf hmarg

end
end ProbabilityQuantization
end Papers.arxiv_2412_18521
