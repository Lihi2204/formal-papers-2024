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

public import Papers.arxiv_2412_18521.WeylGroup
public import Papers.arxiv_2412_18521.CoherentStates

/-!
# Quantization Operators, Coherent-State Husimi Distribution, and Odd-Dimension Wigner Function

Formalization of Section 4.1 (`\label{quant}`, lines 725–858) of *Weyl-Heisenberg covariant
quantization for the discrete torus* (`arXiv:2412.18521v1`) inside
`namespace Papers.arxiv_2412_18521`, under standard Lean axioms.

## Main declarations

* `irreducible_heisenbergRepZ`, `irreducible_heisenbergRepOdd`: irreducibility of the discrete
  Weyl–Heisenberg unitary representations on $L^2(\mathbb{Z}_d)$.
* `quantOp`, `quantOpOdd`: covariant quantization operator $\mathsf{M}^{\mathfrak{w}}$ and its
  odd-dimension modular counterpart on $L^2(\mathbb{Z}_d)$.
* `quantKernel`, `quantKernel_eq_wrap_exp`, `quantKernelOdd`, `quantKernelOdd_eq_invDFT`,
  `quantKernelOdd_eq_unitaryDFT_symm`: integral kernels, wrap-around phase law, and inverse DFT
  identities.
* `trace_quantOp`, `trace_weylOp_adjoint_mul_quantOp`, `quantOp_isSymmetric_iff`,
  `quantOpOdd_isSymmetric_iff`: unit trace, weight trace retrieval, and symmetry criteria.
* `transportQuantOp`, `sum_transportQuantOp_eq_one`, `transportQuantOpOdd`,
  `sum_transportQuantOpOdd_eq_one`: Weyl-transported quantization operators and identity
  resolutions.
* `csWeight`, `quantOp_csWeight`, `isDensityOperator_quantOp_csWeight`,
  `husimi_eq_inner_transportQuantOp`: coherent-state weight, density-operator properties, and the
  repaired Husimi distribution expectation identity with prefactor $d^{-1}$.
* `parityWeight`, `parityOp`, `quantOpOdd_parityWeight`, `wignerDistOdd`, `wignerDistOdd_eq_sum`,
  `wignerDistOdd_im`, `sum_wignerDistOdd_momentum`, `sum_wignerDistOdd_position`: parity operator,
  odd-dimension Wigner distribution, reality, and position/momentum marginals.

## Source correspondence & errata notes

* Under canonical `ZMod.val` representatives, `quantKernel` carries the modular wrap-around sign
  $(-1)^{\mathrm{val}(m)}$ when $\mathrm{val}(l) < \mathrm{val}(l')$ (`quantKernel_eq_wrap_exp`),
  whereas in odd dimension $d$, `quantKernelOdd` satisfies Eqs. (762)–(763) without wrap-around.
* In Proposition `trs_sfMv` (Eq. 819), the transported operator is
  $U(p, q) \mathsf{M}^{\mathfrak{w}} U(p, q)^\dagger$ (repaired from the typographical
  $U^\dagger \mathsf{M}^{\mathfrak{w}} U^\dagger$) and the sum runs over $(p, q) \in \Gamma$.
* In Proposition `expl_weights` (Eq. 836), the expectation of
  $A^{\mathfrak{w}_\phi}(m, n) = d^{-1} \mathsf{M}^{\mathfrak{w}_\phi}(m, n)$ equals
  $d^{-1} |\langle U(m, n)\phi \mid \psi \rangle|^2$ rather than
  $|\langle U(m, n)\phi \mid \psi \rangle|^2$.
-/

@[expose] public section

namespace Papers.arxiv_2412_18521

open scoped BigOperators InnerProductSpace ComplexConjugate

private lemma zmod_val_neg_of_ne_zero {d : ℕ} [NeZero d] {x : ZMod d} (hx : x ≠ 0) :
    (-x).val = d - x.val := by
  have hpos : 0 < x.val :=
    Nat.pos_of_ne_zero (fun h ↦ hx (ZMod.val_injective d (by simpa using h)))
  rw [← ZMod.val_natCast_of_lt (Nat.sub_lt (NeZero.pos d) hpos)]; congr 1
  rw [Nat.cast_sub (ZMod.val_lt x).le, ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]

private lemma neg_one_pow_wrap_neg {d : ℕ} [NeZero d] {m n : ZMod d} (hm : m ≠ 0) (hn : n ≠ 0) :
    (-1 : ℂ) ^ (d + (-m).val + (-n).val) = (-1 : ℂ) ^ (d + m.val + n.val) := by
  have hmle : m.val ≤ d := (ZMod.val_lt m).le
  have hnle : n.val ≤ d := (ZMod.val_lt n).le
  have hsum : (d + (-m).val + (-n).val) + (d + m.val + n.val) = 2 * (2 * d) := by
    rw [zmod_val_neg_of_ne_zero hm, zmod_val_neg_of_ne_zero hn]; omega
  have h1 : (-1 : ℂ) ^ (d + (-m).val + (-n).val) * (-1 : ℂ) ^ (d + m.val + n.val) = 1 := by
    rw [← pow_add, hsum, pow_mul]; simp
  have h2 : (-1 : ℂ) ^ (d + m.val + n.val) * (-1 : ℂ) ^ (d + m.val + n.val) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; simp
  linear_combination
    (-1 : ℂ) ^ (d + m.val + n.val) * h1 - (-1 : ℂ) ^ (d + (-m).val + (-n).val) * h2

private lemma wrap_sign_neg {d : ℕ} [NeZero d] (m n : ZMod d) :
    (if -m ≠ 0 ∧ -n ≠ 0 then (-1 : ℂ) ^ (d + (-m).val + (-n).val) else 1) =
      if m ≠ 0 ∧ n ≠ 0 then (-1 : ℂ) ^ (d + m.val + n.val) else 1 := by
  by_cases hm : m = 0 <;> by_cases hn : n = 0
  · simp [hm, hn]
  · simp [hm]
  · simp [hn]
  · simp only [hm, hn, ne_eq, neg_eq_zero, not_false_eq_true, and_self, ↓reduceIte]
    exact neg_one_pow_wrap_neg hm hn

private lemma star_mul_self_cast (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, ← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_pow]

private lemma sum_prod_ite_mul_inv {d : ℕ} [NeZero d] (f : ZMod d × ZMod d → ℂ) (m n : ZMod d) :
    (d : ℂ)⁻¹ * ∑ p : ZMod d × ZMod d, f p * (if m = p.1 ∧ n = p.2 then (d : ℂ) else 0) =
      f (m, n) := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  rw [Finset.sum_eq_single (m, n)]
  · simp [mul_left_comm (d : ℂ)⁻¹, inv_mul_cancel₀ hd]
  · intro p _ hp
    simp [show ¬ (m = p.1 ∧ n = p.2) from fun ⟨h1, h2⟩ ↦ hp (Prod.ext h1.symm h2.symm)]
  · intro hm; exact absurd (Finset.mem_univ (m, n)) hm

private lemma isSymmetric_iff_kernel {d : ℕ} [NeZero d]
    {T : EuclideanSpace ℂ (ZMod d) →ₗ[ℂ] EuclideanSpace ℂ (ZMod d)} {K : ZMod d → ZMod d → ℂ}
    (hT : ∀ (ψ : EuclideanSpace ℂ (ZMod d)) (l : ZMod d), T ψ l = ∑ l' : ZMod d, K l l' * ψ l') :
    T.IsSymmetric ↔ ∀ l l' : ZMod d, star (K l l') = K l' l := by
  constructor
  · intro hsym l l'
    have hket (a b : ZMod d) : T (EuclideanSpace.basisFun (ZMod d) ℂ a) b = K b a := by
      rw [hT, Finset.sum_eq_single a]
      · simp [EuclideanSpace.basisFun_apply]
      · intro x _ hxa; simp [EuclideanSpace.basisFun_apply, hxa]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    have h := hsym (EuclideanSpace.basisFun (ZMod d) ℂ l') (EuclideanSpace.basisFun (ZMod d) ℂ l)
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, hket] at h
    simp only [EuclideanSpace.basisFun_apply, PiLp.single_apply, apply_ite star, star_one,
      star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at h
    exact h
  · intro hker φ ψ
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, hT, map_sum, map_mul,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l' _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hker l l']; ring

/-- Irreducibility of the unitary representation `heisenbergRepZ d` of `DiscreteHeisenbergZ` on
$L^2(\mathbb{Z}_d)$: any invariant complex submodule is `⊥` or `⊤`. -/
theorem irreducible_heisenbergRepZ {d : ℕ} [NeZero d]
    (W : Submodule ℂ (EuclideanSpace ℂ (ZMod d)))
    (hW : ∀ g : DiscreteHeisenbergZ, ∀ v ∈ W, heisenbergRepZ d g v ∈ W) : W = ⊥ ∨ W = ⊤ :=
  irreducible_weylOp W fun m n v hv ↦ by
    have hg : heisenbergRepZ d ⟨0, m.val, n.val⟩ = weylOp d m n := by
      rw [heisenbergRepZ_def, weylOp_eq_weylZ_val]; simp
    rw [← hg]
    exact hW ⟨0, m.val, n.val⟩ v hv

/-- Irreducibility of the modular unitary representation `heisenbergRepOdd d` of
`DiscreteHeisenbergOdd d` on $L^2(\mathbb{Z}_d)$: any invariant complex submodule is `⊥` or `⊤`. -/
theorem irreducible_heisenbergRepOdd {d : ℕ} [NeZero d]
    (W : Submodule ℂ (EuclideanSpace ℂ (ZMod d)))
    (hW : ∀ g : DiscreteHeisenbergOdd d, ∀ v ∈ W, heisenbergRepOdd d g v ∈ W) : W = ⊥ ∨ W = ⊤ :=
  irreducible_weylOp W fun m n v hv ↦ by
    have hg : weylOp d m n v =
        (halfPhase d m n * ZMod.stdAddChar (oddHalf d * m * n)) •
          heisenbergRepOdd d ⟨0, m, n⟩ v := by
      simp only [weylOp_def, heisenbergRepOdd_def, weylOdd_def, LinearMap.smul_apply, smul_smul,
        AddChar.map_zero_eq_one, one_mul, mul_assoc (halfPhase d m n), ← AddChar.map_add_eq_mul,
        add_neg_cancel, mul_one]
    rw [hg]; exact W.smul_mem _ (hW ⟨0, m, n⟩ v hv)

/-! ### Quantization Operator and Odd-Dimension Variant (Eq. 731) -/

section QuantOpDef

/-- Quantization operator $\mathsf{M}^{\mathfrak{w}} =
\frac{1}{d} \sum_{(m,n) \in \mathbb{Z}_d \times \mathbb{Z}_d} \mathfrak{w}(m, n)\, U(m, n)$
on $L^2(\mathbb{Z}_d)$. -/
noncomputable def quantOp (d : ℕ) [NeZero d] (w : ZMod d × ZMod d → ℂ) :
    EuclideanSpace ℂ (ZMod d) →ₗ[ℂ] EuclideanSpace ℂ (ZMod d) :=
  (d : ℂ)⁻¹ • ∑ p : ZMod d × ZMod d, w p • weylOp d p.1 p.2
/-- Definitional formula for `quantOp`. -/
theorem quantOp_def (d : ℕ) [NeZero d] (w : ZMod d × ZMod d → ℂ) :
    quantOp d w = (d : ℂ)⁻¹ • ∑ p : ZMod d × ZMod d, w p • weylOp d p.1 p.2 := rfl

/-- Odd-dimension modular quantization operator $\mathsf{M}_{\mathrm{odd}}^{\mathfrak{w}} =
\frac{1}{d} \sum_{(m,n)} \mathfrak{w}(m, n)\, U_{\mathrm{odd}}(m, n)$ on $L^2(\mathbb{Z}_d)$. -/
noncomputable def quantOpOdd (d : ℕ) [NeZero d] (w : ZMod d × ZMod d → ℂ) :
    EuclideanSpace ℂ (ZMod d) →ₗ[ℂ] EuclideanSpace ℂ (ZMod d) :=
  (d : ℂ)⁻¹ • ∑ p : ZMod d × ZMod d, w p • weylOdd d p.1 p.2
/-- Definitional formula for `quantOpOdd`. -/
theorem quantOpOdd_def (d : ℕ) [NeZero d] (w : ZMod d × ZMod d → ℂ) :
    quantOpOdd d w = (d : ℂ)⁻¹ • ∑ p : ZMod d × ZMod d, w p • weylOdd d p.1 p.2 := rfl

section
variable {d : ℕ} [NeZero d]

/-- Action of `quantOp d w` on a vector `ψ`. -/
theorem quantOp_apply (w : ZMod d × ZMod d → ℂ) (ψ : EuclideanSpace ℂ (ZMod d)) :
    quantOp d w ψ = (d : ℂ)⁻¹ • ∑ p : ZMod d × ZMod d, w p • weylOp d p.1 p.2 ψ := by
  simp [quantOp_def]
/-- Action of `quantOpOdd d w` on a vector `ψ`. -/
theorem quantOpOdd_apply (w : ZMod d × ZMod d → ℂ) (ψ : EuclideanSpace ℂ (ZMod d)) :
    quantOpOdd d w ψ = (d : ℂ)⁻¹ • ∑ p : ZMod d × ZMod d, w p • weylOdd d p.1 p.2 ψ := by
  simp [quantOpOdd_def]

end

end QuantOpDef

/-! ### Integral Kernels, Trace Retrieval, and Symmetry Characterizations -/

section KernelTraceSymmetry

/-- Integral kernel $\mathcal{M}^{\mathfrak{w}}(l, l')$ of `quantOp d w` for general $d \ge 1$. -/
noncomputable def quantKernel (d : ℕ) [NeZero d] (w : ZMod d × ZMod d → ℂ)
    (l l' : ZMod d) : ℂ :=
  (d : ℂ)⁻¹ * ∑ m : ZMod d, w (m, l - l') * halfPhase d m (l - l') * ZMod.stdAddChar (m * l)
/-- Definitional formula for `quantKernel`. -/
theorem quantKernel_def (d : ℕ) [NeZero d] (w : ZMod d × ZMod d → ℂ) :
    quantKernel d w = fun l l' ↦
      (d : ℂ)⁻¹ * ∑ m : ZMod d, w (m, l - l') * halfPhase d m (l - l') *
        ZMod.stdAddChar (m * l) := rfl

/-- Odd-dimension modular integral kernel $\mathcal{M}_{\mathrm{odd}}^{\mathfrak{w}}(l, l') =
\frac{1}{d} \sum_{m \in \mathbb{Z}_d} \mathfrak{w}(m, l - l')
e^{2\pi i \cdot 2^{-1} m (l + l') / d}$ (Eq. 762). -/
noncomputable def quantKernelOdd (d : ℕ) [NeZero d] (w : ZMod d × ZMod d → ℂ)
    (l l' : ZMod d) : ℂ :=
  (d : ℂ)⁻¹ * ∑ m : ZMod d, w (m, l - l') * ZMod.stdAddChar (oddHalf d * m * (l + l'))
/-- Definitional formula for `quantKernelOdd`. -/
theorem quantKernelOdd_def (d : ℕ) [NeZero d] (w : ZMod d × ZMod d → ℂ) :
    quantKernelOdd d w = fun l l' ↦
      (d : ℂ)⁻¹ * ∑ m : ZMod d, w (m, l - l') * ZMod.stdAddChar (oddHalf d * m * (l + l')) := rfl

section
variable {d : ℕ} [NeZero d]

/-- Pointwise evaluation of `quantKernel`. -/
theorem quantKernel_apply (w : ZMod d × ZMod d → ℂ) (l l' : ZMod d) :
    quantKernel d w l l' =
      (d : ℂ)⁻¹ * ∑ m : ZMod d, w (m, l - l') * halfPhase d m (l - l') *
        ZMod.stdAddChar (m * l) := rfl
/-- Pointwise evaluation of `quantKernelOdd`. -/
theorem quantKernelOdd_apply (w : ZMod d × ZMod d → ℂ) (l l' : ZMod d) :
    quantKernelOdd d w l l' =
      (d : ℂ)⁻¹ * ∑ m : ZMod d, w (m, l - l') * ZMod.stdAddChar (oddHalf d * m * (l + l')) := rfl

/-- Kernel representation of `quantOp d w` for all $d \ge 1$. -/
theorem quantOp_apply_eq_sum_kernel (w : ZMod d × ZMod d → ℂ)
    (ψ : EuclideanSpace ℂ (ZMod d)) (l : ZMod d) :
    quantOp d w ψ l = ∑ l' : ZMod d, quantKernel d w l l' * ψ l' := by
  rw [quantOp_apply]
  simp only [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, weylOp_apply,
    Fintype.sum_prod_type]
  conv_lhs => arg 2; rw [Finset.sum_comm]
  rw [Finset.mul_sum]; refine Fintype.sum_equiv (Equiv.subLeft l) _ _ fun n ↦ ?_
  simp only [Equiv.subLeft_apply, quantKernel_apply, sub_sub_cancel, Finset.sum_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by ring

/-- Explicit wrap-around exponential formula for `quantKernel`: when `l.val < l'.val`, modular
reduction of `l - l'` introduces `(-1) ^ m.val` relative to $\exp(i\pi m(l + l')/d)$. -/
theorem quantKernel_eq_wrap_exp (w : ZMod d × ZMod d → ℂ) (l l' : ZMod d) :
    quantKernel d w l l' = (d : ℂ)⁻¹ * ∑ m : ZMod d, w (m, l - l') *
      (if l.val < l'.val then (-1 : ℂ) ^ m.val else 1) *
      Complex.exp (Complex.I * Real.pi * (m.val : ℂ) *
        ((l.val : ℂ) + (l'.val : ℂ)) / (d : ℂ)) := by
  rw [quantKernel_apply]; congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hket : halfPhase d m (l - l') * ZMod.stdAddChar (m * l) =
      ⟪EuclideanSpace.basisFun (ZMod d) ℂ l,
        weylOp d m (l - l') (EuclideanSpace.basisFun (ZMod d) ℂ l')⟫_ℂ := by
    rw [weylOp_basisFun, add_sub_cancel, inner_smul_right, ket_inner, ite_eq_left rfl, mul_one]
  have hwrap : (d ≤ l'.val + (l - l').val) ↔ l.val < l'.val := by
    have hmod : l.val = (l'.val + (l - l').val) % d := by
      simpa [add_sub_cancel] using ZMod.val_add l' (l - l')
    have hlt1 := ZMod.val_lt l'; have hlt2 := ZMod.val_lt (l - l')
    constructor
    · intro hle
      rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (by omega)] at hmod; omega
    · intro hlt
      by_contra hnot
      rw [Nat.mod_eq_of_lt (by omega)] at hmod; omega
  rw [mul_assoc (w (m, l - l')), hket, inner_basisFun_weylOp_basisFun,
    ite_eq_left (add_sub_cancel l' l).symm]
  by_cases hlt : l.val < l'.val
  · rw [ite_eq_left (hwrap.mpr hlt), ite_eq_left hlt]; ring
  · rw [ite_eq_right (mt hwrap.mp hlt), ite_eq_right hlt]; ring

/-- Kernel representation of `quantOpOdd d w` in odd dimension $d$ (Eqs. 758, 762). -/
theorem quantOpOdd_apply_eq_sum_kernel (hd : Odd d) (w : ZMod d × ZMod d → ℂ)
    (ψ : EuclideanSpace ℂ (ZMod d)) (l : ZMod d) :
    quantOpOdd d w ψ l = ∑ l' : ZMod d, quantKernelOdd d w l l' * ψ l' := by
  rw [quantOpOdd_apply]
  simp only [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, weylOdd_apply,
    Fintype.sum_prod_type]
  conv_lhs => arg 2; rw [Finset.sum_comm]
  rw [Finset.mul_sum]; refine Fintype.sum_equiv (Equiv.subLeft l) _ _ fun n ↦ ?_
  simp only [Equiv.subLeft_apply, quantKernelOdd_apply, sub_sub_cancel, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hchar : ZMod.stdAddChar (-(oddHalf d * m * n)) * ZMod.stdAddChar (m * l) =
      ZMod.stdAddChar (oddHalf d * m * (l + (l - n))) := by
    rw [← AddChar.map_add_eq_mul]; congr 1; linear_combination -(m * l) * two_mul_oddHalf hd
  linear_combination ((d : ℂ)⁻¹ * w (m, n) * ψ (l - n)) * hchar

/-- Inverse DFT form of `quantKernelOdd` (Eq. 763). -/
theorem quantKernelOdd_eq_invDFT (w : ZMod d × ZMod d → ℂ) (l l' : ZMod d) :
    quantKernelOdd d w l l' = ZMod.dft.symm (fun m ↦ w (m, l - l')) (oddHalf d * (l + l')) := by
  rw [quantKernelOdd_apply, ZMod.invDFT_apply, smul_eq_mul]
  refine congrArg ((d : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun m _ ↦ ?_)
  rw [smul_eq_mul, mul_comm (ZMod.stdAddChar _), mul_comm (oddHalf d) m, mul_assoc]

/-- Unitary inverse DFT form of `quantKernelOdd` (Eq. 763). -/
theorem quantKernelOdd_eq_unitaryDFT_symm (w : ZMod d × ZMod d → ℂ) (l l' : ZMod d) :
    quantKernelOdd d w l l' = (Real.sqrt d : ℂ)⁻¹ *
      (ZMod.unitaryDFT d).symm (WithLp.toLp 2 fun m ↦ w (m, l - l')) (oddHalf d * (l + l')) := by
  have hsqrt : (Real.sqrt d : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))).ne'
  rw [ZMod.unitaryDFT_symm_apply, ← mul_assoc, inv_mul_cancel₀ hsqrt, one_mul]
  exact quantKernelOdd_eq_invDFT w l l'

/-- Trace of `quantOp d w` equals `w (0, 0)` (Eq. 772). -/
@[simp] theorem trace_quantOp (w : ZMod d × ZMod d → ℂ) :
    LinearMap.trace ℂ (EuclideanSpace ℂ (ZMod d)) (quantOp d w) = w (0, 0) := by
  rw [quantOp_def, map_smul, map_sum, smul_eq_mul]
  simp only [map_smul, smul_eq_mul, trace_weylOp, eq_comm (b := (0 : ZMod d))]
  exact sum_prod_ite_mul_inv w 0 0
/-- If `w (0, 0) = 1`, then `quantOp d w` has unit trace (Eq. 772). -/
theorem trace_quantOp_eq_one {w : ZMod d × ZMod d → ℂ} (hw : w (0, 0) = 1) :
    LinearMap.trace ℂ (EuclideanSpace ℂ (ZMod d)) (quantOp d w) = 1 := by rw [trace_quantOp, hw]

/-- Trace of `quantOpOdd d w` equals `w (0, 0)`. -/
@[simp] theorem trace_quantOpOdd (w : ZMod d × ZMod d → ℂ) :
    LinearMap.trace ℂ (EuclideanSpace ℂ (ZMod d)) (quantOpOdd d w) = w (0, 0) := by
  rw [quantOpOdd_def, map_smul, map_sum, smul_eq_mul]
  simp only [map_smul, smul_eq_mul, trace_weylOdd, eq_comm (b := (0 : ZMod d))]
  exact sum_prod_ite_mul_inv w 0 0
/-- If `w (0, 0) = 1`, then `quantOpOdd d w` has unit trace. -/
theorem trace_quantOpOdd_eq_one {w : ZMod d × ZMod d → ℂ} (hw : w (0, 0) = 1) :
    LinearMap.trace ℂ (EuclideanSpace ℂ (ZMod d)) (quantOpOdd d w) = 1 := by
  rw [trace_quantOpOdd, hw]

/-- Weight trace retrieval for `quantOp` (Proposition `tretrw`, Eq. 806):
$\mathrm{Tr}[U(m, n)^\dagger \mathsf{M}^{\mathfrak{w}}] = \mathfrak{w}(m, n)$. -/
theorem trace_weylOp_adjoint_mul_quantOp (w : ZMod d × ZMod d → ℂ) (m n : ZMod d) :
    LinearMap.trace ℂ (EuclideanSpace ℂ (ZMod d)) ((weylOp d m n).adjoint * quantOp d w) =
      w (m, n) := by
  rw [quantOp_def, mul_smul_comm, Finset.mul_sum, map_smul, map_sum, smul_eq_mul]
  simp only [mul_smul_comm, map_smul, smul_eq_mul, trace_weylOp_adjoint_mul]
  exact sum_prod_ite_mul_inv w m n

/-- Weight trace retrieval for `quantOpOdd`:
$\mathrm{Tr}[U_{\mathrm{odd}}(m, n)^\dagger \mathsf{M}_{\mathrm{odd}}^{\mathfrak{w}}] =
\mathfrak{w}(m, n)$. -/
theorem trace_weylOdd_adjoint_mul_quantOpOdd (w : ZMod d × ZMod d → ℂ) (m n : ZMod d) :
    LinearMap.trace ℂ (EuclideanSpace ℂ (ZMod d)) ((weylOdd d m n).adjoint * quantOpOdd d w) =
      w (m, n) := by
  rw [quantOpOdd_def, mul_smul_comm, Finset.mul_sum, map_smul, map_sum, smul_eq_mul]
  simp only [mul_smul_comm, map_smul, smul_eq_mul, trace_weylOdd_adjoint_mul]
  exact sum_prod_ite_mul_inv w m n

/-- Injectivity of `quantOp d` from weight trace retrieval. -/
theorem quantOp_injective : Function.Injective (quantOp d) := fun w₁ w₂ h ↦ by
  ext ⟨m, n⟩; rw [← trace_weylOp_adjoint_mul_quantOp w₁ m n, h, trace_weylOp_adjoint_mul_quantOp]
/-- Injectivity of `quantOpOdd d` from weight trace retrieval. -/
theorem quantOpOdd_injective : Function.Injective (quantOpOdd d) := fun w₁ w₂ h ↦ by
  ext ⟨m, n⟩
  rw [← trace_weylOdd_adjoint_mul_quantOpOdd w₁ m n, h, trace_weylOdd_adjoint_mul_quantOpOdd]

/-- Adjoint of `quantOp d w` with explicit wrap-around sign on `w (-p.1, -p.2)`. -/
theorem quantOp_adjoint_eq (w : ZMod d × ZMod d → ℂ) :
    (quantOp d w).adjoint = quantOp d (fun p ↦
      (if p.1 ≠ 0 ∧ p.2 ≠ 0 then (-1 : ℂ) ^ (d + p.1.val + p.2.val) else 1) *
        star (w (-p.1, -p.2))) := by
  rw [quantOp_def, quantOp_def, map_smulₛₗ, starRingEnd_apply, map_sum,
    show star (d : ℂ)⁻¹ = (d : ℂ)⁻¹ by simp]
  refine congrArg ((d : ℂ)⁻¹ • ·) (Fintype.sum_equiv (Equiv.neg (ZMod d × ZMod d)) _ _ fun p ↦ ?_)
  simp only [Equiv.neg_apply, Prod.fst_neg, Prod.snd_neg, map_smulₛₗ, starRingEnd_apply,
    weylOp_adjoint_eq, smul_smul, neg_neg, wrap_sign_neg, mul_comm (star (w p))]

/-- Symmetry characterization of `quantOp d w` in terms of the weight `w`. -/
theorem quantOp_isSymmetric_iff (w : ZMod d × ZMod d → ℂ) :
    (quantOp d w).IsSymmetric ↔ ∀ m n : ZMod d,
      (if m ≠ 0 ∧ n ≠ 0 then (-1 : ℂ) ^ (d + m.val + n.val) else 1) * star (w (-m, -n)) =
        w (m, n) := by
  rw [LinearMap.isSymmetric_iff_isSelfAdjoint, LinearMap.isSelfAdjoint_iff', quantOp_adjoint_eq,
    quantOp_injective.eq_iff, funext_iff, Prod.forall]

private lemma halfPhase_wrap_eq (m n : ZMod d) :
    star (halfPhase d m n) * ZMod.stdAddChar (-(m * n)) =
      (if m ≠ 0 ∧ n ≠ 0 then (-1 : ℂ) ^ (d + m.val + n.val) else 1) *
        halfPhase d (-m) (-n) := by
  have hadj : (weylOp d m n).adjoint =
      (star (halfPhase d m n) * ZMod.stdAddChar (-(m * n))) •
        (modOp d (-m) * transOp d (-n)) := by
    rw [weylOp_def, map_smulₛₗ, starRingEnd_apply, Module.End.mul_eq_comp (modOp d m),
      LinearMap.adjoint_comp]; simp_rw [← Module.End.mul_eq_comp]
    rw [transOp_adjoint, modOp_adjoint, transOp_mul_modOp, smul_smul]; simp [neg_mul, mul_neg]
  have heq := congrArg
    (fun T : EuclideanSpace ℂ (ZMod d) →ₗ[ℂ] EuclideanSpace ℂ (ZMod d) ↦
      T (EuclideanSpace.basisFun (ZMod d) ℂ n) 0) ((weylOp_adjoint_eq m n).symm.trans hadj)
  have hval : (modOp d (-m) * transOp d (-n)) (EuclideanSpace.basisFun (ZMod d) ℂ n) 0 = 1 := by
    rw [mul_apply_eq_comp, transOp_basisFun, add_neg_cancel, modOp_basisFun]; simp
  by_cases h : m ≠ 0 ∧ n ≠ 0 <;>
    simpa [h, weylOp_def, LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul, hval] using heq.symm

/-- Half-phase symmetry characterization of `quantOp d w`. -/
theorem quantOp_isSymmetric_iff_halfPhase (w : ZMod d × ZMod d → ℂ) :
    (quantOp d w).IsSymmetric ↔
      ∀ m n : ZMod d, star (w (m, n)) * star (halfPhase d m n) * ZMod.stdAddChar (-(m * n)) =
        w (-m, -n) * halfPhase d (-m) (-n) := by
  rw [quantOp_isSymmetric_iff]; refine ⟨fun h m n ↦ ?_, fun h m n ↦ ?_⟩
  · have hneg := h (-m) (-n); simp_rw [neg_neg, wrap_sign_neg] at hneg
    rw [mul_assoc, halfPhase_wrap_eq m n, ← mul_assoc, mul_comm (star (w (m, n))), hneg]
  · have hmn := h (-m) (-n)
    rw [mul_assoc, halfPhase_wrap_eq (-m) (-n)] at hmn; simp_rw [neg_neg, wrap_sign_neg] at hmn
    have hhp : halfPhase d m n ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_halfPhase m n]; exact one_ne_zero
    exact mul_right_cancel₀ hhp (by linear_combination hmn)

/-- Kernel symmetry characterization of `quantOp d w`. -/
theorem quantOp_isSymmetric_iff_kernel (w : ZMod d × ZMod d → ℂ) :
    (quantOp d w).IsSymmetric ↔
      ∀ l l' : ZMod d, star (quantKernel d w l l') = quantKernel d w l' l :=
  isSymmetric_iff_kernel (quantOp_apply_eq_sum_kernel w)

/-- Adjoint of `quantOpOdd d w` in odd dimension $d$. -/
theorem quantOpOdd_adjoint_eq (hd : Odd d) (w : ZMod d × ZMod d → ℂ) :
    (quantOpOdd d w).adjoint = quantOpOdd d (fun p ↦ star (w (-p.1, -p.2))) := by
  rw [quantOpOdd_def, quantOpOdd_def, map_smulₛₗ, starRingEnd_apply, map_sum,
    show star (d : ℂ)⁻¹ = (d : ℂ)⁻¹ by simp]
  refine congrArg ((d : ℂ)⁻¹ • ·) (Fintype.sum_equiv (Equiv.neg (ZMod d × ZMod d)) _ _ fun p ↦ ?_)
  rw [Equiv.neg_apply, Prod.fst_neg, Prod.snd_neg, map_smulₛₗ, starRingEnd_apply,
    weylOdd_adjoint hd, neg_neg, neg_neg]

/-- Symmetry characterization of `quantOpOdd d w` in odd dimension $d$ (Eq. 768):
$\mathsf{M}_{\mathrm{odd}}^{\mathfrak{w}}$ is symmetric iff
$\overline{\mathfrak{w}(-m, n)} = \mathfrak{w}(m, -n)$. -/
theorem quantOpOdd_isSymmetric_iff (hd : Odd d) (w : ZMod d × ZMod d → ℂ) :
    (quantOpOdd d w).IsSymmetric ↔ ∀ m n : ZMod d, star (w (-m, n)) = w (m, -n) := by
  rw [LinearMap.isSymmetric_iff_isSelfAdjoint, LinearMap.isSelfAdjoint_iff',
    quantOpOdd_adjoint_eq hd, quantOpOdd_injective.eq_iff, funext_iff, Prod.forall]
  exact ⟨fun h m n ↦ by simpa using h m (-n), fun h m n ↦ by simpa using h m (-n)⟩

/-- Kernel symmetry characterization of `quantOpOdd d w` in odd dimension $d$ (L787). -/
theorem quantOpOdd_isSymmetric_iff_kernel (hd : Odd d) (w : ZMod d × ZMod d → ℂ) :
    (quantOpOdd d w).IsSymmetric ↔
      ∀ l l' : ZMod d, star (quantKernelOdd d w l l') = quantKernelOdd d w l' l :=
  isSymmetric_iff_kernel (quantOpOdd_apply_eq_sum_kernel hd w)

end

end KernelTraceSymmetry

/-! ### Transported Quantization Operators (Proposition `trs_sfMv`, Eq. 819) -/

section TransportedQuantOp

/-- Weyl-transported quantization operator
$\mathsf{M}^{\mathfrak{w}}(p, q) = U(p, q)\, \mathsf{M}^{\mathfrak{w}}\, U(p, q)^\dagger$. -/
noncomputable def transportQuantOp (d : ℕ) [NeZero d] (w : ZMod d × ZMod d → ℂ)
    (p q : ZMod d) : EuclideanSpace ℂ (ZMod d) →ₗ[ℂ] EuclideanSpace ℂ (ZMod d) :=
  weylOp d p q ∘ₗ quantOp d w ∘ₗ (weylOp d p q).adjoint
/-- Definitional formula for `transportQuantOp`. -/
theorem transportQuantOp_def (d : ℕ) [NeZero d] (w : ZMod d × ZMod d → ℂ) (p q : ZMod d) :
    transportQuantOp d w p q = weylOp d p q ∘ₗ quantOp d w ∘ₗ (weylOp d p q).adjoint := rfl

/-- Odd-dimension modular Weyl-transported quantization operator
$\mathsf{M}_{\mathrm{odd}}^{\mathfrak{w}}(p, q) = U_{\mathrm{odd}}(p, q)\,
\mathsf{M}_{\mathrm{odd}}^{\mathfrak{w}}\, U_{\mathrm{odd}}(p, q)^\dagger$. -/
noncomputable def transportQuantOpOdd (d : ℕ) [NeZero d] (w : ZMod d × ZMod d → ℂ)
    (p q : ZMod d) : EuclideanSpace ℂ (ZMod d) →ₗ[ℂ] EuclideanSpace ℂ (ZMod d) :=
  weylOdd d p q ∘ₗ quantOpOdd d w ∘ₗ (weylOdd d p q).adjoint
/-- Definitional formula for `transportQuantOpOdd`. -/
theorem transportQuantOpOdd_def (d : ℕ) [NeZero d] (w : ZMod d × ZMod d → ℂ) (p q : ZMod d) :
    transportQuantOpOdd d w p q = weylOdd d p q ∘ₗ quantOpOdd d w ∘ₗ (weylOdd d p q).adjoint :=
  rfl

section
variable {d : ℕ} [NeZero d]

/-- Action of `transportQuantOp` on a vector `ψ`. -/
theorem transportQuantOp_apply (w : ZMod d × ZMod d → ℂ) (p q : ZMod d)
    (ψ : EuclideanSpace ℂ (ZMod d)) :
    transportQuantOp d w p q ψ = weylOp d p q (quantOp d w ((weylOp d p q).adjoint ψ)) := rfl
/-- `transportQuantOp` is `transportOp` applied to `quantOp d w`. -/
theorem transportQuantOp_eq_transportOp (w : ZMod d × ZMod d → ℂ) (p q : ZMod d) :
    transportQuantOp d w p q = transportOp d (quantOp d w) p q := rfl

/-- Phase-space Weyl expansion of `transportQuantOp d w p q` via `weylOp_conj`. -/
theorem transportQuantOp_eq_sum (w : ZMod d × ZMod d → ℂ) (p q : ZMod d) :
    transportQuantOp d w p q = (d : ℂ)⁻¹ • ∑ p' : ZMod d × ZMod d,
      (w p' * ZMod.stdAddChar (-(p'.1 * q - p * p'.2))) • weylOp d p'.1 p'.2 := by
  rw [transportQuantOp_def, quantOp_def, ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp,
    smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum]
  refine congrArg ((d : ℂ)⁻¹ • ·) (Finset.sum_congr rfl fun p' _ ↦ ?_)
  rw [smul_mul_assoc, mul_smul_comm, ← mul_assoc, weylOp_conj, smul_smul]

/-- Trace of `transportQuantOp d w p q` equals `w (0, 0)`. -/
@[simp] theorem trace_transportQuantOp (w : ZMod d × ZMod d → ℂ) (p q : ZMod d) :
    LinearMap.trace ℂ (EuclideanSpace ℂ (ZMod d)) (transportQuantOp d w p q) = w (0, 0) := by
  rw [transportQuantOp_eq_transportOp, trace_transportOp, trace_quantOp]
/-- Positivity of `quantOp d w` is preserved by Weyl transport. -/
theorem isPositive_transportQuantOp {w : ZMod d × ZMod d → ℂ} (hw : (quantOp d w).IsPositive)
    (p q : ZMod d) : (transportQuantOp d w p q).IsPositive := isPositive_transportOp hw p q
/-- Phase-space sum of `transportQuantOp` equals `d * w (0, 0)` times the identity. -/
theorem sum_transportQuantOp_eq_smul (w : ZMod d × ZMod d → ℂ) :
    ∑ p : ZMod d × ZMod d, transportQuantOp d w p.1 p.2 = ((d : ℂ) * w (0, 0)) • 1 := by
  simp_rw [transportQuantOp_eq_transportOp]; rw [sum_transportOp_eq_smul_trace, trace_quantOp]
/-- Resolution of the identity for `transportQuantOp` when `w (0, 0) = 1` (repaired Eq. 819). -/
theorem sum_transportQuantOp_eq_one {w : ZMod d × ZMod d → ℂ} (hw : w (0, 0) = 1) :
    (d : ℂ)⁻¹ • ∑ p : ZMod d × ZMod d, transportQuantOp d w p.1 p.2 = 1 :=
  sum_transportOp_eq_one_of_trace (trace_quantOp_eq_one hw)

/-- Action of `transportQuantOpOdd` on a vector `ψ`. -/
theorem transportQuantOpOdd_apply (w : ZMod d × ZMod d → ℂ) (p q : ZMod d)
    (ψ : EuclideanSpace ℂ (ZMod d)) :
    transportQuantOpOdd d w p q ψ =
      weylOdd d p q (quantOpOdd d w ((weylOdd d p q).adjoint ψ)) := rfl

/-- Phase-space Weyl expansion of `transportQuantOpOdd d w p q` via `weylOdd_conj`. -/
theorem transportQuantOpOdd_eq_sum (w : ZMod d × ZMod d → ℂ) (p q : ZMod d) :
    transportQuantOpOdd d w p q = (d : ℂ)⁻¹ • ∑ p' : ZMod d × ZMod d,
      (w p' * ZMod.stdAddChar (-(p'.1 * q - p * p'.2))) • weylOdd d p'.1 p'.2 := by
  rw [transportQuantOpOdd_def, quantOpOdd_def, ← Module.End.mul_eq_comp,
    ← Module.End.mul_eq_comp, smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum]
  refine congrArg ((d : ℂ)⁻¹ • ·) (Finset.sum_congr rfl fun p' _ ↦ ?_)
  rw [smul_mul_assoc, mul_smul_comm, ← mul_assoc, weylOdd_conj, smul_smul]

/-- Trace of `transportQuantOpOdd d w p q` equals `w (0, 0)`. -/
@[simp] theorem trace_transportQuantOpOdd (w : ZMod d × ZMod d → ℂ) (p q : ZMod d) :
    LinearMap.trace ℂ (EuclideanSpace ℂ (ZMod d)) (transportQuantOpOdd d w p q) = w (0, 0) := by
  rw [transportQuantOpOdd_def, ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← mul_assoc,
    LinearMap.trace_mul_cycle, weylOdd_adjoint_mul, one_mul, trace_quantOpOdd]
/-- Positivity of `quantOpOdd d w` is preserved by `weylOdd` transport. -/
theorem isPositive_transportQuantOpOdd {w : ZMod d × ZMod d → ℂ}
    (hw : (quantOpOdd d w).IsPositive) (p q : ZMod d) :
    (transportQuantOpOdd d w p q).IsPositive := hw.conj_adjoint (weylOdd d p q)

/-- Phase-space sum of `transportQuantOpOdd` equals `d * w (0, 0)` times the identity. -/
theorem sum_transportQuantOpOdd_eq_smul (w : ZMod d × ZMod d → ℂ) :
    ∑ p : ZMod d × ZMod d, transportQuantOpOdd d w p.1 p.2 = ((d : ℂ) * w (0, 0)) • 1 := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  simp_rw [transportQuantOpOdd_eq_sum]; rw [← Finset.smul_sum, Finset.sum_comm]
  have hinner (p' : ZMod d × ZMod d) :
      (∑ p : ZMod d × ZMod d,
          (w p' * ZMod.stdAddChar (-(p'.1 * p.2 - p.1 * p'.2))) • weylOdd d p'.1 p'.2) =
        (if p'.1 = 0 ∧ p'.2 = 0 then (d : ℂ) * (d : ℂ) * w (0, 0) else 0) •
          weylOdd d p'.1 p'.2 := by
    rw [← Finset.sum_smul]; congr 1; rw [Fintype.sum_prod_type]
    have hprod :
        (∑ p : ZMod d, ∑ q : ZMod d, w p' * ZMod.stdAddChar (-(p'.1 * q - p * p'.2))) =
          w p' * (∑ p : ZMod d, ZMod.stdAddChar (p'.2 * p)) *
            (∑ q : ZMod d, ZMod.stdAddChar ((-p'.1) * q)) := by
      rw [Finset.mul_sum, Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [show -(p'.1 * q - p * p'.2) = p'.2 * p + (-p'.1) * q from by ring,
        AddChar.map_add_eq_mul]; ring
    rw [hprod, sum_stdAddChar_mul, sum_stdAddChar_mul]
    by_cases h1 : p'.1 = 0 <;> by_cases h2 : p'.2 = 0
    · simp [show p' = (0, 0) from Prod.ext h1 h2]; ring
    · simp [h1, h2]
    · simp [h1]
    · simp [h1]
  simp_rw [hinner]; rw [Finset.sum_eq_single ((0 : ZMod d), (0 : ZMod d))]
  · simp only [true_and, ↓reduceIte, weylOdd_zero_zero, smul_smul]; congr 1; field_simp [hd]
  · intro p _ hp; simp [show ¬ (p.1 = 0 ∧ p.2 = 0) from fun ⟨h1, h2⟩ ↦ hp (Prod.ext h1 h2)]
  · intro h0; exact absurd (Finset.mem_univ (0, 0)) h0

/-- Resolution of the identity for `transportQuantOpOdd` when `w (0, 0) = 1`. -/
theorem sum_transportQuantOpOdd_eq_one {w : ZMod d × ZMod d → ℂ} (hw : w (0, 0) = 1) :
    (d : ℂ)⁻¹ • ∑ p : ZMod d × ZMod d, transportQuantOpOdd d w p.1 p.2 = 1 := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  rw [sum_transportQuantOpOdd_eq_smul, hw, mul_one, smul_smul, inv_mul_cancel₀ hd, one_smul]

end

end TransportedQuantOp

/-! ### Coherent-State Weight and Husimi Distribution (Proposition `expl_weights`) -/

section CoherentStateQuantization

/-- Coherent-state weight $\mathfrak{w}_\phi(m, n) = \langle U(m, n)\phi \mid \phi \rangle$
(Definition, L824–830). -/
noncomputable def csWeight (d : ℕ) [NeZero d] (φ : EuclideanSpace ℂ (ZMod d))
    (p : ZMod d × ZMod d) : ℂ := ⟪weylOp d p.1 p.2 φ, φ⟫_ℂ
/-- Definitional formula for `csWeight`. -/
theorem csWeight_def (d : ℕ) [NeZero d] (φ : EuclideanSpace ℂ (ZMod d)) :
    csWeight d φ = fun p ↦ ⟪weylOp d p.1 p.2 φ, φ⟫_ℂ := rfl

section
variable {d : ℕ} [NeZero d]

/-- Pointwise evaluation of `csWeight`. -/
@[simp, grind =] theorem csWeight_apply (φ : EuclideanSpace ℂ (ZMod d)) (p : ZMod d × ZMod d) :
    csWeight d φ p = ⟪weylOp d p.1 p.2 φ, φ⟫_ℂ := rfl
/-- At `(0, 0)`, the coherent-state weight equals `‖φ‖ ^ 2`. -/
theorem csWeight_zero_zero (φ : EuclideanSpace ℂ (ZMod d)) :
    csWeight d φ (0, 0) = ((‖φ‖ ^ 2 : ℝ) : ℂ) := by simp [inner_self_eq_norm_sq_to_K]

/-- Quantization operator of `csWeight d φ` is the rank-one projection $|\phi\rangle\langle\phi|$.
-/
theorem quantOp_csWeight (φ : EuclideanSpace ℂ (ZMod d)) :
    quantOp d (csWeight d φ) = (InnerProductSpace.rankOne ℂ φ φ :
      EuclideanSpace ℂ (ZMod d) →ₗ[ℂ] EuclideanSpace ℂ (ZMod d)) := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  ext1 y; apply ext_inner_left ℂ; intro x
  rw [quantOp_apply, inner_smul_right, inner_sum]
  simp only [inner_smul_right, csWeight_apply, ContinuousLinearMap.coe_coe,
    InnerProductSpace.rankOne_apply]
  have hs := sum_inner_weylOp_mul_inner_weylOp y φ x φ
  simp_rw [mul_comm ⟪x, weylOp d _ _ y⟫_ℂ ⟪weylOp d _ _ φ, φ⟫_ℂ] at hs
  rw [hs, mul_assoc, ← mul_assoc (d : ℂ)⁻¹, inv_mul_cancel₀ hd, one_mul,
    mul_comm ⟪φ, y⟫_ℂ ⟪x, φ⟫_ℂ]

/-- `quantOp d (csWeight d φ)` is a positive linear operator for every `φ`. -/
theorem isPositive_quantOp_csWeight (φ : EuclideanSpace ℂ (ZMod d)) :
    (quantOp d (csWeight d φ)).IsPositive := by
  rw [quantOp_csWeight]
  exact (ContinuousLinearMap.isPositive_toLinearMap_iff _).mpr
    (InnerProductSpace.isPositive_rankOne_self φ)
/-- For unit fiducial vector `‖φ‖ = 1`, `quantOp d (csWeight d φ)` is a density operator (L839).
-/
theorem isDensityOperator_quantOp_csWeight {φ : EuclideanSpace ℂ (ZMod d)} (hφ : ‖φ‖ = 1) :
    QuantumInformation.IsDensityOperator (quantOp d (csWeight d φ)) := by
  rw [quantOp_csWeight]; exact QuantumInformation.isDensityOperator_rankOne hφ

/-- Transported quantization operator of `csWeight d φ` is
$|\phi_{(m,n)}\rangle\langle\phi_{(m,n)}|$. -/
theorem transportQuantOp_csWeight (φ : EuclideanSpace ℂ (ZMod d)) (m n : ZMod d) :
    transportQuantOp d (csWeight d φ) m n =
      (InnerProductSpace.rankOne ℂ (coherentState d φ m n) (coherentState d φ m n) :
        EuclideanSpace ℂ (ZMod d) →ₗ[ℂ] EuclideanSpace ℂ (ZMod d)) := by
  rw [transportQuantOp_eq_transportOp, quantOp_csWeight, transportOp_rankOne]
/-- For unit fiducial vector `‖φ‖ = 1`, `transportQuantOp d (csWeight d φ) m n` is a density
operator (L839). -/
theorem isDensityOperator_transportQuantOp_csWeight {φ : EuclideanSpace ℂ (ZMod d)}
    (hφ : ‖φ‖ = 1) (m n : ZMod d) :
    QuantumInformation.IsDensityOperator (transportQuantOp d (csWeight d φ) m n) :=
  isDensityOperator_transportOp (isDensityOperator_quantOp_csWeight hφ) m n

/-- Husimi distribution identity (Proposition `expl_weights`, repaired Eq. 836):
the expectation value of
$A^{\mathfrak{w}_\phi}(m, n) = d^{-1} \mathsf{M}^{\mathfrak{w}_\phi}(m, n)$
on $|\psi\rangle\langle\psi|$ equals $d^{-1} |\langle U(m, n)\phi \mid \psi \rangle|^2$. -/
theorem husimi_eq_inner_transportQuantOp (φ ψ : EuclideanSpace ℂ (ZMod d)) (m n : ZMod d) :
    ⟪ψ, ((d : ℂ)⁻¹ • transportQuantOp d (csWeight d φ) m n) ψ⟫_ℂ =
      (d : ℂ)⁻¹ * ((‖⟪coherentState d φ m n, ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  rw [LinearMap.smul_apply, inner_smul_right, transportQuantOp_csWeight,
    ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply, inner_smul_right,
    ← inner_conj_symm ψ (coherentState d φ m n), Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_pow]
/-- Husimi distribution in terms of `gaborTransform`. -/
theorem husimi_eq_gaborTransform (φ ψ : EuclideanSpace ℂ (ZMod d)) (m n : ZMod d) :
    ⟪ψ, ((d : ℂ)⁻¹ • transportQuantOp d (csWeight d φ) m n) ψ⟫_ℂ =
      (d : ℂ)⁻¹ * ((‖gaborTransform d φ ψ (m, n)‖ ^ 2 : ℝ) : ℂ) :=
  husimi_eq_inner_transportQuantOp φ ψ m n

/-- Summing the Husimi distribution over phase space recovers `‖ψ‖ ^ 2` when `‖φ‖ = 1`. -/
theorem sum_husimi_eq_norm_sq {φ : EuclideanSpace ℂ (ZMod d)} (hφ : ‖φ‖ = 1)
    (ψ : EuclideanSpace ℂ (ZMod d)) :
    ∑ p : ZMod d × ZMod d,
        ⟪ψ, ((d : ℂ)⁻¹ • transportQuantOp d (csWeight d φ) p.1 p.2) ψ⟫_ℂ =
      ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
  simp_rw [husimi_eq_inner_transportQuantOp, norm_inner_symm (coherentState d φ _ _) ψ,
    ← Finset.mul_sum]
  have hm := congrArg Complex.ofReal (moyal_identity ψ φ)
  rw [hφ, one_pow, mul_one] at hm; push_cast at hm ⊢; exact hm

end

end CoherentStateQuantization

/-! ### Parity Weight and Odd-Dimension Wigner Distribution (L841–858) -/

section ParityAndWigner

/-- Parity / Wigner weight $\mathfrak{w}_{\mathsf{P}}(m, n) = 1$ on $\mathbb{Z}_d \times
\mathbb{Z}_d$ (L841–843). -/
def parityWeight (d : ℕ) : ZMod d × ZMod d → ℂ := fun _ ↦ 1
/-- Definitional formula for `parityWeight`. -/
theorem parityWeight_def (d : ℕ) : parityWeight d = fun _ ↦ 1 := rfl
/-- Pointwise evaluation of `parityWeight`. -/
@[simp, grind =] theorem parityWeight_apply (d : ℕ) (p : ZMod d × ZMod d) :
    parityWeight d p = 1 := rfl

/-- Parity operator $(\mathsf{P}\psi)(l) = \psi(-l)$ on $L^2(\mathbb{Z}_d)$. -/
noncomputable def parityOp (d : ℕ) :
    EuclideanSpace ℂ (ZMod d) →ₗ[ℂ] EuclideanSpace ℂ (ZMod d) where
  toFun ψ := WithLp.toLp 2 fun l ↦ ψ (-l)
  map_add' _ _ := by ext l; simp
  map_smul' _ _ := by ext l; simp
/-- Definitional formula for `parityOp`. -/
theorem parityOp_def (d : ℕ) :
    (parityOp d : EuclideanSpace ℂ (ZMod d) → EuclideanSpace ℂ (ZMod d)) =
      fun ψ ↦ WithLp.toLp 2 fun l ↦ ψ (-l) := rfl
/-- Pointwise evaluation of `parityOp`: $(\mathsf{P}\psi)(l) = \psi(-l)$. -/
@[simp, grind =] theorem parityOp_apply {d : ℕ} (ψ : EuclideanSpace ℂ (ZMod d)) (l : ZMod d) :
    parityOp d ψ l = ψ (-l) := rfl
/-- `parityOp d` is an involution: $\mathsf{P}^2 = 1$. -/
@[simp] theorem parityOp_mul_self {d : ℕ} : parityOp d * parityOp d = 1 := by
  ext ψ l; simp [mul_apply_eq_comp]

/-- Odd-dimension Wigner distribution
$W_\psi(m, n) = d^{-1} \langle \psi \mid U_{\mathrm{odd}}(m, n)\, \mathsf{P}\,
U_{\mathrm{odd}}(m, n)^\dagger \psi \rangle$ (Eq. 851). -/
noncomputable def wignerDistOdd (d : ℕ) [NeZero d] (ψ : EuclideanSpace ℂ (ZMod d))
    (m n : ZMod d) : ℂ :=
  (d : ℂ)⁻¹ * ⟪ψ, (weylOdd d m n ∘ₗ parityOp d ∘ₗ (weylOdd d m n).adjoint) ψ⟫_ℂ
/-- Definitional formula for `wignerDistOdd`. -/
theorem wignerDistOdd_def (d : ℕ) [NeZero d] (ψ : EuclideanSpace ℂ (ZMod d)) (m n : ZMod d) :
    wignerDistOdd d ψ m n =
      (d : ℂ)⁻¹ * ⟪ψ, (weylOdd d m n ∘ₗ parityOp d ∘ₗ (weylOdd d m n).adjoint) ψ⟫_ℂ := rfl

section
variable {d : ℕ} [NeZero d]

/-- `parityOp d` is symmetric on $L^2(\mathbb{Z}_d)$. -/
theorem parityOp_isSymmetric : (parityOp d).IsSymmetric := fun φ ψ ↦ by
  simp only [PiLp.inner_apply, parityOp_apply, RCLike.inner_apply]
  exact Fintype.sum_equiv (Equiv.neg (ZMod d)) _ _ fun l ↦ by simp
/-- `parityOp d` is self-adjoint: $\mathsf{P}^\dagger = \mathsf{P}$. -/
@[simp] theorem parityOp_adjoint : (parityOp d).adjoint = parityOp d :=
  parityOp_isSymmetric.adjoint_eq

/-- In odd dimension $d$, `quantOpOdd d (parityWeight d)` equals the parity operator `parityOp d`
(Eq. 850). -/
theorem quantOpOdd_parityWeight (hd : Odd d) : quantOpOdd d (parityWeight d) = parityOp d := by
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  ext ψ l; rw [quantOpOdd_apply_eq_sum_kernel hd]
  have hker (l' : ZMod d) :
      quantKernelOdd d (parityWeight d) l l' = if l' = -l then 1 else 0 := by
    rw [quantKernelOdd_apply]; simp only [parityWeight_apply, one_mul]
    rw [show (∑ m : ZMod d, ZMod.stdAddChar (oddHalf d * m * (l + l'))) =
        ∑ m : ZMod d, ZMod.stdAddChar ((oddHalf d * (l + l')) * m) from
      Finset.sum_congr rfl fun m _ ↦ by ring_nf, sum_stdAddChar_mul]
    have hiff : oddHalf d * (l + l') = 0 ↔ l' = -l := by
      refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, add_neg_cancel, mul_zero]⟩
      have h2 : (2 : ZMod d) * (oddHalf d * (l + l')) = 0 := by rw [h, mul_zero]
      rw [← mul_assoc, two_mul_oddHalf hd, one_mul] at h2; exact eq_neg_of_add_eq_zero_right h2
    by_cases hll' : l' = -l
    · simp [hll', inv_mul_cancel₀ hd0]
    · simp [hll', mt hiff.mp hll']
  simp_rw [hker]; simp

/-- Connection between `wignerDistOdd` and `transportQuantOpOdd d (parityWeight d)`. -/
theorem wignerDistOdd_eq_inner_transportQuantOpOdd (hd : Odd d)
    (ψ : EuclideanSpace ℂ (ZMod d)) (m n : ZMod d) :
    wignerDistOdd d ψ m n = (d : ℂ)⁻¹ * ⟪ψ, transportQuantOpOdd d (parityWeight d) m n ψ⟫_ℂ := by
  rw [wignerDistOdd_def, transportQuantOpOdd_def, quantOpOdd_parityWeight hd]

private def oddTwoEquiv (hd : Odd d) : ZMod d ≃ ZMod d where
  toFun k := 2 * k
  invFun l := oddHalf d * l
  left_inv k := by dsimp; rw [← mul_assoc, mul_comm (oddHalf d) 2, two_mul_oddHalf hd, one_mul]
  right_inv l := by dsimp; rw [← mul_assoc, two_mul_oddHalf hd, one_mul]

/-- Explicit phase-space sum formula for the odd-dimension Wigner distribution (Eq. 852):
$W_\psi(m, n) = \frac{1}{d} \sum_{l \in \mathbb{Z}_d}
e^{2\pi i m l / d} \overline{\psi(n + 2^{-1} l)} \psi(n - 2^{-1} l)$. -/
theorem wignerDistOdd_eq_sum (hd : Odd d) (ψ : EuclideanSpace ℂ (ZMod d)) (m n : ZMod d) :
    wignerDistOdd d ψ m n = (d : ℂ)⁻¹ *
      ∑ l : ZMod d, ZMod.stdAddChar (m * l) * star (ψ (n + oddHalf d * l)) *
        ψ (n - oddHalf d * l) := by
  rw [wignerDistOdd_def]; congr 1; simp only [LinearMap.comp_apply]
  rw [← LinearMap.adjoint_inner_left, weylOdd_adjoint hd, PiLp.inner_apply]
  refine Fintype.sum_equiv (oddTwoEquiv hd) _ _ fun k ↦ ?_
  simp only [oddTwoEquiv, Equiv.coe_fn_mk, parityOp_apply, weylOdd_apply, RCLike.inner_apply,
    starRingEnd_apply, star_mul', star_stdAddChar]
  have h2 : oddHalf d * (2 * k) = k := by
    rw [← mul_assoc, mul_comm (oddHalf d) 2, two_mul_oddHalf hd, one_mul]
  have hc : ZMod.stdAddChar (-(oddHalf d * -m * -n)) * ZMod.stdAddChar (-m * -k) *
      (ZMod.stdAddChar (- -(oddHalf d * -m * -n)) * ZMod.stdAddChar (-(-m * k))) =
        ZMod.stdAddChar (m * (2 * k)) := by
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1; ring
  rw [h2, show k - (-n) = n + k from by ring, show -k - (-n) = n - k from by ring]
  linear_combination (star (ψ (n + k)) * ψ (n - k)) * hc

/-- Conjugate symmetry of `wignerDistOdd`: $W_\psi(m, n)$ is real (L855). -/
theorem conj_wignerDistOdd (hd : Odd d) (ψ : EuclideanSpace ℂ (ZMod d)) (m n : ZMod d) :
    star (wignerDistOdd d ψ m n) = wignerDistOdd d ψ m n := by
  rw [wignerDistOdd_eq_sum hd]
  simp only [star_mul', star_inv₀, star_natCast, star_sum, star_stdAddChar, star_star]
  refine congrArg ((d : ℂ)⁻¹ * ·) (Fintype.sum_equiv (Equiv.neg (ZMod d)) _ _ fun l ↦ ?_)
  simp only [Equiv.neg_apply, mul_neg, ← sub_eq_add_neg, sub_neg_eq_add]; ring

/-- Vanishing imaginary part of the odd-dimension Wigner distribution (L855). -/
theorem wignerDistOdd_im (hd : Odd d) (ψ : EuclideanSpace ℂ (ZMod d)) (m n : ZMod d) :
    (wignerDistOdd d ψ m n).im = 0 :=
  Complex.conj_eq_iff_im.mp (conj_wignerDistOdd hd ψ m n)

/-- Momentum marginal of the odd-dimension Wigner distribution (Eq. 857 left):
$\sum_{m \in \mathbb{Z}_d} W_\psi(m, n) = |\psi(n)|^2$. -/
theorem sum_wignerDistOdd_momentum (hd : Odd d) (ψ : EuclideanSpace ℂ (ZMod d)) (n : ZMod d) :
    ∑ m : ZMod d, wignerDistOdd d ψ m n = ((‖ψ n‖ ^ 2 : ℝ) : ℂ) := by
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  simp_rw [wignerDistOdd_eq_sum hd]; rw [← Finset.mul_sum, Finset.sum_comm]
  have hterm (l : ZMod d) :
      (∑ m : ZMod d, ZMod.stdAddChar (m * l) * star (ψ (n + oddHalf d * l)) *
          ψ (n - oddHalf d * l)) =
        (if l = 0 then (d : ℂ) else 0) *
          (star (ψ (n + oddHalf d * l)) * ψ (n - oddHalf d * l)) := by
    simp_rw [mul_assoc, ← Finset.sum_mul, show (∑ m : ZMod d, ZMod.stdAddChar (m * l)) =
      ∑ m : ZMod d, ZMod.stdAddChar (l * m) from Finset.sum_congr rfl fun m _ ↦ by rw [mul_comm],
      sum_stdAddChar_mul]
  simp_rw [hterm]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_zero,
    add_zero, sub_zero]
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hd0, one_mul]; exact star_mul_self_cast (ψ n)

private def oddWignerPairEquiv (hd : Odd d) : ZMod d × ZMod d ≃ ZMod d × ZMod d where
  toFun p := (p.1 + oddHalf d * p.2, p.1 - oddHalf d * p.2)
  invFun q := (oddHalf d * (q.1 + q.2), q.1 - q.2)
  left_inv p := by
    ext <;> [change oddHalf d * ((p.1 + oddHalf d * p.2) + (p.1 - oddHalf d * p.2)) = p.1;
      change (p.1 + oddHalf d * p.2) - (p.1 - oddHalf d * p.2) = p.2]
    · linear_combination p.1 * two_mul_oddHalf hd
    · linear_combination p.2 * oddHalf_add_oddHalf hd
  right_inv q := by
    ext
    · change oddHalf d * (q.1 + q.2) + oddHalf d * (q.1 - q.2) = q.1
      linear_combination q.1 * oddHalf_add_oddHalf hd
    · change oddHalf d * (q.1 + q.2) - oddHalf d * (q.1 - q.2) = q.2
      linear_combination q.2 * oddHalf_add_oddHalf hd

/-- Position marginal of the odd-dimension Wigner distribution (Eq. 857 right):
$\sum_{n \in \mathbb{Z}_d} W_\psi(m, n) = |\widehat{\psi}(m)|^2$. -/
theorem sum_wignerDistOdd_position (hd : Odd d) (ψ : EuclideanSpace ℂ (ZMod d)) (m : ZMod d) :
    ∑ n : ZMod d, wignerDistOdd d ψ m n = ((‖ZMod.unitaryDFT d ψ m‖ ^ 2 : ℝ) : ℂ) := by
  simp_rw [wignerDistOdd_eq_sum hd]; rw [← Finset.mul_sum]
  have hsum :
      (∑ n : ZMod d, ∑ l : ZMod d,
          ZMod.stdAddChar (m * l) * star (ψ (n + oddHalf d * l)) * ψ (n - oddHalf d * l)) =
        (∑ j₁ : ZMod d, ZMod.stdAddChar (j₁ * m) * star (ψ j₁)) *
          (∑ j₂ : ZMod d, ZMod.stdAddChar (-(j₂ * m)) * ψ j₂) := by
    rw [show (∑ n : ZMod d, ∑ l : ZMod d,
          ZMod.stdAddChar (m * l) * star (ψ (n + oddHalf d * l)) * ψ (n - oddHalf d * l)) =
        ∑ p : ZMod d × ZMod d, ZMod.stdAddChar (m * p.2) *
          star (ψ (p.1 + oddHalf d * p.2)) * ψ (p.1 - oddHalf d * p.2) from
        (Fintype.sum_prod_type (fun p : ZMod d × ZMod d ↦ ZMod.stdAddChar (m * p.2) *
          star (ψ (p.1 + oddHalf d * p.2)) * ψ (p.1 - oddHalf d * p.2))).symm,
      Fintype.sum_equiv (oddWignerPairEquiv hd) _
        (fun q : ZMod d × ZMod d ↦ (ZMod.stdAddChar (q.1 * m) * star (ψ q.1)) *
          (ZMod.stdAddChar (-(q.2 * m)) * ψ q.2)) fun p ↦ ?_]
    · rw [Fintype.sum_prod_type, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j₁ _ ↦ by rw [Finset.mul_sum]
    · simp only [oddWignerPairEquiv, Equiv.coe_fn_mk]
      have hchar : ZMod.stdAddChar (m * p.2) =
          ZMod.stdAddChar ((p.1 + oddHalf d * p.2) * m) *
            ZMod.stdAddChar (-((p.1 - oddHalf d * p.2) * m)) := by
        rw [← AddChar.map_add_eq_mul]; congr 1
        linear_combination -(m * p.2) * oddHalf_add_oddHalf hd
      rw [hchar]; ring
  rw [hsum, ← star_mul_self_cast (ZMod.unitaryDFT d ψ m), ZMod.unitaryDFT_apply, ZMod.dft_apply]
  have hinvsqrt : (star (Real.sqrt d : ℂ)⁻¹) * (Real.sqrt d : ℂ)⁻¹ = (d : ℂ)⁻¹ := by
    rw [show star (Real.sqrt d : ℂ)⁻¹ = (Real.sqrt d : ℂ)⁻¹ by simp [Complex.conj_ofReal],
      ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg d),
      Complex.ofReal_natCast]
  simp only [star_mul', star_sum, star_stdAddChar, neg_neg, smul_eq_mul]
  rw [← hinvsqrt]; ring

end

end ParityAndWigner

end Papers.arxiv_2412_18521
