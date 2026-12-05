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

public import PaperLib.Analysis.Fourier.CyclicPlancherel
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Data.ZMod.Basic

/-!
# Discrete Torus Hilbert Space, Elementary Operators, and Weyl Displacement Operators

Foundational definitions and algebraic identities for Section 3 (equations through the
conjugation and trace identities) of *Weyl-Heisenberg covariant quantization for the discrete
torus* (`arXiv:2412.18521v1`) inside `namespace Papers.arxiv_2412_18521`, built on the canonical
carriers `EuclideanSpace ℂ (ZMod d)`, `EuclideanSpace.basisFun (ZMod d) ℂ`, `ZMod.stdAddChar`, and
`ZMod.unitaryDFT`.

## Main declarations

* `fourierVec`, `fourierBasis`: Fourier exponential orthonormal basis on $L^2(\mathbb{Z}_d)$ and
  its bridge to `ZMod.unitaryDFT`.
* `transOp`, `modOp`: cyclic translation $T_{l_0}$ and frequency modulation $E_{k_0}$ operators,
  their adjoints, Fourier intertwining, and the Weyl commutation relation.
* `halfPhase`, `weylOp`: canonical `s = 0` Weyl displacement operator $U(m, n)$ on
  $\mathbb{Z}_d \times \mathbb{Z}_d$, its unitarity, conjugation law, and trace orthogonality.

## Source correspondence

* `Discrete_Torus_Sub_ijgmmp-2e_JPG_29_10_24.tex` Section 3 (`\label{weyl}`, lines 423–548).

## Formalization Notes

* Under canonical `ZMod.val` representatives, the half-phase $\exp(-i\pi m n / d)$ introduces
  $(-1)$-powers upon modular wrap-around in adjoints and compositions (`WeylGroup.lean` and
  `Errata.lean`); conjugation and trace orthogonality hold verbatim for all $d \ge 1$.
-/

@[expose] public section

namespace Papers.arxiv_2412_18521

open scoped BigOperators InnerProductSpace ComplexConjugate

/-! ### Character Summation and Hilbert Space Bases -/

section CharacterAndBases

section
variable {d : ℕ} [NeZero d]

/-- Character orthogonality sum on `ZMod d`: $\sum_{l \in \mathbb{Z}_d} e^{2\pi i m l / d} = d$
if $m = 0$ and $0$ otherwise. -/
theorem sum_stdAddChar_mul (m : ZMod d) :
    ∑ l : ZMod d, ZMod.stdAddChar (m * l) = if m = 0 then (d : ℂ) else 0 := by
  by_cases hm : m = 0
  · simp [hm, Finset.card_univ, ZMod.card]
  · simp only [hm, ↓reduceIte]
    let ψ : AddChar (ZMod d) ℂ :=
      { toFun := fun l ↦ ZMod.stdAddChar (m * l)
        map_zero_eq_one' := by rw [mul_zero, AddChar.map_zero_eq_one]
        map_add_eq_mul' := fun l₁ l₂ ↦ by rw [mul_add, AddChar.map_add_eq_mul] }
    have hψ : ψ ≠ 1 := by
      intro h
      have h1 := DFunLike.congr_fun h 1
      change ZMod.stdAddChar (m * 1) = 1 at h1
      rw [mul_one, ← (ZMod.stdAddChar (N := d)).map_zero_eq_one] at h1
      exact hm (ZMod.injective_stdAddChar h1)
    exact AddChar.sum_eq_zero_of_ne_one hψ

/-- Conjugation property of `ZMod.stdAddChar`: `star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x)`. -/
lemma star_stdAddChar (x : ZMod d) :
    star (ZMod.stdAddChar x : ℂ) = ZMod.stdAddChar (-x) := by
  change starRingEnd ℂ (ZMod.stdAddChar x) = ZMod.stdAddChar (-x)
  rw [AddChar.map_neg_eq_inv]
  have hmul : (ZMod.stdAddChar x : ℂ) * starRingEnd ℂ (ZMod.stdAddChar x) = 1 := by
    rw [Complex.mul_conj]
    have hn : ‖(ZMod.stdAddChar x : ℂ)‖ = 1 := (ZMod.stdAddChar (N := d)).norm_apply x
    simp [Complex.normSq_eq_norm_sq, hn]
  exact eq_inv_of_mul_eq_one_right hmul

/-- Standard ket-basis orthogonality $\langle l | l' \rangle = \delta_{l, l'}$. -/
theorem ket_inner (l l' : ZMod d) :
    ⟪EuclideanSpace.basisFun (ZMod d) ℂ l, EuclideanSpace.basisFun (ZMod d) ℂ l'⟫_ℂ =
      if l = l' then 1 else 0 := by
  classical
  rw [EuclideanSpace.basisFun_inner, EuclideanSpace.basisFun_apply]
  by_cases h : l = l'
  · subst h; simp
  · simp [h]

/-- Resolution of the identity in the standard position basis $\sum_{l} |l\rangle\langle l| = 1$. -/
theorem sum_rankOne_ket_eq_one :
    ∑ l : ZMod d,
        (InnerProductSpace.rankOne ℂ (EuclideanSpace.basisFun (ZMod d) ℂ l)
          (EuclideanSpace.basisFun (ZMod d) ℂ l) :
          EuclideanSpace ℂ (ZMod d) →ₗ[ℂ] EuclideanSpace ℂ (ZMod d)) = 1 := by
  have h := (EuclideanSpace.basisFun (ZMod d) ℂ).sum_rankOne_eq_id
  have hlin := congrArg ContinuousLinearMap.toLinearMap h
  simpa [← Module.End.one_eq_id] using hlin

end

/-- The $k$-th normalized discrete Fourier exponential $e^d_k \in L^2(\mathbb{Z}_d)$ with entries
$e^d_k(l) = \frac{1}{\sqrt{d}} e^{2\pi i k l / d}$. -/
noncomputable def fourierVec (d : ℕ) [NeZero d] (k : ZMod d) : EuclideanSpace ℂ (ZMod d) :=
  WithLp.toLp 2 fun l ↦ (Real.sqrt d : ℂ)⁻¹ * ZMod.stdAddChar (k * l)

/-- Definitional formula for `fourierVec`. -/
theorem fourierVec_def (d : ℕ) [NeZero d] (k : ZMod d) :
    fourierVec d k = WithLp.toLp 2 fun l ↦ (Real.sqrt d : ℂ)⁻¹ * ZMod.stdAddChar (k * l) :=
  rfl

/-- Pointwise evaluation of `fourierVec`. -/
@[simp, grind =]
theorem fourierVec_apply (d : ℕ) [NeZero d] (k l : ZMod d) :
    fourierVec d k l = (Real.sqrt d : ℂ)⁻¹ * ZMod.stdAddChar (k * l) :=
  rfl

/-- Pulling back the standard ket orthonormal basis along `(ZMod.unitaryDFT d).symm` produces the
Fourier exponential orthonormal basis. -/
noncomputable def fourierBasis (d : ℕ) [NeZero d] :
    OrthonormalBasis (ZMod d) ℂ (EuclideanSpace ℂ (ZMod d)) :=
  (EuclideanSpace.basisFun (ZMod d) ℂ).map (ZMod.unitaryDFT d).symm

section
variable {d : ℕ} [NeZero d]

/-- Each basis vector of `fourierBasis d` is literally `fourierVec d k`. -/
@[simp]
theorem fourierBasis_apply (k : ZMod d) :
    fourierBasis d k = fourierVec d k := by
  classical
  ext l
  rw [fourierBasis, OrthonormalBasis.map_apply, ZMod.unitaryDFT_symm_apply, ZMod.invDFT_apply,
    fourierVec_apply, EuclideanSpace.basisFun_apply]
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hsqrt : (Real.sqrt d : ℂ) * (d : ℂ)⁻¹ = (Real.sqrt d : ℂ)⁻¹ := by
    have hs : (Real.sqrt d : ℂ) * (Real.sqrt d : ℂ) = (d : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg d), Complex.ofReal_natCast]
    have hs0 : (Real.sqrt d : ℂ) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hs
      exact hd hs.symm
    calc
      (Real.sqrt d : ℂ) * (d : ℂ)⁻¹ =
          (Real.sqrt d : ℂ) * ((Real.sqrt d : ℂ) * (Real.sqrt d : ℂ))⁻¹ := by
        rw [hs]
      _ = (Real.sqrt d : ℂ)⁻¹ := by
        rw [mul_inv, mul_left_comm, mul_inv_cancel₀ hs0, mul_one]
  have hsum :
      (∑ j : ZMod d, ZMod.stdAddChar (j * l) • (WithLp.ofLp (EuclideanSpace.single k (1 : ℂ))) j) =
        ZMod.stdAddChar (k * l) := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      simp [hjk]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  rw [smul_eq_mul, hsum, ← mul_assoc, hsqrt]

/-- Orthonormality of the Fourier basis vectors $\langle e^d_k | e^d_{k'} \rangle =
\delta_{k,k'}$. -/
theorem fourierVec_inner (k k' : ZMod d) :
    ⟪fourierVec d k, fourierVec d k'⟫_ℂ = if k = k' then 1 else 0 := by
  rw [← fourierBasis_apply k, ← fourierBasis_apply k']
  simpa using orthonormal_iff_ite.mp (fourierBasis d).orthonormal k k'

/-- Resolution of the identity in the Fourier basis $\sum_k |e^d_k\rangle\langle e^d_k| = 1$. -/
theorem sum_rankOne_fourierVec_eq_one :
    ∑ k : ZMod d,
        (InnerProductSpace.rankOne ℂ (fourierVec d k) (fourierVec d k) :
          EuclideanSpace ℂ (ZMod d) →ₗ[ℂ] EuclideanSpace ℂ (ZMod d)) = 1 := by
  ext1 ψ
  simp only [LinearMap.sum_apply, ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply,
    one_apply_eq_self]
  simpa [fourierBasis_apply] using (fourierBasis d).sum_repr' ψ

/-- The unitary discrete Fourier transform evaluates via the inner product
`(ZMod.unitaryDFT d φ) k = ⟪fourierVec d k, φ⟫_ℂ`. -/
theorem unitaryDFT_apply_eq_inner_fourierVec (φ : EuclideanSpace ℂ (ZMod d)) (k : ZMod d) :
    ZMod.unitaryDFT d φ k = ⟪fourierVec d k, φ⟫_ℂ := by
  rw [← fourierBasis_apply k, fourierBasis, OrthonormalBasis.map_apply,
    ← LinearIsometryEquiv.inner_map_map (ZMod.unitaryDFT d), LinearIsometryEquiv.apply_symm_apply,
    EuclideanSpace.basisFun_inner]

/-- Applying `ZMod.unitaryDFT d` to `fourierVec d k₀` yields the ket `basisFun k₀`. -/
theorem unitaryDFT_fourierVec (k₀ : ZMod d) :
    ZMod.unitaryDFT d (fourierVec d k₀) = EuclideanSpace.basisFun (ZMod d) ℂ k₀ := by
  rw [← fourierBasis_apply k₀, fourierBasis, OrthonormalBasis.map_apply,
    LinearIsometryEquiv.apply_symm_apply]

/-- Applying `(ZMod.unitaryDFT d).symm` to `basisFun k` yields `fourierVec d k`. -/
theorem unitaryDFT_symm_basisFun (k : ZMod d) :
    (ZMod.unitaryDFT d).symm (EuclideanSpace.basisFun (ZMod d) ℂ k) = fourierVec d k := by
  rw [← fourierBasis_apply k, fourierBasis, OrthonormalBasis.map_apply]

end

end CharacterAndBases

/-! ### Translation and Modulation Operators -/

section ElementaryOperators

/-- Cyclic position translation operator $(T_{l_0} \psi)(l) = \psi(l - l_0)$ on
`EuclideanSpace ℂ (ZMod d)`. -/
noncomputable def transOp (d : ℕ) (l₀ : ZMod d) :
    EuclideanSpace ℂ (ZMod d) →ₗ[ℂ] EuclideanSpace ℂ (ZMod d) where
  toFun ψ := WithLp.toLp 2 (ZMod.cyclicTranslate l₀ (WithLp.ofLp ψ))
  map_add' ψ₁ ψ₂ := by
    ext l
    simp [ZMod.cyclicTranslate_apply]
  map_smul' c ψ := by
    ext l
    simp [ZMod.cyclicTranslate_apply]

/-- Definitional formula for `transOp`. -/
theorem transOp_def (d : ℕ) (l₀ : ZMod d) :
    (transOp d l₀ : EuclideanSpace ℂ (ZMod d) → EuclideanSpace ℂ (ZMod d)) =
      fun ψ ↦ WithLp.toLp 2 (ZMod.cyclicTranslate l₀ (WithLp.ofLp ψ)) :=
  rfl

/-- Pointwise evaluation of `transOp`. -/
@[simp, grind =]
theorem transOp_apply {d : ℕ} (l₀ : ZMod d) (ψ : EuclideanSpace ℂ (ZMod d)) (l : ZMod d) :
    transOp d l₀ ψ l = ψ (l - l₀) := by
  change ZMod.cyclicTranslate l₀ (WithLp.ofLp ψ) l = ψ (l - l₀)
  rw [ZMod.cyclicTranslate_apply]

/-- Translation by `0` is the identity operator. -/
@[simp]
theorem transOp_zero {d : ℕ} : transOp d 0 = 1 := by
  ext ψ l
  simp

/-- Composition of translation operators adds their shifts. -/
theorem transOp_mul {d : ℕ} (l₀ l₁ : ZMod d) :
    transOp d l₀ * transOp d l₁ = transOp d (l₀ + l₁) := by
  ext ψ l
  simp [mul_apply_eq_comp, sub_sub]

section
variable {d : ℕ} [NeZero d]

/-- Adjoint of `transOp d l₀` is `transOp d (-l₀)`. -/
@[simp]
theorem transOp_adjoint (l₀ : ZMod d) :
    (transOp d l₀).adjoint = transOp d (-l₀) := by
  rw [eq_comm, LinearMap.eq_adjoint_iff]
  intro φ ψ
  simp only [PiLp.inner_apply, transOp_apply, RCLike.inner_apply, starRingEnd_apply]
  refine Fintype.sum_equiv (Equiv.addRight l₀) _ _ fun l ↦ ?_
  simp [sub_eq_add_neg, add_assoc]

/-- `transOp` is unitary: `T_{l_0}^\dagger T_{l_0} = 1`. -/
theorem transOp_adjoint_mul (l₀ : ZMod d) :
    (transOp d l₀).adjoint * transOp d l₀ = 1 := by
  rw [transOp_adjoint, transOp_mul, neg_add_cancel, transOp_zero]

/-- `transOp` is unitary: `T_{l_0} T_{l_0}^\dagger = 1`. -/
theorem transOp_mul_adjoint (l₀ : ZMod d) :
    transOp d l₀ * (transOp d l₀).adjoint = 1 := by
  rw [transOp_adjoint, transOp_mul, add_neg_cancel, transOp_zero]

/-- Action of `transOp` on standard ket vectors: $T_{l_0} |k\rangle = |k + l_0\rangle$. -/
theorem transOp_basisFun (l₀ k : ZMod d) :
    transOp d l₀ (EuclideanSpace.basisFun (ZMod d) ℂ k) =
      EuclideanSpace.basisFun (ZMod d) ℂ (k + l₀) := by
  classical
  ext l
  simp [PiLp.single_apply, sub_eq_iff_eq_add, add_comm]

end

/-- Frequency modulation operator $(E_{k_0} \psi)(l) = e^{2\pi i k_0 l / d} \psi(l)$ on
`EuclideanSpace ℂ (ZMod d)`. -/
noncomputable def modOp (d : ℕ) [NeZero d] (k₀ : ZMod d) :
    EuclideanSpace ℂ (ZMod d) →ₗ[ℂ] EuclideanSpace ℂ (ZMod d) where
  toFun ψ := WithLp.toLp 2 (ZMod.freqModulate k₀ (WithLp.ofLp ψ))
  map_add' ψ₁ ψ₂ := by
    ext l
    simp [ZMod.freqModulate_apply, mul_add]
  map_smul' c ψ := by
    ext l
    simp only [ZMod.freqModulate_apply, PiLp.smul_apply, smul_eq_mul,
      WithLp.ofLp_smul, Pi.smul_apply, RingHom.id_apply]
    ring

/-- Definitional formula for `modOp`. -/
theorem modOp_def (d : ℕ) [NeZero d] (k₀ : ZMod d) :
    (modOp d k₀ : EuclideanSpace ℂ (ZMod d) → EuclideanSpace ℂ (ZMod d)) =
      fun ψ ↦ WithLp.toLp 2 (ZMod.freqModulate k₀ (WithLp.ofLp ψ)) :=
  rfl

section
variable {d : ℕ} [NeZero d]

/-- Pointwise evaluation of `modOp`. -/
@[simp, grind =]
theorem modOp_apply (k₀ : ZMod d) (ψ : EuclideanSpace ℂ (ZMod d)) (l : ZMod d) :
    modOp d k₀ ψ l = ZMod.stdAddChar (k₀ * l) * ψ l := by
  change ZMod.freqModulate k₀ (WithLp.ofLp ψ) l = _
  rw [ZMod.freqModulate_apply, smul_eq_mul]

/-- Modulation by `0` is the identity operator. -/
@[simp]
theorem modOp_zero : modOp d 0 = 1 := by
  ext ψ l
  simp

/-- Composition of modulation operators adds their frequencies. -/
theorem modOp_mul (k₀ k₁ : ZMod d) :
    modOp d k₀ * modOp d k₁ = modOp d (k₀ + k₁) := by
  ext ψ l
  simp only [mul_apply_eq_comp, modOp_apply, add_mul, AddChar.map_add_eq_mul]
  ring

/-- Adjoint of `modOp d k₀` is `modOp d (-k₀)`. -/
@[simp]
theorem modOp_adjoint (k₀ : ZMod d) :
    (modOp d k₀).adjoint = modOp d (-k₀) := by
  rw [eq_comm, LinearMap.eq_adjoint_iff]
  intro φ ψ
  simp only [PiLp.inner_apply, modOp_apply, RCLike.inner_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hconj : starRingEnd ℂ (ZMod.stdAddChar (-k₀ * l)) = ZMod.stdAddChar (k₀ * l) := by
    simpa [neg_mul] using star_stdAddChar (d := d) (-k₀ * l)
  rw [map_mul, hconj]
  ring

/-- `modOp` is unitary: `E_{k_0}^\dagger E_{k_0} = 1`. -/
theorem modOp_adjoint_mul (k₀ : ZMod d) :
    (modOp d k₀).adjoint * modOp d k₀ = 1 := by
  rw [modOp_adjoint, modOp_mul, neg_add_cancel, modOp_zero]

/-- `modOp` is unitary: `E_{k_0} E_{k_0}^\dagger = 1`. -/
theorem modOp_mul_adjoint (k₀ : ZMod d) :
    modOp d k₀ * (modOp d k₀).adjoint = 1 := by
  rw [modOp_adjoint, modOp_mul, add_neg_cancel, modOp_zero]

/-- Action of `modOp` on standard ket vectors:
$E_{k_0} |k\rangle = e^{2\pi i k_0 k / d} |k\rangle$. -/
theorem modOp_basisFun (k₀ k : ZMod d) :
    modOp d k₀ (EuclideanSpace.basisFun (ZMod d) ℂ k) =
      ZMod.stdAddChar (k₀ * k) • EuclideanSpace.basisFun (ZMod d) ℂ k := by
  classical
  ext l
  simp only [modOp_apply, EuclideanSpace.basisFun_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.single_apply]
  by_cases h : k = l
  · subst h; simp
  · simp [Ne.symm h]

/-- Fourier intertwining: $\mathcal{F}(E_{k_0} \psi) = T_{k_0} \mathcal{F}\psi$. -/
theorem unitaryDFT_modOp (k₀ : ZMod d) (ψ : EuclideanSpace ℂ (ZMod d)) :
    ZMod.unitaryDFT d (modOp d k₀ ψ) = transOp d k₀ (ZMod.unitaryDFT d ψ) := by
  ext k
  have hm : (WithLp.ofLp (modOp d k₀ ψ) : ZMod d → ℂ) =
      ZMod.freqModulate k₀ (WithLp.ofLp ψ) :=
    rfl
  rw [ZMod.unitaryDFT_apply, hm, ZMod.dft_freqModulate, ZMod.cyclicTranslate_apply,
    transOp_apply, ZMod.unitaryDFT_apply]

/-- Weyl commutation relation: $T_{l_0} E_{k_0} = e^{-2\pi i k_0 l_0 / d} E_{k_0} T_{l_0}$. -/
theorem transOp_mul_modOp (l₀ k₀ : ZMod d) :
    transOp d l₀ * modOp d k₀ = ZMod.stdAddChar (-(k₀ * l₀)) • (modOp d k₀ * transOp d l₀) := by
  ext ψ l
  simp only [mul_apply_eq_comp, transOp_apply, modOp_apply, LinearMap.smul_apply, PiLp.smul_apply,
    smul_eq_mul]
  have hchar : ZMod.stdAddChar (-(k₀ * l₀)) * ZMod.stdAddChar (k₀ * l) =
      ZMod.stdAddChar (k₀ * (l - l₀)) := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  calc
    ZMod.stdAddChar (k₀ * (l - l₀)) * ψ (l - l₀) =
        (ZMod.stdAddChar (-(k₀ * l₀)) * ZMod.stdAddChar (k₀ * l)) * ψ (l - l₀) := by
      rw [hchar]
    _ = ZMod.stdAddChar (-(k₀ * l₀)) * (ZMod.stdAddChar (k₀ * l) * ψ (l - l₀)) := by ring

end

end ElementaryOperators

/-! ### Phase-Weyl Helpers and Canonical Weyl Displacement Operator -/

section PhaseWeylHelpers

variable {d : ℕ} [NeZero d]

/-- Conjugating a phase-dressed Weyl operator `c₂ • (modOp d m * transOp d n)` by
`c₁ • (modOp d m' * transOp d n')` cancels any unit-modulus phase `c₁` and multiplies by
$\exp(-2\pi i (m n' - m' n)/d)$. -/
lemma phaseWeyl_conj (c₁ c₂ : ℂ) (hc₁ : star c₁ * c₁ = 1) (m n m' n' : ZMod d) :
    (c₁ • (modOp d m' * transOp d n')) * (c₂ • (modOp d m * transOp d n)) *
        (c₁ • (modOp d m' * transOp d n')).adjoint =
      ZMod.stdAddChar (-(m * n' - m' * n)) • (c₂ • (modOp d m * transOp d n)) := by
  have h1 : (c₁ • (modOp d m' * transOp d n')).adjoint =
      star c₁ • (transOp d (-n') * modOp d (-m')) := by
    rw [map_smulₛₗ, Module.End.mul_eq_comp, LinearMap.adjoint_comp, transOp_adjoint, modOp_adjoint]
    rfl
  rw [h1]
  have hscalar : c₁ * star c₁ = 1 := by rw [mul_comm, hc₁]
  calc
    (c₁ • (modOp d m' * transOp d n')) * (c₂ • (modOp d m * transOp d n)) *
        (star c₁ • (transOp d (-n') * modOp d (-m'))) =
      (c₁ * star c₁ * c₂) • ((modOp d m' * transOp d n') * (modOp d m * transOp d n) *
        (transOp d (-n') * modOp d (-m'))) := by
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
      congr 1
      ring
    _ = c₂ • ((modOp d m' * transOp d n') * (modOp d m * transOp d n) *
        (transOp d (-n') * modOp d (-m'))) := by
      rw [hscalar, one_mul]
    _ = c₂ • (ZMod.stdAddChar (-(m * n' - m' * n)) • (modOp d m * transOp d n)) := by
      congr 1
      ext ψ l
      simp only [mul_apply_eq_comp, LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul,
        modOp_apply, transOp_apply]
      have hl : l - n' - n + n' = l - n := by ring
      have hchar : ZMod.stdAddChar (m' * l) * ZMod.stdAddChar (m * (l - n')) *
          ZMod.stdAddChar ((-m') * (l - n' - n + n')) =
          ZMod.stdAddChar (-(m * n' - m' * n)) * ZMod.stdAddChar (m * l) := by
        rw [hl, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
        congr 1
        ring
      simp only [sub_neg_eq_add, hl]
      calc
        ZMod.stdAddChar (m' * l) *
            (ZMod.stdAddChar (m * (l - n')) *
              (ZMod.stdAddChar (-m' * (l - n)) * ψ (l - n))) =
            (ZMod.stdAddChar (m' * l) * ZMod.stdAddChar (m * (l - n')) *
              ZMod.stdAddChar (-m' * (l - n))) * ψ (l - n) := by ring
        _ = (ZMod.stdAddChar (-(m * n' - m' * n)) * ZMod.stdAddChar (m * l)) * ψ (l - n) := by
            rw [← hl, hchar]
        _ = ZMod.stdAddChar (-(m * n' - m' * n)) * (ZMod.stdAddChar (m * l) * ψ (l - n)) := by
            ring
    _ = ZMod.stdAddChar (-(m * n' - m' * n)) • (c₂ • (modOp d m * transOp d n)) := by
      rw [smul_comm]

/-- Trace of any phase-dressed Weyl operator `c • (modOp d m * transOp d n)` is
`if m = 0 ∧ n = 0 then c * d else 0`. -/
lemma trace_phaseWeyl (c : ℂ) (m n : ZMod d) :
    LinearMap.trace ℂ (EuclideanSpace ℂ (ZMod d)) (c • (modOp d m * transOp d n)) =
      if m = 0 ∧ n = 0 then c * (d : ℂ) else 0 := by
  classical
  rw [map_smul, smul_eq_mul, LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (ZMod d) ℂ)]
  have hdiag : ∀ l : ZMod d,
      ⟪EuclideanSpace.basisFun (ZMod d) ℂ l, (modOp d m * transOp d n)
        (EuclideanSpace.basisFun (ZMod d) ℂ l)⟫_ℂ =
        if n = 0 then ZMod.stdAddChar (m * l) else 0 := by
    intro l
    rw [mul_apply_eq_comp, transOp_basisFun, modOp_basisFun, inner_smul_right, ket_inner]
    by_cases hn : n = 0
    · subst hn; simp
    · have hne : l ≠ l + n := by
        intro h
        exact hn (add_left_cancel (a := l) (by simpa using h.symm))
      simp [hn, hne]
  simp_rw [hdiag]
  by_cases hn : n = 0
  · simp only [hn, ↓reduceIte, and_true, sum_stdAddChar_mul]
    split_ifs <;> simp
  · simp [hn]

end PhaseWeylHelpers

section WeylOperator

/-- Canonical half-integer Weyl phase $\exp(-i \pi (m \bmod d)(n \bmod d) / d)$ matching the
section $s = 0$ on $\mathbb{Z}_d \times \mathbb{Z}_d$. -/
noncomputable def halfPhase (d : ℕ) (m n : ZMod d) : ℂ :=
  Complex.exp (-Complex.I * Real.pi * (m.val : ℂ) * (n.val : ℂ) / (d : ℂ))

/-- Definitional formula for `halfPhase`. -/
theorem halfPhase_def (d : ℕ) (m n : ZMod d) :
    halfPhase d m n = Complex.exp (-Complex.I * Real.pi * (m.val : ℂ) * (n.val : ℂ) / (d : ℂ)) :=
  rfl

section
variable {d : ℕ}

/-- Zero index makes `halfPhase` equal `1`. -/
@[simp]
lemma halfPhase_zero_left (n : ZMod d) : halfPhase d 0 n = 1 := by
  simp [halfPhase_def]

/-- Zero index on the right makes `halfPhase` equal `1`. -/
@[simp]
lemma halfPhase_zero_right (m : ZMod d) : halfPhase d m 0 = 1 := by
  simp [halfPhase_def]

/-- Conjugate-product unitarity `star (halfPhase d m n) * halfPhase d m n = 1`. -/
lemma star_halfPhase_mul (m n : ZMod d) :
    star (halfPhase d m n) * halfPhase d m n = 1 := by
  have hstar : star (halfPhase d m n) =
      Complex.exp (Complex.I * Real.pi * (m.val : ℂ) * (n.val : ℂ) / (d : ℂ)) := by
    change starRingEnd ℂ (halfPhase d m n) = _
    rw [halfPhase_def, ← Complex.exp_conj]
    congr 1
    simp only [map_div₀, map_mul, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal,
      Complex.conj_natCast]
  rw [hstar, halfPhase_def, ← Complex.exp_add]
  have h0 : Complex.I * Real.pi * (m.val : ℂ) * (n.val : ℂ) / (d : ℂ) +
      -Complex.I * Real.pi * (m.val : ℂ) * (n.val : ℂ) / (d : ℂ) = 0 := by ring
  rw [h0, Complex.exp_zero]

/-- Unit norm `‖halfPhase d m n‖ = 1`. -/
@[simp]
lemma norm_halfPhase (m n : ZMod d) : ‖halfPhase d m n‖ = 1 := by
  have hre : (-Complex.I * Real.pi * (m.val : ℂ) * (n.val : ℂ) / (d : ℂ)).re = 0 := by
    have hdiv : (-Complex.I * Real.pi * (m.val : ℂ) * (n.val : ℂ) / (d : ℂ)) =
        ((-(Real.pi * (m.val : ℝ) * (n.val : ℝ) / (d : ℝ)) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hdiv]
    simp [Complex.mul_re]
  rw [halfPhase_def, Complex.norm_exp, hre, Real.exp_zero]

end

/-- Canonical Weyl displacement operator $U(m, n) = e^{-i\pi m n / d} E_m T_n$ on
$L^2(\mathbb{Z}_d)$. -/
noncomputable def weylOp (d : ℕ) [NeZero d] (m n : ZMod d) :
    EuclideanSpace ℂ (ZMod d) →ₗ[ℂ] EuclideanSpace ℂ (ZMod d) :=
  halfPhase d m n • (modOp d m * transOp d n)

/-- Definitional formula for `weylOp`. -/
theorem weylOp_def (d : ℕ) [NeZero d] (m n : ZMod d) :
    weylOp d m n = halfPhase d m n • (modOp d m * transOp d n) :=
  rfl

section
variable {d : ℕ} [NeZero d]

/-- Pointwise evaluation of `weylOp`:
$(U(m, n)\psi)(l) = e^{-i\pi m n / d} e^{2\pi i m l / d} \psi(l - n)$. -/
@[simp, grind =]
theorem weylOp_apply (m n : ZMod d) (ψ : EuclideanSpace ℂ (ZMod d)) (l : ZMod d) :
    weylOp d m n ψ l = halfPhase d m n * ZMod.stdAddChar (m * l) * ψ (l - n) := by
  simp only [weylOp_def, LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul, mul_apply_eq_comp,
    modOp_apply, transOp_apply]
  ring

/-- `weylOp` at `(0, 0)` is the identity operator. -/
@[simp]
theorem weylOp_zero_zero : weylOp d 0 0 = 1 := by
  simp [weylOp_def]

/-- Factorization $U(m, n) = e^{-i\pi m n / d} E_m T_n$. -/
theorem weylOp_eq_smul_modOp_transOp (m n : ZMod d) :
    weylOp d m n = halfPhase d m n • (modOp d m * transOp d n) :=
  rfl

/-- Commuted factorization $U(m, n) = (e^{-i\pi m n / d} e^{2\pi i m n / d}) T_n E_m$. -/
theorem weylOp_eq_smul_transOp_modOp (m n : ZMod d) :
    weylOp d m n =
      (halfPhase d m n * ZMod.stdAddChar (m * n)) • (transOp d n * modOp d m) := by
  rw [weylOp_def, transOp_mul_modOp, smul_smul, mul_assoc, ← AddChar.map_add_eq_mul]
  have h0 : m * n + -(m * n) = 0 := add_neg_cancel _
  rw [h0, AddChar.map_zero_eq_one, mul_one]

/-- Left unitarity: $U(m, n)^\dagger U(m, n) = 1$. -/
@[simp]
theorem weylOp_adjoint_mul (m n : ZMod d) :
    (weylOp d m n).adjoint * weylOp d m n = 1 := by
  rw [weylOp_def, map_smulₛₗ, starRingEnd_apply, Module.End.mul_eq_comp (modOp d m),
    LinearMap.adjoint_comp]
  simp_rw [← Module.End.mul_eq_comp]
  rw [transOp_adjoint, modOp_adjoint, smul_mul_assoc, mul_smul_comm, smul_smul,
    star_halfPhase_mul, one_smul, ← mul_assoc, mul_assoc (transOp d (-n)), ← modOp_adjoint,
    modOp_adjoint_mul, mul_one, ← transOp_adjoint, transOp_adjoint_mul]

/-- Right unitarity: $U(m, n) U(m, n)^\dagger = 1$. -/
@[simp]
theorem weylOp_mul_adjoint (m n : ZMod d) :
    weylOp d m n * (weylOp d m n).adjoint = 1 := by
  rw [weylOp_def, map_smulₛₗ, starRingEnd_apply, Module.End.mul_eq_comp (modOp d m),
    LinearMap.adjoint_comp]
  simp_rw [← Module.End.mul_eq_comp]
  rw [transOp_adjoint, modOp_adjoint, smul_mul_assoc, mul_smul_comm, smul_smul,
    mul_comm (halfPhase d m n), star_halfPhase_mul, one_smul, ← mul_assoc, mul_assoc (modOp d m),
    ← transOp_adjoint, transOp_mul_adjoint, mul_one, ← modOp_adjoint, modOp_mul_adjoint]

/-- Adjoint-inner-product preservation (`weylOp d m n` is isometric):
$\langle U(m, n)\phi, U(m, n)\psi \rangle = \langle \phi, \psi \rangle$. -/
theorem inner_weylOp_weylOp (m n : ZMod d) (φ ψ : EuclideanSpace ℂ (ZMod d)) :
    ⟪weylOp d m n φ, weylOp d m n ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ := by
  rw [← LinearMap.adjoint_inner_left, ← mul_apply_eq_comp, weylOp_adjoint_mul,
    one_apply_eq_self]

/-- Norm preservation: $\|U(m, n)\psi\| = \|\psi\|$. -/
@[simp]
theorem norm_weylOp (m n : ZMod d) (ψ : EuclideanSpace ℂ (ZMod d)) :
    ‖weylOp d m n ψ‖ = ‖ψ‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← @inner_self_eq_norm_sq ℂ,
    ← @inner_self_eq_norm_sq ℂ, inner_weylOp_weylOp]

/-- Conjugation law (Eq. 543):
$U(m', n') U(m, n) U(m', n')^\dagger = e^{-2\pi i (m n' - m' n)/d} U(m, n)$. -/
theorem weylOp_conj (m n m' n' : ZMod d) :
    weylOp d m' n' * weylOp d m n * (weylOp d m' n').adjoint =
      ZMod.stdAddChar (-(m * n' - m' * n)) • weylOp d m n := by
  simpa only [weylOp_def] using
    phaseWeyl_conj (halfPhase d m' n') (halfPhase d m n) (star_halfPhase_mul m' n') m n m' n'

/-- Trace of the Weyl displacement operator (Eq. 547):
$\mathrm{Tr}[U(m, n)] = d\,\delta_{m,0}\delta_{n,0}$. -/
theorem trace_weylOp (m n : ZMod d) :
    LinearMap.trace ℂ (EuclideanSpace ℂ (ZMod d)) (weylOp d m n) =
      if m = 0 ∧ n = 0 then (d : ℂ) else 0 := by
  rw [weylOp_def, trace_phaseWeyl]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    simp
  · rfl

/-- Hilbert–Schmidt trace orthogonality:
$\mathrm{Tr}[U(m, n)^\dagger U(m', n')] = d\,\delta_{m,m'}\delta_{n,n'}$. -/
theorem trace_weylOp_adjoint_mul (m n m' n' : ZMod d) :
    LinearMap.trace ℂ (EuclideanSpace ℂ (ZMod d))
        ((weylOp d m n).adjoint * weylOp d m' n') =
      if m = m' ∧ n = n' then (d : ℂ) else 0 := by
  have hmul : (weylOp d m n).adjoint * weylOp d m' n' =
      (star (halfPhase d m n) * halfPhase d m' n' * ZMod.stdAddChar ((m' - m) * n)) •
        (modOp d (m' - m) * transOp d (n' - n)) := by
    rw [weylOp_def, weylOp_def, map_smulₛₗ, starRingEnd_apply,
      Module.End.mul_eq_comp (modOp d m), LinearMap.adjoint_comp]
    simp_rw [← Module.End.mul_eq_comp]
    rw [transOp_adjoint, modOp_adjoint, smul_mul_assoc, mul_smul_comm, smul_smul,
      ← smul_smul (star (halfPhase d m n) * halfPhase d m' n') (ZMod.stdAddChar ((m' - m) * n))]
    refine congrArg
      (fun T : EuclideanSpace ℂ (ZMod d) →ₗ[ℂ] EuclideanSpace ℂ (ZMod d) ↦
        (star (halfPhase d m n) * halfPhase d m' n') • T) ?_
    ext ψ l
    simp only [mul_apply_eq_comp, LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul,
      transOp_apply, modOp_apply]
    have hl : l - (-n) = l + n := sub_neg_eq_add l n
    have hl2 : l + n - n' = l - (n' - n) := by ring
    have hchar : ZMod.stdAddChar ((-m) * (l + n)) * ZMod.stdAddChar (m' * (l + n)) =
        ZMod.stdAddChar ((m' - m) * n) * ZMod.stdAddChar ((m' - m) * l) := by
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1
      ring
    rw [hl, hl2]
    calc
      ZMod.stdAddChar (-m * (l + n)) * (ZMod.stdAddChar (m' * (l + n)) * ψ (l - (n' - n))) =
          (ZMod.stdAddChar (-m * (l + n)) * ZMod.stdAddChar (m' * (l + n))) *
            ψ (l - (n' - n)) := by ring
      _ = (ZMod.stdAddChar ((m' - m) * n) * ZMod.stdAddChar ((m' - m) * l)) *
            ψ (l - (n' - n)) := by rw [hchar]
      _ = ZMod.stdAddChar ((m' - m) * n) * (ZMod.stdAddChar ((m' - m) * l) *
            ψ (l - (n' - n))) := by ring
  rw [hmul, trace_phaseWeyl]
  by_cases h : m = m' ∧ n = n'
  · rcases h with ⟨rfl, rfl⟩
    simp only [sub_self, zero_mul, AddChar.map_zero_eq_one, mul_one, and_self, ↓reduceIte]
    change star (halfPhase d m n) * halfPhase d m n * (d : ℂ) = (d : ℂ)
    rw [star_halfPhase_mul, one_mul]
  · have hsub : ¬ (m' - m = 0 ∧ n' - n = 0) := by
      rintro ⟨hm, hn⟩
      exact h ⟨(sub_eq_zero.mp hm).symm, (sub_eq_zero.mp hn).symm⟩
    simp [h, hsub]

end

end WeylOperator

end Papers.arxiv_2412_18521
