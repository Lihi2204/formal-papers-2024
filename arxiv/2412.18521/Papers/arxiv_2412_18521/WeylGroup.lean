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

public import Papers.arxiv_2412_18521.Defs
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic

/-!
# Discrete Weyl–Heisenberg Group, Modular Forms, Matrix Elements, and Pauli Matrices

Formalization of Section 3 (`\label{weyl}`, lines 489–582) of *Weyl-Heisenberg covariant
quantization for the discrete torus* (`arXiv:2412.18521v1`) inside
`namespace Papers.arxiv_2412_18521`, under standard Lean axioms.

## Main declarations

* `DiscreteHeisenbergZ`, `DiscreteHeisenbergZ.mem_center_iff`, `weylZ`, `heisenbergRepZ`:
  integer-lifted Weyl–Heisenberg group $H_{\mathbb{Z}} = \mathbb{R} \times \mathbb{Z} \times
  \mathbb{Z}$, its center $\{(s, 0, 0)\}$, projective operators $U_{\mathbb{Z}}(m, n)$, and
  unitary representation $V(s, m, n)$.
* `oddHalf`, `DiscreteHeisenbergOdd`, `discreteHeisenbergOddMulEquiv`,
  `mem_center_discreteHeisenbergOdd_iff`, `weylOdd`, `heisenbergRepOdd`: modular $2^{-1} \in
  \mathbb{Z}_d$ for odd $d$, symplectic-cocycle group $H_{\mathrm{odd}}(\mathbb{Z}_d)$ (with
  `MulEquiv` to `TauCeti.HeisenbergGroup (ZMod d)`), its center, and its unitary representation.
* `weylOp_eq_weylZ_val`, `weylOp_adjoint_eq`, `weylOp_mul_eq`: wrap-around laws for `weylOp`.
* `weylOp_fourierVec`, `weylOp_basisFun`, `weylOp_basisFun_eq_exp`, `weylZ_basisFun`,
  `weylOdd_basisFun`, `inner_fourierVec_weylOp_fourierVec`, `inner_basisFun_weylZ_basisFun`,
  `inner_basisFun_weylOdd_basisFun`, `inner_basisFun_weylOp_basisFun`: basis actions & matrix
  elements.
* `pauliI`, `pauliX`, `pauliY`, `pauliZ`, `fourierMatrix`, `fourierMatrix_eq_toMatrix`,
  `fourierMatrix_two_zero_zero`, `fourierMatrix_two_zero_one`, `fourierMatrix_two_one_zero`,
  `fourierMatrix_two_one_one`, `weylOp_two_zero_zero`, `weylOp_two_zero_one`,
  `weylOp_two_one_zero`, `weylOp_two_one_one`: $d = 2$ Pauli matrix realizations of `weylOp` in
  both the Fourier basis $(U(m, n))_{kk'}$ (lines 566–581) and ket basis $(\widehat{U(m, n)})$.

## Source correspondence & errata notes

* Under canonical `ZMod.val` representatives, `weylOp` incurs `(-1)`-power wrap-around signs
  in adjoints, compositions, and ket matrix elements; `weylZ` and odd-$d$ `weylOdd` obey the
  group laws verbatim.
* At $d = 2$, the un-hatted Fourier-basis matrix $(U(m, n))_{kk'} =
  \langle e^2_k \mid U(m, n) e^2_{k'} \rangle$ (`fourierMatrix 2 m n`) matches all four displayed
  $2 \times 2$ matrices on lines 566–581 (`pauliI`, `pauliZ`, `pauliX`, and `-pauliY`), while the
  reciprocal ket-basis action (`toEuclideanLin`) realizes `pauliI`, `pauliX`, `pauliZ`, and
  `pauliY`.
-/

@[expose] public section

namespace Papers.arxiv_2412_18521

open scoped BigOperators InnerProductSpace ComplexConjugate

private lemma star_exp_I_mul_div (d : ℕ) (r : ℝ) :
    star (Complex.exp ((r : ℂ) * Complex.I / (d : ℂ))) =
      Complex.exp (-(r : ℂ) * Complex.I / (d : ℂ)) := by
  change starRingEnd ℂ (Complex.exp _) = _; rw [← Complex.exp_conj]; congr 1
  simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.conj_natCast]; ring

section PhaseHelpers
variable {d : ℕ} [NeZero d]

private lemma phaseWeyl_adjoint (c : ℂ) (m n : ZMod d) :
    (c • (modOp d m * transOp d n)).adjoint =
      (star c * ZMod.stdAddChar (-(m * n))) • (modOp d (-m) * transOp d (-n)) := by
  rw [map_smulₛₗ, starRingEnd_apply, Module.End.mul_eq_comp (modOp d m), LinearMap.adjoint_comp]
  simp_rw [← Module.End.mul_eq_comp]
  rw [transOp_adjoint, modOp_adjoint, transOp_mul_modOp, smul_smul]; simp [neg_mul, mul_neg]

private lemma phaseWeyl_mul (c₁ c₂ : ℂ) (m n m' n' : ZMod d) :
    (c₁ • (modOp d m * transOp d n)) * (c₂ • (modOp d m' * transOp d n')) =
      (c₁ * c₂ * ZMod.stdAddChar (-(m' * n))) • (modOp d (m + m') * transOp d (n + n')) := by
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← mul_assoc (modOp d m * transOp d n),
    mul_assoc (modOp d m), transOp_mul_modOp, mul_smul_comm, smul_mul_assoc, smul_smul,
    ← mul_assoc (modOp d m), modOp_mul, mul_assoc (modOp d (m + m')), transOp_mul]

private lemma phaseWeyl_adjoint_mul (c₁ c₂ : ℂ) (m n m' n' : ZMod d) :
    (c₁ • (modOp d m * transOp d n)).adjoint * (c₂ • (modOp d m' * transOp d n')) =
      (star c₁ * c₂ * ZMod.stdAddChar ((m' - m) * n)) •
        (modOp d (m' - m) * transOp d (n' - n)) := by
  rw [phaseWeyl_adjoint, phaseWeyl_mul, show -m + m' = m' - m from by ring,
    show -n + n' = n' - n from by ring,
    show star c₁ * ZMod.stdAddChar (-(m * n)) * c₂ * ZMod.stdAddChar (-(m' * -n)) =
      star c₁ * c₂ * (ZMod.stdAddChar (-(m * n)) * ZMod.stdAddChar (-(m' * -n))) from by ring,
    ← AddChar.map_add_eq_mul]; congr 3; ring

private lemma stdAddChar_neg_int_mul (a b : ℤ) :
    ZMod.stdAddChar (-((a : ZMod d) * (b : ZMod d))) =
      Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (b : ℂ) / (d : ℂ)) := by
  rw [show -((a : ZMod d) * (b : ZMod d)) = (((-(a * b) : ℤ) : ZMod d)) from by push_cast; ring,
    ZMod.stdAddChar_coe]; congr 1; push_cast; ring

end PhaseHelpers

/-! ### Integer-Lifted Discrete Weyl–Heisenberg Group and Representation -/

section IntegerHeisenberg

/-- Integer-lifted discrete Weyl–Heisenberg group
$H_{\mathbb{Z}} = \mathbb{R} \times \mathbb{Z} \times \mathbb{Z}$ with group law
$(s_1, m_1, n_1)(s_2, m_2, n_2) = (s_1 + s_2 + (m_1 n_2 - m_2 n_1)/2, m_1 + m_2, n_1 + n_2)$. -/
@[ext]
structure DiscreteHeisenbergZ where
  /-- Central phase parameter $s \in \mathbb{R}$. -/
  s : ℝ
  /-- Momentum / frequency integer shift $m \in \mathbb{Z}$. -/
  m : ℤ
  /-- Position / translation integer shift $n \in \mathbb{Z}$. -/
  n : ℤ

namespace DiscreteHeisenbergZ

noncomputable instance : Group DiscreteHeisenbergZ where
  one := ⟨0, 0, 0⟩
  mul g₁ g₂ :=
    ⟨g₁.s + g₂.s + ((g₁.m * g₂.n - g₂.m * g₁.n : ℤ) : ℝ) / 2, g₁.m + g₂.m, g₁.n + g₂.n⟩
  inv g := ⟨-g.s, -g.m, -g.n⟩
  mul_assoc g₁ g₂ g₃ := by
    ext <;> [change g₁.s + g₂.s + ((g₁.m * g₂.n - g₂.m * g₁.n : ℤ) : ℝ) / 2 + g₃.s +
        (((g₁.m + g₂.m) * g₃.n - g₃.m * (g₁.n + g₂.n) : ℤ) : ℝ) / 2 =
      g₁.s + (g₂.s + g₃.s + ((g₂.m * g₃.n - g₃.m * g₂.n : ℤ) : ℝ) / 2) +
        ((g₁.m * (g₂.n + g₃.n) - (g₂.m + g₃.m) * g₁.n : ℤ) : ℝ) / 2;
      change g₁.m + g₂.m + g₃.m = g₁.m + (g₂.m + g₃.m);
      change g₁.n + g₂.n + g₃.n = g₁.n + (g₂.n + g₃.n)] <;> [push_cast; skip; skip] <;> ring
  one_mul g := by ext <;> [change 0 + g.s + ((0 * g.n - g.m * 0 : ℤ) : ℝ) / 2 = g.s;
    change 0 + g.m = g.m; change 0 + g.n = g.n] <;> simp
  mul_one g := by ext <;> [change g.s + 0 + ((g.m * 0 - 0 * g.n : ℤ) : ℝ) / 2 = g.s;
    change g.m + 0 = g.m; change g.n + 0 = g.n] <;> simp
  inv_mul_cancel g := by ext <;> [change -g.s + g.s + (((-g.m) * g.n - g.m * (-g.n) : ℤ) : ℝ) / 2
    = 0; change -g.m + g.m = 0; change -g.n + g.n = 0] <;> [push_cast; skip; skip] <;> ring

/-- Central coordinate of `1 : DiscreteHeisenbergZ`. -/
@[simp] theorem one_s : (1 : DiscreteHeisenbergZ).s = 0 := rfl
/-- Momentum coordinate of `1 : DiscreteHeisenbergZ`. -/
@[simp] theorem one_m : (1 : DiscreteHeisenbergZ).m = 0 := rfl
/-- Position coordinate of `1 : DiscreteHeisenbergZ`. -/
@[simp] theorem one_n : (1 : DiscreteHeisenbergZ).n = 0 := rfl
/-- Central coordinate of `g₁ * g₂` in `DiscreteHeisenbergZ`. -/
@[simp] theorem mul_s (g₁ g₂ : DiscreteHeisenbergZ) :
    (g₁ * g₂).s = g₁.s + g₂.s + ((g₁.m * g₂.n - g₂.m * g₁.n : ℤ) : ℝ) / 2 := rfl
/-- Momentum coordinate of `g₁ * g₂` in `DiscreteHeisenbergZ`. -/
@[simp] theorem mul_m (g₁ g₂ : DiscreteHeisenbergZ) : (g₁ * g₂).m = g₁.m + g₂.m := rfl
/-- Position coordinate of `g₁ * g₂` in `DiscreteHeisenbergZ`. -/
@[simp] theorem mul_n (g₁ g₂ : DiscreteHeisenbergZ) : (g₁ * g₂).n = g₁.n + g₂.n := rfl
/-- Central coordinate of `g⁻¹` in `DiscreteHeisenbergZ`. -/
@[simp] theorem inv_s (g : DiscreteHeisenbergZ) : g⁻¹.s = -g.s := rfl
/-- Momentum coordinate of `g⁻¹` in `DiscreteHeisenbergZ`. -/
@[simp] theorem inv_m (g : DiscreteHeisenbergZ) : g⁻¹.m = -g.m := rfl
/-- Position coordinate of `g⁻¹` in `DiscreteHeisenbergZ`. -/
@[simp] theorem inv_n (g : DiscreteHeisenbergZ) : g⁻¹.n = -g.n := rfl

/-- An element of `DiscreteHeisenbergZ` belongs to the center iff its momentum and position shifts
vanish, identifying the center with $\{(s, 0, 0) : s \in \mathbb{R}\}$. -/
theorem mem_center_iff (g : DiscreteHeisenbergZ) :
    g ∈ Subgroup.center DiscreteHeisenbergZ ↔ g.m = 0 ∧ g.n = 0 := by
  rw [Subgroup.mem_center_iff]
  refine ⟨fun hc ↦ ?_, fun ⟨hm, hn⟩ h ↦ ?_⟩
  · have h1 := congrArg DiscreteHeisenbergZ.s (hc ⟨0, 1, 0⟩)
    have h2 := congrArg DiscreteHeisenbergZ.s (hc ⟨0, 0, 1⟩)
    simp only [mul_s] at h1 h2
    have hn0 : (g.n : ℝ) = 0 := by push_cast at h1; linarith
    have hm0 : (g.m : ℝ) = 0 := by push_cast at h2; linarith
    exact ⟨Int.cast_eq_zero.mp hm0, Int.cast_eq_zero.mp hn0⟩
  · ext <;> simp [hm, hn, add_comm]

end DiscreteHeisenbergZ

/-- Integer-lifted Weyl displacement operator
$U_{\mathbb{Z}}(m, n) = e^{-i\pi m n / d} E_{m \bmod d} T_{n \bmod d}$. -/
noncomputable def weylZ (d : ℕ) [NeZero d] (m n : ℤ) :
    EuclideanSpace ℂ (ZMod d) →ₗ[ℂ] EuclideanSpace ℂ (ZMod d) :=
  Complex.exp (-Complex.I * Real.pi * (m : ℂ) * (n : ℂ) / (d : ℂ)) •
    (modOp d (m : ZMod d) * transOp d (n : ZMod d))

/-- Definitional formula for `weylZ`. -/
theorem weylZ_def (d : ℕ) [NeZero d] (m n : ℤ) :
    weylZ d m n = Complex.exp (-Complex.I * Real.pi * (m : ℂ) * (n : ℂ) / (d : ℂ)) •
      (modOp d (m : ZMod d) * transOp d (n : ZMod d)) := rfl

section
variable {d : ℕ} [NeZero d]

/-- Pointwise evaluation of `weylZ`. -/
@[simp, grind =]
theorem weylZ_apply (m n : ℤ) (ψ : EuclideanSpace ℂ (ZMod d)) (l : ZMod d) :
    weylZ d m n ψ l = Complex.exp (-Complex.I * Real.pi * (m : ℂ) * (n : ℂ) / (d : ℂ)) *
      ZMod.stdAddChar ((m : ZMod d) * l) * ψ (l - (n : ZMod d)) := by
  simp only [weylZ_def, LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul, mul_apply_eq_comp,
    modOp_apply, transOp_apply]; ring

/-- `weylZ` at `(0, 0)` is the identity operator. -/
@[simp] theorem weylZ_zero_zero : weylZ d 0 0 = 1 := by simp [weylZ_def]

/-- Adjoint of `weylZ d m n` is `weylZ d (-m) (-n)` with no modular wrap-around sign. -/
theorem weylZ_adjoint (m n : ℤ) : (weylZ d m n).adjoint = weylZ d (-m) (-n) := by
  rw [weylZ_def, weylZ_def, phaseWeyl_adjoint,
    show -(m : ZMod d) = ((-m : ℤ) : ZMod d) from by push_cast; rfl,
    show -(n : ZMod d) = ((-n : ℤ) : ZMod d) from by push_cast; rfl]
  refine congrArg (fun c : ℂ ↦ c • _) ?_
  rw [show -Complex.I * Real.pi * (m : ℂ) * (n : ℂ) / (d : ℂ) =
      ((-Real.pi * (m : ℝ) * (n : ℝ) : ℝ) : ℂ) * Complex.I / (d : ℂ) from by push_cast; ring,
    star_exp_I_mul_div d, stdAddChar_neg_int_mul, ← Complex.exp_add]; congr 1; push_cast; ring

/-- Symplectic composition law for `weylZ`:
$U_{\mathbb{Z}}(m, n) U_{\mathbb{Z}}(m', n') =
e^{i\pi (m n' - n m')/d} U_{\mathbb{Z}}(m + m', n + n')$. -/
theorem weylZ_mul (m n m' n' : ℤ) :
    weylZ d m n * weylZ d m' n' =
      Complex.exp (Complex.I * Real.pi * ((m * n' - n * m' : ℤ) : ℂ) / (d : ℂ)) •
        weylZ d (m + m') (n + n') := by
  rw [weylZ_def, weylZ_def, weylZ_def, phaseWeyl_mul, smul_smul,
    show (m : ZMod d) + (m' : ZMod d) = ((m + m' : ℤ) : ZMod d) from by push_cast; rfl,
    show (n : ZMod d) + (n' : ZMod d) = ((n + n' : ℤ) : ZMod d) from by push_cast; rfl]
  refine congrArg (fun c : ℂ ↦ c • _) ?_
  rw [stdAddChar_neg_int_mul, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- Left unitarity of `weylZ`: $U_{\mathbb{Z}}(m, n)^\dagger U_{\mathbb{Z}}(m, n) = 1$. -/
@[simp] theorem weylZ_adjoint_mul (m n : ℤ) : (weylZ d m n).adjoint * weylZ d m n = 1 := by
  rw [weylZ_adjoint, weylZ_mul, show (-m : ℤ) + m = 0 from by ring,
    show (-n : ℤ) + n = 0 from by ring, show (-m : ℤ) * n - (-n) * m = 0 from by ring]; simp

/-- Right unitarity of `weylZ`: $U_{\mathbb{Z}}(m, n) U_{\mathbb{Z}}(m, n)^\dagger = 1$. -/
@[simp] theorem weylZ_mul_adjoint (m n : ℤ) : weylZ d m n * (weylZ d m n).adjoint = 1 := by
  rw [weylZ_adjoint, weylZ_mul, show m + (-m : ℤ) = 0 from by ring,
    show n + (-n : ℤ) = 0 from by ring, show m * (-n : ℤ) - n * (-m) = 0 from by ring]; simp

/-- Conjugation law for `weylZ`. -/
theorem weylZ_conj (m n m' n' : ℤ) :
    weylZ d m' n' * weylZ d m n * (weylZ d m' n').adjoint =
      ZMod.stdAddChar (-((m * n' - m' * n : ℤ) : ZMod d)) • weylZ d m n := by
  simpa only [weylZ_def, show -(((m : ZMod d) * (n' : ZMod d)) - (m' : ZMod d) * (n : ZMod d)) =
    (-((m * n' - m' * n : ℤ) : ZMod d)) from by push_cast; ring] using
    phaseWeyl_conj _ _ (by
      rw [show -Complex.I * Real.pi * (m' : ℂ) * (n' : ℂ) / (d : ℂ) =
          ((-Real.pi * (m' : ℝ) * (n' : ℝ) : ℝ) : ℂ) * Complex.I / (d : ℂ) from by
            push_cast; ring,
        star_exp_I_mul_div d, ← Complex.exp_add]; convert Complex.exp_zero; ring)
      (m : ZMod d) (n : ZMod d) (m' : ZMod d) (n' : ZMod d)

/-- Trace of `weylZ`. -/
theorem trace_weylZ (m n : ℤ) :
    LinearMap.trace ℂ (EuclideanSpace ℂ (ZMod d)) (weylZ d m n) =
      if (m : ZMod d) = 0 ∧ (n : ZMod d) = 0 then
        Complex.exp (-Complex.I * Real.pi * (m : ℂ) * (n : ℂ) / (d : ℂ)) * (d : ℂ)
      else 0 := by rw [weylZ_def, trace_phaseWeyl]

end

/-- Unitary irreducible representation $V(s, m, n) = e^{2\pi i s / d} U_{\mathbb{Z}}(m, n)$
of `DiscreteHeisenbergZ` on $L^2(\mathbb{Z}_d)$. -/
noncomputable def heisenbergRepZ (d : ℕ) [NeZero d] (g : DiscreteHeisenbergZ) :
    EuclideanSpace ℂ (ZMod d) →ₗ[ℂ] EuclideanSpace ℂ (ZMod d) :=
  Complex.exp (2 * Real.pi * Complex.I * (g.s : ℂ) / (d : ℂ)) • weylZ d g.m g.n

/-- Definitional formula for `heisenbergRepZ`. -/
theorem heisenbergRepZ_def (d : ℕ) [NeZero d] (g : DiscreteHeisenbergZ) :
    heisenbergRepZ d g =
      Complex.exp (2 * Real.pi * Complex.I * (g.s : ℂ) / (d : ℂ)) • weylZ d g.m g.n := rfl

section
variable {d : ℕ} [NeZero d]

/-- Pointwise evaluation of `heisenbergRepZ`. -/
@[simp, grind =]
theorem heisenbergRepZ_apply (g : DiscreteHeisenbergZ) (ψ : EuclideanSpace ℂ (ZMod d))
    (l : ZMod d) :
    heisenbergRepZ d g ψ l = Complex.exp (2 * Real.pi * Complex.I * (g.s : ℂ) / (d : ℂ)) *
      (Complex.exp (-Complex.I * Real.pi * (g.m : ℂ) * (g.n : ℂ) / (d : ℂ)) *
        ZMod.stdAddChar ((g.m : ZMod d) * l) * ψ (l - (g.n : ZMod d))) := by
  simp [heisenbergRepZ_def]

/-- `heisenbergRepZ` maps the identity `1` to `1`. -/
@[simp] theorem heisenbergRepZ_one : heisenbergRepZ d 1 = 1 := by simp [heisenbergRepZ_def]

/-- Group homomorphism law for `heisenbergRepZ`: $V(g_1) V(g_2) = V(g_1 g_2)$. -/
theorem heisenbergRepZ_mul (g₁ g₂ : DiscreteHeisenbergZ) :
    heisenbergRepZ d g₁ * heisenbergRepZ d g₂ = heisenbergRepZ d (g₁ * g₂) := by
  rw [heisenbergRepZ_def, heisenbergRepZ_def, heisenbergRepZ_def, smul_mul_assoc,
    mul_smul_comm, weylZ_mul, smul_smul, smul_smul, ← Complex.exp_add, ← Complex.exp_add]
  congr 2; simp only [DiscreteHeisenbergZ.mul_s]; push_cast; ring

/-- Inverse / adjoint law for `heisenbergRepZ`: $V(g)^\dagger = V(g^{-1})$. -/
theorem heisenbergRepZ_inv (g : DiscreteHeisenbergZ) :
    (heisenbergRepZ d g).adjoint = heisenbergRepZ d g⁻¹ := by
  rw [heisenbergRepZ_def, heisenbergRepZ_def, map_smulₛₗ, starRingEnd_apply, weylZ_adjoint,
    show 2 * Real.pi * Complex.I * (g.s : ℂ) / (d : ℂ) =
      ((2 * Real.pi * g.s : ℝ) : ℂ) * Complex.I / (d : ℂ) from by push_cast; ring,
    star_exp_I_mul_div d]
  congr 2; simp only [DiscreteHeisenbergZ.inv_s]; push_cast; ring

/-- Unitarity of `heisenbergRepZ`: $V(g)^\dagger V(g) = 1$. -/
@[simp] theorem heisenbergRepZ_adjoint_mul (g : DiscreteHeisenbergZ) :
    (heisenbergRepZ d g).adjoint * heisenbergRepZ d g = 1 := by
  rw [heisenbergRepZ_inv, heisenbergRepZ_mul, inv_mul_cancel, heisenbergRepZ_one]

/-- Unitarity of `heisenbergRepZ`: $V(g) V(g)^\dagger = 1$. -/
@[simp] theorem heisenbergRepZ_mul_adjoint (g : DiscreteHeisenbergZ) :
    heisenbergRepZ d g * (heisenbergRepZ d g).adjoint = 1 := by
  rw [heisenbergRepZ_inv, heisenbergRepZ_mul, mul_inv_cancel, heisenbergRepZ_one]

end

/-- `heisenbergRepZ` bundled as a `MonoidHom` into `Module.End ℂ (EuclideanSpace ℂ (ZMod d))`. -/
noncomputable def heisenbergRepZHom (d : ℕ) [NeZero d] :
    DiscreteHeisenbergZ →* (EuclideanSpace ℂ (ZMod d) →ₗ[ℂ] EuclideanSpace ℂ (ZMod d)) where
  toFun := heisenbergRepZ d
  map_one' := heisenbergRepZ_one
  map_mul' x y := (heisenbergRepZ_mul x y).symm

end IntegerHeisenberg

/-! ### Odd-Dimension Modular Weyl–Heisenberg Group and Operators -/

section OddHeisenberg

/-- Modular inverse of $2$ in $\mathbb{Z}_d$ for odd $d$, defined by $((d + 1) / 2 : \mathbb{N})$.
-/
def oddHalf (d : ℕ) : ZMod d := (((d + 1) / 2 : ℕ) : ZMod d)

/-- In odd dimension $d$, $2 \cdot \mathrm{oddHalf}(d) = 1$ in $\mathbb{Z}_d$. -/
theorem two_mul_oddHalf {d : ℕ} (hd : Odd d) : (2 : ZMod d) * oddHalf d = 1 := by
  rcases hd with ⟨k, rfl⟩
  have hk : 2 * ((2 * k + 1 + 1) / 2) = (2 * k + 1) + 1 := by omega
  have h2 : (2 : ZMod (2 * k + 1)) = ((2 : ℕ) : ZMod (2 * k + 1)) := rfl
  rw [oddHalf, h2, ← Nat.cast_mul, hk, Nat.cast_add, Nat.cast_one, ZMod.natCast_self, zero_add]

/-- In odd dimension $d$, $\mathrm{oddHalf}(d) + \mathrm{oddHalf}(d) = 1$ in $\mathbb{Z}_d$. -/
theorem oddHalf_add_oddHalf {d : ℕ} (hd : Odd d) : oddHalf d + oddHalf d = 1 := by
  rw [← two_mul, two_mul_oddHalf hd]

/-- Modular Weyl–Heisenberg group $H_{\mathrm{odd}}(\mathbb{Z}_d) = \mathbb{Z}_d^3$ for odd
dimension $d$. -/
@[ext]
structure DiscreteHeisenbergOdd (d : ℕ) where
  /-- Central phase parameter $s \in \mathbb{Z}_d$. -/
  s : ZMod d
  /-- Momentum shift $m \in \mathbb{Z}_d$. -/
  m : ZMod d
  /-- Position shift $n \in \mathbb{Z}_d$. -/
  n : ZMod d

/-- Identity element $(0, 0, 0)$ of `DiscreteHeisenbergOdd d`. -/
def oddOne (d : ℕ) : DiscreteHeisenbergOdd d := ⟨0, 0, 0⟩
/-- Group multiplication on `DiscreteHeisenbergOdd d` using `oddHalf d` as modular $1/2$. -/
def oddMul {d : ℕ} (g₁ g₂ : DiscreteHeisenbergOdd d) : DiscreteHeisenbergOdd d :=
  ⟨g₁.s + g₂.s + oddHalf d * (g₁.m * g₂.n - g₂.m * g₁.n), g₁.m + g₂.m, g₁.n + g₂.n⟩
/-- Inverse element $(-s, -m, -n)$ in `DiscreteHeisenbergOdd d`. -/
def oddInv {d : ℕ} (g : DiscreteHeisenbergOdd d) : DiscreteHeisenbergOdd d := ⟨-g.s, -g.m, -g.n⟩

/-- Central coordinate of `oddOne d`. -/
@[simp] theorem oddOne_s (d : ℕ) : (oddOne d).s = 0 := rfl
/-- Momentum coordinate of `oddOne d`. -/
@[simp] theorem oddOne_m (d : ℕ) : (oddOne d).m = 0 := rfl
/-- Position coordinate of `oddOne d`. -/
@[simp] theorem oddOne_n (d : ℕ) : (oddOne d).n = 0 := rfl
/-- Central coordinate of `oddMul g₁ g₂`. -/
@[simp] theorem oddMul_s {d : ℕ} (g₁ g₂ : DiscreteHeisenbergOdd d) :
    (oddMul g₁ g₂).s = g₁.s + g₂.s + oddHalf d * (g₁.m * g₂.n - g₂.m * g₁.n) := rfl
/-- Momentum coordinate of `oddMul g₁ g₂`. -/
@[simp] theorem oddMul_m {d : ℕ} (g₁ g₂ : DiscreteHeisenbergOdd d) :
    (oddMul g₁ g₂).m = g₁.m + g₂.m := rfl
/-- Position coordinate of `oddMul g₁ g₂`. -/
@[simp] theorem oddMul_n {d : ℕ} (g₁ g₂ : DiscreteHeisenbergOdd d) :
    (oddMul g₁ g₂).n = g₁.n + g₂.n := rfl
/-- Central coordinate of `oddInv g`. -/
@[simp] theorem oddInv_s {d : ℕ} (g : DiscreteHeisenbergOdd d) : (oddInv g).s = -g.s := rfl
/-- Momentum coordinate of `oddInv g`. -/
@[simp] theorem oddInv_m {d : ℕ} (g : DiscreteHeisenbergOdd d) : (oddInv g).m = -g.m := rfl
/-- Position coordinate of `oddInv g`. -/
@[simp] theorem oddInv_n {d : ℕ} (g : DiscreteHeisenbergOdd d) : (oddInv g).n = -g.n := rfl

/-- Associativity of `oddMul`. -/
theorem oddMul_assoc {d : ℕ} (g₁ g₂ g₃ : DiscreteHeisenbergOdd d) :
    oddMul (oddMul g₁ g₂) g₃ = oddMul g₁ (oddMul g₂ g₃) := by ext <;> simp <;> ring
/-- Left identity law for `oddMul` and `oddOne`. -/
@[simp] theorem oddOne_oddMul {d : ℕ} (g : DiscreteHeisenbergOdd d) :
    oddMul (oddOne d) g = g := by ext <;> simp
/-- Right identity law for `oddMul` and `oddOne`. -/
@[simp] theorem oddMul_oddOne {d : ℕ} (g : DiscreteHeisenbergOdd d) :
    oddMul g (oddOne d) = g := by ext <;> simp
/-- Left inverse law for `oddMul` and `oddInv`. -/
@[simp] theorem oddInv_oddMul {d : ℕ} (g : DiscreteHeisenbergOdd d) :
    oddMul (oddInv g) g = oddOne d := by ext <;> simp
/-- Right inverse law for `oddMul` and `oddInv`. -/
@[simp] theorem oddMul_oddInv {d : ℕ} (g : DiscreteHeisenbergOdd d) :
    oddMul g (oddInv g) = oddOne d := by ext <;> simp

/-- Group structure on `DiscreteHeisenbergOdd d` with multiplication `oddMul`, identity `oddOne d`,
and inverse `oddInv`. -/
instance (d : ℕ) : Group (DiscreteHeisenbergOdd d) where
  one := oddOne d
  mul := oddMul
  inv := oddInv
  mul_assoc := oddMul_assoc
  one_mul := oddOne_oddMul
  mul_one := oddMul_oddOne
  inv_mul_cancel := oddInv_oddMul

/-- Group isomorphism between the symplectic-cocycle modular Weyl–Heisenberg group
`DiscreteHeisenbergOdd d` (for odd $d$) and the polarized Heisenberg group
`TauCeti.HeisenbergGroup (ZMod d)`. -/
def discreteHeisenbergOddMulEquiv {d : ℕ} (hd : Odd d) :
    DiscreteHeisenbergOdd d ≃* TauCeti.HeisenbergGroup (ZMod d) where
  toFun g := ⟨g.m, g.n, g.s + oddHalf d * g.m * g.n⟩
  invFun a := ⟨a.z - oddHalf d * a.x * a.y, a.x, a.y⟩
  left_inv g := by ext <;> simp
  right_inv a := by ext <;> simp
  map_mul' g₁ g₂ := by
    ext
    · rfl
    · rfl
    · change (oddMul g₁ g₂).s + oddHalf d * (g₁.m + g₂.m) * (g₁.n + g₂.n) =
        (g₁.s + oddHalf d * g₁.m * g₁.n) + (g₂.s + oddHalf d * g₂.m * g₂.n) + g₁.m * g₂.n
      simp only [oddMul_s]
      calc g₁.s + g₂.s + oddHalf d * (g₁.m * g₂.n - g₂.m * g₁.n) +
            oddHalf d * (g₁.m + g₂.m) * (g₁.n + g₂.n)
          = (g₁.s + oddHalf d * g₁.m * g₁.n) + (g₂.s + oddHalf d * g₂.m * g₂.n) +
              (oddHalf d + oddHalf d) * g₁.m * g₂.n := by ring
        _ = (g₁.s + oddHalf d * g₁.m * g₁.n) + (g₂.s + oddHalf d * g₂.m * g₂.n) +
              g₁.m * g₂.n := by rw [oddHalf_add_oddHalf hd, one_mul]

/-- For odd dimension $d$, the center of `DiscreteHeisenbergOdd d` consists precisely of the
purely central elements $\{(s, 0, 0) : s \in \mathbb{Z}_d\}$. -/
theorem mem_center_discreteHeisenbergOdd_iff {d : ℕ} (hd : Odd d)
    (g : DiscreteHeisenbergOdd d) :
    g ∈ Subgroup.center (DiscreteHeisenbergOdd d) ↔ g.m = 0 ∧ g.n = 0 := by
  rw [Subgroup.mem_center_iff]
  refine ⟨fun hc ↦ ?_, fun ⟨hm, hn⟩ h ↦ ?_⟩
  · have h1 := congrArg DiscreteHeisenbergOdd.s (hc ⟨0, 1, 0⟩)
    have h2 := congrArg DiscreteHeisenbergOdd.s (hc ⟨0, 0, 1⟩)
    change (0 : ZMod d) + g.s + oddHalf d * (1 * g.n - g.m * 0) =
      g.s + 0 + oddHalf d * (g.m * 0 - 1 * g.n) at h1
    change (0 : ZMod d) + g.s + oddHalf d * (0 * g.n - g.m * 1) =
      g.s + 0 + oddHalf d * (g.m * 1 - 0 * g.n) at h2
    have hn0 : g.n = 0 := by linear_combination h1 - g.n * two_mul_oddHalf hd
    have hm0 : g.m = 0 := by linear_combination -h2 - g.m * two_mul_oddHalf hd
    exact ⟨hm0, hn0⟩
  · ext <;> [change h.s + g.s + oddHalf d * (h.m * g.n - g.m * h.n) =
      g.s + h.s + oddHalf d * (g.m * h.n - h.m * g.n);
      change h.m + g.m = g.m + h.m; change h.n + g.n = g.n + h.n] <;> simp [hm, hn, add_comm]

/-- Odd-dimension modular Weyl displacement operator
$U_{\mathrm{odd}}(m, n) = e^{-2\pi i \cdot 2^{-1} m n / d} E_m T_n$. -/
noncomputable def weylOdd (d : ℕ) [NeZero d] (m n : ZMod d) :
    EuclideanSpace ℂ (ZMod d) →ₗ[ℂ] EuclideanSpace ℂ (ZMod d) :=
  ZMod.stdAddChar (-(oddHalf d * m * n)) • (modOp d m * transOp d n)

/-- Definitional formula for `weylOdd`. -/
theorem weylOdd_def (d : ℕ) [NeZero d] (m n : ZMod d) :
    weylOdd d m n = ZMod.stdAddChar (-(oddHalf d * m * n)) • (modOp d m * transOp d n) := rfl

section
variable {d : ℕ} [NeZero d]

/-- Pointwise evaluation of `weylOdd`. -/
@[simp, grind =]
theorem weylOdd_apply (m n : ZMod d) (ψ : EuclideanSpace ℂ (ZMod d)) (l : ZMod d) :
    weylOdd d m n ψ l =
      ZMod.stdAddChar (-(oddHalf d * m * n)) * ZMod.stdAddChar (m * l) * ψ (l - n) := by
  simp only [weylOdd_def, LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul, mul_apply_eq_comp,
    modOp_apply, transOp_apply]; ring

/-- `weylOdd` at `(0, 0)` is the identity operator. -/
@[simp] theorem weylOdd_zero_zero : weylOdd d 0 0 = 1 := by simp [weylOdd_def]

/-- Adjoint of `weylOdd d m n` in odd dimension $d$ is `weylOdd d (-m) (-n)`. -/
theorem weylOdd_adjoint (hd : Odd d) (m n : ZMod d) :
    (weylOdd d m n).adjoint = weylOdd d (-m) (-n) := by
  rw [weylOdd_def, weylOdd_def, phaseWeyl_adjoint, star_stdAddChar, ← AddChar.map_add_eq_mul]
  congr 2; linear_combination (m * n) * two_mul_oddHalf hd

/-- Exact modular composition law for `weylOdd` in odd dimension $d$. -/
theorem weylOdd_mul (hd : Odd d) (m n m' n' : ZMod d) :
    weylOdd d m n * weylOdd d m' n' =
      ZMod.stdAddChar (oddHalf d * (m * n' - n * m')) • weylOdd d (m + m') (n + n') := by
  rw [weylOdd_def, weylOdd_def, weylOdd_def, phaseWeyl_mul, smul_smul, ← AddChar.map_add_eq_mul,
    ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 2; linear_combination (m' * n) * two_mul_oddHalf hd

/-- Left unitarity of `weylOdd`: $U_{\mathrm{odd}}(m, n)^\dagger U_{\mathrm{odd}}(m, n) = 1$. -/
@[simp] theorem weylOdd_adjoint_mul (m n : ZMod d) :
    (weylOdd d m n).adjoint * weylOdd d m n = 1 := by
  rw [weylOdd_def, phaseWeyl_adjoint_mul, star_stdAddChar]
  simp [neg_neg, ← AddChar.map_add_eq_mul]

/-- Right unitarity of `weylOdd`: $U_{\mathrm{odd}}(m, n) U_{\mathrm{odd}}(m, n)^\dagger = 1$. -/
@[simp] theorem weylOdd_mul_adjoint (m n : ZMod d) :
    weylOdd d m n * (weylOdd d m n).adjoint = 1 := by
  rw [weylOdd_def, phaseWeyl_adjoint, phaseWeyl_mul, star_stdAddChar]
  simp only [add_neg_cancel, modOp_zero, transOp_zero, mul_one, neg_neg]
  rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul,
    show -(oddHalf d * m * n) + (oddHalf d * m * n + -(m * n)) + -(-m * n) = 0 from by ring,
    AddChar.map_zero_eq_one, one_smul]

/-- Conjugation law for `weylOdd`. -/
theorem weylOdd_conj (m n m' n' : ZMod d) :
    weylOdd d m' n' * weylOdd d m n * (weylOdd d m' n').adjoint =
      ZMod.stdAddChar (-(m * n' - m' * n)) • weylOdd d m n := by
  simpa only [weylOdd_def] using phaseWeyl_conj _ _
    (by rw [star_stdAddChar, ← AddChar.map_add_eq_mul]; simp) m n m' n'

/-- Trace of `weylOdd`: $\mathrm{Tr}[U_{\mathrm{odd}}(m, n)] = d\,\delta_{m,0}\delta_{n,0}$. -/
theorem trace_weylOdd (m n : ZMod d) :
    LinearMap.trace ℂ (EuclideanSpace ℂ (ZMod d)) (weylOdd d m n) =
      if m = 0 ∧ n = 0 then (d : ℂ) else 0 := by
  rw [weylOdd_def, trace_phaseWeyl]
  split_ifs with h <;> [rcases h with ⟨rfl, rfl⟩; skip] <;> simp

/-- Hilbert–Schmidt trace orthogonality for `weylOdd`:
$\mathrm{Tr}[U_{\mathrm{odd}}(m, n)^\dagger U_{\mathrm{odd}}(m', n')] =
d\,\delta_{m,m'}\delta_{n,n'}$. -/
theorem trace_weylOdd_adjoint_mul (m n m' n' : ZMod d) :
    LinearMap.trace ℂ (EuclideanSpace ℂ (ZMod d)) ((weylOdd d m n).adjoint * weylOdd d m' n') =
      if m = m' ∧ n = n' then (d : ℂ) else 0 := by
  rw [weylOdd_def, weylOdd_def, phaseWeyl_adjoint_mul, trace_phaseWeyl]
  by_cases h : m = m' ∧ n = n'
  · rcases h with ⟨rfl, rfl⟩; simp [star_stdAddChar, ← AddChar.map_add_eq_mul]
  · simp [h, show ¬ (m' - m = 0 ∧ n' - n = 0) from
      fun ⟨hm, hn⟩ ↦ h ⟨(sub_eq_zero.mp hm).symm, (sub_eq_zero.mp hn).symm⟩]

end

/-- Unitary representation $V_{\mathrm{odd}}(s, m, n) = e^{2\pi i s / d} U_{\mathrm{odd}}(m, n)$
of `DiscreteHeisenbergOdd d` on $L^2(\mathbb{Z}_d)$. -/
noncomputable def heisenbergRepOdd (d : ℕ) [NeZero d] (g : DiscreteHeisenbergOdd d) :
    EuclideanSpace ℂ (ZMod d) →ₗ[ℂ] EuclideanSpace ℂ (ZMod d) :=
  ZMod.stdAddChar g.s • weylOdd d g.m g.n

/-- Definitional formula for `heisenbergRepOdd`. -/
theorem heisenbergRepOdd_def (d : ℕ) [NeZero d] (g : DiscreteHeisenbergOdd d) :
    heisenbergRepOdd d g = ZMod.stdAddChar g.s • weylOdd d g.m g.n := rfl

section
variable {d : ℕ} [NeZero d]

/-- Pointwise evaluation of `heisenbergRepOdd`. -/
@[simp, grind =]
theorem heisenbergRepOdd_apply (g : DiscreteHeisenbergOdd d)
    (ψ : EuclideanSpace ℂ (ZMod d)) (l : ZMod d) :
    heisenbergRepOdd d g ψ l = ZMod.stdAddChar g.s *
      (ZMod.stdAddChar (-(oddHalf d * g.m * g.n)) * ZMod.stdAddChar (g.m * l) * ψ (l - g.n)) := by
  simp [heisenbergRepOdd_def]

/-- `heisenbergRepOdd` maps `oddOne d` to `1`. -/
@[simp] theorem heisenbergRepOdd_one : heisenbergRepOdd d (oddOne d) = 1 := by
  simp [heisenbergRepOdd_def]

/-- Exact group homomorphism law for `heisenbergRepOdd` in odd dimension $d$. -/
theorem heisenbergRepOdd_mul (hd : Odd d) (g₁ g₂ : DiscreteHeisenbergOdd d) :
    heisenbergRepOdd d g₁ * heisenbergRepOdd d g₂ = heisenbergRepOdd d (oddMul g₁ g₂) := by
  rw [heisenbergRepOdd_def, heisenbergRepOdd_def, heisenbergRepOdd_def, smul_mul_assoc,
    mul_smul_comm, weylOdd_mul hd, smul_smul, smul_smul, ← AddChar.map_add_eq_mul,
    ← AddChar.map_add_eq_mul]; simp only [oddMul_s, oddMul_m, oddMul_n]; congr 2; ring

/-- Inverse / adjoint law for `heisenbergRepOdd` in odd dimension $d$. -/
theorem heisenbergRepOdd_inv (hd : Odd d) (g : DiscreteHeisenbergOdd d) :
    (heisenbergRepOdd d g).adjoint = heisenbergRepOdd d (oddInv g) := by
  rw [heisenbergRepOdd_def, heisenbergRepOdd_def, map_smulₛₗ, starRingEnd_apply,
    weylOdd_adjoint hd, star_stdAddChar]; rfl

/-- Unitarity of `heisenbergRepOdd`: $V_{\mathrm{odd}}(g)^\dagger V_{\mathrm{odd}}(g) = 1$. -/
@[simp] theorem heisenbergRepOdd_adjoint_mul (g : DiscreteHeisenbergOdd d) :
    (heisenbergRepOdd d g).adjoint * heisenbergRepOdd d g = 1 := by
  rw [heisenbergRepOdd_def, map_smulₛₗ, starRingEnd_apply, smul_mul_assoc, mul_smul_comm,
    smul_smul, star_stdAddChar, ← AddChar.map_add_eq_mul]; simp

/-- Unitarity of `heisenbergRepOdd`: $V_{\mathrm{odd}}(g) V_{\mathrm{odd}}(g)^\dagger = 1$. -/
@[simp] theorem heisenbergRepOdd_mul_adjoint (g : DiscreteHeisenbergOdd d) :
    heisenbergRepOdd d g * (heisenbergRepOdd d g).adjoint = 1 := by
  rw [heisenbergRepOdd_def, map_smulₛₗ, starRingEnd_apply, smul_mul_assoc, mul_smul_comm,
    smul_smul, star_stdAddChar, ← AddChar.map_add_eq_mul]; simp

end

/-- `heisenbergRepOdd` bundled as a `MonoidHom` for odd $d$. -/
noncomputable def heisenbergRepOddHom (d : ℕ) [NeZero d] (hd : Odd d) :
    DiscreteHeisenbergOdd d →* (EuclideanSpace ℂ (ZMod d) →ₗ[ℂ] EuclideanSpace ℂ (ZMod d)) where
  toFun := heisenbergRepOdd d
  map_one' := heisenbergRepOdd_one
  map_mul' x y := (heisenbergRepOdd_mul hd x y).symm

end OddHeisenberg

/-! ### Wrap-Around Laws for Canonical `weylOp` on `ZMod d` -/

section WrapAround
variable {d : ℕ} [NeZero d]

private lemma exp_I_pi_mul_nat (k : ℕ) :
    Complex.exp (Complex.I * Real.pi * (k : ℂ)) = (-1 : ℂ) ^ k := by
  rw [show Complex.I * Real.pi * (k : ℂ) = (k : ℂ) * (Real.pi * Complex.I) from by ring,
    Complex.exp_nat_mul, Complex.exp_pi_mul_I]

private lemma exp_neg_I_pi_mul_nat (k : ℕ) :
    Complex.exp (-Complex.I * Real.pi * (k : ℂ)) = (-1 : ℂ) ^ k := by
  rw [show -Complex.I * Real.pi * (k : ℂ) = -(Complex.I * Real.pi * (k : ℂ)) from by ring,
    Complex.exp_neg, exp_I_pi_mul_nat]; exact inv_eq_of_mul_eq_one_right (by rw [← mul_pow]; simp)

private lemma weylZ_add_mul_nat (m n a b : ℕ) :
    weylZ d ((m + a * d : ℕ) : ℤ) ((n + b * d : ℕ) : ℤ) =
      (-1 : ℂ) ^ (a * n + b * m + a * b * d) • weylZ d (m : ℤ) (n : ℤ) := by
  rw [weylZ_def, weylZ_def, smul_smul,
    show (((m + a * d : ℕ) : ℤ) : ZMod d) = ((m : ℤ) : ZMod d) from by push_cast; simp,
    show (((n + b * d : ℕ) : ℤ) : ZMod d) = ((n : ℤ) : ZMod d) from by push_cast; simp]
  refine congrArg (fun c : ℂ ↦ c • _) ?_
  rw [← exp_neg_I_pi_mul_nat, ← Complex.exp_add]; congr 1
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d); push_cast; field_simp [hd]; ring

/-- Canonical `weylOp d m n` coincides with the integer lift `weylZ d m.val n.val`. -/
theorem weylOp_eq_weylZ_val (m n : ZMod d) :
    weylOp d m n = weylZ d (m.val : ℤ) (n.val : ℤ) := by
  rw [weylOp_def, halfPhase_def, weylZ_def]; simp only [Int.cast_natCast, ZMod.natCast_zmod_val]

private lemma zmod_val_neg_of_ne_zero {x : ZMod d} (hx : x ≠ 0) : (-x).val = d - x.val := by
  have hpos : 0 < x.val :=
    Nat.pos_of_ne_zero (fun h ↦ hx (ZMod.val_injective d (by simpa using h)))
  rw [← ZMod.val_natCast_of_lt (Nat.sub_lt (NeZero.pos d) hpos)]; congr 1
  rw [Nat.cast_sub (ZMod.val_lt x).le, ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]

private lemma val_add_eq_mod_add_div (a b : ZMod d) :
    (a.val : ℤ) + (b.val : ℤ) = (((a + b).val + ((a.val + b.val) / d) * d : ℕ) : ℤ) := by
  have h := (Nat.mod_add_div (a.val + b.val) d).symm; rw [← ZMod.val_add] at h
  push_cast; linarith [h]

/-- Exact wrap-around adjoint law for `weylOp`:
$U(m, n)^\dagger = (-1)^{d + \mathrm{val}(m) + \mathrm{val}(n)} U(-m, -n)$ when
$m \neq 0 \wedge n \neq 0$, and $U(m, n)^\dagger = U(-m, -n)$ when $m = 0 \vee n = 0$. -/
theorem weylOp_adjoint_eq (m n : ZMod d) :
    (weylOp d m n).adjoint =
      (if m ≠ 0 ∧ n ≠ 0 then (-1 : ℂ) ^ (d + m.val + n.val) else 1) • weylOp d (-m) (-n) := by
  rw [weylOp_eq_weylZ_val, weylZ_adjoint, weylOp_eq_weylZ_val]
  by_cases h : m ≠ 0 ∧ n ≠ 0
  · rcases h with ⟨hm, hn⟩
    simp only [hm, hn, and_self, ne_eq, not_false_eq_true, ↓reduceIte]
    rw [weylZ_def, weylZ_def, smul_smul,
      show ((-m.val : ℤ) : ZMod d) = (((-m).val : ℤ) : ZMod d) from by simp,
      show ((-n.val : ℤ) : ZMod d) = (((-n).val : ℤ) : ZMod d) from by simp]
    refine congrArg (fun c : ℂ ↦ c • _) ?_
    have h2pi : Complex.exp (((m.val + n.val : ℕ) : ℂ) * (2 * Real.pi * Complex.I)) = 1 := by
      rw [Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    rw [zmod_val_neg_of_ne_zero hm, zmod_val_neg_of_ne_zero hn, ← exp_I_pi_mul_nat,
      ← Complex.exp_add, ← one_mul (Complex.exp _), ← h2pi, ← Complex.exp_add]
    congr 1; have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
    rw [Nat.cast_sub (ZMod.val_lt m).le, Nat.cast_sub (ZMod.val_lt n).le]
    push_cast; field_simp [hd]; ring
  · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' h), one_smul]
    rcases not_and_or.mp h with h0 | h0 <;> simp [not_not.mp h0, weylZ_def]

/-- Exact wrap-around composition law for `weylOp` on $\mathbb{Z}_d \times \mathbb{Z}_d$. -/
theorem weylOp_mul_eq (m n m' n' : ZMod d) :
    weylOp d m n * weylOp d m' n' =
      ((-1 : ℂ) ^ (((m.val + m'.val) / d) * (n + n').val +
          ((n.val + n'.val) / d) * (m + m').val +
          ((m.val + m'.val) / d) * ((n.val + n'.val) / d) * d) *
        Complex.exp (Complex.I * Real.pi *
          ((m.val : ℂ) * (n'.val : ℂ) - (n.val : ℂ) * (m'.val : ℂ)) / (d : ℂ))) •
        weylOp d (m + m') (n + n') := by
  rw [weylOp_eq_weylZ_val, weylOp_eq_weylZ_val, weylZ_mul, weylOp_eq_weylZ_val,
    val_add_eq_mod_add_div m m', val_add_eq_mod_add_div n n', weylZ_add_mul_nat, smul_smul]
  congr 1; push_cast; ring

end WrapAround

/-! ### Fourier/Ket Basis Actions and Matrix Elements -/

section BasisActionsAndMatrixElements
variable {d : ℕ} [NeZero d]

/-- Action of `weylOp` on the Fourier basis vectors:
$U(m, n) e^d_k = e^{i\pi m n / d} T_n e^d_{k + m}$. -/
theorem weylOp_fourierVec (m n k : ZMod d) :
    weylOp d m n (fourierVec d k) =
      (halfPhase d m n * ZMod.stdAddChar (m * n)) • transOp d n (fourierVec d (k + m)) := by
  ext l; simp only [weylOp_apply, PiLp.smul_apply, smul_eq_mul, transOp_apply, fourierVec_apply]
  rw [mul_assoc (halfPhase d m n), mul_left_comm (ZMod.stdAddChar (m * l)), mul_assoc,
    ← AddChar.map_add_eq_mul, show m * l + k * (l - n) = m * n + (k + m) * (l - n) from by ring,
    AddChar.map_add_eq_mul]; ring

/-- Action of `weylOp` on the standard ket basis:
$U(m, n) |k\rangle = e^{-i\pi m n / d} e^{2\pi i m (k + n) / d} |k + n\rangle$. -/
theorem weylOp_basisFun (m n k : ZMod d) :
    weylOp d m n (EuclideanSpace.basisFun (ZMod d) ℂ k) =
      (halfPhase d m n * ZMod.stdAddChar (m * (k + n))) •
        EuclideanSpace.basisFun (ZMod d) ℂ (k + n) := by
  rw [weylOp_def, LinearMap.smul_apply, mul_apply_eq_comp, transOp_basisFun, modOp_basisFun,
    smul_smul]

/-- Action of `weylZ` on the standard ket basis:
$U_{\mathbb{Z}}(m, n) |k\rangle = e^{i\pi m (2k + n) / d} |k + n\rangle$. -/
theorem weylZ_basisFun (m n : ℤ) (k : ZMod d) :
    weylZ d m n (EuclideanSpace.basisFun (ZMod d) ℂ k) =
      Complex.exp (Complex.I * Real.pi * (m : ℂ) * (2 * (k.val : ℂ) + (n : ℂ)) / (d : ℂ)) •
        EuclideanSpace.basisFun (ZMod d) ℂ (k + (n : ZMod d)) := by
  rw [weylZ_def, LinearMap.smul_apply, mul_apply_eq_comp, transOp_basisFun, modOp_basisFun,
    smul_smul]; refine congrArg (fun c : ℂ ↦ c • _) ?_
  rw [show (m : ZMod d) * (k + (n : ZMod d)) = (((m * ((k.val : ℤ) + n) : ℤ) : ZMod d)) from by
      push_cast; simp, ZMod.stdAddChar_coe, ← Complex.exp_add]; congr 1; push_cast; ring

/-- Exponential form of the action of `weylOp` on standard ket vectors:
$U(m, n) |k\rangle = e^{i\pi m (2k + n) / d} |k + n\rangle$. -/
theorem weylOp_basisFun_eq_exp (m n k : ZMod d) :
    weylOp d m n (EuclideanSpace.basisFun (ZMod d) ℂ k) =
      Complex.exp (Complex.I * Real.pi * (m.val : ℂ) *
        (2 * (k.val : ℂ) + (n.val : ℂ)) / (d : ℂ)) •
        EuclideanSpace.basisFun (ZMod d) ℂ (k + n) := by
  simpa [weylOp_eq_weylZ_val] using weylZ_basisFun (d := d) (m.val : ℤ) (n.val : ℤ) k

/-- Action of `weylOdd` on the standard ket basis for odd dimension $d$. -/
theorem weylOdd_basisFun (hd : Odd d) (m n k : ZMod d) :
    weylOdd d m n (EuclideanSpace.basisFun (ZMod d) ℂ k) =
      ZMod.stdAddChar (oddHalf d * m * (2 * k + n)) •
        EuclideanSpace.basisFun (ZMod d) ℂ (k + n) := by
  rw [weylOdd_def, LinearMap.smul_apply, mul_apply_eq_comp, transOp_basisFun, modOp_basisFun,
    smul_smul, ← AddChar.map_add_eq_mul]
  congr 2; linear_combination -(m * k + m * n) * two_mul_oddHalf hd

/-- Matrix elements of `weylOp d m n` in the Fourier basis:
$\langle e^d_k | U(m, n) e^d_{k'} \rangle = e^{i\pi m n / d} e^{-2\pi i k n / d}
\delta_{k, k' + m}$. -/
theorem inner_fourierVec_weylOp_fourierVec (m n k k' : ZMod d) :
    ⟪fourierVec d k, weylOp d m n (fourierVec d k')⟫_ℂ =
      if k = k' + m then
        Complex.exp (Complex.I * Real.pi * (m.val : ℂ) * (n.val : ℂ) / (d : ℂ)) *
          ZMod.stdAddChar (-(k * n))
      else 0 := by
  have htrans : transOp d n (fourierVec d (k' + m)) =
      ZMod.stdAddChar (-((k' + m) * n)) • fourierVec d (k' + m) := by
    ext l; simp only [transOp_apply, fourierVec_apply, PiLp.smul_apply, smul_eq_mul]
    rw [show (k' + m) * (l - n) = -((k' + m) * n) + (k' + m) * l from by ring,
      AddChar.map_add_eq_mul]; ring
  rw [weylOp_fourierVec, htrans, smul_smul, inner_smul_right, fourierVec_inner]
  by_cases hk : k = k' + m
  · subst hk; simp only [↓reduceIte, mul_one]
    rw [halfPhase_def, show m * n = (((m.val * n.val : ℕ) : ℤ) : ZMod d) from by push_cast; simp,
      ZMod.stdAddChar_coe, ← Complex.exp_add]; congr 2; push_cast; ring
  · simp [hk]

/-- Matrix elements of `weylZ d m n` in the ket basis with integer shifts:
$\langle \hat{e}^d_k | U_{\mathbb{Z}}(m, n) \hat{e}^d_{k'} \rangle =
e^{i\pi m (2 k' + n) / d} \delta_{k, k' + n}$. -/
theorem inner_basisFun_weylZ_basisFun (m n : ℤ) (k k' : ZMod d) :
    ⟪EuclideanSpace.basisFun (ZMod d) ℂ k,
        weylZ d m n (EuclideanSpace.basisFun (ZMod d) ℂ k')⟫_ℂ =
      if k = k' + (n : ZMod d) then
        Complex.exp (Complex.I * Real.pi * (m : ℂ) * (2 * (k'.val : ℂ) + (n : ℂ)) / (d : ℂ))
      else 0 := by
  rw [weylZ_basisFun, inner_smul_right, ket_inner]; split_ifs with h <;> simp

/-- Exact ket matrix elements for `weylZ` when `(k'.val : ℤ) + n = (k.val : ℤ)` (no wrap-around).
-/
theorem inner_basisFun_weylZ_basisFun_of_val_add (m n : ℤ) {k k' : ZMod d}
    (hk : (k'.val : ℤ) + n = (k.val : ℤ)) :
    ⟪EuclideanSpace.basisFun (ZMod d) ℂ k,
        weylZ d m n (EuclideanSpace.basisFun (ZMod d) ℂ k')⟫_ℂ =
      Complex.exp (Complex.I * Real.pi * (m : ℂ) * ((k.val : ℂ) + (k'.val : ℂ)) / (d : ℂ)) := by
  have hkmod : k = k' + (n : ZMod d) := by
    simpa [eq_comm] using congrArg (Int.cast (R := ZMod d)) hk
  rw [inner_basisFun_weylZ_basisFun, ite_eq_left_iff.mpr (fun h ↦ absurd hkmod h)]; congr 1
  rw [show (n : ℂ) = (k.val : ℂ) - (k'.val : ℂ) from by exact_mod_cast eq_sub_of_add_eq' hk]
  ring

/-- Matrix elements of `weylOdd d m n` in the ket basis for odd dimension $d$. -/
theorem inner_basisFun_weylOdd_basisFun (hd : Odd d) (m n k k' : ZMod d) :
    ⟪EuclideanSpace.basisFun (ZMod d) ℂ k,
        weylOdd d m n (EuclideanSpace.basisFun (ZMod d) ℂ k')⟫_ℂ =
      if k = k' + n then ZMod.stdAddChar (oddHalf d * m * (k + k')) else 0 := by
  rw [weylOdd_basisFun hd, inner_smul_right, ket_inner]
  split_ifs with h <;> [subst h; skip] <;> simp [show 2 * k' + n = k' + n + k' from by ring]

/-- Matrix elements of `weylOp d m n` in the ket basis with explicit wrap-around sign
`(-1)^m.val` when `d ≤ k'.val + n.val`. -/
theorem inner_basisFun_weylOp_basisFun (m n k k' : ZMod d) :
    ⟪EuclideanSpace.basisFun (ZMod d) ℂ k,
        weylOp d m n (EuclideanSpace.basisFun (ZMod d) ℂ k')⟫_ℂ =
      if k = k' + n then
        (if d ≤ k'.val + n.val then (-1 : ℂ) ^ m.val else 1) *
          Complex.exp (Complex.I * Real.pi * (m.val : ℂ) *
            ((k.val : ℂ) + (k'.val : ℂ)) / (d : ℂ))
      else 0 := by
  rw [weylOp_basisFun, inner_smul_right, ket_inner]
  by_cases hk : k = k' + n
  · subst hk; simp only [↓reduceIte, mul_one, halfPhase_def]
    have hkval : (k' + n).val = (k'.val + n.val) % d := ZMod.val_add k' n
    have hlt1 : k'.val < d := ZMod.val_lt k'; have hlt2 : n.val < d := ZMod.val_lt n
    have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
    rw [show m * (k' + n) = (((m.val * (k' + n).val : ℕ) : ℤ) : ZMod d) from by push_cast; simp,
      ZMod.stdAddChar_coe, ← Complex.exp_add]
    by_cases hwrap : d ≤ k'.val + n.val
    · have hsub : (k'.val : ℂ) + (n.val : ℂ) = ((k' + n).val : ℂ) + (d : ℂ) := by exact_mod_cast
        (by rw [hkval, Nat.mod_eq_sub_mod hwrap, Nat.mod_eq_of_lt (by omega)]; omega :
          k'.val + n.val = (k' + n).val + d)
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hwrap h), ← exp_neg_I_pi_mul_nat, ← Complex.exp_add]
      congr 1; push_cast
      rw [show (n.val : ℂ) = ((k' + n).val : ℂ) + (d : ℂ) - (k'.val : ℂ) from by
        linear_combination hsub]; field_simp [hd]; ring
    · have hadd : ((k' + n).val : ℂ) = (k'.val : ℂ) + (n.val : ℂ) := by exact_mod_cast
        (by rw [hkval, Nat.mod_eq_of_lt (by omega)] : (k' + n).val = k'.val + n.val)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hwrap), one_mul]; congr 1; push_cast
      rw [show (n.val : ℂ) = ((k' + n).val : ℂ) - (k'.val : ℂ) from by linear_combination -hadd]
      field_simp [hd]; ring
  · simp [hk]

end BasisActionsAndMatrixElements

/-! ### Dimension $d = 2$ Pauli Matrix Realizations -/

section PauliMatrices

/-- The $2 \times 2$ identity matrix $I_2$ indexed by `ZMod 2`. -/
def pauliI : Matrix (ZMod 2) (ZMod 2) ℂ := Matrix.of fun i j ↦ if i = j then 1 else 0
/-- Definitional formula for `pauliI`. -/
theorem pauliI_def : pauliI = Matrix.of fun i j ↦ if i = j then (1 : ℂ) else 0 := rfl
/-- Entrywise evaluation of `pauliI`. -/
@[simp, grind =] theorem pauliI_apply (i j : ZMod 2) : pauliI i j = if i = j then 1 else 0 := rfl

/-- The Pauli $\sigma_1 = X$ matrix $\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ on `ZMod 2`. -/
def pauliX : Matrix (ZMod 2) (ZMod 2) ℂ := Matrix.of fun i j ↦ if i = j then 0 else 1
/-- Definitional formula for `pauliX`. -/
theorem pauliX_def : pauliX = Matrix.of fun i j ↦ if i = j then (0 : ℂ) else 1 := rfl
/-- Entrywise evaluation of `pauliX`. -/
@[simp, grind =] theorem pauliX_apply (i j : ZMod 2) : pauliX i j = if i = j then 0 else 1 := rfl

/-- Pauli $\sigma_2 = Y$ matrix $\begin{pmatrix} 0 & -i \\ i & 0 \end{pmatrix}$ on `ZMod 2`. -/
noncomputable def pauliY : Matrix (ZMod 2) (ZMod 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then 0 else if i = 0 then -Complex.I else Complex.I
/-- Definitional formula for `pauliY`. -/
theorem pauliY_def : pauliY =
    Matrix.of fun i j ↦ if i = j then 0 else if i = 0 then -Complex.I else Complex.I := rfl
/-- Entrywise evaluation of `pauliY`. -/
@[simp, grind =] theorem pauliY_apply (i j : ZMod 2) :
    pauliY i j = if i = j then 0 else if i = 0 then -Complex.I else Complex.I := rfl

/-- Pauli $\sigma_3 = Z$ matrix $\begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$ on `ZMod 2`. -/
def pauliZ : Matrix (ZMod 2) (ZMod 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then (if i = 0 then 1 else -1) else 0
/-- Definitional formula for `pauliZ`. -/
theorem pauliZ_def :
    pauliZ = Matrix.of fun i j ↦ if i = j then (if i = 0 then (1 : ℂ) else -1) else 0 := rfl
/-- Entrywise evaluation of `pauliZ`. -/
@[simp, grind =] theorem pauliZ_apply (i j : ZMod 2) :
    pauliZ i j = if i = j then (if i = 0 then 1 else -1) else 0 := rfl

private lemma toEuclideanLin_zmodTwo_ofLp (M : Matrix (ZMod 2) (ZMod 2) ℂ)
    (ψ : EuclideanSpace ℂ (ZMod 2)) (i : ZMod 2) :
    (M.toEuclideanLin ψ).ofLp i = M i 0 * ψ 0 + M i 1 * ψ 1 := by
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
    show (Finset.univ : Finset (ZMod 2)) = {0, 1} from by decide, Finset.sum_pair (by decide)]

private lemma stdAddChar_two_one : ZMod.stdAddChar (1 : ZMod 2) = -1 := by
  rw [show (1 : ZMod 2) = ((1 : ℤ) : ZMod 2) from rfl, ZMod.stdAddChar_coe,
    show 2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) / ((2 : ℕ) : ℂ) =
      Real.pi * Complex.I from by push_cast; ring, Complex.exp_pi_mul_I]

private lemma halfPhase_two_one_one : halfPhase 2 1 1 = -Complex.I := by
  rw [halfPhase_def]; simp only [ZMod.val_one, Nat.cast_one]
  rw [show -Complex.I * Real.pi * 1 * 1 / ((2 : ℕ) : ℂ) =
      -(Real.pi / 2 * Complex.I) from by push_cast; ring,
    Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]

private lemma zmodTwo_cases (i : ZMod 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl]

/-- Matrix $(U(m, n))_{kk'} = \langle e^d_k \mid U(m, n) e^d_{k'} \rangle$ of `weylOp d m n` in the
orthonormal Fourier basis `fourierVec d` (Eq. 560). -/
noncomputable def fourierMatrix (d : ℕ) [NeZero d] (m n : ZMod d) : Matrix (ZMod d) (ZMod d) ℂ :=
  Matrix.of fun k k' ↦ ⟪fourierVec d k, weylOp d m n (fourierVec d k')⟫_ℂ

/-- Definitional formula for `fourierMatrix`. -/
theorem fourierMatrix_def (d : ℕ) [NeZero d] (m n : ZMod d) :
    fourierMatrix d m n =
      Matrix.of fun k k' ↦ ⟪fourierVec d k, weylOp d m n (fourierVec d k')⟫_ℂ := rfl

/-- Entrywise evaluation of `fourierMatrix`. -/
@[simp, grind =]
theorem fourierMatrix_apply {d : ℕ} [NeZero d] (m n k k' : ZMod d) :
    fourierMatrix d m n k k' = ⟪fourierVec d k, weylOp d m n (fourierVec d k')⟫_ℂ := rfl

/-- `fourierMatrix d m n` coincides with `LinearMap.toMatrix` with respect to `(fourierBasis d)`. -/
theorem fourierMatrix_eq_toMatrix {d : ℕ} [NeZero d] (m n : ZMod d) :
    fourierMatrix d m n =
      LinearMap.toMatrix (fourierBasis d).toBasis (fourierBasis d).toBasis (weylOp d m n) := by
  ext k k'
  rw [fourierMatrix_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    (fourierBasis d).repr_apply_apply, OrthonormalBasis.coe_toBasis, fourierBasis_apply,
    fourierBasis_apply]

/-- For $d = 2$, the Fourier-basis matrix $(U(0, 0))$ equals $I_2$ (`pauliI`, Eq. 567). -/
theorem fourierMatrix_two_zero_zero : fourierMatrix 2 0 0 = pauliI := by
  ext k k'
  rw [fourierMatrix_apply, inner_fourierVec_weylOp_fourierVec, pauliI_apply]
  rcases zmodTwo_cases k with rfl | rfl <;> rcases zmodTwo_cases k' with rfl | rfl <;> simp

/-- For $d = 2$, the Fourier-basis matrix $(U(0, 1))$ equals $\sigma_3 = \begin{pmatrix} 1 & 0 \\
0 & -1 \end{pmatrix}$ (`pauliZ`, Eq. 571). -/
theorem fourierMatrix_two_zero_one : fourierMatrix 2 0 1 = pauliZ := by
  ext k k'
  rw [fourierMatrix_apply, inner_fourierVec_weylOp_fourierVec, pauliZ_apply]
  rcases zmodTwo_cases k with rfl | rfl <;> rcases zmodTwo_cases k' with rfl | rfl <;>
    simp [stdAddChar_two_one]

/-- For $d = 2$, the Fourier-basis matrix $(U(1, 0))$ equals $\sigma_1 = \begin{pmatrix} 0 & 1 \\
1 & 0 \end{pmatrix}$ (`pauliX`, Eq. 576). -/
theorem fourierMatrix_two_one_zero : fourierMatrix 2 1 0 = pauliX := by
  ext k k'
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [fourierMatrix_apply, inner_fourierVec_weylOp_fourierVec, pauliX_apply]
  rcases zmodTwo_cases k with rfl | rfl <;> rcases zmodTwo_cases k' with rfl | rfl <;> simp [h11]

/-- For $d = 2$, the Fourier-basis matrix $(U(1, 1))$ equals $\begin{pmatrix} 0 & i \\ -i & 0
\end{pmatrix} = -\sigma_2$ (`-pauliY`, Eq. 581). -/
theorem fourierMatrix_two_one_one : fourierMatrix 2 1 1 = -pauliY := by
  ext k k'
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hn1 : -(1 : ZMod 2) = 1 := by decide
  have hexp : Complex.exp (Complex.I * Real.pi * ((1 : ZMod 2).val : ℂ) *
      ((1 : ZMod 2).val : ℂ) / ((2 : ℕ) : ℂ)) = Complex.I := by
    simp only [ZMod.val_one, Nat.cast_one]
    rw [show Complex.I * Real.pi * 1 * 1 / ((2 : ℕ) : ℂ) = Real.pi / 2 * Complex.I by
      push_cast; ring, Complex.exp_pi_div_two_mul_I]
  rw [fourierMatrix_apply, inner_fourierVec_weylOp_fourierVec, hexp, Matrix.neg_apply, pauliY_apply]
  rcases zmodTwo_cases k with rfl | rfl <;> rcases zmodTwo_cases k' with rfl | rfl <;>
    simp [h11, hn1, stdAddChar_two_one]

/-- Ket-basis companion at $d = 2$: $U(0, 0) = I_2$ (`pauliI.toEuclideanLin`). -/
theorem weylOp_two_zero_zero : weylOp 2 0 0 = pauliI.toEuclideanLin := by
  ext ψ i; rw [toEuclideanLin_zmodTwo_ofLp]; rcases zmodTwo_cases i with rfl | rfl <;> simp

/-- Ket-basis companion at $d = 2$: $U(0, 1) = \sigma_1$ (`pauliX.toEuclideanLin`). -/
theorem weylOp_two_zero_one : weylOp 2 0 1 = pauliX.toEuclideanLin := by
  ext ψ i; rw [show weylOp 2 0 1 ψ i = _ from rfl, toEuclideanLin_zmodTwo_ofLp, weylOp_apply]
  rcases zmodTwo_cases i with rfl | rfl <;> simp

/-- Ket-basis companion at $d = 2$: $U(1, 0) = \sigma_3$ (`pauliZ.toEuclideanLin`). -/
theorem weylOp_two_one_zero : weylOp 2 1 0 = pauliZ.toEuclideanLin := by
  ext ψ i; rw [show weylOp 2 1 0 ψ i = _ from rfl, toEuclideanLin_zmodTwo_ofLp, weylOp_apply]
  rcases zmodTwo_cases i with rfl | rfl <;> simp [stdAddChar_two_one]

/-- Ket-basis companion at $d = 2$: $U(1, 1) = \sigma_2 = \begin{pmatrix} 0 & -i \\ i & 0
\end{pmatrix}$ (`pauliY.toEuclideanLin`). -/
theorem weylOp_two_one_one : weylOp 2 1 1 = pauliY.toEuclideanLin := by
  ext ψ i; rw [show weylOp 2 1 1 ψ i = _ from rfl, toEuclideanLin_zmodTwo_ofLp, weylOp_apply]
  rcases zmodTwo_cases i with rfl | rfl <;> simp [halfPhase_two_one_one, stdAddChar_two_one]

end PauliMatrices

end Papers.arxiv_2412_18521
