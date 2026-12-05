module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Weber, "Link patterns and elliptic
   Hecke algebra", arXiv:2404.08911, https://arxiv.org/abs/2404.08911, DOI:
   https://doi.org/10.1112/jlms.70648. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.QuantumGroup.EllipticDynamicalRMatrix.Basic
public import PaperLib.Analysis.SpecialFunctions.WeierstrassSigma
public import PaperLib.NumberTheory.ModularForms.JacobiTheta.TrigTheta
public import PaperLib.NumberTheory.ModularForms.WeierstrassZeta
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Odd Jacobi Theta, Kronecker $\delta$ / $F_\tau$ Identities, and Bundle-Type Cocycles

Formalizes Sections 5 and 6 (and scalar elliptic identities from Sections 8 and 16) of Andrzej
Weber, *Link patterns and elliptic Hecke algebra* (`arXiv:2404.08911`): concrete odd Jacobi
theta realizations (`weberTheta`, `normTheta`), Kronecker / Weber functions `ellDelta` and `ellF`
with blow-up, quadratic, four-term braid, polynomial monstrous flip, and four-term flip identities,
plus the Section 6 symmetric-matrix line-bundle cocycle `lineBundleFactor` and `AddAction` (with a
counterexample documenting the $+1/2$ sign typo in the source action formula). All theorems are
proved under standard Lean axioms.
-/

public section

open Complex EllipticDynamicalRMatrix
open scoped Real BigOperators Matrix

namespace Papers.arxiv_2404_08911

/-! ### 1. Odd Jacobi theta instances (`jacobiOddTheta`, `weberTheta`, `normTheta`) -/

/-- `τ.jacobiOddTheta` satisfies `IsOddRiemannTheta` for every $\tau \in \mathbb{H}$. -/
theorem isOddRiemannTheta_jacobiOddTheta (τ : UpperHalfPlane) :
    IsOddRiemannTheta τ.jacobiOddTheta where
  neg := τ.jacobiOddTheta_neg
  zero := τ.jacobiOddTheta_zero
  riemann := τ.jacobiOddTheta_riemann_addition

/-- Weber's Jacobi theta function $\theta_\tau(z) = \theta_1(\pi z \mid \tau)$. -/
noncomputable def weberTheta (τ : UpperHalfPlane) (z : ℂ) : ℂ :=
  jacobiTheta₁ ((π : ℂ) * z) (τ : ℂ)

/-- Definitional expansion of `weberTheta`. -/
theorem weberTheta_def (τ : UpperHalfPlane) (z : ℂ) :
    weberTheta τ z = jacobiTheta₁ ((π : ℂ) * z) (τ : ℂ) := (rfl)

/-- Exact sign relation $\theta_\tau(z) = -\vartheta(\tau, z)$. -/
theorem weberTheta_eq_neg_jacobiOddTheta (τ : UpperHalfPlane) (z : ℂ) :
    weberTheta τ z = -τ.jacobiOddTheta z := by
  rw [weberTheta_def, jacobiTheta₁_eq_neg_jacobiOddTheta τ.im_pos ((π : ℂ) * z),
    mul_div_cancel_left₀ z (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]

/-- Jacobi triple-product formula for `weberTheta`. -/
theorem weberTheta_eq_prod (τ : UpperHalfPlane) (z : ℂ) :
    let q := cexp (2 * (π : ℂ) * I * (τ : ℂ))
    weberTheta τ z = 2 * cexp ((π : ℂ) * I * (τ : ℂ) / 4) * Complex.sin ((π : ℂ) * z) *
      TauCeti.qPochhammerInf q q *
      TauCeti.qPochhammerInf (q * cexp (2 * (π : ℂ) * I * z)) q *
      TauCeti.qPochhammerInf (q * cexp (-2 * (π : ℂ) * I * z)) q := by
  rw [weberTheta_def, jacobiTheta₁_eq_two_sin_mul_qPochhammerInf τ.im_pos ((π : ℂ) * z),
    show 2 * (π : ℂ) * I * (τ : ℂ) / 8 = (π : ℂ) * I * (τ : ℂ) / 4 by ring,
    show 2 * I * ((π : ℂ) * z) = 2 * (π : ℂ) * I * z by ring,
    show -2 * I * ((π : ℂ) * z) = -2 * (π : ℂ) * I * z by ring]

/-- `weberTheta τ` vanishes at $0$. -/
@[simp] theorem weberTheta_zero (τ : UpperHalfPlane) : weberTheta τ 0 = 0 := by
  rw [weberTheta_eq_neg_jacobiOddTheta, τ.jacobiOddTheta_zero, neg_zero]

/-- `weberTheta τ` is odd. -/
@[simp] theorem weberTheta_neg (τ : UpperHalfPlane) (z : ℂ) :
    weberTheta τ (-z) = -weberTheta τ z := by
  rw [weberTheta_eq_neg_jacobiOddTheta, τ.jacobiOddTheta_neg, weberTheta_eq_neg_jacobiOddTheta]

/-- Derivative of `weberTheta τ` at $0$ equals $-\vartheta'(\tau, 0)$. -/
theorem deriv_weberTheta_zero (τ : UpperHalfPlane) :
    deriv (weberTheta τ) 0 = -deriv τ.jacobiOddTheta 0 := by
  rw [show weberTheta τ = fun z ↦ -τ.jacobiOddTheta z from
    funext (weberTheta_eq_neg_jacobiOddTheta τ)]
  exact deriv.neg

/-- Derivative-normalized odd Jacobi theta $\tilde{\theta}_\tau(z) =
\vartheta(\tau, z) / \vartheta'(\tau, 0)$ with $\tilde{\theta}_\tau'(0) = 1$. -/
noncomputable def normTheta (τ : UpperHalfPlane) (z : ℂ) : ℂ :=
  τ.jacobiOddTheta z / deriv τ.jacobiOddTheta 0

/-- Definitional expansion of `normTheta`. -/
theorem normTheta_def (τ : UpperHalfPlane) (z : ℂ) :
    normTheta τ z = τ.jacobiOddTheta z / deriv τ.jacobiOddTheta 0 := (rfl)

/-- `normTheta τ` satisfies `IsOddRiemannTheta`. -/
theorem isOddRiemannTheta_normTheta (τ : UpperHalfPlane) : IsOddRiemannTheta (normTheta τ) := by
  have : IsOddRiemannTheta τ.jacobiOddTheta := isOddRiemannTheta_jacobiOddTheta τ
  have h := IsOddRiemannTheta.const_mul_comp_mul
    (θ := τ.jacobiOddTheta) (deriv τ.jacobiOddTheta 0)⁻¹ (1 : ℂ)
  rwa [show (fun u ↦ (deriv τ.jacobiOddTheta 0)⁻¹ * τ.jacobiOddTheta (1 * u)) = normTheta τ from
    funext fun u ↦ by rw [one_mul, normTheta_def, div_eq_inv_mul]] at h

/-- `normTheta τ` vanishes at $0$. -/
@[simp] theorem normTheta_zero (τ : UpperHalfPlane) : normTheta τ 0 = 0 := by
  rw [normTheta_def, τ.jacobiOddTheta_zero, zero_div]

/-- `normTheta τ` is odd. -/
@[simp] theorem normTheta_neg (τ : UpperHalfPlane) (z : ℂ) :
    normTheta τ (-z) = -normTheta τ z := by
  rw [normTheta_def, τ.jacobiOddTheta_neg, neg_div, normTheta_def]

/-- Quasi-periodicity of `normTheta τ` under $z \mapsto z + 1$. -/
theorem normTheta_add_one (τ : UpperHalfPlane) (z : ℂ) :
    normTheta τ (z + 1) = -normTheta τ z := by
  rw [normTheta_def, τ.jacobiOddTheta_add_one, neg_div, normTheta_def]

/-- Quasi-periodicity of `normTheta τ` under $z \mapsto z + \tau$. -/
theorem normTheta_add_tau (τ : UpperHalfPlane) (z : ℂ) :
    normTheta τ (z + (τ : ℂ)) =
      -cexp (-(π : ℂ) * I * (τ : ℂ) - 2 * (π : ℂ) * I * z) * normTheta τ z := by
  rw [normTheta_def, τ.jacobiOddTheta_add_tau, mul_div_assoc, normTheta_def]

/-- Vanishing locus of `normTheta τ` is the period lattice $\mathbb{Z}\tau + \mathbb{Z}$. -/
@[simp] theorem normTheta_eq_zero_iff (τ : UpperHalfPlane) (z : ℂ) :
    normTheta τ z = 0 ↔ z ∈ τ.periodPair.lattice := by
  rw [normTheta_def, div_eq_zero_iff]
  exact ⟨fun h ↦ (τ.jacobiOddTheta_eq_zero_iff z).mp
    (h.resolve_right τ.deriv_jacobiOddTheta_zero_ne_zero),
    fun h ↦ Or.inl ((τ.jacobiOddTheta_eq_zero_iff z).mpr h)⟩

/-- Normalization $\tilde{\theta}_\tau'(0) = 1$. -/
@[simp] theorem deriv_normTheta_zero (τ : UpperHalfPlane) : deriv (normTheta τ) 0 = 1 := by
  rw [show normTheta τ = fun z ↦ τ.jacobiOddTheta z / deriv τ.jacobiOddTheta 0 from
    funext (normTheta_def τ), deriv_div_const, div_self τ.deriv_jacobiOddTheta_zero_ne_zero]

/-! ### 2. Kronecker / Weber $\delta$ function and algebraic identities -/

section EllDelta
variable {K : Type*} [Field K]

/-- Additive-coordinate Kronecker / Weber function
$\delta_\theta(x, y) = \theta(x + y) / (\theta(x)\,\theta(y))$ over an arbitrary field `K`. -/
def ellDelta (θ : K → K) (x y : K) : K := θ (x + y) / (θ x * θ y)

/-- Definitional expansion of `ellDelta`. -/
theorem ellDelta_def (θ : K → K) (x y : K) : ellDelta θ x y = θ (x + y) / (θ x * θ y) := (rfl)

/-- Symmetry $\delta_\theta(x, y) = \delta_\theta(y, x)$. -/
theorem ellDelta_comm (θ : K → K) (x y : K) : ellDelta θ x y = ellDelta θ y x := by
  rw [ellDelta_def, ellDelta_def, add_comm, mul_comm]

section OddRiemannDelta
variable {θ : K → K} [hθ : IsOddRiemannTheta θ]

/-- `ellDelta θ 0 y = 0`. -/
@[simp] theorem ellDelta_zero_left (y : K) : ellDelta θ 0 y = 0 := by
  rw [ellDelta_def, hθ.zero, zero_mul, div_zero]

/-- `ellDelta θ x 0 = 0`. -/
@[simp] theorem ellDelta_zero_right (x : K) : ellDelta θ x 0 = 0 := by
  rw [ellDelta_def, hθ.zero, mul_zero, div_zero]

/-- `ellDelta θ (-x) x = 0`. -/
@[simp] theorem ellDelta_neg_self (x : K) : ellDelta θ (-x) x = 0 := by
  rw [ellDelta_def, neg_add_cancel, hθ.zero, zero_div]

/-- `ellDelta θ x (-x) = 0`. -/
@[simp] theorem ellDelta_self_neg (x : K) : ellDelta θ x (-x) = 0 := by
  rw [ellDelta_def, add_neg_cancel, hθ.zero, zero_div]

/-- Antisymmetry $\delta_\theta(-x, -y) = -\delta_\theta(x, y)$. -/
@[simp] theorem ellDelta_neg (x y : K) : ellDelta θ (-x) (-y) = -ellDelta θ x y := by
  rw [ellDelta_def, ellDelta_def, ← neg_add, hθ.neg, hθ.neg, hθ.neg, neg_mul_neg, neg_div]

/-- Opposite-sign cancellation $\delta_\theta(-x, y) + \delta_\theta(x, -y) = 0$. -/
theorem ellDelta_neg_add_self (x y : K) : ellDelta θ (-x) y + ellDelta θ x (-y) = 0 := by
  have h := ellDelta_neg (θ := θ) (-x) y; rw [neg_neg] at h; linear_combination h

/-- Three-term **blow-up / Fay identity** for `ellDelta`. -/
theorem ellDelta_blowup {a b p q : K}
    (ha : θ a ≠ 0) (hb : θ b ≠ 0) (hab : θ (a + b) ≠ 0)
    (hp : θ p ≠ 0) (hq : θ q ≠ 0) (hpq : θ (p - q) ≠ 0) :
    ellDelta θ a p * ellDelta θ b q =
      ellDelta θ (a + b) p * ellDelta θ b (q - p) +
        ellDelta θ (a + b) q * ellDelta θ a (p - q) := by
  have hqp : θ (q - p) = -θ (p - q) := IsOddRiemannTheta.map_sub_swap θ q p
  have hfay := IsOddRiemannTheta.fay θ a b (q - p) p
  rw [show p + a = a + p by ring, show q - p + p + b = b + q by ring,
    show q - p - a = -(a + (p - q)) by ring, show q - p + p + a + b = a + b + q by ring,
    show q - p + p = q by ring, show q - p + b = b + (q - p) by ring,
    show a + p + b = a + b + p by ring, hθ.neg, hqp] at hfay
  simp only [ellDelta_def, hqp]; field_simp [ha, hb, hab, hp, hq, hpq]; linear_combination -hfay

/-- Difference variant of the three-term blow-up identity. -/
theorem ellDelta_blowup_sub {a b p q : K}
    (ha : θ a ≠ 0) (hb : θ b ≠ 0) (hab : θ (a - b) ≠ 0)
    (hp : θ p ≠ 0) (hq : θ q ≠ 0) (hpq : θ (p + q) ≠ 0) :
    ellDelta θ a p * ellDelta θ b q =
      ellDelta θ (a - b) p * ellDelta θ b (p + q) +
        ellDelta θ (b - a) q * ellDelta θ a (p + q) := by
  have hnb : θ (-b) ≠ 0 := by rw [hθ.neg]; exact neg_ne_zero.mpr hb
  have hnq : θ (-q) ≠ 0 := by rw [hθ.neg]; exact neg_ne_zero.mpr hq
  have h := ellDelta_blowup (θ := θ) ha hnb (by rwa [← sub_eq_add_neg])
    hp hnq (by rwa [sub_neg_eq_add])
  rw [show a + -b = a - b by ring, show -q - p = -(p + q) by ring,
    show p - -q = p + q by ring, ellDelta_neg, ellDelta_neg,
    show ellDelta θ (a - b) (-q) = -ellDelta θ (b - a) q by
      rw [← neg_sub b a, ellDelta_neg]] at h
  linear_combination -h

/-- **Weierstrass quadratic scalar identity** for `ellDelta`. -/
theorem ellDelta_quadratic_scalar {a h μ : K}
    (ha : θ a ≠ 0) (hh : θ h ≠ 0) (hμ : θ μ ≠ 0) :
    ellDelta θ (-a) h * ellDelta θ a h + ellDelta θ a (-μ) * ellDelta θ a μ =
      ellDelta θ (-μ) h * ellDelta θ μ h := by
  have hw := IsOddRiemannTheta.weierstrass_sq θ h a μ
  simp only [ellDelta_def, hθ.neg, show -a + h = h - a by ring, show a + h = h + a by ring,
    show a + -μ = a - μ by ring, show -μ + h = h - μ by ring, show μ + h = h + μ by ring]
  field_simp [ha, hh, hμ]; linear_combination -hw

/-- Parameter independence of the quadratic difference. -/
theorem ellDelta_neg_mul_sub_eq {a b h μ : K}
    (ha : θ a ≠ 0) (hb : θ b ≠ 0) (hh : θ h ≠ 0) (hμ : θ μ ≠ 0) :
    ellDelta θ (-a) h * ellDelta θ a h - ellDelta θ (-b) h * ellDelta θ b h =
      ellDelta θ (-a) μ * ellDelta θ a μ - ellDelta θ (-b) μ * ellDelta θ b μ := by
  have h1 := ellDelta_quadratic_scalar (θ := θ) ha hh hμ
  have h2 := ellDelta_quadratic_scalar (θ := θ) hb hh hμ
  rw [show ellDelta θ (-a) μ = -ellDelta θ a (-μ) by
        linear_combination ellDelta_neg_add_self (θ := θ) a μ,
      show ellDelta θ (-b) μ = -ellDelta θ b (-μ) by
        linear_combination ellDelta_neg_add_self (θ := θ) b μ]
  linear_combination h1 - h2

/-- **Four-term braid scalar identity** underlying the elliptic braid relation. -/
theorem ellDelta_braid_four_term {a b p q h : K}
    (ha : θ a ≠ 0) (hb : θ b ≠ 0) (hab : θ (a + b) ≠ 0)
    (hp : θ p ≠ 0) (hq : θ q ≠ 0) (hpq : θ (p + q) ≠ 0) (hh : θ h ≠ 0) :
    ellDelta θ (-a) h * ellDelta θ a h * ellDelta θ (a + b) (p + q) +
        ellDelta θ a p * ellDelta θ a q * ellDelta θ b (p + q) =
      ellDelta θ (-b) h * ellDelta θ b h * ellDelta θ (a + b) (p + q) +
        ellDelta θ a (p + q) * ellDelta θ b p * ellDelta θ b q := by
  have hnq : θ (p - (p + q)) ≠ 0 := by
    rw [show p - (p + q) = -q by ring, hθ.neg]; exact neg_ne_zero.mpr hq
  have hb1 := ellDelta_blowup (θ := θ) ha hb hab hp hpq hnq
  have hb2 := ellDelta_blowup (θ := θ) hb ha (by rwa [add_comm]) hp hpq hnq
  rw [show p + q - p = q by ring, show p - (p + q) = -q by ring] at hb1 hb2
  rw [add_comm b a] at hb2
  have hdiff := ellDelta_neg_mul_sub_eq (θ := θ) ha hb hh hq
  rw [show ellDelta θ (-a) q = -ellDelta θ a (-q) by
        linear_combination ellDelta_neg_add_self (θ := θ) a q,
      show ellDelta θ (-b) q = -ellDelta θ b (-q) by
        linear_combination ellDelta_neg_add_self (θ := θ) b q] at hdiff
  linear_combination
    ellDelta θ (a + b) (p + q) * hdiff + ellDelta θ a q * hb1 - ellDelta θ b q * hb2

/-- Polynomial **monstrous theta identity** underlying the four-term flip relation, with no
nonzero-denominator hypotheses. -/
theorem theta_flip_monstrous (x1 x2 y1 y2 h μ1 μ2 : K) :
    θ (y2 - y1) * (θ h * θ (μ2 + x2 - μ1 - x1) * θ (x2 - y1) * θ (h + x1 - y2) *
          θ (μ1 + x2 - y2) * θ (μ2 + x1 - y1) -
        θ (μ2 - μ1) * θ (h + x1 - x2) * θ (x1 - y1) * θ (h + x2 - y2) *
          θ (μ1 + x1 - y2) * θ (μ2 + x2 - y1)) =
      θ (x2 - x1) * (θ h * θ (x2 - y1) * θ (μ2 + y2 - μ1 - y1) * θ (h + x1 - y2) *
          θ (μ1 + x1 - y1) * θ (μ2 + x2 - y2) -
        θ (μ2 - μ1) * θ (h + y1 - y2) * θ (x2 - y2) * θ (h + x1 - y1) *
          θ (μ1 + x1 - y2) * θ (μ2 + x2 - y1)) := by
  have hf1 := IsOddRiemannTheta.fay θ (μ2 - μ1) (y2 - y1) (x1 - x2) (x2 - y2 + μ1)
  rw [show x1 - x2 + (x2 - y2 + μ1) + (μ2 - μ1) + (y2 - y1) = μ2 + x1 - y1 by ring,
    show x1 - x2 + (x2 - y2 + μ1) + (y2 - y1) = μ1 + x1 - y1 by ring,
    show x2 - y2 + μ1 + (μ2 - μ1) + (y2 - y1) = μ2 + x2 - y1 by ring,
    show x1 - x2 + (x2 - y2 + μ1) = μ1 + x1 - y2 by ring,
    show x1 - x2 + (y2 - y1) = x1 + y2 - x2 - y1 by ring,
    show x1 - x2 - (μ2 - μ1) = -(μ2 + x2 - μ1 - x1) by ring,
    show x2 - y2 + μ1 + (μ2 - μ1) = μ2 + x2 - y2 by ring,
    show μ2 - μ1 + (y2 - y1) = μ2 + y2 - μ1 - y1 by ring,
    show x2 - y2 + μ1 = μ1 + x2 - y2 by ring,
    show x1 - x2 = -(x2 - x1) by ring, hθ.neg, hθ.neg] at hf1
  have hf2 := IsOddRiemannTheta.fay θ (x1 - y1) h (x2 - y2) (y1 - x2)
  rw [show x2 - y2 + (y1 - x2) + (x1 - y1) + h = h + x1 - y2 by ring,
    show x2 - y2 + (y1 - x2) + h = h + y1 - y2 by ring,
    show y1 - x2 + (x1 - y1) + h = h + x1 - x2 by ring,
    show x2 - y2 + (y1 - x2) = -(y2 - y1) by ring, show y1 - x2 + (x1 - y1) = -(x2 - x1) by ring,
    show x2 - y2 - (x1 - y1) = -(x1 + y2 - x2 - y1) by ring,
    show x1 - y1 + h = h + x1 - y1 by ring, show x2 - y2 + h = h + x2 - y2 by ring,
    show y1 - x2 = -(x2 - y1) by ring, hθ.neg, hθ.neg, hθ.neg, hθ.neg] at hf2
  linear_combination θ h * θ (x2 - y1) * θ (h + x1 - y2) * hf1 -
    θ (μ2 - μ1) * θ (μ1 + x1 - y2) * θ (μ2 + x2 - y1) * hf2

/-- **Four-term flip scalar identity** underlying
$\mathcal{C}_1^{\mu_1/\mu_2}(\mathcal{A}) = s_1^\mu \mathcal{C}_3^{\mu_2/\mu_1}(\mathcal{A})$. -/
theorem ellDelta_flip_four_term {x1 x2 x3 x4 h m1 m2 : K}
    (h12 : θ (x1 - x2) ≠ 0) (h13 : θ (x1 - x3) ≠ 0) (h14 : θ (x1 - x4) ≠ 0)
    (h23 : θ (x2 - x3) ≠ 0) (h24 : θ (x2 - x4) ≠ 0) (h34 : θ (x3 - x4) ≠ 0)
    (hh : θ h ≠ 0) (hm1 : θ m1 ≠ 0) (hm2 : θ m2 ≠ 0) (hm12 : θ (m1 - m2) ≠ 0) :
    ellDelta θ (x1 - x4) h * ellDelta θ (x2 - x1) (m1 - m2) *
          ellDelta θ (x1 - x3) m1 * ellDelta θ (x2 - x4) m2 +
        ellDelta θ (x1 - x2) h * ellDelta θ (x2 - x4) h *
          ellDelta θ (x2 - x3) m1 * ellDelta θ (x1 - x4) m2 =
      ellDelta θ (x1 - x4) h * ellDelta θ (x1 - x3) m2 *
          ellDelta θ (x2 - x4) m1 * ellDelta θ (x4 - x3) (m1 - m2) +
        ellDelta θ (x1 - x3) h * ellDelta θ (x3 - x4) h *
          ellDelta θ (x2 - x3) m1 * ellDelta θ (x1 - x4) m2 := by
  have hm := theta_flip_monstrous (θ := θ) x1 x2 x3 x4 h m2 m1
  have h21 : θ (x2 - x1) = -θ (x1 - x2) := IsOddRiemannTheta.map_sub_swap θ x2 x1
  have h43 : θ (x4 - x3) = -θ (x3 - x4) := IsOddRiemannTheta.map_sub_swap θ x4 x3
  simp only [ellDelta_def, h21, h43, show x1 - x4 + h = h + x1 - x4 by ring,
    show x2 - x1 + (m1 - m2) = m1 + x2 - m2 - x1 by ring, show x1 - x3 + m1 = m1 + x1 - x3 by ring,
    show x2 - x4 + m2 = m2 + x2 - x4 by ring, show x1 - x2 + h = h + x1 - x2 by ring,
    show x2 - x4 + h = h + x2 - x4 by ring, show x2 - x3 + m1 = m1 + x2 - x3 by ring,
    show x1 - x4 + m2 = m2 + x1 - x4 by ring, show x1 - x3 + m2 = m2 + x1 - x3 by ring,
    show x2 - x4 + m1 = m1 + x2 - x4 by ring, show x4 - x3 + (m1 - m2) = m1 + x4 - m2 - x3 by ring,
    show x1 - x3 + h = h + x1 - x3 by ring, show x3 - x4 + h = h + x3 - x4 by ring]
  rw [h21, h43] at hm
  field_simp [h12, h13, h14, h23, h24, h34, hh, hm1, hm2, hm12]
  linear_combination hm

end OddRiemannDelta
end EllDelta

/-! ### 3. The complex meromorphic function $F_\tau(x, y)$ -/

/-- Weber's elliptic function $F_\tau(x, y) = \vartheta'(\tau, 0)\,\vartheta(\tau, x + y) /
(\vartheta(\tau, x)\,\vartheta(\tau, y))$ for $\tau \in \mathbb{H}$. -/
noncomputable def ellF (τ : UpperHalfPlane) (x y : ℂ) : ℂ :=
  deriv τ.jacobiOddTheta 0 * τ.jacobiOddTheta (x + y) /
    (τ.jacobiOddTheta x * τ.jacobiOddTheta y)

/-- Definitional expansion of `ellF`. -/
theorem ellF_def (τ : UpperHalfPlane) (x y : ℂ) :
    ellF τ x y = deriv τ.jacobiOddTheta 0 * τ.jacobiOddTheta (x + y) /
      (τ.jacobiOddTheta x * τ.jacobiOddTheta y) := (rfl)

/-- Equivalence $F_\tau(x, y) = \delta_{\tilde{\theta}_\tau}(x, y)$ with `normTheta τ`. -/
theorem ellF_eq_ellDelta_normTheta (τ : UpperHalfPlane) (x y : ℂ) :
    ellF τ x y = ellDelta (normTheta τ) x y := by
  have hd : deriv τ.jacobiOddTheta 0 ≠ 0 := τ.deriv_jacobiOddTheta_zero_ne_zero
  rw [ellF_def, ellDelta_def, normTheta_def, normTheta_def, normTheta_def]; field_simp [hd]

/-- Equivalence of `ellF` expressed in terms of `weberTheta`. -/
theorem ellF_eq_weberTheta (τ : UpperHalfPlane) (x y : ℂ) :
    ellF τ x y = deriv (weberTheta τ) 0 * weberTheta τ (x + y) /
      (weberTheta τ x * weberTheta τ y) := by
  rw [ellF_def, deriv_weberTheta_zero, weberTheta_eq_neg_jacobiOddTheta,
    weberTheta_eq_neg_jacobiOddTheta, weberTheta_eq_neg_jacobiOddTheta]; ring

/-- Symmetry $F_\tau(x, y) = F_\tau(y, x)$. -/
theorem ellF_symm (τ : UpperHalfPlane) (x y : ℂ) : ellF τ x y = ellF τ y x := by
  rw [ellF_eq_ellDelta_normTheta, ellF_eq_ellDelta_normTheta, ellDelta_comm]

/-- Antisymmetry $F_\tau(-x, -y) = -F_\tau(x, y)$. -/
@[simp] theorem ellF_neg (τ : UpperHalfPlane) (x y : ℂ) : ellF τ (-x) (-y) = -ellF τ x y := by
  have : IsOddRiemannTheta (normTheta τ) := isOddRiemannTheta_normTheta τ
  rw [ellF_eq_ellDelta_normTheta, ellF_eq_ellDelta_normTheta, ellDelta_neg]

/-- General lattice-shift quasi-periodicity of $F_\tau(x, y)$. -/
theorem ellF_add_int_mul_tau_add_int (τ : UpperHalfPlane) (x y : ℂ) (k₁ k₂ l₁ l₂ : ℤ) :
    ellF τ (x + (k₁ : ℂ) + (l₁ : ℂ) * (τ : ℂ)) (y + (k₂ : ℂ) + (l₂ : ℂ) * (τ : ℂ)) =
      cexp (-2 * (π : ℂ) * I *
          ((l₁ : ℂ) * (l₂ : ℂ) * (τ : ℂ) + (l₁ : ℂ) * y + (l₂ : ℂ) * x)) * ellF τ x y := by
  rw [ellF_def, ellF_def,
    show x + (k₁ : ℂ) + (l₁ : ℂ) * (τ : ℂ) + (y + (k₂ : ℂ) + (l₂ : ℂ) * (τ : ℂ)) =
      (x + y) + ((l₁ + l₂ : ℤ) : ℂ) * (τ : ℂ) + ((k₁ + k₂ : ℤ) : ℂ) by push_cast; ring,
    show x + (k₁ : ℂ) + (l₁ : ℂ) * (τ : ℂ) = x + (l₁ : ℂ) * (τ : ℂ) + (k₁ : ℂ) by ring,
    show y + (k₂ : ℂ) + (l₂ : ℂ) * (τ : ℂ) = y + (l₂ : ℂ) * (τ : ℂ) + (k₂ : ℂ) by ring,
    τ.jacobiOddTheta_add_int_mul_tau_add_int, τ.jacobiOddTheta_add_int_mul_tau_add_int,
    τ.jacobiOddTheta_add_int_mul_tau_add_int,
    show ((-1 : ℂ) ^ (l₁ + l₂ + (k₁ + k₂))) = (-1 : ℂ) ^ (l₁ + k₁) * (-1 : ℂ) ^ (l₂ + k₂) by
      rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]; congr 1; ring,
    show cexp (-(π : ℂ) * I * ((l₁ + l₂ : ℤ) : ℂ) ^ 2 * (τ : ℂ) -
        2 * (π : ℂ) * I * ((l₁ + l₂ : ℤ) : ℂ) * (x + y)) =
      cexp (-2 * (π : ℂ) * I * ((l₁ : ℂ) * (l₂ : ℂ) * (τ : ℂ) + (l₁ : ℂ) * y + (l₂ : ℂ) * x)) *
        (cexp (-(π : ℂ) * I * (l₁ : ℂ) ^ 2 * (τ : ℂ) - 2 * (π : ℂ) * I * (l₁ : ℂ) * x) *
          cexp (-(π : ℂ) * I * (l₂ : ℂ) ^ 2 * (τ : ℂ) - 2 * (π : ℂ) * I * (l₂ : ℂ) * y)) by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring]
  by_cases hden : τ.jacobiOddTheta x * τ.jacobiOddTheta y = 0
  · rcases mul_eq_zero.mp hden with h | h <;> simp [h]
  · field_simp [zpow_ne_zero _ (by norm_num : (-1 : ℂ) ≠ 0), Complex.exp_ne_zero, hden]

/-- Periodicity $F_\tau(x + 1, y) = F_\tau(x, y)$. -/
theorem ellF_add_one_left (τ : UpperHalfPlane) (x y : ℂ) : ellF τ (x + 1) y = ellF τ x y := by
  simpa using ellF_add_int_mul_tau_add_int τ x y 1 0 0 0

/-- Periodicity $F_\tau(x, y + 1) = F_\tau(x, y)$. -/
theorem ellF_add_one_right (τ : UpperHalfPlane) (x y : ℂ) : ellF τ x (y + 1) = ellF τ x y := by
  simpa using ellF_add_int_mul_tau_add_int τ x y 0 1 0 0

/-- Quasi-periodicity $F_\tau(x + \tau, y) = e^{-2\pi i y} F_\tau(x, y)$. -/
theorem ellF_add_tau_left (τ : UpperHalfPlane) (x y : ℂ) :
    ellF τ (x + (τ : ℂ)) y = cexp (-2 * (π : ℂ) * I * y) * ellF τ x y := by
  simpa using ellF_add_int_mul_tau_add_int τ x y 0 0 1 0

/-- Quasi-periodicity $F_\tau(x, y + \tau) = e^{-2\pi i x} F_\tau(x, y)$. -/
theorem ellF_add_tau_right (τ : UpperHalfPlane) (x y : ℂ) :
    ellF τ x (y + (τ : ℂ)) = cexp (-2 * (π : ℂ) * I * x) * ellF τ x y := by
  simpa using ellF_add_int_mul_tau_add_int τ x y 0 0 0 1

/-! ### 4. Bundle-type cocycle and $\mathbb{Z}^n \oplus \mathbb{Z}^n$ action (Section 6) -/

/-- Automorphy factor associated to an $n \times n$ integer matrix $A$ and $(k, \ell)$ at $z$:
$(-1)^{k^\top A k}\,(-q^{-1/2})^{\ell^\top A \ell}\,e^{-2\pi i\,\ell^\top A z}$ with
$q^{-1/2} = e^{-\pi i \tau}$ (see `paper_lineBundleFactor_not_cocycle` for the $+1/2$ sign). -/
noncomputable def lineBundleFactor (τ : UpperHalfPlane) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℤ) (k l : Fin n → ℤ) (z : Fin n → ℂ) : ℂ :=
  (-1 : ℂ) ^ (∑ i, ∑ j, k i * A i j * k j) *
    (-cexp (-(π : ℂ) * I * (τ : ℂ))) ^ (∑ i, ∑ j, l i * A i j * l j) *
    cexp (-2 * (π : ℂ) * I * ∑ i, ∑ j, (l i : ℂ) * (A i j : ℂ) * z j)

/-- Definitional expansion of `lineBundleFactor`. -/
theorem lineBundleFactor_def (τ : UpperHalfPlane) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℤ) (k l : Fin n → ℤ) (z : Fin n → ℂ) :
    lineBundleFactor τ A k l z = (-1 : ℂ) ^ (∑ i, ∑ j, k i * A i j * k j) *
      (-cexp (-(π : ℂ) * I * (τ : ℂ))) ^ (∑ i, ∑ j, l i * A i j * l j) *
      cexp (-2 * (π : ℂ) * I * ∑ i, ∑ j, (l i : ℂ) * (A i j : ℂ) * z j) := (rfl)

/-- Identity element $(0, 0)$ has automorphy factor $1$. -/
@[simp] theorem lineBundleFactor_zero (τ : UpperHalfPlane) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℤ) (z : Fin n → ℂ) :
    lineBundleFactor τ A 0 0 z = 1 := by simp [lineBundleFactor_def]

/-- Additivity of `lineBundleFactor` in the bundle type matrix $A + B$. -/
theorem lineBundleFactor_matrix_add (τ : UpperHalfPlane) {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℤ) (k l : Fin n → ℤ) (z : Fin n → ℂ) :
    lineBundleFactor τ (A + B) k l z =
      lineBundleFactor τ A k l z * lineBundleFactor τ B k l z := by
  rw [lineBundleFactor_def, lineBundleFactor_def, lineBundleFactor_def]
  simp only [Matrix.add_apply, Int.cast_add, mul_add, add_mul, Finset.sum_add_distrib]
  rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
    zpow_add₀ (neg_ne_zero.mpr (Complex.exp_ne_zero _)), Complex.exp_add]; ring

private theorem quad_add_of_isSymm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (hA : A.IsSymm)
    (u v : Fin n → ℤ) :
    (∑ i, ∑ j, (u i + v i) * A i j * (u j + v j)) = (∑ i, ∑ j, u i * A i j * u j) +
      (∑ i, ∑ j, v i * A i j * v j) + 2 * (∑ i, ∑ j, u i * A i j * v j) := by
  have hcross : (∑ i, ∑ j, v i * A i j * u j) = ∑ i, ∑ j, u i * A i j * v j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : A j i = A i j := congrFun (congrFun hA i) j; rw [hij]; ring
  have hexp : (∑ i, ∑ j, (u i + v i) * A i j * (u j + v j)) = (∑ i, ∑ j, u i * A i j * u j) +
      (∑ i, ∑ j, u i * A i j * v j) +
        ((∑ i, ∑ j, v i * A i j * u j) + (∑ i, ∑ j, v i * A i j * v j)) := by
    simp only [add_mul, mul_add, Finset.sum_add_distrib]; ring
  linarith

private theorem neg_one_zpow_two_mul (m : ℤ) : (-1 : ℂ) ^ (2 * m) = 1 := by
  rw [zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]

private theorem neg_exp_zpow_two_mul (τ : UpperHalfPlane) (m : ℤ) :
    (-cexp (-(π : ℂ) * I * (τ : ℂ))) ^ (2 * m) =
      cexp (-2 * (π : ℂ) * I * (m : ℂ) * (τ : ℂ)) := by
  rw [zpow_mul, show (-cexp (-(π : ℂ) * I * (τ : ℂ))) ^ (2 : ℤ) =
      cexp (-2 * (π : ℂ) * I * (τ : ℂ)) by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, sq, neg_mul_neg, ← Complex.exp_add]
    congr 1; ring, ← Complex.exp_int_mul]
  congr 1; ring

private theorem exp_neg_two_pi_I_int (m : ℤ) : cexp (-2 * (π : ℂ) * I * (m : ℂ)) = 1 := by
  have h := Complex.exp_int_mul_two_pi_mul_I (-m); push_cast at h; convert h using 2; ring

/-- **Cocycle identity** for `lineBundleFactor` when $A$ is symmetric. -/
theorem lineBundleFactor_add (τ : UpperHalfPlane) {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℤ} (hA : A.IsSymm)
    (k₁ l₁ k₂ l₂ : Fin n → ℤ) (z : Fin n → ℂ) :
    lineBundleFactor τ A (k₁ + k₂) (l₁ + l₂) z =
      lineBundleFactor τ A k₁ l₁ (fun j ↦ z j + (k₂ j : ℂ) + (l₂ j : ℂ) * (τ : ℂ)) *
        lineBundleFactor τ A k₂ l₂ z := by
  let Q (u v : Fin n → ℤ) : ℤ := ∑ i, ∑ j, u i * A i j * v j
  have hk' : (-1 : ℂ) ^ Q (k₁ + k₂) (k₁ + k₂) = (-1 : ℂ) ^ Q k₁ k₁ * (-1 : ℂ) ^ Q k₂ k₂ := by
    simp only [Q, Pi.add_apply]; rw [quad_add_of_isSymm hA k₁ k₂,
      zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
      neg_one_zpow_two_mul, mul_one]
  have hl' : (-cexp (-(π : ℂ) * I * (τ : ℂ))) ^ Q (l₁ + l₂) (l₁ + l₂) =
      (-cexp (-(π : ℂ) * I * (τ : ℂ))) ^ Q l₁ l₁ * (-cexp (-(π : ℂ) * I * (τ : ℂ))) ^ Q l₂ l₂ *
        cexp (-2 * (π : ℂ) * I * (Q l₁ l₂ : ℂ) * (τ : ℂ)) := by
    have h2 : -cexp (-(π : ℂ) * I * (τ : ℂ)) ≠ 0 := neg_ne_zero.mpr (Complex.exp_ne_zero _)
    simp only [Q, Pi.add_apply]
    rw [quad_add_of_isSymm hA l₁ l₂, zpow_add₀ h2, zpow_add₀ h2, neg_exp_zpow_two_mul]
  have hshift : cexp (-2 * (π : ℂ) * I * ∑ i, ∑ j, (l₁ i : ℂ) * (A i j : ℂ) *
        (z j + (k₂ j : ℂ) + (l₂ j : ℂ) * (τ : ℂ))) =
      cexp (-2 * (π : ℂ) * I * ∑ i, ∑ j, (l₁ i : ℂ) * (A i j : ℂ) * z j) *
        cexp (-2 * (π : ℂ) * I * (Q l₁ l₂ : ℂ) * (τ : ℂ)) := by
    rw [show (∑ i, ∑ j, (l₁ i : ℂ) * (A i j : ℂ) * (z j + (k₂ j : ℂ) + (l₂ j : ℂ) * (τ : ℂ))) =
        (∑ i, ∑ j, (l₁ i : ℂ) * (A i j : ℂ) * z j) + (Q l₁ k₂ : ℂ) + (Q l₁ l₂ : ℂ) * (τ : ℂ) by
      simp only [Q]; push_cast
      simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc],
      mul_add, mul_add, Complex.exp_add, Complex.exp_add, exp_neg_two_pi_I_int, mul_one]
    congr 2; ring
  have hsum : cexp (-2 * (π : ℂ) * I * ∑ i, ∑ j, ((l₁ + l₂) i : ℂ) * (A i j : ℂ) * z j) =
      cexp (-2 * (π : ℂ) * I * ∑ i, ∑ j, (l₁ i : ℂ) * (A i j : ℂ) * z j) *
        cexp (-2 * (π : ℂ) * I * ∑ i, ∑ j, (l₂ i : ℂ) * (A i j : ℂ) * z j) := by
    simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib, mul_add,
      Complex.exp_add]
  rw [lineBundleFactor_def, lineBundleFactor_def, lineBundleFactor_def]
  change (-1 : ℂ) ^ Q (k₁ + k₂) (k₁ + k₂) * _ * _ = _
  rw [hk', hl', hshift, hsum]; ring

/-- Action of $\mathbb{Z}^n \oplus \mathbb{Z}^n$ on $\mathbb{C}^n \times \mathbb{C}$ for $A$. -/
noncomputable def lineBundleAction (τ : UpperHalfPlane) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (g : (Fin n → ℤ) × (Fin n → ℤ)) (p : (Fin n → ℂ) × ℂ) : (Fin n → ℂ) × ℂ :=
  (fun j ↦ p.1 j + (g.1 j : ℂ) + (g.2 j : ℂ) * (τ : ℂ),
    lineBundleFactor τ A g.1 g.2 p.1 * p.2)

/-- Definitional expansion of `lineBundleAction`. -/
theorem lineBundleAction_def (τ : UpperHalfPlane) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (g : (Fin n → ℤ) × (Fin n → ℤ)) (p : (Fin n → ℂ) × ℂ) :
    lineBundleAction τ A g p = (fun j ↦ p.1 j + (g.1 j : ℂ) + (g.2 j : ℂ) * (τ : ℂ),
      lineBundleFactor τ A g.1 g.2 p.1 * p.2) := (rfl)

/-- `0` acts as the identity in `lineBundleAction`. -/
@[simp] theorem lineBundleAction_zero (τ : UpperHalfPlane) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℤ) (p : (Fin n → ℂ) × ℂ) :
    lineBundleAction τ A 0 p = p := by ext j <;> simp [lineBundleAction_def]

/-- `lineBundleAction` satisfies the additive group action law for symmetric $A$. -/
theorem lineBundleAction_add (τ : UpperHalfPlane) {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : A.IsSymm) (g₁ g₂ : (Fin n → ℤ) × (Fin n → ℤ)) (p : (Fin n → ℂ) × ℂ) :
    lineBundleAction τ A (g₁ + g₂) p = lineBundleAction τ A g₁ (lineBundleAction τ A g₂ p) := by
  ext j
  · simp only [lineBundleAction_def, Prod.fst_add, Prod.snd_add, Pi.add_apply, Int.cast_add]; ring
  · simp only [lineBundleAction_def, Prod.fst_add, Prod.snd_add]
    rw [lineBundleFactor_add τ hA g₁.1 g₁.2 g₂.1 g₂.2 p.1, mul_assoc]

/-- The bundled `AddAction` of $\mathbb{Z}^n \oplus \mathbb{Z}^n$ on
$\mathbb{C}^n \times \mathbb{C}$ for symmetric $A$. -/
@[instance_reducible] noncomputable def lineBundleAddAction (τ : UpperHalfPlane) {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℤ} (hA : A.IsSymm) :
    AddAction ((Fin n → ℤ) × (Fin n → ℤ)) ((Fin n → ℂ) × ℂ) where
  vadd := lineBundleAction τ A
  zero_vadd := lineBundleAction_zero τ A
  add_vadd := lineBundleAction_add τ hA

/-- Definitional expansion of `lineBundleAddAction`. -/
@[simp] theorem lineBundleAddAction_vadd (τ : UpperHalfPlane) {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℤ} (hA : A.IsSymm)
    (g : (Fin n → ℤ) × (Fin n → ℤ)) (p : (Fin n → ℂ) × ℂ) :
    (lineBundleAddAction τ hA).vadd g p = lineBundleAction τ A g p := (rfl)

/-- `τ.jacobiOddTheta` transforms with bundle type $A = [1]$ (quadratic form $\frac{1}{2} x^2$). -/
theorem jacobiOddTheta_lineBundle_transform (τ : UpperHalfPlane)
    (k l : Fin 1 → ℤ) (z : Fin 1 → ℂ) :
    τ.jacobiOddTheta (z 0 + (k 0 : ℂ) + (l 0 : ℂ) * (τ : ℂ)) =
      lineBundleFactor τ !![(1 : ℤ)] k l z * τ.jacobiOddTheta (z 0) := by
  rw [show z 0 + (k 0 : ℂ) + (l 0 : ℂ) * (τ : ℂ) = z 0 + (l 0 : ℂ) * (τ : ℂ) + (k 0 : ℂ) by ring,
    τ.jacobiOddTheta_add_int_mul_tau_add_int, lineBundleFactor_def]
  simp only [Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
    mul_one, Int.cast_one]
  congr 1
  have hparity : ∀ m : ℤ, (-1 : ℂ) ^ (m * m) = (-1 : ℂ) ^ m := fun m ↦ by
    have hev : (2 : ℤ) ∣ m * (m - 1) := by
      rcases Int.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · exact ⟨r * (r + r - 1), by ring⟩
      · exact ⟨(2 * r + 1) * r, by ring⟩
    rw [show m * m = m + 2 * (m * (m - 1) / 2) by linarith [Int.mul_ediv_cancel' hev],
      zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), neg_one_zpow_two_mul, mul_one]
  rw [show (-cexp (-(π : ℂ) * I * (τ : ℂ))) ^ (l 0 * l 0) =
      (-1 : ℂ) ^ (l 0 * l 0) * cexp (-(π : ℂ) * I * (l 0 : ℂ) ^ 2 * (τ : ℂ)) by
      rw [show -cexp (-(π : ℂ) * I * (τ : ℂ)) = (-1 : ℂ) * cexp (-(π : ℂ) * I * (τ : ℂ)) by ring,
        mul_zpow, ← Complex.exp_int_mul]; congr 2; push_cast; ring,
    hparity (k 0), hparity (l 0), zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
    show cexp (-(π : ℂ) * I * (l 0 : ℂ) ^ 2 * (τ : ℂ) - 2 * (π : ℂ) * I * (l 0 : ℂ) * z 0) =
      cexp (-(π : ℂ) * I * (l 0 : ℂ) ^ 2 * (τ : ℂ)) *
        cexp (-2 * (π : ℂ) * I * ((l 0 : ℂ) * z 0)) by rw [← Complex.exp_add]; congr 1; ring]
  ring

/-- `ellF τ` transforms with bundle type $A = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$. -/
theorem ellF_lineBundle_transform (τ : UpperHalfPlane) (k l : Fin 2 → ℤ) (z : Fin 2 → ℂ) :
    ellF τ (z 0 + (k 0 : ℂ) + (l 0 : ℂ) * (τ : ℂ))
        (z 1 + (k 1 : ℂ) + (l 1 : ℂ) * (τ : ℂ)) =
      lineBundleFactor τ !![(0 : ℤ), 1; 1, 0] k l z * ellF τ (z 0) (z 1) := by
  rw [ellF_add_int_mul_tau_add_int, lineBundleFactor_def]
  simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_zero, zero_mul, zero_add, add_zero, mul_one, Int.cast_zero, Int.cast_one]
  congr 1
  rw [show k 0 * k 1 + k 1 * k 0 = 2 * (k 0 * k 1) by ring,
    show l 0 * l 1 + l 1 * l 0 = 2 * (l 0 * l 1) by ring,
    neg_one_zpow_two_mul, one_mul, neg_exp_zpow_two_mul, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- The product of sections of bundle types $A$ and $B$ transforms with bundle type $A + B$. -/
theorem section_mul_lineBundle_transform (τ : UpperHalfPlane) {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℤ} {f g : (Fin n → ℂ) → ℂ}
    (hf : ∀ k l z, f (fun j ↦ z j + (k j : ℂ) + (l j : ℂ) * (τ : ℂ)) =
      lineBundleFactor τ A k l z * f z)
    (hg : ∀ k l z, g (fun j ↦ z j + (k j : ℂ) + (l j : ℂ) * (τ : ℂ)) =
      lineBundleFactor τ B k l z * g z) (k l : Fin n → ℤ) (z : Fin n → ℂ) :
    f (fun j ↦ z j + (k j : ℂ) + (l j : ℂ) * (τ : ℂ)) *
        g (fun j ↦ z j + (k j : ℂ) + (l j : ℂ) * (τ : ℂ)) =
      lineBundleFactor τ (A + B) k l z * (f z * g z) := by
  rw [hf, hg, lineBundleFactor_matrix_add]; ring

/-- Counterexample: replacing $-q^{-1/2}$ by $-q^{1/2} = -e^{\pi i \tau}$ violates the
$\mathbb{Z} \oplus \mathbb{Z}$ cocycle law for $A = [1]$ at every $\tau \in \mathbb{H}$. -/
theorem paper_lineBundleFactor_not_cocycle (τ : UpperHalfPlane) :
    let raw : (Fin 1 → ℤ) → (Fin 1 → ℤ) → (Fin 1 → ℂ) → ℂ := fun k l z ↦
      (-1 : ℂ) ^ (k 0 * k 0) * (-cexp ((π : ℂ) * I * (τ : ℂ))) ^ (l 0 * l 0) *
        cexp (-2 * (π : ℂ) * I * (l 0 : ℂ) * z 0)
    raw 0 (![1] + ![1]) 0 ≠
      raw 0 ![1] (fun j ↦ (0 : Fin 1 → ℂ) j + (0 : ℂ) + ((![1] j : ℤ) : ℂ) * (τ : ℂ)) *
        raw 0 ![1] 0 := by
  intro raw h
  simp only [raw, Pi.add_apply, Pi.zero_apply, Matrix.cons_val_zero, Int.cast_one,
    zero_add, one_mul, mul_zero, Complex.exp_zero, mul_one, zpow_zero] at h
  rw [show (-cexp ((π : ℂ) * I * (τ : ℂ))) ^ ((1 + 1 : ℤ) * (1 + 1 : ℤ)) =
      cexp (4 * (π : ℂ) * I * (τ : ℂ)) by
      rw [show ((1 + 1 : ℤ) * (1 + 1 : ℤ)) = ((4 : ℕ) : ℤ) by norm_num, zpow_natCast,
        show (-cexp ((π : ℂ) * I * (τ : ℂ))) ^ 4 = cexp ((π : ℂ) * I * (τ : ℂ)) ^ 4 by ring,
        ← Complex.exp_nat_mul]; congr 1; ring,
    show (-cexp ((π : ℂ) * I * (τ : ℂ))) ^ (1 : ℤ) * cexp (-2 * (π : ℂ) * I * (τ : ℂ)) *
        (-cexp ((π : ℂ) * I * (τ : ℂ))) ^ (1 : ℤ) = 1 by
      rw [zpow_one, show (-cexp ((π : ℂ) * I * (τ : ℂ))) * cexp (-2 * (π : ℂ) * I * (τ : ℂ)) *
          (-cexp ((π : ℂ) * I * (τ : ℂ))) = cexp ((π : ℂ) * I * (τ : ℂ)) *
            cexp ((π : ℂ) * I * (τ : ℂ)) * cexp (-2 * (π : ℂ) * I * (τ : ℂ)) by ring,
        ← Complex.exp_add, ← Complex.exp_add, show (π : ℂ) * I * (τ : ℂ) +
          (π : ℂ) * I * (τ : ℂ) + (-2 * (π : ℂ) * I * (τ : ℂ)) = 0 by ring, Complex.exp_zero]] at h
  have hnorm : ‖cexp (4 * (π : ℂ) * I * (τ : ℂ))‖ < 1 := by
    rw [Complex.norm_exp, show (4 * (π : ℂ) * I * (τ : ℂ)).re = -(4 * π * τ.im) by
        simp [Complex.mul_re, Complex.mul_im], Real.exp_lt_one_iff]
    nlinarith [Real.pi_pos, τ.im_pos]
  rw [h, norm_one] at hnorm; exact lt_irrefl 1 hnorm

/-! ### 5. Non-vacuity instantiations on concrete elliptic witnesses -/

/-- Any $z \in \mathbb{C}$ with $\mathrm{Im}(z) = 0$ and $0 < |\mathrm{Re}(z)| < 1$ avoids the
period lattice of every $\tau \in \mathbb{H}$. -/
theorem normTheta_real_ne_zero (τ : UpperHalfPlane) {z : ℂ}
    (hz : z.im = 0) (hr0 : 0 < |z.re|) (hr1 : |z.re| < 1) : normTheta τ z ≠ 0 := by
  rw [ne_eq, normTheta_eq_zero_iff, PeriodPair.mem_lattice]
  rintro ⟨m, n, hmn⟩
  rw [τ.periodPair_ω₁, τ.periodPair_ω₂, mul_one] at hmn
  have hm : m = 0 := Int.cast_eq_zero.mp <| (mul_eq_zero.mp <| by
    have h := congrArg Complex.im hmn; simpa [hz, Complex.add_im, Complex.mul_im] using h)
    |>.resolve_right τ.im_pos.ne'
  subst hm
  have hre : (n : ℝ) = z.re := by simpa [Complex.add_re] using congrArg Complex.re hmn
  rw [← hre] at hr0 hr1
  have habs : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs (by rintro rfl; simp at hr0)
  linarith

/-- Concrete elliptic witness for `ellDelta_braid_four_term` at `normTheta UpperHalfPlane.I`. -/
theorem ellDelta_braid_four_term_normTheta_I :
    let θ := normTheta UpperHalfPlane.I
    ellDelta θ (-(1 / 5 : ℂ)) (1 / 7) * ellDelta θ (1 / 5) (1 / 7) *
          ellDelta θ (1 / 5 + 2 / 5) (1 / 11 + 2 / 11) +
        ellDelta θ (1 / 5) (1 / 11) * ellDelta θ (1 / 5) (2 / 11) *
          ellDelta θ (2 / 5) (1 / 11 + 2 / 11) =
      ellDelta θ (-(2 / 5 : ℂ)) (1 / 7) * ellDelta θ (2 / 5) (1 / 7) *
          ellDelta θ (1 / 5 + 2 / 5) (1 / 11 + 2 / 11) +
        ellDelta θ (1 / 5) (1 / 11 + 2 / 11) * ellDelta θ (2 / 5) (1 / 11) *
          ellDelta θ (2 / 5) (2 / 11) := by
  have : IsOddRiemannTheta (normTheta UpperHalfPlane.I) := isOddRiemannTheta_normTheta _
  refine ellDelta_braid_four_term (θ := normTheta UpperHalfPlane.I) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    exact normTheta_real_ne_zero _ (by simp) (by norm_num) (by norm_num)

/-- Concrete elliptic witness for `ellDelta_flip_four_term` at `normTheta UpperHalfPlane.I`. -/
theorem ellDelta_flip_four_term_normTheta_I :
    let θ := normTheta UpperHalfPlane.I
    ellDelta θ ((0 : ℂ) - 1 / 2) (1 / 7) * ellDelta θ ((1 / 5 : ℂ) - 0) ((1 / 5 : ℂ) - 2 / 5) *
          ellDelta θ ((0 : ℂ) - 3 / 10) (1 / 5) * ellDelta θ ((1 / 5 : ℂ) - 1 / 2) (2 / 5) +
        ellDelta θ ((0 : ℂ) - 1 / 5) (1 / 7) * ellDelta θ ((1 / 5 : ℂ) - 1 / 2) (1 / 7) *
          ellDelta θ ((1 / 5 : ℂ) - 3 / 10) (1 / 5) * ellDelta θ ((0 : ℂ) - 1 / 2) (2 / 5) =
      ellDelta θ ((0 : ℂ) - 1 / 2) (1 / 7) * ellDelta θ ((0 : ℂ) - 3 / 10) (2 / 5) *
          ellDelta θ ((1 / 5 : ℂ) - 1 / 2) (1 / 5) *
          ellDelta θ ((1 / 2 : ℂ) - 3 / 10) ((1 / 5 : ℂ) - 2 / 5) +
        ellDelta θ ((0 : ℂ) - 3 / 10) (1 / 7) * ellDelta θ ((3 / 10 : ℂ) - 1 / 2) (1 / 7) *
          ellDelta θ ((1 / 5 : ℂ) - 3 / 10) (1 / 5) * ellDelta θ ((0 : ℂ) - 1 / 2) (2 / 5) := by
  have : IsOddRiemannTheta (normTheta UpperHalfPlane.I) := isOddRiemannTheta_normTheta _
  refine ellDelta_flip_four_term (θ := normTheta UpperHalfPlane.I) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    exact normTheta_real_ne_zero _ (by simp) (by norm_num) (by norm_num)

end Papers.arxiv_2404_08911
