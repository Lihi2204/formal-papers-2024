module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Priyanka Sharma, Ashutosh Singh, Om Prakash,
"DNA codes from (θ, d, γ)-constacyclic codes over Z_4 + ω Z_4", arXiv:2412.10212 (v1),
https://arxiv.org/abs/2412.10212. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Algebra.OreExtension.Division
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Ring.Prod
public import Mathlib.RingTheory.Ideal.Quotient.Operations

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The Ring $\mathbb{Z}_4 + \omega\mathbb{Z}_4$, Gray Map, Lee Metric, and Skew Polynomial Ring

This module formalizes Section 2 (Preliminaries) of Priyanka Sharma, Ashutosh Singh, and
Om Prakash, *"DNA codes from $(\text{\textbaro}, \mathfrak{d}, \gamma)$-constacyclic codes over
$\mathbb{Z}_4 + \omega\mathbb{Z}_4$"* (`arXiv:2412.10212v1`):

1. **The commutative semi-local principal ideal ring**
   $\mathfrak{R} = \mathbb{Z}_4 + \omega\mathbb{Z}_4$ (`Z4Omega`), where $\omega^2 = \omega$:
   * Explicit representation `Z4Omega` of elements $a + \omega b$ with $a, b \in \mathbb{Z}_4$,
     `CommRing` and `Algebra (ZMod 4)` structures, cardinality $|\mathfrak{R}| = 16$, and
     defining idempotent identity $\omega^2 = \omega$ (`omega_sq`).
   * The Gray map $\phi : \mathfrak{R} \to \mathbb{Z}_4^2$ defined by
     $\phi(a + \omega b) = (a, a + b)$, realized both as a $\mathbb{Z}_4$-linear isomorphism
     (`grayLinearEquiv`) and as a ring/algebra isomorphism
     $\mathfrak{R} \simeq \mathbb{Z}_4 \times \mathbb{Z}_4$ (`grayRingEquiv`, `grayAlgEquiv`).
   * Explicit $\mathbb{Z}_4$-algebra isomorphism
     $\mathfrak{R} \simeq \mathbb{Z}_4[\omega]/\langle \omega^2 - \omega \rangle$
     (`quotientPolyAlgEquiv`).
   * Unit characterization
     $\mathfrak{R}^* = \{a + \omega b \in \mathfrak{R} \mid a, a + b \in \mathbb{Z}_4^*\}$
     (`isUnit_iff`) and unit count $|\mathfrak{R}^*| = 4$ (`card_units_z4Omega`).
   * Principal ideal ring instance (`instIsPrincipalIdealRingZ4Omega`), enumeration of all $9$
     ideals of $\mathfrak{R}$ (`card_ideal_z4Omega`), and proof that $\langle 1 + \omega \rangle$
     and $\langle 2 + \omega \rangle$ are the two maximal ideals of $\mathfrak{R}$
     (`isMaximal_span_one_add_omega`, `isMaximal_span_two_add_omega`, `isMaximal_ideal_iff`).
2. **Lee weight, Lee distance, and componentwise Gray isometry**:
   * Lee weight `leeWeightZ4` on $\mathbb{Z}_4$ ($0 \mapsto 0$, $1, 3 \mapsto 1$, $2 \mapsto 2$)
     and `leeWeightZ4Vec` / `leeDistZ4Vec` on $\mathbb{Z}_4^m$.
   * Componentwise Gray map $\Phi : \mathfrak{R}^n \simeq_{\mathbb{Z}_4} \mathbb{Z}_4^{2n}$
     (`grayMapVec`), Lee weight `leeWeightR` / `leeWeightRVec` and Lee distance `leeDistRVec`
     on $\mathfrak{R}^n$, and distance-preserving isometry identities
     (`leeWeightZ4Vec_grayMapVec`, `leeDistZ4Vec_grayMapVec`).
3. **Automorphism $\text{\textbaro}$, $\text{\textbaro}$-derivation $\mathfrak{d}$, and skew
   polynomial ring $\mathfrak{R}[x; \text{\textbaro}, \mathfrak{d}]$**:
   * The order-$2$ $\mathbb{Z}_4$-algebra automorphism
     $\text{\textbaro}(a + \omega b) = a + (1 + 3\omega)b$
     (`thetaAlgHom`, `thetaAlgEquiv`, `thetaAlgHom_involutive`, `thetaAlgHom_ne_id`).
   * The $\text{\textbaro}$-derivation
     $\mathfrak{d}(a + \omega b) = \alpha(\text{\textbaro}(a + \omega b) - (a + \omega b))
     = \alpha(1 + 2\omega)b$ for $\alpha \in \mathfrak{R}$ satisfying
     $\text{\textbaro}(\alpha) + \alpha = 0$ (`IsValidAlpha`, `skewDeriv`), and classification of
     the three nonzero parameters $\alpha \in \{2, 1 + 2\omega, 3 + 2\omega\}$
     (`isValidAlpha_and_ne_zero_iff`).
   * Nilpotency $\mathfrak{d}^n(\mathfrak{r}) = 0$ for $n > 1$ and anti-commutation
     $\mathfrak{d}(\text{\textbaro}(\mathfrak{r})) +
     \text{\textbaro}(\mathfrak{d}(\mathfrak{r})) = 0$
     (`skewDeriv_iterate_eq_zero_of_one_lt`, `skewDeriv_theta_add_theta_skewDeriv`).
   * Power-commutation rules in $\mathfrak{R}[x; \text{\textbaro}, \mathfrak{d}]$
     (`X_sq_mul_C`, `X_pow_mul_C_of_even`, `X_pow_mul_C_of_odd`, `X_pow_mul_C_ite`) and the
     right division algorithm by polynomials with unit leading coefficient
     (`right_division_algorithm`, `existsUnique_right_div_mod`).

## Main declarations

* `Z4Omega`, `Z4Omega.ω`, `Z4Omega.omega_sq`, `Z4Omega.grayRingEquiv`,
  `Z4Omega.quotientPolyAlgEquiv`, `Z4Omega.isUnit_iff`,
  `Z4Omega.card_ideal_z4Omega`, `Z4Omega.isMaximal_ideal_iff`
* `Z4Omega.leeWeightZ4`, `Z4Omega.leeWeightR`,
  `Z4Omega.grayMapVec`, `Z4Omega.leeWeightZ4Vec_grayMapVec`,
  `Z4Omega.leeDistZ4Vec_grayMapVec`
* `Z4Omega.thetaAlgHom`, `Z4Omega.IsValidAlpha`,
  `Z4Omega.skewDeriv`, `Z4Omega.SkewPoly`,
  `Z4Omega.skewDeriv_iterate_eq_zero_of_one_lt`,
  `Z4Omega.skewDeriv_theta_add_theta_skewDeriv`,
  `Z4Omega.X_pow_mul_C_ite`, `Z4Omega.right_division_algorithm`

## Source correspondence

* Section 2, Preliminaries (`main.tex`, lines 94–163):
  * Ring $\mathfrak{R} = \mathbb{Z}_4 + \omega\mathbb{Z}_4$, quotient isomorphism, units, and
    $9$ principal ideals with two maximal ideals (lines 95–96): `Z4Omega`, `quotientPolyAlgEquiv`,
    `isUnit_iff`, `instIsPrincipalIdealRingZ4Omega`, `card_ideal_z4Omega`,
    `isMaximal_span_one_add_omega`, `isMaximal_span_two_add_omega`, `isMaximal_ideal_iff`.
  * Lee weight and Gray map $\phi, \Phi$ (lines 99–103): `leeWeightZ4`, `grayMap`,
    `grayLinearEquiv`, `grayMapVec`, `leeWeightR`, `leeWeightZ4Vec_grayMapVec`,
    `leeDistZ4Vec_grayMapVec`.
  * Definition 1, Definition 2, Eq. `\label{theta}`, and Eq. (2) (lines 105–125):
    `thetaAlgHom`, `IsValidAlpha`, `isValidAlpha_and_ne_zero_iff`, `skewDeriv`, `SkewPoly`.
  * Lemma 1 (`\label{tdcom}`, lines 128–134): `skewDeriv_apply_skewDeriv`,
    `skewDeriv_iterate_eq_zero_of_one_lt`, `skewDeriv_theta_add_theta_skewDeriv`.
  * Lemma 2 (`\label{Gen:xnr}` and Eq. `\label{$x^2r$}`, lines 137–156): `X_sq_mul_C`,
    `X_pow_mul_C_of_even`, `X_pow_mul_C_of_odd`, `X_pow_mul_C_ite`.
  * Theorem 1 (`\label{divalgo}`, lines 158–162): `right_division_algorithm`,
    `existsUnique_right_div_mod`.
-/

@[expose] public section

open Polynomial TauCeti

namespace Papers.arxiv_2412_10212

/-! ### 1. The ring $\mathfrak{R} = \mathbb{Z}_4 + \omega\mathbb{Z}_4$ ($\omega^2 = \omega$) -/

/-- An element $a + \omega b$ of the ring $\mathfrak{R} = \mathbb{Z}_4 + \omega\mathbb{Z}_4$
with $\omega^2 = \omega$ and $a, b \in \mathbb{Z}_4$. -/
@[ext]
structure Z4Omega where
  /-- The constant $\mathbb{Z}_4$-coordinate $a$ in $a + \omega b$. -/
  a : ZMod 4
  /-- The $\omega$-coordinate $b$ in $a + \omega b$. -/
  b : ZMod 4
  deriving DecidableEq

namespace Z4Omega

/-- Explicit equivalence between `Z4Omega` and `ZMod 4 × ZMod 4` via coordinates `(a, b)`. -/
def z4OmegaCoordEquiv : Z4Omega ≃ ZMod 4 × ZMod 4 where
  toFun r := (r.a, r.b)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem z4OmegaCoordEquiv_apply (r : Z4Omega) : z4OmegaCoordEquiv r = (r.a, r.b) := rfl

@[simp, grind =]
theorem z4OmegaCoordEquiv_symm_apply (p : ZMod 4 × ZMod 4) :
    z4OmegaCoordEquiv.symm p = ⟨p.1, p.2⟩ := rfl

/-- Finite type instance on `Z4Omega` with $16$ elements. -/
instance instFintypeZ4Omega : Fintype Z4Omega :=
  Fintype.ofEquiv (ZMod 4 × ZMod 4) z4OmegaCoordEquiv.symm

/-- The ring $\mathfrak{R} = \mathbb{Z}_4 + \omega\mathbb{Z}_4$ has cardinality $16$. -/
@[simp]
theorem card_z4Omega : Fintype.card Z4Omega = 16 := by
  rw [Fintype.card_congr z4OmegaCoordEquiv]
  decide

instance instZeroZ4Omega : Zero Z4Omega := ⟨⟨0, 0⟩⟩
instance instOneZ4Omega : One Z4Omega := ⟨⟨1, 0⟩⟩
instance instAddZ4Omega : Add Z4Omega := ⟨fun x y ↦ ⟨x.a + y.a, x.b + y.b⟩⟩
instance instNegZ4Omega : Neg Z4Omega := ⟨fun x ↦ ⟨-x.a, -x.b⟩⟩
instance instSubZ4Omega : Sub Z4Omega := ⟨fun x y ↦ ⟨x.a - y.a, x.b - y.b⟩⟩
instance instMulZ4Omega : Mul Z4Omega :=
  ⟨fun x y ↦ ⟨x.a * y.a, x.a * y.b + x.b * y.a + x.b * y.b⟩⟩

@[simp, grind =] theorem zero_a : (0 : Z4Omega).a = 0 := rfl
@[simp, grind =] theorem zero_b : (0 : Z4Omega).b = 0 := rfl
@[simp, grind =] theorem one_a : (1 : Z4Omega).a = 1 := rfl
@[simp, grind =] theorem one_b : (1 : Z4Omega).b = 0 := rfl
@[simp, grind =] theorem add_a (x y : Z4Omega) : (x + y).a = x.a + y.a := rfl
@[simp, grind =] theorem add_b (x y : Z4Omega) : (x + y).b = x.b + y.b := rfl
@[simp, grind =] theorem neg_a (x : Z4Omega) : (-x).a = -x.a := rfl
@[simp, grind =] theorem neg_b (x : Z4Omega) : (-x).b = -x.b := rfl
@[simp, grind =] theorem sub_a (x y : Z4Omega) : (x - y).a = x.a - y.a := rfl
@[simp, grind =] theorem sub_b (x y : Z4Omega) : (x - y).b = x.b - y.b := rfl
@[simp, grind =] theorem mul_a (x y : Z4Omega) : (x * y).a = x.a * y.a := rfl
@[simp, grind =] theorem mul_b (x y : Z4Omega) :
    (x * y).b = x.a * y.b + x.b * y.a + x.b * y.b := rfl

/-- Commutative ring structure on $\mathfrak{R} = \mathbb{Z}_4 + \omega\mathbb{Z}_4$
with $\omega^2 = \omega$. -/
instance instCommRingZ4Omega : CommRing Z4Omega where
  add_assoc x y z := by ext <;> simp [add_assoc]
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  add_comm x y := by ext <;> simp [add_comm]
  neg_add_cancel x := by ext <;> simp
  sub_eq_add_neg x y := by ext <;> simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc x y z := by ext <;> simp <;> ring
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  left_distrib x y z := by ext <;> simp <;> ring
  right_distrib x y z := by ext <;> simp <;> ring
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp
  mul_comm x y := by ext <;> simp <;> ring

@[simp, grind =]
theorem natCast_a (n : ℕ) : (n : Z4Omega).a = (n : ZMod 4) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

@[simp, grind =]
theorem natCast_b (n : ℕ) : (n : Z4Omega).b = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

@[simp, grind =]
theorem intCast_a (n : ℤ) : (n : Z4Omega).a = (n : ZMod 4) := by
  cases n <;> simp

@[simp, grind =]
theorem intCast_b (n : ℤ) : (n : Z4Omega).b = 0 := by
  cases n <;> simp

@[simp]
theorem ofNat_a (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : Z4Omega).a = (ofNat(n) : ZMod 4) :=
  natCast_a n

@[simp]
theorem ofNat_b (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : Z4Omega).b = 0 :=
  natCast_b n

/-- Inclusion of $\mathbb{Z}_4$ as constant elements $a + 0\omega \in \mathfrak{R}$. -/
def ofZ4 : ZMod 4 →+* Z4Omega where
  toFun a := ⟨a, 0⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := by ext <;> simp
  map_mul' _ _ := by ext <;> simp

@[simp, grind =] theorem ofZ4_a (a : ZMod 4) : (ofZ4 a).a = a := rfl
@[simp, grind =] theorem ofZ4_b (a : ZMod 4) : (ofZ4 a).b = 0 := rfl

instance instSMulZ4Omega : SMul (ZMod 4) Z4Omega :=
  ⟨fun c x ↦ ⟨c * x.a, c * x.b⟩⟩

@[simp, grind =]
theorem smul_a (c : ZMod 4) (x : Z4Omega) : (c • x).a = c * x.a := rfl

@[simp, grind =]
theorem smul_b (c : ZMod 4) (x : Z4Omega) : (c • x).b = c * x.b := rfl

/-- $\mathbb{Z}_4$-algebra structure on $\mathfrak{R} = \mathbb{Z}_4 + \omega\mathbb{Z}_4$. -/
instance instAlgebraZ4Omega : Algebra (ZMod 4) Z4Omega where
  algebraMap := ofZ4
  commutes' _ _ := mul_comm _ _
  smul_def' _ _ := by ext <;> simp

@[simp, grind =]
theorem algebraMap_z4Omega_apply (a : ZMod 4) :
    algebraMap (ZMod 4) Z4Omega a = ofZ4 a := rfl

/-- The idempotent generator $\omega \in \mathfrak{R} = \mathbb{Z}_4 + \omega\mathbb{Z}_4$. -/
def ω : Z4Omega := ⟨0, 1⟩

@[simp, grind =] theorem omega_a : ω.a = 0 := rfl
@[simp, grind =] theorem omega_b : ω.b = 1 := rfl

/-- The defining idempotent relation $\omega^2 = \omega$ in $\mathfrak{R}$. -/
@[simp, grind =]
theorem omega_sq : ω ^ 2 = ω := by
  ext <;> simp [sq]

/-- Product identity $\omega * \omega = \omega$ in $\mathfrak{R}$. -/
@[simp, grind =]
theorem omega_mul_omega : ω * ω = ω := by
  ext <;> simp

/-- Every element $r \in \mathfrak{R}$ decomposes uniquely as $a + \omega b$ with
$a, b \in \mathbb{Z}_4$. -/
theorem eq_ofZ4_add_omega_mul_ofZ4 (r : Z4Omega) :
    ofZ4 r.a + ω * ofZ4 r.b = r := by
  ext <;> simp

/-! ### 2. The Gray map $\phi : \mathfrak{R} \to \mathbb{Z}_4^2$, units, and ideal structure -/

/-- The Gray map $\phi : \mathfrak{R} \to \mathbb{Z}_4 \times \mathbb{Z}_4$ given by
$\phi(a + \omega b) = (a, a + b)$. -/
def grayMap (r : Z4Omega) : ZMod 4 × ZMod 4 :=
  (r.a, r.a + r.b)

@[simp, grind =]
theorem grayMap_apply (r : Z4Omega) : grayMap r = (r.a, r.a + r.b) := rfl

@[simp, grind =]
theorem grayMap_fst (r : Z4Omega) : (grayMap r).1 = r.a := rfl

@[simp, grind =]
theorem grayMap_snd (r : Z4Omega) : (grayMap r).2 = r.a + r.b := rfl

/-- The Gray map $\phi(a + \omega b) = (a, a + b)$ is a ring isomorphism
$\mathfrak{R} \simeq \mathbb{Z}_4 \times \mathbb{Z}_4$, with inverse
$(u, v) \mapsto u + \omega(v - u)$. -/
def grayRingEquiv : Z4Omega ≃+* ZMod 4 × ZMod 4 where
  toFun := grayMap
  invFun p := ⟨p.1, p.2 - p.1⟩
  left_inv r := by ext <;> simp
  right_inv p := by ext <;> simp
  map_mul' x y := by
    ext
    · simp
    · simp; ring
  map_add' x y := by
    ext
    · simp
    · simp; ring

@[simp, grind =]
theorem grayRingEquiv_apply (r : Z4Omega) : grayRingEquiv r = (r.a, r.a + r.b) := rfl

@[simp, grind =]
theorem grayRingEquiv_symm_apply (p : ZMod 4 × ZMod 4) :
    grayRingEquiv.symm p = ⟨p.1, p.2 - p.1⟩ := rfl

/-- The Gray map $\phi(a + \omega b) = (a, a + b)$ as a $\mathbb{Z}_4$-algebra isomorphism
$\mathfrak{R} \simeq_{\mathbb{Z}_4} \mathbb{Z}_4 \times \mathbb{Z}_4$. -/
def grayAlgEquiv : Z4Omega ≃ₐ[ZMod 4] ZMod 4 × ZMod 4 where
  __ := grayRingEquiv
  commutes' c := by ext <;> simp

@[simp, grind =]
theorem grayAlgEquiv_apply (r : Z4Omega) : grayAlgEquiv r = (r.a, r.a + r.b) := rfl

@[simp, grind =]
theorem grayAlgEquiv_symm_apply (p : ZMod 4 × ZMod 4) :
    grayAlgEquiv.symm p = ⟨p.1, p.2 - p.1⟩ := rfl

/-- The Gray map $\phi(a + \omega b) = (a, a + b)$ as a $\mathbb{Z}_4$-linear equivalence
$\mathfrak{R} \simeq_{\mathbb{Z}_4} \mathbb{Z}_4 \times \mathbb{Z}_4$. -/
def grayLinearEquiv : Z4Omega ≃ₗ[ZMod 4] ZMod 4 × ZMod 4 :=
  grayAlgEquiv.toLinearEquiv

@[simp, grind =]
theorem grayLinearEquiv_apply (r : Z4Omega) : grayLinearEquiv r = (r.a, r.a + r.b) := rfl

@[simp, grind =]
theorem grayLinearEquiv_symm_apply (p : ZMod 4 × ZMod 4) :
    grayLinearEquiv.symm p = ⟨p.1, p.2 - p.1⟩ := rfl

/-- Characterization of units of $\mathfrak{R} = \mathbb{Z}_4 + \omega\mathbb{Z}_4$:
$\mathfrak{R}^* = \{a + \omega b \in \mathfrak{R} \mid a \in \mathbb{Z}_4^* \land
a + b \in \mathbb{Z}_4^*\}$. -/
theorem isUnit_iff (r : Z4Omega) : IsUnit r ↔ IsUnit r.a ∧ IsUnit (r.a + r.b) := by
  have h1 : IsUnit r ↔ IsUnit (grayRingEquiv r) :=
    ⟨fun h ↦ h.map grayRingEquiv, fun h ↦ by simpa using h.map grayRingEquiv.symm⟩
  rw [h1, Prod.isUnit_iff]
  rfl

/-- An element of $\mathbb{Z}_4$ is a unit if and only if it equals $1$ or $3$. -/
theorem isUnit_zmod4_iff (x : ZMod 4) : IsUnit x ↔ x = 1 ∨ x = 3 := by
  rw [isUnit_iff_exists_inv]
  revert x
  decide

/-- The unit group $\mathfrak{R}^*$ has exactly $4$ elements:
$\{1, 1 + 2\omega, 3, 3 + 2\omega\}$. -/
@[simp]
theorem card_units_z4Omega : Fintype.card Z4Omegaˣ = 4 := by
  rw [Fintype.card_congr (MulEquiv.toEquiv (Units.mapEquiv grayRingEquiv.toMulEquiv))]
  decide

/-- Evaluation $\mathbb{Z}_4$-algebra homomorphism $\mathbb{Z}_4[X] \to \mathfrak{R}$ sending
$X \mapsto \omega$. -/
noncomputable def evalOmegaAlgHom : Polynomial (ZMod 4) →ₐ[ZMod 4] Z4Omega :=
  Polynomial.aeval ω

@[simp, grind =]
theorem evalOmegaAlgHom_X : evalOmegaAlgHom (X : Polynomial (ZMod 4)) = ω :=
  aeval_X ω

@[simp, grind =]
theorem evalOmegaAlgHom_C (c : ZMod 4) : evalOmegaAlgHom (C c) = ofZ4 c :=
  aeval_C ω c

/-- Forward $\mathbb{Z}_4$-algebra homomorphism
$\mathbb{Z}_4[\omega]/\langle \omega^2 - \omega \rangle \to \mathfrak{R}$. -/
noncomputable def quotientPolyToZ4Omega :
    (Polynomial (ZMod 4) ⧸ Ideal.span ({X ^ 2 - X} : Set (Polynomial (ZMod 4)))) →ₐ[ZMod 4]
      Z4Omega :=
  Ideal.Quotient.liftₐ (Ideal.span ({X ^ 2 - X} : Set (Polynomial (ZMod 4))))
    evalOmegaAlgHom fun p hp ↦ by
      rw [Ideal.mem_span_singleton] at hp
      rcases hp with ⟨q, rfl⟩
      simp [map_mul, map_sub, map_pow, omega_sq]

/-- Inverse $\mathbb{Z}_4$-algebra homomorphism
$\mathfrak{R} \to \mathbb{Z}_4[\omega]/\langle \omega^2 - \omega \rangle$ sending
$a + \omega b \mapsto \overline{a + b X}$. -/
noncomputable def z4OmegaToQuotientPoly :
    Z4Omega →ₐ[ZMod 4]
      (Polynomial (ZMod 4) ⧸ Ideal.span ({X ^ 2 - X} : Set (Polynomial (ZMod 4)))) where
  toFun r := Ideal.Quotient.mk _ (C r.a + C r.b * X)
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by
    rw [← RingHom.map_add]
    congr 1
    simp only [add_a, add_b, map_add]
    ring
  map_mul' x y := by
    rw [← RingHom.map_mul]
    apply Ideal.Quotient.eq.mpr
    rw [Ideal.mem_span_singleton]
    refine ⟨-C (x.b * y.b), ?_⟩
    simp only [mul_a, mul_b, map_add, map_mul]
    ring
  commutes' c := by
    simp only [algebraMap_z4Omega_apply, ofZ4_a, ofZ4_b, map_zero, zero_mul, add_zero]
    rfl

/-- Explicit $\mathbb{Z}_4$-algebra isomorphism
$\mathbb{Z}_4[\omega]/\langle \omega^2 - \omega \rangle \simeq_{\mathbb{Z}_4} \mathfrak{R}$. -/
noncomputable def quotientPolyAlgEquiv :
    (Polynomial (ZMod 4) ⧸ Ideal.span ({X ^ 2 - X} : Set (Polynomial (ZMod 4)))) ≃ₐ[ZMod 4]
      Z4Omega :=
  AlgEquiv.ofAlgHom quotientPolyToZ4Omega z4OmegaToQuotientPoly
    (AlgHom.ext fun r ↦ by
      change evalOmegaAlgHom (C r.a + C r.b * X) = r
      rw [map_add, map_mul, evalOmegaAlgHom_C, evalOmegaAlgHom_C, evalOmegaAlgHom_X,
        mul_comm (ofZ4 r.b) ω, eq_ofZ4_add_omega_mul_ofZ4])
    (by
      apply Ideal.Quotient.algHom_ext
      apply Polynomial.algHom_ext
      change z4OmegaToQuotientPoly (evalOmegaAlgHom X) = Ideal.Quotient.mk _ X
      rw [evalOmegaAlgHom_X]
      simp [z4OmegaToQuotientPoly])

/-- Every ideal of $\mathbb{Z}_4$ is one of the three principal ideals $\langle 0 \rangle$,
$\langle 2 \rangle$, or $\langle 1 \rangle$. -/
theorem ideal_zmod4_eq (I : Ideal (ZMod 4)) :
    I = ⊥ ∨ I = Ideal.span {(2 : ZMod 4)} ∨ I = ⊤ := by
  by_cases h1 : (1 : ZMod 4) ∈ I
  · right; right; exact (Ideal.eq_top_iff_one I).mpr h1
  · by_cases h3 : (3 : ZMod 4) ∈ I
    · exfalso
      have hmul : (3 : ZMod 4) * 3 ∈ I := I.mul_mem_left 3 h3
      have h33 : (3 : ZMod 4) * 3 = 1 := rfl
      rw [h33] at hmul
      exact h1 hmul
    · by_cases h2 : (2 : ZMod 4) ∈ I
      · right; left
        refine le_antisymm (fun x hx ↦ ?_) (Ideal.span_singleton_le_iff_mem I |>.mpr h2)
        fin_cases x
        · exact Submodule.zero_mem _
        · exact absurd hx h1
        · exact Ideal.subset_span (Set.mem_singleton 2)
        · exact absurd hx h3
      · left
        rw [eq_bot_iff]
        intro x hx
        fin_cases x
        · exact Submodule.zero_mem _
        · exact absurd hx h1
        · exact absurd hx h2
        · exact absurd hx h3

/-- Every ideal of $\mathbb{Z}_4$ is principal. -/
theorem ideal_zmod4_isPrincipal (I : Ideal (ZMod 4)) :
    ∃ a : ZMod 4, I = Ideal.span {a} := by
  rcases ideal_zmod4_eq I with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨2, rfl⟩
  · exact ⟨1, by simp⟩

/-- The three ideals $\langle 0 \rangle$, $\langle 2 \rangle$, and $\langle 1 \rangle$ of
$\mathbb{Z}_4$ are pairwise distinct. -/
theorem ideal_zmod4_bot_ne_span_two : (⊥ : Ideal (ZMod 4)) ≠ Ideal.span {(2 : ZMod 4)} := by
  intro h
  have h2 : (2 : ZMod 4) ∈ (⊥ : Ideal (ZMod 4)) := by
    rw [h]; exact Ideal.subset_span (Set.mem_singleton 2)
  rw [Submodule.mem_bot] at h2
  revert h2; decide

theorem ideal_zmod4_span_two_ne_top : Ideal.span {(2 : ZMod 4)} ≠ (⊤ : Ideal (ZMod 4)) := by
  intro h
  have h1 : (1 : ZMod 4) ∈ Ideal.span {(2 : ZMod 4)} := by rw [h]; trivial
  rw [Ideal.mem_span_singleton] at h1
  rcases h1 with ⟨c, hc⟩
  revert c hc; decide

theorem ideal_zmod4_bot_ne_top : (⊥ : Ideal (ZMod 4)) ≠ (⊤ : Ideal (ZMod 4)) := by
  intro h
  have h1 : (1 : ZMod 4) ∈ (⊥ : Ideal (ZMod 4)) := by rw [h]; trivial
  rw [Submodule.mem_bot] at h1
  revert h1; decide

/-- The ring $\mathbb{Z}_4$ has exactly $3$ ideals. -/
theorem card_ideal_zmod4 : Nat.card (Ideal (ZMod 4)) = 3 := by
  have hfin : (Set.univ : Set (Ideal (ZMod 4))) =
      {⊥, Ideal.span {(2 : ZMod 4)}, ⊤} := by
    ext I
    simp only [Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, true_iff]
    exact ideal_zmod4_eq I
  have h01 : (⊥ : Ideal (ZMod 4)) ≠ Ideal.span {(2 : ZMod 4)} := ideal_zmod4_bot_ne_span_two
  have h12 : Ideal.span {(2 : ZMod 4)} ≠ (⊤ : Ideal (ZMod 4)) := ideal_zmod4_span_two_ne_top
  have h02 : (⊥ : Ideal (ZMod 4)) ≠ ⊤ := ideal_zmod4_bot_ne_top
  rw [← Set.ncard_univ, hfin, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
    Set.ncard_singleton]
  · simpa using h12
  · simp [h01, h02]

/-- First coordinate projection ideal $\{a \in \mathbb{Z}_4 \mid (a, 0) \in \phi(I)\}$ of an ideal
$I$ of $\mathfrak{R}$. -/
def fstIdeal (I : Ideal Z4Omega) : Ideal (ZMod 4) where
  carrier := {a : ZMod 4 | grayRingEquiv.symm (a, 0) ∈ I}
  zero_mem' := by
    change grayRingEquiv.symm 0 ∈ I
    rw [map_zero]
    exact I.zero_mem
  add_mem' {a b} ha hb := by
    change grayRingEquiv.symm (a + b, 0) ∈ I
    have heq : (a + b, (0 : ZMod 4)) = (a, 0) + (b, 0) := by ext <;> simp
    rw [heq, map_add]
    exact I.add_mem ha hb
  smul_mem' c {a} ha := by
    change grayRingEquiv.symm (c * a, 0) ∈ I
    have heq : (c * a, (0 : ZMod 4)) = (c, 0) * (a, 0) := by ext <;> simp
    rw [heq, map_mul]
    exact I.mul_mem_left _ ha

/-- Second coordinate projection ideal $\{b \in \mathbb{Z}_4 \mid (0, b) \in \phi(I)\}$ of an ideal
$I$ of $\mathfrak{R}$. -/
def sndIdeal (I : Ideal Z4Omega) : Ideal (ZMod 4) where
  carrier := {b : ZMod 4 | grayRingEquiv.symm (0, b) ∈ I}
  zero_mem' := by
    change grayRingEquiv.symm 0 ∈ I
    rw [map_zero]
    exact I.zero_mem
  add_mem' {a b} ha hb := by
    change grayRingEquiv.symm (0, a + b) ∈ I
    have heq : ((0 : ZMod 4), a + b) = (0, a) + (0, b) := by ext <;> simp
    rw [heq, map_add]
    exact I.add_mem ha hb
  smul_mem' c {a} ha := by
    change grayRingEquiv.symm (0, c * a) ∈ I
    have heq : ((0 : ZMod 4), c * a) = (0, c) * (0, a) := by ext <;> simp
    rw [heq, map_mul]
    exact I.mul_mem_left _ ha

/-- An element $r \in \mathfrak{R}$ belongs to an ideal $I$ if and only if the two components of its
Gray image $\phi(r) = (r_1, r_2)$ belong to `fstIdeal I` and `sndIdeal I`, respectively. -/
theorem mem_ideal_iff_gray {I : Ideal Z4Omega} {r : Z4Omega} :
    r ∈ I ↔ (grayRingEquiv r).1 ∈ fstIdeal I ∧ (grayRingEquiv r).2 ∈ sndIdeal I := by
  constructor
  · intro hr
    have h1 : grayRingEquiv.symm ((grayRingEquiv r).1, 0) =
        grayRingEquiv.symm (1, 0) * r := by
      apply grayRingEquiv.injective
      simp
    have h2 : grayRingEquiv.symm (0, (grayRingEquiv r).2) =
        grayRingEquiv.symm (0, 1) * r := by
      apply grayRingEquiv.injective
      simp
    exact ⟨by change grayRingEquiv.symm ((grayRingEquiv r).1, 0) ∈ I; rw [h1];
              exact I.mul_mem_left _ hr,
      by change grayRingEquiv.symm (0, (grayRingEquiv r).2) ∈ I; rw [h2];
         exact I.mul_mem_left _ hr⟩
  · rintro ⟨h1, h2⟩
    have hr : r = grayRingEquiv.symm ((grayRingEquiv r).1, 0) +
        grayRingEquiv.symm (0, (grayRingEquiv r).2) := by
      apply grayRingEquiv.injective
      ext <;> simp
    rw [hr]
    exact I.add_mem h1 h2

/-- Explicit order-preserving equivalence between ideals of $\mathfrak{R}$ and pairs of ideals
of $\mathbb{Z}_4$. -/
def idealZ4OmegaEquiv : Ideal Z4Omega ≃ Ideal (ZMod 4) × Ideal (ZMod 4) where
  toFun I := (fstIdeal I, sndIdeal I)
  invFun J :=
    { carrier := {r : Z4Omega | (grayRingEquiv r).1 ∈ J.1 ∧ (grayRingEquiv r).2 ∈ J.2}
      zero_mem' := by simp
      add_mem' := fun {x y} hx hy ↦ by
        simp only [Set.mem_ofPred_eq, map_add, Prod.fst_add, Prod.snd_add]
        exact ⟨J.1.add_mem hx.1 hy.1, J.2.add_mem hx.2 hy.2⟩
      smul_mem' := fun c {x} hx ↦ by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul, Prod.fst_mul, Prod.snd_mul]
        exact ⟨J.1.mul_mem_left _ hx.1, J.2.mul_mem_left _ hx.2⟩ }
  left_inv I := by
    ext r
    exact mem_ideal_iff_gray.symm
  right_inv J := by
    rcases J with ⟨J₁, J₂⟩
    ext x
    · change (grayRingEquiv (grayRingEquiv.symm (x, 0))).1 ∈ J₁ ∧
        (grayRingEquiv (grayRingEquiv.symm (x, 0))).2 ∈ J₂ ↔ x ∈ J₁
      simp [J₂.zero_mem]
    · change (grayRingEquiv (grayRingEquiv.symm (0, x))).1 ∈ J₁ ∧
        (grayRingEquiv (grayRingEquiv.symm (0, x))).2 ∈ J₂ ↔ x ∈ J₂
      simp [J₁.zero_mem]

/-- Every ideal of $\mathfrak{R}$ with component generators $e_1, e_2 \in \mathbb{Z}_4$ equals the
principal ideal generated by $\phi^{-1}(e_1, e_2)$. -/
theorem ideal_eq_span_of_fst_snd {I : Ideal Z4Omega} {e₁ e₂ : ZMod 4}
    (h₁ : fstIdeal I = Ideal.span {e₁}) (h₂ : sndIdeal I = Ideal.span {e₂}) :
    I = Ideal.span {grayRingEquiv.symm (e₁, e₂)} := by
  ext r
  rw [mem_ideal_iff_gray, h₁, h₂, Ideal.mem_span_singleton, Ideal.mem_span_singleton,
    Ideal.mem_span_singleton]
  constructor
  · rintro ⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩
    refine ⟨grayRingEquiv.symm (c₁, c₂), ?_⟩
    apply grayRingEquiv.injective
    rw [map_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
    ext
    · exact hc₁
    · exact hc₂
  · rintro ⟨c, rfl⟩
    rw [map_mul, RingEquiv.apply_symm_apply]
    exact ⟨⟨(grayRingEquiv c).1, rfl⟩, ⟨(grayRingEquiv c).2, rfl⟩⟩

/-- The ring $\mathfrak{R} = \mathbb{Z}_4 + \omega\mathbb{Z}_4$ is a principal ideal ring. -/
instance instIsPrincipalIdealRingZ4Omega : IsPrincipalIdealRing Z4Omega where
  principal I := by
    obtain ⟨e₁, h₁⟩ := ideal_zmod4_isPrincipal (fstIdeal I)
    obtain ⟨e₂, h₂⟩ := ideal_zmod4_isPrincipal (sndIdeal I)
    exact ⟨grayRingEquiv.symm (e₁, e₂), ideal_eq_span_of_fst_snd h₁ h₂⟩

/-- The ring $\mathfrak{R} = \mathbb{Z}_4 + \omega\mathbb{Z}_4$ has exactly $9$ ideals. -/
theorem card_ideal_z4Omega : Nat.card (Ideal Z4Omega) = 9 := by
  rw [Nat.card_congr idealZ4OmegaEquiv, Nat.card_prod, card_ideal_zmod4]

/-- The unique maximal ideal of $\mathbb{Z}_4$ is $\langle 2 \rangle$. -/
theorem isMaximal_ideal_zmod4_iff (I : Ideal (ZMod 4)) :
    I.IsMaximal ↔ I = Ideal.span {(2 : ZMod 4)} := by
  rcases ideal_zmod4_eq I with rfl | rfl | rfl
  · refine ⟨fun h ↦ ?_, fun h ↦ absurd h ideal_zmod4_bot_ne_span_two⟩
    exfalso
    have hlt : (⊥ : Ideal (ZMod 4)) < Ideal.span {(2 : ZMod 4)} :=
      lt_of_le_of_ne bot_le ideal_zmod4_bot_ne_span_two
    exact ideal_zmod4_span_two_ne_top (h.1.2 _ hlt)
  · refine ⟨fun _ ↦ rfl, fun _ ↦ ⟨⟨ideal_zmod4_span_two_ne_top, fun J hJ ↦ ?_⟩⟩⟩
    rcases ideal_zmod4_eq J with rfl | rfl | rfl
    · exact absurd hJ (not_lt_of_ge bot_le)
    · exact absurd hJ (lt_irrefl _)
    · rfl
  · exact ⟨fun h ↦ absurd rfl h.1.1, fun h ↦ absurd h.symm ideal_zmod4_span_two_ne_top⟩

private lemma idealZ4OmegaEquiv_le_iff {I J : Ideal Z4Omega} :
    I ≤ J ↔ fstIdeal I ≤ fstIdeal J ∧ sndIdeal I ≤ sndIdeal J := by
  constructor
  · intro h
    exact ⟨fun a ha ↦ h ha, fun b hb ↦ h hb⟩
  · rintro ⟨h1, h2⟩ r hr
    rw [mem_ideal_iff_gray] at hr ⊢
    exact ⟨h1 hr.1, h2 hr.2⟩

private lemma fstIdeal_span (r : Z4Omega) :
    fstIdeal (Ideal.span {r}) = Ideal.span {(grayRingEquiv r).1} := by
  ext a
  change grayRingEquiv.symm (a, 0) ∈ Ideal.span {r} ↔ _
  rw [Ideal.mem_span_singleton, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    have h1 := congrArg (fun x ↦ (grayRingEquiv x).1) hc
    simp only [RingEquiv.apply_symm_apply, map_mul, Prod.fst_mul] at h1
    exact ⟨(grayRingEquiv c).1, h1⟩
  · rintro ⟨c, rfl⟩
    refine ⟨grayRingEquiv.symm (c, 0), ?_⟩
    apply grayRingEquiv.injective
    rw [map_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
    ext
    · rfl
    · simp

private lemma sndIdeal_span (r : Z4Omega) :
    sndIdeal (Ideal.span {r}) = Ideal.span {(grayRingEquiv r).2} := by
  ext b
  change grayRingEquiv.symm (0, b) ∈ Ideal.span {r} ↔ _
  rw [Ideal.mem_span_singleton, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    have h2 := congrArg (fun x ↦ (grayRingEquiv x).2) hc
    simp only [RingEquiv.apply_symm_apply, map_mul, Prod.snd_mul] at h2
    exact ⟨(grayRingEquiv c).2, h2⟩
  · rintro ⟨c, rfl⟩
    refine ⟨grayRingEquiv.symm (0, c), ?_⟩
    apply grayRingEquiv.injective
    rw [map_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
    ext
    · simp
    · rfl

/-- Classification of the maximal ideals of $\mathfrak{R} = \mathbb{Z}_4 + \omega\mathbb{Z}_4$:
an ideal of $\mathfrak{R}$ is maximal if and only if it equals $\langle 1 + \omega \rangle$ or
$\langle 2 + \omega \rangle$. -/
theorem isMaximal_ideal_iff (I : Ideal Z4Omega) :
    I.IsMaximal ↔
      I = Ideal.span ({1 + ω} : Set Z4Omega) ∨ I = Ideal.span ({2 + ω} : Set Z4Omega) := by
  have h1w_fst : fstIdeal (Ideal.span ({1 + ω} : Set Z4Omega)) = ⊤ := by
    rw [fstIdeal_span]
    have : (grayRingEquiv (1 + ω)).1 = 1 := rfl
    rw [this, Ideal.span_singleton_one]
  have h1w_snd : sndIdeal (Ideal.span ({1 + ω} : Set Z4Omega)) =
      Ideal.span {(2 : ZMod 4)} := by
    rw [sndIdeal_span]
    rfl
  have h2w_fst : fstIdeal (Ideal.span ({2 + ω} : Set Z4Omega)) =
      Ideal.span {(2 : ZMod 4)} := by
    rw [fstIdeal_span]
    rfl
  have h2w_snd : sndIdeal (Ideal.span ({2 + ω} : Set Z4Omega)) = ⊤ := by
    rw [sndIdeal_span]
    have : (grayRingEquiv (2 + ω)).2 = 3 := rfl
    rw [this]
    refine Ideal.eq_top_iff_one _ |>.mpr ?_
    rw [Ideal.mem_span_singleton]
    exact ⟨3, rfl⟩
  have htop_fst : fstIdeal (⊤ : Ideal Z4Omega) = ⊤ := by
    rw [← Ideal.span_singleton_one, fstIdeal_span]
    exact Ideal.span_singleton_one
  have htop_snd : sndIdeal (⊤ : Ideal Z4Omega) = ⊤ := by
    rw [← Ideal.span_singleton_one, sndIdeal_span]
    exact Ideal.span_singleton_one
  have heq_iff : ∀ I₁ I₂ : Ideal Z4Omega,
      I₁ = I₂ ↔ fstIdeal I₁ = fstIdeal I₂ ∧ sndIdeal I₁ = sndIdeal I₂ := fun I₁ I₂ ↦ by
    rw [← idealZ4OmegaEquiv.apply_eq_iff_eq]
    exact Prod.ext_iff
  constructor
  · intro hmax
    rcases ideal_zmod4_eq (fstIdeal I) with h1 | h1 | h1 <;>
      rcases ideal_zmod4_eq (sndIdeal I) with h2 | h2 | h2
    · exfalso
      have hlt : I < Ideal.span ({2 + ω} : Set Z4Omega) := lt_of_le_of_ne
        (idealZ4OmegaEquiv_le_iff.mpr ⟨by rw [h1]; exact bot_le, by rw [h2]; exact bot_le⟩)
        (fun h ↦ ideal_zmod4_bot_ne_span_two (h1 ▸ (heq_iff _ _ |>.mp h).1 ▸ h2w_fst))
      have hJtop := hmax.1.2 _ hlt
      exact ideal_zmod4_span_two_ne_top (h2w_fst.symm.trans (hJtop ▸ htop_fst))
    · exfalso
      have hlt : I < Ideal.span ({1 + ω} : Set Z4Omega) := lt_of_le_of_ne
        (idealZ4OmegaEquiv_le_iff.mpr ⟨by rw [h1]; exact bot_le, by rw [h2, h1w_snd]⟩)
        (fun h ↦ ideal_zmod4_bot_ne_top (h1 ▸ (heq_iff _ _ |>.mp h).1 ▸ h1w_fst))
      have hJtop := hmax.1.2 _ hlt
      exact ideal_zmod4_span_two_ne_top (h1w_snd.symm.trans (hJtop ▸ htop_snd))
    · exfalso
      have hlt : I < Ideal.span ({2 + ω} : Set Z4Omega) := lt_of_le_of_ne
        (idealZ4OmegaEquiv_le_iff.mpr ⟨by rw [h1]; exact bot_le, by rw [h2, h2w_snd]⟩)
        (fun h ↦ ideal_zmod4_bot_ne_span_two (h1 ▸ (heq_iff _ _ |>.mp h).1 ▸ h2w_fst))
      have hJtop := hmax.1.2 _ hlt
      exact ideal_zmod4_span_two_ne_top (h2w_fst.symm.trans (hJtop ▸ htop_fst))
    · exfalso
      have hlt : I < Ideal.span ({2 + ω} : Set Z4Omega) := lt_of_le_of_ne
        (idealZ4OmegaEquiv_le_iff.mpr ⟨by rw [h1, h2w_fst], by rw [h2]; exact bot_le⟩)
        (fun h ↦ ideal_zmod4_bot_ne_top (h2 ▸ (heq_iff _ _ |>.mp h).2 ▸ h2w_snd))
      have hJtop := hmax.1.2 _ hlt
      exact ideal_zmod4_span_two_ne_top (h2w_fst.symm.trans (hJtop ▸ htop_fst))
    · exfalso
      have hlt : I < Ideal.span ({1 + ω} : Set Z4Omega) := lt_of_le_of_ne
        (idealZ4OmegaEquiv_le_iff.mpr ⟨by rw [h1w_fst]; exact le_top, by rw [h2, h1w_snd]⟩)
        (fun h ↦ ideal_zmod4_span_two_ne_top (h1 ▸ (heq_iff _ _ |>.mp h).1 ▸ h1w_fst))
      have hJtop := hmax.1.2 _ hlt
      exact ideal_zmod4_span_two_ne_top (h1w_snd.symm.trans (hJtop ▸ htop_snd))
    · right
      exact (heq_iff _ _).mpr ⟨h1.trans h2w_fst.symm, h2.trans h2w_snd.symm⟩
    · exfalso
      have hlt : I < Ideal.span ({1 + ω} : Set Z4Omega) := lt_of_le_of_ne
        (idealZ4OmegaEquiv_le_iff.mpr ⟨by rw [h1, h1w_fst], by rw [h2]; exact bot_le⟩)
        (fun h ↦ ideal_zmod4_bot_ne_span_two (h2 ▸ (heq_iff _ _ |>.mp h).2 ▸ h1w_snd))
      have hJtop := hmax.1.2 _ hlt
      exact ideal_zmod4_span_two_ne_top (h1w_snd.symm.trans (hJtop ▸ htop_snd))
    · left
      exact (heq_iff _ _).mpr ⟨h1.trans h1w_fst.symm, h2.trans h1w_snd.symm⟩
    · exfalso
      exact hmax.1.1 ((heq_iff I ⊤).mpr ⟨h1.trans htop_fst.symm, h2.trans htop_snd.symm⟩)
  · rintro (rfl | rfl)
    · refine ⟨⟨fun h ↦ ideal_zmod4_span_two_ne_top (h1w_snd.symm.trans (h ▸ htop_snd)),
        fun J hJ ↦ ?_⟩⟩
      have hle := idealZ4OmegaEquiv_le_iff.mp hJ.le
      rw [h1w_fst, h1w_snd] at hle
      have hJ_fst : fstIdeal J = ⊤ := top_unique hle.1
      rcases ideal_zmod4_eq (sndIdeal J) with h2 | h2 | h2
      · exfalso
        have : (2 : ZMod 4) ∈ (⊥ : Ideal (ZMod 4)) :=
          h2 ▸ hle.2 (Ideal.subset_span (Set.mem_singleton 2))
        rw [Submodule.mem_bot] at this
        revert this; decide
      · exfalso
        exact hJ.ne ((heq_iff _ J).mpr ⟨h1w_fst.trans hJ_fst.symm, h1w_snd.trans h2.symm⟩)
      · exact (heq_iff J ⊤).mpr ⟨hJ_fst.trans htop_fst.symm, h2.trans htop_snd.symm⟩
    · refine ⟨⟨fun h ↦ ideal_zmod4_span_two_ne_top (h2w_fst.symm.trans (h ▸ htop_fst)),
        fun J hJ ↦ ?_⟩⟩
      have hle := idealZ4OmegaEquiv_le_iff.mp hJ.le
      rw [h2w_fst, h2w_snd] at hle
      have hJ_snd : sndIdeal J = ⊤ := top_unique hle.2
      rcases ideal_zmod4_eq (fstIdeal J) with h1 | h1 | h1
      · exfalso
        have : (2 : ZMod 4) ∈ (⊥ : Ideal (ZMod 4)) :=
          h1 ▸ hle.1 (Ideal.subset_span (Set.mem_singleton 2))
        rw [Submodule.mem_bot] at this
        revert this; decide
      · exfalso
        exact hJ.ne ((heq_iff _ J).mpr ⟨h2w_fst.trans h1.symm, h2w_snd.trans hJ_snd.symm⟩)
      · exact (heq_iff J ⊤).mpr ⟨h1.trans htop_fst.symm, hJ_snd.trans htop_snd.symm⟩

/-- The principal ideal $\langle 1 + \omega \rangle$ of $\mathfrak{R}$ is maximal. -/
theorem isMaximal_span_one_add_omega :
    (Ideal.span ({1 + ω} : Set Z4Omega)).IsMaximal :=
  (isMaximal_ideal_iff _).mpr (Or.inl rfl)

/-- The principal ideal $\langle 2 + \omega \rangle$ of $\mathfrak{R}$ is maximal. -/
theorem isMaximal_span_two_add_omega :
    (Ideal.span ({2 + ω} : Set Z4Omega)).IsMaximal :=
  (isMaximal_ideal_iff _).mpr (Or.inr rfl)

/-! ### 3. Lee weight, Lee distance, and componentwise Gray map
$\Phi : \mathfrak{R}^n \to \mathbb{Z}_4^{2n}$ -/

/-- The Lee weight $w_L$ on $\mathbb{Z}_4$, assigning $0 \mapsto 0$, $1 \mapsto 1$, $2 \mapsto 2$,
and $3 \mapsto 1$. -/
def leeWeightZ4 (x : ZMod 4) : ℕ :=
  match x.val with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | _ => 1

@[simp, grind =] theorem leeWeightZ4_zero : leeWeightZ4 0 = 0 := rfl
@[simp, grind =] theorem leeWeightZ4_one : leeWeightZ4 1 = 1 := rfl
@[simp, grind =] theorem leeWeightZ4_two : leeWeightZ4 2 = 2 := rfl
@[simp, grind =] theorem leeWeightZ4_three : leeWeightZ4 3 = 1 := rfl

@[simp, grind =]
theorem leeWeightZ4_neg (x : ZMod 4) : leeWeightZ4 (-x) = leeWeightZ4 x := by
  fin_cases x <;> rfl

@[simp, grind =]
theorem leeWeightZ4_eq_zero_iff {x : ZMod 4} : leeWeightZ4 x = 0 ↔ x = 0 := by
  revert x; decide

/-- The Lee weight on $\mathbb{Z}_4^m$, defined as the sum of the component Lee weights. -/
def leeWeightZ4Vec {m : ℕ} (v : Fin m → ZMod 4) : ℕ :=
  ∑ i : Fin m, leeWeightZ4 (v i)

@[simp, grind =]
theorem leeWeightZ4Vec_zero (m : ℕ) : leeWeightZ4Vec (0 : Fin m → ZMod 4) = 0 := by
  simp [leeWeightZ4Vec]

/-- The Lee distance on $\mathbb{Z}_4^m$, defined as the Lee weight of the difference. -/
def leeDistZ4Vec {m : ℕ} (u v : Fin m → ZMod 4) : ℕ :=
  leeWeightZ4Vec (u - v)

@[simp, grind =]
theorem leeDistZ4Vec_self {m : ℕ} (v : Fin m → ZMod 4) : leeDistZ4Vec v v = 0 := by
  simp [leeDistZ4Vec]

theorem leeDistZ4Vec_comm {m : ℕ} (u v : Fin m → ZMod 4) :
    leeDistZ4Vec u v = leeDistZ4Vec v u := by
  simp only [leeDistZ4Vec, leeWeightZ4Vec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.sub_apply, Pi.sub_apply, ← neg_sub (v i) (u i), leeWeightZ4_neg]

/-- The Lee weight of an element $a + \omega b \in \mathfrak{R}$, defined as the Lee weight of its
Gray image $\phi(a + \omega b) = (a, a + b)$ over $\mathbb{Z}_4 \times \mathbb{Z}_4$. -/
def leeWeightR (r : Z4Omega) : ℕ :=
  leeWeightZ4 (grayMap r).1 + leeWeightZ4 (grayMap r).2

theorem leeWeightR_def (r : Z4Omega) :
    leeWeightR r = leeWeightZ4 r.a + leeWeightZ4 (r.a + r.b) := rfl

@[simp, grind =]
theorem leeWeightR_zero : leeWeightR 0 = 0 := rfl

@[simp, grind =]
theorem leeWeightR_neg (r : Z4Omega) : leeWeightR (-r) = leeWeightR r := by
  simp only [leeWeightR_def, neg_a, neg_b, ← neg_add, leeWeightZ4_neg]

/-- The Lee weight on $\mathfrak{R}^n$, obtained by summing `leeWeightR` componentwise. -/
def leeWeightRVec {n : ℕ} (c : Fin n → Z4Omega) : ℕ :=
  ∑ i : Fin n, leeWeightR (c i)

@[simp, grind =]
theorem leeWeightRVec_zero (n : ℕ) : leeWeightRVec (0 : Fin n → Z4Omega) = 0 := by
  simp [leeWeightRVec]

/-- The Lee distance on $\mathfrak{R}^n$, defined as the Lee weight of the difference. -/
def leeDistRVec {n : ℕ} (c₁ c₂ : Fin n → Z4Omega) : ℕ :=
  leeWeightRVec (c₁ - c₂)

@[simp, grind =]
theorem leeDistRVec_self {n : ℕ} (c : Fin n → Z4Omega) : leeDistRVec c c = 0 := by
  simp [leeDistRVec]

theorem leeDistRVec_comm {n : ℕ} (c₁ c₂ : Fin n → Z4Omega) :
    leeDistRVec c₁ c₂ = leeDistRVec c₂ c₁ := by
  simp only [leeDistRVec, leeWeightRVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.sub_apply, Pi.sub_apply, ← neg_sub (c₂ i) (c₁ i), leeWeightR_neg]

/-- The componentwise Gray map $\Phi : \mathfrak{R}^n \simeq_{\mathbb{Z}_4} \mathbb{Z}_4^{2n}$
sending $(c_0, c_1, \dots, c_{n-1})$ with $c_i = a_i + \omega b_i$ to
$(a_0, a_0 + b_0, a_1, a_1 + b_1, \dots, a_{n-1}, a_{n-1} + b_{n-1})$. -/
def grayMapVec (n : ℕ) : (Fin n → Z4Omega) ≃ₗ[ZMod 4] (Fin (2 * n) → ZMod 4) where
  toFun c j :=
    let i : Fin n := ⟨j.1 / 2, Nat.div_lt_of_lt_mul j.2⟩
    if j.1 % 2 = 0 then (c i).a else (c i).a + (c i).b
  invFun v i :=
    let j0 : Fin (2 * n) := ⟨2 * i.1, by omega⟩
    let j1 : Fin (2 * n) := ⟨2 * i.1 + 1, by omega⟩
    ⟨v j0, v j1 - v j0⟩
  map_add' c₁ c₂ := by
    ext j
    simp only [Pi.add_apply]
    split_ifs <;> simp; ring
  map_smul' s c := by
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp; ring
  left_inv c := by
    ext i
    · simp only [Nat.mul_div_right _ (by decide : 0 < 2), Nat.mul_mod_right, ↓reduceIte]
    · have hdiv : (2 * i.1 + 1) / 2 = i.1 := by omega
      have hmod : (2 * i.1 + 1) % 2 = 1 := by omega
      simp [hdiv, hmod]
  right_inv v := by
    ext j
    dsimp only
    split_ifs with h
    · congr 1
      ext
      dsimp
      omega
    · simp only [add_sub_cancel]
      congr 1
      ext
      dsimp
      omega

/-- Evaluation of $\Phi(c)$ at the even coordinate $2i$ equals $a_i$. -/
@[simp, grind =]
theorem grayMapVec_even {n : ℕ} (c : Fin n → Z4Omega) (i : Fin n) :
    grayMapVec n c ⟨2 * i.1, by omega⟩ = (c i).a := by
  simp [grayMapVec, Nat.mul_div_right _ (by decide : 0 < 2)]

/-- Evaluation of $\Phi(c)$ at the odd coordinate $2i + 1$ equals $a_i + b_i$. -/
@[simp, grind =]
theorem grayMapVec_odd {n : ℕ} (c : Fin n → Z4Omega) (i : Fin n) :
    grayMapVec n c ⟨2 * i.1 + 1, by omega⟩ = (c i).a + (c i).b := by
  have hdiv : (2 * i.1 + 1) / 2 = i.1 := by omega
  have hmod : (2 * i.1 + 1) % 2 = 1 := by omega
  simp [grayMapVec, hdiv, hmod]

/-- Index equivalence `Fin n × Fin 2 ≃ Fin (2 * n)` used to decompose sums over `Fin (2 * n)` into
coordinate pairs `(2 * i, 2 * i + 1)`. -/
private def finPairTwoEquiv (n : ℕ) : Fin n × Fin 2 ≃ Fin (2 * n) where
  toFun p := ⟨2 * p.1.1 + p.2.1, by have := p.1.2; have := p.2.2; omega⟩
  invFun j := (⟨j.1 / 2, Nat.div_lt_of_lt_mul j.2⟩, ⟨j.1 % 2, Nat.mod_lt _ (by decide)⟩)
  left_inv p := by
    rcases p with ⟨i, b⟩
    ext
    · dsimp
      omega
    · dsimp
      omega
  right_inv j := by
    ext
    dsimp
    omega

/-- The componentwise Gray map $\Phi : \mathfrak{R}^n \to \mathbb{Z}_4^{2n}$ preserves Lee weight:
$w_L(\Phi(c)) = w_L(c)$. -/
@[simp, grind =]
theorem leeWeightZ4Vec_grayMapVec {n : ℕ} (c : Fin n → Z4Omega) :
    leeWeightZ4Vec (grayMapVec n c) = leeWeightRVec c := by
  unfold leeWeightZ4Vec leeWeightRVec
  rw [← Equiv.sum_comp (finPairTwoEquiv n), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_two]
  change leeWeightZ4 (grayMapVec n c ⟨2 * i.1 + 0, by omega⟩) +
      leeWeightZ4 (grayMapVec n c ⟨2 * i.1 + 1, by omega⟩) = leeWeightR (c i)
  simp only [add_zero, grayMapVec_even, grayMapVec_odd, leeWeightR_def]

/-- The componentwise Gray map $\Phi : \mathfrak{R}^n \to \mathbb{Z}_4^{2n}$ is a Lee-distance
isometry: $d_L(\Phi(c_1), \Phi(c_2)) = d_L(c_1, c_2)$. -/
@[simp, grind =]
theorem leeDistZ4Vec_grayMapVec {n : ℕ} (c₁ c₂ : Fin n → Z4Omega) :
    leeDistZ4Vec (grayMapVec n c₁) (grayMapVec n c₂) = leeDistRVec c₁ c₂ := by
  rw [leeDistZ4Vec, ← map_sub, leeWeightZ4Vec_grayMapVec, leeDistRVec]

/-! ### 4. Automorphism $\text{\textbaro}$, $\text{\textbaro}$-derivation $\mathfrak{d}$, and
skew polynomial ring $\mathfrak{R}[x; \text{\textbaro}, \mathfrak{d}]$ -/

/-- The order-$2$ $\mathbb{Z}_4$-algebra automorphism
$\text{\textbaro} : \mathfrak{R} \to \mathfrak{R}$ defined in Equation `\label{theta}` by
$\text{\textbaro}(a + \omega b) = a + (1 + 3\omega)b = (a + b) + 3\omega b$. -/
def thetaAlgHom : Z4Omega →ₐ[ZMod 4] Z4Omega where
  toFun r := ⟨r.a + r.b, 3 * r.b⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' x y := by ext <;> simp <;> ring
  map_mul' x y := by
    ext
    · simp; ring
    · simp only [mul_b]
      calc
        3 * (x.a * y.b + x.b * y.a + x.b * y.b) =
            (x.a + x.b) * (3 * y.b) + 3 * x.b * (y.a + y.b) +
              3 * x.b * (3 * y.b) - 12 * (x.b * y.b) := by ring
        _ = (x.a + x.b) * (3 * y.b) + 3 * x.b * (y.a + y.b) + 3 * x.b * (3 * y.b) := by
          have h12 : (12 : ZMod 4) = 0 := rfl
          rw [h12, zero_mul, sub_zero]
  commutes' c := by ext <;> simp

@[simp, grind =]
theorem thetaAlgHom_a (r : Z4Omega) : (thetaAlgHom r).a = r.a + r.b := rfl

@[simp, grind =]
theorem thetaAlgHom_b (r : Z4Omega) : (thetaAlgHom r).b = 3 * r.b := rfl

/-- Explicit formula $\text{\textbaro}(a + \omega b) = a + (1 + 3\omega)b$ from
Equation `\label{theta}`. -/
theorem thetaAlgHom_eq_add_one_add_three_omega (r : Z4Omega) :
    thetaAlgHom r = ofZ4 r.a + (1 + 3 * ω) * ofZ4 r.b := by
  ext <;> simp [ω]

/-- Under the Gray map $\phi(a + \omega b) = (a, a + b)$, the automorphism $\text{\textbaro}$ swaps
the two $\mathbb{Z}_4$-components: $\phi(\text{\textbaro}(r)) = (\phi(r)_2, \phi(r)_1)$. -/
theorem grayMap_thetaAlgHom (r : Z4Omega) :
    grayMap (thetaAlgHom r) = ((grayMap r).2, (grayMap r).1) := by
  ext
  · rfl
  · simp only [grayMap_apply, thetaAlgHom_a, thetaAlgHom_b]
    calc
      r.a + r.b + 3 * r.b = r.a + 4 * r.b := by ring
      _ = r.a := by
        have h4 : (4 : ZMod 4) = 0 := rfl
        rw [h4, zero_mul, add_zero]

/-- The automorphism $\text{\textbaro}$ is an involution:
$\text{\textbaro}(\text{\textbaro}(r)) = r$ for all $r \in \mathfrak{R}$. -/
@[simp, grind =]
theorem thetaAlgHom_apply_thetaAlgHom (r : Z4Omega) :
    thetaAlgHom (thetaAlgHom r) = r := by
  apply grayRingEquiv.injective
  change grayMap (thetaAlgHom (thetaAlgHom r)) = grayMap r
  rw [grayMap_thetaAlgHom, grayMap_thetaAlgHom, Prod.mk.eta]

/-- `thetaAlgHom` is involutive. -/
theorem thetaAlgHom_involutive : Function.Involutive thetaAlgHom :=
  thetaAlgHom_apply_thetaAlgHom

/-- `thetaAlgHom` is bijective. -/
theorem thetaAlgHom_bijective : Function.Bijective thetaAlgHom :=
  thetaAlgHom_involutive.bijective

/-- The automorphism $\text{\textbaro}$ is nontrivial ($\text{\textbaro} \neq \mathrm{id}$), so it
has exact multiplicative order $2$. -/
theorem thetaAlgHom_ne_id : thetaAlgHom ≠ AlgHom.id (ZMod 4) Z4Omega := by
  intro h
  have hw := congrArg (fun f : Z4Omega →ₐ[ZMod 4] Z4Omega ↦ (f ω).a) h
  revert hw; decide

/-- The order-$2$ $\mathbb{Z}_4$-algebra equivalence
$\text{\textbaro} : \mathfrak{R} \simeq_{\mathbb{Z}_4} \mathfrak{R}$. -/
def thetaAlgEquiv : Z4Omega ≃ₐ[ZMod 4] Z4Omega :=
  AlgEquiv.ofAlgHom thetaAlgHom thetaAlgHom
    (AlgHom.ext thetaAlgHom_apply_thetaAlgHom)
    (AlgHom.ext thetaAlgHom_apply_thetaAlgHom)

@[simp, grind =]
theorem thetaAlgEquiv_apply (r : Z4Omega) : thetaAlgEquiv r = thetaAlgHom r := rfl

@[simp, grind =]
theorem thetaAlgEquiv_symm : thetaAlgEquiv.symm = thetaAlgEquiv := rfl

@[simp, grind =]
theorem thetaAlgHom_omega : thetaAlgHom ω = 1 + 3 * ω := by
  ext <;> decide

@[simp, grind =]
theorem thetaAlgHom_ofZ4 (a : ZMod 4) : thetaAlgHom (ofZ4 a) = ofZ4 a := by
  ext <;> simp

/-- Predicate $\text{\textbaro}(\alpha) + \alpha = 0$ governing the derivation scalar
$\alpha \in \mathfrak{R}$ in Equation (2) (line 124). -/
def IsValidAlpha (α : Z4Omega) : Prop :=
  thetaAlgHom α + α = 0

instance instDecidableIsValidAlpha (α : Z4Omega) : Decidable (IsValidAlpha α) :=
  inferInstanceAs (Decidable (thetaAlgHom α + α = 0))

@[simp, grind =]
theorem isValidAlpha_iff {α : Z4Omega} :
    IsValidAlpha α ↔ thetaAlgHom α + α = 0 := Iff.rfl

theorem IsValidAlpha.theta_eq_neg {α : Z4Omega} (hα : IsValidAlpha α) :
    thetaAlgHom α = -α :=
  eq_neg_of_add_eq_zero_left hα

/-- Classification of all valid derivation scalars $\alpha \in \mathfrak{R}$ satisfying
$\text{\textbaro}(\alpha) + \alpha = 0$: $\alpha \in \{0, 2, 1 + 2\omega, 3 + 2\omega\}$. -/
theorem isValidAlpha_iff_eq (α : Z4Omega) :
    IsValidAlpha α ↔ α = 0 ∨ α = 2 ∨ α = 1 + 2 * ω ∨ α = 3 + 2 * ω := by
  revert α; decide

/-- Classification of the nonzero derivation scalars $\alpha \in \mathfrak{R}$ satisfying
$\text{\textbaro}(\alpha) + \alpha = 0$ (Section 2, line 125):
the nonzero values of $\alpha$ are $2$, $1 + 2\omega$, and $3 + 2\omega$. -/
theorem isValidAlpha_and_ne_zero_iff (α : Z4Omega) :
    IsValidAlpha α ∧ α ≠ 0 ↔ α = 2 ∨ α = 1 + 2 * ω ∨ α = 3 + 2 * ω := by
  revert α; decide

theorem isValidAlpha_zero : IsValidAlpha 0 := by decide
theorem isValidAlpha_two : IsValidAlpha 2 := by decide
theorem isValidAlpha_one_add_two_omega : IsValidAlpha (1 + 2 * ω) := by decide
theorem isValidAlpha_three_add_two_omega : IsValidAlpha (3 + 2 * ω) := by decide

/-- The $\text{\textbaro}$-derivation $\mathfrak{d}_\alpha : \mathfrak{R} \to \mathfrak{R}$ defined
in Equation (2) (line 122) by $\mathfrak{d}(r) = \alpha(\text{\textbaro}(r) - r)$ for any
$\alpha \in \mathfrak{R}$ satisfying $\text{\textbaro}(\alpha) + \alpha = 0$. -/
def skewDeriv (α : Z4Omega) (_hα : IsValidAlpha α) :
    TauCeti.SigmaDerivation thetaAlgHom where
  toFun r := α * (thetaAlgHom r - r)
  map_add' x y := by
    rw [map_add]
    ring
  map_smul' c x := by
    rw [map_smul, RingHom.id_apply, ← smul_sub, mul_smul_comm]
  leibniz' x y := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul]
    ring
  map_one' := by simp

theorem skewDeriv_apply (α : Z4Omega) (hα : IsValidAlpha α) (r : Z4Omega) :
    skewDeriv α hα r = α * (thetaAlgHom r - r) := rfl

/-- Explicit coordinate formula $\mathfrak{d}(a + \omega b) = \alpha(1 + 2\omega)b$ from
Equation (2) (line 122). -/
theorem skewDeriv_eq_mul_one_add_two_omega (α : Z4Omega) (hα : IsValidAlpha α) (r : Z4Omega) :
    skewDeriv α hα r = α * (1 + 2 * ω) * ofZ4 r.b := by
  rw [skewDeriv_apply]
  have hsub : thetaAlgHom r - r = (1 + 2 * ω) * ofZ4 r.b := by
    ext
    · simp
    · simp only [sub_b, thetaAlgHom_b, mul_b, add_a, one_a, mul_a, omega_a, mul_zero,
        add_zero, ofZ4_b, add_b, one_b, omega_b, mul_one, zero_add, ofZ4_a, ofNat_a, ofNat_b]
      ring
  rw [hsub, mul_assoc]

/-- The $\text{\textbaro}$-derivation $\mathfrak{d}$ vanishes on
$\mathbb{Z}_4 \subseteq \mathfrak{R}$. -/
@[simp, grind =]
theorem skewDeriv_ofZ4 (α : Z4Omega) (hα : IsValidAlpha α) (a : ZMod 4) :
    skewDeriv α hα (ofZ4 a) = 0 := by
  rw [skewDeriv_eq_mul_one_add_two_omega, ofZ4_b, map_zero, mul_zero]

/-- On $\omega$, the $\text{\textbaro}$-derivation evaluates to
$\mathfrak{d}(\omega) = \alpha(1 + 2\omega)$. -/
@[simp, grind =]
theorem skewDeriv_omega (α : Z4Omega) (hα : IsValidAlpha α) :
    skewDeriv α hα ω = α * (1 + 2 * ω) := by
  rw [skewDeriv_eq_mul_one_add_two_omega, omega_b, map_one, mul_one]

/-- For every valid $\alpha \in \mathfrak{R}$, $\mathfrak{d}(\omega)$ has $\omega$-coordinate $0$
(i.e. $\mathfrak{d}(\omega) \in \mathbb{Z}_4 \subseteq \mathfrak{R}$). -/
theorem skewDeriv_omega_b (α : Z4Omega) (hα : IsValidAlpha α) :
    (skewDeriv α hα ω).b = 0 := by
  have h0 : (thetaAlgHom α + α).a = 0 := by rw [isValidAlpha_iff.mp hα]; rfl
  simp only [thetaAlgHom_a, add_a] at h0
  rw [skewDeriv_omega]
  simp only [mul_b, add_a, one_a, mul_a, ofNat_a, omega_a, mul_zero, add_zero, add_b, one_b,
    ofNat_b, omega_b, mul_one, zero_add]
  calc
    α.a * 2 + α.b + α.b * 2 = (α.a + α.b + α.a) + 2 * α.b := by ring
    _ = 0 + 2 * α.b := by rw [h0]
    _ = 2 * (α.a + α.b + α.a) - 4 * α.a := by ring
    _ = 0 := by
      have h4 : (4 : ZMod 4) = 0 := rfl
      rw [h0, h4]
      ring

/-- For every valid $\alpha$ and every $r \in \mathfrak{R}$, $\mathfrak{d}(r)$ is fixed by
$\text{\textbaro}$: $\text{\textbaro}(\mathfrak{d}(r)) = \mathfrak{d}(r)$. -/
@[simp, grind =]
theorem thetaAlgHom_skewDeriv (α : Z4Omega) (hα : IsValidAlpha α) (r : Z4Omega) :
    thetaAlgHom (skewDeriv α hα r) = skewDeriv α hα r := by
  rw [skewDeriv_apply, map_mul, map_sub, thetaAlgHom_apply_thetaAlgHom, hα.theta_eq_neg]
  ring

/-- For every valid $\alpha$ and every $r \in \mathfrak{R}$,
$\mathfrak{d}(\text{\textbaro}(r)) = -\mathfrak{d}(r)$. -/
@[simp, grind =]
theorem skewDeriv_thetaAlgHom (α : Z4Omega) (hα : IsValidAlpha α) (r : Z4Omega) :
    skewDeriv α hα (thetaAlgHom r) = -skewDeriv α hα r := by
  rw [skewDeriv_apply, skewDeriv_apply, thetaAlgHom_apply_thetaAlgHom]
  ring

/-- **Lemma 1(1)** (`\label{tdcom}`, base case $n = 2$): $\mathfrak{d}(\mathfrak{d}(r)) = 0$ for
all $r \in \mathfrak{R}$. -/
@[simp, grind =]
theorem skewDeriv_apply_skewDeriv (α : Z4Omega) (hα : IsValidAlpha α) (r : Z4Omega) :
    skewDeriv α hα (skewDeriv α hα r) = 0 := by
  rw [skewDeriv_apply (r := skewDeriv α hα r), thetaAlgHom_skewDeriv, sub_self, mul_zero]

/-- **Lemma 1(1)** (`\label{tdcom}`, line 131): $\mathfrak{d}^n(\mathfrak{r}) = 0$ for all $n > 1$
and all $\mathfrak{r} \in \mathfrak{R}$. -/
theorem skewDeriv_iterate_eq_zero_of_one_lt (α : Z4Omega) (hα : IsValidAlpha α) {n : ℕ}
    (hn : 1 < n) (r : Z4Omega) :
    (skewDeriv α hα : Z4Omega → Z4Omega)^[n] r = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [Nat.add_comm k 2, Function.iterate_add_apply, Function.iterate_succ_apply,
    Function.iterate_one, skewDeriv_apply_skewDeriv]

/-- **Lemma 1(2)** (`\label{tdcom}`, line 132):
$\mathfrak{d}(\text{\textbaro}(\mathfrak{r})) + \text{\textbaro}(\mathfrak{d}(\mathfrak{r})) = 0$
for all $\mathfrak{r} \in \mathfrak{R}$. -/
theorem skewDeriv_theta_add_theta_skewDeriv (α : Z4Omega) (hα : IsValidAlpha α) (r : Z4Omega) :
    skewDeriv α hα (thetaAlgHom r) + thetaAlgHom (skewDeriv α hα r) = 0 := by
  rw [skewDeriv_thetaAlgHom, thetaAlgHom_skewDeriv, neg_add_cancel]

/-- The skew polynomial ring $\mathfrak{R}[x; \text{\textbaro}, \mathfrak{d}]$ associated to the
automorphism $\text{\textbaro}$ and $\text{\textbaro}$-derivation $\mathfrak{d}_\alpha$, modeled as
`TauCeti.OreExtension thetaAlgHom (skewDeriv α hα)`. -/
abbrev SkewPoly (α : Z4Omega) (hα : IsValidAlpha α) :=
  TauCeti.OreExtension thetaAlgHom (skewDeriv α hα)

section SkewPolyLemmas

variable {α : Z4Omega} {hα : IsValidAlpha α}

/-- **Lemma 2 (Particular case / Eq. `\label{$x^2r$}`)** (lines 143 & 147):
$x^2 \mathfrak{r} = \mathfrak{r} x^2$ for all $\mathfrak{r} \in \mathfrak{R}$ in
$\mathfrak{R}[x; \text{\textbaro}, \mathfrak{d}]$. -/
@[simp, grind =]
theorem X_sq_mul_C (r : Z4Omega) :
    (OreExtension.X : SkewPoly α hα) ^ 2 * OreExtension.C r =
      OreExtension.C r * (OreExtension.X : SkewPoly α hα) ^ 2 := by
  rw [sq, mul_assoc, OreExtension.X_mul_C, mul_add, ← mul_assoc, OreExtension.X_mul_C,
    OreExtension.X_mul_C]
  simp only [thetaAlgHom_apply_thetaAlgHom, skewDeriv_apply_skewDeriv, map_zero, add_zero]
  rw [add_mul, add_assoc, ← add_mul, ← map_add OreExtension.C,
    skewDeriv_theta_add_theta_skewDeriv, map_zero, zero_mul, add_zero, mul_assoc, ← sq]

/-- **Lemma 2 (Even case)** (`\label{Gen:xnr}`, line 140):
if $n$ is even, then $x^n \mathfrak{r} = \mathfrak{r} x^n$ in
$\mathfrak{R}[x; \text{\textbaro}, \mathfrak{d}]$. -/
theorem X_pow_mul_C_of_even {n : ℕ} (hn : Even n) (r : Z4Omega) :
    (OreExtension.X : SkewPoly α hα) ^ n * OreExtension.C r =
      OreExtension.C r * (OreExtension.X : SkewPoly α hα) ^ n := by
  rcases hn with ⟨k, rfl⟩
  rw [← two_mul, pow_mul]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, ih, ← mul_assoc, X_sq_mul_C, mul_assoc]

/-- **Lemma 2 (Odd case)** (`\label{Gen:xnr}`, line 141):
if $n$ is odd, then
$x^n \mathfrak{r} = (\text{\textbaro}(\mathfrak{r}) x + \mathfrak{d}(\mathfrak{r})) x^{n-1}$
in $\mathfrak{R}[x; \text{\textbaro}, \mathfrak{d}]$. -/
theorem X_pow_mul_C_of_odd {n : ℕ} (hn : Odd n) (r : Z4Omega) :
    (OreExtension.X : SkewPoly α hα) ^ n * OreExtension.C r =
      (OreExtension.C (thetaAlgHom r) * OreExtension.X +
        OreExtension.C (skewDeriv α hα r)) * (OreExtension.X : SkewPoly α hα) ^ (n - 1) := by
  rcases hn with ⟨k, rfl⟩
  have hsub : 2 * k + 1 - 1 = 2 * k := Nat.add_sub_cancel _ 1
  have heven : Even (2 * k) := even_two_mul k
  rw [hsub, pow_succ', mul_assoc, X_pow_mul_C_of_even heven, ← mul_assoc, OreExtension.X_mul_C]

/-- **Lemma 2** (`\label{Gen:xnr}`, lines 137–144): combined piecewise power-commutation rule
for $x^n \mathfrak{r}$ in $\mathfrak{R}[x; \text{\textbaro}, \mathfrak{d}]$. -/
theorem X_pow_mul_C_ite (n : ℕ) (r : Z4Omega) :
    (OreExtension.X : SkewPoly α hα) ^ n * OreExtension.C r =
      if Even n then
        OreExtension.C r * (OreExtension.X : SkewPoly α hα) ^ n
      else
        (OreExtension.C (thetaAlgHom r) * OreExtension.X +
          OreExtension.C (skewDeriv α hα r)) * (OreExtension.X : SkewPoly α hα) ^ (n - 1) := by
  split_ifs with hn
  · exact X_pow_mul_C_of_even hn r
  · exact X_pow_mul_C_of_odd (Nat.not_even_iff_odd.mp hn) r

/-- Every scalar polynomial in $\mathbb{Z}_4 \subseteq \mathfrak{R}$ commutes with $x^n$ in
$\mathfrak{R}[x; \text{\textbaro}, \mathfrak{d}]$. -/
theorem X_pow_mul_C_ofZ4 (n : ℕ) (a : ZMod 4) :
    (OreExtension.X : SkewPoly α hα) ^ n * OreExtension.C (ofZ4 a) =
      OreExtension.C (ofZ4 a) * (OreExtension.X : SkewPoly α hα) ^ n := by
  rw [X_pow_mul_C_ite]
  split_ifs with hn
  · rfl
  · have hodd : Odd n := Nat.not_even_iff_odd.mp hn
    obtain ⟨k, rfl⟩ := hodd
    rw [thetaAlgHom_ofZ4, skewDeriv_ofZ4, map_zero, add_zero, Nat.add_sub_cancel, mul_assoc,
      ← pow_succ']

/-- **Theorem 1** (`\label{divalgo}`, lines 158–162): right division algorithm in
$\mathfrak{R}[x; \text{\textbaro}, \mathfrak{d}]$. For any polynomial $\mathfrak{f}(x)$ and any
polynomial $\mathfrak{h}(x)$ having unit leading coefficient over $\mathfrak{R}$, there exist
$\mathfrak{q}(x)$ and $\mathfrak{r}(x)$ over $\mathfrak{R}$ satisfying
$\mathfrak{f}(x) = \mathfrak{q}(x)\mathfrak{h}(x) + \mathfrak{r}(x)$ with
$\mathfrak{r}(x) = 0$ or $\deg \mathfrak{r}(x) < \deg \mathfrak{h}(x)$. -/
theorem right_division_algorithm (f : SkewPoly α hα) {h : SkewPoly α hα}
    (hh : IsUnit h.leadingCoeff) :
    ∃ q r : SkewPoly α hα, f = q * h + r ∧ (r = 0 ∨ r.natDegree < h.natDegree) :=
  OreExtension.exists_div_mod_of_isUnit_leadingCoeff hh f

/-- Existence and uniqueness of the quotient and remainder in the right division algorithm
(`Theorem 1`, `\label{divalgo}`). -/
theorem existsUnique_right_div_mod (f : SkewPoly α hα) {h : SkewPoly α hα}
    (hh : IsUnit h.leadingCoeff) :
    ∃! qr : SkewPoly α hα × SkewPoly α hα,
      f = qr.1 * h + qr.2 ∧ (qr.2 = 0 ∨ qr.2.natDegree < h.natDegree) :=
  OreExtension.existsUnique_div_mod_of_isUnit_leadingCoeff hh f

end SkewPolyLemmas

end Z4Omega

end Papers.arxiv_2412_10212
