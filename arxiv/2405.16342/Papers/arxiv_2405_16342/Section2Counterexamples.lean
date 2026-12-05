module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jooyoung Shin, "Jacobson radicals of Ore
   extensions", arXiv:2405.16342, https://arxiv.org/abs/2405.16342v3. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Rat.Cast.CharZero
public import Papers.arxiv_2405_16342.Defs

import PaperLib.Algebra.OreExtension.VariableChange
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Disproof of Theorem 1 (`arxiv-2405.16342`)

This module constructs an explicit commutative, reduced, unital $\mathbb{Q}$-algebra
`CounterRing`, a $\mathbb{Q}$-algebra automorphism `counterAut` of infinite order, and a
non-inner `counterAut`-derivation `counterDeriv` commuting with `counterAut`, together with a
degree-$1$ Ore polynomial `counterWitness` refuting **Theorem 1 (`\label{t1}`,
`main.tex:240-281`; also stated in Abstract `main.tex:29` and Introduction `main.tex:65`)** of
Jooyoung Shin, *"Jacobson radicals of Ore extensions"* (`arXiv:2405.16342v3`), under standard
Lean axioms.

## Construction

Set $B := (\mathbb{Q}[\gamma])[\alpha]$ (`BasePoly := Polynomial (Polynomial ℚ)`), where the
outer indeterminate is $\alpha$ and the inner indeterminate is $\gamma$. Let
$T := \mathbb{Z} \to B$ (`AmbientRing`) with the bilateral right shift
$\sigma(t)(i) = t(i - 1)$, constant weight $\mathbf{c}(i) = \gamma$, and inner
$\sigma$-derivation $D(t) = \mathbf{c} t - \sigma(t) \mathbf{c}$ (so
$D(t)(i) = \gamma(t(i) - t(i - 1))$ and $D \circ \sigma = \sigma \circ D$).

Define `CounterSubalgebra` ($R \subseteq T$) as the unital $\mathbb{Q}$-subalgebra of sequences
$t : \mathbb{Z} \to B$ for which there exists $c \in \mathbb{Q}$ such that:
1. every coordinate has $\alpha^0$-coefficient equal to the constant polynomial $c \in
\mathbb{Q}[\gamma]$;
2. $\{i \in \mathbb{Z} \mid t(i) \neq c\}$ is finite;
3. for every $n \ge 2$, the finite sum $\sum_{i \in \mathbb{Z}} \mathrm{coeff}_{\alpha
\gamma^n}(t(i))$
   vanishes.

Then $R$ is closed under $\sigma^{\pm 1}$ and $D$, and contains the coordinate elements $a_0$
(value $\alpha$ at $0$) and $b_0$ (value $\alpha\gamma$ at $0$). Setting
$f := a_0 x - b_0 \in R[x; \sigma, D]$:
- Passing to $T[x;\sigma,D] \cong T[y;\sigma,0]$ ($y = x - \mathbf{c}$), $f$ maps to $a_0 y$,
  which satisfies $f g f = 0$ for all $g \in R[x;\sigma,D]$; hence $(g f)^2 = 0$ for all $g$ and
  $f \in J(R[x;\sigma,D])$.
- For every $i \in \mathbb{Z}$, evaluating $x \mapsto \mathbf{c}$ and projecting onto coordinate
  $i$ yields a surjective homomorphism $R[x;\sigma,D] \twoheadrightarrow B$. Since $J(B) = 0$,
  every $g \in J(R[x;\sigma,D])$ lies in $\ker(\mathrm{ev}_{\mathbf{c}})$.
- If $g \in J(R[x;\sigma,D])$ had leading coefficient $b_0$ (say of degree $m$), taking the
  summed $\alpha\gamma^{m+1}$-coefficient of $\mathrm{ev}_{\mathbf{c}}(g) = 0$ would give
  $1 + 0 = 0$, a contradiction. Thus $-b_0 \notin A$ and $f \notin A[x;\sigma,D]$.

## Main declarations

- `CounterSubalgebra`, `CounterRing`, `counterAut`, `counterDeriv`, `counterDeriv_commute`,
  `counterRing_isReduced`: the counterexample algebra and Ore data.
- `counterWitness`: $f = C(a_0) \cdot X - C(b_0) \in J(R[x;\sigma,D])$.
- `theorem1_standingHypotheses_nonvacuous`: non-degeneracy of all standing hypotheses.
- `theorem1_disproof`: $f \in J(R[x;\sigma,D])$ and $f \notin A[x;\sigma,D]$.
- `not_theorem1_general`, `not_theorem1_general_commAlgebra`: universal negations of Theorem 1
  over arbitrary rings and over commutative $\mathbb{Q}$-algebras.
-/

public section

namespace Papers.arxiv_2405_16342

open TauCeti TauCeti.OreExtension

/-! ### 1. Ambient Polynomial Shift Algebra and Subalgebra `CounterRing` -/

/-- The commutative polynomial domain $(\mathbb{Q}[\gamma])[\alpha]$, with outer variable
`Polynomial.X` representing $\alpha$ and inner `Polynomial.C Polynomial.X` representing $\gamma$. -/
abbrev BasePoly : Type := Polynomial (Polynomial ℚ)

/-- The ambient commutative unital $\mathbb{Q}$-algebra
$\mathbb{Z} \to (\mathbb{Q}[\gamma])[\alpha]$ of two-sided sequences of bivariate polynomials. -/
abbrev AmbientRing : Type := ℤ → BasePoly

private noncomputable def gammaPoly : BasePoly :=
  Polynomial.C Polynomial.X

private noncomputable def ambientWeight : AmbientRing :=
  fun _ ↦ gammaPoly

private def ambientAut : AmbientRing ≃ₐ[ℚ] AmbientRing where
  toFun t i := t (i - 1)
  invFun t i := t (i + 1)
  left_inv t := by ext i; simp
  right_inv t := by ext i; simp
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private theorem ambientAut_apply (t : AmbientRing) (i : ℤ) :
    ambientAut t i = t (i - 1) :=
  rfl

private theorem ambientAut_symm_apply (t : AmbientRing) (i : ℤ) :
    ambientAut.symm t i = t (i + 1) :=
  rfl

private theorem ambientAut_iterate_apply (k : ℕ) (t : AmbientRing) (i : ℤ) :
    (ambientAut.toAlgHom : AmbientRing → AmbientRing)^[k] t i = t (i - k) := by
  induction k generalizing t i with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, AlgEquiv.coe_toAlgHom, ambientAut_apply]
    congr 1
    rw [Nat.cast_add, Nat.cast_one]
    ring

private noncomputable def ambientDeriv : SigmaDerivation ambientAut.toAlgHom :=
  SigmaDerivation.inner ambientAut.toAlgHom ambientWeight

private theorem ambientDeriv_apply (t : AmbientRing) (i : ℤ) :
    ambientDeriv t i = gammaPoly * (t i - t (i - 1)) := by
  change (ambientWeight * t - ambientAut t * ambientWeight) i = _
  simp only [Pi.sub_apply, Pi.mul_apply, ambientWeight, ambientAut_apply]
  ring

private noncomputable def alphaGammaCoeff (n : ℕ) (p : BasePoly) : ℚ :=
  (p.coeff 1).coeff n

private noncomputable def alphaGammaSum (n : ℕ) (t : AmbientRing) : ℚ :=
  ∑ᶠ i : ℤ, alphaGammaCoeff n (t i)

private theorem finite_support_alphaGammaCoeff {t : AmbientRing} {c : ℚ}
    (hfin : {i : ℤ | t i ≠ Polynomial.C (Polynomial.C c)}.Finite) (n : ℕ) :
    (Function.support (fun i : ℤ ↦ alphaGammaCoeff n (t i))).Finite := by
  refine hfin.subset fun i hi ↦ ?_
  rw [Function.mem_support] at hi
  change t i ≠ Polynomial.C (Polynomial.C c)
  intro heq
  apply hi
  simp [alphaGammaCoeff, heq]

private theorem alphaGammaCoeff_mul_of_coeff_zero {p q : BasePoly} {c d : ℚ}
    (hp : p.coeff 0 = Polynomial.C c) (hq : q.coeff 0 = Polynomial.C d) (n : ℕ) :
    alphaGammaCoeff n (p * q) = c * alphaGammaCoeff n q + d * alphaGammaCoeff n p := by
  simp only [alphaGammaCoeff, Polynomial.mul_coeff_one, hp, hq,
    Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_mul_C]
  ring

private theorem alphaGammaCoeff_gamma_mul (p : BasePoly) (n : ℕ) :
    alphaGammaCoeff (n + 1) (gammaPoly * p) = alphaGammaCoeff n p := by
  simp only [alphaGammaCoeff, gammaPoly, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]

private theorem alphaGammaCoeff_gamma_pow_mul (p : BasePoly) (j n : ℕ) :
    alphaGammaCoeff (n + j) (p * gammaPoly ^ j) = alphaGammaCoeff n p := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ← mul_assoc, mul_comm (p * gammaPoly ^ j) gammaPoly,
      show n + (j + 1) = (n + j) + 1 by omega, alphaGammaCoeff_gamma_mul, ih]

/-- The unital $\mathbb{Q}$-subalgebra `CounterSubalgebra` of `AmbientRing` consisting of
finitely-supported perturbations of constant rational sequences whose coordinates have constant
$\alpha^0$-term and whose summed $\alpha \gamma^n$-coefficients vanish for all $n \ge 2$. -/
noncomputable def CounterSubalgebra : Subalgebra ℚ AmbientRing where
  carrier := {t : AmbientRing | ∃ c : ℚ,
    (∀ i : ℤ, (t i).coeff 0 = Polynomial.C c) ∧
    {i : ℤ | t i ≠ Polynomial.C (Polynomial.C c)}.Finite ∧
    ∀ n : ℕ, 2 ≤ n → alphaGammaSum n t = 0}
  mul_mem' {t s} ht hs := by
    rcases ht with ⟨c, hc0, hcf, hcs⟩
    rcases hs with ⟨d, hd0, hdf, hds⟩
    refine ⟨c * d, ?_, ?_, ?_⟩
    · intro i
      simp only [Pi.mul_apply, Polynomial.mul_coeff_zero, hc0 i, hd0 i, map_mul]
    · refine (hcf.union hdf).subset fun i hi ↦ ?_
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_ne_iff] at hnot
      exact hi (by simp [Pi.mul_apply, hnot.1, hnot.2, map_mul])
    · intro n hn
      have hsupp_t := finite_support_alphaGammaCoeff hcf n
      have hsupp_s := finite_support_alphaGammaCoeff hdf n
      have hfun : (fun i : ℤ ↦ alphaGammaCoeff n ((t * s) i)) =
          (fun i : ℤ ↦ c * alphaGammaCoeff n (s i) + d * alphaGammaCoeff n (t i)) := by
        ext i
        exact alphaGammaCoeff_mul_of_coeff_zero (hc0 i) (hd0 i) n
      rw [alphaGammaSum, hfun,
        finsum_add_distrib
          (hsupp_s.subset fun i hi h0 ↦ hi (by simp [h0]))
          (hsupp_t.subset fun i hi h0 ↦ hi (by simp [h0])),
        ← mul_finsum (fun i ↦ alphaGammaCoeff n (s i)) c,
        ← mul_finsum (fun i ↦ alphaGammaCoeff n (t i)) d]
      change c * alphaGammaSum n s + d * alphaGammaSum n t = 0
      rw [hds n hn, hcs n hn, mul_zero, mul_zero, add_zero]
  add_mem' {t s} ht hs := by
    rcases ht with ⟨c, hc0, hcf, hcs⟩
    rcases hs with ⟨d, hd0, hdf, hds⟩
    refine ⟨c + d, ?_, ?_, ?_⟩
    · intro i
      simp only [Pi.add_apply, Polynomial.coeff_add, hc0 i, hd0 i, map_add]
    · refine (hcf.union hdf).subset fun i hi ↦ ?_
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_ne_iff] at hnot
      exact hi (by simp [Pi.add_apply, hnot.1, hnot.2, map_add])
    · intro n hn
      have hsupp_t := finite_support_alphaGammaCoeff hcf n
      have hsupp_s := finite_support_alphaGammaCoeff hdf n
      have hfun : (fun i : ℤ ↦ alphaGammaCoeff n ((t + s) i)) =
          (fun i : ℤ ↦ alphaGammaCoeff n (t i) + alphaGammaCoeff n (s i)) := by
        ext i
        simp [alphaGammaCoeff]
      rw [alphaGammaSum, hfun, finsum_add_distrib hsupp_t hsupp_s]
      change alphaGammaSum n t + alphaGammaSum n s = 0
      rw [hcs n hn, hds n hn, add_zero]
  algebraMap_mem' c := by
    refine ⟨c, ?_, ?_, ?_⟩
    · intro i
      change (Polynomial.C (Polynomial.C c)).coeff 0 = Polynomial.C c
      simp [Polynomial.coeff_C]
    · have hempty : {i : ℤ | (algebraMap ℚ AmbientRing c) i ≠ Polynomial.C (Polynomial.C c)} =
          ∅ := by
        ext i
        simp [Pi.algebraMap_apply, Polynomial.algebraMap_eq]
      rw [hempty]
      exact Set.finite_empty
    · intro n _
      have hzero : ∀ i : ℤ, alphaGammaCoeff n ((algebraMap ℚ AmbientRing c) i) = 0 := by
        intro i
        simp [alphaGammaCoeff, Pi.algebraMap_apply, Polynomial.algebraMap_eq]
      simp only [alphaGammaSum, hzero, finsum_zero]

/-- The commutative, reduced, unital $\mathbb{Q}$-algebra `CounterRing` used to refute Theorem 1. -/
@[ext]
structure CounterRing : Type where
  /-- The underlying two-sided sequence in `AmbientRing`. -/
  val : AmbientRing
  /-- Membership in `CounterSubalgebra`. -/
  property : val ∈ CounterSubalgebra

/-- Scoped `CommRing` instance on `CounterRing` inherited from `CounterSubalgebra`. -/
noncomputable scoped instance instCommRingCounterRing : CommRing CounterRing :=
  let _ : Zero CounterRing := ⟨⟨0, CounterSubalgebra.zero_mem⟩⟩
  let _ : One CounterRing := ⟨⟨1, CounterSubalgebra.one_mem⟩⟩
  let _ : Add CounterRing :=
    ⟨fun x y ↦ ⟨x.val + y.val, CounterSubalgebra.add_mem x.property y.property⟩⟩
  let _ : Neg CounterRing :=
    ⟨fun x ↦ ⟨-x.val, CounterSubalgebra.neg_mem x.property⟩⟩
  let _ : Sub CounterRing :=
    ⟨fun x y ↦ ⟨x.val - y.val, CounterSubalgebra.sub_mem x.property y.property⟩⟩
  let _ : Mul CounterRing :=
    ⟨fun x y ↦ ⟨x.val * y.val, CounterSubalgebra.mul_mem x.property y.property⟩⟩
  let _ : SMul ℕ CounterRing :=
    ⟨fun n x ↦ ⟨n • x.val, CounterSubalgebra.nsmul_mem x.property n⟩⟩
  let _ : SMul ℤ CounterRing :=
    ⟨fun n x ↦ ⟨n • x.val, CounterSubalgebra.zsmul_mem x.property n⟩⟩
  let _ : Pow CounterRing ℕ :=
    ⟨fun x n ↦ ⟨x.val ^ n, CounterSubalgebra.pow_mem x.property n⟩⟩
  let _ : NatCast CounterRing := ⟨fun n ↦ ⟨n, CounterSubalgebra.natCast_mem n⟩⟩
  let _ : IntCast CounterRing := ⟨fun n ↦ ⟨n, CounterSubalgebra.intCast_mem n⟩⟩
  Function.Injective.commRing CounterRing.val (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl)
    rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Scoped `Algebra ℚ CounterRing` instance inherited from `CounterSubalgebra`. -/
noncomputable scoped instance instAlgebraRatCounterRing : Algebra ℚ CounterRing where
  smul q x := ⟨q • x.val, CounterSubalgebra.smul_mem x.property q⟩
  algebraMap :=
    { toFun := fun q ↦ ⟨algebraMap ℚ AmbientRing q, CounterSubalgebra.algebraMap_mem q⟩
      map_zero' := CounterRing.ext (map_zero (algebraMap ℚ AmbientRing))
      map_one' := CounterRing.ext (map_one (algebraMap ℚ AmbientRing))
      map_add' := fun _ _ ↦ CounterRing.ext (map_add (algebraMap ℚ AmbientRing) _ _)
      map_mul' := fun _ _ ↦ CounterRing.ext (map_mul (algebraMap ℚ AmbientRing) _ _) }
  commutes' := fun q x ↦ CounterRing.ext (Algebra.commutes q x.val)
  smul_def' := fun q x ↦ CounterRing.ext (Algebra.smul_def q x.val)

private noncomputable def counterValAlgHom : CounterRing →ₐ[ℚ] AmbientRing where
  toFun := CounterRing.val
  map_one' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_zero' := rfl
  commutes' _ := rfl

private theorem counterValAlgHom_apply (r : CounterRing) :
    counterValAlgHom r = r.val :=
  rfl

/-- `CounterRing` is a reduced commutative ring (it is a subalgebra of a product of polynomial
domains over $\mathbb{Q}$). -/
theorem counterRing_isReduced : IsReduced CounterRing := by
  constructor
  intro r hr
  obtain ⟨k, hk⟩ := hr
  apply CounterRing.ext
  funext i
  have hki : (r.val i) ^ k = 0 := congrFun (congrArg CounterRing.val hk) i
  exact eq_zero_of_pow_eq_zero hki

private theorem ambientAut_mem_counterSubalgebra {t : AmbientRing}
    (ht : t ∈ CounterSubalgebra) : ambientAut t ∈ CounterSubalgebra := by
  rcases ht with ⟨c, hc0, hcf, hcs⟩
  refine ⟨c, fun i ↦ hc0 (i - 1), ?_, ?_⟩
  · have hpre : {i : ℤ | ambientAut t i ≠ Polynomial.C (Polynomial.C c)} =
        (Equiv.subRight (1 : ℤ)) ⁻¹' {i : ℤ | t i ≠ Polynomial.C (Polynomial.C c)} := rfl
    rw [hpre]
    exact hcf.preimage (Equiv.subRight (1 : ℤ)).injective.injOn
  · intro n hn
    change ∑ᶠ i : ℤ, alphaGammaCoeff n (t (Equiv.subRight (1 : ℤ) i)) = 0
    rw [finsum_comp_equiv (Equiv.subRight (1 : ℤ)) (f := fun i ↦ alphaGammaCoeff n (t i))]
    exact hcs n hn

private theorem ambientAut_symm_mem_counterSubalgebra {t : AmbientRing}
    (ht : t ∈ CounterSubalgebra) : ambientAut.symm t ∈ CounterSubalgebra := by
  rcases ht with ⟨c, hc0, hcf, hcs⟩
  refine ⟨c, fun i ↦ hc0 (i + 1), ?_, ?_⟩
  · have hpre : {i : ℤ | ambientAut.symm t i ≠ Polynomial.C (Polynomial.C c)} =
        (Equiv.addRight (1 : ℤ)) ⁻¹' {i : ℤ | t i ≠ Polynomial.C (Polynomial.C c)} := rfl
    rw [hpre]
    exact hcf.preimage (Equiv.addRight (1 : ℤ)).injective.injOn
  · intro n hn
    change ∑ᶠ i : ℤ, alphaGammaCoeff n (t (Equiv.addRight (1 : ℤ) i)) = 0
    rw [finsum_comp_equiv (Equiv.addRight (1 : ℤ)) (f := fun i ↦ alphaGammaCoeff n (t i))]
    exact hcs n hn

private theorem ambientDeriv_mem_counterSubalgebra {t : AmbientRing}
    (ht : t ∈ CounterSubalgebra) : ambientDeriv t ∈ CounterSubalgebra := by
  rcases ht with ⟨c, hc0, hcf, _⟩
  refine ⟨0, ?_, ?_, ?_⟩
  · intro i
    rw [ambientDeriv_apply, gammaPoly, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
      hc0 i, hc0 (i - 1), sub_self, mul_zero, map_zero]
  · have hshift : {i : ℤ | t (i - 1) ≠ Polynomial.C (Polynomial.C c)}.Finite := by
      have hpre : {i : ℤ | t (i - 1) ≠ Polynomial.C (Polynomial.C c)} =
          (Equiv.subRight (1 : ℤ)) ⁻¹' {i : ℤ | t i ≠ Polynomial.C (Polynomial.C c)} := rfl
      rw [hpre]
      exact hcf.preimage (Equiv.subRight (1 : ℤ)).injective.injOn
    refine (hcf.union hshift).subset fun i hi ↦ ?_
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_ne_iff] at hnot
    apply hi
    rw [ambientDeriv_apply, hnot.1, hnot.2, sub_self, mul_zero, map_zero, map_zero]
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hsupp := finite_support_alphaGammaCoeff hcf m
    have hsupp_shift : (Function.support (fun i : ℤ ↦ alphaGammaCoeff m (t (i - 1)))).Finite := by
      have hpre : Function.support (fun i : ℤ ↦ alphaGammaCoeff m (t (i - 1))) =
          (Equiv.subRight (1 : ℤ)) ⁻¹' Function.support (fun i : ℤ ↦ alphaGammaCoeff m (t i)) :=
        rfl
      rw [hpre]
      exact hsupp.preimage (Equiv.subRight (1 : ℤ)).injective.injOn
    have hfun : (fun i : ℤ ↦ alphaGammaCoeff (m + 1) (ambientDeriv t i)) =
        (fun i : ℤ ↦ alphaGammaCoeff m (t i) - alphaGammaCoeff m (t (i - 1))) := by
      ext i
      rw [ambientDeriv_apply, alphaGammaCoeff_gamma_mul]
      simp [alphaGammaCoeff]
    rw [alphaGammaSum, hfun, finsum_sub_distrib hsupp hsupp_shift]
    have hreindex :
        (∑ᶠ i : ℤ, alphaGammaCoeff m (t (i - 1))) = ∑ᶠ i : ℤ, alphaGammaCoeff m (t i) :=
      finsum_comp_equiv (Equiv.subRight (1 : ℤ)) (f := fun i ↦ alphaGammaCoeff m (t i))
    rw [hreindex, sub_self]

/-- The bilateral right-shift $\mathbb{Q}$-algebra automorphism on `CounterRing`. -/
noncomputable def counterAut : CounterRing ≃ₐ[ℚ] CounterRing where
  toFun r := ⟨ambientAut r.val, ambientAut_mem_counterSubalgebra r.property⟩
  invFun r := ⟨ambientAut.symm r.val, ambientAut_symm_mem_counterSubalgebra r.property⟩
  left_inv r := CounterRing.ext (ambientAut.symm_apply_apply r.val)
  right_inv r := CounterRing.ext (ambientAut.apply_symm_apply r.val)
  map_mul' _ _ := CounterRing.ext rfl
  map_add' _ _ := CounterRing.ext rfl
  commutes' _ := CounterRing.ext rfl

/-- The non-inner `counterAut`-derivation on `CounterRing` given by
`counterDeriv r = c * r - counterAut r * c` in the ambient shift algebra. -/
noncomputable def counterDeriv : SigmaDerivation counterAut.toAlgHom where
  toFun r := ⟨ambientDeriv r.val, ambientDeriv_mem_counterSubalgebra r.property⟩
  map_add' r s := CounterRing.ext (map_add ambientDeriv r.val s.val)
  map_smul' q r := CounterRing.ext (map_smul ambientDeriv q r.val)
  leibniz' r s := CounterRing.ext (ambientDeriv.leibniz r.val s.val)
  map_one' := CounterRing.ext ambientDeriv.map_one

/-- `counterDeriv` commutes with `counterAut`: $D \circ \sigma = \sigma \circ D$. -/
theorem counterDeriv_commute :
    ∀ r : CounterRing, counterDeriv (counterAut r) = counterAut (counterDeriv r) := by
  intro r
  apply CounterRing.ext
  funext i
  change ambientDeriv (ambientAut r.val) i = ambientAut (ambientDeriv r.val) i
  simp only [ambientDeriv_apply, ambientAut_apply]

/-! ### 2. Coordinate Generators and the Degree-$1$ Radical Witness -/

private noncomputable def counterA (k : ℤ) : CounterRing :=
  ⟨fun i ↦ if i = k then Polynomial.X else 0, by
    refine ⟨0, ?_, ?_, ?_⟩
    · intro i
      dsimp only
      split_ifs <;> simp
    · refine (Set.finite_singleton k).subset fun i hi ↦ ?_
      by_contra hne
      have hik : i ≠ k := fun h ↦ hne (Set.mem_singleton_iff.mpr h)
      apply hi
      simp [hik]
    · intro n hn
      have hzero : ∀ i : ℤ, alphaGammaCoeff n (if i = k then Polynomial.X else 0) = 0 := by
        intro i
        split_ifs
        · simp only [alphaGammaCoeff, Polynomial.coeff_X_one, Polynomial.coeff_one]
          exact ite_eq_right (by omega)
        · simp [alphaGammaCoeff]
      simp only [alphaGammaSum, hzero, finsum_zero]⟩

/-- The generator $a_0 \in \mathrm{CounterRing}$ supported at $0$ with value $\alpha$. -/
noncomputable def counterA0 : CounterRing :=
  counterA 0

/-- The generator $b_0 \in \mathrm{CounterRing}$ supported at $0$ with value $\alpha \gamma$. -/
noncomputable def counterB0 : CounterRing :=
  ⟨fun i ↦ if i = 0 then gammaPoly * Polynomial.X else 0, by
    refine ⟨0, ?_, ?_, ?_⟩
    · intro i
      dsimp only
      split_ifs <;> simp [gammaPoly]
    · refine (Set.finite_singleton (0 : ℤ)).subset fun i hi ↦ ?_
      by_contra hne
      have hi0 : i ≠ 0 := fun h ↦ hne (Set.mem_singleton_iff.mpr h)
      apply hi
      simp [hi0]
    · intro n hn
      have hzero : ∀ i : ℤ,
          alphaGammaCoeff n (if i = 0 then gammaPoly * Polynomial.X else 0) = 0 := by
        intro i
        split_ifs
        · simp only [alphaGammaCoeff, gammaPoly, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
            mul_one]
          rw [Polynomial.coeff_X, ite_eq_right (by omega)]
        · simp [alphaGammaCoeff]
      simp only [alphaGammaSum, hzero, finsum_zero]⟩

/-- The degree-$1$ witness polynomial $f = C(a_0) X - C(b_0) \in R[x;\sigma,D]$. -/
noncomputable def counterWitness : OreExtension counterAut.toAlgHom counterDeriv :=
  C (σ := counterAut.toAlgHom) (δ := counterDeriv) counterA0 * X -
    C (σ := counterAut.toAlgHom) (δ := counterDeriv) counterB0

private theorem counterA0_mul_ambientWeight :
    counterA0.val * ambientWeight = counterB0.val := by
  funext i
  simp only [Pi.mul_apply, counterA0, counterA, counterB0, ambientWeight]
  split_ifs
  · ring
  · simp

private theorem counterA0_ne_zero : counterA0 ≠ 0 := by
  intro h
  have h0 : counterA0.val 0 = (0 : AmbientRing) 0 := congrFun (congrArg CounterRing.val h) 0
  simp only [counterA0, counterA, ↓reduceIte, Pi.zero_apply] at h0
  exact Polynomial.X_ne_zero h0

private theorem counterB0_ne_zero : counterB0 ≠ 0 := by
  intro h
  have h0 : counterB0.val 0 = (0 : AmbientRing) 0 := congrFun (congrArg CounterRing.val h) 0
  simp only [counterB0, ↓reduceIte, Pi.zero_apply] at h0
  have h1 : (gammaPoly * (Polynomial.X : BasePoly)).coeff 1 = 0 := by
    rw [h0, Polynomial.coeff_zero]
  simp only [gammaPoly, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one] at h1
  exact Polynomial.X_ne_zero h1

private theorem coeff_zero_counterWitness :
    coeff counterWitness 0 = -counterB0 := by
  simp [counterWitness]

private theorem coeff_one_counterWitness :
    coeff counterWitness 1 = counterA0 := by
  simp [counterWitness]

private theorem counterWitness_ne_zero : counterWitness ≠ 0 := by
  intro h
  have h1 := congrArg (fun p ↦ coeff p 1) h
  rw [coeff_one_counterWitness, coeff_zero] at h1
  exact counterA0_ne_zero h1

/-! ### 3. Proof that `counterWitness` Lies in the Jacobson Radical -/

private theorem counterValAlgHom_counterAut (r : CounterRing) :
    counterValAlgHom (counterAut.toAlgHom r) = ambientAut.toAlgHom (counterValAlgHom r) := by
  rw [counterValAlgHom_apply, counterValAlgHom_apply, AlgEquiv.coe_toAlgHom,
    AlgEquiv.coe_toAlgHom]
  rfl

private theorem counterValAlgHom_counterDeriv (r : CounterRing) :
    counterValAlgHom (counterDeriv r) = ambientDeriv (counterValAlgHom r) := by
  rw [counterValAlgHom_apply, counterValAlgHom_apply]
  rfl

private noncomputable def embedAmbient :
    OreExtension counterAut.toAlgHom counterDeriv →ₐ[ℚ]
      OreExtension ambientAut.toAlgHom ambientDeriv :=
  mapAlgHom counterValAlgHom counterValAlgHom_counterAut counterValAlgHom_counterDeriv

private theorem embedAmbient_monomial (n : ℕ) (a : CounterRing) :
    embedAmbient (monomial n a) = monomial n a.val := by
  rw [embedAmbient, mapAlgHom_monomial, counterValAlgHom_apply]

private theorem coeff_embedAmbient (p : OreExtension counterAut.toAlgHom counterDeriv) (n : ℕ) :
    coeff (embedAmbient p) n = (coeff p n).val := by
  conv_lhs => rw [← sum_monomial_eq p, map_sum, finsetSum_coeff]
  simp only [embedAmbient_monomial, coeff_monomial]
  by_cases hn : n ∈ p.toFinsupp.support
  · rw [Finset.sum_ite_eq' p.toFinsupp.support n, ite_eq_left hn]
  · rw [Finset.sum_ite_eq' p.toFinsupp.support n, ite_eq_right hn]
    have h0 : coeff p n = 0 := by
      rw [coeff_def]
      exact Finsupp.notMem_support_iff.mp hn
    rw [h0]
    rfl

private theorem embedAmbient_injective : Function.Injective embedAmbient := by
  intro p q hpq
  apply OreExtension.ext
  intro n
  apply CounterRing.ext
  have h := congrArg (fun r ↦ coeff r n) hpq
  rwa [coeff_embedAmbient, coeff_embedAmbient] at h

private theorem counterA0_mul_iterate_zero (k : ℕ) (hk : 1 ≤ k) :
    counterA0.val * (ambientAut.toAlgHom : AmbientRing → AmbientRing)^[k] counterA0.val = 0 := by
  funext i
  rw [Pi.mul_apply, ambientAut_iterate_apply, Pi.zero_apply]
  change (if i = 0 then (Polynomial.X : BasePoly) else 0) *
    (if i - (k : ℤ) = 0 then (Polynomial.X : BasePoly) else 0) = 0
  split_ifs with hi hik
  · omega
  · simp
  · simp
  · simp

private theorem zeroDeriv_sandwich_eq_zero (q : OreExtension ambientAut.toAlgHom 0) :
    (C (σ := ambientAut.toAlgHom) (δ := 0) counterA0.val * X) * q *
      (C (σ := ambientAut.toAlgHom) (δ := 0) counterA0.val * X) = 0 := by
  refine OreExtension.induction_on q ?_ ?_
  · simp
  · intro n t p _ _ ih
    rw [mul_add, add_mul, ih, add_zero]
    have hcx : C (σ := ambientAut.toAlgHom) (δ := 0) counterA0.val * X =
        monomial 1 counterA0.val := by
      rw [X_eq_monomial, C_mul_monomial, mul_one]
    rw [hcx, monomial_mul_monomial_zero, monomial_mul_monomial_zero]
    have hzero :
        counterA0.val * (ambientAut.toAlgHom : AmbientRing → AmbientRing)^[1] t *
          (ambientAut.toAlgHom : AmbientRing → AmbientRing)^[1 + n] counterA0.val = 0 := by
      rw [mul_assoc, mul_comm ((ambientAut.toAlgHom : AmbientRing → AmbientRing)^[1] t),
        ← mul_assoc, counterA0_mul_iterate_zero (1 + n) (by omega), zero_mul]
    rw [hzero, map_zero]

private theorem sandwich_eq_zero_of_deriv_eq_zero
    {δ : SigmaDerivation ambientAut.toAlgHom} (hδ : δ = 0)
    (q : OreExtension ambientAut.toAlgHom δ) :
    (C (σ := ambientAut.toAlgHom) (δ := δ) counterA0.val * X) * q *
      (C (σ := ambientAut.toAlgHom) (δ := δ) counterA0.val * X) = 0 := by
  subst hδ
  exact zeroDeriv_sandwich_eq_zero q

private theorem counterWitness_sandwich_eq_zero
    (g : OreExtension counterAut.toAlgHom counterDeriv) :
    counterWitness * g * counterWitness = 0 := by
  let e := translateAlgEquiv ambientDeriv ambientWeight
  have he_witness : e.symm (embedAmbient counterWitness) =
      C (σ := ambientAut.toAlgHom)
        (δ := ambientDeriv - SigmaDerivation.inner ambientAut.toAlgHom ambientWeight)
        counterA0.val * X := by
    have heC (a : AmbientRing) : e.symm (C a) = C a :=
      translateAlgEquiv_symm_C ambientDeriv ambientWeight a
    have heX : e.symm X = X + C ambientWeight :=
      translateAlgEquiv_symm_X ambientDeriv ambientWeight
    rw [counterWitness, map_sub, map_mul, embedAmbient, mapAlgHom_C, mapAlgHom_X,
      mapAlgHom_C, counterValAlgHom_apply, counterValAlgHom_apply, map_sub, map_mul,
      heC, heX, heC, mul_add, ← C_mul, counterA0_mul_ambientWeight]
    exact add_sub_cancel_right _ _
  apply embedAmbient_injective
  apply e.symm.injective
  rw [map_mul, map_mul, map_mul, map_mul, map_zero, map_zero, he_witness]
  exact sandwich_eq_zero_of_deriv_eq_zero (sub_self ambientDeriv) (e.symm (embedAmbient g))

/-- The degree-$1$ witness `counterWitness` lies in the Jacobson radical of
`OreExtension counterAut.toAlgHom counterDeriv` (in fact `(g * counterWitness)^2 = 0` for all
`g`). -/
theorem counterWitness_mem_jacobson :
    counterWitness ∈ Ring.jacobson (OreExtension counterAut.toAlgHom counterDeriv) := by
  apply TauCeti.Ring.mem_jacobson_of_forall_isNilpotent_mul
  intro g
  refine ⟨2, ?_⟩
  calc
    (g * counterWitness) ^ 2 = g * (counterWitness * g * counterWitness) := by
      rw [sq, mul_assoc, ← mul_assoc counterWitness g counterWitness]
    _ = 0 := by rw [counterWitness_sandwich_eq_zero g, mul_zero]

/-! ### 4. Proof that `counterB0` and `-counterB0` Are Not Leading Coefficients in $J$ -/

private theorem evalWeight_oreRelation (r : CounterRing) :
    ambientWeight * counterValAlgHom r =
      counterValAlgHom (counterAut.toAlgHom r) * ambientWeight +
        counterValAlgHom (counterDeriv r) := by
  funext i
  simp only [Pi.mul_apply, Pi.add_apply, counterValAlgHom_apply, AlgEquiv.coe_toAlgHom]
  change gammaPoly * r.val i = r.val (i - 1) * gammaPoly + ambientDeriv r.val i
  rw [ambientDeriv_apply]
  ring

private noncomputable def evalWeight :
    OreExtension counterAut.toAlgHom counterDeriv →ₐ[ℚ] AmbientRing :=
  liftAlgHom counterValAlgHom ambientWeight evalWeight_oreRelation

private theorem evalWeight_monomial (n : ℕ) (r : CounterRing) :
    evalWeight (monomial n r) = r.val * ambientWeight ^ n := by
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, evalWeight, liftAlgHom_C, liftAlgHom_X,
    counterValAlgHom_apply]

private noncomputable def coordEval (i : ℤ) :
    OreExtension counterAut.toAlgHom counterDeriv →ₐ[ℚ] BasePoly :=
  (Pi.evalAlgHom ℚ (fun _ : ℤ ↦ BasePoly) i).comp evalWeight

private theorem coordEval_surjective (i : ℤ) : Function.Surjective (coordEval i) := by
  have hC_inner : ∀ q : Polynomial ℚ, ∃ p, coordEval i p = Polynomial.C q := by
    intro q
    refine Polynomial.induction_on' q ?_ ?_
    · intro p₁ p₂ ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩
      refine ⟨a₁ + a₂, ?_⟩
      rw [map_add, ha₁, ha₂, map_add]
    · intro n c
      refine ⟨c • X ^ n, ?_⟩
      simp only [coordEval, AlgHom.comp_apply, Pi.evalAlgHom_apply, map_smul, map_pow, evalWeight,
        liftAlgHom_X, ambientWeight, gammaPoly]
      rw [← map_pow, Polynomial.smul_C, ← Polynomial.monomial_one_right_eq_X_pow,
        Polynomial.smul_monomial, smul_eq_mul, mul_one]
  intro f
  refine Polynomial.induction_on' f ?_ ?_
  · intro f₁ f₂ ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩
    exact ⟨p₁ + p₂, by rw [map_add, hp₁, hp₂]⟩
  · intro n q
    obtain ⟨pq, hpq⟩ := hC_inner q
    refine ⟨pq * C (counterA i) ^ n, ?_⟩
    rw [map_mul, hpq, map_pow]
    have hAi : coordEval i (C (counterA i)) = Polynomial.X := by
      simp [coordEval, evalWeight, counterValAlgHom_apply, counterA]
    rw [hAi, Polynomial.C_mul_X_pow_eq_monomial]

private theorem basePoly_jacobson_eq_bot : Ring.jacobson BasePoly = ⊥ := by
  rw [eq_bot_iff]
  intro w hw
  rw [Ideal.mem_bot]
  by_contra hw0
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right] at hw
  rcases hw Polynomial.X with ⟨u, hu⟩
  have hmul : (1 + w * Polynomial.X) * (↑u⁻¹ : BasePoly) = 1 := by
    rw [← hu]
    exact u.mul_inv
  have hwx : (w * Polynomial.X).natDegree = w.natDegree + 1 :=
    Polynomial.natDegree_mul_X hw0
  have hdeg1 : (1 + w * Polynomial.X).natDegree = w.natDegree + 1 := by
    rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt]
    · exact hwx
    · rw [Polynomial.natDegree_one, hwx]
      omega
  have hne1 : 1 + w * Polynomial.X ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg1
    omega
  have hne2 : (↑u⁻¹ : BasePoly) ≠ 0 := u⁻¹.ne_zero
  have hdeg_prod :
      ((1 + w * Polynomial.X) * (↑u⁻¹ : BasePoly)).natDegree =
        (1 + w * Polynomial.X).natDegree + (↑u⁻¹ : BasePoly).natDegree :=
    Polynomial.natDegree_mul hne1 hne2
  rw [hmul, Polynomial.natDegree_one, hdeg1] at hdeg_prod
  omega

private theorem evalWeight_eq_zero_of_mem_jacobson
    {g : OreExtension counterAut.toAlgHom counterDeriv}
    (hg : g ∈ Ring.jacobson (OreExtension counterAut.toAlgHom counterDeriv)) :
    evalWeight g = 0 := by
  funext i
  change coordEval i g = 0
  have hmem : coordEval i g ∈ Ring.jacobson BasePoly := by
    rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left] at hg ⊢
    intro y
    obtain ⟨z, rfl⟩ := coordEval_surjective i y
    simpa only [map_add, map_one, map_mul] using (hg z).map (coordEval i)
  rwa [basePoly_jacobson_eq_bot, Ideal.mem_bot] at hmem

private theorem alphaGammaSum_mul_weight_pow (r : CounterRing) (j n : ℕ) :
    alphaGammaSum (n + j) (r.val * ambientWeight ^ j) = alphaGammaSum n r.val := by
  simp only [alphaGammaSum]
  congr 1
  ext i
  simpa only [Pi.mul_apply, Pi.pow_apply, ambientWeight] using
    alphaGammaCoeff_gamma_pow_mul (r.val i) j n

private theorem alphaGammaSum_one_counterB0 :
    alphaGammaSum 1 counterB0.val = 1 := by
  rw [alphaGammaSum, finsum_eq_single _ (0 : ℤ)]
  · simp [counterB0, alphaGammaCoeff, gammaPoly]
  · intro i hi
    simp [counterB0, hi, alphaGammaCoeff]

private theorem finite_support_alphaGammaCoeff_mul_weight (r : CounterRing) (j n : ℕ) :
    (Function.support (fun i : ℤ ↦ alphaGammaCoeff n ((r.val * ambientWeight ^ j) i))).Finite := by
  rcases r.property with ⟨c, _, hcf, _⟩
  refine hcf.subset fun i hi ↦ ?_
  rw [Function.mem_support] at hi
  change r.val i ≠ Polynomial.C (Polynomial.C c)
  intro heq
  apply hi
  simp only [alphaGammaCoeff, Pi.mul_apply, Pi.pow_apply, ambientWeight, heq, gammaPoly,
    ← map_pow, ← map_mul, Polynomial.coeff_C]
  simp

private theorem counterB0_notMem_leadingCoeffJacobsonSet :
    counterB0 ∉ leadingCoeffJacobsonSet counterAut.toAlgHom counterDeriv := by
  rw [mem_leadingCoeffJacobsonSet_iff]
  rintro ⟨g, hg, hlc⟩
  have hg_ne : g ≠ 0 := by
    intro h0
    rw [h0, leadingCoeff_zero] at hlc
    exact counterB0_ne_zero hlc.symm
  set m := g.natDegree
  have hcoeff_m : coeff g m = counterB0 := by
    rw [← leadingCoeff_def]
    exact hlc
  have hm_mem : m ∈ g.toFinsupp.support := by
    rw [Finsupp.mem_support_iff, ← coeff_def, hcoeff_m]
    exact counterB0_ne_zero
  have hev : evalWeight g = 0 := evalWeight_eq_zero_of_mem_jacobson hg
  have hev_sum :
      ∑ j ∈ g.toFinsupp.support, (coeff g j).val * ambientWeight ^ j = 0 := by
    have hsum := congrArg evalWeight (sum_monomial_eq g)
    rw [map_sum, hev] at hsum
    simpa only [evalWeight_monomial] using hsum
  have hsum_zero : alphaGammaSum (m + 1)
      (∑ j ∈ g.toFinsupp.support, (coeff g j).val * ambientWeight ^ j) = 0 := by
    rw [hev_sum, alphaGammaSum]
    simp [alphaGammaCoeff]
  have hcomm :
      alphaGammaSum (m + 1) (∑ j ∈ g.toFinsupp.support, (coeff g j).val * ambientWeight ^ j) =
        ∑ j ∈ g.toFinsupp.support, alphaGammaSum (m + 1) ((coeff g j).val * ambientWeight ^ j) := by
    simp only [alphaGammaSum]
    have hpt : (fun i : ℤ ↦ alphaGammaCoeff (m + 1)
        ((∑ j ∈ g.toFinsupp.support, (coeff g j).val * ambientWeight ^ j) i)) =
        (fun i : ℤ ↦ ∑ j ∈ g.toFinsupp.support,
          alphaGammaCoeff (m + 1) (((coeff g j).val * ambientWeight ^ j) i)) := by
      ext i
      simp only [Finset.sum_apply, alphaGammaCoeff, Polynomial.finsetSum_coeff]
    rw [hpt]
    exact finsum_sum_comm g.toFinsupp.support
      (fun i j ↦ alphaGammaCoeff (m + 1) (((coeff g j).val * ambientWeight ^ j) i))
      (fun j _ ↦ finite_support_alphaGammaCoeff_mul_weight (coeff g j) j (m + 1))
  rw [hcomm, ← Finset.add_sum_erase _ _ hm_mem, hcoeff_m] at hsum_zero
  have hlead : alphaGammaSum (m + 1) (counterB0.val * ambientWeight ^ m) = 1 := by
    rw [show m + 1 = 1 + m by omega, alphaGammaSum_mul_weight_pow, alphaGammaSum_one_counterB0]
  have hrest :
      ∑ j ∈ g.toFinsupp.support.erase m,
        alphaGammaSum (m + 1) ((coeff g j).val * ambientWeight ^ j) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_ne : j ≠ m := Finset.ne_of_mem_erase hj
    have hj_le : j ≤ m := by
      refine le_natDegree_of_ne_zero ?_
      rw [coeff_def]
      exact Finsupp.mem_support_iff.mp (Finset.mem_of_mem_erase hj)
    have hsplit : m + 1 = (m + 1 - j) + j := by omega
    rw [hsplit, alphaGammaSum_mul_weight_pow]
    rcases (coeff g j).property with ⟨_, _, _, hcs⟩
    exact hcs (m + 1 - j) (by omega)
  rw [hlead, hrest, add_zero] at hsum_zero
  exact one_ne_zero hsum_zero

/-- The constant term `coeff counterWitness 0 = -counterB0` does not lie in the leading-coefficient
set `A = leadingCoeffJacobsonSet counterAut.toAlgHom counterDeriv`. -/
theorem coeff_zero_counterWitness_notMem_leadingCoeffJacobsonSet :
    coeff counterWitness 0 ∉ leadingCoeffJacobsonSet counterAut.toAlgHom counterDeriv := by
  rw [coeff_zero_counterWitness]
  intro hmem
  rw [mem_leadingCoeffJacobsonSet_iff] at hmem
  rcases hmem with ⟨g, hg, hlc⟩
  apply counterB0_notMem_leadingCoeffJacobsonSet
  rw [mem_leadingCoeffJacobsonSet_iff]
  refine ⟨-g, neg_mem hg, ?_⟩
  have hdeg : (-g).natDegree = g.natDegree := by
    apply le_antisymm
    · rw [natDegree_le_iff]
      intro i hi
      rw [coeff_neg, coeff_eq_zero_of_natDegree_lt hi, neg_zero]
    · rw [natDegree_le_iff]
      intro i hi
      have h0 := coeff_eq_zero_of_natDegree_lt hi
      rw [coeff_neg, neg_eq_zero] at h0
      exact h0
  rw [leadingCoeff_def, hdeg, coeff_neg, ← leadingCoeff_def, hlc, neg_neg]

/-! ### 5. Non-Vacuity of Standing Hypotheses and Disproof of Theorem 1 -/

private theorem counterAut_ne_refl : counterAut ≠ AlgEquiv.refl := by
  intro h
  have h1 : (counterAut counterA0).val 1 = (AlgEquiv.refl (R := ℚ) counterA0).val 1 :=
    congrFun (congrArg (fun e : CounterRing ≃ₐ[ℚ] CounterRing ↦ (e counterA0).val) h) 1
  have hlhs : (counterAut counterA0).val 1 = Polynomial.X := by
    change ambientAut counterA0.val 1 = Polynomial.X
    simp [ambientAut_apply, counterA0, counterA]
  have hrhs : (AlgEquiv.refl (R := ℚ) counterA0).val 1 = 0 := by
    simp [counterA0, counterA]
  rw [hlhs, hrhs] at h1
  exact Polynomial.X_ne_zero h1

private theorem counterDeriv_ne_zero : counterDeriv ≠ 0 := by
  intro h
  have h0 : (counterDeriv counterA0).val 0 =
      ((0 : SigmaDerivation counterAut.toAlgHom) counterA0).val 0 :=
    congrFun (congrArg (fun d : SigmaDerivation counterAut.toAlgHom ↦ (d counterA0).val) h) 0
  have hval : (counterDeriv counterA0).val 0 = gammaPoly * Polynomial.X := by
    change ambientDeriv counterA0.val 0 = gammaPoly * Polynomial.X
    simp [ambientDeriv_apply, counterA0, counterA]
  have hzero : ((0 : SigmaDerivation counterAut.toAlgHom) counterA0).val 0 = 0 := by
    rw [SigmaDerivation.zero_apply]
    rfl
  rw [hval, hzero] at h0
  have h1 : (gammaPoly * (Polynomial.X : BasePoly)).coeff 1 = 0 := by
    rw [h0, Polynomial.coeff_zero]
  simp only [gammaPoly, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one] at h1
  exact Polynomial.X_ne_zero h1

/-- All standing hypotheses of Theorem 1 are non-vacuously inhabited by
`(CounterRing, counterAut, counterDeriv)`, with nontrivial Jacobson radical
`Ring.jacobson (OreExtension counterAut.toAlgHom counterDeriv) ≠ ⊥`. -/
theorem theorem1_standingHypotheses_nonvacuous :
    Nontrivial CounterRing ∧
    IsReduced CounterRing ∧
    counterAut ≠ AlgEquiv.refl ∧
    counterDeriv ≠ 0 ∧
    (∀ r : CounterRing, counterDeriv (counterAut r) = counterAut (counterDeriv r)) ∧
    Ring.jacobson (OreExtension counterAut.toAlgHom counterDeriv) ≠ ⊥ := by
  refine ⟨⟨⟨counterA0, 0, counterA0_ne_zero⟩⟩, counterRing_isReduced, counterAut_ne_refl,
    counterDeriv_ne_zero, counterDeriv_commute, ?_⟩
  intro hbot
  have hmem := counterWitness_mem_jacobson
  rw [hbot, Ideal.mem_bot] at hmem
  exact counterWitness_ne_zero hmem

/-- **Disproof of Theorem 1 (`\label{t1}`, `main.tex:240-281`)**: On the commutative, reduced,
unital $\mathbb{Q}$-algebra `CounterRing` with automorphism `counterAut` and commuting
`counterAut`-derivation `counterDeriv`, `counterWitness` lies in
$J(R[x;\sigma,D])$ yet does not belong to $A[x;\sigma,D]$. -/
theorem theorem1_disproof :
    counterWitness ∈ Ring.jacobson (OreExtension counterAut.toAlgHom counterDeriv) ∧
    counterWitness ∉
      oreCoeffMemSet counterAut.toAlgHom counterDeriv
        (leadingCoeffJacobsonSet counterAut.toAlgHom counterDeriv) := by
  refine ⟨counterWitness_mem_jacobson, ?_⟩
  intro hmem
  rw [mem_oreCoeffMemSet_iff] at hmem
  exact coeff_zero_counterWitness_notMem_leadingCoeffJacobsonSet (hmem 0)

/-- Universal negation of Theorem 1 over commutative unital $\mathbb{Q}$-algebras:
there does not hold $J(R[x;\sigma,D]) \subseteq A[x;\sigma,D]$ in general even for commutative
$\mathbb{Q}$-algebras with $D \circ \sigma = \sigma \circ D$. -/
theorem not_theorem1_general_commAlgebra :
    ¬ (∀ (R : Type) [CommRing R] [Algebra ℚ R] (σ : R ≃ₐ[ℚ] R) (D : SigmaDerivation σ.toAlgHom),
        (∀ r, D (σ r) = σ (D r)) →
        ∀ f ∈ Ring.jacobson (OreExtension σ.toAlgHom D),
          f ∈ oreCoeffMemSet σ.toAlgHom D (leadingCoeffJacobsonSet σ.toAlgHom D)) := by
  intro h
  exact theorem1_disproof.2
    (h CounterRing counterAut counterDeriv counterDeriv_commute
      counterWitness theorem1_disproof.1)

private noncomputable def counterAutInt : CounterRing ≃ₐ[ℤ] CounterRing where
  toFun := counterAut
  invFun := counterAut.symm
  left_inv := counterAut.left_inv
  right_inv := counterAut.right_inv
  map_mul' := counterAut.map_mul'
  map_add' := counterAut.map_add'
  commutes' n := by
    simp only [eq_intCast, map_intCast]

private noncomputable def counterDerivInt : SigmaDerivation counterAutInt.toAlgHom where
  toFun := counterDeriv
  map_add' := counterDeriv.map_add'
  map_smul' n r := by
    change counterDeriv (n • r) = n • counterDeriv r
    exact map_zsmul counterDeriv n r
  leibniz' := counterDeriv.leibniz'
  map_one' := counterDeriv.map_one'

private noncomputable def oreRatToInt :
    OreExtension counterAut.toAlgHom counterDeriv →+*
      OreExtension counterAutInt.toAlgHom counterDerivInt :=
  lift CRingHom X fun a ↦ by
    simp only [CRingHom_eq_C, X_mul_C]
    rfl

private noncomputable def oreIntToRat :
    OreExtension counterAutInt.toAlgHom counterDerivInt →+*
      OreExtension counterAut.toAlgHom counterDeriv :=
  lift CRingHom X fun a ↦ by
    simp only [CRingHom_eq_C, X_mul_C]
    rfl

private noncomputable def oreRatIntEquiv :
    OreExtension counterAut.toAlgHom counterDeriv ≃+*
      OreExtension counterAutInt.toAlgHom counterDerivInt :=
  RingEquiv.ofRingHom oreRatToInt oreIntToRat
    (ringHom_ext (fun a ↦ by simp [oreRatToInt, oreIntToRat, CRingHom_eq_C])
      (by simp [oreRatToInt, oreIntToRat]))
    (ringHom_ext (fun a ↦ by simp [oreRatToInt, oreIntToRat, CRingHom_eq_C])
      (by simp [oreRatToInt, oreIntToRat]))

private theorem coeff_oreRatIntEquiv (p : OreExtension counterAut.toAlgHom counterDeriv) (n : ℕ) :
    coeff (oreRatIntEquiv p) n = coeff p n := by
  change coeff (oreRatToInt p) n = coeff p n
  conv_lhs => rw [← sum_monomial_eq p, map_sum, finsetSum_coeff]
  have hmon : ∀ k a, oreRatToInt (monomial k a) = monomial k a := fun k a ↦ by
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, oreRatToInt, lift_C, lift_X, CRingHom_eq_C,
      C_mul_X_pow_eq_monomial]
  simp only [hmon, coeff_monomial]
  by_cases hn : n ∈ p.toFinsupp.support
  · rw [Finset.sum_ite_eq' p.toFinsupp.support n, ite_eq_left hn]
  · rw [Finset.sum_ite_eq' p.toFinsupp.support n, ite_eq_right hn]
    rw [coeff_def]
    exact (Finsupp.notMem_support_iff.mp hn).symm

private theorem leadingCoeff_oreRatIntEquiv (p : OreExtension counterAut.toAlgHom counterDeriv) :
    leadingCoeff (oreRatIntEquiv p) = leadingCoeff p := by
  have hdeg : (oreRatIntEquiv p).natDegree = p.natDegree := by
    apply le_antisymm
    · rw [natDegree_le_iff]
      intro i hi
      rw [coeff_oreRatIntEquiv]
      exact coeff_eq_zero_of_natDegree_lt hi
    · rw [natDegree_le_iff]
      intro i hi
      rw [← coeff_oreRatIntEquiv]
      exact coeff_eq_zero_of_natDegree_lt hi
  rw [leadingCoeff_def, leadingCoeff_def, hdeg, coeff_oreRatIntEquiv]

/-- Universal negation of Theorem 1 (`\label{t1}`, `main.tex:240-281`) over arbitrary unital rings
(viewed as $\mathbb{Z}$-algebras): $J(R[x;\sigma,D]) \subseteq A[x;\sigma,D]$ is false in general
even when $D \circ \sigma = \sigma \circ D$. -/
theorem not_theorem1_general :
    ¬ (∀ (R : Type) [Ring R] (σ : R ≃ₐ[ℤ] R) (D : SigmaDerivation σ.toAlgHom),
        (∀ r, D (σ r) = σ (D r)) →
        ∀ f ∈ Ring.jacobson (OreExtension σ.toAlgHom D),
          f ∈ oreCoeffMemSet σ.toAlgHom D (leadingCoeffJacobsonSet σ.toAlgHom D)) := by
  intro h
  have hcomm : ∀ r : CounterRing,
      counterDerivInt (counterAutInt r) = counterAutInt (counterDerivInt r) :=
    counterDeriv_commute
  have hmemJ : oreRatIntEquiv counterWitness ∈
      Ring.jacobson (OreExtension counterAutInt.toAlgHom counterDerivInt) :=
    (RingEquiv.mem_jacobson_iff oreRatIntEquiv).mpr counterWitness_mem_jacobson
  have hmemA := h CounterRing counterAutInt counterDerivInt hcomm
    (oreRatIntEquiv counterWitness) hmemJ
  rw [mem_oreCoeffMemSet_iff] at hmemA
  have hmem0 := hmemA 0
  rw [coeff_oreRatIntEquiv, mem_leadingCoeffJacobsonSet_iff] at hmem0
  rcases hmem0 with ⟨g, hg, hlc⟩
  apply coeff_zero_counterWitness_notMem_leadingCoeffJacobsonSet
  rw [mem_leadingCoeffJacobsonSet_iff]
  refine ⟨oreRatIntEquiv.symm g, (RingEquiv.mem_jacobson_iff oreRatIntEquiv).mp ?_, ?_⟩
  · simpa only [RingEquiv.apply_symm_apply] using hg
  · rw [← leadingCoeff_oreRatIntEquiv, RingEquiv.apply_symm_apply]
    exact hlc

end Papers.arxiv_2405_16342
