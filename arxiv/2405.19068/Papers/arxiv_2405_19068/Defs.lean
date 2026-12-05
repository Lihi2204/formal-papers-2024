module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shikhamoni Nath, Arpan Chandra Mazumder,
   Dhiren Kumar Basnet, "Primitive normal pairs with prescribed traces over finite fields",
   arXiv:2405.19068 (v1), https://arxiv.org/abs/2405.19068. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.NormalBasis
public import PaperLib.FieldTheory.Finite.FrobeniusOrder.Structure
public import PaperLib.FieldTheory.Finite.FrobeniusOrder.Totient
public import PaperLib.NumberTheory.GaussSum.TraceExponentialSum
public import PaperLib.NumberTheory.MulChar.Basic
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.MulChar.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Definitions for Primitive Normal Pairs with Prescribed Traces

This module collects the foundational definitions, predicates, arithmetic functions, character
extensions, characteristic functions, pair-counting functions, and character sums from Sections 1–5
of *Primitive normal pairs with prescribed traces over finite fields* (`arXiv:2405.19068v1`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2405_19068.InRqm`: membership $f \in \mathcal{R}_{q^m}^n$.
- `Papers.arxiv_2405_19068.HasPrescribedTracePair`, `Papers.arxiv_2405_19068.InAPn`:
  existence of a primitive normal pair $(\epsilon, f(\epsilon))$ with prescribed traces $(a, b)$,
  and the admissible-pair predicate $\mathcal{A}_p^n$.
- `Papers.arxiv_2405_19068.smallOmega`, `Papers.arxiv_2405_19068.sqfreeDivCount`,
  `Papers.arxiv_2405_19068.polySmallOmega`, `Papers.arxiv_2405_19068.polySqfreeDivCount`,
  `Papers.arxiv_2405_19068.theta`, `Papers.arxiv_2405_19068.thetaPoly`,
  `Papers.arxiv_2405_19068.polyMoebius`, `Papers.arxiv_2405_19068.polyRemIrred`,
  `Papers.arxiv_2405_19068.polyLowDegProd`: divisor counts, normalized totients, polynomial
  Möbius function $\mu'$, and polynomial sieve factor sets/products.
- `Papers.arxiv_2405_19068.mulCharExt`, `Papers.arxiv_2405_19068.charFqOrder`,
  `Papers.arxiv_2405_19068.eFreeChar`, `Papers.arxiv_2405_19068.gFreeChar`,
  `Papers.arxiv_2405_19068.gFreeCharLiteral`, `Papers.arxiv_2405_19068.canonAddChar`,
  `Papers.arxiv_2405_19068.canonExtAddChar`, `Papers.arxiv_2405_19068.traceChar`:
  character order and indicator sums $\rho_e$, $\eta_g$, $\tau_a$.
- `Papers.arxiv_2405_19068.exclSet`, `Papers.arxiv_2405_19068.countPairs`,
  `Papers.arxiv_2405_19068.charSum`: excluded set $S$, counting function
  $N_{f,a,b}(e_1,e_2,g_1,g_2)$, and character sum $\chi_{f,a,b}$.

## Source correspondence

* `main.tex` (`arXiv:2405.19068v1`):
  * Definition `\label{def1.1}` (`main.tex:96-102`): `InRqm`, `inRqm_def`, `inRqm_iff`.
  * Section 1 notation (`main.tex:113-114`): `HasPrescribedTracePair`, `InAPn`, `smallOmega`,
    `sqfreeDivCount`, `polySmallOmega`, `polySqfreeDivCount`.
  * Section 2 character extensions and indicator functions (`main.tex:128-173`): `mulCharExt`,
    `canonAddChar`, `eFreeChar`, `charFqOrder`, `gFreeChar`, `gFreeCharLiteral`, `polyMoebius`,
    `theta`, `thetaPoly`, `traceChar`.
  * Section 3 definitions (`main.tex:196-226`): `exclSet`, `countPairs`, `canonExtAddChar`,
    `charSum`.
  * Sections 4–5 polynomial sieve sets (`main.tex:296, 489`): `polyRemIrred`, `polyLowDegProd`.

## Formalization Notes

* Equation `\label{cfg}` (`main.tex:159`) prints $\mu'(g)/\Phi(g)$ inside the sum over $h \mid g$;
  both the intended indicator (`gFreeChar`) and the literal printed formula (`gFreeCharLiteral`)
  are defined so the discrepancy is documented precisely in `Indicators.lean` and
  `Papers/arxiv_2405_19068/README.md` (`## Formalization Notes`).
* Line 113 defines $\mathcal{A}_p^n$ informally while omitting the primitive-normal requirement and
  universal quantification over $f, a, b$; `InAPn` formalizes the intended property used in
  `\label{main}` and `\label{kg3}`.
-/

public section

open Polynomial PaperLib.Polynomial

namespace Papers.arxiv_2405_19068

/-! ### 1. Rational Functions $\mathcal{R}_{q^m}^n$ and Prescribed-Trace Pairs -/

section RationalAndPairs

/-- Membership $f \in \mathcal{R}_{q^m}^n$: a rational function $f = f_1 / f_2 \in E(X)$ in lowest
terms (`f.num / f.denom`) with $\deg f_1 + \deg f_2 = n$, not of the form $c X^j h^d$ for any
$c \in E^\times$, $j \in \mathbb{Z}$, $h \in E(X)$, and $d \mid (|E| - 1)$ with $d \ne 1$, and such
that `f.denom` has at least one monic irreducible factor $g$ of multiplicity $r$ not divisible by
$|E|$. -/
def InRqm {E : Type*} [Field E] (n : ℕ) (f : RatFunc E) : Prop :=
  f.num.natDegree + f.denom.natDegree = n ∧
    (∀ (c : Eˣ) (j : ℤ) (h : RatFunc E) (d : ℕ),
      d ∣ Nat.card E - 1 → d ≠ 1 →
      f ≠ RatFunc.C (c : E) * (RatFunc.X : RatFunc E) ^ j * h ^ d) ∧
    (∃ g : E[X], g.Monic ∧ Irreducible g ∧
      ∃ r : ℕ, 0 < r ∧ g ^ r ∣ f.denom ∧ ¬ g ^ (r + 1) ∣ f.denom ∧ ¬ Nat.card E ∣ r)

/-- Propositional unfolding of `InRqm`. -/
theorem inRqm_def {E : Type*} [Field E] (n : ℕ) (f : RatFunc E) :
    InRqm n f = (f.num.natDegree + f.denom.natDegree = n ∧
      (∀ (c : Eˣ) (j : ℤ) (h : RatFunc E) (d : ℕ),
        d ∣ Nat.card E - 1 → d ≠ 1 →
        f ≠ RatFunc.C (c : E) * (RatFunc.X : RatFunc E) ^ j * h ^ d) ∧
      (∃ g : E[X], g.Monic ∧ Irreducible g ∧
        ∃ r : ℕ, 0 < r ∧ g ^ r ∣ f.denom ∧ ¬ g ^ (r + 1) ∣ f.denom ∧ ¬ Nat.card E ∣ r)) := by
  rfl

/-- Equivalence unfolding `InRqm`. -/
theorem inRqm_iff {E : Type*} [Field E] {n : ℕ} {f : RatFunc E} :
    InRqm n f ↔ f.num.natDegree + f.denom.natDegree = n ∧
      (∀ (c : Eˣ) (j : ℤ) (h : RatFunc E) (d : ℕ),
        d ∣ Nat.card E - 1 → d ≠ 1 →
        f ≠ RatFunc.C (c : E) * (RatFunc.X : RatFunc E) ^ j * h ^ d) ∧
      (∃ g : E[X], g.Monic ∧ Irreducible g ∧
        ∃ r : ℕ, 0 < r ∧ g ^ r ∣ f.denom ∧ ¬ g ^ (r + 1) ∣ f.denom ∧ ¬ Nat.card E ∣ r) := by
  rw [inRqm_def]

/-- Existence of a primitive normal pair $(\epsilon, f(\epsilon))$ in $E / F$ with prescribed
relative traces $\mathrm{Tr}_{E/F}(\epsilon) = a$ and $\mathrm{Tr}_{E/F}(f(\epsilon)) = b$,
guarding explicitly against poles via `f.denom.eval ε ≠ 0`. -/
def HasPrescribedTracePair (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] (f : RatFunc E) (a b : F) : Prop :=
  ∃ ε : E,
    IsPrimitiveRoot ε (Nat.card E - 1) ∧
    FiniteField.IsNormalElement F ε ∧
    f.denom.eval ε ≠ 0 ∧
    IsPrimitiveRoot (f.eval (RingHom.id E) ε) (Nat.card E - 1) ∧
    FiniteField.IsNormalElement F (f.eval (RingHom.id E) ε) ∧
    Algebra.trace F E ε = a ∧
    Algebra.trace F E (f.eval (RingHom.id E) ε) = b

/-- Propositional unfolding of `HasPrescribedTracePair`. -/
theorem hasPrescribedTracePair_def (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] (f : RatFunc E) (a b : F) :
    HasPrescribedTracePair F f a b =
      (∃ ε : E,
        IsPrimitiveRoot ε (Nat.card E - 1) ∧
        FiniteField.IsNormalElement F ε ∧
        f.denom.eval ε ≠ 0 ∧
        IsPrimitiveRoot (f.eval (RingHom.id E) ε) (Nat.card E - 1) ∧
        FiniteField.IsNormalElement F (f.eval (RingHom.id E) ε) ∧
        Algebra.trace F E ε = a ∧
        Algebra.trace F E (f.eval (RingHom.id E) ε) = b) := by
  rfl

/-- Equivalence unfolding `HasPrescribedTracePair`. -/
theorem hasPrescribedTracePair_iff {F : Type*} {E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {f : RatFunc E} {a b : F} :
    HasPrescribedTracePair F f a b ↔
      ∃ ε : E,
        IsPrimitiveRoot ε (Nat.card E - 1) ∧
        FiniteField.IsNormalElement F ε ∧
        f.denom.eval ε ≠ 0 ∧
        IsPrimitiveRoot (f.eval (RingHom.id E) ε) (Nat.card E - 1) ∧
        FiniteField.IsNormalElement F (f.eval (RingHom.id E) ε) ∧
        Algebra.trace F E ε = a ∧
        Algebra.trace F E (f.eval (RingHom.id E) ε) = b := by
  rw [hasPrescribedTracePair_def]

/-- Admissible-pair predicate $(q, m) \in \mathcal{A}_p^n$: for every finite field $F$ of
characteristic $p$ and cardinality $q$, every degree-$m$ extension $E / F$, every
$f \in \mathcal{R}_{q^m}^n$, and all prescribed traces $a, b \in F$, there exists a primitive
normal pair $(\epsilon, f(\epsilon))$ with traces $(a, b)$. -/
def InAPn (p n q m : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [CharP F p], Fintype.card F = q →
    ∀ (E : Type) [Field E] [Finite E] [Algebra F E], Module.finrank F E = m →
      ∀ f : RatFunc E, InRqm n f → ∀ a b : F, HasPrescribedTracePair F f a b

/-- Propositional unfolding of `InAPn`. -/
theorem inAPn_def (p n q m : ℕ) :
    InAPn p n q m =
      (∀ (F : Type) [Field F] [Fintype F] [CharP F p], Fintype.card F = q →
        ∀ (E : Type) [Field E] [Finite E] [Algebra F E], Module.finrank F E = m →
          ∀ f : RatFunc E, InRqm n f → ∀ a b : F, HasPrescribedTracePair F f a b) := by
  rfl

end RationalAndPairs

/-! ### 2. Divisor Counts, Normalized Totients, and Polynomial Sieve Sets -/

section ArithmeticAndPoly

/-- Number $w(n)$ of distinct prime divisors of $n \in \mathbb{N}$. -/
def smallOmega (n : ℕ) : ℕ :=
  n.primeFactors.card

/-- Definitional unfolding of `smallOmega`. -/
theorem smallOmega_def (n : ℕ) : smallOmega n = n.primeFactors.card := by
  rfl

/-- Number $W(n)$ of square-free divisors of $n \in \mathbb{N}$. -/
def sqfreeDivCount (n : ℕ) : ℕ :=
  (n.divisors.filter Squarefree).card

/-- Definitional unfolding of `sqfreeDivCount`. -/
theorem sqfreeDivCount_def (n : ℕ) :
    sqfreeDivCount n = (n.divisors.filter Squarefree).card := by
  rfl

/-- Normalized Euler totient $\theta(e) = \varphi(e) / e$ for $e \in \mathbb{N}$. -/
noncomputable def theta (e : ℕ) : ℝ :=
  (e.totient : ℝ) / (e : ℝ)

/-- Definitional unfolding of `theta`. -/
theorem theta_def (e : ℕ) : theta e = (e.totient : ℝ) / (e : ℝ) := by
  rfl

/-- Number $w(g)$ of distinct monic irreducible divisors of $g \in F[X]$. -/
noncomputable def polySmallOmega {F : Type*} [Field F] (g : F[X]) : ℕ := by
  classical
  exact (g.monicDivisors.filter Irreducible).card

/-- Definitional unfolding of `polySmallOmega`. -/
theorem polySmallOmega_def {F : Type*} [Field F] (g : F[X]) :
    polySmallOmega g = by
      classical
      exact (g.monicDivisors.filter Irreducible).card := by
  rfl

/-- Number $W(g)$ of monic square-free divisors of $g \in F[X]$. -/
noncomputable def polySqfreeDivCount {F : Type*} [Field F] (g : F[X]) : ℕ := by
  classical
  exact (g.monicDivisors.filter Squarefree).card

/-- Definitional unfolding of `polySqfreeDivCount`. -/
theorem polySqfreeDivCount_def {F : Type*} [Field F] (g : F[X]) :
    polySqfreeDivCount g = by
      classical
      exact (g.monicDivisors.filter Squarefree).card := by
  rfl

/-- Normalized polynomial totient $\Theta(g) = \Phi(g) / |F|^{\deg g}$. -/
noncomputable def thetaPoly (F : Type*) [Field F] (g : F[X]) : ℝ :=
  (eulerTotient g : ℝ) / (Nat.card F : ℝ) ^ g.natDegree

/-- Definitional unfolding of `thetaPoly`. -/
theorem thetaPoly_def (F : Type*) [Field F] (g : F[X]) :
    thetaPoly F g = (eulerTotient g : ℝ) / (Nat.card F : ℝ) ^ g.natDegree := by
  rfl

/-- Polynomial Möbius function $\mu'(g)$: $(-1)^{w(g)}$ when $g$ is monic and square-free, and
$0$ otherwise. -/
noncomputable def polyMoebius {F : Type*} [Field F] (g : F[X]) : ℤ := by
  classical
  exact if g.Monic ∧ Squarefree g then (-1 : ℤ) ^ polySmallOmega g else 0

/-- Definitional unfolding of `polyMoebius`. -/
theorem polyMoebius_def {F : Type*} [Field F] (g : F[X]) :
    polyMoebius g = by
      classical
      exact if g.Monic ∧ Squarefree g then (-1 : ℤ) ^ polySmallOmega g else 0 := by
  rfl

/-- Finite set $G$ of monic irreducible divisors of $X^m - 1 \in F[X]$ not dividing $g$. -/
noncomputable def polyRemIrred {F : Type*} [Field F] (m : ℕ) (g : F[X]) : Finset F[X] := by
  classical
  exact (X ^ m - 1 : F[X]).monicDivisors.filter (fun h ↦ Irreducible h ∧ ¬ h ∣ g)

/-- Definitional unfolding of `polyRemIrred`. -/
theorem polyRemIrred_def {F : Type*} [Field F] (m : ℕ) (g : F[X]) :
    polyRemIrred m g = by
      classical
      exact (X ^ m - 1 : F[X]).monicDivisors.filter (fun h ↦ Irreducible h ∧ ¬ h ∣ g) := by
  rfl

@[simp]
theorem mem_polyRemIrred {F : Type*} [Field F] {m : ℕ} (hm : 0 < m) {g h : F[X]} :
    h ∈ polyRemIrred m g ↔ (h.Monic ∧ h ∣ X ^ m - 1) ∧ Irreducible h ∧ ¬ h ∣ g := by
  classical
  have hne : (X ^ m - 1 : F[X]) ≠ 0 := by simpa using X_pow_sub_C_ne_zero hm (1 : F)
  rw [polyRemIrred_def, Finset.mem_filter, mem_monicDivisors hne]

/-- Product of all monic irreducible divisors of $X^{m'} - 1 \in F[X]$ of degree strictly less than
$e$. -/
noncomputable def polyLowDegProd (F : Type*) [Field F] (m' e : ℕ) : F[X] := by
  classical
  exact ∏ h ∈ (X ^ m' - 1 : F[X]).monicDivisors.filter (fun h ↦ Irreducible h ∧ h.natDegree < e), h

/-- Definitional unfolding of `polyLowDegProd`. -/
theorem polyLowDegProd_def (F : Type*) [Field F] (m' e : ℕ) :
    polyLowDegProd F m' e = by
      classical
      exact ∏ h ∈ (X ^ m' - 1 : F[X]).monicDivisors.filter
        (fun h ↦ Irreducible h ∧ h.natDegree < e), h := by
  rfl

end ArithmeticAndPoly

/-! ### 3. Characters, $F$-Orders, and Indicator Sums -/

section CharactersAndIndicators

/-- Extension of a multiplicative character $\chi \in \widehat{E^\times}$ to $E$ setting
$\chi(0) = 1$ for the trivial character $\chi = 1$ and $\chi(0) = 0$ otherwise. -/
noncomputable def mulCharExt {E : Type*} [Field E] (χ : MulChar E ℂ) (x : E) : ℂ := by
  classical
  exact if χ = 1 then 1 else χ x

/-- Definitional unfolding of `mulCharExt`. -/
theorem mulCharExt_def {E : Type*} [Field E] (χ : MulChar E ℂ) (x : E) :
    mulCharExt χ x = by
      classical
      exact if χ = 1 then 1 else χ x := by
  rfl

@[simp]
theorem mulCharExt_one {E : Type*} [Field E] (x : E) :
    mulCharExt (1 : MulChar E ℂ) x = 1 := by
  classical
  simp [mulCharExt]

/-- For nontrivial $\chi \ne 1$, `mulCharExt χ x` agrees with `χ x` for all $x \in E$. -/
theorem mulCharExt_of_ne_one {E : Type*} [Field E] {χ : MulChar E ℂ} (hχ : χ ≠ 1) (x : E) :
    mulCharExt χ x = χ x := by
  classical
  simp [mulCharExt, hχ]

/-- At any nonzero element $x \in E$, `mulCharExt χ x` agrees with `χ x`. -/
theorem mulCharExt_of_ne_zero {E : Type*} [Field E] (χ : MulChar E ℂ) {x : E} (hx : x ≠ 0) :
    mulCharExt χ x = χ x := by
  classical
  by_cases hχ : χ = 1
  · subst hχ
    rw [mulCharExt_one, MulChar.one_apply (isUnit_iff_ne_zero.mpr hx)]
  · exact mulCharExt_of_ne_one hχ x

private noncomputable def annihilatorIdeal (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] (ψ : AddChar E ℂ) : Ideal F[X] where
  carrier := {f : F[X] | ∀ β : E, ψ (Polynomial.aeval (FiniteField.frobeniusLinearMap F E) f β) = 1}
  zero_mem' β := by simp
  add_mem' {a b} ha hb β := by
    simp only [map_add, LinearMap.add_apply, AddChar.map_add_eq_mul]
    rw [ha β, hb β, one_mul]
  smul_mem' r {a} ha β := by
    simp only [smul_eq_mul, mul_comm r a, map_mul, mul_apply_eq_comp]
    exact ha _

private lemma X_pow_finrank_sub_one_mem_annihilatorIdeal (F : Type*) {E : Type*} [Field F]
    [Fintype F] [Field E] [Finite E] [Algebra F E] (ψ : AddChar E ℂ) :
    (X ^ Module.finrank F E - 1 : F[X]) ∈ annihilatorIdeal F ψ := by
  intro β
  have hmin : minpoly F (FiniteField.frobeniusLinearMap F E) = X ^ Module.finrank F E - 1 :=
    FiniteField.minpoly_frobeniusLinearMap F E
  rw [← hmin, minpoly.aeval, LinearMap.zero_apply, AddChar.map_zero_eq_one]

/-- The $F$-order of an additive character $\psi \in \widehat{E}$: the unique monic generator of
the annihilator ideal of $\psi$ under the Frobenius $F[X]$-action on $E$. -/
noncomputable def charFqOrder (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] (ψ : AddChar E ℂ) : F[X] :=
  let _ := Classical.decEq F
  normalize (Submodule.IsPrincipal.generator (annihilatorIdeal F ψ))

/-- The $F$-order `charFqOrder F ψ` of any additive character $\psi \in \widehat{E}$ is monic. -/
theorem charFqOrder_monic (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] (ψ : AddChar E ℂ) :
    (charFqOrder F ψ).Monic := by
  let _ := Classical.decEq F
  have hmem : (X ^ Module.finrank F E - 1 : F[X]) ∈ annihilatorIdeal F ψ :=
    X_pow_finrank_sub_one_mem_annihilatorIdeal F ψ
  have hne : (annihilatorIdeal F ψ) ≠ ⊥ := by
    intro hbot
    rw [hbot] at hmem
    exact X_pow_sub_C_ne_zero Module.finrank_pos (1 : F) (Ideal.mem_bot.mp hmem)
  have hgen : Submodule.IsPrincipal.generator (annihilatorIdeal F ψ) ≠ 0 := by
    intro h0
    apply hne
    rw [← Ideal.span_singleton_generator (annihilatorIdeal F ψ), h0, Ideal.span_singleton_zero]
  exact monic_normalize hgen

/-- A polynomial $f \in F[X]$ is divisible by `charFqOrder F ψ` iff $\psi(f(\phi)(\beta)) = 1$ for
all $\beta \in E$. -/
theorem charFqOrder_dvd_iff {F : Type*} {E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {ψ : AddChar E ℂ} {f : F[X]} :
    charFqOrder F ψ ∣ f ↔
      ∀ β : E, ψ (Polynomial.aeval (FiniteField.frobeniusLinearMap F E) f β) = 1 := by
  let _ := Classical.decEq F
  have hdvd : charFqOrder F ψ ∣ f ↔ f ∈ annihilatorIdeal F ψ := by
    rw [charFqOrder, normalize_dvd_iff, ← Ideal.mem_span_singleton,
      Ideal.span_singleton_generator]
  exact hdvd

/-- Every additive character $\psi \in \widehat{E}$ has $F$-order dividing $X^{[E : F]} - 1$. -/
theorem charFqOrder_dvd_X_pow_finrank_sub_one (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] (ψ : AddChar E ℂ) :
    charFqOrder F ψ ∣ X ^ Module.finrank F E - 1 :=
  charFqOrder_dvd_iff.mpr (X_pow_finrank_sub_one_mem_annihilatorIdeal F ψ)

/-- The $F$-order `charFqOrder F ψ` equals $1$ iff $\psi$ is the trivial character. -/
theorem charFqOrder_eq_one_iff {F : Type*} {E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] {ψ : AddChar E ℂ} :
    charFqOrder F ψ = 1 ↔ ψ = 1 := by
  rw [← (charFqOrder_monic F ψ).isUnit_iff, isUnit_iff_dvd_one]
  constructor
  · intro h
    ext β
    have h1 := charFqOrder_dvd_iff.mp h β
    simpa using h1
  · intro h
    rw [charFqOrder_dvd_iff]
    intro β
    simp [h]

/-- Characteristic indicator sum $\rho_e$ for multiplicatively $e$-free elements of $E$. -/
noncomputable def eFreeChar (E : Type*) [Field E] [Fintype E] (e : ℕ) (x : E) : ℂ := by
  classical
  let _ : Fintype (MulChar E ℂ) := Fintype.ofFinite _
  exact (theta e : ℂ) * ∑ d ∈ e.divisors,
    ((ArithmeticFunction.moebius d : ℂ) / (d.totient : ℂ)) *
      ∑ χ : MulChar E ℂ with orderOf χ = d, mulCharExt χ x

/-- Definitional unfolding of `eFreeChar`. -/
theorem eFreeChar_def (E : Type*) [Field E] [Fintype E] (e : ℕ) (x : E) :
    eFreeChar E e x = by
      classical
      let _ : Fintype (MulChar E ℂ) := Fintype.ofFinite _
      exact (theta e : ℂ) * ∑ d ∈ e.divisors,
        ((ArithmeticFunction.moebius d : ℂ) / (d.totient : ℂ)) *
          ∑ χ : MulChar E ℂ with orderOf χ = d, mulCharExt χ x := by
  rfl

/-- Repaired characteristic indicator sum $\eta_g$ for additively $g$-free elements of $E / F$,
summing $\mu'(h) / \Phi(h)$ over monic divisors $h \mid g$. -/
noncomputable def gFreeChar (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] (g : F[X]) (x : E) : ℂ := by
  classical
  let _ : Fintype (AddChar E ℂ) := Fintype.ofFinite _
  exact (thetaPoly F g : ℂ) * ∑ h ∈ g.monicDivisors,
    ((polyMoebius h : ℂ) / (eulerTotient h : ℂ)) *
      ∑ ψ : AddChar E ℂ with charFqOrder F ψ = h, ψ x

/-- Definitional unfolding of `gFreeChar`. -/
theorem gFreeChar_def (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] (g : F[X]) (x : E) :
    gFreeChar F g x = by
      classical
      let _ : Fintype (AddChar E ℂ) := Fintype.ofFinite _
      exact (thetaPoly F g : ℂ) * ∑ h ∈ g.monicDivisors,
        ((polyMoebius h : ℂ) / (eulerTotient h : ℂ)) *
          ∑ ψ : AddChar E ℂ with charFqOrder F ψ = h, ψ x := by
  rfl

/-- Literal printed character sum for $\eta_g$, where $\mu'(g) / \Phi(g)$ appears inside the sum
over monic divisors $h \mid g$ instead of $\mu'(h) / \Phi(h)$. -/
noncomputable def gFreeCharLiteral (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] (g : F[X]) (x : E) : ℂ := by
  classical
  let _ : Fintype (AddChar E ℂ) := Fintype.ofFinite _
  exact (thetaPoly F g : ℂ) * ∑ h ∈ g.monicDivisors,
    ((polyMoebius g : ℂ) / (eulerTotient g : ℂ)) *
      ∑ ψ : AddChar E ℂ with charFqOrder F ψ = h, ψ x

/-- Definitional unfolding of `gFreeCharLiteral`. -/
theorem gFreeCharLiteral_def (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] (g : F[X]) (x : E) :
    gFreeCharLiteral F g x = by
      classical
      let _ : Fintype (AddChar E ℂ) := Fintype.ofFinite _
      exact (thetaPoly F g : ℂ) * ∑ h ∈ g.monicDivisors,
        ((polyMoebius g : ℂ) / (eulerTotient g : ℂ)) *
          ∑ ψ : AddChar E ℂ with charFqOrder F ψ = h, ψ x := by
  rfl

/-- Canonical additive character $\bar{\psi}$ on a field $F$ of characteristic $p$. -/
noncomputable def canonAddChar (p : ℕ) [NeZero p] (F : Type*) [Field F] [CharP F p] :
    AddChar F ℂ :=
  FiniteField.traceAddChar p F

/-- Definitional unfolding of `canonAddChar`. -/
theorem canonAddChar_def (p : ℕ) [NeZero p] (F : Type*) [Field F] [CharP F p] :
    canonAddChar p F = FiniteField.traceAddChar p F := by
  rfl

@[simp]
theorem canonAddChar_apply (p : ℕ) [NeZero p] (F : Type*) [Field F] [CharP F p] (x : F) :
    canonAddChar p F x = FiniteField.traceAddChar p F x := by
  rfl

/-- Canonical additive character $\widehat{\psi}$ on an extension field $E$ of characteristic
$p$. -/
noncomputable def canonExtAddChar (p : ℕ) [NeZero p] (E : Type*) [Field E] [CharP E p] :
    AddChar E ℂ :=
  FiniteField.traceAddChar p E

/-- Definitional unfolding of `canonExtAddChar`. -/
theorem canonExtAddChar_def (p : ℕ) [NeZero p] (E : Type*) [Field E] [CharP E p] :
    canonExtAddChar p E = FiniteField.traceAddChar p E := by
  rfl

@[simp]
theorem canonExtAddChar_apply (p : ℕ) [NeZero p] (E : Type*) [Field E] [CharP E p] (x : E) :
    canonExtAddChar p E x = FiniteField.traceAddChar p E x := by
  rfl

/-- Characteristic indicator sum $\tau_a$ for elements of $E$ with relative trace $a \in F$. -/
noncomputable def traceChar (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] (a : F) (x : E) : ℂ := by
  classical
  let _ : Fintype (AddChar F ℂ) := Fintype.ofFinite _
  exact (Fintype.card F : ℂ)⁻¹ * ∑ ψ : AddChar F ℂ, ψ (Algebra.trace F E x - a)

/-- Definitional unfolding of `traceChar`. -/
theorem traceChar_def (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] (a : F) (x : E) :
    traceChar F a x = by
      classical
      let _ : Fintype (AddChar F ℂ) := Fintype.ofFinite _
      exact (Fintype.card F : ℂ)⁻¹ * ∑ ψ : AddChar F ℂ, ψ (Algebra.trace F E x - a) := by
  rfl

end CharactersAndIndicators

/-! ### 4. Excluded Set, Counting Function, and Character Sum -/

section CountingAndCharSum

/-- Excluded set $S$ containing $0$ together with all zeros and finite poles of $f \in E(X)$. -/
noncomputable def exclSet (E : Type*) [Field E] [Fintype E] (f : RatFunc E) : Finset E := by
  classical
  exact Finset.univ.filter fun ε : E ↦ ε = 0 ∨ f.num.eval ε = 0 ∨ f.denom.eval ε = 0

/-- Definitional unfolding of `exclSet`. -/
theorem exclSet_def (E : Type*) [Field E] [Fintype E] (f : RatFunc E) :
    exclSet E f = by
      classical
      exact Finset.univ.filter fun ε : E ↦ ε = 0 ∨ f.num.eval ε = 0 ∨ f.denom.eval ε = 0 := by
  rfl

@[simp]
theorem mem_exclSet {E : Type*} [Field E] [Fintype E] {f : RatFunc E} {ε : E} :
    ε ∈ exclSet E f ↔ ε = 0 ∨ f.num.eval ε = 0 ∨ f.denom.eval ε = 0 := by
  classical
  simp [exclSet_def]

/-- Pair count $N_{f,a,b}(e_1, e_2, g_1, g_2)$: number of $\epsilon \in E \setminus S$ such that
$\epsilon$ is $e_1$-free and $g_1$-free, $f(\epsilon)$ is $e_2$-free and $g_2$-free,
$\mathrm{Tr}_{E/F}(\epsilon) = a$, and $\mathrm{Tr}_{E/F}(f(\epsilon)) = b$. -/
noncomputable def countPairs (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] (f : RatFunc E) (a b : F)
    (e₁ e₂ : ℕ) (g₁ g₂ : F[X]) : ℕ := by
  classical
  exact (Finset.univ.filter fun ε : E ↦
    ε ∉ exclSet E f ∧
    PaperLib.FiniteField.IsMFree e₁ ε ∧
    PaperLib.FiniteField.IsGFree F g₁ ε ∧
    PaperLib.FiniteField.IsMFree e₂ (f.eval (RingHom.id E) ε) ∧
    PaperLib.FiniteField.IsGFree F g₂ (f.eval (RingHom.id E) ε) ∧
    Algebra.trace F E ε = a ∧
    Algebra.trace F E (f.eval (RingHom.id E) ε) = b).card

/-- Definitional unfolding of `countPairs`. -/
theorem countPairs_def (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] (f : RatFunc E) (a b : F)
    (e₁ e₂ : ℕ) (g₁ g₂ : F[X]) :
    countPairs F f a b e₁ e₂ g₁ g₂ = by
      classical
      exact (Finset.univ.filter fun ε : E ↦
        ε ∉ exclSet E f ∧
        PaperLib.FiniteField.IsMFree e₁ ε ∧
        PaperLib.FiniteField.IsGFree F g₁ ε ∧
        PaperLib.FiniteField.IsMFree e₂ (f.eval (RingHom.id E) ε) ∧
        PaperLib.FiniteField.IsGFree F g₂ (f.eval (RingHom.id E) ε) ∧
        Algebra.trace F E ε = a ∧
        Algebra.trace F E (f.eval (RingHom.id E) ε) = b).card := by
  rfl

/-- Character sum $\chi_{f,a,b}(\chi_1, \chi_2, \psi_1, \psi_2)$ associated with multiplicative
characters $\chi_1, \chi_2 \in \widehat{E^\times}$ and additive characters
$\psi_1, \psi_2 \in \widehat{E}$. -/
noncomputable def charSum (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] (f : RatFunc E) (a b : F)
    (χ₁ χ₂ : MulChar E ℂ) (ψ₁ ψ₂ : AddChar E ℂ) : ℂ := by
  classical
  let _ : Fintype (AddChar F ℂ) := Fintype.ofFinite _
  exact ∑ ε ∈ Finset.univ \ exclSet E f,
    mulCharExt χ₁ ε * mulCharExt χ₂ (f.eval (RingHom.id E) ε) *
      ψ₁ ε * ψ₂ (f.eval (RingHom.id E) ε) *
      (∑ ψ : AddChar F ℂ, ψ (Algebra.trace F E ε - a)) *
      (∑ ψ' : AddChar F ℂ, ψ' (Algebra.trace F E (f.eval (RingHom.id E) ε) - b))

/-- Definitional unfolding of `charSum`. -/
theorem charSum_def (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] (f : RatFunc E) (a b : F)
    (χ₁ χ₂ : MulChar E ℂ) (ψ₁ ψ₂ : AddChar E ℂ) :
    charSum F f a b χ₁ χ₂ ψ₁ ψ₂ = by
      classical
      let _ : Fintype (AddChar F ℂ) := Fintype.ofFinite _
      exact ∑ ε ∈ Finset.univ \ exclSet E f,
        mulCharExt χ₁ ε * mulCharExt χ₂ (f.eval (RingHom.id E) ε) *
          ψ₁ ε * ψ₂ (f.eval (RingHom.id E) ε) *
          (∑ ψ : AddChar F ℂ, ψ (Algebra.trace F E ε - a)) *
          (∑ ψ' : AddChar F ℂ, ψ' (Algebra.trace F E (f.eval (RingHom.id E) ε) - b)) := by
  rfl

end CountingAndCharSum

end Papers.arxiv_2405_19068
