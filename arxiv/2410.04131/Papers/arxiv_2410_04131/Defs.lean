module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaikishan, Sneh Lata, Dinesh Singh, "A
   several variables Kowalski-S\lodkowski theorem for topological spaces", arXiv:2410.04131,
   https://arxiv.org/abs/2410.04131. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskAlgebra
public import PaperLib.Analysis.Complex.DiskSpace.QuasiRadialLimit
public import PaperLib.Analysis.CoronaCauchyBeltrami.HardyBoundary
public import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardy
public import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardySpace
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Definitions for the Several-Variables Kowalski–Słodkowski Theorem (`arXiv:2410.04131`)

This module formalizes the foundational definitions and carrier structures of
Jaikishan, Sneh Lata, and Dinesh Singh, *"A several variables Kowalski-Słodkowski theorem for
topological spaces"* (`arXiv:2410.04131`):

1. **Multivariate $\mathcal{A}$-valued polynomials $\mathcal{P}_n^{\mathcal{A}}$**
   (`KS-several-variables-3.tex`, Section 3, lines 275–287):
   - Multi-index monomial power `multiPow z α = ∏ i, z i ^ α i`.
   - Formal $\mathcal{A}$-valued polynomials `AMvPoly n A := AddMonoidAlgebra A (Fin n →₀ ℕ)` over
     any (not necessarily commutative) unital $\mathbb{C}$-algebra `A`.
   - Point evaluation algebra homomorphism `evalAMvPoly z : AMvPoly n A →ₐ[ℂ] A`.
   - Constant embedding `constAMvPoly : A →ₐ[ℂ] AMvPoly n A`, coordinate polynomials
     `coordAMvPoly A i` ($r_i(z) = z_i e$), monomial polynomials `monomialAMvPoly A α`
     ($z^\alpha e$), and scalar polynomial embedding
     `scalarAMvPoly A : MvPolynomial (Fin n) ℂ →ₐ[ℂ] AMvPoly n A` ($p \mapsto p(z) e$).
   - Continuity of polynomial evaluation `continuous_evalAMvPoly`, continuous-map algebra morphism
     `evalAMvPolyOnContinuousMap K : AMvPoly n A →ₐ[ℂ] C(K, A)`, and the function subalgebra
     `polyOnSubalgebra D A : Subalgebra ℂ (D → A)`.
2. **Zeros of polynomials and the polynomial convex hull $\widehat{D}$**
   (`KS-several-variables-3.tex`, Section 3, lines 286, 292–296):
   - Zero predicate `HasZeroIn D p` (`∃ z ∈ D, evalAMvPoly z p = 0`).
   - Polynomial convex hull `polynomialConvexHull D`, together with closedness
     `isClosed_polynomialConvexHull` and inclusion `subset_polynomialConvexHull_of_isBounded`
     ($D \subseteq \widehat{D}$).
3. **Outer functions in Hardy spaces $H^p(\mathbb{D})$ ($0 < p < \infty$)**
   (`KS-several-variables-3.tex`, Sections 1–2, lines 107, 183, 233):
   - `IsOuterDiskHardy` on `Complex.DiskHardySpace p`, complementing `Complex.IsOuterElement` on
     `Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)` ($p = \infty$).
-/

public section

open Filter Function MeasureTheory Metric Set Topology

namespace Papers.arxiv_2410_04131

/-! ### 1. Multi-Index Powers and $\mathcal{A}$-Valued Polynomials $\mathcal{P}_n^{\mathcal{A}}$ -/

/-- Multi-index power $z^\alpha = z_1^{\alpha_1} \cdots z_n^{\alpha_n}$ for
$z \in \mathbb{C}^n$ (`Fin n → ℂ`) and $\alpha \in \mathbb{Z}^+(n)$ (`Fin n →₀ ℕ`). -/
def multiPow {n : ℕ} (z : Fin n → ℂ) (α : Fin n →₀ ℕ) : ℂ :=
  ∏ i : Fin n, z i ^ α i

theorem multiPow_def {n : ℕ} (z : Fin n → ℂ) (α : Fin n →₀ ℕ) :
    multiPow z α = ∏ i : Fin n, z i ^ α i := by
  rfl

@[simp, grind =]
theorem multiPow_zero {n : ℕ} (z : Fin n → ℂ) :
    multiPow z 0 = 1 := by
  simp [multiPow]

@[simp, grind =]
theorem multiPow_add {n : ℕ} (z : Fin n → ℂ) (α β : Fin n →₀ ℕ) :
    multiPow z (α + β) = multiPow z α * multiPow z β := by
  simp only [multiPow, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]

@[simp, grind =]
theorem multiPow_single {n : ℕ} (z : Fin n → ℂ) (i : Fin n) (k : ℕ) :
    multiPow z (Finsupp.single i k) = z i ^ k := by
  rw [multiPow, Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    rw [Finsupp.single_eq_of_ne hji, pow_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

@[simp]
theorem multiPow_zero_point {n : ℕ} {α : Fin n →₀ ℕ} (hα : α ≠ 0) :
    multiPow (0 : Fin n → ℂ) α = 0 := by
  have ⟨i, hi⟩ : ∃ i : Fin n, α i ≠ 0 := by
    by_contra! h
    exact hα (Finsupp.ext h)
  rw [multiPow]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi)

theorem continuous_multiPow {n : ℕ} (α : Fin n →₀ ℕ) :
    Continuous (fun z : Fin n → ℂ ↦ multiPow z α) := by
  unfold multiPow
  fun_prop

/-- The $\mathbb{C}$-algebra $\mathcal{P}_n^{\mathcal{A}}$ of $\mathcal{A}$-valued polynomials in
$n$ complex variables, represented as `AddMonoidAlgebra A (Fin n →₀ ℕ)` for any unital
$\mathbb{C}$-algebra `A`. -/
abbrev AMvPoly (n : ℕ) (A : Type*) [Semiring A] :=
  AddMonoidAlgebra A (Fin n →₀ ℕ)

section EvalAMvPoly

variable {n : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]

/-- Multiplicative homomorphism `Multiplicative (Fin n →₀ ℕ) →* A` sending `α` to `z^α • 1`. -/
private noncomputable def multiPowHom (z : Fin n → ℂ) :
    Multiplicative (Fin n →₀ ℕ) →* A where
  toFun α := multiPow z (Multiplicative.toAdd α) • (1 : A)
  map_one' := by simp
  map_mul' α β := by
    simp only [toAdd_mul, multiPow_add, mul_smul, Algebra.mul_smul_comm, mul_one]
    rw [smul_comm]

/-- Point evaluation $\mathcal{P}_n^{\mathcal{A}} \to \mathcal{A}$, $p \mapsto p(z)$, as a unital
$\mathbb{C}$-algebra homomorphism. -/
noncomputable def evalAMvPoly (z : Fin n → ℂ) : AMvPoly n A →ₐ[ℂ] A :=
  AddMonoidAlgebra.liftNCAlgHom (AlgHom.id ℂ A) (multiPowHom z) fun a α ↦ by
    simp [Commute, SemiconjBy, multiPowHom, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]

theorem evalAMvPoly_def (z : Fin n → ℂ) (p : AMvPoly n A) :
    evalAMvPoly z p = p.coeff.sum (fun α a ↦ multiPow z α • a) := by
  change AddMonoidAlgebra.liftNC (AlgHom.id ℂ A : A →+ A) (multiPowHom z) p = _
  simp only [AddMonoidAlgebra.liftNC, multiPowHom, Finsupp.sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp [Algebra.mul_smul_comm]

@[simp, grind =]
theorem evalAMvPoly_single (z : Fin n → ℂ) (α : Fin n →₀ ℕ) (a : A) :
    evalAMvPoly z (AddMonoidAlgebra.single α a : AMvPoly n A) = multiPow z α • a := by
  rw [evalAMvPoly_def]
  simp [AddMonoidAlgebra.coeff_single]

/-- Embedding of constant elements $a \in \mathcal{A}$ into $\mathcal{P}_n^{\mathcal{A}}$. -/
noncomputable def constAMvPoly : A →ₐ[ℂ] AMvPoly n A where
  toFun a := AddMonoidAlgebra.single 0 a
  map_one' := rfl
  map_mul' a b := by
    simp [AddMonoidAlgebra.single_mul_single]
  map_zero' := by simp
  map_add' a b := by simp [AddMonoidAlgebra.single_add]
  commutes' _ := rfl

theorem constAMvPoly_def (a : A) :
    constAMvPoly (n := n) a = AddMonoidAlgebra.single 0 a := by
  rfl

@[simp, grind =]
theorem evalAMvPoly_constAMvPoly (z : Fin n → ℂ) (a : A) :
    evalAMvPoly z (constAMvPoly a) = a := by
  rw [constAMvPoly_def, evalAMvPoly_single, multiPow_zero, one_smul]

end EvalAMvPoly

/-- Monomial $z^\alpha e \in \mathcal{P}_n^{\mathcal{A}}$ for $\alpha \in \mathbb{Z}^+(n)$. -/
noncomputable def monomialAMvPoly {n : ℕ} (A : Type*) [Ring A] (α : Fin n →₀ ℕ) :
    AMvPoly n A :=
  AddMonoidAlgebra.single α (1 : A)

/-- The $i$-th coordinate polynomial $r_i(z) = z_i e \in \mathcal{P}_n^{\mathcal{A}}$
(`KS-several-variables-3.tex`, line 343). -/
noncomputable def coordAMvPoly {n : ℕ} (A : Type*) [Ring A] (i : Fin n) :
    AMvPoly n A :=
  monomialAMvPoly A (Finsupp.single i 1)

section EvalAMvPolyApi

variable {n : ℕ} {A : Type*} [Ring A]

theorem monomialAMvPoly_def (α : Fin n →₀ ℕ) :
    monomialAMvPoly A α = AddMonoidAlgebra.single α (1 : A) := by
  rfl

@[simp, grind =]
theorem evalAMvPoly_monomialAMvPoly [Algebra ℂ A] (z : Fin n → ℂ) (α : Fin n →₀ ℕ) :
    evalAMvPoly z (monomialAMvPoly A α) = multiPow z α • (1 : A) := by
  rw [monomialAMvPoly_def, evalAMvPoly_single]

@[simp]
theorem monomialAMvPoly_zero :
    monomialAMvPoly A (0 : Fin n →₀ ℕ) = 1 := by
  rfl

theorem monomialAMvPoly_add (α β : Fin n →₀ ℕ) :
    monomialAMvPoly A (α + β) = monomialAMvPoly A α * monomialAMvPoly A β := by
  simp [monomialAMvPoly_def, AddMonoidAlgebra.single_mul_single]

theorem single_eq_constAMvPoly_mul_monomialAMvPoly [Algebra ℂ A] (α : Fin n →₀ ℕ) (a : A) :
    (AddMonoidAlgebra.single α a : AMvPoly n A) = constAMvPoly a * monomialAMvPoly A α := by
  simp [constAMvPoly_def, monomialAMvPoly_def, AddMonoidAlgebra.single_mul_single]

theorem coordAMvPoly_def (i : Fin n) :
    coordAMvPoly A i = monomialAMvPoly A (Finsupp.single i 1) := by
  rfl

@[simp, grind =]
theorem evalAMvPoly_coordAMvPoly [Algebra ℂ A] (z : Fin n → ℂ) (i : Fin n) :
    evalAMvPoly z (coordAMvPoly A i) = z i • (1 : A) := by
  rw [coordAMvPoly_def, evalAMvPoly_monomialAMvPoly, multiPow_single, pow_one]

/-- Monomials $z^\alpha e$ are central in $\mathcal{P}_n^{\mathcal{A}}$. -/
theorem commute_monomialAMvPoly (α : Fin n →₀ ℕ) (p : AMvPoly n A) :
    Commute (monomialAMvPoly A α) p := by
  rw [Commute, SemiconjBy]
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g ihf ihg =>
    rw [mul_add, add_mul, ihf, ihg]
  | single β b =>
    change AddMonoidAlgebra.single α (1 : A) * AddMonoidAlgebra.single β b =
      AddMonoidAlgebra.single β b * AddMonoidAlgebra.single α (1 : A)
    simp [AddMonoidAlgebra.single_mul_single, add_comm]

/-- Coordinate polynomials $z_i e$ commute with each other in $\mathcal{P}_n^{\mathcal{A}}$. -/
theorem commute_coordAMvPoly (i j : Fin n) :
    Commute (coordAMvPoly A i) (coordAMvPoly A j) :=
  commute_monomialAMvPoly (Finsupp.single i 1) (coordAMvPoly A j)

/-- Decomposition of any monomial $z^\alpha e$ into a product of coordinate powers
$\prod_{i=1}^n (z_i e)^{\alpha_i}$ (`KS-several-variables-3.tex`, line 343). -/
theorem monomialAMvPoly_eq_listProd_coordAMvPoly_pow (α : Fin n →₀ ℕ) :
    monomialAMvPoly A α = ((List.finRange n).map fun i ↦ coordAMvPoly A i ^ α i).prod := by
  have hpow (i : Fin n) (k : ℕ) :
      coordAMvPoly A i ^ k = monomialAMvPoly A (Finsupp.single i k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, coordAMvPoly_def, ← monomialAMvPoly_add, ← Finsupp.single_add]
  have hlist (l : List (Fin n)) :
      (l.map fun i ↦ coordAMvPoly A i ^ α i).prod =
        monomialAMvPoly A (l.map fun i ↦ Finsupp.single i (α i)).sum := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons, List.prod_cons, ih, hpow, ← monomialAMvPoly_add,
        List.map_cons, List.sum_cons]
  rw [hlist]
  congr 1
  have hsum : ((List.finRange n).map fun i ↦ Finsupp.single i (α i)).sum =
      ∑ i : Fin n, Finsupp.single i (α i) := by
    change ((List.finRange n).map fun i ↦ Finsupp.single i (α i)).sum =
      (Multiset.map (fun i ↦ Finsupp.single i (α i)) (List.finRange n : Multiset (Fin n))).sum
    simp
  rw [hsum]
  ext j
  simp

end EvalAMvPolyApi

/-- Embedding of scalar polynomials $p \in \mathcal{P}_n$ (`MvPolynomial (Fin n) ℂ`) into
$\mathcal{P}_n^{\mathcal{A}}$ via $p_1(z) = p(z) e$ (`KS-several-variables-3.tex`, line 351). -/
noncomputable def scalarAMvPoly {n : ℕ} (A : Type*) [Ring A] [Algebra ℂ A] :
    MvPolynomial (Fin n) ℂ →ₐ[ℂ] AMvPoly n A :=
  AddMonoidAlgebra.liftNCAlgHom (Algebra.ofId ℂ (AMvPoly n A))
    { toFun := fun α ↦ monomialAMvPoly A (Multiplicative.toAdd α)
      map_one' := monomialAMvPoly_zero
      map_mul' := fun α β ↦ monomialAMvPoly_add (Multiplicative.toAdd α) (Multiplicative.toAdd β) }
    fun _ α ↦ (commute_monomialAMvPoly (Multiplicative.toAdd α) _).symm

/-- The subalgebra of $\mathcal{A}$-valued polynomial functions on $D \subseteq \mathbb{C}^n$ inside
$\mathcal{F}(D, \mathcal{A}) = (D \to A)$ (`KS-several-variables-3.tex`, line 374). -/
noncomputable def evalAMvPolyOnAlgHom {n : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    (D : Set (Fin n → ℂ)) : AMvPoly n A →ₐ[ℂ] (D → A) :=
  AlgHom.pi (fun z : D ↦ evalAMvPoly z.1)

/-- The subalgebra of $\mathcal{A}$-valued polynomial functions on $D \subseteq \mathbb{C}^n$ inside
$\mathcal{F}(D, \mathcal{A}) = (D \to A)$ (`KS-several-variables-3.tex`, line 374). -/
noncomputable def polyOnSubalgebra {n : ℕ} (D : Set (Fin n → ℂ)) (A : Type*)
    [Ring A] [Algebra ℂ A] : Subalgebra ℂ (D → A) :=
  (evalAMvPolyOnAlgHom D).range

section ScalarAndSubalgebraApi

variable {n : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]

theorem scalarAMvPoly_single (α : Fin n →₀ ℕ) (c : ℂ) :
    scalarAMvPoly A (MvPolynomial.monomial α c) =
      AddMonoidAlgebra.single α (algebraMap ℂ A c) := by
  change AddMonoidAlgebra.liftNC (Algebra.ofId ℂ (AMvPoly n A) : ℂ →+ AMvPoly n A) _
    (AddMonoidAlgebra.single α c) = _
  rw [AddMonoidAlgebra.liftNC_single]
  change algebraMap ℂ (AMvPoly n A) c * AddMonoidAlgebra.single α (1 : A) = _
  rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    AddMonoidAlgebra.smul_single, Algebra.algebraMap_eq_smul_one]

@[simp, grind =]
theorem scalarAMvPoly_X (i : Fin n) :
    scalarAMvPoly A (MvPolynomial.X i) = coordAMvPoly A i := by
  change scalarAMvPoly A (MvPolynomial.monomial (Finsupp.single i 1) 1) = coordAMvPoly A i
  rw [scalarAMvPoly_single, map_one]
  rfl

theorem scalarAMvPoly_C (c : ℂ) :
    scalarAMvPoly A (MvPolynomial.C c : MvPolynomial (Fin n) ℂ) =
      algebraMap ℂ (AMvPoly n A) c :=
  (scalarAMvPoly A).commutes c

@[simp, grind =]
theorem evalAMvPoly_scalarAMvPoly (z : Fin n → ℂ) (p : MvPolynomial (Fin n) ℂ) :
    evalAMvPoly z (scalarAMvPoly A p) = MvPolynomial.eval z p • (1 : A) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp [Algebra.algebraMap_eq_smul_one]
  | add p q ihp ihq =>
    simp [map_add, ihp, ihq, add_smul]
  | mul_X p i ih =>
    simp only [map_mul, ih, scalarAMvPoly_X, evalAMvPoly_coordAMvPoly, MvPolynomial.eval_X,
      Algebra.mul_smul_comm, mul_one, mul_smul]
    rw [smul_comm]

/-- Every $\mathbb{C}$-algebra homomorphism $\Lambda : \mathcal{P}_n^{\mathcal{A}} \to \mathbb{C}$
factors through a unital character $\phi = \Lambda \circ \mathrm{constAMvPoly}$ on $\mathcal{A}$ and
the coordinate vector $w_i = \Lambda(z_i e)$: $\Lambda(p) = \phi(p(w))$
(`KS-several-variables-3.tex`, lines 343–349). -/
theorem algHom_amvPoly_eq_comp_evalAMvPoly (Λ : AMvPoly n A →ₐ[ℂ] ℂ) (p : AMvPoly n A) :
    Λ p = (Λ.comp constAMvPoly) (evalAMvPoly (fun i : Fin n ↦ Λ (coordAMvPoly A i)) p) := by
  let w : Fin n → ℂ := fun i ↦ Λ (coordAMvPoly A i)
  let φ : A →ₐ[ℂ] ℂ := Λ.comp constAMvPoly
  have hmono (α : Fin n →₀ ℕ) : Λ (monomialAMvPoly A α) = multiPow w α := by
    rw [monomialAMvPoly_eq_listProd_coordAMvPoly_pow, map_list_prod, List.map_map, multiPow_def]
    have hfin : (∏ i : Fin n, w i ^ α i) =
        ((List.finRange n).map fun i ↦ w i ^ α i).prod := by
      change (Multiset.map (fun i ↦ w i ^ α i) (List.finRange n : Multiset (Fin n))).prod = _
      simp
    rw [hfin]
    congr 1
    refine List.map_congr_left fun i _ ↦ ?_
    simp [w]
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g ihf ihg =>
    rw [map_add, map_add, map_add, ihf, ihg]
  | single α a =>
    rw [evalAMvPoly_single, map_smul, smul_eq_mul,
      single_eq_constAMvPoly_mul_monomialAMvPoly, map_mul, hmono]
    change Λ (constAMvPoly a) * multiPow w α = multiPow w α * φ a
    dsimp [φ]
    ring

@[simp, grind =]
theorem evalAMvPolyOnAlgHom_apply (D : Set (Fin n → ℂ)) (p : AMvPoly n A) (z : D) :
    evalAMvPolyOnAlgHom D p z = evalAMvPoly z.1 p := by
  rfl

theorem mem_polyOnSubalgebra_iff {D : Set (Fin n → ℂ)} {f : D → A} :
    f ∈ polyOnSubalgebra D A ↔ ∃ p : AMvPoly n A, ∀ z : D, f z = evalAMvPoly z.1 p := by
  change (∃ p : AMvPoly n A, evalAMvPolyOnAlgHom D p = f) ↔ _
  simp [funext_iff, eq_comm]

end ScalarAndSubalgebraApi

section NormedEvalAMvPoly

variable {n : ℕ} {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- Evaluating an $\mathcal{A}$-valued polynomial $p \in \mathcal{P}_n^{\mathcal{A}}$ defines a
continuous map $\mathbb{C}^n \to \mathcal{A}$. -/
theorem continuous_evalAMvPoly (p : AMvPoly n A) :
    Continuous (fun z : Fin n → ℂ ↦ evalAMvPoly z p) := by
  have h : (fun z : Fin n → ℂ ↦ evalAMvPoly z p) =
      fun z ↦ ∑ α ∈ p.coeff.support, multiPow z α • p.coeff α := by
    ext z
    simp [evalAMvPoly_def, Finsupp.sum]
  rw [h]
  have hc (α : Fin n →₀ ℕ) : Continuous (fun z : Fin n → ℂ ↦ multiPow z α • p.coeff α) :=
    (continuous_multiPow α).smul continuous_const
  fun_prop

/-- Realization of $\mathcal{P}_n^{\mathcal{A}}$ inside the continuous-function algebra
$C(K, \mathcal{A})$ for any subset $K \subseteq \mathbb{C}^n$ (`KS-several-variables-3.tex`,
lines 285, 321). -/
noncomputable def evalAMvPolyOnContinuousMap (K : Set (Fin n → ℂ)) :
    AMvPoly n A →ₐ[ℂ] C(K, A) where
  toFun p := ⟨fun z : K ↦ evalAMvPoly z.1 p, (continuous_evalAMvPoly p).comp continuous_subtype_val⟩
  map_one' := by ext z; simp
  map_mul' p q := by ext z; simp
  map_zero' := by ext z; simp
  map_add' p q := by ext z; simp
  commutes' c := by ext z; simp [Algebra.algebraMap_eq_smul_one]

@[simp, grind =]
theorem evalAMvPolyOnContinuousMap_apply (K : Set (Fin n → ℂ)) (p : AMvPoly n A) (z : K) :
    evalAMvPolyOnContinuousMap K p z = evalAMvPoly z.1 p := by
  rfl

end NormedEvalAMvPoly

/-! ### 2. Zeros of Polynomials and the Polynomial Convex Hull $\widehat{D}$ -/

/-- A polynomial $p \in \mathcal{P}_n^{\mathcal{A}}$ has a zero in $D \subseteq \mathbb{C}^n$ if
there exists $z \in D$ such that $p(z) = 0$ (`KS-several-variables-3.tex`, line 286). -/
def HasZeroIn {n : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    (D : Set (Fin n → ℂ)) (p : AMvPoly n A) : Prop :=
  ∃ z ∈ D, evalAMvPoly z p = 0

theorem hasZeroIn_def {n : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    (D : Set (Fin n → ℂ)) (p : AMvPoly n A) :
    HasZeroIn D p = (∃ z ∈ D, evalAMvPoly z p = 0) := by
  rfl

@[simp, grind =]
theorem hasZeroIn_iff {n : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    {D : Set (Fin n → ℂ)} {p : AMvPoly n A} :
    HasZeroIn D p ↔ ∃ z ∈ D, evalAMvPoly z p = 0 := by
  rfl

/-- A polynomial $p \in \mathcal{P}_n^{\mathcal{A}}$ fails to be invertible at some point of
$D \subseteq \mathbb{C}^n$ if there exists $z \in D$ with $p(z) \notin G(\mathcal{A})$.
For $\mathcal{A} = \mathbb{C}$ this coincides with `HasZeroIn`, while for $\dim_{\mathbb{C}}
\mathcal{A} \ge 2$ it provides the non-vacuous Banach-algebra spectral condition for Theorems
3.1, 3.2, Remark 3.5, and Corollary 3.6. -/
def HasNonUnitIn {n : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    (D : Set (Fin n → ℂ)) (p : AMvPoly n A) : Prop :=
  ∃ z ∈ D, ¬ IsUnit (evalAMvPoly z p)

theorem hasNonUnitIn_def {n : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    (D : Set (Fin n → ℂ)) (p : AMvPoly n A) :
    HasNonUnitIn D p = (∃ z ∈ D, ¬ IsUnit (evalAMvPoly z p)) := by
  rfl

@[simp, grind =]
theorem hasNonUnitIn_iff {n : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    {D : Set (Fin n → ℂ)} {p : AMvPoly n A} :
    HasNonUnitIn D p ↔ ∃ z ∈ D, ¬ IsUnit (evalAMvPoly z p) := by
  rfl

theorem HasZeroIn.hasNonUnitIn {n : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] [Nontrivial A]
    {D : Set (Fin n → ℂ)} {p : AMvPoly n A} (h : HasZeroIn D p) :
    HasNonUnitIn D p := by
  obtain ⟨z, hz, hpz⟩ := hasZeroIn_iff.mp h
  exact ⟨z, hz, hpz.symm ▸ not_isUnit_zero⟩

theorem hasNonUnitIn_complex_iff_hasZeroIn {n : ℕ} {D : Set (Fin n → ℂ)} {p : AMvPoly n ℂ} :
    HasNonUnitIn D p ↔ HasZeroIn D p := by
  simp [hasNonUnitIn_iff, hasZeroIn_iff, isUnit_iff_ne_zero]


/-- The polynomial convex hull $\widehat{D}$ of a subset $D \subseteq \mathbb{C}^n$, consisting of
all $w \in \mathbb{C}^n$ such that $|p(w)| \le \sup_{z \in D} |p(z)|$ for every scalar polynomial
$p \in \mathcal{P}_n$ (`KS-several-variables-3.tex`, lines 292–296). -/
def polynomialConvexHull {n : ℕ} (D : Set (Fin n → ℂ)) : Set (Fin n → ℂ) :=
  {w : Fin n → ℂ | ∀ p : MvPolynomial (Fin n) ℂ,
    ‖MvPolynomial.eval w p‖ ≤ sSup ((fun z : Fin n → ℂ ↦ ‖MvPolynomial.eval z p‖) '' D)}

theorem polynomialConvexHull_def {n : ℕ} (D : Set (Fin n → ℂ)) :
    polynomialConvexHull D =
      {w : Fin n → ℂ | ∀ p : MvPolynomial (Fin n) ℂ,
        ‖MvPolynomial.eval w p‖ ≤ sSup ((fun z : Fin n → ℂ ↦ ‖MvPolynomial.eval z p‖) '' D)} := by
  rfl

@[simp, grind =]
theorem mem_polynomialConvexHull_iff {n : ℕ} {D : Set (Fin n → ℂ)} {w : Fin n → ℂ} :
    w ∈ polynomialConvexHull D ↔
      ∀ p : MvPolynomial (Fin n) ℂ,
        ‖MvPolynomial.eval w p‖ ≤ sSup ((fun z : Fin n → ℂ ↦ ‖MvPolynomial.eval z p‖) '' D) := by
  rfl

theorem continuous_mvPolynomial_eval {n : ℕ} (p : MvPolynomial (Fin n) ℂ) :
    Continuous (fun z : Fin n → ℂ ↦ MvPolynomial.eval z p) := by
  simpa using continuous_evalAMvPoly (scalarAMvPoly ℂ p)

theorem bddAbove_image_norm_eval_of_isBounded {n : ℕ} {D : Set (Fin n → ℂ)}
    (hD : Bornology.IsBounded D) (p : MvPolynomial (Fin n) ℂ) :
    BddAbove ((fun z : Fin n → ℂ ↦ ‖MvPolynomial.eval z p‖) '' D) := by
  have hcomp : IsCompact (closure D) := hD.isCompact_closure
  have hcont : Continuous (fun z : Fin n → ℂ ↦ ‖MvPolynomial.eval z p‖) :=
    (continuous_mvPolynomial_eval p).norm
  exact (hcomp.image hcont).bddAbove.mono (image_mono subset_closure)

/-- For any bounded subset $D \subseteq \mathbb{C}^n$, $D \subseteq \widehat{D}$
(`KS-several-variables-3.tex`, line 296). -/
theorem subset_polynomialConvexHull_of_isBounded {n : ℕ} {D : Set (Fin n → ℂ)}
    (hD : Bornology.IsBounded D) :
    D ⊆ polynomialConvexHull D := by
  intro w hw p
  exact le_csSup (bddAbove_image_norm_eval_of_isBounded hD p) (mem_image_of_mem _ hw)

/-- The polynomial convex hull $\widehat{D}$ is closed in $\mathbb{C}^n$
(`KS-several-variables-3.tex`, line 296). -/
theorem isClosed_polynomialConvexHull {n : ℕ} (D : Set (Fin n → ℂ)) :
    IsClosed (polynomialConvexHull D) := by
  have heq : polynomialConvexHull D =
      ⋂ p : MvPolynomial (Fin n) ℂ,
        {w : Fin n → ℂ |
          ‖MvPolynomial.eval w p‖ ≤ sSup ((fun z : Fin n → ℂ ↦ ‖MvPolynomial.eval z p‖) '' D)} := by
    ext w
    simp [polynomialConvexHull]
  rw [heq]
  exact isClosed_iInter fun p ↦
    isClosed_le (continuous_mvPolynomial_eval p).norm continuous_const

/-! ### 3. Outer Functions in Hardy Spaces $H^p(\mathbb{D})$ ($0 < p < \infty$) -/

/-- An element $f \in H^p(\mathbb{D})$ (`Complex.DiskHardySpace p`, $0 < p < \infty$) is *outer* if
$f(z) \ne 0$ for every $z \in \mathbb{D}$, its radial boundary limit is non-zero a.e. on the unit
circle, $\log \|f^*\|$ is integrable on the unit circle, and Jensen's extremal mean-value identity
$\log \|f(0)\| = \int_{\mathbb{T}} \log \|f^*(\theta)\|\, d\mu_{\mathbb{T}}(\theta)$ holds. -/
def IsOuterDiskHardy {p : ℝ} (f : Complex.DiskHardySpace p) : Prop :=
  (∀ z ∈ Metric.ball (0 : ℂ) 1, f z ≠ 0) ∧
    (∀ᵐ θ : AddCircle (1 : ℝ) ∂PolydiscHardyCore.unitCircleMeasure,
      Complex.DiskHardySpace.radialLimit f θ ≠ 0) ∧
    Integrable
      (fun θ : AddCircle (1 : ℝ) ↦ Real.log ‖Complex.DiskHardySpace.radialLimit f θ‖)
      PolydiscHardyCore.unitCircleMeasure ∧
    Real.log ‖f 0‖ =
      ∫ θ : AddCircle (1 : ℝ),
        Real.log ‖Complex.DiskHardySpace.radialLimit f θ‖
        ∂PolydiscHardyCore.unitCircleMeasure

theorem isOuterDiskHardy_def {p : ℝ} (f : Complex.DiskHardySpace p) :
    IsOuterDiskHardy f =
      ((∀ z ∈ Metric.ball (0 : ℂ) 1, f z ≠ 0) ∧
        (∀ᵐ θ : AddCircle (1 : ℝ) ∂PolydiscHardyCore.unitCircleMeasure,
          Complex.DiskHardySpace.radialLimit f θ ≠ 0) ∧
        Integrable
          (fun θ : AddCircle (1 : ℝ) ↦ Real.log ‖Complex.DiskHardySpace.radialLimit f θ‖)
          PolydiscHardyCore.unitCircleMeasure ∧
        Real.log ‖f 0‖ =
          ∫ θ : AddCircle (1 : ℝ),
            Real.log ‖Complex.DiskHardySpace.radialLimit f θ‖
            ∂PolydiscHardyCore.unitCircleMeasure) := by
  rfl

@[simp, grind =]
theorem isOuterDiskHardy_iff {p : ℝ} {f : Complex.DiskHardySpace p} :
    IsOuterDiskHardy f ↔
      (∀ z ∈ Metric.ball (0 : ℂ) 1, f z ≠ 0) ∧
        (∀ᵐ θ : AddCircle (1 : ℝ) ∂PolydiscHardyCore.unitCircleMeasure,
          Complex.DiskHardySpace.radialLimit f θ ≠ 0) ∧
        Integrable
          (fun θ : AddCircle (1 : ℝ) ↦ Real.log ‖Complex.DiskHardySpace.radialLimit f θ‖)
          PolydiscHardyCore.unitCircleMeasure ∧
        Real.log ‖f 0‖ =
          ∫ θ : AddCircle (1 : ℝ),
            Real.log ‖Complex.DiskHardySpace.radialLimit f θ‖
            ∂PolydiscHardyCore.unitCircleMeasure := by
  rfl

theorem IsOuterDiskHardy.apply_ne_zero {p : ℝ} {f : Complex.DiskHardySpace p}
    (hf : IsOuterDiskHardy f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    f z ≠ 0 :=
  hf.1 z hz

theorem not_isOuterDiskHardy_zero {p : ℝ} [Fact (1 ≤ p)] :
    ¬ IsOuterDiskHardy (0 : Complex.DiskHardySpace p) := by
  intro h
  exact h.apply_ne_zero (mem_ball_self zero_lt_one) (by simp)

end Papers.arxiv_2410_04131
