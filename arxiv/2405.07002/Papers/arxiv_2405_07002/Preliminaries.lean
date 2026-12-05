module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Kreuzer, Florian Walsh, "Computing
   the unit group of a commutative finite $\mathbb{Z}$-algebra", arXiv:2405.07002,
   https://arxiv.org/abs/2405.07002v2, DOI: https://doi.org/10.46298/jgcc.2024.16.1.13875.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.FiniteAbelian.InvariantFactors
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder
public import TauCeti.RingTheory.MvPolynomial.Groebner.Basic

import Mathlib.Algebra.Module.PID
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-!
# Preliminaries on Commutative Finite $\mathbb{Z}$-Algebras (`arXiv:2405.07002`, Section 2)

Formalizes the preliminary structures and results from Section 2 of Martin Kreuzer and Florian
Walsh, *Computing the unit group of a commutative finite $\mathbb{Z}$-algebra* (`arXiv:2405.07002`):
explicit presentations of finite $\mathbb{Z}$-algebras via generators, syzygy matrices, and
structure constants, strong $\sigma$-Gröbner bases over $\mathbb{Z}[x_1, \dots, x_n]$,
Macaulay's basis theorem for finite $\mathbb{Z}$-algebras (including finiteness of the order
ideal), and the invariant-factor and torsion-exponent structure of the underlying additive
$\mathbb{Z}$-module.

## Main declarations

* `Papers.«arxiv-2405.07002».ExplicitFiniteZAlgebra`: explicit presentation of a commutative
  finite $\mathbb{Z}$-algebra via generators $g_0, \dots, g_n$ ($g_0 = 1$), a syzygy matrix
  $A \in \mathrm{Mat}_{m, n+1}(\mathbb{Z})$, and structure constants $c_{ijk} \in \mathbb{Z}$.
* `Papers.«arxiv-2405.07002».ExplicitFiniteZAlgebra.presentationIdeal`,
  `Papers.«arxiv-2405.07002».ExplicitFiniteZAlgebra.quotientEquiv`: the ideal
  $I \subseteq \mathbb{Z}[x_1, \dots, x_n]$ encoding the multiplication table and syzygies, and
  the canonical ring isomorphism $\mathbb{Z}[x_1, \dots, x_n] / I \simeq+* R$.
* `Papers.«arxiv-2405.07002».IsStrongGroebnerBasis`,
  `Papers.«arxiv-2405.07002».IsMinimalStrongGroebnerBasis`: strong and minimal strong
  $\sigma$-Gröbner basis predicates for an ideal $I \subseteq \mathbb{Z}[x_1, \dots, x_n]$,
  together with the bridge to `MonomialOrder.IsGroebnerBasis`.
* `Papers.«arxiv-2405.07002».macaulayOrderIdeal`,
  `Papers.«arxiv-2405.07002».macaulay_basis_theorem`,
  `Papers.«arxiv-2405.07002».macaulayOrderIdeal_finite`: the order ideal
  $\mathcal{O}_\sigma(I) = \mathbb{T}^n \setminus L$ of monomials not occurring as monic leading
  monomials of elements of $I$, Macaulay's basis theorem showing their residue classes generate
  $\mathbb{Z}[x_1, \dots, x_n] / I$ as a $\mathbb{Z}$-module, and finiteness of
  $\mathcal{O}_\sigma(I)$ whenever the quotient is a finite $\mathbb{Z}$-algebra.
* `Papers.«arxiv-2405.07002».additive_invariant_factors`,
  `Papers.«arxiv-2405.07002».torsionExponent`: invariant-factor decomposition
  $R^+ \simeq_{\mathbb{Z}} \mathbb{Z}^r \oplus \bigoplus_i \mathbb{Z} / k_i \mathbb{Z}$
  and characterization of the torsion exponent $\tau$.

## Source correspondence

* `unit_group_paper.tex`, Section 2:
  * Remark (`\label{remark:input}`, lines 197–214): `ExplicitFiniteZAlgebra`,
    `ExplicitFiniteZAlgebra.presentationIdeal`, `ExplicitFiniteZAlgebra.quotientEquiv`.
  * Definition (strong $\sigma$-Gröbner basis, lines 221–225): `IsStrongGroebnerBasis`,
    `IsMinimalStrongGroebnerBasis`, `IsStrongGroebnerBasis.isGroebnerBasis`.
  * Proposition (`\label{lemma:macaulay}`, lines 235–244): `macaulayOrderIdeal`,
    `macaulay_basis_theorem`, `macaulayOrderIdeal_finite`.
  * Remark (rank, invariant factors, and torsion exponent, lines 250–259):
    `additive_invariant_factors`, `torsionExponent`,
    `torsionExponent_eq_getLast_invariantFactors`.

-/

public section

namespace Papers.arxiv_2405_07002

open MvPolynomial
open scoped MonomialOrder

/-! ### Explicit presentations of finite $\mathbb{Z}$-algebras -/

/-- An explicit presentation of a commutative finite $\mathbb{Z}$-algebra `R` by `n + 1` additive
generators `g_0, ..., g_n` (with `g_0 = 1`), an `m × (n + 1)` integer syzygy matrix `A` whose
rows generate the `ℤ`-syzygy module of `(g_0, ..., g_n)`, and structure constants `c i j k ∈ ℤ`
satisfying `g_i * g_j = ∑ k, c i j k • g_k`. -/
structure ExplicitFiniteZAlgebra (R : Type*) [CommRing R] (n m : ℕ) where
  /-- Additive generators `g_0, ..., g_n` of `R` as a `ℤ`-module. -/
  gens : Fin (n + 1) → R
  /-- Normalization `g_0 = 1`. -/
  gens_zero : gens 0 = 1
  /-- The elements `g_0, ..., g_n` generate `R` as a `ℤ`-module. -/
  span_gens : Submodule.span ℤ (Set.range gens) = ⊤
  /-- Syzygy matrix `A ∈ Mat_{m, n+1}(ℤ)` whose rows generate `Syz_ℤ(gens)`. -/
  syzMatrix : Matrix (Fin m) (Fin (n + 1)) ℤ
  /-- Every row of `syzMatrix` is a `ℤ`-linear relation among `gens`. -/
  syz_mem : ∀ l : Fin m, ∑ k : Fin (n + 1), syzMatrix l k • gens k = 0
  /-- Every `ℤ`-linear relation among `gens` is a `ℤ`-linear combination of rows of `syzMatrix`. -/
  syz_complete : ∀ v : Fin (n + 1) → ℤ,
    (∑ k : Fin (n + 1), v k • gens k = 0) →
      ∃ w : Fin m → ℤ, ∀ k : Fin (n + 1), v k = ∑ l : Fin m, w l * syzMatrix l k
  /-- Structure constants `c i j k ∈ ℤ` for multiplication in `R`. -/
  structConst : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → ℤ
  /-- Multiplication table `g_i * g_j = ∑ k, c i j k • g_k`. -/
  mul_gens : ∀ i j : Fin (n + 1),
    gens i * gens j = ∑ k : Fin (n + 1), structConst i j k • gens k

namespace ExplicitFiniteZAlgebra

variable {R : Type*} [CommRing R] {n m : ℕ} (E : ExplicitFiniteZAlgebra R n m)

/-- The polynomial in `ℤ[x_1, ..., x_n]` representing the `k`-th generator `g_k`: `1` for
`k = 0` and `X i` for `k = i.succ`. -/
noncomputable def basisPoly (n : ℕ) (k : Fin (n + 1)) : MvPolynomial (Fin n) ℤ :=
  Fin.cases 1 (fun i ↦ X i) k

@[simp]
theorem basisPoly_zero (n : ℕ) : basisPoly n 0 = 1 := by rfl

@[simp]
theorem basisPoly_succ (n : ℕ) (i : Fin n) : basisPoly n i.succ = X i := by rfl

/-- Evaluation homomorphism `ℤ[x_1, ..., x_n] →+* R` sending `x_i` to `E.gens i.succ`. -/
noncomputable def evalHom : MvPolynomial (Fin n) ℤ →+* R :=
  MvPolynomial.eval₂Hom (Int.castRingHom R) (fun i : Fin n ↦ E.gens i.succ)

theorem evalHom_def :
    E.evalHom = MvPolynomial.eval₂Hom (Int.castRingHom R) (fun i : Fin n ↦ E.gens i.succ) := by
  rfl

@[simp]
theorem evalHom_X (i : Fin n) : E.evalHom (X i) = E.gens i.succ := by
  simp [evalHom]

theorem evalHom_C (c : ℤ) : E.evalHom (C c) = (c : R) := by
  simp [evalHom]

@[simp]
theorem evalHom_basisPoly (k : Fin (n + 1)) : E.evalHom (basisPoly n k) = E.gens k := by
  refine Fin.cases ?_ (fun i ↦ by simp) k
  simpa using E.gens_zero.symm

/-- The presentation ideal `I ⊆ ℤ[x_1, ..., x_n]` generated by the multiplication relations
`x_i * x_j - ∑ k, c_{ijk} x_k` (`i, j = 1, ..., n`) and the syzygy relations
`∑_{k=0}^n a_{ℓk} x_k` (`ℓ = 1, ..., m`, with `x_0 = 1`). -/
noncomputable def presentationIdeal : Ideal (MvPolynomial (Fin n) ℤ) :=
  Ideal.span
    (Set.range (fun p : Fin n × Fin n ↦
        X p.1 * X p.2 -
          ∑ k : Fin (n + 1), (E.structConst p.1.succ p.2.succ k : ℤ) • basisPoly n k) ∪
      Set.range (fun l : Fin m ↦
        ∑ k : Fin (n + 1), (E.syzMatrix l k : ℤ) • basisPoly n k))

theorem presentationIdeal_def :
    E.presentationIdeal =
      Ideal.span
        (Set.range (fun p : Fin n × Fin n ↦
            X p.1 * X p.2 -
              ∑ k : Fin (n + 1), (E.structConst p.1.succ p.2.succ k : ℤ) • basisPoly n k) ∪
          Set.range (fun l : Fin m ↦
            ∑ k : Fin (n + 1), (E.syzMatrix l k : ℤ) • basisPoly n k)) := by
  rfl

/-- An explicitly presented finite `ℤ`-algebra is finitely generated as a `ℤ`-module. -/
theorem module_finite (F : ExplicitFiniteZAlgebra R n m) : Module.Finite ℤ R :=
  Module.Finite.of_fg_top (by
    rw [← F.span_gens]
    exact Submodule.fg_span (Set.finite_range F.gens))

/-- Every generator of `E.presentationIdeal` lies in the kernel of `E.evalHom`. -/
theorem presentationIdeal_le_ker_evalHom :
    E.presentationIdeal ≤ RingHom.ker E.evalHom := by
  rw [presentationIdeal, Ideal.span_le]
  rintro f (⟨⟨i, j⟩, rfl⟩ | ⟨l, rfl⟩)
  · simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_mul, evalHom_X, map_sum,
      map_zsmul, evalHom_basisPoly]
    rw [E.mul_gens, sub_self]
  · simp only [SetLike.mem_coe, RingHom.mem_ker, map_sum, map_zsmul, evalHom_basisPoly]
    exact E.syz_mem l

/-- The evaluation homomorphism `E.evalHom : ℤ[x_1, ..., x_n] →+* R` is surjective. -/
theorem evalHom_surjective : Function.Surjective E.evalHom := by
  intro r
  have hr : r ∈ Submodule.span ℤ (Set.range E.gens) := by
    rw [E.span_gens]
    exact Submodule.mem_top
  induction hr using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨k, rfl⟩
    exact ⟨basisPoly n k, E.evalHom_basisPoly k⟩
  | zero => exact ⟨0, map_zero _⟩
  | add x y _ _ ihx ihy =>
    rcases ihx with ⟨px, rfl⟩
    rcases ihy with ⟨py, rfl⟩
    exact ⟨px + py, map_add _ _ _⟩
  | smul c x _ ihx =>
    rcases ihx with ⟨px, rfl⟩
    exact ⟨c • px, map_zsmul _ _ _⟩

private lemma mul_basisPoly_mem_span_sup (i : Fin n) (k : Fin (n + 1)) :
    X i * basisPoly n k ∈
      Submodule.span ℤ (Set.range (basisPoly n)) ⊔ E.presentationIdeal.restrictScalars ℤ := by
  refine Fin.cases ?_ (fun j ↦ ?_) k
  · simp only [basisPoly_zero, mul_one]
    exact Submodule.mem_sup_left (Submodule.subset_span ⟨i.succ, rfl⟩)
  · simp only [basisPoly_succ]
    have hrel :
        X i * X j - ∑ r : Fin (n + 1), (E.structConst i.succ j.succ r : ℤ) • basisPoly n r ∈
          E.presentationIdeal :=
      Ideal.subset_span (Or.inl ⟨(i, j), rfl⟩)
    have hsum :
        (∑ r : Fin (n + 1), (E.structConst i.succ j.succ r : ℤ) • basisPoly n r) ∈
          Submodule.span ℤ (Set.range (basisPoly n)) :=
      Submodule.sum_mem _ fun r _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
    have heq :
        X i * X j =
          (∑ r : Fin (n + 1), (E.structConst i.succ j.succ r : ℤ) • basisPoly n r) +
            (X i * X j -
              ∑ r : Fin (n + 1), (E.structConst i.succ j.succ r : ℤ) • basisPoly n r) := by
      ring
    rw [heq]
    exact Submodule.add_mem_sup hsum hrel

private lemma mul_mem_span_sup (p : MvPolynomial (Fin n) ℤ) :
    p ∈ Submodule.span ℤ (Set.range (basisPoly n)) ⊔ E.presentationIdeal.restrictScalars ℤ := by
  set S := Submodule.span ℤ (Set.range (basisPoly n)) ⊔ E.presentationIdeal.restrictScalars ℤ
  have hS_mul_X : ∀ (i : Fin n) {q : MvPolynomial (Fin n) ℤ}, q ∈ S → X i * q ∈ S := by
    intro i q hq
    rw [Submodule.mem_sup] at hq
    rcases hq with ⟨u, hu, v, hv, rfl⟩
    rw [mul_add]
    have hu_mem : X i * u ∈ S := by
      induction hu using Submodule.span_induction with
      | mem x hx =>
        rcases hx with ⟨k, rfl⟩
        exact E.mul_basisPoly_mem_span_sup i k
      | zero => simp
      | add x y _ _ ihx ihy =>
        rw [mul_add]
        exact Submodule.add_mem _ ihx ihy
      | smul c x _ ihx =>
        rw [mul_smul_comm]
        exact Submodule.smul_mem _ c ihx
    exact Submodule.add_mem _ hu_mem
      (Submodule.mem_sup_right (E.presentationIdeal.mul_mem_left (X i) hv))
  induction p using MvPolynomial.induction_on with
  | C c =>
    have h1 : (1 : MvPolynomial (Fin n) ℤ) ∈ Submodule.span ℤ (Set.range (basisPoly n)) :=
      Submodule.subset_span ⟨0, rfl⟩
    have hc : C c = c • (1 : MvPolynomial (Fin n) ℤ) := by
      simp [zsmul_eq_mul]
    rw [hc]
    exact Submodule.mem_sup_left (Submodule.smul_mem _ c h1)
  | add p q ihp ihq => exact Submodule.add_mem _ ihp ihq
  | mul_X p i ihp =>
    rw [mul_comm]
    exact hS_mul_X i ihp

private lemma exists_coords_of_mem_span_basisPoly {u : MvPolynomial (Fin n) ℤ}
    (hu : u ∈ Submodule.span ℤ (Set.range (basisPoly n))) :
    ∃ c : Fin (n + 1) → ℤ, u = ∑ k : Fin (n + 1), c k • basisPoly n k := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨k, rfl⟩
    refine ⟨Pi.single k 1, ?_⟩
    classical
    simp [Pi.single_apply]
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ ihx ihy =>
    rcases ihx with ⟨cx, rfl⟩
    rcases ihy with ⟨cy, rfl⟩
    refine ⟨cx + cy, ?_⟩
    simp [add_smul, Finset.sum_add_distrib]
  | smul a x _ ihx =>
    rcases ihx with ⟨cx, rfl⟩
    refine ⟨a • cx, ?_⟩
    simp [mul_smul, Finset.smul_sum]

/-- The kernel of `E.evalHom` equals `E.presentationIdeal`. -/
theorem ker_evalHom_eq_presentationIdeal :
    RingHom.ker E.evalHom = E.presentationIdeal := by
  refine le_antisymm ?_ E.presentationIdeal_le_ker_evalHom
  intro f hf
  have hmem := E.mul_mem_span_sup f
  rw [Submodule.mem_sup] at hmem
  rcases hmem with ⟨u, hu, v, hv, rfl⟩
  have hv0 : E.evalHom v = 0 := E.presentationIdeal_le_ker_evalHom hv
  rw [RingHom.mem_ker, map_add, hv0, add_zero] at hf
  rcases exists_coords_of_mem_span_basisPoly hu with ⟨c, rfl⟩
  have hrel : ∑ k : Fin (n + 1), c k • E.gens k = 0 := by
    simpa [map_sum, map_zsmul, evalHom_basisPoly] using hf
  rcases E.syz_complete c hrel with ⟨w, hw⟩
  have hsum_mem : ∑ k : Fin (n + 1), c k • basisPoly n k ∈ E.presentationIdeal := by
    have heq :
        ∑ k : Fin (n + 1), c k • basisPoly n k =
          ∑ l : Fin m, w l • ∑ k : Fin (n + 1), E.syzMatrix l k • basisPoly n k := by
      simp_rw [hw, Finset.sum_smul, mul_smul, Finset.smul_sum]
      rw [Finset.sum_comm]
    rw [heq]
    refine Ideal.sum_mem _ fun l _ ↦ ?_
    rw [zsmul_eq_mul]
    exact E.presentationIdeal.mul_mem_left _ (Ideal.subset_span (Or.inr ⟨l, rfl⟩))
  exact E.presentationIdeal.add_mem hsum_mem hv

/-- Canonical ring isomorphism `ℤ[x_1, ..., x_n] / I ≃+* R` induced by an explicit finite
`ℤ`-algebra presentation. -/
noncomputable def quotientEquiv :
    (MvPolynomial (Fin n) ℤ ⧸ E.presentationIdeal) ≃+* R :=
  (Ideal.quotEquivOfEq E.ker_evalHom_eq_presentationIdeal.symm).trans
    (RingHom.quotientKerEquivOfSurjective E.evalHom_surjective)

@[simp]
theorem quotientEquiv_mk (f : MvPolynomial (Fin n) ℤ) :
    E.quotientEquiv (Ideal.Quotient.mk E.presentationIdeal f) = E.evalHom f := by
  simp [quotientEquiv]

end ExplicitFiniteZAlgebra

/-! ### Strong $\sigma$-Gröbner bases and Macaulay's basis theorem -/

section GroebnerAndMacaulay

/-- A subset `G` of an ideal `I ⊆ ℤ[x_1, ..., x_n]` is a **strong `σ`-Gröbner basis** of `I`
for a monomial order `σ` if every nonzero element `f ∈ I` has a nonzero `g ∈ G` whose leading
monomial divides that of `f` in `ℤ[x_1, ..., x_n]`, i.e., `σ.degree g ≤ σ.degree f` and
`σ.leadingCoeff g ∣ σ.leadingCoeff f` in `ℤ`. -/
def IsStrongGroebnerBasis {n : ℕ} (σ : MonomialOrder (Fin n))
    (G : Set (MvPolynomial (Fin n) ℤ)) (I : Ideal (MvPolynomial (Fin n) ℤ)) : Prop :=
  G ⊆ (I : Set (MvPolynomial (Fin n) ℤ)) ∧
    ∀ f ∈ I, f ≠ 0 →
      ∃ g ∈ G, g ≠ 0 ∧ σ.degree g ≤ σ.degree f ∧ σ.leadingCoeff g ∣ σ.leadingCoeff f

@[simp]
theorem isStrongGroebnerBasis_iff {n : ℕ} (σ : MonomialOrder (Fin n))
    (G : Set (MvPolynomial (Fin n) ℤ)) (I : Ideal (MvPolynomial (Fin n) ℤ)) :
    IsStrongGroebnerBasis σ G I ↔
      G ⊆ (I : Set (MvPolynomial (Fin n) ℤ)) ∧
        ∀ f ∈ I, f ≠ 0 →
          ∃ g ∈ G, g ≠ 0 ∧ σ.degree g ≤ σ.degree f ∧ σ.leadingCoeff g ∣ σ.leadingCoeff f := by
  rfl

/-- A subset `G` of an ideal `I ⊆ ℤ[x_1, ..., x_n]` is a **minimal strong `σ`-Gröbner basis** of
`I` if it is a strong `σ`-Gröbner basis containing no zero polynomial such that no distinct
element of `G` has leading monomial dividing another's. -/
def IsMinimalStrongGroebnerBasis {n : ℕ} (σ : MonomialOrder (Fin n))
    (G : Set (MvPolynomial (Fin n) ℤ)) (I : Ideal (MvPolynomial (Fin n) ℤ)) : Prop :=
  IsStrongGroebnerBasis σ G I ∧
    (0 : MvPolynomial (Fin n) ℤ) ∉ G ∧
    ∀ g₁ ∈ G, ∀ g₂ ∈ G,
      σ.degree g₁ ≤ σ.degree g₂ → σ.leadingCoeff g₁ ∣ σ.leadingCoeff g₂ → g₁ = g₂

@[simp]
theorem isMinimalStrongGroebnerBasis_iff {n : ℕ} (σ : MonomialOrder (Fin n))
    (G : Set (MvPolynomial (Fin n) ℤ)) (I : Ideal (MvPolynomial (Fin n) ℤ)) :
    IsMinimalStrongGroebnerBasis σ G I ↔
      IsStrongGroebnerBasis σ G I ∧
        (0 : MvPolynomial (Fin n) ℤ) ∉ G ∧
        ∀ g₁ ∈ G, ∀ g₂ ∈ G,
          σ.degree g₁ ≤ σ.degree g₂ → σ.leadingCoeff g₁ ∣ σ.leadingCoeff g₂ → g₁ = g₂ := by
  rfl

theorem IsMinimalStrongGroebnerBasis.isStrongGroebnerBasis {n : ℕ} {σ : MonomialOrder (Fin n)}
    {G : Set (MvPolynomial (Fin n) ℤ)} {I : Ideal (MvPolynomial (Fin n) ℤ)}
    (h : IsMinimalStrongGroebnerBasis σ G I) :
    IsStrongGroebnerBasis σ G I :=
  h.1

theorem IsMinimalStrongGroebnerBasis.zero_notMem {n : ℕ} {σ : MonomialOrder (Fin n)}
    {G : Set (MvPolynomial (Fin n) ℤ)} {I : Ideal (MvPolynomial (Fin n) ℤ)}
    (h : IsMinimalStrongGroebnerBasis σ G I) :
    (0 : MvPolynomial (Fin n) ℤ) ∉ G :=
  h.2.1

/-- Every strong `σ`-Gröbner basis of an ideal `I ⊆ ℤ[x_1, ..., x_n]` is a Gröbner basis of `I`
in the sense of `MonomialOrder.IsGroebnerBasis`. -/
theorem IsStrongGroebnerBasis.isGroebnerBasis {n : ℕ} {σ : MonomialOrder (Fin n)}
    {G : Set (MvPolynomial (Fin n) ℤ)} {I : Ideal (MvPolynomial (Fin n) ℤ)}
    (hG : IsStrongGroebnerBasis σ G I) :
    σ.IsGroebnerBasis G I := by
  refine MonomialOrder.IsGroebnerBasis.mk hG.1 ?_
  refine le_antisymm ?_ (Ideal.span_mono (Set.image_mono hG.1))
  rw [Ideal.span_le]
  rintro _ ⟨f, hfI, rfl⟩
  rcases eq_or_ne f 0 with rfl | hf0
  · simp
  rcases hG.2 f hfI hf0 with ⟨g, hgG, _, hdeg, ⟨q, hq⟩⟩
  have hlt : σ.leadingTerm f = monomial (σ.degree f - σ.degree g) q * σ.leadingTerm g := by
    rw [MonomialOrder.leadingTerm, MonomialOrder.leadingTerm, monomial_mul_monomial,
      tsub_add_cancel_of_le hdeg, hq, mul_comm]
  rw [SetLike.mem_coe, hlt]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨g, hgG, rfl⟩)

/-- A strong `σ`-Gröbner basis generates its ideal. -/
theorem IsStrongGroebnerBasis.ideal_eq_span {n : ℕ} {σ : MonomialOrder (Fin n)}
    {G : Set (MvPolynomial (Fin n) ℤ)} {I : Ideal (MvPolynomial (Fin n) ℤ)}
    (hG : IsStrongGroebnerBasis σ G I) :
    I = Ideal.span G :=
  hG.isGroebnerBasis.ideal_eq_span

/-- The Macaulay order ideal `𝒪_σ(I) = 𝕋^n \ L` consisting of all exponent vectors `t : Fin n →₀ ℕ`
that do not occur as the leading exponent `σ.degree f` of a nonzero polynomial `f ∈ I` with monic
leading coefficient `σ.leadingCoeff f = 1`. -/
def macaulayOrderIdeal {n : ℕ} (σ : MonomialOrder (Fin n))
    (I : Ideal (MvPolynomial (Fin n) ℤ)) : Set (Fin n →₀ ℕ) :=
  {t : Fin n →₀ ℕ | ¬ ∃ f ∈ I, f ≠ 0 ∧ σ.degree f = t ∧ σ.leadingCoeff f = 1}

@[simp]
theorem mem_macaulayOrderIdeal_iff {n : ℕ} (σ : MonomialOrder (Fin n))
    (I : Ideal (MvPolynomial (Fin n) ℤ)) (t : Fin n →₀ ℕ) :
    t ∈ macaulayOrderIdeal σ I ↔
      ¬ ∃ f ∈ I, f ≠ 0 ∧ σ.degree f = t ∧ σ.leadingCoeff f = 1 := by
  rfl

private lemma withBotDegree_sub_leadingTerm_lt {n : ℕ} (σ : MonomialOrder (Fin n))
    {f : MvPolynomial (Fin n) ℤ} (hf : f ≠ 0) :
    σ.toWithBotSyn (σ.withBotDegree (f - σ.leadingTerm f)) <
      σ.toWithBotSyn (σ.withBotDegree f) :=
  σ.withBotDegree_sub_lt hf (by simp [σ.withBotDegree_leadingTerm])
    (by simp [MonomialOrder.leadingTerm, MonomialOrder.leadingCoeff])

private lemma quotient_mk_mem_macaulaySpan {n : ℕ} (σ : MonomialOrder (Fin n))
    (I : Ideal (MvPolynomial (Fin n) ℤ)) :
    ∀ (d : WithBot σ.syn) (f : MvPolynomial (Fin n) ℤ),
      σ.toWithBotSyn (σ.withBotDegree f) ≤ d →
      Ideal.Quotient.mk I f ∈
        Submodule.span ℤ
          ((fun t ↦ Ideal.Quotient.mk I (monomial t (1 : ℤ))) '' macaulayOrderIdeal σ I) := by
  intro d
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    intro f hfd
    rcases eq_or_ne f 0 with rfl | hf
    · simp
    set M := Submodule.span ℤ
      ((fun t ↦ Ideal.Quotient.mk I (monomial t (1 : ℤ))) '' macaulayOrderIdeal σ I)
    set t : Fin n →₀ ℕ := σ.degree f
    set c : ℤ := σ.leadingCoeff f
    have hlt_f :
        σ.toWithBotSyn (σ.withBotDegree (f - σ.leadingTerm f)) < d :=
      lt_of_lt_of_le (withBotDegree_sub_leadingTerm_lt σ hf) hfd
    have hrem : Ideal.Quotient.mk I (f - σ.leadingTerm f) ∈ M :=
      ih _ hlt_f _ le_rfl
    have hmon1 : Ideal.Quotient.mk I (monomial t (1 : ℤ)) ∈ M := by
      by_cases ht : t ∈ macaulayOrderIdeal σ I
      · exact Submodule.subset_span ⟨t, ht, rfl⟩
      · rw [mem_macaulayOrderIdeal_iff, not_not] at ht
        rcases ht with ⟨g, hgI, hg0, hdeg_g, hlc_g⟩
        have hlt_g_f :
            σ.toWithBotSyn (σ.withBotDegree (g - σ.leadingTerm g)) < d := by
          refine lt_of_lt_of_le (withBotDegree_sub_leadingTerm_lt σ hg0) ?_
          have hwb : σ.withBotDegree g = σ.withBotDegree f := by
            rw [(σ.withBotDegree_eq_coe_degree_iff g).mpr hg0,
              (σ.withBotDegree_eq_coe_degree_iff f).mpr hf, hdeg_g]
          simpa [hwb] using hfd
        have hg_tail : Ideal.Quotient.mk I (g - σ.leadingTerm g) ∈ M :=
          ih _ hlt_g_f _ le_rfl
        have hlt_eq : σ.leadingTerm g = monomial t (1 : ℤ) := by
          rw [MonomialOrder.leadingTerm, hdeg_g, hlc_g]
        have hg_zero : Ideal.Quotient.mk I g = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hgI
        have hdecomp :
            Ideal.Quotient.mk I (monomial t (1 : ℤ)) =
              -Ideal.Quotient.mk I (g - σ.leadingTerm g) := by
          rw [← hlt_eq, map_sub, hg_zero, zero_sub, neg_neg]
        rw [hdecomp]
        exact Submodule.neg_mem _ hg_tail
    have hlt_mem : Ideal.Quotient.mk I (σ.leadingTerm f) ∈ M := by
      have heq : σ.leadingTerm f = c • monomial t (1 : ℤ) := by
        rw [MonomialOrder.leadingTerm, smul_monomial, smul_eq_mul, mul_one]
      rw [heq, map_zsmul]
      exact Submodule.smul_mem _ c hmon1
    have hf_split : f = σ.leadingTerm f + (f - σ.leadingTerm f) := by ring
    rw [hf_split, map_add]
    exact Submodule.add_mem _ hlt_mem hrem

/-- **Macaulay's Basis Theorem for Finite $\mathbb{Z}$-Algebras**. For any ideal
`I ⊆ ℤ[x_1, ..., x_n]` and any monomial order `σ`, the residue classes of the monomials in
`𝒪_σ(I) = 𝕋^n \ L` (monomials not occurring as monic leading monomials in `I`) generate
`ℤ[x_1, ..., x_n] / I` as a `ℤ`-module. -/
theorem macaulay_basis_theorem {n : ℕ} (σ : MonomialOrder (Fin n))
    (I : Ideal (MvPolynomial (Fin n) ℤ)) :
    Submodule.span ℤ
      ((fun t ↦ Ideal.Quotient.mk I (monomial t (1 : ℤ))) '' macaulayOrderIdeal σ I) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rcases Ideal.Quotient.mk_surjective x with ⟨f, rfl⟩
  exact quotient_mk_mem_macaulaySpan σ I _ f le_rfl

private lemma exists_monic_univariate_mem_ideal {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℤ))
    [Module.Finite ℤ (MvPolynomial (Fin n) ℤ ⧸ I)] (i : Fin n) :
    ∃ p : Polynomial ℤ, p.Monic ∧ Polynomial.aeval (X i : MvPolynomial (Fin n) ℤ) p ∈ I := by
  have hint : IsIntegral ℤ (Ideal.Quotient.mk I (X i)) := IsIntegral.of_finite ℤ _
  rcases hint with ⟨p, hp_monic, hp_eval⟩
  refine ⟨p, hp_monic, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have hmap : Ideal.Quotient.mk I (Polynomial.aeval (X i : MvPolynomial (Fin n) ℤ) p) =
      Polynomial.aeval (Ideal.Quotient.mk I (X i)) p := by
    exact (Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ ℤ I)
      (X i : MvPolynomial (Fin n) ℤ) p).symm
  rw [hmap, Polynomial.aeval_def]
  exact hp_eval

private lemma degree_aeval_X_of_monic {n : ℕ} (σ : MonomialOrder (Fin n)) (i : Fin n)
    {p : Polynomial ℤ} (hp : p.Monic) :
    let f : MvPolynomial (Fin n) ℤ := Polynomial.aeval (X i) p
    f ≠ 0 ∧ σ.degree f = Finsupp.single i p.natDegree ∧ σ.leadingCoeff f = 1 := by
  classical
  intro f
  have hcoeff : ∀ d : Fin n →₀ ℕ,
      f.coeff d = if ∃ k : ℕ, d = Finsupp.single i k then p.coeff (d i) else 0 := by
    intro d
    change (Polynomial.aeval (X i : MvPolynomial (Fin n) ℤ) p).coeff d = _
    rw [Polynomial.aeval_eq_sum_range, MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_smul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    split_ifs with h
    · rcases h with ⟨k, rfl⟩
      have hki : Finsupp.single i k i = k := Finsupp.single_eq_same
      rw [hki]
      by_cases hk : k < p.natDegree + 1
      · rw [Finset.sum_eq_single k]
        · simp
        · intro b _ hbk
          exact ite_eq_right_iff.mpr fun h ↦ absurd (Finsupp.single_injective i h) hbk
        · intro hk'
          exact absurd (Finset.mem_range.mpr hk) hk'
      · rw [Finset.sum_eq_zero]
        · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
        · intro b hb
          have hbk : b ≠ k := by
            have := Finset.mem_range.mp hb
            omega
          exact ite_eq_right_iff.mpr fun h ↦ absurd (Finsupp.single_injective i h) hbk
    · refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hne : Finsupp.single i b ≠ d := fun hbd ↦ h ⟨b, hbd.symm⟩
      simp [hne]
  have hcoeff_top : f.coeff (Finsupp.single i p.natDegree) = 1 := by
    rw [hcoeff]
    have hex : ∃ k : ℕ, Finsupp.single i p.natDegree = Finsupp.single i k := ⟨p.natDegree, rfl⟩
    simp [hex, hp.leadingCoeff]
  have hf0 : f ≠ 0 := by
    intro h0
    have hcz : f.coeff (Finsupp.single i p.natDegree) = 0 := by
      simp [h0]
    rw [hcoeff_top] at hcz
    exact one_ne_zero hcz
  have hle : ∀ d ∈ f.support, σ.toSyn d ≤ σ.toSyn (Finsupp.single i p.natDegree) := by
    intro d hd
    have hcd : f.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    rw [hcoeff] at hcd
    split_ifs at hcd with hex
    · rcases hex with ⟨k, rfl⟩
      have hkle : k ≤ p.natDegree := by
        by_contra hgt
        push Not at hgt
        exact hcd (Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using hgt))
      have hle_exp : Finsupp.single i k ≤ Finsupp.single i p.natDegree := by
        intro j
        by_cases hj : j = i
        · subst hj
          simpa using hkle
        · rw [Finsupp.single_eq_of_ne hj, Finsupp.single_eq_of_ne hj]
      exact σ.toSyn_monotone hle_exp
    · exact absurd rfl hcd
  have hdeg : σ.degree f = Finsupp.single i p.natDegree := by
    apply σ.toSyn.injective
    refine le_antisymm ?_ ?_
    · exact σ.degree_le_iff.mpr hle
    · exact σ.le_degree (MvPolynomial.mem_support_iff.mpr (by rw [hcoeff_top]; exact one_ne_zero))
  refine ⟨hf0, hdeg, ?_⟩
  rw [MonomialOrder.leadingCoeff, hdeg, hcoeff_top]

/-- If `ℤ[x_1, ..., x_n] / I` is a finite `ℤ`-algebra, then the Macaulay order ideal `𝒪_σ(I)` is
finite. -/
theorem macaulayOrderIdeal_finite {n : ℕ} (σ : MonomialOrder (Fin n))
    (I : Ideal (MvPolynomial (Fin n) ℤ))
    [Module.Finite ℤ (MvPolynomial (Fin n) ℤ ⧸ I)] :
    (macaulayOrderIdeal σ I).Finite := by
  have hpoly : ∀ i : Fin n, ∃ d : ℕ, ∃ f ∈ I,
      f ≠ 0 ∧ σ.degree f = Finsupp.single i d ∧ σ.leadingCoeff f = 1 := by
    intro i
    rcases exists_monic_univariate_mem_ideal I i with ⟨p, hp, hpI⟩
    rcases degree_aeval_X_of_monic σ i hp with ⟨hf0, hdeg, hlc⟩
    exact ⟨p.natDegree, Polynomial.aeval (X i) p, hpI, hf0, hdeg, hlc⟩
  choose d f hfI hf0 hdeg hlc using hpoly
  have hsub : macaulayOrderIdeal σ I ⊆
      (fun g : Fin n → ℕ ↦ Finsupp.equivFunOnFinite.symm g) ''
        Set.pi Set.univ (fun i : Fin n ↦ Set.Iio (d i)) := by
    intro t ht
    refine ⟨fun i ↦ t i, ?_, by ext i; simp⟩
    intro i _
    change t i < d i
    by_contra hge
    push Not at hge
    have hle_single : Finsupp.single i (d i) ≤ t := by
      intro j
      by_cases hj : j = i
      · subst hj
        simpa using hge
      · rw [Finsupp.single_eq_of_ne hj]
        exact Nat.zero_le _
    set u : Fin n →₀ ℕ := t - Finsupp.single i (d i)
    set g : MvPolynomial (Fin n) ℤ := monomial u (1 : ℤ) * f i
    have hgI : g ∈ I := I.mul_mem_left _ (hfI i)
    have hm0 : (monomial u (1 : ℤ) : MvPolynomial (Fin n) ℤ) ≠ 0 := by
      simp
    have hg0 : g ≠ 0 := mul_ne_zero hm0 (hf0 i)
    have hg_deg : σ.degree g = t := by
      rw [σ.degree_mul hm0 (hf0 i), σ.degree_monomial,
        ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero),
        hdeg i, tsub_add_cancel_of_le hle_single]
    have hg_lc : σ.leadingCoeff g = 1 := by
      rw [σ.leadingCoeff_mul, σ.leadingCoeff_monomial, hlc i, mul_one]
    exact ht ⟨g, hgI, hg0, hg_deg, hg_lc⟩
  refine ((Set.Finite.pi fun i ↦ Set.finite_lt_nat (d i)).image _).subset hsub

end GroebnerAndMacaulay

/-! ### Additive invariant-factor structure and torsion exponent -/

section AdditiveStructure

/-- The torsion submodule of a finitely generated `ℤ`-module is finite. -/
theorem finite_torsion_submodule (R : Type*) [AddCommGroup R] [Module.Finite ℤ R] :
    Finite (Submodule.torsion ℤ R) := by
  have : Module.Finite ℤ (Submodule.torsion ℤ R) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  exact Module.finite_of_fg_torsion (M := Submodule.torsion ℤ R)
    (Submodule.torsion'_isTorsion' (R := ℤ) (M := R) (S := nonZeroDivisors ℤ))

private lemma exists_free_prod_torsion_equiv (R : Type*) [AddCommGroup R] [Module.Finite ℤ R] :
    ∃ r : ℕ, Nonempty (R ≃ₗ[ℤ] (Fin r → ℤ) × Submodule.torsion ℤ R) := by
  have : Module.IsTorsionFree ℤ (R ⧸ Submodule.torsion ℤ R) :=
    Submodule.isTorsionFree_iff_torsion_eq_bot.mpr Submodule.QuotientTorsion.torsion_eq_bot
  have : Module.Finite ℤ (R ⧸ Submodule.torsion ℤ R) := inferInstance
  have : Module.Free ℤ (R ⧸ Submodule.torsion ℤ R) := Module.free_of_finite_type_torsion_free'
  let b := Module.Free.chooseBasis ℤ (R ⧸ Submodule.torsion ℤ R)
  have : Fintype (Module.Free.ChooseBasisIndex ℤ (R ⧸ Submodule.torsion ℤ R)) :=
    Fintype.ofFinite _
  let eF : (R ⧸ Submodule.torsion ℤ R) ≃ₗ[ℤ]
      (Fin (Fintype.card (Module.Free.ChooseBasisIndex ℤ (R ⧸ Submodule.torsion ℤ R))) → ℤ) :=
    (b.equivFun).trans (LinearEquiv.funCongrLeft ℤ ℤ (Fintype.equivFin _).symm)
  obtain ⟨s, hs⟩ :=
    Module.projective_lifting_property (Submodule.torsion ℤ R).mkQ LinearMap.id
      (Submodule.mkQ_surjective _)
  let φ : ((R ⧸ Submodule.torsion ℤ R) × Submodule.torsion ℤ R) →ₗ[ℤ] R :=
    s.coprod (Submodule.torsion ℤ R).subtype
  have hφ_bij : Function.Bijective φ := by
    constructor
    · intro ⟨q₁, t₁⟩ ⟨q₂, t₂⟩ h
      have h' : s (q₁ - q₂) + (t₁ - t₂ : R) = 0 := by
        simpa [φ, map_sub, sub_eq_zero, add_sub_add_comm] using congrArg (· - φ (q₂, t₂)) h
      have hq : q₁ = q₂ := by
        have hmk := congrArg (Submodule.torsion ℤ R).mkQ h'
        have ht0 : (Submodule.torsion ℤ R).mkQ (t₁ - t₂ : R) = 0 :=
          (Submodule.Quotient.mk_eq_zero _).mpr (t₁ - t₂).2
        rw [map_add, ← LinearMap.comp_apply, hs, LinearMap.id_apply, map_zero, ht0, add_zero] at hmk
        exact sub_eq_zero.mp hmk
      subst hq
      simp only [sub_self, map_zero, zero_add] at h'
      have ht : t₁ = t₂ := Subtype.ext (sub_eq_zero.mp h')
      exact Prod.ext rfl ht
    · intro x
      refine ⟨((Submodule.torsion ℤ R).mkQ x, ⟨x - s ((Submodule.torsion ℤ R).mkQ x), ?_⟩), ?_⟩
      · rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub,
          ← LinearMap.comp_apply, hs, LinearMap.id_apply, sub_self]
      · simp [φ]
  let e₁ : R ≃ₗ[ℤ] (R ⧸ Submodule.torsion ℤ R) × Submodule.torsion ℤ R :=
    (LinearEquiv.ofBijective φ hφ_bij).symm
  exact ⟨Fintype.card _, ⟨e₁.trans (eF.prodCongr (LinearEquiv.refl ℤ _))⟩⟩

/-- Every finitely generated `ℤ`-module `R` admits an invariant-factor decomposition
`R ≃ₗ[ℤ] (Fin r → ℤ) × ∀ i : Fin k.length, ZMod k[i]` where `k` is an invariant factor chain
(`1 < d` for all `d ∈ k`, and `k_i ∣ k_j` for `i < j`). -/
theorem additive_invariant_factors (R : Type*) [AddCommGroup R] [Module.Finite ℤ R] :
    ∃ (r : ℕ) (k : List ℕ),
      AddCommGroup.IsInvariantFactorChain k ∧
      Nonempty (R ≃ₗ[ℤ] (Fin r → ℤ) × ∀ i : Fin k.length, ZMod k[i]) := by
  obtain ⟨r, ⟨e₁⟩⟩ := exists_free_prod_torsion_equiv R
  have : Finite (Submodule.torsion ℤ R) := finite_torsion_submodule R
  let k := AddCommGroup.invariantFactors (Submodule.torsion ℤ R)
  have hk := AddCommGroup.isInvariantFactorChain_invariantFactors (G := Submodule.torsion ℤ R)
  obtain ⟨eT⟩ := AddCommGroup.nonempty_addEquiv_invariantFactors (G := Submodule.torsion ℤ R)
  let eT_lin : Submodule.torsion ℤ R ≃ₗ[ℤ] ∀ i : Fin k.length, ZMod k[i] :=
    eT.toIntLinearEquiv
  exact ⟨r, k, hk, ⟨e₁.trans ((LinearEquiv.refl ℤ _).prodCongr eT_lin)⟩⟩

/-- The **torsion exponent** `τ` of a finitely generated `ℤ`-module `R`: the additive group
exponent of the torsion submodule `Submodule.torsion ℤ R` (equal to `1` if `R` is torsion-free,
and equal to the largest invariant factor otherwise). -/
noncomputable def torsionExponent (R : Type*) [AddCommGroup R] : ℕ :=
  AddMonoid.exponent (Submodule.torsion ℤ R)

theorem torsionExponent_def (R : Type*) [AddCommGroup R] :
    torsionExponent R = AddMonoid.exponent (Submodule.torsion ℤ R) := by
  rfl

/-- The torsion exponent of a finitely generated `ℤ`-module is positive. -/
theorem torsionExponent_pos (R : Type*) [AddCommGroup R] [Module.Finite ℤ R] :
    0 < torsionExponent R := by
  have : Finite (Submodule.torsion ℤ R) := finite_torsion_submodule R
  exact Nat.pos_of_ne_zero AddMonoid.exponent_ne_zero_of_finite

/-- The torsion exponent annihilates every torsion element of `R`. -/
theorem torsionExponent_smul_eq_zero {R : Type*} [AddCommGroup R]
    {x : R} (hx : x ∈ Submodule.torsion ℤ R) :
    (torsionExponent R : ℤ) • x = 0 := by
  have h : torsionExponent R • (⟨x, hx⟩ : Submodule.torsion ℤ R) = 0 :=
    AddMonoid.exponent_nsmul_eq_zero (⟨x, hx⟩ : Submodule.torsion ℤ R)
  have hval := congrArg Subtype.val h
  simpa [natCast_zsmul] using hval

/-- Any natural number annihilating `Submodule.torsion ℤ R` is divisible by `torsionExponent R`. -/
theorem torsionExponent_dvd_of_forall_smul_eq_zero {R : Type*} [AddCommGroup R]
    {m : ℕ} (hm : ∀ x ∈ Submodule.torsion ℤ R, (m : ℤ) • x = 0) :
    torsionExponent R ∣ m := by
  rw [torsionExponent, AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero]
  intro ⟨x, hx⟩
  ext
  simpa [natCast_zsmul] using hm x hx

/-- For a finitely generated `ℤ`-module `R` with nontrivial torsion, `torsionExponent R` equals
the largest invariant factor of `Submodule.torsion ℤ R`. -/
theorem torsionExponent_eq_getLast_invariantFactors (R : Type*) [AddCommGroup R]
    [Module.Finite ℤ R]
    (hne : @AddCommGroup.invariantFactors (Submodule.torsion ℤ R) _
      (finite_torsion_submodule R) ≠ []) :
    torsionExponent R =
      (@AddCommGroup.invariantFactors (Submodule.torsion ℤ R) _
        (finite_torsion_submodule R)).getLast hne := by
  exact (@AddCommGroup.getLast_invariantFactors_eq_exponent (Submodule.torsion ℤ R) _
    (finite_torsion_submodule R) hne).symm

/-- An additive abelian group has torsion exponent `1` if and only if it is torsion-free. -/
theorem torsionExponent_eq_one_iff (R : Type*) [AddCommGroup R] :
    torsionExponent R = 1 ↔ Module.IsTorsionFree ℤ R := by
  constructor
  · intro h1
    rw [Submodule.isTorsionFree_iff_torsion_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    have := torsionExponent_smul_eq_zero hx
    simpa [h1] using this
  · intro htf
    have hbot : Submodule.torsion ℤ R = ⊥ :=
      Submodule.isTorsionFree_iff_torsion_eq_bot.mp htf
    have hdvd : torsionExponent R ∣ 1 :=
      torsionExponent_dvd_of_forall_smul_eq_zero fun x hx ↦ by
        rw [hbot] at hx
        simp [(Submodule.mem_bot ℤ).mp hx]
    exact Nat.dvd_one.mp hdvd

end AdditiveStructure

end Papers.arxiv_2405_07002
