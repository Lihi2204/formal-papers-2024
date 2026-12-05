module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Calderini, Alessio Caminata, Irene
   Villa, "A new multivariate primitive from CCZ equivalence", arXiv:2405.20968,
   https://arxiv.org/abs/2405.20968. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2405_20968.Pesto

import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.RestrictSupport
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Security Analysis of `Pesto`

This module formalizes Section 5 of Calderini, Caminata, and
Villa, *A new multivariate primitive from CCZ equivalence* (`arXiv:2405.20968`):

- Section 5.1 (Importance of $A_2$): recovering $A_2$ and isolating the quadratic block
  $x - \mathfrak{q}(y)$ reduces inverting $G_{\mathrm{pub}}(z) = c$ to solving $U(c'_T, y) = c'_U$
  (`a2_recovery_inversion`).
- Section 5.2: cardinality of the degree-3/4 monomial set
  $|\Delta| = \binom{n+4}{4} - \binom{n+2}{2} = (n+2)(n+1)(n^2 + 7n)/24$
  (`natCard_deg34Monomials`), the coefficient matrix $A$ (`highDegLinMap`) with $m$ rows and
  $|\Delta|$ columns, kernel characterization `mem_ker_highDegLinMap_iff`, solution-set cardinality
  $q^r$, and lower bound `t ≤ r` for every `PestoScheme`.
- Section 5.3 (Linear structures):
  - Definition 4: `discreteDeriv`, `IsLinearStructure`, and additive
    subgroup structure `linearStructureAddSubgroup`.
  - Formalization note on Lemma 1 (unlabeled): compiling disproof over $\mathbb{F}_4$
    (`linearStructure_not_submodule_general`, $f(x_1, x_2) = (x_1^2 + x_1) x_2$), plus sharp
    repairs: $\mathbb{F}_p$-subspace for every function (`linearStructurePrimeSubfieldSubmodule`),
    full $K$-subspace over prime fields (`linearStructurePrimeFieldSubmodule`), and full
    $K$-subspace over every finite field for all functions of degree $\le 2$
    (`linearStructureSubmoduleOfAlgDegLeTwo` — the exact class used in Steps 1–3).
  - Lemma 2: `isLinearStructure_component_affineEquiv_iff` and
    multiset invariance `multiset_card_linearStructures_affineEquiv`.
  - Steps 1–3: the $t$-dimensional common linear-structure subspace `pestoCommonLSSubspace`,
    at least $q^t - 1$ quadratic components sharing at least $q^t$ linear structures, intersection
    inclusion/equality, and partial recovery of $L_2^{-1}$ (including exact recovery of the first
    column up to nonzero scalar when $t = 1$).
- Section 5.4 (Linearization attack for $s = 0$): explicit quadratic equations
  $B(\mathfrak{i}, \mathfrak{o}) = 0$ (`linearizationPoly`) vanishing on all `(z, G_pub z)`,
  affine in input $\mathfrak{i}$ for every fixed output $\mathfrak{o}$, and biaffine when $U$
  has no $x_i x_j$ terms (in particular for $t = 1$ with no $x_1^2$ term).
- Section 5.5: the first $t$ coordinates of $G$ form an
  Oil-and-Vinegar system with $n - t$ vinegar variables $y$ and $t$ oil variables $x$
  (`twistedPoly_head_isOV`).
-/

public section

namespace Papers.arxiv_2405_20968

open MvPolynomial

section Section51ImportanceOfA2

/-- Section 5.1 (The importance of $A_2$): composing $G_{\mathrm{pub}}$ with $A_2^{-1}$ gives
$\bar G = A_1 \circ G$, and once $A_2$ is known and the $x - \mathfrak{q}(y)$ block is isolated,
finding a preimage of $c$ under $G_{\mathrm{pub}}$ reduces to solving $U(c'_T, y) = c'_U$ (the
same OV system with $s$ extra vinegar variables solved by a legitimate user). -/
theorem a2_recovery_inversion {K : Type*} [Field K] {n m t s : ℕ}
    {htn : t ≤ n} {htm : t ≤ m} {hs : t + s ≤ n}
    (S : PestoScheme K n m t s htn htm hs) :
    (S.publicMap ∘ S.A₂.symm = S.A₁ ∘ S.twistedMap) ∧
    ∀ (c : Fin m → K) (y : Fin (n - t) → K),
      let c' := splitVecEquiv K htm (S.A₁.symm c)
      let x := c'.1 + S.qMap y
      S.publicMap (S.A₂.symm ((splitVecEquiv K htn).symm (x, y))) = c ↔ S.uMap c'.1 y = c'.2 := by
  constructor
  · ext z i
    simp [PestoScheme.publicMap_apply]
  · intro c y c' x
    rw [PestoScheme.publicMap_apply, AffineEquiv.apply_symm_apply,
      PestoScheme.twistedMap_apply, combineMap_apply, LinearEquiv.apply_symm_apply]
    dsimp only
    have hsub : x - S.qMap y = c'.1 := add_sub_cancel_right c'.1 (S.qMap y)
    rw [hsub]
    constructor
    · intro h
      have h1 : (splitVecEquiv K htm).symm (c'.1, S.uMap c'.1 y) = S.A₁.symm c := by
        rw [← h, AffineEquiv.symm_apply_apply]
      have h2 := congrArg (fun v ↦ (splitVecEquiv K htm v).2) h1
      simpa [c'] using h2
    · intro hu
      rw [hu]
      dsimp only [c']
      rw [LinearEquiv.symm_apply_apply, AffineEquiv.apply_symm_apply]

end Section51ImportanceOfA2

section Section52IsolatingQuadratic

/-- The set $\Delta$ of all monomials of total degree $3$ or $4$ in $n$ variables
(Section 5.2). -/
def deg34Monomials (n : ℕ) : Type :=
  { d : Fin n →₀ ℕ // 3 ≤ d.degree ∧ d.degree ≤ 4 }

private lemma finite_degLe (n r : ℕ) : Finite { d : Fin n →₀ ℕ // d.degree ≤ r } := by
  have _ : Module.Finite ℚ (MvPolynomial.restrictTotalDegree (Fin n) ℚ r) :=
    Module.finite_of_finrank_pos (by
      rw [TauCeti.finrank_restrictTotalDegree, Fintype.card_fin]
      exact Nat.choose_pos (by omega))
  exact Module.Finite.finite_basis (MvPolynomial.basisRestrictTotalDegree (Fin n) ℚ r)

private lemma natCard_degLe (n r : ℕ) :
    Nat.card { d : Fin n →₀ ℕ // d.degree ≤ r } = (n + r).choose r := by
  have h1 := TauCeti.finrank_restrictTotalDegree (Fin n) ℚ r
  have h2 : Module.finrank ℚ (MvPolynomial.restrictTotalDegree (Fin n) ℚ r) =
      Nat.card { d : Fin n →₀ ℕ // d.degree ≤ r } := by
    rw [MvPolynomial.restrictTotalDegree_eq_restrictSupport, MvPolynomial.finrank_restrictSupport]
    rfl
  rw [← h2, h1, Fintype.card_fin, add_comm, Nat.choose_symm_add]

/-- Section 5.2: exact cardinality of the degree-3/4 monomial set $\Delta$:
$|\Delta| = \binom{n+4}{4} - \binom{n+2}{2}$ and
$24 |\Delta| = (n + 2)(n + 1)(n^2 + 7n)$. -/
theorem natCard_deg34Monomials (n : ℕ) :
    Nat.card (deg34Monomials n) = (n + 4).choose 4 - (n + 2).choose 2 ∧
    24 * Nat.card (deg34Monomials n) = (n + 2) * (n + 1) * (n ^ 2 + 7 * n) := by
  have : Finite { d : Fin n →₀ ℕ // d.degree ≤ 2 } := finite_degLe n 2
  have : Finite { d : Fin n →₀ ℕ // d.degree ≤ 4 } := finite_degLe n 4
  have : Finite (deg34Monomials n) :=
    Finite.of_injective (fun x ↦ (⟨x.1, x.2.2⟩ : { d : Fin n →₀ ℕ // d.degree ≤ 4 }))
      (fun a b h ↦ Subtype.ext (by simpa using congrArg Subtype.val h))
  let e : { d : Fin n →₀ ℕ // d.degree ≤ 4 } ≃
      ({ d : Fin n →₀ ℕ // d.degree ≤ 2 } ⊕ deg34Monomials n) :=
    { toFun := fun ⟨d, hd⟩ ↦
        if h2 : d.degree ≤ 2 then Sum.inl ⟨d, h2⟩ else Sum.inr ⟨d, ⟨by omega, hd⟩⟩
      invFun := fun u ↦ match u with
        | Sum.inl ⟨d, hd⟩ => ⟨d, by omega⟩
        | Sum.inr ⟨d, hd⟩ => ⟨d, hd.2⟩
      left_inv := fun ⟨d, hd⟩ ↦ by dsimp only; split_ifs <;> rfl
      right_inv := fun u ↦ by
        cases u with
        | inl x => rcases x with ⟨d, hd⟩; simp [hd]
        | inr y =>
          rcases y with ⟨d, ⟨h3, h4⟩⟩
          have hn : ¬ (d.degree ≤ 2) := by omega
          simp [hn] }
  have hsum : (n + 4).choose 4 = (n + 2).choose 2 + Nat.card (deg34Monomials n) := by
    have h := Nat.card_congr e
    rw [Nat.card_sum, natCard_degLe n 4, natCard_degLe n 2] at h
    exact h
  have h1 : Nat.card (deg34Monomials n) = (n + 4).choose 4 - (n + 2).choose 2 := by omega
  refine ⟨h1, ?_⟩
  have h4 : 24 * (n + 4).choose 4 = (n + 4) * (n + 3) * (n + 2) * (n + 1) := by
    have hdf := Nat.descFactorial_eq_factorial_mul_choose (n + 4) 4
    have hf : Nat.factorial 4 = 24 := by decide
    have hd : (n + 4).descFactorial 4 = (n + 4) * (n + 3) * (n + 2) * (n + 1) := by
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero]
      have h3 : n + 4 - 1 = n + 3 := by omega
      have h2 : n + 4 - 2 = n + 2 := by omega
      have h1' : n + 4 - 3 = n + 1 := by omega
      rw [h3, h2, h1']
      ring
    rw [hf] at hdf
    rw [← hdf, hd]
  have h2 : 2 * (n + 2).choose 2 = (n + 2) * (n + 1) := by
    have hdf := Nat.descFactorial_eq_factorial_mul_choose (n + 2) 2
    have hf : Nat.factorial 2 = 2 := by decide
    have hd : (n + 2).descFactorial 2 = (n + 2) * (n + 1) := by
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero]
      have h1' : n + 2 - 1 = n + 1 := by omega
      rw [h1']
      ring
    rw [hf] at hdf
    rw [← hdf, hd]
  have hmul : 24 * ((n + 2).choose 2 + Nat.card (deg34Monomials n)) =
      24 * (n + 4).choose 4 := by rw [← hsum]
  nlinarith

/-- The matrix $A$ of Section 5.2 with $m$ rows (one per
equation of $P$) and $|\Delta|$ columns, whose `(i, d)` entry is the coefficient of monomial `d`
in polynomial `P i`. -/
noncomputable def highDegMatrix {K : Type*} [CommSemiring K] {n m : ℕ}
    (P : Fin m → MvPolynomial (Fin n) K) : Matrix (Fin m) (deg34Monomials n) K :=
  fun i d ↦ (P i).coeff d.1

/-- The linear map `lam ↦ Aᵀ lam` (Section 5.2): maps a coefficient vector `lam : Fin m → K` to
the degree-3/4 coefficients of the linear combination `∑ i, C (lam i) * P i`. -/
noncomputable def highDegLinMap {K : Type*} [CommRing K] {n m : ℕ}
    (P : Fin m → MvPolynomial (Fin n) K) :
    (Fin m → K) →ₗ[K] (deg34Monomials n → K) where
  toFun lam d := ∑ i : Fin m, (highDegMatrix P).transpose d i * lam i
  map_add' x y := by
    ext d
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    ext d
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

/-- Section 5.2: For quartic polynomials `P : Fin m → MvPolynomial (Fin n) K`, a vector `lam` lies
in `ker(Aᵀ)` if and only if the linear combination `∑ i, C (lam i) * P i` has total degree at
most `2`. -/
theorem mem_ker_highDegLinMap_iff {K : Type*} [CommRing K] {n m : ℕ}
    (P : Fin m → MvPolynomial (Fin n) K)
    (hP : ∀ i, P i ∈ MvPolynomial.restrictTotalDegree (Fin n) K 4) (lam : Fin m → K) :
    lam ∈ LinearMap.ker (highDegLinMap P) ↔
      (∑ i : Fin m, C (lam i) * P i) ∈ MvPolynomial.restrictTotalDegree (Fin n) K 2 := by
  have hcoeff : ∀ d : Fin n →₀ ℕ,
      (∑ i : Fin m, C (lam i) * P i).coeff d = ∑ i : Fin m, (P i).coeff d * lam i := by
    intro d
    rw [MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MvPolynomial.coeff_C_mul, mul_comm]
  have hdeg4 : (∑ i : Fin m, C (lam i) * P i).totalDegree ≤ 4 := by
    refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun i _ ↦ ?_)
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    have hi4 := hP i
    rw [MvPolynomial.mem_restrictTotalDegree] at hi4
    exact hi4
  constructor
  · intro hker
    rw [MvPolynomial.mem_restrictTotalDegree, MvPolynomial.totalDegree]
    refine Finset.sup_le fun d hd ↦ ?_
    have hdeq : d.degree = d.sum (fun _ e ↦ e) := rfl
    have hd4 : d.degree ≤ 4 := le_trans (MvPolynomial.le_totalDegree hd) hdeg4
    by_contra hgt
    have h3 : 3 ≤ d.degree := by omega
    have h0 : ∑ i : Fin m, (P i).coeff d * lam i = 0 := congrFun hker ⟨d, ⟨h3, hd4⟩⟩
    have hne : (∑ i : Fin m, C (lam i) * P i).coeff d ≠ 0 :=
      MvPolynomial.mem_support_iff.mp hd
    rw [hcoeff d] at hne
    exact hne h0
  · intro h2
    rw [LinearMap.mem_ker]
    ext ⟨d, h3, h4⟩
    change ∑ i : Fin m, (P i).coeff d * lam i = 0
    rw [← hcoeff d]
    by_contra hne
    have hmem : d ∈ (∑ i : Fin m, C (lam i) * P i).support :=
      MvPolynomial.mem_support_iff.mpr hne
    rw [MvPolynomial.mem_restrictTotalDegree] at h2
    have hle : d.degree ≤ 2 := le_trans (MvPolynomial.le_totalDegree hmem) h2
    omega

/-- Section 5.2: the solution set $\ker(A^T)$ has `Nat.card = (Nat.card K)^r` where
`r = dim_K ker(Aᵀ)` (in particular `q^r` over a finite field $\mathbb{F}_q$). -/
theorem natCard_ker_highDegLinMap {K : Type*} [Field K] {n m : ℕ}
    (P : Fin m → MvPolynomial (Fin n) K) :
    Nat.card (LinearMap.ker (highDegLinMap P)) =
      Nat.card K ^ Module.finrank K (LinearMap.ker (highDegLinMap P)) := by
  let b := Module.finBasis K (LinearMap.ker (highDegLinMap P))
  have h1 := Nat.card_congr b.equivFun.toEquiv
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin _), Fintype.card_fin] at h1
  exact h1

/-- The $k$-dimensional coordinate subspace $K^k \times \{0_{d - k}\} \subseteq K^d$. -/
def headSubspace (K : Type*) [Field K] {d k : ℕ} (_hk : k ≤ d) :
    Submodule K (Fin d → K) where
  carrier := { v | ∀ i : Fin d, k ≤ i.1 → v i = 0 }
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  zero_mem' _ _ := rfl
  smul_mem' c a ha i hi := by simp [ha i hi]

/-- Membership characterization of `headSubspace`. -/
theorem mem_headSubspace_iff {K : Type*} [Field K] {d k : ℕ} {hk : k ≤ d} (v : Fin d → K) :
    v ∈ headSubspace K hk ↔ ∀ i : Fin d, k ≤ i.1 → v i = 0 := by
  rfl

/-- `headSubspace K hk` is linearly equivalent to `Fin k → K`, so it has `finrank = k`. -/
theorem finrank_headSubspace (K : Type*) [Field K] {d k : ℕ} (hk : k ≤ d) :
    Module.finrank K (headSubspace K hk) = k := by
  let e : headSubspace K hk ≃ₗ[K] (Fin k → K) :=
    { toFun := fun ⟨v, _⟩ i ↦ v ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩
      invFun := fun u ↦ ⟨(splitVecEquiv K hk).symm (u, 0),
        (mem_headSubspace_iff _).mpr fun i hi ↦ by
          have hn : ¬ (i.1 < k) := by omega
          rw [splitVecEquiv_symm_apply_ge K hk (u, 0) i hn]
          rfl⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun ⟨v, hv⟩ ↦ by
        apply Subtype.ext
        ext i
        dsimp only
        by_cases hi : i.1 < k
        · rw [splitVecEquiv_symm_apply_lt K hk _ i hi]
        · rw [splitVecEquiv_symm_apply_ge K hk _ i hi]
          exact (hv i (by omega)).symm
      right_inv := fun u ↦ by
        ext i
        dsimp only
        rw [splitVecEquiv_symm_apply_lt K hk (u, 0) ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩ i.2] }
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_fin]

/-- Cardinality of `headSubspace K hk` is `(Nat.card K)^k`. -/
theorem natCard_headSubspace (K : Type*) [Field K] {d k : ℕ} (hk : k ≤ d) :
    Nat.card (headSubspace K hk) = Nat.card K ^ k := by
  let b := Module.finBasis K (headSubspace K hk)
  have h1 := Nat.card_congr b.equivFun.toEquiv
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin _), Fintype.card_fin,
    finrank_headSubspace] at h1
  exact h1

/-- Section 5.2: for every `PestoScheme`, the $t$-dimensional subspace
`(adjointEquiv S.A₁.linear)⁻¹(K^t × {0})` lies inside `ker(Aᵀ)`, hence `t ≤ dim ker(Aᵀ)`. -/
theorem pesto_highDegKernel_finrank_ge {K : Type*} [Field K] {n m t s : ℕ}
    {htn : t ≤ n} {htm : t ≤ m} {hs : t + s ≤ n}
    (S : PestoScheme K n m t s htn htm hs) :
    Submodule.comap (adjointEquiv S.A₁.linear).toLinearMap (headSubspace K htm) ≤
      LinearMap.ker (highDegLinMap S.publicPoly) ∧
    t ≤ Module.finrank K (LinearMap.ker (highDegLinMap S.publicPoly)) := by
  have hle : Submodule.comap (adjointEquiv S.A₁.linear).toLinearMap (headSubspace K htm) ≤
      LinearMap.ker (highDegLinMap S.publicPoly) := by
    intro lam hlam
    rw [mem_ker_highDegLinMap_iff S.publicPoly S.publicPoly_mem_restrictTotalDegree_four]
    have hpoly : ∑ i : Fin m, C (lam i) * S.publicPoly i =
        MvPolynomial.aeval (affinePoly S.A₂.toAffineMap)
          (C (∑ i : Fin m, lam i * S.A₁ 0 i) +
            ∑ j : Fin m, C ((adjointEquiv S.A₁.linear lam) j) * S.twistedPoly j) := by
      have hinner : ∑ i : Fin m, C (lam i) *
            MvPolynomial.aeval S.twistedPoly (affinePoly S.A₁.toAffineMap i) =
          C (∑ i : Fin m, lam i * S.A₁ 0 i) +
            ∑ j : Fin m, C ((adjointEquiv S.A₁.linear lam) j) * S.twistedPoly j := by
        simp_rw [affinePoly_eq, map_add, map_sum, map_mul, MvPolynomial.aeval_C,
          MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq, mul_add, Finset.mul_sum,
          Finset.sum_add_distrib, ← mul_assoc, ← MvPolynomial.C_mul]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_mul, ← map_sum]
        congr 2
        have hadj := dotProduct_apply_eq_adjointEquiv_dotProduct S.A₁.linear lam
          (Pi.single j (1 : K))
        simp only [dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hadj
        exact hadj
      calc
        ∑ i : Fin m, C (lam i) * S.publicPoly i
            = ∑ i : Fin m, MvPolynomial.aeval (affinePoly S.A₂.toAffineMap)
                (C (lam i) * MvPolynomial.aeval S.twistedPoly (affinePoly S.A₁.toAffineMap i)) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [PestoScheme.publicPoly_eq, map_mul, MvPolynomial.aeval_C,
                MvPolynomial.algebraMap_eq]
        _ = MvPolynomial.aeval (affinePoly S.A₂.toAffineMap)
              (∑ i : Fin m, C (lam i) *
                MvPolynomial.aeval S.twistedPoly (affinePoly S.A₁.toAffineMap i)) := by
              rw [map_sum]
        _ = _ := by rw [hinner]
    rw [hpoly, MvPolynomial.mem_restrictTotalDegree]
    have hdeg : (C (∑ i : Fin m, lam i * S.A₁ 0 i) +
        ∑ j : Fin m, C ((adjointEquiv S.A₁.linear lam) j) * S.twistedPoly j).totalDegree ≤ 2 := by
      refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
      · rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 2
      · refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun j _ ↦ ?_)
        by_cases hj : j.1 < t
        · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
          rw [MvPolynomial.totalDegree_C, zero_add]
          exact S.twistedPoly_head_totalDegree_le_two j hj
        · have h0 : adjointEquiv S.A₁.linear lam j = 0 := hlam j (by omega)
          rw [h0, map_zero, zero_mul, MvPolynomial.totalDegree_zero]
          exact Nat.zero_le 2
    calc
      (MvPolynomial.aeval (affinePoly S.A₂.toAffineMap) _).totalDegree
          ≤ _ * 1 := totalDegree_aeval_le _ _ 1 (totalDegree_affinePoly_le_one S.A₂.toAffineMap)
      _ ≤ 2 * 1 := Nat.mul_le_mul_right 1 hdeg
      _ = 2 := Nat.mul_one 2
  refine ⟨hle, ?_⟩
  have heq : Module.finrank K
      (Submodule.comap (adjointEquiv S.A₁.linear).toLinearMap (headSubspace K htm)) = t := by
    let e : Submodule.comap (adjointEquiv S.A₁.linear).toLinearMap (headSubspace K htm) ≃ₗ[K]
        headSubspace K htm :=
      { toFun := fun ⟨v, hv⟩ ↦ ⟨adjointEquiv S.A₁.linear v, hv⟩
        invFun := fun ⟨u, hu⟩ ↦ ⟨(adjointEquiv S.A₁.linear).symm u, by
          change adjointEquiv S.A₁.linear ((adjointEquiv S.A₁.linear).symm u) ∈ headSubspace K htm
          simpa using hu⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _)
        left_inv := fun ⟨v, _⟩ ↦ Subtype.ext ((adjointEquiv S.A₁.linear).symm_apply_apply v)
        right_inv := fun ⟨u, _⟩ ↦ Subtype.ext ((adjointEquiv S.A₁.linear).apply_symm_apply u) }
    rw [e.finrank_eq, finrank_headSubspace]
  exact le_trans (le_of_eq heq.symm) (Submodule.finrank_mono hle)

end Section52IsolatingQuadratic

section Section53LinearStructures

/-- Discrete derivative $D_a f(x) := f(x + a) - f(x)$ (Definition 4). -/
def discreteDeriv {K : Type*} [AddGroup K] {n : ℕ}
    (f : (Fin n → K) → K) (a x : Fin n → K) : K :=
  f (x + a) - f x

/-- Evaluation formula for `discreteDeriv`. -/
theorem discreteDeriv_apply {K : Type*} [AddGroup K] {n : ℕ}
    (f : (Fin n → K) → K) (a x : Fin n → K) :
    discreteDeriv f a x = f (x + a) - f x := by
  rfl

/-- Definition 4: `a ∈ K^n` is a *linear structure* of `f : K^n → K`
if its discrete derivative `D_a f(x) = f(x + a) - f(x)` is constant in `x`. -/
def IsLinearStructure {K : Type*} [AddGroup K] {n : ℕ}
    (f : (Fin n → K) → K) (a : Fin n → K) : Prop :=
  ∃ c : K, ∀ x : Fin n → K, discreteDeriv f a x = c

/-- Characterization of `IsLinearStructure` via the value at `0`. -/
theorem isLinearStructure_iff {K : Type*} [AddGroup K] {n : ℕ}
    (f : (Fin n → K) → K) (a : Fin n → K) :
    IsLinearStructure f a ↔ ∀ x : Fin n → K, discreteDeriv f a x = discreteDeriv f a 0 := by
  constructor
  · rintro ⟨c, hc⟩ x
    rw [hc x, hc 0]
  · intro h
    exact ⟨discreteDeriv f a 0, h⟩

/-- The set of linear structures of ANY function `f : K^n → K` is always an additive subgroup of
`K^n` (first part of Lemma 1, Section 5.3). -/
def linearStructureAddSubgroup {K : Type*} [AddCommGroup K] {n : ℕ}
    (f : (Fin n → K) → K) : AddSubgroup (Fin n → K) where
  carrier := { a | IsLinearStructure f a }
  zero_mem' := ⟨0, fun x ↦ by simp [discreteDeriv]⟩
  add_mem' := by
    rintro a b ⟨ca, hca⟩ ⟨cb, hcb⟩
    refine ⟨cb + ca, fun x ↦ ?_⟩
    rw [discreteDeriv_apply]
    have h1 : f (x + (a + b)) - f x = (f ((x + a) + b) - f (x + a)) + (f (x + a) - f x) := by
      rw [add_assoc, sub_add_sub_cancel]
    rw [h1]
    exact congrArg₂ (· + ·) (hcb (x + a)) (hca x)
  neg_mem' := by
    rintro a ⟨ca, hca⟩
    refine ⟨-ca, fun x ↦ ?_⟩
    rw [discreteDeriv_apply]
    have h1 := hca (x + -a)
    rw [discreteDeriv_apply, add_assoc, neg_add_cancel, add_zero] at h1
    rw [← neg_sub, h1]

/-- Formalization note on Lemma 1 (Section 5.3, unlabeled): the claim that the linear structures
of an *arbitrary* function $f : \mathbb{F}_q^n \to \mathbb{F}_q$ form an $\mathbb{F}_q$-vector
subspace is FALSE over non-prime finite fields ($q = p^k, k \ge 2$). Witness: over $\mathbb{F}_4$,
the degree-3 function $f(x_1, x_2) = (x_1^2 + x_1) x_2$ has $(1, 0)$ as a linear structure
($D_{(1,0)} f \equiv 0$), whereas $\omega \cdot (1, 0) = (\omega, 0)$ (for $\omega \notin
\mathbb{F}_2$) is NOT a linear structure ($D_{(\omega, 0)} f(x_1, x_2) = x_2$). -/
theorem linearStructure_not_submodule_general :
    ∃ (K : Type) (_ : Field K) (_ : Finite K), Nat.card K = 4 ∧
      ∃ (f : (Fin 2 → K) → K) (a : Fin 2 → K) (c : K),
        IsLinearStructure f a ∧ ¬ IsLinearStructure f (c • a) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K := GaloisField 2 2
  have hcard : Nat.card K = 4 := by
    simpa using GaloisField.card 2 2 (by decide)
  have h2 : (2 : K) = 0 := by
    have h := map_natCast (algebraMap (ZMod 2) K) 2
    rw [show ((2 : ℕ) : ZMod 2) = 0 from rfl, map_zero] at h
    simpa using h.symm
  let : Fintype K := Fintype.ofFinite K
  have hfcard : Fintype.card K = 4 := by
    rw [← Nat.card_eq_fintype_card]
    exact hcard
  have hexω : ∃ ω : K, ω ≠ 0 ∧ ω ≠ 1 := by
    have hlt : ({0, 1} : Finset K).card < (Finset.univ : Finset K).card := by
      rw [Finset.card_univ, hfcard]
      exact lt_of_le_of_lt (Finset.card_le_two) (by decide)
    rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨ω, _, hnot⟩
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact ⟨ω, hnot.1, hnot.2⟩
  rcases hexω with ⟨ω, hω0, hω1⟩
  have hω_sq : ω ^ 2 + ω = 1 := by
    have hucard : Fintype.card Kˣ = 3 := by
      rw [Fintype.card_units, hfcard]
    have hpow : (Units.mk0 ω hω0) ^ 3 = 1 := by
      rw [← hucard]
      exact pow_card_eq_one
    have hω3 : ω ^ 3 = 1 := congrArg Units.val hpow
    have hfac : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by
      have : (ω - 1) * (ω ^ 2 + ω + 1) = ω ^ 3 - 1 := by ring
      rw [this, hω3, sub_self]
    have hne : ω - 1 ≠ 0 := sub_ne_zero.mpr hω1
    have h0 : ω ^ 2 + ω + 1 = 0 := (mul_eq_zero.mp hfac).resolve_left hne
    have hadd : ω ^ 2 + ω = (ω ^ 2 + ω + 1) + 1 - 2 := by ring
    rw [hadd, h0, zero_add, h2, sub_zero]
  let f : (Fin 2 → K) → K := fun x ↦ (x 0 ^ 2 + x 0) * x 1
  let a : Fin 2 → K := ![1, 0]
  refine ⟨K, inferInstance, inferInstance, hcard, f, a, ω, ?_, ?_⟩
  · refine ⟨0, fun x ↦ ?_⟩
    rw [discreteDeriv_apply]
    dsimp only [f, a, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    have hx : (x 0 + 1) ^ 2 + (x 0 + 1) = (x 0 ^ 2 + x 0) + 2 * (x 0 + 1) := by ring
    rw [hx, h2, zero_mul, add_zero, add_zero, sub_self]
  · intro hls
    rw [isLinearStructure_iff] at hls
    have hval := hls ![0, 1]
    rw [discreteDeriv_apply, discreteDeriv_apply] at hval
    dsimp only [f, a, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hval
    have hleft : ((0 + ω * 1) ^ 2 + (0 + ω * 1)) * (1 + ω * 0) - (0 ^ 2 + 0) * 1 = 1 := by
      rw [mul_one, mul_zero, zero_add, add_zero, hω_sq]
      ring
    have hright : ((0 + ω * 1) ^ 2 + (0 + ω * 1)) * (0 + ω * 0) - (0 ^ 2 + 0) * 0 = 0 := by ring
    rw [hleft, hright] at hval
    exact one_ne_zero hval

/-- Sharp repair 1 of Lemma 1 (Section 5.3): over EVERY prime field $\mathbb{F}_p$ (more
generally any finite field $K$ with $|K| = \mathrm{char}(K)$), the linear structures of ANY
function $f : K^n \to K$ form a $K$-vector subspace of $K^n$. -/
def linearStructurePrimeFieldSubmodule {K : Type*} [Field K] [Finite K] {n : ℕ}
    (hprime : Nat.card K = ringChar K) (f : (Fin n → K) → K) :
    Submodule K (Fin n → K) where
  carrier := { a | IsLinearStructure f a }
  add_mem' ha hb := (linearStructureAddSubgroup f).add_mem ha hb
  zero_mem' := (linearStructureAddSubgroup f).zero_mem
  smul_mem' c a ha := by
    have hpos : 0 < ringChar K := by
      rw [← hprime]
      exact Nat.card_pos
    have hcast_surj : Function.Surjective (Nat.cast : ℕ → K) := by
      let p := ringChar K
      have : NeZero p := ⟨Nat.ne_of_gt hpos⟩
      have : Fact (Nat.Prime p) := CharP.char_is_prime_of_pos K p
      let φ : ZMod p →+* K := ZMod.castHom (dvd_refl p) K
      have hinj : Function.Injective φ := RingHom.injective φ
      let : Fintype K := Fintype.ofFinite K
      have hcard_eq : Fintype.card (ZMod p) = Fintype.card K := by
        rw [ZMod.card, ← Nat.card_eq_fintype_card, hprime]
      have hsurj_zmod : Function.Surjective φ :=
        (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq hcard_eq)).mp hinj
      intro x
      rcases hsurj_zmod x with ⟨z, rfl⟩
      refine ⟨z.val, ?_⟩
      simp [φ]
    rcases hcast_surj c with ⟨k, rfl⟩
    have hsmul : ((k : ℕ) : K) • a = k • a := by
      ext i
      simp
    rw [hsmul]
    exact (linearStructureAddSubgroup f).nsmul_mem ha k

/-- Sharp repair 2 of Lemma 1 (Section 5.3): for EVERY function $f : K^n \to K$ over EVERY
finite field $K$ of characteristic $p$, the linear structures of $f$ form an $\mathbb{F}_p$-vector
subspace (i.e. a `ZMod (ringChar K)`-submodule). -/
def linearStructurePrimeSubfieldSubmodule {K : Type*} [Field K] [Finite K]
    (p : ℕ) [CharP K p] [Algebra (ZMod p) K] {n : ℕ} (f : (Fin n → K) → K) :
    Submodule (ZMod p) (Fin n → K) where
  carrier := { a | IsLinearStructure f a }
  add_mem' ha hb := (linearStructureAddSubgroup f).add_mem ha hb
  zero_mem' := (linearStructureAddSubgroup f).zero_mem
  smul_mem' c a ha := by
    have hp : p ≠ 0 := CharP.char_ne_zero_of_finite K p
    have : NeZero p := ⟨hp⟩
    have hsmul : c • a = c.val • a := by
      ext i
      simp only [Pi.smul_apply, Algebra.smul_def]
      congr 1
      conv_lhs => rw [← ZMod.natCast_zmod_val c]
      exact map_natCast (algebraMap (ZMod p) K) c.val
    rw [hsmul]
    exact (linearStructureAddSubgroup f).nsmul_mem ha c.val

private lemma eval_polar_smul_of_deg_le_two {K : Type*} [Field K] {n : ℕ}
    (P : MvPolynomial (Fin n) K) (hP : P.totalDegree ≤ 2) (c : K) (a x : Fin n → K) :
    let f := fun z : Fin n → K ↦ MvPolynomial.eval z P
    f (x + c • a) - f x - f (c • a) + f 0 = c * (f (x + a) - f x - f a + f 0) := by
  classical
  have hmono : ∀ (d : Fin n →₀ ℕ) (r : K), d.degree ≤ 2 →
      let g := fun z : Fin n → K ↦ MvPolynomial.eval z (MvPolynomial.monomial d r)
      g (x + c • a) - g x - g (c • a) + g 0 = c * (g (x + a) - g x - g a + g 0) := by
    intro d r hd g
    have hd_cases : d.degree = 0 ∨ d.degree = 1 ∨ d.degree = 2 := by omega
    rcases hd_cases with h0 | h1 | h2
    · have hd0 : d = 0 := by
        ext i
        have hle : d i ≤ d.degree := by
          change d i ≤ d.sum (fun _ e ↦ e)
          rw [Finsupp.sum_fintype d (fun _ e ↦ e) (fun _ ↦ rfl)]
          exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        change d i = 0
        omega
      subst hd0
      simp only [g, MvPolynomial.eval_monomial, Finsupp.prod_zero_index, mul_one]
      ring
    · have hex : ∃ i₀ : Fin n, d = Finsupp.single i₀ 1 := by
        have hne : d ≠ 0 := by
          intro h0; subst h0; simp at h1
        rcases Finsupp.support_nonempty_iff.mpr hne with ⟨i₀, hi₀⟩
        have hpos : 1 ≤ d i₀ := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi₀)
        have hle : d i₀ ≤ d.degree := by
          change d i₀ ≤ d.sum (fun _ e ↦ e)
          rw [Finsupp.sum_fintype d (fun _ e ↦ e) (fun _ ↦ rfl)]
          exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
        have hdi₀ : d i₀ = 1 := by omega
        refine ⟨i₀, ?_⟩
        ext j
        by_cases hj : j = i₀
        · subst hj; simp [hdi₀]
        · rw [Finsupp.single_eq_of_ne hj]
          have hadd : d j + d i₀ ≤ d.degree := by
            change d j + d i₀ ≤ d.sum (fun _ e ↦ e)
            rw [Finsupp.sum_fintype d (fun _ e ↦ e) (fun _ ↦ rfl)]
            exact Finset.add_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
              (Finset.mem_univ i₀) hj
          omega
      rcases hex with ⟨i₀, rfl⟩
      have heval1 : ∀ z : Fin n → K,
          MvPolynomial.eval z (MvPolynomial.monomial (Finsupp.single i₀ 1) r) = r * z i₀ := by
        intro z
        have hm : MvPolynomial.monomial (Finsupp.single i₀ 1) r = C r * X i₀ := by
          rw [MvPolynomial.C_apply, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, zero_add,
            mul_one]
        rw [hm, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      simp only [g, heval1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      ring
    · have hex : ∃ i₀ j₀ : Fin n, d = Finsupp.single i₀ 1 + Finsupp.single j₀ 1 := by
        have hne : d ≠ 0 := by intro h0; subst h0; simp at h2
        rcases Finsupp.support_nonempty_iff.mpr hne with ⟨i₀, hi₀⟩
        have hpos : 1 ≤ d i₀ := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi₀)
        let d' : Fin n →₀ ℕ := d - Finsupp.single i₀ 1
        have hdd' : d = d' + Finsupp.single i₀ 1 := by
          ext j
          by_cases hj : j = i₀
          · subst hj; simp [d']; omega
          · simp [d', Finsupp.single_eq_of_ne hj]
        have hd'_deg : d'.degree = 1 := by
          have hadd : d.degree = d'.degree + (Finsupp.single i₀ 1).degree := by
            rw [hdd', map_add]
          have hs : (Finsupp.single i₀ 1).degree = 1 := by
            change (Finsupp.single i₀ 1).sum (fun _ e ↦ e) = 1; simp
          omega
        have hne' : d' ≠ 0 := by
          intro h0
          rw [h0] at hd'_deg
          simp at hd'_deg
        rcases Finsupp.support_nonempty_iff.mpr hne' with ⟨j₀, hj₀⟩
        have hpos' : 1 ≤ d' j₀ := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj₀)
        have hle' : d' j₀ ≤ d'.degree := by
          change d' j₀ ≤ d'.sum (fun _ e ↦ e)
          rw [Finsupp.sum_fintype d' (fun _ e ↦ e) (fun _ ↦ rfl)]
          exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀)
        have hd'j₀ : d' j₀ = 1 := by omega
        have hd'_eq : d' = Finsupp.single j₀ 1 := by
          ext j
          by_cases hj : j = j₀
          · subst hj; simp [hd'j₀]
          · rw [Finsupp.single_eq_of_ne hj]
            have hadd : d' j + d' j₀ ≤ d'.degree := by
              change d' j + d' j₀ ≤ d'.sum (fun _ e ↦ e)
              rw [Finsupp.sum_fintype d' (fun _ e ↦ e) (fun _ ↦ rfl)]
              exact Finset.add_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
                (Finset.mem_univ j₀) hj
            omega
        exact ⟨j₀, i₀, by rw [hdd', hd'_eq]⟩
      rcases hex with ⟨i₀, j₀, rfl⟩
      have heval_pair : ∀ z : Fin n → K,
          MvPolynomial.eval z
              (MvPolynomial.monomial (Finsupp.single i₀ 1 + Finsupp.single j₀ 1) r) =
            r * (z i₀ * z j₀) := by
        intro z
        have hm : MvPolynomial.monomial (Finsupp.single i₀ 1 + Finsupp.single j₀ 1) r =
            C r * (X i₀ * X j₀) := by
          rw [MvPolynomial.C_apply, MvPolynomial.X, MvPolynomial.X,
            MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
            zero_add, mul_one, mul_one]
        rw [hm, map_mul, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, MvPolynomial.eval_X]
      simp only [g, heval_pair, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      ring
  intro f
  have hsum : ∀ z,
      f z = ∑ d ∈ P.support, MvPolynomial.eval z (MvPolynomial.monomial d (P.coeff d)) := by
    intro z
    dsimp only [f]
    conv_lhs => rw [MvPolynomial.as_sum P, map_sum]
  simp_rw [hsum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  exact hmono d (P.coeff d) (le_trans (MvPolynomial.le_totalDegree hd) hP)

/-- Sharp repair 3 of Lemma 1 (Section 5.3 — exact quadratic regime used in Steps 1–3): over ANY
field $K$ (including non-prime finite fields such as $\mathbb{F}_{2^6}, \mathbb{F}_{2^8}$), the
linear structures of any polynomial function of total degree at most `2` form a $K$-vector
subspace of $K^n$. -/
def linearStructureSubmoduleOfPolyDegLeTwo {K : Type*} [Field K] {n : ℕ}
    (P : MvPolynomial (Fin n) K) (hP : P.totalDegree ≤ 2) :
    Submodule K (Fin n → K) where
  carrier := { a | IsLinearStructure (fun z ↦ MvPolynomial.eval z P) a }
  add_mem' ha hb := (linearStructureAddSubgroup _).add_mem ha hb
  zero_mem' := (linearStructureAddSubgroup _).zero_mem
  smul_mem' c a ha := by
    change IsLinearStructure (fun z ↦ MvPolynomial.eval z P) a at ha
    change IsLinearStructure (fun z ↦ MvPolynomial.eval z P) (c • a)
    rw [isLinearStructure_iff] at ha ⊢
    intro x
    have hpol := eval_polar_smul_of_deg_le_two P hP c a x
    dsimp only at hpol
    have h0 : MvPolynomial.eval (x + a) P - MvPolynomial.eval x P - MvPolynomial.eval a P +
        MvPolynomial.eval 0 P = 0 := by
      have h := ha x
      rw [discreteDeriv_apply, discreteDeriv_apply, zero_add] at h
      linear_combination h
    rw [h0, mul_zero] at hpol
    rw [discreteDeriv_apply, discreteDeriv_apply, zero_add]
    linear_combination hpol

/-- Sharp repair 3 of Lemma 1 (Section 5.3, ANF form): over ANY finite field $K$, the linear
structures of any function $f : K^n \to K$ with `algDegScalar f ≤ 2` form a $K$-vector subspace
of $K^n$. -/
def linearStructureSubmoduleOfAlgDegLeTwo {K : Type*} [Field K] [Finite K] {n : ℕ}
    (f : (Fin n → K) → K) (hf : algDegScalar f ≤ 2) :
    Submodule K (Fin n → K) where
  carrier := { a | IsLinearStructure f a }
  add_mem' ha hb := (linearStructureAddSubgroup f).add_mem ha hb
  zero_mem' := (linearStructureAddSubgroup f).zero_mem
  smul_mem' c a ha := by
    have hfeq : f = fun z ↦ MvPolynomial.eval z (anf f) := funext fun z ↦ (eval_anf f z).symm
    have hdeg : (anf f).totalDegree ≤ 2 := by rw [totalDegree_anf]; exact hf
    change IsLinearStructure f a at ha
    change IsLinearStructure f (c • a)
    rw [hfeq] at ha ⊢
    exact (linearStructureSubmoduleOfPolyDegLeTwo (anf f) hdeg).smul_mem c ha

/-- Lemma 2 (`\label{lemma:linearstructures}`, derivative identity):
`D_a (lam · (A₁ ∘ G ∘ A₂))(x) = D_{L₂(a)} (L₁*(lam) · G)(A₂ x)`. -/
theorem discreteDeriv_component_affineEquiv {K : Type*} [Field K] {n m : ℕ}
    (G : (Fin n → K) → (Fin m → K))
    (A₁ : (Fin m → K) ≃ᵃ[K] (Fin m → K)) (A₂ : (Fin n → K) ≃ᵃ[K] (Fin n → K))
    (lam : Fin m → K) (a x : Fin n → K) :
    discreteDeriv (component (A₁ ∘ G ∘ A₂) lam) a x =
      discreteDeriv (component G (adjointEquiv A₁.linear lam)) (A₂.linear a) (A₂ x) := by
  rw [discreteDeriv_apply, discreteDeriv_apply, component_apply, component_apply,
    component_apply, component_apply]
  simp only [Function.comp_apply]
  have hA₂ : A₂ (x + a) = A₂ x + A₂.linear a := by
    have h := A₂.toAffineMap.map_vadd x a
    simpa [vadd_eq_add, add_comm] using h
  have hA₁ : ∀ u : Fin m → K, A₁ u = A₁.linear u + A₁ 0 := fun u ↦ by
    have h := A₁.toAffineMap.map_vadd (0 : Fin m → K) u
    simpa [vadd_eq_add] using h
  rw [hA₂, hA₁ (G (A₂ x + A₂.linear a)), hA₁ (G (A₂ x))]
  have hsub : dotProduct lam (A₁.linear (G (A₂ x + A₂.linear a)) + A₁ 0) -
      dotProduct lam (A₁.linear (G (A₂ x)) + A₁ 0) =
      dotProduct lam (A₁.linear (G (A₂ x + A₂.linear a) - G (A₂ x))) := by
    rw [dotProduct_add, dotProduct_add, add_sub_add_right_eq_sub, ← dotProduct_sub, ← map_sub]
  rw [hsub, dotProduct_apply_eq_adjointEquiv_dotProduct, dotProduct_sub]

/-- Lemma 2 (`\label{lemma:linearstructures}`, equivalence): `a` is a linear structure of
`lam · (A₁ ∘ G ∘ A₂)` if and only if `A₂.linear a` is a linear structure of
`adjointEquiv A₁.linear lam · G`. -/
theorem isLinearStructure_component_affineEquiv_iff {K : Type*} [Field K] {n m : ℕ}
    (G : (Fin n → K) → (Fin m → K))
    (A₁ : (Fin m → K) ≃ᵃ[K] (Fin m → K)) (A₂ : (Fin n → K) ≃ᵃ[K] (Fin n → K))
    (lam : Fin m → K) (a : Fin n → K) :
    IsLinearStructure (component (A₁ ∘ G ∘ A₂) lam) a ↔
      IsLinearStructure (component G (adjointEquiv A₁.linear lam)) (A₂.linear a) := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, fun y ↦ ?_⟩
    have h := hc (A₂.symm y)
    rw [discreteDeriv_component_affineEquiv, AffineEquiv.apply_symm_apply] at h
    exact h
  · rintro ⟨c, hc⟩
    refine ⟨c, fun x ↦ ?_⟩
    rw [discreteDeriv_component_affineEquiv]
    exact hc (A₂ x)

/-- Lemma 2 (`\label{lemma:linearstructures}`, per-component count invariance). -/
theorem natCard_linearStructures_component_affineEquiv {K : Type*} [Field K] {n m : ℕ}
    (G : (Fin n → K) → (Fin m → K))
    (A₁ : (Fin m → K) ≃ᵃ[K] (Fin m → K)) (A₂ : (Fin n → K) ≃ᵃ[K] (Fin n → K))
    (lam : Fin m → K) :
    Nat.card { a : Fin n → K // IsLinearStructure (component (A₁ ∘ G ∘ A₂) lam) a } =
      Nat.card { b : Fin n → K //
        IsLinearStructure (component G (adjointEquiv A₁.linear lam)) b } := by
  let e : { a : Fin n → K // IsLinearStructure (component (A₁ ∘ G ∘ A₂) lam) a } ≃
      { b : Fin n → K // IsLinearStructure (component G (adjointEquiv A₁.linear lam)) b } :=
    { toFun := fun ⟨a, ha⟩ ↦
        ⟨A₂.linear a, (isLinearStructure_component_affineEquiv_iff G A₁ A₂ lam a).mp ha⟩
      invFun := fun ⟨b, hb⟩ ↦
        ⟨A₂.linear.symm b, (isLinearStructure_component_affineEquiv_iff G A₁ A₂ lam _).mpr (by
          simpa using hb)⟩
      left_inv := fun ⟨a, _⟩ ↦ Subtype.ext (A₂.linear.symm_apply_apply a)
      right_inv := fun ⟨b, _⟩ ↦ Subtype.ext (A₂.linear.apply_symm_apply b) }
  exact Nat.card_congr e

/-- Lemma 2 (`\label{lemma:linearstructures}`, multiset invariance): the multiset of the number of
linear structures across all components of `G_pub = A₁ ∘ G ∘ A₂` coincides with that of `G`. -/
theorem multiset_card_linearStructures_affineEquiv {K : Type*} [Field K] [Finite K] {n m : ℕ}
    (G : (Fin n → K) → (Fin m → K))
    (A₁ : (Fin m → K) ≃ᵃ[K] (Fin m → K)) (A₂ : (Fin n → K) ≃ᵃ[K] (Fin n → K)) :
    let : Fintype K := Fintype.ofFinite K
    (Finset.univ : Finset (Fin m → K)).val.map
        (fun lam ↦ Nat.card
          { a : Fin n → K // IsLinearStructure (component (A₁ ∘ G ∘ A₂) lam) a }) =
      (Finset.univ : Finset (Fin m → K)).val.map
        (fun lam ↦ Nat.card { a : Fin n → K // IsLinearStructure (component G lam) a }) := by
  let : Fintype K := Fintype.ofFinite K
  let e : (Fin m → K) ≃ (Fin m → K) := (adjointEquiv A₁.linear).toEquiv
  have hmap : (Finset.univ : Finset (Fin m → K)).val.map e =
      (Finset.univ : Finset (Fin m → K)).val := by
    have h1 : (Finset.univ : Finset (Fin m → K)).map e.toEmbedding = Finset.univ := by
      ext x; simp
    have h2 := congrArg Finset.val h1
    simpa only [Finset.map_val, Equiv.coe_toEmbedding] using h2
  calc
    (Finset.univ : Finset (Fin m → K)).val.map
        (fun lam ↦ Nat.card
          { a : Fin n → K // IsLinearStructure (component (A₁ ∘ G ∘ A₂) lam) a })
        = (Finset.univ : Finset (Fin m → K)).val.map
            (fun lam ↦ Nat.card
              { b : Fin n → K // IsLinearStructure (component G (e lam)) b }) := by
          refine Multiset.map_congr rfl fun lam _ ↦ ?_
          exact natCard_linearStructures_component_affineEquiv G A₁ A₂ lam
    _ = ((Finset.univ : Finset (Fin m → K)).val.map e).map
          (fun lam ↦ Nat.card { b : Fin n → K // IsLinearStructure (component G lam) b }) := by
          rw [Multiset.map_map]; rfl
    _ = (Finset.univ : Finset (Fin m → K)).val.map
          (fun lam ↦ Nat.card { b : Fin n → K // IsLinearStructure (component G lam) b }) := by
          rw [hmap]

/-- The $t$-dimensional subspace $V = L_2^{-1}(K^t \times \{0_{n-t}\}) \subseteq K^n$ of common
linear structures of the first $t$ component directions of `Pesto` (Section 5.3, Steps 1–3). -/
def pestoCommonLSSubspace {K : Type*} [Field K] {n m t s : ℕ}
    {htn : t ≤ n} {htm : t ≤ m} {hs : t + s ≤ n}
    (S : PestoScheme K n m t s htn htm hs) : Submodule K (Fin n → K) :=
  Submodule.comap S.A₂.linear.toLinearMap (headSubspace K htn)

/-- Dimension of `pestoCommonLSSubspace S` is `t`. -/
theorem finrank_pestoCommonLSSubspace {K : Type*} [Field K] {n m t s : ℕ}
    {htn : t ≤ n} {htm : t ≤ m} {hs : t + s ≤ n}
    (S : PestoScheme K n m t s htn htm hs) :
    Module.finrank K (pestoCommonLSSubspace S) = t := by
  let e : pestoCommonLSSubspace S ≃ₗ[K] headSubspace K htn :=
    { toFun := fun ⟨v, hv⟩ ↦ ⟨S.A₂.linear v, hv⟩
      invFun := fun ⟨u, hu⟩ ↦ ⟨S.A₂.linear.symm u, by
        change S.A₂.linear (S.A₂.linear.symm u) ∈ headSubspace K htn
        simpa using hu⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _)
      left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (S.A₂.linear.symm_apply_apply v)
      right_inv := fun ⟨u, _⟩ ↦ Subtype.ext (S.A₂.linear.apply_symm_apply u) }
  rw [e.finrank_eq, finrank_headSubspace]

/-- Cardinality of `pestoCommonLSSubspace S` is `(Nat.card K)^t`. -/
theorem natCard_pestoCommonLSSubspace {K : Type*} [Field K] {n m t s : ℕ}
    {htn : t ≤ n} {htm : t ≤ m} {hs : t + s ≤ n}
    (S : PestoScheme K n m t s htn htm hs) :
    Nat.card (pestoCommonLSSubspace S) = Nat.card K ^ t := by
  let b := Module.finBasis K (pestoCommonLSSubspace S)
  have h1 := Nat.card_congr b.equivFun.toEquiv
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin _), Fintype.card_fin,
    finrank_pestoCommonLSSubspace] at h1
  exact h1

/-- Section 5.3, Step 1: for every `lam` in the $t$-dimensional subspace
`(adjointEquiv S.A₁.linear)⁻¹(K^t × {0})`, every `a ∈ pestoCommonLSSubspace S` is a linear
structure of `component S.publicMap lam`. Consequently, `G_pub` admits at least `q^t - 1` nonzero
components of degree `≤ 2` sharing at least `q^t` common linear structures (forming a
$t$-dimensional subspace `V`). -/
theorem step1_common_linearStructures {K : Type*} [Field K] {n m t s : ℕ}
    {htn : t ≤ n} {htm : t ≤ m} {hs : t + s ≤ n}
    (S : PestoScheme K n m t s htn htm hs) :
    ∀ (lam : Fin m → K),
      adjointEquiv S.A₁.linear lam ∈ headSubspace K htm →
      ∀ a ∈ pestoCommonLSSubspace S, IsLinearStructure (component S.publicMap lam) a := by
  intro lam hlam a ha
  have hpub : S.publicMap = S.A₁ ∘ S.twistedMap ∘ S.A₂ := funext S.publicMap_apply
  rw [hpub, isLinearStructure_component_affineEquiv_iff]
  set μ := adjointEquiv S.A₁.linear lam
  set b := S.A₂.linear a
  have hμ : ∀ i : Fin m, t ≤ i.1 → μ i = 0 := hlam
  have hb : ∀ j : Fin n, t ≤ j.1 → b j = 0 := ha
  refine ⟨∑ i : Fin t, μ ⟨i.1, Nat.lt_of_lt_of_le i.2 htm⟩ *
      b ⟨i.1, Nat.lt_of_lt_of_le i.2 htn⟩, fun z ↦ ?_⟩
  rw [discreteDeriv_apply, component_apply, component_apply, ← dotProduct_sub]
  have hsum : ∀ u : Fin m → K,
      dotProduct μ u = ∑ i : Fin t, μ ⟨i.1, Nat.lt_of_lt_of_le i.2 htm⟩ *
        u ⟨i.1, Nat.lt_of_lt_of_le i.2 htm⟩ := by
    intro u
    rw [dotProduct]
    let e : Fin t ⊕ Fin (m - t) ≃ Fin m :=
      { toFun := Sum.elim (fun i ↦ ⟨i.1, Nat.lt_of_lt_of_le i.2 htm⟩)
          (fun j ↦ ⟨t + j.1, by omega⟩)
        invFun := fun k ↦ if h : k.1 < t then Sum.inl ⟨k.1, h⟩
          else Sum.inr ⟨k.1 - t, by omega⟩
        left_inv := fun w ↦ by
          cases w with
          | inl i => simp [i.2]
          | inr j =>
            have hn : ¬ (t + j.1 < t) := by omega
            simp only [Sum.elim_inr, hn, ↓reduceDIte]
            congr 1; exact Fin.ext (by dsimp only; omega)
        right_inv := fun k ↦ by
          dsimp only; split_ifs with h
          · rfl
          · exact Fin.ext (by dsimp only [Sum.elim_inr]; omega) }
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    have hzero : ∑ j : Fin (m - t), μ (e (Sum.inr j)) * u (e (Sum.inr j)) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      change μ ⟨t + j.1, by omega⟩ * _ = 0
      rw [hμ ⟨t + j.1, by omega⟩ (by dsimp only; omega), zero_mul]
    rw [hzero, add_zero]
    rfl
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  rw [Pi.sub_apply, PestoScheme.twistedMap_apply, PestoScheme.twistedMap_apply,
    combineMap_apply, combineMap_apply,
    splitVecEquiv_symm_apply_lt K htm _ _ i.2, splitVecEquiv_symm_apply_lt K htm _ _ i.2]
  have hsnd : (splitVecEquiv K htn (z + b)).2 = (splitVecEquiv K htn z).2 := by
    ext j
    rw [splitVecEquiv_apply_snd, splitVecEquiv_apply_snd, Pi.add_apply,
      hb ⟨t + j.1, by omega⟩ (by dsimp only; omega), add_zero]
  rw [hsnd]
  have hfst : (splitVecEquiv K htn (z + b)).1 i =
      (splitVecEquiv K htn z).1 i + b ⟨i.1, Nat.lt_of_lt_of_le i.2 htn⟩ := by
    rw [splitVecEquiv_apply_fst, splitVecEquiv_apply_fst, Pi.add_apply]
  change ((splitVecEquiv K htn (z + b)).1 i - S.qMap (splitVecEquiv K htn z).2 i) -
      ((splitVecEquiv K htn z).1 i - S.qMap (splitVecEquiv K htn z).2 i) =
    b ⟨i.1, Nat.lt_of_lt_of_le i.2 htn⟩
  rw [hfst]
  ring

/-- Section 5.3, Step 2: for any family of component vectors `lam : Fin t → (Fin m → K)` lying in
`(adjointEquiv S.A₁.linear)⁻¹(K^t × {0})`, the intersection of their linear structures contains
`pestoCommonLSSubspace S`. Moreover, if `lam` spans that $t$-dimensional subspace and the
coordinates of `qMap` have no nonzero common linear structure, then the intersection equals
`pestoCommonLSSubspace S` exactly. -/
theorem step2_intersection_linearStructures {K : Type*} [Field K] {n m t s : ℕ}
    {htn : t ≤ n} {htm : t ≤ m} {hs : t + s ≤ n}
    (S : PestoScheme K n m t s htn htm hs) (lam : Fin t → (Fin m → K))
    (hlam : ∀ j : Fin t, adjointEquiv S.A₁.linear (lam j) ∈ headSubspace K htm) :
    (∀ a ∈ pestoCommonLSSubspace S,
      ∀ j : Fin t, IsLinearStructure (component S.publicMap (lam j)) a) ∧
    (Submodule.span K (Set.range lam) =
        Submodule.comap (adjointEquiv S.A₁.linear).toLinearMap (headSubspace K htm) →
      (∀ d : Fin (n - t) → K, (∀ i : Fin t, IsLinearStructure (fun y ↦ S.qMap y i) d) → d = 0) →
      ∀ a : Fin n → K,
        (∀ j : Fin t, IsLinearStructure (component S.publicMap (lam j)) a) ↔
          a ∈ pestoCommonLSSubspace S) := by
  refine ⟨fun a ha j ↦ step1_common_linearStructures S (lam j) (hlam j) a ha, ?_⟩
  intro hspan hq a
  refine ⟨fun hall ↦ ?_, fun ha j ↦ step1_common_linearStructures S (lam j) (hlam j) a ha⟩
  set b := S.A₂.linear a
  set d : Fin (n - t) → K := (splitVecEquiv K htn b).2
  have hd0 : d = 0 := by
    apply hq d
    intro i
    let eᵢ : Fin m → K := Pi.single ⟨i.1, Nat.lt_of_lt_of_le i.2 htm⟩ 1
    let vᵢ : Fin m → K := (adjointEquiv S.A₁.linear).symm eᵢ
    have hvᵢ_mem : vᵢ ∈ Submodule.span K (Set.range lam) := by
      rw [hspan]
      change adjointEquiv S.A₁.linear vᵢ ∈ headSubspace K htm
      simp only [vᵢ, LinearEquiv.apply_symm_apply]
      intro k hk
      have hne : k ≠ ⟨i.1, Nat.lt_of_lt_of_le i.2 htm⟩ := by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      exact Pi.single_eq_of_ne hne 1
    have hvᵢ_ls : IsLinearStructure (component S.publicMap vᵢ) a := by
      refine Submodule.span_induction (p := fun w _ ↦ IsLinearStructure (component S.publicMap w) a)
        ?_ ?_ ?_ ?_ hvᵢ_mem
      · rintro w ⟨j, rfl⟩
        exact hall j
      · refine ⟨0, fun x ↦ ?_⟩
        simp [discreteDeriv, component_apply]
      · rintro u v _ _ ⟨cu, hcu⟩ ⟨cv, hcv⟩
        refine ⟨cu + cv, fun x ↦ ?_⟩
        rw [discreteDeriv_apply, component_apply, component_apply, add_dotProduct, add_dotProduct]
        have hu := hcu x
        have hv := hcv x
        rw [discreteDeriv_apply, component_apply, component_apply] at hu hv
        linear_combination hu + hv
      · rintro r u _ ⟨cu, hcu⟩
        refine ⟨r * cu, fun x ↦ ?_⟩
        rw [discreteDeriv_apply, component_apply, component_apply, smul_dotProduct, smul_dotProduct,
          smul_eq_mul, smul_eq_mul, ← mul_sub]
        have hu := hcu x
        rw [discreteDeriv_apply, component_apply, component_apply] at hu
        rw [hu]
    have hpub : S.publicMap = S.A₁ ∘ S.twistedMap ∘ S.A₂ := funext S.publicMap_apply
    rw [hpub, isLinearStructure_component_affineEquiv_iff] at hvᵢ_ls
    have hadj : adjointEquiv S.A₁.linear vᵢ = eᵢ :=
      (adjointEquiv S.A₁.linear).apply_symm_apply eᵢ
    rw [hadj] at hvᵢ_ls
    rcases hvᵢ_ls with ⟨c, hc⟩
    refine ⟨(splitVecEquiv K htn b).1 i - c, fun y ↦ ?_⟩
    have hzy := hc ((splitVecEquiv K htn).symm (0, y))
    rw [discreteDeriv_apply, component_apply, component_apply] at hzy
    simp only [eᵢ, dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hzy
    rw [PestoScheme.twistedMap_apply, PestoScheme.twistedMap_apply,
      combineMap_apply, combineMap_apply,
      splitVecEquiv_symm_apply_lt K htm _ _ i.2, splitVecEquiv_symm_apply_lt K htm _ _ i.2,
      LinearEquiv.apply_symm_apply, map_add, LinearEquiv.apply_symm_apply] at hzy
    dsimp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at hzy
    rw [Prod.fst_add, Prod.snd_add, zero_add, zero_sub] at hzy
    rw [discreteDeriv_apply]
    change S.qMap (y + d) i - S.qMap y i = (splitVecEquiv K htn b).1 i - c
    linear_combination -hzy
  intro j hj
  have h0 := congrFun hd0 ⟨j.1 - t, by omega⟩
  dsimp only [d] at h0
  rw [splitVecEquiv_apply_snd] at h0
  have hjeq : (⟨t + (j.1 - t), by omega⟩ : Fin n) = j := Fin.ext (by dsimp only; omega)
  rw [hjeq] at h0
  exact h0

/-- Section 5.3, Step 3 (partial recovery of $L_2^{-1}$):
1. $L_2(V) = K^t \times \{0_{n-t}\}$ and $V = L_2^{-1}(K^t \times \{0_{n-t}\})$.
2. The first $t$ columns of $L_2^{-1}$ form a linearly independent family inside $V$ spanning $V$.
3. When $t = 1$, every nonzero $v \in V$ is a nonzero scalar multiple of the first column of
   $L_2^{-1}$. -/
theorem step3_partial_recovery_A2 {K : Type*} [Field K] {n m t s : ℕ}
    {htn : t ≤ n} {htm : t ≤ m} {hs : t + s ≤ n}
    (S : PestoScheme K n m t s htn htm hs) :
    (Submodule.map S.A₂.linear.toLinearMap (pestoCommonLSSubspace S) = headSubspace K htn) ∧
    (pestoCommonLSSubspace S =
      Submodule.map S.A₂.linear.symm.toLinearMap (headSubspace K htn)) ∧
    (LinearIndependent K
        (fun i : Fin t ↦ S.A₂.linear.symm (Pi.single ⟨i.1, Nat.lt_of_lt_of_le i.2 htn⟩ 1)) ∧
      Submodule.span K (Set.range
        (fun i : Fin t ↦ S.A₂.linear.symm (Pi.single ⟨i.1, Nat.lt_of_lt_of_le i.2 htn⟩ 1))) =
        pestoCommonLSSubspace S) := by
  have h1 : Submodule.map S.A₂.linear.toLinearMap (pestoCommonLSSubspace S) =
      headSubspace K htn := by
    ext u
    simp only [Submodule.mem_map, pestoCommonLSSubspace, Submodule.mem_comap,
      LinearEquiv.coe_coe]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact hv
    · intro hu; exact ⟨S.A₂.linear.symm u, by simpa using hu, S.A₂.linear.apply_symm_apply u⟩
  have h2 : pestoCommonLSSubspace S =
      Submodule.map S.A₂.linear.symm.toLinearMap (headSubspace K htn) := by
    ext v
    simp only [Submodule.mem_map, pestoCommonLSSubspace, Submodule.mem_comap,
      LinearEquiv.coe_coe]
    constructor
    · intro hv; exact ⟨S.A₂.linear v, hv, S.A₂.linear.symm_apply_apply v⟩
    · rintro ⟨u, hu, rfl⟩; simpa using hu
  refine ⟨h1, h2, ?_, ?_⟩
  · have hstd : LinearIndependent K
        (fun i : Fin t ↦ (Pi.single ⟨i.1, Nat.lt_of_lt_of_le i.2 htn⟩ (1 : K) : Fin n → K)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have h0 := congrFun hg ⟨i.1, Nat.lt_of_lt_of_le i.2 htn⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Pi.zero_apply]
        at h0
      rw [Finset.sum_eq_single i] at h0
      · simpa using h0
      · intro j _ hj
        have hne : (⟨i.1, Nat.lt_of_lt_of_le i.2 htn⟩ : Fin n) ≠
            ⟨j.1, Nat.lt_of_lt_of_le j.2 htn⟩ := fun h ↦
          hj (Fin.ext (by simpa using (congrArg Fin.val h).symm))
        simp [hne]
      · intro h; exact (h (Finset.mem_univ i)).elim
    exact hstd.map' S.A₂.linear.symm.toLinearMap (LinearEquiv.ker _)
  · ext v
    constructor
    · intro hv
      refine Submodule.span_induction ?_ (Submodule.zero_mem _)
        (fun _ _ _ _ ha hb ↦ Submodule.add_mem _ ha hb)
        (fun c _ _ ha ↦ Submodule.smul_mem _ c ha) hv
      rintro w ⟨i, rfl⟩
      change S.A₂.linear (S.A₂.linear.symm _) ∈ headSubspace K htn
      rw [LinearEquiv.apply_symm_apply]
      intro k hk
      have hne : k ≠ ⟨i.1, Nat.lt_of_lt_of_le i.2 htn⟩ := by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      exact Pi.single_eq_of_ne hne 1
    · intro hv
      have hu : S.A₂.linear v =
          ∑ i : Fin t, (S.A₂.linear v ⟨i.1, Nat.lt_of_lt_of_le i.2 htn⟩) •
            Pi.single ⟨i.1, Nat.lt_of_lt_of_le i.2 htn⟩ (1 : K) := by
        ext k
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        by_cases hk : k.1 < t
        · rw [Finset.sum_eq_single ⟨k.1, hk⟩]
          · simp
          · intro j _ hj
            have hne : k ≠ ⟨j.1, Nat.lt_of_lt_of_le j.2 htn⟩ := fun h ↦
              hj (Fin.ext (by simpa using (congrArg Fin.val h).symm))
            simp [hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · have hk0 : S.A₂.linear v k = 0 := hv k (by omega)
          rw [hk0]
          symm
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hne : k ≠ ⟨j.1, Nat.lt_of_lt_of_le j.2 htn⟩ := by
            intro h; have := congrArg Fin.val h; dsimp only at this; omega
          simp [hne]
      have hv_eq : v = ∑ i : Fin t, (S.A₂.linear v ⟨i.1, Nat.lt_of_lt_of_le i.2 htn⟩) •
          S.A₂.linear.symm (Pi.single ⟨i.1, Nat.lt_of_lt_of_le i.2 htn⟩ 1) := by
        have := congrArg S.A₂.linear.symm hu
        simpa [map_sum, map_smul] using this
      rw [hv_eq]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Section 5.3, Step 3 ($t = 1$ specialization): when $t = 1$, every nonzero vector in $V$ is a
nonzero scalar multiple of the first column of $L_2^{-1}$. -/
theorem step3_t_eq_one_first_column {K : Type*} [Field K] {n m s : ℕ}
    {h1n : 1 ≤ n} {h1m : 1 ≤ m} {hs : 1 + s ≤ n}
    (S : PestoScheme K n m 1 s h1n h1m hs) (v : Fin n → K)
    (hv : v ∈ pestoCommonLSSubspace S) (hne : v ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ v = c • S.A₂.linear.symm (Pi.single ⟨0, h1n⟩ 1) := by
  have hcol := (step3_partial_recovery_A2 S).2.2.2
  rw [← hcol] at hv
  have hrange : Set.range
      (fun i : Fin 1 ↦ S.A₂.linear.symm (Pi.single ⟨i.1, Nat.lt_of_lt_of_le i.2 h1n⟩ (1 : K))) =
      {S.A₂.linear.symm (Pi.single ⟨0, h1n⟩ 1)} := by
    ext w
    simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      rfl
    · rintro rfl
      exact ⟨0, rfl⟩
  rw [hrange, Submodule.mem_span_singleton] at hv
  rcases hv with ⟨c, rfl⟩
  refine ⟨c, ?_, rfl⟩
  intro hc0
  subst hc0
  exact hne (zero_smul K _)

end Section53LinearStructures

section Section54LinearizationAttack

/-- Section 5.4 (Linearization attack for $s = 0$): explicit system of $m - t$ polynomials
$B_k(\mathfrak{i}, \mathfrak{o}) \in K[\mathfrak{i}, \mathfrak{o}]$ obtained from
$U(c_T, y) - c_U = 0$ where $(c_T, c_U) = A_1^{-1}(\mathfrak{o})$ and
$(x, y) = A_2(\mathfrak{i})$. -/
noncomputable def linearizationPoly {K : Type*} [Field K] {n m t : ℕ}
    {htn : t ≤ n} {htm : t ≤ m} {hs : t + 0 ≤ n}
    (S : PestoScheme K n m t 0 htn htm hs) (k : Fin (m - t)) :
    MvPolynomial (Fin n ⊕ Fin m) K :=
  let liftI : Fin n → Fin n ⊕ Fin m := Sum.inl
  let liftO : Fin m → Fin n ⊕ Fin m := Sum.inr
  let iPoly : Fin n → MvPolynomial (Fin n ⊕ Fin m) K :=
    fun j ↦ MvPolynomial.rename liftI (affinePoly S.A₂.toAffineMap j)
  let oPoly : Fin m → MvPolynomial (Fin n ⊕ Fin m) K :=
    fun j ↦ MvPolynomial.rename liftO (affinePoly S.A₁.symm.toAffineMap j)
  let subst : Fin n → MvPolynomial (Fin n ⊕ Fin m) K :=
    fun j ↦ if hj : j.1 < t then oPoly ⟨j.1, Nat.lt_of_lt_of_le hj htm⟩ else iPoly j
  MvPolynomial.aeval subst (S.uPoly k).1 - oPoly ⟨t + k.1, by omega⟩

private lemma eval_aeval_sum {K : Type*} [Field K] {r n m : ℕ}
    (z : Fin n ⊕ Fin m → K) (g : Fin r → MvPolynomial (Fin n ⊕ Fin m) K)
    (p : MvPolynomial (Fin r) K) :
    MvPolynomial.eval z (MvPolynomial.aeval g p) =
      MvPolynomial.eval (fun i ↦ MvPolynomial.eval z (g i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]
  | mul_X p₁ i ih => rw [map_mul, map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, ih]

/-- Section 5.4: For any `PestoScheme` with `s = 0`, every polynomial `linearizationPoly S k`
vanishes on every input–output pair `(z, S.publicMap z)`. -/
theorem eval_linearizationPoly_publicMap {K : Type*} [Field K] {n m t : ℕ}
    {htn : t ≤ n} {htm : t ≤ m} {hs : t + 0 ≤ n}
    (S : PestoScheme K n m t 0 htn htm hs) (k : Fin (m - t)) (z : Fin n → K) :
    MvPolynomial.eval (Sum.elim z (S.publicMap z)) (linearizationPoly S k) = 0 := by
  rw [linearizationPoly, map_sub, eval_aeval_sum]
  dsimp only
  have hA₁ : S.A₁.symm (S.publicMap z) = S.twistedMap (S.A₂ z) := by
    rw [PestoScheme.publicMap_apply, AffineEquiv.symm_apply_apply]
  have hevalO : ∀ j : Fin m,
      MvPolynomial.eval (Sum.elim z (S.publicMap z))
        (MvPolynomial.rename Sum.inr (affinePoly S.A₁.symm.toAffineMap j)) =
      S.twistedMap (S.A₂ z) j := by
    intro j
    rw [MvPolynomial.eval_rename]
    have hcomp : Sum.elim z (S.publicMap z) ∘ Sum.inr = S.publicMap z := rfl
    rw [hcomp, eval_affinePoly]
    exact congrFun hA₁ j
  have hevalI : ∀ j : Fin n,
      MvPolynomial.eval (Sum.elim z (S.publicMap z))
        (MvPolynomial.rename Sum.inl (affinePoly S.A₂.toAffineMap j)) =
      S.A₂ z j := by
    intro j
    rw [MvPolynomial.eval_rename]
    have hcomp : Sum.elim z (S.publicMap z) ∘ Sum.inl = z := rfl
    rw [hcomp, eval_affinePoly]
    rfl
  rw [hevalO ⟨t + k.1, by omega⟩]
  set p := splitVecEquiv K htn (S.A₂ z)
  have hsub_eq : (fun j : Fin n ↦
      MvPolynomial.eval (Sum.elim z (S.publicMap z))
        (if hj : j.1 < t then
          MvPolynomial.rename Sum.inr
            (affinePoly S.A₁.symm.toAffineMap ⟨j.1, Nat.lt_of_lt_of_le hj htm⟩)
        else MvPolynomial.rename Sum.inl (affinePoly S.A₂.toAffineMap j))) =
      (splitVecEquiv K htn).symm (p.1 - S.qMap p.2, p.2) := by
    ext j
    by_cases hj : j.1 < t
    · simp only [hj, ↓reduceDIte, hevalO]
      rw [PestoScheme.twistedMap_apply, combineMap_apply,
        splitVecEquiv_symm_apply_lt K htm _ _ hj,
        splitVecEquiv_symm_apply_lt K htn _ _ hj]
    · simp only [hj, ↓reduceDIte, hevalI]
      rw [splitVecEquiv_symm_apply_ge K htn _ _ hj]
      simp only [p, splitVecEquiv_apply_snd]
      exact congrArg (S.A₂ z) (Fin.ext (by dsimp only; omega))
  rw [hsub_eq]
  have hrhs : S.twistedMap (S.A₂ z) ⟨t + k.1, by omega⟩ =
      MvPolynomial.eval ((splitVecEquiv K htn).symm (p.1 - S.qMap p.2, p.2)) (S.uPoly k).1 := by
    rw [PestoScheme.twistedMap_apply, combineMap_apply]
    have hn : ¬ ((⟨t + k.1, by omega⟩ : Fin m).1 < t) := by dsimp only; omega
    rw [splitVecEquiv_symm_apply_ge K htm _ _ hn]
    dsimp only
    rw [PestoScheme.uMap_apply]
    have hk : (⟨(⟨t + k.1, by omega⟩ : Fin m).1 - t, by omega⟩ : Fin (m - t)) = k :=
      Fin.ext (by dsimp only; omega)
    rw [hk]
  rw [hrhs, sub_self]

private lemma totalDegree_aeval_type_le {K : Type*} [Field K] {σ τ : Type*}
    (p : MvPolynomial σ K) (g : σ → MvPolynomial τ K) (d : ℕ)
    (hg : ∀ i, (g i).totalDegree ≤ d) :
    (MvPolynomial.aeval g p).totalDegree ≤ p.totalDegree * d := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum p, map_sum]
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun s hs ↦ ?_)
  rw [MvPolynomial.aeval_monomial]
  have h1 : (algebraMap K (MvPolynomial τ K) (p.coeff s) *
      s.prod fun i e ↦ g i ^ e).totalDegree ≤
      (s.prod fun i e ↦ g i ^ e).totalDegree := by
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C, zero_add]
  have h2 : (s.prod fun i e ↦ g i ^ e).totalDegree ≤ (s.sum fun _ e ↦ e) * d := by
    rw [Finsupp.prod, Finsupp.sum]
    refine le_trans (MvPolynomial.totalDegree_finsetProd _ _) ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact le_trans (MvPolynomial.totalDegree_pow _ _) (Nat.mul_le_mul_left _ (hg i))
  exact le_trans (le_trans h1 h2) (Nat.mul_le_mul_right d (MvPolynomial.le_totalDegree hs))

/-- Section 5.4: Every `linearizationPoly S k` has total degree at most `2` in `(i, o)`. -/
theorem linearizationPoly_totalDegree_le_two {K : Type*} [Field K] {n m t : ℕ}
    {htn : t ≤ n} {htm : t ≤ m} {hs : t + 0 ≤ n}
    (S : PestoScheme K n m t 0 htn htm hs) (k : Fin (m - t)) :
    (linearizationPoly S k).totalDegree ≤ 2 := by
  rw [linearizationPoly]
  have hsub_deg : ∀ j : Fin n,
      (if hj : j.1 < t then
        MvPolynomial.rename (Sum.inr : Fin m → Fin n ⊕ Fin m)
          (affinePoly S.A₁.symm.toAffineMap ⟨j.1, Nat.lt_of_lt_of_le hj htm⟩)
      else MvPolynomial.rename (Sum.inl : Fin n → Fin n ⊕ Fin m)
        (affinePoly S.A₂.toAffineMap j)).totalDegree ≤ 1 := by
    intro j
    split_ifs with hj
    · exact le_trans (MvPolynomial.totalDegree_rename_le _ _)
        (totalDegree_affinePoly_le_one S.A₁.symm.toAffineMap _)
    · exact le_trans (MvPolynomial.totalDegree_rename_le _ _)
        (totalDegree_affinePoly_le_one S.A₂.toAffineMap _)
  have hu2 : (S.uPoly k).1.totalDegree ≤ 2 := by
    have hmem := ovPolySubmodule_le_restrictTotalDegree K n (t + 0) (S.uPoly k).2
    rw [MvPolynomial.mem_restrictTotalDegree] at hmem
    exact hmem
  refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ ?_)
  · calc
      MvPolynomial.totalDegree (MvPolynomial.aeval _ (S.uPoly k).1)
          ≤ (S.uPoly k).1.totalDegree * 1 := totalDegree_aeval_type_le _ _ 1 hsub_deg
      _ ≤ 2 * 1 := Nat.mul_le_mul_right 1 hu2
      _ = 2 := Nat.mul_one 2
  · exact le_trans (MvPolynomial.totalDegree_rename_le _ _)
      (le_trans (totalDegree_affinePoly_le_one S.A₁.symm.toAffineMap _) (by decide))

/-- Section 5.4: For any fixed output `o : Fin m → K`, `z ↦ linearizationPoly S k (z, o)` is an
affine function of the input `z : Fin n → K` (enabling the linearization attack when `s = 0`). -/
theorem linearizationPoly_affine_in_input {K : Type*} [Field K] {n m t : ℕ}
    {htn : t ≤ n} {htm : t ≤ m} {hs : t + 0 ≤ n}
    (S : PestoScheme K n m t 0 htn htm hs) (k : Fin (m - t)) (o : Fin m → K) :
    ∃ A : (Fin n → K) →ᵃ[K] K,
      ∀ z : Fin n → K, A z = MvPolynomial.eval (Sum.elim z o) (linearizationPoly S k) := by
  let c' := splitVecEquiv K htm (S.A₁.symm o)
  have hu : (S.uPoly k).1 ∈ ovPolySubmodule K n t := by
    simpa only [add_zero] using (S.uPoly k).2
  rcases ovPoly_eval_affine_in_oil htn (S.uPoly k).1 hu c'.1 with ⟨A_oil, hA_oil⟩
  let projY : (Fin n → K) →ₗ[K] (Fin (n - t) → K) :=
    (LinearMap.snd K (Fin t → K) (Fin (n - t) → K)).comp (splitVecEquiv K htn).toLinearMap
  let A : (Fin n → K) →ᵃ[K] K :=
    A_oil.comp (projY.toAffineMap.comp S.A₂.toAffineMap) - AffineMap.const K _ (c'.2 k)
  refine ⟨A, fun z ↦ ?_⟩
  rw [linearizationPoly, map_sub, eval_aeval_sum]
  change A_oil ((splitVecEquiv K htn (S.A₂ z)).2) - c'.2 k = _
  rw [hA_oil]
  congr 1
  · refine congrArg (fun v ↦ MvPolynomial.eval v (S.uPoly k).1) ?_
    ext j
    by_cases hj : j.1 < t
    · simp only [hj, ↓reduceDIte, MvPolynomial.eval_rename]
      have hcomp : Sum.elim z o ∘ Sum.inr = o := rfl
      rw [hcomp, eval_affinePoly, splitVecEquiv_symm_apply_lt K htn _ j hj]
      simp only [c', splitVecEquiv_apply_fst]
      rfl
    · simp only [hj, ↓reduceDIte, MvPolynomial.eval_rename]
      have hcomp : Sum.elim z o ∘ Sum.inl = z := rfl
      rw [hcomp, eval_affinePoly, splitVecEquiv_symm_apply_ge K htn _ j hj,
        splitVecEquiv_apply_snd]
      exact congrArg (S.A₂ z) (Fin.ext (by dsimp only; omega))
  · rw [MvPolynomial.eval_rename]
    have hcomp : Sum.elim z o ∘ Sum.inr = o := rfl
    rw [hcomp, eval_affinePoly]
    simp only [c', splitVecEquiv_apply_snd]
    rfl

/-- Section 5.4 ($t = 1$ / no-$x_i x_j$ specialization): when `(S.uPoly k).1` has no quadratic
terms in the first `t` variables (`∀ d ∈ (S.uPoly k).1.support, headDegree t d ≤ 1`, which for
`t = 1` means no `x₁²` term), `linearizationPoly S k` is also affine in the output `o` for every
fixed input `z` (hence biaffine in `(z, o)`). -/
theorem linearizationPoly_affine_in_output_of_headDeg_le_one {K : Type*} [Field K] {n m t : ℕ}
    {htn : t ≤ n} {htm : t ≤ m} {hs : t + 0 ≤ n}
    (S : PestoScheme K n m t 0 htn htm hs) (k : Fin (m - t))
    (hhead : ∀ d ∈ (S.uPoly k).1.support, headDegree t d ≤ 1) (z : Fin n → K) :
    ∃ B : (Fin m → K) →ᵃ[K] K,
      ∀ o : Fin m → K, B o = MvPolynomial.eval (Sum.elim z o) (linearizationPoly S k) := by
  classical
  let swap : Fin n ≃ Fin n :=
    { toFun := fun i ↦ if h : i.1 < n - t then ⟨t + i.1, by omega⟩ else ⟨i.1 - (n - t), by omega⟩
      invFun := fun j ↦ if h : j.1 < t then ⟨n - t + j.1, by omega⟩ else ⟨j.1 - t, by omega⟩
      left_inv := fun i ↦ by
        dsimp only
        by_cases h : i.1 < n - t
        · have h2 : ¬ (t + i.1 < t) := by omega
          simp only [h, ↓reduceDIte, h2]
          exact Fin.ext (by dsimp only; omega)
        · have h2 : i.1 - (n - t) < t := by omega
          simp only [h, ↓reduceDIte, h2]
          exact Fin.ext (by dsimp only; omega)
      right_inv := fun j ↦ by
        dsimp only
        by_cases h : j.1 < t
        · have h2 : ¬ (n - t + j.1 < n - t) := by omega
          simp only [h, ↓reduceDIte, h2]
          exact Fin.ext (by dsimp only; omega)
        · have h2 : j.1 - t < n - t := by omega
          simp only [h, ↓reduceDIte, h2]
          exact Fin.ext (by dsimp only; omega) }
  let Pswap : MvPolynomial (Fin n) K := MvPolynomial.rename swap.symm (S.uPoly k).1
  have hPswap_ov : Pswap ∈ ovPolySubmodule K n (n - t) := by
    rw [mem_ovPolySubmodule_iff]
    intro d hd
    rw [MvPolynomial.support_rename_of_injective swap.symm.injective, Finset.mem_image] at hd
    rcases hd with ⟨μ, hμ, rfl⟩
    have hμ_ov := (mem_ovPolySubmodule_iff _).mp (S.uPoly k).2 μ hμ
    have hdeg : (Finsupp.mapDomain swap.symm μ).degree = μ.degree := by
      change (Finsupp.mapDomain swap.symm μ).sum (fun _ e ↦ e) = μ.sum (fun _ e ↦ e)
      rw [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
    have htail : tailDegree (n - t) (Finsupp.mapDomain swap.symm μ) = headDegree t μ := by
      rw [tailDegree_eq_sum, headDegree_eq_sum, ← Equiv.sum_comp swap.symm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finsupp.mapDomain_apply_of_injective swap.symm.injective]
      by_cases hj : j.1 < t
      · have hge : n - t ≤ (swap.symm j).1 := by simp [swap, hj]
        simp [hj, hge]
      · have hlt : ¬ (n - t ≤ (swap.symm j).1) := by simp [swap, hj]; omega
        simp [hj, hlt]
    exact ⟨by rw [hdeg]; exact hμ_ov.1, by rw [htail]; exact hhead μ hμ⟩
  have hnt : n - t ≤ n := Nat.sub_le n t
  rcases ovPoly_eval_affine_in_oil hnt Pswap hPswap_ov (splitVecEquiv K htn (S.A₂ z)).2 with
    ⟨A_x, hA_x⟩
  let castT : Fin (n - (n - t)) ≃ Fin t := finCongr (by omega)
  let projT : (Fin m → K) →ₗ[K] (Fin (n - (n - t)) → K) :=
    { toFun := fun v i ↦ v ⟨(castT i).1, Nat.lt_of_lt_of_le (castT i).2 htm⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let projUk : (Fin m → K) →ₗ[K] K := LinearMap.proj ⟨t + k.1, by omega⟩
  let B : (Fin m → K) →ᵃ[K] K :=
    A_x.comp (projT.toAffineMap.comp S.A₁.symm.toAffineMap) -
      projUk.toAffineMap.comp S.A₁.symm.toAffineMap
  refine ⟨B, fun o ↦ ?_⟩
  rw [linearizationPoly, map_sub, eval_aeval_sum]
  change A_x (projT (S.A₁.symm o)) - S.A₁.symm o ⟨t + k.1, by omega⟩ = _
  rw [hA_x]
  congr 1
  · dsimp only [Pswap]
    rw [MvPolynomial.eval_rename]
    refine congrArg (fun v ↦ MvPolynomial.eval v (S.uPoly k).1) ?_
    ext j
    dsimp only [Function.comp_apply]
    by_cases hj : j.1 < t
    · simp only [hj, ↓reduceDIte, MvPolynomial.eval_rename]
      have hcomp : Sum.elim z o ∘ Sum.inr = o := rfl
      rw [hcomp, eval_affinePoly]
      have hge : ¬ ((swap.symm j).1 < n - t) := by simp [swap, hj]
      rw [splitVecEquiv_symm_apply_ge K hnt _ (swap.symm j) hge]
      dsimp only [projT, LinearMap.coe_mk, AddHom.coe_mk, castT]
      refine congrArg (S.A₁.symm o) (Fin.ext ?_)
      simp [swap, hj]
    · simp only [hj, ↓reduceDIte, MvPolynomial.eval_rename]
      have hcomp : Sum.elim z o ∘ Sum.inl = z := rfl
      rw [hcomp, eval_affinePoly]
      have hlt : (swap.symm j).1 < n - t := by simp [swap, hj]; omega
      rw [splitVecEquiv_symm_apply_lt K hnt _ (swap.symm j) hlt]
      dsimp only
      rw [splitVecEquiv_apply_snd]
      refine congrArg (S.A₂ z) (Fin.ext ?_)
      simp [swap, hj]
      omega
  · rw [MvPolynomial.eval_rename]
    have hcomp : Sum.elim z o ∘ Sum.inr = o := rfl
    rw [hcomp, eval_affinePoly]
    rfl

end Section54LinearizationAttack

section Section55OVStructure

/-- Permutation of `Fin n` placing the `n - t` variables `y` first (as vinegar variables) and the
`t` variables `x` last (as oil variables), for Section 5.5. -/
def swapHeadTailEquiv {n t : ℕ} (htn : t ≤ n) : Fin n ≃ Fin n where
  toFun i := if h : i.1 < n - t then ⟨t + i.1, by omega⟩ else ⟨i.1 - (n - t), by omega⟩
  invFun j := if h : j.1 < t then ⟨n - t + j.1, by omega⟩ else ⟨j.1 - t, by omega⟩
  left_inv i := by
    dsimp only
    by_cases h : i.1 < n - t
    · have h2 : ¬ (t + i.1 < t) := by omega
      simp only [h, ↓reduceDIte, h2]
      exact Fin.ext (by dsimp only; omega)
    · have h2 : i.1 - (n - t) < t := by omega
      simp only [h, ↓reduceDIte, h2]
      exact Fin.ext (by dsimp only; omega)
  right_inv j := by
    dsimp only
    by_cases h : j.1 < t
    · have h2 : ¬ (n - t + j.1 < n - t) := by omega
      simp only [h, ↓reduceDIte, h2]
      exact Fin.ext (by dsimp only; omega)
    · have h2 : j.1 - t < n - t := by omega
      simp only [h, ↓reduceDIte, h2]
      exact Fin.ext (by dsimp only; omega)

/-- Section 5.5: after applying the $t$-twist, the first $t$
coordinates `x - q(y)` of $G$ remain an Oil-and-Vinegar system with `n - t` vinegar variables `y`
and `t` oil variables `x`. -/
theorem twistedPoly_head_isOV {K : Type*} [Field K] {n m t s : ℕ}
    {htn : t ≤ n} {htm : t ≤ m} {hs : t + s ≤ n}
    (S : PestoScheme K n m t s htn htm hs) (k : Fin m) (hk : k.1 < t) :
    MvPolynomial.rename (swapHeadTailEquiv htn).symm (S.twistedPoly k) ∈
      ovPolySubmodule K n (n - t) := by
  classical
  rw [mem_ovPolySubmodule_iff]
  intro d hd
  rw [MvPolynomial.support_rename_of_injective (swapHeadTailEquiv htn).symm.injective,
    Finset.mem_image] at hd
  rcases hd with ⟨μ, hμ, rfl⟩
  have hhead := S.twistedPoly_head_monomials k hk hμ
  have hdeg : (Finsupp.mapDomain (swapHeadTailEquiv htn).symm μ).degree = μ.degree := by
    change (Finsupp.mapDomain (swapHeadTailEquiv htn).symm μ).sum (fun _ e ↦ e) =
      μ.sum (fun _ e ↦ e)
    rw [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
  have htail : tailDegree (n - t) (Finsupp.mapDomain (swapHeadTailEquiv htn).symm μ) =
      headDegree t μ := by
    rw [tailDegree_eq_sum, headDegree_eq_sum, ← Equiv.sum_comp (swapHeadTailEquiv htn).symm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finsupp.mapDomain_apply_of_injective (swapHeadTailEquiv htn).symm.injective]
    by_cases hj : j.1 < t
    · have hge : n - t ≤ ((swapHeadTailEquiv htn).symm j).1 := by
        simp [swapHeadTailEquiv, hj]
      simp [hj, hge]
    · have hlt : ¬ (n - t ≤ ((swapHeadTailEquiv htn).symm j).1) := by
        simp [swapHeadTailEquiv, hj]; omega
      simp [hj, hlt]
  exact ⟨by rw [hdeg]; exact hhead.1, by rw [htail]; exact hhead.2.1⟩

end Section55OVStructure

end Papers.arxiv_2405_20968
