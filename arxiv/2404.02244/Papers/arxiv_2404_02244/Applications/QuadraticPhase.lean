module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. T. Gowers, Ben Green, Freddie Manners,
   Terence Tao, "Marton's Conjecture in abelian groups with bounded torsion", arXiv:2404.02244,
   https://arxiv.org/abs/2404.02244v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.GowersUncertainty.SelfDuality
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Projection

/-!
# Quadratic Phases, Linear Subspace Decomposition, and Coset Fourier Symmetry on $\mathbb{F}_p^n$

Auxiliary definitions and linear-algebraic / Fourier-analytic lemmas supporting the Appendix C
deduction of the polynomial Gowers $U^3$ inverse theorem (`Corollary
\label{inverse-cor}`) in `arXiv:2404.02244`.

## Main declarations
- `Papers.arxiv_2404_02244.IsQuadraticPhase`: predicate asserting that a phase
  `φ : (Fin n → ZMod p) → ZMod p` is a quadratic polynomial `(x ⬝ᵥ M.mulVec x) + (b ⬝ᵥ x) + c`.
- `Papers.arxiv_2404_02244.isQuadraticPhase_iff_exists_mvPolynomial`: equivalence between
  `IsQuadraticPhase` and evaluation of an `MvPolynomial` of `totalDegree ≤ 2`.
- `Papers.arxiv_2404_02244.exists_linearMap_sub_mem_sndKer`: existence of a `ZMod p`-linear
  section `M₀` for a subgroup `H ≤ (Fin n → ZMod p) × (Fin n → ZMod p)`.
- `Papers.arxiv_2404_02244.card_ker_sub_transpose_ge`: symmetry lower bound on the kernel
  `W = ker(M - Mᵀ)` via Cauchy–Schwarz and Plancherel.
- `Papers.arxiv_2404_02244.exists_coset_char_corr_ge_of_fiber_corr`: coset character
  concentration on `y₀ + W` from fiber correlation over `H''₀`.
- `Papers.arxiv_2404_02244.exists_quadraticPhase_corr_ge_of_coset_expect`: globalizing coset-wise
  quadratic correlation to a single quadratic polynomial on `Fin n → ZMod p`.

## Source correspondence
- `main.tex`: `Corollary \label{inverse-cor}` and Appendix C.

## Formalization Notes
None.
-/

@[expose] public section

noncomputable section

open Finset
open scoped BigOperators Pointwise

namespace Papers.arxiv_2404_02244

section QuadraticPhaseDef

/-- A function `φ : (Fin n → ZMod p) → ZMod p` is a quadratic polynomial if there exist a matrix
`M : Matrix (Fin n) (Fin n) (ZMod p)`, a vector `b : Fin n → ZMod p`, and a scalar `c : ZMod p`
such that `φ x = (x ⬝ᵥ M.mulVec x) + (b ⬝ᵥ x) + c` for all `x`. -/
def IsQuadraticPhase {p n : ℕ} (φ : (Fin n → ZMod p) → ZMod p) : Prop :=
  ∃ (M : Matrix (Fin n) (Fin n) (ZMod p)) (b : Fin n → ZMod p) (c : ZMod p),
    ∀ x, φ x = (x ⬝ᵥ M.mulVec x) + (b ⬝ᵥ x) + c

/-- Definitional characterization of `IsQuadraticPhase`. -/
theorem isQuadraticPhase_def {p n : ℕ} (φ : (Fin n → ZMod p) → ZMod p) :
    IsQuadraticPhase φ ↔
      ∃ (M : Matrix (Fin n) (Fin n) (ZMod p)) (b : Fin n → ZMod p) (c : ZMod p),
        ∀ x, φ x = (x ⬝ᵥ M.mulVec x) + (b ⬝ᵥ x) + c :=
  Iff.rfl

/-- The identically zero phase is a quadratic polynomial. -/
theorem isQuadraticPhase_zero (p n : ℕ) :
    IsQuadraticPhase (0 : (Fin n → ZMod p) → ZMod p) :=
  ⟨0, 0, 0, fun x ↦ by simp⟩

/-- A shifted quadratic form `(x - y) ⬝ᵥ M (x - y) + (b ⬝ᵥ (x - y)) + c` defined from a
`ZMod p`-linear map `M` is a quadratic polynomial on `Fin n → ZMod p`. -/
theorem isQuadraticPhase_of_shifted_linearMap {p n : ℕ} [Fact (Nat.Prime p)]
    (M : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p))
    (y b : Fin n → ZMod p) (c : ZMod p) :
    IsQuadraticPhase (fun x : Fin n → ZMod p ↦
      ((x - y) ⬝ᵥ M (x - y)) + (b ⬝ᵥ (x - y)) + c) := by
  let Mmat : Matrix (Fin n) (Fin n) (ZMod p) := LinearMap.toMatrix' M
  let b' : Fin n → ZMod p := b - M y - Mmat.transpose.mulVec y
  let c' : ZMod p := (y ⬝ᵥ M y) - (b ⬝ᵥ y) + c
  refine ⟨Mmat, b', c', fun x ↦ ?_⟩
  dsimp only
  have hM : ∀ u : Fin n → ZMod p, Mmat.mulVec u = M u := fun u ↦
    LinearMap.toMatrix'_mulVec M u
  have hsub : (x - y) ⬝ᵥ M (x - y) =
      (x ⬝ᵥ M x) - (x ⬝ᵥ M y) - (y ⬝ᵥ M x) + (y ⬝ᵥ M y) := by
    rw [map_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]
    ring
  have hyMx : y ⬝ᵥ M x = Mmat.transpose.mulVec y ⬝ᵥ x := by
    rw [← hM x, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  have hb : b ⬝ᵥ (x - y) = (b ⬝ᵥ x) - (b ⬝ᵥ y) := dotProduct_sub b x y
  have hb' : b' ⬝ᵥ x = (b ⬝ᵥ x) - (M y ⬝ᵥ x) - (Mmat.transpose.mulVec y ⬝ᵥ x) := by
    simp only [b', sub_dotProduct]
  rw [hM x, hsub, hb, hb', dotProduct_comm x (M y), hyMx]
  dsimp only [c']
  ring

private lemma isQuadraticPhase_add {p n : ℕ} {φ₁ φ₂ : (Fin n → ZMod p) → ZMod p}
    (h₁ : IsQuadraticPhase φ₁) (h₂ : IsQuadraticPhase φ₂) :
    IsQuadraticPhase (fun x ↦ φ₁ x + φ₂ x) := by
  obtain ⟨M₁, b₁, c₁, hφ₁⟩ := h₁
  obtain ⟨M₂, b₂, c₂, hφ₂⟩ := h₂
  refine ⟨M₁ + M₂, b₁ + b₂, c₁ + c₂, fun x ↦ ?_⟩
  dsimp only
  rw [hφ₁ x, hφ₂ x, Matrix.add_mulVec, dotProduct_add, add_dotProduct]
  ring

private lemma isQuadraticPhase_const {p n : ℕ} (c : ZMod p) :
    IsQuadraticPhase (fun _ : Fin n → ZMod p ↦ c) :=
  ⟨0, 0, c, fun _ ↦ by simp⟩

private lemma isQuadraticPhase_linear {p n : ℕ} (a : ZMod p) (i : Fin n) :
    IsQuadraticPhase (fun x : Fin n → ZMod p ↦ a * x i) := by
  refine ⟨0, Pi.single i a, 0, fun x ↦ ?_⟩
  simp [dotProduct, Pi.single_apply, ite_mul, zero_mul]

private lemma isQuadraticPhase_quad {p n : ℕ} (a : ZMod p) (i j : Fin n) :
    IsQuadraticPhase (fun x : Fin n → ZMod p ↦ a * (x i * x j)) := by
  let M : Matrix (Fin n) (Fin n) (ZMod p) :=
    fun r s ↦ if r = i then (if s = j then a else 0) else 0
  refine ⟨M, 0, 0, fun x ↦ ?_⟩
  have hmul (r : Fin n) : M.mulVec x r = if r = i then a * x j else 0 := by
    simp [M, Matrix.mulVec, dotProduct, ite_mul, zero_mul]
  simp only [dotProduct, hmul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  ring

private lemma finsupp_prod_pow_eq_toMultiset_prod {p n : ℕ} (d : Fin n →₀ ℕ)
    (x : Fin n → ZMod p) :
    (d.prod fun i k ↦ x i ^ k) = ((Finsupp.toMultiset d).map x).prod := by
  induction d using Finsupp.induction with
  | zero => simp
  | single_add i k d' _ _ ih =>
    rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
      Finsupp.prod_single_index (h := fun j e ↦ x j ^ e) (pow_zero (x i)),
      map_add, Finsupp.toMultiset_single,
      Multiset.map_add, Multiset.prod_add, Multiset.map_nsmul, Multiset.map_singleton,
      Multiset.prod_nsmul, Multiset.prod_singleton, ih]

private lemma isQuadraticPhase_monomial_of_le_two {p n : ℕ} (d : Fin n →₀ ℕ)
    (hd : Multiset.card (Finsupp.toMultiset d) ≤ 2) (a : ZMod p) :
    IsQuadraticPhase (fun x : Fin n → ZMod p ↦ a * (d.prod fun i k ↦ x i ^ k)) := by
  simp_rw [finsupp_prod_pow_eq_toMultiset_prod]
  set m : Multiset (Fin n) := Finsupp.toMultiset d
  have hm : Multiset.card m ≤ 2 := hd
  interval_cases hcard : Multiset.card m
  · rw [Multiset.card_eq_zero.mp hcard]
    simpa using isQuadraticPhase_const (n := n) a
  · obtain ⟨i, hi⟩ := Multiset.card_eq_one.mp hcard
    rw [hi]
    simpa using isQuadraticPhase_linear a i
  · obtain ⟨i, j, hij⟩ := Multiset.card_eq_two.mp hcard
    rw [hij]
    simpa using isQuadraticPhase_quad a i j

/-- Equivalence between `IsQuadraticPhase` and evaluation of a multivariate polynomial in
`MvPolynomial (Fin n) (ZMod p)` of total degree at most `2`. -/
theorem isQuadraticPhase_iff_exists_mvPolynomial {p n : ℕ} [Fact (Nat.Prime p)]
    (φ : (Fin n → ZMod p) → ZMod p) :
    IsQuadraticPhase φ ↔
      ∃ P : MvPolynomial (Fin n) (ZMod p),
        P.totalDegree ≤ 2 ∧ ∀ x, φ x = MvPolynomial.eval x P := by
  constructor
  · rintro ⟨M, b, c, hφ⟩
    let P : MvPolynomial (Fin n) (ZMod p) :=
      (∑ i : Fin n, ∑ j : Fin n,
          MvPolynomial.C (M i j) * MvPolynomial.X i * MvPolynomial.X j) +
        (∑ i : Fin n, MvPolynomial.C (b i) * MvPolynomial.X i) +
        MvPolynomial.C c
    refine ⟨P, ?_, fun x ↦ ?_⟩
    · have hq : (∑ i : Fin n, ∑ j : Fin n,
          MvPolynomial.C (M i j) * MvPolynomial.X i * MvPolynomial.X j).totalDegree ≤ 2 := by
        refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_
        refine MvPolynomial.totalDegree_finsetSum_le fun j _ ↦ ?_
        calc (MvPolynomial.C (M i j) * MvPolynomial.X i * MvPolynomial.X j).totalDegree
            ≤ (MvPolynomial.C (M i j) * MvPolynomial.X i).totalDegree +
                (MvPolynomial.X j : MvPolynomial (Fin n) (ZMod p)).totalDegree :=
              MvPolynomial.totalDegree_mul _ _
          _ ≤ (MvPolynomial.C (M i j) : MvPolynomial (Fin n) (ZMod p)).totalDegree +
                (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod p)).totalDegree +
                (MvPolynomial.X j : MvPolynomial (Fin n) (ZMod p)).totalDegree :=
              Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _
          _ = 2 := by
              rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X,
                MvPolynomial.totalDegree_X]
      have hl : (∑ i : Fin n, MvPolynomial.C (b i) * MvPolynomial.X i).totalDegree ≤ 2 := by
        refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_
        calc (MvPolynomial.C (b i) * MvPolynomial.X i).totalDegree
            ≤ (MvPolynomial.C (b i) : MvPolynomial (Fin n) (ZMod p)).totalDegree +
                (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod p)).totalDegree :=
              MvPolynomial.totalDegree_mul _ _
          _ ≤ 2 := by
              rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
              omega
      have hc : (MvPolynomial.C c : MvPolynomial (Fin n) (ZMod p)).totalDegree ≤ 2 := by
        rw [MvPolynomial.totalDegree_C]
        omega
      calc P.totalDegree
          ≤ max ((∑ i : Fin n, ∑ j : Fin n,
                MvPolynomial.C (M i j) * MvPolynomial.X i * MvPolynomial.X j) +
              (∑ i : Fin n, MvPolynomial.C (b i) * MvPolynomial.X i)).totalDegree
              (MvPolynomial.C c : MvPolynomial (Fin n) (ZMod p)).totalDegree :=
            MvPolynomial.totalDegree_add _ _
        _ ≤ max (max (∑ i : Fin n, ∑ j : Fin n,
                MvPolynomial.C (M i j) * MvPolynomial.X i * MvPolynomial.X j).totalDegree
              (∑ i : Fin n, MvPolynomial.C (b i) * MvPolynomial.X i).totalDegree)
              (MvPolynomial.C c : MvPolynomial (Fin n) (ZMod p)).totalDegree :=
            max_le_max_right _ (MvPolynomial.totalDegree_add _ _)
        _ ≤ 2 := max_le (max_le hq hl) hc
    · rw [hφ x]
      simp only [P, map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
        dotProduct, Matrix.mulVec, Finset.mul_sum]
      congr 1
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  · rintro ⟨P, hdeg, hφ⟩
    have hfun : φ = fun x : Fin n → ZMod p ↦
        ∑ d ∈ P.support, P.coeff d * (d.prod fun i k ↦ x i ^ k) := by
      ext x
      rw [hφ x, MvPolynomial.eval_eq]
      rfl
    rw [hfun]
    have hdeg_sup : (P.support.sup fun d ↦ Multiset.card (Finsupp.toMultiset d)) ≤ 2 := by
      rwa [← MvPolynomial.totalDegree_eq]
    have hsum_quad : ∀ s : Finset (Fin n →₀ ℕ), s ⊆ P.support →
        IsQuadraticPhase (fun x : Fin n → ZMod p ↦
          ∑ d ∈ s, P.coeff d * (d.prod fun i k ↦ x i ^ k)) := by
      intro s hs
      classical
      induction s using Finset.induction_on with
      | empty =>
        simpa using isQuadraticPhase_const (n := n) (0 : ZMod p)
      | insert d s hds ih =>
        have hd_mem : d ∈ P.support := hs (Finset.mem_insert_self d s)
        have hd_le : Multiset.card (Finsupp.toMultiset d) ≤ 2 :=
          (Finset.le_sup (f := fun m ↦ Multiset.card (Finsupp.toMultiset m)) hd_mem).trans
            hdeg_sup
        have h1 : IsQuadraticPhase (fun x : Fin n → ZMod p ↦
            P.coeff d * (d.prod fun i k ↦ x i ^ k)) :=
          isQuadraticPhase_monomial_of_le_two d hd_le (P.coeff d)
        have h2 := ih (Set.Subset.trans (Finset.subset_insert d s) hs)
        have heq : (fun x : Fin n → ZMod p ↦
              ∑ d' ∈ insert d s, P.coeff d' * (d'.prod fun i k ↦ x i ^ k)) =
            (fun x : Fin n → ZMod p ↦
              P.coeff d * (d.prod fun i k ↦ x i ^ k) +
                ∑ d' ∈ s, P.coeff d' * (d'.prod fun i k ↦ x i ^ k)) := by
          ext x
          exact Finset.sum_insert hds
        rw [heq]
        exact isQuadraticPhase_add h1 h2
    exact hsum_quad P.support Finset.Subset.rfl

end QuadraticPhaseDef

section ZModLinearStructure

/-- Every additive subgroup of `Fin n → ZMod p` is a `ZMod p`-submodule. -/
def addSubgroupToSubmodule {p n : ℕ} [NeZero p] (K : AddSubgroup (Fin n → ZMod p)) :
    Submodule (ZMod p) (Fin n → ZMod p) where
  carrier := K
  add_mem' := K.add_mem
  zero_mem' := K.zero_mem
  smul_mem' c x hx := by
    have hc : c • x = c.val • x := by
      ext i
      simp only [Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
      rw [ZMod.natCast_zmod_val]
    rw [hc]
    exact K.nsmul_mem hx c.val

@[simp]
theorem mem_addSubgroupToSubmodule_iff {p n : ℕ} [NeZero p] {K : AddSubgroup (Fin n → ZMod p)}
    {x : Fin n → ZMod p} :
    x ∈ addSubgroupToSubmodule K ↔ x ∈ K :=
  Iff.rfl

/-- Every additive subgroup of `(Fin n → ZMod p) × (Fin n → ZMod p)` is a `ZMod p`-submodule. -/
def addSubgroupProdToSubmodule {p n : ℕ} [NeZero p]
    (H : AddSubgroup ((Fin n → ZMod p) × (Fin n → ZMod p))) :
    Submodule (ZMod p) ((Fin n → ZMod p) × (Fin n → ZMod p)) where
  carrier := H
  add_mem' := H.add_mem
  zero_mem' := H.zero_mem
  smul_mem' c u hu := by
    have hc : c • u = c.val • u := by
      refine Prod.ext ?_ ?_
      · ext i
        change c * u.1 i = c.val • u.1 i
        simp only [nsmul_eq_mul, ZMod.natCast_zmod_val]
      · ext i
        change c * u.2 i = c.val • u.2 i
        simp only [nsmul_eq_mul, ZMod.natCast_zmod_val]
    rw [hc]
    exact H.nsmul_mem hu c.val

@[simp]
theorem mem_addSubgroupProdToSubmodule_iff {p n : ℕ} [NeZero p]
    {H : AddSubgroup ((Fin n → ZMod p) × (Fin n → ZMod p))}
    {u : (Fin n → ZMod p) × (Fin n → ZMod p)} :
    u ∈ addSubgroupProdToSubmodule H ↔ u ∈ H :=
  Iff.rfl

private lemma stdAddChar_sum_fin {p : ℕ} [NeZero p] {ι : Type*} (s : Finset ι) (g : ι → ZMod p) :
    ZMod.stdAddChar (∑ i ∈ s, g i) = ∏ i ∈ s, ZMod.stdAddChar (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, AddChar.map_add_eq_mul, ih, Finset.prod_insert ha]

private lemma addChar_sum_fin {G : Type*} [AddCommGroup G] (χ : AddChar G ℂ)
    {ι : Type*} (s : Finset ι) (g : ι → G) :
    χ (∑ i ∈ s, g i) = ∏ i ∈ s, χ (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, AddChar.map_add_eq_mul, ih, Finset.prod_insert ha]

/-- Every additive character on `Fin n → ZMod p` is represented by `ZMod.stdAddChar (ξ ⬝ᵥ ·)`
for some frequency vector `ξ : Fin n → ZMod p`. -/
theorem exists_dotProduct_eq_addChar {p n : ℕ} [NeZero p]
    (χ : AddChar (Fin n → ZMod p) ℂ) :
    ∃ ξ : Fin n → ZMod p, ∀ x : Fin n → ZMod p, χ x = ZMod.stdAddChar (ξ ⬝ᵥ x) := by
  have hcoord : ∀ i : Fin n, ∃ a : ZMod p,
      ∀ t : ZMod p, χ (Pi.single i t) = ZMod.stdAddChar (a * t) := by
    intro i
    let χᵢ : AddChar (ZMod p) ℂ :=
      { toFun := fun t ↦ χ (Pi.single i t)
        map_zero_eq_one' := by simp
        map_add_eq_mul' := fun s t ↦ by rw [Pi.single_add, AddChar.map_add_eq_mul] }
    obtain ⟨a, ha⟩ := (AddChar.zmodAddEquiv (n := p)).surjective χᵢ
    refine ⟨a, fun t ↦ ?_⟩
    have ht : (AddChar.zmodAddEquiv a) t = χᵢ t := DFunLike.congr_fun ha t
    exact ht.symm
  choose ξ hξ using hcoord
  refine ⟨ξ, fun x ↦ ?_⟩
  have hx_sum : x = ∑ i : Fin n, Pi.single i (x i) := (Finset.univ_sum_single x).symm
  conv_lhs => rw [hx_sum]
  rw [addChar_sum_fin]
  simp_rw [hξ, ← stdAddChar_sum_fin]
  rfl

/-- First-coordinate projection `H₀ = {x | ∃ y, (x, y) ∈ H}` of a subgroup `H ≤ V × V`. -/
def fstProjAddSubgroup {G : Type*} [AddCommGroup G] (H : AddSubgroup (G × G)) :
    AddSubgroup G :=
  H.map (AddMonoidHom.fst G G)

@[simp]
theorem mem_fstProjAddSubgroup_iff {G : Type*} [AddCommGroup G]
    {H : AddSubgroup (G × G)} {x : G} :
    x ∈ fstProjAddSubgroup H ↔ ∃ y : G, (x, y) ∈ H := by
  simp [fstProjAddSubgroup]

/-- Vertical fiber `H₁ = {y | (0, y) ∈ H}` of a subgroup `H ≤ V × V`. -/
def sndKerAddSubgroup {G : Type*} [AddCommGroup G] (H : AddSubgroup (G × G)) :
    AddSubgroup G :=
  H.comap (AddMonoidHom.inr G G)

@[simp]
theorem mem_sndKerAddSubgroup_iff {G : Type*} [AddCommGroup G]
    {H : AddSubgroup (G × G)} {y : G} :
    y ∈ sndKerAddSubgroup H ↔ (0, y) ∈ H :=
  Iff.rfl

/-- Cardinality factorization `Nat.card H = Nat.card (fstProjAddSubgroup H) * Nat.card
(sndKerAddSubgroup H)` for any subgroup `H ≤ G × G`. -/
theorem card_eq_card_fstProj_mul_card_sndKer {G : Type*} [AddCommGroup G]
    (H : AddSubgroup (G × G)) :
    Nat.card H = Nat.card (fstProjAddSubgroup H) * Nat.card (sndKerAddSubgroup H) := by
  let π : H →+ fstProjAddSubgroup H :=
    { toFun := fun u ↦ ⟨u.1.1, mem_fstProjAddSubgroup_iff.mpr ⟨u.1.2, u.2⟩⟩
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hsurj : Function.Surjective π := by
    rintro ⟨x, hx⟩
    obtain ⟨y, hxy⟩ := mem_fstProjAddSubgroup_iff.mp hx
    exact ⟨⟨(x, y), hxy⟩, rfl⟩
  have hquot_equiv : (H ⧸ π.ker) ≃ fstProjAddSubgroup H :=
    (QuotientAddGroup.quotientKerEquivOfSurjective π hsurj).toEquiv
  have hker_equiv : π.ker ≃ sndKerAddSubgroup H :=
    { toFun := fun u ↦ ⟨u.1.1.2, by
        have h0 : u.1.1.1 = 0 := Subtype.ext_iff.mp u.2
        have hmem : (0, u.1.1.2) ∈ H := by
          have : (u.1.1.1, u.1.1.2) = (0, u.1.1.2) := Prod.ext h0 rfl
          exact this ▸ u.1.2
        exact hmem⟩
      invFun := fun y ↦ ⟨⟨(0, y.1), y.2⟩, rfl⟩
      left_inv := fun u ↦ by
        have h0 : u.1.1.1 = 0 := Subtype.ext_iff.mp u.2
        ext
        · exact h0.symm
        · rfl
      right_inv := fun _ ↦ rfl }
  have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup π.ker
  rw [hlag, Nat.card_congr hquot_equiv, Nat.card_congr hker_equiv]

/-- Given a subgroup `H ≤ (Fin n → ZMod p) × (Fin n → ZMod p)` over a prime field `ZMod p`, there
exists a `ZMod p`-linear map `M₀ : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p)` such that
`y - M₀ x ∈ sndKerAddSubgroup H` for every `(x, y) ∈ H`. -/
theorem exists_linearMap_sub_mem_sndKer {p n : ℕ} [Fact (Nat.Prime p)]
    (H : AddSubgroup ((Fin n → ZMod p) × (Fin n → ZMod p))) :
    ∃ M₀ : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p),
      ∀ x y : Fin n → ZMod p, (x, y) ∈ H → y - M₀ x ∈ sndKerAddSubgroup H := by
  let V := Fin n → ZMod p
  let W₀ : Submodule (ZMod p) V := addSubgroupToSubmodule (fstProjAddSubgroup H)
  let Hsub : Submodule (ZMod p) (V × V) := addSubgroupProdToSubmodule H
  let b := Module.Basis.ofVectorSpace (ZMod p) W₀
  have hy_ex : ∀ i, ∃ y : V, ((b i : V), y) ∈ H := fun i ↦
    mem_fstProjAddSubgroup_iff.mp (b i).2
  choose y_basis hy_basis using hy_ex
  let f₀ : W₀ →ₗ[ZMod p] V := b.constr (ZMod p) y_basis
  have hf₀_mem : ∀ w : W₀, ((w : V), f₀ w) ∈ H := by
    intro w
    have hrepr : (Finsupp.linearCombination (ZMod p) (fun i ↦ b i)) (b.repr w) = w :=
      b.linearCombination_repr w
    have hsum_mem : (∑ i ∈ (b.repr w).support,
        (b.repr w i) • (((b i : V), y_basis i) : V × V)) ∈ Hsub :=
      Hsub.sum_mem fun i _ ↦ Hsub.smul_mem _ (hy_basis i)
    have hpair : (∑ i ∈ (b.repr w).support,
        (b.repr w i) • (((b i : V), y_basis i) : V × V)) = ((w : V), f₀ w) := by
      ext1
      · have h1 := congr_arg Subtype.val hrepr
        rw [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum] at h1
        simpa [Prod.fst_sum] using h1
      · rw [Prod.snd_sum]
        simp only [Prod.smul_snd]
        have hf₀_eq : f₀ w = (Finsupp.linearCombination (ZMod p) y_basis) (b.repr w) := by
          simp [f₀, Module.Basis.constr_apply_fintype, Finsupp.linearCombination_apply,
            Finsupp.sum_fintype]
        rw [hf₀_eq, Finsupp.linearCombination_apply, Finsupp.sum]
    rw [← hpair]
    exact hsum_mem
  obtain ⟨U₀, hCompl⟩ := Submodule.exists_isCompl W₀
  let e := Submodule.prodEquivOfIsCompl W₀ U₀ hCompl
  let M₀ : V →ₗ[ZMod p] V :=
    (f₀.comp (LinearMap.fst (ZMod p) W₀ U₀)).comp e.symm.toLinearMap
  refine ⟨M₀, fun x y hxy ↦ ?_⟩
  have hxW₀ : x ∈ W₀ := mem_fstProjAddSubgroup_iff.mpr ⟨y, hxy⟩
  let w : W₀ := ⟨x, hxW₀⟩
  have hew : e (w, 0) = x := by
    simp [e, w]
  have hM₀x : M₀ x = f₀ w := by
    have hsymm : e.symm x = (w, 0) := e.symm_apply_eq.mpr hew.symm
    simp [M₀, hsymm]
  rw [mem_sndKerAddSubgroup_iff, hM₀x]
  have hdiff : (x, y) - ((w : V), f₀ w) ∈ H := H.sub_mem hxy (hf₀_mem w)
  have hpair_eq : (x, y) - ((w : V), f₀ w) = (0, y - f₀ w) :=
    Prod.ext (sub_self x) rfl
  rwa [hpair_eq] at hdiff

/-- Transpose of a `ZMod p`-linear endomorphism `M` of `Fin n → ZMod p` with respect to the
standard dot product. -/
def transposeLinearMap {p n : ℕ}
    (M : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p)) :
    (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) where
  toFun u i := ∑ j : Fin n, M (Pi.single i 1) j * u j
  map_add' u v := funext fun i ↦ by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c u := funext fun i ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Adjoint identity `u ⬝ᵥ transposeLinearMap M v = v ⬝ᵥ M u`. -/
theorem dotProduct_transposeLinearMap {p n : ℕ}
    (M : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p))
    (u v : Fin n → ZMod p) :
    u ⬝ᵥ transposeLinearMap M v = v ⬝ᵥ M u := by
  have hu : u = ∑ i : Fin n, u i • Pi.single i 1 := by
    ext j
    simp [Pi.single_apply]
  have hMu : M u = ∑ i : Fin n, u i • M (Pi.single i 1) := by
    conv_lhs => rw [hu]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ map_smul M (u i) (Pi.single i 1)
  calc u ⬝ᵥ transposeLinearMap M v
      = ∑ i : Fin n, ∑ j : Fin n, u i * (M (Pi.single i 1) j * v j) := by
          simp only [dotProduct, transposeLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
            Finset.mul_sum]
    _ = ∑ j : Fin n, ∑ i : Fin n, u i * (M (Pi.single i 1) j * v j) := Finset.sum_comm
    _ = v ⬝ᵥ M u := by
          simp only [dotProduct, hMu, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Skew-symmetry `(M u - transposeLinearMap M u) ⬝ᵥ v = -((M v - transposeLinearMap M v) ⬝ᵥ u)`. -/
theorem dotProduct_sub_transpose_skew {p n : ℕ}
    (M : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p))
    (u v : Fin n → ZMod p) :
    (M u - transposeLinearMap M u) ⬝ᵥ v =
      -((M v - transposeLinearMap M v) ⬝ᵥ u) := by
  rw [sub_dotProduct, sub_dotProduct, dotProduct_comm (transposeLinearMap M u) v,
    dotProduct_transposeLinearMap, dotProduct_comm (transposeLinearMap M v) u,
    dotProduct_transposeLinearMap, dotProduct_comm (M u) v, dotProduct_comm u (M v)]
  ring

/-- For `L := M - transposeLinearMap M` and `W := LinearMap.ker L`, every `L h` belongs to
`ZMod.dotOrtho W.toAddSubgroup`. -/
theorem sub_transpose_mem_dotOrtho_ker {p n : ℕ}
    (M : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p))
    (h : Fin n → ZMod p) :
    (M h - transposeLinearMap M h) ∈
      ZMod.dotOrtho (LinearMap.ker (M - transposeLinearMap M)).toAddSubgroup := by
  rw [ZMod.mem_dotOrtho_iff]
  intro w hw
  rw [Submodule.mem_toAddSubgroup, LinearMap.mem_ker, LinearMap.sub_apply] at hw
  rw [dotProduct_sub_transpose_skew M h w, hw, zero_dotProduct, neg_zero]

end ZModLinearStructure

section QuadraticSymmetryFourier

/-- Twisting `f` by `e_p(-(x ⬝ᵥ M x))` converts a linear derivative phase `2 • M h + ξ₀`
into the shifted skew-symmetric linear phase `(M h - transposeLinearMap M h) + ξ₀`. -/
theorem norm_mulDeriv_quadTwist_eq {p n : ℕ} [NeZero p]
    (M : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p))
    (ξ₀ h : Fin n → ZMod p) (f : (Fin n → ZMod p) → ℂ) :
    let F₀ : (Fin n → ZMod p) → ℂ := fun x ↦ f x * ZMod.stdAddChar (-(x ⬝ᵥ M x))
    ‖((p ^ n : ℂ)⁻¹) * ∑ x : Fin n → ZMod p,
        F₀ (x + h) * starRingEnd ℂ (F₀ x) *
          ZMod.stdAddChar (-(((M h - transposeLinearMap M h) + ξ₀) ⬝ᵥ x))‖ =
      ‖((p ^ n : ℂ)⁻¹) * ∑ x : Fin n → ZMod p,
        f (x + h) * starRingEnd ℂ (f x) *
          ZMod.stdAddChar (-(((2 : ZMod p) • M h + ξ₀) ⬝ᵥ x))‖ := by
  intro F₀
  let c : ℂ := ZMod.stdAddChar (-(h ⬝ᵥ M h))
  have hc_norm : ‖c‖ = 1 := AddChar.norm_apply _ _
  have hsum : (∑ x : Fin n → ZMod p,
        F₀ (x + h) * starRingEnd ℂ (F₀ x) *
          ZMod.stdAddChar (-(((M h - transposeLinearMap M h) + ξ₀) ⬝ᵥ x))) =
      c * ∑ x : Fin n → ZMod p,
        f (x + h) * starRingEnd ℂ (f x) *
          ZMod.stdAddChar (-(((2 : ZMod p) • M h + ξ₀) ⬝ᵥ x)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    dsimp only [F₀, c]
    rw [map_mul, ← AddChar.inv_apply_eq_conj, ← AddChar.map_neg_eq_inv, neg_neg]
    have hquad : (x + h) ⬝ᵥ M (x + h) =
        (x ⬝ᵥ M x) + (x ⬝ᵥ M h) + (h ⬝ᵥ M x) + (h ⬝ᵥ M h) := by
      rw [map_add, add_dotProduct, dotProduct_add, dotProduct_add]
      ring
    have hsymm : (x ⬝ᵥ M h) + (h ⬝ᵥ M x) + ((M h - transposeLinearMap M h) ⬝ᵥ x) =
        ((2 : ZMod p) • M h) ⬝ᵥ x := by
      rw [← dotProduct_transposeLinearMap M x h, sub_dotProduct, dotProduct_comm x (M h),
        dotProduct_comm x (transposeLinearMap M h)]
      have h2 : ((2 : ZMod p) • M h) ⬝ᵥ x = (M h ⬝ᵥ x) + (M h ⬝ᵥ x) := by
        rw [two_smul, add_dotProduct]
      rw [h2]
      ring
    have hexp : -((x + h) ⬝ᵥ M (x + h)) + (x ⬝ᵥ M x) +
        (-(((M h - transposeLinearMap M h) + ξ₀) ⬝ᵥ x)) =
        -(h ⬝ᵥ M h) + (-(((2 : ZMod p) • M h + ξ₀) ⬝ᵥ x)) := by
      rw [hquad, add_dotProduct, add_dotProduct]
      linear_combination -hsymm
    calc f (x + h) * ZMod.stdAddChar (-((x + h) ⬝ᵥ M (x + h))) *
          (starRingEnd ℂ (f x) * ZMod.stdAddChar (x ⬝ᵥ M x)) *
          ZMod.stdAddChar (-(((M h - transposeLinearMap M h) + ξ₀) ⬝ᵥ x))
        = (f (x + h) * starRingEnd ℂ (f x)) *
            (ZMod.stdAddChar (-((x + h) ⬝ᵥ M (x + h))) *
              ZMod.stdAddChar (x ⬝ᵥ M x) *
              ZMod.stdAddChar (-(((M h - transposeLinearMap M h) + ξ₀) ⬝ᵥ x))) := by ring
      _ = (f (x + h) * starRingEnd ℂ (f x)) *
            ZMod.stdAddChar (-(h ⬝ᵥ M h) + (-(((2 : ZMod p) • M h + ξ₀) ⬝ᵥ x))) := by
          rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, hexp]
      _ = ZMod.stdAddChar (-(h ⬝ᵥ M h)) *
            (f (x + h) * starRingEnd ℂ (f x) *
              ZMod.stdAddChar (-(((2 : ZMod p) • M h + ξ₀) ⬝ᵥ x))) := by
          rw [AddChar.map_add_eq_mul]
          ring
  rw [hsum, ← mul_assoc, mul_comm ((p ^ n : ℂ)⁻¹) c, mul_assoc, norm_mul, hc_norm, one_mul]

/-- Fourier autocorrelation bound for the multiplicative derivative of `F` at frequency `ξ`. -/
theorem norm_expect_mulDeriv_dotChar_le_prodDFT {p n : ℕ} [NeZero p]
    (F : (Fin n → ZMod p) → ℂ) (h ξ : Fin n → ZMod p) :
    ‖((p ^ n : ℂ)⁻¹) * ∑ x : Fin n → ZMod p,
        F (x + h) * starRingEnd ℂ (F x) * ZMod.stdAddChar (-(ξ ⬝ᵥ x))‖ ≤
      ((p : ℝ) ^ n)⁻¹ * ∑ β : Fin n → ZMod p,
        ‖ZMod.prodDFT F (β + ξ)‖ * ‖ZMod.prodDFT F β‖ := by
  let s : ℂ := (((p : ℝ) ^ (-(n : ℝ) / 2) : ℝ) : ℂ)
  have hs_sq : s * s * (p ^ n : ℂ) = 1 := by
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
    have hp_ne : (p : ℂ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (NeZero.ne p))
    have h1 : ((p : ℝ) ^ (-(n : ℝ) / 2)) * ((p : ℝ) ^ (-(n : ℝ) / 2)) = ((p : ℝ) ^ n)⁻¹ := by
      rw [← Real.rpow_add hp_pos, show -(n : ℝ) / 2 + -(n : ℝ) / 2 = -(n : ℝ) by ring,
        Real.rpow_neg hp_pos.le, Real.rpow_natCast]
    dsimp only [s]
    rw [← Complex.ofReal_mul, h1, Complex.ofReal_inv, Complex.ofReal_pow,
      Complex.ofReal_natCast, inv_mul_cancel₀ hp_ne]
  have hsum_eq : (∑ x : Fin n → ZMod p,
        F (x + h) * starRingEnd ℂ (F x) * ZMod.stdAddChar (-(ξ ⬝ᵥ x))) =
      ∑ β : Fin n → ZMod p,
        ZMod.prodDFT F (β + ξ) * starRingEnd ℂ (ZMod.prodDFT F β) *
          ZMod.stdAddChar ((β + ξ) ⬝ᵥ h) := by
    have hterm (x : Fin n → ZMod p) :
        F (x + h) * starRingEnd ℂ (F x) * ZMod.stdAddChar (-(ξ ⬝ᵥ x)) =
          ∑ α : Fin n → ZMod p, ∑ β : Fin n → ZMod p,
            (s * s) * (ZMod.prodDFT F α * starRingEnd ℂ (ZMod.prodDFT F β) *
              ZMod.stdAddChar (α ⬝ᵥ h) * ZMod.stdAddChar ((α - β - ξ) ⬝ᵥ x)) := by
      have hF1 : F (x + h) = s * ∑ α : Fin n → ZMod p,
          ZMod.prodDFT F α * ZMod.stdAddChar (α ⬝ᵥ (x + h)) :=
        (ZMod.sum_prodDFT_mul_stdAddChar F (x + h)).symm
      have hF2 : starRingEnd ℂ (F x) = s * ∑ β : Fin n → ZMod p,
          starRingEnd ℂ (ZMod.prodDFT F β) * ZMod.stdAddChar (-(β ⬝ᵥ x)) := by
        conv_lhs => rw [← ZMod.sum_prodDFT_mul_stdAddChar F x]
        rw [map_mul, Complex.conj_ofReal, map_sum]
        congr 1
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        rw [map_mul, ← AddChar.inv_apply_eq_conj, ← AddChar.map_neg_eq_inv]
      rw [hF1, hF2, Finset.mul_sum]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro α _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro β _
      have hexp : α ⬝ᵥ (x + h) + -(β ⬝ᵥ x) + -(ξ ⬝ᵥ x) =
          (α ⬝ᵥ h) + ((α - β - ξ) ⬝ᵥ x) := by
        rw [dotProduct_add, sub_dotProduct, sub_dotProduct]
        ring
      calc s * (ZMod.prodDFT F α * ZMod.stdAddChar (α ⬝ᵥ (x + h))) *
            (s * (starRingEnd ℂ (ZMod.prodDFT F β) * ZMod.stdAddChar (-(β ⬝ᵥ x)))) *
            ZMod.stdAddChar (-(ξ ⬝ᵥ x))
          = (s * s) * (ZMod.prodDFT F α * starRingEnd ℂ (ZMod.prodDFT F β) *
              (ZMod.stdAddChar (α ⬝ᵥ (x + h)) * ZMod.stdAddChar (-(β ⬝ᵥ x)) *
                ZMod.stdAddChar (-(ξ ⬝ᵥ x)))) := by ring
        _ = (s * s) * (ZMod.prodDFT F α * starRingEnd ℂ (ZMod.prodDFT F β) *
              (ZMod.stdAddChar (α ⬝ᵥ h) * ZMod.stdAddChar ((α - β - ξ) ⬝ᵥ x))) := by
            rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, hexp,
              AddChar.map_add_eq_mul]
        _ = (s * s) * (ZMod.prodDFT F α * starRingEnd ℂ (ZMod.prodDFT F β) *
              ZMod.stdAddChar (α ⬝ᵥ h) * ZMod.stdAddChar ((α - β - ξ) ⬝ᵥ x)) := by ring
    have hmid : (∑ x : Fin n → ZMod p,
          F (x + h) * starRingEnd ℂ (F x) * ZMod.stdAddChar (-(ξ ⬝ᵥ x))) =
        ∑ α : Fin n → ZMod p,
          ZMod.prodDFT F α * starRingEnd ℂ (ZMod.prodDFT F (α - ξ)) *
            ZMod.stdAddChar (α ⬝ᵥ h) := by
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.sum_comm]
      have hinner (β : Fin n → ZMod p) :
          (∑ x : Fin n → ZMod p,
            (s * s) * (ZMod.prodDFT F α * starRingEnd ℂ (ZMod.prodDFT F β) *
              ZMod.stdAddChar (α ⬝ᵥ h) * ZMod.stdAddChar ((α - β - ξ) ⬝ᵥ x))) =
          if α - ξ = β then
            ZMod.prodDFT F α * starRingEnd ℂ (ZMod.prodDFT F β) * ZMod.stdAddChar (α ⬝ᵥ h)
          else 0 := by
        simp_rw [← Finset.mul_sum]
        rw [ZMod.sum_stdAddChar_dotProduct]
        have hiff : α - β - ξ = 0 ↔ α - ξ = β :=
          ⟨fun h1 ↦ by
              calc α - ξ = (α - β - ξ) + β := by abel
                _ = β := by rw [h1, zero_add],
            fun h1 ↦ by rw [← h1]; abel⟩
        by_cases hβ : α - ξ = β
        · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (hiff.mpr hβ) hn),
            ite_eq_left_iff.mpr (fun hn ↦ absurd hβ hn)]
          calc (s * s) * (ZMod.prodDFT F α * starRingEnd ℂ (ZMod.prodDFT F β) *
                ZMod.stdAddChar (α ⬝ᵥ h) * (p ^ n : ℂ))
              = (ZMod.prodDFT F α * starRingEnd ℂ (ZMod.prodDFT F β) *
                  ZMod.stdAddChar (α ⬝ᵥ h)) * (s * s * (p ^ n : ℂ)) := by ring
            _ = ZMod.prodDFT F α * starRingEnd ℂ (ZMod.prodDFT F β) *
                  ZMod.stdAddChar (α ⬝ᵥ h) := by rw [hs_sq, mul_one]
        · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd (hiff.mp hp) hβ),
            ite_eq_right_iff.mpr (fun hp ↦ absurd hp hβ), mul_zero, mul_zero]
      simp_rw [hinner]
      rw [Fintype.sum_ite_eq (α - ξ)
        (fun β ↦ ZMod.prodDFT F α * starRingEnd ℂ (ZMod.prodDFT F β) * ZMod.stdAddChar (α ⬝ᵥ h))]
    rw [hmid]
    let eSub : (Fin n → ZMod p) ≃ (Fin n → ZMod p) := Equiv.subRight ξ
    exact Fintype.sum_equiv eSub
      (fun α ↦ ZMod.prodDFT F α * starRingEnd ℂ (ZMod.prodDFT F (α - ξ)) *
        ZMod.stdAddChar (α ⬝ᵥ h))
      (fun β ↦ ZMod.prodDFT F (β + ξ) * starRingEnd ℂ (ZMod.prodDFT F β) *
        ZMod.stdAddChar ((β + ξ) ⬝ᵥ h))
      (fun α ↦ by simp [eSub])
  rw [hsum_eq, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun β _ ↦ ?_)
  rw [norm_mul, norm_mul, Complex.norm_conj, AddChar.norm_apply, mul_one]

/-- Exact coset Parseval identity relating the mean squared correlation of `F` on translates
`y + W` against `e_p(-ξ₁ ⬝ᵥ w)` to the `L²` mass of `prodDFT F` on `ξ₁ + W⊥`. -/
theorem expect_norm_coset_sum_sq_eq_sum_dotOrtho {p n : ℕ} [NeZero p]
    (W : AddSubgroup (Fin n → ZMod p)) (F : (Fin n → ZMod p) → ℂ)
    (ξ₁ : Fin n → ZMod p) :
    ((p : ℝ) ^ n)⁻¹ * ∑ y : Fin n → ZMod p,
        ‖((Nat.card W : ℂ)⁻¹) *
          ∑ w ∈ (Set.toFinite (W : Set (Fin n → ZMod p))).toFinset,
            F (y + w) * ZMod.stdAddChar (-(ξ₁ ⬝ᵥ w))‖ ^ 2 =
      ((p : ℝ) ^ n)⁻¹ *
        ∑ β ∈ (Set.toFinite (ξ₁ +ᵥ (ZMod.dotOrtho W : Set (Fin n → ZMod p)))).toFinset,
          ‖ZMod.prodDFT F β‖ ^ 2 := by
  classical
  let Wfin := (Set.toFinite (W : Set (Fin n → ZMod p))).toFinset
  let Kfin := (Set.toFinite (ξ₁ +ᵥ (ZMod.dotOrtho W : Set (Fin n → ZMod p)))).toFinset
  change ((p : ℝ) ^ n)⁻¹ * ∑ y : Fin n → ZMod p,
      ‖((Nat.card W : ℂ)⁻¹) * ∑ w ∈ Wfin, F (y + w) * ZMod.stdAddChar (-(ξ₁ ⬝ᵥ w))‖ ^ 2 =
    ((p : ℝ) ^ n)⁻¹ * ∑ β ∈ Kfin, ‖ZMod.prodDFT F β‖ ^ 2
  let s : ℂ := (((p : ℝ) ^ (-(n : ℝ) / 2) : ℝ) : ℂ)
  have hs_sq : s * s * (p ^ n : ℂ) = 1 := by
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
    have hp_ne : (p : ℂ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (NeZero.ne p))
    have h1 : ((p : ℝ) ^ (-(n : ℝ) / 2)) * ((p : ℝ) ^ (-(n : ℝ) / 2)) = ((p : ℝ) ^ n)⁻¹ := by
      rw [← Real.rpow_add hp_pos, show -(n : ℝ) / 2 + -(n : ℝ) / 2 = -(n : ℝ) by ring,
        Real.rpow_neg hp_pos.le, Real.rpow_natCast]
    dsimp only [s]
    rw [← Complex.ofReal_mul, h1, Complex.ofReal_inv, Complex.ofReal_pow,
      Complex.ofReal_natCast, inv_mul_cancel₀ hp_ne]
  have hW_ne : (Nat.card W : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hcoset_eval (y : Fin n → ZMod p) :
      ((Nat.card W : ℂ)⁻¹) * ∑ w ∈ Wfin, F (y + w) * ZMod.stdAddChar (-(ξ₁ ⬝ᵥ w)) =
        s * ∑ β ∈ Kfin, ZMod.prodDFT F β * ZMod.stdAddChar (β ⬝ᵥ y) := by
    have h1 : (∑ w ∈ Wfin, F (y + w) * ZMod.stdAddChar (-(ξ₁ ⬝ᵥ w))) =
        s * ∑ β : Fin n → ZMod p, ZMod.prodDFT F β * ZMod.stdAddChar (β ⬝ᵥ y) *
          ∑ w ∈ Wfin, ZMod.stdAddChar ((β - ξ₁) ⬝ᵥ w) := by
      simp_rw [← ZMod.sum_prodDFT_mul_stdAddChar F (y + _)]
      dsimp only [s]
      simp_rw [Finset.mul_sum]
      simp_rw [Finset.sum_mul]
      simp_rw [mul_assoc]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro β _
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      have hexp : β ⬝ᵥ (y + w) + -(ξ₁ ⬝ᵥ w) = (β ⬝ᵥ y) + ((β - ξ₁) ⬝ᵥ w) := by
        rw [dotProduct_add, sub_dotProduct]
        ring
      rw [← AddChar.map_add_eq_mul, hexp, AddChar.map_add_eq_mul]
    have horth (β : Fin n → ZMod p) :
        (∑ w ∈ Wfin, ZMod.stdAddChar ((β - ξ₁) ⬝ᵥ w)) =
          if β ∈ Kfin then (Nat.card W : ℂ) else 0 := by
      have hmem_iff : β ∈ Kfin ↔ β - ξ₁ ∈ ZMod.dotOrtho W := by
        dsimp only [Kfin]
        rw [Set.Finite.mem_toFinset, mem_leftAddCoset_iff, SetLike.mem_coe, sub_eq_neg_add]
      by_cases hβ : β ∈ Kfin
      · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hβ hn)]
        have hortho := ZMod.mem_dotOrtho_iff.mp (hmem_iff.mp hβ)
        have hsum1 : (∑ w ∈ Wfin, ZMod.stdAddChar ((β - ξ₁) ⬝ᵥ w)) = ∑ _w ∈ Wfin, (1 : ℂ) := by
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          dsimp only [Wfin] at hw
          rw [Set.Finite.mem_toFinset, SetLike.mem_coe] at hw
          rw [hortho w hw, AddChar.map_zero_eq_one]
        rw [hsum1, Finset.sum_const, nsmul_one]
        have hcardW : Wfin.card = Nat.card W := by
          have hf : Wfin = Finset.univ.filter (fun w : Fin n → ZMod p ↦ w ∈ W) := by
            ext w; simp [Wfin]
          rw [hf, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
        rw [hcardW]
      · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hβ)]
        have hnot := mt hmem_iff.mpr hβ
        rw [ZMod.mem_dotOrtho_iff] at hnot
        push Not at hnot
        obtain ⟨w₀, hw₀, hne⟩ := hnot
        have hbij : (∑ w ∈ Wfin, ZMod.stdAddChar ((β - ξ₁) ⬝ᵥ (w + w₀))) =
            ∑ w ∈ Wfin, ZMod.stdAddChar ((β - ξ₁) ⬝ᵥ w) := by
          refine Finset.sum_bij (fun w _ ↦ w + w₀) ?_ (fun _ _ _ _ h ↦ add_right_cancel h) ?_
            (fun _ _ ↦ rfl)
          · intro w hw
            dsimp only [Wfin] at hw ⊢
            rw [Set.Finite.mem_toFinset, SetLike.mem_coe] at hw ⊢
            exact W.add_mem hw hw₀
          · intro w hw
            dsimp only [Wfin] at hw
            rw [Set.Finite.mem_toFinset, SetLike.mem_coe] at hw
            exact ⟨w - w₀, ⟨(Set.Finite.mem_toFinset _).mpr (W.sub_mem hw hw₀),
              sub_add_cancel w w₀⟩⟩
        have hmul : ZMod.stdAddChar ((β - ξ₁) ⬝ᵥ w₀) *
              ∑ w ∈ Wfin, ZMod.stdAddChar ((β - ξ₁) ⬝ᵥ w) =
            ∑ w ∈ Wfin, ZMod.stdAddChar ((β - ξ₁) ⬝ᵥ w) := by
          rw [Finset.mul_sum]
          refine (Finset.sum_congr rfl fun w _ ↦ ?_).trans hbij
          rw [← AddChar.map_add_eq_mul, dotProduct_add, add_comm]
        have hchar_ne : ZMod.stdAddChar ((β - ξ₁) ⬝ᵥ w₀) ≠ 1 := by
          intro heq
          rw [← (ZMod.stdAddChar (N := p)).map_zero_eq_one,
            ZMod.injective_stdAddChar.eq_iff] at heq
          exact hne heq
        have hzero : (ZMod.stdAddChar ((β - ξ₁) ⬝ᵥ w₀) - 1) *
            ∑ w ∈ Wfin, ZMod.stdAddChar ((β - ξ₁) ⬝ᵥ w) = 0 := by
          rw [sub_mul, one_mul, hmul, sub_self]
        exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hchar_ne)
    rw [h1]
    simp_rw [horth, mul_ite, mul_zero]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [← Finset.sum_mul, ← mul_assoc, mul_comm ((Nat.card W : ℂ)⁻¹) s, mul_assoc]
    congr 1
    rw [mul_comm _ (Nat.card W : ℂ), ← mul_assoc, inv_mul_cancel₀ hW_ne, one_mul]
  congr 1
  refine Complex.ofReal_inj.mp ?_
  simp only [Complex.ofReal_sum, Complex.ofReal_pow]
  simp_rw [← Complex.mul_conj', hcoset_eval]
  have hterm (y : Fin n → ZMod p) :
      (s * ∑ β ∈ Kfin, ZMod.prodDFT F β * ZMod.stdAddChar (β ⬝ᵥ y)) *
        starRingEnd ℂ (s * ∑ γ ∈ Kfin, ZMod.prodDFT F γ * ZMod.stdAddChar (γ ⬝ᵥ y)) =
      ∑ β ∈ Kfin, ∑ γ ∈ Kfin,
        (s * s) * (ZMod.prodDFT F β * starRingEnd ℂ (ZMod.prodDFT F γ) *
          ZMod.stdAddChar ((β - γ) ⬝ᵥ y)) := by
    rw [map_mul, Complex.conj_ofReal, map_sum, mul_sum, sum_mul]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro γ _
    rw [map_mul, ← AddChar.inv_apply_eq_conj, ← AddChar.map_neg_eq_inv]
    have hexp : (β ⬝ᵥ y) + -(γ ⬝ᵥ y) = (β - γ) ⬝ᵥ y := by
      rw [sub_dotProduct]
      ring
    calc s * (ZMod.prodDFT F β * ZMod.stdAddChar (β ⬝ᵥ y)) *
          (s * (starRingEnd ℂ (ZMod.prodDFT F γ) * ZMod.stdAddChar (-(γ ⬝ᵥ y))))
        = (s * s) * (ZMod.prodDFT F β * starRingEnd ℂ (ZMod.prodDFT F γ) *
            (ZMod.stdAddChar (β ⬝ᵥ y) * ZMod.stdAddChar (-(γ ⬝ᵥ y)))) := by ring
      _ = (s * s) * (ZMod.prodDFT F β * starRingEnd ℂ (ZMod.prodDFT F γ) *
            ZMod.stdAddChar ((β - γ) ⬝ᵥ y)) := by
          rw [← AddChar.map_add_eq_mul, hexp]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β hβ ↦ ?_
  rw [Finset.sum_comm]
  have hinner (γ : Fin n → ZMod p) :
      (∑ y : Fin n → ZMod p,
        (s * s) * (ZMod.prodDFT F β * starRingEnd ℂ (ZMod.prodDFT F γ) *
          ZMod.stdAddChar ((β - γ) ⬝ᵥ y))) =
      if γ = β then ZMod.prodDFT F β * starRingEnd ℂ (ZMod.prodDFT F γ) else 0 := by
    simp_rw [← Finset.mul_sum]
    rw [ZMod.sum_stdAddChar_dotProduct]
    have hiff : β - γ = 0 ↔ γ = β := by rw [sub_eq_zero, eq_comm]
    by_cases hγ : γ = β
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (hiff.mpr hγ) hn),
        ite_eq_left_iff.mpr (fun hn ↦ absurd hγ hn)]
      calc (s * s) * (ZMod.prodDFT F β * starRingEnd ℂ (ZMod.prodDFT F γ) * (p ^ n : ℂ))
          = (ZMod.prodDFT F β * starRingEnd ℂ (ZMod.prodDFT F γ)) * (s * s * (p ^ n : ℂ)) := by
              ring
        _ = ZMod.prodDFT F β * starRingEnd ℂ (ZMod.prodDFT F γ) := by rw [hs_sq, mul_one]
    · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd (hiff.mp hp) hγ),
        ite_eq_right_iff.mpr (fun hp ↦ absurd hp hγ), mul_zero, mul_zero]
  simp_rw [hinner, Finset.sum_ite_eq', hβ, ite_true]

/-- Globalizing coset-wise quadratic correlation on `y + W` (where `M` is symmetric on `W`) to
a single quadratic phase `φ : (Fin n → ZMod p) → ZMod p` on the ambient space. -/
theorem exists_quadraticPhase_corr_ge_of_coset_expect {p n : ℕ} [Fact (Nat.Prime p)]
    (W : AddSubgroup (Fin n → ZMod p))
    (M : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p))
    (ξ₀ ξ₁ : Fin n → ZMod p) (f : (Fin n → ZMod p) → ℂ) {δ : ℝ}
    (hcoset : δ ≤ ((p : ℝ) ^ n)⁻¹ * ∑ y : Fin n → ZMod p,
      ‖((Nat.card W : ℂ)⁻¹) *
        ∑ w ∈ (Set.toFinite (W : Set (Fin n → ZMod p))).toFinset,
          (f (y + w) * ZMod.stdAddChar (-(((y + w) ⬝ᵥ M (y + w)) + (ξ₀ ⬝ᵥ (y + w))))) *
            ZMod.stdAddChar (-(ξ₁ ⬝ᵥ w))‖) :
    ∃ φ : (Fin n → ZMod p) → ZMod p, IsQuadraticPhase φ ∧
      ((Nat.card W : ℝ) / ((p : ℝ) ^ n)) * δ ≤
        ‖((Fintype.card (Fin n → ZMod p) : ℂ)⁻¹) *
          ∑ x : Fin n → ZMod p, f x * (ZMod.stdAddChar (-φ x) : ℂ)‖ := by
  classical
  let Wfin := (Set.toFinite (W : Set (Fin n → ZMod p))).toFinset
  let Kfin := (Set.toFinite (ZMod.dotOrtho W : Set (Fin n → ZMod p))).toFinset
  have hcard_card : Fintype.card (Fin n → ZMod p) = p ^ n := by
    simp [ZMod.card, Fintype.card_fin]
  have hcardWK : Nat.card W * Nat.card (ZMod.dotOrtho W) = p ^ n :=
    ZMod.card_mul_card_dotOrtho W
  have hKfin_card : Kfin.card = Nat.card (ZMod.dotOrtho W) := by
    have hf : Kfin = Finset.univ.filter (fun a : Fin n → ZMod p ↦ a ∈ ZMod.dotOrtho W) := by
      ext a; simp [Kfin]
    rw [hf, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  let b_of : (Fin n → ZMod p) → (Fin n → ZMod p) := fun y ↦
    transposeLinearMap M y + M y + ξ₀ + ξ₁
  let φ_of : (Fin n → ZMod p) → (Fin n → ZMod p) → (Fin n → ZMod p) → ZMod p := fun y a x ↦
    ((x - y) ⬝ᵥ M (x - y)) + ((b_of y + a) ⬝ᵥ (x - y))
  have havg_a (y : Fin n → ZMod p) :
      ((Nat.card (ZMod.dotOrtho W) : ℂ)⁻¹) * ∑ a ∈ Kfin,
          (((p ^ n : ℂ)⁻¹) * ∑ x : Fin n → ZMod p, f x * ZMod.stdAddChar (-φ_of y a x)) =
        (((Nat.card W : ℝ) / ((p : ℝ) ^ n) : ℝ) : ℂ) *
          ZMod.stdAddChar ((y ⬝ᵥ M y) + (ξ₀ ⬝ᵥ y)) *
          (((Nat.card W : ℂ)⁻¹) * ∑ w ∈ Wfin,
            (f (y + w) * ZMod.stdAddChar (-(((y + w) ⬝ᵥ M (y + w)) + (ξ₀ ⬝ᵥ (y + w))))) *
              ZMod.stdAddChar (-(ξ₁ ⬝ᵥ w))) := by
    have horth (x : Fin n → ZMod p) :
        (∑ a ∈ Kfin, ZMod.stdAddChar (-(a ⬝ᵥ (x - y)))) =
          if x - y ∈ W then (Nat.card (ZMod.dotOrtho W) : ℂ) else 0 := by
      have hW_iff : x - y ∈ W ↔ x - y ∈ ZMod.dotOrtho (ZMod.dotOrtho W) := by
        rw [ZMod.dotOrtho_dotOrtho]
      by_cases hxy : x - y ∈ W
      · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hxy hn)]
        have hortho := ZMod.mem_dotOrtho_iff.mp (hW_iff.mp hxy)
        have hsum1 : (∑ a ∈ Kfin, ZMod.stdAddChar (-(a ⬝ᵥ (x - y)))) = ∑ _a ∈ Kfin, (1 : ℂ) := by
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          dsimp only [Kfin] at ha
          rw [Set.Finite.mem_toFinset, SetLike.mem_coe] at ha
          rw [dotProduct_comm a (x - y), hortho a ha, neg_zero, AddChar.map_zero_eq_one]
        rw [hsum1, Finset.sum_const, nsmul_one, hKfin_card]
      · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hxy)]
        have hnot := mt hW_iff.mpr hxy
        rw [ZMod.mem_dotOrtho_iff] at hnot
        push Not at hnot
        obtain ⟨a₀, ha₀, hne⟩ := hnot
        have hbij : (∑ a ∈ Kfin, ZMod.stdAddChar (-((a + a₀) ⬝ᵥ (x - y)))) =
            ∑ a ∈ Kfin, ZMod.stdAddChar (-(a ⬝ᵥ (x - y))) := by
          refine Finset.sum_bij (fun a _ ↦ a + a₀) ?_ (fun _ _ _ _ h ↦ add_right_cancel h) ?_
            (fun _ _ ↦ rfl)
          · intro a ha
            dsimp only [Kfin] at ha ⊢
            rw [Set.Finite.mem_toFinset, SetLike.mem_coe] at ha ⊢
            exact (ZMod.dotOrtho W).add_mem ha ha₀
          · intro a ha
            dsimp only [Kfin] at ha
            rw [Set.Finite.mem_toFinset, SetLike.mem_coe] at ha
            exact ⟨a - a₀, ⟨(Set.Finite.mem_toFinset _).mpr ((ZMod.dotOrtho W).sub_mem ha ha₀),
              sub_add_cancel a a₀⟩⟩
        have hmul : ZMod.stdAddChar (-(a₀ ⬝ᵥ (x - y))) *
              ∑ a ∈ Kfin, ZMod.stdAddChar (-(a ⬝ᵥ (x - y))) =
            ∑ a ∈ Kfin, ZMod.stdAddChar (-(a ⬝ᵥ (x - y))) := by
          rw [Finset.mul_sum]
          refine (Finset.sum_congr rfl fun a _ ↦ ?_).trans hbij
          rw [← AddChar.map_add_eq_mul, add_dotProduct]
          congr 1
          ring
        have hchar_ne : ZMod.stdAddChar (-(a₀ ⬝ᵥ (x - y))) ≠ 1 := by
          intro heq
          rw [← (ZMod.stdAddChar (N := p)).map_zero_eq_one,
            ZMod.injective_stdAddChar.eq_iff, neg_eq_zero, dotProduct_comm] at heq
          exact hne heq
        have hzero : (ZMod.stdAddChar (-(a₀ ⬝ᵥ (x - y))) - 1) *
            ∑ a ∈ Kfin, ZMod.stdAddChar (-(a ⬝ᵥ (x - y))) = 0 := by
          rw [sub_mul, one_mul, hmul, sub_self]
        exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hchar_ne)
    have hswap : (∑ a ∈ Kfin, ∑ x : Fin n → ZMod p, f x * ZMod.stdAddChar (-φ_of y a x)) =
        ∑ x : Fin n → ZMod p, f x *
          ZMod.stdAddChar (-(((x - y) ⬝ᵥ M (x - y)) + (b_of y ⬝ᵥ (x - y)))) *
          ∑ a ∈ Kfin, ZMod.stdAddChar (-(a ⬝ᵥ (x - y))) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hexp : -φ_of y a x =
          -(((x - y) ⬝ᵥ M (x - y)) + (b_of y ⬝ᵥ (x - y))) + (-(a ⬝ᵥ (x - y))) := by
        dsimp only [φ_of]
        rw [add_dotProduct]
        ring
      rw [hexp, AddChar.map_add_eq_mul, mul_assoc]
    rw [← Finset.mul_sum, hswap]
    simp_rw [horth, mul_ite, mul_zero]
    have hreidx : (∑ x : Fin n → ZMod p,
          if x - y ∈ W then
            f x * ZMod.stdAddChar (-(((x - y) ⬝ᵥ M (x - y)) + (b_of y ⬝ᵥ (x - y)))) *
              (Nat.card (ZMod.dotOrtho W) : ℂ)
          else 0) =
        ∑ w ∈ Wfin,
          f (y + w) * ZMod.stdAddChar (-((w ⬝ᵥ M w) + (b_of y ⬝ᵥ w))) *
            (Nat.card (ZMod.dotOrtho W) : ℂ) := by
      have h1 : (∑ x : Fin n → ZMod p,
            if x - y ∈ W then
              f x * ZMod.stdAddChar (-(((x - y) ⬝ᵥ M (x - y)) + (b_of y ⬝ᵥ (x - y)))) *
                (Nat.card (ZMod.dotOrtho W) : ℂ)
            else 0) =
          ∑ w : Fin n → ZMod p,
            if w ∈ W then
              f (y + w) * ZMod.stdAddChar (-((w ⬝ᵥ M w) + (b_of y ⬝ᵥ w))) *
                (Nat.card (ZMod.dotOrtho W) : ℂ)
            else 0 := by
        refine Fintype.sum_equiv (Equiv.subRight y) _ _ fun x ↦ ?_
        simp
      rw [h1, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext w
      dsimp only [Wfin]
      simp
    rw [hreidx, ← Finset.sum_mul]
    have hterm_w (w : Fin n → ZMod p) :
        f (y + w) * ZMod.stdAddChar (-((w ⬝ᵥ M w) + (b_of y ⬝ᵥ w))) =
          ZMod.stdAddChar ((y ⬝ᵥ M y) + (ξ₀ ⬝ᵥ y)) *
            ((f (y + w) * ZMod.stdAddChar (-(((y + w) ⬝ᵥ M (y + w)) + (ξ₀ ⬝ᵥ (y + w))))) *
              ZMod.stdAddChar (-(ξ₁ ⬝ᵥ w))) := by
      have hexp : -((w ⬝ᵥ M w) + (b_of y ⬝ᵥ w)) =
          ((y ⬝ᵥ M y) + (ξ₀ ⬝ᵥ y)) +
            (-(((y + w) ⬝ᵥ M (y + w)) + (ξ₀ ⬝ᵥ (y + w)))) + (-(ξ₁ ⬝ᵥ w)) := by
        have hquad : (y + w) ⬝ᵥ M (y + w) =
            (y ⬝ᵥ M y) + (y ⬝ᵥ M w) + (w ⬝ᵥ M y) + (w ⬝ᵥ M w) := by
          rw [map_add, add_dotProduct, dotProduct_add, dotProduct_add]
          ring
        have hb : b_of y ⬝ᵥ w =
            (transposeLinearMap M y ⬝ᵥ w) + (M y ⬝ᵥ w) + (ξ₀ ⬝ᵥ w) + (ξ₁ ⬝ᵥ w) := by
          simp only [b_of, add_dotProduct]
        rw [hquad, hb, dotProduct_comm (transposeLinearMap M y) w,
          dotProduct_transposeLinearMap M w y, dotProduct_comm (M y) w, dotProduct_add ξ₀ y w]
        ring
      rw [hexp, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
      ring
    simp_rw [hterm_w, ← Finset.mul_sum]
    have hW_ne : (Nat.card W : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hK_ne : (Nat.card (ZMod.dotOrtho W) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hp_ne : (p : ℂ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (NeZero.ne p))
    have hcardWK_C : (Nat.card W : ℂ) * (Nat.card (ZMod.dotOrtho W) : ℂ) = (p : ℂ) ^ n := by
      exact_mod_cast hcardWK
    rw [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_pow, Complex.ofReal_natCast,
      ← hcardWK_C]
    field_simp [hW_ne, hK_ne, hp_ne]
  have hnorm_y (y : Fin n → ZMod p) :
      ((Nat.card W : ℝ) / ((p : ℝ) ^ n)) *
        ‖((Nat.card W : ℂ)⁻¹) * ∑ w ∈ Wfin,
          (f (y + w) * ZMod.stdAddChar (-(((y + w) ⬝ᵥ M (y + w)) + (ξ₀ ⬝ᵥ (y + w))))) *
            ZMod.stdAddChar (-(ξ₁ ⬝ᵥ w))‖ ≤
      ((Nat.card (ZMod.dotOrtho W) : ℝ)⁻¹) * ∑ a ∈ Kfin,
        ‖((p ^ n : ℂ)⁻¹) * ∑ x : Fin n → ZMod p, f x * ZMod.stdAddChar (-φ_of y a x)‖ := by
    have hdiv_nonneg : 0 ≤ (Nat.card W : ℝ) / ((p : ℝ) ^ n) := by positivity
    have hrhs : ‖((Nat.card (ZMod.dotOrtho W) : ℂ)⁻¹) * ∑ a ∈ Kfin,
          (((p ^ n : ℂ)⁻¹) * ∑ x : Fin n → ZMod p, f x * ZMod.stdAddChar (-φ_of y a x))‖ =
        ((Nat.card W : ℝ) / ((p : ℝ) ^ n)) *
          ‖((Nat.card W : ℂ)⁻¹) * ∑ w ∈ Wfin,
            (f (y + w) * ZMod.stdAddChar (-(((y + w) ⬝ᵥ M (y + w)) + (ξ₀ ⬝ᵥ (y + w))))) *
              ZMod.stdAddChar (-(ξ₁ ⬝ᵥ w))‖ := by
      rw [havg_a y, norm_mul, norm_mul, Complex.norm_of_nonneg hdiv_nonneg,
        AddChar.norm_apply, mul_one]
    rw [← hrhs, norm_mul, norm_inv, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (norm_sum_le Kfin _) (by positivity)
  have havg_ya : ((Nat.card W : ℝ) / ((p : ℝ) ^ n)) * δ ≤
      (((p : ℝ) ^ n)⁻¹ * ((Nat.card (ZMod.dotOrtho W) : ℝ)⁻¹)) *
        ∑ q ∈ (Finset.univ : Finset (Fin n → ZMod p)) ×ˢ Kfin,
          ‖((p ^ n : ℂ)⁻¹) * ∑ x : Fin n → ZMod p, f x * ZMod.stdAddChar (-φ_of q.1 q.2 x)‖ := by
    calc ((Nat.card W : ℝ) / ((p : ℝ) ^ n)) * δ
        ≤ ((Nat.card W : ℝ) / ((p : ℝ) ^ n)) * (((p : ℝ) ^ n)⁻¹ * ∑ y : Fin n → ZMod p,
            ‖((Nat.card W : ℂ)⁻¹) * ∑ w ∈ Wfin,
              (f (y + w) * ZMod.stdAddChar (-(((y + w) ⬝ᵥ M (y + w)) + (ξ₀ ⬝ᵥ (y + w))))) *
                ZMod.stdAddChar (-(ξ₁ ⬝ᵥ w))‖) :=
          mul_le_mul_of_nonneg_left hcoset (by positivity)
      _ = ((p : ℝ) ^ n)⁻¹ * ∑ y : Fin n → ZMod p,
            ((Nat.card W : ℝ) / ((p : ℝ) ^ n)) *
              ‖((Nat.card W : ℂ)⁻¹) * ∑ w ∈ Wfin,
                (f (y + w) * ZMod.stdAddChar (-(((y + w) ⬝ᵥ M (y + w)) + (ξ₀ ⬝ᵥ (y + w))))) *
                  ZMod.stdAddChar (-(ξ₁ ⬝ᵥ w))‖ := by
          conv_lhs => rw [Finset.mul_sum, Finset.mul_sum]
          conv_rhs => rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun (y : Fin n → ZMod p) _ ↦ by ring
      _ ≤ ((p : ℝ) ^ n)⁻¹ * ∑ y : Fin n → ZMod p,
            ((Nat.card (ZMod.dotOrtho W) : ℝ)⁻¹) * ∑ a ∈ Kfin,
              ‖((p ^ n : ℂ)⁻¹) * ∑ x : Fin n → ZMod p, f x * ZMod.stdAddChar (-φ_of y a x)‖ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦ hnorm_y y) (by positivity)
      _ = (((p : ℝ) ^ n)⁻¹ * ((Nat.card (ZMod.dotOrtho W) : ℝ)⁻¹)) *
            ∑ q ∈ (Finset.univ : Finset (Fin n → ZMod p)) ×ˢ Kfin,
              ‖((p ^ n : ℂ)⁻¹) * ∑ x : Fin n → ZMod p,
                f x * ZMod.stdAddChar (-φ_of q.1 q.2 x)‖ := by
          rw [Finset.sum_product, ← Finset.mul_sum, ← mul_assoc]
  let S : Finset ((Fin n → ZMod p) × (Fin n → ZMod p)) :=
    (Finset.univ : Finset (Fin n → ZMod p)) ×ˢ Kfin
  have hS_ne : S.Nonempty :=
    ⟨(0, 0), Finset.mem_product.mpr ⟨Finset.mem_univ 0,
      (Set.Finite.mem_toFinset _).mpr (ZMod.dotOrtho W).zero_mem⟩⟩
  have hS_card : (S.card : ℝ) = ((p : ℝ) ^ n) * (Nat.card (ZMod.dotOrtho W) : ℝ) := by
    simp [S, Finset.card_product, Finset.card_univ, ZMod.card, Fintype.card_fin, hKfin_card]
  have hsum_le : ∑ _q ∈ S, ((Nat.card W : ℝ) / ((p : ℝ) ^ n)) * δ ≤
      ∑ q ∈ S, ‖((p ^ n : ℂ)⁻¹) * ∑ x : Fin n → ZMod p,
        f x * ZMod.stdAddChar (-φ_of q.1 q.2 x)‖ := by
    rw [Finset.sum_const, nsmul_eq_mul, hS_card]
    have hp_pos : (0 : ℝ) < (p : ℝ) ^ n :=
      pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))) n
    have hK_pos : (0 : ℝ) < (Nat.card (ZMod.dotOrtho W) : ℝ) := Nat.cast_pos.mpr Nat.card_pos
    have hmul := mul_le_mul_of_nonneg_left havg_ya (mul_nonneg hp_pos.le hK_pos.le)
    have hcancel : ((p : ℝ) ^ n) * (Nat.card (ZMod.dotOrtho W) : ℝ) *
        ((((p : ℝ) ^ n)⁻¹ * ((Nat.card (ZMod.dotOrtho W) : ℝ)⁻¹)) *
          ∑ q ∈ S, ‖((p ^ n : ℂ)⁻¹) * ∑ x : Fin n → ZMod p,
            f x * ZMod.stdAddChar (-φ_of q.1 q.2 x)‖) =
        ∑ q ∈ S, ‖((p ^ n : ℂ)⁻¹) * ∑ x : Fin n → ZMod p,
          f x * ZMod.stdAddChar (-φ_of q.1 q.2 x)‖ := by
      field_simp [hp_pos.ne', hK_pos.ne']
    exact hmul.trans_eq hcancel
  obtain ⟨⟨y₀, a₀⟩, _, hbest⟩ := Finset.exists_le_of_sum_le hS_ne hsum_le
  have hq : IsQuadraticPhase (fun x ↦ ((x - y₀) ⬝ᵥ M (x - y₀)) +
      ((b_of y₀ + a₀) ⬝ᵥ (x - y₀)) + 0) :=
    isQuadraticPhase_of_shifted_linearMap M y₀ (b_of y₀ + a₀) 0
  refine ⟨φ_of y₀ a₀, ?_, ?_⟩
  · simpa [φ_of] using hq
  · rw [hcard_card]
    simpa only [Nat.cast_pow] using hbest

/-- Globalizing single-coset quadratic correlation on `y₀ + W` to a single quadratic phase
`φ : (Fin n → ZMod p) → ZMod p` on the ambient space. -/
theorem exists_quadraticPhase_corr_ge_of_coset {p n : ℕ} [Fact (Nat.Prime p)]
    (W : AddSubgroup (Fin n → ZMod p))
    (M : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p))
    (y₀ ξ₀ ξ₁ : Fin n → ZMod p) (f : (Fin n → ZMod p) → ℂ) {δ : ℝ}
    (hcoset : δ ≤
      ‖((Nat.card W : ℂ)⁻¹) *
        ∑ w ∈ (Set.toFinite (W : Set (Fin n → ZMod p))).toFinset,
          (f (y₀ + w) * ZMod.stdAddChar (-(((y₀ + w) ⬝ᵥ M (y₀ + w)) + (ξ₀ ⬝ᵥ (y₀ + w))))) *
            ZMod.stdAddChar (-(ξ₁ ⬝ᵥ w))‖) :
    ∃ φ : (Fin n → ZMod p) → ZMod p, IsQuadraticPhase φ ∧
      ((Nat.card W : ℝ) / ((p : ℝ) ^ n)) * δ ≤
        ‖((Fintype.card (Fin n → ZMod p) : ℂ)⁻¹) *
          ∑ x : Fin n → ZMod p, f x * (ZMod.stdAddChar (-φ x) : ℂ)‖ := by
  classical
  let Wfin := (Set.toFinite (W : Set (Fin n → ZMod p))).toFinset
  let Kfin := (Set.toFinite (ZMod.dotOrtho W : Set (Fin n → ZMod p))).toFinset
  have hcard_card : Fintype.card (Fin n → ZMod p) = p ^ n := by
    simp [ZMod.card, Fintype.card_fin]
  have hcardWK : Nat.card W * Nat.card (ZMod.dotOrtho W) = p ^ n :=
    ZMod.card_mul_card_dotOrtho W
  have hKfin_card : Kfin.card = Nat.card (ZMod.dotOrtho W) := by
    have hf : Kfin = Finset.univ.filter (fun a : Fin n → ZMod p ↦ a ∈ ZMod.dotOrtho W) := by
      ext a; simp [Kfin]
    rw [hf, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  let b_of : Fin n → ZMod p := transposeLinearMap M y₀ + M y₀ + ξ₀ + ξ₁
  let φ_of : (Fin n → ZMod p) → (Fin n → ZMod p) → ZMod p := fun a x ↦
    ((x - y₀) ⬝ᵥ M (x - y₀)) + ((b_of + a) ⬝ᵥ (x - y₀))
  have havg_a :
      ((Nat.card (ZMod.dotOrtho W) : ℂ)⁻¹) * ∑ a ∈ Kfin,
          (((p ^ n : ℂ)⁻¹) * ∑ x : Fin n → ZMod p, f x * ZMod.stdAddChar (-φ_of a x)) =
        (((Nat.card W : ℝ) / ((p : ℝ) ^ n) : ℝ) : ℂ) *
          ZMod.stdAddChar ((y₀ ⬝ᵥ M y₀) + (ξ₀ ⬝ᵥ y₀)) *
          (((Nat.card W : ℂ)⁻¹) * ∑ w ∈ Wfin,
            (f (y₀ + w) * ZMod.stdAddChar (-(((y₀ + w) ⬝ᵥ M (y₀ + w)) + (ξ₀ ⬝ᵥ (y₀ + w))))) *
              ZMod.stdAddChar (-(ξ₁ ⬝ᵥ w))) := by
    have horth (x : Fin n → ZMod p) :
        (∑ a ∈ Kfin, ZMod.stdAddChar (-(a ⬝ᵥ (x - y₀)))) =
          if x - y₀ ∈ W then (Nat.card (ZMod.dotOrtho W) : ℂ) else 0 := by
      have hW_iff : x - y₀ ∈ W ↔ x - y₀ ∈ ZMod.dotOrtho (ZMod.dotOrtho W) := by
        rw [ZMod.dotOrtho_dotOrtho]
      by_cases hxy : x - y₀ ∈ W
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hxy h)]
        have hortho := ZMod.mem_dotOrtho_iff.mp (hW_iff.mp hxy)
        have hsum1 : (∑ a ∈ Kfin, ZMod.stdAddChar (-(a ⬝ᵥ (x - y₀)))) =
            ∑ _a ∈ Kfin, (1 : ℂ) := by
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          dsimp only [Kfin] at ha
          rw [Set.Finite.mem_toFinset, SetLike.mem_coe] at ha
          rw [dotProduct_comm a (x - y₀), hortho a ha, neg_zero, AddChar.map_zero_eq_one]
        rw [hsum1, Finset.sum_const, nsmul_one, hKfin_card]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxy)]
        have hnot := mt hW_iff.mpr hxy
        rw [ZMod.mem_dotOrtho_iff] at hnot
        push Not at hnot
        obtain ⟨a₀, ha₀, hne⟩ := hnot
        have hbij : (∑ a ∈ Kfin, ZMod.stdAddChar (-((a + a₀) ⬝ᵥ (x - y₀)))) =
            ∑ a ∈ Kfin, ZMod.stdAddChar (-(a ⬝ᵥ (x - y₀))) := by
          refine Finset.sum_bij (fun a _ ↦ a + a₀) ?_ (fun _ _ _ _ h ↦ add_right_cancel h) ?_
            (fun _ _ ↦ rfl)
          · intro a ha
            dsimp only [Kfin] at ha ⊢
            rw [Set.Finite.mem_toFinset, SetLike.mem_coe] at ha ⊢
            exact (ZMod.dotOrtho W).add_mem ha ha₀
          · intro a ha
            dsimp only [Kfin] at ha
            rw [Set.Finite.mem_toFinset, SetLike.mem_coe] at ha
            exact ⟨a - a₀, ⟨(Set.Finite.mem_toFinset _).mpr ((ZMod.dotOrtho W).sub_mem ha ha₀),
              sub_add_cancel a a₀⟩⟩
        have hmul : ZMod.stdAddChar (-(a₀ ⬝ᵥ (x - y₀))) *
              ∑ a ∈ Kfin, ZMod.stdAddChar (-(a ⬝ᵥ (x - y₀))) =
            ∑ a ∈ Kfin, ZMod.stdAddChar (-(a ⬝ᵥ (x - y₀))) := by
          rw [Finset.mul_sum]
          refine (Finset.sum_congr rfl fun a _ ↦ ?_).trans hbij
          rw [← AddChar.map_add_eq_mul, add_dotProduct]
          congr 1
          ring
        have hchar_ne : ZMod.stdAddChar (-(a₀ ⬝ᵥ (x - y₀))) ≠ 1 := by
          intro heq
          rw [← (ZMod.stdAddChar (N := p)).map_zero_eq_one,
            ZMod.injective_stdAddChar.eq_iff, neg_eq_zero, dotProduct_comm] at heq
          exact hne heq
        have hzero : (ZMod.stdAddChar (-(a₀ ⬝ᵥ (x - y₀))) - 1) *
            ∑ a ∈ Kfin, ZMod.stdAddChar (-(a ⬝ᵥ (x - y₀))) = 0 := by
          rw [sub_mul, one_mul, hmul, sub_self]
        exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hchar_ne)
    have hswap : (∑ a ∈ Kfin, ∑ x : Fin n → ZMod p, f x * ZMod.stdAddChar (-φ_of a x)) =
        ∑ x : Fin n → ZMod p, f x *
          ZMod.stdAddChar (-(((x - y₀) ⬝ᵥ M (x - y₀)) + (b_of ⬝ᵥ (x - y₀)))) *
          ∑ a ∈ Kfin, ZMod.stdAddChar (-(a ⬝ᵥ (x - y₀))) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hexp : -φ_of a x =
          -(((x - y₀) ⬝ᵥ M (x - y₀)) + (b_of ⬝ᵥ (x - y₀))) + (-(a ⬝ᵥ (x - y₀))) := by
        dsimp only [φ_of]
        rw [add_dotProduct]
        ring
      rw [hexp, AddChar.map_add_eq_mul, mul_assoc]
    rw [← Finset.mul_sum, hswap]
    simp_rw [horth, mul_ite, mul_zero]
    have hreidx : (∑ x : Fin n → ZMod p,
          if x - y₀ ∈ W then
            f x * ZMod.stdAddChar (-(((x - y₀) ⬝ᵥ M (x - y₀)) + (b_of ⬝ᵥ (x - y₀)))) *
              (Nat.card (ZMod.dotOrtho W) : ℂ)
          else 0) =
        ∑ w ∈ Wfin,
          f (y₀ + w) * ZMod.stdAddChar (-((w ⬝ᵥ M w) + (b_of ⬝ᵥ w))) *
            (Nat.card (ZMod.dotOrtho W) : ℂ) := by
      have h1 : (∑ x : Fin n → ZMod p,
            if x - y₀ ∈ W then
              f x * ZMod.stdAddChar (-(((x - y₀) ⬝ᵥ M (x - y₀)) + (b_of ⬝ᵥ (x - y₀)))) *
                (Nat.card (ZMod.dotOrtho W) : ℂ)
            else 0) =
          ∑ w : Fin n → ZMod p,
            if w ∈ W then
              f (y₀ + w) * ZMod.stdAddChar (-((w ⬝ᵥ M w) + (b_of ⬝ᵥ w))) *
                (Nat.card (ZMod.dotOrtho W) : ℂ)
            else 0 := by
        refine Fintype.sum_equiv (Equiv.subRight y₀) _ _ fun x ↦ ?_
        simp
      rw [h1, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext w
      dsimp only [Wfin]
      simp
    rw [hreidx, ← Finset.sum_mul]
    have hterm_w (w : Fin n → ZMod p) :
        f (y₀ + w) * ZMod.stdAddChar (-((w ⬝ᵥ M w) + (b_of ⬝ᵥ w))) =
          ZMod.stdAddChar ((y₀ ⬝ᵥ M y₀) + (ξ₀ ⬝ᵥ y₀)) *
            ((f (y₀ + w) * ZMod.stdAddChar (-(((y₀ + w) ⬝ᵥ M (y₀ + w)) + (ξ₀ ⬝ᵥ (y₀ + w))))) *
              ZMod.stdAddChar (-(ξ₁ ⬝ᵥ w))) := by
      have hexp : -((w ⬝ᵥ M w) + (b_of ⬝ᵥ w)) =
          ((y₀ ⬝ᵥ M y₀) + (ξ₀ ⬝ᵥ y₀)) +
            (-(((y₀ + w) ⬝ᵥ M (y₀ + w)) + (ξ₀ ⬝ᵥ (y₀ + w)))) + (-(ξ₁ ⬝ᵥ w)) := by
        have hquad : (y₀ + w) ⬝ᵥ M (y₀ + w) =
            (y₀ ⬝ᵥ M y₀) + (y₀ ⬝ᵥ M w) + (w ⬝ᵥ M y₀) + (w ⬝ᵥ M w) := by
          rw [map_add, add_dotProduct, dotProduct_add, dotProduct_add]
          ring
        have hb : b_of ⬝ᵥ w =
            (transposeLinearMap M y₀ ⬝ᵥ w) + (M y₀ ⬝ᵥ w) + (ξ₀ ⬝ᵥ w) + (ξ₁ ⬝ᵥ w) := by
          simp only [b_of, add_dotProduct]
        rw [hquad, hb, dotProduct_comm (transposeLinearMap M y₀) w,
          dotProduct_transposeLinearMap M w y₀, dotProduct_comm (M y₀) w, dotProduct_add ξ₀ y₀ w]
        ring
      rw [hexp, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
      ring
    simp_rw [hterm_w, ← Finset.mul_sum]
    have hW_ne : (Nat.card W : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hK_ne : (Nat.card (ZMod.dotOrtho W) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hp_ne : (p : ℂ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (NeZero.ne p))
    have hcardWK_C : (Nat.card W : ℂ) * (Nat.card (ZMod.dotOrtho W) : ℂ) = (p : ℂ) ^ n := by
      exact_mod_cast hcardWK
    rw [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_pow, Complex.ofReal_natCast,
      ← hcardWK_C]
    field_simp [hW_ne, hK_ne, hp_ne]
  have hKfin_ne : Kfin.Nonempty := ⟨0, (Set.Finite.mem_toFinset _).mpr (ZMod.dotOrtho W).zero_mem⟩
  have hsum_le : ∑ _a ∈ Kfin, ((Nat.card W : ℝ) / ((p : ℝ) ^ n)) * δ ≤
      ∑ a ∈ Kfin, ‖((p ^ n : ℂ)⁻¹) * ∑ x : Fin n → ZMod p, f x * ZMod.stdAddChar (-φ_of a x)‖ := by
    rw [Finset.sum_const, nsmul_eq_mul, hKfin_card]
    have hdiv_nonneg : 0 ≤ (Nat.card W : ℝ) / ((p : ℝ) ^ n) := by positivity
    have hK_pos : (0 : ℝ) < (Nat.card (ZMod.dotOrtho W) : ℝ) := Nat.cast_pos.mpr Nat.card_pos
    have h1 : ((Nat.card (ZMod.dotOrtho W) : ℝ)) * (((Nat.card W : ℝ) / ((p : ℝ) ^ n)) * δ) ≤
        ((Nat.card (ZMod.dotOrtho W) : ℝ)) *
          (((Nat.card (ZMod.dotOrtho W) : ℝ)⁻¹) * ∑ a ∈ Kfin,
            ‖((p ^ n : ℂ)⁻¹) * ∑ x : Fin n → ZMod p, f x * ZMod.stdAddChar (-φ_of a x)‖) := by
      refine mul_le_mul_of_nonneg_left ?_ hK_pos.le
      refine (mul_le_mul_of_nonneg_left hcoset hdiv_nonneg).trans ?_
      have hrhs : ‖((Nat.card (ZMod.dotOrtho W) : ℂ)⁻¹) * ∑ a ∈ Kfin,
            (((p ^ n : ℂ)⁻¹) * ∑ x : Fin n → ZMod p, f x * ZMod.stdAddChar (-φ_of a x))‖ =
          ((Nat.card W : ℝ) / ((p : ℝ) ^ n)) *
            ‖((Nat.card W : ℂ)⁻¹) * ∑ w ∈ Wfin,
              (f (y₀ + w) * ZMod.stdAddChar (-(((y₀ + w) ⬝ᵥ M (y₀ + w)) + (ξ₀ ⬝ᵥ (y₀ + w))))) *
                ZMod.stdAddChar (-(ξ₁ ⬝ᵥ w))‖ := by
        rw [havg_a, norm_mul, norm_mul, Complex.norm_of_nonneg hdiv_nonneg,
          AddChar.norm_apply, mul_one]
      rw [← hrhs, norm_mul, norm_inv, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (norm_sum_le Kfin _) (by positivity)
    refine h1.trans_eq ?_
    field_simp [hK_pos.ne']
  obtain ⟨a₀, _, hbest⟩ := Finset.exists_le_of_sum_le hKfin_ne hsum_le
  have hq : IsQuadraticPhase (fun x ↦ ((x - y₀) ⬝ᵥ M (x - y₀)) +
      ((b_of + a₀) ⬝ᵥ (x - y₀)) + 0) :=
    isQuadraticPhase_of_shifted_linearMap M y₀ (b_of + a₀) 0
  refine ⟨φ_of a₀, ?_, ?_⟩
  · simpa [φ_of] using hq
  · rw [hcard_card]
    simpa only [Nat.cast_pow] using hbest

end QuadraticSymmetryFourier

end Papers.arxiv_2404_02244

end
