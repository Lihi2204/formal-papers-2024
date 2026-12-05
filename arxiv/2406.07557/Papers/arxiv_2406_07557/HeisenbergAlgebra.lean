module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kaygorodov, Yury Volkov,
   "Degenerations of noncommutative Heisenberg algebras", arXiv:2406.07557,
   https://arxiv.org/abs/2406.07557, DOI: https://doi.org/10.1080/00927872.2023.2202752. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2406_07557/README.md.
-/

public import PaperLib.Algebra.AlgebraVariety.Basic
public import PaperLib.Algebra.AlgebraVariety.BorelOrbit
public import PaperLib.Algebra.AlgebraVariety.Degeneration
public import PaperLib.Algebra.AlgebraVariety.DerivationBound
public import PaperLib.Algebra.AlgebraVariety.Multilinear
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Noncommutative Heisenberg Algebras and Matrix Congruence Correspondence

This module formalizes the definition of noncommutative Heisenberg algebras, their basic
identities (associativity, Leibniz identity, and Lie Jacobi identity in the anticommutative
case), and the canonical correspondence between $(n + 1)$-dimensional noncommutative Heisenberg
algebras and $n \times n$ matrices up to congruence and Zariski orbit closure from Ivan
Kaygorodov and Yury Volkov, *Degenerations of noncommutative Heisenberg algebras*, Communications
in Algebra (2023) (`arXiv:2406.07557v1`).

## Main declarations

* `Papers.arxiv_2406_07557.algSquareSubmodule`,
  `Papers.arxiv_2406_07557.IsNoncommHeisenberg`: the derived square $\mathfrak{H}^2$ and the
  defining conditions $\dim_K \mathfrak{H}^2 \le 1$ and $\mathfrak{H}^2\mathfrak{H} +
  \mathfrak{H}\mathfrak{H}^2 = 0$.
* `Papers.arxiv_2406_07557.IsNoncommHeisenberg.associative`,
  `Papers.arxiv_2406_07557.IsNoncommHeisenberg.leibniz`,
  `Papers.arxiv_2406_07557.IsNoncommHeisenberg.jacobi`,
  `Papers.arxiv_2406_07557.IsNoncommHeisenberg.toLieRing`: structural identities and Lie
  algebra structure of noncommutative Heisenberg algebras.
* `Papers.arxiv_2406_07557.heisenbergStructOfMatrix`,
  `Papers.arxiv_2406_07557.isNoncommHeisenberg_heisenbergStructOfMatrix`,
  `Papers.arxiv_2406_07557.exists_isomorphic_heisenbergStructOfMatrix`,
  `Papers.arxiv_2406_07557.isomorphic_heisenbergStructOfMatrix_iff`,
  `Papers.arxiv_2406_07557.degeneratesTo_heisenbergStructOfMatrix_iff`: the canonical matrix
  realization of $(n + 1)$-dimensional noncommutative Heisenberg algebras and its isomorphism and
  degeneration equivalences with matrix congruence over algebraically closed fields.
* `Papers.arxiv_2406_07557.matrixDerivMap`,
  `Papers.arxiv_2406_07557.finrank_derivationLieAlgebra_heisenbergStructOfMatrix`,
  `Papers.arxiv_2406_07557.finrank_twistedCenter_heisenbergStructOfMatrix`: exact dimension
  formulas for derivation algebras and $\xi$-twisted centers of matrix Heisenberg algebras.

## Source correspondence

* `main.tex`, lines 134–143 (associative, Leibniz, and Lie
  properties) and lines 250–262 (Definition of noncommutative Heisenberg algebras and matrix
  congruence correspondence).
-/

@[expose] public section

namespace Papers.arxiv_2406_07557

open AlgebraVariety
open scoped Matrix

/-! ### Definition and Structural Identities of Noncommutative Heisenberg Algebras -/

section Definition

variable {K : Type*} [Field K] {n : ℕ}

/-- The derived square $\mathfrak{H}^2 = \mathrm{span}_K \{x y \mid x, y \in \mathfrak{H}\}$ of
an $n$-dimensional algebra $A(c)$. -/
def algSquareSubmodule (c : AlgStruct K n) : Submodule K c.Alg :=
  Submodule.span K {z : c.Alg | ∃ x y : c.Alg, x * y = z}

/-- An $n$-dimensional algebra $\mathfrak{H} = A(c)$ is a *noncommutative Heisenberg algebra* if
$\dim_K \mathfrak{H}^2 \le 1$ and $\mathfrak{H}^2 \mathfrak{H} + \mathfrak{H} \mathfrak{H}^2 = 0$
(equivalently $(xy)z = 0$ and $x(yz) = 0$ for all $x, y, z \in \mathfrak{H}$). -/
def IsNoncommHeisenberg (c : AlgStruct K n) : Prop :=
  Module.finrank K (algSquareSubmodule c) ≤ 1 ∧
    ∀ x y z : c.Alg, (x * y) * z = 0 ∧ x * (y * z) = 0

lemma isNoncommHeisenberg_def (c : AlgStruct K n) :
    IsNoncommHeisenberg c =
      (Module.finrank K (algSquareSubmodule c) ≤ 1 ∧
        ∀ x y z : c.Alg, (x * y) * z = 0 ∧ x * (y * z) = 0) := rfl

@[simp, grind =] lemma isNoncommHeisenberg_iff (c : AlgStruct K n) :
    IsNoncommHeisenberg c ↔
      Module.finrank K (algSquareSubmodule c) ≤ 1 ∧
        ∀ x y z : c.Alg, (x * y) * z = 0 ∧ x * (y * z) = 0 := Iff.rfl

/-- Every noncommutative Heisenberg algebra is associative. -/
theorem IsNoncommHeisenberg.associative {c : AlgStruct K n} (hc : IsNoncommHeisenberg c)
    (x y z : c.Alg) : (x * y) * z = x * (y * z) := by
  rw [(hc.2 x y z).1, (hc.2 x y z).2]

/-- Every noncommutative Heisenberg algebra satisfies the right Leibniz identity
$(xy)z = x(yz) + (xz)y$. -/
theorem IsNoncommHeisenberg.leibniz {c : AlgStruct K n} (hc : IsNoncommHeisenberg c)
    (x y z : c.Alg) : (x * y) * z = x * (y * z) + (x * z) * y := by
  rw [(hc.2 x y z).1, (hc.2 x y z).2, (hc.2 x z y).1, add_zero]

/-- Every noncommutative Heisenberg algebra satisfies the Jacobi identity
$(xy)z + (yz)x + (zx)y = 0$. -/
theorem IsNoncommHeisenberg.jacobi {c : AlgStruct K n} (hc : IsNoncommHeisenberg c)
    (x y z : c.Alg) : (x * y) * z + (y * z) * x + (z * x) * y = 0 := by
  rw [(hc.2 x y z).1, (hc.2 y z x).1, (hc.2 z x y).1, add_zero, add_zero]

/-- Every anticommutative ($x x = 0$) noncommutative Heisenberg algebra forms a `LieRing` under
its multiplication `⁅x, y⁆ = x * y`. -/
@[instance_reducible] def IsNoncommHeisenberg.toLieRing {c : AlgStruct K n}
    (hc : IsNoncommHeisenberg c) (hanti : ∀ x : c.Alg, x * x = 0) : LieRing c.Alg where
  bracket x y := x * y
  add_lie x y z := add_mul x y z
  lie_add x y z := mul_add x y z
  lie_self := hanti
  leibniz_lie x y z := by
    change x * (y * z) = (x * y) * z + y * (x * z)
    rw [(hc.2 x y z).2, (hc.2 x y z).1, (hc.2 y x z).2, add_zero]

/-- The zero algebra on $K^n$ is a noncommutative Heisenberg algebra. -/
theorem isNoncommHeisenberg_zero : IsNoncommHeisenberg (0 : AlgStruct K n) := by
  refine ⟨?_, fun x y z ↦ ?_⟩
  · have hbot : algSquareSubmodule (0 : AlgStruct K n) = ⊥ := by
      rw [algSquareSubmodule, Submodule.span_eq_bot]
      rintro z ⟨x, y, rfl⟩
      ext k
      change ∑ i, ∑ j, x.val i * y.val j * (0 : AlgStruct K n) (i, j, k) = 0
      simp
    rw [hbot, finrank_bot]
    exact Nat.zero_le 1
  · have hmul : ∀ a b : (0 : AlgStruct K n).Alg, a * b = 0 := fun a b ↦ by
      ext k
      change ∑ i, ∑ j, a.val i * b.val j * (0 : AlgStruct K n) (i, j, k) = 0
      simp
    simp [hmul]

end Definition

/-! ### Canonical Matrix Realization of $(n + 1)$-Dimensional Heisenberg Algebras -/

section MatrixEmbedding

/-- The $(n + 1)$-dimensional structure constant tensor attached to an $n \times n$ matrix $M$,
with multiplication table $e_i e_j = M_{i,j} e_{n+1}$ for $1 \le i, j \le n$ and zero whenever
$e_{n+1}$ appears as a factor. -/
def heisenbergStructOfMatrix {R : Type*} [Zero R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) : AlgStruct R (n + 1) :=
  fun p ↦
    if h1 : p.1.1 < n then
      if h2 : p.2.1.1 < n then
        if p.2.2 = Fin.last n then M ⟨p.1.1, h1⟩ ⟨p.2.1.1, h2⟩ else 0
      else 0
    else 0

@[simp, grind =] theorem heisenbergStructOfMatrix_castSucc_castSucc_last
    {R : Type*} [Zero R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    heisenbergStructOfMatrix M (i.castSucc, j.castSucc, Fin.last n) = M i j := by
  simp [heisenbergStructOfMatrix, i.isLt, j.isLt]

@[simp, grind =] theorem heisenbergStructOfMatrix_last_left
    {R : Type*} [Zero R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (j k : Fin (n + 1)) :
    heisenbergStructOfMatrix M (Fin.last n, j, k) = 0 := by
  simp [heisenbergStructOfMatrix]

@[simp, grind =] theorem heisenbergStructOfMatrix_last_right
    {R : Type*} [Zero R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (i k : Fin (n + 1)) :
    heisenbergStructOfMatrix M (i, Fin.last n, k) = 0 := by
  simp [heisenbergStructOfMatrix]

@[simp, grind =] theorem heisenbergStructOfMatrix_of_ne_last
    {R : Type*} [Zero R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R)
    (i j : Fin (n + 1)) {k : Fin (n + 1)} (hk : k ≠ Fin.last n) :
    heisenbergStructOfMatrix M (i, j, k) = 0 := by
  simp [heisenbergStructOfMatrix, hk]

@[simp, grind =] theorem heisenbergStructOfMatrix_zero {R : Type*} [Zero R] (n : ℕ) :
    heisenbergStructOfMatrix (0 : Matrix (Fin n) (Fin n) R) = 0 := by
  ext ⟨i, j, k⟩
  simp only [heisenbergStructOfMatrix, Pi.zero_apply]
  split_ifs <;> rfl

/-- Injectivity of `heisenbergStructOfMatrix`: $M = N$ iff their $(n + 1)$-dimensional structure
constant tensors coincide. -/
theorem heisenbergStructOfMatrix_injective {R : Type*} [Zero R] {n : ℕ} :
    Function.Injective (@heisenbergStructOfMatrix R _ n) := by
  intro M N h
  ext i j
  have hij := congrFun h (i.castSucc, j.castSucc, Fin.last n)
  simpa using hij

/-- Multiplication formula in `(heisenbergStructOfMatrix M).Alg`: the product $x * y$ is supported
solely in the last coordinate $e_{n+1}$, with coefficient $\sum_{i,j} x_i M_{i,j} y_j$. -/
theorem heisenbergStructOfMatrix_mul_val {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (x y : (heisenbergStructOfMatrix M).Alg) (k : Fin (n + 1)) :
    (x * y).val k =
      if k = Fin.last n then
        ∑ i : Fin n, ∑ j : Fin n, x.val i.castSucc * y.val j.castSucc * M i j
      else 0 := by
  change ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
    x.val a * y.val b * heisenbergStructOfMatrix M (a, b, k) = _
  split_ifs with hk
  · subst hk
    rw [Fin.sum_univ_castSucc]
    simp only [heisenbergStructOfMatrix_last_left, mul_zero, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.sum_univ_castSucc]
    simp
  · simp [hk]

/-- Every matrix-induced $(n + 1)$-dimensional algebra `heisenbergStructOfMatrix M` is a
noncommutative Heisenberg algebra. -/
theorem isNoncommHeisenberg_heisenbergStructOfMatrix {K : Type*} [Field K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) :
    IsNoncommHeisenberg (heisenbergStructOfMatrix M) := by
  set c := heisenbergStructOfMatrix M
  refine ⟨?_, fun x y z ↦ ⟨?_, ?_⟩⟩
  · have hsub : algSquareSubmodule c ≤
        Submodule.span K ({c.basisElem (Fin.last n)} : Set c.Alg) := by
      rw [algSquareSubmodule, Submodule.span_le]
      rintro z ⟨x, y, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_span_singleton]
      refine ⟨∑ i : Fin n, ∑ j : Fin n, x.val i.castSucc * y.val j.castSucc * M i j, ?_⟩
      ext k
      rw [LinearMap.BilinAlg.smul_val, AlgStruct.basisElem_val,
        heisenbergStructOfMatrix_mul_val]
      simp [Pi.single_apply]
    calc
      Module.finrank K (algSquareSubmodule c)
          ≤ Module.finrank K (Submodule.span K ({c.basisElem (Fin.last n)} : Set c.Alg)) :=
        Submodule.finrank_mono hsub
      _ ≤ ({c.basisElem (Fin.last n)} : Set c.Alg).toFinset.card := finrank_span_le_card _
      _ = 1 := by simp
  · ext k
    rw [heisenbergStructOfMatrix_mul_val]
    split_ifs with hk
    · subst hk
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      rw [heisenbergStructOfMatrix_mul_val,
        ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.castSucc_ne_last i)]
      simp
    · rfl
  · ext k
    rw [heisenbergStructOfMatrix_mul_val]
    split_ifs with hk
    · subst hk
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      rw [heisenbergStructOfMatrix_mul_val,
        ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.castSucc_ne_last j)]
      simp
    · rfl

/-- Every $(n + 1)$-dimensional noncommutative Heisenberg algebra over a field $K$ is isomorphic to
`heisenbergStructOfMatrix M` for some $n \times n$ matrix $M \in M_n(K)$. -/
theorem exists_isomorphic_heisenbergStructOfMatrix {K : Type*} [Field K] {n : ℕ}
    {c : AlgStruct K (n + 1)} (hc : IsNoncommHeisenberg c) :
    ∃ M : Matrix (Fin n) (Fin n) K, Isomorphic c (heisenbergStructOfMatrix M) := by
  by_cases hbot : algSquareSubmodule c = ⊥
  · refine ⟨0, ?_⟩
    have hc0 : c = 0 := by
      rw [← AlgStruct.toBilinMap_ext_iff]
      refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
      have hmem : (LinearMap.toBilinAlg c.toBilinMap x) * (LinearMap.toBilinAlg c.toBilinMap y) ∈
          algSquareSubmodule c := Submodule.subset_span ⟨_, _, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      ext k
      have hval := congrArg LinearMap.BilinAlg.val hmem
      simpa using congrFun hval k
    rw [hc0, heisenbergStructOfMatrix_zero]
    exact Isomorphic.refl 0
  · let _ : Module.Finite K c.Alg := Module.Finite.of_basis c.basis
    have hpos : 0 < Module.finrank K (algSquareSubmodule c) :=
      Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hbot)
    have hdim1 : Module.finrank K (algSquareSubmodule c) = 1 := le_antisymm hc.1 hpos
    obtain ⟨v0, hv0⟩ := Submodule.nonzero_mem_of_bot_lt (bot_lt_iff_ne_bot.mpr hbot)
    have hv0_ne : (v0 : c.Alg) ≠ 0 := Submodule.coe_eq_zero.not.mpr hv0
    have hspan_v0 : Submodule.span K ({(v0 : c.Alg)} : Set c.Alg) = algSquareSubmodule c := by
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [Submodule.span_singleton_le_iff_mem]; exact v0.2
      · rw [finrank_span_singleton hv0_ne, hdim1]
    have hv0_ann : ∀ w : c.Alg, (v0 : c.Alg) * w = 0 ∧ w * (v0 : c.Alg) = 0 := by
      refine Submodule.span_induction
        (p := fun z _ ↦ ∀ w : c.Alg, z * w = 0 ∧ w * z = 0) ?_ ?_ ?_ ?_ v0.2
      · rintro z ⟨a, b, rfl⟩ w
        exact ⟨(hc.2 a b w).1, (hc.2 w a b).2⟩
      · intro w; simp
      · intro a b _ _ iha ihb w
        exact ⟨by rw [add_mul, (iha w).1, (ihb w).1, add_zero],
          by rw [mul_add, (iha w).2, (ihb w).2, add_zero]⟩
      · intro r a _ iha w
        exact ⟨by rw [smul_mul_assoc, (iha w).1, smul_zero],
          by rw [mul_smul_comm, (iha w).2, smul_zero]⟩
    obtain ⟨W, hW⟩ := Submodule.exists_isCompl (Submodule.span K ({(v0 : c.Alg)} : Set c.Alg))
    have hsum_dim : Module.finrank K (Submodule.span K ({(v0 : c.Alg)} : Set c.Alg)) +
        Module.finrank K W = Module.finrank K c.Alg := Submodule.finrank_add_eq_of_isCompl hW
    have hdimW : Module.finrank K W = n := by
      have hfin_alg : Module.finrank K c.Alg = n + 1 := by
        rw [Module.finrank_eq_card_basis c.basis, Fintype.card_fin]
      rw [hspan_v0, hdim1, hfin_alg] at hsum_dim
      omega
    let bSpan : Module.Basis Unit K (Submodule.span K ({(v0 : c.Alg)} : Set c.Alg)) :=
      (Module.Basis.singleton Unit K).map
        (LinearEquiv.toSpanNonzeroSingleton K c.Alg (v0 : c.Alg) hv0_ne)
    let bW : Module.Basis (Fin n) K W := Module.finBasisOfFinrankEq K W hdimW
    let bSum : Module.Basis (Fin n ⊕ Unit) K c.Alg :=
      (bW.prod bSpan).map (Submodule.prodEquivOfIsCompl _ _ hW.symm)
    let eFin : Fin (n + 1) ≃ Fin n ⊕ Unit :=
      { toFun := Fin.lastCases (Sum.inr ()) Sum.inl
        invFun := Sum.elim Fin.castSucc (fun _ ↦ Fin.last n)
        left_inv := Fin.lastCases (by simp) (by simp)
        right_inv := fun s ↦ by rcases s with i | u <;> simp }
    let b' : Module.Basis (Fin (n + 1)) K c.Alg := bSum.reindex eFin.symm
    have hb'_last : b' (Fin.last n) = (v0 : c.Alg) := by
      simp [b', bSum, eFin, bSpan]
    let M : Matrix (Fin n) (Fin n) K := fun i j ↦
      b'.equivFun (b' i.castSucc * b' j.castSucc) (Fin.last n)
    have hprod_eq (i j : Fin n) : b' i.castSucc * b' j.castSucc = M i j • b' (Fin.last n) := by
      have hmem : b' i.castSucc * b' j.castSucc ∈
          Submodule.span K ({(v0 : c.Alg)} : Set c.Alg) := by
        rw [hspan_v0]; exact Submodule.subset_span ⟨_, _, rfl⟩
      rw [Submodule.mem_span_singleton] at hmem
      rcases hmem with ⟨α, hα⟩
      have hcoeff : b'.equivFun (b' i.castSucc * b' j.castSucc) (Fin.last n) = α := by
        rw [← hα, map_smul, ← hb'_last, Pi.smul_apply, b'.equivFun_self]
        simp
      rw [← hα, ← hb'_last]
      exact congrArg (· • b' (Fin.last n)) hcoeff.symm
    let d : AlgStruct K (n + 1) := fun p ↦ b'.equivFun (b' p.1 * b' p.2.1) p.2.2
    have hd_eq : d = heisenbergStructOfMatrix M := by
      ext ⟨i, j, k⟩
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · simp only [d, hb'_last, (hv0_ann _).1, map_zero, Pi.zero_apply,
          heisenbergStructOfMatrix_last_left]
      · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · simp only [d, hb'_last, (hv0_ann _).2, map_zero, Pi.zero_apply,
            heisenbergStructOfMatrix_last_right]
        · refine Fin.lastCases ?_ (fun k' ↦ ?_) k
          · rw [heisenbergStructOfMatrix_castSucc_castSucc_last]
          · simp only [d, hprod_eq i' j', map_smul, b'.equivFun_self, Pi.smul_apply,
              (Fin.castSucc_ne_last k').symm, ↓reduceIte, smul_zero,
              heisenbergStructOfMatrix_of_ne_last _ _ _ (Fin.castSucc_ne_last k')]
    have hIso : Nonempty (c.Alg ≃ₙₐ[K] d.Alg) := by
      let eLin : c.Alg ≃ₗ[K] d.Alg := b'.equivFun.trans (LinearMap.toBilinAlg d.toBilinMap)
      refine ⟨{ toEquiv := eLin.toEquiv
                map_add' := eLin.map_add
                map_smul' := eLin.map_smul
                map_mul' := fun x y ↦ ?_ }⟩
      ext k
      change b'.equivFun (x * y) k = d.toBilinMap (b'.equivFun x) (b'.equivFun y) k
      conv_lhs => rw [← b'.sum_equivFun x, ← b'.sum_equivFun y]
      simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum,
        map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, AlgStruct.toBilinMap_apply, d]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hd_eq] at hIso
    exact ⟨M, isomorphic_iff_nonempty_algEquiv.mpr hIso⟩

end MatrixEmbedding

end Papers.arxiv_2406_07557
