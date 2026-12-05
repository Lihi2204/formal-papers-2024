module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Esme Bajo, Matthias Beck, Andrés R.
   Vindas-Meléndez, "$q$-Chromatic polynomials", arXiv:2403.19573,
   https://arxiv.org/abs/2403.19573. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.Order.Interval.Finset.Defs
public import PaperLib.RingTheory.HabiroRing.QAnalogue

/-!
# $q$-Chromatic Polynomials: Core Definitions and Graph Flats

This module defines the $q$-chromatic counting function $\chi_G^\lambda(q, n)$, the
$q$-chromatic polynomial $\widetilde{\chi}_G^\lambda(q, x) \in \mathbb{Q}(q)[x]$, its leading
coefficient $c_G^\lambda(q)$, and the finite poset of flats of a simple graph equipped with
`LocallyFiniteOrder` and `LocallyFiniteOrderTop` for `IncidenceAlgebra.mu`.

## Main declarations

- `Papers.arxiv_2403_19573.qChromaticCount`,
  `Papers.arxiv_2403_19573.qChromaticOneCount`: weighted and unweighted $q$-chromatic
  counting functions $\chi_G^\lambda(q, n)$ and $\chi_G^{\mathbf{1}}(q, n)$.
- `Papers.arxiv_2403_19573.mobiusFactor`: the polynomial factor
  $\frac{1 - (1 + (q - 1) X)^k}{1 - q^k} \in \mathbb{Q}(q)[X]$.
- `Papers.arxiv_2403_19573.IsGraphFlat`, `Papers.arxiv_2403_19573.GraphFlat`:
  flats of a finite simple graph, component partitions, and `LocallyFiniteOrder` instances.
- `Papers.arxiv_2403_19573.qChromaticPoly`,
  `Papers.arxiv_2403_19573.qChromaticLeadCoeff`,
  `Papers.arxiv_2403_19573.qChromaticPoly_natDegree_le`: the $q$-chromatic polynomial
  $\widetilde{\chi}_G^\lambda(q, x) \in \mathbb{Q}(q)[x]$, its degree bound, and its leading
  coefficient.

## Source correspondence

- `qchromatic.tex` (`arXiv:2403.19573v3`):
  - Section 1: $\chi_G^\lambda(q, n)$ (lines 175–179), $\widetilde{\chi}_G^\lambda(q, x)$
    (lines 204–212).
  - Section 3: flats $S \subseteq E$, $P(S)$, $\Lambda_W$, and Möbius function $\mu(\emptyset, S)$
    (lines 679–716).
  - Section 4: leading coefficient $c_G^\lambda(q)$ (lines 777–785).
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2403_19573

section QChromaticCount

/-- The $q$-chromatic counting function $\chi_G^\lambda(q, n) = \sum_c q^{\sum_{v \in V}
\lambda(v) c(v)}$ summed over all proper $n$-colorings $c : V \to \{1, \dots, n\}$ of $G$,
represented via `G.Coloring (Fin n)` with color value `(c v : ℕ) + 1`. -/
noncomputable def qChromaticCount {V : Type*} [Fintype V] (G : SimpleGraph V) (lam : V → ℕ)
    {R : Type*} [CommSemiring R] (q : R) (n : ℕ) : R := by
  classical
  exact ∑ c : G.Coloring (Fin n), q ^ (∑ v : V, lam v * ((c v : ℕ) + 1))

/-- Definitional unfolding of `qChromaticCount`. -/
theorem qChromaticCount_def {V : Type*} [Fintype V] (G : SimpleGraph V) (lam : V → ℕ)
    {R : Type*} [CommSemiring R] (q : R) (n : ℕ) :
    qChromaticCount G lam q n =
      ∑ c : G.Coloring (Fin n), q ^ (∑ v : V, lam v * ((c v : ℕ) + 1)) := by
  classical
  unfold qChromaticCount
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- Evaluating `qChromaticCount` at $q = 1$ recovers the classical chromatic polynomial count
$\chi_G(n) = |G.\mathrm{Coloring}(\mathrm{Fin}\, n)|$. -/
@[simp, grind =] theorem qChromaticCount_one_left {V : Type*} [Fintype V]
    (G : SimpleGraph V) (lam : V → ℕ) {R : Type*} [CommSemiring R] (n : ℕ) :
    qChromaticCount G lam (1 : R) n = (Fintype.card (G.Coloring (Fin n)) : R) := by
  rw [qChromaticCount_def]
  simp

/-- For a nonempty vertex set, there are no $0$-colorings, so $\chi_G^\lambda(q, 0) = 0$. -/
@[simp, grind =] theorem qChromaticCount_zero_right {V : Type*} [Fintype V]
    (G : SimpleGraph V) (lam : V → ℕ) {R : Type*} [CommSemiring R] [Nonempty V] (q : R) :
    qChromaticCount G lam q 0 = 0 := by
  rw [qChromaticCount_def]
  have : IsEmpty (G.Coloring (Fin 0)) :=
    ⟨fun c ↦ Fin.elim0 (c (Classical.arbitrary V))⟩
  simp

/-- For an empty vertex set, there is a unique proper $n$-coloring and $\chi_\emptyset^\lambda(q, n)
= 1$. -/
@[simp, grind =] theorem qChromaticCount_isEmpty {V : Type*} [Fintype V]
    (G : SimpleGraph V) (lam : V → ℕ) {R : Type*} [CommSemiring R] [IsEmpty V] (q : R) (n : ℕ) :
    qChromaticCount G lam q n = 1 := by
  rw [qChromaticCount_def]
  have : Unique (G.Coloring (Fin n)) :=
    { default := SimpleGraph.Coloring.mk (fun v ↦ IsEmpty.elim ‹IsEmpty V› v)
        (fun {v} ↦ IsEmpty.elim ‹IsEmpty V› v)
      uniq := fun c ↦ by ext v; exact IsEmpty.elim ‹IsEmpty V› v }
  simp

/-- Isomorphic graphs with matching vertex weights have equal $q$-chromatic counting functions. -/
theorem qChromaticCount_congr {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    {lamG : V → ℕ} {lamH : W → ℕ} (hlam : ∀ v : V, lamH (φ v) = lamG v)
    {R : Type*} [CommSemiring R] (q : R) (n : ℕ) :
    qChromaticCount G lamG q n = qChromaticCount H lamH q n := by
  classical
  rw [qChromaticCount_def, qChromaticCount_def]
  refine Fintype.sum_equiv
    { toFun := fun c ↦ c.comp φ.symm.toHom
      invFun := fun c ↦ c.comp φ.toHom
      left_inv := fun c ↦ by ext v; simp
      right_inv := fun c ↦ by ext w; simp } _ _ fun c ↦ ?_
  congr 1
  refine Fintype.sum_equiv φ.toEquiv _ _ fun v ↦ ?_
  simp [hlam v]

/-- The unweighted $q$-chromatic counting function $\chi_G^{\mathbf{1}}(q, n)$ corresponding to
the all-ones weight vector $\lambda = \mathbf{1}$. -/
noncomputable def qChromaticOneCount {V : Type*} [Fintype V] (G : SimpleGraph V)
    {R : Type*} [CommSemiring R] (q : R) (n : ℕ) : R :=
  qChromaticCount G (fun _ ↦ 1) q n

/-- Definitional unfolding of `qChromaticOneCount`. -/
theorem qChromaticOneCount_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    {R : Type*} [CommSemiring R] (q : R) (n : ℕ) :
    qChromaticOneCount G q n =
      ∑ c : G.Coloring (Fin n), q ^ (∑ v : V, ((c v : ℕ) + 1)) := by
  rw [qChromaticOneCount, qChromaticCount_def]
  simp

/-- The unweighted $q$-chromatic counting function $\chi_G^{\mathbf{1}}(q, n)$ is a graph
isomorphism invariant. -/
theorem qChromaticOneCount_congr {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    {R : Type*} [CommSemiring R] (q : R) (n : ℕ) :
    qChromaticOneCount G q n = qChromaticOneCount H q n :=
  qChromaticCount_congr φ (lamG := fun _ ↦ 1) (lamH := fun _ ↦ 1) (fun _ ↦ rfl) q n

end QChromaticCount

section RationalQAnalogue

/-- The indeterminate $q$ in the rational function field
$\mathbb{Q}(q) = \mathrm{RatFunc}\,\mathbb{Q}$. -/
noncomputable def ratFuncQ : RatFunc ℚ := algebraMap ℚ[X] (RatFunc ℚ) Polynomial.X

/-- Definitional unfolding of `ratFuncQ`. -/
theorem ratFuncQ_def : ratFuncQ = algebraMap ℚ[X] (RatFunc ℚ) Polynomial.X := by
  unfold ratFuncQ; rfl

/-- The $q$-integer $[n]_q \in \mathbb{Q}(q)$. -/
noncomputable def ratFuncQInt (n : ℕ) : RatFunc ℚ := QAnalogue.qInt ratFuncQ n

/-- Definitional unfolding of `ratFuncQInt`. -/
theorem ratFuncQInt_def (n : ℕ) : ratFuncQInt n = QAnalogue.qInt ratFuncQ n := by
  unfold ratFuncQInt; rfl

/-- The $q$-factorial $[n]_q! \in \mathbb{Q}(q)$. -/
noncomputable def ratFuncQFactorial (n : ℕ) : RatFunc ℚ := QAnalogue.qFactorial ratFuncQ n

/-- Definitional unfolding of `ratFuncQFactorial`. -/
theorem ratFuncQFactorial_def (n : ℕ) :
    ratFuncQFactorial n = QAnalogue.qFactorial ratFuncQ n := by
  unfold ratFuncQFactorial; rfl

/-- The Gaussian $q$-binomial coefficient $\binom{n}{k}_q \in \mathbb{Q}(q)$. -/
noncomputable def ratFuncQBinom (n k : ℕ) : RatFunc ℚ := QAnalogue.qBinom ratFuncQ n k

/-- Definitional unfolding of `ratFuncQBinom`. -/
theorem ratFuncQBinom_def (n k : ℕ) :
    ratFuncQBinom n k = QAnalogue.qBinom ratFuncQ n k := by
  unfold ratFuncQBinom; rfl

/-- Embedding a polynomial $p \in \mathbb{Q}[X]$ into $\mathbb{Q}(q)$. -/
theorem algebraMap_poly_eq_aeval (p : ℚ[X]) :
    algebraMap ℚ[X] (RatFunc ℚ) p = Polynomial.aeval ratFuncQ p := by
  conv_lhs => rw [← p.eval₂_C_X]
  rw [Polynomial.hom_eval₂, Polynomial.aeval_def, ratFuncQ_def]
  congr 1
  ext r
  rw [RingHom.comp_apply, ← Polynomial.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply ℚ ℚ[X] (RatFunc ℚ)]

/-- `ratFuncQ` is nonzero in $\mathbb{Q}(q)$. -/
theorem ratFuncQ_ne_zero : ratFuncQ ≠ 0 := by
  rw [ratFuncQ_def]
  exact RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero

/-- For $k \ge 1$, $1 - q^k \ne 0$ in $\mathbb{Q}(q)$. -/
theorem one_sub_ratFuncQ_pow_ne_zero {k : ℕ} (hk : 0 < k) :
    (1 : RatFunc ℚ) - ratFuncQ ^ k ≠ 0 := by
  have hpoly : (1 : ℚ[X]) - Polynomial.X ^ k ≠ 0 := by
    intro h
    have hcoeff := congrArg (fun p : ℚ[X] ↦ p.coeff k) h
    rw [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X_pow,
      ite_eq_right hk.ne', ite_eq_left rfl, Polynomial.coeff_zero] at hcoeff
    norm_num at hcoeff
  have hcast :
      algebraMap ℚ[X] (RatFunc ℚ) ((1 : ℚ[X]) - Polynomial.X ^ k) =
        (1 : RatFunc ℚ) - ratFuncQ ^ k := by
    rw [map_sub, map_one, map_pow, ratFuncQ_def]
  rw [← hcast]
  exact RatFunc.algebraMap_ne_zero hpoly

/-- For $k \ge 1$, the $q$-integer $[k]_q$ is nonzero in $\mathbb{Q}(q)$. -/
theorem ratFuncQInt_ne_zero {k : ℕ} (hk : 0 < k) : ratFuncQInt k ≠ 0 := by
  intro h
  have h1 := QAnalogue.one_sub_mul_qInt ratFuncQ k
  rw [← ratFuncQInt_def, h, mul_zero] at h1
  exact one_sub_ratFuncQ_pow_ne_zero hk h1.symm

/-- For $n \in \mathbb{N}$, the $q$-factorial $[n]_q!$ is nonzero in $\mathbb{Q}(q)$. -/
theorem ratFuncQFactorial_ne_zero (n : ℕ) : ratFuncQFactorial n ≠ 0 := by
  induction n with
  | zero =>
    rw [ratFuncQFactorial_def, QAnalogue.qFactorial_zero]
    exact one_ne_zero
  | succ n ih =>
    rw [ratFuncQFactorial_def, QAnalogue.qFactorial_succ, ← ratFuncQFactorial_def,
      ← ratFuncQInt_def]
    exact mul_ne_zero ih (ratFuncQInt_ne_zero (Nat.succ_pos n))

/-- The $q$-integers $[n]_q$ for distinct $n \in \mathbb{N}$ are distinct in $\mathbb{Q}(q)$. -/
theorem ratFuncQInt_injective : Function.Injective ratFuncQInt := by
  intro m n h
  have hm :
      algebraMap ℚ[X] (RatFunc ℚ) (QAnalogue.polyQInt ℚ m) = ratFuncQInt m := by
    rw [algebraMap_poly_eq_aeval, QAnalogue.aeval_polyQInt, ratFuncQInt_def]
  have hn :
      algebraMap ℚ[X] (RatFunc ℚ) (QAnalogue.polyQInt ℚ n) = ratFuncQInt n := by
    rw [algebraMap_poly_eq_aeval, QAnalogue.aeval_polyQInt, ratFuncQInt_def]
  rw [← hm, ← hn] at h
  have hpoly : QAnalogue.polyQInt ℚ m = QAnalogue.polyQInt ℚ n :=
    RatFunc.algebraMap_injective ℚ h
  have heval := congrArg (Polynomial.eval 1) hpoly
  simp only [QAnalogue.eval_polyQInt, QAnalogue.qInt_one_left, Nat.cast_inj] at heval
  exact heval

/-- The polynomial factor $\frac{1 - (1 + (q - 1) X)^k}{1 - q^k} \in \mathbb{Q}(q)[X]$ appearing
in Theorem 14 (`thm:mobiusformula`). -/
noncomputable def mobiusFactor (k : ℕ) : Polynomial (RatFunc ℚ) :=
  Polynomial.C ((1 - ratFuncQ ^ k)⁻¹) *
    (1 - (1 + Polynomial.C (ratFuncQ - 1) * Polynomial.X) ^ k)

/-- Definitional unfolding of `mobiusFactor`. -/
theorem mobiusFactor_def (k : ℕ) :
    mobiusFactor k =
      Polynomial.C ((1 - ratFuncQ ^ k)⁻¹) *
        (1 - (1 + Polynomial.C (ratFuncQ - 1) * Polynomial.X) ^ k) := by
  unfold mobiusFactor; rfl

/-- At $k = 0$, `mobiusFactor 0 = 0`. -/
@[simp, grind =] theorem mobiusFactor_zero : mobiusFactor 0 = 0 := by
  simp [mobiusFactor_def]

/-- At $k = 1$, `mobiusFactor 1 = X`. -/
@[simp, grind =] theorem mobiusFactor_one : mobiusFactor 1 = Polynomial.X := by
  rw [mobiusFactor_def, pow_one, pow_one]
  have hne : (1 : RatFunc ℚ) - ratFuncQ ≠ 0 := by
    simpa using one_sub_ratFuncQ_pow_ne_zero (k := 1) Nat.one_pos
  have h1 : (1 : Polynomial (RatFunc ℚ)) - (1 + Polynomial.C (ratFuncQ - 1) * Polynomial.X) =
      Polynomial.C (1 - ratFuncQ) * Polynomial.X := by
    ext n
    rcases n with _ | _ | n <;> simp
  rw [h1, ← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hne, Polynomial.C_1, one_mul]

/-- Evaluating `mobiusFactor k` at $X = [n]_q$ gives $[n]_{q^k}$ for every $k \ge 1$ and $n \in
\mathbb{N}$. -/
theorem mobiusFactor_eval_qInt {k : ℕ} (hk : 0 < k) (n : ℕ) :
    (mobiusFactor k).eval (ratFuncQInt n) = QAnalogue.qInt (ratFuncQ ^ k) n := by
  rw [mobiusFactor_def]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_pow]
  have htel : 1 + (ratFuncQ - 1) * ratFuncQInt n = ratFuncQ ^ n := by
    have h1 := QAnalogue.one_sub_mul_qInt ratFuncQ n
    rw [ratFuncQInt_def]
    linear_combination -h1
  rw [htel, ← pow_mul, mul_comm n k, pow_mul]
  have htelk := QAnalogue.one_sub_mul_qInt (ratFuncQ ^ k) n
  have hne := one_sub_ratFuncQ_pow_ne_zero hk
  calc
    (1 - ratFuncQ ^ k)⁻¹ * (1 - (ratFuncQ ^ k) ^ n)
        = (1 - ratFuncQ ^ k)⁻¹ * ((1 - ratFuncQ ^ k) * QAnalogue.qInt (ratFuncQ ^ k) n) := by
            rw [htelk]
    _ = QAnalogue.qInt (ratFuncQ ^ k) n := inv_mul_cancel_left₀ hne _

/-- The constant term of `mobiusFactor k` is $0$. -/
@[simp, grind =] theorem mobiusFactor_coeff_zero (k : ℕ) : (mobiusFactor k).coeff 0 = 0 := by
  rw [mobiusFactor_def, Polynomial.coeff_C_mul]
  simp [Polynomial.coeff_zero_eq_eval_zero]

/-- For $k \ge 1$, the degree of `mobiusFactor k` is $k$. -/
theorem mobiusFactor_natDegree {k : ℕ} (hk : 0 < k) : (mobiusFactor k).natDegree = k := by
  rw [mobiusFactor_def]
  have hne1 : (1 - ratFuncQ ^ k)⁻¹ ≠ 0 := inv_ne_zero (one_sub_ratFuncQ_pow_ne_zero hk)
  have hq1 : ratFuncQ - 1 ≠ 0 := by
    intro h
    apply one_sub_ratFuncQ_pow_ne_zero hk
    have : ratFuncQ = 1 := sub_eq_zero.mp h
    simp [this]
  have hlin : (1 + Polynomial.C (ratFuncQ - 1) * Polynomial.X).natDegree = 1 := by
    rw [add_comm, ← Polynomial.C_1, Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X _ hq1]
  have hpow : ((1 + Polynomial.C (ratFuncQ - 1) * Polynomial.X) ^ k).natDegree = k := by
    rw [Polynomial.natDegree_pow, hlin, mul_one]
  have hsub : (1 - (1 + Polynomial.C (ratFuncQ - 1) * Polynomial.X) ^ k).natDegree = k := by
    rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_right_of_natDegree_lt]
    · rw [Polynomial.natDegree_neg, hpow]
    · rw [Polynomial.natDegree_one, Polynomial.natDegree_neg, hpow]; exact hk
  rw [Polynomial.natDegree_C_mul hne1, hsub]

private lemma coeff_one_add_C_mul_X_pow (c : RatFunc ℚ) (k j : ℕ) (hj : j ≤ k) :
    ((1 + Polynomial.C c * Polynomial.X) ^ k).coeff j = (k.choose j : RatFunc ℚ) * c ^ j := by
  have hexp : (1 + Polynomial.C c * Polynomial.X) ^ k =
      ∑ m ∈ Finset.range (k + 1),
        Polynomial.C ((k.choose m : RatFunc ℚ) * c ^ m) * Polynomial.X ^ m := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [one_pow, mul_one, mul_pow, ← Polynomial.C_pow, map_mul, map_natCast]
    ring
  rw [hexp, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro m _ hmj
    simp [Ne.symm hmj]
  · intro hjmem
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hjmem

/-- For $k \ge 1$, the coefficient of $X^k$ in `mobiusFactor k` is
$-\frac{(q - 1)^k}{1 - q^k}$. -/
theorem mobiusFactor_coeff_self {k : ℕ} (hk : 0 < k) :
    (mobiusFactor k).coeff k = -((ratFuncQ - 1) ^ k) / (1 - ratFuncQ ^ k) := by
  rw [mobiusFactor_def, Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_one,
    ite_eq_right hk.ne', coeff_one_add_C_mul_X_pow (ratFuncQ - 1) k k le_rfl]
  simp [div_eq_inv_mul]

/-- For $k \ge 1$, the coefficient of $X^1$ in `mobiusFactor k` is
$-\frac{k (q - 1)}{1 - q^k}$. -/
theorem mobiusFactor_coeff_one {k : ℕ} (hk : 0 < k) :
    (mobiusFactor k).coeff 1 = -((k : RatFunc ℚ) * (ratFuncQ - 1)) / (1 - ratFuncQ ^ k) := by
  rw [mobiusFactor_def, Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_one,
    ite_eq_right one_ne_zero, coeff_one_add_C_mul_X_pow (ratFuncQ - 1) k 1 hk]
  simp [div_eq_inv_mul]

end RationalQAnalogue

section GraphFlats

/-- The spanning subgraph $(V, S)$ of $G$ determined by an edge subset $S \subseteq E(G)$,
constructed by deleting $E(G) \setminus S$ from $G$. -/
def edgeSubgraph {V : Type*} (G : SimpleGraph V) (S : Finset (Sym2 V)) : SimpleGraph V :=
  G.deleteEdges (G.edgeSet \ (S : Set (Sym2 V)))

/-- Definitional unfolding of `edgeSubgraph`. -/
theorem edgeSubgraph_def {V : Type*} (G : SimpleGraph V) (S : Finset (Sym2 V)) :
    edgeSubgraph G S = G.deleteEdges (G.edgeSet \ (S : Set (Sym2 V))) := by
  unfold edgeSubgraph; rfl

/-- Adjacency in `edgeSubgraph G S` holds iff `G.Adj u v` and `s(u, v) ∈ S`. -/
@[simp, grind =] theorem edgeSubgraph_adj {V : Type*} (G : SimpleGraph V)
    (S : Finset (Sym2 V)) (u v : V) :
    (edgeSubgraph G S).Adj u v ↔ G.Adj u v ∧ s(u, v) ∈ S := by
  simp only [edgeSubgraph_def, SimpleGraph.deleteEdges_adj, Set.mem_sdiff, SimpleGraph.mem_edgeSet,
    Finset.mem_coe, not_and, not_not]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2 h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ ↦ h2⟩⟩

/-- For $S = \emptyset$, `edgeSubgraph G ∅ = ⊥`. -/
@[simp, grind =] theorem edgeSubgraph_empty {V : Type*} (G : SimpleGraph V) :
    edgeSubgraph G ∅ = ⊥ := by
  ext u v; simp

/-- For $S = G.\mathrm{edgeFinset}$, `edgeSubgraph G G.edgeFinset = G`. -/
@[simp, grind =] theorem edgeSubgraph_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    edgeSubgraph G G.edgeFinset = G := by
  ext u v
  simp [SimpleGraph.mem_edgeSet]

/-- Monotonicity of `edgeSubgraph G` in the edge subset $S$. -/
theorem edgeSubgraph_mono {V : Type*} (G : SimpleGraph V) {S₁ S₂ : Finset (Sym2 V)}
    (h : S₁ ⊆ S₂) :
    edgeSubgraph G S₁ ≤ edgeSubgraph G S₂ := by
  intro u v huv
  rw [edgeSubgraph_adj] at huv ⊢
  exact ⟨huv.1, h huv.2⟩

/-- The vertex set of a connected component $C$ of `edgeSubgraph G S` as a `Finset V`. -/
noncomputable def componentVertexFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    (S : Finset (Sym2 V)) (C : (edgeSubgraph G S).ConnectedComponent) : Finset V := by
  classical
  exact Finset.univ.filter fun v : V ↦ (edgeSubgraph G S).connectedComponentMk v = C

/-- Definitional unfolding of `componentVertexFinset`. -/
theorem componentVertexFinset_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    (S : Finset (Sym2 V)) (C : (edgeSubgraph G S).ConnectedComponent) :
    componentVertexFinset G S C = by
      classical
      exact Finset.univ.filter fun v : V ↦ (edgeSubgraph G S).connectedComponentMk v = C := by
  classical
  unfold componentVertexFinset
  exact Finset.filter_congr_decidable Finset.univ _ _

@[simp, grind =] theorem mem_componentVertexFinset {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S : Finset (Sym2 V)} {C : (edgeSubgraph G S).ConnectedComponent} {v : V} :
    v ∈ componentVertexFinset G S C ↔ (edgeSubgraph G S).connectedComponentMk v = C := by
  classical
  simp [componentVertexFinset]

/-- Every connected component vertex finset is nonempty. -/
theorem componentVertexFinset_nonempty {V : Type*} [Fintype V] (G : SimpleGraph V)
    (S : Finset (Sym2 V)) (C : (edgeSubgraph G S).ConnectedComponent) :
    (componentVertexFinset G S C).Nonempty := by
  obtain ⟨v, rfl⟩ := C.exists_rep
  exact ⟨v, mem_componentVertexFinset.mpr rfl⟩

/-- The sum of a vertex weight function $\lambda : V \to \mathbb{N}$ over a subset $W \subseteq V$.
-/
def subsetWeight {V : Type*} (lam : V → ℕ) (W : Finset V) : ℕ :=
  ∑ v ∈ W, lam v

/-- Definitional unfolding of `subsetWeight`. -/
theorem subsetWeight_def {V : Type*} (lam : V → ℕ) (W : Finset V) :
    subsetWeight lam W = ∑ v ∈ W, lam v := by
  unfold subsetWeight; rfl

/-- When $\lambda_v \ge 1$ for all $v \in V$ and $W$ is nonempty, `subsetWeight lam W` is
positive. -/
theorem subsetWeight_pos {V : Type*} {lam : V → ℕ} (hlam : ∀ v : V, 0 < lam v)
    {W : Finset V} (hW : W.Nonempty) :
    0 < subsetWeight lam W :=
  Finset.sum_pos (fun v _ ↦ hlam v) hW

/-- Partition of the total vertex weight $\Lambda_V$ across the connected components of
`edgeSubgraph G S`. -/
theorem sum_component_subsetWeight {V : Type*} [Fintype V] (G : SimpleGraph V)
    (S : Finset (Sym2 V)) (lam : V → ℕ) :
    ∑ C : (edgeSubgraph G S).ConnectedComponent,
        subsetWeight lam (componentVertexFinset G S C) =
      ∑ v : V, lam v := by
  classical
  simp only [subsetWeight_def, componentVertexFinset]
  rw [← Finset.sum_biUnion]
  · congr 1
    ext v
    simp
  · intro C₁ _ C₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv₁ hv₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
    exact hne (hv₁.symm.trans hv₂)

/-- A subset $S \subseteq E(G)$ is a *flat* of $G$ if $S \subseteq G.\mathrm{edgeSet}$ and every
edge of $G$ whose endpoints lie in the same connected component of $(V, S)$ already belongs to $S$.
-/
def IsGraphFlat {V : Type*} (G : SimpleGraph V) (S : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ S, e ∈ G.edgeSet) ∧
    ∀ ⦃u v : V⦄, G.Adj u v → (edgeSubgraph G S).Reachable u v → s(u, v) ∈ S

/-- Characterization of `IsGraphFlat`. -/
theorem isGraphFlat_iff {V : Type*} {G : SimpleGraph V} {S : Finset (Sym2 V)} :
    IsGraphFlat G S ↔
      (∀ e ∈ S, e ∈ G.edgeSet) ∧
        ∀ ⦃u v : V⦄, G.Adj u v → (edgeSubgraph G S).Reachable u v → s(u, v) ∈ S := by
  unfold IsGraphFlat; rfl

/-- The empty edge set $\emptyset$ is always a flat of $G$. -/
theorem isGraphFlat_empty {V : Type*} (G : SimpleGraph V) : IsGraphFlat G ∅ := by
  refine ⟨fun _ h ↦ absurd h (Finset.notMem_empty _), fun u v huv hreach ↦ ?_⟩
  rw [edgeSubgraph_empty, SimpleGraph.reachable_bot] at hreach
  subst hreach
  exact False.elim (G.loopless.irrefl u huv)

/-- The full edge set $G.\mathrm{edgeFinset}$ is always a flat of $G$. -/
theorem isGraphFlat_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : IsGraphFlat G G.edgeFinset := by
  refine ⟨fun e he ↦ SimpleGraph.mem_edgeFinset.mp he, fun u v huv _ ↦ ?_⟩
  exact SimpleGraph.mem_edgeFinset.mpr huv

/-- The intersection of two flats is a flat. -/
theorem IsGraphFlat.inter {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S₁ S₂ : Finset (Sym2 V)} (h₁ : IsGraphFlat G S₁) (h₂ : IsGraphFlat G S₂) :
    IsGraphFlat G (S₁ ∩ S₂) := by
  refine ⟨fun e he ↦ h₁.1 e (Finset.mem_of_mem_inter_left he), fun u v huv hreach ↦ ?_⟩
  rw [Finset.mem_inter]
  exact ⟨h₁.2 huv (hreach.mono (edgeSubgraph_mono G Finset.inter_subset_left)),
    h₂.2 huv (hreach.mono (edgeSubgraph_mono G Finset.inter_subset_right))⟩

/-- Every subset $S \subseteq E(G)$ has a flat closure `flatClosure G S`: the set of edges of $G$
whose endpoints are connected in `edgeSubgraph G S`. -/
noncomputable def flatClosure {V : Type*} [Fintype V] (G : SimpleGraph V)
    (S : Finset (Sym2 V)) : Finset (Sym2 V) := by
  classical
  exact G.edgeFinset.filter fun e ↦
    Sym2.lift ⟨fun u v ↦ (edgeSubgraph G S).Reachable u v, fun _ _ ↦ propext ⟨.symm, .symm⟩⟩ e

/-- Definitional unfolding of `flatClosure`. -/
theorem flatClosure_def {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset (Sym2 V)) :
    flatClosure G S = by
      classical
      exact G.edgeFinset.filter fun e ↦
        Sym2.lift
          ⟨fun u v ↦ (edgeSubgraph G S).Reachable u v, fun _ _ ↦ propext ⟨.symm, .symm⟩⟩ e := by
  classical
  unfold flatClosure
  exact Finset.filter_congr_decidable G.edgeFinset _ _

@[simp, grind =] theorem mem_flatClosure {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S : Finset (Sym2 V)} {u v : V} :
    s(u, v) ∈ flatClosure G S ↔ G.Adj u v ∧ (edgeSubgraph G S).Reachable u v := by
  classical
  simp [flatClosure]

/-- `flatClosure G S` is a flat of $G$. -/
theorem isGraphFlat_flatClosure {V : Type*} [Fintype V] (G : SimpleGraph V)
    (S : Finset (Sym2 V)) :
    IsGraphFlat G (flatClosure G S) := by
  classical
  refine ⟨fun e he ↦ SimpleGraph.mem_edgeFinset.mp (Finset.filter_subset _ _ he),
    fun u v huv hreach ↦ ?_⟩
  rw [mem_flatClosure]
  refine ⟨huv, ?_⟩
  clear huv
  obtain ⟨p⟩ := hreach
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hab _ ih =>
    rw [edgeSubgraph_adj] at hab
    exact (mem_flatClosure.mp hab.2).2.trans ih

/-- If $S \subseteq E(G)$, then $S \subseteq \mathrm{flatClosure}(G, S)$. -/
theorem subset_flatClosure {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset (Sym2 V)}
    (hS : ∀ e ∈ S, e ∈ G.edgeSet) :
    S ⊆ flatClosure G S := by
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_flatClosure]
    have hadj : G.Adj u v := hS s(u, v) he
    exact ⟨hadj, SimpleGraph.Adj.reachable (by simp [hadj, he])⟩

/-- A subset $S \subseteq E(G)$ is a flat iff $\mathrm{flatClosure}(G, S) = S$. -/
theorem isGraphFlat_iff_flatClosure_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S : Finset (Sym2 V)} (hS : ∀ e ∈ S, e ∈ G.edgeSet) :
    IsGraphFlat G S ↔ flatClosure G S = S := by
  refine ⟨fun hF ↦ Finset.Subset.antisymm (fun e he ↦ ?_) (subset_flatClosure hS),
    fun heq ↦ heq ▸ isGraphFlat_flatClosure G S⟩
  induction e using Sym2.ind with
  | _ u v =>
    obtain ⟨hadj, hreach⟩ := mem_flatClosure.mp he
    exact hF.2 hadj hreach

/-- For any acyclic graph $G$, every subset $S \subseteq E(G)$ is a flat. -/
theorem isGraphFlat_of_isAcyclic {V : Type*} {G : SimpleGraph V} (hacyc : G.IsAcyclic)
    {S : Finset (Sym2 V)} (hS : ∀ e ∈ S, e ∈ G.edgeSet) :
    IsGraphFlat G S := by
  refine ⟨hS, fun u v huv hreach ↦ ?_⟩
  obtain ⟨p, hp⟩ := hreach.exists_isPath
  let f : edgeSubgraph G S →g G :=
    ⟨id, fun hab ↦ ((edgeSubgraph_adj G S _ _).mp hab).1⟩
  have hpG : (p.map f).IsPath := hp.map Function.injective_id
  have huniq : (⟨p.map f, hpG⟩ : G.Path u v) = ⟨huv.toWalk, SimpleGraph.Walk.IsPath.cons
      SimpleGraph.Walk.IsPath.nil (fun hmem ↦ huv.ne (by simpa using hmem))⟩ :=
    (hacyc.subsingleton_path u v).elim _ _
  have hlen : p.length = 1 := by
    have hl := congrArg SimpleGraph.Walk.length (congrArg Subtype.val huniq)
    simpa [SimpleGraph.Adj.toWalk] using hl
  cases p with
  | nil => simp at hlen
  | cons hadj q =>
    cases q with
    | nil => exact ((edgeSubgraph_adj G S u v).mp hadj).2
    | cons _ _ => simp at hlen

/-- The subtype of flats of a finite simple graph $G$, ordered by inclusion of edge subsets. -/
@[ext]
structure GraphFlat {V : Type*} (G : SimpleGraph V) where
  /-- Underlying edge subset $S \subseteq E(G)$. -/
  edges : Finset (Sym2 V)
  /-- Certification that `edges` is a flat of $G$. -/
  isFlat : IsGraphFlat G edges

namespace GraphFlat

instance instPartialOrder {V : Type*} (G : SimpleGraph V) : PartialOrder (GraphFlat G) where
  le F₁ F₂ := F₁.edges ⊆ F₂.edges
  le_refl _ := Finset.Subset.rfl
  le_trans _ _ _ := Finset.Subset.trans
  le_antisymm _ _ h₁ h₂ := GraphFlat.ext (Finset.Subset.antisymm h₁ h₂)

noncomputable instance instFintype {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Fintype (GraphFlat G) := by
  classical
  exact Fintype.ofEquiv {S : Finset (Sym2 V) // IsGraphFlat G S}
    { toFun := fun S ↦ ⟨S.1, S.2⟩
      invFun := fun F ↦ ⟨F.edges, F.isFlat⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

noncomputable instance instDecidableEq {V : Type*} (G : SimpleGraph V) :
    DecidableEq (GraphFlat G) := by
  classical
  exact fun F₁ F₂ ↦ decidable_of_iff (F₁.edges = F₂.edges) GraphFlat.ext_iff.symm

noncomputable instance instDecidableLE {V : Type*} (G : SimpleGraph V) :
    DecidableRel (· ≤ · : GraphFlat G → GraphFlat G → Prop) := by
  classical
  exact fun F₁ F₂ ↦ inferInstanceAs (Decidable (F₁.edges ⊆ F₂.edges))

/-- Order on `GraphFlat G` is edge-subset inclusion. -/
theorem le_iff {V : Type*} {G : SimpleGraph V} {F₁ F₂ : GraphFlat G} :
    F₁ ≤ F₂ ↔ F₁.edges ⊆ F₂.edges := Iff.rfl

/-- The bottom flat $\emptyset$ of $G$. -/
def bot {V : Type*} (G : SimpleGraph V) : GraphFlat G := ⟨∅, isGraphFlat_empty G⟩

/-- The underlying edge set of `GraphFlat.bot G` is empty. -/
@[simp, grind =] theorem bot_edges {V : Type*} (G : SimpleGraph V) :
    (bot G).edges = ∅ := by
  unfold bot; rfl

/-- Every flat $F$ satisfies $\mathrm{bot}\, G \le F$. -/
theorem bot_le {V : Type*} (G : SimpleGraph V) (F : GraphFlat G) : bot G ≤ F :=
  Finset.empty_subset _

noncomputable instance instLocallyFiniteOrder {V : Type*} [Fintype V] (G : SimpleGraph V) :
    LocallyFiniteOrder (GraphFlat G) := by
  classical
  exact LocallyFiniteOrder.ofIcc (GraphFlat G)
    (fun F₁ F₂ ↦ Finset.univ.filter fun F ↦ F₁ ≤ F ∧ F ≤ F₂)
    fun _ _ _ ↦ by simp

noncomputable instance instLocallyFiniteOrderTop {V : Type*} [Fintype V] (G : SimpleGraph V) :
    LocallyFiniteOrderTop (GraphFlat G) := by
  classical
  exact LocallyFiniteOrderTop.ofIci (GraphFlat G)
    (fun F₁ ↦ Finset.univ.filter fun F ↦ F₁ ≤ F)
    fun _ _ ↦ by simp

/-- The upper closure of `GraphFlat.bot G` is `Finset.univ`. -/
theorem Ici_bot {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Finset.Ici (bot G) = Finset.univ := by
  ext F
  simp [bot_le G F]

end GraphFlat

end GraphFlats

section QChromaticPolyDef

/-- The $q$-chromatic polynomial $\widetilde{\chi}_G^\lambda(q, x) \in \mathbb{Q}(q)[x]$, defined
via the flat Möbius expansion of Theorem 14 (`thm:mobiusformula`). -/
noncomputable def qChromaticPoly {V : Type*} [Fintype V] (G : SimpleGraph V) (lam : V → ℕ) :
    Polynomial (RatFunc ℚ) :=
  Polynomial.C (ratFuncQ ^ (∑ v : V, lam v)) *
    ∑ F : GraphFlat G,
      Polynomial.C (IncidenceAlgebra.mu ℤ (GraphFlat.bot G) F : RatFunc ℚ) *
        ∏ C : (edgeSubgraph G F.edges).ConnectedComponent,
          mobiusFactor (subsetWeight lam (componentVertexFinset G F.edges C))

/-- Definitional unfolding of `qChromaticPoly`. -/
theorem qChromaticPoly_def {V : Type*} [Fintype V] (G : SimpleGraph V) (lam : V → ℕ) :
    qChromaticPoly G lam =
      Polynomial.C (ratFuncQ ^ (∑ v : V, lam v)) *
        ∑ F : GraphFlat G,
          Polynomial.C (IncidenceAlgebra.mu ℤ (GraphFlat.bot G) F : RatFunc ℚ) *
            ∏ C : (edgeSubgraph G F.edges).ConnectedComponent,
              mobiusFactor (subsetWeight lam (componentVertexFinset G F.edges C)) := by
  unfold qChromaticPoly; rfl

/-- The leading coefficient $c_G^\lambda(q) = [x^{\Lambda_V}] \widetilde{\chi}_G^\lambda(q, x)$
in $\mathbb{Q}(q)$, where $\Lambda_V = \sum_{v \in V} \lambda_v$. -/
noncomputable def qChromaticLeadCoeff {V : Type*} [Fintype V] (G : SimpleGraph V) (lam : V → ℕ) :
    RatFunc ℚ :=
  (qChromaticPoly G lam).coeff (∑ v : V, lam v)

/-- Definitional unfolding of `qChromaticLeadCoeff`. -/
theorem qChromaticLeadCoeff_def {V : Type*} [Fintype V] (G : SimpleGraph V) (lam : V → ℕ) :
    qChromaticLeadCoeff G lam = (qChromaticPoly G lam).coeff (∑ v : V, lam v) := by
  unfold qChromaticLeadCoeff; rfl

private lemma coeff_mul_add_of_natDegree_le {R : Type*} [Semiring R]
    {p q : Polynomial R} {m n : ℕ} (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n) :
    (p * q).coeff (m + n) = p.coeff m * q.coeff n := by
  rw [Polynomial.coeff_mul]
  rw [Finset.sum_eq_single (m, n)]
  · intro ⟨i, j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    by_cases him : m < i
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt him), zero_mul]
    · by_cases hjn : n < j
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hq.trans_lt hjn), mul_zero]
      · exfalso
        apply hne
        ext <;> dsimp only <;> omega
  · intro hmem
    exact False.elim (hmem (Finset.mem_antidiagonal.mpr rfl))

private lemma prod_natDegree_le_sum {ι R : Type*} [CommRing R]
    (s : Finset ι) (f : ι → Polynomial R) (d : ι → ℕ)
    (hd : ∀ i ∈ s, (f i).natDegree ≤ d i) :
    (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, d i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    refine (Polynomial.natDegree_mul_le).trans ?_
    exact Nat.add_le_add (hd a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hd i (Finset.mem_insert_of_mem hi))

private lemma prod_coeff_sum_of_natDegree_le {ι R : Type*} [CommRing R]
    (s : Finset ι) (f : ι → Polynomial R) (d : ι → ℕ)
    (hd : ∀ i ∈ s, (f i).natDegree ≤ d i) :
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (f i).coeff (d i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    have ha_deg : (f a).natDegree ≤ d a := hd a (Finset.mem_insert_self a s)
    have hs_deg : (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, d i :=
      prod_natDegree_le_sum s f d fun i hi ↦ hd i (Finset.mem_insert_of_mem hi)
    rw [coeff_mul_add_of_natDegree_le ha_deg hs_deg,
      ih fun i hi ↦ hd i (Finset.mem_insert_of_mem hi)]

/-- For any positive weight vector $\lambda : V \to \mathbb{Z}_{>0}$, the degree of
$\widetilde{\chi}_G^\lambda(q, x)$ is at most $\Lambda_V = \sum_{v \in V} \lambda_v$. -/
theorem qChromaticPoly_natDegree_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    {lam : V → ℕ} (hlam : ∀ v : V, 0 < lam v) :
    (qChromaticPoly G lam).natDegree ≤ ∑ v : V, lam v := by
  rw [qChromaticPoly_def]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun F _ ↦ ?_
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  have hdeg :
      (∏ C : (edgeSubgraph G F.edges).ConnectedComponent,
          mobiusFactor (subsetWeight lam (componentVertexFinset G F.edges C))).natDegree ≤
        ∑ C : (edgeSubgraph G F.edges).ConnectedComponent,
          subsetWeight lam (componentVertexFinset G F.edges C) := by
    refine prod_natDegree_le_sum Finset.univ _ _ fun C _ ↦ ?_
    have hpos : 0 < subsetWeight lam (componentVertexFinset G F.edges C) :=
      subsetWeight_pos hlam (componentVertexFinset_nonempty G F.edges C)
    exact (mobiusFactor_natDegree hpos).le
  rwa [sum_component_subsetWeight] at hdeg

/-- Expression for $c_G^\lambda(q) = [x^{\Lambda_V}] \widetilde{\chi}_G^\lambda(q, x)$ as a sum
over the lattice of flats of $G$. -/
theorem qChromaticLeadCoeff_eq_sum_flats {V : Type*} [Fintype V] (G : SimpleGraph V)
    {lam : V → ℕ} (hlam : ∀ v : V, 0 < lam v) :
    qChromaticLeadCoeff G lam =
      ratFuncQ ^ (∑ v : V, lam v) *
        ∑ F : GraphFlat G,
          (IncidenceAlgebra.mu ℤ (GraphFlat.bot G) F : RatFunc ℚ) *
            ∏ C : (edgeSubgraph G F.edges).ConnectedComponent,
              -((ratFuncQ - 1) ^ subsetWeight lam (componentVertexFinset G F.edges C)) /
                (1 - ratFuncQ ^ subsetWeight lam (componentVertexFinset G F.edges C)) := by
  rw [qChromaticLeadCoeff_def, qChromaticPoly_def, Polynomial.coeff_C_mul,
    Polynomial.finsetSum_coeff]
  congr 1
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  rw [Polynomial.coeff_C_mul]
  congr 1
  have hsum :
      ∑ C : (edgeSubgraph G F.edges).ConnectedComponent,
          subsetWeight lam (componentVertexFinset G F.edges C) =
        ∑ v : V, lam v := sum_component_subsetWeight G F.edges lam
  conv_lhs => rw [← hsum]
  rw [prod_coeff_sum_of_natDegree_le Finset.univ _ _ fun C _ ↦ ?_]
  · refine Finset.prod_congr rfl fun C _ ↦ ?_
    exact mobiusFactor_coeff_self
      (subsetWeight_pos hlam (componentVertexFinset_nonempty G F.edges C))
  · exact (mobiusFactor_natDegree
      (subsetWeight_pos hlam (componentVertexFinset_nonempty G F.edges C))).le

end QChromaticPolyDef

end Papers.arxiv_2403_19573
