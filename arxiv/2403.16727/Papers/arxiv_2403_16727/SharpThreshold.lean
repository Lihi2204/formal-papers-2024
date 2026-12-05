module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renato Vizuete, Paolo Frasca, Elena
   Panteley, "SIS epidemics on open networks: A replacement-based approximation",
   arXiv:2403.16727 (v1), https://arxiv.org/abs/2403.16727. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2403_16727.ClosedNetwork
public import Papers.arxiv_2403_16727.ClosedNetworkFlow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.InnerProductSpace.CourantFischer

/-!
# Sharp Stability Threshold for Closed-Network SIS Dynamics

Proves the full sharp repaired Lajmanovich–Yorke (1976) threshold characterization of global
asymptotic stability of the disease-free equilibrium $x = 0$ on $[0, 1]^n$ for the closed-network
SIS epidemic model (`\label{prop:stability_epidemics}`): for any connected symmetric non-negative
adjacency matrix $A$ on $n \ge 2$ agents and $\beta, \delta > 0$, $x = 0$ is globally
asymptotically stable on $[0, 1]^n$ if and only if $\lambda_1 \frac{\beta}{\delta} \le 1$.

## Main declarations

* `Papers.«arxiv-2403.16727».adjGraph`: undirected positive-weight support graph of an adjacency
  matrix $A$.
* `Papers.«arxiv-2403.16727».IsConnectedAdj`: undirected connectivity of `adjGraph A`.
* `Papers.«arxiv-2403.16727».isConnectedAdj_twoNodeAdj`: connectivity of `twoNodeAdj`.
* `Papers.«arxiv-2403.16727».exists_pos_eigenvector_maxEigenvalue`: Perron–Frobenius strict
  positivity of the top eigenvector for symmetric connected non-negative adjacency matrices.
* `Papers.«arxiv-2403.16727».maxEigenvalue_pos_of_isConnectedAdj`: positivity $\lambda_1 > 0$ for
  connected symmetric non-negative adjacency matrices on $n \ge 2$ agents.
* `Papers.«arxiv-2403.16727».prop_stability_epidemics_iff_le_one`: sharp repaired Proposition 1
  characterizing global asymptotic stability of $x = 0$ on $[0, 1]^n$ by
  $\lambda_1 \frac{\beta}{\delta} \le 1$.
* `Papers.«arxiv-2403.16727».prop_stability_epidemics_literal_counterexample`: refutation of the
  literal strict-inequality `< 1` equivalence in `\label{prop:stability_epidemics}` via
  `twoNodeAdj` at $\beta = \delta = 1$.

## Source correspondence

* `SIS.tex`, Section II (`lines 123–176`):
  `\label{prop:stability_epidemics}`, `\label{eq:stability_condition_graph}`,
  `\label{eq:limit_V}`.
-/

public section

namespace Papers.arxiv_2403_16727

open Matrix MeasureTheory Filter Set
open scoped Topology InnerProductSpace

/-! ### Perron–Frobenius Positivity and Sharp Repaired Proposition 1 -/

section SharpStabilityThreshold

variable {n : ℕ}

/-- Undirected positive-weight support graph of an adjacency matrix $A$: vertices $i \neq j$ are
adjacent when $a_{ij} > 0$ and $a_{ji} > 0$. -/
def adjGraph (A : Matrix (Fin n) (Fin n) ℝ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun i j ↦ 0 < A i j ∧ 0 < A j i

theorem adjGraph_def (A : Matrix (Fin n) (Fin n) ℝ) :
    adjGraph A = SimpleGraph.fromRel fun i j ↦ 0 < A i j ∧ 0 < A j i := by
  unfold adjGraph
  rfl

/-- Connectivity predicate for a non-negative adjacency matrix $A$: its undirected positive-weight
support graph `adjGraph A` is connected. -/
def IsConnectedAdj (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (adjGraph A).Connected

theorem isConnectedAdj_def (A : Matrix (Fin n) (Fin n) ℝ) :
    IsConnectedAdj A ↔ (adjGraph A).Connected := by
  unfold IsConnectedAdj
  rfl

/-- The 2-agent undirected adjacency matrix `twoNodeAdj` is connected. -/
theorem isConnectedAdj_twoNodeAdj : IsConnectedAdj twoNodeAdj := by
  refine SimpleGraph.Connected.mk fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij; exact SimpleGraph.Reachable.refl i
  · refine SimpleGraph.Adj.reachable ?_
    simp only [adjGraph_def, SimpleGraph.fromRel_adj, twoNodeAdj_apply, hij, Ne.symm hij,
      ↓reduceIte, zero_lt_one, and_self, or_self, ne_eq, not_false_eq_true]

/-- Any vector achieving the maximum Rayleigh quotient $w^T A w = \lambda_1 (w^T w)$ of a real
symmetric matrix $A$ is a $\lambda_1$-eigenvector $A w = \lambda_1 w$. -/
private lemma mulVec_eq_maxEigenvalue_of_dotProduct_eq [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) {w : Fin n → ℝ}
    (hray : w ⬝ᵥ (A *ᵥ w) = hA.maxEigenvalue * (w ⬝ᵥ w)) :
    A *ᵥ w = hA.maxEigenvalue • w := by
  let hT : A.toEuclideanLin.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hA
  let hn_dim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) :=
    finrank_euclideanSpace
  let y : EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 (Fin n → ℝ)).symm w
  let b := hT.eigenvectorBasis hn_dim
  have heig_eq : ∀ k : Fin (Fintype.card (Fin n)), hT.eigenvalues hn_dim k = hA.eigenvalues₀ k :=
    fun _ ↦ rfl
  have hinner : RCLike.re ⟪A.toEuclideanLin y, y⟫_ℝ = w ⬝ᵥ (A *ᵥ w) := by
    change ⟪A.toEuclideanLin y, y⟫_ℝ = w ⬝ᵥ (A *ᵥ w)
    rw [toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simp [y]
  have hnorm : ∑ k : Fin (Fintype.card (Fin n)), ‖b.repr y k‖ ^ 2 = w ⬝ᵥ w := by
    have hparseval : ∑ k : Fin (Fintype.card (Fin n)), ‖b.repr y k‖ ^ 2 = ‖y‖ ^ 2 := by
      simp_rw [b.repr_apply_apply]
      exact b.sum_sq_norm_inner_right y
    rw [hparseval, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
    simp [y, dotProduct, Real.norm_eq_abs, sq]
  have hsum_zero :
      ∑ k : Fin (Fintype.card (Fin n)),
        (hA.maxEigenvalue - hA.eigenvalues₀ k) * ‖b.repr y k‖ ^ 2 = 0 := by
    have hdiff :
        ∑ k : Fin (Fintype.card (Fin n)),
          (hA.maxEigenvalue - hA.eigenvalues₀ k) * ‖b.repr y k‖ ^ 2 =
        hA.maxEigenvalue * (∑ k : Fin (Fintype.card (Fin n)), ‖b.repr y k‖ ^ 2) -
          ∑ k : Fin (Fintype.card (Fin n)), hT.eigenvalues hn_dim k * ‖b.repr y k‖ ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [heig_eq k]; ring
    rw [hdiff, hnorm, ← hT.re_inner_apply_self_eq_sum_eigenvalues_mul_sq hn_dim y, hinner, hray,
      sub_self]
  have hterm_zero : ∀ k : Fin (Fintype.card (Fin n)),
      (hA.maxEigenvalue - hA.eigenvalues₀ k) * ‖b.repr y k‖ ^ 2 = 0 := by
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦
      mul_nonneg (sub_nonneg.mpr (hA.eigenvalues₀_le_maxEigenvalue k))
        (sq_nonneg _))).mp hsum_zero
    exact fun k ↦ hall k (Finset.mem_univ k)
  have hcoeff : ∀ k : Fin (Fintype.card (Fin n)),
      b.repr y k * hT.eigenvalues hn_dim k = b.repr y k * hA.maxEigenvalue := by
    intro k
    rw [heig_eq k]
    rcases mul_eq_zero.mp (hterm_zero k) with hlam | hrep
    · have heq : hA.eigenvalues₀ k = hA.maxEigenvalue := by linarith
      rw [heq]
    · have hr0 : b.repr y k = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hrep)
      simp [hr0]
  have hlin : A.toEuclideanLin y = hA.maxEigenvalue • y := by
    have hy_repr : y = ∑ k : Fin (Fintype.card (Fin n)), (b.repr y k) • b k :=
      (b.sum_repr y).symm
    conv_lhs => rw [hy_repr]
    rw [map_sum]
    have hterm : ∀ k : Fin (Fintype.card (Fin n)),
        A.toEuclideanLin ((b.repr y k) • b k) =
          hA.maxEigenvalue • ((b.repr y k) • b k) := by
      intro k
      rw [map_smul, hT.apply_eigenvectorBasis hn_dim k, RCLike.ofReal_real_eq_id, id_eq,
        smul_smul, smul_smul, hcoeff k, mul_comm]
    simp_rw [hterm, ← Finset.smul_sum, ← hy_repr]
  have hvec := congrArg (WithLp.equiv 2 (Fin n → ℝ)) hlin
  simpa [y, toLpLin_apply] using hvec

/-- Every non-negative nonzero $\lambda_1$-eigenvector of a connected non-negative symmetric
adjacency matrix is strictly positive in every coordinate. -/
private lemma pos_of_nonneg_eigenvector_maxEigenvalue [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (hA_nonneg : ∀ i j : Fin n, 0 ≤ A i j) (hconn : IsConnectedAdj A)
    {w : Fin n → ℝ} (hw_nonneg : ∀ i : Fin n, 0 ≤ w i) (hw_ne : w ≠ 0)
    (hw_eig : A *ᵥ w = hA.maxEigenvalue • w) :
    ∀ i : Fin n, 0 < w i := by
  have hstep : ∀ {i j : Fin n}, (adjGraph A).Adj i j → w i = 0 → w j = 0 := by
    intro i j hadj hwi
    have hAij : 0 < A i j := by
      simp only [adjGraph_def, SimpleGraph.fromRel_adj] at hadj
      rcases hadj.2 with h | h
      · exact h.1
      · exact h.2
    have hsum0 : ∑ k : Fin n, A i k * w k = 0 := by
      have hrow := congrFun hw_eig i
      simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, hwi, mul_zero] at hrow
      exact hrow
    have hj_zero : A i j * w j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ mul_nonneg (hA_nonneg i k) (hw_nonneg k))).mp
        hsum0 j (Finset.mem_univ j)
    exact (mul_eq_zero.mp hj_zero).resolve_left hAij.ne'
  have hwalk : ∀ {i j : Fin n}, (adjGraph A).Walk i j → w i = 0 → w j = 0 := by
    intro i j p
    induction p with
    | nil => exact id
    | cons hadj _ ih => exact fun hi ↦ ih (hstep hadj hi)
  intro i
  refine lt_of_le_of_ne (hw_nonneg i) (Ne.symm fun hwi ↦ hw_ne ?_)
  ext j
  obtain ⟨p⟩ := hconn.preconnected i j
  exact hwalk p hwi

/-- A connected graph on $n \ge 2$ vertices has at least one positive-weight edge. -/
private lemma exists_pos_entry_of_isConnectedAdj (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hconn : IsConnectedAdj A) :
    ∃ i j : Fin n, 0 < A i j := by
  have hwalk : ∀ {u v : Fin n} (p : (adjGraph A).Walk u v), u ≠ v → ∃ k : Fin n, 0 < A u k := by
    intro u v p hne
    cases p with
    | nil => exact absurd rfl hne
    | @cons _ w _ hadj _ =>
      refine ⟨w, ?_⟩
      simp only [adjGraph_def, SimpleGraph.fromRel_adj] at hadj
      rcases hadj.2 with h | h
      · exact h.1
      · exact h.2
  let i₀ : Fin n := ⟨0, by omega⟩
  let j₀ : Fin n := ⟨1, by omega⟩
  have hne : i₀ ≠ j₀ := by simp [i₀, j₀, Fin.ext_iff]
  obtain ⟨p⟩ := hconn.preconnected i₀ j₀
  obtain ⟨k, hk⟩ := hwalk p hne
  exact ⟨i₀, k, hk⟩

/-- **Perron–Frobenius positivity for connected symmetric non-negative adjacency matrices**:
there exists a strictly positive unit $\lambda_1$-eigenvector $w$ of $A$, and when $n \ge 2$,
$\lambda_1 > 0$. -/
theorem exists_pos_eigenvector_maxEigenvalue [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (hA_nonneg : ∀ i j : Fin n, 0 ≤ A i j) (hconn : IsConnectedAdj A) :
    ∃ w : Fin n → ℝ,
      (∀ i : Fin n, 0 < w i) ∧ w ⬝ᵥ w = 1 ∧ A *ᵥ w = hA.maxEigenvalue • w := by
  obtain ⟨v, hv_norm, hv_eig⟩ := exists_unit_dotProduct_mulVec_eq_maxEigenvalue hA
  let w : Fin n → ℝ := fun i ↦ |v i|
  have hw_nonneg : ∀ i : Fin n, 0 ≤ w i := fun i ↦ abs_nonneg (v i)
  have hw_norm : w ⬝ᵥ w = 1 := by
    rw [← hv_norm]
    simp only [w, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ abs_mul_abs_self (v i)
  have hw_ne : w ≠ 0 := by
    intro hw0
    simp [hw0] at hw_norm
  have hge : hA.maxEigenvalue ≤ w ⬝ᵥ (A *ᵥ w) := by
    rw [← hv_eig]
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have habs : v i * (A i j * v j) ≤ |v i * (A i j * v j)| := le_abs_self _
    rwa [abs_mul, abs_mul, abs_of_nonneg (hA_nonneg i j)] at habs
  have hle : w ⬝ᵥ (A *ᵥ w) ≤ hA.maxEigenvalue := by
    simpa [hw_norm] using hA.dotProduct_le_maxEigenvalue_mul w
  have hw_ray : w ⬝ᵥ (A *ᵥ w) = hA.maxEigenvalue * (w ⬝ᵥ w) := by
    rw [hw_norm, mul_one]
    exact le_antisymm hle hge
  have hw_eig : A *ᵥ w = hA.maxEigenvalue • w :=
    mulVec_eq_maxEigenvalue_of_dotProduct_eq hA hw_ray
  exact ⟨w, pos_of_nonneg_eigenvector_maxEigenvalue hA hA_nonneg hconn hw_nonneg hw_ne hw_eig,
    hw_norm, hw_eig⟩

/-- For a connected symmetric non-negative adjacency matrix on $n \ge 2$ agents,
$\lambda_1 > 0$. -/
theorem maxEigenvalue_pos_of_isConnectedAdj [NeZero n] (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (hA_nonneg : ∀ i j : Fin n, 0 ≤ A i j) (hconn : IsConnectedAdj A) :
    0 < hA.maxEigenvalue := by
  obtain ⟨w, hw_pos, _, hw_eig⟩ := exists_pos_eigenvector_maxEigenvalue hA hA_nonneg hconn
  obtain ⟨i, j, hAij⟩ := exists_pos_entry_of_isConnectedAdj hn hconn
  have hrow : hA.maxEigenvalue * w i = ∑ k : Fin n, A i k * w k := by
    have h := congrFun hw_eig i
    simpa [mulVec, dotProduct] using h.symm
  have hpos : 0 < ∑ k : Fin n, A i k * w k :=
    lt_of_lt_of_le (mul_pos hAij (hw_pos j))
      (Finset.single_le_sum (fun k _ ↦ mul_nonneg (hA_nonneg i k) (hw_pos k).le)
        (Finset.mem_univ j))
  rw [← hrow] at hpos
  exact pos_of_mul_pos_left hpos (hw_pos i).le

/-- At or below the critical threshold $\lambda_1 \frac{\beta}{\delta} \le 1$ on a connected
network of $n \ge 2$ agents, the Lyapunov drift $\omega(x)$ is strictly negative at every nonzero
state $x \in [0, 1]^n \setminus \{0\}$. -/
private lemma sisDriftV_neg_of_ne_zero [NeZero n] (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (hA_nonneg : ∀ i j : Fin n, 0 ≤ A i j) (hconn : IsConnectedAdj A)
    {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ)
    (hcrit : hA.maxEigenvalue * (β / δ) ≤ 1)
    {x : Fin n → ℝ} (hx : x ∈ unitCube n) (hx_ne : x ≠ 0) :
    sisDriftV A β δ x < 0 := by
  rw [mem_unitCube] at hx
  have hβlam_le : β * hA.maxEigenvalue ≤ δ := by
    rw [← mul_div_assoc, div_le_one hδ, mul_comm] at hcrit
    exact hcrit
  have hle_zero : sisDriftV A β δ x ≤ 0 := by
    calc sisDriftV A β δ x
        ≤ 2 * (β * hA.maxEigenvalue - δ) * aggregateV x :=
          sisDriftV_le hA hA_nonneg hβ.le δ hx
      _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (aggregateV_nonneg x)
  refine lt_of_le_of_ne hle_zero fun hzero ↦ ?_
  have hn_pos : (0 : ℝ) < 2 / (n : ℝ) := div_pos two_pos (Nat.cast_pos.mpr (NeZero.pos n))
  rw [sisDriftV_def] at hzero
  have hinner0 :
      x ⬝ᵥ ((β • A - δ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x) -
        β * (x ⬝ᵥ ((Matrix.diagonal x * A) *ᵥ x)) = 0 :=
    (mul_eq_zero.mp hzero).resolve_left hn_pos.ne'
  have hq_le : x ⬝ᵥ ((β • A - δ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x) ≤ 0 := by
    have hq := quadratic_le_two_mul_maxEigenvalue_sub hA hβ.le δ x
    have h1 : 2 * (β * hA.maxEigenvalue - δ) * aggregateV x ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (aggregateV_nonneg x)
    exact nonpos_of_mul_nonpos_right (hq.trans h1) hn_pos
  have hcub_nonneg : 0 ≤ x ⬝ᵥ ((Matrix.diagonal x * A) *ᵥ x) :=
    dotProduct_diagonal_mul_mulVec_nonneg hA_nonneg fun i ↦ (hx i).1
  have hq0 : x ⬝ᵥ ((β • A - δ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x) = 0 := by
    nlinarith
  have hcub0 : x ⬝ᵥ ((Matrix.diagonal x * A) *ᵥ x) = 0 := by
    nlinarith
  have hx_dot_pos : 0 < x ⬝ᵥ x := by
    have hV_pos : 0 < aggregateV x :=
      lt_of_le_of_ne (aggregateV_nonneg x)
        (Ne.symm ((aggregateV_eq_zero_iff (NeZero.pos n)).not.mpr hx_ne))
    rw [aggregateV_eq_dotProduct] at hV_pos
    exact pos_of_mul_pos_right hV_pos (by positivity)
  have hray_eq : x ⬝ᵥ (A *ᵥ x) = hA.maxEigenvalue * (x ⬝ᵥ x) := by
    simp only [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul] at hq0
    have hray_le := hA.dotProduct_le_maxEigenvalue_mul x
    nlinarith
  have hx_eig : A *ᵥ x = hA.maxEigenvalue • x :=
    mulVec_eq_maxEigenvalue_of_dotProduct_eq hA hray_eq
  have hx_pos : ∀ i : Fin n, 0 < x i :=
    pos_of_nonneg_eigenvector_maxEigenvalue hA hA_nonneg hconn (fun i ↦ (hx i).1) hx_ne hx_eig
  obtain ⟨i, j, hAij⟩ := exists_pos_entry_of_isConnectedAdj hn hconn
  have hcub_pos : 0 < x ⬝ᵥ ((Matrix.diagonal x * A) *ᵥ x) := by
    rw [dotProduct_diagonal_mul_mulVec]
    have hterm : 0 < A i j * (x i) ^ 2 * x j := by
      have hi := hx_pos i
      have hj := hx_pos j
      positivity
    refine lt_of_lt_of_le hterm ?_
    calc A i j * (x i) ^ 2 * x j
        ≤ ∑ b : Fin n, A i b * (x i) ^ 2 * x b :=
          Finset.single_le_sum (f := fun b ↦ A i b * (x i) ^ 2 * x b)
            (fun b _ ↦ by
              have := hA_nonneg i b; have := (hx_pos b).le; positivity)
            (Finset.mem_univ j)
      _ ≤ ∑ a : Fin n, ∑ b : Fin n, A a b * (x a) ^ 2 * x b :=
          Finset.single_le_sum (f := fun a ↦ ∑ b : Fin n, A a b * (x a) ^ 2 * x b)
            (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ by
              have := hA_nonneg a b; have := (hx_pos b).le; positivity)
            (Finset.mem_univ i)
  linarith

private lemma continuous_aggregateV : Continuous (aggregateV (n := n)) := by
  have heq : aggregateV (n := n) = fun x ↦ (1 / (n : ℝ)) * ∑ i : Fin n, (x i) ^ 2 :=
    funext aggregateV_def
  rw [heq]
  exact continuous_const.mul (continuous_finsetSum _ fun i _ ↦ (continuous_apply i).pow 2)

private lemma continuous_sisDriftV (A : Matrix (Fin n) (Fin n) ℝ) (β δ : ℝ) :
    Continuous (sisDriftV A β δ) := by
  have heq : sisDriftV A β δ =
      fun x ↦ (2 / (n : ℝ)) * ∑ i : Fin n, x i * sisVectorField A β δ x i := by
    funext x
    rw [sisDriftV_eq_two_div_n_dotProduct, dotProduct]
  rw [heq]
  exact continuous_const.mul (continuous_finsetSum _ fun i _ ↦
    (continuous_apply i).mul
      ((continuous_apply i).comp (contDiff_sisVectorField A β δ).continuous))

/-- Along `sisFlow A β δ · x₀`, $V(\Phi_t(x_0))$ is non-increasing on $[0, \infty)$ whenever
$\lambda_1 \frac{\beta}{\delta} \le 1$. -/
private lemma aggregateV_sisFlow_antitone [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hA_nonneg : ∀ i j : Fin n, 0 ≤ A i j)
    {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 < δ)
    (hcrit : hA.maxEigenvalue * (β / δ) ≤ 1)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ unitCube n) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    aggregateV (sisFlow A β δ t x₀) ≤ aggregateV (sisFlow A β δ s x₀) := by
  have hβlam_le : β * hA.maxEigenvalue ≤ δ := by
    rw [← mul_div_assoc, div_le_one hδ, mul_comm] at hcrit
    exact hcrit
  let h : ℝ := t - s
  have hh : 0 ≤ h := sub_nonneg.mpr hst
  let y₀ : Fin n → ℝ := sisFlow A β δ s x₀
  have hy₀ : y₀ ∈ unitCube n := sisFlow_mem_unitCube hA_nonneg hβ hδ.le hx₀ s
  have hrew : sisFlow A β δ t x₀ = sisFlow A β δ h y₀ := by
    have : t = s + h := by ring
    rw [this, sisFlow_add hA_nonneg hβ hδ.le hx₀ hs hh]
  rw [hrew]
  let u : ℝ → ℝ := fun τ ↦ aggregateV (sisFlow A β δ τ y₀)
  let u' : ℝ → ℝ := fun τ ↦ sisDriftV A β δ (sisFlow A β δ τ y₀)
  have hflow_cont : ContinuousOn (fun τ ↦ sisFlow A β δ τ y₀) (Icc 0 h) :=
    (continuousOn_sisFlow hA_nonneg hβ hδ.le).comp
      (continuousOn_id.prodMk continuousOn_const) fun τ _ ↦ ⟨Set.mem_univ τ, hy₀⟩
  have hu_cont : ContinuousOn u (Icc 0 h) := continuous_aggregateV.comp_continuousOn hflow_cont
  have hu'_cont : ContinuousOn u' (Icc 0 h) :=
    (continuous_sisDriftV A β δ).comp_continuousOn hflow_cont
  have hu_deriv : ∀ τ ∈ Ioo 0 h, HasDerivAt u (u' τ) τ := fun τ hτ ↦
    hasDerivAt_aggregateV_along_sis
      (hasDerivAt_sisFlow_coord_of_pos hA_nonneg hβ hδ.le hy₀ hτ.1)
  have hu_bound : ∀ τ ∈ Ioo 0 h, u' τ ≤ 0 * u τ := fun τ _ ↦ by
    simp only [zero_mul]
    calc sisDriftV A β δ (sisFlow A β δ τ y₀)
        ≤ 2 * (β * hA.maxEigenvalue - δ) * aggregateV (sisFlow A β δ τ y₀) :=
          sisDriftV_le hA hA_nonneg hβ δ
            (mem_unitCube.mp (sisFlow_mem_unitCube hA_nonneg hβ hδ.le hy₀ τ))
      _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (aggregateV_nonneg _)
  have hint :
      IntervalIntegrable (fun τ ↦ (u' τ - 0 * u τ) * Real.exp (-0 * τ)) volume 0 h := by
    simp only [zero_mul, sub_zero, neg_zero, Real.exp_zero, mul_one]
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le hh]
  have hcomp := homogeneous_ode_comparison_of_Ioo hh hu_cont hu_deriv hu_bound hint
  simpa [u, sisFlow_zero hA_nonneg hβ hδ.le hy₀] using hcomp

/-- **Sharp Repaired Proposition 1 (Lajmanovich–Yorke 1976)** (`\label{prop:stability_epidemics}`,
`\label{eq:stability_condition_graph}`, `SIS.tex:139–144`): on a connected undirected network of
$n \ge 2$ agents with symmetric non-negative adjacency matrix $A$ and $\beta, \delta > 0$, the
disease-free equilibrium $x = 0$ is globally asymptotically stable on $[0, 1]^n$ (both
Lyapunov stable in $V$ and globally attractive for `sisFlow A β δ`) **if and only if**
$$\lambda_1 \frac{\beta}{\delta} \le 1.$$ -/
theorem prop_stability_epidemics_iff_le_one [NeZero n] (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (hA_nonneg : ∀ i j : Fin n, 0 ≤ A i j) (hconn : IsConnectedAdj A)
    {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) :
    ((∀ ε > 0, ∃ η > 0, ∀ x₀ ∈ unitCube n, aggregateV x₀ < η →
        ∀ t ≥ 0, aggregateV (sisFlow A β δ t x₀) < ε) ∧
      (∀ x₀ ∈ unitCube n, Tendsto (fun t ↦ sisFlow A β δ t x₀) atTop (𝓝 0))) ↔
    hA.maxEigenvalue * (β / δ) ≤ 1 := by
  constructor
  · rintro ⟨_, hattr⟩
    by_contra hnot
    push Not at hnot
    have hβlam_gt : δ < β * hA.maxEigenvalue := by
      rw [← mul_div_assoc, one_lt_div hδ, mul_comm] at hnot
      exact hnot
    have hlam_pos : 0 < hA.maxEigenvalue :=
      maxEigenvalue_pos_of_isConnectedAdj hn hA hA_nonneg hconn
    obtain ⟨w, hw_pos, hw_norm, hw_eig⟩ :=
      exists_pos_eigenvector_maxEigenvalue hA hA_nonneg hconn
    have hw_le_one : ∀ i : Fin n, w i ≤ 1 := by
      intro i
      have hsq : (w i) ^ 2 ≤ 1 := by
        rw [← hw_norm]
        simp only [dotProduct, sq]
        exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (w j)) (Finset.mem_univ i)
      nlinarith [hw_pos i]
    have hw_cube : w ∈ unitCube n := mem_unitCube.mpr fun i ↦ ⟨(hw_pos i).le, hw_le_one i⟩
    let ε : ℝ := (β * hA.maxEigenvalue - δ) / (2 * β * hA.maxEigenvalue)
    have hε_pos : 0 < ε := by positivity
    let γ : ℝ := (β * hA.maxEigenvalue - δ) / 2
    have hγ_pos : 0 < γ := div_pos (sub_pos.mpr hβlam_gt) two_pos
    have hγ_eq : β * hA.maxEigenvalue * (1 - ε) - δ = γ := by
      dsimp only [ε, γ]
      field_simp [hβ.ne', hlam_pos.ne']
      ring
    have hflow_lim : Tendsto (fun t ↦ sisFlow A β δ t w) atTop (𝓝 0) := hattr w hw_cube
    have hcoord_lim : ∀ i : Fin n, Tendsto (fun t ↦ sisFlow A β δ t w i) atTop (𝓝 0) :=
      tendsto_pi_nhds.mp hflow_lim
    have hev_all : ∀ᶠ t in atTop, ∀ i : Fin n, sisFlow A β δ t w i ≤ ε := by
      have hfin : ∀ i : Fin n, ∀ᶠ t in atTop, sisFlow A β δ t w i ≤ ε := fun i ↦
        (hcoord_lim i).eventually (Iic_mem_nhds hε_pos)
      exact eventually_all.mpr hfin
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hev_all
    let T : ℝ := max 0 T₀
    have hT_nonneg : 0 ≤ T := le_max_left 0 T₀
    have hT_le : ∀ t ≥ T, ∀ i : Fin n, sisFlow A β δ t w i ≤ ε := fun t ht ↦
      hT₀ t ((le_max_right 0 T₀).trans ht)
    -- Helper: linear functional `L(t) = w ⬝ᵥ sisFlow A β δ t w`
    let L : ℝ → ℝ := fun t ↦ w ⬝ᵥ sisFlow A β δ t w
    have hcont_dot : Continuous fun x : Fin n → ℝ ↦ w ⬝ᵥ x := by
      simp only [dotProduct]
      exact continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)
    have hL_lim : Tendsto L atTop (𝓝 0) := by
      have h0 : w ⬝ᵥ (0 : Fin n → ℝ) = 0 := by simp
      simpa [L, Function.comp_def, h0] using (hcont_dot.tendsto 0).comp hflow_lim
    have hA_symm : Aᵀ = A := isHermitian_iff_isSymm.mp hA
    have hdot_symm : ∀ x : Fin n → ℝ, w ⬝ᵥ (A *ᵥ x) = hA.maxEigenvalue * (w ⬝ᵥ x) := by
      intro x
      calc w ⬝ᵥ (A *ᵥ x) = (Aᵀ *ᵥ w) ⬝ᵥ x := by rw [dotProduct_mulVec, mulVec_transpose]
        _ = (A *ᵥ w) ⬝ᵥ x := by rw [hA_symm]
        _ = (hA.maxEigenvalue • w) ⬝ᵥ x := by rw [hw_eig]
        _ = hA.maxEigenvalue * (w ⬝ᵥ x) := by rw [smul_dotProduct, smul_eq_mul]
    have hL_deriv : ∀ {y₀ : Fin n → ℝ} (hy₀ : y₀ ∈ unitCube n) {τ : ℝ} (hτ : 0 < τ),
        HasDerivAt (fun s ↦ w ⬝ᵥ sisFlow A β δ s y₀)
          (w ⬝ᵥ sisVectorField A β δ (sisFlow A β δ τ y₀)) τ := by
      intro y₀ hy₀ τ hτ
      simp only [dotProduct]
      refine HasDerivAt.fun_sum fun i _ ↦ ?_
      exact (hasDerivAt_sisFlow_coord_of_pos hA_nonneg hβ.le hδ.le hy₀ hτ i).const_mul (w i)
    have hL_drift : ∀ {x : Fin n → ℝ} (hx : x ∈ unitCube n) {c : ℝ},
        (∀ i : Fin n, x i ≤ c) →
        (β * hA.maxEigenvalue * (1 - c) - δ) * (w ⬝ᵥ x) ≤ w ⬝ᵥ sisVectorField A β δ x := by
      intro x hx c hxc
      rw [mem_unitCube] at hx
      have hvec :
          w ⬝ᵥ sisVectorField A β δ x =
            (β * hA.maxEigenvalue - δ) * (w ⬝ᵥ x) -
              β * ∑ i : Fin n, w i * x i * (A *ᵥ x) i := by
        rw [sisVectorField_def, dotProduct_sub, sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec,
          dotProduct_sub, dotProduct_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul,
          smul_eq_mul, smul_eq_mul, hdot_symm x, ← mulVec_mulVec]
        have hdiag : w ⬝ᵥ (Matrix.diagonal x *ᵥ (A *ᵥ x)) =
            ∑ i : Fin n, w i * x i * (A *ᵥ x) i := by
          simp only [dotProduct, mulVec_diagonal]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hdiag]
        ring
      have hcub_le :
          ∑ i : Fin n, w i * x i * (A *ᵥ x) i ≤ c * (hA.maxEigenvalue * (w ⬝ᵥ x)) := by
        rw [← hdot_symm x, dotProduct, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hAx_nonneg : 0 ≤ (A *ᵥ x) i := by
          rw [mulVec, dotProduct]
          exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA_nonneg i j) (hx j).1
        have hwi : 0 ≤ w i * (A *ᵥ x) i := mul_nonneg (hw_pos i).le hAx_nonneg
        calc w i * x i * (A *ᵥ x) i = x i * (w i * (A *ᵥ x) i) := by ring
          _ ≤ c * (w i * (A *ᵥ x) i) := mul_le_mul_of_nonneg_right (hxc i) hwi
          _ = c * (w i * (A *ᵥ x) i) := rfl
      rw [hvec]
      have hβc := mul_le_mul_of_nonneg_left hcub_le hβ.le
      linarith
    -- Step 1: Lower bound `L T ≥ Real.exp (-δ * T) > 0`
    have hLT_pos : 0 < L T := by
      let u : ℝ → ℝ := fun τ ↦ -L τ
      let u' : ℝ → ℝ := fun τ ↦ -(w ⬝ᵥ sisVectorField A β δ (sisFlow A β δ τ w))
      have hflow_cont : ContinuousOn (fun τ ↦ sisFlow A β δ τ w) (Icc 0 T) :=
        (continuousOn_sisFlow hA_nonneg hβ.le hδ.le).comp
          (continuousOn_id.prodMk continuousOn_const) fun τ _ ↦ ⟨Set.mem_univ τ, hw_cube⟩
      have hu_cont : ContinuousOn u (Icc 0 T) := (hcont_dot.comp_continuousOn hflow_cont).neg
      have hu'_cont : ContinuousOn u' (Icc 0 T) :=
        ((hcont_dot.comp (contDiff_sisVectorField A β δ).continuous).comp_continuousOn
          hflow_cont).neg
      have hu_deriv : ∀ τ ∈ Ioo 0 T, HasDerivAt u (u' τ) τ := fun τ hτ ↦
        (hL_deriv hw_cube hτ.1).neg
      have hu_bound : ∀ τ ∈ Ioo 0 T, u' τ ≤ (-δ) * u τ := fun τ _ ↦ by
        have hmem := sisFlow_mem_unitCube hA_nonneg hβ.le hδ.le hw_cube τ
        have hlb := hL_drift hmem (c := 1) fun i ↦ (mem_unitCube.mp hmem i).2
        simp only [sub_self, mul_zero, zero_sub] at hlb
        dsimp only [u, u', L]
        linarith
      have hint : IntervalIntegrable (fun τ ↦ (u' τ - (-δ) * u τ) * Real.exp (-(-δ) * τ))
          volume 0 T := by
        apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le hT_nonneg]
        exact (hu'_cont.sub (continuousOn_const.mul hu_cont)).mul
          (Real.continuous_exp.comp (continuous_id.const_mul (-(-δ)))).continuousOn
      have hcomp := homogeneous_ode_comparison_of_Ioo hT_nonneg hu_cont hu_deriv hu_bound hint
      have hL0 : L 0 = 1 := by
        dsimp only [L]
        rw [sisFlow_zero hA_nonneg hβ.le hδ.le hw_cube, hw_norm]
      dsimp only [u] at hcomp
      rw [hL0] at hcomp
      linarith [Real.exp_pos (-δ * T)]
    -- Step 2: For all `t ≥ T`, `L t ≥ L T > 0`, contradicting `L t → 0`
    have hLT_le : ∀ t ≥ T, L T ≤ L t := by
      intro t ht
      let h : ℝ := t - T
      have hh : 0 ≤ h := sub_nonneg.mpr ht
      let y₀ : Fin n → ℝ := sisFlow A β δ T w
      have hy₀ : y₀ ∈ unitCube n := sisFlow_mem_unitCube hA_nonneg hβ.le hδ.le hw_cube T
      let u : ℝ → ℝ := fun τ ↦ -(w ⬝ᵥ sisFlow A β δ τ y₀)
      let u' : ℝ → ℝ := fun τ ↦ -(w ⬝ᵥ sisVectorField A β δ (sisFlow A β δ τ y₀))
      have hflow_cont : ContinuousOn (fun τ ↦ sisFlow A β δ τ y₀) (Icc 0 h) :=
        (continuousOn_sisFlow hA_nonneg hβ.le hδ.le).comp
          (continuousOn_id.prodMk continuousOn_const) fun τ _ ↦ ⟨Set.mem_univ τ, hy₀⟩
      have hu_cont : ContinuousOn u (Icc 0 h) := (hcont_dot.comp_continuousOn hflow_cont).neg
      have hu'_cont : ContinuousOn u' (Icc 0 h) :=
        ((hcont_dot.comp (contDiff_sisVectorField A β δ).continuous).comp_continuousOn
          hflow_cont).neg
      have hu_deriv : ∀ τ ∈ Ioo 0 h, HasDerivAt u (u' τ) τ := fun τ hτ ↦
        (hL_deriv hy₀ hτ.1).neg
      have hu_bound : ∀ τ ∈ Ioo 0 h, u' τ ≤ γ * u τ := fun τ hτ ↦ by
        have hmem := sisFlow_mem_unitCube hA_nonneg hβ.le hδ.le hy₀ τ
        have hε_le : ∀ i : Fin n, sisFlow A β δ τ y₀ i ≤ ε := by
          intro i
          have hadd := sisFlow_add hA_nonneg hβ.le hδ.le hw_cube hT_nonneg hτ.1.le
          rw [← hadd]
          exact hT_le (T + τ) (by linarith [hτ.1]) i
        have hlb := hL_drift hmem hε_le
        rw [hγ_eq] at hlb
        dsimp only [u, u']
        linarith
      have hint : IntervalIntegrable (fun τ ↦ (u' τ - γ * u τ) * Real.exp (-γ * τ))
          volume 0 h := by
        apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le hh]
        exact (hu'_cont.sub (continuousOn_const.mul hu_cont)).mul
          (Real.continuous_exp.comp (continuous_id.const_mul (-γ))).continuousOn
      have hcomp := homogeneous_ode_comparison_of_Ioo hh hu_cont hu_deriv hu_bound hint
      have hu0 : u 0 = -L T := by
        dsimp only [u, L, y₀]
        rw [sisFlow_zero hA_nonneg hβ.le hδ.le hy₀]
      have huh : u h = -L t := by
        dsimp only [u, L, y₀]
        have : t = T + h := by ring
        rw [this, sisFlow_add hA_nonneg hβ.le hδ.le hw_cube hT_nonneg hh]
      rw [hu0, huh] at hcomp
      have hexp_ge : 1 ≤ Real.exp (γ * h) := Real.one_le_exp (mul_nonneg hγ_pos.le hh)
      nlinarith
    have hle0 : L T ≤ 0 :=
      ge_of_tendsto hL_lim (eventually_atTop.mpr ⟨T, hLT_le⟩)
    linarith
  · intro hcrit
    refine ⟨?_, ?_⟩
    · intro ε hε
      refine ⟨ε, hε, fun x₀ hx₀ hx₀_lt t ht ↦ ?_⟩
      have hle := aggregateV_sisFlow_antitone hA hA_nonneg hβ.le hδ hcrit hx₀ le_rfl ht
      rw [sisFlow_zero hA_nonneg hβ.le hδ.le hx₀] at hle
      exact lt_of_le_of_lt hle hx₀_lt
    · intro x₀ hx₀
      have hV_lim : Tendsto (fun t ↦ aggregateV (sisFlow A β δ t x₀)) atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        let K : Set (Fin n → ℝ) := unitCube n ∩ {x | ε / 2 ≤ aggregateV x}
        have hK_compact : IsCompact K :=
          (isCompact_unitCube n).inter_right (isClosed_le continuous_const continuous_aggregateV)
        by_cases hK_empty : K = ∅
        · refine ⟨0, fun t _ ↦ ?_⟩
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (aggregateV_nonneg _)]
          have hnot : sisFlow A β δ t x₀ ∉ K := by simp [hK_empty]
          have hmem := sisFlow_mem_unitCube hA_nonneg hβ.le hδ.le hx₀ t
          have hlt : aggregateV (sisFlow A β δ t x₀) < ε / 2 := by
            by_contra hge
            push Not at hge
            exact hnot ⟨hmem, hge⟩
          linarith
        · obtain ⟨x_max, hx_max_mem, hx_max⟩ :=
            hK_compact.exists_isMaxOn (Set.nonempty_iff_ne_empty.mpr hK_empty)
              (continuous_sisDriftV A β δ).continuousOn
          have hx_max_ne : x_max ≠ 0 := by
            intro h0
            have hge : ε / 2 ≤ aggregateV x_max := hx_max_mem.2
            rw [h0, aggregateV_zero] at hge
            linarith
          have hdrift_neg : sisDriftV A β δ x_max < 0 :=
            sisDriftV_neg_of_ne_zero hn hA hA_nonneg hconn hβ hδ hcrit hx_max_mem.1 hx_max_ne
          let m : ℝ := -sisDriftV A β δ x_max
          have hm_pos : 0 < m := by linarith
          let T : ℝ := aggregateV x₀ / m + 1
          have hT_pos : 0 < T := by
            have : 0 ≤ aggregateV x₀ / m := div_nonneg (aggregateV_nonneg x₀) hm_pos.le
            linarith
          have hVT_lt : aggregateV (sisFlow A β δ T x₀) < ε / 2 := by
            by_contra hVT_ge
            push Not at hVT_ge
            let u : ℝ → ℝ := fun τ ↦ aggregateV (sisFlow A β δ τ x₀)
            let u' : ℝ → ℝ := fun τ ↦ sisDriftV A β δ (sisFlow A β δ τ x₀)
            have hflow_cont : ContinuousOn (fun τ ↦ sisFlow A β δ τ x₀) (Icc 0 T) :=
              (continuousOn_sisFlow hA_nonneg hβ.le hδ.le).comp
                (continuousOn_id.prodMk continuousOn_const) fun τ _ ↦ ⟨Set.mem_univ τ, hx₀⟩
            have hu_cont : ContinuousOn u (Icc 0 T) :=
              continuous_aggregateV.comp_continuousOn hflow_cont
            have hu'_cont : ContinuousOn u' (Icc 0 T) :=
              (continuous_sisDriftV A β δ).comp_continuousOn hflow_cont
            have hu_deriv : ∀ τ ∈ Ioo 0 T, HasDerivAt u (u' τ) τ := fun τ hτ ↦
              hasDerivAt_aggregateV_along_sis
                (hasDerivAt_sisFlow_coord_of_pos hA_nonneg hβ.le hδ.le hx₀ hτ.1)
            have hu_bound : ∀ τ ∈ Ioo 0 T, u' τ ≤ 0 * u τ + (-m) := fun τ hτ ↦ by
              simp only [zero_mul, zero_add]
              have hτ_ge : ε / 2 ≤ aggregateV (sisFlow A β δ τ x₀) :=
                hVT_ge.trans (aggregateV_sisFlow_antitone hA hA_nonneg hβ.le hδ hcrit hx₀
                  hτ.1.le hτ.2.le)
              have hmemK : sisFlow A β δ τ x₀ ∈ K :=
                ⟨sisFlow_mem_unitCube hA_nonneg hβ.le hδ.le hx₀ τ, hτ_ge⟩
              have hle : sisDriftV A β δ (sisFlow A β δ τ x₀) ≤ sisDriftV A β δ x_max :=
                hx_max hmemK
              dsimp only [u', m]
              linarith
            have hint : IntervalIntegrable (fun τ ↦ (u' τ - 0 * u τ) * Real.exp (-0 * τ))
                volume 0 T := by
              simp only [zero_mul, sub_zero, neg_zero, Real.exp_zero, mul_one]
              apply ContinuousOn.intervalIntegrable
              rwa [uIcc_of_le hT_pos.le]
            have hcomp :=
              linear_ode_comparison_exp_of_Ioo hT_pos.le hu_cont hu_deriv hu_bound hint
            simp only [neg_zero, zero_mul, Real.exp_zero, mul_one,
              intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hcomp
            have hu0 : u 0 = aggregateV x₀ := by
              dsimp only [u]; rw [sisFlow_zero hA_nonneg hβ.le hδ.le hx₀]
            rw [hu0] at hcomp
            have hmT : T * (-m) = -(aggregateV x₀ + m) := by
              dsimp only [T]
              field_simp [hm_pos.ne']
            rw [hmT] at hcomp
            linarith [aggregateV_nonneg (sisFlow A β δ T x₀)]
          refine ⟨T, fun t ht ↦ ?_⟩
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (aggregateV_nonneg _)]
          have hle := aggregateV_sisFlow_antitone hA hA_nonneg hβ.le hδ hcrit hx₀ hT_pos.le ht
          linarith
      rw [tendsto_pi_nhds]
      intro i
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
      have hsq_lim : Tendsto (fun t ↦ (sisFlow A β δ t x₀ i) ^ 2) atTop (𝓝 0) := by
        have hupper :
            Tendsto (fun t ↦ (n : ℝ) * aggregateV (sisFlow A β δ t x₀)) atTop (𝓝 0) := by
          simpa using hV_lim.const_mul (n : ℝ)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
          (Eventually.of_forall fun t ↦ sq_nonneg _)
          (Eventually.of_forall fun t ↦ ?_)
        rw [aggregateV_def, ← mul_assoc, mul_one_div_cancel hn_pos.ne', one_mul]
        exact Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
      have hsqrt : Tendsto (fun t ↦ Real.sqrt ((sisFlow A β δ t x₀ i) ^ 2)) atTop (𝓝 0) := by
        have h0 : Real.sqrt 0 = 0 := Real.sqrt_zero
        exact h0 ▸ (Real.continuous_sqrt.tendsto 0).comp hsq_lim
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt
        (Eventually.of_forall fun t ↦
          (mem_unitCube.mp (sisFlow_mem_unitCube hA_nonneg hβ.le hδ.le hx₀ t) i).1)
        (Eventually.of_forall fun t ↦ ?_)
      rw [Real.sqrt_sq (mem_unitCube.mp (sisFlow_mem_unitCube hA_nonneg hβ.le hδ.le hx₀ t) i).1]

/-- **Counterexample to the literal strict-inequality equivalence in Proposition 1**
(`\label{prop:stability_epidemics}`, `SIS.tex:139–144`): the strict inequality
$\lambda_1 \frac{\beta}{\delta} < 1$ is not necessary for global asymptotic stability of $x = 0$
on $[0, 1]^n$, as witnessed by the connected 2-agent network `twoNodeAdj` with $\beta = 1$ and
$\delta = 1$ (where $\lambda_1 \frac{\beta}{\delta} = 1$). -/
theorem prop_stability_epidemics_literal_counterexample :
    ¬ (∀ (n : ℕ) [NeZero n], 2 ≤ n →
      ∀ (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian),
        (∀ i j : Fin n, 0 ≤ A i j) → IsConnectedAdj A →
        ∀ β δ : ℝ, 0 < β → 0 < δ →
          (((∀ ε > 0, ∃ η > 0, ∀ x₀ ∈ unitCube n, aggregateV x₀ < η →
              ∀ t ≥ 0, aggregateV (sisFlow A β δ t x₀) < ε) ∧
            (∀ x₀ ∈ unitCube n, Tendsto (fun t ↦ sisFlow A β δ t x₀) atTop (𝓝 0))) ↔
           hA.maxEigenvalue * (β / δ) < 1)) := by
  intro h
  have hle : twoNodeAdj_isHermitian.maxEigenvalue * ((1 : ℝ) / 1) ≤ 1 := by
    rw [maxEigenvalue_twoNodeAdj]
    norm_num
  have hgas :=
    (prop_stability_epidemics_iff_le_one (n := 2) le_rfl twoNodeAdj_isHermitian
      twoNodeAdj_nonneg isConnectedAdj_twoNodeAdj zero_lt_one zero_lt_one).mpr hle
  have hlt :=
    (h 2 le_rfl twoNodeAdj twoNodeAdj_isHermitian twoNodeAdj_nonneg
      isConnectedAdj_twoNodeAdj 1 1 zero_lt_one zero_lt_one).mp hgas
  exact twoNode_critical_threshold_not_lt_one hlt

end SharpStabilityThreshold

end Papers.arxiv_2403_16727
