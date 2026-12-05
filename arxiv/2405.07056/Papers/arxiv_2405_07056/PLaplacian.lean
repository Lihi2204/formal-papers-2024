module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piero Deidda, Nicola Segala, Mario Putti,
   "Graph \({p}\)-Laplacian Eigenpairs as Saddle Points of a Family of Spectral Energy
   Functions", arXiv:2405.07056, https://arxiv.org/abs/2405.07056, DOI:
   https://doi.org/10.1137/24m1664769. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07056.Defs
public import PaperLib.Combinatorics.WeightedGraph.HardyRellich
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.NormPow

/-!
# Graph $p$-Laplacian, Eigenpairs, and $p$-Rayleigh Critical Points

This module formalizes the full-graph and Dirichlet graph $p$-Laplacian operators, incidence-matrix
representations, summation-by-parts and energy identities, eigenpair predicates, and Fréchet
calculus of the $p$-Rayleigh quotient from Section 2 of Deidda–Segala–Putti, *Graph
$p$-Laplacian Eigenpairs as Saddle Points of a
Family of Spectral Energy Functions* (`arXiv:2405.07056`,
`Main.tex`).

## Main declarations

- **Operators & incidence bridges (`\label{Def_p-lap}`, `\eqref{eq-p-L-dirichlet}`)**:
  `pLaplacianTotal`, `sum_mul_pLaplacianTotal_eq`, `pLaplacian`, `pLaplacian_eq_orientedIncidence`,
  `pLaplacian_eq_half_fullIncidence`, `dotProduct_pLaplacian_eq_sum`,
  `dotProduct_pLaplacian_eq_gradLpNormPow`.
- **Eigenpairs & Rayleigh calculus (`\eqref{explicit_plap_eig_eq}`)**:
  `IsPLaplacianEigenpair`, `IsPLaplacianEigenpair.pRayleigh_eq`,
  `IsPLaplacianEigenpair.eigenvalue_nonneg`, `hasFDerivAt_gradLpNormPow`,
  `hasFDerivAt_nodeLpNormPow`, `hasFDerivAt_pRayleigh`,
  `pRayleigh_critical_iff_isPLaplacianEigenpair`.

## Source correspondence

- `Main.tex:249-286` (`\label{Def_p-lap}`, `\eqref{eq-p-L-dirichlet}`,
  `\eqref{explicit_plap_eig_eq}`): graph $p$-Laplacian, Dirichlet eigenpair formulation, and
  variational characterization as critical points of `pRayleigh`.

## Formalization Notes

None.
-/

public section

open SimpleGraph
open scoped Matrix

namespace Papers.arxiv_2405_07056

section PLaplacian
variable {V : Type*}

private lemma mul_signedPow_sub_one {p t : ℝ} (hp : 0 < p) :
    t * WeightedGraph.signedPow (p - 1) t = |t| ^ p := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [Real.zero_rpow hp.ne']
  · rw [WeightedGraph.signedPow_def]
    calc t * (|t| ^ (p - 1 - 1) * t) = |t| ^ (p - 1 - 1) * |t| ^ (2 : ℝ) := by
          rw [mul_left_comm, ← sq, ← sq_abs, Real.rpow_two]
      _ = |t| ^ ((p - 1 - 1) + 2) := (Real.rpow_add (abs_pos.mpr ht) _ _).symm
      _ = |t| ^ p := by ring_nf

private lemma signedPow_mul (β c t : ℝ) : WeightedGraph.signedPow β (c * t) =
    WeightedGraph.signedPow β c * WeightedGraph.signedPow β t := by
  rw [WeightedGraph.signedPow_def, WeightedGraph.signedPow_def, WeightedGraph.signedPow_def,
    abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg t)]; ring

/-- The full-graph $p$-Laplacian `(Δ_p^{tot} f)(u)` on `V → ℝ`. -/
noncomputable def pLaplacianTotal [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ω : V → V → ℝ) (p : ℝ) (f : V → ℝ) (u : V) : ℝ :=
  ∑ v : V, if G.Adj u v then ω u v * WeightedGraph.signedPow (p - 1) (ω u v * (f u - f v)) else 0

lemma pLaplacianTotal_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ω : V → V → ℝ) (p : ℝ) (f : V → ℝ) (u : V) : pLaplacianTotal G ω p f u =
      ∑ v : V, if G.Adj u v then
        ω u v * WeightedGraph.signedPow (p - 1) (ω u v * (f u - f v)) else 0 := by rfl

lemma pLaplacianTotal_smul [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ω : V → V → ℝ) (p c : ℝ) (f : V → ℝ) (u : V) :
    pLaplacianTotal G ω p (c • f) u =
      WeightedGraph.signedPow (p - 1) c * pLaplacianTotal G ω p f u := by
  simp only [pLaplacianTotal_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_; split_ifs
  · rw [show ω u v * (c * f u - c * f v) = c * (ω u v * (f u - f v)) by ring, signedPow_mul]; ring
  · ring

/-- Summation-by-parts formula pairing `φ : V → ℝ` against `pLaplacianTotal G ω p f`. -/
theorem sum_mul_pLaplacianTotal_eq [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {ω : V → V → ℝ} (hω : ∀ x y, ω x y = ω y x) (p : ℝ) (φ f : V → ℝ) :
    (∑ u : V, φ u * pLaplacianTotal G ω p f u) =
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, if G.Adj u v then
        (φ u - φ v) * ω u v * WeightedGraph.signedPow (p - 1) (ω u v * (f u - f v)) else 0 := by
  let T (u v : V) : ℝ :=
    if G.Adj u v then ω u v * WeightedGraph.signedPow (p - 1) (ω u v * (f u - f v)) else 0
  have h1 : (∑ u : V, φ u * pLaplacianTotal G ω p f u) = ∑ u : V, ∑ v : V, φ u * T u v :=
    Finset.sum_congr rfl fun u _ ↦ by rw [pLaplacianTotal_def, Finset.mul_sum]
  have h2 : (∑ u : V, φ u * pLaplacianTotal G ω p f u) = ∑ u : V, ∑ v : V, -(φ v * T u v) := by
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_; dsimp [T]
    by_cases hadj : G.Adj u v
    · simp only [hadj, hadj.symm, ite_true, hω v u]
      rw [show ω u v * (f v - f u) = -(ω u v * (f u - f v)) by ring, WeightedGraph.signedPow_neg]
      ring
    · simp [hadj, show ¬ G.Adj v u from fun h ↦ hadj h.symm]
  have hdouble : (∑ u : V, φ u * pLaplacianTotal G ω p f u) +
      (∑ u : V, φ u * pLaplacianTotal G ω p f u) = ∑ u : V, ∑ v : V, if G.Adj u v then
        (φ u - φ v) * ω u v * WeightedGraph.signedPow (p - 1) (ω u v * (f u - f v)) else 0 := by
    conv_lhs => arg 1; rw [h1]
    conv_lhs => arg 2; rw [h2]
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ by dsimp [T]; split_ifs <;> ring
  linarith

/-- The Dirichlet graph $p$-Laplacian `(Δ_p f)(u)` on `InternalNode B → ℝ`. -/
noncomputable def pLaplacian [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set V)
    (ω : V → V → ℝ) (p : ℝ) (f : InternalNode B → ℝ) (u : InternalNode B) : ℝ :=
  ∑ v : V, if G.Adj u.1 v then
    ω u.1 v * WeightedGraph.signedPow (p - 1) (ω u.1 v * (extendZero B f u.1 - extendZero B f v))
  else 0

lemma pLaplacian_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set V)
    (ω : V → V → ℝ) (p : ℝ) (f : InternalNode B → ℝ) (u : InternalNode B) :
    pLaplacian G B ω p f u = ∑ v : V, if G.Adj u.1 v then
      ω u.1 v * WeightedGraph.signedPow (p - 1) (ω u.1 v * (extendZero B f u.1 - extendZero B f v))
    else 0 := by rfl

lemma pLaplacian_eq_pLaplacianTotal [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) (ω : V → V → ℝ) (p : ℝ) (f : InternalNode B → ℝ) (u : InternalNode B) :
    pLaplacian G B ω p f u = pLaplacianTotal G ω p (extendZero B f) u.1 := by rfl

lemma pLaplacian_smul [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set V)
    (ω : V → V → ℝ) (p c : ℝ) (f : InternalNode B → ℝ) (u : InternalNode B) :
    pLaplacian G B ω p (c • f) u = WeightedGraph.signedPow (p - 1) c * pLaplacian G B ω p f u := by
  rw [pLaplacian_eq_pLaplacianTotal, extendZero_smul, pLaplacianTotal_smul,
    ← pLaplacian_eq_pLaplacianTotal]

lemma pLaplacian_neg [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set V)
    (ω : V → V → ℝ) (p : ℝ) (f : InternalNode B → ℝ) (u : InternalNode B) :
    pLaplacian G B ω p (-f) u = -pLaplacian G B ω p f u := by
  have h := pLaplacian_smul G B ω p (-1) f u
  rwa [neg_one_smul, WeightedGraph.signedPow_neg, WeightedGraph.signedPow_def, abs_one,
    Real.one_rpow, one_mul, neg_one_mul] at h

private lemma edge_transpose_term {V : Type*} [DecidableEq V] {B : Set V} {ω : V → V → ℝ}
    (hω : ∀ x y, ω x y = ω y x) {p : ℝ} {f : InternalNode B → ℝ} {u : InternalNode B}
    {x y : V} (hne : x ≠ y) :
    ω x y * ((if u.1 = y then (1 : ℝ) else 0) - (if u.1 = x then 1 else 0)) *
      WeightedGraph.signedPow (p - 1) (ω x y * (extendZero B f y - extendZero B f x)) =
    (if u.1 = y then ω u.1 x * WeightedGraph.signedPow (p - 1)
        (ω u.1 x * (extendZero B f u.1 - extendZero B f x)) else 0) +
      (if u.1 = x then ω u.1 y * WeightedGraph.signedPow (p - 1)
        (ω u.1 y * (extendZero B f u.1 - extendZero B f y)) else 0) := by
  classical
  by_cases h2 : u.1 = y
  · have h1 : y ≠ x := hne.symm
    simp only [h2, h1, ite_true, ite_false, sub_zero, mul_one, add_zero, hω x y]
  · by_cases h1 : u.1 = x
    · simp only [h1, hne, ite_true, ite_false, zero_sub, zero_add, mul_neg, mul_one]
      rw [show ω x y * (extendZero B f y - extendZero B f x) =
          -(ω x y * (extendZero B f x - extendZero B f y)) by ring, WeightedGraph.signedPow_neg]
      ring
    · simp [h2, h1]

/-- Matrix-incidence formula `Δ_p f = ∇ᵀ (|∇ f|^{p-2} ⊙ ∇ f)` for any
orientation `D` of `G` and symmetric `ω`. -/
theorem pLaplacian_eq_orientedIncidence [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) {ω : V → V → ℝ} (hω : ∀ x y, ω x y = ω y x) {D : Digraph V}
    (hD : D.IsOrientationOf G) [DecidableRel D.Adj] (p : ℝ) (f : InternalNode B → ℝ)
    (u : InternalNode B) :
    pLaplacian G B ω p f u = ((orientedIncidenceMatrix G B ω D)ᵀ *ᵥ
      fun e ↦ WeightedGraph.signedPow (p - 1) (orientedIncidence G B ω D f e)) u := by
  classical
  let Φ (x y : V) : ℝ :=
    ω x y * WeightedGraph.signedPow (p - 1) (ω x y * (extendZero B f x - extendZero B f y))
  let A (x y : V) : ℝ := if D.Adj x y ∧ u.1 = y then Φ u.1 x else 0
  let C (x y : V) : ℝ := if D.Adj x y ∧ u.1 = x then Φ u.1 y else 0
  have hmat : ((orientedIncidenceMatrix G B ω D)ᵀ *ᵥ
        fun e ↦ WeightedGraph.signedPow (p - 1) (orientedIncidence G B ω D f e)) u =
      ∑ x : V, ∑ y : V, (A x y + C x y) := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_of_injective Subtype.val Subtype.val_injective
      (fun (e : {q : V × V // D.Adj q.1 q.2}) ↦ (orientedIncidenceMatrix G B ω D)ᵀ u e *
        WeightedGraph.signedPow (p - 1) (orientedIncidence G B ω D f e))
      (fun q : V × V ↦ A q.1 q.2 + C q.1 q.2)
      (fun q hq ↦ by simp [A, C, show ¬ D.Adj q.1 q.2 from fun hadj ↦ hq ⟨⟨q, hadj⟩, rfl⟩])
      (fun e ↦ by
        have hadj : G.Adj e.1.1 e.1.2 := hD.adj_of_adj e.2
        simp only [Matrix.transpose_apply, orientedIncidenceMatrix_apply,
          orientedIncidence_apply_of_isOrientationOf hD, fullIncidence_apply, hadj, ite_true]
        dsimp [A, C, Φ]; simp only [e.2, true_and]
        exact edge_transpose_term hω (G.ne_of_adj hadj)), Fintype.sum_prod_type]
  have hA : (∑ x : V, ∑ y : V, A x y) = ∑ v : V, if D.Adj v u.1 then Φ u.1 v else 0 :=
    Finset.sum_congr rfl fun x _ ↦ by
      rw [Finset.sum_eq_single_of_mem u.1 (Finset.mem_univ _)]
      · simp [A]
      · exact fun b _ hb ↦ by simp [A, hb.symm]
  have hC : (∑ x : V, ∑ y : V, C x y) = ∑ v : V, if D.Adj u.1 v then Φ u.1 v else 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_eq_single_of_mem u.1 (Finset.mem_univ _)]
    · simp [C]
    · exact fun b _ hb ↦ by simp [C, hb.symm]
  rw [hmat]; simp_rw [Finset.sum_add_distrib]; rw [hA, hC, ← Finset.sum_add_distrib, pLaplacian_def]
  refine Finset.sum_congr rfl fun v _ ↦ ?_; by_cases hadj : G.Adj u.1 v
  · rcases hD.adj_or_adj_of_adj hadj with huv | hvu
    · simp [hadj, huv, hD.isOriented.not_adj_symm huv, Φ]
    · simp [hadj, hD.isOriented.not_adj_symm hvu, hvu, Φ]
  · simp [hadj, show ¬ D.Adj u.1 v from fun h ↦ hadj (hD.adj_of_adj h),
      show ¬ D.Adj v u.1 from fun h ↦ hadj (hD.adj_of_adj h).symm]

/-- Full-incidence representation `Δ_p f = (1 / 2) * Kᵀ (|K f̄|^{p-2} ⊙ K f̄)`
(`\eqref{eq-p-L-dirichlet}`) at internal nodes. -/
theorem pLaplacian_eq_half_fullIncidence [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) {ω : V → V → ℝ} (hω : ∀ x y, ω x y = ω y x) (p : ℝ)
    (f : InternalNode B → ℝ) (u : InternalNode B) :
    pLaplacian G B ω p f u = (1 / 2 : ℝ) * ((fullIncidenceMatrix G ω)ᵀ *ᵥ
      fun e ↦ WeightedGraph.signedPow (p - 1) (fullIncidence ω (extendZero B f) e.1)) u.1 := by
  classical
  let Φ (x y : V) : ℝ :=
    ω x y * WeightedGraph.signedPow (p - 1) (ω x y * (extendZero B f x - extendZero B f y))
  let A (x y : V) : ℝ := if G.Adj x y ∧ u.1 = y then Φ u.1 x else 0
  let C (x y : V) : ℝ := if G.Adj x y ∧ u.1 = x then Φ u.1 y else 0
  have hmat : ((fullIncidenceMatrix G ω)ᵀ *ᵥ
        fun e ↦ WeightedGraph.signedPow (p - 1) (fullIncidence ω (extendZero B f) e.1)) u.1 =
      ∑ x : V, ∑ y : V, (A x y + C x y) := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_of_injective Subtype.val Subtype.val_injective
      (fun (e : {q : V × V // G.Adj q.1 q.2}) ↦ (fullIncidenceMatrix G ω)ᵀ u.1 e *
        WeightedGraph.signedPow (p - 1) (fullIncidence ω (extendZero B f) e.1))
      (fun q : V × V ↦ A q.1 q.2 + C q.1 q.2)
      (fun q hq ↦ by simp [A, C, show ¬ G.Adj q.1 q.2 from fun hadj ↦ hq ⟨⟨q, hadj⟩, rfl⟩])
      (fun e ↦ by
        rw [Matrix.transpose_apply, fullIncidenceMatrix_apply, fullIncidence_apply]
        dsimp [A, C, Φ]; simp only [e.2, true_and]; exact edge_transpose_term hω (G.ne_of_adj e.2)),
      Fintype.sum_prod_type]
  have hA : (∑ x : V, ∑ y : V, A x y) = pLaplacian G B ω p f u := by
    rw [pLaplacian_def]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_eq_single_of_mem u.1 (Finset.mem_univ _)]
    · simp [A, Φ, adj_comm]
    · exact fun b _ hb ↦ by simp [A, hb.symm]
  have hC : (∑ x : V, ∑ y : V, C x y) = pLaplacian G B ω p f u := by
    rw [Finset.sum_comm, pLaplacian_def]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_eq_single_of_mem u.1 (Finset.mem_univ _)]
    · simp [C, Φ]
    · exact fun b _ hb ↦ by simp [C, hb.symm]
  rw [hmat]; simp_rw [Finset.sum_add_distrib]; rw [hA, hC]; ring

/-- Bilinear edge pairing identity for the Dirichlet graph $p$-Laplacian. -/
theorem dotProduct_pLaplacian_eq_sum [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) [Fintype (InternalNode B)] {ω : V → V → ℝ} (hω : ∀ x y, ω x y = ω y x)
    (p : ℝ) (g f : InternalNode B → ℝ) :
    g ⬝ᵥ pLaplacian G B ω p f = (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, if G.Adj u v then
      (extendZero B g u - extendZero B g v) * ω u v *
        WeightedGraph.signedPow (p - 1) (ω u v * (extendZero B f u - extendZero B f v)) else 0 := by
  have hsum : (g ⬝ᵥ pLaplacian G B ω p f) =
      ∑ u : V, extendZero B g u * pLaplacianTotal G ω p (extendZero B f) u := by
    rw [dotProduct, Fintype.sum_of_injective Subtype.val Subtype.val_injective
      _ (fun u ↦ extendZero B g u * pLaplacianTotal G ω p (extendZero B f) u)
      (fun u hu ↦ by simp [show u ∈ B from by by_contra hnb; exact hu ⟨⟨u, hnb⟩, rfl⟩])
      (fun u ↦ by rw [extendZero_apply_coe, pLaplacian_eq_pLaplacianTotal])]
  rw [hsum, sum_mul_pLaplacianTotal_eq G hω p (extendZero B g) (extendZero B f)]

/-- Energy identity for the graph $p$-Laplacian (`p > 0`): `f ⬝ᵥ Δ_p f = ‖∇ f‖_p^p`. -/
theorem dotProduct_pLaplacian_eq_gradLpNormPow [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (B : Set V) [Fintype (InternalNode B)] {ω : V → V → ℝ}
    (hω : ∀ x y, ω x y = ω y x) {p : ℝ} (hp : 0 < p) (f : InternalNode B → ℝ) :
    f ⬝ᵥ pLaplacian G B ω p f = gradLpNormPow G B ω p f := by
  rw [dotProduct_pLaplacian_eq_sum G B hω p f f, gradLpNormPow_eq_half_sum_adj G B hω p f]
  congr 1; refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_; split_ifs
  · rw [show (extendZero B f u - extendZero B f v) * ω u v *
        WeightedGraph.signedPow (p - 1) (ω u v * (extendZero B f u - extendZero B f v)) =
      (ω u v * (extendZero B f u - extendZero B f v)) *
        WeightedGraph.signedPow (p - 1) (ω u v * (extendZero B f u - extendZero B f v)) by ring,
      mul_signedPow_sub_one hp]
  · rfl

/-- Dirichlet graph $p$-Laplacian eigenpair predicate (`\eqref{explicit_plap_eig_eq}`): `f ≠ 0` and
`(Δ_p f)(u) = lam * signedPow (p - 1) (f u)` for all `u : InternalNode B`. -/
def IsPLaplacianEigenpair [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set V)
    (ω : V → V → ℝ) (p lam : ℝ) (f : InternalNode B → ℝ) : Prop :=
  f ≠ 0 ∧ ∀ u : InternalNode B,
    pLaplacian G B ω p f u = lam * WeightedGraph.signedPow (p - 1) (f u)

lemma isPLaplacianEigenpair_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set V)
    (ω : V → V → ℝ) (p lam : ℝ) (f : InternalNode B → ℝ) :
    IsPLaplacianEigenpair G B ω p lam f = (f ≠ 0 ∧ ∀ u : InternalNode B,
      pLaplacian G B ω p f u = lam * WeightedGraph.signedPow (p - 1) (f u)) := by rfl

@[simp, grind =] lemma isPLaplacianEigenpair_iff [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (B : Set V) (ω : V → V → ℝ) (p lam : ℝ) (f : InternalNode B → ℝ) :
    IsPLaplacianEigenpair G B ω p lam f ↔ (f ≠ 0 ∧ ∀ u : InternalNode B,
      pLaplacian G B ω p f u = lam * WeightedGraph.signedPow (p - 1) (f u)) := by rfl

lemma IsPLaplacianEigenpair.ne_zero [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {B : Set V} {ω : V → V → ℝ} {p lam : ℝ} {f : InternalNode B → ℝ}
    (hf : IsPLaplacianEigenpair G B ω p lam f) : f ≠ 0 := hf.1

lemma IsPLaplacianEigenpair.eq [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {B : Set V} {ω : V → V → ℝ} {p lam : ℝ} {f : InternalNode B → ℝ}
    (hf : IsPLaplacianEigenpair G B ω p lam f) (u : InternalNode B) :
    pLaplacian G B ω p f u = lam * WeightedGraph.signedPow (p - 1) (f u) := hf.2 u

lemma IsPLaplacianEigenpair.smul [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {B : Set V} {ω : V → V → ℝ} {p lam : ℝ} {f : InternalNode B → ℝ}
    (hf : IsPLaplacianEigenpair G B ω p lam f) {c : ℝ} (hc : c ≠ 0) :
    IsPLaplacianEigenpair G B ω p lam (c • f) := by
  refine ⟨smul_ne_zero hc hf.ne_zero, fun u ↦ ?_⟩
  rw [pLaplacian_smul, hf.eq u, Pi.smul_apply, smul_eq_mul, signedPow_mul]; ring

lemma IsPLaplacianEigenpair.neg [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {B : Set V} {ω : V → V → ℝ} {p lam : ℝ} {f : InternalNode B → ℝ}
    (hf : IsPLaplacianEigenpair G B ω p lam f) : IsPLaplacianEigenpair G B ω p lam (-f) := by
  simpa using hf.smul (c := -1) (by norm_num)

/-- Every graph $p$-Laplacian eigenpair `(lam, f)` satisfies `pRayleigh G B ω p f = lam`. -/
theorem IsPLaplacianEigenpair.pRayleigh_eq [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {B : Set V} {ω : V → V → ℝ} (hω : ∀ x y, ω x y = ω y x)
    {p : ℝ} (hp : 0 < p) {lam : ℝ} {f : InternalNode B → ℝ}
    (hf : IsPLaplacianEigenpair G B ω p lam f) : pRayleigh G B ω p f = lam := by
  classical
  have hdot : f ⬝ᵥ pLaplacian G B ω p f = lam * nodeLpNormPow B p f := by
    rw [dotProduct, nodeLpNormPow_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [hf.eq u, ← mul_assoc, mul_comm (f u) lam, mul_assoc, mul_signedPow_sub_one hp]
  rw [pRayleigh_def, ← dotProduct_pLaplacian_eq_gradLpNormPow G B hω hp f, hdot,
    mul_div_cancel_right₀ _ ((nodeLpNormPow_pos_iff hp).mpr hf.ne_zero).ne']

/-- Every graph $p$-Laplacian eigenvalue is nonnegative when `ω` is symmetric and `0 < p`. -/
theorem IsPLaplacianEigenpair.eigenvalue_nonneg [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {B : Set V} {ω : V → V → ℝ} (hω : ∀ x y, ω x y = ω y x)
    {p : ℝ} (hp : 0 < p) {lam : ℝ} {f : InternalNode B → ℝ}
    (hf : IsPLaplacianEigenpair G B ω p lam f) : 0 ≤ lam := by
  rw [← hf.pRayleigh_eq hω hp]; exact pRayleigh_nonneg G B ω p f

private noncomputable def extendCoordCLM {V : Type*} (B : Set V) (v : V) :
    (InternalNode B → ℝ) →L[ℝ] ℝ := by
  classical
  exact if h : v ∈ B then 0
    else ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : InternalNode B ↦ ℝ) ⟨v, h⟩

private lemma extendCoordCLM_apply {V : Type*} (B : Set V) (v : V) (f : InternalNode B → ℝ) :
    extendCoordCLM B v f = extendZero B f v := by
  classical
  dsimp [extendCoordCLM]; split_ifs with hv <;> simp [hv]

private lemma hasFDerivAt_abs_rpow_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) {p : ℝ} (hp : 1 < p) (f : E) :
    HasFDerivAt (fun g : E ↦ |L g| ^ p) ((p * WeightedGraph.signedPow (p - 1) (L f)) • L) f := by
  have h1 : HasDerivAt (fun x : ℝ ↦ |x| ^ p)
      (p * WeightedGraph.signedPow (p - 1) (L f)) (L f) := by
    have hd := hasDerivAt_abs_rpow (L f) hp
    rwa [show p * |L f| ^ (p - 2) * L f = p * WeightedGraph.signedPow (p - 1) (L f) by
      rw [WeightedGraph.signedPow_def]; ring_nf] at hd
  exact h1.comp_hasFDerivAt f L.hasFDerivAt

/-- Fréchet derivative of `gradLpNormPow G B ω p` on `InternalNode B → ℝ` for `1 < p`. -/
theorem hasFDerivAt_gradLpNormPow [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (B : Set V) [Fintype (InternalNode B)] {ω : V → V → ℝ}
    (hω : ∀ x y, ω x y = ω y x) {p : ℝ} (hp : 1 < p) (f : InternalNode B → ℝ) :
    HasFDerivAt (gradLpNormPow G B ω p)
      (∑ u : InternalNode B, (p * pLaplacian G B ω p f u) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : InternalNode B ↦ ℝ) u) f := by
  classical
  let L : V × V → (InternalNode B → ℝ) →L[ℝ] ℝ := fun e ↦
    ω e.1 e.2 • (extendCoordCLM B e.2 - extendCoordCLM B e.1)
  have hL : ∀ e f', L e f' = fullIncidence ω (extendZero B f') e := fun e f' ↦ by
    simp [L, extendCoordCLM_apply, fullIncidence_apply]
  have hfun : gradLpNormPow G B ω p = fun g ↦
      (1 / 2 : ℝ) * ∑ e : {q : V × V // G.Adj q.1 q.2}, |L e.1 g| ^ p := by
    ext g; rw [gradLpNormPow_eq_half_fullIncidence G B hω p g]; simp [hL]
  have hsum : HasFDerivAt (gradLpNormPow G B ω p)
      ((1 / 2 : ℝ) • ∑ e : {q : V × V // G.Adj q.1 q.2},
        (p * WeightedGraph.signedPow (p - 1) (L e.1 f)) • L e.1) f := by
    rw [hfun]
    exact (HasFDerivAt.fun_sum fun e _ ↦ hasFDerivAt_abs_rpow_clm (L e.1) hp f).const_mul (1 / 2)
  refine hsum.congr_fderiv ?_; ext h
  simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, hL, fullIncidence_apply]
  let g (q : V × V) : ℝ := p * WeightedGraph.signedPow (p - 1)
    (ω q.1 q.2 * (extendZero B f q.2 - extendZero B f q.1)) *
    (ω q.1 q.2 * (extendZero B h q.2 - extendZero B h q.1))
  have hdot : (∑ u : InternalNode B, p * pLaplacian G B ω p f u * h u) =
      p * (h ⬝ᵥ pLaplacian G B ω p f) := by
    rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ by ring
  rw [hdot, dotProduct_pLaplacian_eq_sum G B hω p h f, Fintype.sum_of_injective Subtype.val
    Subtype.val_injective (fun e : {q : V × V // G.Adj q.1 q.2} ↦ g e.1)
    (fun q : V × V ↦ if G.Adj q.1 q.2 then g q else 0)
    (fun q hq ↦ by simp [show ¬ G.Adj q.1 q.2 from fun hadj ↦ hq ⟨⟨q, hadj⟩, rfl⟩])
    (fun e ↦ by simp [e.2]), Fintype.sum_prod_type]
  have hinner : (∑ x : V, ∑ y : V, if G.Adj x y then g (x, y) else 0) = p * ∑ x : V, ∑ y : V,
      if G.Adj x y then (extendZero B h x - extendZero B h y) * ω x y *
        WeightedGraph.signedPow (p - 1) (ω x y * (extendZero B f x - extendZero B f y)) else 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_; split_ifs
    · dsimp [g]; rw [show ω x y * (extendZero B f y - extendZero B f x) =
        -(ω x y * (extendZero B f x - extendZero B f y)) by ring, WeightedGraph.signedPow_neg]
      ring
    · ring
  rw [hinner]; ring

/-- Fréchet derivative of `nodeLpNormPow B p` on `InternalNode B → ℝ` for `1 < p`. -/
theorem hasFDerivAt_nodeLpNormPow [Fintype V] (B : Set V) [Fintype (InternalNode B)]
    {p : ℝ} (hp : 1 < p) (f : InternalNode B → ℝ) :
    HasFDerivAt (nodeLpNormPow B p)
      (∑ u : InternalNode B, (p * WeightedGraph.signedPow (p - 1) (f u)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : InternalNode B ↦ ℝ) u) f := by
  have hfun : nodeLpNormPow B p = fun g : InternalNode B → ℝ ↦ ∑ u : InternalNode B,
      |(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : InternalNode B ↦ ℝ) u) g| ^ p := by
    ext g; rw [nodeLpNormPow_eq_sum]; rfl
  rw [hfun]; exact HasFDerivAt.fun_sum fun u _ ↦
    hasFDerivAt_abs_rpow_clm (ContinuousLinearMap.proj (R := ℝ) u) hp f

/-- Explicit Fréchet derivative of `pRayleigh G B ω p` (`Main.tex:249-258`) at any `f ≠ 0` for
`1 < p`. -/
theorem hasFDerivAt_pRayleigh [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (B : Set V) [Fintype (InternalNode B)] {ω : V → V → ℝ}
    (hω : ∀ x y, ω x y = ω y x) {p : ℝ} (hp : 1 < p) {f : InternalNode B → ℝ} (hf : f ≠ 0) :
    HasFDerivAt (pRayleigh G B ω p)
      ((nodeLpNormPow B p f)⁻¹ •
        ((∑ u : InternalNode B, (p * pLaplacian G B ω p f u) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : InternalNode B ↦ ℝ) u) -
          pRayleigh G B ω p f •
            ∑ u : InternalNode B, (p * WeightedGraph.signedPow (p - 1) (f u)) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : InternalNode B ↦ ℝ) u)) f := by
  have hden_ne := ((nodeLpNormPow_pos_iff (zero_lt_one.trans hp)).mpr hf).ne'
  have hprod := (hasFDerivAt_gradLpNormPow G B hω hp f).fun_mul
    ((hasDerivAt_inv hden_ne).comp_hasFDerivAt f (hasFDerivAt_nodeLpNormPow B hp f))
  have hfun : (fun g ↦ gradLpNormPow G B ω p g * ((fun y ↦ y⁻¹) ∘ nodeLpNormPow B p) g) =
      pRayleigh G B ω p := by
    ext g; simp only [pRayleigh_def, div_eq_mul_inv, Function.comp_apply]
  rw [hfun] at hprod
  refine hprod.congr_fderiv ?_; ext h
  simp only [add_apply, smul_apply, sub_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Function.comp_apply, pRayleigh_def]
  field_simp [hden_ne]; ring

/-- Critical points of `pRayleigh` on `{f | f ≠ 0}` coincide with $p$-Laplacian eigenpairs. -/
theorem pRayleigh_critical_iff_isPLaplacianEigenpair [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set V) {ω : V → V → ℝ}
    (hω : ∀ x y, ω x y = ω y x) {p : ℝ} (hp : 1 < p) {f : InternalNode B → ℝ} (hf : f ≠ 0) :
    HasFDerivAt (pRayleigh G B ω p) (0 : (InternalNode B → ℝ) →L[ℝ] ℝ) f ↔
      IsPLaplacianEigenpair G B ω p (pRayleigh G B ω p f) f := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hden_pos : 0 < nodeLpNormPow B p f := (nodeLpNormPow_pos_iff hp0).mpr hf
  let Dg : (InternalNode B → ℝ) →L[ℝ] ℝ := ∑ u : InternalNode B, (p * pLaplacian G B ω p f u) •
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : InternalNode B ↦ ℝ) u
  let Dn : (InternalNode B → ℝ) →L[ℝ] ℝ :=
    ∑ u : InternalNode B, (p * WeightedGraph.signedPow (p - 1) (f u)) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : InternalNode B ↦ ℝ) u
  let Dr : (InternalNode B → ℝ) →L[ℝ] ℝ := (nodeLpNormPow B p f)⁻¹ • (Dg - pRayleigh G B ω p f • Dn)
  have hderiv : HasFDerivAt (pRayleigh G B ω p) Dr f := hasFDerivAt_pRayleigh G B hω hp hf
  constructor
  · intro hzero; refine ⟨hf, fun u ↦ ?_⟩
    have heval := congrArg (fun L : (InternalNode B → ℝ) →L[ℝ] ℝ ↦ L (Pi.single u 1))
      (hderiv.unique hzero)
    simp only [Dr, Dg, Dn, smul_apply, sub_apply, zero_apply, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq'] at heval
    simp only [Finset.mem_univ, ite_true] at heval
    have hlin : (nodeLpNormPow B p f)⁻¹ * p *
        (pLaplacian G B ω p f u - pRayleigh G B ω p f * WeightedGraph.signedPow (p - 1) (f u)) =
        0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_left
      (mul_ne_zero (inv_ne_zero hden_pos.ne') hp0.ne'))
  · intro heig; have hclm : Dr = 0 := by
      ext h; simp only [Dr, Dg, Dn, smul_apply, sub_apply, zero_apply, FunLike.coe_sum,
        Finset.sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      have hsum : (∑ u : InternalNode B, p * pLaplacian G B ω p f u * h u) =
          pRayleigh G B ω p f *
            ∑ u : InternalNode B, p * WeightedGraph.signedPow (p - 1) (f u) * h u := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [heig.eq u]; ring
      rw [hsum]; ring
    rwa [← hclm]

end PLaplacian

end Papers.arxiv_2405_07056
