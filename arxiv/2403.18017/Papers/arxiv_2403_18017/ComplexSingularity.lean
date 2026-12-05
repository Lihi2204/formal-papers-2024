module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Cavoretto, F. Dell'Accio, A. De Rossi,
   A. Sommariva, M. Vianello, "Nonsingularity of unsymmetric Kansa matrices: random collocation
   by MultiQuadrics and Inverse MultiQuadrics", arXiv:2403.18017 (v1),
   https://arxiv.org/abs/2403.18017. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18017.RadialBasisLaplacian
public import Papers.arxiv_2403_18017.BoundaryUnisolvence
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Bordered Laplace Expansion, Complex Branch-Point Singularities, and Non-Vanishing

Cofactor expansion of the augmented Kansa determinant, complex continuation of MultiQuadric (MQ)
and Inverse MultiQuadric (IMQ) collocation determinants along lines in $\mathbb{R}^d$, branch-point
singularity analysis at $z = \pm i / \varepsilon$, and deterministic non-vanishing on nonempty open
sets $\Omega \subset \mathbb{R}^d$, following Cavoretto, Dell'Accio, De Rossi, Sommariva, and
Vianello (`arXiv:2403.18017v1`), under standard Lean axioms.

## Main declarations

* `kansaAlpha`, `kansaBeta`, `kansaAlphaSubspace`, `kansaBetaUnaugmentedSubspace`,
  `kansaBetaSubspace`, `det_augmentedKansaMatrix_snoc_eq_quadratic`,
  `kansaAlpha_mem_kansaAlphaSubspace`, `kansaBeta_mem_kansaBetaSubspace`,
  `errata_kansaBeta_not_mem_unaugmented_imq_dim_two`.
* `complexQuadricArg`, `complexPowerQuadricOnLine`, `complexLaplacianPowerQuadricOnLine`,
  `analyticAt_complexPowerQuadricOnLine_I_div`,
  `analyticAt_complexLaplacianPowerQuadricOnLine_I_div`, `complexKansaClearedPole_mq`,
  `complexKansaClearedPole_imq`, `eq_zero_on_imag_Ioo_of_analyticOnNhd_complexKansaStripRect`.
* `exists_mem_det_augmentedKansaMatrix_snoc_mq_ne_zero`,
  `exists_mem_det_augmentedKansaMatrix_snoc_imq_ne_zero`,
  `exists_mem_det_augmentedKansaMatrix_zero_mq_ne_zero`,
  `exists_mem_det_augmentedKansaMatrix_zero_imq_ne_zero`.

## Source correspondence

* Section 2, Proof of Theorem 1, `\eqref{delta}`--`\eqref{alpha-beta}` (lines 234--245):
  `kansaAlpha`, `kansaBeta`, `det_augmentedKansaMatrix_snoc_eq_quadratic`,
  `kansaAlpha_mem_kansaAlphaSubspace`, `kansaBeta_mem_kansaBetaSubspace`.
* Section 2, Proof of Theorem 1, `\eqref{deltaMQ}`--`\eqref{deltaIMQ}` (lines 246--301):
  `complexQuadricArg`, `complexPowerQuadricOnLine`, `complexLaplacianPowerQuadricOnLine`,
  `complexKansaClearedPole_mq`, `complexKansaClearedPole_imq`, and the four non-vanishing theorems.

## Formalization Notes

1. **Constant cofactor term in $\beta(P)$ (`arXiv:2403.18017v1`, line 243)**: row-$(n+1)$ expansion
   includes the constant diagonal cofactor $c \det(K_n)$, omitted from line 243; see
   `errata_kansaBeta_not_mem_unaugmented_imq_dim_two` and `kansaBetaSubspace`.
2. **Base-step transition $n = 0 \to 1$ (`arXiv:2403.18017v1`, lines 234--245)**: `\eqref{delta}`
   requires $n \ge 1$; for $n = 0$, pivoting on $Q_0$ gives a mixed singularity formalized in
   `exists_mem_det_augmentedKansaMatrix_zero_mq_ne_zero` and `..._zero_imq_ne_zero`.
-/

public section
namespace Papers.arxiv_2403_18017
open Filter InnerProductSpace Laplacian Matrix Set
open scoped Topology Matrix RealInnerProductSpace

/-! ### 1. General Bordered Matrix Adjugate Expansion -/

private theorem det_fromBlocks_unit_border {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (u v : ι → R) (c : R) :
    (Matrix.fromBlocks A (Matrix.of fun i (_ : Unit) ↦ v i)
      (Matrix.of fun (_ : Unit) j ↦ u j) (Matrix.single () () c)).det =
      c * A.det - ∑ r : ι, ∑ s : ι, u r * A.adjugate r s * v s := by
  let M : Matrix (ι ⊕ Unit) (ι ⊕ Unit) R := Matrix.fromBlocks A (Matrix.of fun i (_ : Unit) ↦ v i)
    (Matrix.of fun (_ : Unit) j ↦ u j) (Matrix.single () () c)
  change M.det = c * A.det - ∑ r : ι, ∑ s : ι, u r * A.adjugate r s * v s
  rw [Matrix.det_eq_sum_mul_adjugate_row M (Sum.inr ()), Fintype.sum_sum_type,
    @Finset.univ_unique Unit _, Finset.sum_singleton]
  have hlast_diag : M (Sum.inr ()) (Sum.inr ()) = c := by simp [M]
  have hlast_adj : M.adjugate (Sum.inr ()) (Sum.inr ()) = A.det := by
    rw [Matrix.adjugate_apply]
    have hupd : M.updateRow (Sum.inr ()) (Pi.single (Sum.inr ()) 1) =
        Matrix.fromBlocks A (Matrix.of fun i (_ : Unit) ↦ v i) 0 (1 : Matrix Unit Unit R) := by
      ext r s; rcases r with i | ⟨⟩ <;> rcases s with j | ⟨⟩ <;> simp [M, Matrix.updateRow_apply]
    rw [hupd, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
  have hlast_row : ∀ r : ι, M (Sum.inr ()) (Sum.inl r) = u r := fun r ↦ by simp [M]
  have hoff_adj : ∀ r : ι, M.adjugate (Sum.inl r) (Sum.inr ()) =
      -∑ s : ι, A.adjugate r s * v s := fun r ↦ by
    rw [Matrix.adjugate_apply]
    let B : Matrix (ι ⊕ Unit) (ι ⊕ Unit) R := M.updateRow (Sum.inr ()) (Pi.single (Sum.inl r) 1)
    change B.det = -∑ s : ι, A.adjugate r s * v s
    rw [Matrix.det_eq_sum_mul_adjugate_col B (Sum.inr ()), Fintype.sum_sum_type,
      @Finset.univ_unique Unit _, Finset.sum_singleton]
    have hB_inr : B (Sum.inr ()) (Sum.inr ()) = 0 := by simp [B, Matrix.updateRow_apply]
    have hB_inl : ∀ s : ι, B (Sum.inl s) (Sum.inr ()) = v s := fun s ↦ by
      simp [B, M, Matrix.updateRow_apply]
    have hB_adj : ∀ s : ι, B.adjugate (Sum.inr ()) (Sum.inl s) = -A.adjugate r s := fun s ↦ by
      rw [Matrix.adjugate_apply, Matrix.adjugate_apply]
      let τ : Equiv.Perm (ι ⊕ Unit) := Equiv.swap (Sum.inl s) (Sum.inr ())
      have hsign : (Equiv.Perm.sign τ : R) = -1 := by simp [τ]
      have hsub : (B.updateRow (Sum.inl s) (Pi.single (Sum.inr ()) 1)).submatrix τ id =
          Matrix.fromBlocks (A.updateRow s (Pi.single r 1))
            (Matrix.of fun i (_ : Unit) ↦ if i = s then 0 else v i) 0 (1 : Matrix Unit Unit R) := by
        ext x y; rcases x with i | ⟨⟩
        · by_cases his : i = s
          · subst his; rcases y with j | ⟨⟩ <;>
              simp [τ, Equiv.swap_apply_left, B, M, Matrix.updateRow_apply, Pi.single_apply]
          · have hτ : τ (Sum.inl i) = Sum.inl i :=
              Equiv.swap_apply_of_ne_of_ne (by simp [his]) (by simp)
            rcases y with j | ⟨⟩ <;> simp [hτ, B, M, Matrix.updateRow_apply, his]
        · rcases y with j | ⟨⟩ <;> simp [τ, Equiv.swap_apply_right, B, M, Matrix.updateRow_apply]
      have hperm := Matrix.det_permute τ (B.updateRow (Sum.inl s) (Pi.single (Sum.inr ()) 1))
      rw [hsub, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one, hsign, neg_one_mul] at hperm
      linear_combination hperm
    simp only [hB_inr, zero_mul, add_zero, hB_inl, hB_adj, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hlast_diag, hlast_adj, add_comm]; simp only [hlast_row, hoff_adj, sub_eq_add_neg]
  congr 1; rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [mul_neg, neg_inj, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private def splitLastInlEquiv (N m : ℕ) : (Fin (N + 1) ⊕ Fin m) ≃ ((Fin N ⊕ Fin m) ⊕ Unit) where
  toFun
    | Sum.inl i => Fin.lastCases (Sum.inr ()) (fun i₀ ↦ Sum.inl (Sum.inl i₀)) i
    | Sum.inr k => Sum.inl (Sum.inr k)
  invFun
    | Sum.inl (Sum.inl i₀) => Sum.inl i₀.castSucc
    | Sum.inl (Sum.inr k) => Sum.inr k
    | Sum.inr () => Sum.inl (Fin.last N)
  left_inv
    | Sum.inl i => Fin.lastCases (by simp) (fun _ ↦ by simp) i
    | Sum.inr _ => rfl
  right_inv y := by rcases y with (i₀ | k) | ⟨⟩ <;> simp

/-- General bordered expansion of `(augmentedKansaMatrix φ P_int Q_bdry P).det`. -/
theorem det_augmentedKansaMatrix_eq_adjugate_sum {d n m : ℕ} (φ : ℝ → ℝ)
    (P_int : Fin n → EuclideanSpace ℝ (Fin d)) (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d))
    (P : EuclideanSpace ℝ (Fin d)) :
    (augmentedKansaMatrix φ P_int Q_bdry P).det =
      Δ (radialBasis φ (0 : EuclideanSpace ℝ (Fin d))) 0 * (kansaMatrix φ P_int Q_bdry).det -
        ∑ r : Fin n ⊕ Fin m, ∑ s : Fin n ⊕ Fin m,
          Sum.elim (fun j ↦ Δ (radialBasis φ (P_int j)) P)
            (fun k ↦ Δ (radialBasis φ (Q_bdry k)) P) r *
          (kansaMatrix φ P_int Q_bdry).adjugate r s *
          Sum.elim (fun i ↦ Δ (radialBasis φ (P_int i)) P)
            (fun h ↦ radialBasis φ (Q_bdry h) P) s := by
  let e := splitLastInlEquiv n m
  let u := Sum.elim (fun j ↦ Δ (radialBasis φ (P_int j)) P)
    (fun k ↦ Δ (radialBasis φ (Q_bdry k)) P)
  let v := Sum.elim (fun i ↦ Δ (radialBasis φ (P_int i)) P)
    (fun h ↦ radialBasis φ (Q_bdry h) P)
  have hreind : Matrix.reindex e e (augmentedKansaMatrix φ P_int Q_bdry P) =
      Matrix.fromBlocks (kansaMatrix φ P_int Q_bdry) (Matrix.of fun i (_ : Unit) ↦ v i)
        (Matrix.of fun (_ : Unit) j ↦ u j)
        (Matrix.single () () (Δ (radialBasis φ (0 : EuclideanSpace ℝ (Fin d))) 0)) := by
    ext x y; rcases x with (i₀ | h) | ⟨⟩ <;> rcases y with (j₀ | k) | ⟨⟩ <;>
      simp [e, splitLastInlEquiv, u, v]
  rw [← Matrix.det_reindex_self e (augmentedKansaMatrix φ P_int Q_bdry P), hreind,
    det_fromBlocks_unit_border]
private theorem adjugate_kansaMatrix_snoc_last_last {d n m : ℕ} (φ : ℝ → ℝ)
    (P_prev : Fin n → EuclideanSpace ℝ (Fin d)) (P_last : EuclideanSpace ℝ (Fin d))
    (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d)) :
    (kansaMatrix φ (Fin.snoc P_prev P_last) Q_bdry).adjugate
      (Sum.inl (Fin.last n)) (Sum.inl (Fin.last n)) = (kansaMatrix φ P_prev Q_bdry).det := by
  let e := splitLastInlEquiv n m; let K := kansaMatrix φ (Fin.snoc P_prev P_last) Q_bdry
  have hadj : K.adjugate (Sum.inl (Fin.last n)) (Sum.inl (Fin.last n)) =
      (Matrix.reindex e e K).adjugate (Sum.inr ()) (Sum.inr ()) := by
    rw [Matrix.adjugate_reindex, Matrix.reindex_apply, Matrix.submatrix_apply]
    simp [e, splitLastInlEquiv]
  rw [hadj, Matrix.adjugate_apply]
  have hupd : (Matrix.reindex e e K).updateRow (Sum.inr ()) (Pi.single (Sum.inr ()) 1) =
      Matrix.fromBlocks (kansaMatrix φ P_prev Q_bdry)
        (Matrix.of fun i (_ : Unit) ↦ K (e.symm (Sum.inl i)) (Sum.inl (Fin.last n)))
        0 (1 : Matrix Unit Unit ℝ) := by
    ext x y; rcases x with (i₀ | h) | ⟨⟩ <;> rcases y with (j₀ | k) | ⟨⟩ <;>
      simp [K, e, splitLastInlEquiv, Matrix.updateRow_apply]
  rw [hupd, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

/-! ### 2. Cofactor Functions `kansaAlpha`, `kansaBeta`, Subspaces, and Span Counterexample -/

private noncomputable def kansaPrevRowEval {d n m : ℕ} (φ : ℝ → ℝ)
    (P_prev : Fin n → EuclideanSpace ℝ (Fin d))
    (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d)) (P : EuclideanSpace ℝ (Fin d)) :
    Fin (n + 1) ⊕ Fin m → ℝ
  | Sum.inl j => Fin.lastCases 0 (fun j₀ ↦ Δ (radialBasis φ (P_prev j₀)) P) j
  | Sum.inr k => Δ (radialBasis φ (Q_bdry k)) P
private noncomputable def kansaPrevColEval {d n m : ℕ} (φ : ℝ → ℝ)
    (P_prev : Fin n → EuclideanSpace ℝ (Fin d))
    (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d)) (P : EuclideanSpace ℝ (Fin d)) :
    Fin (n + 1) ⊕ Fin m → ℝ
  | Sum.inl i => Fin.lastCases 0 (fun i₀ ↦ Δ (radialBasis φ (P_prev i₀)) P) i
  | Sum.inr h => radialBasis φ (Q_bdry h) P

/-- Linear cofactor coefficient $\alpha(P)$ in `augmentedKansaMatrix`. -/
noncomputable def kansaAlpha {d n m : ℕ} (φ : ℝ → ℝ)
    (P_prev : Fin n → EuclideanSpace ℝ (Fin d)) (P_last : EuclideanSpace ℝ (Fin d))
    (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d)) (P : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -(∑ s, (kansaMatrix φ (Fin.snoc P_prev P_last) Q_bdry).adjugate (Sum.inl (Fin.last n)) s *
        kansaPrevColEval φ P_prev Q_bdry P s +
    ∑ r, (kansaMatrix φ (Fin.snoc P_prev P_last) Q_bdry).adjugate r (Sum.inl (Fin.last n)) *
        kansaPrevRowEval φ P_prev Q_bdry P r)
theorem kansaAlpha_def {d n m : ℕ} (φ : ℝ → ℝ)
    (P_prev : Fin n → EuclideanSpace ℝ (Fin d)) (P_last : EuclideanSpace ℝ (Fin d))
    (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d)) (P : EuclideanSpace ℝ (Fin d)) :
    kansaAlpha φ P_prev P_last Q_bdry P =
      -(∑ s : Fin (n + 1) ⊕ Fin m,
          (kansaMatrix φ (Fin.snoc P_prev P_last) Q_bdry).adjugate (Sum.inl (Fin.last n)) s *
            Sum.elim (Fin.lastCases 0 fun i₀ ↦ Δ (radialBasis φ (P_prev i₀)) P)
              (fun h ↦ radialBasis φ (Q_bdry h) P) s +
        ∑ r : Fin (n + 1) ⊕ Fin m,
          (kansaMatrix φ (Fin.snoc P_prev P_last) Q_bdry).adjugate r (Sum.inl (Fin.last n)) *
            Sum.elim (Fin.lastCases 0 fun j₀ ↦ Δ (radialBasis φ (P_prev j₀)) P)
              (fun k ↦ Δ (radialBasis φ (Q_bdry k)) P) r) := by
  simp only [kansaAlpha]; congr 2 <;> refine Finset.sum_congr rfl fun x _ ↦ ?_ <;>
    rcases x with _ | _ <;> rfl

/-- Constant-plus-quadratic cofactor remainder $\beta(P)$ in `augmentedKansaMatrix`. -/
noncomputable def kansaBeta {d n m : ℕ} (φ : ℝ → ℝ)
    (P_prev : Fin n → EuclideanSpace ℝ (Fin d)) (P_last : EuclideanSpace ℝ (Fin d))
    (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d)) (P : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Δ (radialBasis φ (0 : EuclideanSpace ℝ (Fin d))) 0 *
      (kansaMatrix φ (Fin.snoc P_prev P_last) Q_bdry).det -
    ∑ r, ∑ s, kansaPrevRowEval φ P_prev Q_bdry P r *
      (kansaMatrix φ (Fin.snoc P_prev P_last) Q_bdry).adjugate r s *
      kansaPrevColEval φ P_prev Q_bdry P s
theorem kansaBeta_def {d n m : ℕ} (φ : ℝ → ℝ)
    (P_prev : Fin n → EuclideanSpace ℝ (Fin d)) (P_last : EuclideanSpace ℝ (Fin d))
    (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d)) (P : EuclideanSpace ℝ (Fin d)) :
    kansaBeta φ P_prev P_last Q_bdry P =
      Δ (radialBasis φ (0 : EuclideanSpace ℝ (Fin d))) 0 *
          (kansaMatrix φ (Fin.snoc P_prev P_last) Q_bdry).det -
        ∑ r : Fin (n + 1) ⊕ Fin m, ∑ s : Fin (n + 1) ⊕ Fin m,
          Sum.elim (Fin.lastCases 0 fun j₀ ↦ Δ (radialBasis φ (P_prev j₀)) P)
            (fun k ↦ Δ (radialBasis φ (Q_bdry k)) P) r *
          (kansaMatrix φ (Fin.snoc P_prev P_last) Q_bdry).adjugate r s *
          Sum.elim (Fin.lastCases 0 fun i₀ ↦ Δ (radialBasis φ (P_prev i₀)) P)
            (fun h ↦ radialBasis φ (Q_bdry h) P) s := by
  simp only [kansaBeta]; congr 1
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  rcases r with _ | _ <;> rcases s with _ | _ <;> rfl

/-- Generator subspace $\mathrm{span}_{\mathbb{R}}\{\Delta \phi_{P_j}, \psi_k, \Delta \psi_k\}$. -/
noncomputable def kansaAlphaSubspace {d n m : ℕ} (φ : ℝ → ℝ)
    (P_prev : Fin n → EuclideanSpace ℝ (Fin d)) (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ) :=
  Submodule.span ℝ ({f | ∃ j : Fin n, f = Δ (radialBasis φ (P_prev j))} ∪
    {f | ∃ k : Fin m, f = radialBasis φ (Q_bdry k)} ∪
    {f | ∃ k : Fin m, f = Δ (radialBasis φ (Q_bdry k))})
theorem kansaAlphaSubspace_def {d n m : ℕ} (φ : ℝ → ℝ)
    (P_prev : Fin n → EuclideanSpace ℝ (Fin d)) (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d)) :
    kansaAlphaSubspace φ P_prev Q_bdry = Submodule.span ℝ
      ({f | ∃ j : Fin n, f = Δ (radialBasis φ (P_prev j))} ∪
        {f | ∃ k : Fin m, f = radialBasis φ (Q_bdry k)} ∪
        {f | ∃ k : Fin m, f = Δ (radialBasis φ (Q_bdry k))}) := by rfl

/-- Unaugmented quadratic product subspace without the constant function $1$. -/
noncomputable def kansaBetaUnaugmentedSubspace {d n m : ℕ} (φ : ℝ → ℝ)
    (P_prev : Fin n → EuclideanSpace ℝ (Fin d)) (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ) :=
  Submodule.span ℝ
    ({f | ∃ i j, f = fun P ↦ Δ (radialBasis φ (P_prev i)) P * Δ (radialBasis φ (P_prev j)) P} ∪
      {f | ∃ i h, f = fun P ↦ Δ (radialBasis φ (P_prev i)) P * Δ (radialBasis φ (Q_bdry h)) P} ∪
      {f | ∃ k i, f = fun P ↦ radialBasis φ (Q_bdry k) P * Δ (radialBasis φ (P_prev i)) P} ∪
      {f | ∃ k h, f = fun P ↦ radialBasis φ (Q_bdry k) P * Δ (radialBasis φ (Q_bdry h)) P})
theorem kansaBetaUnaugmentedSubspace_def {d n m : ℕ} (φ : ℝ → ℝ)
    (P_prev : Fin n → EuclideanSpace ℝ (Fin d)) (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d)) :
    kansaBetaUnaugmentedSubspace φ P_prev Q_bdry = Submodule.span ℝ
      ({f | ∃ i j, f = fun P ↦ Δ (radialBasis φ (P_prev i)) P * Δ (radialBasis φ (P_prev j)) P} ∪
        {f | ∃ i h, f = fun P ↦ Δ (radialBasis φ (P_prev i)) P * Δ (radialBasis φ (Q_bdry h)) P} ∪
        {f | ∃ k i, f = fun P ↦ radialBasis φ (Q_bdry k) P * Δ (radialBasis φ (P_prev i)) P} ∪
        {f | ∃ k h, f = fun P ↦ radialBasis φ (Q_bdry k) P * Δ (radialBasis φ (Q_bdry h)) P}) := by
  rfl

/-- Repaired cofactor subspace adjoining the constant function $1$. -/
noncomputable def kansaBetaSubspace {d n m : ℕ} (φ : ℝ → ℝ)
    (P_prev : Fin n → EuclideanSpace ℝ (Fin d)) (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ) :=
  Submodule.span ℝ ({(1 : EuclideanSpace ℝ (Fin d) → ℝ)} ∪
    ({f | ∃ i j, f = fun P ↦ Δ (radialBasis φ (P_prev i)) P * Δ (radialBasis φ (P_prev j)) P} ∪
      {f | ∃ i h, f = fun P ↦ Δ (radialBasis φ (P_prev i)) P * Δ (radialBasis φ (Q_bdry h)) P} ∪
      {f | ∃ k i, f = fun P ↦ radialBasis φ (Q_bdry k) P * Δ (radialBasis φ (P_prev i)) P} ∪
      {f | ∃ k h, f = fun P ↦ radialBasis φ (Q_bdry k) P * Δ (radialBasis φ (Q_bdry h)) P}))
theorem kansaBetaSubspace_def {d n m : ℕ} (φ : ℝ → ℝ)
    (P_prev : Fin n → EuclideanSpace ℝ (Fin d)) (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d)) :
    kansaBetaSubspace φ P_prev Q_bdry = Submodule.span ℝ ({(1 : EuclideanSpace ℝ (Fin d) → ℝ)} ∪
      ({f | ∃ i j, f = fun P ↦ Δ (radialBasis φ (P_prev i)) P * Δ (radialBasis φ (P_prev j)) P} ∪
        {f | ∃ i h, f = fun P ↦ Δ (radialBasis φ (P_prev i)) P * Δ (radialBasis φ (Q_bdry h)) P} ∪
        {f | ∃ k i, f = fun P ↦ radialBasis φ (Q_bdry k) P * Δ (radialBasis φ (P_prev i)) P} ∪
        {f | ∃ k h, f = fun P ↦ radialBasis φ (Q_bdry k) P * Δ (radialBasis φ (Q_bdry h)) P})) := by
  rfl

/-- **Quadratic Laplace cofactor expansion of the augmented Kansa determinant**. -/
theorem det_augmentedKansaMatrix_snoc_eq_quadratic {d n m : ℕ} (φ : ℝ → ℝ)
    (P_prev : Fin n → EuclideanSpace ℝ (Fin d)) (P_last : EuclideanSpace ℝ (Fin d))
    (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d)) (P : EuclideanSpace ℝ (Fin d)) :
    (augmentedKansaMatrix φ (Fin.snoc P_prev P_last) Q_bdry P).det =
      -(kansaMatrix φ P_prev Q_bdry).det * (Δ (radialBasis φ P_last) P) ^ 2 +
        kansaAlpha φ P_prev P_last Q_bdry P * Δ (radialBasis φ P_last) P +
        kansaBeta φ P_prev P_last Q_bdry P := by
  let P_snoc : Fin (n + 1) → EuclideanSpace ℝ (Fin d) := Fin.snoc P_prev P_last
  let K := kansaMatrix φ P_snoc Q_bdry; let L : Fin (n + 1) ⊕ Fin m := Sum.inl (Fin.last n)
  let t : ℝ := Δ (radialBasis φ P_last) P
  let u₀ := kansaPrevRowEval φ P_prev Q_bdry P; let v₀ := kansaPrevColEval φ P_prev Q_bdry P
  have hu_split : ∀ r : Fin (n + 1) ⊕ Fin m,
      Sum.elim (fun j ↦ Δ (radialBasis φ (P_snoc j)) P)
        (fun k ↦ Δ (radialBasis φ (Q_bdry k)) P) r = u₀ r + (if r = L then t else 0) := fun r ↦ by
    rcases r with j | k
    · refine Fin.lastCases (by simp [P_snoc, u₀, kansaPrevRowEval, L, t]) (fun j₀ ↦ ?_) j
      simp [P_snoc, u₀, kansaPrevRowEval, L, Fin.castSucc_ne_last]
    · simp [u₀, kansaPrevRowEval, L]
  have hv_split : ∀ s : Fin (n + 1) ⊕ Fin m,
      Sum.elim (fun i ↦ Δ (radialBasis φ (P_snoc i)) P)
        (fun h ↦ radialBasis φ (Q_bdry h) P) s = v₀ s + (if s = L then t else 0) := fun s ↦ by
    rcases s with i | h
    · refine Fin.lastCases (by simp [P_snoc, v₀, kansaPrevColEval, L, t]) (fun i₀ ↦ ?_) i
      simp [P_snoc, v₀, kansaPrevColEval, L, Fin.castSucc_ne_last]
    · simp [v₀, kansaPrevColEval, L]
  have hexpand : ∀ r s : Fin (n + 1) ⊕ Fin m,
      (u₀ r + (if r = L then t else 0)) * K.adjugate r s * (v₀ s + (if s = L then t else 0)) =
      u₀ r * K.adjugate r s * v₀ s + (if s = L then u₀ r * K.adjugate r L * t else 0) +
        (if r = L then K.adjugate L s * v₀ s * t else 0) +
        (if r = L then (if s = L then K.adjugate L L * t ^ 2 else 0) else 0) := fun r s ↦ by
    by_cases hr : r = L <;> by_cases hs : s = L
    · subst hr; subst hs; simp; ring
    · subst hr; simp [hs]; ring
    · subst hs; simp [hr]; ring
    · simp [hr, hs]
  have hsum : (∑ r, ∑ s, Sum.elim (fun j ↦ Δ (radialBasis φ (P_snoc j)) P)
      (fun k ↦ Δ (radialBasis φ (Q_bdry k)) P) r * K.adjugate r s *
      Sum.elim (fun i ↦ Δ (radialBasis φ (P_snoc i)) P) (fun h ↦ radialBasis φ (Q_bdry h) P) s) =
      (∑ r, ∑ s, u₀ r * K.adjugate r s * v₀ s) + (∑ r, u₀ r * K.adjugate r L) * t +
        (∑ s, K.adjugate L s * v₀ s) * t + K.adjugate L L * t ^ 2 := by
    simp_rw [hu_split, hv_split, hexpand, Finset.sum_add_distrib]; congr 3
    · rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
    · rw [Finset.sum_comm, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
    · simp
  change (augmentedKansaMatrix φ P_snoc Q_bdry P).det = _
  rw [det_augmentedKansaMatrix_eq_adjugate_sum]
  change Δ (radialBasis φ (0 : EuclideanSpace ℝ (Fin d))) 0 * K.det - _ =
    -(kansaMatrix φ P_prev Q_bdry).det * t ^ 2 + kansaAlpha φ P_prev P_last Q_bdry P * t +
      kansaBeta φ P_prev P_last Q_bdry P
  rw [hsum, show K.adjugate L L = (kansaMatrix φ P_prev Q_bdry).det from
    adjugate_kansaMatrix_snoc_last_last φ P_prev P_last Q_bdry]; simp only [kansaAlpha, kansaBeta]
  rw [show (∑ r, u₀ r * K.adjugate r L) = ∑ r, K.adjugate r L * u₀ r from
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]; ring

/-- Membership of `kansaAlpha φ P_prev P_last Q_bdry` in `kansaAlphaSubspace φ P_prev Q_bdry`. -/
theorem kansaAlpha_mem_kansaAlphaSubspace {d n m : ℕ} (φ : ℝ → ℝ)
    (P_prev : Fin n → EuclideanSpace ℝ (Fin d)) (P_last : EuclideanSpace ℝ (Fin d))
    (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d)) :
    kansaAlpha φ P_prev P_last Q_bdry ∈ kansaAlphaSubspace φ P_prev Q_bdry := by
  let S := kansaAlphaSubspace φ P_prev Q_bdry
  let K := kansaMatrix φ (Fin.snoc P_prev P_last) Q_bdry
  have hcol : ∀ s, (fun P ↦ kansaPrevColEval φ P_prev Q_bdry P s) ∈ S := fun s ↦ by
    rcases s with i | h
    · refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
      · simp only [kansaPrevColEval, Fin.lastCases_last]; exact S.zero_mem
      · simp only [kansaPrevColEval, Fin.lastCases_castSucc]
        exact Submodule.subset_span (Or.inl (Or.inl ⟨i₀, rfl⟩))
    · exact Submodule.subset_span (Or.inl (Or.inr ⟨h, rfl⟩))
  have hrow : ∀ r, (fun P ↦ kansaPrevRowEval φ P_prev Q_bdry P r) ∈ S := fun r ↦ by
    rcases r with j | k
    · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
      · simp only [kansaPrevRowEval, Fin.lastCases_last]; exact S.zero_mem
      · simp only [kansaPrevRowEval, Fin.lastCases_castSucc]
        exact Submodule.subset_span (Or.inl (Or.inl ⟨j₀, rfl⟩))
    · exact Submodule.subset_span (Or.inr ⟨k, rfl⟩)
  have hfun : kansaAlpha φ P_prev P_last Q_bdry =
      -(∑ s, K.adjugate (Sum.inl (Fin.last n)) s • (fun P ↦ kansaPrevColEval φ P_prev Q_bdry P s) +
        ∑ r, K.adjugate r (Sum.inl (Fin.last n)) •
          (fun P ↦ kansaPrevRowEval φ P_prev Q_bdry P r)) := by
    ext P; simp [kansaAlpha, K, Pi.smul_apply, smul_eq_mul]
  rw [hfun]; exact S.neg_mem (S.add_mem (S.sum_mem fun s _ ↦ S.smul_mem _ (hcol s))
    (S.sum_mem fun r _ ↦ S.smul_mem _ (hrow r)))

/-- Membership of `kansaBeta φ P_prev P_last Q_bdry` in `kansaBetaSubspace φ P_prev Q_bdry`. -/
theorem kansaBeta_mem_kansaBetaSubspace {d n m : ℕ} (φ : ℝ → ℝ)
    (P_prev : Fin n → EuclideanSpace ℝ (Fin d)) (P_last : EuclideanSpace ℝ (Fin d))
    (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d)) :
    kansaBeta φ P_prev P_last Q_bdry ∈ kansaBetaSubspace φ P_prev Q_bdry := by
  let S := kansaBetaSubspace φ P_prev Q_bdry
  let K := kansaMatrix φ (Fin.snoc P_prev P_last) Q_bdry
  have hprod : ∀ r s,
      (fun P ↦ kansaPrevRowEval φ P_prev Q_bdry P r * kansaPrevColEval φ P_prev Q_bdry P s) ∈ S :=
    fun r s ↦ by
      rcases r with j | k <;> rcases s with i | h
      · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j <;> refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
        · simp only [kansaPrevRowEval, Fin.lastCases_last, zero_mul]; exact S.zero_mem
        · simp only [kansaPrevRowEval, Fin.lastCases_last, zero_mul]; exact S.zero_mem
        · simp only [kansaPrevColEval, Fin.lastCases_last, mul_zero]; exact S.zero_mem
        · simp only [kansaPrevRowEval, kansaPrevColEval, Fin.lastCases_castSucc]
          exact Submodule.subset_span (Or.inr (Or.inl (Or.inl (Or.inl ⟨j₀, i₀, rfl⟩))))
      · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
        · simp only [kansaPrevRowEval, Fin.lastCases_last, zero_mul]; exact S.zero_mem
        · simp only [kansaPrevRowEval, kansaPrevColEval, Fin.lastCases_castSucc]
          exact Submodule.subset_span
            (Or.inr (Or.inl (Or.inr ⟨h, j₀, funext fun _ ↦ mul_comm _ _⟩)))
      · refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
        · simp only [kansaPrevColEval, Fin.lastCases_last, mul_zero]; exact S.zero_mem
        · simp only [kansaPrevRowEval, kansaPrevColEval, Fin.lastCases_castSucc]
          exact Submodule.subset_span
            (Or.inr (Or.inl (Or.inl (Or.inr ⟨i₀, k, funext fun _ ↦ mul_comm _ _⟩))))
      · simp only [kansaPrevRowEval, kansaPrevColEval]
        exact Submodule.subset_span (Or.inr (Or.inr ⟨h, k, funext fun _ ↦ mul_comm _ _⟩))
  have hfun : kansaBeta φ P_prev P_last Q_bdry =
      (Δ (radialBasis φ (0 : EuclideanSpace ℝ (Fin d))) 0 * K.det) •
        (1 : EuclideanSpace ℝ (Fin d) → ℝ) -
      ∑ r, ∑ s, K.adjugate r s • (fun P ↦ kansaPrevRowEval φ P_prev Q_bdry P r *
        kansaPrevColEval φ P_prev Q_bdry P s) := by
    ext P; simp only [kansaBeta, K, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
      Finset.sum_apply]; congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfun]; exact S.sub_mem (S.smul_mem _ (Submodule.subset_span (Or.inl rfl)))
    (S.sum_mem fun r _ ↦ S.sum_mem fun s _ ↦ S.smul_mem _ (hprod r s))

private theorem radialBasis_imqProfile_eq {d : ℕ} (ε : ℝ) (A : EuclideanSpace ℝ (Fin d)) :
    radialBasis (imqProfile ε) A = imqBasis ε A := (funext (imqBasis_def ε A)).symm
private theorem radialBasis_powerQuadricProfile_eq {d : ℕ} (s ε : ℝ)
    (A : EuclideanSpace ℝ (Fin d)) :
    radialBasis (powerQuadricProfile s ε) A = powerQuadricBasis s ε A :=
  (funext (powerQuadricBasis_def s ε A)).symm
private theorem tendsto_norm_ray_sub_atTop {d : ℕ} {v : EuclideanSpace ℝ (Fin d)}
    (hv : ‖v‖ = 1) (A : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun t : ℝ ↦ ‖t • v - A‖) atTop atTop := by
  have hlin : Tendsto (fun t : ℝ ↦ t + (-‖A‖)) atTop atTop :=
    tendsto_id.atTop_add (tendsto_const_nhds (x := -‖A‖))
  refine tendsto_atTop_mono (fun t ↦ ?_) hlin; by_cases ht : 0 ≤ t
  · have htri := norm_sub_norm_le (t • v) A
    rw [norm_smul, hv, mul_one, Real.norm_of_nonneg ht] at htri; linarith
  · linarith [norm_nonneg (t • v - A), norm_nonneg A]
private theorem tendsto_imqBasis_ray_zero {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) (A : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun t : ℝ ↦ imqBasis ε A (t • v)) atTop (𝓝 0) := by
  have h1 := Tendsto.const_mul_atTop hε (tendsto_norm_ray_sub_atTop hv A)
  have h2 : Tendsto (fun t : ℝ ↦ 1 + (ε * ‖t • v - A‖) ^ 2) atTop atTop :=
    tendsto_const_nhds.add_atTop (h1.atTop_mul_atTop₀ h1 |>.congr fun _ ↦ (sq _).symm)
  exact (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp h2)).congr fun t ↦
    (imqBasis_apply ε A (t • v)).symm
private theorem tendsto_laplacian_imqBasis_dim_two_ray_zero {ε : ℝ} (hε : 0 < ε)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ = 1) (A : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun t : ℝ ↦ Δ (imqBasis ε A) (t • v)) atTop (𝓝 0) := by
  let u : ℝ → ℝ := fun t ↦ 1 + (ε * ‖t • v - A‖) ^ 2
  have h1 := Tendsto.const_mul_atTop hε (tendsto_norm_ray_sub_atTop hv A)
  have hu_top : Tendsto u atTop atTop :=
    tendsto_const_nhds.add_atTop (h1.atTop_mul_atTop₀ h1 |>.congr fun _ ↦ (sq _).symm)
  have hrpow : Tendsto (fun t : ℝ ↦ (u t) ^ (-3 / 2 : ℝ)) atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp hu_top).congr fun _ ↦ by
      dsimp [Function.comp]; norm_num
  refine squeeze_zero_norm (a := fun t : ℝ ↦ 3 * ε ^ 2 * (u t) ^ (-3 / 2 : ℝ)) (fun t ↦ ?_)
    (by simpa using hrpow.const_mul (3 * ε ^ 2))
  have hut_pos : 0 < u t := lt_of_lt_of_le zero_lt_one
    (by simp only [u]; linarith [sq_nonneg (ε * ‖t • v - A‖)])
  rw [laplacian_imqBasis_dim_two, Real.norm_eq_abs, abs_div,
    abs_of_pos (Real.rpow_pos_of_pos hut_pos (5 / 2))]
  have hnum : |-ε ^ 2 * (2 - (ε * ‖t • v - A‖) ^ 2)| ≤ 3 * ε ^ 2 * u t := by
    rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg ε)]
    have habs : |2 - (ε * ‖t • v - A‖) ^ 2| ≤ 3 * u t := by
      rw [abs_le]; simp only [u]; constructor <;> nlinarith [sq_nonneg (ε * ‖t • v - A‖)]
    nlinarith [sq_nonneg ε]
  calc |-ε ^ 2 * (2 - (ε * ‖t • v - A‖) ^ 2)| / (u t) ^ (5 / 2 : ℝ)
      ≤ (3 * ε ^ 2 * u t) / (u t) ^ (5 / 2 : ℝ) :=
        div_le_div_of_nonneg_right hnum (Real.rpow_nonneg hut_pos.le _)
    _ = 3 * ε ^ 2 * (u t * ((u t) ^ (5 / 2 : ℝ))⁻¹) := by ring
    _ = 3 * ε ^ 2 * (u t) ^ (-3 / 2 : ℝ) := by
        congr 1; rw [← Real.rpow_neg hut_pos.le, ← Real.rpow_one_add' hut_pos.le (by norm_num)]
        norm_num
private theorem prod_analytic_and_tendsto {v : EuclideanSpace ℝ (Fin 2)}
    {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : AnalyticOnNhd ℝ f Set.univ ∧ Tendsto (fun t : ℝ ↦ f (t • v)) atTop (𝓝 0))
    (hg : AnalyticOnNhd ℝ g Set.univ ∧ Tendsto (fun t : ℝ ↦ g (t • v)) atTop (𝓝 0)) :
    AnalyticOnNhd ℝ (fun P ↦ f P * g P) Set.univ ∧
      Tendsto (fun t : ℝ ↦ f (t • v) * g (t • v)) atTop (𝓝 0) :=
  ⟨fun x hx ↦ (hf.1 x hx).fun_mul (hg.1 x hx), by simpa using hf.2.mul hg.2⟩
private theorem analytic_and_tendsto_kansaAlphaSubspace_imq_dim_two {n m : ℕ} {ε : ℝ} (hε : 0 < ε)
    (P_prev : Fin n → EuclideanSpace ℝ (Fin 2)) (Q_bdry : Fin m → EuclideanSpace ℝ (Fin 2))
    {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ = 1) {α : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hα : α ∈ kansaAlphaSubspace (imqProfile ε) P_prev Q_bdry) :
    AnalyticOnNhd ℝ α Set.univ ∧ Tendsto (fun t : ℝ ↦ α (t • v)) atTop (𝓝 0) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hα
  · rintro f ((⟨j, rfl⟩ | ⟨k, rfl⟩) | ⟨k, rfl⟩) <;> simp_rw [radialBasis_imqProfile_eq]
    · exact ⟨analyticOnNhd_laplacian_imqBasis ε (P_prev j),
        tendsto_laplacian_imqBasis_dim_two_ray_zero hε hv (P_prev j)⟩
    · exact ⟨analyticOnNhd_imqBasis ε (Q_bdry k), tendsto_imqBasis_ray_zero hε hv (Q_bdry k)⟩
    · exact ⟨analyticOnNhd_laplacian_imqBasis ε (Q_bdry k),
        tendsto_laplacian_imqBasis_dim_two_ray_zero hε hv (Q_bdry k)⟩
  · exact ⟨fun _ _ ↦ analyticAt_const, tendsto_const_nhds⟩
  · exact fun _ _ _ _ hf hg ↦ ⟨fun x hx ↦ (hf.1 x hx).add (hg.1 x hx),
      by simpa [Pi.add_apply] using hf.2.add hg.2⟩
  · exact fun c _ _ hf ↦ ⟨fun x hx ↦ analyticAt_const.mul (hf.1 x hx),
      by simpa [Pi.smul_apply] using hf.2.const_mul c⟩
private theorem analytic_and_tendsto_kansaBetaUnaugmentedSubspace_imq_dim_two {n m : ℕ} {ε : ℝ}
    (hε : 0 < ε) (P_prev : Fin n → EuclideanSpace ℝ (Fin 2))
    (Q_bdry : Fin m → EuclideanSpace ℝ (Fin 2)) {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ = 1)
    {β : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hβ : β ∈ kansaBetaUnaugmentedSubspace (imqProfile ε) P_prev Q_bdry) :
    AnalyticOnNhd ℝ β Set.univ ∧ Tendsto (fun t : ℝ ↦ β (t • v)) atTop (𝓝 0) := by
  let hΔ := fun A ↦ And.intro (analyticOnNhd_laplacian_imqBasis ε A)
    (tendsto_laplacian_imqBasis_dim_two_ray_zero hε hv A)
  let hψ := fun A ↦ And.intro (analyticOnNhd_imqBasis ε A) (tendsto_imqBasis_ray_zero hε hv A)
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hβ
  · rintro f (((⟨i, j, rfl⟩ | ⟨i, h, rfl⟩) | ⟨k, i, rfl⟩) | ⟨k, h, rfl⟩) <;>
      simp_rw [radialBasis_imqProfile_eq]
    · exact prod_analytic_and_tendsto (hΔ (P_prev i)) (hΔ (P_prev j))
    · exact prod_analytic_and_tendsto (hΔ (P_prev i)) (hΔ (Q_bdry h))
    · exact prod_analytic_and_tendsto (hψ (Q_bdry k)) (hΔ (P_prev i))
    · exact prod_analytic_and_tendsto (hψ (Q_bdry k)) (hΔ (Q_bdry h))
  · exact ⟨fun _ _ ↦ analyticAt_const, tendsto_const_nhds⟩
  · exact fun _ _ _ _ hf hg ↦ ⟨fun x hx ↦ (hf.1 x hx).add (hg.1 x hx),
      by simpa [Pi.add_apply] using hf.2.add hg.2⟩
  · exact fun c _ _ hf ↦ ⟨fun x hx ↦ analyticAt_const.mul (hf.1 x hx),
      by simpa [Pi.smul_apply] using hf.2.const_mul c⟩

/-- **Planar Inverse MultiQuadric counterexample for the unaugmented $\beta$ span**. -/
theorem errata_kansaBeta_not_mem_unaugmented_imq_dim_two :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    let Q_bdry : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ EuclideanSpace.single 0 1
    IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsConnected Ω ∧ (0 : ℝ) < (1 : ℝ) ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ Ω ∧
      (∀ h : Fin 1, Q_bdry h ∈ frontier Ω) ∧ Function.Injective Q_bdry ∧
      ¬ ∃ (α β : EuclideanSpace ℝ (Fin 2) → ℝ),
        α ∈ kansaAlphaSubspace (imqProfile 1) Fin.elim0 Q_bdry ∧
        β ∈ kansaBetaUnaugmentedSubspace (imqProfile 1) Fin.elim0 Q_bdry ∧
        ∀ P ∈ Ω, (augmentedKansaMatrix (imqProfile 1)
            (Fin.snoc (Fin.elim0 : Fin 0 → EuclideanSpace ℝ (Fin 2)) 0) Q_bdry P).det =
          -(kansaMatrix (imqProfile 1)
              (Fin.elim0 : Fin 0 → EuclideanSpace ℝ (Fin 2)) Q_bdry).det *
            (Δ (imqBasis 1 0) P) ^ 2 + α P * Δ (imqBasis 1 0) P + β P := by
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let Q_bdry : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e₀
  let P_prev : Fin 0 → EuclideanSpace ℝ (Fin 2) := Fin.elim0
  let P_snoc : Fin 1 → EuclideanSpace ℝ (Fin 2) := Fin.snoc P_prev 0
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hQ_front : ∀ h : Fin 1, Q_bdry h ∈ frontier Ω := fun _ ↦ by
    rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero, Metric.mem_sphere,
      dist_zero_right]; exact he₀_norm
  refine ⟨Metric.isOpen_ball, Metric.isBounded_ball,
    (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1).isConnected
      (Metric.nonempty_ball.mpr zero_lt_one), zero_lt_one, Metric.mem_ball_self zero_lt_one,
    hQ_front, Function.injective_of_subsingleton _, ?_⟩
  rintro ⟨α, β, hα, hβ, heq_ball⟩
  obtain ⟨hα_an, hα_tendsto⟩ :=
    analytic_and_tendsto_kansaAlphaSubspace_imq_dim_two zero_lt_one P_prev Q_bdry he₀_norm hα
  obtain ⟨hβ_an, hβ_tendsto⟩ :=
    analytic_and_tendsto_kansaBetaUnaugmentedSubspace_imq_dim_two zero_lt_one P_prev Q_bdry
      he₀_norm hβ
  let lhs := fun P ↦ (augmentedKansaMatrix (imqProfile 1) P_snoc Q_bdry P).det
  let rhs := fun P ↦ -(kansaMatrix (imqProfile 1) P_prev Q_bdry).det * (Δ (imqBasis 1 0) P) ^ 2 +
    α P * Δ (imqBasis 1 0) P + β P
  have hglob : lhs = rhs :=
    (analyticOnNhd_det_augmentedKansaMatrix_imqProfile 1 P_snoc Q_bdry).eq_of_eventuallyEq
      (fun x hx ↦ ((analyticAt_const.mul ((analyticAt_laplacian_imqBasis 1 0 x).pow 2)).add
        ((hα_an x hx).mul (analyticAt_laplacian_imqBasis 1 0 x))).add (hβ_an x hx))
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
        heq_ball)
  have hΔ_tendsto := tendsto_laplacian_imqBasis_dim_two_ray_zero zero_lt_one he₀_norm 0
  have hrhs_tendsto : Tendsto (fun t : ℝ ↦ rhs (t • e₀)) atTop (𝓝 0) := by
    simpa [rhs] using (((hΔ_tendsto.pow 2).const_mul
      (-(kansaMatrix (imqProfile 1) P_prev Q_bdry).det)).add (hα_tendsto.mul hΔ_tendsto)).add
      hβ_tendsto
  have hlhs_quad : ∀ t : ℝ, lhs (t • e₀) = -(kansaMatrix (imqProfile 1) P_prev Q_bdry).det *
      (Δ (imqBasis 1 0) (t • e₀)) ^ 2 + kansaAlpha (imqProfile 1) P_prev 0 Q_bdry (t • e₀) *
      Δ (imqBasis 1 0) (t • e₀) + kansaBeta (imqProfile 1) P_prev 0 Q_bdry (t • e₀) := fun t ↦ by
    have hq := det_augmentedKansaMatrix_snoc_eq_quadratic (imqProfile 1) P_prev 0 Q_bdry (t • e₀)
    rwa [radialBasis_imqProfile_eq] at hq
  have hα0_tendsto := (analytic_and_tendsto_kansaAlphaSubspace_imq_dim_two zero_lt_one P_prev
    Q_bdry he₀_norm (kansaAlpha_mem_kansaAlphaSubspace (imqProfile 1) P_prev 0 Q_bdry)).2
  let c_lim := Δ (imqBasis 1 (0 : EuclideanSpace ℝ (Fin 2))) 0 *
    (kansaMatrix (imqProfile 1) P_snoc Q_bdry).det
  have hβ0_eq : ∀ t : ℝ, kansaBeta (imqProfile 1) P_prev 0 Q_bdry (t • e₀) =
      c_lim - (kansaMatrix (imqProfile 1) P_snoc Q_bdry).adjugate (Sum.inr 0) (Sum.inr 0) *
        (Δ (imqBasis 1 e₀) (t • e₀) * imqBasis 1 e₀ (t • e₀)) := fun t ↦ by
    simp only [kansaBeta, c_lim, radialBasis_imqProfile_eq]; congr 1; rw [Fintype.sum_sum_type]
    simp only [@Finset.univ_unique (Fin 1) _, Finset.sum_singleton,
      show (default : Fin 1) = Fin.last 0 from rfl, kansaPrevRowEval, kansaPrevColEval,
      Fin.lastCases_last, zero_mul, mul_zero, zero_add, Fintype.sum_sum_type,
      radialBasis_imqProfile_eq, Q_bdry]
    rw [show (Fin.last 0 : Fin 1) = 0 from rfl]; ring
  have hβ0_tendsto :
      Tendsto (fun t : ℝ ↦ kansaBeta (imqProfile 1) P_prev 0 Q_bdry (t • e₀)) atTop (𝓝 c_lim) := by
    rw [funext hβ0_eq]
    simpa using tendsto_const_nhds.sub (((tendsto_laplacian_imqBasis_dim_two_ray_zero zero_lt_one
      he₀_norm e₀).mul (tendsto_imqBasis_ray_zero zero_lt_one he₀_norm e₀)).const_mul
      ((kansaMatrix (imqProfile 1) P_snoc Q_bdry).adjugate (Sum.inr 0) (Sum.inr 0)))
  have hlhs_tendsto : Tendsto (fun t : ℝ ↦ lhs (t • e₀)) atTop (𝓝 c_lim) := by
    rw [funext hlhs_quad]; simpa using (((hΔ_tendsto.pow 2).const_mul
      (-(kansaMatrix (imqProfile 1) P_prev Q_bdry).det)).add (hα0_tendsto.mul hΔ_tendsto)).add
      hβ0_tendsto
  have hc_zero := tendsto_nhds_unique hlhs_tendsto (by simpa [hglob] using hrhs_tendsto)
  have hK1_det : (kansaMatrix (imqProfile 1) P_snoc Q_bdry).det = -2 + (2 : ℝ) ^ (-3 : ℝ) := by
    rw [show P_snoc = Fin.snoc P_prev 0 from rfl, kansaMatrix_snoc_eq_augmentedKansaMatrix,
      det_augmentedKansaMatrix_eq_adjugate_sum, det_kansaMatrix_zero, Fintype.sum_sum_type]
    have hd0 : (default : Fin 1) = 0 := rfl
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
    rw [@Finset.univ_unique (Fin 1) _, Finset.sum_singleton, hd0, Fintype.sum_sum_type]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
    rw [@Finset.univ_unique (Fin 1) _, Finset.sum_singleton, hd0]
    have hb_det : (kansaBoundaryEvalBlock (imqProfile 1) Q_bdry).det = 1 := by
      rw [Matrix.det_unique, hd0, kansaBoundaryEvalBlock_apply, radialBasis_self,
        imqProfile_zero_right]
    have hk_adj : (kansaMatrix (imqProfile 1) P_prev Q_bdry).adjugate (Sum.inr 0) (Sum.inr 0) =
        1 := by
      rw [Matrix.adjugate_apply, show (kansaMatrix (imqProfile 1) P_prev Q_bdry).updateRow
          (Sum.inr 0) (Pi.single (Sum.inr 0) 1) = 1 by
        ext r s; rcases r with i | h <;> rcases s with j | k
        · exact Fin.elim0 i
        · exact Fin.elim0 i
        · exact Fin.elim0 j
        · rw [Subsingleton.elim h 0, Subsingleton.elim k 0]; simp [Matrix.updateRow_apply],
        Matrix.det_one]
    rw [hb_det, hk_adj]; simp only [Sum.elim_inr, Q_bdry, radialBasis_imqProfile_eq]
    rw [laplacian_imqBasis_self_dim_two, laplacian_imqBasis_dim_two, imqBasis_apply,
      show ‖(0 : EuclideanSpace ℝ (Fin 2)) - e₀‖ = 1 by rw [zero_sub, norm_neg, he₀_norm],
      Real.sqrt_eq_rpow, show (-1 ^ 2 * (2 - (1 * 1) ^ 2) / (1 + (1 * 1) ^ 2) ^ (5 / 2 : ℝ) * 1) *
        ((1 + (1 * 1) ^ 2) ^ (1 / 2 : ℝ))⁻¹ = -(2 : ℝ) ^ (-3 : ℝ) by
      rw [show (1 : ℝ) + (1 * 1) ^ 2 = 2 by norm_num, div_eq_mul_inv,
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      calc (-1 ^ 2 * (2 - (1 * 1) ^ 2) * (2 : ℝ) ^ (-(5 / 2 : ℝ)) * 1) * (2 : ℝ) ^ (-(1 / 2 : ℝ))
          = -((2 : ℝ) ^ (-(5 / 2 : ℝ)) * (2 : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
        _ = -(2 : ℝ) ^ (-3 : ℝ) := by rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; norm_num]
    norm_num
  have hc_val : c_lim = 15 / 4 := by
    change Δ (imqBasis 1 (0 : EuclideanSpace ℝ (Fin 2))) 0 *
      (kansaMatrix (imqProfile 1) P_snoc Q_bdry).det = 15 / 4
    rw [laplacian_imqBasis_self_dim_two, hK1_det, show (-3 : ℝ) = -(3 : ℕ) by norm_num,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]; norm_num
  linarith

/-! ### 3. Complexified Line Restriction, Cleared-Pole Identities, and Holomorphic Bridge -/

/-- Complexified scaled squared-distance polynomial $w_A(z)$ along $P(z) = A_0 + z v$. -/
def complexQuadricArg {d : ℕ} (ε : ℝ) (A₀ v A : EuclideanSpace ℝ (Fin d)) (z : ℂ) : ℂ :=
  1 + (ε : ℂ) ^ 2 * ∑ j : Fin d, (((A₀ j - A j : ℝ) : ℂ) + z * (v j : ℂ)) ^ 2
theorem complexQuadricArg_def {d : ℕ} (ε : ℝ) (A₀ v A : EuclideanSpace ℝ (Fin d)) (z : ℂ) :
    complexQuadricArg ε A₀ v A z =
      1 + (ε : ℂ) ^ 2 * ∑ j : Fin d, (((A₀ j - A j : ℝ) : ℂ) + z * (v j : ℂ)) ^ 2 := by rfl

/-- Quadratic expansion of `complexQuadricArg` along a unit direction `‖v‖ = 1`. -/
theorem complexQuadricArg_eq_expanded {d : ℕ} (ε : ℝ) (A₀ : EuclideanSpace ℝ (Fin d))
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) (A : EuclideanSpace ℝ (Fin d)) (z : ℂ) :
    complexQuadricArg ε A₀ v A z = 1 + (ε : ℂ) ^ 2 *
      (((‖A₀ - A‖ ^ 2 : ℝ) : ℂ) + 2 * ((⟪A₀ - A, v⟫ : ℝ) : ℂ) * z + z ^ 2) := by
  have hnormA : ((‖A₀ - A‖ ^ 2 : ℝ) : ℂ) = ∑ j : Fin d, ((A₀ j - A j : ℝ) : ℂ) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; push_cast; simp
  have hnormv : ∑ j : Fin d, (v j : ℂ) ^ 2 = 1 := by
    have hcast : ((‖v‖ ^ 2 : ℝ) : ℂ) = 1 := by exact_mod_cast (by rw [hv, one_pow] : ‖v‖ ^ 2 = 1)
    rw [EuclideanSpace.real_norm_sq_eq] at hcast; rw [← hcast]; push_cast; simp
  have hinner : ((⟪A₀ - A, v⟫ : ℝ) : ℂ) = ∑ j : Fin d, ((A₀ j - A j : ℝ) : ℂ) * (v j : ℂ) := by
    rw [PiLp.inner_apply]; push_cast; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
  rw [complexQuadricArg_def, hnormA, hinner]
  have hsum : (∑ j : Fin d, (((A₀ j - A j : ℝ) : ℂ) + z * (v j : ℂ)) ^ 2) =
      (∑ j : Fin d, ((A₀ j - A j : ℝ) : ℂ) ^ 2) +
        2 * (∑ j : Fin d, ((A₀ j - A j : ℝ) : ℂ) * (v j : ℂ)) * z +
        (∑ j : Fin d, (v j : ℂ) ^ 2) * z ^ 2 := by
    calc (∑ j : Fin d, (((A₀ j - A j : ℝ) : ℂ) + z * (v j : ℂ)) ^ 2)
        = ∑ j : Fin d, (((A₀ j - A j : ℝ) : ℂ) ^ 2 +
            2 * (((A₀ j - A j : ℝ) : ℂ) * (v j : ℂ)) * z + (v j : ℂ) ^ 2 * z ^ 2) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [hsum, hnormv, one_mul]

/-- Center specialization $A = A_0$ of `complexQuadricArg` for `‖v‖ = 1`. -/
@[simp, grind =]
theorem complexQuadricArg_self {d : ℕ} (ε : ℝ) (A₀ : EuclideanSpace ℝ (Fin d))
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) (z : ℂ) :
    complexQuadricArg ε A₀ v A₀ z = 1 + (ε : ℂ) ^ 2 * z ^ 2 := by
  rw [complexQuadricArg_eq_expanded ε A₀ hv A₀ z]; simp

/-- Real-line restriction of `complexQuadricArg`. -/
theorem complexQuadricArg_ofReal {d : ℕ} (ε : ℝ) (A₀ v A : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    complexQuadricArg ε A₀ v A (t : ℂ) = ((1 + (ε * ‖(A₀ + t • v) - A‖) ^ 2 : ℝ) : ℂ) := by
  rw [complexQuadricArg_def, mul_pow, EuclideanSpace.real_norm_sq_eq]; push_cast; congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; push_cast; ring

/-- Exact real part of `complexQuadricArg` for `‖v‖ = 1`. -/
theorem re_complexQuadricArg {d : ℕ} (ε : ℝ) (A₀ : EuclideanSpace ℝ (Fin d))
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) (A : EuclideanSpace ℝ (Fin d)) (z : ℂ) :
    (complexQuadricArg ε A₀ v A z).re =
      (1 - ε ^ 2 * z.im ^ 2) + ε ^ 2 * ‖(A₀ + z.re • v) - A‖ ^ 2 := by
  have hexp : ‖(A₀ + z.re • v) - A‖ ^ 2 =
      ‖A₀ - A‖ ^ 2 + 2 * ⟪A₀ - A, v⟫ * z.re + z.re ^ 2 := by
    rw [show (A₀ + z.re • v) - A = (A₀ - A) + z.re • v by abel, norm_add_sq_real,
      inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hv, one_pow]; ring
  rw [complexQuadricArg_eq_expanded ε A₀ hv A z, hexp, ← Complex.ofReal_pow,
    show (2 : ℂ) * ((⟪A₀ - A, v⟫ : ℝ) : ℂ) = ((2 * ⟪A₀ - A, v⟫ : ℝ) : ℂ) by push_cast; rfl]
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, show (z ^ 2).re = z.re ^ 2 - z.im ^ 2 by rw [sq, Complex.mul_re]; ring]
  ring

private theorem re_complexQuadricArg_mul_I {d : ℕ} (ε : ℝ) (A₀ : EuclideanSpace ℝ (Fin d))
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) (A : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    (complexQuadricArg ε A₀ v A ((τ : ℂ) * Complex.I)).re =
      (1 - ε ^ 2 * τ ^ 2) + ε ^ 2 * ‖A₀ - A‖ ^ 2 := by
  rw [re_complexQuadricArg ε A₀ hv A, Complex.mul_I_re, Complex.ofReal_im, neg_zero, zero_smul,
    add_zero, Complex.mul_I_im, Complex.ofReal_re]

/-- Real part of `complexQuadricArg` at the upper branch point $z = i / \varepsilon$. -/
theorem re_complexQuadricArg_I_div {d : ℕ} {ε : ℝ} (hε : 0 < ε) (A₀ : EuclideanSpace ℝ (Fin d))
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) (A : EuclideanSpace ℝ (Fin d)) :
    (complexQuadricArg ε A₀ v A (Complex.I / (ε : ℂ))).re = ε ^ 2 * ‖A₀ - A‖ ^ 2 := by
  rw [show Complex.I / (ε : ℂ) = ((ε⁻¹ : ℝ) : ℂ) * Complex.I by
    rw [Complex.ofReal_inv, div_eq_inv_mul], re_complexQuadricArg_mul_I ε A₀ hv A]
  field_simp [hε.ne']; ring

/-- Real part of `complexQuadricArg` at the lower branch point $z = -i / \varepsilon$. -/
theorem re_complexQuadricArg_neg_I_div {d : ℕ} {ε : ℝ} (hε : 0 < ε) (A₀ : EuclideanSpace ℝ (Fin d))
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) (A : EuclideanSpace ℝ (Fin d)) :
    (complexQuadricArg ε A₀ v A (-Complex.I / (ε : ℂ))).re = ε ^ 2 * ‖A₀ - A‖ ^ 2 := by
  rw [show -Complex.I / (ε : ℂ) = ((-ε⁻¹ : ℝ) : ℂ) * Complex.I by
    rw [Complex.ofReal_neg, Complex.ofReal_inv, neg_div, div_eq_inv_mul, neg_mul],
    re_complexQuadricArg_mul_I ε A₀ hv A]
  field_simp [hε.ne']; ring

/-- Whenever $A \ne A_0$, $w_A(i / \varepsilon)$ lies in `Complex.slitPlane`. -/
theorem complexQuadricArg_I_div_mem_slitPlane {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    (A₀ : EuclideanSpace ℝ (Fin d)) {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1)
    {A : EuclideanSpace ℝ (Fin d)} (hA : A ≠ A₀) :
    complexQuadricArg ε A₀ v A (Complex.I / (ε : ℂ)) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]; refine Or.inl ?_; rw [re_complexQuadricArg_I_div hε A₀ hv A]
  have hpos : 0 < ‖A₀ - A‖ := norm_sub_pos_iff.mpr hA.symm; positivity

/-- Whenever $A \ne A_0$, $w_A(-i / \varepsilon)$ lies in `Complex.slitPlane`. -/
theorem complexQuadricArg_neg_I_div_mem_slitPlane {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    (A₀ : EuclideanSpace ℝ (Fin d)) {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1)
    {A : EuclideanSpace ℝ (Fin d)} (hA : A ≠ A₀) :
    complexQuadricArg ε A₀ v A (-Complex.I / (ε : ℂ)) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]; refine Or.inl ?_; rw [re_complexQuadricArg_neg_I_div hε A₀ hv A]
  have hpos : 0 < ‖A₀ - A‖ := norm_sub_pos_iff.mpr hA.symm; positivity

/-- On $|\mathrm{Im}\,z| < 1 / \varepsilon$, $w_A(z)$ lies in `Complex.slitPlane` for all $A$. -/
theorem complexQuadricArg_mem_slitPlane_of_abs_im_lt {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    (A₀ : EuclideanSpace ℝ (Fin d)) {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1)
    (A : EuclideanSpace ℝ (Fin d)) {z : ℂ} (hz : |z.im| < 1 / ε) :
    complexQuadricArg ε A₀ v A z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]; refine Or.inl ?_; rw [re_complexQuadricArg ε A₀ hv A z]
  have hlt : ε * |z.im| < 1 := (lt_div_iff₀' hε).mp hz
  have hsq : ε ^ 2 * z.im ^ 2 < 1 := by
    have h1 : (ε * |z.im|) ^ 2 < 1 ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_one, abs_of_nonneg (by positivity)]; exact hlt)
    calc ε ^ 2 * z.im ^ 2 = (ε * |z.im|) ^ 2 := by rw [mul_pow, sq_abs]
      _ < 1 := by simpa using h1
  linarith [show 0 ≤ ε ^ 2 * ‖(A₀ + z.re • v) - A‖ ^ 2 by positivity]

/-- Complexified power-quadric radial basis function $w_A(z)^s$ along $P(z) = A_0 + z v$. -/
noncomputable def complexPowerQuadricOnLine {d : ℕ} (s ε : ℝ)
    (A₀ v A : EuclideanSpace ℝ (Fin d)) (z : ℂ) : ℂ := (complexQuadricArg ε A₀ v A z) ^ (s : ℂ)
theorem complexPowerQuadricOnLine_def {d : ℕ} (s ε : ℝ)
    (A₀ v A : EuclideanSpace ℝ (Fin d)) (z : ℂ) :
    complexPowerQuadricOnLine s ε A₀ v A z = (complexQuadricArg ε A₀ v A z) ^ (s : ℂ) := by rfl

/-- Complexified Euclidean Laplacian of `powerQuadricBasis` along $P(z) = A_0 + z v$. -/
noncomputable def complexLaplacianPowerQuadricOnLine {d : ℕ} (s ε : ℝ)
    (A₀ v A : EuclideanSpace ℝ (Fin d)) (z : ℂ) : ℂ :=
  2 * (ε : ℂ) ^ 2 * (s : ℂ) * (complexQuadricArg ε A₀ v A z) ^ ((s - 2 : ℝ) : ℂ) *
    ((d : ℂ) + ((d : ℂ) + 2 * (s : ℂ) - 2) * (complexQuadricArg ε A₀ v A z - 1))
theorem complexLaplacianPowerQuadricOnLine_def {d : ℕ} (s ε : ℝ)
    (A₀ v A : EuclideanSpace ℝ (Fin d)) (z : ℂ) :
    complexLaplacianPowerQuadricOnLine s ε A₀ v A z =
      2 * (ε : ℂ) ^ 2 * (s : ℂ) * (complexQuadricArg ε A₀ v A z) ^ ((s - 2 : ℝ) : ℂ) *
        ((d : ℂ) + ((d : ℂ) + 2 * (s : ℂ) - 2) * (complexQuadricArg ε A₀ v A z - 1)) := by rfl

/-- Real-line agreement for `complexPowerQuadricOnLine`. -/
theorem complexPowerQuadricOnLine_ofReal {d : ℕ} (s ε : ℝ)
    (A₀ v A : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    complexPowerQuadricOnLine s ε A₀ v A (t : ℂ) =
      ((powerQuadricBasis s ε A (A₀ + t • v) : ℝ) : ℂ) := by
  rw [complexPowerQuadricOnLine_def, complexQuadricArg_ofReal, powerQuadricBasis_apply,
    Complex.ofReal_cpow (by positivity)]

/-- Real-line agreement for `complexLaplacianPowerQuadricOnLine`. -/
theorem complexLaplacianPowerQuadricOnLine_ofReal {d : ℕ} (s ε : ℝ)
    (A₀ v A : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    complexLaplacianPowerQuadricOnLine s ε A₀ v A (t : ℂ) =
      ((Δ (powerQuadricBasis s ε A) (A₀ + t • v) : ℝ) : ℂ) := by
  rw [complexLaplacianPowerQuadricOnLine_def, complexQuadricArg_ofReal,
    laplacian_powerQuadricBasis, ← Complex.ofReal_cpow (by positivity)]; push_cast; ring

/-- Complex analyticity of `complexQuadricArg` at every $z_0 \in \mathbb{C}$. -/
theorem analyticAt_complexQuadricArg {d : ℕ} (ε : ℝ) (A₀ v A : EuclideanSpace ℝ (Fin d))
    (z₀ : ℂ) : AnalyticAt ℂ (complexQuadricArg ε A₀ v A) z₀ := by
  rw [funext (complexQuadricArg_def ε A₀ v A)]
  exact analyticAt_const.add (analyticAt_const.mul (Finset.univ.analyticAt_fun_sum fun _ _ ↦
    (analyticAt_const.add (analyticAt_id.mul analyticAt_const)).pow 2))

private theorem analyticAt_complexPowerQuadricOnLine_of_slitPlane {d : ℕ} (s ε : ℝ)
    (A₀ v A : EuclideanSpace ℝ (Fin d)) {z₀ : ℂ}
    (hz₀ : complexQuadricArg ε A₀ v A z₀ ∈ Complex.slitPlane) :
    AnalyticAt ℂ (complexPowerQuadricOnLine s ε A₀ v A) z₀ :=
  (analyticAt_complexQuadricArg ε A₀ v A z₀).cpow analyticAt_const hz₀
private theorem analyticAt_complexLaplacianPowerQuadricOnLine_of_slitPlane {d : ℕ} (s ε : ℝ)
    (A₀ v A : EuclideanSpace ℝ (Fin d)) {z₀ : ℂ}
    (hz₀ : complexQuadricArg ε A₀ v A z₀ ∈ Complex.slitPlane) :
    AnalyticAt ℂ (complexLaplacianPowerQuadricOnLine s ε A₀ v A) z₀ := by
  have hw := analyticAt_complexQuadricArg ε A₀ v A z₀
  exact (analyticAt_const.mul (hw.cpow analyticAt_const hz₀)).mul
    (analyticAt_const.add (analyticAt_const.mul (hw.sub analyticAt_const)))

/-- Complex analyticity of `complexPowerQuadricOnLine` at $z = i / \varepsilon$ ($A \ne A_0$). -/
theorem analyticAt_complexPowerQuadricOnLine_I_div {d : ℕ} (s : ℝ) {ε : ℝ} (hε : 0 < ε)
    (A₀ : EuclideanSpace ℝ (Fin d)) {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1)
    {A : EuclideanSpace ℝ (Fin d)} (hA : A ≠ A₀) :
    AnalyticAt ℂ (complexPowerQuadricOnLine s ε A₀ v A) (Complex.I / (ε : ℂ)) :=
  analyticAt_complexPowerQuadricOnLine_of_slitPlane s ε A₀ v A
    (complexQuadricArg_I_div_mem_slitPlane hε A₀ hv hA)

/-- Complex analyticity of `complexPowerQuadricOnLine` at $z = -i / \varepsilon$ ($A \ne A_0$). -/
theorem analyticAt_complexPowerQuadricOnLine_neg_I_div {d : ℕ} (s : ℝ) {ε : ℝ} (hε : 0 < ε)
    (A₀ : EuclideanSpace ℝ (Fin d)) {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1)
    {A : EuclideanSpace ℝ (Fin d)} (hA : A ≠ A₀) :
    AnalyticAt ℂ (complexPowerQuadricOnLine s ε A₀ v A) (-Complex.I / (ε : ℂ)) :=
  analyticAt_complexPowerQuadricOnLine_of_slitPlane s ε A₀ v A
    (complexQuadricArg_neg_I_div_mem_slitPlane hε A₀ hv hA)

/-- Analyticity of `complexLaplacianPowerQuadricOnLine` at $z = i / \varepsilon$ ($A \ne A_0$). -/
theorem analyticAt_complexLaplacianPowerQuadricOnLine_I_div {d : ℕ} (s : ℝ) {ε : ℝ} (hε : 0 < ε)
    (A₀ : EuclideanSpace ℝ (Fin d)) {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1)
    {A : EuclideanSpace ℝ (Fin d)} (hA : A ≠ A₀) :
    AnalyticAt ℂ (complexLaplacianPowerQuadricOnLine s ε A₀ v A) (Complex.I / (ε : ℂ)) :=
  analyticAt_complexLaplacianPowerQuadricOnLine_of_slitPlane s ε A₀ v A
    (complexQuadricArg_I_div_mem_slitPlane hε A₀ hv hA)

/-- Analyticity of `complexLaplacianPowerQuadricOnLine` at $z = -i / \varepsilon$ ($A \ne A_0$). -/
theorem analyticAt_complexLaplacianPowerQuadricOnLine_neg_I_div {d : ℕ} (s : ℝ) {ε : ℝ}
    (hε : 0 < ε) (A₀ : EuclideanSpace ℝ (Fin d)) {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1)
    {A : EuclideanSpace ℝ (Fin d)} (hA : A ≠ A₀) :
    AnalyticAt ℂ (complexLaplacianPowerQuadricOnLine s ε A₀ v A) (-Complex.I / (ε : ℂ)) :=
  analyticAt_complexLaplacianPowerQuadricOnLine_of_slitPlane s ε A₀ v A
    (complexQuadricArg_neg_I_div_mem_slitPlane hε A₀ hv hA)

private theorem cpow_half_clear {w : ℂ} (hw : w ≠ 0) (s : ℝ) (N : ℕ) (hN : (N : ℝ) = 4 - 2 * s) :
    (w ^ ((s - 2 : ℝ) : ℂ)) ^ 2 * w ^ N = 1 ∧
      w ^ ((s - 2 : ℝ) : ℂ) * w ^ N = w ^ ((2 - s : ℝ) : ℂ) := by
  refine ⟨?_, ?_⟩
  · rw [← Complex.cpow_mul_nat, ← Complex.cpow_natCast w N, ← Complex.cpow_add _ _ hw]
    have h0 : ((s - 2 : ℝ) : ℂ) * (2 : ℕ) + (N : ℂ) = 0 := by
      exact_mod_cast (by push_cast; linarith : (s - 2) * (2 : ℕ) + (N : ℝ) = 0)
    rw [h0, Complex.cpow_zero]
  · rw [← Complex.cpow_natCast w N, ← Complex.cpow_add _ _ hw]
    congr 1; exact_mod_cast (by linarith : (s - 2) + (N : ℝ) = 2 - s)

/-- **Cleared-pole algebraic identity for MultiQuadrics ($s = 1 / 2$)**. -/
theorem complexKansaClearedPole_mq {d : ℕ} (ε : ℝ) (A₀ : EuclideanSpace ℝ (Fin d))
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) {z : ℂ}
    (hw : 1 + (ε : ℂ) ^ 2 * z ^ 2 ≠ 0) (det_prev α_z β_z : ℂ) :
    let L := complexLaplacianPowerQuadricOnLine (1 / 2) ε A₀ v A₀ z
    let w := 1 + (ε : ℂ) ^ 2 * z ^ 2
    (-det_prev * L ^ 2 + β_z) * w ^ 3 =
        -(ε : ℂ) ^ 4 * det_prev * ((d : ℂ) + ((d : ℂ) - 1) * (ε : ℂ) ^ 2 * z ^ 2) ^ 2 +
          β_z * w ^ 3 ∧
      -α_z * L * w ^ 3 = -(ε : ℂ) ^ 2 * α_z *
        ((d : ℂ) + ((d : ℂ) - 1) * (ε : ℂ) ^ 2 * z ^ 2) * w ^ ((3 / 2 : ℝ) : ℂ) := by
  obtain ⟨hp2, hp1⟩ := cpow_half_clear hw (1 / 2) 3 (by norm_num)
  have hL : complexLaplacianPowerQuadricOnLine (1 / 2) ε A₀ v A₀ z =
      (ε : ℂ) ^ 2 * (1 + (ε : ℂ) ^ 2 * z ^ 2) ^ ((1 / 2 - 2 : ℝ) : ℂ) *
        ((d : ℂ) + ((d : ℂ) - 1) * (ε : ℂ) ^ 2 * z ^ 2) := by
    rw [complexLaplacianPowerQuadricOnLine_def, complexQuadricArg_self ε A₀ hv z]; push_cast; ring
  rw [show ((2 - 1 / 2 : ℝ) : ℂ) = ((3 / 2 : ℝ) : ℂ) by norm_num] at hp1
  refine ⟨?_, ?_⟩ <;> rw [hL]
  · linear_combination -(ε : ℂ) ^ 4 * det_prev *
      ((d : ℂ) + ((d : ℂ) - 1) * (ε : ℂ) ^ 2 * z ^ 2) ^ 2 * hp2
  · linear_combination -(ε : ℂ) ^ 2 * α_z *
      ((d : ℂ) + ((d : ℂ) - 1) * (ε : ℂ) ^ 2 * z ^ 2) * hp1

/-- **Cleared-pole algebraic identity for Inverse MultiQuadrics ($s = -1 / 2$)**. -/
theorem complexKansaClearedPole_imq {d : ℕ} (ε : ℝ) (A₀ : EuclideanSpace ℝ (Fin d))
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) {z : ℂ}
    (hw : 1 + (ε : ℂ) ^ 2 * z ^ 2 ≠ 0) (det_prev α_z β_z : ℂ) :
    let L := complexLaplacianPowerQuadricOnLine (-1 / 2) ε A₀ v A₀ z
    let w := 1 + (ε : ℂ) ^ 2 * z ^ 2
    (-det_prev * L ^ 2 + β_z) * w ^ 5 =
        -(ε : ℂ) ^ 4 * det_prev * ((d : ℂ) + ((d : ℂ) - 3) * (ε : ℂ) ^ 2 * z ^ 2) ^ 2 +
          β_z * w ^ 5 ∧
      -α_z * L * w ^ 5 = (ε : ℂ) ^ 2 * α_z *
        ((d : ℂ) + ((d : ℂ) - 3) * (ε : ℂ) ^ 2 * z ^ 2) * w ^ ((5 / 2 : ℝ) : ℂ) := by
  obtain ⟨hp2, hp1⟩ := cpow_half_clear hw (-1 / 2) 5 (by norm_num)
  have hL : complexLaplacianPowerQuadricOnLine (-1 / 2) ε A₀ v A₀ z =
      -(ε : ℂ) ^ 2 * (1 + (ε : ℂ) ^ 2 * z ^ 2) ^ ((-1 / 2 - 2 : ℝ) : ℂ) *
        ((d : ℂ) + ((d : ℂ) - 3) * (ε : ℂ) ^ 2 * z ^ 2) := by
    rw [complexLaplacianPowerQuadricOnLine_def, complexQuadricArg_self ε A₀ hv z]; push_cast; ring
  rw [show ((2 - (-1 / 2) : ℝ) : ℂ) = ((5 / 2 : ℝ) : ℂ) by norm_num] at hp1
  refine ⟨?_, ?_⟩ <;> rw [hL]
  · linear_combination -(ε : ℂ) ^ 4 * det_prev *
      ((d : ℂ) + ((d : ℂ) - 3) * (ε : ℂ) ^ 2 * z ^ 2) ^ 2 * hp2
  · linear_combination (ε : ℂ) ^ 2 * α_z *
      ((d : ℂ) + ((d : ℂ) - 3) * (ε : ℂ) ^ 2 * z ^ 2) * hp1

/-- Open complex rectangle $R_{\eta,\varepsilon} = \{z : |\mathrm{Re}\,z| < \eta,\;
|\mathrm{Im}\,z| < 1 / \varepsilon\}$. -/
def complexKansaStripRect (η ε : ℝ) : Set ℂ := {z : ℂ | |z.re| < η ∧ |z.im| < 1 / ε}
theorem complexKansaStripRect_def (η ε : ℝ) :
    complexKansaStripRect η ε = {z : ℂ | |z.re| < η ∧ |z.im| < 1 / ε} := by rfl
theorem isOpen_complexKansaStripRect (η ε : ℝ) : IsOpen (complexKansaStripRect η ε) :=
  (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
    (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
theorem convex_complexKansaStripRect (η ε : ℝ) : Convex ℝ (complexKansaStripRect η ε) := by
  rw [show complexKansaStripRect η ε = (Complex.reCLM ⁻¹' Set.Ioo (-η) η) ∩
    (Complex.imCLM ⁻¹' Set.Ioo (-(1 / ε)) (1 / ε)) by ext z; simp [complexKansaStripRect, abs_lt]]
  exact ((convex_Ioo (-η) η).linear_preimage Complex.reCLM.toLinearMap).inter
    ((convex_Ioo (-(1 / ε)) (1 / ε)).linear_preimage Complex.imCLM.toLinearMap)
theorem isPreconnected_complexKansaStripRect (η ε : ℝ) :
    IsPreconnected (complexKansaStripRect η ε) :=
  (convex_complexKansaStripRect η ε).isPreconnected

/-- **Holomorphic continuation bridge from $(-\eta, \eta)$ to $i \cdot (0, 1 / \varepsilon)$**. -/
theorem eq_zero_on_imag_Ioo_of_analyticOnNhd_complexKansaStripRect {η ε : ℝ} (hη : 0 < η)
    (hε : 0 < ε) {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F (complexKansaStripRect η ε))
    (hreal : ∀ t ∈ Set.Ioo (-η) η, F (t : ℂ) = 0) :
    ∀ τ ∈ Set.Ioo (0 : ℝ) (1 / ε), F (Complex.I * (τ : ℂ)) = 0 := by
  have h0_mem : (0 : ℂ) ∈ complexKansaStripRect η ε := by simp [complexKansaStripRect, hη, hε]
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), F z = 0 := by
    rw [Filter.frequently_iff]; intro U hU
    obtain ⟨r, hr, hrU⟩ := Metric.mem_nhdsWithin_iff.mp hU
    let t : ℝ := min (r / 2) (η / 2)
    have ht_pos : 0 < t := lt_min (half_pos hr) (half_pos hη)
    refine ⟨(t : ℂ), hrU ⟨?_, Complex.ofReal_ne_zero.mpr ht_pos.ne'⟩,
      hreal t ⟨by linarith, lt_of_le_of_lt (min_le_right _ _) (half_lt_self hη)⟩⟩
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
  intro τ hτ
  refine hF.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (isPreconnected_complexKansaStripRect η ε) h0_mem hfreq ?_
  simp only [complexKansaStripRect, Set.mem_ofPred_eq, Complex.I_mul_re, Complex.ofReal_im,
    neg_zero, abs_zero, hη, true_and, Complex.I_mul_im, Complex.ofReal_re, abs_of_pos hτ.1, hτ.2]

/-! ### 4. Deterministic Non-Vanishing on Open Nonempty Domains ($n \ge 1$ and $n = 0$) -/

private abbrev uR (ε τ : ℝ) : ℝ := 1 - ε ^ 2 * τ ^ 2
private noncomputable def rpowC (x p : ℝ) : ℂ := ((x ^ p : ℝ) : ℂ)
private theorem rpowC_mul {x : ℝ} (hx : 0 < x) (p q : ℝ) :
    rpowC x p * rpowC x q = rpowC x (p + q) := by
  simp only [rpowC, ← Complex.ofReal_mul, ← Real.rpow_add hx]
private theorem rpowC_zero (x : ℝ) : rpowC x 0 = 1 := by simp [rpowC]
private theorem rpowC_one (x : ℝ) : rpowC x 1 = (x : ℂ) := by simp [rpowC, Real.rpow_one]
private theorem uR_pos {ε τ : ℝ} (hε : 0 < ε) (hτ : τ ∈ Set.Ioo 0 (1 / ε)) : 0 < uR ε τ := by
  have hlt : ε * τ < 1 := (lt_div_iff₀' hε).mp hτ.2; simp only [uR]; nlinarith [mul_pos hε hτ.1]
private def imagLaplacianPoly (d : ℕ) (s ε τ : ℝ) : ℝ :=
  2 * ε ^ 2 * s * ((d : ℝ) + ((d : ℝ) + 2 * s - 2) * (-ε ^ 2 * τ ^ 2))
private theorem complexQuadricArg_self_mul_I {d : ℕ} (ε : ℝ) (A₀ : EuclideanSpace ℝ (Fin d))
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) (τ : ℝ) :
    complexQuadricArg ε A₀ v A₀ (Complex.I * (τ : ℂ)) = (uR ε τ : ℂ) := by
  rw [complexQuadricArg_self ε A₀ hv]; simp only [uR]; push_cast
  calc (1 : ℂ) + (ε : ℂ) ^ 2 * (Complex.I * (τ : ℂ)) ^ 2
      = 1 + (ε : ℂ) ^ 2 * (Complex.I ^ 2 * (τ : ℂ) ^ 2) := by ring
    _ = 1 - (ε : ℂ) ^ 2 * (τ : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
private theorem complexPowerQuadricOnLine_self_mul_I {d : ℕ} (s ε : ℝ)
    (A₀ : EuclideanSpace ℝ (Fin d)) {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) {τ : ℝ}
    (hu : 0 ≤ uR ε τ) :
    complexPowerQuadricOnLine s ε A₀ v A₀ (Complex.I * (τ : ℂ)) = rpowC (uR ε τ) s := by
  rw [complexPowerQuadricOnLine_def, complexQuadricArg_self_mul_I ε A₀ hv τ,
    ← Complex.ofReal_cpow hu, rpowC]
private theorem complexLaplacianPowerQuadricOnLine_self_mul_I {d : ℕ} (s ε : ℝ)
    (A₀ : EuclideanSpace ℝ (Fin d)) {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) {τ : ℝ}
    (hu : 0 ≤ uR ε τ) :
    complexLaplacianPowerQuadricOnLine s ε A₀ v A₀ (Complex.I * (τ : ℂ)) =
      (imagLaplacianPoly d s ε τ : ℂ) * rpowC (uR ε τ) (s - 2) := by
  rw [complexLaplacianPowerQuadricOnLine_def, complexQuadricArg_self_mul_I ε A₀ hv τ,
    ← Complex.ofReal_cpow hu, imagLaplacianPoly, rpowC]; simp only [uR]; push_cast; ring
private theorem tendsto_uR_nhdsLT {ε : ℝ} (hε : 0 < ε) :
    Tendsto (uR ε) (𝓝[<] (1 / ε)) (𝓝 0) := by
  have hc : Continuous (uR ε) := by fun_prop
  exact (by simp only [uR]; field_simp [hε.ne']; ring : uR ε (1 / ε) = 0) ▸
    (hc.tendsto (1 / ε)).mono_left nhdsWithin_le_nhds
private theorem tendsto_rpowC_uR_nhdsLT {ε : ℝ} (hε : 0 < ε) (p : ℝ) (hp : 0 < p) :
    Tendsto (fun τ : ℝ ↦ rpowC (uR ε τ) p) (𝓝[<] (1 / ε)) (𝓝 0) := by
  have hr : Tendsto (fun x : ℝ ↦ x ^ p) (𝓝 0) (𝓝 0) := by
    simpa [Real.zero_rpow hp.ne'] using (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto
  have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp (hr.comp (tendsto_uR_nhdsLT hε))
  exact (Complex.ofReal_zero ▸ hc).congr fun _ ↦ rfl
private theorem tendsto_mul_I_nhdsLT (ε : ℝ) :
    Tendsto (fun τ : ℝ ↦ Complex.I * (τ : ℂ)) (𝓝[<] (1 / ε)) (𝓝 (Complex.I / (ε : ℂ))) := by
  have hc : Continuous (fun τ : ℝ ↦ Complex.I * (τ : ℂ)) := by fun_prop
  exact (by push_cast; ring : Complex.I * ((1 / ε : ℝ) : ℂ) = Complex.I / (ε : ℂ)) ▸
    (hc.tendsto (1 / ε)).mono_left nhdsWithin_le_nhds
private theorem tendsto_imagLaplacianPoly_nhdsLT (d : ℕ) (s : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun τ : ℝ ↦ (imagLaplacianPoly d s ε τ : ℂ)) (𝓝[<] (1 / ε))
      (𝓝 ((4 * ε ^ 2 * s * (1 - s) : ℝ) : ℂ)) := by
  have hc : Continuous (fun τ : ℝ ↦ (imagLaplacianPoly d s ε τ : ℂ)) := by
    simp only [imagLaplacianPoly]; fun_prop
  have hval : imagLaplacianPoly d s ε (1 / ε) = 4 * ε ^ 2 * s * (1 - s) := by
    simp only [imagLaplacianPoly]; field_simp [hε.ne']; ring
  exact (congrArg Complex.ofReal hval) ▸ (hc.tendsto (1 / ε)).mono_left nhdsWithin_le_nhds
private theorem tendsto_an_rpowC {ε : ℝ} (hε : 0 < ε) {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f (Complex.I / (ε : ℂ))) (p : ℝ) (hp : 0 < p) :
    Tendsto (fun τ : ℝ ↦ f (Complex.I * (τ : ℂ)) * rpowC (uR ε τ) p) (𝓝[<] (1 / ε)) (𝓝 0) := by
  simpa using (hf.continuousAt.tendsto.comp (tendsto_mul_I_nhdsLT ε)).mul
    (tendsto_rpowC_uR_nhdsLT hε p hp)
private theorem tendsto_an_poly_rpowC {d : ℕ} {s ε : ℝ} (hε : 0 < ε) {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f (Complex.I / (ε : ℂ))) (p : ℝ) (hp : 0 < p) :
    Tendsto (fun τ : ℝ ↦ f (Complex.I * (τ : ℂ)) * (imagLaplacianPoly d s ε τ : ℂ) *
      rpowC (uR ε τ) p) (𝓝[<] (1 / ε)) (𝓝 0) := by
  simpa using ((hf.continuousAt.tendsto.comp (tendsto_mul_I_nhdsLT ε)).mul
    (tendsto_imagLaplacianPoly_nhdsLT d s hε)).mul (tendsto_rpowC_uR_nhdsLT hε p hp)

private noncomputable def snocRowZ {d n m : ℕ} (s ε : ℝ)
    (P_prev : Fin n → EuclideanSpace ℝ (Fin d)) (P_last v : EuclideanSpace ℝ (Fin d))
    (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d)) : (Fin (n + 1) ⊕ Fin m) → ℂ → ℂ
  | Sum.inl j => Fin.lastCases 0
      (fun j₀ ↦ complexLaplacianPowerQuadricOnLine s ε P_last v (P_prev j₀)) j
  | Sum.inr k => complexLaplacianPowerQuadricOnLine s ε P_last v (Q_bdry k)
private noncomputable def snocColZ {d n m : ℕ} (s ε : ℝ)
    (P_prev : Fin n → EuclideanSpace ℝ (Fin d)) (P_last v : EuclideanSpace ℝ (Fin d))
    (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d)) : (Fin (n + 1) ⊕ Fin m) → ℂ → ℂ
  | Sum.inl i => Fin.lastCases 0
      (fun i₀ ↦ complexLaplacianPowerQuadricOnLine s ε P_last v (P_prev i₀)) i
  | Sum.inr h => complexPowerQuadricOnLine s ε P_last v (Q_bdry h)
private noncomputable def snocAlphaZ {d n m : ℕ} (s ε : ℝ)
    (P_prev : Fin n → EuclideanSpace ℝ (Fin d)) (P_last v : EuclideanSpace ℝ (Fin d))
    (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d)) (z : ℂ) : ℂ :=
  let K := kansaMatrix (powerQuadricProfile s ε) (Fin.snoc P_prev P_last) Q_bdry;
  -(∑ b, (K.adjugate (Sum.inl (Fin.last n)) b : ℂ) * snocColZ s ε P_prev P_last v Q_bdry b z +
    ∑ a, (K.adjugate a (Sum.inl (Fin.last n)) : ℂ) * snocRowZ s ε P_prev P_last v Q_bdry a z)
private noncomputable def snocBetaZ {d n m : ℕ} (s ε : ℝ)
    (P_prev : Fin n → EuclideanSpace ℝ (Fin d)) (P_last v : EuclideanSpace ℝ (Fin d))
    (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d)) (z : ℂ) : ℂ :=
  let K := kansaMatrix (powerQuadricProfile s ε) (Fin.snoc P_prev P_last) Q_bdry;
  ((2 * (d : ℝ) * s * ε ^ 2 * K.det : ℝ) : ℂ) -
    ∑ a, ∑ b, snocRowZ s ε P_prev P_last v Q_bdry a z * (K.adjugate a b : ℂ) *
      snocColZ s ε P_prev P_last v Q_bdry b z
private theorem analyticAt_snocAlphaBeta {d n m : ℕ} {s ε : ℝ}
    {P_prev : Fin n → EuclideanSpace ℝ (Fin d)} {P_last v : EuclideanSpace ℝ (Fin d)}
    {Q_bdry : Fin m → EuclideanSpace ℝ (Fin d)} {z : ℂ}
    (hP : ∀ j, complexQuadricArg ε P_last v (P_prev j) z ∈ Complex.slitPlane)
    (hQ : ∀ h, complexQuadricArg ε P_last v (Q_bdry h) z ∈ Complex.slitPlane) :
    AnalyticAt ℂ (snocAlphaZ s ε P_prev P_last v Q_bdry) z ∧
      AnalyticAt ℂ (snocBetaZ s ε P_prev P_last v Q_bdry) z := by
  have hrow : ∀ a, AnalyticAt ℂ (snocRowZ s ε P_prev P_last v Q_bdry a) z := fun a ↦ by
    rcases a with j | k
    · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
      · simp only [snocRowZ, Fin.lastCases_last]; exact analyticAt_const
      · simp only [snocRowZ, Fin.lastCases_castSucc]
        exact analyticAt_complexLaplacianPowerQuadricOnLine_of_slitPlane s ε P_last v _ (hP j₀)
    · exact analyticAt_complexLaplacianPowerQuadricOnLine_of_slitPlane s ε P_last v _ (hQ k)
  have hcol : ∀ b, AnalyticAt ℂ (snocColZ s ε P_prev P_last v Q_bdry b) z := fun b ↦ by
    rcases b with i | h
    · refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
      · simp only [snocColZ, Fin.lastCases_last]; exact analyticAt_const
      · simp only [snocColZ, Fin.lastCases_castSucc]
        exact analyticAt_complexLaplacianPowerQuadricOnLine_of_slitPlane s ε P_last v _ (hP i₀)
    · exact analyticAt_complexPowerQuadricOnLine_of_slitPlane s ε P_last v _ (hQ h)
  exact ⟨((Finset.univ.analyticAt_fun_sum fun b _ ↦ analyticAt_const.fun_mul (hcol b)).fun_add
      (Finset.univ.analyticAt_fun_sum fun a _ ↦ analyticAt_const.fun_mul (hrow a))).fun_neg,
    analyticAt_const.fun_sub (Finset.univ.analyticAt_fun_sum fun a _ ↦
      Finset.univ.analyticAt_fun_sum fun b _ ↦ ((hrow a).fun_mul analyticAt_const).fun_mul
        (hcol b))⟩

/-- **Inductive deterministic non-vanishing for general power-quadric Kansa matrices**. -/
theorem exists_mem_det_augmentedKansaMatrix_snoc_powerQuadric_ne_zero {d n m : ℕ} (hd : 0 < d)
    {s : ℝ} (hs0 : s ≠ 0) (hs1 : s < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty)
    {ε : ℝ} (hε : 0 < ε) {P_prev : Fin n → EuclideanSpace ℝ (Fin d)}
    {P_last : EuclideanSpace ℝ (Fin d)} {Q_bdry : Fin m → EuclideanSpace ℝ (Fin d)}
    (hdet : (kansaMatrix (powerQuadricProfile s ε) P_prev Q_bdry).det ≠ 0)
    (hP : ∀ j : Fin n, P_prev j ≠ P_last) (hQ : ∀ h : Fin m, Q_bdry h ≠ P_last) :
    ∃ P ∈ Ω, (augmentedKansaMatrix (powerQuadricProfile s ε)
      (Fin.snoc P_prev P_last) Q_bdry P).det ≠ 0 := by
  by_contra h_all; push Not at h_all
  let φ := powerQuadricProfile s ε
  let P_snoc : Fin (n + 1) → EuclideanSpace ℝ (Fin d) := Fin.snoc P_prev P_last
  obtain ⟨P₀, hP₀⟩ := hΩ_ne
  have hδ_zero : ∀ P, (augmentedKansaMatrix φ P_snoc Q_bdry P).det = 0 := fun P ↦
    congrFun ((analyticOnNhd_det_augmentedKansaMatrix_powerQuadricProfile s ε P_snoc
      Q_bdry).eq_of_eventuallyEq (fun _ _ ↦ analyticAt_const)
      (Filter.eventually_of_mem (hΩ_open.mem_nhds hP₀) h_all)) P
  let v : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have hv : ‖v‖ = 1 := by simp [v]
  let αZ := snocAlphaZ s ε P_prev P_last v Q_bdry
  let βZ := snocBetaZ s ε P_prev P_last v Q_bdry
  let LZ := complexLaplacianPowerQuadricOnLine s ε P_last v P_last
  let δZ : ℂ → ℂ := fun z ↦
    -((kansaMatrix φ P_prev Q_bdry).det : ℂ) * (LZ z) ^ 2 + αZ z * LZ z + βZ z
  have hδZ_rect : AnalyticOnNhd ℂ δZ (complexKansaStripRect 1 ε) := fun z hz ↦ by
    have hL := analyticAt_complexLaplacianPowerQuadricOnLine_of_slitPlane s ε P_last v P_last
      (complexQuadricArg_mem_slitPlane_of_abs_im_lt hε P_last hv P_last hz.2)
    obtain ⟨hα, hβ⟩ := analyticAt_snocAlphaBeta
      (fun j ↦ complexQuadricArg_mem_slitPlane_of_abs_im_lt hε P_last hv (P_prev j) hz.2)
      (fun h ↦ complexQuadricArg_mem_slitPlane_of_abs_im_lt hε P_last hv (Q_bdry h) hz.2)
    exact ((analyticAt_const.mul (hL.pow 2)).add (hα.mul hL)).add hβ
  have hrow_real : ∀ a (t : ℝ), snocRowZ s ε P_prev P_last v Q_bdry a (t : ℂ) =
      ((kansaPrevRowEval φ P_prev Q_bdry (P_last + t • v) a : ℝ) : ℂ) := fun a t ↦ by
    rcases a with j | k
    · refine Fin.lastCases (by simp [snocRowZ, kansaPrevRowEval]) (fun j₀ ↦ ?_) j
      simp [snocRowZ, kansaPrevRowEval, complexLaplacianPowerQuadricOnLine_ofReal, φ,
        radialBasis_powerQuadricProfile_eq]
    · simp [snocRowZ, kansaPrevRowEval, complexLaplacianPowerQuadricOnLine_ofReal, φ,
        radialBasis_powerQuadricProfile_eq]
  have hcol_real : ∀ b (t : ℝ), snocColZ s ε P_prev P_last v Q_bdry b (t : ℂ) =
      ((kansaPrevColEval φ P_prev Q_bdry (P_last + t • v) b : ℝ) : ℂ) := fun b t ↦ by
    rcases b with i | h
    · refine Fin.lastCases (by simp [snocColZ, kansaPrevColEval]) (fun i₀ ↦ ?_) i
      simp [snocColZ, kansaPrevColEval, complexLaplacianPowerQuadricOnLine_ofReal, φ,
        radialBasis_powerQuadricProfile_eq]
    · simp [snocColZ, kansaPrevColEval, complexPowerQuadricOnLine_ofReal, φ,
        radialBasis_powerQuadricProfile_eq]
  have hδZ_real : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, δZ (t : ℂ) = 0 := fun t _ ↦ by
    have hquad := det_augmentedKansaMatrix_snoc_eq_quadratic φ P_prev P_last Q_bdry
      (P_last + t • v)
    rw [show Fin.snoc P_prev P_last = P_snoc from rfl, hδ_zero (P_last + t • v)] at hquad
    have hcast : ((0 : ℝ) : ℂ) = δZ (t : ℂ) := by
      rw [hquad]; simp only [δZ, LZ, αZ, βZ, snocAlphaZ, snocBetaZ, kansaAlpha, kansaBeta,
        hrow_real, hcol_real, complexLaplacianPowerQuadricOnLine_ofReal, φ,
        radialBasis_powerQuadricProfile_eq, laplacian_powerQuadricBasis_self]; push_cast; rfl
    exact hcast.symm.trans Complex.ofReal_zero
  have himag := eq_zero_on_imag_Ioo_of_analyticOnNhd_complexKansaStripRect zero_lt_one hε
    hδZ_rect hδZ_real
  obtain ⟨hαZ_an, hβZ_an⟩ := analyticAt_snocAlphaBeta (s := s) (P_prev := P_prev) (Q_bdry := Q_bdry)
    (fun j ↦ complexQuadricArg_I_div_mem_slitPlane hε P_last hv (hP j))
    (fun h ↦ complexQuadricArg_I_div_mem_slitPlane hε P_last hv (hQ h))
  let c_lead : ℂ :=
    ((-(kansaMatrix φ P_prev Q_bdry).det * (4 * ε ^ 2 * s * (1 - s)) ^ 2 : ℝ) : ℂ)
  let G_s : ℝ → ℂ := fun τ ↦
    -((kansaMatrix φ P_prev Q_bdry).det : ℂ) * (imagLaplacianPoly d s ε τ : ℂ) ^ 2 +
      αZ (Complex.I * (τ : ℂ)) * (imagLaplacianPoly d s ε τ : ℂ) * rpowC (uR ε τ) (2 - s) +
      βZ (Complex.I * (τ : ℂ)) * rpowC (uR ε τ) (4 - 2 * s)
  have hG_zero : G_s =ᶠ[𝓝[<] (1 / ε)] 0 := by
    filter_upwards [Ioo_mem_nhdsLT (one_div_pos.mpr hε)] with τ hτ
    have hu : 0 < uR ε τ := uR_pos hε hτ
    have hz := congrArg (· * rpowC (uR ε τ) (4 - 2 * s)) (himag τ hτ)
    simp only [δZ, LZ, complexLaplacianPowerQuadricOnLine_self_mul_I s ε P_last hv hu.le,
      zero_mul] at hz
    have hp1 : rpowC (uR ε τ) (s - 2) ^ 2 * rpowC (uR ε τ) (4 - 2 * s) = 1 := by
      rw [sq, rpowC_mul hu, rpowC_mul hu, show s - 2 + (s - 2) + (4 - 2 * s) = 0 by ring,
        rpowC_zero]
    have hp2 : rpowC (uR ε τ) (s - 2) * rpowC (uR ε τ) (4 - 2 * s) = rpowC (uR ε τ) (2 - s) := by
      rw [rpowC_mul hu, show s - 2 + (4 - 2 * s) = 2 - s by ring]
    change G_s τ = 0; dsimp only [G_s]
    linear_combination hz + ((kansaMatrix φ P_prev Q_bdry).det : ℂ) *
        (imagLaplacianPoly d s ε τ : ℂ) ^ 2 * hp1 -
      αZ (Complex.I * (τ : ℂ)) * (imagLaplacianPoly d s ε τ : ℂ) * hp2
  have hG_lim : Tendsto G_s (𝓝[<] (1 / ε)) (𝓝 c_lead) := by
    have h1 := ((tendsto_imagLaplacianPoly_nhdsLT d s hε).pow 2).const_mul
      (-((kansaMatrix φ P_prev Q_bdry).det : ℂ))
    simpa [G_s, c_lead] using (h1.add (tendsto_an_poly_rpowC hε hαZ_an (2 - s) (by linarith))).add
      (tendsto_an_rpowC hε hβZ_an (4 - 2 * s) (by linarith))
  have hreal_zero : -(kansaMatrix φ P_prev Q_bdry).det * (4 * ε ^ 2 * s * (1 - s)) ^ 2 = 0 :=
    Complex.ofReal_eq_zero.mp (tendsto_nhds_unique hG_lim (tendsto_const_nhds.congr' hG_zero.symm))
  have h4ne : (4 * ε ^ 2 * s * (1 - s)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hε.ne')) hs0)
      (by linarith))
  exact hdet (neg_eq_zero.mp ((mul_eq_zero.mp hreal_zero).resolve_right h4ne))

/-- **Inductive deterministic non-vanishing for MultiQuadric Kansa matrices ($n \ge 1$)**. -/
theorem exists_mem_det_augmentedKansaMatrix_snoc_mq_ne_zero {d n m : ℕ} (hd : 0 < d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty)
    {ε : ℝ} (hε : 0 < ε) {P_prev : Fin n → EuclideanSpace ℝ (Fin d)}
    {P_last : EuclideanSpace ℝ (Fin d)} {Q_bdry : Fin m → EuclideanSpace ℝ (Fin d)}
    (hdet : (mqKansaMatrix ε P_prev Q_bdry).det ≠ 0)
    (hP : ∀ j : Fin n, P_prev j ≠ P_last) (hQ : ∀ h : Fin m, Q_bdry h ≠ P_last) :
    ∃ P ∈ Ω, (augmentedKansaMatrix (mqProfile ε) (Fin.snoc P_prev P_last) Q_bdry P).det ≠ 0 := by
  rw [mqKansaMatrix_def, funext (mqProfile_eq_powerQuadricProfile ε)] at hdet
  rw [funext (mqProfile_eq_powerQuadricProfile ε)]
  exact exists_mem_det_augmentedKansaMatrix_snoc_powerQuadric_ne_zero hd (by norm_num)
    (by norm_num) hΩ_open hΩ_ne hε hdet hP hQ

/-- **Inductive deterministic non-vanishing for IMQ Kansa matrices ($n \ge 1$)**. -/
theorem exists_mem_det_augmentedKansaMatrix_snoc_imq_ne_zero {d n m : ℕ} (hd : 0 < d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty)
    {ε : ℝ} (hε : 0 < ε) {P_prev : Fin n → EuclideanSpace ℝ (Fin d)}
    {P_last : EuclideanSpace ℝ (Fin d)} {Q_bdry : Fin m → EuclideanSpace ℝ (Fin d)}
    (hdet : (imqKansaMatrix ε P_prev Q_bdry).det ≠ 0)
    (hP : ∀ j : Fin n, P_prev j ≠ P_last) (hQ : ∀ h : Fin m, Q_bdry h ≠ P_last) :
    ∃ P ∈ Ω, (augmentedKansaMatrix (imqProfile ε) (Fin.snoc P_prev P_last) Q_bdry P).det ≠ 0 := by
  rw [imqKansaMatrix_def, funext (imqProfile_eq_powerQuadricProfile ε)] at hdet
  rw [funext (imqProfile_eq_powerQuadricProfile ε)]
  exact exists_mem_det_augmentedKansaMatrix_snoc_powerQuadric_ne_zero hd (by norm_num)
    (by norm_num) hΩ_open hΩ_ne hε hdet hP hQ

private theorem det_augmentedKansaMatrix_zero_pivot {d m' : ℕ} (φ : ℝ → ℝ)
    (P_int : Fin 0 → EuclideanSpace ℝ (Fin d))
    (Q_bdry : Fin (m' + 1) → EuclideanSpace ℝ (Fin d)) (P : EuclideanSpace ℝ (Fin d)) :
    let Ψ := kansaBoundaryEvalBlock φ Q_bdry
    (augmentedKansaMatrix φ P_int Q_bdry P).det =
      -(kansaBoundaryEvalBlock φ (Q_bdry ∘ Fin.succ)).det *
          Δ (radialBasis φ (Q_bdry 0)) P * radialBasis φ (Q_bdry 0) P +
        (-(∑ b : Fin m', Ψ.adjugate 0 b.succ * radialBasis φ (Q_bdry b.succ) P)) *
          Δ (radialBasis φ (Q_bdry 0)) P +
        (-(∑ a : Fin m', Ψ.adjugate a.succ 0 * Δ (radialBasis φ (Q_bdry a.succ)) P)) *
          radialBasis φ (Q_bdry 0) P +
        (Δ (radialBasis φ (0 : EuclideanSpace ℝ (Fin d))) 0 * Ψ.det -
          ∑ a : Fin m', ∑ b : Fin m', Δ (radialBasis φ (Q_bdry a.succ)) P *
            Ψ.adjugate a.succ b.succ * radialBasis φ (Q_bdry b.succ) P) := by
  let Ψ := kansaBoundaryEvalBlock φ Q_bdry
  let e : Fin (m' + 1) ≃ (Fin 0 ⊕ Fin (m' + 1)) :=
    { toFun := Sum.inr, invFun := Sum.elim Fin.elim0 id, left_inv := fun _ ↦ rfl
      right_inv := fun | Sum.inl i => Fin.elim0 i | Sum.inr _ => rfl }
  have hsub : (kansaMatrix φ P_int Q_bdry).submatrix e e = Ψ := by
    ext h k
    change kansaMatrix φ P_int Q_bdry (Sum.inr h) (Sum.inr k) = kansaBoundaryEvalBlock φ Q_bdry h k
    rw [kansaMatrix_inr_inr, kansaBoundaryEvalBlock_apply]
  have hadj_eq : ∀ r b : Fin (m' + 1),
      (kansaMatrix φ P_int Q_bdry).adjugate (Sum.inr r) (Sum.inr b) = Ψ.adjugate r b := fun r b ↦ by
    have h := congrFun (congrFun
      (Matrix.adjugate_submatrix_equiv_self e (kansaMatrix φ P_int Q_bdry)) r) b
    rw [hsub] at h; exact h.symm
  have hadj00 : Ψ.adjugate 0 0 = (kansaBoundaryEvalBlock φ (Q_bdry ∘ Fin.succ)).det := by
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
    simp only [Fin.val_zero, add_zero, pow_zero, one_mul, Fin.succAbove_zero]
    congr 1; ext h k; simp [Ψ, kansaBoundaryEvalBlock_apply]
  rw [det_augmentedKansaMatrix_eq_adjugate_sum, det_kansaMatrix_zero, Fintype.sum_sum_type]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
  have hsum2 : (∑ x : Fin (m' + 1), ∑ b : Fin 0 ⊕ Fin (m' + 1),
      Sum.elim (fun j ↦ Δ (radialBasis φ (P_int j)) P)
        (fun k ↦ Δ (radialBasis φ (Q_bdry k)) P) (Sum.inr x) *
      (kansaMatrix φ P_int Q_bdry).adjugate (Sum.inr x) b *
      Sum.elim (fun i ↦ Δ (radialBasis φ (P_int i)) P)
        (fun h ↦ radialBasis φ (Q_bdry h) P) b) =
      ∑ r : Fin (m' + 1), ∑ b : Fin (m' + 1),
        Δ (radialBasis φ (Q_bdry r)) P * Ψ.adjugate r b * radialBasis φ (Q_bdry b) P := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [Fintype.sum_sum_type]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, Sum.elim_inr, hadj_eq]
  rw [hsum2, Fin.sum_univ_succ]; simp_rw [Fin.sum_univ_succ]; rw [hadj00, Finset.sum_add_distrib]
  have h1 : (∑ b : Fin m', Δ (radialBasis φ (Q_bdry 0)) P * Ψ.adjugate 0 b.succ *
      radialBasis φ (Q_bdry b.succ) P) =
      (∑ b : Fin m', Ψ.adjugate 0 b.succ * radialBasis φ (Q_bdry b.succ) P) *
        Δ (radialBasis φ (Q_bdry 0)) P := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : (∑ a : Fin m', Δ (radialBasis φ (Q_bdry a.succ)) P * Ψ.adjugate a.succ 0 *
      radialBasis φ (Q_bdry 0) P) =
      (∑ a : Fin m', Ψ.adjugate a.succ 0 * Δ (radialBasis φ (Q_bdry a.succ)) P) *
        radialBasis φ (Q_bdry 0) P := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, h2]; ring

private noncomputable def zeroPivotGamma1 {d m' : ℕ} (s ε : ℝ)
    (Q_bdry : Fin (m' + 1) → EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d)) (z : ℂ) : ℂ :=
  -(∑ b : Fin m',
    ((kansaBoundaryEvalBlock (powerQuadricProfile s ε) Q_bdry).adjugate 0 b.succ : ℂ) *
      complexPowerQuadricOnLine s ε (Q_bdry 0) v (Q_bdry b.succ) z)
private noncomputable def zeroPivotGamma2 {d m' : ℕ} (s ε : ℝ)
    (Q_bdry : Fin (m' + 1) → EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d)) (z : ℂ) : ℂ :=
  -(∑ a : Fin m',
    ((kansaBoundaryEvalBlock (powerQuadricProfile s ε) Q_bdry).adjugate a.succ 0 : ℂ) *
      complexLaplacianPowerQuadricOnLine s ε (Q_bdry 0) v (Q_bdry a.succ) z)
private noncomputable def zeroPivotGamma0 {d m' : ℕ} (s ε : ℝ)
    (Q_bdry : Fin (m' + 1) → EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d)) (z : ℂ) : ℂ :=
  let Ψ := kansaBoundaryEvalBlock (powerQuadricProfile s ε) Q_bdry;
  ((2 * (d : ℝ) * s * ε ^ 2 * Ψ.det : ℝ) : ℂ) -
    ∑ a : Fin m', ∑ b : Fin m',
      complexLaplacianPowerQuadricOnLine s ε (Q_bdry 0) v (Q_bdry a.succ) z *
        (Ψ.adjugate a.succ b.succ : ℂ) *
        complexPowerQuadricOnLine s ε (Q_bdry 0) v (Q_bdry b.succ) z
private theorem analyticAt_zeroPivotGamma {d m' : ℕ} {s ε : ℝ}
    {Q_bdry : Fin (m' + 1) → EuclideanSpace ℝ (Fin d)} {v : EuclideanSpace ℝ (Fin d)} {z : ℂ}
    (hQ : ∀ a : Fin m', complexQuadricArg ε (Q_bdry 0) v (Q_bdry a.succ) z ∈ Complex.slitPlane) :
    AnalyticAt ℂ (zeroPivotGamma1 s ε Q_bdry v) z ∧
      AnalyticAt ℂ (zeroPivotGamma2 s ε Q_bdry v) z ∧
      AnalyticAt ℂ (zeroPivotGamma0 s ε Q_bdry v) z :=
  ⟨(Finset.univ.analyticAt_fun_sum fun b _ ↦ analyticAt_const.fun_mul
      (analyticAt_complexPowerQuadricOnLine_of_slitPlane s ε _ v _ (hQ b))).fun_neg,
    (Finset.univ.analyticAt_fun_sum fun a _ ↦ analyticAt_const.fun_mul
      (analyticAt_complexLaplacianPowerQuadricOnLine_of_slitPlane s ε _ v _ (hQ a))).fun_neg,
    analyticAt_const.fun_sub (Finset.univ.analyticAt_fun_sum fun a _ ↦
      Finset.univ.analyticAt_fun_sum fun b _ ↦
        (((analyticAt_complexLaplacianPowerQuadricOnLine_of_slitPlane s ε _ v _ (hQ a)).fun_mul
          analyticAt_const).fun_mul
          (analyticAt_complexPowerQuadricOnLine_of_slitPlane s ε _ v _ (hQ b))))⟩

private theorem zero_step_imag_vanishing {d m' : ℕ} (hd : 0 < d) (s : ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty)
    {ε : ℝ} (hε : 0 < ε) (P_int : Fin 0 → EuclideanSpace ℝ (Fin d))
    {Q_bdry : Fin (m' + 1) → EuclideanSpace ℝ (Fin d)} (hQ : Function.Injective Q_bdry)
    (h_all : ∀ P ∈ Ω, (augmentedKansaMatrix (powerQuadricProfile s ε) P_int Q_bdry P).det = 0) :
    ∃ γ₁Z γ₂Z γ₀Z : ℂ → ℂ, AnalyticAt ℂ γ₁Z (Complex.I / (ε : ℂ)) ∧
      AnalyticAt ℂ γ₂Z (Complex.I / (ε : ℂ)) ∧ AnalyticAt ℂ γ₀Z (Complex.I / (ε : ℂ)) ∧
      ∀ τ ∈ Set.Ioo (0 : ℝ) (1 / ε),
        -((kansaBoundaryEvalBlock (powerQuadricProfile s ε) (Q_bdry ∘ Fin.succ)).det : ℂ) *
            (imagLaplacianPoly d s ε τ : ℂ) * rpowC (uR ε τ) (s - 2) * rpowC (uR ε τ) s +
          γ₁Z (Complex.I * (τ : ℂ)) * (imagLaplacianPoly d s ε τ : ℂ) * rpowC (uR ε τ) (s - 2) +
          γ₂Z (Complex.I * (τ : ℂ)) * rpowC (uR ε τ) s + γ₀Z (Complex.I * (τ : ℂ)) = 0 := by
  let φ := powerQuadricProfile s ε; obtain ⟨P₀, hP₀⟩ := hΩ_ne
  have hδ_zero : ∀ P, (augmentedKansaMatrix φ P_int Q_bdry P).det = 0 := fun P ↦
    congrFun ((analyticOnNhd_det_augmentedKansaMatrix_powerQuadricProfile s ε P_int
      Q_bdry).eq_of_eventuallyEq (fun _ _ ↦ analyticAt_const)
      (Filter.eventually_of_mem (hΩ_open.mem_nhds hP₀) h_all)) P
  let A₀ := Q_bdry 0; let v : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have hv : ‖v‖ = 1 := by simp [v]
  let D' : ℝ := (kansaBoundaryEvalBlock φ (Q_bdry ∘ Fin.succ)).det
  have hQ_ne : ∀ a : Fin m', Q_bdry a.succ ≠ A₀ := fun a heq ↦ Fin.succ_ne_zero a (hQ heq)
  let L₀ := complexLaplacianPowerQuadricOnLine s ε A₀ v A₀
  let Φ₀ := complexPowerQuadricOnLine s ε A₀ v A₀
  let γ₁Z := zeroPivotGamma1 s ε Q_bdry v; let γ₂Z := zeroPivotGamma2 s ε Q_bdry v
  let γ₀Z := zeroPivotGamma0 s ε Q_bdry v
  let δ₀Z : ℂ → ℂ := fun z ↦ -(D' : ℂ) * L₀ z * Φ₀ z + γ₁Z z * L₀ z + γ₂Z z * Φ₀ z + γ₀Z z
  have hδ₀_rect : AnalyticOnNhd ℂ δ₀Z (complexKansaStripRect 1 ε) := fun z hz ↦ by
    have hL := analyticAt_complexLaplacianPowerQuadricOnLine_of_slitPlane s ε A₀ v A₀
      (complexQuadricArg_mem_slitPlane_of_abs_im_lt hε A₀ hv A₀ hz.2)
    have hΦ := analyticAt_complexPowerQuadricOnLine_of_slitPlane s ε A₀ v A₀
      (complexQuadricArg_mem_slitPlane_of_abs_im_lt hε A₀ hv A₀ hz.2)
    obtain ⟨hγ₁, hγ₂, hγ₀⟩ := analyticAt_zeroPivotGamma (s := s) (Q_bdry := Q_bdry)
      fun a ↦ complexQuadricArg_mem_slitPlane_of_abs_im_lt hε A₀ hv (Q_bdry a.succ) hz.2
    exact (((analyticAt_const.mul hL).mul hΦ).add (hγ₁.mul hL)).add (hγ₂.mul hΦ) |>.add hγ₀
  have hδ₀_real : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, δ₀Z (t : ℂ) = 0 := fun t _ ↦ by
    have hpiv := det_augmentedKansaMatrix_zero_pivot φ P_int Q_bdry (A₀ + t • v)
    rw [hδ_zero (A₀ + t • v)] at hpiv
    have hcast : ((0 : ℝ) : ℂ) = δ₀Z (t : ℂ) := by
      rw [hpiv]; simp only [δ₀Z, L₀, Φ₀, γ₁Z, γ₂Z, γ₀Z, zeroPivotGamma1, zeroPivotGamma2,
        zeroPivotGamma0, D', A₀, complexPowerQuadricOnLine_ofReal,
        complexLaplacianPowerQuadricOnLine_ofReal, φ, radialBasis_powerQuadricProfile_eq,
        laplacian_powerQuadricBasis_self]; push_cast; rfl
    exact hcast.symm.trans Complex.ofReal_zero
  have himag := eq_zero_on_imag_Ioo_of_analyticOnNhd_complexKansaStripRect zero_lt_one hε
    hδ₀_rect hδ₀_real
  obtain ⟨hγ₁_I, hγ₂_I, hγ₀_I⟩ := analyticAt_zeroPivotGamma (s := s) (Q_bdry := Q_bdry)
    fun a ↦ complexQuadricArg_I_div_mem_slitPlane hε A₀ hv (hQ_ne a)
  refine ⟨γ₁Z, γ₂Z, γ₀Z, hγ₁_I, hγ₂_I, hγ₀_I, fun τ hτ ↦ ?_⟩
  have hu : 0 ≤ uR ε τ := (uR_pos hε hτ).le; have hz := himag τ hτ
  simp only [δ₀Z, L₀, Φ₀, D', φ, complexLaplacianPowerQuadricOnLine_self_mul_I s ε A₀ hv hu,
    complexPowerQuadricOnLine_self_mul_I s ε A₀ hv hu] at hz
  rw [← mul_assoc (-(D' : ℂ)), ← mul_assoc (γ₁Z _)] at hz; exact hz

/-- **Base-step ($n = 0$) deterministic non-vanishing for Inverse MultiQuadric Kansa matrices**. -/
theorem exists_mem_det_augmentedKansaMatrix_zero_imq_ne_zero {d m : ℕ} (hd : 0 < d) (hm : 1 ≤ m)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty)
    {ε : ℝ} (hε : 0 < ε) (P_int : Fin 0 → EuclideanSpace ℝ (Fin d))
    {Q_bdry : Fin m → EuclideanSpace ℝ (Fin d)} (hQ : Function.Injective Q_bdry) :
    ∃ P ∈ Ω, (augmentedKansaMatrix (imqProfile ε) P_int Q_bdry P).det ≠ 0 := by
  by_contra h_all; push Not at h_all; obtain ⟨m', rfl⟩ := Nat.exists_eq_add_one.mpr hm
  have hφ_eq : imqProfile ε = powerQuadricProfile (-1 / 2) ε :=
    funext (imqProfile_eq_powerQuadricProfile ε)
  rw [hφ_eq] at h_all
  obtain ⟨γ₁Z, γ₂Z, γ₀Z, hγ₁_an, hγ₂_an, hγ₀_an, himag⟩ :=
    zero_step_imag_vanishing hd (-1 / 2) hΩ_open hΩ_ne hε P_int hQ h_all
  let D' := (kansaBoundaryEvalBlock (powerQuadricProfile (-1 / 2) ε) (Q_bdry ∘ Fin.succ)).det
  have hD'_ne : D' ≠ 0 := by
    change (kansaBoundaryEvalBlock (powerQuadricProfile (-1 / 2) ε) (Q_bdry ∘ Fin.succ)).det ≠ 0
    rw [← hφ_eq, show kansaBoundaryEvalBlock (imqProfile ε) (Q_bdry ∘ Fin.succ) =
      imqBoundaryMatrix ε (Q_bdry ∘ Fin.succ) by
      ext; rw [kansaBoundaryEvalBlock_apply, imqBoundaryMatrix_apply, radialBasis_apply,
        imqProfile_def]]
    exact det_imqBoundaryMatrix_ne_zero hε (hQ.comp (Fin.succ_injective m'))
  let G_imq : ℝ → ℂ := fun τ ↦ -(D' : ℂ) * (imagLaplacianPoly d (-1 / 2) ε τ : ℂ) +
    γ₁Z (Complex.I * (τ : ℂ)) * (imagLaplacianPoly d (-1 / 2) ε τ : ℂ) * rpowC (uR ε τ) (1 / 2) +
    γ₂Z (Complex.I * (τ : ℂ)) * rpowC (uR ε τ) (5 / 2) +
    γ₀Z (Complex.I * (τ : ℂ)) * rpowC (uR ε τ) 3
  have hG_zero : G_imq =ᶠ[𝓝[<] (1 / ε)] 0 := by
    filter_upwards [Ioo_mem_nhdsLT (one_div_pos.mpr hε)] with τ hτ
    have hu : 0 < uR ε τ := uR_pos hε hτ
    have hz := congrArg (· * rpowC (uR ε τ) 3) (himag τ hτ); simp only [zero_mul] at hz
    have hp0 : rpowC (uR ε τ) (-1 / 2 - 2) * rpowC (uR ε τ) (-1 / 2) * rpowC (uR ε τ) 3 = 1 := by
      rw [rpowC_mul hu, rpowC_mul hu, show (-1 / 2 - 2 : ℝ) + (-1 / 2) + 3 = 0 by ring, rpowC_zero]
    have hp1 : rpowC (uR ε τ) (-1 / 2 - 2) * rpowC (uR ε τ) 3 = rpowC (uR ε τ) (1 / 2) := by
      rw [rpowC_mul hu, show (-1 / 2 - 2 : ℝ) + 3 = 1 / 2 by ring]
    have hp2 : rpowC (uR ε τ) (-1 / 2) * rpowC (uR ε τ) 3 = rpowC (uR ε τ) (5 / 2) := by
      rw [rpowC_mul hu, show (-1 / 2 : ℝ) + 3 = 5 / 2 by ring]
    change G_imq τ = 0; dsimp only [G_imq, D'] at hz ⊢
    linear_combination hz + (D' : ℂ) * (imagLaplacianPoly d (-1 / 2) ε τ : ℂ) * hp0 -
      γ₁Z (Complex.I * (τ : ℂ)) * (imagLaplacianPoly d (-1 / 2) ε τ : ℂ) * hp1 -
      γ₂Z (Complex.I * (τ : ℂ)) * hp2
  let c_lim : ℂ := (-(D' : ℂ)) * ((4 * ε ^ 2 * (-1 / 2 : ℝ) * (1 - (-1 / 2 : ℝ)) : ℝ) : ℂ)
  have hG_lim : Tendsto G_imq (𝓝[<] (1 / ε)) (𝓝 c_lim) := by
    have h1 := (tendsto_imagLaplacianPoly_nhdsLT d (-1 / 2) hε).const_mul (-(D' : ℂ))
    simpa [G_imq, c_lim] using ((h1.add (tendsto_an_poly_rpowC hε hγ₁_an (1 / 2) (by norm_num))).add
      (tendsto_an_rpowC hε hγ₂_an (5 / 2) (by norm_num))).add
      (tendsto_an_rpowC hε hγ₀_an 3 (by norm_num))
  have hc_zero := tendsto_nhds_unique hG_lim (tendsto_const_nhds.congr' hG_zero.symm)
  have hr_zero : 3 * ε ^ 2 * D' = 0 := Complex.ofReal_eq_zero.mp
    ((show ((3 * ε ^ 2 * D' : ℝ) : ℂ) = c_lim by simp only [c_lim]; push_cast; ring).trans hc_zero)
  exact hD'_ne ((mul_eq_zero.mp hr_zero).resolve_left
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 hε.ne')))

/-- **Base-step ($n = 0$) deterministic non-vanishing for MultiQuadric Kansa matrices**. -/
theorem exists_mem_det_augmentedKansaMatrix_zero_mq_ne_zero {d m : ℕ} (hd : 0 < d) (hm : 1 ≤ m)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty)
    {ε : ℝ} (hε : 0 < ε) (P_int : Fin 0 → EuclideanSpace ℝ (Fin d))
    {Q_bdry : Fin m → EuclideanSpace ℝ (Fin d)} (hQ : Function.Injective Q_bdry) :
    ∃ P ∈ Ω, (augmentedKansaMatrix (mqProfile ε) P_int Q_bdry P).det ≠ 0 := by
  by_contra h_all; push Not at h_all; obtain ⟨m', rfl⟩ := Nat.exists_eq_add_one.mpr hm
  have hφ_eq : mqProfile ε = powerQuadricProfile (1 / 2) ε :=
    funext (mqProfile_eq_powerQuadricProfile ε)
  rw [hφ_eq] at h_all
  obtain ⟨γ₁Z, γ₂Z, γ₀Z, hγ₁_an, hγ₂_an, hγ₀_an, himag⟩ :=
    zero_step_imag_vanishing hd (1 / 2) hΩ_open hΩ_ne hε P_int hQ h_all
  let D' := (kansaBoundaryEvalBlock (powerQuadricProfile (1 / 2) ε) (Q_bdry ∘ Fin.succ)).det
  have hD'_ne : D' ≠ 0 := by
    change (kansaBoundaryEvalBlock (powerQuadricProfile (1 / 2) ε) (Q_bdry ∘ Fin.succ)).det ≠ 0
    rw [← hφ_eq, show kansaBoundaryEvalBlock (mqProfile ε) (Q_bdry ∘ Fin.succ) =
      mqBoundaryMatrix ε (Q_bdry ∘ Fin.succ) by
      ext; rw [kansaBoundaryEvalBlock_apply, mqBoundaryMatrix_apply, radialBasis_apply,
        mqProfile_def]]
    exact det_mqBoundaryMatrix_ne_zero hε (hQ.comp (Fin.succ_injective m'))
  let z₀ : ℂ := Complex.I / (ε : ℂ); have hg_lim := tendsto_imagLaplacianPoly_nhdsLT d (1 / 2) hε
  let g_lim_c : ℂ := ((4 * ε ^ 2 * (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) : ℝ) : ℂ)
  by_cases hγ₁0 : γ₁Z z₀ = 0
  · let hfac := fun τ : ℝ ↦ Complex.I * (-rpowC (uR ε τ) (1 / 2) / ((ε * (1 + ε * τ) : ℝ) : ℂ))
    let G_mq : ℝ → ℂ := fun τ ↦ -(D' : ℂ) * (imagLaplacianPoly d (1 / 2) ε τ : ℂ) +
      slope γ₁Z z₀ (Complex.I * (τ : ℂ)) * hfac τ * (imagLaplacianPoly d (1 / 2) ε τ : ℂ) +
      γ₂Z (Complex.I * (τ : ℂ)) * rpowC (uR ε τ) (3 / 2) +
      γ₀Z (Complex.I * (τ : ℂ)) * rpowC (uR ε τ) 1
    have hG_zero : G_mq =ᶠ[𝓝[<] (1 / ε)] 0 := by
      filter_upwards [Ioo_mem_nhdsLT (one_div_pos.mpr hε)] with τ hτ
      have hu : 0 < uR ε τ := uR_pos hε hτ
      have hden_pos : 0 < ε * (1 + ε * τ) := mul_pos hε (by linarith [mul_pos hε hτ.1])
      have hsub : Complex.I * (τ : ℂ) - z₀ = Complex.I * ((τ - 1 / ε : ℝ) : ℂ) := by
        simp only [z₀]; push_cast; ring
      have hz_ne : Complex.I * (τ : ℂ) - z₀ ≠ 0 := hsub ▸
        mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hτ.2.ne))
      have hz := congrArg (· * rpowC (uR ε τ) 1) (himag τ hτ); simp only [zero_mul] at hz
      have hp0 : rpowC (uR ε τ) (1 / 2 - 2) * rpowC (uR ε τ) (1 / 2) * rpowC (uR ε τ) 1 = 1 := by
        rw [rpowC_mul hu, rpowC_mul hu, show (1 / 2 - 2 : ℝ) + (1 / 2) + 1 = 0 by ring, rpowC_zero]
      have hp2 : rpowC (uR ε τ) (1 / 2) * rpowC (uR ε τ) 1 = rpowC (uR ε τ) (3 / 2) := by
        rw [rpowC_mul hu, show (1 / 2 : ℝ) + 1 = 3 / 2 by ring]
      have hp1 : slope γ₁Z z₀ (Complex.I * (τ : ℂ)) * hfac τ =
          γ₁Z (Complex.I * (τ : ℂ)) * rpowC (uR ε τ) (1 / 2 - 2) * rpowC (uR ε τ) 1 := by
        rw [slope_def_field, hγ₁0, sub_zero]
        have ht1 : ((τ - 1 / ε : ℝ) : ℂ) = -(uR ε τ : ℂ) / ((ε * (1 + ε * τ) : ℝ) : ℂ) := by
          rw [show τ - 1 / ε = -uR ε τ / (ε * (1 + ε * τ)) by
            rw [eq_div_iff hden_pos.ne']; simp only [uR]; field_simp [hε.ne']; ring,
            Complex.ofReal_div, Complex.ofReal_neg]
        have hr2 : (uR ε τ : ℂ) * (rpowC (uR ε τ) (1 / 2 - 2) * rpowC (uR ε τ) 1) =
            rpowC (uR ε τ) (1 / 2) := by
          rw [← rpowC_one, rpowC_mul hu, rpowC_mul hu,
            show (1 : ℝ) + (1 / 2 - 2 + 1) = 1 / 2 by ring]
        have hzc : (Complex.I * (τ : ℂ) - z₀) * (rpowC (uR ε τ) (1 / 2 - 2) * rpowC (uR ε τ) 1) =
            hfac τ := by
          simp only [hfac]; rw [hsub, ht1]
          calc Complex.I * (-(uR ε τ : ℂ) / ((ε * (1 + ε * τ) : ℝ) : ℂ)) *
                  (rpowC (uR ε τ) (1 / 2 - 2) * rpowC (uR ε τ) 1)
              = Complex.I * (-((uR ε τ : ℂ) * (rpowC (uR ε τ) (1 / 2 - 2) * rpowC (uR ε τ) 1)) /
                  ((ε * (1 + ε * τ) : ℝ) : ℂ)) := by ring
            _ = Complex.I * (-rpowC (uR ε τ) (1 / 2) / ((ε * (1 + ε * τ) : ℝ) : ℂ)) := by rw [hr2]
        rw [← hzc, ← mul_assoc, div_mul_cancel₀ _ hz_ne, mul_assoc]
      change G_mq τ = 0; dsimp only [G_mq, D'] at hz ⊢
      linear_combination hz + (D' : ℂ) * (imagLaplacianPoly d (1 / 2) ε τ : ℂ) * hp0 +
        (imagLaplacianPoly d (1 / 2) ε τ : ℂ) * hp1 - γ₂Z (Complex.I * (τ : ℂ)) * hp2
    have hz_nhdsNE : Tendsto (fun τ : ℝ ↦ Complex.I * (τ : ℂ)) (𝓝[<] (1 / ε)) (𝓝[≠] z₀) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_mul_I_nhdsLT ε) ?_
      filter_upwards [self_mem_nhdsWithin] with τ (hτ : τ < 1 / ε)
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; intro heq
      have hsub : Complex.I * ((τ - 1 / ε : ℝ) : ℂ) = 0 :=
        (by simp only [z₀]; push_cast; ring :
          Complex.I * ((τ - 1 / ε : ℝ) : ℂ) = Complex.I * (τ : ℂ) - z₀).trans (sub_eq_zero.mpr heq)
      exact hτ.ne (sub_eq_zero.mp (Complex.ofReal_eq_zero.mp
        ((mul_eq_zero.mp hsub).resolve_left Complex.I_ne_zero)))
    have hslope_lim := hγ₁_an.differentiableAt.hasDerivAt.tendsto_slope.comp hz_nhdsNE
    have hfactor_lim : Tendsto hfac (𝓝[<] (1 / ε)) (𝓝 0) := by
      have hden_cont : Continuous (fun τ : ℝ ↦ ((ε * (1 + ε * τ) : ℝ) : ℂ)) := by fun_prop
      have hden : Tendsto (fun τ : ℝ ↦ ((ε * (1 + ε * τ) : ℝ) : ℂ)) (𝓝[<] (1 / ε))
          (𝓝 ((2 * ε : ℝ) : ℂ)) :=
        (congrArg Complex.ofReal (by field_simp [hε.ne']; ring : ε * (1 + ε * (1 / ε)) = 2 * ε)) ▸
          (hden_cont.tendsto (1 / ε)).mono_left nhdsWithin_le_nhds
      simpa [hfac] using (((tendsto_rpowC_uR_nhdsLT hε (1 / 2) (by norm_num)).neg.div hden
        (Complex.ofReal_ne_zero.mpr (by positivity))).const_mul Complex.I)
    have hG_lim : Tendsto G_mq (𝓝[<] (1 / ε)) (𝓝 (-(D' : ℂ) * g_lim_c)) := by
      have h2 : Tendsto (fun τ : ℝ ↦ slope γ₁Z z₀ (Complex.I * (τ : ℂ)) * hfac τ *
          (imagLaplacianPoly d (1 / 2) ε τ : ℂ)) (𝓝[<] (1 / ε)) (𝓝 0) := by
        simpa using (hslope_lim.mul hfactor_lim).mul hg_lim
      simpa [G_mq, g_lim_c] using (((hg_lim.const_mul (-(D' : ℂ))).add h2).add
        (tendsto_an_rpowC hε hγ₂_an (3 / 2) (by norm_num))).add
        (tendsto_an_rpowC hε hγ₀_an 1 (by norm_num))
    have hc_zero := tendsto_nhds_unique hG_lim (tendsto_const_nhds.congr' hG_zero.symm)
    have hr_zero : -D' * ε ^ 2 = 0 := Complex.ofReal_eq_zero.mp ((show ((-D' * ε ^ 2 : ℝ) : ℂ) =
      -(D' : ℂ) * g_lim_c by simp only [g_lim_c]; push_cast; ring).trans hc_zero)
    exact hD'_ne (neg_eq_zero.mp ((mul_eq_zero.mp hr_zero).resolve_right (pow_ne_zero 2 hε.ne')))
  · let G_mq : ℝ → ℂ := fun τ ↦
      -(D' : ℂ) * (imagLaplacianPoly d (1 / 2) ε τ : ℂ) * rpowC (uR ε τ) (1 / 2) +
        γ₁Z (Complex.I * (τ : ℂ)) * (imagLaplacianPoly d (1 / 2) ε τ : ℂ) +
        γ₂Z (Complex.I * (τ : ℂ)) * rpowC (uR ε τ) 2 +
        γ₀Z (Complex.I * (τ : ℂ)) * rpowC (uR ε τ) (3 / 2)
    have hG_zero : G_mq =ᶠ[𝓝[<] (1 / ε)] 0 := by
      filter_upwards [Ioo_mem_nhdsLT (one_div_pos.mpr hε)] with τ hτ
      have hu : 0 < uR ε τ := uR_pos hε hτ
      have hz := congrArg (· * rpowC (uR ε τ) (3 / 2)) (himag τ hτ); simp only [zero_mul] at hz
      have hp0 : rpowC (uR ε τ) (1 / 2 - 2) * rpowC (uR ε τ) (1 / 2) *
          rpowC (uR ε τ) (3 / 2) = rpowC (uR ε τ) (1 / 2) := by
        rw [rpowC_mul hu, rpowC_mul hu, show (1 / 2 - 2 : ℝ) + (1 / 2) + 3 / 2 = 1 / 2 by ring]
      have hp1 : rpowC (uR ε τ) (1 / 2 - 2) * rpowC (uR ε τ) (3 / 2) = 1 := by
        rw [rpowC_mul hu, show (1 / 2 - 2 : ℝ) + 3 / 2 = 0 by ring, rpowC_zero]
      have hp2 : rpowC (uR ε τ) (1 / 2) * rpowC (uR ε τ) (3 / 2) = rpowC (uR ε τ) 2 := by
        rw [rpowC_mul hu, show (1 / 2 : ℝ) + 3 / 2 = 2 by ring]
      change G_mq τ = 0; dsimp only [G_mq, D'] at hz ⊢
      linear_combination hz + (D' : ℂ) * (imagLaplacianPoly d (1 / 2) ε τ : ℂ) * hp0 -
        γ₁Z (Complex.I * (τ : ℂ)) * (imagLaplacianPoly d (1 / 2) ε τ : ℂ) * hp1 -
        γ₂Z (Complex.I * (τ : ℂ)) * hp2
    have hG_lim : Tendsto G_mq (𝓝[<] (1 / ε)) (𝓝 (γ₁Z z₀ * g_lim_c)) := by
      have h1 : Tendsto (fun τ : ℝ ↦ -(D' : ℂ) * (imagLaplacianPoly d (1 / 2) ε τ : ℂ) *
          rpowC (uR ε τ) (1 / 2)) (𝓝[<] (1 / ε)) (𝓝 0) := by
        simpa using (hg_lim.const_mul (-(D' : ℂ))).mul
          (tendsto_rpowC_uR_nhdsLT hε (1 / 2) (by norm_num))
      have h2 := (hγ₁_an.continuousAt.tendsto.comp (tendsto_mul_I_nhdsLT ε)).mul hg_lim
      simpa [G_mq, g_lim_c] using ((h1.add h2).add (tendsto_an_rpowC hε hγ₂_an 2 (by norm_num))).add
        (tendsto_an_rpowC hε hγ₀_an (3 / 2) (by norm_num))
    have hc_zero := tendsto_nhds_unique hG_lim (tendsto_const_nhds.congr' hG_zero.symm)
    have hg_ne : g_lim_c ≠ 0 := (show g_lim_c = ((ε ^ 2 : ℝ) : ℂ) by
      simp only [g_lim_c]; push_cast; ring) ▸ Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hε.ne')
    exact hγ₁0 ((mul_eq_zero.mp hc_zero).resolve_right hg_ne)

end Papers.arxiv_2403_18017
