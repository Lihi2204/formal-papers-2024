module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abraham Khan, Arvind K. Saibaba,
   "Parametric Kernel Low-Rank Approximations Using Tensor Train Decomposition",
   arXiv:2406.06344, https://arxiv.org/abs/2406.06344, DOI: https://doi.org/10.1137/24m1663879.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.AnalyticTensorChebyshev
public import Papers.arxiv_2406_06344.Defs
public import Papers.arxiv_2406_06344.MatrixTensorAlgebra

import PaperLib.NumericalAnalysis.Approximation.ChebyshevZeroBasis
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Chebyshev Interpolation, Lebesgue Stability, and PTTK Error & Compression Bounds

Formalization of Sections 2.4 and 3.3 of Abraham Khan and Arvind K. Saibaba,
*Parametric Kernel Low-Rank Approximations Using Tensor Train Decomposition* (`arXiv:2406.06344`),
under standard Lean axioms:

1. **Section 2.4 (Chebyshev basis identity, Kronecker delta, and Lemma 2.1 `lem:cheb_bound`)**:
   Identifies `chebBasisPoly` with the first-kind Chebyshev-zero Lagrange basis polynomial under
   affine rescaling and node reversal, establishes exact nodal interpolation, bridges
   `chebInterpMulti` to `NumericalAnalysis.tensorChebyshevInterp`, proves the parametric kernel
   matrix identity (`eqn:paramkernelmatrix`), and proves Lemma 2.1 (`lemma_cheb_bound`).
2. **Section 3.3 (Proposition 3.1 `prop:error`)**:
   Defines the standing Gevrey-1 analytic derivative regularity predicate `HasAnalyticDerivBound`
   and proves both the pointwise (`proposition_error_pointwise`) and supremum
   (`proposition_error`) PTTK approximation error bounds.
3. **Section 3.3 (Proposition 3.2 `prop:compress`, constructive TT rank bound, literal `r_1 = 1`
   counterexample, and joint witness)**:
   Gives a fully constructive tensor-train representation of multilinear mode contractions with
   bond ranks `compressTTRank D p k = min (p ^ k) (p ^ (D - k))`, proves the sharp repaired
   Proposition 3.2 (`proposition_compress`), proves a counterexample to the literal `r_1 = 1`
   typographical slip in the source statement (`counterexample_compress_literal_r1_eq_one`), and
   exhibits a concrete non-degenerate parametric kernel witness (`witness_prop_error_and_compress`).
-/

public section

namespace Papers.arxiv_2406_06344

open scoped BigOperators Matrix ContDiff

/-! ### 1. Section 2.4: Chebyshev Basis Identity, Interpolation Bridge, and Lemma 2.1 -/

private lemma eval_T_neg (k : ℕ) (x : ℝ) :
    (Polynomial.Chebyshev.T ℝ k).eval (-x) =
      (-1 : ℝ) ^ k * (Polynomial.Chebyshev.T ℝ k).eval x := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp
    | 1 => simp
    | k + 2 =>
      have hrec : Polynomial.Chebyshev.T ℝ ((k + 2 : ℕ) : ℤ) =
          2 * Polynomial.X * Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ) -
            Polynomial.Chebyshev.T ℝ (k : ℤ) := by
        simp [Nat.cast_add]
      rw [hrec]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
      rw [ih (k + 1) (by omega), ih k (by omega)]
      ring

/-- Reversing the index of a first-kind Chebyshev node negates the node:
`chebNode n hn i.rev = -chebNode n hn i`. -/
theorem chebNode_rev (n : ℕ) (hn : 1 ≤ n) (i : Fin n) :
    chebNode n hn i.rev = -chebNode n hn i := by
  rw [chebNode_def, chebNode_def, NumericalAnalysis.chebyshevZeroNodeFin_def,
    NumericalAnalysis.chebyshevZeroNodeFin_def, Polynomial.Chebyshev.chebyshevZeroNode_def,
    Polynomial.Chebyshev.chebyshevZeroNode_def]
  have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn
  have hrev : ((i.rev.cast (Nat.sub_add_cancel hn).symm : Fin (n - 1 + 1)) : ℕ) = n - 1 - i.1 := by
    simp [Fin.rev]; omega
  have hrev_real : (((n - 1 - i.1 : ℕ) : ℝ)) = (n : ℝ) - 1 - (i.1 : ℝ) := by
    have h1 : i.1 ≤ n - 1 := Nat.le_sub_one_of_lt i.2
    have h2 : 1 ≤ n := hn
    rw [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_one]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hrev, hrev_real, hcast]
  have hang :
      (2 * ((n : ℝ) - 1 - (i.1 : ℝ)) + 1) * Real.pi / (2 * (n : ℝ)) =
        Real.pi - (2 * (i.1 : ℝ) + 1) * Real.pi / (2 * (n : ℝ)) := by
    field_simp [hn0]; ring
  rw [hang, Real.cos_pi_sub]
  rfl

/-- Exact identification of `chebBasisPoly` with the reversed first-kind Chebyshev-zero Lagrange
basis polynomial composed with `boxToRef` (valid unconditionally for all `a, b, x : ℝ`). -/
theorem chebBasisPoly_eq_chebyshevZeroBasisFin_rev (a b : ℝ) (n : ℕ) (hn : 1 ≤ n)
    (i : Fin n) (x : ℝ) :
    chebBasisPoly a b n hn i x =
      NumericalAnalysis.chebyshevZeroBasisFin n hn i.rev (NumericalAnalysis.boxToRef a b x) := by
  rw [chebBasisPoly_def, NumericalAnalysis.chebyshevZeroBasisFin_def,
    Polynomial.Chebyshev.chebyshevZeroLagrangeBasis_eq_chebyshevZeroLagrangePoly,
    Polynomial.Chebyshev.chebyshevZeroLagrangePoly_def]
  simp only [Polynomial.eval_smul, Polynomial.eval_add, Polynomial.Chebyshev.T_zero,
    Polynomial.eval_one, Polynomial.eval_finsetSum, smul_eq_mul]
  have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn
  have hIco : Finset.Ico 1 n = Finset.Icc 1 (n - 1) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [hcast, hIco]
  have hsum :
      ∑ k ∈ Finset.Icc 1 (n - 1),
          (Polynomial.Chebyshev.T ℝ k).eval (chebNode n hn i) *
            (Polynomial.Chebyshev.T ℝ k).eval (chebAffineInv a b x) =
        ∑ k ∈ Finset.Icc 1 (n - 1),
          Real.cos (((2 * ((i.rev.cast (Nat.sub_add_cancel hn).symm : Fin (n - 1 + 1)) : ℝ) + 1) *
            (k : ℝ) * Real.pi) / (2 * (n : ℝ))) *
            (Polynomial.Chebyshev.T ℝ k).eval (NumericalAnalysis.boxToRef a b x) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [chebAffineInv_eq_neg_boxToRef, eval_T_neg]
    have hneg : (Polynomial.Chebyshev.T ℝ k).eval (chebNode n hn i) * (-1 : ℝ) ^ k =
        (Polynomial.Chebyshev.T ℝ k).eval (chebNode n hn i.rev) := by
      rw [chebNode_rev, eval_T_neg]; ring
    have hcos :
        (Polynomial.Chebyshev.T ℝ k).eval (chebNode n hn i.rev) =
          Real.cos (((2 * ((i.rev.cast (Nat.sub_add_cancel hn).symm : Fin (n - 1 + 1)) : ℝ) + 1) *
            (k : ℝ) * Real.pi) / (2 * (n : ℝ))) := by
      rw [chebNode_def, NumericalAnalysis.chebyshevZeroNodeFin_def,
        Polynomial.Chebyshev.chebyshevZeroNode_def, hcast,
        Polynomial.Chebyshev.T_real_cos]
      simp only [Int.cast_natCast]; congr 1; ring
    calc (Polynomial.Chebyshev.T ℝ k).eval (chebNode n hn i) *
            ((-1 : ℝ) ^ k * (Polynomial.Chebyshev.T ℝ k).eval (NumericalAnalysis.boxToRef a b x))
        = ((Polynomial.Chebyshev.T ℝ k).eval (chebNode n hn i) * (-1 : ℝ) ^ k) *
            (Polynomial.Chebyshev.T ℝ k).eval (NumericalAnalysis.boxToRef a b x) := by ring
      _ = _ := by rw [hneg, hcos]
  rw [hsum]; ring

/-- Kronecker delta property of `chebBasisPoly` at the mapped Chebyshev nodes (`a ≠ b`). -/
theorem chebBasisPoly_apply_mappedChebNode {a b : ℝ} (hab : a ≠ b) (n : ℕ) (hn : 1 ≤ n)
    (i j : Fin n) :
    chebBasisPoly a b n hn i (mappedChebNode a b n hn j) = if i = j then 1 else 0 := by
  rw [chebBasisPoly_eq_chebyshevZeroBasisFin_rev, mappedChebNode_def,
    chebAffineMap_eq_boxFromRef_neg, NumericalAnalysis.boxToRef_boxFromRef hab,
    ← chebNode_rev n hn j, chebNode_def, NumericalAnalysis.chebyshevZeroBasisFin_apply_node]
  by_cases hij : i = j
  · subst hij; simp
  · have hrev : i.rev ≠ j.rev := fun h ↦ hij (Fin.rev_injective h)
    simp [hij, hrev]

/-- Exact nodal interpolation for univariate Chebyshev interpolation on `[a, b]` (`a ≠ b`). -/
theorem chebInterp1D_apply_mappedChebNode {a b : ℝ} (hab : a ≠ b) (n : ℕ) (hn : 1 ≤ n)
    (g : ℝ → ℝ) (j : Fin n) :
    chebInterp1D a b n hn g (mappedChebNode a b n hn j) = g (mappedChebNode a b n hn j) := by
  rw [chebInterp1D_def]
  simp_rw [chebBasisPoly_apply_mappedChebNode hab]
  simp

/-- Pointwise identity expressing `∑ i, |chebBasisPoly a b n hn i x|` as the Chebyshev-zero
Lebesgue function evaluated at `boxToRef a b x`. -/
theorem sum_abs_chebBasisPoly_eq_lebesgueFunction (a b : ℝ) (hab : a ≤ b) (n : ℕ) (hn : 1 ≤ n)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    ∑ i : Fin n, |chebBasisPoly a b n hn i x| =
      Lagrange.lebesgueFunction (-1) 1 (Polynomial.Chebyshev.chebyshevZeroNode (n - 1))
        ⟨NumericalAnalysis.boxToRef a b x, NumericalAnalysis.boxToRef_mem_Icc hab hx⟩ := by
  simp_rw [chebBasisPoly_eq_chebyshevZeroBasisFin_rev]
  rw [Lagrange.lebesgueFunction_apply]
  let e : Fin n ≃ Fin (n - 1 + 1) :=
    (Equiv.ofBijective Fin.rev ⟨Fin.rev_injective, Fin.rev_surjective⟩).trans
      (finCongr (Nat.sub_add_cancel hn).symm)
  exact Fintype.sum_equiv e _ _ fun i ↦ by
    rw [NumericalAnalysis.chebyshevZeroBasisFin_def]; rfl

/-- Uniform Lebesgue-constant bound for `∑ i, |chebBasisPoly a b n hn i x|` on `[a, b]`. -/
theorem sum_abs_chebBasisPoly_le_lebesgueConst {a b : ℝ} (hab : a ≤ b) (n : ℕ) (hn : 1 ≤ n)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    ∑ i : Fin n, |chebBasisPoly a b n hn i x| ≤ lebesgueConst n hn := by
  rw [sum_abs_chebBasisPoly_eq_lebesgueFunction a b hab n hn hx, lebesgueConst_def,
    Lagrange.lebesgueConstant_def]
  let t : Set.Icc (-1 : ℝ) 1 :=
    ⟨NumericalAnalysis.boxToRef a b x, NumericalAnalysis.boxToRef_mem_Icc hab hx⟩
  have hnn : 0 ≤ Lagrange.lebesgueFunction (-1) 1
      (Polynomial.Chebyshev.chebyshevZeroNode (n - 1)) t := by
    rw [Lagrange.lebesgueFunction_apply]
    exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [← abs_of_nonneg hnn, ← Real.norm_eq_abs]
  exact ContinuousMap.norm_coe_le_norm _ t

/-- Logarithmic upper bound `λ_{n-1} ≤ (2 / π) log n + 1` for the Chebyshev-zero Lebesgue
constant. -/
theorem lebesgueConst_le_log_bound (n : ℕ) (hn : 1 ≤ n) :
    lebesgueConst n hn ≤ (2 / Real.pi) * Real.log (n : ℝ) + 1 := by
  rw [lebesgueConst_def]
  have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn
  simpa [hcast] using Polynomial.Chebyshev.lebesgueConstant_chebyshevZeroNode_le (n - 1)

/-- The supremum of the Chebyshev-basis Lebesgue function on `[-1, 1]` equals `lebesgueConst`. -/
theorem sSup_sum_abs_chebBasisPoly_eq_lebesgueConst (n : ℕ) (hn : 1 ≤ n) :
    sSup {y : ℝ | ∃ x ∈ Set.Icc (-1 : ℝ) 1, y = ∑ k : Fin n, |chebBasisPoly (-1) 1 n hn k x|} =
      lebesgueConst n hn := by
  set S : Set ℝ :=
    {y : ℝ | ∃ x ∈ Set.Icc (-1 : ℝ) 1, y = ∑ k : Fin n, |chebBasisPoly (-1) 1 n hn k x|}
  have hbdd : BddAbove S := ⟨lebesgueConst n hn, by
    rintro y ⟨x, hx, rfl⟩; exact sum_abs_chebBasisPoly_le_lebesgueConst (by norm_num) n hn hx⟩
  have hne : S.Nonempty := ⟨∑ k : Fin n, |chebBasisPoly (-1) 1 n hn k 1|,
    ⟨1, by norm_num, rfl⟩⟩
  refine le_antisymm (csSup_le hne fun y ⟨x, hx, hy⟩ ↦
    hy ▸ sum_abs_chebBasisPoly_le_lebesgueConst (by norm_num) n hn hx) ?_
  have h1_mem : lebesgueConst n hn ∈ S := by
    refine ⟨1, by norm_num, ?_⟩
    rw [sum_abs_chebBasisPoly_eq_lebesgueFunction (-1) 1 (by norm_num) n hn (by norm_num),
      lebesgueConst_def,
      Polynomial.Chebyshev.lebesgueConstant_chebyshevZeroNode_eq_lebesgueFunction_one]
    congr 1
    ext; simp [NumericalAnalysis.boxToRef_def]; norm_num
  exact le_csSup hbdd h1_mem

/-- **Lemma 2.1 (`lem:cheb_bound`)**: the Lebesgue function of the Chebyshev interpolation basis on
`[-1, 1]` is bounded by the Lebesgue constant `λ_{n - 1}`, which satisfies
`λ_{n - 1} ≤ (2 / π) log n + 1`. -/
theorem lemma_cheb_bound (n : ℕ) (hn : 1 ≤ n) :
    sSup {y : ℝ | ∃ x ∈ Set.Icc (-1 : ℝ) 1, y = ∑ k : Fin n, |chebBasisPoly (-1) 1 n hn k x|} ≤
      lebesgueConst n hn ∧
    lebesgueConst n hn ≤ (2 / Real.pi) * Real.log (n : ℝ) + 1 :=
  ⟨(sSup_sum_abs_chebBasisPoly_eq_lebesgueConst n hn).le, lebesgueConst_le_log_bound n hn⟩

/-- Exact equality between `chebInterpMulti` and `NumericalAnalysis.tensorChebyshevInterp`. -/
theorem chebInterpMulti_eq_tensorChebyshevInterp {D : ℕ} (Ξ : NumericalAnalysis.AxisBox D)
    (n : ℕ) (hn : 1 ≤ n) (f : EuclideanSpace ℝ (Fin D) → ℝ) (ξ : EuclideanSpace ℝ (Fin D)) :
    chebInterpMulti Ξ n hn f ξ = NumericalAnalysis.tensorChebyshevInterp Ξ n hn f ξ := by
  rw [chebInterpMulti_def, NumericalAnalysis.tensorChebyshevInterp_def]
  let revEquiv : Fin n ≃ Fin n := Equiv.ofBijective Fin.rev ⟨Fin.rev_injective, Fin.rev_surjective⟩
  let e : (Fin D → Fin n) ≃ (Fin D → Fin n) := Equiv.piCongrRight fun _ ↦ revEquiv
  refine Fintype.sum_equiv e _ _ fun α ↦ ?_
  have hnode : multiChebNode Ξ n hn α = NumericalAnalysis.tensorChebyshevNode Ξ n hn (e α) := by
    ext j
    rw [multiChebNode_apply, NumericalAnalysis.tensorChebyshevNode_apply, mappedChebNode_def,
      chebAffineMap_eq_boxFromRef_neg, ← chebNode_rev n hn (α j), chebNode_def]
    rfl
  rw [coeffTensor_def, hnode, NumericalAnalysis.tensorChebyshevBasis_def]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [chebBasisPoly_eq_chebyshevZeroBasisFin_rev]
  rfl

private lemma source_paramTensor_target_entry_eq_sum {d dθ Ns Nt n : ℕ}
    (Bs : NumericalAnalysis.AxisBox d) (Bp : NumericalAnalysis.AxisBox dθ)
    (Bt : NumericalAnalysis.AxisBox d) (hn : 1 ≤ n)
    (M : (Fin (d + dθ + d) → Fin n) → ℝ)
    (X : Fin Ns → EuclideanSpace ℝ (Fin d)) (Y : Fin Nt → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin dθ)) (a : Fin Ns) (b : Fin Nt) :
    (sourceTargetMatrix Bs n hn X * paramTensor Bp hn M θ * (sourceTargetMatrix Bt n hn Y)ᵀ) a b =
      ∑ α : Fin (d + dθ + d) → Fin n,
        M α * ∏ j : Fin (d + dθ + d),
          chebBasisPoly ((concatBox Bs Bp Bt).lower j) ((concatBox Bs Bp Bt).upper j) n hn
            (α j) (joinDomain (X a) θ (Y b) j) := by
  simp only [Matrix.mul_apply, sourceTargetMatrix_apply, factorMatrix_apply, paramTensor_apply,
    Matrix.transpose_apply]
  have hLHS :
      (∑ β : Fin d → Fin n,
        (∑ α : Fin d → Fin n,
          (∏ i : Fin d, chebBasisPoly (Bs.lower i) (Bs.upper i) n hn (α i) (X a i)) *
            ∑ γ : Fin dθ → Fin n, M (joinIdx α γ β) *
              ∏ j : Fin dθ, chebBasisPoly (Bp.lower j) (Bp.upper j) n hn (γ j) (θ j)) *
        ∏ i : Fin d, chebBasisPoly (Bt.lower i) (Bt.upper i) n hn (β i) (Y b i)) =
      ∑ p : (Fin d → Fin n) × (Fin dθ → Fin n) × (Fin d → Fin n),
        M (joinIdx p.1 p.2.1 p.2.2) *
          ((∏ i : Fin d, chebBasisPoly (Bs.lower i) (Bs.upper i) n hn (p.1 i) (X a i)) *
            (∏ j : Fin dθ, chebBasisPoly (Bp.lower j) (Bp.upper j) n hn (p.2.1 j) (θ j)) *
            (∏ i : Fin d, chebBasisPoly (Bt.lower i) (Bt.upper i) n hn (p.2.2 i) (Y b i))) := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring
  rw [hLHS]
  refine Fintype.sum_equiv (joinIdxEquiv d dθ (Fin n)) _ _ fun ⟨α, γ, β⟩ ↦ ?_
  rw [joinIdxEquiv_apply]
  congr 1
  have hprod :
      ∏ j : Fin (d + dθ + d),
          chebBasisPoly ((concatBox Bs Bp Bt).lower j) ((concatBox Bs Bp Bt).upper j) n hn
            (joinIdx α γ β j) (joinDomain (X a) θ (Y b) j) =
        (∏ i : Fin d, chebBasisPoly (Bs.lower i) (Bs.upper i) n hn (α i) (X a i)) *
          (∏ j : Fin dθ, chebBasisPoly (Bp.lower j) (Bp.upper j) n hn (γ j) (θ j)) *
          (∏ i : Fin d, chebBasisPoly (Bt.lower i) (Bt.upper i) n hn (β i) (Y b i)) := by
    rw [Fin.prod_univ_add, Fin.prod_univ_add]
    congr 1
    · congr 1
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hidx : Fin.castAdd d (Fin.castAdd dθ i) = (⟨i.1, by omega⟩ : Fin (d + dθ + d)) := rfl
        rw [hidx, concatBox_lower_left, concatBox_upper_left, joinIdx_apply_left,
          joinDomain_apply_left]
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hidx : Fin.castAdd d (Fin.natAdd d j) = (⟨d + j.1, by omega⟩ : Fin (d + dθ + d)) := rfl
        rw [hidx, concatBox_lower_mid, concatBox_upper_mid, joinIdx_apply_mid,
          joinDomain_apply_mid]
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hidx : Fin.natAdd (d + dθ) i = (⟨d + dθ + i.1, by omega⟩ : Fin (d + dθ + d)) := rfl
      rw [hidx, concatBox_lower_right, concatBox_upper_right, joinIdx_apply_right,
        joinDomain_apply_right]
  exact hprod.symm

/-- Parametric kernel matrix Chebyshev interpolation identity (`eqn:paramkernelmatrix`):
`(F_s * M_F^{{d}}(θ) * F_tᵀ)_{a, b}` equals the multivariate Chebyshev interpolant of `f_κ` at
`(X_a, θ, Y_b)`. -/
theorem source_paramTensor_target_apply {d dθ Ns Nt n : ℕ}
    (Bs : NumericalAnalysis.AxisBox d) (Bp : NumericalAnalysis.AxisBox dθ)
    (Bt : NumericalAnalysis.AxisBox d) (hn : 1 ≤ n)
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin dθ) → ℝ)
    (X : Fin Ns → EuclideanSpace ℝ (Fin d)) (Y : Fin Nt → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin dθ)) (a : Fin Ns) (b : Fin Nt) :
    (sourceTargetMatrix Bs n hn X *
      paramTensor Bp hn (coeffTensor (concatBox Bs Bp Bt) n hn (fKappa κ)) θ *
      (sourceTargetMatrix Bt n hn Y)ᵀ) a b =
      chebInterpMulti (concatBox Bs Bp Bt) n hn (fKappa κ) (joinDomain (X a) θ (Y b)) := by
  rw [source_paramTensor_target_entry_eq_sum, chebInterpMulti_def]

/-! ### 2. Section 3.3: Proposition 3.1 (`prop:error`) -/

/-- Explicit PTTK Chebyshev analytic interpolation error bound `E(D, C_f, γ_f, diam, σ, k)`
matching Proposition 3.1 and Proposition 3.2. -/
noncomputable def pttkErrorBound (D : ℕ) (C_f γ_f diam : ℝ) (σ k : ℕ) (hk : 1 ≤ k) : ℝ :=
  NumericalAnalysis.chebyshevAnalyticError D C_f γ_f diam σ k hk

/-- Definitional formula for `pttkErrorBound`. -/
theorem pttkErrorBound_def (D : ℕ) (C_f γ_f diam : ℝ) (σ k : ℕ) (hk : 1 ≤ k) :
    pttkErrorBound D C_f γ_f diam σ k hk =
      NumericalAnalysis.chebyshevAnalyticError D C_f γ_f diam σ k hk := by rfl

/-- Nonnegativity of `pttkErrorBound`. -/
theorem pttkErrorBound_nonneg (D : ℕ) {C_f γ_f diam : ℝ} (hCf : 0 ≤ C_f) (hγ : 0 ≤ γ_f)
    (hdiam : 0 ≤ diam) (σ k : ℕ) (hk : 1 ≤ k) :
    0 ≤ pttkErrorBound D C_f γ_f diam σ k hk :=
  NumericalAnalysis.chebyshevAnalyticError_nonneg D hCf hγ hdiam σ k hk

/-- Standing Gevrey-1 partial derivative regularity condition (`eq:regularity_bound`) for a smooth
function `f` on an axis box `Ξ`. -/
def HasAnalyticDerivBound {D : ℕ} (Ξ : NumericalAnalysis.AxisBox D)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (C_f γ_f : ℝ) (σ : ℕ) : Prop :=
  ContDiffOn ℝ ∞ f Ξ.toSet ∧ 0 ≤ C_f ∧ 0 < γ_f ∧ 1 ≤ σ ∧
    ∀ (r : Fin D) (x : EuclideanSpace ℝ (Fin D)), x ∈ Ξ.toSet →
      ∀ (v : ℕ) (t : ℝ), t ∈ Set.Icc (Ξ.lower r) (Ξ.upper r) →
        |iteratedDerivWithin v (fun s ↦ f (NumericalAnalysis.updateCoord x r s))
            (Set.Icc (Ξ.lower r) (Ξ.upper r)) t| ≤
          C_f * ((v + σ - 1).factorial : ℝ) / (γ_f ^ v * ((σ - 1).factorial : ℝ))

/-- Definitional formula for `HasAnalyticDerivBound`. -/
theorem hasAnalyticDerivBound_def {D : ℕ} (Ξ : NumericalAnalysis.AxisBox D)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (C_f γ_f : ℝ) (σ : ℕ) :
    HasAnalyticDerivBound Ξ f C_f γ_f σ =
      (ContDiffOn ℝ ∞ f Ξ.toSet ∧ 0 ≤ C_f ∧ 0 < γ_f ∧ 1 ≤ σ ∧
        ∀ (r : Fin D) (x : EuclideanSpace ℝ (Fin D)), x ∈ Ξ.toSet →
          ∀ (v : ℕ) (t : ℝ), t ∈ Set.Icc (Ξ.lower r) (Ξ.upper r) →
            |iteratedDerivWithin v (fun s ↦ f (NumericalAnalysis.updateCoord x r s))
                (Set.Icc (Ξ.lower r) (Ξ.upper r)) t| ≤
              C_f * ((v + σ - 1).factorial : ℝ) / (γ_f ^ v * ((σ - 1).factorial : ℝ))) := by rfl

/-- Logical equivalence for `HasAnalyticDerivBound`. -/
theorem hasAnalyticDerivBound_iff {D : ℕ} (Ξ : NumericalAnalysis.AxisBox D)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (C_f γ_f : ℝ) (σ : ℕ) :
    HasAnalyticDerivBound Ξ f C_f γ_f σ ↔
      ContDiffOn ℝ ∞ f Ξ.toSet ∧ 0 ≤ C_f ∧ 0 < γ_f ∧ 1 ≤ σ ∧
        ∀ (r : Fin D) (x : EuclideanSpace ℝ (Fin D)), x ∈ Ξ.toSet →
          ∀ (v : ℕ) (t : ℝ), t ∈ Set.Icc (Ξ.lower r) (Ξ.upper r) →
            |iteratedDerivWithin v (fun s ↦ f (NumericalAnalysis.updateCoord x r s))
                (Set.Icc (Ξ.lower r) (Ξ.upper r)) t| ≤
              C_f * ((v + σ - 1).factorial : ℝ) / (γ_f ^ v * ((σ - 1).factorial : ℝ)) := Iff.rfl

/-- **Proposition 3.1 (`prop:error`, pointwise)**: for every parameter `θ ∈ Bp.toSet`, the
entrywise Chebyshev norm error between the exact kernel matrix `K(θ)` and the PTTK approximation
`K̂(θ)` is bounded by the Chebyshev analytic interpolation error plus
`λ_{n - 1}^D ‖M - T.eval‖_C`. -/
theorem proposition_error_pointwise {d dθ Ns Nt n : ℕ} {r : Fin (d + dθ + d + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last (d + dθ + d)))]
    (hr0 : r 0 = 1) (hrD : r (Fin.last (d + dθ + d)) = 1)
    (Bs : NumericalAnalysis.AxisBox d) (Bp : NumericalAnalysis.AxisBox dθ)
    (Bt : NumericalAnalysis.AxisBox d) (hn : 1 ≤ n)
    {C_f γ_f : ℝ} {σ : ℕ}
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin dθ) → ℝ)
    (X : Fin Ns → EuclideanSpace ℝ (Fin d)) (hX : ∀ a, X a ∈ Bs.toSet)
    (Y : Fin Nt → EuclideanSpace ℝ (Fin d)) (hY : ∀ b, Y b ∈ Bt.toSet)
    (T : TensorTrain.TTDecomposition (d + dθ + d) (fun _ ↦ n) r ℝ)
    (hdiam : 0 < (concatBox Bs Bp Bt).diamInf)
    (hreg : HasAnalyticDerivBound (concatBox Bs Bp Bt) (fKappa κ) C_f γ_f σ)
    {θ : EuclideanSpace ℝ (Fin dθ)} (hθ : θ ∈ Bp.toSet) :
    matrixChebNorm (kernelMatrix κ X Y θ -
      pttkApprox Bp hn (factorMatrix Bs n hn X) (factorMatrix Bt n hn Y) T θ) ≤
      pttkErrorBound (d + dθ + d) C_f γ_f (concatBox Bs Bp Bt).diamInf σ n hn +
        (lebesgueConst n hn) ^ (d + dθ + d) *
          tensorChebNorm (coeffTensor (concatBox Bs Bp Bt) n hn (fKappa κ) - T.eval) := by
  obtain ⟨hcont, hCf, hγ, hσ, hbound⟩ := (hasAnalyticDerivBound_iff _ _ _ _ _).mp hreg
  have hL_nn : 0 ≤ lebesgueConst n hn := by
    rw [lebesgueConst_def]; exact Lagrange.lebesgueConstant_nonneg _ _ _
  have hRHS_nn : 0 ≤ pttkErrorBound (d + dθ + d) C_f γ_f (concatBox Bs Bp Bt).diamInf σ n hn +
      (lebesgueConst n hn) ^ (d + dθ + d) *
        tensorChebNorm (coeffTensor (concatBox Bs Bp Bt) n hn (fKappa κ) - T.eval) :=
    add_nonneg (pttkErrorBound_nonneg _ hCf hγ.le hdiam.le _ _ _)
      (mul_nonneg (pow_nonneg hL_nn _) (tensorChebNorm_nonneg _))
  rw [matrixChebNorm_le_iff hRHS_nn]
  intro a b
  set Ξ := concatBox Bs Bp Bt
  set ξ := joinDomain (X a) θ (Y b)
  have hξ : ξ ∈ Ξ.toSet := joinDomain_mem_concatBox_iff.mpr ⟨hX a, hθ, hY b⟩
  have hterm1 : |fKappa κ ξ - chebInterpMulti Ξ n hn (fKappa κ) ξ| ≤
      pttkErrorBound (d + dθ + d) C_f γ_f Ξ.diamInf σ n hn := by
    rw [chebInterpMulti_eq_tensorChebyshevInterp, pttkErrorBound_def]
    exact NumericalAnalysis.abs_sub_tensorChebyshevInterp_le_of_contDiffOn Ξ n hn hCf hγ hσ hdiam
      hcont hbound hξ
  have hterm2 :
      |chebInterpMulti Ξ n hn (fKappa κ) ξ -
          pttkApprox Bp hn (factorMatrix Bs n hn X) (factorMatrix Bt n hn Y) T θ a b| ≤
        (lebesgueConst n hn) ^ (d + dθ + d) *
          tensorChebNorm (coeffTensor Ξ n hn (fKappa κ) - T.eval) := by
    rw [chebInterpMulti_def, pttkApprox_entry_eq_sum hr0 hrD Bs Bp Bt hn X Y T θ a b,
      ← Finset.sum_sub_distrib]
    have hdiff :
        ∑ α : Fin (d + dθ + d) → Fin n,
          (coeffTensor Ξ n hn (fKappa κ) α *
              ∏ j : Fin (d + dθ + d), chebBasisPoly (Ξ.lower j) (Ξ.upper j) n hn (α j) (ξ j) -
            T.eval α *
              ∏ j : Fin (d + dθ + d), chebBasisPoly (Ξ.lower j) (Ξ.upper j) n hn (α j) (ξ j)) =
        ∑ α : Fin (d + dθ + d) → Fin n,
          (coeffTensor Ξ n hn (fKappa κ) - T.eval) α *
            ∏ j : Fin (d + dθ + d), chebBasisPoly (Ξ.lower j) (Ξ.upper j) n hn (α j) (ξ j) :=
      Finset.sum_congr rfl fun α _ ↦ by simp only [Pi.sub_apply]; ring
    rw [hdiff]
    calc |∑ α : Fin (d + dθ + d) → Fin n, (coeffTensor Ξ n hn (fKappa κ) - T.eval) α *
            ∏ j : Fin (d + dθ + d), chebBasisPoly (Ξ.lower j) (Ξ.upper j) n hn (α j) (ξ j)|
        ≤ ∑ α : Fin (d + dθ + d) → Fin n, |(coeffTensor Ξ n hn (fKappa κ) - T.eval) α| *
            ∏ j : Fin (d + dθ + d), |chebBasisPoly (Ξ.lower j) (Ξ.upper j) n hn (α j) (ξ j)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans_eq
              (Finset.sum_congr rfl fun α _ ↦ by rw [abs_mul, Finset.abs_prod])
      _ ≤ ∑ α : Fin (d + dθ + d) → Fin n,
            tensorChebNorm (coeffTensor Ξ n hn (fKappa κ) - T.eval) *
            ∏ j : Fin (d + dθ + d), |chebBasisPoly (Ξ.lower j) (Ξ.upper j) n hn (α j) (ξ j)| :=
            Finset.sum_le_sum fun α _ ↦ mul_le_mul_of_nonneg_right
              (abs_le_tensorChebNorm _ α) (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
      _ = tensorChebNorm (coeffTensor Ξ n hn (fKappa κ) - T.eval) *
            ∏ j : Fin (d + dθ + d),
              ∑ i : Fin n, |chebBasisPoly (Ξ.lower j) (Ξ.upper j) n hn i (ξ j)| := by
            rw [← Finset.mul_sum, Fintype.prod_sum]
      _ ≤ tensorChebNorm (coeffTensor Ξ n hn (fKappa κ) - T.eval) *
            ∏ _j : Fin (d + dθ + d), lebesgueConst n hn := by
            refine mul_le_mul_of_nonneg_left
              (Finset.prod_le_prod₀
                (fun j _ ↦ Finset.sum_nonneg fun i _ ↦
                  abs_nonneg (chebBasisPoly (Ξ.lower j) (Ξ.upper j) n hn i (ξ j)))
                fun j _ ↦ sum_abs_chebBasisPoly_le_lebesgueConst (Ξ.lower_le j) n hn (hξ j))
              (tensorChebNorm_nonneg _)
      _ = (lebesgueConst n hn) ^ (d + dθ + d) *
            tensorChebNorm (coeffTensor Ξ n hn (fKappa κ) - T.eval) := by simp [mul_comm]
  simp only [Matrix.sub_apply, kernelMatrix_apply]
  have hfK : κ (X a) (Y b) θ = fKappa κ ξ := (fKappa_joinDomain κ (X a) θ (Y b)).symm
  rw [hfK]
  calc |fKappa κ ξ - pttkApprox Bp hn (factorMatrix Bs n hn X) (factorMatrix Bt n hn Y) T θ a b|
      = |(fKappa κ ξ - chebInterpMulti Ξ n hn (fKappa κ) ξ) +
          (chebInterpMulti Ξ n hn (fKappa κ) ξ -
            pttkApprox Bp hn (factorMatrix Bs n hn X) (factorMatrix Bt n hn Y) T θ a b)| := by
          ring_nf
    _ ≤ |fKappa κ ξ - chebInterpMulti Ξ n hn (fKappa κ) ξ| +
          |chebInterpMulti Ξ n hn (fKappa κ) ξ -
            pttkApprox Bp hn (factorMatrix Bs n hn X) (factorMatrix Bt n hn Y) T θ a b| :=
          abs_add_le _ _
    _ ≤ _ := add_le_add hterm1 hterm2

/-- **Proposition 3.1 (`prop:error`, supremum over `Θ ⊆ Bp.toSet`)**: uniform-in-parameter error
bound for the PTTK approximation over any parameter subset `Θ ⊆ Bp.toSet`. -/
theorem proposition_error {d dθ Ns Nt n : ℕ} {r : Fin (d + dθ + d + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last (d + dθ + d)))]
    (hr0 : r 0 = 1) (hrD : r (Fin.last (d + dθ + d)) = 1)
    (Bs : NumericalAnalysis.AxisBox d) (Bp : NumericalAnalysis.AxisBox dθ)
    (Bt : NumericalAnalysis.AxisBox d) (hn : 1 ≤ n)
    {C_f γ_f : ℝ} {σ : ℕ}
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin dθ) → ℝ)
    (X : Fin Ns → EuclideanSpace ℝ (Fin d)) (hX : ∀ a, X a ∈ Bs.toSet)
    (Y : Fin Nt → EuclideanSpace ℝ (Fin d)) (hY : ∀ b, Y b ∈ Bt.toSet)
    (T : TensorTrain.TTDecomposition (d + dθ + d) (fun _ ↦ n) r ℝ)
    (hdiam : 0 < (concatBox Bs Bp Bt).diamInf)
    (hreg : HasAnalyticDerivBound (concatBox Bs Bp Bt) (fKappa κ) C_f γ_f σ)
    (Θ : Set (EuclideanSpace ℝ (Fin dθ))) (hΘ : Θ ⊆ Bp.toSet) :
    sSup {e : ℝ | ∃ θ ∈ Θ, e = matrixChebNorm (kernelMatrix κ X Y θ -
        pttkApprox Bp hn (factorMatrix Bs n hn X) (factorMatrix Bt n hn Y) T θ)} ≤
      pttkErrorBound (d + dθ + d) C_f γ_f (concatBox Bs Bp Bt).diamInf σ n hn +
        (lebesgueConst n hn) ^ (d + dθ + d) *
          tensorChebNorm (coeffTensor (concatBox Bs Bp Bt) n hn (fKappa κ) - T.eval) := by
  obtain ⟨-, hCf, hγ, -, -⟩ := (hasAnalyticDerivBound_iff _ _ _ _ _).mp hreg
  have hL_nn : 0 ≤ lebesgueConst n hn := by
    rw [lebesgueConst_def]; exact Lagrange.lebesgueConstant_nonneg _ _ _
  have hRHS_nn : 0 ≤ pttkErrorBound (d + dθ + d) C_f γ_f (concatBox Bs Bp Bt).diamInf σ n hn +
      (lebesgueConst n hn) ^ (d + dθ + d) *
        tensorChebNorm (coeffTensor (concatBox Bs Bp Bt) n hn (fKappa κ) - T.eval) :=
    add_nonneg (pttkErrorBound_nonneg _ hCf hγ.le hdiam.le _ _ _)
      (mul_nonneg (pow_nonneg hL_nn _) (tensorChebNorm_nonneg _))
  rcases Θ.eq_empty_or_nonempty with rfl | ⟨θ₀, hθ₀⟩
  · simp only [Set.mem_empty_iff_false, false_and, exists_false, Set.ofPred_false, Real.sSup_empty]
    exact hRHS_nn
  · refine csSup_le ⟨_, ⟨θ₀, hθ₀, rfl⟩⟩ ?_
    rintro e ⟨θ, hθ, rfl⟩
    exact proposition_error_pointwise hr0 hrD Bs Bp Bt hn κ X hX Y hY T hdiam hreg (hΘ hθ)

/-! ### 3. Section 3.3: Constructive TT Rank Bound, Proposition 3.2, Literal `r_1 = 1`
Counterexample, and Witness -/

/-- Exact Shi–Townsend TT bond-rank profile `r_k = min (p ^ k) (p ^ (D - k))` for an order-`D`
tensor obtained by multilinear contraction of a `p × ⋯ × p` core tensor. -/
def compressTTRank (D p : ℕ) (k : Fin (D + 1)) : ℕ := min (p ^ k.1) (p ^ (D - k.1))

/-- Definitional formula for `compressTTRank`. -/
theorem compressTTRank_def (D p : ℕ) (k : Fin (D + 1)) :
    compressTTRank D p k = min (p ^ k.1) (p ^ (D - k.1)) := by rfl

/-- Boundary rank `r_0 = 1` for `compressTTRank` whenever `1 ≤ p`. -/
@[simp]
theorem compressTTRank_zero (D : ℕ) {p : ℕ} (hp : 1 ≤ p) : compressTTRank D p 0 = 1 := by
  rw [compressTTRank_def]; simp [Nat.one_le_pow D p hp]

/-- Boundary rank `r_D = 1` for `compressTTRank` whenever `1 ≤ p`. -/
@[simp]
theorem compressTTRank_last (D : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    compressTTRank D p (Fin.last D) = 1 := by
  rw [compressTTRank_def]; simp [Nat.one_le_pow D p hp]

/-- Bond-rank bound `compressTTRank D p k ≤ min (p ^ k) (p ^ (D - k))`. -/
theorem compressTTRank_le (D p : ℕ) (k : Fin (D + 1)) :
    compressTTRank D p k ≤ min (p ^ k.1) (p ^ (D - k.1)) := le_rfl

private lemma compressTTRank_of_le_mid {D p k : ℕ} (hp : 1 ≤ p) (hk : k ≤ D / 2) :
    compressTTRank D p ⟨k, by omega⟩ = p ^ k := by
  rw [compressTTRank_def]; dsimp only
  exact min_eq_left (Nat.pow_le_pow_right hp (by omega))

private lemma compressTTRank_of_mid_lt {D p k : ℕ} (hp : 1 ≤ p) (hk1 : D / 2 + 1 ≤ k)
    (hk2 : k ≤ D) : compressTTRank D p ⟨k, by omega⟩ = p ^ (D - k) := by
  rw [compressTTRank_def]; dsimp only
  exact min_eq_right (Nat.pow_le_pow_right hp (by omega))

private def ttModeContract {D p n : ℕ} {r : Fin (D + 1) → ℕ}
    (B : Fin D → Matrix (Fin n) (Fin p) ℝ)
    (T₀ : TensorTrain.TTDecomposition D (fun _ ↦ p) r ℝ) :
    TensorTrain.TTDecomposition D (fun _ ↦ n) r ℝ where
  cores k α i β := ∑ s : Fin p, B k i s * T₀.cores k α s β

private lemma ttModeContract_prefixMat {D p n : ℕ} {r : Fin (D + 1) → ℕ} (hp : 1 ≤ p)
    (B : Fin D → Matrix (Fin n) (Fin p) ℝ)
    (T₀ : TensorTrain.TTDecomposition D (fun _ ↦ p) r ℝ)
    (k : ℕ) (hk : k ≤ D) (i : Fin D → Fin n) :
    (ttModeContract B T₀).prefixMat k hk i =
      ∑ s : Fin k → Fin p,
        (∏ q : Fin k, B ⟨q.1, Nat.lt_of_lt_of_le q.2 hk⟩
          (i ⟨q.1, Nat.lt_of_lt_of_le q.2 hk⟩) (s q)) •
        T₀.prefixMat k hk (fun q ↦ if hq : q.1 < k then s ⟨q.1, hq⟩ else ⟨0, hp⟩) := by
  induction k with
  | zero =>
    simp only [TensorTrain.TTDecomposition.prefixMat_zero, Finset.univ_eq_empty,
      Finset.prod_empty, one_smul]
    rw [Fintype.sum_unique]
  | succ k ih =>
    have hk_le : k ≤ D := Nat.le_of_succ_le hk
    rw [TensorTrain.TTDecomposition.prefixMat_succ, ih hk_le]
    have hslice : (ttModeContract B T₀).slice ⟨k, hk⟩ (i ⟨k, hk⟩) =
        ∑ t : Fin p, B ⟨k, hk⟩ (i ⟨k, hk⟩) t • T₀.slice ⟨k, hk⟩ t := by
      ext α β; simp [TensorTrain.TTDecomposition.slice_apply, ttModeContract, Matrix.sum_apply]
    rw [hslice, Matrix.sum_mul]
    simp_rw [Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [← Fintype.sum_prod_type']
    let e : (Fin k → Fin p) × Fin p ≃ (Fin (k + 1) → Fin p) :=
      { toFun := fun pair q ↦ Fin.lastCases pair.2 pair.1 q
        invFun := fun s ↦ (fun q : Fin k ↦ s q.castSucc, s (Fin.last k))
        left_inv := fun ⟨_, _⟩ ↦ by ext q <;> simp
        right_inv := fun s ↦ by ext q; refine Fin.lastCases ?_ ?_ q <;> simp }
    refine Fintype.sum_equiv e _ _ fun ⟨s, t⟩ ↦ ?_
    dsimp only [e, Equiv.coe_fn_mk]
    rw [Fin.prod_univ_castSucc, TensorTrain.TTDecomposition.prefixMat_succ]
    congr 1
    · congr 1
      · exact Finset.prod_congr rfl fun q _ ↦ by simp [Fin.lastCases_castSucc]
      · simp [Fin.lastCases_last]
    · congr 1
      · refine T₀.prefixMat_eq_of_eq_lt k hk_le fun q hq ↦ ?_
        have hq1 : q.1 < k + 1 := Nat.lt_succ_of_lt hq
        simp only [hq, hq1, ↓reduceDIte]
        have hcast : (⟨q.1, hq1⟩ : Fin (k + 1)) = (⟨q.1, hq⟩ : Fin k).castSucc := rfl
        rw [hcast, Fin.lastCases_castSucc]
      · simp only [Nat.lt_succ_self, ↓reduceDIte]
        congr 1
        have hlast : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = Fin.last k := rfl
        rw [hlast, Fin.lastCases_last]

private lemma ttModeContract_eval {D p n : ℕ} {r : Fin (D + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last D))] (hp : 1 ≤ p)
    (B : Fin D → Matrix (Fin n) (Fin p) ℝ)
    (T₀ : TensorTrain.TTDecomposition D (fun _ ↦ p) r ℝ) :
    (ttModeContract B T₀).eval = Matrix.multilinearContract B T₀.eval := by
  funext i
  rw [TensorTrain.TTDecomposition.eval_def, ttModeContract_prefixMat hp B T₀ D le_rfl i,
    Matrix.multilinearContract_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [Matrix.smul_apply, smul_eq_mul, TensorTrain.TTDecomposition.eval_def]
  congr 1
  have hs : (fun q : Fin D ↦ if hq : q.1 < D then s ⟨q.1, hq⟩ else ⟨0, hp⟩) = s := by
    funext q; simp [q.2]
  rw [hs]

private def prefixRankEquiv (D p : ℕ) (hp : 1 ≤ p) (k : ℕ) (hk : k ≤ D / 2) :
    (Fin k → Fin p) ≃ Fin (compressTTRank D p ⟨k, by omega⟩) :=
  (littleEndianEquiv (fun _ : Fin k ↦ p)).trans
    (finCongr (by rw [compressTTRank_of_le_mid hp hk]; simp))

private def suffixRankEquiv (D p : ℕ) (hp : 1 ≤ p) (k : ℕ) (hk1 : D / 2 + 1 ≤ k) (hk2 : k ≤ D) :
    (Fin (D - k) → Fin p) ≃ Fin (compressTTRank D p ⟨k, by omega⟩) :=
  (littleEndianEquiv (fun _ : Fin (D - k) ↦ p)).trans
    (finCongr (by rw [compressTTRank_of_mid_lt hp hk1 hk2]; simp))

private def joinMidFin {D p : ℕ} (m : ℕ) (hm : m < D)
    (a : Fin m → Fin p) (s : Fin p) (b : Fin (D - (m + 1)) → Fin p) (q : Fin D) : Fin p :=
  if h1 : q.1 < m then a ⟨q.1, h1⟩
  else if h2 : q.1 = m then s
  else b ⟨q.1 - (m + 1), by omega⟩

private lemma exists_ttDecomposition_core {D p : ℕ} (hD : 1 ≤ D) (hp : 1 ≤ p)
    (C : (Fin D → Fin p) → ℝ) :
    have : NeZero (compressTTRank D p 0) := ⟨by rw [compressTTRank_zero D hp]; exact one_ne_zero⟩
    have : NeZero (compressTTRank D p (Fin.last D)) :=
      ⟨by rw [compressTTRank_last D hp]; exact one_ne_zero⟩
    ∃ T₀ : TensorTrain.TTDecomposition D (fun _ ↦ p) (compressTTRank D p) ℝ, T₀.eval = C := by
  have : NeZero (compressTTRank D p 0) := ⟨by rw [compressTTRank_zero D hp]; exact one_ne_zero⟩
  have : NeZero (compressTTRank D p (Fin.last D)) :=
    ⟨by rw [compressTTRank_last D hp]; exact one_ne_zero⟩
  have hr0_pos : 0 < compressTTRank D p ⟨0, Nat.zero_lt_succ D⟩ := by
    change 0 < compressTTRank D p 0; exact NeZero.pos _
  have hrD_pos : 0 < compressTTRank D p ⟨D, Nat.lt_succ_self D⟩ := by
    change 0 < compressTTRank D p (Fin.last D); exact NeZero.pos _
  set m : ℕ := D / 2
  have hm : m < D := by omega
  let T₀ : TensorTrain.TTDecomposition D (fun _ ↦ p) (compressTTRank D p) ℝ :=
    { cores := fun q α s β ↦
        if hlt : q.1 < m then
          if prefixRankEquiv D p hp (q.1 + 1) (by omega)
              (Fin.lastCases s ((prefixRankEquiv D p hp q.1 (by omega)).symm α)) = β then 1
          else 0
        else if heq : q.1 = m then
          let α' : Fin (compressTTRank D p ⟨m, by omega⟩) :=
            Fin.cast (congrArg (compressTTRank D p) (Fin.ext (by dsimp; omega))) α
          let β' : Fin (compressTTRank D p ⟨m + 1, by omega⟩) :=
            Fin.cast (congrArg (compressTTRank D p) (Fin.ext (by dsimp; omega))) β
          C (joinMidFin m hm ((prefixRankEquiv D p hp m le_rfl).symm α') s
            ((suffixRankEquiv D p hp (m + 1) le_rfl (by omega)).symm β'))
        else
          let tail : Fin (D - q.1) → Fin p := fun j ↦
            if hj : j.1 = 0 then s
            else (suffixRankEquiv D p hp (q.1 + 1) (by omega) (by omega)).symm β ⟨j.1 - 1, by omega⟩
          if suffixRankEquiv D p hp q.1 (by omega) (by omega) tail = α then 1 else 0 }
  refine ⟨T₀, ?_⟩
  have hpref : ∀ (k : ℕ) (hk : k ≤ m) (i : Fin D → Fin p)
      (β : Fin (compressTTRank D p ⟨k, by omega⟩)),
      T₀.prefixMat k (by omega) i ⟨0, hr0_pos⟩ β =
        if prefixRankEquiv D p hp k hk (fun j : Fin k ↦ i ⟨j.1, by omega⟩) = β then 1 else 0 := by
    intro k hk i
    induction k with
    | zero =>
      intro β
      have hr0 : compressTTRank D p ⟨0, Nat.zero_lt_succ D⟩ = 1 := compressTTRank_zero D hp
      have hβ0 : β = ⟨0, hr0_pos⟩ := Fin.ext (by omega)
      have heq0 : prefixRankEquiv D p hp 0 hk (fun j : Fin 0 ↦ i ⟨j.1, by omega⟩) = β :=
        Fin.ext (by omega)
      rw [TensorTrain.TTDecomposition.prefixMat_zero, Matrix.one_apply, heq0, ← hβ0]
    | succ k ih =>
      intro β
      rw [TensorTrain.TTDecomposition.prefixMat_succ, Matrix.mul_apply]
      have hk_lt : k < m := by omega
      have hih := ih (Nat.le_of_succ_le hk)
      simp_rw [hih, TensorTrain.TTDecomposition.slice_apply]
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      dsimp only [T₀]
      simp only [hk_lt, ↓reduceDIte, Equiv.symm_apply_apply]
      congr 1; congr 1; congr 1
      funext j
      refine Fin.lastCases ?_ (fun q ↦ ?_) j <;> simp
  have hsuff_aux : ∀ (dist k : ℕ) (hk1 : m + 1 ≤ k) (hk2 : k ≤ D) (_hd : D - k = dist)
      (i : Fin D → Fin p) (α : Fin (compressTTRank D p ⟨k, by omega⟩)),
      T₀.suffixMat k hk2 i α ⟨0, hrD_pos⟩ =
        if suffixRankEquiv D p hp k hk1 hk2 (fun j : Fin (D - k) ↦ i ⟨k + j.1, by omega⟩) = α
        then 1 else 0 := by
    intro dist
    induction dist with
    | zero =>
      intro k hk1 hk2 hd i α
      have hkD : k = D := by omega
      subst k
      have hrD : compressTTRank D p ⟨D, Nat.lt_succ_self D⟩ = 1 := compressTTRank_last D hp
      have hα0 : α = ⟨0, hrD_pos⟩ := Fin.ext (by omega)
      have heq0 : suffixRankEquiv D p hp D hk1 hk2
          (fun j : Fin (D - D) ↦ i ⟨D + j.1, by omega⟩) = α :=
        Fin.ext (by
          have h1 := (suffixRankEquiv D p hp D hk1 hk2
            (fun j : Fin (D - D) ↦ i ⟨D + j.1, by omega⟩)).2
          omega)
      rw [TensorTrain.TTDecomposition.suffixMat_last, Matrix.one_apply, heq0, ← hα0]
    | succ dist ih =>
      intro k hk1 hk2 hd i α
      have hk_lt : k < D := by omega
      rw [T₀.suffixMat_eq_slice_mul k hk_lt i, Matrix.mul_apply]
      have hih := ih (k + 1) (by omega) hk_lt (by omega) i
      simp_rw [hih, TensorTrain.TTDecomposition.slice_apply]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      dsimp only [T₀]
      have h1 : ¬ k < m := by omega
      have h2 : k ≠ m := by omega
      simp only [h1, h2, ↓reduceDIte, Equiv.symm_apply_apply]
      congr 1; congr 1; congr 1
      funext j
      split_ifs with hj
      · congr 1; ext; dsimp; omega
      · congr 1; ext; dsimp; omega
  have hsuff : ∀ (k : ℕ) (hk1 : m + 1 ≤ k) (hk2 : k ≤ D) (i : Fin D → Fin p)
      (α : Fin (compressTTRank D p ⟨k, by omega⟩)),
      T₀.suffixMat k hk2 i α ⟨0, hrD_pos⟩ =
        if suffixRankEquiv D p hp k hk1 hk2 (fun j : Fin (D - k) ↦ i ⟨k + j.1, by omega⟩) = α
        then 1 else 0 :=
    fun k hk1 hk2 i α ↦ hsuff_aux (D - k) k hk1 hk2 rfl i α
  funext i
  rw [TensorTrain.TTDecomposition.eval_eq_sum_prefix_slice_suffix T₀ ⟨m, hm⟩ i]
  simp_rw [hpref m le_rfl i, hsuff (m + 1) le_rfl (by omega) i]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  dsimp only [T₀]
  simp only [lt_self_iff_false, ↓reduceDIte, Fin.cast_refl, id_eq, Equiv.symm_apply_apply]
  congr 1; funext q
  simp only [joinMidFin]
  split_ifs with h1 h2
  · rfl
  · congr 1; ext; exact h2.symm
  · congr 1; ext; dsimp; omega

/-- **Constructive Shi–Townsend TT rank bound**: for any `1 ≤ D`, `1 ≤ p`, core tensor
`C : (Fin D → Fin p) → ℝ`, and mode matrices `B : Fin D → Matrix (Fin n) (Fin p) ℝ`, the
multilinear contraction `Matrix.multilinearContract B C` admits an explicit tensor-train
decomposition with bond ranks `compressTTRank D p k = min (p ^ k) (p ^ (D - k))`. -/
theorem exists_ttDecomposition_multilinearContract {D p n : ℕ} (hD : 1 ≤ D) (hp : 1 ≤ p)
    (C : (Fin D → Fin p) → ℝ) (B : Fin D → Matrix (Fin n) (Fin p) ℝ) :
    have : NeZero (compressTTRank D p 0) := ⟨by rw [compressTTRank_zero D hp]; exact one_ne_zero⟩
    have : NeZero (compressTTRank D p (Fin.last D)) :=
      ⟨by rw [compressTTRank_last D hp]; exact one_ne_zero⟩
    ∃ T : TensorTrain.TTDecomposition D (fun _ ↦ n) (compressTTRank D p) ℝ,
      T.eval = Matrix.multilinearContract B C := by
  have : NeZero (compressTTRank D p 0) := ⟨by rw [compressTTRank_zero D hp]; exact one_ne_zero⟩
  have : NeZero (compressTTRank D p (Fin.last D)) :=
    ⟨by rw [compressTTRank_last D hp]; exact one_ne_zero⟩
  obtain ⟨T₀, hT₀⟩ := exists_ttDecomposition_core hD hp C
  refine ⟨ttModeContract B T₀, ?_⟩
  rw [ttModeContract_eval hp B T₀, hT₀]

/-- **Proposition 3.2 (`prop:compress`, repaired sharp TT rank bound)**: for an analytic Gevrey-1
function `f` on a box `Ξ` with `0 < Ξ.diamInf` and Chebyshev orders `1 ≤ p ≤ n`, there exists a
tensor-train decomposition `T` of bond ranks `r_0 = r_D = 1` and
`r_k ≤ min (p ^ k) (p ^ (D - k))` such that `‖M - T.eval‖_C ≤ pttkErrorBound ... p` when `p < n`,
and `T.eval = M` (zero error) when `p = n`. -/
theorem proposition_compress {D p n : ℕ} (Ξ : NumericalAnalysis.AxisBox D) (hp : 1 ≤ p)
    (hpn : p ≤ n) {C_f γ_f : ℝ} {σ : ℕ} (hdiam : 0 < Ξ.diamInf)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (hreg : HasAnalyticDerivBound Ξ f C_f γ_f σ) :
    ∃ (r : Fin (D + 1) → ℕ) (_ : NeZero (r 0)) (_ : NeZero (r (Fin.last D)))
      (T : TensorTrain.TTDecomposition D (fun _ ↦ n) r ℝ),
      r 0 = 1 ∧ r (Fin.last D) = 1 ∧
      (∀ k : Fin (D + 1), r k ≤ min (p ^ k.1) (p ^ (D - k.1))) ∧
      (p < n → tensorChebNorm (coeffTensor Ξ n (hp.trans hpn) f - T.eval) ≤
        pttkErrorBound D C_f γ_f Ξ.diamInf σ p hp) ∧
      (p = n → T.eval = coeffTensor Ξ n (hp.trans hpn) f ∧
        tensorChebNorm (coeffTensor Ξ n (hp.trans hpn) f - T.eval) = 0) := by
  have hD : 1 ≤ D := by obtain ⟨r₀, _⟩ := Ξ.diamInf_pos_iff.mp hdiam; exact Fin.pos r₀
  have : NeZero (compressTTRank D p 0) := ⟨by rw [compressTTRank_zero D hp]; exact one_ne_zero⟩
  have : NeZero (compressTTRank D p (Fin.last D)) :=
    ⟨by rw [compressTTRank_last D hp]; exact one_ne_zero⟩
  let B : Fin D → Matrix (Fin n) (Fin p) ℝ := fun j ↦
    Matrix.of fun a s ↦
      chebBasisPoly (Ξ.lower j) (Ξ.upper j) p hp s
        (mappedChebNode (Ξ.lower j) (Ξ.upper j) n (hp.trans hpn) a)
  obtain ⟨T, hT⟩ := exists_ttDecomposition_multilinearContract hD hp (coeffTensor Ξ p hp f) B
  have hTeval : ∀ α : Fin D → Fin n,
      T.eval α = chebInterpMulti Ξ p hp f (multiChebNode Ξ n (hp.trans hpn) α) := fun α ↦ by
    rw [hT, Matrix.multilinearContract_apply, chebInterpMulti_def]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    simp only [B, Matrix.of_apply, multiChebNode_apply]
    ring
  refine ⟨compressTTRank D p, inferInstance, inferInstance, T,
    compressTTRank_zero D hp, compressTTRank_last D hp, compressTTRank_le D p, ?_, ?_⟩
  · intro _
    obtain ⟨hcont, hCf, hγ, hσ, hbound⟩ := (hasAnalyticDerivBound_iff _ _ _ _ _).mp hreg
    rw [tensorChebNorm_le_iff (pttkErrorBound_nonneg D hCf hγ.le hdiam.le σ p hp)]
    intro α
    rw [Pi.sub_apply, coeffTensor_def, hTeval α, chebInterpMulti_eq_tensorChebyshevInterp,
      pttkErrorBound_def]
    exact NumericalAnalysis.abs_sub_tensorChebyshevInterp_le_of_contDiffOn Ξ p hp hCf hγ hσ hdiam
      hcont hbound (multiChebNode_mem_toSet Ξ n (hp.trans hpn) α)
  · intro heq
    subst heq
    have hTeq : T.eval = coeffTensor Ξ p hp f := by
      funext α
      rw [hTeval α, chebInterpMulti_eq_tensorChebyshevInterp, coeffTensor_def]
      let revEquiv : Fin p ≃ Fin p :=
        Equiv.ofBijective Fin.rev ⟨Fin.rev_injective, Fin.rev_surjective⟩
      have hnode : multiChebNode Ξ p hp α =
          NumericalAnalysis.tensorChebyshevNode Ξ p hp (fun j ↦ revEquiv (α j)) := by
        ext j
        rw [multiChebNode_apply, NumericalAnalysis.tensorChebyshevNode_apply, mappedChebNode_def,
          chebAffineMap_eq_boxFromRef_neg, ← chebNode_rev p hp (α j), chebNode_def]
        rfl
      rw [hnode, NumericalAnalysis.tensorChebyshevInterp_apply_node]
    exact ⟨hTeq, by rw [hTeq, sub_self, tensorChebNorm_zero]⟩

private lemma iteratedDerivWithin_affine_Icc {a b c d : ℝ} (hab : a < b) :
    ∀ (v : ℕ) (t : ℝ), t ∈ Set.Icc a b →
      iteratedDerivWithin v (fun s ↦ c + d * s) (Set.Icc a b) t =
        if v = 0 then c + d * t else if v = 1 then d else 0 := by
  intro v; induction v with
  | zero => intro t _; simp [iteratedDerivWithin_zero]
  | succ v ih =>
    intro t ht
    rw [iteratedDerivWithin_succ, derivWithin_congr (fun u hu ↦ ih u hu) (ih t ht)]
    match v with
    | 0 =>
      simp only [↓reduceIte]
      have h1 : HasDerivAt (fun s ↦ c + d * s) d t := by
        simpa using ((hasDerivAt_id t).const_mul d).const_add c
      exact h1.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab t ht)
    | 1 =>
      simp only [Nat.one_ne_zero, ↓reduceIte]
      exact (hasDerivAt_const t d).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab t ht)
    | v + 2 =>
      simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte, Nat.reduceEqDiff]
      exact (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab t ht)

/-- **Counterexample to literal `r_1 = 1`**: the literal `r_1 = 1` typographical slip in the
statement of
Proposition 3.2 (where the proof itself establishes `r_k ≤ min (p ^ k) (p ^ (D - k))`) is false for
`D = 2`, `p = n = 2`, `Ξ = [-1, 1]^2`, and `f(x) = 1 + x_0 x_1`, which satisfies
`HasAnalyticDerivBound Ξ f 2 1 2` yet has a full-rank `2 × 2` Chebyshev evaluation matrix. -/
theorem counterexample_compress_literal_r1_eq_one :
    let Ξ : NumericalAnalysis.AxisBox 2 := ⟨fun _ ↦ -1, fun _ ↦ 1, fun _ ↦ by norm_num⟩
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 1 + x 0 * x 1
    0 < Ξ.diamInf ∧ HasAnalyticDerivBound Ξ f 2 1 2 ∧
      ¬ ∃ (r : Fin 3 → ℕ) (_ : NeZero (r 0)) (_ : NeZero (r (Fin.last 2)))
          (T : TensorTrain.TTDecomposition 2 (fun _ ↦ 2) r ℝ),
        r 0 = 1 ∧ r ⟨1, by omega⟩ = 1 ∧ r ⟨2, by omega⟩ = 1 ∧
        tensorChebNorm (coeffTensor Ξ 2 (by omega) f - T.eval) = 0 := by
  intro Ξ f
  refine ⟨(NumericalAnalysis.AxisBox.diamInf_pos_iff Ξ).mpr ⟨0, by simp [Ξ]⟩, ?_, ?_⟩
  · refine (hasAnalyticDerivBound_iff Ξ f 2 1 2).mpr ⟨?_, by norm_num, by norm_num, by omega, ?_⟩
    · have h0 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
      have h1 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
      exact (contDiff_const.add (h0.mul h1)).contDiffOn
    · intro r x hx v t ht
      have hrhs : (2 : ℝ) * ((v + 2 - 1).factorial : ℝ) / ((1 : ℝ) ^ v * ((2 - 1).factorial : ℝ)) =
          2 * ((v + 1).factorial : ℝ) := by simp
      rw [hrhs]
      have hhab : (-1 : ℝ) < 1 := by norm_num
      have hx0 : |x 0| ≤ 1 := abs_le.mpr (hx 0)
      have hx1 : |x 1| ≤ 1 := abs_le.mpr (hx 1)
      have ht_abs : |t| ≤ 1 := abs_le.mpr ht
      fin_cases r
      · have hfun : (fun s : ℝ ↦ f (NumericalAnalysis.updateCoord x 0 s)) =
            fun s ↦ 1 + x 1 * s := funext fun s ↦ by simp [f, mul_comm]
        change |iteratedDerivWithin v (fun s ↦ f (NumericalAnalysis.updateCoord x 0 s))
          (Set.Icc (-1) 1) t| ≤ _
        rw [hfun, iteratedDerivWithin_affine_Icc hhab v t ht]
        split_ifs with hv0 hv1
        · subst hv0; simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, mul_one]
          calc |1 + x 1 * t| ≤ |1| + |x 1 * t| := abs_add_le _ _
            _ = 1 + |x 1| * |t| := by rw [abs_one, abs_mul]
            _ ≤ 1 + 1 * 1 := by gcongr
            _ = 2 := by norm_num
        · subst hv1; simp only [Nat.reduceAdd, Nat.factorial_two, Nat.cast_ofNat]
          linarith
        · rw [abs_zero]; positivity
      · have hfun : (fun s : ℝ ↦ f (NumericalAnalysis.updateCoord x 1 s)) =
            fun s ↦ 1 + x 0 * s := funext fun s ↦ by simp [f]
        change |iteratedDerivWithin v (fun s ↦ f (NumericalAnalysis.updateCoord x 1 s))
          (Set.Icc (-1) 1) t| ≤ _
        rw [hfun, iteratedDerivWithin_affine_Icc hhab v t ht]
        split_ifs with hv0 hv1
        · subst hv0; simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, mul_one]
          calc |1 + x 0 * t| ≤ |1| + |x 0 * t| := abs_add_le _ _
            _ = 1 + |x 0| * |t| := by rw [abs_one, abs_mul]
            _ ≤ 1 + 1 * 1 := by gcongr
            _ = 2 := by norm_num
        · subst hv1; simp only [Nat.reduceAdd, Nat.factorial_two, Nat.cast_ofNat]
          linarith
        · rw [abs_zero]; positivity
  · rintro ⟨r, _, _, T, hr0, hr1, hr2, hnorm⟩
    have hTeq : T.eval = coeffTensor Ξ 2 (by omega) f :=
      (sub_eq_zero.mp ((tensorChebNorm_eq_zero_iff _).mp hnorm)).symm
    have hr0_pos : 0 < r (0 : Fin 2).castSucc := by change 0 < r 0; omega
    have hr1_pos : 0 < r (0 : Fin 2).succ := by change 0 < r ⟨1, by omega⟩; omega
    have hr1_pos' : 0 < r (1 : Fin 2).castSucc := by change 0 < r ⟨1, by omega⟩; omega
    have hr2_pos : 0 < r (1 : Fin 2).succ := by change 0 < r ⟨2, by omega⟩; omega
    have hrank1 : ∀ i j : Fin 2,
        coeffTensor Ξ 2 (by omega) f ![i, j] =
          T.cores 0 ⟨0, hr0_pos⟩ i ⟨0, hr1_pos⟩ * T.cores 1 ⟨0, hr1_pos'⟩ j ⟨0, hr2_pos⟩ := by
      intro i j
      rw [← hTeq, TensorTrain.TTDecomposition.eval_eq_first_core]
      have h1 : ∀ β : Fin (r ⟨1, by omega⟩), β = ⟨0, hr1_pos⟩ := fun β ↦ Fin.ext (by omega)
      rw [Finset.sum_eq_single ⟨0, hr1_pos⟩ (fun β _ hne ↦ absurd (h1 β) hne)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      rw [T.suffixMat_eq_slice_mul 1 (by omega) ![i, j],
        TensorTrain.TTDecomposition.suffixMat_last, Matrix.mul_one,
        TensorTrain.TTDecomposition.slice_apply]
      rfl
    have hdet :
        coeffTensor Ξ 2 (by omega) f ![0, 0] * coeffTensor Ξ 2 (by omega) f ![1, 1] -
          coeffTensor Ξ 2 (by omega) f ![0, 1] * coeffTensor Ξ 2 (by omega) f ![1, 0] = 0 := by
      rw [hrank1 0 0, hrank1 1 1, hrank1 0 1, hrank1 1 0]; ring
    set c : ℝ := mappedChebNode (-1) 1 2 (by omega) 0
    have hc1 : mappedChebNode (-1) 1 2 (by omega) 1 = -c := by
      simp only [c, mappedChebNode_def, chebAffineMap_def]
      have hrev : chebNode 2 (by omega) 1 = -chebNode 2 (by omega) 0 := by
        simpa [Fin.rev] using chebNode_rev 2 (by omega) 0
      rw [hrev]; ring
    have hc_sq : c ^ 2 = 1 / 2 := by
      have hc_val : c = -Real.cos (Real.pi / 4) := by
        simp only [c, mappedChebNode_def, chebAffineMap_def, chebNode_def,
          NumericalAnalysis.chebyshevZeroNodeFin_def, Polynomial.Chebyshev.chebyshevZeroNode_def,
          Fin.val_cast, Fin.val_zero]
        have hang : ((2 * (0 : ℕ) + 1 : ℝ) * Real.pi) / (2 * ((2 - 1 : ℕ) + 1 : ℝ)) =
            Real.pi / 4 := by norm_num
        rw [hang]; ring
      rw [hc_val, neg_sq, Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hM00 : coeffTensor Ξ 2 (by omega) f ![0, 0] = 1 + c ^ 2 := by
      simp only [coeffTensor_def, f, multiChebNode_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Ξ, c]; ring
    have hM11 : coeffTensor Ξ 2 (by omega) f ![1, 1] = 1 + c ^ 2 := by
      simp only [coeffTensor_def, f, multiChebNode_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Ξ, hc1]; ring
    have hM01 : coeffTensor Ξ 2 (by omega) f ![0, 1] = 1 - c ^ 2 := by
      simp only [coeffTensor_def, f, multiChebNode_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Ξ, c, hc1]; ring
    have hM10 : coeffTensor Ξ 2 (by omega) f ![1, 0] = 1 - c ^ 2 := by
      simp only [coeffTensor_def, f, multiChebNode_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Ξ, c, hc1]; ring
    rw [hM00, hM11, hM01, hM10, hc_sq] at hdet
    norm_num at hdet

private lemma iteratedDerivWithin_const_add_exp_Icc {a b c : ℝ} (hab : a < b) :
    ∀ (v : ℕ) (t : ℝ), t ∈ Set.Icc a b →
      iteratedDerivWithin v (fun s ↦ c + Real.exp s) (Set.Icc a b) t =
        if v = 0 then c + Real.exp t else Real.exp t := by
  intro v; induction v with
  | zero => intro t _; simp [iteratedDerivWithin_zero]
  | succ v ih =>
    intro t ht
    rw [iteratedDerivWithin_succ, derivWithin_congr (fun u hu ↦ ih u hu) (ih t ht)]
    match v with
    | 0 =>
      simp only [↓reduceIte, Nat.succ_ne_zero]
      have h1 : HasDerivAt (fun s ↦ c + Real.exp s) (Real.exp t) t := by
        simpa using (Real.hasDerivAt_exp t).const_add c
      exact h1.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab t ht)
    | v + 1 =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      exact (Real.hasDerivAt_exp t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab t ht)

/-- **Joint non-vacuity witness** for Proposition 3.1 and Proposition 3.2: on
`Bs = [0, 1]`, `Bp = [1, 2]`, `Bt = [2, 3]` with the non-polynomial parametric kernel
`κ(x, y; θ) = exp(x_0) + exp(y_0) + exp(θ_0)`, all hypotheses of `proposition_compress` (with
`p = 1 < 2 = n`) and `proposition_error` hold jointly with `diamInf = 1 > 0`. -/
theorem witness_prop_error_and_compress :
    let Bs : NumericalAnalysis.AxisBox 1 := ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ by norm_num⟩
    let Bp : NumericalAnalysis.AxisBox 1 := ⟨fun _ ↦ 1, fun _ ↦ 2, fun _ ↦ by norm_num⟩
    let Bt : NumericalAnalysis.AxisBox 1 := ⟨fun _ ↦ 2, fun _ ↦ 3, fun _ ↦ by norm_num⟩
    let κ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun x y θ ↦ Real.exp (x 0) + Real.exp (y 0) + Real.exp (θ 0)
    let X : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      fun i ↦ WithLp.toLp 2 fun _ ↦ if i = 0 then (0 : ℝ) else 1
    let Y : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      fun j ↦ WithLp.toLp 2 fun _ ↦ if j = 0 then (2 : ℝ) else 3
    0 < (concatBox Bs Bp Bt).diamInf ∧
      ∃ (r : Fin 4 → ℕ) (_ : NeZero (r 0)) (_ : NeZero (r (Fin.last 3)))
        (T : TensorTrain.TTDecomposition 3 (fun _ ↦ 2) r ℝ),
        r 0 = 1 ∧ r (Fin.last 3) = 1 ∧
        (∀ k : Fin 4, r k ≤ 1) ∧
        tensorChebNorm (coeffTensor (concatBox Bs Bp Bt) 2 (by omega) (fKappa κ) - T.eval) ≤
          pttkErrorBound 3 (3 * Real.exp 3) 1 (concatBox Bs Bp Bt).diamInf 1 1 le_rfl ∧
        sSup {e : ℝ | ∃ θ ∈ Bp.toSet, e = matrixChebNorm (kernelMatrix κ X Y θ -
            pttkApprox Bp (by omega : 1 ≤ 2) (factorMatrix Bs 2 (by omega) X)
              (factorMatrix Bt 2 (by omega) Y) T θ)} ≤
          pttkErrorBound 3 (3 * Real.exp 3) 1 (concatBox Bs Bp Bt).diamInf 1 2 (by omega) +
            (lebesgueConst 2 (by omega)) ^ 3 *
              tensorChebNorm
                (coeffTensor (concatBox Bs Bp Bt) 2 (by omega) (fKappa κ) - T.eval) := by
  intro Bs Bp Bt κ X Y
  have hlo0 : (concatBox Bs Bp Bt).lower 0 = 0 := concatBox_lower_left Bs Bp Bt 0
  have hhi0 : (concatBox Bs Bp Bt).upper 0 = 1 := concatBox_upper_left Bs Bp Bt 0
  have hlo1 : (concatBox Bs Bp Bt).lower 1 = 1 := concatBox_lower_mid Bs Bp Bt 0
  have hhi1 : (concatBox Bs Bp Bt).upper 1 = 2 := concatBox_upper_mid Bs Bp Bt 0
  have hlo2 : (concatBox Bs Bp Bt).lower 2 = 2 := concatBox_lower_right Bs Bp Bt 0
  have hhi2 : (concatBox Bs Bp Bt).upper 2 = 3 := concatBox_upper_right Bs Bp Bt 0
  have hdiam : 0 < (concatBox Bs Bp Bt).diamInf := by
    rw [NumericalAnalysis.AxisBox.diamInf_pos_iff]
    exact ⟨0, by rw [hlo0, hhi0]; norm_num⟩
  have hreg : HasAnalyticDerivBound (concatBox Bs Bp Bt) (fKappa κ) (3 * Real.exp 3) 1 1 := by
    refine (hasAnalyticDerivBound_iff _ _ _ _ _).mpr ⟨?_, by positivity, by norm_num, le_rfl, ?_⟩
    · have hfK : fKappa κ = fun ξ : EuclideanSpace ℝ (Fin 3) ↦
          Real.exp (ξ 0) + Real.exp (ξ 2) + Real.exp (ξ 1) := by
        funext ξ; simp [fKappa_def, splitDomain_def, κ]
      rw [hfK]
      have h0 : ContDiff ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (ξ 0)) :=
        Real.contDiff_exp.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
      have h1 : ContDiff ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (ξ 1)) :=
        Real.contDiff_exp.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
      have h2 : ContDiff ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (ξ 2)) :=
        Real.contDiff_exp.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
      exact ((h0.add h2).add h1).contDiffOn
    · intro r ξ hξ v t ht
      have hfac : (1 : ℝ) ≤ (v.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos v
      have hrhs : 3 * Real.exp 3 * ((v + 1 - 1).factorial : ℝ) /
          ((1 : ℝ) ^ v * ((1 - 1).factorial : ℝ)) = 3 * Real.exp 3 * (v.factorial : ℝ) := by simp
      rw [hrhs]
      have hξ0 : ξ 0 ≤ 1 := by simpa [hhi0] using (hξ 0).2
      have hξ1 : ξ 1 ≤ 2 := by simpa [hhi1] using (hξ 1).2
      have hξ2 : ξ 2 ≤ 3 := by simpa [hhi2] using (hξ 2).2
      have he3 : (0 : ℝ) ≤ 3 * Real.exp 3 := by positivity
      fin_cases r
      · have hfun : (fun s ↦ fKappa κ (NumericalAnalysis.updateCoord ξ 0 s)) =
            fun s ↦ (Real.exp (ξ 2) + Real.exp (ξ 1)) + Real.exp s := by
          funext s; simp [fKappa_def, splitDomain_def, κ]; ring
        have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by simpa [hlo0, hhi0] using ht
        change |iteratedDerivWithin v (fun s ↦ fKappa κ (NumericalAnalysis.updateCoord ξ 0 s))
          (Set.Icc ((concatBox Bs Bp Bt).lower 0) ((concatBox Bs Bp Bt).upper 0)) t| ≤ _
        rw [hlo0, hhi0, hfun, iteratedDerivWithin_const_add_exp_Icc (by norm_num) v t ht']
        split_ifs
        · rw [abs_of_pos (by positivity)]
          have : Real.exp (ξ 2) + Real.exp (ξ 1) + Real.exp t ≤ 3 * Real.exp 3 := by
            linarith [Real.exp_le_exp.mpr hξ2, Real.exp_le_exp.mpr (by linarith : ξ 1 ≤ 3),
              Real.exp_le_exp.mpr (by linarith [ht'.2] : t ≤ 3)]
          exact this.trans (le_mul_of_one_le_right he3 hfac)
        · rw [abs_of_pos (Real.exp_pos t)]
          have : Real.exp t ≤ 3 * Real.exp 3 := by
            linarith [Real.exp_le_exp.mpr (by linarith [ht'.2] : t ≤ 3), Real.exp_pos 3]
          exact this.trans (le_mul_of_one_le_right he3 hfac)
      · have hfun : (fun s ↦ fKappa κ (NumericalAnalysis.updateCoord ξ 1 s)) =
            fun s ↦ (Real.exp (ξ 0) + Real.exp (ξ 2)) + Real.exp s := by
          funext s; simp [fKappa_def, splitDomain_def, κ]
        have ht' : t ∈ Set.Icc (1 : ℝ) 2 := by simpa [hlo1, hhi1] using ht
        change |iteratedDerivWithin v (fun s ↦ fKappa κ (NumericalAnalysis.updateCoord ξ 1 s))
          (Set.Icc ((concatBox Bs Bp Bt).lower 1) ((concatBox Bs Bp Bt).upper 1)) t| ≤ _
        rw [hlo1, hhi1, hfun, iteratedDerivWithin_const_add_exp_Icc (by norm_num) v t ht']
        split_ifs
        · rw [abs_of_pos (by positivity)]
          have : Real.exp (ξ 0) + Real.exp (ξ 2) + Real.exp t ≤ 3 * Real.exp 3 := by
            linarith [Real.exp_le_exp.mpr (by linarith : ξ 0 ≤ 3), Real.exp_le_exp.mpr hξ2,
              Real.exp_le_exp.mpr (by linarith [ht'.2] : t ≤ 3)]
          exact this.trans (le_mul_of_one_le_right he3 hfac)
        · rw [abs_of_pos (Real.exp_pos t)]
          have : Real.exp t ≤ 3 * Real.exp 3 := by
            linarith [Real.exp_le_exp.mpr (by linarith [ht'.2] : t ≤ 3), Real.exp_pos 3]
          exact this.trans (le_mul_of_one_le_right he3 hfac)
      · have hfun : (fun s ↦ fKappa κ (NumericalAnalysis.updateCoord ξ 2 s)) =
            fun s ↦ (Real.exp (ξ 0) + Real.exp (ξ 1)) + Real.exp s := by
          funext s; simp [fKappa_def, splitDomain_def, κ]; ring
        have ht' : t ∈ Set.Icc (2 : ℝ) 3 := by simpa [hlo2, hhi2] using ht
        change |iteratedDerivWithin v (fun s ↦ fKappa κ (NumericalAnalysis.updateCoord ξ 2 s))
          (Set.Icc ((concatBox Bs Bp Bt).lower 2) ((concatBox Bs Bp Bt).upper 2)) t| ≤ _
        rw [hlo2, hhi2, hfun, iteratedDerivWithin_const_add_exp_Icc (by norm_num) v t ht']
        split_ifs
        · rw [abs_of_pos (by positivity)]
          have : Real.exp (ξ 0) + Real.exp (ξ 1) + Real.exp t ≤ 3 * Real.exp 3 := by
            linarith [Real.exp_le_exp.mpr (by linarith : ξ 0 ≤ 3),
              Real.exp_le_exp.mpr (by linarith : ξ 1 ≤ 3), Real.exp_le_exp.mpr ht'.2]
          exact this.trans (le_mul_of_one_le_right he3 hfac)
        · rw [abs_of_pos (Real.exp_pos t)]
          have : Real.exp t ≤ 3 * Real.exp 3 := by
            linarith [Real.exp_le_exp.mpr ht'.2, Real.exp_pos 3]
          exact this.trans (le_mul_of_one_le_right he3 hfac)
  obtain ⟨r, hr0_nz, hr3_nz, T, hr0, hr3, hr_le, hcomp_lt, -⟩ :=
    proposition_compress (concatBox Bs Bp Bt) le_rfl (by omega : 1 ≤ 2) hdiam (fKappa κ) hreg
  have hX : ∀ a, X a ∈ Bs.toSet := fun a _ ↦ by
    simp only [X, Bs]; split_ifs <;> norm_num
  have hY : ∀ b, Y b ∈ Bt.toSet := fun b _ ↦ by
    simp only [Y, Bt]; split_ifs <;> norm_num
  refine ⟨hdiam, r, hr0_nz, hr3_nz, T, hr0, hr3, fun k ↦ by simpa using hr_le k,
    hcomp_lt (by omega), ?_⟩
  exact proposition_error hr0 hr3 Bs Bp Bt (by omega) κ X hX Y hY T hdiam hreg Bp.toSet le_rfl

end Papers.arxiv_2406_06344

end
