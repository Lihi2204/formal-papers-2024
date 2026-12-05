module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrinal Kumar, Varun Ramanathan, Ramprasad
   Saptharishi, Ben Lee Volk, "Towards Deterministic Algorithms for Constant-Depth Factors of
   Constant-Depth Circuits", arXiv:2403.01965, https://arxiv.org/abs/2403.01965. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Basic
public import Cslib.Computability.Circuit.Composition
public import CslibFrontier.Computability.Circuit.Arithmetic
public import CslibFrontier.Computability.Circuit.Arithmetic.Adjugate
public import CslibFrontier.Computability.Circuit.Arithmetic.Determinant
public import CslibFrontier.Computability.Circuit.Arithmetic.VP
public import CslibFrontier.Computability.Circuit.Pi
public import CslibFrontier.Foundations.Data.MvPolynomial.LastVariable
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Papers.arxiv_2403_01965.AlgebraPrelims
public import Papers.arxiv_2403_01965.BaseFieldCircuit
public import Papers.arxiv_2403_01965.Defs
public import Papers.arxiv_2403_01965.MinPolyCircuit
public import Papers.arxiv_2403_01965.NewtonIteration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complex-Field Minimal Polynomial Circuit (`arXiv:2403.01965`, Lemma 3.1 / Appendix B.4)

This module formalizes the verbatim complex-field version of **Lemma 3.1 / Appendix B.4**
(`approx_root_minpoly`, `lem:approx-root-minpoly`, L264 & L695–720) using `M† M`
(`rank_polyConjTranspose_mul_self`), Bird's determinant (`exists_circuit_det`), and
Baur–Strassen adjugate circuits (`exists_circuit_adjugate`) over `ℂ`.
-/

public section

namespace Papers.arxiv_2403_01965

open Cslib.Circuits Cslib.Circuits.Arithmetic Finset Matrix MvPolynomial

/-- **Computing minimal polynomials of approximate roots over `ℂ`** (`lem:approx-root-minpoly`,
L264 & L695–720): given a division-free circuit `cΦ` over `ℂ` computing an approximate root `Φ_k`
of an irreducible monic polynomial `G(x, y) ∈ ℂ[x, y]` of `y`-degree `d ≥ 1` and `x`-degree `≤ D`
with `G(x, Φ_k) ∈ ⟨x⟩^{k+1}` (`2 * d * D ≤ k`), there exist division-free circuits `numG` (in
`x, y`) and `denG` (in `x` alone) such that `ofDivPair numG (denG.mapInputs Fin.castSucc)`
computes `G(x, y)` in size polynomial in `cΦ.size`, `d`, `D`, and `k`. -/
theorem approx_root_minpoly {n d D k : ℕ} (cΦ : Circuit (arithSignature ℂ) n 1)
    {G : MvPolynomial (Fin (n + 1)) ℂ}
    (hGmon : (lastVariableEquiv ℂ n G).Monic) (hGirr : Irreducible G)
    (hGdy : G.degreeOf (Fin.last n) = d) (hd : 1 ≤ d)
    (hGx : ∀ i, ((lastVariableEquiv ℂ n G).coeff i).totalDegree ≤ D)
    (hGvan : aeval (Fin.snoc X (cΦ.polynomial 0)) G ∈ (idealOfVars (Fin n) ℂ) ^ (k + 1))
    (hk : 2 * d * D ≤ k) :
    let C := d * (D + 1)
    let S_entry := 1 + 2 * (k + 1) ^ 2 * (1 + d * (cΦ.size + 1)) + 2
    ∃ (numG : Circuit (arithSignature ℂ) (n + 1) 1) (denG : Circuit (arithSignature ℂ) n 1),
      ComputesPoly (ofDivPair numG (denG.mapInputs Fin.castSucc)) G ∧
      (ofDivPair numG (denG.mapInputs Fin.castSucc)).size ≤
        2 * ((C * C + C) * (1 + (k + 1) * (2 * S_entry + 2)) +
          (18 * C ^ 4 + 2 * C ^ 2 + C + 26)) + d * (D + d + 5) + d + 5 := by
  intro C S_entry
  let φ := cΦ.polynomial 0
  let Mcirc : Fin (k + 1) → Fin C → Circuit (arithSignature ℂ) n 1 := fun m col =>
    let ij := finProdFinEquiv.symm col
    if hjm : ij.2.val ≤ m.val then
      selectOutputCircuit (homogenizeCircuit k (powCircuit cΦ ij.1.val))
        ⟨m.val - ij.2.val, by omega⟩
    else
      mkConstCircuit n 0
  let bcirc : Fin (k + 1) → Circuit (arithSignature ℂ) n 1 := fun m =>
    negCircuit (selectOutputCircuit (homogenizeCircuit k (powCircuit cΦ d)) m)
  let M : Matrix (Fin (k + 1)) (Fin C) (MvPolynomial (Fin n) ℂ) :=
    Matrix.of fun m col => (Mcirc m col).polynomial 0
  let b : Fin (k + 1) → MvPolynomial (Fin n) ℂ := fun m => (bcirc m).polynomial 0
  have hM_eq : ∀ (m : Fin (k + 1)) (i : Fin d) (j : Fin (D + 1)),
      M m (finProdFinEquiv (i, j)) =
        if j.val ≤ m.val then homogeneousComponent (m.val - j.val) (φ ^ i.val) else 0 := by
    intro m i j
    simp only [M, Matrix.of_apply, Mcirc, Equiv.symm_apply_apply]
    split_ifs with hjm
    · rw [polynomial_selectOutputCircuit, polynomial_homogenizeCircuit, polynomial_powCircuit]
    · simp [polynomial_mkConstCircuit]
  have hb_eq : ∀ m : Fin (k + 1), b m = -(homogeneousComponent m.val (φ ^ d)) := fun m => by
    simp only [b, bcirc, φ, polynomial_negCircuit, polynomial_selectOutputCircuit,
      polynomial_homogenizeCircuit, polynomial_powCircuit]
  -- Full column rank of `M` over `ℂ(x)` via `eq_zero_of_scaleT_vanishes_lt_degY` with `id`.
  have hker : ∀ w : Fin C → MvPolynomial (Fin n) ℂ, M *ᵥ w = 0 → w = 0 := by
    intro w hMw
    let w2 : Fin d → Fin (D + 1) → MvPolynomial (Fin n) ℂ :=
      fun i j => w (finProdFinEquiv (i, j))
    have hGvan' : aeval (Fin.snoc X φ) (MvPolynomial.map (RingHom.id ℂ) G) ∈
        (idealOfVars (Fin n) ℂ) ^ (k + 1) := by rw [MvPolynomial.map_id]; exact hGvan
    have hw2 := eq_zero_of_scaleT_vanishes_lt_degY (RingHom.id ℂ) hGmon hGirr hGdy hd hGx
      hGvan' hk w2 fun m => by
      have hm := congrFun hMw m
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hm
      have hreidx : ∑ i : Fin d, ∑ j : Fin (D + 1),
            M m (finProdFinEquiv (i, j)) * w2 i j = ∑ col : Fin C, M m col * w col := by
        rw [← Fintype.sum_prod_type']
        exact Fintype.sum_equiv finProdFinEquiv _ _ fun _ => rfl
      rw [← hreidx] at hm
      simpa only [hM_eq, MvPolynomial.map_id, RingHom.id_apply] using hm
    funext col
    rw [← Equiv.apply_symm_apply finProdFinEquiv col]
    exact hw2 (finProdFinEquiv.symm col).1 (finProdFinEquiv.symm col).2
  have hrank := rank_eq_cols_of_poly_ker_eq_zero M hker
  have hdet_ne : (polyConjTranspose M * M).det ≠ 0 :=
    (rank_polyConjTranspose_mul_self M hrank).1
  -- True coefficient vector `zG` satisfies `M *ᵥ zG = b`.
  let zG : Fin C → MvPolynomial (Fin n) ℂ := fun col =>
    let ij := finProdFinEquiv.symm col
    homogeneousComponent ij.2.val ((lastVariableEquiv ℂ n G).coeff ij.1.val)
  have hzG_apply : ∀ (i : Fin d) (j : Fin (D + 1)),
      zG (finProdFinEquiv (i, j)) =
        homogeneousComponent j.val ((lastVariableEquiv ℂ n G).coeff i.val) := fun i j => by
    dsimp only [zG]; rw [Equiv.symm_apply_apply]
  have hG_expand : G = X (Fin.last n) ^ d +
      ∑ i : Fin d,
        (∑ j : Fin (D + 1), rename Fin.castSucc (zG (finProdFinEquiv (i, j)))) *
          X (Fin.last n) ^ i.val := by
    simp_rw [hzG_apply]
    exact mvPoly_eq_X_pow_add_sum_hom hGmon hGdy hGx
  have hMzG : M *ᵥ zG = b := by
    funext m
    rw [hb_eq m]
    have hhom0 : homogeneousComponent m.val (aeval (Fin.snoc X φ) G) = 0 := by
      ext s
      rw [coeff_homogeneousComponent]
      split_ifs with hs
      · exact (mem_idealOfVars_pow_iff (k + 1) _).1 hGvan s (by omega)
      · simp
    have hGev : aeval (Fin.snoc X φ) G =
        φ ^ d + ∑ i : Fin d, ∑ j : Fin (D + 1), zG (finProdFinEquiv (i, j)) * φ ^ i.val := by
      conv_lhs => rw [hG_expand]
      simp only [map_add, map_pow, aeval_X, Fin.snoc_last, map_sum, map_mul, Finset.sum_mul]
      congr 1
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      congr 1
      rw [aeval_rename]
      have hcomp : (Fin.snoc (X : Fin n → MvPolynomial (Fin n) ℂ) φ) ∘ Fin.castSucc = X :=
        funext fun l => Fin.snoc_castSucc _ _ _
      rw [hcomp, aeval_X_left_apply]
    rw [hGev, map_add, map_sum] at hhom0
    have hsum_hom : ∑ i : Fin d, homogeneousComponent m.val
          (∑ j : Fin (D + 1), zG (finProdFinEquiv (i, j)) * φ ^ i.val) = (M *ᵥ zG) m := by
      have hreidx : ∑ i : Fin d, ∑ j : Fin (D + 1),
            M m (finProdFinEquiv (i, j)) * zG (finProdFinEquiv (i, j)) = (M *ᵥ zG) m := by
        rw [Matrix.mulVec, dotProduct, ← Fintype.sum_prod_type']
        exact Fintype.sum_equiv finProdFinEquiv _ _ fun _ => rfl
      rw [← hreidx]
      refine sum_congr rfl fun i _ => ?_
      rw [map_sum]
      refine sum_congr rfl fun j _ => ?_
      have hhom_z : (zG (finProdFinEquiv (i, j))).IsHomogeneous j.val := by
        rw [hzG_apply]
        exact homogeneousComponent_isHomogeneous j.val _
      rw [homogeneousComponent_mul_of_isHomogeneous hhom_z m.val, hM_eq]
      split_ifs <;> ring
    rw [hsum_hom] at hhom0
    exact eq_neg_of_add_eq_zero_right hhom0
  -- Build circuits for `M† M`, `M† b`, `det(M† M)`, `adj(M† M) * (M† b)` over `ℂ`.
  let Mconj : Fin (k + 1) → Fin C → Circuit (arithSignature ℂ) n 1 :=
    fun m col => mapCircuit (starRingEnd ℂ) (Mcirc m col)
  let GMatC : Fin C → Fin C → Circuit (arithSignature ℂ) n 1 := fun a b' =>
    mkSumCircuit fun m : Fin (k + 1) => mkMulCircuit (Mconj m a) (Mcirc m b')
  let GVecC : Fin C → Circuit (arithSignature ℂ) n 1 := fun a =>
    mkSumCircuit fun m : Fin (k + 1) => mkMulCircuit (Mconj m a) (bcirc m)
  obtain ⟨cDet, hcDet, hcDetSz⟩ := exists_circuit_det (K := ℂ) C
  obtain ⟨cAdj, hcAdjSz, hcAdj⟩ := exists_circuit_adjugate (K := ℂ) C
  let flatA := Circuit.pi fun p : Fin (C * C) =>
    GMatC (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
  let detAdjC : Circuit (arithSignature ℂ) (C * C + C) ((1 + C * C) + C) :=
    ((cDet.append cAdj).comp (Circuit.wiring (arithSignature ℂ) (Fin.castAdd C))).append
      (Circuit.wiring (arithSignature ℂ) (Fin.natAdd (C * C)))
  let matVecC : Circuit (arithSignature ℂ) ((1 + C * C) + C) (C + 1) :=
    Circuit.pi (Fin.cons
      (mkInputCircuit (Fin.castAdd C (Fin.castAdd (C * C) (0 : Fin 1))))
      fun i => mkSumCircuit fun j : Fin C =>
        mkMulCircuit
          (mkInputCircuit (Fin.castAdd C (Fin.natAdd 1 (finProdFinEquiv (i, j)))))
          (mkInputCircuit (Fin.natAdd (1 + C * C) j)))
  let cramerC : Circuit (arithSignature ℂ) n (C + 1) :=
    (matVecC.comp detAdjC).comp (flatA.append (Circuit.pi GVecC))
  let numG := evalMonicYNumerator d D cramerC
  let denG := selectOutputCircuit cramerC 0
  have hGMat_eq : ∀ a b', (GMatC a b').polynomial 0 = (polyConjTranspose M * M) a b' := by
    intro a b'
    dsimp only [GMatC]
    rw [polynomial_mkSumCircuit, Matrix.mul_apply]
    refine sum_congr rfl fun m _ => ?_
    rw [polynomial_mkMulCircuit]
    dsimp only [Mconj]
    rw [polynomial_mapCircuit, polyConjTranspose_apply]
    rfl
  have hGVec_eq : ∀ a, (GVecC a).polynomial 0 = (polyConjTranspose M *ᵥ b) a := by
    intro a
    dsimp only [GVecC]
    rw [polynomial_mkSumCircuit, Matrix.mulVec, dotProduct]
    refine sum_congr rfl fun m _ => ?_
    rw [polynomial_mkMulCircuit]
    dsimp only [Mconj]
    rw [polynomial_mapCircuit, polyConjTranspose_apply]
    rfl
  let IC := arithInterpretationWith ℂ (MvPolynomial.C : ℂ → MvPolynomial (Fin n) ℂ)
  let inp : Fin (C * C + C) → MvPolynomial (Fin n) ℂ :=
    (flatA.append (Circuit.pi GVecC)).eval IC X
  let φC : MvPolynomial (Fin (C * C)) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
    aeval fun p => inp (Fin.castAdd C p)
  have hφM : φC.mapMatrix (genericMatrix ℂ C) = polyConjTranspose M * M :=
    Matrix.ext fun i j => by
      simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, genericMatrix, Matrix.of_apply, φC,
        aeval_X, inp, Circuit.eval_append, Fin.append_left, Circuit.eval_pi, flatA,
        Equiv.symm_apply_apply]
      exact hGMat_eq i j
  have hcrC0 : cramerC.polynomial 0 = (polyConjTranspose M * M).det := by
    rw [Circuit.polynomial]
    dsimp only [cramerC]
    rw [Circuit.eval_comp, Circuit.eval_comp]
    dsimp only [matVecC]
    rw [Circuit.eval_pi]
    dsimp only
    rw [Fin.cons_zero, ← Circuit.aeval_polynomial_mvPolynomial, polynomial_mkInputCircuit, aeval_X]
    change detAdjC.eval IC inp (Fin.castAdd C (Fin.castAdd (C * C) (0 : Fin 1))) = _
    simp only [detAdjC, Circuit.eval_append, Fin.append_left, Circuit.eval_comp,
      Circuit.eval_wiring]
    change cDet.eval IC (fun p => inp (Fin.castAdd C p)) 0 = _
    rw [← Circuit.aeval_polynomial_mvPolynomial, hcDet]
    change φC (genericMatrix ℂ C).det = _
    rw [AlgHom.map_det, hφM]
  have hcrCS : ∀ col : Fin C,
      cramerC.polynomial col.succ = (polyConjTranspose M * M).det * zG col := by
    intro col
    rw [Circuit.polynomial]
    dsimp only [cramerC]
    rw [Circuit.eval_comp, Circuit.eval_comp]
    dsimp only [matVecC]
    rw [Circuit.eval_pi]
    dsimp only
    rw [Fin.cons_succ, ← Circuit.aeval_polynomial_mvPolynomial, polynomial_mkSumCircuit, map_sum]
    have hsum : ∑ j : Fin C,
          aeval (detAdjC.eval IC inp)
            ((mkMulCircuit
              (mkInputCircuit (K := ℂ) (Fin.castAdd C (Fin.natAdd 1 (finProdFinEquiv (col, j)))))
              (mkInputCircuit (K := ℂ) (Fin.natAdd (1 + C * C) j))).polynomial 0) =
        ((polyConjTranspose M * M).adjugate *ᵥ (polyConjTranspose M *ᵥ b)) col := by
      rw [Matrix.mulVec, dotProduct]
      refine sum_congr rfl fun j _ => ?_
      rw [polynomial_mkMulCircuit, map_mul, polynomial_mkInputCircuit, polynomial_mkInputCircuit,
        aeval_X, aeval_X]
      congr 1
      · simp only [detAdjC, Circuit.eval_append, Fin.append_left, Fin.append_right,
          Circuit.eval_comp, Circuit.eval_wiring]
        change cAdj.eval IC (fun p => inp (Fin.castAdd C p)) (finProdFinEquiv (col, j)) = _
        rw [← Circuit.aeval_polynomial_mvPolynomial, hcAdj col j]
        have hmap := congrFun (congrFun (AlgHom.map_adjugate φC (genericMatrix ℂ C)) col) j
        simpa [hφM] using hmap
      · simp only [detAdjC, Circuit.eval_append, Fin.append_right, Circuit.eval_wiring, inp,
          Circuit.eval_pi, Function.comp_apply]
        exact hGVec_eq j
    rw [hsum, ← hMzG, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  refine ⟨numG, denG, ?_, ?_⟩
  · rw [computesPoly_ofDivPair_iff]
    have hdenMap : (denG.mapInputs Fin.castSucc).polynomial 0 =
        rename Fin.castSucc (polyConjTranspose M * M).det := by
      rw [Circuit.polynomial, Circuit.eval_mapInputs]
      have h1 := Circuit.aeval_polynomial_mvPolynomial denG (X ∘ Fin.castSucc) 0
      rw [← rename_eq_aeval (R := ℂ)] at h1
      rw [← h1]
      dsimp only [denG]
      rw [polynomial_selectOutputCircuit, hcrC0]
    refine ⟨?_, ?_⟩
    · rw [hdenMap]
      intro h0
      exact hdet_ne (rename_injective Fin.castSucc (Fin.castSucc_injective n)
        (h0.trans (map_zero _).symm))
    · rw [hdenMap]
      obtain ⟨hnumEq, _, _⟩ := evalMonicYNumerator_spec d D cramerC
      change (evalMonicYNumerator d D cramerC).polynomial 0 = _
      rw [hnumEq, hcrC0]
      simp_rw [hcrCS, map_mul]
      conv_rhs => rw [hG_expand, mul_add, Finset.mul_sum]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum, mul_assoc]
  · have hM_sz : ∀ m col, (Mcirc m col).size ≤ S_entry := by
      intro m col
      dsimp only [Mcirc]
      split_ifs with hjm
      · rw [size_selectOutputCircuit]
        have h1 := size_homogenizeCircuit_le k (powCircuit cΦ (finProdFinEquiv.symm col).1.val)
        rw [size_powCircuit] at h1
        have h2 : 1 + (finProdFinEquiv.symm col).1.val * (cΦ.size + 1) ≤ 1 + d * (cΦ.size + 1) :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ (finProdFinEquiv.symm col).1.isLt.le) 1
        have h3 := h1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h2) 1)
        omega
      · simp only [size_mkConstCircuit]; omega
    have hb_sz : ∀ m, (bcirc m).size ≤ S_entry := by
      intro m
      dsimp only [bcirc]
      rw [size_negCircuit, size_selectOutputCircuit]
      have h1 := size_homogenizeCircuit_le k (powCircuit cΦ d)
      rw [size_powCircuit] at h1
      omega
    have hGMat_sz : ∀ a b', (GMatC a b').size ≤ 1 + (k + 1) * (2 * S_entry + 2) := by
      intro a b'
      rw [show GMatC a b' = mkSumCircuit fun m : Fin (k + 1) =>
        mkMulCircuit (Mconj m a) (Mcirc m b') from rfl, size_mkSumCircuit]
      have hsum : ∑ m : Fin (k + 1), ((mkMulCircuit (Mconj m a) (Mcirc m b')).size + 1) ≤
          ∑ _m : Fin (k + 1), (2 * S_entry + 2) :=
        sum_le_sum fun m _ => by
          rw [size_mkMulCircuit]; dsimp only [Mconj]; rw [size_mapCircuit]
          have := hM_sz m a; have := hM_sz m b'; omega
      rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hsum
      omega
    have hGVec_sz : ∀ a, (GVecC a).size ≤ 1 + (k + 1) * (2 * S_entry + 2) := by
      intro a
      rw [show GVecC a = mkSumCircuit fun m : Fin (k + 1) =>
        mkMulCircuit (Mconj m a) (bcirc m) from rfl, size_mkSumCircuit]
      have hsum : ∑ m : Fin (k + 1), ((mkMulCircuit (Mconj m a) (bcirc m)).size + 1) ≤
          ∑ _m : Fin (k + 1), (2 * S_entry + 2) :=
        sum_le_sum fun m _ => by
          rw [size_mkMulCircuit]; dsimp only [Mconj]; rw [size_mapCircuit]
          have := hM_sz m a; have := hb_sz m; omega
      rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hsum
      omega
    have hmvSz : matVecC.size = C * (2 * C + 1) := by
      dsimp only [matVecC]
      rw [Circuit.size_pi, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, size_mkInputCircuit, zero_add, size_mkSumCircuit,
        size_mkMulCircuit, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      ring
    have hcrSz : cramerC.size ≤
        (C * C + C) * (1 + (k + 1) * (2 * S_entry + 2)) +
          (18 * C ^ 4 + 2 * C ^ 2 + C + 26) := by
      dsimp only [cramerC, detAdjC, flatA]
      rw [Circuit.size_comp, Circuit.size_comp, Circuit.size_append, Circuit.size_append,
        Circuit.size_comp, Circuit.size_append, Circuit.size_wiring, Circuit.size_wiring,
        Circuit.size_pi, Circuit.size_pi, hmvSz]
      have hA : ∑ p : Fin (C * C),
            (GMatC (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2).size ≤
          C * C * (1 + (k + 1) * (2 * S_entry + 2)) := by
        calc ∑ p : Fin (C * C), _
            ≤ ∑ _p : Fin (C * C), (1 + (k + 1) * (2 * S_entry + 2)) :=
              sum_le_sum fun p _ => hGMat_sz _ _
          _ = C * C * (1 + (k + 1) * (2 * S_entry + 2)) := by simp [sum_const, smul_eq_mul]
      have hB : ∑ a : Fin C, (GVecC a).size ≤ C * (1 + (k + 1) * (2 * S_entry + 2)) := by
        calc ∑ a : Fin C, _ ≤ ∑ _a : Fin C, (1 + (k + 1) * (2 * S_entry + 2)) :=
              sum_le_sum fun a _ => hGVec_sz a
          _ = C * (1 + (k + 1) * (2 * S_entry + 2)) := by simp [sum_const, smul_eq_mul]
      have hdist : (C * C + C) * (1 + (k + 1) * (2 * S_entry + 2)) =
          C * C * (1 + (k + 1) * (2 * S_entry + 2)) + C * (1 + (k + 1) * (2 * S_entry + 2)) := by
        ring
      have hmv : C * (2 * C + 1) = 2 * C ^ 2 + C := by ring
      omega
    obtain ⟨_, hnumSz, _⟩ := evalMonicYNumerator_spec d D cramerC
    change numG.size ≤ cramerC.size + d * (D + d + 5) + d + 4 at hnumSz
    rw [size_ofDivPair]
    have hdenSz : (denG.mapInputs Fin.castSucc).size = cramerC.size := by
      simp [denG, size_selectOutputCircuit]
    rw [hdenSz]
    omega

end Papers.arxiv_2403_01965

end
