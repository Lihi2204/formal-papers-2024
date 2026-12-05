module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulio Malavolta, Tomoyuki Morimae, Michael
   Walter, Takashi Yamakawa, "Exponential Quantum One-Wayness and EFI Pairs", arXiv:2404.13699,
   https://arxiv.org/abs/2404.13699. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_13699.IVOWSGCommit
import Papers.arxiv_2404_13699.IVOWSGBindAdversary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Computational Binding of the IV-OWSG Bit Commitment

This module proves computational binding of `ivCommit` (`main.tex:1432–1524`, first half of
Theorem 3 in Malavolta, Morimae, Walter, and Yamakawa, *"Exponential Quantum One-Wayness and EFI
Pairs"*, `arXiv:2404.13699`): given a `δ`-exponentially-secure IV-OWSG `G` and output length `m(λ)`
satisfying `m(λ) + c · λ ≤ δ(λ)` eventually for some `c > 0`, the canonical quantum bit commitment
`ivCommit G m t hm ht` is computationally binding.

## Main results

* `Papers.arxiv_2404_13699.ivCommit_isCompBinding`
-/

public section

namespace Papers.arxiv_2404_13699

open Matrix Cslib Cslib.Crypto Cslib.Quantum Finset Filter Turing.MultiTapeTM
open scoped BigOperators NNReal ComplexOrder

section CompBinding

/-- Per-`(k, h)` contribution `v_{k, h} ∈ Qubits z` to the binding operator applied to `τ n`
(`main.tex:1443–1446`). -/
private noncomputable abbrev bindVKH (G : IVOWSG) (m t : ℕ → ℕ)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary)
    (B : NonUniformQPTBindingAdversary (ivCommit G m t hm ht).rWires)
    (τ : ∀ n, Qubits (B.zWires n)) (n : ℕ)
    (k : Fin n → Bool) (h : Fin (m n * n + m n) → Bool) : Qubits (B.zWires n) :=
  WithLp.toLp 2 fun z' =>
    ∑ c2 : Fin (t n) → Fin (n + G.stateAnc n) → Bool,
      ∑ r2' : Fin (t n) → Fin (G.stateWires n) → Bool,
        ∑ r2 : Fin (t n) → Fin (G.stateWires n) → Bool,
          ∑ z0 : Fin (B.zWires n) → Bool,
            star (∏ j : Fin (t n), (G.stateGenPure n k).ofLp
                ((splitBitsEquiv (G.stateWires n) (n + G.stateAnc n)).symm (r2' j, c2 j))) *
              (B.unitary n).1
                (bindToKeyRZEquiv n (m n) (t n) (G.stateWires n) (B.zWires n)
                  ((h, flatAffineHash n (m n) h k, r2', k), z'))
                (bindToKeyRZEquiv n (m n) (t n) (G.stateWires n) (B.zWires n)
                  ((h, flatAffineHash n (m n) h k, r2, fun _ => false), z0)) *
              (∏ j : Fin (t n), (G.stateGenPure n k).ofLp
                ((splitBitsEquiv (G.stateWires n) (n + G.stateAnc n)).symm (r2 j, c2 j))) *
              (τ n).ofLp z0

/-- Step 1 (`main.tex:1442–1446`): decomposition of `bindingMatrix (commitPure 0) (commitPure 1) U`
applied to `τ n` as an average of `bindVKH k h` over `k ← KeyGen` and uniform `h`. -/
private lemma ivCommit_bindingVec_eq (G : IVOWSG) (m t : ℕ → ℕ)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary)
    (B : NonUniformQPTBindingAdversary (ivCommit G m t hm ht).rWires)
    (τ : ∀ n, Qubits (B.zWires n)) (n : ℕ) :
    let C := ivCommit G m t hm ht
    let hl := m n * n + m n
    Matrix.toEuclideanCLM (𝕜 := ℂ)
      (bindingMatrix (C.commitPure false n) (C.commitPure true n) (B.unitary n).1) (τ n) =
    ∑ k : Fin n → Bool, ∑ h : Fin hl → Bool,
      (((G.keyProb n k * (1 / 2 : ℝ) ^ hl : ℝ) : ℂ)) •
        bindVKH G m t hm ht B τ n k h := by
  intro C hl
  let s := G.stateWires n
  let sa := G.stateAnc n
  let b := n + sa
  let ml := m n
  let z := B.zWires n
  let rW := hl + ml + t n * s + n
  let U : (Fin (rW + z) → Bool) → (Fin (rW + z) → Bool) → ℂ := fun a c => (B.unitary n).1 a c
  let eR := ivCommitREquiv n ml (t n) s
  let eRZ := bindToKeyRZEquiv n ml (t n) s z
  ext z'
  rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, WithLp.ofLp_sum, Finset.sum_apply]
  simp_rw [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  simp only [bindingMatrix_apply]
  have hcoeff_sq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ hl *
      star ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ hl) = (((1 / 2 : ℝ) ^ hl : ℝ) : ℂ) := by
    rw [star_pow, ← mul_pow, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      ← Complex.ofReal_pow]
    congr 2
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [← (ivCommitCEquiv n (G.keyAnc n) ml (t n) sa).symm.sum_comp, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  have hterm (junk : Fin (G.keyAnc n) → Bool) :
      (∑ c2 : Fin (t n) → Fin b → Bool, ∑ z0 : Fin z → Bool,
        ∑ xR1 : Fin (C.rWires n) → Bool, ∑ xR2 : Fin (C.rWires n) → Bool,
          star ((C.commitPure true n).ofLp ((splitBitsEquiv _ _).symm
              ((ivCommitCEquiv n (G.keyAnc n) ml (t n) sa).symm ((k, junk), h, c2), xR1))) *
            U ((splitBitsEquiv _ _).symm (xR1, z')) ((splitBitsEquiv _ _).symm (xR2, z0)) *
            (C.commitPure false n).ofLp ((splitBitsEquiv _ _).symm
              ((ivCommitCEquiv n (G.keyAnc n) ml (t n) sa).symm ((k, junk), h, c2), xR2)) *
            (τ n).ofLp z0) =
      (((‖(G.keyGenPure n).ofLp ((splitBitsEquiv n (G.keyAnc n)).symm (k, junk))‖ ^ 2 : ℝ) : ℂ) *
        (((1 / 2 : ℝ) ^ hl : ℝ) : ℂ)) * (bindVKH G m t hm ht B τ n k h).ofLp z' := by
    have hnorm_sq :
        star ((G.keyGenPure n).ofLp ((splitBitsEquiv n (G.keyAnc n)).symm (k, junk))) *
          (G.keyGenPure n).ofLp ((splitBitsEquiv n (G.keyAnc n)).symm (k, junk)) =
        ((‖(G.keyGenPure n).ofLp ((splitBitsEquiv n (G.keyAnc n)).symm (k, junk))‖ ^ 2 : ℝ) :
          ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    dsimp only [bindVKH]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c2 _ => ?_
    rw [Finset.sum_comm]
    have hswapZ :
        (∑ xR1 : Fin (C.rWires n) → Bool, ∑ z0 : Fin z → Bool, ∑ xR2 : Fin (C.rWires n) → Bool,
          star ((C.commitPure true n).ofLp ((splitBitsEquiv _ _).symm
              ((ivCommitCEquiv n (G.keyAnc n) ml (t n) sa).symm ((k, junk), h, c2), xR1))) *
            U ((splitBitsEquiv _ _).symm (xR1, z')) ((splitBitsEquiv _ _).symm (xR2, z0)) *
            (C.commitPure false n).ofLp ((splitBitsEquiv _ _).symm
              ((ivCommitCEquiv n (G.keyAnc n) ml (t n) sa).symm ((k, junk), h, c2), xR2)) *
            (τ n).ofLp z0) =
        ∑ xR1 : Fin (C.rWires n) → Bool, ∑ xR2 : Fin (C.rWires n) → Bool, ∑ z0 : Fin z → Bool,
          star ((C.commitPure true n).ofLp ((splitBitsEquiv _ _).symm
              ((ivCommitCEquiv n (G.keyAnc n) ml (t n) sa).symm ((k, junk), h, c2), xR1))) *
            U ((splitBitsEquiv _ _).symm (xR1, z')) ((splitBitsEquiv _ _).symm (xR2, z0)) *
            (C.commitPure false n).ofLp ((splitBitsEquiv _ _).symm
              ((ivCommitCEquiv n (G.keyAnc n) ml (t n) sa).symm ((k, junk), h, c2), xR2)) *
            (τ n).ofLp z0 :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    have hreR :
        (∑ xR1 : Fin (C.rWires n) → Bool, ∑ xR2 : Fin (C.rWires n) → Bool, ∑ z0 : Fin z → Bool,
          star ((C.commitPure true n).ofLp ((splitBitsEquiv _ _).symm
              ((ivCommitCEquiv n (G.keyAnc n) ml (t n) sa).symm ((k, junk), h, c2), xR1))) *
            U ((splitBitsEquiv _ _).symm (xR1, z')) ((splitBitsEquiv _ _).symm (xR2, z0)) *
            (C.commitPure false n).ofLp ((splitBitsEquiv _ _).symm
              ((ivCommitCEquiv n (G.keyAnc n) ml (t n) sa).symm ((k, junk), h, c2), xR2)) *
            (τ n).ofLp z0) =
        ∑ p1, ∑ p2, ∑ z0 : Fin z → Bool,
          star ((C.commitPure true n).ofLp ((splitBitsEquiv _ _).symm
              ((ivCommitCEquiv n (G.keyAnc n) ml (t n) sa).symm ((k, junk), h, c2),
                eR.symm p1))) *
            U ((splitBitsEquiv _ _).symm (eR.symm p1, z'))
              ((splitBitsEquiv _ _).symm (eR.symm p2, z0)) *
            (C.commitPure false n).ofLp ((splitBitsEquiv _ _).symm
              ((ivCommitCEquiv n (G.keyAnc n) ml (t n) sa).symm ((k, junk), h, c2),
                eR.symm p2)) *
            (τ n).ofLp z0 := by
      rw [← eR.symm.sum_comp]
      exact Finset.sum_congr rfl fun _ _ => (eR.symm.sum_comp _).symm
    have hamp (bit : Bool) (hR : Fin hl → Bool) (y : Fin ml → Bool)
        (r2 : Fin (t n) → Fin s → Bool) (r3 : Fin n → Bool) :
        (C.commitPure bit n).ofLp
          ((splitBitsEquiv (C.cWires n) (C.rWires n)).symm
            ((ivCommitCEquiv n (G.keyAnc n) ml (t n) sa).symm ((k, junk), h, c2),
              eR.symm (hR, y, r2, r3))) =
          if hR = h ∧ y = flatAffineHash n ml h k ∧ r3 = (if bit then k else fun _ => false) then
            (G.keyGenPure n).ofLp ((splitBitsEquiv n (G.keyAnc n)).symm (k, junk)) *
              (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ hl *
              ∏ j : Fin (t n),
                (G.stateGenPure n k).ofLp ((splitBitsEquiv s b).symm (r2 j, c2 j))
          else 0 :=
      ivCommit_commitPure_apply G m t hm ht bit n k junk h c2 hR y r2 r3
    rw [hswapZ, hreR]
    conv_lhs => simp only [Fintype.sum_prod_type, hamp]
    rw [Finset.sum_eq_single h
      (fun h1 _ hh1 => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hh1])
      (fun habs => (habs (Finset.mem_univ _)).elim)]
    rw [Finset.sum_eq_single (flatAffineHash n ml h k)
      (fun y1 _ hy1 => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => by simp [hy1])
      (fun habs => (habs (Finset.mem_univ _)).elim)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r2' _ => ?_
    rw [Finset.sum_eq_single k
      (fun r31 _ hr31 => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => by simp [hr31])
      (fun habs => (habs (Finset.mem_univ _)).elim)]
    rw [Finset.sum_eq_single h
      (fun h2 _ hh2 => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hh2])
      (fun habs => (habs (Finset.mem_univ _)).elim)]
    rw [Finset.sum_eq_single (flatAffineHash n ml h k)
      (fun y2 _ hy2 => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => by simp [hy2])
      (fun habs => (habs (Finset.mem_univ _)).elim)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r2 _ => ?_
    rw [Finset.sum_eq_single (fun _ => false)
      (fun r32 _ hr32 => Finset.sum_eq_zero fun _ _ => by simp [hr32])
      (fun habs => (habs (Finset.mem_univ _)).elim)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z0 _ => ?_
    simp only [↓reduceIte, Bool.false_eq_true, and_self, star_mul']
    have hU1 : (splitBitsEquiv (C.rWires n) z).symm
          (eR.symm (h, flatAffineHash n ml h k, r2', k), z') =
        eRZ ((h, flatAffineHash n ml h k, r2', k), z') := rfl
    have hU2 : (splitBitsEquiv (C.rWires n) z).symm
          (eR.symm (h, flatAffineHash n ml h k, r2, fun _ => false), z0) =
        eRZ ((h, flatAffineHash n ml h k, r2, fun _ => false), z0) := rfl
    rw [hU1, hU2, ← hnorm_sq, ← hcoeff_sq]
    dsimp only [U]
    ring
  have hswap :
      (∑ junk : Fin (G.keyAnc n) → Bool, ∑ c2 : Fin (t n) → Fin b → Bool,
        ∑ z0 : Fin z → Bool, ∑ xR1 : Fin (C.rWires n) → Bool,
        ∑ xR2 : Fin (C.rWires n) → Bool,
          star ((C.commitPure true n).ofLp ((splitBitsEquiv _ _).symm
              ((ivCommitCEquiv n (G.keyAnc n) ml (t n) sa).symm ((k, junk), h, c2), xR1))) *
            U ((splitBitsEquiv _ _).symm (xR1, z')) ((splitBitsEquiv _ _).symm (xR2, z0)) *
            (C.commitPure false n).ofLp ((splitBitsEquiv _ _).symm
              ((ivCommitCEquiv n (G.keyAnc n) ml (t n) sa).symm ((k, junk), h, c2), xR2)) *
            (τ n).ofLp z0) =
      (((G.keyProb n k * (1 / 2 : ℝ) ^ hl : ℝ) : ℂ)) *
        (bindVKH G m t hm ht B τ n k h).ofLp z' := by
    simp_rw [hterm]
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← Complex.ofReal_sum, ← keyProb_eq_sum_junk,
      Complex.ofReal_mul]
  exact hswap

/-- Normalization of `|Φ_k^{⊗t}⟩` over `(c2, r2)` slices. -/
private lemma phi_tensor_norm_sq (G : IVOWSG) (t : ℕ → ℕ) (n : ℕ) (k : Fin n → Bool) :
    ∑ c2 : Fin (t n) → Fin (n + G.stateAnc n) → Bool,
      ∑ r2 : Fin (t n) → Fin (G.stateWires n) → Bool,
        ‖∏ j : Fin (t n), (G.stateGenPure n k).ofLp
          ((splitBitsEquiv (G.stateWires n) (n + G.stateAnc n)).symm (r2 j, c2 j))‖ ^ 2 = 1 := by
  let s := G.stateWires n
  let b := n + G.stateAnc n
  simp_rw [norm_prod, ← Finset.prod_pow]
  have hprod_sum :
      (∑ c2 : Fin (t n) → Fin b → Bool, ∑ r2 : Fin (t n) → Fin s → Bool,
        ∏ j : Fin (t n),
          ‖(G.stateGenPure n k).ofLp ((splitBitsEquiv s b).symm (r2 j, c2 j))‖ ^ 2) =
      ∑ p : (Fin (t n) → Fin b → Bool) × (Fin (t n) → Fin s → Bool),
        ∏ j : Fin (t n),
          ‖(G.stateGenPure n k).ofLp ((splitBitsEquiv s b).symm (p.2 j, p.1 j))‖ ^ 2 :=
    (Fintype.sum_prod_type fun p : (Fin (t n) → Fin b → Bool) × (Fin (t n) → Fin s → Bool) =>
      ∏ j : Fin (t n),
        ‖(G.stateGenPure n k).ofLp ((splitBitsEquiv s b).symm (p.2 j, p.1 j))‖ ^ 2).symm
  rw [hprod_sum]
  let eSB : (Fin (t n) → Fin b → Bool) × (Fin (t n) → Fin s → Bool) ≃
      (Fin (t n) → Fin (s + b) → Bool) :=
    (Equiv.arrowProdEquivProdArrow _ _ _).symm.trans
      (Equiv.piCongrRight fun _ => (Equiv.prodComm _ _).trans (splitBitsEquiv s b).symm)
  have hre :
      (∑ p : (Fin (t n) → Fin b → Bool) × (Fin (t n) → Fin s → Bool),
        ∏ j : Fin (t n),
          ‖(G.stateGenPure n k).ofLp ((splitBitsEquiv s b).symm (p.2 j, p.1 j))‖ ^ 2) =
      ∑ f : Fin (t n) → Fin (s + b) → Bool,
        ∏ j : Fin (t n), ‖(G.stateGenPure n k).ofLp (f j)‖ ^ 2 := by
    rw [← eSB.sum_comp]
    exact Finset.sum_congr rfl fun _ _ => Finset.prod_congr rfl fun _ _ => rfl
  rw [hre, ← Fintype.prod_sum (fun (_ : Fin (t n)) (x : Fin (s + b) → Bool) =>
    ‖(G.stateGenPure n k).ofLp x‖ ^ 2)]
  have h1 : ∑ x : Fin (s + b) → Bool, ‖(G.stateGenPure n k).ofLp x‖ ^ 2 = 1 := by
    have hn := G.norm_stateGenPure n k
    rw [EuclideanSpace.norm_eq] at hn
    have hsq := congrArg (· ^ 2) hn
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), one_pow] at hsq
    exact hsq
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, h1, one_pow]

/-- Steps 2–3 (`main.tex:1447–1458`): Cauchy–Schwarz projection bound and unit upper bound on
`‖bindVKH k h‖^2`. -/
private lemma bindVKH_norm_bounds (G : IVOWSG) (m t : ℕ → ℕ)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary)
    (B : NonUniformQPTBindingAdversary (ivCommit G m t hm ht).rWires)
    (τ : ∀ n, Qubits (B.zWires n)) (hτ_norm : ∀ n, ‖τ n‖ = 1)
    (n : ℕ) (k : Fin n → Bool) (h : Fin (m n * n + m n) → Bool) :
    ‖bindVKH G m t hm ht B τ n k h‖ ^ 2 ≤
      ∑ c2 : Fin (t n) → Fin (n + G.stateAnc n) → Bool,
        ∑ hR' : Fin (m n * n + m n) → Bool, ∑ y' : Fin (m n) → Bool,
          ∑ r2' : Fin (t n) → Fin (G.stateWires n) → Bool, ∑ z' : Fin (B.zWires n) → Bool,
            ‖bindToKeyAmpOut G m t hm ht B τ n k h (flatAffineHash n (m n) h k)
              c2 hR' y' r2' k z'‖ ^ 2 ∧
    ‖bindVKH G m t hm ht B τ n k h‖ ^ 2 ≤ 1 := by
  let s := G.stateWires n
  let b := n + G.stateAnc n
  let ml := m n
  let hl := ml * n + ml
  let rW := hl + ml + t n * s + n
  let z := B.zWires n
  let eRZ := bindToKeyRZEquiv n ml (t n) s z
  let ampOut := bindToKeyAmpOut G m t hm ht B τ n
  let vKH := bindVKH G m t hm ht B τ n k h
  have hproj : ‖vKH‖ ^ 2 ≤
      ∑ c2 : Fin (t n) → Fin b → Bool, ∑ hR' : Fin hl → Bool, ∑ y' : Fin ml → Bool,
        ∑ r2' : Fin (t n) → Fin s → Bool, ∑ z' : Fin z → Bool,
          ‖ampOut k h (flatAffineHash n ml h k) c2 hR' y' r2' k z'‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    have hperZ (z' : Fin z → Bool) :
        ‖vKH.ofLp z'‖ ^ 2 ≤
          ∑ c2 : Fin (t n) → Fin b → Bool, ∑ r2' : Fin (t n) → Fin s → Bool,
            ‖ampOut k h (flatAffineHash n ml h k) c2 h (flatAffineHash n ml h k) r2' k z'‖ ^ 2 := by
      let φ : (Fin (t n) → Fin b → Bool) × (Fin (t n) → Fin s → Bool) → ℂ := fun p =>
        ∏ j : Fin (t n), (G.stateGenPure n k).ofLp ((splitBitsEquiv s b).symm (p.2 j, p.1 j))
      let a : (Fin (t n) → Fin b → Bool) × (Fin (t n) → Fin s → Bool) → ℂ := fun p =>
        ampOut k h (flatAffineHash n ml h k) p.1 h (flatAffineHash n ml h k) p.2 k z'
      have hv_eq : vKH.ofLp z' = ∑ p, star (φ p) * a p := by
        dsimp only [vKH, bindVKH, φ, a, ampOut]
        simp_rw [bindToKeyAmpOut_eq]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun c2 _ => Finset.sum_congr rfl fun r2' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r2 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z0 _ => by ring
      rw [hv_eq]
      have htri : ‖∑ p, star (φ p) * a p‖ ≤ ∑ p, ‖φ p‖ * ‖a p‖ :=
        (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun p _ => by rw [norm_mul, norm_star])
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p => ‖φ p‖) (fun p => ‖a p‖)
      calc ‖∑ p, star (φ p) * a p‖ ^ 2
          ≤ (∑ p, ‖φ p‖ * ‖a p‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
        _ ≤ (∑ p, ‖φ p‖ ^ 2) * (∑ p, ‖a p‖ ^ 2) := hcs
        _ = ∑ c2, ∑ r2', ‖ampOut k h (flatAffineHash n ml h k) c2 h
              (flatAffineHash n ml h k) r2' k z'‖ ^ 2 := by
            rw [Fintype.sum_prod_type, phi_tensor_norm_sq G t n k, one_mul, Fintype.sum_prod_type]
    calc ∑ z' : Fin z → Bool, ‖vKH.ofLp z'‖ ^ 2
        ≤ ∑ z' : Fin z → Bool, ∑ c2 : Fin (t n) → Fin b → Bool,
            ∑ r2' : Fin (t n) → Fin s → Bool,
              ‖ampOut k h (flatAffineHash n ml h k) c2 h (flatAffineHash n ml h k) r2' k z'‖ ^ 2 :=
          Finset.sum_le_sum fun z' _ => hperZ z'
      _ ≤ ∑ z' : Fin z → Bool, ∑ c2 : Fin (t n) → Fin b → Bool,
            ∑ hR' : Fin hl → Bool, ∑ y' : Fin ml → Bool, ∑ r2' : Fin (t n) → Fin s → Bool,
              ‖ampOut k h (flatAffineHash n ml h k) c2 hR' y' r2' k z'‖ ^ 2 := by
          refine Finset.sum_le_sum fun z' _ => Finset.sum_le_sum fun c2 _ => ?_
          have h1 := Finset.single_le_sum
            (f := fun hR' : Fin hl → Bool => ∑ y' : Fin ml → Bool,
              ∑ r2' : Fin (t n) → Fin s → Bool,
                ‖ampOut k h (flatAffineHash n ml h k) c2 hR' y' r2' k z'‖ ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (Finset.mem_univ h)
          have h2 := Finset.single_le_sum
            (f := fun y' : Fin ml → Bool => ∑ r2' : Fin (t n) → Fin s → Bool,
              ‖ampOut k h (flatAffineHash n ml h k) c2 h y' r2' k z'‖ ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (Finset.mem_univ (flatAffineHash n ml h k))
          exact h2.trans h1
      _ = ∑ c2, ∑ hR', ∑ y', ∑ r2', ∑ z',
            ‖ampOut k h (flatAffineHash n ml h k) c2 hR' y' r2' k z'‖ ^ 2 := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c2 _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun hR' _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y' _ => ?_
          rw [Finset.sum_comm]
  refine ⟨hproj, ?_⟩
  have htot (y : Fin ml → Bool) :
      ∑ c2 : Fin (t n) → Fin b → Bool, ∑ hR' : Fin hl → Bool, ∑ y' : Fin ml → Bool,
        ∑ r2' : Fin (t n) → Fin s → Bool, ∑ r3' : Fin n → Bool, ∑ z' : Fin z → Bool,
          ‖ampOut k h y c2 hR' y' r2' r3' z'‖ ^ 2 = 1 := by
    have hperC2 (c2 : Fin (t n) → Fin b → Bool) :
        ∑ hR' : Fin hl → Bool, ∑ y' : Fin ml → Bool, ∑ r2' : Fin (t n) → Fin s → Bool,
          ∑ r3' : Fin n → Bool, ∑ z' : Fin z → Bool, ‖ampOut k h y c2 hR' y' r2' r3' z'‖ ^ 2 =
        ∑ r2 : Fin (t n) → Fin s → Bool,
          ‖∏ j : Fin (t n),
            (G.stateGenPure n k).ofLp ((splitBitsEquiv s b).symm (r2 j, c2 j))‖ ^ 2 := by
      let inVec : Qubits (rW + z) :=
        WithLp.toLp 2 fun x =>
          let p := eRZ.symm x
          if p.1.1 = h ∧ p.1.2.1 = y ∧ p.1.2.2.2 = (fun _ => false) then
            (∏ j : Fin (t n),
              (G.stateGenPure n k).ofLp ((splitBitsEquiv s b).symm (p.1.2.2.1 j, c2 j))) *
              (τ n).ofLp p.2
          else 0
      have hout_eq (hR' : Fin hl → Bool) (y' : Fin ml → Bool) (r2' : Fin (t n) → Fin s → Bool)
          (r3' : Fin n → Bool) (z' : Fin z → Bool) :
          (unitaryEquiv (B.unitary n) inVec).ofLp (eRZ ((hR', y', r2', r3'), z')) =
            ampOut k h y c2 hR' y' r2' r3' z' := by
        rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct, ← eRZ.sum_comp, Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        dsimp only [inVec, ampOut]
        rw [bindToKeyAmpOut_eq]
        simp only [Equiv.symm_apply_apply]
        rw [Finset.sum_eq_single h
          (fun h0 _ hh0 => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hh0])
          (fun habs => (habs (Finset.mem_univ _)).elim)]
        rw [Finset.sum_eq_single y
          (fun y0 _ hy0 => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => by simp [hy0])
          (fun habs => (habs (Finset.mem_univ _)).elim)]
        refine Finset.sum_congr rfl fun r2 _ => ?_
        rw [Finset.sum_eq_single (fun _ => false)
          (fun r30 _ hr30 => Finset.sum_eq_zero fun _ _ => by simp [hr30])
          (fun habs => (habs (Finset.mem_univ _)).elim)]
        refine Finset.sum_congr rfl fun z0 _ => by rw [ite_eq_left ⟨rfl, rfl, rfl⟩, mul_assoc]
      have hnorm_eq : ‖unitaryEquiv (B.unitary n) inVec‖ ^ 2 = ‖inVec‖ ^ 2 := by
        rw [LinearIsometryEquiv.norm_map]
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        at hnorm_eq
      rw [← eRZ.sum_comp] at hnorm_eq
      simp_rw [Fintype.sum_prod_type] at hnorm_eq
      have hL_eq : (∑ hR', ∑ y', ∑ r2', ∑ r3', ∑ z', ‖ampOut k h y c2 hR' y' r2' r3' z'‖ ^ 2) =
          ∑ hR', ∑ y', ∑ r2', ∑ r3', ∑ z',
            ‖(unitaryEquiv (B.unitary n) inVec).ofLp (eRZ ((hR', y', r2', r3'), z'))‖ ^ 2 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => by rw [hout_eq]
      have hR_eq : (∑ x : Fin (rW + z) → Bool, ‖inVec.ofLp x‖ ^ 2) =
          ∑ r2 : Fin (t n) → Fin s → Bool,
            ‖∏ j : Fin (t n),
              (G.stateGenPure n k).ofLp ((splitBitsEquiv s b).symm (r2 j, c2 j))‖ ^ 2 := by
        rw [← eRZ.sum_comp]
        simp_rw [Fintype.sum_prod_type, inVec, Equiv.symm_apply_apply]
        rw [Finset.sum_eq_single h
          (fun h0 _ hh0 => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hh0])
          (fun habs => (habs (Finset.mem_univ _)).elim)]
        rw [Finset.sum_eq_single y
          (fun y0 _ hy0 => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => by simp [hy0])
          (fun habs => (habs (Finset.mem_univ _)).elim)]
        refine Finset.sum_congr rfl fun r2 _ => ?_
        rw [Finset.sum_eq_single (fun _ => false)
          (fun r30 _ hr30 => Finset.sum_eq_zero fun _ _ => by simp [hr30])
          (fun habs => (habs (Finset.mem_univ _)).elim)]
        simp only [↓reduceIte, and_self, norm_mul, mul_pow, ← Finset.mul_sum]
        have hτ1 : ∑ z0 : Fin z → Bool, ‖(τ n).ofLp z0‖ ^ 2 = 1 := by
          have h1 := hτ_norm n
          rw [EuclideanSpace.norm_eq] at h1
          have hsq := congrArg (· ^ 2) h1
          rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), one_pow] at hsq
          exact hsq
        rw [hτ1, mul_one]
      rw [hL_eq, hnorm_eq, hR_eq]
    simp_rw [hperC2]
    exact phi_tensor_norm_sq G t n k
  calc ‖vKH‖ ^ 2
      ≤ ∑ c2, ∑ hR', ∑ y', ∑ r2', ∑ z',
          ‖ampOut k h (flatAffineHash n ml h k) c2 hR' y' r2' k z'‖ ^ 2 := hproj
    _ ≤ ∑ c2, ∑ hR', ∑ y', ∑ r2', ∑ r3', ∑ z',
          ‖ampOut k h (flatAffineHash n ml h k) c2 hR' y' r2' r3' z'‖ ^ 2 := by
        refine Finset.sum_le_sum fun c2 _ => Finset.sum_le_sum fun hR' _ =>
          Finset.sum_le_sum fun y' _ => Finset.sum_le_sum fun r2' _ => ?_
        exact Finset.single_le_sum
          (f := fun r3' : Fin n → Bool => ∑ z' : Fin z → Bool,
            ‖ampOut k h (flatAffineHash n ml h k) c2 hR' y' r2' r3' z'‖ ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ k)
    _ = 1 := htot (flatAffineHash n ml h k)

/-- Computational binding (`main.tex:1432–1524`): if `G` is `δ`-exponentially secure and
`m(λ) + c · λ ≤ δ(λ)` eventually for some `c > 0`, then `ivCommit G m t hm ht` is computationally
binding. -/
theorem ivCommit_isCompBinding (G : IVOWSG) {δ : ℕ → ℝ} (hExp : G.ExpSecure δ)
    (m t : ℕ → ℕ) (hm : ComputableInPolyTime m encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary)
    {c : ℝ} (hc : 0 < c) (hgap : ∀ᶠ (n : ℕ) in atTop, (m n : ℝ) + c * (n : ℝ) ≤ δ n) :
    (ivCommit G m t hm ht).IsCompBinding := by
  let C := ivCommit G m t hm ht
  intro B
  let M (n : ℕ) := bindingMatrix (C.commitPure false n) (C.commitPure true n) (B.unitary n).1
  let τ (n : ℕ) : Qubits (B.zWires n) := (exists_unit_vec_ge_half_opNorm (M n)).choose
  have hτ_norm (n : ℕ) : ‖τ n‖ = 1 := (exists_unit_vec_ge_half_opNorm (M n)).choose_spec.1
  have hτ_ge (n : ℕ) :
      (1 / 2 : ℝ) * bindingNorm (C.commitPure false n) (C.commitPure true n) (B.unitary n).1 ≤
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (M n) (τ n)‖ := by
    rw [bindingNorm_eq]
    exact (exists_unit_vec_ge_half_opNorm (M n)).choose_spec.2
  let A := bindToKeyAdversary G m t hm ht B τ hτ_norm
  have hA_exp := hExp t ht.polynomiallyBounded A
  obtain ⟨ε_corr, hε_corr_neg, hcorr⟩ := G.correctness
  let ratio : ℝ≥0 := ⟨(2 : ℝ) ^ (-c), (Real.rpow_pos_of_pos (by norm_num) _).le⟩
  have hratio_lt : ratio < 1 := by
    change (2 : ℝ) ^ (-c) < 1
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let ε_sq : ℕ → ℝ≥0 := fun n => 4 * ratio ^ n + 4 * ε_corr n
  have hε_sq_neg : Negligible ε_sq :=
    ((negligible_geometric hratio_lt).polynomiallyBounded_mul (PolynomiallyBounded.const 4)).add_fun
      (hε_corr_neg.polynomiallyBounded_mul (PolynomiallyBounded.const 4))
  let ε : ℕ → ℝ≥0 := fun n => Real.toNNReal (Real.sqrt (ε_sq n : ℝ))
  refine ⟨ε, negligible_sqrt hε_sq_neg, ?_⟩
  filter_upwards [hA_exp, hcorr, hgap] with n hwin hn_corr hgap_n
  let ml := m n
  let hl := ml * n + ml
  let vKH := bindVKH G m t hm ht B τ n
  let ampOut := bindToKeyAmpOut G m t hm ht B τ n
  have hM_eq := ivCommit_bindingVec_eq G m t hm ht B τ n
  -- Jensen inequality (`main.tex:1447–1454`)
  have hjensen :
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (M n) (τ n)‖ ^ 2 ≤
        ∑ k : Fin n → Bool, ∑ h : Fin hl → Bool,
          G.keyProb n k * (1 / 2 : ℝ) ^ hl * ‖vKH k h‖ ^ 2 := by
    let wKH (p : (Fin n → Bool) × (Fin hl → Bool)) : ℝ := G.keyProb n p.1 * (1 / 2 : ℝ) ^ hl
    have hw_nn (p : (Fin n → Bool) × (Fin hl → Bool)) : 0 ≤ wKH p :=
      mul_nonneg (G.keyProb_nonneg n p.1) (by positivity)
    have hw_sum : ∑ p : (Fin n → Bool) × (Fin hl → Bool), wKH p = 1 := by
      rw [Fintype.sum_prod_type]
      simp_rw [wKH, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
      have h1 : (2 : ℝ) ^ hl * (1 / 2 : ℝ) ^ hl = 1 := by rw [← mul_pow]; norm_num
      simp_rw [h1, mul_one]
      exact G.sum_keyProb n
    have htri : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (M n) (τ n)‖ ≤
        ∑ p : (Fin n → Bool) × (Fin hl → Bool), wKH p * ‖vKH p.1 p.2‖ := by
      have hsum_eq :
          (∑ k : Fin n → Bool, ∑ h : Fin hl → Bool,
            (((G.keyProb n k * (1 / 2 : ℝ) ^ hl : ℝ) : ℂ)) • vKH k h) =
          ∑ p : (Fin n → Bool) × (Fin hl → Bool), ((wKH p : ℝ) : ℂ) • vKH p.1 p.2 :=
        (Fintype.sum_prod_type
          (fun p : (Fin n → Bool) × (Fin hl → Bool) => ((wKH p : ℝ) : ℂ) • vKH p.1 p.2)).symm
      rw [hM_eq, hsum_eq]
      calc ‖∑ p : (Fin n → Bool) × (Fin hl → Bool), ((wKH p : ℝ) : ℂ) • vKH p.1 p.2‖
          ≤ ∑ p : (Fin n → Bool) × (Fin hl → Bool), ‖((wKH p : ℝ) : ℂ) • vKH p.1 p.2‖ :=
            norm_sum_le _ _
        _ = ∑ p : (Fin n → Bool) × (Fin hl → Bool), wKH p * ‖vKH p.1 p.2‖ :=
            Finset.sum_congr rfl fun p _ => by
              rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw_nn p)]
    have hcs : (∑ p : (Fin n → Bool) × (Fin hl → Bool), wKH p * ‖vKH p.1 p.2‖) ^ 2 ≤
        (∑ p : (Fin n → Bool) × (Fin hl → Bool), wKH p) *
          (∑ p : (Fin n → Bool) × (Fin hl → Bool), wKH p * ‖vKH p.1 p.2‖ ^ 2) := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun p : (Fin n → Bool) × (Fin hl → Bool) => Real.sqrt (wKH p))
        (fun p : (Fin n → Bool) × (Fin hl → Bool) => Real.sqrt (wKH p) * ‖vKH p.1 p.2‖)
      have hL : (∑ p, Real.sqrt (wKH p) * (Real.sqrt (wKH p) * ‖vKH p.1 p.2‖)) =
          ∑ p, wKH p * ‖vKH p.1 p.2‖ :=
        Finset.sum_congr rfl fun p _ => by rw [← mul_assoc, Real.mul_self_sqrt (hw_nn p)]
      have hR1 : (∑ p, Real.sqrt (wKH p) ^ 2) = ∑ p, wKH p :=
        Finset.sum_congr rfl fun p _ => Real.sq_sqrt (hw_nn p)
      have hR2 : (∑ p, (Real.sqrt (wKH p) * ‖vKH p.1 p.2‖) ^ 2) =
          ∑ p, wKH p * ‖vKH p.1 p.2‖ ^ 2 :=
        Finset.sum_congr rfl fun p _ => by rw [mul_pow, Real.sq_sqrt (hw_nn p)]
      rwa [hL, hR1, hR2] at h1
    calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (M n) (τ n)‖ ^ 2
        ≤ (∑ p, wKH p * ‖vKH p.1 p.2‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ (∑ p, wKH p) * (∑ p, wKH p * ‖vKH p.1 p.2‖ ^ 2) := hcs
      _ = ∑ k, ∑ h, G.keyProb n k * (1 / 2 : ℝ) ^ hl * ‖vKH k h‖ ^ 2 := by
          rw [hw_sum, one_mul, Fintype.sum_prod_type]
  -- Combine projection bound, correctness, and `bindToKeyAdversary_outputProb`
  have hM_sq_le : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (M n) (τ n)‖ ^ 2 ≤
      (2 : ℝ) ^ ml * G.winProb t A n + (ε_corr n : ℝ) := by
    have hsplit_kh (k : Fin n → Bool) (h : Fin hl → Bool) :
        ‖vKH k h‖ ^ 2 ≤
          G.verProb n k k *
            (∑ c2, ∑ hR', ∑ y', ∑ r2', ∑ z',
              ‖ampOut k h (flatAffineHash n ml h k) c2 hR' y' r2' k z'‖ ^ 2) +
          (1 - G.verProb n k k) := by
      obtain ⟨hvp, hv1⟩ := bindVKH_norm_bounds G m t hm ht B τ hτ_norm n k h
      have h0 := G.verProb_nonneg n k k
      have h1 := G.verProb_le_one n k k
      nlinarith
    have hsum_h : (∑ _h : Fin hl → Bool, (1 / 2 : ℝ) ^ hl) = 1 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
      rw [← mul_pow]; norm_num
    have hterm2 :
        (∑ k : Fin n → Bool, ∑ _h : Fin hl → Bool,
          G.keyProb n k * (1 / 2 : ℝ) ^ hl * (1 - G.verProb n k k)) ≤ (ε_corr n : ℝ) := by
      have heq :
          (∑ k : Fin n → Bool, ∑ _h : Fin hl → Bool,
            G.keyProb n k * (1 / 2 : ℝ) ^ hl * (1 - G.verProb n k k)) =
          1 - ∑ k : Fin n → Bool, G.keyProb n k * G.verProb n k k := by
        calc _ = ∑ k : Fin n → Bool, G.keyProb n k * (1 - G.verProb n k k) *
                (∑ _h : Fin hl → Bool, (1 / 2 : ℝ) ^ hl) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ => by ring
          _ = ∑ k : Fin n → Bool, G.keyProb n k * (1 - G.verProb n k k) := by
              simp_rw [hsum_h, mul_one]
          _ = 1 - ∑ k : Fin n → Bool, G.keyProb n k * G.verProb n k k := by
              simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, G.sum_keyProb]
      rw [heq]
      have hcorr_eq : ∑ k : Fin n → Bool, G.keyProb n k * G.verProb n k k =
          ∑ k : Fin n → Bool, G.toStateGeneratorCore.keyProb n k *
            (G.ver n k).densityProb (G.toStateGeneratorCore.state n k) true :=
        Finset.sum_congr rfl fun k _ => by rw [IVOWSG.verProb_eq]
      linarith
    have hterm1 :
        (∑ k : Fin n → Bool, ∑ h : Fin hl → Bool,
          G.keyProb n k * (1 / 2 : ℝ) ^ hl *
            (G.verProb n k k *
              ∑ c2, ∑ hR', ∑ y', ∑ r2', ∑ z',
                ‖ampOut k h (flatAffineHash n ml h k) c2 hR' y' r2' k z'‖ ^ 2)) ≤
        (2 : ℝ) ^ ml * G.winProb t A n := by
      have hpow_ml : (1 / 2 : ℝ) ^ hl = (2 : ℝ) ^ ml * (1 / 2 : ℝ) ^ (hl + ml) := by
        rw [pow_add (1 / 2 : ℝ) hl ml, ← mul_assoc, mul_comm ((2 : ℝ) ^ ml), mul_assoc,
          ← mul_pow]
        norm_num
      rw [IVOWSG.winProb_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have hsingle_k :
          A.outputProb n (G.tensorState t n k) k * G.verProb n k k ≤
            ∑ k' : Fin n → Bool, A.outputProb n (G.tensorState t n k) k' * G.verProb n k' k :=
        Finset.single_le_sum
          (f := fun k' => A.outputProb n (G.tensorState t n k) k' * G.verProb n k' k)
          (fun k' _ => mul_nonneg (A.outputProb_nonneg n
            (G.isDensityMatrix_tensorState t n k).posSemidef k') (G.verProb_nonneg n k' k))
          (Finset.mem_univ k)
      have hsum_y :
          (∑ h : Fin hl → Bool,
            ∑ c2, ∑ hR', ∑ y', ∑ r2', ∑ z',
              ‖ampOut k h (flatAffineHash n ml h k) c2 hR' y' r2' k z'‖ ^ 2) ≤
          ∑ h : Fin hl → Bool, ∑ y : Fin ml → Bool,
            ∑ c2, ∑ hR', ∑ y', ∑ r2', ∑ z', ‖ampOut k h y c2 hR' y' r2' k z'‖ ^ 2 :=
        Finset.sum_le_sum fun h _ =>
          Finset.single_le_sum
            (f := fun y : Fin ml → Bool =>
              ∑ c2, ∑ hR', ∑ y', ∑ r2', ∑ z', ‖ampOut k h y c2 hR' y' r2' k z'‖ ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
              Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
                Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (Finset.mem_univ (flatAffineHash n ml h k))
      calc ∑ h : Fin hl → Bool,
              G.keyProb n k * (1 / 2 : ℝ) ^ hl *
                (G.verProb n k k *
                  ∑ c2, ∑ hR', ∑ y', ∑ r2', ∑ z',
                    ‖ampOut k h (flatAffineHash n ml h k) c2 hR' y' r2' k z'‖ ^ 2)
          = (2 : ℝ) ^ ml * G.keyProb n k * G.verProb n k k *
              ((1 / 2 : ℝ) ^ (hl + ml) *
                ∑ h : Fin hl → Bool, ∑ c2, ∑ hR', ∑ y', ∑ r2', ∑ z',
                  ‖ampOut k h (flatAffineHash n ml h k) c2 hR' y' r2' k z'‖ ^ 2) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun h _ => ?_
            rw [hpow_ml]; ring
        _ ≤ (2 : ℝ) ^ ml * G.keyProb n k * G.verProb n k k *
              A.outputProb n (G.tensorState t n k) k := by
            rw [bindToKeyAdversary_outputProb G m t hm ht B τ hτ_norm n k k]
            have hfac_nn : 0 ≤ (2 : ℝ) ^ ml * G.keyProb n k * G.verProb n k k :=
              mul_nonneg (mul_nonneg (by positivity) (G.keyProb_nonneg n k))
                (G.verProb_nonneg n k k)
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsum_y (by positivity)) hfac_nn
        _ = (2 : ℝ) ^ ml * (G.keyProb n k *
              (A.outputProb n (G.tensorState t n k) k * G.verProb n k k)) := by ring
        _ ≤ (2 : ℝ) ^ ml * (G.keyProb n k *
              ∑ k' : Fin n → Bool, A.outputProb n (G.tensorState t n k) k' * G.verProb n k' k) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsingle_k (G.keyProb_nonneg n k)) (by positivity)
    calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (M n) (τ n)‖ ^ 2
        ≤ ∑ k, ∑ h, G.keyProb n k * (1 / 2 : ℝ) ^ hl * ‖vKH k h‖ ^ 2 := hjensen
      _ ≤ ∑ k, ∑ h, G.keyProb n k * (1 / 2 : ℝ) ^ hl *
            (G.verProb n k k *
              (∑ c2, ∑ hR', ∑ y', ∑ r2', ∑ z',
                ‖ampOut k h (flatAffineHash n ml h k) c2 hR' y' r2' k z'‖ ^ 2) +
              (1 - G.verProb n k k)) :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun h _ =>
            mul_le_mul_of_nonneg_left (hsplit_kh k h)
              (mul_nonneg (G.keyProb_nonneg n k) (by positivity))
      _ = (∑ k, ∑ h, G.keyProb n k * (1 / 2 : ℝ) ^ hl *
            (G.verProb n k k *
              ∑ c2, ∑ hR', ∑ y', ∑ r2', ∑ z',
                ‖ampOut k h (flatAffineHash n ml h k) c2 hR' y' r2' k z'‖ ^ 2)) +
          (∑ k, ∑ h, G.keyProb n k * (1 / 2 : ℝ) ^ hl * (1 - G.verProb n k k)) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          rfl
      _ ≤ (2 : ℝ) ^ ml * G.winProb t A n + (ε_corr n : ℝ) := add_le_add hterm1 hterm2
  -- Conclude `bindingNorm ≤ √(4 * ratio^n + 4 * ε_corr n)`
  have hwin_bound : (2 : ℝ) ^ ml * G.winProb t A n ≤ (ratio ^ n : ℝ≥0) := by
    calc (2 : ℝ) ^ ml * G.winProb t A n
        ≤ (2 : ℝ) ^ ml * (2 : ℝ) ^ (-δ n) :=
          mul_le_mul_of_nonneg_left hwin (by positivity)
      _ = (2 : ℝ) ^ ((ml : ℝ) - δ n) := by
          rw [← Real.rpow_natCast (2 : ℝ) ml, ← Real.rpow_add (by norm_num), sub_eq_add_neg]
      _ ≤ (2 : ℝ) ^ (-c * (n : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp only [ml]; linarith)
      _ = (ratio ^ n : ℝ≥0) := by
          change (2 : ℝ) ^ (-c * (n : ℝ)) = ((2 : ℝ) ^ (-c)) ^ n
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (-c)) n, ← Real.rpow_mul (by norm_num)]
  have hbn_nn : 0 ≤ bindingNorm (C.commitPure false n) (C.commitPure true n) (B.unitary n).1 :=
    bindingNorm_nonneg _ _ _
  have hbn_sq :
      (bindingNorm (C.commitPure false n) (C.commitPure true n) (B.unitary n).1) ^ 2 ≤
        (ε_sq n : ℝ) := by
    have h1 := pow_le_pow_left₀ (by positivity) (hτ_ge n) 2
    have hε_cast : (ε_sq n : ℝ) = 4 * (ratio ^ n : ℝ≥0) + 4 * (ε_corr n : ℝ) := by
      dsimp only [ε_sq]; push_cast; ring
    rw [hε_cast]
    nlinarith [hM_sq_le, hwin_bound]
  change bindingNorm (C.commitPure false n) (C.commitPure true n) (B.unitary n).1 ≤
    (Real.toNNReal (Real.sqrt (ε_sq n : ℝ)) : ℝ)
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  exact (Real.le_sqrt hbn_nn (NNReal.coe_nonneg _)).mpr hbn_sq

end CompBinding

end Papers.arxiv_2404_13699
