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
public import CslibFrontier.Computability.Circuit.Arithmetic.VP
public import CslibFrontier.Computability.Circuit.Pi
public import CslibFrontier.Foundations.Data.MvPolynomial.LastVariable
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Papers.arxiv_2403_01965.AlgebraPrelims
public import Papers.arxiv_2403_01965.BaseFieldCircuit
public import Papers.arxiv_2403_01965.Defs
public import Papers.arxiv_2403_01965.NewtonIteration
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Computing Minimal Polynomials of Approximate Roots (`arXiv:2403.01965`, Sections 3.1 & B.4)

This module formalizes the rational-base form of **Lemma 3.1 / Appendix B.4**
(`lem:approx-root-minpoly`, L264 & L695–720) used by Algorithm 1 (the verbatim complex-field
form over `ℂ` is proved in `Papers.arxiv_2403_01965.MinPolyComplex`):

- Helper arithmetic circuit builders (`selectOutputCircuit`, `powCircuit`, `negCircuit`,
  `gramMatCircuit`, `transVecCircuit`, `evalMonicYNumerator`).
- The homogenization-by-`T` ring homomorphism `scaleT`, full column rank theorem
  `eq_zero_of_scaleT_vanishes_lt_degY`, and denominator-clearing rank lemma
  `rank_eq_cols_of_poly_ker_eq_zero`.
- **Rational-base construction (`minPolyCircuitPairRat`, `minPolyCircuitPairRat_size_bit`,
  `minPolyCircuitPairRat_correct`)**: given a division-free circuit `cΦ` over an algebraic number
  field `ℚ[u] / ⟨A(u)⟩` computing an approximate root `Φ_k` of an irreducible rational polynomial
  `G(x, y) ∈ ℚ[x, y]` (monic in `y` of `y`-degree `d ≥ 1` and `x`-degree `≤ D`, with
  `G(x, Φ_k) ∈ ⟨x⟩^{k+1}` and `2 * d * D ≤ k`), expands `Hom_ℓ(Φ_k^i)` in the `ℚ`-power basis
  `1, u, …, u^{r-1}`, proves full column rank of the resulting `((k + 1) * r) × (d * (D + 1))`
  matrix `M̃` over `ℚ(x)` via `scaleT`, Gauss's lemma, and the resultant, and solves
  `(M̃ᵀ M̃) z = M̃ᵀ b̃` using `cramerSystemCircuit`. The output `ofDivPair numG (denG.mapInputs ..)`
  is a division circuit over `ℚ` whose denominator depends only on `x` (never on `y`), with
  explicit polynomial size and bit-complexity bounds independent of `G`.
-/

public section

namespace Papers.arxiv_2403_01965

open Cslib.Circuits Cslib.Circuits.Arithmetic Finset Matrix MvPolynomial

universe u

/-! ### Helper arithmetic circuits -/

/-- Select a single output wire `j` from a multi-output circuit without changing its program. -/
def selectOutputCircuit {σ : Signature} {n m : ℕ} (c : Circuit σ n m) (j : Fin m) :
    Circuit σ n 1 where
  size := c.size
  program := c.program
  outputs := fun _ => c.outputs j

theorem polynomial_selectOutputCircuit {K : Type u} [CommSemiring K] {n m : ℕ}
    (c : Circuit (arithSignature K) n m) (j : Fin m) :
    (selectOutputCircuit c j).polynomial 0 = c.polynomial j := by rfl

theorem size_selectOutputCircuit {σ : Signature} {n m : ℕ} (c : Circuit σ n m) (j : Fin m) :
    (selectOutputCircuit c j).size = c.size := by rfl

theorem bit_selectOutputCircuit {K : Type u} (bit : K → ℕ) {n m : ℕ}
    (c : Circuit (arithSignature K) n m) (j : Fin m) :
    arithCircuitBitComplexity bit (selectOutputCircuit c j) =
      arithCircuitBitComplexity bit c := by rfl

/-- Repeated multiplication circuit computing `c ^ e`. -/
def powCircuit {K : Type u} [One K] {n : ℕ} (c : Circuit (arithSignature K) n 1) :
    ℕ → Circuit (arithSignature K) n 1
  | 0 => mkConstCircuit n 1
  | e + 1 => mkMulCircuit (powCircuit c e) c

theorem polynomial_powCircuit {K : Type u} [CommSemiring K] {n : ℕ}
    (c : Circuit (arithSignature K) n 1) (e : ℕ) :
    (powCircuit c e).polynomial 0 = c.polynomial 0 ^ e := by
  induction e with
  | zero => simp [powCircuit, polynomial_mkConstCircuit]
  | succ e ih => rw [powCircuit, polynomial_mkMulCircuit, ih, pow_succ]

theorem size_powCircuit {K : Type u} [One K] {n : ℕ} (c : Circuit (arithSignature K) n 1) (e : ℕ) :
    (powCircuit c e).size = 1 + e * (c.size + 1) := by
  induction e with
  | zero => simp [powCircuit]
  | succ e ih => rw [powCircuit, size_mkMulCircuit, ih]; ring

theorem bit_powCircuit {K : Type u} [One K] (bit : K → ℕ) {n : ℕ}
    (c : Circuit (arithSignature K) n 1) (e : ℕ) :
    arithCircuitBitComplexity bit (powCircuit c e) =
      (bit 1 + 1) + e * (arithCircuitBitComplexity bit c + 1) := by
  induction e with
  | zero => simp [powCircuit, bit_mkConstCircuit]
  | succ e ih => rw [powCircuit, bit_mkMulCircuit, ih]; ring

/-- Negation circuit computing `-c` via multiplication by `-1`. -/
def negCircuit {K : Type u} [Neg K] [One K] {n : ℕ} (c : Circuit (arithSignature K) n 1) :
    Circuit (arithSignature K) n 1 :=
  mkMulCircuit (mkConstCircuit n (-1)) c

theorem polynomial_negCircuit {K : Type u} [CommRing K] {n : ℕ}
    (c : Circuit (arithSignature K) n 1) :
    (negCircuit c).polynomial 0 = -(c.polynomial 0) := by
  rw [negCircuit, polynomial_mkMulCircuit, polynomial_mkConstCircuit, map_neg, map_one, neg_one_mul]

theorem size_negCircuit {K : Type u} [Neg K] [One K] {n : ℕ}
    (c : Circuit (arithSignature K) n 1) : (negCircuit c).size = c.size + 2 := by
  rw [negCircuit, size_mkMulCircuit, size_mkConstCircuit]; omega

theorem bit_negCircuit {K : Type u} [Neg K] [One K] (bit : K → ℕ) {n : ℕ}
    (c : Circuit (arithSignature K) n 1) :
    arithCircuitBitComplexity bit (negCircuit c) =
      (bit (-1) + 1) + arithCircuitBitComplexity bit c + 1 := by
  rw [negCircuit, bit_mkMulCircuit, bit_mkConstCircuit]

/-- Entry `(a, b)` of `Mᵀ * M` computed from single-output circuits for `M`. -/
def gramMatCircuit {K : Type u} [Zero K] {n R C : ℕ}
    (M : Fin R → Fin C → Circuit (arithSignature K) n 1) (a b : Fin C) :
    Circuit (arithSignature K) n 1 :=
  mkSumCircuit fun r : Fin R => mkMulCircuit (M r a) (M r b)

/-- Entry `a` of `Mᵀ *ᵥ b` computed from single-output circuits for `M` and `b`. -/
def transVecCircuit {K : Type u} [Zero K] {n R C : ℕ}
    (M : Fin R → Fin C → Circuit (arithSignature K) n 1)
    (b : Fin R → Circuit (arithSignature K) n 1) (a : Fin C) :
    Circuit (arithSignature K) n 1 :=
  mkSumCircuit fun r : Fin R => mkMulCircuit (M r a) (b r)

theorem polynomial_gramMatCircuit {K : Type u} [CommSemiring K] {n R C : ℕ}
    (M : Fin R → Fin C → Circuit (arithSignature K) n 1) (a b : Fin C) :
    (gramMatCircuit M a b).polynomial 0 =
      ((Matrix.of fun r c => (M r c).polynomial 0).transpose *
        Matrix.of fun r c => (M r c).polynomial 0) a b := by
  rw [gramMatCircuit, polynomial_mkSumCircuit, Matrix.mul_apply]
  refine sum_congr rfl fun r _ => ?_
  rw [polynomial_mkMulCircuit, Matrix.transpose_apply, Matrix.of_apply, Matrix.of_apply]

theorem polynomial_transVecCircuit {K : Type u} [CommSemiring K] {n R C : ℕ}
    (M : Fin R → Fin C → Circuit (arithSignature K) n 1)
    (b : Fin R → Circuit (arithSignature K) n 1) (a : Fin C) :
    (transVecCircuit M b a).polynomial 0 =
      ((Matrix.of fun r c => (M r c).polynomial 0).transpose *ᵥ
        fun r => (b r).polynomial 0) a := by
  rw [transVecCircuit, polynomial_mkSumCircuit, Matrix.mulVec, dotProduct]
  refine sum_congr rfl fun r _ => ?_
  rw [polynomial_mkMulCircuit, Matrix.transpose_apply, Matrix.of_apply]

theorem size_gramMatCircuit_le {K : Type u} [Zero K] {n R C S : ℕ}
    (M : Fin R → Fin C → Circuit (arithSignature K) n 1)
    (hS : ∀ r c, (M r c).size ≤ S) (a b : Fin C) :
    (gramMatCircuit M a b).size ≤ 1 + R * (2 * S + 2) := by
  rw [gramMatCircuit, size_mkSumCircuit]
  have hsum : ∑ r : Fin R, ((mkMulCircuit (M r a) (M r b)).size + 1) ≤
      ∑ _r : Fin R, (2 * S + 2) :=
    sum_le_sum fun r _ => by
      rw [size_mkMulCircuit]; have := hS r a; have := hS r b; omega
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  omega

theorem size_transVecCircuit_le {K : Type u} [Zero K] {n R C SM Sb : ℕ}
    (M : Fin R → Fin C → Circuit (arithSignature K) n 1)
    (b : Fin R → Circuit (arithSignature K) n 1)
    (hM : ∀ r c, (M r c).size ≤ SM) (hb : ∀ r, (b r).size ≤ Sb) (a : Fin C) :
    (transVecCircuit M b a).size ≤ 1 + R * (SM + Sb + 2) := by
  rw [transVecCircuit, size_mkSumCircuit]
  have hsum : ∑ r : Fin R, ((mkMulCircuit (M r a) (b r)).size + 1) ≤
      ∑ _r : Fin R, (SM + Sb + 2) :=
    sum_le_sum fun r _ => by
      rw [size_mkMulCircuit]; have := hM r a; have := hb r; omega
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  omega

theorem bit_gramMatCircuit_le {K : Type u} [Zero K] (bit : K → ℕ) {n R C B : ℕ}
    (M : Fin R → Fin C → Circuit (arithSignature K) n 1)
    (hB : ∀ r c, arithCircuitBitComplexity bit (M r c) ≤ B) (a b : Fin C) :
    arithCircuitBitComplexity bit (gramMatCircuit M a b) ≤ (bit 0 + 1) + R * (2 * B + 2) := by
  rw [gramMatCircuit, bit_mkSumCircuit]
  have hsum : ∑ r : Fin R, (arithCircuitBitComplexity bit (mkMulCircuit (M r a) (M r b)) + 1) ≤
      ∑ _r : Fin R, (2 * B + 2) :=
    sum_le_sum fun r _ => by
      rw [bit_mkMulCircuit]; have := hB r a; have := hB r b; omega
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  omega

theorem bit_transVecCircuit_le {K : Type u} [Zero K] (bit : K → ℕ) {n R C BM Bb : ℕ}
    (M : Fin R → Fin C → Circuit (arithSignature K) n 1)
    (b : Fin R → Circuit (arithSignature K) n 1)
    (hM : ∀ r c, arithCircuitBitComplexity bit (M r c) ≤ BM)
    (hb : ∀ r, arithCircuitBitComplexity bit (b r) ≤ Bb) (a : Fin C) :
    arithCircuitBitComplexity bit (transVecCircuit M b a) ≤
      (bit 0 + 1) + R * (BM + Bb + 2) := by
  rw [transVecCircuit, bit_mkSumCircuit]
  have hsum : ∑ r : Fin R, (arithCircuitBitComplexity bit (mkMulCircuit (M r a) (b r)) + 1) ≤
      ∑ _r : Fin R, (BM + Bb + 2) :=
    sum_le_sum fun r _ => by
      rw [bit_mkMulCircuit]; have := hM r a; have := hb r; omega
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  omega

/-- Given a shared-denominator `(d * (D + 1) + 1)`-output circuit `cramer` over `K` in `n`
variables `x` (output `0` = denominator `det(x)`, output `(finProdFinEquiv (i, j)).succ` =
numerator `num_{i, j}(x)`), construct the numerator circuit `numG(x, y)` in `n + 1` variables
computing `det(x) * y^d + ∑_{i < d} (∑_{j ≤ D} num_{i, j}(x)) * y^i`, sharing `cramer` once. -/
def evalMonicYNumerator {K : Type u} [Zero K] [One K] {n : ℕ} (d D : ℕ)
    (cramer : Circuit (arithSignature K) n (d * (D + 1) + 1)) :
    Circuit (arithSignature K) (n + 1) 1 :=
  let N := d * (D + 1) + 1
  let cramerLift := cramer.comp (Circuit.wiring (arithSignature K) Fin.castSucc)
  let mid : Circuit (arithSignature K) (n + 1) (N + 1) :=
    cramerLift.append (mkInputCircuit (Fin.last n))
  let yCirc : Circuit (arithSignature K) (N + 1) 1 := mkInputCircuit (Fin.natAdd N 0)
  let detCirc : Circuit (arithSignature K) (N + 1) 1 := mkInputCircuit (Fin.castAdd 1 0)
  let polyComb : Circuit (arithSignature K) (N + 1) 1 :=
    mkAddCircuit
      (mkMulCircuit detCirc (powCircuit yCirc d))
      (mkSumCircuit fun i : Fin d =>
        mkMulCircuit
          (mkSumCircuit fun j : Fin (D + 1) =>
            mkInputCircuit (Fin.castAdd 1 (finProdFinEquiv (i, j)).succ))
          (powCircuit yCirc i.val))
  polyComb.comp mid

theorem evalMonicYNumerator_spec {K : Type u} [CommSemiring K] {n : ℕ} (d D : ℕ)
    (cramer : Circuit (arithSignature K) n (d * (D + 1) + 1)) :
    (evalMonicYNumerator d D cramer).polynomial 0 =
        rename Fin.castSucc (cramer.polynomial 0) * X (Fin.last n) ^ d +
          ∑ i : Fin d,
            (∑ j : Fin (D + 1),
              rename Fin.castSucc (cramer.polynomial (finProdFinEquiv (i, j)).succ)) *
              X (Fin.last n) ^ i.val ∧
      (evalMonicYNumerator d D cramer).size ≤ cramer.size + d * (D + d + 5) + d + 4 ∧
      ∀ (bit : K → ℕ),
        arithCircuitBitComplexity bit (evalMonicYNumerator d D cramer) ≤
          arithCircuitBitComplexity bit cramer +
            (bit 0 + bit 1 + 2) * (d * (D + d + 5) + d + 4) := by
  let N := d * (D + 1) + 1
  let cramerLift := cramer.comp (Circuit.wiring (arithSignature K) Fin.castSucc)
  let mid : Circuit (arithSignature K) (n + 1) (N + 1) :=
    cramerLift.append (mkInputCircuit (Fin.last n))
  let yCirc : Circuit (arithSignature K) (N + 1) 1 := mkInputCircuit (Fin.natAdd N 0)
  let detCirc : Circuit (arithSignature K) (N + 1) 1 := mkInputCircuit (Fin.castAdd 1 0)
  let polyComb : Circuit (arithSignature K) (N + 1) 1 :=
    mkAddCircuit
      (mkMulCircuit detCirc (powCircuit yCirc d))
      (mkSumCircuit fun i : Fin d =>
        mkMulCircuit
          (mkSumCircuit fun j : Fin (D + 1) =>
            mkInputCircuit (Fin.castAdd 1 (finProdFinEquiv (i, j)).succ))
          (powCircuit yCirc i.val))
  let I := arithInterpretationWith K (C : K → MvPolynomial (Fin (n + 1)) K)
  have hmidL (k : Fin N) :
      mid.eval I X (Fin.castAdd 1 k) = rename Fin.castSucc (cramer.polynomial k) := by
    simp only [mid, cramerLift, Circuit.eval_append, Fin.append_left, Circuit.eval_comp,
      Circuit.eval_wiring]
    rw [← Circuit.aeval_polynomial_mvPolynomial, ← rename_eq_aeval (R := K)]
  have hmidR : mid.eval I X (Fin.natAdd N 0) = X (Fin.last n) := by
    simp only [mid, Circuit.eval_append]
    rw [Fin.append_right]
    exact polynomial_mkInputCircuit (K := K) (Fin.last n)
  refine ⟨?_, ?_, fun bit => ?_⟩
  · change (polyComb.comp mid).eval I X 0 = _
    rw [Circuit.eval_comp, ← Circuit.aeval_polynomial_mvPolynomial]
    dsimp only [polyComb]
    rw [polynomial_mkAddCircuit, map_add, polynomial_mkMulCircuit, map_mul,
      polynomial_powCircuit, map_pow, polynomial_mkInputCircuit, polynomial_mkInputCircuit,
      aeval_X, aeval_X, hmidL, hmidR, polynomial_mkSumCircuit, map_sum]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [polynomial_mkMulCircuit, map_mul, polynomial_mkSumCircuit, map_sum,
      polynomial_powCircuit, map_pow, polynomial_mkInputCircuit, aeval_X, hmidR]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [polynomial_mkInputCircuit, aeval_X, hmidL]
  · have hsum_sz :
        ∑ i : Fin d, ((mkMulCircuit
          (mkSumCircuit fun j : Fin (D + 1) =>
            mkInputCircuit (K := K) (Fin.castAdd 1 (finProdFinEquiv (i, j)).succ))
          (powCircuit yCirc i.val)).size + 1) ≤ d * (D + d + 5) := by
      calc ∑ i : Fin d, _
          ≤ ∑ _i : Fin d, (D + d + 5) := sum_le_sum fun i _ => by
            rw [size_mkMulCircuit, size_mkSumCircuit, size_powCircuit, size_mkInputCircuit]
            simp only [size_mkInputCircuit, zero_add, sum_const, card_univ, Fintype.card_fin,
              smul_eq_mul, mul_one]
            have hi : i.val ≤ d := i.isLt.le
            omega
        _ = d * (D + d + 5) := by simp [sum_const, smul_eq_mul]
    change (polyComb.comp mid).size ≤ _
    rw [Circuit.size_comp]
    have hmidSz : mid.size = cramer.size := by
      simp [mid, cramerLift, Circuit.size_append, Circuit.size_comp, Circuit.size_wiring]
    rw [hmidSz]
    dsimp only [polyComb]
    rw [size_mkAddCircuit, size_mkMulCircuit, size_mkInputCircuit, size_powCircuit,
      size_mkInputCircuit, size_mkSumCircuit]
    omega
  · change arithCircuitBitComplexity bit (polyComb.comp mid) ≤ _
    rw [arithCircuitBitComplexity_comp]
    have hmidBit : arithCircuitBitComplexity bit mid = arithCircuitBitComplexity bit cramer := by
      rw [show mid = cramerLift.append (mkInputCircuit (Fin.last n)) from rfl,
        arithCircuitBitComplexity_append, bit_mkInputCircuit, add_zero,
        show cramerLift = cramer.comp (Circuit.wiring (arithSignature K) Fin.castSucc) from rfl,
        arithCircuitBitComplexity_comp, arithCircuitBitComplexity_wiring, zero_add]
    rw [hmidBit]
    dsimp only [polyComb]
    rw [bit_mkAddCircuit, bit_mkMulCircuit, bit_mkInputCircuit, bit_powCircuit,
      bit_mkInputCircuit, bit_mkSumCircuit]
    have hsum_bit :
        ∑ i : Fin d, (arithCircuitBitComplexity bit (mkMulCircuit
          (mkSumCircuit fun j : Fin (D + 1) =>
            mkInputCircuit (K := K) (Fin.castAdd 1 (finProdFinEquiv (i, j)).succ))
          (powCircuit yCirc i.val)) + 1) ≤
        d * ((bit 0 + bit 1 + 2) + (D + d + 3)) := by
      calc ∑ i : Fin d, _
          ≤ ∑ _i : Fin d, ((bit 0 + bit 1 + 2) + (D + d + 3)) := sum_le_sum fun i _ => by
            rw [bit_mkMulCircuit, bit_mkSumCircuit, bit_powCircuit, bit_mkInputCircuit]
            simp only [bit_mkInputCircuit, zero_add, sum_const, card_univ, Fintype.card_fin,
              smul_eq_mul, mul_one]
            have hi : i.val ≤ d := i.isLt.le
            omega
        _ = d * ((bit 0 + bit 1 + 2) + (D + d + 3)) := by simp [sum_const, smul_eq_mul]
    set B := bit 0 + bit 1 + 2
    have hB1 : 1 ≤ B := by omega
    have hstep1 : d * (B + (D + d + 3)) ≤ B * (d * (D + d + 5)) := by
      have h1 : B + (D + d + 3) ≤ B * (D + d + 5) :=
        calc B + (D + d + 3)
            ≤ B + B * (D + d + 3) := Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hB1) B
          _ = B * (D + d + 4) := by ring
          _ ≤ B * (D + d + 5) := Nat.mul_le_mul_left B (by omega)
      calc d * (B + (D + d + 3)) ≤ d * (B * (D + d + 5)) := Nat.mul_le_mul_left d h1
        _ = B * (d * (D + d + 5)) := by ring
    have hstep2 : (bit 1 + 1) + d * 1 + (bit 0 + 1) + 2 ≤ B * (d + 4) := by
      have hdB : d ≤ B * d := Nat.le_mul_of_pos_left d hB1
      have hmulB : B * (d + 4) = B * d + 4 * B := by ring
      omega
    have hmul : B * (d * (D + d + 5) + d + 4) = B * (d * (D + d + 5)) + B * (d + 4) := by ring
    omega

/-! ### Homogenization-by-`T` ring homomorphism and full column rank -/

/-- Send `p(x_1, …, x_n) ∈ S[x]` to `p(T x_1, …, T x_n) ∈ (S[x])[T]`, whose coefficient of `T^m`
is `homogeneousComponent m p`. -/
noncomputable def scaleT (S : Type*) [CommRing S] (n : ℕ) :
    MvPolynomial (Fin n) S →+* Polynomial (MvPolynomial (Fin n) S) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp C) fun i => Polynomial.C (X i) * Polynomial.X

theorem scaleT_monomial {S : Type*} [CommRing S] {n : ℕ} (s : Fin n →₀ ℕ) (a : S) :
    scaleT S n (monomial s a) = Polynomial.C (monomial s a) * Polynomial.X ^ s.degree := by
  rw [scaleT, eval₂Hom_monomial, RingHom.comp_apply]
  have hprod : s.prod (fun i e => (Polynomial.C (X i : MvPolynomial (Fin n) S) *
      Polynomial.X) ^ e) =
      Polynomial.C (s.prod fun i e => (X i : MvPolynomial (Fin n) S) ^ e) *
        Polynomial.X ^ s.degree := by
    simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      Finsupp.degree_apply]
    congr 1
    rw [map_prod]
    exact prod_congr rfl fun i _ => (map_pow Polynomial.C _ _).symm
  rw [hprod, ← mul_assoc, ← map_mul, monomial_eq]

theorem coeff_scaleT {S : Type*} [CommRing S] {n : ℕ} (p : MvPolynomial (Fin n) S) (m : ℕ) :
    (scaleT S n p).coeff m = homogeneousComponent m p := by
  conv_lhs => rw [← p.support_sum_monomial_coeff, map_sum, Polynomial.finsetSum_coeff]
  simp_rw [scaleT_monomial, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  rw [homogeneousComponent_apply]
  trans ∑ s ∈ p.support, if s.degree = m then monomial s (p.coeff s) else 0
  · refine sum_congr rfl fun s _ => ?_
    by_cases h : m = s.degree
    · simp only [h, ↓reduceIte, mul_one]
    · simp only [h, Ne.symm h, ↓reduceIte, mul_zero]
  · rw [← sum_filter]

theorem eval_one_scaleT {S : Type*} [CommRing S] {n : ℕ} (p : MvPolynomial (Fin n) S) :
    (scaleT S n p).eval 1 = p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [scaleT]
  | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval_mul, hp]
    simp [scaleT]

theorem natDegree_scaleT_le {S : Type*} [CommRing S] {n : ℕ} (p : MvPolynomial (Fin n) S) :
    (scaleT S n p).natDegree ≤ p.totalDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro m hm
  rw [coeff_scaleT]
  exact homogeneousComponent_eq_zero m p hm

theorem map_scaleT {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ}
    (p : MvPolynomial (Fin n) R) :
    (scaleT R n p).map (MvPolynomial.map f) = scaleT S n (MvPolynomial.map f p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [scaleT]
  | add p q hp hq => rw [map_add, Polynomial.map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.map_mul, map_mul, map_mul, hp]
    simp [scaleT]

private theorem scaleT_aeval_snoc {S : Type*} [CommRing S] {n : ℕ}
    (φ : MvPolynomial (Fin n) S) (G : MvPolynomial (Fin (n + 1)) S) :
    Polynomial.eval (scaleT S n φ) ((lastVariableEquiv S n G).map (scaleT S n)) =
      scaleT S n (aeval (Fin.snoc X φ) G) := by
  rw [Polynomial.eval_map]
  change Polynomial.eval₂ ((scaleT S n).comp (RingHom.id _)) (scaleT S n φ)
      (lastVariableEquiv S n G) = _
  rw [← Polynomial.hom_eval₂ (lastVariableEquiv S n G) (RingHom.id _) (scaleT S n) φ]
  congr 1
  rw [Polynomial.eval₂_id]
  induction G using MvPolynomial.induction_on with
  | C a => simp [lastVariableEquiv_C]
  | add p q hp hq => simp [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, Polynomial.eval_mul, hp]
    congr 1
    refine Fin.lastCases ?_ (fun j => ?_) v
    · simp [lastVariableEquiv_X_last]
    · simp [lastVariableEquiv_X_castSucc]

private theorem natDegree_resultant_poly_le {R : Type*} [CommRing R] {bP bQ : ℕ}
    {P Q : Polynomial (Polynomial R)}
    (hP : ∀ i, (P.coeff i).natDegree ≤ bP) (hQ : ∀ i, (Q.coeff i).natDegree ≤ bQ) :
    (Polynomial.resultant P Q).natDegree ≤ Q.natDegree * bP + P.natDegree * bQ := by
  classical
  change (Polynomial.sylvester P Q P.natDegree Q.natDegree).det.natDegree ≤ _
  rw [Matrix.det_apply']
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun σ _ => ?_⟩
  dsimp only [Function.comp_apply]
  have hunit : ((((Equiv.Perm.sign σ : ℤ) : Polynomial R)) *
      ∏ i : Fin (P.natDegree + Q.natDegree),
        Polynomial.sylvester P Q P.natDegree Q.natDegree (σ i) i).natDegree ≤
      (∏ i : Fin (P.natDegree + Q.natDegree),
        Polynomial.sylvester P Q P.natDegree Q.natDegree (σ i) i).natDegree := by
    refine Polynomial.natDegree_mul_le.trans ?_
    have h0 : ((Equiv.Perm.sign σ : ℤ) : Polynomial R).natDegree = 0 := by
      have hC : ((Equiv.Perm.sign σ : ℤ) : Polynomial R) =
          Polynomial.C ((Equiv.Perm.sign σ : ℤ) : R) := by simp
      rw [hC, Polynomial.natDegree_C]
    rw [h0, zero_add]
  refine hunit.trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  have hcol : ∀ c : Fin (P.natDegree + Q.natDegree),
      (Polynomial.sylvester P Q P.natDegree Q.natDegree (σ c) c).natDegree ≤
        Fin.addCases (fun _ => bQ) (fun _ => bP) c := by
    intro c
    refine Fin.addCases (fun i => ?_) (fun j => ?_) c
    · simp only [Fin.addCases_left, Polynomial.sylvester, Matrix.of_apply]
      split_ifs
      · exact hQ _
      · simp
    · simp only [Fin.addCases_right, Polynomial.sylvester, Matrix.of_apply]
      split_ifs
      · exact hP _
      · simp
  calc ∑ i : Fin (P.natDegree + Q.natDegree),
        (Polynomial.sylvester P Q P.natDegree Q.natDegree (σ i) i).natDegree
      ≤ ∑ i : Fin (P.natDegree + Q.natDegree), Fin.addCases (fun _ => bQ) (fun _ => bP) i :=
          sum_le_sum fun i _ => hcol i
    _ = Q.natDegree * bP + P.natDegree * bQ := by
          rw [Fin.sum_univ_add]
          simp [sum_const, smul_eq_mul, add_comm]

private theorem irreducible_map_scaleT {F : Type*} [Field F] {n : ℕ}
    {G : MvPolynomial (Fin (n + 1)) F}
    (hGmon : (lastVariableEquiv F n G).Monic) (hGirr : Irreducible G) :
    Irreducible ((lastVariableEquiv F n G).map (scaleT F n)) := by
  let e := lastVariableEquiv F n
  set GP := e G
  set G' := GP.map (scaleT F n)
  have hGP_irr : Irreducible GP := (MulEquiv.irreducible_iff (f := e.toMulEquiv)).2 hGirr
  have hG'_mon : G'.Monic := hGmon.map (scaleT F n)
  have hev1 : G'.map (Polynomial.evalRingHom 1) = GP := by
    rw [Polynomial.map_map]
    have hid : (Polynomial.evalRingHom (1 : MvPolynomial (Fin n) F)).comp (scaleT F n) =
        RingHom.id _ := RingHom.ext fun p => eval_one_scaleT p
    rw [hid, Polynomial.map_id]
  refine ⟨?_, ?_⟩
  · intro hu
    exact hGP_irr.not_isUnit (hev1 ▸ hu.map (Polynomial.mapRingHom (Polynomial.evalRingHom 1)))
  · intro P Q hPQ
    have hlc : P.leadingCoeff * Q.leadingCoeff = 1 := by
      have := congrArg Polynomial.leadingCoeff hPQ
      rw [hG'_mon.leadingCoeff, Polynomial.leadingCoeff_mul] at this
      exact this.symm
    have huP : IsUnit P.leadingCoeff := isUnit_of_dvd_one ⟨Q.leadingCoeff, hlc.symm⟩
    have huQ : IsUnit Q.leadingCoeff :=
      isUnit_of_dvd_one ⟨P.leadingCoeff, by rw [mul_comm, hlc]⟩
    rcases Nat.eq_zero_or_pos P.natDegree with hP0 | hPpos
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero hP0]
      have : P.coeff 0 = P.leadingCoeff := by rw [Polynomial.leadingCoeff, hP0]
      rw [this]
      exact huP.map Polynomial.C
    · rcases Nat.eq_zero_or_pos Q.natDegree with hQ0 | hQpos
      · right
        rw [Polynomial.eq_C_of_natDegree_eq_zero hQ0]
        have : Q.coeff 0 = Q.leadingCoeff := by rw [Polynomial.leadingCoeff, hQ0]
        rw [this]
        exact huQ.map Polynomial.C
      · exfalso
        have hmul1 : GP = P.map (Polynomial.evalRingHom 1) * Q.map (Polynomial.evalRingHom 1) := by
          rw [← hev1, hPQ, Polynomial.map_mul]
        have hPev_ne : Polynomial.evalRingHom 1 P.leadingCoeff ≠ 0 :=
          (huP.map (Polynomial.evalRingHom 1)).ne_zero
        have hQev_ne : Polynomial.evalRingHom 1 Q.leadingCoeff ≠ 0 :=
          (huQ.map (Polynomial.evalRingHom 1)).ne_zero
        have hdegP1 : (P.map (Polynomial.evalRingHom 1)).natDegree = P.natDegree :=
          Polynomial.natDegree_map_eq_iff.2 (Or.inl hPev_ne)
        have hdegQ1 : (Q.map (Polynomial.evalRingHom 1)).natDegree = Q.natDegree :=
          Polynomial.natDegree_map_eq_iff.2 (Or.inl hQev_ne)
        have hnuP : ¬ IsUnit (P.map (Polynomial.evalRingHom 1)) := fun hu => by
          have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
        have hnuQ : ¬ IsUnit (Q.map (Polynomial.evalRingHom 1)) := fun hu => by
          have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
        rcases hGP_irr.isUnit_or_isUnit hmul1 with h1 | h2
        · exact hnuP h1
        · exact hnuQ h2

/-- Core column-kernel vanishing theorem (serves both `ℚ ↪ AdjoinRoot A` and `ℂ ↪ ℂ`):
if `G ∈ F[x, y]` is monic and irreducible of `y`-degree `d ≥ 1` and `x`-degree `≤ D`, vanishes at
`φ ∈ L[x]` modulo `⟨x⟩^{k+1}` (`2 * d * D ≤ k`), and `w : Fin d → Fin (D + 1) → F[x]` satisfies
all degree-`≤ k` homogeneous linear equations `∑_{i, j} Hom_{m-j}(φ^i) * w_{i, j} = 0`, then
`w = 0`. -/
theorem eq_zero_of_scaleT_vanishes_lt_degY {F L : Type*} [Field F] [Field L] (ι : F →+* L)
    {n d D k : ℕ} {φ : MvPolynomial (Fin n) L} {G : MvPolynomial (Fin (n + 1)) F}
    (hGmon : (lastVariableEquiv F n G).Monic) (hGirr : Irreducible G)
    (hGdy : G.degreeOf (Fin.last n) = d) (hd : 1 ≤ d)
    (hGx : ∀ i, ((lastVariableEquiv F n G).coeff i).totalDegree ≤ D)
    (hGvan : aeval (Fin.snoc X φ) (MvPolynomial.map ι G) ∈ (idealOfVars (Fin n) L) ^ (k + 1))
    (hk : 2 * d * D ≤ k)
    (w : Fin d → Fin (D + 1) → MvPolynomial (Fin n) F)
    (hw : ∀ m : Fin (k + 1),
      ∑ i : Fin d, ∑ j : Fin (D + 1),
        (if j.val ≤ m.val then homogeneousComponent (m.val - j.val) (φ ^ i.val) else 0) *
          MvPolynomial.map ι (w i j) = 0) :
    ∀ i j, w i j = 0 := by
  classical
  let R := MvPolynomial (Fin n) F
  let RL := MvPolynomial (Fin n) L
  let mapL : R →+* RL := MvPolynomial.map ι
  have hmapL_inj : Function.Injective mapL := MvPolynomial.map_injective ι ι.injective
  let mapLT : Polynomial R →+* Polynomial RL := Polynomial.mapRingHom mapL
  have hmapLT_inj : Function.Injective mapLT := Polynomial.map_injective mapL hmapL_inj
  let G' : Polynomial (Polynomial R) := (lastVariableEquiv F n G).map (scaleT F n)
  let H' : Polynomial (Polynomial R) :=
    ∑ i : Fin d, Polynomial.C (∑ j : Fin (D + 1), Polynomial.C (w i j) * Polynomial.X ^ j.val) *
      Polynomial.X ^ i.val
  have hH'_coeff (i : Fin d) (j : Fin (D + 1)) : (H'.coeff i.val).coeff j.val = w i j := by
    have hci : H'.coeff i.val =
        ∑ j' : Fin (D + 1), Polynomial.C (w i j') * Polynomial.X ^ j'.val := by
      dsimp only [H']
      rw [Polynomial.finsetSum_coeff]
      simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single i]
      · simp
      · intro i' _ hi'
        have hne : i.val ≠ i'.val := fun h => hi' (Fin.ext h.symm)
        simp [hne]
      · intro h; exact absurd (mem_univ i) h
    rw [hci, Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'
      have hne : j.val ≠ j'.val := fun h => hj' (Fin.ext h.symm)
      simp [hne]
    · intro h; exact absurd (mem_univ j) h
  suffices hH0 : H' = 0 by
    intro i j
    rw [← hH'_coeff i j, hH0, Polynomial.coeff_zero, Polynomial.coeff_zero]
  by_contra hHne
  have hG'_mon : G'.Monic := hGmon.map (scaleT F n)
  have hG'_deg : G'.natDegree = d := by
    rw [hGmon.natDegree_map, natDegree_lastVariableEquiv, hGdy]
  have hG'_irr : Irreducible G' := irreducible_map_scaleT hGmon hGirr
  have hH'_deg : H'.natDegree < d := by
    refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
    rw [Finset.fold_max_lt]
    refine ⟨by omega, fun i _ => ?_⟩
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans_lt i.isLt
  have hG'_Tdeg : ∀ i, (G'.coeff i).natDegree ≤ D := fun i => by
    rw [Polynomial.coeff_map]
    exact (natDegree_scaleT_le _).trans (hGx i)
  have hH'_Tdeg : ∀ i, (H'.coeff i).natDegree ≤ D := fun i => by
    dsimp only [H']
    rw [Polynomial.finsetSum_coeff]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun i' _ => ?_⟩
    dsimp only [Function.comp_apply]
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs
    · rw [mul_one]
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      exact ⟨Nat.zero_le _, fun j _ =>
        (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 j.isLt)⟩
    · simp
  have hG'_eval : ∀ m : ℕ, m < k + 1 →
      (Polynomial.eval (scaleT L n φ) (G'.map mapLT)).coeff m = 0 := by
    intro m hm
    have hmapG : G'.map mapLT =
        (lastVariableEquiv L n (MvPolynomial.map ι G)).map (scaleT L n) := by
      dsimp only [G']
      rw [Polynomial.map_map]
      have hcomm : mapLT.comp (scaleT F n) = (scaleT L n).comp mapL :=
        RingHom.ext fun p => map_scaleT ι p
      rw [hcomm, ← Polynomial.map_map]
      congr 1
      have hhom : (Polynomial.mapRingHom mapL).comp (lastVariableEquiv F n).toRingHom =
          (lastVariableEquiv L n).toRingHom.comp (MvPolynomial.map ι) := by
        refine MvPolynomial.ringHom_ext (fun a => ?_) (fun v => ?_)
        · simp only [RingEquiv.toRingHom_eq_coe, AlgEquiv.toRingEquiv_toRingHom, RingHom.coe_comp,
            Polynomial.coe_mapRingHom, RingHom.coe_coe, Function.comp_apply, lastVariableEquiv_C,
            Polynomial.map_C, map_C, Polynomial.C_inj]
          exact MvPolynomial.map_C ι a
        · refine Fin.lastCases ?_ (fun j => ?_) v
          · simp [mapL, lastVariableEquiv_X_last]
          · simp only [RingEquiv.toRingHom_eq_coe, AlgEquiv.toRingEquiv_toRingHom, RingHom.coe_comp,
              Polynomial.coe_mapRingHom, RingHom.coe_coe, Function.comp_apply,
              lastVariableEquiv_X_castSucc, Polynomial.map_C, map_X, Polynomial.C_inj]
            exact MvPolynomial.map_X ι j
      exact RingHom.congr_fun hhom G
    rw [hmapG, scaleT_aeval_snoc, coeff_scaleT]
    ext s
    rw [coeff_homogeneousComponent]
    split_ifs with hs
    · exact (mem_idealOfVars_pow_iff (k + 1) _).1 hGvan s (by omega)
    · simp
  have hH'_eval : ∀ m : ℕ, m < k + 1 →
      (Polynomial.eval (scaleT L n φ) (H'.map mapLT)).coeff m = 0 := by
    intro m hm
    have hHmap : Polynomial.eval (scaleT L n φ) (H'.map mapLT) =
        ∑ i : Fin d, (∑ j : Fin (D + 1),
          Polynomial.C (mapL (w i j)) * Polynomial.X ^ j.val) * scaleT L n (φ ^ i.val) := by
      dsimp only [H']
      rw [Polynomial.map_sum, Polynomial.eval_finsetSum]
      refine sum_congr rfl fun i _ => ?_
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, map_pow]
      congr 1
      simp [mapLT, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
    rw [hHmap, Polynomial.finsetSum_coeff]
    have hrow := hw ⟨m, hm⟩
    rw [← hrow]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, Polynomial.finsetSum_coeff]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    split_ifs with hjm
    · rw [coeff_scaleT, mul_comm]
    · simp
  have hres0 : Polynomial.resultant G' H' = 0 := by
    obtain ⟨U, V, hUV⟩ := resultant_bezout G' H' (Or.inl (by omega))
    have hUVL := congrArg (fun P => Polynomial.eval (scaleT L n φ) (P.map mapLT)) hUV
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C] at hUVL
    have hcoeff0 : ∀ m, m < k + 1 → (Polynomial.resultant G' H').coeff m = 0 := by
      intro m hm
      apply hmapL_inj
      rw [map_zero, ← Polynomial.coeff_map (f := mapL)]
      change (mapLT (Polynomial.resultant G' H')).coeff m = 0
      rw [← hUVL, Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_mul]
      have hterm1 : ∑ x ∈ antidiagonal m,
          (Polynomial.eval (scaleT L n φ) (U.map mapLT)).coeff x.1 *
            (Polynomial.eval (scaleT L n φ) (G'.map mapLT)).coeff x.2 = 0 :=
        sum_eq_zero fun x hx => by
          have hx2 : x.2 < k + 1 := by
            have := mem_antidiagonal.1 hx; omega
          rw [hG'_eval x.2 hx2, mul_zero]
      have hterm2 : ∑ x ∈ antidiagonal m,
          (Polynomial.eval (scaleT L n φ) (V.map mapLT)).coeff x.1 *
            (Polynomial.eval (scaleT L n φ) (H'.map mapLT)).coeff x.2 = 0 :=
        sum_eq_zero fun x hx => by
          have hx2 : x.2 < k + 1 := by
            have := mem_antidiagonal.1 hx; omega
          rw [hH'_eval x.2 hx2, mul_zero]
      rw [hterm1, hterm2, add_zero]
    have hres_deg : (Polynomial.resultant G' H').natDegree ≤ 2 * d * D := by
      have h1 := natDegree_resultant_poly_le hG'_Tdeg hH'_Tdeg
      have h2 : H'.natDegree * D + G'.natDegree * D ≤ 2 * d * D := by nlinarith
      exact h1.trans h2
    refine AddMonoidAlgebra.ext (Finsupp.ext fun m => ?_)
    change (Polynomial.resultant G' H').coeff m = 0
    by_cases hm : m < k + 1
    · exact hcoeff0 m hm
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (hres_deg.trans_lt (by omega))
  -- From `resultant G' H' = 0` over UFD `R[T]`, `G' ∣ H'`, contradicting `H'.natDegree < d`.
  let KRT := FractionRing (Polynomial R)
  let ψ : Polynomial R →+* KRT := algebraMap _ _
  have hψ : Function.Injective ψ := IsFractionRing.injective _ _
  have hresK : Polynomial.resultant (G'.map ψ) (H'.map ψ) = 0 := by
    have h1 := Polynomial.resultant_map_map (f := G') (g := H')
      (m := G'.natDegree) (n := H'.natDegree) ψ
    have hdegG : (G'.map ψ).natDegree = G'.natDegree :=
      Polynomial.natDegree_map_eq_of_injective hψ G'
    have hdegH : (H'.map ψ).natDegree = H'.natDegree :=
      Polynomial.natDegree_map_eq_of_injective hψ H'
    change Polynomial.resultant (G'.map ψ) (H'.map ψ)
      (G'.map ψ).natDegree (H'.map ψ).natDegree = 0
    rw [hdegG, hdegH, h1, hres0, map_zero]
  have hGK_irr : Irreducible (G'.map ψ) :=
    (hG'_mon.isPrimitive.irreducible_iff_irreducible_map_fraction_map).1 hG'_irr
  have hncop : ¬ IsCoprime (G'.map ψ) (H'.map ψ) :=
    ((Polynomial.resultant_eq_zero_iff (f := G'.map ψ) (g := H'.map ψ)).1 hresK).2
  have hGK_dvd : G'.map ψ ∣ H'.map ψ := by
    by_contra hndvd
    apply hncop
    set g0 := EuclideanDomain.gcd (G'.map ψ) (H'.map ψ)
    have hg0_unit : IsUnit g0 := by
      obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_left (G'.map ψ) (H'.map ψ)
      rcases hGK_irr.isUnit_or_isUnit hq with hu | hqu
      · exact hu
      · exfalso
        apply hndvd
        obtain ⟨u, rfl⟩ := hqu
        have hG_dvd_g0 : G'.map ψ ∣ g0 := ⟨↑u⁻¹, by
          calc g0 = g0 * (↑u * ↑u⁻¹) := by simp
            _ = (g0 * ↑u) * ↑u⁻¹ := by rw [mul_assoc]
            _ = G'.map ψ * ↑u⁻¹ := by rw [← hq]⟩
        exact dvd_trans hG_dvd_g0 (EuclideanDomain.gcd_dvd_right (G'.map ψ) (H'.map ψ))
    refine ⟨↑hg0_unit.unit⁻¹ * EuclideanDomain.gcdA (G'.map ψ) (H'.map ψ),
      ↑hg0_unit.unit⁻¹ * EuclideanDomain.gcdB (G'.map ψ) (H'.map ψ), ?_⟩
    have hbez := EuclideanDomain.gcd_eq_gcd_ab (G'.map ψ) (H'.map ψ)
    calc ↑hg0_unit.unit⁻¹ * EuclideanDomain.gcdA (G'.map ψ) (H'.map ψ) * G'.map ψ +
          ↑hg0_unit.unit⁻¹ * EuclideanDomain.gcdB (G'.map ψ) (H'.map ψ) * H'.map ψ
        = ↑hg0_unit.unit⁻¹ * (G'.map ψ * EuclideanDomain.gcdA (G'.map ψ) (H'.map ψ) +
            H'.map ψ * EuclideanDomain.gcdB (G'.map ψ) (H'.map ψ)) := by ring
      _ = ↑hg0_unit.unit⁻¹ * ↑hg0_unit.unit := by rw [← hbez, IsUnit.unit_spec]
      _ = 1 := Units.inv_mul hg0_unit.unit
  have hG_dvd : G' ∣ H' := hG'_mon.isPrimitive.dvd_of_fraction_map_dvd_fraction_map hGK_dvd
  have hle := Polynomial.natDegree_le_of_dvd hG_dvd hHne
  omega

/-- Over a field `F`, if an `R × C` polynomial matrix `M` has trivial polynomial kernel, then it
has full column rank `C` over the function field `FractionRing (MvPolynomial (Fin n) F)`. -/
theorem rank_eq_cols_of_poly_ker_eq_zero {F : Type*} [Field F] {n R C : ℕ}
    (M : Matrix (Fin R) (Fin C) (MvPolynomial (Fin n) F))
    (hker : ∀ w : Fin C → MvPolynomial (Fin n) F, M *ᵥ w = 0 → w = 0) :
    (M.map (algebraMap (MvPolynomial (Fin n) F)
      (FractionRing (MvPolynomial (Fin n) F)))).rank = C := by
  classical
  let P := MvPolynomial (Fin n) F
  let K := FractionRing P
  let ψ : P →+* K := algebraMap P K
  have hψ : Function.Injective ψ := IsFractionRing.injective P K
  have hinj : Function.Injective (M.map ψ).mulVecLin := by
    refine LinearMap.ker_eq_bot.1 ((Submodule.eq_bot_iff _).2 fun v hv => ?_)
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    have hrepr : ∀ c : Fin C, ∃ nd : P × nonZeroDivisors P,
        IsLocalization.mk' K nd.1 nd.2 = v c :=
      fun c => IsLocalization.mk'_surjective (nonZeroDivisors P) (v c)
    choose nd hnd using hrepr
    let num : Fin C → P := fun c => (nd c).1
    let den : Fin C → nonZeroDivisors P := fun c => (nd c).2
    let D_all : P := ∏ c : Fin C, (den c : P)
    have hD_ne : D_all ≠ 0 := Finset.prod_ne_zero_iff.2 fun c _ =>
      mem_nonZeroDivisors_iff_ne_zero.1 (den c).2
    let w : Fin C → P := fun c => num c * ∏ c' ∈ univ.erase c, (den c' : P)
    have hψw : ∀ c : Fin C, ψ (w c) = ψ D_all * v c := by
      intro c
      have hDsplit : D_all = (den c : P) * ∏ c' ∈ univ.erase c, (den c' : P) :=
        (Finset.mul_prod_erase univ (fun c' => (den c' : P)) (mem_univ c)).symm
      have hmul : ψ (den c : P) * v c = ψ (num c) := by
        rw [← hnd c]
        exact IsLocalization.mk'_spec' K (num c) (den c)
      calc ψ (w c) = ψ (num c) * ψ (∏ c' ∈ univ.erase c, (den c' : P)) := map_mul ψ _ _
        _ = (ψ (den c : P) * v c) * ψ (∏ c' ∈ univ.erase c, (den c' : P)) := by rw [hmul]
        _ = (ψ (den c : P) * ψ (∏ c' ∈ univ.erase c, (den c' : P))) * v c := by ring
        _ = ψ D_all * v c := by rw [← map_mul, ← hDsplit]
    have hMw : M *ᵥ w = 0 := by
      funext r
      apply hψ
      rw [Pi.zero_apply, map_zero]
      have hr : ((M.map ψ) *ᵥ (fun c => ψ (w c))) r = 0 := by
        have hscale : (fun c => ψ (w c)) = ψ D_all • v := funext fun c => hψw c
        rw [hscale, Matrix.mulVec_smul, hv, smul_zero, Pi.zero_apply]
      simpa [Matrix.mulVec, dotProduct, map_sum, map_mul] using hr
    have hw0 : w = 0 := hker w hMw
    funext c
    have hD_neK : ψ D_all ≠ 0 := fun h0 => hD_ne (hψ (h0.trans (map_zero ψ).symm))
    have hc : ψ D_all * v c = 0 := by
      rw [← hψw c, congrFun hw0 c, Pi.zero_apply, map_zero]
    exact (mul_eq_zero.1 hc).resolve_left hD_neK
  have hdim := LinearMap.finrank_range_add_finrank_ker (M.map ψ).mulVecLin
  have hker0 : Module.finrank K (LinearMap.ker (M.map ψ).mulVecLin) = 0 := by
    rw [LinearMap.ker_eq_bot.2 hinj, finrank_bot]
  change Module.finrank K (LinearMap.range (M.map ψ).mulVecLin) = C
  rw [hker0, add_zero, Module.finrank_pi, Fintype.card_fin] at hdim
  exact hdim

/-! ### Homogeneous product helper -/

theorem homogeneousComponent_mul_of_isHomogeneous {S : Type*} [CommSemiring S] {n : ℕ}
    {p q : MvPolynomial (Fin n) S} {j : ℕ} (hp : p.IsHomogeneous j) (m : ℕ) :
    homogeneousComponent m (p * q) =
      if j ≤ m then p * homogeneousComponent (m - j) q else 0 := by
  have hdeg_eq : ∀ s : Fin n →₀ ℕ, p.coeff s ≠ 0 → s.degree = j := fun s hs => by
    have h1 := hp hs
    rwa [Finsupp.degree_eq_weight_one]
  ext s
  rw [coeff_homogeneousComponent]
  split_ifs with hsm hjm hjm
  · rw [coeff_mul, coeff_mul]
    refine sum_congr rfl fun x hx => ?_
    rw [coeff_homogeneousComponent]
    have hdeg : x.1.degree + x.2.degree = m := by
      rw [← map_add, mem_antidiagonal.1 hx, hsm]
    by_cases hx1 : x.1.degree = j
    · simp [show m - j = x.2.degree by omega]
    · have hp0 : p.coeff x.1 = 0 := by
        by_contra hne
        exact hx1 (hdeg_eq x.1 hne)
      rw [hp0, zero_mul, zero_mul]
  · rw [coeff_mul]
    refine sum_eq_zero fun x hx => ?_
    have hdeg : x.1.degree + x.2.degree = m := by
      rw [← map_add, mem_antidiagonal.1 hx, hsm]
    have hp0 : p.coeff x.1 = 0 := by
      by_contra hne
      have hx1 := hdeg_eq x.1 hne
      omega
    rw [hp0, zero_mul]
  · rw [coeff_mul]
    symm
    refine sum_eq_zero fun x hx => ?_
    rw [coeff_homogeneousComponent]
    have hdeg : x.1.degree + x.2.degree = s.degree := by
      rw [← map_add, mem_antidiagonal.1 hx]
    by_cases hx1 : x.1.degree = j
    · have hne : x.2.degree ≠ m - j := by omega
      simp only [hne, ↓reduceIte, mul_zero]
    · have hp0 : p.coeff x.1 = 0 := by
        by_contra hne
        exact hx1 (hdeg_eq x.1 hne)
      rw [hp0, zero_mul]
  · simp

theorem mvPoly_eq_X_pow_add_sum_hom {F : Type*} [Field F] {n d D : ℕ}
    {G : MvPolynomial (Fin (n + 1)) F}
    (hGmon : (lastVariableEquiv F n G).Monic) (hGdy : G.degreeOf (Fin.last n) = d)
    (hGx : ∀ i, ((lastVariableEquiv F n G).coeff i).totalDegree ≤ D) :
    G = X (Fin.last n) ^ d +
      ∑ i : Fin d,
        (∑ j : Fin (D + 1),
          rename Fin.castSucc
            (homogeneousComponent j.val ((lastVariableEquiv F n G).coeff i.val))) *
          X (Fin.last n) ^ i.val := by
  let e := lastVariableEquiv F n
  have heX : e.symm Polynomial.X = X (Fin.last n) :=
    e.injective (by simp [e, lastVariableEquiv_X_last])
  have heC (p : MvPolynomial (Fin n) F) : e.symm (Polynomial.C p) = rename Fin.castSucc p :=
    e.injective (by
      have hhom : e.toRingHom.comp (rename Fin.castSucc).toRingHom = Polynomial.C := by
        refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
        · simp [e, lastVariableEquiv_C]
        · simp [e, lastVariableEquiv_X_castSucc]
      simpa using (RingHom.congr_fun hhom p).symm)
  let GP := e G
  have hGP_deg : GP.natDegree = d := by rw [natDegree_lastVariableEquiv, hGdy]
  have hsum : GP = ∑ i ∈ range (d + 1), Polynomial.C (GP.coeff i) * Polynomial.X ^ i := by
    conv_lhs => rw [Polynomial.as_sum_range GP, hGP_deg]
    refine sum_congr rfl fun i _ => by rw [Polynomial.C_mul_X_pow_eq_monomial]
  have hGeq : G = e.symm GP := (e.symm_apply_apply G).symm
  have htop : e.symm (Polynomial.C (GP.coeff d) * Polynomial.X ^ d) = X (Fin.last n) ^ d := by
    have hcd : GP.coeff d = 1 := by rw [← hGP_deg]; exact hGmon.coeff_natDegree
    rw [hcd, map_one, one_mul, map_pow, heX]
  conv_lhs => rw [hGeq, hsum, map_sum, Finset.sum_range_succ, htop, add_comm]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, heC, heX]
  congr 1
  have hcomp : GP.coeff i.val = ∑ j : Fin (D + 1), homogeneousComponent j.val (GP.coeff i.val) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => homogeneousComponent j (GP.coeff i.val))]
    conv_lhs => rw [← sum_homogeneousComponent (GP.coeff i.val)]
    refine sum_subset (Finset.range_mono (Nat.succ_le_succ (hGx i.val))) fun j hj hnot => ?_
    have hgt : (GP.coeff i.val).totalDegree < j := by
      simp only [mem_range] at hj hnot; omega
    exact homogeneousComponent_eq_zero j _ hgt
  conv_lhs => rw [hcomp, map_sum]

/-! ### Rational-base minimal-polynomial circuit (`minPolyCircuitPairRat`) -/

/-- Matrix entry circuits for the `ℚ`-basis minimal-polynomial linear system:
row `(m, t) ∈ Fin (k + 1) × Fin r`, column `(i, j) ∈ Fin d × Fin (D + 1)`. -/
private noncomputable def minPolyMatCircuitsRat {A : Polynomial ℚ} (hA : A.Monic) {r : ℕ}
    (hpos : 1 ≤ r) {n : ℕ} (d D k : ℕ)
    (cΦ : Circuit (arithSignature (AdjoinRoot A)) n 1)
    (row : Fin ((k + 1) * r)) (col : Fin (d * (D + 1))) :
    Circuit (arithSignature ℚ) n 1 :=
  let mt := finProdFinEquiv.symm row
  let ij := finProdFinEquiv.symm col
  if hjm : ij.2.val ≤ mt.1.val then
    let cHom := homogenizeCircuit k (powCircuit cΦ ij.1.val)
    let cComp := selectOutputCircuit cHom ⟨mt.1.val - ij.2.val, by omega⟩
    selectOutputCircuit (expandAdjoinRootCircuit hA hpos cComp) mt.2
  else
    mkConstCircuit n 0

/-- Right-hand side vector circuits `b̃_{(m, t)} = -φCoord d m t` for the `ℚ`-basis system. -/
private noncomputable def minPolyRhsCircuitsRat {A : Polynomial ℚ} (hA : A.Monic) {r : ℕ}
    (hpos : 1 ≤ r) {n : ℕ} (d k : ℕ)
    (cΦ : Circuit (arithSignature (AdjoinRoot A)) n 1)
    (row : Fin ((k + 1) * r)) :
    Circuit (arithSignature ℚ) n 1 :=
  let mt := finProdFinEquiv.symm row
  let cHom := homogenizeCircuit k (powCircuit cΦ d)
  let cComp := selectOutputCircuit cHom mt.1
  negCircuit (selectOutputCircuit (expandAdjoinRootCircuit hA hpos cComp) mt.2)

/-- Explicit division-circuit pair `(numG, denG)` over `ℚ` recovering the minimal polynomial
`G(x, y) ∈ ℚ[x, y]` of an approximate root `cΦ` over `ℚ[u] / ⟨A(u)⟩`, with `denG` depending
only on `x` (no `y`-dependence). Note that this construction does not take `G` as input. -/
noncomputable def minPolyCircuitPairRat {A : Polynomial ℚ} (hA : A.Monic) {r : ℕ}
    (hpos : 1 ≤ r) {n : ℕ} (d D k : ℕ)
    (cΦ : Circuit (arithSignature (AdjoinRoot A)) n 1) :
    Circuit (arithSignature ℚ) (n + 1) 1 × Circuit (arithSignature ℚ) n 1 :=
  let M := minPolyMatCircuitsRat hA hpos d D k cΦ
  let b := minPolyRhsCircuitsRat hA hpos d k cΦ
  let GMat := gramMatCircuit M
  let GVec := transVecCircuit M b
  let cramer := cramerSystemCircuit GMat GVec
  (evalMonicYNumerator d D cramer, selectOutputCircuit cramer 0)

/-- Unconditional polynomial size and bit-complexity bounds for `minPolyCircuitPairRat` (valid for
every input `cΦ`, independent of whether `cΦ` is an approximate root of a factor). -/
theorem minPolyCircuitPairRat_size_bit {A : Polynomial ℚ} (hA : A.Monic) {r B_A : ℕ}
    (hr : A.natDegree = r) (hpos : 1 ≤ r) (hB_A : polyBitComplexity A ≤ B_A)
    {n : ℕ} (d D k : ℕ) (cΦ : Circuit (arithSignature (AdjoinRoot A)) n 1) :
    let pair := minPolyCircuitPairRat hA hpos d D k cΦ
    let C := d * (D + 1)
    let R := (k + 1) * r
    let S_entry := 1 + r * (4 * r ^ 2 + 1) * (1 + 2 * (k + 1) ^ 2 * (1 + d * (cΦ.size + 1))) + 2
    let B_entry := 4 + r * (4 + r ^ 2 * (2 * r * (3 * B_A + 1) + 7)) *
      (4 + 2 * (k + 1) ^ 2 *
        (4 + d * (arithCircuitBitComplexity (adjoinRootBitComplexity hA) cΦ + 1))) + 5
    (ofDivPair pair.1 (pair.2.mapInputs Fin.castSucc)).size ≤
        2 * ((C * C + C) * (1 + R * (2 * S_entry + 2)) + (17 * C ^ 4 + 25)) +
          d * (D + d + 5) + d + 5 ∧
      arithDivCircuitBitComplexity ratBitComplexity
          (ofDivPair pair.1 (pair.2.mapInputs Fin.castSucc)) ≤
        2 * ((C * C + C) * (4 + R * (2 * B_entry + 2)) + (30 * C ^ 4 + 45)) +
          8 * (d * (D + d + 5) + d + 4) + 1 := by
  intro pair C R S_entry B_entry
  have hbit0 : adjoinRootBitComplexity hA 0 = 3 := by
    have h0 : (0 : AdjoinRoot A) = AdjoinRoot.of A 0 := (map_zero (AdjoinRoot.of A)).symm
    rw [h0, adjoinRootBitComplexity_of hA (by omega), ratBitComplexity_zero]
  have hbit1 : adjoinRootBitComplexity hA 1 = 3 := by
    have h1 : (1 : AdjoinRoot A) = AdjoinRoot.of A 1 := (map_one (AdjoinRoot.of A)).symm
    rw [h1, adjoinRootBitComplexity_of hA (by omega), ratBitComplexity_one]
  have hq0 : ratBitComplexity 0 = 3 := ratBitComplexity_zero
  have hq1 : ratBitComplexity 1 = 3 := ratBitComplexity_one
  have hqm1 : ratBitComplexity (-1) = 3 := by rw [ratBitComplexity_neg, ratBitComplexity_one]
  let M := minPolyMatCircuitsRat hA hpos d D k cΦ
  let b := minPolyRhsCircuitsRat hA hpos d k cΦ
  have hM_sz : ∀ row col, (M row col).size ≤ S_entry := by
    intro row col
    dsimp only [M, minPolyMatCircuitsRat]
    split_ifs with hjm
    · rw [size_selectOutputCircuit]
      let cComp := selectOutputCircuit
        (homogenizeCircuit k (powCircuit cΦ (finProdFinEquiv.symm col).1.val))
        ⟨(finProdFinEquiv.symm row).1.val - (finProdFinEquiv.symm col).2.val, by omega⟩
      have h1 := (expandAdjoinRootCircuit_spec hA hr hpos hB_A cComp).2.1
      have h2 := size_homogenizeCircuit_le k (powCircuit cΦ (finProdFinEquiv.symm col).1.val)
      have h3 : (powCircuit cΦ (finProdFinEquiv.symm col).1.val).size ≤ 1 + d * (cΦ.size + 1) := by
        rw [size_powCircuit]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (finProdFinEquiv.symm col).1.isLt.le) 1
      have h4 : cComp.size ≤ 1 + 2 * (k + 1) ^ 2 * (1 + d * (cΦ.size + 1)) := by
        dsimp only [cComp]
        rw [size_selectOutputCircuit]
        exact h2.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h3) 1)
      have h5 : 1 + r * (4 * r ^ 2 + 1) * cComp.size ≤
          1 + r * (4 * r ^ 2 + 1) * (1 + 2 * (k + 1) ^ 2 * (1 + d * (cΦ.size + 1))) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ h4) 1
      exact (h1.trans h5).trans (by omega)
    · simp only [size_mkConstCircuit]; omega
  have hb_sz : ∀ row, (b row).size ≤ S_entry := by
    intro row
    dsimp only [b, minPolyRhsCircuitsRat]
    rw [size_negCircuit, size_selectOutputCircuit]
    let cComp := selectOutputCircuit (homogenizeCircuit k (powCircuit cΦ d))
      (finProdFinEquiv.symm row).1
    have h1 := (expandAdjoinRootCircuit_spec hA hr hpos hB_A cComp).2.1
    have h2 : cComp.size ≤ 1 + 2 * (k + 1) ^ 2 * (1 + d * (cΦ.size + 1)) := by
      dsimp only [cComp]
      rw [size_selectOutputCircuit, ← size_powCircuit cΦ d]
      exact size_homogenizeCircuit_le k (powCircuit cΦ d)
    have h3 : 1 + r * (4 * r ^ 2 + 1) * cComp.size ≤
        1 + r * (4 * r ^ 2 + 1) * (1 + 2 * (k + 1) ^ 2 * (1 + d * (cΦ.size + 1))) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ h2) 1
    exact Nat.add_le_add_right (h1.trans h3) 2
  have hM_bit : ∀ row col, arithCircuitBitComplexity ratBitComplexity (M row col) ≤ B_entry := by
    intro row col
    dsimp only [M, minPolyMatCircuitsRat]
    split_ifs with hjm
    · rw [bit_selectOutputCircuit]
      let cComp := selectOutputCircuit
        (homogenizeCircuit k (powCircuit cΦ (finProdFinEquiv.symm col).1.val))
        ⟨(finProdFinEquiv.symm row).1.val - (finProdFinEquiv.symm col).2.val, by omega⟩
      have h1 := (expandAdjoinRootCircuit_spec hA hr hpos hB_A cComp).2.2
      have h2 := bitComplexity_homogenizeCircuit_le (adjoinRootBitComplexity hA) k
        (powCircuit cΦ (finProdFinEquiv.symm col).1.val)
      rw [hbit0, bit_powCircuit, hbit1] at h2
      have h3 : 4 + (finProdFinEquiv.symm col).1.val *
          (arithCircuitBitComplexity (adjoinRootBitComplexity hA) cΦ + 1) ≤
          4 + d * (arithCircuitBitComplexity (adjoinRootBitComplexity hA) cΦ + 1) :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ (finProdFinEquiv.symm col).1.isLt.le) 4
      have h4 : arithCircuitBitComplexity (adjoinRootBitComplexity hA) cComp ≤
          4 + 2 * (k + 1) ^ 2 *
            (4 + d * (arithCircuitBitComplexity (adjoinRootBitComplexity hA) cΦ + 1)) := by
        dsimp only [cComp]
        rw [bit_selectOutputCircuit]
        exact h2.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h3) 4)
      have h5 := h1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h4) 4)
      exact h5.trans (by omega)
    · rw [bit_mkConstCircuit, hq0]; omega
  have hb_bit : ∀ row, arithCircuitBitComplexity ratBitComplexity (b row) ≤ B_entry := by
    intro row
    dsimp only [b, minPolyRhsCircuitsRat]
    rw [bit_negCircuit, hqm1, bit_selectOutputCircuit]
    let cComp := selectOutputCircuit (homogenizeCircuit k (powCircuit cΦ d))
      (finProdFinEquiv.symm row).1
    have h1 := (expandAdjoinRootCircuit_spec hA hr hpos hB_A cComp).2.2
    have h2 : arithCircuitBitComplexity (adjoinRootBitComplexity hA) cComp ≤
        4 + 2 * (k + 1) ^ 2 *
          (4 + d * (arithCircuitBitComplexity (adjoinRootBitComplexity hA) cΦ + 1)) := by
      dsimp only [cComp]
      rw [bit_selectOutputCircuit]
      have hb2 := bitComplexity_homogenizeCircuit_le (adjoinRootBitComplexity hA) k
        (powCircuit cΦ d)
      rw [hbit0, bit_powCircuit, hbit1] at hb2
      exact hb2
    have h3 := h1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h2) 4)
    dsimp only [cComp] at h3
    dsimp only [B_entry]
    omega
  set cramer := cramerSystemCircuit (gramMatCircuit M) (transVecCircuit M b)
  obtain ⟨_, _, hcrSz, hcrBit⟩ := cramerSystemCircuit_spec (gramMatCircuit M) (transVecCircuit M b)
  change cramer.size ≤
    ∑ i : Fin C, ∑ j : Fin C, (gramMatCircuit M i j).size +
      ∑ i : Fin C, (transVecCircuit M b i).size + (17 * C ^ 4 + 25) at hcrSz
  change arithCircuitBitComplexity ratBitComplexity cramer ≤
    ∑ i : Fin C, ∑ j : Fin C, arithCircuitBitComplexity ratBitComplexity (gramMatCircuit M i j) +
      ∑ i : Fin C, arithCircuitBitComplexity ratBitComplexity (transVecCircuit M b i) +
      (30 * C ^ 4 + 45) at hcrBit
  have hcrSz' : cramer.size ≤ (C * C + C) * (1 + R * (2 * S_entry + 2)) + (17 * C ^ 4 + 25) := by
    have hA : ∑ i : Fin C, ∑ j : Fin C, (gramMatCircuit M i j).size ≤
        C * C * (1 + R * (2 * S_entry + 2)) := by
      calc ∑ i : Fin C, ∑ j : Fin C, (gramMatCircuit M i j).size
          ≤ ∑ _i : Fin C, ∑ _j : Fin C, (1 + R * (2 * S_entry + 2)) :=
            sum_le_sum fun i _ => sum_le_sum fun j _ => size_gramMatCircuit_le M hM_sz i j
        _ = C * C * (1 + R * (2 * S_entry + 2)) := by simp [sum_const, smul_eq_mul, mul_assoc]
    have hB' : ∑ i : Fin C, (transVecCircuit M b i).size ≤
        C * (1 + R * (2 * S_entry + 2)) := by
      calc ∑ i : Fin C, (transVecCircuit M b i).size
          ≤ ∑ _i : Fin C, (1 + R * (S_entry + S_entry + 2)) :=
            sum_le_sum fun i _ => size_transVecCircuit_le M b hM_sz hb_sz i
        _ = C * (1 + R * (2 * S_entry + 2)) := by
            simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, two_mul]
    have hdist : (C * C + C) * (1 + R * (2 * S_entry + 2)) =
        C * C * (1 + R * (2 * S_entry + 2)) + C * (1 + R * (2 * S_entry + 2)) := by ring
    omega
  have hcrBit' : arithCircuitBitComplexity ratBitComplexity cramer ≤
      (C * C + C) * (4 + R * (2 * B_entry + 2)) + (30 * C ^ 4 + 45) := by
    have hA : ∑ i : Fin C, ∑ j : Fin C,
          arithCircuitBitComplexity ratBitComplexity (gramMatCircuit M i j) ≤
        C * C * (4 + R * (2 * B_entry + 2)) := by
      calc ∑ i : Fin C, ∑ j : Fin C, _
          ≤ ∑ _i : Fin C, ∑ _j : Fin C, (4 + R * (2 * B_entry + 2)) :=
            sum_le_sum fun i _ => sum_le_sum fun j _ => by
              simpa [hq0] using bit_gramMatCircuit_le ratBitComplexity M hM_bit i j
        _ = C * C * (4 + R * (2 * B_entry + 2)) := by simp [sum_const, smul_eq_mul, mul_assoc]
    have hB' : ∑ i : Fin C,
          arithCircuitBitComplexity ratBitComplexity (transVecCircuit M b i) ≤
        C * (4 + R * (2 * B_entry + 2)) := by
      calc ∑ i : Fin C, _
          ≤ ∑ _i : Fin C, (4 + R * (B_entry + B_entry + 2)) :=
            sum_le_sum fun i _ => by
              simpa [hq0] using bit_transVecCircuit_le ratBitComplexity M b hM_bit hb_bit i
        _ = C * (4 + R * (2 * B_entry + 2)) := by
            simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, two_mul]
    have hdist : (C * C + C) * (4 + R * (2 * B_entry + 2)) =
        C * C * (4 + R * (2 * B_entry + 2)) + C * (4 + R * (2 * B_entry + 2)) := by ring
    omega
  obtain ⟨_, hnumSz, hnumBit⟩ := evalMonicYNumerator_spec d D cramer
  have hdenMapSz : (pair.2.mapInputs Fin.castSucc).size = cramer.size := by
    simp [pair, minPolyCircuitPairRat, size_selectOutputCircuit, cramer, M, b]
  have hdenMapBit : arithCircuitBitComplexity ratBitComplexity (pair.2.mapInputs Fin.castSucc) =
      arithCircuitBitComplexity ratBitComplexity cramer := by
    have hmap : ∀ {n₁ n₂ g : ℕ} (f : Fin n₁ → Fin n₂) (p : Program (arithSignature ℚ) n₁ g),
        (p.mapInputs f).foldl (fun acc l => acc + arithOpBit ratBitComplexity l.op) 0 =
          p.foldl (fun acc l => acc + arithOpBit ratBitComplexity l.op) 0 := by
      intro n₁ n₂ g f p
      induction p with
      | empty => rfl
      | gate p l ih => simp [Program.mapInputs, Program.foldl_gate, ih]
    exact hmap Fin.castSucc cramer.program
  refine ⟨?_, ?_⟩
  · rw [size_ofDivPair, hdenMapSz]
    have h1 : pair.1.size ≤ cramer.size + d * (D + d + 5) + d + 4 := hnumSz
    omega
  · rw [arithDivCircuitBitComplexity_ofDivPair, hdenMapBit]
    have h1 : arithCircuitBitComplexity ratBitComplexity pair.1 ≤
        arithCircuitBitComplexity ratBitComplexity cramer +
          (ratBitComplexity 0 + ratBitComplexity 1 + 2) * (d * (D + d + 5) + d + 4) :=
      hnumBit ratBitComplexity
    rw [hq0, hq1] at h1
    omega

/-- **Correctness of `minPolyCircuitPairRat`** (`lem:approx-root-minpoly`, rational-base form for
Algorithm 1): if `G ∈ ℚ[x, y]` is monic and irreducible of `y`-degree `d ≥ 1` and `x`-degree `≤ D`,
and `G(x, cΦ(x)) ∈ ⟨x⟩^{k+1}` with `2 * d * D ≤ k`, then `minPolyCircuitPairRat` outputs a division
circuit over `ℚ` computing `G(x, y)` whose denominator depends only on `x`. -/
theorem minPolyCircuitPairRat_correct {A : Polynomial ℚ} (hA : A.Monic) [Fact (Irreducible A)]
    {r : ℕ} (hr : A.natDegree = r) (hpos : 1 ≤ r) {n d D k : ℕ}
    (cΦ : Circuit (arithSignature (AdjoinRoot A)) n 1)
    {G : MvPolynomial (Fin (n + 1)) ℚ}
    (hGmon : (lastVariableEquiv ℚ n G).Monic) (hGirr : Irreducible G)
    (hGdy : G.degreeOf (Fin.last n) = d) (hd : 1 ≤ d)
    (hGx : ∀ i, ((lastVariableEquiv ℚ n G).coeff i).totalDegree ≤ D)
    (hGvan : aeval (Fin.snoc X (cΦ.polynomial 0)) (MvPolynomial.map (AdjoinRoot.of A) G) ∈
      (idealOfVars (Fin n) (AdjoinRoot A)) ^ (k + 1))
    (hk : 2 * d * D ≤ k) :
    let pair := minPolyCircuitPairRat hA hpos d D k cΦ
    ComputesPoly (ofDivPair pair.1 (pair.2.mapInputs Fin.castSucc)) G := by
  intro pair
  let Mcirc := minPolyMatCircuitsRat hA hpos d D k cΦ
  let bcirc := minPolyRhsCircuitsRat hA hpos d k cΦ
  let M : Matrix (Fin ((k + 1) * r)) (Fin (d * (D + 1))) (MvPolynomial (Fin n) ℚ) :=
    Matrix.of fun row col => (Mcirc row col).polynomial 0
  let b : Fin ((k + 1) * r) → MvPolynomial (Fin n) ℚ := fun row => (bcirc row).polynomial 0
  let φ := cΦ.polynomial 0
  have hcoord : ∀ (e : ℕ) (ℓ : Fin (k + 1)),
      homogeneousComponent ℓ.val (φ ^ e) =
        ∑ t : Fin r, C (AdjoinRoot.root A ^ t.val) *
          MvPolynomial.map (AdjoinRoot.of A)
            ((expandAdjoinRootCircuit hA hpos
              (selectOutputCircuit (homogenizeCircuit k (powCircuit cΦ e)) ℓ)).polynomial t) := by
    intro e ℓ
    have h1 := (expandAdjoinRootCircuit_spec hA hr hpos (le_refl (polyBitComplexity A))
      (selectOutputCircuit (homogenizeCircuit k (powCircuit cΦ e)) ℓ)).1
    rw [polynomial_selectOutputCircuit, polynomial_homogenizeCircuit, polynomial_powCircuit] at h1
    exact h1
  have hMsum : ∀ (m : Fin (k + 1)) (i : Fin d) (j : Fin (D + 1)),
      ∑ t : Fin r, C (AdjoinRoot.root A ^ t.val) *
        MvPolynomial.map (AdjoinRoot.of A) (M (finProdFinEquiv (m, t)) (finProdFinEquiv (i, j))) =
      if j.val ≤ m.val then homogeneousComponent (m.val - j.val) (φ ^ i.val) else 0 := by
    intro m i j
    split_ifs with hjm
    · rw [hcoord i.val ⟨m.val - j.val, by omega⟩]
      refine sum_congr rfl fun t _ => ?_
      congr 2
      simp only [M, Matrix.of_apply, Mcirc, minPolyMatCircuitsRat, Equiv.symm_apply_apply,
        hjm, ↓reduceDIte, polynomial_selectOutputCircuit]
    · refine sum_eq_zero fun t _ => ?_
      have h0 : M (finProdFinEquiv (m, t)) (finProdFinEquiv (i, j)) = 0 := by
        simp only [M, Matrix.of_apply, Mcirc, minPolyMatCircuitsRat, Equiv.symm_apply_apply,
          hjm, ↓reduceDIte, polynomial_mkConstCircuit, map_zero]
      rw [h0, map_zero, mul_zero]
  have hbsum : ∀ m : Fin (k + 1),
      ∑ t : Fin r, C (AdjoinRoot.root A ^ t.val) *
        MvPolynomial.map (AdjoinRoot.of A) (b (finProdFinEquiv (m, t))) =
      -(homogeneousComponent m.val (φ ^ d)) := by
    intro m
    rw [hcoord d m, ← Finset.sum_neg_distrib]
    refine sum_congr rfl fun t _ => ?_
    have hbval : b (finProdFinEquiv (m, t)) =
        -((expandAdjoinRootCircuit hA hpos
          (selectOutputCircuit (homogenizeCircuit k (powCircuit cΦ d)) m)).polynomial t) := by
      simp only [b, bcirc, minPolyRhsCircuitsRat, Equiv.symm_apply_apply, polynomial_negCircuit,
        polynomial_selectOutputCircuit]
    rw [hbval, map_neg, mul_neg]
  -- Step 1: `M` has full column rank over `ℚ(x)`, so `(Mᵀ * M).det ≠ 0`.
  have hker : ∀ w : Fin (d * (D + 1)) → MvPolynomial (Fin n) ℚ, M *ᵥ w = 0 → w = 0 := by
    intro w hMw
    let w2 : Fin d → Fin (D + 1) → MvPolynomial (Fin n) ℚ :=
      fun i j => w (finProdFinEquiv (i, j))
    have hvan : ∀ m : Fin (k + 1),
        ∑ i : Fin d, ∑ j : Fin (D + 1),
          (if j.val ≤ m.val then homogeneousComponent (m.val - j.val) (φ ^ i.val) else 0) *
            MvPolynomial.map (AdjoinRoot.of A) (w2 i j) = 0 := by
      intro m
      have hrow0 : ∀ t : Fin r,
          ∑ i : Fin d, ∑ j : Fin (D + 1),
            M (finProdFinEquiv (m, t)) (finProdFinEquiv (i, j)) * w2 i j = 0 := by
        intro t
        have h1 := congrFun hMw (finProdFinEquiv (m, t))
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h1
        rw [← h1, ← Fintype.sum_prod_type']
        exact Fintype.sum_equiv finProdFinEquiv _ _ fun _ => rfl
      have hsumt : ∑ t : Fin r, C (AdjoinRoot.root A ^ t.val) *
          MvPolynomial.map (AdjoinRoot.of A)
            (∑ i : Fin d, ∑ j : Fin (D + 1),
              M (finProdFinEquiv (m, t)) (finProdFinEquiv (i, j)) * w2 i j) = 0 :=
        sum_eq_zero fun t _ => by rw [hrow0 t, map_zero, mul_zero]
      have hswap :
          ∑ i : Fin d, ∑ j : Fin (D + 1),
            (if j.val ≤ m.val then homogeneousComponent (m.val - j.val) (φ ^ i.val) else 0) *
              MvPolynomial.map (AdjoinRoot.of A) (w2 i j) =
          ∑ t : Fin r, C (AdjoinRoot.root A ^ t.val) *
            MvPolynomial.map (AdjoinRoot.of A)
              (∑ i : Fin d, ∑ j : Fin (D + 1),
                M (finProdFinEquiv (m, t)) (finProdFinEquiv (i, j)) * w2 i j) := by
        have hR : ∑ t : Fin r, C (AdjoinRoot.root A ^ t.val) *
              MvPolynomial.map (AdjoinRoot.of A)
                (∑ i : Fin d, ∑ j : Fin (D + 1),
                  M (finProdFinEquiv (m, t)) (finProdFinEquiv (i, j)) * w2 i j) =
            ∑ t : Fin r, ∑ i : Fin d, ∑ j : Fin (D + 1),
              C (AdjoinRoot.root A ^ t.val) *
                (MvPolynomial.map (AdjoinRoot.of A)
                  (M (finProdFinEquiv (m, t)) (finProdFinEquiv (i, j))) *
                  MvPolynomial.map (AdjoinRoot.of A) (w2 i j)) := by
          simp_rw [map_sum, map_mul, Finset.mul_sum]
        rw [hR]
        conv_rhs => rw [Finset.sum_comm]
        refine sum_congr rfl fun i _ => ?_
        conv_rhs => rw [Finset.sum_comm]
        refine sum_congr rfl fun j _ => ?_
        rw [← hMsum m i j, Finset.sum_mul]
        refine sum_congr rfl fun t _ => by ring
      exact hswap.trans hsumt
    have hw2 := eq_zero_of_scaleT_vanishes_lt_degY (AdjoinRoot.of A) hGmon hGirr hGdy hd hGx
      hGvan hk w2 hvan
    funext col
    rw [← Equiv.apply_symm_apply finProdFinEquiv col]
    exact hw2 (finProdFinEquiv.symm col).1 (finProdFinEquiv.symm col).2
  have hrank := rank_eq_cols_of_poly_ker_eq_zero M hker
  have hdet_ne : (M.transpose * M).det ≠ 0 := det_transpose_mul_self_rat_ne_zero M hrank
  -- Step 2: True coefficient vector `zG` of `G` satisfies `M *ᵥ zG = b`.
  let zG : Fin (d * (D + 1)) → MvPolynomial (Fin n) ℚ := fun col =>
    let ij := finProdFinEquiv.symm col
    homogeneousComponent ij.2.val ((lastVariableEquiv ℚ n G).coeff ij.1.val)
  have hzG_apply : ∀ (i : Fin d) (j : Fin (D + 1)),
      zG (finProdFinEquiv (i, j)) =
        homogeneousComponent j.val ((lastVariableEquiv ℚ n G).coeff i.val) := fun i j => by
    dsimp only [zG]; rw [Equiv.symm_apply_apply]
  have hG_expand : G = X (Fin.last n) ^ d +
      ∑ i : Fin d,
        (∑ j : Fin (D + 1), rename Fin.castSucc (zG (finProdFinEquiv (i, j)))) *
          X (Fin.last n) ^ i.val := by
    simp_rw [hzG_apply]
    exact mvPoly_eq_X_pow_add_sum_hom hGmon hGdy hGx
  have hMzG : M *ᵥ zG = b := by
    have hrow : ∀ m : Fin (k + 1),
        (fun t : Fin r => (M *ᵥ zG) (finProdFinEquiv (m, t))) =
          (fun t : Fin r => b (finProdFinEquiv (m, t))) := by
      intro m
      apply eq_of_sum_root_pow_mul_map_eq hA hr
      rw [hbsum m]
      have hLHS : ∑ t : Fin r, C (AdjoinRoot.root A ^ t.val) *
            MvPolynomial.map (AdjoinRoot.of A) ((M *ᵥ zG) (finProdFinEquiv (m, t))) =
          ∑ i : Fin d, ∑ j : Fin (D + 1),
            (if j.val ≤ m.val then homogeneousComponent (m.val - j.val) (φ ^ i.val) else 0) *
              MvPolynomial.map (AdjoinRoot.of A) (zG (finProdFinEquiv (i, j))) := by
        simp only [Matrix.mulVec, dotProduct]
        have hreidx : ∀ t : Fin r,
            ∑ col : Fin (d * (D + 1)), M (finProdFinEquiv (m, t)) col * zG col =
              ∑ i : Fin d, ∑ j : Fin (D + 1),
                M (finProdFinEquiv (m, t)) (finProdFinEquiv (i, j)) *
                  zG (finProdFinEquiv (i, j)) := fun t => by
          rw [← Fintype.sum_prod_type']
          exact (Fintype.sum_equiv finProdFinEquiv _ _ fun _ => rfl).symm
        simp_rw [hreidx, map_sum, map_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine sum_congr rfl fun j _ => ?_
        rw [← hMsum m i j, Finset.sum_mul]
        refine sum_congr rfl fun t _ => by ring
      rw [hLHS]
      have hhom0 : homogeneousComponent m.val
          (aeval (Fin.snoc X φ) (MvPolynomial.map (AdjoinRoot.of A) G)) = 0 := by
        ext s
        rw [coeff_homogeneousComponent]
        split_ifs with hs
        · exact (mem_idealOfVars_pow_iff (k + 1) _).1 hGvan s (by omega)
        · simp
      have hGev : aeval (Fin.snoc X φ) (MvPolynomial.map (AdjoinRoot.of A) G) =
          φ ^ d + ∑ i : Fin d, ∑ j : Fin (D + 1),
            MvPolynomial.map (AdjoinRoot.of A) (zG (finProdFinEquiv (i, j))) * φ ^ i.val := by
        conv_lhs => rw [hG_expand]
        simp only [map_add, map_pow, map_X, map_sum, map_mul, aeval_X, Fin.snoc_last,
          Finset.sum_mul]
        congr 1
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        congr 1
        rw [map_rename, aeval_rename]
        have hcomp : (Fin.snoc (X : Fin n → MvPolynomial (Fin n) (AdjoinRoot A)) φ) ∘ Fin.castSucc =
            X := funext fun l => Fin.snoc_castSucc _ _ _
        rw [hcomp, aeval_X_left_apply]
      rw [hGev, map_add, map_sum] at hhom0
      have hsum_hom : ∑ i : Fin d, homogeneousComponent m.val
            (∑ j : Fin (D + 1),
              MvPolynomial.map (AdjoinRoot.of A) (zG (finProdFinEquiv (i, j))) * φ ^ i.val) =
          ∑ i : Fin d, ∑ j : Fin (D + 1),
            (if j.val ≤ m.val then homogeneousComponent (m.val - j.val) (φ ^ i.val) else 0) *
              MvPolynomial.map (AdjoinRoot.of A) (zG (finProdFinEquiv (i, j))) := by
        refine sum_congr rfl fun i _ => ?_
        rw [map_sum]
        refine sum_congr rfl fun j _ => ?_
        have hhom_z :
            (MvPolynomial.map (AdjoinRoot.of A) (zG (finProdFinEquiv (i, j)))).IsHomogeneous
              j.val := by
          rw [hzG_apply]
          exact (homogeneousComponent_isHomogeneous j.val _).map (AdjoinRoot.of A)
        rw [homogeneousComponent_mul_of_isHomogeneous hhom_z m.val]
        split_ifs <;> ring
      rw [hsum_hom] at hhom0
      exact eq_neg_of_add_eq_zero_right hhom0
    funext row
    rw [← Equiv.apply_symm_apply finProdFinEquiv row]
    exact congrFun (hrow (finProdFinEquiv.symm row).1) (finProdFinEquiv.symm row).2
  -- Step 3: Solve `(Mᵀ * M) *ᵥ zG = Mᵀ *ᵥ b` via Cramer's rule and assemble `ofDivPair`.
  let GMat := gramMatCircuit Mcirc
  let GVec := transVecCircuit Mcirc bcirc
  let cramer := cramerSystemCircuit GMat GVec
  obtain ⟨hcr0, hcrS, _, _⟩ := cramerSystemCircuit_spec GMat GVec
  have hGM_eq : (Matrix.of fun i j => (GMat i j).polynomial 0) = M.transpose * M :=
    Matrix.ext fun i j => polynomial_gramMatCircuit Mcirc i j
  have hGV_eq : (fun i => (GVec i).polynomial 0) = M.transpose *ᵥ b :=
    funext fun i => polynomial_transVecCircuit Mcirc bcirc i
  have hcr0' : cramer.polynomial 0 = (M.transpose * M).det := by rw [hcr0, hGM_eq]
  have hcrS' : ∀ col : Fin (d * (D + 1)),
      cramer.polynomial col.succ = (M.transpose * M).det * zG col := by
    intro col
    rw [hcrS col, hGM_eq, hGV_eq, ← hMzG, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  rw [computesPoly_ofDivPair_iff]
  have hdenMap : (pair.2.mapInputs Fin.castSucc).polynomial 0 =
      rename Fin.castSucc ((M.transpose * M).det) := by
    rw [Circuit.polynomial, Circuit.eval_mapInputs]
    have h1 := Circuit.aeval_polynomial_mvPolynomial pair.2 (X ∘ Fin.castSucc) 0
    rw [← rename_eq_aeval (R := ℚ)] at h1
    rw [← h1]
    change rename Fin.castSucc (cramer.polynomial 0) = _
    rw [hcr0']
  refine ⟨?_, ?_⟩
  · rw [hdenMap]
    intro h0
    exact hdet_ne (rename_injective Fin.castSucc (Fin.castSucc_injective n)
      (h0.trans (map_zero _).symm))
  · rw [hdenMap]
    obtain ⟨hnumEq, _, _⟩ := evalMonicYNumerator_spec d D cramer
    change (evalMonicYNumerator d D cramer).polynomial 0 = _
    rw [hnumEq, hcr0']
    simp_rw [hcrS', map_mul]
    conv_rhs => rw [hG_expand, mul_add, Finset.mul_sum]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum, mul_assoc]

end Papers.arxiv_2403_01965

end
