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

public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.Defs
public import CslibFrontier.Computability.Circuit.Arithmetic.SigmaPi
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Papers.arxiv_2403_01965.AlgebraPrelims
public import Papers.arxiv_2403_01965.BaseFieldCircuit
public import Papers.arxiv_2403_01965.BitComplexityBounds
public import Papers.arxiv_2403_01965.Defs
public import Papers.arxiv_2403_01965.HittingSetAndLLL
public import Papers.arxiv_2403_01965.MinPolyCircuit
public import Papers.arxiv_2403_01965.NewtonIteration
public import Papers.arxiv_2403_01965.PseudoResultant
public import Papers.arxiv_2403_01965.StartingPoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algorithm 1: Candidate List for Multiplicity-One Irreducible Factors (`arXiv:2403.01965`, §5.1)

This module formalizes **Algorithm 1** (`algo:multiplicity-one-irreducible-factors`, L406–453),
the **Base-Field Remark** (L456–458, realized directly via `minPolyCircuitPairRat` over `ℚ`), and
**Theorem 3.2** (`thm:analysis-of-algorithm-for-multiplicity-one-factors`, L465–482):

- `shiftVecCircuit`, `shiftPrefixPair`: prefix translation `x ↦ x - a` preserving the `x`-only
  denominator structure `(num(x, y), den(x))`.
- `candidateListMultOnePairs`, `candidateListMultOne`: deterministic finite candidate list
  combining the constant-depth hitting set `H₁`, univariate factorization `monicIrredFactors`,
  Newton iteration `newtonApproxRootCircuit`, and the rational-base minimal-polynomial solver
  `minPolyCircuitPairRat`.
- `analysis_algorithm_multiplicity_one_pairs` & `analysis_algorithm_multiplicity_one_factors`:
  explicit polynomial size and bit-complexity bounds on every candidate circuit, subexponential
  list cardinality bound, and completeness for every monic-in-`y` multiplicity-1 irreducible
  factor (covering both `g(x, 0) ≠ 0` via `starting_point_for_newton_iteration` and `g(x, 0) = 0`
  via `starting_point_of_zero_const_factor`).
-/

public section

namespace Papers.arxiv_2403_01965

open Cslib.Circuits Cslib.Circuits.Arithmetic Finset MvPolynomial

universe u

/-! ### Prefix shift circuits and ideal-power unit cancellation -/

/-- Translate all `n` inputs `x_i ↦ x_i + v_i` in a division-free `n`-variable circuit `c`. -/
def shiftVecCircuit {K : Type u} {n : ℕ} (v : Fin n → K)
    (c : Circuit (arithSignature K) n 1) : Circuit (arithSignature K) n 1 :=
  c.comp (Circuit.pi fun i : Fin n => mkAddCircuit (mkInputCircuit i) (mkConstCircuit n (v i)))

theorem polynomial_shiftVecCircuit {K : Type u} [CommSemiring K] {n : ℕ} (v : Fin n → K)
    (c : Circuit (arithSignature K) n 1) :
    (shiftVecCircuit v c).polynomial 0 = shift v (c.polynomial 0) := by
  rw [shiftVecCircuit, Circuit.polynomial, Circuit.eval_comp,
    ← Circuit.aeval_polynomial_mvPolynomial, shift]
  congr 2
  funext i
  rw [Circuit.eval_pi]
  dsimp only
  change (mkAddCircuit (mkInputCircuit i) (mkConstCircuit n (v i))).polynomial 0 = _
  rw [polynomial_mkAddCircuit, polynomial_mkInputCircuit, polynomial_mkConstCircuit]

theorem size_shiftVecCircuit {K : Type u} {n : ℕ} (v : Fin n → K)
    (c : Circuit (arithSignature K) n 1) :
    (shiftVecCircuit v c).size = 2 * n + c.size := by
  rw [shiftVecCircuit, Circuit.size_comp, Circuit.size_pi]
  simp only [size_mkAddCircuit, size_mkInputCircuit, size_mkConstCircuit, zero_add,
    sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

theorem bit_shiftVecCircuit {K : Type u} (bit : K → ℕ) {n : ℕ} (v : Fin n → K)
    (c : Circuit (arithSignature K) n 1) :
    arithCircuitBitComplexity bit (shiftVecCircuit v c) =
      (∑ i : Fin n, (bit (v i) + 2)) + arithCircuitBitComplexity bit c := by
  rw [shiftVecCircuit, arithCircuitBitComplexity_comp, arithCircuitBitComplexity_pi]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [bit_mkAddCircuit, bit_mkInputCircuit, bit_mkConstCircuit]
  omega

/-- Translate the prefix variables `x_i ↦ x_i + v_i` in a `(num(x, y), den(x))` circuit pair,
keeping `den` independent of `y`. -/
def shiftPrefixPair {K : Type u} {n : ℕ} (v : Fin n → K)
    (p : Circuit (arithSignature K) (n + 1) 1 × Circuit (arithSignature K) n 1) :
    Circuit (arithSignature K) (n + 1) 1 × Circuit (arithSignature K) n 1 :=
  (shiftPrefixArithCircuit v p.1, shiftVecCircuit v p.2)

private theorem rename_castSucc_shift {K : Type*} [CommRing K] {n : ℕ} (v : Fin n → K)
    (p : MvPolynomial (Fin n) K) :
    rename Fin.castSucc (shift v p) = shift (Fin.snoc v 0) (rename Fin.castSucc p) := by
  have h : (rename Fin.castSucc).comp (shift v) =
      (shift (Fin.snoc v 0)).comp (rename Fin.castSucc) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [shift, Fin.snoc_castSucc]
  exact AlgHom.congr_fun h p

private theorem shift_snoc_zero_eq_aeval {K : Type*} [CommRing K] {n : ℕ} (v : Fin n → K)
    (p : MvPolynomial (Fin (n + 1)) K) :
    aeval (Fin.snoc (fun i => X i.castSucc + C (v i)) (X (Fin.last n))) p =
      shift (Fin.snoc v 0) p := by
  rw [shift]
  congr 2
  funext i
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simp [Fin.snoc_last]
  · simp [Fin.snoc_castSucc]

private theorem shift_neg_shift {K : Type*} [CommRing K] {σ : Type*} (v : σ → K)
    (p : MvPolynomial σ K) : shift (-v) (shift v p) = p := by
  have h : (shift (-v)).comp (shift v) = AlgHom.id K (MvPolynomial σ K) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [shift]
  exact AlgHom.congr_fun h p

private theorem shift_injective {K : Type*} [CommRing K] {σ : Type*} (v : σ → K) :
    Function.Injective (shift v : MvPolynomial σ K → MvPolynomial σ K) :=
  Function.LeftInverse.injective (shift_neg_shift v)

theorem computesPoly_shiftPrefixPair {K : Type u} [Field K] {n : ℕ} (v : Fin n → K)
    {p : Circuit (arithSignature K) (n + 1) 1 × Circuit (arithSignature K) n 1}
    {G : MvPolynomial (Fin (n + 1)) K}
    (hp : ComputesPoly (ofDivPair p.1 (p.2.mapInputs Fin.castSucc)) G) :
    ComputesPoly
      (ofDivPair (shiftPrefixPair v p).1 ((shiftPrefixPair v p).2.mapInputs Fin.castSucc))
      (shift (Fin.snoc v 0) G) := by
  rw [computesPoly_ofDivPair_iff] at hp ⊢
  obtain ⟨hden_ne, hnum_eq⟩ := hp
  have hmap_poly : ∀ c : Circuit (arithSignature K) n 1,
      (c.mapInputs Fin.castSucc).polynomial 0 = rename Fin.castSucc (c.polynomial 0) := by
    intro c
    rw [Circuit.polynomial, Circuit.eval_mapInputs]
    have h1 := Circuit.aeval_polynomial_mvPolynomial c (X ∘ Fin.castSucc) 0
    rw [← rename_eq_aeval (R := K)] at h1
    exact h1.symm
  rw [hmap_poly] at hden_ne hnum_eq ⊢
  dsimp only [shiftPrefixPair]
  rw [polynomial_shiftPrefixArithCircuit, shift_snoc_zero_eq_aeval, polynomial_shiftVecCircuit,
    rename_castSucc_shift]
  refine ⟨?_, ?_⟩
  · intro h0
    exact hden_ne (shift_injective (Fin.snoc v 0) (h0.trans (map_zero _).symm))
  · rw [hnum_eq, map_mul]

theorem size_shiftPrefixPair {K : Type u} [CommSemiring K] {n : ℕ} (v : Fin n → K)
    (p : Circuit (arithSignature K) (n + 1) 1 × Circuit (arithSignature K) n 1) :
    (ofDivPair (shiftPrefixPair v p).1 ((shiftPrefixPair v p).2.mapInputs Fin.castSucc)).size =
      (ofDivPair p.1 (p.2.mapInputs Fin.castSucc)).size + 4 * n := by
  have hsz : ∀ c : Circuit (arithSignature K) n 1, (c.mapInputs Fin.castSucc).size = c.size :=
    fun _ => rfl
  simp only [shiftPrefixPair, size_ofDivPair, hsz,
    size_shiftPrefixArithCircuit, size_shiftVecCircuit]
  omega

theorem bit_shiftPrefixPair {K : Type u} [CommSemiring K] (bit : K → ℕ) {n : ℕ} (v : Fin n → K)
    (p : Circuit (arithSignature K) (n + 1) 1 × Circuit (arithSignature K) n 1) :
    arithDivCircuitBitComplexity bit
        (ofDivPair (shiftPrefixPair v p).1 ((shiftPrefixPair v p).2.mapInputs Fin.castSucc)) =
      arithDivCircuitBitComplexity bit (ofDivPair p.1 (p.2.mapInputs Fin.castSucc)) +
        2 * ∑ i : Fin n, (bit (v i) + 2) := by
  have hmap_bit : ∀ c : Circuit (arithSignature K) n 1,
      arithCircuitBitComplexity bit (c.mapInputs Fin.castSucc) =
        arithCircuitBitComplexity bit c := by
    intro c
    have hprog : ∀ {n₁ n₂ g : ℕ} (f : Fin n₁ → Fin n₂) (pr : Program (arithSignature K) n₁ g),
        (pr.mapInputs f).foldl (fun acc l => acc + arithOpBit bit l.op) 0 =
          pr.foldl (fun acc l => acc + arithOpBit bit l.op) 0 := by
      intro n₁ n₂ g f pr
      induction pr with
      | empty => rfl
      | gate pr l ih => simp [Program.mapInputs, Program.foldl_gate, ih]
    exact hprog Fin.castSucc c.program
  simp only [shiftPrefixPair, arithDivCircuitBitComplexity_ofDivPair, hmap_bit,
    arithCircuitBitComplexity_shiftPrefixArithCircuit, bit_shiftVecCircuit]
  omega

/-- Unit cancellation modulo powers of the maximal ideal `⟨x_1, …, x_n⟩`: if `P * Q ∈ ⟨x⟩^{k+1}`
and `Q(0) ≠ 0`, then `P ∈ ⟨x⟩^{k+1}`. -/
theorem mem_idealOfVars_pow_of_mul_unit {K : Type*} [Field K] {n k : ℕ}
    {P Q : MvPolynomial (Fin n) K}
    (hPQ : P * Q ∈ (idealOfVars (Fin n) K) ^ (k + 1))
    (hQ0 : constantCoeff Q ≠ 0) :
    P ∈ (idealOfVars (Fin n) K) ^ (k + 1) := by
  rw [mem_idealOfVars_pow_iff] at hPQ ⊢
  suffices h : ∀ m : ℕ, m < k + 1 → ∀ s : Fin n →₀ ℕ, s.degree = m → P.coeff s = 0 by
    intro s hs; exact h s.degree hs s rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm s hsm
    have h0 : (P * Q).coeff s = 0 := hPQ s (hsm.symm ▸ hm)
    rw [coeff_mul] at h0
    have hsingle : ∑ x ∈ antidiagonal s, P.coeff x.1 * Q.coeff x.2 = P.coeff s * Q.coeff 0 := by
      rw [Finset.sum_eq_single (s, 0)]
      · intro x hx hne
        have hadd : x.1 + x.2 = s := mem_antidiagonal.1 hx
        have hx2_ne : x.2 ≠ 0 := by
          intro h2
          exact hne (Prod.ext (by simpa [h2] using hadd) h2)
        have hx2_pos : 0 < x.2.degree := by
          obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 hx2_ne
          have hpos : 0 < x.2 i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hi)
          have hle : x.2 i ≤ x.2.degree := by
            rw [Finsupp.degree]
            exact Finset.single_le_sum (f := fun j => x.2 j) (fun _ _ => Nat.zero_le _) hi
          omega
        have hx1_lt : x.1.degree < m := by
          have hdeg : x.1.degree + x.2.degree = s.degree := by rw [← map_add, hadd]
          omega
        rw [ih x.1.degree hx1_lt (by omega) x.1 rfl, zero_mul]
      · intro hnot
        exact absurd (mem_antidiagonal.2 (add_zero s)) hnot
    rw [hsingle, ← constantCoeff_eq] at h0
    exact (mul_eq_zero.1 h0).resolve_right hQ0

/-! ### Explicit polynomial size and bit-complexity bounds for Algorithm 1 -/

/-- Explicit polynomial upper bound on the circuit size of every candidate output by Algorithm 1. -/
def multOneSizeBound (n s D : ℕ) : ℕ :=
  let C := D * (D + 1)
  let k := 2 * D ^ 2
  let R := (k + 1) * D
  let S_Φ := 1 + k * (2 * n + 4 * s + 3)
  let S_entry := 1 + D * (4 * D ^ 2 + 1) * (1 + 2 * (k + 1) ^ 2 * (1 + D * (S_Φ + 1))) + 2
  2 * ((C * C + C) * (1 + R * (2 * S_entry + 2)) + (17 * C ^ 4 + 25)) +
    D * (D + D + 5) + D + 5 + 4 * n

/-- Explicit polynomial upper bound on the bit-complexity of every candidate output by Algorithm 1.
-/
noncomputable def multOneBitBound (Δ Δ' : ℕ) {ε : ℝ} (hε : 0 < ε) (n s D B m : ℕ) : ℕ :=
  let M1 := paddedHittingSetDim (max Δ Δ' + 2) hε (n + 1) (11 * s * m * D ^ 5)
  let B_a := 3 * (M1 + 1) ^ 2 + 3
  let B_Fa := (D + 1) * (4 * B + 2 * (B_a + 1 + Δ) * s + 3)
  let B_A := 4 * (D + 1) ^ 2 * ((D + 2) * B_Fa + D + 2) + 3 * (D + 1)
  let B_dFa := B_Fa + (D + 1) * (D + 1)
  let B_α := D * (2 * (B_dFa + (D + 1) * (D * (2 * B_A + 1) + 4)) + 3)
  let L_M := B_α + 2 * D * (3 * B_A + 1) + 4
  let L1 := D * L_M + D
  let K := (D ^ 2 + 1) * L1
  let B_inv := D * (2 * ((D + 1) * K + D * D) + 3)
  let k := 2 * D ^ 2
  let B_Φ := (B_A + 6 + 1) + k * (n * (B_a + 2) + 8 * B + B_inv + 3)
  let C := D * (D + 1)
  let R := (k + 1) * D
  let B_entry := 4 + D * (4 + D ^ 2 * (2 * D * (3 * B_A + 1) + 7)) *
    (4 + 2 * (k + 1) ^ 2 * (4 + D * (B_Φ + 1))) + 5
  2 * ((C * C + C) * (4 + R * (2 * B_entry + 2)) + (30 * C ^ 4 + 45)) +
    8 * (D * (D + D + 5) + D + 4) + 1 + 2 * n * (B_a + 2)

/-! ### Algorithm 1 (`algo:multiplicity-one-irreducible-factors`, L406–453) -/

/-- Candidate `(num(x, y), den(x))` pair produced by Algorithm 1 for a single shift `a` and
irreducible factor `A` of `F(0, y) = f(a, y)`. -/
noncomputable def candidatePairForFactor {n : ℕ} (d D : ℕ) (F_form : SPFormula ℚ (n + 1))
    (a : Fin n → ℚ) (A : Polynomial ℚ) :
    Finset (Circuit (arithSignature ℚ) (n + 1) 1 × Circuit (arithSignature ℚ) n 1) := by
  classical
  let Fa := evalPrefixPoly a F_form.polynomial
  exact if hA : A.Monic ∧ Irreducible A ∧ 1 ≤ A.natDegree ∧
      AdjoinRoot.mk A Fa.derivative ≠ 0 then
    have : Fact (Irreducible A) := ⟨hA.2.1⟩
    let cF_shift := shiftPrefixArithCircuit a (spFormulaToCircuit F_form)
    let cF_K := mapCircuit (AdjoinRoot.of A) cF_shift
    let u : AdjoinRoot A := AdjoinRoot.root A
    let α : AdjoinRoot A := AdjoinRoot.mk A Fa.derivative
    let cΦ := newtonApproxRootCircuit cF_K u α⁻¹ (2 * D ^ 2)
    let pair := minPolyCircuitPairRat hA.1 hA.2.2.1 d D (2 * D ^ 2) cΦ
    {shiftPrefixPair (-a) pair}
  else ∅

/-- **Algorithm 1 (numerator/denominator pair form)**: outputs a finite set of rational circuit
pairs `(num(x, y), den(x))` with `x`-only denominators containing every multiplicity-1 irreducible
factor of `y`-degree `d` computable in depth `Δ'` and size `m`. -/
noncomputable def candidateListMultOnePairs (Δ Δ' : ℕ) {ε : ℝ} (hε : 0 < ε) {n : ℕ}
    (m d D : ℕ) (F_form : SPFormula ℚ (n + 1)) :
    Finset (Circuit (arithSignature ℚ) (n + 1) 1 × Circuit (arithSignature ℚ) n 1) := by
  classical
  let H1 := paddedConstantDepthHittingSet (max Δ Δ' + 2) hε (n + 1)
    (11 * F_form.nodeCount * m * D ^ 5)
  let H2 : Finset (Fin n → ℚ) := H1.image fun v => v ∘ Fin.castSucc
  exact H2.biUnion fun a =>
    (monicIrredFactors (evalPrefixPoly a F_form.polynomial)).biUnion fun A =>
      candidatePairForFactor d D F_form a A

/-- **Algorithm 1 (`algo:multiplicity-one-irreducible-factors`, L406–453)**: finite list of
division circuits over `ℚ` obtained by assembling `ofDivPair p.1 (p.2.mapInputs Fin.castSucc)` on
every pair in `candidateListMultOnePairs`. -/
noncomputable def candidateListMultOne (Δ Δ' : ℕ) {ε : ℝ} (hε : 0 < ε) {n : ℕ}
    (m d D : ℕ) (F_form : SPFormula ℚ (n + 1)) : Finset (ArithDivCircuit ℚ (n + 1)) := by
  classical
  exact (candidateListMultOnePairs Δ Δ' hε m d D F_form).image fun p =>
    ofDivPair p.1 (p.2.mapInputs Fin.castSucc)

/-! ### Correctness, size, bit-complexity, and cardinality analysis (Theorem 3.2) -/

private theorem eval_snoc_zero_shift_eq_mk {A : Polynomial ℚ} {n : ℕ} (a : Fin n → ℚ)
    (p : MvPolynomial (Fin (n + 1)) ℚ) :
    eval (Fin.snoc 0 (AdjoinRoot.root A))
        (MvPolynomial.map (AdjoinRoot.of A) (shift (Fin.snoc a 0) p)) =
      AdjoinRoot.mk A (evalPrefixPoly a p) := by
  induction p using MvPolynomial.induction_on with
  | C q =>
    simp [shift, evalPrefixPoly_eq_map, lastVariableEquiv_C, AdjoinRoot.mk_C]
  | add p₁ p₂ hp₁ hp₂ =>
    simp only [map_add, evalPrefixPoly_eq_map, Polynomial.map_add, hp₁, hp₂]
  | mul_X p₁ i hp₁ =>
    simp only [map_mul, evalPrefixPoly_mul, hp₁]
    congr 1
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simp [shift, Fin.snoc_last, evalPrefixPoly_eq_map, lastVariableEquiv_X_last, AdjoinRoot.mk_X]
    · simp [shift, Fin.snoc_castSucc, evalPrefixPoly_eq_map, lastVariableEquiv_X_castSucc,
        AdjoinRoot.mk_C]

private theorem lastVarDeriv_shift_snoc_zero {K : Type*} [CommRing K] {n : ℕ} (a : Fin n → K)
    (p : MvPolynomial (Fin (n + 1)) K) :
    lastVarDeriv (shift (Fin.snoc a 0) p) = shift (Fin.snoc a 0) (lastVarDeriv p) := by
  apply (lastVariableEquiv K n).injective
  rw [lastVariableEquiv_lastVarDeriv]
  have hcomm : ∀ q : MvPolynomial (Fin (n + 1)) K,
      lastVariableEquiv K n (shift (Fin.snoc a 0) q) =
        (lastVariableEquiv K n q).map (shift a).toRingHom := by
    intro q
    have h : (lastVariableEquiv K n).toRingHom.comp (shift (Fin.snoc a 0)).toRingHom =
        (Polynomial.mapRingHom (shift a).toRingHom).comp (lastVariableEquiv K n).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
      · simp [shift, lastVariableEquiv_C]
      · refine Fin.lastCases ?_ (fun k => ?_) i
        · simp [shift, Fin.snoc_last, lastVariableEquiv_X_last]
        · simp [shift, Fin.snoc_castSucc, lastVariableEquiv_X_castSucc]
    exact RingHom.congr_fun h q
  rw [hcomm, hcomm, lastVariableEquiv_lastVarDeriv, Polynomial.derivative_map]

private theorem lastVarDeriv_map {K L : Type*} [CommSemiring K] [CommSemiring L] (φ : K →+* L)
    {n : ℕ} (p : MvPolynomial (Fin (n + 1)) K) :
    lastVarDeriv (MvPolynomial.map φ p) = MvPolynomial.map φ (lastVarDeriv p) := by
  apply (lastVariableEquiv L n).injective
  have hcomm : ∀ q : MvPolynomial (Fin (n + 1)) K,
      lastVariableEquiv L n (MvPolynomial.map φ q) =
        (lastVariableEquiv K n q).map (MvPolynomial.map φ) := by
    intro q
    have h : (lastVariableEquiv L n).toRingHom.comp (MvPolynomial.map φ) =
        (Polynomial.mapRingHom (MvPolynomial.map φ)).comp (lastVariableEquiv K n).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
      · simp [lastVariableEquiv_C]
      · refine Fin.lastCases ?_ (fun k => ?_) i
        · simp [lastVariableEquiv_X_last]
        · simp [lastVariableEquiv_X_castSucc]
    exact RingHom.congr_fun h q
  rw [lastVariableEquiv_lastVarDeriv, hcomm, hcomm, lastVariableEquiv_lastVarDeriv,
    Polynomial.derivative_map]

private theorem lastVariableEquiv_shift_snoc_zero {K : Type*} [CommRing K] {n : ℕ} (a : Fin n → K)
    (q : MvPolynomial (Fin (n + 1)) K) :
    lastVariableEquiv K n (shift (Fin.snoc a 0) q) =
      (lastVariableEquiv K n q).map (shift a).toRingHom := by
  have h : (lastVariableEquiv K n).toRingHom.comp (shift (Fin.snoc a 0)).toRingHom =
      (Polynomial.mapRingHom (shift a).toRingHom).comp (lastVariableEquiv K n).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · simp [shift, lastVariableEquiv_C]
    · refine Fin.lastCases ?_ (fun k => ?_) i
      · simp [shift, Fin.snoc_last, lastVariableEquiv_X_last]
      · simp [shift, Fin.snoc_castSucc, lastVariableEquiv_X_castSucc]
  exact RingHom.congr_fun h q

private theorem totalDegree_sum_le {K : Type*} [CommSemiring K] {ι σ : Type*}
    (t : Finset ι) (g : ι → MvPolynomial σ K) (D : ℕ) (hg : ∀ i ∈ t, (g i).totalDegree ≤ D) :
    (∑ i ∈ t, g i).totalDegree ≤ D := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (totalDegree_add _ _).trans
      (max_le (hg a (mem_insert_self a t)) (ih fun i hi => hg i (mem_insert_of_mem hi)))

private theorem totalDegree_prod_le {K : Type*} [CommSemiring K] {ι σ : Type*}
    (t : Finset ι) (g : ι → MvPolynomial σ K) :
    (∏ i ∈ t, g i).totalDegree ≤ ∑ i ∈ t, (g i).totalDegree := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

private theorem totalDegree_pow_le {K : Type*} [CommSemiring K] {σ : Type*}
    (q : MvPolynomial σ K) (e : ℕ) : (q ^ e).totalDegree ≤ e * q.totalDegree := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add_right ih _)

private theorem totalDegree_shift_le {K : Type*} [CommRing K] {σ : Type*} (v : σ → K)
    (p : MvPolynomial σ K) : (shift v p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [shift, ← p.support_sum_monomial_coeff, map_sum]
  refine totalDegree_sum_le _ _ _ fun s hs => ?_
  rw [aeval_monomial, algebraMap_eq]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  have h1 : (s.prod fun i e => (X i + C (v i) : MvPolynomial σ K) ^ e).totalDegree ≤
      s.sum fun _ e => e := by
    rw [Finsupp.prod, Finsupp.sum]
    refine (totalDegree_prod_le _ _).trans (sum_le_sum fun i _ => ?_)
    have hlin : (X i + C (v i) : MvPolynomial σ K).totalDegree ≤ 1 :=
      (totalDegree_add _ _).trans (max_le (totalDegree_X_le i) (by simp))
    exact (totalDegree_pow_le _ _).trans (by nlinarith)
  exact h1.trans (le_totalDegree hs)

private theorem totalDegree_coeff_lastVariableEquiv_le {K : Type*} [CommSemiring K] {n : ℕ}
    (p : MvPolynomial (Fin (n + 1)) K) (i : ℕ) :
    ((lastVariableEquiv K n p).coeff i).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [← p.support_sum_monomial_coeff]
  rw [map_sum, Polynomial.finsetSum_coeff]
  refine totalDegree_sum_le _ _ _ fun s hs => ?_
  have hmon : monomial s (p.coeff s) =
      C (p.coeff s) * (∏ j : Fin n, X j.castSucc ^ s j.castSucc) *
        X (Fin.last n) ^ s (Fin.last n) := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_castSucc,
      mul_assoc]
  rw [hmon, map_mul, map_mul, map_prod, map_pow, lastVariableEquiv_C, lastVariableEquiv_X_last]
  have hprod : (∏ j : Fin n, lastVariableEquiv K n (X j.castSucc ^ s j.castSucc)) =
      Polynomial.C (∏ j : Fin n, (X j : MvPolynomial (Fin n) K) ^ s j.castSucc) := by
    rw [map_prod]
    refine prod_congr rfl fun j _ => ?_
    rw [map_pow, lastVariableEquiv_X_castSucc, map_pow]
  rw [hprod, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]
  split_ifs with hi
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    have h1 : (∏ j : Fin n, (X j : MvPolynomial (Fin n) K) ^ s j.castSucc).totalDegree ≤
        ∑ j : Fin n, s j.castSucc := by
      refine (totalDegree_prod_le _ _).trans (sum_le_sum fun j _ => ?_)
      exact (totalDegree_pow_le _ _).trans (by have := totalDegree_X_le (R := K) j; nlinarith)
    have h2 : ∑ j : Fin n, s j.castSucc ≤ s.sum fun _ e => e := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_castSucc]
      omega
    exact h1.trans (h2.trans (le_totalDegree hs))
  · simp

/-- **Core analysis of Algorithm 1 (numerator/denominator pair form)**:
proves explicit polynomial size and bit-complexity bounds on every output pair `(num, den)`,
subexponential list cardinality, and completeness for every monic-in-`y` multiplicity-1
irreducible factor `g ∣ f` of `y`-degree `d ≥ 1` computable by an `SPFormula` of depth `≤ Δ'`
and node count `≤ m`. -/
theorem analysis_algorithm_multiplicity_one_pairs (Δ Δ' : ℕ) {ε : ℝ} (hε : 0 < ε)
    {n m d D s B : ℕ} {F_form : SPFormula ℚ (n + 1)}
    (hfmon : (lastVariableEquiv ℚ n F_form.polynomial).Monic)
    (hfdeg : F_form.polynomial.totalDegree ≤ D)
    (hFΔ : F_form.productDepth ≤ Δ) (hFs : F_form.nodeCount ≤ s)
    (hFB : spFormulaBitComplexity F_form ≤ B) (hdD : d ≤ D) :
    let L := candidateListMultOnePairs Δ Δ' hε m d D F_form
    (∀ p ∈ L,
        (ofDivPair p.1 (p.2.mapInputs Fin.castSucc)).size ≤ multOneSizeBound n s D ∧
        arithDivCircuitBitComplexity ratBitComplexity
            (ofDivPair p.1 (p.2.mapInputs Fin.castSucc)) ≤
          multOneBitBound Δ Δ' hε n s D B m) ∧
      (L.card : ℝ) ≤ (D : ℝ) *
        2 ^ (((paddedHittingSetThreshold (max Δ Δ' + 2) hε + 1 + (n + 1) +
          11 * s * m * D ^ 5 : ℕ) : ℝ) ^ ε) ∧
      (∀ {g h : MvPolynomial (Fin (n + 1)) ℚ} {G_form : SPFormula ℚ (n + 1)},
        F_form.polynomial = g * h →
        (lastVariableEquiv ℚ n g).Monic →
        Irreducible g →
        ¬ g ∣ h →
        g.degreeOf (Fin.last n) = d →
        1 ≤ d →
        G_form.polynomial = g →
        G_form.productDepth ≤ Δ' →
        G_form.nodeCount ≤ m →
        ∃ p ∈ L, ComputesPoly (ofDivPair p.1 (p.2.mapInputs Fin.castSucc)) g) := by
  classical
  intro L
  let S_hit := 11 * F_form.nodeCount * m * D ^ 5
  let H1 := paddedConstantDepthHittingSet (max Δ Δ' + 2) hε (n + 1) S_hit
  let H2 : Finset (Fin n → ℚ) := H1.image fun v => v ∘ Fin.castSucc
  obtain ⟨hHit, hCardH1, hBitH1⟩ := pit_constant_depth_hitting_set (max Δ Δ' + 2) hε (n + 1) S_hit
  have hS_le : S_hit ≤ 11 * s * m * D ^ 5 := by
    dsimp only [S_hit]; gcongr
  have hM_le : paddedHittingSetDim (max Δ Δ' + 2) hε (n + 1) S_hit ≤
      paddedHittingSetDim (max Δ Δ' + 2) hε (n + 1) (11 * s * m * D ^ 5) :=
    paddedHittingSetDim_mono (max Δ Δ' + 2) hε le_rfl hS_le
  let M1 := paddedHittingSetDim (max Δ Δ' + 2) hε (n + 1) (11 * s * m * D ^ 5)
  let B_a := 3 * (M1 + 1) ^ 2 + 3
  have ha_bit : ∀ a ∈ H2, ∀ i : Fin n, ratBitComplexity (a i) ≤ B_a := by
    intro a ha i
    simp only [H2, Finset.mem_image] at ha
    obtain ⟨v, hv, rfl⟩ := ha
    have hv_b := hBitH1 v hv i.castSucc
    have hsq : (paddedHittingSetDim (max Δ Δ' + 2) hε (n + 1) S_hit + 1) ^ 2 ≤ (M1 + 1) ^ 2 :=
      Nat.pow_le_pow_left (Nat.succ_le_succ hM_le) 2
    dsimp only [B_a, Function.comp_apply]
    nlinarith
  have hFa_deg : ∀ a : Fin n → ℚ, (evalPrefixPoly a F_form.polynomial).natDegree ≤ D := fun a =>
    Polynomial.natDegree_map_le.trans
      ((natDegree_lastVariableEquiv _).le.trans ((degreeOf_le_totalDegree _ _).trans hfdeg))
  have hFa_ne : ∀ a : Fin n → ℚ, evalPrefixPoly a F_form.polynomial ≠ 0 := fun a =>
    (hfmon.map (eval a)).ne_zero
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Size and bit-complexity bounds for every pair `p ∈ L`.
    intro p hp
    dsimp only [L, candidateListMultOnePairs] at hp
    simp only [Finset.mem_biUnion] at hp
    obtain ⟨a, ha_mem, A, hA_mem, hp_cand⟩ := hp
    dsimp only [candidatePairForFactor] at hp_cand
    split_ifs at hp_cand with hA_ok
    · simp only [Finset.mem_singleton] at hp_cand
      subst hp_cand
      have : Fact (Irreducible A) := ⟨hA_ok.2.1⟩
      let Fa := evalPrefixPoly a F_form.polynomial
      let cF_shift := shiftPrefixArithCircuit a (spFormulaToCircuit F_form)
      let cF_K := mapCircuit (AdjoinRoot.of A) cF_shift
      let u : AdjoinRoot A := AdjoinRoot.root A
      let α : AdjoinRoot A := AdjoinRoot.mk A Fa.derivative
      let cΦ := newtonApproxRootCircuit cF_K u α⁻¹ (2 * D ^ 2)
      let pair := minPolyCircuitPairRat hA_ok.1 hA_ok.2.2.1 d D (2 * D ^ 2) cΦ
      have hFa_bit : polyBitComplexity Fa ≤
          (D + 1) * (4 * B + 2 * (B_a + 1 + Δ) * s + 3) :=
        polyBitComplexity_evalPrefixPoly_spFormula_le hfdeg hFs hFΔ hFB (ha_bit a ha_mem)
      let B_Fa := (D + 1) * (4 * B + 2 * (B_a + 1 + Δ) * s + 3)
      obtain ⟨hUF_all, _, _, _⟩ :=
        univariate_rational_factorization (hFa_ne a) (hFa_deg a) hFa_bit
      obtain ⟨_, _, hA_dvd, hA_bit⟩ := hUF_all A hA_mem
      let B_A := 4 * (D + 1) ^ 2 * ((D + 2) * B_Fa + D + 2) + 3 * (D + 1)
      have hr_le : A.natDegree ≤ D :=
        (Polynomial.natDegree_le_of_dvd hA_dvd (hFa_ne a)).trans (hFa_deg a)
      obtain ⟨hpair_sz, hpair_bit⟩ :=
        minPolyCircuitPairRat_size_bit hA_ok.1 rfl hA_ok.2.2.1 hA_bit d D (2 * D ^ 2) cΦ
      have hcF_sz : cF_K.size ≤ 2 * n + 4 * s := by
        dsimp only [cF_K, cF_shift]
        rw [size_mapCircuit, size_shiftPrefixArithCircuit]
        have h1 := (size_spFormulaToCircuit_le F_form).trans (Nat.mul_le_mul_left 4 hFs)
        omega
      have hcΦ_sz : cΦ.size ≤ 1 + 2 * D ^ 2 * (2 * n + 4 * s + 3) := by
        dsimp only [cΦ]
        rw [size_newtonApproxRootCircuit]
        gcongr
      have hsum_a : ∑ i : Fin n, (ratBitComplexity (-a i) + 2) ≤ n * (B_a + 2) := by
        calc ∑ i : Fin n, (ratBitComplexity (-a i) + 2)
            ≤ ∑ _i : Fin n, (B_a + 2) := sum_le_sum fun i _ => by
                rw [ratBitComplexity_neg]; have := ha_bit a ha_mem i; omega
          _ = n * (B_a + 2) := by simp [sum_const, smul_eq_mul]
      have hsum_a' : ∑ i : Fin n, (ratBitComplexity (a i) + 2) ≤ n * (B_a + 2) := by
        calc ∑ i : Fin n, (ratBitComplexity (a i) + 2)
            ≤ ∑ _i : Fin n, (B_a + 2) := sum_le_sum fun i _ => by
                have := ha_bit a ha_mem i; omega
          _ = n * (B_a + 2) := by simp [sum_const, smul_eq_mul]
      constructor
      · rw [size_shiftPrefixPair]
        dsimp only [multOneSizeBound]
        have hC_le : d * (D + 1) ≤ D * (D + 1) := Nat.mul_le_mul_right _ hdD
        have hR_le : (2 * D ^ 2 + 1) * A.natDegree ≤ (2 * D ^ 2 + 1) * D :=
          Nat.mul_le_mul_left _ hr_le
        have hSe_le :
            1 + A.natDegree * (4 * A.natDegree ^ 2 + 1) *
                (1 + 2 * (2 * D ^ 2 + 1) ^ 2 * (1 + d * (cΦ.size + 1))) + 2 ≤
              1 + D * (4 * D ^ 2 + 1) *
                (1 + 2 * (2 * D ^ 2 + 1) ^ 2 *
                  (1 + D * (1 + 2 * D ^ 2 * (2 * n + 4 * s + 3) + 1))) + 2 := by gcongr
        have h1 : (ofDivPair pair.1 (pair.2.mapInputs Fin.castSucc)).size ≤
            2 * (((D * (D + 1)) * (D * (D + 1)) + D * (D + 1)) *
              (1 + (2 * D ^ 2 + 1) * D *
                (2 * (1 + D * (4 * D ^ 2 + 1) *
                  (1 + 2 * (2 * D ^ 2 + 1) ^ 2 *
                    (1 + D * (1 + 2 * D ^ 2 * (2 * n + 4 * s + 3) + 1))) + 2) + 2)) +
              (17 * (D * (D + 1)) ^ 4 + 25)) + D * (D + D + 5) + D + 5 :=
          hpair_sz.trans (by gcongr)
        exact Nat.add_le_add_right h1 (4 * n)
      · rw [bit_shiftPrefixPair]
        have hdFa_bit : polyBitComplexity Fa.derivative ≤ B_Fa + (D + 1) * (D + 1) :=
          polyBitComplexity_derivative_le (hFa_deg a) hFa_bit
        let B_dFa := B_Fa + (D + 1) * (D + 1)
        have hα_bit : adjoinRootBitComplexity hA_ok.1 α ≤
            D * (2 * (B_dFa + (D + 1) * (D * (2 * B_A + 1) + 4)) + 3) := by
          have hddeg : Fa.derivative.natDegree ≤ D :=
            ((Polynomial.natDegree_derivative_le Fa).trans (Nat.sub_le _ _)).trans (hFa_deg a)
          have h1 := adjoinRootBitComplexity_mk_le hA_ok.1 rfl hA_ok.2.2.1 hA_bit hddeg hdFa_bit
          exact h1.trans (Nat.mul_le_mul_right _ hr_le)
        let B_α := D * (2 * (B_dFa + (D + 1) * (D * (2 * B_A + 1) + 4)) + 3)
        have hinv_bit : adjoinRootBitComplexity hA_ok.1 (-α⁻¹) ≤
            D * (2 * ((D + 1) * ((D ^ 2 + 1) * (D * (B_α + 2 * D * (3 * B_A + 1) + 4) + D)) +
              D * D) + 3) := by
          have h1 := adjoinRootBitComplexity_neg_inv_le hA_ok.1 rfl hA_ok.2.2.1 hA_bit hA_ok.2.2.2
            hα_bit
          exact h1.trans (by gcongr)
        let B_inv := D * (2 * ((D + 1) * ((D ^ 2 + 1) *
          (D * (B_α + 2 * D * (3 * B_A + 1) + 4) + D)) + D * D) + 3)
        have hu_bit : adjoinRootBitComplexity hA_ok.1 u ≤ B_A + 6 :=
          adjoinRootBitComplexity_root_le hA_ok.1 rfl hA_ok.2.2.1 hA_bit
        have hcF_bit : arithCircuitBitComplexity (adjoinRootBitComplexity hA_ok.1) cF_K ≤
            n * (B_a + 2) + 8 * B := by
          dsimp only [cF_K, cF_shift]
          rw [arithCircuitBitComplexity_mapCircuit_adjoinRoot hA_ok.1 hA_ok.2.2.1,
            arithCircuitBitComplexity_shiftPrefixArithCircuit]
          have h2 := (bitComplexity_spFormulaToCircuit_le F_form).trans
            (Nat.mul_le_mul_left 8 hFB)
          omega
        have hcΦ_bit : arithCircuitBitComplexity (adjoinRootBitComplexity hA_ok.1) cΦ ≤
            (B_A + 6 + 1) + 2 * D ^ 2 * (n * (B_a + 2) + 8 * B + B_inv + 3) := by
          dsimp only [cΦ]
          rw [bitComplexity_newtonApproxRootCircuit]
          gcongr
        let B_Φ := (B_A + 6 + 1) + 2 * D ^ 2 * (n * (B_a + 2) + 8 * B + B_inv + 3)
        dsimp only [multOneBitBound]
        have hC_le : d * (D + 1) ≤ D * (D + 1) := Nat.mul_le_mul_right _ hdD
        have hR_le : (2 * D ^ 2 + 1) * A.natDegree ≤ (2 * D ^ 2 + 1) * D :=
          Nat.mul_le_mul_left _ hr_le
        have hBe_le :
            4 + A.natDegree * (4 + A.natDegree ^ 2 * (2 * A.natDegree * (3 * B_A + 1) + 7)) *
                (4 + 2 * (2 * D ^ 2 + 1) ^ 2 *
                  (4 + d * (arithCircuitBitComplexity (adjoinRootBitComplexity hA_ok.1) cΦ + 1))) +
                5 ≤
              4 + D * (4 + D ^ 2 * (2 * D * (3 * B_A + 1) + 7)) *
                (4 + 2 * (2 * D ^ 2 + 1) ^ 2 * (4 + D * (B_Φ + 1))) + 5 := by gcongr
        have hpair_bit' : arithDivCircuitBitComplexity ratBitComplexity
              (ofDivPair pair.1 (pair.2.mapInputs Fin.castSucc)) ≤
            2 * (((D * (D + 1)) * (D * (D + 1)) + D * (D + 1)) *
              (4 + (2 * D ^ 2 + 1) * D *
                (2 * (4 + D * (4 + D ^ 2 * (2 * D * (3 * B_A + 1) + 7)) *
                  (4 + 2 * (2 * D ^ 2 + 1) ^ 2 * (4 + D * (B_Φ + 1))) + 5) + 2)) +
              (30 * (D * (D + 1)) ^ 4 + 45)) + 8 * (D * (D + D + 5) + D + 4) + 1 :=
          hpair_bit.trans (by gcongr)
        have h2a : 2 * ∑ i : Fin n, (ratBitComplexity (-a i) + 2) ≤ 2 * n * (B_a + 2) := by
          calc 2 * ∑ i : Fin n, (ratBitComplexity (-a i) + 2)
              ≤ 2 * (n * (B_a + 2)) := Nat.mul_le_mul_left 2 hsum_a
            _ = 2 * n * (B_a + 2) := (mul_assoc 2 n _).symm
        exact Nat.add_le_add hpair_bit' h2a
    · simp at hp_cand
  · -- Part 2: Subexponential cardinality bound on `L`.
    have hcard_cand : ∀ a A, (candidatePairForFactor d D F_form a A).card ≤ 1 := by
      intro a A; dsimp only [candidatePairForFactor]; split_ifs <;> simp
    have hcard_a : ∀ a ∈ H2,
        ((monicIrredFactors (evalPrefixPoly a F_form.polynomial)).biUnion
          fun A => candidatePairForFactor d D F_form a A).card ≤ D := by
      intro a _
      calc _ ≤ ∑ A ∈ monicIrredFactors (evalPrefixPoly a F_form.polynomial),
              (candidatePairForFactor d D F_form a A).card := Finset.card_biUnion_le
        _ ≤ ∑ _A ∈ monicIrredFactors (evalPrefixPoly a F_form.polynomial), 1 :=
            sum_le_sum fun A _ => hcard_cand a A
        _ = (monicIrredFactors (evalPrefixPoly a F_form.polynomial)).card := by simp
        _ ≤ D := (univariate_rational_factorization (hFa_ne a) (hFa_deg a) le_rfl).2.2.1
    have hcard_nat : L.card ≤ H1.card * D := by
      calc L.card ≤ ∑ a ∈ H2, ((monicIrredFactors (evalPrefixPoly a F_form.polynomial)).biUnion
              fun A => candidatePairForFactor d D F_form a A).card := Finset.card_biUnion_le
        _ ≤ ∑ _a ∈ H2, D := sum_le_sum hcard_a
        _ = H2.card * D := by simp [sum_const, smul_eq_mul]
        _ ≤ H1.card * D := Nat.mul_le_mul_right D Finset.card_image_le
    have hcard_real : (L.card : ℝ) ≤ (D : ℝ) * (H1.card : ℝ) := by
      rw [mul_comm]; exact_mod_cast hcard_nat
    have hexp_le : ((paddedHittingSetThreshold (max Δ Δ' + 2) hε + 1 + (n + 1) + S_hit : ℕ) : ℝ) ≤
        ((paddedHittingSetThreshold (max Δ Δ' + 2) hε + 1 + (n + 1) +
          11 * s * m * D ^ 5 : ℕ) : ℝ) := by exact_mod_cast (by omega : _ ≤ _)
    have hH1_le : (H1.card : ℝ) ≤
        2 ^ (((paddedHittingSetThreshold (max Δ Δ' + 2) hε + 1 + (n + 1) +
          11 * s * m * D ^ 5 : ℕ) : ℝ) ^ ε) :=
      hCardH1.trans (Real.rpow_le_rpow_of_exponent_le one_le_two
        (Real.rpow_le_rpow (Nat.cast_nonneg _) hexp_le hε.le))
    exact hcard_real.trans (mul_le_mul_of_nonneg_left hH1_le (Nat.cast_nonneg D))
  · -- Part 3: Completeness for every multiplicity-1 irreducible factor `g ∣ f`.
    intro g h G_form hfac hgmon hgirr hndvd hgdeg hd hG_poly hGΔ hGm
    have hHit_sub : IsHittingSet H1 {p : MvPolynomial (Fin (n + 1)) ℚ |
        ∃ C : SPFormula ℚ (n + 1), C.polynomial = p ∧ C.productDepth ≤ max Δ Δ' + 2 ∧
          C.nodeCount ≤ S_hit ∧ p.totalDegree ≤ 5 * D ^ 2} :=
      hHit.mono subset_rfl fun p ⟨C, hC1, hC2, hC3, _⟩ => ⟨C, hC1, hC2, hC3⟩
    -- Obtain a shift `a ∈ H2` and a monic irreducible `A ∈ monicIrredFactors (evalPrefixPoly a f)`
    -- such that `u = root A` is a root of `g(a, ·)` and `f(a, ·)` with `h(a, u) ≠ 0` and
    -- `f'(a, u) ≠ 0` (covering both `g(x, 0) ≠ 0` and `g(x, 0) = 0`).
    have hstart : ∃ a ∈ H2, ∃ A ∈ monicIrredFactors (evalPrefixPoly a F_form.polynomial),
        A.Monic ∧ Irreducible A ∧ 1 ≤ A.natDegree ∧
        AdjoinRoot.mk A (evalPrefixPoly a g) = 0 ∧
        AdjoinRoot.mk A (evalPrefixPoly a F_form.polynomial) = 0 ∧
        AdjoinRoot.mk A (evalPrefixPoly a h) ≠ 0 ∧
        AdjoinRoot.mk A (evalPrefixPoly a F_form.polynomial).derivative ≠ 0 := by
      by_cases hg0 : specializeLast 0 g = 0
      · have hm_pos : 1 ≤ m := (Nat.succ_le_of_lt (Formula.nodeCount_pos G_form)).trans hGm
        obtain ⟨hg_eq_y, aVec, haVec_mem, hga0, hfa0, hha0, hdfa0, _⟩ :=
          starting_point_of_zero_const_factor hfdeg hfac hgmon hgirr hndvd hg0 rfl hFΔ le_rfl hm_pos
            hHit_sub
        let a := aVec ∘ Fin.castSucc
        have ha_mem : a ∈ H2 := Finset.mem_image_of_mem _ haVec_mem
        have hX_mem : Polynomial.X ∈ monicIrredFactors (evalPrefixPoly a F_form.polynomial) :=
          (univariate_rational_factorization (hFa_ne a) (hFa_deg a) le_rfl).2.1
            Polynomial.X Polynomial.monic_X Polynomial.irreducible_X
            (by simpa using Polynomial.dvd_iff_isRoot.2 hfa0)
        have hmkX : ∀ P : Polynomial ℚ,
            AdjoinRoot.mk Polynomial.X P = AdjoinRoot.of Polynomial.X (P.eval 0) := by
          intro P
          have h1 := Polynomial.modByMonic_add_div P Polynomial.X
          have h0 : P %ₘ Polynomial.X = Polynomial.C (P.eval 0) := by
            rw [← Polynomial.coeff_zero_eq_eval_zero]
            have hlt : (P %ₘ Polynomial.X).natDegree = 0 := by
              by_cases hz : P %ₘ Polynomial.X = 0
              · rw [hz, Polynomial.natDegree_zero]
              · have hdeg := Polynomial.degree_modByMonic_lt P Polynomial.monic_X
                rw [Polynomial.degree_eq_natDegree hz, Polynomial.degree_X] at hdeg
                exact Nat.lt_one_iff.1 (Nat.cast_lt.mp hdeg)
            rw [Polynomial.eq_C_of_natDegree_eq_zero hlt]
            congr 1
            have hc0 := congrArg (fun q : Polynomial ℚ => q.coeff 0) h1
            simp only [Polynomial.coeff_add, Polynomial.coeff_X_mul_zero, add_zero] at hc0
            exact hc0
          have hmk := congrArg (AdjoinRoot.mk Polynomial.X) h1
          simp only [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero, h0,
            AdjoinRoot.mk_C] at hmk
          exact hmk.symm
        have : Fact (Irreducible (Polynomial.X : Polynomial ℚ)) := ⟨Polynomial.irreducible_X⟩
        have hof_inj : Function.Injective (AdjoinRoot.of (Polynomial.X : Polynomial ℚ)) :=
          RingHom.injective _
        refine ⟨a, ha_mem, Polynomial.X, hX_mem, Polynomial.monic_X, Polynomial.irreducible_X,
          by simp, ?_, ?_, ?_, ?_⟩
        · rw [hmkX, hga0, map_zero]
        · rw [hmkX, hfa0, map_zero]
        · rw [hmkX]; intro h0; exact hha0 (hof_inj (h0.trans (map_zero _).symm))
        · rw [hmkX]; intro h0; exact hdfa0 (hof_inj (h0.trans (map_zero _).symm))
      · obtain ⟨aVec, haVec_mem, hga0, hR_ne⟩ :=
          starting_point_for_newton_iteration hfdeg hfmon hfac hgmon hgirr hndvd hg0 rfl hFΔ le_rfl
            hG_poly hGΔ hGm hHit_sub
        let a := aVec ∘ Fin.castSucc
        have ha_mem : a ∈ H2 := Finset.mem_image_of_mem _ haVec_mem
        let φ := algebraMap ℚ (AlgebraicClosure ℚ)
        obtain ⟨u_alg, hug_zero, huf_zero, huh_ne, hudf_ne, _⟩ :=
          exists_simple_root_of_uniPseudoResultant_ne_zero hfac a hga0 hR_ne
        have hu_eval : (evalPrefixPoly a g).eval₂ φ u_alg = 0 := by
          rw [Polynomial.eval₂_eq_eval_map]; exact hug_zero
        have hu_int : IsIntegral ℚ u_alg :=
          ⟨evalPrefixPoly a g, hgmon.map (eval a), hu_eval⟩
        let A := minpoly ℚ u_alg
        have hA_mon : A.Monic := minpoly.monic hu_int
        have hA_irr : Irreducible A := minpoly.irreducible hu_int
        have hA_pos : 1 ≤ A.natDegree := minpoly.natDegree_pos hu_int
        have hA_dvd_g : A ∣ evalPrefixPoly a g :=
          minpoly.dvd ℚ u_alg (by rw [Polynomial.aeval_def]; exact hu_eval)
        have hA_dvd_f : A ∣ evalPrefixPoly a F_form.polynomial := by
          rw [hfac, evalPrefixPoly_mul]; exact dvd_mul_of_dvd_left hA_dvd_g _
        have hA_mem : A ∈ monicIrredFactors (evalPrefixPoly a F_form.polynomial) :=
          (univariate_rational_factorization (hFa_ne a) (hFa_deg a) le_rfl).2.1
            A hA_mon hA_irr hA_dvd_f
        have : Fact (Irreducible A) := ⟨hA_irr⟩
        let ψ : AdjoinRoot A →+* AlgebraicClosure ℚ :=
          AdjoinRoot.lift φ u_alg (by rw [← Polynomial.aeval_def]; exact minpoly.aeval ℚ u_alg)
        have hψ_inj : Function.Injective ψ := RingHom.injective ψ
        have hψ_mk : ∀ P : Polynomial ℚ, ψ (AdjoinRoot.mk A P) = (P.map φ).eval u_alg := by
          intro P
          dsimp only [ψ]
          rw [AdjoinRoot.lift_mk, Polynomial.eval₂_eq_eval_map]
        refine ⟨a, ha_mem, A, hA_mem, hA_mon, hA_irr, hA_pos, ?_, ?_, ?_, ?_⟩
        · exact hψ_inj (by rw [hψ_mk, hug_zero, map_zero])
        · exact hψ_inj (by rw [hψ_mk, huf_zero, map_zero])
        · intro h0; exact huh_ne (by rw [← hψ_mk, h0, map_zero])
        · intro h0; exact hudf_ne (by rw [← hψ_mk, h0, map_zero])
    obtain ⟨a, ha_mem, A, hA_mem, hA_mon, hA_irr, hA_pos, hga_mk, hfa_mk, hha_mk, hdfa_mk⟩ :=
      hstart
    have : Fact (Irreducible A) := ⟨hA_irr⟩
    have hA_ok : A.Monic ∧ Irreducible A ∧ 1 ≤ A.natDegree ∧
        AdjoinRoot.mk A (evalPrefixPoly a F_form.polynomial).derivative ≠ 0 :=
      ⟨hA_mon, hA_irr, hA_pos, hdfa_mk⟩
    let cF_shift := shiftPrefixArithCircuit a (spFormulaToCircuit F_form)
    let cF_K := mapCircuit (AdjoinRoot.of A) cF_shift
    let u : AdjoinRoot A := AdjoinRoot.root A
    let α : AdjoinRoot A := AdjoinRoot.mk A (evalPrefixPoly a F_form.polynomial).derivative
    let cΦ := newtonApproxRootCircuit cF_K u α⁻¹ (2 * D ^ 2)
    let pair := minPolyCircuitPairRat hA_mon hA_pos d D (2 * D ^ 2) cΦ
    refine ⟨shiftPrefixPair (-a) pair, ?_, ?_⟩
    · dsimp only [L, candidateListMultOnePairs]
      rw [Finset.mem_biUnion]
      refine ⟨a, ha_mem, ?_⟩
      rw [Finset.mem_biUnion]
      refine ⟨A, hA_mem, ?_⟩
      dsimp only [candidatePairForFactor]
      rw [dite_eq_left hA_ok]
      exact Finset.mem_singleton_self _
    · -- Prove `ComputesPoly` of `shiftPrefixPair (-a) pair` for `g`.
      let G := shift (Fin.snoc a 0) g
      let H := shift (Fin.snoc a 0) h
      let F_sh := shift (Fin.snoc a 0) F_form.polynomial
      have hcFK_poly : cF_K.polynomial 0 = MvPolynomial.map (AdjoinRoot.of A) F_sh := by
        dsimp only [cF_K, cF_shift, F_sh]
        rw [polynomial_mapCircuit, polynomial_shiftPrefixArithCircuit,
          polynomial_spFormulaToCircuit, shift_snoc_zero_eq_aeval]
      have hroot_F : eval (Fin.snoc 0 u) (cF_K.polynomial 0) = 0 := by
        rw [hcFK_poly]
        exact (eval_snoc_zero_shift_eq_mk a F_form.polynomial).trans hfa_mk
      have hderiv_eq : eval (Fin.snoc 0 u) (lastVarDeriv (cF_K.polynomial 0)) = α := by
        rw [hcFK_poly, lastVarDeriv_map, lastVarDeriv_shift_snoc_zero,
          eval_snoc_zero_shift_eq_mk a (lastVarDeriv F_form.polynomial),
          evalPrefixPoly_lastVarDeriv]
      have hcΦ_eq : cΦ.polynomial 0 = newtonApproxRoot (cF_K.polynomial 0) u (2 * D ^ 2) := by
        dsimp only [cΦ]
        rw [← hderiv_eq]
        exact polynomial_newtonApproxRootCircuit cF_K u (2 * D ^ 2)
      have hFvan : aeval (Fin.snoc X (cΦ.polynomial 0)) (cF_K.polynomial 0) ∈
          (idealOfVars (Fin n) (AdjoinRoot A)) ^ (2 * D ^ 2 + 1) := by
        rw [hcΦ_eq]
        exact newtonApproxRoot_spec hroot_F (hderiv_eq.symm ▸ hdfa_mk) (2 * D ^ 2)
      have hGvan : aeval (Fin.snoc X (cΦ.polynomial 0)) (MvPolynomial.map (AdjoinRoot.of A) G) ∈
          (idealOfVars (Fin n) (AdjoinRoot A)) ^ (2 * D ^ 2 + 1) := by
        have hFfac : cF_K.polynomial 0 =
            MvPolynomial.map (AdjoinRoot.of A) G * MvPolynomial.map (AdjoinRoot.of A) H := by
          rw [hcFK_poly]
          dsimp only [F_sh, G, H]
          rw [hfac, map_mul, map_mul]
        rw [hFfac, map_mul] at hFvan
        have hH0 : constantCoeff (aeval (Fin.snoc X (cΦ.polynomial 0))
            (MvPolynomial.map (AdjoinRoot.of A) H)) ≠ 0 := by
          rw [← eval_zero]
          have hΦ0 : eval 0 (cΦ.polynomial 0) = u := by
            rw [hcΦ_eq]; exact eval_zero_newtonApproxRoot hroot_F (2 * D ^ 2)
          have hcomp : (aeval (0 : Fin n → AdjoinRoot A)).comp
              (aeval (Fin.snoc X (cΦ.polynomial 0))) = aeval (Fin.snoc 0 u) := by
            apply MvPolynomial.algHom_ext
            intro i
            refine Fin.lastCases ?_ (fun k => ?_) i
            · simp only [AlgHom.comp_apply, aeval_X, Fin.snoc_last, aeval_eq_eval]
              exact hΦ0
            · simp [aeval_eq_eval]
          have hev : eval 0 (aeval (Fin.snoc X (cΦ.polynomial 0))
              (MvPolynomial.map (AdjoinRoot.of A) H)) =
              eval (Fin.snoc 0 u) (MvPolynomial.map (AdjoinRoot.of A) H) := by
            simpa [aeval_eq_eval] using
              AlgHom.congr_fun hcomp (MvPolynomial.map (AdjoinRoot.of A) H)
          rw [hev, eval_snoc_zero_shift_eq_mk a h]
          exact hha_mk
        exact mem_idealOfVars_pow_of_mul_unit hFvan hH0
      have hGmon : (lastVariableEquiv ℚ n G).Monic := by
        rw [lastVariableEquiv_shift_snoc_zero]
        exact hgmon.map _
      have hGirr : Irreducible G := by
        let e : MvPolynomial (Fin (n + 1)) ℚ ≃ₐ[ℚ] MvPolynomial (Fin (n + 1)) ℚ :=
          AlgEquiv.ofAlgHom (shift (Fin.snoc a 0)) (shift (Fin.snoc (-a) 0))
            (by apply MvPolynomial.algHom_ext; intro i; refine Fin.lastCases ?_ (fun k => ?_) i <;>
                simp [shift])
            (by apply MvPolynomial.algHom_ext; intro i; refine Fin.lastCases ?_ (fun k => ?_) i <;>
                simp [shift])
        exact (MulEquiv.irreducible_iff (f := e.toMulEquiv)).2 hgirr
      have hGdy : G.degreeOf (Fin.last n) = d := by
        rw [← natDegree_lastVariableEquiv, lastVariableEquiv_shift_snoc_zero, hgmon.natDegree_map,
          natDegree_lastVariableEquiv, hgdeg]
      have hGx : ∀ i, ((lastVariableEquiv ℚ n G).coeff i).totalDegree ≤ D := by
        intro i
        have hg_tot : g.totalDegree ≤ D := by
          have hfne : F_form.polynomial ≠ 0 := by
            intro h0
            have := hfmon.ne_zero
            rw [h0, map_zero] at this
            exact this rfl
          have hgne : g ≠ 0 := fun h0 => hfne (by rw [hfac, h0, zero_mul])
          have hhne : h ≠ 0 := fun h0 => hfne (by rw [hfac, h0, mul_zero])
          have htot := totalDegree_mul_eq_of_isDomain hgne hhne
          rw [← hfac] at htot
          omega
        have hG_tot : G.totalDegree ≤ D := (totalDegree_shift_le _ g).trans hg_tot
        exact (totalDegree_coeff_lastVariableEquiv_le G i).trans hG_tot
      have hk_le : 2 * d * D ≤ 2 * D ^ 2 := by nlinarith
      have hpair_comp := minPolyCircuitPairRat_correct hA_mon rfl hA_pos cΦ hGmon hGirr hGdy hd
        hGx hGvan hk_le
      have hsh_comp := computesPoly_shiftPrefixPair (-a) hpair_comp
      have hback : shift (Fin.snoc (-a) 0) G = g := by
        dsimp only [G]
        have hneg : Fin.snoc (α := fun _ => ℚ) (-a) 0 = -(Fin.snoc (α := fun _ => ℚ) a 0) := by
          funext i; refine Fin.lastCases ?_ (fun k => ?_) i <;> simp
        rw [hneg, shift_neg_shift]
      rwa [hback] at hsh_comp

/-- **Theorem 3.2 (`thm:analysis-of-algorithm-for-multiplicity-one-factors`, L465–482)**:
Algorithm 1 (`candidateListMultOne`) outputs a subexponential list of rational division circuits
of explicit polynomial size and bit-complexity containing a circuit computing every multiplicity-1
irreducible factor `g ∣ f` of `y`-degree `d` computable in depth `Δ'` and size `m`. -/
theorem analysis_algorithm_multiplicity_one_factors (Δ Δ' : ℕ) {ε : ℝ} (hε : 0 < ε)
    {n m d D s B : ℕ} {F_form : SPFormula ℚ (n + 1)}
    (hfmon : (lastVariableEquiv ℚ n F_form.polynomial).Monic)
    (hfdeg : F_form.polynomial.totalDegree ≤ D)
    (hFΔ : F_form.productDepth ≤ Δ) (hFs : F_form.nodeCount ≤ s)
    (hFB : spFormulaBitComplexity F_form ≤ B) (hdD : d ≤ D) :
    let L := candidateListMultOne Δ Δ' hε m d D F_form
    (∀ C ∈ L, C.size ≤ multOneSizeBound n s D ∧
        arithDivCircuitBitComplexity ratBitComplexity C ≤ multOneBitBound Δ Δ' hε n s D B m) ∧
      (L.card : ℝ) ≤ (D : ℝ) *
        2 ^ (((paddedHittingSetThreshold (max Δ Δ' + 2) hε + 1 + (n + 1) +
          11 * s * m * D ^ 5 : ℕ) : ℝ) ^ ε) ∧
      (∀ {g h : MvPolynomial (Fin (n + 1)) ℚ} {G_form : SPFormula ℚ (n + 1)},
        F_form.polynomial = g * h →
        (lastVariableEquiv ℚ n g).Monic →
        Irreducible g →
        ¬ g ∣ h →
        g.degreeOf (Fin.last n) = d →
        1 ≤ d →
        G_form.polynomial = g →
        G_form.productDepth ≤ Δ' →
        G_form.nodeCount ≤ m →
        ∃ C ∈ L, ComputesPoly C g) := by
  classical
  intro L
  obtain ⟨hBounds, hCard, hComplete⟩ :=
    analysis_algorithm_multiplicity_one_pairs Δ Δ' hε hfmon hfdeg hFΔ hFs hFB hdD
  refine ⟨?_, ?_, ?_⟩
  · intro C hC
    dsimp only [L, candidateListMultOne] at hC
    simp only [Finset.mem_image] at hC
    obtain ⟨p, hp, rfl⟩ := hC
    exact hBounds p hp
  · have hle : (L.card : ℝ) ≤ ((candidateListMultOnePairs Δ Δ' hε m d D F_form).card : ℝ) := by
      exact_mod_cast Finset.card_image_le
    exact hle.trans hCard
  · intro g h G_form hfac hgmon hgirr hndvd hgdeg hd hG_poly hGΔ hGm
    obtain ⟨p, hp, hcomp⟩ := hComplete hfac hgmon hgirr hndvd hgdeg hd hG_poly hGΔ hGm
    exact ⟨ofDivPair p.1 (p.2.mapInputs Fin.castSucc),
      Finset.mem_image_of_mem _ hp, hcomp⟩

end Papers.arxiv_2403_01965

end
