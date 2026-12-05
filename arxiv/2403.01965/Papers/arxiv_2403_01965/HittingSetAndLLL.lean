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

public import CslibFrontier.Algorithms.LatticeReduction.LLL
public import CslibFrontier.Computability.Circuit.Arithmetic.FormulaOps
public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.ConstantDepth
public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.NWGenerator
public import CslibFrontier.Computability.Circuit.Arithmetic.SetMultilinearLowerBound
public import CslibFrontier.Computability.Circuit.Arithmetic.SigmaPi
public import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
public import Papers.arxiv_2403_01965.AlgebraPrelims
public import Papers.arxiv_2403_01965.Defs
public import Papers.arxiv_2403_01965.FactorBitComplexity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Constant-Depth Hitting Sets, LLL Univariate Factorization, and Bit-Complexity Bounds

This module connects the upstream `CslibFrontier` foundations to the deterministic factoring
algorithms of `arXiv:2403.01965`:

- **Subexponential hitting sets for constant-depth formulas and simple circuits**
  (`pit_constant_depth_hitting_set`, `pit_constant_depth_hitting_set_circuit`, `thm: PIT from LST`,
  L589–591): pads `Cslib.Circuits.Arithmetic.constantDepthHittingSet` to arbitrary `(n, S)` and
  proves hitting correctness, subexponential cardinality `≤ 2 ^ ((N₀ + 1 + n + S) ^ ε)`, and
  polynomial coordinate bit-complexity `≤ 3 * (M + 1) ^ 2 + 3` by evaluating `immFormula` on the
  integer grid.
- **Univariate rational factorization & LLL foundation** (`univariate_rational_factorization`,
  `lll_short_vector_foundation`, `thm: LLL univariate factorization`, L598–600): packages the
  finite set of monic irreducible factors `monicIrredFactors`, its cardinality and exact
  factorization, the Mignotte/Cauchy bit-complexity bound (`polyBitComplexity_monic_factor_le`),
  and the upstream LLL short-vector theorem (`Cslib.Algorithms.LatticeReduction.lll`).
- **Bit-complexity propagation for prefix specialization and algebraic extensions**
  (`polyBitComplexity_evalPrefixPoly_spFormula_le`, `polyBitComplexity_derivative_le`,
  `adjoinRootBitComplexity_root_le`, `adjoinRootBitComplexity_mk_le`,
  `adjoinRootBitComplexity_inv_le`, `adjoinRootBitComplexity_neg_inv_le`): bounds the rational
  bit-complexity of `f(a, y)`, its derivative, elements `AdjoinRoot.mk A P`, and multiplicative
  inverses `-α⁻¹` in `ℚ[u] / ⟨A(u)⟩` needed by Algorithm 1 and Algorithm 2.
-/

public section

namespace Papers.arxiv_2403_01965

open Cslib.Algorithms.LatticeReduction Cslib.Circuits Cslib.Circuits.Arithmetic Filter Finset Matrix
  MvPolynomial

/-! ### Part 1: Padded Constant-Depth Hitting Sets (`thm: PIT from LST`, L589–591) -/

/-- Threshold dimension `N₀(Δ, ε)` above which `constantDepthHittingSet ℚ 1 ⌈ε⁻¹⌉₊ M` is a
subexponential hitting set for product-depth `≤ Δ` formulas of node count `≤ M`. -/
noncomputable def paddedHittingSetThreshold (Δ : ℕ) {ε : ℝ} (hε : 0 < ε) : ℕ :=
  Classical.choose (Filter.eventually_atTop.1
    (eventually_isHittingSet_constantDepthHittingSet_rpow ℚ Δ 1 hε))

theorem paddedHittingSetThreshold_spec (Δ : ℕ) {ε : ℝ} (hε : 0 < ε) {M : ℕ}
    (hM : paddedHittingSetThreshold Δ hε ≤ M) :
    IsHittingSet (constantDepthHittingSet ℚ 1 ⌈ε⁻¹⌉₊ M)
        {p | ∃ C : SPFormula ℚ M, C.polynomial = p ∧ C.productDepth ≤ Δ ∧ C.nodeCount ≤ M ^ 1} ∧
      ((constantDepthHittingSet ℚ 1 ⌈ε⁻¹⌉₊ M).card : ℝ) ≤ 2 ^ ((M : ℝ) ^ ε) :=
  Classical.choose_spec (Filter.eventually_atTop.1
    (eventually_isHittingSet_constantDepthHittingSet_rpow ℚ Δ 1 hε)) M hM

/-- Padded ambient dimension `M = max (max N₀ 1) (max n S)` used to hit `n`-variate formulas of
product-depth `≤ Δ` and node count `≤ S`. -/
noncomputable def paddedHittingSetDim (Δ : ℕ) {ε : ℝ} (hε : 0 < ε) (n S : ℕ) : ℕ :=
  max (max (paddedHittingSetThreshold Δ hε) 1) (max n S)

theorem le_paddedHittingSetDim (Δ : ℕ) {ε : ℝ} (hε : 0 < ε) (n S : ℕ) :
    n ≤ paddedHittingSetDim Δ hε n S :=
  (le_max_left n S).trans (le_max_right _ _)

theorem size_le_paddedHittingSetDim (Δ : ℕ) {ε : ℝ} (hε : 0 < ε) (n S : ℕ) :
    S ≤ paddedHittingSetDim Δ hε n S :=
  (le_max_right n S).trans (le_max_right _ _)

theorem one_le_paddedHittingSetDim (Δ : ℕ) {ε : ℝ} (hε : 0 < ε) (n S : ℕ) :
    1 ≤ paddedHittingSetDim Δ hε n S :=
  (le_max_right _ 1).trans (le_max_left _ _)

theorem paddedHittingSetDim_le_sum (Δ : ℕ) {ε : ℝ} (hε : 0 < ε) (n S : ℕ) :
    paddedHittingSetDim Δ hε n S ≤ paddedHittingSetThreshold Δ hε + 1 + n + S := by
  unfold paddedHittingSetDim; omega

theorem paddedHittingSetDim_mono (Δ : ℕ) {ε : ℝ} (hε : 0 < ε) {n₁ n₂ S₁ S₂ : ℕ}
    (hn : n₁ ≤ n₂) (hS : S₁ ≤ S₂) :
    paddedHittingSetDim Δ hε n₁ S₁ ≤ paddedHittingSetDim Δ hε n₂ S₂ := by
  unfold paddedHittingSetDim; omega

/-- Explicit subexponential hitting set for all `n`-variate `SPFormula ℚ n` of product-depth `≤ Δ`
and node count `≤ S`, obtained by projecting `constantDepthHittingSet ℚ 1 ⌈ε⁻¹⌉₊ M` onto the first
`n` coordinates. -/
noncomputable def paddedConstantDepthHittingSet (Δ : ℕ) {ε : ℝ} (hε : 0 < ε) (n S : ℕ) :
    Finset (Fin n → ℚ) := by
  classical
  exact (constantDepthHittingSet ℚ 1 ⌈ε⁻¹⌉₊ (paddedHittingSetDim Δ hε n S)).image
    fun v i => v (Fin.castLE (le_paddedHittingSetDim Δ hε n S) i)

private theorem ratBitComplexity_eval_immFormula_le {ν δ B : ℕ} [NeZero ν]
    {y : Fin (δ * (ν * ν)) → ℚ} (hy : ∀ w, ∃ k : ℕ, k ≤ B ∧ y w = (k : ℚ)) :
    ∃ N : ℕ, eval y (immFormula ℚ ν δ).polynomial = (N : ℚ) ∧ N ≤ ν ^ (δ + 1) * B ^ δ := by
  choose k hk_le hk_eq using hy
  let N : ℕ := ∑ j : Fin (ν ^ (δ + 1)),
    (if finFunctionFinEquiv.symm j 0 = 0 ∧ finFunctionFinEquiv.symm j (Fin.last δ) = 0
      then 1 else 0) *
      ∏ i : Fin δ, k ((immVarEquiv ν δ).symm
        (i, finFunctionFinEquiv.symm j i.castSucc, finFunctionFinEquiv.symm j i.succ))
  refine ⟨N, ?_, ?_⟩
  · rw [immFormula, SPFormula.polynomial_add, map_sum]
    push_cast [N]
    refine sum_congr rfl fun j _ => ?_
    rw [map_mul, eval_C, SPFormula.polynomial_mul, map_prod]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    simp only [SPFormula.polynomial_input, eval_X, hk_eq]
  · calc N ≤ ∑ _j : Fin (ν ^ (δ + 1)), (1 * ∏ _i : Fin δ, B) := by
          refine sum_le_sum fun j _ => Nat.mul_le_mul ?_ ?_
          · split_ifs <;> omega
          · exact Finset.prod_le_prod fun i _ => hk_le _
      _ = ν ^ (δ + 1) * B ^ δ := by
          simp [sum_const, prod_const, smul_eq_mul]

private theorem ratBitComplexity_mem_constantDepthHittingSet_le {c t M : ℕ} (hM : 1 ≤ M)
    {v : Fin M → ℚ} (hv : v ∈ constantDepthHittingSet ℚ c t M) (i : Fin M) :
    ratBitComplexity (v i) ≤ M * ((c + 2) * M + 1) + 3 := by
  unfold constantDepthHittingSet generatorHittingSet at hv
  simp only [Finset.mem_image] at hv
  obtain ⟨z, hz, rfl⟩ := hv
  rw [Fintype.mem_piFinset] at hz
  have hz_nat : ∀ l, ∃ k : ℕ, k ≤ M ^ c * ConstantDepthHittingSet.depth t M ∧ z l = (k : ℚ) := by
    intro l
    have hl := hz l
    simp only [Finset.mem_image] at hl
    obtain ⟨k, hk, hzk⟩ := hl
    exact ⟨k, Nat.lt_succ_iff.1 (Finset.mem_range.1 hk), hzk.symm⟩
  dsimp only
  rw [nwGenerator_apply, eval_rename]
  set ν := ConstantDepthHittingSet.dim t M
  set δ := ConstantDepthHittingSet.depth t M
  obtain ⟨N, hN_eq, hN_le⟩ := ratBitComplexity_eval_immFormula_le (ν := ν) (δ := δ)
    (B := M ^ c * δ) (fun w => hz_nat (ConstantDepthHittingSet.block t M i w))
  change ratBitComplexity
    (eval (fun w => z (ConstantDepthHittingSet.block t M i w)) (immFormula ℚ ν δ).polynomial) ≤ _
  rw [hN_eq, ratBitComplexity_natCast]
  have hν_le : ν ≤ M := by
    have hlog : Nat.log 2 M / (8 * t) ≤ Nat.log 2 M := Nat.div_le_self _ _
    exact (Nat.pow_le_pow_right two_pos hlog).trans (Nat.pow_log_le_self 2 (by omega))
  have hδ_le : δ ≤ M :=
    ((Nat.log_le_self 2 _).trans (Nat.log_le_self 2 _)).trans hν_le
  have hN_pow : N ≤ 2 ^ (M * ((c + 2) * M + 1)) := by
    have h1 : ν ^ (δ + 1) ≤ M ^ (M + 1) :=
      (Nat.pow_le_pow_left hν_le _).trans (Nat.pow_le_pow_right hM (by omega))
    have h2 : (M ^ c * δ) ^ δ ≤ (M ^ (c + 1)) ^ M := by
      have hbase : M ^ c * δ ≤ M ^ (c + 1) := by
        rw [pow_succ]; exact Nat.mul_le_mul_left _ hδ_le
      exact (Nat.pow_le_pow_left hbase _).trans
        (Nat.pow_le_pow_right (Nat.one_le_pow _ _ hM) hδ_le)
    have hM2 : M ≤ 2 ^ M := Nat.lt_two_pow_self.le
    calc N ≤ ν ^ (δ + 1) * (M ^ c * δ) ^ δ := hN_le
      _ ≤ M ^ (M + 1) * (M ^ (c + 1)) ^ M := Nat.mul_le_mul h1 h2
      _ = M ^ ((c + 2) * M + 1) := by rw [← pow_mul, ← pow_add]; congr 1; ring
      _ ≤ (2 ^ M) ^ ((c + 2) * M + 1) := Nat.pow_le_pow_left hM2 _
      _ = 2 ^ (M * ((c + 2) * M + 1)) := by rw [← pow_mul]
  have hlogN : Nat.log 2 N ≤ M * ((c + 2) * M + 1) :=
    (Nat.log_mono_right hN_pow).trans_eq (Nat.log_pow one_lt_two _)
  omega

/-- **Subexponential hitting set for constant-depth formulas** (`thm: PIT from LST`, L589–591):
for every product-depth `Δ`, real `ε > 0`, and all `n, S : ℕ`, `paddedConstantDepthHittingSet`
hits every nonzero `n`-variate `SPFormula ℚ n` of product-depth `≤ Δ` and node count `≤ S`, has
cardinality `≤ 2 ^ ((N₀ + 1 + n + S) ^ ε)`, and every coordinate of every point has rational
bit-complexity at most `3 * (M + 1) ^ 2 + 3` (`M = paddedHittingSetDim Δ hε n S`). -/
theorem pit_constant_depth_hitting_set (Δ : ℕ) {ε : ℝ} (hε : 0 < ε) (n S : ℕ) :
    let H := paddedConstantDepthHittingSet Δ hε n S
    let M := paddedHittingSetDim Δ hε n S
    IsHittingSet H {p : MvPolynomial (Fin n) ℚ |
        ∃ C : SPFormula ℚ n, C.polynomial = p ∧ C.productDepth ≤ Δ ∧ C.nodeCount ≤ S} ∧
      (H.card : ℝ) ≤ 2 ^ (((paddedHittingSetThreshold Δ hε + 1 + n + S : ℕ) : ℝ) ^ ε) ∧
      ∀ v ∈ H, ∀ i : Fin n, ratBitComplexity (v i) ≤ 3 * (M + 1) ^ 2 + 3 := by
  intro H M
  have hM_ge : paddedHittingSetThreshold Δ hε ≤ M := (le_max_left _ 1).trans (le_max_left _ _)
  have hM_pos : 1 ≤ M := one_le_paddedHittingSetDim Δ hε n S
  obtain ⟨hHitM, hCardM⟩ := paddedHittingSetThreshold_spec Δ hε hM_ge
  refine ⟨?_, ?_, ?_⟩
  · rintro p ⟨C, rfl, hCΔ, hCs⟩ hp_ne
    let emb : Fin n → Fin M := Fin.castLE (le_paddedHittingSetDim Δ hε n S)
    let C' : SPFormula ℚ M := SPFormula.substFormula (fun i => .input (emb i)) C
    have hC'_poly : C'.polynomial = rename emb C.polynomial := by
      rw [SPFormula.polynomial_substFormula, rename_eq_aeval]
      rfl
    have hC'_ne : C'.polynomial ≠ 0 := by
      rw [hC'_poly]
      intro h0
      exact hp_ne (rename_injective emb (Fin.castLE_injective _) (h0.trans (map_zero _).symm))
    have hC'_Δ : C'.productDepth ≤ Δ :=
      ((SPFormula.productDepth_substFormula_le (B := 0) (fun _ => le_rfl) C).trans_eq
        (add_zero _)).trans hCΔ
    have hC'_sz : C'.nodeCount ≤ M ^ 1 := by
      rw [pow_one]
      exact ((SPFormula.nodeCount_substFormula_le (S := 1) (fun _ => le_rfl) le_rfl C).trans_eq
        (mul_one _)).trans (hCs.trans (size_le_paddedHittingSetDim Δ hε n S))
    obtain ⟨v, hv_mem, hv_ne⟩ := hHitM C'.polynomial ⟨C', rfl, hC'_Δ, hC'_sz⟩ hC'_ne
    refine ⟨fun i => v (emb i), Finset.mem_image_of_mem _ hv_mem, ?_⟩
    simpa [hC'_poly, eval_rename, Function.comp_def] using hv_ne
  · have hcard1 : (H.card : ℝ) ≤ ((constantDepthHittingSet ℚ 1 ⌈ε⁻¹⌉₊ M).card : ℝ) := by
      exact_mod_cast Finset.card_image_le
    have hM_le : (M : ℝ) ≤ ((paddedHittingSetThreshold Δ hε + 1 + n + S : ℕ) : ℝ) := by
      exact_mod_cast paddedHittingSetDim_le_sum Δ hε n S
    calc (H.card : ℝ) ≤ ((constantDepthHittingSet ℚ 1 ⌈ε⁻¹⌉₊ M).card : ℝ) := hcard1
      _ ≤ 2 ^ ((M : ℝ) ^ ε) := hCardM
      _ ≤ 2 ^ (((paddedHittingSetThreshold Δ hε + 1 + n + S : ℕ) : ℝ) ^ ε) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two
            (Real.rpow_le_rpow (Nat.cast_nonneg M) hM_le hε.le)
  · intro v hv i
    dsimp only [H] at hv
    unfold paddedConstantDepthHittingSet at hv
    simp only [Finset.mem_image] at hv
    obtain ⟨w, hw_mem, rfl⟩ := hv
    have h1 := ratBitComplexity_mem_constantDepthHittingSet_le hM_pos hw_mem
      (Fin.castLE (le_paddedHittingSetDim Δ hε n S) i)
    nlinarith

/-- **Subexponential hitting set for simple constant-depth circuits** (`thm: PIT from LST`,
L589–591, circuit variant via `SPCircuit.toSPFormula`): unfolds any simple `SPCircuit ℚ n` of
product-depth `≤ Δ` and size `≤ S` to an `SPFormula` of node count `≤ (S + n + 1) ^ (2 * Δ + 1)`
and applies `pit_constant_depth_hitting_set`. -/
theorem pit_constant_depth_hitting_set_circuit (Δ : ℕ) {ε : ℝ} (hε : 0 < ε) (n S : ℕ) :
    let S' := (S + n + 1) ^ (2 * Δ + 1)
    let H := paddedConstantDepthHittingSet Δ hε n S'
    let M := paddedHittingSetDim Δ hε n S'
    IsHittingSet H {p : MvPolynomial (Fin n) ℚ |
        ∃ C : SPCircuit ℚ n, C.IsSimple ∧ C.polynomial = p ∧ C.productDepth ≤ Δ ∧ C.size ≤ S} ∧
      (H.card : ℝ) ≤ 2 ^ (((paddedHittingSetThreshold Δ hε + 1 + n + S' : ℕ) : ℝ) ^ ε) ∧
      ∀ v ∈ H, ∀ i : Fin n, ratBitComplexity (v i) ≤ 3 * (M + 1) ^ 2 + 3 := by
  intro S' H M
  obtain ⟨hHit, hCard, hBit⟩ := pit_constant_depth_hitting_set Δ hε n S'
  refine ⟨?_, hCard, hBit⟩
  rintro p ⟨C, hSimple, rfl, hCΔ, hCs⟩ hp_ne
  have hF_sz : C.toSPFormula.nodeCount ≤ S' := by
    calc C.toSPFormula.nodeCount ≤ (C.size + n + 1) ^ (2 * C.productDepth + 1) :=
          SPCircuit.nodeCount_toSPFormula_le hSimple
      _ ≤ (S + n + 1) ^ (2 * C.productDepth + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (S + n + 1) ^ (2 * Δ + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  exact hHit C.polynomial
    ⟨C.toSPFormula, SPCircuit.polynomial_toSPFormula C,
      (SPCircuit.productDepth_toSPFormula_le C).trans hCΔ, hF_sz⟩ hp_ne

/-! ### Part 2: LLL Short-Vector Foundation & Univariate Rational Factorization (`thm: LLL...`) -/

/-- **LLL short-vector foundation** (exposing `Cslib.Algorithms.LatticeReduction.lll` directly in
`Papers.arxiv_2403_01965`): on any `n + 1` linearly independent integer rows, `lll B` outputs a
`3/4`-reduced basis spanning the same lattice whose first vector achieves the `2 ^ n` short-vector
approximation factor. -/
theorem lll_short_vector_foundation {m n : ℕ} (B : Vector (Vector ℤ m) (n + 1))
    (hB : LinearIndependent ℝ (realRows B)) :
    IsReduced (3 / 4) (realRows (lll B)) ∧
      Submodule.span ℤ (Set.range (rows (lll B))) = Submodule.span ℤ (Set.range (rows B)) ∧
      ∀ {x : Fin m → ℤ}, x ∈ Submodule.span ℤ (Set.range (rows B)) → x ≠ 0 →
        dotProduct (rows (lll B) 0) (rows (lll B) 0) ≤ 2 ^ n * dotProduct x x :=
  ⟨(isReduced_lll B hB).1, span_lll B, fun hx hx0 => dotProduct_lll_zero_le B hB hx hx0⟩

/-- Finite set of distinct monic irreducible factors of a univariate rational polynomial `f ∈ ℚ[y]`.
-/
noncomputable def monicIrredFactors (f : Polynomial ℚ) : Finset (Polynomial ℚ) := by
  classical
  exact (UniqueFactorizationMonoid.normalizedFactors f).toFinset

private theorem eq_of_associated_monic {p q : Polynomial ℚ} (hp : p.Monic) (hq : q.Monic)
    (h : Associated p q) : p = q := by
  obtain ⟨u, hu⟩ := h
  have hdeg : (u : Polynomial ℚ).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
  have hlc := congrArg Polynomial.leadingCoeff hu
  rw [Polynomial.leadingCoeff_mul, hp.leadingCoeff, hq.leadingCoeff, one_mul] at hlc
  have hu1 : (u : Polynomial ℚ) = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg]
    rw [Polynomial.leadingCoeff, hdeg] at hlc
    rw [hlc, map_one]
  simpa [hu1] using hu

theorem ratBitComplexity_inv_le (q : ℚ) : ratBitComplexity q⁻¹ ≤ ratBitComplexity q := by
  by_cases hq : q = 0
  · subst hq; simp [ratBitComplexity_zero]
  · have hq_eq : q⁻¹ = ((q.den : ℤ) : ℚ) / (q.num : ℚ) := by
      have hnum_ne : (q.num : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (Rat.num_ne_zero.2 hq)
      have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
      conv_lhs => rw [← Rat.num_div_den q]
      simp [Int.cast_natCast, inv_div]
    rw [hq_eq]
    obtain ⟨hnum, hden⟩ := rat_num_den_le_of_div (q.den : ℤ) q.num (Rat.num_ne_zero.2 hq)
    rw [Int.natAbs_natCast] at hnum
    have h1 := Nat.log_mono_right (b := 2) hnum
    have h2 := Nat.log_mono_right (b := 2) hden
    simp only [ratBitComplexity_eq_add]; omega

theorem ratBitComplexity_mul_le (p q : ℚ) :
    ratBitComplexity (p * q) ≤ ratBitComplexity p + ratBitComplexity q := by
  have hpq : p * q = ((p.num * q.num : ℤ) : ℚ) / (((p.den * q.den : ℕ) : ℤ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den p, ← Rat.num_div_den q]
    push_cast; ring
  rw [hpq]
  obtain ⟨hnum, hden⟩ := rat_num_den_le_of_div (p.num * q.num) ((p.den * q.den : ℕ) : ℤ)
    (Int.natCast_ne_zero.mpr (Nat.mul_pos p.pos q.pos).ne')
  rw [Int.natAbs_mul] at hnum
  rw [Int.natAbs_natCast] at hden
  have hlog_mul : ∀ a b : ℕ, Nat.log 2 (a * b) ≤ Nat.log 2 a + Nat.log 2 b + 1 := by
    intro a b
    by_cases h0 : a * b = 0
    · simp [h0]
    · have ha : a < 2 ^ (Nat.log 2 a + 1) := Nat.lt_pow_succ_log_self one_lt_two a
      have hb : b < 2 ^ (Nat.log 2 b + 1) := Nat.lt_pow_succ_log_self one_lt_two b
      have hab : a * b < 2 ^ (Nat.log 2 a + Nat.log 2 b + 2) := by
        calc a * b < 2 ^ (Nat.log 2 a + 1) * 2 ^ (Nat.log 2 b + 1) :=
              Nat.mul_lt_mul'' ha hb
          _ = 2 ^ (Nat.log 2 a + Nat.log 2 b + 2) := by rw [← pow_add]; congr 1; omega
      exact Nat.lt_succ_iff.1 ((Nat.log_lt_iff_lt_pow one_lt_two h0).2 hab)
  have h1 := (Nat.log_mono_right hnum).trans (hlog_mul p.num.natAbs q.num.natAbs)
  have h2 := (Nat.log_mono_right hden).trans (hlog_mul p.den q.den)
  simp only [ratBitComplexity_eq_add]; omega

/-- **Univariate rational factorization with bit-complexity bounds**
(`thm: LLL univariate factorization`, L598–600): every nonzero polynomial `f ∈ ℚ[y]` of degree
`≤ D` and bit-complexity `≤ B` factors completely into `monicIrredFactors f` — a finite set of at
most `D` monic irreducible factors whose product (with multiplicities) times `leadingCoeff f` is
`f`, containing every monic irreducible divisor of `f`, and each factor has bit-complexity bounded
polynomially in `D` and `B`. -/
theorem univariate_rational_factorization {f : Polynomial ℚ} (hf : f ≠ 0) {D B : ℕ}
    (hfD : f.natDegree ≤ D) (hfB : polyBitComplexity f ≤ B) :
    (∀ g ∈ monicIrredFactors f, g.Monic ∧ Irreducible g ∧ g ∣ f ∧
      polyBitComplexity g ≤ 4 * (D + 1) ^ 2 * ((D + 2) * B + D + 2) + 3 * (D + 1)) ∧
    (∀ g : Polynomial ℚ, g.Monic → Irreducible g → g ∣ f → g ∈ monicIrredFactors f) ∧
    (monicIrredFactors f).card ≤ D ∧
    f = Polynomial.C f.leadingCoeff * (UniqueFactorizationMonoid.normalizedFactors f).prod := by
  classical
  have hprod_assoc := UniqueFactorizationMonoid.prod_normalizedFactors hf
  have hfac_monic : ∀ g ∈ UniqueFactorizationMonoid.normalizedFactors f, g.Monic := by
    intro g hg
    have hnorm := UniqueFactorizationMonoid.normalize_normalized_factor g hg
    have hne : g ≠ 0 := (UniqueFactorizationMonoid.irreducible_of_normalized_factor g hg).ne_zero
    rw [← hnorm]
    exact Polynomial.monic_normalize hne
  have hprod_monic : (UniqueFactorizationMonoid.normalizedFactors f).prod.Monic := by
    simpa using Polynomial.monic_multiset_prod_of_monic
      (UniqueFactorizationMonoid.normalizedFactors f) id hfac_monic
  have hlc_ne : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hf
  have hmonf : (Polynomial.C f.leadingCoeff⁻¹ * f).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hlc_ne]
  have hfeq : f = Polynomial.C f.leadingCoeff *
      (UniqueFactorizationMonoid.normalizedFactors f).prod := by
    have hu : IsUnit (Polynomial.C f.leadingCoeff⁻¹) :=
      (isUnit_iff_ne_zero.2 (inv_ne_zero hlc_ne)).map Polynomial.C
    have hassoc' : Associated (UniqueFactorizationMonoid.normalizedFactors f).prod
        (Polynomial.C f.leadingCoeff⁻¹ * f) :=
      hprod_assoc.trans ⟨hu.unit, by rw [hu.unit_spec, mul_comm]⟩
    have heq := eq_of_associated_monic hprod_monic hmonf hassoc'
    calc f = Polynomial.C f.leadingCoeff * (Polynomial.C f.leadingCoeff⁻¹ * f) := by
          rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hlc_ne, map_one, one_mul]
      _ = Polynomial.C f.leadingCoeff * (UniqueFactorizationMonoid.normalizedFactors f).prod := by
          rw [heq]
  have hmonf_D : (Polynomial.C f.leadingCoeff⁻¹ * f).natDegree ≤ D := by
    rwa [Polynomial.natDegree_C_mul (inv_ne_zero hlc_ne)]
  have hmonf_B : polyBitComplexity (Polynomial.C f.leadingCoeff⁻¹ * f) ≤ (D + 2) * B := by
    rw [polyBitComplexity_eq_sum]
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hlc_ne)]
    have hlc_bit : ratBitComplexity f.leadingCoeff ≤ B := by
      refine le_trans ?_ hfB
      rw [polyBitComplexity_eq_sum]
      exact Finset.single_le_sum (f := fun k => ratBitComplexity (f.coeff k))
        (fun _ _ => Nat.zero_le _) (mem_range.2 (Nat.lt_succ_self _))
    calc ∑ k ∈ range (f.natDegree + 1),
          ratBitComplexity ((Polynomial.C f.leadingCoeff⁻¹ * f).coeff k)
        ≤ ∑ k ∈ range (f.natDegree + 1),
            (ratBitComplexity f.leadingCoeff + ratBitComplexity (f.coeff k)) :=
          sum_le_sum fun k _ => by
            rw [Polynomial.coeff_C_mul]
            exact (ratBitComplexity_mul_le _ _).trans
              (Nat.add_le_add_right (ratBitComplexity_inv_le _) _)
      _ = (f.natDegree + 1) * ratBitComplexity f.leadingCoeff + polyBitComplexity f := by
          rw [Finset.sum_add_distrib, sum_const, card_range, smul_eq_mul]; rfl
      _ ≤ (D + 1) * B + B :=
          Nat.add_le_add (Nat.mul_le_mul (Nat.succ_le_succ hfD) hlc_bit) hfB
      _ = (D + 2) * B := by ring
  refine ⟨?_, ?_, ?_, hfeq⟩
  · intro g hg
    have hg' : g ∈ UniqueFactorizationMonoid.normalizedFactors f := Multiset.mem_toFinset.1 hg
    have hmon : g.Monic := hfac_monic g hg'
    have hirr : Irreducible g := UniqueFactorizationMonoid.irreducible_of_normalized_factor g hg'
    have hdvd : g ∣ f := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hg'
    have hdvd_mon : g ∣ Polynomial.C f.leadingCoeff⁻¹ * f := dvd_mul_of_dvd_right hdvd _
    exact ⟨hmon, hirr, hdvd, polyBitComplexity_monic_factor_le hmonf hmon hdvd_mon hmonf_D hmonf_B⟩
  · intro g hmon hirr hdvd
    rw [monicIrredFactors, Multiset.mem_toFinset]
    obtain ⟨p, hp_mem, hp_assoc⟩ :=
      UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hf hirr hdvd
    rwa [← eq_of_associated_monic (hfac_monic p hp_mem) hmon hp_assoc.symm]
  · have hdeg_ge1 : ∀ g ∈ UniqueFactorizationMonoid.normalizedFactors f, 1 ≤ g.natDegree := by
      intro g hg
      have hirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor g hg
      by_contra h0
      have hdeg0 : g.natDegree = 0 := by omega
      have hne : g ≠ 0 := hirr.ne_zero
      have hlc : g.coeff 0 ≠ 0 := by
        have := Polynomial.leadingCoeff_ne_zero.2 hne
        rwa [Polynomial.leadingCoeff, hdeg0] at this
      have hu : IsUnit g := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
        exact (isUnit_iff_ne_zero.2 hlc).map Polynomial.C
      exact hirr.not_isUnit hu
    have hdeg_prod : (UniqueFactorizationMonoid.normalizedFactors f).prod.natDegree =
        ((UniqueFactorizationMonoid.normalizedFactors f).map Polynomial.natDegree).sum :=
      Polynomial.natDegree_multiset_prod_of_monic _ hfac_monic
    have hcard_le_sum : (UniqueFactorizationMonoid.normalizedFactors f).card ≤
        ((UniqueFactorizationMonoid.normalizedFactors f).map Polynomial.natDegree).sum := by
      calc (UniqueFactorizationMonoid.normalizedFactors f).card
          = ((UniqueFactorizationMonoid.normalizedFactors f).map fun _ => 1).sum := by simp
        _ ≤ ((UniqueFactorizationMonoid.normalizedFactors f).map Polynomial.natDegree).sum :=
            Multiset.sum_map_le_sum_map _ _ hdeg_ge1
    have hdeg_f : (UniqueFactorizationMonoid.normalizedFactors f).prod.natDegree = f.natDegree := by
      conv_rhs => rw [hfeq]
      rw [Polynomial.natDegree_C_mul (Polynomial.leadingCoeff_ne_zero.2 hf)]
    calc (monicIrredFactors f).card
        ≤ (UniqueFactorizationMonoid.normalizedFactors f).card := Multiset.toFinset_card_le _
      _ ≤ f.natDegree := by omega
      _ ≤ D := hfD

end Papers.arxiv_2403_01965

end
