module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Lazag, "The 2D Toda lattice
   hierarchy for multiplicative statistics of Schur measures", arXiv:2403.18141 (v3),
   https://arxiv.org/abs/2403.18141. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18141.FredholmTau
public import Papers.arxiv_2403_18141.SchurMeasures
public import Papers.arxiv_2403_18141.VertexCommutation

/-!
# Concrete Counterexamples for Source Discrepancies in Sections 2 and 4

This module provides explicit, non-vacuous counterexamples on genuine analytic parameter sequences,
weights, Schur measures, and Fock states under standard Lean axioms for source discrepancies in
Sections 2 and 4 of Pierre Lazag's *The 2D Toda lattice hierarchy for multiplicative statistics of
Schur measures* (`arXiv:2403.18141v3`, `2D_Toda_mult._schur._main_1_.tex`). See
`ErrataTodaWitnesses` for discrepancies in Proposition 4.2, Lemma 5.2, and Theorem 1.3.

## Main declarations

* `Papers.«arxiv-2403.18141».e1Seq`, `Papers.«arxiv-2403.18141».e2Seq`,
  `Papers.«arxiv-2403.18141».singlePos0`: elementary analytic parameter sequences and single-site
  positive indicator weight.
* `Papers.«arxiv-2403.18141».literalOkounkovEval`,
  `Papers.«arxiv-2403.18141».erratum_okounkov_spec_recipro`: Section 2.1 specialization
  $p_k \mapsto t_k / k$ (`2D_Toda_mult._schur._main_1_.tex:232`).
* `Papers.«arxiv-2403.18141».erratum_finiteTempZ_formula`: Definition 2.2 normalizing constant
  typo $Z_{t,t',u}$ (`2D_Toda_mult._schur._main_1_.tex:259`).
* `Papers.«arxiv-2403.18141».erratum_borodin_sigma_sign_neg`,
  `Papers.«arxiv-2403.18141».erratum_borodin_scaling_kernel_ne`: Theorem 2.2 (`thm:borodin`,
  `2D_Toda_mult._schur._main_1_.tex:277, 293`).
* `Papers.«arxiv-2403.18141».erratum_boson_fermion_charge_shift_psi`,
  `Papers.«arxiv-2403.18141».erratum_boson_fermion_charge_shift_psiStar`: Section 4.2
  (`eq:bosonfermioncorres`, `2D_Toda_mult._schur._main_1_.tex:507--508, 557, 566`).
* `Papers.«arxiv-2403.18141».erratum_prop_schurpsi_Ztt_typo`: Proposition 4.1 (`prop:schurpsi`,
  `2D_Toda_mult._schur._main_1_.tex:520`).

## Source correspondence

* Section 2.1 (`2D_Toda_mult._schur._main_1_.tex:232`), Section 2.2 Definition 2.2
  (`2D_Toda_mult._schur._main_1_.tex:259`), Section 2.3 Theorem 2.2 (`thm:borodin`,
  `2D_Toda_mult._schur._main_1_.tex:277, 293`), Section 4.2--4.3 (`eq:bosonfermioncorres`,
  `2D_Toda_mult._schur._main_1_.tex:507--508, 557, 566`), and Proposition 4.1 (`prop:schurpsi`,
  `2D_Toda_mult._schur._main_1_.tex:520`).
-/

public section

namespace Papers.arxiv_2403_18141

open Complex Filter Finset Topology
open scoped ENNReal NNReal Matrix

private lemma halfInt_addToInt_apply (x y : HalfInt) : x.addToInt y = x.toInt + y.toInt + 1 := by
  have h := HalfInt.addToInt_neg_left (-x) y
  rw [HalfInt.neg_neg, HalfInt.neg_toInt] at h
  linarith

/-! ### 1. Elementary parameter sequences, weights, and `gammaCoeff` / `jCoeff` formulas -/

/-- Parameter sequence `(1, 0, 0, ...)` supported at mode `k = 1`. -/
noncomputable def e1Seq : ParamSeq := fun k ↦ if k = 1 then 1 else 0

/-- Definitional expansion of `e1Seq`. -/
theorem e1Seq_def : e1Seq = fun k : ℕ+ ↦ if k = 1 then (1 : ℂ) else 0 := by rfl

/-- Pointwise evaluation of `e1Seq`. -/
@[simp, grind =]
theorem e1Seq_apply (k : ℕ+) : e1Seq k = if k = 1 then 1 else 0 := by rfl

/-- Parameter sequence `(0, a, 0, ...)` supported at mode `k = 2`. -/
noncomputable def e2Seq (a : ℂ) : ParamSeq := fun k ↦ if k = 2 then a else 0

/-- Definitional expansion of `e2Seq`. -/
theorem e2Seq_def (a : ℂ) : e2Seq a = fun k : ℕ+ ↦ if k = 2 then a else 0 := by rfl

/-- Pointwise evaluation of `e2Seq`. -/
@[simp, grind =]
theorem e2Seq_apply (a : ℂ) (k : ℕ+) : e2Seq a k = if k = 2 then a else 0 := by rfl

/-- Single-site positive half-integer indicator weight supported at `⟨0⟩` ($1/2$). -/
noncomputable def singlePos0 : HalfInt → ℝ := fun k ↦ if k = ⟨0⟩ then 1 else 0

/-- Definitional expansion of `singlePos0`. -/
theorem singlePos0_def : singlePos0 = fun k : HalfInt ↦ if k = ⟨0⟩ then 1 else 0 := by rfl

/-- Pointwise evaluation of `singlePos0`. -/
@[simp, grind =]
theorem singlePos0_apply (k : HalfInt) : singlePos0 k = if k = ⟨0⟩ then 1 else 0 := by rfl

/-- `e1Seq` has analyticity radius `R` for every `1 < R`. -/
theorem hasAnalyticRadius_e1Seq {R : ℝ} (hR : 1 < R) : HasAnalyticRadius e1Seq R := by
  rw [hasAnalyticRadius_def]
  refine ⟨hR, summable_of_ne_finset_zero (s := {1}) fun n hn ↦ ?_⟩
  rw [Finset.mem_singleton] at hn
  simp [e1Seq_apply, hn]

/-- `e2Seq a` has analyticity radius `R` for every `a : ℂ` and `1 < R`. -/
theorem hasAnalyticRadius_e2Seq (a : ℂ) {R : ℝ} (hR : 1 < R) : HasAnalyticRadius (e2Seq a) R := by
  rw [hasAnalyticRadius_def]
  refine ⟨hR, summable_of_ne_finset_zero (s := {2}) fun n hn ↦ ?_⟩
  rw [Finset.mem_singleton] at hn
  simp [e2Seq_apply, hn]

/-- `singlePos0` satisfies `IsSummableNegWeight`. -/
theorem isSummableNegWeight_singlePos0 : IsSummableNegWeight singlePos0 := by
  rw [isSummableNegWeight_iff]
  refine ⟨fun k ↦ by rw [singlePos0_apply]; split_ifs <;> norm_num, ?_⟩
  have hz : (fun m : ℕ ↦ singlePos0 ⟨-(m : ℤ) - 1⟩) = 0 := by
    ext m
    rw [Pi.zero_apply, singlePos0_apply, ite_eq_right fun h ↦ by
      have : -(m : ℤ) - 1 = 0 := congrArg HalfInt.toInt h
      omega]
  rw [hz]
  exact summable_zero

/-- Closed form `gammaCoeff m (c • e1Seq) = c ^ m / m!`. -/
theorem gammaCoeff_smul_e1Seq (c : ℂ) (m : ℕ) :
    gammaCoeff m (c • e1Seq) = c ^ m / (Nat.factorial m : ℂ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [gammaCoeff_succ, Finset.sum_eq_single 0]
    · simp only [Nat.cast_zero, zero_add, one_mul, Nat.sub_zero, ih]
      change ((m + 1 : ℂ))⁻¹ * ((c • e1Seq) 1 * (c ^ m / (Nat.factorial m : ℂ))) = _
      rw [Pi.smul_apply, smul_eq_mul, e1Seq_apply, ite_eq_left rfl, mul_one,
        Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hm : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      rw [pow_succ']
      field_simp [hm]
    · intro j hj hne
      let jp : ℕ+ := ⟨j + 1, Nat.succ_pos j⟩
      have hj0 : jp ≠ (1 : ℕ+) := by
        intro h
        have hv := congrArg PNat.val h
        change j + 1 = 1 at hv
        omega
      change ((j : ℂ) + 1) * (c • e1Seq) jp * gammaCoeff (m - j) (c • e1Seq) = 0
      rw [Pi.smul_apply, smul_eq_mul, e1Seq_apply, ite_eq_right hj0]
      simp
    · intro h0
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos m)) h0

/-- Closed form `gammaCoeff m e1Seq = 1 / m!`. -/
theorem gammaCoeff_e1Seq (m : ℕ) : gammaCoeff m e1Seq = 1 / (Nat.factorial m : ℂ) := by
  simpa using gammaCoeff_smul_e1Seq 1 m

private lemma gammaCoeff_neg_e1Seq (m : ℕ) :
    gammaCoeff m (-e1Seq) = (-1 : ℂ) ^ m / (Nat.factorial m : ℂ) := by
  simpa [neg_one_smul] using gammaCoeff_smul_e1Seq (-1) m

/-- Closed form `gammaCoeff m (e2Seq a)`. -/
theorem gammaCoeff_e2Seq (a : ℂ) (m : ℕ) :
    gammaCoeff m (e2Seq a) =
      if Even m then a ^ (m / 2) / (Nat.factorial (m / 2) : ℂ) else 0 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | _ | m
    · simp
    · rw [gammaCoeff_succ, Finset.sum_range_one]
      let p1 : ℕ+ := ⟨0 + 1, Nat.succ_pos 0⟩
      have h12 : p1 ≠ (2 : ℕ+) := by
        intro h
        have hv := congrArg PNat.val h
        change 1 = 2 at hv
        omega
      change (((0 : ℕ) : ℂ) + 1)⁻¹ *
          ((((0 : ℕ) : ℂ) + 1) * e2Seq a p1 * gammaCoeff (0 - 0) (e2Seq a)) = _
      rw [e2Seq_apply, ite_eq_right h12]
      simp
    · rw [gammaCoeff_succ, Finset.sum_eq_single 1]
      · have h2 : (⟨1 + 1, Nat.succ_pos 1⟩ : ℕ+) = (2 : ℕ+) := Subtype.ext rfl
        have hm1 : m + 1 - 1 = m := by omega
        rw [h2, e2Seq_apply, ite_eq_left rfl, hm1, ih m (by omega)]
        by_cases hm : Even m
        · have hm2 : Even (m + 2) := by simpa [Nat.even_add] using hm
          rw [ite_eq_left hm2, ite_eq_left hm]
          have hdiv : (m + 2) / 2 = m / 2 + 1 := by omega
          have hm_eq : m = 2 * (m / 2) := by obtain ⟨k, rfl⟩ := hm; omega
          rw [hdiv, Nat.factorial_succ, pow_succ', Nat.cast_mul]
          have hdiv_ne : ((m / 2 : ℕ) : ℂ) + 1 ≠ 0 := by
            exact_mod_cast Nat.succ_ne_zero (m / 2)
          have htwo : ((m + 1 : ℕ) : ℂ) + 1 = 2 * (((m / 2 : ℕ) : ℂ) + 1) := by
            exact_mod_cast (by omega : m + 1 + 1 = 2 * (m / 2 + 1))
          rw [htwo]
          push_cast
          field_simp [hdiv_ne]
          ring
        · have hm2 : ¬ Even (m + 2) := by simpa [Nat.even_add] using hm
          rw [ite_eq_right hm2, ite_eq_right hm]
          simp
      · intro j hj hne
        let jp : ℕ+ := ⟨j + 1, Nat.succ_pos j⟩
        have hj2 : jp ≠ (2 : ℕ+) := by
          intro h
          have hv := congrArg PNat.val h
          change j + 1 = 2 at hv
          omega
        change ((j : ℂ) + 1) * e2Seq a jp * gammaCoeff (m + 1 - j) (e2Seq a) = 0
        rw [e2Seq_apply, ite_eq_right hj2]
        simp
      · intro h1
        exact absurd (Finset.mem_range.mpr (by omega : 1 < m + 2)) h1

/-- Closed form of `jCoeff k t 0`. -/
theorem jCoeff_zero_right (k : ℤ) (t : ParamSeq) :
    jCoeff k t 0 = if 0 ≤ k then gammaCoeff k.toNat t else 0 := by
  rw [jCoeff_def, neg_zero, tsum_eq_single 0]
  · simp
  · intro s hs
    simp [gammaCoeff_zero_param, hs]

/-- Closed form of `jCoeff k 0 t'`. -/
theorem jCoeff_zero_left (k : ℤ) (t' : ParamSeq) :
    jCoeff k 0 t' = if k ≤ 0 then gammaCoeff (-k).toNat (-t') else 0 := by
  rw [← neg_neg k, ← neg_neg t', ← neg_zero, jCoeff_neg_neg_neg, jCoeff_zero_right]
  simp only [neg_nonneg, neg_neg]

/-- Closed form of `jCoeff k 0 0`. -/
theorem jCoeff_zero_zero (k : ℤ) :
    jCoeff k 0 0 = if k = 0 then 1 else 0 := by
  rw [jCoeff_zero_right]
  by_cases hk0 : 0 ≤ k
  · rw [ite_eq_left hk0, gammaCoeff_zero_param]
    by_cases hk : k = 0
    · subst hk; simp
    · have hnt : k.toNat ≠ 0 := by omega
      rw [ite_eq_right hnt, ite_eq_right hk]
  · rw [ite_eq_right hk0, ite_eq_right (by omega : k ≠ 0)]

/-! ### 2. Section 2.1 (`2D_Toda_mult._schur._main_1_.tex:232`): specialization `p_k ↦ t_k / k` -/

/-- Literal algebra homomorphism $p_k \mapsto t_k / k$ printed in
`2D_Toda_mult._schur._main_1_.tex:232`. -/
noncomputable def literalOkounkovEval (t : ParamSeq) : TauCeti.SymmetricFunction ℂ →ₐ[ℂ] ℂ :=
  (MvPolynomial.aeval fun k : ℕ+ ↦ t k / (k : ℂ)).comp
    (TauCeti.SymmetricFunction.psumAlgEquiv ℂ).symm.toAlgHom

/-- Definitional expansion of `literalOkounkovEval`. -/
theorem literalOkounkovEval_def (t : ParamSeq) :
    literalOkounkovEval t = (MvPolynomial.aeval fun k : ℕ+ ↦ t k / (k : ℂ)).comp
      (TauCeti.SymmetricFunction.psumAlgEquiv ℂ).symm.toAlgHom := by rfl

/-- Evaluation of `literalOkounkovEval t` on the $k$-th power-sum generator $p_k$. -/
@[simp, grind =]
theorem literalOkounkovEval_stablePsum (t : ParamSeq) (k : ℕ+) :
    literalOkounkovEval t (DirectSum.of _ (k : ℕ) (TauCeti.stablePsum ℂ k.ne_zero)) =
      t k / (k : ℂ) := by
  simp [literalOkounkovEval_def]

private lemma literalOkounkovEval_eq_okounkovEval (t : ParamSeq) :
    literalOkounkovEval t = okounkovEval (fun k ↦ t k / (k : ℂ) ^ 2) := by
  refine TauCeti.SymmetricFunction.algHom_ext_psum fun k ↦ ?_
  rw [literalOkounkovEval_stablePsum, okounkovEval_stablePsum]
  have hk : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.ne_zero
  field_simp [hk]

/-- Counterexample for Section 2.1 (`2D_Toda_mult._schur._main_1_.tex:232`): under
`p_k ↦ t_k / k` at `t₂ = e2Seq 1`, the Schur sum equals `exp(1/8)` rather than
`Z_{t₂,t₂} = exp(2)`. -/
theorem erratum_okounkov_spec_recipro :
    let t₂ : ParamSeq := e2Seq 1
    HasAnalyticRadius t₂ 2 ∧
      HasSum (fun μ : YoungDiagram ↦
        literalOkounkovEval t₂
          (DirectSum.of _ μ.card (TauCeti.stableSchur ℂ (TauCeti.shapePartition μ))) *
        literalOkounkovEval t₂
          (DirectSum.of _ μ.card (TauCeti.stableSchur ℂ (TauCeti.shapePartition μ))))
        (Complex.exp (1 / 8)) ∧
      zPartFn t₂ t₂ = Complex.exp 2 ∧
      Complex.exp (1 / 8) ≠ Complex.exp 2 := by
  dsimp only
  let t₂ : ParamSeq := e2Seq 1
  let t₂' : ParamSeq := fun k ↦ t₂ k / (k : ℂ) ^ 2
  have ht₂ : HasAnalyticRadius t₂ 2 := hasAnalyticRadius_e2Seq 1 one_lt_two
  have ht₂'_eq : t₂' = e2Seq (1 / 4 : ℂ) := by
    ext k
    dsimp [t₂', t₂]
    rw [e2Seq_apply, e2Seq_apply]
    split_ifs with hk
    · subst hk; norm_num
    · simp
  have ht₂' : HasAnalyticRadius t₂' 2 := ht₂'_eq ▸ hasAnalyticRadius_e2Seq (1 / 4 : ℂ) one_lt_two
  have hsum : HasSum (fun μ : YoungDiagram ↦ schurSpec μ t₂' * schurSpec μ t₂')
      (zPartFn t₂' t₂') := hasSum_schurSpec_mul ht₂' ht₂'
  have hschur : (fun μ : YoungDiagram ↦
      literalOkounkovEval t₂
        (DirectSum.of _ μ.card (TauCeti.stableSchur ℂ (TauCeti.shapePartition μ))) *
      literalOkounkovEval t₂
        (DirectSum.of _ μ.card (TauCeti.stableSchur ℂ (TauCeti.shapePartition μ)))) =
      fun μ : YoungDiagram ↦ schurSpec μ t₂' * schurSpec μ t₂' := by
    ext μ
    rw [literalOkounkovEval_eq_okounkovEval, ← schurSpec_def]
  have hz' : zPartFn t₂' t₂' = Complex.exp (1 / 8) := by
    rw [zPartFn_def, tsum_eq_single (2 : ℕ+)]
    · rw [ht₂'_eq, e2Seq_apply, ite_eq_left rfl]; norm_num
    · intro n hn; rw [ht₂'_eq, e2Seq_apply, ite_eq_right hn]; simp
  have hz : zPartFn t₂ t₂ = Complex.exp 2 := by
    rw [zPartFn_def, tsum_eq_single (2 : ℕ+)]
    · dsimp only [t₂]; rw [e2Seq_apply, ite_eq_left rfl]; norm_num
    · intro n hn; dsimp only [t₂]; rw [e2Seq_apply, ite_eq_right hn]; simp
  have hne : Complex.exp (1 / 8) ≠ Complex.exp 2 := by
    intro h
    have hr : Complex.exp ((1 / 8 : ℝ) : ℂ) = Complex.exp ((2 : ℝ) : ℂ) := by
      simpa using h
    rw [← Complex.ofReal_exp, ← Complex.ofReal_exp] at hr
    have hre := Complex.ofReal_injective hr
    have hlt : Real.exp (1 / 8 : ℝ) < Real.exp 2 := Real.exp_lt_exp.mpr (by norm_num)
    linarith
  exact ⟨ht₂, hschur ▸ hz' ▸ hsum, hz, hne⟩

/-! ### 3. Definition 2.2 (`2D_Toda_mult._schur._main_1_.tex:259`): `Z_{t,t',u}` typo -/

/-- Counterexample for Definition 2.2 (`2D_Toda_mult._schur._main_1_.tex:259`): at `u = 0` and
`t = t' = e1Seq`, `finiteTempZ 0 e1Seq e1Seq = exp 1`, whereas both the outer-product and
inner-product readings of `∏_{k ≥ 1} (1 - u^k)⁻¹ Z_{u^k/(1-u^k) t, t'}` evaluate to
`1 ≠ exp 1`. -/
theorem erratum_finiteTempZ_formula :
    finiteTempZ 0 e1Seq e1Seq = Complex.exp 1 ∧
      (∏' k : ℕ+, (1 - (0 : ℂ) ^ (k : ℕ))⁻¹) *
        zPartFn (fun k ↦ ((0 : ℂ) ^ (k : ℕ) / (1 - (0 : ℂ) ^ (k : ℕ))) * e1Seq k) e1Seq = 1 ∧
      (∏' k : ℕ+, (1 - (0 : ℂ) ^ (k : ℕ))⁻¹ *
        zPartFn (fun m ↦ ((0 : ℂ) ^ (k : ℕ) / (1 - (0 : ℂ) ^ (k : ℕ))) * e1Seq m) e1Seq) = 1 ∧
      (1 : ℂ) ≠ Complex.exp 1 := by
  have hz : finiteTempZ 0 e1Seq e1Seq = Complex.exp 1 := by
    rw [finiteTempZ_zero (hasAnalyticRadius_e1Seq one_lt_two)
      (hasAnalyticRadius_e1Seq one_lt_two), zPartFn_def, tsum_eq_single (1 : ℕ+)] <;>
      simp [e1Seq_apply]
  have hp0 : (fun k : ℕ+ ↦ ((0 : ℂ) ^ (k : ℕ) / (1 - (0 : ℂ) ^ (k : ℕ))) * e1Seq k) = 0 := by
    ext k; simp [zero_pow k.ne_zero]
  have hprod1 : (∏' k : ℕ+, (1 - (0 : ℂ) ^ (k : ℕ))⁻¹) = 1 :=
    (tprod_congr fun k ↦ by simp [zero_pow k.ne_zero]).trans tprod_one
  have houter : (∏' k : ℕ+, (1 - (0 : ℂ) ^ (k : ℕ))⁻¹) *
      zPartFn (fun k ↦ ((0 : ℂ) ^ (k : ℕ) / (1 - (0 : ℂ) ^ (k : ℕ))) * e1Seq k) e1Seq = 1 := by
    rw [hprod1, hp0, zPartFn_zero_left, mul_one]
  have hinner : (∏' k : ℕ+, (1 - (0 : ℂ) ^ (k : ℕ))⁻¹ *
      zPartFn (fun m ↦ ((0 : ℂ) ^ (k : ℕ) / (1 - (0 : ℂ) ^ (k : ℕ))) * e1Seq m) e1Seq) = 1 := by
    refine (tprod_congr fun k ↦ ?_).trans tprod_one
    have hpk : (fun m : ℕ+ ↦
        ((0 : ℂ) ^ (k : ℕ) / (1 - (0 : ℂ) ^ (k : ℕ))) * e1Seq m) = 0 := by
      ext m; simp [zero_pow k.ne_zero]
    rw [hpk, zPartFn_zero_left, mul_one, zero_pow k.ne_zero, sub_zero, inv_one]
  have hne : (1 : ℂ) ≠ Complex.exp 1 := fun h ↦ by
    have hexp : Complex.exp ((1 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by simpa using h.symm
    rw [← Complex.ofReal_exp] at hexp
    linarith [Complex.ofReal_injective hexp, Real.one_lt_exp_iff.mpr zero_lt_one]
  exact ⟨hz, houter, hinner, hne⟩

/-! ### 4. Theorem 2.2 (`thm:borodin`, `2D_Toda_mult._schur._main_1_.tex:277, 293`) -/

/-- Counterexample for Theorem 2.2 (`thm:borodin`, `2D_Toda_mult._schur._main_1_.tex:293`):
using `σ_u(k) = (1 - u^k)⁻¹` instead of `(1 + u^k)⁻¹` makes `det K = -1 < 0` at `u = 1/4`,
`t̃ = t̃' = 0`, `X = {⟨0⟩}`. -/
theorem erratum_borodin_sigma_sign_neg :
    let σ_bad : HalfInt → ℂ := fun k ↦ (((1 - (1 / 4 : ℝ) ^ k.toReal)⁻¹ : ℝ) : ℂ)
    IsNonnegFiniteTempParams (1 / 4) 0 0 ∧
      (Matrix.of fun _ _ : Fin 1 ↦ kernelCoeff 0 0 σ_bad ⟨0⟩ ⟨0⟩).det = (-1 : ℂ) ∧
      ∀ (P : MeasureTheory.Measure (YoungDiagram × ℤ))
        [MeasureTheory.IsProbabilityMeasure P] (E : Set (YoungDiagram × ℤ)),
        ((P E).toReal : ℂ) ≠
          (Matrix.of fun _ _ : Fin 1 ↦ kernelCoeff 0 0 σ_bad ⟨0⟩ ⟨0⟩).det := by
  dsimp only
  let σ_bad : HalfInt → ℂ := fun k ↦ (((1 - (1 / 4 : ℝ) ^ k.toReal)⁻¹ : ℝ) : ℂ)
  have hft : IsNonnegFiniteTempParams (1 / 4) 0 0 := by
    have h0 : (fun k : ℕ+ ↦ star ((0 : ParamSeq) k)) = 0 := by ext; simp
    simpa only [h0] using isNonnegFiniteTempParams_star_self
      (by norm_num : (1 / 4 : ℝ) ∈ Set.Ico (0 : ℝ) 1) (hasAnalyticRadius_zero one_lt_two)
  have hK : kernelCoeff 0 0 σ_bad ⟨0⟩ ⟨0⟩ = (-1 : ℂ) := by
    rw [kernelCoeff_def, tsum_eq_single (⟨-1⟩ : HalfInt)]
    · have ha1 : (⟨0⟩ : HalfInt).addToInt ⟨-1⟩ = 0 := by rw [halfInt_addToInt_apply]; rfl
      have hr : (⟨-1⟩ : HalfInt).toReal = -(1 / 2 : ℝ) := by
        rw [HalfInt.toReal_def]; norm_num
      have hpow : (1 / 4 : ℝ) ^ (-(1 / 2 : ℝ)) = 2 := by
        rw [Real.rpow_neg (by norm_num), show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num,
          ← Real.rpow_natCast (1 / 2 : ℝ) 2, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [ha1]
      simp only [neg_zero, jCoeff_zero_zero, ↓reduceIte, mul_one]
      dsimp only [σ_bad]
      rw [hr, hpow]
      norm_num
    · intro k hk
      have ha1 : (⟨0⟩ : HalfInt).addToInt k ≠ 0 := by
        change (0 : ℤ) + k.toInt + 1 ≠ 0
        intro h
        exact hk (HalfInt.ext (by dsimp; omega))
      rw [jCoeff_zero_zero, ite_eq_right ha1, mul_zero, zero_mul]
  have hdet : (Matrix.of fun _ _ : Fin 1 ↦ kernelCoeff 0 0 σ_bad ⟨0⟩ ⟨0⟩).det = (-1 : ℂ) := by
    rw [Matrix.det_fin_one, Matrix.of_apply, hK]
  refine ⟨hft, hdet, fun P _ E heq ↦ ?_⟩
  rw [hdet] at heq
  have hre := congrArg Complex.re heq
  simp only [Complex.ofReal_re, Complex.neg_re, Complex.one_re] at hre
  linarith [ENNReal.toReal_nonneg (a := P E)]

private lemma neg_e2Seq (a : ℂ) : -e2Seq a = e2Seq (-a) := by
  ext k
  change -(e2Seq a k) = e2Seq (-a) k
  rw [e2Seq_apply, e2Seq_apply]
  split_ifs <;> simp

private lemma norm_gammaCoeff_e2Seq_le (a : ℝ) (ha : 0 ≤ a) (r : ℕ) :
    ‖gammaCoeff r (e2Seq (a : ℂ))‖ ≤ if Even r then a ^ (r / 2) else 0 := by
  rw [gammaCoeff_e2Seq]
  by_cases hr : Even r
  · rw [ite_eq_left hr, ite_eq_left hr, norm_div, norm_pow, Complex.norm_of_nonneg ha,
      Complex.norm_natCast]
    have hfac : (1 : ℝ) ≤ (Nat.factorial (r / 2) : ℝ) := by
      exact_mod_cast Nat.factorial_pos (r / 2)
    exact div_le_self (pow_nonneg ha _) hfac
  · rw [ite_eq_right hr, ite_eq_right hr, norm_zero]

private lemma jCoeff_e2Seq_odd_eq_zero (a : ℂ) {m : ℤ} (hm : ¬ 2 ∣ m) :
    jCoeff m (e2Seq a) (e2Seq a) = 0 := by
  rw [jCoeff_def]
  refine (tsum_congr fun s ↦ ?_).trans tsum_zero
  split_ifs with hs
  · have hne : ¬ (Even (m + (s : ℤ)).toNat ∧ Even s) := by
      rintro ⟨h1, h2⟩
      obtain ⟨k1, hk1⟩ := h1
      obtain ⟨k2, hk2⟩ := h2
      have hnat : ((m + (s : ℤ)).toNat : ℤ) = m + (s : ℤ) := Int.toNat_of_nonneg hs
      exact hm ⟨(k1 : ℤ) - (k2 : ℤ), by omega⟩
    by_cases hs_ev : Even s
    · have h1_odd : ¬ Even (m + (s : ℤ)).toNat := fun h1 ↦ hne ⟨h1, hs_ev⟩
      rw [gammaCoeff_e2Seq a (m + (s : ℤ)).toNat, ite_eq_right h1_odd, zero_mul]
    · rw [neg_e2Seq, gammaCoeff_e2Seq (-a) s, ite_eq_right hs_ev, mul_zero]
  · rfl

private lemma e2Seq_term_norm_le (a : ℝ) (ha : 0 ≤ a) (d : ℤ) (s : ℕ) :
    ‖if 0 ≤ 2 * d + (s : ℤ) then
        gammaCoeff (2 * d + (s : ℤ)).toNat (e2Seq (a : ℂ)) * gammaCoeff s (-e2Seq (a : ℂ))
      else 0‖ ≤
      if 0 ≤ 2 * d + (s : ℤ) ∧ Even s then
        a ^ (d.natAbs + 2 * (if 0 ≤ d then s / 2 else (2 * d + (s : ℤ)).toNat / 2))
      else 0 := by
  by_cases hs0 : 0 ≤ 2 * d + (s : ℤ)
  · by_cases hsev : Even s
    · rw [ite_eq_left hs0, ite_eq_left ⟨hs0, hsev⟩]
      have hnat : ((2 * d + (s : ℤ)).toNat : ℤ) = 2 * d + (s : ℤ) := Int.toNat_of_nonneg hs0
      have hev1 : Even (2 * d + (s : ℤ)).toNat := by
        obtain ⟨l, rfl⟩ := hsev
        refine ⟨(d + (l : ℤ)).toNat, ?_⟩
        omega
      rw [norm_mul, neg_e2Seq]
      have hbd1 := norm_gammaCoeff_e2Seq_le a ha (2 * d + (s : ℤ)).toNat
      rw [ite_eq_left hev1] at hbd1
      have hbd2 : ‖gammaCoeff s (e2Seq (-a : ℂ))‖ ≤ a ^ (s / 2) := by
        rw [gammaCoeff_e2Seq, ite_eq_left hsev, norm_div, norm_pow, norm_neg,
          Complex.norm_of_nonneg ha, Complex.norm_natCast]
        have hfac : (1 : ℝ) ≤ (Nat.factorial (s / 2) : ℝ) := by
          exact_mod_cast Nat.factorial_pos (s / 2)
        exact div_le_self (pow_nonneg ha _) hfac
      refine (mul_le_mul hbd1 hbd2 (norm_nonneg _) (pow_nonneg ha _)).trans_eq ?_
      rw [← pow_add]
      congr 1
      obtain ⟨l, rfl⟩ := hsev
      split_ifs with hd <;> omega
    · rw [ite_eq_left hs0, ite_eq_right (fun h ↦ hsev h.2), norm_mul, neg_e2Seq,
        gammaCoeff_e2Seq (-a : ℂ) s, ite_eq_right hsev, norm_zero, mul_zero]
  · rw [ite_eq_right hs0, ite_eq_right (fun h ↦ hs0 h.1), norm_zero]

private lemma summable_tsum_ite_of_equiv {p : ℕ → Prop} [DecidablePred p]
    {g : ℕ → ℝ} (hg : Summable g)
    (idx : ℕ → ℕ) (e : ℕ ≃ {m : ℕ // p m}) (hidx : ∀ k, idx (e k).1 = k) :
    Summable (fun m : ℕ ↦ if p m then g (idx m) else 0) ∧
      (∑' m : ℕ, if p m then g (idx m) else 0) = ∑' k : ℕ, g k := by
  have heq : (fun m : ℕ ↦ if p m then g (idx m) else 0) =
      {m : ℕ | p m}.indicator (fun m ↦ g (idx m)) := by
    ext m; rw [Set.indicator_apply]; simp
  have hsub : Summable (fun m : {m : ℕ // p m} ↦ g (idx m.1)) :=
    e.summable_iff.mp (hg.congr fun k ↦ by rw [Function.comp_apply, hidx k])
  have hs_ind : Summable ({m : ℕ | p m}.indicator (fun m ↦ g (idx m))) :=
    (summable_subtype_iff_indicator (s := {m : ℕ | p m})).mp hsub
  refine ⟨heq ▸ hs_ind, ?_⟩
  let e' : {m : ℕ // p m} ≃ {m : ℕ | p m} :=
    ⟨fun x ↦ ⟨x.1, x.2⟩, fun x ↦ ⟨x.1, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [heq, ← tsum_subtype {m : ℕ | p m} (fun m ↦ g (idx m)), ← (e.trans e').tsum_eq]
  exact tsum_congr fun k ↦ by simp [e', hidx k]

private def even2dEquiv (d : ℤ) : ℕ ≃ {s : ℕ // 0 ≤ 2 * d + (s : ℤ) ∧ Even s} where
  toFun k :=
    if hd : 0 ≤ d then ⟨2 * k, by omega, ⟨k, by omega⟩⟩
    else ⟨2 * (k + (-d).toNat), by omega, ⟨k + (-d).toNat, by omega⟩⟩
  invFun s := if 0 ≤ d then s.1 / 2 else (2 * d + (s.1 : ℤ)).toNat / 2
  left_inv k := by
    dsimp only
    split_ifs with hd <;> dsimp only <;> omega
  right_inv s := by
    obtain ⟨m, hm1, l, hl⟩ := s
    dsimp only
    split_ifs with hd <;> exact Subtype.ext (by dsimp only; omega)

private lemma summable_e2Seq_jCoeff_terms (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 50) (d : ℤ) :
    Summable (fun s : ℕ ↦ if 0 ≤ 2 * d + (s : ℤ) then
      gammaCoeff (2 * d + (s : ℤ)).toNat (e2Seq (a : ℂ)) *
        gammaCoeff s (-e2Seq (a : ℂ)) else 0) := by
  refine .of_norm ?_
  let idx : ℕ → ℕ := fun s ↦ if 0 ≤ d then s / 2 else (2 * d + (s : ℤ)).toNat / 2
  let g : ℕ → ℝ := fun k ↦ a ^ d.natAbs * (a ^ 2) ^ k
  have hg : Summable g :=
    (summable_geometric_of_lt_one (sq_nonneg a) (by nlinarith)).mul_left (a ^ d.natAbs)
  have hsub := (summable_tsum_ite_of_equiv hg idx (even2dEquiv d) fun k ↦ by
    dsimp only [idx]
    by_cases hd : 0 ≤ d
    · have he : (even2dEquiv d k).1 = 2 * k := by simp [even2dEquiv, hd]
      rw [ite_eq_left hd, he]; omega
    · have he : (even2dEquiv d k).1 = 2 * (k + (-d).toNat) := by simp [even2dEquiv, hd]
      rw [ite_eq_right hd, he]; omega).1
  refine hsub.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun s ↦ ?_
  refine (e2Seq_term_norm_le a ha0 d s).trans ?_
  by_cases hs : 0 ≤ 2 * d + (s : ℤ) ∧ Even s
  · rw [ite_eq_left hs, ite_eq_left hs]
    exact le_of_eq (by dsimp only [g, idx]; rw [← pow_mul, ← pow_add])
  · rw [ite_eq_right hs, ite_eq_right hs]

private lemma norm_jCoeff_e2Seq_le (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 50) (d : ℤ) :
    ‖jCoeff (2 * d) (e2Seq (a : ℂ)) (e2Seq (a : ℂ))‖ ≤ 2 * a ^ d.natAbs := by
  let idx : ℕ → ℕ := fun s ↦ if 0 ≤ d then s / 2 else (2 * d + (s : ℤ)).toNat / 2
  let g : ℕ → ℝ := fun k ↦ a ^ d.natAbs * (1 / 2 : ℝ) ^ k
  have hg : Summable g := summable_geometric_two.mul_left (a ^ d.natAbs)
  have hg_sum : ∑' k : ℕ, g k = 2 * a ^ d.natAbs := by
    rw [tsum_mul_left, tsum_geometric_two]; ring
  obtain ⟨hsub, htsum⟩ := summable_tsum_ite_of_equiv hg idx (even2dEquiv d) fun k ↦ by
    dsimp only [idx]
    by_cases hd : 0 ≤ d
    · have he : (even2dEquiv d k).1 = 2 * k := by simp [even2dEquiv, hd]
      rw [ite_eq_left hd, he]; omega
    · have he : (even2dEquiv d k).1 = 2 * (k + (-d).toNat) := by simp [even2dEquiv, hd]
      rw [ite_eq_right hd, he]; omega
  have hs := summable_e2Seq_jCoeff_terms a ha0 ha1 d
  rw [jCoeff_def]
  refine (norm_tsum_le_tsum_norm hs.norm).trans ?_
  have hpt (s : ℕ) :
      ‖if 0 ≤ 2 * d + (s : ℤ) then
          gammaCoeff (2 * d + (s : ℤ)).toNat (e2Seq (a : ℂ)) *
            gammaCoeff s (-e2Seq (a : ℂ))
        else 0‖ ≤
        if 0 ≤ 2 * d + (s : ℤ) ∧ Even s then g (idx s) else 0 := by
    refine (e2Seq_term_norm_le a ha0 d s).trans ?_
    by_cases hs0 : 0 ≤ 2 * d + (s : ℤ) ∧ Even s
    · rw [ite_eq_left hs0, ite_eq_left hs0]
      dsimp only [g, idx]
      rw [pow_add, pow_mul]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sq_nonneg a) (show a ^ 2 ≤ (1 / 2 : ℝ) by nlinarith) _)
        (pow_nonneg ha0 _)
    · rw [ite_eq_right hs0, ite_eq_right hs0]
  exact (hs.norm.tsum_le_tsum hpt hsub).trans (by rw [htsum, hg_sum])

private def evenNatEquiv : ℕ ≃ {m : ℕ // Even m} where
  toFun k := ⟨2 * k, ⟨k, by omega⟩⟩
  invFun m := m.1 / 2
  left_inv k := by dsimp only; omega
  right_inv m := Subtype.ext (by obtain ⟨l, _⟩ := m.2; dsimp only; omega)

private def oddNatEquiv : ℕ ≃ {m : ℕ // Odd m} where
  toFun k := ⟨2 * k + 1, ⟨k, by omega⟩⟩
  invFun m := m.1 / 2
  left_inv k := by dsimp only; omega
  right_inv m := Subtype.ext (by obtain ⟨l, _⟩ := m.2; dsimp only; omega)

private lemma jCoeff_e2Seq_zero_approx (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 50) :
    ‖jCoeff 0 (e2Seq (a : ℂ)) (e2Seq (a : ℂ)) - (1 - (a : ℂ) ^ 2)‖ ≤ 2 * a ^ 4 := by
  have hs := summable_e2Seq_jCoeff_terms a ha0 ha1 0
  rw [show (0 : ℤ) = 2 * 0 by rfl, jCoeff_def, ← hs.sum_add_tsum_nat_add 4]
  have hhead : (∑ s ∈ Finset.range 4, if 0 ≤ 2 * (0 : ℤ) + (s : ℤ) then
      gammaCoeff (2 * (0 : ℤ) + (s : ℤ)).toNat (e2Seq (a : ℂ)) *
        gammaCoeff s (-e2Seq (a : ℂ))
      else 0) = 1 - (a : ℂ) ^ 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Int.mul_zero, zero_add, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast,
      neg_e2Seq, gammaCoeff_e2Seq]
    norm_num [Nat.even_iff, Nat.factorial]
    ring
  rw [hhead, add_sub_cancel_left]
  have htail := (summable_nat_add_iff 4).mpr hs
  refine (norm_tsum_le_tsum_norm htail.norm).trans ?_
  let g : ℕ → ℝ := fun k ↦ a ^ 4 * (1 / 2 : ℝ) ^ k
  have hg : Summable g := summable_geometric_two.mul_left (a ^ 4)
  obtain ⟨hsub, hsum2⟩ := summable_tsum_ite_of_equiv hg (· / 2) evenNatEquiv (fun k ↦ by
    dsimp [evenNatEquiv]; omega)
  have hpt (m : ℕ) :
      ‖if 0 ≤ 2 * (0 : ℤ) + ((m + 4 : ℕ) : ℤ) then
          gammaCoeff (2 * (0 : ℤ) + ((m + 4 : ℕ) : ℤ)).toNat (e2Seq (a : ℂ)) *
            gammaCoeff (m + 4) (-e2Seq (a : ℂ))
        else 0‖ ≤ if Even m then g (m / 2) else 0 := by
    refine (e2Seq_term_norm_le a ha0 0 (m + 4)).trans ?_
    simp only [Int.mul_zero, zero_add, Int.natCast_nonneg, le_refl, true_and, Int.natAbs_zero,
      Nat.even_add, show Even 4 by decide, iff_true, ↓reduceIte]
    split_ifs with hm
    · dsimp only [g]
      have hexp : (m + 4) / 2 = 2 + m / 2 := by omega
      rw [hexp, mul_add, pow_add, pow_mul, show (a ^ 2) ^ 2 = a ^ 4 by ring]
      exact mul_le_mul_of_nonneg_left
        (by
          rw [pow_mul]
          exact pow_le_pow_left₀ (sq_nonneg a) (show a ^ 2 ≤ (1 / 2 : ℝ) by nlinarith) _)
        (pow_nonneg ha0 4)
    · rfl
  refine (htail.norm.tsum_le_tsum hpt hsub).trans ?_
  rw [hsum2, tsum_mul_left, tsum_geometric_two]; ring_nf; exact le_rfl

private lemma jCoeff_e2Seq_two_approx (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 50) :
    ‖jCoeff 2 (e2Seq (a : ℂ)) (e2Seq (a : ℂ)) - (a : ℂ)‖ ≤ 2 * a ^ 3 := by
  have hs := summable_e2Seq_jCoeff_terms a ha0 ha1 1
  rw [show (2 : ℤ) = 2 * 1 by rfl, jCoeff_def, ← hs.sum_add_tsum_nat_add 2]
  have hhead : (∑ s ∈ Finset.range 2, if 0 ≤ 2 * (1 : ℤ) + (s : ℤ) then
      gammaCoeff (2 * (1 : ℤ) + (s : ℤ)).toNat (e2Seq (a : ℂ)) *
        gammaCoeff s (-e2Seq (a : ℂ))
      else 0) = (a : ℂ) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, neg_e2Seq]
    simp only [gammaCoeff_e2Seq]
    norm_num [Nat.even_iff, Nat.factorial]
  rw [hhead, add_sub_cancel_left]
  have htail := (summable_nat_add_iff 2).mpr hs
  refine (norm_tsum_le_tsum_norm htail.norm).trans ?_
  let g : ℕ → ℝ := fun k ↦ a ^ 3 * (1 / 2 : ℝ) ^ k
  have hg : Summable g := summable_geometric_two.mul_left (a ^ 3)
  obtain ⟨hsub, hsum2⟩ := summable_tsum_ite_of_equiv hg (· / 2) evenNatEquiv (fun k ↦ by
    dsimp [evenNatEquiv]; omega)
  have hpt (m : ℕ) :
      ‖if 0 ≤ 2 * (1 : ℤ) + ((m + 2 : ℕ) : ℤ) then
          gammaCoeff (2 * (1 : ℤ) + ((m + 2 : ℕ) : ℤ)).toNat (e2Seq (a : ℂ)) *
            gammaCoeff (m + 2) (-e2Seq (a : ℂ))
        else 0‖ ≤ if Even m then g (m / 2) else 0 := by
    refine (e2Seq_term_norm_le a ha0 1 (m + 2)).trans ?_
    have h0 : 0 ≤ 2 * (1 : ℤ) + ((m + 2 : ℕ) : ℤ) := by omega
    have h1 : (0 : ℤ) ≤ 1 := by omega
    simp only [h0, true_and, h1, ↓reduceIte, Int.natAbs_one, Nat.even_add,
      show Even 2 by decide, iff_true]
    split_ifs with hm
    · dsimp only [g]
      have hexp : 1 + 2 * ((m + 2) / 2) = 3 + 2 * (m / 2) := by omega
      rw [hexp, pow_add, pow_mul]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sq_nonneg a) (show a ^ 2 ≤ (1 / 2 : ℝ) by nlinarith) _)
        (pow_nonneg ha0 3)
    · rfl
  refine (htail.norm.tsum_le_tsum hpt hsub).trans ?_
  rw [hsum2, tsum_mul_left, tsum_geometric_two]; ring_nf; exact le_rfl

private lemma jCoeff_e2Seq_neg_two_approx (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 50) :
    ‖jCoeff (-2) (e2Seq (a : ℂ)) (e2Seq (a : ℂ)) + (a : ℂ)‖ ≤ 2 * a ^ 3 := by
  have hs := summable_e2Seq_jCoeff_terms a ha0 ha1 (-1)
  rw [show (-2 : ℤ) = 2 * (-1) by rfl, jCoeff_def, ← hs.sum_add_tsum_nat_add 3]
  have hhead : (∑ s ∈ Finset.range 3, if 0 ≤ 2 * (-1 : ℤ) + (s : ℤ) then
      gammaCoeff (2 * (-1 : ℤ) + (s : ℤ)).toNat (e2Seq (a : ℂ)) *
        gammaCoeff s (-e2Seq (a : ℂ))
      else 0) = -(a : ℂ) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, neg_e2Seq]
    simp only [gammaCoeff_e2Seq]; norm_num [Nat.even_iff, Nat.factorial]
  rw [hhead, add_right_comm, neg_add_cancel, zero_add]
  have htail := (summable_nat_add_iff 3).mpr hs
  let g : ℕ → ℝ := fun k ↦ a ^ 3 * (1 / 2 : ℝ) ^ k
  obtain ⟨hsub, hsum2⟩ := summable_tsum_ite_of_equiv (summable_geometric_two.mul_left (a ^ 3))
    (· / 2) oddNatEquiv fun k ↦ by dsimp [oddNatEquiv]; omega
  refine (norm_tsum_le_tsum_norm htail.norm).trans
    ((htail.norm.tsum_le_tsum (fun m ↦ ?_) hsub).trans
      (by rw [hsum2, tsum_mul_left, tsum_geometric_two]; ring_nf; exact le_rfl))
  refine (e2Seq_term_norm_le a ha0 (-1) (m + 3)).trans ?_
  have hev : Even (m + 3) ↔ Odd m := by
    rw [Nat.even_add, show Even 3 ↔ False by decide, iff_false, Nat.not_even_iff_odd]
  simp only [show 0 ≤ 2 * (-1 : ℤ) + ((m + 3 : ℕ) : ℤ) by omega, true_and,
    show ¬ (0 : ℤ) ≤ -1 by omega, ↓reduceIte, Int.natAbs_neg, Int.natAbs_one, hev]
  split_ifs with hm
  · obtain ⟨l, rfl⟩ := hm
    have hexp : 1 + 2 * ((2 * (-1 : ℤ) + (((2 * l + 1) + 3 : ℕ) : ℤ)).toNat / 2) =
        3 + 2 * ((2 * l + 1) / 2) := by omega
    rw [hexp, pow_add, pow_mul]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sq_nonneg a) (by nlinarith) _) (pow_nonneg ha0 3)
  · rfl

private noncomputable def borodinSigma (k : HalfInt) : ℂ :=
  (((1 + (1 / 4 : ℝ) ^ k.toReal)⁻¹ : ℝ) : ℂ)

private noncomputable def borodinKernelTerm (a : ℝ) (r : ℤ) : ℂ :=
  borodinSigma ⟨r - 1⟩ * (jCoeff r (e2Seq (a : ℂ)) (e2Seq (a : ℂ))) ^ 2

private lemma norm_mul_sq_sub_sq_le {c x y : ℂ} {δ : ℝ} (hxy : ‖x - y‖ ≤ δ) :
    ‖c * x ^ 2 - c * y ^ 2‖ ≤ ‖c‖ * (δ + 2 * ‖y‖) * δ := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hxy
  rw [show c * x ^ 2 - c * y ^ 2 = c * (((x - y) + 2 * y) * (x - y)) by ring, norm_mul, norm_mul]
  have h1 : ‖(x - y) + 2 * y‖ ≤ δ + 2 * ‖y‖ :=
    (norm_add_le _ _).trans (by rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]; gcongr)
  calc ‖c‖ * (‖(x - y) + 2 * y‖ * ‖x - y‖) ≤ ‖c‖ * ((δ + 2 * ‖y‖) * δ) := by gcongr
    _ = ‖c‖ * (δ + 2 * ‖y‖) * δ := by ring

private lemma four_inv_rpow_half (k : ℤ) : (1 / 4 : ℝ) ^ ((k : ℝ) / 2) = (2 : ℝ) ^ (-k) := by
  rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℤ) by norm_num, ← Real.rpow_intCast (2 : ℝ) (-2),
    ← Real.rpow_mul (by norm_num), show ((-2 : ℤ) : ℝ) * ((k : ℝ) / 2) = ((-k : ℤ) : ℝ) by
      push_cast; ring, Real.rpow_intCast]

private lemma kernelCoeff_e2Seq_approx (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 50) :
    ‖kernelCoeff (e2Seq (a : ℂ)) (e2Seq (a : ℂ)) borodinSigma ⟨0⟩ ⟨0⟩ -
      (1 / 3 + (25 / 99 : ℂ) * (a : ℂ) ^ 2)‖ ≤ 20 * a ^ 4 := by
  let t : ParamSeq := e2Seq (a : ℂ)
  let f : ℤ → ℂ := borodinKernelTerm a
  have hk_eq : kernelCoeff t t borodinSigma ⟨0⟩ ⟨0⟩ = ∑' r : ℤ, f r := by
    rw [kernelCoeff_def, ← ((Equiv.subRight (1 : ℤ)).trans HalfInt.equivInt.symm).tsum_eq]
    refine tsum_congr fun r ↦ ?_
    change borodinSigma ⟨r - 1⟩ * jCoeff ((⟨0⟩ : HalfInt).addToInt ⟨r - 1⟩) t t *
        jCoeff (-((⟨0⟩ : HalfInt).addToInt ⟨r - 1⟩)) (-t) (-t) = _
    rw [show (⟨0⟩ : HalfInt).addToInt ⟨r - 1⟩ = r by rw [halfInt_addToInt_apply]; dsimp; ring,
      jCoeff_neg_neg_neg, mul_assoc, ← sq]; rfl
  have hσ_norm (k : HalfInt) : ‖borodinSigma k‖ ≤ 1 := by
    rw [borodinSigma, Complex.norm_real, Real.norm_eq_abs, abs_inv]
    have hpos : 0 < (1 / 4 : ℝ) ^ k.toReal := Real.rpow_pos_of_pos (by norm_num) _
    rw [abs_of_pos (by linarith)]; exact inv_le_one_of_one_le₀ (by linarith)
  let g : ℤ → ℝ := fun d ↦ 4 * (a ^ 2) ^ d.natAbs
  have hf_even_le (d : ℤ) : ‖f (2 * d)‖ ≤ g d := by
    dsimp only [f]; rw [borodinKernelTerm, norm_mul, norm_pow]
    calc ‖borodinSigma ⟨2 * d - 1⟩‖ * ‖jCoeff (2 * d) t t‖ ^ 2
        ≤ 1 * (2 * a ^ d.natAbs) ^ 2 := mul_le_mul (hσ_norm _)
          (pow_le_pow_left₀ (norm_nonneg _) (norm_jCoeff_e2Seq_le a ha0 ha1 d) 2)
          (sq_nonneg _) zero_le_one
      _ = g d := by dsimp [g]; rw [mul_pow, ← pow_mul, mul_comm d.natAbs 2, pow_mul]; norm_num
  have ha2_lt : a ^ 2 < 1 := by nlinarith
  have hg_nat : Summable (fun n : ℕ ↦ g (n : ℤ)) :=
    (summable_geometric_of_lt_one (sq_nonneg a) ha2_lt).mul_left 4
  have hg_neg1 : Summable (fun n : ℕ ↦ g (-((n : ℤ) + 1))) :=
    ((summable_geometric_of_lt_one (sq_nonneg a) ha2_lt).mul_left (4 * a ^ 2)).congr fun n ↦ by
      dsimp [g]; rw [show (-((n : ℤ) + 1)).natAbs = n + 1 by omega, pow_succ']; ring
  have hg_sum : Summable g := summable_int_iff_summable_nat_and_neg.mpr ⟨hg_nat,
    (summable_geometric_of_lt_one (sq_nonneg a) ha2_lt).mul_left 4 |>.congr fun n ↦ by simp [g]⟩
  have hf_even_sum : Summable (fun d : ℤ ↦ f (2 * d)) := hg_sum.of_norm_bounded hf_even_le
  let evEquiv : ℤ ≃ ({r : ℤ | 2 ∣ r} : Set ℤ) :=
    ⟨fun d ↦ ⟨2 * d, d, rfl⟩, fun r ↦ r.1 / 2, fun d ↦ by dsimp; omega,
      fun r ↦ by obtain ⟨k, hk⟩ := r.2; exact Subtype.ext (by dsimp; omega)⟩
  have htsum_even : (∑' r : ℤ, f r) = ∑' d : ℤ, f (2 * d) := by
    have hsupp : Function.support f ⊆ {r : ℤ | 2 ∣ r} := fun r hr ↦ by_contra fun hnd ↦
      hr (by dsimp only [f]; rw [borodinKernelTerm, jCoeff_e2Seq_odd_eq_zero (a : ℂ) hnd]; simp)
    rw [← tsum_subtype_eq_of_support_subset hsupp, ← evEquiv.tsum_eq]; rfl
  let s : Finset ℤ := {-1, 0, 1}
  have hσ_m1 : borodinSigma ⟨-1⟩ = (1 / 3 : ℂ) := by
    rw [borodinSigma, show (⟨-1⟩ : HalfInt).toReal = ((-1 : ℤ) : ℝ) / 2 by
      rw [HalfInt.toReal_def]; norm_num, four_inv_rpow_half]; norm_num
  have hσ_1 : borodinSigma ⟨1⟩ = (8 / 9 : ℂ) := by
    rw [borodinSigma, show (⟨1⟩ : HalfInt).toReal = ((3 : ℤ) : ℝ) / 2 by
      rw [HalfInt.toReal_def]; norm_num, four_inv_rpow_half]; norm_num
  have hσ_m3 : borodinSigma ⟨-3⟩ = (1 / 33 : ℂ) := by
    rw [borodinSigma, show (⟨-3⟩ : HalfInt).toReal = ((-5 : ℤ) : ℝ) / 2 by
      rw [HalfInt.toReal_def]; norm_num, four_inv_rpow_half]; norm_num
  have htail_bd : ‖∑' d : ↑((s : Set ℤ)ᶜ), f (2 * d.1)‖ ≤ 9 * a ^ 4 := by
    have hns : Summable (fun d : ↑((s : Set ℤ)ᶜ) ↦ ‖f (2 * d.1)‖) := (hf_even_sum.subtype _).norm
    have h1 : (∑' d : ↑((s : Set ℤ)ᶜ), ‖f (2 * d.1)‖) ≤ ∑' d : ↑((s : Set ℤ)ᶜ), g d.1 :=
      Summable.tsum_le_tsum (fun d ↦ hf_even_le d.1) hns (hg_sum.subtype _)
    refine (norm_tsum_le_tsum_norm hns).trans (h1.trans ?_)
    have hsum_g_s : ∑ d ∈ s, g d = 4 + 8 * a ^ 2 := by
      dsimp [s, g]; rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton]; simp; ring
    have hg_tot : ∑' d : ℤ, g d = 4 * (1 - a ^ 2)⁻¹ + 4 * a ^ 2 * (1 - a ^ 2)⁻¹ := by
      rw [tsum_of_nat_of_neg_add_one hg_nat hg_neg1]
      have h1 : ∑' n : ℕ, g (n : ℤ) = 4 * (1 - a ^ 2)⁻¹ := by
        simp [g, tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg a) ha2_lt]
      have h2 : ∑' n : ℕ, g (-((n : ℤ) + 1)) = 4 * a ^ 2 * (1 - a ^ 2)⁻¹ := by
        have hcon : (fun n : ℕ ↦ g (-((n : ℤ) + 1))) = fun n : ℕ ↦ 4 * a ^ 2 * (a ^ 2) ^ n := by
          ext n; dsimp [g]; rw [show (-((n : ℤ) + 1)).natAbs = n + 1 by omega, pow_succ']; ring
        rw [hcon, tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg a) ha2_lt]
      rw [h1, h2]
    have hsub_g : ∑' d : ↑((s : Set ℤ)ᶜ), g d.1 =
        (4 * (1 - a ^ 2)⁻¹ + 4 * a ^ 2 * (1 - a ^ 2)⁻¹) - (4 + 8 * a ^ 2) := by
      linarith [hg_sum.sum_add_tsum_compl (s := s), hsum_g_s, hg_tot]
    have h1ma : 0 < 1 - a ^ 2 := by nlinarith
    have hnum : (4 * (1 - a ^ 2)⁻¹ + 4 * a ^ 2 * (1 - a ^ 2)⁻¹) - (4 + 8 * a ^ 2) =
        8 * a ^ 4 / (1 - a ^ 2) := by field_simp [h1ma.ne']; ring
    rw [hsub_g, hnum, div_le_iff₀ h1ma]
    nlinarith [pow_nonneg ha0 4, show a ^ 2 ≤ 1 / 2500 by nlinarith]
  have hf0_bd : ‖f 0 - (1 / 3 - (2 / 3 : ℂ) * (a : ℂ) ^ 2)‖ ≤ 3 * a ^ 4 := by
    have hf0_eq : f 0 = (1 / 3 : ℂ) * (jCoeff 0 t t) ^ 2 := by
      dsimp only [f]; rw [borodinKernelTerm, show (0 : ℤ) - 1 = -1 by rfl, hσ_m1]
    have hbd := norm_mul_sq_sub_sq_le (c := (1 / 3 : ℂ)) (jCoeff_e2Seq_zero_approx a ha0 ha1)
    have hy : ‖1 - (a : ℂ) ^ 2‖ ≤ 1 := by
      rw [show (1 - (a : ℂ) ^ 2) = ((1 - a ^ 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_of_nonneg (by nlinarith)]; nlinarith
    have h13 : ‖(1 / 3 : ℂ)‖ = (1 / 3 : ℝ) := by
      rw [show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by norm_num, Complex.norm_real]; norm_num
    have hsq : ‖(1 / 3 : ℂ) * (jCoeff 0 t t) ^ 2 - (1 / 3 : ℂ) * (1 - (a : ℂ) ^ 2) ^ 2‖ ≤
        2 * a ^ 4 := by
      refine hbd.trans ?_; rw [h13]
      have : (2 * a ^ 4 + 2 * ‖1 - (a : ℂ) ^ 2‖) ≤ 3 := by
        nlinarith [show a ^ 4 ≤ 1 / 1000 by nlinarith [sq_nonneg (a ^ 2)]]
      nlinarith [pow_nonneg ha0 4]
    have hid0 : f 0 - (1 / 3 - (2 / 3 : ℂ) * (a : ℂ) ^ 2) =
        ((1 / 3 : ℂ) * (jCoeff 0 t t) ^ 2 - (1 / 3 : ℂ) * (1 - (a : ℂ) ^ 2) ^ 2) +
          (1 / 3 : ℂ) * (a : ℂ) ^ 4 := by rw [hf0_eq]; ring
    rw [hid0]; refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_pow, Complex.norm_of_nonneg ha0, h13]; linarith [pow_nonneg ha0 4]
  have hf2_bd : ‖f 2 - (8 / 9 : ℂ) * (a : ℂ) ^ 2‖ ≤ 6 * a ^ 4 := by
    have hf2_eq : f 2 = (8 / 9 : ℂ) * (jCoeff 2 t t) ^ 2 := by
      dsimp only [f]; rw [borodinKernelTerm, show (2 : ℤ) - 1 = 1 by rfl, hσ_1]
    have hbd := norm_mul_sq_sub_sq_le (c := (8 / 9 : ℂ)) (jCoeff_e2Seq_two_approx a ha0 ha1)
    have h89 : ‖(8 / 9 : ℂ)‖ = (8 / 9 : ℝ) := by
      rw [show (8 / 9 : ℂ) = ((8 / 9 : ℝ) : ℂ) by norm_num, Complex.norm_real]; norm_num
    rw [← hf2_eq, h89, Complex.norm_of_nonneg ha0] at hbd
    refine hbd.trans ?_
    have h2 : a ^ 2 ≤ 1 / 2 := by nlinarith
    have h6 : a ^ 6 ≤ a ^ 4 / 2 := by nlinarith [pow_nonneg ha0 4]
    rw [show (8 / 9 : ℝ) * (2 * a ^ 3 + 2 * a) * (2 * a ^ 3) =
      32 / 9 * a ^ 6 + 32 / 9 * a ^ 4 by ring]
    linarith [pow_nonneg ha0 4]
  have hfm2_bd : ‖f (-2) - (1 / 33 : ℂ) * (a : ℂ) ^ 2‖ ≤ 1 * a ^ 4 := by
    have hfm2_eq : f (-2) = (1 / 33 : ℂ) * (jCoeff (-2) t t) ^ 2 := by
      dsimp only [f]; rw [borodinKernelTerm, show (-2 : ℤ) - 1 = -3 by rfl, hσ_m3]
    have hj := jCoeff_e2Seq_neg_two_approx a ha0 ha1
    rw [← sub_neg_eq_add] at hj
    have hbd := norm_mul_sq_sub_sq_le (c := (1 / 33 : ℂ)) hj
    have h133 : ‖(1 / 33 : ℂ)‖ = (1 / 33 : ℝ) := by
      rw [show (1 / 33 : ℂ) = ((1 / 33 : ℝ) : ℂ) by norm_num, Complex.norm_real]; norm_num
    rw [← hfm2_eq, neg_sq, h133, norm_neg, Complex.norm_of_nonneg ha0] at hbd
    refine hbd.trans ?_
    have h2 : a ^ 2 ≤ 1 := by nlinarith
    nlinarith [pow_nonneg ha0 4, show a ^ 6 ≤ a ^ 4 by nlinarith [pow_nonneg ha0 4]]
  have hsum_s : ∑ d ∈ s, f (2 * d) = f (-2) + f 0 + f 2 := by
    dsimp [s]; rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]; ring
  have hid : kernelCoeff t t borodinSigma ⟨0⟩ ⟨0⟩ - (1 / 3 + (25 / 99 : ℂ) * (a : ℂ) ^ 2) =
      (f 0 - (1 / 3 - (2 / 3 : ℂ) * (a : ℂ) ^ 2)) + (f 2 - (8 / 9 : ℂ) * (a : ℂ) ^ 2) +
        (f (-2) - (1 / 33 : ℂ) * (a : ℂ) ^ 2) + ∑' d : ↑((s : Set ℤ)ᶜ), f (2 * d.1) := by
    rw [hk_eq, htsum_even, ← hf_even_sum.sum_add_tsum_compl (s := s), hsum_s]; ring
  rw [hid]
  grw [norm_add_le, norm_add_le, norm_add_le, hf0_bd, hf2_bd, hfm2_bd, htail_bd]
  linarith [pow_nonneg ha0 4]

/-- Counterexample for Theorem 2.2 (`thm:borodin`, `2D_Toda_mult._schur._main_1_.tex:277`):
at `u = 1 / 4` and `t_tilde = e2Seq (1 / 100)`, the literal scalar rescaling
`(1 - u)⁻¹ • t_tilde` gives a different correlation kernel entry `K(⟨0⟩, ⟨0⟩)` than the
coordinatewise rescaling `k ↦ (1 - u ^ k)⁻¹ * t_tilde k`. -/
theorem erratum_borodin_scaling_kernel_ne :
    let u : ℝ := 1 / 4
    let t_tilde : ParamSeq := e2Seq (1 / 100 : ℂ)
    let t_bad : ParamSeq := ((1 - u : ℝ)⁻¹ : ℂ) • t_tilde
    let t_true : ParamSeq := fun k ↦ (1 - (u : ℂ) ^ (k : ℕ))⁻¹ * t_tilde k
    let σ_u : HalfInt → ℂ := fun k ↦ (((1 + u ^ k.toReal)⁻¹ : ℝ) : ℂ)
    IsNonnegFiniteTempParams u t_tilde t_tilde ∧
      kernelCoeff t_bad t_bad σ_u ⟨0⟩ ⟨0⟩ ≠ kernelCoeff t_true t_true σ_u ⟨0⟩ ⟨0⟩ := by
  dsimp only
  let u : ℝ := 1 / 4
  let t_tilde : ParamSeq := e2Seq (1 / 100 : ℂ)
  let t_bad : ParamSeq := ((1 - u : ℝ)⁻¹ : ℂ) • t_tilde
  let t_true : ParamSeq := fun k ↦ (1 - (u : ℂ) ^ (k : ℕ))⁻¹ * t_tilde k
  let σ_u : HalfInt → ℂ := fun k ↦ (((1 + u ^ k.toReal)⁻¹ : ℝ) : ℂ)
  have hstar : (fun k ↦ star (t_tilde k)) = t_tilde := by
    ext k; dsimp [t_tilde]; rw [e2Seq_apply]; split_ifs <;> simp [Complex.ext_iff]
  have hft : IsNonnegFiniteTempParams u t_tilde t_tilde :=
    (congrArg (IsNonnegFiniteTempParams u t_tilde) hstar).mp
      (isNonnegFiniteTempParams_star_self (by norm_num : u ∈ Set.Ico (0 : ℝ) 1)
        (hasAnalyticRadius_e2Seq (1 / 100 : ℂ) one_lt_two))
  have hbad_eq : t_bad = e2Seq ((1 / 75 : ℝ) : ℂ) := by
    ext k; dsimp [t_bad, t_tilde, u]; rw [e2Seq_apply, e2Seq_apply]; split_ifs <;> norm_num
  have htrue_eq : t_true = e2Seq ((4 / 375 : ℝ) : ℂ) := by
    ext k; dsimp [t_true, t_tilde, u]; rw [e2Seq_apply, e2Seq_apply]
    split_ifs with hk <;> [subst hk; skip] <;> norm_num
  have hσ_eq : σ_u = borodinSigma := rfl
  refine ⟨hft, fun hK ↦ ?_⟩
  have hKbad : kernelCoeff t_bad t_bad σ_u ⟨0⟩ ⟨0⟩ =
      kernelCoeff (e2Seq ((1 / 75 : ℝ) : ℂ)) (e2Seq ((1 / 75 : ℝ) : ℂ)) borodinSigma ⟨0⟩ ⟨0⟩ := by
    rw [hbad_eq, hσ_eq]
  have hKtrue : kernelCoeff t_true t_true σ_u ⟨0⟩ ⟨0⟩ =
      kernelCoeff (e2Seq ((4 / 375 : ℝ) : ℂ)) (e2Seq ((4 / 375 : ℝ) : ℂ)) borodinSigma
        ⟨0⟩ ⟨0⟩ := by rw [htrue_eq, hσ_eq]
  have hbd1 : ‖kernelCoeff t_bad t_bad σ_u ⟨0⟩ ⟨0⟩ -
      (1 / 3 + (25 / 99 : ℂ) * ((1 / 75 : ℝ) : ℂ) ^ 2)‖ ≤ 20 * (1 / 75 : ℝ) ^ 4 := by
    rw [hKbad]; exact kernelCoeff_e2Seq_approx (1 / 75) (by norm_num) (by norm_num)
  have hbd2 : ‖kernelCoeff t_bad t_bad σ_u ⟨0⟩ ⟨0⟩ -
      (1 / 3 + (25 / 99 : ℂ) * ((4 / 375 : ℝ) : ℂ) ^ 2)‖ ≤ 20 * (4 / 375 : ℝ) ^ 4 := by
    rw [hK, hKtrue]; exact kernelCoeff_e2Seq_approx (4 / 375) (by norm_num) (by norm_num)
  have hdiff : ‖((1 / 61875 : ℝ) : ℂ)‖ ≤ 20 * (4 / 375 : ℝ) ^ 4 + 20 * (1 / 75 : ℝ) ^ 4 := by
    have heq : ((1 / 61875 : ℝ) : ℂ) =
        (kernelCoeff t_bad t_bad σ_u ⟨0⟩ ⟨0⟩ -
          (1 / 3 + (25 / 99 : ℂ) * ((4 / 375 : ℝ) : ℂ) ^ 2)) -
        (kernelCoeff t_bad t_bad σ_u ⟨0⟩ ⟨0⟩ -
          (1 / 3 + (25 / 99 : ℂ) * ((1 / 75 : ℝ) : ℂ) ^ 2)) := by push_cast; ring
    rw [heq]; exact (norm_sub_le _ _).trans (add_le_add hbd2 hbd1)
  rw [Complex.norm_real] at hdiff; norm_num at hdiff

/-! ### 5. Section 4.2 (`eq:bosonfermioncorres`): Boson--Fermion charge shift -/

private lemma fockPairing_smul_left (c : ℂ) (u v : WedgeHilbert) :
    fockPairing (c • u) v = c * fockPairing u v := by
  rw [fockPairing_def, fockPairing_def, ← tsum_mul_left]
  exact tsum_congr fun S ↦ by rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]

private lemma fockPairing_smul_right (c : ℂ) (u v : WedgeHilbert) :
    fockPairing u (c • v) = c * fockPairing u v := by
  rw [fockPairing_comm, fockPairing_smul_left, fockPairing_comm]

private lemma fockPairing_add_left (u₁ u₂ v : WedgeHilbert) :
    fockPairing (u₁ + u₂) v = fockPairing u₁ v + fockPairing u₂ v := by
  rw [fockPairing_def, fockPairing_def, fockPairing_def,
    ← (summable_norm_mul_of_wedgeHilbert u₁ v).of_norm.tsum_add
      (summable_norm_mul_of_wedgeHilbert u₂ v).of_norm]
  exact tsum_congr fun S ↦ by rw [lp.coeFn_add, Pi.add_apply, add_mul]

private lemma fockPairing_sub_left (u₁ u₂ v : WedgeHilbert) :
    fockPairing (u₁ - u₂) v = fockPairing u₁ v - fockPairing u₂ v := by
  have h := fockPairing_add_left (u₁ - u₂) u₂ v
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private lemma fockPairing_sum_left {ι : Type*} (s : Finset ι) (u : ι → WedgeHilbert)
    (v : WedgeHilbert) : fockPairing (∑ i ∈ s, u i) v = ∑ i ∈ s, fockPairing (u i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fockPairing_def]
  | insert i s his ih => rw [Finset.sum_insert his, Finset.sum_insert his, fockPairing_add_left, ih]

private lemma fockPairing_sum_right {ι : Type*} (s : Finset ι) (u : WedgeHilbert)
    (v : ι → WedgeHilbert) : fockPairing u (∑ i ∈ s, v i) = ∑ i ∈ s, fockPairing u (v i) := by
  simp_rw [fockPairing_comm u, fockPairing_sum_left]

/-- Counterexample for Section 4.2 (`eq:bosonfermioncorres`,
`2D_Toda_mult._schur._main_1_.tex:507, 557`): evaluating `ψ(1/4) v_0` against `v_1` gives
`(1/4)^(1/2) = 1/2`, whereas the literal `z^{C}` factor yields `z^{0+1} = 1/4 ≠ 1/2`. -/
theorem erratum_boson_fermion_charge_shift_psi :
    (∑' k : ℤ, ((1 / 4 : ℂ) ^ k * (1 / 2 : ℂ)) *
        fockPairing (psiCLM ⟨k⟩ (vacuumVec 0)) (vacuumVec 1)) = (1 / 2 : ℂ) ∧
      ((1 / 4 : ℂ) ^ (0 + 1 : ℤ) *
        fockPairing (gammaMinusVac (shiftUnit (1 / 4)) 1) (vacuumVec 1)) = (1 / 4 : ℂ) ∧
      (1 / 4 : ℂ) ≠ (1 / 2 : ℂ) := by
  have h0 : fockPairing (psiCLM ⟨0⟩ (vacuumVec 0)) (vacuumVec 1) = 1 := by
    rw [vacuumVec_def, vacuumVec_def, psiCLM_wedgeBasis]
    have hins : (chargeVacuum 0).insertSite (halfIntToSite ⟨0⟩) = chargeVacuum 1 :=
      LaurentSeries.MayaState.ext_occ fun m ↦ by
        rw [LaurentSeries.MayaState.occ_insertSite, occ_chargeVacuum, occ_chargeVacuum,
          halfIntToSite_apply]; change (if m = -1 then true else decide (0 ≤ m)) = decide (-1 ≤ m)
        by_cases hm1 : m = -1 <;> [subst hm1; by_cases h0m : 0 ≤ m] <;> simp_all <;> omega
    have hcnt : (chargeVacuum 0).countLt (halfIntToSite ⟨0⟩) = 0 := by
      rw [LaurentSeries.MayaState.countLt_def, chargeVacuum_neg, halfIntToSite_apply]; simp
    rw [ite_eq_left (by rw [mayaMem_def, occ_chargeVacuum, halfIntToSite_apply]; decide :
        mayaMem (chargeVacuum 0) ⟨0⟩ = false),
      hcnt, hins, pow_zero, one_smul, fockPairing_wedgeBasis_left, wedgeBasis_apply,
      ite_eq_left rfl]
  have hne : ∀ k : ℤ, k ≠ 0 → ((1 / 4 : ℂ) ^ k * (1 / 2 : ℂ)) *
      fockPairing (psiCLM ⟨k⟩ (vacuumVec 0)) (vacuumVec 1) = 0 := fun k hk ↦ by
    rw [vacuumVec_def, vacuumVec_def, psiCLM_wedgeBasis]
    by_cases hk0 : k < 0
    · rw [ite_eq_right (by
          rw [mayaMem_def, occ_chargeVacuum, halfIntToSite_apply]; simp; omega :
          ¬ mayaMem (chargeVacuum 0) ⟨k⟩ = false),
        fockPairing_def]; simp
    · have hne_s : (chargeVacuum 0).insertSite (halfIntToSite ⟨k⟩) ≠ chargeVacuum 1 := fun heq ↦ by
        have hocc := congrArg (fun S : LaurentSeries.MayaState ↦ S.occ (-1)) heq
        rw [LaurentSeries.MayaState.occ_insertSite, occ_chargeVacuum, occ_chargeVacuum,
          halfIntToSite_apply, ite_eq_right (by omega : (-1 : ℤ) ≠ -k - 1)] at hocc
        simp at hocc
      rw [ite_eq_left (by
          rw [mayaMem_def, occ_chargeVacuum, halfIntToSite_apply]; simp; omega :
          mayaMem (chargeVacuum 0) ⟨k⟩ = false),
        fockPairing_smul_left, fockPairing_wedgeBasis_left, wedgeBasis_apply,
        ite_eq_right hne_s, mul_zero, mul_zero]
  have h1 : (∑' k : ℤ, ((1 / 4 : ℂ) ^ k * (1 / 2 : ℂ)) *
      fockPairing (psiCLM ⟨k⟩ (vacuumVec 0)) (vacuumVec 1)) = (1 / 2 : ℂ) := by
    rw [tsum_eq_single (0 : ℤ) hne, h0]; norm_num
  have h2 : ((1 / 4 : ℂ) ^ (0 + 1 : ℤ) *
      fockPairing (gammaMinusVac (shiftUnit (1 / 4)) 1) (vacuumVec 1)) = (1 / 4 : ℂ) := by
    have hsu := hasAnalyticRadius_shiftUnit (z := (1 / 4 : ℂ)) (R := 2) one_lt_two (by norm_num)
    rw [← gammaMinusVac_zero 1, fockPairing_gammaMinusVac (hasAnalyticRadius_zero one_lt_two) hsu,
      ite_eq_left rfl, zPartFn_zero_left, mul_one]; norm_num
  exact ⟨h1, h2, by norm_num⟩

/-- Counterexample for Section 4.2 (`eq:bosonfermioncorres`,
`2D_Toda_mult._schur._main_1_.tex:508, 566`): evaluating `ψ^*(1/4) v_1` against `v_0` gives
`(1/4)^(-1/2) = 2`, whereas the literal `z^{-C}` factor yields `z^{-0-1} = 4 ≠ 2`. -/
theorem erratum_boson_fermion_charge_shift_psiStar :
    (∑' k : ℤ, ((1 / 4 : ℂ) ^ (-k) * (2 : ℂ)) *
        fockPairing (psiStarCLM ⟨k⟩ (vacuumVec 1)) (vacuumVec 0)) = (2 : ℂ) ∧
      ((1 / 4 : ℂ) ^ (-0 - 1 : ℤ) *
        fockPairing (gammaMinusVac (-shiftUnit (1 / 4)) 0) (vacuumVec 0)) = (4 : ℂ) ∧
      (4 : ℂ) ≠ (2 : ℂ) := by
  have h0 : fockPairing (psiStarCLM ⟨0⟩ (vacuumVec 1)) (vacuumVec 0) = 1 := by
    rw [vacuumVec_def, vacuumVec_def, psiStarCLM_wedgeBasis]
    have her : (chargeVacuum 1).eraseSite (halfIntToSite ⟨0⟩) = chargeVacuum 0 :=
      LaurentSeries.MayaState.ext_occ fun m ↦ by
        rw [LaurentSeries.MayaState.occ_eraseSite, occ_chargeVacuum, occ_chargeVacuum,
          halfIntToSite_apply]; change (if m = -1 then false else decide (-1 ≤ m)) = decide (0 ≤ m)
        by_cases hm1 : m = -1 <;> [subst hm1; by_cases h0m : 0 ≤ m] <;> simp_all <;> omega
    have hcnt : (chargeVacuum 1).countLt (halfIntToSite ⟨0⟩) = 0 := by
      have hflt : {x ∈ (chargeVacuum 1).neg | x < (-1 : ℤ)} = ∅ := by
        rw [Finset.filter_eq_empty_iff, chargeVacuum_neg]; intro x hx
        simp only [Finset.mem_image, Finset.mem_Ico] at hx; obtain ⟨m, hm, rfl⟩ := hx; omega
      rw [show halfIntToSite ⟨0⟩ = (-1 : ℤ) by simp [halfIntToSite_apply],
        LaurentSeries.MayaState.countLt_def, hflt]; simp
    rw [ite_eq_left (by rw [mayaMem_def, occ_chargeVacuum, halfIntToSite_apply]; decide :
        mayaMem (chargeVacuum 1) ⟨0⟩ = true),
      hcnt, her, pow_zero, one_smul, fockPairing_wedgeBasis_left, wedgeBasis_apply,
      ite_eq_left rfl]
  have hne : ∀ k : ℤ, k ≠ 0 → ((1 / 4 : ℂ) ^ (-k) * (2 : ℂ)) *
      fockPairing (psiStarCLM ⟨k⟩ (vacuumVec 1)) (vacuumVec 0) = 0 := fun k hk ↦ by
    rw [vacuumVec_def, vacuumVec_def, psiStarCLM_wedgeBasis]
    by_cases hk0 : k < 1
    · have hne_s : (chargeVacuum 1).eraseSite (halfIntToSite ⟨k⟩) ≠ chargeVacuum 0 := fun heq ↦ by
        have hocc := congrArg (fun S : LaurentSeries.MayaState ↦ S.occ (-1)) heq
        rw [LaurentSeries.MayaState.occ_eraseSite, occ_chargeVacuum, occ_chargeVacuum,
          halfIntToSite_apply, ite_eq_right (by omega : (-1 : ℤ) ≠ -k - 1)] at hocc
        simp at hocc
      rw [ite_eq_left (by
          rw [mayaMem_def, occ_chargeVacuum, halfIntToSite_apply]; simp; omega :
          mayaMem (chargeVacuum 1) ⟨k⟩ = true),
        fockPairing_smul_left, fockPairing_wedgeBasis_left, wedgeBasis_apply,
        ite_eq_right hne_s, mul_zero, mul_zero]
    · rw [ite_eq_right (by
          rw [mayaMem_def, occ_chargeVacuum, halfIntToSite_apply]; simp; omega :
          ¬ mayaMem (chargeVacuum 1) ⟨k⟩ = true),
        fockPairing_def]; simp
  have h1 : (∑' k : ℤ, ((1 / 4 : ℂ) ^ (-k) * (2 : ℂ)) *
      fockPairing (psiStarCLM ⟨k⟩ (vacuumVec 1)) (vacuumVec 0)) = (2 : ℂ) := by
    rw [tsum_eq_single (0 : ℤ) hne, h0]; norm_num
  have h2 : ((1 / 4 : ℂ) ^ (-0 - 1 : ℤ) *
      fockPairing (gammaMinusVac (-shiftUnit (1 / 4)) 0) (vacuumVec 0)) = (4 : ℂ) := by
    have hsu := hasAnalyticRadius_neg
      (hasAnalyticRadius_shiftUnit (z := (1 / 4 : ℂ)) (R := 2) one_lt_two (by norm_num))
    rw [← gammaMinusVac_zero 0, fockPairing_gammaMinusVac (hasAnalyticRadius_zero one_lt_two) hsu,
      ite_eq_left rfl, zPartFn_zero_left, mul_one]; norm_num
  exact ⟨h1, h2, by norm_num⟩

/-! ### 6. Proposition 4.1 (`prop:schurpsi`, `2D_Toda_mult._schur._main_1_.tex:520`) -/

/-- Counterexample for Proposition 4.1 (`prop:schurpsi`, `2D_Toda_mult._schur._main_1_.tex:520`):
at `t = e1Seq`, `t' = 0` (`X = ∅`), the literal normalization factor `Z_{t,t}⁻¹ = e⁻¹ ≠ 1`,
whereas the true normalization `Z_{t,t'}⁻¹ = 1` gives probability `1`. -/
theorem erratum_prop_schurpsi_Ztt_typo :
    ∃ h : IsNonnegSchurParams e1Seq 0,
      schurMeasure h Set.univ = 1 ∧
        fockPairing (gammaMinusVac 0 0) (gammaMinusVac e1Seq 0) = 1 ∧
        (zPartFn e1Seq e1Seq)⁻¹ * fockPairing (gammaMinusVac 0 0) (gammaMinusVac e1Seq 0) =
          (Complex.exp 1)⁻¹ ∧
        (Complex.exp 1)⁻¹ ≠ (1 : ℂ) := by
  have hnonneg : IsNonnegSchurParams e1Seq 0 := by
    rw [isNonnegSchurParams_def]
    refine ⟨⟨2, 2, hasAnalyticRadius_e1Seq one_lt_two, hasAnalyticRadius_zero one_lt_two⟩,
      fun μ ↦ ?_⟩
    rw [schurWeight_def, zPartFn_zero_right, inv_one, one_mul, schurSpec_zero]
    split_ifs with h <;> [subst h; skip] <;> simp [schurSpec_bot]
  have hpair : fockPairing (gammaMinusVac 0 0) (gammaMinusVac e1Seq 0) = 1 := by
    rw [fockPairing_gammaMinusVac (hasAnalyticRadius_e1Seq one_lt_two)
      (hasAnalyticRadius_zero one_lt_two), ite_eq_left rfl, zPartFn_zero_right]
  have hz : zPartFn e1Seq e1Seq = Complex.exp 1 := by
    rw [zPartFn_def, tsum_eq_single (1 : ℕ+)] <;> simp [e1Seq_apply]
  have hne : (Complex.exp 1)⁻¹ ≠ (1 : ℂ) := fun h ↦ by
    have hexp : Complex.exp ((1 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
      simpa using congrArg Inv.inv h
    rw [← Complex.ofReal_exp] at hexp
    linarith [Complex.ofReal_injective hexp, Real.one_lt_exp_iff.mpr zero_lt_one]
  exact ⟨hnonneg, MeasureTheory.measure_univ, hpair, by rw [hpair, hz, mul_one], hne⟩

end Papers.arxiv_2403_18141
