module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco N. F. Q. Simoes, Mehdi Dastani,
   Thijs van Ommen, "Fundamental Properties of Causal Entropy and Information Gain",
   arXiv:2402.01341 (v2), https://arxiv.org/abs/2402.01341. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_01341.CausalInfoGain

/-!
# Worked SCM Examples, Negative Information Gain, and Causal Chain Non-Monotonicity

Explicit finite `DiscreteSCM` constructions and certified entropy/information-gain calculations for
the stochastic-vs-causal comparison, negative causal information gain, and causal chain
data-processing counterexample in `arXiv:2402.01341v2`:
- `ex:h_differs_from_hc` and `comp:h-from-table`: `H_c(Y | do(X ~ X')) = 1 < H(Y | do(X = X'))`.
- `prop:Hc-lessthan-H` and `cor:Ic-can-be-negative`: `H_c(Y | do(X ~ X')) = 1/2 > H(Y)` and
  `I_c(Y | do(X ~ X')) < 0` (exact `H(Y) = h_2(1/20) < 1/2`; see `README.md#formalization-notes`).
- Section 4.1 causal chain DPI counterexample (`X → Y → Z`):
  `I_c(Y | do(X ~ X')) = 1/2 < 1 = I_c(Z | do(X ~ X'))`.

## Main declarations
- `Papers.arxiv_2402_01341.boolPMF`
- `Papers.arxiv_2402_01341.diffCard`
- `Papers.arxiv_2402_01341.dpiCard`
- `Papers.arxiv_2402_01341.diffStochSCM`
- `Papers.arxiv_2402_01341.diffStoch_causalEntropy_eq_one`
- `Papers.arxiv_2402_01341.diffStoch_stochasticEntropy_eq`
- `Papers.arxiv_2402_01341.diffStoch_causalEntropy_lt_stochastic`
- `Papers.arxiv_2402_01341.negGainSCM`
- `Papers.arxiv_2402_01341.negGain_causalEntropy_eq_half`
- `Papers.arxiv_2402_01341.negGain_obsEntropy_lt_half`
- `Papers.arxiv_2402_01341.exists_causalEntropy_gt_entropy`
- `Papers.arxiv_2402_01341.exists_causalInfoGain_neg`
- `Papers.arxiv_2402_01341.dpiCounterSCM`
- `Papers.arxiv_2402_01341.dpiCounter_obsEntropy_X`
- `Papers.arxiv_2402_01341.dpiCounter_obsEntropy_Y`
- `Papers.arxiv_2402_01341.dpiCounter_obsEntropy_Z`
- `Papers.arxiv_2402_01341.dpiCounter_causalInfoGain_Y`
- `Papers.arxiv_2402_01341.dpiCounter_causalInfoGain_Z`
- `Papers.arxiv_2402_01341.dpiCounter_chain_ineq`

## Source correspondence
`clear24_article.tex` (`arXiv:2402.01341v2`):
- `ex:h_differs_from_hc` (L308) & `comp:h-from-table` (L947): `diffStochSCM`,
  `diffStoch_causalEntropy_eq_one`, `diffStoch_stochasticEntropy_eq`,
  `diffStoch_causalEntropy_lt_stochastic`.
- `prop:Hc-lessthan-H` (L429, L1037) & `cor:Ic-can-be-negative` (L548): `negGainSCM`,
  `negGain_causalEntropy_eq_half`, `negGain_obsEntropy_lt_half`,
  `exists_causalEntropy_gt_entropy`, `exists_causalInfoGain_neg`.
- Causal chain DPI counterexample (L568): `dpiCounterSCM`, `dpiCounter_obsEntropy_X`,
  `dpiCounter_obsEntropy_Y`, `dpiCounter_obsEntropy_Z`, `dpiCounter_causalInfoGain_Y`,
  `dpiCounter_causalInfoGain_Z`, `dpiCounter_chain_ineq`.

## Formalization Notes
- `prop:Hc-lessthan-H` (L1079): Proves the exact initial entropy `H(Y) = h_2(1/20) < 1/2`
  (`negGain_obsEntropy_lt_half`), replacing the intermediate numerical estimate `2.04` in L1079.
-/

namespace Papers.arxiv_2402_01341

open Function Relation
open scoped BigOperators ENNReal NNReal

section Examples

public section

/-- Two-point distribution on `Fin 2` putting probability `p` on `1` and `1 - p` on `0` (where
`0 ≤ p ≤ 1`). -/
noncomputable def boolPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF (Fin 2) :=
  PMF.ofFintype (fun x : Fin 2 ↦ if x = 0 then ENNReal.ofReal (1 - p) else ENNReal.ofReal p)
    (by
      rw [Fin.sum_univ_two]
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      rw [ite_eq_left rfl, ite_eq_right h10, ← ENNReal.ofReal_add (sub_nonneg.mpr hp1) hp0,
        sub_add_cancel, ENNReal.ofReal_one])

@[simp]
lemma boolPMF_zero (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    boolPMF p hp0 hp1 0 = ENNReal.ofReal (1 - p) := by
  simp [boolPMF]

@[simp]
lemma boolPMF_one (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    boolPMF p hp0 hp1 1 = ENNReal.ofReal p := by
  change (if (1 : Fin 2) = 0 then ENNReal.ofReal (1 - p) else ENNReal.ofReal p) = _
  rw [ite_eq_right (by decide)]

/-- Endogenous range sizes `|R_v|` for `ex:h_differs_from_hc`: `|R_X| = 2`, `|R_Y| = 3`. -/
abbrev diffCard : Fin 2 → ℕ := fun v ↦ if v = 0 then 2 else 3

/-- Endogenous range sizes `|R_v|` for the causal chain DPI counterexample: `2, 3, 2`. -/
abbrev dpiCard : Fin 3 → ℕ := fun v ↦ if v = 1 then 3 else 2

end

section Helpers

private lemma acyclic_fin2_lt {G : Digraph (Fin 2)}
    (hG : ∀ u v : Fin 2, G.Adj u v → u.val < v.val) : G.IsAcyclic := by
  intro u h
  have hlt : ∀ a b : Fin 2, TransGen G.Adj a b → a.val < b.val := by
    intro a b hab
    induction hab with
    | single h1 => exact hG _ _ h1
    | tail _ h2 ih => exact lt_trans ih (hG _ _ h2)
  exact Nat.lt_irrefl u.val (hlt u u h)

private lemma acyclic_fin3_lt {G : Digraph (Fin 3)}
    (hG : ∀ u v : Fin 3, G.Adj u v → u.val < v.val) : G.IsAcyclic := by
  intro u h
  have hlt : ∀ a b : Fin 3, TransGen G.Adj a b → a.val < b.val := by
    intro a b hab
    induction hab with
    | single h1 => exact hG _ _ h1
    | tail _ h2 ih => exact lt_trans ih (hG _ _ h2)
  exact Nat.lt_irrefl u.val (hlt u u h)

private lemma negMulLog_half : Real.negMulLog (2⁻¹ : ℝ) = Real.log 2 / 2 := by
  rw [Real.negMulLog, Real.log_inv]
  ring

private lemma negMulLog_quarter : Real.negMulLog (4⁻¹ : ℝ) = Real.log 2 / 2 := by
  rw [Real.negMulLog, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  ring

private lemma negMulLog_one : Real.negMulLog 1 = 0 := by simp [Real.negMulLog]

private lemma negMulLog_zero : Real.negMulLog 0 = 0 := by simp [Real.negMulLog]

private lemma half_ennreal_quarter_sum :
    (2⁻¹ : ℝ≥0∞) * 2⁻¹ + 2⁻¹ * 2⁻¹ = 2⁻¹ := by
  rw [← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

private lemma ofReal_sub_half_ennreal : ENNReal.ofReal (1 - 1 / 2 : ℝ) = (2⁻¹ : ℝ≥0∞) := by
  rw [show (1 - 1 / 2 : ℝ) = 2⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num),
    ENNReal.ofReal_ofNat]

private lemma ofReal_half_ennreal : ENNReal.ofReal (1 / 2 : ℝ) = (2⁻¹ : ℝ≥0∞) := by
  rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]

private lemma bitPMFEntropy_fair_fin2 :
    bitPMFEntropy (boolPMF (1 / 2) (by norm_num) (by norm_num)) = 1 := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [bitPMFEntropy_eq_sum, Fin.sum_univ_two, boolPMF_zero, boolPMF_one,
    ofReal_sub_half_ennreal, ofReal_half_ennreal]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, negMulLog_half]
  field_simp [hlog2]
  ring

private lemma sum_fin2_pmf {β : Fin 2 → Type*} [∀ k, Fintype (β k)]
    (μ : ∀ k, PMF (β k)) (g : (∀ k, β k) → ℝ≥0∞) :
    (∑ b : ∀ k, β k, PMF.pi μ b * g b) =
      ∑ b₀ : β 0, ∑ b₁ : β 1, μ 0 b₀ * μ 1 b₁ * g (Fin.cons b₀ (Fin.cons b₁ finZeroElim)) := by
  let e : (∀ k : Fin 2, β k) ≃ β 0 × β 1 :=
    { toFun := fun b ↦ (b 0, b 1)
      invFun := fun p ↦ Fin.cons p.1 (Fin.cons p.2 finZeroElim)
      left_inv := fun b ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b₀ _ ↦ Finset.sum_congr rfl fun b₁ _ ↦ ?_
  rw [PMF.pi_apply, Fin.prod_univ_two]
  rfl

private lemma sum_fin3_pmf {β : Fin 3 → Type*} [∀ k, Fintype (β k)]
    (μ : ∀ k, PMF (β k)) (g : (∀ k, β k) → ℝ≥0∞) :
    (∑ b : ∀ k, β k, PMF.pi μ b * g b) =
      ∑ b₀ : β 0, ∑ b₁ : β 1, ∑ b₂ : β 2,
        μ 0 b₀ * μ 1 b₁ * μ 2 b₂ *
          g (Fin.cons b₀ (Fin.cons b₁ (Fin.cons b₂ finZeroElim))) := by
  let e : (∀ k : Fin 3, β k) ≃ β 0 × β 1 × β 2 :=
    { toFun := fun b ↦ (b 0, b 1, b 2)
      invFun := fun p ↦ Fin.cons p.1 (Fin.cons p.2.1 (Fin.cons p.2.2 finZeroElim))
      left_inv := fun b ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b₀ _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ ?_
  rw [PMF.pi_apply, Fin.prod_univ_three]
  simp only [e, mul_assoc]
  rfl

private lemma map_pi_fin2 {β : Fin 2 → Type*} [∀ k, Fintype (β k)] {γ : Type*} [DecidableEq γ]
    (μ : ∀ k, PMF (β k)) (f : (∀ k, β k) → γ) (y : γ) :
    ((PMF.pi μ).map f) y =
      ∑ b₀ : β 0, ∑ b₁ : β 1,
        if y = f (Fin.cons b₀ (Fin.cons b₁ finZeroElim)) then μ 0 b₀ * μ 1 b₁ else 0 := by
  rw [PMF.map_apply, tsum_fintype]
  have h : (∑ b : ∀ k, β k, @ite ℝ≥0∞ (y = f b) (Classical.propDecidable _) (PMF.pi μ b) 0) =
      ∑ b : ∀ k, β k, PMF.pi μ b * (if y = f b then (1 : ℝ≥0∞) else 0) :=
    Finset.sum_congr rfl fun b _ ↦ by
      by_cases hy : y = f b <;> simp [hy]
  rw [h, sum_fin2_pmf]
  refine Finset.sum_congr rfl fun b₀ _ ↦ Finset.sum_congr rfl fun b₁ _ ↦ ?_
  by_cases hy : y = f (Fin.cons b₀ (Fin.cons b₁ finZeroElim)) <;> simp [hy]

private lemma map_pi_fin3 {β : Fin 3 → Type*} [∀ k, Fintype (β k)] {γ : Type*} [DecidableEq γ]
    (μ : ∀ k, PMF (β k)) (f : (∀ k, β k) → γ) (y : γ) :
    ((PMF.pi μ).map f) y =
      ∑ b₀ : β 0, ∑ b₁ : β 1, ∑ b₂ : β 2,
        if y = f (Fin.cons b₀ (Fin.cons b₁ (Fin.cons b₂ finZeroElim))) then
          μ 0 b₀ * μ 1 b₁ * μ 2 b₂ else 0 := by
  rw [PMF.map_apply, tsum_fintype]
  have h : (∑ b : ∀ k, β k, @ite ℝ≥0∞ (y = f b) (Classical.propDecidable _) (PMF.pi μ b) 0) =
      ∑ b : ∀ k, β k, PMF.pi μ b * (if y = f b then (1 : ℝ≥0∞) else 0) :=
    Finset.sum_congr rfl fun b _ ↦ by
      by_cases hy : y = f b <;> simp [hy]
  rw [h, sum_fin3_pmf]
  refine Finset.sum_congr rfl fun b₀ _ ↦ Finset.sum_congr rfl fun b₁ _ ↦
    Finset.sum_congr rfl fun b₂ _ ↦ ?_
  by_cases hy : y = f (Fin.cons b₀ (Fin.cons b₁ (Fin.cons b₂ finZeroElim))) <;> simp [hy]

end Helpers

/-! ### Example 1 (`ex:h_differs_from_hc` and `comp:h-from-table`): `H_c ≠ H(Y | do(X = X'))` -/

section DiffStoch

public section

/-- The SCM from `ex:h_differs_from_hc`: `X ∈ {0, 1}`, `Y ∈ {0, 1, 2}`, graph `0 → 1`,
`X = N_X`, `Y = X + N_Y`, and `N_X, N_Y ~ Bern(1/2)`. -/
noncomputable def diffStochSCM :
    DiscreteSCM (Fin 2) (fun v ↦ Fin (diffCard v)) (fun _ ↦ Fin 2) where
  graph := ⟨fun u v ↦ u = 0 ∧ v = 1⟩
  acyclic := acyclic_fin2_lt fun _ _ ⟨hu, hv⟩ ↦ by subst hu hv; decide
  structuralAssign v pa n :=
    match v with
    | 0 => n
    | 1 =>
      let x : Fin 2 := pa ⟨0, by rw [Digraph.mem_inNeighborSet_iff]; exact ⟨rfl, rfl⟩⟩
      ⟨x.val + n.val, by change _ < 3; omega⟩
  noise _ := boolPMF (1 / 2) (by norm_num) (by norm_num)

end

private noncomputable def diffAtomicEv (x₀ : Fin 2) (n : ∀ _ : Fin 2, Fin 2) :
    ∀ v : Fin 2, Fin (diffCard v)
  | 0 => x₀
  | 1 => ⟨x₀.val + (n 1).val, by change _ < 3; omega⟩

private lemma diffStoch_atomic_var (x₀ : Fin 2) (y : Fin 3) :
    ((diffStochSCM.atomicIntervene 0 x₀).entailedVarPMF 1) y =
      if y = ⟨x₀.val, by omega⟩ then (2⁻¹ : ℝ≥0∞)
      else if y = ⟨x₀.val + 1, by omega⟩ then 2⁻¹ else 0 := by
  rw [DiscreteSCM.entailedVarPMF_def,
    diffStochSCM.atomicIntervene_entailedMapPMF_eq 0 x₀ (fun ω ↦ ω 1) (diffAtomicEv x₀)
      (fun _ ↦ rfl) (fun n v hv ↦ by
        fin_cases v
        · exact absurd rfl hv
        · rfl)]
  rw [map_pi_fin2]
  simp only [Function.comp_apply, diffAtomicEv, Fin.sum_univ_two, Fin.isValue, diffStochSCM,
    boolPMF_zero, boolPMF_one, Fin.cons_zero, Fin.cons_one, ofReal_sub_half_ennreal,
    ofReal_half_ennreal]
  fin_cases x₀ <;> fin_cases y <;> simp [Fin.ext_iff, half_ennreal_quarter_sum]

public section

/-- In `ex:h_differs_from_hc`, `H_c(Y | do(X ~ X')) = 1` bit for `X' ~ Bern(1/3)`. -/
theorem diffStoch_causalEntropy_eq_one :
    causalEntropy diffStochSCM 0 (boolPMF (1 / 3) (by norm_num) (by norm_num))
      (fun ω ↦ ω 1) = 1 := by
  rw [causalEntropy_def]
  change (∑ x : Fin 2,
      ((boolPMF (1 / 3) _ _) x).toReal *
        bitPMFEntropy ((diffStochSCM.atomicIntervene 0 x).entailedVarPMF 1)) = 1
  rw [Fin.sum_univ_two]
  have h0 : bitPMFEntropy ((diffStochSCM.atomicIntervene 0 (0 : Fin 2)).entailedVarPMF 1) = 1 := by
    rw [bitPMFEntropy_eq_sum]
    change (∑ y : Fin 3, Real.negMulLog
      (((diffStochSCM.atomicIntervene 0 (0 : Fin 2)).entailedVarPMF 1) y).toReal) / Real.log 2 = 1
    rw [Fin.sum_univ_three]
    simp_rw [diffStoch_atomic_var]
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have h00 : ((if (0 : Fin 3) = ⟨0, by omega⟩ then (2⁻¹ : ℝ≥0∞)
        else if (0 : Fin 3) = ⟨1, by omega⟩ then 2⁻¹ else 0)).toReal = 2⁻¹ := by simp
    have h01 : ((if (1 : Fin 3) = ⟨0, by omega⟩ then (2⁻¹ : ℝ≥0∞)
        else if (1 : Fin 3) = ⟨1, by omega⟩ then 2⁻¹ else 0)).toReal = 2⁻¹ := by simp
    have h02 : ((if (2 : Fin 3) = ⟨0, by omega⟩ then (2⁻¹ : ℝ≥0∞)
        else if (2 : Fin 3) = ⟨1, by omega⟩ then 2⁻¹ else 0)).toReal = 0 := by simp
    simp only [Fin.val_zero, zero_add]
    rw [h00, h01, h02, negMulLog_half, negMulLog_zero]
    field_simp [hlog2]
    ring
  have h1 : bitPMFEntropy ((diffStochSCM.atomicIntervene 0 (1 : Fin 2)).entailedVarPMF 1) = 1 := by
    rw [bitPMFEntropy_eq_sum]
    change (∑ y : Fin 3, Real.negMulLog
      (((diffStochSCM.atomicIntervene 0 (1 : Fin 2)).entailedVarPMF 1) y).toReal) / Real.log 2 = 1
    rw [Fin.sum_univ_three]
    simp_rw [diffStoch_atomic_var]
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have h10 : ((if (0 : Fin 3) = ⟨1, by omega⟩ then (2⁻¹ : ℝ≥0∞)
        else if (0 : Fin 3) = ⟨2, by omega⟩ then 2⁻¹ else 0)).toReal = 0 := by simp
    have h11 : ((if (1 : Fin 3) = ⟨1, by omega⟩ then (2⁻¹ : ℝ≥0∞)
        else if (1 : Fin 3) = ⟨2, by omega⟩ then 2⁻¹ else 0)).toReal = 2⁻¹ := by simp
    have h12 : ((if (2 : Fin 3) = ⟨1, by omega⟩ then (2⁻¹ : ℝ≥0∞)
        else if (2 : Fin 3) = ⟨2, by omega⟩ then 2⁻¹ else 0)).toReal = 2⁻¹ := by simp
    simp only [Fin.val_one]
    rw [h10, h11, h12, negMulLog_half, negMulLog_zero]
    field_simp [hlog2]
    ring
  rw [h0, h1, boolPMF_zero, boolPMF_one]
  norm_num [ENNReal.toReal_ofReal]

/-- In `ex:h_differs_from_hc` (`comp:h-from-table`), the post-stochastic intervention entropy is
`H(Y | do(X = X')) = (1/3) log_2 3 + 1/2 + (1/6) log_2 6`. -/
theorem diffStoch_stochasticEntropy_eq :
    bitPMFEntropy
        ((diffStochSCM.stochasticIntervene 0
          (boolPMF (1 / 3) (by norm_num) (by norm_num))).entailedMapPMF (fun ω ↦ ω 1)) =
      (1 / 3 : ℝ) * (Real.log 3 / Real.log 2) + 1 / 2 +
        (1 / 6 : ℝ) * (Real.log 6 / Real.log 2) := by
  let q := boolPMF (1 / 3) (by norm_num) (by norm_num)
  have hq0 : (q 0).toReal = 2 / 3 := by
    simp only [q, boolPMF_zero]; norm_num [ENNReal.toReal_ofReal]
  have hq1 : (q 1).toReal = 1 / 3 := by
    simp only [q, boolPMF_one]; norm_num [ENNReal.toReal_ofReal]
  have hpmf : ∀ y : Fin 3,
      (((diffStochSCM.stochasticIntervene 0 q).entailedMapPMF (fun ω ↦ ω 1)) y).toReal =
        (q 0).toReal * (((diffStochSCM.atomicIntervene 0 (0 : Fin 2)).entailedVarPMF 1) y).toReal +
          (q 1).toReal *
            (((diffStochSCM.atomicIntervene 0 (1 : Fin 2)).entailedVarPMF 1) y).toReal := by
    intro y
    rw [diffStochSCM.stochasticIntervene_map_eq_sum 0 q (fun ω ↦ ω 1) y]
    change (∑ x₀ : Fin 2, q x₀ * (diffStochSCM.atomicIntervene 0 x₀).entailedVarPMF 1 y).toReal = _
    rw [Fin.sum_univ_two, ENNReal.toReal_add
      (ENNReal.mul_ne_top (q.apply_ne_top _) (PMF.apply_ne_top _ _))
      (ENNReal.mul_ne_top (q.apply_ne_top _) (PMF.apply_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul]
  rw [bitPMFEntropy_eq_sum]
  change (∑ y : Fin 3, Real.negMulLog
    (((diffStochSCM.stochasticIntervene 0 q).entailedMapPMF (fun ω ↦ ω 1)) y).toReal) /
      Real.log 2 = _
  rw [Fin.sum_univ_three, hpmf 0, hpmf 1, hpmf 2, hq0, hq1]
  simp_rw [diffStoch_atomic_var]
  simp only [Fin.val_zero, zero_add, Fin.val_one]
  have ht00 : ((if (0 : Fin 3) = ⟨0, by omega⟩ then (2⁻¹ : ℝ≥0∞)
      else if (0 : Fin 3) = ⟨1, by omega⟩ then 2⁻¹ else 0)).toReal = 2⁻¹ := by simp
  have ht10 : ((if (0 : Fin 3) = ⟨1, by omega⟩ then (2⁻¹ : ℝ≥0∞)
      else if (0 : Fin 3) = ⟨2, by omega⟩ then 2⁻¹ else 0)).toReal = 0 := by simp
  have ht01 : ((if (1 : Fin 3) = ⟨0, by omega⟩ then (2⁻¹ : ℝ≥0∞)
      else if (1 : Fin 3) = ⟨1, by omega⟩ then 2⁻¹ else 0)).toReal = 2⁻¹ := by simp
  have ht11 : ((if (1 : Fin 3) = ⟨1, by omega⟩ then (2⁻¹ : ℝ≥0∞)
      else if (1 : Fin 3) = ⟨2, by omega⟩ then 2⁻¹ else 0)).toReal = 2⁻¹ := by simp
  have ht02 : ((if (2 : Fin 3) = ⟨0, by omega⟩ then (2⁻¹ : ℝ≥0∞)
      else if (2 : Fin 3) = ⟨1, by omega⟩ then 2⁻¹ else 0)).toReal = 0 := by simp
  have ht12 : ((if (2 : Fin 3) = ⟨1, by omega⟩ then (2⁻¹ : ℝ≥0∞)
      else if (2 : Fin 3) = ⟨2, by omega⟩ then 2⁻¹ else 0)).toReal = 2⁻¹ := by simp
  rw [ht00, ht10, ht01, ht11, ht02, ht12]
  have hc0 : (2 / 3 : ℝ) * 2⁻¹ + 1 / 3 * 0 = 3⁻¹ := by norm_num
  have hc1 : (2 / 3 : ℝ) * 2⁻¹ + 1 / 3 * 2⁻¹ = 2⁻¹ := by norm_num
  have hc2 : (2 / 3 : ℝ) * 0 + 1 / 3 * 2⁻¹ = 6⁻¹ := by norm_num
  rw [hc0, hc1, hc2]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [Real.negMulLog, Real.negMulLog, Real.negMulLog, Real.log_inv, Real.log_inv, Real.log_inv]
  field_simp [hlog2]

/-- `ex:h_differs_from_hc`: `H_c(Y | do(X ~ X')) < H(Y | do(X = X'))` (hence distinct). -/
theorem diffStoch_causalEntropy_lt_stochastic :
    causalEntropy diffStochSCM 0 (boolPMF (1 / 3) (by norm_num) (by norm_num))
        (fun ω ↦ ω 1) <
      bitPMFEntropy
        ((diffStochSCM.stochasticIntervene 0
          (boolPMF (1 / 3) (by norm_num) (by norm_num))).entailedMapPMF (fun ω ↦ ω 1)) := by
  rw [diffStoch_causalEntropy_eq_one, diffStoch_stochasticEntropy_eq]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : 1 < Real.log 3 / Real.log 2 := by
    rw [one_lt_div hlog2_pos]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have h6 : 1 < Real.log 6 / Real.log 2 := by
    rw [one_lt_div hlog2_pos]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  linarith

end

end DiffStoch

/-! ### Example 2 (`prop:Hc-lessthan-H` and `cor:Ic-can-be-negative`) -/

section NegGain

public section

/-- The binary SCM from the proof of `prop:Hc-lessthan-H`: `X, Y ∈ Fin 2`, graph `0 → 1`,
`X = N_X`, `Y = 0` if `X = 0` else `N_Y`, with `N_X ~ Bern(1/10)` and `N_Y ~ Bern(1/2)`. -/
noncomputable def negGainSCM :
    DiscreteSCM (Fin 2) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) where
  graph := ⟨fun u v ↦ u = 0 ∧ v = 1⟩
  acyclic := acyclic_fin2_lt fun _ _ ⟨hu, hv⟩ ↦ by subst hu hv; decide
  structuralAssign v pa n :=
    match v with
    | 0 => n
    | 1 =>
      let x : Fin 2 := pa ⟨0, by rw [Digraph.mem_inNeighborSet_iff]; exact ⟨rfl, rfl⟩⟩
      if x = 0 then 0 else n
  noise v :=
    match v with
    | 0 => boolPMF (1 / 10) (by norm_num) (by norm_num)
    | 1 => boolPMF (1 / 2) (by norm_num) (by norm_num)

end

private lemma negGain_eval_eq (n : ∀ _ : Fin 2, Fin 2) :
    negGainSCM.eval n =
      Fin.cons (n 0) (Fin.cons (if n 0 = 0 then 0 else n 1) finZeroElim) := by
  refine (negGainSCM.eq_eval_of_forall_eq n _ fun v ↦ ?_).symm
  fin_cases v <;> rfl

private lemma negGain_atomic_zero :
    (negGainSCM.atomicIntervene 0 0).entailedVarPMF 1 = PMF.pure 0 := by
  rw [DiscreteSCM.entailedVarPMF_def,
    negGainSCM.atomicIntervene_entailedMapPMF_eq 0 0 (fun ω ↦ ω 1)
      (fun _ ↦ Fin.cons 0 (Fin.cons 0 finZeroElim)) (fun _ ↦ rfl)
      (fun n v hv ↦ by
        fin_cases v
        · exact absurd rfl hv
        · rfl)]
  exact PMF.map_const _ 0

private lemma negGain_atomic_one :
    (negGainSCM.atomicIntervene 0 1).entailedVarPMF 1 =
      boolPMF (1 / 2) (by norm_num) (by norm_num) := by
  ext y
  rw [DiscreteSCM.entailedVarPMF_def,
    negGainSCM.atomicIntervene_entailedMapPMF_eq 0 1 (fun ω ↦ ω 1)
      (fun n ↦ Fin.cons 1 (Fin.cons (n 1) finZeroElim)) (fun _ ↦ rfl)
      (fun n v hv ↦ by
        fin_cases v
        · exact absurd rfl hv
        · dsimp only [negGainSCM]
          simp),
    map_pi_fin2]
  simp only [Function.comp_apply, Fin.cons_one, Fin.cons_zero, Fin.sum_univ_two, Fin.isValue,
    negGainSCM, boolPMF_zero, boolPMF_one, ofReal_sub_half_ennreal, ofReal_half_ennreal]
  have h9 : ENNReal.ofReal (1 - 1 / 10 : ℝ) * 2⁻¹ + ENNReal.ofReal (1 / 10 : ℝ) * 2⁻¹ = 2⁻¹ := by
    rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num), sub_add_cancel,
      ENNReal.ofReal_one, one_mul]
  fin_cases y
  · change ((if (0 : Fin 2) = 0 then _ else 0) + (if (0 : Fin 2) = 1 then _ else 0)) +
      ((if (0 : Fin 2) = 0 then _ else 0) + (if (0 : Fin 2) = 1 then _ else 0)) =
        boolPMF (1 / 2) _ _ 0
    simp only [↓reduceIte, show ¬ ((0 : Fin 2) = 1) by decide, add_zero, boolPMF_zero,
      ofReal_sub_half_ennreal]
    exact h9
  · change ((if (1 : Fin 2) = 0 then _ else 0) + (if (1 : Fin 2) = 1 then _ else 0)) +
      ((if (1 : Fin 2) = 0 then _ else 0) + (if (1 : Fin 2) = 1 then _ else 0)) =
        boolPMF (1 / 2) _ _ 1
    simp only [show ¬ ((1 : Fin 2) = 0) by decide, ↓reduceIte, zero_add, boolPMF_one,
      ofReal_half_ennreal]
    exact h9

private lemma negGain_obs_pmf :
    negGainSCM.entailedVarPMF 1 = boolPMF (1 / 20) (by norm_num) (by norm_num) := by
  ext y
  rw [DiscreteSCM.entailedVarPMF_def, DiscreteSCM.entailedMapPMF_def,
    DiscreteSCM.entailedJointPMF_def, PMF.map_comp, map_pi_fin2]
  simp_rw [Function.comp_apply, negGain_eval_eq]
  simp only [Fin.sum_univ_two, Fin.isValue, Fin.cons_zero, Fin.cons_one, ↓reduceIte,
    Fin.one_eq_zero_iff, negGainSCM, boolPMF_zero, boolPMF_one]
  fin_cases y
  · change ((if (0 : Fin 2) = 0 then _ else 0) + (if (0 : Fin 2) = 0 then _ else 0)) +
      ((if (0 : Fin 2) = 0 then _ else 0) + (if (0 : Fin 2) = 1 then _ else 0)) =
        boolPMF (1 / 20) _ _ 0
    simp only [↓reduceIte, show ¬ ((0 : Fin 2) = 1) by decide, add_zero, boolPMF_zero]
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    congr 1; norm_num
  · change ((if (1 : Fin 2) = 0 then _ else 0) + (if (1 : Fin 2) = 0 then _ else 0)) +
      ((if (1 : Fin 2) = 0 then _ else 0) + (if (1 : Fin 2) = 1 then _ else 0)) =
        boolPMF (1 / 20) _ _ 1
    simp only [show ¬ ((1 : Fin 2) = 0) by decide, ↓reduceIte, add_zero, zero_add, boolPMF_one]
    rw [← ENNReal.ofReal_mul (by norm_num)]
    congr 1; norm_num

public section

/-- In `negGainSCM` with protocol `X' ~ Bern(1/2)`, `H_c(Y | do(X ~ X')) = 1 / 2`. -/
theorem negGain_causalEntropy_eq_half :
    causalEntropy negGainSCM 0 (boolPMF (1 / 2) (by norm_num) (by norm_num))
      (fun ω ↦ ω 1) = 1 / 2 := by
  rw [causalEntropy_def]
  change (∑ x : Fin 2,
      ((boolPMF (1 / 2) _ _) x).toReal *
        bitPMFEntropy ((negGainSCM.atomicIntervene 0 x).entailedVarPMF 1)) = 1 / 2
  rw [Fin.sum_univ_two, negGain_atomic_zero, negGain_atomic_one, bitPMFEntropy_pure,
    bitPMFEntropy_fair_fin2, boolPMF_zero, boolPMF_one]
  norm_num [ENNReal.toReal_ofReal]

/-- In `negGainSCM`, the true initial entropy of `Y` is `h_2(1/20) < 1 / 2` (correcting the
intermediate calculation `H(Y) ≈ 2.04` in `clear24_article.tex`, L1079; see
`README.md#formalization-notes`). -/
theorem negGain_obsEntropy_lt_half :
    bitPMFEntropy (negGainSCM.entailedVarPMF 1) < 1 / 2 := by
  rw [negGain_obs_pmf, bitPMFEntropy_eq_sum, Fin.sum_univ_two, boolPMF_zero, boolPMF_one]
  have h0 : (ENNReal.ofReal (1 - 1 / 20 : ℝ)).toReal = 19 / 20 := by
    norm_num [ENNReal.toReal_ofReal]
  have h1 : (ENNReal.ofReal (1 / 20 : ℝ)).toReal = 1 / 20 := by
    norm_num [ENNReal.toReal_ofReal]
  rw [h0, h1]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_lt_iff₀ hlog2_pos]
  have hpow : (20 : ℝ) ^ 20 < (2 : ℝ) ^ 10 * (19 : ℝ) ^ 19 := by norm_num
  have hlog_ineq := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_pow] at hlog_ineq
  norm_num at hlog_ineq
  rw [Real.negMulLog, Real.negMulLog,
    Real.log_div (by norm_num) (by norm_num),
    Real.log_div (by norm_num) (by norm_num), Real.log_one]
  linarith

/-- `prop:Hc-lessthan-H`: There exist a finite discrete SCM and intervention protocol `q` such
that `H_c(Y | do(X ~ X')) > H(Y)`. -/
theorem exists_causalEntropy_gt_entropy :
    ∃ (scm : DiscreteSCM (Fin 2) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2))
      (q : PMF (Fin 2)),
      bitPMFEntropy (scm.entailedMapPMF (fun ω ↦ ω 1)) <
        causalEntropy scm 0 q (fun ω ↦ ω 1) := by
  refine ⟨negGainSCM, boolPMF (1 / 2) (by norm_num) (by norm_num), ?_⟩
  rw [negGain_causalEntropy_eq_half]
  exact negGain_obsEntropy_lt_half

/-- `cor:Ic-can-be-negative`: There exist a finite discrete SCM and intervention protocol `q` such
that the causal information gain `I_c(Y | do(X ~ X'))` is strictly negative. -/
theorem exists_causalInfoGain_neg :
    ∃ (scm : DiscreteSCM (Fin 2) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2))
      (q : PMF (Fin 2)),
      causalInfoGain scm 0 q (fun ω ↦ ω 1) < 0 := by
  obtain ⟨scm, q, hgt⟩ := exists_causalEntropy_gt_entropy
  exact ⟨scm, q, by rw [causalInfoGain_def]; linarith⟩

end

end NegGain

/-! ### Example 3 (Section 4.1, L568--593): Causal Chain DPI Counterexample (`X → Y → Z`) -/

section DpiCounter

private lemma half_ennreal_cube_sum :
    (2⁻¹ : ℝ≥0∞) * 2⁻¹ * 2⁻¹ + 2⁻¹ * 2⁻¹ * 2⁻¹ = 4⁻¹ := by
  rw [← two_mul, show (2 : ℝ≥0∞) * (2⁻¹ * 2⁻¹ * 2⁻¹) = (2 * 2⁻¹) * (2⁻¹ * 2⁻¹) by ring,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul,
    ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  norm_num

private lemma quarter_ennreal_add : (4⁻¹ : ℝ≥0∞) + 4⁻¹ = 2⁻¹ := by
  rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

private lemma lift_fin2_ne_two (b : Fin 2) :
    (⟨b.val, by change _ < 3; omega⟩ : Fin (dpiCard 1)) ≠ 2 := by
  have hb := b.isLt
  intro hc
  have hval : b.val = 2 := congrArg Fin.val hc
  omega

public section

/-- Causal chain `0 → 1 → 2` (`X → Y → Z`) from Section 4.1 (`R_X = Fin 2`, `R_Y = Fin 3`,
`R_Z = Fin 2`): `X = N_X ~ Bern(1/2)`, `Y = N_Y` (uniform on `{0, 1}`) if `X = 0` else `2`, and
`Z = 0` if `Y ∈ {0, 1}` else `1`. -/
noncomputable def dpiCounterSCM :
    DiscreteSCM (Fin 3) (fun v ↦ Fin (dpiCard v)) (fun _ ↦ Fin 2) where
  graph := ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)⟩
  acyclic := acyclic_fin3_lt fun _ _ h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  structuralAssign v pa n :=
    match v with
    | 0 => n
    | 1 =>
      let x : Fin 2 := pa ⟨0, by rw [Digraph.mem_inNeighborSet_iff]; exact .inl ⟨rfl, rfl⟩⟩
      if x = 0 then ⟨n.val, by change _ < 3; omega⟩ else 2
    | 2 =>
      let y : Fin 3 := pa ⟨1, by rw [Digraph.mem_inNeighborSet_iff]; exact .inr ⟨rfl, rfl⟩⟩
      if y = 2 then 1 else 0
  noise _ := boolPMF (1 / 2) (by norm_num) (by norm_num)

end

private noncomputable def dpiObsEv (n : ∀ _ : Fin 3, Fin 2) :
    ∀ v : Fin 3, Fin (dpiCard v)
  | 0 => n 0
  | 1 => if n 0 = 0 then ⟨(n 1).val, by change _ < 3; omega⟩ else 2
  | 2 => if n 0 = 0 then 0 else 1

private lemma dpiCounter_eval_eq (n : ∀ _ : Fin 3, Fin 2) :
    dpiCounterSCM.eval n = dpiObsEv n := by
  refine (dpiCounterSCM.eq_eval_of_forall_eq n _ fun v ↦ ?_).symm
  fin_cases v
  · rfl
  · rfl
  · dsimp only [dpiObsEv, dpiCounterSCM]
    by_cases h0 : n 0 = 0
    · simp only [h0, ↓reduceIte]
      exact (ite_eq_right (lift_fin2_ne_two (n 1))).symm
    · simp [h0]

private noncomputable def dpiAtomZeroEv (n : ∀ _ : Fin 3, Fin 2) :
    ∀ v : Fin 3, Fin (dpiCard v)
  | 0 => 0
  | 1 => ⟨(n 1).val, by change _ < 3; omega⟩
  | 2 => 0

private lemma dpiCounter_atomic_zero_Y (y : Fin 3) :
    ((dpiCounterSCM.atomicIntervene 0 0).entailedVarPMF 1) y =
      if y = 0 then 2⁻¹ else if y = 1 then 2⁻¹ else 0 := by
  rw [DiscreteSCM.entailedVarPMF_def,
    dpiCounterSCM.atomicIntervene_entailedMapPMF_eq 0 0 (fun ω ↦ ω 1) dpiAtomZeroEv
      (fun _ ↦ rfl) (fun n v hv ↦ by
        fin_cases v
        · exact absurd rfl hv
        · rfl
        · exact (ite_eq_right (lift_fin2_ne_two (n 1))).symm)]
  rw [map_pi_fin3]
  simp only [Function.comp_apply, dpiAtomZeroEv, Fin.sum_univ_two, Fin.isValue, dpiCounterSCM,
    boolPMF_zero, boolPMF_one, Fin.cons_zero, Fin.cons_one, ofReal_sub_half_ennreal,
    ofReal_half_ennreal]
  fin_cases y <;> simp [Fin.ext_iff, half_ennreal_cube_sum, quarter_ennreal_add]

private lemma dpiCounter_atomic_zero_Z :
    (dpiCounterSCM.atomicIntervene 0 0).entailedVarPMF 2 = PMF.pure 0 := by
  rw [DiscreteSCM.entailedVarPMF_def,
    dpiCounterSCM.atomicIntervene_entailedMapPMF_eq 0 0 (fun ω ↦ ω 2) dpiAtomZeroEv
      (fun _ ↦ rfl) (fun n v hv ↦ by
        fin_cases v
        · exact absurd rfl hv
        · rfl
        · exact (ite_eq_right (lift_fin2_ne_two (n 1))).symm)]
  exact PMF.map_const _ 0

private lemma dpiCounter_obs_X :
    dpiCounterSCM.entailedVarPMF 0 = boolPMF (1 / 2) (by norm_num) (by norm_num) := by
  ext x
  rw [DiscreteSCM.entailedVarPMF_def, DiscreteSCM.entailedMapPMF_def,
    DiscreteSCM.entailedJointPMF_def, PMF.map_comp, map_pi_fin3]
  simp_rw [Function.comp_apply, dpiCounter_eval_eq]
  simp only [dpiObsEv, Fin.sum_univ_two, Fin.isValue, Fin.cons_zero, dpiCounterSCM,
    boolPMF_zero, boolPMF_one, ofReal_sub_half_ennreal, ofReal_half_ennreal]
  fin_cases x
  · change _ = boolPMF (1 / 2) _ _ 0
    rw [boolPMF_zero, ofReal_sub_half_ennreal]
    simp [half_ennreal_cube_sum, quarter_ennreal_add]
  · change _ = boolPMF (1 / 2) _ _ 1
    rw [boolPMF_one, ofReal_half_ennreal]
    simp [half_ennreal_cube_sum, quarter_ennreal_add]

private lemma dpiCounter_obs_Z :
    dpiCounterSCM.entailedVarPMF 2 = boolPMF (1 / 2) (by norm_num) (by norm_num) := by
  ext z
  rw [DiscreteSCM.entailedVarPMF_def, DiscreteSCM.entailedMapPMF_def,
    DiscreteSCM.entailedJointPMF_def, PMF.map_comp, map_pi_fin3]
  simp_rw [Function.comp_apply, dpiCounter_eval_eq]
  simp only [dpiObsEv, Fin.sum_univ_two, Fin.isValue, Fin.cons_zero, dpiCounterSCM,
    boolPMF_zero, boolPMF_one, ofReal_sub_half_ennreal, ofReal_half_ennreal]
  fin_cases z
  · change _ = boolPMF (1 / 2) _ _ 0
    rw [boolPMF_zero, ofReal_sub_half_ennreal]
    simp [half_ennreal_cube_sum, quarter_ennreal_add]
  · change _ = boolPMF (1 / 2) _ _ 1
    rw [boolPMF_one, ofReal_half_ennreal]
    simp [half_ennreal_cube_sum, quarter_ennreal_add]

private lemma dpiCounter_obs_Y (y : Fin 3) :
    dpiCounterSCM.entailedVarPMF 1 y =
      if y = 0 then 4⁻¹ else if y = 1 then 4⁻¹ else 2⁻¹ := by
  rw [DiscreteSCM.entailedVarPMF_def, DiscreteSCM.entailedMapPMF_def,
    DiscreteSCM.entailedJointPMF_def, PMF.map_comp, map_pi_fin3]
  simp_rw [Function.comp_apply, dpiCounter_eval_eq]
  simp only [dpiObsEv, Fin.sum_univ_two, Fin.isValue, Fin.cons_zero, Fin.cons_one, dpiCounterSCM,
    boolPMF_zero, boolPMF_one, ofReal_sub_half_ennreal, ofReal_half_ennreal]
  fin_cases y <;> simp [Fin.ext_iff, half_ennreal_cube_sum, quarter_ennreal_add]

public section

/-- In `dpiCounterSCM`, `H(X) = 1` bit. -/
theorem dpiCounter_obsEntropy_X :
    bitPMFEntropy (dpiCounterSCM.entailedVarPMF 0) = 1 := by
  rw [dpiCounter_obs_X, bitPMFEntropy_fair_fin2]

/-- In `dpiCounterSCM`, `H(Z) = 1` bit. -/
theorem dpiCounter_obsEntropy_Z :
    bitPMFEntropy (dpiCounterSCM.entailedVarPMF 2) = 1 := by
  rw [dpiCounter_obs_Z, bitPMFEntropy_fair_fin2]

/-- In `dpiCounterSCM`, `H(Y) = 3 / 2` bits. -/
theorem dpiCounter_obsEntropy_Y :
    bitPMFEntropy (dpiCounterSCM.entailedVarPMF 1) = 3 / 2 := by
  rw [bitPMFEntropy_eq_sum]
  change (∑ y : Fin 3, Real.negMulLog (dpiCounterSCM.entailedVarPMF 1 y).toReal) / Real.log 2 =
    3 / 2
  rw [Fin.sum_univ_three, dpiCounter_obs_Y 0, dpiCounter_obs_Y 1, dpiCounter_obs_Y 2]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  simp only [↓reduceIte, show ¬ ((1 : Fin 3) = 0) by decide,
    show ¬ ((2 : Fin 3) = 0) by decide, show ¬ ((2 : Fin 3) = 1) by decide]
  have ht4 : (4⁻¹ : ℝ≥0∞).toReal = 4⁻¹ := by norm_num
  have ht2 : (2⁻¹ : ℝ≥0∞).toReal = 2⁻¹ := by norm_num
  rw [ht4, ht2, negMulLog_quarter, negMulLog_half]
  field_simp [hlog2]
  ring

/-- In `dpiCounterSCM` with protocol `X' ~ δ(0)`, `I_c(Y | do(X ~ X')) = 1 / 2`. -/
theorem dpiCounter_causalInfoGain_Y :
    causalInfoGain dpiCounterSCM 0 (PMF.pure 0) (fun ω ↦ ω 1) = 1 / 2 := by
  rw [causalInfoGain_def]
  change bitPMFEntropy (dpiCounterSCM.entailedVarPMF 1) -
    causalEntropy dpiCounterSCM 0 (PMF.pure 0) (fun ω ↦ ω 1) = 1 / 2
  rw [dpiCounter_obsEntropy_Y, causalEntropy_def]
  change 3 / 2 - ∑ x : Fin 2, ((PMF.pure (0 : Fin 2) x).toReal *
    bitPMFEntropy ((dpiCounterSCM.atomicIntervene 0 x).entailedVarPMF 1)) = 1 / 2
  rw [Fin.sum_univ_two, PMF.pure_apply, PMF.pure_apply, ite_eq_left rfl,
    ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
  have hY0 : bitPMFEntropy ((dpiCounterSCM.atomicIntervene 0 0).entailedVarPMF 1) = 1 := by
    rw [bitPMFEntropy_eq_sum]
    change (∑ y : Fin 3,
      Real.negMulLog (((dpiCounterSCM.atomicIntervene 0 0).entailedVarPMF 1) y).toReal) /
        Real.log 2 = 1
    rw [Fin.sum_univ_three, dpiCounter_atomic_zero_Y 0, dpiCounter_atomic_zero_Y 1,
      dpiCounter_atomic_zero_Y 2]
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    simp only [↓reduceIte, show ¬ ((1 : Fin 3) = 0) by decide,
      show ¬ ((2 : Fin 3) = 0) by decide, show ¬ ((2 : Fin 3) = 1) by decide,
      ENNReal.toReal_zero]
    have ht2 : (2⁻¹ : ℝ≥0∞).toReal = 2⁻¹ := by norm_num
    rw [ht2, negMulLog_half, negMulLog_zero]
    field_simp [hlog2]
    ring
  rw [hY0]
  norm_num

/-- In `dpiCounterSCM` with protocol `X' ~ δ(0)`, `I_c(Z | do(X ~ X')) = 1`. -/
theorem dpiCounter_causalInfoGain_Z :
    causalInfoGain dpiCounterSCM 0 (PMF.pure 0) (fun ω ↦ ω 2) = 1 := by
  rw [causalInfoGain_def]
  change bitPMFEntropy (dpiCounterSCM.entailedVarPMF 2) -
    causalEntropy dpiCounterSCM 0 (PMF.pure 0) (fun ω ↦ ω 2) = 1
  rw [dpiCounter_obsEntropy_Z, causalEntropy_def]
  change 1 - ∑ x : Fin 2, ((PMF.pure (0 : Fin 2) x).toReal *
    bitPMFEntropy ((dpiCounterSCM.atomicIntervene 0 x).entailedVarPMF 2)) = 1
  rw [Fin.sum_univ_two, PMF.pure_apply, PMF.pure_apply, ite_eq_left rfl,
    ite_eq_right (by decide : (1 : Fin 2) ≠ 0), dpiCounter_atomic_zero_Z, bitPMFEntropy_pure]
  norm_num

/-- Failure of a causal data processing inequality along `X → Y → Z` (Section 4.1, L592):
`I_c(Y | do(X ~ X')) = 1 / 2 < 1 = I_c(Z | do(X ~ X'))`. -/
theorem dpiCounter_chain_ineq :
    causalInfoGain dpiCounterSCM 0 (PMF.pure 0) (fun ω ↦ ω 1) <
      causalInfoGain dpiCounterSCM 0 (PMF.pure 0) (fun ω ↦ ω 2) := by
  rw [dpiCounter_causalInfoGain_Y, dpiCounter_causalInfoGain_Z]
  norm_num

end

end DpiCounter

end Examples

end Papers.arxiv_2402_01341
