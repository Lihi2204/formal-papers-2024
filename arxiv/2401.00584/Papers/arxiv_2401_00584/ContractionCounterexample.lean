/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Hassi, H. S. V. de Snoo, "Representing
   maps for semibounded forms and their Lebesgue‐type decompositions", arXiv:2401.00584,
   https://arxiv.org/abs/2401.00584, DOI: https://doi.org/10.1112/jlms.70368. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_00584.LebesgueTypeUniqueness

/-!
# Simultaneous Counterexample to Contraction Converses

Constructs the simultaneous Hilbert-space counterexample (`main.tex:1660-1663`) on
`WithLp 2 (ℓ²(ℕ, ℂ) × ℓ²(ℕ, ℂ))` showing that the converses of `\label{alf}` and `\label{bet}`
fail: `(1 - C)^{1/2} Q` is closable and `C Q` is singular, while `(1 - C) Q` is not closable
and `C^{1/2} Q` is not singular.

All theorems in this module use only the standard Lean axioms.

## Main declarations

* `Papers.arxiv_2401_00584.exists_not_closable_one_sub_and_not_singular_sqrt`: simultaneous
  counterexample on `WithLp 2 (ℓ²(ℕ, ℂ) × ℓ²(ℕ, ℂ))`.

## Source correspondence

Corresponds to the end of Section 5 of `arXiv:2401.00584`
(`main.tex:1660-1663`).

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Complex Filter Topology
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace Papers.arxiv_2401_00584

section ContractionCounterexample

/-! #### Simultaneous counterexample to the converses of `\eqref{alf}` and `\eqref{bet}` -/

private def dyadicExp : ℕ → ℕ
  | 0 => 0
  | n + 1 => if (n + 1) % 2 = 0 then 1 + dyadicExp ((n + 1) / 2) else 0

private lemma dyadicExp_lt {n : ℕ} (hn : 1 ≤ n) : dyadicExp n < n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | m
    · omega
    · unfold dyadicExp
      split_ifs with h
      · have hpos : 1 ≤ (m + 1) / 2 := by omega
        have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (by omega) (by norm_num)
        have ih' := ih ((m + 1) / 2) hlt hpos
        omega
      · omega

private lemma two_pow_dyadicExp_le {n : ℕ} (hn : 1 ≤ n) : 2 ^ dyadicExp n ≤ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | m
    · omega
    · unfold dyadicExp
      split_ifs with h
      · have hpos : 1 ≤ (m + 1) / 2 := by omega
        have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (by omega) (by norm_num)
        have ih' := ih ((m + 1) / 2) hlt hpos
        rw [pow_add, pow_one]
        omega
      · exact hn

private lemma dyadicExp_pow_mul (k m : ℕ) : dyadicExp (2 ^ k * (2 * m + 1)) = k := by
  induction k with
  | zero =>
    rw [pow_zero, one_mul, show 2 * m + 1 = (2 * m) + 1 from rfl, dyadicExp]
    simp
  | succ k ih =>
    have hpos : 1 ≤ 2 ^ (k + 1) * (2 * m + 1) :=
      Nat.mul_pos (pow_pos (by norm_num) _) (by omega)
    have hsplit : 2 ^ (k + 1) * (2 * m + 1) = (2 ^ (k + 1) * (2 * m + 1) - 1) + 1 := by omega
    have heven : 2 ^ (k + 1) * (2 * m + 1) % 2 = 0 := by
      rw [pow_succ', mul_assoc, Nat.mul_mod_right]
    have hdiv : 2 ^ (k + 1) * (2 * m + 1) / 2 = 2 ^ k * (2 * m + 1) := by
      rw [pow_succ', mul_assoc, Nat.mul_div_right _ (by norm_num)]
    conv_lhs => rw [hsplit]
    rw [dyadicExp]
    rw [← hsplit, ite_eq_left_of_eq_true _ _ (eq_true heven), hdiv, ih]
    ring

private lemma four_mul_le_two_pow_succ (k : ℕ) : 4 * k ≤ 2 ^ (k + 1) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rcases k with _ | k
    · norm_num
    · have h : 4 ≤ 2 ^ (k + 2) := by
        have h4 : 2 ^ 2 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      calc 4 * (k + 1 + 1) = 4 * (k + 1) + 4 := by ring
        _ ≤ 2 ^ (k + 2) + 2 ^ (k + 2) := Nat.add_le_add ih h
        _ = 2 ^ (k + 1 + 1 + 1) := by rw [pow_succ']; ring

private lemma lp_norm_sq_eq_tsum (v : lp (fun _ : ℕ ↦ ℂ) 2) :
    ‖v‖ ^ 2 = ∑' n : ℕ, ‖v n‖ ^ 2 := by
  have h1 : ‖v‖ ^ 2 = (⟪v, v⟫_ℂ).re := (inner_self_eq_norm_sq (𝕜 := ℂ) v).symm
  rw [h1, lp.inner_eq_tsum]
  change Complex.reCLM (∑' n : ℕ, ⟪v n, v n⟫_ℂ) = _
  rw [Complex.reCLM.map_tsum (lp.summable_inner v v)]
  refine tsum_congr fun n ↦ ?_
  rw [Complex.reCLM_apply]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (v n)

private lemma lp_summable_norm_sq (v : lp (fun _ : ℕ ↦ ℂ) 2) :
    Summable (fun n : ℕ ↦ ‖v n‖ ^ 2) := by
  refine (Complex.reCLM.summable (lp.summable_inner v v)).congr fun n ↦ ?_
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (v n)

private lemma eq_zero_of_mem_orthogonal_dense {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {K : Submodule ℂ E} (hK : Dense (K : Set E)) {g : E}
    (hg : g ∈ Kᗮ) : g = 0 := by
  obtain ⟨seq, hseq, hlim⟩ := mem_closure_iff_seq_limit.mp (hK g)
  have hzero : (fun n ↦ ⟪seq n, g⟫_ℂ) = fun _ ↦ 0 := funext fun n ↦ hg _ (hseq n)
  have hlim' : Tendsto (fun n ↦ ⟪seq n, g⟫_ℂ) atTop (𝓝 ⟪g, g⟫_ℂ) :=
    (continuous_id.inner continuous_const).continuousAt.tendsto.comp hlim
  rw [hzero] at hlim'
  exact inner_self_eq_zero.mp (tendsto_nhds_unique hlim' tendsto_const_nhds)

private def diagCLM (d : ℕ → ℝ) (hd0 : ∀ n, 0 ≤ d n) (hd1 : ∀ n, d n ≤ 1) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  let L : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    { toFun := fun x ↦ ⟨fun n ↦ (d n : ℂ) * x n, show Memℓp (fun n ↦ (d n : ℂ) * x n) 2 by
        have hx2 := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp x.2
        rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
        refine hx2.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
        simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (hd0 n)]
        exact pow_le_pow_left₀ (mul_nonneg (hd0 n) (norm_nonneg _))
          (mul_le_of_le_one_left (norm_nonneg _) (hd1 n)) 2⟩
      map_add' := fun x y ↦ by
        ext n
        change (d n : ℂ) * (x n + y n) = (d n : ℂ) * x n + (d n : ℂ) * y n
        ring
      map_smul' := fun c x ↦ by
        ext n
        change (d n : ℂ) * (c * x n) = c * ((d n : ℂ) * x n)
        ring }
  L.mkContinuous 1 fun x ↦ by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    have hL_mem : Memℓp (fun n ↦ (d n : ℂ) * x n) 2 := (L x).2
    have hLx : ‖L x‖ ^ 2 = ∑' n : ℕ, ‖(d n : ℂ) * x n‖ ^ 2 := by
      have h := lp_norm_sq_eq_tsum (L x)
      exact h
    rw [hLx, lp_norm_sq_eq_tsum x]
    refine Summable.tsum_le_tsum (fun n ↦ ?_) (lp_summable_norm_sq (L x)) (lp_summable_norm_sq x)
    change ‖(d n : ℂ) * x n‖ ^ 2 ≤ ‖x n‖ ^ 2
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hd0 n)]
    exact pow_le_pow_left₀ (mul_nonneg (hd0 n) (norm_nonneg _))
      (mul_le_of_le_one_left (norm_nonneg _) (hd1 n)) 2

@[simp]
private lemma diagCLM_apply (d : ℕ → ℝ) (hd0 : ∀ n, 0 ≤ d n) (hd1 : ∀ n, d n ≤ 1)
    (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    diagCLM d hd0 hd1 x n = (d n : ℂ) * x n := by
  dsimp only [diagCLM]
  rw [LinearMap.mkContinuous_apply]
  rfl

private lemma isNonneg_diagCLM (d : ℕ → ℝ) (hd0 : ∀ n, 0 ≤ d n) (hd1 : ∀ n, d n ≤ 1) :
    0 ≤ diagCLM d hd0 hd1 := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · change ⟪diagCLM d hd0 hd1 x, y⟫_ℂ = ⟪x, diagCLM d hd0 hd1 y⟫_ℂ
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    congr 1; ext n
    simp only [diagCLM_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    ring
  · rw [ContinuousLinearMap.reApplyInnerSelf_apply, lp.inner_eq_tsum]
    change 0 ≤ Complex.reCLM (∑' n : ℕ, ⟪diagCLM d hd0 hd1 x n, x n⟫_ℂ)
    rw [Complex.reCLM.map_tsum (lp.summable_inner _ _)]
    refine tsum_nonneg fun n ↦ ?_
    simp only [Complex.reCLM_apply, diagCLM_apply, RCLike.inner_apply, map_mul,
      Complex.conj_ofReal]
    rw [mul_left_comm, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_nonneg (hd0 n) (Complex.normSq_nonneg _)

private lemma norm_diagCLM_le_one (d : ℕ → ℝ) (hd0 : ∀ n, 0 ≤ d n) (hd1 : ∀ n, d n ≤ 1) :
    ‖diagCLM d hd0 hd1‖ ≤ 1 := by
  dsimp only [diagCLM]
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma posSqrt_diagCLM (d : ℕ → ℝ) (hd0 : ∀ n, 0 ≤ d n) (hd1 : ∀ n, d n ≤ 1) :
    (diagCLM d hd0 hd1).posSqrt =
      diagCLM (fun n ↦ Real.sqrt (d n)) (fun _ ↦ Real.sqrt_nonneg _)
        (fun n ↦ Real.sqrt_le_one.mpr (hd1 n)) := by
  symm
  rw [ContinuousLinearMap.eq_posSqrt_iff (isNonneg_diagCLM d hd0 hd1)]
  refine ⟨isNonneg_diagCLM _ _ _, ?_⟩
  ext x n
  simp only [ContinuousLinearMap.comp_apply, diagCLM_apply, ← mul_assoc, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (hd0 n)]

private lemma injective_diagCLM (d : ℕ → ℝ) (hd0 : ∀ n, 0 < d n) (hd1 : ∀ n, d n ≤ 1) :
    Function.Injective (diagCLM d (fun n ↦ (hd0 n).le) hd1) := by
  intro x y hxy
  ext n
  have hn := congrArg (fun v : lp (fun _ : ℕ ↦ ℂ) 2 ↦ v n) hxy
  simp only [diagCLM_apply] at hn
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (hd0 n).ne') hn

private lemma surjective_diagCLM {d : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (hdc : ∀ n, c ≤ d n)
    (hd1 : ∀ n, d n ≤ 1) :
    Function.Surjective (diagCLM d (fun n ↦ (hc.trans_le (hdc n)).le) hd1) := by
  intro y
  have hdc_le1 : ∀ n, c * (d n)⁻¹ ≤ 1 := fun n ↦ by
    rw [← div_eq_mul_inv, div_le_one (hc.trans_le (hdc n))]; exact hdc n
  let x := diagCLM (fun n ↦ c * (d n)⁻¹)
    (fun n ↦ mul_nonneg hc.le (inv_nonneg.mpr (hc.trans_le (hdc n)).le)) hdc_le1 y
  refine ⟨((c : ℂ)⁻¹) • x, ?_⟩
  ext n
  have hdnz : (d n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hc.trans_le (hdc n)).ne'
  have hcnz : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  simp only [diagCLM_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, x]
  push_cast
  field_simp [hdnz, hcnz]

private lemma denseRange_diagCLM (d : ℕ → ℝ) (hd0 : ∀ n, 0 < d n) (hd1 : ∀ n, d n ≤ 1) :
    Dense (LinearMap.range (diagCLM d (fun n ↦ (hd0 n).le) hd1).toLinearMap :
      Set (lp (fun _ : ℕ ↦ ℂ) 2)) := by
  let H₂ := lp (fun _ : ℕ ↦ ℂ) 2
  rw [dense_iff_closure_eq]
  change ((LinearMap.range (diagCLM d _ hd1).toLinearMap).topologicalClosure : Set H₂) = Set.univ
  let M := (LinearMap.range (diagCLM d (fun n ↦ (hd0 n).le) hd1).toLinearMap).topologicalClosure
  have : CompleteSpace ↥M := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have : M.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace _
  rw [← Submodule.top_coe (R := ℂ) (M := H₂), SetLike.coe_set_eq,
    ← Submodule.orthogonal_eq_bot_iff, Submodule.orthogonal_closure, Submodule.eq_bot_iff]
  intro y hy
  ext n
  have horth : ⟪diagCLM d (fun n ↦ (hd0 n).le) hd1 (lp.single 2 n 1), y⟫_ℂ = 0 :=
    hy _ ⟨lp.single 2 n 1, rfl⟩
  have hsingle : diagCLM d (fun n ↦ (hd0 n).le) hd1 (lp.single 2 n 1) =
      (d n : ℂ) • lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1 := by
    ext k
    simp only [diagCLM_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply]
    by_cases hk : k = n <;> simp [hk]
  rw [hsingle, inner_smul_left, starRingEnd_apply, Complex.star_def, Complex.conj_ofReal,
    lp.inner_eq_tsum, tsum_eq_single n (fun k hk ↦ by simp [lp.single_apply, hk])] at horth
  simp only [lp.coeFn_single, Pi.single_eq_same, RCLike.inner_apply, map_one, mul_one,
    mul_eq_zero, Complex.ofReal_eq_zero] at horth
  simpa using horth.resolve_left (hd0 n).ne'

private def weightedDyadicCLM (c : ℝ) (hc0 : 0 < c) (hc : c ≤ 1 / 8) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  let H₂ := lp (fun _ : ℕ ↦ ℂ) 2
  let f : H₂ → ℕ → ℂ := fun x n ↦
    if n = 0 then x 0
    else ((1 / 16 : ℝ) ^ n : ℂ) * x n + ((c ^ (n + 4) : ℝ) : ℂ) * x (dyadicExp n)
  have hf_bd : ∀ (x : H₂) (n : ℕ), ‖f x n‖ ≤ 2 * (1 / 2 : ℝ) ^ n * ‖x‖ := fun x n ↦ by
    rcases n with _ | m
    · simp only [f, ↓reduceIte, pow_zero, mul_one]
      exact (lp.norm_apply_le_norm (by norm_num) x 0).trans
        (by linarith [norm_nonneg (x 0), norm_nonneg x])
    · simp only [f, Nat.succ_ne_zero, ↓reduceIte]
      have hx1 : ‖x (m + 1)‖ ≤ ‖x‖ := lp.norm_apply_le_norm (by norm_num) x (m + 1)
      have hx2 : ‖x (dyadicExp (m + 1))‖ ≤ ‖x‖ :=
        lp.norm_apply_le_norm (by norm_num) x (dyadicExp (m + 1))
      have h16 : (1 / 16 : ℝ) ^ (m + 1) ≤ (1 / 2 : ℝ) ^ (m + 1) :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) _
      have hc_le : c ^ (m + 1 + 4) ≤ (1 / 2 : ℝ) ^ (m + 1) := by
        calc c ^ (m + 1 + 4) ≤ c ^ (m + 1) :=
              pow_le_pow_of_le_one hc0.le (hc.trans (by norm_num)) (by omega)
          _ ≤ (1 / 2 : ℝ) ^ (m + 1) :=
              pow_le_pow_left₀ hc0.le (hc.trans (by norm_num)) _
      have hn1 : ‖((1 / 16 : ℝ) ^ (m + 1) : ℂ)‖ = (1 / 16 : ℝ) ^ (m + 1) := by
        simp only [norm_pow, Complex.norm_real,
          Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 16)]
      have hn2 : ‖((c ^ (m + 1 + 4) : ℝ) : ℂ)‖ = c ^ (m + 1 + 4) := by
        simp only [norm_pow, Complex.norm_real, Real.norm_of_nonneg hc0.le]
      calc ‖((1 / 16 : ℝ) ^ (m + 1) : ℂ) * x (m + 1) +
            ((c ^ (m + 1 + 4) : ℝ) : ℂ) * x (dyadicExp (m + 1))‖
          ≤ ‖((1 / 16 : ℝ) ^ (m + 1) : ℂ) * x (m + 1)‖ +
            ‖((c ^ (m + 1 + 4) : ℝ) : ℂ) * x (dyadicExp (m + 1))‖ := norm_add_le _ _
        _ = (1 / 16 : ℝ) ^ (m + 1) * ‖x (m + 1)‖ +
              c ^ (m + 1 + 4) * ‖x (dyadicExp (m + 1))‖ := by
            rw [norm_mul, norm_mul, hn1, hn2]
        _ ≤ (1 / 2 : ℝ) ^ (m + 1) * ‖x‖ + (1 / 2 : ℝ) ^ (m + 1) * ‖x‖ := by gcongr
        _ = 2 * (1 / 2 : ℝ) ^ (m + 1) * ‖x‖ := by ring
  have hf_mem : ∀ x : H₂, Memℓp (f x) 2 := fun x ↦ by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    have hgeom : Summable (fun n : ℕ ↦ (2 * (1 / 2 : ℝ) ^ n * ‖x‖) ^ 2) := by
      have h : (fun n : ℕ ↦ (2 * (1 / 2 : ℝ) ^ n * ‖x‖) ^ 2) =
          fun n ↦ (4 * ‖x‖ ^ 2) * (1 / 4 : ℝ) ^ n := by
        ext n
        rw [mul_pow, mul_pow, ← pow_mul, mul_comm n 2, pow_mul]
        norm_num
        ring
      rw [h]
      exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    refine hgeom.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact pow_le_pow_left₀ (norm_nonneg _) (hf_bd x n) 2
  let L : H₂ →ₗ[ℂ] H₂ :=
    { toFun := fun x ↦ ⟨f x, hf_mem x⟩
      map_add' := fun x y ↦ by
        have hadd : ∀ k, (x + y) k = x k + y k := fun _ ↦ rfl
        ext n
        rcases n with _ | m
        · change f (x + y) 0 = f x 0 + f y 0; simp [f, hadd]
        · change f (x + y) (m + 1) = f x (m + 1) + f y (m + 1)
          simp only [f, Nat.succ_ne_zero, ↓reduceIte, hadd]; ring
      map_smul' := fun a x ↦ by
        have hsmul : ∀ k, (a • x) k = a * x k := fun _ ↦ rfl
        ext n
        rcases n with _ | m
        · change f (a • x) 0 = a * f x 0; simp [f, hsmul]
        · change f (a • x) (m + 1) = a * f x (m + 1)
          simp only [f, Nat.succ_ne_zero, ↓reduceIte, hsmul]; ring }
  L.mkContinuous 3 fun x ↦ by
    have hsq : ‖L x‖ ^ 2 ≤ 9 * ‖x‖ ^ 2 := by
      have h1 : ‖L x‖ ^ 2 = ∑' n : ℕ, ‖f x n‖ ^ 2 := lp_norm_sq_eq_tsum (L x)
      have hbd_sq : ∀ n : ℕ, ‖f x n‖ ^ 2 ≤ (4 * ‖x‖ ^ 2) * (1 / 4 : ℝ) ^ n := fun n ↦ by
        have hp : (2 * (1 / 2 : ℝ) ^ n * ‖x‖) ^ 2 = (4 * ‖x‖ ^ 2) * (1 / 4 : ℝ) ^ n := by
          rw [mul_pow, mul_pow, ← pow_mul, mul_comm n 2, pow_mul]; norm_num; ring
        exact (pow_le_pow_left₀ (norm_nonneg _) (hf_bd x n) 2).trans_eq hp
      have hgeom : Summable (fun n : ℕ ↦ (4 * ‖x‖ ^ 2) * (1 / 4 : ℝ) ^ n) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      have hsum_f : Summable (fun n : ℕ ↦ ‖f x n‖ ^ 2) :=
        hgeom.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hbd_sq
      have hle_sum : ∑' n : ℕ, ‖f x n‖ ^ 2 ≤ ∑' n : ℕ, (4 * ‖x‖ ^ 2) * (1 / 4 : ℝ) ^ n :=
        Summable.tsum_le_tsum hbd_sq hsum_f hgeom
      have htsum_geom : (∑' n : ℕ, (4 * ‖x‖ ^ 2) * (1 / 4 : ℝ) ^ n) = (16 / 3 : ℝ) * ‖x‖ ^ 2 := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        ring
      rw [h1]
      exact hle_sum.trans (htsum_geom.trans_le (by nlinarith [sq_nonneg ‖x‖]))
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]
    calc ‖L x‖ ^ 2 ≤ 9 * ‖x‖ ^ 2 := hsq
      _ = (3 * ‖x‖) ^ 2 := by ring

private lemma weightedDyadicCLM_apply_zero (c : ℝ) (hc0 : 0 < c) (hc : c ≤ 1 / 8)
    (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    weightedDyadicCLM c hc0 hc x 0 = x 0 := by
  dsimp only [weightedDyadicCLM]
  rw [LinearMap.mkContinuous_apply]
  rfl

private lemma weightedDyadicCLM_apply_succ (c : ℝ) (hc0 : 0 < c) (hc : c ≤ 1 / 8)
    (x : lp (fun _ : ℕ ↦ ℂ) 2) (m : ℕ) :
    weightedDyadicCLM c hc0 hc x (m + 1) =
      ((1 / 16 : ℝ) ^ (m + 1) : ℂ) * x (m + 1) +
        ((c ^ (m + 5) : ℝ) : ℂ) * x (dyadicExp (m + 1)) := by
  dsimp only [weightedDyadicCLM]
  rw [LinearMap.mkContinuous_apply]
  simp

private lemma denseRange_weightedDyadicCLM (c : ℝ) (hc0 : 0 < c) (hc : c ≤ 1 / 8) :
    Dense (LinearMap.range (weightedDyadicCLM c hc0 hc).toLinearMap :
      Set (lp (fun _ : ℕ ↦ ℂ) 2)) := by
  let H₂ := lp (fun _ : ℕ ↦ ℂ) 2
  rw [dense_iff_closure_eq]
  change
    ((LinearMap.range (weightedDyadicCLM c hc0 hc).toLinearMap).topologicalClosure : Set H₂) =
      Set.univ
  let M := (LinearMap.range (weightedDyadicCLM c hc0 hc).toLinearMap).topologicalClosure
  have : CompleteSpace ↥M := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have : M.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace _
  rw [← Submodule.top_coe (R := ℂ) (M := H₂), SetLike.coe_set_eq,
    ← Submodule.orthogonal_eq_bot_iff, Submodule.orthogonal_closure, Submodule.eq_bot_iff]
  intro y hy
  have he : ∀ k : ℕ, ⟪weightedDyadicCLM c hc0 hc (lp.single 2 k 1), y⟫_ℂ = 0 := fun k ↦
    hy _ ⟨lp.single 2 k 1, rfl⟩
  have hsingle : ∀ k n : ℕ, weightedDyadicCLM c hc0 hc (lp.single 2 k 1) n =
      (if n = k then ((1 / 16 : ℝ) ^ k : ℂ) else 0) +
        (if 1 ≤ n ∧ dyadicExp n = k then ((c ^ (n + 4) : ℝ) : ℂ) else 0) := fun k n ↦ by
    rcases n with _ | m
    · rw [weightedDyadicCLM_apply_zero]
      by_cases hk : k = 0
      · subst hk; simp [lp.single_apply]
      · have hk0 : (0 : ℕ) ≠ k := Ne.symm hk
        simp [hk0, lp.single_apply]
    · rw [weightedDyadicCLM_apply_succ]
      by_cases h1 : m + 1 = k
      · subst h1
        have hne_d : dyadicExp (m + 1) ≠ m + 1 := (dyadicExp_lt (by omega : 1 ≤ m + 1)).ne
        simp [hne_d, lp.single_apply]
      · by_cases h2 : dyadicExp (m + 1) = k
        · have h1m : 1 ≤ m + 1 := by omega
          simp [h1, h2, h1m, lp.single_apply]
        · simp [h1, h2, lp.single_apply]
  have hy_k : ∀ k : ℕ,
      ∃ yk : H₂, (∀ n, yk n = if 1 ≤ n ∧ dyadicExp n = k then y n else 0) ∧
        ‖y k‖ ^ 2 ≤ (1 / 100 : ℝ) * ‖yk‖ ^ 2 := fun k ↦ by
    let w_fn : ℕ → ℂ := fun n ↦
      if 1 ≤ n ∧ dyadicExp n = k then (((16 : ℝ) ^ k * c ^ (n + 4) : ℝ) : ℂ) else 0
    have hw_bd : ∀ n : ℕ, ‖w_fn n‖ ^ 2 ≤ (1 / 1024 : ℝ) * (1 / 4 : ℝ) ^ n := fun n ↦ by
      dsimp only [w_fn]
      split_ifs with hn
      · have h2k : 2 ^ k ≤ n := hn.2 ▸ two_pow_dyadicExp_le hn.1
        have h4k : 4 * k ≤ 2 * n := by
          have := four_mul_le_two_pow_succ k
          have : 2 ^ (k + 1) ≤ 2 * n := by rw [pow_succ']; omega
          omega
        have h16 : (16 : ℝ) ^ k * (1 / 4 : ℝ) ^ n ≤ 1 := by
          have h1 : (16 : ℝ) ^ k = (2 : ℝ) ^ (4 * k) := by
            rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, ← pow_mul]
          have h2 : (1 / 4 : ℝ) ^ n = (1 / 2 : ℝ) ^ (2 * n) := by
            rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, ← pow_mul]
          rw [h1, h2]
          have hp : (2 : ℝ) ^ (4 * k) ≤ (2 : ℝ) ^ (2 * n) := pow_le_pow_right₀ (by norm_num) h4k
          have hmul : (2 : ℝ) ^ (2 * n) * (1 / 2 : ℝ) ^ (2 * n) = 1 := by
            rw [← mul_pow]; norm_num
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (2 * n)]
        have hc_split : c ^ (n + 4) ≤ (1 / 8 : ℝ) ^ 4 * (1 / 4 : ℝ) ^ n * (1 / 2 : ℝ) ^ n := by
          calc c ^ (n + 4) ≤ (1 / 8 : ℝ) ^ (n + 4) := pow_le_pow_left₀ hc0.le hc _
            _ = (1 / 8 : ℝ) ^ 4 * (1 / 8 : ℝ) ^ n := by rw [pow_add]; ring
            _ = (1 / 8 : ℝ) ^ 4 * ((1 / 4 : ℝ) ^ n * (1 / 2 : ℝ) ^ n) := by
                rw [← mul_pow, show (1 / 4 : ℝ) * (1 / 2 : ℝ) = 1 / 8 by norm_num]
            _ = (1 / 8 : ℝ) ^ 4 * (1 / 4 : ℝ) ^ n * (1 / 2 : ℝ) ^ n := by ring
        have hpow_le : (16 : ℝ) ^ k * c ^ (n + 4) ≤ (1 / 8 : ℝ) ^ 4 * (1 / 2 : ℝ) ^ n := by
          calc (16 : ℝ) ^ k * c ^ (n + 4)
              ≤ (16 : ℝ) ^ k * ((1 / 8 : ℝ) ^ 4 * (1 / 4 : ℝ) ^ n * (1 / 2 : ℝ) ^ n) := by gcongr
            _ = (1 / 8 : ℝ) ^ 4 * ((16 : ℝ) ^ k * (1 / 4 : ℝ) ^ n) * (1 / 2 : ℝ) ^ n := by ring
            _ ≤ (1 / 8 : ℝ) ^ 4 * 1 * (1 / 2 : ℝ) ^ n := by gcongr
            _ = (1 / 8 : ℝ) ^ 4 * (1 / 2 : ℝ) ^ n := by ring
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have hpow_eq : ((1 / 8 : ℝ) ^ 4 * (1 / 2 : ℝ) ^ n) ^ 2 =
            (1 / 4096 : ℝ) ^ 2 * (1 / 4 : ℝ) ^ n := by
          have hhalf : ((1 / 2 : ℝ) ^ n) ^ 2 = (1 / 4 : ℝ) ^ n := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
          rw [mul_pow, hhalf]; norm_num
        calc ((16 : ℝ) ^ k * c ^ (n + 4)) ^ 2 ≤ ((1 / 8 : ℝ) ^ 4 * (1 / 2 : ℝ) ^ n) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hpow_le 2
          _ = (1 / 4096 : ℝ) ^ 2 * (1 / 4 : ℝ) ^ n := hpow_eq
          _ ≤ (1 / 1024 : ℝ) * (1 / 4 : ℝ) ^ n := by gcongr; norm_num
      · simp
    have hgeom : Summable (fun n : ℕ ↦ (1 / 1024 : ℝ) * (1 / 4 : ℝ) ^ n) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hw_mem : Memℓp w_fn 2 := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr
      (hgeom.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hw_bd n)
    let wk : H₂ := ⟨w_fn, hw_mem⟩
    have hyk_mem : Memℓp (fun n ↦ if 1 ≤ n ∧ dyadicExp n = k then y n else 0) 2 := by
      have hy2 := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp y.2
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
      refine hy2.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
      simp only [ENNReal.toReal_ofNat, Real.rpow_two]
      split_ifs <;> simp
    let yk : H₂ := ⟨fun n ↦ if 1 ≤ n ∧ dyadicExp n = k then y n else 0, hyk_mem⟩
    have he_tsum := he k
    rw [lp.inner_eq_tsum] at he_tsum
    have hsum_all :=
      lp.summable_inner (𝕜 := ℂ) (weightedDyadicCLM c hc0 hc (lp.single 2 k 1)) y
    have hterm_eq : ∀ n,
        ⟪weightedDyadicCLM c hc0 hc (lp.single 2 k 1) n, y n⟫_ℂ =
          (if n = k then ((1 / 16 : ℝ) ^ k : ℂ) * y n else 0) +
            (if 1 ≤ n ∧ dyadicExp n = k then ((c ^ (n + 4) : ℝ) : ℂ) * y n else 0) := fun n ↦ by
      rw [RCLike.inner_apply, hsingle k n, map_add, mul_add]
      congr 1
      · split_ifs with hn
        · simp [hn, map_ofNat]; ring
        · simp
      · split_ifs with hn
        · simp; ring
        · simp
    have hs1 : Summable (fun n ↦ if n = k then ((1 / 16 : ℝ) ^ k : ℂ) * y n else 0) :=
      summable_of_ne_finset_zero (s := {k}) fun n hn ↦ by
        simp [show n ≠ k by simpa using hn]
    have hsum_eq' :
        (fun n ↦ if 1 ≤ n ∧ dyadicExp n = k then ((c ^ (n + 4) : ℝ) : ℂ) * y n else 0) =
          (fun n ↦ ⟪weightedDyadicCLM c hc0 hc (lp.single 2 k 1) n, y n⟫_ℂ -
            (if n = k then ((1 / 16 : ℝ) ^ k : ℂ) * y n else 0)) := by
      ext n; rw [hterm_eq n]; ring
    have hs2 : Summable (fun n ↦
        if 1 ≤ n ∧ dyadicExp n = k then ((c ^ (n + 4) : ℝ) : ℂ) * y n else 0) := by
      rw [hsum_eq']; exact hsum_all.sub hs1
    simp_rw [hterm_eq] at he_tsum
    rw [hs1.tsum_add hs2, tsum_eq_single k (fun n hn ↦ by simp [hn])] at he_tsum
    simp only [↓reduceIte] at he_tsum
    have hyk_eq : y k = -⟪wk, yk⟫_ℂ := by
      have h1 : ((1 / 16 : ℝ) ^ k : ℂ) * y k =
          -∑' n, (if 1 ≤ n ∧ dyadicExp n = k then ((c ^ (n + 4) : ℝ) : ℂ) * y n else 0) :=
        eq_neg_of_add_eq_zero_left he_tsum
      have h2 := congrArg ((16 : ℂ) ^ k * ·) h1
      have h16k : (16 : ℂ) ^ k * ((1 / 16 : ℝ) ^ k : ℂ) = 1 := by
        push_cast
        rw [← mul_pow]
        norm_num
      rw [← mul_assoc, h16k, one_mul, mul_neg, ← tsum_mul_left] at h2
      rw [h2, lp.inner_eq_tsum]
      congr 1
      refine tsum_congr fun n ↦ ?_
      dsimp only [wk, yk, w_fn]
      split_ifs with hn
      · simp only [RCLike.inner_apply, Complex.conj_ofReal]
        push_cast; ring
      · simp
    have hcs : ‖y k‖ ^ 2 ≤ ‖wk‖ ^ 2 * ‖yk‖ ^ 2 := by
      rw [hyk_eq, norm_neg]
      simpa only [mul_pow] using
        pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) wk yk) 2
    have hwk_sq : ‖wk‖ ^ 2 ≤ 1 / 100 := by
      have h1 : ‖wk‖ ^ 2 = ∑' n : ℕ, ‖w_fn n‖ ^ 2 := lp_norm_sq_eq_tsum wk
      have hsum_w : Summable (fun n ↦ ‖w_fn n‖ ^ 2) :=
        hgeom.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hw_bd
      have hts := Summable.tsum_le_tsum hw_bd hsum_w hgeom
      have hgeom_val : (∑' n : ℕ, (1 / 1024 : ℝ) * (1 / 4 : ℝ) ^ n) = (4 / 3072 : ℝ) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
      rw [h1]
      linarith
    exact ⟨yk, fun _ ↦ rfl, hcs.trans (mul_le_mul_of_nonneg_right hwk_sq (sq_nonneg _))⟩
  choose yk hyk_val hyk_bd using hy_k
  have hfin : ∀ S : Finset ℕ, ∑ k ∈ S, ‖y k‖ ^ 2 ≤ (1 / 100 : ℝ) * ‖y‖ ^ 2 := fun S ↦ by
    have h1 : ∑ k ∈ S, ‖y k‖ ^ 2 ≤ (1 / 100 : ℝ) * ∑ k ∈ S, ‖yk k‖ ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ hyk_bd k
    have h2 : ∑ k ∈ S, ‖yk k‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      have hyk_sq : ∀ k, ‖yk k‖ ^ 2 = ∑' n : ℕ, ‖yk k n‖ ^ 2 := fun k ↦ lp_norm_sq_eq_tsum (yk k)
      have hy_sq : ‖y‖ ^ 2 = ∑' n : ℕ, ‖y n‖ ^ 2 := lp_norm_sq_eq_tsum y
      have hsum_yk : ∀ k, Summable (fun n ↦ ‖yk k n‖ ^ 2) := fun k ↦ lp_summable_norm_sq (yk k)
      have hsum_y : Summable (fun n ↦ ‖y n‖ ^ 2) := lp_summable_norm_sq y
      simp_rw [hyk_sq]
      rw [← Summable.tsum_finsetSum (fun k _ ↦ hsum_yk k), hy_sq]
      refine Summable.tsum_le_tsum (fun n ↦ ?_) (summable_sum fun k _ ↦ hsum_yk k) hsum_y
      by_cases hn : 1 ≤ n
      · have hle_one : ∑ k ∈ S, ‖yk k n‖ ^ 2 ≤ ‖y n‖ ^ 2 := by
          by_cases hmem : dyadicExp n ∈ S
          · rw [Finset.sum_eq_single (dyadicExp n)]
            · rw [hyk_val]; simp [hn]
            · intro k _ hkne
              rw [hyk_val]
              split_ifs with h
              · exact absurd h.2.symm hkne
              · norm_num
            · intro habs; exact absurd hmem habs
          · rw [Finset.sum_eq_zero]
            · exact sq_nonneg _
            · intro k hk
              rw [hyk_val]
              split_ifs with h
              · exact absurd (h.2 ▸ hk) hmem
              · norm_num
        exact hle_one
      · rw [Finset.sum_eq_zero]
        · exact sq_nonneg _
        · intro k _
          rw [hyk_val]
          split_ifs with h
          · exact absurd h.1 hn
          · norm_num
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
  have hy_norm_eq : ‖y‖ ^ 2 = ∑' n : ℕ, ‖y n‖ ^ 2 := lp_norm_sq_eq_tsum y
  have hsum_y : Summable (fun n ↦ ‖y n‖ ^ 2) := lp_summable_norm_sq y
  have hy_tsum_le : ‖y‖ ^ 2 ≤ (1 / 100 : ℝ) * ‖y‖ ^ 2 := by
    rw [hy_norm_eq]
    exact hsum_y.tsum_le_of_sum_le fun S ↦ (hfin S).trans_eq (by rw [hy_norm_eq])
  have hy0 : ‖y‖ = 0 := by nlinarith [norm_nonneg y, sq_nonneg ‖y‖]
  exact norm_eq_zero.mp hy0

private lemma range_weightedDyadic_sum_inter_diag25_eq_zero
    (x y z : lp (fun _ : ℕ ↦ ℂ) 2)
    (heq : weightedDyadicCLM (1 / 8) (by norm_num) (by norm_num) x +
        weightedDyadicCLM (1 / 12) (by norm_num) (by norm_num) y =
      diagCLM (fun n ↦ (1 / 25 : ℝ) ^ n) (fun _ ↦ by positivity)
        (fun n ↦ pow_le_one₀ (by positivity) (by norm_num)) z) :
    x = 0 ∧ y = 0 := by
  have hx0 : ∀ k : ℕ, x k = 0 := fun k ↦ by
    have hcoord : ∀ m : ℕ,
        let n := 2 ^ k * (2 * m + 1)
        x k + ((2 / 3 : ℝ) ^ (n + 4) : ℂ) * y k +
          ((8 : ℝ) ^ 4 * (1 / 2 : ℝ) ^ n : ℂ) * (x n + y n) =
          ((8 : ℝ) ^ 4 * (8 / 25 : ℝ) ^ n : ℂ) * z n := fun m ↦ by
      let n := 2 ^ k * (2 * m + 1)
      have hn1 : 1 ≤ n := Nat.mul_pos (pow_pos (by norm_num) _) (by omega)
      have hn_succ : n = (n - 1) + 1 := by omega
      have hn_exp : n - 1 + 5 = n + 4 := by omega
      have hd : dyadicExp n = k := dyadicExp_pow_mul k m
      have heqn := congrArg (fun v : lp (fun _ : ℕ ↦ ℂ) 2 ↦ v n) heq
      rw [lp.coeFn_add, Pi.add_apply, hn_succ, weightedDyadicCLM_apply_succ,
        weightedDyadicCLM_apply_succ, ← hn_succ, hn_exp, hd, diagCLM_apply] at heqn
      push_cast at heqn ⊢
      have hmul := congrArg (((8 : ℂ) ^ (n + 4)) * ·) heqn
      have h18 : (8 : ℂ) ^ (n + 4) * (1 / 8 : ℂ) ^ (n + 4) = 1 := by
        rw [← mul_pow]; norm_num
      have h12 : (8 : ℂ) ^ (n + 4) * (1 / 12 : ℂ) ^ (n + 4) = (2 / 3 : ℂ) ^ (n + 4) := by
        rw [← mul_pow]; norm_num
      have h16 : (8 : ℂ) ^ (n + 4) * (1 / 16 : ℂ) ^ n = (8 : ℂ) ^ 4 * (1 / 2 : ℂ) ^ n := by
        rw [pow_add, mul_assoc, mul_comm ((8 : ℂ) ^ 4), ← mul_assoc, ← mul_pow]
        norm_num; ring
      have h25 : (8 : ℂ) ^ (n + 4) * (1 / 25 : ℂ) ^ n = (8 : ℂ) ^ 4 * (8 / 25 : ℂ) ^ n := by
        rw [pow_add, mul_assoc, mul_comm ((8 : ℂ) ^ 4), ← mul_assoc, ← mul_pow]
        norm_num; ring
      rw [mul_add, mul_add, mul_add, ← mul_assoc, h16, ← mul_assoc, h18, ← mul_assoc, h16,
        ← mul_assoc, h12, ← mul_assoc, h25] at hmul
      linear_combination hmul
    have ht1 : Tendsto (fun m : ℕ ↦ ((2 / 3 : ℝ) ^ (2 ^ k * (2 * m + 1) + 4) : ℂ) * y k) atTop
        (𝓝 0) := by
      have hnorm : ∀ m : ℕ, ‖((2 / 3 : ℝ) ^ (2 ^ k * (2 * m + 1) + 4) : ℂ) * y k‖ ≤
          ((2 / 3 : ℝ) ^ m) * ‖y k‖ := fun m ↦ by
        have hn : ‖((2 / 3 : ℝ) ^ (2 ^ k * (2 * m + 1) + 4) : ℂ)‖ =
            (2 / 3 : ℝ) ^ (2 ^ k * (2 * m + 1) + 4) := by
          rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        rw [norm_mul, hn]
        have hle : m ≤ 2 ^ k * (2 * m + 1) + 4 := by
          have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
          nlinarith
        exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) hle)
          (norm_nonneg _)
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) hnorm ?_
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 / 3 : ℝ)) (by norm_num)
          (by norm_num)).mul_const ‖y k‖
    have ht2 : Tendsto (fun m : ℕ ↦
        ((8 : ℝ) ^ 4 * (1 / 2 : ℝ) ^ (2 ^ k * (2 * m + 1)) : ℂ) *
          (x (2 ^ k * (2 * m + 1)) + y (2 ^ k * (2 * m + 1)))) atTop (𝓝 0) := by
      have hnorm : ∀ m : ℕ, ‖((8 : ℝ) ^ 4 * (1 / 2 : ℝ) ^ (2 ^ k * (2 * m + 1)) : ℂ) *
          (x (2 ^ k * (2 * m + 1)) + y (2 ^ k * (2 * m + 1)))‖ ≤
          ((8 : ℝ) ^ 4 * (‖x‖ + ‖y‖)) * (1 / 2 : ℝ) ^ m := fun m ↦ by
        have hn : ‖((8 : ℝ) ^ 4 * (1 / 2 : ℝ) ^ (2 ^ k * (2 * m + 1)) : ℂ)‖ =
            (8 : ℝ) ^ 4 * (1 / 2 : ℝ) ^ (2 ^ k * (2 * m + 1)) := by
          rw [norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
        rw [norm_mul, hn]
        have hle : m ≤ 2 ^ k * (2 * m + 1) := by
          have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; nlinarith
        have hp : (1 / 2 : ℝ) ^ (2 ^ k * (2 * m + 1)) ≤ (1 / 2 : ℝ) ^ m :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
        have hxy : ‖x (2 ^ k * (2 * m + 1)) + y (2 ^ k * (2 * m + 1))‖ ≤ ‖x‖ + ‖y‖ :=
          (norm_add_le _ _).trans (add_le_add
            (lp.norm_apply_le_norm (by norm_num) x _) (lp.norm_apply_le_norm (by norm_num) y _))
        calc (8 : ℝ) ^ 4 * (1 / 2 : ℝ) ^ (2 ^ k * (2 * m + 1)) *
              ‖x (2 ^ k * (2 * m + 1)) + y (2 ^ k * (2 * m + 1))‖
            ≤ (8 : ℝ) ^ 4 * (1 / 2 : ℝ) ^ m * (‖x‖ + ‖y‖) := by gcongr
          _ = (8 : ℝ) ^ 4 * (‖x‖ + ‖y‖) * (1 / 2 : ℝ) ^ m := by ring
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) hnorm ?_
      simpa only [mul_zero] using tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
    have ht3 : Tendsto (fun m : ℕ ↦
        ((8 : ℝ) ^ 4 * (8 / 25 : ℝ) ^ (2 ^ k * (2 * m + 1)) : ℂ) *
          z (2 ^ k * (2 * m + 1))) atTop (𝓝 0) := by
      have hnorm : ∀ m : ℕ, ‖((8 : ℝ) ^ 4 * (8 / 25 : ℝ) ^ (2 ^ k * (2 * m + 1)) : ℂ) *
          z (2 ^ k * (2 * m + 1))‖ ≤ ((8 : ℝ) ^ 4 * ‖z‖) * (8 / 25 : ℝ) ^ m := fun m ↦ by
        have hn : ‖((8 : ℝ) ^ 4 * (8 / 25 : ℝ) ^ (2 ^ k * (2 * m + 1)) : ℂ)‖ =
            (8 : ℝ) ^ 4 * (8 / 25 : ℝ) ^ (2 ^ k * (2 * m + 1)) := by
          rw [norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
        rw [norm_mul, hn]
        have hle : m ≤ 2 ^ k * (2 * m + 1) := by
          have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; nlinarith
        have hp : (8 / 25 : ℝ) ^ (2 ^ k * (2 * m + 1)) ≤ (8 / 25 : ℝ) ^ m :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
        have hz := lp.norm_apply_le_norm (by norm_num) z (2 ^ k * (2 * m + 1))
        calc (8 : ℝ) ^ 4 * (8 / 25 : ℝ) ^ (2 ^ k * (2 * m + 1)) * ‖z (2 ^ k * (2 * m + 1))‖
            ≤ (8 : ℝ) ^ 4 * (8 / 25 : ℝ) ^ m * ‖z‖ := by gcongr
          _ = (8 : ℝ) ^ 4 * ‖z‖ * (8 / 25 : ℝ) ^ m := by ring
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) hnorm ?_
      simpa only [mul_zero] using tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (8 / 25 : ℝ)) (by norm_num) (by norm_num))
    have hlim_x : Tendsto (fun _ : ℕ ↦ x k) atTop (𝓝 0) := by
      have hfn : (fun _ : ℕ ↦ x k) = fun m : ℕ ↦
          ((8 : ℝ) ^ 4 * (8 / 25 : ℝ) ^ (2 ^ k * (2 * m + 1)) : ℂ) * z (2 ^ k * (2 * m + 1)) -
            ((2 / 3 : ℝ) ^ (2 ^ k * (2 * m + 1) + 4) : ℂ) * y k -
            ((8 : ℝ) ^ 4 * (1 / 2 : ℝ) ^ (2 ^ k * (2 * m + 1)) : ℂ) *
              (x (2 ^ k * (2 * m + 1)) + y (2 ^ k * (2 * m + 1))) := by
        ext m
        have hc := hcoord m
        dsimp only at hc
        rw [← hc]
        ring
      rw [hfn]
      simpa only [sub_zero] using (ht3.sub ht1).sub ht2
    exact tendsto_nhds_unique tendsto_const_nhds hlim_x
  have hx_eq : x = 0 := by ext k; exact hx0 k
  subst hx_eq
  rw [map_zero, zero_add] at heq
  have hy0 : ∀ k : ℕ, y k = 0 := fun k ↦ by
    have hcoord : ∀ m : ℕ,
        let n := 2 ^ k * (2 * m + 1)
        y k + ((12 : ℝ) ^ 4 * (3 / 4 : ℝ) ^ n : ℂ) * y n =
          ((12 : ℝ) ^ 4 * (12 / 25 : ℝ) ^ n : ℂ) * z n := fun m ↦ by
      let n := 2 ^ k * (2 * m + 1)
      have hn1 : 1 ≤ n := Nat.mul_pos (pow_pos (by norm_num) _) (by omega)
      have hn_succ : n = (n - 1) + 1 := by omega
      have hn_exp : n - 1 + 5 = n + 4 := by omega
      have hd : dyadicExp n = k := dyadicExp_pow_mul k m
      have heqn := congrArg (fun v : lp (fun _ : ℕ ↦ ℂ) 2 ↦ v n) heq
      rw [hn_succ, weightedDyadicCLM_apply_succ, ← hn_succ, hn_exp, hd, diagCLM_apply] at heqn
      push_cast at heqn ⊢
      have hmul := congrArg (((12 : ℂ) ^ (n + 4)) * ·) heqn
      have h12 : (12 : ℂ) ^ (n + 4) * (1 / 12 : ℂ) ^ (n + 4) = 1 := by
        rw [← mul_pow]; norm_num
      have h16 : (12 : ℂ) ^ (n + 4) * (1 / 16 : ℂ) ^ n = (12 : ℂ) ^ 4 * (3 / 4 : ℂ) ^ n := by
        rw [pow_add, mul_assoc, mul_comm ((12 : ℂ) ^ 4), ← mul_assoc, ← mul_pow]
        norm_num; ring
      have h25 : (12 : ℂ) ^ (n + 4) * (1 / 25 : ℂ) ^ n = (12 : ℂ) ^ 4 * (12 / 25 : ℂ) ^ n := by
        rw [pow_add, mul_assoc, mul_comm ((12 : ℂ) ^ 4), ← mul_assoc, ← mul_pow]
        norm_num; ring
      rw [mul_add, ← mul_assoc, h16, ← mul_assoc, h12, ← mul_assoc, h25] at hmul
      linear_combination hmul
    have ht1 : Tendsto (fun m : ℕ ↦
        ((12 : ℝ) ^ 4 * (3 / 4 : ℝ) ^ (2 ^ k * (2 * m + 1)) : ℂ) *
          y (2 ^ k * (2 * m + 1))) atTop (𝓝 0) := by
      have hnorm : ∀ m : ℕ, ‖((12 : ℝ) ^ 4 * (3 / 4 : ℝ) ^ (2 ^ k * (2 * m + 1)) : ℂ) *
          y (2 ^ k * (2 * m + 1))‖ ≤ ((12 : ℝ) ^ 4 * ‖y‖) * (3 / 4 : ℝ) ^ m := fun m ↦ by
        have hn : ‖((12 : ℝ) ^ 4 * (3 / 4 : ℝ) ^ (2 ^ k * (2 * m + 1)) : ℂ)‖ =
            (12 : ℝ) ^ 4 * (3 / 4 : ℝ) ^ (2 ^ k * (2 * m + 1)) := by
          rw [norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
        rw [norm_mul, hn]
        have hle : m ≤ 2 ^ k * (2 * m + 1) := by
          have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; nlinarith
        have hp : (3 / 4 : ℝ) ^ (2 ^ k * (2 * m + 1)) ≤ (3 / 4 : ℝ) ^ m :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
        have hy := lp.norm_apply_le_norm (by norm_num) y (2 ^ k * (2 * m + 1))
        calc (12 : ℝ) ^ 4 * (3 / 4 : ℝ) ^ (2 ^ k * (2 * m + 1)) * ‖y (2 ^ k * (2 * m + 1))‖
            ≤ (12 : ℝ) ^ 4 * (3 / 4 : ℝ) ^ m * ‖y‖ := by gcongr
          _ = (12 : ℝ) ^ 4 * ‖y‖ * (3 / 4 : ℝ) ^ m := by ring
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) hnorm ?_
      simpa only [mul_zero] using tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3 / 4 : ℝ)) (by norm_num) (by norm_num))
    have ht2 : Tendsto (fun m : ℕ ↦
        ((12 : ℝ) ^ 4 * (12 / 25 : ℝ) ^ (2 ^ k * (2 * m + 1)) : ℂ) *
          z (2 ^ k * (2 * m + 1))) atTop (𝓝 0) := by
      have hnorm : ∀ m : ℕ, ‖((12 : ℝ) ^ 4 * (12 / 25 : ℝ) ^ (2 ^ k * (2 * m + 1)) : ℂ) *
          z (2 ^ k * (2 * m + 1))‖ ≤ ((12 : ℝ) ^ 4 * ‖z‖) * (12 / 25 : ℝ) ^ m := fun m ↦ by
        have hn : ‖((12 : ℝ) ^ 4 * (12 / 25 : ℝ) ^ (2 ^ k * (2 * m + 1)) : ℂ)‖ =
            (12 : ℝ) ^ 4 * (12 / 25 : ℝ) ^ (2 ^ k * (2 * m + 1)) := by
          rw [norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
        rw [norm_mul, hn]
        have hle : m ≤ 2 ^ k * (2 * m + 1) := by
          have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; nlinarith
        have hp : (12 / 25 : ℝ) ^ (2 ^ k * (2 * m + 1)) ≤ (12 / 25 : ℝ) ^ m :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
        have hz := lp.norm_apply_le_norm (by norm_num) z (2 ^ k * (2 * m + 1))
        calc (12 : ℝ) ^ 4 * (12 / 25 : ℝ) ^ (2 ^ k * (2 * m + 1)) * ‖z (2 ^ k * (2 * m + 1))‖
            ≤ (12 : ℝ) ^ 4 * (12 / 25 : ℝ) ^ m * ‖z‖ := by gcongr
          _ = (12 : ℝ) ^ 4 * ‖z‖ * (12 / 25 : ℝ) ^ m := by ring
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) hnorm ?_
      simpa only [mul_zero] using tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (12 / 25 : ℝ)) (by norm_num) (by norm_num))
    have hlim_y : Tendsto (fun _ : ℕ ↦ y k) atTop (𝓝 0) := by
      have hfn : (fun _ : ℕ ↦ y k) = fun m : ℕ ↦
          ((12 : ℝ) ^ 4 * (12 / 25 : ℝ) ^ (2 ^ k * (2 * m + 1)) : ℂ) *
            z (2 ^ k * (2 * m + 1)) -
            ((12 : ℝ) ^ 4 * (3 / 4 : ℝ) ^ (2 ^ k * (2 * m + 1)) : ℂ) *
              y (2 ^ k * (2 * m + 1)) := by
        ext m; have hc := hcoord m; dsimp only at hc; rw [← hc]; ring
      rw [hfn]
      simpa only [sub_zero] using ht2.sub ht1
    exact tendsto_nhds_unique tendsto_const_nhds hlim_y
  exact ⟨rfl, by ext k; exact hy0 k⟩

private def blockDiagCLM {K₁ K₂ : Type*}
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂]
    (C₁ : K₁ →L[ℂ] K₁) (C₂ : K₂ →L[ℂ] K₂) :
    WithLp 2 (K₁ × K₂) →L[ℂ] WithLp 2 (K₁ × K₂) :=
  let L : WithLp 2 (K₁ × K₂) →ₗ[ℂ] WithLp 2 (K₁ × K₂) :=
    { toFun := fun x ↦ WithLp.toLp 2 (C₁ x.fst, C₂ x.snd)
      map_add' := fun x y ↦ by
        apply WithLp.ofLp_injective 2
        ext1
        · change C₁ (x + y).ofLp.1 = C₁ x.fst + C₁ y.fst
          rw [WithLp.ofLp_add, Prod.fst_add, map_add]; rfl
        · change C₂ (x + y).ofLp.2 = C₂ x.snd + C₂ y.snd
          rw [WithLp.ofLp_add, Prod.snd_add, map_add]; rfl
      map_smul' := fun c x ↦ by
        apply WithLp.ofLp_injective 2
        ext1
        · change C₁ (c • x).ofLp.1 = c • C₁ x.fst
          rw [WithLp.ofLp_smul, Prod.smul_fst, map_smul]; rfl
        · change C₂ (c • x).ofLp.2 = c • C₂ x.snd
          rw [WithLp.ofLp_smul, Prod.smul_snd, map_smul]; rfl }
  L.mkContinuous (max ‖C₁‖ ‖C₂‖) fun x ↦ by
    have hM0 : 0 ≤ max ‖C₁‖ ‖C₂‖ := le_max_of_le_left (norm_nonneg _)
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM0 (norm_nonneg _)), mul_pow,
      WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    have h1 : ‖C₁ x.fst‖ ^ 2 ≤ (max ‖C₁‖ ‖C₂‖) ^ 2 * ‖x.fst‖ ^ 2 := by
      have hb : ‖C₁ x.fst‖ ≤ max ‖C₁‖ ‖C₂‖ * ‖x.fst‖ :=
        (C₁.le_opNorm _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq (by ring)
    have h2 : ‖C₂ x.snd‖ ^ 2 ≤ (max ‖C₁‖ ‖C₂‖) ^ 2 * ‖x.snd‖ ^ 2 := by
      have hb : ‖C₂ x.snd‖ ≤ max ‖C₁‖ ‖C₂‖ * ‖x.snd‖ :=
        (C₂.le_opNorm _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
      exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq (by ring)
    have : ‖(L x).fst‖ ^ 2 + ‖(L x).snd‖ ^ 2 = ‖C₁ x.fst‖ ^ 2 + ‖C₂ x.snd‖ ^ 2 := rfl
    linarith

@[simp]
private lemma blockDiagCLM_apply_fst {K₁ K₂ : Type*}
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂]
    (C₁ : K₁ →L[ℂ] K₁) (C₂ : K₂ →L[ℂ] K₂) (x : WithLp 2 (K₁ × K₂)) :
    (blockDiagCLM C₁ C₂ x).fst = C₁ x.fst := by
  dsimp only [blockDiagCLM]
  rw [LinearMap.mkContinuous_apply]
  rfl

@[simp]
private lemma blockDiagCLM_apply_snd {K₁ K₂ : Type*}
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂]
    (C₁ : K₁ →L[ℂ] K₁) (C₂ : K₂ →L[ℂ] K₂) (x : WithLp 2 (K₁ × K₂)) :
    (blockDiagCLM C₁ C₂ x).snd = C₂ x.snd := by
  dsimp only [blockDiagCLM]
  rw [LinearMap.mkContinuous_apply]
  rfl

private lemma isNonneg_blockDiagCLM {K₁ K₂ : Type*}
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂]
    {C₁ : K₁ →L[ℂ] K₁} {C₂ : K₂ →L[ℂ] K₂} (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂) :
    0 ≤ blockDiagCLM C₁ C₂ := by
  have hp₁ := ContinuousLinearMap.nonneg_iff_isPositive.mp h₁
  have hp₂ := ContinuousLinearMap.nonneg_iff_isPositive.mp h₂
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    change ⟪(blockDiagCLM C₁ C₂ x).fst, y.fst⟫_ℂ + ⟪(blockDiagCLM C₁ C₂ x).snd, y.snd⟫_ℂ =
      ⟪x.fst, (blockDiagCLM C₁ C₂ y).fst⟫_ℂ + ⟪x.snd, (blockDiagCLM C₁ C₂ y).snd⟫_ℂ
    simp only [blockDiagCLM_apply_fst, blockDiagCLM_apply_snd]
    rw [← ContinuousLinearMap.coe_coe C₁, ← ContinuousLinearMap.coe_coe C₂,
      hp₁.1 x.fst y.fst, hp₂.1 x.snd y.snd]
  · rw [ContinuousLinearMap.reApplyInnerSelf_apply, WithLp.prod_inner_apply, map_add]
    change 0 ≤ RCLike.re ⟪(blockDiagCLM C₁ C₂ x).fst, x.fst⟫_ℂ +
      RCLike.re ⟪(blockDiagCLM C₁ C₂ x).snd, x.snd⟫_ℂ
    simp only [blockDiagCLM_apply_fst, blockDiagCLM_apply_snd,
      ← ContinuousLinearMap.reApplyInnerSelf_apply]
    exact add_nonneg (hp₁.2 x.fst) (hp₂.2 x.snd)

private lemma norm_blockDiagCLM_le_one {K₁ K₂ : Type*}
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂]
    {C₁ : K₁ →L[ℂ] K₁} {C₂ : K₂ →L[ℂ] K₂} (h₁ : ‖C₁‖ ≤ 1) (h₂ : ‖C₂‖ ≤ 1) :
    ‖blockDiagCLM C₁ C₂‖ ≤ 1 := by
  dsimp only [blockDiagCLM]
  exact (LinearMap.mkContinuous_norm_le _ (le_max_of_le_left (norm_nonneg _)) _).trans
    (max_le h₁ h₂)

private lemma posSqrt_blockDiagCLM {K₁ K₂ : Type*}
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    {C₁ : K₁ →L[ℂ] K₁} {C₂ : K₂ →L[ℂ] K₂} (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂) :
    (blockDiagCLM C₁ C₂).posSqrt = blockDiagCLM C₁.posSqrt C₂.posSqrt := by
  symm
  rw [ContinuousLinearMap.eq_posSqrt_iff (isNonneg_blockDiagCLM h₁ h₂)]
  refine ⟨isNonneg_blockDiagCLM (ContinuousLinearMap.posSqrt_nonneg _)
      (ContinuousLinearMap.posSqrt_nonneg _), ?_⟩
  apply ContinuousLinearMap.ext
  intro x
  apply WithLp.ofLp_injective 2
  ext1
  · change (blockDiagCLM C₁.posSqrt C₂.posSqrt
      (blockDiagCLM C₁.posSqrt C₂.posSqrt x)).fst = (blockDiagCLM C₁ C₂ x).fst
    simp only [blockDiagCLM_apply_fst]
    exact ContinuousLinearMap.posSqrt_posSqrt_apply h₁ x.fst
  · change (blockDiagCLM C₁.posSqrt C₂.posSqrt
      (blockDiagCLM C₁.posSqrt C₂.posSqrt x)).snd = (blockDiagCLM C₁ C₂ x).snd
    simp only [blockDiagCLM_apply_snd]
    exact ContinuousLinearMap.posSqrt_posSqrt_apply h₂ x.snd

/-- Simultaneous counterexample to the converses of `\eqref{alf}` and `\eqref{bet}`
(`main.tex:1660-1663`): on `K = WithLp 2 (ℓ²(ℕ, ℂ) × ℓ²(ℕ, ℂ))`, there exist a densely defined
closed injective surjective operator `Q : K →ₗ.[ℂ] K` and a nonnegative contraction
`0 ≤ C`, `‖C‖ ≤ 1` such that `(1 - C)^{1/2} Q` is closable and `C Q` is singular, while
`(1 - C) Q` is not closable and `C^{1/2} Q` is not singular. -/
theorem exists_not_closable_one_sub_and_not_singular_sqrt :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (Q : K →ₗ.[ℂ] K) (C : K →L[ℂ] K),
      Dense (Q.domain : Set K) ∧ Q.IsClosed ∧
        0 ≤ C ∧ ‖C‖ ≤ 1 ∧
        Submodule.IsRelClosable (Q.graph.lmCompRel (1 - C).posSqrt.toLinearMap) ∧
        ¬ Submodule.IsRelClosable (Q.graph.lmCompRel (1 - C).toLinearMap) ∧
        Submodule.IsRelSingular (Q.graph.lmCompRel C.toLinearMap) ∧
        ¬ Submodule.IsRelSingular (Q.graph.lmCompRel C.posSqrt.toLinearMap) := by
  let H₀ : Type := lp (fun _ : ℕ ↦ ℂ) 2
  let K : Type := WithLp 2 (H₀ × H₀)
  let a1 : ℕ → ℝ := fun n ↦ (1 / 625 : ℝ) ^ (n + 1)
  let a2 : ℕ → ℝ := fun n ↦ (1 / 25 : ℝ) ^ (n + 1)
  let a3 : ℕ → ℝ := fun n ↦ (1 / 5 : ℝ) ^ (n + 1)
  let A₁ := diagCLM a1 (fun _ ↦ by positivity) (fun n ↦ pow_le_one₀ (by positivity) (by norm_num))
  let A₂ := diagCLM a2 (fun _ ↦ by positivity) (fun n ↦ pow_le_one₀ (by positivity) (by norm_num))
  let A₃ := diagCLM a3 (fun _ ↦ by positivity) (fun n ↦ pow_le_one₀ (by positivity) (by norm_num))
  let U₁ := weightedDyadicCLM (1 / 8) (by norm_num) (by norm_num)
  let U₂ := weightedDyadicCLM (1 / 12) (by norm_num) (by norm_num)
  have hA2_pos : ∀ n, 0 < a2 n := fun _ ↦ by positivity
  have hA1_nn : 0 ≤ A₁ := isNonneg_diagCLM _ _ _
  have hA2_nn : 0 ≤ A₂ := isNonneg_diagCLM _ _ _
  have h1A1_nn : 0 ≤ 1 - A₁ :=
    one_sub_nonneg_of_opNorm_le_one hA1_nn (norm_diagCLM_le_one _ _ _)
  have h1A2_nn : 0 ≤ 1 - A₂ :=
    one_sub_nonneg_of_opNorm_le_one hA2_nn (norm_diagCLM_le_one _ _ _)
  have hnorm_1A1 : ‖1 - A₁‖ ≤ 1 := by
    refine (ContinuousLinearMap.nonneg_iff_isPositive.mp h1A1_nn).opNorm_le_of_re_inner_le
      zero_le_one fun y ↦ ?_
    have hre1 : RCLike.re ⟪(1 - A₁) y, y⟫_ℂ = ‖y‖ ^ 2 - RCLike.re ⟪A₁ y, y⟫_ℂ := by
      change RCLike.re ⟪y - A₁ y, y⟫_ℂ = ‖y‖ ^ 2 - RCLike.re ⟪A₁ y, y⟫_ℂ
      rw [inner_sub_left, map_sub, inner_self_eq_norm_sq]
    have hA1_pos : 0 ≤ RCLike.re ⟪A₁ y, y⟫_ℂ := by
      simpa [ContinuousLinearMap.reApplyInnerSelf_apply] using
        (ContinuousLinearMap.nonneg_iff_isPositive.mp hA1_nn).2 y
    rw [hre1, one_mul]
    linarith
  have hA1_eq_comp : A₁ = A₂ ∘L A₂ := by
    ext x n
    dsimp only [A₁, A₂]
    simp only [ContinuousLinearMap.comp_apply, diagCLM_apply, a1, a2]
    rw [← mul_assoc]
    congr 1
    rw [← Complex.ofReal_mul, ← mul_pow]
    norm_num
  have hA1_sqrt : A₁.posSqrt = A₂ := by
    dsimp only [A₁, A₂]
    rw [posSqrt_diagCLM]
    ext x n
    simp only [diagCLM_apply, a1, a2]
    congr 2
    rw [show (1 / 625 : ℝ) ^ (n + 1) = ((1 / 25 : ℝ) ^ (n + 1)) ^ 2 by
        rw [← pow_mul, mul_comm (n + 1) 2, pow_mul]; norm_num,
      Real.sqrt_sq (by positivity)]
  have hA2_sqrt : A₂.posSqrt = A₃ := by
    dsimp only [A₂, A₃]
    rw [posSqrt_diagCLM]
    ext x n
    simp only [diagCLM_apply, a2, a3]
    congr 2
    rw [show (1 / 25 : ℝ) ^ (n + 1) = ((1 / 5 : ℝ) ^ (n + 1)) ^ 2 by
        rw [← pow_mul, mul_comm (n + 1) 2, pow_mul]; norm_num,
      Real.sqrt_sq (by positivity)]
  have h1A1_sqrt : (1 - A₁).posSqrt.IsPositive :=
    ContinuousLinearMap.isPositive_posSqrt (1 - A₁)
  have h1A2_eq : 1 - A₂ = diagCLM (fun n ↦ 1 - a2 n)
      (fun n ↦ sub_nonneg.mpr (pow_le_one₀ (by positivity) (by norm_num)))
      (fun n ↦ sub_le_self 1 (by positivity)) := by
    ext x n
    dsimp only [A₂]
    change x n - diagCLM a2 _ _ x n = ((1 - a2 n : ℝ) : ℂ) * x n
    rw [diagCLM_apply]
    push_cast
    ring
  let W_half : H₀ →L[ℂ] H₀ := (1 - A₂).posSqrt
  have hW_half_eq : W_half = diagCLM (fun n ↦ Real.sqrt (1 - a2 n))
      (fun _ ↦ Real.sqrt_nonneg _)
      (fun n ↦ Real.sqrt_le_one.mpr (sub_le_self 1 (by positivity))) := by
    dsimp [W_half]; rw [h1A2_eq, posSqrt_diagCLM]
  have hW_half_surj : Function.Surjective W_half := by
    rw [hW_half_eq]
    refine surjective_diagCLM (c := Real.sqrt (24 / 25)) (Real.sqrt_pos.mpr (by norm_num))
      (fun n ↦ Real.sqrt_le_sqrt ?_)
      (fun n ↦ Real.sqrt_le_one.mpr (sub_le_self 1 (by positivity)))
    have ha2_le : a2 n ≤ 1 / 25 := by
      dsimp [a2]
      calc (1 / 25 : ℝ) ^ (n + 1) ≤ (1 / 25 : ℝ) ^ 1 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 1 / 25 := pow_one _
    linarith
  have hW_half_adj : W_half.adjoint = W_half :=
    (ContinuousLinearMap.isSelfAdjoint_posSqrt (1 - A₂)).adjoint_eq
  have hA2_inj : Function.Injective A₂ := injective_diagCLM a2 hA2_pos _
  have hA2_adj : A₂.adjoint = A₂ :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hA2_nn).isSelfAdjoint.adjoint_eq
  have hU1_dense : Dense (LinearMap.range U₁.toLinearMap : Set H₀) :=
    denseRange_weightedDyadicCLM (1 / 8) (by norm_num) (by norm_num)
  have hU2_dense : Dense (LinearMap.range U₂.toLinearMap : Set H₀) :=
    denseRange_weightedDyadicCLM (1 / 12) (by norm_num) (by norm_num)
  let B_lin : K →ₗ[ℂ] K :=
    { toFun := fun x ↦ WithLp.toLp 2 (A₂ (U₁ x.fst), U₁ x.fst + U₂ x.snd)
      map_add' := fun x y ↦ by
        apply WithLp.ofLp_injective 2
        ext1
        · change A₂ (U₁ (x + y).ofLp.1) = A₂ (U₁ x.fst) + A₂ (U₁ y.fst)
          rw [WithLp.ofLp_add, Prod.fst_add, map_add, map_add]; rfl
        · change U₁ (x + y).ofLp.1 + U₂ (x + y).ofLp.2 =
            (U₁ x.fst + U₂ x.snd) + (U₁ y.fst + U₂ y.snd)
          rw [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, map_add, map_add]
          change U₁ x.fst + U₁ y.fst + (U₂ x.snd + U₂ y.snd) =
            (U₁ x.fst + U₂ x.snd) + (U₁ y.fst + U₂ y.snd)
          abel
      map_smul' := fun a x ↦ by
        apply WithLp.ofLp_injective 2
        ext1
        · change A₂ (U₁ (a • x).ofLp.1) = a • A₂ (U₁ x.fst)
          rw [WithLp.ofLp_smul, Prod.smul_fst, map_smul, map_smul]; rfl
        · change U₁ (a • x).ofLp.1 + U₂ (a • x).ofLp.2 = a • (U₁ x.fst + U₂ x.snd)
          rw [WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, map_smul, map_smul, smul_add]; rfl }
  let B_clm : K →L[ℂ] K := B_lin.mkContinuous 7 fun x ↦ by
    have hnorm_U1 : ‖U₁‖ ≤ 3 := by
      dsimp only [U₁, weightedDyadicCLM]
      exact LinearMap.mkContinuous_norm_le _ (by norm_num) _
    have hnorm_U2 : ‖U₂‖ ≤ 3 := by
      dsimp only [U₂, weightedDyadicCLM]
      exact LinearMap.mkContinuous_norm_le _ (by norm_num) _
    have hnorm_A2 : ‖A₂‖ ≤ 1 := norm_diagCLM_le_one _ _ _
    have hx1 : ‖x.fst‖ ≤ ‖x‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
      nlinarith [sq_nonneg ‖x.snd‖]
    have hx2 : ‖x.snd‖ ≤ ‖x‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
      nlinarith [sq_nonneg ‖x.fst‖]
    have hfst : ‖A₂ (U₁ x.fst)‖ ≤ 3 * ‖x‖ := calc
      ‖A₂ (U₁ x.fst)‖ ≤ ‖A₂‖ * ‖U₁ x.fst‖ := A₂.le_opNorm _
      _ ≤ 1 * (‖U₁‖ * ‖x.fst‖) := by gcongr; exact U₁.le_opNorm _
      _ ≤ 1 * (3 * ‖x‖) := by gcongr
      _ = 3 * ‖x‖ := by ring
    have hsnd : ‖U₁ x.fst + U₂ x.snd‖ ≤ 6 * ‖x‖ := calc
      ‖U₁ x.fst + U₂ x.snd‖ ≤ ‖U₁ x.fst‖ + ‖U₂ x.snd‖ := norm_add_le _ _
      _ ≤ ‖U₁‖ * ‖x.fst‖ + ‖U₂‖ * ‖x.snd‖ := add_le_add (U₁.le_opNorm _) (U₂.le_opNorm _)
      _ ≤ 3 * ‖x‖ + 3 * ‖x‖ := by gcongr
      _ = 6 * ‖x‖ := by ring
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), WithLp.prod_norm_sq_eq_of_L2]
    have h1 : ‖(B_lin x).fst‖ ^ 2 ≤ (3 * ‖x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hfst 2
    have h2 : ‖(B_lin x).snd‖ ^ 2 ≤ (6 * ‖x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hsnd 2
    nlinarith [sq_nonneg ‖x‖]
  have hB_fst : ∀ x : K, (B_clm x).fst = A₂ (U₁ x.fst) := fun x ↦ by
    dsimp only [B_clm]; rw [LinearMap.mkContinuous_apply]; rfl
  have hB_snd : ∀ x : K, (B_clm x).snd = U₁ x.fst + U₂ x.snd := fun x ↦ by
    dsimp only [B_clm]; rw [LinearMap.mkContinuous_apply]; rfl
  have hA2_shift : ∀ w : H₀, A₂ w =
      diagCLM (fun n ↦ (1 / 25 : ℝ) ^ n) (fun _ ↦ by positivity)
        (fun n ↦ pow_le_one₀ (by positivity) (by norm_num)) (((1 / 25 : ℂ)) • w) := fun w ↦ by
    ext n
    dsimp only [A₂, a2]
    rw [diagCLM_apply, diagCLM_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, pow_succ]
    push_cast
    ring
  have hB_inj : Function.Injective B_clm := by
    intro x y hxy
    have hsub : B_clm (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hsnd : U₁ (x - y).fst + U₂ (x - y).snd = 0 := by
      have h := congrArg (fun v : K ↦ v.snd) hsub
      rw [hB_snd] at h
      exact h
    have heq : U₁ (x - y).fst + U₂ (x - y).snd =
        diagCLM (fun n ↦ (1 / 25 : ℝ) ^ n) (fun _ ↦ by positivity)
          (fun n ↦ pow_le_one₀ (by positivity) (by norm_num)) 0 := by
      rw [hsnd, map_zero]
    have hz := range_weightedDyadic_sum_inter_diag25_eq_zero (x - y).fst (x - y).snd 0 heq
    have hxy0 : x - y = 0 := by
      apply WithLp.ofLp_injective 2
      ext1
      · exact hz.1
      · exact hz.2
    exact sub_eq_zero.mp hxy0
  have hB_dense : Dense (LinearMap.range B_clm.toLinearMap : Set K) := by
    rw [dense_iff_closure_eq]
    change ((LinearMap.range B_clm.toLinearMap).topologicalClosure : Set K) = Set.univ
    let M := (LinearMap.range B_clm.toLinearMap).topologicalClosure
    have : CompleteSpace ↥M := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    have : M.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace _
    rw [← Submodule.top_coe (R := ℂ) (M := K), SetLike.coe_set_eq,
      ← Submodule.orthogonal_eq_bot_iff, Submodule.orthogonal_closure, Submodule.eq_bot_iff]
    intro g hg
    have hsnd0 : g.snd = 0 := by
      have hU2_orth : g.snd ∈ (LinearMap.range U₂.toLinearMap)ᗮ := fun w hw ↦ by
        obtain ⟨v, rfl⟩ := hw
        have horth := hg (B_clm (WithLp.toLp 2 (0, v))) ⟨WithLp.toLp 2 (0, v), rfl⟩
        have hB0 : B_clm (WithLp.toLp 2 (0, v)) = WithLp.toLp 2 (0, U₂ v) := by
          apply WithLp.ofLp_injective 2
          ext1
          · change (B_clm (WithLp.toLp 2 (0, v))).fst = 0; simp [hB_fst]
          · change (B_clm (WithLp.toLp 2 (0, v))).snd = U₂ v; simp [hB_snd]
        rw [hB0, WithLp.prod_inner_apply] at horth
        change ⟪(0 : H₀), g.fst⟫_ℂ + ⟪U₂ v, g.snd⟫_ℂ = 0 at horth
        rwa [inner_zero_left, zero_add] at horth
      exact eq_zero_of_mem_orthogonal_dense hU2_dense hU2_orth
    have hfst0 : g.fst = 0 := by
      have hU1_orth : A₂ g.fst ∈ (LinearMap.range U₁.toLinearMap)ᗮ := fun w hw ↦ by
        obtain ⟨u, rfl⟩ := hw
        have horth := hg (B_clm (WithLp.toLp 2 (u, 0))) ⟨WithLp.toLp 2 (u, 0), rfl⟩
        have hB0 : B_clm (WithLp.toLp 2 (u, 0)) = WithLp.toLp 2 (A₂ (U₁ u), U₁ u) := by
          apply WithLp.ofLp_injective 2
          ext1
          · change (B_clm (WithLp.toLp 2 (u, 0))).fst = A₂ (U₁ u); simp [hB_fst]
          · change (B_clm (WithLp.toLp 2 (u, 0))).snd = U₁ u; simp [hB_snd]
        rw [hB0, WithLp.prod_inner_apply] at horth
        change ⟪A₂ (U₁ u), g.fst⟫_ℂ + ⟪U₁ u, g.snd⟫_ℂ = 0 at horth
        rwa [hsnd0, inner_zero_right, add_zero, ← ContinuousLinearMap.adjoint_inner_right,
          hA2_adj] at horth
      exact hA2_inj ((eq_zero_of_mem_orthogonal_dense hU1_dense hU1_orth).trans (map_zero A₂).symm)
    apply WithLp.ofLp_injective 2
    ext1
    · exact hfst0
    · exact hsnd0
  let B_adj : K →L[ℂ] K := B_clm.adjoint
  have hBadj_adj : B_adj.adjoint = B_clm := B_clm.adjoint_adjoint
  have hBadj_inj : Function.Injective B_adj := by
    intro y₁ y₂ hy
    rw [← sub_eq_zero] at hy ⊢
    rw [← map_sub] at hy
    have h0 : y₁ - y₂ ∈ (LinearMap.range B_clm.toLinearMap)ᗮ := fun w hw ↦ by
      obtain ⟨x, rfl⟩ := hw
      change ⟪B_clm x, y₁ - y₂⟫_ℂ = 0
      rw [← ContinuousLinearMap.adjoint_inner_right]
      change ⟪x, B_adj (y₁ - y₂)⟫_ℂ = 0
      rw [hy, inner_zero_right]
    exact eq_zero_of_mem_orthogonal_dense hB_dense h0
  have hBadj_dense : Dense (LinearMap.range B_adj.toLinearMap : Set K) := by
    rw [dense_iff_closure_eq]
    change ((LinearMap.range B_adj.toLinearMap).topologicalClosure : Set K) = Set.univ
    let M := (LinearMap.range B_adj.toLinearMap).topologicalClosure
    have : CompleteSpace ↥M := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    have : M.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace _
    rw [← Submodule.top_coe (R := ℂ) (M := K), SetLike.coe_set_eq,
      ← Submodule.orthogonal_eq_bot_iff, Submodule.orthogonal_closure, Submodule.eq_bot_iff]
    intro y hy
    have hy0 : B_clm y = 0 := by
      refine ext_inner_left ℂ fun x ↦ ?_
      have horth : ⟪B_adj x, y⟫_ℂ = 0 := hy _ ⟨x, rfl⟩
      rw [ContinuousLinearMap.adjoint_inner_left] at horth
      rw [horth, inner_zero_right]
    exact hB_inj (hy0.trans (map_zero B_clm).symm)
  let eB : K ≃ₗ[ℂ] LinearMap.range B_adj.toLinearMap :=
    LinearEquiv.ofInjective B_adj.toLinearMap hBadj_inj
  let Q : K →ₗ.[ℂ] K :=
    { domain := LinearMap.range B_adj.toLinearMap
      toFun := eB.symm.toLinearMap }
  have hQ_dense : Dense (Q.domain : Set K) := hBadj_dense
  have hQ_mem : ∀ p : K × K, p ∈ Q.graph ↔ B_adj p.2 = p.1 := fun p ↦ by
    rw [LinearPMap.mem_graph_iff]
    constructor
    · rintro ⟨x, hx1, hx2⟩
      have h_eq := congrArg (fun v : LinearMap.range B_adj.toLinearMap ↦ (v : K))
        (eB.apply_symm_apply x)
      have hx_eq : eB.symm x = p.2 := hx2
      dsimp only [eB, LinearEquiv.ofInjective_apply] at h_eq
      rw [hx_eq, hx1] at h_eq
      exact h_eq
    · intro hEq
      have hp1 : p.1 ∈ Q.domain := ⟨p.2, hEq⟩
      refine ⟨⟨p.1, hp1⟩, rfl, ?_⟩
      change eB.symm ⟨p.1, hp1⟩ = p.2
      apply eB.injective
      ext1
      exact (congrArg Subtype.val (eB.apply_symm_apply ⟨p.1, hp1⟩)).trans hEq.symm
  have hQ_closed : Q.IsClosed := by
    rw [LinearPMap.IsClosed]
    have hset : (Q.graph : Set (K × K)) = {p : K × K | B_adj p.2 = p.1} := by
      ext p; exact hQ_mem p
    rw [hset]
    exact isClosed_eq (B_adj.continuous.comp continuous_snd) continuous_fst
  have hQ_comp_pair : ∀ R : K →L[ℂ] K,
      Q.graph.lmCompRel R.toLinearMap =
        Submodule.ofOperatorPair B_adj.toLinearMap R.toLinearMap := fun R ↦ by
    ext p
    rw [Submodule.mem_lmCompRel, Submodule.mem_ofOperatorPair]
    constructor
    · rintro ⟨y, hy, hyR⟩
      exact ⟨y, (hQ_mem (p.1, y)).mp hy, hyR⟩
    · rintro ⟨y, hy1, hy2⟩
      exact ⟨y, (hQ_mem (p.1, y)).mpr hy1, hy2⟩
  let C : K →L[ℂ] K := blockDiagCLM (1 - A₁) A₂
  have hC0 : 0 ≤ C := isNonneg_blockDiagCLM h1A1_nn hA2_nn
  have hC1 : ‖C‖ ≤ 1 := norm_blockDiagCLM_le_one hnorm_1A1 (norm_diagCLM_le_one _ _ _)
  have h1C_eq : 1 - C = blockDiagCLM A₁ (1 - A₂) := by
    apply ContinuousLinearMap.ext
    intro x
    apply WithLp.ofLp_injective 2
    ext1
    · change ((1 - C) x).fst = (blockDiagCLM A₁ (1 - A₂) x).fst
      rw [blockDiagCLM_apply_fst]
      change x.fst - (C x).fst = A₁ x.fst
      dsimp only [C]; rw [blockDiagCLM_apply_fst]; simp
    · change ((1 - C) x).snd = (blockDiagCLM A₁ (1 - A₂) x).snd
      rw [blockDiagCLM_apply_snd]
      change x.snd - (C x).snd = (1 - A₂) x.snd
      dsimp only [C]; rw [blockDiagCLM_apply_snd]; simp
  have h1C_sqrt : (1 - C).posSqrt = blockDiagCLM A₂ W_half := by
    rw [h1C_eq, posSqrt_blockDiagCLM hA1_nn h1A2_nn, hA1_sqrt]
  have hC_sqrt : C.posSqrt = blockDiagCLM (1 - A₁).posSqrt A₃ := by
    dsimp [C]
    rw [posSqrt_blockDiagCLM h1A1_nn hA2_nn, hA2_sqrt]
  refine ⟨K, inferInstance, inferInstance, inferInstance, Q, C, hQ_dense, hQ_closed,
    hC0, hC1, ?_, ?_, ?_, ?_⟩
  · rw [hQ_comp_pair, Submodule.isRelClosable_ofOperatorPair_iff_dense_relDom_adjoint,
      hBadj_adj, dense_iff_closure_eq]
    let S := {k : K | (1 - C).posSqrt.adjoint k ∈ LinearMap.range B_clm.toLinearMap}
    have hcl_sub : closure S = Set.univ := by
      rw [← Submodule.top_coe (R := ℂ) (M := K)]
      let M : Submodule ℂ K :=
        { carrier := S
          zero_mem' := ⟨0, by simp⟩
          add_mem' := fun {a b} ha hb ↦ by
            change (1 - C).posSqrt.adjoint (a + b) ∈ LinearMap.range B_clm.toLinearMap
            rw [map_add]
            exact add_mem ha hb
          smul_mem' := fun c {a} ha ↦ by
            change (1 - C).posSqrt.adjoint (c • a) ∈ LinearMap.range B_clm.toLinearMap
            rw [map_smul]
            exact Submodule.smul_mem _ c ha }
      have : CompleteSpace ↥M.topologicalClosure :=
        (Submodule.isClosed_topologicalClosure M).completeSpace_coe
      have : M.topologicalClosure.HasOrthogonalProjection :=
        Submodule.HasOrthogonalProjection.ofCompleteSpace _
      change (M.topologicalClosure : Set K) = (⊤ : Submodule ℂ K)
      rw [SetLike.coe_set_eq, ← Submodule.orthogonal_eq_bot_iff, Submodule.orthogonal_closure,
        Submodule.eq_bot_iff]
      intro g hg
      have hmem : ∀ x₁ x₂ w : H₀, W_half w = U₁ x₁ + U₂ x₂ →
          WithLp.toLp 2 (U₁ x₁, w) ∈ M := fun x₁ x₂ w hw ↦ by
        change (1 - C).posSqrt.adjoint (WithLp.toLp 2 (U₁ x₁, w)) ∈
          LinearMap.range B_clm.toLinearMap
        rw [ContinuousLinearMap.adjoint_posSqrt, h1C_sqrt]
        refine ⟨WithLp.toLp 2 (x₁, x₂), ?_⟩
        apply WithLp.ofLp_injective 2
        ext1
        · change (B_clm (WithLp.toLp 2 (x₁, x₂))).fst =
            (blockDiagCLM A₂ W_half (WithLp.toLp 2 (U₁ x₁, w))).fst
          rw [hB_fst, blockDiagCLM_apply_fst]; rfl
        · change (B_clm (WithLp.toLp 2 (x₁, x₂))).snd =
            (blockDiagCLM A₂ W_half (WithLp.toLp 2 (U₁ x₁, w))).snd
          rw [hB_snd, blockDiagCLM_apply_snd]; exact hw.symm
      have hsnd0 : g.snd = 0 := by
        obtain ⟨h, hh⟩ := hW_half_surj g.snd
        have hU2_orth : h ∈ (LinearMap.range U₂.toLinearMap)ᗮ := fun v hv ↦ by
          obtain ⟨x₂, rfl⟩ := hv
          obtain ⟨w, hw⟩ := hW_half_surj (U₂ x₂)
          have hmw : WithLp.toLp 2 (0, w) ∈ M := by
            simpa [map_zero] using hmem 0 x₂ w (by simpa using hw)
          have horth := hg _ hmw
          rw [WithLp.prod_inner_apply] at horth
          change ⟪(0 : H₀), g.fst⟫_ℂ + ⟪w, g.snd⟫_ℂ = 0 at horth
          rwa [inner_zero_left, zero_add, ← hh, ← ContinuousLinearMap.adjoint_inner_left,
            hW_half_adj, hw] at horth
        have h0 := eq_zero_of_mem_orthogonal_dense hU2_dense hU2_orth
        rw [← hh, h0, map_zero]
      have hfst0 : g.fst = 0 := by
        have hU1_orth : g.fst ∈ (LinearMap.range U₁.toLinearMap)ᗮ := fun v hv ↦ by
          obtain ⟨x₁, rfl⟩ := hv
          obtain ⟨w, hw⟩ := hW_half_surj (U₁ x₁)
          have hmw : WithLp.toLp 2 (U₁ x₁, w) ∈ M := hmem x₁ 0 w (by simpa using hw)
          have horth := hg _ hmw
          rw [WithLp.prod_inner_apply] at horth
          change ⟪U₁ x₁, g.fst⟫_ℂ + ⟪w, g.snd⟫_ℂ = 0 at horth
          rwa [hsnd0, inner_zero_right, add_zero] at horth
        exact eq_zero_of_mem_orthogonal_dense hU1_dense hU1_orth
      apply WithLp.ofLp_injective 2
      ext1 <;> [exact hfst0; exact hsnd0]
    exact hcl_sub
  · rw [hQ_comp_pair, Submodule.isRelClosable_ofOperatorPair_iff_dense_relDom_adjoint,
      hBadj_adj]
    intro hd
    have h1C_adj : (1 - C).adjoint = 1 - C :=
      (ContinuousLinearMap.nonneg_iff_isPositive.mp
        (one_sub_nonneg_of_opNorm_le_one hC0 hC1)).isSelfAdjoint.adjoint_eq
    let e₀ : H₀ := lp.single 2 0 1
    let p₀ : K := WithLp.toLp 2 (e₀, 0)
    have horth : ∀ k ∈ ({k : K | (1 - C).adjoint k ∈ LinearMap.range B_clm.toLinearMap} : Set K),
        ⟪k, p₀⟫_ℂ = 0 := fun k hk ↦ by
      rcases hk with ⟨x, hx⟩
      rw [h1C_adj] at hx
      have hfst : A₁ k.fst = A₂ (U₁ x.fst) := by
        have h := congrArg (fun v : K ↦ v.fst) hx.symm
        change ((1 - C) k).fst = (B_clm x).fst at h
        rw [h1C_eq, blockDiagCLM_apply_fst, hB_fst] at h
        exact h
      rw [hA1_eq_comp] at hfst
      have hA2k : A₂ k.fst = U₁ x.fst := hA2_inj hfst
      have heq : U₁ x.fst + U₂ 0 =
          diagCLM (fun n ↦ (1 / 25 : ℝ) ^ n) (fun _ ↦ by positivity)
            (fun n ↦ pow_le_one₀ (by positivity) (by norm_num)) ((1 / 25 : ℂ) • k.fst) := by
        rw [map_zero, add_zero, ← hA2k, hA2_shift]
      have hx0 := (range_weightedDyadic_sum_inter_diag25_eq_zero x.fst 0 _ heq).1
      have hk0 : k.fst = 0 := hA2_inj (by rw [hA2k, hx0, map_zero, map_zero])
      rw [WithLp.prod_inner_apply]
      change ⟪k.fst, e₀⟫_ℂ + ⟪k.snd, 0⟫_ℂ = 0
      rw [hk0, inner_zero_left, inner_zero_right, add_zero]
    have hp0_zero : ⟪p₀, p₀⟫_ℂ = 0 := by
      have hp_cl : p₀ ∈ closure
          ({k : K | (1 - C).adjoint k ∈ LinearMap.range B_clm.toLinearMap} : Set K) := hd p₀
      obtain ⟨seq, hseq, hlim⟩ := mem_closure_iff_seq_limit.mp hp_cl
      have hzero : (fun n ↦ ⟪seq n, p₀⟫_ℂ) = fun _ ↦ 0 := funext fun n ↦ horth (seq n) (hseq n)
      have hlim' : Tendsto (fun n ↦ ⟪seq n, p₀⟫_ℂ) atTop (𝓝 ⟪p₀, p₀⟫_ℂ) :=
        (continuous_id.inner continuous_const).continuousAt.tendsto.comp hlim
      rw [hzero] at hlim'
      exact tendsto_nhds_unique hlim' tendsto_const_nhds
    have hp0_ne : p₀ ≠ 0 := by
      intro h0
      have hcoord := congrArg (fun v : K ↦ v.fst 0) h0
      change e₀ 0 = 0 at hcoord
      simp [e₀, lp.single_apply] at hcoord
    exact hp0_ne (inner_self_eq_zero.mp hp0_zero)
  · rw [hQ_comp_pair, Submodule.isRelSingular_ofOperatorPair_iff, hBadj_adj,
      (ContinuousLinearMap.nonneg_iff_isPositive.mp hC0).isSelfAdjoint.adjoint_eq,
      Submodule.eq_bot_iff]
    rintro p ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
    have hsnd : U₁ x.fst + U₂ x.snd = A₂ y.snd := by
      have h := congrArg (fun v : K ↦ v.snd) hy.symm
      change (B_clm x).snd = (C y).snd at h
      dsimp only [C] at h
      rw [hB_snd, blockDiagCLM_apply_snd] at h
      exact h
    have heq : U₁ x.fst + U₂ x.snd =
        diagCLM (fun n ↦ (1 / 25 : ℝ) ^ n) (fun _ ↦ by positivity)
          (fun n ↦ pow_le_one₀ (by positivity) (by norm_num)) ((1 / 25 : ℂ) • y.snd) := by
      rw [hsnd, hA2_shift]
    have hxy := range_weightedDyadic_sum_inter_diag25_eq_zero x.fst x.snd _ heq
    have hx0 : x = 0 := by
      apply WithLp.ofLp_injective 2
      ext1 <;> [exact hxy.1; exact hxy.2]
    rw [hx0, map_zero]
  · rw [hQ_comp_pair, Submodule.isRelSingular_ofOperatorPair_iff, hBadj_adj,
      ContinuousLinearMap.adjoint_posSqrt]
    intro hbot
    let e₀ : H₀ := lp.single 2 0 1
    let z_fn : ℕ → ℂ := fun n ↦ (5 : ℂ) ^ (n + 1) * U₂ e₀ n
    have hz_bd : ∀ n : ℕ, ‖z_fn n‖ ≤ 5 * (5 / 12 : ℝ) ^ n := fun n ↦ by
      rcases n with _ | m
      · have he0 : U₂ e₀ 0 = 1 := by
          rw [weightedDyadicCLM_apply_zero]; simp [e₀, lp.single_apply]
        simp [z_fn, he0]
      · have hm1 : e₀ (m + 1) = 0 := by simp [e₀, lp.single_apply]
        have hed : ‖e₀ (dyadicExp (m + 1))‖ ≤ 1 := by
          calc ‖e₀ (dyadicExp (m + 1))‖ ≤ ‖e₀‖ := lp.norm_apply_le_norm (by norm_num) e₀ _
            _ = 1 := by simp [e₀, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
        have hU2m : ‖U₂ e₀ (m + 1)‖ ≤ (1 / 12 : ℝ) ^ (m + 5) := by
          rw [weightedDyadicCLM_apply_succ, hm1, mul_zero, zero_add, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]
          exact mul_le_of_le_one_right (by positivity) hed
        have h5 : ‖(5 : ℂ) ^ (m + 1 + 1)‖ = (5 : ℝ) ^ (m + 2) := by
          rw [norm_pow, Complex.norm_ofNat]
        have hpow_eq : (5 : ℝ) ^ (m + 2) * (1 / 12 : ℝ) ^ (m + 5) =
            (1 / 12 ^ 4 : ℝ) * (5 * (5 / 12 : ℝ) ^ (m + 1)) := by
          have hm : (5 : ℝ) ^ (m + 1) * (1 / 12 : ℝ) ^ (m + 1) = (5 / 12 : ℝ) ^ (m + 1) := by
            rw [← mul_pow]; norm_num
          conv_lhs =>
            rw [show m + 2 = (m + 1) + 1 by omega, show m + 5 = (m + 1) + 4 by omega,
              pow_succ, pow_add]
          linear_combination (5 * (1 / 12 : ℝ) ^ 4) * hm
        calc ‖z_fn (m + 1)‖ = ‖(5 : ℂ) ^ (m + 1 + 1)‖ * ‖U₂ e₀ (m + 1)‖ := norm_mul _ _
          _ ≤ (5 : ℝ) ^ (m + 2) * (1 / 12 : ℝ) ^ (m + 5) := by rw [h5]; gcongr
          _ = (1 / 12 ^ 4 : ℝ) * (5 * (5 / 12 : ℝ) ^ (m + 1)) := hpow_eq
          _ ≤ 1 * (5 * (5 / 12 : ℝ) ^ (m + 1)) := by gcongr; norm_num
          _ = 5 * (5 / 12 : ℝ) ^ (m + 1) := one_mul _
    have hz_mem : Memℓp z_fn 2 := by
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
      have hgeom : Summable (fun n : ℕ ↦ (25 : ℝ) * (25 / 144 : ℝ) ^ n) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      refine hgeom.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
      simp only [ENNReal.toReal_ofNat, Real.rpow_two]
      have hpow2 : (5 * (5 / 12 : ℝ) ^ n) ^ 2 = 25 * (25 / 144 : ℝ) ^ n := by
        rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul]; norm_num
      exact (pow_le_pow_left₀ (norm_nonneg _) (hz_bd n) 2).trans_eq hpow2
    let z : H₀ := ⟨z_fn, hz_mem⟩
    have hA3z : A₃ z = U₂ e₀ := by
      ext n
      dsimp only [A₃]
      simp only [diagCLM_apply, a3, z, z_fn]
      push_cast
      rw [← mul_assoc, ← mul_pow]
      norm_num
    let p : K := WithLp.toLp 2 (0, U₂ e₀)
    have hp_B : p ∈ LinearMap.range B_clm.toLinearMap := by
      refine ⟨WithLp.toLp 2 (0, e₀), ?_⟩
      apply WithLp.ofLp_injective 2
      ext1
      · change (B_clm (WithLp.toLp 2 (0, e₀))).fst = p.fst; simp [p, hB_fst]
      · change (B_clm (WithLp.toLp 2 (0, e₀))).snd = p.snd; simp [p, hB_snd]
    have hp_C : p ∈ LinearMap.range C.posSqrt.toLinearMap := by
      refine ⟨WithLp.toLp 2 (0, z), ?_⟩
      apply WithLp.ofLp_injective 2
      ext1
      · change (C.posSqrt (WithLp.toLp 2 (0, z))).fst = p.fst
        rw [hC_sqrt, blockDiagCLM_apply_fst]; simp [p]
      · change (C.posSqrt (WithLp.toLp 2 (0, z))).snd = p.snd
        rw [hC_sqrt, blockDiagCLM_apply_snd]; exact hA3z
    have hp0 : p = 0 := by
      have hmem : p ∈ LinearMap.range B_clm.toLinearMap ⊓ LinearMap.range C.posSqrt.toLinearMap :=
        ⟨hp_B, hp_C⟩
      rw [hbot] at hmem
      exact hmem
    have hcoord := congrArg (fun v : K ↦ v.snd 0) hp0
    have he0 : U₂ e₀ 0 = 1 := by
      rw [weightedDyadicCLM_apply_zero]; simp [e₀, lp.single_apply]
    change U₂ e₀ 0 = 0 at hcoord
    rw [he0] at hcoord
    exact one_ne_zero hcoord

end ContractionCounterexample

end Papers.arxiv_2401_00584
