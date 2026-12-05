module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lénaïc Chizat, "Annealed Sinkhorn for
   Optimal Transport: convergence, regularization path and debiasing", arXiv:2408.11620 (v1),
   https://arxiv.org/abs/2408.11620v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_11620.Defs
import Papers.arxiv_2408_11620.KLDivergence
import Papers.arxiv_2408_11620.OnlineMirrorDescent
import Papers.arxiv_2408_11620.EntropicOT
import Mathlib.Tactic

/-!
# Symmetric Annealed Sinkhorn

Formalization of Section 5 of Chizat (2024): Symmetric Annealed Sinkhorn online mirror descent with
step-size `1/2`, convergence characterization, and symmetric regularization path.

## Main declarations

* `symmetricAnnealedSinkhornFactors_pos`, `symAnnealedSinkhorn_normalized_inMatSimplex`,
  `symAnnealedSinkhorn_omd_identity`, `symAnnealedSinkhorn_omd_single_step`,
  `symAnnealedSinkhorn_omd_step_le`, `symAnnealedSinkhorn_omd_le_pos`,
  `symAnnealedSinkhorn_converges_ot`, `symAnnealedSinkhorn_converges_iff_universal`: OMD
  interpretation and convergence of Symmetric Annealed Sinkhorn (`alg:symmetric-annealed-sinkhorn`).
* `symRegPathObj_exists_unique_min`: existence and uniqueness for the symmetric regularization path
  (`eq:Fprox-sym`).

## Source correspondence

* `main.tex`: Section 5 (`alg:symmetric-annealed-sinkhorn`,
  `eq:Fprox-sym`, lines 622-662).
* Source note (`main.tex:631`): the second gradient term in the display repeats
  `log((π_t 1) ⊘ p)` in place of `log((π_tᵀ 1) ⊘ q)`, and the OMD recursion applies to the
  unnormalized iterate `diag(a_t) exp(-β_t c) diag(b_t)` prior to simplex normalization.
-/

public section

open Filter Topology
open scoped BigOperators

namespace Papers.arxiv_2408_11620

/-! ### Private utility lemmas -/

private lemma refPlan_pos {m n : ℕ} [NeZero m] [NeZero n] (i : Fin m) (j : Fin n) :
    0 < refPlan m n i j := by
  rw [refPlan_apply]
  exact inv_pos.mpr (mul_pos (Nat.cast_pos.mpr (NeZero.pos m)) (Nat.cast_pos.mpr (NeZero.pos n)))

private lemma gibbsKernel_pos' {m n : ℕ} (β : ℝ) (c : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) : 0 < gibbsKernel β c i j := by
  rw [gibbsKernel_apply]; exact Real.exp_pos _

private lemma sum_gibbs_row_pos' {m n : ℕ} [NeZero n] (β : ℝ) (c : Matrix (Fin m) (Fin n) ℝ)
    {b : Fin n → ℝ} (hb : ∀ j, 0 < b j) (i : Fin m) : 0 < ∑ j, gibbsKernel β c i j * b j :=
  Finset.sum_pos (fun j _ ↦ mul_pos (gibbsKernel_pos' β c i j) (hb j)) Finset.univ_nonempty

private lemma sum_gibbs_col_pos' {m n : ℕ} [NeZero m] (β : ℝ) (c : Matrix (Fin m) (Fin n) ℝ)
    {a : Fin m → ℝ} (ha : ∀ i, 0 < a i) (j : Fin n) : 0 < ∑ i, gibbsKernel β c i j * a i :=
  Finset.sum_pos (fun i _ ↦ mul_pos (gibbsKernel_pos' β c i j) (ha i)) Finset.univ_nonempty


private lemma sum_Icc_scheduleDiff' (β : ℕ → ℝ) (t : ℕ) :
    ∑ k ∈ Finset.Icc 1 t, scheduleDiff β k = β t - β 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) from by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), ih, scheduleDiff_succ]; ring

private lemma tendsto_cesaro_of_nonneg_tendsto_zero {a : ℕ → ℝ} (ha : ∀ k ≥ 1, 0 ≤ a k)
    (hlim : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun t : ℕ ↦ (∑ k ∈ Finset.Icc 1 t, a k) / (t : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (ε / 2) (half_pos hε)
  let S : ℝ := ∑ k ∈ Finset.Icc 1 N, a k
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * S / ε)
  refine ⟨max (max N 1) M, fun t ht ↦ ?_⟩
  have htN : N ≤ t := le_trans (le_trans (le_max_left N 1) (le_max_left _ M)) ht
  have ht1 : 1 ≤ t := le_trans (le_trans (le_max_right N 1) (le_max_left _ M)) ht
  have htM : M ≤ t := le_trans (le_max_right _ M) ht
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht1
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 t, a k :=
    Finset.sum_nonneg fun k hk ↦ ha k (Finset.mem_Icc.mp hk).1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hsum_nn ht_pos.le)]
  have hsplit : Finset.Icc 1 t = Finset.Icc 1 N ∪ Finset.Icc (N + 1) t := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 N) (Finset.Icc (N + 1) t) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2; simp only [Finset.mem_Icc] at hk1 hk2; omega
  have htail : ∑ k ∈ Finset.Icc (N + 1) t, a k ≤ (t : ℝ) * (ε / 2) := by
    calc ∑ k ∈ Finset.Icc (N + 1) t, a k
        ≤ ∑ _k ∈ Finset.Icc (N + 1) t, (ε / 2) := Finset.sum_le_sum fun k hk ↦ by
          have hk1 := (Finset.mem_Icc.mp hk).1
          have hd := hN k (by omega)
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha k (by omega))] at hd; exact hd.le
      _ = ((Finset.Icc (N + 1) t).card : ℝ) * (ε / 2) := by simp [nsmul_eq_mul]
      _ ≤ (t : ℝ) * (ε / 2) := by
          gcongr; rw [Nat.card_Icc, Nat.add_sub_add_right]; exact Nat.cast_le.mpr (Nat.sub_le t N)
  have hS_lt : S / (t : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ ht_pos]
    linarith [(div_lt_iff₀ hε).mp (lt_of_lt_of_le hM (Nat.cast_le.mpr htM))]
  rw [hsplit, Finset.sum_union hdisj, add_div]
  linarith [(div_le_iff₀ ht_pos).mpr (by linarith : ∑ k ∈ Finset.Icc (N + 1) t, a k ≤ ε / 2 * t)]

private lemma tendsto_inv_mul_scheduleDiff_sum {β : ℕ → ℝ} (hβ : IsConcaveSchedule β)
    (hα_zero : Tendsto (scheduleDiff β) atTop (𝓝 0)) :
    Tendsto (fun t : ℕ ↦ (β t - β 0) / (t : ℝ)) atTop (𝓝 0) := by
  have hnn : ∀ k ≥ 1, 0 ≤ scheduleDiff β k := fun k _ ↦ by
    rw [scheduleDiff_def]
    exact sub_nonneg.mpr (((isConcaveSchedule_def β).mp hβ).2.1 (Nat.sub_le k 1))
  simpa only [sum_Icc_scheduleDiff'] using tendsto_cesaro_of_nonneg_tendsto_zero hnn hα_zero

private noncomputable def sKL (x r : ℝ) : ℝ := x * Real.log (x / r) - x + r

private lemma sKL_nonneg {x r : ℝ} (hx : 0 ≤ x) (hr : 0 < r) : 0 ≤ sKL x r := by
  simpa [klVec_def, sKL] using
    klVec_nonneg (a := fun _ : Fin 1 ↦ x) (b := fun _ : Fin 1 ↦ r) (fun _ ↦ hx) (fun _ ↦ hr)

private lemma sq_sub_sqrt_le_sKL {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    (Real.sqrt x - Real.sqrt y) ^ 2 ≤ sKL x y := by
  unfold sKL
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp [Real.sq_sqrt hy.le]
  · have hlog : Real.log (Real.sqrt (y / x)) ≤ Real.sqrt (y / x) - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (div_pos hy hx_pos))
    have hlog2 : Real.log (y / x) = 2 * Real.log (Real.sqrt (y / x)) := by
      have hsq : Real.sqrt (y / x) ^ 2 = y / x := Real.sq_sqrt (div_pos hy hx_pos).le
      rw [← hsq, Real.log_pow]; norm_num
    have hneg : Real.log (y / x) = -Real.log (x / y) := by rw [← Real.log_inv, inv_div]
    have hmul : x * (-Real.log (x / y)) ≤ x * (2 * (Real.sqrt (y / x) - 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) hx_pos.le
    have hsq : x * Real.sqrt (y / x) = Real.sqrt x * Real.sqrt y := by
      rw [Real.sqrt_div hy.le, mul_div_assoc', div_eq_iff (Real.sqrt_pos.mpr hx_pos).ne']
      linear_combination Real.sqrt y * (Real.mul_self_sqrt hx_pos.le).symm
    have hsqx := Real.sq_sqrt hx_pos.le; have hsqy := Real.sq_sqrt hy.le
    nlinarith

private lemma tendsto_of_klVec_tendsto_zero {d : ℕ} {a : ℕ → Fin d → ℝ} {p : Fin d → ℝ}
    (ha : ∀ t i, 0 ≤ a t i) (hp : ∀ i, 0 < p i)
    (hkl : Tendsto (fun t ↦ klVec (a t) p) atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 p) := by
  rw [tendsto_pi_nhds]; intro i
  have hsq : Tendsto (fun t ↦ (Real.sqrt (a t i) - Real.sqrt (p i)) ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hkl (fun _ ↦ sq_nonneg _)
      (fun t ↦ (sq_sub_sqrt_le_sKL (ha t i) (hp i)).trans ((klVec_def _ _).symm ▸
        Finset.single_le_sum (f := fun k ↦ sKL (a t k) (p k))
          (fun k _ ↦ sKL_nonneg (ha t k) (hp k)) (Finset.mem_univ i)))
  have habs : Tendsto (fun t ↦ |Real.sqrt (a t i) - Real.sqrt (p i)|) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsq
  have hrt : Tendsto (fun t ↦ Real.sqrt (a t i)) atTop (𝓝 (Real.sqrt (p i))) := by
    have hsub : Tendsto (fun t ↦ Real.sqrt (a t i) - Real.sqrt (p i)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using habs)
    simpa only [sub_add_cancel, zero_add] using hsub.add (tendsto_const_nhds (x := Real.sqrt (p i)))
  simpa only [Real.sq_sqrt (ha _ i), Real.sq_sqrt (hp i).le] using hrt.pow 2


/-! ### Section 5: Symmetric Annealed Sinkhorn (`alg:symmetric-annealed-sinkhorn`,
  `eq:Fprox-sym`) -/

/-- Strict positivity of Symmetric Annealed Sinkhorn scaling factors
(`alg:symmetric-annealed-sinkhorn`, `main.tex:645-660`). -/
theorem symmetricAnnealedSinkhornFactors_pos {m n : ℕ} [NeZero m] [NeZero n] (debiased : Bool)
    (c : Matrix (Fin m) (Fin n) ℝ) {p : Fin m → ℝ} {q : Fin n → ℝ} (β : ℕ → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j) (t : ℕ) :
    (∀ i, 0 < (symmetricAnnealedSinkhornFactors debiased c p q β t).a i) ∧
      (∀ j, 0 < (symmetricAnnealedSinkhornFactors debiased c p q β t).b j) := by
  induction t with
  | zero => simp [symmetricAnnealedSinkhornFactors_zero, zero_lt_one]
  | succ t ih =>
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [symmetricAnnealedSinkhornFactors_succ_a]
      exact mul_pos (Real.rpow_pos_of_pos (ih.1 i) _)
        (Real.rpow_pos_of_pos (div_pos (hp i) (sum_gibbs_row_pos' _ _ ih.2 i)) _)
    · rw [symmetricAnnealedSinkhornFactors_succ_b]
      exact mul_pos (Real.rpow_pos_of_pos (ih.2 j) _)
        (Real.rpow_pos_of_pos (div_pos (hq j) (sum_gibbs_col_pos' _ _ ih.1 j)) _)

/-- Strict positivity and simplex membership of the normalized Symmetric Annealed Sinkhorn
iterate `normalize(diag(a_t) exp(-β_t c) diag(b_t))`. -/
theorem symAnnealedSinkhorn_normalized_inMatSimplex {m n : ℕ} [NeZero m] [NeZero n]
    (debiased : Bool) (c : Matrix (Fin m) (Fin n) ℝ) {p : Fin m → ℝ} {q : Fin n → ℝ}
    (β : ℕ → ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j) (t : ℕ) :
    let f := symmetricAnnealedSinkhornFactors debiased c p q β t
    let raw := diagScale f.a (gibbsKernel (β t) c) f.b
    let π : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦ raw i j / l1NormMat raw
    (∀ i j, 0 < raw i j) ∧ (∀ i j, 0 < π i j) ∧ InMatSimplex π := by
  intro f raw π
  have hf := symmetricAnnealedSinkhornFactors_pos debiased c β hp hq t
  have hraw : ∀ i j, 0 < raw i j := fun i j ↦ by
    dsimp only [raw]; rw [diagScale_apply]
    exact mul_pos (mul_pos (hf.1 i) (gibbsKernel_pos' _ _ _ _)) (hf.2 j)
  have hl1_eq : l1NormMat raw = ∑ i, ∑ j, raw i j := by
    rw [l1NormMat_def]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      abs_of_pos (hraw i j)
  have hl1_pos : 0 < l1NormMat raw := by
    rw [hl1_eq]
    exact Finset.sum_pos (fun i _ ↦ Finset.sum_pos (fun j _ ↦ hraw i j) Finset.univ_nonempty)
      Finset.univ_nonempty
  have hπ_pos : ∀ i j, 0 < π i j := fun i j ↦ div_pos (hraw i j) hl1_pos
  refine ⟨hraw, hπ_pos, (inMatSimplex_def π).mpr ⟨fun i j ↦ (hπ_pos i j).le, ?_⟩⟩
  simp_rw [π, Matrix.of_apply, ← Finset.sum_div, ← hl1_eq]
  exact div_self hl1_pos.ne'

/-- Online mirror descent step-size `1/2` optimality identity for non-debiased Symmetric Annealed
Sinkhorn (`main.tex:625-634`): the unnormalized iterate `raw_t = diag(a_t) exp(-β_t c) diag(b_t)`
minimizes `2 α_t ⟨c, π⟩ + ⟨log(r_{t-1} ⊘ p) 1ᵀ + 1 log(c_{t-1} ⊘ q)ᵀ, π⟩ + 2 KL(π | raw_{t-1})`
over all `π ≥ 0`. -/
theorem symAnnealedSinkhorn_omd_identity {m n : ℕ} [NeZero m] [NeZero n]
    {c : Matrix (Fin m) (Fin n) ℝ} {p : Fin m → ℝ} {q : Fin n → ℝ} (β : ℕ → ℝ)
    (hp : InOpenSimplex p) (hq : InOpenSimplex q) {t : ℕ} (ht : 1 ≤ t)
    {π : Matrix (Fin m) (Fin n) ℝ} :
    let fPrev := symmetricAnnealedSinkhornFactors false c p q β (t - 1)
    let fCurr := symmetricAnnealedSinkhornFactors false c p q β t
    let rawPrev := diagScale fPrev.a (gibbsKernel (β (t - 1)) c) fPrev.b
    let rawCurr := diagScale fCurr.a (gibbsKernel (β t) c) fCurr.b
    (2 * scheduleDiff β t * matInner c rawCurr +
        ∑ i, ∑ j, rawCurr i j *
          (Real.log (rowMarginals rawPrev i / p i) + Real.log (colMarginals rawPrev j / q j)) +
        2 * klMat rawCurr rawPrev) + 2 * klMat π rawCurr =
      2 * scheduleDiff β t * matInner c π +
        ∑ i, ∑ j, π i j *
          (Real.log (rowMarginals rawPrev i / p i) + Real.log (colMarginals rawPrev j / q j)) +
        2 * klMat π rawPrev := by
  cases t with
  | zero => omega
  | succ s =>
    simp only [Nat.add_sub_cancel]
    let fPrev := symmetricAnnealedSinkhornFactors false c p q β s
    let fCurr := symmetricAnnealedSinkhornFactors false c p q β (s + 1)
    let rawPrev := diagScale fPrev.a (gibbsKernel (β s) c) fPrev.b
    let rawCurr := diagScale fCurr.a (gibbsKernel (β (s + 1)) c) fCurr.b
    have hp' := ((inOpenSimplex_def p).mp hp).1; have hq' := ((inOpenSimplex_def q).mp hq).1
    have hfPrev := symmetricAnnealedSinkhornFactors_pos false c β hp' hq' s
    have hfCurr := symmetricAnnealedSinkhornFactors_pos false c β hp' hq' (s + 1)
    have hrawPrev_pos : ∀ i j, 0 < rawPrev i j := fun i j ↦ by
      dsimp only [rawPrev, fPrev]; rw [diagScale_apply]
      exact mul_pos (mul_pos (hfPrev.1 i) (gibbsKernel_pos' _ _ _ _)) (hfPrev.2 j)
    have hrawCurr_pos : ∀ i j, 0 < rawCurr i j := fun i j ↦ by
      dsimp only [rawCurr, fCurr]; rw [diagScale_apply]
      exact mul_pos (mul_pos (hfCurr.1 i) (gibbsKernel_pos' _ _ _ _)) (hfCurr.2 j)
    have hlog_a : ∀ i, 2 * Real.log (fCurr.a i / fPrev.a i) =
        -Real.log (rowMarginals rawPrev i / p i) := fun i ↦ by
      have hSi := sum_gibbs_row_pos' (β s) c hfPrev.2 i
      have hrow : rowMarginals rawPrev i =
        fPrev.a i * ∑ j, gibbsKernel (β s) c i j * fPrev.b j := by
        rw [rowMarginals_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
          dsimp only [rawPrev, fPrev]; rw [diagScale_apply]; ring
      have ha_eq : fCurr.a i = fPrev.a i ^ ((1 : ℝ) / 2) *
          (p i / ∑ j, gibbsKernel (β s) c i j * fPrev.b j) ^ ((1 : ℝ) / 2) := by
        dsimp only [fCurr, fPrev]; rw [symmetricAnnealedSinkhornFactors_succ_a]; simp
      rw [Real.log_div (hfCurr.1 i).ne' (hfPrev.1 i).ne', ha_eq,
        Real.log_mul (Real.rpow_pos_of_pos (hfPrev.1 i) _).ne'
          (Real.rpow_pos_of_pos (div_pos (hp' i) hSi) _).ne',
        Real.log_rpow (hfPrev.1 i), Real.log_rpow (div_pos (hp' i) hSi),
        Real.log_div (hp' i).ne' hSi.ne', hrow,
        Real.log_div (mul_pos (hfPrev.1 i) hSi).ne' (hp' i).ne',
        Real.log_mul (hfPrev.1 i).ne' hSi.ne']; ring
    have hlog_b : ∀ j, 2 * Real.log (fCurr.b j / fPrev.b j) =
        -Real.log (colMarginals rawPrev j / q j) := fun j ↦ by
      have hSj := sum_gibbs_col_pos' (β s) c hfPrev.1 j
      have hcol : colMarginals rawPrev j =
        fPrev.b j * ∑ i, gibbsKernel (β s) c i j * fPrev.a i := by
        rw [colMarginals_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
          dsimp only [rawPrev, fPrev]; rw [diagScale_apply]; ring
      have hb_eq : fCurr.b j = fPrev.b j ^ ((1 : ℝ) / 2) *
          (q j / ∑ i, gibbsKernel (β s) c i j * fPrev.a i) ^ ((1 : ℝ) / 2) := by
        dsimp only [fCurr, fPrev]; rw [symmetricAnnealedSinkhornFactors_succ_b]; simp
      rw [Real.log_div (hfCurr.2 j).ne' (hfPrev.2 j).ne', hb_eq,
        Real.log_mul (Real.rpow_pos_of_pos (hfPrev.2 j) _).ne'
          (Real.rpow_pos_of_pos (div_pos (hq' j) hSj) _).ne',
        Real.log_rpow (hfPrev.2 j), Real.log_rpow (div_pos (hq' j) hSj),
        Real.log_div (hq' j).ne' hSj.ne', hcol,
        Real.log_div (mul_pos (hfPrev.2 j) hSj).ne' (hq' j).ne',
        Real.log_mul (hfPrev.2 j).ne' hSj.ne']; ring
    have hcell : ∀ i j, 2 * scheduleDiff β (s + 1) * c i j +
        Real.log (rowMarginals rawPrev i / p i) + Real.log (colMarginals rawPrev j / q j) +
        2 * Real.log (rawCurr i j / rawPrev i j) = 0 := fun i j ↦ by
      have hratio : rawCurr i j / rawPrev i j =
          (fCurr.a i / fPrev.a i) * Real.exp (-scheduleDiff β (s + 1) * c i j) *
            (fCurr.b j / fPrev.b j) := by
        dsimp only [rawCurr, rawPrev, fCurr, fPrev]
        simp only [diagScale_apply, gibbsKernel_apply, scheduleDiff_succ]
        rw [show -β (s + 1) * c i j = -(β (s + 1) - β s) * c i j + -β s * c i j by ring,
          Real.exp_add]
        field_simp [(hfPrev.1 i).ne', (hfPrev.2 j).ne', (Real.exp_pos _).ne']
      rw [hratio, Real.log_mul (mul_pos (div_pos (hfCurr.1 i) (hfPrev.1 i)) (Real.exp_pos _)).ne'
          (div_pos (hfCurr.2 j) (hfPrev.2 j)).ne',
        Real.log_mul (div_pos (hfCurr.1 i) (hfPrev.1 i)).ne' (Real.exp_pos _).ne', Real.log_exp]
      linarith [hlog_a i, hlog_b j]
    have hzero : ∑ i, ∑ j, (π i j - rawCurr i j) * (2 * scheduleDiff β (s + 1) * c i j +
        (Real.log (rowMarginals rawPrev i / p i) + Real.log (colMarginals rawPrev j / q j)) +
        2 * Real.log (rawCurr i j / rawPrev i j)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
        have := hcell i j; linear_combination (π i j - rawCurr i j) * this
    have h3p := klMat_three_point (π := π) hrawCurr_pos hrawPrev_pos
    have hexp : ∑ i, ∑ j, (π i j - rawCurr i j) * (2 * scheduleDiff β (s + 1) * c i j +
          (Real.log (rowMarginals rawPrev i / p i) + Real.log (colMarginals rawPrev j / q j)) +
          2 * Real.log (rawCurr i j / rawPrev i j)) =
        (2 * scheduleDiff β (s + 1) * matInner c π - 2 * scheduleDiff β (s +
          1) * matInner c rawCurr) +
        ((∑ i, ∑ j, π i j * (Real.log (rowMarginals rawPrev i / p i) +
            Real.log (colMarginals rawPrev j / q j))) -
          ∑ i, ∑ j, rawCurr i j * (Real.log (rowMarginals rawPrev i / p i) +
            Real.log (colMarginals rawPrev j / q j))) +
        (2 * klMat π rawPrev - 2 * klMat rawCurr rawPrev - 2 * klMat π rawCurr) := by
      have h2 := congrArg (2 * ·) h3p; simp only [Finset.mul_sum] at h2
      rw [matInner_def, matInner_def]
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      rw [show 2 * klMat π rawPrev - 2 * klMat rawCurr rawPrev - 2 * klMat π rawCurr =
        2 * (klMat π rawPrev - klMat rawCurr rawPrev - klMat π rawCurr) by ring, h2]
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    dsimp only [fPrev, fCurr, rawPrev, rawCurr] at hzero hexp; linarith

/-- Single-step OMD inequality for non-debiased Symmetric Annealed Sinkhorn (`main.tex:625-634`):
using `2`-relative smoothness of `KL(π 1 | p) + KL(πᵀ 1 | q)`, for all `t ≥ 1` and `π ≥ 0`,
`F_t^{sym}(raw_t) - F_t^{sym}(π) ≤ 2 KL(π | raw_{t-1}) - 2 KL(π | raw_t)`. -/
theorem symAnnealedSinkhorn_omd_single_step {m n : ℕ} [NeZero m] [NeZero n]
    {c : Matrix (Fin m) (Fin n) ℝ} {p : Fin m → ℝ} {q : Fin n → ℝ} (β : ℕ → ℝ)
    (hp : InOpenSimplex p) (hq : InOpenSimplex q) {t : ℕ} (ht : 1 ≤ t)
    {π : Matrix (Fin m) (Fin n) ℝ} (hπ : ∀ i j, 0 ≤ π i j) :
    let fPrev := symmetricAnnealedSinkhornFactors false c p q β (t - 1)
    let fCurr := symmetricAnnealedSinkhornFactors false c p q β t
    let rawPrev := diagScale fPrev.a (gibbsKernel (β (t - 1)) c) fPrev.b
    let rawCurr := diagScale fCurr.a (gibbsKernel (β t) c) fCurr.b
    (2 * scheduleDiff β t * matInner c rawCurr + klVec (rowMarginals rawCurr) p +
        klVec (colMarginals rawCurr) q) -
      (2 * scheduleDiff β t * matInner c π + klVec (rowMarginals π) p +
        klVec (colMarginals π) q) ≤
      2 * klMat π rawPrev - 2 * klMat π rawCurr := by
  intro fPrev fCurr rawPrev rawCurr
  have hp' := ((inOpenSimplex_def p).mp hp).1; have hq' := ((inOpenSimplex_def q).mp hq).1
  have hPrev := (symAnnealedSinkhorn_normalized_inMatSimplex false c β hp' hq' (t - 1)).1
  have hCurr := (symAnnealedSinkhorn_normalized_inMatSimplex false c β hp' hq' t).1
  have hid := symAnnealedSinkhorn_omd_identity (c := c) β hp hq ht (π := π)
  have hsm := kl_rowColMarginals_relSmooth (fun i j ↦ (hCurr i j).le) hPrev hp' hq'
  have hbr := kl_rowMarginals_bregman_eq (π := π) hPrev hp'
  have hbc := kl_colMarginals_bregman_eq (π := π) hPrev hq'
  have hrow_pos : ∀ i, 0 < rowMarginals rawPrev i := fun i ↦ by
    rw [rowMarginals_apply]; exact Finset.sum_pos (fun j _ ↦ hPrev i j) Finset.univ_nonempty
  have hcol_pos : ∀ j, 0 < colMarginals rawPrev j := fun j ↦ by
    rw [colMarginals_apply]; exact Finset.sum_pos (fun i _ ↦ hPrev i j) Finset.univ_nonempty
  have hr_nn := klVec_nonneg (a := rowMarginals π) (fun i ↦ by
    rw [rowMarginals_apply]; exact Finset.sum_nonneg fun j _ ↦ hπ i j) hrow_pos
  have hc_nn := klVec_nonneg (a := colMarginals π) (fun j ↦ by
    rw [colMarginals_apply]; exact Finset.sum_nonneg fun i _ ↦ hπ i j) hcol_pos
  simp only [sub_mul, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hid hsm hbr hbc
  dsimp only [fPrev, fCurr, rawPrev, rawCurr] at hid hsm hbr hbc ⊢; linarith

/-- Step decrease for non-debiased Symmetric Annealed Sinkhorn: holds for all `t ≥ 1`. -/
theorem symAnnealedSinkhorn_omd_step_le {m n : ℕ} [NeZero m] [NeZero n]
    {c : Matrix (Fin m) (Fin n) ℝ} {p : Fin m → ℝ} {q : Fin n → ℝ} (β : ℕ → ℝ)
    (hp : InOpenSimplex p) (hq : InOpenSimplex q) {t : ℕ} (ht : 1 ≤ t) :
    let fPrev := symmetricAnnealedSinkhornFactors false c p q β (t - 1)
    let fCurr := symmetricAnnealedSinkhornFactors false c p q β t
    let rawPrev := diagScale fPrev.a (gibbsKernel (β (t - 1)) c) fPrev.b
    let rawCurr := diagScale fCurr.a (gibbsKernel (β t) c) fCurr.b
    2 * scheduleDiff β t * matInner c rawCurr + klVec (rowMarginals rawCurr) p +
        klVec (colMarginals rawCurr) q ≤
      2 * scheduleDiff β t * matInner c rawPrev + klVec (rowMarginals rawPrev) p +
        klVec (colMarginals rawPrev) q := by
  intro fPrev fCurr rawPrev rawCurr
  have hp' := ((inOpenSimplex_def p).mp hp).1; have hq' := ((inOpenSimplex_def q).mp hq).1
  have hPrev := (symAnnealedSinkhorn_normalized_inMatSimplex false c β hp' hq' (t - 1)).1
  have hCurr := (symAnnealedSinkhorn_normalized_inMatSimplex false c β hp' hq' t).1
  have hstep := symAnnealedSinkhorn_omd_single_step (c := c) β hp hq ht (fun i j ↦ (hPrev i j).le)
  have hzero : klMat rawPrev rawPrev = 0 :=
    (klMat_eq_zero_iff (fun i j ↦ (hPrev i j).le) hPrev).mpr rfl
  have hnn := klMat_nonneg (fun i j ↦ (hPrev i j).le) hCurr
  dsimp only [fPrev, fCurr, rawPrev, rawCurr] at hstep hzero hnn ⊢; linarith

/-- Pointwise OMD bound for non-debiased Symmetric Annealed Sinkhorn when `c ≥ 0` and `(α_t)` is
nonincreasing (`main.tex:634`). -/
theorem symAnnealedSinkhorn_omd_le_pos {m n : ℕ} [NeZero m] [NeZero n]
    {c : Matrix (Fin m) (Fin n) ℝ} {p : Fin m → ℝ} {q : Fin n → ℝ} (β : ℕ → ℝ)
    (hp : InOpenSimplex p) (hq : InOpenSimplex q)
    (hc : ∀ i j, 0 ≤ c i j) (hα : ∀ k ≥ 1, scheduleDiff β (k + 1) ≤ scheduleDiff β k)
    {t : ℕ} (ht : 1 ≤ t) {π : Matrix (Fin m) (Fin n) ℝ} (hπ : ∀ i j, 0 ≤ π i j) :
    let raw : ℕ → Matrix (Fin m) (Fin n) ℝ := fun k ↦
      diagScale (symmetricAnnealedSinkhornFactors false c p q β k).a (gibbsKernel (β k) c)
        (symmetricAnnealedSinkhornFactors false c p q β k).b
    2 * scheduleDiff β t * matInner c (raw t) + klVec (rowMarginals (raw t)) p +
        klVec (colMarginals (raw t)) q ≤
      klVec (rowMarginals π) p + klVec (colMarginals π) q +
        (2 * (β t - β 0) / t) * matInner c π + 2 * klMat π (raw 0) / t := by
  intro raw
  have hp' := ((inOpenSimplex_def p).mp hp).1; have hq' := ((inOpenSimplex_def q).mp hq).1
  let F : ℕ → ℝ := fun k ↦ 2 * scheduleDiff β k * matInner c (raw k) +
    klVec (rowMarginals (raw k)) p + klVec (colMarginals (raw k)) q
  have hanti : Antitone fun k ↦ F (k + 1) := antitone_nat_of_succ_le fun k ↦ by
    have hstep := symAnnealedSinkhorn_omd_step_le (c := c) β hp hq (t := k + 2) (by omega)
    have hraw_nn := (symAnnealedSinkhorn_normalized_inMatSimplex false c β hp' hq' (k + 1)).1
    have hmat_nn : 0 ≤ matInner c (raw (k + 1)) := by
      rw [matInner_def]; exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        mul_nonneg (hc i j) (hraw_nn i j).le
    have hα_le := hα (k + 1) (by omega)
    dsimp only [F, raw] at hstep ⊢; rw [show k + 2 - 1 = k + 1 from rfl] at hstep; nlinarith
  have hsum_F_ge : (t : ℝ) * F t ≤ ∑ k ∈ Finset.Icc 1 t, F k := by
    have hge : ∀ k ∈ Finset.Icc 1 t, F t ≤ F k := fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      have hm := hanti (Nat.sub_le_sub_right hk.2 1)
      dsimp only at hm; rwa [Nat.sub_add_cancel hk.1, Nat.sub_add_cancel ht] at hm
    simpa [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] using
      Finset.sum_le_sum hge
  have htel_all : ∀ k, ∑ j ∈ Finset.Icc 1 k, (F j - (2 * scheduleDiff β j * matInner c π +
        klVec (rowMarginals π) p + klVec (colMarginals π) q)) ≤
      2 * klMat π (raw 0) - 2 * klMat π (raw k) := fun k ↦ by
    induction k with
    | zero => simp
    | succ s ih =>
      rw [show Finset.Icc 1 (s + 1) = insert (s + 1) (Finset.Icc 1 s) from by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
      have hst := symAnnealedSinkhorn_omd_single_step (c := c) β hp hq (t := s + 1) (by omega) hπ
      rw [show s + 1 - 1 = s from rfl] at hst
      linarith
  have htel := htel_all t
  have hkl_nn := klMat_nonneg hπ (symAnnealedSinkhorn_normalized_inMatSimplex false c β hp' hq' t).1
  have hsum_π : ∑ k ∈ Finset.Icc 1 t, (2 * scheduleDiff β k * matInner c π +
        klVec (rowMarginals π) p + klVec (colMarginals π) q) =
      2 * (β t - β 0) * matInner c π + (t : ℝ) * (klVec (rowMarginals π) p +
        klVec (colMarginals π) q) := by
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, sum_Icc_scheduleDiff',
      Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
  rw [Finset.sum_sub_distrib, hsum_π] at htel
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hdiv : F t ≤ ((t : ℝ) * (klVec (rowMarginals π) p + klVec (colMarginals π) q) +
      2 * (β t - β 0) * matInner c π + 2 * klMat π (raw 0)) / t :=
    (le_div_iff₀ ht_pos).mpr (by linarith)
  exact hdiv.trans_eq (by field_simp [ht_pos.ne'])

private lemma symAnnealedSinkhorn_add_const {m n : ℕ} [NeZero m] [NeZero n]
    (c : Matrix (Fin m) (Fin n) ℝ) {p : Fin m → ℝ} {q : Fin n → ℝ} (β : ℕ → ℝ) (s : ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j) (t : ℕ) :
    let c' : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦ c i j + s
    let raw := diagScale (symmetricAnnealedSinkhornFactors false c p q β t).a (gibbsKernel (β t) c)
      (symmetricAnnealedSinkhornFactors false c p q β t).b
    let raw' := diagScale (symmetricAnnealedSinkhornFactors false c' p q β t).a
      (gibbsKernel (β t) c') (symmetricAnnealedSinkhornFactors false c' p q β t).b
    (Matrix.of fun i j ↦ raw' i j / l1NormMat raw') =
      Matrix.of fun i j ↦ raw i j / l1NormMat raw := by
  intro c' raw raw'
  have hK : ∀ (r : ℝ) i j, gibbsKernel r c' i j = Real.exp (-r * s) * gibbsKernel r c i j :=
    fun r i j ↦ by
      simp only [gibbsKernel_apply, c', Matrix.of_apply]
      rw [show -r * (c i j + s) = -r * s + -r * c i j by ring, Real.exp_add]
  have hfac : ∀ k, ∃ (lam μ : ℝ), 0 < lam ∧ 0 < μ ∧
      (∀ i, (symmetricAnnealedSinkhornFactors false c' p q β k).a i =
        lam * (symmetricAnnealedSinkhornFactors false c p q β k).a i) ∧
      (∀ j, (symmetricAnnealedSinkhornFactors false c' p q β k).b j =
        μ * (symmetricAnnealedSinkhornFactors false c p q β k).b j) := by
    intro k; induction k with
    | zero => exact ⟨1, 1, one_pos, one_pos, fun _ ↦ by simp, fun _ ↦ by simp⟩
    | succ k ih =>
      obtain ⟨lam, μ, hlam, hμ, ha, hb⟩ := ih
      have hf := symmetricAnnealedSinkhornFactors_pos false c β hp hq k
      refine ⟨(lam / (Real.exp (-β k * s) * μ)) ^ ((1 : ℝ) / 2),
        (μ / (Real.exp (-β k * s) * lam)) ^ ((1 : ℝ) / 2),
        Real.rpow_pos_of_pos (div_pos hlam (mul_pos (Real.exp_pos _) hμ)) _,
        Real.rpow_pos_of_pos (div_pos hμ (mul_pos (Real.exp_pos _) hlam)) _, fun i ↦ ?_, fun j ↦ ?_⟩
      · rw [symmetricAnnealedSinkhornFactors_succ_a, symmetricAnnealedSinkhornFactors_succ_a]
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        have hS := sum_gibbs_row_pos' (β k) c hf.2 i
        have hsum : ∑ j, gibbsKernel (β k) c' i j *
              (symmetricAnnealedSinkhornFactors false c' p q β k).b j =
            (Real.exp (-β k * s) * μ) * ∑ j, gibbsKernel (β k) c i j *
              (symmetricAnnealedSinkhornFactors false c p q β k).b j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by rw [hK, hb j]; ring
        rw [ha i, hsum, Real.mul_rpow hlam.le (hf.1 i).le,
          show p i / (Real.exp (-β k * s) * μ * ∑ j, gibbsKernel (β k) c i j *
            (symmetricAnnealedSinkhornFactors false c p q β k).b j) =
            (Real.exp (-β k * s) * μ)⁻¹ * (p i / ∑ j, gibbsKernel (β k) c i j *
              (symmetricAnnealedSinkhornFactors false c p q β k).b j) by ring,
          Real.mul_rpow (inv_pos.mpr (mul_pos (Real.exp_pos _) hμ)).le (div_pos (hp i) hS).le,
          Real.div_rpow hlam.le (mul_pos (Real.exp_pos _) hμ).le,
          Real.inv_rpow (mul_pos (Real.exp_pos _) hμ).le]
        ring
      · rw [symmetricAnnealedSinkhornFactors_succ_b, symmetricAnnealedSinkhornFactors_succ_b]
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        have hS := sum_gibbs_col_pos' (β k) c hf.1 j
        have hsum : ∑ i, gibbsKernel (β k) c' i j *
              (symmetricAnnealedSinkhornFactors false c' p q β k).a i =
            (Real.exp (-β k * s) * lam) * ∑ i, gibbsKernel (β k) c i j *
              (symmetricAnnealedSinkhornFactors false c p q β k).a i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by rw [hK, ha i]; ring
        rw [hb j, hsum, Real.mul_rpow hμ.le (hf.2 j).le,
          show q j / (Real.exp (-β k * s) * lam * ∑ i, gibbsKernel (β k) c i j *
            (symmetricAnnealedSinkhornFactors false c p q β k).a i) =
            (Real.exp (-β k * s) * lam)⁻¹ * (q j / ∑ i, gibbsKernel (β k) c i j *
              (symmetricAnnealedSinkhornFactors false c p q β k).a i) by ring,
          Real.mul_rpow (inv_pos.mpr (mul_pos (Real.exp_pos _) hlam)).le (div_pos (hq j) hS).le,
          Real.div_rpow hμ.le (mul_pos (Real.exp_pos _) hlam).le,
          Real.inv_rpow (mul_pos (Real.exp_pos _) hlam).le]
        ring
  obtain ⟨lam, μ, hlam, hμ, ha, hb⟩ := hfac t
  let scale : ℝ := lam * Real.exp (-β t * s) * μ
  have hsc_pos : 0 < scale := mul_pos (mul_pos hlam (Real.exp_pos _)) hμ
  have hraw'_eq : ∀ i j, raw' i j = scale * raw i j := fun i j ↦ by
    dsimp only [raw', raw, scale]; rw [diagScale_apply, diagScale_apply, ha i, hb j, hK]; ring
  have hl1_eq : l1NormMat raw' = scale * l1NormMat raw := by
    rw [l1NormMat_def, l1NormMat_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by
        rw [hraw'_eq i j, abs_mul, abs_of_pos hsc_pos]
  ext i j; simp only [Matrix.of_apply, hraw'_eq i j, hl1_eq]
  exact mul_div_mul_left _ _ hsc_pos.ne'

/-- Convergence of non-debiased Symmetric Annealed Sinkhorn to optimal transport plans
(`main.tex:635`, sufficiency): for a concave schedule with `β_t → ∞` and `α_t → 0`, marginals
converge to `(p, q)` and every accumulation point of the normalized iterates is an OT plan. -/
theorem symAnnealedSinkhorn_converges_ot {m n : ℕ} [NeZero m] [NeZero n]
    (c : Matrix (Fin m) (Fin n) ℝ) {p : Fin m → ℝ} {q : Fin n → ℝ} {β : ℕ → ℝ}
    (hp : InOpenSimplex p) (hq : InOpenSimplex q) (hβ : IsConcaveSchedule β)
    (hβ_top : Tendsto β atTop atTop) (hα_zero : Tendsto (scheduleDiff β) atTop (𝓝 0)) :
    let raw : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t ↦
      diagScale (symmetricAnnealedSinkhornFactors false c p q β t).a (gibbsKernel (β t) c)
        (symmetricAnnealedSinkhornFactors false c p q β t).b
    let π : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t ↦
      Matrix.of fun i j ↦ raw t i j / l1NormMat (raw t)
    Tendsto (fun t ↦ rowMarginals (π t)) atTop (𝓝 p) ∧
    Tendsto (fun t ↦ colMarginals (π t)) atTop (𝓝 q) ∧
    (∃ (φ : ℕ → ℕ) (πInf : Matrix (Fin m) (Fin n) ℝ),
      StrictMono φ ∧ InTransportPolytope p q πInf ∧ matInner c πInf = otVal c p q ∧
      Tendsto (fun k ↦ π (φ k)) atTop (𝓝 πInf)) ∧
    (∀ (φ : ℕ → ℕ) (πInf : Matrix (Fin m) (Fin n) ℝ),
      Tendsto φ atTop atTop → Tendsto (fun k ↦ π (φ k)) atTop (𝓝 πInf) →
      InTransportPolytope p q πInf ∧ matInner c πInf = otVal c p q) := by
  intro raw π
  have hβ' := (isConcaveSchedule_def β).mp hβ
  have hp' := (inOpenSimplex_def p).mp hp; have hq' := (inOpenSimplex_def q).mp hq
  let cmin : ℝ := Finset.inf' Finset.univ Finset.univ_nonempty fun x : Fin m × Fin n ↦ c x.1 x.2
  let c' : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦ c i j + (-cmin)
  have hc'_nn : ∀ i j, 0 ≤ c' i j := fun i j ↦ by
    simp only [c', Matrix.of_apply]
    linarith [Finset.inf'_le (fun x : Fin m × Fin n ↦ c x.1 x.2) (Finset.mem_univ (i, j))]
  let raw' : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t ↦
    diagScale (symmetricAnnealedSinkhornFactors false c' p q β t).a (gibbsKernel (β t) c')
      (symmetricAnnealedSinkhornFactors false c' p q β t).b
  have hrow'_nn : ∀ t i, 0 ≤ rowMarginals (raw' t) i := fun t i ↦ by
    rw [rowMarginals_apply]; exact Finset.sum_nonneg fun j _ ↦
      ((symAnnealedSinkhorn_normalized_inMatSimplex false c' β hp'.1 hq'.1 t).1 i j).le
  have hcol'_nn : ∀ t j, 0 ≤ colMarginals (raw' t) j := fun t j ↦ by
    rw [colMarginals_apply]; exact Finset.sum_nonneg fun i _ ↦
      ((symAnnealedSinkhorn_normalized_inMatSimplex false c' β hp'.1 hq'.1 t).1 i j).le
  have hπ_eq' : ∀ t, π t = Matrix.of fun i j ↦ raw' t i j / l1NormMat (raw' t) :=
    fun t ↦ (symAnnealedSinkhorn_add_const c β (-cmin) hp'.1 hq'.1 t).symm
  let πProd : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦ p i * q j
  have hkl_r : klVec (rowMarginals πProd) p = 0 := by
    rw [show rowMarginals πProd = p by
      ext i; rw [rowMarginals_apply]; simp only [πProd, Matrix.of_apply, ← Finset.mul_sum, hq'.2,
        mul_one]]
    exact (klVec_eq_zero_iff (fun i ↦ (hp'.1 i).le) hp'.1).mpr rfl
  have hkl_c : klVec (colMarginals πProd) q = 0 := by
    rw [show colMarginals πProd = q by
      ext j; rw [colMarginals_apply]; simp only [πProd, Matrix.of_apply, ← Finset.sum_mul, hp'.2,
        one_mul]]
    exact (klVec_eq_zero_iff (fun j ↦ (hq'.1 j).le) hq'.1).mpr rfl
  have hkl_sum : Tendsto (fun t ↦ klVec (rowMarginals (raw' t)) p +
      klVec (colMarginals (raw' t)) q) atTop (𝓝 0) := by
    have hub : Tendsto (fun t : ℕ ↦ (2 * ((β t - β 0) / (t : ℝ))) * matInner c' πProd +
        2 * klMat πProd (raw' 0) / (t : ℝ)) atTop (𝓝 0) := by
      simpa only [mul_zero, zero_mul, add_zero] using
        (((tendsto_inv_mul_scheduleDiff_sum hβ hα_zero).const_mul 2).mul_const
          (matInner c' πProd)).add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub
      (Eventually.of_forall fun t ↦ add_nonneg
        (klVec_nonneg (hrow'_nn t) hp'.1) (klVec_nonneg (hcol'_nn t) hq'.1)) ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    have hle := symAnnealedSinkhorn_omd_le_pos (c := c') β hp hq hc'_nn hβ'.2.2 ht (π := πProd)
      (fun i j ↦ mul_nonneg (hp'.1 i).le (hq'.1 j).le)
    dsimp only at hle
    rw [hkl_r, hkl_c, zero_add, zero_add] at hle
    have hα_nn : 0 ≤ scheduleDiff β t := by
      rw [scheduleDiff_def]; exact sub_nonneg.mpr (hβ'.2.1 (Nat.sub_le t 1))
    have hmat_nn : 0 ≤ matInner c' (raw' t) := by
      rw [matInner_def]; exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        mul_nonneg (hc'_nn i j)
          ((symAnnealedSinkhorn_normalized_inMatSimplex false c' β hp'.1 hq'.1 t).1 i j).le
    have hmul : 2 * ((β t - β 0) / (t : ℝ)) = 2 * (β t - β 0) / (t : ℝ) := by ring
    rw [hmul]; dsimp only [raw'] at hmat_nn ⊢; linarith [mul_nonneg hα_nn hmat_nn]
  have hraw'_row : Tendsto (fun t ↦ rowMarginals (raw' t)) atTop (𝓝 p) :=
    tendsto_of_klVec_tendsto_zero hrow'_nn hp'.1
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hkl_sum
        (fun t ↦ klVec_nonneg (hrow'_nn t) hp'.1)
        (fun t ↦ le_add_of_nonneg_right (klVec_nonneg (hcol'_nn t) hq'.1)))
  have hraw'_col : Tendsto (fun t ↦ colMarginals (raw' t)) atTop (𝓝 q) :=
    tendsto_of_klVec_tendsto_zero hcol'_nn hq'.1
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hkl_sum
        (fun t ↦ klVec_nonneg (hcol'_nn t) hq'.1)
        (fun t ↦ le_add_of_nonneg_left (klVec_nonneg (hrow'_nn t) hp'.1)))
  have hl1_tend : Tendsto (fun t ↦ l1NormMat (raw' t)) atTop (𝓝 1) := by
    have heq : (fun t ↦ l1NormMat (raw' t)) = fun t ↦ ∑ i, rowMarginals (raw' t) i :=
      funext fun t ↦ by
      rw [l1NormMat_def]; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [rowMarginals_apply]; exact Finset.sum_congr rfl fun j _ ↦
          abs_of_pos ((symAnnealedSinkhorn_normalized_inMatSimplex false c' β hp'.1 hq'.1 t).1 i j)
    rw [heq, ← hp'.2]; exact tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_pi_nhds.mp hraw'_row i
  have hrow_tend : Tendsto (fun t ↦ rowMarginals (π t)) atTop (𝓝 p) := by
    rw [tendsto_pi_nhds]; intro i
    have heq : (fun t ↦ rowMarginals (π t) i) =
      fun t ↦ rowMarginals (raw' t) i / l1NormMat (raw' t) :=
      funext fun t ↦ by rw [hπ_eq' t, rowMarginals_apply, rowMarginals_apply, Finset.sum_div]; simp
    rw [heq]
    simpa only [div_one] using
      (show Tendsto (fun t ↦ rowMarginals (raw' t) i / l1NormMat (raw' t)) atTop (𝓝 (p i / 1)) from
        (tendsto_pi_nhds.mp hraw'_row i).div hl1_tend one_ne_zero)
  have hcol_tend : Tendsto (fun t ↦ colMarginals (π t)) atTop (𝓝 q) := by
    rw [tendsto_pi_nhds]; intro j
    have heq : (fun t ↦ colMarginals (π t) j) =
      fun t ↦ colMarginals (raw' t) j / l1NormMat (raw' t) :=
      funext fun t ↦ by rw [hπ_eq' t, colMarginals_apply, colMarginals_apply, Finset.sum_div]; simp
    rw [heq]
    simpa only [div_one] using
      (show Tendsto (fun t ↦ colMarginals (raw' t) j / l1NormMat (raw' t)) atTop (𝓝 (q j / 1)) from
        (tendsto_pi_nhds.mp hraw'_col j).div hl1_tend one_ne_zero)
  let a' : ℕ → Fin m → ℝ := fun t i ↦
    (symmetricAnnealedSinkhornFactors false c p q β t).a i / Real.sqrt (l1NormMat (raw t))
  let b' : ℕ → Fin n → ℝ := fun t j ↦
    (symmetricAnnealedSinkhornFactors false c p q β t).b j / Real.sqrt (l1NormMat (raw t))
  have hl1_pos : ∀ t, 0 < l1NormMat (raw t) := fun t ↦ by
    rw [l1NormMat_def]
    exact Finset.sum_pos (fun i _ ↦ Finset.sum_pos (fun j _ ↦
      abs_pos.mpr ((symAnnealedSinkhorn_normalized_inMatSimplex false c β hp'.1 hq'.1 t).1 i j).ne')
      Finset.univ_nonempty) Finset.univ_nonempty
  have hπ_diag : ∀ t, π t = diagScale (a' t) (gibbsKernel (β t) c) (b' t) := fun t ↦ by
    ext i j
    have hsq := Real.mul_self_sqrt (hl1_pos t).le
    simp only [π, Matrix.of_apply, raw, diagScale_apply, a', b']
    calc (symmetricAnnealedSinkhornFactors false c p q β t).a i * gibbsKernel (β t) c i j *
            (symmetricAnnealedSinkhornFactors false c p q β t).b j / l1NormMat (raw t)
        = (symmetricAnnealedSinkhornFactors false c p q β t).a i * gibbsKernel (β t) c i j *
            (symmetricAnnealedSinkhornFactors false c p q β t).b j /
            (Real.sqrt (l1NormMat (raw t)) * Real.sqrt (l1NormMat (raw t))) := by rw [hsq]
      _ = _ := by ring
  have hstab := gibbs_stability c hp hq hβ'.1 hβ_top (a := a') (b := b')
    (fun t i ↦ div_pos ((symmetricAnnealedSinkhornFactors_pos false c β hp'.1 hq'.1 t).1 i)
      (Real.sqrt_pos.mpr (hl1_pos t)))
    (fun t j ↦ div_pos ((symmetricAnnealedSinkhornFactors_pos false c β hp'.1 hq'.1 t).2 j)
      (Real.sqrt_pos.mpr (hl1_pos t)))
    (fun t ↦ hπ_diag t ▸ (symAnnealedSinkhorn_normalized_inMatSimplex false c β hp'.1 hq'.1 t).2.2)
    (by simpa only [← hπ_diag] using hrow_tend) (by simpa only [← hπ_diag] using hcol_tend)
  refine ⟨hrow_tend, hcol_tend, ?_, ?_⟩
  · simpa only [← hπ_diag] using hstab.2.1
  · simpa only [← hπ_diag] using hstab.2.2.1

/-- Universal convergence characterization for Symmetric Annealed Sinkhorn (`main.tex:635`):
for a concave schedule `(β_t)`, the normalized iterates converge to OT plans for all instances
`(m, n, c, p, q)` if and only if `β_t → ∞` and `β_t - β_{t-1} → 0`. -/
theorem symAnnealedSinkhorn_converges_iff_universal {β : ℕ → ℝ} (hβ : IsConcaveSchedule β) :
    (∀ (m n : ℕ) [NeZero m] [NeZero n] (c : Matrix (Fin m) (Fin n) ℝ)
        (p : Fin m → ℝ) (q : Fin n → ℝ), InOpenSimplex p → InOpenSimplex q →
      let raw : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t ↦
        diagScale (symmetricAnnealedSinkhornFactors false c p q β t).a (gibbsKernel (β t) c)
          (symmetricAnnealedSinkhornFactors false c p q β t).b
      let π : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t ↦
        Matrix.of fun i j ↦ raw t i j / l1NormMat (raw t)
      (∃ (φ : ℕ → ℕ) (πInf : Matrix (Fin m) (Fin n) ℝ),
        StrictMono φ ∧ InTransportPolytope p q πInf ∧ matInner c πInf = otVal c p q ∧
        Tendsto (fun k ↦ π (φ k)) atTop (𝓝 πInf)) ∧
      (∀ (φ : ℕ → ℕ) (πInf : Matrix (Fin m) (Fin n) ℝ),
        Tendsto φ atTop atTop → Tendsto (fun k ↦ π (φ k)) atTop (𝓝 πInf) →
        InTransportPolytope p q πInf ∧ matInner c πInf = otVal c p q)) ↔
      (Tendsto β atTop atTop ∧ Tendsto (scheduleDiff β) atTop (𝓝 0)) := by
  have hβ' := (isConcaveSchedule_def β).mp hβ
  constructor
  · intro hall
    have hβ_top : Tendsto β atTop atTop := by
      by_contra hnot
      have hbdd : ∃ B : ℝ, ∀ t, β t ≤ B := by
        by_contra hub; push Not at hub
        refine hnot (tendsto_atTop_atTop.mpr fun b ↦ ?_)
        obtain ⟨t₀, ht₀⟩ := hub b; exact ⟨t₀, fun t ht ↦ le_trans ht₀.le (hβ'.2.1 ht)⟩
      obtain ⟨B, hB⟩ := hbdd
      let c : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
      let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
      have hp : InOpenSimplex p := (inOpenSimplex_def p).mpr ⟨fun _ ↦ by norm_num, by norm_num⟩
      obtain ⟨⟨φ, πInf, hφ, -, hval, hlim⟩, -⟩ := hall 2 2 c p p hp hp
      have hsym : ∀ t, (symmetricAnnealedSinkhornFactors false c p p β t).a 0 =
            (symmetricAnnealedSinkhornFactors false c p p β t).a 1 ∧
          (symmetricAnnealedSinkhornFactors false c p p β t).b 0 =
            (symmetricAnnealedSinkhornFactors false c p p β t).b 1 := fun t ↦ by
        induction t with
        | zero => simp
        | succ k ih =>
          refine ⟨?_, ?_⟩
          · simp only [symmetricAnnealedSinkhornFactors_succ_a, Bool.false_eq_true, ↓reduceIte,
              add_zero, Fin.sum_univ_two, gibbsKernel_apply, c, p, Matrix.of_apply, Fin.reduceEq,
              ih.1, ih.2]
            congr 2; ring_nf
          · simp only [symmetricAnnealedSinkhornFactors_succ_b, Bool.false_eq_true, ↓reduceIte,
              add_zero, Fin.sum_univ_two, gibbsKernel_apply, c, p, Matrix.of_apply, Fin.reduceEq,
              ih.1, ih.2]
            congr 2; ring_nf
      have hcost : ∀ t,
          let raw := diagScale (symmetricAnnealedSinkhornFactors false c p p β t).a
            (gibbsKernel (β t) c) (symmetricAnnealedSinkhornFactors false c p p β t).b
          matInner c (Matrix.of fun i j ↦ raw i j / l1NormMat raw) =
            Real.exp (-β t) / (1 + Real.exp (-β t)) := fun t ↦ by
        intro raw
        have hf := symmetricAnnealedSinkhornFactors_pos false c (p := p) (q := p) β
          (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) t
        have ha0 := (hsym t).1; have hb0 := (hsym t).2
        have hraw : ∀ i j, raw i j = (symmetricAnnealedSinkhornFactors false c p p β t).a 0 *
            (symmetricAnnealedSinkhornFactors false c p p β t).b 0 *
            (if i = j then 1 else Real.exp (-β t)) := fun i j ↦ by
          dsimp only [raw]; rw [diagScale_apply, gibbsKernel_apply]
          fin_cases i <;> fin_cases j <;> simp [c, ha0, hb0] <;> ring
        have hab : 0 < (symmetricAnnealedSinkhornFactors false c p p β t).a 0 *
            (symmetricAnnealedSinkhornFactors false c p p β t).b 0 := mul_pos (hf.1 0) (hf.2 0)
        have hl1 : l1NormMat raw = 2 * ((symmetricAnnealedSinkhornFactors false c p p β t).a 0 *
            (symmetricAnnealedSinkhornFactors false c p p β t).b 0) * (1 + Real.exp (-β t)) := by
          rw [l1NormMat_def, Fin.sum_univ_two]; simp only [Fin.sum_univ_two, hraw, ↓reduceIte,
            Fin.reduceEq, mul_one,
            abs_of_pos hab, abs_of_pos (mul_pos hab (Real.exp_pos _))]; ring
        rw [matInner_def, Fin.sum_univ_two]
        simp only [Fin.sum_univ_two, Matrix.of_apply, hraw, hl1, c, ↓reduceIte,
          Fin.reduceEq, zero_mul, one_mul, zero_add, add_zero]
        have h1e : 0 < 1 + Real.exp (-β t) := by positivity
        dsimp only [c] at hf; field_simp [(hf.1 0).ne', (hf.2 0).ne', h1e.ne']; ring
      have hot0 : otVal c p p ≤ 0 := by
        let idP : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 / 2 else 0
        have hid_in : InTransportPolytope p p idP := (inTransportPolytope_def p p idP).mpr
          ⟨fun i j ↦ by simp only [idP, Matrix.of_apply]; split_ifs <;> norm_num,
           (Matrix.hasMarginals_def _ _ _).mpr
            ⟨fun i ↦ by fin_cases i <;> simp [idP, p],
             fun j ↦ by fin_cases j <;> simp [idP, p]⟩⟩
        have h0 : matInner c idP = 0 := by
          rw [matInner_def, Fin.sum_univ_two]; simp [c, idP]
        linarith [otVal_le_matInner c hid_in]
      let π : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦
        let raw := diagScale (symmetricAnnealedSinkhornFactors false c p p β t).a
          (gibbsKernel (β t) c) (symmetricAnnealedSinkhornFactors false c p p β t).b
        Matrix.of fun i j ↦ raw i j / l1NormMat raw
      have hlb : ∀ k, Real.exp (-B) / (1 + Real.exp (-B)) ≤ matInner c (π (φ k)) := fun k ↦ by
        rw [show matInner c (π (φ k)) = Real.exp (-β (φ k)) / (1 + Real.exp (-β (φ k))) from
          hcost (φ k)]
        have he : Real.exp (-B) ≤ Real.exp (-β (φ k)) :=
          Real.exp_le_exp.mpr (by linarith [hB (φ k)])
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      have hlim_c : Tendsto (fun k ↦ matInner c (π (φ k))) atTop (𝓝 (matInner c πInf)) := by
        have hcont : Continuous fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ matInner c M := by
          simp_rw [matInner_def]; fun_prop
        exact (hcont.continuousAt.tendsto).comp hlim
      have hge := ge_of_tendsto hlim_c (Eventually.of_forall hlb)
      have hpos : 0 < Real.exp (-B) / (1 + Real.exp (-B)) := by positivity
      linarith
    have hα_zero : Tendsto (scheduleDiff β) atTop (𝓝 0) := by
      by_contra hnot
      have hanti : Antitone fun k : ℕ ↦ scheduleDiff β (k + 1) :=
        antitone_nat_of_succ_le fun k ↦ hβ'.2.2 (k + 1) (Nat.succ_pos k)
      have hnn : ∀ k, 0 ≤ scheduleDiff β (k + 1) := fun k ↦ by
        rw [scheduleDiff_succ]; exact sub_nonneg.mpr (hβ'.2.1 (Nat.le_succ k))
      have hex_pos : ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ k ≥ 1, α₀ ≤ scheduleDiff β k := by
        rw [← tendsto_add_atTop_iff_nat 1, Metric.tendsto_atTop] at hnot
        push Not at hnot; obtain ⟨ε, hε, hge⟩ := hnot
        refine ⟨ε, hε, fun k hk ↦ ?_⟩
        obtain ⟨m, hm, hd⟩ := hge (k - 1)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnn m)] at hd
        have hle := hanti hm; dsimp only at hle; rw [Nat.sub_add_cancel hk] at hle; linarith
      obtain ⟨α₀, hα₀, hα_ge⟩ := hex_pos
      let c : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i _ ↦ if i = 0 then 0 else 1
      let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
      have hp : InOpenSimplex p := (inOpenSimplex_def p).mpr ⟨fun _ ↦ by norm_num, by norm_num⟩
      obtain ⟨⟨φ, πInf, -, hπInf_in, -, hlim⟩, -⟩ := hall 2 2 c p p hp hp
      let L : ℕ → ℝ := fun t ↦
        Real.log ((symmetricAnnealedSinkhornFactors false c p p β t).a 0 /
          (symmetricAnnealedSinkhornFactors false c p p β t).a 1) + β t
      have hL_ge : ∀ t, min (β 0) (2 * α₀) ≤ L t := fun t ↦ by
        induction t with
        | zero => simp [L]
        | succ k ih =>
          have hf := symmetricAnnealedSinkhornFactors_pos false c (p := p) (q := p) β
            (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) k
          have hB : 0 < (symmetricAnnealedSinkhornFactors false c p p β k).b 0 +
              (symmetricAnnealedSinkhornFactors false c p p β k).b 1 := add_pos (hf.2 0) (hf.2 1)
          have ha_ratio : (symmetricAnnealedSinkhornFactors false c p p β (k + 1)).a 0 /
                (symmetricAnnealedSinkhornFactors false c p p β (k + 1)).a 1 =
              ((symmetricAnnealedSinkhornFactors false c p p β k).a 0 /
                (symmetricAnnealedSinkhornFactors false c p p β k).a 1) ^ ((1 : ℝ) / 2) *
                (Real.exp (-β k)) ^ ((1 : ℝ) / 2) := by
            simp only [symmetricAnnealedSinkhornFactors_succ_a, Bool.false_eq_true, ↓reduceIte,
              add_zero, Fin.sum_univ_two, gibbsKernel_apply, c, Matrix.of_apply, Fin.reduceEq,
              mul_zero, Real.exp_zero, one_mul, mul_one, p]
            rw [← mul_add (Real.exp (-β k)),
              Real.div_rpow (hf.1 0).le (hf.1 1).le,
              ← div_mul_div_comm, ← Real.div_rpow (div_pos (by norm_num) hB).le
                (div_pos (by norm_num) (mul_pos (Real.exp_pos _) hB)).le]
            congr 1; congr 1; field_simp [hB.ne', (Real.exp_pos _).ne']
          have hstep : L (k + 1) = (1 / 2 : ℝ) * L k + scheduleDiff β (k + 1) := by
            dsimp only [L]
            rw [ha_ratio, Real.log_mul (Real.rpow_pos_of_pos (div_pos (hf.1 0) (hf.1 1)) _).ne'
                (Real.rpow_pos_of_pos (Real.exp_pos _) _).ne',
              Real.log_rpow (div_pos (hf.1 0) (hf.1 1)), Real.log_rpow (Real.exp_pos _),
              Real.log_exp, scheduleDiff_succ]; ring
          have hαk := hα_ge (k + 1) (Nat.succ_pos k)
          have hm1 : min (β 0) (2 * α₀) ≤ 2 * α₀ := min_le_right _ _
          linarith
      let δ : ℝ := min (β 0) (2 * α₀)
      have hδ_pos : 0 < δ := lt_min (hβ'.1 0) (by linarith)
      let π : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦
        let raw := diagScale (symmetricAnnealedSinkhornFactors false c p p β t).a
          (gibbsKernel (β t) c) (symmetricAnnealedSinkhornFactors false c p p β t).b
        Matrix.of fun i j ↦ raw i j / l1NormMat raw
      have hrow0_ge : ∀ t, Real.exp δ / (1 + Real.exp δ) ≤ rowMarginals (π t) 0 := by
        intro t
        have hf := symmetricAnnealedSinkhornFactors_pos false c (p := p) (q := p) β
          (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) t
        have hB : 0 < (symmetricAnnealedSinkhornFactors false c p p β t).b 0 +
            (symmetricAnnealedSinkhornFactors false c p p β t).b 1 := add_pos (hf.2 0) (hf.2 1)
        let r0 := (symmetricAnnealedSinkhornFactors false c p p β t).a 0 *
          ((symmetricAnnealedSinkhornFactors false c p p β t).b 0 +
            (symmetricAnnealedSinkhornFactors false c p p β t).b 1)
        let r1 := (symmetricAnnealedSinkhornFactors false c p p β t).a 1 * Real.exp (-β t) *
          ((symmetricAnnealedSinkhornFactors false c p p β t).b 0 +
            (symmetricAnnealedSinkhornFactors false c p p β t).b 1)
        have hr0_pos : 0 < r0 := mul_pos (hf.1 0) hB
        have hr1_pos : 0 < r1 := mul_pos (mul_pos (hf.1 1) (Real.exp_pos _)) hB
        have heq_row : rowMarginals (π t) 0 = r0 / (r0 + r1) := by
          have hl1 : l1NormMat (diagScale (symmetricAnnealedSinkhornFactors false c p p β t).a
              (gibbsKernel (β t) c) (symmetricAnnealedSinkhornFactors false c p p β t).b) =
              r0 + r1 := by
            rw [l1NormMat_def, Fin.sum_univ_two]
            simp only [Fin.sum_univ_two, diagScale_apply, gibbsKernel_apply, c, Matrix.of_apply,
              ↓reduceIte, Fin.reduceEq, mul_zero, Real.exp_zero, mul_one,
              abs_of_pos (mul_pos (hf.1 0) (hf.2 _)),
              abs_of_pos (mul_pos (mul_pos (hf.1 1) (Real.exp_pos _)) (hf.2 _))]
            dsimp only [r0, r1]; ring
          dsimp only [π]; rw [rowMarginals_apply, Fin.sum_univ_two, hl1]
          simp only [Matrix.of_apply, diagScale_apply, gibbsKernel_apply, c, ↓reduceIte, mul_zero,
            Real.exp_zero, mul_one]
          dsimp only [r0]; ring
        rw [heq_row]
        have hrat : Real.exp δ ≤ r0 / r1 := by
          have hexp : Real.exp (L t) = r0 / r1 := by
            dsimp only [L, r0, r1]
            rw [Real.exp_add, Real.exp_log (div_pos (hf.1 0) (hf.1 1))]
            have hneg : Real.exp (-β t) = (Real.exp (β t))⁻¹ := Real.exp_neg (β t)
            rw [hneg]; field_simp [(hf.1 1).ne', hB.ne', (Real.exp_pos (β t)).ne']
          rw [← hexp]; exact Real.exp_le_exp.mpr (hL_ge t)
        have hmul : Real.exp δ * r1 ≤ r0 := (le_div_iff₀ hr1_pos).mp hrat
        rw [div_le_div_iff₀ (by positivity) (add_pos hr0_pos hr1_pos)]; nlinarith
      have hlim_row : Tendsto (fun k ↦ rowMarginals (π (φ k)) 0)
          atTop (𝓝 (rowMarginals πInf 0)) := by
        have hcont : Continuous fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ rowMarginals M 0 := by
          simp_rw [rowMarginals_apply]; fun_prop
        exact (hcont.continuousAt.tendsto).comp hlim
      have hge := ge_of_tendsto hlim_row (Eventually.of_forall fun k ↦ hrow0_ge (φ k))
      have hrow_p : rowMarginals πInf 0 = 1 / 2 := by
        rw [rowMarginals_apply]
        exact ((Matrix.hasMarginals_def _ _ _).mp
          ((inTransportPolytope_def _ _ _).mp hπInf_in).2).1 0
      rw [hrow_p] at hge
      have h1lt : 1 < Real.exp δ := Real.one_lt_exp_iff.mpr hδ_pos
      have hgt : (1 / 2 : ℝ) < Real.exp δ / (1 + Real.exp δ) := by
        rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
      linarith
    exact ⟨hβ_top, hα_zero⟩
  · rintro ⟨hβ_top, hα_zero⟩ m n _ _ c p q hp hq
    have hconv := symAnnealedSinkhorn_converges_ot c hp hq hβ hβ_top hα_zero
    exact ⟨hconv.2.2.1, hconv.2.2.2⟩

/-! ### Symmetric regularization path (`eq:Fprox-sym`, `main.tex:639-640`) -/

private lemma scalarKL_midpoint_ineq {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : 0 < r) :
    sKL ((x + y) / 2) r ≤ (1 / 2 : ℝ) * sKL x r + (1 / 2 : ℝ) * sKL y r := by
  let z := (x + y) / 2
  rcases (show 0 ≤ z by dsimp [z]; linarith).eq_or_lt with hz0 | hz_pos
  · have hx0 : x = 0 := by dsimp [z] at hz0; linarith
    have hy0 : y = 0 := by dsimp [z] at hz0; linarith
    simp [sKL, hx0, hy0]; ring_nf; exact le_rfl
  · have hstep : ∀ w : ℝ, 0 ≤ w →
        w * Real.log (w / r) - w * Real.log (w / z) = w * Real.log (z / r) := fun w hw ↦ by
      rcases hw.eq_or_lt with rfl | hwp; · simp
      · rw [Real.log_div hwp.ne' hr.ne', Real.log_div hwp.ne' hz_pos.ne',
          Real.log_div hz_pos.ne' hr.ne']; ring
    have hid : (1 / 2 : ℝ) * sKL x r + (1 / 2 : ℝ) * sKL y r - sKL z r =
        (1 / 2 : ℝ) * sKL x z + (1 / 2 : ℝ) * sKL y z := by
      unfold sKL
      have h1 := hstep x hx; have h2 := hstep y hy
      have hz_def : (1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y = z := by dsimp [z]; ring
      linarith [show (1 / 2 : ℝ) * (x * Real.log (z / r)) + (1 / 2 : ℝ) * (y * Real.log (z / r)) =
        z * Real.log (z / r) by rw [← mul_assoc, ← mul_assoc, ← add_mul, hz_def]]
    linarith [sKL_nonneg hx hz_pos, sKL_nonneg hy hz_pos]

/-- Existence and uniqueness of the minimizer of the symmetric regularization path objective
`symRegPathObj c p q α β` over the matrix simplex `Δ_{m × n}` (`eq:Fprox-sym`,
`main.tex:639-640`). -/
theorem symRegPathObj_exists_unique_min {m n : ℕ} [NeZero m] [NeZero n]
    (c : Matrix (Fin m) (Fin n) ℝ) {p : Fin m → ℝ} {q : Fin n → ℝ}
    (hp : InOpenSimplex p) (hq : InOpenSimplex q) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃! π, InMatSimplex π ∧ ∀ γ, InMatSimplex γ →
      symRegPathObj c p q α β π ≤ symRegPathObj c p q α β γ := by
  have hp_pos := ((inOpenSimplex_def p).mp hp).1; have hq_pos := ((inOpenSimplex_def q).mp hq).1
  have hcont : Continuous fun π : Matrix (Fin m) (Fin n) ℝ ↦ symRegPathObj c p q α β π := by
    simp_rw [symRegPathObj_def]
    have hc_mat : Continuous fun π : Matrix (Fin m) (Fin n) ℝ ↦ matInner c π := by
      simp_rw [matInner_def]; fun_prop
    have hc_row : Continuous fun π : Matrix (Fin m) (Fin n) ℝ ↦ rowMarginals π := by
      rw [continuous_pi_iff]; intro i; simp_rw [rowMarginals_apply]; fun_prop
    have hc_col : Continuous fun π : Matrix (Fin m) (Fin n) ℝ ↦ colMarginals π := by
      rw [continuous_pi_iff]; intro j; simp_rw [colMarginals_apply]; fun_prop
    exact ((hc_mat.add (continuous_const.mul ((continuous_klVec_left hp_pos).comp hc_row))).add
      (continuous_const.mul ((continuous_klVec_left hq_pos).comp hc_col))).add
      (continuous_const.mul (continuous_klMat_left refPlan_pos))
  obtain ⟨π, hπ_in, hπ_min⟩ := (isCompact_inMatSimplex m n).exists_isMinOn
    ⟨refPlan m n, refPlan_inMatSimplex m n⟩ hcont.continuousOn
  refine ⟨π, ⟨hπ_in, fun γ hγ ↦ hπ_min hγ⟩, fun γ ⟨hγ_in, hγ_min⟩ ↦ ?_⟩
  let mid : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦ (γ i j + π i j) / 2
  obtain ⟨hγ0, hγs⟩ := (inMatSimplex_def γ).mp hγ_in
  obtain ⟨hπ0, hπs⟩ := (inMatSimplex_def π).mp hπ_in
  have hmid_in : InMatSimplex mid := (inMatSimplex_def mid).mpr
    ⟨fun i j ↦ by simp only [mid, Matrix.of_apply]; linarith [hγ0 i j, hπ0 i j], by
      simp only [mid, Matrix.of_apply, add_div, Finset.sum_add_distrib, ← Finset.sum_div, hγs, hπs]
      norm_num⟩
  have hmid_lin : matInner c mid = (1 / 2 : ℝ) * matInner c γ + (1 / 2 : ℝ) * matInner c π := by
    simp only [matInner_def, mid, Matrix.of_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hmid_row : klVec (rowMarginals mid) p ≤
      (1 / 2 : ℝ) * klVec (rowMarginals γ) p + (1 / 2 : ℝ) * klVec (rowMarginals π) p := by
    simp only [klVec_def, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hr : rowMarginals mid i = (rowMarginals γ i + rowMarginals π i) / 2 := by
      simp only [rowMarginals_apply, mid, Matrix.of_apply, add_div, Finset.sum_add_distrib,
        ← Finset.sum_div]
    rw [hr]
    exact scalarKL_midpoint_ineq
      ((rowMarginals_apply γ i).symm ▸ Finset.sum_nonneg fun j _ ↦ hγ0 i j)
      ((rowMarginals_apply π i).symm ▸ Finset.sum_nonneg fun j _ ↦ hπ0 i j) (hp_pos i)
  have hmid_col : klVec (colMarginals mid) q ≤
      (1 / 2 : ℝ) * klVec (colMarginals γ) q + (1 / 2 : ℝ) * klVec (colMarginals π) q := by
    simp only [klVec_def, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hc : colMarginals mid j = (colMarginals γ j + colMarginals π j) / 2 := by
      simp only [colMarginals_apply, mid, Matrix.of_apply, add_div, Finset.sum_add_distrib,
        ← Finset.sum_div]
    rw [hc]
    exact scalarKL_midpoint_ineq
      ((colMarginals_apply γ j).symm ▸ Finset.sum_nonneg fun i _ ↦ hγ0 i j)
      ((colMarginals_apply π j).symm ▸ Finset.sum_nonneg fun i _ ↦ hπ0 i j) (hq_pos j)
  have hsupp_γ : ∀ i j, mid i j = 0 → γ i j = 0 := fun i j hm0 ↦ by
    simp only [mid, Matrix.of_apply] at hm0; linarith [hγ0 i j, hπ0 i j]
  have hsupp_π : ∀ i j, mid i j = 0 → π i j = 0 := fun i j hm0 ↦ by
    simp only [mid, Matrix.of_apply] at hm0; linarith [hγ0 i j, hπ0 i j]
  have hmid_kl : (1 / 2 : ℝ) * klMat γ (refPlan m n) + (1 / 2 : ℝ) * klMat π (refPlan m n) -
      klMat mid (refPlan m n) = (1 / 2 : ℝ) * klMat γ mid + (1 / 2 : ℝ) * klMat π mid := by
    simp only [klMat_def, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    let z := mid i j
    rcases (show 0 ≤ z by simp only [z, mid, Matrix.of_apply]; linarith [hγ0 i j, hπ0 i j]).eq_or_lt
      with hz0 | hz_pos
    · have hx0 := hsupp_γ i j hz0.symm; have hy0 := hsupp_π i j hz0.symm
      change (1 / 2 : ℝ) * (γ i j * Real.log (γ i j / refPlan m n i j) - γ i j + refPlan m n i j) +
        (1 / 2 : ℝ) * (π i j * Real.log (π i j / refPlan m n i j) - π i j + refPlan m n i j) -
        (z * Real.log (z / refPlan m n i j) - z + refPlan m n i j) =
        (1 / 2 : ℝ) * (γ i j * Real.log (γ i j / z) - γ i j + z) +
        (1 / 2 : ℝ) * (π i j * Real.log (π i j / z) - π i j + z)
      simp [hx0, hy0, ← hz0]; ring
    · have hstep : ∀ w : ℝ, 0 ≤ w → w * Real.log (w / refPlan m n i j) - w * Real.log (w / z) =
          w * Real.log (z / refPlan m n i j) := fun w hw ↦ by
        rcases hw.eq_or_lt with rfl | hwp; · simp
        · rw [Real.log_div hwp.ne' (refPlan_pos i j).ne', Real.log_div hwp.ne' hz_pos.ne',
            Real.log_div hz_pos.ne' (refPlan_pos i j).ne']; ring
      have h1 := hstep (γ i j) (hγ0 i j); have h2 := hstep (π i j) (hπ0 i j)
      have hz_def : (1 / 2 : ℝ) * γ i j + (1 / 2 : ℝ) * π i j = z := by
        simp only [z, mid, Matrix.of_apply]; ring
      change (1 / 2 : ℝ) * (γ i j * Real.log (γ i j / refPlan m n i j) - γ i j + refPlan m n i j) +
        (1 / 2 : ℝ) * (π i j * Real.log (π i j / refPlan m n i j) - π i j + refPlan m n i j) -
        (z * Real.log (z / refPlan m n i j) - z + refPlan m n i j) =
        (1 / 2 : ℝ) * (γ i j * Real.log (γ i j / z) - γ i j + z) +
        (1 / 2 : ℝ) * (π i j * Real.log (π i j / z) - π i j + z)
      linarith [show (1 / 2 : ℝ) * (γ i j * Real.log (z / refPlan m n i j)) +
          (1 / 2 : ℝ) * (π i j * Real.log (z / refPlan m n i j)) =
        z * Real.log (z / refPlan m n i j) by rw [← mul_assoc, ← mul_assoc, ← add_mul, hz_def]]
  have heq : symRegPathObj c p q α β γ = symRegPathObj c p q α β π :=
    le_antisymm (hγ_min π hπ_in) (hπ_min hγ_in)
  have hmid_ge : symRegPathObj c p q α β π ≤ symRegPathObj c p q α β mid := hπ_min hmid_in
  have hα_nn : 0 ≤ α⁻¹ := (inv_pos.mpr hα).le
  have hβ_pos : 0 < (1 / 2 : ℝ) * β⁻¹ := mul_pos (by norm_num) (inv_pos.mpr hβ)
  have hmid0 := ((inMatSimplex_def mid).mp hmid_in).1
  have hk1 := klMat_nonneg_of_support hγ0 hmid0 hsupp_γ
  have hk2 := klMat_nonneg_of_support hπ0 hmid0 hsupp_π
  have hcomb : (1 / 2 : ℝ) * β⁻¹ * klMat γ mid + (1 / 2 : ℝ) * β⁻¹ * klMat π mid ≤ 0 := by
    have h1 := mul_le_mul_of_nonneg_left hmid_row hα_nn
    have h2 := mul_le_mul_of_nonneg_left hmid_col hα_nn
    have h3 := congrArg (β⁻¹ * ·) hmid_kl
    simp only [symRegPathObj_def] at heq hmid_ge
    linarith
  exact ((klMat_eq_zero_iff_of_support hγ0 hmid0 hsupp_γ).mp (by nlinarith)).trans
    ((klMat_eq_zero_iff_of_support hπ0 hmid0 hsupp_π).mp (by nlinarith)).symm

/-- Convergence of `symmetricAnnealedSinkhornPlan false` (`alg:symmetric-annealed-sinkhorn`) to
optimal transport plans under `β_t → ∞` and `α_t → 0`. -/
theorem symAnnealedSinkhorn_plan_converges_ot {m n : ℕ} [NeZero m] [NeZero n]
    (c : Matrix (Fin m) (Fin n) ℝ) {p : Fin m → ℝ} {q : Fin n → ℝ} {β : ℕ → ℝ}
    (hp : InOpenSimplex p) (hq : InOpenSimplex q) (hβ : IsConcaveSchedule β)
    (hβ_top : Tendsto β atTop atTop) (hα_zero : Tendsto (scheduleDiff β) atTop (𝓝 0)) :
    let π := symmetricAnnealedSinkhornPlan false c p q β
    Tendsto (fun t ↦ rowMarginals (π t)) atTop (𝓝 p) ∧
    Tendsto (fun t ↦ colMarginals (π t)) atTop (𝓝 q) ∧
    (∃ (φ : ℕ → ℕ) (πInf : Matrix (Fin m) (Fin n) ℝ),
      StrictMono φ ∧ InTransportPolytope p q πInf ∧ matInner c πInf = otVal c p q ∧
      Tendsto (fun k ↦ π (φ k)) atTop (𝓝 πInf)) ∧
    (∀ (φ : ℕ → ℕ) (πInf : Matrix (Fin m) (Fin n) ℝ),
      Tendsto φ atTop atTop → Tendsto (fun k ↦ π (φ k)) atTop (𝓝 πInf) →
      InTransportPolytope p q πInf ∧ matInner c πInf = otVal c p q) := by
  have hfun : symmetricAnnealedSinkhornPlan false c p q β = fun t ↦
      let raw := diagScale (symmetricAnnealedSinkhornFactors false c p q β t).a
        (gibbsKernel (β t) c) (symmetricAnnealedSinkhornFactors false c p q β t).b
      Matrix.of fun i j ↦ raw i j / l1NormMat raw := by
    ext t i j
    rw [symmetricAnnealedSinkhornPlan_apply false c p q β t i j,
      symmetricAnnealedSinkhornRawPlan_def]; rfl
  simpa only [hfun] using symAnnealedSinkhorn_converges_ot c hp hq hβ hβ_top hα_zero

/-- Joint non-vacuity witness for Symmetric Annealed Sinkhorn standing hypotheses and
symmetric regularization path existence/uniqueness on a non-degenerate `2 × 2` problem. -/
theorem symAnnealedSinkhorn_nonvacuity :
    let c : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 2, 4]
    let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let q : Fin 2 → ℝ := ![2 / 3, 1 / 3]
    let β : ℕ → ℝ := fun t ↦ 1 + (t : ℝ)
    c 0 0 ≠ c 1 1 ∧ InOpenSimplex p ∧ InOpenSimplex q ∧ IsConcaveSchedule β ∧
      (∀ t ≥ 1, ∃! π, InMatSimplex π ∧ ∀ γ, InMatSimplex γ →
        symRegPathObj c p q (scheduleDiff β t) (β t) π ≤
          symRegPathObj c p q (scheduleDiff β t) (β t) γ) := by
  intro c p q β
  have hcne : c 0 0 ≠ c 1 1 := by simp [c]
  have hp : InOpenSimplex p := (inOpenSimplex_def p).mpr
    ⟨fun i ↦ by fin_cases i <;> norm_num [p], by simp [Fin.sum_univ_two, p]; norm_num⟩
  have hq : InOpenSimplex q := (inOpenSimplex_def q).mpr
    ⟨fun j ↦ by fin_cases j <;> norm_num [q], by simp [Fin.sum_univ_two, q]; norm_num⟩
  have hβ : IsConcaveSchedule β := (isConcaveSchedule_def β).mpr
    ⟨fun t ↦ by dsimp only [β]; positivity,
     fun a b hab ↦ by dsimp only [β]; linarith [Nat.cast_le (α := ℝ).mpr hab],
     fun t ht ↦ by
      simp only [scheduleDiff_succ, scheduleDiff_def, β, Nat.cast_sub ht,
        Nat.cast_add, Nat.cast_one]
      norm_num⟩
  refine ⟨hcne, hp, hq, hβ, fun t ht ↦ symRegPathObj_exists_unique_min c hp hq ?_ ?_⟩
  · simp only [scheduleDiff_def, β, Nat.cast_sub ht, Nat.cast_one]; norm_num
  · dsimp only [β]; positivity

end Papers.arxiv_2408_11620
