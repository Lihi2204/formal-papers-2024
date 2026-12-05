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
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# Asymptotic Debiasing and Debiased Annealed Sinkhorn

Formalization of Section 4 of Chizat (2024): asymptotic debiasing of the regularization path,
well-posedness of Debiased Annealed Sinkhorn, and optimal hypothetical polynomial annealing
exponent.

## Main declarations

* `debiasedMarginal`, `debiasedMarginal_inOpenSimplex`, `debiasedMarginal_tendsto`: debiased target
  marginal (`eq:debiasing`).
* `prop_asymptotic_debiasing`, `prop_asymptotic_debiasing_annealedSinkhorn`: first-order relaxation
  bias cancellation (`prop:asymptotic-debiasing`, `eq:debiasing-error`).
* `debiasedAnnealedSinkhornFactors_pos`, `debiasedAnnealedSinkhornPlan_pos`,
  `debiasedAnnealedSinkhornPlan_inRowFreePolytope`, `debiasedAnnealedSinkhornPlan_inMatSimplex`:
  well-posedness of Debiased Annealed Sinkhorn (`alg:debiased-annealed-sinkhorn`).
* `debiased_rate_optimal_exponent`: optimal annealing exponent `κ = 2/3` for hypothetical
  `O(α^2)` debiasing error.

## Source correspondence

* `main.tex`: Section 4 (`alg:debiased-annealed-sinkhorn`,
  `prop:asymptotic-debiasing`, `eq:debiasing`, `eq:debiasing-error`, lines 537-606).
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

private lemma l1NormVec_nonneg' {d : ℕ} (u : Fin d → ℝ) : 0 ≤ l1NormVec u := by
  rw [l1NormVec_def]; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

private lemma abs_le_l1NormVec {d : ℕ} (u : Fin d → ℝ) (i : Fin d) : |u i| ≤ l1NormVec u := by
  rw [l1NormVec_def]
  exact Finset.single_le_sum (f := fun k ↦ |u k|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)

private lemma sum_ite_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a b : ι} (hab : a ≠ b) (v₁ v₂ : ℝ) :
    ∑ x : ι, (if x = a then v₁ else if x = b then v₂ else 0) = v₁ + v₂ := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase (Finset.univ.erase a) _
      (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
  have h0 : ∑ x ∈ (Finset.univ.erase a).erase b,
      (if x = a then v₁ else if x = b then v₂ else 0) = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      simp [(Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1, (Finset.mem_erase.mp hx).1]
  simp only [↓reduceIte, hab.symm, h0, add_zero]

private lemma abs_exp_sub_one_le_two_mul_abs {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.exp x - 1| ≤ 2 * |x| := by
  rcases le_total x 0 with hx0 | hx0
  · rw [abs_of_nonpos hx0, abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hx0))]
    linarith [Real.add_one_le_exp x]
  · rw [abs_of_nonneg hx0] at hx ⊢
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hx0))]
    have hmul : (1 - x) * Real.exp x ≤ 1 := by
      calc (1 - x) * Real.exp x ≤ Real.exp (-x) * Real.exp x :=
            mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-x)]) (Real.exp_pos x).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith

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

/-! ### Section 4: Debiased target marginal and Debiased Annealed Sinkhorn -/

/-- Debiased target marginal `p̃ = Z⁻¹ exp(α u) ⊙ p` (`eq:debiasing`, `main.tex:566-567`). -/
noncomputable def debiasedMarginal {m : ℕ} (p u : Fin m → ℝ) (α : ℝ) : Fin m → ℝ :=
  fun i ↦ Real.exp (α * u i) * p i / ∑ k, Real.exp (α * u k) * p k

/-- Coordinate formula for `debiasedMarginal`. -/
@[simp]
theorem debiasedMarginal_apply {m : ℕ} (p u : Fin m → ℝ) (α : ℝ) (i : Fin m) :
    debiasedMarginal p u α i = Real.exp (α * u i) * p i / ∑ k, Real.exp (α * u k) * p k :=
  (rfl)

/-- Adding a constant shift to `u` leaves `debiasedMarginal p u α` unchanged. -/
theorem debiasedMarginal_add_const {m : ℕ} (p u : Fin m → ℝ) (α lam : ℝ) :
    debiasedMarginal p (fun i ↦ u i + lam) α = debiasedMarginal p u α := by
  ext i; simp only [debiasedMarginal_apply]
  have hfac : ∀ k, Real.exp (α * (u k + lam)) * p k =
      Real.exp (α * lam) * (Real.exp (α * u k) * p k) := fun k ↦ by
    rw [mul_add, Real.exp_add]; ring
  simp_rw [hfac, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ (Real.exp_pos (α * lam)).ne'

/-- The debiased marginal belongs to `Δ_m^*` whenever `p ∈ Δ_m^*`. -/
theorem debiasedMarginal_inOpenSimplex {m : ℕ} {p : Fin m → ℝ} (hp : InOpenSimplex p)
    (u : Fin m → ℝ) (α : ℝ) : InOpenSimplex (debiasedMarginal p u α) := by
  have := hp.neZero; have hp_pos := ((inOpenSimplex_def p).mp hp).1
  have hZ : 0 < ∑ k, Real.exp (α * u k) * p k :=
    Finset.sum_pos (fun k _ ↦ mul_pos (Real.exp_pos _) (hp_pos k)) Finset.univ_nonempty
  refine (inOpenSimplex_def _).mpr ⟨fun i ↦ ?_, ?_⟩
  · rw [debiasedMarginal_apply]; exact div_pos (mul_pos (Real.exp_pos _) (hp_pos i)) hZ
  · simp_rw [debiasedMarginal_apply, ← Finset.sum_div]; exact div_self hZ.ne'

/-- As `α_t → 0` and `u_t` converges up to constant shifts to `uInf`, the debiased target marginal
`debiasedMarginal p (u t) (α t)` converges to `p`. -/
theorem debiasedMarginal_tendsto {m : ℕ} [NeZero m] {p : Fin m → ℝ} (hp : InOpenSimplex p)
    {u : ℕ → Fin m → ℝ} {uInf : Fin m → ℝ} {α : ℕ → ℝ} (hα : Tendsto α atTop (𝓝 0))
    (hu : ∃ lam : ℕ → ℝ,
      Tendsto (fun t ↦ supNormVec (fun i ↦ u t i + lam t - uInf i)) atTop (𝓝 0)) :
    Tendsto (fun t ↦ debiasedMarginal p (u t) (α t)) atTop (𝓝 p) := by
  obtain ⟨lam, hlam⟩ := hu
  rw [show (fun t ↦ debiasedMarginal p (u t) (α t)) =
      fun t ↦ debiasedMarginal p (fun i ↦ u t i + lam t) (α t) from
    funext fun t ↦ (debiasedMarginal_add_const p (u t) (α t) (lam t)).symm, tendsto_pi_nhds]
  have hu_coord : ∀ i, Tendsto (fun t ↦ u t i + lam t) atTop (𝓝 (uInf i)) := fun i ↦ by
    rw [Metric.tendsto_atTop] at hlam ⊢; intro ε hε
    obtain ⟨N, hN⟩ := hlam ε hε; refine ⟨N, fun t ht ↦ ?_⟩
    have hlt := hN t ht; rw [Real.dist_eq, sub_zero, abs_of_nonneg (supNormVec_nonneg _)] at hlt
    exact (Real.dist_eq _ _).symm ▸
      lt_of_le_of_lt (abs_le_supNormVec (fun k ↦ u t k + lam t - uInf k) i) hlt
  have hterm : ∀ i, Tendsto (fun t ↦ Real.exp (α t * (u t i + lam t)) * p i) atTop (𝓝 (p i)) :=
    fun i ↦ by
      simpa only [Function.comp_def, Real.exp_zero, one_mul] using
        ((Real.continuous_exp.tendsto 0).comp
          (by simpa only [zero_mul] using hα.mul (hu_coord i))).mul_const (p i)
  have hden : Tendsto (fun t ↦ ∑ k, Real.exp (α t * (u t k + lam t)) * p k) atTop (𝓝 1) := by
    rw [← ((inOpenSimplex_def p).mp hp).2]; exact tendsto_finsetSum Finset.univ fun k _ ↦ hterm k
  intro i
  simpa only [debiasedMarginal_apply, div_one] using
    (show Tendsto (fun t ↦ (Real.exp (α t * (u t i + lam t)) * p i) /
        ∑ k, Real.exp (α t * (u t k + lam t)) * p k) atTop (𝓝 (p i / 1)) from
      (hterm i).div hden one_ne_zero)

/-- Strict positivity of Debiased Annealed Sinkhorn scaling factors
(`alg:debiased-annealed-sinkhorn`, `main.tex:544-559`). -/
theorem debiasedAnnealedSinkhornFactors_pos {m n : ℕ} [NeZero m] [NeZero n]
    (c : Matrix (Fin m) (Fin n) ℝ) {p : Fin m → ℝ} {q : Fin n → ℝ} (β : ℕ → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j) (t : ℕ) :
    (∀ i, 0 < (debiasedAnnealedSinkhornFactors c p q β t).a i) ∧
      (∀ j, 0 < (debiasedAnnealedSinkhornFactors c p q β t).b j) := by
  induction t with
  | zero => simp [debiasedAnnealedSinkhornFactors_zero, zero_lt_one]
  | succ t ih =>
    have ha : ∀ i, 0 < (debiasedAnnealedSinkhornFactors c p q β (t + 1)).a i := fun i ↦ by
      rw [debiasedAnnealedSinkhornFactors_succ_a]
      exact div_pos (mul_pos (Real.rpow_pos_of_pos (ih.1 i) _) (hp i))
        (sum_gibbs_row_pos' _ _ ih.2 i)
    exact ⟨ha, fun j ↦ by
      rw [debiasedAnnealedSinkhornFactors_succ_b]
      exact div_pos (hq j) (sum_gibbs_col_pos' _ _ ha j)⟩

/-- Strict entrywise positivity of Debiased Annealed Sinkhorn plans. -/
theorem debiasedAnnealedSinkhornPlan_pos {m n : ℕ} [NeZero m] [NeZero n]
    (c : Matrix (Fin m) (Fin n) ℝ) {p : Fin m → ℝ} {q : Fin n → ℝ} (β : ℕ → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j) (t : ℕ) (i : Fin m) (j : Fin n) :
    0 < debiasedAnnealedSinkhornPlan c p q β t i j := by
  have hf := debiasedAnnealedSinkhornFactors_pos c β hp hq t
  rw [debiasedAnnealedSinkhornPlan_def, diagScale_apply]
  exact mul_pos (mul_pos (hf.1 i) (gibbsKernel_pos' _ _ _ _)) (hf.2 j)

/-- For every `t ≥ 1`, Debiased Annealed Sinkhorn iterates belong to `Γ(*, q)`. -/
theorem debiasedAnnealedSinkhornPlan_inRowFreePolytope {m n : ℕ} [NeZero m] [NeZero n]
    (c : Matrix (Fin m) (Fin n) ℝ) {p : Fin m → ℝ} {q : Fin n → ℝ} (β : ℕ → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j) {t : ℕ} (ht : 1 ≤ t) :
    InRowFreePolytope q (debiasedAnnealedSinkhornPlan c p q β t) := by
  refine (inRowFreePolytope_def _ _).mpr
    ⟨fun i j ↦ (debiasedAnnealedSinkhornPlan_pos c β hp hq t i j).le, fun j ↦ ?_⟩
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  rw [Nat.succ_eq_add_one]
  have ha := (debiasedAnnealedSinkhornFactors_pos c β hp hq (s + 1)).1
  rw [colMarginals_apply, show ∑ i, debiasedAnnealedSinkhornPlan c p q β (s + 1) i j =
      (∑ i, gibbsKernel (β (s + 1)) c i j *
        (debiasedAnnealedSinkhornFactors c p q β (s + 1)).a i) *
        (debiasedAnnealedSinkhornFactors c p q β (s + 1)).b j from by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [debiasedAnnealedSinkhornPlan_def, diagScale_apply]; ring]
  rw [debiasedAnnealedSinkhornFactors_succ_b]
  exact mul_div_cancel₀ _ (sum_gibbs_col_pos' (β (s + 1)) c ha j).ne'

/-- For `t ≥ 1`, Debiased Annealed Sinkhorn iterates lie in the matrix simplex `Δ_{m × n}`. -/
theorem debiasedAnnealedSinkhornPlan_inMatSimplex {m n : ℕ} [NeZero m] [NeZero n]
    (c : Matrix (Fin m) (Fin n) ℝ) {p : Fin m → ℝ} {q : Fin n → ℝ} (β : ℕ → ℝ)
    (hp : ∀ i, 0 < p i) (hq : InOpenSimplex q) {t : ℕ} (ht : 1 ≤ t) :
    InMatSimplex (debiasedAnnealedSinkhornPlan c p q β t) :=
  (debiasedAnnealedSinkhornPlan_inRowFreePolytope c β hp ((inOpenSimplex_def q).mp hq).1
    ht).inMatSimplex hq.inSimplex

/-- Optimal annealing exponent remark (`main.tex:598-602`): balancing `t^{-κ}` against `t^{2(κ-1)}`
for `κ ∈ (0, 1)` minimizes `max (-κ) (2 * (κ - 1))` at `κ = 2 / 3` with value `-2 / 3`. -/
theorem debiased_rate_optimal_exponent (κ : ℝ) :
    -(2 / 3 : ℝ) ≤ max (-κ) (2 * (κ - 1)) ∧
      (max (-κ) (2 * (κ - 1)) = -(2 / 3 : ℝ) ↔ κ = 2 / 3) := by
  refine ⟨?_, ⟨fun heq ↦ ?_, fun hκeq ↦ by rw [hκeq]; norm_num⟩⟩
  · rcases le_total κ (2 / 3) with hle | hge
    · exact le_trans (by linarith) (le_max_left _ _)
    · exact le_trans (by linarith) (le_max_right _ _)
  · linarith [heq ▸ le_max_left (-κ) (2 * (κ - 1)), heq ▸ le_max_right (-κ) (2 * (κ - 1))]

/-! ### Primal-dual optimality of regularization path minimizers -/

private lemma sKL_sub_le {a b r : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hr : 0 < r) :
    sKL a r - sKL b r ≤ (a - b) * Real.log (a / r) := by
  have hid : sKL a r - sKL b r = (a - b) * Real.log (a / r) - sKL b a := by
    unfold sKL; rcases hb.eq_or_lt with rfl | hbp
    · simp
    · rw [Real.log_div ha.ne' hr.ne', Real.log_div hbp.ne' hr.ne',
      Real.log_div hbp.ne' ha.ne']; ring
  linarith [sKL_nonneg hb ha]

private lemma hasDerivAt_sKL {x r : ℝ} (hx : 0 < x) (hr : 0 < r) :
    HasDerivAt (fun t ↦ sKL t r) (Real.log (x / r)) x := by
  have hd_log : HasDerivAt (fun t ↦ Real.log (t / r)) (1 / x) x := by
    have hcomp := (Real.hasDerivAt_log (div_pos hx hr).ne').comp x
      ((hasDerivAt_id' x).div_const r)
    exact hcomp.congr_deriv (by field_simp [hx.ne', hr.ne'])
  have hd_mul : HasDerivAt (fun t ↦ t * Real.log (t / r)) (Real.log (x / r) + 1) x :=
    ((hasDerivAt_id' x).mul hd_log).congr_deriv (by simp [hx.ne'])
  exact ((hd_mul.sub (hasDerivAt_id' x)).add_const r).congr_deriv (by ring)

private def pertMat {m n : ℕ} (π : Matrix (Fin m) (Fin n) ℝ)
    (i₁ i₂ : Fin m) (j₀ : Fin n) (θ : ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    π i j + if j = j₀ then (if i = i₁ then θ else if i = i₂ then -θ else 0) else 0

private lemma pertMat_rowMarginals {m n : ℕ} (π : Matrix (Fin m) (Fin n) ℝ)
    (i₁ i₂ : Fin m) (j₀ : Fin n) (θ : ℝ) (i : Fin m) :
    rowMarginals (pertMat π i₁ i₂ j₀ θ) i =
      rowMarginals π i + if i = i₁ then θ else if i = i₂ then -θ else 0 := by
  simp only [rowMarginals_apply, pertMat, Matrix.of_apply, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma pertMat_colMarginals {m n : ℕ} (π : Matrix (Fin m) (Fin n) ℝ)
    {i₁ i₂ : Fin m} (hne : i₁ ≠ i₂) (j₀ : Fin n) (θ : ℝ) (j : Fin n) :
    colMarginals (pertMat π i₁ i₂ j₀ θ) j = colMarginals π j := by
  simp only [colMarginals_apply, pertMat, Matrix.of_apply, Finset.sum_add_distrib]
  by_cases hj : j = j₀
  · simp [hj, sum_ite_two hne]
  · simp [hj]

private lemma pertMat_matInner {m n : ℕ} (c π : Matrix (Fin m) (Fin n) ℝ)
    {i₁ i₂ : Fin m} (hne : i₁ ≠ i₂) (j₀ : Fin n) (θ : ℝ) :
    matInner c (pertMat π i₁ i₂ j₀ θ) = matInner c π + θ * (c i₁ j₀ - c i₂ j₀) := by
  simp only [matInner_def, pertMat, Matrix.of_apply, mul_add, Finset.sum_add_distrib,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [show (∑ i, if i = i₁ then c i j₀ * θ else if i = i₂ then c i j₀ * -θ else 0) =
      ∑ i, if i = i₁ then c i₁ j₀ * θ else if i = i₂ then -(c i₂ j₀ * θ) else 0 from
    Finset.sum_congr rfl fun i _ ↦ by split_ifs with h1 h2 <;> simp_all]
  rw [sum_ite_two hne]; ring

private lemma pertMat_klVec_sub {m n : ℕ} (π : Matrix (Fin m) (Fin n) ℝ) (p : Fin m → ℝ)
    {i₁ i₂ : Fin m} (hne : i₁ ≠ i₂) (j₀ : Fin n) (θ : ℝ) :
    klVec (rowMarginals (pertMat π i₁ i₂ j₀ θ)) p - klVec (rowMarginals π) p =
      (sKL (rowMarginals π i₁ + θ) (p i₁) - sKL (rowMarginals π i₁) (p i₁)) +
        (sKL (rowMarginals π i₂ - θ) (p i₂) - sKL (rowMarginals π i₂) (p i₂)) := by
  rw [klVec_def, klVec_def, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun i _ ↦ show
      (rowMarginals (pertMat π i₁ i₂ j₀ θ) i *
          Real.log (rowMarginals (pertMat π i₁ i₂ j₀ θ) i / p i) -
          rowMarginals (pertMat π i₁ i₂ j₀ θ) i + p i) -
        (rowMarginals π i * Real.log (rowMarginals π i / p i) - rowMarginals π i + p i) =
      if i = i₁ then sKL (rowMarginals π i₁ + θ) (p i₁) - sKL (rowMarginals π i₁) (p i₁)
      else if i = i₂ then sKL (rowMarginals π i₂ - θ) (p i₂) - sKL (rowMarginals π i₂) (p i₂)
      else 0 from by
    rw [pertMat_rowMarginals]; split_ifs with h1 h2
    · subst h1; rfl
    · subst h2; simp [sub_eq_add_neg, sKL]
    · simp]
  exact sum_ite_two hne _ _

private lemma pertMat_klMat_sub {m n : ℕ} (π γ : Matrix (Fin m) (Fin n) ℝ)
    {i₁ i₂ : Fin m} (hne : i₁ ≠ i₂) (j₀ : Fin n) (θ : ℝ) :
    klMat (pertMat π i₁ i₂ j₀ θ) γ - klMat π γ =
      (sKL (π i₁ j₀ + θ) (γ i₁ j₀) - sKL (π i₁ j₀) (γ i₁ j₀)) +
        (sKL (π i₂ j₀ - θ) (γ i₂ j₀) - sKL (π i₂ j₀) (γ i₂ j₀)) := by
  rw [klMat_def, klMat_def, ← Finset.sum_sub_distrib]
  have hrow : ∀ i,
      (∑ j, (pertMat π i₁ i₂ j₀ θ i j * Real.log (pertMat π i₁ i₂ j₀ θ i j / γ i j) -
          pertMat π i₁ i₂ j₀ θ i j + γ i j)) -
        (∑ j, (π i j * Real.log (π i j / γ i j) - π i j + γ i j)) =
      if i = i₁ then sKL (π i₁ j₀ + θ) (γ i₁ j₀) - sKL (π i₁ j₀) (γ i₁ j₀)
      else if i = i₂ then sKL (π i₂ j₀ - θ) (γ i₂ j₀) - sKL (π i₂ j₀) (γ i₂ j₀) else 0 :=
    fun i ↦ by
      rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun j _ ↦ show
        (pertMat π i₁ i₂ j₀ θ i j * Real.log (pertMat π i₁ i₂ j₀ θ i j / γ i j) -
            pertMat π i₁ i₂ j₀ θ i j + γ i j) -
          (π i j * Real.log (π i j / γ i j) - π i j + γ i j) =
        if j = j₀ then (if i = i₁ then sKL (π i₁ j₀ + θ) (γ i₁ j₀) - sKL (π i₁ j₀) (γ i₁ j₀)
          else if i = i₂ then sKL (π i₂ j₀ - θ) (γ i₂ j₀) - sKL (π i₂ j₀) (γ i₂ j₀) else 0)
        else 0 from by
          by_cases hj : j = j₀
          · subst hj; simp only [pertMat, Matrix.of_apply, ↓reduceIte]
            split_ifs with h1 h2
            · subst h1; rfl
            · subst h2; simp [sub_eq_add_neg, sKL]
            · simp
          · simp [pertMat, hj]]
      simp
  simp_rw [hrow]; exact sum_ite_two hne _ _

private lemma regPath_minimizer_pos {m n : ℕ} [NeZero m] [NeZero n]
    {c : Matrix (Fin m) (Fin n) ℝ} {p : Fin m → ℝ} {q : Fin n → ℝ}
    {α β : ℝ} {π : Matrix (Fin m) (Fin n) ℝ}
    (hp : InOpenSimplex p) (hq : InOpenSimplex q) (hα : 0 < α) (hβ : 0 < β)
    (hπ : InRowFreePolytope q π)
    (hmin : ∀ γ, InRowFreePolytope q γ → regPathObj c p α β π ≤ regPathObj c p α β γ) :
    ∀ i j, 0 < π i j := by
  obtain ⟨hπ0, hπcol⟩ := (inRowFreePolytope_def q π).mp hπ
  have hp_pos := ((inOpenSimplex_def p).mp hp).1; have hq_pos := ((inOpenSimplex_def q).mp hq).1
  intro i₀ j₀; by_contra hnot
  have hπ0_eq : π i₀ j₀ = 0 := le_antisymm (not_lt.mp hnot) (hπ0 i₀ j₀)
  have hex : ∃ i₁ : Fin m, 0 < π i₁ j₀ := by
    by_contra hall; push Not at hall
    have hsum0 : ∑ i, π i j₀ = 0 := Finset.sum_eq_zero fun i _ ↦ le_antisymm (hall i) (hπ0 i j₀)
    have hcol := hπcol j₀; rw [colMarginals_apply, hsum0] at hcol; linarith [hq_pos j₀]
  obtain ⟨i₁, hi₁_pos⟩ := hex; have hne : i₀ ≠ i₁ := fun h ↦ by subst h; linarith
  let r₀ := rowMarginals π i₀; let r₁ := rowMarginals π i₁; let ref := refPlan m n i₀ j₀
  have hr₀_nn : 0 ≤ r₀ := by
    rw [show r₀ = ∑ j, π i₀ j from rowMarginals_apply π i₀]
    exact Finset.sum_nonneg fun j _ ↦ hπ0 i₀ j
  have hr₁_ge : π i₁ j₀ ≤ r₁ := by
    rw [show r₁ = ∑ j, π i₁ j from rowMarginals_apply π i₁]
    exact Finset.single_le_sum (fun j _ ↦ hπ0 i₁ j) (Finset.mem_univ j₀)
  have hr₁_pos : 0 < r₁ := lt_of_lt_of_le hi₁_pos hr₁_ge
  have href_pos : 0 < ref := refPlan_pos i₀ j₀
  let M : ℝ := |c i₀ j₀ - c i₁ j₀| +
    α⁻¹ * (|Real.log ((r₀ + 1) / p i₀)| + |Real.log ((r₁ / 2) / p i₁)|) +
    β⁻¹ * |Real.log ((π i₁ j₀ / 2) / ref)| + 1
  let θ : ℝ := min (π i₁ j₀ / 2) (min 1 (ref * Real.exp (-β * M)))
  have hθ_pos : 0 < θ :=
    lt_min (half_pos hi₁_pos) (lt_min one_pos (mul_pos href_pos (Real.exp_pos _)))
  have hθ_half : θ ≤ π i₁ j₀ / 2 := min_le_left _ _
  have hθ_one : θ ≤ 1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hθ_exp : θ ≤ ref * Real.exp (-β * M) := le_trans (min_le_right _ _) (min_le_right _ _)
  let γ := pertMat π i₀ i₁ j₀ θ
  have hγ_in : InRowFreePolytope q γ := (inRowFreePolytope_def q γ).mpr
    ⟨fun i j ↦ by simp only [γ, pertMat, Matrix.of_apply]; split_ifs <;> subst_vars <;>
        linarith [hπ0 i j],
     fun j ↦ (pertMat_colMarginals π hne j₀ θ j).trans (hπcol j)⟩
  have h1 := sKL_sub_le (a := r₀ + θ) (b := r₀) (by linarith) hr₀_nn (hp_pos i₀)
  have h2 := sKL_sub_le (a := r₁ - θ) (b := r₁) (by linarith) hr₁_pos.le (hp_pos i₁)
  have h3 := sKL_sub_le (a := θ) (b := 0) hθ_pos le_rfl href_pos
  have h4 := sKL_sub_le (a := π i₁ j₀ - θ) (b := π i₁ j₀) (by linarith) hi₁_pos.le href_pos
  have hlog1 : Real.log ((r₀ + θ) / p i₀) ≤ Real.log ((r₀ + 1) / p i₀) :=
    Real.log_le_log (div_pos (by linarith) (hp_pos i₀))
      (div_le_div_of_nonneg_right (by linarith) (hp_pos i₀).le)
  have hlog2 : Real.log ((r₁ / 2) / p i₁) ≤ Real.log ((r₁ - θ) / p i₁) :=
    Real.log_le_log (div_pos (half_pos hr₁_pos) (hp_pos i₁))
      (div_le_div_of_nonneg_right (by linarith) (hp_pos i₁).le)
  have hlog4 : Real.log ((π i₁ j₀ / 2) / ref) ≤ Real.log ((π i₁ j₀ - θ) / ref) :=
    Real.log_le_log (div_pos (half_pos hi₁_pos) href_pos)
      (div_le_div_of_nonneg_right (by linarith) href_pos.le)
  have hβ_log : β⁻¹ * Real.log (θ / ref) ≤ -M := by
    have hdiv_le : θ / ref ≤ Real.exp (-β * M) := (div_le_iff₀ href_pos).mpr (by linarith)
    have hlog_θ : Real.log (θ / ref) ≤ -β * M := by
      simpa only [Real.log_exp] using Real.log_le_log (div_pos hθ_pos href_pos) hdiv_le
    have := mul_le_mul_of_nonneg_left hlog_θ (inv_pos.mpr hβ).le
    rwa [show β⁻¹ * (-β * M) = -M from by field_simp [hβ.ne']] at this
  have hdiff_mat := pertMat_matInner c π hne j₀ θ
  have hdiff_v := pertMat_klVec_sub π p hne j₀ θ
  have hdiff_m := pertMat_klMat_sub π (refPlan m n) hne j₀ θ
  rw [hπ0_eq, zero_add, show refPlan m n i₁ j₀ = ref by simp [ref, refPlan_apply]] at hdiff_m
  have hkv : klVec (rowMarginals γ) p - klVec (rowMarginals π) p ≤
      θ * (|Real.log ((r₀ + 1) / p i₀)| + |Real.log ((r₁ / 2) / p i₁)|) := by
    have ha := mul_le_mul_of_nonneg_left hlog1 hθ_pos.le
    have hb := mul_le_mul_of_nonneg_left hlog2 hθ_pos.le
    have hc := mul_le_mul_of_nonneg_left (show Real.log ((r₀ + 1) / p i₀) -
      Real.log ((r₁ / 2) / p i₁) ≤ |Real.log ((r₀ + 1) / p i₀)| + |Real.log ((r₁ / 2) / p i₁)|
      by linarith [le_abs_self (Real.log ((r₀ + 1) / p i₀)),
        neg_abs_le (Real.log ((r₁ / 2) / p i₁))]) hθ_pos.le
    dsimp only [γ, r₀, r₁] at h1 h2 hdiff_v ⊢; linarith
  have hkm : β⁻¹ * (klMat γ (refPlan m n) - klMat π (refPlan m n)) ≤
      θ * (-M + β⁻¹ * |Real.log ((π i₁ j₀ / 2) / ref)|) := by
    have ha := mul_le_mul_of_nonneg_left hlog4 hθ_pos.le
    have hb : klMat γ (refPlan m n) - klMat π (refPlan m n) ≤
        θ * (Real.log (θ / ref) - Real.log ((π i₁ j₀ / 2) / ref)) := by
      dsimp only [γ, ref] at h3 h4 hdiff_m ⊢; linarith
    have hc := mul_le_mul_of_nonneg_left hb (inv_pos.mpr hβ).le
    have hd := mul_le_mul_of_nonneg_left (show β⁻¹ * (Real.log (θ / ref) -
      Real.log ((π i₁ j₀ / 2) / ref)) ≤ -M + β⁻¹ * |Real.log ((π i₁ j₀ / 2) / ref)| by
      rw [mul_sub]; linarith [mul_le_mul_of_nonneg_left
        (neg_abs_le (Real.log ((π i₁ j₀ / 2) / ref))) (inv_pos.mpr hβ).le]) hθ_pos.le
    linarith
  have hmin_γ := hmin γ hγ_in; rw [regPathObj_def, regPathObj_def] at hmin_γ
  have hkv' := mul_le_mul_of_nonneg_left hkv (inv_pos.mpr hα).le
  have hmat' : matInner c γ - matInner c π ≤ θ * |c i₀ j₀ - c i₁ j₀| := by
    rw [show matInner c γ - matInner c π = θ * (c i₀ j₀ - c i₁ j₀) from by linarith]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) hθ_pos.le
  dsimp only [M] at hkm; linarith

private lemma regPath_minimizer_primal_dual {m n : ℕ} [NeZero m] [NeZero n]
    {c : Matrix (Fin m) (Fin n) ℝ} {p : Fin m → ℝ} {q : Fin n → ℝ}
    {α β : ℝ} {π : Matrix (Fin m) (Fin n) ℝ}
    (hp : InOpenSimplex p) (hq : InOpenSimplex q) (hα : 0 < α) (hβ : 0 < β)
    (hπ : InRowFreePolytope q π)
    (hmin : ∀ γ, InRowFreePolytope q γ → regPathObj c p α β π ≤ regPathObj c p α β γ) :
    ∃ (a : Fin m → ℝ) (b : Fin n → ℝ), (∀ i, 0 < a i) ∧ (∀ j, 0 < b j) ∧
      π = diagScale a (gibbsKernel β c) b ∧
      ∀ i, rowMarginals π i = Real.exp (-α * (β⁻¹ * Real.log ((m : ℝ) * a i))) * p i := by
  have hπ_pos : ∀ i j, 0 < π i j := regPath_minimizer_pos hp hq hα hβ hπ hmin
  have hp_pos := ((inOpenSimplex_def p).mp hp).1
  have hrow_pos : ∀ i, 0 < rowMarginals π i := fun i ↦ by
    rw [rowMarginals_apply]; exact Finset.sum_pos (fun j _ ↦ hπ_pos i j) Finset.univ_nonempty
  obtain ⟨-, hπcol⟩ := (inRowFreePolytope_def q π).mp hπ
  have hfoc : ∀ (i₁ i₂ : Fin m) (j : Fin n),
      c i₁ j + α⁻¹ * Real.log (rowMarginals π i₁ / p i₁) +
          β⁻¹ * Real.log (π i₁ j / refPlan m n i₁ j) =
        c i₂ j + α⁻¹ * Real.log (rowMarginals π i₂ / p i₂) +
          β⁻¹ * Real.log (π i₂ j / refPlan m n i₂ j) := by
    intro i₁ i₂ j; by_cases hne : i₁ = i₂; · subst hne; rfl
    let γ : ℝ → Matrix (Fin m) (Fin n) ℝ := fun θ ↦ pertMat π i₁ i₂ j θ
    have hloc : IsLocalMin (fun θ ↦ regPathObj c p α β (γ θ)) 0 := by
      let r := min (π i₁ j) (π i₂ j); have hr : 0 < r := lt_min (hπ_pos i₁ j) (hπ_pos i₂ j)
      refine Filter.Eventually.mono (Ioo_mem_nhds (neg_lt_zero.mpr hr) hr) fun θ hθ ↦ ?_
      dsimp only
      rw [show γ 0 = π by ext i j'; simp [γ, pertMat]]
      have hle1 : r ≤ π i₁ j := min_le_left _ _
      have hle2 : r ≤ π i₂ j := min_le_right _ _
      exact hmin (γ θ) ((inRowFreePolytope_def q (γ θ)).mpr
        ⟨fun i j' ↦ by
          simp only [γ, pertMat, Matrix.of_apply]; split_ifs <;> subst_vars <;>
            linarith [hθ.1, hθ.2, hπ_pos i j'],
         fun j' ↦ (pertMat_colMarginals π hne j θ j').trans (hπcol j')⟩)
    have hd_shift : ∀ {x r : ℝ}, 0 < x → 0 < r →
        HasDerivAt (fun θ ↦ sKL (x + θ) r) (Real.log (x / r)) 0 ∧
        HasDerivAt (fun θ ↦ sKL (x - θ) r) (-Real.log (x / r)) 0 := fun {x r} hx hr ↦
      ⟨((show HasDerivAt (fun t ↦ sKL t r) (Real.log (x / r)) (x + 0) by
          simpa only [add_zero] using hasDerivAt_sKL hx hr).comp 0
          ((hasDerivAt_id' (0 : ℝ)).const_add x)).congr_deriv (by ring),
       ((show HasDerivAt (fun t ↦ sKL t r) (Real.log (x / r)) (x - 0) by
          simpa only [sub_zero] using hasDerivAt_sKL hx hr).comp 0
          ((hasDerivAt_id' (0 : ℝ)).const_sub x)).congr_deriv (by ring)⟩
    have hd_mat : HasDerivAt (fun θ ↦ matInner c (γ θ)) (c i₁ j - c i₂ j) 0 := by
      rw [show (fun θ ↦ matInner c (γ θ)) = fun θ ↦ matInner c π + θ * (c i₁ j - c i₂ j) from
        funext fun θ ↦ pertMat_matInner c π hne j θ]
      exact (((hasDerivAt_id' (0 : ℝ)).mul_const _).const_add _).congr_deriv (by ring)
    have hd_klVec : HasDerivAt (fun θ ↦ klVec (rowMarginals (γ θ)) p)
        (Real.log (rowMarginals π i₁ / p i₁) - Real.log (rowMarginals π i₂ / p i₂)) 0 := by
      rw [show (fun θ ↦ klVec (rowMarginals (γ θ)) p) = fun θ ↦ klVec (rowMarginals π) p +
          ((sKL (rowMarginals π i₁ + θ) (p i₁) - sKL (rowMarginals π i₁) (p i₁)) +
           (sKL (rowMarginals π i₂ - θ) (p i₂) - sKL (rowMarginals π i₂) (p i₂))) from
        funext fun θ ↦ by linarith [pertMat_klVec_sub π p hne j θ]]
      exact (((((hd_shift (hrow_pos i₁) (hp_pos i₁)).1.sub_const _).add
        ((hd_shift (hrow_pos i₂) (hp_pos i₂)).2.sub_const _)).const_add _)).congr_deriv (by ring)
    have hd_klMat : HasDerivAt (fun θ ↦ klMat (γ θ) (refPlan m n))
        (Real.log (π i₁ j / refPlan m n i₁ j) - Real.log (π i₂ j / refPlan m n i₂ j)) 0 := by
      rw [show (fun θ ↦ klMat (γ θ) (refPlan m n)) = fun θ ↦ klMat π (refPlan m n) +
          ((sKL (π i₁ j + θ) (refPlan m n i₁ j) - sKL (π i₁ j) (refPlan m n i₁ j)) +
           (sKL (π i₂ j - θ) (refPlan m n i₂ j) - sKL (π i₂ j) (refPlan m n i₂ j))) from
        funext fun θ ↦ by linarith [pertMat_klMat_sub π (refPlan m n) hne j θ]]
      exact (((((hd_shift (hπ_pos i₁ j) (refPlan_pos i₁ j)).1.sub_const _).add
        ((hd_shift (hπ_pos i₂ j) (refPlan_pos i₂ j)).2.sub_const _)).const_add _)).congr_deriv
        (by ring)
    have hd_tot : HasDerivAt (fun θ ↦ regPathObj c p α β (γ θ))
        ((c i₁ j - c i₂ j) + α⁻¹ * (Real.log (rowMarginals π i₁ / p i₁) -
          Real.log (rowMarginals π i₂ / p i₂)) +
          β⁻¹ * (Real.log (π i₁ j / refPlan m n i₁ j) -
            Real.log (π i₂ j / refPlan m n i₂ j))) 0 := by
      simp_rw [regPathObj_def]
      exact (hd_mat.add (hd_klVec.const_mul α⁻¹)).add (hd_klMat.const_mul β⁻¹)
    linarith [hloc.hasDerivAt_eq_zero hd_tot]
  let i₀ : Fin m := ⟨0, NeZero.pos m⟩
  let u : Fin m → ℝ := fun i ↦ -α⁻¹ * Real.log (rowMarginals π i / p i)
  let v : Fin n → ℝ := fun j ↦ c i₀ j + α⁻¹ * Real.log (rowMarginals π i₀ / p i₀) +
    β⁻¹ * Real.log (π i₀ j / refPlan m n i₀ j)
  let a : Fin m → ℝ := fun i ↦ (m : ℝ)⁻¹ * Real.exp (β * u i)
  let b : Fin n → ℝ := fun j ↦ (n : ℝ)⁻¹ * Real.exp (β * v j)
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  refine ⟨a, b, fun i ↦ mul_pos (inv_pos.mpr hm) (Real.exp_pos _),
    fun j ↦ mul_pos (inv_pos.mpr hn) (Real.exp_pos _), ?_, fun i ↦ ?_⟩
  · ext i j; rw [diagScale_apply, gibbsKernel_apply]
    have hlog : Real.log (π i j / refPlan m n i j) = β * (u i + v j - c i j) := by
      have := congrArg (β * ·) (show β⁻¹ * Real.log (π i j / refPlan m n i j) = u i + v j - c i j
        by have := hfoc i i₀ j; dsimp only [u, v]; linarith)
      rwa [← mul_assoc, mul_inv_cancel₀ hβ.ne', one_mul] at this
    have hπij : π i j = refPlan m n i j * Real.exp (β * (u i + v j - c i j)) :=
      ((div_eq_iff (refPlan_pos i j).ne').mp (by
        rw [← hlog, Real.exp_log (div_pos (hπ_pos i j) (refPlan_pos i j))])).trans (mul_comm _ _)
    rw [hπij, refPlan_apply]; dsimp only [a, b]
    rw [show β * (u i + v j - c i j) = β * u i + (-β * c i j) + β * v j by ring,
      Real.exp_add, Real.exp_add]; field_simp [hm.ne', hn.ne']
  · have hu_eq : β⁻¹ * Real.log ((m : ℝ) * a i) = u i := by
      dsimp only [a]
      rw [← mul_assoc, mul_inv_cancel₀ hm.ne', one_mul, Real.log_exp, ← mul_assoc,
        inv_mul_cancel₀ hβ.ne', one_mul]
    rw [hu_eq]; dsimp only [u]
    rw [show -α * (-α⁻¹ * Real.log (rowMarginals π i / p i)) =
        Real.log (rowMarginals π i / p i) from by field_simp [hα.ne'],
      Real.exp_log (div_pos (hrow_pos i) (hp_pos i)), div_mul_cancel₀ _ (hp_pos i).ne']

/-! ### Proposition `prop:asymptotic-debiasing` (`main.tex:564-590`) -/

private lemma shiftOscSemiNorm_exists_shift {m n : ℕ} [NeZero m] [NeZero n]
    (u : Fin m → ℝ) (v : Fin n → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ lam : ℝ, supNormVec (fun i ↦ u i - lam) ≤ shiftOscSemiNorm u v + ε := by
  obtain ⟨r, ⟨lam, rfl⟩, hr⟩ := Real.lt_sInf_add_pos (⟨_, 0, rfl⟩ :
    { r : ℝ | ∃ lam : ℝ,
      r = supNormVec (fun i ↦ u i - lam) + supNormVec (fun j ↦ v j + lam) }.Nonempty) hε
  rw [← shiftOscSemiNorm_def] at hr
  exact ⟨lam, by linarith [supNormVec_nonneg (fun j ↦ v j + lam)]⟩

/-- Asymptotic debiasing of the regularization path (`prop:asymptotic-debiasing`, part 1,
`main.tex:564-572`, `eq:debiasing-error`): if Kantorovich potentials `(uInf, vInf)` are unique up
to constant shifts, `u_t → uInf` up to shifts, and `π̃_t` minimizes the regularization path with
debiased target marginal `debiasedMarginal p (u t) (scheduleDiff β t)`, then
`‖π̃_t 1 - p‖_1 / α_t → 0`. -/
theorem prop_asymptotic_debiasing {m n : ℕ} [NeZero m] [NeZero n]
    {c : Matrix (Fin m) (Fin n) ℝ} {p : Fin m → ℝ} {q : Fin n → ℝ}
    {uInf : Fin m → ℝ} {vInf : Fin n → ℝ} {β : ℕ → ℝ} {u : ℕ → Fin m → ℝ}
    {πTilde : ℕ → Matrix (Fin m) (Fin n) ℝ}
    (hp : InOpenSimplex p) (hq : InOpenSimplex q)
    (huniq : HasUniqueKantorovichPotentials c p q uInf vInf)
    (hβ : ∀ t, 0 < β t) (hβ_top : Tendsto β atTop atTop)
    (hα_pos : ∀ t ≥ 1, 0 < scheduleDiff β t) (hα_zero : Tendsto (scheduleDiff β) atTop (𝓝 0))
    (hu_conv : ∃ lam : ℕ → ℝ,
      Tendsto (fun t ↦ supNormVec (fun i ↦ u t i + lam t - uInf i)) atTop (𝓝 0))
    (hπTilde_min : ∀ t ≥ 1, InRowFreePolytope q (πTilde t) ∧
      ∀ γ, InRowFreePolytope q γ →
        regPathObj c (debiasedMarginal p (u t) (scheduleDiff β t)) (scheduleDiff β t) (β t)
            (πTilde t) ≤
          regPathObj c (debiasedMarginal p (u t) (scheduleDiff β t)) (scheduleDiff β t) (β t) γ) :
    Tendsto (fun t ↦ l1NormVec (fun i ↦ rowMarginals (πTilde t) i - p i) / scheduleDiff β t)
      atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  let α : ℕ → ℝ := fun t ↦ scheduleDiff β (t + 1)
  let β' : ℕ → ℝ := fun t ↦ β (t + 1)
  let pTilde : ℕ → Fin m → ℝ := fun t ↦ debiasedMarginal p (u (t + 1)) (α t)
  let π : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t ↦ πTilde (t + 1)
  have hα' : ∀ t, 0 < α t := fun t ↦ hα_pos (t + 1) (Nat.succ_pos t)
  have hβ' : ∀ t, 0 < β' t := fun t ↦ hβ (t + 1)
  have hα'_zero : Tendsto α atTop (𝓝 0) := hα_zero.comp (tendsto_add_atTop_nat 1)
  have hβ'_top : Tendsto β' atTop atTop := hβ_top.comp (tendsto_add_atTop_nat 1)
  have hpTilde_open : ∀ t, InOpenSimplex (pTilde t) := fun t ↦ debiasedMarginal_inOpenSimplex hp _ _
  have hπ_rf : ∀ t, InRowFreePolytope q (π t) := fun t ↦ (hπTilde_min (t + 1) (Nat.succ_pos t)).1
  have hπ_min : ∀ t γ, InRowFreePolytope q γ →
      regPathObj c (pTilde t) (α t) (β' t) (π t) ≤ regPathObj c (pTilde t) (α t) (β' t) γ :=
    fun t ↦ (hπTilde_min (t + 1) (Nat.succ_pos t)).2
  have hπ_simp : ∀ t, InMatSimplex (π t) := fun t ↦ (hπ_rf t).inMatSimplex hq.inSimplex
  have hpTilde_tend : Tendsto pTilde atTop (𝓝 p) := by
    obtain ⟨lam, hlam⟩ := hu_conv
    exact debiasedMarginal_tendsto hp hα'_zero
      ⟨fun t ↦ lam (t + 1), hlam.comp (tendsto_add_atTop_nat 1)⟩
  have hkl_tend : Tendsto (fun t ↦ klVec (rowMarginals (π t)) (pTilde t)) atTop (𝓝 0) := by
    have hub : Tendsto (fun t ↦ α t * (oscNorm c + (β' t)⁻¹ * Real.log ((m : ℝ) * (n : ℝ))))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, zero_mul, add_zero] using hα'_zero.mul (tendsto_const_nhds.add
        ((tendsto_inv_atTop_zero.comp hβ'_top).mul_const (Real.log ((m : ℝ) * (n : ℝ)))))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hub (fun t ↦
      klVec_nonneg ((inSimplex_def _).mp ((hπ_rf t).rowMarginals_inSimplex hq.inSimplex)).1
        ((inOpenSimplex_def _).mp (hpTilde_open t)).1) (fun t ↦ ?_)
    let γ : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦ pTilde t i * q j
    have hpTildet := (inOpenSimplex_def (pTilde t)).mp (hpTilde_open t)
    have hqt := (inOpenSimplex_def q).mp hq
    have hγ_rf : InRowFreePolytope q γ := (inRowFreePolytope_def q γ).mpr
      ⟨fun i j ↦ mul_nonneg (hpTildet.1 i).le (hqt.1 j).le, fun j ↦ by
        rw [colMarginals_apply]
        simp only [γ, Matrix.of_apply, ← Finset.sum_mul, hpTildet.2, one_mul]⟩
    have hγ_kl0 : klVec (rowMarginals γ) (pTilde t) = 0 := by
      rw [show rowMarginals γ = pTilde t by
        ext i; rw [rowMarginals_apply]; simp only [γ, Matrix.of_apply, ← Finset.mul_sum, hqt.2,
          mul_one]]
      exact (klVec_eq_zero_iff (fun i ↦ (hpTildet.1 i).le) hpTildet.1).mpr rfl
    have hγ_simp : InMatSimplex γ := hγ_rf.inMatSimplex hq.inSimplex
    have hle := hπ_min t γ hγ_rf; rw [regPathObj_def, regPathObj_def, hγ_kl0, mul_zero,
      add_zero] at hle
    have hmat_diff : matInner c γ - matInner c (π t) ≤ oscNorm c := by
      have hsum : ∑ i, ∑ j, γ i j = ∑ i, ∑ j, π t i j := by
        rw [((inMatSimplex_def _).mp hγ_simp).2, ((inMatSimplex_def _).mp (hπ_simp t)).2]
      have hbd := (le_abs_self _).trans (matInner_sub_le_half_oscNorm_mul_l1NormMat c hsum)
      have hl1_le : l1NormMat (fun i j ↦ γ i j - π t i j) ≤ 2 := by
        have hdef := l1NormMat_def (γ - π t); simp only [Matrix.sub_apply] at hdef
        change l1NormMat (γ - π t) ≤ 2; rw [hdef]
        calc ∑ i, ∑ j, |γ i j - π t i j|
            ≤ ∑ i, ∑ j, (γ i j + π t i j) := Finset.sum_le_sum fun i _ ↦
              Finset.sum_le_sum fun j _ ↦ by
                rw [abs_le]; constructor <;> linarith [((inMatSimplex_def _).mp hγ_simp).1 i j,
                  ((inMatSimplex_def _).mp (hπ_simp t)).1 i j]
          _ = 2 := by
              simp only [Finset.sum_add_distrib, ((inMatSimplex_def _).mp hγ_simp).2,
                ((inMatSimplex_def _).mp (hπ_simp t)).2]; norm_num
      linarith [mul_le_mul_of_nonneg_left hl1_le (by linarith [oscNorm_nonneg c] : 0 ≤
        oscNorm c / 2)]
    have hinv_le : (α t)⁻¹ * klVec (rowMarginals (π t)) (pTilde t) ≤
        oscNorm c + (β' t)⁻¹ * Real.log ((m : ℝ) * (n : ℝ)) := by
      linarith [mul_nonneg (inv_pos.mpr (hβ' t)).le
          (klMat_nonneg ((inMatSimplex_def _).mp (hπ_simp t)).1 refPlan_pos),
        mul_le_mul_of_nonneg_left (klMat_refPlan_le_log hγ_simp) (inv_pos.mpr (hβ' t)).le]
    have hmul := mul_le_mul_of_nonneg_left hinv_le (hα' t).le
    rwa [← mul_assoc, mul_inv_cancel₀ (hα' t).ne', one_mul] at hmul
  have hrow_tend : Tendsto (fun t ↦ rowMarginals (π t)) atTop (𝓝 p) := by
    rw [tendsto_pi_nhds]; intro i
    have hsqrt : Tendsto (fun t ↦ Real.sqrt (2 * klVec (rowMarginals (π t)) (pTilde t)))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp (by simpa only [mul_zero] using hkl_tend.const_mul 2)
    have hdiff : Tendsto (fun t ↦ rowMarginals (π t) i - pTilde t i) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa only [neg_zero] using hsqrt.neg) hsqrt
        (fun t ↦ (abs_le.mp ((abs_le_l1NormVec _ i).trans (l1NormVec_sub_le_sqrt_two_mul_klVec
          ((hπ_rf t).rowMarginals_inSimplex hq.inSimplex) (hpTilde_open t)))).1)
        (fun t ↦ (abs_le.mp ((abs_le_l1NormVec _ i).trans (l1NormVec_sub_le_sqrt_two_mul_klVec
          ((hπ_rf t).rowMarginals_inSimplex hq.inSimplex) (hpTilde_open t)))).2)
    simpa only [sub_add_cancel, zero_add] using hdiff.add (tendsto_pi_nhds.mp hpTilde_tend i)
  have hcol_tend : Tendsto (fun t ↦ colMarginals (π t)) atTop (𝓝 q) := by
    rw [show (fun t ↦ colMarginals (π t)) = fun _ ↦ q from
      funext fun t ↦ funext fun j ↦ ((inRowFreePolytope_def q (π t)).mp (hπ_rf t)).2 j]
    exact tendsto_const_nhds
  choose a b ha hb hπ_eq hrow_eq using fun t ↦
    regPath_minimizer_primal_dual (hpTilde_open t) hq (hα' t) (hβ' t) (hπ_rf t) (hπ_min t)
  let uTilde : ℕ → Fin m → ℝ := fun t i ↦ (β' t)⁻¹ * Real.log ((m : ℝ) * a t i)
  let vTilde : ℕ → Fin n → ℝ := fun t j ↦ (β' t)⁻¹ * Real.log ((n : ℝ) * b t j)
  have hdual_conv := gibbs_stability_dual_unique c hp hq huniq hβ' hβ'_top ha hb
    (fun t ↦ hπ_eq t ▸ hπ_simp t) (by simpa only [← hπ_eq] using hrow_tend)
    (by simpa only [← hπ_eq] using hcol_tend)
  choose μ hμ using fun t ↦ shiftOscSemiNorm_exists_shift (fun i ↦ uTilde t i - uInf i)
    (fun j ↦ vTilde t j - vInf j) (inv_pos.mpr (by positivity : (0 : ℝ) < (t : ℝ) + 1))
  have huTilde_tend : Tendsto (fun t ↦ supNormVec (fun i ↦ uTilde t i - uInf i - μ t))
      atTop (𝓝 0) := by
    have hinv : Tendsto (fun t : ℕ ↦ ((t : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using hdual_conv.add hinv) (fun t ↦ supNormVec_nonneg _) hμ
  obtain ⟨lam, hlam_tend⟩ := hu_conv
  let Z : ℕ → ℝ := fun t ↦ ∑ k, Real.exp (α t * u (t + 1) k) * p k
  have hZ_pos : ∀ t, 0 < Z t := fun t ↦
    Finset.sum_pos (fun k _ ↦ mul_pos (Real.exp_pos _) (((inOpenSimplex_def p).mp hp).1 k))
      Finset.univ_nonempty
  let δ : ℕ → Fin m → ℝ := fun t i ↦ (u (t + 1) i - (α t)⁻¹ * Real.log (Z t)) - uTilde t i
  have hrow_δ : ∀ t i, rowMarginals (π t) i = Real.exp (α t * δ t i) * p i := fun t i ↦ by
    rw [hrow_eq t i]; dsimp only [pTilde, debiasedMarginal, δ, uTilde, Z]
    rw [show α t * (u (t + 1) i - (α t)⁻¹ * Real.log (∑ k, Real.exp (α t * u (t + 1) k) * p k) -
        (β' t)⁻¹ * Real.log ((m : ℝ) * a t i)) =
        -α t * ((β' t)⁻¹ * Real.log ((m : ℝ) * a t i)) + α t * u (t + 1) i +
          (-Real.log (∑ k, Real.exp (α t * u (t + 1) k) * p k)) from by
        field_simp [(hα' t).ne']; ring,
      Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log (hZ_pos t)]; ring
  let shift : ℕ → ℝ := fun t ↦ -(lam (t + 1) + (α t)⁻¹ * Real.log (Z t) + μ t)
  have hδ_shift : Tendsto (fun t ↦ supNormVec (fun i ↦ δ t i - shift t)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using (hlam_tend.comp (tendsto_add_atTop_nat 1)).add huTilde_tend)
      (fun t ↦ supNormVec_nonneg _) (fun t ↦ supNormVec_le_of_forall fun i ↦ by
        rw [show δ t i - shift t =
          (u (t + 1) i + lam (t + 1) - uInf i) - (uTilde t i - uInf i - μ t) by
          dsimp [δ, shift]; ring]
        exact (abs_sub _ _).trans (add_le_add
          (abs_le_supNormVec (fun k ↦ u (t + 1) k + lam (t + 1) - uInf k) i)
          (abs_le_supNormVec (fun k ↦ uTilde t k - uInf k - μ t) i)))
  have hδ_tend : Tendsto (fun t ↦ supNormVec (δ t)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using hδ_shift.const_mul 2) (fun t ↦ supNormVec_nonneg _)
        (fun t ↦ ?_)
    have hsum1 : ∑ i, Real.exp (α t * δ t i) * p i = ∑ i, p i := by
      have h1 := ((inSimplex_def _).mp ((hπ_rf t).rowMarginals_inSimplex hq.inSimplex)).2
      rw [← Finset.sum_congr rfl fun i _ ↦ hrow_δ t i, h1, ((inOpenSimplex_def p).mp hp).2]
    have hex_le : ∃ i₁ : Fin m, δ t i₁ ≤ 0 := by
      by_contra hall; push Not at hall
      have hlt : ∑ i, p i < ∑ i, Real.exp (α t * δ t i) * p i :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ by
          nlinarith [Real.one_lt_exp_iff.mpr (mul_pos (hα' t) (hall i)),
            ((inOpenSimplex_def p).mp hp).1 i]
      linarith
    have hex_ge : ∃ i₂ : Fin m, 0 ≤ δ t i₂ := by
      by_contra hall; push Not at hall
      have hlt : ∑ i, Real.exp (α t * δ t i) * p i < ∑ i, p i :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ by
          nlinarith [Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg (hα' t) (hall i)),
            ((inOpenSimplex_def p).mp hp).1 i]
      linarith
    obtain ⟨i₁, hi₁⟩ := hex_le; obtain ⟨i₂, hi₂⟩ := hex_ge
    have hsh_le : |shift t| ≤ supNormVec (fun i ↦ δ t i - shift t) := by
      rw [abs_le]; constructor <;>
        linarith [abs_le.mp (abs_le_supNormVec (fun i ↦ δ t i - shift t) i₁),
          abs_le.mp (abs_le_supNormVec (fun i ↦ δ t i - shift t) i₂)]
    exact supNormVec_le_of_forall fun i ↦ by
      calc |δ t i| = |(δ t i - shift t) + shift t| := by ring_nf
        _ ≤ |δ t i - shift t| + |shift t| := abs_add_le _ _
        _ ≤ 2 * supNormVec (fun k ↦ δ t k - shift t) := by
            linarith [abs_le_supNormVec (fun k ↦ δ t k - shift t) i]
  have hev_small : ∀ᶠ t in atTop, α t * supNormVec (δ t) ≤ 1 / 2 :=
    (by simpa only [mul_zero] using hα'_zero.mul hδ_tend :
      Tendsto (fun t ↦ α t * supNormVec (δ t)) atTop (𝓝 0)).eventually
      (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [mul_zero] using hδ_tend.const_mul 2)
    (Eventually.of_forall fun t ↦ div_nonneg (l1NormVec_nonneg' _) (hα' t).le) ?_
  filter_upwards [hev_small] with t ht
  rw [div_le_iff₀ (hα' t), l1NormVec_def]
  calc ∑ i, |rowMarginals (π t) i - p i|
      = ∑ i, p i * |Real.exp (α t * δ t i) - 1| := Finset.sum_congr rfl fun i _ ↦ by
          rw [hrow_δ t i, show Real.exp (α t * δ t i) * p i - p i =
            p i * (Real.exp (α t * δ t i) - 1) by ring, abs_mul,
            abs_of_pos (((inOpenSimplex_def p).mp hp).1 i)]
    _ ≤ ∑ i, p i * (2 * (α t * supNormVec (δ t))) := Finset.sum_le_sum fun i _ ↦ by
          have habs : |α t * δ t i| ≤ 1 / 2 := by
            rw [abs_mul, abs_of_pos (hα' t)]
            exact (mul_le_mul_of_nonneg_left (abs_le_supNormVec (δ t) i) (hα' t).le).trans ht
          have hexp := abs_exp_sub_one_le_two_mul_abs habs
          rw [abs_mul, abs_of_pos (hα' t)] at hexp
          refine mul_le_mul_of_nonneg_left (hexp.trans ?_) (((inOpenSimplex_def p).mp hp).1 i).le
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (abs_le_supNormVec (δ t) i) (hα' t).le) (by norm_num)
    _ = 2 * supNormVec (δ t) * α t := by
          rw [← Finset.sum_mul, ((inOpenSimplex_def p).mp hp).2, one_mul]; ring

private lemma annealedSinkhornPlan_add_const {m n : ℕ}
    (c : Matrix (Fin m) (Fin n) ℝ) (p : Fin m → ℝ) (q : Fin n → ℝ) (β : ℕ → ℝ) (s : ℝ)
    {t : ℕ} (ht : 1 ≤ t) :
    annealedSinkhornPlan (Matrix.of fun i j ↦ c i j + s) p q β t =
      annealedSinkhornPlan c p q β t := by
  let c' : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦ c i j + s
  have hK : ∀ (r : ℝ) i j, gibbsKernel r c' i j = Real.exp (-r * s) * gibbsKernel r c i j :=
    fun r i j ↦ by
      simp only [gibbsKernel_apply, c', Matrix.of_apply]
      rw [show -r * (c i j + s) = -r * s + -r * c i j by ring, Real.exp_add]
  have hf : ∀ k ≥ 1,
      (∀ i, (annealedSinkhornFactors c' p q β k).a i =
        Real.exp (β 0 * s) * (annealedSinkhornFactors c p q β k).a i) ∧
      (∀ j, (annealedSinkhornFactors c' p q β k).b j =
        Real.exp ((β k - β 0) * s) * (annealedSinkhornFactors c p q β k).b j) := by
    intro k hk; induction k with
    | zero => omega
    | succ k ih =>
      have ha_eq : ∀ i, (annealedSinkhornFactors c' p q β (k + 1)).a i =
          Real.exp (β 0 * s) * (annealedSinkhornFactors c p q β (k + 1)).a i := by
        cases k with
        | zero =>
          intro i
          rw [annealedSinkhornFactors_succ_a, annealedSinkhornFactors_succ_a,
            annealedSinkhornFactors_zero, annealedSinkhornFactors_zero]
          simp_rw [hK (β 0), mul_assoc, ← Finset.mul_sum]
          rw [show Real.exp (β 0 * s) = (Real.exp (-β 0 * s))⁻¹ by
            rw [neg_mul, Real.exp_neg, inv_inv]]; ring
        | succ r =>
          intro i; have ih' := ih (Nat.succ_pos r)
          rw [annealedSinkhornFactors_succ_a, annealedSinkhornFactors_succ_a]
          have hsum : ∑ j, gibbsKernel (β (r + 1)) c' i j *
                (annealedSinkhornFactors c' p q β (r + 1)).b j =
              Real.exp (-β 0 * s) * ∑ j, gibbsKernel (β (r + 1)) c i j *
                (annealedSinkhornFactors c p q β (r + 1)).b j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hK (β (r + 1)) i j, ih'.2 j]
            rw [show Real.exp (-β (r + 1) * s) * gibbsKernel (β (r + 1)) c i j *
              (Real.exp ((β (r + 1) - β 0) * s) * (annealedSinkhornFactors c p q β (r + 1)).b j) =
              (Real.exp (-β (r + 1) * s) * Real.exp ((β (r + 1) - β 0) * s)) *
                (gibbsKernel (β (r + 1)) c i j * (annealedSinkhornFactors c p q β (r + 1)).b j)
              by ring, ← Real.exp_add]; congr 2; ring
          rw [hsum, show Real.exp (β 0 * s) = (Real.exp (-β 0 * s))⁻¹ by
            rw [neg_mul, Real.exp_neg, inv_inv]]; ring
      refine ⟨ha_eq, fun j ↦ ?_⟩
      rw [annealedSinkhornFactors_succ_b, annealedSinkhornFactors_succ_b]
      have hsum : ∑ i, gibbsKernel (β (k + 1)) c' i j *
            (annealedSinkhornFactors c' p q β (k + 1)).a i =
          Real.exp (-(β (k + 1) - β 0) * s) * ∑ i, gibbsKernel (β (k + 1)) c i j *
            (annealedSinkhornFactors c p q β (k + 1)).a i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hK (β (k + 1)) i j, ha_eq i]
        rw [show Real.exp (-β (k + 1) * s) * gibbsKernel (β (k + 1)) c i j *
          (Real.exp (β 0 * s) * (annealedSinkhornFactors c p q β (k + 1)).a i) =
          (Real.exp (-β (k + 1) * s) * Real.exp (β 0 * s)) *
            (gibbsKernel (β (k + 1)) c i j * (annealedSinkhornFactors c p q β (k + 1)).a i)
          by ring, ← Real.exp_add]; congr 2; ring
      rw [hsum, show Real.exp ((β (k + 1) - β 0) * s) = (Real.exp (-(β (k + 1) - β 0) * s))⁻¹ by
        rw [neg_mul, Real.exp_neg, inv_inv]]; ring
  ext i j
  rw [annealedSinkhornPlan_def, annealedSinkhornPlan_def, diagScale_apply, diagScale_apply,
    (hf t ht).1 i, (hf t ht).2 j, gibbsKernel_apply, gibbsKernel_apply, Matrix.of_apply]
  rw [show Real.exp (β 0 * s) * (annealedSinkhornFactors c p q β t).a i *
    Real.exp (-β t * (c i j + s)) *
    (Real.exp ((β t - β 0) * s) * (annealedSinkhornFactors c p q β t).b j) =
    (annealedSinkhornFactors c p q β t).a i *
      (Real.exp (β 0 * s) * Real.exp (-β t * (c i j + s)) * Real.exp ((β t - β 0) * s)) *
      (annealedSinkhornFactors c p q β t).b j by ring, ← Real.exp_add, ← Real.exp_add]
  congr 3; ring

/-- Asymptotic debiasing using Annealed Sinkhorn log-scaling potentials
(`prop:asymptotic-debiasing`, part 2, `main.tex:573`): under a concave schedule with `β_t → ∞`
and `α_t → 0` (`α_t > 0`), the choice `u_t = β_t⁻¹ log(a_t)` from Annealed Sinkhorn yields
`‖π̃_t 1 - p‖_1 / α_t → 0`. -/
theorem prop_asymptotic_debiasing_annealedSinkhorn {m n : ℕ} [NeZero m] [NeZero n]
    {c : Matrix (Fin m) (Fin n) ℝ} {p : Fin m → ℝ} {q : Fin n → ℝ}
    {uInf : Fin m → ℝ} {vInf : Fin n → ℝ} {β : ℕ → ℝ}
    {πTilde : ℕ → Matrix (Fin m) (Fin n) ℝ}
    (hp : InOpenSimplex p) (hq : InOpenSimplex q)
    (huniq : HasUniqueKantorovichPotentials c p q uInf vInf)
    (hβ : IsConcaveSchedule β) (hβ_top : Tendsto β atTop atTop)
    (hα_pos : ∀ t ≥ 1, 0 < scheduleDiff β t) (hα_zero : Tendsto (scheduleDiff β) atTop (𝓝 0))
    (hπTilde_min : ∀ t ≥ 1,
      let u : Fin m → ℝ := fun i ↦ (β t)⁻¹ * Real.log ((annealedSinkhornFactors c p q β t).a i)
      InRowFreePolytope q (πTilde t) ∧
      ∀ γ, InRowFreePolytope q γ →
        regPathObj c (debiasedMarginal p u (scheduleDiff β t)) (scheduleDiff β t) (β t)
            (πTilde t) ≤
          regPathObj c (debiasedMarginal p u (scheduleDiff β t)) (scheduleDiff β t) (β t) γ) :
    Tendsto (fun t ↦ l1NormVec (fun i ↦ rowMarginals (πTilde t) i - p i) / scheduleDiff β t)
      atTop (𝓝 0) := by
  have hβ' := (isConcaveSchedule_def β).mp hβ
  let u : ℕ → Fin m → ℝ := fun t i ↦ (β t)⁻¹ * Real.log ((annealedSinkhornFactors c p q β t).a i)
  refine prop_asymptotic_debiasing hp hq huniq hβ'.1 hβ_top hα_pos hα_zero ?_ hπTilde_min
  have hp' := (inOpenSimplex_def p).mp hp; have hq' := (inOpenSimplex_def q).mp hq
  let cmin : ℝ := Finset.inf' Finset.univ Finset.univ_nonempty fun x : Fin m × Fin n ↦ c x.1 x.2
  let c' : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦ c i j + (-cmin)
  have hc'_nn : ∀ i j, 0 ≤ c' i j := fun i j ↦ by
    simp only [c', Matrix.of_apply]
    linarith [Finset.inf'_le (fun x : Fin m × Fin n ↦ c x.1 x.2) (Finset.mem_univ (i, j))]
  let πProd : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦ p i * q j
  have hπProd_rf : InRowFreePolytope q πProd := (inRowFreePolytope_def q πProd).mpr
    ⟨fun i j ↦ mul_nonneg (hp'.1 i).le (hq'.1 j).le, fun j ↦ by
      rw [colMarginals_apply]; simp only [πProd, Matrix.of_apply, ← Finset.sum_mul, hp'.2, one_mul]⟩
  have hπProd_kl : klVec (rowMarginals πProd) p = 0 := by
    rw [show rowMarginals πProd = p by
      ext i; rw [rowMarginals_apply]; simp only [πProd, Matrix.of_apply, ← Finset.mul_sum, hq'.2,
        mul_one]]
    exact (klVec_eq_zero_iff (fun i ↦ (hp'.1 i).le) hp'.1).mpr rfl
  have hkl_tend : Tendsto (fun t ↦ klVec (rowMarginals (annealedSinkhornPlan c p q β t)) p)
      atTop (𝓝 0) := by
    have hub : Tendsto (fun t : ℕ ↦ ((β t - β 0) / (t : ℝ)) * matInner c' πProd +
        klMat πProd (annealedSinkhornPlan c' p q β 0) / (t : ℝ)) atTop (𝓝 0) := by
      simpa only [zero_mul, add_zero] using
        ((tendsto_inv_mul_scheduleDiff_sum hβ hα_zero).mul_const (matInner c' πProd)).add
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub
      (Eventually.of_forall fun t ↦ klVec_nonneg (fun i ↦ by
        rw [rowMarginals_apply]; exact Finset.sum_nonneg fun j _ ↦
          (annealedSinkhornPlan_pos c β hp'.1 hq'.1 t i j).le) hp'.1) ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    rw [← annealedSinkhornPlan_add_const c p q β (-cmin) ht]
    have hle := omdStepObj_annealedSinkhorn_le_pos (c := c') β hp hq hc'_nn hβ'.2.2 ht hπProd_rf
    rw [hπProd_kl, zero_add] at hle
    have hmat_nn : 0 ≤ matInner c' (annealedSinkhornPlan c' p q β t) := by
      rw [matInner_def]; exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        mul_nonneg (hc'_nn i j) (annealedSinkhornPlan_pos c' β hp'.1 hq'.1 t i j).le
    linarith [mul_nonneg (hα_pos t ht).le hmat_nn]
  have hrow : Tendsto (fun t ↦ rowMarginals (annealedSinkhornPlan c p q β t)) atTop (𝓝 p) :=
    tendsto_of_klVec_tendsto_zero (fun t i ↦ by
      rw [rowMarginals_apply]; exact Finset.sum_nonneg fun j _ ↦
        (annealedSinkhornPlan_pos c β hp'.1 hq'.1 t i j).le) hp'.1 hkl_tend
  have hcol : Tendsto (fun t ↦ colMarginals (annealedSinkhornPlan c p q β (t +
    1))) atTop (𝓝 q) := by
    rw [show (fun t ↦ colMarginals (annealedSinkhornPlan c p q β (t + 1))) = fun _ ↦ q from
      funext fun t ↦ funext fun j ↦ ((inRowFreePolytope_def q _).mp
        (annealedSinkhornPlan_inRowFreePolytope c β hp'.1 (fun k ↦ (hq'.1 k).le)
          (Nat.succ_pos t))).2 j]
    exact tendsto_const_nhds
  have hdual := gibbs_stability_dual_unique c hp hq huniq
    (fun t ↦ hβ'.1 (t + 1)) (hβ_top.comp (tendsto_add_atTop_nat 1))
    (fun t ↦ (annealedSinkhornFactors_pos c β hp'.1 hq'.1 (t + 1)).1)
    (fun t ↦ (annealedSinkhornFactors_pos c β hp'.1 hq'.1 (t + 1)).2)
    (fun t ↦ (annealedSinkhornPlan_def c p q β (t + 1)) ▸
      annealedSinkhornPlan_inMatSimplex c β hp'.1 hq.inSimplex (Nat.succ_pos t))
    (by simpa only [Function.comp_def, ← annealedSinkhornPlan_def] using
      hrow.comp (tendsto_add_atTop_nat 1))
    (by simpa only [← annealedSinkhornPlan_def] using hcol)
  choose μ hμ using fun t ↦ shiftOscSemiNorm_exists_shift
    (fun i ↦ (β (t + 1))⁻¹ * Real.log ((m : ℝ) *
      (annealedSinkhornFactors c p q β (t + 1)).a i) - uInf i)
    (fun j ↦ (β (t + 1))⁻¹ * Real.log ((n : ℝ) *
      (annealedSinkhornFactors c p q β (t + 1)).b j) - vInf j)
    (inv_pos.mpr (by positivity : (0 : ℝ) < (t : ℝ) + 1))
  let lam : ℕ → ℝ := fun t ↦ if t = 0 then 0 else (β t)⁻¹ * Real.log (m : ℝ) - μ (t - 1)
  refine ⟨lam, ?_⟩; rw [← tendsto_add_atTop_iff_nat 1]
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  rw [show (fun t ↦ supNormVec (fun i ↦ u (t + 1) i + lam (t + 1) - uInf i)) =
      fun t ↦ supNormVec (fun i ↦ (β (t + 1))⁻¹ * Real.log ((m : ℝ) *
        (annealedSinkhornFactors c p q β (t + 1)).a i) - uInf i - μ t) from by
    ext t; congr 1; ext i
    have ha := (annealedSinkhornFactors_pos c β hp'.1 hq'.1 (t + 1)).1 i
    simp only [u, lam, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, Real.log_mul hm.ne' ha.ne']; ring]
  have hinv : Tendsto (fun t : ℕ ↦ ((t : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using hdual.add hinv) (fun t ↦ supNormVec_nonneg _) hμ

/-- Concrete non-degenerate `2 × 2` witness satisfying `HasUniqueKantorovichPotentials`. -/
theorem hasUniqueKantorovichPotentials_witness_2x2 :
    let c : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 2, 4]
    let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let q : Fin 2 → ℝ := ![2 / 3, 1 / 3]
    let uInf : Fin 2 → ℝ := ![0, 2]
    let vInf : Fin 2 → ℝ := ![0, 1]
    c 0 0 ≠ c 1 1 ∧ InOpenSimplex p ∧ InOpenSimplex q ∧
      HasUniqueKantorovichPotentials c p q uInf vInf := by
  intro c p q uInf vInf
  have hcne : c 0 0 ≠ c 1 1 := by simp [c]
  have hp : InOpenSimplex p := (inOpenSimplex_def p).mpr
    ⟨fun i ↦ by fin_cases i <;> norm_num [p], by simp [Fin.sum_univ_two, p]; norm_num⟩
  have hq : InOpenSimplex q := (inOpenSimplex_def q).mpr
    ⟨fun j ↦ by fin_cases j <;> norm_num [q], by simp [Fin.sum_univ_two, q]; norm_num⟩
  let πStar : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 6, 1 / 3; 1 / 2, 0]
  have hπStar_nn : ∀ i j, 0 ≤ πStar i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [πStar]
  have hπStar_m : Matrix.HasMarginals πStar p q := (Matrix.hasMarginals_def πStar p q).mpr
    ⟨fun i ↦ by fin_cases i <;> norm_num [πStar, p, Fin.sum_univ_two],
     fun j ↦ by fin_cases j <;> norm_num [πStar, q, Fin.sum_univ_two]⟩
  have hπStar_in : InTransportPolytope p q πStar :=
    (inTransportPolytope_def p q πStar).mpr ⟨hπStar_nn, hπStar_m⟩
  have hfeas₀ : ∀ i j, uInf i + vInf j ≤ c i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [uInf, vInf, c]
  have hcs₀ : ∀ i j, 0 < πStar i j → uInf i + vInf j = c i j := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [πStar] at hij <;> norm_num [uInf, vInf, c]
  obtain ⟨hpot₀, hot_eq⟩ :=
    isKantorovichPotential_of_complementary_slackness c hπStar_in hfeas₀ hcs₀
  refine ⟨hcne, hp, hq, (hasUniqueKantorovichPotentials_def c p q uInf vInf).mpr ⟨hpot₀, ?_⟩⟩
  intro u v huv
  obtain ⟨hfeas, hval⟩ := (isKantorovichPotential_def c p q u v).mp huv
  have hsum_uv : vecInner u p + vecInner v q = ∑ i, ∑ j, (u i + v j) * πStar i j := by
    have h := hπStar_m.sum_sum_mul_add u v
    simp only [vecInner_def, mul_comm (u _) (p _), mul_comm (v _) (q _), ← h]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hslack_zero : ∑ i, ∑ j, (c i j - (u i + v j)) * πStar i j = 0 := by
    have hdiff : matInner c πStar - (vecInner u p + vecInner v q) =
        ∑ i, ∑ j, (c i j - (u i + v j)) * πStar i j := by
      rw [matInner_def, hsum_uv, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    linarith [hval, hot_eq]
  have hterm_nn : ∀ i j, 0 ≤ (c i j - (u i + v j)) * πStar i j := fun i j ↦
    mul_nonneg (sub_nonneg.mpr (hfeas i j)) (hπStar_nn i j)
  have hrow_zero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ hterm_nn i j).mp hslack_zero
  have hcs_uv : ∀ i j, 0 < πStar i j → u i + v j = c i j := fun i j hij ↦ by
    have hcell := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ hterm_nn i j').mp
      (hrow_zero i (Finset.mem_univ i)) j (Finset.mem_univ j)
    have hdiff0 : c i j - (u i + v j) = 0 := (mul_eq_zero.mp hcell).resolve_right hij.ne'
    linarith
  have h00 : u 0 + v 0 = 0 := hcs_uv 0 0 (by norm_num [πStar])
  have h01 : u 0 + v 1 = 1 := hcs_uv 0 1 (by norm_num [πStar])
  have h10 : u 1 + v 0 = 2 := hcs_uv 1 0 (by norm_num [πStar])
  refine ⟨u 0, fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i
    · simp [uInf]
    · simp [uInf]; linarith
  · fin_cases j
    · simp [vInf]; linarith
    · simp [vInf]; linarith

/-- Joint non-vacuity witness showing all hypotheses and the conclusion of
`prop_asymptotic_debiasing_annealedSinkhorn` hold on a non-degenerate `2 × 2` problem. -/
theorem prop_asymptotic_debiasing_nonvacuity :
    let c : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 2, 4]
    let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let q : Fin 2 → ℝ := ![2 / 3, 1 / 3]
    let uInf : Fin 2 → ℝ := ![0, 2]
    let vInf : Fin 2 → ℝ := ![0, 1]
    let β : ℕ → ℝ := fun t ↦ Real.sqrt (1 + (t : ℝ))
    c 0 0 ≠ c 1 1 ∧ InOpenSimplex p ∧ InOpenSimplex q ∧
      HasUniqueKantorovichPotentials c p q uInf vInf ∧
      IsConcaveSchedule β ∧ Tendsto β atTop atTop ∧
      (∀ t ≥ 1, 0 < scheduleDiff β t) ∧ Tendsto (scheduleDiff β) atTop (𝓝 0) ∧
      ∃ πTilde : ℕ → Matrix (Fin 2) (Fin 2) ℝ,
        (∀ t ≥ 1,
          let u : Fin 2 → ℝ :=
            fun i ↦ (β t)⁻¹ * Real.log ((annealedSinkhornFactors c p q β t).a i)
          InRowFreePolytope q (πTilde t) ∧
          ∀ γ, InRowFreePolytope q γ →
            regPathObj c (debiasedMarginal p u (scheduleDiff β t)) (scheduleDiff β t) (β t)
                (πTilde t) ≤
              regPathObj c (debiasedMarginal p u (scheduleDiff β t)) (scheduleDiff β t)
                (β t) γ) ∧
        Tendsto (fun t ↦ l1NormVec (fun i ↦ rowMarginals (πTilde t) i - p i) / scheduleDiff β t)
          atTop (𝓝 0) := by
  intro c p q uInf vInf β
  obtain ⟨hcne, hp, hq, huniq⟩ := hasUniqueKantorovichPotentials_witness_2x2
  have hβ_pos : ∀ t : ℕ, 0 < β t := fun t ↦ Real.sqrt_pos.mpr (by positivity)
  have hβ_mono : Monotone β := fun a b hab ↦
    Real.sqrt_le_sqrt (by linarith [Nat.cast_le (α := ℝ).mpr hab])
  have hsqrt_diff : ∀ t : ℕ,
      Real.sqrt ((t : ℝ) + 2) - Real.sqrt ((t : ℝ) + 1) =
        1 / (Real.sqrt ((t : ℝ) + 2) + Real.sqrt ((t : ℝ) + 1)) := fun t ↦ by
    have hpos : 0 < Real.sqrt ((t : ℝ) + 2) + Real.sqrt ((t : ℝ) + 1) := by positivity
    rw [eq_div_iff hpos.ne']
    have h1 : Real.sqrt ((t : ℝ) + 2) ^ 2 = (t : ℝ) + 2 := Real.sq_sqrt (by positivity)
    have h2 : Real.sqrt ((t : ℝ) + 1) ^ 2 = (t : ℝ) + 1 := Real.sq_sqrt (by positivity)
    nlinarith
  have hα_succ : ∀ t : ℕ,
      scheduleDiff β (t + 1) = 1 / (Real.sqrt ((t : ℝ) + 2) + Real.sqrt ((t : ℝ) + 1)) :=
    fun t ↦ by
      rw [scheduleDiff_succ, ← hsqrt_diff t]; dsimp only [β]
      rw [show 1 + ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 2 by push_cast; ring,
        show 1 + (t : ℝ) = (t : ℝ) + 1 by ring]
  have hα_pos : ∀ t ≥ 1, 0 < scheduleDiff β t := fun t ht ↦ by
    cases t with
    | zero => omega
    | succ s => rw [hα_succ s]; positivity
  have hα_anti : ∀ t ≥ 1, scheduleDiff β (t + 1) ≤ scheduleDiff β t := fun t ht ↦ by
    cases t with
    | zero => omega
    | succ s =>
      rw [hα_succ (s + 1), hα_succ s]
      have hpos : 0 < Real.sqrt ((s : ℝ) + 2) + Real.sqrt ((s : ℝ) + 1) := by positivity
      refine one_div_le_one_div_of_le hpos (add_le_add ?_ ?_)
      · exact Real.sqrt_le_sqrt (by push_cast; linarith)
      · exact Real.sqrt_le_sqrt (by push_cast; linarith)
  have hβ : IsConcaveSchedule β := (isConcaveSchedule_def β).mpr ⟨hβ_pos, hβ_mono, hα_anti⟩
  have hβ_top : Tendsto β atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      (tendsto_atTop_add_const_left atTop 1 tendsto_natCast_atTop_atTop)
  have hα_zero : Tendsto (scheduleDiff β) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mp <| by
      simp_rw [hα_succ]
      have hden : Tendsto (fun k : ℕ ↦ Real.sqrt ((k : ℝ) + 2) + Real.sqrt ((k : ℝ) + 1))
          atTop atTop :=
        tendsto_atTop_mono (fun k ↦ le_add_of_nonneg_right (Real.sqrt_nonneg _))
          (Real.tendsto_sqrt_atTop.comp
            (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop))
      exact tendsto_const_nhds.div_atTop hden
  let u : ℕ → Fin 2 → ℝ := fun t i ↦ (β t)⁻¹ * Real.log ((annealedSinkhornFactors c p q β t).a i)
  have h_exists : ∀ t : ℕ, ∃ π : Matrix (Fin 2) (Fin 2) ℝ,
      InRowFreePolytope q π ∧ ∀ γ, InRowFreePolytope q γ →
        regPathObj c (debiasedMarginal p (u (max t 1)) (scheduleDiff β (max t 1)))
            (scheduleDiff β (max t 1)) (β (max t 1)) π ≤
          regPathObj c (debiasedMarginal p (u (max t 1)) (scheduleDiff β (max t 1)))
            (scheduleDiff β (max t 1)) (β (max t 1)) γ := by
    intro t
    let t' := max t 1
    have ht' : 1 ≤ t' := le_max_right t 1
    have hp' := debiasedMarginal_inOpenSimplex hp (u t') (scheduleDiff β t')
    have hcont : Continuous fun π : Matrix (Fin 2) (Fin 2) ℝ ↦
        regPathObj c (debiasedMarginal p (u t') (scheduleDiff β t')) (scheduleDiff β t') (β t')
          π := by
      simp_rw [regPathObj_def]
      have hc_mat : Continuous fun π : Matrix (Fin 2) (Fin 2) ℝ ↦ matInner c π := by
        simp_rw [matInner_def]; fun_prop
      have hc_row : Continuous fun π : Matrix (Fin 2) (Fin 2) ℝ ↦ rowMarginals π := by
        rw [continuous_pi_iff]; intro i; simp_rw [rowMarginals_apply]; fun_prop
      exact (hc_mat.add (continuous_const.mul ((continuous_klVec_left
        ((inOpenSimplex_def _).mp hp').1).comp hc_row))).add
        (continuous_const.mul (continuous_klMat_left refPlan_pos))
    obtain ⟨π₀, hπ₀⟩ := inTransportPolytope_nonempty hp.inSimplex hq.inSimplex
    obtain ⟨π, hπ_in, hπ_min⟩ := (isCompact_inRowFreePolytope q).exists_isMinOn
      ⟨π₀, hπ₀.inRowFreePolytope⟩ hcont.continuousOn
    exact ⟨π, hπ_in, fun γ hγ ↦ hπ_min hγ⟩
  choose πTilde hπTilde using h_exists
  have hπTilde_spec : ∀ t ≥ 1,
      let uₜ : Fin 2 → ℝ :=
        fun i ↦ (β t)⁻¹ * Real.log ((annealedSinkhornFactors c p q β t).a i)
      InRowFreePolytope q (πTilde t) ∧
      ∀ γ, InRowFreePolytope q γ →
        regPathObj c (debiasedMarginal p uₜ (scheduleDiff β t)) (scheduleDiff β t) (β t)
            (πTilde t) ≤
          regPathObj c (debiasedMarginal p uₜ (scheduleDiff β t)) (scheduleDiff β t) (β t) γ :=
    fun t ht ↦ by have h := hπTilde t; rwa [max_eq_left ht] at h
  exact ⟨hcne, hp, hq, huniq, hβ, hβ_top, hα_pos, hα_zero, πTilde, hπTilde_spec,
    prop_asymptotic_debiasing_annealedSinkhorn hp hq huniq hβ hβ_top hα_pos hα_zero
      hπTilde_spec⟩

end Papers.arxiv_2408_11620
