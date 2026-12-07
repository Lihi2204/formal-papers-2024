module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshay Kumar, Jarvis Haupt, "Early
   Directional Convergence in Deep Homogeneous Neural Networks for Small Initializations",
   arXiv:2403.08121 (v3), https://arxiv.org/abs/2403.08121. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_08121.LeakyReLUKKTSuff

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Rank-One KKT Characterization for Leaky ReLU Networks (Theorem 3 & L=3 Counterexample)

Rank-one Clarke and smooth sphere-constrained KKT characterizations for deep Leaky ReLU
networks (`Theorem 3`), together with an explicit three-layer ReLU
(`L = 3`, `α = 0`) counterexample refuting full necessity at sample kink hyperplanes, for Akshay
Kumar and Jarvis Haupt, *"Early Directional Convergence in Deep Homogeneous Neural Networks for
Small Initializations"*, `arXiv:2403.08121v3` (2025), verified under standard Lean axioms.

## Main declarations

- Linear case ($\alpha = 1$): `thm_leaky_relu_kkt_eq_one`, `thm_leaky_relu_kkt_eq_one_smooth`.
- Nonlinear / non-negative case ($\alpha \ne 1$, generalized to all $\alpha \in \mathbb{R}$):
  `thm_leaky_relu_kkt_ne_one_suff`, `thm_leaky_relu_kkt_ne_one_nec_norms_align`,
  `thm_leaky_relu_kkt_ne_one_two_layer`, `thm_leaky_relu_kkt_ne_one_off_hyperplane`.
- Counterexample & non-vacuity witness: `leaky_relu_kkt_three_layer_counterexample`,
  `exists_nonvacuous_leaky_relu_kkt`.

## Source correspondence

- Linear case ($\alpha = 1$, Theorem 3(ii), `main.tex`, lines
  295–301 and 1436–1513): `thm_leaky_relu_kkt_eq_one`, `thm_leaky_relu_kkt_eq_one_smooth`.
- Nonlinear case ($\alpha \ne 1$, Theorem 3(i), `main.tex`, lines 285–294 and 1251–1435):
  `thm_leaky_relu_kkt_ne_one_suff`, `thm_leaky_relu_kkt_ne_one_nec_norms_align`,
  `thm_leaky_relu_kkt_ne_one_two_layer`, `thm_leaky_relu_kkt_ne_one_off_hyperplane`.

## Formalization Notes

- Unconditional necessity claim in Theorem 3(i) (`\label{L_layer_relu_ncf}`, `main.tex`, lines
  287–293 and 1372–1435): at depth `L = 3` (`m = 1`) and `α = 0` on a sample kink hyperplane,
  `leaky_relu_kkt_three_layer_counterexample` constructs a balanced non-negative rank-one Clarke
  KKT point of `ffNCF (leakyReLU 0)` whose input vector `b 0` is not a Clarke KKT point of
  `reducedNCF (leakyReLU 0) 2`; `thm_leaky_relu_kkt_ne_one_two_layer` and
  `thm_leaky_relu_kkt_ne_one_off_hyperplane` establish the exact repaired equivalences.
  See `README.md#formalization-notes`.
-/

public section

open Filter Set
open scoped Topology NNReal Pointwise InnerProductSpace Matrix

namespace Papers.arxiv_2403_08121

private abbrev ES (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### 1. Minimal Helpers for Necessity & Counterexamples -/

private lemma fin_sum_unique_zero {N : ℕ} (hN : N = 1) (g : Fin N → ℝ) :
    (∑ r, g r) = g ⟨0, by omega⟩ := by
  rw [show (Finset.univ : Finset (Fin N)) = {⟨0, by omega⟩} by
    ext r; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Fin.ext (Nat.lt_one_iff.mp (lt_of_lt_of_eq r.2 hN)), Finset.sum_singleton]

private lemma mat_smul {L : ℕ} {dims : Fin (L + 1) → ℕ} (t : ℝ) (W : FFWeights dims) (l : Fin L) :
    (t • W).mat l = t • W.mat l := by ext r c; simp

private lemma mat_neg {L : ℕ} {dims : Fin (L + 1) → ℕ} (W : FFWeights dims) (l : Fin L) :
    (-W).mat l = -W.mat l := by ext r c; simp

private lemma mat_sub {L : ℕ} {dims : Fin (L + 1) → ℕ} (W₁ W₂ : FFWeights dims) (l : Fin L) :
    (W₁ - W₂).mat l = W₁.mat l - W₂.mat l := by ext r c; simp

private lemma frob_sq_rankOne_castSucc {m : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    (a : ∀ l : Fin (m + 1), ES (dims l.castSucc.succ))
    (b : ∀ l : Fin (m + 1), ES (dims l.castSucc.castSucc))
    (wBar : ES (dims (Fin.last m).castSucc.succ)) (l : Fin (m + 1)) :
    (∑ r, ∑ c, ((rankOneWeights a b wBar).mat l.castSucc r c) ^ 2) = ‖a l‖ ^ 2 * ‖b l‖ ^ 2 := by
  rw [rankOneWeights_mat_castSucc, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ ↦ by simp [vecOuter_apply, mul_pow]

private lemma frob_sq_rankOne_last {m : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    (hOut : dims (Fin.last (m + 2)) = 1)
    (a : ∀ l : Fin (m + 1), ES (dims l.castSucc.succ))
    (b : ∀ l : Fin (m + 1), ES (dims l.castSucc.castSucc))
    (wBar : ES (dims (Fin.last m).castSucc.succ)) :
    (∑ r, ∑ c, ((rankOneWeights a b wBar).mat (Fin.last (m + 1)) r c) ^ 2) = ‖wBar‖ ^ 2 := by
  rw [fin_sum_unique_zero (by simpa using hOut), rankOneWeights_mat_last,
    EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun c _ ↦ by simp

private lemma rankOne_norm_sq_eq_one {m : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    (hOut : dims (Fin.last (m + 2)) = 1)
    (a : ∀ l : Fin (m + 1), ES (dims l.castSucc.succ))
    (b : ∀ l : Fin (m + 1), ES (dims l.castSucc.castSucc))
    (wBar : ES (dims (Fin.last m).castSucc.succ))
    (hnorm_eq : ∀ l : Fin (m + 1), ‖a l‖ = ‖b l‖)
    (ha_norm : ∀ l : Fin (m + 1), ‖a l‖ ^ 2 = 1 / Real.sqrt (m + 2 : ℝ))
    (hw_norm : ‖wBar‖ ^ 2 = 1 / (m + 2 : ℝ)) :
    ‖rankOneWeights a b wBar‖ ^ 2 = 1 := by
  have hm_pos : (0 : ℝ) < m + 2 := by positivity
  rw [FFWeights.norm_sq_eq, Fin.sum_univ_castSucc]
  have hcast : (∑ l : Fin (m + 1), ∑ r, ∑ c,
      ((rankOneWeights a b wBar).mat l.castSucc r c) ^ 2) = (m + 1 : ℝ) / (m + 2 : ℝ) := by
    calc ∑ l : Fin (m + 1), ∑ r, ∑ c, ((rankOneWeights a b wBar).mat l.castSucc r c) ^ 2
        = ∑ l : Fin (m + 1), ‖a l‖ ^ 2 * ‖b l‖ ^ 2 :=
          Finset.sum_congr rfl fun l _ ↦ frob_sq_rankOne_castSucc a b wBar l
      _ = ∑ _l : Fin (m + 1), 1 / (m + 2 : ℝ) := Finset.sum_congr rfl fun l _ ↦ by
          rw [← hnorm_eq l, ha_norm l, div_mul_div_comm, one_mul, Real.mul_self_sqrt hm_pos.le]
      _ = (m + 1 : ℝ) / (m + 2 : ℝ) := by simp [div_eq_mul_inv]
  rw [hcast, frob_sq_rankOne_last hOut a b wBar, hw_norm]
  field_simp [hm_pos.ne']; ring

private lemma tendsto_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      simpa using (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_FFWeights_of_mat {L : ℕ} {dims : Fin (L + 1) → ℕ}
    {Wk : ℕ → FFWeights dims} {W : FFWeights dims}
    (hmat : ∀ (l : Fin L) (r : Fin (dims l.succ)) (c : Fin (dims l.castSucc)),
      Tendsto (fun k ↦ (Wk k).mat l r c) atTop (𝓝 (W.mat l r c))) :
    Tendsto Wk atTop (𝓝 W) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun k ↦ ‖Wk k - W‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [FFWeights.norm_sq_eq, mat_sub, Matrix.sub_apply]
    refine tendsto_sum_zero Finset.univ fun l _ ↦
      tendsto_sum_zero Finset.univ fun r _ ↦
        tendsto_sum_zero Finset.univ fun c _ ↦ ?_
    simpa [sub_self, zero_pow two_ne_zero] using ((hmat l r c).sub_const (W.mat l r c)).pow 2
  simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt

/-! ### 2. Linear Case (`α = 1`, Theorem 3(ii)) -/

/-- **Theorem 3(ii)** (`α = 1`, linear activation, Clarke KKT):
for any depth `L = m + 2 ≥ 2` and balanced rank-one weights `rankOneWeights a b wBar`
(`‖a l‖ = ‖b l‖`), `rankOneWeights a b wBar` is a non-zero Clarke sphere KKT point of `ffNCF`
if and only if every `‖a l‖^2 = 1 / √(m + 2)`, `‖wBar‖^2 = 1 / (m + 2)`, consecutive factors align
up to sign `b (l + 1) = ±a l`, `wBar = ±(m + 2)^(-1/4) a_m`, and `b 0` is a non-zero Clarke
sphere KKT point of `reducedNCF` on the sphere of radius-squared `1 / √(m + 2)`. -/
theorem thm_leaky_relu_kkt_eq_one {m n : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    (hOut : dims (Fin.last (m + 2)) = 1) {α : ℝ} (hα : α = 1)
    (X : Fin n → EuclideanSpace ℝ (Fin (dims 0))) (y : EuclideanSpace ℝ (Fin n))
    {a : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.succ))}
    {b : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.castSucc))}
    (wBar : EuclideanSpace ℝ (Fin (dims (Fin.last m).castSucc.succ)))
    (hnorm_eq : ∀ l : Fin (m + 1), ‖a l‖ = ‖b l‖) :
    IsNonzeroClarkeSphereKKTPoint 1 (ffNCF (leakyReLU α) X y) (rankOneWeights a b wBar) ↔
      (∀ l : Fin (m + 1), ‖a l‖ ^ 2 = 1 / Real.sqrt (m + 2 : ℝ)) ∧
        ‖wBar‖ ^ 2 = 1 / (m + 2 : ℝ) ∧
        (∀ l : Fin m, ∃ q : ℝ, (q = 1 ∨ q = -1) ∧ b l.succ = q • a l.castSucc) ∧
        (∃ qL : ℝ, (qL = 1 ∨ qL = -1) ∧
          wBar = (qL / (m + 2 : ℝ) ^ (1 / 4 : ℝ)) • a (Fin.last m)) ∧
        IsNonzeroClarkeSphereKKTPoint (1 / Real.sqrt (m + 2 : ℝ))
          (reducedNCF (leakyReLU α) (m + 1) X y) (b 0) :=
  thm_leaky_relu_kkt_eq_one_aux hOut hα X y wBar hnorm_eq

/-- Smooth `IsNonzeroSphereKKTPoint` counterpart of `thm_leaky_relu_kkt_eq_one`. -/
theorem thm_leaky_relu_kkt_eq_one_smooth {m n : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    (hOut : dims (Fin.last (m + 2)) = 1) {α : ℝ} (hα : α = 1)
    (X : Fin n → EuclideanSpace ℝ (Fin (dims 0))) (y : EuclideanSpace ℝ (Fin n))
    {a : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.succ))}
    {b : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.castSucc))}
    (wBar : EuclideanSpace ℝ (Fin (dims (Fin.last m).castSucc.succ)))
    (hnorm_eq : ∀ l : Fin (m + 1), ‖a l‖ = ‖b l‖) :
    IsNonzeroSphereKKTPoint 1 (ffNCF (leakyReLU α) X y) (rankOneWeights a b wBar) ↔
      (∀ l : Fin (m + 1), ‖a l‖ ^ 2 = 1 / Real.sqrt (m + 2 : ℝ)) ∧
        ‖wBar‖ ^ 2 = 1 / (m + 2 : ℝ) ∧
        (∀ l : Fin m, ∃ q : ℝ, (q = 1 ∨ q = -1) ∧ b l.succ = q • a l.castSucc) ∧
        (∃ qL : ℝ, (qL = 1 ∨ qL = -1) ∧
          wBar = (qL / (m + 2 : ℝ) ^ (1 / 4 : ℝ)) • a (Fin.last m)) ∧
        IsNonzeroSphereKKTPoint (1 / Real.sqrt (m + 2 : ℝ))
          (reducedNCF (leakyReLU α) (m + 1) X y) (b 0) :=
  thm_leaky_relu_kkt_eq_one_smooth_aux hOut hα X y wBar hnorm_eq

/-! ### 3. Nonlinear Case (`α ≠ 1`, Theorem 3(i)): Sufficiency & Repaired Necessity -/

/-- Unconditional sufficiency (`←`) of Theorem 3(i) for all depths
`L = m + 2 ≥ 2` and all slopes `α ∈ ℝ` (generalizing `α ≠ 1`). -/
theorem thm_leaky_relu_kkt_ne_one_suff {m n : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    (hOut : dims (Fin.last (m + 2)) = 1) (α : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin (dims 0))) (y : EuclideanSpace ℝ (Fin n))
    {a : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.succ))}
    {b : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.castSucc))}
    (wBar : EuclideanSpace ℝ (Fin (dims (Fin.last m).castSucc.succ)))
    (hnorm_eq : ∀ l : Fin (m + 1), ‖a l‖ = ‖b l‖)
    (ha_nn : ∀ l : Fin (m + 1), VecNonneg (a l))
    (ha_norm : ∀ l : Fin (m + 1), ‖a l‖ ^ 2 = 1 / Real.sqrt (m + 2 : ℝ))
    (hw_norm : ‖wBar‖ ^ 2 = 1 / (m + 2 : ℝ))
    (hb_align : ∀ l : Fin m, b l.succ = a l.castSucc)
    (hw_align : ∃ qL : ℝ, (qL = 1 ∨ qL = -1) ∧
      wBar = (qL / (m + 2 : ℝ) ^ (1 / 4 : ℝ)) • a (Fin.last m))
    (hb0_kkt : IsNonzeroClarkeSphereKKTPoint (1 / Real.sqrt (m + 2 : ℝ))
      (reducedNCF (leakyReLU α) (m + 1) X y) (b 0)) :
    IsNonzeroClarkeSphereKKTPoint 1 (ffNCF (leakyReLU α) X y) (rankOneWeights a b wBar) :=
  thm_leaky_relu_kkt_ne_one_suff_aux hOut α X y wBar hnorm_eq ha_nn ha_norm hw_norm
    hb_align hw_align hb0_kkt

/-- Unconditional necessity of layer norms, alignment, input norm, and `reducedNCF ≠ 0` (`→`) in
Theorem 3(i) for all depths `L = m + 2 ≥ 2` and all slopes
`α ∈ ℝ`. -/
theorem thm_leaky_relu_kkt_ne_one_nec_norms_align {m n : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    (hOut : dims (Fin.last (m + 2)) = 1) (α : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin (dims 0))) (y : EuclideanSpace ℝ (Fin n))
    {a : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.succ))}
    {b : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.castSucc))}
    (wBar : EuclideanSpace ℝ (Fin (dims (Fin.last m).castSucc.succ)))
    (hnorm_eq : ∀ l : Fin (m + 1), ‖a l‖ = ‖b l‖)
    (ha_nn : ∀ l : Fin (m + 1), VecNonneg (a l)) (hb_nn : ∀ l : Fin m, VecNonneg (b l.succ))
    (hKKT : IsNonzeroClarkeSphereKKTPoint 1 (ffNCF (leakyReLU α) X y) (rankOneWeights a b wBar)) :
    (∀ l : Fin (m + 1), ‖a l‖ ^ 2 = 1 / Real.sqrt (m + 2 : ℝ)) ∧
      ‖wBar‖ ^ 2 = 1 / (m + 2 : ℝ) ∧
      (∀ l : Fin m, b l.succ = a l.castSucc) ∧
      (∃ qL : ℝ, (qL = 1 ∨ qL = -1) ∧
        wBar = (qL / (m + 2 : ℝ) ^ (1 / 4 : ℝ)) • a (Fin.last m)) ∧
      ‖b 0‖ ^ 2 = 1 / Real.sqrt (m + 2 : ℝ) ∧
      reducedNCF (leakyReLU α) (m + 1) X y (b 0) ≠ 0 := by
  let W₀ : FFWeights dims := rankOneWeights a b wBar
  have hm_pos : (0 : ℝ) < m + 2 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (m + 2 : ℝ) := Real.sqrt_pos.2 hm_pos
  have hquarter_pos : (0 : ℝ) < (m + 2 : ℝ) ^ (1 / 4 : ℝ) := by positivity
  have hσ : polyLeakyReLU α 1 = leakyReLU α := funext (polyLeakyReLU_one_exp α)
  have hgeom_eq : geomSum 1 (m + 2) = (m + 2 : ℝ) := by
    rw [geomSum_one_left]; simp [Nat.cast_add, Nat.cast_ofNat]
  have hKKT_poly : IsNonzeroClarkeSphereKKTPoint 1 (ffNCF (polyLeakyReLU α 1) X y) W₀ := by
    simpa [hσ] using hKKT
  obtain ⟨habs_mid, habs_last, ha4, hw_norm⟩ :=
    lemma_balance_ncf_rankOne α le_rfl hOut X y wBar hnorm_eq hKKT_poly
  rw [hgeom_eq] at habs_last ha4 hw_norm
  have ha_norm : ∀ l : Fin (m + 1), ‖a l‖ ^ 2 = 1 / Real.sqrt (m + 2 : ℝ) := fun l ↦ by
    have h4 := ha4 l
    simp only [Nat.cast_one, one_pow, one_div] at h4
    have hsq : (‖a l‖ ^ 2) ^ 2 = (1 / Real.sqrt (m + 2 : ℝ)) ^ 2 := by
      rw [← pow_mul, h4, div_pow, one_pow, Real.sq_sqrt hm_pos.le, one_div]
    exact (pow_left_inj₀ (sq_nonneg _) (by positivity) (by decide : 2 ≠ 0)).1 hsq
  have ha_ne : ∀ l : Fin (m + 1), ‖a l‖ ≠ 0 := fun l h0 ↦ by
    have h := ha_norm l; rw [h0, zero_pow two_ne_zero] at h
    exact (by positivity : (0 : ℝ) < 1 / Real.sqrt (m + 2 : ℝ)).ne' h.symm
  have hb_align : ∀ l : Fin m, b l.succ = a l.castSucc := fun l ↦ by
    ext r
    have hr := congrArg (fun v : ES _ ↦ v.ofLp r) (habs_mid l)
    simp only [vecAbs_ofLp, PiLp.smul_apply, smul_eq_mul, Nat.cast_one, Real.one_rpow,
      one_mul] at hr
    rw [abs_of_nonneg (vecNonneg_iff.1 (ha_nn l.castSucc) r),
      abs_of_nonneg (vecNonneg_iff.1 (hb_nn l) r)] at hr
    exact hr.symm
  have hfac : HasRankOneFactorization α a b :=
    (hasRankOneFactorization_iff α a b).2 (Or.inr ⟨ha_nn, hb_nn⟩)
  rcases isNonzeroClarkeSphereKKTPoint_iff.1 hKKT with ⟨hKKT0, hf_ne⟩
  rcases isClarkeSphereKKTPoint_iff.1 hKKT0 with ⟨_, lam, hG_mem⟩
  have hlast_mat := clarkeGrad_last_eq_sum (locallyLipschitz_leakyReLU α) hOut X y W₀
    (-(lam • W₀)) hG_mem
  have hlam_ne : lam ≠ 0 := by
    intro h0; subst h0; rw [zero_smul, neg_zero] at hlast_mat
    have hsum_zero : ∀ c, (∑ i : Fin n, y.ofLp i *
        (ffHiddenAct (leakyReLU α) W₀ (X i) (Fin.last m).castSucc.succ).ofLp c) = 0 := fun c ↦ by
      have h1 := congrFun (congrFun hlast_mat ⟨0, by simp [hOut]⟩) c
      rw [show (0 : FFWeights dims).mat (Fin.last (m + 1)) ⟨0, by simp [hOut]⟩ c = 0 from by
        simp [FFWeights.mat_apply]] at h1
      exact h1.symm
    have hf_zero : ffNCF (leakyReLU α) X y W₀ = 0 := by
      rw [ffNCF_apply]
      calc ∑ i : Fin n, y.ofLp i * ffNet (leakyReLU α) W₀ (X i)
          = ∑ i : Fin n, y.ofLp i * ∑ c : Fin (dims (Fin.last (m + 1)).castSucc),
              W₀.mat (Fin.last (m + 1)) ⟨0, by simp [hOut]⟩ c *
                (ffHiddenAct (leakyReLU α) W₀ (X i) (Fin.last (m + 1)).castSucc).ofLp c := by
            refine Finset.sum_congr rfl fun i _ ↦ by rw [ffNet_eq_dotProduct _ hOut]
        _ = ∑ c : Fin (dims (Fin.last (m + 1)).castSucc),
              W₀.mat (Fin.last (m + 1)) ⟨0, by simp [hOut]⟩ c *
                (∑ i : Fin n, y.ofLp i *
                  (ffHiddenAct (leakyReLU α) W₀ (X i) (Fin.last m).castSucc.succ).ofLp c) := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            have hact_eq : (ffHiddenAct (leakyReLU α) W₀ (X i)
                (Fin.last (m + 1)).castSucc).ofLp c =
                (ffHiddenAct (leakyReLU α) W₀ (X i) (Fin.last m).castSucc.succ).ofLp c := rfl
            rw [hact_eq]; ring
        _ = 0 := Finset.sum_eq_zero fun c _ ↦ by rw [hsum_zero c, mul_zero]
    exact hf_ne hf_zero
  have hw_align : ∃ qL : ℝ, (qL = 1 ∨ qL = -1) ∧
      wBar = (qL / (m + 2 : ℝ) ^ (1 / 4 : ℝ)) • a (Fin.last m) := by
    let r0 : Fin (dims (Fin.last (m + 2))) := ⟨0, by simp [hOut]⟩
    let S_last : ℝ := lowerScale 1 a b wBar (Fin.last m) *
      reducedNCF (leakyReLU α) (m + 1) X y (b 0)
    let κ : ℝ := -S_last / lam
    have hw_par : wBar = κ • a (Fin.last m) := by
      ext c
      have hmat := congrFun (congrFun hlast_mat r0) c
      rw [mat_neg, mat_smul, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
        show W₀ = rankOneWeights a b wBar from rfl, rankOneWeights_mat_last,
        Matrix.of_apply, Matrix.of_apply] at hmat
      have hact_sum : (∑ i : Fin n, y.ofLp i *
            (ffHiddenAct (leakyReLU α) W₀ (X i) (Fin.last m).castSucc.succ).ofLp c) =
          S_last * (a (Fin.last m)).ofLp c := by
        have hact_i (i : Fin n) :
            (ffHiddenAct (leakyReLU α) W₀ (X i) (Fin.last m).castSucc.succ).ofLp c =
              (lowerScale 1 a b wBar (Fin.last m) * (leakyReLU α)^[m + 1] ⟪b 0, X i⟫_ℝ) *
                (a (Fin.last m)).ofLp c := by
          have h1 := ffHiddenAct_rankOne (p := 1) wBar hfac (X i) (Fin.last m)
          rw [hσ] at h1
          change (ffHiddenAct (leakyReLU α) (rankOneWeights a b wBar) (X i)
            (Fin.last m).castSucc.succ).ofLp c = _
          rw [h1, PiLp.smul_apply, smul_eq_mul, vecPow_ofLp, pow_one, Fin.val_last]
        simp_rw [hact_i]
        let b0 : ES (dims 0) := b 0
        have hred_eq : reducedNCF (leakyReLU α) (m + 1) X y b0 =
            ∑ i : Fin n, y.ofLp i * (leakyReLU α)^[m + 1] ⟪X i, b0⟫_ℝ :=
          reducedNCF_apply _ _ _ _ _
        have hS_eq : S_last = lowerScale 1 a b wBar (Fin.last m) *
            reducedNCF (leakyReLU α) (m + 1) X y b0 := rfl
        calc ∑ i : Fin n, y.ofLp i *
              (lowerScale 1 a b wBar (Fin.last m) * (leakyReLU α)^[m + 1] ⟪b 0, X i⟫_ℝ *
                (a (Fin.last m)).ofLp c)
            = lowerScale 1 a b wBar (Fin.last m) *
                (∑ i : Fin n, y.ofLp i * (leakyReLU α)^[m + 1] ⟪X i, b0⟫_ℝ) *
                (a (Fin.last m)).ofLp c := by
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hcomm : ⟪b 0, X i⟫_ℝ = ⟪X i, b0⟫_ℝ := real_inner_comm (X i) b0
              rw [hcomm]; ring
          _ = S_last * (a (Fin.last m)).ofLp c := by rw [hS_eq, hred_eq]
      rw [hact_sum] at hmat
      rw [PiLp.smul_apply, smul_eq_mul]
      dsimp only [κ]; field_simp [hlam_ne]; linear_combination -hmat
    have hr_ex : ∃ r₀ : Fin (dims (Fin.last m).castSucc.succ), (a (Fin.last m)).ofLp r₀ ≠ 0 := by
      by_contra! h0; exact ha_ne (Fin.last m) (by rw [show a (Fin.last m) = 0 by
        ext r; exact h0 r, norm_zero])
    obtain ⟨r₀, hr₀⟩ := hr_ex
    have hκ_abs : |κ| = ((m + 2 : ℝ) ^ (1 / 4 : ℝ))⁻¹ := by
      have ha_last := congrArg (fun v : ES _ ↦ v.ofLp r₀) habs_last
      simp only [vecAbs_ofLp, PiLp.smul_apply, smul_eq_mul, Nat.cast_one, one_mul,
        hw_par, abs_mul] at ha_last
      have hk1 : (m + 2 : ℝ) ^ (1 / 4 : ℝ) * |κ| = 1 :=
        mul_right_cancel₀ (abs_ne_zero.2 hr₀) (by linear_combination -ha_last)
      exact eq_inv_of_mul_eq_one_right hk1
    let qL : ℝ := if 0 ≤ κ then 1 else -1
    have hqL : qL = 1 ∨ qL = -1 := by dsimp only [qL]; split_ifs <;> simp
    refine ⟨qL, hqL, ?_⟩
    rw [hw_par]; congr 1
    dsimp only [qL]; split_ifs with h0
    · rw [← abs_of_nonneg h0, hκ_abs, inv_eq_one_div]
    · rw [show κ = -|κ| from (abs_of_neg (lt_of_not_ge h0)).symm ▸ (neg_neg κ).symm,
        hκ_abs]; ring
  have hb0_norm : ‖b 0‖ ^ 2 = 1 / Real.sqrt (m + 2 : ℝ) := by
    rw [← hnorm_eq 0]; exact ha_norm 0
  have hred_ne : reducedNCF (leakyReLU α) (m + 1) X y (b 0) ≠ 0 := fun h0 ↦ hf_ne (by
    rw [← hσ, ffNCF_rankOne hOut (p := 1) wBar hfac X y, hσ, h0, mul_zero])
  exact ⟨ha_norm, hw_norm, hb_align, hw_align, hb0_norm, hred_ne⟩

/-- Complete rank-one KKT characterization (`↔`) in Theorem 3(i) for two-layer networks
(`L = 2`, `m = 0`), valid unconditionally on all data including sample kink hyperplanes and
all slopes `α ∈ ℝ`. -/
theorem thm_leaky_relu_kkt_ne_one_two_layer {n : ℕ} {dims : Fin (0 + 2 + 1) → ℕ}
    (hOut : dims (Fin.last 2) = 1) (α : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin (dims 0))) (y : EuclideanSpace ℝ (Fin n))
    {a : ∀ l : Fin 1, EuclideanSpace ℝ (Fin (dims l.castSucc.succ))}
    {b : ∀ l : Fin 1, EuclideanSpace ℝ (Fin (dims l.castSucc.castSucc))}
    (wBar : EuclideanSpace ℝ (Fin (dims (Fin.last 0).castSucc.succ)))
    (hnorm_eq : ∀ l : Fin 1, ‖a l‖ = ‖b l‖)
    (ha_nn : ∀ l : Fin 1, VecNonneg (a l)) :
    IsNonzeroClarkeSphereKKTPoint 1 (ffNCF (leakyReLU α) X y) (rankOneWeights a b wBar) ↔
      ‖a 0‖ ^ 2 = 1 / Real.sqrt 2 ∧
        ‖wBar‖ ^ 2 = 1 / 2 ∧
        (∃ qL : ℝ, (qL = 1 ∨ qL = -1) ∧
          wBar = (qL / (2 : ℝ) ^ (1 / 4 : ℝ)) • a (Fin.last 0)) ∧
        IsNonzeroClarkeSphereKKTPoint (1 / Real.sqrt 2)
          (reducedNCF (leakyReLU α) 1 X y) (b 0) := by
  constructor
  · intro hKKT
    obtain ⟨ha_norm, hw_norm, -, hw_align, hb0_norm, hred_ne⟩ :=
      thm_leaky_relu_kkt_ne_one_nec_norms_align hOut α X y wBar hnorm_eq ha_nn
        (fun j ↦ Fin.elim0 j) hKKT
    rcases isNonzeroClarkeSphereKKTPoint_iff.1 hKKT with ⟨hKKT0, -⟩
    rcases isClarkeSphereKKTPoint_iff.1 hKKT0 with ⟨_, lam, hG_mem⟩
    rcases hw_align with ⟨qL, hqL, hw_eq⟩
    have ha0_norm := ha_norm 0
    have hr₀_ex : ∃ r₀ : Fin (dims (0 : Fin 1).castSucc.succ), 0 < (a 0).ofLp r₀ := by
      by_contra! hle
      have ha0 : a 0 = 0 := by ext r; exact le_antisymm (hle r) (vecNonneg_iff.1 (ha_nn 0) r)
      rw [ha0, norm_zero, zero_pow two_ne_zero] at ha0_norm
      exact (by positivity : (0 : ℝ) < 1 / Real.sqrt ((0 : ℕ) + 2 : ℝ)).ne ha0_norm
    obtain ⟨r₀, hr₀_pos⟩ := hr₀_ex
    have hw_ne : wBar.ofLp r₀ ≠ 0 := by
      have hq_ne : qL ≠ 0 := by rcases hqL with rfl | rfl <;> norm_num
      change wBar.ofLp r₀ ≠ 0
      rw [hw_eq, PiLp.smul_apply, smul_eq_mul]
      exact mul_ne_zero (div_ne_zero hq_ne (by positivity)) hr₀_pos.ne'
    obtain ⟨lamStar, hlamStar_mem⟩ :=
      two_layer_row_mem_clarkeGradSubdiff hOut α X y a b wBar r₀ hr₀_pos hw_ne lam hG_mem
    simp only [Nat.cast_zero, zero_add] at ha0_norm hw_norm hb0_norm hw_eq
    refine ⟨ha0_norm, hw_norm, ⟨qL, hqL, hw_eq⟩,
      isNonzeroClarkeSphereKKTPoint_iff.2 ⟨isClarkeSphereKKTPoint_iff.2
        ⟨hb0_norm, lamStar, hlamStar_mem⟩, hred_ne⟩⟩
  · rintro ⟨ha0_norm, hw_norm, hw_align, hb0_kkt⟩
    have ha_norm : ∀ l : Fin 1, ‖a l‖ ^ 2 = 1 / Real.sqrt ((0 : ℕ) + 2 : ℝ) := fun l ↦ by
      rcases Fin.eq_zero l with rfl; simpa using ha0_norm
    refine thm_leaky_relu_kkt_ne_one_suff hOut α X y wBar hnorm_eq ha_nn ha_norm
      (by simpa using hw_norm) (fun j ↦ Fin.elim0 j) (by simpa using hw_align)
      (by simpa using hb0_kkt)

/-- Complete rank-one KKT characterization (`↔`) in Theorem 3(i) for any depth `L = m + 2 ≥ 2`
and any slope `α ∈ ℝ` away from sample kink hyperplanes (`∀ i, X i ≠ 0 → ⟪b 0, X i⟫_ℝ ≠ 0`). -/
theorem thm_leaky_relu_kkt_ne_one_off_hyperplane {m n : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    (hOut : dims (Fin.last (m + 2)) = 1) (α : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin (dims 0))) (y : EuclideanSpace ℝ (Fin n))
    {a : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.succ))}
    {b : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.castSucc))}
    (wBar : EuclideanSpace ℝ (Fin (dims (Fin.last m).castSucc.succ)))
    (hnorm_eq : ∀ l : Fin (m + 1), ‖a l‖ = ‖b l‖)
    (ha_nn : ∀ l : Fin (m + 1), VecNonneg (a l)) (hb_nn : ∀ l : Fin m, VecNonneg (b l.succ))
    (hoff : ∀ i : Fin n, X i ≠ 0 → ⟪b 0, X i⟫_ℝ ≠ 0) :
    IsNonzeroClarkeSphereKKTPoint 1 (ffNCF (leakyReLU α) X y) (rankOneWeights a b wBar) ↔
      (∀ l : Fin (m + 1), ‖a l‖ ^ 2 = 1 / Real.sqrt (m + 2 : ℝ)) ∧
        ‖wBar‖ ^ 2 = 1 / (m + 2 : ℝ) ∧
        (∀ l : Fin m, b l.succ = a l.castSucc) ∧
        (∃ qL : ℝ, (qL = 1 ∨ qL = -1) ∧
          wBar = (qL / (m + 2 : ℝ) ^ (1 / 4 : ℝ)) • a (Fin.last m)) ∧
        IsNonzeroClarkeSphereKKTPoint (1 / Real.sqrt (m + 2 : ℝ))
          (reducedNCF (leakyReLU α) (m + 1) X y) (b 0) := by
  constructor
  · intro hKKT
    obtain ⟨ha_norm, hw_norm, hb_align, hw_align, hb0_norm, hred_ne⟩ :=
      thm_leaky_relu_kkt_ne_one_nec_norms_align hOut α X y wBar hnorm_eq ha_nn hb_nn hKKT
    rcases isNonzeroClarkeSphereKKTPoint_iff.1 hKKT with ⟨hKKT0, -⟩
    rcases isClarkeSphereKKTPoint_iff.1 hKKT0 with ⟨_, lam, hG_mem⟩
    rcases hw_align with ⟨qL, hqL, hw_eq⟩
    have hc_ne : qL / (m + 2 : ℝ) ^ (1 / 4 : ℝ) ≠ 0 := by
      have hq_ne : qL ≠ 0 := by rcases hqL with rfl | rfl <;> norm_num
      exact div_ne_zero hq_ne (by positivity)
    obtain ⟨lamStar, hlamStar_mem⟩ := off_hyperplane_row_mem_clarkeGradSubdiff hOut α X y a b wBar
      ha_nn (fun l ↦ by rw [ha_norm l]; positivity) hb_align hc_ne hw_eq hoff lam hG_mem
    exact ⟨ha_norm, hw_norm, hb_align, ⟨qL, hqL, hw_eq⟩,
      isNonzeroClarkeSphereKKTPoint_iff.2 ⟨isClarkeSphereKKTPoint_iff.2
        ⟨hb0_norm, lamStar, hlamStar_mem⟩, hred_ne⟩⟩
  · rintro ⟨ha_norm, hw_norm, hb_align, hw_align, hb0_kkt⟩
    exact thm_leaky_relu_kkt_ne_one_suff hOut α X y wBar hnorm_eq ha_nn ha_norm hw_norm
      hb_align hw_align hb0_kkt

/-! ### 4. Three-Layer Counterexample (`L = 3, α = 0`) and Non-Vacuity Witness -/

/-- Counterexample refuting unconditional necessity in Theorem 3(i) at
depth `L = 3` (`m = 1`, `dims = ![2, 2, 1, 1]`) and `α = 0` (ReLU) on a sample kink hyperplane:
`rankOneWeights a b wBar` satisfies all balancing, norm, non-negativity, and alignment assumptions
and is a non-zero Clarke sphere KKT point of `ffNCF (leakyReLU 0) X y`, yet `b 0` is not a Clarke
sphere KKT point of `reducedNCF (leakyReLU 0) 2 X y`. -/
theorem leaky_relu_kkt_three_layer_counterexample :
    let dims : Fin (1 + 2 + 1) → ℕ := ![2, 2, 1, 1]
    ∃ (X : Fin 3 → EuclideanSpace ℝ (Fin (dims 0))) (y : EuclideanSpace ℝ (Fin 3))
      (a : ∀ l : Fin 2, EuclideanSpace ℝ (Fin (dims l.castSucc.succ)))
      (b : ∀ l : Fin 2, EuclideanSpace ℝ (Fin (dims l.castSucc.castSucc)))
      (wBar : EuclideanSpace ℝ (Fin (dims (Fin.last 1).castSucc.succ))),
      dims (Fin.last 3) = 1 ∧ (∀ l : Fin 2, ‖a l‖ = ‖b l‖) ∧
      (∀ l : Fin 2, VecNonneg (a l)) ∧ (∀ l : Fin 1, VecNonneg (b l.succ)) ∧
      IsNonzeroClarkeSphereKKTPoint 1 (ffNCF (leakyReLU 0) X y) (rankOneWeights a b wBar) ∧
      ¬ IsNonzeroClarkeSphereKKTPoint (1 / Real.sqrt 3)
        (reducedNCF (leakyReLU 0) 2 X y) (b 0) := by
  let dims : Fin (1 + 2 + 1) → ℕ := ![2, 2, 1, 1]
  have : ∀ k : Fin 4, NeZero (dims k) := fun k ↦ by fin_cases k <;> exact ⟨by decide⟩
  let c : ℝ := (3 : ℝ) ^ (-(1 / 4 : ℝ))
  have hc_pos : 0 < c := by positivity
  have hc2 : c ^ 2 = 1 / Real.sqrt 3 := by
    dsimp only [c]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show (-(1 / 4 : ℝ)) * (2 : ℕ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      inv_eq_one_div]
  have hc4 : c ^ 4 = 1 / 3 := by
    rw [show c ^ 4 = (c ^ 2) ^ 2 by ring, hc2, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hc2_lt : c ^ 2 < 1 := by
    rw [hc2, div_lt_one (by positivity)]; exact (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  let X : Fin 3 → ES (dims 0) :=
    ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![0, -1]]
  let y : ES 3 := WithLp.toLp 2 ![1, 1, -1]
  let a : ∀ l : Fin 2, ES (dims l.castSucc.succ) :=
    Fin.cases (motive := fun l ↦ ES (dims l.castSucc.succ)) (WithLp.toLp 2 ![c, 0])
      (Fin.cases (motive := fun j : Fin 1 ↦ ES (dims j.succ.castSucc.succ))
        (WithLp.toLp 2 ![c]) fun k ↦ k.elim0)
  let b : ∀ l : Fin 2, ES (dims l.castSucc.castSucc) :=
    Fin.cases (motive := fun l ↦ ES (dims l.castSucc.castSucc)) (WithLp.toLp 2 ![c, 0])
      (Fin.cases (motive := fun j : Fin 1 ↦ ES (dims j.succ.castSucc.castSucc))
        (WithLp.toLp 2 ![c, 0]) fun k ↦ k.elim0)
  let wBar : ES (dims (Fin.last 1).castSucc.succ) := WithLp.toLp 2 ![c ^ 2]
  let W₀ : FFWeights dims := rankOneWeights a b wBar
  have hnorm_eq : ∀ l : Fin 2, ‖a l‖ = ‖b l‖ := Fin.cases rfl fun j ↦ by
    rcases Fin.eq_zero j with rfl
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : 2 ≠ 0)).1 ?_
    have h1 : ‖(WithLp.toLp 2 ![c] : ES 1)‖ ^ 2 = c ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp
    have h2 : ‖(WithLp.toLp 2 ![c, 0] : ES 2)‖ ^ 2 = c ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
    change ‖(WithLp.toLp 2 ![c] : ES 1)‖ ^ 2 = ‖(WithLp.toLp 2 ![c, 0] : ES 2)‖ ^ 2
    rw [h1, h2]
  have ha_nn : ∀ l : Fin 2, VecNonneg (a l) := Fin.cases
    (vecNonneg_iff.2 fun r ↦ by
      fin_cases r
      · change 0 ≤ c; exact hc_pos.le
      · change 0 ≤ (0 : ℝ); exact le_rfl)
    (fun j ↦ by
      rcases Fin.eq_zero j with rfl
      exact vecNonneg_iff.2 fun r ↦ by
        fin_cases r
        change 0 ≤ c; exact hc_pos.le)
  have hb_nn : ∀ l : Fin 1, VecNonneg (b l.succ) := fun j ↦ by
    rcases Fin.eq_zero j with rfl
    exact vecNonneg_iff.2 fun r ↦ by
      fin_cases r
      · change 0 ≤ c; exact hc_pos.le
      · change 0 ≤ (0 : ℝ); exact le_rfl
  have ha_norm : ∀ l : Fin 2, ‖a l‖ ^ 2 = 1 / Real.sqrt ((1 : ℕ) + 2 : ℝ) := Fin.cases
    (by
      have h0 : ‖(WithLp.toLp 2 ![c, 0] : ES 2)‖ ^ 2 = c ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
      change ‖(WithLp.toLp 2 ![c, 0] : ES 2)‖ ^ 2 = _
      rw [h0, hc2]; norm_num)
    fun j ↦ by
      rcases Fin.eq_zero j with rfl
      have h1 : ‖(WithLp.toLp 2 ![c] : ES 1)‖ ^ 2 = c ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp
      change ‖(WithLp.toLp 2 ![c] : ES 1)‖ ^ 2 = _
      rw [h1, hc2]; norm_num
  have hw_norm : ‖wBar‖ ^ 2 = 1 / ((1 : ℕ) + 2 : ℝ) := by
    have hw : ‖(WithLp.toLp 2 ![c ^ 2] : ES 1)‖ ^ 2 = (c ^ 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp
    change ‖(WithLp.toLp 2 ![c ^ 2] : ES 1)‖ ^ 2 = _
    rw [hw, show (c ^ 2) ^ 2 = c ^ 4 by ring, hc4]; norm_num
  have hW_norm : ‖W₀‖ ^ 2 = 1 :=
    rankOne_norm_sq_eq_one rfl a b wBar hnorm_eq ha_norm hw_norm
  have hrelu_of_nn {z : ℝ} (hz : 0 ≤ z) : leakyReLU 0 z = z := by
    rw [leakyReLU_apply, zero_mul, max_eq_left hz]
  have hrelu_of_np {z : ℝ} (hz : z ≤ 0) : leakyReLU 0 z = 0 := by
    rw [leakyReLU_apply, zero_mul, max_eq_right hz]
  have hW0_val : ffNCF (leakyReLU 0) X y W₀ = c ^ 6 := by
    have hfac : HasRankOneFactorization 0 a b :=
      (hasRankOneFactorization_iff 0 a b).2 (Or.inr ⟨ha_nn, hb_nn⟩)
    have hσ : polyLeakyReLU (0 : ℝ) 1 = leakyReLU 0 := funext (polyLeakyReLU_one_exp 0)
    rw [← hσ, ffNCF_rankOne (dims := dims) rfl (p := 1) wBar hfac X y, hσ]
    have hgam0 : gammaBar 1 a b wBar 0 = c ^ 2 := by
      change gammaBar 1 a b wBar (0 : Fin 1).castSucc = _
      rw [gammaBar_def, nextVec_castSucc]
      change ⟪(WithLp.toLp 2 ![c, 0] : ES 2), vecPow 1 (WithLp.toLp 2 ![c, 0])⟫_ℝ = _
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp [vecPow_ofLp, sq]
    have hgam1 : gammaBar 1 a b wBar (Fin.last 1) = c ^ 3 := by
      rw [gammaBar_def, nextVec_last]
      change ⟪(WithLp.toLp 2 ![c ^ 2] : ES 1), vecPow 1 (WithLp.toLp 2 ![c])⟫_ℝ = _
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]
      simp [vecPow_ofLp]; ring
    have hls1 : lowerScale 1 a b wBar (Fin.last 1) = c ^ 2 := by
      change lowerScale 1 a b wBar (0 : Fin 1).succ = _
      rw [lowerScale_succ, show (0 : Fin 1).castSucc = 0 from rfl,
        lowerScale_zero, one_mul, pow_one, hgam0]
    have htot : totalScale 1 a b wBar = c ^ 5 := by
      rw [totalScale_def, hls1, hgam1]; ring
    have hred : reducedNCF (leakyReLU 0) 2 X y (b 0) = c := by
      rw [reducedNCF_apply, Fin.sum_univ_three]
      have h0 : ⟪X 0, b 0⟫_ℝ = c := by
        change ⟪(WithLp.toLp 2 ![1, 0] : ES 2), WithLp.toLp 2 ![c, 0]⟫_ℝ = c
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp
      have h1 : ⟪X 1, b 0⟫_ℝ = 0 := by
        change ⟪(WithLp.toLp 2 ![0, 1] : ES 2), WithLp.toLp 2 ![c, 0]⟫_ℝ = 0
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp
      have h2 : ⟪X 2, b 0⟫_ℝ = 0 := by
        change ⟪(WithLp.toLp 2 ![0, -1] : ES 2), WithLp.toLp 2 ![c, 0]⟫_ℝ = 0
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp
      simp only [h0, h1, h2, Function.iterate_succ_apply', Function.iterate_zero, id_eq,
        hrelu_of_nn hc_pos.le, hrelu_of_nn le_rfl]
      change (1 : ℝ) * c + 1 * 0 + (-1 : ℝ) * 0 = c; ring
    rw [htot, hred]; ring
  have hW0_ne : ffNCF (leakyReLU 0) X y W₀ ≠ 0 := by rw [hW0_val]; positivity
  let lam : ℝ := -3 * c ^ 6
  have hgrad_mem : -(lam • W₀) ∈
      VariationalAnalysis.clarkeGradSubdiff (ffNCF (leakyReLU 0) X y) W₀ := by
    let Wk : ℕ → FFWeights dims := fun k ↦
      let t : ℝ := (1 / 2 : ℝ) ^ (k + 2)
      FFWeights.ofMat fun l ↦ Matrix.of fun r c' ↦
        if l.1 = 0 then
          if r.1 = 0 then (if c'.1 = 0 then c ^ 2 else t ^ 3)
          else (if c'.1 = 0 then -t ^ 2 else t)
        else if l.1 = 1 then (if c'.1 = 0 then c ^ 2 else -t)
        else c ^ 2
    have ht_pos (k : ℕ) : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 2) := by positivity
    have ht_lt1 (k : ℕ) : (1 / 2 : ℝ) ^ (k + 2) < 1 :=
      pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    have hsum2 {N : ℕ} (hN : N = 2) (g : Fin N → ℝ) :
        (∑ i, g i) = g ⟨0, by omega⟩ + g ⟨1, by omega⟩ := by
      subst hN; exact Fin.sum_univ_two g
    have hW0_000 : W₀.mat 0 0 0 = c ^ 2 := by
      change (rankOneWeights a b wBar).mat (0 : Fin 2).castSucc 0 0 = c ^ 2
      rw [rankOneWeights_mat_castSucc, vecOuter_apply]
      change c * c = c ^ 2; ring
    have hW0_001 : W₀.mat 0 0 1 = 0 := by
      change (rankOneWeights a b wBar).mat (0 : Fin 2).castSucc 0 1 = 0
      rw [rankOneWeights_mat_castSucc, vecOuter_apply]
      change c * 0 = 0; ring
    have hW0_010 : W₀.mat 0 1 0 = 0 := by
      change (rankOneWeights a b wBar).mat (0 : Fin 2).castSucc 1 0 = 0
      rw [rankOneWeights_mat_castSucc, vecOuter_apply]
      change 0 * c = 0; ring
    have hW0_011 : W₀.mat 0 1 1 = 0 := by
      change (rankOneWeights a b wBar).mat (0 : Fin 2).castSucc 1 1 = 0
      rw [rankOneWeights_mat_castSucc, vecOuter_apply]
      change 0 * 0 = 0; ring
    have hW0_100 : W₀.mat 1 0 0 = c ^ 2 := by
      change (rankOneWeights a b wBar).mat (1 : Fin 2).castSucc 0 0 = c ^ 2
      rw [rankOneWeights_mat_castSucc, vecOuter_apply]
      change (a (0 : Fin 1).succ).ofLp 0 * (b (0 : Fin 1).succ).ofLp 0 = c ^ 2
      change c * c = c ^ 2; ring
    have hW0_101 : W₀.mat 1 0 1 = 0 := by
      change (rankOneWeights a b wBar).mat (1 : Fin 2).castSucc 0 1 = 0
      rw [rankOneWeights_mat_castSucc, vecOuter_apply]
      change (a (0 : Fin 1).succ).ofLp 0 * (b (0 : Fin 1).succ).ofLp 1 = 0
      change c * 0 = 0; ring
    have hW0_200 : W₀.mat 2 0 0 = c ^ 2 := by
      change (rankOneWeights a b wBar).mat (Fin.last 2) 0 0 = c ^ 2
      rw [rankOneWeights_mat_last, Matrix.of_apply]
      change c ^ 2 = c ^ 2; rfl
    have hv0_3 : (0 : Fin 3).1 = 0 := rfl
    have hv1_3 : (1 : Fin 3).1 = 1 := rfl
    have hv2_3 : (2 : Fin 3).1 = 2 := rfl
    have hWk_000 (k : ℕ) : (Wk k).mat 0 0 0 = c ^ 2 := by
      dsimp only [Wk]; rw [FFWeights.mat_ofMat, Matrix.of_apply]
      have hr : (0 : Fin (dims (0 : Fin 3).succ)).1 = 0 := rfl
      have hc0 : (0 : Fin (dims (0 : Fin 3).castSucc)).1 = 0 := rfl
      rw [hv0_3, hr, hc0]; rfl
    have hWk_001 (k : ℕ) : (Wk k).mat 0 0 1 = ((1 / 2 : ℝ) ^ (k + 2)) ^ 3 := by
      dsimp only [Wk]; rw [FFWeights.mat_ofMat, Matrix.of_apply]
      have hr : (0 : Fin (dims (0 : Fin 3).succ)).1 = 0 := rfl
      have hc1 : (1 : Fin (dims (0 : Fin 3).castSucc)).1 = 1 := rfl
      rw [hv0_3, hr, hc1]; rfl
    have hWk_010 (k : ℕ) : (Wk k).mat 0 1 0 = -((1 / 2 : ℝ) ^ (k + 2)) ^ 2 := by
      dsimp only [Wk]; rw [FFWeights.mat_ofMat, Matrix.of_apply]
      have hr : (1 : Fin (dims (0 : Fin 3).succ)).1 = 1 := rfl
      have hc0 : (0 : Fin (dims (0 : Fin 3).castSucc)).1 = 0 := rfl
      rw [hv0_3, hr, hc0]; rfl
    have hWk_011 (k : ℕ) : (Wk k).mat 0 1 1 = (1 / 2 : ℝ) ^ (k + 2) := by
      dsimp only [Wk]; rw [FFWeights.mat_ofMat, Matrix.of_apply]
      have hr : (1 : Fin (dims (0 : Fin 3).succ)).1 = 1 := rfl
      have hc1 : (1 : Fin (dims (0 : Fin 3).castSucc)).1 = 1 := rfl
      rw [hv0_3, hr, hc1]; rfl
    have hWk_100 (k : ℕ) : (Wk k).mat 1 0 0 = c ^ 2 := by
      dsimp only [Wk]; rw [FFWeights.mat_ofMat, Matrix.of_apply]
      have hc0 : (0 : Fin (dims (1 : Fin 3).castSucc)).1 = 0 := rfl
      rw [hv1_3, hc0]; rfl
    have hWk_101 (k : ℕ) : (Wk k).mat 1 0 1 = -(1 / 2 : ℝ) ^ (k + 2) := by
      dsimp only [Wk]; rw [FFWeights.mat_ofMat, Matrix.of_apply]
      have hc1 : (1 : Fin (dims (1 : Fin 3).castSucc)).1 = 1 := rfl
      rw [hv1_3, hc1]; rfl
    have hWk_200 (k : ℕ) : (Wk k).mat 2 0 0 = c ^ 2 := by
      dsimp only [Wk]; rw [FFWeights.mat_ofMat, Matrix.of_apply]
      rw [hv2_3]; rfl
    have hWk_lim : Tendsto Wk atTop (𝓝 W₀) := by
      refine tendsto_FFWeights_of_mat fun l r c' ↦ ?_
      have ht_lim : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 2)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
          (tendsto_add_atTop_nat 2)
      have hpow2 : Tendsto (fun k ↦ ((1 / 2 : ℝ) ^ (k + 2)) ^ 2) atTop (𝓝 0) := by
        simpa using ht_lim.pow 2
      have hpow3 : Tendsto (fun k ↦ ((1 / 2 : ℝ) ^ (k + 2)) ^ 3) atTop (𝓝 0) := by
        simpa using ht_lim.pow 3
      fin_cases l
      · fin_cases r <;> fin_cases c'
        · change Tendsto (fun k ↦ (Wk k).mat 0 0 0) atTop (𝓝 (W₀.mat 0 0 0))
          simp_rw [hWk_000, hW0_000]; exact tendsto_const_nhds
        · change Tendsto (fun k ↦ (Wk k).mat 0 0 1) atTop (𝓝 (W₀.mat 0 0 1))
          simp_rw [hWk_001, hW0_001]; exact hpow3
        · change Tendsto (fun k ↦ (Wk k).mat 0 1 0) atTop (𝓝 (W₀.mat 0 1 0))
          simp_rw [hWk_010, hW0_010]; simpa using hpow2.neg
        · change Tendsto (fun k ↦ (Wk k).mat 0 1 1) atTop (𝓝 (W₀.mat 0 1 1))
          simp_rw [hWk_011, hW0_011]; exact ht_lim
      · fin_cases r; fin_cases c'
        · change Tendsto (fun k ↦ (Wk k).mat 1 0 0) atTop (𝓝 (W₀.mat 1 0 0))
          simp_rw [hWk_100, hW0_100]; exact tendsto_const_nhds
        · change Tendsto (fun k ↦ (Wk k).mat 1 0 1) atTop (𝓝 (W₀.mat 1 0 1))
          simp_rw [hWk_101, hW0_101]; simpa using ht_lim.neg
      · fin_cases r; fin_cases c'
        change Tendsto (fun k ↦ (Wk k).mat 2 0 0) atTop (𝓝 (W₀.mat 2 0 0))
        simp_rw [hWk_200, hW0_200]; exact tendsto_const_nhds
    let mkC (l : Fin 3) (r : Fin (dims l.succ)) (c' : Fin (dims l.castSucc)) :
        FFWeights dims → ℝ := fun W ↦ W.mat l r c'
    have hmkC_cont (l r c') : Continuous (mkC l r c') := by
      let cleW := PiLp.continuousLinearEquiv 2 ℝ
        (fun l' : Fin 3 ↦ EuclideanSpace ℝ (Fin (dims l'.succ) × Fin (dims l'.castSucc)))
      let cleM := PiLp.continuousLinearEquiv 2 ℝ
        (fun _ : Fin (dims l.succ) × Fin (dims l.castSucc) ↦ ℝ)
      let clm : FFWeights dims →L[ℝ] ℝ := (ContinuousLinearMap.proj (r, c')).comp
        (cleM.toContinuousLinearMap.comp ((ContinuousLinearMap.proj l).comp
          cleW.toContinuousLinearMap))
      exact (show mkC l r c' = clm from funext fun W ↦ FFWeights.mat_apply W l r c') ▸
        clm.continuous
    have hmkC_cd (l r c') : ContDiff ℝ 1 (mkC l r c') := by
      let cleW := PiLp.continuousLinearEquiv 2 ℝ
        (fun l' : Fin 3 ↦ EuclideanSpace ℝ (Fin (dims l'.succ) × Fin (dims l'.castSucc)))
      let cleM := PiLp.continuousLinearEquiv 2 ℝ
        (fun _ : Fin (dims l.succ) × Fin (dims l.castSucc) ↦ ℝ)
      let clm : FFWeights dims →L[ℝ] ℝ := (ContinuousLinearMap.proj (r, c')).comp
        (cleM.toContinuousLinearMap.comp ((ContinuousLinearMap.proj l).comp
          cleW.toContinuousLinearMap))
      exact (show mkC l r c' = clm from funext fun W ↦ FFWeights.mat_apply W l r c') ▸
        clm.contDiff
    let U : Set (FFWeights dims) :=
      {W | 0 < W.mat 0 0 0 ∧ W.mat 0 1 0 < 0 ∧ 0 < W.mat 1 0 0 ∧
        0 < W.mat 0 0 1 ∧ 0 < W.mat 0 1 1 ∧
        W.mat 1 0 0 * W.mat 0 0 1 + W.mat 1 0 1 * W.mat 0 1 1 < 0}
    have hU_open : IsOpen U := by
      refine IsOpen.inter (isOpen_Ioi.preimage (hmkC_cont 0 0 0))
        (IsOpen.inter (isOpen_Iio.preimage (hmkC_cont 0 1 0))
          (IsOpen.inter (isOpen_Ioi.preimage (hmkC_cont 1 0 0))
            (IsOpen.inter (isOpen_Ioi.preimage (hmkC_cont 0 0 1))
              (IsOpen.inter (isOpen_Ioi.preimage (hmkC_cont 0 1 1))
                (isOpen_Iio.preimage (((hmkC_cont 1 0 0).mul (hmkC_cont 0 0 1)).add
                  ((hmkC_cont 1 0 1).mul (hmkC_cont 0 1 1))))))))
    have hWk_mem (k : ℕ) : Wk k ∈ U := by
      have ht := ht_pos k
      have hlt := ht_lt1 k
      change 0 < (Wk k).mat 0 0 0 ∧ (Wk k).mat 0 1 0 < 0 ∧ 0 < (Wk k).mat 1 0 0 ∧
        0 < (Wk k).mat 0 0 1 ∧ 0 < (Wk k).mat 0 1 1 ∧
        (Wk k).mat 1 0 0 * (Wk k).mat 0 0 1 + (Wk k).mat 1 0 1 * (Wk k).mat 0 1 1 < 0
      rw [hWk_000, hWk_010, hWk_100, hWk_001, hWk_011, hWk_101]
      refine ⟨pow_pos hc_pos 2, neg_lt_zero.mpr (pow_pos ht 2), pow_pos hc_pos 2,
        pow_pos ht 3, ht, ?_⟩
      have hmul : c ^ 2 * ((1 / 2 : ℝ) ^ (k + 2)) ^ 3 +
          -((1 / 2 : ℝ) ^ (k + 2)) * ((1 / 2 : ℝ) ^ (k + 2)) =
          ((1 / 2 : ℝ) ^ (k + 2)) ^ 2 * (c ^ 2 * (1 / 2 : ℝ) ^ (k + 2) - 1) := by ring
      rw [hmul]
      exact mul_neg_of_pos_of_neg (pow_pos ht 2) (by nlinarith [hc2_lt, hlt, ht])
    have hmon_eq : ∀ W ∈ U, ffNCF (leakyReLU 0) X y W =
        W.mat 2 0 0 * (W.mat 1 0 0 * W.mat 0 0 0) := fun W hW ↦ by
      rcases hW with ⟨hw00, hw01, hw10, hw001, hw011, hlayer2⟩
      have hd_zero : dims 0 = 2 := rfl
      have hd1 : dims (1 : Fin 3).castSucc = 2 := rfl
      have hd2 : dims (Fin.last 2).castSucc = 1 := rfl
      rw [ffNCF_apply, Fin.sum_univ_three]
      have hnet0 : ffNet (leakyReLU 0) W (X 0) = W.mat 2 0 0 * (W.mat 1 0 0 * W.mat 0 0 0) := by
        have hact0 : ffHiddenAct (leakyReLU 0) W (X 0) (0 : Fin 3).castSucc = X 0 :=
          ffHiddenAct_zero _ _ _
        have hact1_0 : (ffHiddenAct (leakyReLU 0) W (X 0) (1 : Fin 3).castSucc).ofLp
            ⟨0, by omega⟩ = W.mat 0 0 0 := by
          change (ffHiddenAct (leakyReLU 0) W (X 0) (0 : Fin 3).succ).ofLp _ = _
          rw [ffHiddenAct_succ, hact0, vecMap_ofLp, matVec_ofLp, Matrix.mulVec, dotProduct,
            hsum2 (rfl : dims (0 : Fin 3).castSucc = 2)]
          have hX00 : (X 0).ofLp ⟨0, by omega⟩ = 1 := rfl
          have hX01 : (X 0).ofLp ⟨1, by omega⟩ = 0 := rfl
          rw [hX00, hX01, mul_one, mul_zero, add_zero]
          change leakyReLU 0 (W.mat 0 0 0) = W.mat 0 0 0; exact hrelu_of_nn hw00.le
        have hact1_1 : (ffHiddenAct (leakyReLU 0) W (X 0) (1 : Fin 3).castSucc).ofLp
            ⟨1, by omega⟩ = 0 := by
          change (ffHiddenAct (leakyReLU 0) W (X 0) (0 : Fin 3).succ).ofLp _ = _
          rw [ffHiddenAct_succ, hact0, vecMap_ofLp, matVec_ofLp, Matrix.mulVec, dotProduct,
            hsum2 (rfl : dims (0 : Fin 3).castSucc = 2)]
          have hX00 : (X 0).ofLp ⟨0, by omega⟩ = 1 := rfl
          have hX01 : (X 0).ofLp ⟨1, by omega⟩ = 0 := rfl
          rw [hX00, hX01, mul_one, mul_zero, add_zero]
          change leakyReLU 0 (W.mat 0 1 0) = 0; exact hrelu_of_np hw01.le
        have hact2_0 : (ffHiddenAct (leakyReLU 0) W (X 0) (Fin.last 2).castSucc).ofLp
            ⟨0, by omega⟩ = W.mat 1 0 0 * W.mat 0 0 0 := by
          change (ffHiddenAct (leakyReLU 0) W (X 0) (1 : Fin 3).succ).ofLp _ = _
          rw [ffHiddenAct_succ, vecMap_ofLp, matVec_ofLp, Matrix.mulVec, dotProduct,
            hsum2 (rfl : dims (1 : Fin 3).castSucc = 2), hact1_0, hact1_1, mul_zero, add_zero]
          change leakyReLU 0 (W.mat 1 0 0 * W.mat 0 0 0) = W.mat 1 0 0 * W.mat 0 0 0
          exact hrelu_of_nn (mul_pos hw10 hw00).le
        rw [ffNet_eq_dotProduct _ (dims := dims) (rfl : dims (Fin.last 3) = 1),
          fin_sum_unique_zero (rfl : dims (Fin.last 2).castSucc = 1), hact2_0]
        change W.mat 2 0 0 * (W.mat 1 0 0 * W.mat 0 0 0) = _
        rfl
      have hnet1 : ffNet (leakyReLU 0) W (X 1) = 0 := by
        have hact0 : ffHiddenAct (leakyReLU 0) W (X 1) (0 : Fin 3).castSucc = X 1 :=
          ffHiddenAct_zero _ _ _
        have hact1_0 : (ffHiddenAct (leakyReLU 0) W (X 1) (1 : Fin 3).castSucc).ofLp
            ⟨0, by omega⟩ = W.mat 0 0 1 := by
          change (ffHiddenAct (leakyReLU 0) W (X 1) (0 : Fin 3).succ).ofLp _ = _
          rw [ffHiddenAct_succ, hact0, vecMap_ofLp, matVec_ofLp, Matrix.mulVec, dotProduct,
            hsum2 (rfl : dims (0 : Fin 3).castSucc = 2)]
          have hX10 : (X 1).ofLp ⟨0, by omega⟩ = 0 := rfl
          have hX11 : (X 1).ofLp ⟨1, by omega⟩ = 1 := rfl
          rw [hX10, hX11, mul_zero, mul_one, zero_add]
          change leakyReLU 0 (W.mat 0 0 1) = W.mat 0 0 1; exact hrelu_of_nn hw001.le
        have hact1_1 : (ffHiddenAct (leakyReLU 0) W (X 1) (1 : Fin 3).castSucc).ofLp
            ⟨1, by omega⟩ = W.mat 0 1 1 := by
          change (ffHiddenAct (leakyReLU 0) W (X 1) (0 : Fin 3).succ).ofLp _ = _
          rw [ffHiddenAct_succ, hact0, vecMap_ofLp, matVec_ofLp, Matrix.mulVec, dotProduct,
            hsum2 (rfl : dims (0 : Fin 3).castSucc = 2)]
          have hX10 : (X 1).ofLp ⟨0, by omega⟩ = 0 := rfl
          have hX11 : (X 1).ofLp ⟨1, by omega⟩ = 1 := rfl
          rw [hX10, hX11, mul_zero, mul_one, zero_add]
          change leakyReLU 0 (W.mat 0 1 1) = W.mat 0 1 1; exact hrelu_of_nn hw011.le
        have hact2 : ffHiddenAct (leakyReLU 0) W (X 1) (Fin.last 2).castSucc = 0 := by
          change ffHiddenAct (leakyReLU 0) W (X 1) (1 : Fin 3).succ = _
          rw [ffHiddenAct_succ]
          ext r; fin_cases r
          rw [vecMap_ofLp, matVec_ofLp, Matrix.mulVec, dotProduct,
            hsum2 (rfl : dims (1 : Fin 3).castSucc = 2), hact1_0, hact1_1]
          change leakyReLU 0 (W.mat 1 0 0 * W.mat 0 0 1 + W.mat 1 0 1 * W.mat 0 1 1) = 0
          exact hrelu_of_np hlayer2.le
        rw [ffNet_eq_dotProduct _ (dims := dims) (rfl : dims (Fin.last 3) = 1), hact2]
        simp
      have hnet2 : ffNet (leakyReLU 0) W (X 2) = 0 := by
        have hact0 : ffHiddenAct (leakyReLU 0) W (X 2) (0 : Fin 3).castSucc = X 2 :=
          ffHiddenAct_zero _ _ _
        have hact1 : ffHiddenAct (leakyReLU 0) W (X 2) (1 : Fin 3).castSucc = 0 := by
          change ffHiddenAct (leakyReLU 0) W (X 2) (0 : Fin 3).succ = 0
          rw [ffHiddenAct_succ, hact0]
          ext r; rw [vecMap_ofLp, matVec_ofLp, Matrix.mulVec, dotProduct,
            hsum2 (rfl : dims (0 : Fin 3).castSucc = 2)]
          have hX20 : (X 2).ofLp ⟨0, by omega⟩ = 0 := rfl
          have hX21 : (X 2).ofLp ⟨1, by omega⟩ = -1 := rfl
          rw [hX20, hX21, mul_zero, zero_add, mul_neg_one]
          fin_cases r
          · change leakyReLU 0 (-W.mat 0 0 1) = 0
            exact hrelu_of_np (neg_lt_zero.mpr hw001).le
          · change leakyReLU 0 (-W.mat 0 1 1) = 0
            exact hrelu_of_np (neg_lt_zero.mpr hw011).le
        have hact2 : ffHiddenAct (leakyReLU 0) W (X 2) (Fin.last 2).castSucc = 0 := by
          change ffHiddenAct (leakyReLU 0) W (X 2) (1 : Fin 3).succ = 0
          rw [ffHiddenAct_succ, hact1]
          ext r; simp [vecMap_ofLp, matVec_ofLp]
        rw [ffNet_eq_dotProduct _ (dims := dims) (rfl : dims (Fin.last 3) = 1), hact2]
        simp
      have hy0 : y.ofLp 0 = 1 := rfl
      have hy1 : y.ofLp 1 = 1 := rfl
      have hy2 : y.ofLp 2 = -1 := rfl
      rw [hy0, hy1, hy2, hnet0, hnet1, hnet2]; ring
    let mon : FFWeights dims → ℝ := fun W ↦ mkC 2 0 0 W * (mkC 1 0 0 W * mkC 0 0 0 W)
    have hmon_cd : ContDiff ℝ 1 mon :=
      (hmkC_cd 2 0 0).mul ((hmkC_cd 1 0 0).mul (hmkC_cd 0 0 0))
    have hWk_diff (k : ℕ) : DifferentiableAt ℝ (ffNCF (leakyReLU 0) X y) (Wk k) :=
      (hmon_cd.differentiable one_ne_zero (Wk k)).congr_of_eventuallyEq
        (Eventually.mono (hU_open.mem_nhds (hWk_mem k)) hmon_eq)
    have hgrad_k (k : ℕ) : gradient (ffNCF (leakyReLU 0) X y) (Wk k) = -(lam • W₀) := by
      have hfd_eq : fderiv ℝ (ffNCF (leakyReLU 0) X y) (Wk k) = fderiv ℝ mon (Wk k) :=
        Filter.EventuallyEq.fderiv_eq (Eventually.mono (hU_open.mem_nhds (hWk_mem k)) hmon_eq)
      have hgr : gradient (ffNCF (leakyReLU 0) X y) (Wk k) = gradient mon (Wk k) := by
        have h1 := hasGradientAt_iff_hasFDerivAt.1 (hWk_diff k).hasGradientAt
        have h2 := hasGradientAt_iff_hasFDerivAt.1
          (hmon_cd.differentiable one_ne_zero (Wk k)).hasGradientAt
        exact (InnerProductSpace.toDual ℝ (FFWeights dims)).injective
          (h1.fderiv.symm.trans (hfd_eq.trans h2.fderiv))
      rw [hgr]
      refine FFWeights.ext_mat fun l ↦ ?_; ext r c'
      have hfd_mon_m : HasFDerivAt mon _ (Wk k) :=
        ((hmkC_cd 2 0 0).differentiable one_ne_zero (Wk k)).hasFDerivAt.mul
          (((hmkC_cd 1 0 0).differentiable one_ne_zero (Wk k)).hasFDerivAt.mul
            ((hmkC_cd 0 0 0).differentiable one_ne_zero (Wk k)).hasFDerivAt)
      have hE_grad : (gradient mon (Wk k)).mat l r c' =
          fderiv ℝ mon (Wk k) (FFWeights.ofMat fun s ↦ Matrix.of fun r' c'' ↦
            if s = l ∧ r'.1 = r.1 ∧ c''.1 = c'.1 then (1 : ℝ) else 0) := by
        let E : FFWeights dims := FFWeights.ofMat fun s ↦ Matrix.of fun r' c'' ↦
          if s = l ∧ r'.1 = r.1 ∧ c''.1 = c'.1 then (1 : ℝ) else 0
        have h1 : fderiv ℝ mon (Wk k) E = ⟪gradient mon (Wk k), E⟫_ℝ :=
          DFunLike.congr_fun
            (hasGradientAt_iff_hasFDerivAt.1
              (hmon_cd.differentiable one_ne_zero (Wk k)).hasGradientAt).fderiv E
        rw [h1, FFWeights.inner_eq, Finset.sum_eq_single l
          (fun s _ hs ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
            rw [FFWeights.mat_ofMat, Matrix.of_apply]; simp [hs])
          (fun h ↦ (h (Finset.mem_univ _)).elim),
          Finset.sum_eq_single r (fun r' _ hr ↦ Finset.sum_eq_zero fun _ _ ↦ by
            rw [FFWeights.mat_ofMat, Matrix.of_apply]
            simp [show r'.1 ≠ r.1 from fun h ↦ hr (Fin.ext h)])
          (fun h ↦ (h (Finset.mem_univ _)).elim),
          Finset.sum_eq_single c' (fun c'' _ hc ↦ by
            rw [FFWeights.mat_ofMat, Matrix.of_apply]
            simp [show c''.1 ≠ c'.1 from fun h ↦ hc (Fin.ext h)])
          (fun h ↦ (h (Finset.mem_univ _)).elim), FFWeights.mat_ofMat, Matrix.of_apply]
        simp
      have hfd_mk (l₀ : Fin 3) (r₀ : Fin (dims l₀.succ)) (c₀ : Fin (dims l₀.castSucc))
          (E : FFWeights dims) : fderiv ℝ (mkC l₀ r₀ c₀) (Wk k) E = E.mat l₀ r₀ c₀ := by
        let cleW := PiLp.continuousLinearEquiv 2 ℝ
          (fun l' : Fin 3 ↦ EuclideanSpace ℝ (Fin (dims l'.succ) × Fin (dims l'.castSucc)))
        let cleM := PiLp.continuousLinearEquiv 2 ℝ
          (fun _ : Fin (dims l₀.succ) × Fin (dims l₀.castSucc) ↦ ℝ)
        let clm : FFWeights dims →L[ℝ] ℝ := (ContinuousLinearMap.proj (r₀, c₀)).comp
          (cleM.toContinuousLinearMap.comp ((ContinuousLinearMap.proj l₀).comp
            cleW.toContinuousLinearMap))
        have hclm : mkC l₀ r₀ c₀ = clm := funext fun W ↦ FFWeights.mat_apply W l₀ r₀ c₀
        rw [hclm, clm.hasFDerivAt.fderiv]; exact (FFWeights.mat_apply E l₀ r₀ c₀).symm
      rw [hE_grad, hfd_mon_m.fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul, hfd_mk, FFWeights.mat_ofMat, Matrix.of_apply]
      rw [mat_neg, mat_smul, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
      have h200 : mkC 2 0 0 (Wk k) = c ^ 2 := hWk_200 k
      have h100 : mkC 1 0 0 (Wk k) = c ^ 2 := hWk_100 k
      have h000 : mkC 0 0 0 (Wk k) = c ^ 2 := hWk_000 k
      rw [h200, h100, h000]
      have hdiag : c ^ 2 * c ^ 2 = -(lam * c ^ 2) := by
        have h8 : c ^ 8 = c ^ 4 * c ^ 4 := by ring
        calc c ^ 2 * c ^ 2 = c ^ 4 := by ring
          _ = 3 * (1 / 3) * c ^ 4 := by ring
          _ = -(lam * c ^ 2) := by dsimp only [lam]; rw [← hc4]; linear_combination -3 * h8
      fin_cases l
      · fin_cases r <;> fin_cases c'
        · refine Eq.trans ?_ (congrArg (fun x ↦ -(lam * x)) hW0_000.symm)
          simpa using hdiag
        · refine Eq.trans ?_ (congrArg (fun x ↦ -(lam * x)) hW0_001.symm)
          simp
        · refine Eq.trans ?_ (congrArg (fun x ↦ -(lam * x)) hW0_010.symm)
          simp
        · refine Eq.trans ?_ (congrArg (fun x ↦ -(lam * x)) hW0_011.symm)
          simp
      · fin_cases r; fin_cases c'
        · refine Eq.trans ?_ (congrArg (fun x ↦ -(lam * x)) hW0_100.symm)
          simpa using hdiag
        · refine Eq.trans ?_ (congrArg (fun x ↦ -(lam * x)) hW0_101.symm)
          simp
      · fin_cases r; fin_cases c'
        refine Eq.trans ?_ (congrArg (fun x ↦ -(lam * x)) hW0_200.symm)
        simpa using hdiag
    have hbj : innerSL ℝ (-(lam • W₀)) ∈
        VariationalAnalysis.bouligandJacobian (ffNCF (leakyReLU 0) X y) W₀ :=
      ⟨Wk, hWk_lim, hWk_diff, tendsto_const_nhds.congr fun k ↦ by
        have h1 : fderiv ℝ (ffNCF (leakyReLU 0) X y) (Wk k) = innerSL ℝ (-(lam • W₀)) := by
          rw [← hgrad_k k]; ext v
          exact DFunLike.congr_fun
            (hasGradientAt_iff_hasFDerivAt.1 (hWk_diff k).hasGradientAt).fderiv v
        exact h1.symm⟩
    rw [VariationalAnalysis.mem_clarkeGradSubdiff_iff,
      ← VariationalAnalysis.clarkeJacobian_eq_clarkeSubdiff
        (VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1
          (locallyLipschitz_ffNCF (locallyLipschitz_leakyReLU 0) X y) W₀)]
    exact VariationalAnalysis.bouligandJacobian_subset_clarkeJacobian _ _ hbj
  have hKKT_ff : IsNonzeroClarkeSphereKKTPoint 1 (ffNCF (leakyReLU 0) X y) W₀ :=
    isNonzeroClarkeSphereKKTPoint_iff.2 ⟨isClarkeSphereKKTPoint_iff.2
      ⟨hW_norm, lam, hgrad_mem⟩, hW0_ne⟩
  have hnot_red : ¬ IsNonzeroClarkeSphereKKTPoint (1 / Real.sqrt 3)
      (reducedNCF (leakyReLU 0) 2 X y) (b 0) := by
    intro hred_kkt
    rcases (isClarkeSphereKKTPoint_iff.1 (isNonzeroClarkeSphereKKTPoint_iff.1 hred_kkt).1).2 with
      ⟨lamStar, hlamStar⟩
    let g₁ : ES (dims 0) := WithLp.toLp 2 ![1, 1]
    have hlin : reducedNCF (leakyReLU 0) 2 X y =ᶠ[𝓝 (b 0)] innerSL ℝ g₁ := by
      have hopen : IsOpen {u : ES (dims 0) | 0 < u.ofLp 0} :=
        isOpen_Ioi.preimage ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _))
      have hmem : (b 0) ∈ {u : ES (dims 0) | 0 < u.ofLp 0} := by simpa [b] using hc_pos
      filter_upwards [hopen.mem_nhds hmem] with u hu
      have hiter2 (z : ℝ) : (leakyReLU 0)^[2] z = leakyReLU 0 z := by
        rw [Function.iterate_succ_apply', Function.iterate_one]
        rcases le_total z 0 with hz | hz
        · rw [hrelu_of_np hz, hrelu_of_np le_rfl]
        · rw [hrelu_of_nn hz, hrelu_of_nn hz]
      have hdiff_abs (z : ℝ) : leakyReLU 0 z - leakyReLU 0 (-z) = z := by
        rcases le_total 0 z with hz | hz
        · rw [hrelu_of_nn hz, hrelu_of_np (neg_nonpos.2 hz), sub_zero]
        · rw [hrelu_of_np hz, hrelu_of_nn (neg_nonneg.2 hz)]; ring
      rw [reducedNCF_apply, Fin.sum_univ_three]
      let u2 : ES 2 := u
      have h0 : ⟪X 0, u⟫_ℝ = u.ofLp 0 := by
        change ⟪(WithLp.toLp 2 ![1, 0] : ES 2), u2⟫_ℝ = u2.ofLp 0
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp
      have h1 : ⟪X 1, u⟫_ℝ = u.ofLp 1 := by
        change ⟪(WithLp.toLp 2 ![0, 1] : ES 2), u2⟫_ℝ = u2.ofLp 1
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp
      have h2 : ⟪X 2, u⟫_ℝ = -u.ofLp 1 := by
        change ⟪(WithLp.toLp 2 ![0, -1] : ES 2), u2⟫_ℝ = -u2.ofLp 1
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp
      simp only [hiter2, h0, h1, h2]
      have hg₁ : innerSL ℝ g₁ u = u.ofLp 0 + u.ofLp 1 := by
        change ⟪(WithLp.toLp 2 ![1, 1] : ES 2), u2⟫_ℝ = u2.ofLp 0 + u2.ofLp 1
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp
      have hy0 : y.ofLp 0 = 1 := rfl
      have hy1 : y.ofLp 1 = 1 := rfl
      have hy2 : y.ofLp 2 = -1 := rfl
      rw [hy0, hy1, hy2, hg₁, one_mul, one_mul, hrelu_of_nn (le_of_lt hu)]
      linarith [hdiff_abs (u.ofLp 1)]
    rw [clarkeGradSubdiff_congr hlin,
      clarkeGradSubdiff_eq_singleton_gradient (innerSL ℝ g₁).contDiff (b 0),
      mem_singleton_iff] at hlamStar
    have hgrad_g₁ : gradient (innerSL ℝ g₁) (b 0) = g₁ :=
      (hasGradientAt_iff_hasFDerivAt.2 (innerSL ℝ g₁).hasFDerivAt).gradient
    rw [hgrad_g₁] at hlamStar
    have hcoord1 := congrArg (fun v : ES (dims 0) ↦ v.ofLp 1) hlamStar
    change -(lamStar * (0 : ℝ)) = 1 at hcoord1
    norm_num at hcoord1
  exact ⟨X, y, a, b, wBar, rfl, hnorm_eq, ha_nn, hb_nn, hKKT_ff, hnot_red⟩

/-- Concrete 3-layer (`m = 1`, `L = 3`, `dims = ![2, 2, 2, 1]`) non-trivial Leaky ReLU (`α = 1 / 2`)
rank-one weight configuration with strictly positive 2-dimensional hidden factors off sample kink
hyperplanes jointly satisfying all hypotheses and conclusions of
`thm_leaky_relu_kkt_ne_one_off_hyperplane`. -/
theorem exists_nonvacuous_leaky_relu_kkt :
    let dims : Fin (1 + 2 + 1) → ℕ := ![2, 2, 2, 1]
    ∃ (X : Fin 1 → EuclideanSpace ℝ (Fin (dims 0))) (y : EuclideanSpace ℝ (Fin 1))
      (a : ∀ l : Fin 2, EuclideanSpace ℝ (Fin (dims l.castSucc.succ)))
      (b : ∀ l : Fin 2, EuclideanSpace ℝ (Fin (dims l.castSucc.castSucc)))
      (wBar : EuclideanSpace ℝ (Fin (dims (Fin.last 1).castSucc.succ))),
      dims (Fin.last 3) = 1 ∧ (∀ l : Fin 2, ‖a l‖ = ‖b l‖) ∧
      (∀ l : Fin 2, ∀ r : Fin (dims l.castSucc.succ), 0 < (a l).ofLp r) ∧
      (∀ l : Fin 1, VecNonneg (b l.succ)) ∧
      (∀ i : Fin 1, X i ≠ 0 → ⟪b 0, X i⟫_ℝ ≠ 0) ∧
      IsNonzeroClarkeSphereKKTPoint 1 (ffNCF (leakyReLU (1 / 2)) X y)
        (rankOneWeights a b wBar) ∧
      IsNonzeroClarkeSphereKKTPoint (1 / Real.sqrt 3) (reducedNCF (leakyReLU (1 / 2)) 2 X y)
        (b 0) := by
  let dims : Fin (1 + 2 + 1) → ℕ := ![2, 2, 2, 1]
  let d : ℝ := Real.sqrt (1 / (2 * Real.sqrt 3))
  have hd_pos : 0 < d := Real.sqrt_pos.2 (by positivity)
  have hd2 : d ^ 2 = 1 / (2 * Real.sqrt 3) := Real.sq_sqrt (by positivity)
  let X : Fin 1 → ES (dims 0) := fun _ ↦ WithLp.toLp 2 ![1, 1]
  let y : ES 1 := WithLp.toLp 2 ![1]
  let v2 : ES 2 := WithLp.toLp 2 ![d, d]
  let a : ∀ l : Fin 2, ES (dims l.castSucc.succ) :=
    Fin.cases (motive := fun l ↦ ES (dims l.castSucc.succ)) v2
      (Fin.cases (motive := fun j : Fin 1 ↦ ES (dims j.succ.castSucc.succ)) v2
        fun k ↦ k.elim0)
  let b : ∀ l : Fin 2, ES (dims l.castSucc.castSucc) :=
    Fin.cases (motive := fun l ↦ ES (dims l.castSucc.castSucc)) v2
      (Fin.cases (motive := fun j : Fin 1 ↦ ES (dims j.succ.castSucc.castSucc)) v2
        fun k ↦ k.elim0)
  let wBar : ES (dims (Fin.last 1).castSucc.succ) :=
    (1 / (3 : ℝ) ^ (1 / 4 : ℝ)) • a (Fin.last 1)
  have hv2_norm : ‖v2‖ ^ 2 = 1 / Real.sqrt 3 := by
    change ‖WithLp.toLp 2 ![d, d]‖ ^ 2 = _
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [hd2]; ring
  have ha_pos : ∀ l : Fin 2, ∀ r : Fin (dims l.castSucc.succ), 0 < (a l).ofLp r := by
    intro l
    refine Fin.cases ?_ (fun j ↦ ?_) l
    · intro r; fin_cases r
      · change 0 < d; exact hd_pos
      · change 0 < d; exact hd_pos
    · rcases Fin.eq_zero j with rfl; intro r; fin_cases r
      · change 0 < d; exact hd_pos
      · change 0 < d; exact hd_pos
  have ha_nn : ∀ l : Fin 2, VecNonneg (a l) := fun l ↦ vecNonneg_iff.2 fun r ↦ (ha_pos l r).le
  have hb_nn : ∀ l : Fin 1, VecNonneg (b l.succ) := fun l ↦ by
    rcases Fin.eq_zero l with rfl
    exact vecNonneg_iff.2 fun r ↦ by
      fin_cases r
      · change 0 ≤ d; exact hd_pos.le
      · change 0 ≤ d; exact hd_pos.le
  have ha_norm : ∀ l : Fin 2, ‖a l‖ ^ 2 = 1 / Real.sqrt ((1 : ℕ) + 2 : ℝ) := by
    intro l
    refine Fin.cases ?_ (fun j ↦ ?_) l
    · change ‖v2‖ ^ 2 = _; rw [hv2_norm]; norm_num
    · rcases Fin.eq_zero j with rfl; change ‖v2‖ ^ 2 = _; rw [hv2_norm]; norm_num
  have hnorm_eq : ∀ l : Fin 2, ‖a l‖ = ‖b l‖ := by
    intro l
    refine Fin.cases rfl (fun j ↦ ?_) l
    rcases Fin.eq_zero j with rfl; rfl
  have hw_norm : ‖wBar‖ ^ 2 = 1 / ((1 : ℕ) + 2 : ℝ) := by
    change ‖(1 / (3 : ℝ) ^ (1 / 4 : ℝ)) • a (Fin.last 1)‖ ^ 2 = _
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, div_pow, one_pow,
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ha_norm (Fin.last 1)]
    rw [show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num,
      show ((1 : ℕ) + 2 : ℝ) = 3 by norm_num,
      Real.sqrt_eq_rpow, div_mul_div_comm, one_mul, ← Real.rpow_add (by norm_num)]
    norm_num
  have hinner0 : ⟪b 0, X 0⟫_ℝ = 2 * d := by
    change ⟪(WithLp.toLp 2 ![d, d] : ES 2), WithLp.toLp 2 ![1, 1]⟫_ℝ = _
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp; ring
  have hoff : ∀ i : Fin 1, X i ≠ 0 → ⟪b 0, X i⟫_ℝ ≠ 0 := fun i _ ↦ by
    rcases Fin.eq_zero i with rfl; rw [hinner0]; positivity
  have hb0_kkt : IsNonzeroClarkeSphereKKTPoint (1 / Real.sqrt 3)
      (reducedNCF (leakyReLU (1 / 2)) 2 X y) (b 0) := by
    let g_lin : ES (dims 0) := WithLp.toLp 2 ![1, 1]
    let f_lin : ES (dims 0) →L[ℝ] ℝ := innerSL ℝ g_lin
    have hlin : reducedNCF (leakyReLU (1 / 2)) 2 X y =ᶠ[𝓝 (b 0)] f_lin := by
      have hopen : IsOpen {u : ES (dims 0) | 0 < ⟪X 0, u⟫_ℝ} :=
        isOpen_Ioi.preimage (innerSL ℝ (X 0)).continuous
      have hmem : b 0 ∈ {u : ES (dims 0) | 0 < ⟪X 0, u⟫_ℝ} := by
        change 0 < ⟪X 0, b 0⟫_ℝ; rw [real_inner_comm, hinner0]; positivity
      filter_upwards [hopen.mem_nhds hmem] with u hu
      rw [reducedNCF_apply, Fin.sum_univ_one]
      have hpos_it (z : ℝ) (hz : 0 ≤ z) : (leakyReLU (1 / 2))^[2] z = z := by
        have h1 (w : ℝ) (hw : 0 ≤ w) : leakyReLU (1 / 2) w = w := by
          rw [leakyReLU_apply, max_eq_left (by linarith)]
        rw [Function.iterate_succ_apply', Function.iterate_one, h1 z hz, h1 z hz]
      have hy0 : y.ofLp 0 = 1 := rfl
      rw [hy0, one_mul, hpos_it _ hu.le]
      rfl
    have hb0_grad : gradient f_lin (b 0) = g_lin :=
      (hasGradientAt_iff_hasFDerivAt.2 f_lin.hasFDerivAt).gradient
    have hg_eq : g_lin = -((-d⁻¹) • b 0) := by
      have hb0_eq : b 0 = v2 := rfl
      rw [hb0_eq]; ext r; fin_cases r
      · change (1 : ℝ) = -((-d⁻¹) * d); simp [hd_pos.ne']
      · change (1 : ℝ) = -((-d⁻¹) * d); simp [hd_pos.ne']
    have hred_ne : reducedNCF (leakyReLU (1 / 2)) 2 X y (b 0) ≠ 0 := by
      rw [hlin.self_of_nhds]
      change ⟪g_lin, b 0⟫_ℝ ≠ 0
      rw [show g_lin = X 0 from rfl, real_inner_comm, hinner0]; positivity
    refine isNonzeroClarkeSphereKKTPoint_iff.2 ⟨isClarkeSphereKKTPoint_iff.2
      ⟨show ‖b 0‖ ^ 2 = 1 / Real.sqrt 3 from hv2_norm, -d⁻¹, ?_⟩, hred_ne⟩
    rw [clarkeGradSubdiff_congr hlin,
      clarkeGradSubdiff_eq_singleton_gradient f_lin.contDiff (b 0),
      mem_singleton_iff, hb0_grad, hg_eq]
  have hKKT := (thm_leaky_relu_kkt_ne_one_off_hyperplane (m := 1) (dims := dims) rfl (1 / 2) X y
    wBar hnorm_eq ha_nn hb_nn hoff).2 ⟨ha_norm, hw_norm, fun l ↦ by
      rcases Fin.eq_zero l with rfl; rfl,
      ⟨1, Or.inl rfl, by
        change (1 / (3 : ℝ) ^ (1 / 4 : ℝ)) • a (Fin.last 1) =
          (1 / ((1 : ℕ) + 2 : ℝ) ^ (1 / 4 : ℝ)) • a (Fin.last 1)
        rw [show ((1 : ℕ) + 2 : ℝ) = 3 by norm_num]⟩,
      by
        rw [show (1 / Real.sqrt ((1 : ℕ) + 2 : ℝ)) = 1 / Real.sqrt 3 by norm_num]
        exact hb0_kkt⟩
  exact ⟨X, y, a, b, wBar, rfl, hnorm_eq, ha_pos, hb_nn, hoff, hKKT, hb0_kkt⟩

end Papers.arxiv_2403_08121
