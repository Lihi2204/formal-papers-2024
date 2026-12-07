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

public import Papers.arxiv_2403_08121.LeakyReLUKKTLinear

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Sufficiency Direction for Nonlinear Leaky ReLU Rank-One KKT Points

Unconditional sufficiency direction of Theorem 3(i) for deep
Leaky ReLU networks (`L = m + 2 ≥ 2`) at arbitrary slopes `α ∈ ℝ`, supporting
`Papers/arxiv_2403_08121/LeakyReLUKKT.lean` for Akshay Kumar and Jarvis Haupt, *"Early
Directional Convergence in Deep Homogeneous Neural Networks for Small Initializations"*,
`arXiv:2403.08121v3` (2025), verified under standard Lean axioms.

## Main declarations

- `thm_leaky_relu_kkt_ne_one_suff_aux`

## Source correspondence

- Nonlinear sufficiency direction (Theorem 3(i), `main.tex`,
  lines 285–294 and 1251–1371): `thm_leaky_relu_kkt_ne_one_suff_aux`.
-/

public section

open Filter Set
open scoped Topology NNReal Pointwise InnerProductSpace Matrix

namespace Papers.arxiv_2403_08121

private abbrev ES (d : ℕ) := EuclideanSpace ℝ (Fin d)

private noncomputable def dualSymm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] : (H →L[ℝ] ℝ) →ₗ[ℝ] H :=
  (InnerProductSpace.toDual ℝ H).symm.toLinearMap

@[simp]
private lemma innerSL_dualSymm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (ξ : H →L[ℝ] ℝ) :
    innerSL ℝ (dualSymm ξ) = ξ := by
  ext w; exact InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := H) (y := ξ) (x := w)

private lemma dualSymm_innerSL {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (v : H) :
    dualSymm (innerSL ℝ v) = v := ext_inner_right ℝ fun w ↦ by
  change innerSL ℝ (dualSymm (innerSL ℝ v)) w = ⟪v, w⟫_ℝ; rw [innerSL_dualSymm]; rfl

private lemma fin_sum_unique_zero {N : ℕ} (hN : N = 1) (g : Fin N → ℝ) :
    (∑ r, g r) = g ⟨0, by omega⟩ := by
  rw [show (Finset.univ : Finset (Fin N)) = {⟨0, by omega⟩} by
    ext r; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Fin.ext (Nat.lt_one_iff.mp (lt_of_lt_of_eq r.2 hN)), Finset.sum_singleton]

private lemma mat_add {L : ℕ} {dims : Fin (L + 1) → ℕ} (W₁ W₂ : FFWeights dims) (l : Fin L) :
    (W₁ + W₂).mat l = W₁.mat l + W₂.mat l := by ext r c; simp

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

private lemma locallyLipschitz_sum_real {E ι : Type*} [SeminormedAddCommGroup E]
    (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, LocallyLipschitz (f i)) :
    LocallyLipschitz (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (LipschitzWith.const (0 : ℝ)).locallyLipschitz
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]; intro x
      obtain ⟨Ka, Ua, hUa, haL⟩ := hf a (Finset.mem_insert_self a s) x
      obtain ⟨Ks, Us, hUs, hsL⟩ := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) x
      exact ⟨Ka + Ks, Ua ∩ Us, Filter.inter_mem hUa hUs,
        (haL.mono inter_subset_left).add (hsL.mono inter_subset_right)⟩

private lemma locallyLipschitz_reducedNCF {d n : ℕ} (α : ℝ) (numIter : ℕ)
    (X : Fin n → ES d) (y : ES n) :
    LocallyLipschitz (reducedNCF (leakyReLU α) numIter X y) := by
  rw [reducedNCF_def]
  refine locallyLipschitz_sum_real Finset.univ fun i _ ↦ ?_
  have hmul : LocallyLipschitz (fun t : ℝ ↦ y.ofLp i * t) :=
    (LipschitzWith.of_le_add_mul ⟨|y.ofLp i|, abs_nonneg _⟩ fun a b ↦ by
      simp only [Real.dist_eq]
      change y.ofLp i * a ≤ y.ofLp i * b + |y.ofLp i| * |a - b|
      have h1 : y.ofLp i * a - y.ofLp i * b ≤ |y.ofLp i| * |a - b| := by
        rw [← mul_sub, ← abs_mul]; exact le_abs_self _
      linarith).locallyLipschitz
  have hit : ∀ q : ℕ, LocallyLipschitz ((leakyReLU α)^[q]) := fun q ↦ by
    induction q with
    | zero => exact LipschitzWith.id.locallyLipschitz
    | succ q ih =>
        rw [show (leakyReLU α)^[q + 1] = leakyReLU α ∘ (leakyReLU α)^[q] from
          funext fun x ↦ Function.iterate_succ_apply' _ _ _]
        exact (locallyLipschitz_leakyReLU α).comp ih
  exact hmul.comp ((hit numIter).comp ((innerSL ℝ (X i)).lipschitzWith.locallyLipschitz))

private lemma leakyReLU_smul_nonneg_aux (α : ℝ) {c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    leakyReLU α (c * x) = c * leakyReLU α x := by
  rw [leakyReLU_apply, leakyReLU_apply, show α * (c * x) = c * (α * x) by ring,
    ← mul_max_of_nonneg x (α * x) hc]

private lemma reducedNCF_pos_homog {d n : ℕ} (α : ℝ) (numIter : ℕ)
    (X : Fin n → ES d) (y : ES n) (c : ℝ) (z : ES d) (hc : 0 < c) :
    reducedNCF (leakyReLU α) numIter X y (c • z) =
      c ^ 1 * reducedNCF (leakyReLU α) numIter X y z := by
  rw [pow_one, reducedNCF_apply, reducedNCF_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hit : ∀ q : ℕ, (leakyReLU α)^[q] (c * ⟪X i, z⟫_ℝ) = c * (leakyReLU α)^[q] ⟪X i, z⟫_ℝ := by
    intro q; induction q with
    | zero => simp
    | succ q ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        leakyReLU_smul_nonneg_aux α hc.le]
  rw [real_inner_smul_right, hit numIter]; ring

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

private lemma tendsto_ES_of_coord {d : ℕ} {uk : ℕ → ES d} {u : ES d}
    (hcoord : ∀ c : Fin d, Tendsto (fun k ↦ (uk k).ofLp c) atTop (𝓝 (u.ofLp c))) :
    Tendsto uk atTop (𝓝 u) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun k ↦ ‖uk k - u‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [EuclideanSpace.norm_sq_eq, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    refine tendsto_sum_zero Finset.univ fun c _ ↦ ?_
    simpa [sub_self, zero_pow two_ne_zero] using ((hcoord c).sub_const (u.ofLp c)).pow 2
  simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt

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

private lemma tendsto_nextVec {m : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    {bk : ℕ → ∀ l : Fin (m + 1), ES (dims l.castSucc.castSucc)}
    {b : ∀ l : Fin (m + 1), ES (dims l.castSucc.castSucc)}
    {wBark : ℕ → ES (dims (Fin.last m).castSucc.succ)}
    {wBar : ES (dims (Fin.last m).castSucc.succ)}
    (hb : ∀ l : Fin (m + 1), Tendsto (fun k ↦ bk k l) atTop (𝓝 (b l)))
    (hw : Tendsto wBark atTop (𝓝 wBar)) (l : Fin (m + 1)) :
    Tendsto (fun k ↦ nextVec (bk k) (wBark k) l) atTop (𝓝 (nextVec b wBar l)) :=
  l.lastCases (by simpa [nextVec_last] using hw) fun j ↦ by
    simpa [nextVec_castSucc] using hb j.succ

private lemma tendsto_gammaBar {m : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    {ak : ℕ → ∀ l : Fin (m + 1), ES (dims l.castSucc.succ)}
    {a : ∀ l : Fin (m + 1), ES (dims l.castSucc.succ)}
    {bk : ℕ → ∀ l : Fin (m + 1), ES (dims l.castSucc.castSucc)}
    {b : ∀ l : Fin (m + 1), ES (dims l.castSucc.castSucc)}
    {wBark : ℕ → ES (dims (Fin.last m).castSucc.succ)}
    {wBar : ES (dims (Fin.last m).castSucc.succ)}
    (ha : ∀ l : Fin (m + 1), Tendsto (fun k ↦ ak k l) atTop (𝓝 (a l)))
    (hb : ∀ l : Fin (m + 1), Tendsto (fun k ↦ bk k l) atTop (𝓝 (b l)))
    (hw : Tendsto wBark atTop (𝓝 wBar)) (l : Fin (m + 1)) :
    Tendsto (fun k ↦ gammaBar 1 (ak k) (bk k) (wBark k) l) atTop (𝓝 (gammaBar 1 a b wBar l)) := by
  have hvp (a' : ES (dims l.castSucc.succ)) : vecPow 1 a' = a' := by ext r; simp
  simp only [gammaBar_def, hvp]
  exact (tendsto_nextVec hb hw l).inner (ha l)

private lemma tendsto_lowerScale {m : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    {ak : ℕ → ∀ l : Fin (m + 1), ES (dims l.castSucc.succ)}
    {a : ∀ l : Fin (m + 1), ES (dims l.castSucc.succ)}
    {bk : ℕ → ∀ l : Fin (m + 1), ES (dims l.castSucc.castSucc)}
    {b : ∀ l : Fin (m + 1), ES (dims l.castSucc.castSucc)}
    {wBark : ℕ → ES (dims (Fin.last m).castSucc.succ)}
    {wBar : ES (dims (Fin.last m).castSucc.succ)}
    (ha : ∀ l : Fin (m + 1), Tendsto (fun k ↦ ak k l) atTop (𝓝 (a l)))
    (hb : ∀ l : Fin (m + 1), Tendsto (fun k ↦ bk k l) atTop (𝓝 (b l)))
    (hw : Tendsto wBark atTop (𝓝 wBar)) :
    ∀ l : Fin (m + 1),
      Tendsto (fun k ↦ lowerScale 1 (ak k) (bk k) (wBark k) l) atTop
        (𝓝 (lowerScale 1 a b wBar l)) :=
  Fin.induction (by simp [lowerScale_zero]) fun j ih ↦ by
    simp_rw [lowerScale_succ, pow_one]
    exact ih.mul (tendsto_gammaBar ha hb hw j.castSucc)

private lemma tendsto_upperScale {m : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    {ak : ℕ → ∀ l : Fin (m + 1), ES (dims l.castSucc.succ)}
    {a : ∀ l : Fin (m + 1), ES (dims l.castSucc.succ)}
    {bk : ℕ → ∀ l : Fin (m + 1), ES (dims l.castSucc.castSucc)}
    {b : ∀ l : Fin (m + 1), ES (dims l.castSucc.castSucc)}
    {wBark : ℕ → ES (dims (Fin.last m).castSucc.succ)}
    {wBar : ES (dims (Fin.last m).castSucc.succ)}
    (ha : ∀ l : Fin (m + 1), Tendsto (fun k ↦ ak k l) atTop (𝓝 (a l)))
    (hb : ∀ l : Fin (m + 1), Tendsto (fun k ↦ bk k l) atTop (𝓝 (b l)))
    (hw : Tendsto wBark atTop (𝓝 wBar)) (l : Fin (m + 1)) :
    Tendsto (fun k ↦ upperScale 1 (ak k) (bk k) (wBark k) l) atTop
      (𝓝 (upperScale 1 a b wBar l)) := by
  have haux : ∀ (d : ℕ) (l : Fin (m + 1)), m - l.1 = d →
      Tendsto (fun k ↦ upperScale 1 (ak k) (bk k) (wBark k) l) atTop
        (𝓝 (upperScale 1 a b wBar l)) := by
    intro d
    induction d with
    | zero =>
        intro l hd
        have hl : l = Fin.last m := Fin.ext (by have := l.2; simp; omega)
        rw [hl]
        simp only [upperScale_last]
        exact tendsto_const_nhds
    | succ d ih =>
        intro l hd
        refine l.lastCases (fun h0 ↦ by simp at h0) (fun j hj ↦ ?_) hd
        simp only [upperScale_castSucc, one_pow, pow_one]
        have hsub : m - (j.succ).1 = d := by
          simp only [Fin.val_castSucc, Fin.val_succ] at hj ⊢; omega
        exact (ih j.succ hsub).mul (tendsto_gammaBar ha hb hw j.succ)
  exact haux (m - l.1) l rfl

/-- Auxiliary theorem for unconditional sufficiency (`←`) of Theorem 3(i) at arbitrary depth `L
= m + 2 ≥ 2` and slope `α ∈ ℝ`. -/
theorem thm_leaky_relu_kkt_ne_one_suff_aux {m n : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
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
    IsNonzeroClarkeSphereKKTPoint 1 (ffNCF (leakyReLU α) X y) (rankOneWeights a b wBar) := by
  let W₀ : FFWeights dims := rankOneWeights a b wBar
  let b0 : ES (dims 0) := b 0
  let g := reducedNCF (leakyReLU α) (m + 1) X y
  let f := ffNCF (leakyReLU α) X y
  have hm_pos : (0 : ℝ) < m + 2 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (m + 2 : ℝ) := Real.sqrt_pos.2 hm_pos
  have hdims : ∀ l : Fin (m + 1), 0 < dims l.castSucc.succ := fun l ↦ by
    by_contra! h0
    have hl0 : dims l.castSucc.succ = 0 := Nat.le_zero.1 h0
    have ha0 : a l = 0 := by ext r; exact (hl0 ▸ r).elim0
    have hnorm := ha_norm l
    rw [ha0, norm_zero, zero_pow two_ne_zero] at hnorm
    exact (by positivity : (0 : ℝ) < 1 / Real.sqrt (m + 2 : ℝ)).ne hnorm
  rcases hw_align with ⟨qL, hqL, hw_eq⟩
  have hqL2 : qL ^ 2 = 1 := by rcases hqL with rfl | rfl <;> norm_num
  have hqL_ne : qL ≠ 0 := by rcases hqL with rfl | rfl <;> norm_num
  have hfac : HasRankOneFactorization α a b :=
    (hasRankOneFactorization_iff α a b).2
      (Or.inr ⟨ha_nn, fun j ↦ hb_align j ▸ ha_nn j.castSucc⟩)
  have hσ : polyLeakyReLU α 1 = leakyReLU α := funext (polyLeakyReLU_one_exp α)
  rcases isNonzeroClarkeSphereKKTPoint_iff.1 hb0_kkt with ⟨hb0_kkt0, hred_ne⟩
  rcases isClarkeSphereKKTPoint_iff.1 hb0_kkt0 with ⟨hb0_norm, lamStar, hlamStar_mem⟩
  have hW_norm : ‖W₀‖ ^ 2 = 1 :=
    rankOne_norm_sq_eq_one hOut a b wBar hnorm_eq ha_norm hw_norm
  have hgam_eq : ∀ l : Fin (m + 1),
      (l = Fin.last m → gammaBar 1 a b wBar l = qL / (m + 2 : ℝ) ^ (3 / 4 : ℝ)) ∧
        (l ≠ Fin.last m → gammaBar 1 a b wBar l = 1 / Real.sqrt (m + 2 : ℝ)) :=
    Fin.lastCases
      ⟨fun _ ↦ by
        rw [gammaBar_def, nextVec_last, hw_eq,
          show vecPow 1 (a (Fin.last m)) = a (Fin.last m) by ext r; simp,
          real_inner_smul_left, real_inner_self_eq_norm_sq, ha_norm (Fin.last m)]
        have hrpow : (m + 2 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (m + 2 : ℝ) =
            (m + 2 : ℝ) ^ (3 / 4 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hm_pos]; norm_num
        rw [div_mul_div_comm, mul_one, hrpow], fun h ↦ (h rfl).elim⟩
      fun j ↦
        ⟨fun h ↦ by have := congrArg Fin.val h; simp at this; omega, fun _ ↦ by
          rw [gammaBar_def, nextVec_castSucc, hb_align j,
            show vecPow 1 (a j.castSucc) = a j.castSucc by ext r; simp,
            real_inner_self_eq_norm_sq, ha_norm j.castSucc]⟩
  have hgam_ne (l : Fin (m + 1)) : gammaBar 1 a b wBar l ≠ 0 := by
    by_cases hl : l = Fin.last m
    · rw [(hgam_eq l).1 hl]; exact div_ne_zero hqL_ne (by positivity)
    · rw [(hgam_eq l).2 hl]; positivity
  have hls_ne : ∀ l : Fin (m + 1), lowerScale 1 a b wBar l ≠ 0 :=
    Fin.induction (by simp [lowerScale_zero]) fun j ih ↦ by
      rw [lowerScale_succ, pow_one]; exact mul_ne_zero ih (hgam_ne j.castSucc)
  have htot_ne : totalScale 1 a b wBar ≠ 0 := by
    rw [totalScale_def]; exact mul_ne_zero (hls_ne (Fin.last m)) (hgam_ne (Fin.last m))
  have hf_val : f W₀ = totalScale 1 a b wBar * g b0 := by
    have h := ffNCF_rankOne hOut (p := 1) wBar hfac X y
    rw [hσ] at h
    exact h
  have hf_ne : f W₀ ≠ 0 := by rw [hf_val]; exact mul_ne_zero htot_ne hred_ne
  have hlamStar_val : -lamStar = Real.sqrt (m + 2 : ℝ) * g b0 := by
    have heul := euler_homogeneous_of_mem_clarkeGradSubdiff 1
      (locallyLipschitz_reducedNCF α (m + 1) X y)
      (reducedNCF_pos_homog α (m + 1) X y) b0 (-(lamStar • b0)) hlamStar_mem
    rw [Nat.cast_one, one_mul, inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hb0_norm] at heul
    field_simp [hsqrt_pos.ne'] at heul ⊢; linear_combination heul
  let lam : ℝ := -(m + 2 : ℝ) * totalScale 1 a b wBar * g b0
  let s₀ : ℝ := Real.sqrt (m + 2 : ℝ) * totalScale 1 a b wBar
  let l0 : Fin (m + 2) := (0 : Fin (m + 1)).castSucc
  let L₀ : ES (dims 0) →ₗ[ℝ] FFWeights dims :=
    { toFun := fun ξ ↦ FFWeights.ofMat fun l ↦ Matrix.of fun r c ↦
        if hl : l = l0 then
          s₀ * (a 0).ofLp (Fin.cast (congrArg (fun x : Fin (m + 2) ↦ dims x.succ) hl) r) *
            ξ.ofLp (Fin.cast (congrArg (fun x : Fin (m + 2) ↦ dims x.castSucc) hl) c)
        else 0
      map_add' := fun ξ₁ ξ₂ ↦ FFWeights.ext_mat fun l ↦ by
        ext r c; rw [mat_add, Matrix.add_apply, FFWeights.mat_ofMat, FFWeights.mat_ofMat,
          FFWeights.mat_ofMat, Matrix.of_apply, Matrix.of_apply, Matrix.of_apply]
        split_ifs
        · simp only [PiLp.add_apply]; ring
        · simp
      map_smul' := fun t ξ ↦ FFWeights.ext_mat fun l ↦ by
        ext r c; rw [RingHom.id_apply, mat_smul, Matrix.smul_apply, FFWeights.mat_ofMat,
          FFWeights.mat_ofMat, Matrix.of_apply, Matrix.of_apply, smul_eq_mul]
        split_ifs
        · simp only [PiLp.smul_apply, smul_eq_mul]; ring
        · simp }
  let Φ₀ : FFWeights dims := FFWeights.ofMat fun l ↦ Matrix.of fun r c ↦
    if l = l0 then 0 else -(lam * W₀.mat l r c)
  have hL₀_zero (ξ' : ES (dims 0)) (r' : Fin (dims l0.succ)) (c' : Fin (dims l0.castSucc)) :
      (L₀ ξ').mat l0 r' c' = s₀ * (a 0).ofLp r' * ξ'.ofLp c' := by
    change (FFWeights.ofMat _).mat l0 r' c' = _
    rw [FFWeights.mat_ofMat, Matrix.of_apply]
    split_ifs with hl
    · rfl
    · exact (hl rfl).elim
  have hL₀_ne (ξ' : ES (dims 0)) {l : Fin (m + 2)} (hl : l ≠ l0)
      (r' : Fin (dims l.succ)) (c' : Fin (dims l.castSucc)) :
      (L₀ ξ').mat l r' c' = 0 := by
    change (FFWeights.ofMat _).mat l r' c' = 0
    rw [FFWeights.mat_ofMat, Matrix.of_apply]
    split_ifs with h
    · exact (hl h).elim
    · rfl
  have hΦ₀_zero (r' : Fin (dims l0.succ)) (c' : Fin (dims l0.castSucc)) :
      Φ₀.mat l0 r' c' = 0 := by
    change (FFWeights.ofMat _).mat l0 r' c' = 0
    rw [FFWeights.mat_ofMat, Matrix.of_apply]
    split_ifs with hl
    · rfl
    · exact (hl rfl).elim
  have hΦ₀_ne {l : Fin (m + 2)} (hl : l ≠ l0)
      (r' : Fin (dims l.succ)) (c' : Fin (dims l.castSucc)) :
      Φ₀.mat l r' c' = -(lam * W₀.mat l r' c') := by
    change (FFWeights.ofMat _).mat l r' c' = _
    rw [FFWeights.mat_ofMat, Matrix.of_apply]
    split_ifs with h
    · exact (hl h).elim
    · rfl
  have hB : (fun φ : ES (dims 0) →L[ℝ] ℝ ↦ innerSL ℝ (Φ₀ + L₀ (dualSymm φ))) ''
        VariationalAnalysis.bouligandJacobian g b0 ⊆
      VariationalAnalysis.bouligandJacobian f W₀ := by
    rintro _ ⟨φ, ⟨uk, huk_lim, huk_diff, huk_fd⟩, rfl⟩
    let ξ : ES (dims 0) := dualSymm φ
    have hgrad_uk : Tendsto (fun k ↦ gradient g (uk k)) atTop (𝓝 ξ) := by
      have h1 : ∀ k, gradient g (uk k) = dualSymm (fderiv ℝ g (uk k)) := fun k ↦ by
        have hfd : innerSL ℝ (gradient g (uk k)) = fderiv ℝ g (uk k) := by
          ext v; exact (DFunLike.congr_fun
            (hasGradientAt_iff_hasFDerivAt.1 (huk_diff k).hasGradientAt).fderiv v).symm
        rw [← hfd, dualSymm_innerSL]
      simp_rw [h1]
      exact ((InnerProductSpace.toDual ℝ (ES (dims 0))).symm.continuous.tendsto φ).comp huk_fd
    choose vk hvk_dist hvk_off hvk_grad using fun k : ℕ ↦
      exists_reg_grad_eq_of_differentiableAt α (m + 1) X y (huk_diff k)
        (1 / (k + 1 : ℝ)) (by positivity)
    have hvk_lim : Tendsto vk atTop (𝓝 b0) := by
      have hdiff_lim : Tendsto (fun k ↦ vk k - uk k) atTop (𝓝 0) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        simpa [sub_zero] using (hvk_dist k).le
      simpa using hdiff_lim.add huk_lim
    have hgrad_vk : Tendsto (fun k ↦ gradient g (vk k)) atTop (𝓝 ξ) :=
      hgrad_uk.congr fun k ↦ (hvk_grad k).symm
    let ak : ℕ → ∀ l : Fin (m + 1), ES (dims l.castSucc.succ) := fun k l ↦
      WithLp.toLp 2 fun r ↦ (a l).ofLp r + 1 / (k + 1 : ℝ)
    let bk : ℕ → ∀ l : Fin (m + 1), ES (dims l.castSucc.castSucc) := fun k ↦
      perturbedB (ak k) (vk k)
    let wBark : ℕ → ES (dims (Fin.last m).castSucc.succ) := fun k ↦ perturbedWBar (ak k) qL
    let Wk : ℕ → FFWeights dims := fun k ↦ rankOneWeights (ak k) (bk k) (wBark k)
    have hak_pos (k : ℕ) (l : Fin (m + 1)) (r : Fin (dims l.castSucc.succ)) :
        0 < (ak k l).ofLp r := by
      have h1 : 0 ≤ (a l).ofLp r := vecNonneg_iff.1 (ha_nn l) r
      have h2 : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
      exact add_pos_of_nonneg_of_pos h1 h2
    have hak_lim (l : Fin (m + 1)) : Tendsto (fun k ↦ ak k l) atTop (𝓝 (a l)) :=
      tendsto_ES_of_coord fun r ↦ by
        show Tendsto (fun k ↦ (ak k l).ofLp r) atTop (𝓝 ((a l).ofLp r))
        dsimp only [ak]
        simpa using (tendsto_const_nhds (x := (a l).ofLp r)).add
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hbk_lim : ∀ l : Fin (m + 1), Tendsto (fun k ↦ bk k l) atTop (𝓝 (b l)) :=
      Fin.cases (motive := fun l' ↦ Tendsto (fun k ↦ bk k l') atTop (𝓝 (b l')))
        (by
          change Tendsto (fun k ↦ perturbedB (ak k) (vk k) 0) atTop (𝓝 b0)
          simp_rw [perturbedB_zero]
          exact hvk_lim)
        fun j ↦ by
          change Tendsto (fun k ↦ perturbedB (ak k) (vk k) j.succ) atTop (𝓝 (b j.succ))
          simp_rw [perturbedB_succ, hb_align j]
          exact hak_lim j.castSucc
    have hw_lim : Tendsto wBark atTop (𝓝 wBar) := by
      rw [hw_eq]
      dsimp only [wBark]
      simp_rw [perturbedWBar_def]
      exact tendsto_const_nhds.smul (hak_lim (Fin.last m))
    have hWk_lim : Tendsto Wk atTop (𝓝 W₀) := by
      refine tendsto_FFWeights_of_mat fun l r c ↦ ?_
      refine l.lastCases (motive := fun l' ↦ ∀ r' c',
          Tendsto (fun k ↦ (Wk k).mat l' r' c') atTop (𝓝 (W₀.mat l' r' c')))
        (fun r' c' ↦ by
          simp only [Wk, W₀, rankOneWeights_mat_last, Matrix.of_apply]
          exact ((continuous_apply c').comp (PiLp.continuous_ofLp 2 _)).continuousAt.tendsto.comp
            hw_lim)
        (fun j r' c' ↦ by
          simp only [Wk, W₀, rankOneWeights_mat_castSucc, vecOuter_apply]
          exact (((continuous_apply r').comp (PiLp.continuous_ofLp 2 _)).tendsto (a j) |>.comp
            (hak_lim j)).mul
            (((continuous_apply c').comp (PiLp.continuous_ofLp 2 _)).tendsto (b j) |>.comp
              (hbk_lim j)))
        r c
    have hpert (k : ℕ) := perturbed_rankOne_hasGradientAt hOut hdims α X y (ak k) (hak_pos k)
      (vk k) (fun i hXi ↦ by rw [real_inner_comm]; exact hvk_off k i hXi) hqL
    have hg_vk_lim : Tendsto (fun k ↦ g (vk k)) atTop (𝓝 (g b0)) :=
      ((locallyLipschitz_reducedNCF α (m + 1) X y).continuous.tendsto b0).comp hvk_lim
    have hgrad_lim : Tendsto (fun k ↦ gradient f (Wk k)) atTop (𝓝 (Φ₀ + L₀ ξ)) := by
      refine tendsto_FFWeights_of_mat fun l r c ↦ ?_
      refine l.lastCases (motive := fun l' ↦ ∀ r' c',
          Tendsto (fun k ↦ (gradient f (Wk k)).mat l' r' c') atTop
            (𝓝 ((Φ₀ + L₀ ξ).mat l' r' c')))
        (fun r' c' ↦ by
          have hlim_k : Tendsto (fun k ↦ (gradient f (Wk k)).mat (Fin.last (m + 1)) r' c') atTop
              (𝓝 (lowerScale 1 a b wBar (Fin.last m) * g b0 * (a (Fin.last m)).ofLp c')) := by
            have hcon := fun k ↦ (hpert k).2.2.2 r' c'
            refine (((tendsto_lowerScale hak_lim hbk_lim hw_lim (Fin.last m)).mul
              hg_vk_lim).mul (((continuous_apply c').comp
                (PiLp.continuous_ofLp 2 _)).tendsto (a (Fin.last m)) |>.comp
                  (hak_lim (Fin.last m)))).congr fun k ↦ (hcon k).symm
          have heq_target : lowerScale 1 a b wBar (Fin.last m) * g b0 * (a (Fin.last m)).ofLp c' =
              (Φ₀ + L₀ ξ).mat (Fin.last (m + 1)) r' c' := by
            have hne0 : (Fin.last (m + 1) : Fin (m + 2)) ≠ l0 := fun h ↦ by
              have := congrArg Fin.val h; simp [l0] at this
            have hw_entry : wBar.ofLp c' =
                (qL / (m + 2 : ℝ) ^ (1 / 4 : ℝ)) * (a (Fin.last m)).ofLp c' := by
              rw [hw_eq, PiLp.smul_apply, smul_eq_mul]
            rw [mat_add, Matrix.add_apply, hΦ₀_ne hne0, hL₀_ne ξ hne0, add_zero,
              show W₀ = rankOneWeights a b wBar from rfl, rankOneWeights_mat_last,
              Matrix.of_apply, hw_entry]
            dsimp only [lam]; rw [totalScale_def, (hgam_eq (Fin.last m)).1 rfl]
            have hrpow1 : (m + 2 : ℝ) * (qL / (m + 2 : ℝ) ^ (3 / 4 : ℝ)) *
                (qL / (m + 2 : ℝ) ^ (1 / 4 : ℝ)) = 1 := by
              have hsum : (m + 2 : ℝ) ^ (3 / 4 : ℝ) * (m + 2 : ℝ) ^ (1 / 4 : ℝ) = m + 2 := by
                rw [← Real.rpow_add hm_pos]; norm_num
              calc (m + 2 : ℝ) * (qL / (m + 2 : ℝ) ^ (3 / 4 : ℝ)) *
                    (qL / (m + 2 : ℝ) ^ (1 / 4 : ℝ))
                  = (m + 2 : ℝ) * qL ^ 2 /
                      ((m + 2 : ℝ) ^ (3 / 4 : ℝ) * (m + 2 : ℝ) ^ (1 / 4 : ℝ)) := by ring
                _ = 1 := by rw [hqL2, mul_one, hsum, div_self hm_pos.ne']
            calc lowerScale 1 a b wBar (Fin.last m) * g b0 * (a (Fin.last m)).ofLp c'
                = lowerScale 1 a b wBar (Fin.last m) * g b0 * (a (Fin.last m)).ofLp c' * 1 :=
                  (mul_one _).symm
              _ = lowerScale 1 a b wBar (Fin.last m) * g b0 * (a (Fin.last m)).ofLp c' *
                    ((m + 2 : ℝ) * (qL / (m + 2 : ℝ) ^ (3 / 4 : ℝ)) *
                      (qL / (m + 2 : ℝ) ^ (1 / 4 : ℝ))) := by rw [hrpow1]
              _ = _ := by ring
          exact heq_target ▸ hlim_k)
        (Fin.cases
          (fun r' c' ↦ by
            have hlim_k : Tendsto (fun k ↦ (gradient f (Wk k)).mat l0 r' c') atTop
                (𝓝 (upperScale 1 a b wBar 0 * (nextVec b wBar 0).ofLp r' * ξ.ofLp c')) := by
              have hcon := fun k ↦ (hpert k).2.1 r' c'
              have hnv : Tendsto (fun k ↦ (nextVec (bk k) (wBark k) 0).ofLp r') atTop
                  (𝓝 ((nextVec b wBar 0).ofLp r')) :=
                ((continuous_apply r').comp (PiLp.continuous_ofLp 2 _)).continuousAt.tendsto.comp
                  (tendsto_nextVec hbk_lim hw_lim 0)
              have hgc : Tendsto (fun k ↦ (gradient g (vk k)).ofLp c') atTop (𝓝 (ξ.ofLp c')) :=
                ((continuous_apply c').comp (PiLp.continuous_ofLp 2 _)).continuousAt.tendsto.comp
                  hgrad_vk
              exact (((tendsto_upperScale hak_lim hbk_lim hw_lim 0).mul hnv).mul hgc).congr
                fun k ↦ (hcon k).symm
            have hcoeff : upperScale 1 a b wBar 0 * (nextVec b wBar 0).ofLp r' =
                s₀ * (a 0).ofLp r' := by
              rcases eq_or_ne m 0 with rfl | hm
              · have hls0 : lowerScale 1 a b wBar (Fin.last 0) = 1 :=
                  lowerScale_zero 1 a b wBar
                have hgam0_last := (hgam_eq (Fin.last 0)).1 rfl
                change upperScale 1 a b wBar (Fin.last 0) *
                    (nextVec b wBar (Fin.last 0)).ofLp r' =
                  Real.sqrt ((0 : ℕ) + 2 : ℝ) * totalScale 1 a b wBar * (a (Fin.last 0)).ofLp r'
                rw [upperScale_last, one_mul, nextVec_last, totalScale_def, hls0, one_mul,
                  hgam0_last, hw_eq, PiLp.smul_apply, smul_eq_mul]
                have hrpow : Real.sqrt ((0 : ℕ) + 2 : ℝ) / ((0 : ℕ) + 2 : ℝ) ^ (3 / 4 : ℝ) =
                    1 / ((0 : ℕ) + 2 : ℝ) ^ (1 / 4 : ℝ) := by
                  rw [Real.sqrt_eq_rpow, div_eq_div_iff (by positivity) (by positivity), one_mul,
                    ← Real.rpow_add (by positivity)]; congr 1; norm_num
                calc qL / ((0 : ℕ) + 2 : ℝ) ^ (1 / 4 : ℝ) * (a (Fin.last 0)).ofLp r'
                    = qL * (1 / ((0 : ℕ) + 2 : ℝ) ^ (1 / 4 : ℝ)) * (a (Fin.last 0)).ofLp r' := by
                      ring
                  _ = qL * (Real.sqrt ((0 : ℕ) + 2 : ℝ) / ((0 : ℕ) + 2 : ℝ) ^ (3 / 4 : ℝ)) *
                        (a (Fin.last 0)).ofLp r' := by rw [hrpow]
                  _ = _ := by ring
              · let j0 : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
                have hnv : (nextVec b wBar 0).ofLp r' = (a 0).ofLp r' := by
                  have : ∀ (k : Fin (m + 1)) (hk : k = j0.castSucc)
                      (r'' : Fin (dims k.castSucc.succ)),
                      (nextVec b wBar k).ofLp r'' = (a k).ofLp r'' := by
                    rintro _ rfl r''; rw [nextVec_castSucc, hb_align j0]
                  exact this 0 (Fin.ext rfl) r'
                have hup0_tot : upperScale 1 a b wBar 0 * gammaBar 1 a b wBar 0 =
                    totalScale 1 a b wBar := by
                  simpa [lowerScale_zero, one_mul, pow_one] using
                    midScale_eq_totalScale 1 a b wBar 0
                have h0_ne : (0 : Fin (m + 1)) ≠ Fin.last m := fun h ↦ by
                  have := congrArg Fin.val h; simp at this; exact hm this.symm
                have hgam0 := (hgam_eq 0).2 h0_ne
                dsimp only [s₀]
                rw [hnv, ← hup0_tot, hgam0]
                calc upperScale 1 a b wBar 0 * (a 0).ofLp r'
                    = upperScale 1 a b wBar 0 *
                        (Real.sqrt (m + 2 : ℝ) * (1 / Real.sqrt (m + 2 : ℝ))) *
                        (a 0).ofLp r' := by
                      rw [mul_one_div_cancel hsqrt_pos.ne', mul_one]
                  _ = _ := by ring
            have heq_target : upperScale 1 a b wBar 0 * (nextVec b wBar 0).ofLp r' * ξ.ofLp c' =
                (Φ₀ + L₀ ξ).mat l0 r' c' := by
              rw [mat_add, Matrix.add_apply, hΦ₀_zero, zero_add, hL₀_zero, hcoeff]
            exact heq_target ▸ hlim_k)
          fun j r' c' ↦ by
            have hlim_k : Tendsto (fun k ↦ (gradient f (Wk k)).mat j.succ.castSucc r' c') atTop
                (𝓝 (upperScale 1 a b wBar j.succ * lowerScale 1 a b wBar j.castSucc *
                  (nextVec b wBar j.succ).ofLp r' * g b0 * (a j.castSucc).ofLp c')) := by
              have hcon := fun k ↦ (hpert k).2.2.1 j r' c'
              have hnv : Tendsto (fun k ↦ (nextVec (bk k) (wBark k) j.succ).ofLp r') atTop
                  (𝓝 ((nextVec b wBar j.succ).ofLp r')) :=
                ((continuous_apply r').comp (PiLp.continuous_ofLp 2 _)).continuousAt.tendsto.comp
                  (tendsto_nextVec hbk_lim hw_lim j.succ)
              have hac : Tendsto (fun k ↦ (ak k j.castSucc).ofLp c') atTop
                  (𝓝 ((a j.castSucc).ofLp c')) :=
                ((continuous_apply c').comp (PiLp.continuous_ofLp 2 _)).continuousAt.tendsto.comp
                  (hak_lim j.castSucc)
              exact (((((tendsto_upperScale hak_lim hbk_lim hw_lim j.succ).mul
                (tendsto_lowerScale hak_lim hbk_lim hw_lim j.castSucc)).mul hnv).mul
                hg_vk_lim).mul hac).congr fun k ↦ (hcon k).symm
            have hgam_last := (hgam_eq (Fin.last m)).1 rfl
            have hnext_eq : (nextVec b wBar j.succ).ofLp r' =
                Real.sqrt (m + 2 : ℝ) * gammaBar 1 a b wBar j.succ * (a j.succ).ofLp r' := by
              refine j.succ.lastCases (motive := fun l' ↦
                  ∀ (r'' : Fin (dims l'.castSucc.succ)),
                    (nextVec b wBar l').ofLp r'' =
                      Real.sqrt (m + 2 : ℝ) * gammaBar 1 a b wBar l' * (a l').ofLp r'')
                (fun r'' ↦ by
                  rw [nextVec_last, hgam_last, hw_eq, PiLp.smul_apply, smul_eq_mul]
                  have hrpow_eq : Real.sqrt (m + 2 : ℝ) / (m + 2 : ℝ) ^ (3 / 4 : ℝ) =
                      1 / (m + 2 : ℝ) ^ (1 / 4 : ℝ) := by
                    rw [Real.sqrt_eq_rpow, div_eq_div_iff (by positivity) (by positivity), one_mul,
                      ← Real.rpow_add hm_pos]; congr 1; norm_num
                  calc qL / (m + 2 : ℝ) ^ (1 / 4 : ℝ) * (a (Fin.last m)).ofLp r''
                      = qL * (1 / (m + 2 : ℝ) ^ (1 / 4 : ℝ)) * (a (Fin.last m)).ofLp r'' := by
                        ring
                    _ = qL * (Real.sqrt (m + 2 : ℝ) / (m + 2 : ℝ) ^ (3 / 4 : ℝ)) *
                          (a (Fin.last m)).ofLp r'' := by rw [hrpow_eq]
                    _ = _ := by ring)
                (fun k r'' ↦ by
                  have hk_ne : k.castSucc ≠ Fin.last m := fun h ↦ by
                    have := congrArg Fin.val h; simp at this; omega
                  rw [nextVec_castSucc, hb_align k, (hgam_eq k.castSucc).2 hk_ne,
                    mul_one_div_cancel hsqrt_pos.ne', one_mul]) r'
            have hup_tot : upperScale 1 a b wBar j.succ * gammaBar 1 a b wBar j.succ *
                lowerScale 1 a b wBar j.succ = totalScale 1 a b wBar := by
              have hmid := midScale_eq_totalScale 1 a b wBar j.succ
              rw [one_pow, pow_one] at hmid; linear_combination hmid
            have hj_ne : j.castSucc ≠ Fin.last m := fun h ↦ by
              have := congrArg Fin.val h; simp at this; omega
            have hls_step : lowerScale 1 a b wBar j.succ =
                lowerScale 1 a b wBar j.castSucc * (1 / Real.sqrt (m + 2 : ℝ)) := by
              rw [lowerScale_succ, pow_one, (hgam_eq j.castSucc).2 hj_ne]
            have hgoal : upperScale 1 a b wBar j.succ * lowerScale 1 a b wBar j.castSucc *
                (nextVec b wBar j.succ).ofLp r' * g b0 * (a j.castSucc).ofLp c' =
                (Φ₀ + L₀ ξ).mat j.succ.castSucc r' c' := by
              have hne0 : (j.succ.castSucc : Fin (m + 2)) ≠ l0 := fun h ↦ by
                have := congrArg Fin.val h; simp [l0] at this
              rw [mat_add, Matrix.add_apply, hΦ₀_ne hne0, hL₀_ne ξ hne0, add_zero,
                show W₀ = rankOneWeights a b wBar from rfl, rankOneWeights_mat_castSucc,
                vecOuter_apply, hb_align j, hnext_eq]
              dsimp only [lam]; rw [← hup_tot, hls_step]
              have hm_eq : (m + 2 : ℝ) * (1 / Real.sqrt (m + 2 : ℝ)) = Real.sqrt (m + 2 : ℝ) := by
                rw [mul_one_div, div_eq_iff hsqrt_pos.ne', Real.mul_self_sqrt hm_pos.le]
              calc upperScale 1 a b wBar j.succ * lowerScale 1 a b wBar j.castSucc *
                    (Real.sqrt (m + 2 : ℝ) * gammaBar 1 a b wBar j.succ * (a j.succ).ofLp r') *
                    g b0 * (a j.castSucc).ofLp c'
                  = upperScale 1 a b wBar j.succ * gammaBar 1 a b wBar j.succ *
                      lowerScale 1 a b wBar j.castSucc * Real.sqrt (m + 2 : ℝ) * g b0 *
                      ((a j.succ).ofLp r' * (a j.castSucc).ofLp c') := by ring
                _ = upperScale 1 a b wBar j.succ * gammaBar 1 a b wBar j.succ *
                      (lowerScale 1 a b wBar j.castSucc * (1 / Real.sqrt (m + 2 : ℝ))) *
                      (m + 2 : ℝ) * g b0 * ((a j.succ).ofLp r' * (a j.castSucc).ofLp c') := by
                    conv_lhs => rw [← hm_eq]
                    ring
                _ = _ := by ring
            exact hgoal ▸ hlim_k) r c
    have hfd_lim : Tendsto (fun k ↦ fderiv ℝ f (Wk k)) atTop
        (𝓝 (innerSL ℝ (Φ₀ + L₀ ξ))) := by
      have hfd_eq (k : ℕ) : fderiv ℝ f (Wk k) = innerSL ℝ (gradient f (Wk k)) :=
        (hasGradientAt_iff_hasFDerivAt.1
          ((show DifferentiableAt ℝ f (Wk k) from (hpert k).1).hasGradientAt)).fderiv
      simp_rw [hfd_eq]
      exact ((InnerProductSpace.toDual ℝ (FFWeights dims)).continuous.tendsto
        (Φ₀ + L₀ ξ)).comp hgrad_lim
    exact ⟨Wk, hWk_lim, fun k ↦ (hpert k).1, hfd_lim⟩
  let C : Set (ES (dims 0) →L[ℝ] ℝ) :=
    {φ | innerSL ℝ (Φ₀ + L₀ (dualSymm φ)) ∈ VariationalAnalysis.clarkeJacobian f W₀}
  have hC_conv : Convex ℝ C := by
    intro φ₁ hφ₁ φ₂ hφ₂ c₁ c₂ hc₁ hc₂ hc12
    dsimp only [C] at hφ₁ hφ₂ ⊢
    simp only [Set.mem_ofPred_eq] at hφ₁ hφ₂ ⊢
    have haff : innerSL ℝ (Φ₀ + L₀ (dualSymm (c₁ • φ₁ + c₂ • φ₂))) =
        c₁ • innerSL ℝ (Φ₀ + L₀ (dualSymm φ₁)) +
          c₂ • innerSL ℝ (Φ₀ + L₀ (dualSymm φ₂)) := by
      ext v
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
      linear_combination -(innerSL ℝ Φ₀ v) * hc12
    rw [haff]
    exact VariationalAnalysis.convex_clarkeJacobian f W₀ hφ₁ hφ₂ hc₁ hc₂ hc12
  have hB_sub : VariationalAnalysis.bouligandJacobian g b0 ⊆ C := fun φ hφ ↦
    VariationalAnalysis.bouligandJacobian_subset_clarkeJacobian f W₀ (hB ⟨φ, hφ, rfl⟩)
  have hsub_C : VariationalAnalysis.clarkeJacobian g b0 ⊆ C := convexHull_min hB_sub hC_conv
  have hlamStar_cj : innerSL ℝ (-(lamStar • b0)) ∈ VariationalAnalysis.clarkeJacobian g b0 := by
    rw [VariationalAnalysis.clarkeJacobian_eq_clarkeSubdiff
      (VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1
        (locallyLipschitz_reducedNCF α (m + 1) X y) b0)]
    exact hlamStar_mem
  have himg_cj := hsub_C hlamStar_cj
  dsimp only [C] at himg_cj
  simp only [Set.mem_ofPred_eq] at himg_cj
  rw [dualSymm_innerSL] at himg_cj
  have hvec_eq : Φ₀ + L₀ (-(lamStar • b0)) = -(lam • W₀) := by
    refine FFWeights.ext_mat fun l ↦ ?_; ext r c
    by_cases hl : l = l0
    · subst hl
      have hl_step : (-(lamStar • b0)).ofLp (Fin.cast (congrArg dims (Fin.ext rfl)) c) =
          (-lamStar) * (b 0).ofLp c := by
        simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
        have hbc : b0.ofLp (Fin.cast (congrArg dims (Fin.ext rfl)) c) = (b 0).ofLp c :=
          congrArg (b 0).ofLp (Fin.ext rfl)
        rw [hbc]; ring
      have hL₀_entry : (L₀ (-(lamStar • b0))).mat l0 r c =
          s₀ * (a 0).ofLp r * ((-lamStar) * (b 0).ofLp c) := by
        rw [hL₀_zero]; exact congrArg (s₀ * (a 0).ofLp r * ·) hl_step
      rw [mat_add, Matrix.add_apply, hΦ₀_zero, zero_add, hL₀_entry, mat_neg, mat_smul,
        Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
        show W₀ = rankOneWeights a b wBar from rfl, rankOneWeights_mat_castSucc, vecOuter_apply]
      dsimp only [s₀, lam]
      rw [hlamStar_val]
      calc Real.sqrt (m + 2 : ℝ) * totalScale 1 a b wBar * (a 0).ofLp r *
            (Real.sqrt (m + 2 : ℝ) * g b0 * (b 0).ofLp c)
          = (Real.sqrt (m + 2 : ℝ) * Real.sqrt (m + 2 : ℝ)) * totalScale 1 a b wBar * g b0 *
              ((a 0).ofLp r * (b 0).ofLp c) := by ring
        _ = (m + 2 : ℝ) * totalScale 1 a b wBar * g b0 * ((a 0).ofLp r * (b 0).ofLp c) := by
            rw [Real.mul_self_sqrt hm_pos.le]
        _ = _ := by ring
    · rw [mat_add, Matrix.add_apply, hΦ₀_ne hl, hL₀_ne _ hl, add_zero, mat_neg, mat_smul,
        Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hvec_eq] at himg_cj
  rw [isNonzeroClarkeSphereKKTPoint_iff]
  refine ⟨isClarkeSphereKKTPoint_iff.2 ⟨hW_norm, lam, ?_⟩, hf_ne⟩
  rw [VariationalAnalysis.mem_clarkeGradSubdiff_iff,
    ← VariationalAnalysis.clarkeJacobian_eq_clarkeSubdiff
      (VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1
        (locallyLipschitz_ffNCF (locallyLipschitz_leakyReLU α) X y) W₀)]
  exact himg_cj

end Papers.arxiv_2403_08121
