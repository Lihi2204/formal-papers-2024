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

public import Papers.arxiv_2403_08121.LeakyReLUKKTNec

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Linear Rank-One KKT Characterization (`α = 1`, Theorem 3(ii))

Unconditional necessary and sufficient rank-one KKT characterizations for deep linear networks
(`α = 1`, `leakyReLU 1 = id`) supporting Theorem 3(ii) of Akshay
Kumar and Jarvis Haupt, *"Early Directional Convergence in Deep Homogeneous Neural Networks for
Small Initializations"*, `arXiv:2403.08121v3` (2025), verified under standard Lean axioms.

## Main declarations

- `thm_leaky_relu_kkt_eq_one_aux`, `thm_leaky_relu_kkt_eq_one_smooth_aux`

## Source correspondence

- Linear case ($\alpha = 1$, Theorem 3(ii), `main.tex`, lines
  295–301 and 1436–1513): `thm_leaky_relu_kkt_eq_one_aux`, `thm_leaky_relu_kkt_eq_one_smooth_aux`.

## Formalization Notes

None for the linear case ($\alpha = 1$).
-/

public section

open Filter Set
open scoped Topology NNReal Pointwise InnerProductSpace Matrix

namespace Papers.arxiv_2403_08121

private abbrev ES (d : ℕ) := EuclideanSpace ℝ (Fin d)

private lemma fin_sum_unique_zero {N : ℕ} (hN : N = 1) (g : Fin N → ℝ) :
    (∑ r, g r) = g ⟨0, by omega⟩ := by
  rw [show (Finset.univ : Finset (Fin N)) = {⟨0, by omega⟩} by
    ext r; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Fin.ext (Nat.lt_one_iff.mp (lt_of_lt_of_eq r.2 hN)), Finset.sum_singleton]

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

private lemma rankOne_norm_sq_eq_one_lin {m : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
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

private lemma mat_smul {L : ℕ} {dims : Fin (L + 1) → ℕ} (t : ℝ) (W : FFWeights dims) (l : Fin L) :
    (t • W).mat l = t • W.mat l := by ext r c; simp

private lemma mat_neg {L : ℕ} {dims : Fin (L + 1) → ℕ} (W : FFWeights dims) (l : Fin L) :
    (-W).mat l = -W.mat l := by ext r c; simp

private lemma reducedNCF_id_eq_inner {d n : ℕ} (numIter : ℕ)
    (X : Fin n → ES d) (y : ES n) (u : ES d) :
    reducedNCF id numIter X y u = ⟪∑ i : Fin n, y.ofLp i • X i, u⟫_ℝ := by
  rw [reducedNCF_apply, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Function.iterate_id, id_eq, real_inner_smul_left, real_inner_comm]

private lemma contDiff_reducedNCF_id {d n : ℕ} (numIter : ℕ) (X : Fin n → ES d) (y : ES n) :
    ContDiff ℝ 1 (reducedNCF id numIter X y) := by
  rw [show reducedNCF id numIter X y = fun u ↦ ⟪∑ i : Fin n, y.ofLp i • X i, u⟫_ℝ from
    funext (reducedNCF_id_eq_inner numIter X y)]
  exact (innerSL ℝ (∑ i : Fin n, y.ofLp i • X i)).contDiff

private lemma gradient_reducedNCF_id {d n : ℕ} (numIter : ℕ) (X : Fin n → ES d) (y : ES n)
    (u : ES d) :
    gradient (reducedNCF id numIter X y) u = ∑ i : Fin n, y.ofLp i • X i := by
  let gVec : ES d := ∑ i : Fin n, y.ofLp i • X i
  have hfd : HasFDerivAt (reducedNCF id numIter X y) (innerSL ℝ gVec) u := by
    rw [show reducedNCF id numIter X y = fun v ↦ (innerSL ℝ gVec) v from
      funext (reducedNCF_id_eq_inner numIter X y)]
    exact (innerSL ℝ gVec).hasFDerivAt
  exact (hasGradientAt_iff_hasFDerivAt.2 hfd).gradient

private lemma clarkeGradSubdiff_reducedNCF_id {d n : ℕ} (numIter : ℕ)
    (X : Fin n → ES d) (y : ES n) (u : ES d) :
    VariationalAnalysis.clarkeGradSubdiff (reducedNCF id numIter X y) u =
      {∑ i : Fin n, y.ofLp i • X i} := by
  rw [clarkeGradSubdiff_eq_singleton_gradient (contDiff_reducedNCF_id numIter X y) u,
    gradient_reducedNCF_id]

private lemma hiddenAct_id_rankOne {m : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    (a : ∀ l : Fin (m + 1), ES (dims l.castSucc.succ))
    (b : ∀ l : Fin (m + 1), ES (dims l.castSucc.castSucc))
    (wBar : ES (dims (Fin.last m).castSucc.succ)) (x : ES (dims 0)) (l : Fin (m + 1)) :
    ffHiddenAct id (rankOneWeights a b wBar) x l.castSucc.succ =
      (lowerScale 1 a b wBar l * ⟪b 0, x⟫_ℝ) • a l := by
  have hfac : HasRankOneFactorization (1 : ℝ) a b :=
    (hasRankOneFactorization_iff 1 a b).2 (Or.inl rfl)
  have hσ : polyLeakyReLU (1 : ℝ) 1 = id := funext fun t ↦ by
    rw [polyLeakyReLU_one_slope, pow_one]; rfl
  have h1 := ffHiddenAct_rankOne (p := 1) wBar hfac x l
  rw [hσ, Function.iterate_id, id_eq] at h1
  rw [h1]; congr 1; ext r; simp [vecPow_ofLp]

private lemma ffNCF_id_rankOne {m n : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    (hOut : dims (Fin.last (m + 2)) = 1)
    (a : ∀ l : Fin (m + 1), ES (dims l.castSucc.succ))
    (b : ∀ l : Fin (m + 1), ES (dims l.castSucc.castSucc))
    (wBar : ES (dims (Fin.last m).castSucc.succ)) (X : Fin n → ES (dims 0)) (y : ES n) :
    ffNCF id X y (rankOneWeights a b wBar) =
      totalScale 1 a b wBar * reducedNCF id (m + 1) X y (b 0) := by
  have hfac : HasRankOneFactorization (1 : ℝ) a b :=
    (hasRankOneFactorization_iff 1 a b).2 (Or.inl rfl)
  have hσ : polyLeakyReLU (1 : ℝ) 1 = id := funext fun t ↦ by
    rw [polyLeakyReLU_one_slope, pow_one]; rfl
  have h1 := ffNCF_rankOne hOut (p := 1) wBar hfac X y
  simpa [hσ] using h1

private noncomputable def singleEntryL {L : ℕ} {dims : Fin (L + 1) → ℕ} (l₀ : Fin L)
    (r₀ : Fin (dims l₀.succ)) (c₀ : Fin (dims l₀.castSucc)) : FFWeights dims :=
  FFWeights.ofMat fun s ↦ Matrix.of fun r c ↦
    if s = l₀ ∧ r.1 = r₀.1 ∧ c.1 = c₀.1 then (1 : ℝ) else 0

private lemma singleEntryL_ofLp_eq {L : ℕ} {dims : Fin (L + 1) → ℕ} (l₀ : Fin L)
    (r₀ : Fin (dims l₀.succ)) (c₀ : Fin (dims l₀.castSucc)) :
    (singleEntryL l₀ r₀ c₀).ofLp l₀ =
      WithLp.toLp 2 fun rc ↦ if rc = (r₀, c₀) then (1 : ℝ) else 0 := by
  ext ⟨r, c⟩
  rw [← FFWeights.mat_apply]
  change (FFWeights.ofMat _).mat l₀ r c = _
  rw [FFWeights.mat_ofMat, Matrix.of_apply, WithLp.ofLp_toLp]
  simp [Fin.ext_iff]

private lemma singleEntryL_ofLp_ne {L : ℕ} {dims : Fin (L + 1) → ℕ} (l₀ : Fin L)
    (r₀ : Fin (dims l₀.succ)) (c₀ : Fin (dims l₀.castSucc)) {s : Fin L} (hs : s ≠ l₀) :
    (singleEntryL l₀ r₀ c₀).ofLp s = 0 := by
  ext ⟨r, c⟩
  rw [← FFWeights.mat_apply]
  change (FFWeights.ofMat _).mat s r c = 0
  rw [FFWeights.mat_ofMat, Matrix.of_apply, ite_eq_right (fun h ↦ (hs h.1).elim)]

private lemma grad_ffNCF_mat_eq_layerSubdiff {L n : ℕ} (σ : ℝ → ℝ)
    (hσ : ContDiff ℝ 1 σ) {dims : Fin (L + 1) → ℕ}
    (X : Fin n → ES (dims 0)) (y : ES n) (W : FFWeights dims) (l₀ : Fin L)
    (r₀ : Fin (dims l₀.succ)) (c₀ : Fin (dims l₀.castSucc)) :
    (gradient (ffNCF σ X y) W).mat l₀ r₀ c₀ =
      (layerToMat (gradient (layerSubdiffMap σ X y W l₀) (W.ofLp l₀))) r₀ c₀ := by
  rw [layerToMat_apply]
  let E_W : FFWeights dims := singleEntryL l₀ r₀ c₀
  let E0 : EuclideanSpace ℝ (Fin (dims l₀.succ) × Fin (dims l₀.castSucc)) := E_W.ofLp l₀
  have hcurve (t : ℝ) : W + t • E_W =
      WithLp.toLp 2 (Function.update W.ofLp l₀ (W.ofLp l₀ + t • E0)) := by
    refine PiLp.ext fun s ↦ ?_
    change W.ofLp s + t • E_W.ofLp s = Function.update W.ofLp l₀ (W.ofLp l₀ + t • E0) s
    by_cases hs : s = l₀
    · subst hs; rw [Function.update_self]
    · rw [Function.update_of_ne hs, singleEntryL_ofLp_ne l₀ r₀ c₀ hs, smul_zero, add_zero]
  have hdiffW : DifferentiableAt ℝ (ffNCF σ X y) W :=
    (contDiff_ffNCF hσ X y).differentiable one_ne_zero W
  have hdiff0 : DifferentiableAt ℝ (layerSubdiffMap σ X y W l₀) (W.ofLp l₀) := by
    have hcd : ContDiff ℝ 1 (layerSubdiffMap σ X y W l₀) := by
      let emb : EuclideanSpace ℝ (Fin (dims l₀.succ) × Fin (dims l₀.castSucc)) →L[ℝ]
          FFWeights dims :=
        LinearMap.toContinuousLinearMap
          { toFun := fun U ↦ FFWeights.ofMat fun s ↦ Matrix.of fun r c ↦
              if hs : s = l₀ then
                U.ofLp (Fin.cast (congrArg (fun x : Fin L ↦ dims x.succ) hs) r,
                  Fin.cast (congrArg (fun x : Fin L ↦ dims x.castSucc) hs) c)
              else 0
            map_add' := fun U V ↦ PiLp.ext fun s ↦ PiLp.ext fun ⟨r, c⟩ ↦ by
              rw [← FFWeights.mat_apply, PiLp.add_apply, PiLp.add_apply, ← FFWeights.mat_apply,
                ← FFWeights.mat_apply, FFWeights.mat_ofMat, FFWeights.mat_ofMat,
                FFWeights.mat_ofMat, Matrix.of_apply, Matrix.of_apply, Matrix.of_apply]
              split_ifs <;> simp
            map_smul' := fun t U ↦ PiLp.ext fun s ↦ PiLp.ext fun ⟨r, c⟩ ↦ by
              rw [RingHom.id_apply, ← FFWeights.mat_apply, PiLp.smul_apply, PiLp.smul_apply,
                ← FFWeights.mat_apply, FFWeights.mat_ofMat, FFWeights.mat_ofMat,
                Matrix.of_apply, Matrix.of_apply, smul_eq_mul]
              split_ifs <;> simp }
      have heq : layerSubdiffMap σ X y W l₀ =
          fun U ↦ ffNCF σ X y (W + (emb U - emb (W.ofLp l₀))) := by
        funext U; rw [layerSubdiffMap_apply]; congr 1; refine PiLp.ext fun s ↦ ?_
        change Function.update W.ofLp l₀ U s =
          W.ofLp s + ((emb U).ofLp s - (emb (W.ofLp l₀)).ofLp s)
        by_cases hs : s = l₀
        · subst hs
          have hemb (V : EuclideanSpace ℝ (Fin (dims s.succ) × Fin (dims s.castSucc))) :
              (emb V).ofLp s = V := by
            ext ⟨r, c⟩; rw [← FFWeights.mat_apply]
            change (FFWeights.ofMat _).mat s r c = V.ofLp (r, c)
            rw [FFWeights.mat_ofMat, Matrix.of_apply, dite_eq_left rfl]; rfl
          rw [Function.update_self, hemb, hemb]; abel
        · have hemb0 (V : EuclideanSpace ℝ (Fin (dims l₀.succ) × Fin (dims l₀.castSucc))) :
              (emb V).ofLp s = 0 := by
            ext ⟨r, c⟩; rw [← FFWeights.mat_apply]
            change (FFWeights.ofMat _).mat s r c = 0
            rw [FFWeights.mat_ofMat, Matrix.of_apply, dite_eq_right (fun h ↦ (hs h).elim)]
          rw [Function.update_of_ne hs, hemb0, hemb0, sub_self, add_zero]
      rw [heq]
      exact (contDiff_ffNCF hσ X y).comp
        (contDiff_const.add (emb.contDiff.sub contDiff_const))
    exact hcd.differentiable one_ne_zero _
  have hderiv1 : HasDerivAt (fun t : ℝ ↦ ffNCF σ X y (W + t • E_W))
      ((gradient (ffNCF σ X y) W).mat l₀ r₀ c₀) 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ W + t • E_W) E_W 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const E_W).const_add W).congr_deriv (one_smul ℝ E_W)
    have hfd : HasFDerivAt (ffNCF σ X y) (innerSL ℝ (gradient (ffNCF σ X y) W))
        (W + (0 : ℝ) • E_W) := by
      rw [zero_smul, add_zero]
      exact hasGradientAt_iff_hasFDerivAt.1 hdiffW.hasGradientAt
    refine (hfd.comp_hasDerivAt 0 hline).congr_deriv ?_
    change ⟪gradient (ffNCF σ X y) W, E_W⟫_ℝ = _
    rw [PiLp.inner_apply, Finset.sum_eq_single l₀
      (fun s _ hs ↦ by
        rw [singleEntryL_ofLp_ne l₀ r₀ c₀ hs, inner_zero_right])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    change ⟪(gradient (ffNCF σ X y) W).ofLp l₀, E0⟫_ℝ = _
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_eq_single (r₀, c₀)
      (fun rc _ hrc ↦ by
        have h0 : E0.ofLp rc = 0 := by
          dsimp only [E0]; rw [singleEntryL_ofLp_eq, WithLp.ofLp_toLp, ite_eq_right hrc]
        rw [h0, zero_mul])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    have h1 : E0.ofLp (r₀, c₀) = 1 := by
      dsimp only [E0]; rw [singleEntryL_ofLp_eq, WithLp.ofLp_toLp, ite_eq_left rfl]
    rw [h1, one_mul, star_trivial, FFWeights.mat_apply]
  have hderiv2 : HasDerivAt (fun t : ℝ ↦ ffNCF σ X y (W + t • E_W))
      ((gradient (layerSubdiffMap σ X y W l₀) (W.ofLp l₀)).ofLp (r₀, c₀)) 0 := by
    rw [show (fun t : ℝ ↦ ffNCF σ X y (W + t • E_W)) =
        fun t ↦ layerSubdiffMap σ X y W l₀ (W.ofLp l₀ + t • E0) from
      funext fun t ↦ by rw [hcurve t, layerSubdiffMap_apply]]
    have hline : HasDerivAt (fun t : ℝ ↦ W.ofLp l₀ + t • E0) E0 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const E0).const_add (W.ofLp l₀)).congr_deriv (one_smul ℝ E0)
    have hfd : HasFDerivAt (layerSubdiffMap σ X y W l₀)
        (innerSL ℝ (gradient (layerSubdiffMap σ X y W l₀) (W.ofLp l₀)))
        (W.ofLp l₀ + (0 : ℝ) • E0) := by
      rw [zero_smul, add_zero]
      exact hasGradientAt_iff_hasFDerivAt.1 hdiff0.hasGradientAt
    refine (hfd.comp_hasDerivAt 0 hline).congr_deriv ?_
    change ⟪gradient (layerSubdiffMap σ X y W l₀) (W.ofLp l₀), E0⟫_ℝ = _
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_eq_single (r₀, c₀)
      (fun rc _ hrc ↦ by
        have h0 : E0.ofLp rc = 0 := by
          dsimp only [E0]; rw [singleEntryL_ofLp_eq, WithLp.ofLp_toLp, ite_eq_right hrc]
        rw [h0, zero_mul])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    have h1 : E0.ofLp (r₀, c₀) = 1 := by
      dsimp only [E0]; rw [singleEntryL_ofLp_eq, WithLp.ofLp_toLp, ite_eq_left rfl]
    rw [h1, one_mul, star_trivial]
  exact hderiv1.unique hderiv2

private lemma smoothBackpropVec_id_rankOne {m n : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    (hOut : dims (Fin.last (m + 2)) = 1)
    (a : ∀ l : Fin (m + 1), ES (dims l.castSucc.succ))
    (b : ∀ l : Fin (m + 1), ES (dims l.castSucc.castSucc))
    (wBar : ES (dims (Fin.last m).castSucc.succ)) (X : Fin n → ES (dims 0)) (y : ES n)
    (i : Fin n) :
    ∀ l : Fin (m + 1),
      smoothBackpropVec id (rankOneWeights a b wBar) X y i l.castSucc =
        (y.ofLp i * upperScale 1 a b wBar l) • nextVec b wBar l := by
  let P : Fin (m + 2) → Prop := fun l ↦ ∀ l₀ : Fin (m + 1), l = l₀.castSucc →
    smoothBackpropVec id (rankOneWeights a b wBar) X y i l₀.castSucc =
      (y.ofLp i * upperScale 1 a b wBar l₀) • nextVec b wBar l₀
  suffices hP : ∀ l : Fin (m + 2), P l from fun l ↦ hP l.castSucc l rfl
  have hrec : ∀ k : ℕ, ∀ l' : Fin (m + 2), m + 1 - l'.1 = k → P l' := fun k ↦ by
    induction k with
    | zero =>
        intro l' hk l₀ hl₀
        exfalso
        have h1 := congrArg Fin.val hl₀
        have := l'.2
        simp only [Fin.val_castSucc] at h1
        omega
    | succ k ih =>
        intro l' hk l₀ hl₀
        subst hl₀
        rw [smoothBackpropVec_castSucc]
        have hderiv : (Matrix.diagonal fun r : Fin (dims l₀.castSucc.succ) ↦
            deriv id ((ffPreAct id (rankOneWeights a b wBar) (X i) l₀.castSucc).ofLp r)) =
            (1 : Matrix (Fin (dims l₀.castSucc.succ)) (Fin (dims l₀.castSucc.succ)) ℝ) := by
          ext r c; simp [Matrix.diagonal_apply, Matrix.one_apply]
        rw [hderiv, show matVec (1 : Matrix _ _ ℝ) = id from by
          funext v; ext r; simp [matVec_ofLp, Matrix.one_mulVec], id_eq]
        refine l₀.lastCases (motive := fun l₁ ↦
            (∀ j : Fin (m + 1), l₁.succ = j.castSucc →
              smoothBackpropVec id (rankOneWeights a b wBar) X y i j.castSucc =
                (y.ofLp i * upperScale 1 a b wBar j) • nextVec b wBar j) →
            matVec ((rankOneWeights a b wBar).mat l₁.succ)ᵀ
                (smoothBackpropVec id (rankOneWeights a b wBar) X y i l₁.succ) =
              (y.ofLp i * upperScale 1 a b wBar l₁) • nextVec b wBar l₁)
          (fun _ ↦ by
            change matVec ((rankOneWeights a b wBar).mat (Fin.last (m + 1)))ᵀ
                (smoothBackpropVec id (rankOneWeights a b wBar) X y i (Fin.last (m + 1))) = _
            rw [smoothBackpropVec_last, upperScale_last, mul_one, nextVec_last]
            ext r
            rw [matVec_ofLp, Matrix.mulVec, dotProduct,
              fin_sum_unique_zero (by simpa using hOut), Matrix.transpose_apply,
              rankOneWeights_mat_last, Matrix.of_apply, WithLp.ofLp_toLp,
              PiLp.smul_apply, smul_eq_mul, mul_comm])
          (fun j ihj ↦ by
            have hj_eq : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
            have ih' := ihj j.succ hj_eq
            change matVec ((rankOneWeights a b wBar).mat j.succ.castSucc)ᵀ
                (smoothBackpropVec id (rankOneWeights a b wBar) X y i j.succ.castSucc) = _
            rw [ih', rankOneWeights_mat_castSucc, upperScale_castSucc, nextVec_castSucc]
            ext r
            rw [matVec_ofLp, Matrix.mulVec, dotProduct, PiLp.smul_apply, smul_eq_mul]
            simp only [Matrix.transpose_apply, vecOuter_apply, PiLp.smul_apply, smul_eq_mul]
            have hgam : (∑ c, (nextVec b wBar j.succ).ofLp c * (a j.succ).ofLp c) =
                gammaBar 1 a b wBar j.succ := by
              rw [gammaBar_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
              refine Finset.sum_congr rfl fun c _ ↦ ?_; simp [vecPow_ofLp, mul_comm]
            calc ∑ x, (a j.succ).ofLp x * (b j.succ).ofLp r *
                  ((y.ofLp i * upperScale 1 a b wBar j.succ) * (nextVec b wBar j.succ).ofLp x)
                = (y.ofLp i * upperScale 1 a b wBar j.succ) * (b j.succ).ofLp r *
                    ∑ x, (nextVec b wBar j.succ).ofLp x * (a j.succ).ofLp x := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_; ring
              _ = (y.ofLp i * (upperScale 1 a b wBar j.succ *
                    (gammaBar 1 a b wBar j.succ) ^ (1 ^ (m - (j.succ).1)))) *
                    (b j.succ).ofLp r := by
                  rw [hgam, one_pow, pow_one]; ring)
          fun j hj ↦ ih ⟨l₀.castSucc.1 + 1, by omega⟩ (by
            simp only [Fin.val_castSucc] at hk ⊢; omega) j hj
  exact fun l ↦ hrec (m + 1 - l.1) l rfl

private lemma vec_proportional_of_outer_eq {d : ℕ} {u v : ES d} (hu : ‖u‖ ≠ 0)
    (hnorm : ‖u‖ = ‖v‖)
    (heq : ∀ r₁ r₂ : Fin d, ‖u‖ ^ 2 * (u.ofLp r₁ * u.ofLp r₂) =
      ‖v‖ ^ 2 * (v.ofLp r₁ * v.ofLp r₂)) :
    ∃ q : ℝ, (q = 1 ∨ q = -1) ∧ v = q • u := by
  have hu2_ne : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 hu
  have huv : ∀ r₁ r₂ : Fin d, u.ofLp r₁ * u.ofLp r₂ = v.ofLp r₁ * v.ofLp r₂ := fun r₁ r₂ ↦
    mul_left_cancel₀ hu2_ne (by simpa [hnorm] using heq r₁ r₂)
  have hr₀_ex : ∃ r₀ : Fin d, u.ofLp r₀ ≠ 0 := by
    by_contra! h0
    exact hu (by rw [show u = 0 by ext r; exact h0 r, norm_zero])
  obtain ⟨r₀, hr₀⟩ := hr₀_ex
  have hv_sq : (v.ofLp r₀) ^ 2 = (u.ofLp r₀) ^ 2 := by
    have h1 := huv r₀ r₀; linear_combination -h1
  let q : ℝ := if 0 ≤ v.ofLp r₀ / u.ofLp r₀ then 1 else -1
  have hq : q = 1 ∨ q = -1 := by dsimp only [q]; split_ifs <;> simp
  have hq_eq : v.ofLp r₀ / u.ofLp r₀ = q := by
    have hdiv_sq : (v.ofLp r₀ / u.ofLp r₀) ^ 2 = 1 := by
      rw [div_pow, hv_sq, div_self (pow_ne_zero 2 hr₀)]
    rcases sq_eq_one_iff.1 hdiv_sq with hp | hn
    · dsimp only [q]; rw [hp, ite_eq_left (by norm_num)]
    · dsimp only [q]; rw [hn, ite_eq_right (by norm_num)]
  refine ⟨q, hq, ?_⟩
  ext r
  rw [PiLp.smul_apply, smul_eq_mul]
  have hr_eq : u.ofLp r * u.ofLp r₀ = v.ofLp r * v.ofLp r₀ := huv r r₀
  have hvr₀ : v.ofLp r₀ = q * u.ofLp r₀ := (div_eq_iff hr₀).1 hq_eq
  rw [hvr₀] at hr_eq
  have hfac : (u.ofLp r - q * v.ofLp r) * u.ofLp r₀ = 0 := by linear_combination hr_eq
  have hdiff : u.ofLp r - q * v.ofLp r = 0 := (mul_eq_zero.1 hfac).resolve_right hr₀
  have hq2 : q ^ 2 = 1 := by rcases hq with h | h <;> rw [h] <;> norm_num
  linear_combination -q * hdiff - v.ofLp r * hq2

/-- Auxiliary theorem for Theorem 3(ii) (`α = 1`, linear activation, Clarke KKT). -/
theorem thm_leaky_relu_kkt_eq_one_aux {m n : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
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
          (reducedNCF (leakyReLU α) (m + 1) X y) (b 0) := by
  subst hα
  rw [show leakyReLU 1 = id from funext leakyReLU_one]
  let W₀ : FFWeights dims := rankOneWeights a b wBar
  let gVec : ES (dims 0) := ∑ i : Fin n, y.ofLp i • X i
  let b0 : ES (dims 0) := b 0
  have hm_pos : (0 : ℝ) < m + 2 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (m + 2 : ℝ) := Real.sqrt_pos.2 hm_pos
  have hquarter_pos : (0 : ℝ) < (m + 2 : ℝ) ^ (1 / 4 : ℝ) := by positivity
  have hcd_W : ContDiff ℝ 1 (ffNCF id X y) := contDiff_ffNCF contDiff_id X y
  have hcd_b0 : ContDiff ℝ 1 (reducedNCF id (m + 1) X y) := contDiff_reducedNCF_id (m + 1) X y
  have hσ_poly : polyLeakyReLU (1 : ℝ) 1 = id := funext fun t ↦ by
    rw [polyLeakyReLU_one_slope, pow_one]; rfl
  have hgeom_eq : geomSum 1 (m + 2) = (m + 2 : ℝ) := by
    rw [geomSum_one_left]; simp [Nat.cast_add, Nat.cast_ofNat]
  constructor
  · intro hKKT
    have hKKT_poly : IsNonzeroClarkeSphereKKTPoint 1 (ffNCF (polyLeakyReLU 1 1) X y) W₀ := by
      simpa [hσ_poly] using hKKT
    obtain ⟨habs_mid, habs_last, ha4, hw_norm⟩ :=
      lemma_balance_ncf_rankOne 1 le_rfl hOut X y wBar hnorm_eq hKKT_poly
    rw [hgeom_eq] at habs_last ha4 hw_norm
    have ha_norm : ∀ l : Fin (m + 1), ‖a l‖ ^ 2 = 1 / Real.sqrt (m + 2 : ℝ) := fun l ↦ by
      have h4 := ha4 l
      simp only [Nat.cast_one, one_pow, one_div] at h4
      have hsq : (‖a l‖ ^ 2) ^ 2 = (1 / Real.sqrt (m + 2 : ℝ)) ^ 2 := by
        rw [← pow_mul, h4, div_pow, one_pow, Real.sq_sqrt hm_pos.le, one_div]
      exact (pow_left_inj₀ (sq_nonneg _) (by positivity) (by decide : 2 ≠ 0)).1 hsq
    have ha_ne : ∀ l : Fin (m + 1), ‖a l‖ ≠ 0 := fun l h0 ↦ by
      have h := ha_norm l; rw [h0, zero_pow two_ne_zero] at h
      have hp : (0 : ℝ) < 1 / Real.sqrt (m + 2 : ℝ) := by positivity
      exact hp.ne' h.symm
    have hb_align : ∀ l : Fin m, ∃ q : ℝ, (q = 1 ∨ q = -1) ∧ b l.succ = q • a l.castSucc :=
      fun l ↦ by
        have hnorm_l : ‖a l.castSucc‖ = ‖b l.succ‖ := by
          have h2 := ha_norm l.succ
          rw [hnorm_eq l.succ] at h2
          exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : 2 ≠ 0)).1
            ((ha_norm l.castSucc).trans h2.symm)
        refine vec_proportional_of_outer_eq (ha_ne l.castSucc) hnorm_l fun r₁ r₂ ↦ ?_
        have hlin := lemma_balance_ncf_linear X y hKKT l.castSucc r₁ r₂ r₁ r₂ rfl rfl
        have hL : ((W₀.mat l.castSucc.castSucc) * (W₀.mat l.castSucc.castSucc)ᵀ) r₁ r₂ =
            ‖a l.castSucc‖ ^ 2 * ((a l.castSucc).ofLp r₁ * (a l.castSucc).ofLp r₂) := by
          rw [Matrix.mul_apply, hnorm_eq l.castSucc, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [Matrix.transpose_apply, show W₀ = rankOneWeights a b wBar from rfl,
            rankOneWeights_mat_castSucc, vecOuter_apply, vecOuter_apply, Real.norm_eq_abs, sq_abs]
          ring
        have hR : ((W₀.mat l.castSucc.succ)ᵀ * (W₀.mat l.castSucc.succ)) r₁ r₂ =
            ‖b l.succ‖ ^ 2 * ((b l.succ).ofLp r₁ * (b l.succ).ofLp r₂) := by
          have hmat_eq : W₀.mat l.castSucc.succ = W₀.mat l.succ.castSucc := rfl
          rw [hmat_eq, Matrix.mul_apply, ← hnorm_eq l.succ, EuclideanSpace.norm_sq_eq,
            Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Matrix.transpose_apply, show W₀ = rankOneWeights a b wBar from rfl,
            rankOneWeights_mat_castSucc, vecOuter_apply, vecOuter_apply, Real.norm_eq_abs, sq_abs]
          ring
        rw [← hL, ← hR]; exact hlin
    rcases (isNonzeroClarkeSphereKKTPoint_iff.1 hKKT) with ⟨hKKT0, hf_ne⟩
    rcases (isClarkeSphereKKTPoint_iff.1 hKKT0) with ⟨_, lam, hG_mem₀⟩
    have hG_eq : gradient (ffNCF id X y) W₀ = -(lam • W₀) := by
      have h1 := hG_mem₀
      rw [clarkeGradSubdiff_eq_singleton_gradient hcd_W W₀, mem_singleton_iff] at h1
      exact h1.symm
    have hlam_ne : lam ≠ 0 := by
      intro h0
      have hG0 : -(0 • W₀) ∈ VariationalAnalysis.clarkeGradSubdiff (ffNCF id X y) W₀ := by
        simpa [h0] using hG_mem₀
      have hlast0 : (-(0 • W₀) : FFWeights dims).mat (Fin.last (m + 1)) = Matrix.of fun _ c ↦
          ∑ i : Fin n, y.ofLp i * (ffHiddenAct id W₀ (X i) (Fin.last m).castSucc.succ).ofLp c :=
        clarkeGrad_last_eq_sum (contDiff_id (𝕜 := ℝ)).locallyLipschitz hOut X y W₀ (-(0 • W₀))
          hG0
      have hsum_last_zero : ∀ c : Fin (dims (Fin.last (m + 1)).castSucc),
          (∑ i : Fin n, y.ofLp i *
            (ffHiddenAct id W₀ (X i) (Fin.last m).castSucc.succ).ofLp c) = 0 := fun c ↦ by
        have h1 := congrFun (congrFun hlast0 ⟨0, by simp [hOut]⟩) c
        rw [zero_smul, neg_zero, Matrix.of_apply] at h1
        have hmat0 : (0 : FFWeights dims).mat (Fin.last (m + 1)) ⟨0, by simp [hOut]⟩ c = 0 := by
          rw [FFWeights.mat_apply, PiLp.zero_apply, PiLp.zero_apply]
        rw [hmat0] at h1
        exact h1.symm
      have hf_zero : ffNCF id X y W₀ = 0 := by
        rw [ffNCF_apply]
        calc ∑ i : Fin n, y.ofLp i * ffNet id W₀ (X i)
            = ∑ i : Fin n, y.ofLp i * ∑ c : Fin (dims (Fin.last (m + 1)).castSucc),
                W₀.mat (Fin.last (m + 1)) ⟨0, by simp [hOut]⟩ c *
                  (ffHiddenAct id W₀ (X i) (Fin.last m).castSucc.succ).ofLp c := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [ffNet_eq_dotProduct _ hOut]; rfl
          _ = ∑ c : Fin (dims (Fin.last (m + 1)).castSucc),
                W₀.mat (Fin.last (m + 1)) ⟨0, by simp [hOut]⟩ c *
                  (∑ i : Fin n, y.ofLp i *
                    (ffHiddenAct id W₀ (X i) (Fin.last m).castSucc.succ).ofLp c) := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_; ring
          _ = 0 := Finset.sum_eq_zero fun c _ ↦ by rw [hsum_last_zero c, mul_zero]
      exact hf_ne hf_zero
    have hw_align : ∃ qL : ℝ, (qL = 1 ∨ qL = -1) ∧
        wBar = (qL / (m + 2 : ℝ) ^ (1 / 4 : ℝ)) • a (Fin.last m) := by
      have hlast := clarkeGrad_last_eq_sum (contDiff_id (𝕜 := ℝ)).locallyLipschitz hOut X y
        W₀ (-(lam • W₀)) hG_mem₀
      let r0 : Fin (dims (Fin.last (m + 2))) := ⟨0, by simp [hOut]⟩
      let κ : ℝ := -(lowerScale 1 a b wBar (Fin.last m) * ⟪b0, gVec⟫_ℝ) / lam
      have hw_par : wBar = κ • a (Fin.last m) := by
        ext c
        have hmat := congrFun (congrFun hlast r0) c
        rw [mat_neg, mat_smul, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
          show W₀ = rankOneWeights a b wBar from rfl, rankOneWeights_mat_last,
          Matrix.of_apply, Matrix.of_apply] at hmat
        have hact_sum : (∑ i : Fin n, y.ofLp i *
              (ffHiddenAct id W₀ (X i) (Fin.last m).castSucc.succ).ofLp c) =
            (lowerScale 1 a b wBar (Fin.last m) * ⟪b0, gVec⟫_ℝ) * (a (Fin.last m)).ofLp c := by
          calc ∑ i : Fin n, y.ofLp i *
                (ffHiddenAct id W₀ (X i) (Fin.last m).castSucc.succ).ofLp c
              = ∑ i : Fin n, y.ofLp i *
                  (lowerScale 1 a b wBar (Fin.last m) * ⟪b 0, X i⟫_ℝ *
                    (a (Fin.last m)).ofLp c) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [hiddenAct_id_rankOne, PiLp.smul_apply, smul_eq_mul]
            _ = lowerScale 1 a b wBar (Fin.last m) *
                  (∑ i : Fin n, y.ofLp i * ⟪b0, X i⟫_ℝ) * (a (Fin.last m)).ofLp c := by
                rw [Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                change _ = _ * (y.ofLp i * ⟪b 0, X i⟫_ℝ) * _; ring
            _ = _ := by
                congr 2; dsimp only [gVec]
                rw [inner_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [real_inner_smul_right]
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
        have hc : (m + 2 : ℝ) ^ (1 / 4 : ℝ) * |κ| * |(a (Fin.last m)).ofLp r₀| =
            1 * |(a (Fin.last m)).ofLp r₀| := by linear_combination -ha_last
        have hk1 : (m + 2 : ℝ) ^ (1 / 4 : ℝ) * |κ| = 1 :=
          mul_right_cancel₀ (abs_ne_zero.2 hr₀) hc
        exact eq_inv_of_mul_eq_one_right hk1
      let qL : ℝ := if 0 ≤ κ then 1 else -1
      have hqL : qL = 1 ∨ qL = -1 := by dsimp only [qL]; split_ifs <;> simp
      refine ⟨qL, hqL, ?_⟩
      rw [hw_par]; congr 1
      dsimp only [qL]
      by_cases h0 : 0 ≤ κ
      · rw [ite_eq_left h0, ← abs_of_nonneg h0, hκ_abs, ← one_div]
      · have hneg : κ = -|κ| := by rw [abs_of_neg (lt_of_not_ge h0)]; ring
        rw [ite_eq_right h0, hneg, hκ_abs]; ring
    have hred_ne : reducedNCF id (m + 1) X y b0 ≠ 0 := fun h0 ↦ hf_ne (by
      change ffNCF id X y W₀ = 0; rw [ffNCF_id_rankOne hOut a b wBar X y]
      change totalScale 1 a b wBar * reducedNCF id (m + 1) X y b0 = 0
      rw [h0, mul_zero])
    have hb0_norm : ‖b0‖ ^ 2 = 1 / Real.sqrt (m + 2 : ℝ) := by
      change ‖b 0‖ ^ 2 = _; rw [← hnorm_eq 0]; exact ha_norm 0
    have hrow0 : ∃ lamStar : ℝ, -(lamStar • b0) = gVec := by
      have hgam_ne : ∀ l : Fin (m + 1), gammaBar 1 a b wBar l ≠ 0 := Fin.lastCases
        (by
          rcases hw_align with ⟨qL, hqL, hw_eq⟩
          rw [gammaBar_def, nextVec_last, hw_eq,
            show vecPow 1 (a (Fin.last m)) = a (Fin.last m) by ext r; simp,
            real_inner_smul_left, real_inner_self_eq_norm_sq, ha_norm (Fin.last m)]
          have hq_ne : qL ≠ 0 := by rcases hqL with rfl | rfl <;> norm_num
          exact mul_ne_zero (div_ne_zero hq_ne hquarter_pos.ne') (one_div_pos.2 hsqrt_pos).ne')
        fun j ↦ by
          rcases hb_align j with ⟨q, hq, hbj⟩
          rw [gammaBar_def, nextVec_castSucc, hbj,
            show vecPow 1 (a j.castSucc) = a j.castSucc by ext r; simp,
            real_inner_smul_left, real_inner_self_eq_norm_sq, ha_norm j.castSucc]
          have hq_ne : q ≠ 0 := by rcases hq with rfl | rfl <;> norm_num
          exact mul_ne_zero hq_ne (one_div_pos.2 hsqrt_pos).ne'
      have hup_ne' : ∀ (d : ℕ) (l : Fin (m + 1)), m - l.1 = d → upperScale 1 a b wBar l ≠ 0 := by
        intro d; induction d with
        | zero =>
            intro l hd; have hl : l = Fin.last m := Fin.ext (by have := l.2; simp; omega)
            rw [hl, upperScale_last]; exact one_ne_zero
        | succ d ih =>
            intro l hd; refine l.lastCases (fun h0 ↦ by simp at h0) (fun j hj ↦ ?_) hd
            rw [upperScale_castSucc]
            have hsub : m - (j.succ).1 = d := by
              simp only [Fin.val_castSucc, Fin.val_succ] at hj ⊢; omega
            exact mul_ne_zero (ih j.succ hsub) (pow_ne_zero _ (hgam_ne j.succ))
      have hup0_ne : upperScale 1 a b wBar 0 ≠ 0 := hup_ne' (m - 0) 0 rfl
      have hr0_ex : ∃ r₀ : Fin (dims (0 : Fin (m + 1)).castSucc.succ), (a 0).ofLp r₀ ≠ 0 := by
        by_contra! h0; exact ha_ne 0 (by rw [show a 0 = 0 by ext r; exact h0 r, norm_zero])
      obtain ⟨r₀, hr₀⟩ := hr0_ex
      have hnext0_ne : (nextVec b wBar 0).ofLp r₀ ≠ 0 := by
        rcases eq_or_ne m 0 with rfl | hm
        · change (nextVec b wBar (Fin.last 0)).ofLp r₀ ≠ 0
          rcases hw_align with ⟨qL, hqL, hw_eq⟩
          have hq_ne : qL ≠ 0 := by rcases hqL with rfl | rfl <;> norm_num
          rw [nextVec_last, hw_eq, PiLp.smul_apply, smul_eq_mul]
          exact mul_ne_zero (div_ne_zero hq_ne hquarter_pos.ne') hr₀
        · let j0 : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
          rcases hb_align j0 with ⟨q, hq, hbj⟩
          have hq_ne : q ≠ 0 := by rcases hq with rfl | rfl <;> norm_num
          have hnv : (nextVec b wBar 0).ofLp r₀ = q * (a 0).ofLp r₀ := by
            have : ∀ (k : Fin (m + 1)) (hk : k = j0.castSucc)
                (r : Fin (dims k.castSucc.succ)),
                (nextVec b wBar k).ofLp r = q * (a k).ofLp r := by
              rintro _ rfl r; rw [nextVec_castSucc, hbj, PiLp.smul_apply, smul_eq_mul]
            exact this 0 (Fin.ext rfl) r₀
          rw [hnv]; exact mul_ne_zero hq_ne hr₀
      let C0 : ℝ := upperScale 1 a b wBar 0 * (nextVec b wBar 0).ofLp r₀
      have hC0_ne : C0 ≠ 0 := mul_ne_zero hup0_ne hnext0_ne
      refine ⟨lam * (a 0).ofLp r₀ / C0, ?_⟩
      ext c
      let l0 : Fin (m + 2) := (0 : Fin (m + 1)).castSucc
      let c' : Fin (dims l0.castSucc) := Fin.cast (congrArg dims (by simp [l0])) c
      have hg_mat := grad_ffNCF_mat_eq_layerSubdiff id contDiff_id X y W₀ l0 r₀ c'
      have hgd0 := (lemma_gd_nn_contDiff contDiff_id X y W₀ l0).1
      have hmat0 : (gradient (ffNCF id X y) W₀).mat l0 r₀ c' = C0 * gVec.ofLp c := by
        have hsum_mat : ∀ {R C : ℕ} (M : Fin n → Matrix (Fin R) (Fin C) ℝ)
            (r : Fin R) (c'' : Fin C), (∑ i : Fin n, M i) r c'' = ∑ i : Fin n, M i r c'' :=
          fun M r c'' ↦ by
            induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
            | empty => rw [Finset.sum_empty, Finset.sum_empty]; rfl
            | insert a s ha ih =>
                rw [Finset.sum_insert ha, Finset.sum_insert ha]
                change (M a + ∑ x ∈ s, M x) r c'' = _
                rw [Matrix.add_apply, ih]
        rw [hg_mat, hgd0, hsum_mat]
        calc ∑ i : Fin n, (vecOuter (smoothBackpropVec id W₀ X y i l0)
                (ffHiddenAct id W₀ (X i) l0.castSucc)) r₀ c'
            = ∑ i : Fin n, ((y.ofLp i * upperScale 1 a b wBar 0) *
                  (nextVec b wBar 0).ofLp r₀) * (X i).ofLp c := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [vecOuter_apply, show smoothBackpropVec id W₀ X y i l0 =
                smoothBackpropVec id W₀ X y i (0 : Fin (m + 1)).castSucc from rfl,
                smoothBackpropVec_id_rankOne hOut a b wBar X y i 0,
                PiLp.smul_apply, smul_eq_mul]
              have hx_eq : (ffHiddenAct id W₀ (X i) l0.castSucc).ofLp c' = (X i).ofLp c := by
                have : ∀ (k : Fin (m + 2 + 1)) (hk : k = 0) (j : Fin (dims k)) (hj : j.1 = c.1),
                    (ffHiddenAct id W₀ (X i) k).ofLp j = (X i).ofLp c := by
                  rintro _ rfl j hj; rw [ffHiddenAct_zero]; exact congrArg (X i).ofLp (Fin.ext hj)
                exact this _ (Fin.ext rfl) c' rfl
              rw [hx_eq]
          _ = C0 * (∑ i : Fin n, y.ofLp i * (X i).ofLp c) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only [C0]; ring
          _ = C0 * gVec.ofLp c := by
              congr 1; dsimp only [gVec]
              have hsum_ofLp : ∀ (s : Finset (Fin n)) (f : Fin n → ES (dims 0)),
                  (∑ i ∈ s, f i).ofLp c = ∑ i ∈ s, (f i).ofLp c := fun s f ↦ by
                induction s using Finset.induction_on with
                | empty => simp
                | insert a s ha ih => simp [Finset.sum_insert ha, ih]
              rw [hsum_ofLp]; exact Finset.sum_congr rfl fun i _ ↦ rfl
      have hlhs_mat : (gradient (ffNCF id X y) W₀).mat (0 : Fin (m + 1)).castSucc r₀ c' =
          -(lam * ((a 0).ofLp r₀ * b0.ofLp c)) := by
        rw [hG_eq, mat_neg, mat_smul, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
          show W₀ = rankOneWeights a b wBar from rfl, rankOneWeights_mat_castSucc, vecOuter_apply]
        have hb_eq : (b 0).ofLp c' = b0.ofLp c := by
          have : ∀ (k : Fin (m + 2 + 1)) (hk : k = 0) (j : Fin (dims k)) (hj : j.1 = c.1),
              (b 0).ofLp (Fin.cast (congrArg dims hk) j) = b0.ofLp c := by
            rintro _ rfl j hj; exact congrArg b0.ofLp (Fin.ext hj)
          exact this _ (Fin.ext rfl) c' rfl
        rw [hb_eq]
      have hmul_eq : C0 * gVec.ofLp c = -(lam * (a 0).ofLp r₀) * b0.ofLp c := by
        linear_combination -hmat0 + hlhs_mat
      rw [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
      exact mul_left_cancel₀ hC0_ne (by field_simp [hC0_ne]; linear_combination -hmul_eq)
    rcases hrow0 with ⟨lamStar, hlam_eq⟩
    refine ⟨ha_norm, hw_norm, hb_align, hw_align, ?_⟩
    change IsNonzeroClarkeSphereKKTPoint (1 / Real.sqrt (m + 2 : ℝ))
      (reducedNCF id (m + 1) X y) b0
    rw [isNonzeroClarkeSphereKKTPoint_iff]
    refine ⟨?_, hred_ne⟩
    rw [isClarkeSphereKKTPoint_iff]
    refine ⟨hb0_norm, lamStar, ?_⟩
    rw [clarkeGradSubdiff_reducedNCF_id, mem_singleton_iff]
    exact hlam_eq
  · rintro ⟨ha_norm, hw_norm, hb_align, hw_align, hb0_kkt⟩
    change IsNonzeroClarkeSphereKKTPoint (1 / Real.sqrt (m + 2 : ℝ))
      (reducedNCF id (m + 1) X y) b0 at hb0_kkt
    rw [isNonzeroClarkeSphereKKTPoint_iff] at hb0_kkt
    rcases hb0_kkt with ⟨hb0_kkt0, hred_ne⟩
    rw [isClarkeSphereKKTPoint_iff, clarkeGradSubdiff_reducedNCF_id] at hb0_kkt0
    rcases hb0_kkt0 with ⟨hb0_norm, lamStar, hlamStar_mem⟩
    rw [mem_singleton_iff] at hlamStar_mem
    have hW_norm : ‖W₀‖ ^ 2 = 1 :=
      rankOne_norm_sq_eq_one_lin hOut a b wBar hnorm_eq ha_norm hw_norm
    have hgam_eq : ∀ l : Fin (m + 1), ∃ q : ℝ, (q = 1 ∨ q = -1) ∧
        (l = Fin.last m → gammaBar 1 a b wBar l = q / (m + 2 : ℝ) ^ (3 / 4 : ℝ)) ∧
        (l ≠ Fin.last m → gammaBar 1 a b wBar l = q / Real.sqrt (m + 2 : ℝ)) := by
      refine Fin.lastCases ?_ (fun j ↦ ?_)
      · rcases hw_align with ⟨qL, hqL, hw_eq⟩
        refine ⟨qL, hqL, fun _ ↦ ?_, fun h ↦ (h rfl).elim⟩
        rw [gammaBar_def, nextVec_last, hw_eq,
          show vecPow 1 (a (Fin.last m)) = a (Fin.last m) by ext r; simp,
          real_inner_smul_left, real_inner_self_eq_norm_sq, ha_norm (Fin.last m)]
        have hrpow : (m + 2 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (m + 2 : ℝ) =
            (m + 2 : ℝ) ^ (3 / 4 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hm_pos]; norm_num
        rw [div_mul_div_comm, mul_one, hrpow]
      · rcases hb_align j with ⟨q, hq, hbj⟩
        refine ⟨q, hq, fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega, fun _ ↦ ?_⟩
        rw [gammaBar_def, nextVec_castSucc, hbj,
          show vecPow 1 (a j.castSucc) = a j.castSucc by ext r; simp,
          real_inner_smul_left, real_inner_self_eq_norm_sq, ha_norm j.castSucc]; ring
    have hgam_ne : ∀ l : Fin (m + 1), gammaBar 1 a b wBar l ≠ 0 := fun l ↦ by
      rcases hgam_eq l with ⟨q, hq, hl, hnl⟩
      have hq_ne : q ≠ 0 := by rcases hq with rfl | rfl <;> norm_num
      by_cases hlast : l = Fin.last m
      · rw [hl hlast]; exact div_ne_zero hq_ne (by positivity)
      · rw [hnl hlast]; exact div_ne_zero hq_ne hsqrt_pos.ne'
    have hls_ne : ∀ l : Fin (m + 1), lowerScale 1 a b wBar l ≠ 0 :=
      Fin.induction (by simp [lowerScale_zero]) fun k ih ↦ by
        rw [lowerScale_succ, pow_one]; exact mul_ne_zero ih (hgam_ne k.castSucc)
    have htot_ne : totalScale 1 a b wBar ≠ 0 := by
      rw [totalScale_def]; exact mul_ne_zero (hls_ne (Fin.last m)) (hgam_ne (Fin.last m))
    have hf_ne : ffNCF id X y W₀ ≠ 0 := by
      rw [ffNCF_id_rankOne hOut a b wBar X y]
      exact mul_ne_zero htot_ne hred_ne
    let lam : ℝ := -(m + 2 : ℝ) * ffNCF id X y W₀
    have hgVec_b0 : ⟪gVec, b0⟫_ℝ = reducedNCF id (m + 1) X y b0 :=
      (reducedNCF_id_eq_inner (m + 1) X y b0).symm
    have hlamStar_val : -lamStar = (m + 2 : ℝ) ^ (1 / 2 : ℝ) * reducedNCF id (m + 1) X y b0 := by
      have h1 : ⟪-(lamStar • b0), b0⟫_ℝ = ⟪gVec, b0⟫_ℝ := by rw [hlamStar_mem]
      rw [inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hb0_norm,
        hgVec_b0] at h1
      rw [← Real.sqrt_eq_rpow]
      field_simp [hsqrt_pos.ne'] at h1 ⊢; linear_combination h1
    have hgrad_all : gradient (ffNCF id X y) W₀ = -(lam • W₀) := by
      ext l₀ r₀ c₀
      rw [grad_ffNCF_mat_eq_layerSubdiff id contDiff_id X y W₀ l₀ r₀ c₀,
        (lemma_gd_nn_contDiff contDiff_id X y W₀ l₀).1,
        mat_neg, mat_smul, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
      have hsum_mat : ∀ (M : Fin n → Matrix (Fin (dims l₀.succ)) (Fin (dims l₀.castSucc)) ℝ),
          (∑ i : Fin n, M i) r₀ c₀ = ∑ i : Fin n, M i r₀ c₀ := fun M ↦ by
        induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
        | empty => rw [Finset.sum_empty, Finset.sum_empty]; rfl
        | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            change (M a + ∑ x ∈ s, M x) r₀ c₀ = _
            rw [Matrix.add_apply, ih]
      rw [hsum_mat]
      refine l₀.lastCases (motive := fun l' ↦ ∀ (hl : l₀ = l')
          (r' : Fin (dims l'.succ)) (c' : Fin (dims l'.castSucc)),
          (∑ i : Fin n, (vecOuter (smoothBackpropVec id W₀ X y i l')
            (ffHiddenAct id W₀ (X i) l'.castSucc)) r' c') = -(lam * W₀.mat l' r' c'))
        (fun _ r' c' ↦ by
          have hsum_last : (∑ i : Fin n, (vecOuter (smoothBackpropVec id W₀ X y i
                (Fin.last (m + 1)))
                (ffHiddenAct id W₀ (X i) (Fin.last (m + 1)).castSucc)) r' c') =
              lowerScale 1 a b wBar (Fin.last m) * reducedNCF id (m + 1) X y b0 *
                (a (Fin.last m)).ofLp c' := by
            calc ∑ i : Fin n, (vecOuter (smoothBackpropVec id W₀ X y i (Fin.last (m + 1)))
                    (ffHiddenAct id W₀ (X i) (Fin.last (m + 1)).castSucc)) r' c'
                = ∑ i : Fin n, y.ofLp i * (lowerScale 1 a b wBar (Fin.last m) * ⟪b0, X i⟫_ℝ *
                    (a (Fin.last m)).ofLp c') := by
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  rw [vecOuter_apply, smoothBackpropVec_last, WithLp.ofLp_toLp]
                  change _ * (ffHiddenAct id W₀ (X i) (Fin.last m).castSucc.succ).ofLp c' = _
                  rw [hiddenAct_id_rankOne, PiLp.smul_apply, smul_eq_mul]; rfl
              _ = lowerScale 1 a b wBar (Fin.last m) *
                    (∑ i : Fin n, y.ofLp i * ⟪X i, b0⟫_ℝ) * (a (Fin.last m)).ofLp c' := by
                  rw [Finset.mul_sum, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [real_inner_comm b0 (X i)]; ring
              _ = _ := by
                  congr 2; rw [reducedNCF_apply]; simp
          rw [hsum_last, show W₀ = rankOneWeights a b wBar from rfl, rankOneWeights_mat_last,
            Matrix.of_apply]
          rcases hw_align with ⟨qL, hqL, hw_eq⟩
          have hq2 : qL ^ 2 = 1 := by rcases hqL with rfl | rfl <;> norm_num
          have hgam_last : gammaBar 1 a b wBar (Fin.last m) =
              qL / (m + 2 : ℝ) ^ (3 / 4 : ℝ) := by
            rcases hgam_eq (Fin.last m) with ⟨qL', hqL', hl, _⟩
            have := hl rfl
            rw [gammaBar_def, nextVec_last, hw_eq,
              show vecPow 1 (a (Fin.last m)) = a (Fin.last m) by ext r; simp,
              real_inner_smul_left, real_inner_self_eq_norm_sq, ha_norm (Fin.last m)] at this ⊢
            have hrpow : (m + 2 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (m + 2 : ℝ) =
                (m + 2 : ℝ) ^ (3 / 4 : ℝ) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_add hm_pos]; norm_num
            rw [div_mul_div_comm, mul_one, hrpow]
          rw [hw_eq, PiLp.smul_apply, smul_eq_mul]
          dsimp only [lam]
          rw [ffNCF_id_rankOne hOut a b wBar X y, totalScale_def, hgam_last,
            show lowerScale 1 a b ((qL / (m + 2 : ℝ) ^ (1 / 4 : ℝ)) • a (Fin.last m))
              (Fin.last m) = lowerScale 1 a b wBar (Fin.last m) from by rw [hw_eq]]
          have hrpow1 : (m + 2 : ℝ) * (qL / (m + 2 : ℝ) ^ (3 / 4 : ℝ)) *
              (qL / (m + 2 : ℝ) ^ (1 / 4 : ℝ)) = 1 := by
            have hsum_exp : (m + 2 : ℝ) ^ (3 / 4 : ℝ) * (m + 2 : ℝ) ^ (1 / 4 : ℝ) = m + 2 := by
              rw [← Real.rpow_add hm_pos]; norm_num
            calc (m + 2 : ℝ) * (qL / (m + 2 : ℝ) ^ (3 / 4 : ℝ)) *
                  (qL / (m + 2 : ℝ) ^ (1 / 4 : ℝ))
                = (m + 2 : ℝ) * (qL ^ 2) /
                    ((m + 2 : ℝ) ^ (3 / 4 : ℝ) * (m + 2 : ℝ) ^ (1 / 4 : ℝ)) := by ring
              _ = 1 := by rw [hq2, mul_one, hsum_exp, div_self hm_pos.ne']
          change lowerScale 1 a b wBar (Fin.last m) * reducedNCF id (m + 1) X y b0 *
            (a (Fin.last m)).ofLp c' =
            -(-(m + 2 : ℝ) * (lowerScale 1 a b wBar (Fin.last m) *
              (qL / (m + 2 : ℝ) ^ (3 / 4 : ℝ)) * reducedNCF id (m + 1) X y b0) *
              (qL / (m + 2 : ℝ) ^ (1 / 4 : ℝ) * (a (Fin.last m)).ofLp c'))
          calc lowerScale 1 a b wBar (Fin.last m) * reducedNCF id (m + 1) X y b0 *
                (a (Fin.last m)).ofLp c'
              = lowerScale 1 a b wBar (Fin.last m) * reducedNCF id (m + 1) X y b0 *
                  (a (Fin.last m)).ofLp c' * 1 := by ring
            _ = lowerScale 1 a b wBar (Fin.last m) * reducedNCF id (m + 1) X y b0 *
                  (a (Fin.last m)).ofLp c' *
                  ((m + 2 : ℝ) * (qL / (m + 2 : ℝ) ^ (3 / 4 : ℝ)) *
                    (qL / (m + 2 : ℝ) ^ (1 / 4 : ℝ))) := by rw [hrpow1]
            _ = _ := by ring)
        (Fin.cases
          (fun _ r' c' ↦ by
            let c'' : Fin (dims 0) := Fin.cast (congrArg dims (by simp)) c'
            have hsum0 : (∑ i : Fin n, (vecOuter (smoothBackpropVec id W₀ X y i
                  (0 : Fin (m + 1)).castSucc)
                  (ffHiddenAct id W₀ (X i) (0 : Fin (m + 1)).castSucc.castSucc)) r' c') =
                upperScale 1 a b wBar 0 * (nextVec b wBar 0).ofLp r' * gVec.ofLp c'' := by
              calc ∑ i : Fin n, (vecOuter (smoothBackpropVec id W₀ X y i
                      (0 : Fin (m + 1)).castSucc)
                      (ffHiddenAct id W₀ (X i) (0 : Fin (m + 1)).castSucc.castSucc)) r' c'
                  = ∑ i : Fin n, (upperScale 1 a b wBar 0 *
                      (nextVec b wBar 0).ofLp r') * (y.ofLp i * (X i).ofLp c'') := by
                    refine Finset.sum_congr rfl fun i _ ↦ ?_
                    rw [vecOuter_apply, smoothBackpropVec_id_rankOne hOut a b wBar X y i 0,
                      PiLp.smul_apply, smul_eq_mul]
                    have hx_eq :
                        (ffHiddenAct id W₀ (X i) (0 : Fin (m + 1)).castSucc.castSucc).ofLp c' =
                          (X i).ofLp c'' := by
                      have : ∀ (k : Fin (m + 2 + 1)) (hk : k = 0) (j : Fin (dims k))
                          (hj : j.1 = c''.1),
                          (ffHiddenAct id W₀ (X i) k).ofLp j = (X i).ofLp c'' := by
                        rintro _ rfl j hj; rw [ffHiddenAct_zero]
                        exact congrArg (X i).ofLp (Fin.ext hj)
                      exact this _ (Fin.ext rfl) c' rfl
                    rw [hx_eq]; ring
                _ = upperScale 1 a b wBar 0 * (nextVec b wBar 0).ofLp r' * gVec.ofLp c'' := by
                    rw [← Finset.mul_sum]
                    congr 1; dsimp only [gVec]
                    have hsum_ofLp : ∀ (s : Finset (Fin n)) (f : Fin n → ES (dims 0)),
                        (∑ i ∈ s, f i).ofLp c'' = ∑ i ∈ s, (f i).ofLp c'' := fun s f ↦ by
                      induction s using Finset.induction_on with
                      | empty => simp
                      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
                    rw [hsum_ofLp]; refine Finset.sum_congr rfl fun i _ ↦ ?_
                    change y.ofLp i * (X i).ofLp c'' = (y.ofLp i • X i).ofLp c''
                    rw [PiLp.smul_apply, smul_eq_mul]
            have hsum0' : (∑ i : Fin n, (vecOuter (smoothBackpropVec id W₀ X y i
                  (0 : Fin (m + 1)).castSucc)
                  (ffHiddenAct id W₀ (X i) (0 : Fin (m + 1)).castSucc.castSucc)) r' c') =
                upperScale 1 a b wBar 0 * (nextVec b wBar 0).ofLp r' * gVec.ofLp c'' := hsum0
            have hg_eq_lam : gVec.ofLp c'' = (-lamStar) * b0.ofLp c'' := by
              have h1 := congrArg (fun v : ES (dims 0) ↦ v.ofLp c'') hlamStar_mem.symm
              change gVec.ofLp c'' = -(lamStar * b0.ofLp c'') at h1
              linarith
            rw [hsum0', hg_eq_lam, hlamStar_val]
            rw [show W₀ = rankOneWeights a b wBar from rfl, rankOneWeights_mat_castSucc,
              vecOuter_apply]
            have hb_eq : (b 0).ofLp c' = b0.ofLp c'' := by
              have : ∀ (k : Fin (m + 2 + 1)) (hk : k = 0) (j : Fin (dims k))
                  (hj : j.1 = c''.1),
                  (b 0).ofLp (Fin.cast (congrArg dims hk) j) = b0.ofLp c'' := by
                rintro _ rfl j hj; exact congrArg b0.ofLp (Fin.ext hj)
              exact this _ (Fin.ext rfl) c' rfl
            rw [hb_eq]
            have hup0_tot : upperScale 1 a b wBar 0 * gammaBar 1 a b wBar 0 =
                totalScale 1 a b wBar := by
              simpa [lowerScale_zero, one_mul, pow_one] using midScale_eq_totalScale 1 a b wBar 0
            have hmid0 : upperScale 1 a b wBar 0 * (nextVec b wBar 0).ofLp r' *
                ((m + 2 : ℝ) ^ (1 / 2 : ℝ)) =
                (m + 2 : ℝ) * totalScale 1 a b wBar * (a 0).ofLp r' := by
              rcases eq_or_ne m 0 with rfl | hm
              · rcases hw_align with ⟨qL, hqL, hw_eq⟩
                have hq2 : qL ^ 2 = 1 := by rcases hqL with rfl | rfl <;> norm_num
                have hgam_last : gammaBar 1 a b wBar (Fin.last 0) =
                    qL / ((0 : ℕ) + 2 : ℝ) ^ (3 / 4 : ℝ) := by
                  rw [gammaBar_def, nextVec_last, hw_eq,
                    show vecPow 1 (a (Fin.last 0)) = a (Fin.last 0) by ext r; simp,
                    real_inner_smul_left, real_inner_self_eq_norm_sq, ha_norm (Fin.last 0)]
                  have hrpow : ((0 : ℕ) + 2 : ℝ) ^ (1 / 4 : ℝ) *
                      Real.sqrt ((0 : ℕ) + 2 : ℝ) = ((0 : ℕ) + 2 : ℝ) ^ (3 / 4 : ℝ) := by
                    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity)]; norm_num
                  rw [div_mul_div_comm, mul_one, hrpow]
                change upperScale 1 a b wBar (Fin.last 0) * (nextVec b wBar (Fin.last 0)).ofLp r' *
                    ((0 : ℕ) + 2 : ℝ) ^ (1 / 2 : ℝ) =
                    ((0 : ℕ) + 2 : ℝ) * totalScale 1 a b wBar * (a (Fin.last 0)).ofLp r'
                rw [upperScale_last, one_mul, nextVec_last, hw_eq, PiLp.smul_apply,
                  smul_eq_mul, totalScale_def,
                  show lowerScale 1 a b ((qL / ((0 : ℕ) + 2 : ℝ) ^ (1 / 4 : ℝ)) • a (Fin.last 0))
                    (Fin.last 0) = 1 from lowerScale_zero 1 a _ _,
                  one_mul,
                  show gammaBar 1 a b ((qL / ((0 : ℕ) + 2 : ℝ) ^ (1 / 4 : ℝ)) • a (Fin.last 0))
                    (Fin.last 0) = gammaBar 1 a b wBar (Fin.last 0) from by rw [hw_eq],
                  hgam_last]
                have hrpow2 : ((0 : ℕ) + 2 : ℝ) ^ (1 / 2 : ℝ) / ((0 : ℕ) + 2 : ℝ) ^ (1 / 4 : ℝ) =
                    ((0 : ℕ) + 2 : ℝ) / ((0 : ℕ) + 2 : ℝ) ^ (3 / 4 : ℝ) := by
                  rw [div_eq_div_iff (by positivity) (by positivity),
                    ← Real.rpow_add (by positivity : (0 : ℝ) < (0 : ℕ) + 2)]
                  conv_rhs =>
                    lhs
                    rw [← Real.rpow_one ((0 : ℕ) + 2 : ℝ)]
                  rw [← Real.rpow_add (by positivity : (0 : ℝ) < (0 : ℕ) + 2)]
                  congr 1; norm_num
                calc qL / ((0 : ℕ) + 2 : ℝ) ^ (1 / 4 : ℝ) * (a (Fin.last 0)).ofLp r' *
                      ((0 : ℕ) + 2 : ℝ) ^ (1 / 2 : ℝ)
                    = qL * (((0 : ℕ) + 2 : ℝ) ^ (1 / 2 : ℝ) / ((0 : ℕ) + 2 : ℝ) ^ (1 / 4 : ℝ)) *
                        (a (Fin.last 0)).ofLp r' := by ring
                  _ = qL * (((0 : ℕ) + 2 : ℝ) / ((0 : ℕ) + 2 : ℝ) ^ (3 / 4 : ℝ)) *
                        (a (Fin.last 0)).ofLp r' * qL ^ 2 := by rw [hrpow2, hq2, mul_one]
                  _ = ((0 : ℕ) + 2 : ℝ) * (qL / ((0 : ℕ) + 2 : ℝ) ^ (3 / 4 : ℝ)) *
                        (a (Fin.last 0)).ofLp r' * qL ^ 2 := by ring
                  _ = _ := by rw [hq2, mul_one]
              · let j0 : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
                rcases hb_align j0 with ⟨q, hq, hbj⟩
                have hnv : (nextVec b wBar 0).ofLp r' = q * (a 0).ofLp r' := by
                  have : ∀ (k : Fin (m + 1)) (hk : k = j0.castSucc)
                      (r : Fin (dims k.castSucc.succ)),
                      (nextVec b wBar k).ofLp r = q * (a k).ofLp r := by
                    rintro _ rfl r; rw [nextVec_castSucc, hbj, PiLp.smul_apply, smul_eq_mul]
                  exact this 0 (Fin.ext rfl) r'
                have hgam0 : gammaBar 1 a b wBar 0 = q / Real.sqrt (m + 2 : ℝ) := by
                  have hnv_vec : nextVec b wBar 0 = q • a 0 := by
                    ext r
                    have : ∀ (k : Fin (m + 1)) (hk : k = j0.castSucc)
                        (r'' : Fin (dims k.castSucc.succ)),
                        (nextVec b wBar k).ofLp r'' = q * (a k).ofLp r'' := by
                      rintro _ rfl r''; rw [nextVec_castSucc, hbj, PiLp.smul_apply, smul_eq_mul]
                    exact this 0 (Fin.ext rfl) r
                  rw [gammaBar_def, hnv_vec,
                    show vecPow 1 (a 0) = a 0 by
                      ext r; rw [vecPow_def, vecMap_ofLp, pow_one],
                    real_inner_smul_left, real_inner_self_eq_norm_sq, ha_norm 0]; ring
                rw [hnv, ← hup0_tot, hgam0, ← Real.sqrt_eq_rpow]
                calc upperScale 1 a b wBar 0 * (q * (a 0).ofLp r') * Real.sqrt (m + 2 : ℝ)
                    = upperScale 1 a b wBar 0 * (q * Real.sqrt (m + 2 : ℝ)) * (a 0).ofLp r' := by
                      ring
                  _ = upperScale 1 a b wBar 0 * ((m + 2 : ℝ) * (q / Real.sqrt (m + 2 : ℝ))) *
                        (a 0).ofLp r' := by
                      congr 2
                      rw [mul_div_assoc', eq_div_iff hsqrt_pos.ne',
                        show q * Real.sqrt (m + 2 : ℝ) * Real.sqrt (m + 2 : ℝ) =
                          q * (Real.sqrt (m + 2 : ℝ) * Real.sqrt (m + 2 : ℝ)) by ring,
                        Real.mul_self_sqrt hm_pos.le]; ring
                  _ = _ := by ring
            dsimp only [lam]
            rw [ffNCF_id_rankOne hOut a b wBar X y]
            have hgoal0 : upperScale 1 a b wBar 0 * (nextVec b wBar 0).ofLp r' *
                (((m + 2 : ℝ) ^ (1 / 2 : ℝ) * reducedNCF id (m + 1) X y b0) * b0.ofLp c'') =
                -((-(m + 2 : ℝ) * (totalScale 1 a b wBar * reducedNCF id (m + 1) X y (b 0))) *
                  ((a 0).ofLp r' * b0.ofLp c'')) := by
              change _ = -((-(m + 2 : ℝ) * (totalScale 1 a b wBar *
                  reducedNCF id (m + 1) X y b0)) * ((a 0).ofLp r' * b0.ofLp c''))
              linear_combination reducedNCF id (m + 1) X y b0 * b0.ofLp c'' * hmid0
            exact hgoal0)
          fun j _ r' c' ↦ by
            have hsum_j : (∑ i : Fin n, (vecOuter (smoothBackpropVec id W₀ X y i
                  j.succ.castSucc)
                  (ffHiddenAct id W₀ (X i) j.succ.castSucc.castSucc)) r' c') =
                (upperScale 1 a b wBar j.succ * lowerScale 1 a b wBar j.castSucc *
                  reducedNCF id (m + 1) X y b0) *
                  ((nextVec b wBar j.succ).ofLp r' * (a j.castSucc).ofLp c') := by
              calc ∑ i : Fin n, (vecOuter (smoothBackpropVec id W₀ X y i j.succ.castSucc)
                      (ffHiddenAct id W₀ (X i) j.succ.castSucc.castSucc)) r' c'
                  = ∑ i : Fin n, (upperScale 1 a b wBar j.succ * lowerScale 1 a b wBar j.castSucc *
                      ((nextVec b wBar j.succ).ofLp r' * (a j.castSucc).ofLp c')) *
                      (y.ofLp i * ⟪X i, b0⟫_ℝ) := by
                    refine Finset.sum_congr rfl fun i _ ↦ ?_
                    rw [vecOuter_apply, smoothBackpropVec_id_rankOne hOut a b wBar X y i j.succ,
                      PiLp.smul_apply, smul_eq_mul]
                    change _ * (ffHiddenAct id W₀ (X i) j.castSucc.castSucc.succ).ofLp c' = _
                    rw [hiddenAct_id_rankOne, PiLp.smul_apply, smul_eq_mul]
                    have hin : ⟪b 0, X i⟫_ℝ = ⟪X i, b0⟫_ℝ := real_inner_comm (X i) (b 0)
                    rw [hin]; ring
                _ = (upperScale 1 a b wBar j.succ * lowerScale 1 a b wBar j.castSucc *
                      ((nextVec b wBar j.succ).ofLp r' * (a j.castSucc).ofLp c')) *
                      (∑ i : Fin n, y.ofLp i * ⟪X i, b0⟫_ℝ) := by
                    rw [← Finset.mul_sum]
                _ = _ := by
                    have hred : (∑ i : Fin n, y.ofLp i * ⟪X i, b0⟫_ℝ) =
                        reducedNCF id (m + 1) X y b0 := by
                      rw [reducedNCF_apply]; simp
                    rw [hred]; ring
            rw [hsum_j, show W₀ = rankOneWeights a b wBar from rfl,
              rankOneWeights_mat_castSucc, vecOuter_apply]
            rcases hb_align j with ⟨qj, hqj, hbj⟩
            have hqj2 : qj ^ 2 = 1 := by rcases hqj with rfl | rfl <;> norm_num
            have hgam_j : gammaBar 1 a b wBar j.castSucc = qj / Real.sqrt (m + 2 : ℝ) := by
              rw [gammaBar_def, nextVec_castSucc, hbj,
                show vecPow 1 (a j.castSucc) = a j.castSucc by
                  ext r; rw [vecPow_def, vecMap_ofLp, pow_one],
                real_inner_smul_left, real_inner_self_eq_norm_sq, ha_norm j.castSucc]; ring
            have hup_tot : upperScale 1 a b wBar j.succ * gammaBar 1 a b wBar j.succ *
                lowerScale 1 a b wBar j.succ = totalScale 1 a b wBar := by
              have hmidj := midScale_eq_totalScale 1 a b wBar j.succ
              simp only [pow_one, one_pow] at hmidj; linear_combination hmidj
            have hls_step : lowerScale 1 a b wBar j.succ =
                lowerScale 1 a b wBar j.castSucc * (qj / Real.sqrt (m + 2 : ℝ)) := by
              rw [lowerScale_succ, pow_one, hgam_j]
            have hnext_eq : (nextVec b wBar j.succ).ofLp r' =
                Real.sqrt (m + 2 : ℝ) * gammaBar 1 a b wBar j.succ * (a j.succ).ofLp r' := by
              refine j.succ.lastCases (motive := fun l' ↦
                  ∀ (h : j.succ = l') (r'' : Fin (dims l'.castSucc.succ)),
                    (nextVec b wBar l').ofLp r'' =
                      Real.sqrt (m + 2 : ℝ) * gammaBar 1 a b wBar l' * (a l').ofLp r'')
                (fun _ r'' ↦ by
                  rcases hw_align with ⟨qL, hqL, hw_eq⟩
                  have hgam_last : gammaBar 1 a b wBar (Fin.last m) =
                      qL / (m + 2 : ℝ) ^ (3 / 4 : ℝ) := by
                    rw [gammaBar_def, nextVec_last, hw_eq,
                      show vecPow 1 (a (Fin.last m)) = a (Fin.last m) by ext r; simp,
                      real_inner_smul_left, real_inner_self_eq_norm_sq, ha_norm (Fin.last m)]
                    have hrpow : (m + 2 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (m + 2 : ℝ) =
                        (m + 2 : ℝ) ^ (3 / 4 : ℝ) := by
                      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hm_pos]; norm_num
                    rw [div_mul_div_comm, mul_one, hrpow]
                  rw [nextVec_last, hw_eq, PiLp.smul_apply, smul_eq_mul,
                    show gammaBar 1 a b ((qL / (m + 2 : ℝ) ^ (1 / 4 : ℝ)) • a (Fin.last m))
                      (Fin.last m) = gammaBar 1 a b wBar (Fin.last m) from by rw [hw_eq],
                    hgam_last]
                  have hrpow_eq : Real.sqrt (m + 2 : ℝ) / (m + 2 : ℝ) ^ (3 / 4 : ℝ) =
                      1 / (m + 2 : ℝ) ^ (1 / 4 : ℝ) := by
                    rw [Real.sqrt_eq_rpow, div_eq_div_iff (by positivity) (by positivity),
                      one_mul, ← Real.rpow_add hm_pos]; congr 1; norm_num
                  calc qL / (m + 2 : ℝ) ^ (1 / 4 : ℝ) * (a (Fin.last m)).ofLp r''
                      = qL * (1 / (m + 2 : ℝ) ^ (1 / 4 : ℝ)) * (a (Fin.last m)).ofLp r'' := by
                        ring
                    _ = qL * (Real.sqrt (m + 2 : ℝ) / (m + 2 : ℝ) ^ (3 / 4 : ℝ)) *
                          (a (Fin.last m)).ofLp r'' := by rw [hrpow_eq]
                    _ = _ := by ring)
                (fun k _ r'' ↦ by
                  rcases hb_align k with ⟨qk, hqk, hbk⟩
                  have hgam_k : gammaBar 1 a b wBar k.castSucc = qk / Real.sqrt (m + 2 : ℝ) := by
                    rw [gammaBar_def, nextVec_castSucc, hbk,
                      show vecPow 1 (a k.castSucc) = a k.castSucc by ext r; simp,
                      real_inner_smul_left, real_inner_self_eq_norm_sq, ha_norm k.castSucc]; ring
                  rw [nextVec_castSucc, hbk, PiLp.smul_apply, smul_eq_mul, hgam_k]
                  field_simp [hsqrt_pos.ne']) rfl r'
            have hinv_m : (m + 2 : ℝ) * (qj / Real.sqrt (m + 2 : ℝ)) =
                qj * Real.sqrt (m + 2 : ℝ) := by
              rw [← mul_div_assoc, div_eq_iff hsqrt_pos.ne',
                show qj * Real.sqrt (m + 2 : ℝ) * Real.sqrt (m + 2 : ℝ) =
                  qj * (Real.sqrt (m + 2 : ℝ) * Real.sqrt (m + 2 : ℝ)) by ring,
                Real.mul_self_sqrt hm_pos.le]; ring
            dsimp only [lam]
            rw [ffNCF_id_rankOne hOut a b wBar X y, ← hup_tot, hls_step, hnext_eq, hbj,
              PiLp.smul_apply, smul_eq_mul]
            change upperScale 1 a b wBar j.succ * lowerScale 1 a b wBar j.castSucc *
                reducedNCF id (m + 1) X y b0 *
                (Real.sqrt (m + 2 : ℝ) * gammaBar 1 a b wBar j.succ * (a j.succ).ofLp r' *
                  (a j.castSucc).ofLp c') =
              -(-(m + 2 : ℝ) *
                  (upperScale 1 a b wBar j.succ * gammaBar 1 a b wBar j.succ *
                    (lowerScale 1 a b wBar j.castSucc * (qj / Real.sqrt (m + 2 : ℝ))) *
                    reducedNCF id (m + 1) X y b0) *
                  ((a j.succ).ofLp r' * (qj * (a j.castSucc).ofLp c')))
            calc upperScale 1 a b wBar j.succ * lowerScale 1 a b wBar j.castSucc *
                  reducedNCF id (m + 1) X y b0 *
                  (Real.sqrt (m + 2 : ℝ) * gammaBar 1 a b wBar j.succ * (a j.succ).ofLp r' *
                    (a j.castSucc).ofLp c')
                = upperScale 1 a b wBar j.succ * gammaBar 1 a b wBar j.succ *
                    lowerScale 1 a b wBar j.castSucc * (qj ^ 2 * Real.sqrt (m + 2 : ℝ)) *
                    reducedNCF id (m + 1) X y b0 *
                    ((a j.succ).ofLp r' * (a j.castSucc).ofLp c') := by rw [hqj2]; ring
              _ = upperScale 1 a b wBar j.succ * gammaBar 1 a b wBar j.succ *
                    lowerScale 1 a b wBar j.castSucc * (qj * (m + 2 : ℝ) *
                      (qj / Real.sqrt (m + 2 : ℝ))) * reducedNCF id (m + 1) X y b0 *
                    ((a j.succ).ofLp r' * (a j.castSucc).ofLp c') := by
                  rw [show qj * (m + 2 : ℝ) * (qj / Real.sqrt (m + 2 : ℝ)) =
                    qj * ((m + 2 : ℝ) * (qj / Real.sqrt (m + 2 : ℝ))) by ring, hinv_m]; ring
              _ = _ := by ring) rfl r₀ c₀
    rw [isNonzeroClarkeSphereKKTPoint_iff]
    refine ⟨?_, hf_ne⟩
    rw [isClarkeSphereKKTPoint_iff, clarkeGradSubdiff_eq_singleton_gradient hcd_W W₀]
    exact ⟨hW_norm, lam, by rw [mem_singleton_iff, hgrad_all]⟩

/-- Auxiliary smooth `IsNonzeroSphereKKTPoint` counterpart of `thm_leaky_relu_kkt_eq_one_aux`. -/
theorem thm_leaky_relu_kkt_eq_one_smooth_aux {m n : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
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
          (reducedNCF (leakyReLU α) (m + 1) X y) (b 0) := by
  subst hα
  let W₀ : FFWeights dims := rankOneWeights a b wBar
  let b0 : ES (dims 0) := b 0
  have h1_id : leakyReLU 1 = id := funext leakyReLU_one
  have hcd_W : ContDiff ℝ 1 (ffNCF (leakyReLU 1) X y) := by
    rw [h1_id]; exact contDiff_ffNCF contDiff_id X y
  have hcd_b0 : ContDiff ℝ 1 (reducedNCF (leakyReLU 1) (m + 1) X y) := by
    rw [h1_id]; exact contDiff_reducedNCF_id (m + 1) X y
  have hbr1 : IsNonzeroClarkeSphereKKTPoint 1 (ffNCF (leakyReLU 1) X y) W₀ ↔
      IsNonzeroSphereKKTPoint 1 (ffNCF (leakyReLU 1) X y) W₀ := by
    rw [isNonzeroClarkeSphereKKTPoint_iff, isNonzeroSphereKKTPoint_iff,
      isClarkeSphereKKTPoint_iff_isSphereKKTPoint
        (.of_forall fun u ↦ hcd_W.differentiable one_ne_zero u)
        (((InnerProductSpace.toDual ℝ (FFWeights dims)).symm.continuous.comp
          (hcd_W.continuous_fderiv one_ne_zero)).continuousAt)]
  have hbr2 : IsNonzeroClarkeSphereKKTPoint (1 / Real.sqrt (m + 2 : ℝ))
      (reducedNCF (leakyReLU 1) (m + 1) X y) b0 ↔
      IsNonzeroSphereKKTPoint (1 / Real.sqrt (m + 2 : ℝ))
        (reducedNCF (leakyReLU 1) (m + 1) X y) b0 := by
    rw [isNonzeroClarkeSphereKKTPoint_iff, isNonzeroSphereKKTPoint_iff,
      isClarkeSphereKKTPoint_iff_isSphereKKTPoint
        (.of_forall fun u ↦ hcd_b0.differentiable one_ne_zero u)
        (((InnerProductSpace.toDual ℝ (ES (dims 0))).symm.continuous.comp
          (hcd_b0.continuous_fderiv one_ne_zero)).continuousAt)]
  change IsNonzeroSphereKKTPoint 1 (ffNCF (leakyReLU 1) X y) W₀ ↔ _
  rw [← hbr1, thm_leaky_relu_kkt_eq_one_aux hOut rfl X y wBar hnorm_eq]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ hbr2

end Papers.arxiv_2403_08121
