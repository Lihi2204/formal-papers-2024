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

public import Papers.arxiv_2403_08121.LeakyReLUKKTBase

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Two-Layer Necessity Reduction for Rank-One Leaky ReLU KKT Points (Theorem 3)

Common variational helpers and the two-layer (`L = 2`, `m = 0`) necessity reduction showing that
for a non-zero rank-one Clarke KKT point of `ffNCF (leakyReLU α)`, the input row direction
satisfies the reduced NCF Clarke KKT subgradient inclusion even on sample kink hyperplanes,
supporting Theorem 3 of Akshay Kumar and Jarvis Haupt, *"Early Directional Convergence in Deep
Homogeneous Neural Networks for Small Initializations"*, `arXiv:2403.08121v3` (2025).

## Main declarations

- `two_layer_row_mem_clarkeGradSubdiff`

## Source correspondence

- Necessity direction of Theorem 3(i) for `L = 2` (`\label{L_layer_relu_ncf}`,
  `main.tex`, lines 285–301 and 1372–1435).

## Formalization Notes

None for the two-layer reduction lemma in this module.
-/

public section

open Filter Set
open scoped Topology NNReal Pointwise InnerProductSpace Matrix

namespace Papers.arxiv_2403_08121

private abbrev ES (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### 1. Shared Helpers for Clarke Row Restrictions and Layer-0 Subdifferentials -/

private noncomputable def dualSymm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] : (H →L[ℝ] ℝ) →ₗ[ℝ] H :=
  (InnerProductSpace.toDual ℝ H).symm.toLinearMap

@[simp]
private lemma innerSL_dualSymm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (ξ : H →L[ℝ] ℝ) :
    innerSL ℝ (dualSymm ξ) = ξ := by
  ext w; exact InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := H) (y := ξ) (x := w)

private lemma dualSymm_innerSL_gen {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (G : H) : dualSymm (innerSL ℝ G) = G :=
  ext_inner_right ℝ fun w ↦ by
    change innerSL ℝ (dualSymm (innerSL ℝ G)) w = ⟪G, w⟫_ℝ
    rw [innerSL_dualSymm]; rfl

private lemma mat_add {L : ℕ} {dims : Fin (L + 1) → ℕ} (W₁ W₂ : FFWeights dims) (l : Fin L) :
    (W₁ + W₂).mat l = W₁.mat l + W₂.mat l := by ext r c; simp

private lemma mat_smul {L : ℕ} {dims : Fin (L + 1) → ℕ} (t : ℝ) (W : FFWeights dims) (l : Fin L) :
    (t • W).mat l = t • W.mat l := by ext r c; simp

private lemma mat_neg {L : ℕ} {dims : Fin (L + 1) → ℕ} (W : FFWeights dims) (l : Fin L) :
    (-W).mat l = -W.mat l := by ext r c; simp

private lemma leakyReLU_of_nonneg {α x : ℝ} (hx : 0 ≤ x) :
    leakyReLU α x = max 1 α * x := by
  rw [leakyReLU_apply, mul_comm]; simpa [mul_comm] using (mul_max_of_nonneg (1 : ℝ) α hx).symm

private lemma leakyReLU_of_nonpos {α x : ℝ} (hx : x ≤ 0) :
    leakyReLU α x = min 1 α * x := by
  rw [leakyReLU_apply,
    show max x (α * x) = -min (-x * 1) (-x * α) by simp [min_neg_neg, mul_comm],
    ← mul_min_of_nonneg (1 : ℝ) α (neg_nonneg.mpr hx)]; ring

private lemma iterate_leakyReLU_zero (α : ℝ) (q : ℕ) : (leakyReLU α)^[q] 0 = 0 := by
  induction q with
  | zero => rfl
  | succ q ih => rw [Function.iterate_succ_apply', ih, leakyReLU_zero_right]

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

private lemma continuous_ffWeights_mat {L : ℕ} {dims : Fin (L + 1) → ℕ} (l : Fin L)
    (r : Fin (dims l.succ)) (c : Fin (dims l.castSucc)) :
    Continuous (fun W : FFWeights dims ↦ W.mat l r c) := by
  let cleW := PiLp.continuousLinearEquiv 2 ℝ
    (fun l' : Fin L ↦ EuclideanSpace ℝ (Fin (dims l'.succ) × Fin (dims l'.castSucc)))
  let cleM := PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin (dims l.succ) × Fin (dims l.castSucc) ↦ ℝ)
  let clm : FFWeights dims →L[ℝ] ℝ := (ContinuousLinearMap.proj (r, c)).comp
    (cleM.toContinuousLinearMap.comp
      ((ContinuousLinearMap.proj l).comp cleW.toContinuousLinearMap))
  exact (show (fun W : FFWeights dims ↦ W.mat l r c) = clm from
    funext fun W ↦ FFWeights.mat_apply W l r c) ▸ clm.continuous

private lemma clarkeGradSubdiff_leakyReLU_pos {α z : ℝ} (hz : 0 < z) :
    VariationalAnalysis.clarkeGradSubdiff (leakyReLU α) z = {max 1 α} := by
  have hdiff : ∀ᶠ y in 𝓝 z, HasFDerivAt (leakyReLU α) (innerSL ℝ (max 1 α)) y := by
    filter_upwards [Ioi_mem_nhds hz] with y hy
    have hev : leakyReLU α =ᶠ[𝓝 y] fun t ↦ max 1 α * t :=
      Eventually.mono (Ioi_mem_nhds hy) fun t ht ↦ leakyReLU_of_nonneg ht.le
    have hlin : HasFDerivAt (fun t : ℝ ↦ max 1 α * t) (innerSL ℝ (max 1 α)) y :=
      (((hasDerivAt_id y).const_mul (max 1 α)).hasFDerivAt).congr_fderiv
        (by ext; simp [mul_comm])
    exact hlin.congr_of_eventuallyEq hev
  exact HasFDerivAt.clarkeGradSubdiff_eq_singleton_of_continuousAt hdiff continuousAt_const

private lemma clarkeGradSubdiff_leakyReLU_neg {α z : ℝ} (hz : z < 0) :
    VariationalAnalysis.clarkeGradSubdiff (leakyReLU α) z = {min 1 α} := by
  have hdiff : ∀ᶠ y in 𝓝 z, HasFDerivAt (leakyReLU α) (innerSL ℝ (min 1 α)) y := by
    filter_upwards [Iio_mem_nhds hz] with y hy
    have hev : leakyReLU α =ᶠ[𝓝 y] fun t ↦ min 1 α * t :=
      Eventually.mono (Iio_mem_nhds hy) fun t ht ↦ leakyReLU_of_nonpos ht.le
    have hlin : HasFDerivAt (fun t : ℝ ↦ min 1 α * t) (innerSL ℝ (min 1 α)) y :=
      (((hasDerivAt_id y).const_mul (min 1 α)).hasFDerivAt).congr_fderiv
        (by ext; simp [mul_comm])
    exact hlin.congr_of_eventuallyEq hev
  exact HasFDerivAt.clarkeGradSubdiff_eq_singleton_of_continuousAt hdiff continuousAt_const

private noncomputable def rowExtractCLM {m : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    (r₀ : Fin (dims (0 : Fin (m + 1)).castSucc.succ)) :
    (FFWeights dims →L[ℝ] ℝ) →L[ℝ] ES (dims 0) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ξ ↦ WithLp.toLp 2 fun c : Fin (dims 0) ↦
        (dualSymm ξ).mat (0 : Fin (m + 1)).castSucc r₀ c
      map_add' := fun ξ₁ ξ₂ ↦ by
        ext c
        change ((dualSymm (ξ₁ + ξ₂)).mat (0 : Fin (m + 1)).castSucc) r₀ c = _
        rw [map_add, mat_add]; rfl
      map_smul' := fun r ξ ↦ by
        ext c
        change ((dualSymm (r • ξ)).mat (0 : Fin (m + 1)).castSucc) r₀ c = _
        rw [map_smul, mat_smul]; rfl }

private lemma rowExtractCLM_apply {m : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    (r₀ : Fin (dims (0 : Fin (m + 1)).castSucc.succ))
    (ξ : FFWeights dims →L[ℝ] ℝ) (c : Fin (dims 0)) :
    (rowExtractCLM r₀ ξ).ofLp c = (dualSymm ξ).mat (0 : Fin (m + 1)).castSucc r₀ c := rfl

private lemma rowExtractCLM_innerSL {m : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    (r₀ : Fin (dims (0 : Fin (m + 1)).castSucc.succ)) (G : FFWeights dims) :
    rowExtractCLM r₀ (innerSL ℝ G) =
      WithLp.toLp 2 fun c : Fin (dims 0) ↦ G.mat (0 : Fin (m + 1)).castSucc r₀ c := by
  ext c; rw [rowExtractCLM_apply, dualSymm_innerSL_gen]

private lemma rowExtractCLM_fderiv {m n : ℕ} (σ : ℝ → ℝ) {dims : Fin (m + 2 + 1) → ℕ}
    (X : Fin n → ES (dims 0)) (y : ES n) {W : FFWeights dims}
    (hW : DifferentiableAt ℝ (ffNCF σ X y) W)
    (r₀ : Fin (dims (0 : Fin (m + 1)).castSucc.succ)) :
    rowExtractCLM r₀ (fderiv ℝ (ffNCF σ X y) W) =
      WithLp.toLp 2 fun c : Fin (dims 0) ↦
        (gradient (ffNCF σ X y) W).mat (0 : Fin (m + 1)).castSucc r₀ c := by
  have hg : fderiv ℝ (ffNCF σ X y) W = innerSL ℝ (gradient (ffNCF σ X y) W) := by
    ext v
    have h1 := hasGradientAt_iff_hasFDerivAt.1 hW.hasGradientAt
    exact DFunLike.congr_fun h1.fderiv v
  rw [hg, rowExtractCLM_innerSL]

/-! ### 2. Two-Layer Necessity Reduction (`L = 2`) -/

/-- For a two-layer Leaky ReLU network (`m = 0`), if `rankOneWeights a b wBar` is a rank-one
Clarke KKT point with multiplier `lam` and `(a 0).ofLp r₀ > 0`, `wBar.ofLp r₀ ≠ 0`, then `b 0`
satisfies the reduced NCF Clarke KKT subgradient inclusion `-(lamStar • b 0) ∈ ∂ reducedNCF`. -/
theorem two_layer_row_mem_clarkeGradSubdiff {n : ℕ} {dims : Fin (0 + 2 + 1) → ℕ}
    (hOut : dims (Fin.last 2) = 1) (α : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin (dims 0)))
    (y : EuclideanSpace ℝ (Fin n))
    (a : ∀ l : Fin 1, EuclideanSpace ℝ (Fin (dims l.castSucc.succ)))
    (b : ∀ l : Fin 1, EuclideanSpace ℝ (Fin (dims l.castSucc.castSucc)))
    (wBar : EuclideanSpace ℝ (Fin (dims (Fin.last 0).castSucc.succ)))
    (r₀ : Fin (dims (0 : Fin 1).castSucc.succ)) (ha_pos : 0 < (a 0).ofLp r₀)
    (hw_ne : wBar.ofLp r₀ ≠ 0) (lam : ℝ)
    (hG : -(lam • rankOneWeights a b wBar) ∈
      VariationalAnalysis.clarkeGradSubdiff (ffNCF (leakyReLU α) X y) (rankOneWeights a b wBar)) :
    ∃ lamStar : ℝ, -(lamStar • b 0) ∈
      VariationalAnalysis.clarkeGradSubdiff (reducedNCF (leakyReLU α) 1 X y) (b 0) := by
  let W₀ : FFWeights dims := rankOneWeights a b wBar
  have hlipW : VariationalAnalysis.IsLocallyLipschitzAt (ffNCF (leakyReLU α) X y) W₀ :=
    VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1
      (locallyLipschitz_ffNCF (locallyLipschitz_leakyReLU α) X y) W₀
  have hcj : innerSL ℝ (-(lam • W₀)) ∈
      convexHull ℝ (VariationalAnalysis.bouligandJacobian (ffNCF (leakyReLU α) X y) W₀) := by
    rw [← VariationalAnalysis.clarkeJacobian_def,
      VariationalAnalysis.clarkeJacobian_eq_clarkeSubdiff hlipW]
    exact VariationalAnalysis.mem_clarkeGradSubdiff_iff.1 hG
  let r₀' : Fin (dims (0 : Fin 1).castSucc.succ) := r₀
  let idx0 : Fin (dims (Fin.last 2)) := ⟨0, by rw [hOut]; exact Nat.zero_lt_one⟩
  let u₀ : ES (dims 0) := (a 0).ofLp r₀ • b 0
  let lamStar : ℝ := lam * ((a 0).ofLp r₀ / wBar.ofLp r₀)
  have hu₀_eq : (WithLp.toLp 2 fun c : Fin (dims 0) ↦
      W₀.mat (0 : Fin 1).castSucc r₀' c) = u₀ := by
    ext c; change W₀.mat (0 : Fin 1).castSucc r₀' c = (a 0).ofLp r₀ * (b 0).ofLp c
    rw [show W₀ = rankOneWeights a b wBar from rfl, rankOneWeights_mat_castSucc, vecOuter_apply]
  have hw₀_eq : W₀.mat (Fin.last 1) idx0 r₀' = wBar.ofLp r₀ := by
    rw [show W₀ = rankOneWeights a b wBar from rfl, rankOneWeights_mat_last, Matrix.of_apply]
  have hlip_u0 : VariationalAnalysis.IsLocallyLipschitzAt
      (reducedNCF (leakyReLU α) 1 X y) u₀ :=
    VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1
      (locallyLipschitz_reducedNCF α 1 X y) u₀
  have hB : (fun M : FFWeights dims →L[ℝ] ℝ ↦
        (wBar.ofLp r₀)⁻¹ • rowExtractCLM r₀ M) ''
        VariationalAnalysis.bouligandJacobian (ffNCF (leakyReLU α) X y) W₀ ⊆
      VariationalAnalysis.clarkeGradSubdiff (reducedNCF (leakyReLU α) 1 X y) u₀ := by
    rintro _ ⟨M, ⟨Wk, hWk_lim, hWk_diff, hWk_fd⟩, rfl⟩
    let uk : ℕ → ES (dims 0) := fun k ↦
      WithLp.toLp 2 fun c : Fin (dims 0) ↦ (Wk k).mat (0 : Fin 1).castSucc r₀' c
    have huk_lim : Tendsto uk atTop (𝓝 u₀) := by
      rw [← hu₀_eq]
      have hcont : Continuous (fun W : FFWeights dims ↦
          WithLp.toLp 2 fun c : Fin (dims 0) ↦ W.mat (0 : Fin 1).castSucc r₀' c) :=
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (dims 0) ↦ ℝ)).symm.continuous.comp
          (continuous_pi fun c ↦ continuous_ffWeights_mat (0 : Fin 1).castSucc r₀' c)
      exact (hcont.tendsto W₀).comp hWk_lim
    have hwk_lim : Tendsto (fun k ↦ (Wk k).mat (Fin.last 1) idx0 r₀') atTop
        (𝓝 (wBar.ofLp r₀)) := by
      rw [← hw₀_eq]
      exact ((continuous_ffWeights_mat (Fin.last 1) idx0 r₀').tendsto W₀).comp hWk_lim
    have hev_ne : ∀ᶠ k in atTop, (Wk k).mat (Fin.last 1) idx0 r₀' ≠ 0 :=
      hwk_lim.eventually_ne hw_ne
    have hrow_mem (k : ℕ) (hk_ne : (Wk k).mat (Fin.last 1) idx0 r₀' ≠ 0) :
        ((Wk k).mat (Fin.last 1) idx0 r₀')⁻¹ •
          rowExtractCLM r₀ (fderiv ℝ (ffNCF (leakyReLU α) X y) (Wk k)) ∈
        VariationalAnalysis.clarkeGradSubdiff (reducedNCF (leakyReLU α) 1 X y) (uk k) := by
      let u_row : ES (dims 0) → FFWeights dims := fun z ↦
        FFWeights.ofMat fun s ↦ Matrix.of fun r c ↦
          if hsr : s = (0 : Fin 2) ∧ r.1 = r₀'.1 then
            z.ofLp (Fin.cast (congrArg (fun x : Fin 2 ↦ dims x.castSucc) hsr.1) c)
          else (Wk k).mat s r c
      have hu_eq_Wk : u_row (uk k) = Wk k := by
        refine FFWeights.ext_mat fun s ↦ ?_
        ext r c; rw [FFWeights.mat_ofMat, Matrix.of_apply]
        split_ifs with hsr
        · obtain ⟨rfl, hr⟩ := hsr
          have hreq : r = r₀' := Fin.ext hr
          subst hreq
          change (uk k).ofLp ⟨c.1, _⟩ = (Wk k).mat (0 : Fin 1).castSucc r c
          rfl
        · rfl
      have hdiff_u : DifferentiableAt ℝ (fun z ↦ ffNCF (leakyReLU α) X y (u_row z)) (uk k) := by
        have hu_cont : DifferentiableAt ℝ u_row (uk k) := by
          let embRow : ES (dims 0) →L[ℝ] FFWeights dims :=
            LinearMap.toContinuousLinearMap
              { toFun := fun z ↦ FFWeights.ofMat fun s ↦ Matrix.of fun r c ↦
                  if hsr : s = (0 : Fin 2) ∧ r.1 = r₀'.1 then
                    z.ofLp (Fin.cast (congrArg (fun x : Fin 2 ↦ dims x.castSucc) hsr.1) c)
                  else 0
                map_add' := fun z₁ z₂ ↦ FFWeights.ext_mat fun s ↦ by
                  ext r c
                  rw [mat_add, Matrix.add_apply, FFWeights.mat_ofMat, FFWeights.mat_ofMat,
                    FFWeights.mat_ofMat, Matrix.of_apply, Matrix.of_apply, Matrix.of_apply]
                  split_ifs <;> simp
                map_smul' := fun t z ↦ FFWeights.ext_mat fun s ↦ by
                  ext r c
                  rw [RingHom.id_apply, mat_smul, Matrix.smul_apply, FFWeights.mat_ofMat,
                    FFWeights.mat_ofMat, Matrix.of_apply, Matrix.of_apply, smul_eq_mul]
                  split_ifs <;> simp }
          let constRest : FFWeights dims := FFWeights.ofMat fun s ↦ Matrix.of fun r c ↦
            if s = (0 : Fin 2) ∧ r.1 = r₀'.1 then 0 else (Wk k).mat s r c
          have hdec : u_row = fun z ↦ embRow z + constRest := by
            funext z; refine FFWeights.ext_mat fun s ↦ ?_; ext r c
            rw [mat_add, Matrix.add_apply]
            dsimp only [u_row, embRow, constRest]
            simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
              FFWeights.mat_ofMat, Matrix.of_apply]
            split_ifs <;> simp
          rw [hdec]; exact embRow.differentiableAt.add (differentiableAt_const _)
        exact (hu_eq_Wk ▸ hWk_diff k).comp (uk k) hu_cont
      let C_rest : ℝ := ∑ i : Fin n, y.ofLp i * ∑ r ∈ Finset.univ.erase r₀',
        (Wk k).mat (Fin.last 1) idx0 r *
          leakyReLU α (∑ c : Fin (dims 0), (Wk k).mat 0 r c * (X i).ofLp c)
      have hsplit : (fun z : ES (dims 0) ↦ ffNCF (leakyReLU α) X y (u_row z)) =
          fun z ↦ (Wk k).mat (Fin.last 1) idx0 r₀' *
            reducedNCF (leakyReLU α) 1 X y z + C_rest := by
        funext z
        rw [ffNCF_apply, reducedNCF_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [ffNet_eq_dotProduct _ hOut]
        have hidx0 : (⟨0, by rw [hOut]; exact Nat.zero_lt_one⟩ :
            Fin (dims (Fin.last 2))) = idx0 := Fin.ext rfl
        rw [hidx0]
        let fTerm : Fin (dims (0 : Fin 1).castSucc.succ) → ℝ := fun r ↦
          (u_row z).mat (Fin.last 1) idx0 r *
            (ffHiddenAct (leakyReLU α) (u_row z) (X i) (Fin.last 1).castSucc).ofLp r
        have hdot : (∑ c : Fin (dims (Fin.last 1).castSucc),
              (u_row z).mat (Fin.last 1) idx0 c *
                (ffHiddenAct (leakyReLU α) (u_row z) (X i) (Fin.last 1).castSucc).ofLp c) =
            ∑ r : Fin (dims (0 : Fin 1).castSucc.succ), fTerm r := rfl
        rw [hdot, ← Finset.add_sum_erase Finset.univ fTerm (Finset.mem_univ r₀')]
        have hr₀_term : fTerm r₀' =
            (Wk k).mat (Fin.last 1) idx0 r₀' * (leakyReLU α)^[1] ⟪X i, z⟫_ℝ := by
          dsimp only [fTerm]
          have hm1 : (u_row z).mat (Fin.last 1) idx0 r₀' = (Wk k).mat (Fin.last 1) idx0 r₀' := by
            dsimp only [u_row]
            rw [FFWeights.mat_ofMat, Matrix.of_apply,
              dite_eq_right (fun h ↦ ((by decide : (Fin.last 1 : Fin 2) ≠ 0) h.1).elim)]
          have hact : (ffHiddenAct (leakyReLU α) (u_row z) (X i)
              (Fin.last 1).castSucc).ofLp r₀' = leakyReLU α ⟪X i, z⟫_ℝ := by
            change (ffHiddenAct (leakyReLU α) (u_row z) (X i) (0 : Fin 2).succ).ofLp r₀' = _
            rw [ffHiddenAct_succ, vecMap_ofLp]
            change leakyReLU α ((matVec ((u_row z).mat (0 : Fin 2))
                (ffHiddenAct (leakyReLU α) (u_row z) (X i) 0)).ofLp r₀') =
              leakyReLU α ⟪X i, z⟫_ℝ
            rw [ffHiddenAct_zero, matVec_ofLp, Matrix.mulVec, dotProduct,
              EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
            congr 1; refine Finset.sum_congr rfl fun c _ ↦ ?_
            have hrow_c : (u_row z).mat 0 r₀' c = z.ofLp c := by
              dsimp only [u_row]
              rw [FFWeights.mat_ofMat, Matrix.of_apply, dite_eq_left ⟨rfl, rfl⟩]; rfl
            rw [hrow_c, star_trivial, mul_comm]
          rw [hm1, hact, Function.iterate_one]
        have hrest_term : ∑ r ∈ Finset.univ.erase r₀', fTerm r =
            ∑ r ∈ Finset.univ.erase r₀', (Wk k).mat (Fin.last 1) idx0 r *
              leakyReLU α (∑ c : Fin (dims 0), (Wk k).mat 0 r c * (X i).ofLp c) := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          dsimp only [fTerm]
          have hm1 : (u_row z).mat (Fin.last 1) idx0 r = (Wk k).mat (Fin.last 1) idx0 r := by
            dsimp only [u_row]
            rw [FFWeights.mat_ofMat, Matrix.of_apply,
              dite_eq_right (fun h ↦ ((by decide : (Fin.last 1 : Fin 2) ≠ 0) h.1).elim)]
          have hact : (ffHiddenAct (leakyReLU α) (u_row z) (X i)
              (Fin.last 1).castSucc).ofLp r =
              leakyReLU α (∑ c : Fin (dims 0), (Wk k).mat 0 r c * (X i).ofLp c) := by
            change (ffHiddenAct (leakyReLU α) (u_row z) (X i) (0 : Fin 2).succ).ofLp r = _
            rw [ffHiddenAct_succ, vecMap_ofLp]
            change leakyReLU α ((matVec ((u_row z).mat (0 : Fin 2))
                (ffHiddenAct (leakyReLU α) (u_row z) (X i) 0)).ofLp r) = _
            rw [ffHiddenAct_zero, matVec_ofLp, Matrix.mulVec, dotProduct]
            congr 1
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            have hne : r.1 ≠ r₀'.1 := fun h ↦ Finset.ne_of_mem_erase hr (Fin.ext h)
            have hrow_c : (u_row z).mat 0 r c = (Wk k).mat 0 r c := by
              dsimp only [u_row]
              rw [FFWeights.mat_ofMat, Matrix.of_apply, dite_eq_right (fun h ↦ (hne h.2).elim)]
            rw [hrow_c]
          rw [hm1, hact]
        rw [hr₀_term, hrest_term]; ring
      have hgrad_eq : gradient (fun z : ES (dims 0) ↦ ffNCF (leakyReLU α) X y (u_row z)) (uk k) =
          rowExtractCLM r₀ (fderiv ℝ (ffNCF (leakyReLU α) X y) (Wk k)) := by
        rw [rowExtractCLM_fderiv (leakyReLU α) X y (hWk_diff k) r₀]
        ext c
        let ec : ES (dims 0) := EuclideanSpace.single c (1 : ℝ)
        have hlhs : ⟪gradient (fun z ↦ ffNCF (leakyReLU α) X y (u_row z)) (uk k), ec⟫_ℝ =
            (gradient (fun z ↦ ffNCF (leakyReLU α) X y (u_row z)) (uk k)).ofLp c := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
            Finset.sum_eq_single c (fun x _ hx ↦ by simp [ec, hx])
              (fun h ↦ (h (Finset.mem_univ _)).elim)]
          simp [ec]
        have hderiv_l : HasDerivAt
            (fun t : ℝ ↦ ffNCF (leakyReLU α) X y (u_row (uk k + t • ec)))
            ((gradient (fun z ↦ ffNCF (leakyReLU α) X y (u_row z)) (uk k)).ofLp c) 0 := by
          rw [← hlhs]
          have hline : HasDerivAt (fun t : ℝ ↦ uk k + t • ec) ec 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ec).const_add (uk k)
          have hfd : HasFDerivAt (fun z ↦ ffNCF (leakyReLU α) X y (u_row z))
              (innerSL ℝ (gradient (fun z ↦ ffNCF (leakyReLU α) X y (u_row z)) (uk k)))
              (uk k + (0 : ℝ) • ec) := by
            rw [zero_smul, add_zero]; exact hasGradientAt_iff_hasFDerivAt.1 hdiff_u.hasGradientAt
          have hcomp := hfd.comp_hasDerivAt 0 hline
          change HasDerivAt (fun t : ℝ ↦ ffNCF (leakyReLU α) X y (u_row (uk k + t • ec))) _ 0
            at hcomp
          simpa using hcomp
        have hderiv_r : HasDerivAt
            (fun t : ℝ ↦ ffNCF (leakyReLU α) X y (u_row (uk k + t • ec)))
            ((gradient (ffNCF (leakyReLU α) X y) (Wk k)).mat (0 : Fin 1).castSucc r₀' c) 0 := by
          let E0 : FFWeights dims := FFWeights.ofMat fun s ↦ Matrix.of fun r c₁ ↦
            if s = (0 : Fin 2) ∧ r.1 = r₀'.1 ∧ c₁.1 = c.1 then (1 : ℝ) else 0
          have hu_line (t : ℝ) : u_row (uk k + t • ec) = Wk k + t • E0 := by
            refine FFWeights.ext_mat fun s ↦ ?_
            ext r c₁
            rw [mat_add, mat_smul, Matrix.add_apply, Matrix.smul_apply]
            dsimp only [u_row, E0]
            rw [FFWeights.mat_ofMat, FFWeights.mat_ofMat, Matrix.of_apply, Matrix.of_apply,
              smul_eq_mul]
            by_cases hs : s = 0 ∧ r.1 = r₀'.1
            · obtain ⟨rfl, hr⟩ := hs; rw [show r = r₀' from Fin.ext hr]
              simp only [true_and, ↓reduceDIte, PiLp.add_apply, PiLp.smul_apply,
                smul_eq_mul, ec, PiLp.single_apply]
              by_cases hc : c₁ = c
              · subst hc; simp [uk]
              · have hne : c₁.1 ≠ c.1 := fun h ↦ hc (Fin.ext h)
                have hc''' : ¬((c₁ : Fin (dims 0)) = c) := fun h ↦ hne (congrArg Fin.val h)
                simp [uk, hc''', hne]
            · have hs' : ¬(s = 0 ∧ r.1 = r₀'.1 ∧ c₁.1 = c.1) := fun ⟨h1, h2, _⟩ ↦ hs ⟨h1, h2⟩
              simp [hs, hs']
          have hinner : ⟪gradient (ffNCF (leakyReLU α) X y) (Wk k), E0⟫_ℝ =
              (gradient (ffNCF (leakyReLU α) X y) (Wk k)).mat (0 : Fin 1).castSucc r₀' c := by
            rw [FFWeights.inner_eq, Finset.sum_eq_single (0 : Fin 1).castSucc
              (fun s _ hs ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
                rw [FFWeights.mat_ofMat, Matrix.of_apply]
                have hs0 : s ≠ 0 := by simpa using hs
                simp [hs0])
              (fun h ↦ (h (Finset.mem_univ _)).elim)]
            let rowTerm : Fin (dims (0 : Fin 1).castSucc.succ) → ℝ := fun r ↦
              ∑ c₁ : Fin (dims (0 : Fin 1).castSucc.castSucc),
                (gradient (ffNCF (leakyReLU α) X y) (Wk k)).mat (0 : Fin 1).castSucc r c₁ *
                  E0.mat (0 : Fin 1).castSucc r c₁
            change ∑ r, rowTerm r = _
            rw [Finset.sum_eq_single r₀'
              (fun r _ hr ↦ by
                dsimp only [rowTerm]; refine Finset.sum_eq_zero fun _ _ ↦ ?_
                rw [FFWeights.mat_ofMat, Matrix.of_apply]
                simp [show r.1 ≠ r₀'.1 from fun h ↦ hr (Fin.ext h)])
              (fun h ↦ (h (Finset.mem_univ _)).elim)]
            dsimp only [rowTerm]
            let colTerm : Fin (dims (0 : Fin 1).castSucc.castSucc) → ℝ := fun c₁ ↦
              (gradient (ffNCF (leakyReLU α) X y) (Wk k)).mat (0 : Fin 1).castSucc r₀' c₁ *
                E0.mat (0 : Fin 1).castSucc r₀' c₁
            have hcol_sum : (∑ c₁ : Fin (dims (0 : Fin 1).castSucc.castSucc),
                (gradient (ffNCF (leakyReLU α) X y) (Wk k)).mat (0 : Fin 1).castSucc r₀' c₁ *
                  E0.mat (0 : Fin 1).castSucc r₀' c₁) = ∑ c₁, colTerm c₁ := rfl
            have hcol_eq := Finset.sum_eq_single (f := colTerm) c
              (fun c₁ _ hc ↦ by
                dsimp only [colTerm]
                rw [FFWeights.mat_ofMat, Matrix.of_apply]
                simp [show c₁.1 ≠ c.1 from fun h ↦ hc (Fin.ext h)])
              (fun h ↦ (h (Finset.mem_univ _)).elim)
            rw [hcol_sum, hcol_eq]
            dsimp only [colTerm]; rw [FFWeights.mat_ofMat, Matrix.of_apply]; simp
          rw [show (fun t : ℝ ↦ ffNCF (leakyReLU α) X y (u_row (uk k + t • ec))) =
              fun t ↦ ffNCF (leakyReLU α) X y (Wk k + t • E0) from
            funext fun t ↦ by rw [hu_line t]]
          have hline : HasDerivAt (fun t : ℝ ↦ Wk k + t • E0) E0 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const E0).const_add (Wk k)
          have hfd : HasFDerivAt (ffNCF (leakyReLU α) X y)
              (innerSL ℝ (gradient (ffNCF (leakyReLU α) X y) (Wk k)))
              (Wk k + (0 : ℝ) • E0) := by
            rw [zero_smul, add_zero]
            exact hasGradientAt_iff_hasFDerivAt.1 (hWk_diff k).hasGradientAt
          have hcomp := hfd.comp_hasDerivAt 0 hline
          change HasDerivAt (fun t : ℝ ↦ ffNCF (leakyReLU α) X y (Wk k + t • E0)) _ 0 at hcomp
          simpa [hinner] using hcomp
        exact hderiv_l.unique hderiv_r
      have hdiff_red : DifferentiableAt ℝ (reducedNCF (leakyReLU α) 1 X y) (uk k) := by
        have heq : reducedNCF (leakyReLU α) 1 X y =
            fun z ↦ ((Wk k).mat (Fin.last 1) idx0 r₀')⁻¹ *
              (ffNCF (leakyReLU α) X y (u_row z) - C_rest) := by
          funext z
          have hz : ffNCF (leakyReLU α) X y (u_row z) =
              (Wk k).mat (Fin.last 1) idx0 r₀' * reducedNCF (leakyReLU α) 1 X y z + C_rest :=
            congrFun hsplit z
          rw [hz, add_sub_cancel_right, inv_mul_cancel_left₀ hk_ne]
        rw [heq]; exact (hdiff_u.sub (differentiableAt_const C_rest)).const_mul _
      have hgrad_red : ((Wk k).mat (Fin.last 1) idx0 r₀')⁻¹ •
            rowExtractCLM r₀ (fderiv ℝ (ffNCF (leakyReLU α) X y) (Wk k)) =
          gradient (reducedNCF (leakyReLU α) 1 X y) (uk k) := by
        rw [← hgrad_eq]
        have hcomp_grad : gradient (fun z ↦ ffNCF (leakyReLU α) X y (u_row z)) (uk k) =
            (Wk k).mat (Fin.last 1) idx0 r₀' •
              gradient (reducedNCF (leakyReLU α) 1 X y) (uk k) := by
          have h1 : HasFDerivAt
              (fun z ↦ (Wk k).mat (Fin.last 1) idx0 r₀' *
                reducedNCF (leakyReLU α) 1 X y z + C_rest)
              (innerSL ℝ ((Wk k).mat (Fin.last 1) idx0 r₀' •
                gradient (reducedNCF (leakyReLU α) 1 X y) (uk k))) (uk k) := by
            have h0 := (hasGradientAt_iff_hasFDerivAt.1 hdiff_red.hasGradientAt).const_mul
              ((Wk k).mat (Fin.last 1) idx0 r₀')
            refine (h0.add_const C_rest).congr_fderiv ?_
            ext v; change (Wk k).mat (Fin.last 1) idx0 r₀' *
              innerSL ℝ (gradient (reducedNCF (leakyReLU α) 1 X y) (uk k)) v =
              innerSL ℝ ((Wk k).mat (Fin.last 1) idx0 r₀' •
                gradient (reducedNCF (leakyReLU α) 1 X y) (uk k)) v
            rw [innerSL_apply_apply, innerSL_apply_apply, real_inner_smul_left]
          rw [← hsplit] at h1
          exact (hasGradientAt_iff_hasFDerivAt.2 h1).gradient
        rw [hcomp_grad, smul_smul, inv_mul_cancel₀ hk_ne, one_smul]
      rw [hgrad_red, VariationalAnalysis.mem_clarkeGradSubdiff_iff]
      have hfd_red : innerSL ℝ (gradient (reducedNCF (leakyReLU α) 1 X y) (uk k)) =
          fderiv ℝ (reducedNCF (leakyReLU α) 1 X y) (uk k) := by
        ext v
        have h1 := hasGradientAt_iff_hasFDerivAt.1 hdiff_red.hasGradientAt
        exact (DFunLike.congr_fun h1.fderiv v).symm
      rw [hfd_red]
      exact VariationalAnalysis.bouligandJacobian_subset_clarkeSubdiff _ _
        (VariationalAnalysis.fderiv_mem_bouligandJacobian hdiff_red)
    exact VariationalAnalysis.mem_clarkeGradSubdiff_of_tendsto hlip_u0 huk_lim
      ((hwk_lim.inv₀ hw_ne).smul ((rowExtractCLM r₀).continuous.tendsto M |>.comp hWk_fd))
      (hev_ne.mono fun k hk ↦ hrow_mem k hk)
  have himg : ((wBar.ofLp r₀)⁻¹ • rowExtractCLM r₀) (innerSL ℝ (-(lam • W₀))) ∈
      ((wBar.ofLp r₀)⁻¹ • rowExtractCLM r₀ :
        (FFWeights dims →L[ℝ] ℝ) →ₗ[ℝ] ES (dims 0)) ''
        convexHull ℝ (VariationalAnalysis.bouligandJacobian (ffNCF (leakyReLU α) X y) W₀) :=
    ⟨innerSL ℝ (-(lam • W₀)), hcj, rfl⟩
  rw [LinearMap.image_convexHull] at himg
  have hmem_u0 := convexHull_min hB (VariationalAnalysis.convex_clarkeGradSubdiff _ _) himg
  have hLHS : ((wBar.ofLp r₀)⁻¹ • rowExtractCLM r₀ :
        (FFWeights dims →L[ℝ] ℝ) →ₗ[ℝ] ES (dims 0)) (innerSL ℝ (-(lam • W₀))) =
      -(lamStar • b 0) := by
    change (wBar.ofLp r₀)⁻¹ • rowExtractCLM r₀ (innerSL ℝ (-(lam • W₀))) = -(lamStar • b 0)
    rw [rowExtractCLM_innerSL]
    ext c
    simp only [PiLp.smul_apply, smul_eq_mul, PiLp.neg_apply]
    change (wBar.ofLp r₀)⁻¹ * (-(lam • W₀)).mat (0 : Fin 1).castSucc r₀ c =
      -(lamStar * (b 0).ofLp c)
    have hmat_neg : (-(lam • W₀)).mat (0 : Fin 1).castSucc r₀ c =
        -(lam * W₀.mat (0 : Fin 1).castSucc r₀ c) := by
      rw [mat_neg, mat_smul, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hmat_neg, show W₀ = rankOneWeights a b wBar from rfl, rankOneWeights_mat_castSucc,
      vecOuter_apply]
    dsimp only [lamStar]; ring
  have hLHS' :
      ((wBar.ofLp r₀)⁻¹ • rowExtractCLM r₀) (innerSL ℝ (-(lam • W₀))) = -(lamStar • b 0) :=
    hLHS
  change ((wBar.ofLp r₀)⁻¹ • rowExtractCLM r₀) (innerSL ℝ (-(lam • W₀))) ∈ _ at hmem_u0
  rw [hLHS', show u₀ = (a 0).ofLp r₀ • b 0 from rfl,
    clarkeGradSubdiff_reducedNCF_smul_pos α 1 X y (b 0) ha_pos] at hmem_u0
  exact ⟨lamStar, hmem_u0⟩

end Papers.arxiv_2403_08121
