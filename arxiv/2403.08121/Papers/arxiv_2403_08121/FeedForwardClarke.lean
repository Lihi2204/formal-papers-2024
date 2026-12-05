module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshay Kumar, Jarvis Haupt, "Early
   Directional Convergence in Deep Homogeneous Neural Networks for Small Initializations",
   arXiv:2403.08121 (v1), https://arxiv.org/abs/2403.08121. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.ClarkeJacobian
public import Papers.arxiv_2403_08121.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Feed-Forward Regularity, Zero-Output KKT (Remark 1), and Clarke Chain Rule (Lemma 20)

Local Lipschitz and $C^k$ regularity of feed-forward activations and `ffNCF`, the zero-output
KKT remark for deep ReLU networks (Remark 1), and Clarke's generalized vector chain rule
(Lemma 20) for Akshay Kumar and Jarvis Haupt, *"Early Directional Convergence in Deep Homogeneous
Neural Networks for Small Initializations"*, `arXiv:2403.08121v1` (2025), verified under standard
Lean axioms.

## Main declarations

- Regularity: `locallyLipschitz_leakyReLU`, `locallyLipschitz_polyLeakyReLU`,
  `contDiff_polyLeakyReLU`, `locallyLipschitz_ffHiddenAct`, `locallyLipschitz_ffPreAct`,
  `locallyLipschitz_ffNet`, `locallyLipschitz_ffNCF`, `contDiff_ffHiddenAct`,
  `contDiff_ffPreAct`, `contDiff_ffNet`, `contDiff_ffNCF`.
- Clarke calculus utilities: `clarkeGradSubdiff_congr`,
  `clarkeGradSubdiff_eq_singleton_gradient`, `ffHiddenAct_congr_lt`.
- Zero-output KKT (Remark 1): `remark_zero_output_kkt_local`, `remark_zero_output_kkt`.
- Clarke chain rule (Lemma 20): `lemma_chain_rule_non_diff`.

## Source correspondence

- Zero-output KKT & Remark 1 (`main.tex`, lines 346–348):
  `remark_zero_output_kkt_local`, `remark_zero_output_kkt`.
- Clarke chain rule (`main.tex`, lines 1123–1126):
  `lemma_chain_rule_non_diff`.

## Formalization Notes

None for the results in this module.
-/

public section

open Filter Set
open scoped Topology NNReal Pointwise InnerProductSpace Matrix

namespace Papers.arxiv_2403_08121

/-! ### 1. Regularity of Activations and Feed-Forward Networks -/

private noncomputable def coordCLM {ι : Type*} (i : ι) :
    EuclideanSpace ℝ ι →L[ℝ] ℝ := EuclideanSpace.proj i

@[simp]
private lemma coordCLM_apply {ι : Type*} (i : ι) (v : EuclideanSpace ℝ ι) :
    coordCLM i v = v.ofLp i := rfl

private noncomputable def dualSymm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] : (H →L[ℝ] ℝ) →ₗ[ℝ] H :=
  (InnerProductSpace.toDual ℝ H).symm.toLinearMap

@[simp]
private lemma innerSL_dualSymm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (ξ : H →L[ℝ] ℝ) :
    innerSL ℝ (dualSymm ξ) = ξ := by
  ext w; exact InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := H) (y := ξ) (x := w)

@[simp]
private lemma dualSymm_innerSL {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (v : H) :
    dualSymm (innerSL ℝ v) = v := ext_inner_right ℝ fun w ↦ by
  change innerSL ℝ (dualSymm (innerSL ℝ v)) w = ⟪v, w⟫_ℝ; rw [innerSL_dualSymm]; rfl

private noncomputable def matEntryCLM {L : ℕ} {dims : Fin (L + 1) → ℕ}
    (l : Fin L) (r : Fin (dims l.succ)) (c : Fin (dims l.castSucc)) :
    FFWeights dims →L[ℝ] ℝ := (EuclideanSpace.proj (r, c)).comp (PiLp.proj 2 _ l)

private lemma matEntryCLM_eq_mat {L : ℕ} {dims : Fin (L + 1) → ℕ}
    (l : Fin L) (r : Fin (dims l.succ)) (c : Fin (dims l.castSucc)) :
    (matEntryCLM l r c : FFWeights dims → ℝ) = fun W ↦ W.mat l r c :=
  funext fun W ↦ (FFWeights.mat_apply W l r c).symm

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

private lemma locallyLipschitz_toLp {E ι : Type*} [SeminormedAddCommGroup E]
    [Fintype ι] {f : ι → E → ℝ} (hf : ∀ i : ι, LocallyLipschitz (f i)) :
    LocallyLipschitz (fun x ↦ (WithLp.toLp 2 fun i ↦ f i x : EuclideanSpace ℝ ι)) := by
  classical
  intro x; choose K U hU hlip using fun i : ι ↦ hf i x
  refine ⟨∑ i : ι, K i, ⋂ i : ι, U i, Filter.iInter_mem.2 hU, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]; intro y hy z hz
  rw [dist_eq_norm, show (WithLp.toLp 2 fun i ↦ f i y) - (WithLp.toLp 2 fun i ↦ f i z) =
    ∑ i : ι, (f i y - f i z) • EuclideanSpace.single i (1 : ℝ) by ext j; simp [Pi.single_apply]]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i : ι, ‖(f i y - f i z) • EuclideanSpace.single i (1 : ℝ)‖
      = ∑ i : ι, |f i y - f i z| := Finset.sum_congr rfl fun i _ ↦ by
          rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
    _ ≤ ∑ i : ι, (K i : ℝ) * dist y z := Finset.sum_le_sum fun i _ ↦ by
          simpa [Real.dist_eq] using (lipschitzOnWith_iff_dist_le_mul.1 (hlip i))
            y (mem_iInter.1 hy i) z (mem_iInter.1 hz i)
    _ = (↑(∑ i : ι, K i : ℝ≥0) : ℝ) * dist y z := by rw [NNReal.coe_sum, Finset.sum_mul]

private lemma locallyLipschitz_mul_real {E : Type*} [SeminormedAddCommGroup E]
    {f g : E → ℝ} (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) :
    LocallyLipschitz (fun x ↦ f x * g x) := by
  let fg : E → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ WithLp.toLp 2 fun i ↦ if i = 0 then f x else g x
  have hfg : LocallyLipschitz fg := locallyLipschitz_toLp fun i ↦ by split_ifs; exacts [hf, hg]
  rw [show (fun x ↦ f x * g x) =
      fun x ↦ coordCLM (0 : Fin 2) (fg x) * coordCLM (1 : Fin 2) (fg x)
    from funext fun x ↦ by simp [fg]]
  exact ((coordCLM 0).contDiff.mul (coordCLM 1).contDiff).locallyLipschitz.comp hfg

private lemma contDiff_toLp {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] {k : WithTop ℕ∞} {f : ι → E → ℝ} (hf : ∀ i : ι, ContDiff ℝ k (f i)) :
    ContDiff ℝ k (fun x ↦ (WithLp.toLp 2 fun i ↦ f i x : EuclideanSpace ℝ ι)) := by
  classical
  rw [show (fun x ↦ (WithLp.toLp 2 fun i ↦ f i x : EuclideanSpace ℝ ι)) =
      fun x ↦ ∑ i : ι, f i x • EuclideanSpace.single i (1 : ℝ) by
    funext x; ext j; simp [Pi.single_apply]]
  exact ContDiff.sum fun i _ ↦ (hf i).smul contDiff_const

/-- `leakyReLU α` is locally Lipschitz for every slope parameter `α ∈ ℝ`. -/
theorem locallyLipschitz_leakyReLU (α : ℝ) : LocallyLipschitz (leakyReLU α) := by
  refine LipschitzWith.locallyLipschitz (K := max 1 ‖α‖₊) ?_
  rw [lipschitzWith_iff_dist_le_mul]; intro x y
  simp only [leakyReLU_apply, Real.dist_eq, NNReal.coe_max, NNReal.coe_one, coe_nnNorm,
    Real.norm_eq_abs]
  calc |max x (α * x) - max y (α * y)|
      ≤ max |x - y| |α * x - α * y| := abs_max_sub_max_le_max x (α * x) y (α * y)
    _ = max 1 |α| * |x - y| := by
        rw [← mul_sub, abs_mul, max_mul_of_nonneg 1 |α| (abs_nonneg _), one_mul]

/-- `polyLeakyReLU α p` is locally Lipschitz for every `α ∈ ℝ` and `p ∈ ℕ`. -/
theorem locallyLipschitz_polyLeakyReLU (α : ℝ) (p : ℕ) :
    LocallyLipschitz (polyLeakyReLU α p) :=
  (show polyLeakyReLU α p = (fun y : ℝ ↦ y ^ p) ∘ leakyReLU α from
    funext fun _ ↦ by simp) ▸
    ((contDiff_id (𝕜 := ℝ)).pow p).locallyLipschitz.comp (locallyLipschitz_leakyReLU α)

private lemma polyLeakyReLU_hasDerivAt {α : ℝ} {p : ℕ} (hp : 2 ≤ p) (x : ℝ) :
    HasDerivAt (polyLeakyReLU α p)
      (if 0 ≤ x then (p : ℝ) * max 1 α ^ p * x ^ (p - 1)
        else (p : ℝ) * min 1 α ^ p * x ^ (p - 1)) x := by
  have hside (y : ℝ) : (0 ≤ y → polyLeakyReLU α p y = max 1 α ^ p * y ^ p) ∧
      (y ≤ 0 → polyLeakyReLU α p y = min 1 α ^ p * y ^ p) :=
    ⟨fun hy ↦ by
      rw [polyLeakyReLU_apply, ← mul_pow, mul_comm]; congr 1
      simpa [mul_comm] using (mul_max_of_nonneg (1 : ℝ) α hy).symm,
     fun hy ↦ by
      rw [polyLeakyReLU_apply, ← mul_pow]; congr 1
      rw [show max y (α * y) = -min (-y * 1) (-y * α) by simp [min_neg_neg, mul_comm],
        ← mul_min_of_nonneg (1 : ℝ) α (neg_nonneg.mpr hy)]; ring⟩
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · refine (((hasDerivAt_pow p x).const_mul _).congr_of_eventuallyEq
      (Eventually.mono (Iio_mem_nhds hx) fun y hy ↦ (hside y).2 hy.le)).congr_deriv ?_
    simp [not_le.2 hx]; ring
  · have hp1 : p - 1 ≠ 0 := by omega
    have hcont : Continuous fun t : ℝ ↦ (max 1 |α|) ^ p * |t| ^ (p - 1) :=
      continuous_const.mul (continuous_abs.pow (p - 1))
    rw [show (if 0 ≤ (0 : ℝ) then (p : ℝ) * max 1 α ^ p * (0 : ℝ) ^ (p - 1)
        else (p : ℝ) * min 1 α ^ p * (0 : ℝ) ^ (p - 1)) = 0 by simp [zero_pow hp1],
      hasDerivAt_iff_tendsto_slope_zero]
    refine squeeze_zero_norm (fun t ↦ ?_)
      (by simpa [zero_pow hp1] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds)
    have h0 : polyLeakyReLU α p 0 = 0 := by
      simp [polyLeakyReLU_apply, zero_pow (by omega : p ≠ 0)]
    simp only [zero_add, h0, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
    rcases eq_or_ne t 0 with rfl | ht
    · simp [zero_pow hp1]
    · have hmax : |max t (α * t)| ≤ max 1 |α| * |t| := by
        simpa [abs_mul, max_mul_of_nonneg 1 |α| (abs_nonneg t)] using
          abs_max_sub_max_le_max t (α * t) 0 (α * 0)
      calc |t|⁻¹ * |polyLeakyReLU α p t|
          = |t|⁻¹ * |max t (α * t)| ^ p := by simp [polyLeakyReLU_apply]
        _ ≤ |t|⁻¹ * (max 1 |α| * |t|) ^ p :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hmax p) (by positivity)
        _ = (max 1 |α|) ^ p * |t| ^ (p - 1) := by
            rw [mul_pow, show |t| ^ p = |t| * |t| ^ (p - 1) by
              conv_lhs => rw [show p = 1 + (p - 1) by omega, pow_add, pow_one]]
            have htn : |t| ≠ 0 := abs_ne_zero.mpr ht; field_simp
  · refine (((hasDerivAt_pow p x).const_mul _).congr_of_eventuallyEq
      (Eventually.mono (Ioi_mem_nhds hx) fun y hy ↦ (hside y).1 hy.le)).congr_deriv ?_
    simp [hx.le]; ring

/-- For `2 ≤ p`, `polyLeakyReLU α p` is continuously differentiable (`ContDiff ℝ 1`). -/
theorem contDiff_polyLeakyReLU {α : ℝ} {p : ℕ} (hp : 2 ≤ p) :
    ContDiff ℝ 1 (polyLeakyReLU α p) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (polyLeakyReLU_hasDerivAt hp x).differentiableAt, ?_⟩
  rw [show deriv (polyLeakyReLU α p) = fun x : ℝ ↦
      if 0 ≤ x then (p : ℝ) * max 1 α ^ p * x ^ (p - 1)
      else (p : ℝ) * min 1 α ^ p * x ^ (p - 1) from
    funext fun x ↦ (polyLeakyReLU_hasDerivAt hp x).deriv]
  refine Continuous.if_le (continuous_const.mul (continuous_id.pow _))
    (continuous_const.mul (continuous_id.pow _)) continuous_const continuous_id fun x hx ↦ ?_
  subst hx; simp [zero_pow (by omega : p - 1 ≠ 0)]

/-- Layerwise hidden activations `W ↦ ffHiddenAct σ W x l` are locally Lipschitz whenever `σ` is
locally Lipschitz. -/
theorem locallyLipschitz_ffHiddenAct {L : ℕ} {σ : ℝ → ℝ} (hσ : LocallyLipschitz σ)
    {dims : Fin (L + 1) → ℕ} (x : EuclideanSpace ℝ (Fin (dims 0))) :
    ∀ l : Fin (L + 1), LocallyLipschitz (fun W : FFWeights dims ↦ ffHiddenAct σ W x l) :=
  Fin.induction (by simp only [ffHiddenAct_zero]; exact (LipschitzWith.const x).locallyLipschitz)
    fun l ih ↦ by
      rw [show (fun W : FFWeights dims ↦ ffHiddenAct σ W x l.succ) = fun W ↦ WithLp.toLp 2
          fun r ↦ σ (∑ c, W.mat l r c * (ffHiddenAct σ W x l.castSucc).ofLp c) by
        ext W r; simp [Matrix.mulVec, dotProduct]]
      exact locallyLipschitz_toLp fun r ↦ hσ.comp (locallyLipschitz_sum_real Finset.univ fun c _ ↦
        locallyLipschitz_mul_real
          (matEntryCLM_eq_mat l r c ▸ (matEntryCLM l r c).lipschitzWith.locallyLipschitz)
          ((coordCLM c).lipschitzWith.locallyLipschitz.comp ih))

/-- Pre-activations `W ↦ ffPreAct σ W x l` are locally Lipschitz whenever `σ` is locally
Lipschitz. -/
theorem locallyLipschitz_ffPreAct {L : ℕ} {σ : ℝ → ℝ} (hσ : LocallyLipschitz σ)
    {dims : Fin (L + 1) → ℕ} (x : EuclideanSpace ℝ (Fin (dims 0))) :
    ∀ l : Fin L, LocallyLipschitz (fun W : FFWeights dims ↦ ffPreAct σ W x l) := fun l ↦ by
  rw [show (fun W : FFWeights dims ↦ ffPreAct σ W x l) = fun W ↦ WithLp.toLp 2
      fun r ↦ ∑ c, W.mat l r c * (ffHiddenAct σ W x l.castSucc).ofLp c by
    ext W r; simp [ffPreAct_def, Matrix.mulVec, dotProduct]]
  exact locallyLipschitz_toLp fun r ↦ locallyLipschitz_sum_real Finset.univ fun c _ ↦
    locallyLipschitz_mul_real
      (matEntryCLM_eq_mat l r c ▸ (matEntryCLM l r c).lipschitzWith.locallyLipschitz)
      ((coordCLM c).lipschitzWith.locallyLipschitz.comp
        (locallyLipschitz_ffHiddenAct hσ x l.castSucc))

/-- `W ↦ ffNet σ W x` is locally Lipschitz whenever `σ` is locally Lipschitz. -/
theorem locallyLipschitz_ffNet {L : ℕ} {σ : ℝ → ℝ} (hσ : LocallyLipschitz σ)
    {dims : Fin (L + 1) → ℕ} (x : EuclideanSpace ℝ (Fin (dims 0))) :
    LocallyLipschitz (fun W : FFWeights dims ↦ ffNet σ W x) := by
  cases L with
  | zero =>
      rw [show (fun W : FFWeights dims ↦ ffNet σ W x) = fun _ ↦ ffNet σ 0 x from
        funext fun W ↦ congrArg (fun W' ↦ ffNet σ W' x) (Subsingleton.elim W 0)]
      exact (LipschitzWith.const _).locallyLipschitz
  | succ m =>
      rw [show (fun W : FFWeights dims ↦ ffNet σ W x) =
          fun W ↦ ∑ r, (ffPreAct σ W x (Fin.last m)).ofLp r from
        funext fun W ↦ ffNet_succ σ W x]
      exact locallyLipschitz_sum_real Finset.univ fun r _ ↦
        (coordCLM r).lipschitzWith.locallyLipschitz.comp (locallyLipschitz_ffPreAct hσ x _)

/-- `ffNCF σ X y` is locally Lipschitz whenever `σ` is locally Lipschitz. -/
theorem locallyLipschitz_ffNCF {L n : ℕ} {σ : ℝ → ℝ} (hσ : LocallyLipschitz σ)
    {dims : Fin (L + 1) → ℕ} (X : Fin n → EuclideanSpace ℝ (Fin (dims 0)))
    (y : EuclideanSpace ℝ (Fin n)) : LocallyLipschitz (ffNCF σ X y) := by
  rw [ffNCF_def]
  exact locallyLipschitz_sum_real Finset.univ fun i _ ↦
    locallyLipschitz_mul_real (LipschitzWith.const _).locallyLipschitz
      (locallyLipschitz_ffNet hσ (X i))

/-- Layerwise hidden activations `W ↦ ffHiddenAct σ W x l` are `C^k` whenever `σ` is `C^k`. -/
theorem contDiff_ffHiddenAct {L : ℕ} {k : WithTop ℕ∞} {σ : ℝ → ℝ} (hσ : ContDiff ℝ k σ)
    {dims : Fin (L + 1) → ℕ} (x : EuclideanSpace ℝ (Fin (dims 0))) :
    ∀ l : Fin (L + 1), ContDiff ℝ k (fun W : FFWeights dims ↦ ffHiddenAct σ W x l) :=
  Fin.induction (by simp only [ffHiddenAct_zero]; exact contDiff_const) fun l ih ↦ by
    rw [show (fun W : FFWeights dims ↦ ffHiddenAct σ W x l.succ) = fun W ↦ WithLp.toLp 2
        fun r ↦ σ (∑ c, W.mat l r c * (ffHiddenAct σ W x l.castSucc).ofLp c) by
      ext W r; simp [Matrix.mulVec, dotProduct]]
    exact contDiff_toLp fun r ↦ hσ.comp (ContDiff.sum fun c _ ↦
      (matEntryCLM_eq_mat l r c ▸ (matEntryCLM l r c).contDiff).mul
        ((coordCLM c).contDiff.comp ih))

/-- Pre-activations `W ↦ ffPreAct σ W x l` are `C^k` whenever `σ` is `C^k`. -/
theorem contDiff_ffPreAct {L : ℕ} {k : WithTop ℕ∞} {σ : ℝ → ℝ} (hσ : ContDiff ℝ k σ)
    {dims : Fin (L + 1) → ℕ} (x : EuclideanSpace ℝ (Fin (dims 0))) (l : Fin L) :
    ContDiff ℝ k (fun W : FFWeights dims ↦ ffPreAct σ W x l) := by
  rw [show (fun W : FFWeights dims ↦ ffPreAct σ W x l) = fun W ↦ WithLp.toLp 2
      fun r ↦ ∑ c, W.mat l r c * (ffHiddenAct σ W x l.castSucc).ofLp c by
    ext W r; simp [ffPreAct_def, Matrix.mulVec, dotProduct]]
  exact contDiff_toLp fun r ↦ ContDiff.sum fun c _ ↦
    (matEntryCLM_eq_mat l r c ▸ (matEntryCLM l r c).contDiff).mul
      ((coordCLM c).contDiff.comp (contDiff_ffHiddenAct hσ x l.castSucc))

/-- `W ↦ ffNet σ W x` is `C^k` whenever `σ` is `C^k`. -/
theorem contDiff_ffNet {L : ℕ} {k : WithTop ℕ∞} {σ : ℝ → ℝ} (hσ : ContDiff ℝ k σ)
    {dims : Fin (L + 1) → ℕ} (x : EuclideanSpace ℝ (Fin (dims 0))) :
    ContDiff ℝ k (fun W : FFWeights dims ↦ ffNet σ W x) := by
  cases L with
  | zero =>
      rw [show (fun W : FFWeights dims ↦ ffNet σ W x) = fun _ ↦ ffNet σ 0 x from
        funext fun W ↦ congrArg (fun W' ↦ ffNet σ W' x) (Subsingleton.elim W 0)]
      exact contDiff_const
  | succ m =>
      rw [show (fun W : FFWeights dims ↦ ffNet σ W x) =
          fun W ↦ ∑ r, (ffPreAct σ W x (Fin.last m)).ofLp r from
        funext fun W ↦ ffNet_succ σ W x]
      exact ContDiff.sum fun r _ ↦ (coordCLM r).contDiff.comp (contDiff_ffPreAct hσ x _)

/-- `ffNCF σ X y` is `C^k` whenever `σ` is `C^k`. -/
theorem contDiff_ffNCF {L n : ℕ} {k : WithTop ℕ∞} {σ : ℝ → ℝ} (hσ : ContDiff ℝ k σ)
    {dims : Fin (L + 1) → ℕ} (X : Fin n → EuclideanSpace ℝ (Fin (dims 0)))
    (y : EuclideanSpace ℝ (Fin n)) : ContDiff ℝ k (ffNCF σ X y) := by
  rw [ffNCF_def]; exact ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_ffNet hσ (X i))

/-! ### 2. Clarke Calculus Utilities and Zero-Output KKT (Remark 1) -/

/-- Local equality of two functions implies equality of their Clarke gradient subdifferentials. -/
theorem clarkeGradSubdiff_congr {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f₁ f₂ : H → ℝ} {x : H} (h : f₁ =ᶠ[𝓝 x] f₂) :
    VariationalAnalysis.clarkeGradSubdiff f₁ x = VariationalAnalysis.clarkeGradSubdiff f₂ x := by
  have hd (v : H) : VariationalAnalysis.clarkeDirDeriv f₁ x v =
      VariationalAnalysis.clarkeDirDeriv f₂ x v := by
    rw [VariationalAnalysis.clarkeDirDeriv_def, VariationalAnalysis.clarkeDirDeriv_def]
    refine Filter.limsup_congr ?_
    have hcont : Continuous (fun p : H × ℝ ↦ p.1 + p.2 • v) :=
      continuous_fst.add (continuous_snd.smul continuous_const)
    have h0 : Tendsto (fun p : H × ℝ ↦ p.1 + p.2 • v) (𝓝 (x, (0 : ℝ))) (𝓝 x) := by
      simpa using hcont.tendsto (x, (0 : ℝ))
    have hadd : Tendsto (fun p : H × ℝ ↦ p.1 + p.2 • v) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 x) :=
      (by simpa [nhds_prod_eq] using h0 :
        Tendsto (fun p : H × ℝ ↦ p.1 + p.2 • v) (𝓝 x ×ˢ 𝓝 (0 : ℝ)) (𝓝 x)).comp
        (tendsto_fst.prodMk (tendsto_snd.mono_right nhdsWithin_le_nhds))
    filter_upwards [tendsto_fst.eventually h, hadd.eventually h] with p hp1 hp2
    rw [hp1, hp2]
  ext g; simp only [VariationalAnalysis.mem_clarkeGradSubdiff_iff_forall_inner_le, hd]

/-- On a `C^1` function on a complete inner-product space, the Clarke gradient subdifferential
reduces to `{gradient f x}`. -/
theorem clarkeGradSubdiff_eq_singleton_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} (hf : ContDiff ℝ 1 f) (x : E) :
    VariationalAnalysis.clarkeGradSubdiff f x = {gradient f x} :=
  HasFDerivAt.clarkeGradSubdiff_eq_singleton_of_continuousAt
    (.of_forall fun y ↦ (by ext; rfl : InnerProductSpace.toDual ℝ E (gradient f y) =
      innerSL ℝ (gradient f y)) ▸
      hasGradientAt_iff_hasFDerivAt.1 ((hf.differentiable one_ne_zero y).hasGradientAt))
    ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
      (hf.continuous_fderiv one_ne_zero)).continuousAt

/-- Hidden activations up to layer `r` depend only on weight matrices strictly below `r`. -/
theorem ffHiddenAct_congr_lt {L : ℕ} (σ : ℝ → ℝ) {dims : Fin (L + 1) → ℕ}
    (W W' : FFWeights dims) (x : EuclideanSpace ℝ (Fin (dims 0))) :
    ∀ r : Fin (L + 1), (∀ s : Fin L, s.1 < r.1 → W'.mat s = W.mat s) →
      ffHiddenAct σ W' x r = ffHiddenAct σ W x r := by
  refine Fin.induction (fun _ ↦ by simp) fun k ih hag ↦ ?_
  rw [ffHiddenAct_succ, ffHiddenAct_succ, hag k (by simp),
    ih fun s hs ↦ hag s (lt_trans hs (by simp))]

/-- **Remark 1 (local-zero version)**: any unit-norm weight `W` in a neighborhood of which
`ffNCF σ X y` vanishes is a zero Clarke KKT point (`main.tex`, lines 346–348). -/
theorem remark_zero_output_kkt_local {L n : ℕ} {σ : ℝ → ℝ} {dims : Fin (L + 1) → ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin (dims 0))} {y : EuclideanSpace ℝ (Fin n)}
    {W : FFWeights dims} (hW : ‖W‖ ^ 2 = 1) (hzero : ffNCF σ X y =ᶠ[𝓝 W] 0) :
    IsClarkeSphereKKTPoint 1 (ffNCF σ X y) W ∧ ffNCF σ X y W = 0 := by
  refine ⟨?_, hzero.self_of_nhds⟩
  rw [isClarkeSphereKKTPoint_iff]; refine ⟨hW, 0, ?_⟩
  rw [clarkeGradSubdiff_congr hzero, VariationalAnalysis.clarkeGradSubdiff_zero]; simp

private lemma ffNet_relu_eq_zero_of_interior_nonpos {m : ℕ} {dims : Fin (m + 3 + 1) → ℕ}
    (W : FFWeights dims) (x : EuclideanSpace ℝ (Fin (dims 0))) (idx : Fin (m + 1))
    (hnonpos : ∀ r c, W.mat idx.succ.castSucc r c ≤ 0) :
    ffNet (leakyReLU 0) W x = 0 := by
  have hact_nn (c) : 0 ≤ (ffHiddenAct (leakyReLU 0) W x idx.succ.castSucc.castSucc).ofLp c := by
    change 0 ≤ (ffHiddenAct (leakyReLU 0) W x idx.castSucc.castSucc.succ).ofLp c
    rw [ffHiddenAct_succ]; simp
  have hnext_zero : ffHiddenAct (leakyReLU 0) W x idx.succ.castSucc.succ = 0 := by
    rw [ffHiddenAct_succ]; ext r
    simp only [vecMap_ofLp, matVec_ofLp, Matrix.mulVec, dotProduct, leakyReLU_apply, zero_mul,
      WithLp.ofLp_zero, Pi.zero_apply, max_eq_right_iff]
    exact Finset.sum_nonpos fun c _ ↦ mul_nonpos_of_nonpos_of_nonneg (hnonpos r c) (hact_nn c)
  have hle : ∀ l : Fin (m + 4), idx.1 + 2 ≤ l.1 → ffHiddenAct (leakyReLU 0) W x l = 0 :=
    Fin.induction (fun h ↦ by simp at h) fun l ih hle ↦ by
      simp only [Fin.val_succ] at hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · have hidx : l.succ = idx.succ.castSucc.succ := Fin.ext (by simp [heq])
        have htr : ∀ l' : Fin (m + 4), l' = idx.succ.castSucc.succ →
            ffHiddenAct (leakyReLU 0) W x l' = 0 := by
          rintro _ rfl; exact hnext_zero
        exact htr l.succ hidx
      · rw [ffHiddenAct_succ, ih (Nat.le_of_lt_succ hlt)]; ext r; simp
  rw [ffNet_succ]
  simp [ffPreAct_def, hle (Fin.last (m + 2)).castSucc (by change idx.1 + 2 ≤ m + 2; omega)]

/-- **Remark 1 (`main.tex`, lines 346–348)**: in any $L = (m + 3)$-layer ReLU network ($L \ge 3$),
if any interior hidden weight matrix $\mathbf{W}_l$ ($2 \le l \le L - 1$, indexed by
`idx.succ.castSucc` for `idx : Fin (m + 1)`) has non-positive entries and `‖W‖ ^ 2 = 1`, then the
network output vanishes on all inputs and `W` is a zero Clarke KKT point of `ffNCF`. -/
theorem remark_zero_output_kkt {m n : ℕ} {dims : Fin (m + 3 + 1) → ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin (dims 0))) (y : EuclideanSpace ℝ (Fin n))
    {W : FFWeights dims} (hW : ‖W‖ ^ 2 = 1) (idx : Fin (m + 1))
    (hnonpos : ∀ r c, W.mat idx.succ.castSucc r c ≤ 0) :
    (∀ i : Fin n, ffNet (leakyReLU 0) W (X i) = 0) ∧
      ffNCF (leakyReLU 0) X y W = 0 ∧
      IsClarkeSphereKKTPoint 1 (ffNCF (leakyReLU 0) X y) W := by
  have hout : ∀ i : Fin n, ffNet (leakyReLU 0) W (X i) = 0 := fun i ↦
    ffNet_relu_eq_zero_of_interior_nonpos W (X i) idx hnonpos
  refine ⟨hout, by simp [hout], isClarkeSphereKKTPoint_iff.2 ⟨hW, 0, ?_⟩⟩
  simp only [zero_smul, neg_zero, VariationalAnalysis.mem_clarkeGradSubdiff_iff, map_zero]
  let l : Fin (m + 3) := idx.succ.castSucc
  let Eneg : FFWeights dims :=
    FFWeights.ofMat fun s ↦ Matrix.of fun _ _ ↦ if s = l then -1 else 0
  let Z : ℕ → FFWeights dims := fun k ↦ W + ((k : ℝ) + 1)⁻¹ • Eneg
  have hZ_ev (k : ℕ) : ffNCF (leakyReLU 0) X y =ᶠ[𝓝 (Z k)] 0 := by
    have hlt_k (r c) : (Z k).mat l r c < 0 := by
      have h1 : (Z k).mat l r c = W.mat l r c - ((k : ℝ) + 1)⁻¹ := by
        rw [FFWeights.mat_apply]
        change (W.ofLp l).ofLp (r, c) + ((k : ℝ) + 1)⁻¹ * (Eneg.ofLp l).ofLp (r, c) = _
        rw [← FFWeights.mat_apply W, ← FFWeights.mat_apply Eneg, FFWeights.mat_ofMat]
        simp [sub_eq_add_neg]
      have : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
      linarith [hnonpos r c]
    have hopen : IsOpen {W' : FFWeights dims | ∀ r c, W'.mat l r c < 0} := by
      rw [show {W' : FFWeights dims | ∀ r c, W'.mat l r c < 0} =
          ⋂ r, ⋂ c, (matEntryCLM l r c) ⁻¹' Iio (0 : ℝ) by ext; simp [matEntryCLM_eq_mat]]
      exact isOpen_iInter_of_finite fun r ↦ isOpen_iInter_of_finite fun c ↦
        isOpen_Iio.preimage (matEntryCLM l r c).continuous
    filter_upwards [hopen.mem_nhds hlt_k] with W' hW'
    simp [ffNet_relu_eq_zero_of_interior_nonpos W' _ idx fun r c ↦ (hW' r c).le]
  have hZ_lim : Tendsto Z atTop (𝓝 W) := by
    simpa [Z, one_div] using (tendsto_const_nhds (x := W)).add
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul (tendsto_const_nhds (x := Eneg)))
  refine VariationalAnalysis.bouligandJacobian_subset_clarkeSubdiff _ _ ⟨Z, hZ_lim, fun k ↦
    (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq (hZ_ev k),
    tendsto_const_nhds.congr fun k ↦ by
      rw [(hZ_ev k).fderiv_eq]; exact (fderiv_const_apply 0).symm⟩

/-! ### 3. Clarke's Generalized Vector Chain Rule (Lemma 20) -/

/-- **Lemma 20 (`\label{chain_rule_non_diff}`, `main.tex`, lines 1123–1126)**: Clarke's
generalized chain rule for $f(\mathbf{x}) = g(h_1(\mathbf{x}), \dots, h_n(\mathbf{x}))$ with
locally Lipschitz coordinate maps $h_i : \mathbb{R}^d \to \mathbb{R}$ and outer map
$g : \mathbb{R}^n \to \mathbb{R}$. -/
theorem lemma_chain_rule_non_diff {n d : ℕ}
    {h : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : ∀ i : Fin n, LocallyLipschitz (h i)) (hg : LocallyLipschitz g)
    (x : EuclideanSpace ℝ (Fin d)) :
    VariationalAnalysis.clarkeGradSubdiff (fun z ↦ g (WithLp.toLp 2 fun i ↦ h i z)) x ⊆
      convexHull ℝ
        {v : EuclideanSpace ℝ (Fin d) |
          ∃ α ∈ VariationalAnalysis.clarkeGradSubdiff g (WithLp.toLp 2 fun i ↦ h i x),
            ∃ ζ : Fin n → EuclideanSpace ℝ (Fin d),
              (∀ i : Fin n, ζ i ∈ VariationalAnalysis.clarkeGradSubdiff (h i) x) ∧
                v = ∑ i : Fin n, α.ofLp i • ζ i} := by
  let H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) :=
    fun z ↦ WithLp.toLp 2 fun i ↦ h i z
  obtain ⟨_, UH, hUH, hHlip⟩ := locallyLipschitz_toLp hh x
  have hcomp_sub := VariationalAnalysis.clarkeSubdiff_comp_subset hUH hHlip
    (VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hg (H x))
  have hrow (M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin n))
      (hM : M ∈ VariationalAnalysis.clarkeJacobian H x) (i : Fin n) :
      (coordCLM i).comp M ∈ VariationalAnalysis.clarkeSubdiff (h i) x := by
    let projCLM := ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin n)) ℝ (coordCLM i)
    have hB : projCLM.toLinearMap '' VariationalAnalysis.bouligandJacobian H x ⊆
        VariationalAnalysis.clarkeSubdiff (h i) x := by
      rintro _ ⟨M₀, ⟨u, hux, hud, huf⟩, rfl⟩
      refine VariationalAnalysis.bouligandJacobian_subset_clarkeSubdiff (h i) x
        ⟨u, hux, fun k ↦ (coordCLM i).differentiableAt.comp (u k) (hud k),
        ((projCLM.continuous.tendsto M₀).comp huf).congr fun k ↦
          (((coordCLM i).hasFDerivAt.comp (u k) (hud k).hasFDerivAt).fderiv).symm⟩
    have himg : projCLM.toLinearMap M ∈
        projCLM.toLinearMap '' VariationalAnalysis.clarkeJacobian H x := ⟨M, hM, rfl⟩
    rw [VariationalAnalysis.clarkeJacobian_def, projCLM.toLinearMap.image_convexHull] at himg
    exact convexHull_min hB (VariationalAnalysis.convex_clarkeSubdiff (h i) x) himg
  intro v hv
  have hv_img : dualSymm (innerSL ℝ v) ∈ dualSymm '' convexHull ℝ
      {ξ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ |
        ∃ μ ∈ VariationalAnalysis.clarkeSubdiff g (H x),
          ∃ M ∈ VariationalAnalysis.clarkeJacobian H x, ξ = μ.comp M} :=
    ⟨innerSL ℝ v, hcomp_sub hv, rfl⟩
  rw [dualSymm_innerSL, dualSymm.image_convexHull] at hv_img
  refine convexHull_mono ?_ hv_img
  rintro _ ⟨ξ, ⟨μ, hμ, M, hM, rfl⟩, rfl⟩
  let α : EuclideanSpace ℝ (Fin n) := dualSymm μ
  let ζ : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ dualSymm ((coordCLM i).comp M)
  refine ⟨α, ?_, ζ, fun i ↦ ?_, ext_inner_right ℝ fun w ↦ ?_⟩
  · rw [VariationalAnalysis.mem_clarkeGradSubdiff_iff]
    change innerSL ℝ (dualSymm μ) ∈ _; rwa [innerSL_dualSymm]
  · rw [VariationalAnalysis.mem_clarkeGradSubdiff_iff]
    change innerSL ℝ (dualSymm ((coordCLM i).comp M)) ∈ _
    rw [innerSL_dualSymm]; exact hrow M hM i
  · change innerSL ℝ (dualSymm (μ.comp M)) w = ⟪∑ i : Fin n, α.ofLp i • ζ i, w⟫_ℝ
    have hμM : μ (M w) = ⟪α, M w⟫_ℝ := by
      change μ (M w) = innerSL ℝ (dualSymm μ) (M w); rw [innerSL_dualSymm]
    rw [innerSL_dualSymm, ContinuousLinearMap.comp_apply, hμM,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hζw : ⟪ζ i, w⟫_ℝ = (M w).ofLp i := by
      change innerSL ℝ (dualSymm ((coordCLM i).comp M)) w = (M w).ofLp i
      rw [innerSL_dualSymm]; rfl
    rw [real_inner_smul_left, hζw]; simp [mul_comm]

end Papers.arxiv_2403_08121
