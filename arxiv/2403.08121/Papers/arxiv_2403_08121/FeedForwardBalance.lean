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

public import Papers.arxiv_2403_08121.FeedForwardClarke

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Top-Layer Clarke Subgradient and Layerwise Norm Balance (Lemmas 7 & 21b)

Top-layer Clarke subgradient formula and layerwise norm-balance identities (Lemmas 7 & 21b) for
non-zero KKT points of the feed-forward NCF in Akshay Kumar and Jarvis Haupt, *"Early Directional
Convergence in Deep Homogeneous Neural Networks for Small Initializations"*, `arXiv:2403.08121v1`
(2025), verified under standard Lean axioms.

## Main declarations

- `clarkeGrad_last_eq_sum`: top-layer matrix of any Clarke subgradient equals
  $\sum_{i=1}^n y_i (\phi_i^{L-1})^\top$.
- `lemma_balance_ncf_diag`: diagonal balance
  $\mathrm{diag}(\overline{\mathbf{W}}_l \overline{\mathbf{W}}_l^\top) = p \cdot
  \mathrm{diag}(\overline{\mathbf{W}}_{l+1}^\top \overline{\mathbf{W}}_{l+1})$ for
  $\sigma(x) = \max(x, \alpha x)^p$.
- `lemma_balance_ncf_linear`: full matrix balance for linear activations ($\sigma = \mathrm{id}$).
- `lemma_balance_ncf_rankOne`: rank-one vector alignment and layer-norm consequences.

## Source correspondence

- Layerwise norm-balance identities (`main.tex`, lines 443–455 and
  1166–1249): `clarkeGrad_last_eq_sum`,
  `lemma_balance_ncf_diag`, `lemma_balance_ncf_linear`, `lemma_balance_ncf_rankOne`.

## Formalization Notes

None for the results in this module.
-/

public section

open Filter Set
open scoped Topology NNReal Pointwise InnerProductSpace Matrix

namespace Papers.arxiv_2403_08121

private noncomputable def coordCLM {ι : Type*} (i : ι) :
    EuclideanSpace ℝ ι →L[ℝ] ℝ := EuclideanSpace.proj i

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

private lemma fin_rev_ind {m : ℕ} (P : Fin (m + 2) → Prop)
    (hlast : P (Fin.last (m + 1))) (hstep : ∀ l : Fin (m + 1), P l.succ → P l.castSucc) :
    ∀ l : Fin (m + 2), P l := fun l ↦ by
  have hrec : ∀ k : ℕ, ∀ l' : Fin (m + 2), m + 1 - l'.1 = k → P l' := fun k ↦ by
    induction k with
    | zero =>
        intro l' hk
        have hl' : l' = Fin.last (m + 1) := Fin.ext (by have := l'.2; simp; omega)
        rw [hl']; exact hlast
    | succ k ih =>
        intro l' hk; have hl' : l'.1 < m + 1 := by omega
        have heq : l' = (⟨l'.1, hl'⟩ : Fin (m + 1)).castSucc := Fin.ext rfl
        rw [heq]; exact hstep ⟨l'.1, hl'⟩ (ih ⟨l'.1 + 1, by omega⟩ (by simp; omega))
  exact hrec (m + 1 - l.1) l rfl

private lemma fin_sum_one_of {N : ℕ} (hN : N = 1) (f : Fin N → ℝ) :
    ∑ i, f i = f ⟨0, by omega⟩ := by subst hN; exact Fin.sum_univ_one f

/-! ### 1. Top-Layer Clarke Subgradient and Layerwise Norm Balance (Lemmas 7 & 21b) -/

private noncomputable def maskLayer {L : ℕ} {dims : Fin (L + 1) → ℕ} (l₀ : Fin L)
    (P : ℕ → ℕ → Prop) [DecidableRel P] (W : FFWeights dims) : FFWeights dims :=
  FFWeights.ofMat fun k ↦ Matrix.of fun r c ↦ if k = l₀ ∧ P r.1 c.1 then W.mat k r c else 0

private lemma maskLayer_mat_apply {L : ℕ} {dims : Fin (L + 1) → ℕ} (l₀ k : Fin L)
    (P : ℕ → ℕ → Prop) [DecidableRel P] (W : FFWeights dims)
    (r : Fin (dims k.succ)) (c : Fin (dims k.castSucc)) :
    (maskLayer l₀ P W).mat k r c = if k = l₀ ∧ P r.1 c.1 then W.mat k r c else 0 := by
  rw [maskLayer, FFWeights.mat_ofMat, Matrix.of_apply]

private lemma mat_add {L : ℕ} {dims : Fin (L + 1) → ℕ} (W₁ W₂ : FFWeights dims) (l : Fin L) :
    (W₁ + W₂).mat l = W₁.mat l + W₂.mat l := by ext r c; simp

private lemma mat_smul {L : ℕ} {dims : Fin (L + 1) → ℕ} (t : ℝ) (W : FFWeights dims) (l : Fin L) :
    (t • W).mat l = t • W.mat l := by ext r c; simp

private lemma maskLayerCLM_continuous {L : ℕ} {dims : Fin (L + 1) → ℕ} (l₀ : Fin L)
    (P : ℕ → ℕ → Prop) [DecidableRel P] :
    Continuous (maskLayer l₀ P : FFWeights dims → FFWeights dims) :=
  ({ toFun := maskLayer l₀ P
     map_add' := fun A B ↦ FFWeights.ext_mat fun s ↦ by
       ext r c
       rw [maskLayer_mat_apply, mat_add, Matrix.add_apply, mat_add, Matrix.add_apply,
         maskLayer_mat_apply, maskLayer_mat_apply]; split_ifs <;> simp
     map_smul' := fun t A ↦ FFWeights.ext_mat fun s ↦ by
       ext r c
       rw [maskLayer_mat_apply, mat_smul, Matrix.smul_apply, RingHom.id_apply, mat_smul,
         Matrix.smul_apply, maskLayer_mat_apply]; split_ifs <;> simp } :
    FFWeights dims →ₗ[ℝ] FFWeights dims).continuous_of_finiteDimensional

private lemma inner_maskLayer {L : ℕ} {dims : Fin (L + 1) → ℕ} (l₀ : Fin L)
    (P : ℕ → ℕ → Prop) [DecidableRel P] (W₁ W₂ : FFWeights dims) :
    ⟪W₁, maskLayer l₀ P W₂⟫_ℝ =
      ∑ r, ∑ c, if P r.1 c.1 then W₁.mat l₀ r c * W₂.mat l₀ r c else 0 := by
  rw [FFWeights.inner_eq, Finset.sum_eq_single l₀
    (fun k _ hk ↦ Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun c _ ↦ by
      rw [maskLayer_mat_apply]; simp [hk]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  rw [maskLayer_mat_apply]; by_cases hp : P r.1 c.1 <;> simp [hp]

private lemma ffNCF_scaleTop_last {m n : ℕ} (σ : ℝ → ℝ) {dims : Fin (m + 2 + 1) → ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin (dims 0))) (y : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (W : FFWeights dims) :
    ffNCF σ X y (W + (t - 1) • maskLayer (Fin.last (m + 1)) (fun _ _ ↦ True) W) =
      t * ffNCF σ X y W := by
  let E := maskLayer (Fin.last (m + 1)) (fun _ _ ↦ True) W
  simp only [ffNCF_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hact : ffHiddenAct σ (W + (t - 1) • E) (X i) (Fin.last (m + 1)).castSucc =
      ffHiddenAct σ W (X i) (Fin.last (m + 1)).castSucc :=
    ffHiddenAct_congr_lt σ W _ (X i) _ fun s hs ↦ by
      ext r c; rw [mat_add, mat_smul, Matrix.add_apply, Matrix.smul_apply, maskLayer_mat_apply]
      simp [Fin.ne_of_lt hs]
  rw [show ffNet σ (W + (t - 1) • E) (X i) = t * ffNet σ W (X i) by
    rw [ffNet_succ, ffNet_succ, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [ffPreAct_def, ffPreAct_def, hact]; simp only [matVec_ofLp, Matrix.mulVec, dotProduct,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [mat_add, mat_smul, Matrix.add_apply, Matrix.smul_apply, maskLayer_mat_apply]
    simp only [true_and, ↓reduceIte, smul_eq_mul]; ring]; ring

private lemma bouligand_eval_const {E A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f : E → ℝ} {W : E} (hf_lip : VariationalAnalysis.IsLocallyLipschitzAt f W)
    {G : E} (hG : G ∈ VariationalAnalysis.clarkeGradSubdiff f W)
    (L : (E →L[ℝ] ℝ) →ₗ[ℝ] A) (hL_cont : Continuous L) (target : E → A)
    (htarget_cont : Continuous target)
    (hdiff : ∀ u, DifferentiableAt ℝ f u → L (fderiv ℝ f u) = target u) :
    L (innerSL ℝ G) = target W := by
  have hG_cj : innerSL ℝ G ∈ VariationalAnalysis.clarkeJacobian f W := by
    rw [VariationalAnalysis.clarkeJacobian_eq_clarkeSubdiff hf_lip]; exact hG
  have hB : L '' VariationalAnalysis.bouligandJacobian f W ⊆ {target W} := by
    rintro _ ⟨ξ, ⟨u, hu_lim, hu_diff, huf⟩, rfl⟩
    exact tendsto_nhds_unique ((hL_cont.tendsto ξ).comp huf)
      (((htarget_cont.tendsto W).comp hu_lim).congr fun k ↦ (hdiff (u k) (hu_diff k)).symm)
  have himg : L (innerSL ℝ G) ∈ L '' convexHull ℝ (VariationalAnalysis.bouligandJacobian f W) :=
    ⟨innerSL ℝ G, hG_cj, rfl⟩
  rw [L.image_convexHull] at himg
  exact mem_singleton_iff.1 (convexHull_min hB (convex_singleton _) himg)

private lemma bouligand_eval_dir_const {m : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    {f : FFWeights dims → ℝ} {W : FFWeights dims}
    (hf_lip : VariationalAnalysis.IsLocallyLipschitzAt f W) {G : FFWeights dims}
    (hG : G ∈ VariationalAnalysis.clarkeGradSubdiff f W) (mkV : FFWeights dims → FFWeights dims)
    (hcontV : Continuous mkV) {target : FFWeights dims → ℝ} (ht_cont : Continuous target)
    (hdiff : ∀ u, DifferentiableAt ℝ f u → fderiv ℝ f u (mkV u) = target u) :
    ⟪G, mkV W⟫_ℝ = target W := by
  have hG_cj : innerSL ℝ G ∈ VariationalAnalysis.clarkeJacobian f W := by
    rw [VariationalAnalysis.clarkeJacobian_eq_clarkeSubdiff hf_lip]; exact hG
  let L : (FFWeights dims →L[ℝ] ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun ξ ↦ ξ (mkV W), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hB : L '' VariationalAnalysis.bouligandJacobian f W ⊆ {target W} := by
    rintro _ ⟨ξ, ⟨u, hu_lim, hu_diff, huf⟩, rfl⟩
    exact tendsto_nhds_unique ((isBoundedBilinearMap_apply.continuous.tendsto (ξ, mkV W)).comp
      (huf.prodMk_nhds ((hcontV.tendsto W).comp hu_lim)))
      (((ht_cont.tendsto W).comp hu_lim).congr fun k ↦ (hdiff (u k) (hu_diff k)).symm)
  have himg : L (innerSL ℝ G) ∈ L '' convexHull ℝ (VariationalAnalysis.bouligandJacobian f W) :=
    ⟨innerSL ℝ G, hG_cj, rfl⟩
  rw [L.image_convexHull] at himg
  exact mem_singleton_iff.1 (convexHull_min hB (convex_singleton _) himg)

private lemma hasDerivAt_dir_eq {m : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    {f : FFWeights dims → ℝ} {u : FFWeights dims} (hud : DifferentiableAt ℝ f u)
    {γ : ℝ → FFWeights dims} {t₀ : ℝ} (ht₀ : γ t₀ = u) {v : FFWeights dims}
    (hγ : HasDerivAt γ v t₀) {c : ℝ} (hconst : ∀ᶠ t in 𝓝 t₀, f (γ t) = c * t + (f u - c * t₀)) :
    fderiv ℝ f u v = c :=
  (HasFDerivAt.comp_hasDerivAt t₀ (ht₀ ▸ hud.hasFDerivAt) hγ).unique
    ((by simpa using ((hasDerivAt_id t₀).const_mul c).add_const (f u - c * t₀) :
      HasDerivAt (fun t ↦ c * t + (f u - c * t₀)) c t₀).congr_of_eventuallyEq hconst)

private lemma kkt_mul_ne_zero_of_scaleTop {m n : ℕ} {σ : ℝ → ℝ} (hσ : LocallyLipschitz σ)
    {dims : Fin (m + 2 + 1) → ℕ} (X : Fin n → EuclideanSpace ℝ (Fin (dims 0)))
    (y : EuclideanSpace ℝ (Fin n)) {W : FFWeights dims} {lam : ℝ}
    (hG : -(lam • W) ∈ VariationalAnalysis.clarkeGradSubdiff (ffNCF σ X y) W)
    (hf_ne : ffNCF σ X y W ≠ 0) : lam ≠ 0 := by
  let E : FFWeights dims → FFWeights dims := maskLayer (Fin.last (m + 1)) (fun _ _ ↦ True)
  have hE₀ := bouligand_eval_dir_const
    (VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1
      (locallyLipschitz_ffNCF hσ X y) W) hG E (maskLayerCLM_continuous _ _)
    (locallyLipschitz_ffNCF hσ X y).continuous fun u hu ↦
      hasDerivAt_dir_eq (γ := fun t : ℝ ↦ u + (t - 1) • E u) (t₀ := 1) hu (by simp)
        (by simpa using (((hasDerivAt_id (1 : ℝ)).sub_const 1).smul_const (E u)).const_add u)
        (.of_forall fun t ↦ by rw [ffNCF_scaleTop_last σ X y t u]; ring)
  intro h0; subst h0; simp only [zero_smul, neg_zero, inner_zero_left] at hE₀; exact hf_ne hE₀.symm

private noncomputable def scaleNode {m : ℕ} {dims : Fin (m + 2 + 1) → ℕ} (p : ℕ)
    (l : Fin (m + 1)) (jVal : ℕ) (t : ℝ) (W : FFWeights dims) : FFWeights dims :=
  W + (t - 1) • maskLayer l.castSucc (fun r _ ↦ r = jVal) W +
    ((t⁻¹) ^ p - 1) • maskLayer l.succ (fun _ c ↦ c = jVal) W

private lemma scaleNode_mat_apply {m : ℕ} {dims : Fin (m + 2 + 1) → ℕ} (p : ℕ)
    (l : Fin (m + 1)) (jVal : ℕ) (t : ℝ) (W : FFWeights dims) (s : Fin (m + 2))
    (r : Fin (dims s.succ)) (c : Fin (dims s.castSucc)) :
    (scaleNode p l jVal t W).mat s r c =
      (if s = l.castSucc ∧ r.1 = jVal then t
        else if s = l.succ ∧ c.1 = jVal then (t⁻¹) ^ p else 1) * W.mat s r c := by
  have hne : l.castSucc ≠ l.succ := fun h ↦ by have := congrArg Fin.val h; simp at this
  rw [scaleNode, mat_add, mat_add, mat_smul, mat_smul]
  simp only [Matrix.add_apply, Matrix.smul_apply, maskLayer_mat_apply, smul_eq_mul]
  split_ifs with h1 h2 <;> simp_all <;> ring

private lemma ffPreAct_scaleNode_ge {m : ℕ} (α : ℝ) (p : ℕ) {dims : Fin (m + 2 + 1) → ℕ}
    (l : Fin (m + 1)) (jVal : ℕ) {t : ℝ} (ht : 0 < t) (W : FFWeights dims)
    (x : EuclideanSpace ℝ (Fin (dims 0))) : ∀ k : Fin (m + 2), l.1 + 1 ≤ k.1 →
      ffPreAct (polyLeakyReLU α p) (scaleNode p l jVal t W) x k =
        ffPreAct (polyLeakyReLU α p) W x k := by
  have hle := ffHiddenAct_congr_lt (polyLeakyReLU α p) W (scaleNode p l jVal t W) x
    l.castSucc.castSucc fun k hlk ↦ by
      ext r c; rw [scaleNode_mat_apply]
      have h1 : k ≠ l.castSucc := fun h ↦ by
        have := congrArg Fin.val h; simp at hlk this; omega
      have h2 : k ≠ l.succ := fun h ↦ by
        have := congrArg Fin.val h; simp at hlk this; omega
      simp [h1, h2]
  refine Fin.induction (fun h0 ↦ by simp at h0) fun k ih hge ↦ ?_
  simp only [Fin.val_succ] at hge
  rcases eq_or_lt_of_le (Nat.le_of_succ_le_succ hge) with heq | hlt
  · rw [show k.succ = l.succ from Fin.ext (by simp [heq]), ffPreAct_def, ffPreAct_def]; ext r
    simp only [matVec_ofLp, Matrix.mulVec, dotProduct]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hne : l.succ ≠ l.castSucc := fun h ↦ by have := congrArg Fin.val h; simp at this
    rw [scaleNode_mat_apply]; simp only [hne, false_and, ↓reduceIte, true_and]
    have hact : (ffHiddenAct (polyLeakyReLU α p) (scaleNode p l jVal t W) x l.succ.castSucc).ofLp c
        = (if c.1 = jVal then t ^ p else 1) *
          (ffHiddenAct (polyLeakyReLU α p) W x l.succ.castSucc).ofLp c := by
      change (ffHiddenAct (polyLeakyReLU α p) (scaleNode p l jVal t W) x l.castSucc.succ).ofLp c =
        _ * (ffHiddenAct (polyLeakyReLU α p) W x l.castSucc.succ).ofLp c
      rw [ffHiddenAct_succ, ffHiddenAct_succ, hle]
      simp only [vecMap_ofLp, matVec_ofLp, Matrix.mulVec, dotProduct]
      let s₀ := ∑ c', W.mat l.castSucc c c' *
        (ffHiddenAct (polyLeakyReLU α p) W x l.castSucc.castSucc).ofLp c'
      let lam₀ : ℝ := if c.1 = jVal then t else 1
      have hlam₀ : 0 ≤ lam₀ := by dsimp [lam₀]; split_ifs <;> positivity
      have hrow : (∑ c', (scaleNode p l jVal t W).mat l.castSucc c c' *
          (ffHiddenAct (polyLeakyReLU α p) W x l.castSucc.castSucc).ofLp c') = lam₀ * s₀ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c' _ ↦ ?_
        rw [scaleNode_mat_apply]; simp only [true_and, hne.symm, false_and, ↓reduceIte]; ring
      change polyLeakyReLU α p _ = _
      rw [hrow, polyLeakyReLU_apply, polyLeakyReLU_apply,
        show α * (lam₀ * s₀) = lam₀ * (α * s₀) by ring,
        ← mul_max_of_nonneg s₀ (α * s₀) hlam₀, mul_pow]
      congr 1; dsimp [lam₀]; split_ifs <;> simp
    rw [hact]; by_cases hcj : c.1 = jVal
    · have hcancel : (t⁻¹) ^ p * t ^ p = 1 := by rw [← mul_pow, inv_mul_cancel₀ ht.ne', one_pow]
      simp only [hcj, ↓reduceIte]
      linear_combination W.mat l.succ r c *
        (ffHiddenAct (polyLeakyReLU α p) W x l.succ.castSucc).ofLp c * hcancel
    · simp only [hcj, ↓reduceIte, one_mul]
  · have heq_in : ffHiddenAct (polyLeakyReLU α p) (scaleNode p l jVal t W) x k.succ.castSucc =
        ffHiddenAct (polyLeakyReLU α p) W x k.succ.castSucc := by
      change ffHiddenAct (polyLeakyReLU α p) (scaleNode p l jVal t W) x k.castSucc.succ =
        ffHiddenAct (polyLeakyReLU α p) W x k.castSucc.succ
      rw [← vecMap_ffPreAct, ← vecMap_ffPreAct, ih (by simp only [Fin.val_castSucc]; exact hlt)]
    rw [ffPreAct_def, ffPreAct_def, heq_in]; congr 1; ext r c; rw [scaleNode_mat_apply]
    simp [show k.succ ≠ l.castSucc from fun h ↦ by
        have := congrArg Fin.val h; simp only [Fin.val_succ, Fin.val_castSucc] at hlt this; omega,
      show k.succ ≠ l.succ from fun h ↦ by
        have := congrArg Fin.val h; simp only [Fin.val_succ] at hlt this; omega]

/-- Top-layer matrix of any Clarke subgradient `G ∈ clarkeGradSubdiff (ffNCF σ X y) W` equals
$\sum_{i=1}^n y_i (\phi_i^{L-1})^\top$ whenever `σ` is locally Lipschitz and
`dims (Fin.last (m + 2)) = 1`. -/
theorem clarkeGrad_last_eq_sum {m n : ℕ} {σ : ℝ → ℝ} (hσ : LocallyLipschitz σ)
    {dims : Fin (m + 2 + 1) → ℕ} (hOut : dims (Fin.last (m + 2)) = 1)
    (X : Fin n → EuclideanSpace ℝ (Fin (dims 0))) (y : EuclideanSpace ℝ (Fin n))
    (W G : FFWeights dims) (hG : G ∈ VariationalAnalysis.clarkeGradSubdiff (ffNCF σ X y) W) :
    G.mat (Fin.last (m + 1)) = Matrix.of fun _ c ↦
      ∑ i : Fin n, y.ofLp i * (ffHiddenAct σ W (X i) (Fin.last m).castSucc.succ).ofLp c := by
  let f := ffNCF σ X y
  let target (W' : FFWeights dims) (c : Fin (dims (Fin.last (m + 1)).castSucc)) : ℝ :=
    ∑ i : Fin n, y.ofLp i * (ffHiddenAct σ W' (X i) (Fin.last m).castSucc.succ).ofLp c
  ext r c
  obtain rfl : r = ⟨0, by simp [hOut]⟩ := Fin.ext (Nat.lt_one_iff.1 (lt_of_lt_of_eq r.2 hOut))
  let L : (FFWeights dims →L[ℝ] ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun ξ ↦ (dualSymm ξ).mat (Fin.last (m + 1)) ⟨0, by simp [hOut]⟩ c
      map_add' := fun _ _ ↦ by simp [FFWeights.mat_apply]
      map_smul' := fun _ _ ↦ by simp [FFWeights.mat_apply] }
  have hL_cont : Continuous L :=
    (show (L : (FFWeights dims →L[ℝ] ℝ) → ℝ) =
        fun ξ ↦ matEntryCLM (Fin.last (m + 1)) ⟨0, by simp [hOut]⟩ c (dualSymm ξ) from
      funext fun ξ ↦ FFWeights.mat_apply _ _ _ _) ▸
      (matEntryCLM (Fin.last (m + 1)) ⟨0, by simp [hOut]⟩ c).continuous.comp
        (InnerProductSpace.toDual ℝ (FFWeights dims)).symm.continuous
  have ht_cont : Continuous (fun W' ↦ target W' c) := continuous_finsetSum Finset.univ fun i _ ↦
    continuous_const.mul ((coordCLM c).continuous.comp
      (locallyLipschitz_ffHiddenAct hσ (X i) _).continuous)
  have hdiff (u : FFWeights dims) (hu : DifferentiableAt ℝ f u) :
      L (fderiv ℝ f u) = target u c := by
    let E : FFWeights dims := FFWeights.ofMat fun s ↦ Matrix.of fun r' c' ↦
      if s = Fin.last (m + 1) ∧ r'.1 = 0 ∧ c'.1 = c.1 then (1 : ℝ) else 0
    have hdir := hasDerivAt_dir_eq (f := f) (γ := fun t : ℝ ↦ u + t • E) (t₀ := 0) hu (by simp)
      (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const E).const_add u) (c := target u c)
      (.of_forall fun t ↦ by
        have hstep (i : Fin n) : y.ofLp i * ffNet σ (u + t • E) (X i) =
            (y.ofLp i * (ffHiddenAct σ u (X i) (Fin.last m).castSucc.succ).ofLp c) * t +
              y.ofLp i * ffNet σ u (X i) := by
          have hact := ffHiddenAct_congr_lt σ u (u + t • E) (X i) (Fin.last (m + 1)).castSucc
            fun s hs ↦ by
              ext r' c'; rw [mat_add, mat_smul, Matrix.add_apply, Matrix.smul_apply,
                FFWeights.mat_ofMat, Matrix.of_apply]; simp [Fin.ne_of_lt hs]
          have hmat (c') : (u + t • E).mat (Fin.last (m + 1)) ⟨0, by simp [hOut]⟩ c' =
              u.mat (Fin.last (m + 1)) ⟨0, by simp [hOut]⟩ c' + if c' = c then t else 0 := by
            rw [mat_add, mat_smul, Matrix.add_apply, Matrix.smul_apply, FFWeights.mat_ofMat,
              Matrix.of_apply, smul_eq_mul]
            by_cases hc : c' = c
            · subst hc; simp
            · simp [hc, show c'.1 ≠ c.1 from fun h ↦ hc (Fin.ext h)]
          rw [ffNet_eq_dotProduct _ hOut, ffNet_eq_dotProduct _ hOut, hact]
          simp only [hmat, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte]
          change y.ofLp i * _ = y.ofLp i *
            (ffHiddenAct σ u (X i) (Fin.last (m + 1)).castSucc).ofLp c * t + _; ring
        change f (u + t • E) = target u c * t + (f u - target u c * 0)
        simp only [f, ffNCF_apply, target, sub_zero, mul_zero]
        simp_rw [hstep, Finset.sum_add_distrib, ← Finset.sum_mul])
    have hcoord : fderiv ℝ f u E = (dualSymm (fderiv ℝ f u)).mat (Fin.last (m + 1))
        ⟨0, by simp [hOut]⟩ c := by
      rw [← innerSL_dualSymm (fderiv ℝ f u), innerSL_apply_apply, FFWeights.inner_eq,
        Finset.sum_eq_single (Fin.last (m + 1)) (fun s _ hs ↦ Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ by rw [FFWeights.mat_ofMat, Matrix.of_apply]; simp [hs])
          (fun h ↦ (h (Finset.mem_univ _)).elim), fin_sum_one_of (by simpa using hOut),
        Finset.sum_eq_single c (fun c' _ hc ↦ by
          rw [FFWeights.mat_ofMat, Matrix.of_apply]
          simp [show c'.1 ≠ c.1 from fun h ↦ hc (Fin.ext h)])
          (fun h ↦ (h (Finset.mem_univ _)).elim)]
      rw [FFWeights.mat_ofMat, Matrix.of_apply]; simp
    exact hcoord.symm.trans hdir
  have hres := bouligand_eval_const
    (VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1
      (locallyLipschitz_ffNCF hσ X y) W) hG L hL_cont (fun W' ↦ target W' c) ht_cont hdiff
  change (dualSymm (innerSL ℝ G)).mat (Fin.last (m + 1)) ⟨0, by simp [hOut]⟩ c = target W c at hres
  rw [dualSymm_innerSL G] at hres; simpa [target] using hres

/-- **Lemma 7 / 21b (`\label{bd_kkt}` / `\label{nonlinear_kkt}`)**: for
$\sigma(x) = \max(\alpha x, x)^p$ ($p \in \mathbb{N}$), every non-zero Clarke KKT point of
`ffNCF σ X y` satisfies
$\mathrm{diag}(\overline{\mathbf{W}}_l \overline{\mathbf{W}}_l^\top) = p \cdot
\mathrm{diag}(\overline{\mathbf{W}}_{l+1}^\top \overline{\mathbf{W}}_{l+1})$
for all $l \in [L - 1]$. -/
theorem lemma_balance_ncf_diag {m n : ℕ} (α : ℝ) (p : ℕ) {dims : Fin (m + 2 + 1) → ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin (dims 0))) (y : EuclideanSpace ℝ (Fin n))
    {W : FFWeights dims}
    (hKKT : IsNonzeroClarkeSphereKKTPoint 1 (ffNCF (polyLeakyReLU α p) X y) W)
    (l : Fin (m + 1)) (j₁ : Fin (dims l.castSucc.succ)) (j₂ : Fin (dims l.succ.castSucc))
    (hj : j₁.1 = j₂.1) :
    ((W.mat l.castSucc) * (W.mat l.castSucc)ᵀ) j₁ j₁ =
      (p : ℝ) * (((W.mat l.succ)ᵀ * (W.mat l.succ)) j₂ j₂) := by
  let f := ffNCF (polyLeakyReLU α p) X y
  rcases (isNonzeroClarkeSphereKKTPoint_iff.1 hKKT) with ⟨hKKT0, hf_ne⟩
  rcases (isClarkeSphereKKTPoint_iff.1 hKKT0) with ⟨_, lam, hG_mem⟩
  have hlam_ne := kkt_mul_ne_zero_of_scaleTop (locallyLipschitz_polyLeakyReLU α p) X y hG_mem hf_ne
  let mkR := maskLayer (dims := dims) l.castSucc (fun r _ ↦ r = j₁.1)
  let mkC := maskLayer (dims := dims) l.succ (fun _ c ↦ c = j₁.1)
  let mkV (W' : FFWeights dims) : FFWeights dims := mkR W' - (p : ℝ) • mkC W'
  have hbal : ∀ u : FFWeights dims, DifferentiableAt ℝ f u → fderiv ℝ f u (mkV u) = 0 :=
    fun u hu ↦ by
    have hγ1 : HasDerivAt (fun t : ℝ ↦ scaleNode p l j₁.1 t u) (mkV u) 1 := by
      have hd1 : HasDerivAt (fun t : ℝ ↦ u + (t - 1) • mkR u) (mkR u) 1 := by
        simpa using (((hasDerivAt_id (1 : ℝ)).sub_const 1).smul_const (mkR u)).const_add u
      have hd2 : HasDerivAt (fun t : ℝ ↦ ((t⁻¹) ^ p - 1) • mkC u) (-(p : ℝ) • mkC u) 1 := by
        simpa using ((((hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)).pow p).sub_const 1).smul_const
          (mkC u))
      exact (hd1.add hd2).congr_deriv (by simp [mkV, sub_eq_add_neg])
    have h0 : scaleNode p l j₁.1 1 u = u := by
      ext s r c; rw [scaleNode_mat_apply]; split_ifs <;> simp
    have hconst : (fun t : ℝ ↦ f (scaleNode p l j₁.1 t u)) =ᶠ[𝓝 1] fun _ ↦ f u := by
      filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
      simp only [f, ffNCF_apply]; refine Finset.sum_congr rfl fun i _ ↦ congrArg (y.ofLp i * ·) ?_
      rw [ffNet_succ, ffNet_succ, ffPreAct_scaleNode_ge α p l j₁.1 ht u (X i) _ (by simp; omega)]
    exact (HasFDerivAt.comp_hasDerivAt 1 (h0.symm ▸ hu.hasFDerivAt) hγ1).unique
      ((hasDerivAt_const 1 (f u)).congr_of_eventuallyEq hconst)
  have hev0 := bouligand_eval_dir_const
    (VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1
      (locallyLipschitz_ffNCF (locallyLipschitz_polyLeakyReLU α p) X y) W) hG_mem mkV
    ((maskLayerCLM_continuous _ _).sub ((maskLayerCLM_continuous _ _).const_smul (p : ℝ)))
    continuous_const hbal
  rw [inner_neg_left, real_inner_smul_left, neg_eq_zero, mul_eq_zero] at hev0
  have hWV : ⟪W, mkV W⟫_ℝ = 0 := hev0.resolve_left hlam_ne
  rw [show mkV W = mkR W - (p : ℝ) • mkC W from rfl, inner_sub_right, real_inner_smul_right,
    sub_eq_zero, inner_maskLayer, inner_maskLayer, Finset.sum_eq_single j₁
      (fun r _ hr ↦ by simp [show r.1 ≠ j₁.1 from fun h ↦ hr (Fin.ext h)])
      (fun h ↦ (h (Finset.mem_univ _)).elim)] at hWV
  simp only [↓reduceIte] at hWV
  rw [Matrix.mul_apply, Matrix.mul_apply]; simp only [Matrix.transpose_apply]
  rw [hWV]; congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_eq_single j₂
    (fun c _ hc ↦ by simp [show c.1 ≠ j₁.1 from fun h ↦ hc (Fin.ext (h.trans hj))])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  simp [← hj]

private noncomputable def linearSwapDir {m : ℕ} {dims : Fin (m + 2 + 1) → ℕ} (W : FFWeights dims)
    (l : Fin (m + 1)) (j₁ j₂ : Fin (dims l.castSucc.succ))
    (j₁' j₂' : Fin (dims l.succ.castSucc)) : FFWeights dims :=
  FFWeights.ofMat fun s ↦
    if hs1 : s = l.castSucc then
      Matrix.of fun r c ↦ if r.1 = j₁.1 then W.mat l.castSucc j₂ ⟨c.1, hs1 ▸ c.2⟩ else 0
    else if hs2 : s = l.succ then
      Matrix.of fun r c ↦ -(if c.1 = j₂'.1 then W.mat l.succ ⟨r.1, hs2 ▸ r.2⟩ j₁' else 0)
    else 0

private lemma hasDerivAt_ffPreAct_linearSwap_coord {m : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    (W : FFWeights dims) (l : Fin (m + 1)) (j₁ j₂ : Fin (dims l.castSucc.succ))
    (j₁' j₂' : Fin (dims l.succ.castSucc)) (hj₁ : j₁.1 = j₁'.1) (hj₂ : j₂.1 = j₂'.1)
    (x : EuclideanSpace ℝ (Fin (dims 0))) : ∀ k : Fin (m + 2), l.1 + 1 ≤ k.1 →
      ∀ r : Fin (dims k.succ), HasDerivAt
        (fun t : ℝ ↦ (ffPreAct id (W + t • linearSwapDir W l j₁ j₂ j₁' j₂') x k).ofLp r)
        0 0 := by
  let V := linearSwapDir W l j₁ j₂ j₁' j₂'; let curve (t : ℝ) := W + t • V
  have hne : l.castSucc ≠ l.succ := fun h ↦ by have := congrArg Fin.val h; simp at this
  have hVc (r c) : V.mat l.castSucc r c = if r = j₁ then W.mat l.castSucc j₂ c else 0 := by
    dsimp [V, linearSwapDir]
    rw [FFWeights.mat_ofMat, dite_eq_left_of_eq_true (eq_true rfl), Matrix.of_apply]
    simp [Fin.ext_iff]
  have hVs (r c) : V.mat l.succ r c = -(if c = j₂' then W.mat l.succ r j₁' else 0) := by
    dsimp [V, linearSwapDir]
    rw [FFWeights.mat_ofMat, dite_eq_right_of_eq_false (eq_false hne.symm),
      dite_eq_left_of_eq_true (eq_true rfl), Matrix.of_apply]; simp [Fin.ext_iff]
  have hco (t s) (hs1 : s ≠ l.castSucc) (hs2 : s ≠ l.succ) : (curve t).mat s = W.mat s := by
    ext r c; rw [mat_add, mat_smul, Matrix.add_apply, Matrix.smul_apply]
    dsimp [V, linearSwapDir]
    rw [FFWeights.mat_ofMat, dite_eq_right_of_eq_false (eq_false hs1),
      dite_eq_right_of_eq_false (eq_false hs2)]; simp
  have hcc (t r c) : (curve t).mat l.castSucc r c =
      W.mat l.castSucc r c + t * (if r = j₁ then W.mat l.castSucc j₂ c else 0) := by
    dsimp [curve]; rw [mat_add, mat_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hVc]
  have hcs (t r c) : (curve t).mat l.succ r c =
      W.mat l.succ r c - t * (if c = j₂' then W.mat l.succ r j₁' else 0) := by
    dsimp [curve]
    rw [mat_add, mat_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hVs, mul_neg,
      sub_eq_add_neg]
  have hact_eq (t : ℝ) (c : Fin (dims l.succ.castSucc)) :
      (ffHiddenAct id (curve t) x l.succ.castSucc).ofLp c =
        (ffHiddenAct id W x l.succ.castSucc).ofLp c +
          t * (if c = j₁' then (ffHiddenAct id W x l.castSucc.succ).ofLp j₂ else 0) := by
    have hle := ffHiddenAct_congr_lt id W (curve t) x l.castSucc.castSucc fun s hs ↦
      hco t s (Fin.ne_of_lt hs) fun h ↦ by
        have := congrArg Fin.val h; simp only [Fin.val_succ, Fin.val_castSucc] at hs this; omega
    let c0 : Fin (dims l.castSucc.succ) := c
    change (ffHiddenAct id (curve t) x l.castSucc.succ).ofLp c0 =
      (ffHiddenAct id W x l.castSucc.succ).ofLp c0 + _
    rw [ffHiddenAct_succ, ffHiddenAct_succ, hle]
    simp only [vecMap_ofLp, id_eq, matVec_ofLp, Matrix.mulVec, dotProduct]
    change (∑ x_1, (curve t).mat l.castSucc c0 x_1 *
        (ffHiddenAct id W x l.castSucc.castSucc).ofLp x_1) =
      (∑ x_1, W.mat l.castSucc c0 x_1 * (ffHiddenAct id W x l.castSucc.castSucc).ofLp x_1) + _
    simp_rw [hcc, add_mul, Finset.sum_add_distrib]; congr 1
    by_cases hc : c = j₁'
    · have hc0 : c0 = j₁ := Fin.ext (by simp [c0, hj₁, hc])
      simp only [hc, hc0, ↓reduceIte, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    · have hc0 : c0 ≠ j₁ := fun h ↦ hc (Fin.ext (by rw [← hj₁]; exact congrArg Fin.val h))
      simp [hc, hc0]
  have hbase (r : Fin (dims l.succ.succ)) :
      HasDerivAt (fun t : ℝ ↦ (ffPreAct id (curve t) x l.succ).ofLp r) 0 0 := by
    let h1 : ℝ := (ffHiddenAct id W x l.castSucc.succ).ofLp j₂
    have hj2_eq : (ffHiddenAct id W x l.succ.castSucc).ofLp j₂' = h1 := by
      change (ffHiddenAct id W x l.castSucc.succ).ofLp j₂' = _
      rw [show j₂' = (j₂ : Fin (dims l.castSucc.succ)) from Fin.ext hj₂.symm]
    have hfn (t : ℝ) : (ffPreAct id (curve t) x l.succ).ofLp r =
        (ffPreAct id W x l.succ).ofLp r -
          (if j₁' = j₂' then t ^ 2 * (W.mat l.succ r j₁' * h1) else 0) := by
      rw [ffPreAct_def, ffPreAct_def]; simp only [matVec_ofLp, Matrix.mulVec, dotProduct]
      change (∑ c, (curve t).mat l.succ r c *
          (ffHiddenAct id (curve t) x l.succ.castSucc).ofLp c) =
        (∑ c, W.mat l.succ r c * (ffHiddenAct id W x l.succ.castSucc).ofLp c) - _
      simp_rw [hcs, hact_eq]
      simp only [sub_mul, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_ite,
        mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hj2_eq]; by_cases h12 : j₁' = j₂' <;> simp [h12, h1] <;> ring
    simp_rw [hfn]; by_cases h12 : j₁' = j₂'
    · simp only [h12, ↓reduceIte]
      exact ((hasDerivAt_const 0 _).sub ((hasDerivAt_pow 2 0).mul_const _)).congr_deriv (by simp)
    · simp only [h12, ↓reduceIte, sub_zero]; exact hasDerivAt_const 0 _
  have hstep (d : ℕ) : ∀ k' : Fin (m + 2), l.1 + 1 + d = k'.1 → ∀ r : Fin (dims k'.succ),
      HasDerivAt (fun t : ℝ ↦ (ffPreAct id (curve t) x k').ofLp r) 0 0 := by
    induction d with
    | zero => intro k' hk r; obtain rfl : k' = l.succ := Fin.ext (by simp [← hk]); exact hbase r
    | succ d ih =>
        intro k' hk r
        obtain ⟨j, rfl⟩ : ∃ j : Fin (m + 1), k' = j.succ :=
          ⟨⟨k'.1 - 1, by have := k'.2; omega⟩, Fin.ext (by simp; omega)⟩
        have hk' : l.1 + 1 + d = j.castSucc.1 := by simp at hk ⊢; omega
        have hmat_eq (t : ℝ) : (curve t).mat j.succ = W.mat j.succ := hco t j.succ
          (fun h ↦ by have := congrArg Fin.val h; simp at hk' this; omega)
          (fun h ↦ by have := congrArg Fin.val h; simp at hk' this; omega)
        have hact_coord (c : Fin (dims j.succ.castSucc)) :
            HasDerivAt (fun t : ℝ ↦ (ffHiddenAct id (curve t) x j.succ.castSucc).ofLp c) 0 0 := by
          rw [show (fun t : ℝ ↦ (ffHiddenAct id (curve t) x j.succ.castSucc).ofLp c) =
              fun t : ℝ ↦ (ffPreAct id (curve t) x j.castSucc).ofLp c from funext fun t ↦ by
            change (ffHiddenAct id (curve t) x j.castSucc.succ).ofLp c = _
            rw [ffHiddenAct_succ, vecMap_ofLp, id_eq, ffPreAct_def]]
          exact ih j.castSucc hk' c
        rw [show (fun t : ℝ ↦ (ffPreAct id (curve t) x j.succ).ofLp r) = fun t : ℝ ↦
            ∑ c, W.mat j.succ r c * (ffHiddenAct id (curve t) x j.succ.castSucc).ofLp c from by
          funext t; rw [ffPreAct_def, hmat_eq t]; simp [matVec_ofLp, Matrix.mulVec, dotProduct]]
        simpa using HasDerivAt.fun_sum fun c _ ↦ (hact_coord c).const_mul (W.mat j.succ r c)
  exact fun k hlk r ↦ hstep (k.1 - (l.1 + 1)) k (by omega) r

/-- **Lemma 7 / 21b**: for the linear activation `σ = id`, every non-zero
Clarke KKT point of `ffNCF id X y` satisfies the full matrix balance
$\overline{\mathbf{W}}_l \overline{\mathbf{W}}_l^\top =
\overline{\mathbf{W}}_{l+1}^\top \overline{\mathbf{W}}_{l+1}$ for all $l \in [L - 1]$. -/
theorem lemma_balance_ncf_linear {m n : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin (dims 0))) (y : EuclideanSpace ℝ (Fin n))
    {W : FFWeights dims}
    (hKKT : IsNonzeroClarkeSphereKKTPoint 1 (ffNCF id X y) W)
    (l : Fin (m + 1)) (j₁ j₂ : Fin (dims l.castSucc.succ))
    (j₁' j₂' : Fin (dims l.succ.castSucc)) (hj₁ : j₁.1 = j₁'.1) (hj₂ : j₂.1 = j₂'.1) :
    ((W.mat l.castSucc) * (W.mat l.castSucc)ᵀ) j₁ j₂ =
      ((W.mat l.succ)ᵀ * (W.mat l.succ)) j₁' j₂' := by
  let f := ffNCF id X y
  have hcd : ContDiff ℝ 1 f := contDiff_ffNCF contDiff_id X y
  rcases (isNonzeroClarkeSphereKKTPoint_iff.1 hKKT) with ⟨hKKT0, hf_ne⟩
  rcases (isClarkeSphereKKTPoint_iff.1 hKKT0) with ⟨_, lam, hG_mem⟩
  have hlam_ne :=
    kkt_mul_ne_zero_of_scaleTop (contDiff_id (𝕜 := ℝ)).locallyLipschitz X y hG_mem hf_ne
  rw [clarkeGradSubdiff_eq_singleton_gradient hcd W, mem_singleton_iff] at hG_mem
  have hne : l.castSucc ≠ l.succ := fun h ↦ by have := congrArg Fin.val h; simp at this
  let V := linearSwapDir W l j₁ j₂ j₁' j₂'
  have hd_zero : HasDerivAt (fun t : ℝ ↦ f (W + t • V)) 0 0 := by
    rw [show (fun t : ℝ ↦ f (W + t • V)) = fun t : ℝ ↦
        ∑ i : Fin n, y.ofLp i * ∑ r, (ffPreAct id (W + t • V) (X i) (Fin.last (m + 1))).ofLp r from
      funext fun t ↦ by simp [f, ffNCF_apply, ffNet_succ]]
    simpa using HasDerivAt.fun_sum fun i _ ↦ (HasDerivAt.fun_sum fun r _ ↦
      hasDerivAt_ffPreAct_linearSwap_coord W l j₁ j₂ j₁' j₂' hj₁ hj₂ (X i)
        (Fin.last (m + 1)) (by simp; omega) r).const_mul (y.ofLp i)
  have hfW : HasFDerivAt f (innerSL ℝ (gradient f W)) (W + (0 : ℝ) • V) := by
    rw [zero_smul, add_zero]
    exact hasGradientAt_iff_hasFDerivAt.1 (hcd.differentiable one_ne_zero W).hasGradientAt
  have hγ : HasDerivAt (fun t : ℝ ↦ W + t • V) V 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const V).const_add W
  have hval : ⟪gradient f W, V⟫_ℝ = 0 := (hfW.comp_hasDerivAt 0 hγ).unique hd_zero
  rw [← hG_mem, inner_neg_left, real_inner_smul_left, neg_eq_zero, mul_eq_zero] at hval
  have hWV : ⟪W, V⟫_ℝ = 0 := hval.resolve_left hlam_ne
  rw [FFWeights.inner_eq, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l.castSucc),
    ← Finset.add_sum_erase (Finset.univ.erase l.castSucc) _
      (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ _⟩), ← add_assoc] at hWV
  have hother : ∑ s ∈ (Finset.univ.erase l.castSucc).erase l.succ,
      ∑ r, ∑ c, W.mat s r c * V.mat s r c = 0 :=
    Finset.sum_eq_zero fun s hs ↦ Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun c _ ↦ by
      rw [Finset.mem_erase, Finset.mem_erase] at hs
      dsimp [V, linearSwapDir]
      rw [FFWeights.mat_ofMat, dite_eq_right_of_eq_false (eq_false hs.2.1),
        dite_eq_right_of_eq_false (eq_false hs.1), Matrix.zero_apply, mul_zero]
  have hVc (r c) : V.mat l.castSucc r c = if r = j₁ then W.mat l.castSucc j₂ c else 0 := by
    dsimp [V, linearSwapDir]
    rw [FFWeights.mat_ofMat, dite_eq_left_of_eq_true (eq_true rfl), Matrix.of_apply]
    simp [Fin.ext_iff]
  have hVs (r c) : V.mat l.succ r c = -(if c = j₂' then W.mat l.succ r j₁' else 0) := by
    dsimp [V, linearSwapDir]
    rw [FFWeights.mat_ofMat, dite_eq_right_of_eq_false (eq_false hne.symm),
      dite_eq_left_of_eq_true (eq_true rfl), Matrix.of_apply]; simp [Fin.ext_iff]
  have hl1 : (∑ r, ∑ c, W.mat l.castSucc r c * V.mat l.castSucc r c) =
      ((W.mat l.castSucc) * (W.mat l.castSucc)ᵀ) j₁ j₂ := by
    rw [Finset.sum_eq_single j₁ (fun r _ hr ↦ Finset.sum_eq_zero fun c _ ↦ by rw [hVc]; simp [hr])
      (fun h ↦ (h (Finset.mem_univ _)).elim), Matrix.mul_apply]
    refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [hVc]; simp [Matrix.transpose_apply]
  have hl2 : (∑ r, ∑ c, W.mat l.succ r c * V.mat l.succ r c) =
      -(((W.mat l.succ)ᵀ * (W.mat l.succ)) j₁' j₂') := by
    rw [eq_neg_iff_add_eq_zero, Matrix.mul_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [Finset.sum_eq_single j₂' (fun c _ hc ↦ by rw [hVs]; simp [hc])
      (fun h ↦ (h (Finset.mem_univ _)).elim), hVs]
    simp [Matrix.transpose_apply, FFWeights.mat_apply]; ring
  rw [hother, add_zero, hl1, hl2] at hWV; linarith

/-- **Lemma 7 / 21b (`\label{balance_ncf}` / `\label{balance_ncf_pf}`)**: rank-one consequences
of `lemma_balance_ncf_diag` for $\overline{\mathbf{W}}_{1:L} = (\mathbf{a}_1 \mathbf{b}_1^\top,
\dots, \mathbf{a}_{L-1} \mathbf{b}_{L-1}^\top, \overline{\mathbf{w}}^\top)$ with
$\|\mathbf{a}_l\|_2 = \|\mathbf{b}_l\|_2$, $\sigma(x) = \max(\alpha x, x)^p$, and $p \ge 1$
(covering both Leaky ReLU $p = 1$ and polynomial Leaky ReLU $p \ge 2$). -/
theorem lemma_balance_ncf_rankOne {m n : ℕ} (α : ℝ) {p : ℕ} (hp : 1 ≤ p)
    {dims : Fin (m + 2 + 1) → ℕ} (hOut : dims (Fin.last (m + 2)) = 1)
    (X : Fin n → EuclideanSpace ℝ (Fin (dims 0))) (y : EuclideanSpace ℝ (Fin n))
    {a : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.succ))}
    {b : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.castSucc))}
    (wBar : EuclideanSpace ℝ (Fin (dims (Fin.last m).castSucc.succ)))
    (hnorm_eq : ∀ l : Fin (m + 1), ‖a l‖ = ‖b l‖)
    (hKKT : IsNonzeroClarkeSphereKKTPoint 1 (ffNCF (polyLeakyReLU α p) X y)
      (rankOneWeights a b wBar)) :
    (∀ l : Fin m, vecAbs (a l.castSucc) = ((p : ℝ) ^ (1 / 4 : ℝ)) • vecAbs (b l.succ)) ∧
      vecAbs (a (Fin.last m)) = (((p : ℝ) * geomSum p (m + 2)) ^ (1 / 4 : ℝ)) • vecAbs wBar ∧
      (∀ l : Fin (m + 1), ‖a l‖ ^ 4 = (p : ℝ) ^ (m + 1 - l.1) / geomSum p (m + 2)) ∧
      ‖wBar‖ ^ 2 = 1 / geomSum p (m + 2) := by
  let W := rankOneWeights a b wBar
  have hdiag (l : Fin (m + 1)) (j₁ : Fin (dims l.castSucc.succ)) (j₂ : Fin (dims l.succ.castSucc))
      (hj : j₁.1 = j₂.1) : ((W.mat l.castSucc) * (W.mat l.castSucc)ᵀ) j₁ j₁ =
        (p : ℝ) * (((W.mat l.succ)ᵀ * (W.mat l.succ)) j₂ j₂) :=
    lemma_balance_ncf_diag α p X y hKKT l j₁ j₂ hj
  have hfrob_cast (l : Fin (m + 1)) : (∑ r, ∑ c, (W.mat l.castSucc r c) ^ 2) = ‖a l‖ ^ 4 := by
    have hmul : (∑ r, ∑ c, (W.mat l.castSucc r c) ^ 2) = ‖a l‖ ^ 2 * ‖b l‖ ^ 2 := by
      rw [rankOneWeights_mat_castSucc, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ ↦ by simp [mul_pow]
    rw [hmul, ← hnorm_eq l]; ring
  have hfrob_last : (∑ r, ∑ c, (W.mat (Fin.last (m + 1)) r c) ^ 2) = ‖wBar‖ ^ 2 := by
    rw [fin_sum_one_of (by simpa using hOut), rankOneWeights_mat_last, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun c _ ↦ by simp
  have hfrob_step (l : Fin (m + 1)) :
      (∑ r, ∑ c, (W.mat l.castSucc r c) ^ 2) = (p : ℝ) * (∑ r, ∑ c, (W.mat l.succ r c) ^ 2) := by
    have hlhs : (∑ r, ∑ c, (W.mat l.castSucc r c) ^ 2) =
        ∑ j₁ : Fin (dims l.castSucc.succ), ((W.mat l.castSucc) * (W.mat l.castSucc)ᵀ) j₁ j₁ :=
      Finset.sum_congr rfl fun j₁ _ ↦ by rw [Matrix.mul_apply]; simp [Matrix.transpose_apply, sq]
    have hrhs : (p : ℝ) * (∑ r, ∑ c, (W.mat l.succ r c) ^ 2) =
        ∑ j₂ : Fin (dims l.succ.castSucc),
          (p : ℝ) * (((W.mat l.succ)ᵀ * (W.mat l.succ)) j₂ j₂) := by
      rw [← Finset.mul_sum, Finset.sum_comm]; refine congrArg ((p : ℝ) * ·) ?_
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [Matrix.mul_apply]; simp [Matrix.transpose_apply, sq]
    rw [hlhs, hrhs]; exact Finset.sum_congr rfl fun j₁ _ ↦ hdiag l j₁ j₁ rfl
  have hfrob_all : ∀ l : Fin (m + 2),
      (∑ r, ∑ c, (W.mat l r c) ^ 2) = (p : ℝ) ^ (m + 1 - l.1) * ‖wBar‖ ^ 2 :=
    fin_rev_ind _ (by simpa using hfrob_last) fun l₀ ih ↦ by
      rw [hfrob_step l₀, ih, show m + 1 - l₀.castSucc.1 = (m + 1 - l₀.succ.1) + 1 by
        simp; have := l₀.2; omega, pow_succ]; ring
  have hhat_pos : 0 < geomSum p (m + 2) := geomSum_pos (by omega)
  have hgeom_fin : ∀ L : ℕ, (∑ l : Fin L, (p : ℝ) ^ (L - 1 - l.1)) = geomSum p L := fun L ↦ by
    induction L with
    | zero => simp [geomSum_def]
    | succ k ih =>
        rw [Fin.sum_univ_succ, geomSum_def, Finset.sum_range_succ, ← geomSum_def, ← ih]
        simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, add_comm]; congr 1
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [show k + 1 - 1 - (j.1 + 1) = k - 1 - j.1 by omega]
  have hw_norm : ‖wBar‖ ^ 2 = 1 / geomSum p (m + 2) := by
    have hnorm1 : ‖W‖ ^ 2 = 1 :=
      (isNonzeroClarkeSphereKKTPoint_iff.1 hKKT).1 |> (isClarkeSphereKKTPoint_iff.1 ·) |>.1
    rw [FFWeights.norm_sq_eq] at hnorm1
    simp_rw [hfrob_all, ← Finset.sum_mul, show (∑ l : Fin (m + 2), (p : ℝ) ^ (m + 1 - l.1)) =
      geomSum p (m + 2) from by simpa [Nat.add_sub_cancel] using hgeom_fin (m + 2),
      mul_comm (geomSum p (m + 2)) _] at hnorm1
    exact eq_one_div_of_mul_eq_one_left hnorm1
  have ha_norm (l : Fin (m + 1)) : ‖a l‖ ^ 4 = (p : ℝ) ^ (m + 1 - l.1) / geomSum p (m + 2) := by
    have h := hfrob_all l.castSucc; rw [hfrob_cast l, hw_norm] at h; simpa [div_eq_mul_inv] using h
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hrow_sq (l₀ : Fin (m + 1)) (j) :
      ((W.mat l₀.castSucc) * (W.mat l₀.castSucc)ᵀ) j j = ((a l₀).ofLp j) ^ 2 * ‖a l₀‖ ^ 2 := by
    rw [Matrix.mul_apply, hnorm_eq l₀, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Matrix.transpose_apply, show W = rankOneWeights a b wBar from rfl,
      rankOneWeights_mat_castSucc]; simp; ring
  have hcol_sq (l₀ : Fin m) (j) :
      ((W.mat l₀.castSucc.succ)ᵀ * (W.mat l₀.castSucc.succ)) j j =
        ‖a l₀.succ‖ ^ 2 * ((b l₀.succ).ofLp j) ^ 2 := by
    change ((W.mat l₀.succ.castSucc)ᵀ * (W.mat l₀.succ.castSucc)) j j = _
    rw [Matrix.mul_apply, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Matrix.transpose_apply, show W = rankOneWeights a b wBar from rfl,
      rankOneWeights_mat_castSucc]; simp; ring
  have habs4 (x s y : ℝ) (hs : 0 ≤ s) (h4 : x ^ 4 = s * y ^ 4) : |x| = s ^ (1 / 4 : ℝ) * |y| := by
    have hrpow : (s ^ (1 / 4 : ℝ)) ^ 4 = s := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs]; norm_num
    refine (pow_left_inj₀ (abs_nonneg _) (by positivity) (by decide : 4 ≠ 0)).mp ?_
    rw [Even.pow_abs (by decide : Even 4), mul_pow, hrpow, Even.pow_abs (by decide : Even 4), h4]
  refine ⟨fun l ↦ ?_, ?_, ha_norm, hw_norm⟩
  · ext j
    have hd := hdiag l.castSucc j j rfl; rw [hrow_sq l.castSucc j, hcol_sq l j] at hd
    have hsq := congrArg (· ^ 2) hd; simp only [mul_pow, ← pow_mul] at hsq
    have h1 := ha_norm l.castSucc; have h2 := ha_norm l.succ
    rw [show m + 1 - l.castSucc.1 = (m + 1 - (l.succ).1) + 1 by simp; have := l.2; omega] at h1
    conv_rhs at h1 => rw [pow_succ', mul_div_assoc, ← h2]
    have h2pos : 0 < ‖a l.succ‖ ^ 4 := by rw [h2]; positivity
    rw [h1] at hsq
    simpa [vecAbs_ofLp] using habs4 _ (p : ℝ) _ hp_pos.le
      (mul_left_cancel₀ (mul_pos hp_pos h2pos).ne' (by linear_combination hsq))
  · ext j
    have hd := hdiag (Fin.last m) j j rfl
    have hrhs : ((W.mat (Fin.last m).succ)ᵀ * (W.mat (Fin.last m).succ)) j j =
        (wBar.ofLp j) ^ 2 := by
      change ((W.mat (Fin.last (m + 1)))ᵀ * (W.mat (Fin.last (m + 1)))) j j = _
      rw [Matrix.mul_apply, fin_sum_one_of (by simpa using hOut), Matrix.transpose_apply,
        show W = rankOneWeights a b wBar from rfl, rankOneWeights_mat_last, Matrix.of_apply]; ring
    rw [hrow_sq (Fin.last m) j, hrhs] at hd
    have hsq := congrArg (· ^ 2) hd; simp only [mul_pow, ← pow_mul] at hsq
    have h1 := ha_norm (Fin.last m)
    simp only [Fin.val_last, Nat.add_sub_self_left, pow_one] at h1; rw [h1] at hsq
    have h4 : ((a (Fin.last m)).ofLp j) ^ 4 =
        ((p : ℝ) * geomSum p (m + 2)) * (wBar.ofLp j) ^ 4 :=
      mul_left_cancel₀ hp_pos.ne' (by field_simp [hhat_pos.ne'] at hsq ⊢; linear_combination hsq)
    simpa [vecAbs_ofLp] using habs4 _ ((p : ℝ) * geomSum p (m + 2)) _
      (mul_nonneg hp_pos.le hhat_pos.le) h4

end Papers.arxiv_2403_08121
