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

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Nonsmooth Backpropagation Calculus and Un-Convexified Counterexample (Lemma 21)

Layerwise Clarke subdifferential backpropagation calculus (Lemma 21) for deep feed-forward
neural networks in Akshay Kumar and Jarvis Haupt, *"Early Directional Convergence in Deep
Homogeneous Neural Networks for Small Initializations"*, `arXiv:2403.08121v1` (2025), verified
under standard Lean axioms, together with the counterexample showing that the convex hull is
necessary in the nonsmooth setting.

## Main declarations

- Matrix/vector layer maps: `layerToMat`, `matToLayer`, `layerSubdiffMap`, `actDiagSet`,
  `backpropVecSet`, `smoothBackpropVec`.
- Lemma 21: `lemma_gd_nn_convexHull`, `lemma_gd_nn_contDiff`,
  `gd_nn_without_convexHull_counterexample`.

## Source correspondence

- Layerwise backpropagation subdifferentials (`main.tex`,
  lines 1130–1163): `lemma_gd_nn_convexHull`, `lemma_gd_nn_contDiff`.

## Formalization Notes

- Un-convexified Lemma 21 (`\label{gd_nn}`, `main.tex`, line 1142): the paper states the exact
  inclusion without taking `convexHull ℝ`; `gd_nn_without_convexHull_counterexample` constructs a
  $3$-layer unit-norm ReLU network counterexample, and `lemma_gd_nn_convexHull` establishes the
  repaired convex-hull inclusion. See `README.md#formalization-notes`.
-/

public section

open Filter Set
open scoped Topology NNReal Pointwise InnerProductSpace Matrix

namespace Papers.arxiv_2403_08121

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

private lemma fin_sum_two_of {N : ℕ} (hN : N = 2) (f : Fin N → ℝ) :
    ∑ i, f i = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by subst hN; exact Fin.sum_univ_two f

private lemma fin_sum_one_of {N : ℕ} (hN : N = 1) (f : Fin N → ℝ) :
    ∑ i, f i = f ⟨0, by omega⟩ := by subst hN; exact Fin.sum_univ_one f

/-! ### 1. Layerwise Subdifferential Carriers -/

/-- Convert a layer vector in `EuclideanSpace ℝ (Fin r × Fin c)` to an `r × c` matrix. -/
def layerToMat {r c : ℕ} (U : EuclideanSpace ℝ (Fin r × Fin c)) : Matrix (Fin r) (Fin c) ℝ :=
  Matrix.of fun i j ↦ U.ofLp (i, j)

theorem layerToMat_def {r c : ℕ} (U : EuclideanSpace ℝ (Fin r × Fin c)) :
    layerToMat U = Matrix.of fun i j ↦ U.ofLp (i, j) := by rfl

@[simp]
theorem layerToMat_apply {r c : ℕ} (U : EuclideanSpace ℝ (Fin r × Fin c))
    (i : Fin r) (j : Fin c) :
    layerToMat U i j = U.ofLp (i, j) := by rfl

/-- Convert an `r × c` matrix to a layer vector in `EuclideanSpace ℝ (Fin r × Fin c)`. -/
noncomputable def matToLayer {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ) :
    EuclideanSpace ℝ (Fin r × Fin c) :=
  WithLp.toLp 2 fun ij ↦ M ij.1 ij.2

theorem matToLayer_def {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ) :
    matToLayer M = WithLp.toLp 2 fun ij ↦ M ij.1 ij.2 := by rfl

@[simp]
theorem matToLayer_ofLp {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ) (ij : Fin r × Fin c) :
    (matToLayer M).ofLp ij = M ij.1 ij.2 := by rfl

@[simp]
theorem layerToMat_matToLayer {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ) :
    layerToMat (matToLayer M) = M := by ext i j; rfl

@[simp]
theorem matToLayer_layerToMat {r c : ℕ} (U : EuclideanSpace ℝ (Fin r × Fin c)) :
    matToLayer (layerToMat U) = U := by ext ij; rfl

/-- Objective `U ↦ ffNCF σ X y` as a function of the `l`-th layer weight vector `U`, holding all
other layers fixed at `W`. -/
noncomputable def layerSubdiffMap {L n : ℕ} (σ : ℝ → ℝ) {dims : Fin (L + 1) → ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin (dims 0))) (y : EuclideanSpace ℝ (Fin n))
    (W : FFWeights dims) (l : Fin L)
    (U : EuclideanSpace ℝ (Fin (dims l.succ) × Fin (dims l.castSucc))) : ℝ :=
  ffNCF σ X y (WithLp.toLp 2 (Function.update W.ofLp l U))

theorem layerSubdiffMap_def {L n : ℕ} (σ : ℝ → ℝ) {dims : Fin (L + 1) → ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin (dims 0))) (y : EuclideanSpace ℝ (Fin n))
    (W : FFWeights dims) (l : Fin L) :
    layerSubdiffMap σ X y W l =
      fun U ↦ ffNCF σ X y (WithLp.toLp 2 (Function.update W.ofLp l U)) := by rfl

@[simp]
theorem layerSubdiffMap_apply {L n : ℕ} (σ : ℝ → ℝ) {dims : Fin (L + 1) → ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin (dims 0))) (y : EuclideanSpace ℝ (Fin n))
    (W : FFWeights dims) (l : Fin L)
    (U : EuclideanSpace ℝ (Fin (dims l.succ) × Fin (dims l.castSucc))) :
    layerSubdiffMap σ X y W l U =
      ffNCF σ X y (WithLp.toLp 2 (Function.update W.ofLp l U)) := by rfl

/-- Set $\mathbf{A}_i^l = \mathrm{diag}(\partial \sigma(\mathbf{h}_i^l))$ of diagonal matrices
with diagonal entries from the scalar Clarke subdifferential of $\sigma$
(`main.tex`, line 1136). -/
def actDiagSet {r : ℕ} (σ : ℝ → ℝ) (h : EuclideanSpace ℝ (Fin r)) :
    Set (Matrix (Fin r) (Fin r) ℝ) :=
  {D | ∃ d : Fin r → ℝ,
    (∀ j : Fin r, d j ∈ VariationalAnalysis.clarkeGradSubdiff σ (h.ofLp j)) ∧
    D = Matrix.diagonal d}

theorem actDiagSet_def {r : ℕ} (σ : ℝ → ℝ) (h : EuclideanSpace ℝ (Fin r)) :
    actDiagSet σ h = {D | ∃ d : Fin r → ℝ,
      (∀ j : Fin r, d j ∈ VariationalAnalysis.clarkeGradSubdiff σ (h.ofLp j)) ∧
      D = Matrix.diagonal d} := by rfl

@[simp]
theorem mem_actDiagSet_iff {r : ℕ} {σ : ℝ → ℝ} {h : EuclideanSpace ℝ (Fin r)}
    {D : Matrix (Fin r) (Fin r) ℝ} :
    D ∈ actDiagSet σ h ↔ ∃ d : Fin r → ℝ,
      (∀ j : Fin r, d j ∈ VariationalAnalysis.clarkeGradSubdiff σ (h.ofLp j)) ∧
      D = Matrix.diagonal d := by rfl

/-- Set-valued backward sensitivity vector $\mathbf{e}_i^l$ at layer `l : Fin (m + 2)` and sample
`i : Fin n` (`main.tex`, lines 1138–1140). -/
noncomputable def backpropVecSet {m n : ℕ} (σ : ℝ → ℝ) {dims : Fin (m + 2 + 1) → ℕ}
    (W : FFWeights dims) (X : Fin n → EuclideanSpace ℝ (Fin (dims 0)))
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ∀ l : Fin (m + 2), Set (EuclideanSpace ℝ (Fin (dims l.succ)))
  | l =>
    if hl : l.1 < m + 1 then
      let l₀ : Fin (m + 1) := ⟨l.1, hl⟩
      {e | ∃ A ∈ actDiagSet σ (ffPreAct σ W (X i) l₀.castSucc),
        ∃ eNext ∈ backpropVecSet σ W X y i l₀.succ,
          e = matVec A (matVec (W.mat l₀.succ)ᵀ eNext)}
    else
      {WithLp.toLp 2 fun _ ↦ y.ofLp i}
termination_by l => m + 1 - l.1
decreasing_by change m + 1 - (l.1 + 1) < m + 1 - l.1; omega

@[simp]
theorem backpropVecSet_last {m n : ℕ} (σ : ℝ → ℝ) {dims : Fin (m + 2 + 1) → ℕ}
    (W : FFWeights dims) (X : Fin n → EuclideanSpace ℝ (Fin (dims 0)))
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    backpropVecSet σ W X y i (Fin.last (m + 1)) = {WithLp.toLp 2 fun _ ↦ y.ofLp i} := by
  rw [backpropVecSet]; simp

@[simp]
theorem backpropVecSet_castSucc {m n : ℕ} (σ : ℝ → ℝ) {dims : Fin (m + 2 + 1) → ℕ}
    (W : FFWeights dims) (X : Fin n → EuclideanSpace ℝ (Fin (dims 0)))
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) (l : Fin (m + 1)) :
    backpropVecSet σ W X y i l.castSucc =
      {e | ∃ A ∈ actDiagSet σ (ffPreAct σ W (X i) l.castSucc),
        ∃ eNext ∈ backpropVecSet σ W X y i l.succ,
          e = matVec A (matVec (W.mat l.succ)ᵀ eNext)} := by
  conv_lhs => rw [backpropVecSet]
  simp only [Fin.val_castSucc, Fin.isLt, ↓reduceDIte]

/-- Smooth backward sensitivity vector $\mathbf{e}_i^l$ when $\sigma$ is differentiable. -/
noncomputable def smoothBackpropVec {m n : ℕ} (σ : ℝ → ℝ) {dims : Fin (m + 2 + 1) → ℕ}
    (W : FFWeights dims) (X : Fin n → EuclideanSpace ℝ (Fin (dims 0)))
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ∀ l : Fin (m + 2), EuclideanSpace ℝ (Fin (dims l.succ))
  | l =>
    if hl : l.1 < m + 1 then
      let l₀ : Fin (m + 1) := ⟨l.1, hl⟩
      matVec (Matrix.diagonal fun j ↦ deriv σ ((ffPreAct σ W (X i) l₀.castSucc).ofLp j))
        (matVec (W.mat l₀.succ)ᵀ (smoothBackpropVec σ W X y i l₀.succ))
    else
      WithLp.toLp 2 fun _ ↦ y.ofLp i
termination_by l => m + 1 - l.1
decreasing_by change m + 1 - (l.1 + 1) < m + 1 - l.1; omega

@[simp]
theorem smoothBackpropVec_last {m n : ℕ} (σ : ℝ → ℝ) {dims : Fin (m + 2 + 1) → ℕ}
    (W : FFWeights dims) (X : Fin n → EuclideanSpace ℝ (Fin (dims 0)))
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    smoothBackpropVec σ W X y i (Fin.last (m + 1)) = WithLp.toLp 2 fun _ ↦ y.ofLp i := by
  rw [smoothBackpropVec]; simp

@[simp]
theorem smoothBackpropVec_castSucc {m n : ℕ} (σ : ℝ → ℝ) {dims : Fin (m + 2 + 1) → ℕ}
    (W : FFWeights dims) (X : Fin n → EuclideanSpace ℝ (Fin (dims 0)))
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) (l : Fin (m + 1)) :
    smoothBackpropVec σ W X y i l.castSucc =
      matVec (Matrix.diagonal fun j ↦ deriv σ ((ffPreAct σ W (X i) l.castSucc).ofLp j))
        (matVec (W.mat l.succ)ᵀ (smoothBackpropVec σ W X y i l.succ)) := by
  conv_lhs => rw [smoothBackpropVec]
  simp only [Fin.val_castSucc, Fin.isLt, ↓reduceDIte]

/-! ### 2. Backpropagation Clarke Subdifferential Theorems (Lemma 21) -/

private lemma clarkeGradSubdiff_finset_sum_subset {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (s : Finset ι) {f : ι → H → ℝ} {x : H}
    (hf : ∀ i ∈ s, LocallyLipschitz (f i)) {S : ι → Set H}
    (hS : ∀ i ∈ s, VariationalAnalysis.clarkeGradSubdiff (f i) x ⊆ convexHull ℝ (S i)) :
    VariationalAnalysis.clarkeGradSubdiff (fun z ↦ ∑ i ∈ s, f i z) x ⊆
      convexHull ℝ {g : H | ∃ c : ι → H, (∀ i ∈ s, c i ∈ S i) ∧ g = ∑ i ∈ s, c i} := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]; rw [VariationalAnalysis.clarkeGradSubdiff_const]
      exact singleton_subset_iff.2 (subset_convexHull ℝ _ ⟨fun _ ↦ 0, by simp, rfl⟩)
  | insert a s ha ih =>
      have h1 := VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1
        (hf a (Finset.mem_insert_self a s)) x
      have h2 := VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1
        (locallyLipschitz_sum_real s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) x
      intro g hg
      rw [show (fun z ↦ ∑ i ∈ insert a s, f i z) = f a + fun z ↦ ∑ i ∈ s, f i z from
        funext fun z ↦ Finset.sum_insert ha] at hg
      obtain ⟨ga, hga, gs, hgs, rfl⟩ := Set.mem_add.1
        (VariationalAnalysis.clarkeGradSubdiff_add_subset h1 h2 hg)
      have hsum_mem : ga + gs ∈ convexHull ℝ (S a +
          {g : H | ∃ c : ι → H, (∀ i ∈ s, c i ∈ S i) ∧ g = ∑ i ∈ s, c i}) := by
        rw [convexHull_add]
        exact Set.add_mem_add (hS a (Finset.mem_insert_self a s) hga)
          (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
            (fun i hi ↦ hS i (Finset.mem_insert_of_mem hi)) hgs)
      refine convexHull_mono ?_ hsum_mem
      rintro _ ⟨ca, hca, _, ⟨cs, hcs, rfl⟩, rfl⟩
      refine ⟨Function.update cs a ca, fun i hi ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.1 hi with rfl | his
        · simpa using hca
        · simpa [ne_of_mem_of_not_mem his ha] using hcs i his
      · rw [Finset.sum_insert ha, Function.update_self]
        exact congrArg (ca + ·) (Finset.sum_congr rfl fun i hi ↦
          (Function.update_of_ne (ne_of_mem_of_not_mem hi ha) _ _).symm)

private lemma clarkeGradSubdiff_comp_linear {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    {g : F → ℝ} {T : E →L[ℝ] F} {x : E} (hg : LocallyLipschitz g)
    {S : Set F} (hS : VariationalAnalysis.clarkeGradSubdiff g (T x) ⊆ convexHull ℝ S)
    {adj : F →ₗ[ℝ] E} (hadj : ∀ u v, ⟪adj u, v⟫_ℝ = ⟪u, T v⟫_ℝ) :
    VariationalAnalysis.clarkeGradSubdiff (g ∘ T) x ⊆ convexHull ℝ (adj '' S) := by
  have hsub := VariationalAnalysis.clarkeSubdiff_comp_subset (hUG := univ_mem)
    T.lipschitzWith.lipschitzOnWith
    (VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hg (T x))
  let compT := (ContinuousLinearMap.compL ℝ E F ℝ).flip T
  have hset : {ξ : E →L[ℝ] ℝ | ∃ v ∈ VariationalAnalysis.clarkeSubdiff g (T x),
      ∃ M ∈ VariationalAnalysis.clarkeJacobian T x, ξ = v.comp M} =
      compT.toLinearMap '' VariationalAnalysis.clarkeSubdiff g (T x) := by
    ext ξ; rw [T.hasStrictFDerivAt.clarkeJacobian_eq_singleton]; simp [compT, eq_comm]
  rw [hset, ((VariationalAnalysis.convex_clarkeSubdiff g (T x)).linear_image
    compT.toLinearMap).convexHull_eq] at hsub
  intro v hv; obtain ⟨ξ, hξ, hξ_eq⟩ := hsub hv
  let α : F := dualSymm ξ
  have hα : α ∈ VariationalAnalysis.clarkeGradSubdiff g (T x) := by
    rw [VariationalAnalysis.mem_clarkeGradSubdiff_iff]; change innerSL ℝ (dualSymm ξ) ∈ _; simpa
  have hv_eq : v = adj α := ext_inner_right ℝ fun w ↦ by
    have h1 : ⟪v, w⟫_ℝ = ξ (T w) := by change innerSL ℝ v w = _; rw [← hξ_eq]; rfl
    have h2 : ξ (T w) = ⟪α, T w⟫_ℝ := by change ξ (T w) = innerSL ℝ (dualSymm ξ) (T w); simp
    rw [h1, h2, hadj]
  rw [hv_eq, ← adj.image_convexHull]; exact ⟨α, hS hα, rfl⟩

private lemma clarkeGradSubdiff_comp_coord {r : ℕ} {σ : ℝ → ℝ} (hσ : LocallyLipschitz σ)
    (c : Fin r) (h₀ : EuclideanSpace ℝ (Fin r)) :
    VariationalAnalysis.clarkeGradSubdiff (fun h : EuclideanSpace ℝ (Fin r) ↦ σ (h.ofLp c)) h₀ ⊆
      {ζ | ∃ d ∈ VariationalAnalysis.clarkeGradSubdiff σ (h₀.ofLp c),
        ζ = d • EuclideanSpace.single c (1 : ℝ)} := by
  let adj : ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin r) :=
    { toFun := fun d ↦ d • EuclideanSpace.single c (1 : ℝ)
      map_add' := fun a b ↦ add_smul a b _, map_smul' := fun a b ↦ mul_smul a b _ }
  have hsub := clarkeGradSubdiff_comp_linear (T := coordCLM c) (g := σ) (x := h₀) hσ
    (subset_convexHull ℝ (VariationalAnalysis.clarkeGradSubdiff σ (h₀.ofLp c)))
    (adj := adj) fun u v ↦ by
      simp [adj, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.single_apply, mul_comm]
  rw [(VariationalAnalysis.convex_clarkeGradSubdiff σ (h₀.ofLp c)).linear_image adj
    |>.convexHull_eq] at hsub
  exact fun ζ hζ ↦ by obtain ⟨d, hd, rfl⟩ := hsub hζ; exact ⟨d, hd, rfl⟩

private noncomputable def postMap {m n : ℕ} (σ : ℝ → ℝ) {dims : Fin (m + 2 + 1) → ℕ}
    (W : FFWeights dims) (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ∀ l : Fin (m + 2), EuclideanSpace ℝ (Fin (dims l.succ)) → ℝ
  | l =>
    if hl : l.1 < m + 1 then
      let l₀ : Fin (m + 1) := ⟨l.1, hl⟩
      fun h ↦ postMap σ W y i l₀.succ (matVec (W.mat l₀.succ) (vecMap σ h))
    else
      fun h ↦ y.ofLp i * ∑ r : Fin (dims l.succ), h.ofLp r
termination_by l => m + 1 - l.1
decreasing_by change m + 1 - (l.1 + 1) < m + 1 - l.1; omega

private lemma postMap_last {m n : ℕ} (σ : ℝ → ℝ) {dims : Fin (m + 2 + 1) → ℕ}
    (W : FFWeights dims) (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    postMap σ W y i (Fin.last (m + 1)) =
      fun h ↦ y.ofLp i * ∑ r : Fin (dims (Fin.last (m + 2))), h.ofLp r := by
  rw [postMap]; simp

private lemma postMap_castSucc {m n : ℕ} (σ : ℝ → ℝ) {dims : Fin (m + 2 + 1) → ℕ}
    (W : FFWeights dims) (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) (l : Fin (m + 1)) :
    postMap σ W y i l.castSucc =
      fun h ↦ postMap σ W y i l.succ (matVec (W.mat l.succ) (vecMap σ h)) := by
  funext h; conv_lhs => rw [postMap]
  have hl : (l.castSucc : Fin (m + 2)).1 < m + 1 := l.isLt
  simp only [hl, ↓reduceDIte]
  have heq : (⟨(l.castSucc : Fin (m + 2)).1, hl⟩ : Fin (m + 1)) = l := Fin.ext rfl
  cases heq; rfl

private noncomputable def matVecLinear {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ) :
    EuclideanSpace ℝ (Fin c) →ₗ[ℝ] EuclideanSpace ℝ (Fin r) where
  toFun v := matVec M v
  map_add' _ _ := by ext; simp [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by ext; simp [Matrix.mulVec, dotProduct, mul_left_comm, Finset.mul_sum]

private lemma locallyLipschitz_postMap {m n : ℕ} {σ : ℝ → ℝ} (hσ : LocallyLipschitz σ)
    {dims : Fin (m + 2 + 1) → ℕ} (W : FFWeights dims) (y : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : ∀ l : Fin (m + 2), LocallyLipschitz (postMap σ W y i l) :=
  fin_rev_ind _ (by
    rw [postMap_last]
    exact locallyLipschitz_mul_real (LipschitzWith.const _).locallyLipschitz
      (locallyLipschitz_sum_real Finset.univ fun r _ ↦
        (coordCLM r).lipschitzWith.locallyLipschitz))
    fun l₀ ih ↦ by
      rw [postMap_castSucc]
      exact ih.comp
        ((matVecLinear (W.mat l₀.succ)).toContinuousLinearMap.lipschitzWith.locallyLipschitz.comp
          (vecMap_def σ ▸ locallyLipschitz_toLp fun j ↦
            hσ.comp (coordCLM j).lipschitzWith.locallyLipschitz))

private lemma clarkeGradSubdiff_postMap_subset {m n : ℕ} {σ : ℝ → ℝ} (hσ : LocallyLipschitz σ)
    {dims : Fin (m + 2 + 1) → ℕ} (W : FFWeights dims)
    (X : Fin n → EuclideanSpace ℝ (Fin (dims 0))) (y : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : ∀ l : Fin (m + 2),
      VariationalAnalysis.clarkeGradSubdiff (postMap σ W y i l) (ffPreAct σ W (X i) l) ⊆
        convexHull ℝ (backpropVecSet σ W X y i l) :=
  fin_rev_ind _ (by
    let yVec : EuclideanSpace ℝ (Fin (dims (Fin.last (m + 2)))) :=
      WithLp.toLp 2 fun _ ↦ y.ofLp i
    rw [show postMap σ W y i (Fin.last (m + 1)) = innerSL ℝ yVec from by
        rw [postMap_last]; funext h
        simp only [yVec, innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
          star_trivial]
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _,
      backpropVecSet_last, (innerSL ℝ yVec).hasStrictFDerivAt.clarkeGradSubdiff_eq_singleton]
    exact subset_convexHull ℝ _)
    fun l₀ ih ↦ by
      let z₀ := vecMap σ (ffPreAct σ W (X i) l₀.castSucc)
      let ψ := fun z ↦ postMap σ W y i l₀.succ (matVec (W.mat l₀.succ) z)
      have hψ_sub := clarkeGradSubdiff_comp_linear
        (T := (matVecLinear (W.mat l₀.succ)).toContinuousLinearMap)
        (locallyLipschitz_postMap hσ W y i l₀.succ)
        (show VariationalAnalysis.clarkeGradSubdiff (postMap σ W y i l₀.succ)
            ((matVecLinear (W.mat l₀.succ)) z₀) ⊆ convexHull ℝ (backpropVecSet σ W X y i l₀.succ)
          from by simpa [matVecLinear, z₀, ffPreAct_def] using ih)
        (adj := matVecLinear (W.mat l₀.succ)ᵀ) fun u v ↦ by
          simp only [matVecLinear, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
            AddHom.coe_mk, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, matVec_ofLp,
            Matrix.mulVec, star_trivial, Matrix.transpose_apply, Finset.mul_sum]
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun r _ ↦ by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun c _ ↦ by ring
      have hψ_lip : LocallyLipschitz ψ := (locallyLipschitz_postMap hσ W y i l₀.succ).comp
        (matVecLinear (W.mat l₀.succ)).toContinuousLinearMap.lipschitzWith.locallyLipschitz
      rw [show postMap σ W y i l₀.castSucc = fun h ↦ ψ (WithLp.toLp 2 fun c ↦ σ (h.ofLp c)) by
        rw [postMap_castSucc]; funext h; simp [ψ, vecMap_def]]
      refine (lemma_chain_rule_non_diff
        (fun c ↦ hσ.comp (coordCLM c).lipschitzWith.locallyLipschitz) hψ_lip _).trans
        (convexHull_min ?_ (convex_convexHull ℝ _))
      rintro v ⟨q, hq, ζ, hζ, rfl⟩
      have hz₀ : (WithLp.toLp 2 fun c ↦ (σ ∘ ⇑(coordCLM c)) (ffPreAct σ W (X i) l₀.castSucc)) =
          z₀ := by ext c; simp [z₀, vecMap_def, ffPreAct_def]
      choose d hd_mem hd_eq using fun c ↦ clarkeGradSubdiff_comp_coord hσ c _ (hζ c)
      let D := Matrix.diagonal d
      rw [show ∑ c, q.ofLp c • ζ c = matVecLinear D q from by
        ext r; simp [hd_eq, D, matVecLinear, Matrix.mulVec_diagonal, Pi.single_apply, mul_comm]]
      have himg : matVecLinear D q ∈ (matVecLinear D) '' convexHull ℝ
          ((matVecLinear (W.mat l₀.succ)ᵀ) '' backpropVecSet σ W X y i l₀.succ) :=
        ⟨q, hψ_sub (hz₀ ▸ hq), rfl⟩
      rw [(matVecLinear D).image_convexHull] at himg
      refine convexHull_mono ?_ himg
      rintro _ ⟨_, ⟨eNext, heNext, rfl⟩, rfl⟩
      rw [backpropVecSet_castSucc]; exact ⟨D, ⟨d, hd_mem, rfl⟩, eNext, heNext, rfl⟩

private lemma postMap_ffPreAct_eq_mul_ffNet {m n : ℕ} (σ : ℝ → ℝ) {dims : Fin (m + 2 + 1) → ℕ}
    (W W' : FFWeights dims) (X : Fin n → EuclideanSpace ℝ (Fin (dims 0)))
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) : ∀ l : Fin (m + 2),
    (∀ s : Fin (m + 2), l.1 < s.1 → W'.mat s = W.mat s) →
    postMap σ W y i l (ffPreAct σ W' (X i) l) = y.ofLp i * ffNet σ W' (X i) :=
  fin_rev_ind _ (fun _ ↦ by rw [postMap_last, ffNet_succ]) fun l₀ ih hag ↦ by
    rw [postMap_castSucc]; dsimp only
    rw [show matVec (W.mat l₀.succ) (vecMap σ (ffPreAct σ W' (X i) l₀.castSucc)) =
      ffPreAct σ W' (X i) l₀.succ from by
        rw [← hag l₀.succ (by simp), vecMap_ffPreAct, ffPreAct_def]; rfl]
    exact ih fun s hs ↦ hag s (by simp only [Fin.val_castSucc, Fin.val_succ] at *; omega)

private noncomputable def layerMulVecCLM {r c : ℕ} (φ : EuclideanSpace ℝ (Fin c)) :
    EuclideanSpace ℝ (Fin r × Fin c) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun U ↦ matVec (layerToMat U) φ
      map_add' := fun _ _ ↦ by
        ext; simp [Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        ext; simp [Matrix.mulVec, dotProduct, mul_assoc, Finset.mul_sum] }

private noncomputable def outerLinear {r c : ℕ} (φ : EuclideanSpace ℝ (Fin c)) :
    EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r × Fin c) where
  toFun e := matToLayer (vecOuter e φ)
  map_add' _ _ := by ext ⟨_, _⟩; simp [add_mul]
  map_smul' _ _ := by ext ⟨_, _⟩; simp [mul_assoc]

/-- **Lemma 21 (`\label{gd_nn}`, `main.tex`, lines 1130–1163, with `convexHull ℝ`)**: for any
locally Lipschitz activation `σ`, the layerwise Clarke subdifferential of `ffNCF σ X y` with
respect to $\mathbf{W}_l$ lies in the convex hull of $\sum_{i=1}^n \mathbf{e}_i^l
(\phi_i^{l-1})^\top$. -/
theorem lemma_gd_nn_convexHull {m n : ℕ} {σ : ℝ → ℝ} (hσ : LocallyLipschitz σ)
    {dims : Fin (m + 2 + 1) → ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin (dims 0))) (y : EuclideanSpace ℝ (Fin n))
    (W : FFWeights dims) (l : Fin (m + 2)) :
    layerToMat '' VariationalAnalysis.clarkeGradSubdiff
        (layerSubdiffMap σ X y W l) (W.ofLp l) ⊆
      convexHull ℝ
        {G : Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ |
          ∃ e : Fin n → EuclideanSpace ℝ (Fin (dims l.succ)),
            (∀ i : Fin n, e i ∈ backpropVecSet σ W X y i l) ∧
            G = ∑ i : Fin n, vecOuter (e i) (ffHiddenAct σ W (X i) l.castSucc)} := by
  let LS := EuclideanSpace ℝ (Fin (dims l.succ) × Fin (dims l.castSucc))
  let φ₀ : Fin n → EuclideanSpace ℝ (Fin (dims l.castSucc)) :=
    fun i ↦ ffHiddenAct σ W (X i) l.castSucc
  let sampleFn : Fin n → LS → ℝ := fun i U ↦ postMap σ W y i l (layerMulVecCLM (φ₀ i) U)
  have hlayer_eq : layerSubdiffMap σ X y W l = fun U ↦ ∑ i : Fin n, sampleFn i U := by
    funext U; let W_U : FFWeights dims := WithLp.toLp 2 (Function.update W.ofLp l U)
    have hag {s : Fin (m + 2)} (hs : s ≠ l) : W_U.mat s = W.mat s := by
      ext r c; simp [W_U, FFWeights.mat_apply, Function.update_of_ne hs]
    rw [layerSubdiffMap_apply, ffNCF_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← postMap_ffPreAct_eq_mul_ffNet σ W W_U X y i l fun _ h ↦ hag (Fin.ne_of_gt h),
      ffPreAct_def, ffHiddenAct_congr_lt σ W W_U (X i) l.castSucc fun _ h ↦ hag (Fin.ne_of_lt h),
      show W_U.mat l = layerToMat U by ext r c; simp [W_U, FFWeights.mat_apply]]; rfl
  have hsample_sub (i : Fin n) : VariationalAnalysis.clarkeGradSubdiff (sampleFn i) (W.ofLp l) ⊆
      convexHull ℝ {V : LS | ∃ e ∈ backpropVecSet σ W X y i l,
        V = matToLayer (vecOuter e (φ₀ i))} := by
    have hmv0 : layerMulVecCLM (r := dims l.succ) (φ₀ i) (W.ofLp l) = ffPreAct σ W (X i) l := by
      change matVec (layerToMat (W.ofLp l)) (φ₀ i) = _
      rw [show layerToMat (W.ofLp l) = W.mat l from by
        ext r c; exact (FFWeights.mat_apply W l r c).symm, ffPreAct_def]
    refine (clarkeGradSubdiff_comp_linear (locallyLipschitz_postMap hσ W y i l)
      (hmv0 ▸ clarkeGradSubdiff_postMap_subset hσ W X y i l) (adj := outerLinear (φ₀ i))
      fun α U ↦ ?_).trans (convexHull_mono (by rintro _ ⟨e, he, rfl⟩; exact ⟨e, he, rfl⟩))
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, dotProduct, Fintype.sum_prod_type]
    simp only [outerLinear, LinearMap.coe_mk, AddHom.coe_mk, matToLayer_ofLp, vecOuter_apply,
      star_trivial, layerMulVecCLM, LinearMap.coe_toContinuousLinearMap', matVec_ofLp,
      Matrix.mulVec, dotProduct, layerToMat_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun c _ ↦ by ring
  have hsum_sub := clarkeGradSubdiff_finset_sum_subset Finset.univ
    (fun i _ ↦ (locallyLipschitz_postMap hσ W y i l).comp
      (layerMulVecCLM (r := dims l.succ) (φ₀ i)).lipschitzWith.locallyLipschitz)
    fun i _ ↦ hsample_sub i
  let toMatLin : LS →ₗ[ℝ] Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ :=
    { toFun := layerToMat, map_add' := fun _ _ ↦ by ext r c; rfl
      map_smul' := fun _ _ ↦ by ext r c; rfl }
  rintro _ ⟨U, hU, rfl⟩; rw [hlayer_eq] at hU
  have himg : toMatLin U ∈ toMatLin '' convexHull ℝ
      {g : LS | ∃ c : Fin n → LS, (∀ i ∈ Finset.univ, c i ∈
        {V : LS | ∃ e ∈ backpropVecSet σ W X y i l, V = matToLayer (vecOuter e (φ₀ i))}) ∧
        g = ∑ i : Fin n, c i} := ⟨U, hsum_sub hU, rfl⟩
  rw [toMatLin.image_convexHull] at himg
  refine convexHull_mono ?_ himg
  rintro _ ⟨_, ⟨c, hc, rfl⟩, rfl⟩
  choose e he_mem he_eq using fun i : Fin n ↦ hc i (Finset.mem_univ i)
  exact ⟨e, he_mem, by
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
      change layerToMat (c i) = vecOuter (e i) (φ₀ i); rw [he_eq i, layerToMat_matToLayer]⟩

private lemma clarkeGradSubdiff_eq_singleton_deriv {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ) (z : ℝ) :
    VariationalAnalysis.clarkeGradSubdiff σ z = {deriv σ z} := by
  obtain ⟨hdiff, hcont⟩ := contDiff_one_iff_deriv.1 hσ
  refine HasFDerivAt.clarkeGradSubdiff_eq_singleton_of_continuousAt (.of_forall fun y ↦ ?_)
    hcont.continuousAt
  exact (by ext; simp [mul_comm] : ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv σ y) =
    innerSL ℝ (deriv σ y)) ▸ (hdiff y).hasDerivAt.hasFDerivAt

private lemma backpropVecSet_eq_singleton_of_contDiff {m n : ℕ} {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ)
    {dims : Fin (m + 2 + 1) → ℕ} (W : FFWeights dims)
    (X : Fin n → EuclideanSpace ℝ (Fin (dims 0))) (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ∀ l : Fin (m + 2), backpropVecSet σ W X y i l = {smoothBackpropVec σ W X y i l} :=
  fin_rev_ind _ (by simp) fun l₀ ih ↦ by
    rw [backpropVecSet_castSucc, smoothBackpropVec_castSucc, ih]; ext e
    simp only [mem_ofPred_eq, mem_actDiagSet_iff, mem_singleton_iff, exists_eq_left,
      clarkeGradSubdiff_eq_singleton_deriv hσ]
    exact ⟨fun ⟨_, ⟨d, hd, rfl⟩, he⟩ ↦ by rw [he, funext hd],
      by rintro rfl; exact ⟨_, ⟨_, fun _ ↦ rfl, rfl⟩, rfl⟩⟩

/-- **Lemma 21 ($C^1$ exact equality)**: when `ContDiff ℝ 1 σ`, the layerwise Clarke
subdifferential collapses to the singleton layerwise gradient and equals
$\{\sum_{i=1}^n \mathbf{e}_i^l (\phi_i^{l-1})^\top\}$ without taking `convexHull ℝ`. -/
theorem lemma_gd_nn_contDiff {m n : ℕ} {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ)
    {dims : Fin (m + 2 + 1) → ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin (dims 0))) (y : EuclideanSpace ℝ (Fin n))
    (W : FFWeights dims) (l : Fin (m + 2)) :
    layerToMat (gradient (layerSubdiffMap σ X y W l) (W.ofLp l)) =
        ∑ i : Fin n, vecOuter (smoothBackpropVec σ W X y i l)
          (ffHiddenAct σ W (X i) l.castSucc) ∧
      layerToMat '' VariationalAnalysis.clarkeGradSubdiff
          (layerSubdiffMap σ X y W l) (W.ofLp l) =
        {G : Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ |
          ∃ e : Fin n → EuclideanSpace ℝ (Fin (dims l.succ)),
            (∀ i : Fin n, e i ∈ backpropVecSet σ W X y i l) ∧
            G = ∑ i : Fin n, vecOuter (e i) (ffHiddenAct σ W (X i) l.castSucc)} := by
  let emb : EuclideanSpace ℝ (Fin (dims l.succ) × Fin (dims l.castSucc)) →L[ℝ] FFWeights dims :=
    LinearMap.toContinuousLinearMap
      { toFun := fun U ↦ WithLp.toLp 2 (Function.update (fun _ ↦ 0) l U)
        map_add' := fun _ _ ↦ by
          ext s rc; by_cases hs : s = l <;> [ (subst hs; simp); simp [hs] ]
        map_smul' := fun _ _ ↦ by
          ext s rc; by_cases hs : s = l <;> [ (subst hs; simp); simp [hs] ] }
  have hmap_cd : ContDiff ℝ 1 (layerSubdiffMap σ X y W l) := by
    rw [layerSubdiffMap_def,
      show (fun U ↦ ffNCF σ X y (WithLp.toLp 2 (Function.update W.ofLp l U))) =
          fun U ↦ ffNCF σ X y (W + (emb U - emb (W.ofLp l))) from by
        funext U; congr 1; ext s rc
        by_cases hs : s = l <;> [ (subst hs; simp [emb]); simp [emb, hs] ]]
    exact (contDiff_ffNCF hσ X y).comp (contDiff_const.add (emb.contDiff.sub contDiff_const))
  have hcj := clarkeGradSubdiff_eq_singleton_gradient hmap_cd (W.ofLp l)
  have hrhs : {G : Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ |
      ∃ e : Fin n → EuclideanSpace ℝ (Fin (dims l.succ)),
        (∀ i : Fin n, e i ∈ backpropVecSet σ W X y i l) ∧
        G = ∑ i : Fin n, vecOuter (e i) (ffHiddenAct σ W (X i) l.castSucc)} =
      {∑ i : Fin n, vecOuter (smoothBackpropVec σ W X y i l)
        (ffHiddenAct σ W (X i) l.castSucc)} := by
    ext G; simp only [mem_ofPred_eq, backpropVecSet_eq_singleton_of_contDiff hσ, mem_singleton_iff]
    exact ⟨fun ⟨e, he, h⟩ ↦ h.trans (by rw [funext he]),
      by rintro rfl; exact ⟨_, fun _ ↦ rfl, rfl⟩⟩
  have hsub := lemma_gd_nn_convexHull hσ.locallyLipschitz X y W l
  rw [hcj, image_singleton, hrhs, convexHull_singleton, singleton_subset_iff] at hsub
  exact ⟨hsub, by rw [hcj, image_singleton, hrhs, hsub]⟩

/-- **Counterexample to un-convexified Lemma 21**: in a $3$-layer ReLU network
(`dims = ![1, 2, 2, 1]`, `dims (Fin.last 3) = 1`, `‖W‖ ^ 2 = 1`), there exists an input-layer
Clarke subgradient of `ffNCF (leakyReLU 0) X y` at `W` that does not belong to the un-convexified
set $\sum_{i=1}^n \mathbf{e}_i^1 (\phi_i^0)^\top$. -/
theorem gd_nn_without_convexHull_counterexample :
    ∃ (dims : Fin (1 + 2 + 1) → ℕ) (X : Fin 1 → EuclideanSpace ℝ (Fin (dims 0)))
      (y : EuclideanSpace ℝ (Fin 1)) (W : FFWeights dims)
      (G : EuclideanSpace ℝ (Fin (dims (0 : Fin 3).succ) × Fin (dims (0 : Fin 3).castSucc))),
      dims (Fin.last 3) = 1 ∧ ‖W‖ ^ 2 = 1 ∧
      G ∈ VariationalAnalysis.clarkeGradSubdiff (layerSubdiffMap (leakyReLU 0) X y W 0)
        (W.ofLp 0) ∧
      layerToMat G ∉
        {M : Matrix (Fin (dims (0 : Fin 3).succ)) (Fin (dims (0 : Fin 3).castSucc)) ℝ |
          ∃ e : Fin 1 → EuclideanSpace ℝ (Fin (dims (0 : Fin 3).succ)),
            (∀ i : Fin 1, e i ∈ backpropVecSet (leakyReLU 0) W X y i 0) ∧
            M = ∑ i : Fin 1, vecOuter (e i) (ffHiddenAct (leakyReLU 0) W (X i) 0)} := by
  let dims : Fin 4 → ℕ := ![1, 2, 2, 1]
  let X : Fin 1 → EuclideanSpace ℝ (Fin (dims 0)) := fun _ ↦ WithLp.toLp 2 fun _ ↦ 1
  let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 9
  let Wmats : ∀ l : Fin 3, Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => Matrix.of fun r c ↦ if r.1 = c.1 then (1 / 6 : ℝ) else -(1 / 6 : ℝ)
    | ⟨2, _⟩ => Matrix.of fun _ _ ↦ (2 / 3 : ℝ)
  let W : FFWeights dims := FFWeights.ofMat Wmats
  let LS := EuclideanSpace ℝ (Fin (dims (0 : Fin 3).succ) × Fin (dims (0 : Fin 3).castSucc))
  let r0 : Fin (dims (0 : Fin 3).succ) := ⟨0, by decide⟩
  let r1 : Fin (dims (0 : Fin 3).succ) := ⟨1, by decide⟩
  let c0 : Fin (dims (0 : Fin 3).castSucc) := ⟨0, by decide⟩
  let G₁ : LS := WithLp.toLp 2 fun rc ↦ if rc.1 = r0 then 1 else 0
  let G₂ : LS := WithLp.toLp 2 fun rc ↦ if rc.1 = r0 then 0 else 1
  let G : LS := (1 / 2 : ℝ) • G₁ + (1 / 2 : ℝ) • G₂
  have hr_ne : r1 ≠ r0 := by decide
  refine ⟨dims, X, y, W, G, rfl, ?_, ?_, ?_⟩
  · rw [FFWeights.norm_sq_eq, Fin.sum_univ_three, FFWeights.mat_ofMat, FFWeights.mat_ofMat,
      FFWeights.mat_ofMat]
    have h0 : (∑ r, ∑ c, (Wmats 0 r c) ^ 2) = 0 := by simp [Wmats]
    have h1 : (∑ r, ∑ c, (Wmats 1 r c) ^ 2) = 1 / 9 := by
      rw [fin_sum_two_of (by decide), fin_sum_two_of (by decide), fin_sum_two_of (by decide)]
      simp only [Wmats, Matrix.of_apply]; norm_num
    have h2 : (∑ r, ∑ c, (Wmats 2 r c) ^ 2) = 8 / 9 := by
      rw [fin_sum_one_of (by decide), fin_sum_two_of (by decide)]
      simp only [Wmats, Matrix.of_apply]; norm_num
    change (∑ r, ∑ c, (Wmats 0 r c) ^ 2) + (∑ r, ∑ c, (Wmats 1 r c) ^ 2) +
      (∑ r, ∑ c, (Wmats 2 r c) ^ 2) = 1
    rw [h0, h1, h2]; norm_num
  · have hmap_eval (U : LS) : layerSubdiffMap (leakyReLU 0) X y W 0 U =
        |max (U.ofLp (r0, c0)) 0 - max (U.ofLp (r1, c0)) 0| := by
      let W_U : FFWeights dims := WithLp.toLp 2 (Function.update W.ofLp 0 U)
      have hmU (s : Fin 3) (hs : s ≠ 0) : W_U.mat s = Wmats s := by
        ext r c; rw [FFWeights.mat_apply]
        change (Function.update W.ofLp 0 U s).ofLp (r, c) = _
        rw [Function.update_of_ne hs, ← FFWeights.mat_apply W s r c, FFWeights.mat_ofMat]
      have hact1 (r : Fin (dims (0 : Fin 3).succ)) :
          (ffHiddenAct (leakyReLU 0) W_U (X 0) 1).ofLp r = max (U.ofLp (r, c0)) 0 := by
        change (ffHiddenAct (leakyReLU 0) W_U (X 0) (0 : Fin 3).succ).ofLp r = _
        rw [ffHiddenAct_succ, vecMap_ofLp, matVec_ofLp,
          show (ffHiddenAct (leakyReLU 0) W_U (X 0) (0 : Fin 3).castSucc).ofLp = (X 0).ofLp by
            simp [Fin.castSucc_zero],
          Matrix.mulVec, dotProduct, fin_sum_one_of (by decide),
          show W_U.mat 0 r ⟨0, by decide⟩ = U.ofLp (r, c0) by rw [FFWeights.mat_apply]; rfl,
          show (X 0).ofLp ⟨0, by decide⟩ = 1 from rfl, mul_one, leakyReLU_apply, zero_mul]
      have hact2 (j : Fin (dims (1 : Fin 3).succ)) :
          (ffHiddenAct (leakyReLU 0) W_U (X 0) 2).ofLp j =
          max ((1 / 6 : ℝ) * (if j.1 = 0 then max (U.ofLp (r0, c0)) 0 - max (U.ofLp (r1, c0)) 0
            else max (U.ofLp (r1, c0)) 0 - max (U.ofLp (r0, c0)) 0)) 0 := by
        change (ffHiddenAct (leakyReLU 0) W_U (X 0) (1 : Fin 3).succ).ofLp j = _
        rw [ffHiddenAct_succ, vecMap_ofLp, matVec_ofLp, hmU 1 (by decide), Matrix.mulVec,
          dotProduct, fin_sum_two_of (by decide)]
        change leakyReLU 0 (Wmats 1 j ⟨0, by decide⟩ *
            (ffHiddenAct (leakyReLU 0) W_U (X 0) 1).ofLp ⟨0, by decide⟩ +
          Wmats 1 j ⟨1, by decide⟩ *
            (ffHiddenAct (leakyReLU 0) W_U (X 0) 1).ofLp ⟨1, by decide⟩) = _
        rw [show (⟨0, by decide⟩ : Fin (dims 1)) = r0 from rfl,
          show (⟨1, by decide⟩ : Fin (dims 1)) = r1 from rfl, hact1 r0, hact1 r1,
          leakyReLU_apply, zero_mul]
        fin_cases j <;> simp [Wmats, r0, r1] <;> congr 1 <;> ring
      rw [layerSubdiffMap_apply, ffNCF_apply, Fin.sum_univ_one, show y.ofLp 0 = 9 from rfl,
        ffNet_succ]
      change 9 * ∑ r, (ffPreAct (leakyReLU 0) W_U (X 0) 2).ofLp r = _
      rw [fin_sum_one_of (by decide), ffPreAct_def, matVec_ofLp, hmU 2 (by decide), Matrix.mulVec,
        dotProduct, fin_sum_two_of (by decide)]
      change 9 * (Wmats 2 ⟨0, by decide⟩ ⟨0, by decide⟩ *
          (ffHiddenAct (leakyReLU 0) W_U (X 0) 2).ofLp ⟨0, by decide⟩ +
        Wmats 2 ⟨0, by decide⟩ ⟨1, by decide⟩ *
          (ffHiddenAct (leakyReLU 0) W_U (X 0) 2).ofLp ⟨1, by decide⟩) = _
      rw [hact2 ⟨0, by decide⟩, hact2 ⟨1, by decide⟩]
      simp only [Wmats, Matrix.of_apply, (by decide : ¬ (1 : ℕ) = 0), ite_true, ite_false]
      set Δ := max (U.ofLp (r0, c0)) 0 - max (U.ofLp (r1, c0)) 0
      rw [show max (U.ofLp (r1, c0)) 0 - max (U.ofLp (r0, c0)) 0 = -Δ by ring]
      rcases le_total 0 Δ with hΔ | hΔ
      · rw [max_eq_left (by linarith), max_eq_right (by linarith), abs_of_nonneg hΔ]; ring
      · rw [max_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonpos hΔ]; ring
    rw [show W.ofLp 0 = 0 from by
      ext ⟨r, c⟩; change (W.ofLp 0).ofLp (r, c) = 0
      rw [← FFWeights.mat_apply W 0 r c, FFWeights.mat_ofMat]; rfl]
    let f : LS → ℝ := layerSubdiffMap (leakyReLU 0) X y W 0
    have hf_lip : VariationalAnalysis.IsLocallyLipschitzAt f 0 :=
      VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 (by
        have habs : LocallyLipschitz (fun t : ℝ ↦ |t|) :=
          (LipschitzWith.of_le_add_mul 1 fun a b ↦ by
            rw [NNReal.coe_one, one_mul, Real.dist_eq]
            linarith [abs_sub_abs_le_abs_sub a b, le_abs_self (|a| - |b|)]).locallyLipschitz
        have hl (r' : Fin (dims (0 : Fin 3).succ)) :
            LocallyLipschitz (fun U : LS ↦ max (U.ofLp (r', c0)) 0) :=
          (show (fun U : LS ↦ max (U.ofLp (r', c0)) 0) =
              leakyReLU 0 ∘ coordCLM (r', c0) from
            funext fun U ↦ by simp [leakyReLU_apply]) ▸
            (locallyLipschitz_leakyReLU 0).comp
              (coordCLM (r', c0)).lipschitzWith.locallyLipschitz
        rw [show f = fun U : LS ↦ |max (U.ofLp (r0, c0)) 0 - max (U.ofLp (r1, c0)) 0| from
          funext hmap_eval]
        exact habs.comp ((hl r0).sub (hl r1))) 0
    have hinner (G' U : LS) : innerSL ℝ G' U =
        G'.ofLp (r0, c0) * U.ofLp (r0, c0) + G'.ofLp (r1, c0) * U.ofLp (r1, c0) := by
      change ⟪G', U⟫_ℝ = _
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type,
        fin_sum_two_of (by decide), fin_sum_one_of (by decide), fin_sum_one_of (by decide)]
      simp only [star_trivial]; rw [mul_comm (U.ofLp _), mul_comm (U.ofLp _)]
    have hbranch (G' H' : LS) (rA rB : Fin (dims (0 : Fin 3).succ)) (hrA : G'.ofLp (rA, c0) = 1)
        (hrB : G'.ofLp (rB, c0) = 0) (hrA' : H'.ofLp (rA, c0) = 0) (hrB' : H'.ofLp (rB, c0) = 1)
        (hlin : ∀ U : LS, 0 < U.ofLp (rA, c0) → U.ofLp (rB, c0) < 0 → f U = innerSL ℝ G' U) :
        G' ∈ VariationalAnalysis.clarkeGradSubdiff f 0 :=
      VariationalAnalysis.mem_clarkeGradSubdiff_of_tendsto hf_lip
        (u := fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ • (G' - H')) (g := fun _ ↦ G')
        (by simpa [one_div] using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul
          (tendsto_const_nhds (x := G' - H'))))
        tendsto_const_nhds (.of_forall fun k ↦ by
          have hSopen : IsOpen {U : LS | 0 < U.ofLp (rA, c0) ∧ U.ofLp (rB, c0) < 0} :=
            (isOpen_Ioi.preimage (coordCLM (rA, c0)).continuous).inter
              (isOpen_Iio.preimage (coordCLM (rB, c0)).continuous)
          have hSmem : ((k : ℝ) + 1)⁻¹ • (G' - H') ∈
              {U : LS | 0 < U.ofLp (rA, c0) ∧ U.ofLp (rB, c0) < 0} := by
            have hk : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
            exact ⟨by
                change 0 < ((k : ℝ) + 1)⁻¹ * (G'.ofLp _ - H'.ofLp _)
                rw [hrA, hrA']; linarith,
              by
                change ((k : ℝ) + 1)⁻¹ * (G'.ofLp _ - H'.ofLp _) < 0
                rw [hrB, hrB']; linarith⟩
          rw [clarkeGradSubdiff_congr (Filter.eventually_iff_exists_mem.2
              ⟨_, hSopen.mem_nhds hSmem, fun U ⟨hA, hB⟩ ↦ hlin U hA hB⟩),
            (innerSL ℝ G').hasStrictFDerivAt.clarkeGradSubdiff_eq_singleton]; rfl)
    have hG1 := hbranch G₁ G₂ r0 r1 (by simp [G₁]) (by simp [G₁, hr_ne]) (by simp [G₂])
      (by simp [G₂, hr_ne]) fun U h0 h1 ↦ by
        dsimp only [f]; rw [hmap_eval U, hinner, max_eq_left h0.le, max_eq_right h1.le,
          sub_zero, abs_of_pos h0]; simp [G₁, hr_ne]
    have hG2 := hbranch G₂ G₁ r1 r0 (by simp [G₂, hr_ne]) (by simp [G₂]) (by simp [G₁, hr_ne])
      (by simp [G₁]) fun U h1 h0 ↦ by
        dsimp only [f]; rw [hmap_eval U, hinner, max_eq_right h0.le, max_eq_left h1.le,
          zero_sub, abs_neg, abs_of_pos h1]; simp [G₂, hr_ne]
    exact (VariationalAnalysis.convex_clarkeGradSubdiff f 0) hG1 hG2
      (by norm_num) (by norm_num) (by norm_num)
  · rintro ⟨e, he, hM⟩
    have hrelu_nn : ∀ d ∈ VariationalAnalysis.clarkeGradSubdiff (leakyReLU 0) 0,
        0 ≤ d := fun d hd ↦ by
      have hconv : ConvexOn ℝ Set.univ (leakyReLU 0) :=
        ⟨convex_univ, fun a _ b _ s t hs ht _ ↦ by
          simpa [leakyReLU_apply, zero_mul, smul_eq_mul] using max_le
            (add_le_add (mul_le_mul_of_nonneg_left (le_max_left a 0) hs)
              (mul_le_mul_of_nonneg_left (le_max_left b 0) ht)) (by positivity)⟩
      rw [VariationalAnalysis.clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn hconv
        (locallyLipschitz_leakyReLU 0).continuous.continuousAt] at hd
      have hm1 := hd (-1); simp only [leakyReLU_apply, mul_zero, max_self, zero_add, sub_zero,
        Real.inner_apply, mul_neg, mul_one, neg_zero] at hm1
      linarith [hm1, show max (-1 : ℝ) 0 = 0 by norm_num]
    have he0 := he 0
    change e 0 ∈ backpropVecSet (leakyReLU 0) W X y 0 (0 : Fin 2).castSucc at he0
    rw [backpropVecSet_castSucc] at he0
    obtain ⟨A₀, ⟨d₀, hd₀, hA₀⟩, e₁, _, he_eq⟩ := he0; subst hA₀
    have hpre0 : ffPreAct (leakyReLU 0) W (X 0) (0 : Fin 2).castSucc = 0 := by
      rw [ffPreAct_def]; change matVec (W.mat 0) _ = 0
      rw [FFWeights.mat_ofMat Wmats 0]; ext j; simp [Wmats]
    rw [hpre0] at hd₀
    rw [show W.mat (0 : Fin 2).succ = Wmats 1 from FFWeights.mat_ofMat Wmats 1] at he_eq
    let j0 : Fin (dims (1 : Fin 3).succ) := ⟨0, by decide⟩
    let j1 : Fin (dims (1 : Fin 3).succ) := ⟨1, by decide⟩
    let s : ℝ := (1 / 6 : ℝ) * (e₁.ofLp j0 - e₁.ofLp j1)
    have hM_eval (r : Fin (dims (0 : Fin 3).succ)) : layerToMat G r c0 = (e 0).ofLp r := by
      rw [hM, Fin.sum_univ_one, vecOuter_apply, ffHiddenAct_zero,
        show (X 0).ofLp c0 = 1 from rfl, mul_one]
    have he0_eq (r : Fin (dims (0 : Fin 3).succ)) : (e 0).ofLp r =
        d₀ r * (Wmats 1 j0 r * e₁.ofLp j0 + Wmats 1 j1 r * e₁.ofLp j1) := by
      rw [he_eq, matVec_ofLp, Matrix.mulVec_diagonal]
      simp only [matVec_ofLp, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      congr 1; exact fin_sum_two_of (by decide) fun j ↦ Wmats 1 j r * e₁.ofLp j
    have hM_r0 : layerToMat G r0 c0 = d₀ r0 * s := by
      rw [hM_eval r0, he0_eq r0]
      change _ = d₀ r0 * ((1 / 6 : ℝ) * (e₁.ofLp j0 - e₁.ofLp j1))
      rw [show Wmats 1 j0 r0 = 1 / 6 from rfl, show Wmats 1 j1 r0 = -(1 / 6) from rfl]; ring
    have hM_r1 : layerToMat G r1 c0 = -(d₀ r1 * s) := by
      rw [hM_eval r1, he0_eq r1]
      change _ = -(d₀ r1 * ((1 / 6 : ℝ) * (e₁.ofLp j0 - e₁.ofLp j1)))
      rw [show Wmats 1 j0 r1 = -(1 / 6) from rfl, show Wmats 1 j1 r1 = 1 / 6 from rfl]; ring
    have hG_00 : layerToMat G r0 c0 = 1 / 2 := by
      change (1 / 2 : ℝ) * G₁.ofLp (r0, c0) + (1 / 2 : ℝ) * G₂.ofLp (r0, c0) = 1 / 2; simp [G₁, G₂]
    have hG_10 : layerToMat G r1 c0 = 1 / 2 := by
      change (1 / 2 : ℝ) * G₁.ofLp (r1, c0) + (1 / 2 : ℝ) * G₂.ofLp (r1, c0) = 1 / 2
      simp [G₁, G₂, hr_ne]
    have hprod_pos : (0 : ℝ) < layerToMat G r0 c0 * layerToMat G r1 c0 := by
      rw [hG_00, hG_10]; norm_num
    have hprod_nonpos : layerToMat G r0 c0 * layerToMat G r1 c0 ≤ 0 := by
      rw [hM_r0, hM_r1]
      linarith [mul_nonneg (mul_nonneg (hrelu_nn _ (hd₀ r0)) (hrelu_nn _ (hd₀ r1))) (sq_nonneg s)]
    linarith

end Papers.arxiv_2403_08121
