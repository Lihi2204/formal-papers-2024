module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Pasupathi, "Box dimension of fractal
   functions on attractors", arXiv:2410.03144 (v1), https://arxiv.org/abs/2410.03144. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03144.CubeBounds

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Box-Dimension Bounds on the Sierpiński Gasket (Theorem 4.3)

This module formalizes Theorem 4.3 (`\label{2101t1}`) of R. Pasupathi, *"Box dimension of fractal
functions on attractors"* (`arXiv:2410.03144v1`), under standard Lean axioms, together with a
concrete non-degenerate joint-satisfiability instantiation on `sierpinskiGasket`.

## Main declarations

- `Papers.«arxiv-2410.03144».lowerBoxDim_sierpinskiGasket_fifGraph_ge_of_noncollinear_affine0`,
  `Papers.«arxiv-2410.03144».lowerBoxDim_sierpinskiGasket_fifGraph_ge_of_noncollinear_concave0`,
  `Papers.«arxiv-2410.03144».lowerBoxDim_sierpinskiGasket_fifGraph_ge_of_noncollinear_convex0`,
  `Papers.«arxiv-2410.03144».hasBoxDim_sierpinskiGasket_fifGraph_of_gt`,
  `Papers.«arxiv-2410.03144».hasBoxDim_sierpinskiGasket_fifGraph_of_le_one`:
  Theorem 4.3 (`\label{2101t1}`) lower box-dimension bounds and exact box dimension for fractal
  interpolation functions on the Sierpiński Gasket at refinement level $n \ge 1$.
- `Papers.«arxiv-2410.03144»` specializations for `fractalInterpFun`
  (`lowerBoxDim_sierpinskiGasket_fractalInterpFun_ge_of_noncollinear_{affine0,concave0,convex0}`,
  `hasBoxDim_sierpinskiGasket_fractalInterpFun_of_gt`,
  `hasBoxDim_sierpinskiGasket_fractalInterpFun_of_le_one`).
- `Papers.«arxiv-2410.03144».exists_sierpinskiGasket_fif_hasBoxDim`: concrete non-degenerate
  joint-satisfiability instantiation on `sierpinskiGasket stdEquilateralVertices`.

## Source correspondence

- `arXiv:2410.03144v1`, Section 4, Theorem 4.3 (`\label{2101t1}`, `boxdimfifa.tex`, lines 506–538):
  `lowerBoxDim_sierpinskiGasket_fifGraph_ge_of_noncollinear_affine0`,
  `lowerBoxDim_sierpinskiGasket_fifGraph_ge_of_noncollinear_concave0`,
  `lowerBoxDim_sierpinskiGasket_fifGraph_ge_of_noncollinear_convex0`,
  `hasBoxDim_sierpinskiGasket_fifGraph_of_gt`,
  `hasBoxDim_sierpinskiGasket_fifGraph_of_le_one`, and `fractalInterpFun` specializations.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2410_03144

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

section Theorem43

private def flattenSierpinskiWord {n : ℕ} (W : Dynamics.Word (IteratedWord (Fin 3) n)) :
    Dynamics.Word (Fin 3) :=
  (W.map List.ofFn).flatten

private lemma length_flattenSierpinskiWord {n : ℕ}
    (W : Dynamics.Word (IteratedWord (Fin 3) n)) :
    (flattenSierpinskiWord W).length = n * W.length := by
  induction W with
  | nil => simp [flattenSierpinskiWord]
  | cons w W ih =>
    simp only [flattenSierpinskiWord, List.map_cons, List.flatten_cons, List.length_append,
      List.length_ofFn, List.length_cons] at ih ⊢
    rw [ih, Nat.mul_add, mul_one, Nat.add_comm]

private lemma wordMap_iteratedSierpinski_eq_flatten {v : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    {n : ℕ} (W : Dynamics.Word (IteratedWord (Fin 3) n)) :
    Dynamics.wordMap (iteratedWordIFS (sierpinskiMap v) n) W =
      Dynamics.wordMap (sierpinskiMap v) (flattenSierpinskiWord W) := by
  induction W with
  | nil => rfl
  | cons w W ih =>
    rw [Dynamics.wordMap_cons, ih, iteratedWordIFS_def, ← Dynamics.wordMap_append]
    rfl

private lemma flattenSierpinskiWord_injOn {n : ℕ} (k : ℕ) :
    Set.InjOn (flattenSierpinskiWord (n := n))
      (Dynamics.wordsOfLengthFinset (IteratedWord (Fin 3) n) k :
        Set (Dynamics.Word (IteratedWord (Fin 3) n))) := by
  induction k with
  | zero =>
    intro W₁ hW₁ W₂ hW₂ _
    have h1 : W₁ = [] := List.length_eq_zero_iff.mp
      (Dynamics.mem_wordsOfLengthFinset_iff.mp (Finset.mem_coe.mp hW₁))
    have h2 : W₂ = [] := List.length_eq_zero_iff.mp
      (Dynamics.mem_wordsOfLengthFinset_iff.mp (Finset.mem_coe.mp hW₂))
    exact h1.trans h2.symm
  | succ k ih =>
    intro W₁ hW₁ W₂ hW₂ heq
    have hl₁ : W₁.length = k + 1 :=
      Dynamics.mem_wordsOfLengthFinset_iff.mp (Finset.mem_coe.mp hW₁)
    have hl₂ : W₂.length = k + 1 :=
      Dynamics.mem_wordsOfLengthFinset_iff.mp (Finset.mem_coe.mp hW₂)
    cases W₁ with
    | nil => simp at hl₁
    | cons w₁ U₁ =>
      cases W₂ with
      | nil => simp at hl₂
      | cons w₂ U₂ =>
        simp only [flattenSierpinskiWord, List.map_cons, List.flatten_cons] at heq
        have hinj := List.append_inj heq (by simp)
        have hw : w₁ = w₂ := List.ofFn_injective hinj.1
        have hU : U₁ = U₂ := ih
          (Finset.mem_coe.mpr (Dynamics.mem_wordsOfLengthFinset_iff.mpr (Nat.succ.inj hl₁)))
          (Finset.mem_coe.mpr (Dynamics.mem_wordsOfLengthFinset_iff.mpr (Nat.succ.inj hl₂)))
          hinj.2
        rw [hw, hU]

/-- Each $n$-step iterated Sierpiński map ($n \ge 1$) is a similarity with ratio $(1/2)^n$. -/
lemma isSimilarityWith_iteratedSierpinskiMap (v : Fin 3 → EuclideanSpace ℝ (Fin 2))
    {n : ℕ} (hn : 1 ≤ n) (w : IteratedWord (Fin 3) n) :
    IsSimilarityWith ((1 / 2 : ℝ) ^ n) (iteratedWordIFS (sierpinskiMap v) n w) := by
  refine ⟨by positivity, pow_lt_one₀ (by norm_num) (by norm_num) (by omega), fun x y ↦ ?_⟩
  rw [iteratedWordIFS_apply, iteratedWordIFS_apply, dist_wordMap_sierpinskiMap, List.length_ofFn]

private lemma isContractionWith_iteratedSierpinskiMap (v : Fin 3 → EuclideanSpace ℝ (Fin 2))
    {n : ℕ} (hn : 1 ≤ n) (w : IteratedWord (Fin 3) n) :
    IsContractionWith ((1 / 2 : ℝ) ^ n) (iteratedWordIFS (sierpinskiMap v) n w) :=
  have hs := isSimilarityWith_iteratedSierpinskiMap v hn w
  ⟨hs.1, hs.2.1, fun x y ↦ (hs.2.2 x y).le⟩

/-- Each $n$-step iterated Sierpiński map ($n \ge 1$) is injective on $\mathbb{R}^2$. -/
lemma injective_iteratedSierpinskiMap (v : Fin 3 → EuclideanSpace ℝ (Fin 2))
    {n : ℕ} (hn : 1 ≤ n) (w : IteratedWord (Fin 3) n) :
    Function.Injective (iteratedWordIFS (sierpinskiMap v) n w) := by
  have hs := isSimilarityWith_iteratedSierpinskiMap v hn w
  intro x y hxy
  have hd : (1 / 2 : ℝ) ^ n * dist x y = 0 := by rw [← hs.2.2 x y, hxy, dist_self]
  exact dist_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left (by positivity))

private lemma ifsLambda_iteratedSierpinski (n : ℕ) :
    ifsLambda (fun _ : IteratedWord (Fin 3) n ↦ (1 / 2 : ℝ) ^ n) = (2 : ℝ) ^ n := by
  have hmax : ifsMaxRatio (fun _ : IteratedWord (Fin 3) n ↦ (1 / 2 : ℝ) ^ n) =
      (1 / 2 : ℝ) ^ n := by
    refine le_antisymm ?_ ?_
    · rw [ifsMaxRatio_def, Finset.sup'_le_iff]; intro _ _; exact le_rfl
    · exact le_ifsMaxRatio (fun _ : IteratedWord (Fin 3) n ↦ (1 / 2 : ℝ) ^ n) (fun _ ↦ 0)
  rw [ifsLambda_def, hmax, one_div, inv_pow, inv_inv]

private lemma lowerBoxDim_sierpinskiGasket_ge_of_wordProd_osc {n : ℕ} (hn : 1 ≤ n)
    {v : Fin 3 → EuclideanSpace ℝ (Fin 2)} (hv : IsEquilateralTriangle v)
    {fStar : C(sierpinskiGasket v, ℝ)} {wt : IteratedWord (Fin 3) n → ℝ}
    {L : ℝ} (hL : L ≠ 0) (hγ_ne : (∑ w : IteratedWord (Fin 3) n, wt w) ≠ 0)
    (hwt_nn : ∀ w : IteratedWord (Fin 3) n, 0 ≤ wt w)
    (hosc : ∀ W : Dynamics.Word (IteratedWord (Fin 3) n),
      Dynamics.wordProd wt W * |L| ≤
        oscOnPiece (sierpinskiGasket v) (iteratedWordIFS (sierpinskiMap v) n) W fStar) :
    ENNReal.ofReal (1 + Real.logb ((2 : ℝ) ^ n) (∑ w : IteratedWord (Fin 3) n, wt w)) ≤
      Metric.lowerBoxDim (graphOf fStar) := by
  classical
  let F : Set (EuclideanSpace ℝ (Fin 3)) := graphSpaceIsometryEquiv 2 '' graphOf fStar
  have hF_ne : F.Nonempty := (nonempty_graphOf fStar (nonempty_sierpinskiGasket v)).image _
  have hF_bdd : Bornology.IsBounded F :=
    ((isCompact_graphOf (isCompact_sierpinskiGasket v) fStar.continuous).image
      (graphSpaceIsometryEquiv 2).continuous).isBounded
  let D : ℝ := Metric.diam (sierpinskiGasket v)
  have hD_pos : 0 < D := diam_sierpinskiGasket_pos hv
  have h2n_gt1 : (1 : ℝ) < (2 : ℝ) ^ n := one_lt_pow₀ one_lt_two (by omega)
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := zero_lt_one.trans h2n_gt1
  obtain ⟨M, hM1, hM_ov⟩ := exists_sierpinskiCell_overlap_bound hv (Real.sqrt 2)
  have hγ_pos : 0 < ∑ w : IteratedWord (Fin 3) n, wt w :=
    lt_of_le_of_ne (Finset.sum_nonneg fun w _ ↦ hwt_nn w) hγ_ne.symm
  have hC₁_pos : 0 < |L| / ((M : ℝ) * D) := by positivity
  rw [← lowerBoxDim_image_graphSpaceIsometryEquiv 2 (graphOf fStar)]
  refine ofReal_one_add_logb_le_lowerBoxDim_of_pow_bound hF_ne hF_bdd hD_pos h2n_gt1 hγ_pos
    hC₁_pos fun k ↦ ?_
  let δ : ℝ := D * (((2 : ℝ) ^ n)⁻¹) ^ k
  have hδ : 0 < δ := mul_pos hD_pos (pow_pos (inv_pos.mpr h2n_pos) k)
  have hδ_eq : δ = D / (2 : ℝ) ^ (n * k) := by
    dsimp [δ]; rw [inv_pow, ← pow_mul, div_eq_mul_inv]
  obtain ⟨C, hC_card, hC_cov⟩ := exists_finset_card_eq_axisBoxCoverNumber hδ hF_bdd
  let Wk := Dynamics.wordsOfLengthFinset (IteratedWord (Fin 3) n) k
  let Cw : Dynamics.Word (IteratedWord (Fin 3) n) → Finset (Fin 3 → ℝ) := fun W ↦
    C.filter fun a ↦ ∃ x ∈ ifsCellSub (sierpinskiGasket v)
      (iteratedWordIFS (sierpinskiMap v) n) W,
      ∀ j : Fin 2, x.1 j ∈ Icc (a j.castSucc) (a j.castSucc + δ)
  let Sw : (Fin 3 → ℝ) → Finset (Dynamics.Word (IteratedWord (Fin 3) n)) := fun a ↦
    Wk.filter fun W ↦ ∃ x ∈ ifsCellSub (sierpinskiGasket v)
      (iteratedWordIFS (sierpinskiMap v) n) W,
      ∀ j : Fin 2, x.1 j ∈ Icc (a j.castSucc) (a j.castSucc + δ)
  have hdouble : ∑ W ∈ Wk, (Cw W).card = ∑ a ∈ C, (Sw a).card := by
    dsimp only [Cw, Sw]; simp only [Finset.card_filter]; rw [Finset.sum_comm]
  have hSw_le : ∀ a ∈ C, (Sw a).card ≤ M := fun a _ ↦ by
    let xa : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun j : Fin 2 ↦ a j.castSucc
    let T := @Finset.filter _ (fun u ↦
      (Dynamics.ifsCell (sierpinskiMap v) (sierpinskiGasket v) u ∩
        Metric.closedBall xa (Real.sqrt 2 * (D / (2 : ℝ) ^ (n * k)))).Nonempty)
      (Classical.decPred _) (Dynamics.wordsOfLengthFinset (Fin 3) (n * k))
    have hmaps : (Sw a : Set (Dynamics.Word (IteratedWord (Fin 3) n))).MapsTo
        flattenSierpinskiWord (T : Set (Dynamics.Word (Fin 3))) := fun W hW ↦ by
      rw [Finset.mem_coe] at hW ⊢
      dsimp only [Sw, T] at hW ⊢
      rw [Finset.mem_filter] at hW ⊢
      refine ⟨Dynamics.mem_wordsOfLengthFinset_iff.mpr
        ((length_flattenSierpinskiWord W).trans
          (congr_arg (n * ·) (Dynamics.mem_wordsOfLengthFinset_iff.mp hW.1))), ?_⟩
      rcases hW.2 with ⟨x, hxw, hx_box⟩
      refine ⟨x.1, ?_, ?_⟩
      · have hcell := mem_ifsCellSub_iff.mp hxw
        rwa [Dynamics.ifsCell_def, wordMap_iteratedSierpinski_eq_flatten] at hcell
      · rw [Metric.mem_closedBall]
        have hsq : dist x.1 xa ^ 2 ≤ (Real.sqrt 2 * (D / (2 : ℝ) ^ (n * k))) ^ 2 := by
          rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, mul_pow,
            Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← hδ_eq]
          have h0 : dist (x.1 0) (xa 0) ^ 2 ≤ δ ^ 2 := by
            rw [Real.dist_eq]; have hb := hx_box 0
            have habs : |x.1 0 - xa 0| ≤ δ :=
              abs_sub_le_iff.mpr ⟨by linarith [hb.2], by linarith [hb.1]⟩
            exact pow_le_pow_left₀ (abs_nonneg _) habs 2
          have h1 : dist (x.1 1) (xa 1) ^ 2 ≤ δ ^ 2 := by
            rw [Real.dist_eq]; have hb := hx_box 1
            have habs : |x.1 1 - xa 1| ≤ δ :=
              abs_sub_le_iff.mpr ⟨by linarith [hb.2], by linarith [hb.1]⟩
            exact pow_le_pow_left₀ (abs_nonneg _) habs 2
          linarith
        exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (by positivity))
    have hinj_on : Set.InjOn flattenSierpinskiWord
        (Sw a : Set (Dynamics.Word (IteratedWord (Fin 3) n))) :=
      (flattenSierpinskiWord_injOn k).mono (Finset.coe_subset.mpr (Finset.filter_subset _ Wk))
    exact (Finset.card_le_card_of_injOn flattenSierpinskiWord hmaps hinj_on).trans
      (hM_ov (n * k) xa)
  have hsum_osc : (∑ w : IteratedWord (Fin 3) n, wt w) ^ k * |L| ≤
      ∑ W ∈ Wk, oscOnPiece (sierpinskiGasket v) (iteratedWordIFS (sierpinskiMap v) n) W fStar := by
    rw [← sum_wordsOfLengthFinset_wordProd wt k, Finset.sum_mul]
    exact Finset.sum_le_sum fun W _ ↦ hosc W
  have hcov_iter := iUnion_iteratedWordIFS_eq (iUnion_image_sierpinskiGasket v) n
  have hcont_iter : ∀ w : IteratedWord (Fin 3) n,
      Continuous (iteratedWordIFS (sierpinskiMap v) n w) := fun w ↦
    (isContractionWith_iteratedSierpinskiMap v hn w).continuous
  have hsum_Cw : ∑ W ∈ Wk,
      oscOnPiece (sierpinskiGasket v) (iteratedWordIFS (sierpinskiMap v) n) W fStar ≤
      ((M : ℝ) * (axisBoxCoverNumber δ F : ℝ)) * δ := by
    calc ∑ W ∈ Wk,
          oscOnPiece (sierpinskiGasket v) (iteratedWordIFS (sierpinskiMap v) n) W fStar
        ≤ ∑ W ∈ Wk, ((Cw W).card : ℝ) * δ := Finset.sum_le_sum fun W _ ↦
            oscOnPiece_le_card_mul_of_axisBoxCover (isCompact_sierpinskiGasket v)
              (nonempty_sierpinskiGasket v) (isConnected_sierpinskiGasket v)
              hcont_iter (mapsTo_of_iUnion_image_eq hcov_iter) hδ hC_cov W
      _ = ((∑ W ∈ Wk, (Cw W).card : ℕ) : ℝ) * δ := by rw [← Finset.sum_mul]; norm_cast
      _ = ((∑ a ∈ C, (Sw a).card : ℕ) : ℝ) * δ := by rw [hdouble]
      _ ≤ ((∑ _a ∈ C, M : ℕ) : ℝ) * δ := by gcongr with a ha; exact hSw_le a ha
      _ = ((M : ℝ) * (axisBoxCoverNumber δ F : ℝ)) * δ := by simp [hC_card, mul_comm]
  have hmain : (∑ w : IteratedWord (Fin 3) n, wt w) ^ k * |L| ≤
      ((M : ℝ) * (axisBoxCoverNumber δ F : ℝ)) * (D * (((2 : ℝ) ^ n)⁻¹) ^ k) :=
    hsum_osc.trans hsum_Cw
  have hpos_den : 0 < (M : ℝ) * D := by
    have : 0 < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    positivity
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hpos_den]
  have hpow_inv : (((2 : ℝ) ^ n)⁻¹) ^ k * ((2 : ℝ) ^ n) ^ k = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ h2n_pos.ne', one_pow]
  calc |L| * ((2 : ℝ) ^ n) ^ k * (∑ w : IteratedWord (Fin 3) n, wt w) ^ k
      = ((∑ w : IteratedWord (Fin 3) n, wt w) ^ k * |L|) * ((2 : ℝ) ^ n) ^ k := by ring
    _ ≤ (((M : ℝ) * (axisBoxCoverNumber δ F : ℝ)) * (D * (((2 : ℝ) ^ n)⁻¹) ^ k)) *
          ((2 : ℝ) ^ n) ^ k :=
        mul_le_mul_of_nonneg_right hmain (pow_nonneg h2n_pos.le k)
    _ = (axisBoxCoverNumber δ F : ℝ) * ((M : ℝ) * D) *
          ((((2 : ℝ) ^ n)⁻¹) ^ k * ((2 : ℝ) ^ n) ^ k) := by ring
    _ = (axisBoxCoverNumber δ F : ℝ) * ((M : ℝ) * D) := by rw [hpow_inv, mul_one]

/-- **Theorem 4.3 (Case (i))**: lower box-dimension bound
$1 + \log_{2^n} \gamma_{1, 0} \le \underline{\dim}_{\mathrm{B}}(G_{f^*})$ for a FIF on the
Sierpiński Gasket at refinement level $n \ge 1$ when $\gamma_{1, 0} \ne 0$. -/
theorem lowerBoxDim_sierpinskiGasket_fifGraph_ge_of_noncollinear_affine0 {n : ℕ} (hn : 1 ≤ n)
    {v : Fin 3 → EuclideanSpace ℝ (Fin 2)} (hv : IsEquilateralTriangle v)
    {s q : IteratedWord (Fin 3) n → C(sierpinskiGasket v, ℝ)} {fStar : C(sierpinskiGasket v, ℝ)}
    (hf : ∀ (w : IteratedWord (Fin 3) n) (x : sierpinskiGasket v),
      fStar ⟨iteratedWordIFS (sierpinskiMap v) n w x.1,
        mapsTo_of_iUnion_image_eq
          (iUnion_iteratedWordIFS_eq (iUnion_image_sierpinskiGasket v) n) w x.2⟩ =
        s w x * fStar x + q w x)
    {p : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hpV : ∀ x : sierpinskiGasket v,
      x.1 ∈ Dynamics.ifsVertexSet (sierpinskiMap v) (sierpinskiGasket v)
        (sierpinskiCodingMap v) n → fStar x = p x.1)
    {y₁ y₂ y₃ : sierpinskiGasket v}
    (hy₁V : y₁.1 ∈ Dynamics.ifsVertexSet (sierpinskiMap v) (sierpinskiGasket v)
      (sierpinskiCodingMap v) n)
    (hy₂V : y₂.1 ∈ Dynamics.ifsVertexSet (sierpinskiMap v) (sierpinskiGasket v)
      (sierpinskiCodingMap v) n)
    (hy₃V : y₃.1 ∈ Dynamics.ifsVertexSet (sierpinskiMap v) (sierpinskiGasket v)
      (sierpinskiCodingMap v) n)
    {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hy₃ : y₃.1 = (1 - μ) • y₁.1 + μ • y₂.1)
    (hL : p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1) ≠ 0)
    (hγ : scaleWeightSumAffine0 s q ≠ 0) :
    ENNReal.ofReal (1 + Real.logb ((2 : ℝ) ^ n) (scaleWeightSumAffine0 s q)) ≤
      Metric.lowerBoxDim (graphOf fStar) :=
  lowerBoxDim_sierpinskiGasket_ge_of_wordProd_osc hn hv hL hγ
    (scaleWeightAffine0_nonneg s q)
    (oscOnPiece_fif_ge_of_noncollinear_affine0 (isCompact_sierpinskiGasket v)
      (isSimilarityWith_iteratedSierpinskiMap v hn)
      (mapsTo_of_iUnion_image_eq
        (iUnion_iteratedWordIFS_eq (iUnion_image_sierpinskiGasket v) n))
      hf hμ0 hμ1 hy₃ (hpV y₁ hy₁V) (hpV y₂ hy₂V) (hpV y₃ hy₃V))

/-- **Theorem 4.3 (Case (ii))**: lower box-dimension bound
$1 + \log_{2^n} \gamma_{2, 0} \le \underline{\dim}_{\mathrm{B}}(G_{f^*})$ for a FIF on the
Sierpiński Gasket at refinement level $n \ge 1$ when $L > 0$ and $\gamma_{2, 0} \ne 0$. -/
theorem lowerBoxDim_sierpinskiGasket_fifGraph_ge_of_noncollinear_concave0 {n : ℕ} (hn : 1 ≤ n)
    {v : Fin 3 → EuclideanSpace ℝ (Fin 2)} (hv : IsEquilateralTriangle v)
    {s q : IteratedWord (Fin 3) n → C(sierpinskiGasket v, ℝ)} {fStar : C(sierpinskiGasket v, ℝ)}
    (hf : ∀ (w : IteratedWord (Fin 3) n) (x : sierpinskiGasket v),
      fStar ⟨iteratedWordIFS (sierpinskiMap v) n w x.1,
        mapsTo_of_iUnion_image_eq
          (iUnion_iteratedWordIFS_eq (iUnion_image_sierpinskiGasket v) n) w x.2⟩ =
        s w x * fStar x + q w x)
    {p : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hpV : ∀ x : sierpinskiGasket v,
      x.1 ∈ Dynamics.ifsVertexSet (sierpinskiMap v) (sierpinskiGasket v)
        (sierpinskiCodingMap v) n → fStar x = p x.1)
    {y₁ y₂ y₃ : sierpinskiGasket v}
    (hy₁V : y₁.1 ∈ Dynamics.ifsVertexSet (sierpinskiMap v) (sierpinskiGasket v)
      (sierpinskiCodingMap v) n)
    (hy₂V : y₂.1 ∈ Dynamics.ifsVertexSet (sierpinskiMap v) (sierpinskiGasket v)
      (sierpinskiCodingMap v) n)
    (hy₃V : y₃.1 ∈ Dynamics.ifsVertexSet (sierpinskiMap v) (sierpinskiGasket v)
      (sierpinskiCodingMap v) n)
    {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hy₃ : y₃.1 = (1 - μ) • y₁.1 + μ • y₂.1)
    (hL : 0 < p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1))
    (hγ : scaleWeightSumConcave0 s q ≠ 0) :
    ENNReal.ofReal (1 + Real.logb ((2 : ℝ) ^ n) (scaleWeightSumConcave0 s q)) ≤
      Metric.lowerBoxDim (graphOf fStar) :=
  lowerBoxDim_sierpinskiGasket_ge_of_wordProd_osc hn hv hL.ne' hγ
    (scaleWeightConcave0_nonneg s q) fun W ↦ by
      have h := oscOnPiece_fif_ge_of_noncollinear_concave0 (isCompact_sierpinskiGasket v)
        (isSimilarityWith_iteratedSierpinskiMap v hn)
        (mapsTo_of_iUnion_image_eq
          (iUnion_iteratedWordIFS_eq (iUnion_image_sierpinskiGasket v) n))
        hf hμ0 hμ1 hy₃ (hpV y₁ hy₁V) (hpV y₂ hy₂V) (hpV y₃ hy₃V) W
      rwa [abs_of_pos hL]

/-- **Theorem 4.3 (Case (iii))**: lower box-dimension bound
$1 + \log_{2^n} \gamma_{3, 0} \le \underline{\dim}_{\mathrm{B}}(G_{f^*})$ for a FIF on the
Sierpiński Gasket at refinement level $n \ge 1$ when $L < 0$ and $\gamma_{3, 0} \ne 0$. -/
theorem lowerBoxDim_sierpinskiGasket_fifGraph_ge_of_noncollinear_convex0 {n : ℕ} (hn : 1 ≤ n)
    {v : Fin 3 → EuclideanSpace ℝ (Fin 2)} (hv : IsEquilateralTriangle v)
    {s q : IteratedWord (Fin 3) n → C(sierpinskiGasket v, ℝ)} {fStar : C(sierpinskiGasket v, ℝ)}
    (hf : ∀ (w : IteratedWord (Fin 3) n) (x : sierpinskiGasket v),
      fStar ⟨iteratedWordIFS (sierpinskiMap v) n w x.1,
        mapsTo_of_iUnion_image_eq
          (iUnion_iteratedWordIFS_eq (iUnion_image_sierpinskiGasket v) n) w x.2⟩ =
        s w x * fStar x + q w x)
    {p : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hpV : ∀ x : sierpinskiGasket v,
      x.1 ∈ Dynamics.ifsVertexSet (sierpinskiMap v) (sierpinskiGasket v)
        (sierpinskiCodingMap v) n → fStar x = p x.1)
    {y₁ y₂ y₃ : sierpinskiGasket v}
    (hy₁V : y₁.1 ∈ Dynamics.ifsVertexSet (sierpinskiMap v) (sierpinskiGasket v)
      (sierpinskiCodingMap v) n)
    (hy₂V : y₂.1 ∈ Dynamics.ifsVertexSet (sierpinskiMap v) (sierpinskiGasket v)
      (sierpinskiCodingMap v) n)
    (hy₃V : y₃.1 ∈ Dynamics.ifsVertexSet (sierpinskiMap v) (sierpinskiGasket v)
      (sierpinskiCodingMap v) n)
    {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hy₃ : y₃.1 = (1 - μ) • y₁.1 + μ • y₂.1)
    (hL : p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1) < 0)
    (hγ : scaleWeightSumConvex0 s q ≠ 0) :
    ENNReal.ofReal (1 + Real.logb ((2 : ℝ) ^ n) (scaleWeightSumConvex0 s q)) ≤
      Metric.lowerBoxDim (graphOf fStar) :=
  lowerBoxDim_sierpinskiGasket_ge_of_wordProd_osc hn hv hL.ne hγ
    (scaleWeightConvex0_nonneg s q)
    (oscOnPiece_fif_ge_of_noncollinear_convex0 (isCompact_sierpinskiGasket v)
      (isSimilarityWith_iteratedSierpinskiMap v hn)
      (mapsTo_of_iUnion_image_eq
        (iUnion_iteratedWordIFS_eq (iUnion_image_sierpinskiGasket v) n))
      hf hμ0 hμ1 hy₃ (hpV y₁ hy₁V) (hpV y₂ hy₂V) (hpV y₃ hy₃V) hL)

/-- **Theorem 4.3 (Case (iv), supercritical branch)**: when
$s_i, q_i \in \mathcal{C}^\eta(\mathrm{SG})$ and either $\gamma_{1, 0} = \gamma$, or $L > 0$
and $\gamma_{2, 0} = \gamma$, or $L < 0$ and $\gamma_{3, 0} = \gamma$, if
$\gamma > (3 / 2^{\eta'})^n$ then $\dim_{\mathrm{B}}(G_{f^*}) = 1 + \frac{\log \gamma}{\log(2^n)}$.
-/
theorem hasBoxDim_sierpinskiGasket_fifGraph_of_gt {n : ℕ} (hn : 1 ≤ n)
    {v : Fin 3 → EuclideanSpace ℝ (Fin 2)} (hv : IsEquilateralTriangle v) {η : ℝ}
    {s q : IteratedWord (Fin 3) n → C(sierpinskiGasket v, ℝ)}
    (hs_osc : ∀ w, MemOscSpace (sierpinskiGasket v) (iteratedWordIFS (sierpinskiMap v) n)
      (fun _ ↦ (1 / 2 : ℝ) ^ n) η (s w))
    (hq_osc : ∀ w, MemOscSpace (sierpinskiGasket v) (iteratedWordIFS (sierpinskiMap v) n)
      (fun _ ↦ (1 / 2 : ℝ) ^ n) η (q w))
    {fStar : C(sierpinskiGasket v, ℝ)}
    (hf : ∀ (w : IteratedWord (Fin 3) n) (x : sierpinskiGasket v),
      fStar ⟨iteratedWordIFS (sierpinskiMap v) n w x.1,
        mapsTo_of_iUnion_image_eq
          (iUnion_iteratedWordIFS_eq (iUnion_image_sierpinskiGasket v) n) w x.2⟩ =
        s w x * fStar x + q w x)
    {p : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hpV : ∀ x : sierpinskiGasket v,
      x.1 ∈ Dynamics.ifsVertexSet (sierpinskiMap v) (sierpinskiGasket v)
        (sierpinskiCodingMap v) n → fStar x = p x.1)
    {y₁ y₂ y₃ : sierpinskiGasket v}
    (hy₁V : y₁.1 ∈ Dynamics.ifsVertexSet (sierpinskiMap v) (sierpinskiGasket v)
      (sierpinskiCodingMap v) n)
    (hy₂V : y₂.1 ∈ Dynamics.ifsVertexSet (sierpinskiMap v) (sierpinskiGasket v)
      (sierpinskiCodingMap v) n)
    (hy₃V : y₃.1 ∈ Dynamics.ifsVertexSet (sierpinskiMap v) (sierpinskiGasket v)
      (sierpinskiCodingMap v) n)
    {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hy₃ : y₃.1 = (1 - μ) • y₁.1 + μ • y₂.1)
    (hL_ne : p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1) ≠ 0)
    (hγ_match : scaleWeightSumAffine0 s q = scaleNormSum s ∨
      (0 < p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1) ∧
        scaleWeightSumConcave0 s q = scaleNormSum s) ∨
      (p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1) < 0 ∧
        scaleWeightSumConvex0 s q = scaleNormSum s))
    (hγ_gt : ((3 : ℝ) / (2 : ℝ) ^ (effectiveHolderExp η)) ^ n < scaleNormSum s) :
    HasBoxDim (graphOf fStar) (1 + Real.log (scaleNormSum s) / Real.log ((2 : ℝ) ^ n)) ∧
      boxDim (graphOf fStar) = 1 + Real.log (scaleNormSum s) / Real.log ((2 : ℝ) ^ n) := by
  let r : IteratedWord (Fin 3) n → ℝ := fun _ ↦ (1 / 2 : ℝ) ^ n
  have hr0 : ∀ w, 0 < r w := fun _ ↦ by positivity
  have hr1 : ∀ w, r w < 1 := fun _ ↦ pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hΛ : ifsLambda r = (2 : ℝ) ^ n := ifsLambda_iteratedSierpinski n
  have h2n_gt1 : (1 : ℝ) < (2 : ℝ) ^ n := one_lt_pow₀ one_lt_two (by omega)
  have h2η_le2 : (2 : ℝ) ^ (effectiveHolderExp η) ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le one_le_two (effectiveHolderExp_le_one η)).trans_eq
      (Real.rpow_one 2)
  have hbase_gt1 : 1 < (3 : ℝ) / (2 : ℝ) ^ (effectiveHolderExp η) :=
    (one_lt_div (Real.rpow_pos_of_pos two_pos _)).mpr (by linarith)
  have hγ_gt1 : 1 < scaleNormSum s := (one_lt_pow₀ hbase_gt1 (by omega)).trans hγ_gt
  have hγ_pos : 0 < scaleNormSum s := zero_lt_one.trans hγ_gt1
  have hdiv : (Fintype.card (IteratedWord (Fin 3) n) : ℝ) /
      (ifsLambda r) ^ (effectiveHolderExp η) =
      ((3 : ℝ) / (2 : ℝ) ^ (effectiveHolderExp η)) ^ n := by
    have hcard_n : (Fintype.card (IteratedWord (Fin 3) n) : ℝ) = (3 : ℝ) ^ n := by
      simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    have hden_n : ((2 : ℝ) ^ n) ^ (effectiveHolderExp η) =
        ((2 : ℝ) ^ (effectiveHolderExp η)) ^ n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, mul_comm,
        Real.rpow_mul two_pos.le, Real.rpow_natCast]
    rw [hcard_n, hΛ, hden_n, ← div_pow]
  have hup := upperBoxDim_fifGraph_le_of_gt (isCompact_sierpinskiGasket v)
    (nonempty_sierpinskiGasket v) hr0 hr1 (isContractionWith_iteratedSierpinskiMap v hn)
    (iUnion_iteratedWordIFS_eq (iUnion_image_sierpinskiGasket v) n) hs_osc hq_osc hf
    (by rwa [hdiv])
  rw [hΛ, Real.logb] at hup
  have hlow : ENNReal.ofReal (1 + Real.log (scaleNormSum s) / Real.log ((2 : ℝ) ^ n)) ≤
      Metric.lowerBoxDim (graphOf fStar) := by
    rcases hγ_match with h1 | ⟨hL_pos, h2⟩ | ⟨hL_neg, h3⟩
    · have h := lowerBoxDim_sierpinskiGasket_fifGraph_ge_of_noncollinear_affine0 hn hv hf hpV
        hy₁V hy₂V hy₃V hμ0 hμ1 hy₃ hL_ne (h1.symm ▸ hγ_pos.ne')
      rwa [h1, Real.logb] at h
    · have h := lowerBoxDim_sierpinskiGasket_fifGraph_ge_of_noncollinear_concave0 hn hv hf hpV
        hy₁V hy₂V hy₃V hμ0 hμ1 hy₃ hL_pos (h2.symm ▸ hγ_pos.ne')
      rwa [h2, Real.logb] at h
    · have h := lowerBoxDim_sierpinskiGasket_fifGraph_ge_of_noncollinear_convex0 hn hv hf hpV
        hy₁V hy₂V hy₃V hμ0 hμ1 hy₃ hL_neg (h3.symm ▸ hγ_pos.ne')
      rwa [h3, Real.logb] at h
  have hd_nn : 0 ≤ 1 + Real.log (scaleNormSum s) / Real.log ((2 : ℝ) ^ n) := by
    have := div_nonneg (Real.log_pos hγ_gt1).le (Real.log_pos h2n_gt1).le; linarith
  exact hasBoxDim_of_lower_le_upper hd_nn hlow hup.2.2.1 hup.2.2.2

/-- **Theorem 4.3 (Case (iv), subcritical branch)**: when
$s_i, q_i \in \mathcal{C}^\eta(\mathrm{SG})$, $\gamma \le (3/2)^n$, and $\eta' = 1$,
$\dim_{\mathrm{B}}(G_{f^*}) = \frac{\log 3}{\log 2}$. -/
theorem hasBoxDim_sierpinskiGasket_fifGraph_of_le_one {n : ℕ} (hn : 1 ≤ n)
    {v : Fin 3 → EuclideanSpace ℝ (Fin 2)} (hv : IsEquilateralTriangle v) {η : ℝ}
    {s q : IteratedWord (Fin 3) n → C(sierpinskiGasket v, ℝ)}
    (hs_osc : ∀ w, MemOscSpace (sierpinskiGasket v) (iteratedWordIFS (sierpinskiMap v) n)
      (fun _ ↦ (1 / 2 : ℝ) ^ n) η (s w))
    (hq_osc : ∀ w, MemOscSpace (sierpinskiGasket v) (iteratedWordIFS (sierpinskiMap v) n)
      (fun _ ↦ (1 / 2 : ℝ) ^ n) η (q w))
    {fStar : C(sierpinskiGasket v, ℝ)}
    (hf : ∀ (w : IteratedWord (Fin 3) n) (x : sierpinskiGasket v),
      fStar ⟨iteratedWordIFS (sierpinskiMap v) n w x.1,
        mapsTo_of_iUnion_image_eq
          (iUnion_iteratedWordIFS_eq (iUnion_image_sierpinskiGasket v) n) w x.2⟩ =
        s w x * fStar x + q w x)
    (hη' : effectiveHolderExp η = 1)
    (hγ_le : scaleNormSum s ≤ ((3 : ℝ) / 2) ^ n) :
    HasBoxDim (graphOf fStar) (Real.log 3 / Real.log 2) ∧
      boxDim (graphOf fStar) = Real.log 3 / Real.log 2 := by
  let r : IteratedWord (Fin 3) n → ℝ := fun _ ↦ (1 / 2 : ℝ) ^ n
  have hr0 : ∀ w, 0 < r w := fun _ ↦ by positivity
  have hr1 : ∀ w, r w < 1 := fun _ ↦ pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hΛ : ifsLambda r = (2 : ℝ) ^ n := ifsLambda_iteratedSierpinski n
  have hcard : (Fintype.card (IteratedWord (Fin 3) n) : ℝ) = (3 : ℝ) ^ n := by
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  have hγ_le' : scaleNormSum s ≤
      (Fintype.card (IteratedWord (Fin 3) n) : ℝ) /
        (ifsLambda r) ^ (effectiveHolderExp η) := by
    rw [hcard, hΛ, hη', Real.rpow_one, ← div_pow]; exact hγ_le
  have hup := upperBoxDim_fifGraph_le_of_le (isCompact_sierpinskiGasket v)
    (nonempty_sierpinskiGasket v) hr0 hr1 (isContractionWith_iteratedSierpinskiMap v hn)
    (iUnion_iteratedWordIFS_eq (iUnion_image_sierpinskiGasket v) n) hs_osc hq_osc hf hγ_le'
  have hn_pos : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : 0 < n).ne'
  have hdim_eq : 1 - effectiveHolderExp η +
      Real.logb (ifsLambda r) (Fintype.card (IteratedWord (Fin 3) n) : ℝ) =
      Real.log 3 / Real.log 2 := by
    rw [hη', hΛ, hcard, sub_self, zero_add, Real.logb, Real.log_pow, Real.log_pow,
      mul_div_mul_left _ _ hn_pos]
  rw [hdim_eq] at hup
  have hlow : ENNReal.ofReal (Real.log 3 / Real.log 2) ≤ Metric.lowerBoxDim (graphOf fStar) := by
    rw [← dimH_sierpinskiGasket hv]; exact hup.1.trans hup.2.1
  have hd_nn : 0 ≤ Real.log 3 / Real.log 2 :=
    div_nonneg (Real.log_pos (by norm_num)).le (Real.log_pos one_lt_two).le
  exact hasBoxDim_of_lower_le_upper hd_nn hlow hup.2.2.1 hup.2.2.2

/-- The unique continuous fractal interpolation function $f^* \in C(\mathrm{SG}, \mathbb{R})$ on the
Sierpiński Gasket `sierpinskiGasket v` at level $n \ge 1$ associated to data $p$, scaling maps $s$,
and offsets $q$. -/
noncomputable abbrev gasketFIF {n : ℕ} (hn : 1 ≤ n)
    {v : Fin 3 → EuclideanSpace ℝ (Fin 2)} (hv : IsEquilateralTriangle v)
    {p : EuclideanSpace ℝ (Fin 2) → ℝ}
    {s q : IteratedWord (Fin 3) n → C(sierpinskiGasket v, ℝ)}
    (hjoin : IsJoinUp (sierpinskiGasket v) (iteratedWordIFS (sierpinskiMap v) n)
      (Set.range v) p s q)
    (hs : maxScaleNorm s < 1) : C(sierpinskiGasket v, ℝ) :=
  let K := sierpinskiGasket v
  let l := iteratedWordIFS (sierpinskiMap v) n
  let V₀ := Dynamics.ifsBoundary (sierpinskiMap v) K (sierpinskiCodingMap v)
  let hjoin' : IsJoinUp K l V₀ p s q := by
    have hb : V₀ = Set.range v := ifsBoundary_sierpinskiGasket_eq hv
    simpa only [K, l, hb] using hjoin
  fractalInterpFun
    (iUnion_iteratedWordIFS_eq (isPcfIFS_sierpinskiMap hv).isCodingMap.attractor_eq_iUnion.symm n)
    (fun w' ↦ (isSimilarityWith_iteratedSierpinskiMap v hn w').continuous)
    (fun w' ↦ (injective_iteratedSierpinskiMap v hn w').injOn)
    (isPcfIFS_sierpinskiMap hv).finite_ifsBoundary
    (Dynamics.ifsBoundary_subset (isPcfIFS_sierpinskiMap hv).isCodingMap)
    (by rw [interpNodes_iteratedWordIFS_eq_ifsVertexSet]
        exact Dynamics.monotone_ifsVertexSet (isPcfIFS_sierpinskiMap hv).isCodingMap
          (Nat.zero_le n))
    hjoin' (isRBWellDefined_iteratedWordIFS (isPcfIFS_sierpinskiMap hv) n hjoin') hs

private lemma gasketFIF_functional_eq {n : ℕ} (hn : 1 ≤ n)
    {v : Fin 3 → EuclideanSpace ℝ (Fin 2)} (hv : IsEquilateralTriangle v)
    {p : EuclideanSpace ℝ (Fin 2) → ℝ}
    {s q : IteratedWord (Fin 3) n → C(sierpinskiGasket v, ℝ)}
    (hjoin : IsJoinUp (sierpinskiGasket v) (iteratedWordIFS (sierpinskiMap v) n)
      (Set.range v) p s q)
    (hs : maxScaleNorm s < 1) (w : IteratedWord (Fin 3) n) (x : sierpinskiGasket v) :
    let fStar := gasketFIF hn hv hjoin hs
    fStar ⟨iteratedWordIFS (sierpinskiMap v) n w x.1,
      mapsTo_of_iUnion_image_eq
        (iUnion_iteratedWordIFS_eq
          (isPcfIFS_sierpinskiMap hv).isCodingMap.attractor_eq_iUnion.symm n) w x.2⟩ =
      s w x * fStar x + q w x :=
  fractalInterpFun_functional_eq _ _ _ _ _ _ _ _ hs w x _

private lemma gasketFIF_eq_on_vertexSet {n : ℕ} (hn : 1 ≤ n)
    {v : Fin 3 → EuclideanSpace ℝ (Fin 2)} (hv : IsEquilateralTriangle v)
    {p : EuclideanSpace ℝ (Fin 2) → ℝ}
    {s q : IteratedWord (Fin 3) n → C(sierpinskiGasket v, ℝ)}
    (hjoin : IsJoinUp (sierpinskiGasket v) (iteratedWordIFS (sierpinskiMap v) n)
      (Set.range v) p s q)
    (hs : maxScaleNorm s < 1) (x : sierpinskiGasket v)
    (hx : x.1 ∈ Dynamics.ifsVertexSet (sierpinskiMap v) (sierpinskiGasket v)
      (sierpinskiCodingMap v) n) :
    gasketFIF hn hv hjoin hs x = p x.1 :=
  fractalInterpFun_eq_on_interpNodes _ _ _ _ _ _ _ _ hs x
    (by rw [interpNodes_iteratedWordIFS_eq_ifsVertexSet]; exact hx)

/-- **Theorem 4.3 (Case (i)) specialized to `fractalInterpFun`**. -/
theorem lowerBoxDim_sierpinskiGasket_fractalInterpFun_ge_of_noncollinear_affine0 {n : ℕ}
    (hn : 1 ≤ n) {v : Fin 3 → EuclideanSpace ℝ (Fin 2)} (hv : IsEquilateralTriangle v)
    {p : EuclideanSpace ℝ (Fin 2) → ℝ}
    {s q : IteratedWord (Fin 3) n → C(sierpinskiGasket v, ℝ)}
    (hjoin : IsJoinUp (sierpinskiGasket v) (iteratedWordIFS (sierpinskiMap v) n)
      (Set.range v) p s q)
    (hs : maxScaleNorm s < 1) {y₁ y₂ y₃ : sierpinskiGasket v}
    (hy₁V : y₁.1 ∈ Dynamics.ifsVertexSet (sierpinskiMap v) (sierpinskiGasket v)
      (sierpinskiCodingMap v) n)
    (hy₂V : y₂.1 ∈ Dynamics.ifsVertexSet (sierpinskiMap v) (sierpinskiGasket v)
      (sierpinskiCodingMap v) n)
    (hy₃V : y₃.1 ∈ Dynamics.ifsVertexSet (sierpinskiMap v) (sierpinskiGasket v)
      (sierpinskiCodingMap v) n)
    {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hy₃ : y₃.1 = (1 - μ) • y₁.1 + μ • y₂.1)
    (hL : p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1) ≠ 0)
    (hγ : scaleWeightSumAffine0 s q ≠ 0) :
    let fStar := gasketFIF hn hv hjoin hs
    ENNReal.ofReal (1 + Real.logb ((2 : ℝ) ^ n) (scaleWeightSumAffine0 s q)) ≤
      Metric.lowerBoxDim (graphOf fStar) :=
  lowerBoxDim_sierpinskiGasket_fifGraph_ge_of_noncollinear_affine0 hn hv
    (gasketFIF_functional_eq hn hv hjoin hs)
    (gasketFIF_eq_on_vertexSet hn hv hjoin hs)
    hy₁V hy₂V hy₃V hμ0 hμ1 hy₃ hL hγ

/-- **Theorem 4.3 (Case (ii)) specialized to `fractalInterpFun`**. -/
theorem lowerBoxDim_sierpinskiGasket_fractalInterpFun_ge_of_noncollinear_concave0 {n : ℕ}
    (hn : 1 ≤ n) {v : Fin 3 → EuclideanSpace ℝ (Fin 2)} (hv : IsEquilateralTriangle v)
    {p : EuclideanSpace ℝ (Fin 2) → ℝ}
    {s q : IteratedWord (Fin 3) n → C(sierpinskiGasket v, ℝ)}
    (hjoin : IsJoinUp (sierpinskiGasket v) (iteratedWordIFS (sierpinskiMap v) n)
      (Set.range v) p s q)
    (hs : maxScaleNorm s < 1) {y₁ y₂ y₃ : sierpinskiGasket v}
    (hy₁V : y₁.1 ∈ Dynamics.ifsVertexSet (sierpinskiMap v) (sierpinskiGasket v)
      (sierpinskiCodingMap v) n)
    (hy₂V : y₂.1 ∈ Dynamics.ifsVertexSet (sierpinskiMap v) (sierpinskiGasket v)
      (sierpinskiCodingMap v) n)
    (hy₃V : y₃.1 ∈ Dynamics.ifsVertexSet (sierpinskiMap v) (sierpinskiGasket v)
      (sierpinskiCodingMap v) n)
    {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hy₃ : y₃.1 = (1 - μ) • y₁.1 + μ • y₂.1)
    (hL : 0 < p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1))
    (hγ : scaleWeightSumConcave0 s q ≠ 0) :
    let fStar := gasketFIF hn hv hjoin hs
    ENNReal.ofReal (1 + Real.logb ((2 : ℝ) ^ n) (scaleWeightSumConcave0 s q)) ≤
      Metric.lowerBoxDim (graphOf fStar) :=
  lowerBoxDim_sierpinskiGasket_fifGraph_ge_of_noncollinear_concave0 hn hv
    (gasketFIF_functional_eq hn hv hjoin hs)
    (gasketFIF_eq_on_vertexSet hn hv hjoin hs)
    hy₁V hy₂V hy₃V hμ0 hμ1 hy₃ hL hγ

/-- **Theorem 4.3 (Case (iii)) specialized to `fractalInterpFun`**. -/
theorem lowerBoxDim_sierpinskiGasket_fractalInterpFun_ge_of_noncollinear_convex0 {n : ℕ}
    (hn : 1 ≤ n) {v : Fin 3 → EuclideanSpace ℝ (Fin 2)} (hv : IsEquilateralTriangle v)
    {p : EuclideanSpace ℝ (Fin 2) → ℝ}
    {s q : IteratedWord (Fin 3) n → C(sierpinskiGasket v, ℝ)}
    (hjoin : IsJoinUp (sierpinskiGasket v) (iteratedWordIFS (sierpinskiMap v) n)
      (Set.range v) p s q)
    (hs : maxScaleNorm s < 1) {y₁ y₂ y₃ : sierpinskiGasket v}
    (hy₁V : y₁.1 ∈ Dynamics.ifsVertexSet (sierpinskiMap v) (sierpinskiGasket v)
      (sierpinskiCodingMap v) n)
    (hy₂V : y₂.1 ∈ Dynamics.ifsVertexSet (sierpinskiMap v) (sierpinskiGasket v)
      (sierpinskiCodingMap v) n)
    (hy₃V : y₃.1 ∈ Dynamics.ifsVertexSet (sierpinskiMap v) (sierpinskiGasket v)
      (sierpinskiCodingMap v) n)
    {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hy₃ : y₃.1 = (1 - μ) • y₁.1 + μ • y₂.1)
    (hL : p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1) < 0)
    (hγ : scaleWeightSumConvex0 s q ≠ 0) :
    let fStar := gasketFIF hn hv hjoin hs
    ENNReal.ofReal (1 + Real.logb ((2 : ℝ) ^ n) (scaleWeightSumConvex0 s q)) ≤
      Metric.lowerBoxDim (graphOf fStar) :=
  lowerBoxDim_sierpinskiGasket_fifGraph_ge_of_noncollinear_convex0 hn hv
    (gasketFIF_functional_eq hn hv hjoin hs)
    (gasketFIF_eq_on_vertexSet hn hv hjoin hs)
    hy₁V hy₂V hy₃V hμ0 hμ1 hy₃ hL hγ

/-- **Theorem 4.3 (Case (iv), supercritical branch) specialized to `fractalInterpFun`**. -/
theorem hasBoxDim_sierpinskiGasket_fractalInterpFun_of_gt {n : ℕ} (hn : 1 ≤ n)
    {v : Fin 3 → EuclideanSpace ℝ (Fin 2)} (hv : IsEquilateralTriangle v)
    {p : EuclideanSpace ℝ (Fin 2) → ℝ} {η : ℝ}
    {s q : IteratedWord (Fin 3) n → C(sierpinskiGasket v, ℝ)}
    (hjoin : IsJoinUp (sierpinskiGasket v) (iteratedWordIFS (sierpinskiMap v) n)
      (Set.range v) p s q)
    (hs : maxScaleNorm s < 1)
    (hs_osc : ∀ w, MemOscSpace (sierpinskiGasket v) (iteratedWordIFS (sierpinskiMap v) n)
      (fun _ ↦ (1 / 2 : ℝ) ^ n) η (s w))
    (hq_osc : ∀ w, MemOscSpace (sierpinskiGasket v) (iteratedWordIFS (sierpinskiMap v) n)
      (fun _ ↦ (1 / 2 : ℝ) ^ n) η (q w))
    {y₁ y₂ y₃ : sierpinskiGasket v}
    (hy₁V : y₁.1 ∈ Dynamics.ifsVertexSet (sierpinskiMap v) (sierpinskiGasket v)
      (sierpinskiCodingMap v) n)
    (hy₂V : y₂.1 ∈ Dynamics.ifsVertexSet (sierpinskiMap v) (sierpinskiGasket v)
      (sierpinskiCodingMap v) n)
    (hy₃V : y₃.1 ∈ Dynamics.ifsVertexSet (sierpinskiMap v) (sierpinskiGasket v)
      (sierpinskiCodingMap v) n)
    {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hy₃ : y₃.1 = (1 - μ) • y₁.1 + μ • y₂.1)
    (hL_ne : p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1) ≠ 0)
    (hγ_match : scaleWeightSumAffine0 s q = scaleNormSum s ∨
      (0 < p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1) ∧
        scaleWeightSumConcave0 s q = scaleNormSum s) ∨
      (p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1) < 0 ∧
        scaleWeightSumConvex0 s q = scaleNormSum s))
    (hγ_gt : ((3 : ℝ) / (2 : ℝ) ^ (effectiveHolderExp η)) ^ n < scaleNormSum s) :
    let fStar := gasketFIF hn hv hjoin hs
    HasBoxDim (graphOf fStar) (1 + Real.log (scaleNormSum s) / Real.log ((2 : ℝ) ^ n)) ∧
      boxDim (graphOf fStar) = 1 + Real.log (scaleNormSum s) / Real.log ((2 : ℝ) ^ n) :=
  hasBoxDim_sierpinskiGasket_fifGraph_of_gt hn hv hs_osc hq_osc
    (gasketFIF_functional_eq hn hv hjoin hs)
    (gasketFIF_eq_on_vertexSet hn hv hjoin hs)
    hy₁V hy₂V hy₃V hμ0 hμ1 hy₃ hL_ne hγ_match hγ_gt

/-- **Theorem 4.3 (Case (iv), subcritical branch) specialized to `fractalInterpFun`**. -/
theorem hasBoxDim_sierpinskiGasket_fractalInterpFun_of_le_one {n : ℕ} (hn : 1 ≤ n)
    {v : Fin 3 → EuclideanSpace ℝ (Fin 2)} (hv : IsEquilateralTriangle v)
    {p : EuclideanSpace ℝ (Fin 2) → ℝ} {η : ℝ}
    {s q : IteratedWord (Fin 3) n → C(sierpinskiGasket v, ℝ)}
    (hjoin : IsJoinUp (sierpinskiGasket v) (iteratedWordIFS (sierpinskiMap v) n)
      (Set.range v) p s q)
    (hs : maxScaleNorm s < 1)
    (hs_osc : ∀ w, MemOscSpace (sierpinskiGasket v) (iteratedWordIFS (sierpinskiMap v) n)
      (fun _ ↦ (1 / 2 : ℝ) ^ n) η (s w))
    (hq_osc : ∀ w, MemOscSpace (sierpinskiGasket v) (iteratedWordIFS (sierpinskiMap v) n)
      (fun _ ↦ (1 / 2 : ℝ) ^ n) η (q w))
    (hη' : effectiveHolderExp η = 1)
    (hγ_le : scaleNormSum s ≤ ((3 : ℝ) / 2) ^ n) :
    let fStar := gasketFIF hn hv hjoin hs
    HasBoxDim (graphOf fStar) (Real.log 3 / Real.log 2) ∧
      boxDim (graphOf fStar) = Real.log 3 / Real.log 2 :=
  hasBoxDim_sierpinskiGasket_fifGraph_of_le_one hn hv hs_osc hq_osc
    (gasketFIF_functional_eq hn hv hjoin hs) hη' hγ_le

end Theorem43

section ConcreteGasketInstantiation

/-- **Intended-domain instantiation on `sierpinskiGasket stdEquilateralVertices` ($n = 1$,
$s_w \equiv 3/5$)**: constructing a level-$1$ FIF on the unit equilateral Sierpiński Gasket
interpolating $p(x_0, x_1) = x_0(1 - x_0)(1 - 2 x_1 / \sqrt{3})$ with affine branch offsets,
$\gamma = 9/5 > 3/2$, and exact fractal box dimension
$\dim_{\mathrm{B}}(G_{f^*}) = 1 + \frac{\log(9 / 5)}{\log 2}$. -/
theorem exists_sierpinskiGasket_fif_hasBoxDim :
    ∃ fStar : C(sierpinskiGasket stdEquilateralVertices, ℝ),
      HasBoxDim (graphOf fStar) (1 + Real.log (9 / 5) / Real.log 2) ∧
        boxDim (graphOf fStar) = 1 + Real.log (9 / 5) / Real.log 2 := by
  let v := stdEquilateralVertices
  have hv := isEquilateralTriangle_stdEquilateralVertices
  let K := sierpinskiGasket v
  let l := iteratedWordIFS (sierpinskiMap v) 1
  let p : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ x 0 * (1 - x 0) * (1 - 2 * x 1 / Real.sqrt 3)
  have hsqrt3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hp_v0 : ∀ k : Fin 3, p (v k) = 0 := fun k ↦ by
    fin_cases k
    · simp [p, v]
    · simp [p, v]
    · change (1 / 2 : ℝ) * (1 - 1 / 2) * (1 - 2 * (Real.sqrt 3 / 2) / Real.sqrt 3) = 0
      field_simp; ring
  let A : IteratedWord (Fin 3) 1 → EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ := fun w ↦
    let c0 := p (l w (v 0)); let c1 := p (l w (v 1)); let c2 := p (l w (v 2))
    { toFun := fun x ↦ c0 + (c1 - c0) * x 0 + ((2 * c2 - c0 - c1) / Real.sqrt 3) * x 1
      linear :=
        { toFun := fun z ↦ (c1 - c0) * z 0 + ((2 * c2 - c0 - c1) / Real.sqrt 3) * z 1
          map_add' := fun z₁ z₂ ↦ by simp; ring
          map_smul' := fun a z ↦ by simp; ring }
      map_vadd' := fun pt z ↦ by simp; ring }
  have hA_v0 : ∀ (w : IteratedWord (Fin 3) 1) (k : Fin 3), A w (v k) = p (l w (v k)) := by
    intro w k; fin_cases k
    · simp [A, v]
    · simp [A, v]
    · change p (l w (v 0)) + (p (l w (v 1)) - p (l w (v 0))) * (1 / 2) +
        ((2 * p (l w (v 2)) - p (l w (v 0)) - p (l w (v 1))) / Real.sqrt 3) *
          (Real.sqrt 3 / 2) = p (l w (v 2))
      field_simp; ring
  let s : IteratedWord (Fin 3) 1 → C(K, ℝ) := fun _ ↦ ContinuousMap.const _ (3 / 5 : ℝ)
  let q : IteratedWord (Fin 3) 1 → C(K, ℝ) := fun w ↦
    ⟨K.domRestrict (A w), (A w).continuous_of_finiteDimensional.comp continuous_subtype_val⟩
  have hjoin : IsJoinUp K l (Set.range v) p s q := by
    rintro w x ⟨k, hkx⟩
    have hvK : v k ∈ K := hkx ▸ x.2
    have hx_eq : x = ⟨v k, hvK⟩ := Subtype.ext hkx.symm
    rw [hx_eq]
    change A w (v k) = p (l w (v k)) - (3 / 5 : ℝ) * p (v k)
    rw [hp_v0 k, hA_v0 w k]; ring
  have hs_lt : maxScaleNorm s < 1 := maxScaleNorm_lt_one_iff.mpr fun _ ↦ by
    rw [norm_eq_abs_of_const (nonempty_sierpinskiGasket v) (c := 3 / 5) (fun _ ↦ rfl)]; norm_num
  rcases existsUnique_fractalInterpFun_sierpinskiGasket_iterated hv 1 hjoin hs_lt with
    ⟨fStar, ⟨hfV, hfe⟩, _⟩
  let z₃ : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • (v 0 + v 1)
  have hz₁V := vertex_mem_ifsVertexSet_sierpinskiGasket hv 1 0
  have hz₂V := vertex_mem_ifsVertexSet_sierpinskiGasket hv 1 1
  have hz₃V := midpoint_mem_ifsVertexSet_one_sierpinskiGasket hv 0 1
  let y₁ : K := ⟨v 0, vertex_mem_sierpinskiGasket v 0⟩
  let y₂ : K := ⟨v 1, vertex_mem_sierpinskiGasket v 1⟩
  let y₃ : K := ⟨z₃, Dynamics.ifsVertexSet_subset (isCodingMap_sierpinskiCodingMap v) 1 hz₃V⟩
  have hy₃_comb : y₃.1 = (1 - (1 / 2 : ℝ)) • y₁.1 + (1 / 2 : ℝ) • y₂.1 := by
    dsimp [y₁, y₂, y₃, z₃]; module
  have hL_val : p y₃.1 - ((1 - (1 / 2 : ℝ)) * p y₁.1 + (1 / 2 : ℝ) * p y₂.1) = 1 / 4 := by
    have hy₁0 : p y₁.1 = 0 := hp_v0 0
    have hy₂0 : p y₂.1 = 0 := hp_v0 1
    have hy₃_val : p y₃.1 = 1 / 4 := by simp [p, y₃, z₃, v]; norm_num
    linarith
  have hγ : scaleNormSum s = 9 / 5 := by
    have hnorm : ∀ w : IteratedWord (Fin 3) 1, ‖s w‖ = 3 / 5 := fun w ↦ by
      rw [norm_eq_abs_of_const (nonempty_sierpinskiGasket v) (c := 3 / 5) (fun _ ↦ rfl)]; norm_num
    have hcard : Fintype.card (IteratedWord (Fin 3) 1) = 3 := by simp
    simp [scaleNormSum_def, hnorm, hcard]; norm_num
  have hη1 : effectiveHolderExp 1 = 1 := min_self 1
  let r : IteratedWord (Fin 3) 1 → ℝ := fun _ ↦ (1 / 2 : ℝ) ^ 1
  have hr0 : ∀ w, 0 < r w := fun _ ↦ by norm_num
  have hcov_iter := iUnion_iteratedWordIFS_eq (iUnion_image_sierpinskiGasket v) 1
  have hcont_iter := isContractionWith_iteratedSierpinskiMap v (le_rfl : 1 ≤ 1)
  have hmaps_iter := mapsTo_of_iUnion_image_eq hcov_iter
  have hsum_aff : scaleWeightSumAffine0 s q = scaleNormSum s := by
    rw [hγ]
    have hw_eq : ∀ w : IteratedWord (Fin 3) 1, scaleWeightAffine0 s q w = 3 / 5 := fun w ↦ by
      have : Nonempty K := (nonempty_sierpinskiGasket v).to_subtype
      rw [scaleWeightAffine0_eq_abs_of_const (c := 3 / 5) (fun _ ↦ rfl)
        (isAffineOnK_domRestrict K (A w))]; norm_num
    simp [scaleWeightSumAffine0_def, hw_eq]; norm_num
  refine ⟨fStar, ?_⟩
  have hres := hasBoxDim_sierpinskiGasket_fifGraph_of_gt (le_rfl : 1 ≤ 1) hv (η := 1)
    (s := s) (q := q)
    (fun w ↦ by
      have hfun : (s w : K → ℝ) = fun _ ↦ 3 / 5 := rfl
      rw [memOscSpace_def, hfun]
      exact memOscSpace_const (nonempty_sierpinskiGasket v) hmaps_iter r 1 (3 / 5))
    (fun w ↦ memOscSpace_affineMap (isCompact_sierpinskiGasket v) (nonempty_sierpinskiGasket v)
      hr0 hcont_iter hmaps_iter (A w) ⟨zero_le_one, le_rfl⟩)
    (fun w x ↦ by simpa [s, q, l] using hfe w x)
    hfV hz₁V hz₂V hz₃V (by norm_num) (by norm_num) hy₃_comb (by linarith)
    (Or.inl hsum_aff) (by rw [hγ, hη1]; norm_num)
  rwa [hγ, pow_one] at hres

end ConcreteGasketInstantiation

end Papers.arxiv_2410_03144
