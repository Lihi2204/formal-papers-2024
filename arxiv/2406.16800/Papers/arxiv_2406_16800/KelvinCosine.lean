module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Bobrowski, Elżbieta Ratajczyk, "From
   snapping-out Brownian motions to Walsh’s spider processes on star-like graphs",
   arXiv:2406.16800, https://arxiv.org/abs/2406.16800, DOI: https://doi.org/10.4171/dm/1020.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16800.KelvinExtension

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Semigroups.Generator.Uniqueness

/-!
# Lord Kelvin Cosine Family Generation for Non-Sticky Snapping-Out Brownian Motion

Formalization of Section 4.1 (`\eqref{coo:2}`) and Section 4.4 (Lemma 4.2 `\label{coo:lem1}`,
eqs `\eqref{coo:7}`–`\eqref{coo:16}`, Theorem 4.3 `\label{coo:thm2}`, and Remark 1) of
Bobrowski–Ratajczyk (`arXiv:2406.16800`):

1. **Lemma 4.2, Step IV**: for $f \in D(A^{\mathrm{s\text{-}o}}_c)$, `kelvinNegBranch` lies in
   $C^2([0, \infty])$ with $g'(0) = -f'(0)$ and $g''(0) = f''(0)$, giving $E f \in D(C_D)$ and
   $R C_D(t) E f \in D(A^{\mathrm{s\text{-}o}}_c)$ for all $t \in \mathbb{R}$.
2. **Lemma 4.2, Step I & full statement (`\label{coo:lem1}`)**: unconditional uniqueness of the
   extension $\tilde f \in \mathfrak{G}_k$ (`kelvinExtension_unique`,
   `existsUnique_kelvinExtension`).
3. **Theorem 4.3 (`\label{coo:thm2}`, `\eqref{coo:16}`) & `\eqref{coo:2}`**:
   `snappingOutCosineFamily`, scale-invariant uniform bound `kelvinBoundConst hk c`, generator
   identification `snappingOutCosineFamily_generator_eq`, and Weierstrass semigroup equality.
4. **Remark 1**: closed invariant subspace `range (kelvinExtensionOp hk hc)` and conjugating
   isomorphism `kelvinExtensionEquivRange`.
5. **Non-vacuity witnesses**: exact bound `5` on $k = 2$ rays and asymmetric $k = 3$ witness.

## Source correspondence (`fromsotows.tex`, `arXiv:2406.16800`)

* Sec. 4.1, `\eqref{coo:2}`: `snappingOutCosineFamily_scaled_hasUniformBound`.
* Sec. 4.4, Lemma `\label{coo:lem1}`, `\eqref{coo:7}`–`\eqref{coo:10}`:
  `isHalfLineC2_kelvinNegBranch`, `kelvinExtensionOp_mem_productCosineFamily_domain`,
  `restrictionOp_productCosineFamily_kelvinExtensionOp_mem_domain`, `kelvinExtension_unique`,
  `existsUnique_kelvinExtension`.
* Sec. 4.4, Theorem `\label{coo:thm2}`, `\eqref{coo:16}`: `snappingOutCosineFamily`,
  `snappingOutCosineFamily_apply`, `snappingOutCosineFamily_hasUniformBound`,
  `snappingOutCosineFamily_generator_eq`, `snappingOutCosineFamily_weierstrassSemigroup_eq`.
* Sec. 4.4, Remark 1: `productCosineFamily_comp_kelvinExtensionOp`,
  `productCosineFamily_mapsTo_range_kelvinExtensionOp`, `isClosed_range_kelvinExtensionOp`,
  `kelvinExtensionEquivRange`, `snappingOutCosineFamily_eq_conj_range`.

-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal Matrix NNReal Topology
open Filter Finset MeasureTheory Semigroups Set TauCeti TauCeti.Semigroups

namespace Papers.arxiv_2406_16800

/-! ### 1. Lemma 4.2, Step IV: $C^2$ regularity and domain invariance -/

section RegularityAndInvariance

variable {k : ℕ}

private lemma toEReal_ofReal_nonneg {x : ℝ} (hx : 0 ≤ x) :
    (ENNReal.ofReal x).toEReal = (x : EReal) := by
  change ((x.toNNReal : ℝ) : EReal) = (x : EReal); rw [Real.coe_toNNReal x hx]

private lemma translateEReal_zero_ereal (t : ℝ) : translateEReal t (0 : EReal) = (t : EReal) := by
  rw [show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, translateEReal_coe, zero_add]

private lemma tendsto_ofReal_top_aux (g : C(ℝ≥0∞, ℝ)) :
    Tendsto (fun t : ℝ ↦ g (ENNReal.ofReal t)) atTop (𝓝 (g ⊤)) :=
  (tendsto_ennreal_atTop_iff_ofReal g (g ⊤)).mp ((continuous_ennreal_iff g).mp g.continuous).2

/-- Right-hand first derivative of `kelvinNegBranch hk hc f i` on `[0, ∞)` whenever every
coordinate `f j` is `IsHalfLineC2`. -/
theorem hasDerivWithinAt_kelvinNegBranch (hk : 2 ≤ k) {c : Fin k → ℝ} (hc : ∀ i, 0 < c i)
    {f : FkSpace k} (hf : ∀ j : Fin k, IsHalfLineC2 (f j)) (i : Fin k) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (halfLineFun (kelvinNegBranch hk hc f i))
      (halfLineDeriv (f i) t +
        (snappingIntensityMatrix c *ᵥ
          fun j ↦ kelvinNegBranch hk hc f j (ENNReal.ofReal t) + f j (ENNReal.ofReal t)) i)
      (Ici 0) t := by
  have hdf := ((hf i).differentiableOn_Ici t ht).hasDerivWithinAt
  have hdi := ((hasDerivAt_kelvinIntegralVec_apply c f t i).const_mul 2).hasDerivWithinAt
    (s := Ici 0)
  have hEq : Set.EqOn (halfLineFun (kelvinNegBranch hk hc f i))
      (fun u : ℝ ↦ halfLineFun (f i) u + 2 * kelvinIntegralVec c f u i) (Ici 0) :=
    fun u hu ↦ kelvinNegBranch_ofReal hk hc f i hu
  refine ((hdf.fun_add hdi).congr hEq (hEq ht)).congr_deriv ?_
  have hvec : (fun j : Fin k ↦
      kelvinNegBranch hk hc f j (ENNReal.ofReal t) + f j (ENNReal.ofReal t)) =
      (2 : ℝ) • (kelvinIntegralVec c f t + fun j ↦ f j (ENNReal.ofReal t)) := by
    ext j; rw [kelvinNegBranch_ofReal hk hc f j ht, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
  rw [hvec, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, halfLineDeriv_def]

/-- Formula for `halfLineDeriv (kelvinNegBranch hk hc f i) t` (`t ≥ 0`) when all `f j` are
`IsHalfLineC2`: $g'(t) = f'(t) + Q (g(t) + f(t))$. -/
theorem halfLineDeriv_kelvinNegBranch (hk : 2 ≤ k) {c : Fin k → ℝ} (hc : ∀ i, 0 < c i)
    {f : FkSpace k} (hf : ∀ j : Fin k, IsHalfLineC2 (f j)) (i : Fin k) {t : ℝ} (ht : 0 ≤ t) :
    halfLineDeriv (kelvinNegBranch hk hc f i) t =
      halfLineDeriv (f i) t +
        (snappingIntensityMatrix c *ᵥ
          fun j ↦ kelvinNegBranch hk hc f j (ENNReal.ofReal t) + f j (ENNReal.ofReal t)) i :=
  (hasDerivWithinAt_kelvinNegBranch hk hc hf i ht).derivWithin (uniqueDiffOn_Ici 0 t ht)

/-- **Lemma 4.2, Step IV (half-line $C^2$ regularity)**: if every `f j` is `IsHalfLineC2`, then
every `kelvinNegBranch hk hc f i` is `IsHalfLineC2`. -/
theorem isHalfLineC2_kelvinNegBranch (hk : 2 ≤ k) {c : Fin k → ℝ} (hc : ∀ i, 0 < c i)
    {f : FkSpace k} (hf : ∀ j : Fin k, IsHalfLineC2 (f j)) (i : Fin k) :
    IsHalfLineC2 (kelvinNegBranch hk hc f i) := by
  set Q := snappingIntensityMatrix c
  let g : FkSpace k := fun j ↦ kelvinNegBranch hk hc f j
  let dg : Fin k → ℝ → ℝ := fun j t ↦
    halfLineDeriv (f j) t + (Q *ᵥ fun l ↦ g l (ENNReal.ofReal t) + f l (ENNReal.ofReal t)) j
  let ddg : ℝ → ℝ := fun t ↦
    halfLineSecondDeriv (f i) t + (Q *ᵥ fun l ↦ dg l t + halfLineDeriv (f l) t) i
  have h1 (j : Fin k) (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) :
      HasDerivWithinAt (halfLineFun (g j)) (dg j t) (Ici 0) t :=
    hasDerivWithinAt_kelvinNegBranch hk hc hf j ht
  have h2 (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) : HasDerivWithinAt (dg i) (ddg t) (Ici 0) t :=
    (((hf i).differentiableOn_deriv t ht).hasDerivWithinAt).fun_add <|
      HasDerivWithinAt.fun_sum (u := Finset.univ) fun l _ ↦
        ((h1 l t ht).fun_add ((hf l).differentiableOn_Ici t ht).hasDerivWithinAt).const_mul (Q i l)
  have hcont_dg (l : Fin k) : ContinuousOn (dg l) (Ici 0) :=
    (hf l).contDiffOn_deriv.continuousOn.add <| by
      simp only [Matrix.mulVec, dotProduct]
      exact continuousOn_finsetSum _ fun m _ ↦ continuousOn_const.mul
        (((g m).continuous.comp ENNReal.continuous_ofReal).add
          ((f m).continuous.comp ENNReal.continuous_ofReal)).continuousOn
  have hcont_ddg : ContinuousOn ddg (Ici 0) :=
    (hf i).continuousOn_secondDeriv.add <| by
      simp only [Matrix.mulVec, dotProduct]
      exact continuousOn_finsetSum _ fun l _ ↦
        continuousOn_const.mul ((hcont_dg l).add (hf l).contDiffOn_deriv.continuousOn)
  have hQ_const : ∀ a : ℝ, Q *ᵥ (fun _ : Fin k ↦ a) = 0 :=
    (isMarkovGenerator_snappingIntensityMatrix hk fun l ↦ (hc l).le).mulVec_const
  have hdg_lim (l : Fin k) : Tendsto (dg l) atTop (𝓝 0) := by
    set μ : ℝ := ∑ m : Fin k, walshWeights c m * f m ⊤
    have hgf_lim (m : Fin k) :
        Tendsto (fun t : ℝ ↦ g m (ENNReal.ofReal t) + f m (ENNReal.ofReal t))
          atTop (𝓝 (2 * μ)) := by
      have htop : g m ⊤ = 2 * μ - f m ⊤ := by simp [g, kelvinNegBranch_top, walshProjVec_apply, μ]
      have hadd := (htop ▸ tendsto_ofReal_top_aux (g m)).add (tendsto_ofReal_top_aux (f m))
      rwa [sub_add_cancel] at hadd
    have hQ_lim : Tendsto
        (fun t : ℝ ↦ (Q *ᵥ fun m ↦ g m (ENNReal.ofReal t) + f m (ENNReal.ofReal t)) l)
        atTop (𝓝 0) := by
      have h0 : ∑ m : Fin k, Q l m * (2 * μ) = 0 := by
        change (Q *ᵥ fun _ : Fin k ↦ 2 * μ) l = 0; rw [hQ_const]; rfl
      rw [← h0]; simp only [Matrix.mulVec, dotProduct]
      exact tendsto_finsetSum _ fun m _ ↦ (hgf_lim m).const_mul (Q l m)
    simpa only [add_zero] using (hf l).tendsto_deriv_atTop_zero.add hQ_lim
  have hddg_lim : Tendsto ddg atTop (𝓝 0) := by
    have hf2_lim : Tendsto (halfLineSecondDeriv (f i)) atTop (𝓝 0) :=
      (halfLineLaplacian_top (hf i) ▸
        tendsto_ofReal_top_aux (halfLineLaplacian (hf i))).congr' <| by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        exact halfLineLaplacian_ofReal (hf i) ht
    have hQ_lim : Tendsto (fun t : ℝ ↦ (Q *ᵥ fun l ↦ dg l t + halfLineDeriv (f l) t) i)
        atTop (𝓝 0) := by
      rw [← show ∑ l : Fin k, Q i l * (0 + 0 : ℝ) = 0 by simp]
      simp only [Matrix.mulVec, dotProduct]
      exact tendsto_finsetSum _ fun l _ ↦
        ((hdg_lim l).add (hf l).tendsto_deriv_atTop_zero).const_mul (Q i l)
    simpa only [add_zero] using hf2_lim.add hQ_lim
  exact isHalfLineC2_of_hasDerivWithinAt (h1 i) h2 hcont_ddg hddg_lim

/-- Formula for `halfLineSecondDeriv (kelvinNegBranch hk hc f i) t` (`t ≥ 0`) when all `f j` are
`IsHalfLineC2`: $g''(t) = f''(t) + Q (g'(t) + f'(t))$. -/
theorem halfLineSecondDeriv_kelvinNegBranch (hk : 2 ≤ k) {c : Fin k → ℝ} (hc : ∀ i, 0 < c i)
    {f : FkSpace k} (hf : ∀ j : Fin k, IsHalfLineC2 (f j)) (i : Fin k) {t : ℝ} (ht : 0 ≤ t) :
    halfLineSecondDeriv (kelvinNegBranch hk hc f i) t =
      halfLineSecondDeriv (f i) t +
        (snappingIntensityMatrix c *ᵥ
          fun j ↦ halfLineDeriv (kelvinNegBranch hk hc f j) t + halfLineDeriv (f j) t) i := by
  set Q := snappingIntensityMatrix c
  have hsum : HasDerivWithinAt
      (fun u : ℝ ↦ (Q *ᵥ fun j ↦
        kelvinNegBranch hk hc f j (ENNReal.ofReal u) + f j (ENNReal.ofReal u)) i)
      ((Q *ᵥ fun j ↦ halfLineDeriv (kelvinNegBranch hk hc f j) t + halfLineDeriv (f j) t) i)
      (Ici 0) t :=
    HasDerivWithinAt.fun_sum (u := Finset.univ) fun j _ ↦
      ((((isHalfLineC2_kelvinNegBranch hk hc hf j).differentiableOn_Ici t ht).hasDerivWithinAt
        ).fun_add ((hf j).differentiableOn_Ici t ht).hasDerivWithinAt).const_mul (Q i j)
  have hEq : Set.EqOn (halfLineDeriv (kelvinNegBranch hk hc f i))
      (fun u : ℝ ↦ halfLineDeriv (f i) u +
        (Q *ᵥ fun j ↦ kelvinNegBranch hk hc f j (ENNReal.ofReal u) + f j (ENNReal.ofReal u)) i)
      (Ici 0) := fun u hu ↦ halfLineDeriv_kelvinNegBranch hk hc hf i hu
  exact ((((hf i).differentiableOn_deriv t ht).hasDerivWithinAt.fun_add hsum).congr hEq
    (hEq ht)).derivWithin (uniqueDiffOn_Ici 0 t ht)

/-- For $f \in D(A^{\mathrm{s\text{-}o}}_c)$, $g_i'(0) = -f_i'(0)$. -/
theorem halfLineDeriv_kelvinNegBranch_zero (hk : 2 ≤ k) {c : Fin k → ℝ} (hc : ∀ i, 0 < c i)
    {f : FkSpace k} (hf : f ∈ (nonStickySnappingOutGenerator k c).domain) (i : Fin k) :
    halfLineDeriv (kelvinNegBranch hk hc f i) 0 = -halfLineDeriv (f i) 0 := by
  obtain ⟨hc2, hbc⟩ := (mem_nonStickySnappingOutGenerator_domain_iff c f).mp hf
  rw [halfLineDeriv_kelvinNegBranch hk hc hc2 i le_rfl]
  have hvec : (fun j : Fin k ↦
      kelvinNegBranch hk hc f j (ENNReal.ofReal 0) + f j (ENNReal.ofReal 0)) =
      (2 : ℝ) • (fun j ↦ f j 0) := by ext j; simp [two_mul]
  rw [hvec, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]; linarith [hbc i]

/-- For $f \in D(A^{\mathrm{s\text{-}o}}_c)$, $g_i''(0) = f_i''(0)$. -/
theorem halfLineSecondDeriv_kelvinNegBranch_zero (hk : 2 ≤ k) {c : Fin k → ℝ} (hc : ∀ i, 0 < c i)
    {f : FkSpace k} (hf : f ∈ (nonStickySnappingOutGenerator k c).domain) (i : Fin k) :
    halfLineSecondDeriv (kelvinNegBranch hk hc f i) 0 = halfLineSecondDeriv (f i) 0 := by
  obtain ⟨hc2, _⟩ := (mem_nonStickySnappingOutGenerator_domain_iff c f).mp hf
  rw [halfLineSecondDeriv_kelvinNegBranch hk hc hc2 i le_rfl]
  have hzero : (fun j : Fin k ↦
      halfLineDeriv (kelvinNegBranch hk hc f j) 0 + halfLineDeriv (f j) 0) = 0 := by
    ext j; simp [halfLineDeriv_kelvinNegBranch_zero hk hc hf j]
  rw [hzero, Matrix.mulVec_zero, Pi.zero_apply, add_zero]

/-- **Lemma 4.2, Step IV (coordinatewise)**: for $f \in D(A^{\mathrm{s\text{-}o}}_c)$, every
coordinate $(E f)_i$ lies in `laplacianEReal.domain`. -/
theorem kelvinExtensionOp_mem_laplacianEReal_domain (hk : 2 ≤ k) {c : Fin k → ℝ}
    (hc : ∀ i, 0 < c i) {f : FkSpace k} (hf : f ∈ (nonStickySnappingOutGenerator k c).domain)
    (i : Fin k) : kelvinExtensionOp hk hc f i ∈ laplacianEReal.domain := by
  obtain ⟨hc2, _⟩ := (mem_nonStickySnappingOutGenerator_domain_iff c f).mp hf
  exact gluedEReal_mem_laplacianEReal_domain (hc2 i) (isHalfLineC2_kelvinNegBranch hk hc hc2 i)
    (kelvinNegBranch_zero hk hc f i).symm
    (halfLineDeriv_kelvinNegBranch_zero hk hc hf i)
    (halfLineSecondDeriv_kelvinNegBranch_zero hk hc hf i)

/-- **Lemma 4.2, Step IV**: for $f \in D(A^{\mathrm{s\text{-}o}}_c)$, $E f$ lies in
`(productCosineFamily k).domain`. -/
theorem kelvinExtensionOp_mem_productCosineFamily_domain (hk : 2 ≤ k) {c : Fin k → ℝ}
    (hc : ∀ i, 0 < c i) {f : FkSpace k} (hf : f ∈ (nonStickySnappingOutGenerator k c).domain) :
    kelvinExtensionOp hk hc f ∈ (productCosineFamily k).domain :=
  (mem_productCosineFamily_domain_iff k _).mpr
    (kelvinExtensionOp_mem_laplacianEReal_domain hk hc hf)

private lemma translateERealOp_mem_laplacianEReal_domain {F : C(EReal, ℝ)}
    (hF : F ∈ laplacianEReal.domain) (t : ℝ) :
    translateERealOp t F ∈ laplacianEReal.domain := by
  have hf1 : ContDiff ℝ 1 (deriv fun y : ℝ ↦ F (y : EReal)) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hF.1).2.2
  have hd1 : deriv (fun x : ℝ ↦ (translateERealOp t F) (x : EReal)) =
      fun x ↦ deriv (fun y : ℝ ↦ F (y : EReal)) (x + t) := funext fun x ↦ by
    have h := (hF.1.differentiable (by norm_num) (x + t)).hasDerivAt.comp x
      ((hasDerivAt_id' x).add_const t)
    simpa only [Function.comp_def, translateERealOp_apply, translateEReal_coe, mul_one]
      using h.deriv
  refine ⟨hF.1.comp (contDiff_id.add contDiff_const),
    translateERealOp t (laplacianEReal ⟨F, hF⟩), fun x ↦ ?_⟩
  rw [hd1]
  have h2 := (hf1.differentiable (by norm_num) (x + t)).hasDerivAt.comp x
    ((hasDerivAt_id' x).add_const t)
  simpa only [Function.comp_def, translateERealOp_apply, translateEReal_coe,
    laplacianEReal_apply_coe, mul_one] using h2.deriv

private lemma basicCosineFamily_mem_laplacianEReal_domain {F : C(EReal, ℝ)}
    (hF : F ∈ laplacianEReal.domain) (t : ℝ) :
    basicCosineFamily t F ∈ laplacianEReal.domain :=
  laplacianEReal.domain.smul_mem (1 / 2 : ℝ) <|
    laplacianEReal.domain.add_mem (translateERealOp_mem_laplacianEReal_domain hF t)
      (translateERealOp_mem_laplacianEReal_domain hF (-t))

/-- **Lemma 4.2 (domain invariance)**: for $f \in D(A^{\mathrm{s\text{-}o}}_c)$ and every
$t \in \mathbb{R}$, $R C_D(t) E f \in D(A^{\mathrm{s\text{-}o}}_c)$. -/
theorem restrictionOp_productCosineFamily_kelvinExtensionOp_mem_domain (hk : 2 ≤ k)
    {c : Fin k → ℝ} (hc : ∀ i, 0 < c i) {f : FkSpace k}
    (hf : f ∈ (nonStickySnappingOutGenerator k c).domain) (t : ℝ) :
    restrictionOp k (productCosineFamily k t (kelvinExtensionOp hk hc f)) ∈
      (nonStickySnappingOutGenerator k c).domain := by
  suffices hnn : ∀ s : ℝ, 0 ≤ s →
      restrictionOp k (productCosineFamily k s (kelvinExtensionOp hk hc f)) ∈
        (nonStickySnappingOutGenerator k c).domain by
    rcases le_total 0 t with ht | ht
    · exact hnn t ht
    · rw [← (productCosineFamily k).map_neg_apply t]; exact hnn (-t) (neg_nonneg.mpr ht)
  intro s hs
  rcases eq_or_lt_of_le hs with rfl | hspos
  · simpa [(productCosineFamily k).map_zero_apply] using hf
  set F : GkSpace k := kelvinExtensionOp hk hc f
  obtain ⟨hc2, _⟩ := (mem_nonStickySnappingOutGenerator_domain_iff c f).mp hf
  have hCF_dom (i : Fin k) : basicCosineFamily s (F i) ∈ laplacianEReal.domain :=
    basicCosineFamily_mem_laplacianEReal_domain
      (kelvinExtensionOp_mem_laplacianEReal_domain hk hc hf i) s
  have hcoord (i : Fin k) :
      restrictionOp k (productCosineFamily k s F) i = restrictEReal (basicCosineFamily s (F i)) :=
    ContinuousMap.ext fun x ↦ by rw [restrictionOp_apply, productCosineFamily_apply]; rfl
  rw [mem_nonStickySnappingOutGenerator_domain_iff]
  refine ⟨fun i ↦ hcoord i ▸ isHalfLineC2_restrictEReal (hCF_dom i), fun i ↦ ?_⟩
  rw [hcoord i, halfLineDeriv_restrictEReal (hCF_dom i) le_rfl]
  have hd_plus : HasDerivAt (fun x : ℝ ↦ F i ((x + s : ℝ) : EReal))
      (halfLineDeriv (f i) s) 0 := by
    have hfd := (((hc2 i).differentiableOn_Ici s hspos.le).differentiableAt
      (Ici_mem_nhds hspos)).hasDerivAt
    rw [← (hc2 i).halfLineDeriv_eq_deriv hspos] at hfd
    have hcomp : HasDerivAt (fun x : ℝ ↦ halfLineFun (f i) (x + s)) (halfLineDeriv (f i) s) 0 := by
      simpa only [Function.comp_def, mul_one] using
        (show HasDerivAt (halfLineFun (f i)) (halfLineDeriv (f i) s) (0 + s) by
          simpa only [zero_add] using hfd).comp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).add_const s)
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (neg_lt_zero.mpr hspos)] with x (hx : -s < x)
    exact kelvinExtensionOp_apply_nonneg hk hc f i (by linarith)
  have hd_minus : HasDerivAt (fun x : ℝ ↦ F i ((x - s : ℝ) : EReal))
      (-halfLineDeriv (kelvinNegBranch hk hc f i) s) 0 := by
    have hgc2 := isHalfLineC2_kelvinNegBranch hk hc hc2 i
    have hgd := ((hgc2.differentiableOn_Ici s hspos.le).differentiableAt
      (Ici_mem_nhds hspos)).hasDerivAt
    rw [← hgc2.halfLineDeriv_eq_deriv hspos] at hgd
    have hcomp : HasDerivAt (fun x : ℝ ↦ halfLineFun (kelvinNegBranch hk hc f i) (s - x))
        (-halfLineDeriv (kelvinNegBranch hk hc f i) s) 0 := by
      simpa only [Function.comp_def, mul_neg, mul_one] using
        (show HasDerivAt (halfLineFun (kelvinNegBranch hk hc f i))
          (halfLineDeriv (kelvinNegBranch hk hc f i) s) (s - 0) by
          simpa only [sub_zero] using hgd).comp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_sub s)
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hspos] with x (hx : x < s)
    rw [show ((x - s : ℝ) : EReal) = ((-(s - x) : ℝ) : EReal) by congr 1; ring]
    exact kelvinExtensionOp_apply_neg_of_nonneg hk hc f i (sub_nonneg.mpr hx.le)
  have hd_cos : HasDerivAt (fun x : ℝ ↦ basicCosineFamily s (F i) (x : EReal))
      ((1 / 2 : ℝ) * (halfLineDeriv (f i) s - halfLineDeriv (kelvinNegBranch hk hc f i) s)) 0 :=
    (((hd_plus.fun_add hd_minus).const_mul (1 / 2 : ℝ)).congr_deriv
      (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by
        simp only [basicCosineFamily_apply, translateEReal_coe, sub_eq_add_neg])
  rw [hd_cos.deriv, halfLineDeriv_kelvinNegBranch hk hc hc2 i hspos.le]
  have hval0 : (fun j : Fin k ↦ restrictionOp k (productCosineFamily k s F) j 0) =
      (1 / 2 : ℝ) • (fun j : Fin k ↦
        kelvinNegBranch hk hc f j (ENNReal.ofReal s) + f j (ENNReal.ofReal s)) := by
    ext j
    simp only [F, restrictionOp_apply, ENNReal.toEReal_zero, productCosineFamily_apply,
      basicCosineFamily_apply, translateEReal_zero_ereal, Pi.smul_apply, smul_eq_mul,
      kelvinExtensionOp_apply_nonneg hk hc f j hspos.le,
      kelvinExtensionOp_apply_neg_of_nonneg hk hc f j hspos.le]
    ring
  rw [hval0, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]; ring

end RegularityAndInvariance

/-! ### 2. Lemma 4.2, Step I (uniqueness without extra hypotheses) and full Lemma 4.2 -/

section UniquenessAndLemma42

variable {k : ℕ}

private lemma exp_zero_mat : NormedSpace.exp (0 : Matrix (Fin k) (Fin k) ℝ) = 1 := by
  open scoped Matrix.Norms.Operator in exact NormedSpace.exp_zero

/-- **Lemma 4.2, Step I (unconditional uniqueness)**: if $f \in D(A^{\mathrm{s\text{-}o}}_c)$ and
$f_{\mathrm{ext}} \in \mathfrak{G}_k$ satisfies $R f_{\mathrm{ext}} = f$ and
$R C_D(t) f_{\mathrm{ext}} \in D(A^{\mathrm{s\text{-}o}}_c)$ for all $t \in \mathbb{R}$, then
$f_{\mathrm{ext}} = E f$ (with no extra regularity hypotheses assumed on $f_{\mathrm{ext}}$). -/
theorem kelvinExtension_unique (hk : 2 ≤ k) {c : Fin k → ℝ} (hc : ∀ i, 0 < c i)
    {f : FkSpace k} (hf : f ∈ (nonStickySnappingOutGenerator k c).domain) {fExt : GkSpace k}
    (hR : restrictionOp k fExt = f)
    (hinv : ∀ t : ℝ, restrictionOp k (productCosineFamily k t fExt) ∈
      (nonStickySnappingOutGenerator k c).domain) :
    fExt = kelvinExtensionOp hk hc f := by
  set Q := snappingIntensityMatrix c
  obtain ⟨hc2, _⟩ := (mem_nonStickySnappingOutGenerator_domain_iff c f).mp hf
  let g : Fin k → ℝ → ℝ := fun i y ↦ fExt i ((-y : ℝ) : EReal)
  have hfExt_pos (i : Fin k) {y : ℝ} (hy : 0 ≤ y) : fExt i (y : EReal) = halfLineFun (f i) y := by
    have hr := congrArg (fun φ : FkSpace k ↦ φ i (ENNReal.ofReal y)) hR
    rw [restrictionOp_apply, toEReal_ofReal_nonneg hy] at hr
    exact hr.trans (halfLineFun_apply (f i) y).symm
  have hg_zero (i : Fin k) : g i 0 = f i 0 := by
    simpa [g, halfLineFun_apply] using hfExt_pos i le_rfl
  have hg_cont (i : Fin k) : Continuous (g i) :=
    (fExt i).continuous.comp (continuous_coe_real_ereal.comp continuous_neg)
  have hg_diff (i : Fin k) {y : ℝ} (hy : 0 < y) : DifferentiableAt ℝ (g i) y := by
    let h : FkSpace k := restrictionOp k (productCosineFamily k (2 * y) fExt)
    have hh_c2 := ((mem_nonStickySnappingOutGenerator_domain_iff c h).mp (hinv (2 * y))).1 i
    have hd_h : DifferentiableAt ℝ (fun u : ℝ ↦ halfLineFun (h i) (2 * y - u)) y :=
      ((hh_c2.differentiableOn_Ici (2 * y - y) (Set.mem_Ici.mpr (by linarith))).differentiableAt
        (Ici_mem_nhds (by linarith))).comp y ((differentiableAt_const _).sub differentiableAt_id)
    have hd_f : DifferentiableAt ℝ (fun u : ℝ ↦ halfLineFun (f i) (4 * y - u)) y :=
      (((hc2 i).differentiableOn_Ici (4 * y - y) (Set.mem_Ici.mpr (by linarith))).differentiableAt
        (Ici_mem_nhds (by linarith))).comp y ((differentiableAt_const _).sub differentiableAt_id)
    refine ((hd_h.const_mul 2).fun_sub hd_f).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hy (by linarith : y < 2 * y)] with u hu
    have hhi : halfLineFun (h i) (2 * y - u) =
        (1 / 2 : ℝ) * (halfLineFun (f i) (4 * y - u) + g i u) := by
      simp only [h, halfLineFun_apply, restrictionOp_apply,
        toEReal_ofReal_nonneg (sub_nonneg.mpr hu.2.le), productCosineFamily_apply,
        basicCosineFamily_apply, translateEReal_coe]
      rw [show (2 * y - u + 2 * y : ℝ) = 4 * y - u by ring,
        show (2 * y - u + -(2 * y) : ℝ) = -u by ring, hfExt_pos i (by linarith [hu.2]),
        halfLineFun_apply]
    linarith
  have hg_ode (i : Fin k) {t : ℝ} (ht : 0 < t) :
      deriv (g i) t = halfLineDeriv (f i) t + (Q *ᵥ fun j ↦ g j t + halfLineFun (f j) t) i := by
    let h : FkSpace k := restrictionOp k (productCosineFamily k t fExt)
    have hbc := ((mem_nonStickySnappingOutGenerator_domain_iff c h).mp (hinv t)).2 i
    have hd_f : HasDerivAt (fun x : ℝ ↦ halfLineFun (f i) (x + t)) (halfLineDeriv (f i) t) 0 := by
      have hfd := (((hc2 i).differentiableOn_Ici t ht.le).differentiableAt
        (Ici_mem_nhds ht)).hasDerivAt
      rw [← (hc2 i).halfLineDeriv_eq_deriv ht] at hfd
      simpa only [Function.comp_def, mul_one] using
        (show HasDerivAt (halfLineFun (f i)) (halfLineDeriv (f i) t) (0 + t) by
          simpa only [zero_add] using hfd).comp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).add_const t)
    have hd_g : HasDerivAt (fun x : ℝ ↦ g i (t - x)) (-deriv (g i) t) 0 := by
      simpa only [Function.comp_def, mul_neg, mul_one] using
        (show HasDerivAt (g i) (deriv (g i) t) (t - 0) by
          simpa only [sub_zero] using (hg_diff i ht).hasDerivAt).comp (0 : ℝ)
          ((hasDerivAt_id' (0 : ℝ)).const_sub t)
    have hd_h : HasDerivWithinAt (halfLineFun (h i))
        ((1 / 2 : ℝ) * (halfLineDeriv (f i) t - deriv (g i) t)) (Ici 0) 0 := by
      refine ((((hd_f.fun_add hd_g).const_mul (1 / 2 : ℝ)).congr_deriv
        (by ring)).hasDerivWithinAt (s := Ici 0)).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht), self_mem_nhdsWithin] with x hx hx0
        simp only [h, halfLineFun_apply, restrictionOp_apply, toEReal_ofReal_nonneg hx0,
          productCosineFamily_apply, basicCosineFamily_apply, translateEReal_coe]
        rw [hfExt_pos i (by linarith [Set.mem_Ici.mp hx0, ht]),
          show (x + -t : ℝ) = -(t - x) by ring, halfLineFun_apply]
      · simp only [h, halfLineFun_apply, ENNReal.ofReal_zero, restrictionOp_apply,
          ENNReal.toEReal_zero, productCosineFamily_apply, basicCosineFamily_apply,
          translateEReal_zero_ereal, hfExt_pos i ht.le, zero_add, sub_zero]; rfl
    have hh0 : (fun j : Fin k ↦ h j 0) = (1 / 2 : ℝ) • (fun j ↦ g j t + halfLineFun (f j) t) := by
      ext j
      simp only [h, restrictionOp_apply, ENNReal.toEReal_zero, productCosineFamily_apply,
        basicCosineFamily_apply, translateEReal_zero_ereal, Pi.smul_apply, smul_eq_mul,
        hfExt_pos j ht.le]; ring
    rw [halfLineDeriv_def, hd_h.derivWithin (uniqueDiffOn_Ici 0 0 le_rfl), hh0, Matrix.mulVec_smul,
      Pi.smul_apply, smul_eq_mul] at hbc
    linarith
  let u : Fin k → ℝ → ℝ := fun j s ↦ g j s - halfLineFun (f j) s
  let rhs : Fin k → ℝ → ℝ := fun i s ↦
    ((NormedSpace.exp ((-s) • Q) * Q) *ᵥ fun j ↦ halfLineFun (f j) s) i
  have hrhs_cont (i : Fin k) : Continuous (rhs i) := by
    simp only [rhs, Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ fun j _ ↦
      ((continuous_apply j).comp ((continuous_apply i).comp
        (((Matrix.continuous_exp_smul Q).comp continuous_neg).matrix_mul continuous_const))).mul
        ((f j).continuous.comp ENNReal.continuous_ofReal)
  let w : Fin k → ℝ → ℝ := fun i s ↦
    (NormedSpace.exp ((-s) • Q) *ᵥ fun j ↦ u j s) i - 2 * ∫ r in (0 : ℝ)..s, rhs i r
  have hw0 (i : Fin k) : w i 0 = 0 := by
    simp only [w, neg_zero, zero_smul, exp_zero_mat, Matrix.one_mulVec,
      intervalIntegral.integral_same, mul_zero, u, hg_zero i, halfLineFun_apply,
      ENNReal.ofReal_zero, sub_self]
  have hw_cont (i : Fin k) : Continuous (w i) := by
    have h1 : Continuous (fun s : ℝ ↦ (NormedSpace.exp ((-s) • Q) *ᵥ fun j ↦ u j s) i) := by
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_finsetSum _ fun j _ ↦
        ((continuous_apply j).comp ((continuous_apply i).comp
          ((Matrix.continuous_exp_smul Q).comp continuous_neg))).mul
          ((hg_cont j).sub ((f j).continuous.comp ENNReal.continuous_ofReal))
    have h2 : Continuous (fun s : ℝ ↦ ∫ r in (0 : ℝ)..s, rhs i r) :=
      continuous_iff_continuousAt.mpr fun s ↦
        (intervalIntegral.integral_hasDerivAt_right
          ((hrhs_cont i).intervalIntegrable (μ := volume) 0 s)
          ((hrhs_cont i).stronglyMeasurableAtFilter _ _) (hrhs_cont i).continuousAt).continuousAt
    exact h1.sub (continuous_const.mul h2)
  have hw_deriv (i : Fin k) {s : ℝ} (hs : 0 < s) : HasDerivAt (w i) 0 s := by
    have hexp (j : Fin k) : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((-r) • Q) i j)
        (-((NormedSpace.exp ((-s) • Q) * Q) i j)) s :=
      ((hasDerivAt_exp_smul_apply Q (-s) i j).comp s (hasDerivAt_id s).fun_neg).congr_deriv
        (by ring)
    have hu (j : Fin k) : HasDerivAt (u j)
        ((Q *ᵥ fun l ↦ u l s) j + 2 * (Q *ᵥ fun l ↦ halfLineFun (f l) s) j) s := by
      have hfd := (((hc2 j).differentiableOn_Ici s hs.le).differentiableAt
        (Ici_mem_nhds hs)).hasDerivAt
      rw [← (hc2 j).halfLineDeriv_eq_deriv hs] at hfd
      refine ((hg_diff j hs).hasDerivAt.sub hfd).congr_deriv ?_
      rw [hg_ode j hs]
      have hvec : (fun l : Fin k ↦ g l s + halfLineFun (f l) s) =
          (fun l ↦ u l s) + (2 : ℝ) • (fun l ↦ halfLineFun (f l) s) := by ext l; simp [u]; ring
      rw [hvec, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hprod := HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ (hexp j).mul (hu j)
    have hint : HasDerivAt (fun r : ℝ ↦ 2 * ∫ x in (0 : ℝ)..r, rhs i x) (2 * rhs i s) s :=
      (intervalIntegral.integral_hasDerivAt_right
        ((hrhs_cont i).intervalIntegrable (μ := volume) 0 s)
        ((hrhs_cont i).stronglyMeasurableAtFilter _ _) (hrhs_cont i).continuousAt).const_mul 2
    refine (hprod.sub hint).congr_deriv ?_
    have h1 : ∑ j : Fin k, -((NormedSpace.exp ((-s) • Q) * Q) i j) * u j s =
        -((NormedSpace.exp ((-s) • Q) * Q) *ᵥ fun l ↦ u l s) i := by
      simp only [Matrix.mulVec, dotProduct, neg_mul, Finset.sum_neg_distrib]
    have ha : ∑ j : Fin k, NormedSpace.exp ((-s) • Q) i j * (Q *ᵥ fun l ↦ u l s) j =
        ((NormedSpace.exp ((-s) • Q) * Q) *ᵥ fun l ↦ u l s) i := by
      change (NormedSpace.exp ((-s) • Q) *ᵥ (Q *ᵥ fun l ↦ u l s)) i = _; rw [Matrix.mulVec_mulVec]
    have hb : ∑ j : Fin k, NormedSpace.exp ((-s) • Q) i j *
          (2 * (Q *ᵥ fun l ↦ halfLineFun (f l) s) j) = 2 * rhs i s := by
      change (NormedSpace.exp ((-s) • Q) *ᵥ ((2 : ℝ) • (Q *ᵥ fun l ↦ halfLineFun (f l) s))) i = _
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]; rfl
    rw [Finset.sum_add_distrib, h1]; simp_rw [mul_add, Finset.sum_add_distrib, ha, hb]; ring
  have hw_eq_zero (i : Fin k) {t : ℝ} (ht : 0 ≤ t) : w i t = 0 := by
    rcases eq_or_lt_of_le ht with rfl | htpos
    · exact hw0 i
    · obtain ⟨_, -, hslope⟩ := exists_hasDerivAt_eq_slope (w i) (fun _ ↦ 0) htpos
        (hw_cont i).continuousOn (fun s hs ↦ hw_deriv i hs.1)
      rw [hw0 i, sub_zero, sub_zero] at hslope
      exact (div_eq_zero_iff.mp hslope.symm).resolve_right htpos.ne'
  have hg_eq (i : Fin k) {t : ℝ} (ht : 0 ≤ t) :
      g i t = kelvinNegBranch hk hc f i (ENNReal.ofReal t) := by
    have hvec_eq : NormedSpace.exp ((-t) • Q) *ᵥ (fun j ↦ u j t) =
        (2 : ℝ) • ∫ r in (0 : ℝ)..t,
          (NormedSpace.exp ((-r) • Q) * Q) *ᵥ fun j ↦ f j (ENNReal.ofReal r) := by
      ext j
      have hwj := hw_eq_zero j ht; dsimp only [w] at hwj
      have hproj := ((ContinuousLinearMap.proj (R := ℝ) j).intervalIntegral_comp_comm
        ((continuous_pi hrhs_cont).intervalIntegrable (μ := volume) 0 t)).symm
      rw [Pi.smul_apply, smul_eq_mul]
      change (NormedSpace.exp ((-t) • Q) *ᵥ fun l ↦ u l t) j =
        2 * (ContinuousLinearMap.proj (R := ℝ) j)
          (∫ r in (0 : ℝ)..t, (NormedSpace.exp ((-r) • Q) * Q) *ᵥ fun l ↦ halfLineFun (f l) r)
      rw [hproj]; simp only [ContinuousLinearMap.proj_apply]; linarith
    have hmul := congrArg (fun v ↦ (NormedSpace.exp (t • Q) *ᵥ v) i) hvec_eq
    rw [Matrix.mulVec_mulVec, ← Matrix.exp_add_smul, add_neg_cancel, zero_smul, exp_zero_mat,
      Matrix.one_mulVec, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at hmul
    dsimp only [Q] at hmul
    rw [← kelvinIntegralVec_eq_exp_mul c f t] at hmul
    rw [kelvinNegBranch_ofReal hk hc f i ht]
    dsimp only [u] at hmul; rw [halfLineFun_apply] at hmul; linarith
  ext i x
  cases x using EReal.rec with
  | top =>
      have ht := congrArg (fun φ : FkSpace k ↦ φ i ⊤) hR
      rw [restrictionOp_apply, EReal.coe_ennreal_top] at ht
      simpa only [kelvinExtensionOp_apply_top] using ht
  | coe y =>
      rcases le_or_gt 0 y with hy | hy
      · rw [hfExt_pos i hy, kelvinExtensionOp_apply_nonneg hk hc f i hy]; rfl
      · have hy' : 0 ≤ -y := neg_nonneg.mpr hy.le
        rw [show (y : EReal) = ((-(-y) : ℝ) : EReal) by simp,
          kelvinExtensionOp_apply_neg_of_nonneg hk hc f i hy']
        exact hg_eq i hy'
  | bot =>
      have h1 := ((fExt i).continuous.tendsto ⊥).comp EReal.tendsto_coe_atBot
      have h2 := ((kelvinExtensionOp hk hc f i).continuous.tendsto ⊥).comp EReal.tendsto_coe_atBot
      refine tendsto_nhds_unique h1 (h2.congr' ?_)
      filter_upwards [eventually_lt_atBot (0 : ℝ)] with y hy
      have hy' : 0 ≤ -y := neg_nonneg.mpr hy.le
      dsimp only [Function.comp_apply]
      rw [show (y : EReal) = ((-(-y) : ℝ) : EReal) by simp,
        kelvinExtensionOp_apply_neg_of_nonneg hk hc f i hy']
      exact (hg_eq i hy').symm

/-- **Lemma 4.2 (`\label{coo:lem1}`)**: for every $f \in D(A^{\mathrm{s\text{-}o}}_c)$, there
exists a unique extension $f_{\mathrm{ext}} \in \mathfrak{G}_k$ such that
$R C_D(t) f_{\mathrm{ext}} \in D(A^{\mathrm{s\text{-}o}}_c)$ for all $t \in \mathbb{R}$.
Moreover, every coordinate lies in `laplacianEReal.domain` and
$\|f_{\mathrm{ext}}\|_{\mathfrak{G}_k} \le M(c) \|f\|_{\mathfrak{F}_k}$ (`\eqref{coo:8}`). -/
theorem existsUnique_kelvinExtension (hk : 2 ≤ k) {c : Fin k → ℝ} (hc : ∀ i, 0 < c i)
    {f : FkSpace k} (hf : f ∈ (nonStickySnappingOutGenerator k c).domain) :
    (∃! fExt : GkSpace k,
      restrictionOp k fExt = f ∧
        ∀ t : ℝ, restrictionOp k (productCosineFamily k t fExt) ∈
          (nonStickySnappingOutGenerator k c).domain) ∧
    (∀ fExt : GkSpace k, restrictionOp k fExt = f →
      (∀ t : ℝ, restrictionOp k (productCosineFamily k t fExt) ∈
        (nonStickySnappingOutGenerator k c).domain) →
      (∀ i : Fin k, fExt i ∈ laplacianEReal.domain) ∧
        ‖fExt‖ ≤ kelvinBoundConst hk c * ‖f‖) := by
  refine ⟨⟨kelvinExtensionOp hk hc f,
    ⟨restrictionOp_kelvinExtensionOp hk hc f,
      restrictionOp_productCosineFamily_kelvinExtensionOp_mem_domain hk hc hf⟩,
    fun _ ⟨hR, hinv⟩ ↦ kelvinExtension_unique hk hc hf hR hinv⟩, fun fExt hR hinv ↦ ?_⟩
  rw [kelvinExtension_unique hk hc hf hR hinv]
  exact ⟨kelvinExtensionOp_mem_laplacianEReal_domain hk hc hf,
    (ContinuousLinearMap.le_opNorm _ f).trans
      (mul_le_mul_of_nonneg_right (norm_kelvinExtensionOp_le hk hc) (norm_nonneg f))⟩

end UniquenessAndLemma42

/-! ### 3. Theorem 4.3 (`\label{coo:thm2}`, `\eqref{coo:16}`) and bound `\eqref{coo:2}` -/

section GenerationTheorem

variable {k : ℕ}

/-- Invariance identity `C_D(s) E f = E R C_D(s) E f` on the dense domain `D(A^{s-o}_c)`. -/
theorem productCosineFamily_kelvinExtensionOp_eq_of_mem_domain (hk : 2 ≤ k) {c : Fin k → ℝ}
    (hc : ∀ i, 0 < c i) {f : FkSpace k} (hf : f ∈ (nonStickySnappingOutGenerator k c).domain)
    (s : ℝ) :
    productCosineFamily k s (kelvinExtensionOp hk hc f) =
      kelvinExtensionOp hk hc
        (restrictionOp k (productCosineFamily k s (kelvinExtensionOp hk hc f))) := by
  refine kelvinExtension_unique hk hc
    (restrictionOp_productCosineFamily_kelvinExtensionOp_mem_domain hk hc hf s) rfl fun t ↦ ?_
  have hdal : restrictionOp k (productCosineFamily k t
      (productCosineFamily k s (kelvinExtensionOp hk hc f))) =
      (2 : ℝ)⁻¹ •
        (restrictionOp k (productCosineFamily k (t + s) (kelvinExtensionOp hk hc f)) +
          restrictionOp k (productCosineFamily k (t - s) (kelvinExtensionOp hk hc f))) := by
    rw [← map_add, ← (productCosineFamily k).dAlembert_apply t s (kelvinExtensionOp hk hc f),
      map_smul, smul_smul]; norm_num
  rw [hdal]
  exact (nonStickySnappingOutGenerator k c).domain.smul_mem (2 : ℝ)⁻¹ <|
    (nonStickySnappingOutGenerator k c).domain.add_mem
      (restrictionOp_productCosineFamily_kelvinExtensionOp_mem_domain hk hc hf (t + s))
      (restrictionOp_productCosineFamily_kelvinExtensionOp_mem_domain hk hc hf (t - s))

/-- Operator-level Kelvin invariance `C_D(s) ∘ E = E ∘ R ∘ C_D(s) ∘ E` on all of `FkSpace k`. -/
theorem productCosineFamily_comp_kelvinExtensionOp_clm (hk : 2 ≤ k) {c : Fin k → ℝ}
    (hc : ∀ i, 0 < c i) (s : ℝ) :
    (productCosineFamily k s).comp (kelvinExtensionOp hk hc) =
      (kelvinExtensionOp hk hc).comp
        ((restrictionOp k).comp ((productCosineFamily k s).comp (kelvinExtensionOp hk hc))) :=
  ContinuousLinearMap.ext fun f ↦ congrFun
    (Continuous.ext_on (dense_nonStickySnappingOutGenerator_domain c)
      ((productCosineFamily k s).continuous.comp (kelvinExtensionOp hk hc).continuous)
      ((kelvinExtensionOp hk hc).continuous.comp
        ((restrictionOp k).continuous.comp
          ((productCosineFamily k s).continuous.comp (kelvinExtensionOp hk hc).continuous)))
      fun _ hf ↦ productCosineFamily_kelvinExtensionOp_eq_of_mem_domain hk hc hf s) f

/-- **Theorem 4.3 (`\label{coo:thm2}`, `\eqref{coo:16}`)**: the strongly continuous cosine family
$\{\mathrm{Cos}_{A^{\mathrm{s\text{-}o}}_c}(t) = R C_D(t) E, t \in \mathbb{R}\}$ on
$\mathfrak{F}_k$. -/
def snappingOutCosineFamily (hk : 2 ≤ k) {c : Fin k → ℝ} (hc : ∀ i, 0 < c i) :
    StronglyContinuousCosineFamily (FkSpace k) :=
  StronglyContinuousCosineFamily.ofKelvin (productCosineFamily k) (restrictionOp k)
    (kelvinExtensionOp hk hc) (restrictionOp_comp_kelvinExtensionOp hk hc)
    (productCosineFamily_comp_kelvinExtensionOp_clm hk hc)

/-- Explicit abstract Kelvin formula `\eqref{coo:16}`:
`snappingOutCosineFamily hk hc t f = R (C_D(t) (E f))`. -/
@[simp, grind =]
theorem snappingOutCosineFamily_apply (hk : 2 ≤ k) {c : Fin k → ℝ} (hc : ∀ i, 0 < c i)
    (t : ℝ) (f : FkSpace k) :
    snappingOutCosineFamily hk hc t f =
      restrictionOp k (productCosineFamily k t (kelvinExtensionOp hk hc f)) :=
  StronglyContinuousCosineFamily.ofKelvin_apply _ _ _ _ _ t f

/-- `snappingOutCosineFamily hk hc` coincides with `StronglyContinuousCosineFamily.ofKelvinOfDense`
built directly from the dense domain `D(A^{s-o}_c)`. -/
theorem snappingOutCosineFamily_eq_ofKelvinOfDense (hk : 2 ≤ k) {c : Fin k → ℝ}
    (hc : ∀ i, 0 < c i) :
    snappingOutCosineFamily hk hc =
      StronglyContinuousCosineFamily.ofKelvinOfDense (productCosineFamily k) (restrictionOp k)
        (kelvinExtensionOp hk hc) (restrictionOp_comp_kelvinExtensionOp hk hc)
        (dense_nonStickySnappingOutGenerator_domain c)
        (fun s _ hf ↦ productCosineFamily_kelvinExtensionOp_eq_of_mem_domain hk hc hf s) := by
  ext t f
  rw [snappingOutCosineFamily_apply, StronglyContinuousCosineFamily.ofKelvinOfDense_apply]

/-- Uniform operator-norm bound `‖Cos_{A^{s-o}_c}(t)‖ ≤ M(c)` for all `t : ℝ`. -/
theorem snappingOutCosineFamily_hasUniformBound (hk : 2 ≤ k) {c : Fin k → ℝ} (hc : ∀ i, 0 < c i) :
    (snappingOutCosineFamily hk hc).HasUniformBound (kelvinBoundConst hk c) := by
  have hkb := StronglyContinuousCosineFamily.hasUniformBound_ofKelvin
    (productCosineFamily k) (restrictionOp k) (kelvinExtensionOp hk hc)
    (restrictionOp_comp_kelvinExtensionOp hk hc)
    (productCosineFamily_comp_kelvinExtensionOp_clm hk hc) (productCosineFamily_hasUniformBound k)
  rw [StronglyContinuousCosineFamily.hasUniformBound_iff]
  refine ⟨zero_le_one.trans (one_le_kelvinBoundConst hk hc), fun t ↦ (hkb.norm_le t).trans ?_⟩
  have hR := norm_restrictionOp_le k
  have hE := norm_kelvinExtensionOp_le hk hc
  have hEnn : 0 ≤ ‖kelvinExtensionOp hk hc‖ := norm_nonneg _
  nlinarith

/-- **Scale-invariant uniform bound (`\eqref{coo:2}`)**: for any `ε > 0`, the cosine family
generated by $A^{\mathrm{s\text{-}o}}_{\varepsilon^{-1} c}$ is uniformly bounded by the
$\varepsilon$-independent constant $M(c) = \mathrm{kelvinBoundConst}\,hk\,c$. -/
theorem snappingOutCosineFamily_scaled_hasUniformBound (hk : 2 ≤ k) {c : Fin k → ℝ}
    (hc : ∀ i, 0 < c i) {ε : ℝ} (hε : 0 < ε) :
    (snappingOutCosineFamily hk (c := ε⁻¹ • c)
      (fun i ↦ mul_pos (inv_pos.mpr hε) (hc i))).HasUniformBound (kelvinBoundConst hk c) := by
  rw [← kelvinBoundConst_smul hk c (inv_pos.mpr hε)]
  exact snappingOutCosineFamily_hasUniformBound hk (c := ε⁻¹ • c)
    (fun i ↦ mul_pos (inv_pos.mpr hε) (hc i))

/-- **Theorem 4.3 (`\label{coo:thm2}`, generator identification)**: the infinitesimal generator of
`snappingOutCosineFamily hk hc` equals `nonStickySnappingOutGenerator k c`. -/
theorem snappingOutCosineFamily_generator_eq (hk : 2 ≤ k) {c : Fin k → ℝ} (hc : ∀ i, 0 < c i) :
    (snappingOutCosineFamily hk hc).generator = nonStickySnappingOutGenerator k c := by
  have hle : nonStickySnappingOutGenerator k c ≤ (snappingOutCosineFamily hk hc).generator := by
    refine ⟨fun f hf ↦ ?_, fun f₁ f₂ h12 ↦ ?_⟩
    · rw [(snappingOutCosineFamily hk hc).generator_domain]
      exact (StronglyContinuousCosineFamily.mem_ofKelvin_domain_of_mem_domain
        (productCosineFamily k) (restrictionOp k) (kelvinExtensionOp hk hc)
        (restrictionOp_comp_kelvinExtensionOp hk hc)
        (productCosineFamily_comp_kelvinExtensionOp_clm hk hc)
        (kelvinExtensionOp_mem_productCosineFamily_domain hk hc hf)).1
    · have hE := kelvinExtensionOp_mem_productCosineFamily_domain hk hc f₁.2
      have hmem := StronglyContinuousCosineFamily.mem_ofKelvin_domain_of_mem_domain
        (productCosineFamily k) (restrictionOp k) (kelvinExtensionOp hk hc)
        (restrictionOp_comp_kelvinExtensionOp hk hc)
        (productCosineFamily_comp_kelvinExtensionOp_clm hk hc) hE
      have hf2_eq : f₂ = ⟨f₁.1, by
          rw [(snappingOutCosineFamily hk hc).generator_domain]; exact hmem.1⟩ :=
        Subtype.ext h12.symm
      rw [hf2_eq]
      dsimp only [snappingOutCosineFamily]
      rw [hmem.2]
      ext i x
      rw [nonStickySnappingOutGenerator_apply, restrictionOp_apply]
      change halfLineLaplacian (f₁.2.1 i) x = restrictEReal ((productCosineFamily k).generator
        ⟨kelvinExtensionOp hk hc f₁.1, by rw [(productCosineFamily k).generator_domain]; exact hE⟩
        i) x
      rw [productCosineFamily_generator_apply k ⟨kelvinExtensionOp hk hc f₁.1, hE⟩ i,
        ← halfLineLaplacian_restrictEReal
          (kelvinExtensionOp_mem_laplacianEReal_domain hk hc f₁.2 i)]
      have hreq : restrictEReal (kelvinExtensionOp hk hc f₁.1 i) = f₁.1 i :=
        congrFun (restrictionOp_kelvinExtensionOp hk hc f₁.1) i
      exact congrArg (fun φ : C(ℝ≥0∞, ℝ) ↦ φ x)
        (halfLineLaplacian_eq _ fun y hy ↦ by rw [halfLineLaplacian_ofReal _ hy, hreq])
  have hM := snappingOutCosineFamily_hasUniformBound hk hc
  have hb := (snappingOutCosineFamily hk hc).weierstrassSemigroup_hasGrowthBound hM
  have hgenW := (snappingOutCosineFamily hk hc).weierstrassSemigroup_generator_eq hM
  have hsurj : Function.Surjective fun f : (nonStickySnappingOutGenerator k c).domain ↦
      (1 : ℝ) • (f : FkSpace k) - nonStickySnappingOutGenerator k c f := fun g ↦
    ⟨⟨snappingOutResolventFun hk (fun _ ↦ le_rfl) (fun _ ↦ one_pos) (fun i ↦ (hc i).le) one_pos g,
        snappingOutResolventFun_mem_domain hk (fun _ ↦ le_rfl) (fun _ ↦ one_pos)
          (fun i ↦ (hc i).le) one_pos g⟩,
      smul_sub_snappingOutGenerator_resolventFun hk (fun _ ↦ le_rfl) (fun _ ↦ one_pos)
        (fun i ↦ (hc i).le) one_pos g⟩
  have heq := ((snappingOutCosineFamily hk hc).weierstrassSemigroup hM
    ).generator_eq_of_le_of_surjective hb zero_lt_one (hgenW.symm ▸ hle) hsurj
  exact (hgenW ▸ heq).symm

/-- The Weierstrass semigroup associated with `snappingOutCosineFamily hk hc` coincides with
the Feller contraction semigroup `nonStickySnappingOutFkSemigroup hk hc`. -/
theorem snappingOutCosineFamily_weierstrassSemigroup_eq (hk : 2 ≤ k) {c : Fin k → ℝ}
    (hc : ∀ i, 0 < c i) :
    (snappingOutCosineFamily hk hc).weierstrassSemigroup
        (snappingOutCosineFamily_hasUniformBound hk hc) =
      (nonStickySnappingOutFkSemigroup hk hc).toStronglyContinuousSemigroup :=
  StronglyContinuousSemigroup.eq_of_generator_eq <| by
    rw [(snappingOutCosineFamily hk hc).weierstrassSemigroup_generator_eq,
      snappingOutCosineFamily_generator_eq hk hc,
      nonStickySnappingOutFkSemigroup_generator_eq hk hc]

end GenerationTheorem

/-! ### 4. Remark 1: Invariant extension subspace and cosine-family isomorphism -/

section Remark1

variable {k : ℕ}

/-- **Remark 1 (intertwining / invariance identity)**: for all $t \in \mathbb{R}$ and all
$f \in \mathfrak{F}_k$, $C_D(t) E f = E \, \mathrm{Cos}_{A^{\mathrm{s\text{-}o}}_c}(t) f$. -/
theorem productCosineFamily_comp_kelvinExtensionOp (hk : 2 ≤ k) {c : Fin k → ℝ}
    (hc : ∀ i, 0 < c i) (t : ℝ) (f : FkSpace k) :
    productCosineFamily k t (kelvinExtensionOp hk hc f) =
      kelvinExtensionOp hk hc (snappingOutCosineFamily hk hc t f) := by
  rw [snappingOutCosineFamily_apply]
  exact congrArg (fun L : FkSpace k →L[ℝ] GkSpace k ↦ L f)
    (productCosineFamily_comp_kelvinExtensionOp_clm hk hc t)

/-- **Remark 1 (subspace invariance)**: the range of `kelvinExtensionOp hk hc` is invariant
under every operator `productCosineFamily k t`. -/
theorem productCosineFamily_mapsTo_range_kelvinExtensionOp (hk : 2 ≤ k) {c : Fin k → ℝ}
    (hc : ∀ i, 0 < c i) (t : ℝ) {g : GkSpace k}
    (hg : g ∈ LinearMap.range (kelvinExtensionOp hk hc).toLinearMap) :
    productCosineFamily k t g ∈ LinearMap.range (kelvinExtensionOp hk hc).toLinearMap := by
  rcases hg with ⟨f, rfl⟩
  exact ⟨snappingOutCosineFamily hk hc t f,
    (productCosineFamily_comp_kelvinExtensionOp hk hc t f).symm⟩

/-- The range of `kelvinExtensionOp hk hc` is a closed subspace of `GkSpace k`. -/
theorem isClosed_range_kelvinExtensionOp (hk : 2 ≤ k) {c : Fin k → ℝ} (hc : ∀ i, 0 < c i) :
    IsClosed (LinearMap.range (kelvinExtensionOp hk hc).toLinearMap : Set (GkSpace k)) := by
  have heq : (LinearMap.range (kelvinExtensionOp hk hc).toLinearMap : Set (GkSpace k)) =
      (fun g : GkSpace k ↦ g - kelvinExtensionOp hk hc (restrictionOp k g)) ⁻¹' {0} := by
    ext g
    simp only [SetLike.mem_coe, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
      Set.mem_preimage, Set.mem_singleton_iff, sub_eq_zero]
    exact ⟨fun ⟨f, hf⟩ ↦ by rw [← hf, restrictionOp_kelvinExtensionOp],
      fun h ↦ ⟨restrictionOp k g, h.symm⟩⟩
  rw [heq]
  exact isClosed_singleton.preimage
    (continuous_id.sub ((kelvinExtensionOp hk hc).continuous.comp (restrictionOp k).continuous))

/-- **Remark 1 (topological linear isomorphism onto the extension subspace)**:
`kelvinExtensionOp hk hc` induces a continuous linear equivalence between `FkSpace k` and its
closed range in `GkSpace k`, with inverse given by `restrictionOp k`. -/
def kelvinExtensionEquivRange (hk : 2 ≤ k) {c : Fin k → ℝ} (hc : ∀ i, 0 < c i) :
    FkSpace k ≃L[ℝ] LinearMap.range (kelvinExtensionOp hk hc).toLinearMap where
  toFun f := ⟨kelvinExtensionOp hk hc f, ⟨f, rfl⟩⟩
  invFun g := restrictionOp k g.1
  map_add' f₁ f₂ := Subtype.ext (map_add (kelvinExtensionOp hk hc) f₁ f₂)
  map_smul' r f := Subtype.ext (map_smul (kelvinExtensionOp hk hc) r f)
  left_inv f := restrictionOp_kelvinExtensionOp hk hc f
  right_inv g := by
    rcases g with ⟨_, ⟨f, rfl⟩⟩
    exact Subtype.ext (by simp)
  continuous_toFun := (kelvinExtensionOp hk hc).continuous.subtype_mk _
  continuous_invFun := (restrictionOp k).continuous.comp continuous_subtype_val

/-- **Remark 1 (conjugation)**: `snappingOutCosineFamily hk hc` is conjugated by
`kelvinExtensionEquivRange hk hc` to the restriction of `productCosineFamily k` to
`LinearMap.range (kelvinExtensionOp hk hc).toLinearMap`. -/
theorem snappingOutCosineFamily_eq_conj_range (hk : 2 ≤ k) {c : Fin k → ℝ} (hc : ∀ i, 0 < c i)
    (t : ℝ) (f : FkSpace k) :
    snappingOutCosineFamily hk hc t f =
      (kelvinExtensionEquivRange hk hc).symm
        ⟨productCosineFamily k t (kelvinExtensionEquivRange hk hc f),
          productCosineFamily_mapsTo_range_kelvinExtensionOp hk hc t
            (kelvinExtensionEquivRange hk hc f).2⟩ :=
  snappingOutCosineFamily_apply hk hc t f

end Remark1

/-! ### 5. Concrete non-vacuity witnesses on $k = 2$ and $k = 3$ rays -/

section Witnesses

/-- Concrete `k = 2` witness: for unit permeabilities `c = (1, 1)`, `snappingOutCosineFamily`
satisfies the exact universal bound `5` from Section 4.1 (`kelvinBoundConst = 5`). -/
theorem snappingOutCosineFamily_ones_fin_two_hasUniformBound_five :
    (snappingOutCosineFamily (le_refl 2) (c := fun _ : Fin 2 ↦ (1 : ℝ))
      (fun _ ↦ one_pos)).HasUniformBound 5 := by
  simpa only [kelvinBoundConst_ones_fin_two] using
    snappingOutCosineFamily_hasUniformBound (le_refl 2) (c := fun _ : Fin 2 ↦ (1 : ℝ))
      (fun _ ↦ one_pos)

/-- Concrete `k = 3` non-vacuity witness with asymmetric permeabilities `c = ![1, 2, 3]`:
Theorem 4.3 yields a uniformly bounded strongly continuous cosine family generating
`nonStickySnappingOutGenerator 3 c` whose Weierstrass semigroup equals
`nonStickySnappingOutFkSemigroup`. -/
theorem exists_snappingOutCosineFamily_witness_fin_three :
    ∃ (c : Fin 3 → ℝ) (hc : ∀ i, 0 < c i) (C : StronglyContinuousCosineFamily (FkSpace 3))
      (hM : C.HasUniformBound (kelvinBoundConst (by omega : 2 ≤ 3) c)),
      C.generator = nonStickySnappingOutGenerator 3 c ∧
        C.weierstrassSemigroup hM =
          (nonStickySnappingOutFkSemigroup (by omega : 2 ≤ 3) hc).toStronglyContinuousSemigroup :=
  ⟨![1, 2, 3], fun i ↦ by fin_cases i <;> norm_num,
    snappingOutCosineFamily (by omega : 2 ≤ 3) (c := ![1, 2, 3])
      (fun i ↦ by fin_cases i <;> norm_num),
    snappingOutCosineFamily_hasUniformBound (by omega : 2 ≤ 3) _,
    snappingOutCosineFamily_generator_eq (by omega : 2 ≤ 3) _,
    snappingOutCosineFamily_weierstrassSemigroup_eq (by omega : 2 ≤ 3) _⟩

end Witnesses

end Papers.arxiv_2406_16800
