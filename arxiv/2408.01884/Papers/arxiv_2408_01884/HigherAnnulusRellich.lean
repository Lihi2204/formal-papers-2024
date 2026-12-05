module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Gesztesy, Michael M. H. Pang,
   "Optimal power‐weighted Birman–Hardy–Rellich‐type inequalities on finite intervals and
   annuli", arXiv:2408.01884, https://arxiv.org/abs/2408.01884, DOI:
   https://doi.org/10.1112/blms.70063. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2408_01884.AnnulusRellich

public import PaperLib.Analysis.Harmonic.Polyharmonic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Higher-Order Birman--Hardy--Rellich Inequalities on Annuli and Punctured Space

This module formalizes the iterated higher-order power-weighted Rellich and Hardy--Rellich
inequalities on multi-dimensional annuli and punctured space `ℝ^n \ {0}` from Section 4 of
Fritz Gesztesy and Michael M. H. Pang, *Optimal Power-Weighted Birman--Hardy--Rellich-type
Inequalities on Finite Intervals and Annuli* (`arXiv:2408.01884`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2408.01884».neg_laplacian_iterate_eq_iteratedLaplacian`,
  `Papers.«arxiv-2408.01884».norm_neg_laplacian_iterate_eq`:
  identification of iterated `-Δ` with `InnerProductSpace.iteratedLaplacian`.
* `Papers.«arxiv-2408.01884».higherAnnulusRellich_ineq_smooth_rclike`,
  `Papers.«arxiv-2408.01884».higherAnnulusRellich_ineq_smooth`,
  `Papers.«arxiv-2408.01884».higherSpaceRellich_ineq_smooth_rclike`,
  `Papers.«arxiv-2408.01884».higherSpaceRellich_ineq_smooth`:
  iterated higher-order power-weighted Rellich inequalities on `annulusSet n r₁ r₂` and
  `ℝ^n \ {0}` (Theorem `\lb{t4.7}`, eqs. `\lb{1.11}`--`\lb{1.12}`, `\lb{4.18}`, `\lb{4.20}`).
* `Papers.«arxiv-2408.01884».higherAnnulusHardyRellich_ineq_smooth_rclike`,
  `Papers.«arxiv-2408.01884».higherAnnulusHardyRellich_ineq_smooth`,
  `Papers.«arxiv-2408.01884».higherSpaceHardyRellich_ineq_smooth_rclike`,
  `Papers.«arxiv-2408.01884».higherSpaceHardyRellich_ineq_smooth`:
  iterated higher-order power-weighted Hardy--Rellich inequalities on `annulusSet n r₁ r₂` and
  `ℝ^n \ {0}` (Theorem `\lb{t4.8}`, eqs. `\lb{1.13}`, `\lb{4.24}`--`\lb{4.25}`).
* `Papers.«arxiv-2408.01884».rellichGamma_nonneg_iff`,
  `Papers.«arxiv-2408.01884».rellichBetaTilde_eq_rellichGamma_sq`,
  `Papers.«arxiv-2408.01884».higherSpaceRellich_ineq_explicit_rclike`,
  `Papers.«arxiv-2408.01884».higherSpaceRellich_ineq_explicit`,
  `Papers.«arxiv-2408.01884».higherSpaceHardyRellich_ineq_explicit_rclike`,
  `Papers.«arxiv-2408.01884».higherSpaceHardyRellich_ineq_explicit`:
  explicit constant evaluation on `[4m - n, n]` and `[2 + 4m - n, n + 2]`
  (Corollary `\lb{c4.9}`, eqs. `\lb{4.30}`--`\lb{4.36}`).
* `Papers.«arxiv-2408.01884».higherSpaceRellich_ineq_daviesHinz`,
  `Papers.«arxiv-2408.01884».higherSpaceRellich_ineq_barbatis`,
  `Papers.«arxiv-2408.01884».higherSpaceHardyRellich_ineq_daviesHinz`,
  `Papers.«arxiv-2408.01884».higherSpaceHardyRellich_ineq_barbatis`:
  subinterval specializations of Davies--Hinz and Barbatis (Remark `\lb{r4.10}`).

## Source correspondence

Formalizes lines 1094--1278 of `main.tex` (`arXiv:2408.01884`):
* Theorem 4.7 (`\lb{t4.7}`, eqs. `\lb{1.11}`--`\lb{1.12}`, `\lb{4.18}`--`\lb{4.23}`):
  `higherAnnulusRellich_ineq_smooth_rclike`, `higherAnnulusRellich_ineq_smooth`,
  `higherSpaceRellich_ineq_smooth_rclike`, `higherSpaceRellich_ineq_smooth`.
* Theorem 4.8 (`\lb{t4.8}`, eqs. `\lb{1.13}`, `\lb{4.24}`--`\lb{4.29}`):
  `higherAnnulusHardyRellich_ineq_smooth_rclike`, `higherAnnulusHardyRellich_ineq_smooth`,
  `higherSpaceHardyRellich_ineq_smooth_rclike`, `higherSpaceHardyRellich_ineq_smooth`.
* Corollary 4.9 (`\lb{c4.9}`, eqs. `\lb{4.30}`--`\lb{4.36}`):
  `rellichGamma_nonneg_iff`, `rellichBetaTilde_eq_rellichGamma_sq`,
  `higherSpaceRellich_ineq_explicit_rclike`, `higherSpaceRellich_ineq_explicit`,
  `higherSpaceHardyRellich_ineq_explicit_rclike`, `higherSpaceHardyRellich_ineq_explicit`.
* Remark 4.10 (`\lb{r4.10}`):
  `higherSpaceRellich_ineq_daviesHinz`, `higherSpaceRellich_ineq_barbatis`,
  `higherSpaceHardyRellich_ineq_daviesHinz`, `higherSpaceHardyRellich_ineq_barbatis`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_01884

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Laplacian RealInnerProductSpace Topology

/-! ### Iterated negative Laplacian, support, and smoothness helpers -/

private lemma laplacian_neg_one_pow_smul {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (m : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → 𝕜) :
    Δ (((-1 : ℝ) ^ m) • g) = ((-1 : ℝ) ^ m) • Δ g := by
  rcases Nat.even_or_odd m with hm | hm
  · rw [hm.neg_one_pow, one_smul, one_smul]
  · rw [hm.neg_one_pow, neg_one_smul, InnerProductSpace.laplacian_neg, neg_one_smul]

/-- Iterated negative Laplacian `(-Δ)^m f` equals `(-1)^m • iteratedLaplacian m f`. -/
theorem neg_laplacian_iterate_eq_iteratedLaplacian {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (m : ℕ) (f : EuclideanSpace ℝ (Fin n) → 𝕜) :
    ((fun g : EuclideanSpace ℝ (Fin n) → 𝕜 ↦ -Δ g)^[m] f) =
      ((-1 : ℝ) ^ m) • InnerProductSpace.iteratedLaplacian m f := by
  induction m with
  | zero => simp [InnerProductSpace.iteratedLaplacian_zero]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, laplacian_neg_one_pow_smul,
      InnerProductSpace.iteratedLaplacian_succ]
    ext x
    simp [pow_succ]

/-- Pointwise norm of `(-Δ)^m f` equals the pointwise norm of `iteratedLaplacian m f`. -/
theorem norm_neg_laplacian_iterate_eq {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (m : ℕ) (f : EuclideanSpace ℝ (Fin n) → 𝕜) (x : EuclideanSpace ℝ (Fin n)) :
    ‖((fun g : EuclideanSpace ℝ (Fin n) → 𝕜 ↦ -Δ g)^[m] f) x‖ =
      ‖InnerProductSpace.iteratedLaplacian m f x‖ := by
  rw [neg_laplacian_iterate_eq_iteratedLaplacian, Pi.smul_apply, norm_smul,
    Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul]

private lemma tsupport_neg_laplacian_iterate_subset {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (m : ℕ) (f : EuclideanSpace ℝ (Fin n) → 𝕜) :
    tsupport ((fun g : EuclideanSpace ℝ (Fin n) → 𝕜 ↦ -Δ g)^[m] f) ⊆ tsupport f := by
  induction m with
  | zero => exact Subset.rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', tsupport_neg]
    exact (TauCeti.tsupport_laplacian_subset _).trans ih

private lemma hasCompactSupport_neg_laplacian_iterate {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (m : ℕ) {f : EuclideanSpace ℝ (Fin n) → 𝕜} (hsupp : HasCompactSupport f) :
    HasCompactSupport ((fun g : EuclideanSpace ℝ (Fin n) → 𝕜 ↦ -Δ g)^[m] f) :=
  hsupp.mono' ((subset_tsupport _).trans (tsupport_neg_laplacian_iterate_subset m f))

private lemma contDiff_neg_laplacian_iterate {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {m k : ℕ} {f : EuclideanSpace ℝ (Fin n) → 𝕜} (hf : ContDiff ℝ (k + 2 * m : ℕ) f) :
    ContDiff ℝ k ((fun g : EuclideanSpace ℝ (Fin n) → 𝕜 ↦ -Δ g)^[m] f) := by
  rw [neg_laplacian_iterate_eq_iteratedLaplacian]
  exact (hf.iteratedLaplacian (m := m) (k := (k : WithTop ℕ∞)) (by norm_cast)).const_smul
    ((-1 : ℝ) ^ m)

private lemma setIntegral_annulus_eq_integral_of_tsupport {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} {r₁ r₂ : ℝ} {g : EuclideanSpace ℝ (Fin n) → E}
    (hg0 : ∀ x ∉ annulusSet n r₁ r₂, g x = 0) :
    ∫ x in annulusSet n r₁ r₂, g x = ∫ x, g x := by
  rw [← MeasureTheory.integral_indicator (isOpen_annulusSet n r₁ r₂).measurableSet]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ annulusSet n r₁ r₂
  · simp [hx]
  · simp [hx, hg0 x hx]

private lemma tendsto_annulus_exhaustion_pair {r₁₀ r₂₀ : ℝ} (hr₁₀ : 0 < r₁₀) :
    Filter.Tendsto (fun k : ℕ ↦ (r₁₀ / ((k : ℝ) + 1), r₂₀ + (k : ℝ)))
      Filter.atTop ((nhdsWithin 0 (Set.Ioi 0)) ×ˢ Filter.atTop) := by
  refine Filter.Tendsto.prodMk ?_ ?_
  · rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall fun k ↦ div_pos hr₁₀ (by positivity)⟩
    simpa using tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  · exact Filter.Tendsto.add_atTop tendsto_const_nhds tendsto_natCast_atTop_atTop

private lemma tendsto_prod_finset {ι M : Type*} [CommMonoid M] [TopologicalSpace M]
    [ContinuousMul M] (s : Finset ι) {l : Filter ℕ} {f : ι → ℕ → M} {a : ι → M}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (a i))) :
    Filter.Tendsto (fun k ↦ ∏ i ∈ s, f i k) l (nhds (∏ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds (x := (1 : M))
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-! ### Theorem 4.7: Higher-order power-weighted Rellich inequalities -/

/-- Higher-order power-weighted Rellich inequality on `annulusSet n r₁ r₂` (`2 ≤ n`, `0 < r₁ < r₂`)
for compactly supported `C^{2m}` functions taking values in `[RCLike 𝕜]`
(Theorem `\lb{t4.7}`, eqs. `\lb{1.11}`, `\lb{4.18}`--`\lb{4.19}`). -/
theorem higherAnnulusRellich_ineq_smooth_rclike {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n)
    {α r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (m : ℕ)
    {f : EuclideanSpace ℝ (Fin n) → 𝕜} (hf : ContDiff ℝ (2 * m : ℕ) f)
    (hsupp : HasCompactSupport f) (hts : tsupport f ⊆ annulusSet n r₁ r₂) :
    (∏ j ∈ Finset.Icc 1 m, annulusRellichConst n (α - 4 * ((j : ℝ) - 1)) r₁ r₂) *
        ∫ x in annulusSet n r₁ r₂, ‖x‖ ^ (α - 4 * (m : ℝ)) * ‖f x‖ ^ 2 ≤
      ∫ x in annulusSet n r₁ r₂,
        ‖x‖ ^ α * ‖((fun g : EuclideanSpace ℝ (Fin n) → 𝕜 ↦ -Δ g)^[m] f) x‖ ^ 2 := by
  induction m generalizing f with
  | zero =>
    simp
  | succ m ih =>
    have hΔ_cd : ContDiff ℝ (2 * m : ℕ) (-Δ f) :=
      (hf.laplacian (m := (2 * m : ℕ)) (by
        exact_mod_cast (show 2 * m + 2 ≤ 2 * (m + 1) by omega))).neg
    have hΔ_supp : HasCompactSupport (-Δ f) := hsupp.laplacian.neg
    have hΔ_ts : tsupport (-Δ f) ⊆ annulusSet n r₁ r₂ := by
      rw [tsupport_neg]
      exact (TauCeti.tsupport_laplacian_subset f).trans hts
    have hih := ih hΔ_cd hΔ_supp hΔ_ts
    rw [← Function.iterate_succ_apply (fun g : EuclideanSpace ℝ (Fin n) → 𝕜 ↦ -Δ g) m f] at hih
    have hf2 : ContDiff ℝ 2 f := hf.of_le (by exact_mod_cast (show 2 ≤ 2 * (m + 1) by omega))
    have hbase := annulusRellich_ineq_smooth_rclike (α := α - 4 * (m : ℝ)) hn hr₁ hr₁₂ hf2 hsupp hts
    have hprod_nonneg :
        0 ≤ ∏ j ∈ Finset.Icc 1 m, annulusRellichConst n (α - 4 * ((j : ℝ) - 1)) r₁ r₂ :=
      Finset.prod_nonneg fun _ _ ↦ annulusRellichConst_nonneg _ _ _ _
    have hstep := (mul_le_mul_of_nonneg_left hbase hprod_nonneg).trans hih
    have hprod_succ :
        ∏ j ∈ Finset.Icc 1 (m + 1), annulusRellichConst n (α - 4 * ((j : ℝ) - 1)) r₁ r₂ =
          (∏ j ∈ Finset.Icc 1 m, annulusRellichConst n (α - 4 * ((j : ℝ) - 1)) r₁ r₂) *
            annulusRellichConst n (α - 4 * (m : ℝ)) r₁ r₂ := by
      rw [Finset.prod_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le m))]
      congr 2
      push_cast
      ring
    have hexp : α - 4 * (m : ℝ) - 4 = α - 4 * ((m + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    rwa [← mul_assoc, ← hprod_succ, hexp] at hstep

/-- Real-valued higher-order power-weighted Rellich inequality on `annulusSet n r₁ r₂`
(`2 ≤ n`, `0 < r₁ < r₂`) for compactly supported `C^{2m}` functions
(Theorem `\lb{t4.7}`, eqs. `\lb{1.11}`, `\lb{4.18}`). -/
theorem higherAnnulusRellich_ineq_smooth {n : ℕ} (hn : 2 ≤ n) {α r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (hr₁₂ : r₁ < r₂) (m : ℕ) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ (2 * m : ℕ) f)
    (hsupp : HasCompactSupport f) (hts : tsupport f ⊆ annulusSet n r₁ r₂) :
    (∏ j ∈ Finset.Icc 1 m, annulusRellichConst n (α - 4 * ((j : ℝ) - 1)) r₁ r₂) *
        ∫ x in annulusSet n r₁ r₂, ‖x‖ ^ (α - 4 * (m : ℝ)) * (f x) ^ 2 ≤
      ∫ x in annulusSet n r₁ r₂,
        ‖x‖ ^ α * (((fun g : EuclideanSpace ℝ (Fin n) → ℝ ↦ -Δ g)^[m] f) x) ^ 2 := by
  simpa [Real.norm_eq_abs, sq_abs] using
    higherAnnulusRellich_ineq_smooth_rclike (𝕜 := ℝ) hn hr₁ hr₁₂ m hf hsupp hts

/-- Higher-order power-weighted Rellich inequality on punctured space `ℝ^n \ {0}` (`2 ≤ n`) for
compactly supported `C^{2m}` functions taking values in `[RCLike 𝕜]`
(Theorem `\lb{t4.7}`, eqs. `\lb{1.12}`, `\lb{4.20}`, `\lb{4.23}`). -/
theorem higherSpaceRellich_ineq_smooth_rclike {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n)
    (α : ℝ) (m : ℕ) {f : EuclideanSpace ℝ (Fin n) → 𝕜} (hf : ContDiff ℝ (2 * m : ℕ) f)
    (hsupp : HasCompactSupport f) (h0 : 0 ∉ tsupport f) :
    (∏ j ∈ Finset.Icc 1 m, rellichBetaTilde n (α - 4 * ((j : ℝ) - 1))) *
        ∫ x, ‖x‖ ^ (α - 4 * (m : ℝ)) * ‖f x‖ ^ 2 ≤
      ∫ x, ‖x‖ ^ α * ‖((fun g : EuclideanSpace ℝ (Fin n) → 𝕜 ↦ -Δ g)^[m] f) x‖ ^ 2 := by
  obtain ⟨r₁₀, r₂₀, hr₁₀, hr₁₂₀, hts₀⟩ := exists_tsupport_subset_annulusSet hsupp h0
  have hts_iter : tsupport ((fun g : EuclideanSpace ℝ (Fin n) → 𝕜 ↦ -Δ g)^[m] f) ⊆ tsupport f :=
    tsupport_neg_laplacian_iterate_subset m f
  have hineq : ∀ k : ℕ,
      (∏ j ∈ Finset.Icc 1 m, annulusRellichConst n (α - 4 * ((j : ℝ) - 1))
          (r₁₀ / ((k : ℝ) + 1)) (r₂₀ + (k : ℝ))) *
          ∫ x, ‖x‖ ^ (α - 4 * (m : ℝ)) * ‖f x‖ ^ 2 ≤
        ∫ x, ‖x‖ ^ α * ‖((fun g : EuclideanSpace ℝ (Fin n) → 𝕜 ↦ -Δ g)^[m] f) x‖ ^ 2 := by
    intro k
    let r₁ := r₁₀ / ((k : ℝ) + 1)
    let r₂ := r₂₀ + (k : ℝ)
    have hr₁_pos : 0 < r₁ := div_pos hr₁₀ (by positivity)
    have hr₁₂ : r₁ < r₂ := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have h1 : r₁ ≤ r₁₀ := div_le_self hr₁₀.le hk1
      dsimp only [r₂]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hts_ann : tsupport f ⊆ annulusSet n r₁ r₂ := hts₀.trans fun x hx ↦ by
      have h1 : r₁ ≤ r₁₀ := div_le_self hr₁₀.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
      have h2 : r₂₀ ≤ r₂ := by dsimp only [r₂]; linarith [Nat.cast_nonneg (α := ℝ) k]
      exact mem_annulusSet.mpr ⟨h1.trans_lt (mem_annulusSet.mp hx).1,
        (mem_annulusSet.mp hx).2.trans_le h2⟩
    have hann := higherAnnulusRellich_ineq_smooth_rclike (α := α) hn hr₁_pos hr₁₂ m hf hsupp hts_ann
    have heqL :
        ∫ x in annulusSet n r₁ r₂, ‖x‖ ^ (α - 4 * (m : ℝ)) * ‖f x‖ ^ 2 =
          ∫ x, ‖x‖ ^ (α - 4 * (m : ℝ)) * ‖f x‖ ^ 2 :=
      setIntegral_annulus_eq_integral_of_tsupport fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hts_ann h)]
    have heqR :
        ∫ x in annulusSet n r₁ r₂,
            ‖x‖ ^ α * ‖((fun g : EuclideanSpace ℝ (Fin n) → 𝕜 ↦ -Δ g)^[m] f) x‖ ^ 2 =
          ∫ x, ‖x‖ ^ α * ‖((fun g : EuclideanSpace ℝ (Fin n) → 𝕜 ↦ -Δ g)^[m] f) x‖ ^ 2 :=
      setIntegral_annulus_eq_integral_of_tsupport fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hts_ann (hts_iter h))]
    rwa [heqL, heqR] at hann
  have htend_pair := tendsto_annulus_exhaustion_pair (r₂₀ := r₂₀) hr₁₀
  have htend_prod : Filter.Tendsto (fun k : ℕ ↦
      ∏ j ∈ Finset.Icc 1 m, annulusRellichConst n (α - 4 * ((j : ℝ) - 1))
        (r₁₀ / ((k : ℝ) + 1)) (r₂₀ + (k : ℝ)))
      Filter.atTop (nhds (∏ j ∈ Finset.Icc 1 m, rellichBetaTilde n (α - 4 * ((j : ℝ) - 1)))) :=
    tendsto_prod_finset (Finset.Icc 1 m) fun j _ ↦
      (tendsto_annulusRellichConst_nhdsGT_atTop n _).comp htend_pair
  exact le_of_tendsto (htend_prod.mul tendsto_const_nhds) (Filter.Eventually.of_forall hineq)

/-- Real-valued higher-order power-weighted Rellich inequality on punctured space `ℝ^n \ {0}`
(`2 ≤ n`) for compactly supported `C^{2m}` functions (Theorem `\lb{t4.7}`, eq. `\lb{4.20}`). -/
theorem higherSpaceRellich_ineq_smooth {n : ℕ} (hn : 2 ≤ n) (α : ℝ) (m : ℕ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ (2 * m : ℕ) f)
    (hsupp : HasCompactSupport f) (h0 : 0 ∉ tsupport f) :
    (∏ j ∈ Finset.Icc 1 m, rellichBetaTilde n (α - 4 * ((j : ℝ) - 1))) *
        ∫ x, ‖x‖ ^ (α - 4 * (m : ℝ)) * (f x) ^ 2 ≤
      ∫ x, ‖x‖ ^ α * (((fun g : EuclideanSpace ℝ (Fin n) → ℝ ↦ -Δ g)^[m] f) x) ^ 2 := by
  simpa [Real.norm_eq_abs, sq_abs] using
    higherSpaceRellich_ineq_smooth_rclike (𝕜 := ℝ) hn α m hf hsupp h0

/-! ### Theorem 4.8: Higher-order power-weighted Hardy--Rellich inequalities -/

private lemma annulusHardyConst_eq_add_n_sub_two (n : ℕ) (α r₁ r₂ : ℝ) :
    annulusHardyConst n α r₁ r₂ =
      (α + (n : ℝ) - 2) ^ 2 / 4 + (Real.pi / Real.log (r₂ / r₁)) ^ 2 := by
  rw [annulusHardyConst_def]
  ring

private lemma norm_gradient_sq_eq_sum_fderiv_sq {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 1 u) (x : EuclideanSpace ℝ (Fin n)) :
    ‖gradient u x‖ ^ 2 = ∑ i : Fin n, ‖fderiv ℝ u x (EuclideanSpace.single i 1)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hgrad_coord : gradient u x i = fderiv ℝ u x (EuclideanSpace.single i 1) := by
    have hfd := (hu.differentiable one_ne_zero x).hasGradientAt.hasFDerivAt
    have hfd' : HasFDerivAt u
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) (gradient u x))
        (x + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := by
      simpa using hfd
    have hfd2 : HasFDerivAt u (fderiv ℝ u x)
        (x + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := by
      simpa using (hu.differentiable one_ne_zero x).hasFDerivAt
    have hs : HasDerivAt (fun t : ℝ ↦ x + t • EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i (1 : ℝ)) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))
    have hline : HasDerivAt (fun t : ℝ ↦ u (x + t • EuclideanSpace.single i (1 : ℝ)))
        (gradient u x i) 0 := by
      have hc := hfd'.comp_hasDerivAt 0 hs
      rwa [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_right, one_mul,
        RCLike.conj_to_real] at hc
    exact hline.unique (hfd2.comp_hasDerivAt 0 hs)
  rw [hgrad_coord]

/-- Higher-order power-weighted Hardy--Rellich inequality on `annulusSet n r₁ r₂`
(`2 ≤ n`, `0 < r₁ < r₂`) for compactly supported `C^{2m+1}` functions taking values in
`[RCLike 𝕜]` (Theorem `\lb{t4.8}`, eqs. `\lb{1.13}`, `\lb{4.24}`). -/
theorem higherAnnulusHardyRellich_ineq_smooth_rclike {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n)
    {α r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (m : ℕ)
    {f : EuclideanSpace ℝ (Fin n) → 𝕜} (hf : ContDiff ℝ (2 * m + 1 : ℕ) f)
    (hsupp : HasCompactSupport f) (hts : tsupport f ⊆ annulusSet n r₁ r₂) :
    ((α + (n : ℝ) - 2) ^ 2 / 4 + (Real.pi / Real.log (r₂ / r₁)) ^ 2) *
        (∏ j ∈ Finset.Icc 1 m,
          annulusRellichConst n (α - 2 - 4 * ((j : ℝ) - 1)) r₁ r₂) *
        ∫ x in annulusSet n r₁ r₂, ‖x‖ ^ (α - 2 - 4 * (m : ℝ)) * ‖f x‖ ^ 2 ≤
      ∫ x in annulusSet n r₁ r₂,
        ‖x‖ ^ α *
          ∑ i : Fin n,
            ‖fderiv ℝ ((fun g : EuclideanSpace ℝ (Fin n) → 𝕜 ↦ -Δ g)^[m] f) x
              (EuclideanSpace.single i 1)‖ ^ 2 := by
  let u : EuclideanSpace ℝ (Fin n) → 𝕜 := (fun g : EuclideanSpace ℝ (Fin n) → 𝕜 ↦ -Δ g)^[m] f
  have hu_cd : ContDiff ℝ 1 u :=
    contDiff_neg_laplacian_iterate (k := 1) (m := m)
      (by simpa only [add_comm 1 (2 * m)] using hf)
  have hu_supp : HasCompactSupport u := hasCompactSupport_neg_laplacian_iterate m hsupp
  have hu_ts : tsupport u ⊆ annulusSet n r₁ r₂ :=
    (tsupport_neg_laplacian_iterate_subset m f).trans hts
  have hhardy := annulusHardy_ineq_smooth_rclike (α := α) hn hr₁ hr₁₂ hu_cd hu_supp hu_ts
  have hf2m : ContDiff ℝ (2 * m : ℕ) f :=
    hf.of_le (by exact_mod_cast (show 2 * m ≤ 2 * m + 1 by omega))
  have hrell := higherAnnulusRellich_ineq_smooth_rclike (α := α - 2) hn hr₁ hr₁₂ m hf2m hsupp hts
  have hhardy_nonneg : 0 ≤ annulusHardyConst n α r₁ r₂ := by
    rw [annulusHardyConst_def]
    positivity
  have hcomb := (mul_le_mul_of_nonneg_left hrell hhardy_nonneg).trans hhardy
  have hexp : (α - 2) - 4 * (m : ℝ) = α - 2 - 4 * (m : ℝ) := by ring
  rwa [← mul_assoc, annulusHardyConst_eq_add_n_sub_two, hexp] at hcomb

/-- Real-valued higher-order power-weighted Hardy--Rellich inequality on `annulusSet n r₁ r₂`
(`2 ≤ n`, `0 < r₁ < r₂`) for compactly supported `C^{2m+1}` functions
(Theorem `\lb{t4.8}`, eqs. `\lb{1.13}`, `\lb{4.24}`). -/
theorem higherAnnulusHardyRellich_ineq_smooth {n : ℕ} (hn : 2 ≤ n) {α r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (hr₁₂ : r₁ < r₂) (m : ℕ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ (2 * m + 1 : ℕ) f) (hsupp : HasCompactSupport f)
    (hts : tsupport f ⊆ annulusSet n r₁ r₂) :
    ((α + (n : ℝ) - 2) ^ 2 / 4 + (Real.pi / Real.log (r₂ / r₁)) ^ 2) *
        (∏ j ∈ Finset.Icc 1 m,
          annulusRellichConst n (α - 2 - 4 * ((j : ℝ) - 1)) r₁ r₂) *
        ∫ x in annulusSet n r₁ r₂, ‖x‖ ^ (α - 2 - 4 * (m : ℝ)) * (f x) ^ 2 ≤
      ∫ x in annulusSet n r₁ r₂,
        ‖x‖ ^ α *
          ‖gradient ((fun g : EuclideanSpace ℝ (Fin n) → ℝ ↦ -Δ g)^[m] f) x‖ ^ 2 := by
  have hu_cd : ContDiff ℝ 1 ((fun g : EuclideanSpace ℝ (Fin n) → ℝ ↦ -Δ g)^[m] f) :=
    contDiff_neg_laplacian_iterate (k := 1) (m := m)
      (by simpa only [add_comm 1 (2 * m)] using hf)
  have h :=
    higherAnnulusHardyRellich_ineq_smooth_rclike (𝕜 := ℝ) hn (α := α) hr₁ hr₁₂ m hf hsupp hts
  have hrhs :
      ∫ x in annulusSet n r₁ r₂,
          ‖x‖ ^ α * ∑ i : Fin n,
            ‖fderiv ℝ ((fun g : EuclideanSpace ℝ (Fin n) → ℝ ↦ -Δ g)^[m] f) x
              (EuclideanSpace.single i 1)‖ ^ 2 =
        ∫ x in annulusSet n r₁ r₂,
          ‖x‖ ^ α *
            ‖gradient ((fun g : EuclideanSpace ℝ (Fin n) → ℝ ↦ -Δ g)^[m] f) x‖ ^ 2 := by
    refine setIntegral_congr_fun (isOpen_annulusSet n r₁ r₂).measurableSet fun x _ ↦ ?_
    rw [norm_gradient_sq_eq_sum_fderiv_sq hu_cd x]
  rw [hrhs] at h
  simpa [Real.norm_eq_abs, sq_abs] using h

/-- Higher-order power-weighted Hardy--Rellich inequality on punctured space `ℝ^n \ {0}`
(`2 ≤ n`) for compactly supported `C^{2m+1}` functions taking values in `[RCLike 𝕜]`
(Theorem `\lb{t4.8}`, eqs. `\lb{4.25}`, `\lb{4.29}`). -/
theorem higherSpaceHardyRellich_ineq_smooth_rclike {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n)
    (α : ℝ) (m : ℕ) {f : EuclideanSpace ℝ (Fin n) → 𝕜} (hf : ContDiff ℝ (2 * m + 1 : ℕ) f)
    (hsupp : HasCompactSupport f) (h0 : 0 ∉ tsupport f) :
    (α + (n : ℝ) - 2) ^ 2 / 4 *
        (∏ j ∈ Finset.Icc 1 m, rellichBetaTilde n (α - 2 - 4 * ((j : ℝ) - 1))) *
        ∫ x, ‖x‖ ^ (α - 2 - 4 * (m : ℝ)) * ‖f x‖ ^ 2 ≤
      ∫ x, ‖x‖ ^ α *
        ∑ i : Fin n,
          ‖fderiv ℝ ((fun g : EuclideanSpace ℝ (Fin n) → 𝕜 ↦ -Δ g)^[m] f) x
            (EuclideanSpace.single i 1)‖ ^ 2 := by
  obtain ⟨r₁₀, r₂₀, hr₁₀, hr₁₂₀, hts₀⟩ := exists_tsupport_subset_annulusSet hsupp h0
  let u : EuclideanSpace ℝ (Fin n) → 𝕜 := (fun g : EuclideanSpace ℝ (Fin n) → 𝕜 ↦ -Δ g)^[m] f
  have hts_u : tsupport u ⊆ tsupport f := tsupport_neg_laplacian_iterate_subset m f
  have hineq : ∀ k : ℕ,
      ((α + (n : ℝ) - 2) ^ 2 / 4 +
          (Real.pi / Real.log ((r₂₀ + (k : ℝ)) / (r₁₀ / ((k : ℝ) + 1)))) ^ 2) *
          (∏ j ∈ Finset.Icc 1 m, annulusRellichConst n (α - 2 - 4 * ((j : ℝ) - 1))
            (r₁₀ / ((k : ℝ) + 1)) (r₂₀ + (k : ℝ))) *
          ∫ x, ‖x‖ ^ (α - 2 - 4 * (m : ℝ)) * ‖f x‖ ^ 2 ≤
        ∫ x, ‖x‖ ^ α * ∑ i : Fin n, ‖fderiv ℝ u x (EuclideanSpace.single i 1)‖ ^ 2 := by
    intro k
    let r₁ := r₁₀ / ((k : ℝ) + 1)
    let r₂ := r₂₀ + (k : ℝ)
    have hr₁_pos : 0 < r₁ := div_pos hr₁₀ (by positivity)
    have hr₁₂ : r₁ < r₂ := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have h1 : r₁ ≤ r₁₀ := div_le_self hr₁₀.le hk1
      dsimp only [r₂]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hts_ann : tsupport f ⊆ annulusSet n r₁ r₂ := hts₀.trans fun x hx ↦ by
      have h1 : r₁ ≤ r₁₀ := div_le_self hr₁₀.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
      have h2 : r₂₀ ≤ r₂ := by dsimp only [r₂]; linarith [Nat.cast_nonneg (α := ℝ) k]
      exact mem_annulusSet.mpr ⟨h1.trans_lt (mem_annulusSet.mp hx).1,
        (mem_annulusSet.mp hx).2.trans_le h2⟩
    have hann := higherAnnulusHardyRellich_ineq_smooth_rclike (α := α) hn hr₁_pos hr₁₂ m hf hsupp
      hts_ann
    have heqL :
        ∫ x in annulusSet n r₁ r₂, ‖x‖ ^ (α - 2 - 4 * (m : ℝ)) * ‖f x‖ ^ 2 =
          ∫ x, ‖x‖ ^ (α - 2 - 4 * (m : ℝ)) * ‖f x‖ ^ 2 :=
      setIntegral_annulus_eq_integral_of_tsupport fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hts_ann h)]
    have heqR :
        ∫ x in annulusSet n r₁ r₂,
            ‖x‖ ^ α * ∑ i : Fin n, ‖fderiv ℝ u x (EuclideanSpace.single i 1)‖ ^ 2 =
          ∫ x, ‖x‖ ^ α * ∑ i : Fin n, ‖fderiv ℝ u x (EuclideanSpace.single i 1)‖ ^ 2 :=
      setIntegral_annulus_eq_integral_of_tsupport fun x hx ↦ by
        have hx_u : x ∉ tsupport u := fun h ↦ hx (hts_ann (hts_u h))
        have hev : u =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport u).isOpen_compl.mem_nhds hx_u] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        have hfd0 : fderiv ℝ u x = 0 := by
          rw [hev.fderiv_eq]
          simp
        simp [hfd0]
    rwa [heqL, heqR] at hann
  have htend_pair := tendsto_annulus_exhaustion_pair (r₂₀ := r₂₀) hr₁₀
  have htend_log : Filter.Tendsto
      (fun k : ℕ ↦ Real.log ((r₂₀ + (k : ℝ)) / (r₁₀ / ((k : ℝ) + 1))))
      Filter.atTop Filter.atTop := by
    refine Real.tendsto_log_atTop.comp ?_
    have h1 : Filter.Tendsto (fun p : ℝ × ℝ ↦ (p.1)⁻¹)
        ((nhdsWithin 0 (Set.Ioi 0)) ×ˢ Filter.atTop) Filter.atTop :=
      tendsto_inv_nhdsGT_zero.comp tendsto_fst
    have h2 : Filter.Tendsto (fun p : ℝ × ℝ ↦ p.2)
        ((nhdsWithin 0 (Set.Ioi 0)) ×ˢ Filter.atTop) Filter.atTop := tendsto_snd
    convert (h2.atTop_mul_atTop₀ h1).comp htend_pair using 1
    ext k
    exact div_eq_mul_inv (r₂₀ + (k : ℝ)) (r₁₀ / ((k : ℝ) + 1))
  have htend_hardy : Filter.Tendsto (fun k : ℕ ↦
      (α + (n : ℝ) - 2) ^ 2 / 4 +
        (Real.pi / Real.log ((r₂₀ + (k : ℝ)) / (r₁₀ / ((k : ℝ) + 1)))) ^ 2)
      Filter.atTop (nhds ((α + (n : ℝ) - 2) ^ 2 / 4)) := by
    have hsq : Filter.Tendsto (fun k : ℕ ↦
        (Real.pi / Real.log ((r₂₀ + (k : ℝ)) / (r₁₀ / ((k : ℝ) + 1)))) ^ 2)
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds.div_atTop htend_log).pow 2
    simpa using tendsto_const_nhds.add hsq
  have htend_prod : Filter.Tendsto (fun k : ℕ ↦
      ∏ j ∈ Finset.Icc 1 m, annulusRellichConst n (α - 2 - 4 * ((j : ℝ) - 1))
        (r₁₀ / ((k : ℝ) + 1)) (r₂₀ + (k : ℝ)))
      Filter.atTop
      (nhds (∏ j ∈ Finset.Icc 1 m, rellichBetaTilde n (α - 2 - 4 * ((j : ℝ) - 1)))) :=
    tendsto_prod_finset (Finset.Icc 1 m) fun j _ ↦
      (tendsto_annulusRellichConst_nhdsGT_atTop n _).comp htend_pair
  exact le_of_tendsto ((htend_hardy.mul htend_prod).mul tendsto_const_nhds)
    (Filter.Eventually.of_forall hineq)

/-- Real-valued higher-order power-weighted Hardy--Rellich inequality on punctured space
`ℝ^n \ {0}` (`2 ≤ n`) for compactly supported `C^{2m+1}` functions
(Theorem `\lb{t4.8}`, eq. `\lb{4.25}`). -/
theorem higherSpaceHardyRellich_ineq_smooth {n : ℕ} (hn : 2 ≤ n) (α : ℝ) (m : ℕ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ (2 * m + 1 : ℕ) f)
    (hsupp : HasCompactSupport f) (h0 : 0 ∉ tsupport f) :
    (α + (n : ℝ) - 2) ^ 2 / 4 *
        (∏ j ∈ Finset.Icc 1 m, rellichBetaTilde n (α - 2 - 4 * ((j : ℝ) - 1))) *
        ∫ x, ‖x‖ ^ (α - 2 - 4 * (m : ℝ)) * (f x) ^ 2 ≤
      ∫ x, ‖x‖ ^ α *
        ‖gradient ((fun g : EuclideanSpace ℝ (Fin n) → ℝ ↦ -Δ g)^[m] f) x‖ ^ 2 := by
  have hu_cd : ContDiff ℝ 1 ((fun g : EuclideanSpace ℝ (Fin n) → ℝ ↦ -Δ g)^[m] f) :=
    contDiff_neg_laplacian_iterate (k := 1) (m := m)
      (by simpa only [add_comm 1 (2 * m)] using hf)
  have h := higherSpaceHardyRellich_ineq_smooth_rclike (𝕜 := ℝ) hn α m hf hsupp h0
  have hrhs :
      ∫ x, ‖x‖ ^ α * ∑ i : Fin n,
          ‖fderiv ℝ ((fun g : EuclideanSpace ℝ (Fin n) → ℝ ↦ -Δ g)^[m] f) x
            (EuclideanSpace.single i 1)‖ ^ 2 =
        ∫ x, ‖x‖ ^ α *
          ‖gradient ((fun g : EuclideanSpace ℝ (Fin n) → ℝ ↦ -Δ g)^[m] f) x‖ ^ 2 := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [norm_gradient_sq_eq_sum_fderiv_sq hu_cd x]
  rw [hrhs] at h
  simpa [Real.norm_eq_abs, sq_abs] using h

/-! ### Corollary 4.9: Explicit constants on `[4m - n, n]` and `[2 + 4m - n, n + 2]` -/

/-- For `2 ≤ n`, `0 ≤ rellichGamma n α` holds if and only if `α ∈ [4 - n, n]`
(eq. `\lb{4.32}`). -/
theorem rellichGamma_nonneg_iff {n : ℕ} (hn : 2 ≤ n) (α : ℝ) :
    0 ≤ rellichGamma n α ↔ α ∈ Set.Icc (4 - (n : ℝ)) n := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hfact : rellichGamma n α = (α - (4 - (n : ℝ))) * ((n : ℝ) - α) / 4 := by
    rw [rellichGamma_def]
    ring
  rw [hfact]
  constructor
  · intro h
    have hm : 0 ≤ (α - (4 - (n : ℝ))) * ((n : ℝ) - α) := by linarith
    by_contra hnot
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with hlt | hgt <;> nlinarith
  · rintro ⟨h1, h2⟩
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)

/-- On `α ∈ [4 - n, n]` (`2 ≤ n`), `rellichBetaTilde n α` equals `(rellichGamma n α)^2`
(eq. `\lb{4.32}`). -/
theorem rellichBetaTilde_eq_rellichGamma_sq {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hα : α ∈ Set.Icc (4 - (n : ℝ)) n) :
    rellichBetaTilde n α = (rellichGamma n α) ^ 2 := by
  have hg : 0 ≤ rellichGamma n α := (rellichGamma_nonneg_iff hn α).mpr hα
  have hup : rellichBetaTilde n α ≤ (rellichGamma n α) ^ 2 := by
    simpa using rellichBetaTilde_le n α 0
  refine le_antisymm hup ?_
  rw [rellichBetaTilde_def]
  refine le_ciInf fun j ↦ ?_
  have hj : 0 ≤ sphereLaplacePosEig n j := sphereLaplacePosEig_nonneg hn j
  exact pow_le_pow_left₀ hg (by linarith) 2

/-- Explicit higher-order power-weighted Rellich inequality on `ℝ^n \ {0}` for
`α ∈ [4m - n, n]` (`2 ≤ n`, `[RCLike 𝕜]`, Corollary `\lb{c4.9}`(i), eq. `\lb{4.30}`). -/
theorem higherSpaceRellich_ineq_explicit_rclike {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ} (m : ℕ) (hα : α ∈ Set.Icc (4 * (m : ℝ) - (n : ℝ)) n)
    {f : EuclideanSpace ℝ (Fin n) → 𝕜} (hf : ContDiff ℝ (2 * m : ℕ) f)
    (hsupp : HasCompactSupport f) (h0 : 0 ∉ tsupport f) :
    (∏ j ∈ Finset.Icc 1 m, (rellichGamma n (α - 4 * ((j : ℝ) - 1))) ^ 2) *
        ∫ x, ‖x‖ ^ (α - 4 * (m : ℝ)) * ‖f x‖ ^ 2 ≤
      ∫ x, ‖x‖ ^ α * ‖((fun g : EuclideanSpace ℝ (Fin n) → 𝕜 ↦ -Δ g)^[m] f) x‖ ^ 2 := by
  have h := higherSpaceRellich_ineq_smooth_rclike hn α m hf hsupp h0
  have hprod :
      ∏ j ∈ Finset.Icc 1 m, rellichBetaTilde n (α - 4 * ((j : ℝ) - 1)) =
        ∏ j ∈ Finset.Icc 1 m, (rellichGamma n (α - 4 * ((j : ℝ) - 1))) ^ 2 := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    obtain ⟨hj1, hjm⟩ := Finset.mem_Icc.mp hj
    have hj1' : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    have hjm' : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hjm
    exact rellichBetaTilde_eq_rellichGamma_sq hn ⟨by linarith [hα.1], by linarith [hα.2]⟩
  rwa [hprod] at h

/-- Explicit real-valued higher-order power-weighted Rellich inequality on `ℝ^n \ {0}` for
`α ∈ [4m - n, n]` (`2 ≤ n`, Corollary `\lb{c4.9}`(i), eq. `\lb{4.30}`). -/
theorem higherSpaceRellich_ineq_explicit {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (m : ℕ)
    (hα : α ∈ Set.Icc (4 * (m : ℝ) - (n : ℝ)) n) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ (2 * m : ℕ) f) (hsupp : HasCompactSupport f) (h0 : 0 ∉ tsupport f) :
    (∏ j ∈ Finset.Icc 1 m, (rellichGamma n (α - 4 * ((j : ℝ) - 1))) ^ 2) *
        ∫ x, ‖x‖ ^ (α - 4 * (m : ℝ)) * (f x) ^ 2 ≤
      ∫ x, ‖x‖ ^ α * (((fun g : EuclideanSpace ℝ (Fin n) → ℝ ↦ -Δ g)^[m] f) x) ^ 2 := by
  simpa [Real.norm_eq_abs, sq_abs] using
    higherSpaceRellich_ineq_explicit_rclike (𝕜 := ℝ) hn m hα hf hsupp h0

/-- Explicit higher-order power-weighted Hardy--Rellich inequality on `ℝ^n \ {0}` for
`α ∈ [2 + 4m - n, n + 2]` (`2 ≤ n`, `[RCLike 𝕜]`, Corollary `\lb{c4.9}`(ii), eq. `\lb{4.31}`). -/
theorem higherSpaceHardyRellich_ineq_explicit_rclike {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ} (m : ℕ) (hα : α ∈ Set.Icc (2 + 4 * (m : ℝ) - (n : ℝ)) ((n : ℝ) + 2))
    {f : EuclideanSpace ℝ (Fin n) → 𝕜} (hf : ContDiff ℝ (2 * m + 1 : ℕ) f)
    (hsupp : HasCompactSupport f) (h0 : 0 ∉ tsupport f) :
    (α + (n : ℝ) - 2) ^ 2 / 4 *
        (∏ j ∈ Finset.Icc 1 m, (rellichGamma n (α - 2 - 4 * ((j : ℝ) - 1))) ^ 2) *
        ∫ x, ‖x‖ ^ (α - 2 - 4 * (m : ℝ)) * ‖f x‖ ^ 2 ≤
      ∫ x, ‖x‖ ^ α *
        ∑ i : Fin n,
          ‖fderiv ℝ ((fun g : EuclideanSpace ℝ (Fin n) → 𝕜 ↦ -Δ g)^[m] f) x
            (EuclideanSpace.single i 1)‖ ^ 2 := by
  have h := higherSpaceHardyRellich_ineq_smooth_rclike hn α m hf hsupp h0
  have hprod :
      ∏ j ∈ Finset.Icc 1 m, rellichBetaTilde n (α - 2 - 4 * ((j : ℝ) - 1)) =
        ∏ j ∈ Finset.Icc 1 m, (rellichGamma n (α - 2 - 4 * ((j : ℝ) - 1))) ^ 2 := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    obtain ⟨hj1, hjm⟩ := Finset.mem_Icc.mp hj
    have hj1' : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    have hjm' : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hjm
    exact rellichBetaTilde_eq_rellichGamma_sq hn ⟨by linarith [hα.1], by linarith [hα.2]⟩
  rwa [hprod] at h

/-- Explicit real-valued higher-order power-weighted Hardy--Rellich inequality on `ℝ^n \ {0}` for
`α ∈ [2 + 4m - n, n + 2]` (`2 ≤ n`, Corollary `\lb{c4.9}`(ii), eq. `\lb{4.31}`). -/
theorem higherSpaceHardyRellich_ineq_explicit {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (m : ℕ)
    (hα : α ∈ Set.Icc (2 + 4 * (m : ℝ) - (n : ℝ)) ((n : ℝ) + 2))
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ (2 * m + 1 : ℕ) f)
    (hsupp : HasCompactSupport f) (h0 : 0 ∉ tsupport f) :
    (α + (n : ℝ) - 2) ^ 2 / 4 *
        (∏ j ∈ Finset.Icc 1 m, (rellichGamma n (α - 2 - 4 * ((j : ℝ) - 1))) ^ 2) *
        ∫ x, ‖x‖ ^ (α - 2 - 4 * (m : ℝ)) * (f x) ^ 2 ≤
      ∫ x, ‖x‖ ^ α *
        ‖gradient ((fun g : EuclideanSpace ℝ (Fin n) → ℝ ↦ -Δ g)^[m] f) x‖ ^ 2 := by
  have hu_cd : ContDiff ℝ 1 ((fun g : EuclideanSpace ℝ (Fin n) → ℝ ↦ -Δ g)^[m] f) :=
    contDiff_neg_laplacian_iterate (k := 1) (m := m)
      (by simpa only [add_comm 1 (2 * m)] using hf)
  have h := higherSpaceHardyRellich_ineq_explicit_rclike (𝕜 := ℝ) hn m hα hf hsupp h0
  have hrhs :
      ∫ x, ‖x‖ ^ α * ∑ i : Fin n,
          ‖fderiv ℝ ((fun g : EuclideanSpace ℝ (Fin n) → ℝ ↦ -Δ g)^[m] f) x
            (EuclideanSpace.single i 1)‖ ^ 2 =
        ∫ x, ‖x‖ ^ α *
          ‖gradient ((fun g : EuclideanSpace ℝ (Fin n) → ℝ ↦ -Δ g)^[m] f) x‖ ^ 2 := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [norm_gradient_sq_eq_sum_fderiv_sq hu_cd x]
  rw [hrhs] at h
  simpa [Real.norm_eq_abs, sq_abs] using h

/-! ### Remark 4.10: Davies--Hinz and Barbatis subinterval specializations -/

/-- Davies--Hinz specialization of `higherSpaceRellich_ineq_explicit_rclike` for
`α ∈ (4m - n, 2)` (`2 ≤ n`, Remark `\lb{r4.10}`(i)). -/
theorem higherSpaceRellich_ineq_daviesHinz {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ} (m : ℕ) (hα : α ∈ Set.Ioo (4 * (m : ℝ) - (n : ℝ)) 2)
    {f : EuclideanSpace ℝ (Fin n) → 𝕜} (hf : ContDiff ℝ (2 * m : ℕ) f)
    (hsupp : HasCompactSupport f) (h0 : 0 ∉ tsupport f) :
    (∏ j ∈ Finset.Icc 1 m, (rellichGamma n (α - 4 * ((j : ℝ) - 1))) ^ 2) *
        ∫ x, ‖x‖ ^ (α - 4 * (m : ℝ)) * ‖f x‖ ^ 2 ≤
      ∫ x, ‖x‖ ^ α * ‖((fun g : EuclideanSpace ℝ (Fin n) → 𝕜 ↦ -Δ g)^[m] f) x‖ ^ 2 :=
  higherSpaceRellich_ineq_explicit_rclike hn m
    ⟨hα.1.le, hα.2.le.trans (by exact_mod_cast hn)⟩ hf hsupp h0

/-- Barbatis specialization of `higherSpaceRellich_ineq_explicit_rclike` for
`α ∈ (4m - n, 0]` (`2 ≤ n`, Remark `\lb{r4.10}`(i)). -/
theorem higherSpaceRellich_ineq_barbatis {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ} (m : ℕ) (hα : α ∈ Set.Ioc (4 * (m : ℝ) - (n : ℝ)) 0)
    {f : EuclideanSpace ℝ (Fin n) → 𝕜} (hf : ContDiff ℝ (2 * m : ℕ) f)
    (hsupp : HasCompactSupport f) (h0 : 0 ∉ tsupport f) :
    (∏ j ∈ Finset.Icc 1 m, (rellichGamma n (α - 4 * ((j : ℝ) - 1))) ^ 2) *
        ∫ x, ‖x‖ ^ (α - 4 * (m : ℝ)) * ‖f x‖ ^ 2 ≤
      ∫ x, ‖x‖ ^ α * ‖((fun g : EuclideanSpace ℝ (Fin n) → 𝕜 ↦ -Δ g)^[m] f) x‖ ^ 2 :=
  higherSpaceRellich_ineq_explicit_rclike hn m
    ⟨hα.1.le, hα.2.trans (Nat.cast_nonneg n)⟩ hf hsupp h0

/-- Davies--Hinz specialization of `higherSpaceHardyRellich_ineq_explicit_rclike` for
`α ∈ (2 + 4m - n, 4]` (`2 ≤ n`, Remark `\lb{r4.10}`(ii)). -/
theorem higherSpaceHardyRellich_ineq_daviesHinz {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ} (m : ℕ) (hα : α ∈ Set.Ioc (2 + 4 * (m : ℝ) - (n : ℝ)) 4)
    {f : EuclideanSpace ℝ (Fin n) → 𝕜} (hf : ContDiff ℝ (2 * m + 1 : ℕ) f)
    (hsupp : HasCompactSupport f) (h0 : 0 ∉ tsupport f) :
    (α + (n : ℝ) - 2) ^ 2 / 4 *
        (∏ j ∈ Finset.Icc 1 m, (rellichGamma n (α - 2 - 4 * ((j : ℝ) - 1))) ^ 2) *
        ∫ x, ‖x‖ ^ (α - 2 - 4 * (m : ℝ)) * ‖f x‖ ^ 2 ≤
      ∫ x, ‖x‖ ^ α *
        ∑ i : Fin n,
          ‖fderiv ℝ ((fun g : EuclideanSpace ℝ (Fin n) → 𝕜 ↦ -Δ g)^[m] f) x
            (EuclideanSpace.single i 1)‖ ^ 2 :=
  higherSpaceHardyRellich_ineq_explicit_rclike hn m
    ⟨hα.1.le, hα.2.trans (by
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith)⟩
    hf hsupp h0

/-- Barbatis specialization of `higherSpaceHardyRellich_ineq_explicit_rclike` for
`α ∈ (2 + 4m - n, 0]` (`2 ≤ n`, Remark `\lb{r4.10}`(ii)). -/
theorem higherSpaceHardyRellich_ineq_barbatis {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ} (m : ℕ) (hα : α ∈ Set.Ioc (2 + 4 * (m : ℝ) - (n : ℝ)) 0)
    {f : EuclideanSpace ℝ (Fin n) → 𝕜} (hf : ContDiff ℝ (2 * m + 1 : ℕ) f)
    (hsupp : HasCompactSupport f) (h0 : 0 ∉ tsupport f) :
    (α + (n : ℝ) - 2) ^ 2 / 4 *
        (∏ j ∈ Finset.Icc 1 m, (rellichGamma n (α - 2 - 4 * ((j : ℝ) - 1))) ^ 2) *
        ∫ x, ‖x‖ ^ (α - 2 - 4 * (m : ℝ)) * ‖f x‖ ^ 2 ≤
      ∫ x, ‖x‖ ^ α *
        ∑ i : Fin n,
          ‖fderiv ℝ ((fun g : EuclideanSpace ℝ (Fin n) → 𝕜 ↦ -Δ g)^[m] f) x
            (EuclideanSpace.single i 1)‖ ^ 2 :=
  higherSpaceHardyRellich_ineq_explicit_rclike hn m
    ⟨hα.1.le, hα.2.trans (by positivity)⟩ hf hsupp h0

end Papers.arxiv_2408_01884
