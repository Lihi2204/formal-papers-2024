module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Cabello Sánchez, Daniel Morales
   González, "A natural correspondence between quasiconcave functions and fuzzy norms",
   arXiv:2402.01283, https://arxiv.org/abs/2402.01283, DOI:
   https://doi.org/10.1016/j.fss.2022.10.005. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Papers.arxiv_2402_01283.Characterization

/-!
# The Generalized Decomposition Theorem for Fuzzy Norms

This module formalizes Section 3.2 (Theorem 3.11 and Remark 3.12) and the decomposition
examples and separation benchmarks from Section 3.3 of Javier Cabello Sánchez and Daniel Morales
González, *A natural correspondence between quasiconcave functions and fuzzy norms*
(`arXiv:2402.01283v1`):

1. **Threshold sets, Minkowski gauges, and strict superlevel geometry**: guarded `sInf` definition
   of `p_α(x) = inf {t > 0 : N(x, t) > α}` (`FuzzyNorm.decompFun`), equivalence with the associated
   quasiconcave formula `inf {t > 0 : f_N(t⁻¹ • x) > α}` and with Mathlib's Minkowski functional
   `gauge {z : X | α < f_N z} x`, plus convexity, symmetry, balancedness, absorbency, and radial
   boundedness of `{z : X | α < f_N z}`.
2. **Generalized Decomposition Theorem (`decompSeminorm`, `decompFamily`, `DecompSpace`)**:
   each `p_α` (`α < 1`) is a `𝕜`-seminorm on `X`, the `(0, 1)`-indexed family `decompFamily` is
   ascending (`Monotone`), and Condition `(N6')` (`IsN6Prime`) is both sufficient and necessary for
   every `p_α` (`0 < α < 1`) to separate points and induce a genuine `NormedAddCommGroup` and
   `NormedSpace 𝕜` structure (`DecompSpace`).
3. **Explicit decompositions and statement-discrepancy witnesses**: exact closed forms
   `p_α(x) = (α / (1 - α)) ‖x‖` for `FuzzyNorm.standard` (strictly increasing in `α` on any
   nontrivial normed space) and `p_α(x) = ‖x‖` for `FuzzyNorm.scalarField`, refutation of literal
   `x = 0` quantification in `(N6')` on every FNLS, and a joint non-vacuity benchmark on the
   complex Hilbert space `EuclideanSpace ℂ (Fin 2)`.

## Main declarations

- `FuzzyNorm.decompSet`, `FuzzyNorm.bddBelow_decompSet`, `FuzzyNorm.nonempty_decompSet`,
  `FuzzyNorm.decompFun`, `FuzzyNorm.decompFun_eq_sInf_nnreal`,
  `FuzzyNorm.decompFun_eq_sInf_toAdmissibleQuasiconcave`, `FuzzyNorm.decompFun_eq_gauge`.
- `FuzzyNorm.convex_strictSuperlevel`, `FuzzyNorm.neg_mem_strictSuperlevel`,
  `FuzzyNorm.balanced_strictSuperlevel`, `FuzzyNorm.absorbent_strictSuperlevel`,
  `FuzzyNorm.not_forall_pos_smul_mem_strictSuperlevel_of_isN6Prime`.
- `FuzzyNorm.decompSeminorm`, `FuzzyNorm.decompFamily`, `FuzzyNorm.decompSeminorm_mono`,
  `FuzzyNorm.monotone_decompFamily`, `FuzzyNorm.decompSeminorm_eq_zero_iff`,
  `FuzzyNorm.decompSeminorm_pos_of_ne_zero`,
  `FuzzyNorm.forall_decompSeminorm_eq_zero_iff_isN6Prime`.
- `FuzzyNorm.DecompSpace`, `FuzzyNorm.toDecompSpace`, `FuzzyNorm.normedAddCommGroupOfDecomp`.
- `FuzzyNorm.decompSeminorm_standard_apply`, `FuzzyNorm.decompSeminorm_standard_strictMono`,
  `FuzzyNorm.decompSeminorm_scalarField_apply`, `FuzzyNorm.not_tendsto_zero_at_zero`,
  `FuzzyNorm.not_tendsto_extendReal_zero_at_zero`, `FuzzyNorm.not_forall_tendsto_zero`,
  `FuzzyNorm.standard_euclideanSpace_complex_fin_two_benchmark`.

## Source correspondence

All references point to `QCfuzzyv2.tex` (`arXiv:2402.01283v1`); declarations reside in
`namespace Papers.arxiv_2402_01283`:

- Section 3.2, Minkowski functional motivation on convex symmetric absorbing bounded superlevels
  (lines 421–429): `FuzzyNorm.decompFun_eq_gauge`, `FuzzyNorm.convex_strictSuperlevel`,
  `FuzzyNorm.neg_mem_strictSuperlevel`, `FuzzyNorm.balanced_strictSuperlevel`,
  `FuzzyNorm.absorbent_strictSuperlevel`,
  `FuzzyNorm.not_forall_pos_smul_mem_strictSuperlevel_of_isN6Prime`.
- Theorem 3.11 (Generalized Decomposition Theorem under `(N6')`, lines 431–479):
  `FuzzyNorm.decompSet`, `FuzzyNorm.decompFun`, `FuzzyNorm.decompSeminorm`,
  `FuzzyNorm.decompFamily`, `FuzzyNorm.decompSeminorm_mono`, `FuzzyNorm.monotone_decompFamily`,
  `FuzzyNorm.decompSeminorm_eq_zero_iff`, `FuzzyNorm.forall_decompSeminorm_eq_zero_iff_isN6Prime`,
  `FuzzyNorm.DecompSpace`, `FuzzyNorm.toDecompSpace`, `FuzzyNorm.normedAddCommGroupOfDecomp`.
- Remark 3.12 (comparison of `(N6')` with eventual vanishing `(N6)`, lines 481–488) and Section 3.3
  (decomposition of `N_{‖·‖}` without `(N6)` vs `N_𝕜`, lines 499–512):
  `FuzzyNorm.decompSeminorm_standard_apply`, `FuzzyNorm.decompSeminorm_scalarField_apply`,
  `FuzzyNorm.standard_euclideanSpace_complex_fin_two_benchmark`.
-/

@[expose] public section

open scoped NNReal Pointwise

namespace Papers.arxiv_2402_01283

namespace FuzzyNorm

/-! ### Guarded threshold set, `decompFun`, and Minkowski `gauge` bridge -/

section DecompFun

variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]

/-- The positive scale threshold set `{t : ℝ | 0 < t ∧ α < N.extendReal x t}` whose infimum defines
`p_α(x)`. -/
def decompSet (N : FuzzyNorm 𝕜 X) (α : ℝ) (x : X) : Set ℝ :=
  {t : ℝ | 0 < t ∧ α < N.extendReal x t}

lemma decompSet_def (N : FuzzyNorm 𝕜 X) (α : ℝ) (x : X) :
    N.decompSet α x = {t : ℝ | 0 < t ∧ α < N.extendReal x t} := rfl

@[simp, grind =] lemma mem_decompSet_iff {N : FuzzyNorm 𝕜 X} {α : ℝ} {x : X} {t : ℝ} :
    t ∈ N.decompSet α x ↔ 0 < t ∧ α < N.extendReal x t := Iff.rfl

/-- Every threshold set `N.decompSet α x` is bounded below by `0`. -/
theorem bddBelow_decompSet (N : FuzzyNorm 𝕜 X) (α : ℝ) (x : X) : BddBelow (N.decompSet α x) :=
  ⟨0, fun _ ht ↦ ht.1.le⟩

/-- For every `α < 1` and `x : X`, the threshold set `N.decompSet α x` is nonempty by `(N5)`. -/
theorem nonempty_decompSet (N : FuzzyNorm 𝕜 X) {α : ℝ} (hα : α < 1) (x : X) :
    (N.decompSet α x).Nonempty := by
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp ((N.tendsto_atTop x).eventually (Ioi_mem_nhds hα))
  let t₀ : ℝ≥0 := max M 1
  have ht₀_pos : 0 < (t₀ : ℝ) := by
    have h1 : (1 : ℝ≥0) ≤ t₀ := le_max_right M 1
    exact zero_lt_one.trans_le (by exact_mod_cast h1)
  refine ⟨(t₀ : ℝ), ht₀_pos, ?_⟩
  rw [N.extendReal_coe]
  exact hM t₀ (le_max_left M 1)

/-- Upward closure of `N.decompSet α x`: if `t ∈ N.decompSet α x` and `t ≤ s`, then
`s ∈ N.decompSet α x`. -/
theorem upper_mem_decompSet_of_le (N : FuzzyNorm 𝕜 X) {α : ℝ} {x : X} {t s : ℝ}
    (ht : t ∈ N.decompSet α x) (hts : t ≤ s) : s ∈ N.decompSet α x :=
  ⟨ht.1.trans_le hts, ht.2.trans_le (N.extendReal_mono x hts)⟩

/-- The decomposition functional `p_α(x) = inf {t > 0 : N(x, t) > α}` associated to a fuzzy norm
`N` at level `α`. -/
noncomputable def decompFun (N : FuzzyNorm 𝕜 X) (α : ℝ) (x : X) : ℝ :=
  sInf (N.decompSet α x)

lemma decompFun_def (N : FuzzyNorm 𝕜 X) (α : ℝ) (x : X) :
    N.decompFun α x = sInf (N.decompSet α x) := rfl

/-- Representation of `N.decompFun α x` as the infimum of `(t : ℝ)` over `t : ℝ≥0` with `0 < t` and
`α < N x t`. -/
theorem decompFun_eq_sInf_nnreal (N : FuzzyNorm 𝕜 X) (α : ℝ) (x : X) :
    N.decompFun α x = sInf (((↑) : ℝ≥0 → ℝ) '' {t : ℝ≥0 | 0 < t ∧ α < N x t}) := by
  rw [decompFun_def]
  congr 1
  ext r
  simp only [mem_decompSet_iff, Set.mem_image]
  refine ⟨fun ⟨hr, hgt⟩ ↦ ⟨r.toNNReal, ⟨Real.toNNReal_pos.mpr hr, hgt⟩, Real.coe_toNNReal r hr.le⟩,
    fun ⟨t, ⟨ht, hgt⟩, hcoe⟩ ↦ ?_⟩
  subst hcoe
  exact ⟨NNReal.coe_pos.mpr ht, by rwa [N.extendReal_coe]⟩

/-- For every `α : ℝ` and `x : X`, `0 ≤ N.decompFun α x`. -/
theorem decompFun_nonneg (N : FuzzyNorm 𝕜 X) (α : ℝ) (x : X) : 0 ≤ N.decompFun α x :=
  Real.sInf_nonneg fun _ ht ↦ ht.1.le

/-- If `t ∈ N.decompSet α x`, then `N.decompFun α x ≤ t`. -/
theorem decompFun_le_of_mem (N : FuzzyNorm 𝕜 X) {α : ℝ} {x : X} {t : ℝ}
    (ht : t ∈ N.decompSet α x) : N.decompFun α x ≤ t :=
  csInf_le (N.bddBelow_decompSet α x) ht

/-- For `α < 1`, if `N.decompFun α x < r`, then `r ∈ N.decompSet α x`. -/
theorem mem_decompSet_of_decompFun_lt (N : FuzzyNorm 𝕜 X) {α : ℝ} (hα : α < 1) {x : X} {r : ℝ}
    (hr : N.decompFun α x < r) : r ∈ N.decompSet α x := by
  obtain ⟨t, ht, htr⟩ := exists_lt_of_csInf_lt (N.nonempty_decompSet hα x) hr
  exact N.upper_mem_decompSet_of_le ht htr.le

/-- At the zero vector, `N.decompFun α 0 = 0` whenever `α < 1`. -/
theorem decompFun_zero (N : FuzzyNorm 𝕜 X) {α : ℝ} (hα : α < 1) : N.decompFun α 0 = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (N.decompFun_nonneg α 0)
  rw [zero_add]
  refine N.decompFun_le_of_mem ⟨hε, ?_⟩
  rw [extendReal_def, N.zero_apply_of_pos (Real.toNNReal_pos.mpr hε)]
  exact hα

/-- Positive homogeneity of `N.decompFun α` for `α < 1`: `p_α(c • x) = ‖c‖ * p_α(x)`. -/
theorem decompFun_smul (N : FuzzyNorm 𝕜 X) {α : ℝ} (hα : α < 1) (c : 𝕜) (x : X) :
    N.decompFun α (c • x) = ‖c‖ * N.decompFun α x := by
  have hle : ∀ (a : 𝕜), a ≠ 0 → ∀ (y : X), N.decompFun α (a • y) ≤ ‖a‖ * N.decompFun α y := by
    intro a ha y
    have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hlt : N.decompFun α y < N.decompFun α y + ε / ‖a‖ :=
      lt_add_of_pos_right _ (div_pos hε ha_pos)
    have hmem := N.mem_decompSet_of_decompFun_lt hα hlt
    let s : ℝ := ‖a‖ * (N.decompFun α y + ε / ‖a‖)
    have hs_eq : s = ‖a‖ * N.decompFun α y + ε := by
      dsimp only [s]
      rw [mul_add, mul_div_cancel₀ _ ha_pos.ne']
    rw [← hs_eq]
    refine N.decompFun_le_of_mem ⟨mul_pos ha_pos hmem.1, ?_⟩
    have hs_nonneg : 0 ≤ s := (mul_pos ha_pos hmem.1).le
    rw [extendReal_def, N.map_smul ha]
    have hdiv_eq : s.toNNReal / ‖a‖₊ = (N.decompFun α y + ε / ‖a‖).toNNReal := by
      ext
      simp only [NNReal.coe_div, coe_nnNorm, Real.coe_toNNReal s hs_nonneg,
        Real.coe_toNNReal _ hmem.1.le]
      dsimp only [s]
      exact mul_div_cancel_left₀ _ ha_pos.ne'
    rw [hdiv_eq]
    exact hmem.2
  by_cases hc : c = 0
  · subst hc
    simp [N.decompFun_zero hα]
  · refine le_antisymm (hle c hc x) ?_
    have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    have hstep := hle c⁻¹ (inv_ne_zero hc) (c • x)
    rw [inv_smul_smul₀ hc, norm_inv] at hstep
    exact (le_inv_mul_iff₀ hc_pos).mp hstep

/-- Subadditivity of `N.decompFun α` for `α < 1`: `p_α(x + y) ≤ p_α(x) + p_α(y)`. -/
theorem decompFun_add_le (N : FuzzyNorm 𝕜 X) {α : ℝ} (hα : α < 1) (x y : X) :
    N.decompFun α (x + y) ≤ N.decompFun α x + N.decompFun α y := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hε2 : 0 < ε / 2 := half_pos hε
  let t : ℝ := N.decompFun α x + ε / 2
  let s : ℝ := N.decompFun α y + ε / 2
  have ht := N.mem_decompSet_of_decompFun_lt hα (lt_add_of_pos_right (N.decompFun α x) hε2)
  have hs := N.mem_decompSet_of_decompFun_lt hα (lt_add_of_pos_right (N.decompFun α y) hε2)
  have hsum_eq : t + s = N.decompFun α x + N.decompFun α y + ε := by
    dsimp only [t, s]; ring
  rw [← hsum_eq]
  refine N.decompFun_le_of_mem ⟨add_pos ht.1 hs.1, ?_⟩
  rw [extendReal_def, Real.toNNReal_add ht.1.le hs.1.le]
  exact (lt_min ht.2 hs.2).trans_le (N.min_le_add x y t.toNNReal s.toNNReal)

/-- Monotonicity of `N.decompFun` in the level `α < 1`: if `β ≤ α < 1`, then
`p_β(x) ≤ p_α(x)`. -/
theorem decompFun_mono (N : FuzzyNorm 𝕜 X) {β α : ℝ} (hα : α < 1) (hβα : β ≤ α) (x : X) :
    N.decompFun β x ≤ N.decompFun α x :=
  csInf_le_csInf (N.bddBelow_decompSet β x) (N.nonempty_decompSet hα x)
    fun _ ht ↦ ⟨ht.1, hβα.trans_lt ht.2⟩

end DecompFun

/-! ### Minkowski `gauge` identity and strict superlevel geometry -/

section MinkowskiGauge

variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module ℝ X] [Module 𝕜 X] [IsScalarTower ℝ 𝕜 X]

/-- Second formula for `p_α(x)` via the associated quasiconcave function `f_N`:
`p_α(x) = inf {t > 0 : f_N(t⁻¹ • x) > α}`. -/
theorem decompFun_eq_sInf_toAdmissibleQuasiconcave (N : FuzzyNorm 𝕜 X) (α : ℝ) (x : X) :
    N.decompFun α x = sInf {t : ℝ | 0 < t ∧ α < N.toAdmissibleQuasiconcave (t⁻¹ • x)} := by
  rw [decompFun_def]
  congr 1
  ext t
  refine and_congr_right fun ht ↦ ?_
  have ht_nn : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht
  rw [extendReal_def, N.apply_of_pos_eq_toAdmissibleQuasiconcave x ht_nn,
    Real.coe_toNNReal t ht.le]

/-- Exact identification of `N.decompFun α` with Mathlib's Minkowski functional (`gauge`) of the
strict superlevel set `{z : X | α < N.toAdmissibleQuasiconcave z}`. -/
theorem decompFun_eq_gauge (N : FuzzyNorm 𝕜 X) (α : ℝ) (x : X) :
    N.decompFun α x = gauge {z : X | α < N.toAdmissibleQuasiconcave z} x := by
  rw [decompFun_eq_sInf_toAdmissibleQuasiconcave, gauge_def']
  rfl

/-- Every strict superlevel set `{z : X | α < N.toAdmissibleQuasiconcave z}` is convex over `ℝ`. -/
theorem convex_strictSuperlevel (N : FuzzyNorm 𝕜 X) (α : ℝ) :
    Convex ℝ {z : X | α < N.toAdmissibleQuasiconcave z} := by
  have hset : {z ∈ (Set.univ : Set X) | α < N.toAdmissibleQuasiconcave z} =
      {z : X | α < N.toAdmissibleQuasiconcave z} := by ext; simp
  rw [← hset]
  exact N.toAdmissibleQuasiconcave.quasiconcaveOn.convex_gt α

/-- Every strict superlevel set `{z : X | α < N.toAdmissibleQuasiconcave z}` is centrally
symmetric. -/
theorem neg_mem_strictSuperlevel (N : FuzzyNorm 𝕜 X) {α : ℝ} {z : X}
    (hz : z ∈ {w : X | α < N.toAdmissibleQuasiconcave w}) :
    -z ∈ {w : X | α < N.toAdmissibleQuasiconcave w} := by
  simpa using hz

/-- Every strict superlevel set `{z : X | α < N.toAdmissibleQuasiconcave z}` is `𝕜`-balanced
(`‖c‖ ≤ 1` implies `c • S ⊆ S`). -/
theorem balanced_strictSuperlevel (N : FuzzyNorm 𝕜 X) (α : ℝ) :
    Balanced 𝕜 {z : X | α < N.toAdmissibleQuasiconcave z} := by
  rw [balanced_iff_smul_mem]
  intro c hc z hz
  change α < N.toAdmissibleQuasiconcave (c • z)
  rw [N.toAdmissibleQuasiconcave.map_smul_eq_norm_smul]
  have hanti := N.toAdmissibleQuasiconcave.antitoneOn_smul_Ici z (norm_nonneg c) zero_le_one hc
  exact lt_of_lt_of_le hz (by simpa using hanti)

/-- For every `α < 1`, the strict superlevel set `{z : X | α < N.toAdmissibleQuasiconcave z}` is
`ℝ`-absorbent (`Absorbent ℝ`). -/
theorem absorbent_strictSuperlevel (N : FuzzyNorm 𝕜 X) {α : ℝ} (hα : α < 1) :
    Absorbent ℝ {z : X | α < N.toAdmissibleQuasiconcave z} := by
  intro x
  rw [absorbs_iff_norm]
  obtain ⟨t, ht_pos, ht_gt⟩ := N.nonempty_decompSet hα x
  refine ⟨t, fun c hc y hy ↦ ?_⟩
  rw [Set.mem_singleton_iff] at hy
  subst hy
  have hc_pos : 0 < |c| := ht_pos.trans_le (by simpa [Real.norm_eq_abs] using hc)
  have hc_ne : c ≠ 0 := abs_pos.mp hc_pos
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc_ne]
  change α < N.toAdmissibleQuasiconcave (c⁻¹ • y)
  rw [N.toAdmissibleQuasiconcave.map_real_smul_eq_abs_smul, abs_inv]
  have hle : |c|⁻¹ ≤ t⁻¹ := inv_anti₀ ht_pos (by simpa [Real.norm_eq_abs] using hc)
  have hanti := N.toAdmissibleQuasiconcave.antitoneOn_smul_Ici y
    (inv_nonneg.mpr hc_pos.le) (inv_nonneg.mpr ht_pos.le) hle
  have ht_nn : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht_pos
  have hft : α < N.toAdmissibleQuasiconcave (t⁻¹ • y) := by
    have := ht_gt
    rwa [extendReal_def, N.apply_of_pos_eq_toAdmissibleQuasiconcave y ht_nn,
      Real.coe_toNNReal t ht_pos.le] at this
  exact hft.trans_le hanti

/-- Under `(N6')`, for every `0 < α` and nonzero `x : X`, the ray `r ↦ r • x` (`r > 0`) eventually
leaves the strict superlevel set `{z : X | α < N.toAdmissibleQuasiconcave z}` (radial
boundedness). -/
theorem not_forall_pos_smul_mem_strictSuperlevel_of_isN6Prime (N : FuzzyNorm 𝕜 X)
    (hN6' : N.IsN6Prime) {α : ℝ} (hα : 0 < α) {x : X} (hx : x ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ r • x ∉ {z : X | α < N.toAdmissibleQuasiconcave z} := by
  have htend := hN6' x hx
  have hev := htend.eventually (Iio_mem_nhds hα)
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
  let t₀ : ℝ≥0 := ⟨δ / 2, (half_pos hδ_pos).le⟩
  have ht₀_pos : 0 < t₀ := Subtype.mk_lt_mk.mpr (half_pos hδ_pos)
  have ht₀_dist : dist t₀ 0 < δ := by
    rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero]
    change |δ / 2| < δ
    rw [abs_of_pos (half_pos hδ_pos)]
    linarith
  have hlt : N x t₀ < α := hδ ht₀_dist ht₀_pos
  refine ⟨(t₀ : ℝ)⁻¹, inv_pos.mpr (NNReal.coe_pos.mpr ht₀_pos), ?_⟩
  rw [Set.mem_ofPred_eq, ← N.apply_of_pos_eq_toAdmissibleQuasiconcave x ht₀_pos]
  exact not_lt.mpr hlt.le

end MinkowskiGauge

/-! ### Generalized Decomposition Theorem (`Seminorm` family and `DecompSpace` norms) -/

section DecompositionTheorem

variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]

/-- The `𝕜`-seminorm `p_α` on `X` induced by a fuzzy norm `N` at any level `α < 1`. -/
noncomputable def decompSeminorm (N : FuzzyNorm 𝕜 X) {α : ℝ} (hα : α < 1) : Seminorm 𝕜 X :=
  Seminorm.of (N.decompFun α) (N.decompFun_add_le hα) (N.decompFun_smul hα)

lemma decompSeminorm_def (N : FuzzyNorm 𝕜 X) {α : ℝ} (hα : α < 1) (x : X) :
    N.decompSeminorm hα x = N.decompFun α x := rfl

@[simp, grind =] lemma decompSeminorm_apply (N : FuzzyNorm 𝕜 X) {α : ℝ} (hα : α < 1) (x : X) :
    N.decompSeminorm hα x = N.decompFun α x := rfl

/-- Evaluation of `N.decompSeminorm` at `0`. -/
theorem decompSeminorm_zero (N : FuzzyNorm 𝕜 X) {α : ℝ} (hα : α < 1) :
    N.decompSeminorm hα 0 = 0 := map_zero (N.decompSeminorm hα)

/-- Homogeneous scaling of `N.decompSeminorm`: `p_α(c • x) = ‖c‖ * p_α(x)`. -/
theorem decompSeminorm_smul (N : FuzzyNorm 𝕜 X) {α : ℝ} (hα : α < 1) (c : 𝕜) (x : X) :
    N.decompSeminorm hα (c • x) = ‖c‖ * N.decompSeminorm hα x :=
  map_smul_eq_mul (N.decompSeminorm hα) c x

/-- Triangle inequality for `N.decompSeminorm`: `p_α(x + y) ≤ p_α(x) + p_α(y)`. -/
theorem decompSeminorm_add_le (N : FuzzyNorm 𝕜 X) {α : ℝ} (hα : α < 1) (x y : X) :
    N.decompSeminorm hα (x + y) ≤ N.decompSeminorm hα x + N.decompSeminorm hα y :=
  map_add_le_add (N.decompSeminorm hα) x y

/-- Nonnegativity of `N.decompSeminorm`: `0 ≤ p_α(x)`. -/
theorem decompSeminorm_nonneg (N : FuzzyNorm 𝕜 X) {α : ℝ} (hα : α < 1) (x : X) :
    0 ≤ N.decompSeminorm hα x := apply_nonneg (N.decompSeminorm hα) x

/-- The `(0, 1)`-indexed family of seminorms `α ↦ p_α` associated to a fuzzy norm `N`. -/
noncomputable def decompFamily (N : FuzzyNorm 𝕜 X) (α : Set.Ioo (0 : ℝ) 1) : Seminorm 𝕜 X :=
  N.decompSeminorm α.2.2

lemma decompFamily_def (N : FuzzyNorm 𝕜 X) (α : Set.Ioo (0 : ℝ) 1) :
    N.decompFamily α = N.decompSeminorm α.2.2 := rfl

@[simp, grind =] lemma decompFamily_apply (N : FuzzyNorm 𝕜 X) (α : Set.Ioo (0 : ℝ) 1) (x : X) :
    N.decompFamily α x = N.decompFun α.1 x := rfl

/-- The seminorms `p_α` are ascending (`β ≤ α` implies `p_β ≤ p_α`). -/
theorem decompSeminorm_mono (N : FuzzyNorm 𝕜 X) {β α : ℝ} (hβ : β < 1) (hα : α < 1)
    (hβα : β ≤ α) : N.decompSeminorm hβ ≤ N.decompSeminorm hα :=
  fun x ↦ N.decompFun_mono hα hβα x

/-- The `(0, 1)`-indexed family `N.decompFamily` is ascending (`Monotone`). -/
theorem monotone_decompFamily (N : FuzzyNorm 𝕜 X) : Monotone N.decompFamily :=
  fun _ _ h ↦ N.decompSeminorm_mono _ _ h

/-- Under Condition `(N6')`, `p_α(x) > 0` for every `0 < α < 1` and every nonzero `x : X`. -/
theorem decompSeminorm_pos_of_ne_zero (N : FuzzyNorm 𝕜 X) (hN6' : N.IsN6Prime) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {x : X} (hx : x ≠ 0) : 0 < N.decompSeminorm hα1 x := by
  have hev := (hN6' x hx).eventually (Iio_mem_nhds hα0)
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
  have hhalf_pos : 0 < δ / 2 := half_pos hδ_pos
  refine lt_of_lt_of_le hhalf_pos (le_csInf (N.nonempty_decompSet hα1 x) fun t ht ↦ ?_)
  by_contra hlt
  push Not at hlt
  have ht_dist : dist t.toNNReal 0 < δ := by
    rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, Real.coe_toNNReal t ht.1.le, abs_of_pos ht.1]
    linarith
  have hsmall : N x t.toNNReal < α := hδ ht_dist (Real.toNNReal_pos.mpr ht.1)
  exact not_lt_of_ge hsmall.le ht.2

/-- Generalized Decomposition Theorem (point separation): under Condition `(N6')`, for every
`0 < α < 1` and `x : X`, `p_α(x) = 0` if and only if `x = 0`. -/
theorem decompSeminorm_eq_zero_iff (N : FuzzyNorm 𝕜 X) (hN6' : N.IsN6Prime) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (x : X) : N.decompSeminorm hα1 x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun hx ↦ hx ▸ N.decompSeminorm_zero hα1⟩
  by_contra hx
  exact (N.decompSeminorm_pos_of_ne_zero hN6' hα0 hα1 hx).ne' h

/-- Sharpness of Condition `(N6')` in the Generalized Decomposition Theorem: every `p_α`
(`0 < α < 1`) separates points (`p_α(x) = 0 → x = 0`) if and only if `N` satisfies `IsN6Prime`. -/
theorem forall_decompSeminorm_eq_zero_iff_isN6Prime (N : FuzzyNorm 𝕜 X) :
    (∀ (α : ℝ), 0 < α → ∀ (hα1 : α < 1) (x : X), N.decompSeminorm hα1 x = 0 → x = 0) ↔
      N.IsN6Prime := by
  refine ⟨fun hsep x hx ↦ ?_, fun hN6' α hα0 hα1 x hx ↦
    (N.decompSeminorm_eq_zero_iff hN6' hα0 hα1 x).mp hx⟩
  rw [tendsto_order]
  refine ⟨fun b hb ↦ Filter.Eventually.of_forall fun t ↦ hb.trans_le (N.nonneg x t),
    fun ε hε ↦ ?_⟩
  let α : ℝ := min (ε / 2) (1 / 2)
  have hα0 : 0 < α := lt_min (half_pos hε) (by norm_num)
  have hα1 : α < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hpos : 0 < N.decompSeminorm hα1 x :=
    (N.decompSeminorm_nonneg hα1 x).lt_of_ne' fun h0 ↦ hx (hsep α hα0 hα1 x h0)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨N.decompSeminorm hα1 x, hpos, fun t ht_dist ht_pos ↦ ?_⟩
  rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_pos (NNReal.coe_pos.mpr ht_pos)] at ht_dist
  have hnot_mem : (t : ℝ) ∉ N.decompSet α x := fun hmem ↦
    not_lt_of_ge (N.decompFun_le_of_mem hmem) ht_dist
  rw [mem_decompSet_iff, N.extendReal_coe, not_and] at hnot_mem
  have hle : N x t ≤ α := not_lt.mp (hnot_mem (NNReal.coe_pos.mpr ht_pos))
  exact hle.trans_lt ((min_le_left (ε / 2) (1 / 2)).trans_lt (half_lt_self hε))

/-- Direct `NormedAddCommGroup` structure on `X` induced by `N.decompFamily α` under `(N6')`. -/
@[instance_reducible]
noncomputable def normedAddCommGroupOfDecomp (N : FuzzyNorm 𝕜 X) (hN6' : N.IsN6Prime)
    (α : Set.Ioo (0 : ℝ) 1) : NormedAddCommGroup X :=
  let nrm : Norm X := ⟨N.decompFamily α⟩
  let core : @NormedSpace.Core 𝕜 X _ _ _ nrm :=
    { norm_nonneg := N.decompSeminorm_nonneg α.2.2
      norm_smul := N.decompSeminorm_smul α.2.2
      norm_triangle := N.decompSeminorm_add_le α.2.2
      norm_eq_zero_iff := N.decompSeminorm_eq_zero_iff hN6' α.2.1 α.2.2 }
  @NormedAddCommGroup.ofCore 𝕜 X _ _ _ nrm core

/-- Wrapper carrier equipping `X` with the norm `p_α` (`α ∈ (0, 1)`) from the Decomposition
Theorem without colliding with any preexisting topology or norm on `X`. -/
@[ext]
structure DecompSpace (N : FuzzyNorm 𝕜 X) (α : Set.Ioo (0 : ℝ) 1) where
  /-- The underlying vector in `X`. -/
  ofDecompSpace : X

namespace DecompSpace

/-- Canonical `AddCommGroup` structure on `N.DecompSpace α`. -/
instance instAddCommGroup (N : FuzzyNorm 𝕜 X) (α : Set.Ioo (0 : ℝ) 1) :
    AddCommGroup (N.DecompSpace α) where
  zero := ⟨0⟩
  add x y := ⟨x.1 + y.1⟩
  neg x := ⟨-x.1⟩
  sub x y := ⟨x.1 - y.1⟩
  nsmul n x := ⟨n • x.1⟩
  zsmul z x := ⟨z • x.1⟩
  add_assoc x y z := by ext; exact add_assoc x.1 y.1 z.1
  zero_add x := by ext; exact zero_add x.1
  add_zero x := by ext; exact add_zero x.1
  neg_add_cancel x := by ext; exact neg_add_cancel x.1
  add_comm x y := by ext; exact add_comm x.1 y.1
  sub_eq_add_neg x y := by ext; exact sub_eq_add_neg x.1 y.1
  nsmul_zero x := by ext; exact zero_smul ℕ x.1
  nsmul_succ n x := by ext; exact succ_nsmul x.1 n
  zsmul_zero' x := by ext; exact zero_smul ℤ x.1
  zsmul_succ' n x := by ext; exact SubNegMonoid.zsmul_succ' n x.1
  zsmul_neg' n x := by ext; exact SubNegMonoid.zsmul_neg' n x.1

/-- Canonical `𝕜`-module structure on `N.DecompSpace α`. -/
instance instModule (N : FuzzyNorm 𝕜 X) (α : Set.Ioo (0 : ℝ) 1) :
    Module 𝕜 (N.DecompSpace α) where
  smul c x := ⟨c • x.1⟩
  one_smul x := by ext; exact one_smul 𝕜 x.1
  mul_smul a b x := by ext; exact mul_smul a b x.1
  smul_zero a := by ext; exact smul_zero a
  smul_add a x y := by ext; exact smul_add a x.1 y.1
  add_smul a b x := by ext; exact add_smul a b x.1
  zero_smul x := by ext; exact zero_smul 𝕜 x.1

@[simp, grind =] lemma ofDecompSpace_zero (N : FuzzyNorm 𝕜 X) (α : Set.Ioo (0 : ℝ) 1) :
    (0 : N.DecompSpace α).ofDecompSpace = 0 := rfl

@[simp, grind =] lemma ofDecompSpace_add (N : FuzzyNorm 𝕜 X) (α : Set.Ioo (0 : ℝ) 1)
    (x y : N.DecompSpace α) : (x + y).ofDecompSpace = x.ofDecompSpace + y.ofDecompSpace := rfl

@[simp, grind =] lemma ofDecompSpace_neg (N : FuzzyNorm 𝕜 X) (α : Set.Ioo (0 : ℝ) 1)
    (x : N.DecompSpace α) : (-x).ofDecompSpace = -x.ofDecompSpace := rfl

@[simp, grind =] lemma ofDecompSpace_sub (N : FuzzyNorm 𝕜 X) (α : Set.Ioo (0 : ℝ) 1)
    (x y : N.DecompSpace α) : (x - y).ofDecompSpace = x.ofDecompSpace - y.ofDecompSpace := rfl

@[simp, grind =] lemma ofDecompSpace_smul (N : FuzzyNorm 𝕜 X) (α : Set.Ioo (0 : ℝ) 1)
    (c : 𝕜) (x : N.DecompSpace α) : (c • x).ofDecompSpace = c • x.ofDecompSpace := rfl

/-- The norm `‖x‖ = p_α(x)` on `N.DecompSpace α`. -/
noncomputable instance instNorm (N : FuzzyNorm 𝕜 X) (α : Set.Ioo (0 : ℝ) 1) :
    Norm (N.DecompSpace α) where
  norm x := N.decompFamily α x.ofDecompSpace

@[simp, grind =] lemma norm_def (N : FuzzyNorm 𝕜 X) (α : Set.Ioo (0 : ℝ) 1)
    (x : N.DecompSpace α) : ‖x‖ = N.decompFun α.1 x.ofDecompSpace := rfl

/-- Canonical `SeminormedSpace.Core` witness for `N.DecompSpace α`. -/
lemma seminormedCore (N : FuzzyNorm 𝕜 X) (α : Set.Ioo (0 : ℝ) 1) :
    SeminormedSpace.Core 𝕜 (N.DecompSpace α) where
  norm_nonneg x := N.decompSeminorm_nonneg α.2.2 x.1
  norm_smul c x := N.decompSeminorm_smul α.2.2 c x.1
  norm_triangle x y := N.decompSeminorm_add_le α.2.2 x.1 y.1

/-- Canonical `SeminormedAddCommGroup` structure on `N.DecompSpace α` for every `α ∈ (0, 1)`. -/
noncomputable instance instSeminormedAddCommGroup (N : FuzzyNorm 𝕜 X) (α : Set.Ioo (0 : ℝ) 1) :
    SeminormedAddCommGroup (N.DecompSpace α) :=
  SeminormedAddCommGroup.ofCore (seminormedCore N α)

/-- Canonical `NormedSpace 𝕜` structure on `N.DecompSpace α` for every `α ∈ (0, 1)`. -/
instance instNormedSpace (N : FuzzyNorm 𝕜 X) (α : Set.Ioo (0 : ℝ) 1) :
    NormedSpace 𝕜 (N.DecompSpace α) where
  norm_smul_le c x := by
    rw [norm_def, norm_def, ofDecompSpace_smul, ← decompSeminorm_apply N α.2.2,
      ← decompSeminorm_apply N α.2.2, N.decompSeminorm_smul α.2.2 c x.1]

/-- Under `[Fact N.IsN6Prime]`, `N.DecompSpace α` is a genuine `NormedAddCommGroup`. -/
noncomputable instance instNormedAddCommGroup (N : FuzzyNorm 𝕜 X) [Fact N.IsN6Prime]
    (α : Set.Ioo (0 : ℝ) 1) : NormedAddCommGroup (N.DecompSpace α) :=
  NormedAddCommGroup.ofCore
    { toCore := seminormedCore N α
      norm_eq_zero_iff := fun x ↦ by
        rw [norm_def, ← decompSeminorm_apply N α.2.2,
          N.decompSeminorm_eq_zero_iff Fact.out α.2.1 α.2.2, DecompSpace.ext_iff]
        rfl }

end DecompSpace

/-- Canonical `𝕜`-linear equivalence `X ≃ₗ[𝕜] N.DecompSpace α` identifying `X` with its `α`-normed
carrier. -/
def toDecompSpace (N : FuzzyNorm 𝕜 X) (α : Set.Ioo (0 : ℝ) 1) : X ≃ₗ[𝕜] N.DecompSpace α where
  toFun x := ⟨x⟩
  invFun x := x.ofDecompSpace
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] lemma ofDecompSpace_toDecompSpace (N : FuzzyNorm 𝕜 X) (α : Set.Ioo (0 : ℝ) 1)
    (x : X) : (N.toDecompSpace α x).ofDecompSpace = x := rfl

/-- The norm of `N.toDecompSpace α x` coincides with `N.decompFun α.1 x`. -/
@[grind =] lemma norm_toDecompSpace (N : FuzzyNorm 𝕜 X) (α : Set.Ioo (0 : ℝ) 1) (x : X) :
    ‖N.toDecompSpace α x‖ = N.decompFun α.1 x := rfl

@[simp, grind =] lemma toDecompSpace_symm_apply (N : FuzzyNorm 𝕜 X) (α : Set.Ioo (0 : ℝ) 1)
    (x : N.DecompSpace α) : (N.toDecompSpace α).symm x = x.ofDecompSpace := rfl

end DecompositionTheorem

/-! ### Explicit evaluations (`standard` and `scalarField`), counterexample witnesses, and
benchmarks -/

section ExamplesAndBenchmarks

/-- Closed-form decomposition of `FuzzyNorm.standard 𝕜 X`: for `0 ≤ α < 1`,
`p_α(x) = (α / (1 - α)) * ‖x‖`. -/
theorem decompSeminorm_standard_apply {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (x : X) :
    (standard 𝕜 X).decompSeminorm hα1 x = (α / (1 - α)) * ‖x‖ := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  rw [decompSeminorm_apply]
  by_cases hx : x = 0
  · subst hx
    rw [(standard 𝕜 X).decompFun_zero hα1, norm_zero, mul_zero]
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let t : ℝ := (α / (1 - α)) * ‖x‖ + ε
      have ht_pos : 0 < t := add_pos_of_nonneg_of_pos (by positivity) hε
      refine (standard 𝕜 X).decompFun_le_of_mem ⟨ht_pos, ?_⟩
      have ht_nn : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht_pos
      rw [extendReal_def, standard_apply_of_pos x ht_nn, Real.coe_toNNReal t ht_pos.le]
      have hden : 0 < t + ‖x‖ := by positivity
      rw [lt_div_iff₀ hden]
      have hid : α * ((α / (1 - α)) * ‖x‖ + ‖x‖) = (α / (1 - α)) * ‖x‖ := by
        field_simp [h1α.ne']
        ring
      have hlt_eps : α * ε < ε := by nlinarith
      dsimp only [t]
      linarith
    · refine le_csInf ((standard 𝕜 X).nonempty_decompSet hα1 x) fun t ht ↦ ?_
      have ht_pos : 0 < t := ht.1
      have ht_nn : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht_pos
      have hgt : α < t / (t + ‖x‖) := by
        have h := ht.2
        rwa [extendReal_def, standard_apply_of_pos x ht_nn, Real.coe_toNNReal t ht_pos.le] at h
      have hden : 0 < t + ‖x‖ := by positivity
      have hmul : α * (t + ‖x‖) < t := (lt_div_iff₀ hden).mp hgt
      have hsub : α * ‖x‖ < (1 - α) * t := by linarith
      rw [div_mul_eq_mul_div, div_le_iff₀ h1α]
      linarith

/-- On any nontrivial normed space, the seminorms `(standard 𝕜 X).decompSeminorm` are strictly
increasing in `α` on `[0, 1)` at every nonzero vector (refuting the reversed inequality
`p_α ≤ p_β` for `α ≥ β`). -/
theorem decompSeminorm_standard_strictMono {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [Nontrivial X] {β α : ℝ} (hβ0 : 0 ≤ β) (hβα : β < α) (hα1 : α < 1) :
    ∃ x : X, x ≠ 0 ∧
      (standard 𝕜 X).decompSeminorm (hβα.trans hα1) x < (standard 𝕜 X).decompSeminorm hα1 x := by
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  refine ⟨x, hx, ?_⟩
  rw [decompSeminorm_standard_apply hβ0 (hβα.trans hα1) x,
    decompSeminorm_standard_apply (hβ0.trans hβα.le) hα1 x]
  refine mul_lt_mul_of_pos_right ?_ hx_pos
  have h1β : 0 < 1 - β := sub_pos.mpr (hβα.trans hα1)
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  rw [div_lt_div_iff₀ h1β h1α]
  nlinarith

/-- Closed-form decomposition of `FuzzyNorm.scalarField 𝕜`: for `0 ≤ α < 1`, every `α`-norm
coincides with the standard norm `‖x‖` on `𝕜`. -/
theorem decompSeminorm_scalarField_apply {𝕜 : Type*} [RCLike 𝕜] {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) (x : 𝕜) :
    (scalarField 𝕜).decompSeminorm hα1 x = ‖x‖ := by
  rw [decompSeminorm_apply]
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have ht_pos : 0 < ‖x‖ + ε := add_pos_of_nonneg_of_pos (norm_nonneg x) hε
    refine (scalarField 𝕜).decompFun_le_of_mem ⟨ht_pos, ?_⟩
    rw [extendReal_def, scalarField_apply_of_lt]
    · exact hα1
    · rw [Real.coe_toNNReal _ ht_pos.le]
      linarith
  · refine le_csInf ((scalarField 𝕜).nonempty_decompSet hα1 x) fun t ht ↦ ?_
    by_contra hlt
    push Not at hlt
    have hle : (t.toNNReal : ℝ) ≤ ‖x‖ := by
      rw [Real.coe_toNNReal t ht.1.le]
      exact hlt.le
    have hgt := ht.2
    rw [extendReal_def, scalarField_apply_of_le hle] at hgt
    linarith [hgt, hα0]

/-- On **every** fuzzy normed linear space `(X, N)`, `N(0, t)` converges to `1` (not `0`) as
`t → 0⁺`, refuting literal quantification of Condition `(N6')` at `x = 0`. -/
theorem not_tendsto_zero_at_zero {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    (N : FuzzyNorm 𝕜 X) :
    ¬ Filter.Tendsto (N 0) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  intro h0
  have hev0 := h0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev0
  obtain ⟨δ, hδ_pos, hδ⟩ := hev0
  let t₀ : ℝ≥0 := ⟨δ / 2, (half_pos hδ_pos).le⟩
  have ht₀_pos : 0 < t₀ := Subtype.mk_lt_mk.mpr (half_pos hδ_pos)
  have ht₀_dist : dist t₀ 0 < δ := by
    rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero]
    change |δ / 2| < δ
    rw [abs_of_pos (half_pos hδ_pos)]
    linarith
  have hlt : N 0 t₀ < 1 / 2 := hδ ht₀_dist ht₀_pos
  rw [N.zero_apply_of_pos ht₀_pos] at hlt
  norm_num at hlt

/-- On **every** fuzzy normed linear space `(X, N)`, `N.extendReal 0` fails to converge to `0` on
the punctured neighborhood `nhdsWithin 0 {0}ᶜ` in `ℝ`. -/
theorem not_tendsto_extendReal_zero_at_zero {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] (N : FuzzyNorm 𝕜 X) :
    ¬ Filter.Tendsto (N.extendReal 0) (nhdsWithin 0 ({0}ᶜ : Set ℝ)) (nhds 0) := by
  intro h0
  have hev0 := h0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev0
  obtain ⟨δ, hδ_pos, hδ⟩ := hev0
  have hdist : dist (δ / 2) (0 : ℝ) < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]
    linarith
  have hlt : N.extendReal 0 (δ / 2) < 1 / 2 := hδ hdist (half_pos hδ_pos).ne'
  rw [extendReal_def, N.zero_apply_of_pos (Real.toNNReal_pos.mpr (half_pos hδ_pos))] at hlt
  norm_num at hlt

/-- On **every** fuzzy normed linear space `(X, N)`, the unguarded condition
`∀ x : X, Tendsto (N x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)` is false. -/
theorem not_forall_tendsto_zero {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    (N : FuzzyNorm 𝕜 X) :
    ¬ ∀ x : X, Filter.Tendsto (N x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  fun h ↦ N.not_tendsto_zero_at_zero (h 0)

/-- Joint intended-domain non-vacuity benchmark on the 2-dimensional complex Hilbert space
`EuclideanSpace ℂ (Fin 2)`: `standard ℂ (EuclideanSpace ℂ (Fin 2))` simultaneously satisfies
`(N7)` and `(N6')`, fails `(N6)`, and induces a strictly ascending family of genuine norms on
`EuclideanSpace ℂ (Fin 2)` given by `(α / (1 - α)) * ‖x‖`. -/
theorem standard_euclideanSpace_complex_fin_two_benchmark :
    let N := standard ℂ (EuclideanSpace ℂ (Fin 2))
    N.IsN6Prime ∧
      N.IsN7 ∧
      ¬ N.IsN6 ∧
      Monotone N.decompFamily ∧
      (∀ (α : Set.Ioo (0 : ℝ) 1) (x : EuclideanSpace ℂ (Fin 2)),
        (N.decompFamily α x = 0 ↔ x = 0) ∧
          N.decompFamily α x = (α.1 / (1 - α.1)) * ‖x‖) := by
  dsimp only
  refine ⟨isN6Prime_standard ℂ (EuclideanSpace ℂ (Fin 2)),
    isN7_standard ℂ (EuclideanSpace ℂ (Fin 2)),
    not_isN6_standard ℂ (EuclideanSpace ℂ (Fin 2)),
    (standard ℂ (EuclideanSpace ℂ (Fin 2))).monotone_decompFamily,
    fun α x ↦ ⟨?_, ?_⟩⟩
  · exact (standard ℂ (EuclideanSpace ℂ (Fin 2))).decompSeminorm_eq_zero_iff
      (isN6Prime_standard ℂ _) α.2.1 α.2.2 x
  · exact decompSeminorm_standard_apply α.2.1.le α.2.2 x

end ExamplesAndBenchmarks

end FuzzyNorm

end Papers.arxiv_2402_01283
