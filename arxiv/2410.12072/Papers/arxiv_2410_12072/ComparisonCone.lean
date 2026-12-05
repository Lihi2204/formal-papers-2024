module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Tanganelli Castrillón, "An improved
   stability result for Grünbaum's inequality", arXiv:2410.12072,
   https://arxiv.org/abs/2410.12072, DOI: https://doi.org/10.1007/s12220-025-02079-0. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12072.ComparisonModel

import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Comparison Cone, Cross-Section Profile, and Symmetric-Difference Formula

The Section-3 comparison cone `C = comparisonCone e K β`, its hyperplane slices, its section
radius profile `s(x) = comparisonRad e K β x`, the symmetric-difference identity
`volume.real (K ∆ C) = ∫ x, |g(x) ^ (n - 1) - s(x) ^ (n - 1)|`, and an explicit witness on
`symmHalfCube2` documenting the denominator typo in the containment proof of
Luca Tanganelli Castrillón, *An improved stability result for Grünbaum's inequality*
(`arXiv:2410.12072`).

## Main declarations (inside `Papers.arxiv_2410_12072`)

- **Comparison cone & profile**: `comparisonVertex`, `comparisonVertex_def`,
  `comparisonBaseSlice`, `comparisonBaseSlice_def`, `comparisonCone`,
  `comparisonCone_def`, `comparisonRad`, `comparisonRad_def`,
  `IsNormalizedBody.isCone_comparisonCone`,
  `IsNormalizedBody.hyperplaneSlice_comparisonCone`,
  `IsNormalizedBody.hyperplaneSlice_comparisonCone_eq_empty`,
  `IsNormalizedBody.hyperplaneSlice_comparisonCone_zero`,
  `IsNormalizedBody.sectionVol_comparisonCone_of_mem`,
  `IsNormalizedBody.sectionVol_comparisonCone_of_notMem`,
  `IsNormalizedBody.comparisonRad_of_mem`, `IsNormalizedBody.comparisonRad_of_notMem`,
  `comparisonRad_nonneg`, `IsNormalizedBody.comparisonRad_zero`,
  `IsNormalizedBody.integrable_comparisonRad_pow`.
- **Containment & symmetric-difference identity**:
  `IsNormalizedBody.comparisonCone_inter_halfspace_nonneg_subset`,
  `IsNormalizedBody.halfspace_modelLeft_zero_subset_comparisonCone`,
  `IsNormalizedBody.sectionVol_symmDiff_comparisonCone`,
  `IsNormalizedBody.volumeReal_symmDiff_comparisonCone`.
- **Source proof erratum witness**: `erratum_comparison_point_bprime_not_zero_slice`.

## Source correspondence

`main.tex`, Section 3 (`arXiv:2410.12072`):
- Definition of comparison cone $C$ and profile $s$ (lines 400–405): `comparisonVertex`,
  `comparisonBaseSlice`, `comparisonCone`, `comparisonRad`.
- First proposition on slices and profile $s(x) = g(0)(b - x)/b$ (lines 407–413):
  `IsNormalizedBody.hyperplaneSlice_comparisonCone`,
  `IsNormalizedBody.hyperplaneSlice_comparisonCone_zero`,
  `IsNormalizedBody.comparisonRad_of_mem`.
- Second proposition $|K \Delta C| = \int |g^{n-1} - s^{n-1}|$ (lines 414–431):
  `IsNormalizedBody.comparisonCone_inter_halfspace_nonneg_subset`,
  `IsNormalizedBody.halfspace_modelLeft_zero_subset_comparisonCone`,
  `IsNormalizedBody.volumeReal_symmDiff_comparisonCone`.

## Formalization Notes

* `main.tex`, proof of the second proposition in Section 3
  (line 424): writes `Q := (b' / (b' - x)) • P + (-x / (b' - x)) • S ∈ {0} × K₀` for
  `P = (x, y) ∈ K ∩ ([a', 0] × ℝ^{n-1})`, using `b'` instead of `b`, and concludes `P ∈ C`
  from lying on the line `(SQ)` with `a' ≤ x ≤ b`. Because `⟪e, S⟫ = b`, using `b'` gives
  `⟪e, Q⟫ = x * (b' - b) / (b' - x)`, which is nonzero whenever `b' ≠ b` and `x ≠ 0`
  (witnessed on `symmHalfCube2` at `P = (-1 / 4) • e₀Two` by
  `erratum_comparison_point_bprime_not_zero_slice`). Replacing `b'` with `b` puts `Q` in
  `{0} × K₀ = {0} × C₀` and makes the line `(SQ)` argument hold for `a' ≤ x ≤ b`, which
  `IsNormalizedBody.halfspace_modelLeft_zero_subset_comparisonCone` establishes directly via
  slice dilation `y = β + ((b - x) / b) • (y_Q - β) ∈ C_x`.
-/

@[expose] public section

namespace Papers.arxiv_2410_12072

open Convex MeasureTheory Set
open scoped Pointwise RealInnerProductSpace symmDiff

section ComparisonConeBasicDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Vertex `S = (β : E) + supportMax e K • e` of the comparison cone. -/
noncomputable def comparisonVertex (e : E) (K : Set E) (β : (ℝ ∙ e)ᗮ) : E :=
  (β : E) + supportMax e K • e

/-- Definitional unfolding lemma for `comparisonVertex`. -/
theorem comparisonVertex_def (e : E) (K : Set E) (β : (ℝ ∙ e)ᗮ) :
    comparisonVertex e K β = (β : E) + supportMax e K • e := rfl

end ComparisonConeBasicDefs

section ComparisonConeDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Base slice `β + ((b - a') / b) • (K_0 - β)` in `(ℝ ∙ e)ᗮ` at height `a' = modelLeft e K`. -/
noncomputable def comparisonBaseSlice (e : E) (K : Set E) (β : (ℝ ∙ e)ᗮ) : Set (ℝ ∙ e)ᗮ :=
  β +ᵥ (((supportMax e K - modelLeft e K) / supportMax e K) • ((-β) +ᵥ hyperplaneSlice e K 0))

/-- Definitional unfolding lemma for `comparisonBaseSlice`. -/
theorem comparisonBaseSlice_def (e : E) (K : Set E) (β : (ℝ ∙ e)ᗮ) :
    comparisonBaseSlice e K β =
      β +ᵥ (((supportMax e K - modelLeft e K) / supportMax e K) •
        ((-β) +ᵥ hyperplaneSlice e K 0)) := rfl

/-- The comparison cone with vertex `comparisonVertex e K β` and base
`comparisonBaseSlice e K β` at height `modelLeft e K`. -/
noncomputable def comparisonCone (e : E) (K : Set E) (β : (ℝ ∙ e)ᗮ) : Set E :=
  convexHull ℝ
    (insert (comparisonVertex e K β)
      ((fun y : (ℝ ∙ e)ᗮ ↦ (y : E) + modelLeft e K • e) '' comparisonBaseSlice e K β))

/-- Definitional unfolding lemma for `comparisonCone`. -/
theorem comparisonCone_def (e : E) (K : Set E) (β : (ℝ ∙ e)ᗮ) :
    comparisonCone e K β =
      convexHull ℝ
        (insert (comparisonVertex e K β)
          ((fun y : (ℝ ∙ e)ᗮ ↦ (y : E) + modelLeft e K • e) '' comparisonBaseSlice e K β)) :=
  rfl

/-- Section radius profile `s(x) = sectionRad e (comparisonCone e K β) x` of the comparison cone. -/
noncomputable def comparisonRad (e : E) (K : Set E) (β : (ℝ ∙ e)ᗮ) (x : ℝ) : ℝ :=
  sectionRad e (comparisonCone e K β) x

/-- Definitional unfolding lemma for `comparisonRad`. -/
theorem comparisonRad_def (e : E) (K : Set E) (β : (ℝ ∙ e)ᗮ) (x : ℝ) :
    comparisonRad e K β x = sectionRad e (comparisonCone e K β) x := rfl

/-- Nonnegativity of `comparisonRad e K β x`. -/
theorem comparisonRad_nonneg (e : E) (K : Set E) (β : (ℝ ∙ e)ᗮ) (x : ℝ) :
    0 ≤ comparisonRad e K β x :=
  sectionRad_nonneg e (comparisonCone e K β) x

private lemma comparisonBaseSlice_convex {e : E} {K : Set E} (hK : IsNormalizedBody e K)
    (β : (ℝ ∙ e)ᗮ) : Convex ℝ (comparisonBaseSlice e K β) := by
  rw [comparisonBaseSlice_def]
  exact (((convex_hyperplaneSlice hK.convex 0).vadd (-β)).smul _).vadd β

private lemma comparisonBaseSlice_isCompact {e : E} {K : Set E} (hK : IsNormalizedBody e K)
    (β : (ℝ ∙ e)ᗮ) : IsCompact (comparisonBaseSlice e K β) := by
  rw [comparisonBaseSlice_def]
  exact (((isCompact_hyperplaneSlice hK.isCompact 0).vadd (-β)).smul _).vadd β

private lemma hyperplaneSlice_zero_nonempty {e : E} {K : Set E}
    (hd : 2 ≤ Module.finrank ℝ E) (hK : IsNormalizedBody e K) :
    (hyperplaneSlice e K 0).Nonempty := by
  by_contra hemp
  rw [not_nonempty_iff_eq_empty] at hemp
  have h0 : sectionVol e K 0 = 0 := by rw [sectionVol_def, hemp, measureReal_empty]
  linarith [hK.sectionVol_zero_pos hd]

private lemma comparisonBaseSlice_nonempty {e : E} {K : Set E}
    (hd : 2 ≤ Module.finrank ℝ E) (hK : IsNormalizedBody e K) (β : (ℝ ∙ e)ᗮ) :
    (comparisonBaseSlice e K β).Nonempty := by
  obtain ⟨y₀, hy₀⟩ := hyperplaneSlice_zero_nonempty hd hK
  rw [comparisonBaseSlice_def]
  exact ⟨_, ⟨_, ⟨_, ⟨y₀, hy₀, rfl⟩, rfl⟩, rfl⟩⟩

/-- `comparisonCone e K β` is a cone. -/
theorem IsNormalizedBody.isCone_comparisonCone {e : E} {K : Set E}
    (hK : IsNormalizedBody e K) (β : (ℝ ∙ e)ᗮ) :
    IsCone (comparisonCone e K β) := by
  rw [comparisonCone_def]
  exact isCone_convexHull_insert_slice hK.norm_eq_one (modelLeft e K)
    (comparisonBaseSlice_isCompact hK β) (comparisonBaseSlice_convex hK β)
    (comparisonVertex e K β)

/-- Outside `[modelLeft e K, supportMax e K]`, every hyperplane slice of `comparisonCone e K β`
is empty. -/
theorem IsNormalizedBody.hyperplaneSlice_comparisonCone_eq_empty {e : E} {K : Set E}
    (hd : 2 ≤ Module.finrank ℝ E) (hK : IsNormalizedBody e K) (β : (ℝ ∙ e)ᗮ) {x : ℝ}
    (hx : x ∉ Icc (modelLeft e K) (supportMax e K)) :
    hyperplaneSlice e (comparisonCone e K β) x = ∅ := by
  have ha'b : modelLeft e K ≤ supportMax e K :=
    (hK.modelLeft_lt_zero hd).le.trans hK.zero_lt_supportMax.le
  rw [comparisonCone_def, comparisonVertex_def]
  exact hyperplaneSlice_cone_eq_empty hK.norm_eq_one β (comparisonBaseSlice_convex hK β)
    (by rwa [Set.uIcc_of_le ha'b])

private lemma smul_vadd_smul_comb {V : Type*} [AddCommGroup V] [Module ℝ V]
    {b a' x : ℝ} (hb : b ≠ 0) (hba' : b - a' ≠ 0) (β y₀ : V) :
    (1 - (b - x) / (b - a')) • β +
        ((b - x) / (b - a')) • (β + ((b - a') / b) • (-β + y₀)) =
      β + ((b - x) / b) • (-β + y₀) := by
  have hcoeff : ((b - x) / (b - a')) * ((b - a') / b) = (b - x) / b := by
    field_simp [hba', hb]
  rw [smul_add, smul_smul, hcoeff, ← add_assoc, ← add_smul, sub_add_cancel, one_smul]

/-- On `[modelLeft e K, supportMax e K]`, the slice of `comparisonCone e K β` at height `x`
equals `β + ((b - x) / b) • (K_0 - β)`. -/
theorem IsNormalizedBody.hyperplaneSlice_comparisonCone {e : E} {K : Set E}
    (hd : 2 ≤ Module.finrank ℝ E) (hK : IsNormalizedBody e K) (β : (ℝ ∙ e)ᗮ) {x : ℝ}
    (hx : x ∈ Icc (modelLeft e K) (supportMax e K)) :
    hyperplaneSlice e (comparisonCone e K β) x =
      β +ᵥ (((supportMax e K - x) / supportMax e K) • ((-β) +ᵥ hyperplaneSlice e K 0)) := by
  set a' := modelLeft e K
  set b := supportMax e K
  have ha'b : a' < b := (hK.modelLeft_lt_zero hd).trans hK.zero_lt_supportMax
  have hb_pos : 0 < b := hK.zero_lt_supportMax
  have hba'_ne : b - a' ≠ 0 := (sub_pos.mpr ha'b).ne'
  rw [comparisonCone_def, comparisonVertex_def,
    hyperplaneSlice_cone hK.norm_eq_one β ha'b.ne (comparisonBaseSlice_convex hK β)
      (comparisonBaseSlice_nonempty hd hK β) (by rwa [Set.uIcc_of_le ha'b.le])]
  ext z
  simp only [comparisonBaseSlice_def, mem_vadd_set, mem_smul_set, vadd_eq_add]
  dsimp only [a', b] at hb_pos hba'_ne ⊢
  constructor
  · rintro ⟨_, ⟨_, ⟨_, ⟨_, ⟨y₀, hy₀, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    refine ⟨((supportMax e K - x) / supportMax e K) • (-β + y₀),
      ⟨-β + y₀, ⟨y₀, hy₀, rfl⟩, rfl⟩, ?_⟩
    exact (smul_vadd_smul_comb (b := supportMax e K) (a' := modelLeft e K) (x := x)
      hb_pos.ne' hba'_ne β y₀).symm
  · rintro ⟨_, ⟨_, ⟨y₀, hy₀, rfl⟩, rfl⟩, rfl⟩
    refine ⟨((supportMax e K - x) / (supportMax e K - modelLeft e K)) •
        (β + ((supportMax e K - modelLeft e K) / supportMax e K) • (-β + y₀)),
      ⟨β + ((supportMax e K - modelLeft e K) / supportMax e K) • (-β + y₀),
        ⟨((supportMax e K - modelLeft e K) / supportMax e K) • (-β + y₀),
          ⟨-β + y₀, ⟨y₀, hy₀, rfl⟩, rfl⟩, rfl⟩, rfl⟩, ?_⟩
    exact smul_vadd_smul_comb (b := supportMax e K) (a' := modelLeft e K) (x := x)
      hb_pos.ne' hba'_ne β y₀

/-- At `x = 0`, the slice of `comparisonCone e K β` equals `hyperplaneSlice e K 0`. -/
theorem IsNormalizedBody.hyperplaneSlice_comparisonCone_zero {e : E} {K : Set E}
    (hd : 2 ≤ Module.finrank ℝ E) (hK : IsNormalizedBody e K) (β : (ℝ ∙ e)ᗮ) :
    hyperplaneSlice e (comparisonCone e K β) 0 = hyperplaneSlice e K 0 := by
  have h0 : (0 : ℝ) ∈ Icc (modelLeft e K) (supportMax e K) :=
    ⟨(hK.modelLeft_lt_zero hd).le, hK.zero_lt_supportMax.le⟩
  rw [hK.hyperplaneSlice_comparisonCone hd β h0, sub_zero, div_self hK.zero_lt_supportMax.ne',
    one_smul, vadd_vadd, add_neg_cancel, zero_vadd]

/-- Section volume of `comparisonCone e K β` on `[modelLeft e K, supportMax e K]`. -/
theorem IsNormalizedBody.sectionVol_comparisonCone_of_mem {e : E} {K : Set E}
    (hd : 2 ≤ Module.finrank ℝ E) (hK : IsNormalizedBody e K) (β : (ℝ ∙ e)ᗮ) {x : ℝ}
    (hx : x ∈ Icc (modelLeft e K) (supportMax e K)) :
    sectionVol e (comparisonCone e K β) x =
      ((supportMax e K - x) / supportMax e K) ^ (Module.finrank ℝ E - 1) * sectionVol e K 0 := by
  have he_ne : e ≠ 0 := hK.ne_zero
  have hrank : Module.finrank ℝ (ℝ ∙ e)ᗮ = Module.finrank ℝ E - 1 :=
    Submodule.finrank_orthogonal_span_singleton_eq_finrank_sub_one he_ne
  have hnn : 0 ≤ (supportMax e K - x) / supportMax e K :=
    div_nonneg (sub_nonneg.mpr hx.2) hK.zero_lt_supportMax.le
  rw [sectionVol_def, hK.hyperplaneSlice_comparisonCone hd β hx, Measure.real,
    measure_vadd, Measure.addHaar_smul_of_nonneg volume hnn, measure_vadd, hrank,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hnn _), ← Measure.real, sectionVol_def]

/-- Section volume of `comparisonCone e K β` outside `[modelLeft e K, supportMax e K]`. -/
theorem IsNormalizedBody.sectionVol_comparisonCone_of_notMem {e : E} {K : Set E}
    (hd : 2 ≤ Module.finrank ℝ E) (hK : IsNormalizedBody e K) (β : (ℝ ∙ e)ᗮ) {x : ℝ}
    (hx : x ∉ Icc (modelLeft e K) (supportMax e K)) :
    sectionVol e (comparisonCone e K β) x = 0 := by
  rw [sectionVol_def, hK.hyperplaneSlice_comparisonCone_eq_empty hd β hx, measureReal_empty]

/-- Evaluation of `comparisonRad e K β x` on `[modelLeft e K, supportMax e K]`:
`comparisonRad e K β x = sectionRad e K 0 * (supportMax e K - x) / supportMax e K`. -/
theorem IsNormalizedBody.comparisonRad_of_mem {e : E} {K : Set E}
    (hd : 2 ≤ Module.finrank ℝ E) (hK : IsNormalizedBody e K) (β : (ℝ ∙ e)ᗮ) {x : ℝ}
    (hx : x ∈ Icc (modelLeft e K) (supportMax e K)) :
    comparisonRad e K β x =
      sectionRad e K 0 * (supportMax e K - x) / supportMax e K := by
  have hnn : 0 ≤ (supportMax e K - x) / supportMax e K :=
    div_nonneg (sub_nonneg.mpr hx.2) hK.zero_lt_supportMax.le
  rw [comparisonRad_def, sectionRad_def, hK.sectionVol_comparisonCone_of_mem hd β hx,
    Real.mul_rpow (pow_nonneg hnn _) (sectionVol_nonneg e K 0),
    Real.pow_rpow_inv_natCast hnn (by omega), ← sectionRad_def]
  ring

/-- Evaluation of `comparisonRad e K β x` outside `[modelLeft e K, supportMax e K]`. -/
theorem IsNormalizedBody.comparisonRad_of_notMem {e : E} {K : Set E}
    (hd : 2 ≤ Module.finrank ℝ E) (hK : IsNormalizedBody e K) (β : (ℝ ∙ e)ᗮ) {x : ℝ}
    (hx : x ∉ Icc (modelLeft e K) (supportMax e K)) :
    comparisonRad e K β x = 0 := by
  have hne : ((Module.finrank ℝ E - 1 : ℕ) : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  rw [comparisonRad_def, sectionRad_def, hK.sectionVol_comparisonCone_of_notMem hd β hx,
    Real.zero_rpow hne]

/-- At `x = 0`, `comparisonRad e K β 0 = sectionRad e K 0`. -/
theorem IsNormalizedBody.comparisonRad_zero {e : E} {K : Set E}
    (hd : 2 ≤ Module.finrank ℝ E) (hK : IsNormalizedBody e K) (β : (ℝ ∙ e)ᗮ) :
    comparisonRad e K β 0 = sectionRad e K 0 := by
  have h0 : (0 : ℝ) ∈ Icc (modelLeft e K) (supportMax e K) :=
    ⟨(hK.modelLeft_lt_zero hd).le, hK.zero_lt_supportMax.le⟩
  rw [hK.comparisonRad_of_mem hd β h0, sub_zero,
    mul_div_cancel_right₀ _ hK.zero_lt_supportMax.ne']

/-- Integrability of `x ↦ comparisonRad e K β x ^ (n - 1)` on `ℝ`. -/
theorem IsNormalizedBody.integrable_comparisonRad_pow {e : E} {K : Set E}
    (hd : 2 ≤ Module.finrank ℝ E) (hK : IsNormalizedBody e K) (β : (ℝ ∙ e)ᗮ) :
    Integrable (fun x ↦ comparisonRad e K β x ^ (Module.finrank ℝ E - 1)) := by
  have heq : (fun x ↦ comparisonRad e K β x ^ (Module.finrank ℝ E - 1)) =
      sectionVol e (comparisonCone e K β) := funext fun x ↦ by
    rw [comparisonRad_def, sectionRad_pow_eq hd]
  rw [heq]
  exact integrable_sectionVol (hK.isCone_comparisonCone β).isCompact hK.norm_eq_one

end ComparisonConeDefs

section ContainmentAndSymmDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- On the nonnegative halfspace `{p | 0 ≤ ⟪e, p⟫}`, `comparisonCone e K β` is contained in `K`. -/
theorem IsNormalizedBody.comparisonCone_inter_halfspace_nonneg_subset {e : E} {K : Set E}
    (hd : 2 ≤ Module.finrank ℝ E) (hK : IsNormalizedBody e K) {β : (ℝ ∙ e)ᗮ}
    (hβ : β ∈ hyperplaneSlice e K (supportMax e K)) :
    {p ∈ comparisonCone e K β | 0 ≤ ⟪e, p⟫} ⊆ {p ∈ K | 0 ≤ ⟪e, p⟫} := by
  intro p ⟨hpC, hp0⟩
  refine ⟨?_, hp0⟩
  set x : ℝ := ⟪e, p⟫
  set b : ℝ := supportMax e K
  let y : (ℝ ∙ e)ᗮ := ((TauCeti.orthogonalLineEquiv e hK.norm_eq_one).symm p).1
  have hp_eq : p = (y : E) + x • e := by
    have h := TauCeti.orthogonalLineEquiv_symm_fst e hK.norm_eq_one p
    dsimp only [y, x]
    rw [h, sub_add_cancel]
  have hy_slice : y ∈ hyperplaneSlice e (comparisonCone e K β) x := by
    rwa [mem_hyperplaneSlice_iff, ← hp_eq]
  have hx_mem : x ∈ Icc (modelLeft e K) b := by
    by_contra hnot
    rw [hK.hyperplaneSlice_comparisonCone_eq_empty hd β hnot] at hy_slice
    exact hy_slice
  rw [hK.hyperplaneSlice_comparisonCone hd β hx_mem] at hy_slice
  rcases hy_slice with ⟨_, ⟨_, ⟨y₀, hy₀, rfl⟩, rfl⟩, hy_eq⟩
  have hb_pos : 0 < b := hK.zero_lt_supportMax
  have hx0 : 0 ≤ x := hp0
  have hxb : x ≤ b := hx_mem.2
  have ht1 : 0 ≤ x / b := div_nonneg hx0 hb_pos.le
  have ht2 : 0 ≤ 1 - x / b := sub_nonneg.mpr ((div_le_one hb_pos).mpr hxb)
  have hy_comb : (y : E) = (x / b) • (β : E) + (1 - x / b) • (y₀ : E) := by
    have hy' := congrArg (Subtype.val : (ℝ ∙ e)ᗮ → E) hy_eq.symm
    simp only [vadd_eq_add, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_neg] at hy'
    dsimp only [b] at hy' hb_pos ⊢
    have h1 : 1 - (supportMax e K - x) / supportMax e K = x / supportMax e K := by
      rw [sub_div, div_self hb_pos.ne']; ring
    have h2 : (supportMax e K - x) / supportMax e K = 1 - x / supportMax e K := by
      rw [sub_div, div_self hb_pos.ne']
    calc (y : E) = (β : E) + ((supportMax e K - x) / supportMax e K) • (-(β : E) + (y₀ : E)) :=
          hy'
      _ = (1 - (supportMax e K - x) / supportMax e K) • (β : E) +
            ((supportMax e K - x) / supportMax e K) • (y₀ : E) := by module
      _ = (x / supportMax e K) • (β : E) + (1 - x / supportMax e K) • (y₀ : E) := by
          rw [h1, h2]
  have hp_comb : p = (x / b) • ((β : E) + b • e) + (1 - x / b) • ((y₀ : E) + (0 : ℝ) • e) := by
    rw [hp_eq, hy_comb, zero_smul ℝ e, add_zero, smul_add, smul_smul,
      div_mul_cancel₀ x hb_pos.ne']
    abel
  have hS_mem : (β : E) + b • e ∈ K := (mem_hyperplaneSlice_iff).mp hβ
  have hY_mem : (y₀ : E) + (0 : ℝ) • e ∈ K := (mem_hyperplaneSlice_iff).mp hy₀
  rw [hp_comb]
  exact hK.convex hS_mem hY_mem ht1 ht2 (add_sub_cancel _ _)

/-- On the strip `{p | modelLeft e K ≤ ⟪e, p⟫ ≤ 0}`, `K` is contained in
`comparisonCone e K β`. -/
theorem IsNormalizedBody.halfspace_modelLeft_zero_subset_comparisonCone {e : E} {K : Set E}
    (hd : 2 ≤ Module.finrank ℝ E) (hK : IsNormalizedBody e K) {β : (ℝ ∙ e)ᗮ}
    (hβ : β ∈ hyperplaneSlice e K (supportMax e K)) :
    {p ∈ K | ⟪e, p⟫ ∈ Icc (modelLeft e K) 0} ⊆ comparisonCone e K β := by
  intro p ⟨hpK, hpx⟩
  set x : ℝ := ⟪e, p⟫
  set b : ℝ := supportMax e K
  have hb_pos : 0 < b := hK.zero_lt_supportMax
  have hbx_pos : 0 < b - x := by linarith [hpx.2]
  let S : E := (β : E) + b • e
  have hS_mem : S ∈ K := (mem_hyperplaneSlice_iff).mp hβ
  let Q : E := (b / (b - x)) • p + (-x / (b - x)) • S
  have hQ_mem : Q ∈ K := by
    refine hK.convex hpK hS_mem (div_nonneg hb_pos.le hbx_pos.le)
      (div_nonneg (by linarith [hpx.2]) hbx_pos.le) ?_
    rw [← add_div, ← sub_eq_add_neg, div_self hbx_pos.ne']
  have hS_in : ⟪e, S⟫ = b := TauCeti.inner_add_smul e hK.norm_eq_one β b
  have hQ_in : ⟪e, Q⟫ = 0 := by
    dsimp only [Q]
    rw [inner_add_right, inner_smul_right, inner_smul_right, show ⟪e, p⟫ = x from rfl, hS_in]
    field_simp [hbx_pos.ne']
    ring
  let y_p : (ℝ ∙ e)ᗮ := ((TauCeti.orthogonalLineEquiv e hK.norm_eq_one).symm p).1
  let y_Q : (ℝ ∙ e)ᗮ := ((TauCeti.orthogonalLineEquiv e hK.norm_eq_one).symm Q).1
  have hp_eq : p = (y_p : E) + x • e := by
    have h := TauCeti.orthogonalLineEquiv_symm_fst e hK.norm_eq_one p
    dsimp only [y_p, x]
    rw [h, sub_add_cancel]
  have hQ_eq : Q = (y_Q : E) := by
    have h := TauCeti.orthogonalLineEquiv_symm_fst e hK.norm_eq_one Q
    rw [hQ_in, zero_smul, sub_zero] at h
    exact h.symm
  have hyQ_slice : y_Q ∈ hyperplaneSlice e K 0 := by
    rw [mem_hyperplaneSlice_iff, zero_smul, add_zero, ← hQ_eq]
    exact hQ_mem
  have hp_repr : p = ((b - x) / b) • Q + (x / b) • S := by
    dsimp only [Q]
    rw [smul_add, smul_smul, smul_smul,
      show ((b - x) / b) * (b / (b - x)) = 1 by field_simp [hb_pos.ne', hbx_pos.ne'],
      one_smul, add_assoc, ← add_smul,
      show ((b - x) / b) * (-x / (b - x)) + x / b = 0 by
        field_simp [hb_pos.ne', hbx_pos.ne']; ring,
      zero_smul, add_zero]
  have hyp_eq : y_p = β +ᵥ (((b - x) / b) • ((-β) +ᵥ y_Q)) := by
    apply Subtype.ext
    have h1 : (y_p : E) + x • e = ((b - x) / b) • (y_Q : E) + (x / b) • ((β : E) + b • e) := by
      calc (y_p : E) + x • e = p := hp_eq.symm
        _ = ((b - x) / b) • Q + (x / b) • S := hp_repr
        _ = ((b - x) / b) • (y_Q : E) + (x / b) • ((β : E) + b • e) := by rw [hQ_eq]
    rw [smul_add, smul_smul, div_mul_cancel₀ _ hb_pos.ne'] at h1
    have h2 : (y_p : E) = ((b - x) / b) • (y_Q : E) + (x / b) • (β : E) := by
      rw [← add_sub_cancel_right (y_p : E) (x • e), h1]
      abel
    simp only [vadd_eq_add, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_neg]
    have hx_coeff : x / b = 1 - (b - x) / b := by rw [sub_div, div_self hb_pos.ne']; ring
    rw [h2, hx_coeff]
    module
  have hx_mem : x ∈ Icc (modelLeft e K) b := ⟨hpx.1, hpx.2.trans hb_pos.le⟩
  have hyp_slice : y_p ∈ hyperplaneSlice e (comparisonCone e K β) x := by
    rw [hK.hyperplaneSlice_comparisonCone hd β hx_mem, hyp_eq]
    exact ⟨_, ⟨_, ⟨y_Q, hyQ_slice, rfl⟩, rfl⟩, rfl⟩
  rw [mem_hyperplaneSlice_iff, ← hp_eq] at hyp_slice
  exact hyp_slice

private lemma sectionVol_symmDiff_of_subset {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {A B : Set F} (hAB : A ⊆ B) (hB_fin : volume B ≠ ⊤) (hA_meas : MeasurableSet A) :
    volume.real (A ∆ B) = |volume.real A - volume.real B| := by
  have hsd : A ∆ B = B \ A := by
    ext x
    simp only [Set.mem_symmDiff, mem_sdiff]
    exact ⟨fun h ↦ h.elim (fun ⟨hxA, hxB⟩ ↦ absurd (hAB hxA) hxB) id, fun hx ↦ Or.inr hx⟩
  rw [hsd, Measure.real, measure_sdiff hAB hA_meas.nullMeasurableSet
    (ne_top_of_le_ne_top hB_fin (measure_mono hAB)),
    ENNReal.toReal_sub_of_le (measure_mono hAB) hB_fin, ← Measure.real, ← Measure.real,
    abs_of_nonpos (sub_nonpos.mpr (measureReal_mono hAB hB_fin))]
  ring

private lemma sectionVol_symmDiff_of_superset {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {A B : Set F} (hBA : B ⊆ A) (hA_fin : volume A ≠ ⊤) (hB_meas : MeasurableSet B) :
    volume.real (A ∆ B) = |volume.real A - volume.real B| := by
  rw [symmDiff_comm, sectionVol_symmDiff_of_subset hBA hA_fin hB_meas, abs_sub_comm]

/-- Pointwise section-volume identity for `K ∆ comparisonCone e K β`:
for all `x : ℝ`, `sectionVol e (K ∆ C) x = |sectionVol e K x - sectionVol e C x|`. -/
theorem IsNormalizedBody.sectionVol_symmDiff_comparisonCone {e : E} {K : Set E}
    (hd : 2 ≤ Module.finrank ℝ E) (hK : IsNormalizedBody e K) {β : (ℝ ∙ e)ᗮ}
    (hβ : β ∈ hyperplaneSlice e K (supportMax e K)) (x : ℝ) :
    sectionVol e (K ∆ comparisonCone e K β) x =
      |sectionVol e K x - sectionVol e (comparisonCone e K β) x| := by
  set C := comparisonCone e K β
  have hC_comp : IsCompact C := (hK.isCone_comparisonCone β).isCompact
  have hslice_eq : hyperplaneSlice e (K ∆ C) x =
      (hyperplaneSlice e K x) ∆ (hyperplaneSlice e C x) := by
    ext y
    simp only [mem_hyperplaneSlice_iff, Set.mem_symmDiff]
  rw [sectionVol_def, hslice_eq, sectionVol_def, sectionVol_def]
  have hKx_comp : IsCompact (hyperplaneSlice e K x) := isCompact_hyperplaneSlice hK.isCompact x
  have hCx_comp : IsCompact (hyperplaneSlice e C x) := isCompact_hyperplaneSlice hC_comp x
  rcases le_or_gt 0 x with hx_nn | hx_neg
  · have hsub : hyperplaneSlice e C x ⊆ hyperplaneSlice e K x := fun y hy ↦ by
      have hpC : (y : E) + x • e ∈ C := (mem_hyperplaneSlice_iff).mp hy
      have hp0 : 0 ≤ ⟪e, (y : E) + x • e⟫ := by
        rw [TauCeti.inner_add_smul e hK.norm_eq_one y x]
        exact hx_nn
      exact (hK.comparisonCone_inter_halfspace_nonneg_subset hd hβ ⟨hpC, hp0⟩).1
    exact sectionVol_symmDiff_of_superset hsub hKx_comp.measure_lt_top.ne
      hCx_comp.isClosed.measurableSet
  · by_cases hxa' : modelLeft e K ≤ x
    · have hsub : hyperplaneSlice e K x ⊆ hyperplaneSlice e C x := fun y hy ↦ by
        have hpK : (y : E) + x • e ∈ K := (mem_hyperplaneSlice_iff).mp hy
        have hpx : ⟪e, (y : E) + x • e⟫ ∈ Icc (modelLeft e K) 0 := by
          rw [TauCeti.inner_add_smul e hK.norm_eq_one y x]
          exact ⟨hxa', hx_neg.le⟩
        exact hK.halfspace_modelLeft_zero_subset_comparisonCone hd hβ ⟨hpK, hpx⟩
      exact sectionVol_symmDiff_of_subset hsub hCx_comp.measure_lt_top.ne
        hKx_comp.isClosed.measurableSet
    · push Not at hxa'
      have hnot : x ∉ Icc (modelLeft e K) (supportMax e K) := fun hm ↦ (not_le_of_gt hxa') hm.1
      rw [hK.hyperplaneSlice_comparisonCone_eq_empty hd β hnot,
        show hyperplaneSlice e K x ∆ ∅ = hyperplaneSlice e K x by simp [Set.symmDiff_def],
        measureReal_empty, sub_zero, abs_of_nonneg measureReal_nonneg]

/-- Symmetric-difference volume identity:
`volume.real (K ∆ comparisonCone e K β) =
∫ x, |sectionRad e K x ^ (n - 1) - comparisonRad e K β x ^ (n - 1)|`. -/
theorem IsNormalizedBody.volumeReal_symmDiff_comparisonCone {e : E} {K : Set E}
    (hd : 2 ≤ Module.finrank ℝ E) (hK : IsNormalizedBody e K) {β : (ℝ ∙ e)ᗮ}
    (hβ : β ∈ hyperplaneSlice e K (supportMax e K)) :
    volume.real (K ∆ comparisonCone e K β) =
      ∫ x, |sectionRad e K x ^ (Module.finrank ℝ E - 1) -
        comparisonRad e K β x ^ (Module.finrank ℝ E - 1)| := by
  set C := comparisonCone e K β
  have hC_cone := hK.isCone_comparisonCone β
  have hSD_meas : MeasurableSet (K ∆ C) := hK.measurableSet.symmDiff hC_cone.measurableSet
  have hSD_bdd : Bornology.IsBounded (K ∆ C) :=
    (hK.isBounded.union hC_cone.isBounded).subset symmDiff_subset_union
  rw [← integral_sectionVol_eq_of_isBounded hSD_meas hSD_bdd hK.norm_eq_one]
  congr 1; ext x
  rw [hK.sectionVol_symmDiff_comparisonCone hd hβ x,
    ← sectionRad_pow_eq hd K x, ← sectionRad_pow_eq hd C x, comparisonRad_def]

end ContainmentAndSymmDiff

section ErratumWitness

/-- Erratum witness on `symmHalfCube2 = [-1/2, 1/2]^2`: for `β = 0 ∈ K_{1/2}`, `S = (1/2) • e₀Two`,
`P = (-1/4) • e₀Two ∈ K ∩ ([a', 0] × ℝ)`, using `b' = 1` instead of `b = 1/2` in
`Q' = (b' / (b' - x)) • P + (-x / (b' - x)) • S` yields `⟪e₀Two, Q'⟫ = -1 / 10 ≠ 0`, so
`Q' ∉ {p | ⟪e₀Two, p⟫ = 0}`, whereas using `b` gives `Q = (b / (b - x)) • P + (-x / (b - x)) • S`
with `⟪e₀Two, Q⟫ = 0`. -/
theorem erratum_comparison_point_bprime_not_zero_slice :
    let P : EuclideanSpace ℝ (Fin 2) := (-1 / 4 : ℝ) • e₀Two
    let S : EuclideanSpace ℝ (Fin 2) := (supportMax e₀Two symmHalfCube2) • e₀Two
    let x : ℝ := ⟪e₀Two, P⟫
    let b' : ℝ := modelRight e₀Two symmHalfCube2
    let b : ℝ := supportMax e₀Two symmHalfCube2
    let Q' : EuclideanSpace ℝ (Fin 2) := (b' / (b' - x)) • P + (-x / (b' - x)) • S
    let Q : EuclideanSpace ℝ (Fin 2) := (b / (b - x)) • P + (-x / (b - x)) • S
    P ∈ symmHalfCube2 ∧
      x ∈ Icc (modelLeft e₀Two symmHalfCube2) 0 ∧
      (0 : (ℝ ∙ e₀Two)ᗮ) ∈ hyperplaneSlice e₀Two symmHalfCube2 b ∧
      ⟪e₀Two, Q'⟫ = -1 / 10 ∧
      Q' ∉ {p : EuclideanSpace ℝ (Fin 2) | ⟪e₀Two, p⟫ = 0} ∧
      ⟪e₀Two, Q⟫ = 0 := by
  intro P S x b' b Q' Q
  have hx : x = -1 / 4 := by
    dsimp only [x, P]
    rw [inner_smul_right, real_inner_self_eq_norm_sq, norm_e₀Two, one_pow, mul_one]
  have hb : b = 1 / 2 := supportMax_symmHalfCube2
  have hb' : b' = 1 := modelRight_symmHalfCube2
  have ha' : modelLeft e₀Two symmHalfCube2 = 1 - Real.sqrt 2 := modelLeft_symmHalfCube2
  have hsqrt : (1 : ℝ) + 1 / 4 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hQ'_in : ⟪e₀Two, Q'⟫ = -1 / 10 := by
    dsimp only [Q', S, P, b', b]
    rw [inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, norm_e₀Two, one_pow, mul_one, modelRight_symmHalfCube2, hx,
      supportMax_symmHalfCube2]
    norm_num
  have hQ_in : ⟪e₀Two, Q⟫ = 0 := by
    dsimp only [Q, S, P, b]
    rw [inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, norm_e₀Two, one_pow, mul_one, supportMax_symmHalfCube2, hx]
    norm_num
  refine ⟨?_, ?_, ?_, hQ'_in, ?_, hQ_in⟩
  · rw [mem_symmHalfCube2_iff]
    intro i
    fin_cases i <;> simp [P]
    norm_num
  · rw [ha', hx]
    exact ⟨by linarith, by norm_num⟩
  · rw [mem_hyperplaneSlice_iff, Submodule.coe_zero, zero_add, hb, mem_symmHalfCube2_iff]
    intro i
    fin_cases i <;> simp
  · intro h0
    rw [mem_ofPred_eq, hQ'_in] at h0
    norm_num at h0

end ErratumWitness

end Papers.arxiv_2410_12072
