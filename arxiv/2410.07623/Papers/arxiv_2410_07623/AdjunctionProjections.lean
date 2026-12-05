module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anil Kumar Karn, "Projections in an order
   unit space and orthogonality", arXiv:2410.07623v2, https://arxiv.org/abs/2410.07623v2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Papers.arxiv_2410_07623.OrderUnitProjections

/-!
# Order Projections in the Order-Unit Adjunction Space

Formalization of Section 5 of Anil Kumar Karn, *"Projections in an order unit space and
orthogonality"* (`arXiv:2410.07623v2`), describing the order unit sphere, the order unit property,
order projections, and strict convexity in the order-unit adjunction space
$\widetilde{X} = \mathbb{R} \oplus_1 X$.

## Main declarations

- `Papers.arxiv_2410_07623.mem_adjunctionSpace_unitOrderSphere_iff` and
  `Papers.arxiv_2410_07623.lemma_adjunction_sphere`: characterization of the order unit sphere
  $S_{\widetilde{X}}$ of $\widetilde{X} = \mathbb{R} \oplus_1 X$ as
  $\{(\frac{1}{2}, x) : \|x\| = \frac{1}{2}\}$.
- `Papers.arxiv_2410_07623.prop_aoup`: characterization of the order unit property for
  $(\frac{1}{2}, x)$ ($\|x\| = \frac{1}{2}$) in $\widetilde{X}$ via $\widetilde{X}_{(\frac{1}{2},
  x)} = \mathbb{R}(\frac{1}{2}, x)$.
- `Papers.arxiv_2410_07623.remark_adjunction_projection` and
  `Papers.arxiv_2410_07623.remark_adjunction_projection_iff_orderIdeal`: characterizations of
  order projections $(\frac{1}{2}, x)$ in $\widetilde{X}$.
- `Papers.arxiv_2410_07623.prop_strict` and
  `Papers.arxiv_2410_07623.remark_strict_order_projection`: every $(\frac{1}{2}, x)$ with
  $\|x\| = \frac{1}{2}$ has the order unit property (equivalently, is an order projection) in
  $\widetilde{X}$ if and only if $X$ is strictly convex.

## Source correspondence

- `OUP-ortho.tex`:
  - Section 5 (*An illustration*):
    - Lemma 5.1: `mem_adjunctionSpace_unitOrderSphere_iff`,
      `lemma_adjunction_sphere`
    - Proposition 5.2: `prop_aoup`
    - Remark 5.3: `remark_adjunction_projection`,
      `remark_adjunction_projection_iff_orderIdeal`
    - Proposition 5.4: `prop_strict`
    - Remark 5.5: `remark_strict_order_projection`

## Formalization notes

- **Section 5, Proposition 5.4 & Remark 5.5**: Proposition 5.4 writes
  $(x, \frac{1}{2})$ in the statement (and $(\frac{1}{2}, x)$ in the proof) for elements of
  $\widetilde{X} = \mathbb{R} \oplus_1 X$. Remark 5.5 writes "order unit" in place of "order
  projection"; $(\frac{1}{2}, x)$ with $\|x\| = \frac{1}{2}$ is never an order unit of
  $\widetilde{X}$ when $X \ne \{0\}$, and the amended statement characterizes when every
  $(\frac{1}{2}, x)$ with $\|x\| = \frac{1}{2}$ is an order projection.
-/

@[expose] public section

noncomputable section

open PaperLib.OrderUnitSpace
open scoped PaperLib.OrderUnitSpace

namespace Papers.arxiv_2410_07623

/-- Membership characterization
`u ∈ unitOrderSphere (AdjunctionSpace X) AdjunctionSpace.unit ↔ u.fst = 2⁻¹ ∧ ‖u.snd‖ = 2⁻¹`. -/
theorem mem_adjunctionSpace_unitOrderSphere_iff {X : Type*} [NormedAddCommGroup X]
    (u : AdjunctionSpace X) : u ∈ unitOrderSphere (AdjunctionSpace X)
      AdjunctionSpace.unit ↔ u.fst = 2⁻¹ ∧ ‖u.snd‖ = 2⁻¹ := by
  rw [mem_unitOrderSphere_iff, AdjunctionSpace.nonneg_iff, AdjunctionSpace.norm_def,
    AdjunctionSpace.norm_def, AdjunctionSpace.sub_fst, AdjunctionSpace.sub_snd,
    AdjunctionSpace.unit_fst, AdjunctionSpace.unit_snd, zero_sub, norm_neg]
  refine ⟨fun ⟨h_le, h1, h2⟩ ↦ ?_, fun ⟨hfst, hsnd⟩ ↦ by rw [hfst, hsnd]; norm_num⟩
  rw [abs_of_nonneg ((norm_nonneg u.snd).trans h_le)] at h1
  rw [abs_of_nonneg (sub_nonneg.mpr (by linarith [norm_nonneg u.snd] : u.fst ≤ 1))] at h2
  exact ⟨by linarith, by linarith⟩

/-- Description of the order unit sphere `unitOrderSphere (AdjunctionSpace X) AdjunctionSpace.unit`
as `{u | u.fst = 2⁻¹ ∧ ‖u.snd‖ = 2⁻¹}`. -/
theorem lemma_adjunction_sphere {X : Type*} [NormedAddCommGroup X] :
    unitOrderSphere (AdjunctionSpace X) AdjunctionSpace.unit =
      {u : AdjunctionSpace X | u.fst = 2⁻¹ ∧ ‖u.snd‖ = 2⁻¹} :=
  Set.ext mem_adjunctionSpace_unitOrderSphere_iff

/-- In `AdjunctionSpace X`, an element `⟨2⁻¹, x⟩` with `‖x‖ = 2⁻¹` has the order unit property if
and only if its principal order ideal equals `Submodule.span ℝ {⟨2⁻¹, x⟩}`. -/
theorem prop_aoup {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : X} (hx : ‖x‖ = 2⁻¹) :
    HasOrderUnitProperty (AdjunctionSpace X) ⟨2⁻¹, x⟩ ↔
      orderIdeal (AdjunctionSpace X) ((AdjunctionSpace.nonneg_iff (u := ⟨2⁻¹, x⟩)).mpr hx.le) =
        Submodule.span ℝ {⟨2⁻¹, x⟩} := by
  let u : AdjunctionSpace X := ⟨2⁻¹, x⟩
  have hu0 : 0 ≤ u := (AdjunctionSpace.nonneg_iff (u := u)).mpr hx.le
  have hu_sphere : u ∈ unitOrderSphere (AdjunctionSpace X) AdjunctionSpace.unit :=
    (mem_adjunctionSpace_unitOrderSphere_iff u).mpr ⟨rfl, hx⟩
  have hu_norm : ‖u‖ = 1 := ((mem_unitOrderSphere_iff).mp hu_sphere).2.1
  refine ⟨fun hu_oup ↦ le_antisymm ?_ (Submodule.span_le.mpr
      (Set.singleton_subset_iff.mpr (self_mem_orderIdeal hu0))), fun hid ↦ ?_⟩
  · intro w hw
    by_cases hw0 : w = 0
    · rw [hw0]
      exact (Submodule.span ℝ {u}).zero_mem
    · have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      set w₀ : AdjunctionSpace X := ‖w‖⁻¹ • w
      have hw₀_norm : ‖w₀‖ = 1 := norm_smul_inv_norm hw0
      obtain ⟨hlo, hhi⟩ := (mem_orderIdeal_iff_norm_le hu_oup).mp hw
      have hw₀_mem : w₀ ∈ Set.Icc (-u) u :=
        ⟨(by rw [smul_neg, smul_smul, inv_mul_cancel₀ hnw.ne', one_smul] :
              -u = ‖w‖⁻¹ • (-(‖w‖ • u))).trans_le
            (smul_le_smul_of_nonneg_left hlo (inv_pos.mpr hnw).le),
          (smul_le_smul_of_nonneg_left hhi (inv_pos.mpr hnw).le).trans_eq
            (by rw [smul_smul, inv_mul_cancel₀ hnw.ne', one_smul])⟩
      have hu_pos : u ∈ unitPos (AdjunctionSpace X) := unitOrderSphere_subset_unitPos hu_sphere
      have hu_ne0 : u ≠ 0 := fun h0 ↦ by simp [h0] at hu_norm
      have hu_ne1 : u ≠ AdjunctionSpace.unit :=
        fun h1 ↦ zero_ne_one (α := ℝ)
          (by simpa [h1] using ((mem_unitOrderSphere_iff).mp hu_sphere).2.2)
      have horth : (AdjunctionSpace.unit - u) ⊥∞ w₀ :=
        ((thm_oup hu0 ((mem_unitPos_iff_le (e := AdjunctionSpace.unit)).mp hu_pos).2
          hu_ne0 hu_ne1).mp hu_oup).2 w₀ hw₀_mem
      have heu_norm : ‖AdjunctionSpace.unit - u‖ = 1 :=
        ((mem_unitOrderSphere_iff).mp hu_sphere).2.2
      have hadd1 : ‖(AdjunctionSpace.unit - u) + w₀‖ = 1 := by
        rw [horth.norm_add_eq_max, heu_norm, hw₀_norm, max_self]
      have hsub1 : ‖(AdjunctionSpace.unit - u) - w₀‖ = 1 := by
        rw [horth.norm_sub_eq_max, heu_norm, hw₀_norm, max_self]
      set α : ℝ := w₀.fst
      set z : X := w₀.snd
      have hle1 : ‖z + x‖ ≤ α + 2⁻¹ := by
        simpa [AdjunctionSpace.le_def, u, α, z, sub_eq_add_neg] using hw₀_mem.1
      have hle2 : ‖x - z‖ ≤ 2⁻¹ - α := by
        simpa [AdjunctionSpace.le_def, u, α, z] using hw₀_mem.2
      have hα_abs : |α| ≤ 2⁻¹ := abs_le.mpr
        ⟨by linarith [norm_nonneg (z + x)], by linarith [norm_nonneg (x - z)]⟩
      have hadd_eq : (2⁻¹ + α) + ‖x - z‖ = 1 := by
        have h1 : ‖(AdjunctionSpace.unit - u) + w₀‖ = |2⁻¹ + α| + ‖x - z‖ := by
          rw [AdjunctionSpace.norm_def]
          simp only [AdjunctionSpace.add_fst, AdjunctionSpace.add_snd, AdjunctionSpace.sub_fst,
            AdjunctionSpace.sub_snd, AdjunctionSpace.unit_fst, AdjunctionSpace.unit_snd, u, α, z]
          rw [show (1 : ℝ) - 2⁻¹ + α = 2⁻¹ + α from by norm_num,
            show (0 : X) - x + z = -(x - z) from by module, norm_neg]
        rw [hadd1, abs_of_nonneg (by linarith [abs_le.mp hα_abs])] at h1
        exact h1.symm
      have hsub_eq : (2⁻¹ - α) + ‖x + z‖ = 1 := by
        have h1 : ‖(AdjunctionSpace.unit - u) - w₀‖ = |2⁻¹ - α| + ‖x + z‖ := by
          rw [AdjunctionSpace.norm_def]
          simp only [AdjunctionSpace.sub_fst, AdjunctionSpace.sub_snd,
            AdjunctionSpace.unit_fst, AdjunctionSpace.unit_snd, u, α, z]
          rw [show (1 : ℝ) - 2⁻¹ - α = 2⁻¹ - α from by norm_num,
            show (0 : X) - x - z = -(x + z) from by module, norm_neg]
        rw [hsub1, abs_of_nonneg (by linarith [abs_le.mp hα_abs])] at h1
        exact h1.symm
      have h2z : 2 * ‖z‖ ≤ 1 := by
        calc 2 * ‖z‖ = ‖(2 : ℝ) • z‖ := by rw [norm_smul, Real.norm_of_nonneg zero_le_two]
          _ = ‖(x + z) - (x - z)‖ := by congr 1; rw [two_smul]; abel
          _ ≤ ‖x + z‖ + ‖x - z‖ := norm_sub_le _ _
          _ = 1 := by linarith
      have hw₀_eq : |α| + ‖z‖ = 1 := by
        simpa [AdjunctionSpace.norm_def, α, z] using hw₀_norm
      have hα_ge : 2⁻¹ ≤ |α| := by linarith
      have hα_cases : α = 2⁻¹ ∨ α = -2⁻¹ :=
        (abs_eq (by norm_num : (0 : ℝ) ≤ 2⁻¹)).mp (le_antisymm hα_abs hα_ge)
      have hw₀_span : w₀ ∈ Submodule.span ℝ {u} := by
        rcases hα_cases with hα | hα
        · have hxz0 : x - z = 0 := norm_eq_zero.mp (by linarith)
          have hw₀_u : w₀ = u := AdjunctionSpace.ext hα (sub_eq_zero.mp hxz0).symm
          rw [hw₀_u]
          exact Submodule.subset_span (Set.mem_singleton u)
        · have hxz0 : x + z = 0 := norm_eq_zero.mp (by linarith)
          have hw₀_u : w₀ = -u :=
            AdjunctionSpace.ext hα (eq_neg_of_add_eq_zero_right hxz0)
          rw [hw₀_u]
          exact (Submodule.span ℝ {u}).neg_mem (Submodule.subset_span (Set.mem_singleton u))
      simpa only [w₀, smul_smul, mul_inv_cancel₀ hnw.ne', one_smul] using
        (Submodule.span ℝ {u}).smul_mem ‖w‖ hw₀_span
  · refine (hasOrderUnitProperty_iff_mem_Icc (AdjunctionSpace X) u).mpr ⟨hu0, fun w hw ↦ ?_⟩
    have hw_ideal : w ∈ orderIdeal (AdjunctionSpace X) hu0 :=
      ⟨1, zero_lt_one, by simpa only [one_smul] using hw.1, by simpa only [one_smul] using hw.2⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hid ▸ hw_ideal)
    have hnorm_cu : ‖c • u‖ = |c| := by
      rw [norm_smul, Real.norm_eq_abs, hu_norm, mul_one]
    rw [hnorm_cu]
    exact ⟨(neg_smul |c| u).symm.trans_le
        (smul_le_smul_of_nonneg_right (neg_abs_le c) hu0),
      smul_le_smul_of_nonneg_right (le_abs_self c) hu0⟩

/-- Characterization of order projections `⟨2⁻¹, x⟩` in `AdjunctionSpace X` via the order unit
property for both `⟨2⁻¹, x⟩` and `⟨2⁻¹, -x⟩`. -/
theorem remark_adjunction_projection {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (x : X) :
    IsOrderProjection (AdjunctionSpace X) AdjunctionSpace.unit ⟨2⁻¹, x⟩ ↔
      HasOrderUnitProperty (AdjunctionSpace X) ⟨2⁻¹, x⟩ ∧
        HasOrderUnitProperty (AdjunctionSpace X) ⟨2⁻¹, -x⟩ := by
  have hsub : AdjunctionSpace.unit - (⟨2⁻¹, x⟩ : AdjunctionSpace X) = ⟨2⁻¹, -x⟩ := by
    ext
    · simp; norm_num
    · simp
  rw [isOrderProjection_def, hsub]

/-- Ideal-span characterization of order projections `⟨2⁻¹, x⟩` with `‖x‖ = 2⁻¹` in
`AdjunctionSpace X`. -/
theorem remark_adjunction_projection_iff_orderIdeal {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {x : X} (hx : ‖x‖ = 2⁻¹) :
    IsOrderProjection (AdjunctionSpace X) AdjunctionSpace.unit ⟨2⁻¹, x⟩ ↔
      orderIdeal (AdjunctionSpace X) ((AdjunctionSpace.nonneg_iff (u := ⟨2⁻¹, x⟩)).mpr hx.le) =
        Submodule.span ℝ {⟨2⁻¹, x⟩} ∧
      orderIdeal (AdjunctionSpace X)
        ((AdjunctionSpace.nonneg_iff (u := ⟨2⁻¹, -x⟩)).mpr ((norm_neg x).trans hx).le) =
        Submodule.span ℝ {⟨2⁻¹, -x⟩} := by
  rw [remark_adjunction_projection, prop_aoup hx, prop_aoup ((norm_neg x).trans hx)]

/-- Every `⟨2⁻¹, x⟩` with `‖x‖ = 2⁻¹` has the order unit property in `AdjunctionSpace X` if and
only if `X` is a strictly convex normed space. -/
theorem prop_strict {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    (∀ x : X, ‖x‖ = 2⁻¹ → HasOrderUnitProperty (AdjunctionSpace X) ⟨2⁻¹, x⟩) ↔
      StrictConvexSpace ℝ X := by
  refine ⟨fun houp ↦ StrictConvexSpace.of_norm_add_ne_two fun y z hy hz hne hyz ↦ ?_,
    fun hstrict x hx ↦ ?_⟩
  · set x : X := (4⁻¹ : ℝ) • (y + z)
    have hx : ‖x‖ = 2⁻¹ := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), hyz]
      norm_num
    set u : AdjunctionSpace X := ⟨2⁻¹, x⟩
    set w : AdjunctionSpace X := ⟨4⁻¹, (4⁻¹ : ℝ) • z⟩
    have hw0 : 0 ≤ w := by
      rw [AdjunctionSpace.nonneg_iff]
      simp only [w, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4⁻¹), hz, mul_one,
        le_refl]
    have hwu : w ≤ u := by
      rw [AdjunctionSpace.le_def]
      simp only [u, w]
      rw [show x - (4⁻¹ : ℝ) • z = (4⁻¹ : ℝ) • y from by dsimp only [x]; module,
        norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4⁻¹), hy, mul_one]
      norm_num
    have hwnorm : ‖w‖ = 2⁻¹ := by
      rw [AdjunctionSpace.norm_def]
      simp only [w, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4⁻¹), hz, mul_one]
      norm_num
    have hu_nonneg : 0 ≤ u := (AdjunctionSpace.nonneg_iff (u := u)).mpr hx.le
    have hle_half : w ≤ ‖w‖ • u :=
      ((houp x hx).2 w 1 (by simpa only [one_smul] using (neg_nonpos.mpr hu_nonneg).trans hw0)
        (by simpa only [one_smul] using hwu)).2
    rw [hwnorm, AdjunctionSpace.le_def] at hle_half
    simp only [AdjunctionSpace.smul_fst, AdjunctionSpace.smul_snd, u, w] at hle_half
    have hnorm0 : ‖(2⁻¹ : ℝ) • x - (4⁻¹ : ℝ) • z‖ = 0 :=
      le_antisymm (by linarith) (norm_nonneg _)
    have hxz : (2⁻¹ : ℝ) • x = (4⁻¹ : ℝ) • z := sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
    have hyz_eq : y = z := by
      have h1 : (2 : ℝ) • x = z := by
        have h := congrArg (fun v : X ↦ (4 : ℝ) • v) hxz
        simp only [smul_smul] at h
        norm_num at h
        exact h
      have h2 : y + z = (2 : ℝ) • z := by
        have h := congrArg (fun v : X ↦ (2 : ℝ) • v) h1
        dsimp only [x] at h
        simp only [smul_smul] at h
        norm_num at h
        exact h
      calc y = (y + z) - z := (add_sub_cancel_right y z).symm
        _ = (2 : ℝ) • z - z := by rw [h2]
        _ = z := by module
    exact hne hyz_eq
  · let u : AdjunctionSpace X := ⟨2⁻¹, x⟩
    have hu0 : 0 ≤ u := (AdjunctionSpace.nonneg_iff (u := u)).mpr hx.le
    refine (hasOrderUnitProperty_iff_mem_Icc (AdjunctionSpace X) u).mpr ⟨hu0, fun w hw ↦ ?_⟩
    set α : ℝ := w.fst
    set z : X := w.snd
    have hle1 : ‖x + z‖ ≤ 2⁻¹ + α := by
      simpa [AdjunctionSpace.le_def, u, α, z, sub_eq_add_neg, add_comm] using hw.1
    have hle2 : ‖x - z‖ ≤ 2⁻¹ - α := by
      simpa [AdjunctionSpace.le_def, u, α, z] using hw.2
    have h1 : (1 : ℝ) ≤ ‖x + z‖ + ‖x - z‖ := by
      calc (1 : ℝ) = 2 * ‖x‖ := by rw [hx]; norm_num
        _ = ‖(2 : ℝ) • x‖ := by rw [norm_smul, Real.norm_of_nonneg zero_le_two]
        _ = ‖(x + z) + (x - z)‖ := by congr 1; rw [two_smul]; abel
        _ ≤ ‖x + z‖ + ‖x - z‖ := norm_add_le _ _
    have hadd_eq : ‖x + z‖ = 2⁻¹ + α := by linarith
    have hsub_eq : ‖x - z‖ = 2⁻¹ - α := by linarith
    have hsr : SameRay ℝ (x + z) (x - z) := sameRay_iff_norm_add.mpr (by
      rw [show (x + z) + (x - z) = (2 : ℝ) • x from by rw [two_smul]; abel, norm_smul,
        Real.norm_of_nonneg zero_le_two, hx, hadd_eq, hsub_eq]
      norm_num)
    have hw_span : ∃ c : ℝ, w = c • u := by
      rcases hsr with h0 | h0 | ⟨r₁, r₂, hr₁, hr₂, hr⟩
      · refine ⟨-1, AdjunctionSpace.ext ?_ ?_⟩
        · have hα : α = -2⁻¹ := by linarith [show ‖x + z‖ = 0 from by rw [h0, norm_zero]]
          simp [u, α, hα]
        · have hz : z = -x := eq_neg_of_add_eq_zero_right h0
          simp [u, z, hz]
      · refine ⟨1, AdjunctionSpace.ext ?_ ?_⟩
        · have hα : α = 2⁻¹ := by linarith [show ‖x - z‖ = 0 from by rw [h0, norm_zero]]
          simp [u, α, hα]
        · have hz : z = x := (sub_eq_zero.mp h0).symm
          simp [u, z, hz]
      · have hr_pos : 0 < r₁ + r₂ := add_pos hr₁ hr₂
        have hnorm_eq : r₁ * (2⁻¹ + α) = r₂ * (2⁻¹ - α) := by
          have h := congrArg norm hr
          rwa [norm_smul, norm_smul, Real.norm_of_nonneg hr₁.le, Real.norm_of_nonneg hr₂.le,
            hadd_eq, hsub_eq] at h
        refine ⟨(r₂ - r₁) / (r₁ + r₂), AdjunctionSpace.ext ?_ ?_⟩
        · change α = ((r₂ - r₁) / (r₁ + r₂)) * 2⁻¹
          field_simp
          linarith
        · change z = ((r₂ - r₁) / (r₁ + r₂)) • x
          have hzx : (r₁ + r₂) • z = (r₂ - r₁) • x := by
            calc (r₁ + r₂) • z = r₁ • (x + z) - r₂ • (x - z) + (r₂ - r₁) • x := by module
              _ = 0 + (r₂ - r₁) • x := by rw [hr, sub_self]
              _ = (r₂ - r₁) • x := zero_add _
          calc z = (r₁ + r₂)⁻¹ • ((r₁ + r₂) • z) := by
                rw [smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul]
            _ = (r₁ + r₂)⁻¹ • ((r₂ - r₁) • x) := by rw [hzx]
            _ = ((r₂ - r₁) / (r₁ + r₂)) • x := by rw [smul_smul, div_eq_inv_mul]
    obtain ⟨c, rfl⟩ := hw_span
    have hu_norm : ‖u‖ = 1 := by
      rw [AdjunctionSpace.norm_def]
      simp only [u]
      rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹), hx]
      norm_num
    rw [norm_smul, Real.norm_eq_abs, hu_norm, mul_one]
    exact ⟨(neg_smul |c| u).symm.trans_le
        (smul_le_smul_of_nonneg_right (neg_abs_le c) hu0),
      smul_le_smul_of_nonneg_right (le_abs_self c) hu0⟩

/-- Every `⟨2⁻¹, x⟩` with `‖x‖ = 2⁻¹` is an order projection in `AdjunctionSpace X` if and only
if `X` is a strictly convex normed space. -/
theorem remark_strict_order_projection {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    (∀ x : X, ‖x‖ = 2⁻¹ →
      IsOrderProjection (AdjunctionSpace X) AdjunctionSpace.unit ⟨2⁻¹, x⟩) ↔
      StrictConvexSpace ℝ X := by
  rw [← prop_strict]
  refine ⟨fun h x hx ↦ (remark_adjunction_projection x).mp (h x hx) |>.1, fun h x hx ↦ ?_⟩
  exact (remark_adjunction_projection x).mpr ⟨h x hx, h (-x) ((norm_neg x).trans hx)⟩

end Papers.arxiv_2410_07623
