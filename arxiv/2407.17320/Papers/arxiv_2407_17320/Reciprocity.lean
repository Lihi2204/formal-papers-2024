module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rolf Schneider, "The copolarity of
   pseudo-cones", arXiv:2407.17320 (arXiv:2407.17320v1), https://arxiv.org/abs/2407.17320.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.PseudoCone.Radial

/-!
# Support–Radial Reciprocity and Extended Support Function of Pseudo-Cones

Formalizes Section 1 and the basic extended-real support function setup from Section 2 of Rolf
Schneider, *"The copolarity of pseudo-cones"* (`arXiv:2407.17320v1`), together with the shared
smooth planar benchmark `hyperbolaPseudoConeFinTwo`.

## Main declarations

- `salient_and_interior_nonempty_polarCone`, `pseudoSupportFun_copolar_neg`,
  `pseudoSupportFun_copolar_eq_neg_one_div_pseudoRadialFun`,
  `pseudoRadialFun_eq_neg_one_div_pseudoSupportFun_copolar`.
- `erealPseudoSupportFun`, `erealPseudoSupportFun_def`, `le_erealPseudoSupportFun`,
  `erealPseudoSupportFun_le_iff`, `erealPseudoSupportFun_smul_pos`,
  `lowerSemicontinuous_erealPseudoSupportFun`, `convex_epigraph_erealPseudoSupportFun`,
  `mem_copolar_iff_erealPseudoSupportFun_le`, `erealPseudoSupportFun_eq_coe_of_mem_polarCone`,
  `erealPseudoSupportFun_nonpos_of_mem_polarCone`,
  `erealPseudoSupportFun_eq_top_of_notMem_polarCone`,
  `erealPseudoSupportFun_neg_of_mem_interior_polarCone`.
- `mem_interior_nonnegQuadrantFinTwo`, `mem_polarCone_nonnegQuadrantFinTwo`,
  `mem_interior_polarCone_nonnegQuadrantFinTwo`, `hyperbolaPseudoConeFinTwo`,
  `hyperbolaPseudoConeFinTwo_def`, `mem_hyperbolaPseudoConeFinTwo`,
  `hyperbolaPseudoConeFinTwo_subset_interior`, `isCPseudoCone_hyperbolaPseudoConeFinTwo`,
  `pseudoRadialFun_hyperbolaPseudoConeFinTwo`, `pseudoSupportFun_hyperbolaPseudoConeFinTwo`,
  `mem_copolar_hyperbolaPseudoConeFinTwo`, `pseudoSupportFun_copolar_hyperbolaPseudoConeFinTwo`.

## Source correspondence

Source preprint: `arXiv:2407.17320v1` (`main.tex`).
- `\label{sec1}`, `\label{1.1}` (lines 137–158): `salient_and_interior_nonempty_polarCone`,
  `pseudoSupportFun_copolar_neg`, `pseudoRadialFun_eq_neg_one_div_pseudoSupportFun_copolar`,
  `pseudoSupportFun_copolar_eq_neg_one_div_pseudoRadialFun`.
- `\label{sec2}` (lines 162–170): `erealPseudoSupportFun`,
  `mem_copolar_iff_erealPseudoSupportFun_le`.

## Formalization Notes

None in Section 1 or in lines 162–170 of Section 2 (see `SupportDuality.lean` and
`README.md#formalization-notes`
for the remaining sections).
-/

public section

namespace Papers.arxiv_2407_17320

open Convex Filter Metric Set Topology
open scoped Pointwise RealInnerProductSpace

/-! ### Extended-real supremum and infimum helpers -/

/-- Extended-real `iSup` of reals equals `c` when `c` is the least upper bound. -/
lemma iSup_coe_eq_coe {ι : Sort*} [Nonempty ι] {f : ι → ℝ} {c : ℝ}
    (hub : ∀ i, f i ≤ c) (hlb : ∀ b : ℝ, (∀ i, f i ≤ b) → c ≤ b) :
    (⨆ i, (f i : EReal)) = (c : EReal) := by
  have hle : (⨆ i, (f i : EReal)) ≤ (c : EReal) :=
    iSup_le fun i ↦ EReal.coe_le_coe_iff.mpr (hub i)
  refine le_antisymm hle ?_
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hbot : (⨆ i, (f i : EReal)) ≠ ⊥ := fun h ↦
    EReal.coe_ne_bot (f i₀) (le_bot_iff.mp (h ▸ le_iSup (fun i ↦ (f i : EReal)) i₀))
  have htop : (⨆ i, (f i : EReal)) ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top c) hle
  rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff]
  exact hlb _ fun i ↦ EReal.coe_le_coe_iff.mp
    ((EReal.coe_toReal htop hbot).symm ▸ le_iSup (fun j ↦ (f j : EReal)) i)

/-- Extended-real `iSup` of unbounded-above reals equals `⊤`. -/
lemma iSup_coe_eq_top {ι : Sort*} {f : ι → ℝ} (h : ∀ M : ℝ, ∃ i, M < f i) :
    (⨆ i, (f i : EReal)) = ⊤ := by
  by_contra hne
  obtain ⟨i₀, _⟩ := h 0
  have hbot : (⨆ i, (f i : EReal)) ≠ ⊥ := fun hb ↦
    EReal.coe_ne_bot (f i₀) (le_bot_iff.mp (hb ▸ le_iSup (fun i ↦ (f i : EReal)) i₀))
  obtain ⟨i₁, hi₁⟩ := h (⨆ i, (f i : EReal)).toReal
  exact hi₁.not_ge (EReal.coe_le_coe_iff.mp
    ((EReal.coe_toReal hne hbot).symm ▸ le_iSup (fun i ↦ (f i : EReal)) i₁))

/-- Extended-real `iInf` of reals equals `c` when `c` is the greatest lower bound. -/
lemma iInf_coe_eq_coe {ι : Sort*} [Nonempty ι] {f : ι → ℝ} {c : ℝ}
    (hlb : ∀ i, c ≤ f i) (hub : ∀ b : ℝ, (∀ i, b ≤ f i) → b ≤ c) :
    (⨅ i, (f i : EReal)) = (c : EReal) := by
  have hge : (c : EReal) ≤ ⨅ i, (f i : EReal) :=
    le_iInf fun i ↦ EReal.coe_le_coe_iff.mpr (hlb i)
  refine le_antisymm ?_ hge
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have htop : (⨅ i, (f i : EReal)) ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top (f i₀)) (iInf_le (fun i ↦ (f i : EReal)) i₀)
  have hbot : (⨅ i, (f i : EReal)) ≠ ⊥ := fun h ↦ EReal.coe_ne_bot c (le_bot_iff.mp (h ▸ hge))
  rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff]
  exact hub _ fun i ↦ EReal.coe_le_coe_iff.mp
    ((EReal.coe_toReal htop hbot).symm ▸ iInf_le (fun j ↦ (f j : EReal)) i)

/-- Positive scalar invariance of `interior (C : Set F)` for a proper cone `C`. -/
lemma smul_mem_interior_properCone {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {C : ProperCone ℝ F} {x : F} {c : ℝ} (hc : 0 < c) (hx : x ∈ interior (C : Set F)) :
    c • x ∈ interior (C : Set F) :=
  interior_maximal (by rintro _ ⟨z, hz, rfl⟩; exact C.smul_mem (interior_subset hz) hc.le)
    ((Homeomorph.smulOfNeZero c hc.ne').isOpenMap _ isOpen_interior) ⟨x, hx, rfl⟩

/-- Translating `interior (C : Set F)` by an element of `C` remains inside `interior (C : Set F)`.
-/
lemma add_mem_interior_properCone {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {C : ProperCone ℝ F} {x y : F} (hx : x ∈ C) (hy : y ∈ interior (C : Set F)) :
    x + y ∈ interior (C : Set F) :=
  interior_maximal (by rintro _ ⟨z, hz, rfl⟩; exact C.add_mem hx (interior_subset hz))
    (isOpen_interior.vadd x) ⟨y, hy, rfl⟩

/-- The support function of any subset `K` vanishes at `0`. -/
lemma pseudoSupportFun_zero {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (K : Set F) : pseudoSupportFun K 0 = 0 := by
  rw [pseudoSupportFun_def]
  rcases K.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · simp
  · rw [show (fun y ↦ ⟪(0 : F), y⟫) '' K = {0} by
      ext r
      exact ⟨by rintro ⟨_, -, rfl⟩; simp, fun hr ↦ ⟨y₀, hy₀, by simpa using hr.symm⟩⟩,
      csSup_singleton]

private lemma inner_fin_two (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

/-! ### Section 1: Dual-cone symmetry and support–radial reciprocity -/

section SupportRadialReciprocity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- If `C` is salient and has nonempty interior, then `polarCone C` is likewise salient and has
nonempty interior. -/
theorem salient_and_interior_nonempty_polarCone {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) :
    ((polarCone C : PointedCone ℝ E) : ConvexCone ℝ E).Salient ∧
      (interior (polarCone C : Set E)).Nonempty :=
  ⟨salient_polarCone_of_interior_nonempty hint, interior_polarCone_nonempty_of_salient hsal⟩

/-- For salient `C`, a $C$-pseudo-cone `K`, and `x ∈ interior C`, `pseudoSupportFun (copolar K) x`
is strictly negative. -/
theorem pseudoSupportFun_copolar_neg {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient) {K : Set E}
    (hK : IsCPseudoCone C K) {x : E} (hx : x ∈ interior (C : Set E)) :
    pseudoSupportFun (copolar K) x < 0 := by
  have hx_int : x ∈ interior (polarCone (polarCone C) : Set E) := by rwa [polarCone_polarCone]
  have hpos := absPseudoSupportFun_pos (isCPseudoCone_copolar hsal hK) hx_int
  rwa [absPseudoSupportFun_def, neg_pos] at hpos

/-- For salient `C`, a $C$-pseudo-cone `K`, and `x ∈ interior C`,
`pseudoSupportFun (copolar K) x = -1 / pseudoRadialFun K x`. -/
theorem pseudoSupportFun_copolar_eq_neg_one_div_pseudoRadialFun {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient) {K : Set E}
    (hK : IsCPseudoCone C K) {x : E} (hx : x ∈ interior (C : Set E)) :
    pseudoSupportFun (copolar K) x = -1 / pseudoRadialFun K x := by
  have hKstar : IsCPseudoCone (polarCone C) (copolar K) := isCPseudoCone_copolar hsal hK
  have hxP : x ∈ polarCone (polarCone C) := by
    rw [polarCone_polarCone]; exact interior_subset hx
  obtain ⟨hr_pos, hy₀_mem, hy₀_fr⟩ :=
    exists_smul_eq_pseudoRadialFun hK.isPseudoCone (interior_cone_subset_radialConeDomain hK hx)
  refine le_antisymm ?_ ?_
  · rw [pseudoSupportFun_le_iff hKstar.nonempty hKstar.subset hxP]
    intro u hu
    have hle : ⟪u, pseudoRadialFun K x • x⟫ ≤ -1 := mem_copolar.mp hu _ hy₀_mem
    rw [real_inner_smul_right, real_inner_comm] at hle
    exact (le_div_iff₀' hr_pos).mpr hle
  · obtain ⟨u₀, hu₀⟩ :=
      exists_isPseudoOuterNormal hK.convex hK.isClosed (hK.interior_nonempty ⟨x, hx⟩) hy₀_fr
    have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by have h1 := hu₀.norm_eq_one; simp [h0] at h1
    have hx_int : x ∈ interior (polarCone (polarCone C) : Set E) := by rwa [polarCone_polarCone]
    have hxu₀_neg : ⟪x, u₀⟫ < 0 :=
      (interior_polarCone_iff (polarCone C) x).mp hx_int u₀ (hu₀.mem_polarCone hK) hu₀_ne
    set y₀ : E := pseudoRadialFun K x • x
    have hy₀u₀_neg : ⟪y₀, u₀⟫ < 0 := by
      dsimp [y₀]; rw [real_inner_smul_left]; exact mul_neg_of_pos_of_neg hr_pos hxu₀_neg
    have hs_pos : 0 < -⟪y₀, u₀⟫ := neg_pos.mpr hy₀u₀_neg
    have hv₀_mem : (-⟪y₀, u₀⟫)⁻¹ • u₀ ∈ copolar K := mem_copolar.mpr fun z hz ↦ by
      rw [real_inner_smul_left, real_inner_comm z u₀]
      exact (mul_le_mul_of_nonneg_left (hu₀.inner_le hz) (inv_nonneg.mpr hs_pos.le)).trans_eq
        (by field_simp [hs_pos.ne', hy₀u₀_neg.ne])
    have hv₀_eq : ⟪x, (-⟪y₀, u₀⟫)⁻¹ • u₀⟫ = -1 / pseudoRadialFun K x := by
      dsimp [y₀]; rw [real_inner_smul_right, real_inner_smul_left]
      field_simp [hr_pos.ne', hxu₀_neg.ne]
    exact hv₀_eq ▸ inner_le_pseudoSupportFun hKstar.subset hxP hv₀_mem

/-- **Support–radial reciprocity for pseudo-cones**: for salient `C`, a $C$-pseudo-cone `K`, and
`x ∈ interior C`, $\varrho_K(x) = -1 / h_{K^*}(x)$. -/
theorem pseudoRadialFun_eq_neg_one_div_pseudoSupportFun_copolar {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient) {K : Set E}
    (hK : IsCPseudoCone C K) {x : E} (hx : x ∈ interior (C : Set E)) :
    pseudoRadialFun K x = -1 / pseudoSupportFun (copolar K) x := by
  have hr_pos := (exists_smul_eq_pseudoRadialFun hK.isPseudoCone
    (interior_cone_subset_radialConeDomain hK hx)).1
  have hneg := pseudoSupportFun_copolar_neg hsal hK hx
  rw [pseudoSupportFun_copolar_eq_neg_one_div_pseudoRadialFun hsal hK hx]
  field_simp [hr_pos.ne', hneg.ne]

end SupportRadialReciprocity

/-! ### Section 2: Extended-real support function of a pseudo-cone -/

section ExtendedSupportFunction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **extended-real support function** $h_K(u) = \sup_{x \in K} \langle u, x \rangle \in
\overline{\mathbb{R}}$ of `K ⊆ E`. -/
@[expose] noncomputable def erealPseudoSupportFun (K : Set E) (u : E) : EReal :=
  ⨆ x ∈ K, (⟪u, x⟫ : EReal)

/-- Definitional unfolding of `erealPseudoSupportFun`. -/
theorem erealPseudoSupportFun_def (K : Set E) (u : E) :
    erealPseudoSupportFun K u = ⨆ x ∈ K, (⟪u, x⟫ : EReal) := rfl

/-- Pointwise lower bound `(⟪u, x⟫ : EReal) ≤ erealPseudoSupportFun K u` for `x ∈ K`. -/
theorem le_erealPseudoSupportFun {K : Set E} {u x : E} (hx : x ∈ K) :
    (⟪u, x⟫ : EReal) ≤ erealPseudoSupportFun K u := by
  rw [erealPseudoSupportFun_def]; exact le_biSup (fun y ↦ (⟪u, y⟫ : EReal)) hx

/-- Characterization of upper bounds on `erealPseudoSupportFun K u`. -/
@[simp, grind =] theorem erealPseudoSupportFun_le_iff {K : Set E} {u : E} {a : EReal} :
    erealPseudoSupportFun K u ≤ a ↔ ∀ x ∈ K, (⟪u, x⟫ : EReal) ≤ a := by
  rw [erealPseudoSupportFun_def, iSup₂_le_iff]

/-- Positive $1$-homogeneity of `erealPseudoSupportFun`: for `0 < c`,
`erealPseudoSupportFun K (c • u) = (c : EReal) * erealPseudoSupportFun K u`. -/
theorem erealPseudoSupportFun_smul_pos (K : Set E) {c : ℝ} (hc : 0 < c) (u : E) :
    erealPseudoSupportFun K (c • u) = (c : EReal) * erealPseudoSupportFun K u := by
  have hle : ∀ {d : ℝ}, 0 < d → ∀ v : E,
      erealPseudoSupportFun K (d • v) ≤ (d : EReal) * erealPseudoSupportFun K v := fun hd v ↦
    erealPseudoSupportFun_le_iff.mpr fun x hx ↦ by
      rw [real_inner_smul_left, EReal.coe_mul]
      exact mul_le_mul_of_nonneg_left (le_erealPseudoSupportFun hx) (EReal.coe_nonneg.mpr hd.le)
  refine le_antisymm (hle hc u) ?_
  have hinv :
      erealPseudoSupportFun K u ≤ ((c⁻¹ : ℝ) : EReal) * erealPseudoSupportFun K (c • u) := by
    have h0 := hle (inv_pos.mpr hc) (c • u); rwa [inv_smul_smul₀ hc.ne'] at h0
  refine (mul_le_mul_of_nonneg_left hinv (EReal.coe_nonneg.mpr hc.le)).trans ?_
  generalize erealPseudoSupportFun K (c • u) = z
  induction z with
  | bot => rw [EReal.coe_mul_bot_of_pos (inv_pos.mpr hc), EReal.coe_mul_bot_of_pos hc]
  | coe r => rw [← EReal.coe_mul, ← EReal.coe_mul, mul_inv_cancel_left₀ hc.ne']
  | top => rw [EReal.coe_mul_top_of_pos (inv_pos.mpr hc), EReal.coe_mul_top_of_pos hc]

/-- The extended-real support function `erealPseudoSupportFun K` is lower semicontinuous. -/
theorem lowerSemicontinuous_erealPseudoSupportFun (K : Set E) :
    LowerSemicontinuous (erealPseudoSupportFun K) :=
  lowerSemicontinuous_biSup fun _ _ ↦
    (continuous_coe_real_ereal.comp (continuous_id.inner continuous_const)).lowerSemicontinuous

/-- The real epigraph `{(u, r) | erealPseudoSupportFun K u ≤ r}` is convex. -/
theorem convex_epigraph_erealPseudoSupportFun (K : Set E) :
    Convex ℝ {p : E × ℝ | erealPseudoSupportFun K p.1 ≤ (p.2 : EReal)} := by
  intro p hp q hq a b ha hb _
  simp only [Set.mem_ofPred_eq, erealPseudoSupportFun_le_iff, EReal.coe_le_coe_iff] at hp hq ⊢
  intro x hx; change ⟪a • p.1 + b • q.1, x⟫ ≤ a * p.2 + b * q.2
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]; nlinarith [hp x hx, hq x hx]

/-- **Copolarity via the extended support function**: for every set `K ⊆ E` and vector `u : E`,
`u ∈ copolar K ↔ erealPseudoSupportFun K u ≤ (-1 : EReal)`. -/
theorem mem_copolar_iff_erealPseudoSupportFun_le {K : Set E} {u : E} :
    u ∈ copolar K ↔ erealPseudoSupportFun K u ≤ (-1 : EReal) := by
  rw [mem_copolar, erealPseudoSupportFun_le_iff,
    show (-1 : EReal) = ((-1 : ℝ) : EReal) by norm_num]
  exact forall₂_congr fun _ _ ↦ EReal.coe_le_coe_iff.symm

/-- Sublevel membership `erealPseudoSupportFun K u ≤ -a` (`0 < a`) matches `a⁻¹ • u ∈ copolar K`. -/
lemma mem_sublevel_erealPseudoSupportFun_iff_smul_copolar {K : Set E} {a : ℝ} (ha : 0 < a)
    {u : E} : erealPseudoSupportFun K u ≤ ((-a : ℝ) : EReal) ↔ a⁻¹ • u ∈ copolar K := by
  rw [erealPseudoSupportFun_le_iff, mem_copolar]; refine forall₂_congr fun y _ ↦ ?_
  rw [EReal.coe_le_coe_iff, real_inner_smul_left]
  exact ⟨fun h ↦ (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr ha.le)).trans_eq
      (by field_simp [ha.ne']),
    fun h ↦ (show ⟪u, y⟫ = a * (a⁻¹ * ⟪u, y⟫) by field_simp [ha.ne']).trans_le
      ((mul_le_mul_of_nonneg_left h ha.le).trans_eq (by ring))⟩

end ExtendedSupportFunction

section ExtendedSupportPolarCone

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- On `polarCone C`, `erealPseudoSupportFun K u` of a $C$-pseudo-cone `K` coincides with
`(pseudoSupportFun K u : EReal)`. -/
theorem erealPseudoSupportFun_eq_coe_of_mem_polarCone {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) {u : E} (hu : u ∈ polarCone C) :
    erealPseudoSupportFun K u = (pseudoSupportFun K u : EReal) := by
  have : Nonempty K := hK.nonempty.to_subtype; rw [erealPseudoSupportFun_def, iSup_subtype']
  exact iSup_coe_eq_coe (fun x ↦ inner_le_pseudoSupportFun hK.subset hu x.2) fun b hb ↦
    (pseudoSupportFun_le_iff hK.nonempty hK.subset hu).mpr fun x hx ↦ hb ⟨x, hx⟩

/-- On `polarCone C`, the extended support function of a $C$-pseudo-cone `K` is nonpositive. -/
theorem erealPseudoSupportFun_nonpos_of_mem_polarCone {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) {u : E} (hu : u ∈ polarCone C) : erealPseudoSupportFun K u ≤ 0 := by
  rw [erealPseudoSupportFun_eq_coe_of_mem_polarCone hK hu, EReal.coe_nonpos]
  exact pseudoSupportFun_nonpos hK.subset hu

/-- Outside `polarCone C`, the extended support function of a $C$-pseudo-cone `K` equals `⊤`. -/
theorem erealPseudoSupportFun_eq_top_of_notMem_polarCone {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) {u : E} (hu : u ∉ polarCone C) : erealPseudoSupportFun K u = ⊤ := by
  rw [mem_polarCone] at hu; push Not at hu
  obtain ⟨y, hyC, _⟩ := hu; obtain ⟨x₀, hx₀⟩ := hK.nonempty
  rw [erealPseudoSupportFun_def, iSup_subtype']; refine iSup_coe_eq_top fun M ↦ ?_
  set t : ℝ := max 0 ((M - ⟪u, x₀⟫ + 1) / ⟪u, y⟫)
  refine ⟨⟨x₀ + t • y, hK.add_mem_of_mem_cone hx₀ (C.smul_mem hyC (le_max_left 0 _))⟩, ?_⟩
  dsimp only; rw [inner_add_right, real_inner_smul_right]
  have h1 := mul_le_mul_of_nonneg_right (le_max_right 0 ((M - ⟪u, x₀⟫ + 1) / ⟪u, y⟫)) (by linarith)
  rw [div_mul_cancel₀ _ (by linarith)] at h1; linarith

end ExtendedSupportPolarCone

section ExtendedSupportFiniteDim

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- On `interior (polarCone C)`, the extended support function of a $C$-pseudo-cone `K` is
strictly negative. -/
theorem erealPseudoSupportFun_neg_of_mem_interior_polarCone {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) {u : E} (hu : u ∈ interior (polarCone C : Set E)) :
    erealPseudoSupportFun K u < 0 := by
  rw [erealPseudoSupportFun_eq_coe_of_mem_polarCone hK (interior_subset hu), EReal.coe_neg']
  have hpos := absPseudoSupportFun_pos hK hu; rwa [absPseudoSupportFun_def, neg_pos] at hpos

end ExtendedSupportFiniteDim

/-! ### Shared smooth planar witness: the hyperbola branch in `ℝ^2` -/

section HyperbolaBenchmark

/-- Membership in `interior (nonnegQuadrantFinTwo : Set (EuclideanSpace ℝ (Fin 2)))` holds iff
both coordinates are strictly positive. -/
theorem mem_interior_nonnegQuadrantFinTwo {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ interior (nonnegQuadrantFinTwo : Set (EuclideanSpace ℝ (Fin 2))) ↔ 0 < x 0 ∧ 0 < x 1 := by
  constructor
  · intro hx
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx)
    let y₀ : EuclideanSpace ℝ (Fin 2) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x 0 - δ / 2, x 1]
    let y₁ : EuclideanSpace ℝ (Fin 2) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x 0, x 1 - δ / 2]
    have hy₀_ball : y₀ ∈ Metric.ball x δ := by
      rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq]
      have hsum : ∑ i : Fin 2, ‖(y₀ - x) i‖ ^ 2 = (δ / 2) ^ 2 := by
        rw [Fin.sum_univ_two]
        have h0 : (y₀ - x) 0 = -(δ / 2) := by change (x 0 - δ / 2) - x 0 = -(δ / 2); ring
        have h1 : (y₀ - x) 1 = 0 := by change x 1 - x 1 = 0; ring
        rw [h0, h1, Real.norm_eq_abs, Real.norm_eq_abs, abs_zero, sq_abs]
        ring
      rw [hsum, Real.sqrt_sq (half_pos hδ).le]
      exact half_lt_self hδ
    have hy₁_ball : y₁ ∈ Metric.ball x δ := by
      rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq]
      have hsum : ∑ i : Fin 2, ‖(y₁ - x) i‖ ^ 2 = (δ / 2) ^ 2 := by
        rw [Fin.sum_univ_two]
        have h0 : (y₁ - x) 0 = 0 := by change x 0 - x 0 = 0; ring
        have h1 : (y₁ - x) 1 = -(δ / 2) := by change (x 1 - δ / 2) - x 1 = -(δ / 2); ring
        rw [h0, h1, Real.norm_eq_abs, Real.norm_eq_abs, abs_zero, sq_abs]
        ring
      rw [hsum, Real.sqrt_sq (half_pos hδ).le]
      exact half_lt_self hδ
    have hy₀ := (mem_nonnegQuadrantFinTwo.mp (interior_subset (hball hy₀_ball))).1
    have hy₁ := (mem_nonnegQuadrantFinTwo.mp (interior_subset (hball hy₁_ball))).2
    have h₀' : 0 ≤ x 0 - δ / 2 := hy₀
    have h₁' : 0 ≤ x 1 - δ / 2 := hy₁
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hx0, hx1⟩
    set r : ℝ := min (x 0) (x 1) / 2
    have hr_pos : 0 < r := half_pos (lt_min hx0 hx1)
    have hr0 : r ≤ x 0 / 2 := by dsimp [r]; linarith [min_le_left (x 0) (x 1)]
    have hr1 : r ≤ x 1 / 2 := by dsimp [r]; linarith [min_le_right (x 0) (x 1)]
    refine mem_interior.mpr ⟨Metric.ball x r, fun y hy ↦ ?_, Metric.isOpen_ball,
      Metric.mem_ball_self hr_pos⟩
    have hc : ∀ i : Fin 2, |y i - x i| < r := fun i ↦ lt_of_le_of_lt
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - x) i)
      (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
    rw [SetLike.mem_coe, mem_nonnegQuadrantFinTwo]
    exact ⟨by linarith [(abs_lt.mp (hc 0)).1], by linarith [(abs_lt.mp (hc 1)).1]⟩

/-- Membership in `polarCone nonnegQuadrantFinTwo` holds iff both coordinates are nonpositive. -/
theorem mem_polarCone_nonnegQuadrantFinTwo {u : EuclideanSpace ℝ (Fin 2)} :
    u ∈ polarCone nonnegQuadrantFinTwo ↔ u 0 ≤ 0 ∧ u 1 ≤ 0 := by
  rw [mem_polarCone]; constructor
  · intro h
    let e₀ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
    let e₁ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1]
    have h0 := h e₀ (mem_nonnegQuadrantFinTwo.mpr ⟨zero_le_one, le_rfl⟩)
    have h1 := h e₁ (mem_nonnegQuadrantFinTwo.mpr ⟨le_rfl, zero_le_one⟩)
    rw [inner_fin_two] at h0 h1; exact ⟨by simpa [e₀] using h0, by simpa [e₁] using h1⟩
  · rintro ⟨hu0, hu1⟩ y hy; rw [mem_nonnegQuadrantFinTwo] at hy; rw [inner_fin_two]; nlinarith

/-- Membership in `interior (polarCone nonnegQuadrantFinTwo : Set _)` holds iff both coordinates
are strictly negative. -/
theorem mem_interior_polarCone_nonnegQuadrantFinTwo {u : EuclideanSpace ℝ (Fin 2)} :
    u ∈ interior (polarCone nonnegQuadrantFinTwo : Set (EuclideanSpace ℝ (Fin 2))) ↔
      u 0 < 0 ∧ u 1 < 0 := by
  rw [interior_polarCone_iff]; constructor
  · intro h
    let e₀ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
    let e₁ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1]
    have he₀ : e₀ ≠ 0 := fun h0 ↦ by have := congrArg (fun v ↦ v 0) h0; simp [e₀] at this
    have he₁ : e₁ ≠ 0 := fun h0 ↦ by have := congrArg (fun v ↦ v 1) h0; simp [e₁] at this
    have h0 := h e₀ (mem_nonnegQuadrantFinTwo.mpr ⟨zero_le_one, le_rfl⟩) he₀
    have h1 := h e₁ (mem_nonnegQuadrantFinTwo.mpr ⟨le_rfl, zero_le_one⟩) he₁
    rw [inner_fin_two] at h0 h1; exact ⟨by simpa [e₀] using h0, by simpa [e₁] using h1⟩
  · rintro ⟨hu0, hu1⟩ y hy hy_ne
    rw [mem_nonnegQuadrantFinTwo] at hy
    rw [inner_fin_two]
    have hne : y 0 ≠ 0 ∨ y 1 ≠ 0 := by
      by_contra h0; push Not at h0
      exact hy_ne (by ext i; fin_cases i <;> simp [h0.1, h0.2])
    rcases hne with h0 | h1
    · have hy0 : 0 < y 0 := lt_of_le_of_ne hy.1 (Ne.symm h0)
      nlinarith
    · have hy1 : 0 < y 1 := lt_of_le_of_ne hy.2 (Ne.symm h1)
      nlinarith

/-- The smooth planar hyperbola branch $K = \{(x_0, x_1) \in \mathbb{R}^2 \mid x_0 > 0,\,
x_1 > 0,\, x_0 x_1 \ge 1\}$. -/
@[expose] def hyperbolaPseudoConeFinTwo : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 < x 0 ∧ 0 < x 1 ∧ 1 ≤ x 0 * x 1}

/-- Definitional unfolding of `hyperbolaPseudoConeFinTwo`. -/
theorem hyperbolaPseudoConeFinTwo_def :
    hyperbolaPseudoConeFinTwo =
      {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ 0 < x 1 ∧ 1 ≤ x 0 * x 1} := rfl

/-- Coordinate membership criterion for `hyperbolaPseudoConeFinTwo`. -/
@[simp, grind =] theorem mem_hyperbolaPseudoConeFinTwo {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ hyperbolaPseudoConeFinTwo ↔ 0 < x 0 ∧ 0 < x 1 ∧ 1 ≤ x 0 * x 1 := Iff.rfl

/-- Every point of `hyperbolaPseudoConeFinTwo` lies inside `interior nonnegQuadrantFinTwo`. -/
theorem hyperbolaPseudoConeFinTwo_subset_interior :
    hyperbolaPseudoConeFinTwo ⊆
      interior (nonnegQuadrantFinTwo : Set (EuclideanSpace ℝ (Fin 2))) :=
  fun _ hx ↦ mem_interior_nonnegQuadrantFinTwo.mpr ⟨hx.1, hx.2.1⟩

/-- The smooth hyperbola branch `hyperbolaPseudoConeFinTwo` is a
`nonnegQuadrantFinTwo`-pseudo-cone. -/
theorem isCPseudoCone_hyperbolaPseudoConeFinTwo :
    IsCPseudoCone nonnegQuadrantFinTwo hyperbolaPseudoConeFinTwo := by
  let p : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1]
  have hp : p ∈ hyperbolaPseudoConeFinTwo := by
    rw [mem_hyperbolaPseudoConeFinTwo]
    change (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 * 1; norm_num
  have hclosed_eq : hyperbolaPseudoConeFinTwo =
      {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 1 ≤ x 0 * x 1} := by
    ext x; rw [mem_hyperbolaPseudoConeFinTwo]
    refine ⟨fun hx ↦ ⟨hx.1.le, hx.2.1.le, hx.2.2⟩, fun ⟨h0, h1, hmul⟩ ↦
      ⟨lt_of_le_of_ne h0 fun h ↦ by rw [← h, zero_mul] at hmul; linarith,
       lt_of_le_of_ne h1 fun h ↦ by rw [← h, mul_zero] at hmul; linarith, hmul⟩⟩
  let π₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let π₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hclosed : IsClosed hyperbolaPseudoConeFinTwo := hclosed_eq ▸
    (isClosed_le (continuous_const (y := (0 : ℝ))) π₀.continuous).inter
      ((isClosed_le (continuous_const (y := (0 : ℝ))) π₁.continuous).inter
        (isClosed_le (continuous_const (y := (1 : ℝ))) (π₀.continuous.mul π₁.continuous)))
  have hconv : Convex ℝ hyperbolaPseudoConeFinTwo := by
    intro x hx y hy a b ha hb hab; rw [mem_hyperbolaPseudoConeFinTwo] at hx hy ⊢
    change 0 < a * x 0 + b * y 0 ∧ 0 < a * x 1 + b * y 1 ∧
      1 ≤ (a * x 0 + b * y 0) * (a * x 1 + b * y 1)
    have hpos0 : 0 < a * x 0 + b * y 0 := by
      rcases eq_or_lt_of_le ha with rfl | _
      · nlinarith [hy.1, show b = 1 by linarith]
      · nlinarith [hx.1, mul_nonneg hb hy.1.le]
    have hpos1 : 0 < a * x 1 + b * y 1 := by
      rcases eq_or_lt_of_le ha with rfl | _
      · nlinarith [hy.2.1, show b = 1 by linarith]
      · nlinarith [hx.2.1, mul_nonneg hb hy.2.1.le]
    have hcross_mul : (x 0 * y 0) * 2 ≤ (x 0 * y 0) * (x 0 * y 1 + y 0 * x 1) := by
      nlinarith [sq_nonneg (x 0 - y 0), mul_le_mul_of_nonneg_left hy.2.2 (sq_nonneg (x 0)),
        mul_le_mul_of_nonneg_left hx.2.2 (sq_nonneg (y 0))]
    have hcross : 2 ≤ x 0 * y 1 + y 0 * x 1 :=
      le_of_mul_le_mul_left hcross_mul (mul_pos hx.1 hy.1)
    have hsq1 : (a + b) ^ 2 = 1 := by rw [hab]; ring
    exact ⟨hpos0, hpos1, by nlinarith [mul_le_mul_of_nonneg_left hx.2.2 (sq_nonneg a),
      mul_le_mul_of_nonneg_left hy.2.2 (sq_nonneg b),
      mul_le_mul_of_nonneg_left hcross (mul_nonneg ha hb)]⟩
  refine isCPseudoCone_iff.mpr ⟨isPseudoCone_iff.mpr ⟨⟨p, hp⟩, hclosed, hconv,
    fun h0 ↦ by linarith [show (0 : ℝ) < 0 from h0.1],
    fun y hy r hr ↦ ?_⟩, ?_⟩
  · rw [mem_hyperbolaPseudoConeFinTwo] at hy ⊢
    change 0 < r * y 0 ∧ 0 < r * y 1 ∧ 1 ≤ (r * y 0) * (r * y 1)
    have hr_sq : 1 ≤ r ^ 2 := by nlinarith
    exact ⟨by nlinarith [hy.1], by nlinarith [hy.2.1],
      by nlinarith [mul_le_mul hr_sq hy.2.2 zero_le_one (sq_nonneg r)]⟩
  · ext v; simp only [Set.mem_recessionCone, ProperCone.mem_toPointedCone,
      mem_nonnegQuadrantFinTwo, mem_hyperbolaPseudoConeFinTwo]
    refine ⟨fun hv ↦ ⟨?_, ?_⟩, fun hv x hx t ht ↦ ?_⟩
    · by_contra hneg; push Not at hneg
      have h0 := (hv p hp (-1 / v 0) (div_nonneg_of_nonpos (by norm_num) hneg.le)).1
      change 0 < 1 + (-1 / v 0) * v 0 at h0; rw [div_mul_cancel₀ _ hneg.ne] at h0; linarith
    · by_contra hneg; push Not at hneg
      have h1 := (hv p hp (-1 / v 1) (div_nonneg_of_nonpos (by norm_num) hneg.le)).2.1
      change 0 < 1 + (-1 / v 1) * v 1 at h1; rw [div_mul_cancel₀ _ hneg.ne] at h1; linarith
    · change 0 < x 0 + t * v 0 ∧ 0 < x 1 + t * v 1 ∧ 1 ≤ (x 0 + t * v 0) * (x 1 + t * v 1)
      have htv0 : 0 ≤ t * v 0 := mul_nonneg ht hv.1
      have htv1 : 0 ≤ t * v 1 := mul_nonneg ht hv.2
      exact ⟨by linarith [hx.1], by linarith [hx.2.1], by nlinarith [hx.1, hx.2.1, hx.2.2]⟩

/-- Closed-form radial function of `hyperbolaPseudoConeFinTwo` on `interior nonnegQuadrantFinTwo`:
$\varrho_K(x) = (x_0 x_1)^{-1/2}$. -/
theorem pseudoRadialFun_hyperbolaPseudoConeFinTwo {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ interior (nonnegQuadrantFinTwo : Set (EuclideanSpace ℝ (Fin 2)))) :
    pseudoRadialFun hyperbolaPseudoConeFinTwo x = (Real.sqrt (x 0 * x 1))⁻¹ := by
  obtain ⟨hx0, hx1⟩ := mem_interior_nonnegQuadrantFinTwo.mp hx
  have hmul_pos : 0 < x 0 * x 1 := mul_pos hx0 hx1
  set r₀ : ℝ := (Real.sqrt (x 0 * x 1))⁻¹
  have hr₀_pos : 0 < r₀ := inv_pos.mpr (Real.sqrt_pos.mpr hmul_pos)
  rw [pseudoRadialFun_def]
  refine IsLeast.csInf_eq ⟨⟨hr₀_pos, ?_⟩, ?_⟩
  · rw [mem_hyperbolaPseudoConeFinTwo]
    change 0 < r₀ * x 0 ∧ 0 < r₀ * x 1 ∧ 1 ≤ (r₀ * x 0) * (r₀ * x 1)
    refine ⟨mul_pos hr₀_pos hx0, mul_pos hr₀_pos hx1, ?_⟩
    have heq : (r₀ * x 0) * (r₀ * x 1) = (r₀ ^ 2) * (x 0 * x 1) := by ring
    rw [heq, show r₀ ^ 2 = (x 0 * x 1)⁻¹ by
      dsimp [r₀]; rw [inv_pow, Real.sq_sqrt hmul_pos.le], inv_mul_cancel₀ hmul_pos.ne']
  · rintro r ⟨hr, hrK⟩
    rw [mem_hyperbolaPseudoConeFinTwo] at hrK
    have hmul_le : 1 ≤ (r * x 0) * (r * x 1) := hrK.2.2
    have hsq : (Real.sqrt (x 0 * x 1))⁻¹ ^ 2 ≤ r ^ 2 := by
      rw [inv_pow, Real.sq_sqrt hmul_pos.le, inv_le_iff_one_le_mul₀ hmul_pos]
      linarith
    nlinarith [Real.sqrt_pos.mpr hmul_pos, hr₀_pos]

/-- Closed-form support function of `hyperbolaPseudoConeFinTwo` on `polarCone nonnegQuadrantFinTwo`:
$h_K(u) = -2\sqrt{(-u_0)(-u_1)}$. -/
theorem pseudoSupportFun_hyperbolaPseudoConeFinTwo {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ polarCone nonnegQuadrantFinTwo) :
    pseudoSupportFun hyperbolaPseudoConeFinTwo u = -2 * Real.sqrt ((-u 0) * (-u 1)) := by
  have hK := isCPseudoCone_hyperbolaPseudoConeFinTwo
  obtain ⟨hu0, hu1⟩ := mem_polarCone_nonnegQuadrantFinTwo.mp hu
  set a : ℝ := -u 0; set b : ℝ := -u 1
  have ha : 0 ≤ a := neg_nonneg.mpr hu0
  have hb : 0 ≤ b := neg_nonneg.mpr hu1
  refine le_antisymm ?_ ?_
  · rw [pseudoSupportFun_le_iff hK.nonempty hK.subset hu]
    intro y hy; rw [mem_hyperbolaPseudoConeFinTwo] at hy; rw [inner_fin_two]
    have h_amgm : 2 * Real.sqrt (a * b) ≤ a * y 0 + b * y 1 := by
      have hsq : 0 ≤ (Real.sqrt (a * y 0) - Real.sqrt (b * y 1)) ^ 2 := sq_nonneg _
      have h1 : Real.sqrt (a * y 0) ^ 2 = a * y 0 := Real.sq_sqrt (mul_nonneg ha hy.1.le)
      have h2 : Real.sqrt (b * y 1) ^ 2 = b * y 1 := Real.sq_sqrt (mul_nonneg hb hy.2.1.le)
      have hmul : Real.sqrt (a * y 0) * Real.sqrt (b * y 1) =
          Real.sqrt ((a * b) * (y 0 * y 1)) := by
        rw [← Real.sqrt_mul (mul_nonneg ha hy.1.le)]; congr 1; ring
      have hle : Real.sqrt (a * b) ≤ Real.sqrt ((a * b) * (y 0 * y 1)) :=
        Real.sqrt_le_sqrt (le_mul_of_one_le_right (mul_nonneg ha hb) hy.2.2)
      nlinarith
    change u 0 * y 0 + u 1 * y 1 ≤ -2 * Real.sqrt (a * b); linarith
  · by_cases ha0 : a = 0
    · have hab0 : -2 * Real.sqrt (a * b) = 0 := by simp [ha0]
      rw [hab0]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hpos : 0 < ε / (b + 1) := div_pos hε (by positivity)
      let y : EuclideanSpace ℝ (Fin 2) :=
        (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(ε / (b + 1))⁻¹, ε / (b + 1)]
      have hy : y ∈ hyperbolaPseudoConeFinTwo := by
        rw [mem_hyperbolaPseudoConeFinTwo]
        change 0 < (ε / (b + 1))⁻¹ ∧ 0 < ε / (b + 1) ∧ 1 ≤ (ε / (b + 1))⁻¹ * (ε / (b + 1))
        exact ⟨inv_pos.mpr hpos, hpos, by rw [inv_mul_cancel₀ hpos.ne']⟩
      have hle := inner_le_pseudoSupportFun hK.subset hu hy
      rw [inner_fin_two] at hle
      have hu0_zero : u 0 = 0 := by linarith
      have hy0_eq : y 0 = (ε / (b + 1))⁻¹ := rfl
      have hy1_eq : y 1 = ε / (b + 1) := rfl
      rw [hu0_zero, hy0_eq, hy1_eq, zero_mul, zero_add] at hle
      have hbound : -ε ≤ u 1 * (ε / (b + 1)) := by
        have hb1 : b / (b + 1) ≤ 1 := (div_le_one (by positivity : 0 < b + 1)).mpr (by linarith)
        have heq : u 1 * (ε / (b + 1)) = -(b / (b + 1)) * ε := by
          dsimp [b]; ring
        rw [heq]; nlinarith
      linarith
    · by_cases hb0 : b = 0
      · have hab0 : -2 * Real.sqrt (a * b) = 0 := by simp [hb0]
        rw [hab0]
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        have hpos : 0 < ε / (a + 1) := div_pos hε (by positivity)
        let y : EuclideanSpace ℝ (Fin 2) :=
          (EuclideanSpace.equiv (Fin 2) ℝ).symm ![ε / (a + 1), (ε / (a + 1))⁻¹]
        have hy : y ∈ hyperbolaPseudoConeFinTwo := by
          rw [mem_hyperbolaPseudoConeFinTwo]
          change 0 < ε / (a + 1) ∧ 0 < (ε / (a + 1))⁻¹ ∧ 1 ≤ (ε / (a + 1)) * (ε / (a + 1))⁻¹
          exact ⟨hpos, inv_pos.mpr hpos, by rw [mul_inv_cancel₀ hpos.ne']⟩
        have hle := inner_le_pseudoSupportFun hK.subset hu hy
        rw [inner_fin_two] at hle
        have hu1_zero : u 1 = 0 := by linarith
        have hy0_eq : y 0 = ε / (a + 1) := rfl
        have hy1_eq : y 1 = (ε / (a + 1))⁻¹ := rfl
        rw [hu1_zero, hy0_eq, hy1_eq, zero_mul, add_zero] at hle
        have hbound : -ε ≤ u 0 * (ε / (a + 1)) := by
          have ha1 : a / (a + 1) ≤ 1 := (div_le_one (by positivity : 0 < a + 1)).mpr (by linarith)
          have heq : u 0 * (ε / (a + 1)) = -(a / (a + 1)) * ε := by dsimp [a]; ring
          rw [heq]; nlinarith
        linarith
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
        let y : EuclideanSpace ℝ (Fin 2) :=
          (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.sqrt (b / a), Real.sqrt (a / b)]
        have hy : y ∈ hyperbolaPseudoConeFinTwo := by
          rw [mem_hyperbolaPseudoConeFinTwo]
          change 0 < Real.sqrt (b / a) ∧ 0 < Real.sqrt (a / b) ∧
            1 ≤ Real.sqrt (b / a) * Real.sqrt (a / b)
          refine ⟨Real.sqrt_pos.mpr (div_pos hb_pos ha_pos),
            Real.sqrt_pos.mpr (div_pos ha_pos hb_pos), ?_⟩
          rw [← Real.sqrt_mul (div_pos hb_pos ha_pos).le,
            show b / a * (a / b) = 1 by field_simp [ha_pos.ne', hb_pos.ne'], Real.sqrt_one]
        have hle := inner_le_pseudoSupportFun hK.subset hu hy
        rw [inner_fin_two] at hle
        have hy0_eq : y 0 = Real.sqrt (b / a) := rfl
        have hy1_eq : y 1 = Real.sqrt (a / b) := rfl
        rw [hy0_eq, hy1_eq] at hle
        have ha_eq : a * Real.sqrt (b / a) = Real.sqrt (a * b) := calc
          a * Real.sqrt (b / a) = Real.sqrt (a ^ 2) * Real.sqrt (b / a) := by rw [Real.sqrt_sq ha]
          _ = Real.sqrt (a ^ 2 * (b / a)) := (Real.sqrt_mul (sq_nonneg a) _).symm
          _ = Real.sqrt (a * b) := by congr 1; field_simp [ha_pos.ne']
        have hb_eq : b * Real.sqrt (a / b) = Real.sqrt (a * b) := calc
          b * Real.sqrt (a / b) = Real.sqrt (b ^ 2) * Real.sqrt (a / b) := by rw [Real.sqrt_sq hb]
          _ = Real.sqrt (b ^ 2 * (a / b)) := (Real.sqrt_mul (sq_nonneg b) _).symm
          _ = Real.sqrt (a * b) := by congr 1; field_simp [hb_pos.ne']
        have hinner_eq : u 0 * Real.sqrt (b / a) + u 1 * Real.sqrt (a / b) =
            -2 * Real.sqrt (a * b) := by
          have hu0_eq : u 0 = -a := by dsimp [a]; ring
          have hu1_eq : u 1 = -b := by dsimp [b]; ring
          rw [hu0_eq, hu1_eq]; linarith
        linarith

/-- Explicit coordinate characterization of `copolar hyperbolaPseudoConeFinTwo`. -/
@[grind =] theorem mem_copolar_hyperbolaPseudoConeFinTwo {u : EuclideanSpace ℝ (Fin 2)} :
    u ∈ copolar hyperbolaPseudoConeFinTwo ↔ u 0 < 0 ∧ u 1 < 0 ∧ 1 / 4 ≤ u 0 * u 1 := by
  have hK := isCPseudoCone_hyperbolaPseudoConeFinTwo
  have hKstar := isCPseudoCone_copolar salient_nonnegQuadrantFinTwo hK
  constructor
  · intro hu
    have huP : u ∈ polarCone nonnegQuadrantFinTwo := hKstar.subset hu
    obtain ⟨hu0, hu1⟩ := mem_polarCone_nonnegQuadrantFinTwo.mp huP
    have hsup := (pseudoSupportFun_le_iff hK.nonempty hK.subset huP).mpr (mem_copolar.mp hu)
    rw [pseudoSupportFun_hyperbolaPseudoConeFinTwo huP] at hsup
    have hsqrt : (1 / 2 : ℝ) ≤ Real.sqrt ((-u 0) * (-u 1)) := by linarith
    have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hsqrt 2
    rw [Real.sq_sqrt (mul_nonneg (neg_nonneg.mpr hu0) (neg_nonneg.mpr hu1))] at hsq
    have hprod : 1 / 4 ≤ u 0 * u 1 := by linarith
    have hu0_ne : u 0 ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hprod; linarith
    have hu1_ne : u 1 ≠ 0 := fun h1 ↦ by rw [h1, mul_zero] at hprod; linarith
    exact ⟨lt_of_le_of_ne hu0 hu0_ne, lt_of_le_of_ne hu1 hu1_ne, hprod⟩
  · rintro ⟨hu0, hu1, hprod⟩
    have huP : u ∈ polarCone nonnegQuadrantFinTwo :=
      mem_polarCone_nonnegQuadrantFinTwo.mpr ⟨hu0.le, hu1.le⟩
    refine mem_copolar.mpr fun y hy ↦ (inner_le_pseudoSupportFun hK.subset huP hy).trans ?_
    rw [pseudoSupportFun_hyperbolaPseudoConeFinTwo huP]
    have hmul : (1 / 4 : ℝ) ≤ (-u 0) * (-u 1) := by linarith
    have hsqrt : (1 / 2 : ℝ) ≤ Real.sqrt ((-u 0) * (-u 1)) := by
      have h1 := Real.sqrt_le_sqrt hmul
      rwa [show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num] at h1
    linarith

/-- Closed-form support function of `copolar hyperbolaPseudoConeFinTwo` on `nonnegQuadrantFinTwo`:
$h_{K^*}(x) = -\sqrt{x_0 x_1}$. -/
theorem pseudoSupportFun_copolar_hyperbolaPseudoConeFinTwo {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ nonnegQuadrantFinTwo) :
    pseudoSupportFun (copolar hyperbolaPseudoConeFinTwo) x = -Real.sqrt (x 0 * x 1) := by
  have hK := isCPseudoCone_hyperbolaPseudoConeFinTwo
  have hKstar := isCPseudoCone_copolar salient_nonnegQuadrantFinTwo hK
  have hxP : x ∈ polarCone (polarCone nonnegQuadrantFinTwo) := by rwa [polarCone_polarCone]
  obtain ⟨hx0, hx1⟩ := mem_nonnegQuadrantFinTwo.mp hx
  refine le_antisymm ?_ ?_
  · rw [pseudoSupportFun_le_iff hKstar.nonempty hKstar.subset hxP]
    intro u hu; obtain ⟨hu0, hu1, hprod⟩ := mem_copolar_hyperbolaPseudoConeFinTwo.mp hu
    rw [inner_fin_two]
    have h_amgm : Real.sqrt (x 0 * x 1) ≤ x 0 * (-u 0) + x 1 * (-u 1) := by
      have hsq : 0 ≤ (Real.sqrt (x 0 * (-u 0)) - Real.sqrt (x 1 * (-u 1))) ^ 2 := sq_nonneg _
      have h1 : Real.sqrt (x 0 * (-u 0)) ^ 2 = x 0 * (-u 0) :=
        Real.sq_sqrt (mul_nonneg hx0 (neg_nonneg.mpr hu0.le))
      have h2 : Real.sqrt (x 1 * (-u 1)) ^ 2 = x 1 * (-u 1) :=
        Real.sq_sqrt (mul_nonneg hx1 (neg_nonneg.mpr hu1.le))
      have hmul : Real.sqrt (x 0 * (-u 0)) * Real.sqrt (x 1 * (-u 1)) =
          Real.sqrt ((x 0 * x 1) * (u 0 * u 1)) := by
        rw [← Real.sqrt_mul (mul_nonneg hx0 (neg_nonneg.mpr hu0.le))]; congr 1; ring
      have hle : (1 / 2 : ℝ) * Real.sqrt (x 0 * x 1) ≤ Real.sqrt ((x 0 * x 1) * (u 0 * u 1)) := by
        rw [show (1 / 2 : ℝ) * Real.sqrt (x 0 * x 1) = Real.sqrt ((x 0 * x 1) * (1 / 4)) by
          rw [Real.sqrt_mul (mul_nonneg hx0 hx1), show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by
            rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num]; ring]
        exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hprod (mul_nonneg hx0 hx1))
      nlinarith
    linarith
  · by_cases hx0_zero : x 0 = 0
    · have h0 : -Real.sqrt (x 0 * x 1) = 0 := by simp [hx0_zero]
      rw [h0]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hpos : 0 < ε / (x 1 + 1) := div_pos hε (by positivity)
      let u : EuclideanSpace ℝ (Fin 2) :=
        (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-(4 * (ε / (x 1 + 1)))⁻¹, -(ε / (x 1 + 1))]
      have hu : u ∈ copolar hyperbolaPseudoConeFinTwo := by
        rw [mem_copolar_hyperbolaPseudoConeFinTwo]
        change -(4 * (ε / (x 1 + 1)))⁻¹ < 0 ∧ -(ε / (x 1 + 1)) < 0 ∧
          1 / 4 ≤ (-(4 * (ε / (x 1 + 1)))⁻¹) * (-(ε / (x 1 + 1)))
        refine ⟨neg_neg_of_pos (inv_pos.mpr (by positivity)), neg_neg_of_pos hpos, ?_⟩
        field_simp [hpos.ne']; norm_num
      have hle := inner_le_pseudoSupportFun hKstar.subset hxP hu
      rw [inner_fin_two] at hle
      have hu1_eq : u 1 = -(ε / (x 1 + 1)) := rfl
      rw [hx0_zero, hu1_eq, zero_mul, zero_add] at hle
      have hbound : -ε ≤ x 1 * -(ε / (x 1 + 1)) := by
        have h1 : x 1 / (x 1 + 1) ≤ 1 :=
          (div_le_one (by positivity : 0 < x 1 + 1)).mpr (by linarith)
        rw [show x 1 * -(ε / (x 1 + 1)) = -(x 1 / (x 1 + 1)) * ε by ring]; nlinarith
      linarith
    · by_cases hx1_zero : x 1 = 0
      · have h0 : -Real.sqrt (x 0 * x 1) = 0 := by simp [hx1_zero]
        rw [h0]
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        have hpos : 0 < ε / (x 0 + 1) := div_pos hε (by positivity)
        let u : EuclideanSpace ℝ (Fin 2) :=
          (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-(ε / (x 0 + 1)), -(4 * (ε / (x 0 + 1)))⁻¹]
        have hu : u ∈ copolar hyperbolaPseudoConeFinTwo := by
          rw [mem_copolar_hyperbolaPseudoConeFinTwo]
          change -(ε / (x 0 + 1)) < 0 ∧ -(4 * (ε / (x 0 + 1)))⁻¹ < 0 ∧
            1 / 4 ≤ (-(ε / (x 0 + 1))) * (-(4 * (ε / (x 0 + 1)))⁻¹)
          refine ⟨neg_neg_of_pos hpos, neg_neg_of_pos (inv_pos.mpr (by positivity)), ?_⟩
          field_simp [hpos.ne']; norm_num
        have hle := inner_le_pseudoSupportFun hKstar.subset hxP hu
        rw [inner_fin_two] at hle
        have hu0_eq : u 0 = -(ε / (x 0 + 1)) := rfl
        rw [hx1_zero, hu0_eq, zero_mul, add_zero] at hle
        have hbound : -ε ≤ x 0 * -(ε / (x 0 + 1)) := by
          have h1 : x 0 / (x 0 + 1) ≤ 1 :=
            (div_le_one (by positivity : 0 < x 0 + 1)).mpr (by linarith)
          rw [show x 0 * -(ε / (x 0 + 1)) = -(x 0 / (x 0 + 1)) * ε by ring]; nlinarith
        linarith
      · have hx0_pos : 0 < x 0 := lt_of_le_of_ne hx0 (Ne.symm hx0_zero)
        have hx1_pos : 0 < x 1 := lt_of_le_of_ne hx1 (Ne.symm hx1_zero)
        rw [pseudoSupportFun_copolar_eq_neg_one_div_pseudoRadialFun salient_nonnegQuadrantFinTwo
            hK (mem_interior_nonnegQuadrantFinTwo.mpr ⟨hx0_pos, hx1_pos⟩),
          pseudoRadialFun_hyperbolaPseudoConeFinTwo
            (mem_interior_nonnegQuadrantFinTwo.mpr ⟨hx0_pos, hx1_pos⟩),
          div_inv_eq_mul, neg_one_mul]

end HyperbolaBenchmark

end Papers.arxiv_2407_17320
