module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Michel, Pierre Mathonet, Naïm
   Zénaïdi, "On Minimal and Minimum Cylindrical Algebraic Decompositions", arXiv:2411.13218,
   https://arxiv.org/abs/2411.13218, DOI: https://doi.org/10.1145/3666000.3669704. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_13218.Tree
import Papers.arxiv_2411_13218.Minimal

/-!
# Lifting CAD Refinements and Stack Insertion

This module provides the geometric lifting machinery used in the proof of
**Theorem `\ref{prop:lien-red-ordre}`** (`arXiv:2411.13218`, `main.tex:610–632`):

## Main definitions

* `Papers.arxiv_2411_13218.CAD.restrict`: restricting a CAD of `ℝᵐ⁺¹` over a finer base CAD of
  `ℝᵐ`.
* `Papers.arxiv_2411_13218.liftRestrict`: iteratively lifting a finer level-`p` CAD up to `ℝⁿ`.
* `Papers.arxiv_2411_13218.insertFun`: inserting one continuous semialgebraic section into a
  stack at a chosen sector position.

## Main results

* `Papers.arxiv_2411_13218.liftRestrict_le`: lifting preserves refinement upper bounds.
* `Papers.arxiv_2411_13218.liftRestrict_subtreeFrom_and_cellFrom`: above the split level `p`,
  subtrees are invariant and cells restrict by `projFirst k ⁻¹' D`.
* `Papers.arxiv_2411_13218.onPath_rule_of_level_eq`: walking a single-level reduction rule at
  level `q` up to a full CAD tree reduction rule at level `0`.
-/

open Set Function

public section

namespace Papers.arxiv_2411_13218

/-! ### Stack cell reindexing helper -/

/-- Dependent congruence for `CAD.stackCell` along an equality of CADs `𝒞₁ = 𝒞₂`. -/
theorem CAD.stackCell_eq_of_eq {m : ℕ} {𝒞₁ 𝒞₂ : CAD (m + 1)} (h : 𝒞₁ = 𝒞₂)
    (C : Set (Fin m → ℝ)) (i : ℕ) (h1 : i < 2 * 𝒞₁.stackCount C + 1) :
    𝒞₁.stackCell C ⟨i, h1⟩ = 𝒞₂.stackCell C ⟨i, by rw [← h]; exact h1⟩ := by
  subst h
  rfl

/-- If two stacks over `C` have equal counts and identical section functions, their indexed cells
coincide. -/
theorem snocStackCell_eq_of_stackFun_eq {m k₁ k₂ : ℕ} {C : Set (Fin m → ℝ)}
    {θ₁ : Fin k₁ → C → ℝ} {θ₂ : Fin k₂ → C → ℝ}
    (hk : k₁ = k₂) (hθ : ∀ i x, θ₁ i x = θ₂ (i.cast hk) x)
    (idx : Fin (2 * k₁ + 1)) :
    snocStackCell C θ₁ idx = snocStackCell C θ₂ (idx.cast (by omega)) := by
  by_cases hev : idx.val % 2 = 0
  · rw [snocStackCell_of_even C θ₁ idx hev,
      snocStackCell_of_even C θ₂ (idx.cast (by omega)) (by simpa using hev)]
    ext y
    simp only [mem_snocSector]
    refine exists_congr fun hy ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩⟩
    · have h := h1 (r.cast hk.symm) (by rw [Fin.lt_def] at hr ⊢; simpa using hr)
      have hc : (r.cast hk.symm).cast hk = r := Fin.ext rfl
      rwa [hθ, hc] at h
    · have h := h2 (r.cast hk.symm) (by rw [Fin.le_def] at hr ⊢; simpa using hr)
      have hc : (r.cast hk.symm).cast hk = r := Fin.ext rfl
      rwa [hθ, hc] at h
    · rw [hθ]
      exact h1 (r.cast hk) (by rw [Fin.lt_def] at hr ⊢; simpa using hr)
    · rw [hθ]
      exact h2 (r.cast hk) (by rw [Fin.le_def] at hr ⊢; simpa using hr)
  · rw [snocStackCell_of_odd C θ₁ idx hev,
      snocStackCell_of_odd C θ₂ (idx.cast (by omega)) (by simpa using hev)]
    ext y
    simp only [mem_snocSection]
    refine exists_congr fun hy ↦ ?_
    have hc : (⟨idx.val / 2, by omega⟩ : Fin k₁).cast hk =
        ⟨(idx.cast (show 2 * k₁ + 1 = 2 * k₂ + 1 by omega)).val / 2, by simp; omega⟩ :=
      Fin.ext rfl
    rw [hθ, hc]

/-- Helper for proving equality of two `CADTree.node` values whose section counts agree. -/
theorem CADTree.node_eq_of_eq {d u₁ u₂ : ℕ}
    {ch₁ : Fin (2 * u₁ + 1) → CADTree d} {ch₂ : Fin (2 * u₂ + 1) → CADTree d}
    (hu : u₁ = u₂) (hch : ∀ j : Fin (2 * u₁ + 1), ch₁ j = ch₂ (j.cast (by omega))) :
    CADTree.node u₁ ch₁ = CADTree.node u₂ ch₂ := by
  subst hu
  congr 1
  funext j
  exact hch j

/-! ### Restricting a CAD over a finer base CAD -/

/-- Restricting a CAD `𝒞'` of `ℝᵐ⁺¹` over a CAD `𝒟base` of `ℝᵐ` refining `𝒞'.project`. -/
def CAD.restrict {m : ℕ} (𝒞' : CAD (m + 1)) (𝒟base : CAD m) (hbase : 𝒞'.project ≤ 𝒟base) :
    CAD (m + 1) where
  cells := restrictSnocCells 𝒞'.cells 𝒟base.cells
  isCAD := isCAD_restrictSnocCells 𝒞'.isCAD 𝒟base.isCAD fun D hD ↦ by
    obtain ⟨F, hF, hDF⟩ := CAD.le_iff_forall_exists_subset.1 hbase D hD
    rw [CAD.project_cells] at hF
    rcases hF with ⟨E, hE, rfl⟩
    exact ⟨E, hE, hDF⟩

/-- Membership in `(𝒞'.restrict 𝒟base hbase).cells`. -/
theorem CAD.mem_restrict_cells {m : ℕ} {𝒞' : CAD (m + 1)} {𝒟base : CAD m}
    {hbase : 𝒞'.project ≤ 𝒟base} {E' : Set (Fin (m + 1) → ℝ)} :
    E' ∈ (𝒞'.restrict 𝒟base hbase).cells ↔
      ∃ E ∈ 𝒞'.cells, ∃ D ∈ 𝒟base.cells, D ⊆ Fin.init '' E ∧ E ∩ Fin.init ⁻¹' D = E' :=
  mem_restrictSnocCells

/-- The projection of `𝒞'.restrict 𝒟base hbase` equals `𝒟base`. -/
theorem CAD.project_restrict {m : ℕ} (𝒞' : CAD (m + 1)) (𝒟base : CAD m)
    (hbase : 𝒞'.project ≤ 𝒟base) :
    (𝒞'.restrict 𝒟base hbase).project = 𝒟base := by
  ext D
  rw [CAD.project_cells]
  simp only [mem_image, CAD.mem_restrict_cells]
  constructor
  · rintro ⟨_, ⟨E, hE, D₀, hD₀, hD₀E, rfl⟩, rfl⟩
    have himg : Fin.init '' (E ∩ Fin.init ⁻¹' D₀) = D₀ := by
      ext x
      simp only [mem_image, mem_inter_iff, mem_preimage]
      constructor
      · rintro ⟨y, ⟨-, hyD⟩, rfl⟩; exact hyD
      · intro hxD
        obtain ⟨y, hyE, hyx⟩ := hD₀E hxD
        exact ⟨y, ⟨hyE, hyx.symm ▸ hxD⟩, hyx⟩
    rwa [himg]
  · intro hD
    obtain ⟨F, hF, hDF⟩ := CAD.le_iff_forall_exists_subset.1 hbase D hD
    rw [CAD.project_cells] at hF
    rcases hF with ⟨E, hE, rfl⟩
    refine ⟨E ∩ Fin.init ⁻¹' D, ⟨E, hE, D, hD, hDF, rfl⟩, ?_⟩
    ext x
    simp only [mem_image, mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨y, ⟨-, hyD⟩, rfl⟩; exact hyD
    · intro hxD
      obtain ⟨y, hyE, hyx⟩ := hDF hxD
      exact ⟨y, ⟨hyE, hyx.symm ▸ hxD⟩, hyx⟩

/-- `𝒞'.restrict 𝒟base hbase` refines `𝒞'`. -/
theorem CAD.le_restrict {m : ℕ} (𝒞' : CAD (m + 1)) (𝒟base : CAD m)
    (hbase : 𝒞'.project ≤ 𝒟base) :
    𝒞' ≤ 𝒞'.restrict 𝒟base hbase := by
  rw [CAD.le_iff_forall_exists_subset]
  intro E' hE'
  obtain ⟨E, hE, -, -, -, rfl⟩ := CAD.mem_restrict_cells.1 hE'
  exact ⟨E, hE, inter_subset_left⟩

/-- If `𝒞' ≤ 𝒞` and `𝒟base ≤ 𝒞.project`, then `𝒞'.restrict 𝒟base hbase ≤ 𝒞`. -/
theorem CAD.restrict_le {m : ℕ} {𝒞' 𝒞 : CAD (m + 1)} {𝒟base : CAD m}
    (hbase : 𝒞'.project ≤ 𝒟base) (h𝒞'𝒞 : 𝒞' ≤ 𝒞) (h𝒟𝒞 : 𝒟base ≤ 𝒞.project) :
    𝒞'.restrict 𝒟base hbase ≤ 𝒞 := by
  rw [CAD.le_iff_forall_exists_subset]
  intro F hF
  obtain ⟨E, hE, hFE⟩ := CAD.le_iff_forall_exists_subset.1 h𝒞'𝒞 F hF
  have hinitF : Fin.init '' F ∈ 𝒞.project.cells := by
    rw [CAD.project_cells]; exact mem_image_of_mem _ hF
  obtain ⟨D, hD, hFD⟩ := CAD.le_iff_forall_exists_subset.1 h𝒟𝒞 _ hinitF
  obtain ⟨G, hG, hDG⟩ := CAD.le_iff_forall_exists_subset.1 hbase D hD
  obtain ⟨x, hxF⟩ := 𝒞.isCAD.nonempty_of_mem hF
  have hxG : Fin.init x ∈ G := hDG (hFD (mem_image_of_mem _ hxF))
  have hxE : Fin.init x ∈ Fin.init '' E := mem_image_of_mem _ (hFE hxF)
  have hEproj : Fin.init '' E ∈ 𝒞'.project.cells := by
    rw [CAD.project_cells]; exact mem_image_of_mem _ hE
  have hGE : G = Fin.init '' E :=
    𝒞'.project.isCAD.isPartition.pairwiseDisjoint.elim hG hEproj
      (not_disjoint_iff.2 ⟨Fin.init x, hxG, hxE⟩)
  refine ⟨E ∩ Fin.init ⁻¹' D, CAD.mem_restrict_cells.2 ⟨E, hE, D, hD, hGE ▸ hDG, rfl⟩,
    fun y hyF ↦ ⟨hFE hyF, hFD (mem_image_of_mem _ hyF)⟩⟩

private theorem snocSection_restrict_eq {m k : ℕ} {D F' : Set (Fin m → ℝ)} (hDF : D ⊆ F')
    (θ : Fin k → F' → ℝ) (i : Fin k) :
    snocSection D (fun r x ↦ θ r ⟨x.1, hDF x.2⟩) i = snocSection F' θ i ∩ Fin.init ⁻¹' D := by
  ext y
  simp only [mem_snocSection, mem_inter_iff, mem_preimage]
  constructor
  · rintro ⟨hyD, hval⟩
    exact ⟨⟨hDF hyD, hval⟩, hyD⟩
  · rintro ⟨⟨hyF, hval⟩, hyD⟩
    exact ⟨hyD, hval⟩

private theorem snocSector_restrict_eq {m k : ℕ} {D F' : Set (Fin m → ℝ)} (hDF : D ⊆ F')
    (θ : Fin k → F' → ℝ) (j : Fin (k + 1)) :
    snocSector D (fun r x ↦ θ r ⟨x.1, hDF x.2⟩) j = snocSector F' θ j ∩ Fin.init ⁻¹' D := by
  ext y
  simp only [mem_snocSector, mem_inter_iff, mem_preimage]
  constructor
  · rintro ⟨hyD, h1, h2⟩
    exact ⟨⟨hDF hyD, h1, h2⟩, hyD⟩
  · rintro ⟨⟨hyF, h1, h2⟩, hyD⟩
    exact ⟨hyD, h1, h2⟩

private theorem snocStackCell_restrict_eq {m k : ℕ} {D F' : Set (Fin m → ℝ)} (hDF : D ⊆ F')
    (θ : Fin k → F' → ℝ) (idx : Fin (2 * k + 1)) :
    snocStackCell D (fun r x ↦ θ r ⟨x.1, hDF x.2⟩) idx =
      snocStackCell F' θ idx ∩ Fin.init ⁻¹' D := by
  by_cases hev : idx.val % 2 = 0
  · rw [snocStackCell_of_even _ _ idx hev, snocStackCell_of_even _ _ idx hev]
    exact snocSector_restrict_eq hDF θ _
  · rw [snocStackCell_of_odd _ _ idx hev, snocStackCell_of_odd _ _ idx hev]
    exact snocSection_restrict_eq hDF θ _

/-- Over a subcell `D ⊆ F'`, `𝒞'.restrict 𝒟base hbase` preserves `stackCount` and restricts every
stack cell by `Fin.init ⁻¹' D`. -/
theorem CAD.restrict_stackCount_and_cell {m : ℕ} (𝒞' : CAD (m + 1)) (𝒟base : CAD m)
    (hbase : 𝒞'.project ≤ 𝒟base) {D F' : Set (Fin m → ℝ)}
    (hD : D ∈ 𝒟base.cells) (hF' : F' ∈ 𝒞'.project.cells) (hDF : D ⊆ F') :
    ∃ hcount : (𝒞'.restrict 𝒟base hbase).stackCount D = 𝒞'.stackCount F',
      ∀ idx : Fin (2 * (𝒞'.restrict 𝒟base hbase).stackCount D + 1),
        (𝒞'.restrict 𝒟base hbase).stackCell D idx =
          𝒞'.stackCell F' (idx.cast (by omega)) ∩ Fin.init ⁻¹' D := by
  let 𝒟 := 𝒞'.restrict 𝒟base hbase
  have hD_proj : D ∈ 𝒟.project.cells := by rw [CAD.project_restrict]; exact hD
  let θ_D : Fin (𝒞'.stackCount F') → D → ℝ := fun r x ↦ 𝒞'.stackFun F' r ⟨x.1, hDF x.2⟩
  have hstrict : ∀ x : D, StrictMono fun r ↦ θ_D r x :=
    fun x ↦ (𝒞'.isSnocSemialgebraicStack_stackFun hF').strictMono ⟨x.1, hDF x.2⟩
  have hover : {E' ∈ 𝒟.cells | Fin.init '' E' = D} = snocStackCells D θ_D := by
    ext E'
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨hE', hinit⟩
      obtain ⟨E, hE, D₀, hD₀, hD₀E, rfl⟩ := CAD.mem_restrict_cells.1 hE'
      have himg : Fin.init '' (E ∩ Fin.init ⁻¹' D₀) = D₀ := by
        ext x
        simp only [mem_image, mem_inter_iff, mem_preimage]
        constructor
        · rintro ⟨y, ⟨-, hyD⟩, rfl⟩; exact hyD
        · intro hxD; obtain ⟨y, hyE, hyx⟩ := hD₀E hxD; exact ⟨y, ⟨hyE, hyx.symm ▸ hxD⟩, hyx⟩
      rw [himg] at hinit
      rw [hinit] at hD₀ hD₀E
      have hEproj : Fin.init '' E ∈ 𝒞'.project.cells := by
        rw [CAD.project_cells]; exact mem_image_of_mem _ hE
      obtain ⟨x₀, hx₀D⟩ := 𝒟base.isCAD.nonempty_of_mem hD₀
      have hEF' : Fin.init '' E = F' :=
        𝒞'.project.isCAD.isPartition.pairwiseDisjoint.elim hEproj hF'
          (not_disjoint_iff.2 ⟨x₀, hD₀E hx₀D, hDF hx₀D⟩)
      have hE_stack : E ∈ snocStackCells F' (𝒞'.stackFun F') := by
        rw [← 𝒞'.cells_over_eq_snocStackCells hF']; exact ⟨hE, hEF'⟩
      rw [← range_snocStackCell] at hE_stack
      obtain ⟨idx, rfl⟩ := hE_stack
      rw [hinit, ← snocStackCell_restrict_eq hDF (𝒞'.stackFun F') idx]
      exact snocStackCell_mem D θ_D idx
    · intro hE'
      rw [← range_snocStackCell] at hE'
      obtain ⟨idx, rfl⟩ := hE'
      rw [snocStackCell_restrict_eq hDF (𝒞'.stackFun F') idx]
      have hcell_mem : snocStackCell F' (𝒞'.stackFun F') idx ∈ 𝒞'.cells := by
        rw [← CAD.stackCell_eq_snocStackCell]; exact 𝒞'.stackCell_mem hF' idx
      have hcell_init : Fin.init '' snocStackCell F' (𝒞'.stackFun F') idx = F' := by
        rw [← CAD.stackCell_eq_snocStackCell]; exact 𝒞'.image_init_stackCell hF' idx
      refine ⟨CAD.mem_restrict_cells.2
        ⟨snocStackCell F' (𝒞'.stackFun F') idx, hcell_mem, D, hD, hcell_init.symm ▸ hDF, rfl⟩, ?_⟩
      ext x
      simp only [mem_image, mem_inter_iff, mem_preimage]
      constructor
      · rintro ⟨y, ⟨-, hyD⟩, rfl⟩; exact hyD
      · intro hxD
        obtain ⟨y, hyE, hyx⟩ := (hcell_init.symm ▸ hDF) hxD
        exact ⟨y, ⟨hyE, hyx.symm ▸ hxD⟩, hyx⟩
  obtain ⟨hcount, hfun⟩ := 𝒟.stackFun_unique hD_proj hstrict hover
  change (𝒞'.restrict 𝒟base hbase).stackCount D = 𝒞'.stackCount F' at hcount
  refine ⟨hcount, fun idx ↦ ?_⟩
  rw [CAD.stackCell_eq_snocStackCell, CAD.stackCell_eq_snocStackCell,
    snocStackCell_eq_of_stackFun_eq hcount hfun idx]
  exact snocStackCell_restrict_eq hDF (𝒞'.stackFun F') (idx.cast (by omega))

/-! ### Iterated lifting from level `p` to level `n` -/

private def liftRestrictAux : {n : ℕ} → (𝒞' : CAD n) → {p : ℕ} → (hp : p ≤ n) →
    (𝒟p : CAD p) → (𝒞'.level p hp ≤ 𝒟p) → {𝒟 : CAD n // 𝒞' ≤ 𝒟}
  | 0, 𝒞', 0, _, 𝒟p, h𝒟 =>
      ⟨𝒟p, by simpa [CAD.level_self] using h𝒟⟩
  | n + 1, 𝒞', p, hp, 𝒟p, h𝒟 =>
      if h : p = n + 1 then
        ⟨h ▸ 𝒟p, by
          subst h
          simpa [CAD.level_self] using h𝒟⟩
      else
        let recRes := liftRestrictAux 𝒞'.project (by omega : p ≤ n) 𝒟p
          (by rwa [← CAD.level_project 𝒞' p (by omega)])
        ⟨𝒞'.restrict recRes.1 recRes.2, CAD.le_restrict 𝒞' recRes.1 recRes.2⟩

/-- Iteratively lift a finer level-`p` CAD `𝒟p` (with `𝒞'.level p hp ≤ 𝒟p`) up to `ℝⁿ` by
restricting `𝒞'` at every level above `p`. -/
def liftRestrict {n : ℕ} (𝒞' : CAD n) {p : ℕ} (hp : p ≤ n)
    (𝒟p : CAD p) (h𝒟 : 𝒞'.level p hp ≤ 𝒟p) : CAD n :=
  (liftRestrictAux 𝒞' hp 𝒟p h𝒟).1

/-- `liftRestrict` refines `𝒞'`. -/
theorem le_liftRestrict {n : ℕ} (𝒞' : CAD n) {p : ℕ} (hp : p ≤ n)
    (𝒟p : CAD p) (h𝒟 : 𝒞'.level p hp ≤ 𝒟p) :
    𝒞' ≤ liftRestrict 𝒞' hp 𝒟p h𝒟 :=
  (liftRestrictAux 𝒞' hp 𝒟p h𝒟).2

/-- At the top level `p = n`, `liftRestrict` returns `𝒟p`. -/
theorem liftRestrict_self {n : ℕ} (𝒞' : CAD n) (𝒟p : CAD n) (h𝒟 : 𝒞'.level n le_rfl ≤ 𝒟p) :
    liftRestrict 𝒞' le_rfl 𝒟p h𝒟 = 𝒟p := by
  cases n with
  | zero => rfl
  | succ m => simp [liftRestrict, liftRestrictAux]

/-- When `p ≤ n`, `liftRestrict` on `CAD (n + 1)` equals `𝒞'.restrict` applied to the recursive
lift on `𝒞'.project`. -/
theorem liftRestrict_succ_of_le {n : ℕ} (𝒞' : CAD (n + 1)) {p : ℕ} (hp : p ≤ n)
    (𝒟p : CAD p) (h𝒟 : 𝒞'.level p (by omega) ≤ 𝒟p) :
    liftRestrict 𝒞' (by omega) 𝒟p h𝒟 =
      𝒞'.restrict (liftRestrict 𝒞'.project hp 𝒟p (by rwa [← CAD.level_project 𝒞' p hp]))
        (le_liftRestrict 𝒞'.project hp 𝒟p _) := by
  have hne : p ≠ n + 1 := by omega
  simp [liftRestrict, liftRestrictAux, hne]

/-- Projecting `liftRestrict` by one coordinate commutes with `liftRestrict` when `p ≤ n`. -/
theorem project_liftRestrict {n : ℕ} (𝒞' : CAD (n + 1)) {p : ℕ} (hp : p ≤ n)
    (𝒟p : CAD p) (h𝒟 : 𝒞'.level p (by omega) ≤ 𝒟p) :
    (liftRestrict 𝒞' (by omega) 𝒟p h𝒟).project =
      liftRestrict 𝒞'.project hp 𝒟p (by rwa [← CAD.level_project 𝒞' p hp]) := by
  rw [liftRestrict_succ_of_le 𝒞' hp 𝒟p h𝒟]
  exact CAD.project_restrict _ _ _

/-- At level `k ≤ p`, `liftRestrict` agrees with `𝒟p.level k`. -/
theorem level_liftRestrict_of_le {n : ℕ} (𝒞' : CAD n) {p : ℕ} (hp : p ≤ n)
    (𝒟p : CAD p) (h𝒟 : 𝒞'.level p hp ≤ 𝒟p) {k : ℕ} (hk : k ≤ p) :
    (liftRestrict 𝒞' hp 𝒟p h𝒟).level k (by omega) = 𝒟p.level k hk := by
  induction n with
  | zero =>
    obtain rfl : p = 0 := by omega
    obtain rfl : k = 0 := by omega
    rw [liftRestrict_self]
  | succ m ih =>
    by_cases hpm : p = m + 1
    · subst hpm
      rw [liftRestrict_self]
    · rw [CAD.level_project _ k (by omega), project_liftRestrict 𝒞' (by omega) 𝒟p h𝒟]
      exact ih 𝒞'.project (by omega) _

/-- At level `k ≥ p`, `liftRestrict` agrees with `liftRestrict` of `𝒞'.level k`. -/
theorem level_liftRestrict_of_ge {n : ℕ} (𝒞' : CAD n) {p : ℕ} (hp : p ≤ n)
    (𝒟p : CAD p) (h𝒟 : 𝒞'.level p hp ≤ 𝒟p) {k : ℕ} (hpk : p ≤ k) (hkn : k ≤ n) :
    (liftRestrict 𝒞' hp 𝒟p h𝒟).level k hkn =
      liftRestrict (𝒞'.level k hkn) hpk 𝒟p (by rwa [CAD.level_level 𝒞' hkn hpk]) := by
  induction n with
  | zero =>
    obtain rfl : k = 0 := by omega
    obtain rfl : p = 0 := by omega
    rw [CAD.level_self, liftRestrict_self, liftRestrict_self]
  | succ m ih =>
    by_cases hkm : k = m + 1
    · subst hkm
      simp only [CAD.level_self]
    · rw [CAD.level_project _ k (by omega), project_liftRestrict 𝒞' (by omega) 𝒟p h𝒟]
      have heq := ih 𝒞'.project (by omega) (by rwa [← CAD.level_project 𝒞' p (by omega)])
        (by omega)
      rw [heq]
      congr 1
      exact (CAD.level_project 𝒞' k (by omega)).symm

/-- If `𝒞' ≤ 𝒞` and `𝒟p ≤ 𝒞.level p hp`, then `liftRestrict 𝒞' hp 𝒟p h𝒟 ≤ 𝒞`. -/
theorem liftRestrict_le {n : ℕ} {𝒞' 𝒞 : CAD n} {p : ℕ} (hp : p ≤ n)
    {𝒟p : CAD p} (h𝒟 : 𝒞'.level p hp ≤ 𝒟p)
    (h𝒞'𝒞 : 𝒞' ≤ 𝒞) (h𝒟𝒞 : 𝒟p ≤ 𝒞.level p hp) :
    liftRestrict 𝒞' hp 𝒟p h𝒟 ≤ 𝒞 := by
  induction n with
  | zero =>
    obtain rfl : p = 0 := by omega
    rw [liftRestrict_self]
    simpa [CAD.level_self] using h𝒟𝒞
  | succ m ih =>
    by_cases hpm : p = m + 1
    · subst hpm
      rw [liftRestrict_self]
      simpa [CAD.level_self] using h𝒟𝒞
    · rw [liftRestrict_succ_of_le 𝒞' (by omega) 𝒟p h𝒟]
      refine CAD.restrict_le _ h𝒞'𝒞 ?_
      exact ih (by omega) _ (CAD.project_mono h𝒞'𝒞) (by rwa [← CAD.level_project 𝒞 p (by omega)])

private theorem level_liftRestrict_succ_eq_restrict {n : ℕ} (𝒞' : CAD n) {p : ℕ} (hp : p ≤ n)
    (𝒟p : CAD p) (h𝒟 : 𝒞'.level p hp ≤ 𝒟p) {k : ℕ} (hpk : p ≤ k) (hk1 : k + 1 ≤ n) :
    ∃ hbase : (𝒞'.level (k + 1) hk1).project ≤ (liftRestrict 𝒞' hp 𝒟p h𝒟).level k (by omega),
      (liftRestrict 𝒞' hp 𝒟p h𝒟).level (k + 1) hk1 =
        (𝒞'.level (k + 1) hk1).restrict ((liftRestrict 𝒞' hp 𝒟p h𝒟).level k (by omega)) hbase := by
  have hbase : (𝒞'.level (k + 1) hk1).project ≤ (liftRestrict 𝒞' hp 𝒟p h𝒟).level k (by omega) := by
    rw [CAD.project_level_succ 𝒞' k hk1]
    exact CAD.level_mono (le_liftRestrict 𝒞' hp 𝒟p h𝒟) k (by omega)
  refine ⟨hbase, ?_⟩
  rw [level_liftRestrict_of_ge 𝒞' hp 𝒟p h𝒟 (by omega) hk1,
    liftRestrict_succ_of_le (𝒞'.level (k + 1) hk1) hpk 𝒟p _]
  have hproj_eq : liftRestrict (𝒞'.level (k + 1) hk1).project hpk 𝒟p
      (by
        rw [CAD.project_level_succ 𝒞' k hk1, CAD.level_level 𝒞' (by omega) hpk]
        exact h𝒟) = (liftRestrict 𝒞' hp 𝒟p h𝒟).level k (by omega) := by
    rw [level_liftRestrict_of_ge 𝒞' hp 𝒟p h𝒟 hpk (by omega)]
    congr 1
    exact CAD.project_level_succ 𝒞' k hk1
  ext E
  simp only [CAD.mem_restrict_cells]
  rw [hproj_eq]

/-- Above level `p`, restricting a cell `F'` to any subcell `D ⊆ F'` leaves its CAD subtree
unchanged and restricts every descendant cell by `projFirst k ⁻¹' D`. -/
theorem liftRestrict_subtreeFrom_and_cellFrom {n : ℕ} {S : Set (Fin n → ℝ)}
    (𝒞' : AdaptedCAD S) {p : ℕ} (hp : p ≤ n) (𝒟p : CAD p) (h𝒟 : 𝒞'.toCAD.level p hp ≤ 𝒟p)
    {k d : ℕ} (hkd : k + d = n) (hpk : p ≤ k)
    {D F' : Set (Fin k → ℝ)}
    (hD : D ∈ ((liftRestrict 𝒞'.toCAD hp 𝒟p h𝒟).level k (by omega)).cells)
    (hF' : F' ∈ (𝒞'.toCAD.level k (by omega)).cells) (hDF : D ⊆ F') :
    let 𝒟 : AdaptedCAD S :=
      ⟨liftRestrict 𝒞'.toCAD hp 𝒟p h𝒟, 𝒞'.adapted.of_le (le_liftRestrict 𝒞'.toCAD hp 𝒟p h𝒟)⟩
    𝒟.subtreeFrom hkd D = 𝒞'.subtreeFrom hkd F' ∧
    ∀ rest : List ℕ,
      𝒟.toCAD.cellFrom hkd D rest =
        (𝒞'.toCAD.cellFrom hkd F' rest).map (· ∩ projFirst k (by omega) ⁻¹' D) := by
  dsimp only
  let 𝒟 : AdaptedCAD S :=
    ⟨liftRestrict 𝒞'.toCAD hp 𝒟p h𝒟, 𝒞'.adapted.of_le (le_liftRestrict 𝒞'.toCAD hp 𝒟p h𝒟)⟩
  induction d generalizing k D F' with
  | zero =>
    obtain rfl : k = n := by omega
    constructor
    · rw [AdaptedCAD.subtreeFrom_zero, AdaptedCAD.subtreeFrom_zero]
      congr 1
      have hiff : D ⊆ S ↔ F' ⊆ S := by
        constructor
        · intro hDS
          have hF'𝒞 : F' ∈ 𝒞'.toCAD.cells := by simpa [CAD.level_self] using hF'
          rcases (CAD.isAdapted_iff_subset_or_disjoint.1 𝒞'.adapted) F' hF'𝒞 with hsub | hdisj
          · exact hsub
          · exfalso
            have hD𝒞 : D ∈ 𝒟.toCAD.cells := by simpa [CAD.level_self] using hD
            obtain ⟨x, hxD⟩ := 𝒟.toCAD.isCAD.nonempty_of_mem hD𝒞
            exact disjoint_left.1 hdisj (hDF hxD) (hDS hxD)
        · exact hDF.trans
      exact propext hiff ▸ rfl
    · intro rest
      cases rest with
      | nil =>
        rw [CAD.cellFrom_zero_nil, CAD.cellFrom_zero_nil]
        simp only [Option.map_some, Option.some.injEq]
        ext x
        simp only [mem_inter_iff, mem_preimage, projFirst_self]
        exact ⟨fun hx ↦ ⟨hDF hx, hx⟩, fun h ↦ h.2⟩
      | cons i r => rw [CAD.cellFrom_zero_cons, CAD.cellFrom_zero_cons]; rfl
  | succ d ih =>
    obtain ⟨hbase, hstep⟩ := level_liftRestrict_succ_eq_restrict 𝒞'.toCAD hp 𝒟p h𝒟 hpk (by omega)
    have hF'proj : F' ∈ (𝒞'.toCAD.level (k + 1) (by omega)).project.cells := by
      rwa [CAD.project_level_succ 𝒞'.toCAD k (by omega)]
    obtain ⟨hcount', hcell'⟩ :=
      CAD.restrict_stackCount_and_cell (𝒞'.toCAD.level (k + 1) (by omega))
        ((liftRestrict 𝒞'.toCAD hp 𝒟p h𝒟).level k (by omega)) hbase hD hF'proj hDF
    have hcount : ((liftRestrict 𝒞'.toCAD hp 𝒟p h𝒟).level (k + 1) (by omega)).stackCount D =
        (𝒞'.toCAD.level (k + 1) (by omega)).stackCount F' := by
      rw [hstep]
      exact hcount'
    have hcell :
        ∀ j : Fin (2 * ((liftRestrict 𝒞'.toCAD hp 𝒟p h𝒟).level (k + 1)
          (by omega)).stackCount D + 1),
        ((liftRestrict 𝒞'.toCAD hp 𝒟p h𝒟).level (k + 1) (by omega)).stackCell D j =
          (𝒞'.toCAD.level (k + 1) (by omega)).stackCell F' (j.cast (by omega)) ∩
            Fin.init ⁻¹' D := by
      intro j
      rw [CAD.stackCell_eq_of_eq hstep D j.val j.isLt, hcell']
      rfl
    have hDproj :
        D ∈ ((liftRestrict 𝒞'.toCAD hp 𝒟p h𝒟).level (k + 1) (by omega)).project.cells := by
      rwa [CAD.project_level_succ (liftRestrict 𝒞'.toCAD hp 𝒟p h𝒟) k (by omega)]
    constructor
    · rw [AdaptedCAD.subtreeFrom_succ, AdaptedCAD.subtreeFrom_succ]
      dsimp only [𝒟]
      refine CADTree.node_eq_of_eq hcount fun j ↦ ?_
      have hDj : ((liftRestrict 𝒞'.toCAD hp 𝒟p h𝒟).level (k + 1) (by omega)).stackCell D j ∈
          ((liftRestrict 𝒞'.toCAD hp 𝒟p h𝒟).level (k + 1) (by omega)).cells :=
        ((liftRestrict 𝒞'.toCAD hp 𝒟p h𝒟).level (k + 1) (by omega)).stackCell_mem hDproj j
      have hFj : (𝒞'.toCAD.level (k + 1) (by omega)).stackCell F' (j.cast (by omega)) ∈
          (𝒞'.toCAD.level (k + 1) (by omega)).cells :=
        (𝒞'.toCAD.level (k + 1) (by omega)).stackCell_mem hF'proj (j.cast (by omega))
      have hsub : ((liftRestrict 𝒞'.toCAD hp 𝒟p h𝒟).level (k + 1) (by omega)).stackCell D j ⊆
          (𝒞'.toCAD.level (k + 1) (by omega)).stackCell F' (j.cast (by omega)) := by
        rw [hcell j]; exact inter_subset_left
      exact (ih (by omega) (by omega) hDj hFj hsub).1
    · intro rest
      cases rest with
      | nil => rw [CAD.cellFrom_succ_nil, CAD.cellFrom_succ_nil]; rfl
      | cons i r =>
        rw [CAD.cellFrom_succ_cons, CAD.cellFrom_succ_cons]
        split_ifs with h1 h2 h2
        · have hDj : ((liftRestrict 𝒞'.toCAD hp 𝒟p h𝒟).level (k + 1) (by omega)).stackCell D
              ⟨i - 1, by omega⟩ ∈
              ((liftRestrict 𝒞'.toCAD hp 𝒟p h𝒟).level (k + 1) (by omega)).cells :=
            ((liftRestrict 𝒞'.toCAD hp 𝒟p h𝒟).level (k + 1) (by omega)).stackCell_mem hDproj _
          have hFj : (𝒞'.toCAD.level (k + 1) (by omega)).stackCell F' ⟨i - 1, by omega⟩ ∈
              (𝒞'.toCAD.level (k + 1) (by omega)).cells :=
            (𝒞'.toCAD.level (k + 1) (by omega)).stackCell_mem hF'proj ⟨i - 1, by omega⟩
          have hsub : ((liftRestrict 𝒞'.toCAD hp 𝒟p h𝒟).level (k + 1) (by omega)).stackCell D
              ⟨i - 1, by omega⟩ ⊆
              (𝒞'.toCAD.level (k + 1) (by omega)).stackCell F' ⟨i - 1, by omega⟩ := by
            have hc := hcell ⟨i - 1, by omega⟩
            simpa using hc ▸ (inter_subset_left :
              (𝒞'.toCAD.level (k + 1) (by omega)).stackCell F' ⟨i - 1, by omega⟩ ∩
                Fin.init ⁻¹' D ⊆ _)
          have hih := (ih (by omega) (by omega) hDj hFj hsub).2 r
          rw [hih]
          cases hopt : 𝒞'.toCAD.cellFrom (k := k + 1) (d := d) (by omega)
              ((𝒞'.toCAD.level (k + 1) (by omega)).stackCell F' ⟨i - 1, by omega⟩) r with
          | none => simp
          | some E' =>
            simp only [Option.map_some, Option.some.injEq]
            have hE'proj := (𝒞'.toCAD.cellFrom_spec (by omega) hFj hopt).2
            have hc := hcell ⟨i - 1, by omega⟩
            have hcast : ((⟨i - 1, by omega⟩ :
                Fin (2 * ((liftRestrict 𝒞'.toCAD hp 𝒟p h𝒟).level (k + 1)
                  (by omega)).stackCount D + 1)).cast (by omega)) =
                (⟨i - 1, by omega⟩ :
                  Fin (2 * (𝒞'.toCAD.level (k + 1) (by omega)).stackCount F' + 1)) :=
              Fin.ext rfl
            rw [hcast] at hc
            rw [hc]
            ext x
            simp only [mem_inter_iff, mem_preimage, init_projFirst_succ]
            constructor
            · rintro ⟨hxE', -, hxD⟩
              exact ⟨hxE', hxD⟩
            · rintro ⟨hxE', hxD⟩
              refine ⟨hxE', ?_, hxD⟩
              rw [← hE'proj]
              exact mem_image_of_mem _ hxE'
        · omega
        · omega
        · simp

/-! ### Inserting one section into a stack -/

/-- Insert a section function `g` at position `j₀` into an existing stack `θ'`. -/
def insertFun {k : ℕ} {α : Type*} (θ' : Fin k → α → ℝ) (j₀ : Fin (k + 1))
    (g : α → ℝ) : Fin (k + 1) → α → ℝ :=
  fun i ↦
    if hlt : i.val < j₀.val then θ' ⟨i.val, by omega⟩
    else if heq : i.val = j₀.val then g
    else θ' ⟨i.val - 1, by omega⟩

/-- Removing position `j₀` from `insertFun θ' j₀ g` recovers `θ'`. -/
theorem insertFun_succAbove {k : ℕ} {α : Type*} (θ' : Fin k → α → ℝ)
    (j₀ : Fin (k + 1)) (g : α → ℝ) (i : Fin k) :
    insertFun θ' j₀ g (j₀.succAbove i) = θ' i := by
  unfold insertFun
  by_cases hi : i.castSucc < j₀
  · rw [Fin.succAbove_of_castSucc_lt j₀ i hi]
    have hlt : i.castSucc.val < j₀.val := Fin.lt_def.1 hi
    simp only [hlt, ↓reduceDIte]
    rfl
  · have hle : j₀ ≤ i.castSucc := not_lt.1 hi
    rw [Fin.succAbove_of_le_castSucc j₀ i hle]
    have hnotlt : ¬ (i.succ.val < j₀.val) := by
      rw [Fin.le_def] at hle; simp at hle ⊢; omega
    have hne : i.succ.val ≠ j₀.val := by
      rw [Fin.le_def] at hle; simp at hle ⊢; omega
    simp only [hnotlt, hne, ↓reduceDIte]
    rfl

/-- Evaluating `insertFun θ' j₀ g` at `j₀` returns `g`. -/
theorem insertFun_self {k : ℕ} {α : Type*} (θ' : Fin k → α → ℝ)
    (j₀ : Fin (k + 1)) (g : α → ℝ) :
    insertFun θ' j₀ g j₀ = g := by
  simp [insertFun]

/-- Evaluating `insertFun θ' j₀ g` at `i < j₀`. -/
theorem insertFun_of_lt {k : ℕ} {α : Type*} (θ' : Fin k → α → ℝ)
    (j₀ : Fin (k + 1)) (g : α → ℝ) {i : Fin (k + 1)} (hi : i < j₀) :
    insertFun θ' j₀ g i = θ' ⟨i.val, by rw [Fin.lt_def] at hi; omega⟩ := by
  have hlt : i.val < j₀.val := Fin.lt_def.1 hi
  simp [insertFun, hlt]

/-- Evaluating `insertFun θ' j₀ g` at `j₀ < i`. -/
theorem insertFun_of_gt {k : ℕ} {α : Type*} (θ' : Fin k → α → ℝ)
    (j₀ : Fin (k + 1)) (g : α → ℝ) {i : Fin (k + 1)} (hi : j₀ < i) :
    insertFun θ' j₀ g i = θ' ⟨i.val - 1, by rw [Fin.lt_def] at hi; omega⟩ := by
  have h1 : ¬ (i.val < j₀.val) := by rw [Fin.lt_def] at hi; omega
  have h2 : i.val ≠ j₀.val := by rw [Fin.lt_def] at hi; omega
  simp [insertFun, h1, h2]

/-- Inserting a continuous semialgebraic section `g` strictly inside sector `j₀` of `θ'` produces
a valid semialgebraic stack. -/
theorem isSnocSemialgebraicStack_insertFun {m k : ℕ} {B : Set (Fin m → ℝ)}
    {θ' : Fin k → B → ℝ} (hθ' : IsSnocSemialgebraicStack B θ')
    (j₀ : Fin (k + 1)) {g : B → ℝ}
    (hg_cont : Continuous g)
    (hg_sec : TauCeti.IsSemialgebraic (snocSection B (fun _ : Fin 1 ↦ g) 0))
    (hg_below : TauCeti.IsSemialgebraic (snocSector B (fun _ : Fin 1 ↦ g) 0))
    (hg_above : TauCeti.IsSemialgebraic (snocSector B (fun _ : Fin 1 ↦ g) 1))
    (hlo : ∀ (r : Fin k) (x : B), r.castSucc < j₀ → θ' r x < g x)
    (hhi : ∀ (r : Fin k) (x : B), j₀ ≤ r.castSucc → g x < θ' r x) :
    IsSnocSemialgebraicStack B (insertFun θ' j₀ g) := by
  have hstrict : ∀ x, StrictMono fun i ↦ insertFun θ' j₀ g i x := by
    intro x a b hab
    dsimp only
    rcases lt_trichotomy a j₀ with ha | ha | ha <;>
      rcases lt_trichotomy b j₀ with hb | hb | hb
    · rw [insertFun_of_lt _ _ _ ha, insertFun_of_lt _ _ _ hb]
      exact hθ'.strictMono x (by rw [Fin.lt_def] at hab ⊢; simpa using hab)
    · rw [hb, insertFun_of_lt _ _ _ ha, insertFun_self]
      exact hlo ⟨a.val, by rw [Fin.lt_def] at ha; omega⟩ x
        (by rw [Fin.lt_def] at ha ⊢; simpa using ha)
    · rw [insertFun_of_lt _ _ _ ha, insertFun_of_gt _ _ _ hb]
      exact hθ'.strictMono x (by
        rw [Fin.lt_def] at ha hb ⊢; change a.val < b.val - 1; omega)
    · rw [ha] at hab; exact absurd (hab.trans hb) (lt_irrefl _)
    · rw [ha, hb] at hab; exact absurd hab (lt_irrefl _)
    · rw [ha, insertFun_self, insertFun_of_gt _ _ _ hb]
      exact hhi ⟨b.val - 1, by rw [Fin.lt_def] at hb; omega⟩ x (by
        rw [Fin.le_def]; rw [Fin.lt_def] at hb; change j₀.val ≤ b.val - 1; omega)
    · exact absurd (ha.trans (hab.trans hb)) (lt_irrefl _)
    · rw [hb] at hab; exact absurd (ha.trans hab) (lt_irrefl _)
    · rw [insertFun_of_gt _ _ _ ha, insertFun_of_gt _ _ _ hb]
      exact hθ'.strictMono x (by
        rw [Fin.lt_def] at ha hb hab ⊢; change a.val - 1 < b.val - 1; omega)
  have hcomp : (fun i ↦ insertFun θ' j₀ g (j₀.succAbove i)) = θ' :=
    funext fun i ↦ insertFun_succAbove θ' j₀ g i
  refine ⟨fun i ↦ ?_, hstrict, fun i ↦ ?_, fun j ↦ ?_⟩
  · rcases lt_trichotomy i j₀ with hi | hi | hi
    · rw [insertFun_of_lt _ _ _ hi]; exact hθ'.continuous _
    · rw [hi, insertFun_self]; exact hg_cont
    · rw [insertFun_of_gt _ _ _ hi]; exact hθ'.continuous _
  · rcases lt_trichotomy i j₀ with hi | hi | hi
    · have hsec : snocSection B (insertFun θ' j₀ g) i =
          snocSection B θ' ⟨i.val, by rw [Fin.lt_def] at hi; omega⟩ := by
        ext y; simp [mem_snocSection, insertFun_of_lt _ _ _ hi]
      rw [hsec]; exact hθ'.isSemialgebraic_section _
    · have hsec : snocSection B (insertFun θ' j₀ g) i =
          snocSection B (fun _ : Fin 1 ↦ g) 0 := by
        ext y; simp [mem_snocSection, hi, insertFun_self]
      rw [hsec]; exact hg_sec
    · have hsec : snocSection B (insertFun θ' j₀ g) i =
          snocSection B θ' ⟨i.val - 1, by rw [Fin.lt_def] at hi; omega⟩ := by
        ext y; simp [mem_snocSection, insertFun_of_gt _ _ _ hi]
      rw [hsec]; exact hθ'.isSemialgebraic_section _
  · by_cases hlt : j < j₀.castSucc
    · have hj : (⟨j.val, by rw [Fin.lt_def] at hlt; simp at hlt; omega⟩ : Fin (k + 1)) < j₀ := by
        rw [Fin.lt_def] at hlt ⊢; simpa using hlt
      have heq := snocSector_succAbove_of_lt hstrict j₀ ⟨j.val, by omega⟩ hj
      rw [hcomp] at heq
      have hcast : (⟨j.val, by omega⟩ : Fin (k + 1)).castSucc = j := Fin.ext rfl
      rw [hcast] at heq
      rw [← heq]
      exact hθ'.isSemialgebraic_sector _
    · by_cases hgt : j₀.succ < j
      · have hj : j₀ <
            (⟨j.val - 1, by rw [Fin.lt_def] at hgt; simp at hgt; omega⟩ : Fin (k + 1)) := by
          rw [Fin.lt_def] at hgt ⊢; simp at hgt ⊢; omega
        have heq := snocSector_succAbove_of_gt hstrict j₀
          ⟨j.val - 1, by rw [Fin.lt_def] at hgt; simp at hgt; omega⟩ hj
        rw [hcomp] at heq
        have hcast :
            (⟨j.val - 1, by rw [Fin.lt_def] at hgt; simp at hgt; omega⟩ : Fin (k + 1)).succ =
              j := by
          rw [Fin.lt_def] at hgt; simp at hgt; exact Fin.ext (by simp; omega)
        rw [hcast] at heq
        rw [← heq]
        exact hθ'.isSemialgebraic_sector _
      · have hcases : j = j₀.castSucc ∨ j = j₀.succ := by
          rw [not_lt, Fin.le_def] at hlt hgt
          simp at hlt hgt
          rcases (show j.val = j₀.val ∨ j.val = j₀.val + 1 by omega) with h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Fin.ext h)
        rcases hcases with rfl | rfl
        · have heq : snocSector B (insertFun θ' j₀ g) j₀.castSucc =
              snocSector B θ' j₀ ∩ snocSector B (fun _ : Fin 1 ↦ g) 0 := by
            ext y
            simp only [mem_inter_iff, mem_snocSector]
            constructor
            · rintro ⟨hyB, h1, h2⟩
              refine ⟨⟨hyB, fun r hr ↦ ?_, fun r hr ↦ ?_⟩,
                ⟨hyB, fun r hr ↦ absurd hr (by rw [Fin.lt_def]; simp), fun r _ ↦ ?_⟩⟩
              · have := h1 r.castSucc (Fin.castSucc_lt_castSucc_iff.2 hr)
                rwa [insertFun_of_lt _ _ _ hr] at this
              · have := h2 r.succ (by rw [Fin.le_def] at hr ⊢; simp at hr ⊢; omega)
                have hgt' : j₀ < r.succ := by
                  rw [Fin.lt_def]; rw [Fin.le_def] at hr; simp at hr ⊢; omega
                rw [insertFun_of_gt _ _ _ hgt'] at this
                simpa using this
              · have := h2 j₀ le_rfl
                rwa [insertFun_self] at this
            · rintro ⟨⟨hyB, h1, h2⟩, ⟨_, _, hltg⟩⟩
              refine ⟨hyB, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
              · have hi' : i < j₀ := Fin.castSucc_lt_castSucc_iff.1 hi
                rw [insertFun_of_lt _ _ _ hi']
                exact h1 ⟨i.val, by rw [Fin.lt_def] at hi'; omega⟩
                  (by rw [Fin.lt_def] at hi' ⊢; simpa using hi')
              · by_cases hij : i = j₀
                · subst hij
                  rw [insertFun_self]
                  exact hltg 0 le_rfl
                · have hgt' : j₀ < i :=
                    lt_of_le_of_ne (Fin.castSucc_le_castSucc_iff.1 hi) (Ne.symm hij)
                  rw [insertFun_of_gt _ _ _ hgt']
                  exact h2 ⟨i.val - 1, by rw [Fin.lt_def] at hgt'; omega⟩ (by
                    rw [Fin.le_def]; rw [Fin.lt_def] at hgt'; change j₀.val ≤ i.val - 1; omega)
          rw [heq]
          exact (hθ'.isSemialgebraic_sector j₀).inter hg_below
        · have heq : snocSector B (insertFun θ' j₀ g) j₀.succ =
              snocSector B θ' j₀ ∩ snocSector B (fun _ : Fin 1 ↦ g) 1 := by
            ext y
            simp only [mem_inter_iff, mem_snocSector]
            constructor
            · rintro ⟨hyB, h1, h2⟩
              refine ⟨⟨hyB, fun r hr ↦ ?_, fun r hr ↦ ?_⟩,
                ⟨hyB, fun r _ ↦ ?_, fun r hr ↦ ?_⟩⟩
              · have := h1 r.castSucc (by rw [Fin.lt_def] at hr ⊢; simp at hr ⊢; omega)
                rwa [insertFun_of_lt _ _ _ hr] at this
              · have hgt' : j₀ < r.succ := by
                  rw [Fin.lt_def]; rw [Fin.le_def] at hr; simp at hr ⊢; omega
                have := h2 r.succ (by rw [Fin.le_def] at hr ⊢; simp at hr ⊢; omega)
                rw [insertFun_of_gt _ _ _ hgt'] at this
                simpa using this
              · have := h1 j₀ (Fin.castSucc_lt_succ)
                rwa [insertFun_self] at this
              · exfalso
                rw [Fin.le_def] at hr
                have hr0 : r = 0 := Fin.eq_zero r
                subst hr0
                simp at hr
            · rintro ⟨⟨hyB, h1, h2⟩, ⟨_, hgtg, _⟩⟩
              refine ⟨hyB, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
              · by_cases hij : i = j₀
                · subst hij
                  rw [insertFun_self]
                  exact hgtg 0 (by decide)
                · have hi' : i < j₀ := by
                    rw [Fin.lt_def] at hi ⊢; simp at hi
                    have : i.val ≠ j₀.val := fun h ↦ hij (Fin.ext h)
                    omega
                  rw [insertFun_of_lt _ _ _ hi']
                  exact h1 ⟨i.val, by rw [Fin.lt_def] at hi'; omega⟩
                    (by rw [Fin.lt_def] at hi' ⊢; simpa using hi')
              · have hgt' : j₀ < i := by
                  rw [Fin.le_def] at hi; rw [Fin.lt_def]; simp at hi; omega
                rw [insertFun_of_gt _ _ _ hgt']
                exact h2 ⟨i.val - 1, by rw [Fin.lt_def] at hgt'; omega⟩ (by
                  rw [Fin.le_def]; rw [Fin.lt_def] at hgt'; change j₀.val ≤ i.val - 1; omega)
          rw [heq]
          exact (hθ'.isSemialgebraic_sector j₀).inter hg_above

/-- How `snocStackCell` relates `insertFun θ' j₀ g` to `θ'`: cells strictly before `2 * j₀` stay
unchanged, cells strictly after `2 * j₀` shift by `+2`, and the three cells at `2 * j₀, 2 * j₀ + 1,
2 * j₀ + 2` partition sector `j₀` of `θ'`. -/
theorem snocStackCell_insertFun_eq {m k : ℕ} {B : Set (Fin m → ℝ)}
    {θ' : Fin k → B → ℝ} {j₀ : Fin (k + 1)} {g : B → ℝ}
    (hstrict : ∀ x, StrictMono fun i ↦ insertFun θ' j₀ g i x) :
    (∀ idx : Fin (2 * k + 1), idx.val < 2 * j₀.val →
      snocStackCell B (insertFun θ' j₀ g) ⟨idx.val, by omega⟩ = snocStackCell B θ' idx) ∧
    (∀ idx : Fin (2 * k + 1), 2 * j₀.val < idx.val →
      snocStackCell B (insertFun θ' j₀ g) ⟨idx.val + 2, by omega⟩ = snocStackCell B θ' idx) ∧
    snocStackCell B (insertFun θ' j₀ g) ⟨2 * j₀.val, by omega⟩ ∪
      snocStackCell B (insertFun θ' j₀ g) ⟨2 * j₀.val + 1, by omega⟩ ∪
      snocStackCell B (insertFun θ' j₀ g) ⟨2 * j₀.val + 2, by omega⟩ =
      snocStackCell B θ' ⟨2 * j₀.val, by omega⟩ := by
  have hcomp : (fun i ↦ insertFun θ' j₀ g (j₀.succAbove i)) = θ' :=
    funext fun i ↦ insertFun_succAbove θ' j₀ g i
  refine ⟨fun idx hlt ↦ ?_, fun idx hgt ↦ ?_, ?_⟩
  · by_cases hev : idx.val % 2 = 0
    · rw [snocStackCell_of_even B (insertFun θ' j₀ g) ⟨idx.val, by omega⟩ hev,
        snocStackCell_of_even B θ' idx hev]
      have hjlt : (⟨idx.val / 2, by omega⟩ : Fin (k + 1)) < j₀ := by
        rw [Fin.lt_def]; change idx.val / 2 < j₀.val; omega
      have hsec := snocSector_succAbove_of_lt hstrict j₀ ⟨idx.val / 2, by omega⟩ hjlt
      rw [hcomp] at hsec
      exact hsec.symm
    · rw [snocStackCell_of_odd B (insertFun θ' j₀ g) ⟨idx.val, by omega⟩ hev,
        snocStackCell_of_odd B θ' idx hev]
      have hilt : (⟨idx.val / 2, by omega⟩ : Fin (k + 1)) < j₀ := by
        rw [Fin.lt_def]; change idx.val / 2 < j₀.val; omega
      ext y
      simp only [mem_snocSection, insertFun_of_lt _ _ _ hilt]
  · by_cases hev : idx.val % 2 = 0
    · rw [snocStackCell_of_even B (insertFun θ' j₀ g) ⟨idx.val + 2, by omega⟩
          (by dsimp only; omega), snocStackCell_of_even B θ' idx hev]
      have hjgt : j₀ < (⟨idx.val / 2, by omega⟩ : Fin (k + 1)) := by
        rw [Fin.lt_def]; change j₀.val < idx.val / 2; omega
      have hsec := snocSector_succAbove_of_gt hstrict j₀ ⟨idx.val / 2, by omega⟩ hjgt
      rw [hcomp] at hsec
      rw [hsec]
      congr 1; ext; dsimp only [Fin.val_succ]; omega
    · rw [snocStackCell_of_odd B (insertFun θ' j₀ g) ⟨idx.val + 2, by omega⟩
          (by dsimp only; omega), snocStackCell_of_odd B θ' idx hev]
      have higt : j₀ < (⟨(idx.val + 2) / 2, by omega⟩ : Fin (k + 1)) := by
        rw [Fin.lt_def]; change j₀.val < (idx.val + 2) / 2; omega
      ext y
      simp only [mem_snocSection, insertFun_of_gt _ _ _ higt]
      refine exists_congr fun hy ↦ ?_
      have hidx : (⟨(idx.val + 2) / 2 - 1, by omega⟩ : Fin k) = ⟨idx.val / 2, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hidx]
  · have h1 := snocStackCell_even B (insertFun θ' j₀ g) j₀.castSucc
    have h2 := snocStackCell_odd B (insertFun θ' j₀ g) j₀
    have h3 := snocStackCell_even B (insertFun θ' j₀ g) j₀.succ
    have h4 := snocStackCell_even B θ' j₀
    have he1 : (⟨2 * j₀.val, by omega⟩ : Fin (2 * (k + 1) + 1)) = ⟨2 * j₀.castSucc.val, by omega⟩ :=
      Fin.ext rfl
    have he3 : (⟨2 * j₀.val + 2, by omega⟩ : Fin (2 * (k + 1) + 1)) = ⟨2 * j₀.succ.val, by omega⟩ :=
      Fin.ext (by simp; omega)
    rw [he1, h1, h2, he3, h3, h4]
    have hmerge := snocSector_succAbove_self hstrict j₀
    rw [hcomp] at hmerge
    exact hmerge.symm

/-! ### Walking a single-level reduction rule up from level `q` to level `0` -/

/-- Off-path equality above `q`: if `𝒟` agrees with `𝒞'` up to level `q` and agrees with `𝒞'` on
every level-`q` cell `C ≠ B`, then `𝒟` and `𝒞'` have identical subtrees and cells below every
ancestor cell that does not lie above `B`. -/
theorem offPath_eq_of_level_eq {n : ℕ} {S : Set (Fin n → ℝ)}
    {𝒟 𝒞' : AdaptedCAD S} {q : ℕ} (hq : q < n)
    {B : Set (Fin q → ℝ)}
    (hlev : ∀ (k : ℕ) (hk : k ≤ q), 𝒟.toCAD.level k (by omega) = 𝒞'.toCAD.level k (by omega))
    (hoff : ∀ C ∈ (𝒞'.toCAD.level q (by omega)).cells, C ≠ B →
      𝒟.subtreeFrom (k := q) (d := n - q) (by omega) C =
        𝒞'.subtreeFrom (k := q) (d := n - q) (by omega) C ∧
      ∀ rest, 𝒟.toCAD.cellFrom (k := q) (d := n - q) (by omega) C rest =
        𝒞'.toCAD.cellFrom (k := q) (d := n - q) (by omega) C rest)
    {k r : ℕ} (hkr : k + r = q) {C : Set (Fin k → ℝ)}
    (hC : C ∈ (𝒞'.toCAD.level k (by omega)).cells)
    (hne : projFirst k (by omega) '' B ≠ C) :
    𝒟.subtreeFrom (k := k) (d := n - k) (by omega) C =
      𝒞'.subtreeFrom (k := k) (d := n - k) (by omega) C ∧
    ∀ rest, 𝒟.toCAD.cellFrom (k := k) (d := n - k) (by omega) C rest =
      𝒞'.toCAD.cellFrom (k := k) (d := n - k) (by omega) C rest := by
  induction r generalizing k C with
  | zero =>
    obtain rfl : k = q := by omega
    have hCB : C ≠ B := by
      intro h; apply hne
      have hid : projFirst k le_rfl = id := funext projFirst_self
      rw [h, hid, image_id]
    exact hoff C hC hCB
  | succ r ih =>
    have hstep : 𝒟.toCAD.level (k + 1) (by omega) = 𝒞'.toCAD.level (k + 1) (by omega) :=
      hlev (k + 1) (by omega)
    have hcnt_eq : (𝒟.toCAD.level (k + 1) (by omega)).stackCount C =
        (𝒞'.toCAD.level (k + 1) (by omega)).stackCount C := by rw [hstep]
    have hCproj : C ∈ (𝒞'.toCAD.level (k + 1) (by omega)).project.cells := by
      rwa [CAD.project_level_succ 𝒞'.toCAD k (by omega)]
    have hchild_ne : ∀ j : Fin (2 * (𝒞'.toCAD.level (k + 1) (by omega)).stackCount C + 1),
        projFirst (k + 1) (by omega) '' B ≠
          (𝒞'.toCAD.level (k + 1) (by omega)).stackCell C j := by
      intro j hEq
      apply hne
      have himg : projFirst k (by omega) '' B =
          Fin.init '' (projFirst (k + 1) (by omega) '' B) := by
        rw [image_image]
        congr 1
        funext x
        exact (init_projFirst_succ (by omega) x).symm
      rw [himg, hEq]
      exact (𝒞'.toCAD.level (k + 1) (by omega)).image_init_stackCell hCproj j
    have hdn : n - k = (n - (k + 1)) + 1 := by omega
    have hsub_ih : ∀ j : Fin (2 * (𝒞'.toCAD.level (k + 1) (by omega)).stackCount C + 1),
        𝒟.subtreeFrom (k := k + 1) (d := n - (k + 1)) (by omega)
            ((𝒞'.toCAD.level (k + 1) (by omega)).stackCell C j) =
          𝒞'.subtreeFrom (k := k + 1) (d := n - (k + 1)) (by omega)
            ((𝒞'.toCAD.level (k + 1) (by omega)).stackCell C j) ∧
        ∀ rest,
          𝒟.toCAD.cellFrom (k := k + 1) (d := n - (k + 1)) (by omega)
              ((𝒞'.toCAD.level (k + 1) (by omega)).stackCell C j) rest =
            𝒞'.toCAD.cellFrom (k := k + 1) (d := n - (k + 1)) (by omega)
              ((𝒞'.toCAD.level (k + 1) (by omega)).stackCell C j) rest := fun j ↦
      ih (by omega) ((𝒞'.toCAD.level (k + 1) (by omega)).stackCell_mem hCproj j) (hchild_ne j)
    constructor
    · have heq_tree : ∀ (d₁ : ℕ) (hd₁ : k + d₁ = n) (hdeq : d₁ = (n - (k + 1)) + 1),
          𝒟.subtreeFrom hd₁ C = 𝒞'.subtreeFrom hd₁ C := by
        rintro _ hd₁ rfl
        rw [AdaptedCAD.subtreeFrom_succ, AdaptedCAD.subtreeFrom_succ]
        refine CADTree.node_eq_of_eq hcnt_eq fun j ↦ ?_
        rw [CAD.stackCell_eq_of_eq hstep C j.val j.isLt]
        exact (hsub_ih (j.cast (by omega))).1
      exact heq_tree (n - k) (by omega) hdn
    · intro rest
      have heq_cell : ∀ (d₁ : ℕ) (hd₁ : k + d₁ = n) (hdeq : d₁ = (n - (k + 1)) + 1),
          𝒟.toCAD.cellFrom hd₁ C rest = 𝒞'.toCAD.cellFrom hd₁ C rest := by
        rintro _ hd₁ rfl
        cases rest with
        | nil => rw [CAD.cellFrom_succ_nil, CAD.cellFrom_succ_nil]
        | cons i r' =>
          rw [CAD.cellFrom_succ_cons, CAD.cellFrom_succ_cons]
          split_ifs with h1 h2 h2
          · rw [CAD.stackCell_eq_of_eq hstep C (i - 1) (by omega)]
            exact (hsub_ih ⟨i - 1, by omega⟩).2 r'
          · omega
          · omega
          · rfl
      exact heq_cell (n - k) (by omega) hdn

/-- On-path induction walking up from level `q` to level `0` along the cell index `J` of `B`. -/
theorem onPath_rule_of_level_eq {n : ℕ} {S : Set (Fin n → ℝ)}
    {𝒟 𝒞' : AdaptedCAD S} {q : ℕ} (hq : q < n)
    {B : Set (Fin q → ℝ)} (a : ℕ)
    (hlev : ∀ (k : ℕ) (hk : k ≤ q), 𝒟.toCAD.level k (by omega) = 𝒞'.toCAD.level k (by omega))
    (hoff : ∀ C ∈ (𝒞'.toCAD.level q (by omega)).cells, C ≠ B →
      𝒟.subtreeFrom (k := q) (d := n - q) (by omega) C =
        𝒞'.subtreeFrom (k := q) (d := n - q) (by omega) C ∧
      ∀ rest, 𝒟.toCAD.cellFrom (k := q) (d := n - q) (by omega) C rest =
        𝒞'.toCAD.cellFrom (k := q) (d := n - q) (by omega) C rest)
    (hB_rule : IsTreeRedRule (𝒟.subtreeFrom (k := q) (d := n - q) (by omega) B) [a])
    (hB_red : (𝒟.subtreeFrom (k := q) (d := n - q) (by omega) B).reduce [a] =
      𝒞'.subtreeFrom (k := q) (d := n - q) (by omega) B)
    (hB_sub : ∀ rest E𝒟,
      𝒟.toCAD.cellFrom (k := q) (d := n - q) (by omega) B rest = some E𝒟 →
      ∃ E', 𝒞'.toCAD.cellFrom (k := q) (d := n - q) (by omega) B (psiMap [a] rest) = some E' ∧
        E𝒟 ⊆ E')
    {k r : ℕ} (hkr : k + r = q) {C : Set (Fin k → ℝ)}
    (hC : C ∈ (𝒞'.toCAD.level k (by omega)).cells)
    {J : List ℕ}
    (hJ : (𝒞'.toCAD.level q (by omega)).cellFrom hkr C J = some B) :
    IsTreeRedRule (𝒟.subtreeFrom (k := k) (d := n - k) (by omega) C) (J ++ [a]) ∧
    (𝒟.subtreeFrom (k := k) (d := n - k) (by omega) C).reduce (J ++ [a]) =
      𝒞'.subtreeFrom (k := k) (d := n - k) (by omega) C ∧
    ∀ rest E𝒟,
      𝒟.toCAD.cellFrom (k := k) (d := n - k) (by omega) C rest = some E𝒟 →
      ∃ E', 𝒞'.toCAD.cellFrom (k := k) (d := n - k) (by omega) C (psiMap (J ++ [a]) rest) =
        some E' ∧ E𝒟 ⊆ E' := by
  induction r generalizing k C J with
  | zero =>
    obtain rfl : k = q := by omega
    cases J with
    | nil =>
      rw [CAD.cellFrom_zero_nil] at hJ
      simp only [Option.some.injEq] at hJ
      subst hJ
      simpa using ⟨hB_rule, hB_red, hB_sub⟩
    | cons i r' => rw [CAD.cellFrom_zero_cons] at hJ; cases hJ
  | succ r ih =>
    cases J with
    | nil => rw [CAD.cellFrom_succ_nil] at hJ; cases hJ
    | cons j₀ J' =>
      have hlev_q : (𝒞'.toCAD.level q (by omega)).level (k + 1) (by omega) =
          𝒞'.toCAD.level (k + 1) (by omega) :=
        CAD.level_level 𝒞'.toCAD (by omega) (by omega)
      rw [CAD.cellFrom_succ_cons] at hJ
      split_ifs at hJ with hj₀_raw
      have hj₀ : 1 ≤ j₀ ∧ j₀ ≤ 2 * (𝒞'.toCAD.level (k + 1) (by omega)).stackCount C + 1 := by
        rwa [hlev_q] at hj₀_raw
      have hJ' : (𝒞'.toCAD.level q (by omega)).cellFrom (k := k + 1) (d := r) (by omega)
          ((𝒞'.toCAD.level (k + 1) (by omega)).stackCell C ⟨j₀ - 1, by omega⟩) J' = some B := by
        rwa [CAD.stackCell_eq_of_eq hlev_q C (j₀ - 1) (by omega)] at hJ
      have hCproj : C ∈ (𝒞'.toCAD.level (k + 1) (by omega)).project.cells := by
        rwa [CAD.project_level_succ 𝒞'.toCAD k (by omega)]
      set C₁ := (𝒞'.toCAD.level (k + 1) (by omega)).stackCell C ⟨j₀ - 1, by omega⟩
      have hC₁ : C₁ ∈ (𝒞'.toCAD.level (k + 1) (by omega)).cells :=
        (𝒞'.toCAD.level (k + 1) (by omega)).stackCell_mem hCproj ⟨j₀ - 1, by omega⟩
      have hC₁_q : C₁ ∈ ((𝒞'.toCAD.level q (by omega)).level (k + 1) (by omega)).cells := by
        rw [hlev_q]; exact hC₁
      have hB_proj : projFirst (k + 1) (by omega) '' B = C₁ :=
        ((𝒞'.toCAD.level q (by omega)).cellFrom_spec (by omega) hC₁_q hJ').2
      obtain ⟨hih_rule, hih_red, hih_sub⟩ := ih (by omega) hC₁ hJ'
      have hstep : 𝒟.toCAD.level (k + 1) (by omega) = 𝒞'.toCAD.level (k + 1) (by omega) :=
        hlev (k + 1) (by omega)
      have hcnt_eq : (𝒟.toCAD.level (k + 1) (by omega)).stackCount C =
          (𝒞'.toCAD.level (k + 1) (by omega)).stackCount C := by rw [hstep]
      have hj₀_𝒟 : 1 ≤ j₀ ∧ j₀ ≤ 2 * (𝒟.toCAD.level (k + 1) (by omega)).stackCount C + 1 := by
        rw [hcnt_eq]; exact hj₀
      have hcons : ∃ b rJ, J' ++ [a] = b :: rJ := by
        cases J' with
        | nil => exact ⟨a, [], rfl⟩
        | cons x xs => exact ⟨x, xs ++ [a], rfl⟩
      rcases hcons with ⟨b, rJ, hbrJ⟩
      have hdn : n - k = (n - (k + 1)) + 1 := by omega
      have hmain : ∀ (d₁ : ℕ) (hd₁ : k + d₁ = n) (hdeq : d₁ = (n - (k + 1)) + 1),
          IsTreeRedRule (𝒟.subtreeFrom hd₁ C) (j₀ :: J' ++ [a]) ∧
          (𝒟.subtreeFrom hd₁ C).reduce (j₀ :: J' ++ [a]) = 𝒞'.subtreeFrom hd₁ C ∧
          ∀ rest E𝒟, 𝒟.toCAD.cellFrom hd₁ C rest = some E𝒟 →
            ∃ E', 𝒞'.toCAD.cellFrom hd₁ C (psiMap (j₀ :: J' ++ [a]) rest) = some E' ∧
              E𝒟 ⊆ E' := by
        rintro _ hd₁ rfl
        refine ⟨?_, ?_, ?_⟩
        · rw [AdaptedCAD.subtreeFrom_succ, List.cons_append, hbrJ, isTreeRedRule_cons_cons_iff]
          refine ⟨hj₀_𝒟, ?_⟩
          rw [CAD.stackCell_eq_of_eq hstep C (j₀ - 1) (by omega), ← hbrJ]
          exact hih_rule
        · rw [AdaptedCAD.subtreeFrom_succ, AdaptedCAD.subtreeFrom_succ, List.cons_append, hbrJ]
          rw [CADTree.reduce_cons_cons _ hj₀_𝒟]
          refine CADTree.node_eq_of_eq hcnt_eq fun idx ↦ ?_
          by_cases hidx : idx = ⟨j₀ - 1, by omega⟩
          · subst hidx
            rw [Function.update_self, CAD.stackCell_eq_of_eq hstep C (j₀ - 1) (by omega), ← hbrJ]
            exact hih_red
          · rw [Function.update_of_ne hidx, CAD.stackCell_eq_of_eq hstep C idx.val idx.isLt]
            have hidx' : idx.cast (by omega) ≠
                (⟨j₀ - 1, by omega⟩ :
                  Fin (2 * (𝒞'.toCAD.level (k + 1) (by omega)).stackCount C + 1)) := by
              intro h; apply hidx
              exact Fin.ext (by have := congrArg Fin.val h; simpa using this)
            have hCidx_ne : projFirst (k + 1) (by omega) '' B ≠
                (𝒞'.toCAD.level (k + 1) (by omega)).stackCell C (idx.cast (by omega)) := by
              rw [hB_proj]
              intro hEq
              apply hidx'
              have hinj := snocStackCell_injective
                ((𝒞'.toCAD.level (k + 1) (by omega)).project.isCAD.nonempty_of_mem hCproj)
                ((𝒞'.toCAD.level (k + 1) (by omega)).isSnocSemialgebraicStack_stackFun
                  hCproj).strictMono
              exact (hinj (by simpa [C₁, CAD.stackCell_eq_snocStackCell] using hEq)).symm
            exact (offPath_eq_of_level_eq hq hlev hoff (r := r) (by omega)
              ((𝒞'.toCAD.level (k + 1) (by omega)).stackCell_mem hCproj (idx.cast (by omega)))
              hCidx_ne).1
        · intro rest E𝒟 hE𝒟
          cases rest with
          | nil => rw [CAD.cellFrom_succ_nil] at hE𝒟; cases hE𝒟
          | cons i r' =>
            rw [CAD.cellFrom_succ_cons] at hE𝒟
            split_ifs at hE𝒟 with hi_𝒟
            have hi : 1 ≤ i ∧ i ≤ 2 * (𝒞'.toCAD.level (k + 1) (by omega)).stackCount C + 1 := by
              rwa [hcnt_eq] at hi_𝒟
            rw [CAD.stackCell_eq_of_eq hstep C (i - 1) (by omega)] at hE𝒟
            simp only [List.cons_append, hbrJ, psiMap_cons_cons]
            by_cases hij : i = j₀
            · subst hij
              simp only [↓reduceIte]
              rw [CAD.cellFrom_succ_cons]
              simp only [hi, and_self, ↓reduceDIte, ← hbrJ]
              exact hih_sub r' E𝒟 hE𝒟
            · simp only [hij, ↓reduceIte]
              rw [CAD.cellFrom_succ_cons]
              simp only [hi, and_self, ↓reduceDIte]
              have hidx : (⟨i - 1, by omega⟩ :
                  Fin (2 * (𝒞'.toCAD.level (k + 1) (by omega)).stackCount C + 1)) ≠
                  ⟨j₀ - 1, by omega⟩ := by
                intro h; apply hij; have := congrArg Fin.val h; dsimp only at this; omega
              have hCidx_ne : projFirst (k + 1) (by omega) '' B ≠
                  (𝒞'.toCAD.level (k + 1) (by omega)).stackCell C ⟨i - 1, by omega⟩ := by
                rw [hB_proj]
                intro hEq
                apply hidx
                have hinj := snocStackCell_injective
                  ((𝒞'.toCAD.level (k + 1) (by omega)).project.isCAD.nonempty_of_mem hCproj)
                  ((𝒞'.toCAD.level (k + 1) (by omega)).isSnocSemialgebraicStack_stackFun
                    hCproj).strictMono
                exact (hinj (by simpa [C₁, CAD.stackCell_eq_snocStackCell] using hEq)).symm
              have hcell_eq := (offPath_eq_of_level_eq hq hlev hoff (r := r) (by omega)
                ((𝒞'.toCAD.level (k + 1) (by omega)).stackCell_mem hCproj ⟨i - 1, by omega⟩)
                hCidx_ne).2 r'
              rw [hcell_eq] at hE𝒟
              exact ⟨E𝒟, hE𝒟, Subset.rfl⟩
      exact hmain (n - k) (by omega) hdn

end Papers.arxiv_2411_13218
