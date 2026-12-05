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

public import Papers.arxiv_2411_13218.Minimal
import Mathlib.Topology.MetricSpace.Basic

/-!
# Minimum Cylindrical Algebraic Decompositions in Dimensions 1 and 2 (Section 4)

This module formalizes the existence part of Section 4 of Michel, Mathonet, and Zénaïdi,
*On Minimal and Minimum Cylindrical Algebraic Decompositions* (`arXiv:2411.13218`):

* `minimalCAD_eq_dim1`, `exists_minimumCAD_dim1`: uniqueness of minimal CADs and existence of a
  minimum CAD for every semialgebraic set `S ⊆ ℝ¹`.
* `frontier_eq_sections_of_minimumCAD_dim1` (Remark at `main.tex:409`): for `S ⊆ ℝ¹`, the sections
  of the minimum CAD of `S` are precisely the topological boundary `∂S`.
* `minimalCAD_eq_dim2`, `exists_minimumCAD_dim2`: uniqueness of minimal CADs and existence of a
  minimum CAD for every semialgebraic set `S ⊆ ℝ²`.
* `exists_minimumCAD_of_one_or_two` (**Theorem `\ref{thrm:existenceMinimum}`**, `main.tex:367`):
  for every semialgebraic set `S` of `ℝ` or `ℝ²`, the poset `CAD(S)` has a minimum.
-/

public section

open Function Set Topology

namespace Papers.arxiv_2411_13218

/-! ### Auxiliary lemmas for equality of CADs and 1D cell topology -/

/-- Two CADs of `ℝⁿ⁺¹` with identical projections and identical stack functions over every base
cell are equal. -/
theorem CAD.eq_of_project_eq_of_stackFun_eq {n : ℕ} {𝒞 𝒞' : CAD (n + 1)}
    (hproj : 𝒞.project = 𝒞'.project)
    (hcount : ∀ C ∈ 𝒞.project.cells, 𝒞.stackCount C = 𝒞'.stackCount C)
    (hfun : ∀ (C : Set (Fin n → ℝ)) (hC : C ∈ 𝒞.project.cells)
      (i : Fin (𝒞.stackCount C)) (x : C),
      𝒞.stackFun C i x = 𝒞'.stackFun C (i.cast (hcount C hC)) x) :
    𝒞 = 𝒞' := by
  have hstack_eq (C : Set (Fin n → ℝ)) (hC : C ∈ 𝒞.project.cells) :
      snocStackCells C (𝒞.stackFun C) = snocStackCells C (𝒞'.stackFun C) := by
    have hk := hcount C hC
    rw [← snocStackCells_cast hk.symm C (𝒞'.stackFun C)]
    congr 1
    funext i x
    exact hfun C hC i x
  ext E
  constructor
  · intro hE
    have hC : Fin.init '' E ∈ 𝒞.project.cells := by
      rw [CAD.project_cells]
      exact mem_image_of_mem _ hE
    have hC' : Fin.init '' E ∈ 𝒞'.project.cells := hproj ▸ hC
    have hmem : E ∈ snocStackCells (Fin.init '' E) (𝒞.stackFun (Fin.init '' E)) := by
      rw [← 𝒞.cells_over_eq_snocStackCells hC]
      exact ⟨hE, rfl⟩
    rw [hstack_eq _ hC, ← 𝒞'.cells_over_eq_snocStackCells hC'] at hmem
    exact hmem.1
  · intro hE
    have hC' : Fin.init '' E ∈ 𝒞'.project.cells := by
      rw [CAD.project_cells]
      exact mem_image_of_mem _ hE
    have hC : Fin.init '' E ∈ 𝒞.project.cells := hproj.symm ▸ hC'
    have hmem : E ∈ snocStackCells (Fin.init '' E) (𝒞'.stackFun (Fin.init '' E)) := by
      rw [← 𝒞'.cells_over_eq_snocStackCells hC']
      exact ⟨hE, rfl⟩
    rw [← hstack_eq _ hC, ← 𝒞.cells_over_eq_snocStackCells hC] at hmem
    exact hmem.1

/-- In `ℝ¹`, every sector of a stack over `univ : Set (Fin 0 → ℝ)` is an open subset of `ℝ¹`. -/
private theorem isOpen_snocSector_dim1 {k : ℕ}
    (θ : Fin k → ↥(univ : Set (Fin 0 → ℝ)) → ℝ) (j : Fin (k + 1)) :
    IsOpen (snocSector univ θ j) := by
  have heq : snocSector univ θ j =
      (fun x : Fin 1 → ℝ ↦ x 0) ⁻¹' fiber (snocSector univ θ j) Fin.elim0 := by
    ext x
    rw [mem_preimage, mem_fiber]
    have hx : Fin.snoc Fin.elim0 (x 0) = x := by
      funext i
      fin_cases i
      rfl
    rw [hx]
  rw [heq]
  exact (isOpen_fiber_snocSector θ j (mem_univ _)).preimage (continuous_apply 0)

/-! ### Dimension 1: uniqueness of minimal CADs, existence of minimum, and boundary remark -/

/-- Any two minimal CADs adapted to a subset `S ⊆ ℝ¹` coincide. -/
theorem minimalCAD_eq_dim1 {S : Set (Fin 1 → ℝ)} {𝒞 𝒞' : AdaptedCAD S}
    (hmin : IsMinimalCAD 𝒞) (hmin' : IsMinimalCAD 𝒞') : 𝒞 = 𝒞' := by
  apply AdaptedCAD.ext
  have hproj : 𝒞.toCAD.project = 𝒞'.toCAD.project := by
    ext C
    rw [isCAD_zero_iff.1 𝒞.toCAD.project.isCAD, isCAD_zero_iff.1 𝒞'.toCAD.project.isCAD]
  have hcount : ∀ C ∈ 𝒞.toCAD.project.cells,
      𝒞.toCAD.stackCount C = 𝒞'.toCAD.stackCount C := by
    intro C hC
    have hC' : C ∈ 𝒞'.toCAD.project.cells := hproj ▸ hC
    have hne : (C ∩ C).Nonempty := by
      rw [inter_self]
      exact 𝒞.toCAD.project.isCAD.nonempty_of_mem hC
    exact stackCount_eq_of_minimal_inter_nonempty hmin hmin' hC hC' hne
  refine CAD.eq_of_project_eq_of_stackFun_eq hproj hcount fun C hC i x ↦ ?_
  have hC' : C ∈ 𝒞'.toCAD.project.cells := hproj ▸ hC
  exact stackFun_eq_of_minimal_inter_nonempty hmin hmin' hC hC' x.2 x.2 i

/-- **Theorem `\ref{thrm:existenceMinimum}`, dimension 1** (`main.tex:367`): for every
semialgebraic set `S ⊆ ℝ¹`, the poset `CAD(S)` has a minimum. -/
theorem exists_minimumCAD_dim1 {S : Set (Fin 1 → ℝ)} (hS : TauCeti.IsSemialgebraic S) :
    ∃ ℳ : AdaptedCAD S, IsMinimumCAD ℳ := by
  obtain ⟨𝒞₀⟩ := exists_adaptedCAD hS
  obtain ⟨ℳ, hℳmin, -⟩ := exists_minimalCAD_le 𝒞₀
  exact existsUnique_minimalCAD_iff_exists_minimumCAD.1
    ⟨ℳ, hℳmin, fun ℳ' hℳ'min ↦ minimalCAD_eq_dim1 hℳ'min hℳmin⟩

/-- **Remark (`main.tex:409`)**: for a semialgebraic set `S ⊆ ℝ¹`, the section points of the
minimum CAD `ℳ` adapted to `S` coincide with the boundary of `S` (identified via coordinate `0`). -/
theorem frontier_eq_sections_of_minimumCAD_dim1 {S : Set (Fin 1 → ℝ)} {ℳ : AdaptedCAD S}
    (hmin : IsMinimumCAD ℳ) :
    frontier (fiber S Fin.elim0) =
      range (fun j ↦ ℳ.toCAD.stackFun univ j ⟨Fin.elim0, mem_univ _⟩) := by
  have hℳmin : IsMinimalCAD ℳ :=
    isMinimalCAD_iff.2 fun 𝒞 hle ↦ le_antisymm hle ((isMinimumCAD_iff.1 hmin) 𝒞)
  have huniv : (univ : Set (Fin 0 → ℝ)) ∈ ℳ.toCAD.project.cells := by
    rw [isCAD_zero_iff.1 ℳ.toCAD.project.isCAD]
    exact mem_singleton _
  exact frontier_fiber_eq_stackFun_range_of_minimal hℳmin huniv (mem_univ _)

/-! ### Dimension 2: gluing three cylinders and Theorem `\ref{thrm:existenceMinimum}` -/

/-- Helper: if `z : Fin 1 → ℝ` lies in `C_low ∪ C_mid ∪ C_high`, the glued function on
`C_merged` coincides with each piece and is continuous whenever it agrees with a continuous
function on an open neighborhood `D'` of `C_mid`. -/
private theorem continuous_glued_stackFun
    {C_low C_mid C_high D' : Set (Fin 1 → ℝ)}
    (hopen_low : IsOpen C_low) (hopen_high : IsOpen C_high) (hopen_D' : IsOpen D')
    (hdisj_lm : Disjoint C_low C_mid) (hdisj_lh : Disjoint C_low C_high)
    (hdisj_mh : Disjoint C_mid C_high) (hmid_sub : C_mid ⊆ D')
    (f_low : C_low → ℝ) (f_mid : C_mid → ℝ) (f_high : C_high → ℝ) (g : D' → ℝ)
    (hf_low : Continuous f_low) (hf_high : Continuous f_high) (hg : Continuous g)
    (hagree_low : ∀ (x : Fin 1 → ℝ) (hx1 : x ∈ C_low) (hx2 : x ∈ D'), f_low ⟨x, hx1⟩ = g ⟨x, hx2⟩)
    (hagree_mid : ∀ (x : Fin 1 → ℝ) (hx1 : x ∈ C_mid) (hx2 : x ∈ D'), f_mid ⟨x, hx1⟩ = g ⟨x, hx2⟩)
    (hagree_high : ∀ (x : Fin 1 → ℝ) (hx1 : x ∈ C_high) (hx2 : x ∈ D'),
      f_high ⟨x, hx1⟩ = g ⟨x, hx2⟩)
    (φ : (C_low ∪ C_mid ∪ C_high : Set (Fin 1 → ℝ)) → ℝ)
    (hφ_low : ∀ (x : Fin 1 → ℝ) (hx : x ∈ C_low) (hM : x ∈ C_low ∪ C_mid ∪ C_high),
      φ ⟨x, hM⟩ = f_low ⟨x, hx⟩)
    (hφ_mid : ∀ (x : Fin 1 → ℝ) (hx : x ∈ C_mid) (hM : x ∈ C_low ∪ C_mid ∪ C_high),
      φ ⟨x, hM⟩ = f_mid ⟨x, hx⟩)
    (hφ_high : ∀ (x : Fin 1 → ℝ) (hx : x ∈ C_high) (hM : x ∈ C_low ∪ C_mid ∪ C_high),
      φ ⟨x, hM⟩ = f_high ⟨x, hx⟩) :
    Continuous φ := by
  let _ := hdisj_lm; let _ := hdisj_lh; let _ := hdisj_mh
  rw [continuous_iff_continuousAt]
  intro z
  rcases z.2 with (hz | hz) | hz
  · have hUopen : IsOpen ((Subtype.val : (C_low ∪ C_mid ∪ C_high : Set _) → Fin 1 → ℝ) ⁻¹' C_low) :=
      hopen_low.preimage continuous_subtype_val
    have hcont : ContinuousOn φ
        ((Subtype.val : (C_low ∪ C_mid ∪ C_high : Set _) → _) ⁻¹' C_low) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hcomp : Continuous (fun w : ((Subtype.val : (C_low ∪ C_mid ∪ C_high : Set _) → _) ⁻¹'
          C_low) ↦ f_low ⟨w.1.1, w.2⟩) :=
        hf_low.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
      exact hcomp.congr fun w ↦ (hφ_low w.1.1 w.2 w.1.2).symm
    exact hcont.continuousAt (hUopen.mem_nhds hz)
  · have hzD' : z.1 ∈ D' := hmid_sub hz
    have hUopen : IsOpen ((Subtype.val : (C_low ∪ C_mid ∪ C_high : Set _) → Fin 1 → ℝ) ⁻¹' D') :=
      hopen_D'.preimage continuous_subtype_val
    have hcont : ContinuousOn φ
        ((Subtype.val : (C_low ∪ C_mid ∪ C_high : Set _) → _) ⁻¹' D') := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hcomp : Continuous (fun w : ((Subtype.val : (C_low ∪ C_mid ∪ C_high : Set _) → _) ⁻¹'
          D') ↦ g ⟨w.1.1, w.2⟩) :=
        hg.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
      refine hcomp.congr fun w ↦ ?_
      change g ⟨w.1.1, w.2⟩ = φ w.1
      rcases w.1.2 with (hw1 | hw2) | hw3
      · rw [hφ_low w.1.1 hw1 w.1.2, hagree_low w.1.1 hw1 w.2]
      · rw [hφ_mid w.1.1 hw2 w.1.2, hagree_mid w.1.1 hw2 w.2]
      · rw [hφ_high w.1.1 hw3 w.1.2, hagree_high w.1.1 hw3 w.2]
    exact hcont.continuousAt (hUopen.mem_nhds hzD')
  · have hUopen :
        IsOpen ((Subtype.val : (C_low ∪ C_mid ∪ C_high : Set _) → Fin 1 → ℝ) ⁻¹' C_high) :=
      hopen_high.preimage continuous_subtype_val
    have hcont : ContinuousOn φ
        ((Subtype.val : (C_low ∪ C_mid ∪ C_high : Set _) → _) ⁻¹' C_high) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hcomp : Continuous (fun w : ((Subtype.val : (C_low ∪ C_mid ∪ C_high : Set _) → _) ⁻¹'
          C_high) ↦ f_high ⟨w.1.1, w.2⟩) :=
        hf_high.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
      exact hcomp.congr fun w ↦ (hφ_high w.1.1 w.2 w.1.2).symm
    exact hcont.continuousAt (hUopen.mem_nhds hz)

/-- Key step of Theorem `\ref{thrm:existenceMinimum}` in dimension 2: for two minimal CADs
`𝒞, 𝒞'` adapted to `S ⊆ ℝ²`, every level-1 section value of `𝒞` is also a level-1 section value
of `𝒞'`. -/
private theorem dim2_level1_sections_subset {S : Set (Fin 2 → ℝ)} {𝒞 𝒞' : AdaptedCAD S}
    (hmin : IsMinimalCAD 𝒞) (hmin' : IsMinimalCAD 𝒞') :
    range (fun i ↦ 𝒞.toCAD.project.stackFun univ i ⟨Fin.elim0, mem_univ _⟩) ⊆
      range (fun j ↦ 𝒞'.toCAD.project.stackFun univ j ⟨Fin.elim0, mem_univ _⟩) := by
  classical
  rintro _ ⟨i₀, rfl⟩
  by_contra hnot
  let 𝒞₁ := 𝒞.toCAD.project
  let 𝒞'₁ := 𝒞'.toCAD.project
  have huniv₁ : (univ : Set (Fin 0 → ℝ)) ∈ 𝒞₁.project.cells := by
    rw [isCAD_zero_iff.1 𝒞₁.project.isCAD]; exact mem_singleton _
  have huniv'₁ : (univ : Set (Fin 0 → ℝ)) ∈ 𝒞'₁.project.cells := by
    rw [isCAD_zero_iff.1 𝒞'₁.project.isCAD]; exact mem_singleton _
  let u := 𝒞₁.stackCount univ
  let θ₁ := 𝒞₁.stackFun univ
  have hθ₁_stack := 𝒞₁.isSnocSemialgebraicStack_stackFun huniv₁
  have hupos : 0 < u := Nat.pos_of_ne_zero (fun h ↦ Fin.elim0 (h ▸ i₀))
  obtain ⟨u₀, hu₀⟩ : ∃ u₀, u = u₀ + 1 := Nat.exists_eq_succ_of_ne_zero hupos.ne'
  let θ₁' : Fin (u₀ + 1) → ↥(univ : Set (Fin 0 → ℝ)) → ℝ := fun i ↦ θ₁ (i.cast hu₀.symm)
  let j₀ : Fin (u₀ + 1) := i₀.cast hu₀
  have hθ₁'_stack : IsSnocSemialgebraicStack univ θ₁' := hθ₁_stack.cast hu₀
  have hcells₁_eq : snocStackCells univ θ₁' = snocStackCells univ θ₁ :=
    snocStackCells_cast hu₀ univ θ₁
  have hmem₁ (C : Set (Fin 1 → ℝ)) (hC : C ∈ snocStackCells univ θ₁') : C ∈ 𝒞₁.cells := by
    rw [hcells₁_eq, ← 𝒞₁.cells_over_eq_snocStackCells huniv₁] at hC
    exact hC.1
  let C_low : Set (Fin 1 → ℝ) := snocSector univ θ₁' j₀.castSucc
  let C_mid : Set (Fin 1 → ℝ) := snocSection univ θ₁' j₀
  let C_high : Set (Fin 1 → ℝ) := snocSector univ θ₁' j₀.succ
  have hC_low : C_low ∈ 𝒞₁.cells := hmem₁ _ (snocSector_mem_snocStackCells θ₁' j₀.castSucc)
  have hC_mid : C_mid ∈ 𝒞₁.cells := hmem₁ _ (snocSection_mem_snocStackCells θ₁' j₀)
  have hC_high : C_high ∈ 𝒞₁.cells := hmem₁ _ (snocSector_mem_snocStackCells θ₁' j₀.succ)
  let x₀_val : ℝ := θ₁' j₀ ⟨Fin.elim0, mem_univ _⟩
  let x₀ : Fin 1 → ℝ := Fin.snoc Fin.elim0 x₀_val
  have hx₀_not : x₀_val ∉ range (fun j ↦ 𝒞'₁.stackFun univ j ⟨Fin.elim0, mem_univ _⟩) := by
    have heq : x₀_val = 𝒞₁.stackFun univ i₀ ⟨Fin.elim0, mem_univ _⟩ := by
      change θ₁ (j₀.cast hu₀.symm) ⟨Fin.elim0, mem_univ _⟩ = θ₁ i₀ ⟨Fin.elim0, mem_univ _⟩
      simp [j₀]
    rw [heq]
    exact hnot
  -- Locate the open sector `D' ∈ 𝒞'₁.cells` containing `x₀`.
  let θ'₁ := 𝒞'₁.stackFun univ
  have hθ'₁_stack := 𝒞'₁.isSnocSemialgebraicStack_stackFun huniv'₁
  have hx₀_cover : x₀ ∈ ⋃₀ snocStackCells univ θ'₁ := by
    rw [sUnion_snocStackCells (fun z ↦ (hθ'₁_stack.strictMono z).monotone)]
    simp
  obtain ⟨D', hD'stack, hx₀D'⟩ := mem_sUnion.1 hx₀_cover
  have hD' : D' ∈ 𝒞'₁.cells := by
    rw [← 𝒞'₁.cells_over_eq_snocStackCells huniv'₁] at hD'stack
    exact hD'stack.1
  have hD'open : IsOpen D' := by
    rw [mem_snocStackCells] at hD'stack
    rcases hD'stack with ⟨j, rfl⟩ | ⟨l, rfl⟩
    · exfalso
      rw [mem_snocSection] at hx₀D'
      obtain ⟨_, hj⟩ := hx₀D'
      simp only [x₀, Fin.init_snoc, Fin.snoc_last] at hj
      exact hx₀_not ⟨j, hj⟩
    · exact isOpen_snocSector_dim1 θ'₁ l
  -- Find `η > 0` putting `x₀_val - η ∈ C_low ∩ D'` and `x₀_val + η ∈ C_high ∩ D'`.
  have hD'fiber_open : IsOpen (fiber D' Fin.elim0) := by
    have hcont : Continuous (fun t : ℝ ↦ (Fin.snoc Fin.elim0 t : Fin 1 → ℝ)) := by
      refine continuous_pi fun i ↦ ?_
      fin_cases i
      exact continuous_id
    have heq : fiber D' Fin.elim0 =
        (fun t : ℝ ↦ (Fin.snoc Fin.elim0 t : Fin 1 → ℝ)) ⁻¹' D' := by
      ext t
      exact mem_fiber
    rw [heq]
    exact hD'open.preimage hcont
  obtain ⟨ε, hε, hε_sub⟩ := Metric.isOpen_iff.1 hD'fiber_open x₀_val (mem_fiber.2 hx₀D')
  have hlower : ∃ δ₁ > 0, ∀ r : Fin (u₀ + 1), r < j₀ →
      θ₁' r ⟨Fin.elim0, mem_univ _⟩ < x₀_val - δ₁ := by
    by_cases h0 : j₀.val = 0
    · exact ⟨1, one_pos, fun r hr ↦ by rw [Fin.lt_def] at hr; omega⟩
    · let r₀ : Fin (u₀ + 1) := ⟨j₀.val - 1, by omega⟩
      have hr₀lt : r₀ < j₀ := by rw [Fin.lt_def]; change j₀.val - 1 < j₀.val; omega
      have hgap : 0 < x₀_val - θ₁' r₀ ⟨Fin.elim0, mem_univ _⟩ :=
        sub_pos.2 (hθ₁'_stack.strictMono ⟨Fin.elim0, mem_univ _⟩ hr₀lt)
      refine ⟨(x₀_val - θ₁' r₀ ⟨Fin.elim0, mem_univ _⟩) / 2, half_pos hgap, fun r hr ↦ ?_⟩
      have hrr₀ : r ≤ r₀ := by
        rw [Fin.le_def]; rw [Fin.lt_def] at hr; change r.val ≤ j₀.val - 1; omega
      have hle := (hθ₁'_stack.strictMono ⟨Fin.elim0, mem_univ _⟩).monotone hrr₀
      linarith
  have hupper : ∃ δ₂ > 0, ∀ r : Fin (u₀ + 1), j₀ < r →
      x₀_val + δ₂ < θ₁' r ⟨Fin.elim0, mem_univ _⟩ := by
    by_cases hlast : j₀.val = u₀
    · exact ⟨1, one_pos, fun r hr ↦ by rw [Fin.lt_def] at hr; omega⟩
    · let r₁ : Fin (u₀ + 1) := ⟨j₀.val + 1, by omega⟩
      have hr₁gt : j₀ < r₁ := by rw [Fin.lt_def]; change j₀.val < j₀.val + 1; omega
      have hgap : 0 < θ₁' r₁ ⟨Fin.elim0, mem_univ _⟩ - x₀_val :=
        sub_pos.2 (hθ₁'_stack.strictMono ⟨Fin.elim0, mem_univ _⟩ hr₁gt)
      refine ⟨(θ₁' r₁ ⟨Fin.elim0, mem_univ _⟩ - x₀_val) / 2, half_pos hgap, fun r hr ↦ ?_⟩
      have hr₁r : r₁ ≤ r := by
        rw [Fin.le_def]; rw [Fin.lt_def] at hr; change j₀.val + 1 ≤ r.val; omega
      have hle := (hθ₁'_stack.strictMono ⟨Fin.elim0, mem_univ _⟩).monotone hr₁r
      linarith
  obtain ⟨δ₁, hδ₁, hδ₁_lt⟩ := hlower
  obtain ⟨δ₂, hδ₂, hδ₂_gt⟩ := hupper
  set η := min (ε / 2) (min δ₁ δ₂)
  have hηpos : 0 < η := lt_min (half_pos hε) (lt_min hδ₁ hδ₂)
  have hηε : η < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hηδ₁ : η ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hηδ₂ : η ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
  let x_low : Fin 1 → ℝ := Fin.snoc Fin.elim0 (x₀_val - η)
  let x_high : Fin 1 → ℝ := Fin.snoc Fin.elim0 (x₀_val + η)
  have hx_low_C : x_low ∈ C_low := by
    simp only [C_low, x_low, mem_snocSector, Fin.init_snoc, Fin.snoc_last]
    refine ⟨mem_univ _, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
    · exact (hδ₁_lt r (Fin.castSucc_lt_castSucc_iff.1 hr)).trans_le (by linarith)
    · have hle := (hθ₁'_stack.strictMono ⟨Fin.elim0, mem_univ _⟩).monotone
        (Fin.castSucc_le_castSucc_iff.1 hr)
      linarith
  have hx₀_mid : x₀ ∈ C_mid := by
    simp only [C_mid, x₀, mem_snocSection, Fin.init_snoc, Fin.snoc_last]
    exact ⟨mem_univ _, rfl⟩
  have hx_high_C : x_high ∈ C_high := by
    simp only [C_high, x_high, mem_snocSector, Fin.init_snoc, Fin.snoc_last]
    refine ⟨mem_univ _, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
    · have hr' : r ≤ j₀ := by rw [Fin.lt_def] at hr; rw [Fin.le_def]; simp at hr; omega
      have hle := (hθ₁'_stack.strictMono ⟨Fin.elim0, mem_univ _⟩).monotone hr'
      linarith
    · have hr' : j₀ < r := by rw [Fin.le_def] at hr; rw [Fin.lt_def]; simp at hr; omega
      exact (by linarith : x₀_val + η ≤ x₀_val + δ₂).trans_lt (hδ₂_gt r hr')
  have hx_low_D' : x_low ∈ D' := mem_fiber.1 <| hε_sub <| by
    rw [Metric.mem_ball, Real.dist_eq, show x₀_val - η - x₀_val = -η by ring,
      abs_neg, abs_of_pos hηpos]
    exact hηε
  have hx_high_D' : x_high ∈ D' := mem_fiber.1 <| hε_sub <| by
    rw [Metric.mem_ball, Real.dist_eq, show x₀_val + η - x₀_val = η by ring, abs_of_pos hηpos]
    exact hηε
  -- Apply Corollary `\ref{prop:outil}` to the three nonempty intersections with `D'`.
  let m := 𝒞'.toCAD.stackCount D'
  have hm_low : 𝒞.toCAD.stackCount C_low = m :=
    stackCount_eq_of_minimal_inter_nonempty hmin hmin' hC_low hD' ⟨x_low, hx_low_C, hx_low_D'⟩
  have hm_mid : 𝒞.toCAD.stackCount C_mid = m :=
    stackCount_eq_of_minimal_inter_nonempty hmin hmin' hC_mid hD' ⟨x₀, hx₀_mid, hx₀D'⟩
  have hm_high : 𝒞.toCAD.stackCount C_high = m :=
    stackCount_eq_of_minimal_inter_nonempty hmin hmin' hC_high hD' ⟨x_high, hx_high_C, hx_high_D'⟩
  -- Define the glued stack `φ : Fin m → C_merged → ℝ` on `C_merged = C_low ∪ C_mid ∪ C_high`.
  let C_merged : Set (Fin 1 → ℝ) := C_low ∪ C_mid ∪ C_high
  have hC_merged_eq : C_merged = snocSector univ (fun i ↦ θ₁' (j₀.succAbove i)) j₀ :=
    (snocSector_succAbove_self hθ₁'_stack.strictMono j₀).symm
  have hdisj_lm : Disjoint C_low C_mid :=
    (disjoint_snocSection_snocSector univ θ₁' j₀ j₀.castSucc).symm
  have hdisj_lh : Disjoint C_low C_high :=
    pairwise_disjoint_snocSector univ θ₁' (Fin.castSucc_lt_succ (i := j₀)).ne
  have hdisj_mh : Disjoint C_mid C_high :=
    disjoint_snocSection_snocSector univ θ₁' j₀ j₀.succ
  let f_low : Fin m → C_low → ℝ := fun r z ↦ 𝒞.toCAD.stackFun C_low (r.cast hm_low.symm) z
  let f_mid : Fin m → C_mid → ℝ := fun r z ↦ 𝒞.toCAD.stackFun C_mid (r.cast hm_mid.symm) z
  let f_high : Fin m → C_high → ℝ := fun r z ↦ 𝒞.toCAD.stackFun C_high (r.cast hm_high.symm) z
  let φ : Fin m → C_merged → ℝ := fun r z ↦
    if h1 : z.1 ∈ C_low then f_low r ⟨z.1, h1⟩
    else if h2 : z.1 ∈ C_mid then f_mid r ⟨z.1, h2⟩
    else f_high r ⟨z.1, by
      rcases z.2 with (h | h) | h
      · exact (h1 h).elim
      · exact (h2 h).elim
      · exact h⟩
  have hφ_low (r : Fin m) (x : Fin 1 → ℝ) (hx : x ∈ C_low) (hM : x ∈ C_merged) :
      φ r ⟨x, hM⟩ = f_low r ⟨x, hx⟩ := by
    simp [φ, hx]
  have hφ_mid (r : Fin m) (x : Fin 1 → ℝ) (hx : x ∈ C_mid) (hM : x ∈ C_merged) :
      φ r ⟨x, hM⟩ = f_mid r ⟨x, hx⟩ := by
    have hnot1 : x ∉ C_low := fun h ↦ disjoint_left.1 hdisj_lm h hx
    simp [φ, hnot1, hx]
  have hφ_high (r : Fin m) (x : Fin 1 → ℝ) (hx : x ∈ C_high) (hM : x ∈ C_merged) :
      φ r ⟨x, hM⟩ = f_high r ⟨x, hx⟩ := by
    have hnot1 : x ∉ C_low := fun h ↦ disjoint_left.1 hdisj_lh h hx
    have hnot2 : x ∉ C_mid := fun h ↦ disjoint_left.1 hdisj_mh h hx
    simp [φ, hnot1, hnot2]
  -- Check each glued section and sector is the union of the three corresponding cells of `𝒞`.
  have hsec_union (r : Fin m) :
      snocSection C_merged φ r =
        snocSection C_low f_low r ∪ snocSection C_mid f_mid r ∪ snocSection C_high f_high r := by
    ext y
    simp only [mem_union, mem_snocSection]
    constructor
    · rintro ⟨hM, hEq⟩
      rcases hM with (h1 | h2) | h3
      · left; left; exact ⟨h1, by rw [← hφ_low r _ h1 (Or.inl (Or.inl h1))]; exact hEq⟩
      · left; right; exact ⟨h2, by rw [← hφ_mid r _ h2 (Or.inl (Or.inr h2))]; exact hEq⟩
      · right; exact ⟨h3, by rw [← hφ_high r _ h3 (Or.inr h3)]; exact hEq⟩
    · rintro ((⟨h1, hEq⟩ | ⟨h2, hEq⟩) | ⟨h3, hEq⟩)
      · exact ⟨Or.inl (Or.inl h1), by rw [hφ_low r _ h1 (Or.inl (Or.inl h1))]; exact hEq⟩
      · exact ⟨Or.inl (Or.inr h2), by rw [hφ_mid r _ h2 (Or.inl (Or.inr h2))]; exact hEq⟩
      · exact ⟨Or.inr h3, by rw [hφ_high r _ h3 (Or.inr h3)]; exact hEq⟩
  have hsect_union (l : Fin (m + 1)) :
      snocSector C_merged φ l =
        snocSector C_low f_low l ∪ snocSector C_mid f_mid l ∪ snocSector C_high f_high l := by
    ext y
    simp only [mem_union, mem_snocSector]
    constructor
    · rintro ⟨hM, h1, h2⟩
      rcases hM with (ha | hb) | hc
      · left; left
        exact ⟨ha, fun i hi ↦ by rw [← hφ_low i _ ha (Or.inl (Or.inl ha))]; exact h1 i hi,
          fun i hi ↦ by rw [← hφ_low i _ ha (Or.inl (Or.inl ha))]; exact h2 i hi⟩
      · left; right
        exact ⟨hb, fun i hi ↦ by rw [← hφ_mid i _ hb (Or.inl (Or.inr hb))]; exact h1 i hi,
          fun i hi ↦ by rw [← hφ_mid i _ hb (Or.inl (Or.inr hb))]; exact h2 i hi⟩
      · right
        exact ⟨hc, fun i hi ↦ by rw [← hφ_high i _ hc (Or.inr hc)]; exact h1 i hi,
          fun i hi ↦ by rw [← hφ_high i _ hc (Or.inr hc)]; exact h2 i hi⟩
    · rintro ((⟨ha, h1, h2⟩ | ⟨hb, h1, h2⟩) | ⟨hc, h1, h2⟩)
      · exact ⟨Or.inl (Or.inl ha),
          fun i hi ↦ by rw [hφ_low i _ ha (Or.inl (Or.inl ha))]; exact h1 i hi,
          fun i hi ↦ by rw [hφ_low i _ ha (Or.inl (Or.inl ha))]; exact h2 i hi⟩
      · exact ⟨Or.inl (Or.inr hb),
          fun i hi ↦ by rw [hφ_mid i _ hb (Or.inl (Or.inr hb))]; exact h1 i hi,
          fun i hi ↦ by rw [hφ_mid i _ hb (Or.inl (Or.inr hb))]; exact h2 i hi⟩
      · exact ⟨Or.inr hc,
          fun i hi ↦ by rw [hφ_high i _ hc (Or.inr hc)]; exact h1 i hi,
          fun i hi ↦ by rw [hφ_high i _ hc (Or.inr hc)]; exact h2 i hi⟩
  -- Prove `IsSnocSemialgebraicStack C_merged φ`.
  have hf_low_stack : IsSnocSemialgebraicStack C_low f_low :=
    (𝒞.toCAD.isSnocSemialgebraicStack_stackFun hC_low).cast hm_low
  have hf_mid_stack : IsSnocSemialgebraicStack C_mid f_mid :=
    (𝒞.toCAD.isSnocSemialgebraicStack_stackFun hC_mid).cast hm_mid
  have hf_high_stack : IsSnocSemialgebraicStack C_high f_high :=
    (𝒞.toCAD.isSnocSemialgebraicStack_stackFun hC_high).cast hm_high
  have hmid_sub_D' : C_mid ⊆ D' := by
    intro x hx
    rw [mem_snocSection] at hx
    obtain ⟨_, hxeq⟩ := hx
    have hxx₀ : x = x₀ := by
      funext i; fin_cases i
      change x (Fin.last 0) = x₀_val
      rw [← hxeq]
      congr 1
      apply Subtype.ext
      funext a
      exact Fin.elim0 a
    exact hxx₀ ▸ hx₀D'
  have hφ_stack : IsSnocSemialgebraicStack C_merged φ := by
    refine ⟨fun r ↦ ?_, fun z ↦ ?_, fun r ↦ ?_, fun l ↦ ?_⟩
    · refine continuous_glued_stackFun (isOpen_snocSector_dim1 θ₁' j₀.castSucc)
        (isOpen_snocSector_dim1 θ₁' j₀.succ) hD'open hdisj_lm hdisj_lh hdisj_mh hmid_sub_D'
        (f_low r) (f_mid r) (f_high r) (𝒞'.toCAD.stackFun D' r)
        (hf_low_stack.continuous r) (hf_high_stack.continuous r)
        ((𝒞'.toCAD.isSnocSemialgebraicStack_stackFun hD').continuous r)
        (fun x hx1 hx2 ↦ by
          have h := stackFun_eq_of_minimal_inter_nonempty hmin hmin' hC_low hD' hx1 hx2
            (r.cast hm_low.symm)
          simpa [f_low] using h)
        (fun x hx1 hx2 ↦ by
          have h := stackFun_eq_of_minimal_inter_nonempty hmin hmin' hC_mid hD' hx1 hx2
            (r.cast hm_mid.symm)
          simpa [f_mid] using h)
        (fun x hx1 hx2 ↦ by
          have h := stackFun_eq_of_minimal_inter_nonempty hmin hmin' hC_high hD' hx1 hx2
            (r.cast hm_high.symm)
          simpa [f_high] using h)
        (φ r) (hφ_low r) (hφ_mid r) (hφ_high r)
    · intro a b hab
      dsimp only
      rcases z.2 with (h1 | h2) | h3
      · rw [hφ_low a z.1 h1 z.2, hφ_low b z.1 h1 z.2]
        exact hf_low_stack.strictMono ⟨z.1, h1⟩ hab
      · rw [hφ_mid a z.1 h2 z.2, hφ_mid b z.1 h2 z.2]
        exact hf_mid_stack.strictMono ⟨z.1, h2⟩ hab
      · rw [hφ_high a z.1 h3 z.2, hφ_high b z.1 h3 z.2]
        exact hf_high_stack.strictMono ⟨z.1, h3⟩ hab
    · rw [hsec_union r]
      exact ((hf_low_stack.isSemialgebraic_section r).union
        (hf_mid_stack.isSemialgebraic_section r)).union
        (hf_high_stack.isSemialgebraic_section r)
    · rw [hsect_union l]
      exact ((hf_low_stack.isSemialgebraic_sector l).union
        (hf_mid_stack.isSemialgebraic_sector l)).union
        (hf_high_stack.isSemialgebraic_sector l)
  -- Build the coarser base CAD `𝒞base` (removing section `j₀` from `𝒞₁`) and coarser CAD `𝒞coarse`.
  let 𝒞base : CAD 1 := CAD.ofStacks 𝒞₁.project (fun _ ↦ u₀)
    (fun _ i z ↦ θ₁' (j₀.succAbove i) ⟨z.1, mem_univ _⟩)
    (fun C hC ↦ by
      rw [isCAD_zero_iff.1 𝒞₁.project.isCAD] at hC
      rw [mem_singleton_iff.1 hC]
      exact hθ₁'_stack.removeSection j₀)
  have h𝒞base_cells : 𝒞base.cells = snocStackCells univ (fun i ↦ θ₁' (j₀.succAbove i)) := by
    rw [CAD.ofStacks_cells, isCAD_zero_iff.1 𝒞₁.project.isCAD]
    ext C
    simp only [mem_iUnion₂, mem_singleton_iff, exists_prop, exists_eq_left]
  have hC_merged_mem : C_merged ∈ 𝒞base.cells := by
    rw [h𝒞base_cells, hC_merged_eq]
    exact snocSector_mem_snocStackCells _ j₀
  have hother_mem (C : Set (Fin 1 → ℝ)) (hC : C ∈ 𝒞base.cells) (hne : C ≠ C_merged) :
      C ∈ 𝒞₁.cells := by
    rw [h𝒞base_cells, mem_snocStackCells] at hC
    rcases hC with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · rw [snocSection_comp]
      exact hmem₁ _ (snocSection_mem_snocStackCells θ₁' (j₀.succAbove i))
    · rcases lt_trichotomy j j₀ with hlt | rfl | hgt
      · rw [snocSector_succAbove_of_lt hθ₁'_stack.strictMono j₀ j hlt]
        exact hmem₁ _ (snocSector_mem_snocStackCells θ₁' j.castSucc)
      · exact (hne hC_merged_eq.symm).elim
      · rw [snocSector_succAbove_of_gt hθ₁'_stack.strictMono j₀ j hgt]
        exact hmem₁ _ (snocSector_mem_snocStackCells θ₁' j.succ)
  let kNew : Set (Fin 1 → ℝ) → ℕ := fun C ↦ if C = C_merged then m else 𝒞.toCAD.stackCount C
  let θNew : ∀ C : Set (Fin 1 → ℝ), Fin (kNew C) → C → ℝ := fun C ↦
    if hC : C = C_merged then
      fun i z ↦ φ (i.cast (by simp [kNew, hC])) ⟨z.1, hC ▸ z.2⟩
    else
      fun i z ↦ 𝒞.toCAD.stackFun C (i.cast (by simp [kNew, hC])) z
  have hθNew_M : θNew C_merged = fun i : Fin (kNew C_merged) ↦ φ (i.cast (by simp [kNew])) := by
    funext i z; simp [θNew]
  have hθNew_ne (C : Set (Fin 1 → ℝ)) (hne : C ≠ C_merged) :
      θNew C = fun i : Fin (kNew C) ↦ 𝒞.toCAD.stackFun C (i.cast (by simp [kNew, hne])) := by
    funext i z; simp [θNew, hne]
  have hθNew : ∀ C ∈ 𝒞base.cells, IsSnocSemialgebraicStack C (θNew C) := by
    intro C hC
    by_cases hM : C = C_merged
    · subst hM
      rw [hθNew_M]
      exact hφ_stack.cast (by simp [kNew])
    · rw [hθNew_ne C hM]
      exact (𝒞.toCAD.isSnocSemialgebraicStack_stackFun (hother_mem C hC hM)).cast
        (by simp [kNew, hM])
  let 𝒞coarse : CAD 2 := CAD.ofStacks 𝒞base kNew θNew hθNew
  have hcells_M : snocStackCells C_merged (θNew C_merged) = snocStackCells C_merged φ := by
    rw [hθNew_M]
    exact snocStackCells_cast (by simp [kNew]) C_merged φ
  have hcells_other (C : Set (Fin 1 → ℝ)) (hne : C ≠ C_merged) :
      snocStackCells C (θNew C) = snocStackCells C (𝒞.toCAD.stackFun C) := by
    rw [hθNew_ne C hne]
    exact snocStackCells_cast (by simp [kNew, hne]) C (𝒞.toCAD.stackFun C)
  -- Helper: any triple of cells over `C_low, C_mid, C_high` meeting a cell `E'` of `𝒞'` over `D'`
  -- is adapted to `S`.
  have hmem_low_cell (E : Set (Fin 2 → ℝ)) (hE : E ∈ snocStackCells C_low f_low) :
      E ∈ 𝒞.toCAD.cells := by
    rw [snocStackCells_cast hm_low C_low (𝒞.toCAD.stackFun C_low),
      ← 𝒞.toCAD.cells_over_eq_snocStackCells hC_low] at hE
    exact hE.1
  have hmem_mid_cell (E : Set (Fin 2 → ℝ)) (hE : E ∈ snocStackCells C_mid f_mid) :
      E ∈ 𝒞.toCAD.cells := by
    rw [snocStackCells_cast hm_mid C_mid (𝒞.toCAD.stackFun C_mid),
      ← 𝒞.toCAD.cells_over_eq_snocStackCells hC_mid] at hE
    exact hE.1
  have hmem_high_cell (E : Set (Fin 2 → ℝ)) (hE : E ∈ snocStackCells C_high f_high) :
      E ∈ 𝒞.toCAD.cells := by
    rw [snocStackCells_cast hm_high C_high (𝒞.toCAD.stackFun C_high),
      ← 𝒞.toCAD.cells_over_eq_snocStackCells hC_high] at hE
    exact hE.1
  have htriple_adapted {E₁ E₂ E₃ E' : Set (Fin 2 → ℝ)}
      (hE₁ : E₁ ∈ 𝒞.toCAD.cells) (hE₂ : E₂ ∈ 𝒞.toCAD.cells) (hE₃ : E₃ ∈ 𝒞.toCAD.cells)
      (hE' : E' ∈ 𝒞'.toCAD.cells)
      (hne₁ : (E₁ ∩ E').Nonempty) (hne₂ : (E₂ ∩ E').Nonempty) (hne₃ : (E₃ ∩ E').Nonempty) :
      E₁ ∪ E₂ ∪ E₃ ⊆ S ∨ Disjoint (E₁ ∪ E₂ ∪ E₃) S := by
    have had := CAD.isAdapted_iff_subset_or_disjoint.1 𝒞.adapted
    have had' := CAD.isAdapted_iff_subset_or_disjoint.1 𝒞'.adapted
    rcases had' E' hE' with hsub' | hdisj'
    · left
      obtain ⟨p₁, hp₁, hp₁'⟩ := hne₁
      obtain ⟨p₂, hp₂, hp₂'⟩ := hne₂
      obtain ⟨p₃, hp₃, hp₃'⟩ := hne₃
      refine union_subset (union_subset ?_ ?_) ?_
      · exact (had E₁ hE₁).resolve_right (not_disjoint_iff.2 ⟨p₁, hp₁, hsub' hp₁'⟩)
      · exact (had E₂ hE₂).resolve_right (not_disjoint_iff.2 ⟨p₂, hp₂, hsub' hp₂'⟩)
      · exact (had E₃ hE₃).resolve_right (not_disjoint_iff.2 ⟨p₃, hp₃, hsub' hp₃'⟩)
    · right
      obtain ⟨p₁, hp₁, hp₁'⟩ := hne₁
      obtain ⟨p₂, hp₂, hp₂'⟩ := hne₂
      obtain ⟨p₃, hp₃, hp₃'⟩ := hne₃
      refine ((?_ : Disjoint E₁ S).union_left ?_).union_left ?_
      · exact (had E₁ hE₁).resolve_left (fun h ↦ disjoint_left.1 hdisj' hp₁' (h hp₁))
      · exact (had E₂ hE₂).resolve_left (fun h ↦ disjoint_left.1 hdisj' hp₂' (h hp₂))
      · exact (had E₃ hE₃).resolve_left (fun h ↦ disjoint_left.1 hdisj' hp₃' (h hp₃))
  have h𝒞coarse_adapted : 𝒞coarse.IsAdapted S := by
    rw [CAD.isAdapted_iff_subset_or_disjoint]
    intro E hE
    rw [CAD.ofStacks_cells] at hE
    obtain ⟨C, hC, hEC⟩ := mem_iUnion₂.1 hE
    by_cases hM : C = C_merged
    · subst hM
      rw [hcells_M, mem_snocStackCells] at hEC
      rcases hEC with ⟨r, rfl⟩ | ⟨l, rfl⟩
      · rw [hsec_union r]
        have hE' : snocSection D' (𝒞'.toCAD.stackFun D') r ∈ 𝒞'.toCAD.cells := by
          have hm := snocSection_mem_snocStackCells (𝒞'.toCAD.stackFun D') r
          rw [← 𝒞'.toCAD.cells_over_eq_snocStackCells hD'] at hm
          exact hm.1
        refine htriple_adapted
          (hmem_low_cell _ (snocSection_mem_snocStackCells f_low r))
          (hmem_mid_cell _ (snocSection_mem_snocStackCells f_mid r))
          (hmem_high_cell _ (snocSection_mem_snocStackCells f_high r)) hE' ?_ ?_ ?_
        · refine ⟨Fin.snoc x_low (f_low r ⟨x_low, hx_low_C⟩), ?_, ?_⟩
          · simp only [mem_snocSection, Fin.init_snoc, Fin.snoc_last]
            exact ⟨hx_low_C, trivial⟩
          · simp only [mem_snocSection, Fin.init_snoc, Fin.snoc_last]
            exact ⟨hx_low_D', (by
              have h := stackFun_eq_of_minimal_inter_nonempty hmin hmin' hC_low hD'
                hx_low_C hx_low_D' (r.cast hm_low.symm)
              simpa [f_low] using h.symm)⟩
        · refine ⟨Fin.snoc x₀ (f_mid r ⟨x₀, hx₀_mid⟩), ?_, ?_⟩
          · simp only [mem_snocSection, Fin.init_snoc, Fin.snoc_last]
            exact ⟨hx₀_mid, trivial⟩
          · simp only [mem_snocSection, Fin.init_snoc, Fin.snoc_last]
            exact ⟨hx₀D', (by
              have h := stackFun_eq_of_minimal_inter_nonempty hmin hmin' hC_mid hD'
                hx₀_mid hx₀D' (r.cast hm_mid.symm)
              simpa [f_mid] using h.symm)⟩
        · refine ⟨Fin.snoc x_high (f_high r ⟨x_high, hx_high_C⟩), ?_, ?_⟩
          · simp only [mem_snocSection, Fin.init_snoc, Fin.snoc_last]
            exact ⟨hx_high_C, trivial⟩
          · simp only [mem_snocSection, Fin.init_snoc, Fin.snoc_last]
            exact ⟨hx_high_D', (by
              have h := stackFun_eq_of_minimal_inter_nonempty hmin hmin' hC_high hD'
                hx_high_C hx_high_D' (r.cast hm_high.symm)
              simpa [f_high] using h.symm)⟩
      · rw [hsect_union l]
        have hE' : snocSector D' (𝒞'.toCAD.stackFun D') l ∈ 𝒞'.toCAD.cells := by
          have hm := snocSector_mem_snocStackCells (𝒞'.toCAD.stackFun D') l
          rw [← 𝒞'.toCAD.cells_over_eq_snocStackCells hD'] at hm
          exact hm.1
        have hmeet_sector {B : Set (Fin 1 → ℝ)} {fB : Fin m → B → ℝ}
            (hB : B ∈ 𝒞₁.cells) (hBmono : ∀ z, StrictMono fun i ↦ fB i z)
            {x : Fin 1 → ℝ} (hxB : x ∈ B) (hxD' : x ∈ D')
            (hagree : ∀ i : Fin m, fB i ⟨x, hxB⟩ = 𝒞'.toCAD.stackFun D' i ⟨x, hxD'⟩) :
            (snocSector B fB l ∩ snocSector D' (𝒞'.toCAD.stackFun D') l).Nonempty := by
          let _ := hB
          obtain ⟨y, hy⟩ := (fiber_snocSector_infinite hBmono l hxB).nonempty
          refine ⟨Fin.snoc x y, mem_fiber.1 hy, ?_⟩
          have hy' := mem_snocSector.1 (mem_fiber.1 hy)
          simp only [Fin.init_snoc, Fin.snoc_last] at hy'
          simp only [mem_snocSector, Fin.init_snoc, Fin.snoc_last]
          exact ⟨hxD', fun i hi ↦ by rw [← hagree i]; exact hy'.2.1 i hi,
            fun i hi ↦ by rw [← hagree i]; exact hy'.2.2 i hi⟩
        refine htriple_adapted
          (hmem_low_cell _ (snocSector_mem_snocStackCells f_low l))
          (hmem_mid_cell _ (snocSector_mem_snocStackCells f_mid l))
          (hmem_high_cell _ (snocSector_mem_snocStackCells f_high l)) hE' ?_ ?_ ?_
        · exact hmeet_sector hC_low hf_low_stack.strictMono hx_low_C hx_low_D' fun i ↦ by
            have h := stackFun_eq_of_minimal_inter_nonempty hmin hmin' hC_low hD'
              hx_low_C hx_low_D' (i.cast hm_low.symm)
            simpa [f_low] using h
        · exact hmeet_sector hC_mid hf_mid_stack.strictMono hx₀_mid hx₀D' fun i ↦ by
            have h := stackFun_eq_of_minimal_inter_nonempty hmin hmin' hC_mid hD'
              hx₀_mid hx₀D' (i.cast hm_mid.symm)
            simpa [f_mid] using h
        · exact hmeet_sector hC_high hf_high_stack.strictMono hx_high_C hx_high_D' fun i ↦ by
            have h := stackFun_eq_of_minimal_inter_nonempty hmin hmin' hC_high hD'
              hx_high_C hx_high_D' (i.cast hm_high.symm)
            simpa [f_high] using h
    · rw [hcells_other C hM,
        ← 𝒞.toCAD.cells_over_eq_snocStackCells (hother_mem C hC hM)] at hEC
      exact (CAD.isAdapted_iff_subset_or_disjoint.1 𝒞.adapted) _ hEC.1
  -- Show `𝒞coarse ≤ 𝒞.toCAD` and `𝒞coarse ≠ 𝒞.toCAD`, contradicting minimality of `𝒞`.
  have hle : 𝒞coarse ≤ 𝒞.toCAD := by
    rw [CAD.le_iff_exists_sUnion]
    intro E hE
    rw [CAD.ofStacks_cells] at hE
    obtain ⟨C, hC, hEC⟩ := mem_iUnion₂.1 hE
    by_cases hM : C = C_merged
    · subst hM
      rw [hcells_M, mem_snocStackCells] at hEC
      rcases hEC with ⟨r, rfl⟩ | ⟨l, rfl⟩
      · rw [hsec_union r]
        refine ⟨{snocSection C_low f_low r, snocSection C_mid f_mid r,
          snocSection C_high f_high r}, ?_, by simp [union_assoc]⟩
        intro F hF
        rcases hF with rfl | rfl | rfl
        · exact hmem_low_cell _ (snocSection_mem_snocStackCells f_low r)
        · exact hmem_mid_cell _ (snocSection_mem_snocStackCells f_mid r)
        · exact hmem_high_cell _ (snocSection_mem_snocStackCells f_high r)
      · rw [hsect_union l]
        refine ⟨{snocSector C_low f_low l, snocSector C_mid f_mid l,
          snocSector C_high f_high l}, ?_, by simp [union_assoc]⟩
        intro F hF
        rcases hF with rfl | rfl | rfl
        · exact hmem_low_cell _ (snocSector_mem_snocStackCells f_low l)
        · exact hmem_mid_cell _ (snocSector_mem_snocStackCells f_mid l)
        · exact hmem_high_cell _ (snocSector_mem_snocStackCells f_high l)
    · rw [hcells_other C hM,
        ← 𝒞.toCAD.cells_over_eq_snocStackCells (hother_mem C hC hM)] at hEC
      exact ⟨{E}, singleton_subset_iff.2 hEC.1, (sUnion_singleton _).symm⟩
  have hEq : (⟨𝒞coarse, h𝒞coarse_adapted⟩ : AdaptedCAD S) = 𝒞 := (isMinimalCAD_iff.1 hmin) _ hle
  have hproj_eq : 𝒞base = 𝒞₁ := by
    have h1 := congrArg (fun A : AdaptedCAD S ↦ A.toCAD.project) hEq
    simpa [𝒞coarse, CAD.project_ofStacks] using h1
  have hcells_eq : snocStackCells univ (fun i ↦ θ₁' (j₀.succAbove i)) = snocStackCells univ θ₁ := by
    rw [← h𝒞base_cells, hproj_eq, ← 𝒞₁.cells_over_eq_snocStackCells huniv₁]
    ext C
    simp only [mem_sep_iff]
    refine ⟨fun hC ↦ ⟨hC, ?_⟩, fun h ↦ h.1⟩
    have hmem : Fin.init '' C ∈ 𝒞₁.project.cells := by
      rw [CAD.project_cells]; exact mem_image_of_mem _ hC
    rw [isCAD_zero_iff.1 𝒞₁.project.isCAD, mem_singleton_iff] at hmem
    exact hmem
  obtain ⟨hcount, -⟩ := snocStack_unique (univ_nonempty) (hθ₁'_stack.removeSection j₀).strictMono
    hθ₁_stack.strictMono hcells_eq
  omega

/-- Any two minimal CADs adapted to a subset `S ⊆ ℝ²` coincide. -/
theorem minimalCAD_eq_dim2 {S : Set (Fin 2 → ℝ)} {𝒞 𝒞' : AdaptedCAD S}
    (hmin : IsMinimalCAD 𝒞) (hmin' : IsMinimalCAD 𝒞') : 𝒞 = 𝒞' := by
  apply AdaptedCAD.ext
  have hsub₁ := dim2_level1_sections_subset hmin hmin'
  have hsub₂ := dim2_level1_sections_subset hmin' hmin
  have hrange : range (fun i ↦ 𝒞.toCAD.project.stackFun univ i ⟨Fin.elim0, mem_univ _⟩) =
      range (fun j ↦ 𝒞'.toCAD.project.stackFun univ j ⟨Fin.elim0, mem_univ _⟩) :=
    Subset.antisymm hsub₁ hsub₂
  have huniv₁ : (univ : Set (Fin 0 → ℝ)) ∈ 𝒞.toCAD.project.project.cells := by
    rw [isCAD_zero_iff.1 𝒞.toCAD.project.project.isCAD]; exact mem_singleton _
  have huniv'₁ : (univ : Set (Fin 0 → ℝ)) ∈ 𝒞'.toCAD.project.project.cells := by
    rw [isCAD_zero_iff.1 𝒞'.toCAD.project.project.isCAD]; exact mem_singleton _
  have hmono₁ : StrictMono fun i ↦ 𝒞.toCAD.project.stackFun univ i ⟨Fin.elim0, mem_univ _⟩ :=
    (𝒞.toCAD.project.isSnocSemialgebraicStack_stackFun huniv₁).strictMono _
  have hmono₂ : StrictMono fun j ↦ 𝒞'.toCAD.project.stackFun univ j ⟨Fin.elim0, mem_univ _⟩ :=
    (𝒞'.toCAD.project.isSnocSemialgebraicStack_stackFun huniv'₁).strictMono _
  have hu : 𝒞.toCAD.project.stackCount univ = 𝒞'.toCAD.project.stackCount univ := by
    have h1 := Set.ncard_range_of_injective hmono₁.injective
    have h2 := Set.ncard_range_of_injective hmono₂.injective
    rw [hrange] at h1
    simpa [Nat.card_eq_fintype_card] using h1.symm.trans h2
  have hfun₁ : ∀ (i : Fin (𝒞.toCAD.project.stackCount univ))
      (x : (univ : Set (Fin 0 → ℝ))),
      𝒞.toCAD.project.stackFun univ i x =
        𝒞'.toCAD.project.stackFun univ (i.cast hu) x := by
    intro i x
    have hx : x = ⟨Fin.elim0, mem_univ _⟩ := by
      apply Subtype.ext; funext a; exact Fin.elim0 a
    rw [hx]
    suffices h : ∀ (m : ℕ) (k : Fin (𝒞.toCAD.project.stackCount univ)), k.val = m →
        𝒞.toCAD.project.stackFun univ k ⟨Fin.elim0, mem_univ _⟩ =
          𝒞'.toCAD.project.stackFun univ (k.cast hu) ⟨Fin.elim0, mem_univ _⟩ from h i.val i rfl
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro k hkm
      have hle1 : 𝒞'.toCAD.project.stackFun univ (k.cast hu) ⟨Fin.elim0, mem_univ _⟩ ≤
          𝒞.toCAD.project.stackFun univ k ⟨Fin.elim0, mem_univ _⟩ := by
        have hmem : 𝒞.toCAD.project.stackFun univ k ⟨Fin.elim0, mem_univ _⟩ ∈
            range (fun r : Fin (𝒞.toCAD.project.stackCount univ) ↦
              𝒞'.toCAD.project.stackFun univ (r.cast hu) ⟨Fin.elim0, mem_univ _⟩) := by
          have := hrange ▸ mem_range_self k
          rcases this with ⟨r, hr⟩
          exact ⟨r.cast hu.symm, by simpa using hr⟩
        obtain ⟨r, hr⟩ := hmem
        have hkr : k ≤ r := by
          by_contra hlt
          push Not at hlt
          have heq := ih r.val (hkm ▸ hlt) r rfl
          exact ((hmono₁ hlt).ne (heq.trans hr)).elim
        exact (hmono₂.monotone (show k.cast hu ≤ r.cast hu from hkr)).trans hr.le
      have hle2 : 𝒞.toCAD.project.stackFun univ k ⟨Fin.elim0, mem_univ _⟩ ≤
          𝒞'.toCAD.project.stackFun univ (k.cast hu) ⟨Fin.elim0, mem_univ _⟩ := by
        have hmem : 𝒞'.toCAD.project.stackFun univ (k.cast hu) ⟨Fin.elim0, mem_univ _⟩ ∈
            range (fun r ↦ 𝒞.toCAD.project.stackFun univ r ⟨Fin.elim0, mem_univ _⟩) :=
          hrange.symm ▸ mem_range_self (k.cast hu)
        obtain ⟨r, hr⟩ := hmem
        have hkr : k ≤ r := by
          by_contra hlt
          push Not at hlt
          have heq := ih r.val (hkm ▸ hlt) r rfl
          exact ((hmono₂ (show r.cast hu < k.cast hu from hlt)).ne (heq.symm.trans hr)).elim
        exact (hmono₁.monotone hkr).trans hr.le
      exact le_antisymm hle2 hle1
  have hproj : 𝒞.toCAD.project = 𝒞'.toCAD.project := by
    have hproj0 : 𝒞.toCAD.project.project = 𝒞'.toCAD.project.project := by
      ext C
      rw [isCAD_zero_iff.1 𝒞.toCAD.project.project.isCAD,
        isCAD_zero_iff.1 𝒞'.toCAD.project.project.isCAD]
    refine CAD.eq_of_project_eq_of_stackFun_eq hproj0 ?_ ?_
    · intro C hC
      rw [isCAD_zero_iff.1 𝒞.toCAD.project.project.isCAD, mem_singleton_iff] at hC
      exact hC ▸ hu
    · intro C hC i x
      rw [isCAD_zero_iff.1 𝒞.toCAD.project.project.isCAD, mem_singleton_iff] at hC
      subst hC
      exact hfun₁ i x
  have hcount : ∀ C ∈ 𝒞.toCAD.project.cells,
      𝒞.toCAD.stackCount C = 𝒞'.toCAD.stackCount C := by
    intro C hC
    have hC' : C ∈ 𝒞'.toCAD.project.cells := hproj ▸ hC
    have hne : (C ∩ C).Nonempty := by
      rw [inter_self]
      exact 𝒞.toCAD.project.isCAD.nonempty_of_mem hC
    exact stackCount_eq_of_minimal_inter_nonempty hmin hmin' hC hC' hne
  refine CAD.eq_of_project_eq_of_stackFun_eq hproj hcount fun C hC i x ↦ ?_
  have hC' : C ∈ 𝒞'.toCAD.project.cells := hproj ▸ hC
  exact stackFun_eq_of_minimal_inter_nonempty hmin hmin' hC hC' x.2 x.2 i

/-- **Theorem `\ref{thrm:existenceMinimum}`, dimension 2** (`main.tex:367`): for every
semialgebraic set `S ⊆ ℝ²`, the poset `CAD(S)` has a minimum. -/
theorem exists_minimumCAD_dim2 {S : Set (Fin 2 → ℝ)} (hS : TauCeti.IsSemialgebraic S) :
    ∃ ℳ : AdaptedCAD S, IsMinimumCAD ℳ := by
  obtain ⟨𝒞₀⟩ := exists_adaptedCAD hS
  obtain ⟨ℳ, hℳmin, -⟩ := exists_minimalCAD_le 𝒞₀
  exact existsUnique_minimalCAD_iff_exists_minimumCAD.1
    ⟨ℳ, hℳmin, fun ℳ' hℳ'min ↦ minimalCAD_eq_dim2 hℳ'min hℳmin⟩

/-- **Theorem `\ref{thrm:existenceMinimum}`** (`main.tex:367`): for every semialgebraic set `S`
of `ℝ¹` or `ℝ²`, the poset `CAD(S)` has a minimum. -/
theorem exists_minimumCAD_of_one_or_two {n : ℕ} (hn : n = 1 ∨ n = 2)
    {S : Set (Fin n → ℝ)} (hS : TauCeti.IsSemialgebraic S) :
    ∃ ℳ : AdaptedCAD S, IsMinimumCAD ℳ := by
  rcases hn with rfl | rfl
  · exact exists_minimumCAD_dim1 hS
  · exact exists_minimumCAD_dim2 hS

end Papers.arxiv_2411_13218
