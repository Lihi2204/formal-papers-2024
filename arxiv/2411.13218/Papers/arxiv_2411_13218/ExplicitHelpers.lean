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

public import Papers.arxiv_2411_13218.Reduction
import Papers.arxiv_2411_13218.Minimal
import Papers.arxiv_2411_13218.Restrict
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# Explicit CAD Constructions, Tree-Rule Shapes, and Discontinuity Obstructions

Reusable helpers for constructing concrete adapted CADs and proving minimality or non-lifting of
tree reduction rules across the examples of *On Minimal and Minimum Cylindrical Algebraic
Decompositions* (`arXiv:2411.13218`): the Trousers `𝕋`, higher-dimensional `𝕋_n`, closed
examples `𝒰` and `ℬ`, and the unit disk `S`.

## Main definitions

* `Papers.arxiv_2411_13218.CAD.ofLevel1`: 1D CAD from a strictly increasing tuple of cut points.
* `Papers.arxiv_2411_13218.trousersCAD₁_lvl2`, `trousersCAD₂_lvl1`, `trousersCAD₂_lvl2`: shared
  level-1 and level-2 base CADs for `𝕋` and `𝒰`.

## Main results

* `Papers.arxiv_2411_13218.CAD.stackCount_and_cell_of_eq_ofStacks`: extracts `stackCount` and
  `stackCell` directly for any CAD equal to `CAD.ofStacks`.
* `Papers.arxiv_2411_13218.not_mem_cells_of_discontinuous_graph`: discontinuity obstruction
  preventing a merged section with discontinuous fiber from being a CAD cell.
* `Papers.arxiv_2411_13218.isTreeRedRule_trousers1_shape`, `isTreeRedRule_trousers2_shape`,
  `tree_eq_of_over_trousersCAD₁_lvl2`, `tree_eq_of_over_trousersCAD₂_lvl2`,
  `merged_section_mem_of_cadRedRule_trousers1`, `merged_section_mem_of_cadRedRule_trousers2`,
  `sUnion_trousers1_sections_eq`, `sUnion_trousers2_sections_eq`: shared tree and reduction
  machinery for `𝕋` and `𝒰`.
* `Papers.arxiv_2411_13218.snoc2_zero`, `snoc2_one`, `snoc2_two`: coordinate projection
  identities for `Fin.snoc` on `Fin 3 → ℝ` shared across the 3D examples.
-/

open Set Function Filter Topology

public section

namespace Papers.arxiv_2411_13218

/-! ### Semialgebraicity and explicit stack helpers -/

/-- A coordinate equality `{x | x i = c}` is semialgebraic. -/
theorem isSemialgebraic_coord_eq {n : ℕ} (i : Fin n) (c : ℝ) :
    TauCeti.IsSemialgebraic {x : Fin n → ℝ | x i = c} := by
  simpa [MvPolynomial.eval_X, MvPolynomial.eval_C] using
    TauCeti.isSemialgebraic_eval_eq (MvPolynomial.X i) (MvPolynomial.C c)

/-- A strict coordinate upper bound `{x | x i < c}` is semialgebraic. -/
theorem isSemialgebraic_coord_lt {n : ℕ} (i : Fin n) (c : ℝ) :
    TauCeti.IsSemialgebraic {x : Fin n → ℝ | x i < c} := by
  simpa [MvPolynomial.eval_X, MvPolynomial.eval_C] using
    TauCeti.isSemialgebraic_eval_lt (MvPolynomial.X i) (MvPolynomial.C c)

/-- A non-strict coordinate upper bound `{x | x i ≤ c}` is semialgebraic. -/
theorem isSemialgebraic_coord_le {n : ℕ} (i : Fin n) (c : ℝ) :
    TauCeti.IsSemialgebraic {x : Fin n → ℝ | x i ≤ c} := by
  simpa [MvPolynomial.eval_X, MvPolynomial.eval_C] using
    TauCeti.isSemialgebraic_eval_le (MvPolynomial.X i) (MvPolynomial.C c)

/-- A strict coordinate lower bound `{x | c < x i}` is semialgebraic. -/
theorem isSemialgebraic_coord_gt {n : ℕ} (i : Fin n) (c : ℝ) :
    TauCeti.IsSemialgebraic {x : Fin n → ℝ | c < x i} := by
  simpa [MvPolynomial.eval_X, MvPolynomial.eval_C] using
    TauCeti.isSemialgebraic_eval_lt (MvPolynomial.C c) (MvPolynomial.X i)

/-- A non-strict coordinate lower bound `{x | c ≤ x i}` is semialgebraic. -/
theorem isSemialgebraic_coord_ge {n : ℕ} (i : Fin n) (c : ℝ) :
    TauCeti.IsSemialgebraic {x : Fin n → ℝ | c ≤ x i} := by
  simpa [MvPolynomial.eval_X, MvPolynomial.eval_C] using
    TauCeti.isSemialgebraic_eval_le (MvPolynomial.C c) (MvPolynomial.X i)

/-- The preimage of a semialgebraic set under `Fin.init` is semialgebraic. -/
theorem isSemialgebraic_preimage_init {n : ℕ} {s : Set (Fin n → ℝ)}
    (hs : TauCeti.IsSemialgebraic s) :
    TauCeti.IsSemialgebraic (Fin.init ⁻¹' s : Set (Fin (n + 1) → ℝ)) :=
  hs.preimage_comp Fin.castSucc

/-- The preimage of a semialgebraic set under `projFirst k hk` is semialgebraic. -/
theorem isSemialgebraic_preimage_projFirst {n k : ℕ} (hk : k ≤ n) {s : Set (Fin k → ℝ)}
    (hs : TauCeti.IsSemialgebraic s) :
    TauCeti.IsSemialgebraic (projFirst k hk ⁻¹' s) := by
  have heq : projFirst k hk = fun x (i : Fin k) ↦ x ⟨i.val, by omega⟩ :=
    funext fun x ↦ funext fun i ↦ projFirst_apply hk x i
  rw [heq]
  exact hs.preimage_comp (fun i : Fin k ↦ (⟨i.val, by omega⟩ : Fin n))

/-- The `0`-th coordinate of `Fin.snoc q z` for `q : Fin 2 → ℝ`. -/
theorem snoc2_zero (q : Fin 2 → ℝ) (z : ℝ) :
    (Fin.snoc q z : Fin 3 → ℝ) 0 = q 0 :=
  Fin.snoc_castSucc (α := fun _ ↦ ℝ) z q 0

/-- The `1`-st coordinate of `Fin.snoc q z` for `q : Fin 2 → ℝ`. -/
theorem snoc2_one (q : Fin 2 → ℝ) (z : ℝ) :
    (Fin.snoc q z : Fin 3 → ℝ) 1 = q 1 :=
  Fin.snoc_castSucc (α := fun _ ↦ ℝ) z q 1

/-- The `2`-nd coordinate of `Fin.snoc q z` for `q : Fin 2 → ℝ`. -/
theorem snoc2_two (q : Fin 2 → ℝ) (z : ℝ) :
    (Fin.snoc q z : Fin 3 → ℝ) 2 = z :=
  Fin.snoc_last (α := fun _ ↦ ℝ) z q

/-- The `0`-th cell of a 1-section stack is its lower sector `0`. -/
theorem snocStackCell_single_zero {n : ℕ} (C : Set (Fin n → ℝ)) (θ : Fin 1 → C → ℝ) :
    snocStackCell C θ 0 = snocSector C θ 0 :=
  snocStackCell_of_even C θ 0 (by decide)

/-- The `1`-st cell of a 1-section stack is its section `0`. -/
theorem snocStackCell_single_one {n : ℕ} (C : Set (Fin n → ℝ)) (θ : Fin 1 → C → ℝ) :
    snocStackCell C θ 1 = snocSection C θ 0 :=
  snocStackCell_of_odd C θ 1 (by decide)

/-- The `2`-nd cell of a 1-section stack is its upper sector `1`. -/
theorem snocStackCell_single_two {n : ℕ} (C : Set (Fin n → ℝ)) (θ : Fin 1 → C → ℝ) :
    snocStackCell C θ 2 = snocSector C θ 1 :=
  snocStackCell_of_even C θ 2 (by decide)

/-- The empty (`0`-section) stack over any semialgebraic base `C` is a semialgebraic stack. -/
theorem isSnocSemialgebraicStack_empty {n : ℕ} {C : Set (Fin n → ℝ)}
    (hC : TauCeti.IsSemialgebraic C) :
    IsSnocSemialgebraicStack C (Fin.elim0 : Fin 0 → C → ℝ) := by
  refine ⟨fun i ↦ Fin.elim0 i, fun _ i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun j ↦ ?_⟩
  have heq : snocSector C (Fin.elim0 : Fin 0 → C → ℝ) j = Fin.init ⁻¹' C := by
    ext y
    simp only [mem_snocSector, mem_preimage]
    exact ⟨fun ⟨h, _, _⟩ ↦ h, fun h ↦ ⟨h, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩⟩
  rw [heq]
  exact isSemialgebraic_preimage_init hC

/-- A stack of constant section functions `a : Fin k → ℝ` (`StrictMono a`) over a semialgebraic
base `C` is a semialgebraic stack. -/
theorem isSnocSemialgebraicStack_const {n k : ℕ} {C : Set (Fin n → ℝ)}
    (hC : TauCeti.IsSemialgebraic C) (a : Fin k → ℝ) (ha : StrictMono a) :
    IsSnocSemialgebraicStack C (fun i _ ↦ a i) := by
  refine ⟨fun _ ↦ continuous_const, fun _ ↦ ha, fun i ↦ ?_, fun j ↦ ?_⟩
  · have heq : snocSection C (fun r _ ↦ a r) i =
        Fin.init ⁻¹' C ∩ {y : Fin (n + 1) → ℝ | y (Fin.last n) = a i} := by
      ext y; simp [mem_snocSection, eq_comm]
    rw [heq]
    exact (isSemialgebraic_preimage_init hC).inter (isSemialgebraic_coord_eq (Fin.last n) (a i))
  · have heq : snocSector C (fun r _ ↦ a r) j =
        Fin.init ⁻¹' C ∩
          (⋂ i : Fin k, if i.castSucc < j then {y | a i < y (Fin.last n)} else univ) ∩
          (⋂ i : Fin k, if j ≤ i.castSucc then {y | y (Fin.last n) < a i} else univ) := by
      ext y
      simp only [mem_snocSector, mem_inter_iff, mem_preimage, mem_iInter]
      constructor
      · rintro ⟨hy, h1, h2⟩
        refine ⟨⟨hy, fun i ↦ ?_⟩, fun i ↦ ?_⟩
        · split_ifs with hi
          · exact h1 i hi
          · trivial
        · split_ifs with hi
          · exact h2 i hi
          · trivial
      · rintro ⟨⟨hy, h1⟩, h2⟩
        refine ⟨hy, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
        · simpa [hi] using h1 i
        · simpa [hi] using h2 i
    rw [heq]
    refine ((isSemialgebraic_preimage_init hC).inter (.iInter fun i ↦ ?_)).inter
      (.iInter fun i ↦ ?_)
    · split_ifs
      · exact isSemialgebraic_coord_gt (Fin.last n) (a i)
      · exact TauCeti.isSemialgebraic_univ
    · split_ifs
      · exact isSemialgebraic_coord_lt (Fin.last n) (a i)
      · exact TauCeti.isSemialgebraic_univ

/-- A 1-section stack over `C` given directly by a continuous function `f` with semialgebraic graph
and lower/upper sectors. -/
theorem isSnocSemialgebraicStack_single {n : ℕ} {C : Set (Fin n → ℝ)} (f : C → ℝ)
    (hf_cont : Continuous f)
    (hsec : TauCeti.IsSemialgebraic (snocSection C (fun _ : Fin 1 ↦ f) 0))
    (hlo : TauCeti.IsSemialgebraic (snocSector C (fun _ : Fin 1 ↦ f) 0))
    (hhi : TauCeti.IsSemialgebraic (snocSector C (fun _ : Fin 1 ↦ f) 1)) :
    IsSnocSemialgebraicStack C (fun _ : Fin 1 ↦ f) := by
  refine ⟨fun _ ↦ hf_cont, fun _ a b hab ↦ absurd hab (by omega), fun i ↦ ?_, fun j ↦ ?_⟩
  · have hi0 : i = 0 := Fin.eq_zero i
    subst hi0
    exact hsec
  · fin_cases j
    · exact hlo
    · exact hhi

/-- Build a 1D CAD of `ℝ¹` from a strictly increasing tuple `a : Fin k → ℝ` of cut points. -/
noncomputable def CAD.ofLevel1 {k : ℕ} (a : Fin k → ℝ) (ha : StrictMono a) : CAD 1 :=
  CAD.ofStacks (CAD.trivial 0) (fun _ ↦ k) (fun _ ↦ fun i _ ↦ a i)
    (fun _ hC ↦ isSnocSemialgebraicStack_const
      ((CAD.trivial 0).isCAD.isSemialgebraic hC) a ha)

/-- `CAD.ofLevel1` cells are the stack cells over `univ` determined by `a`. -/
theorem CAD.ofLevel1_cells {k : ℕ} (a : Fin k → ℝ) (ha : StrictMono a) :
    (CAD.ofLevel1 a ha).cells =
      range (snocStackCell (univ : Set (Fin 0 → ℝ)) (fun i _ ↦ a i)) := by
  simp only [CAD.ofLevel1, CAD.ofStacks_cells, CAD.trivial_cells, mem_singleton_iff,
    iUnion_iUnion_eq_left, range_snocStackCell]

/-- `CAD.ofLevel1` equals its defining `CAD.ofStacks`. -/
theorem CAD.ofLevel1_eq_ofStacks {k : ℕ} (a : Fin k → ℝ) (ha : StrictMono a) :
    CAD.ofLevel1 a ha =
      CAD.ofStacks (CAD.trivial 0) (fun _ ↦ k) (fun _ ↦ fun i _ ↦ a i)
        (fun _ hC ↦ isSnocSemialgebraicStack_const
          ((CAD.trivial 0).isCAD.isSemialgebraic hC) a ha) := by
  rfl

/-- Exact stack count and cells of `CAD.ofStacks 𝒟 k θ hθ` over any base cell `C ∈ 𝒟.cells`. -/
theorem CAD.ofStacks_stackCount_and_cell {n : ℕ} (𝒟 : CAD n)
    (k : Set (Fin n → ℝ) → ℕ)
    (θ : ∀ C : Set (Fin n → ℝ), Fin (k C) → C → ℝ)
    (hθ : ∀ C ∈ 𝒟.cells, IsSnocSemialgebraicStack C (θ C))
    {C : Set (Fin n → ℝ)} (hC : C ∈ 𝒟.cells) :
    ∃ hcnt : (CAD.ofStacks 𝒟 k θ hθ).stackCount C = k C,
      ∀ idx : Fin (2 * (CAD.ofStacks 𝒟 k θ hθ).stackCount C + 1),
        (CAD.ofStacks 𝒟 k θ hθ).stackCell C idx =
          snocStackCell C (θ C) (idx.cast (by omega)) := by
  let 𝒞 := CAD.ofStacks 𝒟 k θ hθ
  have hCproj : C ∈ 𝒞.project.cells := by rw [CAD.project_ofStacks]; exact hC
  have hover : {E ∈ 𝒞.cells | Fin.init '' E = C} = snocStackCells C (θ C) := by
    ext E
    simp only [mem_ofPred_eq, 𝒞, CAD.ofStacks_cells, mem_iUnion₂]
    constructor
    · rintro ⟨⟨C', hC', hE⟩, hinit⟩
      have hEq := image_init_of_mem_snocStackCells (hθ C' hC').strictMono hE
      rw [hEq] at hinit
      subst hinit
      exact hE
    · intro hE
      exact ⟨⟨C, hC, hE⟩, image_init_of_mem_snocStackCells (hθ C hC).strictMono hE⟩
  obtain ⟨hcnt, hfun⟩ := 𝒞.stackFun_unique hCproj (hθ C hC).strictMono hover
  refine ⟨hcnt, fun idx ↦ ?_⟩
  rw [CAD.stackCell_eq_snocStackCell]
  exact snocStackCell_eq_of_stackFun_eq hcnt hfun idx

/-- Exact stack count and cells for any CAD `𝒞` equal to `CAD.ofStacks 𝒟 k θ hθ`. -/
theorem CAD.stackCount_and_cell_of_eq_ofStacks {n : ℕ} {𝒞 : CAD (n + 1)} {𝒟 : CAD n}
    {k : Set (Fin n → ℝ) → ℕ}
    {θ : ∀ C : Set (Fin n → ℝ), Fin (k C) → C → ℝ}
    {hθ : ∀ C ∈ 𝒟.cells, IsSnocSemialgebraicStack C (θ C)}
    (h𝒞 : 𝒞 = CAD.ofStacks 𝒟 k θ hθ) {C : Set (Fin n → ℝ)} (hC : C ∈ 𝒟.cells) :
    ∃ hcnt : 𝒞.stackCount C = k C,
      ∀ idx : Fin (2 * 𝒞.stackCount C + 1),
        𝒞.stackCell C idx = snocStackCell C (θ C) (idx.cast (by omega)) := by
  subst h𝒞
  exact CAD.ofStacks_stackCount_and_cell 𝒟 k θ hθ hC

/-- Projection of `CAD.trivial (n + 1)` is `CAD.trivial n`. -/
theorem CAD.project_trivial (n : ℕ) : (CAD.trivial (n + 1)).project = CAD.trivial n := by
  ext C
  rw [CAD.project_cells, CAD.trivial_cells, CAD.trivial_cells]
  simp only [mem_image, mem_singleton_iff]
  have himg : Fin.init '' (univ : Set (Fin (n + 1) → ℝ)) = univ :=
    eq_univ_of_forall fun x ↦ ⟨Fin.snoc x 0, mem_univ _, by simp⟩
  constructor
  · rintro ⟨_, rfl, rfl⟩; exact himg
  · rintro rfl; exact ⟨univ, rfl, himg⟩

/-- Stack count and unique cell of any CAD `𝒞` equal to `CAD.trivial (n + 1)`. -/
theorem CAD.trivial_stackCount_and_cell {n : ℕ} {𝒞 : CAD (n + 1)}
    (h𝒞 : 𝒞 = CAD.trivial (n + 1)) :
    𝒞.stackCount univ = 0 ∧
      ∀ idx : Fin (2 * 𝒞.stackCount univ + 1), 𝒞.stackCell univ idx = univ := by
  subst h𝒞
  have hproj : (univ : Set (Fin n → ℝ)) ∈ (CAD.trivial (n + 1)).project.cells := by
    rw [CAD.project_trivial, CAD.trivial_cells]; exact rfl
  have hover : {E ∈ (CAD.trivial (n + 1)).cells | Fin.init '' E = univ} =
      snocStackCells (univ : Set (Fin n → ℝ))
        (Fin.elim0 : Fin 0 → ↑(univ : Set (Fin n → ℝ)) → ℝ) := by
    ext E
    simp only [mem_ofPred_eq, CAD.trivial_cells, mem_singleton_iff, mem_snocStackCells]
    constructor
    · rintro ⟨rfl, -⟩
      right; refine ⟨0, ?_⟩
      ext y; simp [mem_snocSector]
    · rintro (⟨i, _⟩ | ⟨j, rfl⟩)
      · exact Fin.elim0 i
      · refine ⟨by ext y; simp [mem_snocSector], eq_univ_of_forall fun x ↦
          ⟨Fin.snoc x 0, by simp [mem_snocSector], by simp⟩⟩
  refine ⟨((CAD.trivial (n + 1)).stackFun_unique hproj
    (fun _ i ↦ Fin.elim0 i) hover).1, fun idx ↦ ?_⟩
  have hmem := (CAD.trivial (n + 1)).stackCell_mem hproj idx
  rw [CAD.trivial_cells] at hmem
  exact hmem

/-! ### Discontinuity obstruction -/

/-- Discontinuity obstruction for CAD cells: if `E ⊆ ℝᵐ⁺¹` has singleton vertical fibers over
`Fin.init '' E`, yet along a sequence `u k → x₀` in `Fin.init '' E` the fiber values `w k` fail to
converge to the fiber value `z₀` over `x₀`, then `E` cannot be a cell of any CAD of `ℝᵐ⁺¹`. -/
theorem not_mem_cells_of_discontinuous_graph {m : ℕ} {𝒟 : CAD (m + 1)}
    {E : Set (Fin (m + 1) → ℝ)} (hE : E ∈ 𝒟.cells)
    (hfib : ∀ x ∈ Fin.init '' E, ∃! z : ℝ, Fin.snoc x z ∈ E)
    {x₀ : Fin m → ℝ} (hx₀ : x₀ ∈ Fin.init '' E) {z₀ : ℝ} (hz₀ : Fin.snoc x₀ z₀ ∈ E)
    {u : ℕ → Fin m → ℝ} (hu_mem : ∀ k, u k ∈ Fin.init '' E)
    (hu_lim : Tendsto u atTop (𝓝 x₀))
    {w : ℕ → ℝ} (hw_mem : ∀ k, Fin.snoc (u k) (w k) ∈ E)
    (hw_not : ¬ Tendsto w atTop (𝓝 z₀)) :
    False := by
  set B := Fin.init '' E
  have hB : B ∈ 𝒟.project.cells := by rw [CAD.project_cells]; exact mem_image_of_mem _ hE
  have hEst : E ∈ snocStackCells B (𝒟.stackFun B) := by
    rw [← 𝒟.cells_over_eq_snocStackCells hB]; exact ⟨hE, rfl⟩
  rcases mem_snocStackCells.1 hEst with ⟨i, hEq⟩ | ⟨j, hEq⟩
  · have hcont : Continuous (𝒟.stackFun B i) :=
      (𝒟.isSnocSemialgebraicStack_stackFun hB).continuous i
    have hz₀_eq : 𝒟.stackFun B i ⟨x₀, hx₀⟩ = z₀ := by
      have hz₀' : Fin.snoc x₀ z₀ ∈ snocSection B (𝒟.stackFun B) i := hEq.symm ▸ hz₀
      simpa using (mem_snocSection.1 hz₀').2
    have hw_eq : ∀ k, 𝒟.stackFun B i ⟨u k, hu_mem k⟩ = w k := by
      intro k
      have hwk' : Fin.snoc (u k) (w k) ∈ snocSection B (𝒟.stackFun B) i := hEq.symm ▸ hw_mem k
      simpa using (mem_snocSection.1 hwk').2
    have hsub_lim : Tendsto (fun k ↦ (⟨u k, hu_mem k⟩ : B)) atTop (𝓝 ⟨x₀, hx₀⟩) :=
      tendsto_subtype_rng.2 hu_lim
    have hlim : Tendsto w atTop (𝓝 z₀) := by
      have h := (hcont.tendsto ⟨x₀, hx₀⟩).comp hsub_lim
      simp only [Function.comp_def, hw_eq, hz₀_eq] at h
      exact h
    exact hw_not hlim
  · have hinf : (fiber E x₀).Infinite :=
      hEq ▸ fiber_snocSector_infinite (𝒟.isSnocSemialgebraicStack_stackFun hB).strictMono j hx₀
    obtain ⟨z, _, huniq⟩ := hfib x₀ hx₀
    have hsub : fiber E x₀ ⊆ {z} := fun t ht ↦ huniq t (mem_fiber.1 ht)
    exact hinf ((finite_singleton z).subset hsub)

/-! ### Generic tree-rule shape classifications -/

/-- A 1-section depth-1 tree with two unequal adjacent leaves has no tree reduction rules. -/
theorem not_isTreeRedRule_depth1 {b₀ b₁ b₂ : Bool} (h : b₀ ≠ b₁ ∨ b₁ ≠ b₂) (B : List ℕ) :
    ¬ IsTreeRedRule (CADTree.node 1 ![.leaf b₀, .leaf b₁, .leaf b₂]) B := by
  cases B with
  | nil => exact not_isTreeRedRule_nil _
  | cons a rest =>
    cases rest with
    | nil =>
      rw [isTreeRedRule_singleton_iff]
      rintro ⟨ha, h1, h2⟩
      have ha2 : a = 2 := by omega
      subst ha2
      rcases h with hne | hne
      · exact hne (CADTree.leaf.inj h1)
      · exact hne (CADTree.leaf.inj h2)
    | cons b rest' =>
      rw [isTreeRedRule_cons_cons_iff]
      rintro ⟨ha, hb⟩
      have ha3 : a = 1 ∨ a = 2 ∨ a = 3 := by omega
      rcases ha3 with rfl | rfl | rfl
      · exact not_isTreeRedRule_leaf b₀ (b :: rest') hb
      · exact not_isTreeRedRule_leaf b₁ (b :: rest') hb
      · exact not_isTreeRedRule_leaf b₂ (b :: rest') hb

/-- Generic tree-rule classification for the `𝒞` (9-cell) tree shape: if `L : CADTree 1` has no
reduction rules, then `Red(node 0 ![node 1 ![L, L, L]]) = {[1, 2]}`. -/
theorem isTreeRedRule_trousers1_shape {L : CADTree 1} (hL : ∀ B, ¬ IsTreeRedRule L B)
    (A : List ℕ) :
    IsTreeRedRule (CADTree.node 0 ![CADTree.node 1 ![L, L, L]]) A ↔ A = [1, 2] := by
  cases A with
  | nil => exact ⟨fun h ↦ (not_isTreeRedRule_nil _ h).elim, fun h ↦ by cases h⟩
  | cons a rest =>
    cases rest with
    | nil =>
      rw [isTreeRedRule_singleton_iff]
      exact ⟨fun ⟨ha, _⟩ ↦ by omega, fun h ↦ by cases h⟩
    | cons b rest' =>
      rw [isTreeRedRule_cons_cons_iff]
      cases rest' with
      | nil =>
        constructor
        · rintro ⟨ha, hb⟩
          have ha1 : a = 1 := by omega
          subst ha1
          change IsTreeRedRule (CADTree.node 1 ![L, L, L]) [b] at hb
          rw [isTreeRedRule_singleton_iff] at hb
          obtain ⟨hb', _⟩ := hb
          have hb2 : b = 2 := by omega
          subst hb2
          rfl
        · intro h
          rcases List.cons.inj h with ⟨rfl, h2⟩
          rcases List.cons.inj h2 with ⟨rfl, _⟩
          refine ⟨by omega, ?_⟩
          change IsTreeRedRule (CADTree.node 1 ![L, L, L]) [2]
          rw [isTreeRedRule_singleton_iff]
          exact ⟨by omega, rfl, rfl⟩
      | cons c rest'' =>
        constructor
        · rintro ⟨ha, hb⟩
          have ha1 : a = 1 := by omega
          subst ha1
          change IsTreeRedRule (CADTree.node 1 ![L, L, L]) (b :: c :: rest'') at hb
          rw [isTreeRedRule_cons_cons_iff] at hb
          obtain ⟨hb', hc⟩ := hb
          have hb3 : b = 1 ∨ b = 2 ∨ b = 3 := by omega
          rcases hb3 with rfl | rfl | rfl <;> exact (hL _ hc).elim
        · intro h; cases h

/-- Generic tree-rule classification for the `𝒞'` (15-cell) tree shape: if `L : CADTree 1` has no
reduction rules, then `Red(node 1 ![node 0 ![L], node 0 ![L], node 1 ![L, L, L]]) = {[3, 2]}`. -/
theorem isTreeRedRule_trousers2_shape {L : CADTree 1} (hL : ∀ B, ¬ IsTreeRedRule L B)
    (A : List ℕ) :
    IsTreeRedRule (CADTree.node 1 ![CADTree.node 0 ![L], CADTree.node 0 ![L],
      CADTree.node 1 ![L, L, L]]) A ↔ A = [3, 2] := by
  cases A with
  | nil => exact ⟨fun h ↦ (not_isTreeRedRule_nil _ h).elim, fun h ↦ by cases h⟩
  | cons a rest =>
    cases rest with
    | nil =>
      rw [isTreeRedRule_singleton_iff]
      constructor
      · rintro ⟨ha, _, h2⟩
        have ha2 : a = 2 := by omega
        subst ha2
        cases h2
      · intro h; cases h
    | cons b rest' =>
      rw [isTreeRedRule_cons_cons_iff]
      cases rest' with
      | nil =>
        constructor
        · rintro ⟨ha, hb⟩
          have ha3 : a = 1 ∨ a = 2 ∨ a = 3 := by omega
          rcases ha3 with rfl | rfl | rfl
          · change IsTreeRedRule (CADTree.node 0 ![L]) [b] at hb
            rw [isTreeRedRule_singleton_iff] at hb; obtain ⟨hb', _⟩ := hb; omega
          · change IsTreeRedRule (CADTree.node 0 ![L]) [b] at hb
            rw [isTreeRedRule_singleton_iff] at hb; obtain ⟨hb', _⟩ := hb; omega
          · change IsTreeRedRule (CADTree.node 1 ![L, L, L]) [b] at hb
            rw [isTreeRedRule_singleton_iff] at hb; obtain ⟨hb', _⟩ := hb
            have hb2 : b = 2 := by omega
            subst hb2
            rfl
        · intro h
          rcases List.cons.inj h with ⟨rfl, h2⟩
          rcases List.cons.inj h2 with ⟨rfl, _⟩
          refine ⟨by omega, ?_⟩
          change IsTreeRedRule (CADTree.node 1 ![L, L, L]) [2]
          rw [isTreeRedRule_singleton_iff]
          exact ⟨by omega, rfl, rfl⟩
      | cons c rest'' =>
        constructor
        · rintro ⟨ha, hb⟩
          have ha3 : a = 1 ∨ a = 2 ∨ a = 3 := by omega
          rcases ha3 with rfl | rfl | rfl
          · change IsTreeRedRule (CADTree.node 0 ![L]) (b :: c :: rest'') at hb
            rw [isTreeRedRule_cons_cons_iff] at hb
            obtain ⟨hb', hc⟩ := hb
            have hb1 : b = 1 := by omega
            subst hb1
            exact (hL _ hc).elim
          · change IsTreeRedRule (CADTree.node 0 ![L]) (b :: c :: rest'') at hb
            rw [isTreeRedRule_cons_cons_iff] at hb
            obtain ⟨hb', hc⟩ := hb
            have hb1 : b = 1 := by omega
            subst hb1
            exact (hL _ hc).elim
          · change IsTreeRedRule (CADTree.node 1 ![L, L, L]) (b :: c :: rest'') at hb
            rw [isTreeRedRule_cons_cons_iff] at hb
            obtain ⟨hb', hc⟩ := hb
            have hb3 : b = 1 ∨ b = 2 ∨ b = 3 := by omega
            rcases hb3 with rfl | rfl | rfl <;> exact (hL _ hc).elim
        · intro h; cases h

/-! ### Shared level-1 and level-2 base CADs for `𝕋` and `𝒰` -/

/-- Half-plane `y < 0` in `ℝ²`. -/
def yNeg : Set (Fin 2 → ℝ) := {q | q 1 < 0}

/-- Membership in `yNeg`. -/
@[simp]
theorem mem_yNeg {q : Fin 2 → ℝ} : q ∈ yNeg ↔ q 1 < 0 := Iff.rfl

/-- Line `y = 0` in `ℝ²`. -/
def yZero : Set (Fin 2 → ℝ) := {q | q 1 = 0}

/-- Membership in `yZero`. -/
@[simp]
theorem mem_yZero {q : Fin 2 → ℝ} : q ∈ yZero ↔ q 1 = 0 := Iff.rfl

/-- Half-plane `y > 0` in `ℝ²`. -/
def yPos : Set (Fin 2 → ℝ) := {q | 0 < q 1}

/-- Membership in `yPos`. -/
@[simp]
theorem mem_yPos {q : Fin 2 → ℝ} : q ∈ yPos ↔ 0 < q 1 := Iff.rfl

/-- `yNeg ≠ yPos`. -/
theorem yNeg_ne_yPos : yNeg ≠ yPos := fun h ↦ by
  have : (![0, -1] : Fin 2 → ℝ) ∈ yPos :=
    h ▸ (by simp : (![0, -1] : Fin 2 → ℝ) ∈ yNeg)
  simp at this; norm_num at this

/-- `yZero ≠ yPos`. -/
theorem yZero_ne_yPos : yZero ≠ yPos := fun h ↦ by
  have : (![0, 0] : Fin 2 → ℝ) ∈ yPos :=
    h ▸ (by simp : (![0, 0] : Fin 2 → ℝ) ∈ yZero)
  simp at this

/-- Level-2 CAD of `trousersCAD₁` (and `closedTrousersCAD₁`): `𝒞₁ = {ℝ}`, `𝒞₂ = {y < 0, y = 0,
y > 0}`. -/
noncomputable def trousersCAD₁_lvl2 : CAD 2 :=
  CAD.ofStacks (CAD.trivial 1) (fun _ ↦ 1) (fun _ _ _ ↦ 0)
    (fun _ hC ↦ isSnocSemialgebraicStack_const
      ((CAD.trivial 1).isCAD.isSemialgebraic hC) (fun _ : Fin 1 ↦ 0)
      (fun a b hab ↦ absurd hab (by omega)))

/-- Explicit cells of the stack defining `trousersCAD₁_lvl2`. -/
theorem trousersCAD₁_lvl2_stackCells :
    snocStackCell (univ : Set (Fin 1 → ℝ)) (fun (_ : Fin 1) _ ↦ (0 : ℝ)) 0 = yNeg ∧
    snocStackCell (univ : Set (Fin 1 → ℝ)) (fun (_ : Fin 1) _ ↦ (0 : ℝ)) 1 = yZero ∧
    snocStackCell (univ : Set (Fin 1 → ℝ)) (fun (_ : Fin 1) _ ↦ (0 : ℝ)) 2 = yPos := by
  refine ⟨?_, ?_, ?_⟩
  · rw [snocStackCell_single_zero]
    ext q; simp only [mem_snocSector, yNeg, mem_ofPred_eq, mem_univ, exists_true_left]
    exact ⟨fun h ↦ h.2 0 le_rfl, fun h ↦ ⟨fun i hi ↦ absurd hi (by rw [Fin.lt_def]; simp),
      fun i _ ↦ by have hi0 : i = 0 := Fin.eq_zero i; subst hi0; exact h⟩⟩
  · rw [snocStackCell_single_one]
    ext q; simp [mem_snocSection, yZero, eq_comm]
  · rw [snocStackCell_single_two]
    ext q; simp only [mem_snocSector, yPos, mem_ofPred_eq, mem_univ, exists_true_left]
    exact ⟨fun h ↦ h.1 0 (by decide), fun h ↦ ⟨fun i _ ↦ by
      have hi0 : i = 0 := Fin.eq_zero i; subst hi0; exact h,
      fun i hi ↦ by
        exfalso; have hi0 : i = 0 := Fin.eq_zero i; subst hi0; rw [Fin.le_def] at hi; simp at hi⟩⟩

/-- Cell characterization of `trousersCAD₁_lvl2`. -/
theorem mem_trousersCAD₁_lvl2_cells {C : Set (Fin 2 → ℝ)} :
    C ∈ trousersCAD₁_lvl2.cells ↔ C = yNeg ∨ C = yZero ∨ C = yPos := by
  simp only [trousersCAD₁_lvl2, CAD.ofStacks_cells, CAD.trivial_cells, mem_singleton_iff,
    iUnion_iUnion_eq_left, ← range_snocStackCell, mem_range]
  obtain ⟨h0, h1, h2⟩ := trousersCAD₁_lvl2_stackCells
  constructor
  · rintro ⟨j, rfl⟩
    fin_cases j
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h2)
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩

/-- Half-line `x < 0` in `ℝ¹`. -/
def xNeg : Set (Fin 1 → ℝ) := {q | q 0 < 0}

/-- Point `x = 0` in `ℝ¹`. -/
def xZero : Set (Fin 1 → ℝ) := {q | q 0 = 0}

/-- Half-line `x > 0` in `ℝ¹`. -/
def xPos : Set (Fin 1 → ℝ) := {q | 0 < q 0}

/-- Level-1 CAD of `trousersCAD₂` (and `closedTrousersCAD₂`): cuts `ℝ¹` at `x = 0`. -/
noncomputable def trousersCAD₂_lvl1 : CAD 1 :=
  CAD.ofLevel1 (fun _ : Fin 1 ↦ 0) (fun a b hab ↦ absurd hab (by omega))

/-- Explicit cells of the stack defining `trousersCAD₂_lvl1`. -/
theorem trousersCAD₂_lvl1_stackCells :
    snocStackCell (univ : Set (Fin 0 → ℝ)) (fun (_ : Fin 1) _ ↦ (0 : ℝ)) 0 = xNeg ∧
    snocStackCell (univ : Set (Fin 0 → ℝ)) (fun (_ : Fin 1) _ ↦ (0 : ℝ)) 1 = xZero ∧
    snocStackCell (univ : Set (Fin 0 → ℝ)) (fun (_ : Fin 1) _ ↦ (0 : ℝ)) 2 = xPos := by
  refine ⟨?_, ?_, ?_⟩
  · rw [snocStackCell_single_zero]
    ext q; simp only [mem_snocSector, xNeg, mem_ofPred_eq, mem_univ, exists_true_left]
    exact ⟨fun h ↦ h.2 0 le_rfl, fun h ↦ ⟨fun i hi ↦ absurd hi (by rw [Fin.lt_def]; simp),
      fun i _ ↦ by have hi0 : i = 0 := Fin.eq_zero i; subst hi0; exact h⟩⟩
  · rw [snocStackCell_single_one]
    ext q; simp [mem_snocSection, xZero, eq_comm]
  · rw [snocStackCell_single_two]
    ext q; simp only [mem_snocSector, xPos, mem_ofPred_eq, mem_univ, exists_true_left]
    exact ⟨fun h ↦ h.1 0 (by decide), fun h ↦ ⟨fun i _ ↦ by
      have hi0 : i = 0 := Fin.eq_zero i; subst hi0; exact h,
      fun i hi ↦ by
        exfalso; have hi0 : i = 0 := Fin.eq_zero i; subst hi0; rw [Fin.le_def] at hi; simp at hi⟩⟩

/-- Cell characterization of `trousersCAD₂_lvl1`. -/
theorem mem_trousersCAD₂_lvl1_cells {C : Set (Fin 1 → ℝ)} :
    C ∈ trousersCAD₂_lvl1.cells ↔ C = xNeg ∨ C = xZero ∨ C = xPos := by
  simp only [trousersCAD₂_lvl1, CAD.ofLevel1, CAD.ofStacks_cells, CAD.trivial_cells,
    mem_singleton_iff, iUnion_iUnion_eq_left, ← range_snocStackCell, mem_range]
  obtain ⟨h0, h1, h2⟩ := trousersCAD₂_lvl1_stackCells
  constructor
  · rintro ⟨j, rfl⟩
    fin_cases j
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h2)
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩

/-- Half-plane `x < 0` in `ℝ²`. -/
def xNegAll : Set (Fin 2 → ℝ) := {q | q 0 < 0}

/-- Membership in `xNegAll`. -/
@[simp]
theorem mem_xNegAll {q : Fin 2 → ℝ} : q ∈ xNegAll ↔ q 0 < 0 := Iff.rfl

/-- Line `x = 0` in `ℝ²`. -/
def xZeroAll : Set (Fin 2 → ℝ) := {q | q 0 = 0}

/-- Membership in `xZeroAll`. -/
@[simp]
theorem mem_xZeroAll {q : Fin 2 → ℝ} : q ∈ xZeroAll ↔ q 0 = 0 := Iff.rfl

/-- Quadrant `x > 0, y < 0` in `ℝ²`. -/
def xPosYNeg : Set (Fin 2 → ℝ) := {q | 0 < q 0 ∧ q 1 < 0}

/-- Membership in `xPosYNeg`. -/
@[simp]
theorem mem_xPosYNeg {q : Fin 2 → ℝ} : q ∈ xPosYNeg ↔ 0 < q 0 ∧ q 1 < 0 := Iff.rfl

/-- Ray `x > 0, y = 0` in `ℝ²`. -/
def xPosYZero : Set (Fin 2 → ℝ) := {q | 0 < q 0 ∧ q 1 = 0}

/-- Membership in `xPosYZero`. -/
@[simp]
theorem mem_xPosYZero {q : Fin 2 → ℝ} : q ∈ xPosYZero ↔ 0 < q 0 ∧ q 1 = 0 := Iff.rfl

/-- Quadrant `x > 0, y > 0` in `ℝ²`. -/
def xPosYPos : Set (Fin 2 → ℝ) := {q | 0 < q 0 ∧ 0 < q 1}

/-- Membership in `xPosYPos`. -/
@[simp]
theorem mem_xPosYPos {q : Fin 2 → ℝ} : q ∈ xPosYPos ↔ 0 < q 0 ∧ 0 < q 1 := Iff.rfl

/-- `xNegAll ≠ xPosYPos`. -/
theorem xNegAll_ne_xPosYPos : xNegAll ≠ xPosYPos := fun h ↦ by
  have : (![-1, 1] : Fin 2 → ℝ) ∈ xPosYPos :=
    h ▸ (by simp : (![-1, 1] : Fin 2 → ℝ) ∈ xNegAll)
  simp at this; norm_num at this

/-- `xZeroAll ≠ xPosYPos`. -/
theorem xZeroAll_ne_xPosYPos : xZeroAll ≠ xPosYPos := fun h ↦ by
  have : (![0, 1] : Fin 2 → ℝ) ∈ xPosYPos :=
    h ▸ (by simp : (![0, 1] : Fin 2 → ℝ) ∈ xZeroAll)
  simp at this

/-- `xPosYNeg ≠ xPosYPos`. -/
theorem xPosYNeg_ne_xPosYPos : xPosYNeg ≠ xPosYPos := fun h ↦ by
  have : (![1, -1] : Fin 2 → ℝ) ∈ xPosYPos :=
    h ▸ (by simp : (![1, -1] : Fin 2 → ℝ) ∈ xPosYNeg)
  simp at this; norm_num at this

/-- `xPosYZero ≠ xPosYPos`. -/
theorem xPosYZero_ne_xPosYPos : xPosYZero ≠ xPosYPos := fun h ↦ by
  have : (![1, 0] : Fin 2 → ℝ) ∈ xPosYPos :=
    h ▸ (by simp : (![1, 0] : Fin 2 → ℝ) ∈ xPosYZero)
  simp at this

/-- Level-2 CAD of `trousersCAD₂` (and `closedTrousersCAD₂`). -/
noncomputable def trousersCAD₂_lvl2 : CAD 2 :=
  CAD.ofStacks trousersCAD₂_lvl1
    (fun C ↦ if C = xPos then 1 else 0)
    (fun C ↦ if h : C = xPos then fun _ _ ↦ 0 else fun i ↦ Fin.elim0 (i.cast (by simp [h])))
    (fun C hC ↦ by
      by_cases h : C = xPos
      · subst h
        have hst := isSnocSemialgebraicStack_const
          (trousersCAD₂_lvl1.isCAD.isSemialgebraic hC) (fun _ : Fin 1 ↦ 0)
          (fun a b hab ↦ absurd hab (by omega))
        have heq : (if h' : xPos = xPos then
              fun (_ : Fin (if xPos = xPos then 1 else 0)) (_ : xPos) ↦ (0 : ℝ)
            else fun i ↦ Fin.elim0 (i.cast (by exact absurd rfl h'))) =
            fun i ↦ (fun (_ : Fin 1) (_ : xPos) ↦ (0 : ℝ)) (i.cast (by simp)) := by
          funext i x; simp
        rw [heq]
        exact hst.cast (by simp)
      · have hst := isSnocSemialgebraicStack_empty
          (trousersCAD₂_lvl1.isCAD.isSemialgebraic hC)
        have heq : (if h' : C = xPos then
              fun (_ : Fin (if C = xPos then 1 else 0)) (_ : C) ↦ (0 : ℝ)
            else fun i ↦ Fin.elim0 (i.cast (by simp [h']))) =
            fun i ↦ Fin.elim0 (i.cast (by simp [h])) := by
          simp [h]
        rw [heq]
        exact hst.cast (by simp [h]))

private theorem xNeg_ne_xPos : xNeg ≠ xPos := fun h ↦ by
  have : (![-1] : Fin 1 → ℝ) ∈ xPos := h ▸ (by simp [xNeg] : (![-1] : Fin 1 → ℝ) ∈ xNeg)
  simp [xPos] at this; norm_num at this

private theorem xZero_ne_xPos : xZero ≠ xPos := fun h ↦ by
  have : (![0] : Fin 1 → ℝ) ∈ xPos := h ▸ (by simp [xZero] : (![0] : Fin 1 → ℝ) ∈ xZero)
  simp [xPos] at this

/-- Cell characterization of `trousersCAD₂_lvl2`. -/
theorem mem_trousersCAD₂_lvl2_cells {C : Set (Fin 2 → ℝ)} :
    C ∈ trousersCAD₂_lvl2.cells ↔
      C = xNegAll ∨ C = xZeroAll ∨ C = xPosYNeg ∨ C = xPosYZero ∨ C = xPosYPos := by
  simp only [trousersCAD₂_lvl2, CAD.ofStacks_cells, mem_iUnion₂]
  constructor
  · rintro ⟨B, hB, hEst⟩
    rw [← range_snocStackCell] at hEst
    obtain ⟨idx, rfl⟩ := hEst
    rcases mem_trousersCAD₂_lvl1_cells.1 hB with rfl | rfl | rfl
    · left
      have hlt : idx.val < 2 * (if xNeg = xPos then 1 else 0) + 1 := idx.isLt
      simp only [xNeg_ne_xPos, ↓reduceIte] at hlt
      have hidx : idx = ⟨0, by simp [xNeg_ne_xPos]⟩ := Fin.ext (show idx.val = 0 by omega)
      rw [hidx, snocStackCell_of_even _ _ _ (by simp)]
      ext q; simp only [mem_snocSector, xNegAll, mem_ofPred_eq]
      exact ⟨fun ⟨h, _, _⟩ ↦ h, fun h ↦ ⟨h, fun i ↦ by have := i.isLt; simp [xNeg_ne_xPos] at this,
        fun i ↦ by have := i.isLt; simp [xNeg_ne_xPos] at this⟩⟩
    · right; left
      have hlt : idx.val < 2 * (if xZero = xPos then 1 else 0) + 1 := idx.isLt
      simp only [xZero_ne_xPos, ↓reduceIte] at hlt
      have hidx : idx = ⟨0, by simp [xZero_ne_xPos]⟩ := Fin.ext (show idx.val = 0 by omega)
      rw [hidx, snocStackCell_of_even _ _ _ (by simp)]
      ext q; simp only [mem_snocSector, xZeroAll, mem_ofPred_eq]
      exact ⟨fun ⟨h, _, _⟩ ↦ h, fun h ↦ ⟨h, fun i ↦ by have := i.isLt; simp [xZero_ne_xPos] at this,
        fun i ↦ by have := i.isLt; simp [xZero_ne_xPos] at this⟩⟩
    · have h3 : idx.val = 0 ∨ idx.val = 1 ∨ idx.val = 2 := by
        have := idx.isLt; simp at this; omega
      rcases h3 with h | h | h
      · right; right; left
        have hidx : idx = ⟨0, by simp⟩ := Fin.ext h
        rw [hidx, snocStackCell_of_even _ _ _ (by simp)]
        ext q; simp only [mem_snocSector, xPosYNeg, mem_ofPred_eq]
        constructor
        · rintro ⟨h0, -, h2⟩
          exact ⟨h0, by simpa using h2 ⟨0, by simp⟩ (by rw [Fin.le_def]; simp)⟩
        · rintro ⟨h0, h1⟩
          exact ⟨h0, fun i hi ↦ absurd hi (by rw [Fin.lt_def]; simp), fun i _ ↦ by simpa using h1⟩
      · right; right; right; left
        have hidx : idx = ⟨1, by simp⟩ := Fin.ext h
        rw [hidx, snocStackCell_of_odd _ _ _ (by simp)]
        ext q; simp only [mem_snocSection, xPosYZero, mem_ofPred_eq]
        exact ⟨fun ⟨h0, hval⟩ ↦ ⟨h0, by simpa using hval.symm⟩,
          fun ⟨h0, h1⟩ ↦ ⟨h0, by simpa using h1.symm⟩⟩
      · right; right; right; right
        have hidx : idx = ⟨2, by simp⟩ := Fin.ext h
        rw [hidx, snocStackCell_of_even _ _ _ (by simp)]
        ext q; simp only [mem_snocSector, xPosYPos, mem_ofPred_eq]
        constructor
        · rintro ⟨h0, h1, -⟩
          exact ⟨h0, by simpa using h1 ⟨0, by simp⟩ (by rw [Fin.lt_def]; simp)⟩
        · rintro ⟨h0, h1⟩
          refine ⟨h0, fun i _ ↦ by simpa using h1, fun i hi ↦ ?_⟩
          exfalso; rw [Fin.le_def] at hi; have := i.isLt; simp at hi this; omega
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · refine ⟨xNeg, mem_trousersCAD₂_lvl1_cells.2 (Or.inl rfl), ?_⟩
      rw [← range_snocStackCell]
      refine ⟨⟨0, by simp [xNeg_ne_xPos]⟩, ?_⟩
      rw [snocStackCell_of_even _ _ _ (by simp)]
      ext q; simp only [mem_snocSector, xNegAll, mem_ofPred_eq]
      exact ⟨fun ⟨h, _, _⟩ ↦ h, fun h ↦ ⟨h, fun i ↦ by have := i.isLt; simp [xNeg_ne_xPos] at this,
        fun i ↦ by have := i.isLt; simp [xNeg_ne_xPos] at this⟩⟩
    · refine ⟨xZero, mem_trousersCAD₂_lvl1_cells.2 (Or.inr (Or.inl rfl)), ?_⟩
      rw [← range_snocStackCell]
      refine ⟨⟨0, by simp [xZero_ne_xPos]⟩, ?_⟩
      rw [snocStackCell_of_even _ _ _ (by simp)]
      ext q; simp only [mem_snocSector, xZeroAll, mem_ofPred_eq]
      exact ⟨fun ⟨h, _, _⟩ ↦ h, fun h ↦ ⟨h, fun i ↦ by have := i.isLt; simp [xZero_ne_xPos] at this,
        fun i ↦ by have := i.isLt; simp [xZero_ne_xPos] at this⟩⟩
    · refine ⟨xPos, mem_trousersCAD₂_lvl1_cells.2 (Or.inr (Or.inr rfl)), ?_⟩
      rw [← range_snocStackCell]
      refine ⟨⟨0, by simp⟩, ?_⟩
      rw [snocStackCell_of_even _ _ _ (by simp)]
      ext q; simp only [mem_snocSector, xPosYNeg, mem_ofPred_eq]
      constructor
      · rintro ⟨h0, -, h2⟩
        exact ⟨h0, by simpa using h2 ⟨0, by simp⟩ (by rw [Fin.le_def]; simp)⟩
      · rintro ⟨h0, h1⟩
        exact ⟨h0, fun i hi ↦ absurd hi (by rw [Fin.lt_def]; simp), fun i _ ↦ by simpa using h1⟩
    · refine ⟨xPos, mem_trousersCAD₂_lvl1_cells.2 (Or.inr (Or.inr rfl)), ?_⟩
      rw [← range_snocStackCell]
      refine ⟨⟨1, by simp⟩, ?_⟩
      rw [snocStackCell_of_odd _ _ _ (by simp)]
      ext q; simp only [mem_snocSection, xPosYZero, mem_ofPred_eq]
      exact ⟨fun ⟨h0, hval⟩ ↦ ⟨h0, by simpa using hval.symm⟩,
        fun ⟨h0, h1⟩ ↦ ⟨h0, by simpa using h1.symm⟩⟩
    · refine ⟨xPos, mem_trousersCAD₂_lvl1_cells.2 (Or.inr (Or.inr rfl)), ?_⟩
      rw [← range_snocStackCell]
      refine ⟨⟨2, by simp⟩, ?_⟩
      rw [snocStackCell_of_even _ _ _ (by simp)]
      ext q; simp only [mem_snocSector, xPosYPos, mem_ofPred_eq]
      constructor
      · rintro ⟨h0, h1, -⟩
        exact ⟨h0, by simpa using h1 ⟨0, by simp⟩ (by rw [Fin.lt_def]; simp)⟩
      · rintro ⟨h0, h1⟩
        exact ⟨h0, fun i _ ↦ by simpa using h1,
          fun i hi ↦ by exfalso; rw [Fin.le_def] at hi; have := i.isLt; simp at hi this; omega⟩

/-! ### Shared tree and merged-section helpers over `trousersCAD₁_lvl2` / `trousersCAD₂_lvl2` -/

/-- Compute `tree` of any 3D adapted CAD built over `trousersCAD₁_lvl2` whose level-3 stacks all
have tree `L`. -/
theorem tree_eq_of_over_trousersCAD₁_lvl2 {S : Set (Fin 3 → ℝ)} (𝒞 : AdaptedCAD S)
    (hproj : 𝒞.toCAD.project = trousersCAD₁_lvl2) (L : CADTree 1)
    (hleaf : ∀ C ∈ trousersCAD₁_lvl2.cells, 𝒞.subtreeFrom (k := 2) (d := 1) rfl C = L) :
    𝒞.tree = .node 0 ![.node 1 ![L, L, L]] := by
  have hl2 : 𝒞.toCAD.level (0 + 1 + 1) (by omega) = trousersCAD₁_lvl2 := by
    rw [CAD.level_project 𝒞.toCAD 2 le_rfl, hproj, CAD.level_self]
  have hl1 : 𝒞.toCAD.level (0 + 1) (by omega) = CAD.trivial 1 := by
    rw [CAD.level_project 𝒞.toCAD 1 (by omega), hproj, CAD.level_project trousersCAD₁_lvl2 1 le_rfl]
    dsimp only [trousersCAD₁_lvl2]
    rw [CAD.project_ofStacks, CAD.level_self]
  rw [AdaptedCAD.tree_eq_subtreeFrom, AdaptedCAD.subtreeFrom_succ]
  obtain ⟨hcnt1, hcell1⟩ := CAD.trivial_stackCount_and_cell hl1
  refine CADTree.node_eq_of_eq hcnt1 fun j ↦ ?_
  have hj0 : j.val = 0 := by omega
  rw [hcell1 j, AdaptedCAD.subtreeFrom_succ]
  obtain ⟨hcnt2, _⟩ := CAD.stackCount_and_cell_of_eq_ofStacks hl2
    (by rw [CAD.trivial_cells]; exact rfl)
  have hcast0 : j.cast (by omega) = (0 : Fin 1) := Fin.ext hj0
  rw [hcast0]
  dsimp only [Matrix.cons_val_zero]
  refine CADTree.node_eq_of_eq hcnt2 fun k ↦ ?_
  have hk_mem : (𝒞.toCAD.level (0 + 1 + 1) (by omega)).stackCell univ k ∈ trousersCAD₁_lvl2.cells :=
    (Set.ext_iff.mp (congrArg CAD.cells hl2) _).mp
      ((𝒞.toCAD.level (0 + 1 + 1) (by omega)).stackCell_mem
        (by
          rw [hl2]; dsimp only [trousersCAD₁_lvl2]; rw [CAD.project_ofStacks, CAD.trivial_cells]
          exact rfl) k)
  rw [hleaf _ hk_mem]
  have hk3 : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 := by omega
  rcases hk3 with hk | hk | hk
  · have : k.cast (by omega) = (0 : Fin 3) := Fin.ext hk; rw [this]; rfl
  · have : k.cast (by omega) = (1 : Fin 3) := Fin.ext hk; rw [this]; rfl
  · have : k.cast (by omega) = (2 : Fin 3) := Fin.ext hk; rw [this]; rfl

/-- Compute `tree` of any 3D adapted CAD built over `trousersCAD₂_lvl2` whose level-3 stacks all
have tree `L`. -/
theorem tree_eq_of_over_trousersCAD₂_lvl2 {S : Set (Fin 3 → ℝ)} (𝒞 : AdaptedCAD S)
    (hproj : 𝒞.toCAD.project = trousersCAD₂_lvl2) (L : CADTree 1)
    (hleaf : ∀ C ∈ trousersCAD₂_lvl2.cells, 𝒞.subtreeFrom (k := 2) (d := 1) rfl C = L) :
    𝒞.tree = .node 1 ![.node 0 ![L], .node 0 ![L], .node 1 ![L, L, L]] := by
  have hl2 : 𝒞.toCAD.level (0 + 1 + 1) (by omega) = trousersCAD₂_lvl2 := by
    rw [CAD.level_project 𝒞.toCAD 2 le_rfl, hproj, CAD.level_self]
  have hl1 : 𝒞.toCAD.level (0 + 1) (by omega) = trousersCAD₂_lvl1 := by
    rw [CAD.level_project 𝒞.toCAD 1 (by omega), hproj, CAD.level_project trousersCAD₂_lvl2 1 le_rfl]
    dsimp only [trousersCAD₂_lvl2]
    rw [CAD.project_ofStacks, CAD.level_self]
  rw [AdaptedCAD.tree_eq_subtreeFrom, AdaptedCAD.subtreeFrom_succ]
  obtain ⟨hcnt1, hcell1⟩ := CAD.stackCount_and_cell_of_eq_ofStacks hl1
    (by rw [CAD.trivial_cells]; exact rfl)
  refine CADTree.node_eq_of_eq hcnt1 fun j ↦ ?_
  obtain ⟨h0, h1, h2⟩ := trousersCAD₂_lvl1_stackCells
  have hj3 : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
  rcases hj3 with hj | hj | hj
  · have hjc : j.cast (by omega) = (0 : Fin 3) := Fin.ext hj
    have hjcell : (𝒞.toCAD.level (0 + 1) (by omega)).stackCell univ j = xNeg := by
      rw [hcell1 j, hjc, h0]
    rw [hjcell, hjc, AdaptedCAD.subtreeFrom_succ]
    dsimp only [Matrix.cons_val_zero]
    obtain ⟨hcnt2, _⟩ := CAD.stackCount_and_cell_of_eq_ofStacks hl2
      (mem_trousersCAD₂_lvl1_cells.2 (Or.inl rfl))
    simp only [xNeg_ne_xPos, ↓reduceIte] at hcnt2
    refine CADTree.node_eq_of_eq hcnt2 fun k ↦ ?_
    have hk_mem :
        (𝒞.toCAD.level (0 + 1 + 1) (by omega)).stackCell xNeg k ∈ trousersCAD₂_lvl2.cells :=
      (Set.ext_iff.mp (congrArg CAD.cells hl2) _).mp
        ((𝒞.toCAD.level (0 + 1 + 1) (by omega)).stackCell_mem
          (by
            rw [hl2]; dsimp only [trousersCAD₂_lvl2]; rw [CAD.project_ofStacks]
            exact mem_trousersCAD₂_lvl1_cells.2 (Or.inl rfl)) k)
    rw [hleaf _ hk_mem]
    have hk0 : k.cast (by omega) = (0 : Fin 1) := Fin.ext (by omega)
    rw [hk0]; rfl
  · have hjc : j.cast (by omega) = (1 : Fin 3) := Fin.ext hj
    have hjcell : (𝒞.toCAD.level (0 + 1) (by omega)).stackCell univ j = xZero := by
      rw [hcell1 j, hjc, h1]
    rw [hjcell, hjc, AdaptedCAD.subtreeFrom_succ]
    dsimp only [Matrix.cons_val_one]
    obtain ⟨hcnt2, _⟩ := CAD.stackCount_and_cell_of_eq_ofStacks hl2
      (mem_trousersCAD₂_lvl1_cells.2 (Or.inr (Or.inl rfl)))
    simp only [xZero_ne_xPos, ↓reduceIte] at hcnt2
    refine CADTree.node_eq_of_eq hcnt2 fun k ↦ ?_
    have hk_mem :
        (𝒞.toCAD.level (0 + 1 + 1) (by omega)).stackCell xZero k ∈ trousersCAD₂_lvl2.cells :=
      (Set.ext_iff.mp (congrArg CAD.cells hl2) _).mp
        ((𝒞.toCAD.level (0 + 1 + 1) (by omega)).stackCell_mem
          (by
            rw [hl2]; dsimp only [trousersCAD₂_lvl2]; rw [CAD.project_ofStacks]
            exact mem_trousersCAD₂_lvl1_cells.2 (Or.inr (Or.inl rfl))) k)
    rw [hleaf _ hk_mem]
    have hk0 : k.cast (by omega) = (0 : Fin 1) := Fin.ext (by omega)
    rw [hk0]; rfl
  · have hjc : j.cast (by omega) = (2 : Fin 3) := Fin.ext hj
    have hjcell : (𝒞.toCAD.level (0 + 1) (by omega)).stackCell univ j = xPos := by
      rw [hcell1 j, hjc, h2]
    rw [hjcell, hjc, AdaptedCAD.subtreeFrom_succ]
    dsimp only [Matrix.cons_val_two]
    obtain ⟨hcnt2, _⟩ := CAD.stackCount_and_cell_of_eq_ofStacks hl2
      (mem_trousersCAD₂_lvl1_cells.2 (Or.inr (Or.inr rfl)))
    simp only [↓reduceIte] at hcnt2
    refine CADTree.node_eq_of_eq hcnt2 fun k ↦ ?_
    have hk_mem :
        (𝒞.toCAD.level (0 + 1 + 1) (by omega)).stackCell xPos k ∈ trousersCAD₂_lvl2.cells :=
      (Set.ext_iff.mp (congrArg CAD.cells hl2) _).mp
        ((𝒞.toCAD.level (0 + 1 + 1) (by omega)).stackCell_mem
          (by
            rw [hl2]; dsimp only [trousersCAD₂_lvl2]; rw [CAD.project_ofStacks]
            exact mem_trousersCAD₂_lvl1_cells.2 (Or.inr (Or.inr rfl))) k)
    rw [hleaf _ hk_mem]
    have hk3 : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 := by omega
    rcases hk3 with hk | hk | hk
    · have : k.cast (by omega) = (0 : Fin 3) := Fin.ext hk; rw [this]; rfl
    · have : k.cast (by omega) = (1 : Fin 3) := Fin.ext hk; rw [this]; rfl
    · have : k.cast (by omega) = (2 : Fin 3) := Fin.ext hk; rw [this]; rfl

/-- In any 3D adapted CAD `𝒞` whose tree is `node 0 ![node 1 ![L, L, L]]` where
`L = node 1 ![leaf b₀, leaf b₁, leaf b₂]`, applying `CADRedRule 𝒞 [1, 2] 𝒟` puts the union of the
three `i₃ = 2` cells (`C_{112} ∪ C_{122} ∪ C_{132}`) into `𝒟.toCAD.cells`. -/
theorem merged_section_mem_of_cadRedRule_trousers1 {S : Set (Fin 3 → ℝ)}
    {𝒞 𝒟 : AdaptedCAD S} {b₀ b₁ b₂ : Bool}
    (htree : 𝒞.tree = .node 0 ![.node 1 ![.node 1 ![.leaf b₀, .leaf b₁, .leaf b₂],
      .node 1 ![.leaf b₀, .leaf b₁, .leaf b₂], .node 1 ![.leaf b₀, .leaf b₁, .leaf b₂]]])
    (hrule : CADRedRule 𝒞 [1, 2] 𝒟) :
    ⋃₀ {E | ∃ i₂ ∈ ({1, 2, 3} : Set ℕ), 𝒞.toCAD.cellAt [1, i₂, 2] = some E} ∈ 𝒟.toCAD.cells := by
  obtain ⟨hr, hcells⟩ := cadRedRule_iff.1 hrule
  have hleaf112 : [1, 1, 2] ∈ (𝒞.tree.reduce [1, 2]).leaves := by
    rw [CADTree.mem_leaves_iff, CADTree.memNodes_reduce_iff hr]
    refine ⟨⟨[1, 1, 2], ?_, by simp [psiMap_cons_cons, psiMap_singleton_cons]⟩, rfl⟩
    rw [htree, CADTree.memNodes_iff]
    simp [CADTree.subtree?_node_cons, CADTree.subtree?_nil]
  rw [hcells, mem_mergedCellsOfRule]
  refine ⟨[1, 1, 2], hleaf112, ?_⟩
  congr 1
  ext E
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨i₂, hi₂, hE⟩
    refine ⟨[1, i₂, 2], (𝒞.mem_tree_leaves_iff _).2 (by simp [hE]), ?_, hE⟩
    rcases hi₂ with rfl | rfl | rfl <;> simp [psiMap_cons_cons, psiMap_singleton_cons]
  · rintro ⟨I, hI_leaf, hpsi, hE⟩
    rw [CADTree.mem_leaves_iff] at hI_leaf
    obtain ⟨hmem, hlen⟩ := hI_leaf
    rcases I with _ | ⟨i₁, _ | ⟨i₂, _ | ⟨i₃, r⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · cases r with
      | cons _ _ => simp at hlen
      | nil =>
        rw [htree, CADTree.memNodes_iff, CADTree.subtree?_node_cons] at hmem
        split_ifs at hmem with h1
        · have hi₁ : i₁ = 1 := by omega
          subst hi₁
          change ((CADTree.node 1 ![CADTree.node 1 ![.leaf b₀, .leaf b₁, .leaf b₂],
            CADTree.node 1 ![.leaf b₀, .leaf b₁, .leaf b₂],
            CADTree.node 1 ![.leaf b₀, .leaf b₁, .leaf b₂]]).subtree?
              [i₂, i₃]).isSome = true at hmem
          rw [CADTree.subtree?_node_cons] at hmem
          split_ifs at hmem with h2
          · rw [psiMap_cons_cons] at hpsi
            simp only [↓reduceIte, psiMap_singleton_cons] at hpsi
            have hi₃ : i₃ = 2 := by
              split_ifs at hpsi <;>
                exact (List.cons.inj (List.cons.inj hpsi).2).2 |> List.cons.inj |>.1
            subst hi₃
            exact ⟨i₂, by omega, hE⟩
          · simp at hmem
        · simp at hmem

/-- In any 3D adapted CAD `𝒞` whose tree is
`node 1 ![node 0 ![L], node 0 ![L], node 1 ![L, L, L]]`, applying `CADRedRule 𝒞 [3, 2] 𝒟` puts the
union of the three `i₁ = 3, i₃ = 2` cells (`C_{312} ∪ C_{322} ∪ C_{332}`) into `𝒟.toCAD.cells`. -/
theorem merged_section_mem_of_cadRedRule_trousers2 {S : Set (Fin 3 → ℝ)}
    {𝒞 𝒟 : AdaptedCAD S} {b₀ b₁ b₂ : Bool}
    (htree : 𝒞.tree = .node 1 ![.node 0 ![.node 1 ![.leaf b₀, .leaf b₁, .leaf b₂]],
      .node 0 ![.node 1 ![.leaf b₀, .leaf b₁, .leaf b₂]],
      .node 1 ![.node 1 ![.leaf b₀, .leaf b₁, .leaf b₂],
        .node 1 ![.leaf b₀, .leaf b₁, .leaf b₂], .node 1 ![.leaf b₀, .leaf b₁, .leaf b₂]]])
    (hrule : CADRedRule 𝒞 [3, 2] 𝒟) :
    ⋃₀ {E | ∃ i₂ ∈ ({1, 2, 3} : Set ℕ), 𝒞.toCAD.cellAt [3, i₂, 2] = some E} ∈ 𝒟.toCAD.cells := by
  obtain ⟨hr, hcells⟩ := cadRedRule_iff.1 hrule
  have hleaf312 : [3, 1, 2] ∈ (𝒞.tree.reduce [3, 2]).leaves := by
    rw [CADTree.mem_leaves_iff, CADTree.memNodes_reduce_iff hr]
    refine ⟨⟨[3, 1, 2], ?_, by simp [psiMap_cons_cons, psiMap_singleton_cons]⟩, rfl⟩
    rw [htree, CADTree.memNodes_iff]
    simp [CADTree.subtree?_node_cons, CADTree.subtree?_nil]
  rw [hcells, mem_mergedCellsOfRule]
  refine ⟨[3, 1, 2], hleaf312, ?_⟩
  congr 1
  ext E
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨i₂, hi₂, hE⟩
    refine ⟨[3, i₂, 2], (𝒞.mem_tree_leaves_iff _).2 (by simp [hE]), ?_, hE⟩
    rcases hi₂ with rfl | rfl | rfl <;> simp [psiMap_cons_cons, psiMap_singleton_cons]
  · rintro ⟨I, hI_leaf, hpsi, hE⟩
    rw [CADTree.mem_leaves_iff] at hI_leaf
    obtain ⟨hmem, hlen⟩ := hI_leaf
    rcases I with _ | ⟨i₁, _ | ⟨i₂, _ | ⟨i₃, r⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · cases r with
      | cons _ _ => simp at hlen
      | nil =>
        rw [psiMap_cons_cons] at hpsi
        have hi₁ : i₁ = 3 := by
          split_ifs at hpsi with h
          · exact h
          · exact (List.cons.inj hpsi).1
        subst hi₁
        simp only [↓reduceIte, psiMap_singleton_cons] at hpsi
        have hi₃ : i₃ = 2 := by
          split_ifs at hpsi <;>
            exact (List.cons.inj (List.cons.inj hpsi).2).2 |> List.cons.inj |>.1
        subst hi₃
        rw [htree, CADTree.memNodes_iff, CADTree.subtree?_node_cons] at hmem
        simp only [show 1 ≤ 3 ∧ 3 ≤ 2 * 1 + 1 by omega, and_self, ↓reduceDIte] at hmem
        change ((CADTree.node 1 ![CADTree.node 1 ![.leaf b₀, .leaf b₁, .leaf b₂],
          CADTree.node 1 ![.leaf b₀, .leaf b₁, .leaf b₂],
          CADTree.node 1 ![.leaf b₀, .leaf b₁, .leaf b₂]]).subtree? [i₂, 2]).isSome = true at hmem
        rw [CADTree.subtree?_node_cons] at hmem
        split_ifs at hmem with h2
        · exact ⟨i₂, by omega, hE⟩
        · simp at hmem

/-- For any CAD `𝒞` built over `trousersCAD₁_lvl2` with 1 section `θ C 0` over every cell
`C ∈ trousersCAD₁_lvl2.cells`, the union of the three `i₃ = 2` cells is the union of the three
graphs `snocSection C (θ C) 0`. -/
theorem sUnion_trousers1_sections_eq {𝒞 : CAD 3}
    (θ : ∀ C : Set (Fin 2 → ℝ), Fin 1 → C → ℝ)
    (hθ : ∀ C ∈ trousersCAD₁_lvl2.cells, IsSnocSemialgebraicStack C (θ C))
    (h𝒞 : 𝒞 = CAD.ofStacks trousersCAD₁_lvl2 (fun _ ↦ 1) θ hθ) :
    ⋃₀ {E | ∃ i₂ ∈ ({1, 2, 3} : Set ℕ), 𝒞.cellAt [1, i₂, 2] = some E} =
      ⋃ C ∈ trousersCAD₁_lvl2.cells, snocSection C (θ C) 0 := by
  have hl2 : 𝒞.level (0 + 1 + 1) (by omega) = trousersCAD₁_lvl2 := by
    rw [CAD.level_project 𝒞 2 le_rfl, h𝒞, CAD.project_ofStacks, CAD.level_self]
  have hl1 : 𝒞.level (0 + 1) (by omega) = CAD.trivial 1 := by
    rw [CAD.level_project 𝒞 1 (by omega), h𝒞, CAD.project_ofStacks,
      CAD.level_project trousersCAD₁_lvl2 1 le_rfl]
    dsimp only [trousersCAD₁_lvl2]
    rw [CAD.project_ofStacks, CAD.level_self]
  obtain ⟨hcnt1, hcell1⟩ := CAD.trivial_stackCount_and_cell hl1
  obtain ⟨hcnt2, hcell2⟩ := CAD.stackCount_and_cell_of_eq_ofStacks hl2
    (by rw [CAD.trivial_cells]; exact rfl)
  have hcell_eq : ∀ i₂ ∈ ({1, 2, 3} : Set ℕ), ∃ C ∈ trousersCAD₁_lvl2.cells,
      𝒞.cellAt [1, i₂, 2] = some (snocSection C (θ C) 0) ∧
      (C = if i₂ = 1 then yNeg else if i₂ = 2 then yZero else yPos) := by
    intro i₂ hi₂
    have h1bound : 1 ≤ 1 ∧ 1 ≤ 2 * (𝒞.level (0 + 1) (by omega)).stackCount univ + 1 := by omega
    have h2bound : 1 ≤ i₂ ∧ i₂ ≤ 2 * (𝒞.level (0 + 1 + 1) (by omega)).stackCount univ + 1 := by
      rcases hi₂ with rfl | rfl | rfl <;> omega
    set C := (𝒞.level (0 + 1 + 1) (by omega)).stackCell univ ⟨i₂ - 1, by omega⟩
    have hC_eq : C = if i₂ = 1 then yNeg else if i₂ = 2 then yZero else yPos := by
      dsimp only [C]
      rw [hcell2 ⟨i₂ - 1, by omega⟩]
      obtain ⟨hy0, hy1, hy2⟩ := trousersCAD₁_lvl2_stackCells
      rcases hi₂ with rfl | rfl | rfl
      · simpa using hy0
      · simpa using hy1
      · simpa using hy2
    have hC_mem : C ∈ trousersCAD₁_lvl2.cells := by
      rw [hC_eq, mem_trousersCAD₁_lvl2_cells]
      rcases hi₂ with rfl | rfl | rfl <;> simp
    have hl3 : 𝒞.level (0 + 1 + 1 + 1) le_rfl =
        CAD.ofStacks trousersCAD₁_lvl2 (fun _ ↦ 1) θ hθ := by
      rw [CAD.level_self, h𝒞]
    obtain ⟨hcnt3, hcell3⟩ := CAD.stackCount_and_cell_of_eq_ofStacks hl3 hC_mem
    have h3bound : 1 ≤ 2 ∧ 2 ≤ 2 * (𝒞.level (0 + 1 + 1 + 1) le_rfl).stackCount C + 1 := by omega
    refine ⟨C, hC_mem, ?_, hC_eq⟩
    rw [CAD.cellAt_eq_cellFrom, CAD.cellFrom_succ_cons]
    simp only [h1bound, and_self, ↓reduceDIte, hcell1]
    rw [CAD.cellFrom_succ_cons]
    simp only [h2bound, and_self, ↓reduceDIte]
    change 𝒞.cellFrom (k := 2) (d := 1) rfl C [2] = some (snocSection C (θ C) 0)
    rw [CAD.cellFrom_succ_cons]
    simp only [h3bound, and_self, ↓reduceDIte]
    rw [CAD.cellFrom_zero_nil]
    congr 1
    rw [hcell3 ⟨1, by omega⟩]
    have h1c : (⟨1, by omega⟩ : Fin (2 * (𝒞.level (0 + 1 + 1 + 1) le_rfl).stackCount C + 1)).cast
        (by omega) = (1 : Fin 3) := Fin.ext rfl
    rw [h1c, snocStackCell_single_one]
  ext p
  simp only [mem_sUnion, mem_ofPred_eq, mem_iUnion₂]
  constructor
  · rintro ⟨E, ⟨i₂, hi₂, hE⟩, hpE⟩
    obtain ⟨C, hC, hEq, _⟩ := hcell_eq i₂ hi₂
    rw [hEq] at hE
    exact ⟨C, hC, Option.some.inj hE ▸ hpE⟩
  · rintro ⟨C, hC, hpC⟩
    rcases mem_trousersCAD₁_lvl2_cells.1 hC with rfl | rfl | rfl
    · obtain ⟨C', _, hEq, hC'⟩ := hcell_eq 1 (by simp)
      simp only [↓reduceIte] at hC'; subst hC'
      exact ⟨snocSection yNeg (θ yNeg) 0, ⟨1, by simp, hEq⟩, hpC⟩
    · obtain ⟨C', _, hEq, hC'⟩ := hcell_eq 2 (by simp)
      simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at hC'; subst hC'
      exact ⟨snocSection yZero (θ yZero) 0, ⟨2, by simp, hEq⟩, hpC⟩
    · obtain ⟨C', _, hEq, hC'⟩ := hcell_eq 3 (by simp)
      simp only [show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte] at hC'
      subst hC'
      exact ⟨snocSection yPos (θ yPos) 0, ⟨3, by simp, hEq⟩, hpC⟩

/-- For any CAD `𝒞` built over `trousersCAD₂_lvl2` with 1 section `θ C 0` over every cell
`C ∈ trousersCAD₂_lvl2.cells`, the union of the three `i₁ = 3, i₃ = 2` cells is the union of the
three graphs over `xPosYNeg, xPosYZero, xPosYPos`. -/
theorem sUnion_trousers2_sections_eq {𝒞 : CAD 3}
    (θ : ∀ C : Set (Fin 2 → ℝ), Fin 1 → C → ℝ)
    (hθ : ∀ C ∈ trousersCAD₂_lvl2.cells, IsSnocSemialgebraicStack C (θ C))
    (h𝒞 : 𝒞 = CAD.ofStacks trousersCAD₂_lvl2 (fun _ ↦ 1) θ hθ) :
    ⋃₀ {E | ∃ i₂ ∈ ({1, 2, 3} : Set ℕ), 𝒞.cellAt [3, i₂, 2] = some E} =
      snocSection xPosYNeg (θ xPosYNeg) 0 ∪
        snocSection xPosYZero (θ xPosYZero) 0 ∪
        snocSection xPosYPos (θ xPosYPos) 0 := by
  have hl2 : 𝒞.level (0 + 1 + 1) (by omega) = trousersCAD₂_lvl2 := by
    rw [CAD.level_project 𝒞 2 le_rfl, h𝒞, CAD.project_ofStacks, CAD.level_self]
  have hl1 : 𝒞.level (0 + 1) (by omega) = trousersCAD₂_lvl1 := by
    rw [CAD.level_project 𝒞 1 (by omega), h𝒞, CAD.project_ofStacks,
      CAD.level_project trousersCAD₂_lvl2 1 le_rfl]
    dsimp only [trousersCAD₂_lvl2]
    rw [CAD.project_ofStacks, CAD.level_self]
  obtain ⟨hcnt1, hcell1⟩ := CAD.stackCount_and_cell_of_eq_ofStacks hl1
    (by rw [CAD.trivial_cells]; exact rfl)
  have h1cell : (𝒞.level (0 + 1) (by omega)).stackCell univ ⟨2, by omega⟩ = xPos := by
    rw [hcell1 ⟨2, by omega⟩]
    have h2c : (⟨2, by omega⟩ : Fin (2 * (𝒞.level (0 + 1) (by omega)).stackCount univ + 1)).cast
        (by omega) = (2 : Fin 3) := Fin.ext rfl
    rw [h2c, trousersCAD₂_lvl1_stackCells.2.2]
  obtain ⟨hcnt2, hcell2⟩ := CAD.stackCount_and_cell_of_eq_ofStacks hl2
    (mem_trousersCAD₂_lvl1_cells.2 (Or.inr (Or.inr rfl)))
  simp only [↓reduceIte] at hcnt2
  have hcell_eq : ∀ i₂ ∈ ({1, 2, 3} : Set ℕ), ∃ C ∈ trousersCAD₂_lvl2.cells,
      𝒞.cellAt [3, i₂, 2] = some (snocSection C (θ C) 0) ∧
      (C = if i₂ = 1 then xPosYNeg else if i₂ = 2 then xPosYZero else xPosYPos) := by
    intro i₂ hi₂
    have h1bound : 1 ≤ 3 ∧ 3 ≤ 2 * (𝒞.level (0 + 1) (by omega)).stackCount univ + 1 := by omega
    have h2bound : 1 ≤ i₂ ∧ i₂ ≤ 2 * (𝒞.level (0 + 1 + 1) (by omega)).stackCount xPos + 1 := by
      rcases hi₂ with rfl | rfl | rfl <;> omega
    set C := (𝒞.level (0 + 1 + 1) (by omega)).stackCell xPos ⟨i₂ - 1, by omega⟩
    have hC_eq : C = if i₂ = 1 then xPosYNeg else if i₂ = 2 then xPosYZero else xPosYPos := by
      dsimp only [C]
      rw [hcell2 ⟨i₂ - 1, by omega⟩]
      rcases hi₂ with rfl | rfl | rfl
      · simp only [↓reduceIte]
        rw [snocStackCell_of_even _ _ _ (by simp)]
        ext q; simp only [mem_snocSector, xPosYNeg, mem_ofPred_eq]
        constructor
        · rintro ⟨h0, -, h2⟩
          exact ⟨h0, by simpa using h2 ⟨0, by simp⟩ (by rw [Fin.le_def]; simp)⟩
        · rintro ⟨h0, h1⟩
          exact ⟨h0, fun i hi ↦ absurd hi (by rw [Fin.lt_def]; simp), fun i _ ↦ by simpa using h1⟩
      · simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
        rw [snocStackCell_of_odd _ _ _ (by simp)]
        ext q; simp only [mem_snocSection, xPosYZero, mem_ofPred_eq]
        exact ⟨fun ⟨h0, hval⟩ ↦ ⟨h0, by simpa using hval.symm⟩,
          fun ⟨h0, h1⟩ ↦ ⟨h0, by simpa using h1.symm⟩⟩
      · simp only [show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
        rw [snocStackCell_of_even _ _ _ (by simp)]
        ext q; simp only [mem_snocSector, xPosYPos, mem_ofPred_eq]
        constructor
        · rintro ⟨h0, h1, -⟩
          exact ⟨h0, by simpa using h1 ⟨0, by simp⟩ (by rw [Fin.lt_def]; simp)⟩
        · rintro ⟨h0, h1⟩
          exact ⟨h0, fun i _ ↦ by simpa using h1,
            fun i hi ↦ by exfalso; rw [Fin.le_def] at hi; have := i.isLt; simp at hi this; omega⟩
    have hC_mem : C ∈ trousersCAD₂_lvl2.cells := by
      rw [hC_eq, mem_trousersCAD₂_lvl2_cells]
      rcases hi₂ with rfl | rfl | rfl <;> simp
    have hl3 : 𝒞.level (0 + 1 + 1 + 1) le_rfl =
        CAD.ofStacks trousersCAD₂_lvl2 (fun _ ↦ 1) θ hθ := by
      rw [CAD.level_self, h𝒞]
    obtain ⟨hcnt3, hcell3⟩ := CAD.stackCount_and_cell_of_eq_ofStacks hl3 hC_mem
    have h3bound : 1 ≤ 2 ∧ 2 ≤ 2 * (𝒞.level (0 + 1 + 1 + 1) le_rfl).stackCount C + 1 := by omega
    refine ⟨C, hC_mem, ?_, hC_eq⟩
    rw [CAD.cellAt_eq_cellFrom, CAD.cellFrom_succ_cons]
    simp only [h1bound, and_self, ↓reduceDIte, h1cell]
    rw [CAD.cellFrom_succ_cons]
    simp only [h2bound, and_self, ↓reduceDIte]
    change 𝒞.cellFrom (k := 2) (d := 1) rfl C [2] = some (snocSection C (θ C) 0)
    rw [CAD.cellFrom_succ_cons]
    simp only [h3bound, and_self, ↓reduceDIte]
    rw [CAD.cellFrom_zero_nil]
    congr 1
    rw [hcell3 ⟨1, by omega⟩]
    have h1c : (⟨1, by omega⟩ : Fin (2 * (𝒞.level (0 + 1 + 1 + 1) le_rfl).stackCount C + 1)).cast
        (by omega) = (1 : Fin 3) := Fin.ext rfl
    rw [h1c, snocStackCell_single_one]
  ext p
  simp only [mem_sUnion, mem_ofPred_eq, mem_union]
  constructor
  · rintro ⟨E, ⟨i₂, hi₂, hE⟩, hpE⟩
    obtain ⟨C, _, hEq, hCeq⟩ := hcell_eq i₂ hi₂
    rw [hEq] at hE
    have hp : p ∈ snocSection C (θ C) 0 := Option.some.inj hE ▸ hpE
    rcases hi₂ with rfl | rfl | rfl
    · simp only [↓reduceIte] at hCeq; subst hCeq; exact Or.inl (Or.inl hp)
    · simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at hCeq; subst hCeq
      exact Or.inl (Or.inr hp)
    · simp only [show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte] at hCeq
      subst hCeq; exact Or.inr hp
  · rintro ((hp | hp) | hp)
    · obtain ⟨C, _, hEq, hCeq⟩ := hcell_eq 1 (by simp)
      simp only [↓reduceIte] at hCeq; subst hCeq
      exact ⟨_, ⟨1, by simp, hEq⟩, hp⟩
    · obtain ⟨C, _, hEq, hCeq⟩ := hcell_eq 2 (by simp)
      simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at hCeq; subst hCeq
      exact ⟨_, ⟨2, by simp, hEq⟩, hp⟩
    · obtain ⟨C, _, hEq, hCeq⟩ := hcell_eq 3 (by simp)
      simp only [show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte] at hCeq
      subst hCeq; exact ⟨_, ⟨3, by simp, hEq⟩, hp⟩

end Papers.arxiv_2411_13218
