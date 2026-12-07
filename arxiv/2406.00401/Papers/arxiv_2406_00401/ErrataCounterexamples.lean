module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Cooley, Johannes Machata, Matija
   Pasch, "Loose Hamilton paths in the 3-uniform cube hypergraph", arXiv:2406.00401,
   https://arxiv.org/abs/2406.00401v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00401.Reductions
public import Papers.arxiv_2406_00401.SmallDims

/-!
# Counterexamples and Verification of Source Discrepancies

This module provides explicit compiling counterexamples demonstrating each genuine mathematical
erratum in `main.tex`:

1. **Missing `4 ≤ d` in Proposition `lem d-1aufd` (`main.tex:538`)**: while `condC 1` holds
   vacuously (`condC_one`), `condC 2` and `condC 3` fail (`not_condC_two`, `not_condC_three`), so
   the stated unrestricted implication `condC (d - 1) → condC d` fails at `d = 2`
   (`not_condC_step_two`).
2. **Case 2 reduction failures for `r_8` and `r_{11}` (`main.tex:598-600`)**: explicit `Config 5`
   witnesses of type `t_2(5)` with penultimate rows `r_8 = 0102` and `r_{11} = 0112` where
   `a_{[3]} = b_{[3]}` or `b_{[3]} = x_{[3]}`, violating the prefix-distinctness condition of
   `t_1(5)` and `t_2(5)` under coordinate swap / `(a, b)`-swap (`erratumCase2R8`,
   `erratumCase2R11`).
3. **Case 3 reduction failures for `r_5`, `r_{11}`, and `r_{12}` (`main.tex:620-624`)**: explicit
   `Config 5` witnesses of type `t_3(5)` where `a_{[3]} = x_{[3]}` or `b_{[3]} = y_{[3]}`, causing
   the claimed coordinate/`(x,y)` reductions to `t_2(5)` and `t_1(5)` to fail
   (`erratumCase3R5`, `erratumCase3R12`, `erratumCase3R11`).
4. **Case 2 `r_{10}` pair `(v, y)` (`main.tex:770`)**: explicit witness where choosing `v'` to
   agree with `y'` instead of `a'` leaves the layer-2 configuration outside `φ_3`
   (`not_isPhi_case2R10_paper`), whereas pairing `(v, a)` succeeds (`isPhi_case2R10_repaired`).

## Source correspondence

- `main.tex`: lines 538, 598-600, 620-624, 770.
- Full explanations and sharp repairs appear in `README.md#formalization-notes`.

## Formalization Notes

See module overview above.
-/

public section

namespace Papers.arxiv_2406_00401

open Hypergraph

section PropDStepErratum

/-- In dimension `d = 1`, `C_1` is empty (`3^1 < 4` distinct vertices), so `condC 1` holds
vacuously. -/
theorem condC_one : condC 1 := by
  rw [condC_iff]
  intro c _
  have hab := c.a_ne_b; have hax := c.a_ne_x; have hay := c.a_ne_y
  have hbx := c.b_ne_x; have hby := c.b_ne_y; have hxy := c.x_ne_y
  exfalso
  have ha := (c.a 0).isLt; have hb := (c.b 0).isLt
  have hx := (c.x 0).isLt; have hy := (c.y 0).isLt
  have : ∀ u v : Fin 1 → Fin 3, u ≠ v → (u 0).1 ≠ (v 0).1 := fun u v huv h ↦
    huv (funext fun i ↦ by rw [Fin.eq_zero i]; exact Fin.ext h)
  have h1 := this _ _ hab; have h2 := this _ _ hax; have h3 := this _ _ hay
  have h4 := this _ _ hbx; have h5 := this _ _ hby; have h6 := this _ _ hxy
  omega

/-- Uncovered `Config 2` witness of type `t_3(2)` showing `¬ condC 2`. -/
def erratumDim2Cfg : Config 2 where
  a := ![0, 0]
  b := ![0, 1]
  x := ![1, 0]
  y := ![1, 1]
  a_ne_b := by decide
  a_ne_x := by decide
  a_ne_y := by decide
  b_ne_x := by decide
  b_ne_y := by decide
  x_ne_y := by decide

theorem erratumDim2Cfg_isType2 : IsType 2 erratumDim2Cfg := by
  refine isType_refl_of_canon ?_
  rw [isTypeCanon_iff]
  refine ⟨by omega, ?_⟩
  simp only [lastCoord_def, erratumDim2Cfg]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem not_erratumDim2Cfg_covered : ¬ erratumDim2Cfg.Covered := by
  rw [covered_def]
  rintro ⟨ℓ, P, ha, hb, hcov⟩
  have hlen : 1 + 2 * ℓ = 3 ^ 2 - 2 := covered_length_eq hcov
  have hℓ : ℓ = 3 := by omega
  subst hℓ
  let j0 : Fin 3 := ⟨0, by omega⟩
  have ha0 : erratumDim2Cfg.a ∈ P.edges j0 := by
    rw [← ha, LoosePath.startVertex_def, P.edge_eq j0]
    exact ⟨0, congrArg P.vertices (Fin.ext (by simp [j0]))⟩
  have hm0 := mem_edgeSet_Q3_iff.mp (P.edges_mem j0)
  obtain ⟨dir, rep, hed⟩ := hm0
  fin_cases dir
  · have hx0 : erratumDim2Cfg.x ∈ P.edges j0 := by
      rw [hed, mem_cubeLineEdge_iff]
      intro r hr
      have hr1 : r = 1 := Fin.ext (by
        have := r.isLt; have h := Fin.val_ne_of_ne hr; simp at h; omega)
      subst hr1
      rw [hed, mem_cubeLineEdge_iff] at ha0
      have ha_r := ha0 1 (by decide)
      simpa [erratumDim2Cfg] using ha_r
    rw [P.edge_eq j0] at hx0
    obtain ⟨t, ht⟩ := hx0
    have hmem : erratumDim2Cfg.x ∈ P.vertexSet := P.mem_vertexSet_iff.mpr ⟨_, ht⟩
    rw [hcov] at hmem
    exact hmem.2 (Or.inl rfl)
  · have hb0 : erratumDim2Cfg.b ∈ P.edges j0 := by
      rw [hed, mem_cubeLineEdge_iff]
      intro r hr
      have hr0 : r = 0 := Fin.ext (by
        have := r.isLt; have h := Fin.val_ne_of_ne hr; simp at h; omega)
      subst hr0
      rw [hed, mem_cubeLineEdge_iff] at ha0
      have ha_r := ha0 0 (by decide)
      simpa [erratumDim2Cfg] using ha_r
    rw [P.edge_eq j0] at hb0
    obtain ⟨t, ht⟩ := hb0
    have hbv : P.vertices ⟨6, by omega⟩ = erratumDim2Cfg.b := by
      simpa [LoosePath.endVertex_def] using hb
    have hinj := congrArg Fin.val (P.vertices_injective (ht.trans hbv.symm))
    simp only [loosePathVertIdx_val, j0, mul_zero, zero_add] at hinj
    have := t.isLt
    omega

/-- Counterexample showing `¬ condC 2`. -/
theorem not_condC_two : ¬ condC 2 := by
  intro hC
  exact not_erratumDim2Cfg_covered
    ((condC_iff_all_types 2).mp hC erratumDim2Cfg ⟨2, erratumDim2Cfg_isType2⟩)

/-- Counterexample showing Proposition `\ref{lem d-1aufd}` (`condC (d - 1) → condC d`) is false
at `d = 2` without the standing induction-step assumption `4 ≤ d`. -/
theorem not_condC_step_two : ¬ (condC (2 - 1) → condC 2) :=
  fun h ↦ not_condC_two (h condC_one)

/-- Explicit `Config 3` witness of type `t_2(3)` showing `¬ condC 3`. -/
def erratumDim3Cfg : Config 3 where
  a := ![0, 0, 0]
  b := ![0, 0, 1]
  x := ![0, 1, 1]
  y := ![0, 2, 1]
  a_ne_b := by decide
  a_ne_x := by decide
  a_ne_y := by decide
  b_ne_x := by decide
  b_ne_y := by decide
  x_ne_y := by decide

theorem erratumDim3Cfg_isType1 : IsType 1 erratumDim3Cfg := by
  rw [isType_iff_exists_split]
  refine ⟨1, false, ?_⟩
  simp only [Bool.false_eq_true, ↓reduceIte, erratumDim3Cfg]
  refine ⟨rfl, by decide, by decide, by decide,
    ⟨2, by decide, by decide⟩, ⟨2, by decide, by decide⟩, ⟨2, by decide, by decide⟩⟩

/-- Counterexample showing `¬ condC 3` via `not_hasLooseHamiltonPath_Q3_three`. -/
theorem not_condC_three : ¬ condC 3 := by
  intro hC
  have hcov := (condC_iff_all_types 3).mp hC erratumDim3Cfg ⟨1, erratumDim3Cfg_isType1⟩
  rw [covered_def] at hcov
  obtain ⟨ℓ, P, _, hb, hPcov⟩ := hcov
  let f : Fin 3 → (Fin 3 → Fin 3) := ![erratumDim3Cfg.b, erratumDim3Cfg.x, erratumDim3Cfg.y]
  have hfinj : Function.Injective f := fun s₁ s₂ h ↦ by
    fin_cases s₁ <;> fin_cases s₂ <;> first | rfl | exact absurd h (by decide)
  let e : Set (Fin 3 → Fin 3) := cubeLineEdge 3 3 1 erratumDim3Cfg.b
  have he : e ∈ E(Q3 3) := mem_edgeSet_Q3_iff.mpr ⟨1, erratumDim3Cfg.b, rfl⟩
  have hrange : Set.range f = e := by
    ext w
    simp only [Set.mem_range, mem_cubeLineEdge_iff, e, f]
    constructor
    · rintro ⟨s, rfl⟩ r hr
      fin_cases s <;> fin_cases r <;> first | exact absurd rfl hr | rfl
    · intro hw
      have h0 : w 0 = 0 := hw 0 (by decide)
      have h2 : w 2 = 1 := hw 2 (by decide)
      rcases (by omega : (w 1).1 = 0 ∨ (w 1).1 = 1 ∨ (w 1).1 = 2) with h1 | h1 | h1
      · have hw1 : w 1 = 0 := Fin.ext h1
        refine ⟨0, funext fun r ↦ ?_⟩
        fin_cases r <;> simp [erratumDim3Cfg, h0, h2, hw1]
      · have hw1 : w 1 = 1 := Fin.ext h1
        refine ⟨1, funext fun r ↦ ?_⟩
        fin_cases r <;> simp [erratumDim3Cfg, h0, h2, hw1]
      · have hw1 : w 1 = 2 := Fin.ext h1
        refine ⟨2, funext fun r ↦ ?_⟩
        fin_cases r <;> simp [erratumDim3Cfg, h0, h2, hw1]
  have hjoin : P.endVertex = f ⟨0, by omega⟩ := by simpa [f] using hb
  have hdisj : P.vertexSet ∩ e ⊆ {P.endVertex} := by
    intro w ⟨hwP, hwe⟩
    rw [hPcov] at hwP
    rw [← hrange] at hwe
    obtain ⟨s, rfl⟩ := hwe
    fin_cases s
    · simp only [Set.mem_singleton_iff, f]; exact hb.symm
    · exact absurd (Or.inl rfl) hwP.2
    · exact absurd (Or.inr rfl) hwP.2
  refine not_hasLooseHamiltonPath_Q3_three
    (hasLooseHamiltonPath_iff.mpr ⟨ℓ + 1, P.snocEdge he f hfinj hrange hjoin hdisj, ?_⟩)
  rw [LoosePath.snocEdge_vertexSet, hPcov, ← hrange, cubeHypergraph_vertexSet]
  ext w
  simp only [Set.mem_union, Set.mem_sdiff, Set.mem_univ, Set.mem_insert_iff,
    Set.mem_singleton_iff, true_and, Set.mem_range, iff_true]
  by_cases hwx : w = erratumDim3Cfg.x
  · right; exact ⟨1, by simp [f, hwx]⟩
  · by_cases hwy : w = erratumDim3Cfg.y
    · right; exact ⟨2, by simp [f, hwy]⟩
    · left; exact not_or.mpr ⟨hwx, hwy⟩

end PropDStepErratum

section InductionTableErrata

/-- Explicit `d = 5` witness of type `t_2(5)` with penultimate row `r_8 = 0102` and `a' = b'`
where the claimed coordinate-swap reduction (`main.tex:598-600`) fails `IsType 0`. -/
def erratumCase2R8 : Config 5 where
  a := ![0, 0, 0, 0, 0]
  b := ![0, 0, 0, 1, 0]
  x := ![1, 1, 1, 0, 1]
  y := ![1, 1, 2, 2, 2]
  a_ne_b := by decide
  a_ne_x := by decide
  a_ne_y := by decide
  b_ne_x := by decide
  b_ne_y := by decide
  x_ne_y := by decide

theorem erratumCase2R8_isType1 : IsTypeCanon 1 erratumCase2R8 := by
  rw [isTypeCanon_iff]
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
  · simp [erratumCase2R8]
  · simp [erratumCase2R8]
  · simp [erratumCase2R8]
  · simp [erratumCase2R8]
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    refine ⟨?_, ?_, ?_⟩
    · intro h; have h3 := congrFun h 3; simp [initPrefix_apply, erratumCase2R8] at h3
    · intro h; have h0 := congrFun h 0; simp [initPrefix_apply, erratumCase2R8] at h0
    · intro h; have h0 := congrFun h 0; simp [initPrefix_apply, erratumCase2R8] at h0

theorem erratumCase2R8_row3 : erratumCase2R8.row 3 = ![0, 1, 0, 2] := by
  funext t; fin_cases t <;> simp [erratumCase2R8]

private lemma not_type0_branch {d : ℕ} {a b x y : Fin d → Fin 3} (i : Fin d)
    (h : a i = x i ∧ a i ≠ b i ∧ a i ≠ y i ∧ b i ≠ y i ∧
      (∃ j : Fin d, j ≠ i ∧ a j ≠ b j) ∧
      (∃ j : Fin d, j ≠ i ∧ a j ≠ x j) ∧
      (∃ j : Fin d, j ≠ i ∧ a j ≠ y j))
    (hfail : ¬ (a i = x i ∧ a i ≠ b i ∧ a i ≠ y i ∧ b i ≠ y i) ∨
      ¬ (∃ j : Fin d, j ≠ i ∧ a j ≠ b j) ∨
      ¬ (∃ j : Fin d, j ≠ i ∧ a j ≠ x j) ∨
      ¬ (∃ j : Fin d, j ≠ i ∧ a j ≠ y j)) : False := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7⟩
  rcases hfail with hf | hf | hf | hf
  · exact hf ⟨h1, h2, h3, h4⟩
  · exact hf h5
  · exact hf h6
  · exact hf h7

private lemma not_type1_branch {d : ℕ} {a b x y : Fin d → Fin 3} (i : Fin d)
    (h : a i = b i ∧ a i ≠ x i ∧ a i ≠ y i ∧ x i ≠ y i ∧
      (∃ j : Fin d, j ≠ i ∧ a j ≠ b j) ∧
      (∃ j : Fin d, j ≠ i ∧ a j ≠ x j) ∧
      (∃ j : Fin d, j ≠ i ∧ a j ≠ y j))
    (hfail : ¬ (a i = b i ∧ a i ≠ x i ∧ a i ≠ y i ∧ x i ≠ y i) ∨
      ¬ (∃ j : Fin d, j ≠ i ∧ a j ≠ b j) ∨
      ¬ (∃ j : Fin d, j ≠ i ∧ a j ≠ x j) ∨
      ¬ (∃ j : Fin d, j ≠ i ∧ a j ≠ y j)) : False := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7⟩
  rcases hfail with hf | hf | hf | hf
  · exact hf ⟨h1, h2, h3, h4⟩
  · exact hf h5
  · exact hf h6
  · exact hf h7

theorem erratumCase2R8_not_isType0 : ¬ IsType 0 erratumCase2R8 := by
  rw [isType_iff_exists_split]
  rintro ⟨i, sw, hsplit⟩
  dsimp only at hsplit
  fin_cases i <;> cases sw <;>
    simp only [erratumCase2R8, ↓reduceIte, Bool.false_eq_true] at hsplit <;>
    exact not_type0_branch _ hsplit (by decide)

/-- Explicit `d = 5` witness of type `t_2(5)` with penultimate row `r_{11} = 0112` and
`b' = x'` where swapping `a, b` (`main.tex:598-600`) fails `IsType 1`. -/
def erratumCase2R11 : Config 5 where
  a := ![0, 1, 2, 0, 0]
  b := ![0, 0, 0, 1, 0]
  x := ![0, 0, 0, 1, 1]
  y := ![1, 1, 2, 2, 2]
  a_ne_b := by decide
  a_ne_x := by decide
  a_ne_y := by decide
  b_ne_x := by decide
  b_ne_y := by decide
  x_ne_y := by decide

theorem erratumCase2R11_isType1 : IsTypeCanon 1 erratumCase2R11 := by
  rw [isTypeCanon_iff]
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
  · simp [erratumCase2R11]
  · simp [erratumCase2R11]
  · simp [erratumCase2R11]
  · simp [erratumCase2R11]
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    refine ⟨?_, ?_, ?_⟩
    · intro h; have h1 := congrFun h 1; simp [initPrefix_apply, erratumCase2R11] at h1
    · intro h; have h1 := congrFun h 1; simp [initPrefix_apply, erratumCase2R11] at h1
    · intro h; have h0 := congrFun h 0; simp [initPrefix_apply, erratumCase2R11] at h0

theorem erratumCase2R11_row3 : erratumCase2R11.row 3 = ![0, 1, 1, 2] := by
  funext t; fin_cases t <;> simp [erratumCase2R11]

theorem erratumCase2R11_swapAB_not_isType1 : ¬ IsType 1 erratumCase2R11.swapAB := by
  rw [isType_iff_exists_split]
  rintro ⟨i, sw, hsplit⟩
  dsimp only at hsplit
  fin_cases i <;> cases sw <;>
    simp only [Config.swapAB_a, Config.swapAB_b, Config.swapAB_x, Config.swapAB_y,
      erratumCase2R11, ↓reduceIte, Bool.false_eq_true] at hsplit <;>
    exact not_type1_branch _ hsplit (by decide)

/-- Explicit `d = 5` witness of type `t_3(5)` with penultimate row `r_5 = 0012` and `a' = x'`
where the claimed reduction to `t_2(5)` (`main.tex:620-621`) fails `IsType 1`. -/
def erratumCase3R5 : Config 5 where
  a := ![0, 0, 0, 0, 0]
  b := ![0, 0, 1, 0, 1]
  x := ![0, 0, 0, 1, 0]
  y := ![1, 1, 2, 2, 1]
  a_ne_b := by decide
  a_ne_x := by decide
  a_ne_y := by decide
  b_ne_x := by decide
  b_ne_y := by decide
  x_ne_y := by decide

theorem erratumCase3R5_isType2 : IsTypeCanon 2 erratumCase3R5 := by
  rw [isTypeCanon_iff]
  refine ⟨by omega, ?_⟩
  simp [erratumCase3R5]

theorem erratumCase3R5_row3 : erratumCase3R5.row 3 = ![0, 0, 1, 2] := by
  funext t; fin_cases t <;> simp [erratumCase3R5]

theorem erratumCase3R5_not_isType1 : ¬ IsType 1 erratumCase3R5 := by
  rw [isType_iff_exists_split]
  rintro ⟨i, sw, hsplit⟩
  dsimp only at hsplit
  fin_cases i <;> cases sw <;>
    simp only [erratumCase3R5, ↓reduceIte, Bool.false_eq_true] at hsplit <;>
    exact not_type1_branch _ hsplit (by decide)

/-- Explicit `d = 5` witness of type `t_3(5)` with penultimate row `r_{12} = 0120` where the
claimed reduction to `t_1(5)` (`main.tex:622-624`) fails `IsType 0`. -/
def erratumCase3R12 : Config 5 where
  a := ![0, 0, 0, 0, 0]
  b := ![1, 1, 1, 1, 1]
  x := ![0, 0, 0, 2, 0]
  y := ![1, 1, 1, 0, 1]
  a_ne_b := by decide
  a_ne_x := by decide
  a_ne_y := by decide
  b_ne_x := by decide
  b_ne_y := by decide
  x_ne_y := by decide

theorem erratumCase3R12_isType2 : IsTypeCanon 2 erratumCase3R12 := by
  rw [isTypeCanon_iff]
  refine ⟨by omega, ?_⟩
  simp [erratumCase3R12]

theorem erratumCase3R12_row3 : erratumCase3R12.row 3 = ![0, 1, 2, 0] := by
  funext t; fin_cases t <;> simp [erratumCase3R12]

theorem erratumCase3R12_not_isType0 : ¬ IsType 0 erratumCase3R12 := by
  rw [isType_iff_exists_split]
  rintro ⟨i, sw, hsplit⟩
  dsimp only at hsplit
  fin_cases i <;> cases sw <;>
    simp only [erratumCase3R12, ↓reduceIte, Bool.false_eq_true] at hsplit <;>
    exact not_type0_branch _ hsplit (by decide)

/-- Explicit `d = 5` witness of type `t_3(5)` with penultimate row `r_{11} = 0112` where
swapping `(a, b)` and `(x, y)` (`main.tex:622-624`) fails `IsType 0`. -/
def erratumCase3R11 : Config 5 where
  a := ![0, 0, 0, 0, 0]
  b := ![1, 1, 1, 1, 1]
  x := ![0, 0, 0, 1, 0]
  y := ![1, 1, 1, 2, 1]
  a_ne_b := by decide
  a_ne_x := by decide
  a_ne_y := by decide
  b_ne_x := by decide
  b_ne_y := by decide
  x_ne_y := by decide

theorem erratumCase3R11_isType2 : IsTypeCanon 2 erratumCase3R11 := by
  rw [isTypeCanon_iff]
  refine ⟨by omega, ?_⟩
  simp [erratumCase3R11]

theorem erratumCase3R11_row3 : erratumCase3R11.row 3 = ![0, 1, 1, 2] := by
  funext t; fin_cases t <;> simp [erratumCase3R11]

theorem erratumCase3R11_swapAB_not_isType0 : ¬ IsType 0 erratumCase3R11.swapAB := by
  rw [isType_iff_exists_split]
  rintro ⟨i, sw, hsplit⟩
  dsimp only at hsplit
  fin_cases i <;> cases sw <;>
    simp only [Config.swapAB_a, Config.swapAB_b, Config.swapAB_x, Config.swapAB_y,
      erratumCase3R11, ↓reduceIte, Bool.false_eq_true] at hsplit <;>
    exact not_type0_branch _ hsplit (by decide)

/-- Layer-2 configuration `(v, w, y, a)` for Case 2 `r_{10}` (`0111`) constructed using the
paper's erroneous pair `(v, y)` (`main.tex:770`): `v'` agrees with `y'` at coordinate `0`,
while `v'` and `w'` agree at coordinates `1, 2`, yet `IsPhi 2` fails. -/
def erratumCase2R10PaperL2 : Config 4 where
  a := ![1, 2, 2, 1]
  b := ![2, 2, 2, 0]
  x := ![1, 1, 1, 1]
  y := ![0, 0, 0, 0]
  a_ne_b := by decide
  a_ne_x := by decide
  a_ne_y := by decide
  b_ne_x := by decide
  b_ne_y := by decide
  x_ne_y := by decide

private lemma not_phi2_branch {d : ℕ} {a b x y : Fin d → Fin 3} (i : Fin d)
    (h : a i = x i ∧ b i = y i ∧ a i ≠ b i ∧
      (∃ j : Fin d, j ≠ i ∧ (a j = y j ∨ b j = x j)))
    (hfail : ¬ (a i = x i ∧ b i = y i ∧ a i ≠ b i) ∨
      ¬ (∃ j : Fin d, j ≠ i ∧ (a j = y j ∨ b j = x j))) : False := by
  rcases h with ⟨h1, h2, h3, h4⟩
  rcases hfail with hf | hf
  · exact hf ⟨h1, h2, h3⟩
  · exact hf h4

/-- Counterexample showing the paper's `(v, y)` choice (`main.tex:770`) fails `φ_3`. -/
theorem not_isPhi_case2R10_paper : ¬ IsPhi 2 erratumCase2R10PaperL2 := by
  rw [isPhi_iff_exists_split]
  rintro ⟨i, sw, hsplit⟩
  dsimp only at hsplit
  fin_cases i <;> cases sw <;>
    simp only [erratumCase2R10PaperL2, ↓reduceIte, Bool.false_eq_true] at hsplit <;>
    exact not_phi2_branch _ hsplit (by decide)

/-- Repaired Layer-2 configuration `(v, w, y, a)` for Case 2 `r_{10}` (`0111`) using pair
`(v, a)`: `v'` agrees with `a'` at coordinate `0`, satisfying `IsPhi 2`. -/
def erratumCase2R10RepairedL2 : Config 4 where
  a := ![0, 2, 2, 1]
  b := ![2, 2, 2, 0]
  x := ![1, 1, 1, 1]
  y := ![0, 0, 0, 0]
  a_ne_b := by decide
  a_ne_x := by decide
  a_ne_y := by decide
  b_ne_x := by decide
  b_ne_y := by decide
  x_ne_y := by decide

/-- Witness that pairing `(v, a)` restores `IsPhi 2` for Case 2 `r_{10}`. -/
theorem isPhi_case2R10_repaired : IsPhi 2 erratumCase2R10RepairedL2 := by
  rw [isPhi_iff_exists_split]
  refine ⟨3, false, rfl, rfl, by decide, 0, by decide, Or.inl rfl⟩

end InductionTableErrata

end Papers.arxiv_2406_00401
