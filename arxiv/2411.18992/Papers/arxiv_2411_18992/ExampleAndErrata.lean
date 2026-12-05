module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irena Hrastnik Ladinek, "Optimal
   $L(2,1)$-labeling of certain strong graph bundles cycles over cycles", arXiv:2411.18992,
   https://arxiv.org/abs/2411.18992. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_18992.ModularArithmetic
public import Papers.arxiv_2411_18992.BundlePreliminaries
public import Papers.arxiv_2411_18992.SpanningProductLabeling
public import Papers.arxiv_2411_18992.MainTheorem

/-!
# Benchmark Examples, Multi-Edge Witness, and Figure 1 Errata

This module formalizes the Section 3 benchmark example for $C_{13} \boxtimes^{\sigma_\ell}
C_{11}$ ($\ell \in \{3, 5, 6, 8\}$), intended-domain witnesses across smaller and larger cycle
orders (including a genuine multi-edge gauge-twisted strong bundle over $C_4$ with monodromy
$\sigma_6$), and Lean-verified discrepancy witnesses and single-entry repairs for two misprinted
vertex labels in Figure 1 of Irena Hrastnik Ladinek's *Optimal
$L(2,1)$-labeling of certain strong graph bundles cycles over cycles* (`arXiv:2411.18992`). All
results are proved under standard Lean axioms.

## Main declarations

* **Example and cycle-bundle witnesses**: `example_cycle13_bundle11_lambdaNumber_eq_ten`,
  `cycle3_bundle11_shift10_lambdaNumber_eq_ten`, `cycle4_bundle22_shift6_lambdaNumber_eq_ten`.
* **Multi-edge gauge-twisted witness**: `multiTwistSigma`, `multiTwistSigma_def`,
  `multiTwistSigma_symm`, `multiTwistSigma_nontrivial_edges`, `cycleMonodromy_multiTwistSigma`,
  `multiTwist_strongBundle_lambdaNumber_eq_ten`.
* **Figure 1(b) discrepancy and repair**: `figure1bTikzLabel`, `figure1bTikzLabel_def`,
  `figure1bTikzLabel_nine_eight`, `figure1bTikzLabel_ten_eight`, `fLabel_two_nine_eight`,
  `figure1bTikzLabel_not_isL21Labeling_*`, `figure1bTikzLabel_repaired_*`.
* **Figure 1(c) discrepancy and repair**: `figure1cTikzLabel`, `figure1cTikzLabel_def`,
  `figure1cTikzLabel_four_nine`, `figure1cTikzLabel_four_eight`, `gLabel_one_four_nine`,
  `figure1cTikzLabel_not_isL21Labeling_*`, `figure1cTikzLabel_repaired_*`.

## Source correspondence

`main.tex`:
* Section 3, Example (`main.tex` lines 295--298): `example_cycle13_bundle11_lambdaNumber_eq_ten`.
* Section 2--3, monodromy normal form (`main.tex` lines 132--135, 170--173): `multiTwistSigma`,
  `cycleMonodromy_multiTwistSigma`, `multiTwist_strongBundle_lambdaNumber_eq_ten`.
* Section 3, Figure `\ref{slika1}` (`main.tex` lines 390--440, 466--536, 597--602):
  `figure1bTikzLabel*`, `figure1cTikzLabel*`.

## Formalization Notes

1. Section 3, Figure `\ref{slika1}`(b) (`main.tex` line 428): the TikZ node at `(24.4, 9)` for
   `(i, j) = (9, 8)` in $f_2(i, j) = (2i + 6j) \bmod 11$ prints `1` instead of `0`. Adjacent
   vertices `(9, 8)` and `(10, 8)` receive `1` and `2` (gap `1 < 2`), refuting the
   $L(2, 1)$-condition on $P_{13} \boxtimes P_{11}$ and $C_{13} \boxtimes^{\sigma_8} C_{11}$
   (`figure1bTikzLabel_not_isL21Labeling_*`), while `(9, 8) ↦ 0` recovers `fLabel 2`.
2. Section 3, Figure `\ref{slika1}`(c) (`main.tex` line 520): the TikZ node at `(5.4, -4)` for
   `(i, j) = (4, 9)` in $g_1(i, j) = (5i + 2j) \bmod 11$ prints `3` instead of `5`. Adjacent
   vertices `(4, 8)` and `(4, 9)` both receive `3` (gap `0 < 2`), refuting the $L(2, 1)$-condition
   on $P_{13} \boxtimes P_{11}$ and $C_{13} \boxtimes^{\sigma_5} C_{11}$
   (`figure1cTikzLabel_not_isL21Labeling_*`), while `(4, 9) ↦ 5` recovers `gLabel 1`.
-/

public section

namespace Papers.arxiv_2411_18992

open SimpleGraph

/-! ### 1. Paper Example and Intended-Domain Witnesses -/

section ExampleAndWitnesses

/-- The cyclic strong graph bundle over the `13`-cycle with fiber `cycleGraph 11` and shift
`ℓ ∈ {3, 5, 6, 8}` has $\lambda$-number `10`. -/
theorem example_cycle13_bundle11_lambdaNumber_eq_ten {ℓ : ℤ}
    (hℓ : ℓ ∈ ({3, 5, 6, 8} : Set ℤ)) :
    (cyclicCycleBundle 13 (by decide) 11 ℓ).lambdaNumber = 10 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hℓ
  rcases hℓ with rfl | rfl | rfl | rfl
  · exact cycle13_bundle11_shift3_lambdaNumber_eq_ten
  · exact cycle13_bundle11_shift5_lambdaNumber_eq_ten
  · exact cycle13_bundle11_shift6_lambdaNumber_eq_ten
  · exact cycle13_bundle11_shift8_lambdaNumber_eq_ten

/-- Smaller-base witness: `cyclicCycleBundle 3 _ 11 10` (`m = 3, n = 11, ℓ = 10` arising from
`(11 * 2 - 4 * 3) % 11 = 10`) has $\lambda$-number `10`. -/
theorem cycle3_bundle11_shift10_lambdaNumber_eq_ten :
    (cyclicCycleBundle 3 (by decide) 11 10).lambdaNumber = 10 :=
  theorem_one_lambda_eq_ten (by decide) (by decide) (dvd_refl 11)
    (Or.inl rfl) 2 (Or.inl (by decide))

/-- Larger-fiber witness: `cyclicCycleBundle 4 _ 22 6` (`m = 4, n = 22, ℓ = 6` arising from
`(11 * 2 - 4 * 4) % 22 = 6`) has $\lambda$-number `10`. -/
theorem cycle4_bundle22_shift6_lambdaNumber_eq_ten :
    (cyclicCycleBundle 4 (by decide) 22 6).lambdaNumber = 10 :=
  theorem_one_lambda_eq_ten (by decide) (by decide) (by decide)
    (Or.inl rfl) 2 (Or.inl (by decide))

/-- Explicit multi-edge twisted transition family over `cycleGraph 4` with fiber `cycleGraph 11`,
assigning cyclic shifts `1, 2, 1, 2` along the oriented cycle `0 → 1 → 2 → 3 → 0` and their
inverses on reverse edges. -/
@[expose] def multiTwistSigma (u v : Fin 4) : cycleGraph 11 ≃g cycleGraph 11 :=
  if u = 0 ∧ v = 1 then cycleShiftIso 11 1
  else if u = 1 ∧ v = 0 then cycleShiftIso 11 (-1)
  else if u = 1 ∧ v = 2 then cycleShiftIso 11 2
  else if u = 2 ∧ v = 1 then cycleShiftIso 11 (-2)
  else if u = 2 ∧ v = 3 then cycleShiftIso 11 1
  else if u = 3 ∧ v = 2 then cycleShiftIso 11 (-1)
  else if u = 3 ∧ v = 0 then cycleShiftIso 11 2
  else if u = 0 ∧ v = 3 then cycleShiftIso 11 (-2)
  else Iso.refl

/-- Definitional equation for `multiTwistSigma`. -/
lemma multiTwistSigma_def (u v : Fin 4) :
    multiTwistSigma u v =
      if u = 0 ∧ v = 1 then cycleShiftIso 11 1
      else if u = 1 ∧ v = 0 then cycleShiftIso 11 (-1)
      else if u = 1 ∧ v = 2 then cycleShiftIso 11 2
      else if u = 2 ∧ v = 1 then cycleShiftIso 11 (-2)
      else if u = 2 ∧ v = 3 then cycleShiftIso 11 1
      else if u = 3 ∧ v = 2 then cycleShiftIso 11 (-1)
      else if u = 3 ∧ v = 0 then cycleShiftIso 11 2
      else if u = 0 ∧ v = 3 then cycleShiftIso 11 (-2)
      else Iso.refl := rfl

private lemma multiTwistSigma_edges :
    multiTwistSigma 0 1 = cycleShiftIso 11 1 ∧ multiTwistSigma 1 2 = cycleShiftIso 11 2 ∧
      multiTwistSigma 2 3 = cycleShiftIso 11 1 ∧ multiTwistSigma 3 0 = cycleShiftIso 11 2 := by
  simp [multiTwistSigma_def]

/-- Edge-symmetry of `multiTwistSigma` along every edge of `cycleGraph 4`. -/
theorem multiTwistSigma_symm :
    ∀ ⦃u v : Fin 4⦄, (cycleGraph 4).Adj u v →
      multiTwistSigma v u = (multiTwistSigma u v).symm := by
  intro u v huv
  fin_cases u <;> fin_cases v
  all_goals first
    | exact absurd huv (by decide)
    | simp [multiTwistSigma_def]

private lemma cycleShiftIso_eleven_ne_refl {ℓ : ℤ} (h0 : ℓ.natMod 11 ≠ 0) :
    cycleShiftIso 11 ℓ ≠ Iso.refl := by
  intro h
  have hval := congrArg (fun e : cycleGraph 11 ≃g cycleGraph 11 ↦ (e 0).val) h
  rw [cycleShiftIso_apply_val] at hval
  simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.cast_zero, zero_add, RelIso.refl_apply]
    at hval
  exact h0 hval

/-- All four forward edges of `cycleGraph 4` carry nontrivial twists under `multiTwistSigma`. -/
theorem multiTwistSigma_nontrivial_edges :
    multiTwistSigma 0 1 ≠ Iso.refl ∧ multiTwistSigma 1 2 ≠ Iso.refl ∧
      multiTwistSigma 2 3 ≠ Iso.refl ∧ multiTwistSigma 3 0 ≠ Iso.refl := by
  obtain ⟨h01, h12, h23, h30⟩ := multiTwistSigma_edges
  rw [h01, h12, h23, h30]
  refine ⟨cycleShiftIso_eleven_ne_refl (by decide), cycleShiftIso_eleven_ne_refl (by decide),
    cycleShiftIso_eleven_ne_refl (by decide), cycleShiftIso_eleven_ne_refl (by decide)⟩

/-- Monodromy of `multiTwistSigma` around `0 → 1 → 2 → 3 → 0` equals `cycleShiftIso 11 6`. -/
theorem cycleMonodromy_multiTwistSigma :
    cycleMonodromy 4 (by decide) multiTwistSigma = cycleShiftIso 11 6 := by
  obtain ⟨h01, h12, h23, h30⟩ := multiTwistSigma_edges
  rw [cycleMonodromy_def]
  change (multiTwistSigma 3 0).comp (cyclePathTransport multiTwistSigma 3 (by decide)) =
    cycleShiftIso 11 6
  rw [cyclePathTransport_succ, cyclePathTransport_succ, cyclePathTransport_succ,
    cyclePathTransport_zero]
  change (multiTwistSigma 3 0).comp ((multiTwistSigma 2 3).comp
    ((multiTwistSigma 1 2).comp ((multiTwistSigma 0 1).comp Iso.refl))) = cycleShiftIso 11 6
  rw [h30, h23, h12, h01, Iso.comp_refl, ← cycleShiftIso_add, ← cycleShiftIso_add,
    ← cycleShiftIso_add]
  exact congrArg (cycleShiftIso 11) (by decide)

/-- The strong graph bundle `(cycleGraph 4).strongBundle (cycleGraph 11) multiTwistSigma` has
$\lambda$-number `10` (with `a = 1`, `k = 2`, `(22 - 16) % 11 = 6`). -/
theorem multiTwist_strongBundle_lambdaNumber_eq_ten :
    ((cycleGraph 4).strongBundle (cycleGraph 11)
      multiTwistSigma multiTwistSigma_symm).lambdaNumber = 10 :=
  strongBundle_cycle_lambda_eq_ten (by decide) (by decide) (dvd_refl 11)
    multiTwistSigma multiTwistSigma_symm cycleMonodromy_multiTwistSigma
    (Or.inl rfl) 2 (Or.inl (by decide))

end ExampleAndWitnesses

/-! ### 2. Figure 1 TikZ Diagram Discrepancy Witnesses and Repairs -/

section FigureOneErrata

/-- The `13 × 11` grid labeling matching the printed second TikZ grid (`(i, j) ↦ 1` at `(9, 8)`
and `fLabel 2` at all remaining vertices). -/
@[expose] def figure1bTikzLabel (v : Fin 13 × Fin 11) : ℕ :=
  if v = (9, 8) then 1 else fLabel 2 v

/-- Definitional equation for `figure1bTikzLabel`. -/
lemma figure1bTikzLabel_def (v : Fin 13 × Fin 11) :
    figure1bTikzLabel v = if v = (9, 8) then 1 else fLabel 2 v := rfl

/-- Evaluation of `figure1bTikzLabel` at the perturbed vertex `(9, 8)`. -/
theorem figure1bTikzLabel_nine_eight : figure1bTikzLabel (9, 8) = 1 := by
  rw [figure1bTikzLabel_def, ite_eq_left rfl]

/-- Evaluation of `figure1bTikzLabel` at the adjacent vertex `(10, 8)`. -/
theorem figure1bTikzLabel_ten_eight : figure1bTikzLabel (10, 8) = 2 := by
  have hne : ((10 : Fin 13), (8 : Fin 11)) ≠ (9, 8) := by decide
  rw [figure1bTikzLabel_def, ite_eq_right hne, fLabel_def]; decide

/-- The intended value of `fLabel 2` at `(9, 8)` is `0`. -/
theorem fLabel_two_nine_eight : fLabel 2 ((9 : Fin 13), (8 : Fin 11)) = 0 := by
  rw [fLabel_def]; decide

/-- `figure1bTikzLabel` fails the adjacency gap `2` between `(9, 8)` and `(10, 8)`, so it is not
an $L(2, 1)$-labeling of `pathGraph 13 ⊠ pathGraph 11`. -/
theorem figure1bTikzLabel_not_isL21Labeling_pathProd :
    ¬ (pathGraph 13 ⊠ pathGraph 11).IsL21Labeling figure1bTikzLabel := by
  intro h
  have hadj : (pathGraph 13 ⊠ pathGraph 11).Adj (9, 8) (10, 8) := by
    rw [strongProd_adj]
    exact ⟨by decide, Or.inr (pathGraph_adj.mpr (Or.inl (by decide))), Or.inl rfl⟩
  have hgap := h.adj hadj
  rw [figure1bTikzLabel_nine_eight, figure1bTikzLabel_ten_eight] at hgap; omega

/-- `figure1bTikzLabel` is not an $L(2, 1)$-labeling of `cyclicCycleBundle 13 _ 11 8`. -/
theorem figure1bTikzLabel_not_isL21Labeling_bundle :
    ¬ (cyclicCycleBundle 13 (by decide) 11 8).IsL21Labeling figure1bTikzLabel :=
  fun h ↦ figure1bTikzLabel_not_isL21Labeling_pathProd
    (h.of_le (pathProd_path_le_cyclicCycleBundle (m := 13) (n := 11) (by decide) 8))

/-- Repairing the single entry `(9, 8) ↦ 0` in `figure1bTikzLabel` recovers `fLabel 2`. -/
theorem figure1bTikzLabel_repaired_eq :
    (fun v ↦ if v = (9, 8) then 0 else figure1bTikzLabel v) = fLabel 2 := by
  funext v
  by_cases hv : v = (9, 8)
  · subst hv; rw [ite_eq_left rfl, fLabel_two_nine_eight]
  · rw [ite_eq_right hv, figure1bTikzLabel_def, ite_eq_right hv]

/-- The single-entry repair of `figure1bTikzLabel` is an $L(2, 1)$-labeling of
`pathGraph 13 ⊠ pathGraph 11`. -/
theorem figure1bTikzLabel_repaired_isL21Labeling_pathProd :
    (pathGraph 13 ⊠ pathGraph 11).IsL21Labeling
      (fun v ↦ if v = (9, 8) then 0 else figure1bTikzLabel v) :=
  figure1bTikzLabel_repaired_eq ▸ path13_strongProd_path11_isL21Labeling_fTwo

/-- The single-entry repair of `figure1bTikzLabel` is an $L(2, 1)$-labeling of
`cyclicCycleBundle 13 _ 11 8`. -/
theorem figure1bTikzLabel_repaired_isL21Labeling_bundle :
    (cyclicCycleBundle 13 (by decide) 11 8).IsL21Labeling
      (fun v ↦ if v = (9, 8) then 0 else figure1bTikzLabel v) :=
  figure1bTikzLabel_repaired_eq ▸ cycle13_bundle11_shift8_isL21Labeling

/-- The `13 × 11` grid labeling matching the printed third TikZ grid (`(i, j) ↦ 3` at `(4, 9)`
and `gLabel 1` at all remaining vertices). -/
@[expose] def figure1cTikzLabel (v : Fin 13 × Fin 11) : ℕ :=
  if v = (4, 9) then 3 else gLabel 1 v

/-- Definitional equation for `figure1cTikzLabel`. -/
lemma figure1cTikzLabel_def (v : Fin 13 × Fin 11) :
    figure1cTikzLabel v = if v = (4, 9) then 3 else gLabel 1 v := rfl

/-- Evaluation of `figure1cTikzLabel` at the perturbed vertex `(4, 9)`. -/
theorem figure1cTikzLabel_four_nine : figure1cTikzLabel (4, 9) = 3 := by
  rw [figure1cTikzLabel_def, ite_eq_left rfl]

/-- Evaluation of `figure1cTikzLabel` at the adjacent vertex `(4, 8)`. -/
theorem figure1cTikzLabel_four_eight : figure1cTikzLabel (4, 8) = 3 := by
  have hne : ((4 : Fin 13), (8 : Fin 11)) ≠ (4, 9) := by decide
  rw [figure1cTikzLabel_def, ite_eq_right hne, gLabel_def]; decide

/-- The intended value of `gLabel 1` at `(4, 9)` is `5`. -/
theorem gLabel_one_four_nine : gLabel 1 ((4 : Fin 13), (9 : Fin 11)) = 5 := by
  rw [gLabel_def]; decide

/-- `figure1cTikzLabel` assigns equal label `3` to adjacent vertices `(4, 8)` and `(4, 9)`, so
it is not an $L(2, 1)$-labeling of `pathGraph 13 ⊠ pathGraph 11`. -/
theorem figure1cTikzLabel_not_isL21Labeling_pathProd :
    ¬ (pathGraph 13 ⊠ pathGraph 11).IsL21Labeling figure1cTikzLabel := by
  intro h
  have hadj : (pathGraph 13 ⊠ pathGraph 11).Adj (4, 8) (4, 9) := by
    rw [strongProd_adj]
    exact ⟨by decide, Or.inl rfl, Or.inr (pathGraph_adj.mpr (Or.inl (by decide)))⟩
  have hgap := h.adj hadj
  rw [figure1cTikzLabel_four_eight, figure1cTikzLabel_four_nine] at hgap; omega

/-- `figure1cTikzLabel` is not an $L(2, 1)$-labeling of `cyclicCycleBundle 13 _ 11 5`. -/
theorem figure1cTikzLabel_not_isL21Labeling_bundle :
    ¬ (cyclicCycleBundle 13 (by decide) 11 5).IsL21Labeling figure1cTikzLabel :=
  fun h ↦ figure1cTikzLabel_not_isL21Labeling_pathProd
    (h.of_le (pathProd_path_le_cyclicCycleBundle (m := 13) (n := 11) (by decide) 5))

/-- Repairing the single entry `(4, 9) ↦ 5` in `figure1cTikzLabel` recovers `gLabel 1`. -/
theorem figure1cTikzLabel_repaired_eq :
    (fun v ↦ if v = (4, 9) then 5 else figure1cTikzLabel v) = gLabel 1 := by
  funext v
  by_cases hv : v = (4, 9)
  · subst hv; rw [ite_eq_left rfl, gLabel_one_four_nine]
  · rw [ite_eq_right hv, figure1cTikzLabel_def, ite_eq_right hv]

/-- The single-entry repair of `figure1cTikzLabel` is an $L(2, 1)$-labeling of
`pathGraph 13 ⊠ pathGraph 11`. -/
theorem figure1cTikzLabel_repaired_isL21Labeling_pathProd :
    (pathGraph 13 ⊠ pathGraph 11).IsL21Labeling
      (fun v ↦ if v = (4, 9) then 5 else figure1cTikzLabel v) :=
  figure1cTikzLabel_repaired_eq ▸ path13_strongProd_path11_isL21Labeling_gOne

/-- The single-entry repair of `figure1cTikzLabel` is an $L(2, 1)$-labeling of
`cyclicCycleBundle 13 _ 11 5`. -/
theorem figure1cTikzLabel_repaired_isL21Labeling_bundle :
    (cyclicCycleBundle 13 (by decide) 11 5).IsL21Labeling
      (fun v ↦ if v = (4, 9) then 5 else figure1cTikzLabel v) :=
  figure1cTikzLabel_repaired_eq ▸ cycle13_bundle11_shift5_isL21Labeling

end FigureOneErrata

end Papers.arxiv_2411_18992
