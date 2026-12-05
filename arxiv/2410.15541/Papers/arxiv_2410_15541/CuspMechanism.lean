module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomohiro Tachi, "A Proper Definition of
   Higher Order Rigidity", arXiv:2410.15541, https://arxiv.org/abs/2410.15541. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_15541.CuspImplicitBranch
public import Papers.arxiv_2410_15541.Displacement

/-!
# Concrete Watt's Cusp Mechanism Framework and 3rd-Order Divergence

Formalization of the connected Watt's cusp mechanism (`arXiv:2410.15541`, `v1`, Section 4 and
Figures 1--2):

* Concrete 11-vertex planar framework `(cuspGraph, cuspConfig, cuspPins)` with pinned frame
  property (`isPinnedFrame_cuspConfig`) and non-degenerate bars (`cuspConfig_bar_ne`).
* Absence of any nontrivial classic 3rd-order flex (`not_exists_isClassicOrderFlex_three_cusp`).
* Exact finite flexibility (`isPinnedFinitelyFlexible_cuspGraph`), proposed 3rd-order
  infinitesimal flexibility (`isPinnedOrderFlexible_three_cuspGraph`), bifurcated finite modes
  with downward curvature and opposite 3rd-derivative tilts (`exists_bifurcated_modes_cuspGraph`),
  and failure of local rigidity (`not_isLocallyRigid_cuspGraph`).

## Main declarations

* `Papers.arxiv_2410_15541.cuspConfig`,
  `Papers.arxiv_2410_15541.cuspPins`,
  `Papers.arxiv_2410_15541.cuspGraph`
* `Papers.arxiv_2410_15541.isPinnedFrame_cuspConfig`,
  `Papers.arxiv_2410_15541.cuspConfig_bar_ne`
* `Papers.arxiv_2410_15541.not_exists_isClassicOrderFlex_three_cusp`
* `Papers.arxiv_2410_15541.isPinnedFinitelyFlexible_cuspGraph`,
  `Papers.arxiv_2410_15541.isPinnedOrderFlexible_three_cuspGraph`,
  `Papers.arxiv_2410_15541.exists_bifurcated_modes_cuspGraph`,
  `Papers.arxiv_2410_15541.not_isLocallyRigid_cuspGraph`

## Source correspondence

* Section 4 (`high-order-flexibility.tex` lines 232--385) and Figures 1--2
  (`cusp-mechanism.pdf`): `cuspConfig`, `cuspPins`, `cuspGraph`,
  `not_exists_isClassicOrderFlex_three_cusp`, `isPinnedFinitelyFlexible_cuspGraph`,
  `isPinnedOrderFlexible_three_cuspGraph`, `exists_bifurcated_modes_cuspGraph`,
  `not_isLocallyRigid_cuspGraph`.

## Formalization Notes

None in this module (see `README.md#formalization-notes`).
-/

public section

open scoped ContDiff EuclideanGeometry InnerProductSpace Topology
open Asymptotics Filter

namespace Papers.arxiv_2410_15541

section CuspMechanismFramework

/-- Initial 11-vertex planar configuration (`cuspConfig`) of the connected Watt's cusp mechanism
(Figures 1--2): pins `c₁ = (0,0)`, `c₂ = (3,1)`, `c̄₁ = (6,0)`, left Watt linkage
`(p₁, p₂, q, r)`, and right mirror Watt linkage `(p̄₁, p̄₂, q̄, r̄)`. -/
@[expose] noncomputable def cuspConfig : Fin 11 → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[0, 0] | 1 => !₂[3, 1] | 2 => !₂[6, 0]
  | 3 => !₂[1, 0] | 4 => !₂[2, 1] | 5 => !₂[3 / 2, 1 / 2] | 6 => !₂[1, 1]
  | 7 => !₂[5, 0] | 8 => !₂[4, 1] | 9 => !₂[9 / 2, 1 / 2] | 10 => !₂[5, 1]

/-- Pinned vertex set `P = {0, 1, 2}` (`c₁, c₂, c̄₁`) for `cuspGraph`. -/
@[expose] def cuspPins : Set (Fin 11) := {0, 1, 2}

/-- Bar-and-joint graph `cuspGraph` on `Fin 11`: crank bars `{0,3}, {1,4}, {1,8}, {2,7}`,
horizontal connecting bar `{5,9}`, and rigid `K₄` couplers on `{3,4,5,6}` and `{7,8,9,10}`. -/
@[expose] def cuspGraph : SimpleGraph (Fin 11) where
  Adj u v := u ≠ v ∧
    (s(u, v) ∈ ({s(0, 3), s(1, 4), s(1, 8), s(2, 7), s(5, 9)} : Finset (Sym2 (Fin 11))) ∨
      (u ∈ ({3, 4, 5, 6} : Finset (Fin 11)) ∧ v ∈ ({3, 4, 5, 6} : Finset (Fin 11))) ∨
      (u ∈ ({7, 8, 9, 10} : Finset (Fin 11)) ∧ v ∈ ({7, 8, 9, 10} : Finset (Fin 11))))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by
    rcases h with h | ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
      [exact Or.inl (by simpa [Sym2.eq_swap] using h); exact Or.inr (Or.inl ⟨hv, hu⟩);
       exact Or.inr (Or.inr ⟨hv, hu⟩)]⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization of `cuspGraph`. -/
@[simp, grind =]
theorem cuspGraph_adj {u v : Fin 11} :
    cuspGraph.Adj u v ↔ u ≠ v ∧
      (s(u, v) ∈ ({s(0, 3), s(1, 4), s(1, 8), s(2, 7), s(5, 9)} : Finset (Sym2 (Fin 11))) ∨
        (u ∈ ({3, 4, 5, 6} : Finset (Fin 11)) ∧ v ∈ ({3, 4, 5, 6} : Finset (Fin 11))) ∨
        (u ∈ ({7, 8, 9, 10} : Finset (Fin 11)) ∧ v ∈ ({7, 8, 9, 10} : Finset (Fin 11)))) :=
  Iff.rfl

/-- The pinned vertices `{0, 1, 2}` (`(0,0), (3,1), (6,0)`) affinely span `ℝ²`, so
`(cuspConfig, cuspPins)` is a pinned frame. -/
theorem isPinnedFrame_cuspConfig : IsPinnedFrame cuspConfig cuspPins := by
  rw [isPinnedFrame_iff, eq_top_iff]; intro y _
  have h0 : !₂[(0 : ℝ), 0] ∈ affineSpan ℝ (cuspConfig '' cuspPins) :=
    subset_affineSpan ℝ _ ⟨0, by simp [cuspPins], rfl⟩
  have h1 : !₂[(3 : ℝ), 1] ∈ affineSpan ℝ (cuspConfig '' cuspPins) :=
    subset_affineSpan ℝ _ ⟨1, by simp [cuspPins], rfl⟩
  have h2 : !₂[(6 : ℝ), 0] ∈ affineSpan ℝ (cuspConfig '' cuspPins) :=
    subset_affineSpan ℝ _ ⟨2, by simp [cuspPins], rfl⟩
  have hmem := Submodule.add_mem _ (Submodule.smul_mem _ (y 1) (AffineSubspace.vsub_mem_direction
    h1 h0)) (Submodule.smul_mem _ ((y 0 - 3 * y 1) / 6) (AffineSubspace.vsub_mem_direction h2 h0))
  have hy : y = (y 1 • (!₂[(3 : ℝ), 1] -ᵥ !₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) +
      ((y 0 - 3 * y 1) / 6) • (!₂[(6 : ℝ), 0] -ᵥ !₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))) +ᵥ
      (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) := by
    ext i; fin_cases i <;> [ (simp; ring) ; simp ]
  exact hy ▸ AffineSubspace.vadd_mem_of_mem_direction hmem h0

/-- Every bar of `(cuspGraph, cuspConfig)` has strictly positive initial length. -/
theorem cuspConfig_bar_ne : ∀ ⦃u v : Fin 11⦄, cuspGraph.Adj u v → cuspConfig u ≠ cuspConfig v := by
  intro u v huv heq
  have hc := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ (p 0, p 1)) heq
  fin_cases u <;> fin_cases v <;> simp [cuspGraph_adj, cuspConfig] at huv hc

private lemma cusp_euclid2_inner (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]; ring

private lemma classicFlex_order_eqs {ξ : ℕ → Fin 11 → EuclideanSpace ℝ (Fin 2)}
    (hflex : IsClassicOrderFlex cuspGraph cuspConfig cuspPins 3 ξ) {u v : Fin 11}
    (huv : cuspGraph.Adj u v) : ⟪cuspConfig u - cuspConfig v, ξ 1 u - ξ 1 v⟫_ℝ = 0 ∧
    ⟪cuspConfig u - cuspConfig v, ξ 2 u - ξ 2 v⟫_ℝ + ⟪ξ 1 u - ξ 1 v, ξ 1 u - ξ 1 v⟫_ℝ = 0 ∧
    ⟪cuspConfig u - cuspConfig v, ξ 3 u - ξ 3 v⟫_ℝ +
      3 * ⟪ξ 1 u - ξ 1 v, ξ 2 u - ξ 2 v⟫_ℝ = 0 := by
  have h1 := hflex.2.2 1 (by simp) huv; have h2 := hflex.2.2 2 (by simp) huv
  have h3 := hflex.2.2 3 (by simp) huv
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.reduceSub,
    hflex.1] at h1 h2 h3; norm_num [Nat.choose] at h1 h2 h3
  rw [real_inner_comm (cuspConfig u - cuspConfig v) (ξ 1 u - ξ 1 v)] at h1
  rw [real_inner_comm (cuspConfig u - cuspConfig v) (ξ 2 u - ξ 2 v),
    ← real_inner_self_eq_norm_sq] at h2
  rw [real_inner_comm (cuspConfig u - cuspConfig v) (ξ 3 u - ξ 3 v),
    real_inner_comm (ξ 1 u - ξ 1 v) (ξ 2 u - ξ 2 v)] at h3
  exact ⟨by linarith only [h1], by linarith only [h2], by linarith only [h3]⟩

private lemma cuspAdj {u v : Fin 11} (h : u ≠ v ∧
    (s(u, v) ∈ ({s(0, 3), s(1, 4), s(1, 8), s(2, 7), s(5, 9)} : Finset (Sym2 (Fin 11))) ∨
      (u ∈ ({3, 4, 5, 6} : Finset (Fin 11)) ∧ v ∈ ({3, 4, 5, 6} : Finset (Fin 11))) ∨
      (u ∈ ({7, 8, 9, 10} : Finset (Fin 11)) ∧ v ∈ ({7, 8, 9, 10} : Finset (Fin 11))))) :
    cuspGraph.Adj u v := cuspGraph_adj.mpr h

/-- The connected Watt's mechanism `(cuspGraph, cuspConfig, cuspPins)` has no nontrivial classic
3rd-order flex (`¬ ∃ ξ, IsClassicOrderFlex cuspGraph cuspConfig cuspPins 3 ξ ∧ ξ 1 ≠ 0`), since
order-2 horizontal bar matching gives `α = ᾱ` and order-3 horizontal bar matching gives
`36 α³ = 0`. -/
theorem not_exists_isClassicOrderFlex_three_cusp :
    ¬ ∃ ξ, IsClassicOrderFlex cuspGraph cuspConfig cuspPins 3 ξ ∧ ξ 1 ≠ 0 := by
  rintro ⟨ξ, hflex, h1_ne⟩
  have hp (k : ℕ) (hk : k ∈ Finset.Icc 1 3) : ξ k 0 = 0 ∧ ξ k 1 = 0 ∧ ξ k 2 = 0 :=
    ⟨hflex.2.1 k hk 0 (by simp [cuspPins]), hflex.2.1 k hk 1 (by simp [cuspPins]),
     hflex.2.1 k hk 2 (by simp [cuspPins])⟩
  obtain ⟨hp10, hp11, hp12⟩ := hp 1 (by simp); obtain ⟨hp20, hp21, hp22⟩ := hp 2 (by simp)
  obtain ⟨hp30, hp31, hp32⟩ := hp 3 (by simp)
  have o1 (u v : Fin 11) (huv : cuspGraph.Adj u v) : (cuspConfig u 0 - cuspConfig v 0) *
      (ξ 1 u 0 - ξ 1 v 0) + (cuspConfig u 1 - cuspConfig v 1) * (ξ 1 u 1 - ξ 1 v 1) = 0 := by
    simpa [cusp_euclid2_inner] using (classicFlex_order_eqs hflex huv).1
  have o2 (u v : Fin 11) (huv : cuspGraph.Adj u v) : (cuspConfig u 0 - cuspConfig v 0) *
      (ξ 2 u 0 - ξ 2 v 0) + (cuspConfig u 1 - cuspConfig v 1) * (ξ 2 u 1 - ξ 2 v 1) +
      ((ξ 1 u 0 - ξ 1 v 0) ^ 2 + (ξ 1 u 1 - ξ 1 v 1) ^ 2) = 0 := by
    have hz := (classicFlex_order_eqs hflex huv).2.1
    simp only [cusp_euclid2_inner, PiLp.sub_apply] at hz; linarith only [hz]
  have o3 (u v : Fin 11) (huv : cuspGraph.Adj u v) : (cuspConfig u 0 - cuspConfig v 0) *
      (ξ 3 u 0 - ξ 3 v 0) + (cuspConfig u 1 - cuspConfig v 1) * (ξ 3 u 1 - ξ 3 v 1) +
      3 * ((ξ 1 u 0 - ξ 1 v 0) * (ξ 2 u 0 - ξ 2 v 0) +
        (ξ 1 u 1 - ξ 1 v 1) * (ξ 2 u 1 - ξ 2 v 1)) = 0 := by
    have hz := (classicFlex_order_eqs hflex huv).2.2
    simp only [cusp_euclid2_inner, PiLp.sub_apply] at hz; linarith only [hz]
  let f1 u v h := o1 u v (cuspAdj h); let f2 u v h := o2 u v (cuspAdj h)
  let f3 u v h := o3 u v (cuspAdj h)
  have e1_03 := f1 0 3 (by decide); have e1_14 := f1 1 4 (by decide)
  have e1_34 := f1 3 4 (by decide); have e1_35 := f1 3 5 (by decide)
  have e1_36 := f1 3 6 (by decide); have e1_46 := f1 4 6 (by decide)
  have e1_56 := f1 5 6 (by decide); have e1_27 := f1 2 7 (by decide)
  have e1_18 := f1 1 8 (by decide); have e1_78 := f1 7 8 (by decide)
  have e1_79 := f1 7 9 (by decide); have e1_710 := f1 7 10 (by decide)
  have e1_810 := f1 8 10 (by decide); have e1_910 := f1 9 10 (by decide)
  simp only [cuspConfig, hp10, hp11, PiLp.zero_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] at e1_03 e1_14 e1_34 e1_35 e1_36 e1_46 e1_56
  simp only [cuspConfig, hp11, hp12, PiLp.zero_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] at e1_27 e1_18 e1_78 e1_79 e1_710 e1_810 e1_910
  norm_num at e1_03 e1_14 e1_34 e1_35 e1_36 e1_46 e1_56
  norm_num at e1_27 e1_18 e1_78 e1_79 e1_710 e1_810 e1_910
  set α : ℝ := ξ 1 3 1; set αBar : ℝ := ξ 1 7 1
  have x1_31 : ξ 1 3 1 = α := rfl; have x1_71 : ξ 1 7 1 = αBar := rfl
  have x1_30 : ξ 1 3 0 = 0 := (by linarith only [e1_03])
  have x1_40 : ξ 1 4 0 = 0 := (by linarith only [e1_14])
  have x1_41 : ξ 1 4 1 = α := (by linarith only [e1_34, x1_30, x1_40])
  have x1_60 : ξ 1 6 0 = 0 := (by linarith only [e1_46, x1_40])
  have x1_61 : ξ 1 6 1 = α := (by linarith only [e1_36])
  have x1_50 : ξ 1 5 0 = 0 := (by linarith only [e1_35, e1_56, x1_30, x1_60, x1_61])
  have x1_51 : ξ 1 5 1 = α := (by linarith only [e1_35, x1_30, x1_50])
  have x1_70 : ξ 1 7 0 = 0 := (by linarith only [e1_27])
  have x1_80 : ξ 1 8 0 = 0 := (by linarith only [e1_18])
  have x1_81 : ξ 1 8 1 = αBar := (by linarith only [e1_78, x1_70, x1_80])
  have x1_100 : ξ 1 10 0 = 0 := (by linarith only [e1_810, x1_80])
  have x1_101 : ξ 1 10 1 = αBar := (by linarith only [e1_710])
  have x1_90 : ξ 1 9 0 = 0 := (by linarith only [e1_79, e1_910, x1_70, x1_100, x1_101])
  have x1_91 : ξ 1 9 1 = αBar := (by linarith only [e1_79, x1_70, x1_90])
  have e2_03 := f2 0 3 (by decide); have e2_14 := f2 1 4 (by decide)
  have e2_34 := f2 3 4 (by decide); have e2_35 := f2 3 5 (by decide)
  have e2_36 := f2 3 6 (by decide); have e2_46 := f2 4 6 (by decide)
  have e2_56 := f2 5 6 (by decide); have e2_27 := f2 2 7 (by decide)
  have e2_18 := f2 1 8 (by decide); have e2_78 := f2 7 8 (by decide)
  have e2_79 := f2 7 9 (by decide); have e2_710 := f2 7 10 (by decide)
  have e2_810 := f2 8 10 (by decide); have e2_910 := f2 9 10 (by decide)
  have e2_59 := f2 5 9 (by decide)
  simp only [cuspConfig, hp10, hp11, hp20, hp21, PiLp.zero_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, x1_30, x1_31, x1_40, x1_41, x1_50, x1_51, x1_60,
    x1_61] at e2_03 e2_14 e2_34 e2_35 e2_36 e2_46 e2_56
  simp only [cuspConfig, hp11, hp12, hp21, hp22, PiLp.zero_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, x1_70, x1_71, x1_80, x1_81, x1_90, x1_91, x1_100, x1_101, x1_50,
    x1_51] at e2_27 e2_18 e2_78 e2_79 e2_710 e2_810 e2_910 e2_59
  norm_num at e2_03 e2_14 e2_34 e2_35 e2_36 e2_46 e2_56
  norm_num at e2_27 e2_18 e2_78 e2_79 e2_710 e2_810 e2_910 e2_59
  have h2_03 : ξ 2 3 0 = -α ^ 2 := (by linarith only [e2_03])
  have h2_14 : ξ 2 4 0 = α ^ 2 := (by linarith only [e2_14])
  have h2_34 : ξ 2 3 1 - ξ 2 4 1 = 2 * α ^ 2 := (by linarith only [e2_34, h2_03, h2_14])
  have h2_27 : ξ 2 7 0 = αBar ^ 2 := (by linarith only [e2_27])
  have h2_18 : ξ 2 8 0 = -αBar ^ 2 := (by linarith only [e2_18])
  have h2_78 : ξ 2 7 1 - ξ 2 8 1 = 2 * αBar ^ 2 := (by linarith only [e2_78, h2_27, h2_18])
  have h2_5x : ξ 2 5 0 = 0 := (by linarith only [e2_35, e2_36, e2_46, e2_56, h2_03, h2_14])
  have h2_9x : ξ 2 9 0 = 0 := (by linarith only [e2_79, e2_710, e2_810, e2_910, h2_27, h2_18])
  have hαBar : αBar = α :=
    (sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith only [e2_59, h2_5x, h2_9x]))).symm
  have e3_03 := f3 0 3 (by decide); have e3_14 := f3 1 4 (by decide)
  have e3_35 := f3 3 5 (by decide); have e3_36 := f3 3 6 (by decide)
  have e3_46 := f3 4 6 (by decide); have e3_56 := f3 5 6 (by decide)
  have e3_27 := f3 2 7 (by decide); have e3_18 := f3 1 8 (by decide)
  have e3_79 := f3 7 9 (by decide); have e3_710 := f3 7 10 (by decide)
  have e3_810 := f3 8 10 (by decide); have e3_910 := f3 9 10 (by decide)
  have e3_59 := f3 5 9 (by decide)
  simp only [cuspConfig, hp10, hp11, hp20, hp21, hp30, hp31, PiLp.zero_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, x1_30, x1_31, x1_40, x1_41, x1_50, x1_51, x1_60,
    x1_61] at e3_03 e3_14 e3_35 e3_36 e3_46 e3_56
  simp only [cuspConfig, hp11, hp12, hp21, hp22, hp31, hp32, PiLp.zero_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, x1_70, x1_71, x1_80, x1_81, x1_90, x1_91, x1_100, x1_101, x1_50, x1_51,
    hαBar] at e3_27 e3_18 e3_79 e3_710 e3_810 e3_910 e3_59
  norm_num at e3_03 e3_14 e3_35 e3_36 e3_46 e3_56
  norm_num at e3_27 e3_18 e3_79 e3_710 e3_810 e3_910 e3_59
  have h2_34a : α * ξ 2 3 1 - α * ξ 2 4 1 = 2 * α ^ 3 := (by rw [← mul_sub, h2_34]; ring)
  have h2_78a : α * ξ 2 7 1 - α * ξ 2 8 1 = 2 * α ^ 3 := (by rw [← mul_sub, h2_78, hαBar]; ring)
  ring_nf at h2_34a h2_78a e3_03 e3_14 e3_27 e3_18 e3_59
  have h3_5x : ξ 3 5 0 = -3 * α ^ 3 :=
    (by linarith only [e3_35, e3_56, e3_36, e3_03, e3_46, e3_14, h2_34a])
  have h3_9x : ξ 3 9 0 = 3 * α ^ 3 :=
    (by linarith only [e3_79, e3_910, e3_710, e3_27, e3_810, e3_18, h2_78a])
  have hα0 : α = 0 := by
    by_contra h; exact pow_ne_zero 3 h (by linarith only [e3_59, h3_5x, h3_9x])
  apply h1_ne; ext u i; fin_cases u <;> fin_cases i <;>
    simp [hp10, hp11, hp12, x1_30, x1_31, x1_40, x1_41, x1_50, x1_51, x1_60, x1_61,
      x1_70, x1_71, x1_80, x1_81, x1_90, x1_91, x1_100, x1_101, hαBar, hα0]

end CuspMechanismFramework

section CuspHeadlineTheorems

private lemma cuspPath_of_branch {X : ℝ → Fin 11 → EuclideanSpace ℝ (Fin 2)}
    (h0_eq : ∀ k : Fin 11, X 0 k =
      (![!₂[0, 0], !₂[3, 1], !₂[6, 0], !₂[1, 0], !₂[2, 1], !₂[3 / 2, 1 / 2], !₂[1, 1],
        !₂[5, 0], !₂[4, 1], !₂[9 / 2, 1 / 2], !₂[5, 1]] : Fin 11 → EuclideanSpace ℝ (Fin 2)) k)
    (hcd : ContDiff ℝ ∞ X)
    (hP : ∀ v ∈ ({0, 1, 2} : Set (Fin 11)), ∀ t : ℝ, X t v = X 0 v)
    (hne : ∀ᶠ t in 𝓝[>] 0, X t ≠ X 0)
    (hbars : ∀ᶠ t in 𝓝[>] 0,
      ‖X t 0 - X t 3‖ ^ 2 = 1 ∧ ‖X t 1 - X t 4‖ ^ 2 = 1 ∧
      ‖X t 1 - X t 8‖ ^ 2 = 1 ∧ ‖X t 2 - X t 7‖ ^ 2 = 1 ∧
      ‖X t 5 - X t 9‖ ^ 2 = 9 ∧
      (∀ v ∈ ({3, 4, 5, 6} : Finset (Fin 11)), ∀ w ∈ ({3, 4, 5, 6} : Finset (Fin 11)),
        ‖X t v - X t w‖ ^ 2 = ‖X 0 v - X 0 w‖ ^ 2) ∧
      (∀ v ∈ ({7, 8, 9, 10} : Finset (Fin 11)), ∀ w ∈ ({7, 8, 9, 10} : Finset (Fin 11)),
        ‖X t v - X t w‖ ^ 2 = ‖X 0 v - X 0 w‖ ^ 2)) :
    IsAdmissiblePinnedPath cuspConfig cuspPins X ∧
      ∀ᶠ t in 𝓝[>] 0, ∀ ⦃u v : Fin 11⦄, cuspGraph.Adj u v →
        edgeSqElongation cuspConfig u v (X t) = 0 := by
  have hx0 : X 0 = cuspConfig := by
    ext k i; rw [h0_eq k]; fin_cases k <;> fin_cases i <;> simp [cuspConfig]
  refine ⟨⟨hcd, hx0, fun u hu t ↦ by
    have hu' : u ∈ ({0, 1, 2} : Set (Fin 11)) := by simpa [cuspPins] using hu
    rw [hP u hu' t, hx0], hx0 ▸ hne⟩, ?_⟩
  filter_upwards [hbars] with t ⟨hb03, hb14, hb18, hb27, hb59, hbL, hbR⟩ u v huv
  have hsymm {a b : Fin 11} (hab : s(u, v) = s(a, b))
      (hval : edgeSqElongation cuspConfig a b (X t) = 0) :
      edgeSqElongation cuspConfig u v (X t) = 0 := by
    rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hval
    · rwa [edgeSqElongation_comm]
  rcases (cuspGraph_adj.mp huv).2 with hlist | ⟨hu, hv⟩ | ⟨hu, hv⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with h | h | h | h | h
    · exact hsymm h <| by
        rw [edgeSqElongation_def, hb03]
        simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, cuspConfig]
    · exact hsymm h <| by
        rw [edgeSqElongation_def, hb14]
        simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, cuspConfig]; norm_num
    · exact hsymm h <| by
        rw [edgeSqElongation_def, hb18]
        simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, cuspConfig]; norm_num
    · exact hsymm h <| by
        rw [edgeSqElongation_def, hb27]
        simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, cuspConfig]; norm_num
    · exact hsymm h <| by
        rw [edgeSqElongation_def, hb59]
        simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, cuspConfig]; norm_num
  · rw [edgeSqElongation_def, hbL u hu v hv, hx0, sub_self]
  · rw [edgeSqElongation_def, hbR u hu v hv, hx0, sub_self]

/-- The connected Watt's mechanism `(cuspGraph, cuspConfig, cuspPins)` is finitely flexible
(witnessed by `cuspPathMode1`). -/
theorem isPinnedFinitelyFlexible_cuspGraph :
    IsPinnedFinitelyFlexible cuspGraph cuspConfig cuspPins := by
  obtain ⟨hcd, h0, hP, hne, _, hbars, _⟩ := cuspPathMode1_spec
  exact ⟨cuspPathMode1, cuspPath_of_branch h0 hcd hP hne hbars⟩

/-- The connected Watt's mechanism `(cuspGraph, cuspConfig, cuspPins)` is 3rd-order
infinitesimally flexible under Definition 2 (`IsPinnedOrderFlexible`), despite having no
nontrivial classic 3rd-order flex (`not_exists_isClassicOrderFlex_three_cusp`). -/
theorem isPinnedOrderFlexible_three_cuspGraph :
    IsPinnedOrderFlexible cuspGraph cuspConfig cuspPins 3 :=
  isPinnedOrderFlexible_of_isPinnedFinitelyFlexible isPinnedFinitelyFlexible_cuspGraph 3

/-- Both bifurcated exact finite modes (`cuspPathMode1` with `b̄ > b` and `cuspPathMode2` with
`b̄ < b`) witness 3rd-order flexibility of `(cuspGraph, cuspConfig, cuspPins)` with
`HasFiniteOrderAt _ 2` and opposite third-derivative coupler tilts. -/
theorem exists_bifurcated_modes_cuspGraph :
    ∃ X₁ X₂ : ℝ → Fin 11 → EuclideanSpace ℝ (Fin 2),
      IsAdmissiblePinnedPath cuspConfig cuspPins X₁ ∧
      IsAdmissiblePinnedPath cuspConfig cuspPins X₂ ∧
      HasFiniteOrderAt X₁ 2 ∧ HasFiniteOrderAt X₂ 2 ∧
      (∀ᶠ t in 𝓝[>] 0, ∀ ⦃u v : Fin 11⦄, cuspGraph.Adj u v →
        edgeSqElongation cuspConfig u v (X₁ t) = 0) ∧
      (∀ᶠ t in 𝓝[>] 0, ∀ ⦃u v : Fin 11⦄, cuspGraph.Adj u v →
        edgeSqElongation cuspConfig u v (X₂ t) = 0) ∧
      (∀ ⦃u v : Fin 11⦄, cuspGraph.Adj u v →
        (fun t ↦ edgeSqElongation cuspConfig u v (X₁ t)) =o[𝓝[>] 0]
          fun t ↦ (arcLength X₁ t) ^ 3) ∧
      (∀ ⦃u v : Fin 11⦄, cuspGraph.Adj u v →
        (fun t ↦ edgeSqElongation cuspConfig u v (X₂ t)) =o[𝓝[>] 0]
          fun t ↦ (arcLength X₂ t) ^ 3) ∧
      iteratedDeriv 2 X₁ 0 5 1 = -2 ∧ iteratedDeriv 2 X₂ 0 5 1 = -2 ∧
      iteratedDeriv 3 X₁ 0 5 1 < iteratedDeriv 3 X₁ 0 9 1 ∧
      iteratedDeriv 3 X₂ 0 9 1 < iteratedDeriv 3 X₂ 0 5 1 := by
  obtain ⟨hcd1, h01, hP1, hne1, ho1, hbars1, h21, h31⟩ := cuspPathMode1_spec
  obtain ⟨hcd2, h02, hP2, hne2, ho2, hbars2, h22, h32⟩ := cuspPathMode2_spec
  obtain ⟨ha1, hb1⟩ := cuspPath_of_branch h01 hcd1 hP1 hne1 hbars1
  obtain ⟨ha2, hb2⟩ := cuspPath_of_branch h02 hcd2 hP2 hne2 hbars2
  have hsqrt : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  exact ⟨cuspPathMode1, cuspPathMode2, ha1, ha2, ho1, ho2, hb1, hb2,
    fun u v huv ↦ (Asymptotics.isLittleO_zero _ _).congr' (hb1.mono fun t ht ↦ (ht huv).symm)
      EventuallyEq.rfl,
    fun u v huv ↦ (Asymptotics.isLittleO_zero _ _).congr' (hb2.mono fun t ht ↦ (ht huv).symm)
      EventuallyEq.rfl,
    h21, h22, by linarith, by linarith⟩

/-- The connected Watt's mechanism `(cuspGraph, cuspConfig)` is not locally rigid in `ℝ²`. -/
theorem not_isLocallyRigid_cuspGraph :
    ¬ EuclideanGeometry.IsLocallyRigid cuspGraph cuspConfig :=
  not_isLocallyRigid_of_isPinnedFinitelyFlexible isPinnedFrame_cuspConfig
    isPinnedFinitelyFlexible_cuspGraph

end CuspHeadlineTheorems

end Papers.arxiv_2410_15541
