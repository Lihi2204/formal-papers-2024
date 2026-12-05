module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rayan Harfouche, Giovanni Piccioli, and Lenka Zdeborová, "Integer Traffic Assignment Problem:
Algorithms and Insights on Random Graphs", arXiv:2405.10763 (v1), https://arxiv.org/abs/2405.10763,
DOI 10.1103/PhysRevE.111.014316 (Physical Review E 111.1, 2025: 014316). Original paper copyright
(c) 2024 the authors, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2405_10763.Defs
public import Papers.arxiv_2405_10763.Ritap
public import Papers.arxiv_2405_10763.WardropKkt

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Integer-Path Fraction Bounds, TAP Energy Bounds, and Demand Scaling

Formalization of the maximum fractional flow lemma, integer-path fraction `F_int` bounds, TAP
energy lower bound, TAP–ITAP energy ratio convergence, and demand-scaling invariance from Section 3
and Appendices H.2–H.4 of Harfouche, Piccioli, and Zdeborová (`arXiv:2405.10763v1`).

## Main declarations

- **Max fractional flow & `F_int` bounds (`\label{lemma:max_noninteger_flow}`,
  `\eqref{eq:bound_Fint_degen}`)**:
  `Papers.arxiv_2405_10763.max_noninteger_flow_le`,
  `Papers.arxiv_2405_10763.exists_max_noninteger_flow_eq`,
  `Papers.arxiv_2405_10763.fracIntPaths`, `Papers.arxiv_2405_10763.fracIntPaths_nonneg`,
  `Papers.arxiv_2405_10763.fracIntPaths_le_one`,
  `Papers.arxiv_2405_10763.fracIntPaths_ge_sum_max`,
  `Papers.arxiv_2405_10763.fracIntPaths_ge_one_sub_degen`.
- **TAP lower bound & energy ratio bound**:
  `Papers.arxiv_2405_10763.lower_bound_H_TAP`,
  `Papers.arxiv_2405_10763.bound_H_ITAP_TAP_Fint`,
  `Papers.arxiv_2405_10763.tendsto_energy_ratio_bound_one`.
- **Demand-scaling invariance**:
  `Papers.arxiv_2405_10763.scaleTapPathFlow`,
  `Papers.arxiv_2405_10763.isTapGlobalMin_scale_rpow`,
  `Papers.arxiv_2405_10763.supportPaths_scale_rpow`,
  `Papers.arxiv_2405_10763.avgTapDegeneracy_scale_rpow`.

## Source correspondence

From `main.tex` (`arXiv:2405.10763v1`, Section 3 & Appendices
H.2–H.4):
- `\label{lemma:max_noninteger_flow}`,
  `\eqref{eq:bound_Fint_degen}` (Section 3.2 & Appendix H.2): `max_noninteger_flow_le`,
  `exists_max_noninteger_flow_eq`, `fracIntPaths`, `fracIntPaths_ge_sum_max`,
  `fracIntPaths_ge_one_sub_degen`
- `\label{lemma:lower_bound_H_TAP}`, `\label{prop:bound_H_ITAP_TAP_Fint}` (Appendix H.3):
  `lower_bound_H_TAP`, `bound_H_ITAP_TAP_Fint`, `tendsto_energy_ratio_bound_one`
- `\label{lemma:double_D}` (Section 3.2 & Appendix H.4): `scaleTapPathFlow`,
  `isTapGlobalMin_scale_rpow`, `supportPaths_scale_rpow`, `avgTapDegeneracy_scale_rpow`

## Formalization notes

- In Appendix H.2, the real-valued lower bound with
  `max(0, D_{xy} - (|\mathcal{S}_{xy}| - 1))` assumes `|\mathcal{S}_{xy}| \ge 1` for all
  `(x, y)` (which holds whenever `G.Path x y` is nonempty for all `x, y`); on disconnected graphs
  with `D_{xy} = 0` and empty `G.Path x y`, `0 - (0 - 1) = 1 > 0`. In
  `\label{lemma:max_noninteger_flow}`, the attaining profile `h_a = (S - 1) / S` applies when
  `D = S - 1`; for general `D`, `h_a = min(D, S - 1) / S + \mathbb{I}[a = 0](D - min(D, S - 1))`
  achieves `min(D, S - 1)`.
- In `\label{lemma:lower_bound_H_TAP}` and `\label{prop:bound_H_ITAP_TAP_Fint}`, the inequality
  `\sum_{e \in E} I_e \ge M` relies on diagonal demands vanishing (`D_{xx} = 0`), since trivial
  zero-length paths exist from `x` to `x`.
- In `\label{prop:bound_H_ITAP_TAP_Fint}`, the bound applies to any ITAP path flow `hItap`
  dominating the integer floors `Nat.floor (hTap.flow x y q) ≤ hItap.flow x y q` (including
  `ritapProject hTap` and `ritapGreedyProject hTap`).
- In `\label{lemma:double_D}`, homogeneity of `x ↦ x ^ \gamma` holds for all `\gamma \ge 1`
  (including `\gamma = 1`), not only `\gamma > 1`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Papers.arxiv_2405_10763

/-! ### Section 4: Maximum fractional flow lemma and `F_int` bounds -/

/-- Upper bound on total fractional flow: for any nonnegative vector `h : Fin S → ℝ` (`0 < S`)
with `∑ a, h a = D`, the total fractional part `∑ a, (h a - ⌊h a⌋₊)` is at most
`min D (S - 1)`. -/
theorem Papers.arxiv_2405_10763.max_noninteger_flow_le
    {S D : ℕ} (hS : 0 < S) (h : Fin S → ℝ)
    (hnonneg : ∀ a : Fin S, 0 ≤ h a) (hsum : ∑ a : Fin S, h a = (D : ℝ)) :
    ∑ a : Fin S, (h a - (Nat.floor (h a) : ℝ)) ≤ ((min D (S - 1) : ℕ) : ℝ) := by
  have hfloor_le : ∀ a : Fin S, (Nat.floor (h a) : ℝ) ≤ h a := fun a ↦
    Nat.floor_le (hnonneg a)
  have hlt_one : ∀ a : Fin S, h a - (Nat.floor (h a) : ℝ) < 1 := fun a ↦
    sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one (h a))
  have hsum_floor_le : ∑ a : Fin S, Nat.floor (h a) ≤ D := by
    rw [← @Nat.cast_le ℝ, Nat.cast_sum, ← hsum]
    exact Finset.sum_le_sum fun a _ ↦ hfloor_le a
  let rem : ℕ := D - ∑ a : Fin S, Nat.floor (h a)
  have hrem_eq : (rem : ℝ) = ∑ a : Fin S, (h a - (Nat.floor (h a) : ℝ)) := by
    rw [Nat.cast_sub hsum_floor_le, Nat.cast_sum, ← hsum, Finset.sum_sub_distrib]
  have hne : (Finset.univ : Finset (Fin S)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hS⟩⟩
  have hlt_S : (rem : ℝ) < (S : ℝ) := by
    rw [hrem_eq]
    calc
      ∑ a : Fin S, (h a - (Nat.floor (h a) : ℝ))
        < ∑ _a : Fin S, (1 : ℝ) := Finset.sum_lt_sum_of_nonempty hne fun a _ ↦ hlt_one a
      _ = (S : ℝ) := by simp
  have hrem_lt : rem < S := Nat.cast_lt.mp hlt_S
  have hrem_le_S1 : rem ≤ S - 1 := Nat.le_sub_one_of_lt hrem_lt
  have hrem_le_D : rem ≤ D := Nat.sub_le D _
  rw [← hrem_eq]
  exact Nat.cast_le.mpr (le_min hrem_le_D hrem_le_S1)

/-- Tightness of the maximum fractional flow bound: for any `0 < S` and `D : ℕ`, there exists
a nonnegative vector `h : Fin S → ℝ` with `∑ a, h a = D` whose total fractional part equals
`min D (S - 1)`. -/
theorem Papers.arxiv_2405_10763.exists_max_noninteger_flow_eq
    {S D : ℕ} (hS : 0 < S) :
    ∃ h : Fin S → ℝ,
      (∀ a : Fin S, 0 ≤ h a) ∧
      (∑ a : Fin S, h a = (D : ℝ)) ∧
      ∑ a : Fin S, (h a - (Nat.floor (h a) : ℝ)) = ((min D (S - 1) : ℕ) : ℝ) := by
  classical
  let k : ℕ := min D (S - 1)
  let a₀ : Fin S := ⟨0, hS⟩
  let h : Fin S → ℝ := fun a ↦
    (k : ℝ) / (S : ℝ) + if a = a₀ then ((D - k : ℕ) : ℝ) else 0
  have hk_le_D : k ≤ D := min_le_left D (S - 1)
  have hk_lt_S : k < S := lt_of_le_of_lt (min_le_right D (S - 1)) (Nat.sub_lt hS Nat.one_pos)
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hk_div_nonneg : 0 ≤ (k : ℝ) / (S : ℝ) := div_nonneg (Nat.cast_nonneg k) hS_pos.le
  have hk_div_lt_one : (k : ℝ) / (S : ℝ) < 1 :=
    (div_lt_one hS_pos).mpr (Nat.cast_lt.mpr hk_lt_S)
  refine ⟨h, ?_, ?_, ?_⟩
  · intro a
    dsimp only [h]
    split_ifs
    · exact add_nonneg hk_div_nonneg (Nat.cast_nonneg _)
    · simpa using hk_div_nonneg
  · dsimp only [h]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_div_cancel₀ _ hS_pos.ne']
    simp [a₀, Nat.cast_sub hk_le_D]
  · have hterm : ∀ a : Fin S, h a - (Nat.floor (h a) : ℝ) = (k : ℝ) / (S : ℝ) := by
      intro a
      dsimp only [h]
      by_cases ha : a = a₀
      · subst ha
        simp only [↓reduceIte]
        have hfl : Nat.floor ((k : ℝ) / (S : ℝ) + ((D - k : ℕ) : ℝ)) = D - k :=
          Nat.floor_eq_iff (add_nonneg hk_div_nonneg (Nat.cast_nonneg _)) |>.mpr
            ⟨by linarith, by linarith⟩
        rw [hfl]
        ring
      · simp only [ha, ↓reduceIte, add_zero]
        have hfl : Nat.floor ((k : ℝ) / (S : ℝ)) = 0 :=
          Nat.floor_eq_zero.mpr hk_div_lt_one
        rw [hfl, Nat.cast_zero, sub_zero]
    rw [Finset.sum_congr rfl fun a _ ↦ hterm a, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hS_pos.ne']

/-- Fraction of integer-routed paths `F_int := (1 / M) ∑_{x, y} ∑_p ⌊h_{xy}(p)⌋₊` of a
continuous TAP path flow `h`. -/
noncomputable def Papers.arxiv_2405_10763.fracIntPaths
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (D : V → V → ℕ) (h : TapPathFlow G (fun x y ↦ (D x y : ℝ))) : ℝ :=
  (∑ x : V, ∑ y : V, ∑ p : G.Path x y, (natFloorFlow h x y p : ℝ)) /
    ((∑ x : V, ∑ y : V, D x y : ℕ) : ℝ)

theorem Papers.arxiv_2405_10763.fracIntPaths_def
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (D : V → V → ℕ) (h : TapPathFlow G (fun x y ↦ (D x y : ℝ))) :
    fracIntPaths D h =
      (∑ x : V, ∑ y : V, ∑ p : G.Path x y, (natFloorFlow h x y p : ℝ)) /
        ((∑ x : V, ∑ y : V, D x y : ℕ) : ℝ) := rfl

/-- `fracIntPaths D h` is unconditionally nonnegative. -/
theorem Papers.arxiv_2405_10763.fracIntPaths_nonneg
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (D : V → V → ℕ) (h : TapPathFlow G (fun x y ↦ (D x y : ℝ))) :
    0 ≤ fracIntPaths D h := by
  rw [fracIntPaths_def]
  exact div_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    (Nat.cast_nonneg _)

/-- `fracIntPaths D h` is unconditionally at most `1`. -/
theorem Papers.arxiv_2405_10763.fracIntPaths_le_one
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (D : V → V → ℕ) (h : TapPathFlow G (fun x y ↦ (D x y : ℝ))) :
    fracIntPaths D h ≤ 1 := by
  rw [fracIntPaths_def]
  rcases Nat.eq_zero_or_pos (∑ x : V, ∑ y : V, D x y) with hM0 | hMpos
  · rw [hM0, Nat.cast_zero, div_zero]
    exact zero_le_one
  · rw [div_le_one (Nat.cast_pos.mpr hMpos)]
    push_cast
    refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr (sum_natFloorFlow_le_demand h x y)

theorem Papers.arxiv_2405_10763.one_sub_fracIntPaths_eq_sum_fracFlow
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (D : V → V → ℕ) (h : TapPathFlow G (fun x y ↦ (D x y : ℝ)))
    (hM : 0 < ∑ x : V, ∑ y : V, D x y) :
    1 - fracIntPaths D h =
      (∑ x : V, ∑ y : V, ∑ p : G.Path x y, fracFlow h x y p) /
        ((∑ x : V, ∑ y : V, D x y : ℕ) : ℝ) := by
  have hM_ne : ((∑ x : V, ∑ y : V, D x y : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hM.ne'
  rw [fracIntPaths_def, one_sub_div hM_ne]
  congr 1
  push_cast
  simp_rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← remUnits_cast_eq_sum_fracFlow h x y, ← sum_natFloorFlow_add_remUnits h x y]
  push_cast
  ring

private lemma Papers.arxiv_2405_10763.pair_natFloor_ge_of_subset
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {D : V → V → ℕ} (h : TapPathFlow G (fun x y ↦ (D x y : ℝ))) {x y : V}
    {S : Finset (G.Path x y)} (hS : S.Nonempty)
    (hsupp : ∀ p : G.Path x y, 0 < h.flow x y p → p ∈ S) :
    (D x y : ℝ) - ((S.card : ℝ) - 1) ≤
      ∑ p : G.Path x y, (natFloorFlow h x y p : ℝ) := by
  let e : Fin S.card ≃ S := S.equivFin.symm
  let g : Fin S.card → ℝ := fun i ↦ h.flow x y (e i).1
  have hg_nonneg : ∀ i : Fin S.card, 0 ≤ g i := fun i ↦ h.nonneg x y (e i).1
  have hout_zero : ∀ p : G.Path x y, p ∉ S → h.flow x y p = 0 := fun p hp ↦
    le_antisymm (not_lt.mp (fun hpos ↦ hp (hsupp p hpos))) (h.nonneg x y p)
  have hsum_S : ∑ p ∈ S, h.flow x y p = (D x y : ℝ) := by
    rw [← h.demand_eq x y]
    exact Finset.sum_subset (Finset.subset_univ S) fun p _ hp ↦ hout_zero p hp
  have hg_sum : ∑ i : Fin S.card, g i = (D x y : ℝ) := by
    rw [← hsum_S, ← Finset.sum_coe_sort S (fun p ↦ h.flow x y p)]
    exact Fintype.sum_equiv e g (fun p : S ↦ h.flow x y p.1) (fun _ ↦ rfl)
  have hmax := max_noninteger_flow_le hS.card_pos g hg_nonneg hg_sum
  have hfrac_S : ∑ p ∈ S, (h.flow x y p - (natFloorFlow h x y p : ℝ)) =
      ∑ i : Fin S.card, (g i - (Nat.floor (g i) : ℝ)) := by
    rw [← Finset.sum_coe_sort S (fun p ↦ h.flow x y p - (natFloorFlow h x y p : ℝ))]
    refine (Fintype.sum_equiv e (fun i ↦ g i - (Nat.floor (g i) : ℝ))
      (fun p : S ↦ h.flow x y p.1 - (natFloorFlow h x y p.1 : ℝ)) fun i ↦ ?_).symm
    rw [natFloorFlow_def]
  have hfrac_univ : ∑ p : G.Path x y, (h.flow x y p - (natFloorFlow h x y p : ℝ)) =
      ∑ p ∈ S, (h.flow x y p - (natFloorFlow h x y p : ℝ)) := by
    refine (Finset.sum_subset (Finset.subset_univ S) fun p _ hp ↦ ?_).symm
    have hp0 := hout_zero p hp
    rw [natFloorFlow_def, hp0, Nat.floor_zero, Nat.cast_zero, sub_zero]
  have hle_S1 : ((min (D x y) (S.card - 1) : ℕ) : ℝ) ≤ (S.card : ℝ) - 1 := by
    have h1 : ((min (D x y) (S.card - 1) : ℕ) : ℝ) ≤ ((S.card - 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (min_le_right (D x y) (S.card - 1))
    rwa [Nat.cast_sub hS.card_pos, Nat.cast_one] at h1
  have hfrac_bound : ∑ p : G.Path x y, (h.flow x y p - (natFloorFlow h x y p : ℝ)) ≤
      (S.card : ℝ) - 1 :=
    hfrac_univ ▸ hfrac_S ▸ hmax.trans hle_S1
  rw [Finset.sum_sub_distrib, h.demand_eq] at hfrac_bound
  linarith

/-- General support-subset integer-path fraction lower bound on graphs where every vertex pair
admits at least one simple path. -/
theorem Papers.arxiv_2405_10763.fracIntPaths_ge_sum_max_of_subset
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (φ' : ℝ → ℝ) (I : Sym2 V → ℝ) {D : V → V → ℕ}
    (h : TapPathFlow G (fun x y ↦ (D x y : ℝ)))
    (hsupp : ∀ x y : V, ∀ p : G.Path x y, 0 < h.flow x y p → p ∈ supportPaths G φ' I x y)
    (hconn : ∀ x y : V, Nonempty (G.Path x y)) :
    (1 / ((∑ x : V, ∑ y : V, D x y : ℕ) : ℝ)) *
        ∑ x : V, ∑ y : V,
          max (0 : ℝ) ((D x y : ℝ) - (((supportPaths G φ' I x y).card : ℝ) - 1)) ≤
      fracIntPaths D h := by
  rw [fracIntPaths_def, one_div_mul_eq_div]
  rcases Nat.eq_zero_or_pos (∑ x : V, ∑ y : V, D x y) with hM0 | hMpos
  · simp [hM0]
  · refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ max_le ?_ ?_
    · exact Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    · exact pair_natFloor_ge_of_subset h (supportPaths_nonempty G φ' I (hconn x y)) (hsupp x y)

/-- At any TAP local minimum `h` on a graph `G` where every pair of vertices is connected by a
path, `F_int ≥ (1 / M) ∑_{x, y} max 0 (D x y - (|S_{xy}| - 1))`. -/
theorem Papers.arxiv_2405_10763.fracIntPaths_ge_sum_max
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {φ φ' : ℝ → ℝ} {D : V → V → ℕ}
    (h : TapPathFlow G (fun x y ↦ (D x y : ℝ)))
    (hloc : IsTapLocalMin G φ (fun x y ↦ (D x y : ℝ)) h.edgeFlow)
    (hderiv : ∀ e ∈ G.edgeFinset,
      HasDerivWithinAt φ (φ' (h.edgeFlow e)) (Set.Ici 0) (h.edgeFlow e))
    (hconn : ∀ x y : V, Nonempty (G.Path x y)) :
    (1 / ((∑ x : V, ∑ y : V, D x y : ℕ) : ℝ)) *
        ∑ x : V, ∑ y : V,
          max (0 : ℝ) ((D x y : ℝ) - (((supportPaths G φ' h.edgeFlow x y).card : ℝ) - 1)) ≤
      fracIntPaths D h :=
  fracIntPaths_ge_sum_max_of_subset φ' h.edgeFlow h
    (fun _ _ _ hp ↦ mem_supportPaths_of_isTapLocalMin hloc hderiv hp) hconn

/-- Whenever diagonal demands vanish (`D x x = 0`) and total demand is positive (`0 < M`), the
vertex set must have cardinality at least `2`. -/
theorem Papers.arxiv_2405_10763.two_le_card_of_diag_zero_of_sum_pos
    {V : Type*} [Fintype V] {D : V → V → ℕ}
    (hdiag : ∀ x : V, D x x = 0)
    (hM : 0 < ∑ x : V, ∑ y : V, D x y) :
    2 ≤ Fintype.card V := by
  by_contra hlt
  have hle1 : Fintype.card V ≤ 1 := Nat.lt_succ_iff.mp (not_le.mp hlt)
  have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hle1
  have hzero : ∑ x : V, ∑ y : V, D x y = 0 :=
    Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ by
      rw [Subsingleton.elim y x, hdiag x]
  exact hM.ne' hzero

/-- General support-subset degeneracy lower bound: without requiring global graph connectivity,
whenever `D x x = 0` and `0 < M`, `F_int ≥ 1 - (K - 1) / etaParam M N`. -/
theorem Papers.arxiv_2405_10763.fracIntPaths_ge_one_sub_degen_of_subset
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (φ' : ℝ → ℝ) (I : Sym2 V → ℝ) {D : V → V → ℕ}
    (h : TapPathFlow G (fun x y ↦ (D x y : ℝ)))
    (hsupp : ∀ x y : V, ∀ p : G.Path x y, 0 < h.flow x y p → p ∈ supportPaths G φ' I x y)
    (hdiag : ∀ x : V, D x x = 0)
    (hM : 0 < ∑ x : V, ∑ y : V, D x y) :
    1 - (avgTapDegeneracy G φ' I (fun x y ↦ (D x y : ℝ)) - 1) /
      etaParam (∑ x : V, ∑ y : V, D x y) (Fintype.card V) ≤ fracIntPaths D h := by
  classical
  let Dreal : V → V → ℝ := fun x y ↦ (D x y : ℝ)
  let M : ℕ := ∑ x : V, ∑ y : V, D x y
  have hconn_pos : ∀ x y : V, 0 < Dreal x y → Nonempty (G.Path x y) := by
    intro x y hxy
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have hsum0 := h.demand_eq x y
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum0
    linarith
  have hQ_pos : 0 < activeDemandCount Dreal := by
    by_contra hQ0
    have hQ_eq : activeDemandCount Dreal = 0 := Nat.eq_zero_of_not_pos hQ0
    have hcast0 : (activeDemandCount Dreal : ℝ) = 0 := by rw [hQ_eq, Nat.cast_zero]
    rw [activeDemandCount_cast_eq_sum] at hcast0
    have hzero : ∀ x ∈ (Finset.univ : Finset V), ∀ y ∈ (Finset.univ : Finset V),
        (if 0 < Dreal x y then (1 : ℝ) else 0) = 0 :=
      fun x hx y hy ↦ (Finset.sum_eq_zero_iff_of_nonneg (fun y _ ↦ by split_ifs <;> norm_num)).mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun x _ ↦ Finset.sum_nonneg fun y _ ↦ by
          split_ifs <;> norm_num)).mp hcast0 x hx) y hy
    have hM0 : (M : ℝ) = 0 := by
      dsimp only [M]
      push_cast
      refine Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun y hy ↦ ?_
      have hxy := hzero x hx y hy
      split_ifs at hxy with hpos
      · norm_num at hxy
      · exact le_antisymm (not_lt.mp hpos) (Nat.cast_nonneg _)
    exact hM.ne' (Nat.cast_eq_zero.mp hM0)
  have hK_ge_one : 1 ≤ avgTapDegeneracy G φ' I Dreal :=
    one_le_avgTapDegeneracy_of_conn G φ' I hQ_pos hconn_pos
  have hQ_le_off : (activeDemandCount Dreal : ℝ) ≤
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
    rw [activeDemandCount_cast_eq_sum]
    have hoff_eq : (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) =
        ∑ x : V, ∑ y : V, if x ≠ y then (1 : ℝ) else 0 := by
      have h1 : (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) =
          (((Finset.univ : Finset V).offDiag.card : ℕ) : ℝ) := by
        rw [Finset.offDiag_card, Finset.card_univ,
          Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
        ring
      have hoff : (Finset.univ : Finset V).offDiag =
          (Finset.univ ×ˢ Finset.univ).filter (fun z : V × V ↦ z.1 ≠ z.2) := by
        ext z
        simp [Finset.mem_offDiag]
      rw [h1, hoff, Finset.card_filter, Finset.sum_product]
      push_cast
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      split_ifs <;> simp
    rw [hoff_eq]
    refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
    by_cases hxy : x = y
    · subst hxy
      simp [Dreal, hdiag x]
    · simp only [hxy, ne_eq, not_false_eq_true, ↓reduceIte]
      split_ifs <;> norm_num
  have hsum_floor :
      (M : ℝ) - (activeDemandCount Dreal : ℝ) * (avgTapDegeneracy G φ' I Dreal - 1) ≤
        ∑ x : V, ∑ y : V, ∑ p : G.Path x y, (natFloorFlow h x y p : ℝ) := by
    have hQ_ne : (activeDemandCount Dreal : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQ_pos.ne'
    have hQK : (activeDemandCount Dreal : ℝ) * (avgTapDegeneracy G φ' I Dreal - 1) =
        ∑ x : V, ∑ y : V,
          if 0 < Dreal x y then (((supportPaths G φ' I x y).card : ℝ) - 1) else 0 := by
      rw [avgTapDegeneracy_def, mul_sub, mul_div_cancel₀ _ hQ_ne, mul_one,
        activeDemandCount_cast_eq_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      split_ifs <;> ring
    have hM_eq : (M : ℝ) = ∑ x : V, ∑ y : V, if 0 < Dreal x y then Dreal x y else 0 := by
      dsimp only [M, Dreal]
      push_cast
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      split_ifs with hpos
      · rfl
      · exact le_antisymm (not_lt.mp hpos) (Nat.cast_nonneg _)
    rw [hM_eq, hQK, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    by_cases hpos : 0 < Dreal x y
    · simp only [hpos, ↓reduceIte]
      exact pair_natFloor_ge_of_subset h (supportPaths_nonempty G φ' I (hconn_pos x y hpos))
        (hsupp x y)
    · simp only [hpos, ↓reduceIte, sub_zero]
      exact Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hnum_le :
      (activeDemandCount Dreal : ℝ) * (avgTapDegeneracy G φ' I Dreal - 1) ≤
        ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) *
          (avgTapDegeneracy G φ' I Dreal - 1) :=
    mul_le_mul_of_nonneg_right hQ_le_off (sub_nonneg.mpr hK_ge_one)
  have hdiv_le :
      ((activeDemandCount Dreal : ℝ) * (avgTapDegeneracy G φ' I Dreal - 1)) / (M : ℝ) ≤
        (avgTapDegeneracy G φ' I Dreal - 1) / etaParam M (Fintype.card V) := by
    have heq :
        (avgTapDegeneracy G φ' I Dreal - 1) / etaParam M (Fintype.card V) =
          (((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) *
            (avgTapDegeneracy G φ' I Dreal - 1)) / (M : ℝ) := by
      rw [etaParam_def, div_div_eq_mul_div, mul_comm (avgTapDegeneracy G φ' I Dreal - 1) _]
    rw [heq]
    exact div_le_div_of_nonneg_right hnum_le hM_pos.le
  rw [fracIntPaths_def]
  have h1 : 1 - ((activeDemandCount Dreal : ℝ) * (avgTapDegeneracy G φ' I Dreal - 1)) / (M : ℝ) ≤
      (∑ x : V, ∑ y : V, ∑ p : G.Path x y, (natFloorFlow h x y p : ℝ)) / (M : ℝ) := by
    rw [one_sub_div hM_pos.ne']
    exact div_le_div_of_nonneg_right hsum_floor hM_pos.le
  dsimp only [M, Dreal] at h1 hdiv_le
  linarith

/-- At any TAP local minimum `h` when `D x x = 0` and `0 < M`,
`F_int ≥ 1 - (K - 1) / etaParam M N`. -/
theorem Papers.arxiv_2405_10763.fracIntPaths_ge_one_sub_degen
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {φ φ' : ℝ → ℝ} {D : V → V → ℕ}
    (h : TapPathFlow G (fun x y ↦ (D x y : ℝ)))
    (hloc : IsTapLocalMin G φ (fun x y ↦ (D x y : ℝ)) h.edgeFlow)
    (hderiv : ∀ e ∈ G.edgeFinset,
      HasDerivWithinAt φ (φ' (h.edgeFlow e)) (Set.Ici 0) (h.edgeFlow e))
    (hdiag : ∀ x : V, D x x = 0)
    (hM : 0 < ∑ x : V, ∑ y : V, D x y) :
    1 - (avgTapDegeneracy G φ' h.edgeFlow (fun x y ↦ (D x y : ℝ)) - 1) /
      etaParam (∑ x : V, ∑ y : V, D x y) (Fintype.card V) ≤ fracIntPaths D h :=
  fracIntPaths_ge_one_sub_degen_of_subset φ' h.edgeFlow h
    (fun _ _ _ hp ↦ mem_supportPaths_of_isTapLocalMin hloc hderiv hp) hdiag hM

/-! ### Section 5: TAP energy lower bound and TAP–ITAP energy ratio convergence -/

private lemma Papers.arxiv_2405_10763.sum_demand_le_sum_edgeFlow
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {D : V → V → ℝ} (h : TapPathFlow G D) (hdiag : ∀ x : V, D x x = 0) :
    ∑ x : V, ∑ y : V, D x y ≤ ∑ e ∈ G.edgeFinset, h.edgeFlow e := by
  rw [h.sum_edgeFlow_eq]
  refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
  by_cases hxy : x = y
  · subst hxy
    rw [hdiag x]
    exact Finset.sum_nonneg fun p _ ↦
      mul_nonneg (Nat.cast_nonneg _) (h.nonneg x x p)
  · rw [← h.demand_eq x y]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    have hlen : 1 ≤ (p : G.Walk x y).length := by
      cases hw : (p : G.Walk x y) with
      | nil => exact False.elim (hxy rfl)
      | cons _ w' => simp
    have hlen_real : (1 : ℝ) ≤ ((p : G.Walk x y).length : ℝ) := Nat.one_le_cast.mpr hlen
    calc
      h.flow x y p = 1 * h.flow x y p := (one_mul _).symm
      _ ≤ ((p : G.Walk x y).length : ℝ) * h.flow x y p :=
          mul_le_mul_of_nonneg_right hlen_real (h.nonneg x y p)

/-- For any convex and monotone edge cost `φ` on `[0, ∞)` and any TAP-feasible edge flow `I` with
`D x x = 0`, `|E| * φ (M / |E|) ≤ energy G φ I`. -/
theorem Papers.arxiv_2405_10763.lower_bound_H_TAP
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {φ : ℝ → ℝ} {D : V → V → ℝ} {I : Sym2 V → ℝ}
    (hE : 0 < G.edgeFinset.card) (hdiag : ∀ x : V, D x x = 0)
    (hφ_conv : ConvexOn ℝ (Set.Ici 0) φ) (hφ_mono : MonotoneOn φ (Set.Ici 0))
    (hI : IsTapFeasibleEdgeFlow G D I) :
    (G.edgeFinset.card : ℝ) * φ ((∑ x : V, ∑ y : V, D x y) / (G.edgeFinset.card : ℝ)) ≤
      energy G φ I := by
  obtain ⟨h, rfl⟩ := hI
  have hE_pos : (0 : ℝ) < (G.edgeFinset.card : ℝ) := Nat.cast_pos.mpr hE
  have hM_nonneg : 0 ≤ ∑ x : V, ∑ y : V, D x y :=
    Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ by
      rw [← h.demand_eq x y]
      exact Finset.sum_nonneg fun p _ ↦ h.nonneg x y p
  have hM_le_sum : ∑ x : V, ∑ y : V, D x y ≤ ∑ e ∈ G.edgeFinset, h.edgeFlow e :=
    sum_demand_le_sum_edgeFlow h hdiag
  have hdiv_le : (∑ x : V, ∑ y : V, D x y) / (G.edgeFinset.card : ℝ) ≤
      (∑ e ∈ G.edgeFinset, h.edgeFlow e) / (G.edgeFinset.card : ℝ) :=
    div_le_div_of_nonneg_right hM_le_sum hE_pos.le
  have hmono : φ ((∑ x : V, ∑ y : V, D x y) / (G.edgeFinset.card : ℝ)) ≤
      φ ((∑ e ∈ G.edgeFinset, h.edgeFlow e) / (G.edgeFinset.card : ℝ)) :=
    hφ_mono (div_nonneg hM_nonneg hE_pos.le)
      (div_nonneg (Finset.sum_nonneg fun e _ ↦ h.edgeFlow_nonneg e) hE_pos.le) hdiv_le
  have hjensen :
      φ ((∑ e ∈ G.edgeFinset, h.edgeFlow e) / (G.edgeFinset.card : ℝ)) ≤
        energy G φ h.edgeFlow / (G.edgeFinset.card : ℝ) := by
    have hw_nn : ∀ e ∈ G.edgeFinset, (0 : ℝ) ≤ 1 / (G.edgeFinset.card : ℝ) := fun _ _ ↦
      div_nonneg zero_le_one hE_pos.le
    have hw_sum : ∑ _e ∈ G.edgeFinset, (1 : ℝ) / (G.edgeFinset.card : ℝ) = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hE_pos.ne']
    have hmem : ∀ e ∈ G.edgeFinset, h.edgeFlow e ∈ Set.Ici (0 : ℝ) := fun e _ ↦
      h.edgeFlow_nonneg e
    have hj := hφ_conv.map_sum_le hw_nn hw_sum hmem
    simp only [smul_eq_mul, one_div_mul_eq_div, ← Finset.sum_div] at hj
    rwa [energy_def]
  have hcomb := hmono.trans hjensen
  rwa [le_div_iff₀' hE_pos] at hcomb

private lemma Papers.arxiv_2405_10763.path_length_le_card_verts
    {V : Type*} {G : SimpleGraph V} [Fintype V] {x y : V} (q : G.Path x y) :
    ((q : G.Walk x y).length : ℝ) ≤ (Fintype.card V : ℝ) := by
  have h1 : (q : G.Walk x y).length + 1 = (q : G.Walk x y).support.length :=
    (SimpleGraph.Walk.length_support (q : G.Walk x y)).symm
  have h2 : (q : G.Walk x y).support.length ≤ Fintype.card V :=
    q.2.support_nodup.length_le_card
  exact Nat.cast_le.mpr (by omega)

private lemma Papers.arxiv_2405_10763.sum_rpow_le_sum_rpow_of_le_one
    {ι : Type*} (s : Finset ι) {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i)
    {p : ℝ} (hp : 1 ≤ p) :
    (∑ i ∈ s, f i ^ p) ^ (1 / p) ≤ ∑ i ∈ s, f i := by
  set S : ℝ := ∑ i ∈ s, f i
  have hS_nn : 0 ≤ S := Finset.sum_nonneg hf
  rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
  · have hfi0 : ∀ i ∈ s, f i = 0 := fun i hi ↦
      (Finset.sum_eq_zero_iff_of_nonneg hf).mp hS0.symm i hi
    have hp0 : p ≠ 0 := by linarith
    have hsum0 : ∑ i ∈ s, f i ^ p = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hfi0 i hi, Real.zero_rpow hp0]
    rw [← hS0, hsum0, Real.zero_rpow (one_div_ne_zero hp0)]
  · have hterm : ∀ i ∈ s, (f i / S) ^ p ≤ f i / S := fun i hi ↦
      Real.rpow_le_self_of_le_one (div_nonneg (hf i hi) hS_pos.le)
        ((div_le_one hS_pos).mpr (Finset.single_le_sum hf hi)) hp
    have hsum_le : ∑ i ∈ s, (f i / S) ^ p ≤ 1 := by
      calc
        ∑ i ∈ s, (f i / S) ^ p ≤ ∑ i ∈ s, f i / S := Finset.sum_le_sum hterm
        _ = S / S := by rw [← Finset.sum_div]
        _ = 1 := div_self hS_pos.ne'
    have hpow_le : ∑ i ∈ s, f i ^ p ≤ S ^ p := by
      have h1 : (∑ i ∈ s, f i ^ p) / S ^ p ≤ 1 := by
        rw [Finset.sum_div]
        refine (Finset.sum_congr rfl fun i hi ↦ ?_).trans_le hsum_le
        rw [Real.div_rpow (hf i hi) hS_pos.le]
      rwa [div_le_one (Real.rpow_pos_of_pos hS_pos p)] at h1
    have hp_pos : 0 < p := by linarith
    simp_rw [one_div]
    calc
      (∑ i ∈ s, f i ^ p) ^ p⁻¹
        ≤ (S ^ p) ^ p⁻¹ :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (hf i hi) p)
            hpow_le (inv_nonneg.mpr hp_pos.le)
      _ = S := Real.rpow_rpow_inv hS_pos.le hp_pos.ne'

private lemma Papers.arxiv_2405_10763.minkowski_sum_rpow
    {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i) {p : ℝ} (hp : 1 ≤ p) :
    (∑ i ∈ s, (f i + g i) ^ p) ^ (1 / p) ≤
      (∑ i ∈ s, f i ^ p) ^ (1 / p) + (∑ i ∈ s, g i ^ p) ^ (1 / p) := by
  have hp_pos : 0 < p := by linarith
  simp_rw [one_div]
  set A : ℝ := (∑ i ∈ s, f i ^ p) ^ p⁻¹
  set B : ℝ := (∑ i ∈ s, g i ^ p) ^ p⁻¹
  have hA_nn : 0 ≤ A :=
    Real.rpow_nonneg (Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (hf i hi) p) _
  have hB_nn : 0 ≤ B :=
    Real.rpow_nonneg (Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (hg i hi) p) _
  have hAp : ∑ i ∈ s, f i ^ p = A ^ p :=
    (Real.rpow_inv_rpow (Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (hf i hi) p)
      hp_pos.ne').symm
  have hBp : ∑ i ∈ s, g i ^ p = B ^ p :=
    (Real.rpow_inv_rpow (Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (hg i hi) p)
      hp_pos.ne').symm
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · have hfi0 : ∀ i ∈ s, f i = 0 := by
      intro i hi
      have hAp0 : ∑ j ∈ s, f j ^ p = 0 := by rw [hAp, ← hA0, Real.zero_rpow hp_pos.ne']
      have hfp0 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j hj ↦ Real.rpow_nonneg (hf j hj) p)).mp hAp0 i hi
      exact (Real.rpow_eq_zero (hf i hi) hp_pos.ne').mp hfp0
    rw [← hA0, zero_add]
    exact le_of_eq (congrArg (· ^ p⁻¹)
      (Finset.sum_congr rfl fun i hi ↦ by rw [hfi0 i hi, zero_add]))
  · rcases eq_or_lt_of_le hB_nn with hB0 | hB_pos
    · have hgi0 : ∀ i ∈ s, g i = 0 := by
        intro i hi
        have hBp0 : ∑ j ∈ s, g j ^ p = 0 := by rw [hBp, ← hB0, Real.zero_rpow hp_pos.ne']
        have hgp0 := (Finset.sum_eq_zero_iff_of_nonneg
          (fun j hj ↦ Real.rpow_nonneg (hg j hj) p)).mp hBp0 i hi
        exact (Real.rpow_eq_zero (hg i hi) hp_pos.ne').mp hgp0
      rw [← hB0, add_zero]
      exact le_of_eq (congrArg (· ^ p⁻¹)
        (Finset.sum_congr rfl fun i hi ↦ by rw [hgi0 i hi, add_zero]))
    · have hAB_pos : 0 < A + B := add_pos hA_pos hB_pos
      have hconv := convexOn_rpow hp
      have hterm : ∀ i ∈ s, ((f i + g i) / (A + B)) ^ p ≤
          (A / (A + B)) * (f i / A) ^ p + (B / (A + B)) * (g i / B) ^ p := by
        intro i hi
        have hrew : (f i + g i) / (A + B) =
            (A / (A + B)) • (f i / A) + (B / (A + B)) • (g i / B) := by
          simp only [smul_eq_mul]
          field_simp [hA_pos.ne', hB_pos.ne', hAB_pos.ne']
        rw [hrew]
        have hle := hconv.2
          (Set.mem_Ici.mpr (div_nonneg (hf i hi) hA_pos.le))
          (Set.mem_Ici.mpr (div_nonneg (hg i hi) hB_pos.le))
          (div_nonneg hA_pos.le hAB_pos.le)
          (div_nonneg hB_pos.le hAB_pos.le)
          (by field_simp [hAB_pos.ne'])
        simpa only [smul_eq_mul] using hle
      have hsum_le : ∑ i ∈ s, ((f i + g i) / (A + B)) ^ p ≤ 1 := by
        calc
          ∑ i ∈ s, ((f i + g i) / (A + B)) ^ p
            ≤ ∑ i ∈ s, ((A / (A + B)) * (f i / A) ^ p + (B / (A + B)) * (g i / B) ^ p) :=
                Finset.sum_le_sum hterm
          _ = (A / (A + B)) * (∑ i ∈ s, (f i / A) ^ p) +
                (B / (A + B)) * (∑ i ∈ s, (g i / B) ^ p) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ = (A / (A + B)) * ((∑ i ∈ s, f i ^ p) / A ^ p) +
                (B / (A + B)) * ((∑ i ∈ s, g i ^ p) / B ^ p) := by
                congr 2
                · rw [Finset.sum_div]
                  exact Finset.sum_congr rfl fun i hi ↦ Real.div_rpow (hf i hi) hA_pos.le p
                · rw [Finset.sum_div]
                  exact Finset.sum_congr rfl fun i hi ↦ Real.div_rpow (hg i hi) hB_pos.le p
          _ = 1 := by
                rw [hAp, hBp, div_self (Real.rpow_pos_of_pos hA_pos p).ne',
                  div_self (Real.rpow_pos_of_pos hB_pos p).ne']
                field_simp [hAB_pos.ne']
      have hpow_le : ∑ i ∈ s, (f i + g i) ^ p ≤ (A + B) ^ p := by
        have h1 : (∑ i ∈ s, (f i + g i) ^ p) / (A + B) ^ p ≤ 1 := by
          rw [Finset.sum_div]
          refine (Finset.sum_congr rfl fun i hi ↦ ?_).trans_le hsum_le
          rw [Real.div_rpow (add_nonneg (hf i hi) (hg i hi)) hAB_pos.le]
        rwa [div_le_one (Real.rpow_pos_of_pos hAB_pos p)] at h1
      calc
        (∑ i ∈ s, (f i + g i) ^ p) ^ p⁻¹
          ≤ ((A + B) ^ p) ^ p⁻¹ :=
            Real.rpow_le_rpow
              (Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (add_nonneg (hf i hi) (hg i hi)) p)
              hpow_le (inv_nonneg.mpr hp_pos.le)
        _ = A + B := Real.rpow_rpow_inv hAB_pos.le hp_pos.ne'

/-- For power-law congestion cost `φ(x) = x ^ p` (`1 ≤ p`), `0 < |E|`, `∀ x, D x x = 0`, `0 < M`,
any continuous TAP path flow `hTap`, and any integer ITAP path flow `hItap` dominating the integer
floors `∀ x y q, Nat.floor (hTap.flow x y q) ≤ hItap.flow x y q`,
`energy G φ hItap.edgeFlow / energy G φ hTap.edgeFlow ≤
  (1 + 2 * N * |E| ^ (1 - 1 / p) * (1 - fracIntPaths D hTap)) ^ p`. -/
theorem Papers.arxiv_2405_10763.bound_H_ITAP_TAP_Fint
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {D : V → V → ℕ} {p : ℝ} (hp : 1 ≤ p)
    (hE : 0 < G.edgeFinset.card)
    (hdiag : ∀ x : V, D x x = 0)
    (hM : 0 < ∑ x : V, ∑ y : V, D x y)
    (hTap : TapPathFlow G (fun x y ↦ (D x y : ℝ)))
    (hItap : ItapPathFlow G D)
    (hfloor : ∀ x y : V, ∀ q : G.Path x y,
      Nat.floor (hTap.flow x y q) ≤ hItap.flow x y q) :
    energy G (fun x : ℝ ↦ x ^ p) hItap.edgeFlow /
        energy G (fun x : ℝ ↦ x ^ p) hTap.edgeFlow ≤
      (1 + 2 * (Fintype.card V : ℝ) * (G.edgeFinset.card : ℝ) ^ (1 - 1 / p) *
        (1 - fracIntPaths D hTap)) ^ p := by
  let M : ℕ := ∑ x : V, ∑ y : V, D x y
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hE_pos : (0 : ℝ) < (G.edgeFinset.card : ℝ) := Nat.cast_pos.mpr hE
  have hp_pos : 0 < p := by linarith
  let Iint : Sym2 V → ℝ := fun e ↦
    ∑ x : V, ∑ y : V, ∑ q : G.Path x y, pathEdgeIndicator q e * (natFloorFlow hTap x y q : ℝ)
  have hTap_ge_Iint : ∀ e : Sym2 V, Iint e ≤ hTap.edgeFlow e := by
    intro e
    dsimp only [Iint]
    rw [TapPathFlow.edgeFlow_def]
    refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦
      Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left ?_ (pathEdgeIndicator_nonneg q e)
    rw [natFloorFlow_def]
    exact Nat.floor_le (hTap.nonneg x y q)
  have hItap_ge_Iint : ∀ e : Sym2 V, Iint e ≤ hItap.edgeFlow e := by
    intro e
    dsimp only [Iint]
    rw [ItapPathFlow.edgeFlow_def]
    refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦
      Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left ?_ (pathEdgeIndicator_nonneg q e)
    rw [natFloorFlow_def]
    exact Nat.cast_le.mpr (hfloor x y q)
  have hl1_Tap :
      ∑ e ∈ G.edgeFinset, |hTap.edgeFlow e - Iint e| ≤
        (Fintype.card V : ℝ) * (M : ℝ) * (1 - fracIntPaths D hTap) := by
    have hcongr : (∑ e ∈ G.edgeFinset, |hTap.edgeFlow e - Iint e|) =
        ∑ e ∈ G.edgeFinset, (hTap.edgeFlow e - Iint e) :=
      Finset.sum_congr rfl fun e _ ↦ abs_of_nonneg (sub_nonneg.mpr (hTap_ge_Iint e))
    rw [hcongr]
    have hswap : (∑ e ∈ G.edgeFinset, (hTap.edgeFlow e - Iint e)) =
        ∑ x : V, ∑ y : V, ∑ q : G.Path x y,
          ((q : G.Walk x y).length : ℝ) * fracFlow hTap x y q := by
      have hterm : ∀ e ∈ G.edgeFinset, hTap.edgeFlow e - Iint e =
          ∑ x : V, ∑ y : V, ∑ q : G.Path x y,
            pathEdgeIndicator q e * fracFlow hTap x y q := by
        intro e _
        dsimp only [Iint]
        rw [TapPathFlow.edgeFlow_def]
        simp_rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
          Finset.sum_congr rfl fun q _ ↦ ?_
        rw [← natFloorFlow_add_fracFlow hTap x y q]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [← Finset.sum_mul, sum_pathEdgeIndicator_eq_length]
    rw [hswap, one_sub_fracIntPaths_eq_sum_fracFlow D hTap hM]
    dsimp only [M]
    rw [mul_assoc (Fintype.card V : ℝ) ((∑ x : V, ∑ y : V, D x y : ℕ) : ℝ) _,
      mul_div_cancel₀ _ hM_pos.ne', Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ ↦
      mul_le_mul_of_nonneg_right (path_length_le_card_verts q) (fracFlow_nonneg hTap x y q)
  have hl1_Itap :
      ∑ e ∈ G.edgeFinset, |hItap.edgeFlow e - Iint e| ≤
        (Fintype.card V : ℝ) * (M : ℝ) * (1 - fracIntPaths D hTap) := by
    have hcongr : (∑ e ∈ G.edgeFinset, |hItap.edgeFlow e - Iint e|) =
        ∑ e ∈ G.edgeFinset, (hItap.edgeFlow e - Iint e) :=
      Finset.sum_congr rfl fun e _ ↦ abs_of_nonneg (sub_nonneg.mpr (hItap_ge_Iint e))
    rw [hcongr]
    have hswap : (∑ e ∈ G.edgeFinset, (hItap.edgeFlow e - Iint e)) =
        ∑ x : V, ∑ y : V, ∑ q : G.Path x y,
          ((q : G.Walk x y).length : ℝ) *
            ((hItap.flow x y q : ℝ) - (natFloorFlow hTap x y q : ℝ)) := by
      have hterm : ∀ e ∈ G.edgeFinset, hItap.edgeFlow e - Iint e =
          ∑ x : V, ∑ y : V, ∑ q : G.Path x y,
            pathEdgeIndicator q e * ((hItap.flow x y q : ℝ) - (natFloorFlow hTap x y q : ℝ)) := by
        intro e _
        dsimp only [Iint]
        rw [ItapPathFlow.edgeFlow_def]
        simp_rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
          Finset.sum_congr rfl fun q _ ↦ by ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [← Finset.sum_mul, sum_pathEdgeIndicator_eq_length]
    have hsum_rem :
        (∑ x : V, ∑ y : V, ∑ q : G.Path x y,
          ((hItap.flow x y q : ℝ) - (natFloorFlow hTap x y q : ℝ))) =
          (M : ℝ) * (1 - fracIntPaths D hTap) := by
      rw [one_sub_fracIntPaths_eq_sum_fracFlow D hTap hM]
      dsimp only [M]
      rw [mul_div_cancel₀ _ hM_pos.ne']
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.sum_sub_distrib, ← Nat.cast_sum, hItap.demand_eq,
        ← remUnits_cast_eq_sum_fracFlow hTap x y, ← sum_natFloorFlow_add_remUnits hTap x y]
      push_cast
      ring
    rw [hswap]
    dsimp only [M] at hsum_rem ⊢
    rw [mul_assoc (Fintype.card V : ℝ) ((∑ x : V, ∑ y : V, D x y : ℕ) : ℝ) _,
      ← hsum_rem, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_right (path_length_le_card_verts q) ?_
    rw [natFloorFlow_def, sub_nonneg]
    exact Nat.cast_le.mpr (hfloor x y q)
  have hl1_diff :
      ∑ e ∈ G.edgeFinset, |hItap.edgeFlow e - hTap.edgeFlow e| ≤
        2 * (Fintype.card V : ℝ) * (M : ℝ) * (1 - fracIntPaths D hTap) := by
    calc
      ∑ e ∈ G.edgeFinset, |hItap.edgeFlow e - hTap.edgeFlow e|
        ≤ ∑ e ∈ G.edgeFinset, (|hItap.edgeFlow e - Iint e| + |hTap.edgeFlow e - Iint e|) := by
          refine Finset.sum_le_sum fun e _ ↦ ?_
          simpa [abs_sub_comm (hTap.edgeFlow e) (Iint e)] using
            abs_sub_le (hItap.edgeFlow e) (Iint e) (hTap.edgeFlow e)
      _ = (∑ e ∈ G.edgeFinset, |hItap.edgeFlow e - Iint e|) +
            (∑ e ∈ G.edgeFinset, |hTap.edgeFlow e - Iint e|) := Finset.sum_add_distrib
      _ ≤ (Fintype.card V : ℝ) * (M : ℝ) * (1 - fracIntPaths D hTap) +
            (Fintype.card V : ℝ) * (M : ℝ) * (1 - fracIntPaths D hTap) :=
          add_le_add hl1_Itap hl1_Tap
      _ = 2 * (Fintype.card V : ℝ) * (M : ℝ) * (1 - fracIntPaths D hTap) := by ring
  have hItap_nn : ∀ e : Sym2 V, 0 ≤ hItap.edgeFlow e := fun e ↦ by
    rw [ItapPathFlow.edgeFlow_def]
    exact Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
      Finset.sum_nonneg fun q _ ↦
        mul_nonneg (pathEdgeIndicator_nonneg q e) (Nat.cast_nonneg _)
  let L : ℝ := (energy G (fun x : ℝ ↦ x ^ p) hTap.edgeFlow) ^ p⁻¹
  let R : ℝ := (energy G (fun x : ℝ ↦ x ^ p) hItap.edgeFlow) ^ p⁻¹
  have hlower_Tap :
      (G.edgeFinset.card : ℝ) * ((M : ℝ) / (G.edgeFinset.card : ℝ)) ^ p ≤
        energy G (fun x : ℝ ↦ x ^ p) hTap.edgeFlow := by
    have hdiag_real : ∀ x : V, ((D x x : ℕ) : ℝ) = 0 := fun x ↦ by simp [hdiag x]
    have hmono_rpow : MonotoneOn (fun x : ℝ ↦ x ^ p) (Set.Ici 0) :=
      fun _ hx _ _ hxy ↦ Real.rpow_le_rpow (Set.mem_Ici.mp hx) hxy hp_pos.le
    have hlb := lower_bound_H_TAP hE hdiag_real (convexOn_rpow hp) hmono_rpow ⟨hTap, rfl⟩
    simpa [M] using hlb
  have hL_lower : (M : ℝ) / (G.edgeFinset.card : ℝ) ^ (1 - 1 / p) ≤ L := by
    have hpow_le := Real.rpow_le_rpow
      (mul_nonneg hE_pos.le (Real.rpow_nonneg (div_nonneg hM_pos.le hE_pos.le) p))
      hlower_Tap (inv_nonneg.mpr hp_pos.le)
    have hlhs_eq :
        ((G.edgeFinset.card : ℝ) * ((M : ℝ) / (G.edgeFinset.card : ℝ)) ^ p) ^ p⁻¹ =
          (M : ℝ) / (G.edgeFinset.card : ℝ) ^ (1 - 1 / p) := by
      rw [Real.mul_rpow hE_pos.le (Real.rpow_nonneg (div_nonneg hM_pos.le hE_pos.le) p),
        Real.rpow_rpow_inv (div_nonneg hM_pos.le hE_pos.le) hp_pos.ne',
        one_div, Real.rpow_sub hE_pos, Real.rpow_one]
      field_simp [hE_pos.ne', (Real.rpow_pos_of_pos hE_pos p⁻¹).ne']
    exact hlhs_eq ▸ hpow_le
  have hL_pos : 0 < L :=
    lt_of_lt_of_le (div_pos hM_pos (Real.rpow_pos_of_pos hE_pos _)) hL_lower
  have hItap_norm_le :
      R ≤ L + (∑ e ∈ G.edgeFinset, |hItap.edgeFlow e - hTap.edgeFlow e| ^ p) ^ p⁻¹ := by
    dsimp only [L, R]
    rw [energy_def, energy_def]
    have hpoint : ∀ e ∈ G.edgeFinset,
        hItap.edgeFlow e ^ p ≤ (hTap.edgeFlow e + |hItap.edgeFlow e - hTap.edgeFlow e|) ^ p := by
      intro e _
      exact Real.rpow_le_rpow (hItap_nn e)
        (by linarith [le_abs_self (hItap.edgeFlow e - hTap.edgeFlow e)]) hp_pos.le
    calc
      (∑ e ∈ G.edgeFinset, hItap.edgeFlow e ^ p) ^ p⁻¹
        ≤ (∑ e ∈ G.edgeFinset, (hTap.edgeFlow e + |hItap.edgeFlow e - hTap.edgeFlow e|) ^ p) ^
            p⁻¹ :=
          Real.rpow_le_rpow
            (Finset.sum_nonneg fun e _ ↦ Real.rpow_nonneg (hItap_nn e) p)
            (Finset.sum_le_sum hpoint) (inv_nonneg.mpr hp_pos.le)
      _ ≤ (∑ e ∈ G.edgeFinset, hTap.edgeFlow e ^ p) ^ p⁻¹ +
            (∑ e ∈ G.edgeFinset, |hItap.edgeFlow e - hTap.edgeFlow e| ^ p) ^ p⁻¹ := by
          simpa only [one_div] using minkowski_sum_rpow G.edgeFinset
            (fun e _ ↦ hTap.edgeFlow_nonneg e) (fun e _ ↦ abs_nonneg _) hp
  have hdiff_p_le_1 :
      (∑ e ∈ G.edgeFinset, |hItap.edgeFlow e - hTap.edgeFlow e| ^ p) ^ p⁻¹ ≤
        ∑ e ∈ G.edgeFinset, |hItap.edgeFlow e - hTap.edgeFlow e| := by
    simpa only [one_div] using
      sum_rpow_le_sum_rpow_of_le_one G.edgeFinset (fun _ _ ↦ abs_nonneg _) hp
  have hdiff_div_L :
      (∑ e ∈ G.edgeFinset, |hItap.edgeFlow e - hTap.edgeFlow e| ^ p) ^ p⁻¹ / L ≤
        2 * (Fintype.card V : ℝ) * (G.edgeFinset.card : ℝ) ^ (1 - 1 / p) *
          (1 - fracIntPaths D hTap) := by
    have hnum := hdiff_p_le_1.trans hl1_diff
    have h1 : (∑ e ∈ G.edgeFinset, |hItap.edgeFlow e - hTap.edgeFlow e| ^ p) ^ p⁻¹ / L ≤
        (2 * (Fintype.card V : ℝ) * (M : ℝ) * (1 - fracIntPaths D hTap)) /
          ((M : ℝ) / (G.edgeFinset.card : ℝ) ^ (1 - 1 / p)) :=
      div_le_div₀
        (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) hM_pos.le)
          (sub_nonneg.mpr (fracIntPaths_le_one D hTap)))
        hnum (div_pos hM_pos (Real.rpow_pos_of_pos hE_pos _)) hL_lower
    have heq :
        (2 * (Fintype.card V : ℝ) * (M : ℝ) * (1 - fracIntPaths D hTap)) /
            ((M : ℝ) / (G.edgeFinset.card : ℝ) ^ (1 - 1 / p)) =
          2 * (Fintype.card V : ℝ) * (G.edgeFinset.card : ℝ) ^ (1 - 1 / p) *
            (1 - fracIntPaths D hTap) := by
      field_simp [hM_pos.ne', (Real.rpow_pos_of_pos hE_pos (1 - 1 / p)).ne']
    exact heq ▸ h1
  have hItap_le_mul :
      R ≤ L * (1 + 2 * (Fintype.card V : ℝ) * (G.edgeFinset.card : ℝ) ^ (1 - 1 / p) *
        (1 - fracIntPaths D hTap)) := by
    have hrew : L + (∑ e ∈ G.edgeFinset, |hItap.edgeFlow e - hTap.edgeFlow e| ^ p) ^ p⁻¹ =
        L * (1 + (∑ e ∈ G.edgeFinset, |hItap.edgeFlow e - hTap.edgeFlow e| ^ p) ^ p⁻¹ / L) := by
      field_simp [hL_pos.ne']
    exact hItap_norm_le.trans (hrew ▸ mul_le_mul_of_nonneg_left (by linarith) hL_pos.le)
  have hR_nn : 0 ≤ R :=
    Real.rpow_nonneg (Finset.sum_nonneg fun e _ ↦ Real.rpow_nonneg (hItap_nn e) p) _
  have hpow_both := Real.rpow_le_rpow hR_nn hItap_le_mul hp_pos.le
  have hLp : L ^ p = energy G (fun x : ℝ ↦ x ^ p) hTap.edgeFlow := by
    dsimp only [L]
    rw [energy_def]
    exact Real.rpow_inv_rpow
      (Finset.sum_nonneg fun e _ ↦ Real.rpow_nonneg (hTap.edgeFlow_nonneg e) p) hp_pos.ne'
  have hRp : R ^ p = energy G (fun x : ℝ ↦ x ^ p) hItap.edgeFlow := by
    dsimp only [R]
    rw [energy_def]
    exact Real.rpow_inv_rpow
      (Finset.sum_nonneg fun e _ ↦ Real.rpow_nonneg (hItap_nn e) p) hp_pos.ne'
  have hTap_energy_pos : 0 < energy G (fun x : ℝ ↦ x ^ p) hTap.edgeFlow :=
    hLp ▸ Real.rpow_pos_of_pos hL_pos p
  have hfactor_nn : 0 ≤ 1 + 2 * (Fintype.card V : ℝ) * (G.edgeFinset.card : ℝ) ^ (1 - 1 / p) *
      (1 - fracIntPaths D hTap) :=
    add_nonneg zero_le_one
      (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _))
        (Real.rpow_nonneg hE_pos.le _)) (sub_nonneg.mpr (fracIntPaths_le_one D hTap)))
  rw [hRp, Real.mul_rpow hL_pos.le hfactor_nn, hLp,
    mul_comm (energy G (fun x : ℝ ↦ x ^ p) hTap.edgeFlow) _] at hpow_both
  exact (div_le_iff₀ hTap_energy_pos).mpr hpow_both

/-- Corollary of `bound_H_ITAP_TAP_Fint` for the randomized ITAP rounding projection
`ritapProject hTap`. -/
theorem Papers.arxiv_2405_10763.bound_H_ITAP_TAP_Fint_ritapProject
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {D : V → V → ℕ} {p : ℝ} (hp : 1 ≤ p)
    (hE : 0 < G.edgeFinset.card)
    (hdiag : ∀ x : V, D x x = 0)
    (hM : 0 < ∑ x : V, ∑ y : V, D x y)
    (hTap : TapPathFlow G (fun x y ↦ (D x y : ℝ))) :
    energy G (fun x : ℝ ↦ x ^ p) (ritapProject hTap).edgeFlow /
        energy G (fun x : ℝ ↦ x ^ p) hTap.edgeFlow ≤
      (1 + 2 * (Fintype.card V : ℝ) * (G.edgeFinset.card : ℝ) ^ (1 - 1 / p) *
        (1 - fracIntPaths D hTap)) ^ p :=
  bound_H_ITAP_TAP_Fint hp hE hdiag hM hTap (ritapProject hTap)
    (natFloor_le_ritapProject hTap)

/-- As `F_int → 1`, the energy ratio upper bound
`(1 + 2 * N * |E| ^ (1 - 1 / p) * (1 - F_int)) ^ p` converges to `1`. -/
theorem Papers.arxiv_2405_10763.tendsto_energy_ratio_bound_one
    (N E : ℕ) (p : ℝ) :
    Filter.Tendsto
      (fun f : ℝ ↦ (1 + 2 * (N : ℝ) * (E : ℝ) ^ (1 - 1 / p) * (1 - f)) ^ p)
      (nhds 1) (nhds 1) := by
  let c : ℝ := 2 * (N : ℝ) * (E : ℝ) ^ (1 - 1 / p)
  have hbase : Filter.Tendsto (fun f : ℝ ↦ 1 + c * (1 - f)) (nhds 1) (nhds 1) := by
    have hcont : Continuous (fun f : ℝ ↦ 1 + c * (1 - f)) :=
      continuous_const.add (continuous_const.mul (continuous_const.sub continuous_id))
    convert hcont.continuousAt.tendsto using 2
    simp
  have hrpow : ContinuousAt (fun x : ℝ ↦ x ^ p) 1 :=
    continuousAt_id.rpow_const (Or.inl one_ne_zero)
  convert hrpow.tendsto.comp hbase using 2
  · simp [c]
  · simp

/-- Filter composition form of `tendsto_energy_ratio_bound_one` for any family `F : α → ℝ`
converging to `1`. -/
theorem Papers.arxiv_2405_10763.tendsto_energy_ratio_bound_one_of_tendsto
    {α : Type*} {l : Filter α} {F : α → ℝ} (N E : ℕ) (p : ℝ)
    (hF : Filter.Tendsto F l (nhds 1)) :
    Filter.Tendsto
      (fun x : α ↦ (1 + 2 * (N : ℝ) * (E : ℝ) ^ (1 - 1 / p) * (1 - F x)) ^ p)
      l (nhds 1) :=
  (tendsto_energy_ratio_bound_one N E p).comp hF

/-! ### Section 6: Demand-scaling invariance for power-law costs -/

/-- Rescaling a continuous TAP path flow `h : TapPathFlow G D` by a nonnegative scalar `c : ℝ`
(`0 ≤ c`), yielding a feasible TAP path flow for demand `fun x y ↦ c * D x y`. -/
noncomputable def Papers.arxiv_2405_10763.scaleTapPathFlow
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {D : V → V → ℝ} (c : ℝ) (hc : 0 ≤ c) (h : TapPathFlow G D) :
    TapPathFlow G (fun x y ↦ c * D x y) where
  flow x y p := c * h.flow x y p
  nonneg x y p := mul_nonneg hc (h.nonneg x y p)
  demand_eq x y := by rw [← Finset.mul_sum, h.demand_eq]

@[simp]
theorem Papers.arxiv_2405_10763.scaleTapPathFlow_apply
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {D : V → V → ℝ} (c : ℝ) (hc : 0 ≤ c) (h : TapPathFlow G D)
    (x y : V) (p : G.Path x y) :
    (scaleTapPathFlow c hc h).flow x y p = c * h.flow x y p := rfl

@[simp]
theorem Papers.arxiv_2405_10763.scaleTapPathFlow_edgeFlow
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {D : V → V → ℝ} (c : ℝ) (hc : 0 ≤ c) (h : TapPathFlow G D) (e : Sym2 V) :
    (scaleTapPathFlow c hc h).edgeFlow e = c * h.edgeFlow e := by
  rw [TapPathFlow.edgeFlow_def, TapPathFlow.edgeFlow_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [scaleTapPathFlow_apply]
  ring

theorem Papers.arxiv_2405_10763.energy_rpow_scale
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {c : ℝ} (hc : 0 ≤ c) {I : Sym2 V → ℝ} (hI : ∀ e ∈ G.edgeFinset, 0 ≤ I e) (γ : ℝ) :
    energy G (fun x : ℝ ↦ x ^ γ) (fun e ↦ c * I e) =
      c ^ γ * energy G (fun x : ℝ ↦ x ^ γ) I := by
  rw [energy_def, energy_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun e he ↦ Real.mul_rpow hc (hI e he)

/-- Global minimizer demand-scaling invariance: for power-law congestion cost `φ(x) = x ^ γ` and
any `0 < c`, `I` is a TAP global minimum for demand `D` iff `fun e ↦ c * I e` is a TAP global
minimum for demand `fun x y ↦ c * D x y`. -/
theorem Papers.arxiv_2405_10763.isTapGlobalMin_scale_rpow
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : V → V → ℝ) (I : Sym2 V → ℝ) {c : ℝ} (hc : 0 < c) (γ : ℝ) :
    IsTapGlobalMin G (fun x : ℝ ↦ x ^ γ) (fun x y ↦ c * D x y) (fun e ↦ c * I e) ↔
      IsTapGlobalMin G (fun x : ℝ ↦ x ^ γ) D I := by
  have hcpow : 0 < c ^ γ := Real.rpow_pos_of_pos hc γ
  constructor
  · rintro ⟨⟨h, heq⟩, hmin⟩
    let h₀ : TapPathFlow G D :=
      { flow := fun x y p ↦ c⁻¹ * h.flow x y p
        nonneg := fun x y p ↦ mul_nonneg (inv_nonneg.mpr hc.le) (h.nonneg x y p)
        demand_eq := fun x y ↦ by rw [← Finset.mul_sum, h.demand_eq, inv_mul_cancel_left₀ hc.ne'] }
    have h₀_edge : h₀.edgeFlow = I := by
      ext e
      rw [TapPathFlow.edgeFlow_def]
      have h1 : (∑ x : V, ∑ y : V, ∑ p : G.Path x y,
          pathEdgeIndicator p e * (c⁻¹ * h.flow x y p)) = c⁻¹ * h.edgeFlow e := by
        rw [TapPathFlow.edgeFlow_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ ↦ by ring
      rw [h1, ← heq, inv_mul_cancel_left₀ hc.ne']
    refine ⟨⟨h₀, h₀_edge.symm⟩, ?_⟩
    rintro I' ⟨h', rfl⟩
    let h'' := scaleTapPathFlow c hc.le h'
    have hle := hmin h''.edgeFlow ⟨h'', rfl⟩
    have hI_nn : ∀ e ∈ G.edgeFinset, 0 ≤ I e := fun e _ ↦ h₀_edge ▸ h₀.edgeFlow_nonneg e
    have hI'_nn : ∀ e ∈ G.edgeFinset, 0 ≤ h'.edgeFlow e := fun e _ ↦ h'.edgeFlow_nonneg e
    have hcongr : h''.edgeFlow = fun e ↦ c * h'.edgeFlow e :=
      funext (scaleTapPathFlow_edgeFlow c hc.le h')
    rw [hcongr, energy_rpow_scale G hc.le hI_nn γ,
      energy_rpow_scale G hc.le hI'_nn γ] at hle
    exact le_of_mul_le_mul_left hle hcpow
  · rintro ⟨⟨h, rfl⟩, hmin⟩
    let h'' := scaleTapPathFlow c hc.le h
    refine ⟨⟨h'', funext (fun e ↦ (scaleTapPathFlow_edgeFlow c hc.le h e).symm)⟩, ?_⟩
    rintro I' ⟨h', rfl⟩
    let h'₀ : TapPathFlow G D :=
      { flow := fun x y p ↦ c⁻¹ * h'.flow x y p
        nonneg := fun x y p ↦ mul_nonneg (inv_nonneg.mpr hc.le) (h'.nonneg x y p)
        demand_eq := fun x y ↦ by rw [← Finset.mul_sum, h'.demand_eq, inv_mul_cancel_left₀ hc.ne'] }
    have hle := hmin h'₀.edgeFlow ⟨h'₀, rfl⟩
    have h'₀_edge : h'₀.edgeFlow = fun e ↦ c⁻¹ * h'.edgeFlow e := by
      ext e
      rw [TapPathFlow.edgeFlow_def, TapPathFlow.edgeFlow_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    have h'eq : h'.edgeFlow = fun e ↦ c * h'₀.edgeFlow e := by
      ext e
      rw [h'₀_edge, mul_inv_cancel_left₀ hc.ne']
    rw [h'eq, energy_rpow_scale G hc.le (fun e _ ↦ h.edgeFlow_nonneg e) γ,
      energy_rpow_scale G hc.le (fun e _ ↦ h'₀.edgeFlow_nonneg e) γ]
    exact mul_le_mul_of_nonneg_left hle hcpow.le

/-- Support path invariance under demand rescaling: for power-law marginal cost
`φ'(x) = γ * x ^ (γ - 1)` and `0 < c`, `supportPaths` is invariant under rescaling `I ↦ c * I`. -/
theorem Papers.arxiv_2405_10763.supportPaths_scale_rpow
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {I : Sym2 V → ℝ} (hI : ∀ e ∈ G.edgeFinset, 0 ≤ I e)
    {c : ℝ} (hc : 0 < c) (γ : ℝ) (x y : V) :
    supportPaths G (fun z : ℝ ↦ γ * z ^ (γ - 1)) (fun e ↦ c * I e) x y =
      supportPaths G (fun z : ℝ ↦ γ * z ^ (γ - 1)) I x y := by
  have hcost : ∀ p : G.Path x y,
      pathMarginalCost G (fun z : ℝ ↦ γ * z ^ (γ - 1)) (fun e ↦ c * I e) p =
        c ^ (γ - 1) * pathMarginalCost G (fun z : ℝ ↦ γ * z ^ (γ - 1)) I p := by
    intro p
    rw [pathMarginalCost_def, pathMarginalCost_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [Real.mul_rpow hc.le (hI e he)]
    ring
  have hcpow : 0 < c ^ (γ - 1) := Real.rpow_pos_of_pos hc (γ - 1)
  ext p
  rw [mem_supportPaths_iff, mem_supportPaths_iff]
  exact forall_congr' fun q ↦ by rw [hcost p, hcost q, mul_le_mul_iff_right₀ hcpow]

/-- Average degeneracy invariance under demand rescaling: for power-law marginal cost
`φ'(x) = γ * x ^ (γ - 1)`, nonnegative edge flow `I`, and `0 < c`, the average TAP degeneracy `K`
is invariant under `(D, I) ↦ (c * D, c * I)`. -/
theorem Papers.arxiv_2405_10763.avgTapDegeneracy_scale_rpow
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : V → V → ℝ) {I : Sym2 V → ℝ} (hI : ∀ e ∈ G.edgeFinset, 0 ≤ I e)
    {c : ℝ} (hc : 0 < c) (γ : ℝ) :
    avgTapDegeneracy G (fun z : ℝ ↦ γ * z ^ (γ - 1)) (fun e ↦ c * I e) (fun x y ↦ c * D x y) =
      avgTapDegeneracy G (fun z : ℝ ↦ γ * z ^ (γ - 1)) I D := by
  classical
  have hQ : activeDemandCount (fun x y ↦ c * D x y) = activeDemandCount D := by
    rw [activeDemandCount_def, activeDemandCount_def]
    congr 1
    ext z
    simp [Finset.mem_filter, mul_pos_iff_of_pos_left hc]
  rw [avgTapDegeneracy_def, avgTapDegeneracy_def, hQ]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [mul_pos_iff_of_pos_left hc]
  split_ifs
  · rw [supportPaths_scale_rpow G hI hc γ x y]
  · rfl

end
