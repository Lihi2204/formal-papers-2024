module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sylwia Antoniuk and Christian Reiher,
"Sets and partitions minimising small differences", arXiv:2410.23868 (v1),
https://arxiv.org/abs/2410.23868. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See Papers/arxiv_2410_23868/README.md.
-/

public import Mathlib.Topology.Order.LiminfLimsup
public import Papers.arxiv_2410_23868.CircleMainTheorems
public import Papers.arxiv_2410_23868.DiscreteAsymptotic

/-!
# Discrete Small-Difference Partition Lower Bound and Asymptotic Rate

This module formalizes the concluding section (`\label{sec:conc}`) of Antoniuk and Reiher,
connecting the continuous partition theorem on $\mathbb{R} / L\mathbb{Z}$ (`Theorem~\ref{thm:1}`)
to the discrete small-difference partition function $f(k, m, n)$ and its asymptotic normalized rate
$\alpha(k, m) = \lim_{n \to \infty} f(k, m, n) / n$.

## Main declarations

* `le_minClosePairs`: `Theorem~\ref{thm:3}` (`main.tex:1347–1354`), proving that for all integers
  $k \ge 0$ and $n \ge m \ge 1$,
  $$f(k, m, n) \ge \left((\sqrt{k^2 + 1} - k)m - \frac{1}{2}\right)n - \frac{m^2}{2}.$$
* `le_asympClosePairRate`: the implied lower bound
  $\alpha(k, m) \ge (\sqrt{k^2 + 1} - k)m - \frac{1}{2}$ for all $m \ge 1$ (`main.tex:1359`).
* `le_liminf_asympClosePairRate_div`: $\liminf_{m \to \infty} \frac{\alpha(k, m)}{m} \ge
  \sqrt{k^2 + 1} - k$ (`main.tex:1362–1366`).
* `tendsto_asympClosePairRate_div`: Equation `(4.2)` (`\label{eq:4141}`, `main.tex:1341–1345`),
  establishing the exact double asymptotic
  $$\lim_{m \to \infty} \frac{\alpha(k, m)}{m} = \sqrt{k^2 + 1} - k.$$

## Source correspondence

Reference: Sylwia Antoniuk and Christian Reiher, *Sets and partitions minimising small differences*,
`arXiv:2410.23868` (`main.tex`, `\label{sec:conc}`).

* `main.tex:1347–1407` (`Theorem~\ref{thm:3}` and proof) — `le_minClosePairs`.
* `main.tex:1356–1367` (lower bound on $\alpha(k, m)$ and $\liminf$) — `le_asympClosePairRate`,
  `le_liminf_asympClosePairRate_div`.
* `main.tex:1341–1345` (Equation `(4.2)`, `\label{eq:4141}`) — `tendsto_asympClosePairRate_div`.
-/

@[expose] public section

namespace Papers.arxiv_2410_23868

open Set MeasureTheory Filter Function
open scoped Topology

/-! ### Auxiliary geometric and measure bounds for the discretization -/

private lemma measurableSet_coe_image_Ico {L : ℝ} [Fact (0 < L)] {B : Set ℝ}
    (hB_meas : MeasurableSet B) (hB_sub : B ⊆ Set.Ico 0 L) :
    MeasurableSet (((↑) : ℝ → AddCircle L) '' B) := by
  let e := (AddCircle.measurableEquivIco L 0).symm
  have hB_sub' : B ⊆ Set.Ico 0 (0 + L) := by simpa only [zero_add] using hB_sub
  have hB_eq : ((↑) : ℝ → AddCircle L) '' B =
      e '' ((Subtype.val : Set.Ico 0 (0 + L) → ℝ) ⁻¹' B) := by
    ext y
    simp only [e, AddCircle.measurableEquivIco, AddCircle.equivIco,
      QuotientAddGroup.equivIcoMod, MeasurableEquiv.symm_mk, MeasurableEquiv.coe_mk,
      Equiv.coe_fn_symm_mk, mem_image, mem_preimage, Subtype.exists]
    exact ⟨fun ⟨x, hxB, hy⟩ ↦ ⟨x, hB_sub' hxB, hxB, hy⟩, fun ⟨x, _, hxB, hy⟩ ↦ ⟨x, hxB, hy⟩⟩
  rw [hB_eq]
  exact e.measurableEmbedding.measurableSet_image' (measurable_subtype_coe hB_meas)

private lemma volume_real_Ico_diag_le (a ℓ : ℝ) (hℓ : 0 ≤ ℓ) :
    volume.real {p : ℝ × ℝ | p ∈ Set.Ico a (a + ℓ) ×ˢ Set.Ico a (a + ℓ) ∧ p.1 ≤ p.2} ≤
      ℓ ^ 2 / 2 := by
  let S : Set (ℝ × ℝ) := Set.Ico a (a + ℓ) ×ˢ Set.Ico a (a + ℓ)
  let T₁ : Set (ℝ × ℝ) := {p ∈ S | p.1 ≤ p.2}
  let T₂ : Set (ℝ × ℝ) := {p ∈ S | p.2 ≤ p.1}
  have hS_meas : MeasurableSet S := measurableSet_Ico.prod measurableSet_Ico
  have hS_fin : volume S ≠ ⊤ := by
    change (volume.prod volume) S ≠ ⊤
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_Ico_lt_top.ne measure_Ico_lt_top.ne
  have hT₁_meas : MeasurableSet T₁ :=
    hS_meas.inter (isClosed_le continuous_fst continuous_snd).measurableSet
  have hT₂_meas : MeasurableSet T₂ :=
    hS_meas.inter (isClosed_le continuous_snd continuous_fst).measurableSet
  have hT₁_fin : volume T₁ ≠ ⊤ := measure_ne_top_of_subset (fun _ h ↦ h.1) hS_fin
  have hT₂_fin : volume T₂ ≠ ⊤ := measure_ne_top_of_subset (fun _ h ↦ h.1) hS_fin
  have hswap : Prod.swap ⁻¹' T₁ = T₂ := by
    ext ⟨x, y⟩; simp [T₁, T₂, S, and_comm]
  have hmp_swap : MeasurePreserving Prod.swap (volume : Measure (ℝ × ℝ)) volume :=
    Measure.measurePreserving_swap
  have hT₂_eq : volume.real T₂ = volume.real T₁ := by
    simp only [measureReal_def]
    rw [← hswap, hmp_swap.measure_preimage hT₁_meas.nullMeasurableSet]
  have hunion : T₁ ∪ T₂ = S := by
    ext ⟨x, y⟩
    simp only [T₁, T₂, mem_union, mem_ofPred_eq]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hS ↦ (le_total x y).elim (fun h ↦ Or.inl ⟨hS, h⟩) (fun h ↦ Or.inr ⟨hS, h⟩)⟩
  have hadd := measureReal_union_add_inter hT₂_meas hT₁_fin hT₂_fin
  have hS_real : volume.real S = ℓ ^ 2 := by
    change (volume.prod volume).real S = ℓ ^ 2
    rw [measureReal_prod_prod, Real.volume_real_Ico_of_le (by linarith)]
    ring
  have hdiag : volume (T₁ ∩ T₂) = 0 := by
    change (volume.prod volume) (T₁ ∩ T₂) = 0
    rw [Measure.prod_apply (hT₁_meas.inter hT₂_meas)]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left (hT₁_meas.inter hT₂_meas))).mpr
      (Filter.Eventually.of_forall fun x ↦ ?_)
    have hpt : Prod.mk x ⁻¹' (T₁ ∩ T₂) ⊆ {x} :=
      fun y ⟨⟨_, hxy⟩, ⟨_, hyx⟩⟩ ↦ mem_singleton_iff.mpr (le_antisymm hyx hxy)
    exact measure_mono_null hpt (measure_singleton x)
  have hdiag_real : volume.real (T₁ ∩ T₂) = 0 := by simp [measureReal_def, hdiag]
  rw [hunion, hS_real, hT₂_eq, hdiag_real] at hadd
  exact le_of_eq (by
    calc
      volume.real T₁ = (volume.real T₁ + volume.real T₁) / 2 := by ring
      _ = ℓ ^ 2 / 2 := by rw [← hadd]; ring)

private lemma volume_real_unitSubInterval_prod_inter_planarMainStrip_le
    {L : ℝ} (m : ℕ) (hm : 1 ≤ m) (x y : ℤ) :
    let I : ℤ → Set ℝ := fun j ↦ Set.Ico (((j - 1 : ℤ) : ℝ) / (m : ℝ)) ((j : ℝ) / (m : ℝ))
    volume.real ((I x ×ˢ I y) ∩ planarMainStrip L) ≤
      if y < x ∨ x + (m : ℤ) < y then 0
      else if x = y then 1 / (2 * (m : ℝ) ^ 2)
      else 1 / (m : ℝ) ^ 2 := by
  intro I
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  split_ifs with hzero heq
  · have hemp : (I x ×ˢ I y) ∩ planarMainStrip L = ∅ := by
      ext ⟨u, v⟩
      simp only [I, mem_inter_iff, mem_prod, mem_Ico, mem_planarMainStrip_iff, mem_empty_iff_false,
        iff_false, not_and]
      rintro ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩ _ huv huv1
      rcases hzero with hyx | hxm
      · have hyx' : y ≤ x - 1 := by omega
        have hcast : (y : ℝ) ≤ ((x - 1 : ℤ) : ℝ) := Int.cast_le.mpr hyx'
        have hvu : (y : ℝ) / (m : ℝ) ≤ ((x - 1 : ℤ) : ℝ) / (m : ℝ) :=
          div_le_div_of_nonneg_right hcast hm_pos.le
        linarith
      · have hxm' : x + (m : ℤ) ≤ y - 1 := by omega
        have hcast : ((x + (m : ℤ) : ℤ) : ℝ) ≤ ((y - 1 : ℤ) : ℝ) := Int.cast_le.mpr hxm'
        have hdiv : ((x + (m : ℤ) : ℤ) : ℝ) / (m : ℝ) ≤ ((y - 1 : ℤ) : ℝ) / (m : ℝ) :=
          div_le_div_of_nonneg_right hcast hm_pos.le
        have hxm_eq : ((x + (m : ℤ) : ℤ) : ℝ) / (m : ℝ) = (x : ℝ) / (m : ℝ) + 1 := by
          push_cast
          field_simp [hm_pos.ne']
        linarith
    rw [hemp, measureReal_empty]
  · subst heq
    let a : ℝ := ((x - 1 : ℤ) : ℝ) / (m : ℝ)
    let ℓ : ℝ := 1 / (m : ℝ)
    have hI_eq : I x = Set.Ico a (a + ℓ) := by
      dsimp only [I, a, ℓ]
      congr 1
      push_cast
      field_simp [hm_pos.ne']
      ring
    have hsub : (I x ×ˢ I x) ∩ planarMainStrip L ⊆
        {p : ℝ × ℝ | p ∈ Set.Ico a (a + ℓ) ×ˢ Set.Ico a (a + ℓ) ∧ p.1 ≤ p.2} := by
      rintro ⟨u, v⟩ ⟨huv_box, _, huv_le, _⟩
      rw [hI_eq] at huv_box
      exact ⟨huv_box, huv_le⟩
    have hbox_fin : volume (Set.Ico a (a + ℓ) ×ˢ Set.Ico a (a + ℓ)) ≠ ⊤ := by
      change (volume.prod volume) _ ≠ ⊤
      rw [Measure.prod_prod]
      exact ENNReal.mul_ne_top measure_Ico_lt_top.ne measure_Ico_lt_top.ne
    have hrhs_fin :
        volume {p : ℝ × ℝ | p ∈ Set.Ico a (a + ℓ) ×ˢ Set.Ico a (a + ℓ) ∧ p.1 ≤ p.2} ≠ ⊤ :=
      measure_ne_top_of_subset (fun _ h ↦ h.1) hbox_fin
    calc
      volume.real ((I x ×ˢ I x) ∩ planarMainStrip L)
          ≤ volume.real {p : ℝ × ℝ | p ∈ Set.Ico a (a + ℓ) ×ˢ Set.Ico a (a + ℓ) ∧ p.1 ≤ p.2} :=
            measureReal_mono (h₂ := hrhs_fin) hsub
      _ ≤ ℓ ^ 2 / 2 := volume_real_Ico_diag_le a ℓ (by positivity)
      _ = 1 / (2 * (m : ℝ) ^ 2) := by dsimp only [ℓ]; ring
  · have hbox_fin : volume (I x ×ˢ I y) ≠ ⊤ := by
      change (volume.prod volume) _ ≠ ⊤
      rw [Measure.prod_prod]
      exact ENNReal.mul_ne_top measure_Ico_lt_top.ne measure_Ico_lt_top.ne
    have hIx_len : volume.real (I x) = 1 / (m : ℝ) := by
      dsimp only [I]
      have hle : ((x - 1 : ℤ) : ℝ) / (m : ℝ) ≤ (x : ℝ) / (m : ℝ) :=
        div_le_div_of_nonneg_right (Int.cast_le.mpr (by omega)) hm_pos.le
      rw [Real.volume_real_Ico_of_le hle]
      push_cast
      field_simp [hm_pos.ne']
      ring
    have hIy_len : volume.real (I y) = 1 / (m : ℝ) := by
      dsimp only [I]
      have hle : ((y - 1 : ℤ) : ℝ) / (m : ℝ) ≤ (y : ℝ) / (m : ℝ) :=
        div_le_div_of_nonneg_right (Int.cast_le.mpr (by omega)) hm_pos.le
      rw [Real.volume_real_Ico_of_le hle]
      push_cast
      field_simp [hm_pos.ne']
      ring
    calc
      volume.real ((I x ×ˢ I y) ∩ planarMainStrip L)
          ≤ volume.real (I x ×ˢ I y) := measureReal_mono (h₂ := hbox_fin) inter_subset_left
      _ = volume.real (I x) * volume.real (I y) := by
            change (volume.prod volume).real (I x ×ˢ I y) = _
            exact measureReal_prod_prod _ _
      _ = 1 / (m : ℝ) ^ 2 := by rw [hIx_len, hIy_len]; ring

/-! ### Theorem 3: Discrete small-difference partition lower bound -/

/-- Theorem 3 (`\label{thm:3}`, `main.tex:1347–1354`): for all integers $k \ge 0$ and
$n \ge m \ge 1$,
$$f(k, m, n) \ge \left((\sqrt{k^2 + 1} - k)m - \frac{1}{2}\right)n - \frac{m^2}{2}.$$ -/
theorem le_minClosePairs (k : ℕ) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    ((√((k : ℝ) ^ 2 + 1) - (k : ℝ)) * (m : ℝ) - 1 / 2) * (n : ℝ) - (m : ℝ) ^ 2 / 2 ≤
      (minClosePairs k m n : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hn_ge_m : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
  let L : ℝ := (n : ℝ) / (m : ℝ)
  have hL_ge1 : 1 ≤ L := (one_le_div hm_pos).mpr hn_ge_m
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge1
  have : Fact (0 < L) := ⟨hL_pos⟩
  obtain ⟨A, hA_part, hA_sum⟩ := exists_isIntIntervalPartition_eq_minClosePairs k m n
  let I : ℤ → Set ℝ := fun j ↦ Set.Ico (((j - 1 : ℤ) : ℝ) / (m : ℝ)) ((j : ℝ) / (m : ℝ))
  let B : Fin (k + 1) → Set ℝ := fun i ↦ ⋃ j ∈ A i, I j
  let C : Fin (k + 1) → Set (AddCircle L) := fun i ↦ ((↑) : ℝ → AddCircle L) '' B i
  have hA_sub_Icc : ∀ i : Fin (k + 1), ∀ j ∈ A i, j ∈ Finset.Icc (1 : ℤ) (n : ℤ) := by
    intro i j hj
    rw [← hA_part.2]
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hj⟩
  have hI_disj : Pairwise (Disjoint on I) := by
    intro j₁ j₂ hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine Set.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
      have hle : (j₁ : ℝ) / (m : ℝ) ≤ ((j₂ - 1 : ℤ) : ℝ) / (m : ℝ) :=
        div_le_div_of_nonneg_right (Int.cast_le.mpr (by omega)) hm_pos.le
      linarith [hx1.2, hx2.1]
    · refine Set.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
      have hle : (j₂ : ℝ) / (m : ℝ) ≤ ((j₁ - 1 : ℤ) : ℝ) / (m : ℝ) :=
        div_le_div_of_nonneg_right (Int.cast_le.mpr (by omega)) hm_pos.le
      linarith [hx2.2, hx1.1]
  have hB_meas : ∀ i : Fin (k + 1), MeasurableSet (B i) := fun i ↦
    Finset.measurableSet_biUnion (A i) fun _ _ ↦ measurableSet_Ico
  have hB_sub : ∀ i : Fin (k + 1), B i ⊆ Set.Ico 0 L := by
    intro i x hx
    simp only [B, mem_iUnion] at hx
    obtain ⟨j, hjA, hx1, hx2⟩ := hx
    have hj_Icc := Finset.mem_Icc.mp (hA_sub_Icc i j hjA)
    have hj_sub_nn : (0 : ℝ) ≤ ((j - 1 : ℤ) : ℝ) := by
      exact_mod_cast (show (0 : ℤ) ≤ j - 1 by omega)
    refine ⟨le_trans (div_nonneg hj_sub_nn hm_pos.le) hx1, ?_⟩
    exact lt_of_lt_of_le hx2 (div_le_div_of_nonneg_right (Int.cast_le.mpr hj_Icc.2) hm_pos.le)
  have hB_disj : Pairwise (Disjoint on B) := by
    intro i₁ i₂ hne
    refine Set.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
    simp only [B, mem_iUnion] at hx1 hx2
    obtain ⟨j₁, hj₁, hxj₁⟩ := hx1
    obtain ⟨j₂, hj₂, hxj₂⟩ := hx2
    have hj_ne : j₁ ≠ j₂ := fun h ↦ by
      subst h
      exact Finset.disjoint_left.mp (hA_part.1 hne) hj₁ hj₂
    exact Set.disjoint_left.mp (hI_disj hj_ne) hxj₁ hxj₂
  have hB_union : (⋃ i : Fin (k + 1), B i) = Set.Ico 0 L := by
    refine Subset.antisymm (iUnion_subset hB_sub) fun x hx ↦ ?_
    let j : ℤ := ⌊x * (m : ℝ)⌋ + 1
    have hj1 : (1 : ℤ) ≤ j := by
      have : (0 : ℤ) ≤ ⌊x * (m : ℝ)⌋ := Int.floor_nonneg.mpr (mul_nonneg hx.1 hm_pos.le)
      omega
    have hxm_lt : x * (m : ℝ) < (n : ℝ) := (lt_div_iff₀ hm_pos).mp hx.2
    have hfloor_lt : ⌊x * (m : ℝ)⌋ < (n : ℤ) :=
      Int.floor_lt.mpr (by exact_mod_cast hxm_lt)
    have hj_Icc : j ∈ Finset.Icc (1 : ℤ) (n : ℤ) := Finset.mem_Icc.mpr ⟨hj1, by omega⟩
    rw [← hA_part.2, Finset.mem_biUnion] at hj_Icc
    obtain ⟨i, _, hjAi⟩ := hj_Icc
    refine mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hjAi, ?_, ?_⟩⟩⟩
    · rw [div_le_iff₀ hm_pos]
      have hj_sub : ((j - 1 : ℤ) : ℝ) = (⌊x * (m : ℝ)⌋ : ℝ) := by
        dsimp only [j]; push_cast; ring
      rw [hj_sub]
      exact Int.floor_le (x * (m : ℝ))
    · rw [lt_div_iff₀ hm_pos]
      have hj_cast : (j : ℝ) = (⌊x * (m : ℝ)⌋ : ℝ) + 1 := by
        dsimp only [j]; push_cast; ring
      rw [hj_cast]
      exact Int.lt_floor_add_one (x * (m : ℝ))
  have hC_meas : ∀ i : Fin (k + 1), MeasurableSet (C i) := fun i ↦
    measurableSet_coe_image_Ico (hB_meas i) (hB_sub i)
  have hC_disj : Pairwise (Disjoint on C) := by
    intro i₁ i₂ hne
    refine Set.disjoint_left.mpr fun y hy1 hy2 ↦ ?_
    obtain ⟨x₁, hx₁B, rfl⟩ := hy1
    obtain ⟨x₂, hx₂B, hcoe⟩ := hy2
    have hx₁ : x₁ ∈ Set.Ico 0 (0 + L) := by simpa only [zero_add] using hB_sub i₁ hx₁B
    have hx₂ : x₂ ∈ Set.Ico 0 (0 + L) := by simpa only [zero_add] using hB_sub i₂ hx₂B
    have heq : x₂ = x₁ := (AddCircle.coe_eq_coe_iff_of_mem_Ico hx₂ hx₁).mp hcoe
    subst heq
    exact Set.disjoint_left.mp (hB_disj hne) hx₁B hx₂B
  have hC_union : (⋃ i : Fin (k + 1), C i) = Set.univ := by
    rw [← image_iUnion, hB_union]
    ext y
    simp only [mem_image, mem_univ, iff_true]
    refine ⟨(AddCircle.equivIco L 0 y).1, ?_, (AddCircle.equivIco L 0).symm_apply_apply y⟩
    have hy := (AddCircle.equivIco L 0 y).2
    simpa only [zero_add] using hy
  have hthm1 := le_sum_smallDiffMeasure_of_partition k hL_ge1 hC_meas hC_disj hC_union
  have hfin_D2 : volume (planarWrapStrip L) ≠ ⊤ := by
    have hsub_box : planarWrapStrip L ⊆ Set.Ico (L - 1) L ×ˢ Set.Icc 0 1 :=
      fun _ hp ↦ hp.1
    refine measure_ne_top_of_subset hsub_box ?_
    change (volume.prod volume) _ ≠ ⊤
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_Ico_lt_top.ne measure_Icc_lt_top.ne
  have hD2_sum : ∑ i : Fin (k + 1), volume.real ((B i ×ˢ B i) ∩ planarWrapStrip L) ≤ 1 / 2 := by
    have hterm_meas : ∀ i : Fin (k + 1), MeasurableSet ((B i ×ˢ B i) ∩ planarWrapStrip L) :=
      fun i ↦ ((hB_meas i).prod (hB_meas i)).inter (measurableSet_planarWrapStrip L)
    have hterm_fin : ∀ i : Fin (k + 1), volume ((B i ×ˢ B i) ∩ planarWrapStrip L) ≠ ⊤ :=
      fun _ ↦ measure_ne_top_of_subset inter_subset_right hfin_D2
    have hterm_disj : Pairwise (Disjoint on fun i : Fin (k + 1) ↦
        (B i ×ˢ B i) ∩ planarWrapStrip L) := by
      intro i₁ i₂ hne
      refine Set.disjoint_left.mpr fun p hp1 hp2 ↦ ?_
      exact Set.disjoint_left.mp (hB_disj hne) hp1.1.1 hp2.1.1
    have hsub_D2 : (⋃ i ∈ (Finset.univ : Finset (Fin (k + 1))),
        ((B i ×ˢ B i) ∩ planarWrapStrip L)) ⊆ planarWrapStrip L :=
      iUnion₂_subset fun _ _ ↦ inter_subset_right
    calc
      ∑ i : Fin (k + 1), volume.real ((B i ×ˢ B i) ∩ planarWrapStrip L)
          = volume.real (⋃ i ∈ (Finset.univ : Finset (Fin (k + 1))),
              ((B i ×ˢ B i) ∩ planarWrapStrip L)) := by
            simp only [measureReal_def]
            rw [← ENNReal.toReal_sum (fun i _ ↦ hterm_fin i),
              ← measure_biUnion_finset (fun _ _ _ _ hij ↦ hterm_disj hij)
                (fun i _ ↦ hterm_meas i)]
      _ ≤ volume.real (planarWrapStrip L) := measureReal_mono (h₂ := hfin_D2) hsub_D2
      _ = 1 / 2 := volume_planarWrapStrip hL_ge1
  have hD1_each : ∀ i : Fin (k + 1),
      volume.real ((B i ×ˢ B i) ∩ planarMainStrip L) ≤
        ((A i).card : ℝ) / (2 * (m : ℝ) ^ 2) +
          (closePairCount m (A i) : ℝ) / (m : ℝ) ^ 2 := by
    intro i
    let pairSet : Finset (ℤ × ℤ) := A i ×ˢ A i
    let cell : ℤ × ℤ → Set (ℝ × ℝ) := fun p ↦ (I p.1 ×ˢ I p.2) ∩ planarMainStrip L
    have hcell_eq : (B i ×ˢ B i) ∩ planarMainStrip L = ⋃ p ∈ pairSet, cell p := by
      ext ⟨u, v⟩
      simp only [B, pairSet, cell, mem_inter_iff, mem_prod, mem_iUnion, Finset.mem_product,
        exists_prop, Prod.exists]
      constructor
      · rintro ⟨⟨⟨x, hxA, hux⟩, ⟨y, hyA, hvy⟩⟩, hD1⟩
        exact ⟨x, y, ⟨hxA, hyA⟩, ⟨hux, hvy⟩, hD1⟩
      · rintro ⟨x, y, ⟨hxA, hyA⟩, ⟨hux, hvy⟩, hD1⟩
        exact ⟨⟨⟨x, hxA, hux⟩, ⟨y, hyA, hvy⟩⟩, hD1⟩
    have hcell_meas : ∀ p : ℤ × ℤ, MeasurableSet (cell p) := fun _ ↦
      (measurableSet_Ico.prod measurableSet_Ico).inter (measurableSet_planarMainStrip L)
    have hcell_fin : ∀ p : ℤ × ℤ, volume (cell p) ≠ ⊤ := fun p ↦ by
      refine measure_ne_top_of_subset inter_subset_left ?_
      change (volume.prod volume) _ ≠ ⊤
      rw [Measure.prod_prod]
      exact ENNReal.mul_ne_top measure_Ico_lt_top.ne measure_Ico_lt_top.ne
    have hcell_disj : (pairSet : Set (ℤ × ℤ)).PairwiseDisjoint cell := by
      rintro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ hne
      refine Set.disjoint_left.mpr fun ⟨u, v⟩ hp1 hp2 ↦ ?_
      by_cases hx : x₁ = x₂
      · have hy : y₁ ≠ y₂ := fun hy ↦ hne (Prod.ext hx hy)
        exact Set.disjoint_left.mp (hI_disj hy) hp1.1.2 hp2.1.2
      · exact Set.disjoint_left.mp (hI_disj hx) hp1.1.1 hp2.1.1
    have hvol_expand : volume.real ((B i ×ˢ B i) ∩ planarMainStrip L) =
        ∑ p ∈ pairSet, volume.real (cell p) := by
      rw [hcell_eq]
      simp only [measureReal_def]
      rw [← ENNReal.toReal_sum (fun p _ ↦ hcell_fin p),
        ← measure_biUnion_finset hcell_disj (fun p _ ↦ hcell_meas p)]
    let bound : ℤ × ℤ → ℝ := fun p ↦
      if p.2 < p.1 ∨ p.1 + (m : ℤ) < p.2 then 0
      else if p.1 = p.2 then 1 / (2 * (m : ℝ) ^ 2)
      else 1 / (m : ℝ) ^ 2
    have hbound_sum : ∑ p ∈ pairSet, bound p =
        ((A i).card : ℝ) / (2 * (m : ℝ) ^ 2) + (closePairCount m (A i) : ℝ) / (m : ℝ) ^ 2 := by
      have hsplit : ∀ p : ℤ × ℤ, bound p =
          (if p.1 = p.2 then 1 / (2 * (m : ℝ) ^ 2) else 0) +
          (if p.1 < p.2 ∧ p.2 ≤ p.1 + (m : ℤ) then 1 / (m : ℝ) ^ 2 else 0) := by
        intro ⟨x, y⟩
        dsimp only [bound]
        by_cases h1 : y < x <;> by_cases h2 : x + (m : ℤ) < y <;> by_cases h3 : x = y <;>
          simp [h1, h2, h3] <;> omega
      simp_rw [hsplit, Finset.sum_add_distrib]
      congr 1
      · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
        congr 1
        have hdiag_card : (pairSet.filter fun p : ℤ × ℤ ↦ p.1 = p.2).card = (A i).card := by
          refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
          · intro ⟨x, y⟩ hp
            exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
          · intro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ (h : x₁ = x₂)
            have h1 := (Finset.mem_filter.mp hp₁).2
            have h2 := (Finset.mem_filter.mp hp₂).2
            ext <;> dsimp at h ⊢ <;> omega
          · intro x hx
            exact ⟨(x, x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hx⟩, rfl⟩, rfl⟩
        exact_mod_cast hdiag_card
      · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div, closePairCount_def]
    rw [hvol_expand, ← hbound_sum]
    exact Finset.sum_le_sum fun p _ ↦
      volume_real_unitSubInterval_prod_inter_planarMainStrip_le m hm p.1 p.2
  have hcard_sum : ∑ i : Fin (k + 1), ((A i).card : ℝ) = (n : ℝ) := by
    have hnat : ∑ i : Fin (k + 1), (A i).card = n := by
      rw [← Finset.card_biUnion (fun i _ j _ hij ↦ hA_part.1 hij), hA_part.2, Int.card_Icc]
      omega
    exact_mod_cast hnat
  have hclose_sum :
      ∑ i : Fin (k + 1), (closePairCount m (A i) : ℝ) = (minClosePairs k m n : ℝ) := by
    exact_mod_cast hA_sum
  have hD1_total : ∑ i : Fin (k + 1), volume.real ((B i ×ˢ B i) ∩ planarMainStrip L) ≤
      (n : ℝ) / (2 * (m : ℝ) ^ 2) + (minClosePairs k m n : ℝ) / (m : ℝ) ^ 2 := by
    calc
      ∑ i : Fin (k + 1), volume.real ((B i ×ˢ B i) ∩ planarMainStrip L)
          ≤ ∑ i : Fin (k + 1),
              (((A i).card : ℝ) / (2 * (m : ℝ) ^ 2) +
                (closePairCount m (A i) : ℝ) / (m : ℝ) ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ hD1_each i
      _ = (∑ i : Fin (k + 1), ((A i).card : ℝ)) / (2 * (m : ℝ) ^ 2) +
            (∑ i : Fin (k + 1), (closePairCount m (A i) : ℝ)) / (m : ℝ) ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div]
      _ = (n : ℝ) / (2 * (m : ℝ) ^ 2) + (minClosePairs k m n : ℝ) / (m : ℝ) ^ 2 := by
            rw [hcard_sum, hclose_sum]
  have hphi_upper : ∑ i : Fin (k + 1), smallDiffMeasure (C i) ≤
      (n : ℝ) / (2 * (m : ℝ) ^ 2) + (minClosePairs k m n : ℝ) / (m : ℝ) ^ 2 + 1 / 2 := by
    have heach_phi : ∀ i : Fin (k + 1), smallDiffMeasure (C i) ≤
        volume.real ((B i ×ˢ B i) ∩ planarMainStrip L) +
          volume.real ((B i ×ˢ B i) ∩ planarWrapStrip L) := fun i ↦ by
      rw [smallDiffMeasure_coe_image_Ico_eq hL_ge1 (hB_meas i) (hB_sub i),
        inter_union_distrib_left]
      exact measureReal_union_le _ _
    calc
      ∑ i : Fin (k + 1), smallDiffMeasure (C i)
          ≤ ∑ i : Fin (k + 1), (volume.real ((B i ×ˢ B i) ∩ planarMainStrip L) +
              volume.real ((B i ×ˢ B i) ∩ planarWrapStrip L)) :=
            Finset.sum_le_sum fun i _ ↦ heach_phi i
      _ = (∑ i : Fin (k + 1), volume.real ((B i ×ˢ B i) ∩ planarMainStrip L)) +
            (∑ i : Fin (k + 1), volume.real ((B i ×ˢ B i) ∩ planarWrapStrip L)) :=
            Finset.sum_add_distrib
      _ ≤ (n : ℝ) / (2 * (m : ℝ) ^ 2) + (minClosePairs k m n : ℝ) / (m : ℝ) ^ 2 + 1 / 2 := by
            linarith [hD1_total, hD2_sum]
  have hcombined : (√((k : ℝ) ^ 2 + 1) - (k : ℝ)) * L ≤
      (n : ℝ) / (2 * (m : ℝ) ^ 2) + (minClosePairs k m n : ℝ) / (m : ℝ) ^ 2 + 1 / 2 :=
    hthm1.trans hphi_upper
  have hmul := mul_le_mul_of_nonneg_right hcombined (sq_nonneg (m : ℝ))
  have hLHS : (√((k : ℝ) ^ 2 + 1) - (k : ℝ)) * L * (m : ℝ) ^ 2 =
      (√((k : ℝ) ^ 2 + 1) - (k : ℝ)) * (m : ℝ) * (n : ℝ) := by
    dsimp only [L]
    field_simp [hm_pos.ne']
  have hRHS : ((n : ℝ) / (2 * (m : ℝ) ^ 2) + (minClosePairs k m n : ℝ) / (m : ℝ) ^ 2 + 1 / 2) *
      (m : ℝ) ^ 2 = (n : ℝ) / 2 + (minClosePairs k m n : ℝ) + (m : ℝ) ^ 2 / 2 := by
    field_simp [hm_pos.ne']
  rw [hLHS, hRHS] at hmul
  linarith

/-! ### Asymptotic lower bound and Equation (4.2) -/

/-- Lower bound on the asymptotic small-difference rate (`main.tex:1359`): for all
$k \in \mathbb{N}$ and $m \ge 1$,
$$\alpha(k, m) \ge (\sqrt{k^2 + 1} - k)m - \frac{1}{2}.$$ -/
theorem le_asympClosePairRate (k : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (√((k : ℝ) ^ 2 + 1) - (k : ℝ)) * (m : ℝ) - 1 / 2 ≤ asympClosePairRate k m := by
  let c : ℝ := (√((k : ℝ) ^ 2 + 1) - (k : ℝ)) * (m : ℝ) - 1 / 2
  have hinv :
      Filter.Tendsto (fun n : ℕ ↦ ((m : ℝ) ^ 2 / 2) * ((n : ℝ))⁻¹)
        Filter.atTop (nhds 0) := by
    have h0 : ((m : ℝ) ^ 2 / 2) * (0 : ℝ) = 0 := mul_zero _
    rw [← h0]
    exact (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul _
  have hleft : Filter.Tendsto (fun n : ℕ ↦ c - ((m : ℝ) ^ 2 / 2) * ((n : ℝ))⁻¹)
      Filter.atTop (nhds c) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hinv
  refine le_of_tendsto_of_tendsto hleft (tendsto_minClosePairs_div k m) ?_
  filter_upwards [Filter.eventually_ge_atTop m] with n hmn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hm hmn)
  have h3 := le_minClosePairs k hm hmn
  rw [le_div_iff₀ hn_pos]
  have hmul : (c - ((m : ℝ) ^ 2 / 2) * ((n : ℝ))⁻¹) * (n : ℝ) =
      c * (n : ℝ) - (m : ℝ) ^ 2 / 2 := by
    have : ((n : ℝ))⁻¹ * (n : ℝ) = 1 := inv_mul_cancel₀ hn_pos.ne'
    calc
      (c - ((m : ℝ) ^ 2 / 2) * ((n : ℝ))⁻¹) * (n : ℝ)
          = c * (n : ℝ) - ((m : ℝ) ^ 2 / 2) * (((n : ℝ))⁻¹ * (n : ℝ)) := by ring
      _ = c * (n : ℝ) - (m : ℝ) ^ 2 / 2 := by rw [this, mul_one]
  rw [hmul]
  exact h3

private lemma isBoundedUnder_ge_asympClosePairRate_div (k : ℕ) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun m : ℕ ↦ asympClosePairRate k m / (m : ℝ)) :=
  ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun m ↦
    div_nonneg (asympClosePairRate_nonneg k m) (Nat.cast_nonneg m))⟩

/-- Asymptotic $\liminf$ lower bound (`main.tex:1362–1366`):
$$\liminf_{m \to \infty} \frac{\alpha(k, m)}{m} \ge \sqrt{k^2 + 1} - k.$$ -/
theorem le_liminf_asympClosePairRate_div (k : ℕ) :
    √((k : ℝ) ^ 2 + 1) - (k : ℝ) ≤
      Filter.liminf (fun m : ℕ ↦ asympClosePairRate k m / (m : ℝ)) Filter.atTop := by
  let L : ℝ := √((k : ℝ) ^ 2 + 1) - (k : ℝ)
  have hinv :
      Filter.Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) * ((m : ℝ))⁻¹) Filter.atTop (nhds 0) := by
    have h0 : (1 / 2 : ℝ) * (0 : ℝ) = 0 := mul_zero _
    rw [← h0]
    exact (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul _
  have htend :
      Filter.Tendsto (fun m : ℕ ↦ L - (1 / 2 : ℝ) * ((m : ℝ))⁻¹) Filter.atTop (nhds L) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hinv
  have hev_le : ∀ᶠ m : ℕ in Filter.atTop,
      L - (1 / 2 : ℝ) * ((m : ℝ))⁻¹ ≤ asympClosePairRate k m / (m : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hrate := le_asympClosePairRate k hm
    rw [le_div_iff₀ hm_pos]
    have hmul : (L - (1 / 2 : ℝ) * ((m : ℝ))⁻¹) * (m : ℝ) = L * (m : ℝ) - 1 / 2 := by
      have : ((m : ℝ))⁻¹ * (m : ℝ) = 1 := inv_mul_cancel₀ hm_pos.ne'
      calc
        (L - (1 / 2 : ℝ) * ((m : ℝ))⁻¹) * (m : ℝ)
            = L * (m : ℝ) - (1 / 2 : ℝ) * (((m : ℝ))⁻¹ * (m : ℝ)) := by ring
        _ = L * (m : ℝ) - 1 / 2 := by rw [this, mul_one]
    rw [hmul]
    exact hrate
  change L ≤ Filter.liminf (fun m : ℕ ↦ asympClosePairRate k m / (m : ℝ)) Filter.atTop
  rw [← htend.liminf_eq]
  exact Filter.liminf_le_liminf hev_le htend.isBoundedUnder_ge
    (isBoundedUnder_asympClosePairRate_div k).isCoboundedUnder_ge

/-- Equation `(4.2)` (`\label{eq:4141}`, `main.tex:1341–1345`): for every integer $k \ge 0$,
$$\lim_{m \to \infty} \frac{\alpha(k, m)}{m} = \sqrt{k^2 + 1} - k.$$ -/
theorem tendsto_asympClosePairRate_div (k : ℕ) :
    Filter.Tendsto (fun m : ℕ ↦ asympClosePairRate k m / (m : ℝ))
      Filter.atTop (nhds (√((k : ℝ) ^ 2 + 1) - (k : ℝ))) := by
  have := isBoundedUnder_asympClosePairRate_div k
  have := isBoundedUnder_ge_asympClosePairRate_div k
  have hle_lim : Filter.liminf (fun m : ℕ ↦ asympClosePairRate k m / (m : ℝ)) Filter.atTop ≤
      Filter.limsup (fun m : ℕ ↦ asympClosePairRate k m / (m : ℝ)) Filter.atTop :=
    Filter.liminf_le_limsup
  refine tendsto_of_liminf_eq_limsup ?_ ?_
  · exact le_antisymm (hle_lim.trans (limsup_asympClosePairRate_div_le k))
      (le_liminf_asympClosePairRate_div k)
  · exact le_antisymm (limsup_asympClosePairRate_div_le k)
      ((le_liminf_asympClosePairRate_div k).trans hle_lim)

end Papers.arxiv_2410_23868
