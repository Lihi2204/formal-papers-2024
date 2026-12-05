module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sebastian Allmeier and Nicolas Gast,
"Accuracy of the Graphon Mean Field Approximation for Interacting Particle Systems",
arXiv:2405.08623 (v1), https://arxiv.org/abs/2405.08623v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2405_08623/README.md.
-/

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Integral.Indicator

/-!
# Graphon Hilbert Spaces and Uniform Step Representations

Foundational Hilbert-space carriers on `(0, 1]` and uniform step embeddings of vectors, discrete
particle-state arrays, and matrices for Allmeier and Gast (`arXiv:2405.08623v1`).

## Main declarations

- **Hilbert spaces on `(0, 1]`**: `unitIocMeasure`, `UnitIocL2`, `GraphonStateL2`, `toUnitIocL2`,
  `norm_sq_graphonStateL2`, `inner_graphonStateL2`, `integral_abs_le_norm_unitIocL2`.
- **Uniform partition cells and step embeddings**: `iocCell`, `gridPoint`, `vecStepFun`,
  `vecStepL2`, `stateStepL2`, `basisStepState`, `matrixStepKernel`, `norm_sq_vecStepL2`,
  `norm_sq_stateStepL2`.

## Source correspondence

- `arXiv:2405.08623v1`, Section 2.4 and Section 2.5:
  `unitIocMeasure`, `UnitIocL2`, `GraphonStateL2`, `iocCell`, `vecStepFun`, `vecStepL2`,
  `stateStepL2`, `basisStepState`, `matrixStepKernel`.
- `arXiv:2405.08623v1`, Section 3.2: `gridPoint`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2405_08623

open Finset Function MeasureTheory Set
open scoped ENNReal NNReal

/-! ### 1. `L²((0, 1])` and `L²((0, 1])^S` Hilbert Spaces -/

/-- Lebesgue measure restricted to the half-open unit interval `(0, 1]`. -/
def unitIocMeasure : Measure ℝ := Measure.restrict volume (Set.Ioc (0 : ℝ) 1)

/-- Definitional unfolding of `unitIocMeasure`. -/
lemma unitIocMeasure_def : unitIocMeasure = Measure.restrict volume (Set.Ioc (0 : ℝ) 1) := rfl

/-- `unitIocMeasure Set.univ` equals `1`. -/
lemma unitIocMeasure_univ : unitIocMeasure Set.univ = 1 := by simp [unitIocMeasure, Real.volume_Ioc]

/-- `unitIocMeasure` is a probability measure on `ℝ` concentrated on `(0, 1]`. -/
instance instIsProbabilityMeasureUnitIocMeasure : IsProbabilityMeasure unitIocMeasure :=
  ⟨unitIocMeasure_univ⟩

/-- Explicit sigma-finiteness instance for `unitIocMeasure`. -/
instance instSigmaFiniteUnitIocMeasure : SigmaFinite unitIocMeasure := inferInstance

/-- The real-valued total mass of `unitIocMeasure` equals `1`. -/
lemma measureReal_unitIocMeasure_univ : unitIocMeasure.real Set.univ = 1 := by simp [Measure.real]

/-- Almost every point under `unitIocMeasure` lies in `(0, 1]`. -/
lemma ae_mem_Ioc_unitIocMeasure : ∀ᵐ u ∂unitIocMeasure, u ∈ Set.Ioc (0 : ℝ) 1 :=
  ae_restrict_mem measurableSet_Ioc

/-- Pointwise properties on `(0, 1]` hold almost everywhere under `unitIocMeasure`. -/
lemma ae_unitIocMeasure_of_forall_mem_Ioc {P : ℝ → Prop}
    (h : ∀ u ∈ Set.Ioc (0 : ℝ) 1, P u) : ∀ᵐ u ∂unitIocMeasure, P u :=
  ae_mem_Ioc_unitIocMeasure.mono h

/-- Integration against `unitIocMeasure` equals set integration over `Set.Ioc 0 1`. -/
lemma integral_unitIocMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    ∫ u, f u ∂unitIocMeasure = ∫ u in Set.Ioc (0 : ℝ) 1, f u := rfl

/-- Set integration over `Set.Ioc 0 1` equals integration against `unitIocMeasure`. -/
lemma setIntegral_Ioc_eq_integral_unitIocMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → E) :
    ∫ u in Set.Ioc (0 : ℝ) 1, f u = ∫ u, f u ∂unitIocMeasure := rfl

/-- The real Hilbert space `L²((0, 1])` with respect to `unitIocMeasure`. -/
abbrev UnitIocL2 : Type := MeasureTheory.Lp ℝ 2 unitIocMeasure

/-- The product Hilbert space `L²((0, 1])^S` of state-indexed `L²((0, 1])` functions. -/
abbrev GraphonStateL2 (S : Type*) : Type _ := PiLp 2 (fun _ : S ↦ UnitIocL2)

/-- Every `f : UnitIocL2` is integrable with respect to `unitIocMeasure`. -/
lemma integrable_unitIocL2 (f : UnitIocL2) : Integrable f unitIocMeasure :=
  (Lp.memLp f).integrable one_le_two

/-- Squared norm identity in `UnitIocL2`. -/
lemma norm_sq_unitIocL2 (f : UnitIocL2) : ‖f‖ ^ 2 = ∫ u, (f u) ^ 2 ∂unitIocMeasure := by
  have h := L2.inner_def (𝕜 := ℝ) f f
  rw [real_inner_self_eq_norm_sq] at h
  exact h.trans (integral_congr_ae (.of_forall fun _ ↦ by simp [sq]))

/-- Inner product identity in `UnitIocL2`. -/
lemma inner_unitIocL2 (f g : UnitIocL2) : inner ℝ f g = ∫ u, f u * g u ∂unitIocMeasure :=
  (L2.inner_def (𝕜 := ℝ) f g).trans (integral_congr_ae (.of_forall fun _ ↦ by simp [mul_comm]))

/-- Squared norm identity in `GraphonStateL2 S` as a state sum of `(0, 1]` integrals. -/
lemma norm_sq_graphonStateL2 {S : Type*} [Fintype S] (x : GraphonStateL2 S) :
    ‖x‖ ^ 2 = ∑ s : S, ∫ u, (x s u) ^ 2 ∂unitIocMeasure := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun s _ ↦ norm_sq_unitIocL2 (x s)

/-- Inner product identity in `GraphonStateL2 S` as a state sum of `(0, 1]` integrals. -/
lemma inner_graphonStateL2 {S : Type*} [Fintype S] (x y : GraphonStateL2 S) :
    inner ℝ x y = ∑ s : S, ∫ u, x s u * y s u ∂unitIocMeasure :=
  Finset.sum_congr rfl fun s _ ↦ inner_unitIocL2 (x s) (y s)

/-- On the probability space `(0, 1]`, the `L¹` norm of `f : UnitIocL2` is at most `‖f‖`. -/
theorem integral_abs_le_norm_unitIocL2 (f : UnitIocL2) :
    ∫ u, |f u| ∂unitIocMeasure ≤ ‖f‖ := by
  have h1 : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 unitIocMeasure := memLp_const 1
  let oneL2 : UnitIocL2 := h1.toLp (fun _ ↦ 1)
  have hone : ‖oneL2‖ = 1 := by
    have hsq : ‖oneL2‖ ^ 2 = 1 := by
      rw [norm_sq_unitIocL2]
      have hsq_ae : (fun u ↦ (oneL2 u) ^ 2) =ᵐ[unitIocMeasure] fun _ ↦ (1 : ℝ) :=
        h1.coeFn_toLp.mono fun u hu ↦ by dsimp only at hu ⊢; rw [hu, one_pow]
      rw [integral_congr_ae hsq_ae, integral_const, measureReal_unitIocMeasure_univ, smul_eq_mul,
        mul_one]
    nlinarith [norm_nonneg oneL2]
  let absf : UnitIocL2 := (Lp.memLp f).abs.toLp (fun u ↦ |f u|)
  have habsf : ‖absf‖ = ‖f‖ := by
    have hsq : ‖absf‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [norm_sq_unitIocL2, norm_sq_unitIocL2]
      refine integral_congr_ae ((Lp.memLp f).abs.coeFn_toLp.mono fun u hu ↦ ?_)
      change (absf u) ^ 2 = (f u) ^ 2
      have hu' : absf u = |f u| := hu
      rw [hu', sq_abs]
    nlinarith [norm_nonneg absf, norm_nonneg f]
  have hint : ∫ u, |f u| ∂unitIocMeasure = inner ℝ absf oneL2 := by
    rw [inner_unitIocL2]
    refine integral_congr_ae ?_
    filter_upwards [(Lp.memLp f).abs.coeFn_toLp, h1.coeFn_toLp] with u hf1 h1u
    have hf1' : absf u = |f u| := hf1
    have h1u' : oneL2 u = 1 := h1u
    rw [hf1', h1u', mul_one]
  rw [hint]
  calc inner ℝ absf oneL2 ≤ |inner ℝ absf oneL2| := le_abs_self _
    _ ≤ ‖absf‖ * ‖oneL2‖ := abs_real_inner_le_norm absf oneL2
    _ = ‖f‖ := by rw [habsf, hone, mul_one]

/-- Construct an element of `UnitIocL2` from an a.e. strongly measurable, a.e. bounded function. -/
def toUnitIocL2 (g : ℝ → ℝ) (hg_meas : AEStronglyMeasurable g unitIocMeasure)
    (C : ℝ) (hg_bdd : ∀ᵐ u ∂unitIocMeasure, ‖g u‖ ≤ C) : UnitIocL2 :=
  (MemLp.of_bound hg_meas C hg_bdd).toLp g

/-- Definitional unfolding of `toUnitIocL2`. -/
lemma toUnitIocL2_def (g : ℝ → ℝ) (hg_meas : AEStronglyMeasurable g unitIocMeasure)
    (C : ℝ) (hg_bdd : ∀ᵐ u ∂unitIocMeasure, ‖g u‖ ≤ C) :
    toUnitIocL2 g hg_meas C hg_bdd = (MemLp.of_bound hg_meas C hg_bdd).toLp g := rfl

@[simp]
lemma coeFn_toUnitIocL2 (g : ℝ → ℝ) (hg_meas : AEStronglyMeasurable g unitIocMeasure)
    (C : ℝ) (hg_bdd : ∀ᵐ u ∂unitIocMeasure, ‖g u‖ ≤ C) :
    (toUnitIocL2 g hg_meas C hg_bdd : ℝ → ℝ) =ᵐ[unitIocMeasure] g :=
  (MemLp.of_bound hg_meas C hg_bdd).coeFn_toLp

lemma toUnitIocL2_eq_iff (g : ℝ → ℝ) (hg_meas : AEStronglyMeasurable g unitIocMeasure)
    (C : ℝ) (hg_bdd : ∀ᵐ u ∂unitIocMeasure, ‖g u‖ ≤ C) (f : UnitIocL2) :
    toUnitIocL2 g hg_meas C hg_bdd = f ↔ g =ᵐ[unitIocMeasure] f := by
  rw [Lp.ext_iff]
  exact ⟨fun h ↦ (coeFn_toUnitIocL2 g hg_meas C hg_bdd).symm.trans h,
    fun h ↦ (coeFn_toUnitIocL2 g hg_meas C hg_bdd).trans h⟩

/-- Norm bound for `toUnitIocL2` on the probability space `(0, 1]`. -/
theorem norm_toUnitIocL2_le (g : ℝ → ℝ) (hg_meas : AEStronglyMeasurable g unitIocMeasure)
    (C : ℝ) (hg_bdd : ∀ᵐ u ∂unitIocMeasure, ‖g u‖ ≤ C) :
    ‖toUnitIocL2 g hg_meas C hg_bdd‖ ≤ C := by
  have hC : 0 ≤ C := by rcases hg_bdd.exists with ⟨u, hu⟩; exact (norm_nonneg (g u)).trans hu
  have hsq : ‖toUnitIocL2 g hg_meas C hg_bdd‖ ^ 2 ≤ C ^ 2 := by
    rw [norm_sq_unitIocL2]
    have hae : ∀ᵐ u ∂unitIocMeasure, (toUnitIocL2 g hg_meas C hg_bdd u) ^ 2 ≤ C ^ 2 := by
      filter_upwards [coeFn_toUnitIocL2 g hg_meas C hg_bdd, hg_bdd] with u hu hgu
      rw [hu]; rw [Real.norm_eq_abs] at hgu
      exact sq_le_sq.mpr (by rwa [abs_of_nonneg hC])
    calc ∫ u, (toUnitIocL2 g hg_meas C hg_bdd u) ^ 2 ∂unitIocMeasure
        ≤ ∫ _, C ^ 2 ∂unitIocMeasure :=
          integral_mono_ae ((Lp.memLp _).integrable_sq) (integrable_const _) hae
      _ = C ^ 2 := by simp
  nlinarith [norm_nonneg (toUnitIocL2 g hg_meas C hg_bdd)]

/-! ### 2. Uniform `(0, 1]` Partition Cells and Step Embeddings -/

/-- The `k`-th uniform half-open cell `((k : ℝ) / N, ((k + 1 : ℕ) : ℝ) / N]` of `(0, 1]`. -/
def iocCell (N : ℕ) (k : Fin N) : Set ℝ :=
  Set.Ioc ((k.1 : ℝ) / (N : ℝ)) (((k.1 + 1 : ℕ) : ℝ) / (N : ℝ))

/-- Definitional unfolding of `iocCell`. -/
lemma iocCell_def (N : ℕ) (k : Fin N) :
    iocCell N k = Set.Ioc ((k.1 : ℝ) / (N : ℝ)) (((k.1 + 1 : ℕ) : ℝ) / (N : ℝ)) := rfl

@[simp, grind =]
lemma mem_iocCell {N : ℕ} {k : Fin N} {u : ℝ} :
    u ∈ iocCell N k ↔ (k.1 : ℝ) / (N : ℝ) < u ∧ u ≤ ((k.1 + 1 : ℕ) : ℝ) / (N : ℝ) := Iff.rfl

/-- Right endpoint `((k + 1 : ℕ) : ℝ) / N` of the `k`-th uniform cell `iocCell N k`. -/
def gridPoint (N : ℕ) (k : Fin N) : ℝ := ((k.1 + 1 : ℕ) : ℝ) / (N : ℝ)

/-- Definitional unfolding of `gridPoint`. -/
lemma gridPoint_def (N : ℕ) (k : Fin N) : gridPoint N k = ((k.1 + 1 : ℕ) : ℝ) / (N : ℝ) := rfl

/-- Every uniform cell `iocCell N k` is Borel measurable. -/
@[measurability]
lemma measurableSet_iocCell (N : ℕ) (k : Fin N) : MeasurableSet (iocCell N k) := measurableSet_Ioc

/-- Every uniform cell `iocCell N k` is contained in `(0, 1]`. -/
lemma iocCell_subset_Ioc {N : ℕ} (k : Fin N) : iocCell N k ⊆ Set.Ioc (0 : ℝ) 1 := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr k.pos
  intro u ⟨hu1, hu2⟩
  refine ⟨(div_nonneg (Nat.cast_nonneg k.1) hN.le).trans_lt hu1, hu2.trans ?_⟩
  rw [div_le_one hN]; exact_mod_cast Nat.succ_le_of_lt k.2

/-- Distinct uniform cells `iocCell N k` and `iocCell N l` are disjoint. -/
lemma disjoint_iocCell {N : ℕ} {k l : Fin N} (hkl : k ≠ l) :
    Disjoint (iocCell N k) (iocCell N l) := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr k.pos
  rw [Set.disjoint_left]
  intro u ⟨huk1, huk2⟩ ⟨hul1, hul2⟩
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hkl) with hlt | hgt
  · have hle : (((k.1 + 1 : ℕ) : ℝ) / (N : ℝ)) ≤ (l.1 : ℝ) / (N : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hN.le
    exact (huk2.trans hle).not_gt hul1
  · have hle : (((l.1 + 1 : ℕ) : ℝ) / (N : ℝ)) ≤ (k.1 : ℝ) / (N : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hgt) hN.le
    exact (hul2.trans hle).not_gt huk1

/-- The family of uniform cells `iocCell N` is pairwise disjoint. -/
theorem pairwiseDisjoint_iocCell (N : ℕ) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin N)) (iocCell N) :=
  fun _ _ _ _ hkl ↦ disjoint_iocCell hkl

/-- A point `u` can belong to at most one cell `iocCell N k`. -/
lemma eq_of_mem_iocCell {N : ℕ} {k l : Fin N} {u : ℝ}
    (hk : u ∈ iocCell N k) (hl : u ∈ iocCell N l) : k = l := by
  by_contra hne; exact Set.disjoint_left.mp (disjoint_iocCell hne) hk hl

/-- For `0 < N`, the uniform cells `iocCell N k` partition `Set.Ioc 0 1`. -/
theorem iUnion_iocCell {N : ℕ} (hN : 0 < N) : (⋃ k : Fin N, iocCell N k) = Set.Ioc (0 : ℝ) 1 := by
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  ext u; simp only [Set.mem_iUnion]
  refine ⟨fun ⟨k, hk⟩ ↦ iocCell_subset_Ioc k hk, fun ⟨hu0, hu1⟩ ↦ ?_⟩
  have hpos : 0 < ⌈u * (N : ℝ)⌉₊ := Nat.ceil_pos.mpr (mul_pos hu0 hNr)
  have hle : ⌈u * (N : ℝ)⌉₊ ≤ N := Nat.ceil_le.mpr (by nlinarith)
  refine ⟨⟨⌈u * (N : ℝ)⌉₊ - 1, (Nat.sub_lt_self zero_lt_one hpos).trans_le hle⟩, ?_⟩
  rw [mem_iocCell]; dsimp only
  have hadd : ⌈u * (N : ℝ)⌉₊ - 1 + 1 = ⌈u * (N : ℝ)⌉₊ := Nat.sub_add_cancel hpos
  rw [hadd, div_lt_iff₀ hNr, le_div_iff₀ hNr]
  exact ⟨Nat.lt_ceil.mp (Nat.sub_lt hpos zero_lt_one), Nat.le_ceil (u * (N : ℝ))⟩

/-- Every `u ∈ (0, 1]` belongs to some cell `iocCell N k` when `0 < N`. -/
lemma exists_mem_iocCell {N : ℕ} (hN : 0 < N) {u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ k : Fin N, u ∈ iocCell N k := by
  rwa [← iUnion_iocCell hN, Set.mem_iUnion] at hu

/-- The grid point `gridPoint N k` belongs to `iocCell N k`. -/
theorem gridPoint_mem_iocCell {N : ℕ} (k : Fin N) : gridPoint N k ∈ iocCell N k := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr k.pos
  exact ⟨div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self k.1) hN, le_rfl⟩

/-- The grid point `gridPoint N k` belongs to `(0, 1]`. -/
theorem gridPoint_mem_Ioc {N : ℕ} (k : Fin N) : gridPoint N k ∈ Set.Ioc (0 : ℝ) 1 :=
  iocCell_subset_Ioc k (gridPoint_mem_iocCell k)

/-- Any two points in the same cell `iocCell N k` are at distance at most `N⁻¹`. -/
lemma abs_sub_le_of_mem_iocCell {N : ℕ} {k : Fin N} {u u' : ℝ}
    (hu : u ∈ iocCell N k) (hu' : u' ∈ iocCell N k) : |u - u'| ≤ (N : ℝ)⁻¹ := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr k.pos
  have hw : (((k.1 + 1 : ℕ) : ℝ) / (N : ℝ)) - ((k.1 : ℝ) / (N : ℝ)) = (N : ℝ)⁻¹ := by
    push_cast; field_simp [hN.ne']; ring
  rw [abs_sub_le_iff]; exact ⟨by linarith [hu.2, hu'.1, hw], by linarith [hu'.2, hu.1, hw]⟩

/-- Any `u ∈ iocCell N k` is within `N⁻¹` of `gridPoint N k`. -/
lemma abs_sub_gridPoint_le_of_mem_iocCell {N : ℕ} {k : Fin N} {u : ℝ} (hu : u ∈ iocCell N k) :
    |u - gridPoint N k| ≤ (N : ℝ)⁻¹ :=
  abs_sub_le_of_mem_iocCell hu (gridPoint_mem_iocCell k)

/-- Every uniform cell `iocCell N k` has `unitIocMeasure` equal to `ENNReal.ofReal N⁻¹`. -/
@[simp, grind =]
theorem volume_iocCell {N : ℕ} (k : Fin N) :
    unitIocMeasure (iocCell N k) = ENNReal.ofReal (N : ℝ)⁻¹ := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr k.pos
  rw [unitIocMeasure, Measure.restrict_apply (measurableSet_iocCell N k),
    Set.inter_eq_left.mpr (iocCell_subset_Ioc k), iocCell, Real.volume_Ioc]
  congr 1; push_cast; field_simp [hN.ne']; ring

/-- Every uniform cell `iocCell N k` has real measure `N⁻¹` under `unitIocMeasure`. -/
@[simp, grind =]
theorem measureReal_iocCell {N : ℕ} (k : Fin N) :
    unitIocMeasure.real (iocCell N k) = (N : ℝ)⁻¹ := by
  rw [Measure.real, volume_iocCell, ENNReal.toReal_ofReal (inv_nonneg.mpr (Nat.cast_nonneg N))]

/-- Piecewise-constant step function on `(0, 1]` associated with a vector `v : Fin N → ℝ`. -/
def vecStepFun {N : ℕ} (v : Fin N → ℝ) (u : ℝ) : ℝ :=
  ∑ k : Fin N, (iocCell N k).indicator (fun _ ↦ v k) u

/-- Definitional unfolding of `vecStepFun`. -/
lemma vecStepFun_def {N : ℕ} (v : Fin N → ℝ) (u : ℝ) :
    vecStepFun v u = ∑ k : Fin N, (iocCell N k).indicator (fun _ ↦ v k) u := rfl

/-- On `iocCell N k`, `vecStepFun v` takes the constant value `v k`. -/
theorem vecStepFun_apply_of_mem {N : ℕ} (v : Fin N → ℝ) {k : Fin N} {u : ℝ}
    (hu : u ∈ iocCell N k) : vecStepFun v u = v k := by
  rw [vecStepFun, Finset.sum_eq_single k]
  · exact Set.indicator_of_mem hu _
  · intro k' _ hk'; exact Set.indicator_of_notMem (fun hu' ↦ hk' (eq_of_mem_iocCell hu' hu)) _
  · intro hk; exact absurd (Finset.mem_univ k) hk

@[simp, grind =]
lemma vecStepFun_gridPoint {N : ℕ} (v : Fin N → ℝ) (k : Fin N) :
    vecStepFun v (gridPoint N k) = v k :=
  vecStepFun_apply_of_mem v (gridPoint_mem_iocCell k)

@[simp]
lemma vecStepFun_zero {N : ℕ} : vecStepFun (0 : Fin N → ℝ) = 0 := by ext u; simp [vecStepFun]

lemma vecStepFun_add {N : ℕ} (v w : Fin N → ℝ) (u : ℝ) :
    vecStepFun (v + w) u = vecStepFun v u + vecStepFun w u := by
  simp only [vecStepFun, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by by_cases hu : u ∈ iocCell N k <;> simp [hu]

lemma vecStepFun_sub {N : ℕ} (v w : Fin N → ℝ) (u : ℝ) :
    vecStepFun (v - w) u = vecStepFun v u - vecStepFun w u := by
  simp only [vecStepFun, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by by_cases hu : u ∈ iocCell N k <;> simp [hu]

lemma vecStepFun_neg {N : ℕ} (v : Fin N → ℝ) (u : ℝ) :
    vecStepFun (-v) u = -vecStepFun v u := by
  simp only [vecStepFun, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by by_cases hu : u ∈ iocCell N k <;> simp [hu]

lemma vecStepFun_smul {N : ℕ} (c : ℝ) (v : Fin N → ℝ) (u : ℝ) :
    vecStepFun (c • v) u = c * vecStepFun v u := by
  simp only [vecStepFun, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by by_cases hu : u ∈ iocCell N k <;> simp [hu]

lemma vecStepFun_mul {N : ℕ} (v w : Fin N → ℝ) (u : ℝ) :
    vecStepFun v u * vecStepFun w u = vecStepFun (fun k ↦ v k * w k) u := by
  by_cases hex : ∃ k : Fin N, u ∈ iocCell N k
  · rcases hex with ⟨k, hk⟩
    rw [vecStepFun_apply_of_mem v hk, vecStepFun_apply_of_mem w hk, vecStepFun_apply_of_mem _ hk]
  · push Not at hex; simp [vecStepFun, hex]

/-- `vecStepFun v` is Borel measurable. -/
@[fun_prop]
lemma measurable_vecStepFun {N : ℕ} (v : Fin N → ℝ) : Measurable (vecStepFun v) :=
  Finset.measurable_sum Finset.univ fun k _ ↦ measurable_const.indicator (measurableSet_iocCell N k)

/-- Pointwise bound on `|vecStepFun v u|`. -/
lemma abs_vecStepFun_le {N : ℕ} (v : Fin N → ℝ) (u : ℝ) :
    |vecStepFun v u| ≤ ∑ k : Fin N, |v k| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  by_cases hu : u ∈ iocCell N k <;> simp [hu]

/-- Set integral of `vecStepFun v` over `(0, 1]`. -/
@[simp, grind =]
theorem integral_vecStepFun {N : ℕ} (v : Fin N → ℝ) :
    ∫ u in Set.Ioc (0 : ℝ) 1, vecStepFun v u = (N : ℝ)⁻¹ * ∑ k : Fin N, v k := by
  rw [setIntegral_Ioc_eq_integral_unitIocMeasure]
  simp_rw [vecStepFun]
  rw [integral_finsetSum Finset.univ fun k _ ↦
    (integrable_const (v k)).indicator (measurableSet_iocCell N k)]
  simp only [integral_indicator_const _ (measurableSet_iocCell _ _), measureReal_iocCell,
    smul_eq_mul, ← Finset.mul_sum]

@[simp, grind =]
lemma integral_unitIocMeasure_vecStepFun {N : ℕ} (v : Fin N → ℝ) :
    ∫ u, vecStepFun v u ∂unitIocMeasure = (N : ℝ)⁻¹ * ∑ k : Fin N, v k :=
  integral_vecStepFun v

/-- `UnitIocL2` class of the step function `vecStepFun v`. -/
def vecStepL2 {N : ℕ} (v : Fin N → ℝ) : UnitIocL2 :=
  toUnitIocL2 (vecStepFun v) (measurable_vecStepFun v).aestronglyMeasurable
    (∑ k : Fin N, |v k|)
    (Filter.Eventually.of_forall fun u ↦ by
      simpa only [Real.norm_eq_abs] using abs_vecStepFun_le v u)

/-- Definitional unfolding of `vecStepL2`. -/
lemma vecStepL2_def {N : ℕ} (v : Fin N → ℝ) :
    vecStepL2 v = toUnitIocL2 (vecStepFun v) (measurable_vecStepFun v).aestronglyMeasurable
      (∑ k : Fin N, |v k|)
      (Filter.Eventually.of_forall fun u ↦ by
        simpa only [Real.norm_eq_abs] using abs_vecStepFun_le v u) := rfl

@[simp]
lemma coeFn_vecStepL2 {N : ℕ} (v : Fin N → ℝ) :
    (vecStepL2 v : ℝ → ℝ) =ᵐ[unitIocMeasure] vecStepFun v := coeFn_toUnitIocL2 _ _ _ _

@[simp]
lemma vecStepL2_zero {N : ℕ} : vecStepL2 (0 : Fin N → ℝ) = 0 := by
  rw [vecStepL2_def, toUnitIocL2_eq_iff]
  have hzero : vecStepFun (0 : Fin N → ℝ) =ᵐ[unitIocMeasure] fun _ ↦ (0 : ℝ) :=
    Filter.Eventually.of_forall fun u ↦ by simp
  exact hzero.trans (Lp.coeFn_zero ℝ 2 unitIocMeasure).symm

@[simp]
theorem vecStepL2_add {N : ℕ} (v w : Fin N → ℝ) :
    vecStepL2 (v + w) = vecStepL2 v + vecStepL2 w := by
  rw [vecStepL2_def, toUnitIocL2_eq_iff]
  filter_upwards [coeFn_vecStepL2 v, coeFn_vecStepL2 w,
    Lp.coeFn_add (vecStepL2 v) (vecStepL2 w)] with u hv hw hadd
  rw [hadd, Pi.add_apply, hv, hw, vecStepFun_add]

@[simp]
theorem vecStepL2_sub {N : ℕ} (v w : Fin N → ℝ) :
    vecStepL2 (v - w) = vecStepL2 v - vecStepL2 w := by
  rw [vecStepL2_def, toUnitIocL2_eq_iff]
  filter_upwards [coeFn_vecStepL2 v, coeFn_vecStepL2 w,
    Lp.coeFn_sub (vecStepL2 v) (vecStepL2 w)] with u hv hw hsub
  rw [hsub, Pi.sub_apply, hv, hw, vecStepFun_sub]

@[simp]
lemma vecStepL2_neg {N : ℕ} (v : Fin N → ℝ) : vecStepL2 (-v) = -vecStepL2 v := by
  rw [vecStepL2_def, toUnitIocL2_eq_iff]
  filter_upwards [coeFn_vecStepL2 v, Lp.coeFn_neg (vecStepL2 v)] with u hv hneg
  rw [hneg, Pi.neg_apply, hv, vecStepFun_neg]

@[simp]
theorem vecStepL2_smul {N : ℕ} (c : ℝ) (v : Fin N → ℝ) :
    vecStepL2 (c • v) = c • vecStepL2 v := by
  rw [vecStepL2_def, toUnitIocL2_eq_iff]
  filter_upwards [coeFn_vecStepL2 v, Lp.coeFn_smul c (vecStepL2 v)] with u hv hsmul
  rw [hsmul, Pi.smul_apply, smul_eq_mul, hv, vecStepFun_smul]

/-- Inner product of two step embeddings `vecStepL2 v` and `vecStepL2 w`. -/
@[simp, grind =]
theorem inner_vecStepL2 {N : ℕ} (v w : Fin N → ℝ) :
    inner ℝ (vecStepL2 v) (vecStepL2 w) = (N : ℝ)⁻¹ * ∑ k : Fin N, v k * w k := by
  rw [inner_unitIocL2]
  have hae : (fun u ↦ vecStepL2 v u * vecStepL2 w u) =ᵐ[unitIocMeasure]
      vecStepFun (fun k ↦ v k * w k) := by
    filter_upwards [coeFn_vecStepL2 v, coeFn_vecStepL2 w] with u hv hw; rw [hv, hw, vecStepFun_mul]
  rw [integral_congr_ae hae, integral_unitIocMeasure_vecStepFun]

/-- Exact squared `L²((0, 1])` norm of `vecStepL2 v`. -/
@[simp, grind =]
theorem norm_sq_vecStepL2 {N : ℕ} (v : Fin N → ℝ) :
    ‖vecStepL2 v‖ ^ 2 = (N : ℝ)⁻¹ * ∑ k : Fin N, (v k) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_vecStepL2]; simp only [sq]

/-- Lift of a discrete particle-state array `X : Fin N → S → ℝ` into `GraphonStateL2 S`. -/
def stateStepL2 {S : Type*} {N : ℕ} (X : Fin N → S → ℝ) : GraphonStateL2 S :=
  WithLp.toLp 2 fun s ↦ vecStepL2 fun k ↦ X k s

/-- Definitional unfolding of `stateStepL2`. -/
lemma stateStepL2_def {S : Type*} {N : ℕ} (X : Fin N → S → ℝ) :
    stateStepL2 X = WithLp.toLp 2 (fun s ↦ vecStepL2 fun k ↦ X k s) := rfl

@[simp, grind =]
lemma stateStepL2_apply {S : Type*} {N : ℕ} (X : Fin N → S → ℝ) (s : S) :
    stateStepL2 X s = vecStepL2 (fun k ↦ X k s) := rfl

@[simp]
lemma stateStepL2_zero {S : Type*} {N : ℕ} :
    stateStepL2 (0 : Fin N → S → ℝ) = 0 := by
  ext s : 1; change vecStepL2 (0 : Fin N → ℝ) = 0; exact vecStepL2_zero

@[simp]
theorem stateStepL2_add {S : Type*} {N : ℕ} (X Y : Fin N → S → ℝ) :
    stateStepL2 (X + Y) = stateStepL2 X + stateStepL2 Y := by
  ext s : 1
  change vecStepL2 ((fun k ↦ X k s) + (fun k ↦ Y k s)) = vecStepL2 _ + vecStepL2 _
  exact vecStepL2_add _ _

@[simp]
theorem stateStepL2_sub {S : Type*} {N : ℕ} (X Y : Fin N → S → ℝ) :
    stateStepL2 (X - Y) = stateStepL2 X - stateStepL2 Y := by
  ext s : 1
  change vecStepL2 ((fun k ↦ X k s) - (fun k ↦ Y k s)) = vecStepL2 _ - vecStepL2 _
  exact vecStepL2_sub _ _

@[simp]
lemma stateStepL2_neg {S : Type*} {N : ℕ} (X : Fin N → S → ℝ) :
    stateStepL2 (-X) = -stateStepL2 X := by
  ext s : 1; change vecStepL2 (-(fun k ↦ X k s)) = -vecStepL2 _; exact vecStepL2_neg _

@[simp]
theorem stateStepL2_smul {S : Type*} {N : ℕ} (c : ℝ) (X : Fin N → S → ℝ) :
    stateStepL2 (c • X) = c • stateStepL2 X := by
  ext s : 1; change vecStepL2 (c • (fun k ↦ X k s)) = c • vecStepL2 _; exact vecStepL2_smul _ _

/-- Exact squared `GraphonStateL2 S` norm of `stateStepL2 X`. -/
@[simp, grind =]
theorem norm_sq_stateStepL2 {S : Type*} [Fintype S] {N : ℕ} (X : Fin N → S → ℝ) :
    ‖stateStepL2 X‖ ^ 2 = (N : ℝ)⁻¹ * ∑ s : S, ∑ k : Fin N, (X k s) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [stateStepL2_apply, norm_sq_vecStepL2, ← Finset.mul_sum]

/-- Standard basis indicator array `e^N_{k, s}` at particle `k` and state `s`. -/
def basisStepState {S : Type*} [DecidableEq S] {N : ℕ} (k : Fin N) (s : S) : Fin N → S → ℝ :=
  fun k' s' ↦ if k' = k ∧ s' = s then 1 else 0

/-- Definitional unfolding of `basisStepState`. -/
lemma basisStepState_def {S : Type*} [DecidableEq S] {N : ℕ} (k : Fin N) (s : S) :
    basisStepState k s = fun k' s' ↦ if k' = k ∧ s' = s then 1 else 0 := rfl

@[simp, grind =]
lemma basisStepState_apply {S : Type*} [DecidableEq S] {N : ℕ} (k k' : Fin N) (s s' : S) :
    basisStepState k s k' s' = if k' = k ∧ s' = s then 1 else 0 := rfl

/-- Squared norm of a single basis step state `basisStepState k s` equals `N⁻¹`. -/
lemma norm_sq_stateStepL2_basisStepState {S : Type*} [Fintype S] [DecidableEq S] {N : ℕ}
    (k : Fin N) (s : S) : ‖stateStepL2 (basisStepState k s)‖ ^ 2 = (N : ℝ)⁻¹ := by
  rw [norm_sq_stateStepL2, Finset.sum_eq_single s]
  · rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'; simp [hk']
    · intro hk; exact absurd (Finset.mem_univ k) hk
  · intro s' _ hs'; simp [hs']
  · intro hs; exact absurd (Finset.mem_univ s) hs

/-- Squared norm of a state-jump difference `e^N_{k, s'} - e^N_{k, s}` is at most `2 / N`. -/
lemma norm_sq_stateStepL2_basisStepState_sub_le {S : Type*} [Fintype S] [DecidableEq S] {N : ℕ}
    (k : Fin N) (s s' : S) :
    ‖stateStepL2 (basisStepState k s' - basisStepState k s)‖ ^ 2 ≤ 2 / (N : ℝ) := by
  by_cases hss : s' = s
  · subst hss; rw [sub_self, stateStepL2_zero, norm_zero, zero_pow two_ne_zero]; positivity
  · rw [norm_sq_stateStepL2]
    have hsum :
        ∑ t : S, ∑ k' : Fin N, ((basisStepState k s' - basisStepState k s) k' t) ^ 2 = 2 := by
      have hk_sum (t : S) :
          ∑ k' : Fin N, ((basisStepState k s' - basisStepState k s) k' t) ^ 2 =
            if t = s' then 1 else if t = s then 1 else 0 := by
        rw [Finset.sum_eq_single k]
        · split_ifs with h1 h2
          · subst h1; simp [hss]
          · subst h2; simp [Ne.symm hss]
          · simp [h1, h2]
        · intro k' _ hk'; simp [hk']
        · intro hk; exact absurd (Finset.mem_univ k) hk
      simp_rw [hk_sum]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s')]
      simp only [↓reduceIte]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hss, Finset.mem_univ s⟩)]
      simp only [Ne.symm hss, ↓reduceIte]
      have hrest : ∑ x ∈ (Finset.univ.erase s').erase s,
          (if x = s' then (1 : ℝ) else if x = s then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          have hxs : x ≠ s := (Finset.mem_erase.mp hx).1
          have hxs' : x ≠ s' := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          simp [hxs', hxs]
      rw [hrest]; norm_num
    rw [hsum]; linarith [show (N : ℝ)⁻¹ * 2 = 2 / (N : ℝ) by ring]

/-- Step kernel on `(0, 1]²` associated with a matrix `M : Matrix (Fin N) (Fin N) ℝ`. -/
def matrixStepKernel {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (u v : ℝ) : ℝ :=
  ∑ k : Fin N, ∑ l : Fin N,
    (iocCell N k).indicator (fun _ ↦ (iocCell N l).indicator (fun _ ↦ M k l) v) u

/-- Definitional unfolding of `matrixStepKernel`. -/
lemma matrixStepKernel_def {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (u v : ℝ) :
    matrixStepKernel M u v = ∑ k : Fin N, ∑ l : Fin N,
      (iocCell N k).indicator (fun _ ↦ (iocCell N l).indicator (fun _ ↦ M k l) v) u := rfl

/-- Evaluation of `matrixStepKernel M` on `iocCell N k × iocCell N l`. -/
theorem matrixStepKernel_apply_of_mem {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) {k l : Fin N}
    {u v : ℝ} (hu : u ∈ iocCell N k) (hv : v ∈ iocCell N l) :
    matrixStepKernel M u v = M k l := by
  rw [matrixStepKernel, Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single l]
    · simp [hu, hv]
    · intro l' _ hl'; simp [hu, show v ∉ iocCell N l' from fun h ↦ hl' (eq_of_mem_iocCell h hv)]
    · intro hl; exact absurd (Finset.mem_univ l) hl
  · intro k' _ hk'; simp [show u ∉ iocCell N k' from fun h ↦ hk' (eq_of_mem_iocCell h hu)]
  · intro hk; exact absurd (Finset.mem_univ k) hk

@[simp, grind =]
lemma matrixStepKernel_gridPoint {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (k l : Fin N) :
    matrixStepKernel M (gridPoint N k) (gridPoint N l) = M k l :=
  matrixStepKernel_apply_of_mem M (gridPoint_mem_iocCell k) (gridPoint_mem_iocCell l)

@[simp]
lemma matrixStepKernel_zero {N : ℕ} : matrixStepKernel (0 : Matrix (Fin N) (Fin N) ℝ) = 0 := by
  ext u v; simp [matrixStepKernel]

@[simp]
theorem matrixStepKernel_add {N : ℕ} (M₁ M₂ : Matrix (Fin N) (Fin N) ℝ) :
    matrixStepKernel (M₁ + M₂) = matrixStepKernel M₁ + matrixStepKernel M₂ := by
  ext u v; simp only [Pi.add_apply, matrixStepKernel, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hu : u ∈ iocCell N k <;> by_cases hv : v ∈ iocCell N l <;> simp [hu, hv]

@[simp]
theorem matrixStepKernel_sub {N : ℕ} (M₁ M₂ : Matrix (Fin N) (Fin N) ℝ) :
    matrixStepKernel (M₁ - M₂) = matrixStepKernel M₁ - matrixStepKernel M₂ := by
  ext u v; simp only [Pi.sub_apply, matrixStepKernel, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hu : u ∈ iocCell N k <;> by_cases hv : v ∈ iocCell N l <;> simp [hu, hv]

@[simp]
lemma matrixStepKernel_neg {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    matrixStepKernel (-M) = -matrixStepKernel M := by
  ext u v; simp only [Pi.neg_apply, matrixStepKernel, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hu : u ∈ iocCell N k <;> by_cases hv : v ∈ iocCell N l <;> simp [hu, hv]

@[simp]
theorem matrixStepKernel_smul {N : ℕ} (c : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) :
    matrixStepKernel (c • M) = c • matrixStepKernel M := by
  ext u v; simp only [Pi.smul_apply, smul_eq_mul, matrixStepKernel, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hu : u ∈ iocCell N k <;> by_cases hv : v ∈ iocCell N l <;> simp [hu, hv]

lemma matrixStepKernel_transpose {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (u v : ℝ) :
    matrixStepKernel (Matrix.transpose M) u v = matrixStepKernel M v u := by
  simp only [matrixStepKernel]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hu : u ∈ iocCell N k <;> by_cases hv : v ∈ iocCell N l <;> simp [hu, hv]

/-- Joint Borel measurability of `matrixStepKernel M` on `ℝ × ℝ`. -/
@[fun_prop]
theorem measurable_uncurry_matrixStepKernel {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    Measurable (Function.uncurry (matrixStepKernel M)) := by
  have heq : Function.uncurry (matrixStepKernel M) = fun p : ℝ × ℝ ↦
      ∑ k : Fin N, ∑ l : Fin N, (iocCell N k ×ˢ iocCell N l).indicator (fun _ ↦ M k l) p := by
    ext ⟨u, v⟩; simp only [Function.uncurry_apply_pair, matrixStepKernel]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hu : u ∈ iocCell N k <;> by_cases hv : v ∈ iocCell N l <;> simp [hu, hv]
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun k _ ↦ Finset.measurable_sum Finset.univ fun l _ ↦
    measurable_const.indicator ((measurableSet_iocCell N k).prod (measurableSet_iocCell N l))

/-- Uniform bound on `|matrixStepKernel M u v|`. -/
lemma abs_matrixStepKernel_le {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (u v : ℝ) :
    |matrixStepKernel M u v| ≤ ∑ k : Fin N, ∑ l : Fin N, |M k l| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  by_cases hu : u ∈ iocCell N k <;> by_cases hv : v ∈ iocCell N l <;> simp [hu, hv]


end Papers.arxiv_2405_08623
