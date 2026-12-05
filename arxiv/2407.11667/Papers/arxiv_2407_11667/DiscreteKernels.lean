module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. Khorunzhiy, "Limit theorems for walks
   and triangles on Erdős-Rényi random graphs with large interaction radius", arXiv:2407.11667,
   https://arxiv.org/abs/2407.11667. Original paper copyright (c) 2026 O. Khorunzhiy, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2407_11667.Defs

import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Discrete Edge-Kernel Bounds and Connected-Graph Lattice Sums

This module develops uniform discrete $\ell^1(\mathbb{Z})$ bounds for rescaled edge kernels,
unordered-pair kernel evaluation `sym2EdgeKernel` and `sym2RealEdgeKernel`, the spatial graph
integral `graphSpatialIntegral`, and the uniform lattice-sum upper bounds for arbitrary connected
graphs (both unrestricted and non-injective vertex sums) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2407.11667».summable_abs_edgeKernel_sub_div`,
  `Papers.«arxiv-2407.11667».exists_tsum_abs_edgeKernel_le`,
  `Papers.«arxiv-2407.11667».exists_sum_Icc_abs_edgeKernel_le`,
  `Papers.«arxiv-2407.11667».sym2EdgeKernel`, `Papers.«arxiv-2407.11667».sym2RealEdgeKernel`,
  `Papers.«arxiv-2407.11667».graphSpatialIntegral`,
  `Papers.«arxiv-2407.11667».exists_sum_connectedGraph_abs_edgeKernel_le`,
  `Papers.«arxiv-2407.11667».exists_sum_nonInj_connectedGraph_abs_edgeKernel_le`.

## Source correspondence

`LTWT-06-26.tex`:
- Section 3, `(3.14), (3.16)–(3.17)`: `summable_abs_edgeKernel_sub_div`,
  `exists_tsum_abs_edgeKernel_le`, `exists_sum_Icc_abs_edgeKernel_le`,
  `exists_sum_connectedGraph_abs_edgeKernel_le`.
- Section 4, `(4.7)–(4.8)`: `graphSpatialIntegral`,
  `exists_sum_nonInj_connectedGraph_abs_edgeKernel_le`.
-/

@[expose] public section

namespace Papers.arxiv_2407_11667

open MeasureTheory Filter Topology Set Function
open scoped BigOperators

/-! ### 3. Uniform discrete `ℓ¹(ℤ)` bounds & Connected-Graph Lattice Riemann-Sum Engine -/

private lemma antitoneOn_pow_one_add_mul_exp_neg (c : ℝ) (hc : 0 ≤ c) (m : ℕ) :
    AntitoneOn (fun u : ℝ ↦ (1 + c * u) ^ m * Real.exp (-u)) (Set.Ici (m : ℝ)) := by
  intro u hu v hv huv
  rcases eq_zero_or_pos m with rfl | hm
  · simp only [pow_zero, one_mul]; exact Real.exp_le_exp.mpr (neg_le_neg huv)
  · rcases eq_or_lt_of_le hc with rfl | hc_pos
    · simp only [zero_mul, add_zero, one_pow, one_mul]; exact Real.exp_le_exp.mpr (neg_le_neg huv)
    · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hu_pos : 0 < 1 + c * u := by have : 0 ≤ u := hm_pos.le.trans hu; positivity
      have hratio : 1 + c * v ≤ (1 + c * u) * Real.exp ((v - u) / m) := by
        have hcm : c ≤ (1 + c * u) / m := by
          rw [le_div_iff₀ hm_pos]; nlinarith [mul_le_mul_of_nonneg_left hu hc]
        have hexp : (v - u) / m + 1 ≤ Real.exp ((v - u) / m) := Real.add_one_le_exp _
        calc 1 + c * v = (1 + c * u) + c * (v - u) := by ring
          _ ≤ (1 + c * u) + ((1 + c * u) / m) * (v - u) := by gcongr
          _ = (1 + c * u) * ((v - u) / m + 1) := by field_simp; ring
          _ ≤ (1 + c * u) * Real.exp ((v - u) / m) := by gcongr
      have hpow : (1 + c * v) ^ m ≤ (1 + c * u) ^ m * Real.exp (v - u) := by
        calc (1 + c * v) ^ m ≤ ((1 + c * u) * Real.exp ((v - u) / m)) ^ m :=
              pow_le_pow_left₀ (by have : 0 ≤ v := hm_pos.le.trans hv; positivity) hratio m
          _ = (1 + c * u) ^ m * Real.exp (v - u) := by
              rw [mul_pow, ← Real.exp_nat_mul]; congr 3; field_simp
      calc (1 + c * v) ^ m * Real.exp (-v)
          ≤ (1 + c * u) ^ m * Real.exp (v - u) * Real.exp (-v) := by gcongr
        _ = (1 + c * u) ^ m * Real.exp (-u) := by rw [mul_assoc, ← Real.exp_add]; ring_nf

private noncomputable def edgeKernelMajorant (α : ℝ) (ψ : ℝ → ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  (1 + |α| * (ψ x) ^ 2) ^ m * Real.exp (-(ψ x) ^ 2)

private lemma abs_edgeKernel_le_majorant (α : ℝ) (ψ : ℝ → ℝ) (m : ℕ) (x : ℝ) :
    |edgeKernel α ψ m x| ≤ edgeKernelMajorant α ψ m x := by
  rw [edgeKernel_def, edgeKernelMajorant, abs_mul, abs_pow, Real.abs_exp]
  have ha := abs_add_le (1 : ℝ) (α * (ψ x) ^ 2)
  rw [abs_one, abs_mul, abs_of_nonneg (sq_nonneg (ψ x))] at ha
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ha m) (Real.exp_pos _).le

private lemma edgeKernelMajorant_properties {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ)
    {α : ℝ} {m : ℕ} (hmom : α = 0 ∨ m = 0 ∨ HasAllProfileMoments ψ) :
    (∀ x : ℝ, 0 ≤ edgeKernelMajorant α ψ m x) ∧
      Function.Even (edgeKernelMajorant α ψ m) ∧
      Continuous (edgeKernelMajorant α ψ m) ∧
      Integrable (edgeKernelMajorant α ψ m) ∧
      (∃ M > 0, ∀ x : ℝ, edgeKernelMajorant α ψ m x ≤ M) ∧
      (∃ x₀ ≥ (0 : ℝ), AntitoneOn (edgeKernelMajorant α ψ m) (Set.Ici x₀)) := by
  change (∀ x : ℝ, 0 ≤ edgeKernel |α| ψ m x) ∧ Function.Even (edgeKernel |α| ψ m) ∧
    Continuous (edgeKernel |α| ψ m) ∧ Integrable (edgeKernel |α| ψ m) ∧
    (∃ M > 0, ∀ x : ℝ, edgeKernel |α| ψ m x ≤ M) ∧
    (∃ x₀ ≥ (0 : ℝ), AntitoneOn (edgeKernel |α| ψ m) (Set.Ici x₀))
  have hmom' : |α| = 0 ∨ m = 0 ∨ HasAllProfileMoments ψ :=
    hmom.elim (fun h ↦ Or.inl (by simp [h])) Or.inr
  obtain ⟨M, hMpos, hM⟩ := exists_abs_edgeKernel_le |α| ψ m
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp (hψ.tendsto_sq_atTop (Filter.Ici_mem_atTop (m : ℝ)))
  refine ⟨fun x ↦ edgeKernel_nonneg (abs_nonneg α) ψ m x, edgeKernel_even hψ.even |α| m,
    continuous_edgeKernel hψ.continuous |α| m, integrable_edgeKernel_of_cases hψ hmom',
    ⟨M, hMpos, fun x ↦ (le_abs_self _).trans (hM x)⟩, ⟨max 0 X, le_max_left 0 X, ?_⟩⟩
  intro x hx y _ hxy
  have hx0 : 0 ≤ x := (le_max_left 0 X).trans hx
  exact antitoneOn_pow_one_add_mul_exp_neg |α| (abs_nonneg α) m
    (hX x ((le_max_right 0 X).trans hx)) (hX y (((le_max_right 0 X).trans hx).trans hxy))
    (hψ.monotoneOn_sq hx0 (hx0.trans hxy) hxy)

/-- For any `α : ℝ` and `x : ℝ`, `|edgeKernel α ψ m x| ≤ edgeKernel |α| ψ m x`. -/
theorem abs_edgeKernel_le_abs (α : ℝ) (ψ : ℝ → ℝ) (m : ℕ) (x : ℝ) :
    |edgeKernel α ψ m x| ≤ edgeKernel |α| ψ m x :=
  abs_edgeKernel_le_majorant α ψ m x

/-- Nonnegativity, evenness, continuity, integrability, boundedness, and tail antitonicity
for the absolute-parameter majorant `edgeKernel |α| ψ m`. -/
theorem edgeKernel_abs_properties {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ)
    {α : ℝ} {m : ℕ} (hmom : α = 0 ∨ m = 0 ∨ HasAllProfileMoments ψ) :
    (∀ x : ℝ, 0 ≤ edgeKernel |α| ψ m x) ∧
      Function.Even (edgeKernel |α| ψ m) ∧
      Continuous (edgeKernel |α| ψ m) ∧
      Integrable (edgeKernel |α| ψ m) ∧
      (∃ M > 0, ∀ x : ℝ, edgeKernel |α| ψ m x ≤ M) ∧
      (∃ x₀ ≥ (0 : ℝ), AntitoneOn (edgeKernel |α| ψ m) (Set.Ici x₀)) :=
  edgeKernelMajorant_properties hψ hmom

private lemma summable_majorant_nat_div {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ)
    {α : ℝ} {m : ℕ} (hmom : α = 0 ∨ m = 0 ∨ HasAllProfileMoments ψ)
    {R x₀ : ℝ} (hR : 0 < R) (hanti : AntitoneOn (edgeKernelMajorant α ψ m) (Set.Ici x₀)) :
    Integrable (fun t : ℝ ↦ edgeKernelMajorant α ψ m (t / R)) ∧
      AntitoneOn (fun t : ℝ ↦ edgeKernelMajorant α ψ m (t / R)) (Set.Ici (⌈R * x₀⌉₊ : ℝ)) ∧
      Summable (fun k : ℕ ↦ edgeKernelMajorant α ψ m ((k : ℝ) / R)) := by
  obtain ⟨hnn, _, _, hint, _, _⟩ := edgeKernelMajorant_properties hψ hmom
  have hg_int : Integrable (fun t : ℝ ↦ edgeKernelMajorant α ψ m (t / R)) :=
    ((integrable_comp_smul_iff volume (edgeKernelMajorant α ψ m) (inv_ne_zero hR.ne')).mpr
      hint).congr (Eventually.of_forall fun t ↦ by simp [div_eq_inv_mul])
  have hg_anti : AntitoneOn (fun t : ℝ ↦ edgeKernelMajorant α ψ m (t / R))
      (Set.Ici (⌈R * x₀⌉₊ : ℝ)) := fun t ht u _ htu ↦ by
    have htx : x₀ ≤ t / R := (le_div_iff₀ hR).mpr <| by
      rw [mul_comm x₀ R]; exact (Nat.le_ceil (R * x₀)).trans ht
    exact hanti htx (htx.trans (div_le_div_of_nonneg_right htu hR.le))
      (div_le_div_of_nonneg_right htu hR.le)
  exact ⟨hg_int, hg_anti, hg_anti.summable_of_integrableOn_Ioi hg_int.integrableOn
    (fun t _ ↦ hnn (t / R))⟩

/-- Summability of `s₂ ↦ |edgeKernel α ψ m ((s₁ - s₂) / R)|` over `ℤ` for all `R > 0`. -/
theorem summable_abs_edgeKernel_sub_div {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ)
    {α : ℝ} {m : ℕ} (hmom : α = 0 ∨ m = 0 ∨ HasAllProfileMoments ψ)
    {R : ℝ} (hR : 0 < R) (s₁ : ℤ) :
    Summable (fun s₂ : ℤ ↦ |edgeKernel α ψ m (((s₁ : ℝ) - (s₂ : ℝ)) / R)|) := by
  obtain ⟨_, heven, _, _, _, ⟨x₀, _, hanti⟩⟩ := edgeKernelMajorant_properties hψ hmom
  obtain ⟨_, _, hnat⟩ := summable_majorant_nat_div hψ hmom hR hanti
  have hint_sum : Summable (fun k : ℤ ↦ edgeKernelMajorant α ψ m ((k : ℝ) / R)) := by
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨hnat, hnat.congr fun k ↦ by simp [neg_div, heven ((k : ℝ) / R)]⟩
  have hshift : Summable (fun s₂ : ℤ ↦ edgeKernelMajorant α ψ m (((s₁ - s₂ : ℤ) : ℝ) / R)) :=
    (Equiv.subLeft s₁).summable_iff.mpr hint_sum
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun s₂ ↦ ?_) hshift
  push_cast; exact abs_edgeKernel_le_majorant α ψ m _

/-- Summability of `s₂ ↦ edgeKernel α ψ m ((s₁ - s₂) / R)` over `ℤ` for all `R > 0`. -/
theorem summable_edgeKernel_sub_div {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ)
    {α : ℝ} {m : ℕ} (hmom : α = 0 ∨ m = 0 ∨ HasAllProfileMoments ψ)
    {R : ℝ} (hR : 0 < R) (s₁ : ℤ) :
    Summable (fun s₂ : ℤ ↦ edgeKernel α ψ m (((s₁ : ℝ) - (s₂ : ℝ)) / R)) :=
  (summable_abs_edgeKernel_sub_div hψ hmom hR s₁).of_abs

/-- Uniform discrete `ℓ¹(ℤ)` bound on rescaled edge kernels: there exists `C > 0` such that
`(1 / R) * ∑' s₂ : ℤ, |edgeKernel α ψ m ((s₁ - s₂) / R)| ≤ C` for all `R ≥ 1` and `s₁ : ℤ`. -/
theorem exists_tsum_abs_edgeKernel_le {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ)
    {α : ℝ} {m : ℕ} (hmom : α = 0 ∨ m = 0 ∨ HasAllProfileMoments ψ) :
    ∃ C > 0, ∀ ⦃R : ℝ⦄, 1 ≤ R → ∀ s₁ : ℤ,
      (1 / R) * (∑' s₂ : ℤ, |edgeKernel α ψ m (((s₁ : ℝ) - (s₂ : ℝ)) / R)|) ≤ C := by
  obtain ⟨hnn, heven, _, hint, ⟨M, hMpos, hM⟩, ⟨x₀, hx₀0, hanti⟩⟩ :=
    edgeKernelMajorant_properties hψ hmom
  let C : ℝ := (2 * x₀ + 4) * M + ∫ t : ℝ, edgeKernelMajorant α ψ m t
  have hCpos : 0 < C := by
    have h1 : 0 < (2 * x₀ + 4) * M := by positivity
    have h2 : 0 ≤ ∫ t : ℝ, edgeKernelMajorant α ψ m t := integral_nonneg hnn
    linarith
  refine ⟨C, hCpos, fun R hR1 s₁ ↦ ?_⟩
  have hR : 0 < R := zero_lt_one.trans_le hR1
  let g : ℝ → ℝ := fun t ↦ edgeKernelMajorant α ψ m (t / R)
  obtain ⟨hg_int, hg_anti, hnat_sum⟩ := summable_majorant_nat_div hψ hmom hR hanti
  let K : ℕ := ⌈R * x₀⌉₊
  have hnat_bound :
      (∑' k : ℕ, g (k : ℝ)) ≤ ((K + 1 : ℕ) : ℝ) * M + ∫ t in Set.Ioi (K : ℝ), g t := by
    rw [← hnat_sum.sum_add_tsum_nat_add (K + 1)]
    have hfin : ∑ k ∈ Finset.range (K + 1), g (k : ℝ) ≤ ((K + 1 : ℕ) : ℝ) * M := by
      calc ∑ k ∈ Finset.range (K + 1), g (k : ℝ)
          ≤ ∑ _k ∈ Finset.range (K + 1), M := Finset.sum_le_sum fun k _ ↦ hM ((k : ℝ) / R)
        _ = ((K + 1 : ℕ) : ℝ) * M := by simp
    have htail : (∑' k : ℕ, g ((k + (K + 1) : ℕ) : ℝ)) ≤ ∫ t in Set.Ioi (K : ℝ), g t := by
      simpa [add_assoc] using hg_anti.tsum_comp_add_le_integral K hg_int.integrableOn
        (fun t _ ↦ hnn (t / R))
    linarith
  have hint_half : ∫ t in Set.Ioi (K : ℝ), g t ≤ (R / 2) * ∫ u : ℝ, edgeKernelMajorant α ψ m u := by
    have hsub : ∫ t in Set.Ioi (K : ℝ), g t ≤ ∫ t in Set.Ioi (0 : ℝ), g t :=
      setIntegral_mono_set hg_int.integrableOn (Eventually.of_forall fun t ↦ hnn (t / R))
        (Eventually.of_forall fun t (ht : (K : ℝ) < t) ↦ (Nat.cast_nonneg K).trans_lt ht)
    have hfull : (∫ t : ℝ, g t) = R * ∫ u : ℝ, edgeKernelMajorant α ψ m u := by
      simpa [g, abs_of_pos hR] using Measure.integral_comp_div (edgeKernelMajorant α ψ m) R
    have heven_g : Function.Even g := fun t ↦ by simp [g, neg_div, heven (t / R)]
    have htwo : 2 * ∫ t in Set.Ioi (0 : ℝ), g t = ∫ t : ℝ, g t := by
      have hsplit : (∫ t in Set.Iic (0 : ℝ), g t) + ∫ t in Set.Ioi (0 : ℝ), g t = ∫ t : ℝ, g t :=
        intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ))
          hg_int.integrableOn hg_int.integrableOn
      have hm := integral_comp_neg_Ioi (0 : ℝ) g
      simp only [neg_zero, heven_g _] at hm
      linarith
    linarith
  have hneg_sum : Summable (fun k : ℕ ↦ g ((-(k + 1 : ℕ) : ℤ) : ℝ)) := by
    have h1 : (fun k : ℕ ↦ g ((-(k + 1 : ℕ) : ℤ) : ℝ)) = fun k : ℕ ↦ g (((k + 1 : ℕ) : ℝ)) := by
      ext k; dsimp [g]; push_cast
      rw [show (-((k : ℝ) + 1)) / R = -(((k : ℝ) + 1) / R) by ring, heven (((k : ℝ) + 1) / R)]
    rw [h1]
    exact hnat_sum.comp_injective (fun _ _ h ↦ Nat.succ.inj h)
  have hZ_sum : Summable (fun s : ℤ ↦ g (s : ℝ)) :=
    Summable.of_nat_of_neg_add_one hnat_sum (by simpa using hneg_sum)
  have hZ_bound : (∑' s : ℤ, g (s : ℝ)) ≤ 2 * (∑' k : ℕ, g (k : ℝ)) := by
    have hsplit : (∑' s : ℤ, g (s : ℝ)) =
        (∑' k : ℕ, g (k : ℝ)) + ∑' k : ℕ, g ((-(k + 1 : ℕ) : ℤ) : ℝ) :=
      tsum_of_nat_of_neg_add_one (f := fun s : ℤ ↦ g (s : ℝ)) hnat_sum hneg_sum
    have hneg_le : (∑' k : ℕ, g ((-(k + 1 : ℕ) : ℤ) : ℝ)) ≤ ∑' k : ℕ, g (k : ℝ) := by
      have heq : (fun k : ℕ ↦ g ((-(k + 1 : ℕ) : ℤ) : ℝ)) = fun k : ℕ ↦ g ((k + 1 : ℕ) : ℝ) := by
        ext k; dsimp [g]; push_cast
        rw [show (-((k : ℝ) + 1)) / R = -(((k : ℝ) + 1) / R) by ring, heven (((k : ℝ) + 1) / R)]
      rw [heq, ← hnat_sum.sum_add_tsum_nat_add 1]
      simp only [Finset.sum_range_one, Nat.cast_zero]; linarith [hnn (0 / R)]
    linarith
  have hle_maj : (∑' s₂ : ℤ, |edgeKernel α ψ m (((s₁ : ℝ) - (s₂ : ℝ)) / R)|) ≤
      ∑' s : ℤ, g (s : ℝ) := by
    have hshift_eq : (∑' s₂ : ℤ, g ((s₁ - s₂ : ℤ) : ℝ)) = ∑' s : ℤ, g (s : ℝ) :=
      (Equiv.subLeft s₁).tsum_eq (fun s : ℤ ↦ g (s : ℝ))
    rw [← hshift_eq]
    have hZ_shift : Summable (fun s₂ : ℤ ↦ g ((s₁ - s₂ : ℤ) : ℝ)) :=
      (Equiv.subLeft s₁).summable_iff.mpr hZ_sum
    exact Summable.tsum_le_tsum
      (fun s₂ ↦ by push_cast; exact abs_edgeKernel_le_majorant α ψ m _)
      (summable_abs_edgeKernel_sub_div hψ hmom hR s₁) hZ_shift
  have hK_le : ((K + 1 : ℕ) : ℝ) ≤ R * x₀ + 2 := by
    push_cast; linarith [Nat.ceil_lt_add_one (mul_nonneg hR.le hx₀0)]
  have htotal : (∑' s : ℤ, g (s : ℝ)) ≤ R * C := by
    have h1 : 2 * (((K + 1 : ℕ) : ℝ) * M + (R / 2) * ∫ u : ℝ, edgeKernelMajorant α ψ m u) ≤
        2 * ((R * x₀ + 2) * M) + R * ∫ u : ℝ, edgeKernelMajorant α ψ m u := by
      linarith [mul_le_mul_of_nonneg_right hK_le hMpos.le]
    have h2 : 4 * M ≤ 4 * M * R := by nlinarith [hR1, hMpos]
    have h3 : R * C = (2 * x₀ + 4) * M * R + R * ∫ u : ℝ, edgeKernelMajorant α ψ m u := by
      dsimp [C]; ring
    linarith
  rw [one_div, inv_mul_le_iff₀ hR]; exact hle_maj.trans htotal

/-- Uniform finite interval bound on rescaled edge kernels over `Finset.Icc (-n) n`. -/
theorem exists_sum_Icc_abs_edgeKernel_le {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ)
    {α : ℝ} {m : ℕ} (hmom : α = 0 ∨ m = 0 ∨ HasAllProfileMoments ψ) :
    ∃ C > 0, ∀ n : ℕ, ∀ ⦃R : ℝ⦄, 1 ≤ R → ∀ s₁ : ℤ,
      (1 / R) * ∑ s₂ ∈ Finset.Icc (-(n : ℤ)) n,
        |edgeKernel α ψ m (((s₁ : ℝ) - (s₂ : ℝ)) / R)| ≤ C := by
  obtain ⟨C, hCpos, hC⟩ := exists_tsum_abs_edgeKernel_le hψ hmom
  refine ⟨C, hCpos, fun n R hR1 s₁ ↦ ?_⟩
  have hsum := (summable_abs_edgeKernel_sub_div hψ hmom (zero_lt_one.trans_le hR1) s₁).sum_le_tsum
    (Finset.Icc (-(n : ℤ)) n) (fun _ _ ↦ abs_nonneg _)
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans (hC hR1 s₁)

/-- Symmetric edge-kernel evaluation on an unordered vertex pair `e : Sym2 W` for integer
assignments `s : W → ℤ`, using `|s u - s v| / R` so symmetry is manifest. -/
noncomputable def sym2EdgeKernel {W : Type*} (α : ℝ) (ψ : ℝ → ℝ) (m : ℕ) (R : ℝ)
    (s : W → ℤ) (e : Sym2 W) : ℝ :=
  Sym2.lift ⟨fun u v ↦ edgeKernel α ψ m (|(s u : ℝ) - (s v : ℝ)| / R),
    fun u v ↦ by simp only [abs_sub_comm]⟩ e

/-- Evaluation of `sym2EdgeKernel` on an ordered pair `s(u, v)`. -/
@[simp, grind =]
theorem sym2EdgeKernel_mk {W : Type*} (α : ℝ) (ψ : ℝ → ℝ) (m : ℕ) (R : ℝ)
    (s : W → ℤ) (u v : W) :
    sym2EdgeKernel α ψ m R s s(u, v) =
      edgeKernel α ψ m (|(s u : ℝ) - (s v : ℝ)| / R) := rfl

/-- Under `Function.Even ψ`, `sym2EdgeKernel` agrees with the signed-difference evaluation on
`e.out`. -/
theorem sym2EdgeKernel_eq_out {W : Type*} (α : ℝ) {ψ : ℝ → ℝ} (hψ : Function.Even ψ) (m : ℕ)
    (R : ℝ) (s : W → ℤ) (e : Sym2 W) :
    sym2EdgeKernel α ψ m R s e =
      edgeKernel α ψ m (((s e.out.1 : ℝ) - (s e.out.2 : ℝ)) / R) := by
  conv_lhs => rw [← Sym2.mk_fst_out_snd_out e, sym2EdgeKernel_mk]
  rcases le_total 0 ((s e.out.1 : ℝ) - (s e.out.2 : ℝ)) with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, neg_div, edgeKernel_neg hψ]

/-- Symmetric edge-kernel evaluation on an unordered vertex pair `e : Sym2 W` for real
assignments `x : W → ℝ`, using `|x u - x v|`. -/
noncomputable def sym2RealEdgeKernel {W : Type*} (α : ℝ) (ψ : ℝ → ℝ) (m : ℕ)
    (x : W → ℝ) (e : Sym2 W) : ℝ :=
  Sym2.lift ⟨fun u v ↦ edgeKernel α ψ m |x u - x v|,
    fun u v ↦ by simp only [abs_sub_comm]⟩ e

/-- Evaluation of `sym2RealEdgeKernel` on an ordered pair `s(u, v)`. -/
@[simp, grind =]
theorem sym2RealEdgeKernel_mk {W : Type*} (α : ℝ) (ψ : ℝ → ℝ) (m : ℕ)
    (x : W → ℝ) (u v : W) :
    sym2RealEdgeKernel α ψ m x s(u, v) = edgeKernel α ψ m |x u - x v| := rfl

/-- Under `Function.Even ψ`, `sym2RealEdgeKernel` simplifies to `edgeKernel α ψ m (x u - x v)`. -/
theorem sym2RealEdgeKernel_mk_even {W : Type*} (α : ℝ) {ψ : ℝ → ℝ} (hψ : Function.Even ψ)
    (m : ℕ) (x : W → ℝ) (u v : W) :
    sym2RealEdgeKernel α ψ m x s(u, v) = edgeKernel α ψ m (x u - x v) := by
  rw [sym2RealEdgeKernel_mk, edgeKernel_abs hψ]

/-- Spatial graph integral for a graph `G` on `Fin (V + 1)` with edge multiplicities `mult`:
`∫ x : Fin V → ℝ, ∏ e ∈ G.edgeFinset, sym2RealEdgeKernel α ψ (mult e) (Fin.cons 0 x) e`. -/
noncomputable def graphSpatialIntegral {V : ℕ} (α : ℝ) (ψ : ℝ → ℝ)
    (G : SimpleGraph (Fin (V + 1))) [Fintype G.edgeSet] (mult : Sym2 (Fin (V + 1)) → ℕ) : ℝ :=
  ∫ x : Fin V → ℝ, ∏ e ∈ G.edgeFinset, sym2RealEdgeKernel α ψ (mult e) (Fin.cons 0 x) e

/-- Definitional unfolding of `graphSpatialIntegral`. -/
theorem graphSpatialIntegral_def {V : ℕ} (α : ℝ) (ψ : ℝ → ℝ)
    (G : SimpleGraph (Fin (V + 1))) [Fintype G.edgeSet] (mult : Sym2 (Fin (V + 1)) → ℕ) :
    graphSpatialIntegral α ψ G mult =
      ∫ x : Fin V → ℝ, ∏ e ∈ G.edgeFinset, sym2RealEdgeKernel α ψ (mult e) (Fin.cons 0 x) e :=
  rfl

/-- Decomposition of `T.edgeFinset` upon removing a degree-1 vertex `w₀` adjacent to `p₀`. -/
theorem edgeFinset_erase_leaf_eq_map {W : Type*} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) [DecidableRel T.Adj] {w₀ p₀ : W}
    (hadj : T.Adj w₀ p₀) (huniq : ∀ w : W, T.Adj w₀ w → w = p₀) :
    T.edgeFinset = insert s(w₀, p₀)
      ((T.induce {w₀}ᶜ).edgeFinset.map (Embedding.subtype (· ∈ ({w₀}ᶜ : Set W))).sym2Map) ∧
      s(w₀, p₀) ∉
        (T.induce {w₀}ᶜ).edgeFinset.map (Embedding.subtype (· ∈ ({w₀}ᶜ : Set W))).sym2Map := by
  classical
  have hmap : (T.induce {w₀}ᶜ).edgeFinset.map (Embedding.subtype (· ∈ ({w₀}ᶜ : Set W))).sym2Map =
      T.edgeFinset ∩ (({w₀}ᶜ : Set W).toFinset.sym2) := by
    simpa using SimpleGraph.map_edgeFinset_induce (G := T) (s := ({w₀}ᶜ : Set W))
  rw [hmap]; refine ⟨?_, by simp⟩
  ext e; rcases e with ⟨u, v⟩
  simp only [Finset.mem_insert, Finset.mem_inter, SimpleGraph.mem_edgeFinset,
    SimpleGraph.mem_edgeSet, Finset.mem_sym2_iff, Set.mem_toFinset, Set.mem_compl_iff,
    Set.mem_singleton_iff, Sym2.mem_iff]
  constructor
  · intro huv
    by_cases hu : u = w₀
    · subst hu; left; rw [huniq v huv]
    · by_cases hv : v = w₀
      · subst hv; left; rw [huniq u huv.symm, Sym2.eq_swap]
      · right; exact ⟨huv, by rintro a (rfl | rfl) <;> assumption⟩
  · rintro (h | ⟨h, _⟩)
    · rw [Sym2.eq_iff] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hadj; exact hadj.symm]
    · exact h

private lemma exists_sum_tree_abs_edgeKernel_le :
    ∀ (V : ℕ) {W : Type} [Fintype W] [DecidableEq W]
      (T : SimpleGraph W) [DecidableRel T.Adj], T.IsTree → Fintype.card W = V + 1 →
      ∀ {α : ℝ} {ψ : ℝ → ℝ}, IsInteractionProfile ψ → ∀ (mult : Sym2 W → ℕ),
      (∀ e ∈ T.edgeFinset, α = 0 ∨ mult e = 0 ∨ HasAllProfileMoments ψ) →
      ∃ C > 0, ∀ n : ℕ, ∀ ⦃R : ℝ⦄, 1 ≤ R →
        ∑ s : W → Set.Icc (-(n : ℤ)) n,
          ∏ e ∈ T.edgeFinset, |sym2EdgeKernel α ψ (mult e) R (fun w ↦ (s w : ℤ)) e| ≤
            C * (2 * (n : ℝ) + 1) * R ^ V
  | 0, W, _, _, T, _, _, hcard, α, ψ, _, mult, _ => by
    have hsub : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    refine ⟨1, zero_lt_one, fun n R _ ↦ ?_⟩
    have hEmpty : T.edgeFinset = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
      have hmem := SimpleGraph.mem_edgeFinset.mp he
      rw [← Sym2.mk_fst_out_snd_out e, SimpleGraph.mem_edgeSet] at hmem
      exact T.ne_of_adj hmem (Subsingleton.elim _ _)
    simp only [hEmpty, Finset.prod_empty, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      hcard, zero_add, pow_one, nsmul_eq_mul, mul_one, pow_zero, one_mul]
    rw [Fintype.card_ofFinset (Finset.Icc (-(n : ℤ)) n) (fun _ ↦ by simp), Int.card_Icc]
    have h2 : ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1 := by omega
    rw [h2]; push_cast; ring_nf; exact le_rfl
  | V + 1, W, _, _, T, _, hT, hcard, α, ψ, hψ, mult, hmom => by
    have hnt : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨w₀, hw₀⟩ := hT.exists_vert_degree_one_of_nontrivial
    obtain ⟨p₀, hadj, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hw₀
    let W' : Type := ↑({w₀}ᶜ : Set W)
    let T' : SimpleGraph W' := T.induce {w₀}ᶜ
    have hT' : T'.IsTree :=
      ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hw₀,
       hT.isAcyclic.comap (SimpleGraph.Embedding.induce {w₀}ᶜ : T' ↪g T).toHom
         Subtype.coe_injective⟩
    have hcard_W' : Fintype.card W' = V + 1 := by
      have hW' : Fintype.card W' = Fintype.card {x : W // ¬x = w₀} :=
        Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Set.mem_compl_singleton_iff)
      have hc := Fintype.card_subtype_compl (α := W) (fun x ↦ x = w₀)
      have huniq1 : Fintype.card {x : W // x = w₀} = 1 := Fintype.card_unique
      omega
    let emb : W' ↪ W := Embedding.subtype (· ∈ ({w₀}ᶜ : Set W))
    let mult' : Sym2 W' → ℕ := fun e' ↦ mult (e'.map emb)
    obtain ⟨hedges, hnot_mem⟩ := edgeFinset_erase_leaf_eq_map T hadj huniq
    have hmom' : ∀ e' ∈ T'.edgeFinset, α = 0 ∨ mult' e' = 0 ∨ HasAllProfileMoments ψ :=
      fun e' he' ↦ hmom (e'.map emb)
        (by rw [hedges, Finset.mem_insert]; exact Or.inr (Finset.mem_map_of_mem _ he'))
    obtain ⟨C', hC'pos, hC'⟩ := exists_sum_tree_abs_edgeKernel_le V T' hT' hcard_W' hψ mult' hmom'
    obtain ⟨C0, hC0pos, hC0⟩ := exists_sum_Icc_abs_edgeKernel_le hψ
      (hmom s(w₀, p₀) (by rw [hedges]; exact Finset.mem_insert_self _ _))
    refine ⟨C0 * C', mul_pos hC0pos hC'pos, fun n R hR1 ↦ ?_⟩
    have hRpos : 0 < R := zero_lt_one.trans_le hR1
    let equivW : (W → Set.Icc (-(n : ℤ)) n) ≃
        (Set.Icc (-(n : ℤ)) n × (W' → Set.Icc (-(n : ℤ)) n)) :=
      { toFun := fun s ↦ (s w₀, fun w' ↦ s w'.1)
        invFun := fun ⟨y, s'⟩ w ↦ if hw : w = w₀ then y else s' ⟨w, hw⟩
        left_inv := fun s ↦ by
          ext w; dsimp only; split_ifs with hw
          · subst hw; rfl
          · rfl
        right_inv := fun ⟨y, s'⟩ ↦ by
          ext1
          · dsimp only; simp
          · ext w'; dsimp only
            rw [dite_eq_right (fun h ↦ absurd h (Set.mem_compl_singleton_iff.mp w'.2))] }
    rw [← Equiv.sum_comp equivW.symm, Fintype.sum_prod_type, Finset.sum_comm]
    have hstep : ∀ s' : W' → Set.Icc (-(n : ℤ)) n,
        (∑ y : Set.Icc (-(n : ℤ)) n,
          ∏ e ∈ T.edgeFinset, |sym2EdgeKernel α ψ (mult e) R
            (fun w ↦ ((equivW.symm (y, s') w : Set.Icc (-(n : ℤ)) n) : ℤ)) e|) ≤
          (C0 * R) * ∏ e' ∈ T'.edgeFinset,
            |sym2EdgeKernel α ψ (mult' e') R (fun w' ↦ (s' w' : ℤ)) e'| := fun s' ↦ by
      have hp0_ne : p₀ ≠ w₀ := hadj.ne'
      let p0' : W' := ⟨p₀, hp0_ne⟩
      have hterm : ∀ y : Set.Icc (-(n : ℤ)) n,
          (∏ e ∈ T.edgeFinset, |sym2EdgeKernel α ψ (mult e) R
            (fun w ↦ ((equivW.symm (y, s') w : Set.Icc (-(n : ℤ)) n) : ℤ)) e|) =
          |edgeKernel α ψ (mult s(w₀, p₀))
            ((((s' p0' : ℤ) : ℝ) - ((y : ℤ) : ℝ)) / R)| *
          ∏ e' ∈ T'.edgeFinset,
            |sym2EdgeKernel α ψ (mult' e') R (fun w' ↦ (s' w' : ℤ)) e'| := fun y ↦ by
        rw [hedges, Finset.prod_insert hnot_mem, Finset.prod_map]
        congr 1
        · have hy0 : ((equivW.symm (y, s') w₀ : Set.Icc (-(n : ℤ)) n) : ℤ) = (y : ℤ) := by
            change ((if hw : w₀ = w₀ then y else s' ⟨w₀, hw⟩ : Set.Icc (-(n : ℤ)) n) : ℤ) = (y : ℤ)
            split_ifs with h
            · rfl
            · exact absurd rfl h
          have hp0_eq : ((equivW.symm (y, s') p₀ : Set.Icc (-(n : ℤ)) n) : ℤ) = (s' p0' : ℤ) := by
            change ((if hw : p₀ = w₀ then y else s' ⟨p₀, hw⟩ : Set.Icc (-(n : ℤ)) n) : ℤ) = _
            split_ifs with h
            · exact absurd h hp0_ne
            · rfl
          have harg : |(y : ℝ) - ((s' p0' : ℤ) : ℝ)| / R =
              |(((s' p0' : ℤ) : ℝ) - (y : ℝ)) / R| := by
            rw [abs_sub_comm, abs_div, abs_of_pos hRpos]
          rw [sym2EdgeKernel_mk, hy0, hp0_eq, harg, edgeKernel_abs hψ.even]
        · refine Finset.prod_congr rfl fun e' _ ↦ ?_
          rcases e' with ⟨u', v'⟩
          have hu' : ((equivW.symm (y, s') u'.1 : Set.Icc (-(n : ℤ)) n) : ℤ) = (s' u' : ℤ) := by
            change ((if hw : u'.1 = w₀ then y else s' ⟨u'.1, hw⟩ : Set.Icc (-(n : ℤ)) n) : ℤ) = _
            split_ifs with h
            · exact absurd h (Set.mem_compl_singleton_iff.mp u'.2)
            · rfl
          have hv' : ((equivW.symm (y, s') v'.1 : Set.Icc (-(n : ℤ)) n) : ℤ) = (s' v' : ℤ) := by
            change ((if hw : v'.1 = w₀ then y else s' ⟨v'.1, hw⟩ : Set.Icc (-(n : ℤ)) n) : ℤ) = _
            split_ifs with h
            · exact absurd h (Set.mem_compl_singleton_iff.mp v'.2)
            · rfl
          dsimp [emb, mult']
          rw [Embedding.sym2Map_apply, Sym2.map_mk, Embedding.coe_subtype, sym2EdgeKernel_mk,
            sym2EdgeKernel_mk, hu', hv']
      simp_rw [hterm, ← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
      let eIcc : Set.Icc (-(n : ℤ)) n ≃ Finset.Icc (-(n : ℤ)) n :=
        Equiv.subtypeEquivRight (fun _ ↦ Finset.mem_Icc.symm)
      have hsum_eq : (∑ y : Set.Icc (-(n : ℤ)) n,
            |edgeKernel α ψ (mult s(w₀, p₀)) ((((s' p0' : ℤ) : ℝ) - ((y : ℤ) : ℝ)) / R)|) =
          ∑ y ∈ Finset.Icc (-(n : ℤ)) n,
            |edgeKernel α ψ (mult s(w₀, p₀)) ((((s' p0' : ℤ) : ℝ) - (y : ℝ)) / R)| := by
        rw [← Finset.sum_coe_sort (Finset.Icc (-(n : ℤ)) n)]
        exact Fintype.sum_equiv eIcc _ _ (fun _ ↦ rfl)
      rw [hsum_eq]
      have hb := hC0 n hR1 (s' p0' : ℤ)
      rw [one_div, inv_mul_le_iff₀ hRpos] at hb
      simpa [mul_comm R C0] using hb
    calc ∑ s' : W' → Set.Icc (-(n : ℤ)) n, ∑ y : Set.Icc (-(n : ℤ)) n,
          ∏ e ∈ T.edgeFinset, |sym2EdgeKernel α ψ (mult e) R
            (fun w ↦ ((equivW.symm (y, s') w : Set.Icc (-(n : ℤ)) n) : ℤ)) e|
        ≤ ∑ s' : W' → Set.Icc (-(n : ℤ)) n, (C0 * R) * ∏ e' ∈ T'.edgeFinset,
            |sym2EdgeKernel α ψ (mult' e') R (fun w' ↦ (s' w' : ℤ)) e'| :=
          Finset.sum_le_sum fun s' _ ↦ hstep s'
      _ = (C0 * R) * ∑ s' : W' → Set.Icc (-(n : ℤ)) n, ∏ e' ∈ T'.edgeFinset,
            |sym2EdgeKernel α ψ (mult' e') R (fun w' ↦ (s' w' : ℤ)) e'| :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (C0 * R) * (C' * (2 * (n : ℝ) + 1) * R ^ V) :=
          mul_le_mul_of_nonneg_left (hC' n hR1) (by positivity)
      _ = (C0 * C') * (2 * (n : ℝ) + 1) * R ^ (V + 1) := by ring

private lemma exists_sum_connectedGraph_abs_edgeKernel_le_of_card {V : ℕ} {W : Type}
    [Fintype W] [DecidableEq W] (G : SimpleGraph W) [Fintype G.edgeSet]
    (hG : G.Connected) (hcard : Fintype.card W = V + 1)
    {α : ℝ} {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ) (mult : Sym2 W → ℕ)
    (hmom : ∀ e ∈ G.edgeFinset, α = 0 ∨ mult e = 0 ∨ HasAllProfileMoments ψ) :
    ∃ C > 0, ∀ n : ℕ, ∀ ⦃R : ℝ⦄, 1 ≤ R →
      ∑ s : W → Set.Icc (-(n : ℤ)) n,
        ∏ e ∈ G.edgeFinset, |sym2EdgeKernel α ψ (mult e) R (fun w ↦ (s w : ℤ)) e| ≤
          C * (2 * (n : ℝ) + 1) * R ^ V := by
  classical
  obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
  have hsub : T.edgeFinset ⊆ G.edgeFinset := fun e he ↦ by
    rw [SimpleGraph.mem_edgeFinset] at he ⊢; exact SimpleGraph.edgeSet_mono hTG he
  let S_out : Finset (Sym2 W) := G.edgeFinset \ T.edgeFinset
  have hdisj : Disjoint T.edgeFinset S_out := disjoint_sdiff_self_right
  have hunion : T.edgeFinset ∪ S_out = G.edgeFinset := Finset.union_sdiff_of_subset hsub
  let M : Sym2 W → ℝ := fun e ↦ (exists_abs_edgeKernel_le α ψ (mult e)).choose
  have hMpos : ∀ e : Sym2 W, 0 < M e :=
    fun e ↦ (exists_abs_edgeKernel_le α ψ (mult e)).choose_spec.1
  have hM : ∀ e : Sym2 W, ∀ x : ℝ, |edgeKernel α ψ (mult e) x| ≤ M e :=
    fun e ↦ (exists_abs_edgeKernel_le α ψ (mult e)).choose_spec.2
  let C_out : ℝ := ∏ e ∈ S_out, M e
  have hC_out_pos : 0 < C_out := Finset.prod_pos fun e _ ↦ hMpos e
  obtain ⟨C_T, hC_T_pos, hC_T⟩ :=
    exists_sum_tree_abs_edgeKernel_le V T hT hcard hψ mult (fun e he ↦ hmom e (hsub he))
  refine ⟨C_T * C_out, mul_pos hC_T_pos hC_out_pos, fun n R hR1 ↦ ?_⟩
  have hterm : ∀ s : W → Set.Icc (-(n : ℤ)) n,
      (∏ e ∈ G.edgeFinset, |sym2EdgeKernel α ψ (mult e) R (fun w ↦ (s w : ℤ)) e|) ≤
      C_out * ∏ e ∈ T.edgeFinset, |sym2EdgeKernel α ψ (mult e) R (fun w ↦ (s w : ℤ)) e| :=
    fun s ↦ by
      rw [← hunion, Finset.prod_union hdisj, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
      dsimp only [C_out]; gcongr with e _
      conv_lhs => rw [← Sym2.mk_fst_out_snd_out e, sym2EdgeKernel_mk, Sym2.mk_fst_out_snd_out]
      exact hM e _
  calc ∑ s : W → Set.Icc (-(n : ℤ)) n,
        ∏ e ∈ G.edgeFinset, |sym2EdgeKernel α ψ (mult e) R (fun w ↦ (s w : ℤ)) e|
      ≤ ∑ s : W → Set.Icc (-(n : ℤ)) n,
          C_out * ∏ e ∈ T.edgeFinset, |sym2EdgeKernel α ψ (mult e) R (fun w ↦ (s w : ℤ)) e| :=
        Finset.sum_le_sum fun s _ ↦ hterm s
    _ = C_out * ∑ s : W → Set.Icc (-(n : ℤ)) n,
          ∏ e ∈ T.edgeFinset, |sym2EdgeKernel α ψ (mult e) R (fun w ↦ (s w : ℤ)) e| :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ C_out * (C_T * (2 * (n : ℝ) + 1) * R ^ V) :=
        mul_le_mul_of_nonneg_left (hC_T n hR1) hC_out_pos.le
    _ = (C_T * C_out) * (2 * (n : ℝ) + 1) * R ^ V := by ring

/-- Connected-graph lattice-sum upper bound (part (a)): for any connected graph `G` on `V + 1`
vertices, the unrestricted lattice sum over `{-n, ..., n}^{V+1}` is bounded by `C * (2n + 1) * R^V`
uniformly for all `n : ℕ` and `R ≥ 1`. -/
theorem exists_sum_connectedGraph_abs_edgeKernel_le {V : ℕ}
    (G : SimpleGraph (Fin (V + 1))) [Fintype G.edgeSet] (hG : G.Connected)
    {α : ℝ} {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ) (mult : Sym2 (Fin (V + 1)) → ℕ)
    (hmom : ∀ e ∈ G.edgeSet, α = 0 ∨ mult e = 0 ∨ HasAllProfileMoments ψ) :
    ∃ C > 0, ∀ n : ℕ, ∀ ⦃R : ℝ⦄, 1 ≤ R →
      ∑ s : (Fin (V + 1) → Set.Icc (-(n : ℤ)) n),
        ∏ e ∈ G.edgeFinset, |sym2EdgeKernel α ψ (mult e) R (fun v ↦ (s v : ℤ)) e| ≤
          C * (2 * (n : ℝ) + 1) * R ^ V :=
  exists_sum_connectedGraph_abs_edgeKernel_le_of_card G hG (Fintype.card_fin (V + 1)) hψ mult
    (fun e he ↦ hmom e (SimpleGraph.mem_edgeFinset.mp he))

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : α → Finset β} {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hle : ∑ b ∈ t a ∪ s.biUnion t, f b ≤ (∑ b ∈ t a, f b) + ∑ b ∈ s.biUnion t, f b := by
      have hdisj : ∑ b ∈ t a ∪ s.biUnion t, f b + ∑ b ∈ t a ∩ s.biUnion t, f b =
          (∑ b ∈ t a, f b) + ∑ b ∈ s.biUnion t, f b := Finset.sum_union_inter
      have hnn : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg (fun b _ ↦ hf b)
      linarith
    linarith

/-- Non-injective lattice-sum bound (part (b)): for `V ≥ 1` (`V' + 2` vertices), the sum over
non-injective assignments `s : Fin (V' + 2) → Set.Icc (-n) n` is `O((2n + 1) * R^{V'})`. -/
theorem exists_sum_nonInj_connectedGraph_abs_edgeKernel_le {V' : ℕ}
    (G : SimpleGraph (Fin (V' + 2))) [Fintype G.edgeSet] (hG : G.Connected)
    {α : ℝ} {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ) (mult : Sym2 (Fin (V' + 2)) → ℕ)
    (hmom : ∀ e ∈ G.edgeSet, α = 0 ∨ mult e = 0 ∨ HasAllProfileMoments ψ) :
    ∃ C > 0, ∀ n : ℕ, ∀ ⦃R : ℝ⦄, 1 ≤ R →
      ∑ s ∈ Finset.univ.filter (fun s : (Fin (V' + 2) → Set.Icc (-(n : ℤ)) n) ↦
          ¬Function.Injective s),
        ∏ e ∈ G.edgeFinset, |sym2EdgeKernel α ψ (mult e) R (fun v ↦ (s v : ℤ)) e| ≤
          C * (2 * (n : ℝ) + 1) * R ^ V' := by
  classical
  have hpair : ∀ p : {p : Fin (V' + 2) × Fin (V' + 2) // p.1 < p.2},
      ∃ C_p > 0, ∀ n : ℕ, ∀ ⦃R : ℝ⦄, 1 ≤ R →
        ∑ s ∈ Finset.univ.filter (fun s : (Fin (V' + 2) → Set.Icc (-(n : ℤ)) n) ↦
            s p.1.1 = s p.1.2),
          ∏ e ∈ G.edgeFinset, |sym2EdgeKernel α ψ (mult e) R (fun v ↦ (s v : ℤ)) e| ≤
            C_p * (2 * (n : ℝ) + 1) * R ^ V' := by
    rintro ⟨⟨i, j⟩, hij⟩
    let W' : Type := {k : Fin (V' + 2) // k ≠ j}
    let π : Fin (V' + 2) → W' := fun k ↦ if hk : k = j then ⟨i, hij.ne⟩ else ⟨k, hk⟩
    let G' : SimpleGraph W' := G.map π
    have hG' : G'.Connected := by
      refine { preconnected := fun w₁ w₂ ↦ ?_, nonempty := ⟨⟨i, hij.ne⟩⟩ }
      obtain ⟨q⟩ := hG.preconnected w₁.1 w₂.1
      have hreach : ∀ {u v : Fin (V' + 2)}, G.Walk u v → G'.Reachable (π u) (π v) := by
        intro u v q; induction q with
        | nil => exact SimpleGraph.Reachable.rfl
        | @cons u w _ hadj _ ih =>
          by_cases hne : π u = π w
          · exact hne ▸ ih
          · exact SimpleGraph.Reachable.trans
              (SimpleGraph.Adj.reachable ⟨hne, u, w, hadj, rfl, rfl⟩) ih
      have hw₁ : π w₁.1 = w₁ := Subtype.ext (by dsimp [π]; simp [w₁.2])
      have hw₂ : π w₂.1 = w₂ := Subtype.ext (by dsimp [π]; simp [w₂.2])
      rw [← hw₁, ← hw₂]; exact hreach q
    have hcard_W' : Fintype.card W' = V' + 1 := by
      have hc := Fintype.card_subtype_compl (α := Fin (V' + 2)) (fun k ↦ k = j)
      have huniq1 : Fintype.card {k : Fin (V' + 2) // k = j} = 1 := Fintype.card_unique
      have hW' : Fintype.card W' = Fintype.card {k : Fin (V' + 2) // ¬k = j} :=
        Fintype.card_congr (Equiv.refl _)
      rw [Fintype.card_fin] at hc; omega
    have hpre : ∀ e' : Sym2 W', e' ∈ G'.edgeFinset → ∃ e ∈ G.edgeFinset, e.map π = e' := by
      intro e' he'
      have he'' : e' ∈ (G.map π).edgeSet := SimpleGraph.mem_edgeFinset.mp he'
      rw [← Sym2.mk_fst_out_snd_out e', SimpleGraph.mem_edgeSet] at he''
      obtain ⟨_, u, v, hadj, hu, hv⟩ := he''
      exact ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr hadj, by
        rw [Sym2.map_mk, hu, hv, Sym2.mk_fst_out_snd_out]⟩
    let liftEdge : Sym2 W' → Sym2 (Fin (V' + 2)) :=
      fun e' ↦ if h : e' ∈ G'.edgeFinset then (hpre e' h).choose else s(i, j)
    have hlift_mem : ∀ e' ∈ G'.edgeFinset, liftEdge e' ∈ G.edgeFinset := fun e' h ↦ by
      dsimp only [liftEdge]
      by_cases h0 : e' ∈ G'.edgeFinset
      · rw [dite_eq_left_of_eq_true (eq_true h0)]; exact (hpre e' h0).choose_spec.1
      · exact absurd h h0
    have hlift_map : ∀ e' ∈ G'.edgeFinset, (liftEdge e').map π = e' := fun e' h ↦ by
      dsimp only [liftEdge]
      by_cases h0 : e' ∈ G'.edgeFinset
      · rw [dite_eq_left_of_eq_true (eq_true h0)]; exact (hpre e' h0).choose_spec.2
      · exact absurd h h0
    have hlift_inj : Set.InjOn liftEdge ↑G'.edgeFinset := fun e₁ h₁ e₂ h₂ hEq ↦ by
      have := congrArg (Sym2.map π) hEq; simpa [hlift_map e₁ h₁, hlift_map e₂ h₂] using this
    let mult' : Sym2 W' → ℕ := fun e' ↦ mult (liftEdge e')
    have hmom' : ∀ e' ∈ G'.edgeFinset, α = 0 ∨ mult' e' = 0 ∨ HasAllProfileMoments ψ :=
      fun e' he' ↦ hmom (liftEdge e') (SimpleGraph.mem_edgeFinset.mp (hlift_mem e' he'))
    obtain ⟨C', hC'pos, hC'⟩ :=
      exists_sum_connectedGraph_abs_edgeKernel_le_of_card G' hG' hcard_W' hψ mult' hmom'
    let M : Sym2 (Fin (V' + 2)) → ℝ := fun e ↦ (exists_abs_edgeKernel_le α ψ (mult e)).choose
    have hMpos : ∀ e, 0 < M e := fun e ↦ (exists_abs_edgeKernel_le α ψ (mult e)).choose_spec.1
    have hM : ∀ e x, |edgeKernel α ψ (mult e) x| ≤ M e :=
      fun e ↦ (exists_abs_edgeKernel_le α ψ (mult e)).choose_spec.2
    let C_out : ℝ := ∏ e ∈ G.edgeFinset, max 1 (M e)
    have hC_out_pos : 0 < C_out :=
      Finset.prod_pos fun e _ ↦ lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
    refine ⟨C' * C_out, mul_pos hC'pos hC_out_pos, fun n R hR1 ↦ ?_⟩
    let S_im : Finset (Sym2 (Fin (V' + 2))) := G'.edgeFinset.image liftEdge
    have hS_sub : S_im ⊆ G.edgeFinset := Finset.image_subset_iff.mpr hlift_mem
    have hterm : ∀ s : Fin (V' + 2) → Set.Icc (-(n : ℤ)) n, s i = s j →
        (∏ e ∈ G.edgeFinset, |sym2EdgeKernel α ψ (mult e) R (fun v ↦ (s v : ℤ)) e|) ≤
        C_out * ∏ e' ∈ G'.edgeFinset,
          |sym2EdgeKernel α ψ (mult' e') R (fun w' ↦ (s w'.1 : ℤ)) e'| := by
      intro s hsij
      have hs_comp : ∀ k : Fin (V' + 2), s (π k).1 = s k := fun k ↦ by
        by_cases hk : k = j
        · subst hk; simp [π, hsij]
        · simp [π, hk]
      have hsplit : (∏ e ∈ G.edgeFinset, |sym2EdgeKernel α ψ (mult e) R (fun v ↦ (s v : ℤ)) e|) =
          (∏ e ∈ G.edgeFinset \ S_im, |sym2EdgeKernel α ψ (mult e) R (fun v ↦ (s v : ℤ)) e|) *
          (∏ e ∈ S_im, |sym2EdgeKernel α ψ (mult e) R (fun v ↦ (s v : ℤ)) e|) := by
        rw [← Finset.prod_union disjoint_sdiff_self_left, Finset.sdiff_union_of_subset hS_sub]
      rw [hsplit]
      have h1 : (∏ e ∈ G.edgeFinset \ S_im,
          |sym2EdgeKernel α ψ (mult e) R (fun v ↦ (s v : ℤ)) e|) ≤ C_out :=
        calc (∏ e ∈ G.edgeFinset \ S_im,
              |sym2EdgeKernel α ψ (mult e) R (fun v ↦ (s v : ℤ)) e|)
            ≤ ∏ e ∈ G.edgeFinset \ S_im, max 1 (M e) := by
              gcongr with e _
              conv_lhs =>
                rw [← Sym2.mk_fst_out_snd_out e, sym2EdgeKernel_mk, Sym2.mk_fst_out_snd_out]
              exact (hM e _).trans (le_max_right 1 _)
          _ ≤ ∏ e ∈ G.edgeFinset, max 1 (M e) := by
              have hun : (G.edgeFinset \ S_im) ∪ (G.edgeFinset ∩ S_im) = G.edgeFinset :=
                Finset.sdiff_union_inter G.edgeFinset S_im
              conv_rhs => rw [← hun]
              rw [Finset.prod_union (Finset.disjoint_sdiff_inter G.edgeFinset S_im)]
              exact le_mul_of_one_le_right (Finset.prod_nonneg fun _ _ ↦ by positivity)
                (Finset.one_le_prod₀ fun _ _ ↦ le_max_left 1 _)
      have h2 : (∏ e ∈ S_im, |sym2EdgeKernel α ψ (mult e) R (fun v ↦ (s v : ℤ)) e|) =
          ∏ e' ∈ G'.edgeFinset,
            |sym2EdgeKernel α ψ (mult' e') R (fun w' ↦ (s w'.1 : ℤ)) e'| := by
        rw [Finset.prod_image (fun e₁ h₁ e₂ h₂ hEq ↦ hlift_inj h₁ h₂ hEq)]
        refine Finset.prod_congr rfl fun e' he' ↦ ?_
        have hlift_e := hlift_map e' he'
        conv_lhs => rw [← Sym2.mk_fst_out_snd_out (liftEdge e')]
        rw [← Sym2.mk_fst_out_snd_out (liftEdge e'), Sym2.map_mk] at hlift_e
        conv_rhs => rw [← hlift_e]
        rw [sym2EdgeKernel_mk, sym2EdgeKernel_mk, hs_comp _, hs_comp _, hlift_e]
        dsimp [mult']
        rw [Sym2.mk_fst_out_snd_out]
      rw [h2]; exact mul_le_mul_of_nonneg_right h1 (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
    have hinj_s : Set.InjOn (fun (s : Fin (V' + 2) → Set.Icc (-(n : ℤ)) n) (w' : W') ↦ s w'.1)
        ↑(Finset.univ.filter (fun s : Fin (V' + 2) → Set.Icc (-(n : ℤ)) n ↦ s i = s j)) := by
      intro s₁ h₁ s₂ h₂ hEq
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at h₁ h₂
      ext k
      by_cases hk : k = j
      · subst hk; rw [← h₁, ← h₂]; exact congrArg Subtype.val (congrFun hEq ⟨i, hij.ne⟩)
      · exact congrArg Subtype.val (congrFun hEq ⟨k, hk⟩)
    calc ∑ s ∈ Finset.univ.filter (fun s : Fin (V' + 2) → Set.Icc (-(n : ℤ)) n ↦ s i = s j),
          ∏ e ∈ G.edgeFinset, |sym2EdgeKernel α ψ (mult e) R (fun v ↦ (s v : ℤ)) e|
        ≤ ∑ s ∈ Finset.univ.filter (fun s : Fin (V' + 2) → Set.Icc (-(n : ℤ)) n ↦ s i = s j),
            C_out * ∏ e' ∈ G'.edgeFinset,
              |sym2EdgeKernel α ψ (mult' e') R (fun w' ↦ (s w'.1 : ℤ)) e'| :=
          Finset.sum_le_sum fun s hs ↦ hterm s (Finset.mem_filter.mp hs).2
      _ = C_out * ∑ s ∈ Finset.univ.filter
              (fun s : Fin (V' + 2) → Set.Icc (-(n : ℤ)) n ↦ s i = s j),
            ∏ e' ∈ G'.edgeFinset,
              |sym2EdgeKernel α ψ (mult' e') R (fun w' ↦ (s w'.1 : ℤ)) e'| :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ C_out * ∑ s' : W' → Set.Icc (-(n : ℤ)) n,
            ∏ e' ∈ G'.edgeFinset, |sym2EdgeKernel α ψ (mult' e') R (fun w' ↦ (s' w' : ℤ)) e'| := by
          gcongr
          rw [← Finset.sum_image (f := fun s' : W' → Set.Icc (-(n : ℤ)) n ↦
            ∏ e' ∈ G'.edgeFinset, |sym2EdgeKernel α ψ (mult' e') R (fun w' ↦ (s' w' : ℤ)) e'|)
            hinj_s]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
      _ ≤ C_out * (C' * (2 * (n : ℝ) + 1) * R ^ V') :=
          mul_le_mul_of_nonneg_left (hC' n hR1) hC_out_pos.le
      _ = (C' * C_out) * (2 * (n : ℝ) + 1) * R ^ V' := by ring
  choose C_p hC_p_pos hC_p using hpair
  refine ⟨(∑ p : {p : Fin (V' + 2) × Fin (V' + 2) // p.1 < p.2}, C_p p) + 1,
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun p _ ↦ (hC_p_pos p).le) zero_lt_one,
    fun n R hR1 ↦ ?_⟩
  have hcov : Finset.univ.filter
        (fun s : Fin (V' + 2) → Set.Icc (-(n : ℤ)) n ↦ ¬Function.Injective s) ⊆
      Finset.univ.biUnion (fun p : {p : Fin (V' + 2) × Fin (V' + 2) // p.1 < p.2} ↦
        Finset.univ.filter (fun s : Fin (V' + 2) → Set.Icc (-(n : ℤ)) n ↦ s p.1.1 = s p.1.2)) :=
    fun s hs ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.Injective, not_forall] at hs
      obtain ⟨a, b, hab, hne⟩ := hs
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact Finset.mem_biUnion.mpr
          ⟨⟨(a, b), hlt⟩, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩
      · exact Finset.mem_biUnion.mpr
          ⟨⟨(b, a), hlt⟩, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab.symm⟩⟩
  calc ∑ s ∈ Finset.univ.filter
          (fun s : Fin (V' + 2) → Set.Icc (-(n : ℤ)) n ↦ ¬Function.Injective s),
        ∏ e ∈ G.edgeFinset, |sym2EdgeKernel α ψ (mult e) R (fun v ↦ (s v : ℤ)) e|
      ≤ ∑ p : {p : Fin (V' + 2) × Fin (V' + 2) // p.1 < p.2},
          ∑ s ∈ Finset.univ.filter
              (fun s : Fin (V' + 2) → Set.Icc (-(n : ℤ)) n ↦ s p.1.1 = s p.1.2),
            ∏ e ∈ G.edgeFinset, |sym2EdgeKernel α ψ (mult e) R (fun v ↦ (s v : ℤ)) e| :=
        (Finset.sum_le_sum_of_subset_of_nonneg hcov
          fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ abs_nonneg _).trans
          (sum_biUnion_le_of_nonneg fun _ ↦ Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
    _ ≤ ∑ p : {p : Fin (V' + 2) × Fin (V' + 2) // p.1 < p.2},
          C_p p * (2 * (n : ℝ) + 1) * R ^ V' :=
        Finset.sum_le_sum fun p _ ↦ hC_p p n hR1
    _ ≤ ((∑ p, C_p p) + 1) * (2 * (n : ℝ) + 1) * R ^ V' := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))
          (by positivity)

end Papers.arxiv_2407_11667
