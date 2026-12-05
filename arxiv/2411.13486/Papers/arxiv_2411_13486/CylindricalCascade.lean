module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Valery V. Ryzhikov,
"Around Krygin-Atkinson, Shneiberg theorems, the recurrence with zero integrals",
arXiv:2411.13486 (v1), https://arxiv.org/abs/2411.13486.
Original paper copyright (c) 2024 Valery V. Ryzhikov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Mathlib.Dynamics.BirkhoffSum.Basic
public import Mathlib.Dynamics.Ergodic.Conservative
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import PaperLib.Dynamics.Ergodic.HopfDecomposition

/-!
# Cylindrical Cascades, Sublinear Cocycle Conservativity, and the Krygin–Atkinson Theorem

This module formalizes the discrete-time cylindrical cascade theory from Valery V. Ryzhikov,
*Around Krygin-Atkinson, Shneiberg theorems, the recurrence with zero integrals*
(`arXiv:2411.13486v1`), covering cylindrical cascades over measure-preserving automorphisms,
Weiss's sublinear Birkhoff-sum criterion for conservativity and infinite zero-returns, the
Krygin–Atkinson conservativity and recurrence theorems on probability and finite measure spaces,
second countability of $\sigma$-finite open-positive metric spaces, and topological return with
vanishing Birkhoff sums on metric probability spaces.

## Main declarations

- `cylindricalCascade`,
  `cylindricalCascadeEquiv`: the cylindrical
  cascade $C(x, z) = (S x, z + f(x))$ on $X \times \mathbb{Z}$ and its measurable equivalence when
  $S : X \simeq^{\mathrm{m}} X$ and $f : X \to \mathbb{Z}$ is measurable.
- `cylindricalCascade_iterate`,
  `measurable_cylindricalCascade`,
  `measurePreserving_cylindricalCascade`: iterate formula via Birkhoff
  sums,
  measurability, and preservation of $\mu \times \mu_{\mathrm{cnt}}$.
- `conservative_cylindricalCascade_of_sublinear`,
  `ae_infinite_birkhoffSum_eq_zero_of_sublinear`,
  `ae_infinite_birkhoffSum_eq_zero_of_sublinear'`: conservativity of the
  cylindrical
  cascade and almost-surely infinitely many zero Birkhoff sums under sublinear growth in measure
  $\mu\{x \mid |S_n f(x)| > \varepsilon n\} \to 0$.
- `conservative_cylindricalCascade_of_ergodic`,
  `conservative_cylindricalCascade_of_ergodic_finite`: the Krygin–Atkinson
  theorem
  establishing conservativity of $C$ for an ergodic automorphism $S$ and an integrable zero-mean
  cocycle $f : X \to \mathbb{Z}$ on probability and finite measure spaces.
- `Conservative.ae_infinite_cylindricalCascade_mem_singleton`,
  `ae_infinite_cylindricalCascade_mem_singleton`,
  `ae_exists_strictMono_mem_and_birkhoffSum_eq_zero`,
  `ae_restrict_exists_strictMono_mem_and_birkhoffSum_eq_zero`:
  almost-everywhere
  infinite returns of $(x, z)$ to $B \times \{z\}$ and strictly increasing zero-sum return times to
  $B$.
- `secondCountableTopology_of_isOpenPosMeasure_sigmaFinite`,
  `ae_exists_strictMono_tendsto_and_birkhoffSum_eq_zero`: second
  countability of
  pseudo-metric spaces carrying a $\sigma$-finite open-positive measure, and metric recurrence
  $S^{n_k} x \to x$ along zero-sum times $S_{n_k} f(x) = 0$.
- `not_conservative_cylindricalCascade_const_one`,
  `exists_nontrivial_cylindricalCascade_witness`: hypothesis-sharpness for
  nonzero
  mean and a concrete non-degenerate witness on $\{0, 1\} \subseteq \mathbb{Z}$.

## Source correspondence

- Section 1 (`main.tex` lines 42–46, 57; Russian lines 244–249, 262):
  `cylindricalCascade`,
  `cylindricalCascade_def`,
  `cylindricalCascade_apply`,
  `cylindricalCascade_fst`,
  `cylindricalCascade_snd`,
  `cylindricalCascade_iterate`,
  `cylindricalCascadeEquiv`,
  `coe_cylindricalCascadeEquiv`,
  `cylindricalCascadeEquiv_apply`,
  `cylindricalCascadeEquiv_symm_apply`,
  `measurable_cylindricalCascade`,
  `measurePreserving_cylindricalCascade`.
- Section 1, Krygin–Atkinson theorem and metric corollary (`main.tex` lines 53–63; Russian lines
  257–269): `conservative_cylindricalCascade_of_ergodic`,
  `conservative_cylindricalCascade_of_ergodic_finite`,
  `Conservative.ae_infinite_cylindricalCascade_mem_singleton`,
  `ae_infinite_cylindricalCascade_mem_singleton`,
  `ae_exists_strictMono_mem_and_birkhoffSum_eq_zero`,
  `ae_restrict_exists_strictMono_mem_and_birkhoffSum_eq_zero`,
  `secondCountableTopology_of_isOpenPosMeasure_sigmaFinite`,
  `ae_exists_strictMono_tendsto_and_birkhoffSum_eq_zero`.
- Section 3, Theorem D and Weiss sublinear cocycle conservativity (`main.tex` lines 184–190;
  Russian lines 401–407): `conservative_cylindricalCascade_of_sublinear`,
  `ae_infinite_birkhoffSum_eq_zero_of_sublinear`,
  `ae_infinite_birkhoffSum_eq_zero_of_sublinear'`.

-/

@[expose] public section

open Filter Function Set TopologicalSpace
open scoped ENNReal Topology

namespace Papers.arxiv_2411_13486

open MeasureTheory

/-! ### 1. Cylindrical Cascade and Measure Preservation -/

/-- The cylindrical cascade `C : X × ℤ → X × ℤ` over a base transformation `S : X → X` with
integer-valued cocycle `f : X → ℤ`, mapping `(x, z)` to `(S x, z + f x)`. -/
def cylindricalCascade {X : Type*} (S : X → X) (f : X → ℤ) (p : X × ℤ) : X × ℤ :=
  (S p.1, p.2 + f p.1)

/-- Definitional unfolding of `cylindricalCascade`. -/
lemma cylindricalCascade_def {X : Type*} (S : X → X) (f : X → ℤ) (p : X × ℤ) :
    cylindricalCascade S f p = (S p.1, p.2 + f p.1) := rfl

/-- Pointwise evaluation of `cylindricalCascade` on a pair `(x, z)`. -/
@[simp, grind =]
lemma cylindricalCascade_apply {X : Type*} (S : X → X) (f : X → ℤ) (x : X) (z : ℤ) :
    cylindricalCascade S f (x, z) = (S x, z + f x) := rfl

/-- First coordinate of `cylindricalCascade`. -/
@[simp, grind =]
lemma cylindricalCascade_fst {X : Type*} (S : X → X) (f : X → ℤ) (p : X × ℤ) :
    (cylindricalCascade S f p).1 = S p.1 := rfl

/-- Second coordinate of `cylindricalCascade`. -/
@[simp, grind =]
lemma cylindricalCascade_snd {X : Type*} (S : X → X) (f : X → ℤ) (p : X × ℤ) :
    (cylindricalCascade S f p).2 = p.2 + f p.1 := rfl

/-- The `n`-th iterate of `cylindricalCascade S f` shifts the integer fiber by the Birkhoff sum
`birkhoffSum S f n x` over the `n`-th base iterate `S^[n] x`. -/
@[simp, grind =]
theorem cylindricalCascade_iterate {X : Type*} (S : X → X) (f : X → ℤ) (n : ℕ) (x : X) (z : ℤ) :
    (cylindricalCascade S f)^[n] (x, z) = (S^[n] x, z + birkhoffSum S f n x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', ih, cylindricalCascade_apply, iterate_succ_apply',
      birkhoffSum_succ, Pi.add_apply, comp_apply, add_assoc]

/-- Measurability of `cylindricalCascade S f` when `S` and `f` are measurable. -/
theorem measurable_cylindricalCascade {X : Type*} [MeasurableSpace X] {S : X → X}
    (hS : Measurable S) {f : X → ℤ} (hf : Measurable f) :
    Measurable (cylindricalCascade S f) :=
  (hS.comp measurable_fst).prodMk (measurable_snd.add (hf.comp measurable_fst))

/-- Measurable equivalence on `X × ℤ` induced by a measurable automorphism `S : X ≃ᵐ X` and a
measurable integer cocycle `f : X → ℤ`, with inverse `(x, z) ↦ (S.symm x, z - f (S.symm x))`. -/
def cylindricalCascadeEquiv {X : Type*} [MeasurableSpace X] (S : X ≃ᵐ X) {f : X → ℤ}
    (hf : Measurable f) : (X × ℤ) ≃ᵐ (X × ℤ) where
  toFun := cylindricalCascade S f
  invFun p := (S.symm p.1, p.2 - f (S.symm p.1))
  left_inv p := by
    rcases p with ⟨x, z⟩
    simp [cylindricalCascade]
  right_inv p := by
    rcases p with ⟨x, z⟩
    simp [cylindricalCascade]
  measurable_toFun := measurable_cylindricalCascade S.measurable hf
  measurable_invFun :=
    (S.symm.measurable.comp measurable_fst).prodMk
      (measurable_snd.sub (hf.comp (S.symm.measurable.comp measurable_fst)))

/-- Underlying function of `cylindricalCascadeEquiv`. -/
lemma coe_cylindricalCascadeEquiv {X : Type*} [MeasurableSpace X] (S : X ≃ᵐ X) {f : X → ℤ}
    (hf : Measurable f) :
    (cylindricalCascadeEquiv S hf : X × ℤ → X × ℤ) = cylindricalCascade S f := rfl

/-- Evaluation of `cylindricalCascadeEquiv`. -/
@[simp, grind =]
lemma cylindricalCascadeEquiv_apply {X : Type*} [MeasurableSpace X] (S : X ≃ᵐ X) {f : X → ℤ}
    (hf : Measurable f) (p : X × ℤ) :
    cylindricalCascadeEquiv S hf p = cylindricalCascade S f p := rfl

/-- Evaluation of the inverse `(cylindricalCascadeEquiv S hf).symm`. -/
@[simp, grind =]
lemma cylindricalCascadeEquiv_symm_apply {X : Type*} [MeasurableSpace X] (S : X ≃ᵐ X) {f : X → ℤ}
    (hf : Measurable f) (p : X × ℤ) :
    (cylindricalCascadeEquiv S hf).symm p = (S.symm p.1, p.2 - f (S.symm p.1)) := rfl

/-- If `S : X → X` preserves a `σ`-finite measure `μ` and `f : X → ℤ` is measurable, then
`cylindricalCascade S f` preserves the product `μ.prod Measure.count` with counting measure on `ℤ`.
-/
theorem measurePreserving_cylindricalCascade {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [SigmaFinite μ] {S : X → X} (hS : MeasurePreserving S μ μ) {f : X → ℤ} (hf : Measurable f) :
    MeasurePreserving (cylindricalCascade S f) (μ.prod Measure.count) (μ.prod Measure.count) := by
  let shear : X × ℤ → X × ℤ := fun p ↦ (p.1, p.2 + f p.1)
  have hshear_meas : Measurable shear :=
    measurable_fst.prodMk (measurable_snd.add (hf.comp measurable_fst))
  have hshear_mp : MeasurePreserving shear (μ.prod Measure.count) (μ.prod Measure.count) := by
    refine ⟨hshear_meas, Measure.ext fun E hE ↦ ?_⟩
    rw [Measure.map_apply hshear_meas hE, Measure.prod_apply (hshear_meas hE),
      Measure.prod_apply hE]
    refine lintegral_congr fun x ↦ ?_
    have hpre : Prod.mk x ⁻¹' (shear ⁻¹' E) =
        (Equiv.addRight (f x)).symm '' (Prod.mk x ⁻¹' E) := by
      ext z
      simp [shear, Equiv.addRight]
    rw [hpre, Measure.count_injective_image (Equiv.addRight (f x)).symm.injective]
  have hbase_mp : MeasurePreserving (Prod.map S (id : ℤ → ℤ))
      (μ.prod Measure.count) (μ.prod Measure.count) :=
    hS.prod (MeasurePreserving.id Measure.count)
  have hcomp : Prod.map S (id : ℤ → ℤ) ∘ shear = cylindricalCascade S f := by
    ext ⟨x, z⟩ <;> rfl
  exact hcomp ▸ hbase_mp.comp hshear_mp

/-! ### 2. Slicing Product Null Sets and General Cylindrical Recurrence -/

private lemma ae_all_int_of_ae_prod_count {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {P : X × ℤ → Prop} (hp : ∀ᵐ p ∂(μ.prod Measure.count), P p) :
    ∀ᵐ x ∂μ, ∀ z : ℤ, P (x, z) := by
  obtain ⟨M, hsub, hMm, hM0⟩ := exists_measurable_superset_of_null hp
  rw [Measure.prod_apply hMm, lintegral_eq_zero_iff (measurable_measure_prodMk_left hMm)] at hM0
  filter_upwards [hM0] with x hx z
  simp only [Pi.zero_apply, Measure.count_eq_zero_iff] at hx
  by_contra hnot
  have hmem : z ∈ Prod.mk x ⁻¹' M := hsub hnot
  rw [hx] at hmem
  exact hmem

/-- For any conservative cylindrical cascade `cylindricalCascade S f` on `(X × ℤ, μ × #)`, any
measurable set `B ⊆ X`, and any height `z : ℤ`, for `μ`-almost every `x ∈ B` the orbit of `(x, z)`
returns to `B ×ˢ {z}` at infinitely many positive times `n ≥ 1`. -/
theorem Conservative.ae_infinite_cylindricalCascade_mem_singleton {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {S : X → X} {f : X → ℤ}
    (hC : Conservative (cylindricalCascade S f) (μ.prod Measure.count))
    {B : Set X} (hB : MeasurableSet B) (z : ℤ) :
    ∀ᵐ x ∂μ, x ∈ B →
      {n : ℕ | 1 ≤ n ∧ (cylindricalCascade S f)^[n] (x, z) ∈ B ×ˢ ({z} : Set ℤ)}.Infinite := by
  have hrec := hC.ae_mem_imp_frequently_image_mem
    (hB.prod (measurableSet_singleton z)).nullMeasurableSet
  filter_upwards [ae_all_int_of_ae_prod_count hrec] with x hx hxB
  have hfreq : ∃ᶠ n in atTop, (cylindricalCascade S f)^[n] (x, z) ∈ B ×ˢ ({z} : Set ℤ) :=
    hx z ⟨hxB, rfl⟩
  rw [Nat.frequently_atTop_iff_infinite] at hfreq
  refine (hfreq.sdiff (finite_singleton 0)).mono fun n hn ↦ ?_
  exact ⟨Nat.one_le_iff_ne_zero.mpr hn.2, hn.1⟩

private lemma exists_strictMono_of_infinite {P : ℕ → Prop}
    (hinf : {n : ℕ | 1 ≤ n ∧ P n}.Infinite) :
    ∃ nk : ℕ → ℕ, StrictMono nk ∧ ∀ k, 1 ≤ nk k ∧ P (nk k) := by
  classical
  have hstep (m : ℕ) : ∃ n, m < n ∧ 1 ≤ n ∧ P n := by
    obtain ⟨n, hn, hgt⟩ := hinf.exists_gt m
    exact ⟨n, hgt, hn⟩
  choose next hnext_gt hnext_mem using hstep
  refine ⟨fun k ↦ Nat.rec (next 0) (fun _ prev ↦ next prev) k,
    strictMono_nat_of_lt_succ fun k ↦ hnext_gt _, fun k ↦ ?_⟩
  cases k with
  | zero => exact hnext_mem 0
  | succ _ => exact hnext_mem _

/-! ### 3. Weiss Sublinear Cocycle Conservativity and Zero-Sum Recurrence -/

private lemma measurable_birkhoffSum_int {X : Type*} [MeasurableSpace X] {S : X → X}
    (hS : Measurable S) {f : X → ℤ} (hf : Measurable f) (n : ℕ) :
    Measurable (birkhoffSum S f n) := by
  unfold birkhoffSum
  exact Finset.measurable_sum _ fun k _ ↦ hf.comp (hS.iterate k)

private lemma image_iterate_measurableEquiv_eq_preimage {Y : Type*} [MeasurableSpace Y]
    (e : Y ≃ᵐ Y) (n : ℕ) (A : Set Y) :
    (e : Y → Y)^[n] '' A = (e.symm : Y → Y)^[n] ⁻¹' A := by
  have hleft : LeftInverse (e.symm : Y → Y) (e : Y → Y) := e.left_inv
  have hright : RightInverse (e.symm : Y → Y) (e : Y → Y) := e.right_inv
  ext y
  simp only [mem_image, mem_preimage]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [hleft.iterate n x]
  · intro hy
    exact ⟨(e.symm : Y → Y)^[n] y, hy, hright.iterate n y⟩

private lemma pairwiseDisjoint_image_iterate_of_isWanderingSet {Y : Type*} (e : Y ≃ Y)
    {W : Set Y} (hW : IsWanderingSet e W) :
    PairwiseDisjoint univ (fun n : ℕ ↦ (e : Y → Y)^[n] '' W) := by
  intro i hi j hj hij
  wlog hlt : i < j generalizing i j
  · exact (this hj hi hij.symm (hij.lt_or_gt.resolve_left hlt)).symm
  refine disjoint_left.mpr ?_
  rintro _ ⟨x, hxW, rfl⟩ ⟨y, hyW, hy_eq⟩
  have hiter : (e : Y → Y)^[j] y = (e : Y → Y)^[i] ((e : Y → Y)^[j - i] y) := by
    rw [← iterate_add_apply, Nat.add_sub_of_le hlt.le]
  rw [hiter] at hy_eq
  have hxy : x = (e : Y → Y)^[j - i] y := (e.injective.iterate i) hy_eq.symm
  exact (isWanderingSet_iff_forall_iterate_notMem.mp hW) y hyW (j - i) (by omega) (hxy ▸ hxW)

/-- **Weiss's Sublinear Cocycle Conservativity Criterion.** Let `S : X ≃ᵐ X` be a
probability-preserving measurable automorphism of `(X, μ)` and `f : X → ℤ` a measurable cocycle
whose Birkhoff sums grow sublinearly in measure: for every `ε > 0`,
`μ {x | ε * n < |birkhoffSum S f n x|} → 0` as `n → ∞`. Then the cylindrical cascade
`cylindricalCascade S f` is conservative with respect to `μ.prod Measure.count`. -/
theorem conservative_cylindricalCascade_of_sublinear {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (S : X ≃ᵐ X) (hS : MeasurePreserving S μ μ)
    {f : X → ℤ} (hf : Measurable f)
    (hsub : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ ↦ μ {x : X | ε * (n : ℝ) < |(↑(birkhoffSum S f n x) : ℝ)|})
        atTop (𝓝 0)) :
    Conservative (cylindricalCascade S f) (μ.prod Measure.count) := by
  let ν : Measure (X × ℤ) := μ.prod Measure.count
  let C : (X × ℤ) ≃ᵐ (X × ℤ) := cylindricalCascadeEquiv S hf
  have hC_mp : MeasurePreserving C ν ν := measurePreserving_cylindricalCascade hS hf
  rw [← coe_cylindricalCascadeEquiv S hf,
    hC_mp.quasiMeasurePreserving.conservative_iff_forall_isWanderingSet_null]
  intro W hWm hWw
  by_contra hνW
  have hex_z : ∃ z₀ : ℤ, ν (W ∩ (univ ×ˢ ({z₀} : Set ℤ))) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hcov : W ⊆ ⋃ z₀ : ℤ, W ∩ (univ ×ˢ ({z₀} : Set ℤ)) := fun ⟨x, z⟩ hp ↦
      mem_iUnion.mpr ⟨z, hp, trivial, rfl⟩
    exact hνW (measure_mono_null hcov (measure_iUnion_null hall))
  obtain ⟨z₀, hz₀⟩ := hex_z
  let B : Set X := (fun x : X ↦ (x, z₀)) ⁻¹' W
  have hBm : MeasurableSet B := hWm.preimage (measurable_id.prodMk measurable_const)
  let W' : Set (X × ℤ) := B ×ˢ ({z₀} : Set ℤ)
  have hW'_eq : W' = W ∩ (univ ×ˢ ({z₀} : Set ℤ)) := by
    ext ⟨x, z⟩
    simp only [W', B, mem_prod, mem_preimage, mem_singleton_iff, mem_inter_iff, mem_univ, true_and]
    exact ⟨fun ⟨hx, hz⟩ ↦ ⟨hz ▸ hx, hz⟩, fun ⟨hxz, hz⟩ ↦ ⟨hz ▸ hxz, hz⟩⟩
  have hW'w : IsWanderingSet C W' := hWw.mono (hW'_eq.symm ▸ inter_subset_left)
  have hμB_ne : μ B ≠ 0 := by
    have hprod : ν W' = μ B := by
      rw [Measure.prod_prod, Measure.count_singleton, mul_one]
    exact hprod ▸ hW'_eq ▸ hz₀
  let p : ℝ := μ.real B
  have hp_pos : 0 < p := ENNReal.toReal_pos hμB_ne (measure_ne_top μ B)
  let ε : ℝ := p / 4
  have hε : 0 < ε := by positivity
  let Bad : ℕ → Set X := fun n ↦ {x : X | ε * (n : ℝ) < |(↑(birkhoffSum S f n x) : ℝ)|}
  let Good : ℕ → Set X := fun n ↦ B \ Bad n
  have hBad_meas (n : ℕ) : MeasurableSet (Bad n) :=
    measurableSet_lt measurable_const
      (continuous_abs.measurable.comp
        ((measurable_from_top.comp (measurable_birkhoffSum_int S.measurable hf n)) :
          Measurable fun x ↦ (↑(birkhoffSum S f n x) : ℝ)))
  have hGood_meas (n : ℕ) : MeasurableSet (Good n) := hBm.diff (hBad_meas n)
  have hBad_tendsto : Tendsto (fun n : ℕ ↦ μ.real (Bad n)) atTop (𝓝 0) := by
    have h := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp (hsub ε hε)
    simpa only [Function.comp_def, measureReal_def, ENNReal.toReal_zero] using h
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (hBad_tendsto.eventually (gt_mem_nhds (by positivity : 0 < p / 4)))
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (((3 * p / 4) * (N₀ : ℝ) + 1) / (p / 4))
  let N : ℕ := max (N₀ + 1) N₁
  have hN₀_le : N₀ ≤ N := Nat.le_of_succ_le (le_max_left _ _)
  have hN₁_le : N₁ ≤ N := le_max_right _ _
  let M : ℕ := ⌊ε * (N : ℝ)⌋₊
  let boxZ : Finset ℤ := Finset.Icc (z₀ - (M : ℤ)) (z₀ + (M : ℤ))
  let R : Set (X × ℤ) := univ ×ˢ (boxZ : Set ℤ)
  have hRm : MeasurableSet R := MeasurableSet.univ.prod boxZ.measurableSet
  have hbox_card : boxZ.card = 2 * M + 1 := by
    rw [Int.card_Icc]
    omega
  have hνR : ν R = ((2 * M + 1 : ℕ) : ℝ≥0∞) := by
    rw [Measure.prod_prod, measure_univ, one_mul, Measure.count_apply_finset, hbox_card]
  have hνR_ne_top : ν R ≠ ⊤ := hνR ▸ ENNReal.natCast_ne_top (2 * M + 1)
  have hM_le : (M : ℝ) ≤ ε * (N : ℝ) := Nat.floor_le (by positivity)
  have hνR_real_le : ν.real R ≤ (p / 2) * (N : ℝ) + 1 := by
    rw [measureReal_def, hνR, ENNReal.toReal_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_two,
      Nat.cast_one]
    dsimp only [ε] at hM_le
    linarith
  let A : ℕ → Set (X × ℤ) := fun n ↦ (C : X × ℤ → X × ℤ)^[n] '' W' ∩ R
  have hAm (n : ℕ) : MeasurableSet (A n) := by
    dsimp only [A]
    rw [image_iterate_measurableEquiv_eq_preimage C n W']
    exact (C.symm.measurable.iterate n (hBm.prod (measurableSet_singleton z₀))).inter hRm
  have hA_disj : PairwiseDisjoint univ A :=
    (pairwiseDisjoint_image_iterate_of_isWanderingSet C.toEquiv hW'w).mono
      fun _ ↦ inter_subset_left
  have hA_ne_top (n : ℕ) : ν (A n) ≠ ⊤ :=
    ne_top_of_le_ne_top hνR_ne_top (measure_mono inter_subset_right)
  have hA_lower : ∀ n ∈ Finset.Ico N₀ N, 3 * p / 4 ≤ ν.real (A n) := by
    intro n hn
    obtain ⟨hn_ge, hn_lt⟩ := Finset.mem_Ico.mp hn
    let G : Set (X × ℤ) := Good n ×ˢ ({z₀} : Set ℤ)
    have hGm : MeasurableSet G := (hGood_meas n).prod (measurableSet_singleton z₀)
    have hG_sub_A : (C : X × ℤ → X × ℤ)^[n] '' G ⊆ A n := by
      rintro _ ⟨⟨x, z⟩, ⟨⟨hxB, hx_not_bad⟩, hz : z = z₀⟩, rfl⟩
      subst z
      refine ⟨⟨(x, z₀), ⟨hxB, rfl⟩, rfl⟩, trivial, ?_⟩
      rw [coe_cylindricalCascadeEquiv, cylindricalCascade_iterate]
      simp only [boxZ, Finset.mem_coe, Finset.mem_Icc]
      have habs_le : |(↑(birkhoffSum S f n x) : ℝ)| ≤ ε * (N : ℝ) := by
        have h1 : |(↑(birkhoffSum S f n x) : ℝ)| ≤ ε * (n : ℝ) := not_lt.mp hx_not_bad
        have h2 : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hn_lt.le
        exact h1.trans (mul_le_mul_of_nonneg_left h2 hε.le)
      have hnatAbs_le : (birkhoffSum S f n x).natAbs ≤ M := by
        refine Nat.le_floor ?_
        have hcast :
            (((birkhoffSum S f n x).natAbs : ℕ) : ℝ) = |(↑(birkhoffSum S f n x) : ℝ)| := by
          rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
        exact hcast.trans_le habs_le
      have hint_le : |(birkhoffSum S f n x)| ≤ (M : ℤ) := by
        rw [← Int.natCast_natAbs]
        exact Int.ofNat_le.mpr hnatAbs_le
      obtain ⟨hlow, hhigh⟩ := abs_le.mp hint_le
      omega
    have hν_image : ν ((C : X × ℤ → X × ℤ)^[n] '' G) = μ (Good n) := by
      have himg_meas : MeasurableSet ((C : X × ℤ → X × ℤ)^[n] '' G) := by
        rw [image_iterate_measurableEquiv_eq_preimage C n G]
        exact C.symm.measurable.iterate n hGm
      have hpre := (hC_mp.iterate n).measure_preimage himg_meas.nullMeasurableSet
      rw [preimage_image_eq G (C.injective.iterate n)] at hpre
      rw [← hpre, Measure.prod_prod, Measure.count_singleton, mul_one]
    have hGood_real : 3 * p / 4 ≤ μ.real (Good n) := by
      have hcov : B ⊆ Good n ∪ Bad n := fun x hx ↦ by
        by_cases hxbad : x ∈ Bad n
        · exact Or.inr hxbad
        · exact Or.inl ⟨hx, hxbad⟩
      have hp_le : p ≤ μ.real (Good n) + μ.real (Bad n) :=
        (measureReal_mono hcov (measure_ne_top μ _)).trans (measureReal_union_le _ _)
      have hbad_lt : μ.real (Bad n) < p / 4 := hN₀ n hn_ge
      linarith
    calc
      3 * p / 4 ≤ μ.real (Good n) := hGood_real
      _ = ν.real ((C : X × ℤ → X × ℤ)^[n] '' G) := by
        simp only [measureReal_def, hν_image]
      _ ≤ ν.real (A n) := measureReal_mono hG_sub_A (hA_ne_top n)
  have hsum_lower : ((N : ℝ) - (N₀ : ℝ)) * (3 * p / 4) ≤ ∑ n ∈ Finset.Ico N₀ N, ν.real (A n) := by
    calc
      ((N : ℝ) - (N₀ : ℝ)) * (3 * p / 4)
          = ((Finset.Ico N₀ N).card : ℝ) * (3 * p / 4) := by
            rw [Nat.card_Ico, Nat.cast_sub hN₀_le]
      _ = ∑ _n ∈ Finset.Ico N₀ N, (3 * p / 4) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ Finset.Ico N₀ N, ν.real (A n) := Finset.sum_le_sum hA_lower
  have hsum_upper : ∑ n ∈ Finset.Ico N₀ N, ν.real (A n) ≤ ν.real R := by
    have h_enn : ∑ n ∈ Finset.Ico N₀ N, ν (A n) ≤ ν R := by
      rw [← measure_biUnion_finset (hA_disj.subset (subset_univ _)) fun n _ ↦ hAm n]
      exact measure_mono (iUnion₂_subset fun _ _ ↦ inter_subset_right)
    calc
      ∑ n ∈ Finset.Ico N₀ N, ν.real (A n)
          = (∑ n ∈ Finset.Ico N₀ N, ν (A n)).toReal :=
            (ENNReal.toReal_sum fun n _ ↦ hA_ne_top n).symm
      _ ≤ ν.real R := ENNReal.toReal_mono hνR_ne_top h_enn
  have hcomb : ((N : ℝ) - (N₀ : ℝ)) * (3 * p / 4) ≤ (p / 2) * (N : ℝ) + 1 :=
    hsum_lower.trans (hsum_upper.trans hνR_real_le)
  have hN_gt : ((3 * p / 4) * (N₀ : ℝ) + 1) / (p / 4) < (N : ℝ) :=
    hN₁.trans_le (Nat.cast_le.mpr hN₁_le)
  have hN_mul := (div_lt_iff₀ (by positivity : 0 < p / 4)).mp hN_gt
  linarith

/-- If `S : X ≃ᵐ X` preserves a probability measure `μ` and the integer cocycle `f : X → ℤ`
satisfies the sublinear Birkhoff-sum growth condition
`μ {x | ε * n < |birkhoffSum S f n x|} → 0` for every `ε > 0`, then for `μ`-almost every `x`,
`birkhoffSum S f n x = 0` holds for infinitely many positive times `n ≥ 1`. -/
theorem ae_infinite_birkhoffSum_eq_zero_of_sublinear {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (S : X ≃ᵐ X) (hS : MeasurePreserving S μ μ)
    {f : X → ℤ} (hf : Measurable f)
    (hsub : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ ↦ μ {x : X | ε * (n : ℝ) < |(↑(birkhoffSum S f n x) : ℝ)|})
        atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, {n : ℕ | 1 ≤ n ∧ birkhoffSum S f n x = 0}.Infinite := by
  have hC := conservative_cylindricalCascade_of_sublinear S hS hf hsub
  filter_upwards [Conservative.ae_infinite_cylindricalCascade_mem_singleton hC
    MeasurableSet.univ 0] with x hx
  refine (hx trivial).mono fun n hn ↦ ?_
  simpa using hn

/-- Variant of `ae_infinite_birkhoffSum_eq_zero_of_sublinear` without the
`1 ≤ n`
guard: under sublinear Birkhoff-sum growth in measure, `{n : ℕ | birkhoffSum S f n x = 0}` is
infinite for `μ`-almost every `x`. -/
theorem ae_infinite_birkhoffSum_eq_zero_of_sublinear' {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (S : X ≃ᵐ X) (hS : MeasurePreserving S μ μ)
    {f : X → ℤ} (hf : Measurable f)
    (hsub : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ ↦ μ {x : X | ε * (n : ℝ) < |(↑(birkhoffSum S f n x) : ℝ)|})
        atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, {n : ℕ | birkhoffSum S f n x = 0}.Infinite := by
  filter_upwards [ae_infinite_birkhoffSum_eq_zero_of_sublinear S hS hf hsub] with x hx
  exact hx.mono fun _ hn ↦ (mem_ofPred_eq.mp hn).2

/-! ### 4. Krygin–Atkinson Theorem and Return Consequences -/

private lemma birkhoffSum_intCast_eq {X : Type*} (S : X → X) (f : X → ℤ) (n : ℕ) (x : X) :
    (↑(birkhoffSum S f n x) : ℝ) = birkhoffSum S (fun y ↦ (f y : ℝ)) n x := by
  simp [birkhoffSum]

/-- **Krygin–Atkinson Theorem (Probability-Space Form).** For an ergodic probability-preserving
automorphism `S : X ≃ᵐ X` on `(X, μ)` and a measurable, integrable cocycle `f : X → ℤ` with zero
mean `∫ x, (f x : ℝ) ∂μ = 0`, the cylindrical cascade `cylindricalCascade S f` is conservative
with respect to `μ.prod Measure.count`. -/
theorem conservative_cylindricalCascade_of_ergodic {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (S : X ≃ᵐ X) (hS : Ergodic S μ)
    {f : X → ℤ} (hf : Measurable f) (hf_int : Integrable (fun x ↦ (f x : ℝ)) μ)
    (hf_mean : ∫ x, (f x : ℝ) ∂μ = 0) :
    Conservative (cylindricalCascade S f) (μ.prod Measure.count) := by
  refine conservative_cylindricalCascade_of_sublinear S hS.toMeasurePreserving hf fun ε hε ↦ ?_
  let g : X → ℝ := fun x ↦ (f x : ℝ)
  have h_ae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ birkhoffAverage ℝ S g n x) atTop (𝓝 0) := by
    simpa only [hf_mean] using hS.ae_tendsto_birkhoffAverage_integral hf_int
  let E : ℕ → Set X := fun n ↦ {x : X | ε * (n : ℝ) < |(↑(birkhoffSum S f n x) : ℝ)|}
  let Tail : ℕ → Set X := fun N ↦ ⋃ k : ℕ, E (N + k)
  have hEm (n : ℕ) : MeasurableSet (E n) :=
    measurableSet_lt measurable_const
      (continuous_abs.measurable.comp
        ((measurable_from_top.comp (measurable_birkhoffSum_int S.measurable hf n)) :
          Measurable fun x ↦ (↑(birkhoffSum S f n x) : ℝ)))
  have hTail_meas (N : ℕ) : MeasurableSet (Tail N) :=
    MeasurableSet.iUnion fun k ↦ hEm (N + k)
  have hTail_anti : Antitone Tail := fun M N hMN x hx ↦ by
    rcases mem_iUnion.mp hx with ⟨k, hxk⟩
    exact mem_iUnion.mpr ⟨(N - M) + k, by rwa [← add_assoc, Nat.add_sub_of_le hMN]⟩
  have hInter_null : μ (⋂ N : ℕ, Tail N) = 0 := by
    refine measure_mono_null (s := ⋂ N : ℕ, Tail N)
      (t := {x : X | ¬ Tendsto (fun n ↦ birkhoffAverage ℝ S g n x) atTop (𝓝 0)}) (fun x hx ht ↦ ?_)
      h_ae
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (ht.eventually (Metric.ball_mem_nhds 0 hε))
    rcases mem_iUnion.mp (mem_iInter.mp hx (max N₀ 1)) with ⟨k, hxk⟩
    set n : ℕ := max N₀ 1 + k
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_ge : N₀ ≤ n := le_trans (le_max_left _ _) (Nat.le_add_right _ _)
    have havg_lt : |birkhoffAverage ℝ S g n x| < ε := by
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hN₀ n hn_ge
    have hsum_gt : ε * (n : ℝ) < |birkhoffSum S g n x| := by
      simpa only [E, mem_ofPred_eq, birkhoffSum_intCast_eq] using hxk
    have hsum_eq : |birkhoffSum S g n x| = |birkhoffAverage ℝ S g n x| * (n : ℝ) := by
      rw [birkhoffAverage, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hn_pos, mul_comm _ (n : ℝ),
        ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
    linarith [mul_lt_mul_of_pos_right havg_lt hn_pos]
  have htend_tail : Tendsto (fun N : ℕ ↦ μ (Tail N)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop
      (fun N ↦ (hTail_meas N).nullMeasurableSet) hTail_anti ⟨0, measure_ne_top μ _⟩
    simpa only [Function.comp_def, hInter_null] using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_tail
    (fun _ ↦ zero_le) fun N ↦
      measure_mono fun x hx ↦ mem_iUnion.mpr ⟨0, by simpa only [Nat.add_zero] using hx⟩

/-- **Krygin–Atkinson Theorem (Finite-Measure Form).** For an ergodic automorphism `S : X ≃ᵐ X`
preserving an arbitrary finite measure `μ` and a measurable, integrable cocycle `f : X → ℤ` with
`∫ x, (f x : ℝ) ∂μ = 0`, `cylindricalCascade S f` is conservative with respect to
`μ.prod Measure.count`. -/
theorem conservative_cylindricalCascade_of_ergodic_finite {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] (S : X ≃ᵐ X) (hS : Ergodic S μ)
    {f : X → ℤ} (hf : Measurable f) (hf_int : Integrable (fun x ↦ (f x : ℝ)) μ)
    (hf_mean : ∫ x, (f x : ℝ) ∂μ = 0) :
    Conservative (cylindricalCascade S f) (μ.prod Measure.count) := by
  rcases eq_zero_or_neZero μ with rfl | hμ
  · rw [Measure.zero_prod]
    exact ⟨⟨(measurable_cylindricalCascade S.measurable hf).aemeasurable, by simp⟩,
      fun _ _ h0 ↦ (h0 rfl).elim⟩
  · have hμ_univ_ne_zero : μ univ ≠ 0 := mt Measure.measure_univ_eq_zero.mp (NeZero.ne μ)
    have hμ_univ_ne_top : μ univ ≠ ⊤ := measure_ne_top μ univ
    let c : ℝ≥0∞ := (μ univ)⁻¹
    have hc_ne_zero : c ≠ 0 := ENNReal.inv_ne_zero.mpr hμ_univ_ne_top
    have hc_ne_top : c ≠ ⊤ := ENNReal.inv_ne_top.mpr hμ_univ_ne_zero
    let μ₀ : Measure X := c • μ
    have hprob : IsProbabilityMeasure μ₀ :=
      ⟨by simp [μ₀, c, ENNReal.inv_mul_cancel hμ_univ_ne_zero hμ_univ_ne_top]⟩
    have hS₀ : Ergodic S μ₀ := hS.smul_measure c
    have hf_int₀ : Integrable (fun x ↦ (f x : ℝ)) μ₀ := hf_int.smul_measure hc_ne_top
    have hf_mean₀ : ∫ x, (f x : ℝ) ∂μ₀ = 0 := by
      rw [integral_smul_measure, hf_mean, smul_zero]
    have hC₀ : Conservative (cylindricalCascade S f) (μ₀.prod Measure.count) :=
      conservative_cylindricalCascade_of_ergodic S hS₀ hf hf_int₀ hf_mean₀
    have hprod_eq : μ₀.prod (Measure.count : Measure ℤ) = c • (μ.prod Measure.count) := by
      ext E hE
      simp only [μ₀, Measure.prod_apply hE, lintegral_smul_measure, smul_apply, smul_eq_mul]
    rw [hprod_eq] at hC₀
    exact hC₀.congr_ae (Measure.ae_ennreal_smul_measure_eq hc_ne_zero _)

/-- Under the hypotheses of the Krygin–Atkinson theorem, for any measurable set `B ⊆ X` and any
`z : ℤ`, for `μ`-almost every `x ∈ B` the trajectory `(cylindricalCascade S f)^[n] (x, z)` returns
to `B ×ˢ {z}` at infinitely many positive times `n ≥ 1`. -/
theorem ae_infinite_cylindricalCascade_mem_singleton {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (S : X ≃ᵐ X) (hS : Ergodic S μ)
    {f : X → ℤ} (hf : Measurable f) (hf_int : Integrable (fun x ↦ (f x : ℝ)) μ)
    (hf_mean : ∫ x, (f x : ℝ) ∂μ = 0) {B : Set X} (hB : MeasurableSet B) (z : ℤ) :
    ∀ᵐ x ∂μ, x ∈ B →
      {n : ℕ | 1 ≤ n ∧ (cylindricalCascade S f)^[n] (x, z) ∈ B ×ˢ ({z} : Set ℤ)}.Infinite :=
  Conservative.ae_infinite_cylindricalCascade_mem_singleton
    (conservative_cylindricalCascade_of_ergodic S hS hf hf_int hf_mean) hB z

/-- Return-time subsequence form of the Krygin–Atkinson theorem: for an ergodic
probability-preserving automorphism `S : X ≃ᵐ X`, an integrable zero-mean cocycle `f : X → ℤ`, and
any measurable set `B ⊆ X`, for `μ`-almost every `x ∈ B` there exists a strictly increasing
sequence `nk : ℕ → ℕ` of positive times along which `S^[nk k] x ∈ B` and
`birkhoffSum S f (nk k) x = 0`. -/
theorem ae_exists_strictMono_mem_and_birkhoffSum_eq_zero {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (S : X ≃ᵐ X) (hS : Ergodic S μ)
    {f : X → ℤ} (hf : Measurable f) (hf_int : Integrable (fun x ↦ (f x : ℝ)) μ)
    (hf_mean : ∫ x, (f x : ℝ) ∂μ = 0) {B : Set X} (hB : MeasurableSet B) :
    ∀ᵐ x ∂μ, x ∈ B → ∃ nk : ℕ → ℕ, StrictMono nk ∧
      ∀ k, 1 ≤ nk k ∧ S^[nk k] x ∈ B ∧ birkhoffSum S f (nk k) x = 0 := by
  filter_upwards [ae_infinite_cylindricalCascade_mem_singleton S hS hf hf_int hf_mean hB 0]
    with x hx hxB
  refine exists_strictMono_of_infinite (P := fun n ↦ S^[n] x ∈ B ∧ birkhoffSum S f n x = 0)
    ((hx hxB).mono fun n hn ↦ ?_)
  simpa using hn

/-- Restricted-measure specialization of
`ae_exists_strictMono_mem_and_birkhoffSum_eq_zero` formulated with respect
to
`μ.restrict B`. -/
theorem ae_restrict_exists_strictMono_mem_and_birkhoffSum_eq_zero {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (S : X ≃ᵐ X) (hS : Ergodic S μ)
    {f : X → ℤ} (hf : Measurable f) (hf_int : Integrable (fun x ↦ (f x : ℝ)) μ)
    (hf_mean : ∫ x, (f x : ℝ) ∂μ = 0) {B : Set X} (hB : MeasurableSet B) :
    ∀ᵐ x ∂μ.restrict B, ∃ nk : ℕ → ℕ, StrictMono nk ∧
      ∀ k, 1 ≤ nk k ∧ S^[nk k] x ∈ B ∧ birkhoffSum S f (nk k) x = 0 :=
  (ae_restrict_iff' hB).mpr
    (ae_exists_strictMono_mem_and_birkhoffSum_eq_zero S hS hf hf_int hf_mean hB)

/-! ### 5. Metric Open-Positive Spaces and Topological Zero-Sum Recurrence -/

/-- Every pseudo-metric space equipped with a `σ`-finite measure that assigns positive measure to
nonempty open sets has a second-countable topology. -/
theorem secondCountableTopology_of_isOpenPosMeasure_sigmaFinite {X : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [SigmaFinite μ] [μ.IsOpenPosMeasure] :
    SecondCountableTopology X := by
  rcases exists_isFiniteMeasure_absolutelyContinuous μ with ⟨ν, hν_fin, hμν, -⟩
  have hν_pos : ν.IsOpenPosMeasure := hμν.isOpenPosMeasure
  let rad : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hrad_pos (k : ℕ) : 0 < rad k := by positivity
  let fam : ℕ → Set (Set X) := fun k ↦
    {t : Set X | PairwiseDisjoint t (fun x ↦ Metric.ball x (rad k))}
  have hex_max (k : ℕ) : ∃ m : Set X, Maximal (· ∈ fam k) m := by
    refine zorn_subset _ fun c hc_sub hc_chain ↦
      ⟨⋃ a ∈ c, a, ?_, fun a ha ↦ subset_biUnion_of_mem (u := id) ha⟩
    intro x hx y hy hxy
    rcases mem_iUnion₂.mp hx with ⟨a, ha, hxa⟩
    rcases mem_iUnion₂.mp hy with ⟨b, hb, hyb⟩
    obtain ⟨d, hd, had, hbd⟩ := hc_chain.directedOn a ha b hb
    exact hc_sub hd (had hxa) (hbd hyb) hxy
  choose m hm_max using hex_max
  have hm_cnt (k : ℕ) : (m k).Countable := by
    have hlt_top : (∑' x : m k, ν (Metric.ball (x : X) (rad k))) < ⊤ := by
      refine lt_of_le_of_lt
        (tsum_meas_le_meas_iUnion_of_disjoint ν (fun _ ↦ Metric.isOpen_ball.measurableSet) ?_)
        (lt_of_le_of_lt (measure_mono (subset_univ _)) (measure_lt_top ν univ))
      exact (hm_max k).prop.on_injective Subtype.val_injective fun x ↦ x.2
    have hsupp_cnt : (support fun x : m k ↦ ν (Metric.ball (x : X) (rad k))).Countable :=
      Summable.countable_support_ennreal hlt_top.ne
    have hsupp_univ : (support fun x : m k ↦ ν (Metric.ball (x : X) (rad k))) = univ :=
      eq_univ_of_forall fun x ↦ (Metric.measure_ball_pos ν (x : X) (hrad_pos k)).ne'
    rw [hsupp_univ] at hsupp_cnt
    have h_cnt_type : Countable (m k) := countable_univ_iff.mp hsupp_cnt
    exact to_countable (m k)
  have hsep : SeparableSpace X := by
    refine ⟨⟨⋃ k : ℕ, m k, countable_iUnion hm_cnt, Metric.dense_iff.mpr fun y ε hε ↦ ?_⟩⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
    have h2rad : 2 * rad k < ε := by
      dsimp only [rad]
      linarith
    by_cases hins : insert y (m k) ∈ fam k
    · have hy_mem : y ∈ m k := (hm_max k).mem_of_prop_insert hins
      exact ⟨y, Metric.mem_ball_self hε, mem_iUnion.mpr ⟨k, hy_mem⟩⟩
    · have hm_pd : PairwiseDisjoint (m k) (fun x ↦ Metric.ball x (rad k)) := (hm_max k).prop
      have hnot_disj :
          ∃ x ∈ m k, y ≠ x ∧ ¬ Disjoint (Metric.ball y (rad k)) (Metric.ball x (rad k)) := by
        simpa [fam, pairwiseDisjoint_insert, hm_pd] using hins
      obtain ⟨x, hxm, -, hnd⟩ := hnot_disj
      obtain ⟨z, hzy, hzx⟩ := not_disjoint_iff.mp hnd
      have hdist : dist x y < ε := calc
        dist x y ≤ dist x z + dist z y := dist_triangle x z y
        _ = dist z x + dist z y := by rw [dist_comm x z]
        _ < rad k + rad k := add_lt_add (Metric.mem_ball.mp hzx) (Metric.mem_ball.mp hzy)
        _ = 2 * rad k := by ring
        _ < ε := h2rad
      exact ⟨x, Metric.mem_ball.mpr hdist, mem_iUnion.mpr ⟨k, hxm⟩⟩
  exact UniformSpace.secondCountable_of_separable X

/-- **Metric Krygin–Atkinson Recurrence.** Let `X` be a metric Borel probability space on which
every nonempty open set has positive `μ`-measure, `S : X ≃ᵐ X` an ergodic automorphism, and
`f : X → ℤ` a measurable, integrable cocycle with `∫ x, (f x : ℝ) ∂μ = 0`. Then for `μ`-almost
every `x ∈ X` there exists a strictly increasing sequence `nk : ℕ → ℕ` such that
`S^[nk k] x → x` as `k → ∞` and `birkhoffSum S f (nk k) x = 0` for all `k`. -/
theorem ae_exists_strictMono_tendsto_and_birkhoffSum_eq_zero {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    [μ.IsOpenPosMeasure] (S : X ≃ᵐ X) (hS : Ergodic S μ) {f : X → ℤ} (hf : Measurable f)
    (hf_int : Integrable (fun x ↦ (f x : ℝ)) μ) (hf_mean : ∫ x, (f x : ℝ) ∂μ = 0) :
    ∀ᵐ x ∂μ, ∃ nk : ℕ → ℕ, StrictMono nk ∧
      Tendsto (fun k ↦ S^[nk k] x) atTop (𝓝 x) ∧ ∀ k, birkhoffSum S f (nk k) x = 0 := by
  have hsec : SecondCountableTopology X :=
    secondCountableTopology_of_isOpenPosMeasure_sigmaFinite (μ := μ)
  let 𝓑 : Set (Set X) := TopologicalSpace.countableBasis X
  have h𝓑_cnt : 𝓑.Countable := TopologicalSpace.countable_countableBasis X
  have h𝓑_basis : TopologicalSpace.IsTopologicalBasis 𝓑 := TopologicalSpace.isBasis_countableBasis X
  have h_ae_basis : ∀ᵐ x ∂μ, ∀ U ∈ 𝓑, x ∈ U →
      {n : ℕ | 1 ≤ n ∧
        (cylindricalCascade S f)^[n] (x, 0) ∈ U ×ˢ ({(0 : ℤ)} : Set ℤ)}.Infinite :=
    (ae_ball_iff h𝓑_cnt).mpr fun U hU ↦
      ae_infinite_cylindricalCascade_mem_singleton S hS hf hf_int hf_mean
        (TopologicalSpace.isOpen_of_mem_countableBasis hU).measurableSet 0
  filter_upwards [h_ae_basis] with x hx
  classical
  have hstep (k m : ℕ) : ∃ n, m < n ∧ dist (S^[n] x) x < 1 / ((k : ℝ) + 1) ∧
      birkhoffSum S f n x = 0 := by
    have hball_nhds : Metric.ball x (1 / ((k : ℝ) + 1)) ∈ 𝓝 x :=
      Metric.ball_mem_nhds x (by positivity)
    obtain ⟨U, hU𝓑, hxU, hU_sub⟩ := h𝓑_basis.mem_nhds_iff.mp hball_nhds
    obtain ⟨n, hn, hmn⟩ := (hx U hU𝓑 hxU).exists_gt m
    have hn_mem : S^[n] x ∈ U ∧ birkhoffSum S f n x = 0 := by
      simpa using hn.2
    exact ⟨n, hmn, Metric.mem_ball.mp (hU_sub hn_mem.1), hn_mem.2⟩
  choose next hnext_gt hnext_dist hnext_zero using hstep
  let nk : ℕ → ℕ := fun k ↦ Nat.rec (next 0 0) (fun j prev ↦ next (j + 1) prev) k
  have hnk_mono : StrictMono nk := strictMono_nat_of_lt_succ fun k ↦ hnext_gt (k + 1) (nk k)
  have hnk_dist (k : ℕ) : dist (S^[nk k] x) x < 1 / ((k : ℝ) + 1) := by
    cases k with
    | zero => exact hnext_dist 0 0
    | succ j => exact hnext_dist (j + 1) (nk j)
  have hnk_zero (k : ℕ) : birkhoffSum S f (nk k) x = 0 := by
    cases k with
    | zero => exact hnext_zero 0 0
    | succ j => exact hnext_zero (j + 1) (nk j)
  refine ⟨nk, hnk_mono, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_, hnk_zero⟩
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
  refine ⟨K, fun k hk ↦ (hnk_dist k).trans (lt_of_le_of_lt ?_ hK)⟩
  have hle : ((K : ℝ) + 1) ≤ ((k : ℝ) + 1) := by exact_mod_cast Nat.add_le_add_right hk 1
  exact one_div_le_one_div_of_le (by positivity) hle

/-! ### 6. Hypothesis Sharpness and Non-Vacuity Witnesses -/

/-- The zero-mean hypothesis in the Krygin–Atkinson theorem cannot be dropped: on any probability
space `(X, μ)` and for any self-map `S : X → X`, the constant cocycle `f = 1` produces a
non-conservative cylindrical cascade because `univ ×ˢ {0}` is a wandering set of measure `1`. -/
theorem not_conservative_cylindricalCascade_const_one {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (S : X → X) :
    ¬ Conservative (cylindricalCascade S (fun _ ↦ (1 : ℤ))) (μ.prod Measure.count) := by
  intro hC
  let W : Set (X × ℤ) := univ ×ˢ ({(0 : ℤ)} : Set ℤ)
  have hWm : MeasurableSet W := MeasurableSet.univ.prod (measurableSet_singleton 0)
  have hWw : IsWanderingSet (cylindricalCascade S (fun _ ↦ (1 : ℤ))) W := by
    refine isWanderingSet_iff_forall_iterate_notMem.mpr ?_
    rintro ⟨x, z⟩ ⟨-, rfl : z = 0⟩ n hn ⟨-, hz⟩
    rw [cylindricalCascade_iterate] at hz
    simp only [birkhoffSum, Finset.sum_const, Finset.card_range, nsmul_one, zero_add,
      mem_singleton_iff] at hz
    omega
  have hzero := hC.measure_eq_zero_of_isWanderingSet hWm hWw
  rw [Measure.prod_prod, measure_univ, Measure.count_singleton, mul_one] at hzero
  exact one_ne_zero hzero

/-- Non-vacuity and sharpness witness on the two-point metric Borel probability space
`{0, 1} ⊆ ℤ`: the ergodic swap automorphism with the zero-mean cocycle `y ↦ if y = 1 then 1 else -1`
satisfies all hypotheses and conclusions of the cylindrical and metric Krygin–Atkinson theorems,
whereas the nonzero-mean cocycle `y ↦ 1` fails conservativity. -/
theorem exists_nontrivial_cylindricalCascade_witness :
    ∃ (X : Type) (_ : MetricSpace X) (_ : MeasurableSpace X) (_ : BorelSpace X)
      (μ : Measure X) (_ : IsProbabilityMeasure μ) (_ : μ.IsOpenPosMeasure)
      (S : X ≃ᵐ X) (f g : X → ℤ),
      Nontrivial X ∧ Ergodic S μ ∧ Measurable f ∧ Measurable g ∧
        Integrable (fun x ↦ (f x : ℝ)) μ ∧ (∫ x, (f x : ℝ) ∂μ = 0) ∧
        Conservative (cylindricalCascade S f) (μ.prod Measure.count) ∧
        (∀ᵐ x ∂μ, ∃ nk : ℕ → ℕ, StrictMono nk ∧
          Tendsto (fun k ↦ S^[nk k] x) atTop (𝓝 x) ∧ ∀ k, birkhoffSum S f (nk k) x = 0) ∧
        ¬ Conservative (cylindricalCascade S g) (μ.prod Measure.count) := by
  let Y := ({(0 : ℤ), 1} : Finset ℤ)
  let y₀ : Y := ⟨0, by simp [Y]⟩
  let y₁ : Y := ⟨1, by simp [Y]⟩
  have hY_nontriv : Nontrivial Y := ⟨y₀, y₁, by decide⟩
  let e : Bool ≃ᵐ Y :=
    { toFun := fun b ↦ if b then y₁ else y₀
      invFun := fun y ↦ decide ((y : ℤ) = 1)
      left_inv := fun b ↦ by cases b <;> rfl
      right_inv := fun ⟨z, hz⟩ ↦ by
        simp only [Y, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> rfl
      measurable_toFun := measurable_of_finite _
      measurable_invFun := measurable_of_finite _ }
  let S_bool : Bool ≃ᵐ Bool :=
    { toFun := Bool.not
      invFun := Bool.not
      left_inv := Bool.not_not
      right_inv := Bool.not_not
      measurable_toFun := measurable_of_finite _
      measurable_invFun := measurable_of_finite _ }
  let S : Y ≃ᵐ Y := e.symm.trans (S_bool.trans e)
  let μ : Measure Y := Measure.map e uniformBoolMeasure
  have hprob : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply e.measurable MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have he_mp : MeasurePreserving e uniformBoolMeasure μ := ⟨e.measurable, rfl⟩
  have hS_eq : (S : Y → Y) = e ∘ Bool.not ∘ e.symm := rfl
  have hS : Ergodic S μ := by
    rw [hS_eq]
    exact (he_mp.ergodic_conjugate_iff (f := Bool.not)).mpr ergodic_not_uniformBoolMeasure
  have hopen : μ.IsOpenPosMeasure := by
    refine ⟨fun U _ hUne ↦ ?_⟩
    obtain ⟨y, hy⟩ := hUne
    have hy_ne : μ ({y} : Set Y) ≠ 0 := by
      rw [Measure.map_apply e.measurable (measurableSet_singleton y)]
      have hpre : e ⁻¹' ({y} : Set Y) = {e.symm y} := by
        ext b
        simp only [mem_preimage, mem_singleton_iff]
        exact ⟨fun h ↦ by rw [← h, e.symm_apply_apply], fun h ↦ by rw [h, e.apply_symm_apply]⟩
      rw [hpre]
      intro h0
      have hr := measureReal_uniformBoolMeasure_singleton (e.symm y)
      rw [measureReal_def, h0, ENNReal.toReal_zero] at hr
      norm_num at hr
    exact fun hU0 ↦ hy_ne (measure_mono_null (singleton_subset_iff.mpr hy) hU0)
  let f : Y → ℤ := fun y ↦ if (y : ℤ) = 1 then 1 else -1
  have hf_meas : Measurable f := measurable_of_finite _
  have hf_int : Integrable (fun y ↦ (f y : ℝ)) μ := .of_finite
  have hf_mean : ∫ y, (f y : ℝ) ∂μ = 0 := by
    rw [integral_map_equiv e]
    rw [integral_fintype .of_finite]
    simp only [Fintype.sum_bool, smul_eq_mul, measureReal_uniformBoolMeasure_singleton, e, f, y₀,
      y₁]
    norm_num
  exact ⟨Y, inferInstance, inferInstance, inferInstance, μ, hprob, hopen, S, f, fun _ ↦ 1,
    hY_nontriv, hS, hf_meas, measurable_const, hf_int, hf_mean,
    conservative_cylindricalCascade_of_ergodic S hS hf_meas hf_int hf_mean,
    ae_exists_strictMono_tendsto_and_birkhoffSum_eq_zero S hS hf_meas hf_int hf_mean,
    not_conservative_cylindricalCascade_const_one S⟩

end Papers.arxiv_2411_13486
