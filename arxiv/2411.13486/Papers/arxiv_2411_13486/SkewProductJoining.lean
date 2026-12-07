module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Valery V. Ryzhikov,
"Around Krygin-Atkinson, Shneiberg theorems, the recurrence with zero integrals",
arXiv:2411.13486 (v2), https://arxiv.org/abs/2411.13486.
Original paper copyright (c) 2024 Valery V. Ryzhikov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Dynamics.Ergodic.SkewShiftMixing

import PaperLib.Dynamics.Ergodic.ProductErgodicity
import Papers.arxiv_2411_13486.InfiniteCascade

/-!
# Integer-Cocycle Skew Products, Self-Joinings, and Lifting the del Junco–Rudolph Property

This module formalizes Section 3 of Valery V. Ryzhikov, *Around Krygin-Atkinson, Shneiberg
theorems, the recurrence with zero integrals* (`arXiv:2411.13486v2`), covering integer-cocycle skew
products $R(x, y) = (S(x), T^{n(x)}(y))$ over measure-preserving automorphisms, pairwise
independent self-joinings and the del Junco–Rudolph (JR) joining-triviality property, the
Krygin–Atkinson zero-cocycle-return joining triviality engine, lifting of the JR property to
strongly mixing zero-mean integer-cocycle skew products, and a concrete 3-fold XOR joining
counterexample showing that the fair two-sided Bernoulli shift on $\mathbb{Z} \to \mathrm{Bool}$
does not satisfy the JR property.

## Main declarations

- `intCocycleSkewProduct`,
  `intCocycleSkewProductEquiv`: the skew
  product $R(x, y) = (S(x), T^{n(x)}(y))$ on $X \times Y$ and its measurable equivalence when
  $S : X \simeq^{\mathrm{m}} X$, $T : Y \simeq^{\mathrm{m}} Y$, and $n : X \to \mathbb{Z}$ is
  measurable.
- `intCocycleSkewProduct_iterate`,
  `measurable_intCocycleSkewProduct`,
  `measurePreserving_intCocycleSkewProduct`,
  `IsStronglyMixing.of_intCocycleSkewProduct_fst`: iterate formula via
  Birkhoff sums,
  measurability, product measure preservation, and descent of strong mixing to the base factor $S$.
- `IsPairwiseIndepSelfJoining`,
  `HasDelJuncoRudolphProperty`:
  $S^{\otimes \iota}$-invariant probability measures with independent 2-dimensional marginals
  $\mu \times \mu$, and the del Junco–Rudolph property requiring every pairwise independent
  $m$-fold self-joining ($m > 2$) to equal $\mu^{\otimes m}$.
- `eq_prod_of_measurePreserving_skewProduct_of_isStronglyMixing`,
  `eq_pi_of_selfJoining_intCocycleSkewProduct`: Krygin–Atkinson
  zero-return joining
  disjointness and product-measure triviality of self-joinings of strongly mixing skew products with
  independent base marginals.
- `HasDelJuncoRudolphProperty.intCocycleSkewProduct`: lifting the del
  Junco–Rudolph
  property from $S$ to a strongly mixing skew product $R(x, y) = (S(x), T^{n(x)}(y))$ with
  zero-mean integrable cocycle $n : X \to \mathbb{Z}$.
- `not_hasDelJuncoRudolphProperty_coordShift_int_bool`: 3-fold XOR
  self-joining
  counterexample proving that the fair Bernoulli shift on $\mathbb{Z} \to \mathrm{Bool}$ fails the
  del Junco–Rudolph property.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.13486v2`), Section 3:
- Pairwise independent self-joinings on $X^{\times n}$ ($n > 2$) and definition of the
  del Junco–Rudolph (JR) property (`main.tex` lines 171–172; Russian lines 388–389):
  `IsPairwiseIndepSelfJoining`,
  `isPairwiseIndepSelfJoining_def`,
  `isPairwiseIndepSelfJoining_iff`,
  `HasDelJuncoRudolphProperty`,
  `hasDelJuncoRudolphProperty_def`,
  `hasDelJuncoRudolphProperty_iff`,
  `not_hasDelJuncoRudolphProperty_coordShift_int_bool`.
- Skew product $R(x, y) = (S(x), T^{n(x)}(y))$ with $\int n(x)\,d\mu = 0$ and lifting of the
  JR property from $S$ to $R$ via Krygin–Atkinson zero-sum recurrence (`main.tex` lines 169,
  175–178, 181; Russian lines 387, 392–395, 398):
  `intCocycleSkewProduct`,
  `intCocycleSkewProduct_iterate`,
  `intCocycleSkewProductEquiv`,
  `measurable_intCocycleSkewProduct`,
  `measurePreserving_intCocycleSkewProduct`,
  `IsStronglyMixing.of_intCocycleSkewProduct_fst`,
  `eq_prod_of_measurePreserving_skewProduct_of_isStronglyMixing`,
  `eq_pi_of_selfJoining_intCocycleSkewProduct`,
  `HasDelJuncoRudolphProperty.intCocycleSkewProduct`.

-/

public section

open Filter Function Set
open scoped ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2411_13486

open MeasureTheory

/-! ### 1. Integer-Cocycle Skew Product -/

/-- The integer-cocycle skew product `R : X × Y → X × Y` over a base transformation `S : X → X`
with fiber permutation `T : Y ≃ Y` and integer cocycle `n : X → ℤ`, mapping `(x, y)` to
`(S x, (T ^ n x) y)`. -/
def intCocycleSkewProduct {X Y : Type*} (S : X → X) (T : Y ≃ Y) (n : X → ℤ) (p : X × Y) :
    X × Y :=
  (S p.1, (T ^ n p.1) p.2)

/-- Definitional unfolding of `intCocycleSkewProduct`. -/
lemma intCocycleSkewProduct_def {X Y : Type*} (S : X → X) (T : Y ≃ Y) (n : X → ℤ) (p : X × Y) :
    intCocycleSkewProduct S T n p = (S p.1, (T ^ n p.1) p.2) := by rfl

@[simp, grind =]
lemma intCocycleSkewProduct_apply {X Y : Type*} (S : X → X) (T : Y ≃ Y) (n : X → ℤ) (x : X)
    (y : Y) :
    intCocycleSkewProduct S T n (x, y) = (S x, (T ^ n x) y) := by rfl

@[simp, grind =]
lemma intCocycleSkewProduct_fst {X Y : Type*} (S : X → X) (T : Y ≃ Y) (n : X → ℤ) (p : X × Y) :
    (intCocycleSkewProduct S T n p).1 = S p.1 := by rfl

@[simp, grind =]
lemma intCocycleSkewProduct_snd {X Y : Type*} (S : X → X) (T : Y ≃ Y) (n : X → ℤ) (p : X × Y) :
    (intCocycleSkewProduct S T n p).2 = (T ^ n p.1) p.2 := by rfl

/-- The `k`-th iterate of `intCocycleSkewProduct S T n` acts on the fiber by the Birkhoff sum
`birkhoffSum S n k x` over the `k`-th base iterate `S^[k] x`. -/
@[simp, grind =]
theorem intCocycleSkewProduct_iterate {X Y : Type*} (S : X → X) (T : Y ≃ Y) (n : X → ℤ) (k : ℕ)
    (x : X) (y : Y) :
    (intCocycleSkewProduct S T n)^[k] (x, y) = (S^[k] x, (T ^ birkhoffSum S n k x) y) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', ih, intCocycleSkewProduct_apply, iterate_succ_apply',
      ← Equiv.Perm.mul_apply, ← zpow_add, add_comm, birkhoffSum_succ, Pi.add_apply, comp_apply]
private lemma zpow_natCast_apply_equiv {Y : Type*} [MeasurableSpace Y] (T : Y ≃ᵐ Y) (k : ℕ)
    (y : Y) : (T.toEquiv ^ (k : ℤ)) y = (T : Y → Y)^[k] y := by
  rw [zpow_natCast, Equiv.Perm.coe_pow, MeasurableEquiv.coe_toEquiv]
private lemma zpow_neg_natCast_apply_equiv {Y : Type*} [MeasurableSpace Y] (T : Y ≃ᵐ Y) (k : ℕ)
    (y : Y) : (T.toEquiv ^ (-(k : ℤ))) y = (T.symm : Y → Y)^[k] y := by
  rw [zpow_neg, zpow_natCast, ← inv_pow, Equiv.Perm.inv_def, Equiv.Perm.coe_pow]; rfl
private lemma measurable_zpow_equiv {Y : Type*} [MeasurableSpace Y] (T : Y ≃ᵐ Y) (z : ℤ) :
    Measurable ⇑(T.toEquiv ^ z) := by
  rcases Int.eq_nat_or_neg z with ⟨k, rfl | rfl⟩
  · simpa only [funext (zpow_natCast_apply_equiv T k)] using T.measurable.iterate k
  · simpa only [funext (zpow_neg_natCast_apply_equiv T k)] using T.symm.measurable.iterate k
private lemma measurePreserving_zpow_equiv {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {T : Y ≃ᵐ Y} (hT : MeasurePreserving T ν ν) (z : ℤ) :
    MeasurePreserving ⇑(T.toEquiv ^ z) ν ν := by
  rcases Int.eq_nat_or_neg z with ⟨k, rfl | rfl⟩
  · simpa only [funext (zpow_natCast_apply_equiv T k)] using hT.iterate k
  · simpa only [funext (zpow_neg_natCast_apply_equiv T k)] using (hT.symm T).iterate k
private lemma measurable_zpow_snd {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (T : Y ≃ᵐ Y) {m : X → ℤ} (hm : Measurable m) :
    Measurable (fun p : X × Y ↦ (T.toEquiv ^ m p.1) p.2) := by
  intro E hE
  have hdecomp : (fun p : X × Y ↦ (T.toEquiv ^ m p.1) p.2) ⁻¹' E =
      ⋃ z : ℤ, (m ⁻¹' {z}) ×ˢ (⇑(T.toEquiv ^ z) ⁻¹' E) := by
    ext ⟨x, y⟩
    simp only [mem_preimage, mem_iUnion, mem_prod, mem_singleton_iff]
    exact ⟨fun h ↦ ⟨m x, rfl, h⟩, fun ⟨z, hxz, hy⟩ ↦ hxz ▸ hy⟩
  rw [hdecomp]
  exact MeasurableSet.iUnion fun z ↦
    (hm (measurableSet_singleton z)).prod (measurable_zpow_equiv T z hE)

/-- Measurability of `intCocycleSkewProduct S T.toEquiv n` for measurable `S : X → X`, measurable
automorphism `T : Y ≃ᵐ Y`, and measurable integer cocycle `n : X → ℤ`. -/
theorem measurable_intCocycleSkewProduct {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {S : X → X} (hS : Measurable S) (T : Y ≃ᵐ Y) {n : X → ℤ} (hn : Measurable n) :
    Measurable (intCocycleSkewProduct S T.toEquiv n) :=
  (hS.comp measurable_fst).prodMk (measurable_zpow_snd T hn)

/-- Measurable equivalence on `X × Y` induced by measurable automorphisms `S : X ≃ᵐ X` and
`T : Y ≃ᵐ Y` and a measurable integer cocycle `n : X → ℤ`, with inverse
`p ↦ (S.symm p.1, (T.toEquiv ^ (-n (S.symm p.1))) p.2)`. -/
def intCocycleSkewProductEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (S : X ≃ᵐ X) (T : Y ≃ᵐ Y) {n : X → ℤ} (hn : Measurable n) : X × Y ≃ᵐ X × Y where
  toFun := intCocycleSkewProduct S T.toEquiv n
  invFun p := (S.symm p.1, (T.toEquiv ^ (-n (S.symm p.1))) p.2)
  left_inv p := by
    rcases p with ⟨x, y⟩
    simp only [intCocycleSkewProduct_apply, MeasurableEquiv.symm_apply_apply]
    rw [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Equiv.Perm.coe_one, id_eq]
  right_inv p := by
    rcases p with ⟨x, y⟩
    simp only [intCocycleSkewProduct_apply, MeasurableEquiv.apply_symm_apply]
    rw [← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Equiv.Perm.coe_one, id_eq]
  measurable_toFun := measurable_intCocycleSkewProduct S.measurable T hn
  measurable_invFun :=
    (S.symm.measurable.comp measurable_fst).prodMk
      (measurable_zpow_snd T (measurable_neg.comp (hn.comp S.symm.measurable)))

/-- Underlying function of `intCocycleSkewProductEquiv`. -/
lemma coe_intCocycleSkewProductEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (S : X ≃ᵐ X) (T : Y ≃ᵐ Y) {n : X → ℤ} (hn : Measurable n) :
    (intCocycleSkewProductEquiv S T hn : X × Y → X × Y) =
      intCocycleSkewProduct S T.toEquiv n := by rfl

@[simp, grind =]
lemma intCocycleSkewProductEquiv_apply {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (S : X ≃ᵐ X) (T : Y ≃ᵐ Y) {n : X → ℤ} (hn : Measurable n) (p : X × Y) :
    intCocycleSkewProductEquiv S T hn p = intCocycleSkewProduct S T.toEquiv n p := by rfl

@[simp, grind =]
lemma intCocycleSkewProductEquiv_symm_apply {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (S : X ≃ᵐ X) (T : Y ≃ᵐ Y) {n : X → ℤ} (hn : Measurable n) (p : X × Y) :
    (intCocycleSkewProductEquiv S T hn).symm p =
      (S.symm p.1, (T.toEquiv ^ (-n (S.symm p.1))) p.2) := by rfl

/-- If `S : X → X` preserves `μ`, `T : Y ≃ᵐ Y` preserves a `σ`-finite measure `ν`, and `n : X → ℤ`
is measurable, then `intCocycleSkewProduct S T.toEquiv n` preserves `μ.prod ν`. -/
theorem measurePreserving_intCocycleSkewProduct {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} [SigmaFinite ν]
    {S : X → X} (hS : MeasurePreserving S μ μ) {T : Y ≃ᵐ Y} (hT : MeasurePreserving T ν ν)
    {n : X → ℤ} (hn : Measurable n) :
    MeasurePreserving (intCocycleSkewProduct S T.toEquiv n) (μ.prod ν) (μ.prod ν) := by
  have hR_meas := measurable_intCocycleSkewProduct hS.measurable T hn
  refine ⟨hR_meas, Measure.ext fun E hE ↦ ?_⟩
  rw [Measure.map_apply hR_meas hE, Measure.prod_apply (hR_meas hE), Measure.prod_apply hE]
  have hslice (x : X) :
      ν (Prod.mk x ⁻¹' (intCocycleSkewProduct S T.toEquiv n ⁻¹' E)) =
        ν (Prod.mk (S x) ⁻¹' E) := by
    have hpre : Prod.mk x ⁻¹' (intCocycleSkewProduct S T.toEquiv n ⁻¹' E) =
        ⇑(T.toEquiv ^ n x) ⁻¹' (Prod.mk (S x) ⁻¹' E) := rfl
    rw [hpre, (measurePreserving_zpow_equiv hT (n x)).measure_preimage
      ((measurable_prodMk_left hE).nullMeasurableSet)]
  simp_rw [hslice]
  rw [← lintegral_map (measurable_measure_prodMk_left hE) hS.measurable, hS.map_eq]

/-- Strong mixing of `intCocycleSkewProduct S T n` on `μ.prod ν` (with `ν` a probability measure)
descends along `Prod.fst` to strong mixing of the base map `S` on `μ`. -/
theorem IsStronglyMixing.of_intCocycleSkewProduct_fst {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure ν]
    {S : X → X} {T : Y ≃ Y} {n : X → ℤ}
    (hR : IsStronglyMixing (intCocycleSkewProduct S T n) (μ.prod ν)) (hS : Measurable S) :
    IsStronglyMixing S μ :=
  measurePreserving_fst.isStronglyMixing_of_semiconj hR hS fun _ ↦ rfl

/-! ### 2. Pairwise Independent Self-Joinings and the del Junco–Rudolph Property -/

/-- A measure `η` on `ι → X` is a **pairwise independent self-joining** of `(X, μ, S)` if `μ` and
`η` are probability measures, `η` is invariant under the diagonal action `ω ↦ fun i ↦ S (ω i)`,
every coordinate evaluation has law `μ`, and every pair of distinct coordinates `(i, j)` (`i ≠ j`)
has joint law `μ.prod μ`. -/
def IsPairwiseIndepSelfJoining {ι X : Type*} [MeasurableSpace X] (S : X → X) (μ : Measure X)
    (η : Measure (ι → X)) : Prop :=
  IsProbabilityMeasure μ ∧ IsProbabilityMeasure η ∧
    MeasurePreserving (fun ω i ↦ S (ω i)) η η ∧
    (∀ i : ι, η.map (Function.eval i) = μ) ∧
    ∀ i j : ι, i ≠ j → η.map (fun ω ↦ (ω i, ω j)) = μ.prod μ

/-- Definitional unfolding of `IsPairwiseIndepSelfJoining`. -/
lemma isPairwiseIndepSelfJoining_def {ι X : Type*} [MeasurableSpace X] (S : X → X) (μ : Measure X)
    (η : Measure (ι → X)) :
    IsPairwiseIndepSelfJoining S μ η =
      (IsProbabilityMeasure μ ∧ IsProbabilityMeasure η ∧
        MeasurePreserving (fun ω i ↦ S (ω i)) η η ∧
        (∀ i : ι, η.map (Function.eval i) = μ) ∧
        ∀ i j : ι, i ≠ j → η.map (fun ω ↦ (ω i, ω j)) = μ.prod μ) := by rfl

@[simp, grind =]
lemma isPairwiseIndepSelfJoining_iff {ι X : Type*} [MeasurableSpace X] {S : X → X} {μ : Measure X}
    {η : Measure (ι → X)} :
    IsPairwiseIndepSelfJoining S μ η ↔
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure η ∧
        MeasurePreserving (fun ω i ↦ S (ω i)) η η ∧
        (∀ i : ι, η.map (Function.eval i) = μ) ∧
        ∀ i j : ι, i ≠ j → η.map (fun ω ↦ (ω i, ω j)) = μ.prod μ := by rfl

/-- A transformation `S : X → X` on `(X, μ)` has the **del Junco–Rudolph (JR) property** if `μ` is
a probability measure preserved by `S` and for every `m > 2`, every pairwise independent
self-joining `η` on `Fin m → X` equals the product measure `Measure.pi fun _ : Fin m ↦ μ`. -/
def HasDelJuncoRudolphProperty {X : Type*} [MeasurableSpace X] (S : X → X)
    (μ : Measure X := by volume_tac) : Prop :=
  IsProbabilityMeasure μ ∧ MeasurePreserving S μ μ ∧
    ∀ (m : ℕ), 2 < m → ∀ (η : Measure (Fin m → X)),
      IsPairwiseIndepSelfJoining S μ η → η = Measure.pi fun _ : Fin m ↦ μ

/-- Definitional unfolding of `HasDelJuncoRudolphProperty`. -/
lemma hasDelJuncoRudolphProperty_def {X : Type*} [MeasurableSpace X] (S : X → X) (μ : Measure X) :
    HasDelJuncoRudolphProperty S μ =
      (IsProbabilityMeasure μ ∧ MeasurePreserving S μ μ ∧
        ∀ (m : ℕ), 2 < m → ∀ (η : Measure (Fin m → X)),
          IsPairwiseIndepSelfJoining S μ η → η = Measure.pi fun _ : Fin m ↦ μ) := by rfl

@[simp, grind =]
lemma hasDelJuncoRudolphProperty_iff {X : Type*} [MeasurableSpace X] {S : X → X} {μ : Measure X} :
    HasDelJuncoRudolphProperty S μ ↔
      IsProbabilityMeasure μ ∧ MeasurePreserving S μ μ ∧
        ∀ (m : ℕ), 2 < m → ∀ (η : Measure (Fin m → X)),
          IsPairwiseIndepSelfJoining S μ η → η = Measure.pi fun _ : Fin m ↦ μ := by rfl

/-! ### 3. Krygin–Atkinson Skew-Product Joining Triviality Engine -/

section SkewProductJoiningEngine
private def zeroHeightSlice (X : Type*) : Set (X × ℤ) :=
  univ ×ˢ ({(0 : ℤ)} : Set ℤ)
private lemma measurableSet_zeroHeightSlice {X : Type*} [MeasurableSpace X] :
    MeasurableSet (zeroHeightSlice X) :=
  MeasurableSet.univ.prod (measurableSet_singleton 0)
private def zeroRecurrentBase {X : Type*} [MeasurableSpace X] (S : X ≃ᵐ X) {n : X → ℤ}
    (hn : Measurable n) : Set X :=
  (fun x : X ↦ (x, (0 : ℤ))) ⁻¹'
    (zeroHeightSlice X ∩ biRecurrentCore (cylindricalCascadeEquiv S hn) (zeroHeightSlice X))
private lemma measure_compl_zeroRecurrentBase_eq_zero {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (S : X ≃ᵐ X) (hS_erg : Ergodic S μ)
    {n : X → ℤ} (hn_meas : Measurable n) (hn_int : Integrable (fun x ↦ (n x : ℝ)) μ)
    (hn_mean : ∫ x, (n x : ℝ) ∂μ = 0) :
    μ (zeroRecurrentBase S hn_meas)ᶜ = 0 := by
  let C := cylindricalCascadeEquiv S hn_meas
  have hC_mp : MeasurePreserving C (μ.prod Measure.count) (μ.prod Measure.count) :=
    measurePreserving_cylindricalCascade hS_erg.toMeasurePreserving hn_meas
  have hC_cons : Conservative C (μ.prod Measure.count) :=
    conservative_cylindricalCascade_of_ergodic S hS_erg hn_meas hn_int hn_mean
  have hnull := measure_compl_biRecurrentCore_eq_zero hC_mp hC_cons
    (measurableSet_zeroHeightSlice (X := X))
  have hsub : (zeroRecurrentBase S hn_meas)ᶜ ×ˢ ({(0 : ℤ)} : Set ℤ) ⊆
      (biRecurrentCore C (zeroHeightSlice X))ᶜ := by
    rintro ⟨x, z⟩ ⟨hx, hz⟩ hmem
    rw [mem_singleton_iff] at hz
    subst hz
    exact hx ⟨⟨trivial, rfl⟩, hmem⟩
  have hprod0 := measure_mono_null hsub hnull
  rwa [Measure.prod_prod, Measure.count_singleton, mul_one] at hprod0

private noncomputable def cascadeZeroRet {X : Type*} [MeasurableSpace X] (C : X × ℤ ≃ᵐ X × ℤ)
    (x : X) : ℕ := by
  classical
  exact if (x, (0 : ℤ)) ∈ zeroHeightSlice X ∩ biRecurrentCore C (zeroHeightSlice X) then
    (firstReturnTime C (zeroHeightSlice X) (x, 0)).toNat
  else 0

private noncomputable abbrev zeroReturnTime {X : Type*} [MeasurableSpace X] (S : X ≃ᵐ X)
    {n : X → ℤ} (hn : Measurable n) : X → ℕ :=
  cascadeZeroRet (cylindricalCascadeEquiv S hn)

private noncomputable abbrev zeroBackReturnTime {X : Type*} [MeasurableSpace X] (S : X ≃ᵐ X)
    {n : X → ℤ} (hn : Measurable n) : X → ℕ :=
  cascadeZeroRet (cylindricalCascadeEquiv S hn).symm
private lemma measurable_cascadeZeroRet {X : Type*} [MeasurableSpace X] (C : X × ℤ ≃ᵐ X × ℤ) :
    Measurable (cascadeZeroRet C) := by
  classical
  have hcore : MeasurableSet
      ((fun x : X ↦ (x, (0 : ℤ))) ⁻¹'
        (zeroHeightSlice X ∩ biRecurrentCore C (zeroHeightSlice X))) :=
    (measurable_id.prodMk measurable_const) <|
      measurableSet_zeroHeightSlice.inter
        (measurableSet_biRecurrentCore C measurableSet_zeroHeightSlice)
  exact Measurable.ite hcore
    ((measurable_of_countable ENat.toNat).comp
      ((measurable_firstReturnTime C.measurable measurableSet_zeroHeightSlice).comp
        (measurable_id.prodMk measurable_const)))
    measurable_const
private lemma firstReturnTime_eq_cascadeZeroRet {X : Type*} [MeasurableSpace X]
    {C : X × ℤ ≃ᵐ X × ℤ} {x : X}
    (hx : (x, (0 : ℤ)) ∈ zeroHeightSlice X ∩ biRecurrentCore C (zeroHeightSlice X)) :
    firstReturnTime C (zeroHeightSlice X) (x, 0) = (cascadeZeroRet C x : ℕ∞) := by
  have hne : firstReturnTime C (zeroHeightSlice X) (x, 0) ≠ ⊤ :=
    ((mem_biRecurrentCore_iff.mp hx.2 0) (by simpa using hx.1)).1
  simp only [cascadeZeroRet, hx, ↓reduceIte]
  exact (ENat.natCast_toNat hne).symm
private lemma birkhoffSum_zeroReturnTime_eq_zero {X : Type*} [MeasurableSpace X] (S : X ≃ᵐ X)
    {n : X → ℤ} (hn : Measurable n) (x : X) :
    birkhoffSum S n (zeroReturnTime S hn x) x = 0 := by
  by_cases hx : x ∈ zeroRecurrentBase S hn
  · have hmem := (firstReturnTime_eq_nat_iff.mp (firstReturnTime_eq_cascadeZeroRet hx)).2.1
    rw [coe_cylindricalCascadeEquiv, cylindricalCascade_iterate, zero_add] at hmem
    exact hmem.2
  · have hk0 : zeroReturnTime S hn x = 0 := dite_eq_right hx
    rw [hk0, birkhoffSum_zero, Pi.zero_apply]
private lemma cascadeZeroRet_symm_iterate_eq {X : Type*} [MeasurableSpace X]
    (C : X × ℤ ≃ᵐ X × ℤ) {B : X → X} (hB : ∀ p : X × ℤ, (C p).1 = B p.1) (x : X) :
    cascadeZeroRet C.symm (B^[cascadeZeroRet C x] x) = cascadeZeroRet C x := by
  have hfst_iter (k : ℕ) (p : X × ℤ) : ((C : X × ℤ → X × ℤ)^[k] p).1 = B^[k] p.1 := by
    induction k generalizing p with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply, ih, hB, iterate_succ_apply]
  by_cases hx : (x, (0 : ℤ)) ∈ zeroHeightSlice X ∩ biRecurrentCore C (zeroHeightSlice X)
  · set k := cascadeZeroRet C x
    obtain ⟨hk1, hkA, hmin⟩ := firstReturnTime_eq_nat_iff.mp (firstReturnTime_eq_cascadeZeroRet hx)
    have hCk : (C : X × ℤ → X × ℤ)^[k] (x, 0) = (B^[k] x, 0) :=
      Prod.ext (hfst_iter k (x, 0)) hkA.2
    have hpt' : (B^[k] x, (0 : ℤ)) ∈
        zeroHeightSlice X ∩ biRecurrentCore C.symm (zeroHeightSlice X) := by
      rw [biRecurrentCore_symm, ← hCk]
      have hcore : (C : X × ℤ → X × ℤ)^[k] (x, 0) ∈ biRecurrentCore C (zeroHeightSlice X) := by
        have hz : (C : X × ℤ → X × ℤ)^[k] (x, 0) = (C.toEquiv ^ (k : ℤ)) (x, 0) := by
          rw [zpow_natCast, Equiv.Perm.coe_pow, MeasurableEquiv.coe_toEquiv]
        rw [hz, zpow_mem_biRecurrentCore_iff]
        exact hx.2
      exact ⟨hkA, hcore⟩
    have hleft : LeftInverse (C.symm : X × ℤ → X × ℤ) (C : X × ℤ → X × ℤ) := C.left_inv
    have hret : firstReturnTime C.symm (zeroHeightSlice X) (B^[k] x, 0) = (k : ℕ∞) := by
      rw [← hCk, firstReturnTime_eq_nat_iff]
      refine ⟨hk1, by simpa only [hleft.iterate k (x, 0)] using hx.1, fun j hj1 hjk ↦ ?_⟩
      have hsplit : (C : X × ℤ → X × ℤ)^[k] (x, 0) =
          (C : X × ℤ → X × ℤ)^[j] ((C : X × ℤ → X × ℤ)^[k - j] (x, 0)) := by
        rw [← iterate_add_apply, Nat.add_sub_of_le hjk.le]
      rw [hsplit, hleft.iterate j]
      exact hmin (k - j) (by omega) (by omega)
    exact ENat.natCast_inj.mp ((firstReturnTime_eq_cascadeZeroRet hpt').symm.trans hret)
  · have hk0 : cascadeZeroRet C x = 0 := dite_eq_right hx
    have hx' : (x, (0 : ℤ)) ∉ zeroHeightSlice X ∩ biRecurrentCore C.symm (zeroHeightSlice X) := by
      rwa [biRecurrentCore_symm]
    rw [hk0, iterate_zero, id_eq]
    exact dite_eq_right hx'
private lemma zeroBackReturnTime_iterate_eq {X : Type*} [MeasurableSpace X] (S : X ≃ᵐ X)
    {n : X → ℤ} (hn : Measurable n) (x : X) :
    zeroBackReturnTime S hn ((S : X → X)^[zeroReturnTime S hn x] x) = zeroReturnTime S hn x :=
  cascadeZeroRet_symm_iterate_eq (cylindricalCascadeEquiv S hn) (fun _ ↦ rfl) x
private lemma zeroReturnTime_symm_iterate_eq {X : Type*} [MeasurableSpace X] (S : X ≃ᵐ X)
    {n : X → ℤ} (hn : Measurable n) (x : X) :
    zeroReturnTime S hn ((S.symm : X → X)^[zeroBackReturnTime S hn x] x) =
      zeroBackReturnTime S hn x :=
  cascadeZeroRet_symm_iterate_eq (cylindricalCascadeEquiv S hn).symm (fun _ ↦ rfl) x
private lemma iterate_zeroReturnTime_mem {X : Type*} [MeasurableSpace X] {S : X ≃ᵐ X}
    {n : X → ℤ} {hn : Measurable n} {x : X} (hx : x ∈ zeroRecurrentBase S hn) :
    (S : X → X)^[zeroReturnTime S hn x] x ∈ zeroRecurrentBase S hn := by
  set k := zeroReturnTime S hn x
  let C := cylindricalCascadeEquiv S hn
  have hCk : (C : X × ℤ → X × ℤ)^[k] (x, 0) = ((S : X → X)^[k] x, 0) := by
    rw [coe_cylindricalCascadeEquiv, cylindricalCascade_iterate,
      birkhoffSum_zeroReturnTime_eq_zero, zero_add]
  have hkA := (firstReturnTime_eq_nat_iff.mp (firstReturnTime_eq_cascadeZeroRet hx)).2.1
  have hz : (C : X × ℤ → X × ℤ)^[k] (x, 0) = (C.toEquiv ^ (k : ℤ)) (x, 0) := by
    rw [zpow_natCast, Equiv.Perm.coe_pow, MeasurableEquiv.coe_toEquiv]
  change ((S : X → X)^[k] x, (0 : ℤ)) ∈ zeroHeightSlice X ∩ biRecurrentCore C (zeroHeightSlice X)
  rw [← hCk]
  exact ⟨hkA, hz ▸ (zpow_mem_biRecurrentCore_iff C (zeroHeightSlice X) (k : ℤ) (x, 0)).mpr hx.2⟩
private lemma measurable_iterate_comp_nat {Z : Type*} [MeasurableSpace Z] {g : Z → Z}
    (hg : Measurable g) {τ : Z → ℕ} (hτ : Measurable τ) :
    Measurable (fun z : Z ↦ g^[τ z] z) := by
  intro E hE
  have hdecomp : (fun z : Z ↦ g^[τ z] z) ⁻¹' E = ⋃ k : ℕ, (g^[k] ⁻¹' E) ∩ (τ ⁻¹' {k}) := by
    ext z
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
    exact ⟨fun h ↦ ⟨τ z, h, rfl⟩, fun ⟨k, hkE, hkz⟩ ↦ hkz ▸ hkE⟩
  rw [hdecomp]
  exact MeasurableSet.iUnion fun k ↦ ((hg.iterate k) hE).inter (hτ (measurableSet_singleton k))
private lemma semiconj_symm_of_semiconj {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    {S : X ≃ᵐ X} {G : Z ≃ᵐ Z} {π : Z → X} (hcomm : Semiconj π G S) :
    Semiconj π G.symm S.symm := fun w ↦ by
  have hw := hcomm (G.symm w)
  rw [MeasurableEquiv.apply_symm_apply] at hw
  exact ((congrArg S.symm hw).trans (S.symm_apply_apply _)).symm

private noncomputable def fiberReturnEquiv {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (S : X ≃ᵐ X) {n : X → ℤ} (hn : Measurable n) (G : Z ≃ᵐ Z) {π : Z → X}
    (hπ : Measurable π) (hcomm : Semiconj π G S) : Z ≃ᵐ Z where
  toFun z := (G : Z → Z)^[zeroReturnTime S hn (π z)] z
  invFun z := (G.symm : Z → Z)^[zeroBackReturnTime S hn (π z)] z
  left_inv z := by
    set k := zeroReturnTime S hn (π z)
    have hπk : π ((G : Z → Z)^[k] z) = (S : X → X)^[k] (π z) := (hcomm.iterate_right k) z
    dsimp only
    rw [hπk, zeroBackReturnTime_iterate_eq S hn (π z)]
    exact (G.left_inv : LeftInverse (G.symm : Z → Z) (G : Z → Z)).iterate k z
  right_inv z := by
    set k := zeroBackReturnTime S hn (π z)
    have hπk : π ((G.symm : Z → Z)^[k] z) = (S.symm : X → X)^[k] (π z) :=
      ((semiconj_symm_of_semiconj hcomm).iterate_right k) z
    dsimp only
    rw [hπk, zeroReturnTime_symm_iterate_eq S hn (π z)]
    exact (G.right_inv : LeftInverse (G : Z → Z) (G.symm : Z → Z)).iterate k z
  measurable_toFun :=
    measurable_iterate_comp_nat G.measurable
      ((measurable_cascadeZeroRet (cylindricalCascadeEquiv S hn)).comp hπ)
  measurable_invFun :=
    measurable_iterate_comp_nat G.symm.measurable
      ((measurable_cascadeZeroRet (cylindricalCascadeEquiv S hn).symm).comp hπ)
private lemma fiberReturnEquiv_apply {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (S : X ≃ᵐ X) {n : X → ℤ} (hn : Measurable n) (G : Z ≃ᵐ Z) {π : Z → X}
    (hπ : Measurable π) (hcomm : Semiconj π G S) (z : Z) :
    fiberReturnEquiv S hn G hπ hcomm z = (G : Z → Z)^[zeroReturnTime S hn (π z)] z := rfl
private lemma measurePreserving_fiberReturnEquiv {X Z : Type*} [MeasurableSpace X]
    [MeasurableSpace Z] {νZ : Measure Z} (S : X ≃ᵐ X) {n : X → ℤ} (hn : Measurable n)
    (G : Z ≃ᵐ Z) (hG_mp : MeasurePreserving G νZ νZ) {π : Z → X} (hπ : Measurable π)
    (hcomm : Semiconj π G S) :
    MeasurePreserving (fiberReturnEquiv S hn G hπ hcomm) νZ νZ := by
  let Ψ := fiberReturnEquiv S hn G hπ hcomm
  have hcomm_symm := semiconj_symm_of_semiconj hcomm
  refine ⟨Ψ.measurable, Measure.ext fun E hE ↦ ?_⟩
  rw [Measure.map_apply Ψ.measurable hE]
  let Sk : ℕ → Set Z := fun k ↦ (Ψ ⁻¹' E) ∩ {z : Z | zeroReturnTime S hn (π z) = k}
  let Tk : ℕ → Set Z := fun k ↦ E ∩ {w : Z | zeroBackReturnTime S hn (π w) = k}
  have hSk_meas (k : ℕ) : MeasurableSet (Sk k) :=
    (Ψ.measurable hE).inter
      (((measurable_cascadeZeroRet (cylindricalCascadeEquiv S hn)).comp hπ)
        (measurableSet_singleton k))
  have hTk_meas (k : ℕ) : MeasurableSet (Tk k) :=
    hE.inter
      (((measurable_cascadeZeroRet (cylindricalCascadeEquiv S hn).symm).comp hπ)
        (measurableSet_singleton k))
  have hSk_disj : Pairwise (Disjoint on Sk) := fun _ _ hij ↦
    disjoint_left.mpr fun _ hzi hzj ↦ hij (hzi.2.symm.trans hzj.2)
  have hTk_disj : Pairwise (Disjoint on Tk) := fun _ _ hij ↦
    disjoint_left.mpr fun _ hzi hzj ↦ hij (hzi.2.symm.trans hzj.2)
  have hSk_union : (⋃ k : ℕ, Sk k) = Ψ ⁻¹' E := by ext z; simp [Sk]
  have hTk_union : (⋃ k : ℕ, Tk k) = E := by ext z; simp [Tk]
  have hSk_eq (k : ℕ) : Sk k = (G : Z → Z)^[k] ⁻¹' Tk k := by
    ext z
    simp only [Sk, Tk, mem_inter_iff, mem_preimage, mem_ofPred_eq]
    constructor
    · rintro ⟨hzE, hkz⟩
      have hΨz : Ψ z = (G : Z → Z)^[k] z := by rw [fiberReturnEquiv_apply, hkz]
      rw [hΨz] at hzE
      rw [(hcomm.iterate_right k) z, ← hkz, zeroBackReturnTime_iterate_eq S hn (π z), hkz]
      exact ⟨hzE, rfl⟩
    · rintro ⟨hwE, hkw⟩
      have hπsymm : π z = (S.symm : X → X)^[k] (π ((G : Z → Z)^[k] z)) := by
        have h1 := (hcomm_symm.iterate_right k) ((G : Z → Z)^[k] z)
        have hleft : (G.symm : Z → Z)^[k] ((G : Z → Z)^[k] z) = z :=
          (G.left_inv : LeftInverse (G.symm : Z → Z) (G : Z → Z)).iterate k z
        rwa [hleft] at h1
      have hkz : zeroReturnTime S hn (π z) = k := by
        have hrec := zeroReturnTime_symm_iterate_eq S hn (π ((G : Z → Z)^[k] z))
        rwa [hkw, ← hπsymm] at hrec
      have hΨz : Ψ z = (G : Z → Z)^[k] z := by rw [fiberReturnEquiv_apply, hkz]
      exact ⟨hΨz.symm ▸ hwE, hkz⟩
  rw [← hSk_union, ← hTk_union, measure_iUnion hSk_disj hSk_meas,
    measure_iUnion hTk_disj hTk_meas]
  refine tsum_congr fun k ↦ ?_
  rw [hSk_eq k, (hG_mp.iterate k).measure_preimage (hTk_meas k).nullMeasurableSet]
private lemma semiconj_id_self {X : Type*} (f : X → X) : Semiconj id f f :=
  fun _ ↦ rfl

private noncomputable def baseReturnEquiv {X : Type*} [MeasurableSpace X] (S : X ≃ᵐ X)
    {n : X → ℤ} (hn : Measurable n) : X ≃ᵐ X :=
  fiberReturnEquiv S hn S measurable_id (semiconj_id_self (S : X → X))
private lemma baseReturnEquiv_apply {X : Type*} [MeasurableSpace X] (S : X ≃ᵐ X)
    {n : X → ℤ} (hn : Measurable n) (x : X) :
    baseReturnEquiv S hn x = (S : X → X)^[zeroReturnTime S hn x] x := rfl

private noncomputable def cumZeroReturnTime {X : Type*} [MeasurableSpace X] (S : X ≃ᵐ X)
    {n : X → ℤ} (hn : Measurable n) : ℕ → X → ℕ
  | 0, _ => 0
  | M + 1, x =>
    cumZeroReturnTime S hn M x + zeroReturnTime S hn ((baseReturnEquiv S hn : X → X)^[M] x)
private lemma measurable_cumZeroReturnTime {X : Type*} [MeasurableSpace X] (S : X ≃ᵐ X)
    {n : X → ℤ} (hn : Measurable n) (M : ℕ) :
    Measurable (cumZeroReturnTime S hn M) := by
  induction M with
  | zero => exact measurable_const
  | succ M ih =>
    exact ih.add ((measurable_cascadeZeroRet (cylindricalCascadeEquiv S hn)).comp
      ((baseReturnEquiv S hn).measurable.iterate M))

private lemma le_cumZeroReturnTime_of_mem {X : Type*} [MeasurableSpace X] {S : X ≃ᵐ X}
    {n : X → ℤ} {hn : Measurable n} (M : ℕ) {x : X} (hx : x ∈ zeroRecurrentBase S hn) :
    M ≤ cumZeroReturnTime S hn M x := by
  have hmem_iter : ∀ k : ℕ, ((baseReturnEquiv S hn : X → X)^[k] x) ∈ zeroRecurrentBase S hn := by
    intro k
    induction k with
    | zero => exact hx
    | succ k ihk =>
      rw [iterate_succ_apply', baseReturnEquiv_apply]
      exact iterate_zeroReturnTime_mem ihk
  induction M with
  | zero => exact le_rfl
  | succ M ih =>
    have h1 : 1 ≤ zeroReturnTime S hn ((baseReturnEquiv S hn : X → X)^[M] x) :=
      (firstReturnTime_eq_nat_iff.mp (firstReturnTime_eq_cascadeZeroRet (hmem_iter M))).1
    change M + 1 ≤ cumZeroReturnTime S hn M x +
      zeroReturnTime S hn ((baseReturnEquiv S hn : X → X)^[M] x)
    omega

private lemma prodCongr_iterate_apply {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (e₁ : A ≃ᵐ A) (e₂ : B ≃ᵐ B) (k : ℕ) (a : A) (b : B) :
    ((e₁.prodCongr e₂ : A × B → A × B)^[k] (a, b)) =
      ((e₁ : A → A)^[k] a, (e₂ : B → B)^[k] b) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', ih, iterate_succ_apply', iterate_succ_apply']; rfl

private lemma semiconj_fst_prodCongr {X W : Type*} [MeasurableSpace X] [MeasurableSpace W]
    (S : X ≃ᵐ X) (U : W ≃ᵐ W) : Semiconj Prod.fst (S.prodCongr U) S :=
  fun _ ↦ rfl

private lemma fiberReturnEquiv_prod_iterate_apply {X W : Type*} [MeasurableSpace X]
    [MeasurableSpace W] (S : X ≃ᵐ X) {n : X → ℤ} (hn : Measurable n) (U : W ≃ᵐ W) (M : ℕ)
    (x : X) (w : W) :
    ((fiberReturnEquiv S hn (S.prodCongr U) measurable_fst
      (semiconj_fst_prodCongr S U) : X × W → X × W)^[M] (x, w)) =
      ((baseReturnEquiv S hn : X → X)^[M] x,
        (U : W → W)^[cumZeroReturnTime S hn M x] w) := by
  induction M with
  | zero => rfl
  | succ M ih =>
    rw [iterate_succ_apply', ih, fiberReturnEquiv_apply, prodCongr_iterate_apply,
      iterate_succ_apply', cumZeroReturnTime,
      Nat.add_comm (cumZeroReturnTime S hn M x), iterate_add_apply]
    rfl

private lemma tendsto_inner_of_rect {X W : Type*} [MeasurableSpace X] [MeasurableSpace W]
    {μ : Measure X} {ρ : Measure W} [IsFiniteMeasure μ] [IsFiniteMeasure ρ]
    {u : ℕ → Lp ℝ 2 (μ.prod ρ)} {B : ℝ} (hB : 0 ≤ B) (hu : ∀ M, ‖u M‖ ≤ B)
    (hrect : ∀ ⦃C_X : Set X⦄ ⦃D_W : Set W⦄ (hCX : MeasurableSet C_X) (hDW : MeasurableSet D_W),
      Tendsto (fun M : ℕ ↦ ⟪u M,
        indicatorConstLp 2 (hCX.prod hDW) (measure_ne_top (μ.prod ρ) _) (1 : ℝ)⟫_ℝ) atTop (𝓝 0))
    (z : Lp ℝ 2 (μ.prod ρ)) :
    Tendsto (fun M : ℕ ↦ ⟪u M, z⟫_ℝ) atTop (𝓝 0) := by
  let P : Measure (X × W) := μ.prod ρ
  let M_sub : Submodule ℝ (Lp ℝ 2 P) :=
    { carrier := {w | Tendsto (fun M : ℕ ↦ ⟪u M, w⟫_ℝ) atTop (𝓝 0)}
      zero_mem' := by simp
      add_mem' := fun {w₁ w₂} hw₁ hw₂ ↦ by
        simp only [mem_ofPred_eq, inner_add_right]; simpa only [add_zero] using hw₁.add hw₂
      smul_mem' := fun c {w} hw ↦ by
        simp only [mem_ofPred_eq, real_inner_smul_right]
        simpa only [mul_zero] using hw.const_mul c }
  have hM_closed : IsClosed (M_sub : Set (Lp ℝ 2 P)) := by
    rw [← closure_subset_iff_isClosed]
    intro w hw
    rw [Submodule.coe_set_mk, AddSubmonoid.coe_set_mk, AddSubsemigroup.coe_set_mk,
      mem_ofPred_eq, Metric.tendsto_atTop]
    intro ε hε
    have hK : 0 < B + 1 := by linarith
    obtain ⟨w', hw'_mem, hw'_dist⟩ :=
      Metric.mem_closure_iff.mp hw ((ε / 2) / (B + 1)) (div_pos (half_pos hε) hK)
    rw [dist_eq_norm] at hw'_dist
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hw'_mem (ε / 2) (half_pos hε)
    refine ⟨N, fun M hM ↦ ?_⟩
    have hdiff : |⟪u M, w⟫_ℝ - ⟪u M, w'⟫_ℝ| < ε / 2 := by
      rw [← inner_sub_right]
      calc
        |⟪u M, w - w'⟫_ℝ| ≤ (B + 1) * ‖w - w'‖ :=
            (abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_right ((hu M).trans (by linarith)) (norm_nonneg _))
        _ < (B + 1) * ((ε / 2) / (B + 1)) := mul_lt_mul_of_pos_left hw'_dist hK
        _ = ε / 2 := mul_div_cancel₀ _ hK.ne'
    have hw'M : |⟪u M, w'⟫_ℝ| < ε / 2 := by simpa only [Real.dist_eq, sub_zero] using hN M hM
    rw [Real.dist_eq, sub_zero]
    have htri := abs_add_le (⟪u M, w⟫_ℝ - ⟪u M, w'⟫_ℝ) ⟪u M, w'⟫_ℝ
    rw [sub_add_cancel] at htri; linarith
  have hind_set : ∀ ⦃E : Set (X × W)⦄ (hE : MeasurableSet E),
      indicatorConstLp 2 hE (measure_ne_top P E) (1 : ℝ) ∈ M_sub := by
    intro E hE
    induction E, hE using MeasurableSpace.induction_on_inter
        generateFrom_prod.symm isPiSystem_prod with
    | empty => rw [indicatorConstLp_empty]; exact M_sub.zero_mem
    | basic s hs => rcases hs with ⟨C_X, hCX, D_W, hDW, rfl⟩; exact hrect hCX hDW
    | compl E hE ih =>
      have huniv :
          indicatorConstLp 2 MeasurableSet.univ (measure_ne_top P univ) (1 : ℝ) ∈ M_sub := by
        have hrect_u : indicatorConstLp 2 (MeasurableSet.univ.prod MeasurableSet.univ)
            (measure_ne_top P _) (1 : ℝ) ∈ M_sub := hrect MeasurableSet.univ MeasurableSet.univ
        have heq : indicatorConstLp 2 MeasurableSet.univ (measure_ne_top P univ) (1 : ℝ) =
            indicatorConstLp 2 (MeasurableSet.univ.prod MeasurableSet.univ)
              (measure_ne_top P _) (1 : ℝ) := by
          congr 1; exact univ_prod_univ.symm
        rwa [heq]
      have hadd := indicatorConstLp_disjoint_union (p := 2) hE hE.compl
        (measure_ne_top P E) (measure_ne_top P Eᶜ) disjoint_compl_right (1 : ℝ)
      have hunion : indicatorConstLp 2 (hE.union hE.compl) (measure_ne_top P _) (1 : ℝ) =
          indicatorConstLp 2 MeasurableSet.univ (measure_ne_top P univ) (1 : ℝ) := by
        congr 1; exact union_compl_self E
      rw [hunion] at hadd
      have hsub : indicatorConstLp 2 hE.compl (measure_ne_top P Eᶜ) (1 : ℝ) =
          indicatorConstLp 2 MeasurableSet.univ (measure_ne_top P univ) (1 : ℝ) -
            indicatorConstLp 2 hE (measure_ne_top P E) (1 : ℝ) := eq_sub_of_add_eq' hadd.symm
      rw [hsub]; exact M_sub.sub_mem huniv ih
    | iUnion f hdisj hf ih =>
      let U : ℕ → Set (X × W) := fun k ↦ ⋃ i ∈ Finset.range k, f i
      have hUm (k : ℕ) : MeasurableSet (U k) :=
        Finset.measurableSet_biUnion (Finset.range k) fun i _ ↦ hf i
      have hUk_mem : ∀ k, indicatorConstLp 2 (hUm k) (measure_ne_top P _) (1 : ℝ) ∈ M_sub := by
        intro k
        induction k with
        | zero =>
          simp only [U, Finset.range_zero, Finset.notMem_empty, iUnion_of_empty, iUnion_empty,
            indicatorConstLp_empty]
          exact M_sub.zero_mem
        | succ k ihk =>
          have hdisj_k : Disjoint (U k) (f k) := disjoint_left.mpr fun p hpU hpk ↦ by
            simp only [U, mem_iUnion, Finset.mem_range] at hpU
            rcases hpU with ⟨i, hi, hpi⟩
            exact disjoint_left.mp (hdisj (Nat.ne_of_lt hi)) hpi hpk
          have hUk1 : U (k + 1) = U k ∪ f k := by
            ext p; simp only [U, mem_iUnion, Finset.mem_range, mem_union]
            constructor
            · rintro ⟨i, hi, hp⟩
              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
              · exact Or.inl ⟨i, hlt, hp⟩
              · exact Or.inr hp
            · rintro (⟨i, hi, hp⟩ | hp)
              · exact ⟨i, Nat.lt_succ_of_lt hi, hp⟩
              · exact ⟨k, Nat.lt_succ_self k, hp⟩
          have hadd := indicatorConstLp_disjoint_union (p := 2) (hUm k) (hf k)
            (measure_ne_top P _) (measure_ne_top P _) hdisj_k (1 : ℝ)
          have heq : indicatorConstLp 2 (hUm (k + 1)) (measure_ne_top P _) (1 : ℝ) =
              indicatorConstLp 2 ((hUm k).union (hf k)) (measure_ne_top P _) (1 : ℝ) := by
            congr 1
          rw [heq, hadd]; exact M_sub.add_mem ihk (ih k)
      have hU_union : (⋃ k, U k) = ⋃ i, f i := by
        ext p; simp only [U, mem_iUnion, Finset.mem_range]
        exact ⟨fun ⟨_, i, _, hi⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i + 1, i, Nat.lt_succ_self i, hi⟩⟩
      have hsd (k : ℕ) : symmDiff (U k) (⋃ i, f i) = (⋃ i, f i) \ U k :=
        symmDiff_of_le (fun p hp ↦ hU_union ▸ mem_iUnion.mpr ⟨k, hp⟩)
      have hsub_k (k : ℕ) : U k ⊆ ⋃ i, f i := fun p hp ↦ hU_union ▸ mem_iUnion.mpr ⟨k, hp⟩
      have hm : Tendsto (fun k : ℕ ↦ P (U k)) atTop (𝓝 (P (⋃ i, f i))) :=
        hU_union ▸ tendsto_measure_iUnion_atTop (μ := P)
          (fun a b hab ↦ biUnion_subset_biUnion_left (Finset.range_mono hab))
      have htsub : Tendsto (fun k : ℕ ↦ P (⋃ i, f i) - P (U k)) atTop (𝓝 0) := by
        simpa only [tsub_self] using
          ENNReal.Tendsto.sub (tendsto_const_nhds (x := P (⋃ i, f i))) hm
            (Or.inl (measure_ne_top P _))
      have hsd_tend : Tendsto (fun k : ℕ ↦ P (symmDiff (U k) (⋃ i, f i))) atTop (𝓝 0) :=
        htsub.congr fun k ↦ by
          rw [hsd k, measure_sdiff (hsub_k k) (hUm k).nullMeasurableSet (measure_ne_top P _)]
      exact hM_closed.mem_of_tendsto
        (tendsto_indicatorConstLp_set (ht := hUm) (hμt := fun _ ↦ measure_ne_top P _)
          ENNReal.ofNat_ne_top hsd_tend)
        (Eventually.of_forall hUk_mem)
  refine Lp.induction (p := 2) ENNReal.ofNat_ne_top (motive := fun w : Lp ℝ 2 P ↦ w ∈ M_sub)
    (fun c E hE hPE ↦ ?_) (fun _ _ _ _ _ h₁ h₂ ↦ M_sub.add_mem h₁ h₂) hM_closed z
  rw [Lp.simpleFunc.coe_indicatorConst]
  have hsmul : indicatorConstLp 2 hE hPE.ne c =
      c • indicatorConstLp 2 hE (measure_ne_top P E) (1 : ℝ) := by
    refine Lp.ext ?_
    filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := P) (s := E) (c := c),
      Lp.coeFn_smul c (indicatorConstLp 2 hE (measure_ne_top P E) (1 : ℝ)),
      indicatorConstLp_coeFn (p := 2) (μ := P) (s := E) (hs := hE) (hμs := measure_ne_top P E)
        (c := (1 : ℝ))] with p h1 h2 h3
    rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul]
    by_cases hp : p ∈ E <;> simp [hp]
  rw [hsmul]; exact M_sub.smul_mem c (hind_set hE)

private lemma measurePreserving_prodCongr {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μA : Measure A} {μB : Measure B} [SigmaFinite μA] [SigmaFinite μB]
    {e₁ : A ≃ᵐ A} {e₂ : B ≃ᵐ B}
    (h₁ : MeasurePreserving e₁ μA μA) (h₂ : MeasurePreserving e₂ μB μB) :
    MeasurePreserving (e₁.prodCongr e₂) (μA.prod μB) (μA.prod μB) :=
  h₁.prod h₂

private lemma tendsto_inner_fiberReturn_centeredRect {X W : Type*} [MeasurableSpace X]
    [MeasurableSpace W] {μ : Measure X} {ρ : Measure W}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    (S : X ≃ᵐ X) (hS_erg : Ergodic S μ) {n : X → ℤ} (hn_meas : Measurable n)
    (hn_int : Integrable (fun x ↦ (n x : ℝ)) μ) (hn_mean : ∫ x, (n x : ℝ) ∂μ = 0)
    (U : W ≃ᵐ W) (hU_mix : IsStronglyMixing U ρ)
    {E_X : Set X} (hEX : MeasurableSet E_X) {E_W : Set W} (hEW : MeasurableSet E_W)
    (z : Lp ℝ 2 (μ.prod ρ)) :
    let Ψ_XW := fiberReturnEquiv S hn_meas (S.prodCongr U) measurable_fst
      (semiconj_fst_prodCongr S U)
    let hΨ_XW_mp := measurePreserving_fiberReturnEquiv S hn_meas (S.prodCongr U)
      (measurePreserving_prodCongr hS_erg.toMeasurePreserving hU_mix.measurePreserving)
      measurable_fst (semiconj_fst_prodCongr S U)
    let v : Lp ℝ 2 (μ.prod ρ) :=
      indicatorConstLp 2 (hEX.prod hEW) (measure_ne_top (μ.prod ρ) _) (1 : ℝ) -
        indicatorConstLp 2 (hEX.prod MeasurableSet.univ) (measure_ne_top (μ.prod ρ) _) (ρ.real E_W)
    Tendsto (fun M : ℕ ↦ ⟪(Lp.compMeasurePreserving Ψ_XW hΨ_XW_mp)^[M] v, z⟫_ℝ)
      atTop (𝓝 0) := by
  classical
  let S_ret := baseReturnEquiv S hn_meas
  let Ψ_XW := fiberReturnEquiv S hn_meas (S.prodCongr U) measurable_fst
    (semiconj_fst_prodCongr S U)
  let hΨ_XW_mp := measurePreserving_fiberReturnEquiv S hn_meas (S.prodCongr U)
    (measurePreserving_prodCongr hS_erg.toMeasurePreserving hU_mix.measurePreserving)
    measurable_fst (semiconj_fst_prodCongr S U)
  let v : Lp ℝ 2 (μ.prod ρ) :=
    indicatorConstLp 2 (hEX.prod hEW) (measure_ne_top (μ.prod ρ) _) (1 : ℝ) -
      indicatorConstLp 2 (hEX.prod MeasurableSet.univ) (measure_ne_top (μ.prod ρ) _) (ρ.real E_W)
  refine tendsto_inner_of_rect (norm_nonneg v)
    (fun M ↦ by rw [Lp.compMeasurePreserving_iterate hΨ_XW_mp M, Lp.norm_compMeasurePreserving])
    (fun C_X D_W hCX hDW ↦ ?_) z
  let J : ℕ → Set X := fun M ↦ ((S_ret : X → X)^[M] ⁻¹' E_X) ∩ C_X
  have hJ_meas (M : ℕ) : MeasurableSet (J M) := ((S_ret.measurable.iterate M) hEX).inter hCX
  let φ : ℕ → ℝ := fun k ↦ ρ.real ((U : W → W)^[k] ⁻¹' E_W ∩ D_W) - ρ.real E_W * ρ.real D_W
  have hφ_tend : Tendsto φ atTop (𝓝 0) := by
    simpa only [φ, sub_self] using
      ((isStronglyMixing_prob_iff.mp hU_mix).2 hEW hDW).sub_const (ρ.real E_W * ρ.real D_W)
  have hslice_meas {B : Set W} (hB : MeasurableSet B) (M : ℕ) :
      (μ.prod ρ).real (((Ψ_XW : X × W → X × W)^[M] ⁻¹' (E_X ×ˢ B)) ∩ (C_X ×ˢ D_W)) =
        ∫ x, (J M).indicator (fun x ↦ ρ.real
          ((U : W → W)^[cumZeroReturnTime S hn_meas M x] ⁻¹' B ∩ D_W)) x ∂μ := by
    have hEm : MeasurableSet (((Ψ_XW : X × W → X × W)^[M] ⁻¹' (E_X ×ˢ B)) ∩ (C_X ×ˢ D_W)) :=
      ((Ψ_XW.measurable.iterate M) (hEX.prod hB)).inter (hCX.prod hDW)
    rw [measureReal_def, Measure.prod_apply hEm]
    have hsec (x : X) :
        ρ (Prod.mk x ⁻¹' (((Ψ_XW : X × W → X × W)^[M] ⁻¹' (E_X ×ˢ B)) ∩ (C_X ×ˢ D_W))) =
          ENNReal.ofReal ((J M).indicator (fun x ↦ ρ.real
            ((U : W → W)^[cumZeroReturnTime S hn_meas M x] ⁻¹' B ∩ D_W)) x) := by
      have hpre : Prod.mk x ⁻¹'
          (((Ψ_XW : X × W → X × W)^[M] ⁻¹' (E_X ×ˢ B)) ∩ (C_X ×ˢ D_W)) =
          if x ∈ J M then (U : W → W)^[cumZeroReturnTime S hn_meas M x] ⁻¹' B ∩ D_W else ∅ := by
        ext w
        have hiter : (Ψ_XW : X × W → X × W)^[M] (x, w) =
            ((S_ret : X → X)^[M] x, (U : W → W)^[cumZeroReturnTime S hn_meas M x] w) :=
          fiberReturnEquiv_prod_iterate_apply S hn_meas U M x w
        by_cases hxJ : x ∈ J M
        · have hx1 : (S_ret : X → X)^[M] x ∈ E_X := hxJ.1
          have hx2 : x ∈ C_X := hxJ.2
          simp only [hxJ, ↓reduceIte, mem_preimage, mem_inter_iff, hiter, mem_prod, hx1, hx2,
            true_and]
        · have hnot : ¬ ((S_ret : X → X)^[M] x ∈ E_X ∧ x ∈ C_X) := hxJ
          simp only [hxJ, ↓reduceIte, mem_preimage, mem_inter_iff, hiter, mem_prod,
            mem_empty_iff_false, iff_false]
          rintro ⟨⟨h1, _⟩, ⟨h2, _⟩⟩
          exact hnot ⟨h1, h2⟩
      rw [hpre]
      by_cases hxJ : x ∈ J M
      · simp only [hxJ, ↓reduceIte, indicator_of_mem, measureReal_def,
          ENNReal.ofReal_toReal (measure_ne_top ρ _)]
      · simp [hxJ]
    simp_rw [hsec]
    have hfn_meas : Measurable (fun x : X ↦ (J M).indicator (fun x ↦ ρ.real
        ((U : W → W)^[cumZeroReturnTime S hn_meas M x] ⁻¹' B ∩ D_W)) x) :=
      ((measurable_of_countable fun k : ℕ ↦ ρ.real ((U : W → W)^[k] ⁻¹' B ∩ D_W)).comp
        (measurable_cumZeroReturnTime S hn_meas M)).indicator (hJ_meas M)
    rw [← integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun x ↦ indicator_nonneg (fun _ _ ↦ measureReal_nonneg) x)
      hfn_meas.aestronglyMeasurable]
  have hterm (M : ℕ) :
      ⟪(Lp.compMeasurePreserving Ψ_XW hΨ_XW_mp)^[M] v,
        indicatorConstLp 2 (hCX.prod hDW) (measure_ne_top (μ.prod ρ) _) (1 : ℝ)⟫_ℝ =
        ∫ x, (J M).indicator (fun x ↦ φ (cumZeroReturnTime S hn_meas M x)) x ∂μ := by
    dsimp only [v]
    rw [Lp.compMeasurePreserving_iterate hΨ_XW_mp M, map_sub,
      Lp.indicatorConstLp_compMeasurePreserving (hEX.prod hEW) _ 1 (hΨ_XW_mp.iterate M),
      Lp.indicatorConstLp_compMeasurePreserving (hEX.prod MeasurableSet.univ) _ (ρ.real E_W)
        (hΨ_XW_mp.iterate M),
      inner_sub_left,
      L2.real_inner_indicatorConstLp_one_indicatorConstLp_one
        ((hEX.prod hEW).preimage (hΨ_XW_mp.iterate M).measurable) (hCX.prod hDW),
      L2.inner_indicatorConstLp_indicatorConstLp
        ((hEX.prod MeasurableSet.univ).preimage (hΨ_XW_mp.iterate M).measurable) (hCX.prod hDW)
        _ _ (ρ.real E_W) 1]
    simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, one_mul]
    rw [hslice_meas hEW M, hslice_meas MeasurableSet.univ M]
    simp_rw [preimage_univ, univ_inter]
    have hf1_int : Integrable (fun x : X ↦ (J M).indicator (fun x ↦
        ρ.real ((U : W → W)^[cumZeroReturnTime S hn_meas M x] ⁻¹' E_W ∩ D_W)) x) μ := by
      refine Integrable.mono' (integrable_const (1 : ℝ))
        ((((measurable_of_countable fun k : ℕ ↦ ρ.real ((U : W → W)^[k] ⁻¹' E_W ∩ D_W)).comp
          (measurable_cumZeroReturnTime S hn_meas M)).indicator (hJ_meas M)).aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun _ _ ↦ measureReal_nonneg) x)]
      by_cases hxJ : x ∈ J M
      · simp only [hxJ, indicator_of_mem]
        exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
      · simp [hxJ]
    rw [← integral_mul_const,
      ← integral_sub hf1_int (((integrable_const (ρ.real D_W)).indicator (hJ_meas M)).mul_const _)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    by_cases hxJ : x ∈ J M
    · simp only [hxJ, indicator_of_mem, φ]; ring
    · rw [indicator_of_notMem hxJ, indicator_of_notMem hxJ, indicator_of_notMem hxJ, zero_mul,
        sub_zero]
  have hdom : Tendsto
      (fun M : ℕ ↦ ∫ x, (J M).indicator (fun x ↦ φ (cumZeroReturnTime S hn_meas M x)) x ∂μ)
      atTop (𝓝 (∫ _ : X, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (2 : ℝ))
      (fun M ↦ (((measurable_of_countable φ).comp
        (measurable_cumZeroReturnTime S hn_meas M)).indicator (hJ_meas M)).aestronglyMeasurable)
      (integrable_const 2) (fun M ↦ Eventually.of_forall fun x ↦ ?_) ?_
    · rw [Real.norm_eq_abs]
      by_cases hxJ : x ∈ J M
      · simp only [hxJ, indicator_of_mem, φ]
        have h1 : ρ.real ((U : W → W)^[cumZeroReturnTime S hn_meas M x] ⁻¹' E_W ∩ D_W) ≤ 1 :=
          (measureReal_mono (subset_univ _)).trans_eq probReal_univ
        have h2 : ρ.real E_W * ρ.real D_W ≤ 1 := by
          have hEW1 : ρ.real E_W ≤ 1 := (measureReal_mono (subset_univ _)).trans_eq probReal_univ
          have hDW1 : ρ.real D_W ≤ 1 := (measureReal_mono (subset_univ _)).trans_eq probReal_univ
          nlinarith [measureReal_nonneg (μ := ρ) (s := E_W), measureReal_nonneg (μ := ρ) (s := D_W)]
        have hnn1 : 0 ≤ ρ.real ((U : W → W)^[cumZeroReturnTime S hn_meas M x] ⁻¹' E_W ∩ D_W) :=
          measureReal_nonneg
        have hnn2 : 0 ≤ ρ.real E_W * ρ.real D_W := mul_nonneg measureReal_nonneg measureReal_nonneg
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · simp [hxJ]
    · have hae : ∀ᵐ x ∂μ, x ∈ zeroRecurrentBase S hn_meas :=
        ae_iff.mpr (measure_compl_zeroRecurrentBase_eq_zero S hS_erg hn_meas hn_int hn_mean)
      filter_upwards [hae] with x hx
      refine squeeze_zero_norm (fun M ↦ ?_)
        ((norm_zero (E := ℝ) ▸ hφ_tend.norm).comp
          (tendsto_atTop_mono (fun M ↦ le_cumZeroReturnTime_of_mem M hx) tendsto_id))
      by_cases hxJ : x ∈ J M <;> simp [hxJ]
  exact ((integral_zero X ℝ (μ := μ) ▸ hdom).congr fun M ↦ (hterm M).symm)

private lemma skewProduct_measure_rect3_eq {X Y W : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace W]
    {μ : Measure X} {ν : Measure Y} {ρ : Measure W}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (S : X ≃ᵐ X) (hS_erg : Ergodic S μ) (T : Y ≃ᵐ Y)
    {n : X → ℤ} (hn_meas : Measurable n) (hn_int : Integrable (fun x ↦ (n x : ℝ)) μ)
    (hn_mean : ∫ x, (n x : ℝ) ∂μ = 0)
    (U : W ≃ᵐ W) (hU_mix : IsStronglyMixing U ρ)
    {σ : Measure ((X × Y) × W)} [IsProbabilityMeasure σ]
    (hσ_mp : MeasurePreserving (Prod.map (intCocycleSkewProduct S T.toEquiv n) U) σ σ)
    (hσ_xy : σ.map Prod.fst = μ.prod ν)
    (hσ_xw : σ.map (fun p ↦ (p.1.1, p.2)) = μ.prod ρ)
    {E_X : Set X} (hEX : MeasurableSet E_X) {E_Y : Set Y} (hEY : MeasurableSet E_Y)
    {E_W : Set W} (hEW : MeasurableSet E_W) :
    σ ((E_X ×ˢ E_Y) ×ˢ E_W) = (μ.prod ν) (E_X ×ˢ E_Y) * ρ E_W := by
  let π_XW : (X × Y) × W → X × W := fun p ↦ (p.1.1, p.2)
  have hπ_XW_mp : MeasurePreserving π_XW σ (μ.prod ρ) :=
    ⟨(measurable_fst.comp measurable_fst).prodMk measurable_snd, hσ_xw⟩
  let F : (X × Y) × W ≃ᵐ (X × Y) × W := (intCocycleSkewProductEquiv S T hn_meas).prodCongr U
  have hF_comm : Semiconj (Prod.fst ∘ Prod.fst) F S := fun _ ↦ rfl
  let Ψ := fiberReturnEquiv S hn_meas F (measurable_fst.comp measurable_fst) hF_comm
  have hΨ_mp : MeasurePreserving Ψ σ σ :=
    measurePreserving_fiberReturnEquiv S hn_meas F hσ_mp
      (measurable_fst.comp measurable_fst) hF_comm
  let Ψ_XW := fiberReturnEquiv S hn_meas (S.prodCongr U) measurable_fst
    (semiconj_fst_prodCongr S U)
  have hΨ_XW_mp : MeasurePreserving Ψ_XW (μ.prod ρ) (μ.prod ρ) :=
    measurePreserving_fiberReturnEquiv S hn_meas (S.prodCongr U)
      (measurePreserving_prodCongr hS_erg.toMeasurePreserving hU_mix.measurePreserving)
      measurable_fst (semiconj_fst_prodCongr S U)
  have hΨ_apply (x : X) (y : Y) (w : W) :
      Ψ ((x, y), w) =
        (((S : X → X)^[zeroReturnTime S hn_meas x] x, y),
          (U : W → W)^[zeroReturnTime S hn_meas x] w) := by
    dsimp only [Ψ]
    rw [fiberReturnEquiv_apply, prodCongr_iterate_apply]
    have hR := intCocycleSkewProduct_iterate S T.toEquiv n (zeroReturnTime S hn_meas x) x y
    rw [birkhoffSum_zeroReturnTime_eq_zero, zpow_zero, Equiv.Perm.coe_one, id_eq] at hR
    exact Prod.ext hR rfl
  have hΨ_snd_fst (p : (X × Y) × W) : (Ψ p).1.2 = p.1.2 := by
    rcases p with ⟨⟨x, y⟩, w⟩; rw [hΨ_apply]
  have hΨ_intertwine : π_XW ∘ Ψ = Ψ_XW ∘ π_XW := by
    funext ⟨⟨x, y⟩, w⟩
    simp only [comp_apply, π_XW, hΨ_apply, Ψ_XW, fiberReturnEquiv_apply, prodCongr_iterate_apply]
  let ι_XW : Lp ℝ 2 (μ.prod ρ) →ₗᵢ[ℝ] Lp ℝ 2 σ := Lp.compMeasurePreservingₗᵢ ℝ π_XW hπ_XW_mp
  let K : Submodule ℝ (Lp ℝ 2 σ) := LinearMap.range ι_XW.toLinearMap
  have : CompleteSpace K := ι_XW.isometry.isClosedEmbedding.isClosed_range.completeSpace_coe
  let S_Y : Set ((X × Y) × W) := (univ ×ˢ E_Y) ×ˢ univ
  have hSY : MeasurableSet S_Y := (MeasurableSet.univ.prod hEY).prod MeasurableSet.univ
  let φ_Y : Lp ℝ 2 σ :=
    indicatorConstLp 2 hSY (measure_ne_top σ S_Y) (1 : ℝ) -
      indicatorConstLp 2 MeasurableSet.univ (measure_ne_top σ univ) (ν.real E_Y)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Lp ℝ 2 (μ.prod ρ), ι_XW ψ = K.starProjection φ_Y :=
    Submodule.starProjection_apply_mem K φ_Y
  have hψ_inner (u : Lp ℝ 2 (μ.prod ρ)) : ⟪ψ, u⟫_ℝ = ⟪φ_Y, ι_XW u⟫_ℝ := by
    have huK : ι_XW u ∈ K := LinearMap.mem_range_self ι_XW.toLinearMap u
    rw [← ι_XW.inner_map_map ψ u, hψ, Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr huK]
  let V : Lp ℝ 2 (μ.prod ρ) →ₗᵢ[ℝ] Lp ℝ 2 (μ.prod ρ) :=
    Lp.compMeasurePreservingₗᵢ ℝ Ψ_XW hΨ_XW_mp
  let V_inv : Lp ℝ 2 (μ.prod ρ) →ₗᵢ[ℝ] Lp ℝ 2 (μ.prod ρ) :=
    Lp.compMeasurePreservingₗᵢ ℝ Ψ_XW.symm (hΨ_XW_mp.symm Ψ_XW)
  have hV_right (w : Lp ℝ 2 (μ.prod ρ)) : V (V_inv w) = w := by
    change Lp.compMeasurePreserving Ψ_XW hΨ_XW_mp
      (Lp.compMeasurePreserving Ψ_XW.symm (hΨ_XW_mp.symm Ψ_XW) w) = w
    rw [← Lp.compMeasurePreserving_comp_apply]
    have hid : (Ψ_XW.symm : X × W → X × W) ∘ (Ψ_XW : X × W → X × W) = id := funext Ψ_XW.left_inv
    exact Lp.ext ((Lp.coeFn_compMeasurePreserving w _).trans
      (by simp only [hid]; exact EventuallyEq.rfl))
  have hΨ_φY : Lp.compMeasurePreserving Ψ hΨ_mp φ_Y = φ_Y := by
    dsimp only [φ_Y]
    rw [map_sub, Lp.indicatorConstLp_compMeasurePreserving hSY _ 1 hΨ_mp,
      Lp.indicatorConstLp_compMeasurePreserving MeasurableSet.univ _ (ν.real E_Y) hΨ_mp]
    have hpre_SY : Ψ ⁻¹' S_Y = S_Y := by
      ext p; simp only [S_Y, mem_preimage, mem_prod, mem_univ, true_and, and_true, hΨ_snd_fst]
    refine congrArg₂ (· - ·) (Lp.ext ?_) (Lp.ext ?_)
    · filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := σ) (s := Ψ ⁻¹' S_Y) (c := (1 : ℝ)),
        indicatorConstLp_coeFn (p := 2) (μ := σ) (s := S_Y) (c := (1 : ℝ))] with p h1 h2
      rw [h1, h2, hpre_SY]
    · filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := σ) (s := Ψ ⁻¹' univ) (c := ν.real E_Y),
        indicatorConstLp_coeFn (p := 2) (μ := σ) (s := univ) (c := ν.real E_Y)] with p h1 h2
      rw [h1, h2, preimage_univ]
  have hV_ψ : V ψ = ψ := by
    have horth (u : Lp ℝ 2 (μ.prod ρ)) : ⟪V ψ - ψ, V u⟫_ℝ = 0 := by
      rw [inner_sub_left, V.inner_map_map ψ u, hψ_inner u, hψ_inner (V u)]
      have hcomp_u : ι_XW (V u) = Lp.compMeasurePreserving Ψ hΨ_mp (ι_XW u) := by
        change Lp.compMeasurePreserving π_XW hπ_XW_mp
          (Lp.compMeasurePreserving Ψ_XW hΨ_XW_mp u) =
          Lp.compMeasurePreserving Ψ hΨ_mp (Lp.compMeasurePreserving π_XW hπ_XW_mp u)
        rw [← Lp.compMeasurePreserving_comp_apply, ← Lp.compMeasurePreserving_comp_apply]
        refine Lp.ext ?_
        filter_upwards [Lp.coeFn_compMeasurePreserving u (hΨ_XW_mp.comp hπ_XW_mp),
          Lp.coeFn_compMeasurePreserving u (hπ_XW_mp.comp hΨ_mp)] with p h1 h2
        rw [h1, h2]
        exact congrArg (u : X × W → ℝ) (congrFun hΨ_intertwine p).symm
      have hiso :
          ⟪Lp.compMeasurePreserving Ψ hΨ_mp φ_Y, Lp.compMeasurePreserving Ψ hΨ_mp (ι_XW u)⟫_ℝ =
            ⟪φ_Y, ι_XW u⟫_ℝ :=
        (Lp.compMeasurePreservingₗᵢ ℝ Ψ hΨ_mp).inner_map_map φ_Y (ι_XW u)
      rw [hcomp_u]
      nth_rw 2 [← hΨ_φY]
      rw [hiso, sub_self]
    have hself := horth (V_inv (V ψ - ψ))
    rw [hV_right] at hself
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)
  have hV_iter_ψ (M : ℕ) : (Lp.compMeasurePreserving Ψ_XW hΨ_XW_mp)^[M] ψ = ψ := by
    induction M with
    | zero => rfl
    | succ M ih => rw [iterate_succ_apply', ih]; exact hV_ψ
  let v : Lp ℝ 2 (μ.prod ρ) :=
    indicatorConstLp 2 (hEX.prod hEW) (measure_ne_top (μ.prod ρ) _) (1 : ℝ) -
      indicatorConstLp 2 (hEX.prod MeasurableSet.univ) (measure_ne_top (μ.prod ρ) _) (ρ.real E_W)
  have hconst (M : ℕ) : ⟪(Lp.compMeasurePreserving Ψ_XW hΨ_XW_mp)^[M] v, ψ⟫_ℝ = ⟪v, ψ⟫_ℝ := by
    nth_rw 1 [← hV_iter_ψ M]
    rw [Lp.compMeasurePreserving_iterate hΨ_XW_mp M]
    exact (Lp.compMeasurePreservingₗᵢ ℝ (Ψ_XW^[M]) (hΨ_XW_mp.iterate M)).inner_map_map v ψ
  have hvψ0 : ⟪ψ, v⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact tendsto_nhds_unique (tendsto_const_nhds.congr fun M ↦ (hconst M).symm)
      (tendsto_inner_fiberReturn_centeredRect S hS_erg hn_meas hn_int hn_mean U hU_mix hEX hEW ψ)
  have hexpand : ⟪ψ, v⟫_ℝ =
      σ.real ((E_X ×ˢ E_Y) ×ˢ E_W) - (μ.prod ν).real (E_X ×ˢ E_Y) * ρ.real E_W := by
    rw [hψ_inner v]
    change ⟪φ_Y, Lp.compMeasurePreserving π_XW hπ_XW_mp v⟫_ℝ = _
    dsimp only [v, φ_Y]
    rw [map_sub, Lp.indicatorConstLp_compMeasurePreserving (hEX.prod hEW) _ 1 hπ_XW_mp,
      Lp.indicatorConstLp_compMeasurePreserving (hEX.prod MeasurableSet.univ) _ (ρ.real E_W)
        hπ_XW_mp,
      inner_sub_right, inner_sub_left, inner_sub_left,
      L2.real_inner_indicatorConstLp_one_indicatorConstLp_one hSY _,
      L2.inner_indicatorConstLp_indicatorConstLp MeasurableSet.univ _ _ _ (ν.real E_Y) 1,
      L2.inner_indicatorConstLp_indicatorConstLp hSY _ _ _ 1 (ρ.real E_W),
      L2.inner_indicatorConstLp_indicatorConstLp MeasurableSet.univ _ _ _ (ν.real E_Y) (ρ.real E_W)]
    simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, one_mul, mul_one, univ_inter]
    have h1 : S_Y ∩ π_XW ⁻¹' (E_X ×ˢ E_W) = (E_X ×ˢ E_Y) ×ˢ E_W := by
      ext ⟨⟨x, y⟩, w⟩; simp [S_Y, π_XW]; tauto
    have h2 : σ.real (π_XW ⁻¹' (E_X ×ˢ E_W)) = μ.real E_X * ρ.real E_W := by
      rw [hπ_XW_mp.measureReal_preimage (hEX.prod hEW).nullMeasurableSet, measureReal_prod_prod]
    have h3 : S_Y ∩ π_XW ⁻¹' (E_X ×ˢ univ) = Prod.fst ⁻¹' (E_X ×ˢ E_Y) := by
      ext ⟨⟨x, y⟩, w⟩; simp [S_Y, π_XW]; tauto
    have h4 : σ.real (Prod.fst ⁻¹' (E_X ×ˢ E_Y)) = μ.real E_X * ν.real E_Y := by
      rw [(⟨measurable_fst, hσ_xy⟩ : MeasurePreserving Prod.fst σ (μ.prod ν)).measureReal_preimage
        (hEX.prod hEY).nullMeasurableSet, measureReal_prod_prod]
    have h5 : σ.real (π_XW ⁻¹' (E_X ×ˢ univ)) = μ.real E_X := by
      rw [hπ_XW_mp.measureReal_preimage (hEX.prod MeasurableSet.univ).nullMeasurableSet,
        measureReal_prod_prod, probReal_univ, mul_one]
    rw [h1, h2, h3, h4, h5, measureReal_prod_prod]; ring
  have hreal_eq := sub_eq_zero.mp (hexpand.symm.trans hvψ0)
  rw [measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul] at hreal_eq
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top σ _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).mp hreal_eq

/-- **Krygin–Atkinson Skew-Product Joining Disjointness Engine.** Let `S : X ≃ᵐ X` be an ergodic
automorphism of a probability space `(X, μ)`, `T : Y ≃ᵐ Y` a measurable automorphism of a
probability space `(Y, ν)`, `n : X → ℤ` a measurable integrable zero-mean cocycle, and `U : W ≃ᵐ W`
a strongly mixing automorphism of a probability space `(W, ρ)`. If `σ` is a measure on
`(X × Y) × W` invariant under `Prod.map (intCocycleSkewProduct S T.toEquiv n) U` whose `(X × Y)`
marginal is `μ.prod ν` and whose `(X × W)` marginal is `μ.prod ρ`, then `σ = (μ.prod ν).prod ρ`. -/
theorem eq_prod_of_measurePreserving_skewProduct_of_isStronglyMixing {X Y W : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace W]
    {μ : Measure X} {ν : Measure Y} {ρ : Measure W}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (S : X ≃ᵐ X) (hS_erg : Ergodic S μ) (T : Y ≃ᵐ Y)
    {n : X → ℤ} (hn_meas : Measurable n) (hn_int : Integrable (fun x ↦ (n x : ℝ)) μ)
    (hn_mean : ∫ x, (n x : ℝ) ∂μ = 0)
    (U : W ≃ᵐ W) (hU_mix : IsStronglyMixing U ρ)
    {σ : Measure ((X × Y) × W)}
    (hσ_mp : MeasurePreserving (Prod.map (intCocycleSkewProduct S T.toEquiv n) U) σ σ)
    (hσ_xy : σ.map Prod.fst = μ.prod ν)
    (hσ_xw : σ.map (fun p ↦ (p.1.1, p.2)) = μ.prod ρ) :
    σ = (μ.prod ν).prod ρ := by
  have : IsProbabilityMeasure σ := by
    have huniv : σ (Prod.fst ⁻¹' univ) = 1 := by
      rw [← Measure.map_apply measurable_fst MeasurableSet.univ, hσ_xy, measure_univ]
    exact ⟨by simpa using huniv⟩
  have hrect3 {E_X : Set X} {E_Y : Set Y} {E_W : Set W}
      (hEX : MeasurableSet E_X) (hEY : MeasurableSet E_Y) (hEW : MeasurableSet E_W) :
      σ ((E_X ×ˢ E_Y) ×ˢ E_W) = (μ.prod ν) (E_X ×ˢ E_Y) * ρ E_W :=
    skewProduct_measure_rect3_eq S hS_erg T hn_meas hn_int hn_mean U hU_mix
      hσ_mp hσ_xy hσ_xw hEX hEY hEW
  refine (Measure.prod_eq (μ := μ.prod ν) (ν := ρ) (μν := σ) fun E_XY E_W hEXY hEW ↦ ?_).symm
  induction E_XY, hEXY using MeasurableSpace.induction_on_inter
      generateFrom_prod.symm isPiSystem_prod with
  | empty => simp
  | basic s hs =>
    rcases hs with ⟨E_X, hEX, E_Y, hEY, rfl⟩
    exact hrect3 hEX hEY hEW
  | compl E hE ih =>
    have hsub : E ×ˢ E_W ⊆ (univ : Set (X × Y)) ×ˢ E_W := prod_mono (subset_univ E) Subset.rfl
    have hdiff : Eᶜ ×ˢ E_W = ((univ : Set (X × Y)) ×ˢ E_W) \ (E ×ˢ E_W) := by
      ext ⟨xy, w⟩; simp [mem_prod]; tauto
    have huniv_eq : σ ((univ : Set (X × Y)) ×ˢ E_W) = (μ.prod ν) univ * ρ E_W := by
      simpa only [univ_prod_univ] using hrect3 MeasurableSet.univ MeasurableSet.univ hEW
    rw [hdiff, measure_sdiff hsub (hE.prod hEW).nullMeasurableSet (measure_ne_top σ _), huniv_eq,
      ih, measure_compl hE (measure_ne_top _ _), ENNReal.sub_mul (fun _ _ ↦ measure_ne_top _ _)]
  | iUnion f hdisj hf ih =>
    have hunion : (⋃ i, f i) ×ˢ E_W = ⋃ i, (f i ×ˢ E_W) := iUnion_prod_const
    have hdisj' : Pairwise (Disjoint on fun i ↦ f i ×ˢ E_W) := fun i j hij ↦
      disjoint_left.mpr fun ⟨xy, _⟩ h1 h2 ↦ disjoint_left.mp (hdisj hij) h1.1 h2.1
    rw [hunion, measure_iUnion hdisj' (fun i ↦ (hf i).prod hEW), measure_iUnion hdisj hf,
      ← ENNReal.tsum_mul_right]
    exact tsum_congr ih

private def piFinsetInsertEquiv {ι Z : Type*} [DecidableEq ι] [MeasurableSpace Z]
    {K : Finset ι} {i₀ : ι} (hi₀ : i₀ ∉ K) :
    Z × (↥K → Z) ≃ᵐ (↥(insert i₀ K) → Z) :=
  (MeasurableEquiv.prodComm.trans
    (MeasurableEquiv.piOptionEquivProd (fun _ : Option ↥K ↦ Z)).symm).trans
    (MeasurableEquiv.piCongrLeft (fun _ : ↥(insert i₀ K) ↦ Z)
      (Finset.subtypeInsertEquivOption hi₀).symm)

private lemma piFinsetInsertEquiv_apply {ι Z : Type*} [DecidableEq ι] [MeasurableSpace Z]
    {K : Finset ι} {i₀ : ι} (hi₀ : i₀ ∉ K) (p : Z × (↥K → Z)) (j : ↥(insert i₀ K)) :
    piFinsetInsertEquiv hi₀ p j =
      if hj : j.1 = i₀ then p.1 else p.2 ⟨j.1, Finset.mem_of_mem_insert_of_ne j.2 hj⟩ := by
  simp only [piFinsetInsertEquiv, MeasurableEquiv.trans_apply, MeasurableEquiv.prodComm,
    MeasurableEquiv.coe_mk, Equiv.coe_prodComm, MeasurableEquiv.piOptionEquivProd,
    MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, Equiv.symm_symm,
    Finset.subtypeInsertEquivOption]
  by_cases hj : j.1 = i₀ <;>
    (simp [hj, Equiv.optionEquivSumPUnit, MeasurableEquiv.sumPiEquivProdPi,
      Equiv.sumPiEquivProdPi, MeasurableEquiv.prodCongr, MeasurableEquiv.piUnique]; rfl)

private lemma piFinsetInsertEquiv_symm_apply {ι Z : Type*} [DecidableEq ι] [MeasurableSpace Z]
    {K : Finset ι} {i₀ : ι} (hi₀ : i₀ ∉ K) (f : ↥(insert i₀ K) → Z) :
    (piFinsetInsertEquiv hi₀).symm f =
      (f ⟨i₀, Finset.mem_insert_self i₀ K⟩, fun k ↦ f ⟨k.1, Finset.mem_insert_of_mem k.2⟩) := by
  refine (piFinsetInsertEquiv hi₀).injective ?_
  rw [MeasurableEquiv.apply_symm_apply]
  funext j
  rw [piFinsetInsertEquiv_apply]
  by_cases hj : j.1 = i₀
  · have hjeq : j = ⟨i₀, Finset.mem_insert_self i₀ K⟩ := Subtype.ext hj
    subst hjeq; simp
  · simp [hj]

private lemma measurePreserving_piFinsetInsertEquiv {ι Z : Type*} [DecidableEq ι]
    [MeasurableSpace Z] {K : Finset ι} {i₀ : ι} (hi₀ : i₀ ∉ K) (m : Measure Z) [SigmaFinite m] :
    MeasurePreserving (piFinsetInsertEquiv (Z := Z) hi₀)
      (m.prod (Measure.pi fun _ : ↥K ↦ m))
      (Measure.pi fun _ : ↥(insert i₀ K) ↦ m) := by
  have hopt : MeasurePreserving
      (MeasurableEquiv.piOptionEquivProd (fun _ : Option ↥K ↦ Z)).symm
      ((Measure.pi fun _ : ↥K ↦ m).prod m)
      (Measure.pi fun _ : Option ↥K ↦ m) :=
    ⟨(MeasurableEquiv.piOptionEquivProd (fun _ : Option ↥K ↦ Z)).symm.measurable,
      Measure.pi_map_piOptionEquivProd (fun _ : Option ↥K ↦ m)⟩
  exact (measurePreserving_piCongrLeft (fun _ : ↥(insert i₀ K) ↦ m)
    (Finset.subtypeInsertEquivOption hi₀).symm).comp (hopt.comp Measure.measurePreserving_swap)

private lemma map_prod_unique_left {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Unique α] (π₀ : Measure α) [IsProbabilityMeasure π₀] (m : Measure β) [SigmaFinite m] :
    m.map (fun b : β ↦ ((default : α), b)) = π₀.prod m := by
  have hm : Measurable (fun b : β ↦ ((default : α), b)) := measurable_const.prodMk measurable_id
  refine (Measure.prod_eq (μ := π₀) (ν := m) (μν := m.map (fun b : β ↦ ((default : α), b)))
    fun s t hs ht ↦ ?_).symm
  rw [Measure.map_apply hm (hs.prod ht)]
  by_cases hd : (default : α) ∈ s
  · have hs_univ : s = univ := eq_univ_of_forall fun a ↦ Subsingleton.elim a default ▸ hd
    have hpre : (fun b : β ↦ ((default : α), b)) ⁻¹' (s ×ˢ t) = t := by ext b; simp [hd]
    rw [hpre, hs_univ, measure_univ, one_mul]
  · have hs_empty : s = ∅ :=
      eq_empty_of_forall_notMem fun a ha ↦ hd (Subsingleton.elim default a ▸ ha)
    have hpre : (fun b : β ↦ ((default : α), b)) ⁻¹' (s ×ˢ t) = ∅ := by ext b; simp [hd]
    rw [hpre, hs_empty]; simp

/-- **Product-Measure Triviality of Skew-Product Self-Joinings Over an Independent Base.** Let
`ι` be a finite index type, `S : X ≃ᵐ X` and `T : Y ≃ᵐ Y` measurable automorphisms of probability
spaces `(X, μ)` and `(Y, ν)`, and `n : X → ℤ` a measurable integrable cocycle with zero mean such
that `R = intCocycleSkewProduct S T.toEquiv n` is strongly mixing on `μ.prod ν`. If `η` is an
`R^{\otimes ι}`-invariant measure on `ι → X × Y` whose 1-dimensional marginals equal `μ.prod ν` and
whose projection onto the base cube `ι → X` equals `Measure.pi fun _ : ι ↦ μ`, then
`η = Measure.pi fun _ : ι ↦ μ.prod ν`. -/
theorem eq_pi_of_selfJoining_intCocycleSkewProduct {ι X Y : Type*} [Fintype ι]
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (S : X ≃ᵐ X) (T : Y ≃ᵐ Y) {n : X → ℤ} (hn_meas : Measurable n)
    (hn_int : Integrable (fun x ↦ (n x : ℝ)) μ) (hn_mean : ∫ x, (n x : ℝ) ∂μ = 0)
    (hR_mix : IsStronglyMixing (intCocycleSkewProduct S T.toEquiv n) (μ.prod ν))
    {η : Measure (ι → X × Y)}
    (hη_mp : MeasurePreserving (fun ω i ↦ intCocycleSkewProduct S T.toEquiv n (ω i)) η η)
    (hη_marg : ∀ i : ι, η.map (Function.eval i) = μ.prod ν)
    (hη_base : η.map (fun ω i ↦ (ω i).1) = Measure.pi fun _ : ι ↦ μ) :
    η = Measure.pi fun _ : ι ↦ μ.prod ν := by
  classical
  let R := intCocycleSkewProduct S T.toEquiv n
  let R_eq : X × Y ≃ᵐ X × Y := intCocycleSkewProductEquiv S T hn_meas
  have hS_mix : IsStronglyMixing S μ :=
    IsStronglyMixing.of_intCocycleSkewProduct_fst hR_mix S.measurable
  have hS_erg : Ergodic S μ := hS_mix.ergodic
  let proj (J : Finset ι) : (ι → X × Y) → (↥J → X × Y) × (↥(Jᶜ) → X) :=
    fun ω ↦ (fun j ↦ ω j.1, fun k ↦ (ω k.1).1)
  have hproj_meas (J : Finset ι) : Measurable (proj J) :=
    (Measurable.of_eval fun j ↦ measurable_pi_apply j.1).prodMk
      (Measurable.of_eval fun k ↦ measurable_fst.comp (measurable_pi_apply k.1))
  have hind : ∀ J : Finset ι,
      η.map (proj J) =
        (Measure.pi fun _ : ↥J ↦ μ.prod ν).prod (Measure.pi fun _ : ↥(Jᶜ) ↦ μ) := by
    intro J
    induction J using Finset.induction_on with
    | empty =>
      let e_idx : ↥((∅ : Finset ι)ᶜ) ≃ ι := Equiv.subtypeUnivEquiv (by simp)
      let e_pi := MeasurableEquiv.piCongrLeft (fun _ : ↥((∅ : Finset ι)ᶜ) ↦ X) e_idx.symm
      let g_left : (↥((∅ : Finset ι)ᶜ) → X) →
          (↥(∅ : Finset ι) → X × Y) × (↥((∅ : Finset ι)ᶜ) → X) := fun v ↦ (default, v)
      have hg_left_meas : Measurable g_left := measurable_const.prodMk measurable_id
      have hbase_meas : Measurable (fun ω : ι → X × Y ↦ fun i : ι ↦ (ω i).1) :=
        Measurable.of_eval fun i ↦ measurable_fst.comp (measurable_pi_apply i)
      have hcomp : (g_left ∘ e_pi) ∘ (fun ω i ↦ (ω i).1) = proj ∅ := by
        funext ω
        exact Prod.ext (funext fun j ↦ (Finset.notMem_empty j.1 j.2).elim) rfl
      rw [← hcomp, ← Measure.map_map (hg_left_meas.comp e_pi.measurable) hbase_meas, hη_base,
        ← Measure.map_map hg_left_meas e_pi.measurable,
        (measurePreserving_piCongrLeft (fun _ : ↥((∅ : Finset ι)ᶜ) ↦ μ) e_idx.symm).map_eq]
      exact map_prod_unique_left
        (Measure.pi fun _ : ↥(∅ : Finset ι) ↦ μ.prod ν)
        (Measure.pi fun _ : ↥((∅ : Finset ι)ᶜ) ↦ μ)
    | @insert i₀ J hi₀ ih =>
      let K_out : Finset ι := (insert i₀ J)ᶜ
      let W := (↥J → X × Y) × (↥K_out → X)
      let ρ : Measure W :=
        (Measure.pi fun _ : ↥J ↦ μ.prod ν).prod (Measure.pi fun _ : ↥K_out ↦ μ)
      let U : W ≃ᵐ W :=
        (MeasurableEquiv.piCongrRight fun _ : ↥J ↦ R_eq).prodCongr
          (MeasurableEquiv.piCongrRight fun _ : ↥K_out ↦ S)
      have hU_mix : IsStronglyMixing U ρ :=
        (isStronglyMixing_pi fun _ : ↥J ↦ hR_mix).prod
          (isStronglyMixing_pi fun _ : ↥K_out ↦ hS_mix)
      let Φ : (ι → X × Y) → (X × Y) × W :=
        fun ω ↦ (ω i₀, (fun j : ↥J ↦ ω j.1, fun k : ↥K_out ↦ (ω k.1).1))
      have hΦ_meas : Measurable Φ :=
        (measurable_pi_apply i₀).prodMk
          ((Measurable.of_eval fun j ↦ measurable_pi_apply j.1).prodMk
            (Measurable.of_eval fun k ↦ measurable_fst.comp (measurable_pi_apply k.1)))
      let σ : Measure ((X × Y) × W) := η.map Φ
      have hσ_mp : MeasurePreserving (Prod.map R U) σ σ := by
        have hRU_meas : Measurable (Prod.map R (U : W → W)) := R_eq.measurable.prodMap U.measurable
        refine ⟨hRU_meas, ?_⟩
        have hcomm : Prod.map R (U : W → W) ∘ Φ = Φ ∘ (fun ω i ↦ R (ω i)) := rfl
        rw [Measure.map_map hRU_meas hΦ_meas, hcomm, ← Measure.map_map hΦ_meas hη_mp.measurable,
          hη_mp.map_eq]
      have hσ_xy : σ.map Prod.fst = μ.prod ν := by
        rw [Measure.map_map measurable_fst hΦ_meas]; exact hη_marg i₀
      have hσ_xw : σ.map (fun p ↦ (p.1.1, p.2)) = μ.prod ρ := by
        have hi₀_out : i₀ ∉ K_out := by simp [K_out]
        have hcompl_eq : insert i₀ K_out = Jᶜ := by
          ext i; simp only [K_out, Finset.mem_insert, Finset.mem_compl]
          by_cases h : i = i₀ <;> simp [h, hi₀]
        let e_compl : ↥(insert i₀ K_out) ≃ ↥(Jᶜ) :=
          Equiv.subtypeEquivRight fun i ↦ by rw [hcompl_eq]
        let e_out : (↥(Jᶜ) → X) ≃ᵐ X × (↥K_out → X) :=
          (MeasurableEquiv.piCongrLeft (fun _ : ↥(Jᶜ) ↦ X) e_compl).symm.trans
            (piFinsetInsertEquiv (Z := X) hi₀_out).symm
        have he_out_mp : MeasurePreserving e_out
            (Measure.pi fun _ : ↥(Jᶜ) ↦ μ) (μ.prod (Measure.pi fun _ : ↥K_out ↦ μ)) :=
          ((measurePreserving_piFinsetInsertEquiv hi₀_out μ).symm _).comp
            ((measurePreserving_piCongrLeft (fun _ : ↥(Jᶜ) ↦ μ) e_compl).symm _)
        let reorder : (↥J → X × Y) × (X × (↥K_out → X)) → X × W :=
          (MeasurableEquiv.prodAssoc : (X × (↥J → X × Y)) × (↥K_out → X) ≃ᵐ X × W) ∘
            Prod.map Prod.swap id ∘
            (MeasurableEquiv.prodAssoc :
              ((↥J → X × Y) × X) × (↥K_out → X) ≃ᵐ (↥J → X × Y) × (X × (↥K_out → X))).symm
        have hreorder_mp : MeasurePreserving reorder
            ((Measure.pi fun _ : ↥J ↦ μ.prod ν).prod (μ.prod (Measure.pi fun _ : ↥K_out ↦ μ)))
            (μ.prod ρ) :=
          (measurePreserving_prodAssoc μ
            (Measure.pi fun _ : ↥J ↦ μ.prod ν) (Measure.pi fun _ : ↥K_out ↦ μ)).comp
            ((Measure.measurePreserving_swap.prod (MeasurePreserving.id _)).comp
              ((measurePreserving_prodAssoc (Measure.pi fun _ : ↥J ↦ μ.prod ν) μ
                (Measure.pi fun _ : ↥K_out ↦ μ)).symm _))
        let ψ_map := reorder ∘ Prod.map id e_out
        have hψ_mp := hreorder_mp.comp ((MeasurePreserving.id _).prod he_out_mp)
        have hπ_xw_meas : Measurable (fun p : (X × Y) × W ↦ (p.1.1, p.2)) :=
          (measurable_fst.comp measurable_fst).prodMk measurable_snd
        have hcomp_xw : (fun p : (X × Y) × W ↦ (p.1.1, p.2)) ∘ Φ = ψ_map ∘ proj J := by
          funext ω
          have he : e_out (fun k : ↥(Jᶜ) ↦ (ω k.1).1) =
              ((ω i₀).1, fun k : ↥K_out ↦ (ω k.1).1) :=
            piFinsetInsertEquiv_symm_apply hi₀_out
              ((MeasurableEquiv.piCongrLeft (fun _ : ↥(Jᶜ) ↦ X) e_compl).symm fun k ↦ (ω k.1).1)
          change ((ω i₀).1, (fun j : ↥J ↦ ω j.1, fun k : ↥K_out ↦ (ω k.1).1)) =
            reorder (fun j : ↥J ↦ ω j.1, e_out (fun k : ↥(Jᶜ) ↦ (ω k.1).1))
          rw [he]; rfl
        dsimp only [σ]
        rw [Measure.map_map hπ_xw_meas hΦ_meas, hcomp_xw,
          ← Measure.map_map hψ_mp.measurable (hproj_meas J), ih, hψ_mp.map_eq]
      have hσ_eq : η.map Φ = (μ.prod ν).prod ρ :=
        eq_prod_of_measurePreserving_skewProduct_of_isStronglyMixing S hS_erg T hn_meas hn_int
          hn_mean U hU_mix hσ_mp hσ_xy hσ_xw
      let θ : (X × Y) × W → (↥(insert i₀ J) → X × Y) × (↥K_out → X) :=
        Prod.map (piFinsetInsertEquiv (Z := X × Y) hi₀) id ∘
          (MeasurableEquiv.prodAssoc :
            ((X × Y) × (↥J → X × Y)) × (↥K_out → X) ≃ᵐ (X × Y) × W).symm
      have hθ_mp : MeasurePreserving θ ((μ.prod ν).prod ρ)
          ((Measure.pi fun _ : ↥(insert i₀ J) ↦ μ.prod ν).prod (Measure.pi fun _ : ↥K_out ↦ μ)) :=
        ((measurePreserving_piFinsetInsertEquiv hi₀ (μ.prod ν)).prod
          (MeasurePreserving.id _)).comp
          ((measurePreserving_prodAssoc (μ.prod ν) (Measure.pi fun _ : ↥J ↦ μ.prod ν)
            (Measure.pi fun _ : ↥K_out ↦ μ)).symm _)
      have hθ_comp : θ ∘ Φ = proj (insert i₀ J) := by
        funext ω
        refine Prod.ext (funext fun j ↦ ?_) rfl
        change piFinsetInsertEquiv hi₀ (ω i₀, fun j' : ↥J ↦ ω j'.1) j = ω j.1
        rw [piFinsetInsertEquiv_apply]
        by_cases hj : j.1 = i₀ <;> simp [hj]
      rw [← hθ_comp, ← Measure.map_map hθ_mp.measurable hΦ_meas, hσ_eq, hθ_mp.map_eq]
  have huniv := hind Finset.univ
  let e_univ : ↥(Finset.univ : Finset ι) ≃ ι := Equiv.subtypeUnivEquiv Finset.mem_univ
  let g_end : (↥(Finset.univ : Finset ι) → X × Y) × (↥((Finset.univ : Finset ι)ᶜ) → X) →
      (ι → X × Y) :=
    MeasurableEquiv.piCongrLeft (fun _ : ι ↦ X × Y) e_univ ∘ Prod.fst
  have hg_end_mp : MeasurePreserving g_end
      ((Measure.pi fun _ : ↥(Finset.univ : Finset ι) ↦ μ.prod ν).prod
        (Measure.pi fun _ : ↥((Finset.univ : Finset ι)ᶜ) ↦ μ))
      (Measure.pi fun _ : ι ↦ μ.prod ν) :=
    (measurePreserving_piCongrLeft (fun _ : ι ↦ μ.prod ν) e_univ).comp measurePreserving_fst
  have hg_comp : g_end ∘ proj Finset.univ = id := by funext ω i; rfl
  calc
    η = η.map id := Measure.map_id.symm
    _ = η.map (g_end ∘ proj Finset.univ) := by rw [hg_comp]
    _ = (η.map (proj Finset.univ)).map g_end :=
          (Measure.map_map hg_end_mp.measurable (hproj_meas Finset.univ)).symm
    _ = Measure.pi fun _ : ι ↦ μ.prod ν := by rw [huniv, hg_end_mp.map_eq]
end SkewProductJoiningEngine

/-! ### 4. Lifting the del Junco–Rudolph Property to Integer-Cocycle Skew Products -/

/-- **Lifting the del Junco–Rudolph Property to Integer-Cocycle Skew Products.** Let `S : X ≃ᵐ X`
and `T : Y ≃ᵐ Y` be measurable automorphisms of probability spaces `(X, μ)` and `(Y, ν)`, and let
`n : X → ℤ` be a measurable, integrable cocycle with zero mean `∫ x, (n x : ℝ) ∂μ = 0`. If the skew
product `R = intCocycleSkewProduct S T.toEquiv n` is strongly mixing on `μ.prod ν` and `S` has the
del Junco–Rudolph property on `(X, μ)`, then `R` inherits the del Junco–Rudolph property on
`μ.prod ν` (strong mixing or measure preservation of `T` alone is not required once `R` is strongly
mixing on `μ.prod ν`). -/
theorem HasDelJuncoRudolphProperty.intCocycleSkewProduct {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (S : X ≃ᵐ X) (T : Y ≃ᵐ Y) {n : X → ℤ} (hn_meas : Measurable n)
    (hn_int : Integrable (fun x ↦ (n x : ℝ)) μ) (hn_mean : ∫ x, (n x : ℝ) ∂μ = 0)
    (hR_mix : IsStronglyMixing
      (Papers.arxiv_2411_13486.intCocycleSkewProduct S T.toEquiv n) (μ.prod ν))
    (hS_jr : HasDelJuncoRudolphProperty S μ) :
    HasDelJuncoRudolphProperty
      (Papers.arxiv_2411_13486.intCocycleSkewProduct S T.toEquiv n) (μ.prod ν) := by
  let R := Papers.arxiv_2411_13486.intCocycleSkewProduct S T.toEquiv n
  refine ⟨inferInstance, hR_mix.measurePreserving, fun m hm η hη ↦ ?_⟩
  obtain ⟨_, hη_prob, hη_mp, hη_1d, hη_2d⟩ := hη
  let π_base : (Fin m → X × Y) → (Fin m → X) := fun ω i ↦ (ω i).1
  have hπ_base : Measurable π_base :=
    Measurable.of_eval fun i ↦ measurable_fst.comp (measurable_pi_apply i)
  let η_X : Measure (Fin m → X) := η.map π_base
  have hS_pi_meas : Measurable (fun u : Fin m → X ↦ fun i ↦ S (u i)) :=
    Measurable.of_eval fun i ↦ S.measurable.comp (measurable_pi_apply i)
  have hηX_mp : MeasurePreserving (fun u i ↦ S (u i)) η_X η_X :=
    ⟨hS_pi_meas, by
      rw [Measure.map_map hS_pi_meas hπ_base]
      exact (Measure.map_map hπ_base hη_mp.measurable).symm.trans (congrArg _ hη_mp.map_eq)⟩
  have hηX_1d (i : Fin m) : η_X.map (Function.eval i) = μ := by
    rw [Measure.map_map (measurable_pi_apply i) hπ_base]
    exact (Measure.map_map measurable_fst (measurable_pi_apply i)).symm.trans
      ((congrArg _ (hη_1d i)).trans measurePreserving_fst.map_eq)
  have hηX_2d (i j : Fin m) (hij : i ≠ j) : η_X.map (fun u ↦ (u i, u j)) = μ.prod μ := by
    rw [Measure.map_map ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) hπ_base]
    exact (Measure.map_map (measurable_fst.prodMap measurable_fst)
      ((measurable_pi_apply i).prodMk (measurable_pi_apply j))).symm.trans
      ((congrArg _ (hη_2d i j hij)).trans (measurePreserving_fst.prod measurePreserving_fst).map_eq)
  have hηX_jr : η_X = Measure.pi fun _ : Fin m ↦ μ :=
    hS_jr.2.2 m hm η_X ⟨inferInstance, inferInstance, hηX_mp, hηX_1d, hηX_2d⟩
  exact eq_pi_of_selfJoining_intCocycleSkewProduct S T hn_meas hn_int hn_mean hR_mix
    hη_mp hη_1d hηX_jr

/-! ### 5. Negative Witness: 3-Fold XOR Self-Joining of the Fair Bernoulli Shift -/

section XorCounterexample

private lemma map_bne_infinitePi_uniformBoolMeasure (u : ℤ → Bool) :
    (Measure.infinitePi fun _ : ℤ ↦ uniformBoolMeasure).map (fun v z ↦ bne (u z) (v z)) =
      Measure.infinitePi fun _ : ℤ ↦ uniformBoolMeasure := by
  rw [Measure.infinitePi_map_pi (fun _ : ℤ ↦ uniformBoolMeasure)
    (fun z ↦ measurable_of_countable (fun b ↦ bne (u z) b))]
  refine congrArg Measure.infinitePi (funext fun z ↦ ?_)
  cases u z
  · have hid : (fun b : Bool ↦ bne false b) = id := by funext b; cases b <;> rfl
    rw [hid, Measure.map_id]
  · have hnot : (fun b : Bool ↦ bne true b) = not := by funext b; cases b <;> rfl
    rw [hnot]; exact measurePreserving_not_uniformBoolMeasure.map_eq

private lemma measurePreserving_xorShear_int_bool :
    let β := Measure.infinitePi fun _ : ℤ ↦ uniformBoolMeasure
    MeasurePreserving (fun p : (ℤ → Bool) × (ℤ → Bool) ↦ (p.1, fun z ↦ bne (p.1 z) (p.2 z)))
      (β.prod β) (β.prod β) := by
  let β := Measure.infinitePi fun _ : ℤ ↦ uniformBoolMeasure
  let shear : (ℤ → Bool) × (ℤ → Bool) → (ℤ → Bool) × (ℤ → Bool) :=
    fun p ↦ (p.1, fun z ↦ bne (p.1 z) (p.2 z))
  have hshear_meas : Measurable shear :=
    measurable_fst.prodMk (Measurable.of_eval fun z ↦
      (measurable_of_countable (Function.uncurry bne)).comp
        (((measurable_pi_apply z).comp measurable_fst).prodMk
          ((measurable_pi_apply z).comp measurable_snd)))
  refine ⟨hshear_meas, Measure.ext fun E hE ↦ ?_⟩
  rw [Measure.map_apply hshear_meas hE, Measure.prod_apply (hshear_meas hE), Measure.prod_apply hE]
  refine lintegral_congr fun u ↦ ?_
  have hpre : Prod.mk u ⁻¹' (shear ⁻¹' E) =
      (fun v z ↦ bne (u z) (v z)) ⁻¹' (Prod.mk u ⁻¹' E) := rfl
  have hfu : Measurable (fun v : ℤ → Bool ↦ fun z ↦ bne (u z) (v z)) :=
    Measurable.of_eval fun z ↦
      (measurable_of_countable (fun b ↦ bne (u z) b)).comp (measurable_pi_apply z)
  rw [hpre, ← Measure.map_apply hfu (measurable_prodMk_left hE),
    map_bne_infinitePi_uniformBoolMeasure u]

/-- **Negative Witness for the del Junco–Rudolph Property.** On `ℤ → Bool` equipped with the fair
two-sided Bernoulli product measure `Measure.infinitePi fun _ : ℤ ↦ uniformBoolMeasure`, the unit
coordinate shift `coordShift (· + 1)` fails the del Junco–Rudolph property, witnessed by the
3-fold coordinatewise XOR self-joining `(u, v) ↦ ![u, v, fun z ↦ bne (u z) (v z)]`. -/
theorem not_hasDelJuncoRudolphProperty_coordShift_int_bool :
    ¬ HasDelJuncoRudolphProperty
        (coordShift (· + (1 : ℤ)) : (ℤ → Bool) → (ℤ → Bool))
        (Measure.infinitePi fun _ : ℤ ↦ uniformBoolMeasure) := by
  intro hjr
  let β : Measure (ℤ → Bool) := Measure.infinitePi fun _ : ℤ ↦ uniformBoolMeasure
  let S₀ : (ℤ → Bool) → (ℤ → Bool) := coordShift (· + (1 : ℤ))
  have hS₀_mp : MeasurePreserving S₀ β β :=
    measurePreserving_coordShift_infinitePi uniformBoolMeasure (add_left_injective (1 : ℤ))
  let xorVec : (ℤ → Bool) × (ℤ → Bool) → (Fin 3 → ℤ → Bool) :=
    fun p ↦ ![p.1, p.2, fun z ↦ bne (p.1 z) (p.2 z)]
  have hxor_meas : Measurable xorVec := by
    refine Measurable.of_eval fun i ↦ ?_
    fin_cases i
    · exact measurable_fst
    · exact measurable_snd
    · exact Measurable.of_eval fun z ↦
        (measurable_of_countable (Function.uncurry bne)).comp
          (((measurable_pi_apply z).comp measurable_fst).prodMk
            ((measurable_pi_apply z).comp measurable_snd))
  let η : Measure (Fin 3 → ℤ → Bool) := (β.prod β).map xorVec
  have hS₀_pi_meas : Measurable (fun ω : Fin 3 → ℤ → Bool ↦ fun i ↦ S₀ (ω i)) :=
    Measurable.of_eval fun i ↦ hS₀_mp.measurable.comp (measurable_pi_apply i)
  have hη_mp : MeasurePreserving (fun ω i ↦ S₀ (ω i)) η η := by
    refine ⟨hS₀_pi_meas, ?_⟩
    have hcomm : (fun ω : Fin 3 → ℤ → Bool ↦ fun i ↦ S₀ (ω i)) ∘ xorVec =
        xorVec ∘ Prod.map S₀ S₀ := by ext p i z; fin_cases i <;> simp [xorVec, S₀]
    rw [Measure.map_map hS₀_pi_meas hxor_meas, hcomm,
      ← Measure.map_map hxor_meas (hS₀_mp.prod hS₀_mp).measurable, (hS₀_mp.prod hS₀_mp).map_eq]
  let shear : (ℤ → Bool) × (ℤ → Bool) → (ℤ → Bool) × (ℤ → Bool) :=
    fun p ↦ (p.1, fun z ↦ bne (p.1 z) (p.2 z))
  have hshear_mp : MeasurePreserving shear (β.prod β) (β.prod β) :=
    measurePreserving_xorShear_int_bool
  have hswap_mp : MeasurePreserving (Prod.swap : (ℤ → Bool) × (ℤ → Bool) → _)
      (β.prod β) (β.prod β) := Measure.measurePreserving_swap
  have hη_1d (i : Fin 3) : η.map (Function.eval i) = β := by
    rw [Measure.map_map (measurable_pi_apply i) hxor_meas]
    fin_cases i
    · exact measurePreserving_fst.map_eq
    · exact measurePreserving_snd.map_eq
    · exact (measurePreserving_snd.comp hshear_mp).map_eq
  have hη_2d (i j : Fin 3) (hij : i ≠ j) : η.map (fun ω ↦ (ω i, ω j)) = β.prod β := by
    rw [Measure.map_map ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) hxor_meas]
    fin_cases i <;> fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · exact (hij rfl).elim
    · exact Measure.map_id
    · exact hshear_mp.map_eq
    · exact hswap_mp.map_eq
    · exact (hij rfl).elim
    · have heq : ((fun ω : Fin 3 → ℤ → Bool ↦ (ω 1, ω 2)) ∘ xorVec) = shear ∘ Prod.swap := by
        ext p z <;> [rfl; (dsimp [xorVec, shear]; cases p.1 z <;> cases p.2 z <;> rfl)]
      rw [heq]; exact (hshear_mp.comp hswap_mp).map_eq
    · exact (hswap_mp.comp hshear_mp).map_eq
    · have heq : ((fun ω : Fin 3 → ℤ → Bool ↦ (ω 2, ω 1)) ∘ xorVec) =
          Prod.swap ∘ shear ∘ Prod.swap := by
        ext p z <;> [(dsimp [xorVec, shear]; cases p.1 z <;> cases p.2 z <;> rfl); rfl]
      rw [heq]; exact (hswap_mp.comp (hshear_mp.comp hswap_mp)).map_eq
    · exact (hij rfl).elim
  have hη_eq : η = Measure.pi fun _ : Fin 3 ↦ β :=
    hjr.2.2 3 (by omega) η ⟨inferInstance, inferInstance, hη_mp, hη_1d, hη_2d⟩
  let ev0 : (Fin 3 → ℤ → Bool) → (Fin 3 → Bool) := fun ω i ↦ ω i 0
  have hev0_meas : Measurable ev0 :=
    Measurable.of_eval fun i ↦ (measurable_pi_apply (0 : ℤ)).comp (measurable_pi_apply i)
  let bad : Set (Fin 3 → ℤ → Bool) := ev0 ⁻¹' {![false, false, true]}
  have hη_bad : η bad = 0 := by
    rw [Measure.map_apply hxor_meas (hev0_meas (measurableSet_singleton ![false, false, true]))]
    have hempty : xorVec ⁻¹' bad = ∅ := by
      ext ⟨u, v⟩
      simp only [bad, ev0, xorVec, mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
      intro h
      have h0 : u 0 = false := congrFun h 0
      have h1 : v 0 = false := congrFun h 1
      have h2 : bne (u 0) (v 0) = true := congrFun h 2
      rw [h0, h1] at h2; exact Bool.false_ne_true h2
    rw [hempty, measure_empty]
  have hpi_bad : (Measure.pi fun _ : Fin 3 ↦ β) bad ≠ 0 := by
    have hev0_mp : MeasurePreserving ev0 (Measure.pi fun _ : Fin 3 ↦ β)
        (Measure.pi fun _ : Fin 3 ↦ uniformBoolMeasure) :=
      measurePreserving_pi _ _ fun _ ↦ measurePreserving_eval_infinitePi _ 0
    dsimp only [bad]
    rw [hev0_mp.measure_preimage (measurableSet_singleton ![false, false, true]).nullMeasurableSet,
      ← Set.univ_pi_singleton, Measure.pi_pi]
    simp only [uniformBoolMeasure_singleton, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_ne_zero 3 (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top)
  exact hpi_bad (hη_eq ▸ hη_bad)
end XorCounterexample
end Papers.arxiv_2411_13486
