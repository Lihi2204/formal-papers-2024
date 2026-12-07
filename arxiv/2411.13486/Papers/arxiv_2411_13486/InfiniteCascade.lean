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

public import PaperLib.Analysis.LectureErgodicTransformations.FirstReturn
public import PaperLib.MeasureTheory.Measure.Atomless
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Papers.arxiv_2411_13486.CylindricalCascade

import PaperLib.Dynamics.Ergodic.HopfDecomposition

/-!
# Infinite Krygin–Atkinson Theorem and Kakutani Induced Cylindrical Cascades

This module formalizes Section 3 of Valery V. Ryzhikov, *Around Krygin-Atkinson, Shneiberg
theorems, the recurrence with zero integrals* (`arXiv:2411.13486v2`), establishing the infinite
Krygin–Atkinson theorem via Kakutani's induced transformation and induced cocycle on a
finite-measure subset, automatic conservativity of ergodic automorphisms on atomless spaces, and an
explicit counterexample on $(\mathbb{Z}, \mu_{\mathrm{cnt}})$ witnessing the necessity of
conservativity or atomlessness on standard Borel $\sigma$-finite spaces.

## Main declarations

- `inducedCocycle`, `measurable_inducedCocycle`:
  the Kakutani induced
  cocycle $\tilde f(x) = \sum_{i = 0}^{n(x) - 1} f(S^i x)$ over the first return time $n(x)$ to $A$.
- `Conservative.symm`: symmetry of conservativity under inversion of a
  measure-preserving measurable equivalence $S : X \simeq^{\mathrm{m}} X$.
- `biRecurrentCore`,
  `measurableSet_biRecurrentCore`,
  `measure_compl_biRecurrentCore_eq_zero`: the strictly $S$-invariant core
  of points
  whose entire $\mathbb{Z}$-orbit has finite forward and backward first return times whenever it
  visits $A$, carrying full measure under any conservative automorphism.
- `inducedSubEquiv`,
  `measurePreserving_inducedSubEquiv`,
  `measurePreserving_inducedMap_restrict_of_conservative`,
  `ergodic_inducedSubEquiv`,
  `ergodic_inducedMap_restrict_of_conservative`: the invertible induced
  measurable
  equivalence on $A \cap \mathrm{biRecurrentCore}\;S\;A$, together with its measure preservation
  and ergodicity on arbitrary conservative spaces without finite-ambient-measure assumptions.
- `integrableOn_and_setIntegral_inducedCocycle`,
  `integrable_and_integral_inducedCocycle`: Kakutani's tower identity
  $\int_A \tilde f\,d\mu = \int_X f\,d\mu$ and integrability of the induced cocycle for an ergodic
  conservative automorphism and $f \in L^1(\mu)$.
- `conservative_of_ergodic_of_isAtomless`,
  `conservative_of_ergodic_of_standardBorel_noAtoms`: automatic
  conservativity of
  ergodic automorphisms on atomless measure spaces and singleton-null $\sigma$-finite standard Borel
  spaces.
- `conservative_cylindricalCascade_of_sigmaFinite_conservative`,
  `conservative_cylindricalCascade_of_isAtomless`,
  `conservative_cylindricalCascade_of_standardBorel_noAtoms`,
  `ae_infinite_birkhoffSum_eq_zero_of_sigmaFinite_conservative`: the
  infinite
  Krygin–Atkinson theorem establishing conservativity of $C(x, z) = (S x, z + f(x))$ on
  $(X \times \mathbb{Z}, \mu \times \mu_{\mathrm{cnt}})$ and almost-everywhere infinitely many zero
  Birkhoff sums.
- `intShiftDipoleCocycle`,
  `ergodic_addRight_one_int_count`,
  `integrable_intShiftDipoleCocycle`,
  `integral_intShiftDipoleCocycle`,
  `not_conservative_cylindricalCascade_intShiftDipoleCocycle`: atomic
  standard Borel
  counterexample on $(\mathbb{Z}, \mu_{\mathrm{cnt}})$ with unit shift $x \mapsto x + 1$ and dipole
  cocycle $\mathbf{1}_{\{0\}} - \mathbf{1}_{\{1\}}$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.13486v2`), Section 3:
- Induced transformation $\tilde S x = S^{n(x)} x$, induced cocycle
  $\tilde f(x) = \sum_{i = 0}^{n(x) - 1} f(S^i x)$, ergodicity of $\tilde S$ on $A$, and identity
  $\int_A \tilde f\,d\mu = \int_X f\,d\mu$ (`main.tex` lines 157–164; Russian lines 374–381):
  `inducedCocycle`, `biRecurrentCore`,
  `inducedSubEquiv`,
  `measurePreserving_inducedSubEquiv`,
  `measurePreserving_inducedMap_restrict_of_conservative`,
  `ergodic_inducedSubEquiv`,
  `ergodic_inducedMap_restrict_of_conservative`,
  `integrableOn_and_setIntegral_inducedCocycle`,
  `integrable_and_integral_inducedCocycle`.
- Infinite Krygin–Atkinson theorem and reduction from $\sigma$-finite measure to finite measure via
  the induced cylindrical cascade (`main.tex` lines 148–166; Russian lines 364–383):
  `conservative_of_ergodic_of_isAtomless`,
  `conservative_of_ergodic_of_standardBorel_noAtoms`,
  `conservative_cylindricalCascade_of_sigmaFinite_conservative`,
  `conservative_cylindricalCascade_of_isAtomless`,
  `conservative_cylindricalCascade_of_standardBorel_noAtoms`,
  `ae_infinite_birkhoffSum_eq_zero_of_sigmaFinite_conservative`.

## Formalization notes

In `arXiv:2411.13486v2` (`main.tex` lines 151–154; Russian lines 367–370), the infinite
Krygin–Atkinson assertion is stated for an arbitrary ergodic automorphism $S$ of a standard space
$(X, \mu)$ with $\sigma$-finite measure without excluding atomic dissipative orbits (or assuming
conservativity of $S$). On $X = \mathbb{Z}$ with counting measure $\mu = \mu_{\mathrm{cnt}}$, the
space is standard Borel and $\sigma$-finite, the unit shift $S(x) = x + 1$ is an ergodic
automorphism (`ergodic_addRight_one_int_count`), and the dipole cocycle
$f = \mathbf{1}_{\{0\}} - \mathbf{1}_{\{1\}}$ is integrable with zero mean
(`integrable_intShiftDipoleCocycle`,
`integral_intShiftDipoleCocycle`),
yet the cylindrical cascade $C(x, z) = (x + 1, z + f(x))$ is not conservative because every
singleton wanders
(`not_conservative_cylindricalCascade_intShiftDipoleCocycle`). In
the proof sketch (`main.tex` lines 157–160), picking $A \subseteq X$ of finite positive measure and
forming the first-return map $\tilde S(x) = S^{n(x)} x$ implicitly uses almost-everywhere finite
return times to $A$, i.e. conservativity of $S$. We formalize both sharp repaired versions: under
explicit `Conservative S μ`
(`conservative_cylindricalCascade_of_sigmaFinite_conservative`) and under
atomlessness
(`conservative_cylindricalCascade_of_isAtomless` and
`conservative_cylindricalCascade_of_standardBorel_noAtoms`), where
ergodicity implies
conservativity automatically (`conservative_of_ergodic_of_isAtomless`).
-/

public section

open Filter Function Set
open scoped ENNReal symmDiff Topology

namespace Papers.arxiv_2411_13486

open MeasureTheory

/-! ### 1. Induced Cocycle and Symmetrized Conservative Recurrence -/

/-- The Kakutani induced integer cocycle over `A : Set X` for `S : X → X` and `f : X → ℤ`, summing
`f` along the forward orbit up to `(firstReturnTime S A x).toNat` (taking value `0` when
`firstReturnTime S A x = ⊤`). -/
noncomputable def inducedCocycle {X : Type*} (S : X → X) (A : Set X) (f : X → ℤ) (x : X) : ℤ :=
  birkhoffSum S f (firstReturnTime S A x).toNat x

/-- Definitional unfolding of `inducedCocycle`. -/
lemma inducedCocycle_def {X : Type*} (S : X → X) (A : Set X) (f : X → ℤ) (x : X) :
    inducedCocycle S A f x = birkhoffSum S f (firstReturnTime S A x).toNat x := by rfl

/-- When `firstReturnTime S A x = (n : ℕ∞)` is finite, `inducedCocycle S A f x` equals the `n`-step
Birkhoff sum `birkhoffSum S f n x`. -/
@[simp, grind ←]
lemma inducedCocycle_of_firstReturnTime_eq_nat {X : Type*} {S : X → X} {A : Set X} {f : X → ℤ}
    {x : X} {n : ℕ} (h : firstReturnTime S A x = (n : ℕ∞)) :
    inducedCocycle S A f x = birkhoffSum S f n x := by
  rw [inducedCocycle_def, h, ENat.toNat_natCast]

/-- When `firstReturnTime S A x = ⊤`, `inducedCocycle S A f x` vanishes. -/
@[simp, grind =]
lemma inducedCocycle_of_firstReturnTime_eq_top {X : Type*} {S : X → X} {A : Set X} {f : X → ℤ}
    {x : X} (h : firstReturnTime S A x = ⊤) :
    inducedCocycle S A f x = 0 := by
  rw [inducedCocycle_def, h, ENat.toNat_top, birkhoffSum_zero, Pi.zero_apply]

private lemma measurable_birkhoffSum_int' {X : Type*} [MeasurableSpace X] {S : X → X}
    (hS : Measurable S) {f : X → ℤ} (hf : Measurable f) (n : ℕ) :
    Measurable (birkhoffSum S f n) := by
  unfold birkhoffSum
  exact Finset.measurable_sum _ fun k _ ↦ hf.comp (hS.iterate k)

/-- Measurability of `inducedCocycle S A f` for measurable `S`, `A`, and `f`. -/
theorem measurable_inducedCocycle {X : Type*} [MeasurableSpace X] {S : X → X}
    (hS : Measurable S) {A : Set X} (hA : MeasurableSet A) {f : X → ℤ} (hf : Measurable f) :
    Measurable (inducedCocycle S A f) := by
  have hmeas_ret : Measurable (firstReturnTime S A) := measurable_firstReturnTime hS hA
  intro B hB
  have hdecomp : inducedCocycle S A f ⁻¹' B =
      ((fun _ : X ↦ (0 : ℤ)) ⁻¹' B ∩ firstReturnTime S A ⁻¹' {⊤}) ∪
        ⋃ n : ℕ, (birkhoffSum S f n ⁻¹' B ∩ firstReturnTime S A ⁻¹' {(n : ℕ∞)}) := by
    ext x
    cases h : firstReturnTime S A x using ENat.recTopCoe with
    | top => simp [h]
    | coe n =>
      simp only [mem_preimage, inducedCocycle_of_firstReturnTime_eq_nat h, mem_union, mem_inter_iff,
        mem_singleton_iff, h, ENat.natCast_ne_top, and_false, false_or, mem_iUnion, Nat.cast_inj]
      exact ⟨fun hxB ↦ ⟨n, hxB, rfl⟩, fun ⟨_, hmB, hnm⟩ ↦ hnm ▸ hmB⟩
  rw [hdecomp]
  refine ((measurable_const hB).inter (hmeas_ret (measurableSet_singleton ⊤))).union ?_
  exact MeasurableSet.iUnion fun n ↦
    ((measurable_birkhoffSum_int' hS hf n) hB).inter
      (hmeas_ret (measurableSet_singleton (n : ℕ∞)))

private lemma isWanderingSet_symm_iff {X : Type*} (e : X ≃ X) {W : Set X} :
    IsWanderingSet e.symm W ↔ IsWanderingSet e W := by
  have hleft : LeftInverse (e.symm : X → X) (e : X → X) := e.left_inv
  have hright : RightInverse (e.symm : X → X) (e : X → X) := e.right_inv
  simp only [isWanderingSet_iff_forall_iterate_notMem]
  refine ⟨fun h x hxW n hn hmem ↦ ?_, fun h x hxW n hn hmem ↦ ?_⟩
  · exact h (e^[n] x) hmem n hn ((hleft.iterate n x).symm ▸ hxW)
  · exact h (e.symm^[n] x) hmem n hn ((hright.iterate n x).symm ▸ hxW)

/-- If a measurable equivalence `S : X ≃ᵐ X` preserves `μ` and is conservative with respect to `μ`,
then its inverse `S.symm` is also conservative with respect to `μ`. -/
theorem Conservative.symm {X : Type*} [MeasurableSpace X] {μ : Measure X} {S : X ≃ᵐ X}
    (hS_mp : MeasurePreserving S μ μ) (hS_cons : Conservative S μ) :
    Conservative S.symm μ := by
  rw [(hS_mp.symm S).quasiMeasurePreserving.conservative_iff_forall_isWanderingSet_null]
  intro W hWm hWw
  exact hS_cons.measure_eq_zero_of_isWanderingSet hWm ((isWanderingSet_symm_iff S.toEquiv).mp hWw)

/-! ### 2. Bi-Recurrent Invariant Core and Invertible Induced Equivalence -/

private lemma symm_iterate_iterate_apply {X : Type*} [MeasurableSpace X] (S : X ≃ᵐ X) (n : ℕ)
    (x : X) : (S.symm : X → X)^[n] ((S : X → X)^[n] x) = x :=
  (S.left_inv : LeftInverse (S.symm : X → X) (S : X → X)).iterate n x

private lemma iterate_symm_iterate_apply {X : Type*} [MeasurableSpace X] (S : X ≃ᵐ X) (n : ℕ)
    (x : X) : (S : X → X)^[n] ((S.symm : X → X)^[n] x) = x :=
  (S.right_inv : RightInverse (S.symm : X → X) (S : X → X)).iterate n x

private lemma zpow_natCast_apply {X : Type*} [MeasurableSpace X] (S : X ≃ᵐ X) (n : ℕ) (x : X) :
    (S.toEquiv ^ (n : ℤ)) x = (S : X → X)^[n] x := by
  rw [zpow_natCast, Equiv.Perm.coe_pow, MeasurableEquiv.coe_toEquiv]

private lemma zpow_neg_natCast_apply {X : Type*} [MeasurableSpace X] (S : X ≃ᵐ X) (n : ℕ) (x : X) :
    (S.toEquiv ^ (-(n : ℤ))) x = (S.symm : X → X)^[n] x := by
  rw [zpow_neg, zpow_natCast, ← inv_pow, Equiv.Perm.inv_def, Equiv.Perm.coe_pow]
  rfl

private lemma measurable_zpow {X : Type*} [MeasurableSpace X] (S : X ≃ᵐ X) (n : ℤ) :
    Measurable ⇑(S.toEquiv ^ n) := by
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · simpa only [funext (zpow_natCast_apply S k)] using S.measurable.iterate k
  · simpa only [funext (zpow_neg_natCast_apply S k)] using S.symm.measurable.iterate k

private lemma measurePreserving_zpow {X : Type*} [MeasurableSpace X] {μ : Measure X} {S : X ≃ᵐ X}
    (hS : MeasurePreserving S μ μ) (n : ℤ) :
    MeasurePreserving ⇑(S.toEquiv ^ n) μ μ := by
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · simpa only [funext (zpow_natCast_apply S k)] using hS.iterate k
  · simpa only [funext (zpow_neg_natCast_apply S k)] using (hS.symm S).iterate k

private lemma measure_compl_iUnion_zpow_eq_zero {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {S : X ≃ᵐ X} (hS : Ergodic S μ) {B : Set X} (hBm : MeasurableSet B) (hμB : μ B ≠ 0) :
    μ (⋃ n : ℤ, ⇑(S.toEquiv ^ n) ⁻¹' B)ᶜ = 0 := by
  let U : Set X := ⋃ n : ℤ, ⇑(S.toEquiv ^ n) ⁻¹' B
  have hUm : MeasurableSet U := MeasurableSet.iUnion fun n ↦ measurable_zpow S n hBm
  have hU_inv : S ⁻¹' U = U := by
    ext x
    simp only [U, mem_preimage, mem_iUnion]
    refine ⟨fun ⟨n, hn⟩ ↦ ⟨n + 1, ?_⟩, fun ⟨m, hm⟩ ↦ ⟨m - 1, ?_⟩⟩
    · have hz : (S.toEquiv ^ (n + 1)) x = (S.toEquiv ^ n) (S x) := by
        rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, MeasurableEquiv.coe_toEquiv]
      rwa [hz]
    · have hz : (S.toEquiv ^ (m - 1)) (S x) = (S.toEquiv ^ m) x := by
        have h1 : S x = (S.toEquiv ^ (1 : ℤ)) x := by rw [zpow_one, MeasurableEquiv.coe_toEquiv]
        rw [h1, ← Equiv.Perm.mul_apply, ← zpow_add, sub_add_cancel]
      rwa [hz]
  have hU_ae : S ⁻¹' U =ᵐ[μ] U :=
    Eventually.of_forall fun x ↦ Set.ext_iff.mp hU_inv x
  rcases hS.measure_self_or_compl_eq_zero hUm.nullMeasurableSet hU_ae with
    hU0 | hUc0
  · exact (hμB (measure_mono_null (fun x hx ↦ mem_iUnion.mpr ⟨0, by simpa using hx⟩) hU0)).elim
  · exact hUc0

/-- The doubly-recurrent invariant core of `A : Set X` under `S : X ≃ᵐ X`: the set of points `x : X`
every `ℤ`-iterate of which, whenever it belongs to `A`, has finite forward and backward first return
times to `A`. -/
def biRecurrentCore {X : Type*} [MeasurableSpace X] (S : X ≃ᵐ X) (A : Set X) : Set X :=
  ⋂ n : ℤ, ⇑(S.toEquiv ^ n) ⁻¹'
    {x | x ∈ A → firstReturnTime S A x ≠ ⊤ ∧ firstReturnTime S.symm A x ≠ ⊤}

/-- Definitional unfolding of `biRecurrentCore`. -/
lemma biRecurrentCore_def {X : Type*} [MeasurableSpace X] (S : X ≃ᵐ X) (A : Set X) :
    biRecurrentCore S A =
      ⋂ n : ℤ, ⇑(S.toEquiv ^ n) ⁻¹'
        {x | x ∈ A → firstReturnTime S A x ≠ ⊤ ∧ firstReturnTime S.symm A x ≠ ⊤} := by rfl

/-- Pointwise membership characterization for `biRecurrentCore`. -/
@[simp, grind =]
lemma mem_biRecurrentCore_iff {X : Type*} [MeasurableSpace X] {S : X ≃ᵐ X} {A : Set X} {x : X} :
    x ∈ biRecurrentCore S A ↔
      ∀ n : ℤ, (S.toEquiv ^ n) x ∈ A →
        firstReturnTime S A ((S.toEquiv ^ n) x) ≠ ⊤ ∧
          firstReturnTime S.symm A ((S.toEquiv ^ n) x) ≠ ⊤ := by
  simp [biRecurrentCore_def]

/-- Measurability of `biRecurrentCore S A` for a measurable set `A`. -/
theorem measurableSet_biRecurrentCore {X : Type*} [MeasurableSpace X] (S : X ≃ᵐ X) {A : Set X}
    (hA : MeasurableSet A) : MeasurableSet (biRecurrentCore S A) := by
  have hG_eq : {x : X | x ∈ A → firstReturnTime S A x ≠ ⊤ ∧ firstReturnTime S.symm A x ≠ ⊤} =
      Aᶜ ∪ ((firstReturnTime S A ⁻¹' {⊤})ᶜ ∩ (firstReturnTime S.symm A ⁻¹' {⊤})ᶜ) := by
    ext x
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_inter_iff, mem_preimage,
      mem_singleton_iff]
    tauto
  have hGm : MeasurableSet
      {x : X | x ∈ A → firstReturnTime S A x ≠ ⊤ ∧ firstReturnTime S.symm A x ≠ ⊤} := by
    rw [hG_eq]
    exact hA.compl.union
      (((measurable_firstReturnTime S.measurable hA (measurableSet_singleton ⊤)).compl).inter
        ((measurable_firstReturnTime S.symm.measurable hA (measurableSet_singleton ⊤)).compl))
  exact MeasurableSet.iInter fun n ↦ measurable_zpow S n hGm

/-- Symmetry of `biRecurrentCore` under `MeasurableEquiv.symm`. -/
@[simp, grind =]
lemma biRecurrentCore_symm {X : Type*} [MeasurableSpace X] (S : X ≃ᵐ X) (A : Set X) :
    biRecurrentCore S.symm A = biRecurrentCore S A := by
  ext x
  simp only [mem_biRecurrentCore_iff, MeasurableEquiv.symm_symm]
  have hz (n : ℤ) : (S.symm.toEquiv ^ n) x = (S.toEquiv ^ (-n)) x := by
    change ((S.toEquiv⁻¹) ^ n) x = (S.toEquiv ^ (-n)) x
    rw [inv_zpow, zpow_neg]
  simp_rw [hz, and_comm]
  exact ⟨fun h n ↦ by simpa using h (-n), fun h n ↦ h (-n)⟩

/-- Exact `ℤ`-orbit invariance of `biRecurrentCore S A`. -/
lemma zpow_mem_biRecurrentCore_iff {X : Type*} [MeasurableSpace X] (S : X ≃ᵐ X) (A : Set X)
    (m : ℤ) (x : X) :
    (S.toEquiv ^ m) x ∈ biRecurrentCore S A ↔ x ∈ biRecurrentCore S A := by
  simp only [mem_biRecurrentCore_iff]
  have hz (n : ℤ) : (S.toEquiv ^ n) ((S.toEquiv ^ m) x) = (S.toEquiv ^ (n + m)) x := by
    rw [← Equiv.Perm.mul_apply, ← zpow_add]
  simp_rw [hz]
  exact ⟨fun h k ↦ by simpa using h (k - m), fun h n ↦ h (n + m)⟩

/-- Forward invariance of `biRecurrentCore S A` under `S`. -/
@[grind =]
lemma apply_mem_biRecurrentCore_iff {X : Type*} [MeasurableSpace X] (S : X ≃ᵐ X) (A : Set X)
    (x : X) : S x ∈ biRecurrentCore S A ↔ x ∈ biRecurrentCore S A := by
  simpa only [zpow_one, MeasurableEquiv.coe_toEquiv] using zpow_mem_biRecurrentCore_iff S A 1 x

/-- Backward invariance of `biRecurrentCore S A` under `S.symm`. -/
@[grind =]
lemma symm_apply_mem_biRecurrentCore_iff {X : Type*} [MeasurableSpace X] (S : X ≃ᵐ X) (A : Set X)
    (x : X) : S.symm x ∈ biRecurrentCore S A ↔ x ∈ biRecurrentCore S A := by
  have h1 : S.symm x = (S.toEquiv ^ (-1 : ℤ)) x := by simp [Equiv.Perm.inv_def]
  simpa only [← h1] using zpow_mem_biRecurrentCore_iff S A (-1) x

/-- Preimage invariance `S ⁻¹' biRecurrentCore S A = biRecurrentCore S A`. -/
@[simp, grind =]
lemma preimage_biRecurrentCore {X : Type*} [MeasurableSpace X] (S : X ≃ᵐ X) (A : Set X) :
    S ⁻¹' biRecurrentCore S A = biRecurrentCore S A := by
  ext x
  exact apply_mem_biRecurrentCore_iff S A x

/-- Inverse-preimage invariance `S.symm ⁻¹' biRecurrentCore S A = biRecurrentCore S A`. -/
@[simp, grind =]
lemma symm_preimage_biRecurrentCore {X : Type*} [MeasurableSpace X] (S : X ≃ᵐ X) (A : Set X) :
    S.symm ⁻¹' biRecurrentCore S A = biRecurrentCore S A := by
  ext x
  exact symm_apply_mem_biRecurrentCore_iff S A x

private lemma iterate_mem_biRecurrentCore_iff {X : Type*} [MeasurableSpace X] (S : X ≃ᵐ X)
    (A : Set X) (k : ℕ) (x : X) :
    (S : X → X)^[k] x ∈ biRecurrentCore S A ↔ x ∈ biRecurrentCore S A := by
  rw [← zpow_natCast_apply S k x]
  exact zpow_mem_biRecurrentCore_iff S A (k : ℤ) x

private lemma symm_iterate_mem_biRecurrentCore_iff {X : Type*} [MeasurableSpace X] (S : X ≃ᵐ X)
    (A : Set X) (k : ℕ) (x : X) :
    (S.symm : X → X)^[k] x ∈ biRecurrentCore S A ↔ x ∈ biRecurrentCore S A := by
  rw [← zpow_neg_natCast_apply S k x]
  exact zpow_mem_biRecurrentCore_iff S A (-(k : ℤ)) x

/-- When `S : X ≃ᵐ X` preserves `μ` and is conservative with respect to `μ`, the complement of
`biRecurrentCore S A` has `μ`-measure zero for every measurable set `A`. -/
theorem measure_compl_biRecurrentCore_eq_zero {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {S : X ≃ᵐ X} (hS_mp : MeasurePreserving S μ μ) (hS_cons : Conservative S μ) {A : Set X}
    (hA : MeasurableSet A) : μ (biRecurrentCore S A)ᶜ = 0 := by
  let G : Set X := {x | x ∈ A → firstReturnTime S A x ≠ ⊤ ∧ firstReturnTime S.symm A x ≠ ⊤}
  have hGm_compl : MeasurableSet Gᶜ := by
    have hG_eq : G =
        Aᶜ ∪ ((firstReturnTime S A ⁻¹' {⊤})ᶜ ∩ (firstReturnTime S.symm A ⁻¹' {⊤})ᶜ) := by
      ext x
      simp only [G, mem_ofPred_eq, mem_union, mem_compl_iff, mem_inter_iff, mem_preimage,
        mem_singleton_iff]
      tauto
    rw [hG_eq]
    exact (hA.compl.union
      (((measurable_firstReturnTime S.measurable hA (measurableSet_singleton ⊤)).compl).inter
        ((measurable_firstReturnTime S.symm.measurable hA
          (measurableSet_singleton ⊤)).compl))).compl
  have hμGc : μ Gᶜ = 0 := by
    rw [compl_eq_univ_sdiff, measure_eq_zero_iff_ae_notMem]
    have h1 := hS_cons.ae_firstReturnTime_ne_top hA.nullMeasurableSet
    have h2 := (Conservative.symm hS_mp hS_cons).ae_firstReturnTime_ne_top hA.nullMeasurableSet
    filter_upwards [h1, h2] with x hx1 hx2 ⟨_, hxnot⟩
    exact hxnot fun hxA ↦ ⟨hx1 hxA, hx2 hxA⟩
  have hcompl : (biRecurrentCore S A)ᶜ = ⋃ n : ℤ, ⇑(S.toEquiv ^ n) ⁻¹' Gᶜ := by
    rw [biRecurrentCore_def, compl_iInter]
    rfl
  rw [hcompl]
  refine measure_iUnion_null fun n ↦ ?_
  rw [(measurePreserving_zpow hS_mp n).measure_preimage hGm_compl.nullMeasurableSet]
  exact hμGc

private lemma restrict_biRecurrentCore_inter_eq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {S : X ≃ᵐ X} (hS_mp : MeasurePreserving S μ μ) (hS_cons : Conservative S μ) {A : Set X}
    (hA : MeasurableSet A) :
    μ.restrict (A ∩ biRecurrentCore S A) = μ.restrict A := by
  refine Measure.restrict_congr_set (measure_symmDiff_eq_zero_iff.mp ?_)
  refine measure_mono_null (fun x hx ↦ ?_) (measure_compl_biRecurrentCore_eq_zero hS_mp hS_cons hA)
  simp only [symmDiff_def, mem_union, Set.mem_sdiff, mem_inter_iff, mem_compl_iff] at hx ⊢
  tauto

private lemma firstReturnTime_ne_top_of_mem_biRecurrentCore {X : Type*} [MeasurableSpace X]
    {S : X ≃ᵐ X} {A : Set X} {x : X} (hx : x ∈ A ∩ biRecurrentCore S A) :
    firstReturnTime S A x ≠ ⊤ :=
  ((mem_biRecurrentCore_iff.mp hx.2 0) (by simpa using hx.1)).1

private lemma inducedMap_mem_biRecurrentCore_inter {X : Type*} [MeasurableSpace X] (S : X ≃ᵐ X)
    (A : Set X) {x : X} (hx : x ∈ A ∩ biRecurrentCore S A) :
    inducedMap S A x ∈ A ∩ biRecurrentCore S A := by
  have hne : firstReturnTime S A x ≠ ⊤ := firstReturnTime_ne_top_of_mem_biRecurrentCore hx
  set k : ℕ := (firstReturnTime S A x).toNat
  have hk_eq : firstReturnTime S A x = (k : ℕ∞) := (ENat.natCast_toNat hne).symm
  rw [inducedMap_of_firstReturnTime_eq_nat hk_eq]
  exact ⟨(firstReturnTime_eq_nat_iff.mp hk_eq).2.1,
    (iterate_mem_biRecurrentCore_iff S A k x).mpr hx.2⟩

private lemma inducedMap_symm_inducedMap_of_mem_biRecurrentCore {X : Type*} [MeasurableSpace X]
    (S : X ≃ᵐ X) (A : Set X) {x : X} (hx : x ∈ A ∩ biRecurrentCore S A) :
    inducedMap S.symm A (inducedMap S A x) = x := by
  have hne : firstReturnTime S A x ≠ ⊤ := firstReturnTime_ne_top_of_mem_biRecurrentCore hx
  set k : ℕ := (firstReturnTime S A x).toNat
  have hk_eq : firstReturnTime S A x = (k : ℕ∞) := (ENat.natCast_toNat hne).symm
  obtain ⟨hk1, _, hmin⟩ := firstReturnTime_eq_nat_iff.mp hk_eq
  rw [inducedMap_of_firstReturnTime_eq_nat hk_eq]
  have hsymm_ret : firstReturnTime S.symm A ((S : X → X)^[k] x) = (k : ℕ∞) := by
    rw [firstReturnTime_eq_nat_iff]
    refine ⟨hk1, by simpa only [symm_iterate_iterate_apply S k x] using hx.1, fun j hj1 hjk ↦ ?_⟩
    have hsplit : (S : X → X)^[k] x = (S : X → X)^[j] ((S : X → X)^[k - j] x) := by
      rw [← iterate_add_apply, Nat.add_sub_of_le hjk.le]
    rw [hsplit, symm_iterate_iterate_apply S j]
    exact hmin (k - j) (by omega) (by omega)
  rw [inducedMap_of_firstReturnTime_eq_nat hsymm_ret]
  exact symm_iterate_iterate_apply S k x

/-- Kakutani's invertible induced measurable equivalence on `↥(A ∩ biRecurrentCore S A)` for a
measurable automorphism `S : X ≃ᵐ X` and measurable set `A ⊆ X`: the forward map applies
`inducedMap S A` and the inverse map applies `inducedMap S.symm A`. -/
noncomputable def inducedSubEquiv {X : Type*} [MeasurableSpace X] (S : X ≃ᵐ X) {A : Set X}
    (hA : MeasurableSet A) :
    ↥(A ∩ biRecurrentCore S A) ≃ᵐ ↥(A ∩ biRecurrentCore S A) where
  toFun x := ⟨inducedMap S A x.1, inducedMap_mem_biRecurrentCore_inter S A x.2⟩
  invFun y := ⟨inducedMap S.symm A y.1, by
    have hy' : y.1 ∈ A ∩ biRecurrentCore S.symm A := by
      rw [biRecurrentCore_symm S A]
      exact y.2
    have himg := inducedMap_mem_biRecurrentCore_inter S.symm A hy'
    rwa [biRecurrentCore_symm S A] at himg⟩
  left_inv x := Subtype.ext (inducedMap_symm_inducedMap_of_mem_biRecurrentCore S A x.2)
  right_inv y := Subtype.ext <| by
    have hy' : y.1 ∈ A ∩ biRecurrentCore S.symm A := by
      rw [biRecurrentCore_symm S A]
      exact y.2
    simpa only [MeasurableEquiv.symm_symm] using
      inducedMap_symm_inducedMap_of_mem_biRecurrentCore S.symm A hy'
  measurable_toFun := ((measurable_inducedMap S.measurable hA).comp measurable_subtype_coe
    ).subtype_mk
  measurable_invFun := ((measurable_inducedMap S.symm.measurable hA).comp measurable_subtype_coe
    ).subtype_mk

/-- Coercion characterization of `inducedSubEquiv` in ambient
coordinates. -/
lemma inducedSubEquiv_def {X : Type*} [MeasurableSpace X] (S : X ≃ᵐ X) {A : Set X}
    (hA : MeasurableSet A) (x : ↥(A ∩ biRecurrentCore S A)) :
    ((inducedSubEquiv S hA x) : X) = inducedMap S A x.1 := by rfl

/-- Coercion of `inducedSubEquiv S hA x` to `X` evaluates to `inducedMap S A x.1`. -/
@[simp, grind =]
lemma coe_inducedSubEquiv_apply {X : Type*} [MeasurableSpace X] (S : X ≃ᵐ X) {A : Set X}
    (hA : MeasurableSet A) (x : ↥(A ∩ biRecurrentCore S A)) :
    ((inducedSubEquiv S hA x) : X) = inducedMap S A x.1 := by rfl

/-- Coercion of `(inducedSubEquiv S hA).symm y` to `X` evaluates to `inducedMap S.symm A y.1`. -/
@[simp, grind =]
lemma coe_inducedSubEquiv_symm_apply {X : Type*} [MeasurableSpace X] (S : X ≃ᵐ X) {A : Set X}
    (hA : MeasurableSet A) (y : ↥(A ∩ biRecurrentCore S A)) :
    (((inducedSubEquiv S hA).symm y) : X) = inducedMap S.symm A y.1 := by rfl

/-- Explicit iterate form of `inducedSubEquiv S hA` via `(firstReturnTime S A x.1).toNat`. -/
lemma coe_inducedSubEquiv_apply_eq_iterate {X : Type*} [MeasurableSpace X] (S : X ≃ᵐ X) {A : Set X}
    (hA : MeasurableSet A) (x : ↥(A ∩ biRecurrentCore S A)) :
    ((inducedSubEquiv S hA x) : X) = (S : X → X)^[(firstReturnTime S A x.1).toNat] x.1 := by
  have hk : firstReturnTime S A x.1 = ((firstReturnTime S A x.1).toNat : ℕ∞) :=
    (ENat.natCast_toNat (firstReturnTime_ne_top_of_mem_biRecurrentCore x.2)).symm
  rw [coe_inducedSubEquiv_apply, inducedMap_of_firstReturnTime_eq_nat hk]

/-- Explicit iterate form of `(inducedSubEquiv S hA).symm` via
`(firstReturnTime S.symm A y.1).toNat`. -/
lemma coe_inducedSubEquiv_symm_apply_eq_iterate {X : Type*} [MeasurableSpace X] (S : X ≃ᵐ X)
    {A : Set X} (hA : MeasurableSet A) (y : ↥(A ∩ biRecurrentCore S A)) :
    (((inducedSubEquiv S hA).symm y) : X) =
      (S.symm : X → X)^[(firstReturnTime S.symm A y.1).toNat] y.1 := by
  have hy' : y.1 ∈ A ∩ biRecurrentCore S.symm A := by
    rw [biRecurrentCore_symm S A]
    exact y.2
  have hk : firstReturnTime S.symm A y.1 = ((firstReturnTime S.symm A y.1).toNat : ℕ∞) :=
    (ENat.natCast_toNat (firstReturnTime_ne_top_of_mem_biRecurrentCore hy')).symm
  rw [coe_inducedSubEquiv_symm_apply, inducedMap_of_firstReturnTime_eq_nat hk]

/-! ### 3. Measure Preservation, Ergodicity, and the Kakutani Tower Integral Identity -/

private lemma measurableEmbedding_iterate_equiv {X : Type*} [MeasurableSpace X] (S : X ≃ᵐ X)
    (n : ℕ) : MeasurableEmbedding (S : X → X)^[n] := by
  induction n with
  | zero => exact MeasurableEmbedding.id
  | succ n ih => simpa only [iterate_succ] using ih.comp S.measurableEmbedding

/-- When `μ A ≠ ⊤`, the pullback measure `μ.comap Subtype.val` on `↥(A ∩ biRecurrentCore S A)` is
a finite measure. -/
theorem isFiniteMeasure_comap_biRecurrentCore {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (S : X ≃ᵐ X) {A : Set X} (hA : MeasurableSet A) (hA_fin : μ A ≠ ⊤) :
    IsFiniteMeasure (μ.comap (Subtype.val : ↥(A ∩ biRecurrentCore S A) → X)) := by
  have hA' : MeasurableSet (A ∩ biRecurrentCore S A) :=
    hA.inter (measurableSet_biRecurrentCore S hA)
  refine ⟨?_⟩
  rw [comap_subtype_coe_apply hA', image_univ, Subtype.range_coe_subtype, ofPred_mem_eq]
  exact (measure_mono inter_subset_left).trans_lt hA_fin.lt_top

/-- Kakutani's induced equivalence `inducedSubEquiv S hA` preserves the subtype measure
`μ.comap Subtype.val` on `↥(A ∩ biRecurrentCore S A)` for any measure-preserving automorphism `S`
(without any finiteness assumption on `μ`). -/
theorem measurePreserving_inducedSubEquiv {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (S : X ≃ᵐ X) (hS_mp : MeasurePreserving S μ μ) {A : Set X} (hA : MeasurableSet A) :
    MeasurePreserving (inducedSubEquiv S hA)
      (μ.comap Subtype.val) (μ.comap Subtype.val) := by
  let A' : Set X := A ∩ biRecurrentCore S A
  have hA' : MeasurableSet A' := hA.inter (measurableSet_biRecurrentCore S hA)
  let e := inducedSubEquiv S hA
  refine ⟨e.measurable, Measure.ext fun E hE ↦ ?_⟩
  rw [Measure.map_apply e.measurable hE, comap_subtype_coe_apply hA',
    comap_subtype_coe_apply hA']
  let B : Set X := (Subtype.val : ↥A' → X) '' E
  have hBm : MeasurableSet B := (MeasurableEmbedding.subtype_coe hA').measurableSet_image.mpr hE
  have hB_sub : B ⊆ A' := Subtype.coe_image_subset A' E
  let R : ℕ → Set X := fun n ↦ {x ∈ A' | firstReturnTime S A x = (n : ℕ∞)}
  have hRm (n : ℕ) : MeasurableSet (R n) :=
    hA'.inter (measurable_firstReturnTime S.measurable hA (measurableSet_singleton (n : ℕ∞)))
  have hEmb (n : ℕ) : MeasurableEmbedding (S : X → X)^[n] := measurableEmbedding_iterate_equiv S n
  have hImg_meas (n : ℕ) : MeasurableSet ((S : X → X)^[n] '' R n) :=
    (hEmb n).measurableSet_image.mpr (hRm n)
  have hdisjR : Pairwise (Disjoint on R) := fun _ _ hmn ↦
    disjoint_left.mpr fun _ hxm hxn ↦ hmn (Nat.cast_injective (hxm.2.symm.trans hxn.2))
  have hdisjImg : Pairwise (Disjoint on fun n : ℕ ↦ (S : X → X)^[n] '' R n) := by
    intro m n hmn
    refine disjoint_left.mpr ?_
    rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩
    have hindEq : e ⟨x₁, hx₁.1⟩ = e ⟨x₂, hx₂.1⟩ := Subtype.ext <| by
      rw [coe_inducedSubEquiv_apply, coe_inducedSubEquiv_apply,
        inducedMap_of_firstReturnTime_eq_nat hx₁.2, inducedMap_of_firstReturnTime_eq_nat hx₂.2, hEq]
    have hx12 : x₁ = x₂ := congrArg Subtype.val (e.injective hindEq)
    exact hmn (Nat.cast_injective (hx₁.2.symm.trans (hx12 ▸ hx₂.2)))
  have hImg_union : (⋃ n : ℕ, (S : X → X)^[n] '' R n) = A' := by
    ext y
    simp only [mem_iUnion, mem_image, R, mem_ofPred_eq]
    constructor
    · rintro ⟨n, x, ⟨hxA', hret⟩, rfl⟩
      rw [← inducedMap_of_firstReturnTime_eq_nat hret]
      exact inducedMap_mem_biRecurrentCore_inter S A hxA'
    · intro hyA'
      let x₀ : ↥A' := e.symm ⟨y, hyA'⟩
      set n : ℕ := (firstReturnTime S A x₀.1).toNat
      have hn : firstReturnTime S A x₀.1 = (n : ℕ∞) :=
        (ENat.natCast_toNat (firstReturnTime_ne_top_of_mem_biRecurrentCore x₀.2)).symm
      refine ⟨n, x₀.1, ⟨x₀.2, hn⟩, ?_⟩
      rw [← inducedMap_of_firstReturnTime_eq_nat hn, ← coe_inducedSubEquiv_apply S hA x₀,
        e.apply_symm_apply]
  have hpre_eq : (Subtype.val : ↥A' → X) '' (e ⁻¹' E) =
      ⋃ n : ℕ, (R n ∩ (S : X → X)^[n] ⁻¹' B) := by
    ext x
    simp only [mem_image, mem_preimage, mem_iUnion, R, mem_inter_iff, mem_ofPred_eq, B]
    constructor
    · rintro ⟨x₀, hxE, rfl⟩
      set n : ℕ := (firstReturnTime S A x₀.1).toNat
      have hn : firstReturnTime S A x₀.1 = (n : ℕ∞) :=
        (ENat.natCast_toNat (firstReturnTime_ne_top_of_mem_biRecurrentCore x₀.2)).symm
      refine ⟨n, ⟨x₀.2, hn⟩, e x₀, hxE, ?_⟩
      rw [coe_inducedSubEquiv_apply, inducedMap_of_firstReturnTime_eq_nat hn]
    · rintro ⟨n, ⟨hxA', hn⟩, y₀, hyE, hyEq⟩
      refine ⟨⟨x, hxA'⟩, ?_, rfl⟩
      have he_eq : e ⟨x, hxA'⟩ = y₀ := Subtype.ext <| by
        rw [coe_inducedSubEquiv_apply, inducedMap_of_firstReturnTime_eq_nat hn, ← hyEq]
      rwa [he_eq]
  have hstep (n : ℕ) : μ (R n ∩ (S : X → X)^[n] ⁻¹' B) = μ (((S : X → X)^[n] '' R n) ∩ B) := by
    have hp : (S : X → X)^[n] ⁻¹' (((S : X → X)^[n] '' R n) ∩ B) =
        R n ∩ (S : X → X)^[n] ⁻¹' B := by
      rw [preimage_inter, preimage_image_eq (R n) (S.injective.iterate n)]
    rw [← (hS_mp.iterate n).measure_preimage_emb (hEmb n) (((S : X → X)^[n] '' R n) ∩ B), hp]
  calc
    μ ((Subtype.val : ↥A' → X) '' (e ⁻¹' E))
        = μ (⋃ n : ℕ, (R n ∩ (S : X → X)^[n] ⁻¹' B)) := by rw [hpre_eq]
    _ = ∑' n : ℕ, μ (R n ∩ (S : X → X)^[n] ⁻¹' B) :=
          measure_iUnion (fun _ _ hmn ↦ (hdisjR hmn).mono inter_subset_left inter_subset_left)
            fun n ↦ (hRm n).inter (S.measurable.iterate n hBm)
    _ = ∑' n : ℕ, μ (((S : X → X)^[n] '' R n) ∩ B) := by simp_rw [hstep]
    _ = μ (⋃ n : ℕ, (((S : X → X)^[n] '' R n) ∩ B)) :=
          (measure_iUnion (fun _ _ hmn ↦ (hdisjImg hmn).mono inter_subset_left inter_subset_left)
            fun n ↦ (hImg_meas n).inter hBm).symm
    _ = μ B := by rw [← iUnion_inter, hImg_union, inter_eq_right.mpr hB_sub]

/-- On any measure space where `S : X ≃ᵐ X` is measure-preserving and conservative, Kakutani's
induced transformation `inducedMap S A` preserves `μ.restrict A` for every measurable set `A`. -/
theorem measurePreserving_inducedMap_restrict_of_conservative {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (S : X ≃ᵐ X) (hS_mp : MeasurePreserving S μ μ) (hS_cons : Conservative S μ)
    {A : Set X} (hA : MeasurableSet A) :
    MeasurePreserving (inducedMap S A) (μ.restrict A) (μ.restrict A) := by
  let A' : Set X := A ∩ biRecurrentCore S A
  have hA' : MeasurableSet A' := hA.inter (measurableSet_biRecurrentCore S hA)
  have hval_mp : MeasurePreserving (Subtype.val : ↥A' → X) (μ.comap Subtype.val) (μ.restrict A') :=
    measurePreserving_subtype_coe hA'
  have hsemi : Semiconj (Subtype.val : ↥A' → X) (inducedSubEquiv S hA) (inducedMap S A) :=
    fun x ↦ coe_inducedSubEquiv_apply S hA x
  have hmp' : MeasurePreserving (inducedMap S A) (μ.restrict A') (μ.restrict A') :=
    hval_mp.of_semiconj (measurePreserving_inducedSubEquiv S hS_mp hA) hsemi
      (measurable_inducedMap S.measurable hA)
  rwa [restrict_biRecurrentCore_inter_eq hS_mp hS_cons hA] at hmp'

private lemma exists_iterate_inducedSubEquiv_eq_of_mem {X : Type*} [MeasurableSpace X]
    (S : X ≃ᵐ X) {A : Set X} (hA : MeasurableSet A) (m : ℕ) :
    ∀ (x : ↥(A ∩ biRecurrentCore S A)), (S : X → X)^[m] x.1 ∈ A →
      ∃ j : ℕ, (S : X → X)^[m] x.1 = ((inducedSubEquiv S hA)^[j] x).1 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro x hmA
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · exact ⟨0, rfl⟩
    · set r : ℕ := (firstReturnTime S A x.1).toNat
      have hr_eq : firstReturnTime S A x.1 = (r : ℕ∞) :=
        (ENat.natCast_toNat (firstReturnTime_ne_top_of_mem_biRecurrentCore x.2)).symm
      obtain ⟨hr1, _, hr_min⟩ := firstReturnTime_eq_nat_iff.mp hr_eq
      have hrm : r ≤ m := by
        by_contra hgt
        exact hr_min m hm_pos (Nat.lt_of_not_ge hgt) hmA
      have hm_sub : (S : X → X)^[m - r] (inducedSubEquiv S hA x).1 = (S : X → X)^[m] x.1 := by
        rw [coe_inducedSubEquiv_apply, inducedMap_of_firstReturnTime_eq_nat hr_eq,
          ← iterate_add_apply, Nat.sub_add_cancel hrm]
      obtain ⟨j, hj⟩ := ih (m - r) (by omega) (inducedSubEquiv S hA x) (hm_sub.symm ▸ hmA)
      exact ⟨j + 1, by rw [← hm_sub, hj, iterate_succ_apply]⟩

/-- For any ergodic automorphism `S : X ≃ᵐ X` on `(X, μ)` and any measurable set `A ⊆ X`,
`inducedSubEquiv S hA` is ergodic with respect to `μ.comap Subtype.val` (without any finiteness
assumption on `μ` or `μ A`). -/
theorem ergodic_inducedSubEquiv {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (S : X ≃ᵐ X) (hS_erg : Ergodic S μ) {A : Set X} (hA : MeasurableSet A) :
    Ergodic (inducedSubEquiv S hA) (μ.comap Subtype.val) := by
  let A' : Set X := A ∩ biRecurrentCore S A
  have hA' : MeasurableSet A' := hA.inter (measurableSet_biRecurrentCore S hA)
  let ν : Measure ↥A' := μ.comap Subtype.val
  let e := inducedSubEquiv S hA
  refine Ergodic.of_preimage_eq (measurePreserving_inducedSubEquiv S hS_erg.toMeasurePreserving hA)
    fun E hEm hE_inv ↦ ?_
  rw [eventuallyEmptyOrUniv_iff']
  let B₁ : Set X := (Subtype.val : ↥A' → X) '' E
  let B₂ : Set X := (Subtype.val : ↥A' → X) '' Eᶜ
  have hB₂m : MeasurableSet B₂ :=
    (MeasurableEmbedding.subtype_coe hA').measurableSet_image.mpr hEm.compl
  by_cases hμB₂ : μ B₂ = 0
  · right
    rw [ae_eq_univ]
    change ν Eᶜ = 0
    rwa [comap_subtype_coe_apply hA']
  · left
    rw [ae_eq_empty]
    change ν E = 0
    rw [comap_subtype_coe_apply hA']
    have hUc0 : μ (⋃ n : ℤ, ⇑(S.toEquiv ^ n) ⁻¹' B₂)ᶜ = 0 :=
      measure_compl_iUnion_zpow_eq_zero hS_erg hB₂m hμB₂
    have hinv_iter (j : ℕ) : (e : ↥A' → ↥A')^[j] ⁻¹' E = E := by
      induction j with
      | zero => rfl
      | succ j ih => rw [iterate_succ, preimage_comp, ih, hE_inv]
    refine measure_mono_null (t := (⋃ n : ℤ, ⇑(S.toEquiv ^ n) ⁻¹' B₂)ᶜ) (fun x hxB₁ ↦ ?_) hUc0
    rw [mem_compl_iff]
    intro hxU
    rcases hxB₁ with ⟨x₀, hx₀E, rfl⟩
    rcases mem_iUnion.mp hxU with ⟨n, hnB₂⟩
    change (S.toEquiv ^ n) x₀.1 ∈ B₂ at hnB₂
    rcases hnB₂ with ⟨y₀, hy₀Ec, hy₀Eq⟩
    rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
    · rw [zpow_natCast_apply S m] at hy₀Eq
      have hmA : (S : X → X)^[m] x₀.1 ∈ A := hy₀Eq ▸ y₀.2.1
      obtain ⟨j, hj⟩ := exists_iterate_inducedSubEquiv_eq_of_mem S hA m x₀ hmA
      have hy_eq : (e : ↥A' → ↥A')^[j] x₀ = y₀ := Subtype.ext (hj.symm.trans hy₀Eq.symm)
      have hxjE : (e : ↥A' → ↥A')^[j] x₀ ∈ E := by
        change x₀ ∈ (e : ↥A' → ↥A')^[j] ⁻¹' E
        rwa [hinv_iter j]
      exact hy₀Ec (hy_eq ▸ hxjE)
    · rw [zpow_neg_natCast_apply S m] at hy₀Eq
      have hfwd : (S : X → X)^[m] y₀.1 = x₀.1 := by
        rw [hy₀Eq, iterate_symm_iterate_apply S m x₀.1]
      obtain ⟨j, hj⟩ := exists_iterate_inducedSubEquiv_eq_of_mem S hA m y₀ (hfwd ▸ x₀.2.1)
      have hx_eq : (e : ↥A' → ↥A')^[j] y₀ = x₀ := Subtype.ext (hj.symm.trans hfwd)
      have hy₀E : y₀ ∈ E := by
        rw [← hinv_iter j, mem_preimage, hx_eq]
        exact hx₀E
      exact hy₀Ec hy₀E

/-- Kakutani's ergodicity theorem on arbitrary conservative measure spaces: if `S : X ≃ᵐ X` is
ergodic and conservative with respect to `μ`, then `inducedMap S A` is ergodic with respect to
`μ.restrict A` for every measurable set `A`. -/
theorem ergodic_inducedMap_restrict_of_conservative {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (S : X ≃ᵐ X) (hS_erg : Ergodic S μ) (hS_cons : Conservative S μ) {A : Set X}
    (hA : MeasurableSet A) : Ergodic (inducedMap S A) (μ.restrict A) := by
  let A' : Set X := A ∩ biRecurrentCore S A
  have hA' : MeasurableSet A' := hA.inter (measurableSet_biRecurrentCore S hA)
  have hval_mp : MeasurePreserving (Subtype.val : ↥A' → X) (μ.comap Subtype.val) (μ.restrict A') :=
    measurePreserving_subtype_coe hA'
  have hsemi : Semiconj (Subtype.val : ↥A' → X) (inducedSubEquiv S hA) (inducedMap S A) :=
    fun x ↦ coe_inducedSubEquiv_apply S hA x
  have herg' : Ergodic (inducedMap S A) (μ.restrict A') :=
    hval_mp.ergodic_of_ergodic_semiconj (ergodic_inducedSubEquiv S hS_erg hA)
      (measurable_inducedMap S.measurable hA) hsemi
  rwa [restrict_biRecurrentCore_inter_eq hS_erg.toMeasurePreserving hS_cons hA] at herg'

private lemma mem_kakutani_tower_of_biRecurrentCore {X : Type*} [MeasurableSpace X]
    (S : X ≃ᵐ X) {A : Set X} (hA : MeasurableSet A) {z : X}
    (hzC : z ∈ biRecurrentCore S A)
    (hzW : z ∈ ⋃ n : ℤ, ⇑(S.toEquiv ^ n) ⁻¹' A) :
    ∃ p : Σ k : ℕ, Fin k,
      z ∈ (S : X → X)^[p.2.1] ''
        {x ∈ A ∩ biRecurrentCore S A | firstReturnTime S A x = (p.1 : ℕ∞)} := by
  classical
  have hex_past : ∃ m : ℕ, (S.symm : X → X)^[m] z ∈ A := by
    rcases mem_iUnion.mp hzW with ⟨n, hnA⟩
    change (S.toEquiv ^ n) z ∈ A at hnA
    rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
    · rw [zpow_natCast_apply S m] at hnA
      let w : ↥(A ∩ biRecurrentCore S A) :=
        ⟨(S : X → X)^[m] z, hnA, (iterate_mem_biRecurrentCore_iff S A m z).mpr hzC⟩
      have hback : ∀ j : ℕ, ∃ M : ℕ, j ≤ M ∧
          (((inducedSubEquiv S hA).symm)^[j] w).1 = (S.symm : X → X)^[M] w.1 := by
        intro j
        induction j with
        | zero => exact ⟨0, le_rfl, rfl⟩
        | succ j ih =>
          obtain ⟨M, hjM, hEq⟩ := ih
          let u := ((inducedSubEquiv S hA).symm)^[j] w
          set r : ℕ := (firstReturnTime S.symm A u.1).toNat
          have hu' : u.1 ∈ A ∩ biRecurrentCore S.symm A := by
            rw [biRecurrentCore_symm S A]
            exact u.2
          have hr_eq : firstReturnTime S.symm A u.1 = (r : ℕ∞) :=
            (ENat.natCast_toNat (firstReturnTime_ne_top_of_mem_biRecurrentCore hu')).symm
          have hr1 : 1 ≤ r := (firstReturnTime_eq_nat_iff.mp hr_eq).1
          refine ⟨r + M, by omega, ?_⟩
          rw [iterate_succ_apply', coe_inducedSubEquiv_symm_apply,
            inducedMap_of_firstReturnTime_eq_nat hr_eq, hEq, ← iterate_add_apply]
      obtain ⟨M, hmM, hEq⟩ := hback m
      refine ⟨M - m, ?_⟩
      have hsplit : (S.symm : X → X)^[M] ((S : X → X)^[m] z) = (S.symm : X → X)^[M - m] z := by
        conv_lhs => rw [(Nat.sub_add_cancel hmM).symm]
        rw [iterate_add_apply, symm_iterate_iterate_apply S m z]
      rw [← hsplit, ← hEq]
      exact (((inducedSubEquiv S hA).symm)^[m] w).2.1
    · rw [zpow_neg_natCast_apply S m] at hnA
      exact ⟨m, hnA⟩
  set i : ℕ := Nat.find hex_past
  have hiA : (S.symm : X → X)^[i] z ∈ A := Nat.find_spec hex_past
  let x : X := (S.symm : X → X)^[i] z
  have hxA' : x ∈ A ∩ biRecurrentCore S A :=
    ⟨hiA, (symm_iterate_mem_biRecurrentCore_iff S A i z).mpr hzC⟩
  set k : ℕ := (firstReturnTime S A x).toNat
  have hk_eq : firstReturnTime S A x = (k : ℕ∞) :=
    (ENat.natCast_toNat (firstReturnTime_ne_top_of_mem_biRecurrentCore hxA')).symm
  obtain ⟨hk1, hkA, _⟩ := firstReturnTime_eq_nat_iff.mp hk_eq
  have hik : i < k := by
    by_contra hnot
    have hki : k ≤ i := Nat.le_of_not_lt hnot
    have hsub_mem : (S.symm : X → X)^[i - k] z ∈ A := by
      have hz_eq : z = (S : X → X)^[i - k] ((S : X → X)^[k] x) := by
        rw [← iterate_add_apply, Nat.sub_add_cancel hki]
        exact (iterate_symm_iterate_apply S i z).symm
      rw [hz_eq, symm_iterate_iterate_apply S (i - k)]
      exact hkA
    exact Nat.find_min hex_past (by omega : i - k < i) hsub_mem
  exact ⟨⟨k, ⟨i, hik⟩⟩, x, ⟨hxA', hk_eq⟩, iterate_symm_iterate_apply S i z⟩

/-- **Kakutani Tower Integral Identity (Restricted-Measure Form).** Let `S : X ≃ᵐ X` be an ergodic
and conservative automorphism of `(X, μ)`, `A ⊆ X` a measurable set with `μ A ≠ 0`, and `f : X → ℤ`
an integer cocycle with `(f · : ℝ)` integrable on `(X, μ)`. Then `(inducedCocycle S A f · : ℝ)` is
integrable on `A` and its set integral over `A` equals `∫ x, (f x : ℝ) ∂μ`. -/
theorem integrableOn_and_setIntegral_inducedCocycle {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (S : X ≃ᵐ X) (hS_erg : Ergodic S μ) (hS_cons : Conservative S μ)
    {A : Set X} (hA : MeasurableSet A) (hA_pos : μ A ≠ 0) {f : X → ℤ}
    (hf_int : Integrable (fun x ↦ (f x : ℝ)) μ) :
    IntegrableOn (fun x ↦ (inducedCocycle S A f x : ℝ)) A μ ∧
      ∫ x in A, (inducedCocycle S A f x : ℝ) ∂μ = ∫ x, (f x : ℝ) ∂μ := by
  let g : X → ℝ := fun x ↦ (f x : ℝ)
  let gInd : X → ℝ := fun x ↦ (inducedCocycle S A f x : ℝ)
  let A' : Set X := A ∩ biRecurrentCore S A
  have hA' : MeasurableSet A' := hA.inter (measurableSet_biRecurrentCore S hA)
  let R : ℕ → Set X := fun k ↦ {x ∈ A' | firstReturnTime S A x = (k : ℕ∞)}
  have hRm (k : ℕ) : MeasurableSet (R k) :=
    hA'.inter (measurable_firstReturnTime S.measurable hA (measurableSet_singleton (k : ℕ∞)))
  have hdisjR : Pairwise (Disjoint on R) := fun _ _ hmn ↦
    disjoint_left.mpr fun _ hxm hxn ↦ hmn (Nat.cast_injective (hxm.2.symm.trans hxn.2))
  have hR_union : (⋃ k : ℕ, R k) = A' := by
    ext x
    simp only [mem_iUnion, R, mem_ofPred_eq]
    exact ⟨fun ⟨_, hxA', _⟩ ↦ hxA', fun hxA' ↦ ⟨(firstReturnTime S A x).toNat, hxA',
      (ENat.natCast_toNat (firstReturnTime_ne_top_of_mem_biRecurrentCore hxA')).symm⟩⟩
  let Cell : (Σ k : ℕ, Fin k) → Set X := fun p ↦ (S : X → X)^[p.2.1] '' R p.1
  have hEmb (i : ℕ) : MeasurableEmbedding (S : X → X)^[i] := measurableEmbedding_iterate_equiv S i
  have hCellm (p : Σ k : ℕ, Fin k) : MeasurableSet (Cell p) :=
    (hEmb p.2.1).measurableSet_image.mpr (hRm p.1)
  have hCell_disj : Pairwise (Disjoint on Cell) := by
    intro p₁ p₂ hp_ne
    rcases eq_or_ne p₁.2.1 p₂.2.1 with hi_eq | hi_ne
    · refine disjoint_left.mpr ?_
      rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩
      rw [hi_eq] at hEq
      have hx12 : x₁ = x₂ := (S.injective.iterate p₂.2.1) hEq.symm
      have hk12 : p₁.1 = p₂.1 := Nat.cast_injective (hx₁.2.symm.trans (hx12 ▸ hx₂.2))
      apply hp_ne
      rcases p₁ with ⟨k₁, i₁⟩
      rcases p₂ with ⟨k₂, i₂⟩
      subst hk12
      exact congrArg (Sigma.mk k₁) (Fin.ext hi_eq)
    · suffices ∀ {q₁ q₂ : Σ k : ℕ, Fin k}, q₁.2.1 < q₂.2.1 → Disjoint (Cell q₁) (Cell q₂) by
        exact (lt_or_gt_of_ne hi_ne).elim this fun hgt ↦ (this hgt).symm
      intro q₁ q₂ hlt
      refine disjoint_left.mpr ?_
      rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩
      have hsub : q₂.2.1 = q₁.2.1 + (q₂.2.1 - q₁.2.1) := (Nat.add_sub_of_le hlt.le).symm
      rw [hsub, iterate_add_apply] at hEq
      have hx12 : x₁ = (S : X → X)^[q₂.2.1 - q₁.2.1] x₂ := (S.injective.iterate q₁.2.1) hEq.symm
      exact (firstReturnTime_eq_nat_iff.mp hx₂.2).2.2 (q₂.2.1 - q₁.2.1)
        (by omega) (by omega) (hx12 ▸ hx₁.1.1)
  let U : Set X := ⋃ p : Σ k : ℕ, Fin k, Cell p
  have hUc0 : μ Uᶜ = 0 := by
    have hsub : Uᶜ ⊆ (biRecurrentCore S A)ᶜ ∪ (⋃ n : ℤ, ⇑(S.toEquiv ^ n) ⁻¹' A)ᶜ := by
      intro z hzU
      by_contra hnot
      simp only [mem_union, mem_compl_iff, not_or, not_not] at hnot
      obtain ⟨p, hp⟩ := mem_kakutani_tower_of_biRecurrentCore S hA hnot.1 hnot.2
      exact hzU (mem_iUnion.mpr ⟨p, hp⟩)
    exact measure_mono_null hsub
      (measure_union_null
        (measure_compl_biRecurrentCore_eq_zero hS_erg.toMeasurePreserving hS_cons hA)
        (measure_compl_iUnion_zpow_eq_zero hS_erg hA hA_pos))
  have hcell_mp (k : ℕ) (i : Fin k) :
      MeasurePreserving (S : X → X)^[i.1] (μ.restrict (R k)) (μ.restrict (Cell ⟨k, i⟩)) :=
    (hS_erg.toMeasurePreserving.iterate i.1).restrict_image_emb (hEmb i.1) (R k)
  have hRk_comp_int (k : ℕ) (i : Fin k) :
      IntegrableOn (fun x ↦ g ((S : X → X)^[i.1] x)) (R k) μ := by
    change Integrable (g ∘ (S : X → X)^[i.1]) (μ.restrict (R k))
    exact ((hcell_mp k i).integrable_comp_emb (hEmb i.1)).mpr hf_int.integrableOn
  have hRk_comp_eq (k : ℕ) (i : Fin k) :
      ∫ x in R k, g ((S : X → X)^[i.1] x) ∂μ = ∫ z in Cell ⟨k, i⟩, g z ∂μ :=
    (hcell_mp k i).integral_comp (hEmb i.1) g
  have hRk_comp_norm_eq (k : ℕ) (i : Fin k) :
      ∫ x in R k, ‖g ((S : X → X)^[i.1] x)‖ ∂μ = ∫ z in Cell ⟨k, i⟩, ‖g z‖ ∂μ :=
    (hcell_mp k i).integral_comp (hEmb i.1) (fun z ↦ ‖g z‖)
  have hgInd_eq_on_Rk (k : ℕ) :
      EqOn gInd (fun x ↦ ∑ i : Fin k, g ((S : X → X)^[i.1] x)) (R k) := by
    intro x hx
    dsimp only [gInd, g]
    rw [inducedCocycle_of_firstReturnTime_eq_nat hx.2]
    simp only [birkhoffSum, Int.cast_sum,
      Fin.sum_univ_eq_sum_range (fun j ↦ (f ((S : X → X)^[j] x) : ℝ)) k]
  have hRk_int (k : ℕ) : IntegrableOn gInd (R k) μ := by
    have hsum_int : IntegrableOn (fun x ↦ ∑ i : Fin k, g ((S : X → X)^[i.1] x)) (R k) μ :=
      integrable_finsetSum Finset.univ fun i _ ↦ hRk_comp_int k i
    exact hsum_int.congr_fun (hgInd_eq_on_Rk k).symm (hRm k)
  have hRk_integral_eq (k : ℕ) :
      ∫ x in R k, gInd x ∂μ = ∑ i : Fin k, ∫ z in Cell ⟨k, i⟩, g z ∂μ := by
    rw [setIntegral_congr_fun (hRm k) (hgInd_eq_on_Rk k),
      integral_finsetSum Finset.univ fun i _ ↦ hRk_comp_int k i]
    exact Finset.sum_congr rfl fun i _ ↦ hRk_comp_eq k i
  have hRk_norm_le (k : ℕ) :
      ∫ x in R k, ‖gInd x‖ ∂μ ≤ ∑ i : Fin k, ∫ z in Cell ⟨k, i⟩, ‖g z‖ ∂μ := by
    have hsum_norm_int : IntegrableOn (fun x ↦ ∑ i : Fin k, ‖g ((S : X → X)^[i.1] x)‖) (R k) μ :=
      integrable_finsetSum Finset.univ fun i _ ↦ (hRk_comp_int k i).norm
    calc
      ∫ x in R k, ‖gInd x‖ ∂μ
          ≤ ∫ x in R k, (∑ i : Fin k, ‖g ((S : X → X)^[i.1] x)‖) ∂μ := by
            refine setIntegral_mono_on (hRk_int k).norm hsum_norm_int (hRm k) fun x hx ↦ ?_
            rw [hgInd_eq_on_Rk k hx]
            exact norm_sum_le Finset.univ _
      _ = ∑ i : Fin k, ∫ x in R k, ‖g ((S : X → X)^[i.1] x)‖ ∂μ :=
            integral_finsetSum Finset.univ fun i _ ↦ (hRk_comp_int k i).norm
      _ = ∑ i : Fin k, ∫ z in Cell ⟨k, i⟩, ‖g z‖ ∂μ :=
            Finset.sum_congr rfl fun i _ ↦ hRk_comp_norm_eq k i
  have hHasSum_norm :
      HasSum (fun k : ℕ ↦ ∑ i : Fin k, ∫ z in Cell ⟨k, i⟩, ‖g z‖ ∂μ)
        (∫ z in U, ‖g z‖ ∂μ) :=
    (hasSum_integral_iUnion hCellm hCell_disj hf_int.norm.integrableOn).sigma
      fun k ↦ hasSum_fintype _
  have hSummable_Rk_norm : Summable (fun k : ℕ ↦ ∫ x in R k, ‖gInd x‖ ∂μ) :=
    Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _) hRk_norm_le
      hHasSum_norm.summable
  have hgInd_int_union : IntegrableOn gInd (⋃ k : ℕ, R k) μ :=
    integrableOn_iUnion_of_summable_integral_norm hRk_int hSummable_Rk_norm
  have hHasSum_A' : HasSum (fun k : ℕ ↦ ∫ x in R k, gInd x ∂μ) (∫ x in A', gInd x ∂μ) := by
    rw [← hR_union]
    exact hasSum_integral_iUnion hRm hdisjR hgInd_int_union
  have hHasSum_U : HasSum (fun k : ℕ ↦ ∫ x in R k, gInd x ∂μ) (∫ z in U, g z ∂μ) := by
    simp_rw [hRk_integral_eq]
    exact (hasSum_integral_iUnion hCellm hCell_disj hf_int.integrableOn).sigma
      fun k ↦ hasSum_fintype _
  have hInt_A'_eq_U : ∫ x in A', gInd x ∂μ = ∫ z in U, g z ∂μ :=
    hHasSum_A'.unique hHasSum_U
  have hrest_A' : μ.restrict A' = μ.restrict A :=
    restrict_biRecurrentCore_inter_eq hS_erg.toMeasurePreserving hS_cons hA
  have hrest_U : μ.restrict U = μ :=
    Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hUc0)
  have hgInd_int_A' : IntegrableOn gInd A' μ := hR_union ▸ hgInd_int_union
  refine ⟨by simpa only [IntegrableOn, hrest_A'] using hgInd_int_A', ?_⟩
  calc
    ∫ x in A, gInd x ∂μ = ∫ x in A', gInd x ∂μ := by rw [hrest_A']
    _ = ∫ z in U, g z ∂μ := hInt_A'_eq_U
    _ = ∫ z, g z ∂μ := by rw [hrest_U]

/-- **Kakutani Tower Integral Identity (Subtype-Pullback Form).** Under the hypotheses of
`integrableOn_and_setIntegral_inducedCocycle`, the induced cocycle
restricted to
`↥(A ∩ biRecurrentCore S A)` is integrable with respect to `μ.comap Subtype.val` and has integral
equal to `∫ x, (f x : ℝ) ∂μ`. -/
theorem integrable_and_integral_inducedCocycle {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (S : X ≃ᵐ X) (hS_erg : Ergodic S μ) (hS_cons : Conservative S μ)
    {A : Set X} (hA : MeasurableSet A) (hA_pos : μ A ≠ 0) {f : X → ℤ}
    (hf_int : Integrable (fun x ↦ (f x : ℝ)) μ) :
    Integrable (fun x : ↥(A ∩ biRecurrentCore S A) ↦ (inducedCocycle S A f x.1 : ℝ))
        (μ.comap Subtype.val) ∧
      ∫ x : ↥(A ∩ biRecurrentCore S A), (inducedCocycle S A f x.1 : ℝ) ∂(μ.comap Subtype.val) =
        ∫ x, (f x : ℝ) ∂μ := by
  let A' : Set X := A ∩ biRecurrentCore S A
  have hA' : MeasurableSet A' := hA.inter (measurableSet_biRecurrentCore S hA)
  obtain ⟨hintA, hmeanA⟩ :=
    integrableOn_and_setIntegral_inducedCocycle S hS_erg hS_cons hA hA_pos hf_int
  have hrest_A' : μ.restrict A' = μ.restrict A :=
    restrict_biRecurrentCore_inter_eq hS_erg.toMeasurePreserving hS_cons hA
  have hEmb := MeasurableEmbedding.subtype_coe hA'
  have hint_sub :
      Integrable (fun x : ↥A' ↦ (inducedCocycle S A f x.1 : ℝ)) (μ.comap Subtype.val) := by
    change Integrable ((fun x : X ↦ (inducedCocycle S A f x : ℝ)) ∘ Subtype.val)
      (μ.comap Subtype.val)
    rw [← hEmb.integrable_map_iff, map_comap_subtype_coe hA', hrest_A']
    exact hintA
  have hmean_sub :
      ∫ x : ↥A', (inducedCocycle S A f x.1 : ℝ) ∂(μ.comap Subtype.val) = ∫ x, (f x : ℝ) ∂μ := by
    rw [integral_subtype_comap hA' (fun x : X ↦ (inducedCocycle S A f x : ℝ)), hrest_A', hmeanA]
  exact ⟨hint_sub, hmean_sub⟩

/-! ### 4. Automatic Conservativity of Ergodic Automorphisms on Atomless Spaces -/

/-- Every ergodic automorphism `S : X ≃ᵐ X` on an atomless measure space `(X, μ)` (`[IsAtomless μ]`)
is conservative with respect to `μ`. -/
theorem conservative_of_ergodic_of_isAtomless {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsAtomless μ] (S : X ≃ᵐ X) (hS : Ergodic S μ) : Conservative S μ := by
  rw [hS.toMeasurePreserving.quasiMeasurePreserving.conservative_iff_forall_isWanderingSet_null]
  intro W hWm hWw
  by_contra hμW
  obtain ⟨B, hBm, hBW, hBpos, hBlt⟩ := IsAtomless.exists_lt_lt hWm (pos_iff_ne_zero.mpr hμW)
  have hWB_pos : 0 < μ (W \ B) := by
    rw [measure_sdiff hBW hBm.nullMeasurableSet (hBlt.trans_le le_top).ne]
    exact tsub_pos_of_lt hBlt
  have hEc0 : μ (⋃ n : ℤ, ⇑(S.toEquiv ^ n) ⁻¹' B)ᶜ = 0 :=
    measure_compl_iUnion_zpow_eq_zero hS hBm hBpos.ne'
  have hsub : W \ B ⊆ (⋃ n : ℤ, ⇑(S.toEquiv ^ n) ⁻¹' B)ᶜ := by
    intro x ⟨hxW, hxB⟩ hxE
    rcases mem_iUnion.mp hxE with ⟨n, hnB⟩
    change (S.toEquiv ^ n) x ∈ B at hnB
    rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
    · rw [zpow_natCast_apply S k] at hnB
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · exact hxB hnB
      · exact (isWanderingSet_iff_forall_iterate_notMem.mp hWw) x hxW k hk_pos (hBW hnB)
    · rw [zpow_neg_natCast_apply S k] at hnB
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · exact hxB hnB
      · exact (isWanderingSet_iff_forall_iterate_notMem.mp
          ((isWanderingSet_symm_iff S.toEquiv).mpr hWw)) x hxW k hk_pos (hBW hnB)
  exact hWB_pos.ne' (measure_mono_null hsub hEc0)

/-- On a standard Borel space equipped with a `σ`-finite measure that vanishes on singletons
(`[NullSingletonClass μ]`), every ergodic automorphism `S : X ≃ᵐ X` is conservative. -/
theorem conservative_of_ergodic_of_standardBorel_noAtoms {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {μ : Measure X} [SigmaFinite μ] [NullSingletonClass μ]
    (S : X ≃ᵐ X) (hS : Ergodic S μ) : Conservative S μ := by
  have : IsAtomless μ := isAtomless_iff_nullSingletonClass.mpr inferInstance
  exact conservative_of_ergodic_of_isAtomless S hS

/-! ### 5. Infinite Krygin–Atkinson Theorem -/

private lemma exists_iterate_eq_cylindricalCascade_inducedSubEquiv {X : Type*} [MeasurableSpace X]
    (S : X ≃ᵐ X) {A : Set X} (hA : MeasurableSet A) (f : X → ℤ) (m : ℕ)
    (x : ↥(A ∩ biRecurrentCore S A)) (z : ℤ) :
    ∃ N : ℕ, m ≤ N ∧
      (((cylindricalCascade (inducedSubEquiv S hA) (fun u ↦ inducedCocycle S A f u.1))^[m]
          (x, z)).1.1,
        ((cylindricalCascade (inducedSubEquiv S hA) (fun u ↦ inducedCocycle S A f u.1))^[m]
          (x, z)).2) =
        (cylindricalCascade S f)^[N] (x.1, z) := by
  let S' := inducedSubEquiv S hA
  let f' : ↥(A ∩ biRecurrentCore S A) → ℤ := fun u ↦ inducedCocycle S A f u.1
  induction m with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ m ih =>
    obtain ⟨N, hmN, hEq⟩ := ih
    rw [cylindricalCascade_iterate, cylindricalCascade_iterate] at hEq
    have hfst : ((S' : _ → _)^[m] x).1 = (S : X → X)^[N] x.1 := congrArg Prod.fst hEq
    have hsnd : birkhoffSum S' f' m x = birkhoffSum S f N x.1 :=
      add_left_cancel (congrArg Prod.snd hEq)
    let y := (S' : _ → _)^[m] x
    set r : ℕ := (firstReturnTime S A y.1).toNat
    have hr_eq : firstReturnTime S A y.1 = (r : ℕ∞) :=
      (ENat.natCast_toNat (firstReturnTime_ne_top_of_mem_biRecurrentCore y.2)).symm
    have hr1 : 1 ≤ r := (firstReturnTime_eq_nat_iff.mp hr_eq).1
    refine ⟨N + r, by omega, ?_⟩
    rw [cylindricalCascade_iterate, cylindricalCascade_iterate]
    refine Prod.ext ?_ ?_
    · dsimp only
      rw [iterate_succ_apply', coe_inducedSubEquiv_apply,
        inducedMap_of_firstReturnTime_eq_nat hr_eq, hfst, Nat.add_comm N r, iterate_add_apply]
    · dsimp only
      rw [birkhoffSum_succ, Pi.add_apply, comp_apply, hsnd]
      change z + (birkhoffSum S f N x.1 + inducedCocycle S A f y.1) =
        z + birkhoffSum S f (N + r) x.1
      rw [inducedCocycle_of_firstReturnTime_eq_nat hr_eq, hfst,
        birkhoffSum_add_right_apply S f N r x.1]

/-- **Infinite Krygin–Atkinson Theorem (Conservative `σ`-Finite Form).** Let `(X, μ)` be a
`σ`-finite measure space, `S : X ≃ᵐ X` an ergodic and conservative automorphism of `(X, μ)`, and
`f : X → ℤ` a measurable cocycle with `(f · : ℝ)` integrable and `∫ x, (f x : ℝ) ∂μ = 0`. Then the
cylindrical cascade `cylindricalCascade S f` is conservative with respect to
`μ.prod Measure.count`. -/
theorem conservative_cylindricalCascade_of_sigmaFinite_conservative {X : Type*}
    [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ] (S : X ≃ᵐ X) (hS_erg : Ergodic S μ)
    (hS_cons : Conservative S μ) {f : X → ℤ} (hf : Measurable f)
    (hf_int : Integrable (fun x ↦ (f x : ℝ)) μ) (hf_mean : ∫ x, (f x : ℝ) ∂μ = 0) :
    Conservative (cylindricalCascade S f) (μ.prod Measure.count) := by
  let ν : Measure (X × ℤ) := μ.prod Measure.count
  have hC_mp : MeasurePreserving (cylindricalCascade S f) ν ν :=
    measurePreserving_cylindricalCascade hS_erg.toMeasurePreserving hf
  refine ⟨hC_mp.quasiMeasurePreserving, fun F hFm hνF ↦ ?_⟩
  have hex_span : ∃ j : ℕ, ν (F ∩ (spanningSets μ j ×ˢ univ)) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hcov : F ⊆ ⋃ j : ℕ, F ∩ (spanningSets μ j ×ˢ univ) := fun ⟨x, z⟩ hp ↦ by
      rcases mem_iUnion.mp ((iUnion_spanningSets μ).symm ▸ mem_univ x) with ⟨j, hxj⟩
      exact mem_iUnion.mpr ⟨j, hp, hxj, trivial⟩
    exact hνF (measure_mono_null hcov (measure_iUnion_null hall))
  obtain ⟨j, hj_ne⟩ := hex_span
  let A : Set X := spanningSets μ j
  have hA : MeasurableSet A := measurableSet_spanningSets μ j
  have hA_fin : μ A ≠ ⊤ := (measure_spanningSets_lt_top μ j).ne
  have hA_pos : μ A ≠ 0 := fun hμA0 ↦ hj_ne <| by
    refine measure_mono_null inter_subset_right ?_
    rw [Measure.prod_prod, hμA0, zero_mul]
  let A' : Set X := A ∩ biRecurrentCore S A
  have hA' : MeasurableSet A' := hA.inter (measurableSet_biRecurrentCore S hA)
  let μ' : Measure ↥A' := μ.comap Subtype.val
  have : IsFiniteMeasure μ' := isFiniteMeasure_comap_biRecurrentCore S hA hA_fin
  let S' := inducedSubEquiv S hA
  let f' : ↥A' → ℤ := fun x ↦ inducedCocycle S A f x.1
  have hf'_meas : Measurable f' :=
    (measurable_inducedCocycle S.measurable hA hf).comp measurable_subtype_coe
  obtain ⟨hf'_int, hf'_int_eq⟩ :=
    integrable_and_integral_inducedCocycle S hS_erg hS_cons hA hA_pos hf_int
  have hC'_cons : Conservative (cylindricalCascade S' f') (μ'.prod Measure.count) :=
    conservative_cylindricalCascade_of_ergodic_finite S' (ergodic_inducedSubEquiv S hS_erg hA)
      hf'_meas hf'_int (hf'_int_eq.trans hf_mean)
  let F' : Set (↥A' × ℤ) := Prod.map (Subtype.val : ↥A' → X) (id : ℤ → ℤ) ⁻¹' F
  have hF'm : MeasurableSet F' := (measurable_subtype_coe.prodMap measurable_id) hFm
  have hF'_ne : (μ'.prod Measure.count) F' ≠ 0 := by
    rw [Measure.prod_apply hF'm]
    have hslice (x : ↥A') : Prod.mk x ⁻¹' F' = Prod.mk x.1 ⁻¹' F := rfl
    simp_rw [hslice]
    rw [lintegral_subtype_comap hA' (fun x : X ↦ Measure.count (Prod.mk x ⁻¹' F)),
      restrict_biRecurrentCore_inter_eq hS_erg.toMeasurePreserving hS_cons hA,
      ← lintegral_indicator hA]
    have hprod_eq : ν (F ∩ (A ×ˢ univ)) =
        ∫⁻ x, A.indicator (fun y ↦ Measure.count (Prod.mk y ⁻¹' F)) x ∂μ := by
      rw [Measure.prod_apply (hFm.inter (hA.prod MeasurableSet.univ))]
      refine lintegral_congr fun x ↦ ?_
      by_cases hxA : x ∈ A
      · have hp : Prod.mk x ⁻¹' (F ∩ (A ×ˢ univ)) = Prod.mk x ⁻¹' F := by
          ext z; simp [hxA]
        rw [hp, indicator_of_mem hxA]
      · have hp : Prod.mk x ⁻¹' (F ∩ (A ×ˢ univ)) = ∅ := by
          ext z; simp [hxA]
        rw [hp, measure_empty, indicator_of_notMem hxA]
    exact hprod_eq ▸ hj_ne
  obtain ⟨⟨x, z⟩, hxF', m, hm0, hiter_mem⟩ := hC'_cons.exists_mem_iterate_mem' hF'm hF'_ne
  obtain ⟨N, hmN, hEq⟩ := exists_iterate_eq_cylindricalCascade_inducedSubEquiv S hA f m x z
  have hN0 : N ≠ 0 := by omega
  refine ⟨(x.1, z), hxF', N, hN0, ?_⟩
  rw [← hEq]
  exact hiter_mem

/-- **Infinite Krygin–Atkinson Theorem (Atomless `σ`-Finite Form).** On any `σ`-finite atomless
measure space `(X, μ)`, if `S : X ≃ᵐ X` is ergodic and `f : X → ℤ` is a measurable cocycle with
`(f · : ℝ)` integrable and `∫ x, (f x : ℝ) ∂μ = 0`, then `cylindricalCascade S f` is conservative
with respect to `μ.prod Measure.count`. -/
theorem conservative_cylindricalCascade_of_isAtomless {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SigmaFinite μ] [IsAtomless μ] (S : X ≃ᵐ X) (hS_erg : Ergodic S μ)
    {f : X → ℤ} (hf : Measurable f) (hf_int : Integrable (fun x ↦ (f x : ℝ)) μ)
    (hf_mean : ∫ x, (f x : ℝ) ∂μ = 0) :
    Conservative (cylindricalCascade S f) (μ.prod Measure.count) :=
  conservative_cylindricalCascade_of_sigmaFinite_conservative S hS_erg
    (conservative_of_ergodic_of_isAtomless S hS_erg) hf hf_int hf_mean

/-- **Infinite Krygin–Atkinson Theorem (Standard Borel Atomless Form).** On a standard Borel space
`X` equipped with a `σ`-finite measure `μ` vanishing on singletons (`[NullSingletonClass μ]`), for
any ergodic automorphism `S : X ≃ᵐ X` and measurable cocycle `f : X → ℤ` with `(f · : ℝ)`
integrable and `∫ x, (f x : ℝ) ∂μ = 0`, `cylindricalCascade S f` is conservative with respect to
`μ.prod Measure.count`. -/
theorem conservative_cylindricalCascade_of_standardBorel_noAtoms {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {μ : Measure X} [SigmaFinite μ] [NullSingletonClass μ]
    (S : X ≃ᵐ X) (hS_erg : Ergodic S μ) {f : X → ℤ} (hf : Measurable f)
    (hf_int : Integrable (fun x ↦ (f x : ℝ)) μ) (hf_mean : ∫ x, (f x : ℝ) ∂μ = 0) :
    Conservative (cylindricalCascade S f) (μ.prod Measure.count) :=
  conservative_cylindricalCascade_of_sigmaFinite_conservative S hS_erg
    (conservative_of_ergodic_of_standardBorel_noAtoms S hS_erg) hf hf_int hf_mean

/-- Zero-sum Birkhoff recurrence on conservative `σ`-finite spaces: under the hypotheses of
`conservative_cylindricalCascade_of_sigmaFinite_conservative`, for any
measurable set
`B ⊆ X` and `μ`-almost every `x ∈ B`, the orbit returns to `B` with `birkhoffSum S f n x = 0` at
infinitely many positive times `n ≥ 1`. -/
theorem ae_infinite_birkhoffSum_eq_zero_of_sigmaFinite_conservative {X : Type*}
    [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ] (S : X ≃ᵐ X) (hS_erg : Ergodic S μ)
    (hS_cons : Conservative S μ) {f : X → ℤ} (hf : Measurable f)
    (hf_int : Integrable (fun x ↦ (f x : ℝ)) μ) (hf_mean : ∫ x, (f x : ℝ) ∂μ = 0)
    {B : Set X} (hB : MeasurableSet B) :
    ∀ᵐ x ∂μ, x ∈ B →
      {n : ℕ | 1 ≤ n ∧ S^[n] x ∈ B ∧ birkhoffSum S f n x = 0}.Infinite := by
  have hC :=
    conservative_cylindricalCascade_of_sigmaFinite_conservative S hS_erg hS_cons hf hf_int hf_mean
  filter_upwards [Conservative.ae_infinite_cylindricalCascade_mem_singleton hC hB 0] with x hx hxB
  refine (hx hxB).mono fun n hn ↦ ?_
  simpa using hn

/-! ### 6. Atomic Standard-Borel Discrepancy Counterexample on `(ℤ, Measure.count)` -/

/-- The zero-mean dipole cocycle `𝟏_{0} - 𝟏_{1}` on `ℤ`, taking value `1` at `0`, `-1` at `1`, and
`0` everywhere else. -/
def intShiftDipoleCocycle (x : ℤ) : ℤ :=
  if x = 0 then 1 else if x = 1 then -1 else 0

/-- Definitional unfolding of `intShiftDipoleCocycle`. -/
lemma intShiftDipoleCocycle_def (x : ℤ) :
    intShiftDipoleCocycle x = if x = 0 then 1 else if x = 1 then -1 else 0 := by rfl

/-- Evaluation of `intShiftDipoleCocycle` at `0`. -/
@[simp, grind =]
lemma intShiftDipoleCocycle_zero : intShiftDipoleCocycle 0 = 1 := by rfl

/-- Evaluation of `intShiftDipoleCocycle` at `1`. -/
@[simp, grind =]
lemma intShiftDipoleCocycle_one : intShiftDipoleCocycle 1 = -1 := by rfl

/-- Outside `{0, 1}`, `intShiftDipoleCocycle` vanishes. -/
lemma intShiftDipoleCocycle_of_ne {x : ℤ} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    intShiftDipoleCocycle x = 0 := by
  simp [intShiftDipoleCocycle_def, hx0, hx1]

/-- Measurability of `intShiftDipoleCocycle`. -/
theorem measurable_intShiftDipoleCocycle : Measurable intShiftDipoleCocycle :=
  measurable_of_countable _

/-- The unit right translation `MeasurableEquiv.addRight (1 : ℤ)` on `(ℤ, Measure.count)` is an
ergodic automorphism (even though `ℤ` with counting measure is purely atomic and dissipative). -/
theorem ergodic_addRight_one_int_count :
    Ergodic (MeasurableEquiv.addRight (1 : ℤ)) (Measure.count : Measure ℤ) := by
  have hmp : MeasurePreserving (MeasurableEquiv.addRight (1 : ℤ))
      (Measure.count : Measure ℤ) Measure.count :=
    measurePreserving_add_right Measure.count (1 : ℤ)
  refine Ergodic.of_preimage_eq hmp fun E _ hE_inv ↦ ?_
  rw [eventuallyEmptyOrUniv_iff']
  have hstep (x : ℤ) : x + 1 ∈ E ↔ x ∈ E := by
    simpa only [mem_preimage, MeasurableEquiv.coe_addRight] using Set.ext_iff.mp hE_inv x
  have hconst (x : ℤ) : x ∈ E ↔ (0 : ℤ) ∈ E := by
    induction x using Int.induction_on with
    | zero => rfl
    | succ k ih => exact (hstep k).trans ih
    | pred k ih => exact (hstep (-(k : ℤ) - 1)).symm.trans (by simpa using ih)
  by_cases h0 : (0 : ℤ) ∈ E
  · right
    have hE_univ : E = univ := eq_univ_of_forall fun x ↦ (hconst x).mpr h0
    simp [hE_univ]
  · left
    have hE_empty : E = ∅ := eq_empty_of_forall_notMem fun x ↦ mt (hconst x).mp h0
    simp [hE_empty]

private lemma intShiftDipoleCocycle_real_eq_sub_indicator :
    (fun x : ℤ ↦ (intShiftDipoleCocycle x : ℝ)) =
      fun x : ℤ ↦
        ({(0 : ℤ)} : Set ℤ).indicator (fun _ ↦ (1 : ℝ)) x -
          ({(1 : ℤ)} : Set ℤ).indicator (fun _ ↦ (1 : ℝ)) x := by
  ext x
  by_cases hx0 : x = 0
  · subst hx0; simp
  · by_cases hx1 : x = 1
    · subst hx1; simp
    · simp [intShiftDipoleCocycle_of_ne hx0 hx1, hx0, hx1]

/-- The dipole cocycle `intShiftDipoleCocycle` is integrable with respect to `Measure.count` on
`ℤ`. -/
theorem integrable_intShiftDipoleCocycle :
    Integrable (fun x : ℤ ↦ (intShiftDipoleCocycle x : ℝ)) Measure.count := by
  rw [intShiftDipoleCocycle_real_eq_sub_indicator]
  have hint0 : Integrable (({(0 : ℤ)} : Set ℤ).indicator (fun _ ↦ (1 : ℝ))) Measure.count :=
    (integrable_indicator_iff (measurableSet_singleton 0)).mpr (by simp)
  have hint1 : Integrable (({(1 : ℤ)} : Set ℤ).indicator (fun _ ↦ (1 : ℝ))) Measure.count :=
    (integrable_indicator_iff (measurableSet_singleton 1)).mpr (by simp)
  exact hint0.sub hint1

/-- The dipole cocycle `intShiftDipoleCocycle` has zero integral with respect to `Measure.count` on
`ℤ`. -/
theorem integral_intShiftDipoleCocycle :
    ∫ x : ℤ, (intShiftDipoleCocycle x : ℝ) ∂Measure.count = 0 := by
  have hint0 : Integrable (({(0 : ℤ)} : Set ℤ).indicator (fun _ ↦ (1 : ℝ))) Measure.count :=
    (integrable_indicator_iff (measurableSet_singleton 0)).mpr (by simp)
  have hint1 : Integrable (({(1 : ℤ)} : Set ℤ).indicator (fun _ ↦ (1 : ℝ))) Measure.count :=
    (integrable_indicator_iff (measurableSet_singleton 1)).mpr (by simp)
  rw [intShiftDipoleCocycle_real_eq_sub_indicator, integral_sub hint0 hint1,
    integral_indicator (measurableSet_singleton 0),
    integral_indicator (measurableSet_singleton 1)]
  simp

/-- On the standard Borel `σ`-finite space `(ℤ, Measure.count)`, the cylindrical cascade over the
ergodic unit shift `MeasurableEquiv.addRight (1 : ℤ)` with the integrable zero-mean cocycle
`intShiftDipoleCocycle` is *not* conservative with respect to `Measure.count.prod Measure.count`.
-/
theorem not_conservative_cylindricalCascade_intShiftDipoleCocycle :
    ¬ Conservative
      (cylindricalCascade (MeasurableEquiv.addRight (1 : ℤ)) intShiftDipoleCocycle)
      ((Measure.count : Measure ℤ).prod Measure.count) := by
  intro hC
  let S := MeasurableEquiv.addRight (1 : ℤ)
  let W : Set (ℤ × ℤ) := ({(0 : ℤ)} : Set ℤ) ×ˢ ({(0 : ℤ)} : Set ℤ)
  have hWm : MeasurableSet W := (measurableSet_singleton 0).prod (measurableSet_singleton 0)
  have hiter (n : ℕ) (x : ℤ) : (S : ℤ → ℤ)^[n] x = x + (n : ℤ) := by
    induction n generalizing x with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply', ih, MeasurableEquiv.coe_addRight]
      dsimp only
      omega
  have hWw : IsWanderingSet (cylindricalCascade S intShiftDipoleCocycle) W := by
    refine isWanderingSet_iff_forall_iterate_notMem.mpr ?_
    rintro ⟨x, z⟩ ⟨rfl : x = 0, rfl : z = 0⟩ n hn ⟨hx, -⟩
    rw [cylindricalCascade_iterate, hiter] at hx
    simp only [zero_add, mem_singleton_iff] at hx
    omega
  have hzero := hC.measure_eq_zero_of_isWanderingSet hWm hWw
  rw [Measure.prod_prod, Measure.count_singleton, mul_one] at hzero
  exact one_ne_zero hzero

end Papers.arxiv_2411_13486

end
