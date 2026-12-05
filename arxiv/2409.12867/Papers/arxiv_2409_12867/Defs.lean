module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahagn Aslanyan, "Complex solutions of
   polynomial equations on the unit circle", arXiv:2409.12867, https://arxiv.org/abs/2409.12867v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Variety.AffineZariski
public import PaperLib.AlgebraicGeometry.Variety.AnalyticBranches
public import PaperLib.AlgebraicGeometry.Variety.PolynomialImageDim
public import PaperLib.AlgebraicGeometry.Variety.ProjectionDegree
public import PaperLib.NumberTheory.Multiplicative.Torus.Defs
public import PaperLib.NumberTheory.Multiplicative.Torus.ManinMumford
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Circle

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Topology.Algebra.GroupWithZero

/-!
# Shared Definitions, Examples, and Background Facts (`arXiv:2409.12867v1`)

This module introduces the shared definitions, involution operations, algebraic-variety
predicates, complex and real dimension invariants, and paper-level background facts from
Sections 1 and 2 of Vahagn Aslanyan, *Complex solutions of polynomial equations on the unit
circle* (`arXiv:2409.12867v1`, CC BY 4.0).

## Main definitions
- `unitCircle`, `unitTorus`, `nonzeroTorus`: `𝕊₁`, `𝕊₁^n`, and `(ℂˣ)^n` inside `Fin n → ℂ`.
- `conjTuple`, `invTuple`, `starTuple`, `conjSet`, `invSet`, `starSet`: coordinatewise
  conjugation, inversion (guarded on `(ℂˣ)^n`), and their composition `z ↦ (z̄)⁻¹`.
- `conjFn`, `conjMvPoly`, `coordProj`: conjugated functions and polynomials, and coordinate
  projections `pr_κ`.
- `IsAlgebraicVariety`, `IsIrreducibleVariety`, `ZariskiDenseIn`, `complexDim`,
  `complexToReal`, `realDim`, `IsDominantProj`, `projDegree`, `IsAlgebraicHolomorphic`,
  `IsAlgebraicMap`.
- `unitTorus_zariskiDense_univ`, `fact_iharaSerreTate`, `fact_maninMumford`, `fact_algMaps`,
  `fact_algMaps_first`: Zariski density of `𝕊₁^n` and paper-level background facts.
-/

public section

namespace Papers.arxiv_2409_12867

open PaperLib AlgebraicGeometry

/-! ### Unit circle, tori, and involution operations (§2.1) -/

/-- The complex unit circle `𝕊₁ = {z ∈ ℂ | ‖z‖ = 1}` (`tori.tex`, §2.1). -/
def unitCircle : Set ℂ := {z : ℂ | ‖z‖ = 1}

theorem unitCircle_def : unitCircle = {z : ℂ | ‖z‖ = 1} := by rfl

@[simp]
theorem mem_unitCircle_iff {z : ℂ} : z ∈ unitCircle ↔ ‖z‖ = 1 := by rfl

theorem unitCircle_eq_coe_circle : unitCircle = ((↑) '' (Set.univ : Set Circle)) := by
  ext z
  constructor
  · intro hz
    exact ⟨⟨z, by simpa [Submonoid.unitSphere] using hz⟩, Set.mem_univ _, rfl⟩
  · rintro ⟨w, -, rfl⟩
    exact w.norm_coe

theorem one_mem_unitCircle : (1 : ℂ) ∈ unitCircle := by simp

theorem ne_zero_of_mem_unitCircle {z : ℂ} (hz : z ∈ unitCircle) : z ≠ 0 := by
  intro h
  rw [mem_unitCircle_iff] at hz
  simp [h] at hz

theorem star_eq_inv_of_mem_unitCircle {z : ℂ} (hz : z ∈ unitCircle) : starRingEnd ℂ z = z⁻¹ := by
  have hmul : z * starRingEnd ℂ z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, mem_unitCircle_iff.1 hz]
    norm_num
  exact eq_inv_of_mul_eq_one_right (by simpa [mul_comm] using hmul)

theorem mem_unitCircle_iff_mul_star_eq_one {z : ℂ} :
    z ∈ unitCircle ↔ z * starRingEnd ℂ z = 1 := by
  constructor
  · intro hz
    rw [star_eq_inv_of_mem_unitCircle hz, mul_inv_cancel₀ (ne_zero_of_mem_unitCircle hz)]
  · intro h
    have hnorm : ((Complex.normSq z : ℝ) : ℂ) = 1 := by
      rw [← Complex.mul_conj]
      exact h
    have hnorm_real : Complex.normSq z = 1 := Complex.ofReal_injective (by simpa using hnorm)
    rw [Complex.normSq_eq_norm_sq] at hnorm_real
    have hnonneg : 0 ≤ ‖z‖ := norm_nonneg z
    rw [mem_unitCircle_iff]
    nlinarith

theorem inv_mem_unitCircle {z : ℂ} (hz : z ∈ unitCircle) : z⁻¹ ∈ unitCircle := by
  rw [mem_unitCircle_iff] at hz ⊢
  simp [hz]

theorem star_mem_unitCircle {z : ℂ} (hz : z ∈ unitCircle) : starRingEnd ℂ z ∈ unitCircle := by
  rw [mem_unitCircle_iff] at hz ⊢
  simp [hz]

theorem mul_mem_unitCircle {z w : ℂ} (hz : z ∈ unitCircle) (hw : w ∈ unitCircle) :
    z * w ∈ unitCircle := by
  rw [mem_unitCircle_iff] at hz hw ⊢
  simp [hz, hw]

theorem zpow_mem_unitCircle {z : ℂ} (hz : z ∈ unitCircle) (k : ℤ) : z ^ k ∈ unitCircle := by
  rw [mem_unitCircle_iff] at hz ⊢
  simp [hz]

theorem exp_I_mul_mem_unitCircle (t : ℝ) : Complex.exp ((t : ℂ) * Complex.I) ∈ unitCircle := by
  rw [mem_unitCircle_iff]
  simp [Complex.norm_exp_ofReal_mul_I]

/-- The `n`-dimensional unit torus `𝕊₁^n ⊆ ℂ^n` (`tori.tex`, §1 and §2.1). -/
def unitTorus (n : ℕ) : Set (Fin n → ℂ) := {z | ∀ i, z i ∈ unitCircle}

theorem unitTorus_def (n : ℕ) : unitTorus n = {z | ∀ i, z i ∈ unitCircle} := by rfl

@[simp]
theorem mem_unitTorus_iff {n : ℕ} {z : Fin n → ℂ} :
    z ∈ unitTorus n ↔ ∀ i, z i ∈ unitCircle := by rfl

/-- The algebraic torus `(ℂˣ)^n ⊆ ℂ^n` of tuples with all coordinates nonzero (`tori.tex`, §2.1). -/
def nonzeroTorus (n : ℕ) : Set (Fin n → ℂ) := {z | ∀ i, z i ≠ 0}

theorem nonzeroTorus_def (n : ℕ) : nonzeroTorus n = {z | ∀ i, z i ≠ 0} := by rfl

@[simp]
theorem mem_nonzeroTorus_iff {n : ℕ} {z : Fin n → ℂ} :
    z ∈ nonzeroTorus n ↔ ∀ i, z i ≠ 0 := by rfl

theorem unitTorus_subset_nonzeroTorus (n : ℕ) : unitTorus n ⊆ nonzeroTorus n :=
  fun _ hz i ↦ ne_zero_of_mem_unitCircle (hz i)

theorem isOpen_nonzeroTorus (n : ℕ) : IsOpen (nonzeroTorus n) := by
  have heq : nonzeroTorus n = ⋂ i : Fin n, {z : Fin n → ℂ | z i ≠ 0} := by ext z; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_ne.preimage (continuous_apply i)

/-- Coordinatewise complex conjugation `z̄` (`tori.tex`, §2.1). -/
def conjTuple {n : ℕ} (z : Fin n → ℂ) : Fin n → ℂ := fun i ↦ starRingEnd ℂ (z i)

theorem conjTuple_def {n : ℕ} (z : Fin n → ℂ) :
    conjTuple z = fun i ↦ starRingEnd ℂ (z i) := by rfl

@[simp]
theorem conjTuple_apply {n : ℕ} (z : Fin n → ℂ) (i : Fin n) :
    conjTuple z i = starRingEnd ℂ (z i) := by rfl

@[simp]
theorem conjTuple_conjTuple {n : ℕ} (z : Fin n → ℂ) : conjTuple (conjTuple z) = z := by
  ext i; simp

theorem continuous_conjTuple (n : ℕ) : Continuous (conjTuple (n := n)) :=
  continuous_pi fun i ↦ Complex.continuous_conj.comp (continuous_apply i)

theorem conjTuple_mem_nonzeroTorus_iff {n : ℕ} {z : Fin n → ℂ} :
    conjTuple z ∈ nonzeroTorus n ↔ z ∈ nonzeroTorus n := by
  simp

theorem conjTuple_mem_unitTorus_iff {n : ℕ} {z : Fin n → ℂ} :
    conjTuple z ∈ unitTorus n ↔ z ∈ unitTorus n := by
  simp

/-- Coordinatewise reciprocal `z⁻¹` on `(ℂˣ)^n` (`tori.tex`, §2.1). -/
noncomputable def invTuple {n : ℕ} (z : Fin n → ℂ) : Fin n → ℂ := fun i ↦ (z i)⁻¹

theorem invTuple_def {n : ℕ} (z : Fin n → ℂ) : invTuple z = fun i ↦ (z i)⁻¹ := by rfl

@[simp]
theorem invTuple_apply {n : ℕ} (z : Fin n → ℂ) (i : Fin n) : invTuple z i = (z i)⁻¹ := by rfl

@[simp]
theorem invTuple_invTuple {n : ℕ} (z : Fin n → ℂ) : invTuple (invTuple z) = z := by
  ext i; simp

theorem invTuple_mem_nonzeroTorus_iff {n : ℕ} {z : Fin n → ℂ} :
    invTuple z ∈ nonzeroTorus n ↔ z ∈ nonzeroTorus n := by
  simp

theorem continuousOn_invTuple (n : ℕ) : ContinuousOn (invTuple (n := n)) (nonzeroTorus n) :=
  continuousOn_pi.2 fun i ↦ (continuous_apply i).continuousOn.inv₀ fun _ hz ↦ hz i

theorem analyticOnNhd_invTuple (n : ℕ) : AnalyticOnNhd ℂ (invTuple (n := n)) (nonzeroTorus n) :=
  AnalyticOnNhd.pi fun i ↦
    AnalyticOnNhd.inv ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i).analyticOnNhd
      (nonzeroTorus n)) fun _ hz ↦ hz i

/-- The involution `z* = (z̄)⁻¹` (`tori.tex`, §2.1). -/
noncomputable def starTuple {n : ℕ} (z : Fin n → ℂ) : Fin n → ℂ :=
  fun i ↦ (starRingEnd ℂ (z i))⁻¹

theorem starTuple_def {n : ℕ} (z : Fin n → ℂ) :
    starTuple z = fun i ↦ (starRingEnd ℂ (z i))⁻¹ := by rfl

@[simp]
theorem starTuple_apply {n : ℕ} (z : Fin n → ℂ) (i : Fin n) :
    starTuple z i = (starRingEnd ℂ (z i))⁻¹ := by rfl

theorem starTuple_eq_invTuple_conjTuple {n : ℕ} (z : Fin n → ℂ) :
    starTuple z = invTuple (conjTuple z) := by rfl

theorem starTuple_eq_conjTuple_invTuple {n : ℕ} (z : Fin n → ℂ) :
    starTuple z = conjTuple (invTuple z) := by
  ext i; simp

@[simp]
theorem starTuple_starTuple {n : ℕ} (z : Fin n → ℂ) : starTuple (starTuple z) = z := by
  ext i; simp

theorem starTuple_eq_self_of_mem_unitTorus {n : ℕ} {z : Fin n → ℂ} (hz : z ∈ unitTorus n) :
    starTuple z = z := by
  ext i
  rw [starTuple_apply, star_eq_inv_of_mem_unitCircle (hz i), inv_inv]

theorem starTuple_mem_nonzeroTorus_iff {n : ℕ} {z : Fin n → ℂ} :
    starTuple z ∈ nonzeroTorus n ↔ z ∈ nonzeroTorus n := by
  simp

theorem starTuple_mem_unitTorus_iff {n : ℕ} {z : Fin n → ℂ} :
    starTuple z ∈ unitTorus n ↔ z ∈ unitTorus n := by
  simp

theorem continuousOn_starTuple (n : ℕ) : ContinuousOn (starTuple (n := n)) (nonzeroTorus n) :=
  continuousOn_pi.2 fun i ↦
    (Complex.continuous_conj.comp (continuous_apply i)).continuousOn.inv₀ fun _ hz ↦
      star_ne_zero.2 (hz i)

/-- Conjugate image `S̄` of a set `S ⊆ ℂ^n` (`tori.tex`, §2.1). -/
def conjSet {n : ℕ} (S : Set (Fin n → ℂ)) : Set (Fin n → ℂ) := conjTuple '' S

theorem conjSet_def {n : ℕ} (S : Set (Fin n → ℂ)) : conjSet S = conjTuple '' S := by rfl

@[simp]
theorem mem_conjSet_iff {n : ℕ} {S : Set (Fin n → ℂ)} {z : Fin n → ℂ} :
    z ∈ conjSet S ↔ conjTuple z ∈ S := by
  refine ⟨?_, fun hz ↦ ⟨conjTuple z, hz, conjTuple_conjTuple z⟩⟩
  rintro ⟨w, hw, rfl⟩
  simpa using hw

/-- Reciprocal image `S⁻¹` guarded on `(ℂˣ)^n` (`tori.tex`, §2.1). -/
noncomputable def invSet {n : ℕ} (S : Set (Fin n → ℂ)) : Set (Fin n → ℂ) :=
  invTuple '' (S ∩ nonzeroTorus n)

theorem invSet_def {n : ℕ} (S : Set (Fin n → ℂ)) :
    invSet S = invTuple '' (S ∩ nonzeroTorus n) := by rfl

@[simp]
theorem mem_invSet_iff {n : ℕ} {S : Set (Fin n → ℂ)} {z : Fin n → ℂ} :
    z ∈ invSet S ↔ z ∈ nonzeroTorus n ∧ invTuple z ∈ S := by
  constructor
  · rintro ⟨w, ⟨hwS, hw0⟩, rfl⟩
    exact ⟨invTuple_mem_nonzeroTorus_iff.2 hw0, by simpa using hwS⟩
  · rintro ⟨hz0, hzS⟩
    exact ⟨invTuple z, ⟨hzS, invTuple_mem_nonzeroTorus_iff.2 hz0⟩, invTuple_invTuple z⟩

/-- Involution image `S* = {z* | z ∈ S ∩ (ℂˣ)^n}` (`tori.tex`, §2.1). -/
noncomputable def starSet {n : ℕ} (S : Set (Fin n → ℂ)) : Set (Fin n → ℂ) :=
  starTuple '' (S ∩ nonzeroTorus n)

theorem starSet_def {n : ℕ} (S : Set (Fin n → ℂ)) :
    starSet S = starTuple '' (S ∩ nonzeroTorus n) := by rfl

@[simp]
theorem mem_starSet_iff {n : ℕ} {S : Set (Fin n → ℂ)} {z : Fin n → ℂ} :
    z ∈ starSet S ↔ z ∈ nonzeroTorus n ∧ starTuple z ∈ S := by
  constructor
  · rintro ⟨w, ⟨hwS, hw0⟩, rfl⟩
    exact ⟨starTuple_mem_nonzeroTorus_iff.2 hw0, by simpa using hwS⟩
  · rintro ⟨hz0, hzS⟩
    exact ⟨starTuple z, ⟨hzS, starTuple_mem_nonzeroTorus_iff.2 hz0⟩, starTuple_starTuple z⟩

theorem conjSet_eq_invSet_iff_starSet_eq {n : ℕ} (S : Set (Fin n → ℂ)) :
    conjSet (S ∩ nonzeroTorus n) = invSet S ↔ starSet S = S ∩ nonzeroTorus n := by
  constructor
  · intro h
    ext z
    rw [mem_starSet_iff, Set.mem_inter_iff]
    constructor
    · rintro ⟨hz0, hstar⟩
      have hc : conjTuple (starTuple z) ∈ conjSet (S ∩ nonzeroTorus n) := by
        rw [mem_conjSet_iff, conjTuple_conjTuple]
        exact ⟨hstar, starTuple_mem_nonzeroTorus_iff.2 hz0⟩
      rw [h, mem_invSet_iff] at hc
      have hinj : invTuple (conjTuple (starTuple z)) = z := by
        ext i; simp
      rw [hinj] at hc
      exact ⟨hc.2, hz0⟩
    · rintro ⟨hzS, hz0⟩
      have hinv : invTuple z ∈ invSet S := by
        rw [mem_invSet_iff]
        exact ⟨invTuple_mem_nonzeroTorus_iff.2 hz0, by simpa using hzS⟩
      rw [← h, mem_conjSet_iff, ← starTuple_eq_conjTuple_invTuple] at hinv
      exact ⟨hz0, hinv.1⟩
  · intro h
    ext z
    rw [mem_conjSet_iff, Set.mem_inter_iff, mem_invSet_iff]
    constructor
    · rintro ⟨hzS, hz0⟩
      have hstar : starTuple (conjTuple z) ∈ starSet S := by
        rw [mem_starSet_iff]
        refine ⟨starTuple_mem_nonzeroTorus_iff.2 hz0, ?_⟩
        simpa using hzS
      rw [h] at hstar
      refine ⟨?_, ?_⟩
      · simpa [starTuple_eq_invTuple_conjTuple] using hstar.2
      · simpa [starTuple_eq_invTuple_conjTuple] using hstar.1
    · rintro ⟨hz0, hzS⟩
      have hstar : invTuple z ∈ S ∩ nonzeroTorus n := ⟨hzS, invTuple_mem_nonzeroTorus_iff.2 hz0⟩
      rw [← h, mem_starSet_iff] at hstar
      have hst : starTuple (invTuple z) = conjTuple z := by
        ext i; simp
      rw [hst] at hstar
      exact ⟨hstar.2, conjTuple_mem_nonzeroTorus_iff.2 hz0⟩

theorem unitTorus_inter_starSet {n : ℕ} (S : Set (Fin n → ℂ)) :
    S ∩ unitTorus n = (S ∩ starSet S) ∩ unitTorus n := by
  ext z
  simp only [Set.mem_inter_iff, mem_starSet_iff]
  constructor
  · rintro ⟨hzS, hzT⟩
    refine ⟨⟨hzS, unitTorus_subset_nonzeroTorus n hzT, ?_⟩, hzT⟩
    rwa [starTuple_eq_self_of_mem_unitTorus hzT]
  · rintro ⟨⟨hzS, -⟩, hzT⟩
    exact ⟨hzS, hzT⟩

theorem isOpen_conjSet {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U) : IsOpen (conjSet U) := by
  have heq : conjSet U = conjTuple ⁻¹' U := by ext z; simp
  rw [heq]
  exact hU.preimage (continuous_conjTuple n)

theorem isOpen_starSet {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U) : IsOpen (starSet U) := by
  have heq : starSet U = nonzeroTorus n ∩ starTuple ⁻¹' U := by ext z; simp
  rw [heq]
  exact (continuousOn_starTuple n).isOpen_inter_preimage (isOpen_nonzeroTorus n) hU

/-- Laurent monomial evaluation `z^t` (`tori.tex`, §2.1). -/
noncomputable def monomialTuple {n : ℕ} (z : Fin n → ℂ) (t : Fin n → ℤ) : ℂ :=
  MultiplicativeTorus.laurentEval z t

theorem monomialTuple_def {n : ℕ} (z : Fin n → ℂ) (t : Fin n → ℤ) :
    monomialTuple z t = MultiplicativeTorus.laurentEval z t := by rfl

/-- Conjugate function `f̄(z) = overline(f(z̄))` (`tori.tex`, §2.1). -/
def conjFn {n : ℕ} (f : (Fin n → ℂ) → ℂ) : (Fin n → ℂ) → ℂ :=
  fun z ↦ starRingEnd ℂ (f (conjTuple z))

theorem conjFn_def {n : ℕ} (f : (Fin n → ℂ) → ℂ) :
    conjFn f = fun z ↦ starRingEnd ℂ (f (conjTuple z)) := by rfl

@[simp]
theorem conjFn_apply {n : ℕ} (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) :
    conjFn f z = starRingEnd ℂ (f (conjTuple z)) := by rfl

private lemma conjTuple_add {n : ℕ} (x y : Fin n → ℂ) :
    conjTuple (x + y) = conjTuple x + conjTuple y := by
  ext i; simp

private lemma norm_conjTuple {n : ℕ} (y : Fin n → ℂ) : ‖conjTuple y‖ = ‖y‖ := by
  simp [Pi.norm_def]

private noncomputable def conjMultilinearMap {n k : ℕ}
    (L : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ (Fin n → ℂ)) ℂ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ (Fin n → ℂ)) ℂ where
  toFun v := starRingEnd ℂ (L (fun j ↦ conjTuple (v j)))
  map_update_add' m i x y := by
    have hu : (fun j ↦ conjTuple (Function.update m i (x + y) j)) =
        Function.update (fun j ↦ conjTuple (m j)) i (conjTuple x + conjTuple y) := by
      ext j a
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    rw [hu, L.map_update_add, map_add]
    congr 1 <;> exact congrArg (starRingEnd ℂ ∘ L) (funext fun j ↦ by
      by_cases hj : j = i <;> simp [hj])
  map_update_smul' m i c x := by
    have hu : (fun j ↦ conjTuple (Function.update m i (c • x) j)) =
        Function.update (fun j ↦ conjTuple (m j)) i (starRingEnd ℂ c • conjTuple x) := by
      ext j a
      by_cases hj : j = i
      · subst hj; simp [map_mul]
      · simp [hj]
    rw [hu, L.map_update_smul, smul_eq_mul, map_mul, Complex.conj_conj, smul_eq_mul]
    congr 2
    exact congrArg L (funext fun j ↦ by by_cases hj : j = i <;> simp [hj])
  cont := Complex.continuous_conj.comp
    (L.cont.comp (continuous_pi fun j ↦ (continuous_conjTuple n).comp (continuous_apply j)))

private lemma conjMultilinearMap_bound {n k : ℕ}
    (L : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ (Fin n → ℂ)) ℂ) :
    ‖conjMultilinearMap L‖ ≤ ‖L‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg L) fun v ↦ ?_
  have hnorm : ‖conjMultilinearMap L v‖ = ‖L (fun j ↦ conjTuple (v j))‖ := by
    change ‖starRingEnd ℂ (L (fun j ↦ conjTuple (v j)))‖ = _
    simp
  rw [hnorm]
  calc ‖L (fun j ↦ conjTuple (v j))‖
      ≤ ‖L‖ * ∏ j : Fin k, ‖conjTuple (v j)‖ := L.le_opNorm _
    _ = ‖L‖ * ∏ j : Fin k, ‖v j‖ := by simp [norm_conjTuple]

/-- Conjugating a holomorphic function `f` on `U` yields a holomorphic function `conjFn f` on
`conjSet U` (`tori.tex`, §2.1). -/
theorem analyticOnNhd_conjFn {n : ℕ} {f : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)}
    (hf : AnalyticOnNhd ℂ f U) : AnalyticOnNhd ℂ (conjFn f) (conjSet U) := by
  intro z₀ hz₀
  obtain ⟨p, r, hp⟩ := hf (conjTuple z₀) (mem_conjSet_iff.1 hz₀)
  let q : FormalMultilinearSeries ℂ (Fin n → ℂ) ℂ := fun k ↦ conjMultilinearMap (p k)
  have hq_norm : ∀ k, ‖q k‖ ≤ ‖p k‖ := fun k ↦ conjMultilinearMap_bound (p k)
  have hr_le : r ≤ q.radius := by
    refine le_trans hp.r_le ?_
    rw [FormalMultilinearSeries.radius]
    refine iSup₂_le fun r' C ↦ iSup_le fun hC ↦ q.le_radius_of_bound C fun k ↦ ?_
    exact le_trans (mul_le_mul_of_nonneg_right (hq_norm k) (pow_nonneg r'.coe_nonneg k)) (hC k)
  refine ⟨q, r, ⟨hr_le, hp.r_pos, fun {y} hy ↦ ?_⟩⟩
  have hy' : conjTuple y ∈ Metric.eball (0 : Fin n → ℂ) r := by
    rw [Metric.mem_eball, edist_zero_right] at hy ⊢
    have henorm : ‖conjTuple y‖ₑ = ‖y‖ₑ := by
      simp [eNorm_eq_nnNorm, nnNorm, norm_conjTuple]
    simpa [henorm] using hy
  have hsum : HasSum (fun k ↦ starRingEnd ℂ (p k fun _ ↦ conjTuple y))
      (starRingEnd ℂ (f (conjTuple z₀ + conjTuple y))) :=
    (hp.hasSum hy').map (starRingEnd ℂ : ℂ →+ ℂ) Complex.continuous_conj
  rw [conjFn_apply, conjTuple_add]
  exact hsum

theorem analyticOnNhd_conjFn_invTuple {n : ℕ} {f : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)}
    (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ (fun z ↦ conjFn f (invTuple z)) (starSet U) := by
  intro z hz
  rw [mem_starSet_iff] at hz
  have hinv_mem : invTuple z ∈ conjSet U := by
    rw [mem_conjSet_iff, ← starTuple_eq_conjTuple_invTuple]
    exact hz.2
  exact (analyticOnNhd_conjFn hf (invTuple z) hinv_mem).comp (analyticOnNhd_invTuple n z hz.1)

/-- Polynomial obtained from `p` by conjugating its coefficients (`tori.tex`, §2.1 & §3.1). -/
noncomputable def conjMvPoly {σ : Type*} (p : MvPolynomial σ ℂ) : MvPolynomial σ ℂ :=
  MvPolynomial.map (starRingEnd ℂ) p

theorem conjMvPoly_def {σ : Type*} (p : MvPolynomial σ ℂ) :
    conjMvPoly p = MvPolynomial.map (starRingEnd ℂ) p := by rfl

@[simp]
theorem conjMvPoly_conjMvPoly {σ : Type*} (p : MvPolynomial σ ℂ) :
    conjMvPoly (conjMvPoly p) = p := by
  simp only [conjMvPoly, MvPolynomial.map_map]
  have hid : (starRingEnd ℂ).comp (starRingEnd ℂ) = RingHom.id ℂ := by ext x; simp
  rw [hid, MvPolynomial.map_id]

theorem eval_conjMvPoly {n : ℕ} (p : MvPolynomial (Fin n) ℂ) (z : Fin n → ℂ) :
    MvPolynomial.eval z (conjMvPoly p) = starRingEnd ℂ (MvPolynomial.eval (conjTuple z) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [conjMvPoly]
  | add p q hp hq =>
    rw [conjMvPoly, map_add, MvPolynomial.eval_add, ← conjMvPoly_def p, ← conjMvPoly_def q,
      hp, hq, MvPolynomial.eval_add, map_add]
  | mul_X p i hp => simp [conjMvPoly] at hp ⊢; simp [hp]

theorem conjMvPoly_ne_zero_iff {σ : Type*} {p : MvPolynomial σ ℂ} :
    conjMvPoly p ≠ 0 ↔ p ≠ 0 := by
  have hinj : Function.Injective (MvPolynomial.map (starRingEnd ℂ) (σ := σ)) :=
    MvPolynomial.map_injective _ (starRingEnd ℂ).injective
  exact hinj.ne_iff' (map_zero _)

/-- Coordinate projection `pr_κ(z) = (z (κ 0), ..., z (κ (d - 1)))` (`tori.tex`, §2.1). -/
def coordProj {n d : ℕ} (κ : Fin d → Fin n) (z : Fin n → ℂ) : Fin d → ℂ :=
  fun i ↦ z (κ i)

theorem coordProj_def {n d : ℕ} (κ : Fin d → Fin n) (z : Fin n → ℂ) :
    coordProj κ z = fun i ↦ z (κ i) := by rfl

@[simp]
theorem coordProj_apply {n d : ℕ} (κ : Fin d → Fin n) (z : Fin n → ℂ) (i : Fin d) :
    coordProj κ z i = z (κ i) := by rfl

/-! ### Algebraic varieties, dimension, projections, and algebraic maps (§2.2–§2.5) -/

/-- An algebraic variety / Zariski closed set in `ℂ^n` (`tori.tex`, Definition in §2.2). -/
def IsAlgebraicVariety {n : ℕ} (V : Set (Fin n → ℂ)) : Prop :=
  @IsClosed (Fin n → ℂ) (affineZariskiTopology ℂ (Fin n)) V

theorem isAlgebraicVariety_def {n : ℕ} (V : Set (Fin n → ℂ)) :
    IsAlgebraicVariety V = @IsClosed (Fin n → ℂ) (affineZariskiTopology ℂ (Fin n)) V := by rfl

/-- An irreducible algebraic variety in `ℂ^n` (`tori.tex`, Definition in §2.2). -/
def IsIrreducibleVariety {n : ℕ} (V : Set (Fin n → ℂ)) : Prop :=
  @IsIrreducible (Fin n → ℂ) (affineZariskiTopology ℂ (Fin n)) V

theorem isIrreducibleVariety_def {n : ℕ} (V : Set (Fin n → ℂ)) :
    IsIrreducibleVariety V =
      @IsIrreducible (Fin n → ℂ) (affineZariskiTopology ℂ (Fin n)) V := by rfl

/-- `S` is Zariski dense in `V` if `S ⊆ V` and every polynomial vanishing on `S` vanishes on `V`
(`tori.tex`, Definition in §2.2). -/
def ZariskiDenseIn {n : ℕ} (S V : Set (Fin n → ℂ)) : Prop :=
  S ⊆ V ∧ V ⊆ MvPolynomial.zariskiClosure ℂ S

theorem zariskiDenseIn_def {n : ℕ} (S V : Set (Fin n → ℂ)) :
    ZariskiDenseIn S V = (S ⊆ V ∧ V ⊆ MvPolynomial.zariskiClosure ℂ S) := by rfl

theorem zariskiDenseIn_iff {n : ℕ} {S V : Set (Fin n → ℂ)} :
    ZariskiDenseIn S V ↔
      S ⊆ V ∧ ∀ p : MvPolynomial (Fin n) ℂ,
        (∀ x ∈ S, MvPolynomial.eval x p = 0) → ∀ x ∈ V, MvPolynomial.eval x p = 0 := by
  simp only [ZariskiDenseIn, MvPolynomial.zariskiClosure_apply, Set.subset_def,
    MvPolynomial.mem_zeroLocus_iff, MvPolynomial.mem_vanishingIdeal_iff, MvPolynomial.aeval_def,
    Algebra.algebraMap_self]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun p hp x hx ↦ h2 x hx p hp⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun x hx p hp ↦ h2 p hp x hx⟩⟩

theorem zariskiClosure_eq_of_zariskiDenseIn {n : ℕ} {S V : Set (Fin n → ℂ)}
    (hV : IsAlgebraicVariety V) (hd : ZariskiDenseIn S V) :
    MvPolynomial.zariskiClosure ℂ S = V := by
  have hcl : MvPolynomial.zariskiClosure ℂ V = V :=
    isClosed_affineZariski_iff_zariskiClosure.1 hV
  exact le_antisymm (hcl ▸ (MvPolynomial.zariskiClosure ℂ).monotone hd.1) hd.2

/-- Complex dimension of a subset `V ⊆ ℂ^n` via Zariski topological Krull dimension
(`tori.tex`, §2.3). -/
noncomputable def complexDim {n : ℕ} (V : Set (Fin n → ℂ)) : WithBot ℕ∞ :=
  @topologicalKrullDim {x // x ∈ V}
    (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ (Fin n)))

theorem complexDim_def {n : ℕ} (V : Set (Fin n → ℂ)) :
    complexDim V = @topologicalKrullDim {x // x ∈ V}
      (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ (Fin n))) := by rfl

/-- Standard identification `ℂ^n ≃ₜ ℝ^{2n}` separating real and imaginary parts (`tori.tex`,
§2.3). -/
def complexToReal (n : ℕ) : (Fin n → ℂ) ≃ₜ (Fin (2 * n) → ℝ) where
  toFun z i :=
    if i.1 % 2 = 0 then (z ⟨i.1 / 2, Nat.div_lt_of_lt_mul i.2⟩).re
    else (z ⟨i.1 / 2, Nat.div_lt_of_lt_mul i.2⟩).im
  invFun x k :=
    (x ⟨2 * k.1, by omega⟩ : ℂ) +
      (x ⟨2 * k.1 + 1, by omega⟩ : ℂ) * Complex.I
  left_inv z := by
    refine funext fun k ↦ Complex.ext ?_ ?_
    · have h0 : (2 * k.1) % 2 = 0 := by omega
      have h1 : (2 * k.1) / 2 = k.1 := by omega
      simp [h0, h1]
    · have h1 : (2 * k.1 + 1) / 2 = k.1 := by omega
      simp [h1]
  right_inv x := by
    ext i
    by_cases hi : i.1 % 2 = 0
    · have hidx : (⟨2 * (i.1 / 2), by omega⟩ : Fin (2 * n)) = i := by
        ext; change 2 * (i.1 / 2) = i.1; omega
      simp [hi, hidx]
    · have hidx : (⟨2 * (i.1 / 2) + 1, by omega⟩ : Fin (2 * n)) = i := by
        ext; change 2 * (i.1 / 2) + 1 = i.1; omega
      simp [hi, hidx]
  continuous_toFun := by
    refine continuous_pi fun i ↦ ?_
    split_ifs
    · exact Complex.continuous_re.comp (continuous_apply _)
    · exact Complex.continuous_im.comp (continuous_apply _)
  continuous_invFun := by
    refine continuous_pi fun k ↦ ?_
    exact (Complex.continuous_ofReal.comp (continuous_apply _)).add
      ((Complex.continuous_ofReal.comp (continuous_apply _)).mul continuous_const)

@[simp]
theorem complexToReal_even {n : ℕ} (z : Fin n → ℂ) (k : Fin n) :
    complexToReal n z ⟨2 * k.1, by omega⟩ = (z k).re := by
  have h0 : (2 * k.1) % 2 = 0 := by omega
  have h1 : (2 * k.1) / 2 = k.1 := by omega
  change (if (2 * k.1) % 2 = 0 then (z ⟨(2 * k.1) / 2, _⟩).re else _) = (z k).re
  simp [h0, h1]

@[simp]
theorem complexToReal_odd {n : ℕ} (z : Fin n → ℂ) (k : Fin n) :
    complexToReal n z ⟨2 * k.1 + 1, by omega⟩ = (z k).im := by
  have h0 : (2 * k.1 + 1) % 2 ≠ 0 := by omega
  have h1 : (2 * k.1 + 1) / 2 = k.1 := by omega
  change (if (2 * k.1 + 1) % 2 = 0 then _ else (z ⟨(2 * k.1 + 1) / 2, _⟩).im) = (z k).im
  simp [h1]

/-- Real dimension of `S ⊆ ℝ^m`: largest `d` such that some `d`-coordinate projection of `S`
contains a nonempty open subset of `ℝ^d` (`tori.tex`, Definition in §2.3), taking value `⊥`
when `S = ∅`. -/
noncomputable def realDim {m : ℕ} (S : Set (Fin m → ℝ)) : WithBot ℕ∞ :=
  ⨆ (d : ℕ) (_ : d ≤ m)
    (_ : ∃ κ : Fin d ↪ Fin m, (interior ((fun x i ↦ x (κ i)) '' S)).Nonempty),
    (d : WithBot ℕ∞)

theorem realDim_def {m : ℕ} (S : Set (Fin m → ℝ)) :
    realDim S = ⨆ (d : ℕ) (_ : d ≤ m)
      (_ : ∃ κ : Fin d ↪ Fin m, (interior ((fun x i ↦ x (κ i)) '' S)).Nonempty),
      (d : WithBot ℕ∞) := by rfl

theorem realDim_empty (m : ℕ) : realDim (∅ : Set (Fin m → ℝ)) = ⊥ := by
  simp [realDim]

theorem le_realDim_of_interior_nonempty {m d : ℕ} {S : Set (Fin m → ℝ)} (hd : d ≤ m)
    {κ : Fin d ↪ Fin m} (hκ : (interior ((fun x i ↦ x (κ i)) '' S)).Nonempty) :
    (d : WithBot ℕ∞) ≤ realDim S := by
  rw [realDim]
  exact le_iSup₂_of_le d hd (le_iSup_of_le ⟨κ, hκ⟩ le_rfl)

theorem realDim_le_of_forall_empty {m d : ℕ} {S : Set (Fin m → ℝ)}
    (hupper : ∀ k ≤ m, d < k →
      ∀ κ : Fin k ↪ Fin m, interior ((fun x i ↦ x (κ i)) '' S) = ∅) :
    realDim S ≤ (d : WithBot ℕ∞) := by
  rw [realDim]
  refine iSup₂_le fun k hk ↦ iSup_le fun ⟨κ, hκ⟩ ↦ ?_
  by_contra hlt
  push Not at hlt
  have hdk : d < k := by exact_mod_cast hlt
  have hempty := hupper k hk hdk κ
  rw [hempty] at hκ
  exact Set.not_nonempty_empty hκ

/-- A coordinate projection `π_κ : V → ℂ^d` is dominant if its image is Zariski dense in `ℂ^d`
(`tori.tex`, Definition in §2.4). -/
def IsDominantProj {n d : ℕ} (V : Set (Fin n → ℂ)) (κ : Fin d → Fin n) : Prop :=
  MvPolynomial.zariskiClosure ℂ (coordProj κ '' V) = Set.univ

theorem isDominantProj_def {n d : ℕ} (V : Set (Fin n → ℂ)) (κ : Fin d → Fin n) :
    IsDominantProj V κ = (MvPolynomial.zariskiClosure ℂ (coordProj κ '' V) = Set.univ) := by rfl

/-- Generic fiber degree `deg π` of a coordinate projection `κ : Fin d → Fin n` on `V`
(`tori.tex`, Definition in §2.4). -/
noncomputable def projDegree {n d : ℕ} (V : Set (Fin n → ℂ)) (κ : Fin d → Fin n) : ℕ :=
  affineProjDegree V κ

theorem projDegree_def {n d : ℕ} (V : Set (Fin n → ℂ)) (κ : Fin d → Fin n) :
    projDegree V κ = affineProjDegree V κ := by rfl

/-- A holomorphic function `f : U → ℂ` is algebraic if it satisfies a nonzero polynomial relation
`p(z, f(z)) = 0` on `U` (`tori.tex`, §2.5). -/
def IsAlgebraicHolomorphic {n : ℕ} (f : (Fin n → ℂ) → ℂ) (U : Set (Fin n → ℂ)) : Prop :=
  AnalyticOnNhd ℂ f U ∧
    ∃ p : MvPolynomial (Fin (n + 1)) ℂ,
      p ≠ 0 ∧ ∀ z ∈ U, MvPolynomial.eval (Fin.snoc z (f z)) p = 0

theorem isAlgebraicHolomorphic_def {n : ℕ} (f : (Fin n → ℂ) → ℂ) (U : Set (Fin n → ℂ)) :
    IsAlgebraicHolomorphic f U = (AnalyticOnNhd ℂ f U ∧
      ∃ p : MvPolynomial (Fin (n + 1)) ℂ,
        p ≠ 0 ∧ ∀ z ∈ U, MvPolynomial.eval (Fin.snoc z (f z)) p = 0) := by rfl

theorem IsAlgebraicHolomorphic.mono {n : ℕ} {f : (Fin n → ℂ) → ℂ} {U V : Set (Fin n → ℂ)}
    (hf : IsAlgebraicHolomorphic f U) (hVU : V ⊆ U) : IsAlgebraicHolomorphic f V :=
  ⟨hf.1.mono hVU, let ⟨p, hp0, hp⟩ := hf.2; ⟨p, hp0, fun z hz ↦ hp z (hVU hz)⟩⟩

theorem isAlgebraicHolomorphic_conjFn {n : ℕ} {f : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)}
    (hf : IsAlgebraicHolomorphic f U) :
    IsAlgebraicHolomorphic (conjFn f) (conjSet U) := by
  refine ⟨analyticOnNhd_conjFn hf.1, ?_⟩
  obtain ⟨p, hp0, hp⟩ := hf.2
  refine ⟨conjMvPoly p, conjMvPoly_ne_zero_iff.2 hp0, fun z hz ↦ ?_⟩
  rw [eval_conjMvPoly]
  have hsnoc : conjTuple (Fin.snoc z (conjFn f z)) = Fin.snoc (conjTuple z) (f (conjTuple z)) := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [conjFn_apply]
    · simp
  rw [hsnoc, hp (conjTuple z) (mem_conjSet_iff.1 hz), map_zero]

/-- A map `F : U → ℂ^m` is algebraic holomorphic if each coordinate function is algebraic
holomorphic on `U` (`tori.tex`, §2.5). -/
def IsAlgebraicMap {d m : ℕ} (F : (Fin d → ℂ) → (Fin m → ℂ)) (U : Set (Fin d → ℂ)) : Prop :=
  ∀ k : Fin m, IsAlgebraicHolomorphic (fun z ↦ F z k) U

theorem isAlgebraicMap_def {d m : ℕ} (F : (Fin d → ℂ) → (Fin m → ℂ)) (U : Set (Fin d → ℂ)) :
    IsAlgebraicMap F U = ∀ k : Fin m, IsAlgebraicHolomorphic (fun z ↦ F z k) U := by rfl

/-! ### Zariski Density of `𝕊₁^n` and Paper-Level Background Facts -/

/-- `𝕊₁` is infinite (`tori.tex`, Example in §2.2). -/
theorem infinite_unitCircle : unitCircle.Infinite :=
  MultiplicativeTorus.infinite_isRootOfUnity.mono fun _ hz ↦
    mem_unitCircle_iff.2 (MultiplicativeTorus.IsRootOfUnity.norm_eq_one hz)

/-- A polynomial in `ℂ[z_1,...,z_n]` vanishing on a Cartesian product of infinite sets
`∏ S_i` is identically zero (`tori.tex`, §2.2). -/
theorem eval_eq_zero_of_pi_infinite {n : ℕ} {S : Fin n → Set ℂ} (hS : ∀ i, (S i).Infinite)
    (p : MvPolynomial (Fin n) ℂ) (hp : ∀ z ∈ Set.pi Set.univ S, MvPolynomial.eval z p = 0) :
    p = 0 := by
  have hbot : MvPolynomial.vanishingIdeal ℂ (Set.pi Set.univ S) = ⊥ :=
    MvPolynomial.vanishingIdeal_pi_eq_bot (k := ℂ) (K := ℂ) (s := S) hS
  rw [← Ideal.mem_bot, ← hbot, MvPolynomial.mem_vanishingIdeal_iff]
  exact fun z hz ↦ hp z hz

/-- Example in §2.2: `𝕊₁^n` is Zariski dense in `ℂ^n` (`tori.tex`, §2.2). -/
theorem unitTorus_zariskiDense_univ (n : ℕ) :
    ZariskiDenseIn (unitTorus n) (Set.univ : Set (Fin n → ℂ)) := by
  rw [zariskiDenseIn_iff]
  refine ⟨Set.subset_univ _, fun p hp x _ ↦ ?_⟩
  have hp0 : p = 0 := eval_eq_zero_of_pi_infinite (fun _ ↦ infinite_unitCircle) p
    fun z hz ↦ hp z fun i ↦ hz i (Set.mem_univ i)
  simp [hp0]

/-- Fact 1.1 (Ihara–Serre–Tate; `tori.tex`, `fact: Ihare-Serre-Tate`). -/
theorem fact_iharaSerreTate {f : MvPolynomial (Fin 2) ℂ} (hf_irred : Irreducible f)
    (hf_inf : {p : Fin 2 → ℂ | (∀ k, MultiplicativeTorus.IsRootOfUnity (p k)) ∧
      MvPolynomial.eval p f = 0}.Infinite) :
    ∃ (m n : ℤ) (ζ : ℂ) (c : ℂˣ),
      MultiplicativeTorus.IsRootOfUnity ζ ∧
        (m ≠ 0 ∨ n ≠ 0) ∧
        f = (c : ℂ) • MultiplicativeTorus.clearedBinomial ![m, n] ζ := by
  obtain ⟨m, n, ζ, c, hζ, hmn, hf, -⟩ := MultiplicativeTorus.ihara_serre_tate hf_irred hf_inf
  exact ⟨m, n, ζ, c, hζ, hmn, hf⟩

/-- Fact 1.2 (Laurent's multiplicative Manin–Mumford theorem; `tori.tex`,
`fact: Manin-Mumford`). -/
theorem fact_maninMumford {n : ℕ} {V : Set (Fin n → ℂ)}
    (hV_closed : IsAlgebraicVariety V) (hV_irred : IsIrreducibleVariety V)
    (hV_dense : ZariskiDenseIn (V ∩ {z | ∀ k, MultiplicativeTorus.IsRootOfUnity (z k)}) V) :
    ∃ (r : ℕ) (a : Fin r → (Fin n → ℤ)) (ζ : Fin r → ℂ),
      (∀ i, MultiplicativeTorus.IsRootOfUnity (ζ i)) ∧
        V ∩ nonzeroTorus n = MultiplicativeTorus.torusCoset (Fin n) a ζ ∧
        V = MvPolynomial.zariskiClosure ℂ (MultiplicativeTorus.torusCoset (Fin n) a ζ) := by
  obtain ⟨r, a, ζ, hζ, hcos, hcl, -⟩ :=
    MultiplicativeTorus.laurent_maninMumford hV_closed hV_irred hV_dense.2
  exact ⟨r, a, ζ, hζ, hcos, hcl⟩

/-- Fact 2.9 (Algebraic maps parametrizing fibers of dominant coordinate projections; `tori.tex`,
`fact: alg maps`). -/
theorem fact_algMaps {n d : ℕ} {V : Set (Fin n → ℂ)} {κ : Fin d → Fin n}
    (hV_closed : IsAlgebraicVariety V) (hV_irr : IsIrreducibleVariety V)
    (hV_dim : complexDim V = (d : WithBot ℕ∞)) (hdom : IsDominantProj V κ) :
    ∃ W : Set (Fin d → ℂ),
      @IsClosed (Fin d → ℂ) (affineZariskiTopology ℂ (Fin d)) W ∧
      complexDim W < (d : WithBot ℕ∞) ∧
      ∀ (U : Set (Fin d → ℂ)), IsOpen U → SimplyConnectedSpace U → Disjoint U W →
        ∃ G : Fin (projDegree V κ) → (Fin d → ℂ) → (Fin n → ℂ),
          (∀ k, AnalyticOnNhd ℂ (G k) U) ∧
          (∀ k j, IsAlgebraicHolomorphic (fun z ↦ G k z j) U) ∧
          (∀ z ∈ U, Function.Injective (fun k ↦ G k z)) ∧
          (∀ z ∈ U, ∀ x : Fin n → ℂ, (x ∈ V ∧ coordProj κ x = z) ↔ ∃ k, G k z = x) := by
  obtain ⟨W, hW_cl, hW_dim, hbr⟩ :=
    exists_analyticOnNhd_branches_of_dominant_proj hV_closed hV_irr hV_dim hdom
  refine ⟨W, hW_cl, hW_dim, fun U hU_open hU_sc hUW ↦ ?_⟩
  obtain ⟨G, hG_an, hG_alg, hG_inj, hG_fib⟩ := hbr U hU_open hU_sc hUW
  refine ⟨G, hG_an, fun k j ↦ ⟨?_, hG_alg k j⟩, hG_inj, hG_fib⟩
  intro z hz
  exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) j).analyticAt
    (G k z)).comp (hG_an k z hz)

/-- Fact 2.9 specialized to the first `d` coordinates `Fin.castLE hd` (`tori.tex`, `fact: alg maps`
and Theorem 1.3). -/
theorem fact_algMaps_first {n d : ℕ} (hd : d ≤ n) {V : Set (Fin n → ℂ)}
    (hV_closed : IsAlgebraicVariety V) (hV_irr : IsIrreducibleVariety V)
    (hV_dim : complexDim V = (d : WithBot ℕ∞))
    (hdom : IsDominantProj V (Fin.castLE hd)) :
    ∃ W : Set (Fin d → ℂ),
      @IsClosed (Fin d → ℂ) (affineZariskiTopology ℂ (Fin d)) W ∧
      complexDim W < (d : WithBot ℕ∞) ∧
      ∀ (U : Set (Fin d → ℂ)), IsOpen U → SimplyConnectedSpace U → Disjoint U W →
        ∃ F : Fin (projDegree V (Fin.castLE hd)) → (Fin d → ℂ) → (Fin (n - d) → ℂ),
          (∀ k, IsAlgebraicMap (F k) U) ∧
          (∀ z ∈ U, Function.Injective (fun k ↦ F k z)) ∧
          (∀ z ∈ U, ∀ w : Fin (n - d) → ℂ,
            (fun j : Fin n ↦ (Fin.append z w) (j.cast (Nat.add_sub_of_le hd).symm)) ∈ V ↔
            ∃ k, F k z = w) := by
  obtain ⟨W, hW_cl, hW_dim, hbr⟩ :=
    exists_analyticOnNhd_branches_of_dominant_castLE hd hV_closed hV_irr hV_dim hdom
  refine ⟨W, hW_cl, hW_dim, fun U hU_open hU_sc hUW ↦ ?_⟩
  obtain ⟨F, hF_an, hF_alg, hF_inj, hF_fib⟩ := hbr U hU_open hU_sc hUW
  refine ⟨F, fun k l ↦ ⟨?_, hF_alg k l⟩, hF_inj, hF_fib⟩
  intro z hz
  exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n - d) ↦ ℂ) l).analyticAt
    (F k z)).comp (hF_an k z hz)

end Papers.arxiv_2409_12867

end
