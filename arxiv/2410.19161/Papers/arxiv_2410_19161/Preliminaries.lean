module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Falkowski, Carl-Fredrik Lidgren,
   "Conjugating by singular operators: On the boundedness of similarity transforms near singular
   points", arXiv:2410.19161v1, https://arxiv.org/abs/2410.19161. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_19161.Defs

/-!
# Algebraic Structure, Conjugation Transformation Laws, and the Kernel Criterion

This module formalizes Section 1.3 of Falkowski and Lidgren (`arXiv:2410.19161v1`), establishing
the vector-space and subalgebra structures of the pathwise and local sup-boundedness sets, the
left/right invertible multiplication transformation laws, and the operator kernel criterion under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2410.19161».frakSPwSubmodule`, `Papers.«arxiv-2410.19161».frakSCapSubmodule`:
  `ℂ`-submodule structures on `frakSPw φ u` and `frakSCap φ z`.
* `Papers.«arxiv-2410.19161».frakSPwSubalgebra`, `Papers.«arxiv-2410.19161».frakSCapSubalgebra`,
  `Papers.«arxiv-2410.19161».frakSIdPwSubalgebra`, `Papers.«arxiv-2410.19161».frakSIdCapSubalgebra`:
  `ℂ`-subalgebra structures when the modifier is a continuous algebra homomorphism (and in
  particular for `φ = id`).
* `Papers.«arxiv-2410.19161».frakSPw_mul_unit`, `Papers.«arxiv-2410.19161».frakSIdPw_unit_mul`,
  `Papers.«arxiv-2410.19161».frakSCap_mul_unit`, `Papers.«arxiv-2410.19161».frakSCup_mul_unit`,
  `Papers.«arxiv-2410.19161».frakSIdCap_unit_mul`, `Papers.«arxiv-2410.19161».frakSIdCup_unit_mul`:
  conjugation and invariance laws under multiplication by units.
* `Papers.«arxiv-2410.19161».not_ker_le_ker_comp_iff`,
  `Papers.«arxiv-2410.19161».frakNIdCup_eq_top_of_not_mapsTo_ker`,
  `Papers.«arxiv-2410.19161».frakNIdCap_eq_top_of_not_mapsTo_ker`: operator kernel blow-up
  criterion.
* `Papers.«arxiv-2410.19161».frakSKerSubalgebra`,
  `Papers.«arxiv-2410.19161».frakSIdCup_subset_frakSKer`,
  `Papers.«arxiv-2410.19161».frakSIdCap_subset_frakSIdCup`: subalgebra structure on `frakSKer Z`
  and fundamental chain of inclusions.

## Source correspondence

* `thm:local-algebra` (`conjugating-by-singular-operators-v11.tex`, lines 264–271):
  `frakSPwSubmodule`, `frakSCapSubmodule`, `frakSPwSubalgebra`, `frakSCapSubalgebra`,
  `frakSIdPwSubalgebra`, `frakSIdCapSubalgebra`.
* `thm:pathwise-hadamard-conjugation-law` (lines 283–286): `frakSPw_mul_unit`,
  `frakSIdPw_unit_mul`.
* `corollary:hadamard-conjugation-law` (lines 299–302): `frakSCap_mul_unit`, `frakSCup_mul_unit`,
  `frakSIdCap_mul_unit`, `frakSIdCup_mul_unit`, `frakSIdCap_unit_mul`, `frakSIdCup_unit_mul`.
* `prop:local-erik` (lines 317–324): `not_ker_le_ker_comp_iff`,
  `frakNIdCup_eq_top_of_not_mapsTo_ker`, `notMem_frakSIdCup_of_not_mapsTo_ker`,
  `frakNIdCup_le_frakNIdCap`, `frakNIdCap_eq_top_of_not_mapsTo_ker`,
  `notMem_frakSIdCap_of_not_mapsTo_ker`.
* `thm:kernel-invariant-algebra` (lines 350–357): `frakSKerSubalgebra`,
  `opScalar_subset_frakSIdCap`, `frakSIdCup_subset_frakSKer`, `frakSIdCap_subset_frakSIdCup`,
  `opScalar_subset_frakSIdCup`.

## Formalization notes

* In `prop:local-erik` (for `frakNCap`) and `thm:kernel-invariant-algebra`(b) (for the inclusion
  `frakSIdCap Z ⊆ frakSIdCup Z`), comparing the local infimum and local supremum over `{U ∈ B(X)ˣ |
  ‖U - Z‖ < r}` requires that every neighborhood of `Z` contain at least one invertible operator,
  i.e., `Z ∈ closure {U | IsUnit U}` (otherwise, as witnessed by the unilateral shift on `ℓ²(ℕ)` in
  `Errata.lean`, the supremum over the empty set is `0` while the infimum is `⊤`). All statements
  for `frakNIdCup` and `frakSIdCup Z ⊆ frakSKer Z` hold unconditionally, and the `frakNIdCap`
  comparison holds whenever `Z ∈ closure {U | IsUnit U}`.
-/

@[expose] public section

namespace Papers.arxiv_2410_19161

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

/-! ### Vector-Space and Subalgebra Structure -/

section Submodules

variable {V X : Type*} [NormedRing V] [NormedAlgebra ℂ V]
  [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The pathwise boundedness set `frakSPw φ u` as a `ℂ`-submodule of `V`. -/
def frakSPwSubmodule (φ : V →L[ℂ] X) (u : ℕ → Vˣ) : Submodule ℂ V where
  carrier := frakSPw φ u
  zero_mem' := by
    rw [mem_frakSPw_iff]
    exact ⟨0, Filter.Eventually.of_forall fun k ↦ by simp⟩
  add_mem' {a b} ha hb := by
    rw [mem_frakSPw_iff] at ha hb ⊢
    obtain ⟨Ma, hMa⟩ := ha
    obtain ⟨Mb, hMb⟩ := hb
    refine ⟨Ma + Mb, ?_⟩
    filter_upwards [hMa, hMb] with k hka hkb
    have hmul :
        (u k : V) * (a + b) * ↑(u k)⁻¹ =
          (u k : V) * a * ↑(u k)⁻¹ + (u k : V) * b * ↑(u k)⁻¹ := by
      rw [mul_add, add_mul]
    rw [hmul, map_add]
    exact (nnNorm_add_le _ _).trans (add_le_add hka hkb)
  smul_mem' c {a} ha := by
    rw [mem_frakSPw_iff] at ha ⊢
    obtain ⟨M, hM⟩ := ha
    refine ⟨‖c‖₊ * M, ?_⟩
    filter_upwards [hM] with k hk
    have hsmul : (u k : V) * (c • a) * ↑(u k)⁻¹ = c • ((u k : V) * a * ↑(u k)⁻¹) := by
      rw [mul_smul_comm, smul_mul_assoc]
    rw [hsmul, map_smul, nnNorm_smul]
    exact mul_le_mul' le_rfl hk

@[simp]
theorem coe_frakSPwSubmodule (φ : V →L[ℂ] X) (u : ℕ → Vˣ) :
    (frakSPwSubmodule φ u : Set V) = frakSPw φ u := rfl

@[simp]
theorem mem_frakSPwSubmodule (φ : V →L[ℂ] X) (u : ℕ → Vˣ) (a : V) :
    a ∈ frakSPwSubmodule φ u ↔ a ∈ frakSPw φ u := Iff.rfl

/-- The local sup-boundedness set `frakSCap φ z` as a `ℂ`-submodule of `V`. -/
def frakSCapSubmodule (φ : V →L[ℂ] X) (z : V) : Submodule ℂ V where
  carrier := frakSCap φ z
  zero_mem' := by
    rw [frakSCap_eq_biInter_frakSPw]
    exact Set.mem_iInter₂.mpr fun u _ ↦ (frakSPwSubmodule φ u).zero_mem
  add_mem' {a b} ha hb := by
    rw [frakSCap_eq_biInter_frakSPw] at ha hb ⊢
    exact Set.mem_iInter₂.mpr fun u hu ↦
      (frakSPwSubmodule φ u).add_mem (Set.mem_iInter₂.mp ha u hu) (Set.mem_iInter₂.mp hb u hu)
  smul_mem' c {a} ha := by
    rw [frakSCap_eq_biInter_frakSPw] at ha ⊢
    exact Set.mem_iInter₂.mpr fun u hu ↦
      (frakSPwSubmodule φ u).smul_mem c (Set.mem_iInter₂.mp ha u hu)

@[simp]
theorem coe_frakSCapSubmodule (φ : V →L[ℂ] X) (z : V) :
    (frakSCapSubmodule φ z : Set V) = frakSCap φ z := rfl

@[simp]
theorem mem_frakSCapSubmodule (φ : V →L[ℂ] X) (z a : V) :
    a ∈ frakSCapSubmodule φ z ↔ a ∈ frakSCap φ z := Iff.rfl

/-- The continuous pathwise boundedness set `frakSPwCont φ u` as a `ℂ`-submodule of `V`. -/
def frakSPwContSubmodule (φ : V →L[ℂ] X) (u : ℝ → V) : Submodule ℂ V where
  carrier := frakSPwCont φ u
  zero_mem' := by
    rw [mem_frakSPwCont_iff]
    exact ⟨0, Filter.Eventually.of_forall fun t ↦ by simp⟩
  add_mem' {a b} ha hb := by
    rw [mem_frakSPwCont_iff] at ha hb ⊢
    obtain ⟨Ma, hMa⟩ := ha
    obtain ⟨Mb, hMb⟩ := hb
    refine ⟨Ma + Mb, ?_⟩
    filter_upwards [hMa, hMb] with t hta htb
    have hmul :
        u t * (a + b) * Ring.inverse (u t) =
          u t * a * Ring.inverse (u t) + u t * b * Ring.inverse (u t) := by
      rw [mul_add, add_mul]
    rw [hmul, map_add]
    exact (nnNorm_add_le _ _).trans (add_le_add hta htb)
  smul_mem' c {a} ha := by
    rw [mem_frakSPwCont_iff] at ha ⊢
    obtain ⟨M, hM⟩ := ha
    refine ⟨‖c‖₊ * M, ?_⟩
    filter_upwards [hM] with t ht
    have hsmul : u t * (c • a) * Ring.inverse (u t) = c • (u t * a * Ring.inverse (u t)) := by
      rw [mul_smul_comm, smul_mul_assoc]
    rw [hsmul, map_smul, nnNorm_smul]
    exact mul_le_mul' le_rfl ht

@[simp]
theorem coe_frakSPwContSubmodule (φ : V →L[ℂ] X) (u : ℝ → V) :
    (frakSPwContSubmodule φ u : Set V) = frakSPwCont φ u := rfl

@[simp]
theorem mem_frakSPwContSubmodule (φ : V →L[ℂ] X) (u : ℝ → V) (a : V) :
    a ∈ frakSPwContSubmodule φ u ↔ a ∈ frakSPwCont φ u := Iff.rfl

end Submodules

section Subalgebras

variable {V W : Type*} [NormedRing V] [NormedAlgebra ℂ V] [NormedRing W] [NormedAlgebra ℂ W]

/-- Bundled continuous linear map associated to a continuous `ℂ`-algebra homomorphism `φ`. -/
def continuousLinearMapOfAlgHom (φ : V →ₐ[ℂ] W) (hφ : Continuous φ) : V →L[ℂ] W :=
  φ.toLinearMap.mkContinuousOfExistsBound
    (let ⟨C, _, hC⟩ := SemilinearMapClass.bound_of_continuous φ.toLinearMap hφ
     ⟨C, hC⟩)

@[simp]
theorem continuousLinearMapOfAlgHom_apply (φ : V →ₐ[ℂ] W) (hφ : Continuous φ) (a : V) :
    continuousLinearMapOfAlgHom φ hφ a = φ a := rfl

@[simp]
theorem continuousLinearMapOfAlgHom_id (h : Continuous (AlgHom.id ℂ V)) :
    continuousLinearMapOfAlgHom (AlgHom.id ℂ V) h = ContinuousLinearMap.id ℂ V := by
  ext a
  rfl

/-- For a continuous `ℂ`-algebra homomorphism `φ : V →ₐ[ℂ] W`, the pathwise boundedness set
`frakSPw (continuousLinearMapOfAlgHom φ hφ) u` forms a `ℂ`-subalgebra of `V`. -/
def frakSPwSubalgebra (φ : V →ₐ[ℂ] W) (hφ : Continuous φ) (u : ℕ → Vˣ) : Subalgebra ℂ V where
  carrier := frakSPw (continuousLinearMapOfAlgHom φ hφ) u
  mul_mem' {a b} ha hb := by
    rw [mem_frakSPw_iff] at ha hb ⊢
    obtain ⟨Ma, hMa⟩ := ha
    obtain ⟨Mb, hMb⟩ := hb
    refine ⟨Ma * Mb, ?_⟩
    filter_upwards [hMa, hMb] with k hka hkb
    have hconj :
        (u k : V) * (a * b) * ↑(u k)⁻¹ =
          ((u k : V) * a * ↑(u k)⁻¹) * ((u k : V) * b * ↑(u k)⁻¹) := by
      calc
        (u k : V) * (a * b) * ↑(u k)⁻¹
            = (u k : V) * a * (↑(u k)⁻¹ * (u k : V)) * b * ↑(u k)⁻¹ := by simp [mul_assoc]
        _ = ((u k : V) * a * ↑(u k)⁻¹) * ((u k : V) * b * ↑(u k)⁻¹) := by simp [mul_assoc]
    simp only [continuousLinearMapOfAlgHom_apply] at hka hkb ⊢
    rw [hconj, map_mul]
    exact (nnNorm_mul_le _ _).trans (mul_le_mul' hka hkb)
  one_mem' := by
    rw [mem_frakSPw_iff]
    refine ⟨‖(1 : W)‖₊, Filter.Eventually.of_forall fun k ↦ ?_⟩
    simp
  add_mem' {a b} ha hb :=
    (frakSPwSubmodule (continuousLinearMapOfAlgHom φ hφ) u).add_mem ha hb
  zero_mem' :=
    (frakSPwSubmodule (continuousLinearMapOfAlgHom φ hφ) u).zero_mem
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    refine (frakSPwSubmodule (continuousLinearMapOfAlgHom φ hφ) u).smul_mem c ?_
    rw [mem_frakSPwSubmodule, mem_frakSPw_iff]
    exact ⟨‖(1 : W)‖₊, Filter.Eventually.of_forall fun k ↦ by simp⟩

@[simp]
theorem coe_frakSPwSubalgebra (φ : V →ₐ[ℂ] W) (hφ : Continuous φ) (u : ℕ → Vˣ) :
    (frakSPwSubalgebra φ hφ u : Set V) = frakSPw (continuousLinearMapOfAlgHom φ hφ) u := rfl

@[simp]
theorem mem_frakSPwSubalgebra (φ : V →ₐ[ℂ] W) (hφ : Continuous φ) (u : ℕ → Vˣ) (a : V) :
    a ∈ frakSPwSubalgebra φ hφ u ↔ a ∈ frakSPw (continuousLinearMapOfAlgHom φ hφ) u := Iff.rfl

/-- For a continuous `ℂ`-algebra homomorphism `φ : V →ₐ[ℂ] W`, the local sup-boundedness set
`frakSCap (continuousLinearMapOfAlgHom φ hφ) z` forms a `ℂ`-subalgebra of `V`. -/
def frakSCapSubalgebra (φ : V →ₐ[ℂ] W) (hφ : Continuous φ) (z : V) : Subalgebra ℂ V where
  carrier := frakSCap (continuousLinearMapOfAlgHom φ hφ) z
  mul_mem' {a b} ha hb := by
    rw [frakSCap_eq_biInter_frakSPw] at ha hb ⊢
    exact Set.mem_iInter₂.mpr fun u hu ↦
      (frakSPwSubalgebra φ hφ u).mul_mem (Set.mem_iInter₂.mp ha u hu) (Set.mem_iInter₂.mp hb u hu)
  one_mem' := by
    rw [frakSCap_eq_biInter_frakSPw]
    exact Set.mem_iInter₂.mpr fun u _ ↦ (frakSPwSubalgebra φ hφ u).one_mem
  add_mem' {a b} ha hb :=
    (frakSCapSubmodule (continuousLinearMapOfAlgHom φ hφ) z).add_mem ha hb
  zero_mem' :=
    (frakSCapSubmodule (continuousLinearMapOfAlgHom φ hφ) z).zero_mem
  algebraMap_mem' c := by
    rw [frakSCap_eq_biInter_frakSPw]
    exact Set.mem_iInter₂.mpr fun u _ ↦ (frakSPwSubalgebra φ hφ u).algebraMap_mem c

@[simp]
theorem coe_frakSCapSubalgebra (φ : V →ₐ[ℂ] W) (hφ : Continuous φ) (z : V) :
    (frakSCapSubalgebra φ hφ z : Set V) = frakSCap (continuousLinearMapOfAlgHom φ hφ) z := rfl

@[simp]
theorem mem_frakSCapSubalgebra (φ : V →ₐ[ℂ] W) (hφ : Continuous φ) (z a : V) :
    a ∈ frakSCapSubalgebra φ hφ z ↔ a ∈ frakSCap (continuousLinearMapOfAlgHom φ hφ) z := Iff.rfl

/-- Unmodified pathwise boundedness set `frakSIdPw u` as a `ℂ`-subalgebra of `V`. -/
def frakSIdPwSubalgebra (u : ℕ → Vˣ) : Subalgebra ℂ V :=
  (frakSPwSubalgebra (AlgHom.id ℂ V) (show Continuous (AlgHom.id ℂ V) from continuous_id) u).copy
    (frakSIdPw u) (by simp)

@[simp]
theorem coe_frakSIdPwSubalgebra (u : ℕ → Vˣ) :
    (frakSIdPwSubalgebra u : Set V) = frakSIdPw u := rfl

@[simp]
theorem mem_frakSIdPwSubalgebra (u : ℕ → Vˣ) (a : V) :
    a ∈ frakSIdPwSubalgebra u ↔ a ∈ frakSIdPw u := Iff.rfl

/-- Unmodified local sup-boundedness set `frakSIdCap z` as a `ℂ`-subalgebra of `V`. -/
def frakSIdCapSubalgebra (z : V) : Subalgebra ℂ V :=
  (frakSCapSubalgebra (AlgHom.id ℂ V) (show Continuous (AlgHom.id ℂ V) from continuous_id) z).copy
    (frakSIdCap z) (by simp)

@[simp]
theorem coe_frakSIdCapSubalgebra (z : V) :
    (frakSIdCapSubalgebra z : Set V) = frakSIdCap z := rfl

@[simp]
theorem mem_frakSIdCapSubalgebra (z a : V) :
    a ∈ frakSIdCapSubalgebra z ↔ a ∈ frakSIdCap z := Iff.rfl

end Subalgebras

/-! ### Conjugation Laws Under Unit Multiplication -/

section ConjugationHelpers

variable {V : Type*} [NormedRing V]

private lemma mem_conj_image_iff (p : Vˣ) (S : Set V) (b : V) :
    b ∈ (fun a : V ↦ (↑p⁻¹ : V) * a * ↑p) '' S ↔ (p : V) * b * ↑p⁻¹ ∈ S := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    have h : (p : V) * ((↑p⁻¹ : V) * a * ↑p) * ↑p⁻¹ = a := by simp [mul_assoc]
    rwa [h]
  · intro hb
    refine ⟨(p : V) * b * ↑p⁻¹, hb, ?_⟩
    simp [mul_assoc]

private lemma tendsto_units_mul_iff (z : V) (p : Vˣ) (v : ℕ → Vˣ) :
    Filter.Tendsto (fun k ↦ ((v k * p : Vˣ) : V)) Filter.atTop (𝓝 (z * ↑p)) ↔
      Filter.Tendsto (fun k ↦ (v k : V)) Filter.atTop (𝓝 z) := by
  constructor
  · intro hv
    have hmul := hv.mul_const (↑p⁻¹ : V)
    simpa [Units.val_mul, mul_assoc] using hmul
  · intro hv
    have hmul := hv.mul_const (p : V)
    simpa [Units.val_mul] using hmul

private lemma tendsto_unit_mul_iff (z : V) (p : Vˣ) (v : ℕ → Vˣ) :
    Filter.Tendsto (fun k ↦ ((p * v k : Vˣ) : V)) Filter.atTop (𝓝 ((p : V) * z)) ↔
      Filter.Tendsto (fun k ↦ (v k : V)) Filter.atTop (𝓝 z) := by
  constructor
  · intro hv
    have hmul := hv.const_mul (↑p⁻¹ : V)
    simpa [Units.val_mul, ← mul_assoc] using hmul
  · intro hv
    have hmul := hv.const_mul (p : V)
    simpa [Units.val_mul] using hmul

end ConjugationHelpers

section ConjugationLaws

variable {V X : Type*} [NormedRing V] [NormedAlgebra ℂ V]
  [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Right-multiplying a unit sequence `u` by `p : Vˣ` conjugates the pathwise boundedness set
`frakSPw φ u` by `p⁻¹ * · * p`. -/
theorem frakSPw_mul_unit (φ : V →L[ℂ] X) (u : ℕ → Vˣ) (p : Vˣ) :
    frakSPw φ (fun k ↦ u k * p) = (fun a ↦ (↑p⁻¹ : V) * a * ↑p) '' frakSPw φ u := by
  ext b
  rw [mem_conj_image_iff, mem_frakSPw_iff, mem_frakSPw_iff]
  have hconj : ∀ k : ℕ,
      (↑(u k * p) : V) * b * ↑(u k * p)⁻¹ = (u k : V) * ((p : V) * b * ↑p⁻¹) * ↑(u k)⁻¹ := by
    intro k
    simp [Units.val_mul, mul_inv_rev, mul_assoc]
  simp only [hconj]

/-- Left-multiplying a unit sequence `u` by `p : Vˣ` leaves the unmodified pathwise boundedness
set `frakSIdPw u` invariant. -/
theorem frakSIdPw_unit_mul (u : ℕ → Vˣ) (p : Vˣ) :
    frakSIdPw (fun k ↦ p * u k) = frakSIdPw u := by
  ext a
  rw [mem_frakSIdPw_iff, mem_frakSIdPw_iff]
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨‖(↑p⁻¹ : V)‖₊ * M * ‖(p : V)‖₊, ?_⟩
    filter_upwards [hM] with k hk
    have hid :
        (u k : V) * a * ↑(u k)⁻¹ =
          (↑p⁻¹ : V) * ((↑(p * u k) : V) * a * ↑(p * u k)⁻¹) * ↑p := by
      simp [Units.val_mul, mul_inv_rev, mul_assoc]
    rw [hid]
    calc
      ‖(↑p⁻¹ : V) * ((↑(p * u k) : V) * a * ↑(p * u k)⁻¹) * ↑p‖₊
          ≤ ‖(↑p⁻¹ : V) * ((↑(p * u k) : V) * a * ↑(p * u k)⁻¹)‖₊ * ‖(p : V)‖₊ :=
        nnNorm_mul_le _ _
      _ ≤ ‖(↑p⁻¹ : V)‖₊ * ‖(↑(p * u k) : V) * a * ↑(p * u k)⁻¹‖₊ * ‖(p : V)‖₊ :=
        mul_le_mul' (nnNorm_mul_le _ _) le_rfl
      _ ≤ ‖(↑p⁻¹ : V)‖₊ * M * ‖(p : V)‖₊ :=
        mul_le_mul' (mul_le_mul' le_rfl hk) le_rfl
  · rintro ⟨M, hM⟩
    refine ⟨‖(p : V)‖₊ * M * ‖(↑p⁻¹ : V)‖₊, ?_⟩
    filter_upwards [hM] with k hk
    have hid :
        (↑(p * u k) : V) * a * ↑(p * u k)⁻¹ =
          (p : V) * ((u k : V) * a * ↑(u k)⁻¹) * ↑p⁻¹ := by
      simp [Units.val_mul, mul_inv_rev, mul_assoc]
    rw [hid]
    calc
      ‖(p : V) * ((u k : V) * a * ↑(u k)⁻¹) * ↑p⁻¹‖₊
          ≤ ‖(p : V) * ((u k : V) * a * ↑(u k)⁻¹)‖₊ * ‖(↑p⁻¹ : V)‖₊ :=
        nnNorm_mul_le _ _
      _ ≤ ‖(p : V)‖₊ * ‖(u k : V) * a * ↑(u k)⁻¹‖₊ * ‖(↑p⁻¹ : V)‖₊ :=
        mul_le_mul' (nnNorm_mul_le _ _) le_rfl
      _ ≤ ‖(p : V)‖₊ * M * ‖(↑p⁻¹ : V)‖₊ :=
        mul_le_mul' (mul_le_mul' le_rfl hk) le_rfl

/-- Right-multiplication conjugation law for `frakSCap`: `frakSCap φ (z * p) = p⁻¹ * frakSCap φ z *
p`. -/
theorem frakSCap_mul_unit (φ : V →L[ℂ] X) (z : V) (p : Vˣ) :
    frakSCap φ (z * ↑p) = (fun a ↦ (↑p⁻¹ : V) * a * ↑p) '' frakSCap φ z := by
  ext b
  rw [mem_conj_image_iff, frakSCap_eq_biInter_frakSPw, frakSCap_eq_biInter_frakSPw]
  simp only [Set.mem_iInter]
  constructor
  · intro hb u hu
    have hmem := hb (fun k ↦ u k * p) ((tendsto_units_mul_iff z p u).mpr hu)
    rwa [frakSPw_mul_unit, mem_conj_image_iff] at hmem
  · intro hb v hv
    let u : ℕ → Vˣ := fun k ↦ v k * p⁻¹
    have hv_eq : v = fun k ↦ u k * p := by
      ext k
      simp [u]
    have hu : Filter.Tendsto (fun k ↦ (u k : V)) Filter.atTop (𝓝 z) := by
      rw [← tendsto_units_mul_iff z p u]
      rwa [hv_eq] at hv
    rw [hv_eq, frakSPw_mul_unit, mem_conj_image_iff]
    exact hb u hu

/-- Right-multiplication conjugation law for `frakSCup`: `frakSCup φ (z * p) = p⁻¹ * frakSCup φ z *
p`. -/
theorem frakSCup_mul_unit (φ : V →L[ℂ] X) (z : V) (p : Vˣ) :
    frakSCup φ (z * ↑p) = (fun a ↦ (↑p⁻¹ : V) * a * ↑p) '' frakSCup φ z := by
  ext b
  rw [mem_conj_image_iff, frakSCup_eq_biUnion_frakSPw, frakSCup_eq_biUnion_frakSPw]
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨v, hv, hmem⟩
    let u : ℕ → Vˣ := fun k ↦ v k * p⁻¹
    have hv_eq : v = fun k ↦ u k * p := by
      ext k
      simp [u]
    have hu : Filter.Tendsto (fun k ↦ (u k : V)) Filter.atTop (𝓝 z) := by
      rw [← tendsto_units_mul_iff z p u]
      rwa [hv_eq] at hv
    rw [hv_eq, frakSPw_mul_unit, mem_conj_image_iff] at hmem
    exact ⟨u, hu, hmem⟩
  · rintro ⟨u, hu, hmem⟩
    refine ⟨fun k ↦ u k * p, (tendsto_units_mul_iff z p u).mpr hu, ?_⟩
    rwa [frakSPw_mul_unit, mem_conj_image_iff]

/-- Unmodified right-multiplication conjugation law for `frakSIdCap`. -/
theorem frakSIdCap_mul_unit (z : V) (p : Vˣ) :
    frakSIdCap (z * ↑p) = (fun a ↦ (↑p⁻¹ : V) * a * ↑p) '' frakSIdCap z :=
  frakSCap_mul_unit (.id ℂ V) z p

/-- Unmodified right-multiplication conjugation law for `frakSIdCup`. -/
theorem frakSIdCup_mul_unit (z : V) (p : Vˣ) :
    frakSIdCup (z * ↑p) = (fun a ↦ (↑p⁻¹ : V) * a * ↑p) '' frakSIdCup z :=
  frakSCup_mul_unit (.id ℂ V) z p

/-- Left-multiplying `z` by a unit `p : Vˣ` leaves `frakSIdCap` invariant. -/
theorem frakSIdCap_unit_mul (z : V) (p : Vˣ) :
    frakSIdCap ((p : V) * z) = frakSIdCap z := by
  ext a
  rw [frakSIdCap_def, frakSCap_eq_biInter_frakSPw, frakSIdCap_def, frakSCap_eq_biInter_frakSPw]
  simp only [frakSPw_id, Set.mem_iInter]
  constructor
  · intro ha u hu
    have hmem := ha (fun k ↦ p * u k) ((tendsto_unit_mul_iff z p u).mpr hu)
    rwa [frakSIdPw_unit_mul] at hmem
  · intro ha v hv
    let u : ℕ → Vˣ := fun k ↦ p⁻¹ * v k
    have hv_eq : v = fun k ↦ p * u k := by
      ext k
      simp [u]
    have hu : Filter.Tendsto (fun k ↦ (u k : V)) Filter.atTop (𝓝 z) := by
      rw [← tendsto_unit_mul_iff z p u]
      rwa [hv_eq] at hv
    rw [hv_eq, frakSIdPw_unit_mul]
    exact ha u hu

/-- Left-multiplying `z` by a unit `p : Vˣ` leaves `frakSIdCup` invariant. -/
theorem frakSIdCup_unit_mul (z : V) (p : Vˣ) :
    frakSIdCup ((p : V) * z) = frakSIdCup z := by
  ext a
  rw [frakSIdCup_def, frakSCup_eq_biUnion_frakSPw, frakSIdCup_def, frakSCup_eq_biUnion_frakSPw]
  simp only [frakSPw_id, Set.mem_iUnion]
  constructor
  · rintro ⟨v, hv, hmem⟩
    let u : ℕ → Vˣ := fun k ↦ p⁻¹ * v k
    have hv_eq : v = fun k ↦ p * u k := by
      ext k
      simp [u]
    have hu : Filter.Tendsto (fun k ↦ (u k : V)) Filter.atTop (𝓝 z) := by
      rw [← tendsto_unit_mul_iff z p u]
      rwa [hv_eq] at hv
    rw [hv_eq, frakSIdPw_unit_mul] at hmem
    exact ⟨u, hu, hmem⟩
  · rintro ⟨u, hu, hmem⟩
    refine ⟨fun k ↦ p * u k, (tendsto_unit_mul_iff z p u).mpr hu, ?_⟩
    rwa [frakSIdPw_unit_mul]

/-- Whenever `z` belongs to the closure of the invertible elements `Vˣ`, the local infimum
functional `frakNCup φ a z` is bounded above by the local supremum functional `frakNCap φ a z`. -/
theorem frakNCup_le_frakNCap (φ : V →L[ℂ] X) (a : V) {z : V}
    (hz : z ∈ closure {u : V | IsUnit u}) :
    frakNCup φ a z ≤ frakNCap φ a z := by
  rw [frakNCup_def, frakNCap_def]
  refine Filter.limsup_le_limsup ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  obtain ⟨y, hy_unit, hy_dist⟩ := Metric.mem_closure_iff.mp hz r hr
  let u₀ : Vˣ := hy_unit.unit
  have hu₀ : ‖(u₀ : V) - z‖ < r := by
    rw [IsUnit.unit_spec hy_unit, ← dist_eq_norm, dist_comm]
    exact hy_dist
  exact (iInf_le_of_le u₀ (iInf_le_of_le hu₀ le_rfl)).trans
    (le_iSup_of_le u₀ (le_iSup_of_le hu₀ le_rfl))

/-- Whenever `z` belongs to the closure of the invertible elements `Vˣ`, every sup-bounded element
is inf-bounded: `frakSCap φ z ⊆ frakSCup φ z`. -/
theorem frakSCap_subset_frakSCup (φ : V →L[ℂ] X) {z : V}
    (hz : z ∈ closure {u : V | IsUnit u}) :
    frakSCap φ z ⊆ frakSCup φ z :=
  fun a ha ↦ (frakNCup_le_frakNCap φ a hz).trans_lt ha

/-- Scalar multiples of the identity element `1 : V` are sup-bounded at every `z : V`. -/
theorem scalar_subset_frakSIdCap (z : V) :
    Set.range (fun c : ℂ ↦ c • (1 : V)) ⊆ frakSIdCap z := by
  rintro _ ⟨c, rfl⟩
  rw [mem_frakSIdCap_iff, frakNIdCap_lt_top_iff]
  refine ⟨1, zero_lt_one, ‖c • (1 : V)‖₊, fun u _ ↦ ?_⟩
  have hcomm : (u : V) * (c • (1 : V)) * ↑u⁻¹ = c • (1 : V) := by
    rw [mul_smul_comm, smul_mul_assoc, mul_one, Units.mul_inv]
  rw [hcomm]

end ConjugationLaws

/-! ### The Kernel Criterion and Invariant-Kernel Algebra -/

section KernelCriterion

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- `ker Z` is contained in `ker (Z.comp A)` if and only if `A` maps `ker Z` into `ker Z`. -/
theorem ker_le_ker_comp_iff (A Z : X →L[ℂ] X) :
    LinearMap.ker (Z : X →ₗ[ℂ] X) ≤ LinearMap.ker ((Z.comp A : X →L[ℂ] X) : X →ₗ[ℂ] X) ↔
      Set.MapsTo A (LinearMap.ker (Z : X →ₗ[ℂ] X)) (LinearMap.ker (Z : X →ₗ[ℂ] X)) := by
  constructor
  · intro h x hx
    exact h hx
  · intro h x hx
    exact h hx

/-- Negated equivalence between `ker Z ≤ ker (Z.comp A)` and `MapsTo A (ker Z) (ker Z)`. -/
theorem not_ker_le_ker_comp_iff (A Z : X →L[ℂ] X) :
    ¬ LinearMap.ker (Z : X →ₗ[ℂ] X) ≤ LinearMap.ker ((Z.comp A : X →L[ℂ] X) : X →ₗ[ℂ] X) ↔
      ¬ Set.MapsTo A (LinearMap.ker (Z : X →ₗ[ℂ] X)) (LinearMap.ker (Z : X →ₗ[ℂ] X)) :=
  not_congr (ker_le_ker_comp_iff A Z)

/-- Unconditional operator kernel criterion: if `A` fails to map `ker Z` into `ker Z`, then
`frakNIdCup A Z = ⊤`. -/
theorem frakNIdCup_eq_top_of_not_mapsTo_ker {A Z : X →L[ℂ] X}
    (hA : ¬ Set.MapsTo A (LinearMap.ker (Z : X →ₗ[ℂ] X)) (LinearMap.ker (Z : X →ₗ[ℂ] X))) :
    frakNIdCup A Z = ⊤ := by
  by_contra hne
  have hlt : frakNIdCup A Z < ⊤ := lt_top_iff_ne_top.mpr hne
  rw [frakNIdCup_lt_top_iff] at hlt
  obtain ⟨M, hM⟩ := hlt
  have hex : ∃ x : X, Z x = 0 ∧ Z (A x) ≠ 0 := by
    simpa [Set.MapsTo, LinearMap.mem_ker] using hA
  obtain ⟨x, hZx, hZAx⟩ := hex
  have hx_ne : x ≠ 0 := by
    rintro rfl
    exact hZAx (by simp)
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
  have hZAx_pos : 0 < ‖Z (A x)‖ := norm_pos_iff.mpr hZAx
  let r₁ : ℝ := ‖Z (A x)‖ / (2 * (‖A x‖ + 1))
  let r₂ : ℝ := ‖Z (A x)‖ / (2 * (((M : ℝ) + 1) * ‖x‖))
  let r : ℝ := min r₁ r₂
  have hr₁_pos : 0 < r₁ := by positivity
  have hr₂_pos : 0 < r₂ := by positivity
  have hr_pos : 0 < r := lt_min hr₁_pos hr₂_pos
  obtain ⟨U, hU_dist, hU_bound⟩ := hM r hr_pos
  have hU_bound' : ‖(U : X →L[ℂ] X) * A * ↑U⁻¹‖ ≤ (M : ℝ) := by
    exact_mod_cast hU_bound
  have hlow : ‖Z (A x)‖ / 2 < ‖(U : X →L[ℂ] X) (A x)‖ := by
    have hdiff : Z (A x) = (U : X →L[ℂ] X) (A x) - ((U : X →L[ℂ] X) - Z) (A x) := by
      simp
    have htri : ‖Z (A x)‖ ≤ ‖(U : X →L[ℂ] X) (A x)‖ + ‖((U : X →L[ℂ] X) - Z) (A x)‖ := by
      rw [hdiff]
      exact norm_sub_le _ _
    have herr : ‖((U : X →L[ℂ] X) - Z) (A x)‖ < ‖Z (A x)‖ / 2 := by
      calc
        ‖((U : X →L[ℂ] X) - Z) (A x)‖
            ≤ ‖(U : X →L[ℂ] X) - Z‖ * ‖A x‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖(U : X →L[ℂ] X) - Z‖ * (‖A x‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
        _ < r * (‖A x‖ + 1) :=
          mul_lt_mul_of_pos_right hU_dist (by positivity)
        _ ≤ r₁ * (‖A x‖ + 1) :=
          mul_le_mul_of_nonneg_right (min_le_left r₁ r₂) (by positivity)
        _ = ‖Z (A x)‖ / 2 := by
          dsimp [r₁]
          field_simp
    linarith
  have hhigh : ‖(U : X →L[ℂ] X) (A x)‖ < ‖Z (A x)‖ / 2 := by
    have hinv_Ux : (↑U⁻¹ : X →L[ℂ] X) ((U : X →L[ℂ] X) x) = x := by
      change ((↑U⁻¹ * (U : X →L[ℂ] X)) : X →L[ℂ] X) x = x
      rw [Units.inv_mul]
      rfl
    have hconj_x :
        ((U : X →L[ℂ] X) * A * ↑U⁻¹) ((U : X →L[ℂ] X) x) = (U : X →L[ℂ] X) (A x) := by
      change (U : X →L[ℂ] X) (A ((↑U⁻¹ : X →L[ℂ] X) ((U : X →L[ℂ] X) x))) =
        (U : X →L[ℂ] X) (A x)
      rw [hinv_Ux]
    have hUx_eq : (U : X →L[ℂ] X) x = ((U : X →L[ℂ] X) - Z) x := by
      simp [hZx]
    have hUx_norm : ‖(U : X →L[ℂ] X) x‖ < r * ‖x‖ := by
      rw [hUx_eq]
      calc
        ‖((U : X →L[ℂ] X) - Z) x‖ ≤ ‖(U : X →L[ℂ] X) - Z‖ * ‖x‖ :=
          ContinuousLinearMap.le_opNorm _ _
        _ < r * ‖x‖ := mul_lt_mul_of_pos_right hU_dist hx_pos
    calc
      ‖(U : X →L[ℂ] X) (A x)‖
          = ‖((U : X →L[ℂ] X) * A * ↑U⁻¹) ((U : X →L[ℂ] X) x)‖ := by rw [hconj_x]
      _ ≤ ‖(U : X →L[ℂ] X) * A * ↑U⁻¹‖ * ‖(U : X →L[ℂ] X) x‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ (M : ℝ) * (r * ‖x‖) :=
        mul_le_mul hU_bound' hUx_norm.le (norm_nonneg _) (NNReal.coe_nonneg M)
      _ < ((M : ℝ) + 1) * (r * ‖x‖) :=
        mul_lt_mul_of_pos_right (lt_add_one (M : ℝ)) (mul_pos hr_pos hx_pos)
      _ ≤ ((M : ℝ) + 1) * (r₂ * ‖x‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (min_le_right r₁ r₂) hx_pos.le) (by positivity)
      _ = ‖Z (A x)‖ / 2 := by
        dsimp [r₂]
        field_simp
  exact lt_irrefl _ (hlow.trans hhigh)

/-- If `A` does not preserve `ker Z`, then `A ∉ frakSIdCup Z`. -/
theorem notMem_frakSIdCup_of_not_mapsTo_ker {A Z : X →L[ℂ] X}
    (hA : ¬ Set.MapsTo A (LinearMap.ker (Z : X →ₗ[ℂ] X)) (LinearMap.ker (Z : X →ₗ[ℂ] X))) :
    A ∉ frakSIdCup Z := by
  rw [mem_frakSIdCup_iff, frakNIdCup_eq_top_of_not_mapsTo_ker hA]
  exact lt_irrefl ⊤

/-- When `Z` lies in the closure of invertible operators on `X`, `frakNIdCup A Z ≤ frakNIdCap A
Z`. -/
theorem frakNIdCup_le_frakNIdCap (A : X →L[ℂ] X) {Z : X →L[ℂ] X}
    (hZ : Z ∈ closure {U : X →L[ℂ] X | IsUnit U}) :
    frakNIdCup A Z ≤ frakNIdCap A Z :=
  frakNCup_le_frakNCap (.id ℂ (X →L[ℂ] X)) A hZ

/-- When `Z` lies in the closure of invertible operators on `X` and `A` fails to preserve `ker Z`,
`frakNIdCap A Z = ⊤`. -/
theorem frakNIdCap_eq_top_of_not_mapsTo_ker {A Z : X →L[ℂ] X}
    (hZ : Z ∈ closure {U : X →L[ℂ] X | IsUnit U})
    (hA : ¬ Set.MapsTo A (LinearMap.ker (Z : X →ₗ[ℂ] X)) (LinearMap.ker (Z : X →ₗ[ℂ] X))) :
    frakNIdCap A Z = ⊤ := by
  refine top_unique ?_
  rw [← frakNIdCup_eq_top_of_not_mapsTo_ker hA]
  exact frakNIdCup_le_frakNIdCap A hZ

/-- When `Z` lies in the closure of invertible operators on `X` and `A` fails to preserve `ker Z`,
`A ∉ frakSIdCap Z`. -/
theorem notMem_frakSIdCap_of_not_mapsTo_ker {A Z : X →L[ℂ] X}
    (hZ : Z ∈ closure {U : X →L[ℂ] X | IsUnit U})
    (hA : ¬ Set.MapsTo A (LinearMap.ker (Z : X →ₗ[ℂ] X)) (LinearMap.ker (Z : X →ₗ[ℂ] X))) :
    A ∉ frakSIdCap Z := by
  rw [mem_frakSIdCap_iff, frakNIdCap_eq_top_of_not_mapsTo_ker hZ hA]
  exact lt_irrefl ⊤

/-- The set `frakSKer Z` of bounded operators preserving `ker Z` forms a `ℂ`-subalgebra of
`X →L[ℂ] X`. -/
def frakSKerSubalgebra (Z : X →L[ℂ] X) : Subalgebra ℂ (X →L[ℂ] X) where
  carrier := frakSKer Z
  mul_mem' {A B} hA hB x hx := hA (hB hx)
  one_mem' _ hx := hx
  add_mem' {A B} hA hB x hx := (LinearMap.ker (Z : X →ₗ[ℂ] X)).add_mem (hA hx) (hB hx)
  zero_mem' _ _ := (LinearMap.ker (Z : X →ₗ[ℂ] X)).zero_mem
  algebraMap_mem' c x hx := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (LinearMap.ker (Z : X →ₗ[ℂ] X)).smul_mem c hx

@[simp]
theorem coe_frakSKerSubalgebra (Z : X →L[ℂ] X) :
    (frakSKerSubalgebra Z : Set (X →L[ℂ] X)) = frakSKer Z := rfl

@[simp]
theorem mem_frakSKerSubalgebra (Z A : X →L[ℂ] X) :
    A ∈ frakSKerSubalgebra Z ↔ A ∈ frakSKer Z := Iff.rfl

/-- Scalar multiples of `1 : X →L[ℂ] X` are unconditionally contained in `frakSIdCap Z`. -/
theorem opScalar_subset_frakSIdCap (Z : X →L[ℂ] X) :
    Set.range (fun c : ℂ ↦ c • (1 : X →L[ℂ] X)) ⊆ frakSIdCap Z :=
  scalar_subset_frakSIdCap Z

/-- Every operator inf-bounded at `Z` preserves `ker Z`: `frakSIdCup Z ⊆ frakSKer Z`. -/
theorem frakSIdCup_subset_frakSKer (Z : X →L[ℂ] X) :
    frakSIdCup Z ⊆ frakSKer Z := by
  intro A hA
  rw [mem_frakSKer_iff]
  by_contra hnot
  exact notMem_frakSIdCup_of_not_mapsTo_ker hnot hA

/-- When `Z` lies in the closure of invertible operators on `X`, `frakSIdCap Z ⊆ frakSIdCup Z`. -/
theorem frakSIdCap_subset_frakSIdCup {Z : X →L[ℂ] X}
    (hZ : Z ∈ closure {U : X →L[ℂ] X | IsUnit U}) :
    frakSIdCap Z ⊆ frakSIdCup Z :=
  frakSCap_subset_frakSCup (.id ℂ (X →L[ℂ] X)) hZ

/-- When `Z` lies in the closure of invertible operators on `X`, scalar multiples of the identity
are contained in `frakSIdCup Z`. -/
theorem opScalar_subset_frakSIdCup {Z : X →L[ℂ] X}
    (hZ : Z ∈ closure {U : X →L[ℂ] X | IsUnit U}) :
    Set.range (fun c : ℂ ↦ c • (1 : X →L[ℂ] X)) ⊆ frakSIdCup Z :=
  (opScalar_subset_frakSIdCap Z).trans (frakSIdCap_subset_frakSIdCup hZ)

end KernelCriterion

end

end Papers.arxiv_2410_19161
