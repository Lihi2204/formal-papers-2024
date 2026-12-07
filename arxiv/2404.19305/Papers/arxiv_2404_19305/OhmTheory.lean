module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinz-Jürgen Schmidt, "Species of structure
   and physical dimensions", arXiv:2404.19305 (v3), https://arxiv.org/abs/2404.19305v3. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_19305.PositiveRanges
import Mathlib.Tactic.Linarith

/-!
# Ohm's Law and Derived Resistance Space

This module formalizes Section 2 (`sec:Ohm`) of Schmidt's *Species of structure and physical
dimensions* under standard Lean axioms: monotone linear maps between one-dimensional positive rays
of voltages and currents, the canonical identification `(I →ₗ[ℝ] U) ≃ₗ[ℝ] U ⊗[ℝ] Dual ℝ I`,
the axiomatic theory `TO` of electrical resistors (`OhmTheory`), uniqueness and bijectivity of the
derived resistance map `resistanceMap`, electrical resistance units `ohmUnit`, and a concrete
non-vacuous model `canonicalOhmTheory`.

## Main declarations

* `Papers.arxiv_2404_19305.IsMonotoneLinearMap`: predicate stating that a linear map sends the
  positive current ray onto the positive voltage ray.
* `Papers.arxiv_2404_19305.linEquivTensorDual`: canonical linear equivalence
  `(I →ₗ[ℝ] U) ≃ₗ[ℝ] (U ⊗[ℝ] Module.Dual ℝ I)` whose inverse maps `u ⊗ₜ ι` to `fun i ↦ ι i • u`.
* `Papers.arxiv_2404_19305.tmul_scale_inv`,
  `Papers.arxiv_2404_19305.linEquivTensorDual_monotone_iff`, and
  `Papers.arxiv_2404_19305.linEquivTensorDual_eq_tmul_dualInv`: scaling invariance of pure
  tensors, identification of monotone maps with `tensorPos PU (dualPos PI)`, and the slope
  formula from a single measurement pair.
* `Papers.arxiv_2404_19305.OhmTheory`: axiomatic structure for Ohm's theory `TO` encoding
  resistors `Resistors`, positive rays `PU` and `PI`, the measurement relation `gamma`, `Axiom1`,
  and `Axiom2`.
* `Papers.arxiv_2404_19305.OhmTheory.ohmSlope`,
  `Papers.arxiv_2404_19305.OhmTheory.resistanceMap`, and
  `Papers.arxiv_2404_19305.OhmTheory.resistanceMap_bijective`: unique slope, the bijective
  resistance map `Resistors → (U ⊗[ℝ] Dual ℝ I)_{>0}`, and the measurement equivalence.
* `Papers.arxiv_2404_19305.ohmUnit` and `Papers.arxiv_2404_19305.canonicalOhmTheory`:
  derived unit `Volt ⊗ Ampère⁻¹` and non-vacuous model inhabitation on `(ℝ, ℝ, PosReal)`.

## Source correspondence

* `SSPDRevision.tex` (`arXiv:2404.19305v3`), Section `sec:Ohm` (lines 328–457) and Figure
  `FIGOHM` (lines 337–343): measurement relation `Gamma`, `Axiom1` (`A11`), `Axiom2` (`axiom2`),
  resistance map `resmp`, and product unit `Ohm = Volt ⊗ Ampère⁻¹`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_19305

open Module TensorProduct FiniteDimensional

private theorem eq_of_apply_ne_zero {I U : Type*} [AddCommGroup I] [Module ℝ I]
    [AddCommGroup U] [Module ℝ U] (hdim : Module.finrank ℝ I = 1) {e : I} (he : e ≠ 0)
    {m₁ m₂ : I →ₗ[ℝ] U} (hm : m₁ e = m₂ e) : m₁ = m₂ := by
  ext i
  have hi := (coordOfNonzero_smul_gen hdim he i).symm
  calc
    m₁ i = m₁ (coordOfNonzero hdim he i • e) := congrArg m₁ hi
    _ = coordOfNonzero hdim he i • m₁ e := map_smul m₁ _ e
    _ = coordOfNonzero hdim he i • m₂ e := by rw [hm]
    _ = m₂ (coordOfNonzero hdim he i • e) := (map_smul m₂ _ e).symm
    _ = m₂ i := congrArg m₂ hi.symm

/-! ### Monotone linear maps and tensor-dual identification -/

/-- A linear map `m : I →ₗ[ℝ] U` is monotone with respect to positive rays `PU ⊆ U` and `PI ⊆ I`
if it maps `PI` onto `PU`. -/
def IsMonotoneLinearMap {U I : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup I]
    [Module ℝ I] (PU : Set U) (PI : Set I) (m : I →ₗ[ℝ] U) : Prop :=
  Set.image m PI = PU

/-- Definitional unfolding lemma for `IsMonotoneLinearMap`. -/
theorem isMonotoneLinearMap_def {U I : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup I]
    [Module ℝ I] (PU : Set U) (PI : Set I) (m : I →ₗ[ℝ] U) :
    IsMonotoneLinearMap PU PI m = (Set.image m PI = PU) := by
  unfold IsMonotoneLinearMap
  rfl

/-- Characterization of `IsMonotoneLinearMap` in terms of image equality. -/
theorem isMonotoneLinearMap_iff {U I : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup I]
    [Module ℝ I] (PU : Set U) (PI : Set I) (m : I →ₗ[ℝ] U) :
    IsMonotoneLinearMap PU PI m ↔ Set.image m PI = PU :=
  Iff.rfl

/-- Every element of `PI` is mapped into `PU` by a monotone linear map. -/
theorem IsMonotoneLinearMap.map_mem {U I : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup I]
    [Module ℝ I] {PU : Set U} {PI : Set I} {m : I →ₗ[ℝ] U}
    (hm : IsMonotoneLinearMap PU PI m) {i : I} (hi : i ∈ PI) : m i ∈ PU := by
  rw [isMonotoneLinearMap_iff] at hm
  rw [← hm]
  exact Set.mem_image_of_mem m hi

/-- Between one-dimensional positive rays, a linear map is monotone iff it maps `PI` into `PU`. -/
theorem isMonotoneLinearMap_iff_map_mem {U I : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup I] [Module ℝ I] {PU : Set U} {PI : Set I}
    (hPU : IsOneDimPosRay PU) (hPI : IsOneDimPosRay PI) {m : I →ₗ[ℝ] U} :
    IsMonotoneLinearMap PU PI m ↔ ∀ i ∈ PI, m i ∈ PU := by
  constructor
  · intro hm i hi
    exact hm.map_mem hi
  · intro hmap
    rw [isMonotoneLinearMap_iff]
    ext u
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hmap i hi
    · intro hu
      obtain ⟨i₀, hi₀⟩ := hPI.nonempty
      have hmi₀ : m i₀ ∈ PU := hmap i₀ hi₀
      obtain ⟨c, hc, hcu⟩ := (hPU.mem_iff_exists_pos_smul hmi₀ u).mp hu
      refine ⟨c • i₀, hPI.smul_mem hc hi₀, ?_⟩
      rw [map_smul, ← hcu]

/-- Between one-dimensional positive rays, a linear map `m` is monotone iff `m i = ι i • u` for
some `u ∈ PU` and `ι ∈ dualPos PI`. -/
theorem isMonotoneLinearMap_iff_exists_smul {U I : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup I] [Module ℝ I] {PU : Set U} {PI : Set I}
    (hPU : IsOneDimPosRay PU) (hPI : IsOneDimPosRay PI) {m : I →ₗ[ℝ] U} :
    IsMonotoneLinearMap PU PI m ↔ ∃ u ∈ PU, ∃ ι ∈ dualPos PI, ∀ i : I, m i = ι i • u := by
  rw [isMonotoneLinearMap_iff_map_mem hPU hPI]
  constructor
  · intro hmap
    obtain ⟨i₀, hi₀⟩ := hPI.nonempty
    have hi₀_ne : i₀ ≠ 0 := hPI.ne_zero_of_mem hi₀
    refine ⟨m i₀, hmap i₀ hi₀, dualInv hPI.finrank_eq_one i₀ hi₀_ne,
      dualInv_mem_dualPos hPI hi₀, fun i ↦ ?_⟩
    have hi := (coordOfNonzero_smul_gen hPI.finrank_eq_one hi₀_ne i).symm
    conv_lhs => rw [hi]
    rw [map_smul, dualInv_apply]
  · rintro ⟨u, hu, ι, hι, hm⟩ i hi
    rw [hm i]
    exact hPU.smul_mem (mem_dualPos_iff.mp hι i hi) hu

/-- Canonical linear equivalence `(I →ₗ[ℝ] U) ≃ₗ[ℝ] (U ⊗[ℝ] Module.Dual ℝ I)` identifying a
pure tensor `u ⊗ₜ ι` with the linear map `i ↦ ι i • u`. -/
noncomputable def linEquivTensorDual {U I : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup I] [Module ℝ I] [hI : FiniteDimensional ℝ I] :
    (I →ₗ[ℝ] U) ≃ₗ[ℝ] (U ⊗[ℝ] Module.Dual ℝ I) :=
  ((TensorProduct.comm ℝ U (Module.Dual ℝ I)).trans (dualTensorHomEquiv ℝ I U)).symm

/-- Evaluation of `linEquivTensorDual.symm` on a pure tensor `u ⊗ₜ ι`. -/
@[simp]
theorem linEquivTensorDual_symm_tmul {U I : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup I] [Module ℝ I] [hI : FiniteDimensional ℝ I]
    (u : U) (ι : Module.Dual ℝ I) (i : I) :
    linEquivTensorDual.symm (u ⊗ₜ[ℝ] ι) i = ι i • u := by
  unfold linEquivTensorDual
  rfl

/-- Reconstruction of `linEquivTensorDual m` from a rank-one formula `∀ i, m i = ι i • u`. -/
theorem linEquivTensorDual_eq_tmul_of_forall {U I : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup I] [Module ℝ I] [hI : FiniteDimensional ℝ I]
    {m : I →ₗ[ℝ] U} {u : U} {ι : Module.Dual ℝ I} (h : ∀ i : I, m i = ι i • u) :
    linEquivTensorDual m = u ⊗ₜ[ℝ] ι := by
  apply linEquivTensorDual.symm.injective
  rw [LinearEquiv.symm_apply_apply]
  ext i
  rw [h i, linEquivTensorDual_symm_tmul]

/-- Scale invariance of pure tensors: `(α • u) ⊗ₜ (α⁻¹ • ι) = u ⊗ₜ ι` for nonzero `α : ℝ`. -/
theorem tmul_scale_inv {U V : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    (u : U) (v : V) {α : ℝ} (hα : α ≠ 0) :
    (α • u) ⊗ₜ[ℝ] (α⁻¹ • v) = u ⊗ₜ[ℝ] v := by
  rw [smul_tmul_smul, mul_inv_cancel₀ hα, one_smul]

/-- When `I` is one-dimensional, every element of `U ⊗[ℝ] Module.Dual ℝ I` is a pure tensor. -/
theorem exists_tmul_of_finrank_eq_one {U I : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup I] [Module ℝ I] (hdim : Module.finrank ℝ I = 1)
    (z : U ⊗[ℝ] Module.Dual ℝ I) : ∃ (u : U) (ι : Module.Dual ℝ I), z = u ⊗ₜ[ℝ] ι := by
  have : FiniteDimensional ℝ I := FiniteDimensional.of_finrank_eq_succ hdim
  have : Nontrivial I := Module.nontrivial_of_finrank_eq_succ hdim
  obtain ⟨e, he⟩ := exists_ne (0 : I)
  let m : I →ₗ[ℝ] U := linEquivTensorDual.symm z
  refine ⟨m e, dualInv hdim e he, ?_⟩
  apply linEquivTensorDual.symm.injective
  apply eq_of_apply_ne_zero hdim he
  simp [m]

/-- In dimension one, two nonzero pure tensors `u₁ ⊗ₜ ι₁` and `u₂ ⊗ₜ ι₂` are equal iff they are
related by reciprocal scaling `(α • u₂) ⊗ₜ (α⁻¹ • ι₂)` for some `α ≠ 0`. -/
theorem tmul_eq_tmul_iff_scale {U I : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup I] [Module ℝ I] (hdim : Module.finrank ℝ I = 1)
    (u₁ u₂ : U) (ι₁ ι₂ : Module.Dual ℝ I) (hu₂ : u₂ ≠ 0) (hι₂ : ι₂ ≠ 0) :
    u₁ ⊗ₜ[ℝ] ι₁ = u₂ ⊗ₜ[ℝ] ι₂ ↔
      ∃ α : ℝ, α ≠ 0 ∧ u₁ = α • u₂ ∧ ι₁ = α⁻¹ • ι₂ := by
  constructor
  · intro h
    have : FiniteDimensional ℝ I := FiniteDimensional.of_finrank_eq_succ hdim
    have : Nontrivial I := Module.nontrivial_of_finrank_eq_succ hdim
    obtain ⟨e, he⟩ := exists_ne (0 : I)
    have hι₂e : ι₂ e ≠ 0 := by
      intro h0
      apply hι₂
      ext i
      rw [← coordOfNonzero_smul_gen hdim he i, map_smul, h0, smul_zero, LinearMap.zero_apply]
    have heval : ∀ i : I, ι₁ i • u₁ = ι₂ i • u₂ := fun i ↦ by
      have hi := congrArg (fun z ↦ linEquivTensorDual.symm z i) h
      simpa using hi
    have hne : ι₁ e • u₁ ≠ 0 := by
      rw [heval e]
      exact smul_ne_zero hι₂e hu₂
    have hι₁e : ι₁ e ≠ 0 := fun h0 ↦ hne (by simp [h0])
    let α : ℝ := ι₂ e / ι₁ e
    have hα : α ≠ 0 := div_ne_zero hι₂e hι₁e
    have hu₁ : u₁ = α • u₂ := by
      calc
        u₁ = (ι₁ e)⁻¹ • (ι₁ e • u₁) := by rw [smul_smul, inv_mul_cancel₀ hι₁e, one_smul]
        _ = (ι₁ e)⁻¹ • (ι₂ e • u₂) := by rw [heval e]
        _ = α • u₂ := by rw [smul_smul, mul_comm, ← div_eq_mul_inv]
    refine ⟨α, hα, hu₁, ?_⟩
    ext i
    have hscaled : (α * ι₁ i) • u₂ = ι₂ i • u₂ := by
      rw [← smul_smul, smul_comm α (ι₁ i) u₂, ← hu₁, heval i]
    have hcoeff : α * ι₁ i = ι₂ i := smul_left_injective ℝ hu₂ hscaled
    simp [eq_inv_mul_iff_mul_eq₀ hα, hcoeff]
  · rintro ⟨α, hα, rfl, rfl⟩
    exact tmul_scale_inv u₂ ι₂ hα

/-- Under `linEquivTensorDual`, monotone linear maps `I →ₗ[ℝ] U` correspond precisely to elements
of the derived positive ray `tensorPos PU (dualPos PI)`. -/
theorem linEquivTensorDual_monotone_iff {U I : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup I] [Module ℝ I] {PU : Set U} {PI : Set I}
    (hPU : IsOneDimPosRay PU) (hPI : IsOneDimPosRay PI) (m : I →ₗ[ℝ] U) :
    IsMonotoneLinearMap PU PI m ↔
      linEquivTensorDual (hI := hPI.finiteDimensional) m ∈ tensorPos PU (dualPos PI) := by
  have : FiniteDimensional ℝ I := hPI.finiteDimensional
  rw [isMonotoneLinearMap_iff_exists_smul hPU hPI, mem_tensorPos_iff]
  constructor
  · rintro ⟨u, hu, ι, hι, hm⟩
    exact ⟨u, hu, ι, hι, linEquivTensorDual_eq_tmul_of_forall hm⟩
  · rintro ⟨u, hu, ι, hι, hm⟩
    refine ⟨u, hu, ι, hι, fun i ↦ ?_⟩
    have hm' : m = linEquivTensorDual.symm (u ⊗ₜ[ℝ] ι) :=
      linEquivTensorDual.eq_symm_apply.mpr hm
    rw [hm', linEquivTensorDual_symm_tmul]

/-- Slope formula from a single nonzero vector: if `m i₁ = u₁` with `i₁ ≠ 0`, then
`linEquivTensorDual m = u₁ ⊗ₜ dualInv hdim i₁ hi₁`. -/
theorem linEquivTensorDual_eq_tmul_dualInv {U I : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup I] [Module ℝ I] (hdim : Module.finrank ℝ I = 1)
    {i₁ : I} (hi₁ : i₁ ≠ 0) {u₁ : U} {m : I →ₗ[ℝ] U} (hm : m i₁ = u₁) :
    linEquivTensorDual (hI := FiniteDimensional.of_finrank_eq_succ hdim) m =
      u₁ ⊗ₜ[ℝ] dualInv hdim i₁ hi₁ := by
  have : FiniteDimensional ℝ I := FiniteDimensional.of_finrank_eq_succ hdim
  apply linEquivTensorDual_eq_tmul_of_forall
  intro i
  have hi := (coordOfNonzero_smul_gen hdim hi₁ i).symm
  conv_lhs => rw [hi]
  rw [map_smul, hm, dualInv_apply]

/-- Slope formula from a positive current measurement `i₁ ∈ PI`: if `m i₁ = u₁`, then
`linEquivTensorDual m = u₁ ⊗ₜ dualInv hPI.finrank_eq_one i₁ ...`. -/
theorem linEquivTensorDual_eq_tmul_dualInv_of_mem {U I : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup I] [Module ℝ I] {PI : Set I} (hPI : IsOneDimPosRay PI)
    {i₁ : I} (hi₁ : i₁ ∈ PI) {u₁ : U} {m : I →ₗ[ℝ] U} (hm : m i₁ = u₁) :
    linEquivTensorDual (hI := hPI.finiteDimensional) m =
      u₁ ⊗ₜ[ℝ] dualInv hPI.finrank_eq_one i₁ (hPI.ne_zero_of_mem hi₁) :=
  linEquivTensorDual_eq_tmul_dualInv hPI.finrank_eq_one (hPI.ne_zero_of_mem hi₁) hm

/-! ### Ohm's theory `TO`, slope uniqueness, and the resistance map -/

/-- Axiomatic theory `TO` of Ohm's law over voltage space `U`, current space `I`, and an
unstructured resistor set `Resistors`. -/
structure OhmTheory (U I Resistors : Type*) [AddCommGroup U] [Module ℝ U]
    [AddCommGroup I] [Module ℝ I] where
  /-- Positive ray `𝒰_{>0}` of voltage values. -/
  PU : Set U
  /-- Positive ray `ℐ_{>0}` of current values. -/
  PI : Set I
  /-- `PU` is a one-dimensional positive ray on `U`. -/
  posRay_U : IsOneDimPosRay PU
  /-- `PI` is a one-dimensional positive ray on `I`. -/
  posRay_I : IsOneDimPosRay PI
  /-- Measurement relation `γ ⊆ Resistors × PU × PI` of triples `(ρ, u, i)`. -/
  gamma : Set (Resistors × {u : U // u ∈ PU} × {i : I // i ∈ PI})
  /-- Axiom TO 1: two resistors with identical `(u, i)`-fibers in `γ` are equal. -/
  axiom1 : ∀ ρ₁ ρ₂ : Resistors,
    {ui : {u : U // u ∈ PU} × {i : I // i ∈ PI} | (ρ₁, ui) ∈ gamma} =
      {ui : {u : U // u ∈ PU} × {i : I // i ∈ PI} | (ρ₂, ui) ∈ gamma} →
    ρ₁ = ρ₂
  /-- Axiom TO 2 (nonemptiness): the measurement relation `γ` is nonempty. -/
  axiom2_nonempty : gamma.Nonempty
  /-- Axiom TO 2 (forward): every resistor `ρ` determines a monotone linear map `m : I →ₗ[ℝ] U`
  whose graph on `PI` equals the `ρ`-fiber of `γ`. -/
  axiom2_fwd : ∀ ρ : Resistors, ∃ m : I →ₗ[ℝ] U,
    IsMonotoneLinearMap PU PI m ∧
      ∀ (u : {u : U // u ∈ PU}) (i : {i : I // i ∈ PI}),
        (ρ, u, i) ∈ gamma ↔ u.1 = m i.1
  /-- Axiom TO 2 (converse): every monotone linear map `m : I →ₗ[ℝ] U` is realized by some
  resistor `ρ`. -/
  axiom2_bwd : ∀ m : I →ₗ[ℝ] U, IsMonotoneLinearMap PU PI m →
    ∃ ρ : Resistors, ∀ (u : {u : U // u ∈ PU}) (i : {i : I // i ∈ PI}),
      (ρ, u, i) ∈ gamma ↔ u.1 = m i.1

namespace OhmTheory

section Resistance

variable {U I Resistors : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup I] [Module ℝ I]

/-- Pointwise fiber form of Axiom TO 1: resistors with equivalent measurement fibers are equal. -/
theorem eq_of_forall_mem_gamma_iff (T : OhmTheory U I Resistors) {ρ₁ ρ₂ : Resistors}
    (h : ∀ (u : {u : U // u ∈ T.PU}) (i : {i : I // i ∈ T.PI}),
      (ρ₁, u, i) ∈ T.gamma ↔ (ρ₂, u, i) ∈ T.gamma) : ρ₁ = ρ₂ :=
  T.axiom1 ρ₁ ρ₂ (Set.ext fun ⟨u, i⟩ ↦ h u i)

/-- Uniqueness of the linear slope `m` associated with a resistor `ρ`. -/
theorem slope_unique (T : OhmTheory U I Resistors) (ρ : Resistors) {m₁ m₂ : I →ₗ[ℝ] U}
    (hm₁ : IsMonotoneLinearMap T.PU T.PI m₁)
    (h₁ : ∀ (u : {u : U // u ∈ T.PU}) (i : {i : I // i ∈ T.PI}),
      (ρ, u, i) ∈ T.gamma ↔ u.1 = m₁ i.1)
    (h₂ : ∀ (u : {u : U // u ∈ T.PU}) (i : {i : I // i ∈ T.PI}),
      (ρ, u, i) ∈ T.gamma ↔ u.1 = m₂ i.1) : m₁ = m₂ := by
  obtain ⟨i₀, hi₀⟩ := T.posRay_I.nonempty
  let u₀ : {u : U // u ∈ T.PU} := ⟨m₁ i₀, hm₁.map_mem hi₀⟩
  have hmem : (ρ, u₀, ⟨i₀, hi₀⟩) ∈ T.gamma := (h₁ u₀ ⟨i₀, hi₀⟩).mpr rfl
  have hm_eq : m₁ i₀ = m₂ i₀ := (h₂ u₀ ⟨i₀, hi₀⟩).mp hmem
  exact eq_of_apply_ne_zero T.posRay_I.finrank_eq_one (T.posRay_I.ne_zero_of_mem hi₀) hm_eq

/-- Unique monotone linear slope `m : I →ₗ[ℝ] U` assigned to a resistor `ρ`. -/
noncomputable def ohmSlope (T : OhmTheory U I Resistors) (ρ : Resistors) : I →ₗ[ℝ] U :=
  Classical.choose (T.axiom2_fwd ρ)

/-- The slope `T.ohmSlope ρ` is a monotone linear map from `T.PI` onto `T.PU`. -/
theorem ohmSlope_monotone (T : OhmTheory U I Resistors) (ρ : Resistors) :
    IsMonotoneLinearMap T.PU T.PI (T.ohmSlope ρ) :=
  (Classical.choose_spec (T.axiom2_fwd ρ)).1

/-- Measurement equivalence for `T.ohmSlope ρ`. -/
theorem mem_gamma_iff_ohmSlope (T : OhmTheory U I Resistors) (ρ : Resistors)
    (u : {u : U // u ∈ T.PU}) (i : {i : I // i ∈ T.PI}) :
    (ρ, u, i) ∈ T.gamma ↔ u.1 = T.ohmSlope ρ i.1 :=
  (Classical.choose_spec (T.axiom2_fwd ρ)).2 u i

/-- Any linear map describing the `ρ`-fiber of `T.gamma` coincides with `T.ohmSlope ρ`. -/
theorem ohmSlope_eq_of_forall_mem_gamma (T : OhmTheory U I Resistors) {ρ : Resistors}
    {m : I →ₗ[ℝ] U}
    (h : ∀ (u : {u : U // u ∈ T.PU}) (i : {i : I // i ∈ T.PI}),
      (ρ, u, i) ∈ T.gamma ↔ u.1 = m i.1) :
    T.ohmSlope ρ = m :=
  T.slope_unique ρ (T.ohmSlope_monotone ρ) (T.mem_gamma_iff_ohmSlope ρ) h

/-- The derived resistance positive ray `tensorPos T.PU (dualPos T.PI)` on `U ⊗[ℝ] Dual ℝ I`
is a one-dimensional positive ray. -/
theorem isOneDimPosRay_resistancePos (T : OhmTheory U I Resistors) :
    IsOneDimPosRay (tensorPos T.PU (dualPos T.PI)) :=
  isOneDimPosRay_tensorPos T.posRay_U (isOneDimPosRay_dualPos T.posRay_I)

/-- Resistance map assigning to each resistor `ρ : Resistors` its positive derived resistance in
`(U ⊗[ℝ] Module.Dual ℝ I)_{>0}`. -/
noncomputable def resistanceMap (T : OhmTheory U I Resistors) :
    Resistors → {r : U ⊗[ℝ] Module.Dual ℝ I // r ∈ tensorPos T.PU (dualPos T.PI)} :=
  fun ρ ↦
    ⟨linEquivTensorDual (hI := T.posRay_I.finiteDimensional) (T.ohmSlope ρ),
      (linEquivTensorDual_monotone_iff T.posRay_U T.posRay_I (T.ohmSlope ρ)).mp
        (T.ohmSlope_monotone ρ)⟩

/-- Value formula for `T.resistanceMap ρ` in terms of `T.ohmSlope ρ`. -/
@[simp]
theorem resistanceMap_val (T : OhmTheory U I Resistors) (ρ : Resistors) :
    (T.resistanceMap ρ).1 =
      linEquivTensorDual (hI := T.posRay_I.finiteDimensional) (T.ohmSlope ρ) := by
  unfold resistanceMap
  rfl

/-- Bijectivity of `T.resistanceMap`: injectivity follows from `Axiom1` and surjectivity from
the converse part of `Axiom2`. -/
theorem resistanceMap_bijective (T : OhmTheory U I Resistors) :
    Function.Bijective T.resistanceMap := by
  have : FiniteDimensional ℝ I := T.posRay_I.finiteDimensional
  constructor
  · intro ρ₁ ρ₂ hρ
    have hslopes : T.ohmSlope ρ₁ = T.ohmSlope ρ₂ :=
      linEquivTensorDual.injective (by simpa using congrArg Subtype.val hρ)
    exact T.eq_of_forall_mem_gamma_iff fun u i ↦ by
      rw [T.mem_gamma_iff_ohmSlope, T.mem_gamma_iff_ohmSlope, hslopes]
  · rintro ⟨r, hr⟩
    let m : I →ₗ[ℝ] U := linEquivTensorDual.symm r
    have hm : IsMonotoneLinearMap T.PU T.PI m :=
      (linEquivTensorDual_monotone_iff T.posRay_U T.posRay_I m).mpr (by simpa [m] using hr)
    obtain ⟨ρ, hρ⟩ := T.axiom2_bwd m hm
    refine ⟨ρ, Subtype.ext ?_⟩
    rw [T.resistanceMap_val, T.ohmSlope_eq_of_forall_mem_gamma hρ]
    simp [m]

/-- Measurement equivalence in terms of `resistanceMap`: `(ρ, u, i) ∈ T.gamma` iff `u` equals
the image of `i` under `linEquivTensorDual.symm (T.resistanceMap ρ).1`. -/
theorem mem_gamma_iff_resistanceMap (T : OhmTheory U I Resistors) (ρ : Resistors)
    (u : {u : U // u ∈ T.PU}) (i : {i : I // i ∈ T.PI}) :
    (ρ, u, i) ∈ T.gamma ↔
      u.1 = (linEquivTensorDual (hI := T.posRay_I.finiteDimensional)).symm
        (T.resistanceMap ρ).1 i.1 := by
  have : FiniteDimensional ℝ I := T.posRay_I.finiteDimensional
  rw [T.mem_gamma_iff_ohmSlope, T.resistanceMap_val, LinearEquiv.symm_apply_apply]

/-- Slope formula along any observed triple `(ρ, u₁, i₁) ∈ T.gamma`:
`(T.resistanceMap ρ).1 = u₁ ⊗ₜ dualInv ... i₁`. -/
theorem resistanceMap_eq_tmul_dualInv (T : OhmTheory U I Resistors) {ρ : Resistors}
    {u₁ : {u : U // u ∈ T.PU}} {i₁ : {i : I // i ∈ T.PI}} (hmem : (ρ, u₁, i₁) ∈ T.gamma) :
    (T.resistanceMap ρ).1 =
      u₁.1 ⊗ₜ[ℝ] dualInv T.posRay_I.finrank_eq_one i₁.1 (T.posRay_I.ne_zero_of_mem i₁.2) := by
  rw [T.resistanceMap_val]
  exact linEquivTensorDual_eq_tmul_dualInv_of_mem T.posRay_I i₁.2
    ((T.mem_gamma_iff_ohmSlope ρ u₁ i₁).mp hmem).symm

end Resistance

end OhmTheory

/-! ### Electrical resistance units and canonical non-vacuous model -/

/-- Derived resistance unit `Ohm = Volt ⊗ Ampère⁻¹` in `U ⊗[ℝ] Module.Dual ℝ I` built from a
voltage unit `volt : U` and a nonzero current unit `amp : I`. -/
noncomputable def ohmUnit {U I : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup I]
    [Module ℝ I] (hdimI : Module.finrank ℝ I = 1) (volt : U) (amp : I) (hamp : amp ≠ 0) :
    U ⊗[ℝ] Module.Dual ℝ I :=
  volt ⊗ₜ[ℝ] dualInv hdimI amp hamp

/-- Definitional unfolding lemma for `ohmUnit`. -/
theorem ohmUnit_def {U I : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup I] [Module ℝ I]
    (hdimI : Module.finrank ℝ I = 1) (volt : U) (amp : I) (hamp : amp ≠ 0) :
    ohmUnit hdimI volt amp hamp = volt ⊗ₜ[ℝ] dualInv hdimI amp hamp := by
  unfold ohmUnit
  rfl

/-- Positive ray membership of `ohmUnit volt amp` in `tensorPos PU (dualPos PI)` whenever
`volt ∈ PU` and `amp ∈ PI`. -/
theorem ohmUnit_mem_tensorPos {U I : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup I]
    [Module ℝ I] {PU : Set U} {PI : Set I} (hPI : IsOneDimPosRay PI)
    {volt : U} (hvolt : volt ∈ PU) {amp : I} (hamp : amp ∈ PI) :
    ohmUnit hPI.finrank_eq_one volt amp (hPI.ne_zero_of_mem hamp) ∈
      tensorPos PU (dualPos PI) :=
  tmul_mem_tensorPos hvolt (dualInv_mem_dualPos hPI hamp)

/-- Evaluating the linear map corresponding to `ohmUnit volt amp` on `amp` yields `volt`. -/
@[simp]
theorem ohmUnit_apply {U I : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup I] [Module ℝ I]
    (hdimI : Module.finrank ℝ I = 1) (volt : U) (amp : I) (hamp : amp ≠ 0) :
    (linEquivTensorDual (hI := FiniteDimensional.of_finrank_eq_succ hdimI)).symm
      (ohmUnit hdimI volt amp hamp) amp = volt := by
  have : FiniteDimensional ℝ I := FiniteDimensional.of_finrank_eq_succ hdimI
  rw [ohmUnit_def, linEquivTensorDual_symm_tmul, dualInv_apply_self, one_smul]

/-- Evaluating the linear map corresponding to `ohmUnit volt amp` on `c • amp` yields
`c • volt`. -/
theorem ohmUnit_apply_smul {U I : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup I]
    [Module ℝ I] (hdimI : Module.finrank ℝ I = 1) (volt : U) (amp : I) (hamp : amp ≠ 0)
    (c : ℝ) :
    (linEquivTensorDual (hI := FiniteDimensional.of_finrank_eq_succ hdimI)).symm
      (ohmUnit hdimI volt amp hamp) (c • amp) = c • volt := by
  rw [map_smul, ohmUnit_apply]

/-- Canonical non-vacuous model of `OhmTheory` on `U = ℝ`, `I = ℝ`, and `Resistors = PosReal`,
with measurement relation `u = ρ * i`. -/
def canonicalOhmTheory : OhmTheory ℝ ℝ PosReal where
  PU := posRay ℝ
  PI := posRay ℝ
  posRay_U := isOneDimPosRay_posRay ℝ
  posRay_I := isOneDimPosRay_posRay ℝ
  gamma := {p | p.2.1.1 = p.1.1 * p.2.2.1}
  axiom1 ρ₁ ρ₂ h := by
    let u₀ : {u : ℝ // u ∈ posRay ℝ} := ⟨ρ₁.1, mem_posRay_iff.mpr ρ₁.2⟩
    let i₀ : {i : ℝ // i ∈ posRay ℝ} := ⟨1, mem_posRay_iff.mpr one_pos⟩
    have hmem₁ : (u₀, i₀) ∈ {ui | (ρ₁, ui) ∈ {p | p.2.1.1 = p.1.1 * p.2.2.1}} := by
      change ρ₁.1 = ρ₁.1 * 1
      ring
    have hmem₂ : (u₀, i₀) ∈ {ui | (ρ₂, ui) ∈ {p | p.2.1.1 = p.1.1 * p.2.2.1}} := h ▸ hmem₁
    have hval : ρ₁.1 = ρ₂.1 * 1 := hmem₂
    exact Subtype.ext (by linarith)
  axiom2_nonempty :=
    ⟨((1 : PosReal), ⟨1, mem_posRay_iff.mpr one_pos⟩, ⟨1, mem_posRay_iff.mpr one_pos⟩), by
      change (1 : ℝ) = 1 * 1
      ring⟩
  axiom2_fwd ρ := by
    refine ⟨ρ.1 • LinearMap.id, ?_, fun u i ↦ ?_⟩
    · rw [isMonotoneLinearMap_iff_map_mem (isOneDimPosRay_posRay ℝ) (isOneDimPosRay_posRay ℝ)]
      intro i hi
      rw [mem_posRay_iff] at hi ⊢
      exact mul_pos ρ.2 hi
    · rfl
  axiom2_bwd m hm := by
    have hm1 : 0 < m 1 := by
      have hmem := hm.map_mem (mem_posRay_iff.mpr one_pos)
      exact mem_posRay_iff.mp hmem
    refine ⟨⟨m 1, hm1⟩, fun u i ↦ ?_⟩
    have hmi : m i.1 = m 1 * i.1 := by
      have h1 : i.1 = i.1 • (1 : ℝ) := by simp
      conv_lhs => rw [h1, map_smul, smul_eq_mul, mul_comm]
    change (u.1 = m 1 * i.1) ↔ u.1 = m i.1
    rw [hmi]

/-- Voltage positive ray of `canonicalOhmTheory`. -/
@[simp]
theorem canonicalOhmTheory_PU : canonicalOhmTheory.PU = posRay ℝ := by
  unfold canonicalOhmTheory
  rfl

/-- Current positive ray of `canonicalOhmTheory`. -/
@[simp]
theorem canonicalOhmTheory_PI : canonicalOhmTheory.PI = posRay ℝ := by
  unfold canonicalOhmTheory
  rfl

/-- Membership characterization for the canonical model `canonicalOhmTheory`. -/
@[simp]
theorem canonicalOhmTheory_mem_gamma_iff (ρ : PosReal)
    (u : {u : ℝ // u ∈ canonicalOhmTheory.PU}) (i : {i : ℝ // i ∈ canonicalOhmTheory.PI}) :
    (ρ, u, i) ∈ canonicalOhmTheory.gamma ↔ u.1 = ρ.1 * i.1 := by
  unfold canonicalOhmTheory
  rfl

/-- Explicit slope formula for `canonicalOhmTheory`. -/
@[simp]
theorem canonicalOhmTheory_ohmSlope (ρ : PosReal) :
    canonicalOhmTheory.ohmSlope ρ = ρ.1 • LinearMap.id := by
  apply canonicalOhmTheory.ohmSlope_eq_of_forall_mem_gamma
  intro u i
  rw [canonicalOhmTheory_mem_gamma_iff]
  rfl

/-- Explicit resistance map formula for `canonicalOhmTheory` relative to the unit
`ohmUnit (Module.finrank_self ℝ) 1 1 one_ne_zero`. -/
theorem canonicalOhmTheory_resistanceMap (ρ : PosReal) :
    (canonicalOhmTheory.resistanceMap ρ).1 =
      ρ.1 • ohmUnit (Module.finrank_self ℝ) (1 : ℝ) (1 : ℝ) one_ne_zero := by
  rw [OhmTheory.resistanceMap_val, canonicalOhmTheory_ohmSlope, ohmUnit_def, smul_tmul']
  apply linEquivTensorDual_eq_tmul_of_forall
  intro i
  have hi : dualInv (Module.finrank_self ℝ) (1 : ℝ) one_ne_zero i = i := by
    have h := coordOfNonzero_smul_gen (Module.finrank_self ℝ) (one_ne_zero (α := ℝ)) i
    simpa [dualInv_apply] using h
  rw [LinearMap.smul_apply, LinearMap.id_apply, hi, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    mul_one, mul_comm]

end Papers.arxiv_2404_19305
