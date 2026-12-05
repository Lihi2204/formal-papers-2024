module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valery V. Ryzhikov, "Non-recurrence and
   divergent $\bf ({p(n)},{q(n)})$-averages for deterministic automorphisms", arXiv:2410.11787,
   https://arxiv.org/abs/2410.11787. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.LebesgueDecomposition.Basic
public import PaperLib.Analysis.Spectral.LebesgueDecomposition.Decomposition
public import PaperLib.Dynamics.KoopmanOperator.Basic
public import PaperLib.Dynamics.KoopmanOperator.SpectralMeasure

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Representation.OfRepresentation

/-!
# Unitary Spectral Cyclicity, Wiener's Theorem, Weak Convergence, and Conjugacy

Develops Hilbert-space unitary spectral tools used in `arXiv:2410.11787`:

1. Integer powers `unitaryZPow`, two-sided `ℤ`-orbit cyclicity `IsCyclicUnitaryVector`, forward
   `ℕ`-orbit cyclicity `IsCyclicForwardUnitaryVector`, spectral PVM cyclicity
   `IsCyclicPVMVector`, and equivalence `isCyclicUnitaryVector_iff_isCyclicPVMVector`, plus
   forward-orbit cyclicity from a nonzero weak operator limit
   `isCyclicForwardUnitaryVector_of_weak_limit`.
2. Wiener's doubly invariant subspace projection theorem
   `exists_proj_eq_starProjection_on_cyclicUnitarySubspace` and nested cyclic exhaustion
   `hasSimpleUnitarySpectrum_of_nested_cyclicSubspaces`.
3. Weak operator convergence from a dense subspace (`tendsto_inner_of_dense_bounded`) and
   unitary conjugation invariance of simple spectrum and spectral Lebesgue subspaces.

## Main declarations

- `Papers.«arxiv-2410.11787».unitaryZPow`, `Papers.«arxiv-2410.11787».IsCyclicUnitaryVector`,
  `Papers.«arxiv-2410.11787».IsCyclicForwardUnitaryVector`,
  `Papers.«arxiv-2410.11787».IsCyclicPVMVector`,
  `Papers.«arxiv-2410.11787».HasSimpleUnitarySpectrum`.
- `Papers.«arxiv-2410.11787».isCyclicUnitaryVector_iff_isCyclicPVMVector`,
  `Papers.«arxiv-2410.11787».isCyclicForwardUnitaryVector_of_weak_limit`.
- `Papers.«arxiv-2410.11787».exists_proj_eq_starProjection_on_cyclicUnitarySubspace`,
  `Papers.«arxiv-2410.11787».hasSimpleUnitarySpectrum_of_nested_cyclicSubspaces`.
- `Papers.«arxiv-2410.11787».tendsto_inner_of_dense_bounded`,
  `Papers.«arxiv-2410.11787».hasSimpleUnitarySpectrum_conj`,
  `Papers.«arxiv-2410.11787».unitarySpectralPVM_diag_conj`.

## Source correspondence

Supports spectral-multiplicity and spectral-type proofs in Sections 2–3 of `arXiv:2410.11787`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set TauCeti
open scoped ComplexConjugate ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2410_11787

/-! ### 1. Unitary Integer Powers, Cyclicity, and PVM Equivalence -/

section UnitaryCyclicity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma ofReal_norm_sq_eq_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x : E) : ((‖x‖ ^ 2 : ℝ) : ℂ) = ⟪x, x⟫_ℂ := by
  rw [inner_self_eq_norm_sq_to_K]
  norm_cast

/-- A vector `v` is forward-cyclic for `U` when its forward `ℕ`-orbit `{U ^ n v | n : ℕ}` spans
a dense subspace of `H`. -/
def IsCyclicForwardUnitaryVector (U : H →L[ℂ] H) (v : H) : Prop :=
  (Submodule.span ℂ {w : H | ∃ n : ℕ, w = (U ^ n) v}).topologicalClosure = ⊤

/-- Unfolding lemma for `IsCyclicForwardUnitaryVector`. -/
theorem isCyclicForwardUnitaryVector_def (U : H →L[ℂ] H) (v : H) :
    IsCyclicForwardUnitaryVector U v =
      ((Submodule.span ℂ {w : H | ∃ n : ℕ, w = (U ^ n) v}).topologicalClosure = ⊤) :=
  rfl

/-- Logical characterization of `IsCyclicForwardUnitaryVector`. -/
@[simp, grind =]
theorem isCyclicForwardUnitaryVector_iff (U : H →L[ℂ] H) (v : H) :
    IsCyclicForwardUnitaryVector U v ↔
      (Submodule.span ℂ {w : H | ∃ n : ℕ, w = (U ^ n) v}).topologicalClosure = ⊤ :=
  Iff.rfl

variable [CompleteSpace H]

/-- Integer power `k : ℤ` of a unitary continuous linear operator `U : H →L[ℂ] H`. -/
def unitaryZPow (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (k : ℤ) : H →L[ℂ] H :=
  (((⟨U, hU⟩ : unitary (H →L[ℂ] H)) ^ k : unitary (H →L[ℂ] H)) : H →L[ℂ] H)

/-- Definitional unfolding of `unitaryZPow`. -/
lemma unitaryZPow_def (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (k : ℤ) :
    unitaryZPow U hU k =
      (((⟨U, hU⟩ : unitary (H →L[ℂ] H)) ^ k : unitary (H →L[ℂ] H)) : H →L[ℂ] H) :=
  rfl

@[simp]
theorem unitaryZPow_zero (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) :
    unitaryZPow U hU 0 = ContinuousLinearMap.id ℂ H := by
  simp [unitaryZPow, ContinuousLinearMap.one_def]

@[simp]
theorem unitaryZPow_one (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) :
    unitaryZPow U hU 1 = U := by
  simp [unitaryZPow]

@[simp]
theorem unitaryZPow_neg_one (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) :
    unitaryZPow U hU (-1) = star U := by
  rw [unitaryZPow_def, zpow_neg_one, ← Unitary.star_eq_inv, Unitary.coe_star]

@[simp]
theorem unitaryZPow_ofNat (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (n : ℕ) :
    unitaryZPow U hU (n : ℤ) = U ^ n := by
  simp [unitaryZPow]

@[simp]
theorem unitaryZPow_neg_ofNat (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (n : ℕ) :
    unitaryZPow U hU (-(n : ℤ)) = star U ^ n := by
  rw [unitaryZPow_def, zpow_neg, zpow_natCast, ← Unitary.star_eq_inv, Unitary.coe_star,
    SubmonoidClass.coe_pow, star_pow]

theorem unitaryZPow_add (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (a b : ℤ) :
    unitaryZPow U hU (a + b) = unitaryZPow U hU a * unitaryZPow U hU b := by
  rw [unitaryZPow_def, zpow_add, Submonoid.coe_mul, unitaryZPow_def, unitaryZPow_def]

@[simp]
theorem norm_unitaryZPow_apply (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    (k : ℤ) (v : H) : ‖unitaryZPow U hU k v‖ = ‖v‖ := by
  let u : unitary (H →L[ℂ] H) := ⟨U, hU⟩ ^ k
  have hu : (u : H →L[ℂ] H) ∈ unitary (H →L[ℂ] H) := u.2
  change ‖(u : H →L[ℂ] H) v‖ = ‖v‖
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.ofReal_inj,
    ofReal_norm_sq_eq_inner, ofReal_norm_sq_eq_inner, ← ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.star_eq_adjoint, ← mul_apply_eq_comp,
    Unitary.star_mul_self_of_mem hu, one_apply_eq_self]

/-- A vector `v` is cyclic for a unitary operator `U` when its two-sided `ℤ`-orbit spans a
dense subspace of `H`. -/
def IsCyclicUnitaryVector (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (v : H) : Prop :=
  (Submodule.span ℂ {w : H | ∃ k : ℤ, w = unitaryZPow U hU k v}).topologicalClosure = ⊤

/-- Unfolding lemma for `IsCyclicUnitaryVector`. -/
theorem isCyclicUnitaryVector_def (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (v : H) :
    IsCyclicUnitaryVector U hU v =
      ((Submodule.span ℂ {w : H | ∃ k : ℤ, w = unitaryZPow U hU k v}).topologicalClosure = ⊤) :=
  rfl

/-- Logical characterization of `IsCyclicUnitaryVector`. -/
@[simp, grind =]
theorem isCyclicUnitaryVector_iff (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (v : H) :
    IsCyclicUnitaryVector U hU v ↔
      (Submodule.span ℂ {w : H | ∃ k : ℤ, w = unitaryZPow U hU k v}).topologicalClosure = ⊤ :=
  Iff.rfl

/-- Forward-orbit cyclicity implies two-sided `ℤ`-orbit cyclicity. -/
theorem isCyclicUnitaryVector_of_isCyclicForwardUnitaryVector (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H)) {v : H} (hv : IsCyclicForwardUnitaryVector U v) :
    IsCyclicUnitaryVector U hU v := by
  rw [isCyclicUnitaryVector_iff, ← top_le_iff, ← hv]
  refine Submodule.topologicalClosure_mono (Submodule.span_mono ?_)
  rintro w ⟨n, rfl⟩
  exact ⟨(n : ℤ), by rw [unitaryZPow_ofNat]⟩

/-- Forward-orbit cyclicity from two-sided cyclicity whenever a subsequence of powers converges
weakly to a nonzero scalar multiple of the identity. -/
theorem isCyclicForwardUnitaryVector_of_weak_limit (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H)) {v : H} (hv : IsCyclicUnitaryVector U hU v)
    (c : ℂ) (hc : c ≠ 0) (m : ℕ → ℕ) (hm : ∀ᶠ j in atTop, 1 ≤ m j)
    (hlim : ∀ x y : H, Tendsto (fun j ↦ ⟪(U ^ m j) x, y⟫_ℂ) atTop (𝓝 ⟪c • x, y⟫_ℂ)) :
    IsCyclicForwardUnitaryVector U v := by
  let M : Submodule ℂ H := (Submodule.span ℂ {w : H | ∃ n : ℕ, w = (U ^ n) v}).topologicalClosure
  have hM_closed : IsClosed (M : Set H) := Submodule.isClosed_topologicalClosure _
  have hU_mem : ∀ w ∈ M, U w ∈ M := by
    have hle : M ≤ M.comap U.toLinearMap := by
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
        (hM_closed.preimage U.continuous)
      rintro _ ⟨n, rfl⟩
      exact Submodule.le_topologicalClosure _
        (Submodule.subset_span ⟨n + 1, by simp [pow_succ']⟩)
    exact fun w hw ↦ hle hw
  have hUpow_mem : ∀ (n : ℕ) (w : H), w ∈ M → (U ^ n) w ∈ M := by
    intro n
    induction n with
    | zero => intro w hw; simpa using hw
    | succ n ih =>
      intro w hw
      rw [pow_succ', mul_apply_eq_comp]
      exact hU_mem _ (ih w hw)
  have hUinv_mem : ∀ w ∈ M, unitaryZPow U hU (-1) w ∈ M := by
    intro w hw
    rw [← M.orthogonal_orthogonal]
    intro y hy
    have hcomp : U * unitaryZPow U hU (-1) = ContinuousLinearMap.id ℂ H := by
      calc
        U * unitaryZPow U hU (-1)
            = unitaryZPow U hU 1 * unitaryZPow U hU (-1) := by rw [unitaryZPow_one]
        _ = unitaryZPow U hU (1 + (-1)) := (unitaryZPow_add U hU 1 (-1)).symm
        _ = ContinuousLinearMap.id ℂ H := by rw [add_neg_cancel, unitaryZPow_zero]
    have hev0 : ∀ᶠ j in atTop, ⟪(U ^ m j) (unitaryZPow U hU (-1) w), y⟫_ℂ = 0 := by
      refine hm.mono fun j hj ↦ ?_
      have hpow : (U ^ m j) (unitaryZPow U hU (-1) w) = (U ^ (m j - 1)) w := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hj
        rw [hk, Nat.add_sub_cancel, pow_succ, mul_apply_eq_comp,
          ← mul_apply_eq_comp U (unitaryZPow U hU (-1)), hcomp, ContinuousLinearMap.id_apply]
      rw [hpow]
      exact (Submodule.mem_orthogonal M y).mp hy _ (hUpow_mem (m j - 1) w hw)
    have h0 : ⟪c • unitaryZPow U hU (-1) w, y⟫_ℂ = 0 :=
      tendsto_nhds_unique (hlim (unitaryZPow U hU (-1) w) y)
        (tendsto_const_nhds.congr' (hev0.mono fun j hj ↦ hj.symm))
    rw [inner_smul_left, mul_eq_zero] at h0
    exact inner_eq_zero_symm.mp (h0.resolve_left (star_ne_zero.mpr hc))
  have hZ_mem : ∀ k : ℤ, unitaryZPow U hU k v ∈ M := by
    intro k
    induction k using Int.induction_on with
    | zero =>
      rw [unitaryZPow_zero, ContinuousLinearMap.id_apply]
      exact Submodule.le_topologicalClosure _
        (Submodule.subset_span ⟨0, by simp⟩)
    | succ n _ =>
      rw [← Nat.cast_succ, unitaryZPow_ofNat]
      exact Submodule.le_topologicalClosure _
        (Submodule.subset_span ⟨n + 1, rfl⟩)
    | pred n ih =>
      have hadd : unitaryZPow U hU (-(n : ℤ) - 1) v =
          unitaryZPow U hU (-1) (unitaryZPow U hU (-(n : ℤ)) v) := by
        rw [sub_eq_add_neg, add_comm, unitaryZPow_add, mul_apply_eq_comp]
      rw [hadd]
      exact hUinv_mem _ ih
  rw [isCyclicForwardUnitaryVector_iff, ← top_le_iff]
  change ⊤ ≤ M
  rw [← (isCyclicUnitaryVector_iff U hU v).mp hv]
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hM_closed
  rintro _ ⟨k, rfl⟩
  exact hZ_mem k

/-- A vector `v` is cyclic for a projection-valued measure `P` when `{P(B) v | B measurable}` spans
a dense subspace of `H`. -/
def IsCyclicPVMVector {X : Type*} [MeasurableSpace X]
    (P : TauCeti.ProjValMeasure X H) (v : H) : Prop :=
  (Submodule.span ℂ
    {w : H | ∃ (B : Set X) (hB : MeasurableSet B), w = P.proj B hB v}).topologicalClosure = ⊤

/-- Unfolding lemma for `IsCyclicPVMVector`. -/
theorem isCyclicPVMVector_def {X : Type*} [MeasurableSpace X]
    (P : TauCeti.ProjValMeasure X H) (v : H) :
    IsCyclicPVMVector P v =
      ((Submodule.span ℂ
        {w : H | ∃ (B : Set X) (hB : MeasurableSet B), w = P.proj B hB v}).topologicalClosure =
        ⊤) :=
  rfl

/-- Logical characterization of `IsCyclicPVMVector`. -/
@[simp, grind =]
theorem isCyclicPVMVector_iff {X : Type*} [MeasurableSpace X]
    (P : TauCeti.ProjValMeasure X H) (v : H) :
    IsCyclicPVMVector P v ↔
      (Submodule.span ℂ
        {w : H | ∃ (B : Set X) (hB : MeasurableSet B), w = P.proj B hB v}).topologicalClosure =
        ⊤ :=
  Iff.rfl

/-- A unitary operator has simple spectrum when it admits a cyclic vector in `H`. -/
def HasSimpleUnitarySpectrum (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) : Prop :=
  ∃ v : H, IsCyclicUnitaryVector U hU v

/-- Unfolding lemma for `HasSimpleUnitarySpectrum`. -/
theorem hasSimpleUnitarySpectrum_def (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) :
    HasSimpleUnitarySpectrum U hU = ∃ v : H, IsCyclicUnitaryVector U hU v :=
  rfl

/-- Logical characterization of `HasSimpleUnitarySpectrum`. -/
@[simp, grind =]
theorem hasSimpleUnitarySpectrum_iff (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) :
    HasSimpleUnitarySpectrum U hU ↔ ∃ v : H, IsCyclicUnitaryVector U hU v :=
  Iff.rfl

/-- Closed cyclic subspace generated by the two-sided `U`-orbit of `e`. -/
def cyclicUnitarySubspace (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (e : H) :
    Submodule ℂ H :=
  (Submodule.span ℂ {w : H | ∃ k : ℤ, w = unitaryZPow U hU k e}).topologicalClosure

/-- Closed cyclic subspace generated by the spectral projections of `P` applied to `e`. -/
def cyclicPVMSubspace {X : Type*} [MeasurableSpace X]
    (P : TauCeti.ProjValMeasure X H) (e : H) : Submodule ℂ H :=
  (Submodule.span ℂ
    {w : H | ∃ (B : Set X) (hB : MeasurableSet B), w = P.proj B hB e}).topologicalClosure

lemma mem_cyclicUnitarySubspace_self (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (e : H) :
    e ∈ cyclicUnitarySubspace U hU e :=
  Submodule.le_topologicalClosure _
    (Submodule.subset_span ⟨0, by rw [unitaryZPow_zero, ContinuousLinearMap.id_apply]⟩)

lemma isClosed_cyclicUnitarySubspace (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (e : H) :
    IsClosed (cyclicUnitarySubspace U hU e : Set H) :=
  Submodule.isClosed_topologicalClosure _

lemma unitaryZPow_mem_cyclicUnitarySubspace (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    (e : H) (k : ℤ) : unitaryZPow U hU k e ∈ cyclicUnitarySubspace U hU e :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩)

lemma map_mem_cyclicUnitarySubspace (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (e : H) :
    (∀ w ∈ cyclicUnitarySubspace U hU e, U w ∈ cyclicUnitarySubspace U hU e) ∧
      (∀ w ∈ cyclicUnitarySubspace U hU e, star U w ∈ cyclicUnitarySubspace U hU e) := by
  let M := cyclicUnitarySubspace U hU e
  have hM : IsClosed (M : Set H) := Submodule.isClosed_topologicalClosure _
  refine ⟨?_, ?_⟩
  · have hle : M ≤ M.comap U.toLinearMap := by
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
        (hM.preimage U.continuous)
      rintro _ ⟨k, rfl⟩
      change U (unitaryZPow U hU k e) ∈ M
      have hUeq : U (unitaryZPow U hU k e) = unitaryZPow U hU (1 + k) e := by
        rw [unitaryZPow_add, mul_apply_eq_comp, unitaryZPow_one]
      rw [hUeq]
      exact unitaryZPow_mem_cyclicUnitarySubspace U hU e (1 + k)
    exact fun w hw ↦ hle hw
  · have hle : M ≤ M.comap (star U).toLinearMap := by
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
        (hM.preimage (ContinuousLinearMap.continuous (star U)))
      rintro _ ⟨k, rfl⟩
      change (star U) (unitaryZPow U hU k e) ∈ M
      have hUeq : (star U) (unitaryZPow U hU k e) = unitaryZPow U hU (-1 + k) e := by
        rw [unitaryZPow_add, mul_apply_eq_comp, unitaryZPow_neg_one]
      rw [hUeq]
      exact unitaryZPow_mem_cyclicUnitarySubspace U hU e (-1 + k)
    exact fun w hw ↦ hle hw

private lemma unitaryCircleRep_mem_cyclicUnitarySubspace (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H)) (e : H) (f : C(Metric.sphere (0 : ℂ) 1, ℂ)) :
    ∀ w ∈ cyclicUnitarySubspace U hU e,
      unitaryCircleRep U hU f w ∈ cyclicUnitarySubspace U hU e := by
  let M := cyclicUnitarySubspace U hU e
  have hM : IsClosed (M : Set H) := Submodule.isClosed_topologicalClosure _
  obtain ⟨hU_mem, hUstar_mem⟩ := map_mem_cyclicUnitarySubspace U hU e
  induction f using ContinuousMap.induction_on_of_compact with
  | const r =>
    intro w hw
    have hconst : ContinuousMap.const (Metric.sphere (0 : ℂ) 1) r =
        algebraMap ℂ C(Metric.sphere (0 : ℂ) 1, ℂ) r := rfl
    rw [hconst, AlgHomClass.commutes, Algebra.algebraMap_eq_smul_one,
      smul_apply, one_apply_eq_self]
    exact M.smul_mem r hw
  | id =>
    intro w hw
    have hid : ContinuousMap.restrict (Metric.sphere (0 : ℂ) 1) (ContinuousMap.id ℂ) =
        ⟨Subtype.val, continuous_subtype_val⟩ := rfl
    rw [hid, unitaryCircleRep_id]
    exact hU_mem w hw
  | star_id =>
    intro w hw
    have hstar : star (ContinuousMap.restrict (Metric.sphere (0 : ℂ) 1) (ContinuousMap.id ℂ)) =
        ⟨fun z ↦ star (z : ℂ), continuous_star.comp continuous_subtype_val⟩ := rfl
    rw [hstar, unitaryCircleRep_star]
    exact hUstar_mem w hw
  | add f g ihf ihg =>
    intro w hw
    rw [map_add, add_apply]
    exact M.add_mem (ihf w hw) (ihg w hw)
  | mul f g ihf ihg =>
    intro w hw
    rw [map_mul, mul_apply_eq_comp]
    exact ihf _ (ihg w hw)
  | frequently f hfreq =>
    intro w hw
    let S : Set C(Metric.sphere (0 : ℂ) 1, ℂ) := {g | unitaryCircleRep U hU g w ∈ M}
    have hS : IsClosed S := by
      have heq : S = {g | (unitarySpectralPVM U hU).integral
          (BoundedBorelFunction.ofContinuousMap g) w ∈ M} := by
        ext g
        simp only [S, Set.mem_ofPred_eq, unitarySpectralPVM_integral_continuous]
      rw [heq]
      exact hM.preimage (((ContinuousLinearMap.apply ℂ H w).continuous.comp
        (unitarySpectralPVM U hU).continuous_integral).comp
        BoundedBorelFunction.isometry_ofContinuousMap.continuous)
    have hf_mem : f ∈ closure S :=
      mem_closure_iff_frequently.mpr (hfreq.mono fun _ hg ↦ hg w hw)
    rwa [hS.closure_eq] at hf_mem

private def restrictLp {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {B : Set X} (hB : MeasurableSet B) (φ : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  ((Lp.memLp φ).indicator hB.nullMeasurableSet).toLp (B.indicator (φ : X → ℂ))

private lemma restrictLp_coeFn {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {B : Set X} (hB : MeasurableSet B) (φ : Lp ℂ 2 μ) :
    (restrictLp μ hB φ : X → ℂ) =ᵐ[μ] B.indicator (φ : X → ℂ) :=
  ((Lp.memLp φ).indicator hB.nullMeasurableSet).coeFn_toLp

private lemma restrictLp_sub {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {B : Set X} (hB : MeasurableSet B) (f g : Lp ℂ 2 μ) :
    restrictLp μ hB f - restrictLp μ hB g = restrictLp μ hB (f - g) := by
  ext1
  filter_upwards [Lp.coeFn_sub (restrictLp μ hB f) (restrictLp μ hB g),
    restrictLp_coeFn μ hB f, restrictLp_coeFn μ hB g,
    restrictLp_coeFn μ hB (f - g), Lp.coeFn_sub f g] with z h1 h2 h3 h4 h5
  rw [h1, Pi.sub_apply, h2, h3, h4]
  by_cases hz : z ∈ B
  · simp only [hz, Set.indicator_of_mem]
    exact h5.symm
  · simp [hz]

private lemma norm_restrictLp_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {B : Set X} (hB : MeasurableSet B) (φ : Lp ℂ 2 μ) :
    ‖restrictLp μ hB φ‖ ≤ ‖φ‖ := by
  rw [restrictLp, Lp.norm_toLp _ ((Lp.memLp φ).indicator hB.nullMeasurableSet), Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top φ)
    (eLpNorm_indicator_le (φ : X → ℂ) hB.nullMeasurableSet)

private lemma norm_sub_integral_continuous_indicator (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H)) (e : H) {B : Set (Metric.sphere (0 : ℂ) 1)}
    (hB : MeasurableSet B) (f : C(Metric.sphere (0 : ℂ) 1, ℂ)) :
    ‖unitaryCircleRep U hU f e - (unitarySpectralPVM U hU).proj B hB e‖ =
      ‖ContinuousMap.toLp 2 ((unitarySpectralPVM U hU).diag e) ℂ f -
        indicatorConstLp 2 hB (measure_ne_top ((unitarySpectralPVM U hU).diag e) B) (1 : ℂ)‖ := by
  let P := unitarySpectralPVM U hU
  let μ := P.diag e
  let χ : Lp ℂ 2 μ := indicatorConstLp 2 hB (measure_ne_top μ B) (1 : ℂ)
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.ofReal_inj]
  have h1 : ((‖unitaryCircleRep U hU f e - P.proj B hB e‖ ^ 2 : ℝ) : ℂ) =
      ((∫ z : Metric.sphere (0 : ℂ) 1, ‖f z - B.indicator (fun _ ↦ (1 : ℂ)) z‖ ^ 2 ∂μ : ℝ) :
        ℂ) := by
    have hsub : unitaryCircleRep U hU f e - P.proj B hB e =
        P.integral (BoundedBorelFunction.ofContinuousMap f -
          BoundedBorelFunction.indicator B hB 1) e := by
      rw [map_sub, sub_apply, unitarySpectralPVM_integral_continuous,
        P.integral_indicator hB]
    rw [hsub, P.norm_sq_integral_apply]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    simp only [BoundedBorelFunction.sub_apply, BoundedBorelFunction.ofContinuousMap_apply,
      BoundedBorelFunction.indicator_apply]
    by_cases hz : z ∈ B <;> simp [hz]
  have h2 : ((‖ContinuousMap.toLp 2 μ ℂ f - χ‖ ^ 2 : ℝ) : ℂ) =
      ((∫ z : Metric.sphere (0 : ℂ) 1, ‖f z - B.indicator (fun _ ↦ (1 : ℂ)) z‖ ^ 2 ∂μ : ℝ) :
        ℂ) := by
    rw [ofReal_norm_sq_eq_inner, L2.inner_def, ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (ContinuousMap.toLp 2 μ ℂ f) χ,
      ContinuousMap.coeFn_toLp (𝕜 := ℂ) (E := ℂ) (p := 2) (μ := μ) f,
      indicatorConstLp_coeFn (E := ℂ) (p := 2) (hs := hB)
        (hμs := measure_ne_top μ B) (c := (1 : ℂ))] with z hsub hf hχ
    rw [hsub, Pi.sub_apply, hf, hχ, ← ofReal_norm_sq_eq_inner]
  rw [h1, h2]

/-- On any vector `e`, the closed two-sided unitary orbit `cyclicUnitarySubspace U hU e` coincides
with the closed spectral projection span `cyclicPVMSubspace (unitarySpectralPVM U hU) e`. -/
theorem cyclicUnitarySubspace_eq_cyclicPVMSubspace (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H)) (e : H) :
    cyclicUnitarySubspace U hU e = cyclicPVMSubspace (unitarySpectralPVM U hU) e := by
  let P := unitarySpectralPVM U hU
  refine le_antisymm ?_ ?_
  · refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (Submodule.isClosed_topologicalClosure _)
    rintro _ ⟨k, rfl⟩
    let g : C(Metric.sphere (0 : ℂ) 1, ℂ) :=
      ⟨fun z ↦ (z : ℂ) ^ k, continuous_subtype_val.zpow₀ k fun z ↦
        Or.inl (norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp z.2]; exact one_ne_zero))⟩
    rw [unitaryZPow_def, ← unitarySpectralPVM_integral_zpow U hU k]
    have hmem := P.integral_apply_mem_topologicalClosure_span_proj (Set.mem_singleton e)
      (BoundedBorelFunction.ofContinuousMap g)
    have hset : {w : H | ∃ (B : Set (Metric.sphere (0 : ℂ) 1)) (hB : MeasurableSet B),
        ∃ u ∈ ({e} : Set H), w = P.proj B hB u} =
        {w : H | ∃ (B : Set (Metric.sphere (0 : ℂ) 1)) (hB : MeasurableSet B),
          w = P.proj B hB e} := by
      ext w
      simp
    change (P.integral (BoundedBorelFunction.ofContinuousMap g)) e ∈ cyclicPVMSubspace P e
    rw [cyclicPVMSubspace, ← hset]
    exact hmem
  · let M := cyclicUnitarySubspace U hU e
    have hM : IsClosed (M : Set H) := Submodule.isClosed_topologicalClosure _
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hM
    rintro _ ⟨B, hB, rfl⟩
    change P.proj B hB e ∈ (M : Set H)
    rw [← hM.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    let μ := P.diag e
    let χ : Lp ℂ 2 μ := indicatorConstLp 2 hB (measure_ne_top μ B) (1 : ℂ)
    obtain ⟨f, hf⟩ :=
      (ContinuousMap.toLp_denseRange (p := 2) (𝕜 := ℂ) ℂ μ (by norm_num)).exists_dist_lt χ hε
    refine ⟨unitaryCircleRep U hU f e,
      unitaryCircleRep_mem_cyclicUnitarySubspace U hU e f e (mem_cyclicUnitarySubspace_self U hU e),
      ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    rw [dist_comm, dist_eq_norm] at hf
    exact (norm_sub_integral_continuous_indicator U hU e hB f).trans_lt hf

/-- Equivalence between unitary cyclicity and projection-valued spectral measure cyclicity. -/
theorem isCyclicUnitaryVector_iff_isCyclicPVMVector (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H)) (v : H) :
    IsCyclicUnitaryVector U hU v ↔ IsCyclicPVMVector (unitarySpectralPVM U hU) v := by
  change cyclicUnitarySubspace U hU v = ⊤ ↔ cyclicPVMSubspace (unitarySpectralPVM U hU) v = ⊤
  rw [cyclicUnitarySubspace_eq_cyclicPVMSubspace]

end UnitaryCyclicity

/-! ### 2. Wiener's Doubly Invariant Subspace Theorem -/

section WienerProjection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma commute_starProjection_of_doublyInvariant (U : H →L[ℂ] H)
    (M : Submodule ℂ H) [M.HasOrthogonalProjection]
    (hU : ∀ w ∈ M, U w ∈ M) (hUstar : ∀ w ∈ M, star U w ∈ M) :
    Commute M.starProjection U ∧ Commute M.starProjection (star U) := by
  have hcomm : ∀ V : H →L[ℂ] H, (∀ w ∈ M, V w ∈ M) → (∀ w ∈ M, V.adjoint w ∈ M) →
      Commute M.starProjection V := by
    intro V hV hVadj
    ext x
    change M.starProjection (V x) = V (M.starProjection x)
    refine M.eq_starProjection_of_mem_orthogonal (hV _ (M.starProjection_apply_mem x)) ?_
    rw [Submodule.mem_orthogonal]
    intro k hk
    have hdiff : V x - V (M.starProjection x) = V (x - M.starProjection x) := (map_sub V _ _).symm
    rw [hdiff, ← ContinuousLinearMap.adjoint_inner_left]
    exact (Submodule.mem_orthogonal M _).mp (M.sub_starProjection_mem_orthogonal x) _ (hVadj k hk)
  refine ⟨hcomm U hU ?_, hcomm (star U) hUstar ?_⟩
  · simpa [ContinuousLinearMap.star_eq_adjoint] using hUstar
  · simpa [ContinuousLinearMap.star_eq_adjoint] using hU

private lemma commute_starProjection_unitarySpectralPVM (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H)) (M : Submodule ℂ H) [M.HasOrthogonalProjection]
    (hU_mem : ∀ w ∈ M, U w ∈ M) (hUstar_mem : ∀ w ∈ M, star U w ∈ M) :
    ∀ (B : Set (Metric.sphere (0 : ℂ) 1)) (hB : MeasurableSet B),
      Commute M.starProjection ((unitarySpectralPVM U hU).proj B hB) := by
  obtain ⟨hcU, hcStar⟩ := commute_starProjection_of_doublyInvariant U M hU_mem hUstar_mem
  rw [unitarySpectralPVM_def, ProjValMeasure.forall_commute_proj_ofRepresentation_iff]
  intro f
  induction f using ContinuousMap.induction_on_of_compact with
  | const r =>
    have hconst : ContinuousMap.const (Metric.sphere (0 : ℂ) 1) r =
        algebraMap ℂ C(Metric.sphere (0 : ℂ) 1, ℂ) r := rfl
    rw [hconst, AlgHomClass.commutes, Algebra.algebraMap_eq_smul_one]
    exact Commute.smul_right (Commute.one_right _) r
  | id =>
    have hid : ContinuousMap.restrict (Metric.sphere (0 : ℂ) 1) (ContinuousMap.id ℂ) =
        ⟨Subtype.val, continuous_subtype_val⟩ := rfl
    rw [hid, unitaryCircleRep_id]
    exact hcU
  | star_id =>
    have hstar : star (ContinuousMap.restrict (Metric.sphere (0 : ℂ) 1) (ContinuousMap.id ℂ)) =
        ⟨fun z ↦ star (z : ℂ), continuous_star.comp continuous_subtype_val⟩ := rfl
    rw [hstar, unitaryCircleRep_star]
    exact hcStar
  | add f g ihf ihg =>
    rw [map_add]
    exact ihf.add_right ihg
  | mul f g ihf ihg =>
    rw [map_mul]
    exact ihf.mul_right ihg
  | frequently f hfreq =>
    let S : Set C(Metric.sphere (0 : ℂ) 1, ℂ) :=
      {g | Commute M.starProjection (unitaryCircleRep U hU g)}
    have hS : IsClosed S := by
      have heq : S = {g | M.starProjection * (unitarySpectralPVM U hU).integral
          (BoundedBorelFunction.ofContinuousMap g) =
          (unitarySpectralPVM U hU).integral (BoundedBorelFunction.ofContinuousMap g) *
            M.starProjection} := by
        ext g
        simp only [S, Commute, SemiconjBy, Set.mem_ofPred_eq,
          unitarySpectralPVM_integral_continuous]
      rw [heq]
      have hcont : Continuous fun g : C(Metric.sphere (0 : ℂ) 1, ℂ) ↦
          (unitarySpectralPVM U hU).integral (BoundedBorelFunction.ofContinuousMap g) :=
        (unitarySpectralPVM U hU).continuous_integral.comp
          BoundedBorelFunction.isometry_ofContinuousMap.continuous
      exact isClosed_eq (continuous_const.mul hcont) (hcont.mul continuous_const)
    change f ∈ S
    rw [← hS.closure_eq]
    exact mem_closure_iff_frequently.mpr hfreq

private lemma proj_unitaryCircleRep_eq (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H)) (e : H) {B : Set (Metric.sphere (0 : ℂ) 1)}
    (hB : MeasurableSet B) (f : C(Metric.sphere (0 : ℂ) 1, ℂ)) :
    (unitarySpectralPVM U hU).proj B hB (unitaryCircleRep U hU f e) =
      (unitarySpectralPVM U hU).integral
        (BoundedBorelFunction.indicator B hB 1 * BoundedBorelFunction.ofContinuousMap f) e := by
  rw [← unitarySpectralPVM_integral_continuous U hU f,
    ← (unitarySpectralPVM U hU).integral_indicator hB, ← mul_apply_eq_comp, ← map_mul]

private lemma inner_proj_unitaryCircleRep (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H)) (e : H) {B : Set (Metric.sphere (0 : ℂ) 1)}
    (hB : MeasurableSet B) (f : C(Metric.sphere (0 : ℂ) 1, ℂ)) :
    ⟪(unitarySpectralPVM U hU).proj B hB e, unitaryCircleRep U hU f e⟫_ℂ =
      ∫ z in B, f z ∂((unitarySpectralPVM U hU).diag e) := by
  let P := unitarySpectralPVM U hU
  have hcomm : Commute (P.proj B hB)
      (P.integral (BoundedBorelFunction.ofContinuousMap f)) :=
    (P.forall_commute_integral_iff (P.proj B hB)).mpr
      (fun B' hB' ↦ P.proj_mul_comm B B' hB hB')
      (BoundedBorelFunction.ofContinuousMap f)
  have hadj : ⟪P.proj B hB e, unitaryCircleRep U hU f e⟫_ℂ =
      ⟪e, P.integral (BoundedBorelFunction.indicator B hB 1 *
        BoundedBorelFunction.ofContinuousMap f) e⟫_ℂ := by
    rw [← unitarySpectralPVM_integral_continuous U hU f,
      ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      (P.isSelfAdjoint_proj B hB).star_eq, ← mul_apply_eq_comp, hcomm.eq,
      ← P.integral_indicator hB, ← map_mul, mul_comm]
  rw [hadj, ← P.integral_diag_eq_inner_integral,
    ← integral_indicator (μ := P.diag e) hB]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  simp only [BoundedBorelFunction.mul_apply, BoundedBorelFunction.indicator_apply,
    BoundedBorelFunction.ofContinuousMap_apply]
  by_cases hz : z ∈ B <;> simp [hz]

private lemma norm_sq_proj_unitaryCircleRep (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H)) (e : H) {B : Set (Metric.sphere (0 : ℂ) 1)}
    (hB : MeasurableSet B) (f : C(Metric.sphere (0 : ℂ) 1, ℂ)) :
    ((‖(unitarySpectralPVM U hU).proj B hB (unitaryCircleRep U hU f e)‖ ^ 2 : ℝ) : ℂ) =
      ∫ z in B, ((‖f z‖ ^ 2 : ℝ) : ℂ) ∂((unitarySpectralPVM U hU).diag e) := by
  let P := unitarySpectralPVM U hU
  rw [proj_unitaryCircleRep_eq, P.norm_sq_integral_apply, ← integral_complex_ofReal,
    ← integral_indicator (μ := P.diag e) hB]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  simp only [BoundedBorelFunction.mul_apply, BoundedBorelFunction.indicator_apply,
    BoundedBorelFunction.ofContinuousMap_apply]
  by_cases hz : z ∈ B <;> simp [hz]

/-- **Wiener's Doubly Invariant Subspace Theorem**: on any cyclic subspace
`cyclicUnitarySubspace U hU e`, the orthogonal projection onto any closed doubly `U`-invariant
subspace `M ≤ cyclicUnitarySubspace U hU e` coincides with a spectral projection
`(unitarySpectralPVM U hU).proj B hB` for some Borel subset `B` of the unit circle. -/
theorem exists_proj_eq_starProjection_on_cyclicUnitarySubspace (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H)) (e : H) (M : Submodule ℂ H) [M.HasOrthogonalProjection]
    (hM_le : M ≤ cyclicUnitarySubspace U hU e)
    (hU_mem : ∀ w ∈ M, U w ∈ M) (hUstar_mem : ∀ w ∈ M, star U w ∈ M) :
    ∃ (B : Set (Metric.sphere (0 : ℂ) 1)) (hB : MeasurableSet B),
      ∀ w ∈ cyclicUnitarySubspace U hU e,
        M.starProjection w = (unitarySpectralPVM U hU).proj B hB w := by
  let P := unitarySpectralPVM U hU
  let μ := P.diag e
  let x := M.starProjection e
  have hx_mem : x ∈ cyclicUnitarySubspace U hU e := hM_le (M.starProjection_apply_mem e)
  have hdense_range : x ∈ closure (Set.range fun f : C(Metric.sphere (0 : ℂ) 1, ℂ) ↦
      unitaryCircleRep U hU f e) := by
    let R : Submodule ℂ H :=
      { carrier := Set.range fun f : C(Metric.sphere (0 : ℂ) 1, ℂ) ↦ unitaryCircleRep U hU f e
        zero_mem' := ⟨0, by simp⟩
        add_mem' := by rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩; exact ⟨f + g, by simp⟩
        smul_mem' := by
          rintro c _ ⟨f, rfl⟩
          exact ⟨c • f, by simp⟩ }
    have hsub : cyclicUnitarySubspace U hU e ≤ R.topologicalClosure := by
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
        (Submodule.isClosed_topologicalClosure R)
      rintro _ ⟨k, rfl⟩
      let g : C(Metric.sphere (0 : ℂ) 1, ℂ) :=
        ⟨fun z ↦ (z : ℂ) ^ k, continuous_subtype_val.zpow₀ k fun z ↦
          Or.inl (norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp z.2]; exact one_ne_zero))⟩
      refine Submodule.le_topologicalClosure R ⟨g, ?_⟩
      dsimp only
      rw [unitaryCircleRep_zpow, ← unitaryZPow_def]
    exact hsub hx_mem
  obtain ⟨u, hu_range, hu_tendsto⟩ := mem_closure_iff_seq_limit.mp hdense_range
  choose f hf using hu_range
  have hf_tendsto : Tendsto (fun n ↦ unitaryCircleRep U hU (f n) e) atTop (𝓝 x) := by
    simpa only [hf] using hu_tendsto
  have hf_cauchy : CauchySeq (fun n ↦ ContinuousMap.toLp 2 μ ℂ (f n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hf_tendsto.cauchySeq ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hdist_eq : dist (ContinuousMap.toLp 2 μ ℂ (f m)) (ContinuousMap.toLp 2 μ ℂ (f n)) =
        dist (unitaryCircleRep U hU (f m) e) (unitaryCircleRep U hU (f n) e) := by
      rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
        ← Complex.ofReal_inj]
      have hsub_op : unitaryCircleRep U hU (f m) e - unitaryCircleRep U hU (f n) e =
          P.integral (BoundedBorelFunction.ofContinuousMap (f m - f n)) e := by
        rw [← unitarySpectralPVM_integral_continuous U hU (f m),
          ← unitarySpectralPVM_integral_continuous U hU (f n), map_sub, map_sub, sub_apply]
      have hL : ((‖unitaryCircleRep U hU (f m) e - unitaryCircleRep U hU (f n) e‖ ^ 2 : ℝ) : ℂ) =
          ((∫ z, ‖(f m - f n) z‖ ^ 2 ∂μ : ℝ) : ℂ) := by
        rw [hsub_op, P.norm_sq_integral_apply]
        simp [P, μ]
      have hR : ((‖ContinuousMap.toLp 2 μ ℂ (f m) - ContinuousMap.toLp 2 μ ℂ (f n)‖ ^ 2 : ℝ) :
          ℂ) = ((∫ z, ‖(f m - f n) z‖ ^ 2 ∂μ : ℝ) : ℂ) := by
        rw [ofReal_norm_sq_eq_inner, L2.inner_def, ← integral_complex_ofReal]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (ContinuousMap.toLp 2 μ ℂ (f m))
            (ContinuousMap.toLp 2 μ ℂ (f n)),
          ContinuousMap.coeFn_toLp (𝕜 := ℂ) (E := ℂ) (p := 2) (μ := μ) (f m),
          ContinuousMap.coeFn_toLp (𝕜 := ℂ) (E := ℂ) (p := 2) (μ := μ) (f n)]
          with z hsub hfm hfn
        rw [hsub, Pi.sub_apply, hfm, hfn, ← ofReal_norm_sq_eq_inner]
        rfl
      exact hR.trans hL.symm
    rw [hdist_eq]
    exact hN m hm n hn
  obtain ⟨φ, hφ_lim⟩ := cauchySeq_tendsto_of_complete hf_cauchy
  have hset_int : ∀ B : Set (Metric.sphere (0 : ℂ) 1), MeasurableSet B →
      ∫ z in B, (φ z : ℂ) ∂μ = ∫ z in B, ((‖(φ z : ℂ)‖ ^ 2 : ℝ) : ℂ) ∂μ := by
    intro B hB
    let χ : Lp ℂ 2 μ := indicatorConstLp 2 hB (measure_ne_top μ B) (1 : ℂ)
    have hlim1 : Tendsto (fun n ↦ ⟪P.proj B hB e, unitaryCircleRep U hU (f n) e⟫_ℂ)
        atTop (𝓝 ⟪P.proj B hB e, x⟫_ℂ) :=
      (continuous_const.inner continuous_id).continuousAt.tendsto.comp hf_tendsto
    have hlim1' : Tendsto (fun n ↦ ⟪P.proj B hB e, unitaryCircleRep U hU (f n) e⟫_ℂ)
        atTop (𝓝 (∫ z in B, (φ z : ℂ) ∂μ)) := by
      have heq_in : ∀ n, ⟪P.proj B hB e, unitaryCircleRep U hU (f n) e⟫_ℂ =
          ⟪χ, ContinuousMap.toLp 2 μ ℂ (f n)⟫_ℂ := fun n ↦ by
        rw [inner_proj_unitaryCircleRep U hU e hB (f n), L2.inner_def,
          ← integral_indicator (μ := μ) hB]
        refine integral_congr_ae ?_
        filter_upwards [indicatorConstLp_coeFn (E := ℂ) (p := 2) (hs := hB)
            (hμs := measure_ne_top μ B) (c := (1 : ℂ)),
          ContinuousMap.coeFn_toLp (𝕜 := ℂ) (E := ℂ) (p := 2) (μ := μ) (f n)] with z hχ hz
        rw [hχ, hz, RCLike.inner_apply]
        by_cases hzB : z ∈ B <;> simp [hzB]
      have hφ_in : ⟪χ, φ⟫_ℂ = ∫ z in B, (φ z : ℂ) ∂μ := by
        rw [L2.inner_def, ← integral_indicator (μ := μ) hB]
        refine integral_congr_ae ?_
        filter_upwards [indicatorConstLp_coeFn (E := ℂ) (p := 2) (hs := hB)
            (hμs := measure_ne_top μ B) (c := (1 : ℂ))] with z hχ
        rw [hχ, RCLike.inner_apply]
        by_cases hzB : z ∈ B <;> simp [hzB]
      rw [funext heq_in, ← hφ_in]
      exact (continuous_const.inner continuous_id).continuousAt.tendsto.comp hφ_lim
    have hlim2 : Tendsto (fun n ↦ ((‖P.proj B hB (unitaryCircleRep U hU (f n) e)‖ ^ 2 : ℝ) : ℂ))
        atTop (𝓝 ((‖P.proj B hB x‖ ^ 2 : ℝ) : ℂ)) := by
      have hcont : Continuous fun w : H ↦ ((‖P.proj B hB w‖ ^ 2 : ℝ) : ℂ) :=
        Complex.continuous_ofReal.comp ((P.proj B hB).continuous.norm.pow 2)
      exact hcont.continuousAt.tendsto.comp hf_tendsto
    have hlim2' : Tendsto (fun n ↦ ((‖P.proj B hB (unitaryCircleRep U hU (f n) e)‖ ^ 2 : ℝ) : ℂ))
        atTop (𝓝 (∫ z in B, ((‖(φ z : ℂ)‖ ^ 2 : ℝ) : ℂ) ∂μ)) := by
      have heq_nrm : ∀ n, ((‖P.proj B hB (unitaryCircleRep U hU (f n) e)‖ ^ 2 : ℝ) : ℂ) =
          ⟪ContinuousMap.toLp 2 μ ℂ (f n), ContinuousMap.toLp 2 μ ℂ (f n)⟫_ℂ -
            ⟪ContinuousMap.toLp 2 μ ℂ (f n) -
                restrictLp μ hB (ContinuousMap.toLp 2 μ ℂ (f n)),
              ContinuousMap.toLp 2 μ ℂ (f n) -
                restrictLp μ hB (ContinuousMap.toLp 2 μ ℂ (f n))⟫_ℂ := by
        intro n
        set g : Lp ℂ 2 μ := ContinuousMap.toLp 2 μ ℂ (f n)
        have hg_ae : (g : Metric.sphere (0 : ℂ) 1 → ℂ) =ᵐ[μ] f n :=
          ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (E := ℂ) (f n)
        rw [norm_sq_proj_unitaryCircleRep U hU e hB (f n), L2.inner_def, L2.inner_def,
          ← integral_sub (L2.integrable_inner g g)
            (L2.integrable_inner (g - restrictLp μ hB g) (g - restrictLp μ hB g)),
          ← integral_indicator (μ := μ) hB]
        refine integral_congr_ae ?_
        filter_upwards [restrictLp_coeFn μ hB g, Lp.coeFn_sub g (restrictLp μ hB g),
          hg_ae] with z hgB hsub hg
        rw [hsub, Pi.sub_apply, hgB, RCLike.inner_apply, RCLike.inner_apply]
        by_cases hzB : z ∈ B <;> simp [hzB, hg, Complex.mul_conj']
      have hφ_nrm : ⟪φ, φ⟫_ℂ - ⟪φ - restrictLp μ hB φ, φ - restrictLp μ hB φ⟫_ℂ =
          ∫ z in B, ((‖(φ z : ℂ)‖ ^ 2 : ℝ) : ℂ) ∂μ := by
        rw [L2.inner_def, L2.inner_def, ← integral_sub (L2.integrable_inner φ φ)
          (L2.integrable_inner _ _), ← integral_indicator (μ := μ) hB]
        refine integral_congr_ae ?_
        filter_upwards [restrictLp_coeFn μ hB φ,
          Lp.coeFn_sub φ (restrictLp μ hB φ)] with z h1 h2
        rw [h2, Pi.sub_apply, h1, RCLike.inner_apply, RCLike.inner_apply]
        by_cases hzB : z ∈ B <;> simp [hzB, Complex.mul_conj']
      have hind_lim : Tendsto (fun n ↦ restrictLp μ hB (ContinuousMap.toLp 2 μ ℂ (f n)))
          atTop (𝓝 (restrictLp μ hB φ)) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        filter_upwards [Metric.tendsto_nhds.mp hφ_lim ε hε] with n hn
        rw [dist_eq_norm, restrictLp_sub]
        exact (norm_restrictLp_le μ hB _).trans_lt (by simpa [dist_eq_norm] using hn)
      rw [funext heq_nrm, ← hφ_nrm]
      exact (continuous_id.inner continuous_id).continuousAt.tendsto.comp hφ_lim |>.sub
        ((continuous_id.inner continuous_id).continuousAt.tendsto.comp (hφ_lim.sub hind_lim))
    have hcommB : Commute M.starProjection (P.proj B hB) :=
      commute_starProjection_unitarySpectralPVM U hU M hU_mem hUstar_mem B hB
    have hinner_eq : ⟪P.proj B hB e, x⟫_ℂ = ((‖P.proj B hB x‖ ^ 2 : ℝ) : ℂ) := by
      have hx_mem : x ∈ M := M.starProjection_apply_mem e
      have horth_e : ⟪P.proj B hB e - M.starProjection (P.proj B hB e), x⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal' M _).mp
          (M.sub_starProjection_mem_orthogonal (P.proj B hB e)) x hx_mem
      have hcomm_apply : M.starProjection (P.proj B hB e) = P.proj B hB x := by
        change (M.starProjection * P.proj B hB) e = P.proj B hB (M.starProjection e)
        rw [hcommB.eq, mul_apply_eq_comp]
      calc
        ⟪P.proj B hB e, x⟫_ℂ
            = ⟪P.proj B hB e - M.starProjection (P.proj B hB e) +
                M.starProjection (P.proj B hB e), x⟫_ℂ := by rw [sub_add_cancel]
        _ = ⟪P.proj B hB e - M.starProjection (P.proj B hB e), x⟫_ℂ +
              ⟪M.starProjection (P.proj B hB e), x⟫_ℂ := inner_add_left _ _ _
        _ = ⟪P.proj B hB x, x⟫_ℂ := by rw [horth_e, zero_add, hcomm_apply]
        _ = (((P.diag x B).toReal : ℝ) : ℂ) := P.inner_proj_apply_left B hB x
        _ = ((‖P.proj B hB x‖ ^ 2 : ℝ) : ℂ) := by rw [P.norm_sq_proj_apply B hB x]
    rw [tendsto_nhds_unique hlim1' hlim1, tendsto_nhds_unique hlim2' hlim2, hinner_eq]
  have hφ_ae : AEStronglyMeasurable (φ : Metric.sphere (0 : ℂ) 1 → ℂ) μ :=
    Lp.aestronglyMeasurable φ
  let φ₀ : Metric.sphere (0 : ℂ) 1 → ℂ := hφ_ae.mk φ
  have hφ₀_meas : Measurable φ₀ := hφ_ae.measurable_mk
  have hφ₀_ae : (φ : Metric.sphere (0 : ℂ) 1 → ℂ) =ᵐ[μ] φ₀ := hφ_ae.ae_eq_mk
  have hae_idem : φ₀ =ᵐ[μ] fun z ↦ ((‖φ₀ z‖ ^ 2 : ℝ) : ℂ) := by
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
      (fun _ _ _ ↦ (((Lp.memLp φ).integrable one_le_two).congr hφ₀_ae).integrableOn)
      (fun _ _ _ ↦ (((Lp.memLp φ).norm.integrable_sq.ofReal).congr
        (hφ₀_ae.mono fun z hz ↦ by simp [hz])).integrableOn) ?_
    intro s hs _
    have hL : ∫ z in s, φ₀ z ∂μ = ∫ z in s, (φ z : ℂ) ∂μ :=
      setIntegral_congr_ae hs (hφ₀_ae.symm.mono fun _ h _ ↦ h)
    have hR : ∫ z in s, ((‖φ₀ z‖ ^ 2 : ℝ) : ℂ) ∂μ =
        ∫ z in s, ((‖(φ z : ℂ)‖ ^ 2 : ℝ) : ℂ) ∂μ :=
      setIntegral_congr_ae hs (hφ₀_ae.symm.mono fun z hz _ ↦ by simp [hz])
    rw [hL, hR, hset_int s hs]
  let E : Set (Metric.sphere (0 : ℂ) 1) := {z | (1 / 2 : ℝ) ≤ (φ₀ z).re}
  have hE : MeasurableSet E :=
    measurableSet_le measurable_const (Complex.continuous_re.measurable.comp hφ₀_meas)
  have hae_ind : (φ : Metric.sphere (0 : ℂ) 1 → ℂ) =ᵐ[μ] E.indicator (fun _ ↦ (1 : ℂ)) := by
    refine hφ₀_ae.trans ?_
    filter_upwards [hae_idem] with z hz
    have him : (φ₀ z).im = 0 := by
      have := congrArg Complex.im hz
      simpa only [Complex.ofReal_im] using this
    have hre_sq : (φ₀ z).re = (φ₀ z).re ^ 2 := by
      have h1 : (φ₀ z).re = ‖φ₀ z‖ ^ 2 := by
        simpa only [Complex.ofReal_re] using congrArg Complex.re hz
      have hnrm : ‖φ₀ z‖ ^ 2 = (φ₀ z).re ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, him, mul_zero, add_zero, sq]
      exact h1.trans hnrm
    have h01 : (φ₀ z).re = 0 ∨ (φ₀ z).re = 1 := by
      have hfac : (φ₀ z).re * ((φ₀ z).re - 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    rcases h01 with h0 | h1
    · have hnot : z ∉ E := by simp [E, h0]
      rw [Set.indicator_of_notMem hnot]
      exact Complex.ext h0 him
    · have hmem : z ∈ E := by simp [E, h1]; norm_num
      rw [Set.indicator_of_mem hmem]
      exact Complex.ext h1 him
  have hx_eq : x = P.proj E hE e := by
    have hlim_proj : Tendsto (fun n ↦ unitaryCircleRep U hU (f n) e)
        atTop (𝓝 (P.proj E hE e)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hφ_eq : φ = indicatorConstLp 2 hE (measure_ne_top μ E) (1 : ℂ) := by
        ext1
        exact hae_ind.trans
          (indicatorConstLp_coeFn (E := ℂ) (p := 2) (hs := hE)
            (hμs := measure_ne_top μ E) (c := (1 : ℂ))).symm
      rw [hφ_eq, Metric.tendsto_nhds] at hφ_lim
      filter_upwards [hφ_lim ε hε] with n hn
      rw [dist_eq_norm] at hn ⊢
      exact (norm_sub_integral_continuous_indicator U hU e hE (f n)).trans_lt hn
    exact tendsto_nhds_unique hf_tendsto hlim_proj
  refine ⟨E, hE, fun w hw ↦ ?_⟩
  let S : Submodule ℂ H :=
    { carrier := {w : H | M.starProjection w = P.proj E hE w}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb ↦ by
        simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢
        rw [ha, hb]
      smul_mem' := fun c {a} ha ↦ by
        simp only [Set.mem_ofPred_eq, map_smul] at ha ⊢; rw [ha] }
  have hS : IsClosed (S : Set H) := isClosed_eq M.starProjection.continuous (P.proj E hE).continuous
  have hsub : cyclicUnitarySubspace U hU e ≤ S := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hS
    rintro _ ⟨k, rfl⟩
    let g : C(Metric.sphere (0 : ℂ) 1, ℂ) :=
      ⟨fun z ↦ (z : ℂ) ^ k, continuous_subtype_val.zpow₀ k fun z ↦
        Or.inl (norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp z.2]; exact one_ne_zero))⟩
    have hg : unitaryCircleRep U hU g = unitaryZPow U hU k := unitaryCircleRep_zpow U hU k
    change M.starProjection (unitaryZPow U hU k e) = P.proj E hE (unitaryZPow U hU k e)
    rw [← hg]
    have hcomm_g : Commute M.starProjection (unitaryCircleRep U hU g) := by
      have hcomm_all := commute_starProjection_unitarySpectralPVM U hU M hU_mem hUstar_mem
      rw [unitarySpectralPVM_def, ProjValMeasure.forall_commute_proj_ofRepresentation_iff]
        at hcomm_all
      exact hcomm_all g
    have hcomm_E : Commute (P.proj E hE) (unitaryCircleRep U hU g) := by
      have hcomm_all :=
        (P.forall_commute_integral_iff (P.proj E hE)).mpr (fun B' hB' ↦ P.proj_mul_comm E B' hE hB')
      rw [← unitarySpectralPVM_integral_continuous U hU g]
      exact hcomm_all (BoundedBorelFunction.ofContinuousMap g)
    calc
      M.starProjection (unitaryCircleRep U hU g e)
          = (M.starProjection * unitaryCircleRep U hU g) e := rfl
      _ = (unitaryCircleRep U hU g * M.starProjection) e := by rw [hcomm_g.eq]
      _ = unitaryCircleRep U hU g (P.proj E hE e) := by rw [mul_apply_eq_comp, ← hx_eq]
      _ = (unitaryCircleRep U hU g * P.proj E hE) e := rfl
      _ = (P.proj E hE * unitaryCircleRep U hU g) e := by rw [hcomm_E.eq]
      _ = P.proj E hE (unitaryCircleRep U hU g e) := rfl
  exact hsub hw

/-- If a Hilbert space is exhausted by an increasing sequence of closed cyclic unitary subspaces
`Hseq n = cyclicUnitarySubspace U hU (e n)`, then `U` has simple unitary spectrum. -/
theorem hasSimpleUnitarySpectrum_of_nested_cyclicSubspaces (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H)) (Hseq : ℕ → Submodule ℂ H)
    (hmono : ∀ n : ℕ, Hseq n ≤ Hseq (n + 1))
    (hspan : (⨆ n : ℕ, Hseq n).topologicalClosure = ⊤)
    (hcyc : ∀ n : ℕ, ∃ e : H, Hseq n = cyclicUnitarySubspace U hU e) :
    HasSimpleUnitarySpectrum U hU := by
  choose e he using hcyc
  have hmono_le : ∀ {a b : ℕ}, a ≤ b → Hseq a ≤ Hseq b := fun {a b} hab ↦ by
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ m _ ih => exact ih.trans (hmono m)
  have hclosed : ∀ n : ℕ, IsClosed (Hseq n : Set H) := fun n ↦
    he n ▸ isClosed_cyclicUnitarySubspace U hU (e n)
  have hinv : ∀ n : ℕ, (∀ w ∈ Hseq n, U w ∈ Hseq n) ∧ (∀ w ∈ Hseq n, star U w ∈ Hseq n) :=
    fun n ↦ he n ▸ map_mem_cyclicUnitarySubspace U hU (e n)
  let M : ℕ → Submodule ℂ H := fun n ↦ Hseq (n + 1) ⊓ (Hseq n)ᗮ
  have hM_closed : ∀ n : ℕ, IsClosed (M n : Set H) := fun n ↦
    (hclosed (n + 1)).inter (Hseq n).isClosed_orthogonal
  have hM_inv : ∀ n : ℕ, (∀ w ∈ M n, U w ∈ M n) ∧ (∀ w ∈ M n, star U w ∈ M n) := by
    intro n
    refine ⟨fun w hw ↦ ⟨(hinv (n + 1)).1 w hw.1, ?_⟩, fun w hw ↦ ⟨(hinv (n + 1)).2 w hw.1, ?_⟩⟩
    · change U w ∈ (Hseq n)ᗮ
      rw [Submodule.mem_orthogonal]
      intro u hu
      have hustar : star U u ∈ Hseq n := (hinv n).2 u hu
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint]
      exact (Submodule.mem_orthogonal (Hseq n) w).mp hw.2 _ hustar
    · change star U w ∈ (Hseq n)ᗮ
      rw [Submodule.mem_orthogonal]
      intro u hu
      have huU : U u ∈ Hseq n := (hinv n).1 u hu
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
      exact (Submodule.mem_orthogonal (Hseq n) w).mp hw.2 _ huU
  let P := unitarySpectralPVM U hU
  have hproj_ex : ∀ n : ℕ, ∃ (B : Set (Metric.sphere (0 : ℂ) 1)) (hB : MeasurableSet B),
      ∀ w ∈ Hseq (n + 1), (M n).starProjection w = P.proj B hB w := by
    intro n
    have hM_le : M n ≤ cyclicUnitarySubspace U hU (e (n + 1)) := by
      rw [← he (n + 1)]
      exact inf_le_left
    obtain ⟨B, hB, hBw⟩ := exists_proj_eq_starProjection_on_cyclicUnitarySubspace U hU (e (n + 1))
      (M n) hM_le (hM_inv n).1 (hM_inv n).2
    exact ⟨B, hB, fun w hw ↦ hBw w (he (n + 1) ▸ hw)⟩
  choose B hB hB_eq using hproj_ex
  have hdiag_prev : ∀ (n : ℕ) {u : H}, u ∈ Hseq n → P.diag u (B n) = 0 := by
    intro n u hu
    rw [P.diag_apply_eq_zero_iff (hB n) u, ← hB_eq n u (hmono n hu)]
    exact (M n).eq_starProjection_of_mem_orthogonal (M n).zero_mem (by
      rw [sub_zero, Submodule.mem_orthogonal]
      intro w hw
      exact (Submodule.mem_orthogonal' (Hseq n) w).mp hw.2 u hu)
  have hdiag_curr : ∀ (n : ℕ) {w : H}, w ∈ M n → P.diag w (B n)ᶜ = 0 := by
    intro n w hw
    rw [← P.proj_apply_eq_self_iff_diag_compl_eq_zero (hB n) w, ← hB_eq n w hw.1]
    exact (M n).starProjection_eq_self_iff.mpr hw
  let w : ℕ → H
    | 0 => e 0
    | n + 1 => (M n).starProjection (e (n + 1))
  have hw_mem : ∀ n : ℕ, w n ∈ Hseq n := by
    intro n
    cases n with
    | zero => rw [he 0]; exact mem_cyclicUnitarySubspace_self U hU (e 0)
    | succ m => exact ((M m).starProjection_apply_mem (e (m + 1))).1
  let F : ℕ → Set (Metric.sphere (0 : ℂ) 1)
    | 0 => ⋂ k : ℕ, (B k)ᶜ
    | n + 1 => B n ∩ ⋂ k : ℕ, (B (n + 1 + k))ᶜ
  have hF : ∀ n : ℕ, MeasurableSet (F n) := by
    intro n
    cases n with
    | zero => exact MeasurableSet.iInter fun k ↦ (hB k).compl
    | succ m => exact (hB m).inter (MeasurableSet.iInter fun k ↦ (hB (m + 1 + k)).compl)
  have hF_disj : Pairwise (Function.onFun Disjoint F) := by
    intro a b hab
    wlog hlt : a < b generalizing a b
    · exact (this hab.symm (lt_of_le_of_ne (not_lt.mp hlt) hab.symm)).symm
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
    rw [Function.onFun, Set.disjoint_left]
    intro z hza hzb
    cases a with
    | zero =>
      have hbm : b = m + 1 := by omega
      rw [hbm] at hzb
      simp only [F, Set.mem_iInter, Set.mem_compl_iff] at hza hzb
      exact hza m hzb.1
    | succ a' =>
      have hbm : b = (a' + 1 + m) + 1 := by omega
      rw [hbm] at hzb
      simp only [F, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff] at hza hzb
      exact hza.2 m hzb.1
  have hproj_w : ∀ n : ℕ, P.proj (F n) (hF n) (w n) = w n := by
    intro n
    rw [P.proj_apply_eq_self_iff_diag_compl_eq_zero (hF n) (w n)]
    cases n with
    | zero =>
      have hcompl : (F 0)ᶜ = ⋃ k : ℕ, B k := by
        simp only [F, compl_iInter, compl_compl]
      rw [hcompl]
      exact measure_iUnion_null fun k ↦ hdiag_prev k (hmono_le (Nat.zero_le k) (hw_mem 0))
    | succ m =>
      have hcompl : (F (m + 1))ᶜ = (B m)ᶜ ∪ ⋃ k : ℕ, B (m + 1 + k) := by
        simp only [F, compl_inter, compl_iInter, compl_compl]
      rw [hcompl]
      refine measure_union_null (hdiag_curr m ((M m).starProjection_apply_mem (e (m + 1)))) ?_
      exact measure_iUnion_null fun k ↦
        hdiag_prev (m + 1 + k) (hmono_le (Nat.le_add_right (m + 1) k) (hw_mem (m + 1)))
  let c : ℕ → ℂ := fun n ↦ ((((2 : ℝ) ^ n * (1 + ‖w n‖))⁻¹ : ℝ) : ℂ)
  have hc_ne : ∀ n : ℕ, c n ≠ 0 := fun n ↦ by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n * (1 + ‖w n‖) := by positivity
    exact Complex.ofReal_ne_zero.mpr (inv_ne_zero hpos.ne')
  have hsum_w : Summable (fun n : ℕ ↦ c n • w n) := by
    refine Summable.of_norm_bounded (summable_geometric_two) fun n ↦ ?_
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n * (1 + ‖w n‖) := by positivity
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), one_div]
    calc
      ((2 : ℝ) ^ n * (1 + ‖w n‖))⁻¹ * ‖w n‖
          = ((2 : ℝ) ^ n)⁻¹ * (‖w n‖ / (1 + ‖w n‖)) := by
            rw [mul_comm ((2 : ℝ) ^ n), mul_inv]
            ring
      _ ≤ ((2 : ℝ) ^ n)⁻¹ * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_one (by positivity)]
        linarith [norm_nonneg (w n)]
      _ = ((2 : ℝ)⁻¹) ^ n := by rw [mul_one, inv_pow]
  let v : H := ∑' n : ℕ, c n • w n
  let Nv : Submodule ℂ H := cyclicPVMSubspace P v
  have hNv_closed : IsClosed (Nv : Set H) := Submodule.isClosed_topologicalClosure _
  have hproj_v : ∀ m : ℕ, P.proj (F m) (hF m) v = c m • w m := by
    intro m
    rw [ContinuousLinearMap.map_tsum (P.proj (F m) (hF m)) hsum_w]
    rw [tsum_eq_single m]
    · rw [map_smul, hproj_w m]
    · intro n hnm
      rw [map_smul, ← hproj_w n, ← mul_apply_eq_comp,
        P.proj_inter (F m) (F n) (hF m) (hF n)]
      have hempty : P.proj (F m ∩ F n) ((hF m).inter (hF n)) = 0 := by
        rw [P.proj_congr (hF_disj hnm.symm).inter_eq ((hF m).inter (hF n)) MeasurableSet.empty,
          P.proj_empty]
      rw [hempty, zero_apply, smul_zero]
  have hw_cyc_le : ∀ m : ℕ, cyclicPVMSubspace P (w m) ≤ Nv := by
    intro m
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hNv_closed
    rintro _ ⟨B', hB', rfl⟩
    have hpow : P.proj B' hB' (w m) = (c m)⁻¹ • P.proj (B' ∩ F m) (hB'.inter (hF m)) v := by
      rw [← P.proj_inter B' (F m) hB' (hF m), mul_apply_eq_comp, hproj_v m,
        map_smul, smul_smul, inv_mul_cancel₀ (hc_ne m), one_smul]
    rw [hpow]
    exact Nv.smul_mem _ (Submodule.le_topologicalClosure _
      (Submodule.subset_span ⟨B' ∩ F m, hB'.inter (hF m), rfl⟩))
  have hH_le_Nv : ∀ n : ℕ, Hseq n ≤ Nv := by
    intro n
    induction n with
    | zero =>
      rw [he 0, cyclicUnitarySubspace_eq_cyclicPVMSubspace]
      exact hw_cyc_le 0
    | succ m ih =>
      intro z hz
      have hdecomp : z = (Hseq m).starProjection z + (z - (Hseq m).starProjection z) := by abel
      rw [hdecomp]
      refine Nv.add_mem (ih ((Hseq m).starProjection_apply_mem z)) ?_
      let y := z - (Hseq m).starProjection z
      have hy_M : y ∈ M m :=
        ⟨(Hseq (m + 1)).sub_mem hz (hmono m ((Hseq m).starProjection_apply_mem z)),
          (Hseq m).sub_starProjection_mem_orthogonal z⟩
      have hM_le_cyc : M m ≤ cyclicPVMSubspace P (w (m + 1)) := by
        let K : Submodule ℂ H :=
          { carrier := {x : H | (M m).starProjection x ∈ cyclicPVMSubspace P (w (m + 1))}
            zero_mem' := by simp
            add_mem' := fun {a b} ha hb ↦ by
              simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢
              exact (cyclicPVMSubspace P (w (m + 1))).add_mem ha hb
            smul_mem' := fun r {a} ha ↦ by
              simp only [Set.mem_ofPred_eq, map_smul] at ha ⊢
              exact (cyclicPVMSubspace P (w (m + 1))).smul_mem r ha }
        have hK_closed : IsClosed (K : Set H) :=
          (Submodule.isClosed_topologicalClosure _).preimage (M m).starProjection.continuous
        have hsub_K : cyclicPVMSubspace P (e (m + 1)) ≤ K := by
          refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hK_closed
          rintro _ ⟨B', hB', rfl⟩
          change (M m).starProjection (P.proj B' hB' (e (m + 1))) ∈ cyclicPVMSubspace P (w (m + 1))
          have hcomm := commute_starProjection_unitarySpectralPVM U hU (M m)
            (hM_inv m).1 (hM_inv m).2 B' hB'
          rw [← mul_apply_eq_comp, hcomm.eq, mul_apply_eq_comp]
          exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨B', hB', rfl⟩)
        intro u hu
        have hu_mem : u ∈ K := hsub_K (cyclicUnitarySubspace_eq_cyclicPVMSubspace U hU (e (m + 1)) ▸
          he (m + 1) ▸ hu.1)
        simpa [K, (M m).starProjection_eq_self_iff.mpr hu] using hu_mem
      exact hw_cyc_le (m + 1) (hM_le_cyc hy_M)
  refine ⟨v, (isCyclicUnitaryVector_iff_isCyclicPVMVector U hU v).mpr ?_⟩
  rw [isCyclicPVMVector_iff, ← top_le_iff, ← hspan]
  exact Submodule.topologicalClosure_minimal _ (iSup_le hH_le_Nv) hNv_closed

end WienerProjection

/-! ### 3. Weak Convergence Criterion and Unitary Conjugation Invariance -/

section WeakConvergenceAndConjugation

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']

/-- General `5ε` Hilbert-space weak operator convergence criterion from a dense submodule `S`
under uniform operator norm boundedness. -/
theorem tendsto_inner_of_dense_bounded
    (Tseq : ℕ → H →L[ℂ] H) (C : ℝ) (hC : ∀ j : ℕ, ‖Tseq j‖ ≤ C) (T : H →L[ℂ] H)
    (S : Submodule ℂ H) (hS : S.topologicalClosure = ⊤)
    (hlim : ∀ u ∈ S, ∀ v ∈ S, Tendsto (fun j ↦ ⟪Tseq j u, v⟫_ℂ) atTop (𝓝 ⟪T u, v⟫_ℂ))
    (f g : H) : Tendsto (fun j ↦ ⟪Tseq j f, g⟫_ℂ) atTop (𝓝 ⟪T f, g⟫_ℂ) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hS_dense : Dense (S : Set H) := Submodule.dense_iff_topologicalClosure_eq_top.mpr hS
  let D₁ : ℝ := max (C + ‖T‖) 1
  have hD₁ : 0 < D₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hC_le : C ≤ D₁ := (le_add_of_nonneg_right (norm_nonneg T)).trans (le_max_left _ _)
  have hT_le : ‖T‖ ≤ D₁ := (le_add_of_nonneg_left (le_trans (norm_nonneg (Tseq 0)) (hC 0))).trans
    (le_max_left _ _)
  let δ₁ : ℝ := ε / (5 * D₁ * (‖g‖ + 1))
  have hδ₁ : 0 < δ₁ := by positivity
  obtain ⟨u, huS, hfu⟩ := Metric.mem_closure_iff.mp (hS_dense f) δ₁ hδ₁
  let δ₂ : ℝ := ε / (5 * D₁ * (‖u‖ + 1))
  have hδ₂ : 0 < δ₂ := by positivity
  obtain ⟨v, hvS, hgv⟩ := Metric.mem_closure_iff.mp (hS_dense g) δ₂ hδ₂
  rw [dist_eq_norm] at hfu hgv
  filter_upwards [Metric.tendsto_nhds.mp (hlim u huS v hvS) (ε / 5) (by positivity)] with j hj
  rw [dist_eq_norm] at hj ⊢
  have hdecomp : ⟪Tseq j f, g⟫_ℂ - ⟪T f, g⟫_ℂ =
      ⟪Tseq j (f - u), g⟫_ℂ + ⟪Tseq j u, g - v⟫_ℂ + (⟪Tseq j u, v⟫_ℂ - ⟪T u, v⟫_ℂ) +
        ⟪T u, v - g⟫_ℂ + ⟪T (u - f), g⟫_ℂ := by
    simp only [map_sub, inner_sub_left, inner_sub_right]
    ring
  have h1 : ‖⟪Tseq j (f - u), g⟫_ℂ‖ ≤ ε / 5 := by
    calc
      ‖⟪Tseq j (f - u), g⟫_ℂ‖ ≤ ‖Tseq j (f - u)‖ * ‖g‖ := norm_inner_le_norm _ _
      _ ≤ (‖Tseq j‖ * ‖f - u‖) * ‖g‖ :=
        mul_le_mul_of_nonneg_right ((Tseq j).le_opNorm _) (norm_nonneg g)
      _ ≤ (D₁ * δ₁) * (‖g‖ + 1) := by
        refine mul_le_mul (mul_le_mul ((hC j).trans hC_le) hfu.le (norm_nonneg _) hD₁.le)
          (by linarith) (norm_nonneg g) (by positivity)
      _ = ε / 5 := by
        dsimp only [δ₁]
        field_simp [hD₁.ne', show (‖g‖ + 1 : ℝ) ≠ 0 by positivity]
  have h2 : ‖⟪Tseq j u, g - v⟫_ℂ‖ ≤ ε / 5 := by
    calc
      ‖⟪Tseq j u, g - v⟫_ℂ‖ ≤ ‖Tseq j u‖ * ‖g - v‖ := norm_inner_le_norm _ _
      _ ≤ (‖Tseq j‖ * ‖u‖) * ‖g - v‖ :=
        mul_le_mul_of_nonneg_right ((Tseq j).le_opNorm _) (norm_nonneg _)
      _ ≤ (D₁ * (‖u‖ + 1)) * δ₂ := by
        refine mul_le_mul (mul_le_mul ((hC j).trans hC_le) (by linarith) (norm_nonneg u) hD₁.le)
          hgv.le (norm_nonneg _) (by positivity)
      _ = ε / 5 := by
        dsimp only [δ₂]
        field_simp [hD₁.ne', show (‖u‖ + 1 : ℝ) ≠ 0 by positivity]
  have h4 : ‖⟪T u, v - g⟫_ℂ‖ ≤ ε / 5 := by
    calc
      ‖⟪T u, v - g⟫_ℂ‖ ≤ ‖T u‖ * ‖v - g‖ := norm_inner_le_norm _ _
      _ ≤ (‖T‖ * ‖u‖) * ‖v - g‖ :=
        mul_le_mul_of_nonneg_right (T.le_opNorm _) (norm_nonneg _)
      _ = (‖T‖ * ‖u‖) * ‖g - v‖ := by rw [norm_sub_rev v g]
      _ ≤ (D₁ * (‖u‖ + 1)) * δ₂ := by
        refine mul_le_mul (mul_le_mul hT_le (by linarith) (norm_nonneg u) hD₁.le)
          hgv.le (norm_nonneg _) (by positivity)
      _ = ε / 5 := by
        dsimp only [δ₂]
        field_simp [hD₁.ne', show (‖u‖ + 1 : ℝ) ≠ 0 by positivity]
  have h5 : ‖⟪T (u - f), g⟫_ℂ‖ ≤ ε / 5 := by
    calc
      ‖⟪T (u - f), g⟫_ℂ‖ ≤ ‖T (u - f)‖ * ‖g‖ := norm_inner_le_norm _ _
      _ ≤ (‖T‖ * ‖u - f‖) * ‖g‖ :=
        mul_le_mul_of_nonneg_right (T.le_opNorm _) (norm_nonneg g)
      _ = (‖T‖ * ‖f - u‖) * ‖g‖ := by rw [norm_sub_rev u f]
      _ ≤ (D₁ * δ₁) * (‖g‖ + 1) := by
        refine mul_le_mul (mul_le_mul hT_le hfu.le (norm_nonneg _) hD₁.le)
          (by linarith) (norm_nonneg g) (by positivity)
      _ = ε / 5 := by
        dsimp only [δ₁]
        field_simp [hD₁.ne', show (‖g‖ + 1 : ℝ) ≠ 0 by positivity]
  have htri : ‖⟪Tseq j f, g⟫_ℂ - ⟪T f, g⟫_ℂ‖ ≤
      ‖⟪Tseq j (f - u), g⟫_ℂ‖ + ‖⟪Tseq j u, g - v⟫_ℂ‖ + ‖⟪Tseq j u, v⟫_ℂ - ⟪T u, v⟫_ℂ‖ +
        ‖⟪T u, v - g⟫_ℂ‖ + ‖⟪T (u - f), g⟫_ℂ‖ := by
    rw [hdecomp]
    have t1 := norm_add_le
      (⟪Tseq j (f - u), g⟫_ℂ + ⟪Tseq j u, g - v⟫_ℂ + (⟪Tseq j u, v⟫_ℂ - ⟪T u, v⟫_ℂ) +
        ⟪T u, v - g⟫_ℂ) ⟪T (u - f), g⟫_ℂ
    have t2 := norm_add_le
      (⟪Tseq j (f - u), g⟫_ℂ + ⟪Tseq j u, g - v⟫_ℂ + (⟪Tseq j u, v⟫_ℂ - ⟪T u, v⟫_ℂ))
      ⟪T u, v - g⟫_ℂ
    have t3 := norm_add_le
      (⟪Tseq j (f - u), g⟫_ℂ + ⟪Tseq j u, g - v⟫_ℂ) (⟪Tseq j u, v⟫_ℂ - ⟪T u, v⟫_ℂ)
    have t4 := norm_add_le ⟪Tseq j (f - u), g⟫_ℂ ⟪Tseq j u, g - v⟫_ℂ
    linarith
  linarith

private lemma star_conj_apply [CompleteSpace H] [CompleteSpace H']
    (U : H →L[ℂ] H) (V : H' →L[ℂ] H') (W : H ≃ₗᵢ[ℂ] H')
    (hconj : ∀ x : H, V (W x) = W (U x)) (x : H) :
    (star V) (W x) = W ((star U) x) := by
  refine ext_inner_right ℂ fun y ↦ ?_
  calc
    ⟪(star V) (W x), y⟫_ℂ = ⟪W x, V y⟫_ℂ := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    _ = ⟪W x, V (W (W.symm y))⟫_ℂ := by rw [W.apply_symm_apply]
    _ = ⟪W x, W (U (W.symm y))⟫_ℂ := by rw [hconj]
    _ = ⟪x, U (W.symm y)⟫_ℂ := W.inner_map_map _ _
    _ = ⟪(star U) x, W.symm y⟫_ℂ := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    _ = ⟪W ((star U) x), W (W.symm y)⟫_ℂ := (W.inner_map_map _ _).symm
    _ = ⟪W ((star U) x), y⟫_ℂ := by rw [W.apply_symm_apply]

/-- Integer powers of unitarily conjugate operators intertwine the conjugation isomorphism. -/
theorem unitaryZPow_conj [CompleteSpace H] [CompleteSpace H']
    (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    (V : H' →L[ℂ] H') (hV : V ∈ unitary (H' →L[ℂ] H')) (W : H ≃ₗᵢ[ℂ] H')
    (hconj : ∀ x : H, V (W x) = W (U x)) (k : ℤ) (x : H) :
    unitaryZPow V hV k (W x) = W (unitaryZPow U hU k x) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [add_comm (n : ℤ) 1, unitaryZPow_add,
      unitaryZPow_add, mul_apply_eq_comp, mul_apply_eq_comp, unitaryZPow_one, unitaryZPow_one,
      ih, hconj]
  | pred n ih =>
    rw [sub_eq_add_neg, add_comm, unitaryZPow_add, unitaryZPow_add, mul_apply_eq_comp,
      mul_apply_eq_comp, unitaryZPow_neg_one, unitaryZPow_neg_one, ih, star_conj_apply U V W hconj]

/-- Cyclicity transfers along unitary conjugation. -/
theorem isCyclicUnitaryVector_conj [CompleteSpace H] [CompleteSpace H']
    (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    (V : H' →L[ℂ] H') (hV : V ∈ unitary (H' →L[ℂ] H')) (W : H ≃ₗᵢ[ℂ] H')
    (hconj : ∀ x : H, V (W x) = W (U x)) {v : H} (hv : IsCyclicUnitaryVector U hU v) :
    IsCyclicUnitaryVector V hV (W v) := by
  rw [isCyclicUnitaryVector_iff, ← top_le_iff]
  let M : Submodule ℂ H' :=
    (Submodule.span ℂ {w : H' | ∃ k : ℤ, w = unitaryZPow V hV k (W v)}).topologicalClosure
  let K : Submodule ℂ H := M.comap (W : H →ₗ[ℂ] H')
  have hK_closed : IsClosed (K : Set H) :=
    (Submodule.isClosed_topologicalClosure _).preimage W.continuous
  have hU_le : cyclicUnitarySubspace U hU v ≤ K := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hK_closed
    rintro _ ⟨k, rfl⟩
    change W (unitaryZPow U hU k v) ∈ M
    rw [← unitaryZPow_conj U hU V hV W hconj]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩)
  intro y _
  have htop : cyclicUnitarySubspace U hU v = ⊤ := (isCyclicUnitaryVector_iff U hU v).mp hv
  have hmem : W.symm y ∈ K := hU_le (htop ▸ Submodule.mem_top)
  simpa [K] using hmem

/-- Simplicity of unitary spectrum is invariant under unitary conjugation. -/
theorem hasSimpleUnitarySpectrum_conj [CompleteSpace H] [CompleteSpace H']
    (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    (V : H' →L[ℂ] H') (hV : V ∈ unitary (H' →L[ℂ] H')) (W : H ≃ₗᵢ[ℂ] H')
    (hconj : ∀ x : H, V (W x) = W (U x)) (hspec : HasSimpleUnitarySpectrum U hU) :
    HasSimpleUnitarySpectrum V hV := by
  obtain ⟨v, hv⟩ := hspec
  exact ⟨W v, isCyclicUnitaryVector_conj U hU V hV W hconj hv⟩

/-- Continuous circle functional calculus intertwines unitary conjugation. -/
theorem unitaryCircleRep_conj_apply [CompleteSpace H] [CompleteSpace H']
    (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    (V : H' →L[ℂ] H') (hV : V ∈ unitary (H' →L[ℂ] H')) (W : H ≃ₗᵢ[ℂ] H')
    (hconj : ∀ x : H, V (W x) = W (U x)) (f : C(Metric.sphere (0 : ℂ) 1, ℂ)) (x : H) :
    unitaryCircleRep V hV f (W x) = W (unitaryCircleRep U hU f x) := by
  induction f using ContinuousMap.induction_on_of_compact generalizing x with
  | const r =>
    have hconst : ContinuousMap.const (Metric.sphere (0 : ℂ) 1) r =
        algebraMap ℂ C(Metric.sphere (0 : ℂ) 1, ℂ) r := rfl
    rw [hconst, AlgHomClass.commutes, AlgHomClass.commutes]
    simp [Algebra.algebraMap_eq_smul_one]
  | id =>
    have hid : ContinuousMap.restrict (Metric.sphere (0 : ℂ) 1) (ContinuousMap.id ℂ) =
        ⟨Subtype.val, continuous_subtype_val⟩ := rfl
    rw [hid, unitaryCircleRep_id, unitaryCircleRep_id, hconj]
  | star_id =>
    have hstar : star (ContinuousMap.restrict (Metric.sphere (0 : ℂ) 1) (ContinuousMap.id ℂ)) =
        ⟨fun z ↦ star (z : ℂ), continuous_star.comp continuous_subtype_val⟩ := rfl
    rw [hstar, unitaryCircleRep_star, unitaryCircleRep_star, star_conj_apply U V W hconj]
  | add f g ihf ihg =>
    simp only [map_add, add_apply, ihf, ihg]
  | mul f g ihf ihg =>
    simp only [map_mul, mul_apply_eq_comp, ihg, ihf]
  | frequently f hfreq =>
    let S : Set C(Metric.sphere (0 : ℂ) 1, ℂ) :=
      {g | unitaryCircleRep V hV g (W x) = W (unitaryCircleRep U hU g x)}
    have hS : IsClosed S := by
      have heq : S = {g | (unitarySpectralPVM V hV).integral
          (BoundedBorelFunction.ofContinuousMap g) (W x) =
          W ((unitarySpectralPVM U hU).integral (BoundedBorelFunction.ofContinuousMap g) x)} := by
        ext g
        simp only [S, Set.mem_ofPred_eq, unitarySpectralPVM_integral_continuous]
      rw [heq]
      have h1 : Continuous fun g : C(Metric.sphere (0 : ℂ) 1, ℂ) ↦
          (unitarySpectralPVM V hV).integral (BoundedBorelFunction.ofContinuousMap g) (W x) :=
        ((ContinuousLinearMap.apply ℂ H' (W x)).continuous.comp
          (unitarySpectralPVM V hV).continuous_integral).comp
          BoundedBorelFunction.isometry_ofContinuousMap.continuous
      have h2 : Continuous fun g : C(Metric.sphere (0 : ℂ) 1, ℂ) ↦
          W ((unitarySpectralPVM U hU).integral (BoundedBorelFunction.ofContinuousMap g) x) :=
        W.continuous.comp (((ContinuousLinearMap.apply ℂ H x).continuous.comp
          (unitarySpectralPVM U hU).continuous_integral).comp
          BoundedBorelFunction.isometry_ofContinuousMap.continuous)
      exact isClosed_eq h1 h2
    change f ∈ S
    rw [← hS.closure_eq]
    exact mem_closure_iff_frequently.mpr (hfreq.mono fun _ hg ↦ hg x)

/-- Scalar spectral measures of unitarily conjugate operators coincide via the unitary map `W`. -/
theorem unitarySpectralPVM_diag_conj [CompleteSpace H] [CompleteSpace H']
    (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    (V : H' →L[ℂ] H') (hV : V ∈ unitary (H' →L[ℂ] H')) (W : H ≃ₗᵢ[ℂ] H')
    (hconj : ∀ x : H, V (W x) = W (U x)) (x : H) :
    (unitarySpectralPVM V hV).diag (W x) = (unitarySpectralPVM U hU).diag x := by
  rw [unitarySpectralPVM_diag, unitarySpectralPVM_diag]
  refine ((unitaryCircleRep U hU).eq_representationDiagMeasure_iff x _).2 fun f ↦ ?_
  have hint := (unitarySpectralPVM V hV).integral_diag_eq_inner_integral
    (BoundedBorelFunction.ofContinuousMap f) (W x)
  simp only [BoundedBorelFunction.ofContinuousMap_apply] at hint
  rw [← unitarySpectralPVM_diag]
  refine hint.trans ?_
  rw [unitarySpectralPVM_integral_continuous,
    unitaryCircleRep_conj_apply U hU V hV W hconj f x, W.inner_map_map]

/-- If two real PVMs have equal diagonal measures under a unitary equivalence `W`, then
purely continuous spectrum transfers across `W`. -/
theorem continuousSubspace_eq_top_of_diag_eq [CompleteSpace H] [CompleteSpace H']
    (P : TauCeti.ProjValMeasure ℝ H) (Q : TauCeti.ProjValMeasure ℝ H') (W : H ≃ₗᵢ[ℂ] H')
    (hdiag : ∀ x : H, Q.diag (W x) = P.diag x) (hP : P.continuousSubspace = ⊤) :
    Q.continuousSubspace = ⊤ := by
  rw [eq_top_iff]
  intro y _
  rw [TauCeti.ProjValMeasure.mem_continuousSubspace_iff]
  intro θ
  have hyP : W.symm y ∈ P.continuousSubspace := hP ▸ Submodule.mem_top
  rw [TauCeti.ProjValMeasure.mem_continuousSubspace_iff] at hyP
  have heq : Q.diag y = P.diag (W.symm y) := by
    simpa only [W.apply_symm_apply] using hdiag (W.symm y)
  rw [heq]
  exact hyP θ

/-- If two real PVMs have equal diagonal measures under a unitary equivalence `W`, then
triviality of the absolutely continuous subspace transfers across `W`. -/
theorem absolutelyContinuousSubspace_eq_bot_of_diag_eq [CompleteSpace H] [CompleteSpace H']
    (P : TauCeti.ProjValMeasure ℝ H) (Q : TauCeti.ProjValMeasure ℝ H') (W : H ≃ₗᵢ[ℂ] H')
    (hdiag : ∀ x : H, Q.diag (W x) = P.diag x) (hP : P.absolutelyContinuousSubspace = ⊥) :
    Q.absolutelyContinuousSubspace = ⊥ := by
  rw [eq_bot_iff]
  intro y hy
  rw [TauCeti.ProjValMeasure.mem_absolutelyContinuousSubspace_iff] at hy
  have heq : Q.diag y = P.diag (W.symm y) := by
    simpa only [W.apply_symm_apply] using hdiag (W.symm y)
  have hyP : W.symm y ∈ P.absolutelyContinuousSubspace := by
    rw [TauCeti.ProjValMeasure.mem_absolutelyContinuousSubspace_iff, ← heq]
    exact hy
  rw [hP, Submodule.mem_bot] at hyP
  rw [Submodule.mem_bot, ← W.apply_symm_apply y, hyP, map_zero]

/-- If two real PVMs have equal diagonal measures under a unitary equivalence `W`, then
purely singular spectrum transfers across `W`. -/
theorem singularSubspace_eq_top_of_diag_eq [CompleteSpace H] [CompleteSpace H']
    (P : TauCeti.ProjValMeasure ℝ H) (Q : TauCeti.ProjValMeasure ℝ H') (W : H ≃ₗᵢ[ℂ] H')
    (hdiag : ∀ x : H, Q.diag (W x) = P.diag x) (hP : P.absolutelyContinuousSubspace = ⊥) :
    Q.singularSubspace = ⊤ := by
  rw [← Q.orthogonal_absolutelyContinuousSubspace,
    absolutelyContinuousSubspace_eq_bot_of_diag_eq P Q W hdiag hP,
    Submodule.bot_orthogonal_eq_top]

/-- If two real PVMs have equal diagonal measures under a unitary equivalence `W`, then
purely singular continuous spectrum transfers across `W`. -/
theorem singularContinuousSubspace_eq_top_of_diag_eq [CompleteSpace H] [CompleteSpace H']
    (P : TauCeti.ProjValMeasure ℝ H) (Q : TauCeti.ProjValMeasure ℝ H') (W : H ≃ₗᵢ[ℂ] H')
    (hdiag : ∀ x : H, Q.diag (W x) = P.diag x)
    (hPc : P.continuousSubspace = ⊤) (hPac : P.absolutelyContinuousSubspace = ⊥) :
    Q.singularContinuousSubspace = ⊤ := by
  rw [TauCeti.ProjValMeasure.singularContinuousSubspace_def,
    continuousSubspace_eq_top_of_diag_eq P Q W hdiag hPc,
    singularSubspace_eq_top_of_diag_eq P Q W hdiag hPac, top_inf_eq]

end WeakConvergenceAndConjugation

end Papers.arxiv_2410_11787
