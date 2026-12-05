module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleh Lopushansky, "Some exact constants for
   bilateral approximations in quasi-normed groups", arXiv:2405.09775,
   https://arxiv.org/abs/2405.09775. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09775.Basic
public import Papers.arxiv_2405_09775.LebesgueLorentz
public import PaperLib.Analysis.Approximation.Jackson.Basic
public import PaperLib.MeasureTheory.Function.LorentzSpace
public import Mathlib.Analysis.Fourier.AddCircle

import PaperLib.MeasureTheory.Function.Basic
import TauCeti.Analysis.Fourier.AddCircle

/-!
# Periodic Trigonometric Polynomials on `L²(𝕋)` and `L^∞(𝕋)`-Valued Approximation Spaces

Formalizes Section 4, Example 2 of `arXiv:2405.09775v1` (`oll2024.tex` lines 781–812):
1. **Part 2a (`L²(𝕋)` & trig polynomials on `UnitAddCircle`)**: `TrigPolyMeanZero`, `TrigPolySpace`,
   separated couples, Parseval `E`-identities, bilateral bounds (`j ≥ 1`), printed regimes, and
   sharpness on `1`.
2. **Part 2b (`L^∞(𝕋)`-valued maps `X → LInfTorus`)**: `L0AEEqFun X E μ` in `X →ₘ[μ] E` via
   `StronglyMeasurable` (no `SecondCountableTopology`), `lpZeroInfCouple`, `E(t, f) = f*(t)`,
   Lorentz/Lebesgue isometries, and `torusLInfCouple` bilateral & `2^{-(j+1)/2}` rescaled bounds.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public noncomputable section

namespace Papers.arxiv_2405_09775

open Complex Filter Function MeasureTheory Set
open scoped ENNReal Topology

/-! ### 1. Part 2a: `L²(𝕋)` and trigonometric polynomials on `UnitAddCircle` -/

section Part2aTrigPoly

/-- The Hilbert space `L²(𝕋)` with respect to normalized Haar measure on `UnitAddCircle`. -/
abbrev L2Torus : Type := Lp ℂ 2 (AddCircle.haarAddCircle (T := (1 : ℝ)))

/-- The additive subgroup of all complex trigonometric polynomials on `UnitAddCircle`. -/
def trigPolyAllSubgroup : AddSubgroup C(UnitAddCircle, ℂ) where
  carrier := ⋃ N : ℕ, (AddCircle.trigPolySubspace 1 N : Set C(UnitAddCircle, ℂ))
  zero_mem' := mem_iUnion.mpr ⟨0, (AddCircle.trigPolySubspace 1 0).zero_mem⟩
  add_mem' hP hQ := by
    obtain ⟨M, hM⟩ := mem_iUnion.mp hP; obtain ⟨N, hN⟩ := mem_iUnion.mp hQ
    exact mem_iUnion.mpr ⟨max M N, (AddCircle.trigPolySubspace 1 (max M N)).add_mem
      (AddCircle.trigPolySubspace_mono (le_max_left M N) hM)
      (AddCircle.trigPolySubspace_mono (le_max_right M N) hN)⟩
  neg_mem' hP := let ⟨N, hN⟩ := mem_iUnion.mp hP
    mem_iUnion.mpr ⟨N, (AddCircle.trigPolySubspace 1 N).neg_mem hN⟩

@[simp] theorem mem_trigPolyAllSubgroup_iff {P : C(UnitAddCircle, ℂ)} :
    P ∈ trigPolyAllSubgroup ↔ ∃ N : ℕ, P ∈ AddCircle.trigPolySubspace 1 N := mem_iUnion

theorem fourier_mem_trigPolyAllSubgroup (k : ℤ) :
    fourier (T := (1 : ℝ)) k ∈ trigPolyAllSubgroup :=
  mem_trigPolyAllSubgroup_iff.mpr
    ⟨k.natAbs, AddCircle.fourier_mem_trigPolySubspace (by rcases abs_cases k <;> omega)⟩

/-- Minimal trigonometric degree `inf {N | P ∈ trigPolySubspace 1 N}` of `P`. -/
def trigPolyDeg (P : C(UnitAddCircle, ℂ)) : ℕ :=
  sInf {N : ℕ | P ∈ AddCircle.trigPolySubspace 1 N}

theorem trigPolyDeg_def (P : C(UnitAddCircle, ℂ)) :
    trigPolyDeg P = sInf {N : ℕ | P ∈ AddCircle.trigPolySubspace 1 N} := by rfl

theorem mem_trigPolySubspace_trigPolyDeg {P : C(UnitAddCircle, ℂ)}
    (hP : P ∈ trigPolyAllSubgroup) : P ∈ AddCircle.trigPolySubspace 1 (trigPolyDeg P) :=
  let ⟨N, hN⟩ := mem_trigPolyAllSubgroup_iff.mp hP
  Nat.sInf_mem (s := {N : ℕ | P ∈ AddCircle.trigPolySubspace 1 N}) ⟨N, hN⟩

theorem trigPolyDeg_le_iff {P : C(UnitAddCircle, ℂ)} (hP : P ∈ trigPolyAllSubgroup) {N : ℕ} :
    trigPolyDeg P ≤ N ↔ P ∈ AddCircle.trigPolySubspace 1 N :=
  ⟨fun h ↦ AddCircle.trigPolySubspace_mono h (mem_trigPolySubspace_trigPolyDeg hP),
    fun h ↦ Nat.sInf_le h⟩

@[simp] theorem trigPolyDeg_zero : trigPolyDeg 0 = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le (AddCircle.trigPolySubspace 1 0).zero_mem)
@[simp] theorem trigPolyDeg_one : trigPolyDeg 1 = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le (AddCircle.one_mem_trigPolySubspace 1 0))
@[simp] theorem trigPolyDeg_neg (P : C(UnitAddCircle, ℂ)) : trigPolyDeg (-P) = trigPolyDeg P := by
  simp only [trigPolyDeg_def]; congr 1; ext N; exact Submodule.neg_mem_iff _

theorem trigPolyDeg_add_le {P Q : C(UnitAddCircle, ℂ)} (hP : P ∈ trigPolyAllSubgroup)
    (hQ : Q ∈ trigPolyAllSubgroup) :
    trigPolyDeg (P + Q) ≤ max (trigPolyDeg P) (trigPolyDeg Q) :=
  Nat.sInf_le <| (AddCircle.trigPolySubspace 1 (max (trigPolyDeg P) (trigPolyDeg Q))).add_mem
    (AddCircle.trigPolySubspace_mono (le_max_left _ _) (mem_trigPolySubspace_trigPolyDeg hP))
    (AddCircle.trigPolySubspace_mono (le_max_right _ _) (mem_trigPolySubspace_trigPolyDeg hQ))

private lemma integrable_unitCircle (f : C(UnitAddCircle, ℂ)) :
    Integrable f (AddCircle.haarAddCircle (T := (1 : ℝ))) :=
  f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

private lemma trigPoly_coe_sum_Icc {N : ℕ} {P : C(UnitAddCircle, ℂ)}
    (hP : P ∈ AddCircle.trigPolySubspace 1 N) :
    P = ∑ k ∈ Finset.Icc (-(N : ℤ)) N, fourierCoeff (⇑P) k • fourier (T := (1 : ℝ)) k := by
  have h := congrArg Subtype.val ((AddCircle.trigPolyBasis (T := (1 : ℝ)) N).sum_repr ⟨P, hP⟩)
  rw [Submodule.coe_sum] at h
  simp_rw [SetLike.val_smul, AddCircle.coe_trigPolyBasis, AddCircle.trigPolyBasis_repr_apply] at h
  rw [Finset.sum_coe_sort (Finset.Icc (-(N : ℤ)) N)
    (fun k ↦ fourierCoeff (⇑P) k • fourier (T := (1 : ℝ)) k)] at h; exact h.symm

private lemma sum_Icc_fourier_mem {m : ℕ} (c : ℤ → ℂ) :
    ∑ k ∈ Finset.Icc (-(m : ℤ)) m, c k • fourier (T := (1 : ℝ)) k ∈
      AddCircle.trigPolySubspace 1 m :=
  Submodule.sum_mem _ fun _ hk ↦ Submodule.smul_mem _ _
    (AddCircle.fourier_mem_trigPolySubspace (abs_le.mpr (Finset.mem_Icc.mp hk)))

theorem fourierCoeff_eq_zero_of_mem_trigPolySubspace {N : ℕ} {P : C(UnitAddCircle, ℂ)}
    (hP : P ∈ AddCircle.trigPolySubspace 1 N) {k : ℤ} (hk : (N : ℤ) < |k|) :
    fourierCoeff (⇑P) k = 0 := by
  rw [AddCircle.trigPolySubspace_def] at hP
  induction hP using Submodule.span_induction with
  | mem _ hf =>
    rcases hf with ⟨j, hj, rfl⟩; rw [Finset.mem_coe, Finset.mem_Icc] at hj
    rw [fourierCoeff_fourier, Pi.single_eq_of_ne (by rintro rfl; rcases abs_cases k <;> omega)]
  | zero => simp [fourierCoeff]
  | add f g _ _ hf hg =>
    rw [ContinuousMap.coe_add, fourierCoeff.add (integrable_unitCircle f)
      (integrable_unitCircle g), Pi.add_apply, hf, hg, add_zero]
  | smul c f _ hf => rw [ContinuousMap.coe_smul, fourierCoeff.const_smul, hf, smul_zero]

theorem eq_zero_of_mem_trigPolySubspace_zero {P : C(UnitAddCircle, ℂ)}
    (hP : P ∈ AddCircle.trigPolySubspace 1 0) (h0 : fourierCoeff (⇑P) 0 = 0) : P = 0 :=
  ContinuousMap.eq_zero_of_forall_fourierCoeff_eq_zero P fun k ↦ if hk : k = 0 then hk ▸ h0
    else fourierCoeff_eq_zero_of_mem_trigPolySubspace hP (by rcases abs_cases k <;> omega)

@[simp] theorem trigPolyDeg_fourier (k : ℤ) :
    trigPolyDeg (fourier (T := (1 : ℝ)) k) = k.natAbs := by
  refine le_antisymm ((trigPolyDeg_le_iff (fourier_mem_trigPolyAllSubgroup k)).mpr
    (AddCircle.fourier_mem_trigPolySubspace (by rcases abs_cases k <;> omega))) ?_
  by_contra! hlt
  have h0 : fourierCoeff (⇑(fourier (T := (1 : ℝ)) k)) k = 0 :=
    fourierCoeff_eq_zero_of_mem_trigPolySubspace
      (mem_trigPolySubspace_trigPolyDeg (fourier_mem_trigPolyAllSubgroup k))
      (by have : (k.natAbs : ℤ) = |k| := Int.natCast_natAbs k; omega)
  rw [fourierCoeff_fourier, Pi.single_eq_same] at h0; exact one_ne_zero h0

/-! #### 1.1 Mean-zero trigonometric polynomials (`TrigPolyMeanZero`) -/

/-- Mean-zero complex trigonometric polynomials on `UnitAddCircle`, normed by `trigPolyDeg`. -/
@[ext] structure TrigPolyMeanZero where
  /-- Underlying continuous function on `UnitAddCircle`. -/
  toContinuousMap : C(UnitAddCircle, ℂ)
  /-- Membership in `trigPolyAllSubgroup`. -/
  mem : toContinuousMap ∈ trigPolyAllSubgroup
  /-- Vanishing `0`-th Fourier coefficient. -/
  coeff_zero : fourierCoeff (⇑toContinuousMap) 0 = 0

namespace TrigPolyMeanZero

private lemma fourierCoeff_zero_neg (P : C(UnitAddCircle, ℂ)) (h : fourierCoeff (⇑P) 0 = 0) :
    fourierCoeff (⇑(-P)) 0 = 0 := by
  rw [show (⇑(-P) : UnitAddCircle → ℂ) = (-1 : ℂ) • ⇑P by ext x; simp,
    fourierCoeff.const_smul, h, smul_zero]

instance : Zero TrigPolyMeanZero := ⟨⟨0, trigPolyAllSubgroup.zero_mem, by simp [fourierCoeff]⟩⟩
instance : Add TrigPolyMeanZero :=
  ⟨fun P Q ↦ ⟨P.toContinuousMap + Q.toContinuousMap, trigPolyAllSubgroup.add_mem P.mem Q.mem, by
    rw [ContinuousMap.coe_add, fourierCoeff.add (integrable_unitCircle _)
      (integrable_unitCircle _), Pi.add_apply, P.coeff_zero, Q.coeff_zero, add_zero]⟩⟩
instance : Neg TrigPolyMeanZero := ⟨fun P ↦ ⟨-P.toContinuousMap,
  trigPolyAllSubgroup.neg_mem P.mem, by exact fourierCoeff_zero_neg P.toContinuousMap P.coeff_zero⟩⟩
instance : Sub TrigPolyMeanZero :=
  ⟨fun P Q ↦ ⟨P.toContinuousMap - Q.toContinuousMap, trigPolyAllSubgroup.sub_mem P.mem Q.mem, by
    rw [sub_eq_add_neg, ContinuousMap.coe_add, fourierCoeff.add (integrable_unitCircle _)
      (integrable_unitCircle _), Pi.add_apply, P.coeff_zero,
      fourierCoeff_zero_neg Q.toContinuousMap Q.coeff_zero, add_zero]⟩⟩
instance : AddCommGroup TrigPolyMeanZero where
  add_assoc _ _ _ := TrigPolyMeanZero.ext (add_assoc _ _ _)
  zero_add _ := TrigPolyMeanZero.ext (zero_add _)
  add_zero _ := TrigPolyMeanZero.ext (add_zero _); nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel _ := TrigPolyMeanZero.ext (neg_add_cancel _)
  add_comm _ _ := TrigPolyMeanZero.ext (add_comm _ _)
  sub_eq_add_neg _ _ := TrigPolyMeanZero.ext (sub_eq_add_neg _ _)

@[simp] theorem toContinuousMap_zero : (0 : TrigPolyMeanZero).toContinuousMap = 0 := by rfl
@[simp] theorem toContinuousMap_add (P Q : TrigPolyMeanZero) :
    (P + Q).toContinuousMap = P.toContinuousMap + Q.toContinuousMap := by rfl
@[simp] theorem toContinuousMap_neg (P : TrigPolyMeanZero) :
    (-P).toContinuousMap = -P.toContinuousMap := by rfl
instance : Norm TrigPolyMeanZero := ⟨fun P ↦ (trigPolyDeg P.toContinuousMap : ℝ)⟩
theorem norm_def (P : TrigPolyMeanZero) : ‖P‖ = (trigPolyDeg P.toContinuousMap : ℝ) := by rfl

theorem norm_lt_nat_iff (P : TrigPolyMeanZero) {n : ℕ} (hn : 1 ≤ n) :
    ‖P‖ < (n : ℝ) ↔ P.toContinuousMap ∈ AddCircle.trigPolySubspace 1 (n - 1) := by
  rw [norm_def, Nat.cast_lt, ← trigPolyDeg_le_iff P.mem]; omega

/-- `TrigPolyMeanZero` is a `1`-quasi-normed Abelian group under `trigPolyDeg`. -/
theorem isQuasiNormedGroup : NormedSpace.IsQuasiNormedGroup TrigPolyMeanZero 1 := by
  refine ⟨le_rfl, fun _ ↦ Nat.cast_nonneg _, fun P ↦ ⟨fun hP ↦ TrigPolyMeanZero.ext ?_,
    by rintro rfl; simp [norm_def]⟩, fun P ↦ by simp [norm_def], fun P Q ↦ ?_⟩
  · rw [norm_def, Nat.cast_eq_zero] at hP
    exact eq_zero_of_mem_trigPolySubspace_zero (hP ▸ mem_trigPolySubspace_trigPolyDeg P.mem)
      P.coeff_zero
  · simp only [norm_def, one_mul, toContinuousMap_add]
    exact_mod_cast (trigPolyDeg_add_le P.mem Q.mem).trans
      (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))

/-- Canonical additive homomorphism `TrigPolyMeanZero →+ C(UnitAddCircle, ℂ)`. -/
def toContinuousMapHom : TrigPolyMeanZero →+ C(UnitAddCircle, ℂ) where
  toFun := toContinuousMap; map_zero' := rfl; map_add' _ _ := rfl

end TrigPolyMeanZero

/-- Canonical additive embedding `TrigPolyMeanZero →+ L2Torus`. -/
def trigPolyMeanZeroToL2 : TrigPolyMeanZero →+ L2Torus :=
  (ContinuousMap.toLp (E := ℂ) 2 (AddCircle.haarAddCircle (T := (1 : ℝ)))
    ℂ).toLinearMap.toAddMonoidHom.comp TrigPolyMeanZero.toContinuousMapHom

theorem trigPolyMeanZeroToL2_injective : Function.Injective trigPolyMeanZeroToL2 := fun _ _ h ↦
  TrigPolyMeanZero.ext (ContinuousMap.toLp_injective (AddCircle.haarAddCircle (T := (1 : ℝ))) h)

/-- Compatible couple `(TrigPolyMeanZero, L²(𝕋))` inside `L²(𝕋)` with `K₀ = K₁ = 1`. -/
def trigPolyMeanZeroCouple : Interpolation.GroupCouple TrigPolyMeanZero L2Torus L2Torus where
  embed₀ := trigPolyMeanZeroToL2; embed₁ := AddMonoidHom.id L2Torus
  embed₀_injective := trigPolyMeanZeroToL2_injective; embed₁_injective := injective_id
  K₀ := 1; K₁ := 1; quasi₀ := TrigPolyMeanZero.isQuasiNormedGroup
  quasi₁ := NormedSpace.IsQuasiNormedGroup.ofNormedAddCommGroup L2Torus

private lemma isSeparated_trigPoly_of {A₀ : Type*} [AddCommGroup A₀] [Norm A₀]
    (C : Interpolation.GroupCouple A₀ L2Torus L2Torus)
    (h1 : ∀ a : A₀, ‖a‖ < 1 → a = 0) (h_emb₁ : C.embed₁ = AddMonoidHom.id L2Torus) :
    C.IsSeparated := by
  refine Interpolation.GroupCouple.IsSeparated.of_t2_tendsto C (fun a₀ ht₀ ↦ ?_) (fun a₁ ht₁ ↦ ?_)
  · have hev : ∀ᶠ n in atTop, C.embed₀ (a₀ n) = 0 := by
      filter_upwards [ht₀ (Iio_mem_nhds one_pos)] with n hn; rw [h1 (a₀ n) hn, map_zero]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  · simpa only [h_emb₁, AddMonoidHom.id_apply, ← tendsto_zero_iff_norm_tendsto_zero] using ht₁

theorem isSeparated_trigPolyMeanZeroCouple : trigPolyMeanZeroCouple.IsSeparated :=
  isSeparated_trigPoly_of trigPolyMeanZeroCouple (fun a ha ↦ by
    rw [← Nat.cast_one (R := ℝ), TrigPolyMeanZero.norm_lt_nat_iff a le_rfl, Nat.sub_self] at ha
    exact TrigPolyMeanZero.ext (eq_zero_of_mem_trigPolySubspace_zero ha a.coeff_zero)) rfl

/-! #### 1.2 Full trigonometric polynomials with shifted degree (`TrigPolySpace`) -/

/-- Full complex trigonometric polynomials on `UnitAddCircle`, with shifted-degree quasi-norm
`‖P‖ = if P = 0 then 0 else 1 + trigPolyDeg P`. -/
@[ext] structure TrigPolySpace where
  /-- Underlying continuous function on `UnitAddCircle`. -/
  toContinuousMap : C(UnitAddCircle, ℂ)
  /-- Membership in `trigPolyAllSubgroup`. -/
  mem : toContinuousMap ∈ trigPolyAllSubgroup

namespace TrigPolySpace

instance : Zero TrigPolySpace := ⟨⟨0, trigPolyAllSubgroup.zero_mem⟩⟩
instance : Add TrigPolySpace :=
  ⟨fun P Q ↦ ⟨P.toContinuousMap + Q.toContinuousMap, trigPolyAllSubgroup.add_mem P.mem Q.mem⟩⟩
instance : Neg TrigPolySpace := ⟨fun P ↦ ⟨-P.toContinuousMap, trigPolyAllSubgroup.neg_mem P.mem⟩⟩
instance : Sub TrigPolySpace :=
  ⟨fun P Q ↦ ⟨P.toContinuousMap - Q.toContinuousMap, trigPolyAllSubgroup.sub_mem P.mem Q.mem⟩⟩
instance : AddCommGroup TrigPolySpace where
  add_assoc _ _ _ := TrigPolySpace.ext (add_assoc _ _ _)
  zero_add _ := TrigPolySpace.ext (zero_add _)
  add_zero _ := TrigPolySpace.ext (add_zero _); nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel _ := TrigPolySpace.ext (neg_add_cancel _)
  add_comm _ _ := TrigPolySpace.ext (add_comm _ _)
  sub_eq_add_neg _ _ := TrigPolySpace.ext (sub_eq_add_neg _ _)

@[simp] theorem toContinuousMap_zero : (0 : TrigPolySpace).toContinuousMap = 0 := by rfl
@[simp] theorem toContinuousMap_add (P Q : TrigPolySpace) :
    (P + Q).toContinuousMap = P.toContinuousMap + Q.toContinuousMap := by rfl
@[simp] theorem toContinuousMap_neg (P : TrigPolySpace) :
    (-P).toContinuousMap = -P.toContinuousMap := by rfl
instance : Norm TrigPolySpace := ⟨fun P ↦
  @ite ℝ (P = 0) (Classical.propDecidable _) 0 (1 + trigPolyDeg P.toContinuousMap : ℝ)⟩
@[simp] theorem norm_zero : ‖(0 : TrigPolySpace)‖ = 0 := by dsimp [norm]; simp
theorem norm_of_ne_zero {P : TrigPolySpace} (hP : P ≠ 0) :
    ‖P‖ = 1 + (trigPolyDeg P.toContinuousMap : ℝ) := by
  dsimp only [norm]; split_ifs with h <;> [exact absurd h hP; rfl]
theorem norm_nonneg (P : TrigPolySpace) : 0 ≤ ‖P‖ := by
  by_cases hP : P = 0; · simp [hP]
  · rw [norm_of_ne_zero hP]; positivity
theorem norm_lt_one_iff (P : TrigPolySpace) : ‖P‖ < 1 ↔ P = 0 := by
  by_cases hP : P = 0; · subst hP; simp
  · rw [norm_of_ne_zero hP]
    exact iff_of_false (by linarith [Nat.cast_nonneg (α := ℝ) (trigPolyDeg P.toContinuousMap)]) hP

theorem norm_le_nat_iff (P : TrigPolySpace) {n : ℕ} (hn : 1 ≤ n) :
    ‖P‖ ≤ (n : ℝ) ↔ P.toContinuousMap ∈ AddCircle.trigPolySubspace 1 (n - 1) := by
  by_cases hP : P = 0
  · subst hP
    exact iff_of_true (by simp) (by simp [(AddCircle.trigPolySubspace 1 (n - 1)).zero_mem])
  · rw [norm_of_ne_zero hP, ← trigPolyDeg_le_iff P.mem]; norm_cast; omega

theorem norm_lt_nat_iff (P : TrigPolySpace) {n : ℕ} (hn : 2 ≤ n) :
    ‖P‖ < (n : ℝ) ↔ P.toContinuousMap ∈ AddCircle.trigPolySubspace 1 (n - 2) := by
  rw [show n - 2 = n - 1 - 1 from by omega, ← norm_le_nat_iff P (by omega : 1 ≤ n - 1)]
  by_cases hP : P = 0
  · subst hP; simp only [norm_zero]; exact iff_of_true (by positivity) (by positivity)
  · rw [norm_of_ne_zero hP]; norm_cast; omega

/-- `TrigPolySpace` is a `1`-quasi-normed Abelian group under shifted trigonometric degree. -/
theorem isQuasiNormedGroup : NormedSpace.IsQuasiNormedGroup TrigPolySpace 1 := by
  refine ⟨le_rfl, norm_nonneg, fun P ↦ ⟨fun hP ↦ ?_, by rintro rfl; simp⟩, fun P ↦ ?_,
    fun P Q ↦ ?_⟩
  · by_contra hne; rw [norm_of_ne_zero hne] at hP
    linarith [Nat.cast_nonneg (α := ℝ) (trigPolyDeg P.toContinuousMap)]
  · by_cases hP : P = 0; · subst hP; simp
    · rw [norm_of_ne_zero hP, norm_of_ne_zero (neg_ne_zero.mpr hP), toContinuousMap_neg,
        trigPolyDeg_neg]
  · rw [one_mul]; by_cases hPQ : P + Q = 0
    · rw [hPQ, norm_zero]; linarith [norm_nonneg P, norm_nonneg Q]
    by_cases hP : P = 0; · subst hP; simp
    by_cases hQ : Q = 0; · subst hQ; simp
    rw [norm_of_ne_zero hPQ, norm_of_ne_zero hP, norm_of_ne_zero hQ, toContinuousMap_add]
    have hle : (trigPolyDeg (P.toContinuousMap + Q.toContinuousMap) : ℝ) ≤
        (trigPolyDeg P.toContinuousMap : ℝ) + (trigPolyDeg Q.toContinuousMap : ℝ) := by
      exact_mod_cast (trigPolyDeg_add_le P.mem Q.mem).trans
        (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))
    linarith

/-- Canonical additive homomorphism `TrigPolySpace →+ C(UnitAddCircle, ℂ)`. -/
def toContinuousMapHom : TrigPolySpace →+ C(UnitAddCircle, ℂ) where
  toFun := toContinuousMap; map_zero' := rfl; map_add' _ _ := rfl

end TrigPolySpace

/-- Canonical additive embedding `TrigPolySpace →+ L2Torus`. -/
def trigPolyToL2 : TrigPolySpace →+ L2Torus :=
  (ContinuousMap.toLp (E := ℂ) 2 (AddCircle.haarAddCircle (T := (1 : ℝ)))
    ℂ).toLinearMap.toAddMonoidHom.comp TrigPolySpace.toContinuousMapHom

theorem trigPolyToL2_injective : Function.Injective trigPolyToL2 := fun _ _ h ↦
  TrigPolySpace.ext (ContinuousMap.toLp_injective (AddCircle.haarAddCircle (T := (1 : ℝ))) h)

/-- Compatible couple `(TrigPolySpace, L²(𝕋))` inside `L²(𝕋)` with `K₀ = K₁ = 1`. -/
def trigPolyCouple : Interpolation.GroupCouple TrigPolySpace L2Torus L2Torus where
  embed₀ := trigPolyToL2; embed₁ := AddMonoidHom.id L2Torus
  embed₀_injective := trigPolyToL2_injective; embed₁_injective := injective_id
  K₀ := 1; K₁ := 1; quasi₀ := TrigPolySpace.isQuasiNormedGroup
  quasi₁ := NormedSpace.IsQuasiNormedGroup.ofNormedAddCommGroup L2Torus

theorem isSeparated_trigPolyCouple : trigPolyCouple.IsSeparated :=
  isSeparated_trigPoly_of trigPolyCouple (fun a ↦ (TrigPolySpace.norm_lt_one_iff a).mp) rfl

/-! #### 1.3 Exact Parseval `E`-functional identities -/

private lemma hasSum_sq_fourierCoeff_norm_sq (v : L2Torus) :
    HasSum (fun i : ℤ ↦ ‖fourierCoeff (⇑v) i‖ ^ 2) (‖v‖ ^ 2) := by
  have h1 : HasSum (fun i : ℤ ↦ ‖(fourierBasis (T := (1 : ℝ))).repr v i‖ ^ 2)
      (‖(fourierBasis (T := (1 : ℝ))).repr v‖ ^ 2) := by
    apply_mod_cast lp.hasSum_norm (by simp) ((fourierBasis (T := (1 : ℝ))).repr v)
  simpa only [LinearIsometryEquiv.norm_map, fourierBasis_repr] using h1

private lemma norm_sq_sub_sum_fourierBasis (a : L2Torus) (S : Finset ℤ) (c : ℤ → ℂ) :
    ‖a - ∑ k ∈ S, c k • fourierBasis (T := (1 : ℝ)) k‖ ^ 2 =
      (∑ k ∈ S, ‖fourierCoeff (⇑a) k - c k‖ ^ 2) +
        ∑' k : ↥(S : Set ℤ)ᶜ, ‖fourierCoeff (⇑a) k‖ ^ 2 := by
  let b := fourierBasis (T := (1 : ℝ)); let v := a - ∑ k ∈ S, c k • b k
  have hhas := hasSum_sq_fourierCoeff_norm_sq v
  have hrepr : ∀ i : ℤ, fourierCoeff (⇑v) i =
      if i ∈ S then fourierCoeff (⇑a) i - c i else fourierCoeff (⇑a) i := fun i ↦ by
    rw [← fourierBasis_repr]; change b.repr (a - ∑ k ∈ S, c k • b k) i = _
    rw [map_sub, lp.coeFn_sub, Pi.sub_apply, fourierBasis_repr, map_sum, lp.coeFn_sum,
      Finset.sum_apply]
    simp_rw [map_smul, b.repr_self, lp.coeFn_smul, Pi.smul_apply, lp.single_apply,
      Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
    split_ifs <;> simp
  rw [← hhas.tsum_eq, ← hhas.summable.sum_add_tsum_compl (s := S)]
  refine congr_arg₂ (· + ·) (Finset.sum_congr rfl fun k hk ↦ by
    rw [hrepr k, ite_eq_left_iff.mpr fun h ↦ absurd hk h]) (tsum_congr fun ⟨k, hk⟩ ↦ by
    have hkS : k ∉ S := hk; rw [hrepr k, ite_eq_right_iff.mpr fun h ↦ absurd h hkS])

private lemma toLp_sum_fourier_eq (S : Finset ℤ) (c : ℤ → ℂ) :
    ContinuousMap.toLp (E := ℂ) 2 (AddCircle.haarAddCircle (T := (1 : ℝ))) ℂ
        (∑ k ∈ S, c k • fourier (T := (1 : ℝ)) k) =
      ∑ k ∈ S, c k • fourierBasis (T := (1 : ℝ)) k := by
  rw [map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul]; exact congrArg (c k • ·) (congrFun (coe_fourierBasis (T := (1 : ℝ))) k).symm

private lemma bestApprox_finset_fourier_eq (a : L2Torus) (S : Finset ℤ) :
    (⨅ (c : ℤ → ℂ), ENNReal.ofReal ‖a - ∑ k ∈ S, c k • fourierBasis (T := (1 : ℝ)) k‖) =
      ENNReal.ofReal (Real.sqrt (∑' k : ↥(S : Set ℤ)ᶜ, ‖fourierCoeff (⇑a) k‖ ^ 2)) := by
  refine le_antisymm (iInf_le_of_le (fun k ↦ fourierCoeff (⇑a) k) (ENNReal.ofReal_le_ofReal ?_))
    (le_iInf fun c ↦ ENNReal.ofReal_le_ofReal ((Real.sqrt_le_sqrt (by
      rw [norm_sq_sub_sum_fourierBasis]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))).trans_eq
        (Real.sqrt_sq (norm_nonneg _))))
  have hsq := norm_sq_sub_sum_fourierBasis a S (fun k ↦ fourierCoeff (⇑a) k)
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, zero_add] at hsq
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

private lemma tsum_compl_Icc_eq_tsum_abs_ge (f : ℤ → ℝ) (m : ℕ) {n : ℤ} (hm : (m : ℤ) + 1 = n) :
    ∑' k : ↥((Finset.Icc (-(m : ℤ)) m : Finset ℤ) : Set ℤ)ᶜ, f k =
      ∑' k : {k : ℤ // n ≤ |k|}, f k :=
  (Equiv.subtypeEquivRight (p := fun k : ℤ ↦ k ∈ ((Finset.Icc (-(m : ℤ)) m : Finset ℤ) : Set ℤ)ᶜ)
    (q := fun k : ℤ ↦ n ≤ |k|) fun k ↦ by
      simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_Icc]
      rcases abs_cases k <;> omega).tsum_eq (fun k : {k : ℤ // n ≤ |k|} ↦ f k.1)

private lemma groupCouple_bestApprox_fourier_eq {A₀ : Type*} [AddCommGroup A₀] [Norm A₀]
    (C : Interpolation.GroupCouple A₀ L2Torus L2Torus) (toCont : A₀ → C(UnitAddCircle, ℂ))
    (h_emb₀ : ∀ a₀, C.embed₀ a₀ =
      ContinuousMap.toLp (E := ℂ) 2 (AddCircle.haarAddCircle (T := (1 : ℝ))) ℂ (toCont a₀))
    (h_emb₁ : ∀ a₁, C.embed₁ a₁ = a₁) (a : L2Torus) (S : Finset ℤ) (Q : A₀ → Prop)
    (h_mk : ∀ c : ℤ → ℂ, ∃ a₀ : A₀, Q a₀ ∧
      toCont a₀ = ∑ k ∈ S, c k • fourier (T := (1 : ℝ)) k)
    (h_un : ∀ a₀ : A₀, Q a₀ → ∃ c : ℤ → ℂ,
      toCont a₀ = ∑ k ∈ S, c k • fourier (T := (1 : ℝ)) k) :
    (⨅ a₀ : A₀, ⨅ a₁ : L2Torus, ⨅ (_ : C.fstToSum a₀ + C.sndToSum a₁ = C.sndToSum a),
      ⨅ (_ : Q a₀), ENNReal.ofReal ‖a₁‖) =
      ENNReal.ofReal (Real.sqrt (∑' k : ↥(S : Set ℤ)ᶜ, ‖fourierCoeff (⇑a) k‖ ^ 2)) := by
  rw [← bestApprox_finset_fourier_eq a S]
  refine le_antisymm (le_iInf fun c ↦ ?_)
    (le_iInf fun a₀ ↦ le_iInf fun a₁ ↦ le_iInf fun hsum ↦ le_iInf fun hQ ↦ ?_)
  · obtain ⟨a₀, hQ, hto⟩ := h_mk c
    exact iInf_le_of_le a₀ (iInf_le_of_le (a - ∑ k ∈ S, c k • fourierBasis (T := (1 : ℝ)) k)
      (iInf_le_of_le (Subtype.ext (by
        rw [AddSubgroup.coe_add, C.coe_fstToSum, C.coe_sndToSum, C.coe_sndToSum, h_emb₀, h_emb₁,
          h_emb₁, hto, toLp_sum_fourier_eq, add_sub_cancel])) (iInf_le_of_le hQ le_rfl)))
  · obtain ⟨c, hto⟩ := h_un a₀ hQ; have hv := congrArg Subtype.val hsum
    rw [AddSubgroup.coe_add, C.coe_fstToSum, C.coe_sndToSum, C.coe_sndToSum, h_emb₀, h_emb₁,
      h_emb₁, hto, toLp_sum_fourier_eq] at hv
    rw [eq_sub_of_add_eq' hv]; exact iInf_le _ _

/-- Exact Parseval `E`-functional formula on `trigPolyCouple` for `n : ℕ`, `1 ≤ n`:
`E_strict(n, a) = √(∑' {|k| ≥ n - 1}, ‖â(k)‖²)`. -/
theorem trigPolyCouple_eFunctionalStrict_eq (a : L2Torus) {n : ℕ} (hn : 1 ≤ n) :
    trigPolyCouple.eFunctionalStrict (n : ℝ) (trigPolyCouple.sndToSum a) =
      ENNReal.ofReal (Real.sqrt (∑' k : {k : ℤ // (n - 1 : ℤ) ≤ |k|},
        ‖fourierCoeff (⇑a) k‖ ^ 2)) := by
  rw [trigPolyCouple.eFunctionalStrict_def]; rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [Nat.cast_one]
    refine (groupCouple_bestApprox_fourier_eq trigPolyCouple TrigPolySpace.toContinuousMap
        (fun _ ↦ rfl) (fun _ ↦ rfl) a ∅ (fun a₀ ↦ ‖a₀‖ < (1 : ℝ))
        (fun _ ↦ ⟨0, by simp, by simp⟩) (fun a₀ h ↦ ⟨0, by
          rw [(TrigPolySpace.norm_lt_one_iff a₀).mp h, TrigPolySpace.toContinuousMap_zero,
            Finset.sum_empty]⟩)).trans ?_
    congr 2; exact (Equiv.subtypeEquivRight (p := fun k : ℤ ↦ k ∈ ((∅ : Finset ℤ) : Set ℤ)ᶜ)
      (q := fun k : ℤ ↦ ((1 : ℕ) - 1 : ℤ) ≤ |k|) fun k ↦ by simp [abs_nonneg k]).tsum_eq
        (fun k : {k : ℤ // ((1 : ℕ) - 1 : ℤ) ≤ |k|} ↦ ‖fourierCoeff (⇑a) k.1‖ ^ 2)
  · rw [← tsum_compl_Icc_eq_tsum_abs_ge (fun k ↦ ‖fourierCoeff (⇑a) k‖ ^ 2) (n - 2) (by omega)]
    exact groupCouple_bestApprox_fourier_eq trigPolyCouple TrigPolySpace.toContinuousMap
      (fun _ ↦ rfl) (fun _ ↦ rfl) a (Finset.Icc (-((n - 2 : ℕ) : ℤ)) ((n - 2 : ℕ) : ℤ))
      (fun a₀ ↦ ‖a₀‖ < (n : ℝ))
      (fun c ↦ ⟨⟨_, mem_trigPolyAllSubgroup_iff.mpr ⟨n - 2, sum_Icc_fourier_mem c⟩⟩,
        (TrigPolySpace.norm_lt_nat_iff _ hn2).mpr (sum_Icc_fourier_mem c), rfl⟩)
      (fun a₀ ha₀ ↦ ⟨_, trigPoly_coe_sum_Icc ((TrigPolySpace.norm_lt_nat_iff a₀ hn2).mp ha₀)⟩)

theorem trigPolyCouple_eFunctionalStrict_sq (a : L2Torus) {n : ℕ} (hn : 1 ≤ n) :
    (trigPolyCouple.eFunctionalStrict (n : ℝ) (trigPolyCouple.sndToSum a)) ^ 2 =
      ENNReal.ofReal (∑' k : {k : ℤ // (n - 1 : ℤ) ≤ |k|}, ‖fourierCoeff (⇑a) k‖ ^ 2) := by
  rw [trigPolyCouple_eFunctionalStrict_eq a hn, sq, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
    Real.mul_self_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)]

/-- Non-strict Parseval `E`-functional formula on `trigPolyCouple` for `n : ℕ`, `1 ≤ n`:
`E(n, a) = √(∑' {|k| ≥ n}, ‖â(k)‖²)`. -/
theorem trigPolyCouple_eFunctional_eq (a : L2Torus) {n : ℕ} (hn : 1 ≤ n) :
    trigPolyCouple.eFunctional (n : ℝ) (trigPolyCouple.sndToSum a) =
      ENNReal.ofReal (Real.sqrt (∑' k : {k : ℤ // (n : ℤ) ≤ |k|},
        ‖fourierCoeff (⇑a) k‖ ^ 2)) := by
  rw [trigPolyCouple.eFunctional_def, ← tsum_compl_Icc_eq_tsum_abs_ge
    (fun k ↦ ‖fourierCoeff (⇑a) k‖ ^ 2) (n - 1) (n := (n : ℤ)) (by omega)]
  exact groupCouple_bestApprox_fourier_eq trigPolyCouple TrigPolySpace.toContinuousMap
    (fun _ ↦ rfl) (fun _ ↦ rfl) a (Finset.Icc (-((n - 1 : ℕ) : ℤ)) ((n - 1 : ℕ) : ℤ))
    (fun a₀ ↦ ‖a₀‖ ≤ (n : ℝ))
    (fun c ↦ ⟨⟨_, mem_trigPolyAllSubgroup_iff.mpr ⟨n - 1, sum_Icc_fourier_mem c⟩⟩,
      (TrigPolySpace.norm_le_nat_iff _ hn).mpr (sum_Icc_fourier_mem c), rfl⟩)
    (fun a₀ ha₀ ↦ ⟨_, trigPoly_coe_sum_Icc ((TrigPolySpace.norm_le_nat_iff a₀ hn).mp ha₀)⟩)

/-- Exact Parseval `E`-functional formula on `trigPolyMeanZeroCouple` for `n : ℕ`, `1 ≤ n`:
`E_strict(n, a) = √(‖â(0)‖² + ∑' {|k| ≥ n}, ‖â(k)‖²)`. -/
theorem trigPolyMeanZeroCouple_eFunctionalStrict_eq (a : L2Torus) {n : ℕ} (hn : 1 ≤ n) :
    trigPolyMeanZeroCouple.eFunctionalStrict (n : ℝ) (trigPolyMeanZeroCouple.sndToSum a) =
      ENNReal.ofReal (Real.sqrt (‖fourierCoeff (⇑a) 0‖ ^ 2 +
        ∑' k : {k : ℤ // (n : ℤ) ≤ |k|}, ‖fourierCoeff (⇑a) k‖ ^ 2)) := by
  set m : ℕ := n - 1; let S₀ := Finset.Icc (-(m : ℤ)) m; let S := S₀.erase 0
  have h0S₀ : (0 : ℤ) ∈ S₀ := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hsub_eq : ‖fourierCoeff (⇑a) 0‖ ^ 2 +
        ∑' k : {k : ℤ // (n : ℤ) ≤ |k|}, ‖fourierCoeff (⇑a) k‖ ^ 2 =
      ∑' k : ↥(S : Set ℤ)ᶜ, ‖fourierCoeff (⇑a) k‖ ^ 2 := by
    have hs := (hasSum_sq_fourierCoeff_norm_sq a).summable
    have h1 := hs.sum_add_tsum_compl (s := S₀); have h2 := hs.sum_add_tsum_compl (s := S)
    have h3 := (Finset.add_sum_erase S₀ (fun k : ℤ ↦ ‖fourierCoeff (⇑a) k‖ ^ 2) h0S₀).symm
    rw [← tsum_compl_Icc_eq_tsum_abs_ge (fun k ↦ ‖fourierCoeff (⇑a) k‖ ^ 2) m (by omega)]; linarith
  rw [hsub_eq, trigPolyMeanZeroCouple.eFunctionalStrict_def]
  refine groupCouple_bestApprox_fourier_eq trigPolyMeanZeroCouple TrigPolyMeanZero.toContinuousMap
    (fun _ ↦ rfl) (fun _ ↦ rfl) a S (fun a₀ ↦ ‖a₀‖ < (n : ℝ)) (fun c ↦ ?_) (fun a₀ ha₀ ↦ ?_)
  · let P := ∑ k ∈ S, c k • fourier (T := (1 : ℝ)) k
    have hP_sub : P ∈ AddCircle.trigPolySubspace 1 m := Submodule.sum_mem _ fun k hk ↦
      Submodule.smul_mem _ _ (AddCircle.fourier_mem_trigPolySubspace
        (abs_le.mpr (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hk))))
    have hP_zero : fourierCoeff (⇑P) 0 = 0 := by
      have hcoe : (⇑P : UnitAddCircle → ℂ) =
          ∑ k ∈ S, fun x ↦ ⇑(c k • fourier (T := (1 : ℝ)) k) x := by ext x; simp [P]
      rw [hcoe, congr_fun (fourierCoeff.sum S (fun k ↦ ⇑(c k • fourier (T := (1 : ℝ)) k))
        (fun k _ ↦ integrable_unitCircle _)) 0, Finset.sum_apply]
      exact Finset.sum_eq_zero fun k hk ↦ by
        rw [ContinuousMap.coe_smul, fourierCoeff.const_smul, fourierCoeff_fourier,
          Pi.single_eq_of_ne (Finset.ne_of_mem_erase hk).symm, smul_zero]
    exact ⟨⟨P, mem_trigPolyAllSubgroup_iff.mpr ⟨m, hP_sub⟩, hP_zero⟩,
      (TrigPolyMeanZero.norm_lt_nat_iff _ hn).mpr hP_sub, rfl⟩
  · refine ⟨fourierCoeff (⇑a₀.toContinuousMap), ?_⟩
    have hbase := trigPoly_coe_sum_Icc ((TrigPolyMeanZero.norm_lt_nat_iff a₀ hn).mp ha₀)
    rwa [← Finset.add_sum_erase _ _ h0S₀, a₀.coeff_zero, zero_smul, zero_add] at hbase

/-! #### 1.4 Bilateral Bernstein–Jackson & Jackson inequalities for `j : ℕ`, `1 ≤ j` -/

section TrigBilateral

theorem sOfTheta_inv_nat_add_one {j : ℕ} (hj : 1 ≤ j) : sOfTheta ((j : ℝ) + 1)⁻¹ = (j : ℝ) := by
  simpa only [thetaOfS_apply] using sOfTheta_thetaOfS (by exact_mod_cast hj : (0 : ℝ) < j)

private lemma inv_nat_add_one_pos (j : ℕ) : (0 : ℝ) < ((j : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)

private lemma groupCouple_jackson_nat {A₀ A₁ V : Type*} [AddCommGroup A₀] [Norm A₀]
    [AddCommGroup A₁] [Norm A₁] [AddCommGroup V] (C : Interpolation.GroupCouple A₀ A₁ V)
    {j : ℕ} (hj : 1 ≤ j) {q : ℝ≥0∞} (hq0 : q ≠ 0)
    (a : C.ApproxScaleSpace (j : ℝ) (tauOfThetaQ ((j : ℝ) + 1)⁻¹ q)) {n : ℕ} (hn : 1 ≤ n) :
    ENNReal.ofReal ((n : ℝ) ^ j) * C.eFunctionalStrict (n : ℝ) a.toSum ≤
      ENNReal.ofReal (sharpJacksonConst (j : ℝ) (tauOfThetaQ ((j : ℝ) + 1)⁻¹ q)) *
        ENNReal.ofReal ‖a‖ := by
  rw [← Real.rpow_natCast (n : ℝ) j, Interpolation.GroupCouple.ApproxScaleSpace.ofReal_norm a]
  simpa only [← sharpJacksonConst_apply] using C.eFunctionalStrict_le_approxScaleENorm
    (by exact_mod_cast hj) (tauOfThetaQ_ne_zero (inv_nat_add_one_pos j) hq0)
    (by exact_mod_cast hn) a.toSum

private lemma groupCouple_bilateral_nat {A₀ A₁ V : Type*} [AddCommGroup A₀] [Norm A₀]
    [AddCommGroup A₁] [Norm A₁] [AddCommGroup V] (C : Interpolation.GroupCouple A₀ A₁ V)
    {j : ℕ} (hj : 1 ≤ j) {q : ℝ≥0∞} (hq0 : q ≠ 0) (x : C.InterType) {n : ℕ} (hn : 1 ≤ n) :
    let τ := tauOfThetaQ ((j : ℝ) + 1)⁻¹ q
    ENNReal.ofReal ((n : ℝ) ^ j) * C.eFunctionalStrict (n : ℝ) (C.interToSum x) ≤
      ENNReal.ofReal (sharpJacksonConst (j : ℝ) τ) * C.approxScaleENorm (j : ℝ) τ (C.interToSum x) ∧
    C.approxScaleENorm (j : ℝ) τ (C.interToSum x) ≤
      ENNReal.ofReal (sharpBernsteinConst (j : ℝ) τ) *
        ENNReal.ofReal (‖C.interFst x‖ ^ j * ‖C.interSnd x‖) ∧
    ENNReal.ofReal (sharpJacksonConst (j : ℝ) τ) * C.approxScaleENorm (j : ℝ) τ (C.interToSum x) ≤
      ENNReal.ofReal (‖C.interFst x‖ ^ j * ‖C.interSnd x‖) ∧
    ENNReal.ofReal (sharpJacksonConst (j : ℝ) τ) * C.approxScaleENorm (j : ℝ) τ (C.interToSum x) ≤
      ENNReal.ofReal (Real.sqrt 2 * (‖C.interFst x‖ ^ j * ‖C.interSnd x‖)) := by
  intro τ; have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hτ0 := tauOfThetaQ_ne_zero (inv_nat_add_one_pos j) hq0
  have hJ : ENNReal.ofReal ((n : ℝ) ^ j) * C.eFunctionalStrict (n : ℝ) (C.interToSum x) ≤
      ENNReal.ofReal (sharpJacksonConst (j : ℝ) τ) *
        C.approxScaleENorm (j : ℝ) τ (C.interToSum x) := by
    rw [← Real.rpow_natCast (n : ℝ) j]; simpa only [← sharpJacksonConst_apply] using
      C.eFunctionalStrict_le_approxScaleENorm hj0 hτ0 (by exact_mod_cast hn) (C.interToSum x)
  have hB : C.approxScaleENorm (j : ℝ) τ (C.interToSum x) ≤
      ENNReal.ofReal (sharpBernsteinConst (j : ℝ) τ) *
        ENNReal.ofReal (‖C.interFst x‖ ^ j * ‖C.interSnd x‖) := by
    rw [← Real.rpow_natCast ‖C.interFst x‖ j]
    simpa only [← sharpBernsteinConst_apply] using C.approxScaleENorm_interToSum_le hj0 hτ0 x
  have hJB : ENNReal.ofReal (sharpJacksonConst (j : ℝ) τ) *
      C.approxScaleENorm (j : ℝ) τ (C.interToSum x) ≤
      ENNReal.ofReal (‖C.interFst x‖ ^ j * ‖C.interSnd x‖) := by
    refine (mul_le_mul_of_nonneg_left hB zero_le).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (sharpJacksonConst_pos hj0 hτ0).le,
      sharpJacksonConst_mul_sharpBernsteinConst hj0 hτ0, ENNReal.ofReal_one, one_mul]
  have hsqrt : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hnn := mul_nonneg (pow_nonneg (C.quasi₀.norm_nonneg (C.interFst x)) j)
    (C.quasi₁.norm_nonneg (C.interSnd x))
  exact ⟨hJ, hB, hJB, hJB.trans (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left hnn hsqrt))⟩

private lemma tau_mul_nat_add_one_eq {j : ℕ} {q : ℝ≥0∞} (hqtop : q ≠ ∞) :
    (tauOfThetaQ ((j : ℝ) + 1)⁻¹ q).toReal * ((j : ℝ) + 1) = q.toReal := by
  rw [tauOfThetaQ_toReal (inv_nat_add_one_pos j).le hqtop]
  field_simp [(by positivity : (j : ℝ) + 1 ≠ 0)]

private lemma sharpJacksonConst_le_printedCConst_inv_nat {j : ℕ} (hj : 1 ≤ j) {q : ℝ≥0∞}
    (hq0 : q ≠ 0) (hq1 : q ≤ 1 ∨ q = ∞) :
    sharpJacksonConst (j : ℝ) (tauOfThetaQ ((j : ℝ) + 1)⁻¹ q) ≤
      printedCConst (j : ℝ) (tauOfThetaQ ((j : ℝ) + 1)⁻¹ q) := by
  rcases hq1 with hle | rfl
  · have hqtop : q ≠ ∞ := (hle.trans_lt ENNReal.one_lt_top).ne
    have hmul : (tauOfThetaQ ((j : ℝ) + 1)⁻¹ q).toReal * ((j : ℝ) + 1) ≤ 1 := by
      rw [tau_mul_nat_add_one_eq hqtop]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
    by_contra! hlt
    exact hmul.not_gt ((printedCConst_lt_sharpJacksonConst_iff (by exact_mod_cast hj)
      (tauOfThetaQ_ne_zero (inv_nat_add_one_pos j) hq0) (tauOfThetaQ_ne_top hqtop)).mp hlt)
  · simp [printedCConst_apply, sharpJacksonConst_apply]

private lemma printedCConst_mul_sharpBernsteinConst_le_one_inv_nat {j : ℕ} (hj : 1 ≤ j)
    {q : ℝ≥0∞} (hq1 : 1 ≤ q) :
    let τ := tauOfThetaQ ((j : ℝ) + 1)⁻¹ q
    printedCConst (j : ℝ) τ * sharpBernsteinConst (j : ℝ) τ ≤ 1 := by
  intro τ; rcases eq_or_ne q ∞ with rfl | hqtop
  · simp [τ, printedCConst_apply, sharpBernsteinConst_apply]
  · have hmul : 1 ≤ τ.toReal * ((j : ℝ) + 1) := by
      rw [show τ = tauOfThetaQ ((j : ℝ) + 1)⁻¹ q from rfl, tau_mul_nat_add_one_eq hqtop]
      exact (ENNReal.toReal_mono hqtop hq1).trans_eq' (by simp)
    exact printedCConst_mul_sharpBernsteinConst_le_one (by exact_mod_cast hj)
      (tauOfThetaQ_ne_zero (inv_nat_add_one_pos j) (zero_lt_one.trans_le hq1).ne')
      (tauOfThetaQ_ne_top hqtop) hmul

/-- **Sharp Jackson inequality on `trigPolyCouple`** for `j : ℕ`, `1 ≤ j`. -/
theorem trigPolyCouple_jackson {j : ℕ} (hj : 1 ≤ j) {q : ℝ≥0∞} (hq0 : q ≠ 0)
    (a : trigPolyCouple.ApproxScaleSpace (j : ℝ) (tauOfThetaQ ((j : ℝ) + 1)⁻¹ q))
    {n : ℕ} (hn : 1 ≤ n) :
    ENNReal.ofReal ((n : ℝ) ^ j) * trigPolyCouple.eFunctionalStrict (n : ℝ) a.toSum ≤
      ENNReal.ofReal (sharpJacksonConst (j : ℝ) (tauOfThetaQ ((j : ℝ) + 1)⁻¹ q)) *
        ENNReal.ofReal ‖a‖ := groupCouple_jackson_nat trigPolyCouple hj hq0 a hn

/-- **Sharp bilateral Bernstein–Jackson inequality on `trigPolyCouple.InterType`**
(plus `2^{1/2}`-weakened upper bound) for `j : ℕ`, `1 ≤ j`. -/
theorem trigPolyCouple_bilateral {j : ℕ} (hj : 1 ≤ j) {q : ℝ≥0∞} (hq0 : q ≠ 0)
    (x : trigPolyCouple.InterType) {n : ℕ} (hn : 1 ≤ n) :
    let C := trigPolyCouple; let τ := tauOfThetaQ ((j : ℝ) + 1)⁻¹ q
    ENNReal.ofReal ((n : ℝ) ^ j) * C.eFunctionalStrict (n : ℝ) (C.interToSum x) ≤
      ENNReal.ofReal (sharpJacksonConst (j : ℝ) τ) * C.approxScaleENorm (j : ℝ) τ (C.interToSum x) ∧
    C.approxScaleENorm (j : ℝ) τ (C.interToSum x) ≤ ENNReal.ofReal (sharpBernsteinConst (j : ℝ) τ) *
      ENNReal.ofReal (‖C.interFst x‖ ^ j * ‖C.interSnd x‖) ∧
    ENNReal.ofReal (sharpJacksonConst (j : ℝ) τ) * C.approxScaleENorm (j : ℝ) τ (C.interToSum x) ≤
      ENNReal.ofReal (‖C.interFst x‖ ^ j * ‖C.interSnd x‖) ∧
    ENNReal.ofReal (sharpJacksonConst (j : ℝ) τ) * C.approxScaleENorm (j : ℝ) τ (C.interToSum x) ≤
      ENNReal.ofReal (Real.sqrt 2 * (‖C.interFst x‖ ^ j * ‖C.interSnd x‖)) :=
  groupCouple_bilateral_nat trigPolyCouple hj hq0 x hn

/-- **Sharp Jackson inequality on `trigPolyMeanZeroCouple`** for `j : ℕ`, `1 ≤ j`. -/
theorem trigPolyMeanZeroCouple_jackson {j : ℕ} (hj : 1 ≤ j) {q : ℝ≥0∞} (hq0 : q ≠ 0)
    (a : trigPolyMeanZeroCouple.ApproxScaleSpace (j : ℝ) (tauOfThetaQ ((j : ℝ) + 1)⁻¹ q))
    {n : ℕ} (hn : 1 ≤ n) :
    ENNReal.ofReal ((n : ℝ) ^ j) * trigPolyMeanZeroCouple.eFunctionalStrict (n : ℝ) a.toSum ≤
      ENNReal.ofReal (sharpJacksonConst (j : ℝ) (tauOfThetaQ ((j : ℝ) + 1)⁻¹ q)) *
        ENNReal.ofReal ‖a‖ := groupCouple_jackson_nat trigPolyMeanZeroCouple hj hq0 a hn

/-- **Sharp bilateral Bernstein–Jackson inequality on `trigPolyMeanZeroCouple.InterType`**
(plus `2^{1/2}`-weakened upper bound) for `j : ℕ`, `1 ≤ j`. -/
theorem trigPolyMeanZeroCouple_bilateral {j : ℕ} (hj : 1 ≤ j) {q : ℝ≥0∞} (hq0 : q ≠ 0)
    (x : trigPolyMeanZeroCouple.InterType) {n : ℕ} (hn : 1 ≤ n) :
    let τ := tauOfThetaQ ((j : ℝ) + 1)⁻¹ q
    ENNReal.ofReal ((n : ℝ) ^ j) *
        trigPolyMeanZeroCouple.eFunctionalStrict (n : ℝ) (trigPolyMeanZeroCouple.interToSum x) ≤
      ENNReal.ofReal (sharpJacksonConst (j : ℝ) τ) *
        trigPolyMeanZeroCouple.approxScaleENorm (j : ℝ) τ (trigPolyMeanZeroCouple.interToSum x) ∧
    trigPolyMeanZeroCouple.approxScaleENorm (j : ℝ) τ (trigPolyMeanZeroCouple.interToSum x) ≤
      ENNReal.ofReal (sharpBernsteinConst (j : ℝ) τ) * ENNReal.ofReal
        (‖trigPolyMeanZeroCouple.interFst x‖ ^ j * ‖trigPolyMeanZeroCouple.interSnd x‖) ∧
    ENNReal.ofReal (sharpJacksonConst (j : ℝ) τ) *
        trigPolyMeanZeroCouple.approxScaleENorm (j : ℝ) τ (trigPolyMeanZeroCouple.interToSum x) ≤
      ENNReal.ofReal
        (‖trigPolyMeanZeroCouple.interFst x‖ ^ j * ‖trigPolyMeanZeroCouple.interSnd x‖) ∧
    ENNReal.ofReal (sharpJacksonConst (j : ℝ) τ) *
        trigPolyMeanZeroCouple.approxScaleENorm (j : ℝ) τ (trigPolyMeanZeroCouple.interToSum x) ≤
      ENNReal.ofReal (Real.sqrt 2 *
        (‖trigPolyMeanZeroCouple.interFst x‖ ^ j * ‖trigPolyMeanZeroCouple.interSnd x‖)) :=
  groupCouple_bilateral_nat trigPolyMeanZeroCouple hj hq0 x hn

/-- Printed-constant `printedCConst (j : ℝ) τ` left-hand Jackson inequality on `trigPolyCouple`
holds whenever `q ≤ 1` (or `q = ∞`). -/
theorem trigPolyCouple_jackson_printed_of_le_one {j : ℕ} (hj : 1 ≤ j) {q : ℝ≥0∞} (hq0 : q ≠ 0)
    (hq1 : q ≤ 1 ∨ q = ∞)
    (a : trigPolyCouple.ApproxScaleSpace (j : ℝ) (tauOfThetaQ ((j : ℝ) + 1)⁻¹ q))
    {n : ℕ} (hn : 1 ≤ n) :
    ENNReal.ofReal ((n : ℝ) ^ j) * trigPolyCouple.eFunctionalStrict (n : ℝ) a.toSum ≤
      ENNReal.ofReal (printedCConst (j : ℝ) (tauOfThetaQ ((j : ℝ) + 1)⁻¹ q)) *
        ENNReal.ofReal ‖a‖ :=
  (trigPolyCouple_jackson hj hq0 a hn).trans
    (by have := sharpJacksonConst_le_printedCConst_inv_nat hj hq0 hq1; gcongr)

/-- Printed-constant `printedCConst (j : ℝ) τ` right-hand Bernstein inequality on `trigPolyCouple`
holds whenever `1 ≤ q`. -/
theorem trigPolyCouple_bernstein_printed_of_one_le {j : ℕ} (hj : 1 ≤ j) {q : ℝ≥0∞} (hq1 : 1 ≤ q)
    (x : trigPolyCouple.InterType) :
    let τ := tauOfThetaQ ((j : ℝ) + 1)⁻¹ q
    ENNReal.ofReal (printedCConst (j : ℝ) τ) *
        trigPolyCouple.approxScaleENorm (j : ℝ) τ (trigPolyCouple.interToSum x) ≤
      ENNReal.ofReal (Real.sqrt 2 *
        (‖trigPolyCouple.interFst x‖ ^ j * ‖trigPolyCouple.interSnd x‖)) := by
  intro τ; have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  have hsqrt : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hnn := mul_nonneg (pow_nonneg (TrigPolySpace.norm_nonneg (trigPolyCouple.interFst x)) j)
    (norm_nonneg (trigPolyCouple.interSnd x))
  refine (mul_le_mul_of_nonneg_left (trigPolyCouple_bilateral hj hq0 x le_rfl).2.1 zero_le).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (printedCConst_pos hj0
    (tauOfThetaQ_ne_zero (inv_nat_add_one_pos j) hq0)).le]
  refine (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
    (printedCConst_mul_sharpBernsteinConst_le_one_inv_nat hj hq1)) zero_le).trans ?_
  rw [ENNReal.ofReal_one, one_mul]; exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left hnn hsqrt)

/-- Exact sharpness of `sharpJacksonConst` and `sharpBernsteinConst` on `1 : TrigPolySpace`
(`1^j * E(1, 1) = 1`), showing `printedCConst j τ` fails Jackson for `1 < q < ∞`. -/
theorem trigPolySpace_one_sharpness {j : ℕ} (hj : 1 ≤ j) {q : ℝ≥0∞} (hq1 : 1 < q)
    (hqtop : q ≠ ∞) :
    let τ := tauOfThetaQ ((j : ℝ) + 1)⁻¹ q
    let oneP : TrigPolySpace :=
      ⟨1, mem_trigPolyAllSubgroup_iff.mpr ⟨0, AddCircle.one_mem_trigPolySubspace 1 0⟩⟩
    let u := trigPolyCouple.fstToSum oneP
    trigPolyCouple.eFunctionalStrict 1 u = 1 ∧
    trigPolyCouple.approxScaleENorm (j : ℝ) τ u =
      ENNReal.ofReal (sharpBernsteinConst (j : ℝ) τ) ∧
    ENNReal.ofReal (printedCConst (j : ℝ) τ) * trigPolyCouple.approxScaleENorm (j : ℝ) τ u <
      ENNReal.ofReal ((1 : ℝ) ^ j) * trigPolyCouple.eFunctionalStrict 1 u := by
  intro τ oneP u; have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hτ0 := tauOfThetaQ_ne_zero (inv_nat_add_one_pos j) (zero_lt_one.trans hq1).ne'
  have hτtop := tauOfThetaQ_ne_top (θ := ((j : ℝ) + 1)⁻¹) hqtop
  have honeP_ne : oneP ≠ 0 := fun h ↦ by
    have hv := DFunLike.congr_fun (congrArg TrigPolySpace.toContinuousMap h) 0; simp [oneP] at hv
  have honeP_norm : ‖oneP‖ = 1 := by rw [TrigPolySpace.norm_of_ne_zero honeP_ne]; simp [oneP]
  have honeL2_norm : ‖trigPolyToL2 oneP‖ = 1 := by
    have heq : trigPolyToL2 oneP = fourierBasis (T := (1 : ℝ)) 0 := by
      change ContinuousMap.toLp (E := ℂ) 2 (AddCircle.haarAddCircle (T := (1 : ℝ))) ℂ
        oneP.toContinuousMap = fourierBasis (T := (1 : ℝ)) 0
      rw [show oneP.toContinuousMap = fourier (T := (1 : ℝ)) 0 by ext x; simp [oneP]]
      exact (congrFun (coe_fourierBasis (T := (1 : ℝ))) 0).symm
    rw [heq, (fourierBasis (T := (1 : ℝ))).orthonormal.1 0]
  have hu_snd : trigPolyCouple.sndToSum (trigPolyToL2 oneP) = u :=
    Subtype.ext (by rw [trigPolyCouple.coe_sndToSum, trigPolyCouple.coe_fstToSum]; rfl)
  have hE_eq : ∀ t : ℝ, 0 < t →
      trigPolyCouple.eFunctionalStrict t u = if t ≤ 1 then 1 else 0 := fun t ht ↦ by
    split_ifs with hle
    · refine le_antisymm ?_ ?_
      · have h0 := trigPolyCouple.eFunctionalStrict_le_of_decomp (u := u) (a₀ := 0)
          (a₁ := trigPolyToL2 oneP) (by simp [hu_snd]) (by simpa using ht)
        rwa [honeL2_norm, ENNReal.ofReal_one] at h0
      · rw [trigPolyCouple.eFunctionalStrict_def]
        refine le_iInf fun a₀ ↦ le_iInf fun a₁ ↦ le_iInf fun hsum ↦ le_iInf fun ha₀ ↦ ?_
        have ha₀0 : a₀ = 0 := (TrigPolySpace.norm_lt_one_iff a₀).mp (ha₀.trans_le hle)
        have hv := congrArg Subtype.val hsum
        rw [AddSubgroup.coe_add, trigPolyCouple.coe_fstToSum, trigPolyCouple.coe_sndToSum,
          trigPolyCouple.coe_fstToSum, ha₀0, map_zero, zero_add] at hv
        change a₁ = trigPolyToL2 oneP at hv; rw [hv, honeL2_norm, ENNReal.ofReal_one]
    · rw [← nonpos_iff_eq_zero]
      simpa using trigPolyCouple.eFunctionalStrict_le_of_decomp (u := u) (a₀ := oneP) (a₁ := 0)
        (by simp [u]) (honeP_norm ▸ not_le.mp hle)
  have hE1 : trigPolyCouple.eFunctionalStrict 1 u = 1 := by simpa using hE_eq 1 one_pos
  have hp : 0 < τ.toReal := ENNReal.toReal_pos hτ0 hτtop
  have hnorm_eq : trigPolyCouple.approxScaleENorm (j : ℝ) τ u =
      ENNReal.ofReal (sharpBernsteinConst (j : ℝ) τ) := by
    set α := τ.toReal * (j : ℝ); have hα : 0 < α := mul_pos hp hj0
    rw [trigPolyCouple.approxScaleENorm_eq_strict hj0,
      ite_eq_right_iff.mpr fun h ↦ absurd h hτ0, ite_eq_right_iff.mpr fun h ↦ absurd h hτtop]
    have hae : ∀ᵐ t ∂TauCeti.multHaar,
        (ENNReal.ofReal (t ^ (j : ℝ)) * trigPolyCouple.eFunctionalStrict t u) ^ τ.toReal =
          (Iic (1 : ℝ)).indicator (fun t ↦ ENNReal.ofReal (t ^ α)) t := by
      filter_upwards [TauCeti.ae_pos_multHaar] with t ht; rw [hE_eq t ht]; by_cases hle : t ≤ 1
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h, mul_one, indicator_of_mem (mem_Iic.mpr hle),
          ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos ht _), ← Real.rpow_mul ht.le,
          mul_comm (j : ℝ) τ.toReal]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle, mul_zero, ENNReal.zero_rpow_of_pos hp,
          indicator_of_notMem (by simpa using hle)]
    rw [lintegral_congr_ae hae, lintegral_indicator measurableSet_Iic, ← TauCeti.map_volume_exp,
      setLIntegral_map measurableSet_Iic (by fun_prop) Real.measurable_exp,
      show Real.exp ⁻¹' Iic (1 : ℝ) = Iic 0 by ext x; simp [Real.exp_le_one_iff]]
    simp_rw [show ∀ x : ℝ, ENNReal.ofReal (Real.exp x ^ α) = ENNReal.ofReal (Real.exp (α * x))
      from fun x ↦ by rw [← Real.exp_mul, mul_comm]]
    rw [TauCeti.lintegral_Iic_ofReal_exp_mul hα, ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hα),
      sharpBernsteinConst_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hτtop,
      Real.rpow_neg hα.le, ← Real.inv_rpow hα.le, one_div]
  refine ⟨hE1, hnorm_eq, ?_⟩
  rw [hE1, hnorm_eq, one_pow, ENNReal.ofReal_one, one_mul,
    ← ENNReal.ofReal_mul (printedCConst_pos hj0 hτ0).le, ← ENNReal.ofReal_one,
    ENNReal.ofReal_lt_ofReal_iff zero_lt_one,
    printedCConst_mul_sharpBernsteinConst_lt_one_iff hj0 hτ0 hτtop, tau_mul_nat_add_one_eq hqtop]
  simpa using ENNReal.toReal_strict_mono hqtop hq1

end TrigBilateral

end Part2aTrigPoly

/-! ### 2. Part 2b: `L^∞(𝕋)`-valued functions `X → Lp ℂ ∞ haarAddCircle` -/

section Part2bLInfTorus

/-- The Banach space `L^∞(𝕋)` with respect to normalized Haar measure on `UnitAddCircle`. -/
abbrev LInfTorus : Type := Lp ℂ ∞ (AddCircle.haarAddCircle (T := (1 : ℝ)))

/-! #### 2.1 `L0AEEqFun` and `lpZeroInfCouple` via `AEEqFun` (no `SecondCountableTopology`) -/

/-- Quasi-normed Abelian group `L^0_μ(E)` inside `X →ₘ[μ] E` using `StronglyMeasurable`
representatives, requiring no `MeasurableSpace E` or `SecondCountableTopology E`. -/
@[ext] structure L0AEEqFun (X E : Type*) [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure X) where
  /-- Underlying `μ`-a.e. equivalence class in `X →ₘ[μ] E`. -/
  toAEEqFun : X →ₘ[μ] E
  /-- Finiteness of `eLpZeroFun μ toAEEqFun`. -/
  mem : eLpZeroFun μ (toAEEqFun : X → E) < ∞

namespace L0AEEqFun

section Ops
variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] {μ : Measure X}

instance : Zero (L0AEEqFun X E μ) :=
  ⟨⟨0, by rw [eLpZeroFun_congr_ae AEEqFun.coeFn_zero, eLpZeroFun_zero]; exact ENNReal.zero_lt_top⟩⟩
instance : Add (L0AEEqFun X E μ) := ⟨fun u v ↦ ⟨u.toAEEqFun + v.toAEEqFun, by
  rw [eLpZeroFun_congr_ae (AEEqFun.coeFn_add u.toAEEqFun v.toAEEqFun)]
  exact (eLpZeroFun_add_le μ _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨u.mem, v.mem⟩)⟩⟩
instance : Neg (L0AEEqFun X E μ) := ⟨fun u ↦ ⟨-u.toAEEqFun, by
  rw [eLpZeroFun_congr_ae (AEEqFun.coeFn_neg u.toAEEqFun), eLpZeroFun_neg]; exact u.mem⟩⟩
instance : Sub (L0AEEqFun X E μ) := ⟨fun u v ↦ ⟨u.toAEEqFun - v.toAEEqFun, by
  rw [eLpZeroFun_congr_ae (AEEqFun.coeFn_sub u.toAEEqFun v.toAEEqFun), sub_eq_add_neg]
  exact (eLpZeroFun_add_le μ _ _).trans_lt
    (ENNReal.add_lt_top.mpr ⟨u.mem, by simpa only [eLpZeroFun_neg] using v.mem⟩)⟩⟩
instance : AddCommGroup (L0AEEqFun X E μ) where
  add_assoc _ _ _ := L0AEEqFun.ext (add_assoc _ _ _); zero_add _ := L0AEEqFun.ext (zero_add _)
  add_zero _ := L0AEEqFun.ext (add_zero _); nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel _ := L0AEEqFun.ext (neg_add_cancel _); add_comm _ _ := L0AEEqFun.ext (add_comm _ _)
  sub_eq_add_neg _ _ := L0AEEqFun.ext (sub_eq_add_neg _ _)

@[simp] theorem toAEEqFun_zero : (0 : L0AEEqFun X E μ).toAEEqFun = 0 := by rfl
@[simp] theorem toAEEqFun_add (u v : L0AEEqFun X E μ) :
    (u + v).toAEEqFun = u.toAEEqFun + v.toAEEqFun := by rfl
@[simp] theorem toAEEqFun_neg (u : L0AEEqFun X E μ) : (-u).toAEEqFun = -u.toAEEqFun := by rfl
instance : Norm (L0AEEqFun X E μ) := ⟨fun u ↦ (eLpZeroFun μ (u.toAEEqFun : X → E)).toReal⟩
theorem norm_def (u : L0AEEqFun X E μ) :
    ‖u‖ = (eLpZeroFun μ (u.toAEEqFun : X → E)).toReal := by rfl
@[simp] theorem ofReal_norm (u : L0AEEqFun X E μ) :
    ENNReal.ofReal ‖u‖ = eLpZeroFun μ (u.toAEEqFun : X → E) := ENNReal.ofReal_toReal u.mem.ne

/-- Construct `L0AEEqFun X E μ` from an `AEStronglyMeasurable` map of finite support measure. -/
def ofAEStronglyMeasurable {f : X → E} (hf : AEStronglyMeasurable f μ)
    (hfin : eLpZeroFun μ f < ∞) : L0AEEqFun X E μ :=
  ⟨AEEqFun.mk f hf, by rw [eLpZeroFun_congr_ae (AEEqFun.coeFn_mk f hf)]; exact hfin⟩
@[simp] theorem toAEEqFun_ofAEStronglyMeasurable {f : X → E} (hf : AEStronglyMeasurable f μ)
    (hfin : eLpZeroFun μ f < ∞) :
    (ofAEStronglyMeasurable hf hfin).toAEEqFun = AEEqFun.mk f hf := by rfl
theorem ofReal_norm_ofAEStronglyMeasurable {f : X → E} (hf : AEStronglyMeasurable f μ)
    (hfin : eLpZeroFun μ f < ∞) :
    ENNReal.ofReal ‖ofAEStronglyMeasurable hf hfin‖ = eLpZeroFun μ f := by
  rw [ofReal_norm, toAEEqFun_ofAEStronglyMeasurable]
  exact eLpZeroFun_congr_ae (AEEqFun.coeFn_mk f hf)

theorem measurableSet_support (u : L0AEEqFun X E μ) :
    MeasurableSet {x : X | u.toAEEqFun x ≠ 0} := by
  rw [show {x : X | u.toAEEqFun x ≠ 0} = (fun x ↦ ‖u.toAEEqFun x‖) ⁻¹' {(0 : ℝ)}ᶜ by
    ext x; simp [norm_eq_zero]]
  exact u.toAEEqFun.stronglyMeasurable.norm.measurable (measurableSet_singleton (0 : ℝ)).compl

end Ops

/-- `L0AEEqFun X E μ` is a `1`-quasi-normed Abelian group. -/
theorem isQuasiNormedGroup (X E : Type*) [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure X) : NormedSpace.IsQuasiNormedGroup (L0AEEqFun X E μ) 1 := by
  refine ⟨le_rfl, fun _ ↦ ENNReal.toReal_nonneg, fun u ↦ ⟨fun hu ↦ L0AEEqFun.ext ?_, by
    rintro rfl; simp [norm_def, eLpZeroFun_congr_ae AEEqFun.coeFn_zero]⟩, fun u ↦ ?_, fun u v ↦ ?_⟩
  · have he0 : eLpZeroFun μ (u.toAEEqFun : X → E) = 0 := by
      rw [← ofReal_norm, hu, ENNReal.ofReal_zero]
    rw [toAEEqFun_zero]
    exact AEEqFun.ext (((eLpZeroFun_eq_zero_iff μ _).mp he0).trans AEEqFun.coeFn_zero.symm)
  · simp only [norm_def, toAEEqFun_neg]
    rw [eLpZeroFun_congr_ae (AEEqFun.coeFn_neg u.toAEEqFun), eLpZeroFun_neg]
  · simp only [norm_def, one_mul]
    rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
      ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (u + v).mem.ne, ENNReal.ofReal_toReal u.mem.ne,
      ENNReal.ofReal_toReal v.mem.ne, toAEEqFun_add,
      eLpZeroFun_congr_ae (AEEqFun.coeFn_add u.toAEEqFun v.toAEEqFun)]
    exact eLpZeroFun_add_le μ _ _

/-- Canonical additive embedding `L0AEEqFun X E μ →+ (X →ₘ[μ] E)`. -/
def toAEEqFunHom (X E : Type*) [MeasurableSpace X] [NormedAddCommGroup E] (μ : Measure X) :
    L0AEEqFun X E μ →+ (X →ₘ[μ] E) where
  toFun := toAEEqFun; map_zero' := rfl; map_add' _ _ := rfl

end L0AEEqFun

/-- Compatible couple `(L^0_μ(E), L^∞_μ(E))` inside `X →ₘ[μ] E` using `MeasureTheory.Lp E ∞ μ`
and `L0AEEqFun X E μ`, requiring no `SecondCountableTopology E`. -/
def lpZeroInfCouple (X E : Type*) [MeasurableSpace X] [NormedAddCommGroup E] (μ : Measure X) :
    Interpolation.GroupCouple (L0AEEqFun X E μ) (MeasureTheory.Lp E ∞ μ) (X →ₘ[μ] E) where
  embed₀ := L0AEEqFun.toAEEqFunHom X E μ; embed₁ := (MeasureTheory.Lp E ∞ μ).subtype
  embed₀_injective _ _ h := L0AEEqFun.ext h; embed₁_injective := Subtype.coe_injective
  K₀ := 1; K₁ := 1; quasi₀ := L0AEEqFun.isQuasiNormedGroup X E μ
  quasi₁ := NormedSpace.IsQuasiNormedGroup.ofNormedAddCommGroup (MeasureTheory.Lp E ∞ μ)

private lemma measure_setOf_enorm_gt_le_of_aeeq_decomp {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : Measure X} (g₀ : L0AEEqFun X E μ) (g₁ : MeasureTheory.Lp E ∞ μ)
    (f : X →ₘ[μ] E) (hsum : g₀.toAEEqFun + (g₁ : X →ₘ[μ] E) = f) :
    μ {x : X | ENNReal.ofReal ‖g₁‖ < ‖f x‖ₑ} ≤ ENNReal.ofReal ‖g₀‖ := by
  have hsum_ae : (g₀.toAEEqFun : X → E) + (g₁ : X → E) =ᵐ[μ] (f : X → E) :=
    (AEEqFun.coeFn_add g₀.toAEEqFun (g₁ : X →ₘ[μ] E)).symm.trans (by rw [hsum])
  have hbd₁ : ∀ᵐ x ∂μ, ‖g₁ x‖ₑ ≤ ENNReal.ofReal ‖g₁‖ := by
    rw [MeasureTheory.Lp.norm_def, ENNReal.ofReal_toReal (MeasureTheory.Lp.eLpNorm_ne_top g₁),
      eLpNorm_exponent_top (MeasureTheory.Lp.aestronglyMeasurable g₁),
      eLpNormEssSup_eq_essSup_eNorm]
    exact ENNReal.ae_le_essSup (fun x ↦ ‖g₁ x‖ₑ)
  let N : Set X := {x : X | ¬ (g₀.toAEEqFun x + g₁ x = f x ∧ ‖g₁ x‖ₑ ≤ ENNReal.ofReal ‖g₁‖)}
  have hN : μ N = 0 := by rw [← ae_iff]; filter_upwards [hsum_ae, hbd₁] with x h1 h2; exact ⟨h1, h2⟩
  refine (measure_mono fun x hx ↦ ?_).trans ((measure_union_le {x | g₀.toAEEqFun x ≠ 0} N).trans_eq
    (by rw [hN, add_zero, L0AEEqFun.ofReal_norm, eLpZeroFun_def]))
  by_cases hxN : x ∈ N; · exact Or.inr hxN
  · left; intro hg0; simp only [N, Set.mem_ofPred_eq, not_not] at hxN
    exact not_le_of_gt (Set.mem_ofPred_eq.mp hx) (by rw [← hxN.1, hg0, zero_add]; exact hxN.2)

theorem isSeparated_lpZeroInfCouple (X E : Type*) [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure X) : (lpZeroInfCouple X E μ).IsSeparated := by
  rw [Interpolation.GroupCouple.isSeparated_iff]; intro a₀ a₁ v hv ht₀ ht₁
  have hv_zero : ∀ r : ℝ, 0 < r → μ {x : X | ENNReal.ofReal r < ‖v x‖ₑ} = 0 := fun r hr ↦ by
    have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ‖a₀ n‖) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.continuousAt.tendsto).comp ht₀
    obtain ⟨N, hN⟩ := eventually_atTop.mp (ht₁ (Iio_mem_nhds hr))
    refine nonpos_iff_eq_zero.mp (ge_of_tendsto htend (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩))
    exact (measure_mono fun x hx ↦ lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (hN n hn).le) hx).trans
      (measure_setOf_enorm_gt_le_of_aeeq_decomp (a₀ n) (a₁ n) v (hv n))
  have hv_supp : μ {x : X | v x ≠ 0} = 0 := by
    have hunion : {x : X | v x ≠ 0} =
        ⋃ n : ℕ, {x : X | ENNReal.ofReal (1 / (n + 1 : ℝ)) < ‖v x‖ₑ} := by
      ext x; simp only [Set.mem_ofPred_eq, mem_iUnion]
      refine ⟨fun hx ↦ ?_, fun ⟨_, hn⟩ hv0 ↦ by rw [hv0, eNorm_zero] at hn; exact not_lt_zero hn⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hx)
      exact ⟨n, by rw [← _root_.ofReal_norm]; exact (ENNReal.ofReal_lt_ofReal_iff
        (norm_pos_iff.mpr hx)).mpr hn⟩
    rw [hunion]; exact measure_iUnion_null fun n ↦ hv_zero (1 / (n + 1 : ℝ)) (by positivity)
  exact AEEqFun.ext (Filter.EventuallyEq.trans (ae_iff.mpr (by simpa using hv_supp))
    AEEqFun.coeFn_zero.symm)

/-- **Exact `E`-functional identity** `E(t, f; L^0_μ(E), L^∞_μ(E)) = f*(t)` for all `t ≥ 0` and
`f : MeasureTheory.Lp E ∞ μ`. -/
theorem lpZeroInfCouple_eFunctional_sndToSum {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] (μ : Measure X) (f : MeasureTheory.Lp E ∞ μ) {t : ℝ} (ht : 0 ≤ t) :
    (lpZeroInfCouple X E μ).eFunctional t ((lpZeroInfCouple X E μ).sndToSum f) =
      μ.decreasingRearrangement (‖f ·‖ₑ) t := by
  set C := lpZeroInfCouple X E μ; set r : ℝ≥0∞ := μ.decreasingRearrangement (‖f ·‖ₑ) t
  have hr_lt_top : r < ∞ := (μ.decreasingRearrangement_le_essSup _ t).trans_lt (by
    rw [← eLpNormEssSup_eq_essSup_eNorm,
      ← eLpNorm_exponent_top (MeasureTheory.Lp.aestronglyMeasurable f)]
    exact MeasureTheory.Lp.eLpNorm_lt_top f)
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε _ _ ↦ ?_) ?_
  · set c : ℝ≥0∞ := r + ε; set S : Set X := {x : X | c < ‖f x‖ₑ}
    set f₀ : X → E := S.indicator (f : X → E); set f₁ : X → E := (f : X → E) - f₀
    have hf₀_sm : StronglyMeasurable f₀ := (MeasureTheory.Lp.stronglyMeasurable f).indicator
      (measurableSet_lt measurable_const (MeasureTheory.Lp.stronglyMeasurable f).eNorm)
    have hf₀_zero : eLpZeroFun μ f₀ ≤ ENNReal.ofReal t := by
      have hc : μ S ≤ ENNReal.ofReal t :=
        (μ.decreasingRearrangement_le_iff (f := fun x ↦ ‖f x‖ₑ) (s := t) (c := c)).mp le_self_add
      rw [eLpZeroFun_def]
      refine (measure_mono fun x hx ↦ by_contra fun hxS ↦ ?_).trans hc
      exact Set.mem_ofPred_eq.mp hx (indicator_of_notMem hxS (f : X → E))
    set g₀ := L0AEEqFun.ofAEStronglyMeasurable hf₀_sm.aestronglyMeasurable
      (hf₀_zero.trans_lt ENNReal.ofReal_lt_top)
    have hg₀_norm : ‖g₀‖ ≤ t := by
      rw [← ENNReal.ofReal_le_ofReal_iff ht,
        L0AEEqFun.ofReal_norm_ofAEStronglyMeasurable hf₀_sm.aestronglyMeasurable]; exact hf₀_zero
    have hf₁_aes : AEStronglyMeasurable f₁ μ :=
      ((MeasureTheory.Lp.stronglyMeasurable f).sub hf₀_sm).aestronglyMeasurable
    have hf₁_inf : eLpNorm (AEEqFun.mk f₁ hf₁_aes) ∞ μ ≤ c := by
      rw [eLpNorm_aeeqFun hf₁_aes, eLpNorm_exponent_top hf₁_aes, eLpNormEssSup_eq_essSup_eNorm]
      refine essSup_le_of_ae_le c (ae_of_all μ fun x ↦ ?_); dsimp only
      by_cases hxS : x ∈ S
      · rw [show f₁ x = 0 by simp [f₁, f₀, indicator_of_mem hxS], eNorm_zero]; exact zero_le
      · rw [show f₁ x = f x by simp [f₁, f₀, indicator_of_notMem hxS]]; exact not_lt.mp hxS
    set g₁ : MeasureTheory.Lp E ∞ μ := ⟨AEEqFun.mk f₁ hf₁_aes,
      hf₁_inf.trans_lt (ENNReal.add_lt_top.mpr ⟨hr_lt_top, ENNReal.coe_lt_top⟩)⟩
    have hdecomp : C.fstToSum g₀ + C.sndToSum g₁ = C.sndToSum f := Subtype.ext (by
      rw [AddSubgroup.coe_add, C.coe_fstToSum, C.coe_sndToSum, C.coe_sndToSum]
      change g₀.toAEEqFun + (g₁ : X →ₘ[μ] E) = (f : X →ₘ[μ] E)
      rw [L0AEEqFun.toAEEqFun_ofAEStronglyMeasurable, MeasureTheory.Lp.coe_mk, AEEqFun.mk_add_mk,
        ← AEEqFun.mk_coeFn (f : X →ₘ[μ] E), AEEqFun.mk_eq_mk]
      exact ae_of_all μ fun x ↦ add_sub_cancel (f₀ x) (f x))
    refine (C.eFunctional_le_of_decomp hdecomp hg₀_norm).trans ?_
    rw [MeasureTheory.Lp.norm_def, ENNReal.ofReal_toReal (MeasureTheory.Lp.eLpNorm_ne_top g₁)]
    exact hf₁_inf
  · rw [C.eFunctional_def]
    refine le_iInf fun g₀ ↦ le_iInf fun g₁ ↦ le_iInf fun hdecomp ↦ le_iInf fun hg₀ ↦
      μ.decreasingRearrangement_le_iff.mpr ?_
    have hsum : g₀.toAEEqFun + (g₁ : X →ₘ[μ] E) = (f : X →ₘ[μ] E) := by
      have hv := congrArg Subtype.val hdecomp
      rwa [AddSubgroup.coe_add, C.coe_fstToSum, C.coe_sndToSum, C.coe_sndToSum] at hv
    exact (measure_setOf_enorm_gt_le_of_aeeq_decomp g₀ g₁ (f : X →ₘ[μ] E) hsum).trans
      (ENNReal.ofReal_le_ofReal hg₀)

/-- **Lorentz-space isometry on `lpZeroInfCouple X E μ`**: for all `0 < s`, `0 ≤ τ ≤ ∞`, and
`f : MeasureTheory.Lp E ∞ μ`, `approxScaleENorm s τ (sndToSum f) = eLorentzNorm f (s⁻¹) τ μ`. -/
theorem lpZeroInfCouple_approxScaleENorm_eq_eLorentzNorm {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] (μ : Measure X) {s : ℝ} (hs : 0 < s) (τ : ℝ≥0∞)
    (f : MeasureTheory.Lp E ∞ μ) :
    (lpZeroInfCouple X E μ).approxScaleENorm s τ ((lpZeroInfCouple X E μ).sndToSum f) =
      eLorentzNorm (f : X → E) (ENNReal.ofReal s⁻¹) τ μ := by
  set C := lpZeroInfCouple X E μ; set u := C.sndToSum f
  have hp0 : ENNReal.ofReal s⁻¹ ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr hs)).ne'
  have hpinv : ((ENNReal.ofReal s⁻¹)⁻¹).toReal = s := by
    rw [ENNReal.ofReal_inv_of_pos hs, inv_inv, ENNReal.toReal_ofReal hs.le]
  rcases eq_or_ne τ 0 with rfl | hτ0; · simp
  rcases eq_or_ne τ ∞ with rfl | hτtop
  · rw [C.approxScaleENorm_top, eLorentzNorm_top_right (f : X → E) hp0 μ, hpinv]
    refine iSup_congr fun t ↦ iSup_congr fun (ht : 0 < t) ↦ ?_
    rw [ENNReal.ofReal_rpow_of_pos ht, lpZeroInfCouple_eFunctional_sndToSum μ f ht.le]
  · have hmeas : Measurable fun t : ℝ ↦ (ENNReal.ofReal (t ^ s) * C.eFunctional t u) ^ τ.toReal :=
      ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const s)).mul
        (C.measurable_eFunctional u)).pow_const τ.toReal
    rw [C.approxScaleENorm_of_ne_zero_ne_top s hτ0 hτtop,
      eLorentzNorm_eq_lintegral_rpow (f : X → E) hp0 hτ0 hτtop μ, hpinv, ENNReal.toReal_inv,
      one_div, MeasureTheory.lintegral_multHaar_eq _ hmeas]
    congr 1; exact setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ by
      rw [ENNReal.ofReal_rpow_of_pos ht, lpZeroInfCouple_eFunctional_sndToSum μ f ht.le]

/-- **Lebesgue diagonal specialization** (`τ = s⁻¹`) on `lpZeroInfCouple X E μ`. -/
theorem lpZeroInfCouple_approxScaleENorm_diag_eq_eLpNorm {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] (μ : Measure X) {s : ℝ} (hs : 0 < s) (f : MeasureTheory.Lp E ∞ μ) :
    (lpZeroInfCouple X E μ).approxScaleENorm s (ENNReal.ofReal s⁻¹)
        ((lpZeroInfCouple X E μ).sndToSum f) = eLpNorm (f : X → E) (ENNReal.ofReal s⁻¹) μ := by
  rw [lpZeroInfCouple_approxScaleENorm_eq_eLorentzNorm μ hs (ENNReal.ofReal s⁻¹) f]
  exact eLorentzNorm_same_eq_eLpNorm (MeasureTheory.Lp.aestronglyMeasurable f) _

/-! #### 2.2 Specializations to `LInfTorus`-valued functions (`oll2024.tex` lines 802–812) -/

/-- The compatible couple `(L^0_μ(L^∞(𝕋)), L^∞_μ(L^∞(𝕋)))` inside `X →ₘ[μ] LInfTorus`. -/
abbrev torusLInfCouple (X : Type*) [MeasurableSpace X] (μ : Measure X) :=
  lpZeroInfCouple X LInfTorus μ
theorem isSeparated_torusLInfCouple (X : Type*) [MeasurableSpace X] (μ : Measure X) :
    (torusLInfCouple X μ).IsSeparated := isSeparated_lpZeroInfCouple X LInfTorus μ

/-- Construct an intersection element of `(torusLInfCouple X μ).InterType` from
`f : Lp LInfTorus ∞ μ` with finite support measure `eLpZeroFun μ (f : X → LInfTorus) < ∞`. -/
def torusLInfInter {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : MeasureTheory.Lp LInfTorus ∞ μ) (hf0 : eLpZeroFun μ (f : X → LInfTorus) < ∞) :
    (torusLInfCouple X μ).InterType :=
  ⟨(L0AEEqFun.ofAEStronglyMeasurable (MeasureTheory.Lp.aestronglyMeasurable f) hf0, f),
    (torusLInfCouple X μ).mem_interSubgroup_iff.mpr (AEEqFun.mk_coeFn (f : X →ₘ[μ] LInfTorus))⟩

@[simp] theorem coe_torusLInfInter {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : MeasureTheory.Lp LInfTorus ∞ μ) (hf0 : eLpZeroFun μ (f : X → LInfTorus) < ∞) :
    ((torusLInfInter μ f hf0 : (torusLInfCouple X μ).InterType) :
        L0AEEqFun X LInfTorus μ × MeasureTheory.Lp LInfTorus ∞ μ) =
      (L0AEEqFun.ofAEStronglyMeasurable (MeasureTheory.Lp.aestronglyMeasurable f) hf0, f) := by
  rfl
theorem torusLInfInter_fst {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : MeasureTheory.Lp LInfTorus ∞ μ) (hf0 : eLpZeroFun μ (f : X → LInfTorus) < ∞) :
    (torusLInfCouple X μ).interFst (torusLInfInter μ f hf0) =
      L0AEEqFun.ofAEStronglyMeasurable (MeasureTheory.Lp.aestronglyMeasurable f) hf0 := by
  rw [Interpolation.GroupCouple.interFst_apply]; rfl
theorem torusLInfInter_snd {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : MeasureTheory.Lp LInfTorus ∞ μ) (hf0 : eLpZeroFun μ (f : X → LInfTorus) < ∞) :
    (torusLInfCouple X μ).interSnd (torusLInfInter μ f hf0) = f := by
  rw [Interpolation.GroupCouple.interSnd_apply]; rfl

/-- Exact identity `E(n, f; L^0_μ(L^∞(𝕋)), L^∞_μ(L^∞(𝕋))) = f*(n)` for `n : ℕ`. -/
theorem torusLInfCouple_eFunctional_nat {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : MeasureTheory.Lp LInfTorus ∞ μ) (n : ℕ) :
    (torusLInfCouple X μ).eFunctional (n : ℝ) ((torusLInfCouple X μ).sndToSum f) =
      μ.decreasingRearrangement (‖(f : X → LInfTorus) ·‖ₑ) (n : ℝ) :=
  lpZeroInfCouple_eFunctional_sndToSum μ f (Nat.cast_nonneg n)

private lemma torusLInf_bernstein_eLorentzNorm {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {j : ℕ} (hj : 1 ≤ j) {q : ℝ≥0∞} (hq0 : q ≠ 0) (x : (torusLInfCouple X μ).InterType) :
    let C := torusLInfCouple X μ; let τ := tauOfThetaQ ((j : ℝ) + 1)⁻¹ q
    eLorentzNorm (C.interSnd x : X → LInfTorus) (ENNReal.ofReal (j : ℝ)⁻¹) τ μ ≤
      ENNReal.ofReal (sharpBernsteinConst (j : ℝ) τ) *
        ENNReal.ofReal (‖C.interFst x‖ ^ j * ‖C.interSnd x‖) := by
  intro C τ; have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hτ0 := tauOfThetaQ_ne_zero (inv_nat_add_one_pos j) hq0
  rw [← lpZeroInfCouple_approxScaleENorm_eq_eLorentzNorm μ hj0 τ (C.interSnd x),
    ← C.interToSum_eq_sndToSum x, ← Real.rpow_natCast ‖C.interFst x‖ j]
  simpa only [← sharpBernsteinConst_apply] using C.approxScaleENorm_interToSum_le hj0 hτ0 x

/-- Unconditional sharp and `2^{(j+1)/2}`-rescaled Lorentz Jackson inequality for any
`f : X → LInfTorus`, `j : ℕ` (`1 ≤ j`), `q ≠ 0`, `τ = tauOfThetaQ ((j + 1)⁻¹) q`, `n ≥ 1`. -/
theorem torusLInf_jackson {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → LInfTorus) {j : ℕ} (hj : 1 ≤ j) {q : ℝ≥0∞} (hq0 : q ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    let θ := ((j : ℝ) + 1)⁻¹; let τ := tauOfThetaQ θ q
    ENNReal.ofReal ((n : ℝ) ^ j) * μ.decreasingRearrangement (‖f ·‖ₑ) (n : ℝ) ≤
      ENNReal.ofReal (sharpJacksonConst (j : ℝ) τ) *
        eLorentzNorm f (ENNReal.ofReal (j : ℝ)⁻¹) τ μ ∧
    μ.decreasingRearrangement (‖f ·‖ₑ) (n : ℝ) ≤
      ENNReal.ofReal ((n : ℝ) ^ (-(j : ℝ)) * sharpBigCConst θ q) *
        eLorentzNorm f (ENNReal.ofReal (j : ℝ)⁻¹) τ μ := by
  intro θ τ; have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hτ0 := tauOfThetaQ_ne_zero (inv_nat_add_one_pos j) hq0
  have hJ := decreasingRearrangement_le_eLorentzNorm (μ := μ) f hj0 hτ0 hn0
  rw [Real.rpow_natCast] at hJ; refine ⟨hJ, ?_⟩
  have hC : sharpJacksonConst (j : ℝ) τ ≤ sharpBigCConst θ q := by
    rw [sharpBigCConst_apply, sOfTheta_inv_nat_add_one hj]
    exact le_mul_of_one_le_left (sharpJacksonConst_pos hj0 hτ0).le
      (Real.one_le_rpow one_le_two (by positivity))
  have hJ2 : ENNReal.ofReal ((n : ℝ) ^ j) * μ.decreasingRearrangement (‖f ·‖ₑ) (n : ℝ) ≤
      ENNReal.ofReal (sharpBigCConst θ q) * eLorentzNorm f (ENNReal.ofReal (j : ℝ)⁻¹) τ μ :=
    hJ.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hC) zero_le)
  have hpow : ENNReal.ofReal ((n : ℝ) ^ (-(j : ℝ))) *
      (ENNReal.ofReal ((n : ℝ) ^ j) * μ.decreasingRearrangement (‖f ·‖ₑ) (n : ℝ)) =
      μ.decreasingRearrangement (‖f ·‖ₑ) (n : ℝ) := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_natCast (n : ℝ) j,
      ← Real.rpow_add hn0, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  rw [← hpow, ENNReal.ofReal_mul (by positivity), mul_assoc]
  exact mul_le_mul_of_nonneg_left hJ2 zero_le

/-- **Sharp and `2^{-(j+1)/2}`-rescaled bilateral Bernstein–Jackson inequalities on
`(L^0_μ(L^∞(𝕋)), L^∞_μ(L^∞(𝕋)))`** (`oll2024.tex` lines 807–810) for `j ≥ 1`, `n ≥ 1`. -/
theorem torusLInf_bilateral_rescaled {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {j : ℕ} (hj : 1 ≤ j) {q : ℝ≥0∞} (hq0 : q ≠ 0)
    (x : (torusLInfCouple X μ).InterType) {n : ℕ} (hn : 1 ≤ n) :
    let C := torusLInfCouple X μ; let θ := ((j : ℝ) + 1)⁻¹; let τ := tauOfThetaQ θ q
    let f : X → LInfTorus := (C.interSnd x : X → LInfTorus)
    ENNReal.ofReal ((n : ℝ) ^ j) * μ.decreasingRearrangement (‖f ·‖ₑ) (n : ℝ) ≤
      ENNReal.ofReal (sharpJacksonConst (j : ℝ) τ) *
        eLorentzNorm f (ENNReal.ofReal (j : ℝ)⁻¹) τ μ ∧
    ENNReal.ofReal (sharpJacksonConst (j : ℝ) τ) *
        eLorentzNorm f (ENNReal.ofReal (j : ℝ)⁻¹) τ μ ≤
      ENNReal.ofReal (‖C.interFst x‖ ^ j * ‖C.interSnd x‖) ∧
    ENNReal.ofReal (2 ^ (-(((j : ℝ) + 1) / 2)) * (n : ℝ) ^ j) *
        μ.decreasingRearrangement (‖f ·‖ₑ) (n : ℝ) ≤
      ENNReal.ofReal (sharpJacksonConst (j : ℝ) τ) *
        eLorentzNorm f (ENNReal.ofReal (j : ℝ)⁻¹) τ μ ∧
    ENNReal.ofReal (sharpBigCConst θ q) * eLorentzNorm f (ENNReal.ofReal (j : ℝ)⁻¹) τ μ ≤
      ENNReal.ofReal (2 ^ (((j : ℝ) + 1) / 2) * ‖C.interFst x‖ ^ j * ‖C.interSnd x‖) ∧
    ENNReal.ofReal (2 ^ (-(((j : ℝ) + 1) / 2)) * (n : ℝ) ^ (-(j : ℝ))) *
        μ.decreasingRearrangement (‖f ·‖ₑ) (n : ℝ) ≤
      ENNReal.ofReal (sharpJacksonConst (j : ℝ) τ) *
        eLorentzNorm f (ENNReal.ofReal (j : ℝ)⁻¹) τ μ := by
  intro C θ τ f; have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hτ0 := tauOfThetaQ_ne_zero (inv_nat_add_one_pos j) hq0
  have hJ := (torusLInf_jackson μ f hj hq0 hn).1
  have hJB : ENNReal.ofReal (sharpJacksonConst (j : ℝ) τ) *
      eLorentzNorm f (ENNReal.ofReal (j : ℝ)⁻¹) τ μ ≤
      ENNReal.ofReal (‖C.interFst x‖ ^ j * ‖C.interSnd x‖) := by
    refine (mul_le_mul_of_nonneg_left (torusLInf_bernstein_eLorentzNorm μ hj hq0 x)
      zero_le).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (sharpJacksonConst_pos hj0 hτ0).le,
      sharpJacksonConst_mul_sharpBernsteinConst hj0 hτ0, ENNReal.ofReal_one, one_mul]
  have hrescaled_J : ENNReal.ofReal (2 ^ (-(((j : ℝ) + 1) / 2)) * (n : ℝ) ^ j) *
      μ.decreasingRearrangement (‖f ·‖ₑ) (n : ℝ) ≤
      ENNReal.ofReal (sharpJacksonConst (j : ℝ) τ) *
        eLorentzNorm f (ENNReal.ofReal (j : ℝ)⁻¹) τ μ :=
    (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left
      (pow_nonneg hn0.le j) (Real.rpow_le_one_of_one_le_of_nonpos one_le_two
        (neg_nonpos.mpr (by positivity))))) zero_le).trans hJ
  have hrescaled_B : ENNReal.ofReal (sharpBigCConst θ q) *
      eLorentzNorm f (ENNReal.ofReal (j : ℝ)⁻¹) τ μ ≤
      ENNReal.ofReal (2 ^ (((j : ℝ) + 1) / 2) * ‖C.interFst x‖ ^ j * ‖C.interSnd x‖) := by
    have h12 : 1 / (2 * θ) = ((j : ℝ) + 1) / 2 := by
      dsimp [θ]; field_simp [(by positivity : (j : ℝ) + 1 ≠ 0)]
    rw [sharpBigCConst_apply, sOfTheta_inv_nat_add_one hj, h12,
      ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _), mul_assoc]
    exact (mul_le_mul_of_nonneg_left hJB zero_le).trans_eq
      (by rw [← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _), mul_assoc])
  have hweak_n : ENNReal.ofReal (2 ^ (-(((j : ℝ) + 1) / 2)) * (n : ℝ) ^ (-(j : ℝ))) *
      μ.decreasingRearrangement (‖f ·‖ₑ) (n : ℝ) ≤
      ENNReal.ofReal (sharpJacksonConst (j : ℝ) τ) *
        eLorentzNorm f (ENNReal.ofReal (j : ℝ)⁻¹) τ μ := by
    refine (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_
      (Real.rpow_nonneg zero_le_two _))) zero_le).trans hrescaled_J
    rw [← Real.rpow_natCast (n : ℝ) j]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
  exact ⟨hJ, hJB, hrescaled_J, hrescaled_B, hweak_n⟩

/-- Printed-constant `printedCConst (j : ℝ) τ` regimes on `(L^0_μ(L^∞(𝕋)), L^∞_μ(L^∞(𝕋)))`:
the Jackson inequality holds for `q ≤ 1 ∨ q = ∞` and the Bernstein inequality for `1 ≤ q`. -/
theorem torusLInf_printed_regimes {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {j : ℕ} (hj : 1 ≤ j) {q : ℝ≥0∞} (hq0 : q ≠ 0) :
    let θ := ((j : ℝ) + 1)⁻¹; let τ := tauOfThetaQ θ q
    ((q ≤ 1 ∨ q = ∞) → ∀ (f : X → LInfTorus) {n : ℕ}, 1 ≤ n →
      ENNReal.ofReal ((n : ℝ) ^ j) * μ.decreasingRearrangement (‖f ·‖ₑ) (n : ℝ) ≤
        ENNReal.ofReal (printedCConst (j : ℝ) τ) *
          eLorentzNorm f (ENNReal.ofReal (j : ℝ)⁻¹) τ μ) ∧
    (1 ≤ q → ∀ x : (torusLInfCouple X μ).InterType,
      ENNReal.ofReal (printedCConst (j : ℝ) τ) *
          eLorentzNorm ((torusLInfCouple X μ).interSnd x : X → LInfTorus)
            (ENNReal.ofReal (j : ℝ)⁻¹) τ μ ≤
        ENNReal.ofReal (‖(torusLInfCouple X μ).interFst x‖ ^ j *
          ‖(torusLInfCouple X μ).interSnd x‖)) := by
  intro θ τ; have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hτ0 := tauOfThetaQ_ne_zero (inv_nat_add_one_pos j) hq0
  refine ⟨fun hq1 f n hn ↦ (torusLInf_jackson μ f hj hq0 hn).1.trans (by
    have := sharpJacksonConst_le_printedCConst_inv_nat hj hq0 hq1; gcongr), fun hq1 x ↦ ?_⟩
  refine (mul_le_mul_of_nonneg_left (torusLInf_bernstein_eLorentzNorm μ hj hq0 x) zero_le).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (printedCConst_pos hj0 hτ0).le]
  refine (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
    (printedCConst_mul_sharpBernsteinConst_le_one_inv_nat hj hq1)) zero_le).trans_eq ?_
  rw [ENNReal.ofReal_one, one_mul]

end Part2bLInfTorus

end Papers.arxiv_2405_09775
