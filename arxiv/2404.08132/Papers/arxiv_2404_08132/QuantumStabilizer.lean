/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Behrooz Mosallaei, Farzaneh Ghanbari,
   Sepideh Farivar, Vahid Nourozi, "Goppa Codes: Key to High Efficiency and Reliability in
   Communications", arXiv:2404.08132 (v1), https://arxiv.org/abs/2404.08132. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2404_08132/README.md.
-/

public import PaperLib.InformationTheory.Coding.HermitianDual
public import PaperLib.InformationTheory.Quantum.StabilizerSubspace

import PaperLib.InformationTheory.Quantum.QuadraticExtension
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Ashikhmin–Knill Quantum Stabilizer Construction from Hermitian Self-Orthogonal Codes

Formalization of the Ashikhmin–Knill stabilizer construction (`arXiv:2404.08132v1`): any $q$-ary
Hermitian self-orthogonal $[n, k]$ linear code $D \le E^J$ ($|E| = q^2$) with Hermitian dual
distance $d^\perp$ yields a $[[n, n - 2k, d^\perp]]_q$ quantum stabilizer code.

## Main declarations
* `Papers.arxiv_2404_08132.ashikhminKnill_odd`: Odd-characteristic stabilizer construction.
* `Papers.arxiv_2404_08132.ashikhminKnill_lemma4_1`: Full theorem for `Nat.card E = q ^ 2`.
* `Papers.arxiv_2404_08132.ashikhminKnill_q2_witness`: Concrete `q = 2` non-vacuity witness.

## Source correspondence
* `access.tex`: Section 4, Lemma 4.1 (`\label{4.1}`, lines 330–332).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2404_08132
noncomputable section

open TauCeti PaperLib
open scoped InnerProductSpace Matrix

/-! ### 1. Shared Projector, Trace, and Support Helpers -/

private lemma detects_smul {V : Type*} [Fintype V] [DecidableEq V]
    {Q : Submodule ℂ (EuclideanSpace ℂ V)} {M : Matrix V V ℂ} (c : ℂ)
    (hM : QuantumInformation.Detects Q M) : QuantumInformation.Detects Q (c • M) := by
  rw [QuantumInformation.detects_def] at hM ⊢; rcases hM with ⟨lam, hlam⟩
  exact ⟨c * lam, fun c₁ hc₁ c₂ hc₂ ↦ by simp [inner_smul_right, hlam c₁ hc₁ c₂ hc₂, mul_assoc]⟩

private lemma natCard_range_of_injective {A B : Type*} [Group A] [Group B]
    (f : A →* B) (hf : Function.Injective f) : Nat.card f.range = Nat.card A :=
  (Nat.card_congr (Equiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h ↦ hf (Subtype.ext_iff.mp h), fun ⟨_, x, rfl⟩ ↦ ⟨x, rfl⟩⟩)).symm

private lemma range_isMulCommutative {A B : Type*} [CommGroup A] [Group B] (f : A →* B) :
    IsMulCommutative f.range :=
  ⟨⟨fun a b ↦ Subtype.ext <| by
    obtain ⟨x, hx⟩ := a.2; obtain ⟨y, hy⟩ := b.2
    simp only [Subgroup.coe_mul, ← hx, ← hy, ← map_mul]; rw [mul_comm x y]⟩⟩

private lemma map_isMulCommutative {A B : Type*} [Group A] [Group B] {S : Subgroup A}
    (hS : IsMulCommutative S) (f : A →* B) : IsMulCommutative (S.map f) :=
  ⟨⟨fun a b ↦ Subtype.ext <| by
    obtain ⟨x, hx, hax⟩ := a.2; obtain ⟨y, hy, hby⟩ := b.2
    simp only [Subgroup.coe_mul, ← hax, ← hby, ← map_mul]
    exact congrArg (fun z : S ↦ f z.1) (hS.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩)⟩⟩

private lemma symplecticPosetWeight_discreteOrder_eq {F J : Type*} [Zero F] (a b : J → F) :
    QuantumInformation.symplecticPosetWeight (PosetCode.discreteOrder J) (a, b) =
      (Function.support a ∪ Function.support b).ncard := by
  let _ : Preorder J := (PosetCode.discreteOrder J).toPreorder
  rw [QuantumInformation.symplecticPosetWeight_def, ← Nat.card_coe_set_eq]
  exact congrArg (fun s : Set J ↦ Nat.card s) (by ext j; simp [mem_lowerClosure])

private lemma toEuclideanLin_mul {V : Type*} [Fintype V] [DecidableEq V] (A B : Matrix V V ℂ) :
    (A * B).toEuclideanLin = A.toEuclideanLin.comp B.toEuclideanLin := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]; exact Matrix.toLin_mul _ _ _ A B

private lemma pauliSubgroup_ne_bot_and_finrank {p : ℕ} [Fact p.Prime] {F I J : Type*}
    [Field F] [Fintype F] [Algebra (ZMod p) F] [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    (S : Subgroup (Matrix.quditPauliGroup α β J))
    (htr0 : ∀ g ∈ S, g ≠ 1 → (g.1.1 : Matrix _ _ ℂ).trace = 0) {k : ℕ}
    (hk : 2 * k ≤ Fintype.card J) (hcardS : Nat.card S = Fintype.card F ^ (2 * k)) :
    let Q : Submodule ℂ (EuclideanSpace ℂ (J → I → ZMod p)) :=
      ⨅ g ∈ S, LinearMap.ker ((g.1.1 : Matrix _ _ ℂ).toEuclideanLin - LinearMap.id)
    Q ≠ ⊥ ∧ Module.finrank ℂ Q = Fintype.card F ^ (Fintype.card J - 2 * k) := by
  classical
  intro Q
  let _ : Finite (Matrix.quditPauliGroup α β J) := Nat.finite_of_card_ne_zero <| by
    rw [Matrix.natCard_quditPauliGroup hαβ J]; exact mul_ne_zero (mul_ne_zero (by decide)
      (Fact.out : p.Prime).ne_zero) (pow_ne_zero _ Fintype.card_ne_zero)
  let _ := Fintype.ofFinite S
  have hcard_ne : (Fintype.card S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  let P : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ :=
    (Fintype.card S : ℂ)⁻¹ • ∑ g : S, (g.1.1.1 : Matrix _ _ ℂ)
  have hmemQ : ∀ ψ, ψ ∈ Q ↔ ∀ g ∈ S, (g.1.1 : Matrix _ _ ℂ).toEuclideanLin ψ = ψ :=
    fun _ ↦ by simp [Q, sub_eq_zero]
  have hmul_P : ∀ h ∈ S, (h.1.1 : Matrix _ _ ℂ) * P = P := fun h hh ↦ by
    change (h.1.1 : Matrix _ _ ℂ) * ((Fintype.card S : ℂ)⁻¹ • ∑ g : S, (g.1.1.1 : _)) = _
    rw [Matrix.mul_smul, Finset.mul_sum]; congr 1
    exact Fintype.sum_equiv (Equiv.mulLeft (⟨h, hh⟩ : S)) _ _ fun _ ↦ rfl
  have hproj : LinearMap.IsProj Q P.toEuclideanLin := ⟨fun x ↦ (hmemQ _).mpr fun h hh ↦ by
      rw [← LinearMap.comp_apply, ← toEuclideanLin_mul, hmul_P h hh], fun ψ hψ ↦ by
    change P.toEuclideanLin ψ = ψ; dsimp [P]; rw [map_smul, map_sum, LinearMap.smul_apply,
      LinearMap.sum_apply, Finset.sum_congr rfl fun g _ ↦ (hmemQ ψ).mp hψ g.1 g.2,
      Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ hcard_ne, one_smul]⟩
  have htr_each : ∀ g : S, (g.1.1.1 : Matrix _ _ ℂ).trace =
      if g = 1 then ((Fintype.card F ^ Fintype.card J : ℕ) : ℂ) else 0 := fun g ↦ by
    split_ifs with hg1
    · subst hg1; change (1 : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ).trace = _
      rw [Matrix.trace_one, Matrix.card_quditIndex_eq α]
    · exact htr0 g.1 g.2 fun h ↦ hg1 (Subtype.ext h)
  have hmul : Module.finrank ℂ Q * Nat.card S = Fintype.card F ^ Fintype.card J := by
    rw [Nat.card_eq_fintype_card]; exact_mod_cast show (Module.finrank ℂ Q : ℂ) * Fintype.card S =
        ((Fintype.card F ^ Fintype.card J : ℕ) : ℂ) by
      rw [← hproj.trace, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq P
        (EuclideanSpace.basisFun _ ℂ).toBasis]; dsimp [P]
      rw [Matrix.trace_smul, Matrix.trace_sum, Finset.sum_congr rfl fun g _ ↦ htr_each g]
      simp only [Nat.cast_pow, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, smul_eq_mul]
      rw [mul_right_comm, inv_mul_cancel₀ hcard_ne, one_mul]
  have hfin : Module.finrank ℂ Q = Fintype.card F ^ (Fintype.card J - 2 * k) :=
    Nat.eq_of_mul_eq_mul_right (pow_pos Fintype.card_pos _) <| by
      rw [← hcardS, hmul, hcardS, ← pow_add, Nat.sub_add_cancel hk]
  exact ⟨fun hbot ↦ absurd (hfin ▸ pow_pos Fintype.card_pos _) (by simp [hbot]), hfin⟩

/-! ### 2. Quadratic Extension Transport of Hermitian Self-Orthogonal Codes -/

private lemma exists_prime_pow_of_natCard_eq_sq {E : Type*} [Field E] [Finite E] {q : ℕ}
    (hq : Nat.card E = q ^ 2) : ∃ (p m : ℕ), Nat.Prime p ∧ 0 < m ∧ q = p ^ m := by
  let _ := Fintype.ofFinite E; obtain ⟨k, hp, hcard⟩ := FiniteField.card E (ringChar E)
  obtain ⟨m, _, hqm⟩ := (Nat.dvd_prime_pow hp).mp
    ⟨q, by rw [← hcard, ← Nat.card_eq_fintype_card, hq, sq]⟩
  exact (Nat.eq_zero_or_pos m).elim (fun hm ↦ absurd (FiniteField.one_lt_of_natCard_eq_sq hq)
    (by simp [hm ▸ hqm])) fun hm0 ↦ ⟨ringChar E, m, hp, hm0, hqm⟩

private def mapLinearCode {E E' J : Type*} [Field E] [Field E'] (e : E ≃+* E')
    (D : LinearCode E J) : LinearCode E' J where
  carrier := {w : J → E' | (fun j ↦ e.symm (w j)) ∈ D}
  zero_mem' := by simp only [Set.mem_ofPred_eq, Pi.zero_apply, map_zero]; exact D.zero_mem
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply, map_add]; exact D.add_mem ha hb
  smul_mem' c {x} hx := by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, map_mul]
    exact D.smul_mem (e.symm c) hx

private lemma coe_galoisDual_mapLinearCode {E E' J : Type*} [Field E] [Finite E] [Field E']
    [Finite E'] [Fintype J] {q : ℕ} (hq : Nat.card E = q ^ 2) (e : E ≃+* E') {F : Type*}
    [Field F] [Fintype F] [Algebra F E'] (hFq : Fintype.card F = q) (D : LinearCode E J) :
    (RingEquiv.galoisDual (FiniteField.quadraticFrobenius F E').toRingEquiv
      (mapLinearCode e D) : Set (J → E')) =
      (fun x j ↦ e (x j)) '' ((Submodule.hermitianDual q hq D : _) : Set (J → E)) := by
  let σ := (FiniteField.quadraticFrobenius F E').toRingEquiv
  have hσ_eq : ∀ z : E, σ (e z) = e (z ^ q) := fun z ↦ by
    change (e z) ^ Fintype.card F = e (z ^ q); rw [hFq, map_pow]
  have hsum : ∀ (x : J → E) (w : J → E'),
      ∑ j : J, e (x j) * σ (w j) = e (∑ j : J, x j * (e.symm (w j)) ^ q) := fun x w ↦ by
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, ← hσ_eq, e.apply_symm_apply]
  have hdual : ∀ w : J → E', w ∈ RingEquiv.galoisDual σ (mapLinearCode e D) ↔
      (fun j ↦ e.symm (w j)) ∈ Submodule.hermitianDual q hq D := fun w ↦ by
    rw [RingEquiv.mem_galoisDual, Submodule.mem_hermitianDual]
    refine ⟨fun hw x hx ↦ ?_, fun hw v hv ↦ ?_⟩
    · have h0 := (hsum x w).symm.trans (hw (fun j ↦ e (x j)) (by simpa [mapLinearCode] using hx))
      rw [CodingTheory.hermitianInner_def]; simpa [mul_comm] using e.injective (by simpa using h0)
    · have h0 := hw (fun j ↦ e.symm (v j)) hv; rw [CodingTheory.hermitianInner_def] at h0
      have h0' := (hsum (fun j ↦ e.symm (v j)) w).trans
        (congrArg e (by simpa [mul_comm] using h0))
      rw [map_zero] at h0'; simpa [e.apply_symm_apply] using h0'
  ext w; simp only [SetLike.mem_coe, Set.mem_image]
  exact ⟨fun hw ↦ ⟨_, (hdual w).mp hw, funext fun j ↦ e.apply_symm_apply (w j)⟩,
    fun ⟨_, hx, hwx⟩ ↦ hwx ▸ (hdual _).mpr (by simpa using hx)⟩

private lemma setup_symplectic_bridge {E : Type*} [Field E] [Finite E] [DecidableEq E]
    {q : ℕ} (hq : Nat.card E = q ^ 2) {J : Type*} [Fintype J] (D : LinearCode E J)
    (hD : Submodule.IsHermitianSelfOrthogonal q hq D) (p : ℕ) [Fact p.Prime] (F : Type)
    [Field F] [Fintype F] [Algebra (ZMod p) F] (hFcard : Fintype.card F = q) :
    ∃ C : AddSubgroup ((J → F) × (J → F)), 2 * Module.finrank E D ≤ Fintype.card J ∧
      C ≤ C.symplecticDual p ∧ Nat.card C = q ^ (2 * Module.finrank E D) ∧
      ∀ u ∈ C.symplecticDual p, u ≠ 0 → Set.hammingMinDist
        ((Submodule.hermitianDual q hq D : _) : Set (J → E)) ≤
          (Function.support u.1 ∪ Function.support u.2).ncard := by
  classical
  let _ := Fintype.ofFinite E
  obtain ⟨E', _, _, _, hEF, γ, hγ⟩ := FiniteField.exists_quadraticExtension F
  have hE'card : Fintype.card E' = Fintype.card E := by
    rw [Module.card_eq_pow_finrank (K := F) (V := E'), hEF, hFcard, ← Nat.card_eq_fintype_card, hq]
  let e : E ≃+* E' := FiniteField.ringEquivOfCardEq hE'card.symm
  let D' := mapLinearCode e D; have hcoeDual := coe_galoisDual_mapLinearCode hq e hFcard D
  have hD'SO : D' ≤ RingEquiv.galoisDual (FiniteField.quadraticFrobenius F E').toRingEquiv D' := by
    intro w hw; change w ∈ (RingEquiv.galoisDual _ D' : Set (J → E')); rw [hcoeDual]
    exact ⟨fun j ↦ e.symm (w j), hD.le_hermitianDual hw, funext fun j ↦ e.apply_symm_apply (w j)⟩
  let φ := QuantumInformation.symplecticToQuadraticEquiv F E' hEF hγ J
  let C := D'.toAddSubgroup.comap φ.toAddEquiv.toAddMonoidHom
  have hCcard : Nat.card C = q ^ (2 * Module.finrank E D) := by
    have hE_eq : C ≃ D := Equiv.subtypeEquiv (φ.toEquiv.trans
      (Equiv.piCongrRight fun _ ↦ e.symm.toEquiv)) fun _ ↦ Iff.rfl
    rw [Nat.card_congr hE_eq, Module.natCard_eq_pow_finrank (K := E) (V := D), hq, ← pow_mul]
  have hminDist : Set.hammingMinDist ((RingEquiv.galoisDual (FiniteField.quadraticFrobenius F
      E').toRingEquiv D' : _) : Set (J → E')) =
      Set.hammingMinDist ((Submodule.hermitianDual q hq D : _) : Set (J → E)) :=
    hcoeDual ▸ Set.hammingMinDist_image (fun x j ↦ e (x j)) fun _ _ _ _ _ ↦ by
      simp [hammingDist, e.injective.eq_iff]
  refine ⟨C, hD.two_mul_finrank_le_card,
    (FiniteField.galoisDual_le_iff_symplecticCode_le_symplecticDual p F E' hEF hγ D').mp hD'SO,
    hCcard, fun u hu_dual hu_ne ↦ ?_⟩
  have hφ_dual : φ u ∈ RingEquiv.galoisDual
      (FiniteField.quadraticFrobenius F E').toRingEquiv D' := by
    change u ∈ AddSubgroup.comap φ.toAddEquiv.toAddMonoidHom (RingEquiv.galoisDual
      (FiniteField.quadraticFrobenius F E').toRingEquiv D').toAddSubgroup
    rwa [FiniteField.toAddSubgroup_galoisDual_eq_traceAlternatingDual p F E' hEF hγ D',
      ← AddSubgroup.symplecticDual_comap_eq_comap_traceAlternatingDual p F E' hEF hγ
        D'.toAddSubgroup]
  have hle := Set.hammingMinDist_le_hammingNorm (RingEquiv.galoisDual _ D').zero_mem hφ_dual
    fun h0 ↦ hu_ne (φ.injective (by simpa using h0))
  rwa [hminDist, ← PosetCode.posetWeight_discreteOrder,
    QuantumInformation.posetWeight_symplecticToQuadraticEquiv F E' hEF hγ
      (PosetCode.discreteOrder J) u, symplecticPosetWeight_discreteOrder_eq] at hle

/-! ### 3. Odd-Characteristic Construction via `stabilizerSubmodule` -/

private lemma stabilizerSubmodule_eq_iInf {p : ℕ} [Fact p.Prime] {F I J : Type*}
    [Field F] [Finite F] [Algebra (ZMod p) F] [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] {α β : Module.Basis I (ZMod p) F}
    (S_err : Subgroup (Matrix.quditErrorGroup α β J)) :
    QuantumInformation.stabilizerSubmodule α β S_err =
      ⨅ g ∈ S_err.map (Subgroup.inclusion (Matrix.quditErrorGroup_le_quditPauliGroup (J := J)
          α β)), LinearMap.ker ((g.1.1 : Matrix _ _ ℂ).toEuclideanLin - LinearMap.id) := by
  rw [QuantumInformation.stabilizerSubmodule_def]
  exact le_antisymm (le_iInf₂ fun _ ⟨g₀, hg₀, hg⟩ ↦ hg ▸ iInf₂_le g₀ hg₀)
    (le_iInf₂ fun g₀ hg₀ ↦ iInf₂_le (Subgroup.inclusion _ g₀) ⟨g₀, hg₀, rfl⟩)

private noncomputable def oddStabilizerHom {p : ℕ} [Fact p.Prime] (hp_odd : Odd p)
    {F I J : Type*} [Field F] [Finite F] [Algebra (ZMod p) F] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {α β : Module.Basis I (ZMod p) F}
    (hαβ : FiniteField.IsTraceDualBasis p α β) {C : AddSubgroup ((J → F) × (J → F))}
    (hCSO : C ≤ C.symplecticDual p) : Multiplicative C →* Matrix.quditErrorGroup α β J where
  toFun u := let ab := (Multiplicative.toAdd u).1
    ⟨⟨WeylHeisenberg.rootOfUnity ((2 : ZMod p)⁻¹ * Matrix.quditSymplecticTrace p ab.1 ab.2) •
        Matrix.quditPauli α β ab.1 ab.2, by
      simpa [smul_mul_assoc] using Submonoid.mul_mem _
        (Matrix.rootOfUnity_smul_one_mem_unitaryGroup (n := J → I → ZMod p)
          ((2 : ZMod p)⁻¹ * Matrix.quditSymplecticTrace p ab.1 ab.2))
        (Matrix.quditPauli_mem_unitaryGroup α β ab.1 ab.2)⟩,
      (Matrix.mem_quditErrorGroup_iff hαβ).mpr ⟨_, ab.1, ab.2, rfl⟩⟩
  map_one' := Subtype.ext <| Subtype.ext <| by
    change WeylHeisenberg.rootOfUnity ((2 : ZMod p)⁻¹ * Matrix.quditSymplecticTrace p 0 0) •
      Matrix.quditPauli α β (0 : J → F) 0 = 1; simp
  map_mul' u₁ u₂ := Subtype.ext <| Subtype.ext <| by
    let ab₁ := (Multiplicative.toAdd u₁).1; let ab₂ := (Multiplicative.toAdd u₂).1
    have hcomm : Matrix.quditSymplecticTrace p ab₂.1 ab₁.2 =
        Matrix.quditSymplecticTrace p ab₁.1 ab₂.2 := by
      have hsymp := (AddSubgroup.mem_symplecticDual_iff p C ab₂).mp
        (hCSO (Multiplicative.toAdd u₂).2) ab₁ (Multiplicative.toAdd u₁).2
      rw [Matrix.traceSymplecticForm_def, Matrix.quditSymplecticTrace_comm p ab₁.2 ab₂.1,
        Matrix.quditSymplecticTrace_comm p ab₂.2 ab₁.1] at hsymp; exact sub_eq_zero.mp hsymp
    have h2ne : (2 : ZMod p) ≠ 0 := fun h0 ↦ by
      have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h0)
      have := (Fact.out : p.Prime).two_le
      exact absurd ((show p = 2 by omega) ▸ hp_odd) (Nat.not_odd_iff_even.mpr even_two)
    have hphase : (2 : ZMod p)⁻¹ * Matrix.quditSymplecticTrace p (ab₁.1 + ab₂.1) (ab₁.2 + ab₂.2) =
        (2 : ZMod p)⁻¹ * Matrix.quditSymplecticTrace p ab₁.1 ab₁.2 +
        (2 : ZMod p)⁻¹ * Matrix.quditSymplecticTrace p ab₂.1 ab₂.2 +
        Matrix.quditSymplecticTrace p ab₂.1 ab₁.2 := by
      rw [Matrix.quditSymplecticTrace_add_left, Matrix.quditSymplecticTrace_add_right,
        Matrix.quditSymplecticTrace_add_right, hcomm]
      linear_combination (Matrix.quditSymplecticTrace p ab₁.1 ab₂.2) * (inv_mul_cancel₀ h2ne)
    change WeylHeisenberg.rootOfUnity ((2 : ZMod p)⁻¹ * Matrix.quditSymplecticTrace p
        (ab₁.1 + ab₂.1) (ab₁.2 + ab₂.2)) • Matrix.quditPauli α β (ab₁.1 + ab₂.1)
        (ab₁.2 + ab₂.2) = (WeylHeisenberg.rootOfUnity ((2 : ZMod p)⁻¹ *
        Matrix.quditSymplecticTrace p ab₁.1 ab₁.2) • Matrix.quditPauli α β ab₁.1 ab₁.2) *
      (WeylHeisenberg.rootOfUnity ((2 : ZMod p)⁻¹ * Matrix.quditSymplecticTrace p ab₂.1 ab₂.2) •
        Matrix.quditPauli α β ab₂.1 ab₂.2)
    rw [smul_mul_smul_comm, Matrix.quditPauli_mul hαβ, smul_smul,
      ← WeylHeisenberg.rootOfUnity_add, ← WeylHeisenberg.rootOfUnity_add, hphase]

/-- **Ashikhmin–Knill Construction (Odd Characteristic)**: from any Hermitian self-orthogonal
`[n, k]` linear code `D` over a finite field `E` of order `q ^ 2` with `Odd q`, there exists an
abelian stabilizer subgroup `S_err ≤ Matrix.quditErrorGroup α β J` whose stabilizer subspace
`QuantumInformation.stabilizerSubmodule α β S_err` has dimension `q ^ (n - 2 * k)` and detects all
qudit Pauli errors of weight strictly below the Hermitian dual distance of `D`. -/
theorem ashikhminKnill_odd {E : Type*} [Field E] [Finite E] [DecidableEq E] {q : ℕ}
    (hq : Nat.card E = q ^ 2) (hq_odd : Odd q) {J : Type*} [Fintype J] [DecidableEq J]
    (D : LinearCode E J) (hD : Submodule.IsHermitianSelfOrthogonal q hq D) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (F I : Type) (_ : Field F) (_ : Fintype F)
      (_ : Algebra (ZMod p) F) (_ : Fintype I) (_ : DecidableEq I)
      (α β : Module.Basis I (ZMod p) F) (S_err : Subgroup (Matrix.quditErrorGroup α β J)),
      Fintype.card F = q ∧ FiniteField.IsTraceDualBasis p α β ∧ IsMulCommutative S_err ∧
      QuantumInformation.stabilizerSubmodule α β S_err ≠ ⊥ ∧
      2 * Module.finrank E D ≤ Fintype.card J ∧
      Module.finrank ℂ (QuantumInformation.stabilizerSubmodule α β S_err) =
        q ^ (Fintype.card J - 2 * Module.finrank E D) ∧ ∀ (r : ZMod (2 * p)) (a b : J → F),
        (Function.support a ∪ Function.support b).ncard <
          Set.hammingMinDist ((Submodule.hermitianDual q hq D : _) : Set (J → E)) →
        QuantumInformation.Detects (QuantumInformation.stabilizerSubmodule α β S_err)
          ((Matrix.quditHalfPhase p ^ r.val) • Matrix.quditPauli α β a b) := by
  classical
  obtain ⟨p, m, hp, hm0, hq_pow⟩ := exists_prime_pow_of_natCard_eq_sq hq
  have hp_odd : Odd p := hp.eq_two_or_odd.elim (fun h ↦ absurd (hq_pow ▸ h ▸ even_iff_two_dvd.mpr
    (dvd_pow_self 2 hm0.ne')) (Nat.not_even_iff_odd.mpr hq_odd)) Nat.odd_iff.mpr
  have : Fact p.Prime := ⟨hp⟩; let F := GaloisField p m; let _ : Fintype F := Fintype.ofFinite F
  have hFcard : Fintype.card F = q := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p m hm0.ne', hq_pow]
  obtain ⟨C, h2k, hCSO, hCcard, hmin_bound⟩ := setup_symplectic_bridge hq D hD p F hFcard
  let I := Fin (Module.finrank (ZMod p) F); let α := Module.finBasis (ZMod p) F
  let β := FiniteField.traceDualBasis p α
  have hαβ : FiniteField.IsTraceDualBasis p α β := FiniteField.isTraceDualBasis_traceDualBasis p α
  let Φ := oddStabilizerHom hp_odd hαβ hCSO; let S_err := Φ.range
  have hΦ_inj : Function.Injective Φ := fun u₁ u₂ hu ↦
    let ⟨_, ha, hb⟩ := Matrix.eq_of_rootOfUnity_smul_quditPauli_eq α β
      (congrArg (fun g : Matrix.quditErrorGroup α β J ↦ (g.1.1 : Matrix _ _ ℂ)) hu)
    Multiplicative.toAdd.injective (Subtype.ext (Prod.ext ha hb))
  let incl := Subgroup.inclusion (Matrix.quditErrorGroup_le_quditPauliGroup (J := J) α β)
  let S := S_err.map incl
  have hS_card : Nat.card S = Fintype.card F ^ (2 * Module.finrank E D) := by
    rw [Nat.card_congr (Subgroup.equivMapOfInjective S_err incl
      (Subgroup.inclusion_injective _)).toEquiv.symm, natCard_range_of_injective Φ hΦ_inj,
      Nat.card_congr Multiplicative.toAdd, hCcard, hFcard]
  have htr0 : ∀ g ∈ S, g ≠ 1 → (g.1.1 : Matrix _ _ ℂ).trace = 0 := by
    rintro g ⟨_, ⟨u, rfl⟩, rfl⟩ hg1
    have hnot : ¬ ((Multiplicative.toAdd u).1.1 = 0 ∧ (Multiplicative.toAdd u).1.2 = 0) :=
      fun ⟨h1, h2⟩ ↦ hg1 <| by rw [show u = 1 from Multiplicative.toAdd.injective
        (Subtype.ext (Prod.ext h1 h2)), map_one, map_one]
    change ((Φ u).1.1 : Matrix _ _ ℂ).trace = 0; simp only [Φ, oddStabilizerHom, MonoidHom.coe_mk,
      OneHom.coe_mk, Matrix.trace_smul, Matrix.trace_quditPauli, hnot, ↓reduceIte, smul_zero]
  obtain ⟨hQ_ne, hQ_fin⟩ := pauliSubgroup_ne_bot_and_finrank hαβ S htr0 h2k hS_card
  rw [← stabilizerSubmodule_eq_iInf S_err] at hQ_ne hQ_fin; rw [hFcard] at hQ_fin
  have hsymp_code : Matrix.symplecticCode hαβ S_err = C := by
    ext u; rw [Matrix.mem_symplecticCode_iff]
    refine ⟨fun ⟨_, ⟨v, rfl⟩, h⟩ ↦ ?_, fun hu ↦ ⟨Φ (Multiplicative.ofAdd ⟨u, hu⟩), ⟨_, rfl⟩,
      (Matrix.quditErrorGroup.toSymplecticFun_eq_iff hαβ _ _ _).mpr ⟨_, rfl⟩⟩⟩
    rw [← h, (Matrix.quditErrorGroup.toSymplecticFun_eq_iff hαβ (Φ v) _ _).mpr ⟨_, rfl⟩]
    exact (Multiplicative.toAdd v).2
  refine ⟨p, inferInstance, F, I, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, α, β, S_err, hFcard, hαβ,
    QuantumInformation.isAbelian_of_stabilizerSubmodule_ne_bot hQ_ne, hQ_ne, h2k, hQ_fin,
    fun r a b hwt ↦ detects_smul _ ?_⟩
  let g : Matrix.quditErrorGroup α β J :=
    ⟨⟨Matrix.quditPauli α β a b, Matrix.quditPauli_mem_unitaryGroup α β a b⟩,
      Matrix.quditPauli_unitary_mem_quditErrorGroup α β a b⟩
  refine QuantumInformation.detects_of_symplecticPosetWeight_lt hαβ hQ_ne
    (PosetCode.discreteOrder J)
    (d := Set.hammingMinDist ((Submodule.hermitianDual q hq D : _) : Set (J → E)))
    (fun u hu_dual hu_not ↦ ?_) g ?_
  · rw [hsymp_code] at hu_dual hu_not; rw [symplecticPosetWeight_discreteOrder_eq]
    exact hmin_bound u hu_dual fun h0 ↦ hu_not (h0 ▸ C.zero_mem)
  · rw [QuantumInformation.symplecticPosetWeight_eq_opPosetWeight hαβ (PosetCode.discreteOrder J) g,
      (Matrix.quditErrorGroup.toSymplecticFun_eq_iff hαβ g a b).mpr ⟨0, by dsimp [g]; simp⟩,
      symplecticPosetWeight_discreteOrder_eq]; exact hwt

/-! ### 4. Characteristic-2 Construction via `Matrix.quditPauliGroup` -/

private lemma two_smul_eq_zero_of_zmodTwo {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (x : V) : x + x = 0 := by
  rw [← two_smul ℕ, ← Nat.cast_smul_eq_nsmul (ZMod 2)]; simp [show (2 : ZMod 2) = 0 by decide]

private def pauliProd {G : Type*} [Monoid G] : ∀ {n : ℕ}, (Fin n → G) → (Fin n → ZMod 2) → G
  | 0, _, _ => 1
  | _ + 1, U, c => U 0 ^ (c 0).val * pauliProd (U ∘ Fin.succ) (c ∘ Fin.succ)

private lemma pauliProd_zero {G : Type*} [Monoid G] : ∀ {n : ℕ} (U : Fin n → G), pauliProd U 0 = 1
  | 0, _ => rfl
  | _ + 1, U => by simp [pauliProd, pauliProd_zero (U ∘ Fin.succ)]

private lemma pauliProd_commute {G : Type*} [Monoid G] : ∀ {n : ℕ} (U : Fin n → G) (x : G),
    (∀ r, Commute (U r) x) → ∀ c : Fin n → ZMod 2, Commute (pauliProd U c) x
  | 0, _, _, _, _ => Commute.one_left _
  | _ + 1, U, x, hx, _ =>
    ((hx 0).pow_left _).mul_left (pauliProd_commute (U ∘ Fin.succ) x (fun i ↦ hx i.succ) _)

private lemma pauliProd_add {G : Type*} [Monoid G] : ∀ {n : ℕ} (U : Fin n → G),
    (∀ r, U r ^ 2 = 1) → (∀ r s, Commute (U r) (U s)) → ∀ c₁ c₂ : Fin n → ZMod 2,
    pauliProd U (c₁ + c₂) = pauliProd U c₁ * pauliProd U c₂
  | 0, _, _, _, _, _ => by simp [pauliProd]
  | _ + 1, U, hsq, hcomm, c₁, c₂ => by
    let U' := U ∘ Fin.succ
    have hc : Commute (pauliProd U' (c₁ ∘ Fin.succ)) (U 0 ^ (c₂ 0).val) :=
      pauliProd_commute U' _ (fun i ↦ (hcomm i.succ 0).pow_right _) _
    have hmod : ∀ (r : Fin (_ + 1)) (m : ℕ), U r ^ (m % 2) = U r ^ m := fun r m ↦ by
      conv_rhs => rw [← Nat.div_add_mod m 2, pow_add, pow_mul, hsq r, one_pow, one_mul]
    rw [pauliProd, Pi.add_apply, ZMod.val_add, hmod, pow_add, show (c₁ + c₂) ∘ Fin.succ =
      c₁ ∘ Fin.succ + c₂ ∘ Fin.succ from rfl,
      pauliProd_add U' (fun i ↦ hsq i.succ) (fun i j ↦ hcomm i.succ j.succ)]
    dsimp only [pauliProd]; rw [mul_assoc (U 0 ^ (c₁ 0).val), ← mul_assoc (U 0 ^ (c₂ 0).val),
      ← hc.eq, mul_assoc, mul_assoc]

private lemma pauliProd_matrix {F I J : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {α β : Module.Basis I (ZMod 2) F}
    (hαβ : FiniteField.IsTraceDualBasis 2 α β) :
    ∀ {n : ℕ} (U : Fin n → Matrix.quditPauliGroup α β J) (eVec : Fin n → (J → F) × (J → F))
      (_ : ∀ r, ∃ ζ : ℂ, ((U r).1.1 : Matrix _ _ ℂ) =
        ζ • Matrix.quditPauli α β (eVec r).1 (eVec r).2) (c : Fin n → ZMod 2), ∃ ζ : ℂ,
      ((pauliProd U c).1.1 : Matrix _ _ ℂ) =
        ζ • Matrix.quditPauli α β (∑ r, c r • eVec r).1 (∑ r, c r • eVec r).2
  | 0, _, _, _, _ => ⟨1, by simp [pauliProd]⟩
  | _ + 1, U, eVec, hU, c => by
    obtain ⟨ζ₀, hζ₀⟩ := hU 0
    obtain ⟨ζ', hζ'⟩ :=
      pauliProd_matrix hαβ (U ∘ Fin.succ) (eVec ∘ Fin.succ) (fun i ↦ hU i.succ) (c ∘ Fin.succ)
    rw [show ((pauliProd U c).1.1 : Matrix _ _ ℂ) = ((U 0 ^ (c 0).val).1.1 : Matrix _ _ ℂ) *
      ((pauliProd (U ∘ Fin.succ) (c ∘ Fin.succ)).1.1 : Matrix _ _ ℂ) from rfl, hζ',
      Fin.sum_univ_succ]; have hlt := ZMod.val_lt (c 0)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : (c 0).val ≤ 1) with hv | hv
    · exact ⟨ζ', by simp [show c 0 = 0 by rw [← ZMod.natCast_zmod_val (c 0), hv, Nat.cast_zero]]⟩
    · have hc1 : c 0 = 1 := by rw [← ZMod.natCast_zmod_val (c 0), hv, Nat.cast_one]
      let u' := ∑ r, (c ∘ Fin.succ) r • (eVec ∘ Fin.succ) r
      refine ⟨ζ₀ * ζ' *
        WeylHeisenberg.rootOfUnity (Matrix.quditSymplecticTrace 2 u'.1 (eVec 0).2), ?_⟩
      rw [show ((U 0 ^ (c 0).val).1.1 : Matrix _ _ ℂ) =
          ζ₀ • Matrix.quditPauli α β (eVec 0).1 (eVec 0).2 by rw [hv, pow_one, hζ₀],
        smul_mul_smul_comm, Matrix.quditPauli_mul hαβ, smul_smul, mul_assoc]
      simp [hc1, Function.comp_apply, Prod.fst_add, Prod.snd_add]

private lemma charTwo_stabilizer {F I J : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {α β : Module.Basis I (ZMod 2) F}
    (hαβ : FiniteField.IsTraceDualBasis 2 α β) (C : AddSubgroup ((J → F) × (J → F)))
    (hCSO : C ≤ C.symplecticDual 2) {k d_min : ℕ} (hk : 2 * k ≤ Fintype.card J)
    (hCcard : Nat.card C = Fintype.card F ^ (2 * k)) (hmin_bound : ∀ u ∈ C.symplecticDual 2,
      u ≠ 0 → d_min ≤ (Function.support u.1 ∪ Function.support u.2).ncard) :
    ∃ (S : Subgroup (Matrix.quditPauliGroup α β J))
      (Q : Submodule ℂ (EuclideanSpace ℂ (J → I → ZMod 2))), IsMulCommutative S ∧
      Q = ⨅ g ∈ S, LinearMap.ker ((g.1.1 : Matrix _ _ ℂ).toEuclideanLin - LinearMap.id) ∧
      Q ≠ ⊥ ∧ Module.finrank ℂ Q = Fintype.card F ^ (Fintype.card J - 2 * k) ∧
      ∀ (r : ZMod (2 * 2)) (a b : J → F), (Function.support a ∪ Function.support b).ncard < d_min →
        QuantumInformation.Detects Q
          ((Matrix.quditHalfPhase 2 ^ r.val) • Matrix.quditPauli α β a b) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let C_mod : Submodule (ZMod 2) ((J → F) × (J → F)) :=
    { carrier := C, zero_mem' := C.zero_mem, add_mem' := C.add_mem, smul_mem' := fun c _ hx ↦ by
        rcases (by have := ZMod.val_lt c; omega : c.val = 0 ∨ c.val = 1) with hv | hv <;>
          rw [← ZMod.natCast_zmod_val c, hv] <;> simp [hx] }
  let _ : Module.Finite (ZMod 2) C_mod := Module.Finite.of_finite
  let d := Module.finrank (ZMod 2) C_mod; let basisC := Module.finBasis (ZMod 2) C_mod
  let eVec : Fin d → (J → F) × (J → F) := fun r ↦ (basisC r).1
  have h2d_eq : 2 ^ d = Nat.card C := by simpa [Nat.card_zmod, d, C_mod] using
    (Module.natCard_eq_pow_finrank (K := ZMod 2) (V := C_mod)).symm
  let ph0 : Fin d → ZMod 4 := fun r ↦
    ((Matrix.quditSymplecticTrace 2 (eVec r).1 (eVec r).2).val : ZMod 4)
  let U : Fin d → Matrix.quditPauliGroup α β J := fun r ↦ ⟨⟨(Matrix.quditHalfPhase 2 ^
      (ph0 r).val) • Matrix.quditPauli α β (eVec r).1 (eVec r).2, by
    simpa [smul_pow, smul_mul_assoc] using Submonoid.mul_mem _ (Submonoid.pow_mem _
      (Matrix.quditHalfPhase_smul_one_mem_unitaryGroup 2) (ph0 r).val)
      (Matrix.quditPauli_mem_unitaryGroup α β (eVec r).1 (eVec r).2)⟩,
    (Matrix.mem_quditPauliGroup_iff hαβ).mpr ⟨ph0 r, (eVec r).1, (eVec r).2, rfl⟩⟩
  have hU_sq : ∀ r : Fin d, U r ^ 2 = 1 := fun r ↦ Subtype.ext <| Subtype.ext <| by
    set ar := (eVec r).1; set br := (eVec r).2; set t := Matrix.quditSymplecticTrace 2 ar br
    have hph_val : (ph0 r).val = t.val := by
      dsimp [ph0]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_trans (ZMod.val_lt t) (by decide))]
    change ((Matrix.quditHalfPhase 2 ^ (ph0 r).val) • Matrix.quditPauli α β ar br) ^ 2 = 1
    rw [sq, smul_mul_smul_comm, Matrix.quditPauli_mul hαβ, two_smul_eq_zero_of_zmodTwo ar,
      two_smul_eq_zero_of_zmodTwo br, Matrix.quditPauli_zero_zero, smul_smul, hph_val, ← pow_add,
      ← two_mul, pow_mul, Matrix.quditHalfPhase_sq, WeylHeisenberg.rootOfUnity_pow, mul_one,
      ZMod.natCast_zmod_val, ← WeylHeisenberg.rootOfUnity_add, two_smul_eq_zero_of_zmodTwo t,
      WeylHeisenberg.rootOfUnity_zero, one_smul]
  have hU_comm : ∀ r s : Fin d, Commute (U r) (U s) := fun r s ↦ Subtype.ext <| Subtype.ext <| by
    have htr : Matrix.quditSymplecticTrace 2 (eVec s).1 (eVec r).2 -
        Matrix.quditSymplecticTrace 2 (eVec r).1 (eVec s).2 = 0 := by
      have hsymp := (AddSubgroup.mem_symplecticDual_iff 2 C (eVec s)).mp
        (hCSO (basisC s).2) (eVec r) (basisC r).2
      rwa [Matrix.traceSymplecticForm_def, Matrix.quditSymplecticTrace_comm 2 (eVec r).2 (eVec s).1,
        Matrix.quditSymplecticTrace_comm 2 (eVec s).2 (eVec r).1] at hsymp
    change ((U r).1.1 : Matrix _ _ ℂ) * ((U s).1.1 : Matrix _ _ ℂ) =
      ((U s).1.1 : Matrix _ _ ℂ) * ((U r).1.1 : Matrix _ _ ℂ)
    rw [smul_mul_smul_comm, smul_mul_smul_comm, Matrix.quditPauli_mul_comm hαβ, htr,
      WeylHeisenberg.rootOfUnity_zero, one_smul, mul_comm]
  let Φ : Multiplicative (Fin d → ZMod 2) →* Matrix.quditPauliGroup α β J :=
    { toFun := fun c ↦ pauliProd U (Multiplicative.toAdd c), map_one' := pauliProd_zero U
      map_mul' := fun _ _ ↦ pauliProd_add U hU_sq hU_comm _ _ }
  have hlin : ∀ c : Fin d → ZMod 2, ∑ r, c r • eVec r = 0 → c = 0 := fun c hc ↦ funext
    (Fintype.linearIndependent_iff.mp basisC.linearIndependent c (Subtype.ext (by
      simpa [eVec] using hc)))
  have htr_pauli : ∀ c : Fin d → ZMod 2, c ≠ 0 →
      ((pauliProd U c).1.1 : Matrix _ _ ℂ).trace = 0 := fun c hc ↦ by
    obtain ⟨_, hph⟩ := pauliProd_matrix hαβ U eVec (fun r ↦ ⟨_, rfl⟩) c
    have hnot : ¬ ((∑ r, c r • eVec r).1 = 0 ∧ (∑ r, c r • eVec r).2 = 0) :=
      fun ⟨h1, h2⟩ ↦ hc (hlin c (Prod.ext h1 h2))
    rw [hph, Matrix.trace_smul, Matrix.trace_quditPauli]; simp [hnot]
  have hΦ_inj : Function.Injective Φ := fun c₁ c₂ hc ↦ by_contra fun hne ↦ by
    have hc0 : Multiplicative.toAdd (c₁ * c₂⁻¹) ≠ 0 :=
      fun h ↦ hne (mul_inv_eq_one.mp (Multiplicative.toAdd.injective h))
    have htr := congrArg Matrix.trace (congrArg (fun g : Matrix.quditPauliGroup α β J ↦
      (g.1.1 : Matrix _ _ ℂ)) (show Φ (c₁ * c₂⁻¹) = 1 by simp [hc]))
    change ((pauliProd U _).1.1 : Matrix _ _ ℂ).trace =
      (1 : Matrix (J → I → ZMod 2) (J → I → ZMod 2) ℂ).trace at htr
    rw [htr_pauli _ hc0, Matrix.trace_one, Matrix.card_quditIndex_eq α] at htr
    exact Nat.cast_ne_zero.mpr (pow_ne_zero _ Fintype.card_ne_zero) htr.symm
  let S := Φ.range
  have hS_card : Nat.card S = Fintype.card F ^ (2 * k) := by
    rw [natCard_range_of_injective Φ hΦ_inj, Nat.card_congr (Multiplicative.toAdd :
      Multiplicative (Fin d → ZMod 2) ≃ _), Nat.card_fun, Nat.card_zmod, Nat.card_fin, h2d_eq,
      hCcard]
  have htr0 : ∀ g ∈ S, g ≠ 1 → (g.1.1 : Matrix _ _ ℂ).trace = 0 := by
    rintro g ⟨c, rfl⟩ hg1; exact htr_pauli _ fun h0 ↦ hg1 (by
      rw [show c = 1 from Multiplicative.toAdd.injective h0, map_one])
  let Q : Submodule ℂ (EuclideanSpace ℂ (J → I → ZMod 2)) :=
    ⨅ g ∈ S, LinearMap.ker ((g.1.1 : Matrix _ _ ℂ).toEuclideanLin - LinearMap.id)
  have hmemQ : ∀ ψ, ψ ∈ Q ↔ ∀ g ∈ S, (g.1.1 : Matrix _ _ ℂ).toEuclideanLin ψ = ψ :=
    fun _ ↦ by simp [Q, sub_eq_zero]
  obtain ⟨hQ_ne, hQ_fin⟩ := pauliSubgroup_ne_bot_and_finrank hαβ S htr0 hk hS_card
  refine ⟨S, Q, range_isMulCommutative Φ, rfl, hQ_ne, hQ_fin, fun r a b hwt ↦ ?_⟩
  let M : Matrix (J → I → ZMod 2) (J → I → ZMod 2) ℂ :=
    (Matrix.quditHalfPhase 2 ^ r.val) • Matrix.quditPauli α β a b
  rw [QuantumInformation.detects_def]; by_cases hdual : (a, b) ∈ C.symplecticDual 2
  · obtain ⟨ha0, hb0⟩ := Prod.mk_eq_zero.mp (by_contra fun hne ↦
      Nat.not_le.mpr hwt (hmin_bound _ hdual hne) : (a, b) = 0)
    refine ⟨Matrix.quditHalfPhase 2 ^ r.val, fun c₁ _ c₂ _ ↦ ?_⟩
    have h1 : (1 : Matrix (J → I → ZMod 2) _ ℂ).toEuclideanLin c₂ = c₂ := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one]; rfl
    change ⟪c₁, M.toEuclideanLin c₂⟫_ℂ = Matrix.quditHalfPhase 2 ^ r.val * ⟪c₁, c₂⟫_ℂ
    rw [show M = (Matrix.quditHalfPhase 2 ^ r.val) • (1 : Matrix _ _ ℂ) by dsimp [M]; rw [ha0,
      hb0, Matrix.quditPauli_zero_zero], map_smul, LinearMap.smul_apply, h1, inner_smul_right]
  · rw [AddSubgroup.mem_symplecticDual_iff] at hdual; push Not at hdual
    obtain ⟨u, huC, hu_symp⟩ := hdual; let c := basisC.repr ⟨u, huC⟩
    have hrepr : (∑ i : Fin d, c i • basisC i).1 = u :=
      congrArg Subtype.val (basisC.sum_repr ⟨u, huC⟩)
    let s : Matrix.quditPauliGroup α β J := Φ (Multiplicative.ofAdd c)
    obtain ⟨ζ, hph⟩ := pauliProd_matrix hαβ U eVec (fun r ↦ ⟨_, rfl⟩) c
    change (s.1.1 : Matrix _ _ ℂ) = _ at hph
    rw [show ∑ i : Fin d, c i • eVec i = u by simpa [eVec] using hrepr] at hph
    have hω : (-Matrix.traceSymplecticForm 2 u (a, b)).val = 1 := by
      have := ZMod.val_lt (-Matrix.traceSymplecticForm 2 u (a, b))
      exact by_contra fun _ ↦ neg_ne_zero.mpr hu_symp ((ZMod.val_eq_zero _).mp (by omega))
    have hroot1 : WeylHeisenberg.rootOfUnity (-Matrix.traceSymplecticForm 2 u (a, b)) = -1 := by
      rw [WeylHeisenberg.rootOfUnity_def, hω, Nat.cast_one, Nat.cast_ofNat, show 2 *
        (Real.pi : ℂ) * Complex.I * 1 / 2 = Real.pi * Complex.I by ring, Complex.exp_pi_mul_I]
    have hsymp_eq : Matrix.quditSymplecticTrace 2 u.1 b - Matrix.quditSymplecticTrace 2 a u.2 =
        -Matrix.traceSymplecticForm 2 u (a, b) := by rw [Matrix.traceSymplecticForm_def,
      Matrix.quditSymplecticTrace_comm 2 u.2 a, Matrix.quditSymplecticTrace_comm 2 b u.1]; ring
    have hcomm_mat : M * (s.1.1 : Matrix _ _ ℂ) = (-1 : ℂ) • ((s.1.1 : Matrix _ _ ℂ) * M) := by
      dsimp [M]; rw [hph, smul_mul_smul_comm, smul_mul_smul_comm,
        mul_comm (Matrix.quditHalfPhase 2 ^ r.val), Matrix.quditPauli_mul_comm hαβ, smul_smul,
        mul_comm _ (WeylHeisenberg.rootOfUnity _), ← smul_smul, hsymp_eq, hroot1]
    refine ⟨0, fun ψ₁ hψ₁ ψ₂ hψ₂ ↦ ?_⟩
    change ⟪ψ₁, M.toEuclideanLin ψ₂⟫_ℂ = 0 * ⟪ψ₁, ψ₂⟫_ℂ; rw [zero_mul]
    have hsψ₁ : (s.1.1 : Matrix _ _ ℂ)ᴴ.toEuclideanLin ψ₁ = ψ₁ :=
      (hmemQ ψ₁).mp hψ₁ s⁻¹ (S.inv_mem ⟨Multiplicative.ofAdd c, rfl⟩)
    have hneg : ⟪ψ₁, M.toEuclideanLin ψ₂⟫_ℂ = -⟪ψ₁, M.toEuclideanLin ψ₂⟫_ℂ := calc
      ⟪ψ₁, M.toEuclideanLin ψ₂⟫_ℂ = ⟪ψ₁, (M * (s.1.1 : Matrix _ _ ℂ)).toEuclideanLin ψ₂⟫_ℂ := by
        rw [toEuclideanLin_mul, LinearMap.comp_apply, (hmemQ ψ₂).mp hψ₂ s ⟨_, rfl⟩]
      _ = -⟪ψ₁, M.toEuclideanLin ψ₂⟫_ℂ := by
        rw [hcomm_mat, map_smul, LinearMap.smul_apply, inner_smul_right, toEuclideanLin_mul,
          LinearMap.comp_apply, ← LinearMap.adjoint_inner_left,
          ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hsψ₁, neg_one_mul]
    exact (mul_eq_zero.mp (by linear_combination hneg :
      (2 : ℂ) * ⟪ψ₁, M.toEuclideanLin ψ₂⟫_ℂ = 0)).resolve_left (by norm_num)

/-! ### 5. Main Theorem and Concrete Non-Vacuity Witness -/

/-- **Ashikhmin–Knill Quantum Stabilizer Construction**: for any finite field `E` of order
`q ^ 2` and Hermitian self-orthogonal linear code `D : LinearCode E J` of length
`n = Fintype.card J` and dimension `k = Module.finrank E D`, yields a `q`-ary stabilizer code
`Q` (`dim_ℂ Q = q ^ (n - 2 * k)`, `Q ≠ ⊥`, joint `+1`-eigenspace of abelian `S`) detecting all
phased qudit Pauli errors of weight below the Hermitian dual distance of `D`. -/
theorem ashikhminKnill_lemma4_1 {E : Type*} [Field E] [Finite E] [DecidableEq E]
    {q : ℕ} (hq : Nat.card E = q ^ 2) {J : Type*} [Fintype J] [DecidableEq J]
    (D : LinearCode E J) (hD : Submodule.IsHermitianSelfOrthogonal q hq D) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (F I : Type) (_ : Field F) (_ : Fintype F)
      (_ : Algebra (ZMod p) F) (_ : Fintype I) (_ : DecidableEq I)
      (α β : Module.Basis I (ZMod p) F) (S : Subgroup (Matrix.quditPauliGroup α β J))
      (Q : Submodule ℂ (EuclideanSpace ℂ (J → I → ZMod p))), Fintype.card F = q ∧
      FiniteField.IsTraceDualBasis p α β ∧ IsMulCommutative S ∧ Q = ⨅ g ∈ S, LinearMap.ker
        ((g.1.1 : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ).toEuclideanLin - LinearMap.id) ∧
      Q ≠ ⊥ ∧ 2 * Module.finrank E D ≤ Fintype.card J ∧
      Module.finrank ℂ Q = q ^ (Fintype.card J - 2 * Module.finrank E D) ∧
      ∀ (r : ZMod (2 * p)) (a b : J → F), (Function.support a ∪ Function.support b).ncard <
          Set.hammingMinDist ((Submodule.hermitianDual q hq D : _) : Set (J → E)) →
        QuantumInformation.Detects Q
          ((Matrix.quditHalfPhase p ^ r.val) • Matrix.quditPauli α β a b) := by
  classical
  obtain ⟨p, m, hp, hm0, hq_pow⟩ := exists_prime_pow_of_natCard_eq_sq hq
  rcases hp.eq_two_or_odd with rfl | hp_odd
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let F := GaloisField 2 m; let _ : Fintype F := Fintype.ofFinite F
    have hFcard : Fintype.card F = q := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card 2 m hm0.ne', hq_pow]
    let I := Fin (Module.finrank (ZMod 2) F); let α := Module.finBasis (ZMod 2) F
    let β := FiniteField.traceDualBasis 2 α
    have hαβ : FiniteField.IsTraceDualBasis 2 α β := FiniteField.isTraceDualBasis_traceDualBasis 2 α
    obtain ⟨C, h2k, hCSO, hCcard, hmin_bound⟩ := setup_symplectic_bridge hq D hD 2 F hFcard
    obtain ⟨S, Q, hS_comm, hQ_eq, hQ_ne, hQ_fin, hdetect⟩ :=
      charTwo_stabilizer hαβ C hCSO h2k (hFcard.symm ▸ hCcard) hmin_bound
    exact ⟨2, inferInstance, F, I, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, α, β, S, Q, hFcard, hαβ, hS_comm, hQ_eq, hQ_ne, h2k, hFcard ▸ hQ_fin, hdetect⟩
  · obtain ⟨p', _, F, I, _, _, _, _, _, α, β, S_err, hFcard, hαβ, hcomm, hQ_ne, h2k, hQ_fin,
        hdetect⟩ := ashikhminKnill_odd hq (hq_pow ▸ (Nat.odd_iff.mpr hp_odd).pow) D hD
    let incl := Subgroup.inclusion (Matrix.quditErrorGroup_le_quditPauliGroup (J := J) α β)
    exact ⟨p', inferInstance, F, I, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, α, β, S_err.map incl, QuantumInformation.stabilizerSubmodule α β S_err,
      hFcard, hαβ, map_isMulCommutative hcomm incl, stabilizerSubmodule_eq_iInf S_err, hQ_ne,
      h2k, hQ_fin, hdetect⟩

/-- Concrete binary (`q = 2`) non-vacuity witness: applying `ashikhminKnill_lemma4_1` to the
Hermitian self-dual `[2, 1, 2]` repetition code over `GaloisField 2 2` produces a `[[2, 0, 2]]_2`
quantum stabilizer code (`dim_ℂ Q = 1`) detecting every single-qubit Pauli error. -/
theorem ashikhminKnill_q2_witness :
    ∃ (hq : Nat.card (GaloisField 2 2) = 2 ^ 2), let E := GaloisField 2 2
      let D : LinearCode E (Fin 2) := Submodule.span E {![(1 : E), 1]}
      Submodule.IsHermitianSelfOrthogonal 2 hq D ∧ Module.finrank E D = 1 ∧
      (let _ := Classical.decEq E
       Set.hammingMinDist ((Submodule.hermitianDual 2 hq D : _) : Set (Fin 2 → E)) = 2) ∧
      ∃ (p : ℕ) (_ : Fact p.Prime) (F I : Type) (_ : Field F) (_ : Fintype F)
        (_ : Algebra (ZMod p) F) (_ : Fintype I) (_ : DecidableEq I)
        (α β : Module.Basis I (ZMod p) F) (S : Subgroup (Matrix.quditPauliGroup α β (Fin 2)))
        (Q : Submodule ℂ (EuclideanSpace ℂ (Fin 2 → I → ZMod p))), Fintype.card F = 2 ∧
        IsMulCommutative S ∧ Q = ⨅ g ∈ S, LinearMap.ker ((g.1.1 : Matrix (Fin 2 → I → ZMod p)
          (Fin 2 → I → ZMod p) ℂ).toEuclideanLin - LinearMap.id) ∧ Q ≠ ⊥ ∧
        Module.finrank ℂ Q = 1 ∧ ∀ (r : ZMod (2 * p)) (a b : Fin 2 → F),
          (Function.support a ∪ Function.support b).ncard < 2 → QuantumInformation.Detects Q
            ((Matrix.quditHalfPhase p ^ r.val) • Matrix.quditPauli α β a b) := by
  classical
  obtain ⟨hq, hSD⟩ := CodingTheory.isHermitianSelfDual_span_one_galoisField_two_two
  let E := GaloisField 2 2; let D : LinearCode E (Fin 2) := Submodule.span E {![(1 : E), 1]}
  have hv_ne : (![(1 : E), 1] : Fin 2 → E) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have hk : Module.finrank E D = 1 := finrank_span_singleton hv_ne
  have hd : Set.hammingMinDist ((Submodule.hermitianDual 2 hq D : _) : Set (Fin 2 → E)) = 2 := by
    rw [hSD.hermitianDual_eq]; refine le_antisymm ((Set.hammingMinDist_le_hammingNorm D.zero_mem
      (Submodule.mem_span_singleton_self _) hv_ne).trans_eq (by simp [hammingNorm,
        Finset.card_filter, Fin.sum_univ_two])) ?_
    change 2 ≤ Set.hammingMinDist ((D.toAddSubgroup : AddSubgroup _) : Set (Fin 2 → E))
    rw [Set.le_hammingMinDist_iff_hammingNorm fun hbot ↦ hv_ne (AddSubgroup.mem_bot.mp
      (hbot ▸ Submodule.mem_span_singleton_self _))]
    rintro x hx hx0; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    simp [hammingNorm, Finset.card_filter, Fin.sum_univ_two,
      show c ≠ 0 from fun hc ↦ hx0 (by simp [hc])]
  obtain ⟨p, hfp, F, I, _, _, _, _, _, α, β, S, Q, hFcard, _, hS_comm, hQ_eq, hQ_ne, _, hQ_fin,
      hdet⟩ := ashikhminKnill_lemma4_1 hq D hSD.isHermitianSelfOrthogonal
  rw [hk, Fintype.card_fin] at hQ_fin; rw [hd] at hdet; norm_num at hQ_fin
  exact ⟨hq, hSD.isHermitianSelfOrthogonal, hk, hd, p, hfp, F, I, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, α, β, S, Q, hFcard, hS_comm, hQ_eq, hQ_ne,
    hQ_fin, hdet⟩

end

end Papers.arxiv_2404_08132
