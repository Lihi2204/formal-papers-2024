module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milo Moses, Jacek Horecki, Konrad Deka, Jan
   Tulowiecki, "Clifford circuits over non-cyclic abelian groups", arXiv:2402.13994,
   https://arxiv.org/abs/2402.13994. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13994.Defs
public import Papers.arxiv_2402_13994.Gates
public import Papers.arxiv_2402_13994.PauliClifford

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.Basic

/-!
# $\mathrm{C}X$ Measurement Circuit, Magic State Injection, and Split-Subgroup Fourier Transform

This module formalizes Sections 4, 5 (first proposition), and 6 of `arXiv:2402.13994`:
1. Section 4 Proposition (`main.tex:404-424`): implementing $\mathrm{C}X$ via one ancilla qudit,
   a Fourier transform, $ZZ$, $XX$, and $Z$ projective measurements, and Pauli corrections.
2. Section 5 Proposition `magic-states` (`main.tex:431-448`): magic state injection circuit for
   any diagonal phase gate $S_\xi$ ($\xi : G \to U(1)$), together with Cliffordness of the
   correction when $b_\xi(k, -)$ is quadratic.
3. Section 6 Theorem `fourier-decomposition` (`main.tex:468-515`):
   - Part (1): $(\mathcal{F}_{i_\xi} S_\xi)^3 = \tau(\xi) I$ with unit-modulus Gauss sum
     $\tau(\xi) = |G|^{-1/2} \sum_{h \in G} \xi(h)$.
   - Part (2): $\mathcal{F}_{i_\xi}^2 = A_{(-)^{-1}}$ (and the general formula for arbitrary $i$).
   - Part (3): a counterexample showing that the literal statement for arbitrary non-symmetric
     $i : \widehat{H} \xrightarrow{\sim} H$ fails on $H = \mathbb{Z}_2 \times \mathbb{Z}_2$,
     together with the repaired split-subgroup Fourier circuit for every symmetric $i$ (and the
     exact general identity for arbitrary $i$).

## Main results

* `cx_measurement_circuit_ket`, `cx_measurement_circuit_general`: Section 4 Proposition.
* `magic_state_injection_ket`, `magic_state_injection`,
  `magic_state_correction_mem_cliffordGroup`: Section 5 Proposition `magic-states`.
* `fourier_quadPhase_cube`, `fourier_dualIsoOfQuad_sq`,
  `fourier_split_subgroup_of_isSymmetric`, `fourier_split_subgroup_general`,
  `fourier_split_subgroup_nonsymmetric_counterexample`: Section 6 Theorem `fourier-decomposition`.
-/

public section

namespace Papers.arxiv_2402_13994

open scoped ComplexOrder InnerProductSpace
open Cslib.Quantum

/-! ### Section 4 Proposition (`main.tex:404-424`): Implementing $\mathrm{C}X$ via measurements -/

/-- Orthogonal projector onto the joint $ZZ$-eigenspace $\{ \ket{a, b, c} : a b = p \}$ on
$\mathbb{C}[G \times G \times G]$. -/
public noncomputable def projZZ {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] (p : G) :
    EuclideanSpace ℂ (G × G × G) →L[ℂ] EuclideanSpace ℂ (G × G × G) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ψ ↦ WithLp.toLp 2 (fun t ↦ if t.1 * t.2.1 = p then ψ.ofLp t else 0)
      map_add' := fun ψ₁ ψ₂ ↦ by
        ext t
        simp only [PiLp.add_apply]
        split_ifs <;> simp
      map_smul' := fun c ψ ↦ by
        ext t
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }

@[simp]
public theorem projZZ_apply_ofLp {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (p : G) (ψ : EuclideanSpace ℂ (G × G × G)) (a b c : G) :
    (projZZ p ψ).ofLp (a, b, c) = if a * b = p then ψ.ofLp (a, b, c) else 0 := by
  rfl

/-- `projZZ p` is an orthogonal projection (`IsStarProjection`). -/
public theorem projZZ_isStarProjection {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (p : G) : IsStarProjection (projZZ p) := by
  rw [ContinuousLinearMap.isStarProjection_iff_isIdempotentElem_and_isStarNormal]
  have hidem : IsIdempotentElem (projZZ p) := by
    apply ContinuousLinearMap.ext
    intro ψ
    ext ⟨a, b, c⟩
    change (projZZ p (projZZ p ψ)).ofLp (a, b, c) = (projZZ p ψ).ofLp (a, b, c)
    simp only [projZZ_apply_ofLp]
    split_ifs <;> rfl
  have hsymm : IsSelfAdjoint (projZZ p) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff']
    symm
    rw [ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun ⟨a, b, c⟩ _ ↦ ?_
    simp only [projZZ_apply_ofLp]
    by_cases h : a * b = p <;> simp [h]
  exact ⟨hidem,
    (ContinuousLinearMap.IsIdempotentElem.isSelfAdjoint_iff_isStarNormal hidem).mp hsymm⟩

/-- `projZZ p` projects onto the $\chi(p)$-eigenspace of $Z_\chi \otimes Z_\chi \otimes I$. -/
public theorem projZZ_eigenspace {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (p : G) (χ : Char G) :
    (tensorOp (pauliZ χ) (tensorOp (pauliZ χ) (1 : UnitaryOp G)) :
      EuclideanSpace ℂ (G × G × G) →L[ℂ] EuclideanSpace ℂ (G × G × G)) ∘L projZZ p =
      (χ p : ℂ) • projZZ p := by
  apply ContinuousLinearMap.ext
  intro ψ
  rw [← sum_smul_ket ψ, map_sum, map_sum]
  refine Finset.sum_congr rfl fun ⟨a, b, c⟩ _ ↦ ?_
  rw [map_smul, map_smul]
  congr 1
  have hket : projZZ p (ket (a, b, c)) = if a * b = p then ket (a, b, c) else 0 := by
    ext ⟨a', b', c'⟩
    simp only [projZZ_apply_ofLp, ket_apply]
    by_cases h1 : (a', b', c') = (a, b, c)
    · rcases Prod.mk.inj h1 with ⟨rfl, hbc⟩
      rcases Prod.mk.inj hbc with ⟨rfl, rfl⟩
      split_ifs <;> simp
    · simp only [h1, ↓reduceIte]
      split_ifs <;> simp [ket_apply, h1]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, hket]
  split_ifs with hab
  · rw [tensorOp_ket, pauliZ_ket, tensorOp_ket, pauliZ_ket, unitaryOp_one_apply]
    have hsr : ∀ (z : ℂ) (u : EuclideanSpace ℂ G) (v : EuclideanSpace ℂ (G × G)),
        prodState u (z • v) = z • prodState u v := fun z u v ↦ by
      ext ⟨x, y⟩; simp [prodState_apply]; ring
    rw [prodState_smul_left, prodState_smul_left, hsr, prodState_ket, prodState_ket,
      smul_smul, ← Units.val_mul, ← map_mul, hab]
  · simp

/-- Orthogonal projector onto the joint $XX$-eigenspace with character $\chi$ on wires 2 and 3:
$P_{XX}(\chi) = |G|^{-1} \sum_{k \in G} \overline{\chi(k)} (I \otimes X_k \otimes X_k)$. -/
public noncomputable def projXX {G : Type*} [CommGroup G] [Fintype G] (χ : Char G) :
    EuclideanSpace ℂ (G × G × G) →L[ℂ] EuclideanSpace ℂ (G × G × G) :=
  ((Fintype.card G : ℂ))⁻¹ •
    ∑ k : G, star (χ k : ℂ) •
      ((tensorOp (1 : UnitaryOp G) (tensorOp (pauliX k) (pauliX k)) :
        UnitaryOp (G × G × G)) :
        EuclideanSpace ℂ (G × G × G) →L[ℂ] EuclideanSpace ℂ (G × G × G))

/-- Action of `projXX χ` on a computational basis state $\ket{a, b, c}$. -/
public theorem projXX_ket {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (χ : Char G) (a b c : G) :
    projXX χ (ket (a, b, c)) =
      ((Fintype.card G : ℂ))⁻¹ •
        ∑ k : G, star (χ k : ℂ) • ket (a, k * b, k * c) := by
  simp only [projXX, smul_apply, sum_apply, tensorOp_ket,
    unitaryOp_one_apply, pauliX_ket, prodState_ket]

/-- `projXX χ` is an orthogonal projection (`IsStarProjection`). -/
public theorem projXX_isStarProjection {G : Type*} [CommGroup G] [Fintype G] (χ : Char G) :
    IsStarProjection (projXX χ) := by
  classical
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [ContinuousLinearMap.isStarProjection_iff_isIdempotentElem_and_isStarNormal]
  have hidem : IsIdempotentElem (projXX χ) := by
    apply ContinuousLinearMap.ext
    intro ψ
    rw [← sum_smul_ket ψ, map_sum, map_sum]
    refine Finset.sum_congr rfl fun ⟨a, b, c⟩ _ ↦ ?_
    rw [map_smul, map_smul]
    congr 1
    change projXX χ (projXX χ (ket (a, b, c))) = projXX χ (ket (a, b, c))
    rw [projXX_ket, map_smul, map_sum]
    simp_rw [map_smul, projXX_ket]
    have hinner :
        ∑ k : G, star (χ k : ℂ) • ((Fintype.card G : ℂ)⁻¹ •
          ∑ m : G, star (χ m : ℂ) • ket (a, m * (k * b), m * (k * c))) =
        ∑ m : G, star (χ m : ℂ) • ket (a, m * b, m * c) := by
      have hpull : ∀ k : G, star (χ k : ℂ) • ((Fintype.card G : ℂ)⁻¹ •
          ∑ m : G, star (χ m : ℂ) • ket (a, m * (k * b), m * (k * c))) =
          (Fintype.card G : ℂ)⁻¹ • ∑ m : G, star (χ m : ℂ) • ket (a, m * b, m * c) := by
        intro k
        rw [smul_comm, Finset.smul_sum]
        congr 1
        refine Fintype.sum_equiv (Equiv.mulRight k) _ _ fun m ↦ ?_
        rw [smul_smul]
        change (star (χ k : ℂ) * star (χ m : ℂ)) • ket (a, m * (k * b), m * (k * c)) =
          star (χ (m * k) : ℂ) • ket (a, (m * k) * b, (m * k) * c)
        rw [map_mul, Units.val_mul, star_mul, mul_assoc, mul_assoc]
      simp_rw [hpull, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
      rw [mul_inv_cancel₀ hcard, one_smul]
    rw [hinner]
  have hsymm : IsSelfAdjoint (projXX χ) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff']
    unfold projXX
    rw [map_smulₛₗ, map_sum]
    congr 1
    · change (starRingEnd ℂ) ((Fintype.card G : ℂ)⁻¹) = (Fintype.card G : ℂ)⁻¹
      simp
    · refine Fintype.sum_equiv (Equiv.inv G) _ _ fun k ↦ ?_
      rw [map_smulₛₗ]
      simp only [starRingEnd_apply, star_star]
      change (χ k : ℂ) • ContinuousLinearMap.adjoint
          ((tensorOp (1 : UnitaryOp G) (tensorOp (pauliX k) (pauliX k)) :
            UnitaryOp (G × G × G)) :
            EuclideanSpace ℂ (G × G × G) →L[ℂ] EuclideanSpace ℂ (G × G × G)) =
        star (χ k⁻¹ : ℂ) •
          ((tensorOp (1 : UnitaryOp G) (tensorOp (pauliX k⁻¹) (pauliX k⁻¹)) :
            UnitaryOp (G × G × G)) :
            EuclideanSpace ℂ (G × G × G) →L[ℂ] EuclideanSpace ℂ (G × G × G))
      rw [← unitaryOp_inv_coe, tensorOp_inv, tensorOp_inv, inv_one, pauliX_inv, star_char_eq_inv,
        map_inv, inv_inv]
  exact ⟨hidem,
    (ContinuousLinearMap.IsIdempotentElem.isSelfAdjoint_iff_isStarNormal hidem).mp hsymm⟩

/-- Orthogonal projector onto the $q$-eigenspace of the single-qudit $Z$ measurement on wire 2. -/
public noncomputable def projZ2 {G : Type*} [Fintype G] [DecidableEq G] (q : G) :
    EuclideanSpace ℂ (G × G × G) →L[ℂ] EuclideanSpace ℂ (G × G × G) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ψ ↦ WithLp.toLp 2 (fun t ↦ if t.2.1 = q then ψ.ofLp t else 0)
      map_add' := fun ψ₁ ψ₂ ↦ by
        ext t
        simp only [PiLp.add_apply]
        split_ifs <;> simp
      map_smul' := fun c ψ ↦ by
        ext t
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }

@[simp]
public theorem projZ2_apply_ofLp {G : Type*} [Fintype G] [DecidableEq G]
    (q : G) (ψ : EuclideanSpace ℂ (G × G × G)) (a b c : G) :
    (projZ2 q ψ).ofLp (a, b, c) = if b = q then ψ.ofLp (a, b, c) else 0 := by
  rfl

/-- `projZ2 q` is an orthogonal projection (`IsStarProjection`). -/
public theorem projZ2_isStarProjection {G : Type*} [Fintype G] [DecidableEq G] (q : G) :
    IsStarProjection (projZ2 q) := by
  rw [ContinuousLinearMap.isStarProjection_iff_isIdempotentElem_and_isStarNormal]
  have hidem : IsIdempotentElem (projZ2 q) := by
    apply ContinuousLinearMap.ext
    intro ψ
    ext ⟨a, b, c⟩
    change (projZ2 q (projZ2 q ψ)).ofLp (a, b, c) = (projZ2 q ψ).ofLp (a, b, c)
    simp only [projZ2_apply_ofLp]
    split_ifs <;> rfl
  have hsymm : IsSelfAdjoint (projZ2 q) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff']
    symm
    rw [ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun ⟨a, b, c⟩ _ ↦ ?_
    simp only [projZ2_apply_ofLp]
    by_cases h : b = q <;> simp [h]
  exact ⟨hidem,
    (ContinuousLinearMap.IsIdempotentElem.isSelfAdjoint_iff_isStarNormal hidem).mp hsymm⟩

/-- The measurement-based $\mathrm{C}X$ circuit of Section 4 (`main.tex:408-415`) for measurement
outcomes $(p, \chi, q) \in G \times \widehat{G} \times G$. -/
public noncomputable def cxMeasurementCircuit {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (i : Char G ≃* G) (p : G) (χ : Char G) (q : G) :
    EuclideanSpace ℂ (G × G × G) →L[ℂ] EuclideanSpace ℂ (G × G × G) :=
  ((tensorOp (pauliZ χ) (tensorOp (pauliX q⁻¹) (pauliX (p * q⁻¹))) :
      UnitaryOp (G × G × G)) :
      EuclideanSpace ℂ (G × G × G) →L[ℂ] EuclideanSpace ℂ (G × G × G)) ∘L
    projZ2 q ∘L projXX χ ∘L projZZ p ∘L
    ((tensorOp (1 : UnitaryOp G) (tensorOp (fourierGate i) (1 : UnitaryOp G)) :
        UnitaryOp (G × G × G)) :
      EuclideanSpace ℂ (G × G × G) →L[ℂ] EuclideanSpace ℂ (G × G × G))

/-- Section 4 Proposition (`main.tex:404-424`), basis-vector form: on $\ket{g}\ket{1}\ket{h}$,
the circuit produces $\overline{\chi(qp^{-1})} \ket{g}\ket{1}\ket{gh}$ (scaled by $|G|^{-3/2}$
from the three unnormalized projective measurements). -/
public theorem cx_measurement_circuit_ket {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (i : Char G ≃* G) (p : G) (χ : Char G) (q g h : G) :
    cxMeasurementCircuit i p χ q (ket (g, (1 : G), h)) =
      (((Real.sqrt (Fintype.card G) : ℝ) : ℂ)⁻¹ * ((Fintype.card G : ℂ))⁻¹ *
        star (χ (q * p⁻¹) : ℂ)) • ket (g, (1 : G), g * h) := by
  have h1 :
      projZZ p (((tensorOp (1 : UnitaryOp G) (tensorOp (fourierGate i) (1 : UnitaryOp G)) :
          UnitaryOp (G × G × G)) :
        EuclideanSpace ℂ (G × G × G) →L[ℂ] EuclideanSpace ℂ (G × G × G))
        (ket (g, (1 : G), h))) =
      ((Real.sqrt (Fintype.card G) : ℝ) : ℂ)⁻¹ • ket (g, p * g⁻¹, h) := by
    ext ⟨a, b, c⟩
    rw [projZZ_apply_ofLp, tensorOp_ket, unitaryOp_one_apply, tensorOp_ket, unitaryOp_one_apply,
      fourierGate_ket]
    simp only [PiLp.smul_apply, smul_eq_mul, prodState_apply, ket_apply]
    have hsum : (∑ η : Char G, star (η (1 : G) : ℂ) • ket (i η)).ofLp b = 1 := by
      simp only [map_one, Units.val_one, star_one, one_smul]
      have : (∑ η : Char G, ket (i η)).ofLp b = ∑ η : Char G, (ket (i η)).ofLp b := by simp
      rw [this, Finset.sum_eq_single (i.symm b)]
      · simp [ket_apply]
      · intro η _ hη
        have hne : b ≠ i η := fun heq ↦ hη (by rw [heq, MulEquiv.symm_apply_apply])
        simp [ket_apply, hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hsum, mul_one]
    by_cases hga : a = g
    · subst hga
      by_cases hch : c = h
      · subst hch
        by_cases hbp : a * b = p
        · have hb : b = p * a⁻¹ := by rw [← hbp, mul_comm a b, mul_inv_cancel_right]
          simp [hb]
        · have hb : b ≠ p * a⁻¹ := fun heq ↦ hbp (by rw [heq, mul_comm p a⁻¹, mul_inv_cancel_left])
          simp [hbp, hb]
      · have hne : (a, b, c) ≠ (a, p * a⁻¹, h) := fun h0 ↦
          hch (Prod.mk.inj (Prod.mk.inj h0).2).2
        simp [hch, hne]
    · have hne : (a, b, c) ≠ (g, p * g⁻¹, h) := fun h0 ↦ hga (Prod.mk.inj h0).1
      simp [hga, hne]
  have h2 :
      projZ2 q (projXX χ (ket (g, p * g⁻¹, h))) =
        ((Fintype.card G : ℂ))⁻¹ • star (χ (q * p⁻¹ * g) : ℂ) •
          ket (g, q, q * p⁻¹ * g * h) := by
    rw [projXX_ket, map_smul, map_sum]
    congr 1
    ext ⟨a, b, c⟩
    have hsum_ofLp :
        (∑ k : G, projZ2 q (star (χ k : ℂ) • ket (g, k * (p * g⁻¹), k * h))).ofLp (a, b, c) =
        ∑ k : G, star (χ k : ℂ) * (if k * (p * g⁻¹) = q then (ket (g, k * (p * g⁻¹), k * h)).ofLp
          (a, b, c) else 0) := by
      simp only [map_smul]
      have : (∑ k : G, star (χ k : ℂ) • projZ2 q (ket (g, k * (p * g⁻¹), k * h))).ofLp (a, b, c) =
          ∑ k : G, star (χ k : ℂ) * (projZ2 q (ket (g, k * (p * g⁻¹), k * h))).ofLp (a, b, c) := by
        simp
      rw [this]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [projZ2_apply_ofLp]
      by_cases hcond : b = q
      · subst hcond
        by_cases hk : k * (p * g⁻¹) = b
        · simp [hk]
        · simp [hk, ket_apply, Ne.symm hk]
      · simp only [hcond, ↓reduceIte]
        by_cases hk : k * (p * g⁻¹) = q
        · simp [hk, ket_apply, hcond]
        · simp [hk]
    rw [hsum_ofLp, Finset.sum_eq_single (q * p⁻¹ * g)]
    · have hpg : q * p⁻¹ * g * (p * g⁻¹) = q := by
        calc q * p⁻¹ * g * (p * g⁻¹) = q * (p⁻¹ * p) * (g * g⁻¹) := by ac_rfl
          _ = q := by simp
      simp [hpg, PiLp.smul_apply, smul_eq_mul]
    · intro k _ hk
      have hne : k * (p * g⁻¹) ≠ q := by
        intro heq
        apply hk
        calc k = k * (p * g⁻¹) * (p⁻¹ * g) := by
              calc k = k * (p * p⁻¹) * (g⁻¹ * g) := by simp
                _ = k * (p * g⁻¹) * (p⁻¹ * g) := by ac_rfl
          _ = q * p⁻¹ * g := by rw [heq]; ac_rfl
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp only [cxMeasurementCircuit, ContinuousLinearMap.comp_apply]
  rw [h1, map_smul, map_smul, map_smul, h2, map_smul, map_smul]
  rw [tensorOp_ket, pauliZ_ket, tensorOp_ket, pauliX_ket, pauliX_ket, inv_mul_cancel]
  have hprod_mul : p * q⁻¹ * (q * p⁻¹ * g * h) = g * h := by
    calc p * q⁻¹ * (q * p⁻¹ * g * h) = (p * p⁻¹) * (q⁻¹ * q) * (g * h) := by ac_rfl
      _ = g * h := by simp
  rw [hprod_mul, prodState_ket, prodState_smul_left, prodState_ket, smul_smul, smul_smul,
    smul_smul]
  congr 1
  have hphase : star (χ (q * p⁻¹ * g) : ℂ) * (χ g : ℂ) = star (χ (q * p⁻¹) : ℂ) := by
    rw [map_mul, Units.val_mul, star_mul, star_char_eq_inv, mul_right_comm, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, one_mul]
  rw [mul_assoc, mul_assoc, hphase]
  ring

/-- Section 4 Proposition (`main.tex:404-424`), general input state form: for every input state
$\psi \in \mathbb{C}[G \times G]$ with ancilla initialized in $\ket{1}$, every measurement
outcome $(p, \chi, q)$ produces $(\mathrm{C}X\,\psi) \otimes \ket{1}$ up to the input-independent
global phase $\overline{\chi(qp^{-1})}$ with probability $\|\psi\|^2 / |G|^3$. -/
public theorem cx_measurement_circuit_general {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (i : Char G ≃* G) (p : G) (χ : Char G) (q : G) (ψ : EuclideanSpace ℂ (G × G)) :
    let embed : EuclideanSpace ℂ (G × G) → EuclideanSpace ℂ (G × G × G) :=
      fun φ ↦ ∑ x : G × G, φ.ofLp x • ket (x.1, (1 : G), x.2)
    cxMeasurementCircuit i p χ q (embed ψ) =
      (((Real.sqrt (Fintype.card G) : ℝ) : ℂ)⁻¹ * ((Fintype.card G : ℂ))⁻¹ *
        star (χ (q * p⁻¹) : ℂ)) •
        embed ((cxGate G : EuclideanSpace ℂ (G × G) →L[ℂ] EuclideanSpace ℂ (G × G)) ψ) := by
  intro embed
  simp only [embed, map_sum, map_smul, cx_measurement_circuit_ket]
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (cxAut G).toEquiv _ _ fun ⟨g, h⟩ ↦ ?_
  rw [smul_smul, mul_comm, ← smul_smul]
  have hcoeff : (((cxGate G : UnitaryOp (G × G)) :
      EuclideanSpace ℂ (G × G) →L[ℂ] EuclideanSpace ℂ (G × G)) ψ).ofLp (g, g * h) =
      ψ.ofLp (g, h) := by
    have h1 : (((cxGate G : UnitaryOp (G × G)) :
        EuclideanSpace ℂ (G × G) →L[ℂ] EuclideanSpace ℂ (G × G)) ψ).ofLp (g, g * h) =
        (((autGate (cxAut G) : UnitaryOp (G × G)) :
          EuclideanSpace ℂ (G × G) →L[ℂ] EuclideanSpace ℂ (G × G)) ψ).ofLp (g, g * h) := by
      have hcg : cxGate G = autGate (cxAut G) := by
        apply unitaryOp_ext_ket; rintro ⟨a, b⟩; simp
      rw [hcg]
    rw [h1, autGate_apply_ofLp, cxAut_symm_apply, inv_mul_cancel_left]
  congr 1
  simp [cxAut_apply, hcoeff]

/-! ### Section 5 Proposition `magic-states` (`main.tex:431-448`) -/

/-- The magic state $|M_\xi\rangle = |G|^{-1/2} \sum_{g \in G} \xi(g)\ket{g}$ associated to
$\xi : G \to U(1)$. -/
public noncomputable def magicState {G : Type*} [Fintype G] [DecidableEq G]
    (ξ : G → Circle) : EuclideanSpace ℂ G :=
  ((Real.sqrt (Fintype.card G) : ℝ) : ℂ)⁻¹ • ∑ g : G, (ξ g : ℂ) • ket g

/-- Every magic state `magicState ξ` is a unit vector when `G` is nonempty. -/
public theorem norm_magicState {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    (ξ : G → Circle) : ‖magicState ξ‖ = 1 := by
  have hpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  rw [magicState, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    EuclideanSpace.norm_eq]
  have hsum : ∑ g : G, ‖(∑ h : G, (ξ h : ℂ) • ket h).ofLp g‖ ^ 2 = (Fintype.card G : ℝ) := by
    have hcoord : ∀ g : G, (∑ h : G, (ξ h : ℂ) • ket h).ofLp g = (ξ g : ℂ) := by
      intro g
      have : (∑ h : G, (ξ h : ℂ) • ket h).ofLp g = ∑ h : G, (ξ h : ℂ) * (ket h).ofLp g := by
        simp
      rw [this, Finset.sum_eq_single g]
      · simp [ket_apply]
      · intro h _ hh; simp [ket_apply, Ne.symm hh]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp_rw [hcoord, Circle.norm_coe, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one]
  rw [hsum, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hpos)]

/-- The discrete derivative $b_\xi(k, g) = \xi(kg)/(\xi(k)\xi(g)) \in U(1)$ for any
$\xi : G \to U(1)$. -/
public noncomputable def phaseBichar {G : Type*} [CommGroup G]
    (ξ : G → Circle) (k g : G) : Circle :=
  ξ (k * g) * (ξ k * ξ g)⁻¹

@[simp]
public theorem phaseBichar_apply {G : Type*} [CommGroup G]
    (ξ : G → Circle) (k g : G) :
    phaseBichar ξ k g = ξ (k * g) * (ξ k * ξ g)⁻¹ := by
  rfl

/-- Orthogonal projector onto the computational basis outcome $k \in G$ on the second wire of
$\mathbb{C}[G \times G]$. -/
public noncomputable def projZRight {G : Type*} [Fintype G] [DecidableEq G] (k : G) :
    EuclideanSpace ℂ (G × G) →L[ℂ] EuclideanSpace ℂ (G × G) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ψ ↦ WithLp.toLp 2 (fun p ↦ if p.2 = k then ψ.ofLp p else 0)
      map_add' := fun ψ₁ ψ₂ ↦ by
        ext p
        simp only [PiLp.add_apply]
        split_ifs <;> simp
      map_smul' := fun c ψ ↦ by
        ext p
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }

@[simp]
public theorem projZRight_apply_ofLp {G : Type*} [Fintype G] [DecidableEq G]
    (k : G) (ψ : EuclideanSpace ℂ (G × G)) (a b : G) :
    (projZRight k ψ).ofLp (a, b) = if b = k then ψ.ofLp (a, b) else 0 := by
  rfl

/-- `projZRight k` is an orthogonal projection (`IsStarProjection`). -/
public theorem projZRight_isStarProjection {G : Type*} [Fintype G] [DecidableEq G] (k : G) :
    IsStarProjection (projZRight k) := by
  rw [ContinuousLinearMap.isStarProjection_iff_isIdempotentElem_and_isStarNormal]
  have hidem : IsIdempotentElem (projZRight k) := by
    apply ContinuousLinearMap.ext
    intro ψ
    ext ⟨a, b⟩
    change (projZRight k (projZRight k ψ)).ofLp (a, b) = (projZRight k ψ).ofLp (a, b)
    simp only [projZRight_apply_ofLp]
    split_ifs <;> rfl
  have hsymm : IsSelfAdjoint (projZRight k) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff']
    symm
    rw [ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun ⟨a, b⟩ _ ↦ ?_
    simp only [projZRight_apply_ofLp]
    by_cases h : b = k <;> simp [h]
  exact ⟨hidem,
    (ContinuousLinearMap.IsIdempotentElem.isSelfAdjoint_iff_isStarNormal hidem).mp hsymm⟩

/-- The magic state injection circuit of Proposition `magic-states` (`main.tex:433-441`) for
measurement outcome $k \in G$. -/
public noncomputable def magicStateCircuit {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (ξ : G → Circle) (k : G) :
    EuclideanSpace ℂ (G × G) →L[ℂ] EuclideanSpace ℂ (G × G) :=
  ((tensorOp (diagPhaseGate fun g ↦ (phaseBichar ξ k g)⁻¹) (1 : UnitaryOp G) :
      UnitaryOp (G × G)) :
      EuclideanSpace ℂ (G × G) →L[ℂ] EuclideanSpace ℂ (G × G)) ∘L
    projZRight k ∘L
    (((cxGate G)⁻¹ : UnitaryOp (G × G)) :
      EuclideanSpace ℂ (G × G) →L[ℂ] EuclideanSpace ℂ (G × G))

/-- Proposition `magic-states` (`main.tex:431-448`), basis-vector form: on
$\ket{g} \otimes |M_\xi\rangle$, measuring $k$ and applying $S_{\overline{b_\xi(k, -)}}$ yields
$\xi(k) (S_\xi \ket{g}) \otimes \ket{k}$ (scaled by $|G|^{-1/2}$ from the unnormalized
projection). -/
public theorem magic_state_injection_ket {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (ξ : G → Circle) (k g : G) :
    magicStateCircuit ξ k (prodState (ket g) (magicState ξ)) =
      (((Real.sqrt (Fintype.card G) : ℝ) : ℂ)⁻¹ * (ξ k : ℂ)) •
        prodState ((diagPhaseGate ξ : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) (ket g))
          (ket k) := by
  have hsr : ∀ (c : ℂ) (u v : EuclideanSpace ℂ G), prodState u (c • v) = c • prodState u v :=
    fun c u v ↦ by ext ⟨x, y⟩; simp [prodState_apply]; ring
  have hadd_r : ∀ (u : EuclideanSpace ℂ G) (s : Finset G) (f : G → EuclideanSpace ℂ G),
      prodState u (∑ h ∈ s, f h) = ∑ h ∈ s, prodState u (f h) := by
    intro u s f
    induction s using Finset.induction with
    | empty => ext ⟨x, y⟩; simp [prodState_apply]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      ext ⟨x, y⟩; simp [prodState_apply, mul_add, Finset.mul_sum]
  have hstep1 :
      projZRight k
        ((((cxGate G)⁻¹ : UnitaryOp (G × G)) :
          EuclideanSpace ℂ (G × G) →L[ℂ] EuclideanSpace ℂ (G × G))
          (prodState (ket g) (magicState ξ))) =
      (((Real.sqrt (Fintype.card G) : ℝ) : ℂ)⁻¹ * (ξ (g * k) : ℂ)) • ket (g, k) := by
    rw [magicState, hsr, hadd_r, map_smul, map_sum, map_smul, map_sum]
    rw [Finset.sum_eq_single (g * k)]
    · rw [hsr, prodState_ket, map_smul, cxGate_inv_ket, inv_mul_cancel_left, map_smul, smul_smul]
      congr 1
      ext ⟨a, b⟩
      rw [projZRight_apply_ofLp, ket_apply]
      by_cases hbk : b = k
      · simp [hbk]
      · simp [hbk]
    · intro h _ hh
      rw [hsr, prodState_ket, map_smul, cxGate_inv_ket, map_smul]
      have hne : g⁻¹ * h ≠ k := fun heq ↦ hh (by rw [← heq]; group)
      have hzero : projZRight k (ket (g, g⁻¹ * h)) = 0 := by
        ext ⟨a, b⟩
        rw [projZRight_apply_ofLp, ket_apply]
        by_cases hbk : b = k
        · subst hbk; simp [Ne.symm hne]
        · simp [hbk]
      rw [hzero, smul_zero]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp only [magicStateCircuit, ContinuousLinearMap.comp_apply]
  rw [hstep1, map_smul, tensorOp_ket, diagPhaseGate_ket, unitaryOp_one_apply, prodState_smul_left,
    diagPhaseGate_ket, prodState_smul_left, smul_smul, smul_smul]
  congr 1
  have hphase : (ξ (g * k) : ℂ) * (((phaseBichar ξ k g)⁻¹ : Circle) : ℂ) =
      (ξ k : ℂ) * (ξ g : ℂ) := by
    rw [← Circle.coe_mul, ← Circle.coe_mul]
    congr 1
    simp only [phaseBichar, mul_inv, inv_inv, mul_comm g k]
    calc ξ (k * g) * ((ξ (k * g))⁻¹ * (ξ k * ξ g))
        = (ξ (k * g) * (ξ (k * g))⁻¹) * (ξ k * ξ g) := by rw [mul_assoc]
      _ = ξ k * ξ g := by rw [mul_inv_cancel, one_mul]
  calc ((Real.sqrt (Fintype.card G) : ℝ) : ℂ)⁻¹ * (ξ (g * k) : ℂ) *
        (((phaseBichar ξ k g)⁻¹ : Circle) : ℂ)
      = ((Real.sqrt (Fintype.card G) : ℝ) : ℂ)⁻¹ * ((ξ k : ℂ) * (ξ g : ℂ)) := by
        rw [mul_assoc, hphase]
    _ = ((Real.sqrt (Fintype.card G) : ℝ) : ℂ)⁻¹ * (ξ k : ℂ) * (ξ g : ℂ) := by ring

/-- Proposition `magic-states` (`main.tex:431-448`), arbitrary input state form: for every
$\psi \in \mathbb{C}[G]$ and measurement outcome $k \in G$, the circuit implements $S_\xi$ up to
global phase $\xi(k)$ with outcome probability $\|\psi\|^2 / |G|$. -/
public theorem magic_state_injection {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (ξ : G → Circle) (k : G) (ψ : EuclideanSpace ℂ G) :
    magicStateCircuit ξ k (prodState ψ (magicState ξ)) =
      (((Real.sqrt (Fintype.card G) : ℝ) : ℂ)⁻¹ * (ξ k : ℂ)) •
        prodState ((diagPhaseGate ξ : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) ψ)
          (ket k) := by
  have hadd_l : ∀ (s : Finset G) (f : G → EuclideanSpace ℂ G) (v : EuclideanSpace ℂ G),
      prodState (∑ g ∈ s, f g) v = ∑ g ∈ s, prodState (f g) v := by
    intro s f v
    induction s using Finset.induction with
    | empty => ext ⟨x, y⟩; simp [prodState_apply]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, prodState_add_left, ih]
  rw [← sum_smul_ket ψ, hadd_l, map_sum, map_sum, hadd_l, Finset.smul_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [prodState_smul_left, map_smul, magic_state_injection_ket, map_smul, prodState_smul_left,
    smul_comm]

/-- If $b_\xi(k, -)$ is a quadratic form, the correction gate $S_{\overline{b_\xi(k, -)}}$ in
Proposition `magic-states` is a Clifford gate. -/
public theorem magic_state_correction_mem_cliffordGroup {G : Type*} [CommGroup G] [Fintype G]
    (ξ : G → Circle) (k : G)
    (hquad : ∃ η : QuadraticFormG G, ∀ g : G, (η g : ℂ) = (phaseBichar ξ k g : ℂ)) :
    diagPhaseGate (fun g ↦ (phaseBichar ξ k g)⁻¹) ∈ cliffordGroup G := by
  obtain ⟨η, hη⟩ := hquad
  have heq : diagPhaseGate (fun g ↦ (phaseBichar ξ k g)⁻¹) = quadPhaseGate η⁻¹ := by
    apply unitaryOp_ext_ofLp
    intro ψ g
    simp only [diagPhaseGate_apply_ofLp, quadPhaseGate_apply_ofLp, QuadraticFormG.inv_apply]
    congr 1
    have h1 := congrArg Inv.inv (hη g)
    simpa [Circle.coe_inv_eq_conj, Units.val_inv_eq_inv_val] using h1.symm
  rw [heq]
  exact quadPhaseGate_mem_cliffordGroup η⁻¹

/-! ### Section 6 Theorem `fourier-decomposition` (`main.tex:468-515`) -/

/-- The normalized quadratic Gauss sum $\tau(\xi) = |G|^{-1/2} \sum_{h \in G} \xi(h)$. -/
public noncomputable def gaussSum {G : Type*} [CommGroup G] [Fintype G]
    (ξ : QuadraticFormG G) : ℂ :=
  ((Real.sqrt (Fintype.card G) : ℝ) : ℂ)⁻¹ * ∑ h : G, (ξ h : ℂ)

/-- Theorem `fourier-decomposition` (1) (`main.tex:471, 489-514`):
$(\mathcal{F}_{i_\xi} S_\xi)^3 = \tau(\xi) I$ as linear operators on $\mathbb{C}[G]$. -/
public theorem fourier_quadPhase_cube_apply {G : Type*} [CommGroup G] [Fintype G]
    (ξ : QuadraticFormG G) (hξ : ξ.IsNonDegenerate) (ψ : EuclideanSpace ℂ G) :
    ((((fourierGate (dualIsoOfQuad ξ hξ) * quadPhaseGate ξ) ^ 3 : UnitaryOp G) :
      EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) ψ) =
      gaussSum ξ • ψ := by
  classical
  let i := dualIsoOfQuad ξ hξ
  let c : ℂ := ((Real.sqrt (Fintype.card G) : ℝ) : ℂ)⁻¹
  have hpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hc_sq : c * c = ((Fintype.card G : ℂ))⁻¹ := by
    simp only [c, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le,
      Complex.ofReal_natCast]
  have hcard_ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsymm : IsSymmetricDualIso i := isSymmetricDualIso_dualIsoOfQuad ξ hξ
  have hket : ∀ g : G,
      (((fourierGate i * quadPhaseGate ξ) ^ 3 : UnitaryOp G) :
        EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) (ket g) =
      gaussSum ξ • ket g := by
    intro g
    have hstep1 :
        (((quadPhaseGate ξ * fourierGate i * quadPhaseGate ξ : UnitaryOp G) :
          EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) (ket g)) =
        c • ∑ h : G, (ξ h : ℂ) • ket (g⁻¹ * h) := by
      simp only [unitaryOp_mul_apply, quadPhaseGate_ket, map_smul, fourierGate_ket, map_sum,
        smul_smul]
      change ((ξ g : ℂ) * c) • _ = _
      rw [mul_comm (ξ g : ℂ) c, ← smul_smul, Finset.smul_sum]
      congr 1
      refine Fintype.sum_equiv (i.toEquiv.trans (Equiv.mulLeft g)) _ _ fun χ ↦ ?_
      rw [smul_smul]
      change ((ξ g : ℂ) * (star (χ g : ℂ) * (ξ (i χ) : ℂ))) • ket (i χ) =
        (ξ (g * i χ) : ℂ) • ket (g⁻¹ * (g * i χ))
      rw [inv_mul_cancel_left]
      congr 1
      rw [quad_mul_dualIsoOfQuad ξ hξ g χ, star_char_eq_inv]
      simp only [Units.val_mul]
      ring
    have hstep2 :
        (((quadPhaseGate ξ * fourierGate i * (quadPhaseGate ξ * fourierGate i * quadPhaseGate ξ) :
          UnitaryOp G) : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) (ket g)) =
        gaussSum ξ • (c • ∑ χ : Char G, (χ g : ℂ) • ket (i χ)) := by
      rw [unitaryOp_mul_apply, hstep1, map_smul, map_sum]
      simp only [unitaryOp_mul_apply, map_smul, fourierGate_ket, map_sum, quadPhaseGate_ket]
      have hexpand :
          c • ∑ h : G, (ξ h : ℂ) • (c • ∑ χ : Char G,
            star (χ (g⁻¹ * h) : ℂ) • ((ξ (i χ) : ℂ) • ket (i χ))) =
          (c * c) • ∑ χ : Char G,
            (∑ h : G, (ξ (h * i χ) : ℂ)) • ((χ g : ℂ) • ket (i χ)) := by
        simp_rw [smul_smul, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun χ _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_smul]
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        congr 1
        have hrel : (ξ (h * i χ) : ℂ) = (ξ h : ℂ) * (ξ (i χ) : ℂ) * star (χ h : ℂ) := by
          rw [quad_mul_dualIsoOfQuad ξ hξ h χ, star_char_eq_inv]
          simp only [Units.val_mul]
          rfl
        have hcg : star (χ (g⁻¹ * h) : ℂ) = (χ g : ℂ) * star (χ h : ℂ) := by
          rw [map_mul, Units.val_mul, star_mul, star_char_eq_inv, star_char_eq_inv, map_inv,
            inv_inv, mul_comm]
        rw [hrel, hcg]
        ring
      rw [hexpand]
      have hshift : ∀ χ : Char G, ∑ h : G, (ξ (h * i χ) : ℂ) = ∑ h : G, (ξ h : ℂ) := by
        intro χ
        exact Fintype.sum_equiv (Equiv.mulRight (i χ)) _ _ fun _ ↦ rfl
      simp_rw [hshift, ← Finset.smul_sum, smul_smul]
      congr 1
      simp only [gaussSum, c]
      ring
    have hstep3 :
        (((fourierGate i : UnitaryOp G) : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G)
          (c • ∑ χ : Char G, (χ g : ℂ) • ket (i χ))) = ket g := by
      rw [map_smul, map_sum]
      simp_rw [map_smul, fourierGate_ket]
      ext k
      have hofLp :
          (c • ∑ χ : Char G, (χ g : ℂ) • (c • ∑ η : Char G,
            star (η (i χ) : ℂ) • ket (i η))).ofLp k =
          (c * c) * ∑ η : Char G,
            (∑ χ : Char G, (χ g : ℂ) * star (η (i χ) : ℂ)) * (ket (i η)).ofLp k := by
        simp only [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
        have : (∑ χ : Char G, (χ g : ℂ) • (c • ∑ η : Char G,
            star (η (i χ) : ℂ) • ket (i η))).ofLp k =
            ∑ χ : Char G, (χ g : ℂ) * (c * ∑ η : Char G,
              star (η (i χ) : ℂ) * (ket (i η)).ofLp k) := by simp
        rw [this, Finset.mul_sum]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun η _ ↦ Finset.sum_congr rfl fun χ _ ↦ by ring
      rw [hofLp, hc_sq]
      have hinner : ∀ η : Char G,
          ∑ χ : Char G, (χ g : ℂ) * star (η (i χ) : ℂ) =
            if g * (i η)⁻¹ = 1 then (Fintype.card G : ℂ) else 0 := by
        intro η
        have hrew : ∑ χ : Char G, (χ g : ℂ) * star (η (i χ) : ℂ) =
            ∑ χ : Char G, (χ (g * (i η)⁻¹) : ℂ) := by
          refine Finset.sum_congr rfl fun χ _ ↦ ?_
          rw [(isSymmetricDualIso_iff i).mp hsymm χ η, star_char_eq_inv, map_mul, map_inv,
            Units.val_mul]
        rw [hrew, sum_char_eq_ite]
      simp_rw [hinner]
      rw [Finset.sum_eq_single (i.symm g)]
      · simp [hcard_ne]
      · intro η _ hη
        have hne : g * (i η)⁻¹ ≠ 1 := fun h0 ↦ hη (by
          have := mul_inv_eq_one.mp h0
          rw [this, MulEquiv.symm_apply_apply])
        simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hpow3 : (fourierGate i * quadPhaseGate ξ) ^ 3 =
        fourierGate i *
          (quadPhaseGate ξ * fourierGate i *
            (quadPhaseGate ξ * fourierGate i * quadPhaseGate ξ)) := by
      rw [pow_succ, pow_succ, pow_one]
      simp only [mul_assoc]
    rw [hpow3, unitaryOp_mul_apply, hstep2, map_smul, hstep3]
  rw [← sum_smul_ket ψ, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [map_smul, hket g, smul_comm]

/-- The normalized Gauss sum of a non-degenerate quadratic form has unit modulus. -/
public theorem norm_gaussSum {G : Type*} [CommGroup G] [Fintype G]
    (ξ : QuadraticFormG G) (hξ : ξ.IsNonDegenerate) : ‖gaussSum ξ‖ = 1 := by
  classical
  have h1 := Unitary.norm_map ((fourierGate (dualIsoOfQuad ξ hξ) * quadPhaseGate ξ) ^ 3)
    (ket (1 : G))
  rw [fourier_quadPhase_cube_apply ξ hξ, norm_smul, norm_ket, mul_one] at h1
  exact h1

/-- The normalized Gauss sum of a non-degenerate quadratic form as an element of `Circle`. -/
public noncomputable def gaussSumCircle {G : Type*} [CommGroup G] [Fintype G]
    (ξ : QuadraticFormG G) (hξ : ξ.IsNonDegenerate) : Circle :=
  ⟨gaussSum ξ, by
    change gaussSum ξ ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm]
    exact norm_gaussSum ξ hξ⟩

/-- Theorem `fourier-decomposition` (1) (`main.tex:471`):
$(\mathcal{F}_{i_\xi} S_\xi)^3 = I$ up to the global phase $\tau(\xi) \in U(1)$. -/
public theorem fourier_quadPhase_cube {G : Type*} [CommGroup G] [Fintype G]
    (ξ : QuadraticFormG G) (hξ : ξ.IsNonDegenerate) :
    (fourierGate (dualIsoOfQuad ξ hξ) * quadPhaseGate ξ) ^ 3 =
      phaseOp (gaussSumCircle ξ hξ) := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro ψ
  rw [fourier_quadPhase_cube_apply ξ hξ, phaseOp_apply]
  rfl

/-- General formula for the square of any Fourier transform $\mathcal{F}_i$:
$\mathcal{F}_i^2 = A_{i \circ (i^*)^{-1} \circ (-)^{-1}}$. -/
public theorem fourierGate_sq {G : Type*} [CommGroup G] [Fintype G] (i : Char G ≃* G) :
    fourierGate i ^ 2 =
      autGate ((MulEquiv.inv G).trans ((adjointDualIso i).symm.trans i)) := by
  classical
  let c : ℂ := ((Real.sqrt (Fintype.card G) : ℝ) : ℂ)⁻¹
  have hpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hc_sq : c * c = ((Fintype.card G : ℂ))⁻¹ := by
    simp only [c, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le,
      Complex.ofReal_natCast]
  have hcard_ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply unitaryOp_ext_ket
  intro g
  rw [sq, unitaryOp_mul_apply, fourierGate_ket, map_smul, map_sum, autGate_ket]
  simp_rw [map_smul, fourierGate_ket]
  ext k
  have hofLp :
      (c • ∑ χ : Char G, star (χ g : ℂ) • (c • ∑ η : Char G,
        star (η (i χ) : ℂ) • ket (i η))).ofLp k =
      (c * c) * ∑ η : Char G,
        (∑ χ : Char G, star (χ g : ℂ) * star (η (i χ) : ℂ)) * (ket (i η)).ofLp k := by
    simp only [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    have : (∑ χ : Char G, star (χ g : ℂ) • (c • ∑ η : Char G,
        star (η (i χ) : ℂ) • ket (i η))).ofLp k =
        ∑ χ : Char G, star (χ g : ℂ) * (c * ∑ η : Char G,
          star (η (i χ) : ℂ) * (ket (i η)).ofLp k) := by simp
    rw [this, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun η _ ↦ Finset.sum_congr rfl fun χ _ ↦ by ring
  rw [hofLp, hc_sq]
  have hinner : ∀ η : Char G,
      ∑ χ : Char G, star (χ g : ℂ) * star (η (i χ) : ℂ) =
        if (g * adjointDualIso i η)⁻¹ = 1 then (Fintype.card G : ℂ) else 0 := by
    intro η
    have hrew : ∑ χ : Char G, star (χ g : ℂ) * star (η (i χ) : ℂ) =
        ∑ χ : Char G, (χ (g * adjointDualIso i η)⁻¹ : ℂ) := by
      refine Finset.sum_congr rfl fun χ _ ↦ ?_
      rw [← apply_adjointDualIso i η χ, star_char_eq_inv, star_char_eq_inv, map_inv, map_mul,
        mul_inv, Units.val_mul]
    rw [hrew, sum_char_eq_ite]
  simp_rw [hinner]
  rw [Finset.sum_eq_single ((adjointDualIso i).symm g⁻¹)]
  · simp [hcard_ne]
  · intro η _ hη
    have hne : (g * adjointDualIso i η)⁻¹ ≠ 1 := by
      intro h0
      have h1 : g * adjointDualIso i η = 1 := inv_eq_one.mp h0
      have h2 : adjointDualIso i η = g⁻¹ := eq_inv_of_mul_eq_one_right h1
      exact hη (by rw [← h2, MulEquiv.symm_apply_apply])
    simp only [hne, ↓reduceIte, zero_mul]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- If $i : \widehat{G} \xrightarrow{\sim} G$ is symmetric, then
$\mathcal{F}_i^2 = A_{(-)^{-1}}$. -/
public theorem fourierGate_sq_of_isSymmetric {G : Type*} [CommGroup G] [Fintype G]
    (i : Char G ≃* G) (hi : IsSymmetricDualIso i) :
    fourierGate i ^ 2 = autGate (MulEquiv.inv G) := by
  rw [fourierGate_sq, (adjointDualIso_eq_self_iff i).mpr hi]
  congr 1
  ext g
  simp

/-- Theorem `fourier-decomposition` (2) (`main.tex:473`):
$\mathcal{F}_{i_\xi}^2 = A_{(-)^{-1}}$. -/
public theorem fourier_dualIsoOfQuad_sq {G : Type*} [CommGroup G] [Fintype G]
    (ξ : QuadraticFormG G) (hξ : ξ.IsNonDegenerate) :
    fourierGate (dualIsoOfQuad ξ hξ) ^ 2 = autGate (MulEquiv.inv G) :=
  fourierGate_sq_of_isSymmetric _ (isSymmetricDualIso_dualIsoOfQuad ξ hξ)

/-- For a symmetric dual isomorphism $i$, $\mathcal{F}_i^{-1} = \mathcal{F}_{\overline{i}}$ where
$\overline{i}(\chi) = i(\chi^{-1})$. -/
public theorem fourierGate_inv_eq_of_isSymmetric {G : Type*} [CommGroup G] [Fintype G]
    (i : Char G ≃* G) (hi : IsSymmetricDualIso i) :
    (fourierGate i)⁻¹ = fourierGate ((MulEquiv.inv (Char G)).trans i) := by
  classical
  apply unitaryOp_ext_ket
  intro g
  rw [fourierGate_inv_ket, fourierGate_ket, (adjointDualIso_eq_self_iff i).mpr hi]
  congr 1
  refine Fintype.sum_equiv (Equiv.inv (Char G)) _ _ fun χ ↦ ?_
  change (χ g : ℂ) • ket (i χ) = star (χ⁻¹ g : ℂ) • ket (i χ⁻¹⁻¹)
  rw [inv_inv, star_char_eq_inv, MonoidHom.inv_apply, inv_inv]

/-- Canonical isomorphism $\widehat{G \times H} \simeq \widehat{G} \times \widehat{H}$. -/
public def charProdEquiv (G H : Type*) [CommGroup G] [CommGroup H] :
    Char (G × H) ≃* Char G × Char H where
  toFun χ := (χ.comp (MonoidHom.inl G H), χ.comp (MonoidHom.inr G H))
  invFun p :=
    { toFun := fun gh ↦ p.1 gh.1 * p.2 gh.2
      map_one' := by simp
      map_mul' := fun x y ↦ by simp [map_mul, mul_mul_mul_comm] }
  left_inv χ := by
    ext ⟨g, h⟩
    change (χ (g, 1) * χ (1, h) : ℂ) = (χ (g, h) : ℂ)
    rw [← Units.val_mul, ← map_mul]
    simp
  right_inv p := by
    ext g
    · simp
    · simp
  map_mul' χ₁ χ₂ := by
    ext g
    · simp
    · simp

@[simp]
public theorem charProdEquiv_apply_fst {G H : Type*} [CommGroup G] [CommGroup H]
    (χ : Char (G × H)) (g : G) : (charProdEquiv G H χ).1 g = χ (g, 1) := by
  rfl

@[simp]
public theorem charProdEquiv_apply_snd {G H : Type*} [CommGroup G] [CommGroup H]
    (χ : Char (G × H)) (h : H) : (charProdEquiv G H χ).2 h = χ (1, h) := by
  rfl

@[simp]
public theorem charProdEquiv_symm_apply {G H : Type*} [CommGroup G] [CommGroup H]
    (χG : Char G) (χH : Char H) (g : G) (h : H) :
    (charProdEquiv G H).symm (χG, χH) (g, h) = χG g * χH h := by
  rfl

/-- Product dual isomorphism $i_G \times i_H : \widehat{G \times H} \xrightarrow{\sim} G \times H$
built from $i_G : \widehat{G} \simeq G$ and $i_H : \widehat{H} \simeq H$. -/
public def prodDualIso {G H : Type*} [CommGroup G] [CommGroup H]
    (iG : Char G ≃* G) (iH : Char H ≃* H) : Char (G × H) ≃* G × H :=
  (charProdEquiv G H).trans (MulEquiv.prodCongr iG iH)

/-- The Fourier transform of a product dual isomorphism factors as a tensor product:
$\mathcal{F}_{i_G \times i_H} = \mathcal{F}_{i_G} \otimes \mathcal{F}_{i_H}$. -/
public theorem fourierGate_prodDualIso {G H : Type*} [CommGroup G] [CommGroup H]
    [Fintype G] [Fintype H] (iG : Char G ≃* G) (iH : Char H ≃* H) :
    fourierGate (prodDualIso iG iH) = tensorOp (fourierGate iG) (fourierGate iH) := by
  classical
  apply unitaryOp_ext_ket
  rintro ⟨g, h⟩
  rw [fourierGate_ket, tensorOp_ket, fourierGate_ket, fourierGate_ket]
  ext ⟨a, b⟩
  have hsqrt : Real.sqrt (Fintype.card (G × H)) =
      Real.sqrt (Fintype.card G) * Real.sqrt (Fintype.card H) := by
    rw [Fintype.card_prod, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
  simp only [PiLp.smul_apply, smul_eq_mul, prodState_apply, hsqrt, Complex.ofReal_mul, mul_inv]
  have hsumL : (∑ χ : Char (G × H), star (χ (g, h) : ℂ) • ket (prodDualIso iG iH χ)).ofLp (a, b) =
      star ((iG.symm a g : ℂ) * (iH.symm b h : ℂ)) := by
    have : (∑ χ : Char (G × H), star (χ (g, h) : ℂ) • ket (prodDualIso iG iH χ)).ofLp (a, b) =
        ∑ χ : Char (G × H), star (χ (g, h) : ℂ) * (ket (prodDualIso iG iH χ)).ofLp (a, b) := by
      simp
    rw [this, Finset.sum_eq_single ((prodDualIso iG iH).symm (a, b))]
    · simp only [MulEquiv.apply_symm_apply, ket_apply, ite_true, mul_one]
      rfl
    · intro χ _ hχ
      have hne : (a, b) ≠ prodDualIso iG iH χ :=
        fun heq ↦ hχ (by rw [heq, MulEquiv.symm_apply_apply])
      simp [ket_apply, hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hsumG : (∑ χ : Char G, star (χ g : ℂ) • ket (iG χ)).ofLp a = star (iG.symm a g : ℂ) := by
    have : (∑ χ : Char G, star (χ g : ℂ) • ket (iG χ)).ofLp a =
        ∑ χ : Char G, star (χ g : ℂ) * (ket (iG χ)).ofLp a := by simp
    rw [this, Finset.sum_eq_single (iG.symm a)]
    · simp [ket_apply]
    · intro χ _ hχ
      have hne : a ≠ iG χ := fun heq ↦ hχ (by rw [heq, MulEquiv.symm_apply_apply])
      simp [ket_apply, hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hsumH : (∑ χ : Char H, star (χ h : ℂ) • ket (iH χ)).ofLp b = star (iH.symm b h : ℂ) := by
    have : (∑ χ : Char H, star (χ h : ℂ) • ket (iH χ)).ofLp b =
        ∑ χ : Char H, star (χ h : ℂ) * (ket (iH χ)).ofLp b := by simp
    rw [this, Finset.sum_eq_single (iH.symm b)]
    · simp [ket_apply]
    · intro χ _ hχ
      have hne : b ≠ iH χ := fun heq ↦ hχ (by rw [heq, MulEquiv.symm_apply_apply])
      simp [ket_apply, hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hsumL, hsumG, hsumH, star_mul]
  ring

/-- General form of Theorem `fourier-decomposition` (3) (`main.tex:475-486`): for arbitrary
$i : \widehat{H} \xrightarrow{\sim} H$, the split-subgroup circuit produces
$\mathcal{F}_{\overline{i_\xi}} \otimes A_{i \circ (i^*)^{-1}}$ up to global phase $\tau(\xi)$. -/
public theorem fourier_split_subgroup_general {G H : Type*} [CommGroup G] [CommGroup H]
    [Fintype G] [Fintype H]
    (ξ : QuadraticFormG G) (hξ : ξ.IsNonDegenerate) (i : Char H ≃* H) :
    tensorOp (quadPhaseGate ξ) (autGate (MulEquiv.inv H)) *
      fourierGate (prodDualIso (dualIsoOfQuad ξ hξ) i) *
      tensorOp (quadPhaseGate ξ) 1 *
      fourierGate (prodDualIso (dualIsoOfQuad ξ hξ) i) *
      tensorOp (quadPhaseGate ξ) 1 =
    phaseOp (gaussSumCircle ξ hξ) *
      tensorOp (fourierGate ((MulEquiv.inv (Char G)).trans (dualIsoOfQuad ξ hξ)))
        (autGate ((adjointDualIso i).symm.trans i)) := by
  let iξ := dualIsoOfQuad ξ hξ
  rw [fourierGate_prodDualIso]
  simp only [tensorOp_mul, mul_one]
  have htop : quadPhaseGate ξ * fourierGate iξ * quadPhaseGate ξ * fourierGate iξ *
      quadPhaseGate ξ =
      phaseOp (gaussSumCircle ξ hξ) * fourierGate ((MulEquiv.inv (Char G)).trans iξ) := by
    have hcube := fourier_quadPhase_cube ξ hξ
    have hcube' : fourierGate iξ *
        (quadPhaseGate ξ * fourierGate iξ * quadPhaseGate ξ * fourierGate iξ *
          quadPhaseGate ξ) = phaseOp (gaussSumCircle ξ hξ) := by
      simpa [pow_succ, pow_one, mul_assoc] using hcube
    have hleft := congrArg ((fourierGate iξ)⁻¹ * ·) hcube'
    rw [inv_mul_cancel_left] at hleft
    rw [hleft, ← phaseOp_comm (gaussSumCircle ξ hξ) (fourierGate iξ)⁻¹,
      fourierGate_inv_eq_of_isSymmetric iξ (isSymmetricDualIso_dualIsoOfQuad ξ hξ)]
  have hbot : autGate (MulEquiv.inv H) * fourierGate i * fourierGate i =
      autGate ((adjointDualIso i).symm.trans i) := by
    rw [mul_assoc, ← sq, fourierGate_sq, autGate_trans]
    congr 1
    ext h
    simp
  rw [htop, hbot]
  have hphase_tensor :
      tensorOp (phaseOp (gaussSumCircle ξ hξ) * fourierGate ((MulEquiv.inv (Char G)).trans iξ))
        (autGate ((adjointDualIso i).symm.trans i)) =
      phaseOp (gaussSumCircle ξ hξ) *
        tensorOp (fourierGate ((MulEquiv.inv (Char G)).trans iξ))
          (autGate ((adjointDualIso i).symm.trans i)) := by
    classical
    apply unitaryOp_ext_ket
    rintro ⟨g, h⟩
    simp [prodState_smul_left]
  exact hphase_tensor

/-- Repaired Theorem `fourier-decomposition` (3) (`main.tex:475-486`): when
$i : \widehat{H} \xrightarrow{\sim} H$ is symmetric, the split-subgroup circuit implements
$\mathcal{F}_{\overline{i_\xi}} \otimes I_H$ up to the global phase $\tau(\xi)$. -/
public theorem fourier_split_subgroup_of_isSymmetric {G H : Type*} [CommGroup G] [CommGroup H]
    [Fintype G] [Fintype H]
    (ξ : QuadraticFormG G) (hξ : ξ.IsNonDegenerate) (i : Char H ≃* H)
    (hi : IsSymmetricDualIso i) :
    tensorOp (quadPhaseGate ξ) (autGate (MulEquiv.inv H)) *
      fourierGate (prodDualIso (dualIsoOfQuad ξ hξ) i) *
      tensorOp (quadPhaseGate ξ) 1 *
      fourierGate (prodDualIso (dualIsoOfQuad ξ hξ) i) *
      tensorOp (quadPhaseGate ξ) 1 =
    phaseOp (gaussSumCircle ξ hξ) *
      tensorOp (fourierGate ((MulEquiv.inv (Char G)).trans (dualIsoOfQuad ξ hξ))) 1 := by
  rw [fourier_split_subgroup_general ξ hξ i, (adjointDualIso_eq_self_iff i).mpr hi,
    MulEquiv.symm_trans_self, autGate_refl]

/-- Counterexample to the literal statement of Theorem `fourier-decomposition` (3)
(`main.tex:475-486`) when $i : \widehat{H} \xrightarrow{\sim} H$ is not assumed symmetric:
for $G = \mathbb{Z}_2$ with the non-degenerate quadratic form $\xi(0)=1, \xi(1)=i$ and
$H = \mathbb{Z}_2 \times \mathbb{Z}_2$ with the non-symmetric dual isomorphism
$(\chi_a, \chi_b) \mapsto (a + b, b)$, no global phase $\omega \in U(1)$ equates the circuit to
$\mathcal{F}_{\overline{i_\xi}} \otimes I_H$. -/
public theorem fourier_split_subgroup_nonsymmetric_counterexample :
    ∃ (ξ : QuadraticFormG (Multiplicative (ZMod 2))) (hξ : ξ.IsNonDegenerate)
      (i : Char (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ≃*
        (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))),
      ∀ ω : Circle,
        tensorOp (quadPhaseGate ξ) (autGate (MulEquiv.inv _)) *
          fourierGate (prodDualIso (dualIsoOfQuad ξ hξ) i) *
          tensorOp (quadPhaseGate ξ) 1 *
          fourierGate (prodDualIso (dualIsoOfQuad ξ hξ) i) *
          tensorOp (quadPhaseGate ξ) 1 ≠
        phaseOp ω *
          tensorOp (fourierGate ((MulEquiv.inv (Char _)).trans (dualIsoOfQuad ξ hξ))) 1 := by
  let g1 : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  have hg1_ne : g1 ≠ 1 := by decide
  have hg1_sq : g1 * g1 = 1 := by decide
  have hZ2 : ∀ g : Multiplicative (ZMod 2), g = 1 ∨ g = g1 := by
    intro g
    have hlt := ZMod.val_lt (Multiplicative.toAdd g)
    have hv : (Multiplicative.toAdd g).val = 0 ∨ (Multiplicative.toAdd g).val = 1 := by omega
    rcases hv with h0 | h1
    · left
      exact Multiplicative.toAdd.injective
        (by rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd g), h0]; rfl)
    · right
      exact Multiplicative.toAdd.injective
        (by rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd g), h1]; rfl)
  let uI : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
  let uNeg1 : ℂˣ := Units.mk0 (-1 : ℂ) (by norm_num)
  have huI_sq : uI * uI = uNeg1 := by apply Units.ext; simp [uI, uNeg1]
  have huNeg1_sq : uNeg1 * uNeg1 = 1 := by apply Units.ext; simp [uNeg1]
  have huNeg1_ne : uNeg1 ≠ 1 := by
    intro h; have h1 := congrArg Units.val h; norm_num [uNeg1] at h1
  let ξ : QuadraticFormG (Multiplicative (ZMod 2)) :=
    { toFun := fun g ↦ if g = 1 then 1 else uI
      bichar_mul_left' := fun g₁ g₂ h ↦ by
        rcases hZ2 g₁ with rfl | rfl <;> rcases hZ2 g₂ with rfl | rfl <;>
          rcases hZ2 h with rfl | rfl <;>
          simp [hg1_ne, hg1_sq, uI, Units.ext_iff] }
  have hξ : ξ.IsNonDegenerate := by
    rw [QuadraticFormG.isNonDegenerate_iff]
    have hinj : Function.Injective ξ.bichar.toHom := by
      intro x y hxy
      rcases hZ2 x with rfl | rfl <;> rcases hZ2 y with rfl | rfl
      · rfl
      · exfalso
        have hev := congrArg (fun φ : Char (Multiplicative (ZMod 2)) ↦ (φ g1 : ℂ)) hxy
        have hξg1 : (ξ g1 : ℂ) = Complex.I := by
          change ((if g1 = 1 then (1 : ℂˣ) else uI) : ℂ) = Complex.I
          simp [hg1_ne, uI]
        simp only [SymBichar.toHom_apply, QuadraticFormG.bichar_apply,
          one_mul, QuadraticFormG.map_one, hg1_sq, Units.val_mul,
          Units.val_inv_eq_inv_val, mul_inv, hξg1] at hev
        norm_num at hev
      · exfalso
        have hev := congrArg (fun φ : Char (Multiplicative (ZMod 2)) ↦ (φ g1 : ℂ)) hxy
        have hξg1 : (ξ g1 : ℂ) = Complex.I := by
          change ((if g1 = 1 then (1 : ℂˣ) else uI) : ℂ) = Complex.I
          simp [hg1_ne, uI]
        simp only [SymBichar.toHom_apply, QuadraticFormG.bichar_apply,
          one_mul, QuadraticFormG.map_one, hg1_sq, Units.val_mul,
          Units.val_inv_eq_inv_val, mul_inv, hξg1] at hev
        norm_num at hev
      · rfl
    have hcard : Fintype.card (Multiplicative (ZMod 2)) =
        Fintype.card (Char (Multiplicative (ZMod 2))) := (card_char_eq).symm
    exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩
  let sgnChar : Char (Multiplicative (ZMod 2)) :=
    { toFun := fun g ↦ if g = 1 then 1 else uNeg1
      map_one' := by simp
      map_mul' := fun g₁ g₂ ↦ by
        rcases hZ2 g₁ with rfl | rfl <;> rcases hZ2 g₂ with rfl | rfl <;>
          simp [hg1_ne, hg1_sq, huNeg1_sq] }
  let z2Dual : Multiplicative (ZMod 2) ≃* Char (Multiplicative (ZMod 2)) :=
    { toFun := fun g ↦ if g = 1 then 1 else sgnChar
      invFun := fun χ ↦ if χ g1 = 1 then 1 else g1
      left_inv := fun g ↦ by
        rcases hZ2 g with rfl | rfl
        · simp
        · simp [hg1_ne, sgnChar, huNeg1_ne]
      right_inv := fun χ ↦ by
        have hsq : χ g1 * χ g1 = 1 := by rw [← map_mul, hg1_sq, map_one]
        have hval : χ g1 = 1 ∨ χ g1 = uNeg1 := by
          have hc : ((χ g1 : ℂ) - 1) * ((χ g1 : ℂ) + 1) = 0 := by
            have h1 : (χ g1 : ℂ) * (χ g1 : ℂ) = 1 := by simpa using congrArg Units.val hsq
            linear_combination h1
          rcases mul_eq_zero.mp hc with h1 | h2
          · left; apply Units.ext; change (χ g1 : ℂ) = 1; linear_combination h1
          · right; apply Units.ext; change (χ g1 : ℂ) = -1; linear_combination h2
        rcases hval with h1 | h2
        · simp only [h1, ↓reduceIte]
          apply MonoidHom.ext
          intro g
          rcases hZ2 g with rfl | rfl
          · simp
          · simpa using h1.symm
        · have hne : χ g1 ≠ 1 := by rw [h2]; exact huNeg1_ne
          simp only [hne, ↓reduceIte]
          apply MonoidHom.ext
          intro g
          rcases hZ2 g with rfl | rfl
          · simp [sgnChar]
          · simp [sgnChar, hg1_ne, h2]
      map_mul' := fun g₁ g₂ ↦ by
        rcases hZ2 g₁ with rfl | rfl <;> rcases hZ2 g₂ with rfl | rfl
        · simp
        · simp [hg1_ne]
        · simp [hg1_ne]
        · simp only [hg1_ne, hg1_sq, ↓reduceIte]
          apply MonoidHom.ext
          intro g
          rcases hZ2 g with rfl | rfl <;> simp [sgnChar, hg1_ne, huNeg1_sq] }
  let shear : (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ≃*
      (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :=
    { toFun := fun p ↦ (p.1 * p.2, p.2)
      invFun := fun p ↦ (p.1 * p.2⁻¹, p.2)
      left_inv := fun p ↦ by ext <;> simp
      right_inv := fun p ↦ by ext <;> simp
      map_mul' := fun p q ↦ by ext <;> simp [mul_mul_mul_comm] }
  let i : Char (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ≃*
      (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :=
    ((charProdEquiv _ _).trans (MulEquiv.prodCongr z2Dual.symm z2Dual.symm)).trans shear
  refine ⟨ξ, hξ, i, fun ω heq ↦ ?_⟩
  rw [fourier_split_subgroup_general ξ hξ i] at heq
  have hns : ¬ IsSymmetricDualIso i := by
    intro hsymm
    let χ₁ : Char (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :=
      (charProdEquiv _ _).symm (sgnChar, 1)
    let χ₂ : Char (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :=
      (charProdEquiv _ _).symm (1, sgnChar)
    have h12 := congrArg Units.val ((isSymmetricDualIso_iff i).mp hsymm χ₁ χ₂)
    have hz2_one : z2Dual.symm 1 = 1 := by simp [z2Dual]
    have hz2_sgn : z2Dual.symm sgnChar = g1 := by
      change (if sgnChar g1 = 1 then 1 else g1) = g1
      have : sgnChar g1 = uNeg1 := by simp [sgnChar, hg1_ne]
      simp [this, huNeg1_ne]
    have hi1 : i χ₁ = (g1, 1) := by
      simp only [i, χ₁, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
      change shear (z2Dual.symm sgnChar, z2Dual.symm 1) = (g1, 1)
      rw [hz2_sgn, hz2_one]
      simp [shear]
    have hi2 : i χ₂ = (g1, g1) := by
      simp only [i, χ₂, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
      change shear (z2Dual.symm 1, z2Dual.symm sgnChar) = (g1, g1)
      rw [hz2_sgn, hz2_one]
      simp [shear]
    rw [hi1, hi2] at h12
    simp [χ₁, χ₂, charProdEquiv, sgnChar, hg1_ne, uNeg1] at h12
    norm_num at h12
  have hne_id : ((adjointDualIso i).symm.trans i) ≠ MulEquiv.refl _ := by
    intro htriv
    apply hns
    rw [← adjointDualIso_eq_self_iff]
    apply MulEquiv.ext
    intro χ
    have h1 := congrArg (fun e : _ ≃* _ ↦ e (adjointDualIso i χ)) htriv
    simpa using h1.symm
  have hex : ∃ h : Multiplicative (ZMod 2) × Multiplicative (ZMod 2),
      ((adjointDualIso i).symm.trans i) h ≠ h := by
    by_contra hall
    push Not at hall
    exact hne_id (MulEquiv.ext hall)
  obtain ⟨h₀, hh₀⟩ := hex
  have hket := congrArg (fun (U : UnitaryOp
      (Multiplicative (ZMod 2) × (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)))) ↦
    U.1 (ket ((1 : Multiplicative (ZMod 2)), h₀))) heq
  simp only [unitaryOp_mul_apply, tensorOp_ket, phaseOp_apply, autGate_ket,
    unitaryOp_one_apply] at hket
  let f1 : EuclideanSpace ℂ (Multiplicative (ZMod 2)) :=
    ((fourierGate ((MulEquiv.inv (Char _)).trans (dualIsoOfQuad ξ hξ)) : UnitaryOp _) :
      EuclideanSpace ℂ _ →L[ℂ] EuclideanSpace ℂ _) (ket (1 : Multiplicative (ZMod 2)))
  have hf1_norm : ‖f1‖ = 1 := by
    simpa [f1, norm_ket] using Unitary.norm_map
      (fourierGate ((MulEquiv.inv (Char _)).trans (dualIsoOfQuad ξ hξ)))
      (ket (1 : Multiplicative (ZMod 2)))
  have hf1_nz : ∃ g₀ : Multiplicative (ZMod 2), f1.ofLp g₀ ≠ 0 := by
    by_contra hzero
    push Not at hzero
    have hf0 : f1 = 0 := by ext g; exact hzero g
    rw [hf0, norm_zero] at hf1_norm
    norm_num at hf1_norm
  obtain ⟨g₀, hg₀⟩ := hf1_nz
  have hcoord := congrArg (fun v : EuclideanSpace ℂ _ ↦ v.ofLp (g₀, h₀)) hket
  simp only [PiLp.smul_apply, smul_eq_mul, prodState_apply, ket_apply, mul_one,
    Ne.symm hh₀, ↓reduceIte, mul_zero] at hcoord
  have hω_nz : (ω : ℂ) ≠ 0 := Circle.coe_ne_zero ω
  exact mul_ne_zero hω_nz hg₀ hcoord.symm

end Papers.arxiv_2402_13994
