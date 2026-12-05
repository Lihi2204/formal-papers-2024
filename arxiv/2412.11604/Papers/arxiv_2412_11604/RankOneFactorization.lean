module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Gerasimov, D. R. Lebedev, S. V.
   Oblezin, "The Hecke-Baxter operators via Heisenberg group extensions", arXiv:2412.11604 (v1),
   https://arxiv.org/abs/2412.11604. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11604.UEAFactorization

/-!
# Rank-One UEA Ore-Localization Factorization for `𝔥𝔤𝔩₁`

This file completes the algebraic rank-one factorization of Section 3 of
Gerasimov–Lebedev–Oblezin (`arXiv:2412.11604v1`, `main.tex:867–894`):

1. `gl1OscillatorLieHom`: the rank-one oscillator Lie algebra homomorphism
   `K →ₗ⁅K⁆ LocalizedHeisUEA K 1` sending `1 ↦ -(1/2) C⁻¹ (X Y + Y X)`, implementing
   `gl1Derivation K` as an inner derivation on `LocalizedHeisUEA K 1`.
2. `hgl1UEAFactorizationEquiv`: the canonical `K`-algebra isomorphism
   `LocalizedHgl1UEA K ≃ₐ[K] UniversalEnvelopingAlgebra K K ⊗[K] LocalizedHeisUEA K 1`
   mapping the repaired decoupling generator `hgl1HTilde = H + (1/2) C⁻¹ (X Y + Y X)` to
   `ι(1) ⊗ 1` and `X, Y, C, C⁻¹` to `1 ⊗ X, 1 ⊗ Y, 1 ⊗ C, 1 ⊗ C⁻¹`.
3. `hgl1TensorRep` and `hgl1DecomposeRep`: the induced representation correspondence between
   `𝔥𝔤𝔩₁`-representations with invertible action of `C` and commuting pairs of `𝔤𝔩₁` and `ℋ^{(1)}`
   representations (`main.tex:887–894`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2412.11604v1`), Section 3:
- `\label{EQUNIV}`, L867–894: `gl1OscillatorLieHom`, `hgl1UEAFactorizationEquiv`,
  `hgl1UEAFactorizationEquiv_hgl1HTilde`, `hgl1UEAFactorizationEquiv_locHgl1X`,
  `hgl1UEAFactorizationEquiv_locHgl1Y`, `hgl1UEAFactorizationEquiv_locHgl1C`,
  `hgl1TensorRep`, `hgl1DecomposeRep`.
-/

public section

namespace Papers.arxiv_2412_11604

open Algebra.TensorProduct OreLocalization
open scoped TensorProduct

section RankOneUEAFactorization

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Target tensor product algebra `U(𝔤𝔩₁) ⊗ U(ℋ^{(1)})[C⁻¹]` in `main.tex` eq. `\eqref{EQUNIV}`. -/
abbrev Hgl1FactorizedUEA (K : Type*) [CommRing K] :=
  UniversalEnvelopingAlgebra K K ⊗[K] LocalizedHeisUEA K 1

/-- Left canonical inclusion `U(𝔤𝔩₁) →ₐ[K] U(𝔤𝔩₁) ⊗ U(ℋ^{(1)})[C⁻¹]`. -/
noncomputable abbrev hgl1FacLeft (K : Type*) [CommRing K] :
    UniversalEnvelopingAlgebra K K →ₐ[K] Hgl1FactorizedUEA K :=
  Algebra.TensorProduct.includeLeft (R := K) (S := K)
    (A := UniversalEnvelopingAlgebra K K) (B := LocalizedHeisUEA K 1)

/-- Right canonical inclusion `U(ℋ^{(1)})[C⁻¹] →ₐ[K] U(𝔤𝔩₁) ⊗ U(ℋ^{(1)})[C⁻¹]`. -/
noncomputable abbrev hgl1FacRight (K : Type*) [CommRing K] :
    LocalizedHeisUEA K 1 →ₐ[K] Hgl1FactorizedUEA K :=
  Algebra.TensorProduct.includeRight (R := K)
    (A := UniversalEnvelopingAlgebra K K) (B := LocalizedHeisUEA K 1)

private lemma heis1_decomp (K : Type*) [CommRing K] (u : MatrixHeisenberg K 1) :
    u = u.X 0 0 • heisX 0 0 + u.Y 0 0 • heisY 0 0 + u.C • heisC := by
  ext i j
  · fin_cases i; fin_cases j
    simp
  · fin_cases i; fin_cases j
    simp
  · simp

private lemma hgl1FacLeft_lie_right (K : Type*) [CommRing K]
    (a : UniversalEnvelopingAlgebra K K) (b : LocalizedHeisUEA K 1) :
    ⁅hgl1FacLeft K a, hgl1FacRight K b⁆ = 0 := by
  rw [LieRing.of_associative_ring_bracket]
  change (a ⊗ₜ[K] (1 : LocalizedHeisUEA K 1)) * ((1 : UniversalEnvelopingAlgebra K K) ⊗ₜ[K] b) -
    ((1 : UniversalEnvelopingAlgebra K K) ⊗ₜ[K] b) * (a ⊗ₜ[K] (1 : LocalizedHeisUEA K 1)) = 0
  simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, sub_self]

private lemma hgl1FacRight_lie_left (K : Type*) [CommRing K]
    (b : LocalizedHeisUEA K 1) (a : UniversalEnvelopingAlgebra K K) :
    ⁅hgl1FacRight K b, hgl1FacLeft K a⁆ = 0 := by
  rw [← lie_skew, hgl1FacLeft_lie_right, neg_zero]

private lemma hgl1FacLeft_lie (K : Type*) [CommRing K]
    (x y : UniversalEnvelopingAlgebra K K) :
    ⁅hgl1FacLeft K x, hgl1FacLeft K y⁆ = hgl1FacLeft K ⁅x, y⁆ := by
  simp [LieRing.of_associative_ring_bracket, map_sub, map_mul]

private lemma hgl1FacRight_lie (K : Type*) [CommRing K]
    (x y : LocalizedHeisUEA K 1) :
    ⁅hgl1FacRight K x, hgl1FacRight K y⁆ = hgl1FacRight K ⁅x, y⁆ := by
  simp [LieRing.of_associative_ring_bracket, map_sub, map_mul]

variable (K : Type*) [CommRing K] [Invertible (2 : K)]

/-- Rank-one oscillator element `-(1/2) C⁻¹ (X Y + Y X)` in `LocalizedHeisUEA K 1`. -/
noncomputable def gl1OscillatorElem : LocalizedHeisUEA K 1 :=
  -((⅟(2 : K)) • (heisCInv K 1 *
    (locHeisX K 1 0 0 * locHeisY K 1 0 0 + locHeisY K 1 0 0 * locHeisX K 1 0 0)))

/-- The rank-one oscillator Lie algebra homomorphism `𝔤𝔩₁ →ₗ⁅K⁆ U(ℋ^{(1)})[C⁻¹]` sending
`r ↦ r • (-(1/2) C⁻¹ (X Y + Y X))`. -/
noncomputable def gl1OscillatorLieHom : K →ₗ⁅K⁆ LocalizedHeisUEA K 1 where
  toFun r := r • gl1OscillatorElem K
  map_add' r s := add_smul r s _
  map_smul' s r := by simp [smul_smul]
  map_lie' {r s} := by
    have hcomm : Commute (r • gl1OscillatorElem K) (s • gl1OscillatorElem K) :=
      ((Commute.refl (gl1OscillatorElem K)).smul_left r).smul_right s
    have hlie0 : ⁅r, s⁆ = 0 := by
      rw [LieRing.of_associative_ring_bracket, mul_comm, sub_self]
    rw [hlie0, zero_smul, LieRing.of_associative_ring_bracket, hcomm.eq, sub_self]

@[simp]
theorem gl1OscillatorLieHom_apply (r : K) :
    gl1OscillatorLieHom K r = r • gl1OscillatorElem K := by
  rfl

private lemma gl1OscillatorElem_lie_X :
    ⁅gl1OscillatorElem K, locHeisX K 1 0 0⁆ = locHeisX K 1 0 0 := by
  have hXY : locHeisX K 1 0 0 * locHeisY K 1 0 0 - locHeisY K 1 0 0 * locHeisX K 1 0 0 =
      locHeisC K 1 := by
    rw [locHeisX_def, locHeisY_def, locHeisC_def, localizedUEAIota_comm, heis_lie_X_Y]
    simp
  have hYX : locHeisY K 1 0 0 * locHeisX K 1 0 0 - locHeisX K 1 0 0 * locHeisY K 1 0 0 =
      -locHeisC K 1 := by
    rw [← hXY]; abel
  have hquad :
      (locHeisX K 1 0 0 * locHeisY K 1 0 0 + locHeisY K 1 0 0 * locHeisX K 1 0 0) *
          locHeisX K 1 0 0 -
        locHeisX K 1 0 0 *
          (locHeisX K 1 0 0 * locHeisY K 1 0 0 + locHeisY K 1 0 0 * locHeisX K 1 0 0) =
      -((2 : K) • (locHeisC K 1 * locHeisX K 1 0 0)) := by
    have h1 : locHeisX K 1 0 0 * locHeisY K 1 0 0 * locHeisX K 1 0 0 -
        locHeisX K 1 0 0 * (locHeisX K 1 0 0 * locHeisY K 1 0 0) =
        -(locHeisC K 1 * locHeisX K 1 0 0) := by
      calc
        locHeisX K 1 0 0 * locHeisY K 1 0 0 * locHeisX K 1 0 0 -
            locHeisX K 1 0 0 * (locHeisX K 1 0 0 * locHeisY K 1 0 0)
            = locHeisX K 1 0 0 *
                (locHeisY K 1 0 0 * locHeisX K 1 0 0 - locHeisX K 1 0 0 * locHeisY K 1 0 0) := by
                simp only [mul_sub, mul_assoc]
        _ = -(locHeisX K 1 0 0 * locHeisC K 1) := by rw [hYX, mul_neg]
        _ = -(locHeisC K 1 * locHeisX K 1 0 0) := by rw [(locHeisC_commute K 1 _).eq]
    have h2 : locHeisY K 1 0 0 * locHeisX K 1 0 0 * locHeisX K 1 0 0 -
        locHeisX K 1 0 0 * (locHeisY K 1 0 0 * locHeisX K 1 0 0) =
        -(locHeisC K 1 * locHeisX K 1 0 0) := by
      calc
        locHeisY K 1 0 0 * locHeisX K 1 0 0 * locHeisX K 1 0 0 -
            locHeisX K 1 0 0 * (locHeisY K 1 0 0 * locHeisX K 1 0 0)
            = (locHeisY K 1 0 0 * locHeisX K 1 0 0 - locHeisX K 1 0 0 * locHeisY K 1 0 0) *
                locHeisX K 1 0 0 := by
                simp only [sub_mul, mul_assoc]
        _ = -(locHeisC K 1 * locHeisX K 1 0 0) := by rw [hYX, neg_mul]
    calc
      (locHeisX K 1 0 0 * locHeisY K 1 0 0 + locHeisY K 1 0 0 * locHeisX K 1 0 0) *
            locHeisX K 1 0 0 -
          locHeisX K 1 0 0 *
            (locHeisX K 1 0 0 * locHeisY K 1 0 0 + locHeisY K 1 0 0 * locHeisX K 1 0 0)
          = (locHeisX K 1 0 0 * locHeisY K 1 0 0 * locHeisX K 1 0 0 -
              locHeisX K 1 0 0 * (locHeisX K 1 0 0 * locHeisY K 1 0 0)) +
            (locHeisY K 1 0 0 * locHeisX K 1 0 0 * locHeisX K 1 0 0 -
              locHeisX K 1 0 0 * (locHeisY K 1 0 0 * locHeisX K 1 0 0)) := by
            simp only [add_mul, mul_add]; abel
      _ = -(locHeisC K 1 * locHeisX K 1 0 0) + -(locHeisC K 1 * locHeisX K 1 0 0) := by rw [h1, h2]
      _ = -((2 : K) • (locHeisC K 1 * locHeisX K 1 0 0)) := by rw [two_smul]; abel
  set Q := locHeisX K 1 0 0 * locHeisY K 1 0 0 + locHeisY K 1 0 0 * locHeisX K 1 0 0
  have hd : locHeisX K 1 0 0 * (heisCInv K 1 * Q) = heisCInv K 1 * (locHeisX K 1 0 0 * Q) := by
    rw [← mul_assoc, ← (heisCInv_commute K 1 _).eq, mul_assoc]
  calc
    ⁅gl1OscillatorElem K, locHeisX K 1 0 0⁆
        = -((⅟(2 : K)) • (heisCInv K 1 * Q)) * locHeisX K 1 0 0 -
            locHeisX K 1 0 0 * -((⅟(2 : K)) • (heisCInv K 1 * Q)) := by
          rw [gl1OscillatorElem, LieRing.of_associative_ring_bracket]
    _ = -((⅟(2 : K)) • (heisCInv K 1 * (Q * locHeisX K 1 0 0 - locHeisX K 1 0 0 * Q))) := by
          rw [neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, hd, mul_sub, mul_assoc, smul_sub]
          abel
    _ = locHeisX K 1 0 0 := by
          rw [hquad, mul_neg, mul_smul_comm, ← mul_assoc, heisCInv_mul_locHeisC, one_mul,
            smul_neg, smul_smul, invOf_mul_self, one_smul, neg_neg]

private lemma gl1OscillatorElem_lie_Y :
    ⁅gl1OscillatorElem K, locHeisY K 1 0 0⁆ = -locHeisY K 1 0 0 := by
  have hXY : locHeisX K 1 0 0 * locHeisY K 1 0 0 - locHeisY K 1 0 0 * locHeisX K 1 0 0 =
      locHeisC K 1 := by
    rw [locHeisX_def, locHeisY_def, locHeisC_def, localizedUEAIota_comm, heis_lie_X_Y]
    simp
  have hquad :
      (locHeisX K 1 0 0 * locHeisY K 1 0 0 + locHeisY K 1 0 0 * locHeisX K 1 0 0) *
          locHeisY K 1 0 0 -
        locHeisY K 1 0 0 *
          (locHeisX K 1 0 0 * locHeisY K 1 0 0 + locHeisY K 1 0 0 * locHeisX K 1 0 0) =
      (2 : K) • (locHeisC K 1 * locHeisY K 1 0 0) := by
    have h1 : locHeisX K 1 0 0 * locHeisY K 1 0 0 * locHeisY K 1 0 0 -
        locHeisY K 1 0 0 * (locHeisX K 1 0 0 * locHeisY K 1 0 0) =
        locHeisC K 1 * locHeisY K 1 0 0 := by
      calc
        locHeisX K 1 0 0 * locHeisY K 1 0 0 * locHeisY K 1 0 0 -
            locHeisY K 1 0 0 * (locHeisX K 1 0 0 * locHeisY K 1 0 0)
            = (locHeisX K 1 0 0 * locHeisY K 1 0 0 - locHeisY K 1 0 0 * locHeisX K 1 0 0) *
                locHeisY K 1 0 0 := by
                simp only [sub_mul, mul_assoc]
        _ = locHeisC K 1 * locHeisY K 1 0 0 := by rw [hXY]
    have h2 : locHeisY K 1 0 0 * locHeisX K 1 0 0 * locHeisY K 1 0 0 -
        locHeisY K 1 0 0 * (locHeisY K 1 0 0 * locHeisX K 1 0 0) =
        locHeisC K 1 * locHeisY K 1 0 0 := by
      calc
        locHeisY K 1 0 0 * locHeisX K 1 0 0 * locHeisY K 1 0 0 -
            locHeisY K 1 0 0 * (locHeisY K 1 0 0 * locHeisX K 1 0 0)
            = locHeisY K 1 0 0 *
                (locHeisX K 1 0 0 * locHeisY K 1 0 0 - locHeisY K 1 0 0 * locHeisX K 1 0 0) := by
                simp only [mul_sub, mul_assoc]
        _ = locHeisY K 1 0 0 * locHeisC K 1 := by rw [hXY]
        _ = locHeisC K 1 * locHeisY K 1 0 0 := (locHeisC_commute K 1 _).symm.eq
    calc
      (locHeisX K 1 0 0 * locHeisY K 1 0 0 + locHeisY K 1 0 0 * locHeisX K 1 0 0) *
            locHeisY K 1 0 0 -
          locHeisY K 1 0 0 *
            (locHeisX K 1 0 0 * locHeisY K 1 0 0 + locHeisY K 1 0 0 * locHeisX K 1 0 0)
          = (locHeisX K 1 0 0 * locHeisY K 1 0 0 * locHeisY K 1 0 0 -
              locHeisY K 1 0 0 * (locHeisX K 1 0 0 * locHeisY K 1 0 0)) +
            (locHeisY K 1 0 0 * locHeisX K 1 0 0 * locHeisY K 1 0 0 -
              locHeisY K 1 0 0 * (locHeisY K 1 0 0 * locHeisX K 1 0 0)) := by
            simp only [add_mul, mul_add]; abel
      _ = locHeisC K 1 * locHeisY K 1 0 0 + locHeisC K 1 * locHeisY K 1 0 0 := by rw [h1, h2]
      _ = (2 : K) • (locHeisC K 1 * locHeisY K 1 0 0) := by rw [two_smul]
  set Q := locHeisX K 1 0 0 * locHeisY K 1 0 0 + locHeisY K 1 0 0 * locHeisX K 1 0 0
  have hd : locHeisY K 1 0 0 * (heisCInv K 1 * Q) = heisCInv K 1 * (locHeisY K 1 0 0 * Q) := by
    rw [← mul_assoc, ← (heisCInv_commute K 1 _).eq, mul_assoc]
  calc
    ⁅gl1OscillatorElem K, locHeisY K 1 0 0⁆
        = -((⅟(2 : K)) • (heisCInv K 1 * Q)) * locHeisY K 1 0 0 -
            locHeisY K 1 0 0 * -((⅟(2 : K)) • (heisCInv K 1 * Q)) := by
          rw [gl1OscillatorElem, LieRing.of_associative_ring_bracket]
    _ = -((⅟(2 : K)) • (heisCInv K 1 * (Q * locHeisY K 1 0 0 - locHeisY K 1 0 0 * Q))) := by
          rw [neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, hd, mul_sub, mul_assoc, smul_sub]
          abel
    _ = -locHeisY K 1 0 0 := by
          rw [hquad, mul_smul_comm, ← mul_assoc, heisCInv_mul_locHeisC, one_mul, smul_smul,
            invOf_mul_self, one_smul]

/-- Inner-derivation compatibility: `[gl1OscillatorLieHom K r, ι(u)] = ι(gl1Derivation K r u)`
for all `r : K` and `u : MatrixHeisenberg K 1`. -/
theorem gl1OscillatorLieHom_lie_heis (r : K) (u : MatrixHeisenberg K 1) :
    ⁅gl1OscillatorLieHom K r, localizedUEAIota K (heisCentralPowers K 1) u⁆ =
      localizedUEAIota K (heisCentralPowers K 1) (gl1Derivation K r u) := by
  have h1 : ⁅gl1OscillatorElem K, localizedUEAIota K (heisCentralPowers K 1) u⁆ =
      localizedUEAIota K (heisCentralPowers K 1) (gl1Derivation K 1 u) := by
    conv_lhs => rw [heis1_decomp K u]
    conv_rhs => rw [heis1_decomp K u]
    simp only [map_add, map_smul, lie_add, lie_smul]
    have hX : gl1Derivation K 1 (heisX 0 0 : MatrixHeisenberg K 1) = heisX 0 0 := by
      ext i j <;> simp
    have hY : gl1Derivation K 1 (heisY 0 0 : MatrixHeisenberg K 1) = -heisY 0 0 := by
      ext i j <;> simp
    have hC : gl1Derivation K 1 (heisC : MatrixHeisenberg K 1) = 0 := by
      ext i j <;> simp
    have hlieC : ⁅gl1OscillatorElem K, localizedUEAIota K (heisCentralPowers K 1) heisC⁆ = 0 := by
      rw [LieRing.of_associative_ring_bracket, ← locHeisC_def,
        (locHeisC_commute K 1 _).symm.eq, sub_self]
    rw [hX, hY, hC, map_neg, map_zero, ← locHeisX_def, ← locHeisY_def,
      gl1OscillatorElem_lie_X, gl1OscillatorElem_lie_Y, hlieC]
  have hder : gl1Derivation K r u = r • gl1Derivation K 1 u := by
    have : r = r • (1 : K) := by simp
    conv_lhs => rw [this, map_smul]
    rfl
  rw [gl1OscillatorLieHom_apply, smul_lie, h1, hder, map_smul]

private noncomputable def hgl1ToFactorizedLieHom :
    Hgl1LieAlgebra K →ₗ⁅K⁆ Hgl1FactorizedUEA K where
  toFun z :=
    hgl1FacRight K (localizedUEAIota K (heisCentralPowers K 1) z.left) +
      hgl1FacLeft K (UniversalEnvelopingAlgebra.ι K z.right) +
      hgl1FacRight K (gl1OscillatorLieHom K z.right)
  map_add' z₁ z₂ := by
    simp only [LieAlgebra.SemiDirectSum.add_eq_mk, map_add]
    abel
  map_smul' r z := by
    simp only [LieAlgebra.SemiDirectSum.smul_eq_mk, map_smul, RingHom.id_apply, smul_add]
  map_lie' {z₁ z₂} := by
    set u₁ := z₁.left; set r₁ := z₁.right; set u₂ := z₂.left; set r₂ := z₂.right
    set ιH := localizedUEAIota K (heisCentralPowers K 1)
    set ιL := UniversalEnvelopingAlgebra.ι K (L := K)
    set φ := gl1OscillatorLieHom K
    have h1 : ⁅hgl1FacRight K (ιH u₁) + hgl1FacLeft K (ιL r₁) + hgl1FacRight K (φ r₁),
        hgl1FacRight K (ιH u₂) + hgl1FacLeft K (ιL r₂) + hgl1FacRight K (φ r₂)⁆ =
        hgl1FacRight K ⁅ιH u₁, ιH u₂⁆ + hgl1FacRight K ⁅φ r₁, ιH u₂⁆ +
          hgl1FacRight K ⁅ιH u₁, φ r₂⁆ + hgl1FacLeft K ⁅ιL r₁, ιL r₂⁆ +
          hgl1FacRight K ⁅φ r₁, φ r₂⁆ := by
      simp only [add_lie, lie_add, hgl1FacLeft_lie_right, hgl1FacRight_lie_left,
        hgl1FacLeft_lie, hgl1FacRight_lie, add_zero, zero_add]
      abel
    have h_u1u2 : ⁅ιH u₁, ιH u₂⁆ = ιH ⁅u₁, u₂⁆ := (ιH.map_lie u₁ u₂).symm
    have h_r1u2 : ⁅φ r₁, ιH u₂⁆ = ιH (gl1Derivation K r₁ u₂) :=
      gl1OscillatorLieHom_lie_heis K r₁ u₂
    have h_u1r2 : ⁅ιH u₁, φ r₂⁆ = -ιH (gl1Derivation K r₂ u₁) := by
      rw [← lie_skew, gl1OscillatorLieHom_lie_heis K r₂ u₁]
    have h_r1r2_L : ⁅ιL r₁, ιL r₂⁆ = ιL ⁅r₁, r₂⁆ := (ιL.map_lie r₁ r₂).symm
    have h_r1r2_R : ⁅φ r₁, φ r₂⁆ = φ ⁅r₁, r₂⁆ := (φ.map_lie r₁ r₂).symm
    have hlhs : hgl1FacRight K (ιH ⁅z₁, z₂⁆.left) + hgl1FacLeft K (ιL ⁅z₁, z₂⁆.right) +
          hgl1FacRight K (φ ⁅z₁, z₂⁆.right) =
        hgl1FacRight K (ιH ⁅u₁, u₂⁆) + hgl1FacRight K (ιH (gl1Derivation K r₁ u₂)) +
          hgl1FacRight K (-ιH (gl1Derivation K r₂ u₁)) + hgl1FacLeft K (ιL ⁅r₁, r₂⁆) +
          hgl1FacRight K (φ ⁅r₁, r₂⁆) := by
      have hleft : ⁅z₁, z₂⁆.left = ⁅u₁, u₂⁆ + gl1Derivation K r₁ u₂ - gl1Derivation K r₂ u₁ := by
        simp [LieAlgebra.SemiDirectSum.lie_eq_mk, u₁, u₂, r₁, r₂]
      have hright : ⁅z₁, z₂⁆.right = ⁅r₁, r₂⁆ := by
        simp [LieAlgebra.SemiDirectSum.lie_eq_mk, r₁, r₂]
      rw [hleft, hright, map_sub, map_add, map_sub, map_add, map_neg]
      abel
    rw [h1, h_u1u2, h_r1u2, h_u1r2, h_r1r2_L, h_r1r2_R]
    exact hlhs

private noncomputable def hgl1FwdHom :
    LocalizedHgl1UEA K →ₐ[K] Hgl1FactorizedUEA K :=
  let f : UniversalEnvelopingAlgebra K (Hgl1LieAlgebra K) →ₐ[K] Hgl1FactorizedUEA K :=
    UniversalEnvelopingAlgebra.lift K (hgl1ToFactorizedLieHom K)
  let uC : (Hgl1FactorizedUEA K)ˣ :=
    Units.map (hgl1FacRight K).toMonoidHom (locHeisCUnit K 1)
  have hfC : f (hgl1UEACentral K) = uC := by
    rw [hgl1UEACentral_def]
    change UniversalEnvelopingAlgebra.lift K (hgl1ToFactorizedLieHom K)
      (UniversalEnvelopingAlgebra.ι K (hgl1C K)) =
      hgl1FacRight K (locHeisCUnit K 1 : LocalizedHeisUEA K 1)
    rw [UniversalEnvelopingAlgebra.lift_ι_apply, locHeisCUnit_val]
    simp [hgl1ToFactorizedLieHom, hgl1C_def, locHeisC_def]
  centralOreLiftAlgHom K f (centralPowersUnitHom f.toMonoidHom uC hfC)
    (fun s ↦ (centralPowersUnitHom_coe f.toMonoidHom uC hfC s).symm)

private lemma hgl1FwdHom_iota (z : Hgl1LieAlgebra K) :
    hgl1FwdHom K (localizedUEAIota K (hgl1CentralPowers K) z) =
      hgl1FacRight K (localizedUEAIota K (heisCentralPowers K 1) z.left) +
        hgl1FacLeft K (UniversalEnvelopingAlgebra.ι K z.right) +
        hgl1FacRight K (gl1OscillatorLieHom K z.right) := by
  simp [hgl1FwdHom, hgl1ToFactorizedLieHom]

omit [Invertible (2 : K)] in
private noncomputable def hgl1HeisIncl :
    LocalizedHeisUEA K 1 →ₐ[K] LocalizedHgl1UEA K :=
  let f : UniversalEnvelopingAlgebra K (MatrixHeisenberg K 1) →ₐ[K] LocalizedHgl1UEA K :=
    UniversalEnvelopingAlgebra.lift K
      ((localizedUEAIota K (hgl1CentralPowers K)).comp (LieAlgebra.SemiDirectSum.inl _))
  have hfC : f (heisUEACentral K 1) = locHgl1CUnit K := by
    rw [heisUEACentral_def, locHgl1CUnit_val]
    change UniversalEnvelopingAlgebra.lift K _ (UniversalEnvelopingAlgebra.ι K heisC) = locHgl1C K
    rw [UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.comp_apply, locHgl1C_def, hgl1C_def]
  centralOreLiftAlgHom K f (centralPowersUnitHom f.toMonoidHom (locHgl1CUnit K) hfC)
    (fun s ↦ (centralPowersUnitHom_coe f.toMonoidHom (locHgl1CUnit K) hfC s).symm)

omit [Invertible (2 : K)] in
private lemma hgl1HeisIncl_iota (u : MatrixHeisenberg K 1) :
    hgl1HeisIncl K (localizedUEAIota K (heisCentralPowers K 1) u) =
      localizedUEAIota K (hgl1CentralPowers K) (LieAlgebra.SemiDirectSum.inl _ u) := by
  simp [hgl1HeisIncl]

omit [Invertible (2 : K)] in
private lemma hgl1HeisIncl_heisCInv :
    hgl1HeisIncl K (heisCInv K 1) = hgl1CInv K := by
  refine (locHgl1CUnit K).isUnit.mul_right_inj.mp ?_
  calc
    (locHgl1CUnit K : LocalizedHgl1UEA K) * hgl1HeisIncl K (heisCInv K 1)
        = hgl1HeisIncl K (locHeisC K 1) * hgl1HeisIncl K (heisCInv K 1) := by
          rw [locHgl1CUnit_val, locHeisC_def, hgl1HeisIncl_iota, locHgl1C_def, hgl1C_def]
    _ = hgl1HeisIncl K (locHeisC K 1 * heisCInv K 1) := (map_mul _ _ _).symm
    _ = 1 := by rw [locHeisC_mul_heisCInv, map_one]
    _ = (locHgl1CUnit K : LocalizedHgl1UEA K) * hgl1CInv K := by
          rw [locHgl1CUnit_val, locHgl1C_mul_hgl1CInv]

private lemma hgl1FwdHom_comp_heisIncl (b : LocalizedHeisUEA K 1) :
    hgl1FwdHom K (hgl1HeisIncl K b) = hgl1FacRight K b := by
  have hcomp : (hgl1FwdHom K).comp (hgl1HeisIncl K) = hgl1FacRight K := by
    apply centralOreLiftAlgHom_ext K
    intro a
    refine TauCeti.UniversalEnvelopingAlgebra.induction_ι K (MatrixHeisenberg K 1)
      (p := fun x ↦ hgl1FwdHom K (hgl1HeisIncl K (OreLocalization.numeratorRingHom x)) =
        hgl1FacRight K (OreLocalization.numeratorRingHom x))
      (fun u ↦ by
        rw [← localizedUEAIota_apply, hgl1HeisIncl_iota, hgl1FwdHom_iota]
        simp)
      (fun r ↦ by
        have h1 : hgl1HeisIncl K (OreLocalization.numeratorRingHom (algebraMap K _ r)) =
            algebraMap K _ r := (hgl1HeisIncl K).commutes r
        rw [h1, AlgHom.commutes]
        exact ((hgl1FacRight K).commutes r).symm)
      (fun x y hx hy ↦ by simp only [map_add, hx, hy])
      (fun x y hx hy ↦ by simp only [map_mul, hx, hy])
      a
  exact AlgHom.congr_fun hcomp b

private lemma hgl1Shifted_commute_heisIncl (r : K) (b : LocalizedHeisUEA K 1) :
    Commute
      (localizedUEAIota K (hgl1CentralPowers K) (LieAlgebra.SemiDirectSum.inr _ r) -
        hgl1HeisIncl K (gl1OscillatorLieHom K r))
      (hgl1HeisIncl K b) := by
  set ψr := localizedUEAIota K (hgl1CentralPowers K) (LieAlgebra.SemiDirectSum.inr _ r) -
    hgl1HeisIncl K (gl1OscillatorLieHom K r)
  have hgen : ∀ u : MatrixHeisenberg K 1,
      Commute ψr (hgl1HeisIncl K (localizedUEAIota K (heisCentralPowers K 1) u)) := by
    intro u
    refine sub_eq_zero.mp ?_
    rw [← LieRing.of_associative_ring_bracket]
    have h1 : ⁅localizedUEAIota K (hgl1CentralPowers K) (LieAlgebra.SemiDirectSum.inr _ r),
        localizedUEAIota K (hgl1CentralPowers K) (LieAlgebra.SemiDirectSum.inl _ u)⁆ =
        localizedUEAIota K (hgl1CentralPowers K)
          (LieAlgebra.SemiDirectSum.inl _ (gl1Derivation K r u)) := by
      rw [← LieHom.map_lie]
      congr 1
      ext <;> simp [LieAlgebra.SemiDirectSum.lie_eq_mk]
    have h2 : ⁅hgl1HeisIncl K (gl1OscillatorLieHom K r),
        hgl1HeisIncl K (localizedUEAIota K (heisCentralPowers K 1) u)⁆ =
        localizedUEAIota K (hgl1CentralPowers K)
          (LieAlgebra.SemiDirectSum.inl _ (gl1Derivation K r u)) := by
      have hlie : ⁅hgl1HeisIncl K (gl1OscillatorLieHom K r),
          hgl1HeisIncl K (localizedUEAIota K (heisCentralPowers K 1) u)⁆ =
          hgl1HeisIncl K ⁅gl1OscillatorLieHom K r,
            localizedUEAIota K (heisCentralPowers K 1) u⁆ := by
        simp [LieRing.of_associative_ring_bracket, map_sub, map_mul]
      rw [hlie, gl1OscillatorLieHom_lie_heis, hgl1HeisIncl_iota]
    rw [sub_lie, hgl1HeisIncl_iota, h1, ← hgl1HeisIncl_iota K u, h2, sub_self]
  have hnum : ∀ y : UniversalEnvelopingAlgebra K (MatrixHeisenberg K 1),
      Commute ψr (hgl1HeisIncl K (OreLocalization.numeratorRingHom y)) := by
    intro y
    refine TauCeti.UniversalEnvelopingAlgebra.induction_ι K (MatrixHeisenberg K 1)
      (p := fun z ↦ Commute ψr (hgl1HeisIncl K (OreLocalization.numeratorRingHom z)))
      (fun u ↦ by rw [← localizedUEAIota_apply]; exact hgen u)
      (fun c ↦ by
        have hmap : hgl1HeisIncl K (OreLocalization.numeratorRingHom (algebraMap K _ c)) =
            algebraMap K _ c := (hgl1HeisIncl K).commutes c
        rw [hmap]; exact (Algebra.commutes c _).symm)
      (fun x z hx hz ↦ by rw [map_add, map_add]; exact hx.add_right hz)
      (fun x z hx hz ↦ by rw [map_mul, map_mul]; exact hx.mul_right hz)
      y
  induction b using OreLocalization.ind with | _ y s =>
  have hmul : hgl1HeisIncl K (OreLocalization.numeratorRingHom (s : _)) *
      hgl1HeisIncl K (y /ₒ s) =
      hgl1HeisIncl K (OreLocalization.numeratorRingHom y) := by
    rw [← map_mul, OreLocalization.numeratorRingHom_apply, OreLocalization.mul_cancel,
      ← OreLocalization.numeratorRingHom_apply]
  have hs_unit : IsUnit (hgl1HeisIncl K
      (OreLocalization.numeratorRingHom (S := heisCentralPowers K 1) (s : _))) :=
    ((OreLocalization.numeratorUnit s).isUnit).map (hgl1HeisIncl K).toMonoidHom
  refine hs_unit.mul_right_inj.mp ?_
  calc
    hgl1HeisIncl K (OreLocalization.numeratorRingHom (s : _)) * (ψr * hgl1HeisIncl K (y /ₒ s))
        = ψr * (hgl1HeisIncl K (OreLocalization.numeratorRingHom (s : _)) *
            hgl1HeisIncl K (y /ₒ s)) := by
          rw [← mul_assoc, ← (hnum (s : _)).eq, mul_assoc]
    _ = ψr * hgl1HeisIncl K (OreLocalization.numeratorRingHom y) := by rw [hmul]
    _ = hgl1HeisIncl K (OreLocalization.numeratorRingHom y) * ψr := (hnum y).eq
    _ = hgl1HeisIncl K (OreLocalization.numeratorRingHom (s : _)) *
          (hgl1HeisIncl K (y /ₒ s) * ψr) := by rw [← hmul, mul_assoc]

private noncomputable def hgl1ShiftedLieHom : K →ₗ⁅K⁆ LocalizedHgl1UEA K where
  toFun r :=
    localizedUEAIota K (hgl1CentralPowers K) (LieAlgebra.SemiDirectSum.inr _ r) -
      hgl1HeisIncl K (gl1OscillatorLieHom K r)
  map_add' r s := by simp only [map_add]; abel
  map_smul' s r := by simp only [map_smul, RingHom.id_apply, smul_sub]
  map_lie' {r s} := by
    set a₁ := localizedUEAIota K (hgl1CentralPowers K) (LieAlgebra.SemiDirectSum.inr _ r)
    set b₁ := hgl1HeisIncl K (gl1OscillatorLieHom K r)
    set a₂ := localizedUEAIota K (hgl1CentralPowers K) (LieAlgebra.SemiDirectSum.inr _ s)
    set b₂ := hgl1HeisIncl K (gl1OscillatorLieHom K s)
    have hcomm1 : ⁅a₁ - b₁, b₂⁆ = 0 := by
      rw [LieRing.of_associative_ring_bracket]
      exact sub_eq_zero.mpr (hgl1Shifted_commute_heisIncl K r (gl1OscillatorLieHom K s)).eq
    have hcomm2 : ⁅b₁, a₂ - b₂⁆ = 0 := by
      rw [LieRing.of_associative_ring_bracket]
      exact sub_eq_zero.mpr (hgl1Shifted_commute_heisIncl K s (gl1OscillatorLieHom K r)).symm.eq
    have hb1a2 : ⁅b₁, a₂⁆ = ⁅b₁, b₂⁆ := sub_eq_zero.mp (by rw [← lie_sub]; exact hcomm2)
    have ha : ⁅a₁, a₂⁆ =
        localizedUEAIota K (hgl1CentralPowers K) (LieAlgebra.SemiDirectSum.inr _ ⁅r, s⁆) := by
      rw [← LieHom.map_lie, ← LieHom.map_lie]
    have hb : ⁅b₁, b₂⁆ = hgl1HeisIncl K (gl1OscillatorLieHom K ⁅r, s⁆) := by
      have hlie : ⁅b₁, b₂⁆ = hgl1HeisIncl K ⁅gl1OscillatorLieHom K r, gl1OscillatorLieHom K s⁆ := by
        simp [b₁, b₂, LieRing.of_associative_ring_bracket, map_sub, map_mul]
      rw [hlie, ← (gl1OscillatorLieHom K).map_lie]
    calc
      localizedUEAIota K (hgl1CentralPowers K) (LieAlgebra.SemiDirectSum.inr _ ⁅r, s⁆) -
          hgl1HeisIncl K (gl1OscillatorLieHom K ⁅r, s⁆)
          = ⁅a₁, a₂⁆ - ⁅b₁, b₂⁆ := by rw [ha, hb]
      _ = ⁅a₁, a₂⁆ - ⁅b₁, a₂⁆ - 0 := by rw [hb1a2, sub_zero]
      _ = ⁅a₁ - b₁, a₂⁆ - ⁅a₁ - b₁, b₂⁆ := by rw [sub_lie, hcomm1]
      _ = ⁅a₁ - b₁, a₂ - b₂⁆ := (lie_sub _ _ _).symm

private lemma hgl1ShiftedLieHom_one : hgl1ShiftedLieHom K 1 = hgl1HTilde (K := K) := by
  rw [hgl1ShiftedLieHom, LieHom.coe_mk, ← hgl1H_def, gl1OscillatorLieHom_apply, one_smul,
    gl1OscillatorElem, map_neg, sub_neg_eq_add, map_smul, map_mul, map_add, map_mul, map_mul,
    hgl1HeisIncl_heisCInv, ← locHgl1H_def, locHeisX_def, locHeisY_def, hgl1HeisIncl_iota,
    hgl1HeisIncl_iota, ← hgl1X_def, ← hgl1Y_def, ← locHgl1X_def, ← locHgl1Y_def, ← hgl1HTilde_def]

private noncomputable def hgl1InvHom :
    Hgl1FactorizedUEA K →ₐ[K] LocalizedHgl1UEA K :=
  Algebra.TensorProduct.lift
    (UniversalEnvelopingAlgebra.lift K (hgl1ShiftedLieHom K))
    (hgl1HeisIncl K)
    (fun a b ↦ by
      refine TauCeti.UniversalEnvelopingAlgebra.induction_ι K K
        (p := fun x ↦ Commute
          (UniversalEnvelopingAlgebra.lift K (hgl1ShiftedLieHom K) x) (hgl1HeisIncl K b))
        (fun r ↦ by
          rw [UniversalEnvelopingAlgebra.lift_ι_apply]
          exact hgl1Shifted_commute_heisIncl K r b)
        (fun c ↦ by rw [AlgHom.commutes]; exact Algebra.commutes c _)
        (fun x y hx hy ↦ by rw [map_add]; exact hx.add_left hy)
        (fun x y hx hy ↦ by rw [map_mul]; exact hx.mul_left hy)
        a)

/-- Rank-one UEA Ore-localization factorization (`main.tex` Section 3, eq. `\eqref{EQUNIV}`,
L867–886):
`U(𝔥𝔤𝔩₁)[C⁻¹] ≃ₐ[K] U(𝔤𝔩₁) ⊗[K] U(ℋ^{(1)})[C⁻¹]`
over any commutative ring `K` with `2` invertible. -/
noncomputable def hgl1UEAFactorizationEquiv :
    LocalizedHgl1UEA K ≃ₐ[K] Hgl1FactorizedUEA K :=
  AlgEquiv.ofAlgHom (hgl1FwdHom K) (hgl1InvHom K)
    (by
      apply Algebra.TensorProduct.ext
      · apply UniversalEnvelopingAlgebra.hom_ext
        apply LieHom.ext
        intro r
        change hgl1FwdHom K
            (hgl1InvHom K (hgl1FacLeft K (UniversalEnvelopingAlgebra.ι K r))) =
          hgl1FacLeft K (UniversalEnvelopingAlgebra.ι K r)
        have h1 : hgl1InvHom K (hgl1FacLeft K (UniversalEnvelopingAlgebra.ι K r)) =
            localizedUEAIota K (hgl1CentralPowers K) (LieAlgebra.SemiDirectSum.inr _ r) -
              hgl1HeisIncl K (gl1OscillatorLieHom K r) := by
          simp [hgl1InvHom, hgl1FacLeft, hgl1ShiftedLieHom]
        rw [h1, map_sub, hgl1FwdHom_iota, hgl1FwdHom_comp_heisIncl]
        simp
      · apply AlgHom.ext
        intro b
        change hgl1FwdHom K (hgl1InvHom K (hgl1FacRight K b)) = hgl1FacRight K b
        have h1 : hgl1InvHom K (hgl1FacRight K b) = hgl1HeisIncl K b := by
          simp [hgl1InvHom, hgl1FacRight]
        rw [h1, hgl1FwdHom_comp_heisIncl])
    (by
      apply centralOreLiftAlgHom_ext K
      intro a
      change hgl1InvHom K (hgl1FwdHom K (OreLocalization.numeratorRingHom a)) =
        OreLocalization.numeratorRingHom a
      refine TauCeti.UniversalEnvelopingAlgebra.induction_ι K (Hgl1LieAlgebra K)
        (p := fun x ↦ hgl1InvHom K (hgl1FwdHom K (OreLocalization.numeratorRingHom x)) =
          OreLocalization.numeratorRingHom x)
        (fun z ↦ by
          rw [← localizedUEAIota_apply, hgl1FwdHom_iota, map_add, map_add]
          have hinvL : ∀ x : UniversalEnvelopingAlgebra K K,
              hgl1InvHom K (hgl1FacLeft K x) =
                UniversalEnvelopingAlgebra.lift K (hgl1ShiftedLieHom K) x :=
            fun x ↦ by simp [hgl1InvHom, hgl1FacLeft]
          have hinvR : ∀ y : LocalizedHeisUEA K 1,
              hgl1InvHom K (hgl1FacRight K y) = hgl1HeisIncl K y :=
            fun y ↦ by simp [hgl1InvHom, hgl1FacRight]
          rw [hinvR, hinvL, hinvR, UniversalEnvelopingAlgebra.lift_ι_apply, hgl1HeisIncl_iota]
          change localizedUEAIota K (hgl1CentralPowers K) (LieAlgebra.SemiDirectSum.inl _ z.left) +
              (localizedUEAIota K (hgl1CentralPowers K) (LieAlgebra.SemiDirectSum.inr _ z.right) -
                hgl1HeisIncl K (gl1OscillatorLieHom K z.right)) +
              hgl1HeisIncl K (gl1OscillatorLieHom K z.right) =
            localizedUEAIota K (hgl1CentralPowers K) z
          rw [add_assoc, sub_add_cancel, ← map_add]
          congr 1
          ext <;> simp)
        (fun r ↦ by
          have h1 : hgl1FwdHom K (OreLocalization.numeratorRingHom (algebraMap K _ r)) =
              algebraMap K _ r := (hgl1FwdHom K).commutes r
          rw [h1, AlgHom.commutes]
          rfl)
        (fun x y hx hy ↦ by simp only [map_add, hx, hy])
        (fun x y hx hy ↦ by simp only [map_mul, hx, hy])
        a)

@[simp]
theorem hgl1UEAFactorizationEquiv_locHgl1X :
    hgl1UEAFactorizationEquiv K (locHgl1X K) =
      (1 : UniversalEnvelopingAlgebra K K) ⊗ₜ[K] locHeisX K 1 0 0 := by
  rw [locHgl1X_def]
  change hgl1FwdHom K (localizedUEAIota K (hgl1CentralPowers K) (hgl1X K)) = _
  rw [hgl1FwdHom_iota]
  simp [hgl1X_def, locHeisX_def, hgl1FacRight]

@[simp]
theorem hgl1UEAFactorizationEquiv_locHgl1Y :
    hgl1UEAFactorizationEquiv K (locHgl1Y K) =
      (1 : UniversalEnvelopingAlgebra K K) ⊗ₜ[K] locHeisY K 1 0 0 := by
  rw [locHgl1Y_def]
  change hgl1FwdHom K (localizedUEAIota K (hgl1CentralPowers K) (hgl1Y K)) = _
  rw [hgl1FwdHom_iota]
  simp [hgl1Y_def, locHeisY_def, hgl1FacRight]

@[simp]
theorem hgl1UEAFactorizationEquiv_locHgl1C :
    hgl1UEAFactorizationEquiv K (locHgl1C K) =
      (1 : UniversalEnvelopingAlgebra K K) ⊗ₜ[K] locHeisC K 1 := by
  rw [locHgl1C_def]
  change hgl1FwdHom K (localizedUEAIota K (hgl1CentralPowers K) (hgl1C K)) = _
  rw [hgl1FwdHom_iota]
  simp [hgl1C_def, locHeisC_def, hgl1FacRight]

@[simp]
theorem hgl1UEAFactorizationEquiv_hgl1CInv :
    hgl1UEAFactorizationEquiv K (hgl1CInv K) =
      (1 : UniversalEnvelopingAlgebra K K) ⊗ₜ[K] heisCInv K 1 := by
  rw [← hgl1HeisIncl_heisCInv K]
  change hgl1FwdHom K (hgl1HeisIncl K (heisCInv K 1)) = _
  rw [hgl1FwdHom_comp_heisIncl]
  rfl

theorem hgl1UEAFactorizationEquiv_symm_ι_tmul_one :
    (hgl1UEAFactorizationEquiv K).symm
        (UniversalEnvelopingAlgebra.ι K (1 : K) ⊗ₜ[K] (1 : LocalizedHeisUEA K 1)) =
      hgl1HTilde (K := K) := by
  change hgl1InvHom K (hgl1FacLeft K (UniversalEnvelopingAlgebra.ι K (1 : K))) =
    hgl1HTilde (K := K)
  simp [hgl1InvHom, hgl1FacLeft, hgl1ShiftedLieHom_one]

@[simp]
theorem hgl1UEAFactorizationEquiv_hgl1HTilde :
    hgl1UEAFactorizationEquiv K (hgl1HTilde (K := K)) =
      UniversalEnvelopingAlgebra.ι K (1 : K) ⊗ₜ[K] (1 : LocalizedHeisUEA K 1) := by
  rw [← hgl1UEAFactorizationEquiv_symm_ι_tmul_one K, AlgEquiv.apply_symm_apply]

/-- Tensor-product `𝔥𝔤𝔩₁`-representation constructed via `hgl1UEAFactorizationEquiv` from a
`𝔤𝔩₁`-representation on `M` and a Heisenberg `ℋ^{(1)}`-representation on `W` with invertible
central action `C ↦ uC` (`main.tex` Section 3, L887–894). -/
noncomputable def hgl1TensorRep {M W : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup W] [Module K W]
    (ρG : K →ₗ⁅K⁆ Module.End K M)
    (ρH : MatrixHeisenberg K 1 →ₗ⁅K⁆ Module.End K W)
    (uC : (Module.End K W)ˣ) (hC : ρH heisC = uC) :
    Hgl1LieAlgebra K →ₗ⁅K⁆ Module.End K (M ⊗[K] W) :=
  let liftG : UniversalEnvelopingAlgebra K K →ₐ[K] Module.End K M :=
    UniversalEnvelopingAlgebra.lift K ρG
  let liftH0 : UniversalEnvelopingAlgebra K (MatrixHeisenberg K 1) →ₐ[K] Module.End K W :=
    UniversalEnvelopingAlgebra.lift K ρH
  have hC0 : liftH0 (heisUEACentral K 1) = uC := by
    simp [liftH0, heisUEACentral_def, hC]
  let liftH : LocalizedHeisUEA K 1 →ₐ[K] Module.End K W :=
    centralOreLiftAlgHom K liftH0 (centralPowersUnitHom liftH0.toMonoidHom uC hC0)
      (fun s ↦ (centralPowersUnitHom_coe liftH0.toMonoidHom uC hC0 s).symm)
  let actL : UniversalEnvelopingAlgebra K K →ₐ[K] Module.End K (M ⊗[K] W) :=
    { toFun := fun a ↦ TensorProduct.map (liftG a) LinearMap.id
      map_one' := by ext m w; simp
      map_mul' := fun a b ↦ by ext m w; simp [mul_apply_eq_comp, map_mul]
      map_zero' := by ext m w; simp
      map_add' := fun a b ↦ by ext m w; simp [TensorProduct.add_tmul]
      commutes' := fun r ↦ by
        ext m w; simp [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul] }
  let actR : LocalizedHeisUEA K 1 →ₐ[K] Module.End K (M ⊗[K] W) :=
    { toFun := fun b ↦ TensorProduct.map LinearMap.id (liftH b)
      map_one' := by ext m w; simp
      map_mul' := fun a b ↦ by ext m w; simp [mul_apply_eq_comp, map_mul]
      map_zero' := by ext m w; simp
      map_add' := fun a b ↦ by ext m w; simp [TensorProduct.tmul_add]
      commutes' := fun r ↦ by
        ext m w; simp [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul] }
  have hcomm : ∀ a b, Commute (actL a) (actR b) := fun a b ↦ by
    ext m w; simp [actL, actR, mul_apply_eq_comp]
  let algAct : LocalizedHgl1UEA K →ₐ[K] Module.End K (M ⊗[K] W) :=
    (Algebra.TensorProduct.lift actL actR hcomm).comp (hgl1UEAFactorizationEquiv K).toAlgHom
  (algAct : LocalizedHgl1UEA K →ₗ⁅K⁆ Module.End K (M ⊗[K] W)).comp
    (localizedUEAIota K (hgl1CentralPowers K))

/-- Conversely, every `𝔥𝔤𝔩₁`-representation `ρ` with invertible central action `C ↦ uC`
canonically decomposes into a commuting pair of `𝔤𝔩₁` and `ℋ^{(1)}` representations on `V`
(`main.tex` Section 3, L887–894). -/
noncomputable def hgl1DecomposeRep {V : Type*} [AddCommGroup V] [Module K V]
    (ρ : Hgl1LieAlgebra K →ₗ⁅K⁆ Module.End K V)
    (uC : (Module.End K V)ˣ) (hC : ρ (hgl1C K) = uC) :
    (K →ₗ⁅K⁆ Module.End K V) × (MatrixHeisenberg K 1 →ₗ⁅K⁆ Module.End K V) :=
  let lift0 : UniversalEnvelopingAlgebra K (Hgl1LieAlgebra K) →ₐ[K] Module.End K V :=
    UniversalEnvelopingAlgebra.lift K ρ
  have hC0 : lift0 (hgl1UEACentral K) = uC := by simp [lift0, hgl1UEACentral_def, hC]
  let liftLoc : LocalizedHgl1UEA K →ₐ[K] Module.End K V :=
    centralOreLiftAlgHom K lift0 (centralPowersUnitHom lift0.toMonoidHom uC hC0)
      (fun s ↦ (centralPowersUnitHom_coe lift0.toMonoidHom uC hC0 s).symm)
  let compFac : Hgl1FactorizedUEA K →ₐ[K] Module.End K V :=
    liftLoc.comp (hgl1UEAFactorizationEquiv K).symm.toAlgHom
  ( (compFac.comp (hgl1FacLeft K) : _ →ₗ⁅K⁆ Module.End K V).comp (UniversalEnvelopingAlgebra.ι K),
    (compFac.comp (hgl1FacRight K) : _ →ₗ⁅K⁆ Module.End K V).comp
      (localizedUEAIota K (heisCentralPowers K 1)) )

/-- The two factor representations extracted by `hgl1DecomposeRep` commute on `V`. -/
theorem hgl1DecomposeRep_commute {V : Type*} [AddCommGroup V] [Module K V]
    (ρ : Hgl1LieAlgebra K →ₗ⁅K⁆ Module.End K V)
    (uC : (Module.End K V)ˣ) (hC : ρ (hgl1C K) = uC)
    (r : K) (u : MatrixHeisenberg K 1) :
    Commute ((hgl1DecomposeRep K ρ uC hC).1 r) ((hgl1DecomposeRep K ρ uC hC).2 u) := by
  let lift0 : UniversalEnvelopingAlgebra K (Hgl1LieAlgebra K) →ₐ[K] Module.End K V :=
    UniversalEnvelopingAlgebra.lift K ρ
  have hC0 : lift0 (hgl1UEACentral K) = uC := by simp [lift0, hgl1UEACentral_def, hC]
  let liftLoc : LocalizedHgl1UEA K →ₐ[K] Module.End K V :=
    centralOreLiftAlgHom K lift0 (centralPowersUnitHom lift0.toMonoidHom uC hC0)
      (fun s ↦ (centralPowersUnitHom_coe lift0.toMonoidHom uC hC0 s).symm)
  let compFac : Hgl1FactorizedUEA K →ₐ[K] Module.End K V :=
    liftLoc.comp (hgl1UEAFactorizationEquiv K).symm.toAlgHom
  have htmul : Commute
      (hgl1FacLeft K (UniversalEnvelopingAlgebra.ι K r))
      (hgl1FacRight K (localizedUEAIota K (heisCentralPowers K 1) u)) := by
    change _ * _ = _ * _
    simp only [hgl1FacLeft, hgl1FacRight, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      one_mul]
  exact htmul.map compFac

end RankOneUEAFactorization

end Papers.arxiv_2412_11604
