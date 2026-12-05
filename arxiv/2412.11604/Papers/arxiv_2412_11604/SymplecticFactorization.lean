module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Gerasimov, D. R. Lebedev, S. V.
   Oblezin, "The Hecke-Baxter operators via Heisenberg group extensions", arXiv:2412.11604,
   https://arxiv.org/abs/2412.11604. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11604.SymplecticOscillator

/-!
# UEA Ore-Localization Factorization for `𝔥𝔰𝔭^L_{2n}` and `𝔥𝔰𝔭^R_{2n}` (Repaired Lemma 5.1)

This file formalizes the repaired single-sided **Lemma 5.1 (`\label{LEM1}`,
`main.tex` L1417–1470)** for both single-sided symplectic
Heisenberg extensions `HspLeftLieAlgebra R n = 𝔰𝔭_{2n}(R) ⋊_L ℋ^{(n)}` and
`HspRightLieAlgebra R n = 𝔰𝔭_{2n}(R) ⋊_R ℋ^{(n)}` over any commutative ring `R` with `2`
invertible:

1. A general semidirect UEA Ore-localization factorization equivalence for any Lie algebra `L`
   acting on `MatrixHeisenberg R n` via a derivation admitting an inner oscillator realization in
   `LocalizedHeisUEA R n`.
2. `hspLeftUEAFactorizationEquiv` and `hspRightUEAFactorizationEquiv`: the canonical `R`-algebra
   isomorphisms
   `LocalizedHspLeftUEA R n ≃ₐ[R] U(𝔰𝔭_{2n}(R)) ⊗[R] U(ℋ^{(n)})[C⁻¹]` and
   `LocalizedHspRightUEA R n ≃ₐ[R] U(𝔰𝔭_{2n}(R)) ⊗[R] U(ℋ^{(n)})[C⁻¹]`.
3. Explicit formulas for the shifted generators `hspLeftOscillatorAHat`, `hspLeftOscillatorBHat`,
   `hspLeftOscillatorCHat` and `hspRightOscillatorAHat`, `hspRightOscillatorBHat`,
   `hspRightOscillatorCHat` (including the repaired Weyl-ordering constants `±(n/2) δ_{ij}` and
   signs on `b^R, c^R`) and their images under the factorization equivalences.
4. `hspLeftTensorRep`, `hspRightTensorRep`, `hspLeftDecomposeRep`, and `hspRightDecomposeRep`:
   the induced representation correspondence between `𝔥𝔰𝔭^{L,R}_{2n}`-modules on which `C` acts
   invertibly and commuting pairs of `𝔰𝔭_{2n}(R)` and `ℋ^{(n)}` representations.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2412.11604`), Section 5:
- `\label{LEM1}`, L1417–1470: `hspLeftUEAFactorizationEquiv`,
  `hspRightUEAFactorizationEquiv`, `hspLeftOscillatorAHat`, `hspLeftOscillatorBHat`,
  `hspLeftOscillatorCHat`, `hspRightOscillatorAHat`, `hspRightOscillatorBHat`,
  `hspRightOscillatorCHat`, `hspLeftTensorRep`, `hspRightTensorRep`, `hspLeftDecomposeRep`,
  `hspRightDecomposeRep`.
-/

public section

namespace Papers.arxiv_2412_11604

open Matrix Algebra.TensorProduct OreLocalization
open scoped TensorProduct

section AbstractSemidirectFactorization

attribute [local instance 100] LieRing.ofAssociativeRing

private abbrev SemidirectFacUEA (R : Type*) [CommRing R] (n : ℕ) (L : Type*)
    [LieRing L] [LieAlgebra R L] :=
  UniversalEnvelopingAlgebra R L ⊗[R] LocalizedHeisUEA R n

private noncomputable abbrev semidirectFacLeft (R : Type*) [CommRing R] (n : ℕ) (L : Type*)
    [LieRing L] [LieAlgebra R L] :
    UniversalEnvelopingAlgebra R L →ₐ[R] SemidirectFacUEA R n L :=
  Algebra.TensorProduct.includeLeft (R := R) (S := R)
    (A := UniversalEnvelopingAlgebra R L) (B := LocalizedHeisUEA R n)

private noncomputable abbrev semidirectFacRight (R : Type*) [CommRing R] (n : ℕ) (L : Type*)
    [LieRing L] [LieAlgebra R L] :
    LocalizedHeisUEA R n →ₐ[R] SemidirectFacUEA R n L :=
  Algebra.TensorProduct.includeRight (R := R)
    (A := UniversalEnvelopingAlgebra R L) (B := LocalizedHeisUEA R n)

variable {R : Type*} [CommRing R] {n : ℕ}
variable {L : Type*} [LieRing L] [LieAlgebra R L]
variable (δ : L →ₗ⁅R⁆ LieDerivation R (MatrixHeisenberg R n) (MatrixHeisenberg R n))
variable (φ : L →ₗ⁅R⁆ LocalizedHeisUEA R n)

private lemma semidirectFacLeft_lie_right (a : UniversalEnvelopingAlgebra R L)
    (b : LocalizedHeisUEA R n) :
    ⁅semidirectFacLeft R n L a, semidirectFacRight R n L b⁆ = 0 := by
  rw [LieRing.of_associative_ring_bracket]
  change (a ⊗ₜ[R] (1 : LocalizedHeisUEA R n)) * ((1 : UniversalEnvelopingAlgebra R L) ⊗ₜ[R] b) -
    ((1 : UniversalEnvelopingAlgebra R L) ⊗ₜ[R] b) * (a ⊗ₜ[R] (1 : LocalizedHeisUEA R n)) = 0
  simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, sub_self]

private lemma semidirectFacRight_lie_left (b : LocalizedHeisUEA R n)
    (a : UniversalEnvelopingAlgebra R L) :
    ⁅semidirectFacRight R n L b, semidirectFacLeft R n L a⁆ = 0 := by
  rw [← lie_skew, semidirectFacLeft_lie_right, neg_zero]

private lemma semidirectFacLeft_lie (x y : UniversalEnvelopingAlgebra R L) :
    ⁅semidirectFacLeft R n L x, semidirectFacLeft R n L y⁆ = semidirectFacLeft R n L ⁅x, y⁆ := by
  simp [LieRing.of_associative_ring_bracket, map_sub, map_mul]

private lemma semidirectFacRight_lie (x y : LocalizedHeisUEA R n) :
    ⁅semidirectFacRight R n L x, semidirectFacRight R n L y⁆ =
      semidirectFacRight R n L ⁅x, y⁆ := by
  simp [LieRing.of_associative_ring_bracket, map_sub, map_mul]

private noncomputable def semidirectToFacLieHom
    (hφ : ∀ M u, ⁅φ M, localizedUEAIota R (heisCentralPowers R n) u⁆ =
      localizedUEAIota R (heisCentralPowers R n) (δ M u)) :
    LieAlgebra.SemiDirectSum (MatrixHeisenberg R n) L δ →ₗ⁅R⁆ SemidirectFacUEA R n L where
  toFun z :=
    semidirectFacRight R n L (localizedUEAIota R (heisCentralPowers R n) z.left) +
      semidirectFacLeft R n L (UniversalEnvelopingAlgebra.ι R z.right) +
      semidirectFacRight R n L (φ z.right)
  map_add' z₁ z₂ := by
    simp only [LieAlgebra.SemiDirectSum.add_eq_mk, map_add]
    abel
  map_smul' r z := by
    simp only [LieAlgebra.SemiDirectSum.smul_eq_mk, map_smul, RingHom.id_apply, smul_add]
  map_lie' {z₁ z₂} := by
    set u₁ := z₁.left; set M₁ := z₁.right; set u₂ := z₂.left; set M₂ := z₂.right
    set ιH := localizedUEAIota R (heisCentralPowers R n)
    set ιL := UniversalEnvelopingAlgebra.ι R (L := L)
    have h1 : ⁅semidirectFacRight R n L (ιH u₁) + semidirectFacLeft R n L (ιL M₁) +
          semidirectFacRight R n L (φ M₁),
        semidirectFacRight R n L (ιH u₂) + semidirectFacLeft R n L (ιL M₂) +
          semidirectFacRight R n L (φ M₂)⁆ =
        semidirectFacRight R n L ⁅ιH u₁, ιH u₂⁆ + semidirectFacRight R n L ⁅φ M₁, ιH u₂⁆ +
          semidirectFacRight R n L ⁅ιH u₁, φ M₂⁆ + semidirectFacLeft R n L ⁅ιL M₁, ιL M₂⁆ +
          semidirectFacRight R n L ⁅φ M₁, φ M₂⁆ := by
      simp only [add_lie, lie_add, semidirectFacLeft_lie_right, semidirectFacRight_lie_left,
        semidirectFacLeft_lie, semidirectFacRight_lie, add_zero, zero_add]
      abel
    have h_u1u2 : ⁅ιH u₁, ιH u₂⁆ = ιH ⁅u₁, u₂⁆ := (ιH.map_lie u₁ u₂).symm
    have h_M1u2 : ⁅φ M₁, ιH u₂⁆ = ιH (δ M₁ u₂) := hφ M₁ u₂
    have h_u1M2 : ⁅ιH u₁, φ M₂⁆ = -ιH (δ M₂ u₁) := by
      rw [← lie_skew, hφ M₂ u₁]
    have h_M1M2_L : ⁅ιL M₁, ιL M₂⁆ = ιL ⁅M₁, M₂⁆ := (ιL.map_lie M₁ M₂).symm
    have h_M1M2_R : ⁅φ M₁, φ M₂⁆ = φ ⁅M₁, M₂⁆ := (φ.map_lie M₁ M₂).symm
    have hlhs : semidirectFacRight R n L (ιH ⁅z₁, z₂⁆.left) +
          semidirectFacLeft R n L (ιL ⁅z₁, z₂⁆.right) +
          semidirectFacRight R n L (φ ⁅z₁, z₂⁆.right) =
        semidirectFacRight R n L (ιH ⁅u₁, u₂⁆) + semidirectFacRight R n L (ιH (δ M₁ u₂)) +
          semidirectFacRight R n L (-ιH (δ M₂ u₁)) + semidirectFacLeft R n L (ιL ⁅M₁, M₂⁆) +
          semidirectFacRight R n L (φ ⁅M₁, M₂⁆) := by
      have hleft : ⁅z₁, z₂⁆.left = ⁅u₁, u₂⁆ + δ M₁ u₂ - δ M₂ u₁ := by
        simp [LieAlgebra.SemiDirectSum.lie_eq_mk, u₁, u₂, M₁, M₂]
      have hright : ⁅z₁, z₂⁆.right = ⁅M₁, M₂⁆ := by
        simp [LieAlgebra.SemiDirectSum.lie_eq_mk, M₁, M₂]
      rw [hleft, hright, map_sub, map_add, map_sub, map_add, map_neg]
      abel
    rw [h1, h_u1u2, h_M1u2, h_u1M2, h_M1M2_L, h_M1M2_R]
    exact hlhs

private noncomputable def semidirectFwdHom
    (hφ : ∀ M u, ⁅φ M, localizedUEAIota R (heisCentralPowers R n) u⁆ =
      localizedUEAIota R (heisCentralPowers R n) (δ M u))
    (cG : UniversalEnvelopingAlgebra R (LieAlgebra.SemiDirectSum (MatrixHeisenberg R n) L δ))
    [OreSet (Submonoid.powers cG)]
    (hcG : cG = UniversalEnvelopingAlgebra.ι R (LieAlgebra.SemiDirectSum.inl δ heisC)) :
    OreLocalization (Submonoid.powers cG)
        (UniversalEnvelopingAlgebra R (LieAlgebra.SemiDirectSum (MatrixHeisenberg R n) L δ)) →ₐ[R]
      SemidirectFacUEA R n L :=
  let f : UniversalEnvelopingAlgebra R (LieAlgebra.SemiDirectSum (MatrixHeisenberg R n) L δ) →ₐ[R]
      SemidirectFacUEA R n L :=
    UniversalEnvelopingAlgebra.lift R (semidirectToFacLieHom δ φ hφ)
  let uC : (SemidirectFacUEA R n L)ˣ :=
    Units.map (semidirectFacRight R n L).toMonoidHom (locHeisCUnit R n)
  have hfC : f cG = uC := by
    rw [hcG]
    change UniversalEnvelopingAlgebra.lift R (semidirectToFacLieHom δ φ hφ)
      (UniversalEnvelopingAlgebra.ι R (LieAlgebra.SemiDirectSum.inl δ heisC)) =
      semidirectFacRight R n L (locHeisCUnit R n : LocalizedHeisUEA R n)
    rw [UniversalEnvelopingAlgebra.lift_ι_apply, locHeisCUnit_val]
    simp [semidirectToFacLieHom, locHeisC_def]
  centralOreLiftAlgHom R f (centralPowersUnitHom f.toMonoidHom uC hfC)
    (fun s ↦ (centralPowersUnitHom_coe f.toMonoidHom uC hfC s).symm)

private lemma semidirectFwdHom_iota
    (hφ : ∀ M u, ⁅φ M, localizedUEAIota R (heisCentralPowers R n) u⁆ =
      localizedUEAIota R (heisCentralPowers R n) (δ M u))
    (cG : UniversalEnvelopingAlgebra R (LieAlgebra.SemiDirectSum (MatrixHeisenberg R n) L δ))
    [OreSet (Submonoid.powers cG)]
    (hcG : cG = UniversalEnvelopingAlgebra.ι R (LieAlgebra.SemiDirectSum.inl δ heisC))
    (z : LieAlgebra.SemiDirectSum (MatrixHeisenberg R n) L δ) :
    semidirectFwdHom δ φ hφ cG hcG (localizedUEAIota R (Submonoid.powers cG) z) =
      semidirectFacRight R n L (localizedUEAIota R (heisCentralPowers R n) z.left) +
        semidirectFacLeft R n L (UniversalEnvelopingAlgebra.ι R z.right) +
        semidirectFacRight R n L (φ z.right) := by
  simp [semidirectFwdHom, semidirectToFacLieHom]

private noncomputable def semidirectHeisIncl
    (cG : UniversalEnvelopingAlgebra R (LieAlgebra.SemiDirectSum (MatrixHeisenberg R n) L δ))
    [OreSet (Submonoid.powers cG)]
    (hcG : cG = UniversalEnvelopingAlgebra.ι R (LieAlgebra.SemiDirectSum.inl δ heisC)) :
    LocalizedHeisUEA R n →ₐ[R]
      OreLocalization (Submonoid.powers cG)
        (UniversalEnvelopingAlgebra R (LieAlgebra.SemiDirectSum (MatrixHeisenberg R n) L δ)) :=
  let f : UniversalEnvelopingAlgebra R (MatrixHeisenberg R n) →ₐ[R]
      OreLocalization (Submonoid.powers cG)
        (UniversalEnvelopingAlgebra R (LieAlgebra.SemiDirectSum (MatrixHeisenberg R n) L δ)) :=
    UniversalEnvelopingAlgebra.lift R
      ((localizedUEAIota R (Submonoid.powers cG)).comp (LieAlgebra.SemiDirectSum.inl δ))
  let uCG : (OreLocalization (Submonoid.powers cG)
      (UniversalEnvelopingAlgebra R (LieAlgebra.SemiDirectSum (MatrixHeisenberg R n) L δ)))ˣ :=
    OreLocalization.numeratorUnit (⟨cG, Submonoid.mem_powers cG⟩ : Submonoid.powers cG)
  have hfC : f (heisUEACentral R n) = uCG := by
    rw [heisUEACentral_def]
    change UniversalEnvelopingAlgebra.lift R _ (UniversalEnvelopingAlgebra.ι R heisC) =
      OreLocalization.numeratorRingHom cG
    rw [UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.comp_apply, localizedUEAIota_apply]
    exact congrArg OreLocalization.numeratorRingHom hcG.symm
  centralOreLiftAlgHom R f (centralPowersUnitHom f.toMonoidHom uCG hfC)
    (fun s ↦ (centralPowersUnitHom_coe f.toMonoidHom uCG hfC s).symm)

private lemma semidirectHeisIncl_iota
    (cG : UniversalEnvelopingAlgebra R (LieAlgebra.SemiDirectSum (MatrixHeisenberg R n) L δ))
    [OreSet (Submonoid.powers cG)]
    (hcG : cG = UniversalEnvelopingAlgebra.ι R (LieAlgebra.SemiDirectSum.inl δ heisC))
    (u : MatrixHeisenberg R n) :
    semidirectHeisIncl δ cG hcG (localizedUEAIota R (heisCentralPowers R n) u) =
      localizedUEAIota R (Submonoid.powers cG) (LieAlgebra.SemiDirectSum.inl δ u) := by
  simp [semidirectHeisIncl]

private lemma semidirectFwdHom_comp_heisIncl
    (hφ : ∀ M u, ⁅φ M, localizedUEAIota R (heisCentralPowers R n) u⁆ =
      localizedUEAIota R (heisCentralPowers R n) (δ M u))
    (cG : UniversalEnvelopingAlgebra R (LieAlgebra.SemiDirectSum (MatrixHeisenberg R n) L δ))
    [OreSet (Submonoid.powers cG)]
    (hcG : cG = UniversalEnvelopingAlgebra.ι R (LieAlgebra.SemiDirectSum.inl δ heisC))
    (b : LocalizedHeisUEA R n) :
    semidirectFwdHom δ φ hφ cG hcG (semidirectHeisIncl δ cG hcG b) =
      semidirectFacRight R n L b := by
  have hcomp :
      (semidirectFwdHom δ φ hφ cG hcG).comp (semidirectHeisIncl δ cG hcG) =
        semidirectFacRight R n L := by
    apply centralOreLiftAlgHom_ext R
    intro a
    refine TauCeti.UniversalEnvelopingAlgebra.induction_ι R (MatrixHeisenberg R n)
      (p := fun x ↦ semidirectFwdHom δ φ hφ cG hcG
          (semidirectHeisIncl δ cG hcG (OreLocalization.numeratorRingHom x)) =
        semidirectFacRight R n L (OreLocalization.numeratorRingHom x))
      (fun u ↦ by
        rw [← localizedUEAIota_apply, semidirectHeisIncl_iota, semidirectFwdHom_iota]
        simp)
      (fun r ↦ by
        have h1 : semidirectHeisIncl δ cG hcG
            (OreLocalization.numeratorRingHom (algebraMap R _ r)) = algebraMap R _ r :=
          (semidirectHeisIncl δ cG hcG).commutes r
        rw [h1, AlgHom.commutes]
        exact ((semidirectFacRight R n L).commutes r).symm)
      (fun x y hx hy ↦ by simp only [map_add, hx, hy])
      (fun x y hx hy ↦ by simp only [map_mul, hx, hy])
      a
  exact AlgHom.congr_fun hcomp b

private lemma semidirectShifted_commute_heisIncl
    (hφ : ∀ M u, ⁅φ M, localizedUEAIota R (heisCentralPowers R n) u⁆ =
      localizedUEAIota R (heisCentralPowers R n) (δ M u))
    (cG : UniversalEnvelopingAlgebra R (LieAlgebra.SemiDirectSum (MatrixHeisenberg R n) L δ))
    [OreSet (Submonoid.powers cG)]
    (hcG : cG = UniversalEnvelopingAlgebra.ι R (LieAlgebra.SemiDirectSum.inl δ heisC))
    (M : L) (b : LocalizedHeisUEA R n) :
    Commute
      (localizedUEAIota R (Submonoid.powers cG) (LieAlgebra.SemiDirectSum.inr δ M) -
        semidirectHeisIncl δ cG hcG (φ M))
      (semidirectHeisIncl δ cG hcG b) := by
  set ψM := localizedUEAIota R (Submonoid.powers cG) (LieAlgebra.SemiDirectSum.inr δ M) -
    semidirectHeisIncl δ cG hcG (φ M)
  have hgen : ∀ u : MatrixHeisenberg R n,
      Commute ψM (semidirectHeisIncl δ cG hcG (localizedUEAIota R (heisCentralPowers R n) u)) := by
    intro u
    refine sub_eq_zero.mp ?_
    rw [← LieRing.of_associative_ring_bracket]
    have h1 : ⁅localizedUEAIota R (Submonoid.powers cG) (LieAlgebra.SemiDirectSum.inr δ M),
        localizedUEAIota R (Submonoid.powers cG) (LieAlgebra.SemiDirectSum.inl δ u)⁆ =
        localizedUEAIota R (Submonoid.powers cG) (LieAlgebra.SemiDirectSum.inl δ (δ M u)) := by
      rw [← LieHom.map_lie]
      congr 1
      ext <;> simp [LieAlgebra.SemiDirectSum.lie_eq_mk]
    have h2 : ⁅semidirectHeisIncl δ cG hcG (φ M),
        semidirectHeisIncl δ cG hcG (localizedUEAIota R (heisCentralPowers R n) u)⁆ =
        localizedUEAIota R (Submonoid.powers cG) (LieAlgebra.SemiDirectSum.inl δ (δ M u)) := by
      have hlie : ⁅semidirectHeisIncl δ cG hcG (φ M),
          semidirectHeisIncl δ cG hcG (localizedUEAIota R (heisCentralPowers R n) u)⁆ =
          semidirectHeisIncl δ cG hcG ⁅φ M, localizedUEAIota R (heisCentralPowers R n) u⁆ := by
        simp [LieRing.of_associative_ring_bracket, map_sub, map_mul]
      rw [hlie, hφ M u, semidirectHeisIncl_iota]
    rw [sub_lie, semidirectHeisIncl_iota, h1, ← semidirectHeisIncl_iota δ cG hcG u, h2, sub_self]
  have hnum : ∀ y : UniversalEnvelopingAlgebra R (MatrixHeisenberg R n),
      Commute ψM (semidirectHeisIncl δ cG hcG (OreLocalization.numeratorRingHom y)) := by
    intro y
    refine TauCeti.UniversalEnvelopingAlgebra.induction_ι R (MatrixHeisenberg R n)
      (p := fun z ↦ Commute ψM (semidirectHeisIncl δ cG hcG (OreLocalization.numeratorRingHom z)))
      (fun u ↦ by rw [← localizedUEAIota_apply]; exact hgen u)
      (fun r ↦ by
        have hmap : semidirectHeisIncl δ cG hcG
            (OreLocalization.numeratorRingHom (algebraMap R _ r)) = algebraMap R _ r :=
          (semidirectHeisIncl δ cG hcG).commutes r
        rw [hmap]; exact (Algebra.commutes r _).symm)
      (fun x z hx hz ↦ by rw [map_add, map_add]; exact hx.add_right hz)
      (fun x z hx hz ↦ by rw [map_mul, map_mul]; exact hx.mul_right hz)
      y
  induction b using OreLocalization.ind with | _ y s =>
  have hmul : semidirectHeisIncl δ cG hcG (OreLocalization.numeratorRingHom (s : _)) *
      semidirectHeisIncl δ cG hcG (y /ₒ s) =
      semidirectHeisIncl δ cG hcG (OreLocalization.numeratorRingHom y) := by
    rw [← map_mul, OreLocalization.numeratorRingHom_apply, OreLocalization.mul_cancel,
      ← OreLocalization.numeratorRingHom_apply]
  have hs_unit : IsUnit (semidirectHeisIncl δ cG hcG
      (OreLocalization.numeratorRingHom (S := heisCentralPowers R n) (s : _))) :=
    ((OreLocalization.numeratorUnit s).isUnit).map (semidirectHeisIncl δ cG hcG).toMonoidHom
  refine hs_unit.mul_right_inj.mp ?_
  calc
    semidirectHeisIncl δ cG hcG (OreLocalization.numeratorRingHom (s : _)) *
        (ψM * semidirectHeisIncl δ cG hcG (y /ₒ s))
        = ψM * (semidirectHeisIncl δ cG hcG (OreLocalization.numeratorRingHom (s : _)) *
            semidirectHeisIncl δ cG hcG (y /ₒ s)) := by
          rw [← mul_assoc, ← (hnum (s : _)).eq, mul_assoc]
    _ = ψM * semidirectHeisIncl δ cG hcG (OreLocalization.numeratorRingHom y) := by rw [hmul]
    _ = semidirectHeisIncl δ cG hcG (OreLocalization.numeratorRingHom y) * ψM := (hnum y).eq
    _ = semidirectHeisIncl δ cG hcG (OreLocalization.numeratorRingHom (s : _)) *
          (semidirectHeisIncl δ cG hcG (y /ₒ s) * ψM) := by rw [← hmul, mul_assoc]

private noncomputable def semidirectShiftedLieHom
    (hφ : ∀ M u, ⁅φ M, localizedUEAIota R (heisCentralPowers R n) u⁆ =
      localizedUEAIota R (heisCentralPowers R n) (δ M u))
    (cG : UniversalEnvelopingAlgebra R (LieAlgebra.SemiDirectSum (MatrixHeisenberg R n) L δ))
    [OreSet (Submonoid.powers cG)]
    (hcG : cG = UniversalEnvelopingAlgebra.ι R (LieAlgebra.SemiDirectSum.inl δ heisC)) :
    L →ₗ⁅R⁆ OreLocalization (Submonoid.powers cG)
      (UniversalEnvelopingAlgebra R (LieAlgebra.SemiDirectSum (MatrixHeisenberg R n) L δ)) where
  toFun M :=
    localizedUEAIota R (Submonoid.powers cG) (LieAlgebra.SemiDirectSum.inr δ M) -
      semidirectHeisIncl δ cG hcG (φ M)
  map_add' M₁ M₂ := by simp only [map_add]; abel
  map_smul' r M := by simp only [map_smul, RingHom.id_apply, smul_sub]
  map_lie' {M₁ M₂} := by
    set a₁ := localizedUEAIota R (Submonoid.powers cG) (LieAlgebra.SemiDirectSum.inr δ M₁)
    set b₁ := semidirectHeisIncl δ cG hcG (φ M₁)
    set a₂ := localizedUEAIota R (Submonoid.powers cG) (LieAlgebra.SemiDirectSum.inr δ M₂)
    set b₂ := semidirectHeisIncl δ cG hcG (φ M₂)
    have hcomm1 : ⁅a₁ - b₁, b₂⁆ = 0 := by
      rw [LieRing.of_associative_ring_bracket]
      exact sub_eq_zero.mpr (semidirectShifted_commute_heisIncl δ φ hφ cG hcG M₁ (φ M₂)).eq
    have hcomm2 : ⁅b₁, a₂ - b₂⁆ = 0 := by
      rw [LieRing.of_associative_ring_bracket]
      exact sub_eq_zero.mpr (semidirectShifted_commute_heisIncl δ φ hφ cG hcG M₂ (φ M₁)).symm.eq
    have hb1a2 : ⁅b₁, a₂⁆ = ⁅b₁, b₂⁆ := sub_eq_zero.mp (by rw [← lie_sub]; exact hcomm2)
    have ha : ⁅a₁, a₂⁆ =
        localizedUEAIota R (Submonoid.powers cG) (LieAlgebra.SemiDirectSum.inr δ ⁅M₁, M₂⁆) := by
      rw [← LieHom.map_lie, ← LieHom.map_lie]
    have hb : ⁅b₁, b₂⁆ = semidirectHeisIncl δ cG hcG (φ ⁅M₁, M₂⁆) := by
      have hlie : ⁅b₁, b₂⁆ = semidirectHeisIncl δ cG hcG ⁅φ M₁, φ M₂⁆ := by
        simp [b₁, b₂, LieRing.of_associative_ring_bracket, map_sub, map_mul]
      rw [hlie, ← φ.map_lie]
    calc
      localizedUEAIota R (Submonoid.powers cG) (LieAlgebra.SemiDirectSum.inr δ ⁅M₁, M₂⁆) -
          semidirectHeisIncl δ cG hcG (φ ⁅M₁, M₂⁆)
          = ⁅a₁, a₂⁆ - ⁅b₁, b₂⁆ := by rw [ha, hb]
      _ = ⁅a₁, a₂⁆ - ⁅b₁, a₂⁆ - 0 := by rw [hb1a2, sub_zero]
      _ = ⁅a₁ - b₁, a₂⁆ - ⁅a₁ - b₁, b₂⁆ := by rw [sub_lie, hcomm1]
      _ = ⁅a₁ - b₁, a₂ - b₂⁆ := (lie_sub _ _ _).symm

private noncomputable def semidirectInvHom
    (hφ : ∀ M u, ⁅φ M, localizedUEAIota R (heisCentralPowers R n) u⁆ =
      localizedUEAIota R (heisCentralPowers R n) (δ M u))
    (cG : UniversalEnvelopingAlgebra R (LieAlgebra.SemiDirectSum (MatrixHeisenberg R n) L δ))
    [OreSet (Submonoid.powers cG)]
    (hcG : cG = UniversalEnvelopingAlgebra.ι R (LieAlgebra.SemiDirectSum.inl δ heisC)) :
    SemidirectFacUEA R n L →ₐ[R]
      OreLocalization (Submonoid.powers cG)
        (UniversalEnvelopingAlgebra R (LieAlgebra.SemiDirectSum (MatrixHeisenberg R n) L δ)) :=
  Algebra.TensorProduct.lift
    (UniversalEnvelopingAlgebra.lift R (semidirectShiftedLieHom δ φ hφ cG hcG))
    (semidirectHeisIncl δ cG hcG)
    (fun a b ↦ by
      refine TauCeti.UniversalEnvelopingAlgebra.induction_ι R L
        (p := fun x ↦ Commute
          (UniversalEnvelopingAlgebra.lift R (semidirectShiftedLieHom δ φ hφ cG hcG) x)
          (semidirectHeisIncl δ cG hcG b))
        (fun M ↦ by
          rw [UniversalEnvelopingAlgebra.lift_ι_apply]
          exact semidirectShifted_commute_heisIncl δ φ hφ cG hcG M b)
        (fun r ↦ by rw [AlgHom.commutes]; exact Algebra.commutes r _)
        (fun x y hx hy ↦ by rw [map_add]; exact hx.add_left hy)
        (fun x y hx hy ↦ by rw [map_mul]; exact hx.mul_left hy)
        a)

private noncomputable def semidirectHeisUEAFactorizationEquiv
    (hφ : ∀ M u, ⁅φ M, localizedUEAIota R (heisCentralPowers R n) u⁆ =
      localizedUEAIota R (heisCentralPowers R n) (δ M u))
    (cG : UniversalEnvelopingAlgebra R (LieAlgebra.SemiDirectSum (MatrixHeisenberg R n) L δ))
    [OreSet (Submonoid.powers cG)]
    (hcG : cG = UniversalEnvelopingAlgebra.ι R (LieAlgebra.SemiDirectSum.inl δ heisC)) :
    OreLocalization (Submonoid.powers cG)
        (UniversalEnvelopingAlgebra R (LieAlgebra.SemiDirectSum (MatrixHeisenberg R n) L δ)) ≃ₐ[R]
      SemidirectFacUEA R n L :=
  AlgEquiv.ofAlgHom (semidirectFwdHom δ φ hφ cG hcG) (semidirectInvHom δ φ hφ cG hcG)
    (by
      apply Algebra.TensorProduct.ext
      · apply UniversalEnvelopingAlgebra.hom_ext
        apply LieHom.ext
        intro M
        change semidirectFwdHom δ φ hφ cG hcG
            (semidirectInvHom δ φ hφ cG hcG
              (semidirectFacLeft R n L (UniversalEnvelopingAlgebra.ι R M))) =
          semidirectFacLeft R n L (UniversalEnvelopingAlgebra.ι R M)
        have h1 : semidirectInvHom δ φ hφ cG hcG
            (semidirectFacLeft R n L (UniversalEnvelopingAlgebra.ι R M)) =
            localizedUEAIota R (Submonoid.powers cG) (LieAlgebra.SemiDirectSum.inr δ M) -
              semidirectHeisIncl δ cG hcG (φ M) := by
          simp [semidirectInvHom, semidirectFacLeft, semidirectShiftedLieHom]
        rw [h1, map_sub, semidirectFwdHom_iota, semidirectFwdHom_comp_heisIncl]
        simp
      · apply AlgHom.ext
        intro b
        change semidirectFwdHom δ φ hφ cG hcG
            (semidirectInvHom δ φ hφ cG hcG (semidirectFacRight R n L b)) =
          semidirectFacRight R n L b
        have h1 : semidirectInvHom δ φ hφ cG hcG (semidirectFacRight R n L b) =
            semidirectHeisIncl δ cG hcG b := by
          simp [semidirectInvHom, semidirectFacRight]
        rw [h1, semidirectFwdHom_comp_heisIncl])
    (by
      apply centralOreLiftAlgHom_ext R
      intro a
      change semidirectInvHom δ φ hφ cG hcG
          (semidirectFwdHom δ φ hφ cG hcG (OreLocalization.numeratorRingHom a)) =
        OreLocalization.numeratorRingHom a
      refine TauCeti.UniversalEnvelopingAlgebra.induction_ι R
        (LieAlgebra.SemiDirectSum (MatrixHeisenberg R n) L δ)
        (p := fun x ↦ semidirectInvHom δ φ hφ cG hcG
            (semidirectFwdHom δ φ hφ cG hcG (OreLocalization.numeratorRingHom x)) =
          OreLocalization.numeratorRingHom x)
        (fun z ↦ by
          rw [← localizedUEAIota_apply, semidirectFwdHom_iota, map_add, map_add]
          have hinvL : ∀ x : UniversalEnvelopingAlgebra R L,
              semidirectInvHom δ φ hφ cG hcG (semidirectFacLeft R n L x) =
                UniversalEnvelopingAlgebra.lift R (semidirectShiftedLieHom δ φ hφ cG hcG) x :=
            fun x ↦ by simp [semidirectInvHom, semidirectFacLeft]
          have hinvR : ∀ y : LocalizedHeisUEA R n,
              semidirectInvHom δ φ hφ cG hcG (semidirectFacRight R n L y) =
                semidirectHeisIncl δ cG hcG y :=
            fun y ↦ by simp [semidirectInvHom, semidirectFacRight]
          rw [hinvR, hinvL, hinvR, UniversalEnvelopingAlgebra.lift_ι_apply,
            semidirectHeisIncl_iota]
          change localizedUEAIota R (Submonoid.powers cG) (LieAlgebra.SemiDirectSum.inl δ z.left) +
              (localizedUEAIota R (Submonoid.powers cG) (LieAlgebra.SemiDirectSum.inr δ z.right) -
                semidirectHeisIncl δ cG hcG (φ z.right)) +
              semidirectHeisIncl δ cG hcG (φ z.right) =
            localizedUEAIota R (Submonoid.powers cG) z
          rw [add_assoc, sub_add_cancel, ← map_add]
          congr 1
          ext <;> simp)
        (fun r ↦ by
          have h1 : semidirectFwdHom δ φ hφ cG hcG
              (OreLocalization.numeratorRingHom (algebraMap R _ r)) = algebraMap R _ r :=
            (semidirectFwdHom δ φ hφ cG hcG).commutes r
          rw [h1, AlgHom.commutes]
          rfl)
        (fun x y hx hy ↦ by simp only [map_add, hx, hy])
        (fun x y hx hy ↦ by simp only [map_mul, hx, hy])
        a)

private lemma semidirectHeisUEAFactorizationEquiv_shifted
    (hφ : ∀ M u, ⁅φ M, localizedUEAIota R (heisCentralPowers R n) u⁆ =
      localizedUEAIota R (heisCentralPowers R n) (δ M u))
    (cG : UniversalEnvelopingAlgebra R (LieAlgebra.SemiDirectSum (MatrixHeisenberg R n) L δ))
    [OreSet (Submonoid.powers cG)]
    (hcG : cG = UniversalEnvelopingAlgebra.ι R (LieAlgebra.SemiDirectSum.inl δ heisC))
    (M : L) :
    semidirectHeisUEAFactorizationEquiv δ φ hφ cG hcG
        (localizedUEAIota R (Submonoid.powers cG) (LieAlgebra.SemiDirectSum.inr δ M) -
          semidirectHeisIncl δ cG hcG (φ M)) =
      UniversalEnvelopingAlgebra.ι R M ⊗ₜ[R] (1 : LocalizedHeisUEA R n) := by
  change semidirectFwdHom δ φ hφ cG hcG
      (localizedUEAIota R (Submonoid.powers cG) (LieAlgebra.SemiDirectSum.inr δ M) -
        semidirectHeisIncl δ cG hcG (φ M)) = _
  rw [map_sub, semidirectFwdHom_iota, semidirectFwdHom_comp_heisIncl]
  simp [semidirectFacLeft]

private lemma semidirectHeisIncl_heisCInv
    (cG : UniversalEnvelopingAlgebra R (LieAlgebra.SemiDirectSum (MatrixHeisenberg R n) L δ))
    [OreSet (Submonoid.powers cG)]
    (hcG : cG = UniversalEnvelopingAlgebra.ι R (LieAlgebra.SemiDirectSum.inl δ heisC))
    (cInv : OreLocalization (Submonoid.powers cG)
      (UniversalEnvelopingAlgebra R (LieAlgebra.SemiDirectSum (MatrixHeisenberg R n) L δ)))
    (hcInv : localizedUEAIota R (Submonoid.powers cG)
        (LieAlgebra.SemiDirectSum.inl δ heisC) * cInv = 1) :
    semidirectHeisIncl δ cG hcG (heisCInv R n) = cInv := by
  have hu : IsUnit (semidirectHeisIncl δ cG hcG (locHeisC R n)) := by
    rw [← locHeisCUnit_val]
    exact (locHeisCUnit R n).isUnit.map (semidirectHeisIncl δ cG hcG).toMonoidHom
  refine hu.mul_right_inj.mp ?_
  rw [← map_mul, locHeisC_mul_heisCInv, map_one]
  have hC : semidirectHeisIncl δ cG hcG (locHeisC R n) =
      localizedUEAIota R (Submonoid.powers cG) (LieAlgebra.SemiDirectSum.inl δ heisC) := by
    rw [locHeisC_def, semidirectHeisIncl_iota]
  rw [hC, hcInv]

private noncomputable def semidirectTensorRep
    (hφ : ∀ M u, ⁅φ M, localizedUEAIota R (heisCentralPowers R n) u⁆ =
      localizedUEAIota R (heisCentralPowers R n) (δ M u))
    (cG : UniversalEnvelopingAlgebra R (LieAlgebra.SemiDirectSum (MatrixHeisenberg R n) L δ))
    [OreSet (Submonoid.powers cG)]
    (hcG : cG = UniversalEnvelopingAlgebra.ι R (LieAlgebra.SemiDirectSum.inl δ heisC))
    {M W : Type*} [AddCommGroup M] [Module R M] [AddCommGroup W] [Module R W]
    (ρL : L →ₗ⁅R⁆ Module.End R M)
    (ρH : MatrixHeisenberg R n →ₗ⁅R⁆ Module.End R W)
    (uC : (Module.End R W)ˣ) (hC : ρH heisC = uC) :
    LieAlgebra.SemiDirectSum (MatrixHeisenberg R n) L δ →ₗ⁅R⁆ Module.End R (M ⊗[R] W) :=
  let liftL : UniversalEnvelopingAlgebra R L →ₐ[R] Module.End R M :=
    UniversalEnvelopingAlgebra.lift R ρL
  let liftH0 : UniversalEnvelopingAlgebra R (MatrixHeisenberg R n) →ₐ[R] Module.End R W :=
    UniversalEnvelopingAlgebra.lift R ρH
  have hC0 : liftH0 (heisUEACentral R n) = uC := by
    simp [liftH0, heisUEACentral_def, hC]
  let liftH : LocalizedHeisUEA R n →ₐ[R] Module.End R W :=
    centralOreLiftAlgHom R liftH0 (centralPowersUnitHom liftH0.toMonoidHom uC hC0)
      (fun s ↦ (centralPowersUnitHom_coe liftH0.toMonoidHom uC hC0 s).symm)
  let actL : UniversalEnvelopingAlgebra R L →ₐ[R] Module.End R (M ⊗[R] W) :=
    { toFun := fun a ↦ TensorProduct.map (liftL a) LinearMap.id
      map_one' := by ext m w; simp
      map_mul' := fun a b ↦ by ext m w; simp [mul_apply_eq_comp, map_mul]
      map_zero' := by ext m w; simp
      map_add' := fun a b ↦ by ext m w; simp [TensorProduct.add_tmul]
      commutes' := fun r ↦ by
        ext m w; simp [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul] }
  let actR : LocalizedHeisUEA R n →ₐ[R] Module.End R (M ⊗[R] W) :=
    { toFun := fun b ↦ TensorProduct.map LinearMap.id (liftH b)
      map_one' := by ext m w; simp
      map_mul' := fun a b ↦ by ext m w; simp [mul_apply_eq_comp, map_mul]
      map_zero' := by ext m w; simp
      map_add' := fun a b ↦ by ext m w; simp [TensorProduct.tmul_add]
      commutes' := fun r ↦ by
        ext m w; simp [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul] }
  have hcomm : ∀ a b, Commute (actL a) (actR b) := fun a b ↦ by
    ext m w; simp [actL, actR, mul_apply_eq_comp]
  let algAct :=
    (Algebra.TensorProduct.lift actL actR hcomm).comp
      (semidirectHeisUEAFactorizationEquiv δ φ hφ cG hcG).toAlgHom
  (algAct : _ →ₗ⁅R⁆ Module.End R (M ⊗[R] W)).comp (localizedUEAIota R (Submonoid.powers cG))

private noncomputable def localizedHeisRepLift
    {W : Type*} [AddCommGroup W] [Module R W]
    (ρH : MatrixHeisenberg R n →ₗ⁅R⁆ Module.End R W)
    (uC : (Module.End R W)ˣ) (hC : ρH heisC = uC) :
    LocalizedHeisUEA R n →ₐ[R] Module.End R W :=
  let liftH0 : UniversalEnvelopingAlgebra R (MatrixHeisenberg R n) →ₐ[R] Module.End R W :=
    UniversalEnvelopingAlgebra.lift R ρH
  have hC0 : liftH0 (heisUEACentral R n) = uC := by
    simp [liftH0, heisUEACentral_def, hC]
  centralOreLiftAlgHom R liftH0 (centralPowersUnitHom liftH0.toMonoidHom uC hC0)
    (fun s ↦ (centralPowersUnitHom_coe liftH0.toMonoidHom uC hC0 s).symm)

private lemma localizedHeisRepLift_iota {W : Type*} [AddCommGroup W] [Module R W]
    (ρH : MatrixHeisenberg R n →ₗ⁅R⁆ Module.End R W)
    (uC : (Module.End R W)ˣ) (hC : ρH heisC = uC) (u : MatrixHeisenberg R n) :
    localizedHeisRepLift ρH uC hC (localizedUEAIota R (heisCentralPowers R n) u) = ρH u := by
  simp [localizedHeisRepLift]

private lemma localizedHeisRepLift_heisCInv {W : Type*} [AddCommGroup W] [Module R W]
    (ρH : MatrixHeisenberg R n →ₗ⁅R⁆ Module.End R W)
    (uC : (Module.End R W)ˣ) (hC : ρH heisC = uC) :
    localizedHeisRepLift ρH uC hC (heisCInv R n) =
      ((uC⁻¹ : (Module.End R W)ˣ) : Module.End R W) := by
  refine uC.isUnit.mul_right_inj.mp ?_
  have hFC : localizedHeisRepLift ρH uC hC (locHeisC R n) = uC := by
    rw [locHeisC_def, localizedHeisRepLift_iota, hC]
  calc
    (uC : Module.End R W) * localizedHeisRepLift ρH uC hC (heisCInv R n)
        = localizedHeisRepLift ρH uC hC (locHeisC R n) *
            localizedHeisRepLift ρH uC hC (heisCInv R n) := by rw [hFC]
    _ = localizedHeisRepLift ρH uC hC (locHeisC R n * heisCInv R n) :=
          (map_mul _ _ _).symm
    _ = 1 := by rw [locHeisC_mul_heisCInv, map_one]
    _ = (uC : Module.End R W) * ((uC⁻¹ : (Module.End R W)ˣ) : Module.End R W) :=
          (Units.mul_inv uC).symm

private lemma semidirectTensorRep_inl
    (hφ : ∀ M u, ⁅φ M, localizedUEAIota R (heisCentralPowers R n) u⁆ =
      localizedUEAIota R (heisCentralPowers R n) (δ M u))
    (cG : UniversalEnvelopingAlgebra R (LieAlgebra.SemiDirectSum (MatrixHeisenberg R n) L δ))
    [OreSet (Submonoid.powers cG)]
    (hcG : cG = UniversalEnvelopingAlgebra.ι R (LieAlgebra.SemiDirectSum.inl δ heisC))
    {M W : Type*} [AddCommGroup M] [Module R M] [AddCommGroup W] [Module R W]
    (ρL : L →ₗ⁅R⁆ Module.End R M)
    (ρH : MatrixHeisenberg R n →ₗ⁅R⁆ Module.End R W)
    (uC : (Module.End R W)ˣ) (hC : ρH heisC = uC)
    (u : MatrixHeisenberg R n) (m : M) (w : W) :
    semidirectTensorRep δ φ hφ cG hcG ρL ρH uC hC (LieAlgebra.SemiDirectSum.inl δ u) (m ⊗ₜ w) =
      m ⊗ₜ (ρH u w) := by
  simp [semidirectTensorRep, semidirectHeisUEAFactorizationEquiv, semidirectFwdHom,
    semidirectToFacLieHom, semidirectFacRight]

private lemma semidirectTensorRep_inr
    (hφ : ∀ M u, ⁅φ M, localizedUEAIota R (heisCentralPowers R n) u⁆ =
      localizedUEAIota R (heisCentralPowers R n) (δ M u))
    (cG : UniversalEnvelopingAlgebra R (LieAlgebra.SemiDirectSum (MatrixHeisenberg R n) L δ))
    [OreSet (Submonoid.powers cG)]
    (hcG : cG = UniversalEnvelopingAlgebra.ι R (LieAlgebra.SemiDirectSum.inl δ heisC))
    {M W : Type*} [AddCommGroup M] [Module R M] [AddCommGroup W] [Module R W]
    (ρL : L →ₗ⁅R⁆ Module.End R M)
    (ρH : MatrixHeisenberg R n →ₗ⁅R⁆ Module.End R W)
    (uC : (Module.End R W)ˣ) (hC : ρH heisC = uC)
    (g : L) (m : M) (w : W) :
    semidirectTensorRep δ φ hφ cG hcG ρL ρH uC hC (LieAlgebra.SemiDirectSum.inr δ g) (m ⊗ₜ w) =
      (ρL g m) ⊗ₜ w + m ⊗ₜ (localizedHeisRepLift ρH uC hC (φ g) w) := by
  simp [semidirectTensorRep, semidirectHeisUEAFactorizationEquiv, semidirectFwdHom,
    semidirectToFacLieHom, semidirectFacLeft, semidirectFacRight, localizedHeisRepLift]

private noncomputable def semidirectDecomposeRep
    (hφ : ∀ M u, ⁅φ M, localizedUEAIota R (heisCentralPowers R n) u⁆ =
      localizedUEAIota R (heisCentralPowers R n) (δ M u))
    (cG : UniversalEnvelopingAlgebra R (LieAlgebra.SemiDirectSum (MatrixHeisenberg R n) L δ))
    [OreSet (Submonoid.powers cG)]
    (hcG : cG = UniversalEnvelopingAlgebra.ι R (LieAlgebra.SemiDirectSum.inl δ heisC))
    {V : Type*} [AddCommGroup V] [Module R V]
    (ρ : LieAlgebra.SemiDirectSum (MatrixHeisenberg R n) L δ →ₗ⁅R⁆ Module.End R V)
    (uC : (Module.End R V)ˣ) (hC : ρ (LieAlgebra.SemiDirectSum.inl δ heisC) = uC) :
    (L →ₗ⁅R⁆ Module.End R V) × (MatrixHeisenberg R n →ₗ⁅R⁆ Module.End R V) :=
  let lift0 : UniversalEnvelopingAlgebra R
      (LieAlgebra.SemiDirectSum (MatrixHeisenberg R n) L δ) →ₐ[R] Module.End R V :=
    UniversalEnvelopingAlgebra.lift R ρ
  have hC0 : lift0 cG = uC := by
    rw [hcG]; simp only [lift0, UniversalEnvelopingAlgebra.lift_ι_apply, hC]
  let liftLoc :=
    centralOreLiftAlgHom R lift0 (centralPowersUnitHom lift0.toMonoidHom uC hC0)
      (fun s ↦ (centralPowersUnitHom_coe lift0.toMonoidHom uC hC0 s).symm)
  let compFac : SemidirectFacUEA R n L →ₐ[R] Module.End R V :=
    liftLoc.comp (semidirectHeisUEAFactorizationEquiv δ φ hφ cG hcG).symm.toAlgHom
  ( (compFac.comp (semidirectFacLeft R n L) : _ →ₗ⁅R⁆ Module.End R V).comp
      (UniversalEnvelopingAlgebra.ι R),
    (compFac.comp (semidirectFacRight R n L) : _ →ₗ⁅R⁆ Module.End R V).comp
      (localizedUEAIota R (heisCentralPowers R n)) )

private lemma semidirectDecomposeRep_commute
    (hφ : ∀ M u, ⁅φ M, localizedUEAIota R (heisCentralPowers R n) u⁆ =
      localizedUEAIota R (heisCentralPowers R n) (δ M u))
    (cG : UniversalEnvelopingAlgebra R (LieAlgebra.SemiDirectSum (MatrixHeisenberg R n) L δ))
    [OreSet (Submonoid.powers cG)]
    (hcG : cG = UniversalEnvelopingAlgebra.ι R (LieAlgebra.SemiDirectSum.inl δ heisC))
    {V : Type*} [AddCommGroup V] [Module R V]
    (ρ : LieAlgebra.SemiDirectSum (MatrixHeisenberg R n) L δ →ₗ⁅R⁆ Module.End R V)
    (uC : (Module.End R V)ˣ) (hC : ρ (LieAlgebra.SemiDirectSum.inl δ heisC) = uC)
    (g : L) (u : MatrixHeisenberg R n) :
    Commute ((semidirectDecomposeRep δ φ hφ cG hcG ρ uC hC).1 g)
      ((semidirectDecomposeRep δ φ hφ cG hcG ρ uC hC).2 u) := by
  let lift0 : UniversalEnvelopingAlgebra R
      (LieAlgebra.SemiDirectSum (MatrixHeisenberg R n) L δ) →ₐ[R] Module.End R V :=
    UniversalEnvelopingAlgebra.lift R ρ
  have hC0 : lift0 cG = uC := by
    rw [hcG]; simp only [lift0, UniversalEnvelopingAlgebra.lift_ι_apply, hC]
  let liftLoc :=
    centralOreLiftAlgHom R lift0 (centralPowersUnitHom lift0.toMonoidHom uC hC0)
      (fun s ↦ (centralPowersUnitHom_coe lift0.toMonoidHom uC hC0 s).symm)
  let compFac : SemidirectFacUEA R n L →ₐ[R] Module.End R V :=
    liftLoc.comp (semidirectHeisUEAFactorizationEquiv δ φ hφ cG hcG).symm.toAlgHom
  have htmul : Commute
      (semidirectFacLeft R n L (UniversalEnvelopingAlgebra.ι R g))
      (semidirectFacRight R n L (localizedUEAIota R (heisCentralPowers R n) u)) := by
    change _ * _ = _ * _
    simp only [semidirectFacLeft, semidirectFacRight, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      one_mul]
  exact htmul.map compFac

private lemma semidirectDecomposeRep_snd
    (hφ : ∀ M u, ⁅φ M, localizedUEAIota R (heisCentralPowers R n) u⁆ =
      localizedUEAIota R (heisCentralPowers R n) (δ M u))
    (cG : UniversalEnvelopingAlgebra R (LieAlgebra.SemiDirectSum (MatrixHeisenberg R n) L δ))
    [OreSet (Submonoid.powers cG)]
    (hcG : cG = UniversalEnvelopingAlgebra.ι R (LieAlgebra.SemiDirectSum.inl δ heisC))
    {V : Type*} [AddCommGroup V] [Module R V]
    (ρ : LieAlgebra.SemiDirectSum (MatrixHeisenberg R n) L δ →ₗ⁅R⁆ Module.End R V)
    (uC : (Module.End R V)ˣ) (hC : ρ (LieAlgebra.SemiDirectSum.inl δ heisC) = uC)
    (u : MatrixHeisenberg R n) :
    (semidirectDecomposeRep δ φ hφ cG hcG ρ uC hC).2 u =
      ρ (LieAlgebra.SemiDirectSum.inl δ u) := by
  simp [semidirectDecomposeRep, semidirectHeisUEAFactorizationEquiv, semidirectInvHom,
    semidirectFacRight, semidirectHeisIncl]

end AbstractSemidirectFactorization

/-! ### 1. UEA Factorizations for `𝔥𝔰𝔭^L_{2n}` and `𝔥𝔰𝔭^R_{2n}` (Repaired Lemma 5.1) -/

section SymplecticUEAFactorization

attribute [local instance 100] LieRing.ofAssociativeRing

variable (R : Type*) (n : ℕ) [CommRing R]

/-- Target tensor-product algebra `U(𝔰𝔭_{2n}(R)) ⊗[R] U(ℋ^{(n)})[C⁻¹]` of the repaired
single-sided Lemma `LEM1` (`\label{USPfact}`, `main.tex` L1417–1470). -/
abbrev HspFactorizedUEA :=
  UniversalEnvelopingAlgebra R (LieAlgebra.Symplectic.sp (Fin n) R) ⊗[R] LocalizedHeisUEA R n

/-- Left factor inclusion `U(𝔰𝔭_{2n}(R)) →ₐ[R] HspFactorizedUEA R n`. -/
noncomputable abbrev hspFacLeft :
    UniversalEnvelopingAlgebra R (LieAlgebra.Symplectic.sp (Fin n) R) →ₐ[R]
      HspFactorizedUEA R n :=
  Algebra.TensorProduct.includeLeft (R := R) (S := R)
    (A := UniversalEnvelopingAlgebra R (LieAlgebra.Symplectic.sp (Fin n) R))
    (B := LocalizedHeisUEA R n)

/-- Right factor inclusion `U(ℋ^{(n)})[C⁻¹] →ₐ[R] HspFactorizedUEA R n`. -/
noncomputable abbrev hspFacRight :
    LocalizedHeisUEA R n →ₐ[R] HspFactorizedUEA R n :=
  Algebra.TensorProduct.includeRight (R := R)
    (A := UniversalEnvelopingAlgebra R (LieAlgebra.Symplectic.sp (Fin n) R))
    (B := LocalizedHeisUEA R n)

private lemma hspLeftUEACentral_eq_iota :
    hspLeftUEACentral R n =
      UniversalEnvelopingAlgebra.ι R
        (LieAlgebra.SemiDirectSum.inl (spLeftDerivation R n) heisC) := by
  rw [hspLeftUEACentral_def, hspLC_def]

private lemma hspRightUEACentral_eq_iota :
    hspRightUEACentral R n =
      UniversalEnvelopingAlgebra.ι R
        (LieAlgebra.SemiDirectSum.inl (spRightDerivation R n) heisC) := by
  rw [hspRightUEACentral_def, hspRC_def]

/-- **Repaired Lemma 5.1 (`\label{LEM1}`, left single-sided case)**:
The localized universal enveloping algebra of `𝔥𝔰𝔭^L_{2n} = 𝔰𝔭_{2n} ⋊_L ℋ^{(n)}` at powers of
the central generator `C` factors canonically as an `R`-algebra isomorphism
`U(𝔥𝔰𝔭^L_{2n})[C⁻¹] ≃ₐ[R] U(𝔰𝔭_{2n}(R)) ⊗[R] U(ℋ^{(n)})[C⁻¹]` whenever `2` is invertible in
`R`. -/
noncomputable def hspLeftUEAFactorizationEquiv [Invertible (2 : R)] :
    LocalizedHspLeftUEA R n ≃ₐ[R] HspFactorizedUEA R n :=
  semidirectHeisUEAFactorizationEquiv (spLeftDerivation R n) (spLeftOscillatorLieHom R n)
    (spLeftOscillatorLieHom_bracket_iota R n) (hspLeftUEACentral R n)
    (hspLeftUEACentral_eq_iota R n)

/-- **Repaired Lemma 5.1 (`\label{LEM1}`, right single-sided case)**:
The localized universal enveloping algebra of `𝔥𝔰𝔭^R_{2n} = 𝔰𝔭_{2n} ⋊_R ℋ^{(n)}` at powers of
the central generator `C` factors canonically as an `R`-algebra isomorphism
`U(𝔥𝔰𝔭^R_{2n})[C⁻¹] ≃ₐ[R] U(𝔰𝔭_{2n}(R)) ⊗[R] U(ℋ^{(n)})[C⁻¹]` whenever `2` is invertible in
`R`. -/
noncomputable def hspRightUEAFactorizationEquiv [Invertible (2 : R)] :
    LocalizedHspRightUEA R n ≃ₐ[R] HspFactorizedUEA R n :=
  semidirectHeisUEAFactorizationEquiv (spRightDerivation R n) (spRightOscillatorLieHom R n)
    (spRightOscillatorLieHom_bracket_iota R n) (hspRightUEACentral R n)
    (hspRightUEACentral_eq_iota R n)

/-! ### 2. Shifted Oscillator Generators and Factorization Images -/

/-- Repaired shifted generator `â^L_{ij} = a^L_{ij} - C⁻¹ ∑_k X_{jk} Y_{ik} + (n/2) δ_{ij}`
in `U(𝔥𝔰𝔭^L_{2n})[C⁻¹]`, including the Weyl-ordering constant omitted in `main.tex` eq.
`(1448)`. -/
noncomputable def hspLeftOscillatorAHat [Invertible (2 : R)] (i j : Fin n) :
    LocalizedHspLeftUEA R n :=
  locHspLA R n i j -
    hspLCInv R n * (∑ k : Fin n, locHspLX R n j k * locHspLY R n i k) +
    if i = j then ((n : R) * ⅟(2 : R)) • (1 : LocalizedHspLeftUEA R n) else 0

/-- Shifted generator `b̂^L_{ij} = b^L_{ij} + C⁻¹ ∑_k Y_{jk} Y_{ik}` in `U(𝔥𝔰𝔭^L_{2n})[C⁻¹]`
(`main.tex` eq. `(1449)`). -/
noncomputable def hspLeftOscillatorBHat (i j : Fin n) : LocalizedHspLeftUEA R n :=
  locHspLB R n i j + hspLCInv R n * (∑ k : Fin n, locHspLY R n j k * locHspLY R n i k)

/-- Shifted generator `ĉ^L_{ij} = c^L_{ij} - C⁻¹ ∑_k X_{jk} X_{ik}` in `U(𝔥𝔰𝔭^L_{2n})[C⁻¹]`
(`main.tex` eq. `(1450)`). -/
noncomputable def hspLeftOscillatorCHat (i j : Fin n) : LocalizedHspLeftUEA R n :=
  locHspLCGen R n i j - hspLCInv R n * (∑ k : Fin n, locHspLX R n j k * locHspLX R n i k)

/-- Repaired shifted generator `â^R_{ij} = a^R_{ij} + C⁻¹ ∑_k X_{ki} Y_{kj} - (n/2) δ_{ij}`
in `U(𝔥𝔰𝔭^R_{2n})[C⁻¹]`, including the Weyl-ordering constant omitted in `main.tex` eq.
`(1454)`. -/
noncomputable def hspRightOscillatorAHat [Invertible (2 : R)] (i j : Fin n) :
    LocalizedHspRightUEA R n :=
  locHspRA R n i j +
    hspRCInv R n * (∑ k : Fin n, locHspRX R n k i * locHspRY R n k j) -
    if i = j then ((n : R) * ⅟(2 : R)) • (1 : LocalizedHspRightUEA R n) else 0

/-- Repaired shifted generator `b̂^R_{ij} = b^R_{ij} + C⁻¹ ∑_k X_{ki} X_{kj}` in
`U(𝔥𝔰𝔭^R_{2n})[C⁻¹]` (repairing the sign in `main.tex` eq. `(1455)`). -/
noncomputable def hspRightOscillatorBHat (i j : Fin n) : LocalizedHspRightUEA R n :=
  locHspRB R n i j + hspRCInv R n * (∑ k : Fin n, locHspRX R n k i * locHspRX R n k j)

/-- Repaired shifted generator `ĉ^R_{ij} = c^R_{ij} - C⁻¹ ∑_k Y_{ki} Y_{kj}` in
`U(𝔥𝔰𝔭^R_{2n})[C⁻¹]` (repairing the sign in `main.tex` eq. `(1456)`). -/
noncomputable def hspRightOscillatorCHat (i j : Fin n) : LocalizedHspRightUEA R n :=
  locHspRCGen R n i j - hspRCInv R n * (∑ k : Fin n, locHspRY R n k i * locHspRY R n k j)

theorem hspLeftOscillatorAHat_def [Invertible (2 : R)] (i j : Fin n) :
    hspLeftOscillatorAHat R n i j =
      locHspLA R n i j -
        hspLCInv R n * (∑ k : Fin n, locHspLX R n j k * locHspLY R n i k) +
        if i = j then ((n : R) * ⅟(2 : R)) • (1 : LocalizedHspLeftUEA R n) else 0 := by rfl

theorem hspLeftOscillatorBHat_def (i j : Fin n) :
    hspLeftOscillatorBHat R n i j =
      locHspLB R n i j + hspLCInv R n * (∑ k : Fin n, locHspLY R n j k * locHspLY R n i k) := by
  rfl

theorem hspLeftOscillatorCHat_def (i j : Fin n) :
    hspLeftOscillatorCHat R n i j =
      locHspLCGen R n i j -
        hspLCInv R n * (∑ k : Fin n, locHspLX R n j k * locHspLX R n i k) := by rfl

theorem hspRightOscillatorAHat_def [Invertible (2 : R)] (i j : Fin n) :
    hspRightOscillatorAHat R n i j =
      locHspRA R n i j +
        hspRCInv R n * (∑ k : Fin n, locHspRX R n k i * locHspRY R n k j) -
        if i = j then ((n : R) * ⅟(2 : R)) • (1 : LocalizedHspRightUEA R n) else 0 := by rfl

theorem hspRightOscillatorBHat_def (i j : Fin n) :
    hspRightOscillatorBHat R n i j =
      locHspRB R n i j + hspRCInv R n * (∑ k : Fin n, locHspRX R n k i * locHspRX R n k j) := by
  rfl

theorem hspRightOscillatorCHat_def (i j : Fin n) :
    hspRightOscillatorCHat R n i j =
      locHspRCGen R n i j -
        hspRCInv R n * (∑ k : Fin n, locHspRY R n k i * locHspRY R n k j) := by rfl

private lemma semidirectHeisIncl_left_CInv :
    semidirectHeisIncl (spLeftDerivation R n) (hspLeftUEACentral R n)
        (hspLeftUEACentral_eq_iota R n) (heisCInv R n) =
      hspLCInv R n :=
  semidirectHeisIncl_heisCInv (spLeftDerivation R n) (hspLeftUEACentral R n)
    (hspLeftUEACentral_eq_iota R n) (hspLCInv R n)
    (by rw [← hspLC_def, ← locHspLC_def]; exact locHspLC_mul_hspLCInv R n)

private lemma semidirectHeisIncl_left_X (i j : Fin n) :
    semidirectHeisIncl (spLeftDerivation R n) (hspLeftUEACentral R n)
        (hspLeftUEACentral_eq_iota R n) (locHeisX R n i j) =
      locHspLX R n i j := by
  rw [locHeisX_def, semidirectHeisIncl_iota, locHspLX_def, hspLX_def]

private lemma semidirectHeisIncl_left_Y (i j : Fin n) :
    semidirectHeisIncl (spLeftDerivation R n) (hspLeftUEACentral R n)
        (hspLeftUEACentral_eq_iota R n) (locHeisY R n i j) =
      locHspLY R n i j := by
  rw [locHeisY_def, semidirectHeisIncl_iota, locHspLY_def, hspLY_def]

private lemma semidirectHeisIncl_right_CInv :
    semidirectHeisIncl (spRightDerivation R n) (hspRightUEACentral R n)
        (hspRightUEACentral_eq_iota R n) (heisCInv R n) =
      hspRCInv R n :=
  semidirectHeisIncl_heisCInv (spRightDerivation R n) (hspRightUEACentral R n)
    (hspRightUEACentral_eq_iota R n) (hspRCInv R n)
    (by rw [← hspRC_def, ← locHspRC_def]; exact locHspRC_mul_hspRCInv R n)

private lemma semidirectHeisIncl_right_X (i j : Fin n) :
    semidirectHeisIncl (spRightDerivation R n) (hspRightUEACentral R n)
        (hspRightUEACentral_eq_iota R n) (locHeisX R n i j) =
      locHspRX R n i j := by
  rw [locHeisX_def, semidirectHeisIncl_iota, locHspRX_def, hspRX_def]

private lemma semidirectHeisIncl_right_Y (i j : Fin n) :
    semidirectHeisIncl (spRightDerivation R n) (hspRightUEACentral R n)
        (hspRightUEACentral_eq_iota R n) (locHeisY R n i j) =
      locHspRY R n i j := by
  rw [locHeisY_def, semidirectHeisIncl_iota, locHspRY_def, hspRY_def]

private lemma hspLeftOscillatorAHat_eq_shifted [Invertible (2 : R)] (i j : Fin n) :
    hspLeftOscillatorAHat R n i j =
      localizedUEAIota R (hspLeftCentralPowers R n)
          (LieAlgebra.SemiDirectSum.inr (spLeftDerivation R n) (spA i j)) -
        semidirectHeisIncl (spLeftDerivation R n) (hspLeftUEACentral R n)
          (hspLeftUEACentral_eq_iota R n) (spLeftOscillatorLieHom R n (spA i j)) := by
  rw [spLeftOscillatorLieHom_spA, spLeftOscA_def, map_sub, map_mul, map_sum,
    semidirectHeisIncl_left_CInv]
  simp only [map_mul, semidirectHeisIncl_left_X, semidirectHeisIncl_left_Y, ← locHspLA_def,
    ← hspLA_def]
  have hite : semidirectHeisIncl (spLeftDerivation R n) (hspLeftUEACentral R n)
        (hspLeftUEACentral_eq_iota R n)
        (if i = j then ((n : R) * ⅟(2 : R)) • (1 : LocalizedHeisUEA R n) else 0) =
      if i = j then ((n : R) * ⅟(2 : R)) • (1 : LocalizedHspLeftUEA R n) else 0 := by
    split_ifs <;> simp
  rw [hite, hspLeftOscillatorAHat_def]
  abel

private lemma hspLeftOscillatorBHat_eq_shifted [Invertible (2 : R)] (i j : Fin n) :
    hspLeftOscillatorBHat R n i j =
      localizedUEAIota R (hspLeftCentralPowers R n)
          (LieAlgebra.SemiDirectSum.inr (spLeftDerivation R n) (spB i j)) -
        semidirectHeisIncl (spLeftDerivation R n) (hspLeftUEACentral R n)
          (hspLeftUEACentral_eq_iota R n) (spLeftOscillatorLieHom R n (spB i j)) := by
  rw [spLeftOscillatorLieHom_spB, spLeftOscB_def, map_neg, map_mul, map_sum,
    semidirectHeisIncl_left_CInv]
  simp only [map_mul, semidirectHeisIncl_left_Y, ← locHspLB_def, ← hspLB_def, sub_neg_eq_add]
  rfl

private lemma hspLeftOscillatorCHat_eq_shifted [Invertible (2 : R)] (i j : Fin n) :
    hspLeftOscillatorCHat R n i j =
      localizedUEAIota R (hspLeftCentralPowers R n)
          (LieAlgebra.SemiDirectSum.inr (spLeftDerivation R n) (spC i j)) -
        semidirectHeisIncl (spLeftDerivation R n) (hspLeftUEACentral R n)
          (hspLeftUEACentral_eq_iota R n) (spLeftOscillatorLieHom R n (spC i j)) := by
  rw [spLeftOscillatorLieHom_spC, spLeftOscC_def, map_mul, map_sum,
    semidirectHeisIncl_left_CInv]
  simp only [map_mul, semidirectHeisIncl_left_X, ← locHspLCGen_def, ← hspLCGen_def]
  rfl

private lemma hspRightOscillatorAHat_eq_shifted [Invertible (2 : R)] (i j : Fin n) :
    hspRightOscillatorAHat R n i j =
      localizedUEAIota R (hspRightCentralPowers R n)
          (LieAlgebra.SemiDirectSum.inr (spRightDerivation R n) (spA i j)) -
        semidirectHeisIncl (spRightDerivation R n) (hspRightUEACentral R n)
          (hspRightUEACentral_eq_iota R n) (spRightOscillatorLieHom R n (spA i j)) := by
  rw [spRightOscillatorLieHom_spA, spRightOscA_def, map_add, map_neg, map_mul, map_sum,
    semidirectHeisIncl_right_CInv]
  simp only [map_mul, semidirectHeisIncl_right_X, semidirectHeisIncl_right_Y, ← locHspRA_def,
    ← hspRA_def]
  have hite : semidirectHeisIncl (spRightDerivation R n) (hspRightUEACentral R n)
        (hspRightUEACentral_eq_iota R n)
        (if i = j then ((n : R) * ⅟(2 : R)) • (1 : LocalizedHeisUEA R n) else 0) =
      if i = j then ((n : R) * ⅟(2 : R)) • (1 : LocalizedHspRightUEA R n) else 0 := by
    split_ifs <;> simp
  rw [hite, hspRightOscillatorAHat_def]
  abel

private lemma hspRightOscillatorBHat_eq_shifted [Invertible (2 : R)] (i j : Fin n) :
    hspRightOscillatorBHat R n i j =
      localizedUEAIota R (hspRightCentralPowers R n)
          (LieAlgebra.SemiDirectSum.inr (spRightDerivation R n) (spB i j)) -
        semidirectHeisIncl (spRightDerivation R n) (hspRightUEACentral R n)
          (hspRightUEACentral_eq_iota R n) (spRightOscillatorLieHom R n (spB i j)) := by
  rw [spRightOscillatorLieHom_spB, spRightOscB_def, map_neg, map_mul, map_sum,
    semidirectHeisIncl_right_CInv]
  simp only [map_mul, semidirectHeisIncl_right_X, ← locHspRB_def, ← hspRB_def, sub_neg_eq_add]
  rfl

private lemma hspRightOscillatorCHat_eq_shifted [Invertible (2 : R)] (i j : Fin n) :
    hspRightOscillatorCHat R n i j =
      localizedUEAIota R (hspRightCentralPowers R n)
          (LieAlgebra.SemiDirectSum.inr (spRightDerivation R n) (spC i j)) -
        semidirectHeisIncl (spRightDerivation R n) (hspRightUEACentral R n)
          (hspRightUEACentral_eq_iota R n) (spRightOscillatorLieHom R n (spC i j)) := by
  rw [spRightOscillatorLieHom_spC, spRightOscC_def, map_mul, map_sum,
    semidirectHeisIncl_right_CInv]
  simp only [map_mul, semidirectHeisIncl_right_Y, ← locHspRCGen_def, ← hspRCGen_def]
  rfl

/-- Image of `â^L_{ij}` under `hspLeftUEAFactorizationEquiv`. -/
@[simp]
theorem hspLeftUEAFactorizationEquiv_oscillatorAHat [Invertible (2 : R)] (i j : Fin n) :
    hspLeftUEAFactorizationEquiv R n (hspLeftOscillatorAHat R n i j) =
      UniversalEnvelopingAlgebra.ι R (spA i j : LieAlgebra.Symplectic.sp (Fin n) R) ⊗ₜ[R]
        (1 : LocalizedHeisUEA R n) := by
  rw [hspLeftOscillatorAHat_eq_shifted]
  exact semidirectHeisUEAFactorizationEquiv_shifted (spLeftDerivation R n)
    (spLeftOscillatorLieHom R n) (spLeftOscillatorLieHom_bracket_iota R n)
    (hspLeftUEACentral R n) (hspLeftUEACentral_eq_iota R n) (spA i j)

/-- Image of `b̂^L_{ij}` under `hspLeftUEAFactorizationEquiv`. -/
@[simp]
theorem hspLeftUEAFactorizationEquiv_oscillatorBHat [Invertible (2 : R)] (i j : Fin n) :
    hspLeftUEAFactorizationEquiv R n (hspLeftOscillatorBHat R n i j) =
      UniversalEnvelopingAlgebra.ι R (spB i j : LieAlgebra.Symplectic.sp (Fin n) R) ⊗ₜ[R]
        (1 : LocalizedHeisUEA R n) := by
  rw [hspLeftOscillatorBHat_eq_shifted]
  exact semidirectHeisUEAFactorizationEquiv_shifted (spLeftDerivation R n)
    (spLeftOscillatorLieHom R n) (spLeftOscillatorLieHom_bracket_iota R n)
    (hspLeftUEACentral R n) (hspLeftUEACentral_eq_iota R n) (spB i j)

/-- Image of `ĉ^L_{ij}` under `hspLeftUEAFactorizationEquiv`. -/
@[simp]
theorem hspLeftUEAFactorizationEquiv_oscillatorCHat [Invertible (2 : R)] (i j : Fin n) :
    hspLeftUEAFactorizationEquiv R n (hspLeftOscillatorCHat R n i j) =
      UniversalEnvelopingAlgebra.ι R (spC i j : LieAlgebra.Symplectic.sp (Fin n) R) ⊗ₜ[R]
        (1 : LocalizedHeisUEA R n) := by
  rw [hspLeftOscillatorCHat_eq_shifted]
  exact semidirectHeisUEAFactorizationEquiv_shifted (spLeftDerivation R n)
    (spLeftOscillatorLieHom R n) (spLeftOscillatorLieHom_bracket_iota R n)
    (hspLeftUEACentral R n) (hspLeftUEACentral_eq_iota R n) (spC i j)

/-- Image of `â^R_{ij}` under `hspRightUEAFactorizationEquiv`. -/
@[simp]
theorem hspRightUEAFactorizationEquiv_oscillatorAHat [Invertible (2 : R)] (i j : Fin n) :
    hspRightUEAFactorizationEquiv R n (hspRightOscillatorAHat R n i j) =
      UniversalEnvelopingAlgebra.ι R (spA i j : LieAlgebra.Symplectic.sp (Fin n) R) ⊗ₜ[R]
        (1 : LocalizedHeisUEA R n) := by
  rw [hspRightOscillatorAHat_eq_shifted]
  exact semidirectHeisUEAFactorizationEquiv_shifted (spRightDerivation R n)
    (spRightOscillatorLieHom R n) (spRightOscillatorLieHom_bracket_iota R n)
    (hspRightUEACentral R n) (hspRightUEACentral_eq_iota R n) (spA i j)

/-- Image of `b̂^R_{ij}` under `hspRightUEAFactorizationEquiv`. -/
@[simp]
theorem hspRightUEAFactorizationEquiv_oscillatorBHat [Invertible (2 : R)] (i j : Fin n) :
    hspRightUEAFactorizationEquiv R n (hspRightOscillatorBHat R n i j) =
      UniversalEnvelopingAlgebra.ι R (spB i j : LieAlgebra.Symplectic.sp (Fin n) R) ⊗ₜ[R]
        (1 : LocalizedHeisUEA R n) := by
  rw [hspRightOscillatorBHat_eq_shifted]
  exact semidirectHeisUEAFactorizationEquiv_shifted (spRightDerivation R n)
    (spRightOscillatorLieHom R n) (spRightOscillatorLieHom_bracket_iota R n)
    (hspRightUEACentral R n) (hspRightUEACentral_eq_iota R n) (spB i j)

/-- Image of `ĉ^R_{ij}` under `hspRightUEAFactorizationEquiv`. -/
@[simp]
theorem hspRightUEAFactorizationEquiv_oscillatorCHat [Invertible (2 : R)] (i j : Fin n) :
    hspRightUEAFactorizationEquiv R n (hspRightOscillatorCHat R n i j) =
      UniversalEnvelopingAlgebra.ι R (spC i j : LieAlgebra.Symplectic.sp (Fin n) R) ⊗ₜ[R]
        (1 : LocalizedHeisUEA R n) := by
  rw [hspRightOscillatorCHat_eq_shifted]
  exact semidirectHeisUEAFactorizationEquiv_shifted (spRightDerivation R n)
    (spRightOscillatorLieHom R n) (spRightOscillatorLieHom_bracket_iota R n)
    (hspRightUEACentral R n) (hspRightUEACentral_eq_iota R n) (spC i j)

/-! ### 3. Representation Correspondence of Repaired Lemma 5.1 -/

/-- Lifting an `𝔰𝔭_{2n}(R)`-representation `M` and a central-invertible `ℋ^{(n)}`-representation
`W` to an `𝔥𝔰𝔭^L_{2n}`-representation on `M ⊗[R] W` via repaired Lemma `LEM1`. -/
noncomputable def hspLeftTensorRep [Invertible (2 : R)] {M W : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup W] [Module R W]
    (ρS : LieAlgebra.Symplectic.sp (Fin n) R →ₗ⁅R⁆ Module.End R M)
    (ρH : MatrixHeisenberg R n →ₗ⁅R⁆ Module.End R W)
    (uC : (Module.End R W)ˣ) (hC : ρH heisC = uC) :
    HspLeftLieAlgebra R n →ₗ⁅R⁆ Module.End R (M ⊗[R] W) :=
  semidirectTensorRep (spLeftDerivation R n) (spLeftOscillatorLieHom R n)
    (spLeftOscillatorLieHom_bracket_iota R n) (hspLeftUEACentral R n)
    (hspLeftUEACentral_eq_iota R n) ρS ρH uC hC

/-- Lifting an `𝔰𝔭_{2n}(R)`-representation `M` and a central-invertible `ℋ^{(n)}`-representation
`W` to an `𝔥𝔰𝔭^R_{2n}`-representation on `M ⊗[R] W` via repaired Lemma `LEM1`. -/
noncomputable def hspRightTensorRep [Invertible (2 : R)] {M W : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup W] [Module R W]
    (ρS : LieAlgebra.Symplectic.sp (Fin n) R →ₗ⁅R⁆ Module.End R M)
    (ρH : MatrixHeisenberg R n →ₗ⁅R⁆ Module.End R W)
    (uC : (Module.End R W)ˣ) (hC : ρH heisC = uC) :
    HspRightLieAlgebra R n →ₗ⁅R⁆ Module.End R (M ⊗[R] W) :=
  semidirectTensorRep (spRightDerivation R n) (spRightOscillatorLieHom R n)
    (spRightOscillatorLieHom_bracket_iota R n) (hspRightUEACentral R n)
    (hspRightUEACentral_eq_iota R n) ρS ρH uC hC

/-- Explicit action of `hspLeftTensorRep` on the Heisenberg ideal `ℋ^{(n)}`. -/
theorem hspLeftTensorRep_inl [Invertible (2 : R)] {M W : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup W] [Module R W]
    (ρS : LieAlgebra.Symplectic.sp (Fin n) R →ₗ⁅R⁆ Module.End R M)
    (ρH : MatrixHeisenberg R n →ₗ⁅R⁆ Module.End R W)
    (uC : (Module.End R W)ˣ) (hC : ρH heisC = uC)
    (u : MatrixHeisenberg R n) (m : M) (w : W) :
    hspLeftTensorRep R n ρS ρH uC hC (LieAlgebra.SemiDirectSum.inl (spLeftDerivation R n) u)
        (m ⊗ₜ w) =
      m ⊗ₜ (ρH u w) :=
  semidirectTensorRep_inl (spLeftDerivation R n) (spLeftOscillatorLieHom R n)
    (spLeftOscillatorLieHom_bracket_iota R n) (hspLeftUEACentral R n)
    (hspLeftUEACentral_eq_iota R n) ρS ρH uC hC u m w

/-- Explicit action of `hspRightTensorRep` on the Heisenberg ideal `ℋ^{(n)}`. -/
theorem hspRightTensorRep_inl [Invertible (2 : R)] {M W : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup W] [Module R W]
    (ρS : LieAlgebra.Symplectic.sp (Fin n) R →ₗ⁅R⁆ Module.End R M)
    (ρH : MatrixHeisenberg R n →ₗ⁅R⁆ Module.End R W)
    (uC : (Module.End R W)ˣ) (hC : ρH heisC = uC)
    (u : MatrixHeisenberg R n) (m : M) (w : W) :
    hspRightTensorRep R n ρS ρH uC hC (LieAlgebra.SemiDirectSum.inl (spRightDerivation R n) u)
        (m ⊗ₜ w) =
      m ⊗ₜ (ρH u w) :=
  semidirectTensorRep_inl (spRightDerivation R n) (spRightOscillatorLieHom R n)
    (spRightOscillatorLieHom_bracket_iota R n) (hspRightUEACentral R n)
    (hspRightUEACentral_eq_iota R n) ρS ρH uC hC u m w

/-- Explicit action of `hspLeftTensorRep` on `a^L_{ij}`. -/
theorem hspLeftTensorRep_A [Invertible (2 : R)] {M W : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup W] [Module R W]
    (ρS : LieAlgebra.Symplectic.sp (Fin n) R →ₗ⁅R⁆ Module.End R M)
    (ρH : MatrixHeisenberg R n →ₗ⁅R⁆ Module.End R W)
    (uC : (Module.End R W)ˣ) (hC : ρH heisC = uC)
    (i j : Fin n) (m : M) (w : W) :
    hspLeftTensorRep R n ρS ρH uC hC (hspLA i j) (m ⊗ₜ w) =
      (ρS (spA i j) m) ⊗ₜ w +
        m ⊗ₜ ((((uC⁻¹ : (Module.End R W)ˣ) : Module.End R W)
            (∑ k : Fin n, ρH (heisX j k) (ρH (heisY i k) w))) -
          if i = j then ((n : R) * ⅟(2 : R)) • w else 0) := by
  rw [hspLA_def]
  change semidirectTensorRep (spLeftDerivation R n) (spLeftOscillatorLieHom R n)
      (spLeftOscillatorLieHom_bracket_iota R n) (hspLeftUEACentral R n)
      (hspLeftUEACentral_eq_iota R n) ρS ρH uC hC
      (LieAlgebra.SemiDirectSum.inr (spLeftDerivation R n) (spA i j)) (m ⊗ₜ w) = _
  rw [semidirectTensorRep_inr, spLeftOscillatorLieHom_spA, spLeftOscA_def, map_sub, map_mul,
    map_sum, localizedHeisRepLift_heisCInv]
  congr 1; congr 1
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, map_mul, LinearMap.sum_apply,
    locHeisX_def, locHeisY_def, localizedHeisRepLift_iota]
  congr 1
  split_ifs <;> simp

/-- Explicit action of `hspLeftTensorRep` on `b^L_{ij}`. -/
theorem hspLeftTensorRep_B [Invertible (2 : R)] {M W : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup W] [Module R W]
    (ρS : LieAlgebra.Symplectic.sp (Fin n) R →ₗ⁅R⁆ Module.End R M)
    (ρH : MatrixHeisenberg R n →ₗ⁅R⁆ Module.End R W)
    (uC : (Module.End R W)ˣ) (hC : ρH heisC = uC)
    (i j : Fin n) (m : M) (w : W) :
    hspLeftTensorRep R n ρS ρH uC hC (hspLB i j) (m ⊗ₜ w) =
      (ρS (spB i j) m) ⊗ₜ w +
        m ⊗ₜ (-(((uC⁻¹ : (Module.End R W)ˣ) : Module.End R W)
          (∑ k : Fin n, ρH (heisY j k) (ρH (heisY i k) w)))) := by
  rw [hspLB_def]
  change semidirectTensorRep (spLeftDerivation R n) (spLeftOscillatorLieHom R n)
      (spLeftOscillatorLieHom_bracket_iota R n) (hspLeftUEACentral R n)
      (hspLeftUEACentral_eq_iota R n) ρS ρH uC hC
      (LieAlgebra.SemiDirectSum.inr (spLeftDerivation R n) (spB i j)) (m ⊗ₜ w) = _
  rw [semidirectTensorRep_inr, spLeftOscillatorLieHom_spB, spLeftOscB_def, map_neg, map_mul,
    map_sum, localizedHeisRepLift_heisCInv]
  congr 1; congr 1
  simp only [LinearMap.neg_apply, mul_apply_eq_comp, map_mul, LinearMap.sum_apply,
    locHeisY_def, localizedHeisRepLift_iota]

/-- Explicit action of `hspLeftTensorRep` on `c^L_{ij}`. -/
theorem hspLeftTensorRep_CGen [Invertible (2 : R)] {M W : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup W] [Module R W]
    (ρS : LieAlgebra.Symplectic.sp (Fin n) R →ₗ⁅R⁆ Module.End R M)
    (ρH : MatrixHeisenberg R n →ₗ⁅R⁆ Module.End R W)
    (uC : (Module.End R W)ˣ) (hC : ρH heisC = uC)
    (i j : Fin n) (m : M) (w : W) :
    hspLeftTensorRep R n ρS ρH uC hC (hspLCGen i j) (m ⊗ₜ w) =
      (ρS (spC i j) m) ⊗ₜ w +
        m ⊗ₜ (((uC⁻¹ : (Module.End R W)ˣ) : Module.End R W)
          (∑ k : Fin n, ρH (heisX j k) (ρH (heisX i k) w))) := by
  rw [hspLCGen_def]
  change semidirectTensorRep (spLeftDerivation R n) (spLeftOscillatorLieHom R n)
      (spLeftOscillatorLieHom_bracket_iota R n) (hspLeftUEACentral R n)
      (hspLeftUEACentral_eq_iota R n) ρS ρH uC hC
      (LieAlgebra.SemiDirectSum.inr (spLeftDerivation R n) (spC i j)) (m ⊗ₜ w) = _
  rw [semidirectTensorRep_inr, spLeftOscillatorLieHom_spC, spLeftOscC_def, map_mul,
    map_sum, localizedHeisRepLift_heisCInv]
  congr 1; congr 1
  simp only [mul_apply_eq_comp, map_mul, LinearMap.sum_apply, locHeisX_def,
    localizedHeisRepLift_iota]

/-- Explicit action of `hspRightTensorRep` on `a^R_{ij}`. -/
theorem hspRightTensorRep_A [Invertible (2 : R)] {M W : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup W] [Module R W]
    (ρS : LieAlgebra.Symplectic.sp (Fin n) R →ₗ⁅R⁆ Module.End R M)
    (ρH : MatrixHeisenberg R n →ₗ⁅R⁆ Module.End R W)
    (uC : (Module.End R W)ˣ) (hC : ρH heisC = uC)
    (i j : Fin n) (m : M) (w : W) :
    hspRightTensorRep R n ρS ρH uC hC (hspRA i j) (m ⊗ₜ w) =
      (ρS (spA i j) m) ⊗ₜ w +
        m ⊗ₜ (-(((uC⁻¹ : (Module.End R W)ˣ) : Module.End R W)
            (∑ k : Fin n, ρH (heisX k i) (ρH (heisY k j) w))) +
          if i = j then ((n : R) * ⅟(2 : R)) • w else 0) := by
  rw [hspRA_def]
  change semidirectTensorRep (spRightDerivation R n) (spRightOscillatorLieHom R n)
      (spRightOscillatorLieHom_bracket_iota R n) (hspRightUEACentral R n)
      (hspRightUEACentral_eq_iota R n) ρS ρH uC hC
      (LieAlgebra.SemiDirectSum.inr (spRightDerivation R n) (spA i j)) (m ⊗ₜ w) = _
  rw [semidirectTensorRep_inr, spRightOscillatorLieHom_spA, spRightOscA_def, map_add, map_neg,
    map_mul, map_sum, localizedHeisRepLift_heisCInv]
  congr 1; congr 1
  simp only [LinearMap.add_apply, LinearMap.neg_apply, mul_apply_eq_comp, map_mul,
    LinearMap.sum_apply, locHeisX_def, locHeisY_def, localizedHeisRepLift_iota]
  congr 1
  split_ifs <;> simp

/-- Explicit action of `hspRightTensorRep` on `b^R_{ij}`. -/
theorem hspRightTensorRep_B [Invertible (2 : R)] {M W : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup W] [Module R W]
    (ρS : LieAlgebra.Symplectic.sp (Fin n) R →ₗ⁅R⁆ Module.End R M)
    (ρH : MatrixHeisenberg R n →ₗ⁅R⁆ Module.End R W)
    (uC : (Module.End R W)ˣ) (hC : ρH heisC = uC)
    (i j : Fin n) (m : M) (w : W) :
    hspRightTensorRep R n ρS ρH uC hC (hspRB i j) (m ⊗ₜ w) =
      (ρS (spB i j) m) ⊗ₜ w +
        m ⊗ₜ (-(((uC⁻¹ : (Module.End R W)ˣ) : Module.End R W)
          (∑ k : Fin n, ρH (heisX k i) (ρH (heisX k j) w)))) := by
  rw [hspRB_def]
  change semidirectTensorRep (spRightDerivation R n) (spRightOscillatorLieHom R n)
      (spRightOscillatorLieHom_bracket_iota R n) (hspRightUEACentral R n)
      (hspRightUEACentral_eq_iota R n) ρS ρH uC hC
      (LieAlgebra.SemiDirectSum.inr (spRightDerivation R n) (spB i j)) (m ⊗ₜ w) = _
  rw [semidirectTensorRep_inr, spRightOscillatorLieHom_spB, spRightOscB_def, map_neg, map_mul,
    map_sum, localizedHeisRepLift_heisCInv]
  congr 1; congr 1
  simp only [LinearMap.neg_apply, mul_apply_eq_comp, map_mul, LinearMap.sum_apply,
    locHeisX_def, localizedHeisRepLift_iota]

/-- Explicit action of `hspRightTensorRep` on `c^R_{ij}`. -/
theorem hspRightTensorRep_CGen [Invertible (2 : R)] {M W : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup W] [Module R W]
    (ρS : LieAlgebra.Symplectic.sp (Fin n) R →ₗ⁅R⁆ Module.End R M)
    (ρH : MatrixHeisenberg R n →ₗ⁅R⁆ Module.End R W)
    (uC : (Module.End R W)ˣ) (hC : ρH heisC = uC)
    (i j : Fin n) (m : M) (w : W) :
    hspRightTensorRep R n ρS ρH uC hC (hspRCGen i j) (m ⊗ₜ w) =
      (ρS (spC i j) m) ⊗ₜ w +
        m ⊗ₜ (((uC⁻¹ : (Module.End R W)ˣ) : Module.End R W)
          (∑ k : Fin n, ρH (heisY k i) (ρH (heisY k j) w))) := by
  rw [hspRCGen_def]
  change semidirectTensorRep (spRightDerivation R n) (spRightOscillatorLieHom R n)
      (spRightOscillatorLieHom_bracket_iota R n) (hspRightUEACentral R n)
      (hspRightUEACentral_eq_iota R n) ρS ρH uC hC
      (LieAlgebra.SemiDirectSum.inr (spRightDerivation R n) (spC i j)) (m ⊗ₜ w) = _
  rw [semidirectTensorRep_inr, spRightOscillatorLieHom_spC, spRightOscC_def, map_mul,
    map_sum, localizedHeisRepLift_heisCInv]
  congr 1; congr 1
  simp only [mul_apply_eq_comp, map_mul, LinearMap.sum_apply, locHeisY_def,
    localizedHeisRepLift_iota]

/-- Conversely, every `𝔥𝔰𝔭^L_{2n}`-representation `ρ` on which `C` acts invertibly canonically
splits into a commuting pair `(ρ̂_S, ρ_H)` of `𝔰𝔭_{2n}(R)` and `ℋ^{(n)}` representations on `V`
(repaired Lemma `LEM1`). -/
noncomputable def hspLeftDecomposeRep [Invertible (2 : R)] {V : Type*}
    [AddCommGroup V] [Module R V]
    (ρ : HspLeftLieAlgebra R n →ₗ⁅R⁆ Module.End R V)
    (uC : (Module.End R V)ˣ) (hC : ρ hspLC = uC) :
    (LieAlgebra.Symplectic.sp (Fin n) R →ₗ⁅R⁆ Module.End R V) ×
      (MatrixHeisenberg R n →ₗ⁅R⁆ Module.End R V) :=
  semidirectDecomposeRep (spLeftDerivation R n) (spLeftOscillatorLieHom R n)
    (spLeftOscillatorLieHom_bracket_iota R n) (hspLeftUEACentral R n)
    (hspLeftUEACentral_eq_iota R n) ρ uC (by rw [← hspLC_def]; exact hC)

/-- Conversely, every `𝔥𝔰𝔭^R_{2n}`-representation `ρ` on which `C` acts invertibly canonically
splits into a commuting pair `(ρ̂_S, ρ_H)` of `𝔰𝔭_{2n}(R)` and `ℋ^{(n)}` representations on `V`
(repaired Lemma `LEM1`). -/
noncomputable def hspRightDecomposeRep [Invertible (2 : R)] {V : Type*}
    [AddCommGroup V] [Module R V]
    (ρ : HspRightLieAlgebra R n →ₗ⁅R⁆ Module.End R V)
    (uC : (Module.End R V)ˣ) (hC : ρ hspRC = uC) :
    (LieAlgebra.Symplectic.sp (Fin n) R →ₗ⁅R⁆ Module.End R V) ×
      (MatrixHeisenberg R n →ₗ⁅R⁆ Module.End R V) :=
  semidirectDecomposeRep (spRightDerivation R n) (spRightOscillatorLieHom R n)
    (spRightOscillatorLieHom_bracket_iota R n) (hspRightUEACentral R n)
    (hspRightUEACentral_eq_iota R n) ρ uC (by rw [← hspRC_def]; exact hC)

/-- The two factor representations extracted by `hspLeftDecomposeRep` commute on `V`. -/
theorem hspLeftDecomposeRep_commute [Invertible (2 : R)] {V : Type*}
    [AddCommGroup V] [Module R V]
    (ρ : HspLeftLieAlgebra R n →ₗ⁅R⁆ Module.End R V)
    (uC : (Module.End R V)ˣ) (hC : ρ hspLC = uC)
    (M : LieAlgebra.Symplectic.sp (Fin n) R) (u : MatrixHeisenberg R n) :
    Commute ((hspLeftDecomposeRep R n ρ uC hC).1 M)
      ((hspLeftDecomposeRep R n ρ uC hC).2 u) :=
  semidirectDecomposeRep_commute (spLeftDerivation R n) (spLeftOscillatorLieHom R n)
    (spLeftOscillatorLieHom_bracket_iota R n) (hspLeftUEACentral R n)
    (hspLeftUEACentral_eq_iota R n) ρ uC (by rw [← hspLC_def]; exact hC) M u

/-- The two factor representations extracted by `hspRightDecomposeRep` commute on `V`. -/
theorem hspRightDecomposeRep_commute [Invertible (2 : R)] {V : Type*}
    [AddCommGroup V] [Module R V]
    (ρ : HspRightLieAlgebra R n →ₗ⁅R⁆ Module.End R V)
    (uC : (Module.End R V)ˣ) (hC : ρ hspRC = uC)
    (M : LieAlgebra.Symplectic.sp (Fin n) R) (u : MatrixHeisenberg R n) :
    Commute ((hspRightDecomposeRep R n ρ uC hC).1 M)
      ((hspRightDecomposeRep R n ρ uC hC).2 u) :=
  semidirectDecomposeRep_commute (spRightDerivation R n) (spRightOscillatorLieHom R n)
    (spRightOscillatorLieHom_bracket_iota R n) (hspRightUEACentral R n)
    (hspRightUEACentral_eq_iota R n) ρ uC (by rw [← hspRC_def]; exact hC) M u

/-- The Heisenberg factor extracted by `hspLeftDecomposeRep` coincides with the restriction of `ρ`
to `ℋ^{(n)}`. -/
@[simp]
theorem hspLeftDecomposeRep_snd [Invertible (2 : R)] {V : Type*}
    [AddCommGroup V] [Module R V]
    (ρ : HspLeftLieAlgebra R n →ₗ⁅R⁆ Module.End R V)
    (uC : (Module.End R V)ˣ) (hC : ρ hspLC = uC) (u : MatrixHeisenberg R n) :
    (hspLeftDecomposeRep R n ρ uC hC).2 u =
      ρ (LieAlgebra.SemiDirectSum.inl (spLeftDerivation R n) u) :=
  semidirectDecomposeRep_snd (spLeftDerivation R n) (spLeftOscillatorLieHom R n)
    (spLeftOscillatorLieHom_bracket_iota R n) (hspLeftUEACentral R n)
    (hspLeftUEACentral_eq_iota R n) ρ uC (by rw [← hspLC_def]; exact hC) u

/-- The Heisenberg factor extracted by `hspRightDecomposeRep` coincides with the restriction of `ρ`
to `ℋ^{(n)}`. -/
@[simp]
theorem hspRightDecomposeRep_snd [Invertible (2 : R)] {V : Type*}
    [AddCommGroup V] [Module R V]
    (ρ : HspRightLieAlgebra R n →ₗ⁅R⁆ Module.End R V)
    (uC : (Module.End R V)ˣ) (hC : ρ hspRC = uC) (u : MatrixHeisenberg R n) :
    (hspRightDecomposeRep R n ρ uC hC).2 u =
      ρ (LieAlgebra.SemiDirectSum.inl (spRightDerivation R n) u) :=
  semidirectDecomposeRep_snd (spRightDerivation R n) (spRightOscillatorLieHom R n)
    (spRightOscillatorLieHom_bracket_iota R n) (hspRightUEACentral R n)
    (hspRightUEACentral_eq_iota R n) ρ uC (by rw [← hspRC_def]; exact hC) u

end SymplecticUEAFactorization

end Papers.arxiv_2412_11604
