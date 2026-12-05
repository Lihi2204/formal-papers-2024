module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leon Kempen, Johan Pouwelse, "Offline
   Digital Euro: a Minimum Viable CBDC using Groth-Sahai proofs", arXiv:2407.13776,
   https://arxiv.org/abs/2407.13776. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.Pairing
public import CslibFrontier.Crypto.Computational.Pairing.Assumptions
public import CslibFrontier.Crypto.Computational.ElGamal
public import CslibFrontier.Crypto.Computational.ElGamal.OneWay
public import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Bilinear Pairings and Groth–Sahai Proofs

Formalizes Sections 5.2 and 5.3 (Equations 1, 2, and 3) of Leon Kempen and Johan Pouwelse,
"Offline Digital Euro: a Minimum Viable CBDC using Groth-Sahai proofs" (`arXiv:2407.13776`).

We reuse `Cslib.Crypto.PairingGroupFamily` as the canonical bilinear pairing carrier (writing
groups additively as `ZMod p`-modules), and reuse `PrimeOrderGroupFamily.elGamalEncrypt` /
`elGamalDecrypt` directly for the paper's Groth–Sahai commitments and trapdoor knowledge
extractors.

## Main definitions

* `extendedPairing`: the `2 × 2` extended bilinear map `E : G₁² × G₂² → G_T^{2×2}` (Eq. 1).
* `GSCrs`, `GSTrapdoor`, `GSRandomization`, `GSProof`: the CRS `(u, v)`, trapdoor `(α, β)`,
  receiver randomization tuple `(g₂^t, v^t, g₁^{-t}, u^{-t})` (§6.3), and 8-element proof
  `(c₁, c₂, d₁, d₂, π₁, π₂, θ₁, θ₂)` (§5.3).
* `gsCommitX`, `gsCommitY`: ElGamal-style commitments to `X ∈ G₁` and `Y ∈ G₂`.
* `gsProveWithRand`, `gsProve`: collaborative (§6.3) and standalone (§5.3) Groth–Sahai provers.
* `gsVerify`: the `2 × 2` extended-pairing verification equation (Eq. 2).
* `gsExtractX`, `gsExtractY`: trapdoor knowledge extraction equations (Eq. 3a–b).

## Main results

* `pair_nondegenerate_of_ne_zero`, `pair_left_injective`, `pair_right_injective`:
  non-degeneracy and generator injectivity for prime-order pairings (§5.2).
* `extendedPairing_add_left`, `extendedPairing_add_right`: bilinearity of `E` (§5.2).
* `gsVerify_gsProve`: **completeness** of Groth–Sahai proofs (Eq. 2).
* `gsExtractX_gsProve`, `gsExtractY_gsProve`: **extraction correctness** (Eq. 3a–b).
* `gsVerify_sound`: **perfect soundness** — any proof passing Eq. 2 under a trapdoor CRS
  extracts `(X, Y)` satisfying `e(X, Y) = T`.
* `gsVerify_iff_exists_gsProve`: **exact normal-form characterization** of valid proofs.
* `gsCommitX_oneWay_of_cdh`, `gsCommitX_indcpa_of_ddh`: commitment one-wayness under CDH and
  IND-CPA hiding under DDH (via `CslibFrontier`).
* `symmetric_gsCommitX_public_test_iff`, `symmetric_no_ddh`: formalization note establishing that
  on symmetric pairings (`P.G₁ = P.G₀.self`), DDH fails and `P.symmetricDDHCheck` publicly tests
  any candidate public key `X'` against `(c₁, c₂)`.
-/

public section

namespace Papers.arxiv_2407_13776

open Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily Cslib.Crypto.PairingGroupFamily
open Turing.MultiTapeTM
open scoped NNReal

section Pairings

variable (P : PairingGroupFamily) (d : P.G₀.Desc)

/-- Prime-order non-degeneracy (§5.2): pairing any nonzero element of `G₁` with any nonzero
element of `G₂` yields a nonzero element of `G_T`. -/
theorem pair_nondegenerate_of_ne_zero {u : P.G₀.Carrier d} {v : P.G₁.Carrier d}
    (hu : u ≠ 0) (hv : v ≠ 0) : P.pair d u v ≠ 0 := by
  obtain ⟨a, rfl⟩ := P.G₀.smul_generator_surjective d u
  obtain ⟨b, rfl⟩ : ∃ b : ZMod (P.G₀.order d), b • P.G₁.generator d = v :=
    P.G₁.toFamily.smul_generator_surjective d v
  have ha : a ≠ 0 := by
    intro h
    exact hu (by simp [h])
  have hb : b ≠ 0 := by
    intro h
    exact hv (by simp [h])
  rw [P.pair_smul_generator_smul_generator]
  intro hzero
  have hab : a * b = 0 := P.GT.toFamily.smul_generator_injective d (by simpa using hzero)
  exact mul_ne_zero ha hb hab

/-- Pairing with the generator `g₁` on the left is injective on `G₂`. -/
theorem pair_left_injective : Function.Injective (P.pair d (P.G₀.generator d)) := by
  intro v₁ v₂ h
  have hsub : P.pair d (P.G₀.generator d) (v₁ - v₂) = 0 := by
    rw [map_sub, h, sub_self]
  by_contra hne
  exact pair_nondegenerate_of_ne_zero P d (P.G₀.generator_ne_zero d) (sub_ne_zero.mpr hne) hsub

/-- Pairing with the generator `g₂` on the right is injective on `G₁`. -/
theorem pair_right_injective :
    Function.Injective fun u : P.G₀.Carrier d => P.pair d u (P.G₁.generator d) := by
  intro u₁ u₂ h
  dsimp only at h
  have hsub : P.pair d (u₁ - u₂) (P.G₁.generator d) = 0 := by
    rw [map_sub, LinearMap.sub_apply, h, sub_self]
  by_contra hne
  exact pair_nondegenerate_of_ne_zero P d (sub_ne_zero.mpr hne) (P.G₁.generator_ne_zero d) hsub

/-- **Extended bilinear map `E` (§5.2, Equation 1 / `ExpandedMaps`)**: maps `(g₁, g₂) ∈ G₁²` and
`(h₁, h₂) ∈ G₂²` to the `2 × 2` matrix of pairwise target-group pairings. -/
def extendedPairing (a : P.G₀.Carrier d × P.G₀.Carrier d)
    (b : P.G₁.Carrier d × P.G₁.Carrier d) :
    Matrix (Fin 2) (Fin 2) (P.GT.Carrier d) :=
  Matrix.of fun i j =>
    P.pair d (if i = 0 then a.1 else a.2) (if j = 0 then b.1 else b.2)

/-- Top-left entry `(0, 0)` of `extendedPairing`. -/
@[simp] theorem extendedPairing_apply_zero_zero (a : P.G₀.Carrier d × P.G₀.Carrier d)
    (b : P.G₁.Carrier d × P.G₁.Carrier d) :
    extendedPairing P d a b 0 0 = P.pair d a.1 b.1 := by
  rfl

/-- Top-right entry `(0, 1)` of `extendedPairing`. -/
@[simp] theorem extendedPairing_apply_zero_one (a : P.G₀.Carrier d × P.G₀.Carrier d)
    (b : P.G₁.Carrier d × P.G₁.Carrier d) :
    extendedPairing P d a b 0 1 = P.pair d a.1 b.2 := by
  rfl

/-- Bottom-left entry `(1, 0)` of `extendedPairing`. -/
@[simp] theorem extendedPairing_apply_one_zero (a : P.G₀.Carrier d × P.G₀.Carrier d)
    (b : P.G₁.Carrier d × P.G₁.Carrier d) :
    extendedPairing P d a b 1 0 = P.pair d a.2 b.1 := by
  rfl

/-- Bottom-right entry `(1, 1)` of `extendedPairing`. -/
@[simp] theorem extendedPairing_apply_one_one (a : P.G₀.Carrier d × P.G₀.Carrier d)
    (b : P.G₁.Carrier d × P.G₁.Carrier d) :
    extendedPairing P d a b 1 1 = P.pair d a.2 b.2 := by
  rfl

/-- **Left bilinearity of `E` (§5.2, lines 331–334)**: entrywise group addition in the first pair
splits into entrywise matrix addition in `G_T^{2×2}`. -/
theorem extendedPairing_add_left (a₁ a₂ : P.G₀.Carrier d × P.G₀.Carrier d)
    (b : P.G₁.Carrier d × P.G₁.Carrier d) :
    extendedPairing P d (a₁.1 + a₂.1, a₁.2 + a₂.2) b =
      extendedPairing P d a₁ b + extendedPairing P d a₂ b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [extendedPairing, map_add]

/-- **Right bilinearity of `E` (§5.2)**: entrywise group addition in the second pair splits into
entrywise matrix addition in `G_T^{2×2}`. -/
theorem extendedPairing_add_right (a : P.G₀.Carrier d × P.G₀.Carrier d)
    (b₁ b₂ : P.G₁.Carrier d × P.G₁.Carrier d) :
    extendedPairing P d a (b₁.1 + b₂.1, b₁.2 + b₂.2) =
      extendedPairing P d a b₁ + extendedPairing P d a b₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [extendedPairing, map_add]

/-- Left scalar linearity of `E` over `ZMod (P.G₀.order d)`. -/
theorem extendedPairing_smul_left (c : ZMod (P.G₀.order d))
    (a : P.G₀.Carrier d × P.G₀.Carrier d) (b : P.G₁.Carrier d × P.G₁.Carrier d) :
    extendedPairing P d (c • a.1, c • a.2) b = c • extendedPairing P d a b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [extendedPairing, map_smul]

/-- Right scalar linearity of `E` over `ZMod (P.G₀.order d)`. -/
theorem extendedPairing_smul_right (c : ZMod (P.G₀.order d))
    (a : P.G₀.Carrier d × P.G₀.Carrier d) (b : P.G₁.Carrier d × P.G₁.Carrier d) :
    extendedPairing P d a (c • b.1, c • b.2) = c • extendedPairing P d a b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [extendedPairing, map_smul]

end Pairings

section GrothSahai

variable (P : PairingGroupFamily) (d : P.G₀.Desc)

/-- Common Reference String parameters `(u, v) ∈ G₁ × G₂` used by the paper's Groth–Sahai
commitment and proof equations (§5.3, lines 376–424). -/
@[ext]
structure GSCrs where
  /-- Public CRS element `u ∈ G₁` (`u = α • g₁`). -/
  u : P.G₀.Carrier d
  /-- Public CRS element `v ∈ G₂` (`v = β • g₂`). -/
  v : P.G₁.Carrier d
  deriving DecidableEq

/-- TTP extraction trapdoor `(α, β)` generating the CRS `u = α • g₁`, `v = β • g₂` (§5.3,
lines 417–424). -/
@[ext]
structure GSTrapdoor where
  /-- Secret trapdoor exponent `α` with `u = α • g₁`. -/
  α : ZMod (P.G₀.order d)
  /-- Secret trapdoor exponent `β` with `v = β • g₂`. -/
  β : ZMod (P.G₀.order d)
  deriving DecidableEq

/-- The public CRS generated by a trapdoor `(α, β)`. -/
def GSTrapdoor.toCrs (td : GSTrapdoor P d) : GSCrs P d :=
  ⟨td.α • P.G₀.generator d, td.β • P.G₁.generator d⟩

/-- Every CRS `(u, v)` in a prime-order pairing group admits a unique trapdoor `(α, β)` with
`u = α • g₁` and `v = β • g₂`. -/
theorem crs_exists_unique_trapdoor (crs : GSCrs P d) :
    ∃! td : GSTrapdoor P d, td.toCrs P d = crs := by
  obtain ⟨α, hα⟩ : ∃ α : ZMod (P.G₀.order d), α • P.G₀.generator d = crs.u :=
    P.G₀.smul_generator_surjective d crs.u
  obtain ⟨β, hβ⟩ : ∃ β : ZMod (P.G₀.order d), β • P.G₁.generator d = crs.v :=
    P.G₁.toFamily.smul_generator_surjective d crs.v
  refine ⟨⟨α, β⟩, ?_, ?_⟩
  · ext
    · exact hα
    · exact hβ
  · rintro ⟨α', β'⟩ h
    have hu : α' • P.G₀.generator d = α • P.G₀.generator d := by
      have := congrArg GSCrs.u h
      exact this.trans hα.symm
    have hv : β' • P.G₁.generator d = β • P.G₁.generator d := by
      have := congrArg GSCrs.v h
      exact this.trans hβ.symm
    ext
    · exact P.G₀.smul_generator_injective d hu
    · exact P.G₁.toFamily.smul_generator_injective d hv

/-- Receiver-supplied randomization elements `(g₂^t, v^t, g₁^{-t}, u^{-t})` used in collaborative
transaction proof generation (§6.3, line 481). -/
@[ext]
structure GSRandomization where
  /-- Element `t • g₂` (multiplicatively `g₂^t`). -/
  g2Pow : P.G₁.Carrier d
  /-- Element `t • v` (multiplicatively `v^t`). -/
  vPow : P.G₁.Carrier d
  /-- Element `(-t) • g₁` (multiplicatively `g₁^{-t}`). -/
  g1NegPow : P.G₀.Carrier d
  /-- Element `(-t) • u` (multiplicatively `u^{-t}`). -/
  uNegPow : P.G₀.Carrier d
  deriving DecidableEq

/-- Constructs the four receiver randomization elements from a scalar `t ∈ ZMod p` (§6.3). -/
def GSRandomization.ofScalar (crs : GSCrs P d) (t : ZMod (P.G₀.order d)) :
    GSRandomization P d :=
  ⟨t • P.G₁.generator d, t • crs.v, (-t) • P.G₀.generator d, (-t) • crs.u⟩

/-- The `g₁^{-t}` component of `GSRandomization.ofScalar`. -/
@[simp] theorem GSRandomization.ofScalar_g1NegPow (crs : GSCrs P d) (t : ZMod (P.G₀.order d)) :
    (GSRandomization.ofScalar P d crs t).g1NegPow = (-t) • P.G₀.generator d := by
  rfl

/-- A Groth–Sahai proof `(c₁, c₂, d₁, d₂, π₁, π₂, θ₁, θ₂)` for a pairing-product equation
`e(X, Y) = T` (§5.3, lines 376–400). -/
@[ext]
structure GSProof where
  /-- First commitment component in `G₁`: `c₁ = r • g₁`. -/
  c₁ : P.G₀.Carrier d
  /-- Second commitment component in `G₁`: `c₂ = r • u + X`. -/
  c₂ : P.G₀.Carrier d
  /-- First commitment component in `G₂`: `d₁ = s • g₂`. -/
  d₁ : P.G₁.Carrier d
  /-- Second commitment component in `G₂`: `d₂ = s • v + Y`. -/
  d₂ : P.G₁.Carrier d
  /-- First proof element in `G₂`: `π₁ = r • d₁ + t • g₂`. -/
  π₁ : P.G₁.Carrier d
  /-- Second proof element in `G₂`: `π₂ = r • d₂ + t • v`. -/
  π₂ : P.G₁.Carrier d
  /-- First proof element in `G₁`: `θ₁ = (-t) • g₁`. -/
  θ₁ : P.G₀.Carrier d
  /-- Second proof element in `G₁`: `θ₂ = s • X + (-t) • u`. -/
  θ₂ : P.G₀.Carrier d
  deriving DecidableEq

/-- Commitment to `X ∈ G₁` with randomness `r` (§5.3, lines 376–377): directly instantiates
`CslibFrontier`'s ElGamal encryption `(r • g₁, r • u + X)`. -/
def gsCommitX (crs : GSCrs P d) (X : P.G₀.Carrier d) (r : ZMod (P.G₀.order d)) :
    P.G₀.Carrier d × P.G₀.Carrier d :=
  P.G₀.elGamalEncrypt d crs.u X r

/-- Commitment to `Y ∈ G₂` with randomness `s` (§5.3, lines 376–377): directly instantiates
`CslibFrontier`'s ElGamal encryption `(s • g₂, s • v + Y)`. -/
def gsCommitY (crs : GSCrs P d) (Y : P.G₁.Carrier d) (s : ZMod (P.G₀.order d)) :
    P.G₁.Carrier d × P.G₁.Carrier d :=
  P.G₁.toFamily.elGamalEncrypt d crs.v Y s

/-- Collaborative Groth–Sahai prover (§6.3, line 481): constructs the full proof using only the
receiver's four randomization elements `rand`, without needing the scalar `t`. -/
def gsProveWithRand (crs : GSCrs P d) (X : P.G₀.Carrier d) (Y : P.G₁.Carrier d)
    (r s : ZMod (P.G₀.order d)) (rand : GSRandomization P d) : GSProof P d :=
  let c := gsCommitX P d crs X r
  let dd := gsCommitY P d crs Y s
  { c₁ := c.1
    c₂ := c.2
    d₁ := dd.1
    d₂ := dd.2
    π₁ := r • dd.1 + rand.g2Pow
    π₂ := r • dd.2 + rand.vPow
    θ₁ := rand.g1NegPow
    θ₂ := s • X + rand.uNegPow }

/-- First commitment component `c₁` of `gsProveWithRand`. -/
@[simp] theorem gsProveWithRand_c₁ (crs : GSCrs P d) (X : P.G₀.Carrier d) (Y : P.G₁.Carrier d)
    (r s : ZMod (P.G₀.order d)) (rand : GSRandomization P d) :
    (gsProveWithRand P d crs X Y r s rand).c₁ = r • P.G₀.generator d := by
  rfl

/-- First `G₂`-commitment component `d₁` of `gsProveWithRand`. -/
@[simp] theorem gsProveWithRand_d₁ (crs : GSCrs P d) (X : P.G₀.Carrier d) (Y : P.G₁.Carrier d)
    (r s : ZMod (P.G₀.order d)) (rand : GSRandomization P d) :
    (gsProveWithRand P d crs X Y r s rand).d₁ = s • P.G₁.generator d := by
  rfl

/-- Second `G₂`-commitment component `d₂` of `gsProveWithRand`. -/
@[simp] theorem gsProveWithRand_d₂ (crs : GSCrs P d) (X : P.G₀.Carrier d) (Y : P.G₁.Carrier d)
    (r s : ZMod (P.G₀.order d)) (rand : GSRandomization P d) :
    (gsProveWithRand P d crs X Y r s rand).d₂ = s • crs.v + Y := by
  rfl

/-- First proof element `θ₁` of `gsProveWithRand`. -/
@[simp] theorem gsProveWithRand_θ₁ (crs : GSCrs P d) (X : P.G₀.Carrier d) (Y : P.G₁.Carrier d)
    (r s : ZMod (P.G₀.order d)) (rand : GSRandomization P d) :
    (gsProveWithRand P d crs X Y r s rand).θ₁ = rand.g1NegPow := by
  rfl

/-- Standalone Groth–Sahai prover (§5.3, lines 376–400) with witness `(X, Y)` and randomness
`(r, s, t)`. -/
def gsProve (crs : GSCrs P d) (X : P.G₀.Carrier d) (Y : P.G₁.Carrier d)
    (r s t : ZMod (P.G₀.order d)) : GSProof P d :=
  gsProveWithRand P d crs X Y r s (GSRandomization.ofScalar P d crs t)

/-- Collaborative proving with `GSRandomization.ofScalar crs t` equals standalone `gsProve`. -/
@[simp] theorem gsProveWithRand_ofScalar (crs : GSCrs P d) (X : P.G₀.Carrier d)
    (Y : P.G₁.Carrier d) (r s t : ZMod (P.G₀.order d)) :
    gsProveWithRand P d crs X Y r s (GSRandomization.ofScalar P d crs t) =
      gsProve P d crs X Y r s t := by
  rfl

/-- Additive counterpart of the target matrix `[[1, 1], [1, T]]` in Equation 2 (§5.3, line 408). -/
def gsTargetMatrix (T : P.GT.Carrier d) : Matrix (Fin 2) (Fin 2) (P.GT.Carrier d) :=
  Matrix.of fun i j => if i = 1 ∧ j = 1 then T else 0

/-- Top-left entry `(0, 0)` of `gsTargetMatrix`. -/
@[simp] theorem gsTargetMatrix_apply_zero_zero (T : P.GT.Carrier d) :
    gsTargetMatrix P d T 0 0 = 0 := by
  rfl

/-- Top-right entry `(0, 1)` of `gsTargetMatrix`. -/
@[simp] theorem gsTargetMatrix_apply_zero_one (T : P.GT.Carrier d) :
    gsTargetMatrix P d T 0 1 = 0 := by
  rfl

/-- Bottom-left entry `(1, 0)` of `gsTargetMatrix`. -/
@[simp] theorem gsTargetMatrix_apply_one_zero (T : P.GT.Carrier d) :
    gsTargetMatrix P d T 1 0 = 0 := by
  rfl

/-- Bottom-right entry `(1, 1)` of `gsTargetMatrix`. -/
@[simp] theorem gsTargetMatrix_apply_one_one (T : P.GT.Carrier d) :
    gsTargetMatrix P d T 1 1 = T := by
  rfl

/-- **Groth–Sahai verification equation (§5.3, Equation 2 / `GSVerification`)**:
`E((c₁, c₂), (d₁, d₂)) = E((g₁, u), (π₁, π₂)) + E((θ₁, θ₂), (g₂, v)) + [[0, 0], [0, T]]`. -/
def gsVerify (crs : GSCrs P d) (T : P.GT.Carrier d) (pf : GSProof P d) : Prop :=
  extendedPairing P d (pf.c₁, pf.c₂) (pf.d₁, pf.d₂) =
    extendedPairing P d (P.G₀.generator d, crs.u) (pf.π₁, pf.π₂) +
      extendedPairing P d (pf.θ₁, pf.θ₂) (P.G₁.generator d, crs.v) +
      gsTargetMatrix P d T

/-- **Knowledge extractor for `X` (§5.3, Equation 3a / `Knowledge extractor`)**:
`X = c₂ - α • c₁` (multiplicatively `c₁^{-α} c₂`), directly using `elGamalDecrypt`. -/
def gsExtractX (α : ZMod (P.G₀.order d)) (pf : GSProof P d) : P.G₀.Carrier d :=
  P.G₀.elGamalDecrypt d α (pf.c₁, pf.c₂)

/-- **Knowledge extractor for `Y` (§5.3, Equation 3b / `Knowledge extractor`)**:
`Y = d₂ - β • d₁` (multiplicatively `d₁^{-β} d₂`), directly using `elGamalDecrypt`. -/
def gsExtractY (β : ZMod (P.G₀.order d)) (pf : GSProof P d) : P.G₁.Carrier d :=
  P.G₁.toFamily.elGamalDecrypt d β (pf.d₁, pf.d₂)

/-- Elementwise expansion of Equation 2 (`GSVerification`, §5.3, lines 411–415). -/
theorem gsVerify_iff_entries (crs : GSCrs P d) (T : P.GT.Carrier d) (pf : GSProof P d) :
    gsVerify P d crs T pf ↔
      P.pair d pf.c₁ pf.d₁ =
          P.pair d (P.G₀.generator d) pf.π₁ + P.pair d pf.θ₁ (P.G₁.generator d) ∧
        P.pair d pf.c₁ pf.d₂ =
          P.pair d (P.G₀.generator d) pf.π₂ + P.pair d pf.θ₁ crs.v ∧
        P.pair d pf.c₂ pf.d₁ =
          P.pair d crs.u pf.π₁ + P.pair d pf.θ₂ (P.G₁.generator d) ∧
        P.pair d pf.c₂ pf.d₂ =
          P.pair d crs.u pf.π₂ + P.pair d pf.θ₂ crs.v + T := by
  unfold gsVerify
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using congrArg (fun M => M 0 0) h
    · simpa using congrArg (fun M => M 0 1) h
    · simpa using congrArg (fun M => M 1 0) h
    · simpa using congrArg (fun M => M 1 1) h
  · rintro ⟨h00, h01, h10, h11⟩
    ext i j
    fin_cases i <;> fin_cases j
    · simpa using h00
    · simpa using h01
    · simpa using h10
    · simpa using h11

/-- **Completeness of Groth–Sahai proofs (§5.3, Equation 2)**: for any CRS `(u, v)`, any witness
`(X, Y)` satisfying `e(X, Y) = T`, and any randomness `(r, s, t)`, the proof `gsProve` passes
Equation 2 (`gsVerify`). -/
theorem gsVerify_gsProve (crs : GSCrs P d) (X : P.G₀.Carrier d) (Y : P.G₁.Carrier d)
    (T : P.GT.Carrier d) (hXY : P.pair d X Y = T) (r s t : ZMod (P.G₀.order d)) :
    gsVerify P d crs T (gsProve P d crs X Y r s t) := by
  rw [gsVerify_iff_entries]
  simp only [gsProve, gsProveWithRand, GSRandomization.ofScalar, gsCommitX, gsCommitY,
    PrimeOrderGroupFamily.elGamalEncrypt, PrimeOrderGroupFamily.Companion.toFamily]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [map_add, map_smul, LinearMap.smul_apply, neg_smul, map_neg, LinearMap.neg_apply,
      smul_smul, mul_comm r s]
    abel
  · simp only [map_add, map_smul, LinearMap.smul_apply, neg_smul, map_neg, LinearMap.neg_apply,
      smul_add, smul_smul, mul_comm r s]
    abel
  · simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, neg_smul, map_neg,
      LinearMap.neg_apply, smul_add, smul_smul, mul_comm r s]
    abel
  · simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, neg_smul, map_neg,
      LinearMap.neg_apply, smul_add, smul_smul, mul_comm r s, hXY]
    abel

/-- Collaborative completeness (§6.3): `gsProveWithRand` with honest `GSRandomization.ofScalar`
passes `gsVerify`. -/
theorem gsVerify_gsProveWithRand (crs : GSCrs P d) (X : P.G₀.Carrier d) (Y : P.G₁.Carrier d)
    (T : P.GT.Carrier d) (hXY : P.pair d X Y = T) (r s t : ZMod (P.G₀.order d)) :
    gsVerify P d crs T (gsProveWithRand P d crs X Y r s (GSRandomization.ofScalar P d crs t)) :=
  gsVerify_gsProve P d crs X Y T hXY r s t

/-- **Knowledge extraction correctness for `X` on collaborative proofs**: `gsExtractX` recovers
`X` from any `gsProveWithRand` proof regardless of `rand`. -/
@[simp] theorem gsExtractX_gsProveWithRand (td : GSTrapdoor P d) (X : P.G₀.Carrier d)
    (Y : P.G₁.Carrier d) (r s : ZMod (P.G₀.order d)) (rand : GSRandomization P d) :
    gsExtractX P d td.α (gsProveWithRand P d (td.toCrs P d) X Y r s rand) = X := by
  simp [gsExtractX, gsProveWithRand, gsCommitX, GSTrapdoor.toCrs]

/-- **Knowledge extraction correctness for `X` (§5.3, Equation 3a)**: under CRS `td.toCrs`,
`gsExtractX td.α` recovers `X` from any honest proof. -/
@[simp] theorem gsExtractX_gsProve (td : GSTrapdoor P d) (X : P.G₀.Carrier d) (Y : P.G₁.Carrier d)
    (r s t : ZMod (P.G₀.order d)) :
    gsExtractX P d td.α (gsProve P d (td.toCrs P d) X Y r s t) = X :=
  gsExtractX_gsProveWithRand P d td X Y r s (GSRandomization.ofScalar P d (td.toCrs P d) t)

/-- **Knowledge extraction correctness for `Y` (§5.3, Equation 3b)**: under CRS `td.toCrs`,
`gsExtractY td.β` recovers `Y` from any honest proof. -/
@[simp] theorem gsExtractY_gsProve (td : GSTrapdoor P d) (X : P.G₀.Carrier d) (Y : P.G₁.Carrier d)
    (r s t : ZMod (P.G₀.order d)) :
    gsExtractY P d td.β (gsProve P d (td.toCrs P d) X Y r s t) = Y := by
  simpa [gsExtractY, gsProve, gsProveWithRand, gsCommitY, GSTrapdoor.toCrs,
    PrimeOrderGroupFamily.Companion.toFamily] using
    P.G₁.toFamily.elGamalDecrypt_elGamalEncrypt d td.β s Y

/-- **Perfect Soundness & Extractability of Groth–Sahai Proofs (§5.3)**: for ANY proof `pf`
passing Equation 2 under `td.toCrs`, the trapdoor-extracted elements `(X, Y)` unconditionally
satisfy the pairing-product equation `e(X, Y) = T`. -/
theorem gsVerify_sound (td : GSTrapdoor P d) (T : P.GT.Carrier d) (pf : GSProof P d)
    (hver : gsVerify P d (td.toCrs P d) T pf) :
    P.pair d (gsExtractX P d td.α pf) (gsExtractY P d td.β pf) = T := by
  rw [gsVerify_iff_entries] at hver
  rcases hver with ⟨h00, h01, h10, h11⟩
  simp only [GSTrapdoor.toCrs, map_smul, LinearMap.smul_apply] at h00 h01 h10 h11
  simp only [gsExtractX, gsExtractY, PrimeOrderGroupFamily.elGamalDecrypt,
    PrimeOrderGroupFamily.Companion.toFamily, map_sub, LinearMap.sub_apply,
    map_smul, LinearMap.smul_apply]
  rw [h00, h01, h10, h11]
  simp only [smul_add, smul_sub, smul_smul, mul_comm td.α td.β]
  abel

/-- **Exact Normal-Form Characterization of Valid Groth–Sahai Proofs**: under a trapdoor CRS
`td.toCrs`, a tuple `pf` passes verification `gsVerify` if and only if it is the honest Groth–Sahai
proof for a unique witness `(X, Y)` satisfying `e(X, Y) = T` and unique randomness `(r, s, t)`. -/
theorem gsVerify_iff_exists_gsProve (td : GSTrapdoor P d) (T : P.GT.Carrier d) (pf : GSProof P d) :
    gsVerify P d (td.toCrs P d) T pf ↔
      ∃ X Y r s t, P.pair d X Y = T ∧ pf = gsProve P d (td.toCrs P d) X Y r s t := by
  constructor
  · intro hver
    have hsound := gsVerify_sound P d td T pf hver
    set X := gsExtractX P d td.α pf
    set Y := gsExtractY P d td.β pf
    obtain ⟨r, hr⟩ : ∃ r : ZMod (P.G₀.order d), r • P.G₀.generator d = pf.c₁ :=
      P.G₀.smul_generator_surjective d pf.c₁
    obtain ⟨s, hs⟩ : ∃ s : ZMod (P.G₀.order d), s • P.G₁.generator d = pf.d₁ :=
      P.G₁.toFamily.smul_generator_surjective d pf.d₁
    obtain ⟨negT, hnegT⟩ : ∃ negT : ZMod (P.G₀.order d), negT • P.G₀.generator d = pf.θ₁ :=
      P.G₀.smul_generator_surjective d pf.θ₁
    set t := -negT
    have ht : (-t) • P.G₀.generator d = pf.θ₁ := by
      simpa [t] using hnegT
    have hc₂ : r • (td.toCrs P d).u + X = pf.c₂ := by
      simp only [X, gsExtractX, PrimeOrderGroupFamily.elGamalDecrypt, GSTrapdoor.toCrs,
        smul_smul, mul_comm r td.α]
      rw [← smul_smul, hr]
      abel
    have hd₂ : s • (td.toCrs P d).v + Y = pf.d₂ := by
      simp only [Y, gsExtractY, PrimeOrderGroupFamily.elGamalDecrypt,
        PrimeOrderGroupFamily.Companion.toFamily, GSTrapdoor.toCrs, smul_smul, mul_comm s td.β]
      rw [← smul_smul, hs]
      abel
    rw [gsVerify_iff_entries] at hver
    rcases hver with ⟨h00, h01, h10, _⟩
    have hπ₁ : pf.π₁ = r • pf.d₁ + t • P.G₁.generator d := by
      apply pair_left_injective P d
      have hsub : P.pair d (P.G₀.generator d) pf.π₁ =
          P.pair d pf.c₁ pf.d₁ - P.pair d pf.θ₁ (P.G₁.generator d) := by
        rw [h00]
        abel
      rw [hsub, ← hr, ← ht]
      simp only [map_add, map_smul, LinearMap.smul_apply, neg_smul, map_neg, LinearMap.neg_apply,
        sub_neg_eq_add]
    have hπ₂ : pf.π₂ = r • pf.d₂ + t • (td.toCrs P d).v := by
      apply pair_left_injective P d
      have hsub : P.pair d (P.G₀.generator d) pf.π₂ =
          P.pair d pf.c₁ pf.d₂ - P.pair d pf.θ₁ (td.toCrs P d).v := by
        rw [h01]
        abel
      rw [hsub, ← hr, ← ht]
      simp only [map_add, map_smul, LinearMap.smul_apply, neg_smul, map_neg, LinearMap.neg_apply,
        sub_neg_eq_add]
    have hθ₂ : pf.θ₂ = s • X + (-t) • (td.toCrs P d).u := by
      apply pair_right_injective P d
      dsimp only
      have hsub : P.pair d pf.θ₂ (P.G₁.generator d) =
          P.pair d pf.c₂ pf.d₁ - P.pair d (td.toCrs P d).u pf.π₁ := by
        rw [h10]
        abel
      rw [hsub, ← hc₂, hπ₁, ← hs]
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
        neg_smul, map_neg, LinearMap.neg_apply, smul_add, smul_smul, mul_comm r s]
      abel
    refine ⟨X, Y, r, s, t, hsound, ?_⟩
    ext
    · exact hr.symm
    · exact hc₂.symm
    · exact hs.symm
    · exact hd₂.symm
    · simp only [gsProve, gsProveWithRand, GSRandomization.ofScalar, gsCommitY,
        PrimeOrderGroupFamily.elGamalEncrypt, PrimeOrderGroupFamily.Companion.toFamily]
      rw [hs, hπ₁]
    · simp only [gsProve, gsProveWithRand, GSRandomization.ofScalar, gsCommitY,
        PrimeOrderGroupFamily.elGamalEncrypt, PrimeOrderGroupFamily.Companion.toFamily]
      rw [hd₂, hπ₂]
    · exact ht.symm
    · exact hθ₂
  · rintro ⟨X, Y, r, s, t, hXY, rfl⟩
    exact gsVerify_gsProve P d (td.toCrs P d) X Y T hXY r s t

end GrothSahai

section CommitmentSecurity

/-- **One-wayness of the Groth–Sahai `X`-commitment under CDH (§4 & §5.3)**: since
`gsCommitX` is `P.G₀.elGamalEncrypt`, under `P.G₀.CDH setup` every uniform strict PPT adversary
has negligible probability of recovering a uniformly sampled committed public key `X` from
`(c₁, c₂)` alone. -/
theorem gsCommitX_oneWay_of_cdh (P : PairingGroupFamily) {setup : ℕ → PMF P.G₀.Desc}
    (hCDH : P.G₀.CDH setup) (A : P.G₀.ElGamalOWAdversary) (hA : A.IsPPT) :
    Negligible fun n => Game.succProbability (P.G₀.elGamalOWGame setup A n) :=
  hCDH.elGamal_oneWay_ideal A hA

/-- **IND-CPA hiding of the Groth–Sahai `X`-commitment under DDH (asymmetric pairings)**:
when `P.G₀.DDH setup` holds (e.g. Type-3 asymmetric pairings), the commitment `(c₁, c₂)` is
computationally indistinguishable across any admissible pair of encoded public keys. -/
theorem gsCommitX_indcpa_of_ddh (P : PairingGroupFamily) {setup : ℕ → PMF P.G₀.Desc}
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    (hDDH : P.G₀.DDH setup)
    (hvalid : ComputableInPolyTime
      (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encPair encUnary (encPair encBits (encPair encBits encBits))) encBool)
    (hsound : P.G₀.AdmitsGroupElements (fun _ m => m) valid)
    {adversary : Encryption.WordAdversary} (hA : adversary.IsPPT) :
    Negligible fun n =>
      Game.advantage (P.G₀.elGamalGroupCPAGameOn valid setup adversary false n)
        (P.G₀.elGamalGroupCPAGameOn valid setup adversary true n) :=
  hDDH.negligible_elGamalGroupCPAGameOn_ideal hvalid hsound hA

/-- **Formalization note — Symmetric-pairing DDH failure (§5.3 & §7.3–7.4)**: on any symmetric
pairing (`P.G₁ = P.G₀.self`, such as Type A and Type E curves), `DDH` fails in `G₁` for every
setup law (`PairingGroupFamily.not_ddh_of_symmetric`). -/
theorem symmetric_no_ddh (P : PairingGroupFamily) (hsym : P.G₁ = P.G₀.self)
    (setup : ℕ → PMF P.G₀.Desc) : ¬ P.G₀.DDH setup :=
  P.not_ddh_of_symmetric hsym setup

/-- **Formalization note — Public key-membership test on symmetric pairings**: on any symmetric
pairing (`P.G₁ = P.G₀.self`), given ONLY the public CRS `(g₁, u)` and any valid Groth–Sahai proof
`pf` (without the TTP trapdoor `α`), the polynomial-time pairing check
`P.symmetricDDHCheck d (encode c₁) (encode u) (encode (c₂ - X'))` returns `true` if and only if
the candidate public key `X'` equals the committed public key `X = gsExtractX P d td.α pf`. -/
theorem symmetric_gsCommitX_public_test_iff (P : PairingGroupFamily) (hsym : P.G₁ = P.G₀.self)
    (d : P.G₀.Desc) (td : GSTrapdoor P d) (pf : GSProof P d) (X' : P.G₀.Carrier d) :
    P.symmetricDDHCheck d (P.G₀.encode d pf.c₁) (P.G₀.encode d (td.toCrs P d).u)
        (P.G₀.encode d (pf.c₂ - X')) = true ↔
      X' = gsExtractX P d td.α pf := by
  dsimp only [PairingGroupFamily.symmetricDDHCheck]
  rw [decide_eq_true_eq]
  obtain ⟨G₀, G₁, GT, pair, hgen, pe, hpe, hppt⟩ := P
  dsimp only at hsym
  subst hsym
  obtain ⟨r, hr⟩ : ∃ r : ZMod (G₀.order d), r • G₀.generator d = pf.c₁ :=
    G₀.smul_generator_surjective d pf.c₁
  simp only [GSTrapdoor.toCrs, gsExtractX, PrimeOrderGroupFamily.elGamalDecrypt]
  change pe (d, G₀.encode d pf.c₁, G₀.self.encode d (td.α • G₀.generator d)) =
      pe (d, G₀.encode d (G₀.generator d), G₀.self.encode d (pf.c₂ - X')) ↔
    X' = pf.c₂ - td.α • pf.c₁
  rw [hpe, hpe, (GT.encode_injective d).eq_iff]
  have hlhs : pair d pf.c₁ (td.α • G₀.generator d) =
      pair d (G₀.generator d) (td.α • pf.c₁) := by
    rw [← hr]
    simp only [map_smul, LinearMap.smul_apply, smul_smul]
  rw [hlhs]
  have hinj : Function.Injective (pair d (G₀.generator d)) := by
    intro v₁ v₂ h
    obtain ⟨b₁, rfl⟩ : ∃ b₁ : ZMod (G₀.order d), b₁ • G₀.generator d = v₁ :=
      G₀.smul_generator_surjective d v₁
    obtain ⟨b₂, rfl⟩ : ∃ b₂ : ZMod (G₀.order d), b₂ • G₀.generator d = v₂ :=
      G₀.smul_generator_surjective d v₂
    simp only [map_smul, hgen] at h
    rw [GT.toFamily.smul_generator_injective d h]
  rw [hinj.eq_iff]
  constructor
  · intro h
    have := congrArg (fun z => pf.c₂ - z) h
    simpa only [sub_sub_cancel] using this.symm
  · intro h
    rw [h, sub_sub_cancel]

end CommitmentSecurity

end Papers.arxiv_2407_13776

end
