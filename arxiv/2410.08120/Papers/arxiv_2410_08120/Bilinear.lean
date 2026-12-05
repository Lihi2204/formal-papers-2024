module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei-Hao Chen, Chun-I Fan, Yi-Fan Tseng,
   "CCA-Secure Key-Aggregate Proxy Re-Encryption for Secure Cloud Storage", arXiv:2410.08120,
   https://arxiv.org/abs/2410.08120. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_08120/README.md.
-/

public import CslibFrontier.Crypto.Computational.Pairing
public import CslibFrontier.Crypto.Game.Experiment
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.LinearAlgebra.BilinearMap
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Symmetric Bilinear Groups and the 3-wDBDHI Problem

Formalization of Sections 2.1 and 2.2 of Chen, Fan, and Tseng,
*CCA-Secure Key-Aggregate Proxy Re-Encryption for Secure Cloud Storage* (`arXiv:2410.08120`,
`main.tex:163-187`).

Following `Cslib.Crypto.PairingGroupFamily`, prime-order cyclic groups are written additively as
one-dimensional `ZMod p`-modules (`α • g` represents `g ^ α`, `x + y` represents `x · y`, and `0`
represents the identity `1`).

## Main definitions

* `Papers.arxiv_2410_08120.SymmetricBilinearGroup`: a symmetric prime-order bilinear group
  `(G, GT, p, e, g)` matching Definition 2.1 (`main.tex:165-172`).
* `Papers.arxiv_2410_08120.SymmetricBilinearGroup.ofPairingGroupFamily`: canonical bridge from a
  symmetric `Cslib.Crypto.PairingGroupFamily` (`P.G₁ = P.G₀.self`).
* `Papers.arxiv_2410_08120.zmodBilinearGroup`: concrete prime-order symmetric bilinear group on
  `ZMod p` for intended-domain non-vacuity witnesses.
* `Papers.arxiv_2410_08120.wdbdhi3OrigRealExperiment`, `wdbdhi3OrigRandomExperiment`,
  `wdbdhi3OrigAdvantage`: the `(g, g^a, g^{a^2}, g^{a^3}, g^b, e(g, g)^{b/a})` formulation of
  3-wDBDHI (Definition 2.2, `main.tex:176-187`).
* `Papers.arxiv_2410_08120.wdbdhi3RealExperiment`, `wdbdhi3RandomExperiment`,
  `wdbdhi3Advantage`, `wdbdhi3FixedRealExperiment`, `wdbdhi3FixedRandomExperiment`,
  `wdbdhi3FixedAdvantage`: the equivalent inverted formulation
  `(g, g^{1/a}, g^a, g^{a^2}, g^b, e(g, g)^{b/a^2})`.

## Main results

* `Papers.arxiv_2410_08120.SymmetricBilinearGroup.e_smul_smul`: bilinearity
  `e(a • x, b • y) = (a * b) • e(x, y)`.
* `Papers.arxiv_2410_08120.SymmetricBilinearGroup.e_ne_zero_of_ne_zero`: non-degeneracy
  (`x ≠ 0 → y ≠ 0 → e(x, y) ≠ 0`).
* `Papers.arxiv_2410_08120.wdbdhi3OrigAdvantage_eq_wdbdhi3Advantage`: exact equivalence of the
  two 3-wDBDHI formulations asserted in Definition 2.2 (`main.tex:178`).
-/

public section

namespace Papers.arxiv_2410_08120

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal

/-- A symmetric prime-order bilinear group `(G, GT, e)` of prime order `p` with distinguished
generator `g ∈ G` (Definition 2.1, `main.tex:165-172`). Groups are written additively as
`ZMod p`-modules, matching `Cslib.Crypto.PairingGroupFamily`. -/
structure SymmetricBilinearGroup where
  /-- Prime group order `p`. -/
  p : ℕ
  /-- Primality of `p`. -/
  prime_p : p.Prime
  /-- Source cyclic group `G` (written additively). -/
  G : Type
  /-- Target cyclic group `GT` (written additively). -/
  GT : Type
  /-- Additive abelian group structure on `G`. -/
  [addCommGroupG : AddCommGroup G]
  /-- Additive abelian group structure on `GT`. -/
  [addCommGroupGT : AddCommGroup GT]
  /-- `ZMod p`-module structure on `G` (exponentiation by `ZMod p`). -/
  [moduleG : Module (ZMod p) G]
  /-- `ZMod p`-module structure on `GT` (exponentiation by `ZMod p`). -/
  [moduleGT : Module (ZMod p) GT]
  /-- Finiteness of `G`. -/
  [fintypeG : Fintype G]
  /-- Finiteness of `GT`. -/
  [fintypeGT : Fintype GT]
  /-- Decidable equality on `G`. -/
  [decEqG : DecidableEq G]
  /-- Decidable equality on `GT`. -/
  [decEqGT : DecidableEq GT]
  /-- `|G| = p`. -/
  card_G : Fintype.card G = p
  /-- `|GT| = p`. -/
  card_GT : Fintype.card GT = p
  /-- Distinguished generator `g` of `G`. -/
  g : G
  /-- The generator `g` is non-identity. -/
  g_ne_zero : g ≠ 0
  /-- Symmetric bilinear pairing `e : G × G → GT`. -/
  e : G →ₗ[ZMod p] G →ₗ[ZMod p] GT
  /-- Non-degeneracy on the generator: `e(g, g) ≠ 0`. -/
  e_g_g_ne_zero : e g g ≠ 0

namespace SymmetricBilinearGroup

variable (B : SymmetricBilinearGroup)

/-- `AddCommGroup` on `B.G`. -/
instance instAddCommGroupG : AddCommGroup B.G := B.addCommGroupG

/-- `AddCommGroup` on `B.GT`. -/
instance instAddCommGroupGT : AddCommGroup B.GT := B.addCommGroupGT

/-- `ZMod B.p`-module structure on `B.G`. -/
instance instModuleG : Module (ZMod B.p) B.G := B.moduleG

/-- `ZMod B.p`-module structure on `B.GT`. -/
instance instModuleGT : Module (ZMod B.p) B.GT := B.moduleGT

/-- `Fintype` on `B.G`. -/
instance instFintypeG : Fintype B.G := B.fintypeG

/-- `Fintype` on `B.GT`. -/
instance instFintypeGT : Fintype B.GT := B.fintypeGT

/-- `DecidableEq` on `B.G`. -/
instance instDecidableEqG : DecidableEq B.G := B.decEqG

/-- `DecidableEq` on `B.GT`. -/
instance instDecidableEqGT : DecidableEq B.GT := B.decEqGT

/-- `B.p` is nonzero since it is prime. -/
instance instNeZeroP : NeZero B.p := ⟨B.prime_p.ne_zero⟩

/-- `B.G` is nonempty because it contains `0`. -/
instance instNonemptyG : Nonempty B.G := ⟨0⟩

/-- `B.GT` is nonempty because it contains `0`. -/
instance instNonemptyGT : Nonempty B.GT := ⟨0⟩

/-- The target group generator `Z = e(g, g)`. -/
@[expose] def Z : B.GT := B.e B.g B.g

/-- Pairing the generator with itself yields `B.Z`. -/
@[simp] theorem e_g_g : B.e B.g B.g = B.Z := rfl

/-- `Z = e(g, g)` is nonzero. -/
theorem Z_ne_zero : B.Z ≠ 0 := B.e_g_g_ne_zero

/-- Bilinearity of the pairing: `e(a • x, b • y) = (a * b) • e(x, y)`. -/
theorem e_smul_smul (a b : ZMod B.p) (x y : B.G) :
    B.e (a • x) (b • y) = (a * b) • B.e x y := by
  rw [LinearMap.map_smul₂, map_smul, smul_smul]

/-- Pairing of multiples of the generator `g`. -/
theorem e_smul_g_smul_g (a b : ZMod B.p) :
    B.e (a • B.g) (b • B.g) = (a * b) • B.Z := by
  rw [e_smul_smul, Z]

/-- Scalar multiplication on `g` is injective (`ZMod p` is a field). -/
theorem smul_g_injective : Function.Injective (fun a : ZMod B.p => a • B.g) := by
  have : Fact B.p.Prime := ⟨B.prime_p⟩
  exact smul_left_injective (ZMod B.p) B.g_ne_zero

/-- Scalar multiplication on `g` is surjective onto `B.G`. -/
theorem smul_g_surjective : Function.Surjective (fun a : ZMod B.p => a • B.g) := by
  have hcard : Fintype.card (ZMod B.p) = Fintype.card B.G := by
    rw [ZMod.card, B.card_G]
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨B.smul_g_injective, hcard⟩ |>.2

/-- Scalar multiplication on `g` is a bijection `ZMod B.p ≃ B.G`. -/
theorem smul_g_bijective : Function.Bijective (fun a : ZMod B.p => a • B.g) :=
  ⟨B.smul_g_injective, B.smul_g_surjective⟩

/-- Scalar multiplication on `Z = e(g, g)` is injective. -/
theorem smul_Z_injective : Function.Injective (fun a : ZMod B.p => a • B.Z) := by
  have : Fact B.p.Prime := ⟨B.prime_p⟩
  exact smul_left_injective (ZMod B.p) B.Z_ne_zero

/-- Scalar multiplication on `Z = e(g, g)` is surjective onto `B.GT`. -/
theorem smul_Z_surjective : Function.Surjective (fun a : ZMod B.p => a • B.Z) := by
  have hcard : Fintype.card (ZMod B.p) = Fintype.card B.GT := by
    rw [ZMod.card, B.card_GT]
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨B.smul_Z_injective, hcard⟩ |>.2

/-- Scalar multiplication on `Z` is a bijection `ZMod B.p ≃ B.GT`. -/
theorem smul_Z_bijective : Function.Bijective (fun a : ZMod B.p => a • B.Z) :=
  ⟨B.smul_Z_injective, B.smul_Z_surjective⟩

/-- Symmetry of the bilinear pairing on a cyclic source group: `e(x, y) = e(y, x)`. -/
theorem e_comm (x y : B.G) : B.e x y = B.e y x := by
  obtain ⟨a, rfl⟩ := B.smul_g_surjective x
  obtain ⟨b, rfl⟩ := B.smul_g_surjective y
  rw [B.e_smul_g_smul_g, B.e_smul_g_smul_g, mul_comm]

/-- Non-degeneracy (Definition 2.1, `main.tex:169`): for any nonzero `x, y ∈ G`, `e(x, y) ≠ 0`. -/
theorem e_ne_zero_of_ne_zero {x y : B.G} (hx : x ≠ 0) (hy : y ≠ 0) : B.e x y ≠ 0 := by
  have : Fact B.p.Prime := ⟨B.prime_p⟩
  obtain ⟨a, rfl⟩ := B.smul_g_surjective x
  obtain ⟨b, rfl⟩ := B.smul_g_surjective y
  have ha : a ≠ 0 := fun h => hx (by simp [h])
  have hb : b ≠ 0 := fun h => hy (by simp [h])
  rw [B.e_smul_g_smul_g]
  intro hzero
  have hab : a * b = 0 := B.smul_Z_injective (by simpa using hzero)
  exact mul_ne_zero ha hb hab

/-- Non-degenerate cancellation on the right: if `d ≠ 0` and `e(x, d) = e(y, d)`, then `x = y`. -/
theorem eq_of_e_right_eq {d x y : B.G} (hd : d ≠ 0) (h : B.e x d = B.e y d) : x = y := by
  have hsub : B.e (x - y) d = 0 := by
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
    exact h
  by_contra hne
  exact B.e_ne_zero_of_ne_zero (sub_ne_zero.mpr hne) hd hsub

/-- Non-degenerate cancellation on the left: if `d ≠ 0` and `e(d, x) = e(d, y)`, then `x = y`. -/
theorem eq_of_e_left_eq {d x y : B.G} (hd : d ≠ 0) (h : B.e d x = B.e d y) : x = y :=
  B.eq_of_e_right_eq hd (by rw [B.e_comm x d, B.e_comm y d, h])

/-- Every nonzero element `d ∈ G` generates `G`: `a ↦ a • d` is bijective. -/
theorem smul_ne_zero_bijective {d : B.G} (hd : d ≠ 0) :
    Function.Bijective (fun a : ZMod B.p => a • d) := by
  have : Fact B.p.Prime := ⟨B.prime_p⟩
  have hinj : Function.Injective (fun a : ZMod B.p => a • d) :=
    smul_left_injective (ZMod B.p) hd
  have hcard : Fintype.card (ZMod B.p) = Fintype.card B.G := by
    rw [ZMod.card, B.card_G]
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩

/-- Replacing the distinguished generator of `B` by `c • B.g` for a unit `c : (ZMod B.p)ˣ`. -/
def withGenerator (c : (ZMod B.p)ˣ) : SymmetricBilinearGroup where
  p := B.p
  prime_p := B.prime_p
  G := B.G
  GT := B.GT
  addCommGroupG := B.addCommGroupG
  addCommGroupGT := B.addCommGroupGT
  moduleG := B.moduleG
  moduleGT := B.moduleGT
  fintypeG := B.fintypeG
  fintypeGT := B.fintypeGT
  decEqG := B.decEqG
  decEqGT := B.decEqGT
  card_G := B.card_G
  card_GT := B.card_GT
  g := (c : ZMod B.p) • B.g
  g_ne_zero := by
    have : Fact B.p.Prime := ⟨B.prime_p⟩
    intro h
    have hc : (c : ZMod B.p) = 0 := B.smul_g_injective (by simpa using h)
    exact c.ne_zero hc
  e := B.e
  e_g_g_ne_zero := by
    have : Fact B.p.Prime := ⟨B.prime_p⟩
    have hc : (c : ZMod B.p) ≠ 0 := c.ne_zero
    have hg : (c : ZMod B.p) • B.g ≠ 0 := fun h => hc (B.smul_g_injective (by simpa using h))
    exact B.e_ne_zero_of_ne_zero hg hg

/-- Canonical bridge from a symmetric `Cslib.Crypto.PairingGroupFamily` (`P.G₁ = P.G₀.self`)
at public group description `d : P.G₀.Desc` to a fixed `SymmetricBilinearGroup`. -/
noncomputable def ofPairingGroupFamily (P : PairingGroupFamily) (hsym : P.G₁ = P.G₀.self)
    (d : P.G₀.Desc) : SymmetricBilinearGroup := by
  obtain ⟨G₀, G₁, GT, pair, hgen, _, _, _⟩ := P
  dsimp only at hsym
  subst hsym
  have hfinG : Finite (G₀.Carrier d) :=
    Nat.finite_of_card_ne_zero (by rw [G₀.card_carrier d]; exact (G₀.prime_order d).ne_zero)
  have hfinGT : Finite (GT.Carrier d) :=
    Nat.finite_of_card_ne_zero (by rw [GT.card_carrier d]; exact (G₀.prime_order d).ne_zero)
  let _ : Fintype (G₀.Carrier d) := Fintype.ofFinite (G₀.Carrier d)
  let _ : Fintype (GT.Carrier d) := Fintype.ofFinite (GT.Carrier d)
  exact
    { p := G₀.order d
      prime_p := G₀.prime_order d
      G := G₀.Carrier d
      GT := GT.Carrier d
      addCommGroupG := G₀.addCommGroup d
      addCommGroupGT := GT.addCommGroup d
      moduleG := G₀.module d
      moduleGT := GT.module d
      fintypeG := inferInstance
      fintypeGT := inferInstance
      decEqG := inferInstance
      decEqGT := inferInstance
      card_G := by rw [← Nat.card_eq_fintype_card, G₀.card_carrier d]
      card_GT := by rw [← Nat.card_eq_fintype_card, GT.card_carrier d]
      g := G₀.generator d
      g_ne_zero := G₀.generator_ne_zero d
      e := pair d
      e_g_g_ne_zero := by rw [hgen d]; exact GT.generator_ne_zero d }

end SymmetricBilinearGroup

/-- Concrete prime-order symmetric bilinear group on `ZMod p` with generator `1` and multiplication
pairing `e(x, y) = x * y`, witnessing non-vacuity of `SymmetricBilinearGroup` for every prime `p`.
-/
abbrev zmodBilinearGroup (p : ℕ) (hp : p.Prime) : SymmetricBilinearGroup where
  p := p
  prime_p := hp
  G := ZMod p
  GT := ZMod p
  addCommGroupG := inferInstance
  addCommGroupGT := inferInstance
  moduleG := inferInstance
  moduleGT := inferInstance
  fintypeG := @ZMod.fintype p ⟨hp.ne_zero⟩
  fintypeGT := @ZMod.fintype p ⟨hp.ne_zero⟩
  decEqG := inferInstance
  decEqGT := inferInstance
  card_G := by have : NeZero p := ⟨hp.ne_zero⟩; exact ZMod.card p
  card_GT := by have : NeZero p := ⟨hp.ne_zero⟩; exact ZMod.card p
  g := 1
  g_ne_zero := by have : Fact p.Prime := ⟨hp⟩; exact one_ne_zero
  e := LinearMap.mul (ZMod p) (ZMod p)
  e_g_g_ne_zero := by have : Fact p.Prime := ⟨hp⟩; simp

/-! ### 3-weak Decisional Bilinear Diffie-Hellman Inversion (Definition 2.2) -/

/-- A distinguisher for the 3-wDBDHI problem over a symmetric bilinear group `B`:
takes `(g₀, g₁, g₂, g₃, B_elem, Q) ∈ G^5 × GT` and outputs a Boolean decision bit. -/
abbrev WDBDHI3Distinguisher (B : SymmetricBilinearGroup) : Type :=
  B.G → B.G → B.G → B.G → B.G → B.GT → ProbComp Bool

/-- Original 3-wDBDHI real experiment (Definition 2.2, `main.tex:178`):
draw random generator `g' = c • g`, random `a ∈ (ZMod p)ˣ`, `b ∈ ZMod p`, and give
`(g', a • g', a^2 • g', a^3 • g', b • g', (b / a) • e(g', g'))` to `D`. -/
noncomputable def wdbdhi3OrigRealExperiment (B : SymmetricBilinearGroup)
    (D : WDBDHI3Distinguisher B) : Experiment := do
  let c ← $ᵗ (ZMod B.p)ˣ
  let a ← $ᵗ (ZMod B.p)ˣ
  let b ← $ᵗ ZMod B.p
  let g' : B.G := (c : ZMod B.p) • B.g
  let av : ZMod B.p := a
  let ainv : ZMod B.p := (a⁻¹ : (ZMod B.p)ˣ)
  D g' (av • g') ((av ^ 2) • g') ((av ^ 3) • g') (b • g') ((b * ainv) • B.e g' g')

/-- Original 3-wDBDHI random experiment (Definition 2.2, `main.tex:178`):
same tuple with `Q ∈ GT` sampled uniformly at random. -/
noncomputable def wdbdhi3OrigRandomExperiment (B : SymmetricBilinearGroup)
    (D : WDBDHI3Distinguisher B) : Experiment := do
  let c ← $ᵗ (ZMod B.p)ˣ
  let a ← $ᵗ (ZMod B.p)ˣ
  let b ← $ᵗ ZMod B.p
  let Q ← $ᵗ B.GT
  let g' : B.G := (c : ZMod B.p) • B.g
  let av : ZMod B.p := a
  D g' (av • g') ((av ^ 2) • g') ((av ^ 3) • g') (b • g') Q

/-- Distinguishing advantage in the original 3-wDBDHI formulation. -/
noncomputable def wdbdhi3OrigAdvantage (B : SymmetricBilinearGroup)
    (D : WDBDHI3Distinguisher B) : ℝ≥0 :=
  Experiment.advantage (wdbdhi3OrigRealExperiment B D) (wdbdhi3OrigRandomExperiment B D)

/-- Inverted 3-wDBDHI real experiment (Definition 2.2, `main.tex:178-184`):
draw random generator `g' = c • g`, random `a ∈ (ZMod p)ˣ`, `b ∈ ZMod p`, and give
`(g', a⁻¹ • g', a • g', a^2 • g', b • g', (b / a^2) • e(g', g'))` to `D`. -/
noncomputable def wdbdhi3RealExperiment (B : SymmetricBilinearGroup)
    (D : WDBDHI3Distinguisher B) : Experiment := do
  let c ← $ᵗ (ZMod B.p)ˣ
  let a ← $ᵗ (ZMod B.p)ˣ
  let b ← $ᵗ ZMod B.p
  let g' : B.G := (c : ZMod B.p) • B.g
  let av : ZMod B.p := a
  let ainv : ZMod B.p := (a⁻¹ : (ZMod B.p)ˣ)
  D g' (ainv • g') (av • g') ((av ^ 2) • g') (b • g') ((b * (ainv * ainv)) • B.e g' g')

/-- Inverted 3-wDBDHI random experiment (Definition 2.2, `main.tex:178-184`). -/
noncomputable def wdbdhi3RandomExperiment (B : SymmetricBilinearGroup)
    (D : WDBDHI3Distinguisher B) : Experiment := do
  let c ← $ᵗ (ZMod B.p)ˣ
  let a ← $ᵗ (ZMod B.p)ˣ
  let b ← $ᵗ ZMod B.p
  let Q ← $ᵗ B.GT
  let g' : B.G := (c : ZMod B.p) • B.g
  let av : ZMod B.p := a
  let ainv : ZMod B.p := (a⁻¹ : (ZMod B.p)ˣ)
  D g' (ainv • g') (av • g') ((av ^ 2) • g') (b • g') Q

/-- Distinguishing advantage in the inverted 3-wDBDHI formulation. -/
noncomputable def wdbdhi3Advantage (B : SymmetricBilinearGroup)
    (D : WDBDHI3Distinguisher B) : ℝ≥0 :=
  Experiment.advantage (wdbdhi3RealExperiment B D) (wdbdhi3RandomExperiment B D)

/-- Fixed-generator inverted 3-wDBDHI real experiment (with generator fixed to `B.g`):
`(g, g^{1/a}, g^a, g^{a^2}, g^b, e(g, g)^{b/a^2})`. -/
@[expose] noncomputable def wdbdhi3FixedRealExperiment (B : SymmetricBilinearGroup)
    (D : WDBDHI3Distinguisher B) : Experiment := do
  let a ← $ᵗ (ZMod B.p)ˣ
  let b ← $ᵗ ZMod B.p
  let av : ZMod B.p := a
  let ainv : ZMod B.p := (a⁻¹ : (ZMod B.p)ˣ)
  D B.g (ainv • B.g) (av • B.g) ((av ^ 2) • B.g) (b • B.g) ((b * (ainv * ainv)) • B.Z)

/-- Fixed-generator inverted 3-wDBDHI random experiment (with generator fixed to `B.g`):
`(g, g^{1/a}, g^a, g^{a^2}, g^b, Q)` for uniform `Q : B.GT`. -/
@[expose] noncomputable def wdbdhi3FixedRandomExperiment (B : SymmetricBilinearGroup)
    (D : WDBDHI3Distinguisher B) : Experiment := do
  let a ← $ᵗ (ZMod B.p)ˣ
  let b ← $ᵗ ZMod B.p
  let Q ← $ᵗ B.GT
  let av : ZMod B.p := a
  let ainv : ZMod B.p := (a⁻¹ : (ZMod B.p)ˣ)
  D B.g (ainv • B.g) (av • B.g) ((av ^ 2) • B.g) (b • B.g) Q

/-- Distinguishing advantage in the fixed-generator inverted 3-wDBDHI experiment. -/
@[expose] noncomputable def wdbdhi3FixedAdvantage (B : SymmetricBilinearGroup)
    (D : WDBDHI3Distinguisher B) : ℝ≥0 :=
  Experiment.advantage (wdbdhi3FixedRealExperiment B D) (wdbdhi3FixedRandomExperiment B D)

/-- Evaluation of `wdbdhi3FixedRealExperiment` as an explicit `PMF.bind` over `(a, b)`. -/
theorem wdbdhi3FixedRealExperiment_eval (B : SymmetricBilinearGroup)
    (D : WDBDHI3Distinguisher B) :
    ProbComp.eval (wdbdhi3FixedRealExperiment B D) =
      (PMF.uniformOfFintype (ZMod B.p)ˣ).bind fun a =>
        (PMF.uniformOfFintype (ZMod B.p)).bind fun b =>
          ProbComp.eval (D B.g (((a⁻¹ : (ZMod B.p)ˣ) : ZMod B.p) • B.g) ((a : ZMod B.p) • B.g)
            (((a : ZMod B.p) ^ 2) • B.g) (b • B.g)
            ((b * (((a⁻¹ : (ZMod B.p)ˣ) : ZMod B.p) * ((a⁻¹ : (ZMod B.p)ˣ) : ZMod B.p))) •
              B.Z)) := by
  simp only [wdbdhi3FixedRealExperiment, ProbComp.eval_bind, ProbComp.eval_uniform]

/-- Evaluation of `wdbdhi3FixedRandomExperiment` as an explicit `PMF.bind` over `(a, b, Q)`. -/
theorem wdbdhi3FixedRandomExperiment_eval (B : SymmetricBilinearGroup)
    (D : WDBDHI3Distinguisher B) :
    ProbComp.eval (wdbdhi3FixedRandomExperiment B D) =
      (PMF.uniformOfFintype (ZMod B.p)ˣ).bind fun a =>
        (PMF.uniformOfFintype (ZMod B.p)).bind fun b =>
          (PMF.uniformOfFintype B.GT).bind fun Q =>
            ProbComp.eval (D B.g (((a⁻¹ : (ZMod B.p)ˣ) : ZMod B.p) • B.g) ((a : ZMod B.p) • B.g)
              (((a : ZMod B.p) ^ 2) • B.g) (b • B.g) Q) := by
  simp only [wdbdhi3FixedRandomExperiment, ProbComp.eval_bind, ProbComp.eval_uniform]

/-- Real-valued characterization of `wdbdhi3FixedAdvantage` as the absolute difference between
real and random acceptance probabilities. -/
theorem wdbdhi3FixedAdvantage_coe (B : SymmetricBilinearGroup) (D : WDBDHI3Distinguisher B) :
    (wdbdhi3FixedAdvantage B D : ℝ) =
      |(Experiment.succProbability (wdbdhi3FixedRealExperiment B D) : ℝ) -
        (Experiment.succProbability (wdbdhi3FixedRandomExperiment B D) : ℝ)| :=
  Experiment.coe_advantage _ _

/-- The concrete `(Admissible, ε)`-3-wDBDHI assumption in a symmetric bilinear group `B`
(Definition 2.2, `main.tex:186`): no admissible distinguisher achieves advantage `≥ ε`. -/
@[expose] def IsWDBDHI3Hard (B : SymmetricBilinearGroup)
    (Admissible : WDBDHI3Distinguisher B → Prop) (ε : ℝ≥0) : Prop :=
  ∀ D : WDBDHI3Distinguisher B, Admissible D → wdbdhi3FixedAdvantage B D < ε

/-- Swap the first two group elements of a 3-wDBDHI input, converting between the original and
inverted 3-wDBDHI formulations (Definition 2.2, `main.tex:178`). -/
def wdbdhi3SwapDistinguisher (B : SymmetricBilinearGroup)
    (D : WDBDHI3Distinguisher B) : WDBDHI3Distinguisher B :=
  fun x₀ x₁ x₂ x₃ x₄ q => D x₁ x₀ x₂ x₃ x₄ q

private theorem eval_wdbdhi3OrigReal_swap (B : SymmetricBilinearGroup)
    (D : WDBDHI3Distinguisher B) :
    ProbComp.eval (wdbdhi3OrigRealExperiment B (wdbdhi3SwapDistinguisher B D)) =
      ProbComp.eval (wdbdhi3RealExperiment B D) := by
  simp only [wdbdhi3OrigRealExperiment, wdbdhi3RealExperiment, wdbdhi3SwapDistinguisher,
    ProbComp.eval_bind, ProbComp.eval_uniform]
  rw [PMF.bind_comm]
  symm
  rw [PMF.bind_comm]
  congr 1
  funext a
  have hmul_c : Function.Bijective (fun c : (ZMod B.p)ˣ => c * a) :=
    (Equiv.mulRight a).bijective
  refine (Cslib.Probability.PMF.uniformOfFintype_bind_bijective hmul_c fun c => ?_).symm
  have hmul_b : Function.Bijective (fun b : ZMod B.p => b * (a : ZMod B.p)) :=
    (Units.mulRight a).bijective
  refine (Cslib.Probability.PMF.uniformOfFintype_bind_bijective hmul_b fun b => ?_).symm
  have hinv : ((a⁻¹ : (ZMod B.p)ˣ) : ZMod B.p) * (a : ZMod B.p) = 1 := by
    exact_mod_cast a.inv_mul
  have hinv' : (a : ZMod B.p) * ((a⁻¹ : (ZMod B.p)ˣ) : ZMod B.p) = 1 := by
    exact_mod_cast a.mul_inv
  have h1 : (((c * a : (ZMod B.p)ˣ) : ZMod B.p) • B.g) =
      (a : ZMod B.p) • ((c : ZMod B.p) • B.g) := by
    simp only [Units.val_mul, smul_smul, mul_comm]
  have h2 : ((a⁻¹ : (ZMod B.p)ˣ) : ZMod B.p) • (((c * a : (ZMod B.p)ˣ) : ZMod B.p) • B.g) =
      (c : ZMod B.p) • B.g := by
    simp only [Units.val_mul, smul_smul]
    have hc : ((a⁻¹ : (ZMod B.p)ˣ) : ZMod B.p) * ((c : ZMod B.p) * (a : ZMod B.p)) =
        (c : ZMod B.p) := by
      calc
        ((a⁻¹ : (ZMod B.p)ˣ) : ZMod B.p) * ((c : ZMod B.p) * (a : ZMod B.p))
            = (c : ZMod B.p) * (((a⁻¹ : (ZMod B.p)ˣ) : ZMod B.p) * (a : ZMod B.p)) := by ring
        _ = (c : ZMod B.p) := by rw [hinv, mul_one]
    rw [hc]
  have h3 : (a : ZMod B.p) • (((c * a : (ZMod B.p)ˣ) : ZMod B.p) • B.g) =
      ((a : ZMod B.p) ^ 2) • ((c : ZMod B.p) • B.g) := by
    simp only [Units.val_mul, smul_smul, sq]
    ring_nf
  have h4 : ((a : ZMod B.p) ^ 2) • (((c * a : (ZMod B.p)ˣ) : ZMod B.p) • B.g) =
      ((a : ZMod B.p) ^ 3) • ((c : ZMod B.p) • B.g) := by
    simp only [Units.val_mul, smul_smul, pow_succ]
    ring_nf
  have h5 : b • (((c * a : (ZMod B.p)ˣ) : ZMod B.p) • B.g) =
      (b * (a : ZMod B.p)) • ((c : ZMod B.p) • B.g) := by
    simp only [Units.val_mul, smul_smul]
    ring_nf
  have h6 : (b * (((a⁻¹ : (ZMod B.p)ˣ) : ZMod B.p) * ((a⁻¹ : (ZMod B.p)ˣ) : ZMod B.p))) •
        B.e (((c * a : (ZMod B.p)ˣ) : ZMod B.p) • B.g)
          (((c * a : (ZMod B.p)ˣ) : ZMod B.p) • B.g) =
      (b * (a : ZMod B.p) * ((a⁻¹ : (ZMod B.p)ˣ) : ZMod B.p)) •
        B.e ((c : ZMod B.p) • B.g) ((c : ZMod B.p) • B.g) := by
    simp only [Units.val_mul, B.e_smul_g_smul_g, smul_smul]
    have hcoeff :
        b * (((a⁻¹ : (ZMod B.p)ˣ) : ZMod B.p) * ((a⁻¹ : (ZMod B.p)ˣ) : ZMod B.p)) *
            ((c : ZMod B.p) * (a : ZMod B.p) * ((c : ZMod B.p) * (a : ZMod B.p))) =
          b * (a : ZMod B.p) * ((a⁻¹ : (ZMod B.p)ˣ) : ZMod B.p) *
            ((c : ZMod B.p) * (c : ZMod B.p)) := by
      calc
        b * (((a⁻¹ : (ZMod B.p)ˣ) : ZMod B.p) * ((a⁻¹ : (ZMod B.p)ˣ) : ZMod B.p)) *
            ((c : ZMod B.p) * (a : ZMod B.p) * ((c : ZMod B.p) * (a : ZMod B.p)))
            = b * (((a⁻¹ : (ZMod B.p)ˣ) : ZMod B.p) * (a : ZMod B.p)) *
                (((a⁻¹ : (ZMod B.p)ˣ) : ZMod B.p) * (a : ZMod B.p)) *
                ((c : ZMod B.p) * (c : ZMod B.p)) := by ring
        _ = b * ((c : ZMod B.p) * (c : ZMod B.p)) := by rw [hinv, mul_one, mul_one]
        _ = b * ((a : ZMod B.p) * ((a⁻¹ : (ZMod B.p)ˣ) : ZMod B.p)) *
              ((c : ZMod B.p) * (c : ZMod B.p)) := by rw [hinv', mul_one]
        _ = b * (a : ZMod B.p) * ((a⁻¹ : (ZMod B.p)ˣ) : ZMod B.p) *
              ((c : ZMod B.p) * (c : ZMod B.p)) := by ring
    rw [hcoeff]
  rw [h6, h5, h4, h3, h2, h1]

private theorem eval_wdbdhi3OrigRandom_swap (B : SymmetricBilinearGroup)
    (D : WDBDHI3Distinguisher B) :
    ProbComp.eval (wdbdhi3OrigRandomExperiment B (wdbdhi3SwapDistinguisher B D)) =
      ProbComp.eval (wdbdhi3RandomExperiment B D) := by
  simp only [wdbdhi3OrigRandomExperiment, wdbdhi3RandomExperiment, wdbdhi3SwapDistinguisher,
    ProbComp.eval_bind, ProbComp.eval_uniform]
  rw [PMF.bind_comm]
  symm
  rw [PMF.bind_comm]
  congr 1
  funext a
  have hmul_c : Function.Bijective (fun c : (ZMod B.p)ˣ => c * a) :=
    (Equiv.mulRight a).bijective
  refine (Cslib.Probability.PMF.uniformOfFintype_bind_bijective hmul_c fun c => ?_).symm
  have hmul_b : Function.Bijective (fun b : ZMod B.p => b * (a : ZMod B.p)) :=
    (Units.mulRight a).bijective
  refine (Cslib.Probability.PMF.uniformOfFintype_bind_bijective hmul_b fun b => ?_).symm
  congr 1
  funext Q
  have hinv : ((a⁻¹ : (ZMod B.p)ˣ) : ZMod B.p) * (a : ZMod B.p) = 1 := by
    exact_mod_cast a.inv_mul
  have h1 : (((c * a : (ZMod B.p)ˣ) : ZMod B.p) • B.g) =
      (a : ZMod B.p) • ((c : ZMod B.p) • B.g) := by
    simp only [Units.val_mul, smul_smul, mul_comm]
  have h2 : ((a⁻¹ : (ZMod B.p)ˣ) : ZMod B.p) • (((c * a : (ZMod B.p)ˣ) : ZMod B.p) • B.g) =
      (c : ZMod B.p) • B.g := by
    simp only [Units.val_mul, smul_smul]
    have hc : ((a⁻¹ : (ZMod B.p)ˣ) : ZMod B.p) * ((c : ZMod B.p) * (a : ZMod B.p)) =
        (c : ZMod B.p) := by
      calc
        ((a⁻¹ : (ZMod B.p)ˣ) : ZMod B.p) * ((c : ZMod B.p) * (a : ZMod B.p))
            = (c : ZMod B.p) * (((a⁻¹ : (ZMod B.p)ˣ) : ZMod B.p) * (a : ZMod B.p)) := by ring
        _ = (c : ZMod B.p) := by rw [hinv, mul_one]
    rw [hc]
  have h3 : (a : ZMod B.p) • (((c * a : (ZMod B.p)ˣ) : ZMod B.p) • B.g) =
      ((a : ZMod B.p) ^ 2) • ((c : ZMod B.p) • B.g) := by
    simp only [Units.val_mul, smul_smul, sq]
    ring_nf
  have h4 : ((a : ZMod B.p) ^ 2) • (((c * a : (ZMod B.p)ˣ) : ZMod B.p) • B.g) =
      ((a : ZMod B.p) ^ 3) • ((c : ZMod B.p) • B.g) := by
    simp only [Units.val_mul, smul_smul, pow_succ]
    ring_nf
  have h5 : b • (((c * a : (ZMod B.p)ˣ) : ZMod B.p) • B.g) =
      (b * (a : ZMod B.p)) • ((c : ZMod B.p) • B.g) := by
    simp only [Units.val_mul, smul_smul]
    ring_nf
  rw [h5, h4, h3, h2, h1]

/-- **Exact equivalence of the two 3-wDBDHI formulations** (Definition 2.2, `main.tex:178`, citing
Libert and Vergnaud 2008): swapping the first two group elements yields an exact distribution
identity between distinguishing `(g, g^a, g^{a^2}, g^{a^3}, g^b, e(g, g)^{b/a})` and
`(g, g^{1/a}, g^a, g^{a^2}, g^b, e(g, g)^{b/a^2})`. -/
theorem wdbdhi3OrigAdvantage_eq_wdbdhi3Advantage (B : SymmetricBilinearGroup)
    (D : WDBDHI3Distinguisher B) :
    wdbdhi3OrigAdvantage B (wdbdhi3SwapDistinguisher B D) = wdbdhi3Advantage B D := by
  simp only [wdbdhi3OrigAdvantage, wdbdhi3Advantage, Experiment.advantage,
    eval_wdbdhi3OrigReal_swap, eval_wdbdhi3OrigRandom_swap]

/-- If a fixed-generator 3-wDBDHI distinguisher ignores its target-group input `Q`, its advantage
is identically `0`. -/
theorem wdbdhi3FixedAdvantage_eq_zero_of_indep (B : SymmetricBilinearGroup)
    (D : WDBDHI3Distinguisher B)
    (hindep : ∀ g₀ g₁ g₂ g₃ b₀ q₁ q₂,
      ProbComp.eval (D g₀ g₁ g₂ g₃ b₀ q₁) = ProbComp.eval (D g₀ g₁ g₂ g₃ b₀ q₂)) :
    wdbdhi3FixedAdvantage B D = 0 := by
  simp only [wdbdhi3FixedAdvantage, Experiment.advantage]
  have heq :
      ProbComp.eval (wdbdhi3FixedRealExperiment B D) =
        ProbComp.eval (wdbdhi3FixedRandomExperiment B D) := by
    simp only [wdbdhi3FixedRealExperiment, wdbdhi3FixedRandomExperiment,
      ProbComp.eval_bind, ProbComp.eval_uniform]
    congr 1; funext a
    congr 1; funext b
    symm
    calc
      (PMF.uniformOfFintype B.GT).bind
          (fun Q => ProbComp.eval (D B.g _ _ _ _ Q))
          = (PMF.uniformOfFintype B.GT).bind
              (fun _ => ProbComp.eval (D B.g _ _ _ _
                ((b * (((a⁻¹ : (ZMod B.p)ˣ) : ZMod B.p) *
                  ((a⁻¹ : (ZMod B.p)ˣ) : ZMod B.p))) • B.Z))) := by
        congr 1; funext Q
        exact hindep _ _ _ _ _ Q _
      _ = ProbComp.eval (D B.g _ _ _ _
            ((b * (((a⁻¹ : (ZMod B.p)ˣ) : ZMod B.p) *
              ((a⁻¹ : (ZMod B.p)ˣ) : ZMod B.p))) • B.Z)) := PMF.bind_const _ _
  rw [heq, Game.advantage_self]

end Papers.arxiv_2410_08120
