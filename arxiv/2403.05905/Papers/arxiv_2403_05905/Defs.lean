module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heiko Dietrich, Willem A. de Graaf, "A
   computational approach to almost-inner derivations", arXiv:2403.05905 (v1),
   https://arxiv.org/abs/2403.05905v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.OuterDerivation.Characteristic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Order.ModularLattice

/-!
# Almost-Inner Derivations, Tate–Shafarevich Algebra, and Structure Constants

This module formalizes the foundational definitions and structural properties of almost-inner
derivations, central almost-inner derivations, the Tate–Shafarevich algebra of a Lie algebra,
structure-constant equations for derivations, and the pointwise-inner subspaces $D_{z_0}$ inside a
complement $U$ of the inner derivations.

## Main declarations

* `Papers.arxiv_2403_05905.IsAlmostInner`, `Papers.arxiv_2403_05905.almostInnerDerivations`:
  almost-inner derivations $\mathrm{AID}(\mathfrak{g})$ as a Lie subalgebra of
  `LieDerivation R L L`.
* `Papers.arxiv_2403_05905.IsCentralAlmostInner`,
  `Papers.arxiv_2403_05905.centralAlmostInnerDerivations`: central almost-inner derivations
  $\mathrm{CAID}(\mathfrak{g})$ as a Lie subalgebra of `LieDerivation R L L` and Lie ideal of
  $\mathrm{AID}(\mathfrak{g})$.
* `Papers.arxiv_2403_05905.innerIdeal_le_centralAlmostInnerDerivations`,
  `Papers.arxiv_2403_05905.centralAlmostInnerDerivations_le_almostInnerDerivations`: the
  inclusion chain $\mathrm{Inn}(\mathfrak{g}) \le \mathrm{CAID}(\mathfrak{g}) \le
  \mathrm{AID}(\mathfrak{g}) \le \mathrm{Der}(\mathfrak{g})$.
* `Papers.arxiv_2403_05905.TateShafarevichAlgebra`,
  `Papers.arxiv_2403_05905.tateShafarevichToOuter`,
  `Papers.arxiv_2403_05905.tateShafarevichToOuter_injective`,
  `Papers.arxiv_2403_05905.not_isLieAbelian_tateShafarevichAlgebra_of_exists`: the
  Tate–Shafarevich Lie algebra $\Sha(\mathfrak{g}) = \mathrm{AID}(\mathfrak{g}) /
  \mathrm{Inn}(\mathfrak{g})$ and its canonical embedding into $\mathrm{Out}(\mathfrak{g})$.
* `Papers.arxiv_2403_05905.structureConstants`, `Papers.arxiv_2403_05905.endMatrix`,
  `Papers.arxiv_2403_05905.isDerivation_iff_structureConstants`: linear system for derivations in
  terms of structure constants.
* `Papers.arxiv_2403_05905.pointwiseInnerSubspace`, `Papers.arxiv_2403_05905.psiMap`,
  `Papers.arxiv_2403_05905.pointwiseInnerSubspace_eq_map_ker_psi`,
  `Papers.arxiv_2403_05905.inf_almostInner_eq_iInf_pointwiseInner`: the subspaces $D_{z_0}$ in a
  complement $U$ of $\mathrm{Inn}(\mathfrak{g})$ and their intersection characterization.

## Source correspondence

In `main.tex` (`arXiv:2403.05905v1`):
* Section 1 (`\label{sec_intro}`, lines 236–247): `IsAlmostInner`, `almostInnerDerivations`,
  `IsCentralAlmostInner`, `centralAlmostInnerDerivations`,
  `innerIdeal_le_centralAlmostInnerDerivations`,
  `centralAlmostInnerDerivations_le_almostInnerDerivations`, `centralAlmostInnerIdeal`,
  `innerIdealInAlmostInner`, `TateShafarevichAlgebra`, `tateShafarevichToOuter`.
* Section 2 (`\label{sec_comp}`, lines 254–266): `structureConstants`, `endMatrix`,
  `isDerivation_iff_structureConstants`, `isDerivation_iff_structureConstants_lt`,
  `pointwiseInnerSubspace`, `psiMap`,
  `pointwiseInnerSubspace_eq_map_ker_psi`, `inf_almostInner_eq_iInf_pointwiseInner`,
  `almostInner_eq_inner_sup_inf`.

## Formalization Notes

None in the definitions and propositions formalized in this module.
-/

public section

namespace Papers.arxiv_2403_05905

/-! ### 1. Almost-inner and central almost-inner derivations -/

section AlmostInner

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- A Lie derivation `δ : LieDerivation R L L` is *almost-inner* if for every element `a : L`
there exists `x : L` such that `δ a = ⁅x, a⁆`. -/
def IsAlmostInner (δ : LieDerivation R L L) : Prop :=
  ∀ a : L, ∃ x : L, δ a = ⁅x, a⁆

/-- Unfolding characterization of `IsAlmostInner`. -/
@[simp, grind =]
theorem isAlmostInner_iff {δ : LieDerivation R L L} :
    IsAlmostInner δ ↔ ∀ a : L, ∃ x : L, δ a = ⁅x, a⁆ :=
  Iff.rfl

/-- The zero derivation is almost-inner. -/
theorem isAlmostInner_zero : IsAlmostInner (0 : LieDerivation R L L) :=
  fun _ ↦ ⟨0, by simp⟩

/-- The sum of two almost-inner derivations is almost-inner. -/
theorem IsAlmostInner.add {δ₁ δ₂ : LieDerivation R L L}
    (h₁ : IsAlmostInner δ₁) (h₂ : IsAlmostInner δ₂) :
    IsAlmostInner (δ₁ + δ₂) := by
  intro a
  obtain ⟨x₁, hx₁⟩ := h₁ a
  obtain ⟨x₂, hx₂⟩ := h₂ a
  exact ⟨x₁ + x₂, by simp [hx₁, hx₂, add_lie]⟩

/-- The negation of an almost-inner derivation is almost-inner. -/
theorem IsAlmostInner.neg {δ : LieDerivation R L L} (h : IsAlmostInner δ) :
    IsAlmostInner (-δ) := by
  intro a
  obtain ⟨x, hx⟩ := h a
  exact ⟨-x, by simp [hx, neg_lie]⟩

/-- The difference of two almost-inner derivations is almost-inner. -/
theorem IsAlmostInner.sub {δ₁ δ₂ : LieDerivation R L L}
    (h₁ : IsAlmostInner δ₁) (h₂ : IsAlmostInner δ₂) :
    IsAlmostInner (δ₁ - δ₂) := by
  rw [sub_eq_add_neg]
  exact h₁.add h₂.neg

/-- A scalar multiple of an almost-inner derivation is almost-inner. -/
theorem IsAlmostInner.smul (c : R) {δ : LieDerivation R L L} (h : IsAlmostInner δ) :
    IsAlmostInner (c • δ) := by
  intro a
  obtain ⟨x, hx⟩ := h a
  exact ⟨c • x, by simp [hx, smul_lie]⟩

/-- The Lie bracket of two almost-inner derivations is almost-inner. -/
theorem IsAlmostInner.lie {δ₁ δ₂ : LieDerivation R L L}
    (h₁ : IsAlmostInner δ₁) (h₂ : IsAlmostInner δ₂) :
    IsAlmostInner ⁅δ₁, δ₂⁆ := by
  intro a
  obtain ⟨x₁, hx₁⟩ := h₁ a
  obtain ⟨x₂, hx₂⟩ := h₂ a
  refine ⟨δ₁ x₂ - δ₂ x₁ + ⁅x₂, x₁⁆, ?_⟩
  have h1 : δ₁ ⁅x₂, a⁆ = ⁅x₂, δ₁ a⁆ + ⁅δ₁ x₂, a⁆ := δ₁.apply_lie_eq_add x₂ a
  have h2 : δ₂ ⁅x₁, a⁆ = ⁅x₁, δ₂ a⁆ + ⁅δ₂ x₁, a⁆ := δ₂.apply_lie_eq_add x₁ a
  have hjac : ⁅x₂, ⁅x₁, a⁆⁆ - ⁅x₁, ⁅x₂, a⁆⁆ = ⁅⁅x₂, x₁⁆, a⁆ := by
    rw [leibniz_lie x₂ x₁ a, ← lie_skew x₁ ⁅x₂, a⁆]
    abel
  calc
    ⁅δ₁, δ₂⁆ a = δ₁ (δ₂ a) - δ₂ (δ₁ a) := rfl
    _ = δ₁ ⁅x₂, a⁆ - δ₂ ⁅x₁, a⁆ := by rw [hx₂, hx₁]
    _ = (⁅x₂, ⁅x₁, a⁆⁆ + ⁅δ₁ x₂, a⁆) - (⁅x₁, ⁅x₂, a⁆⁆ + ⁅δ₂ x₁, a⁆) := by
      rw [h1, h2, hx₁, hx₂]
    _ = (⁅δ₁ x₂, a⁆ - ⁅δ₂ x₁, a⁆) + (⁅x₂, ⁅x₁, a⁆⁆ - ⁅x₁, ⁅x₂, a⁆⁆) := by abel
    _ = ⁅δ₁ x₂ - δ₂ x₁ + ⁅x₂, x₁⁆, a⁆ := by
      rw [hjac, add_lie, sub_lie]

variable (R L)

/-- The Lie subalgebra `AID(L)` of almost-inner derivations of an `R`-Lie algebra `L`. -/
def almostInnerDerivations : LieSubalgebra R (LieDerivation R L L) where
  carrier := {δ | IsAlmostInner δ}
  zero_mem' := isAlmostInner_zero
  add_mem' h₁ h₂ := h₁.add h₂
  smul_mem' c {_} h := IsAlmostInner.smul c h
  lie_mem' h₁ h₂ := h₁.lie h₂

/-- Unfolded definition of `almostInnerDerivations`. -/
theorem almostInnerDerivations_def :
    (almostInnerDerivations R L : Set (LieDerivation R L L)) = {δ | IsAlmostInner δ} :=
  (rfl)

variable {R L}

/-- Membership characterization for `almostInnerDerivations`. -/
@[simp, grind =]
theorem mem_almostInnerDerivations_iff {δ : LieDerivation R L L} :
    δ ∈ almostInnerDerivations R L ↔ IsAlmostInner δ :=
  Iff.rfl

/-- Every inner derivation `LieDerivation.ad R L x` is almost-inner. -/
theorem ad_mem_almostInnerDerivations (x : L) :
    LieDerivation.ad R L x ∈ almostInnerDerivations R L :=
  fun y ↦ ⟨x, LieDerivation.ad_apply_apply R L x y⟩

/-- A derivation `δ : LieDerivation R L L` is *central almost-inner* if it is almost-inner and
there exists `x : L` such that `δ - ad(x)` maps `L` into the center of `L`. -/
def IsCentralAlmostInner (δ : LieDerivation R L L) : Prop :=
  IsAlmostInner δ ∧ ∃ x : L, ∀ a : L, δ a - ⁅x, a⁆ ∈ LieAlgebra.center R L

/-- Unfolding characterization of `IsCentralAlmostInner`. -/
@[simp, grind =]
theorem isCentralAlmostInner_iff {δ : LieDerivation R L L} :
    IsCentralAlmostInner δ ↔
      IsAlmostInner δ ∧ ∃ x : L, ∀ a : L, δ a - ⁅x, a⁆ ∈ LieAlgebra.center R L :=
  Iff.rfl

/-- Every central almost-inner derivation is almost-inner. -/
theorem IsCentralAlmostInner.isAlmostInner {δ : LieDerivation R L L}
    (h : IsCentralAlmostInner δ) : IsAlmostInner δ :=
  h.1

/-- The zero derivation is central almost-inner. -/
theorem isCentralAlmostInner_zero : IsCentralAlmostInner (0 : LieDerivation R L L) :=
  ⟨isAlmostInner_zero, ⟨0, fun _ ↦ by simp⟩⟩

/-- The sum of two central almost-inner derivations is central almost-inner. -/
theorem IsCentralAlmostInner.add {δ₁ δ₂ : LieDerivation R L L}
    (h₁ : IsCentralAlmostInner δ₁) (h₂ : IsCentralAlmostInner δ₂) :
    IsCentralAlmostInner (δ₁ + δ₂) := by
  refine ⟨h₁.1.add h₂.1, ?_⟩
  obtain ⟨x₁, hx₁⟩ := h₁.2
  obtain ⟨x₂, hx₂⟩ := h₂.2
  refine ⟨x₁ + x₂, fun a ↦ ?_⟩
  have heq : (δ₁ + δ₂) a - ⁅x₁ + x₂, a⁆ = (δ₁ a - ⁅x₁, a⁆) + (δ₂ a - ⁅x₂, a⁆) := by
    simp only [LieDerivation.add_apply, add_lie]
    abel
  rw [heq]
  exact Submodule.add_mem _ (hx₁ a) (hx₂ a)

/-- A scalar multiple of a central almost-inner derivation is central almost-inner. -/
theorem IsCentralAlmostInner.smul (c : R) {δ : LieDerivation R L L}
    (h : IsCentralAlmostInner δ) :
    IsCentralAlmostInner (c • δ) := by
  refine ⟨h.1.smul c, ?_⟩
  obtain ⟨x, hx⟩ := h.2
  refine ⟨c • x, fun a ↦ ?_⟩
  have heq : (c • δ) a - ⁅c • x, a⁆ = c • (δ a - ⁅x, a⁆) := by
    simp only [LieDerivation.smul_apply, smul_lie, smul_sub]
  rw [heq]
  exact Submodule.smul_mem _ c (hx a)

/-- The bracket of any derivation with a central almost-inner derivation maps into the center
modulo `ad (D x)`. -/
private theorem bracket_central_shift (D δ : LieDerivation R L L) (x : L)
    (hx : ∀ a : L, δ a - ⁅x, a⁆ ∈ LieAlgebra.center R L) (a : L) :
    ⁅D, δ⁆ a - ⁅D x, a⁆ ∈ LieAlgebra.center R L := by
  set z : L → L := fun y ↦ δ y - ⁅x, y⁆
  have hz : ∀ y : L, z y ∈ LieAlgebra.center R L := hx
  have hδ : ∀ y : L, δ y = ⁅x, y⁆ + z y := fun y ↦ by
    dsimp [z]
    abel
  have hDz : D (z a) ∈ LieAlgebra.center R L :=
    LieIdeal.apply_mem_of_isCharacteristic (LieAlgebra.center R L) D (hz a)
  have heq : ⁅D, δ⁆ a - ⁅D x, a⁆ = D (z a) - z (D a) := by
    calc
      ⁅D, δ⁆ a - ⁅D x, a⁆ = D (δ a) - δ (D a) - ⁅D x, a⁆ := rfl
      _ = D (⁅x, a⁆ + z a) - (⁅x, D a⁆ + z (D a)) - ⁅D x, a⁆ := by rw [hδ a, hδ (D a)]
      _ = (⁅x, D a⁆ + ⁅D x, a⁆ + D (z a)) - (⁅x, D a⁆ + z (D a)) - ⁅D x, a⁆ := by
        rw [map_add, D.apply_lie_eq_add x a]
      _ = D (z a) - z (D a) := by abel
  rw [heq]
  exact Submodule.sub_mem _ hDz (hz (D a))

/-- The Lie bracket of two central almost-inner derivations is central almost-inner. -/
theorem IsCentralAlmostInner.lie {δ₁ δ₂ : LieDerivation R L L}
    (h₁ : IsCentralAlmostInner δ₁) (h₂ : IsCentralAlmostInner δ₂) :
    IsCentralAlmostInner ⁅δ₁, δ₂⁆ := by
  obtain ⟨x₂, hx₂⟩ := h₂.2
  exact ⟨h₁.1.lie h₂.1, ⟨δ₁ x₂, bracket_central_shift δ₁ δ₂ x₂ hx₂⟩⟩

variable (R L)

/-- The Lie subalgebra `CAID(L)` of central almost-inner derivations of an `R`-Lie algebra `L`. -/
def centralAlmostInnerDerivations : LieSubalgebra R (LieDerivation R L L) where
  carrier := {δ | IsCentralAlmostInner δ}
  zero_mem' := isCentralAlmostInner_zero
  add_mem' h₁ h₂ := h₁.add h₂
  smul_mem' c {_} h := IsCentralAlmostInner.smul c h
  lie_mem' h₁ h₂ := h₁.lie h₂

/-- Unfolded definition of `centralAlmostInnerDerivations`. -/
theorem centralAlmostInnerDerivations_def :
    (centralAlmostInnerDerivations R L : Set (LieDerivation R L L)) =
      {δ | IsCentralAlmostInner δ} :=
  (rfl)

variable {R L}

/-- Membership characterization for `centralAlmostInnerDerivations`. -/
@[simp, grind =]
theorem mem_centralAlmostInnerDerivations_iff {δ : LieDerivation R L L} :
    δ ∈ centralAlmostInnerDerivations R L ↔ IsCentralAlmostInner δ :=
  Iff.rfl

variable (R L)

/-- Every inner derivation is central almost-inner: `Inn(L) ≤ CAID(L)`. -/
theorem innerIdeal_le_centralAlmostInnerDerivations :
    (LieDerivation.innerIdeal R L).toLieSubalgebra ≤ centralAlmostInnerDerivations R L := by
  intro δ hδ
  change δ ∈ LieDerivation.innerIdeal R L at hδ
  rw [LieDerivation.mem_innerIdeal_iff] at hδ
  obtain ⟨x, rfl⟩ := hδ
  exact ⟨ad_mem_almostInnerDerivations x, ⟨x, fun a ↦ by simp⟩⟩

/-- Every central almost-inner derivation is almost-inner: `CAID(L) ≤ AID(L)`. -/
theorem centralAlmostInnerDerivations_le_almostInnerDerivations :
    centralAlmostInnerDerivations R L ≤ almostInnerDerivations R L :=
  fun _ hδ ↦ hδ.1

/-- `Inn(L)` as a Lie ideal inside `AID(L)`. -/
def innerIdealInAlmostInner : LieIdeal R (almostInnerDerivations R L) where
  toSubmodule :=
    (LieDerivation.innerIdeal R L).toSubmodule.comap
      (almostInnerDerivations R L).toSubmodule.subtype
  lie_mem {δ₁ δ₂} h₂ := by
    change (⁅(δ₁ : LieDerivation R L L), (δ₂ : LieDerivation R L L)⁆) ∈
      LieDerivation.innerIdeal R L
    exact LieSubmodule.lie_mem _ h₂

/-- Membership characterization for `innerIdealInAlmostInner`. -/
@[simp, grind =]
theorem mem_innerIdealInAlmostInner_iff {δ : almostInnerDerivations R L} :
    δ ∈ innerIdealInAlmostInner R L ↔ (δ : LieDerivation R L L) ∈ LieDerivation.innerIdeal R L :=
  Iff.rfl

/-- `CAID(L)` as a Lie ideal inside `AID(L)`. -/
def centralAlmostInnerIdeal : LieIdeal R (almostInnerDerivations R L) where
  toSubmodule :=
    (centralAlmostInnerDerivations R L).toSubmodule.comap
      (almostInnerDerivations R L).toSubmodule.subtype
  lie_mem {δ₁ δ₂} h₂ := by
    change ⁅(δ₁ : LieDerivation R L L), (δ₂ : LieDerivation R L L)⁆ ∈
      centralAlmostInnerDerivations R L
    obtain ⟨x₂, hx₂⟩ := h₂.2
    exact ⟨δ₁.2.lie h₂.1, ⟨(δ₁ : LieDerivation R L L) x₂,
      bracket_central_shift (δ₁ : LieDerivation R L L) (δ₂ : LieDerivation R L L) x₂ hx₂⟩⟩

/-- Membership characterization for `centralAlmostInnerIdeal`. -/
@[simp, grind =]
theorem mem_centralAlmostInnerIdeal_iff {δ : almostInnerDerivations R L} :
    δ ∈ centralAlmostInnerIdeal R L ↔
      (δ : LieDerivation R L L) ∈ centralAlmostInnerDerivations R L :=
  Iff.rfl

/-! ### 2. The Tate–Shafarevich Lie algebra `Sha(L) = AID(L) / Inn(L)` -/

/-- The *Tate–Shafarevich algebra* `Sha(L) = AID(L) / Inn(L)` of an `R`-Lie algebra `L`,
introduced by Kunyavskii and Ostapenko. -/
abbrev TateShafarevichAlgebra :=
  almostInnerDerivations R L ⧸ innerIdealInAlmostInner R L

/-- Canonical Lie algebra quotient map `AID(L) →ₗ⁅R⁆ Sha(L)`. -/
def tateShafarevichMk : almostInnerDerivations R L →ₗ⁅R⁆ TateShafarevichAlgebra R L :=
  (innerIdealInAlmostInner R L).mkQ

/-- Unfolded definition of `tateShafarevichMk`. -/
theorem tateShafarevichMk_def :
    tateShafarevichMk R L = (innerIdealInAlmostInner R L).mkQ :=
  (rfl)

variable {R L}

/-- An almost-inner derivation vanishes in `Sha(L)` if and only if it is inner. -/
@[simp, grind =]
theorem tateShafarevichMk_eq_zero_iff {δ : almostInnerDerivations R L} :
    tateShafarevichMk R L δ = 0 ↔
      (δ : LieDerivation R L L) ∈ LieDerivation.innerIdeal R L := by
  rw [tateShafarevichMk_def, ← LieHom.mem_ker, LieIdeal.mkQ_ker, mem_innerIdealInAlmostInner_iff]

variable (R L)

/-- Canonical Lie algebra homomorphism embedding `Sha(L) = AID(L) / Inn(L)` into
`Out(L) = Der(L) / Inn(L)`. -/
def tateShafarevichToOuter : TateShafarevichAlgebra R L →ₗ⁅R⁆ LieDerivation.OuterDerivation R L :=
  (innerIdealInAlmostInner R L).liftQ
    ((LieDerivation.outerMk R L).comp (almostInnerDerivations R L).incl)
    (fun δ hδ ↦ by
      rw [LieHom.mem_ker, LieHom.comp_apply, LieSubalgebra.coe_incl]
      rw [← LieHom.mem_ker, LieDerivation.ker_outerMk]
      exact hδ)

/-- Evaluation of `tateShafarevichToOuter` on a coset representative. -/
@[simp, grind =]
theorem tateShafarevichToOuter_mk (δ : almostInnerDerivations R L) :
    tateShafarevichToOuter R L (tateShafarevichMk R L δ) =
      LieDerivation.outerMk R L (δ : LieDerivation R L L) := by
  simp [tateShafarevichToOuter, tateShafarevichMk_def]

/-- The canonical Lie algebra map `Sha(L) →ₗ⁅R⁆ Out(L)` is injective. -/
theorem tateShafarevichToOuter_injective :
    Function.Injective (tateShafarevichToOuter R L) := by
  rw [← LieHom.ker_eq_bot, eq_bot_iff]
  intro q hq
  obtain ⟨δ, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  change tateShafarevichToOuter R L (tateShafarevichMk R L δ) = 0 at hq
  rw [tateShafarevichToOuter_mk, LieDerivation.outerMk_eq_zero_iff] at hq
  rw [LieSubmodule.mem_bot]
  exact tateShafarevichMk_eq_zero_iff.mpr (LieDerivation.mem_innerIdeal_iff.mpr hq)

variable {R L}

/-- If there exist two almost-inner derivations whose Lie bracket is not inner, then the
Tate–Shafarevich Lie algebra `Sha(L)` is non-abelian. -/
theorem not_isLieAbelian_tateShafarevichAlgebra_of_exists
    {δ₁ δ₂ : LieDerivation R L L} (h₁ : IsAlmostInner δ₁) (h₂ : IsAlmostInner δ₂)
    (hbr : ⁅δ₁, δ₂⁆ ∉ LieDerivation.innerIdeal R L) :
    ¬ IsLieAbelian (TateShafarevichAlgebra R L) := by
  intro hab
  let a₁ : almostInnerDerivations R L := ⟨δ₁, h₁⟩
  let a₂ : almostInnerDerivations R L := ⟨δ₂, h₂⟩
  have hzero : ⁅tateShafarevichMk R L a₁, tateShafarevichMk R L a₂⁆ = 0 :=
    hab.trivial _ _
  rw [← LieHom.map_lie, tateShafarevichMk_eq_zero_iff] at hzero
  exact hbr hzero

end AlmostInner

/-! ### 3. Structure constants and complement subspaces `D_{z₀}` -/

section StructureConstantsAndSubspaces

variable {F g : Type*} [Field F] [LieRing g] [LieAlgebra F g]

/-- The structure constants `σ_{i,j}^k` of a Lie algebra `g` with respect to a basis `b`,
defined by `⁅b i, b j⁆ = ∑ k, structureConstants b i j k • b k`. -/
noncomputable def structureConstants {n : ℕ} (b : Module.Basis (Fin n) F g)
    (i j k : Fin n) : F :=
  b.repr ⁅b i, b j⁆ k

/-- Expansion of the bracket of two basis vectors in terms of `structureConstants`. -/
theorem basis_lie_eq_sum {n : ℕ} (b : Module.Basis (Fin n) F g) (i j : Fin n) :
    ⁅b i, b j⁆ = ∑ k : Fin n, structureConstants b i j k • b k := by
  symm
  exact b.sum_repr ⁅b i, b j⁆

/-- Skew-symmetry of structure constants: `σ_{i,j}^k = -σ_{j,i}^k`. -/
theorem structureConstants_swap {n : ℕ} (b : Module.Basis (Fin n) F g) (i j k : Fin n) :
    structureConstants b i j k = -structureConstants b j i k := by
  simp only [structureConstants, ← lie_skew (b i) (b j), map_neg, Finsupp.neg_apply]

/-- Diagonal vanishing of structure constants: `σ_{i,i}^k = 0`. -/
@[simp]
theorem structureConstants_self {n : ℕ} (b : Module.Basis (Fin n) F g) (i k : Fin n) :
    structureConstants b i i k = 0 := by
  simp [structureConstants]

/-- Matrix entries `d_{j,k}` of a linear endomorphism `f : g →ₗ[F] g` with respect to a basis `b`,
defined by `f (b j) = ∑ k, endMatrix b f j k • b k`. -/
noncomputable def endMatrix {n : ℕ} (b : Module.Basis (Fin n) F g)
    (f : g →ₗ[F] g) (j k : Fin n) : F :=
  b.repr (f (b j)) k

/-- Expansion of `f (b j)` in terms of `endMatrix`. -/
theorem apply_basis_eq_sum {n : ℕ} (b : Module.Basis (Fin n) F g) (f : g →ₗ[F] g) (j : Fin n) :
    f (b j) = ∑ k : Fin n, endMatrix b f j k • b k := by
  symm
  exact b.sum_repr (f (b j))

/-- A linear endomorphism `f : g →ₗ[F] g` satisfies the Lie derivation identity if and only if its
matrix entries `d_{j,k}` satisfy the linear system
`∑ k, (σ_{i,j}^k d_{k,l} - σ_{k,j}^l d_{i,k} - σ_{i,k}^l d_{j,k}) = 0` for all `i, j, l`. -/
theorem isDerivation_iff_structureConstants {n : ℕ} (b : Module.Basis (Fin n) F g)
    (f : g →ₗ[F] g) :
    (∀ x y : g, f ⁅x, y⁆ = ⁅f x, y⁆ + ⁅x, f y⁆) ↔
      ∀ i j l : Fin n,
        ∑ k : Fin n,
          (structureConstants b i j k * endMatrix b f k l -
            structureConstants b k j l * endMatrix b f i k -
            structureConstants b i k l * endMatrix b f j k) = 0 := by
  have hbasis : (∀ x y : g, f ⁅x, y⁆ = ⁅f x, y⁆ + ⁅x, f y⁆) ↔
      ∀ i j : Fin n, f ⁅b i, b j⁆ = ⁅f (b i), b j⁆ + ⁅b i, f (b j)⁆ := by
    constructor
    · intro h i j; exact h (b i) (b j)
    · intro h x y
      rw [← b.sum_repr x, ← b.sum_repr y]
      simp only [sum_lie, lie_sum, smul_lie, lie_smul, map_sum, map_smul, h]
      simp only [smul_add, Finset.sum_add_distrib]
  rw [hbasis]
  refine forall₂_congr fun i j ↦ ?_
  rw [← sub_eq_zero, ← b.repr.map_eq_zero_iff, Finsupp.ext_iff]
  refine forall_congr' fun l ↦ ?_
  have hlhs : b.repr (f ⁅b i, b j⁆) l =
      ∑ k : Fin n, structureConstants b i j k * endMatrix b f k l := by
    rw [basis_lie_eq_sum b i j, map_sum, map_sum, ← Finsupp.applyAddHom_apply, map_sum]
    simp only [Finsupp.applyAddHom_apply, map_smul, Finsupp.smul_apply, smul_eq_mul, endMatrix]
  have hrhs1 : b.repr ⁅f (b i), b j⁆ l =
      ∑ k : Fin n, structureConstants b k j l * endMatrix b f i k := by
    rw [apply_basis_eq_sum b f i, sum_lie, map_sum, ← Finsupp.applyAddHom_apply, map_sum]
    simp only [Finsupp.applyAddHom_apply, smul_lie, map_smul, Finsupp.smul_apply, smul_eq_mul,
      structureConstants, mul_comm]
  have hrhs2 : b.repr ⁅b i, f (b j)⁆ l =
      ∑ k : Fin n, structureConstants b i k l * endMatrix b f j k := by
    rw [apply_basis_eq_sum b f j, lie_sum, map_sum, ← Finsupp.applyAddHom_apply, map_sum]
    simp only [Finsupp.applyAddHom_apply, lie_smul, map_smul, Finsupp.smul_apply, smul_eq_mul,
      structureConstants, mul_comm]
  simp only [map_sub, Finsupp.coe_sub, Pi.sub_apply, Finsupp.zero_apply, hlhs,
    hrhs1, hrhs2, ← Finset.sum_sub_distrib, sub_add_eq_sub_sub]

/-- By skew-symmetry of the Lie bracket, the derivation equations in `Fin n` need only be checked
for pairs `j < i`. -/
theorem isDerivation_iff_structureConstants_lt {n : ℕ} (b : Module.Basis (Fin n) F g)
    (f : g →ₗ[F] g) :
    (∀ x y : g, f ⁅x, y⁆ = ⁅f x, y⁆ + ⁅x, f y⁆) ↔
      ∀ (i j l : Fin n), j < i →
        ∑ k : Fin n,
          (structureConstants b i j k * endMatrix b f k l -
            structureConstants b k j l * endMatrix b f i k -
            structureConstants b i k l * endMatrix b f j k) = 0 := by
  rw [isDerivation_iff_structureConstants b f]
  constructor
  · intro h i j l _; exact h i j l
  · intro h i j l
    rcases lt_trichotomy j i with hji | rfl | hij
    · exact h i j l hji
    · simp [structureConstants_self, structureConstants_swap b _ j l]
    · have hswap := h j i l hij
      have hneg : ∑ k : Fin n,
          (structureConstants b i j k * endMatrix b f k l -
            structureConstants b k j l * endMatrix b f i k -
            structureConstants b i k l * endMatrix b f j k) =
          -∑ k : Fin n,
            (structureConstants b j i k * endMatrix b f k l -
              structureConstants b k i l * endMatrix b f j k -
              structureConstants b j k l * endMatrix b f i k) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [structureConstants_swap b i j k, structureConstants_swap b k j l,
          structureConstants_swap b i k l]
        ring
      rw [hneg, hswap, neg_zero]

/-- Given a subspace `U ≤ Der(g)` and an element `z₀ : g`, `pointwiseInnerSubspace U z₀` is the
subspace `D_{z₀} ≤ U` of derivations `δ ∈ U` such that `δ(z₀) = ⁅z₀, x⁆` for some `x : g`. -/
def pointwiseInnerSubspace (U : Submodule F (LieDerivation F g g)) (z₀ : g) :
    Submodule F U where
  carrier := {δ : U | ∃ x : g, (δ : LieDerivation F g g) z₀ = ⁅z₀, x⁆}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro δ₁ δ₂ ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩
    exact ⟨x₁ + x₂, by simp [hx₁, hx₂, lie_add]⟩
  smul_mem' := by
    rintro c δ ⟨x, hx⟩
    exact ⟨c • x, by simp [hx, lie_smul]⟩

/-- Membership characterization for `pointwiseInnerSubspace U z₀`. -/
@[simp, grind =]
theorem mem_pointwiseInnerSubspace_iff (U : Submodule F (LieDerivation F g g))
    (z₀ : g) (δ : U) :
    δ ∈ pointwiseInnerSubspace U z₀ ↔ ∃ x : g, (δ : LieDerivation F g g) z₀ = ⁅z₀, x⁆ :=
  Iff.rfl

/-- The linear map `ψ_{z₀} : U × g →ₗ[F] g`, `(δ, x) ↦ δ(z₀) - ⁅z₀, x⁆`. -/
def psiMap (U : Submodule F (LieDerivation F g g)) (z₀ : g) : (U × g) →ₗ[F] g where
  toFun p := (p.1 : LieDerivation F g g) z₀ - ⁅z₀, p.2⁆
  map_add' p q := by
    simp only [Prod.fst_add, Submodule.coe_add, LieDerivation.add_apply, Prod.snd_add, lie_add]
    abel
  map_smul' c p := by
    simp only [Prod.smul_fst, Submodule.coe_smul, LieDerivation.smul_apply, Prod.smul_snd,
      lie_smul, RingHom.id_apply, smul_sub]

/-- Evaluation of `psiMap U z₀`. -/
@[simp, grind =]
theorem psiMap_apply (U : Submodule F (LieDerivation F g g)) (z₀ : g) (p : U × g) :
    psiMap U z₀ p = (p.1 : LieDerivation F g g) z₀ - ⁅z₀, p.2⁆ :=
  (rfl)

/-- `D_{z₀}` is the image of `ker ψ_{z₀}` under the first projection `U × g →ₗ[F] U`. -/
theorem pointwiseInnerSubspace_eq_map_ker_psi (U : Submodule F (LieDerivation F g g)) (z₀ : g) :
    pointwiseInnerSubspace U z₀ = (LinearMap.ker (psiMap U z₀)).map (LinearMap.fst F U g) := by
  ext δ
  simp only [mem_pointwiseInnerSubspace_iff, Submodule.mem_map, LinearMap.mem_ker, psiMap_apply,
    LinearMap.fst_apply, Prod.exists, sub_eq_zero]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨δ, x, hx, rfl⟩, fun ⟨_, x, hx, h⟩ ↦ ⟨x, h ▸ hx⟩⟩

/-- For any subspace `U ≤ Der(g)`, `U ⊓ AID(g)` equals the intersection `⋂_{z₀ ∈ g} D_{z₀}`. -/
theorem inf_almostInner_eq_iInf_pointwiseInner (U : Submodule F (LieDerivation F g g)) :
    U ⊓ (almostInnerDerivations F g).toSubmodule =
      (⨅ z₀ : g, pointwiseInnerSubspace U z₀).map U.subtype := by
  ext δ
  simp only [Submodule.mem_inf, LieSubalgebra.mem_toSubmodule, mem_almostInnerDerivations_iff,
    isAlmostInner_iff, Submodule.mem_map, Submodule.mem_iInf, mem_pointwiseInnerSubspace_iff,
    Submodule.coe_subtype]
  constructor
  · rintro ⟨hU, haid⟩
    refine ⟨⟨δ, hU⟩, fun z₀ ↦ ?_, rfl⟩
    obtain ⟨x, hx⟩ := haid z₀
    exact ⟨-x, by simp [hx]⟩
  · rintro ⟨⟨δ', hU⟩, hD, rfl⟩
    refine ⟨hU, fun z₀ ↦ ?_⟩
    obtain ⟨x, hx⟩ := hD z₀
    exact ⟨-x, by simp [hx]⟩

/-- When `Der(g) = Inn(g) ⊕ U`, `AID(g)` decomposes as `Inn(g) ⊔ (U ⊓ AID(g))`. -/
theorem almostInner_eq_inner_sup_inf {U : Submodule F (LieDerivation F g g)}
    (hU : IsCompl (LieDerivation.innerIdeal F g).toSubmodule U) :
    (almostInnerDerivations F g).toSubmodule =
      (LieDerivation.innerIdeal F g).toSubmodule ⊔
        (U ⊓ (almostInnerDerivations F g).toSubmodule) := by
  have hle : (LieDerivation.innerIdeal F g).toSubmodule ≤
      (almostInnerDerivations F g).toSubmodule :=
    fun _ hδ ↦ centralAlmostInnerDerivations_le_almostInnerDerivations F g
      (innerIdeal_le_centralAlmostInnerDerivations F g hδ)
  rw [← sup_inf_assoc_of_le U hle, hU.sup_eq_top, top_inf_eq]

end StructureConstantsAndSubspaces

end Papers.arxiv_2403_05905
