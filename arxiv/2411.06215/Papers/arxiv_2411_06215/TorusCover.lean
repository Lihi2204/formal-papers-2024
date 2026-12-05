module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Peter Grindrod and Ka Man Yim, "Dynamical Systems On Generalised Klein Bottles",
   arXiv:2411.06215 (v1), https://arxiv.org/abs/2411.06215. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2411_06215.EquivariantFourier
public import Papers.arxiv_2411_06215.Manifold
public import TauCeti.Geometry.Manifold.Instances.AddCircle.Torus

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.Quotient.Descent
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Two-Stage Torus Covering of Generalised Klein Bottles

For any twist homomorphism
$\varphi : \mathrm{Multiplicative}(\mathrm{Fin}\,k_2 \to \mathbb{Z}) \to^*
\mathrm{GL}(k_1, \mathbb{Z})$ whose values are involutions ($\forall g,\; \varphi(g)^2 = 1$), the
quotient projection $\mathbb{R}^{k_1} \times \mathbb{R}^{k_2} \twoheadrightarrow
\mathbb{K}(k_1, k_2; \varphi)$ factors smoothly through an intermediate $1{:}2$-aspect-ratio flat
torus $\mathbb{R}^n / H \cong \mathbb{T}^n$, where
$H = \mathbb{Z}^{k_1} \times (2\mathbb{Z})^{k_2}$ is a normal abelian subgroup of the deck group
$G = \mathbb{Z}^{k_1} \rtimes_\varphi \mathbb{Z}^{k_2}$ with elementary abelian $2$-group quotient
$G / H \cong (\mathbb{Z}/2\mathbb{Z})^{k_2}$.

This module formalizes the covering-space tower, smooth manifold diffeomorphisms, induced
$(\mathbb{Z}/2\mathbb{Z})^{k_2}$ affine covering action on `UnitAddTorus (Fin k₁ ⊕ Fin k₂)`, and
function pullback/descent equivalences at arbitrary involutive twist generality, together with
convenience specializations to `diagonalKleinTwist B`.

## Main declarations

* **Mod-$2$ twist homomorphism**: `GeneralizedKleinBottle.twist_ofAdd_two_smul`,
  `GeneralizedKleinBottle.modTwoKleinTwist`, `GeneralizedKleinBottle.diagModTwoKleinTwist`.
* **Even-shift normal subgroup $H$ and quotient $G / H \cong (\mathbb{Z}/2\mathbb{Z})^{k_2}$**:
  `GeneralizedKleinBottle.deckModTwoHom`, `GeneralizedKleinBottle.evenKleinSubgroup`,
  `GeneralizedKleinBottle.evenKleinSubgroupCommGroup`,
  `GeneralizedKleinBottle.deckMk_two_smul_smul_ofProd`,
  `GeneralizedKleinBottle.kleinDeckQuotEvenEquiv`.
* **Intermediate smooth torus $\mathbb{R}^n / H$ and $1{:}2$-aspect-ratio covering map**:
  `GeneralizedKleinBottle.KleinIntermediateTorus`, `GeneralizedKleinBottle.intermediateToKlein`,
  `GeneralizedKleinBottle.euclidToTorus`, `GeneralizedKleinBottle.isLocalDiffeomorph_euclidToTorus`,
  `GeneralizedKleinBottle.euclidToTorus_eq_iff`,
  `GeneralizedKleinBottle.intermediateTorusDiffeomorphUnitAddTorus`.
* **Induced $(\mathbb{Z}/2\mathbb{Z})^{k_2}$ covering action and two-stage factorization**:
  `GeneralizedKleinBottle.kleinTorusMatrixHom`, `GeneralizedKleinBottle.kleinTorusHalfShift`,
  `GeneralizedKleinBottle.kleinTorusHalfShift_cocycle`, `GeneralizedKleinBottle.kleinTorusAction`,
  `GeneralizedKleinBottle.kleinTorusDiffeomorph`, `GeneralizedKleinBottle.KleinTorusCover`,
  `GeneralizedKleinBottle.torusOrbitQuotientDiffeomorph`, `GeneralizedKleinBottle.torusToKlein`,
  `GeneralizedKleinBottle.diagTorusToKlein`.
* **Pullback and descent along $\mathbb{T} \to \mathbb{K}$**:
  `GeneralizedKleinBottle.torusPullback`, `GeneralizedKleinBottle.torusDescend`,
  `GeneralizedKleinBottle.invariantTorusContinuousSubmodule`,
  `GeneralizedKleinBottle.torusPullbackContinuousLinearEquiv`,
  `GeneralizedKleinBottle.contMDiff_torusDescend_iff`.

## Source correspondence

Anchored to `main.tex`:
* Appendix A (`\label{appA}`, lines 558–570): normal subgroup
  $H = \mathbb{Z}^{k_1} \times (2\mathbb{Z})^{k_2}$, pure lattice action on $\mathbb{R}^n$,
  $1{:}2$-aspect-ratio torus diffeomorphism $\mathbb{R}^n / H \cong \mathbb{T}$, quotient deck
  group $G / H \cong (\mathbb{Z}/2\mathbb{Z})^{k_2}$, multiplicative circle coordinates, and
  two-stage covering $\mathbb{R}^n \twoheadrightarrow \mathbb{T} \twoheadrightarrow \mathbb{K}$:
  `modTwoKleinTwist`, `evenKleinSubgroup`, `kleinDeckQuotEvenEquiv`, `KleinIntermediateTorus`,
  `euclidToTorus`, `coe_toCircle_euclidToTorus_inl`, `coe_toCircle_euclidToTorus_inr`,
  `intermediateTorusDiffeomorphUnitAddTorus`, `kleinTorusMatrixHom`, `kleinTorusHalfShift`,
  `kleinTorusAction`, `coe_toCircle_kleinTorusAction_euclidToTorus_inl`,
  `coe_toCircle_kleinTorusAction_euclidToTorus_inr`, `torusOrbitQuotientDiffeomorph`,
  `torusToKlein`, `torusToKlein_euclidToTorus`, `isCoveringMap_torusToKlein`,
  `isLocalDiffeomorph_torusToKlein`.
* Appendix A (`\label{appA}`, lines 571–574): pullback $q^* f = f \circ q$, injectivity of $q^*$,
  and orbit-invariance characterization of descended functions: `torusPullback`,
  `torusPullback_injective`, `exists_torusPullback_eq_iff`, `torusDescend`,
  `torusPullbackContinuousLinearEquiv`, `contMDiff_torusDescend_iff`.
* Appendix B (`\label{appB}`, lines 691–698): block-diagonal Jacobian
  $A(\beta) = \varphi(\beta) \oplus I_{k_2}$ of the torus deck transformation:
  `mfderiv_kleinTorusAction_apply`.

## Formalization notes

* In Appendix A (`\label{appA}`, line 571), the fiber of the covering projection
  $q : \mathbb{T} \to \mathbb{K}$ over $y \in \mathbb{K}$ is written $f^{-1}(y)$ (where
  $f : \mathbb{K} \to \mathbb{C}$ is the function being pulled back) in place of $q^{-1}(y)$, and
  the displayed orbit-invariance condition on line 573 writes $g \in G$ for elements of the
  quotient group $G / H \cong (\mathbb{Z}/2\mathbb{Z})^{k_2}$ acting on $\mathbb{T}$. Both the
  $(\mathbb{Z}/2\mathbb{Z})^{k_2}$-invariance characterization (`exists_torusPullback_eq_iff`) and
  the equivalent $G$-invariance characterization through `deckModTwoHom`
  (`exists_torusPullback_eq_iff_deck`) are established here.
-/

public section
noncomputable section
open Set Function Filter Topology
open scoped Manifold ContDiff Matrix
namespace Papers.arxiv_2411_06215.GeneralizedKleinBottle
private abbrev EucProd (k₁ k₂ : ℕ) : Type :=
  EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)
private abbrev kleinModel (k₁ k₂ : ℕ) :=
  𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂))
private abbrev torusModel (k₁ k₂ : ℕ) :=
  ModelWithCorners.pi fun _ : Fin k₁ ⊕ Fin k₂ ↦ 𝓘(ℝ)

private lemma zmod_two_cases (u : ZMod 2) : u = 0 ∨ u = 1 := by revert u; decide
private lemma unitAddCircle_coe_int (m : ℤ) : ((m : ℝ) : UnitAddCircle) = 0 := by
  rw [AddCircle.coe_eq_zero_iff]; exact ⟨m, zsmul_one m⟩
private lemma unitAddCircle_coe_add_int (r : ℝ) (m : ℤ) :
    ((r + (m : ℝ) : ℝ) : UnitAddCircle) = (r : UnitAddCircle) := by
  rw [AddCircle.coe_add, unitAddCircle_coe_int, add_zero]

/-! ### Section 1: Mod-2 descended twist homomorphism -/

section ModTwoTwist
variable {k₁ k₂ : ℕ}
  (φ : Multiplicative (Fin k₂ → ℤ) →* Matrix.GeneralLinearGroup (Fin k₁) ℤ)

/-- An involutive twist homomorphism kills every doubled integer vector `2 • c`. -/
theorem twist_ofAdd_two_smul (hφ : ∀ g, φ g ^ 2 = 1) (c : Fin k₂ → ℤ) :
    φ (Multiplicative.ofAdd (2 • c)) = 1 := by rw [two_smul, ofAdd_add, map_mul, ← sq, hφ]
/-- An involutive twist homomorphism kills any integer vector with all coordinates even. -/
theorem twist_ofAdd_of_even (hφ : ∀ g, φ g ^ 2 = 1) {b : Fin k₂ → ℤ} (hb : ∀ j, Even (b j)) :
    φ (Multiplicative.ofAdd b) = 1 := by
  choose c hc using fun j ↦ even_iff_two_dvd.mp (hb j)
  rw [(funext hc : b = 2 • c), twist_ofAdd_two_smul φ hφ]
/-- An involutive twist homomorphism depends on `b : Fin k₂ → ℤ` only modulo `2`. -/
theorem twist_ofAdd_eq_of_mod_two_eq (hφ : ∀ g, φ g ^ 2 = 1) {b₁ b₂ : Fin k₂ → ℤ}
    (hmod : ∀ j, (b₁ j : ZMod 2) = (b₂ j : ZMod 2)) :
    φ (Multiplicative.ofAdd b₁) = φ (Multiplicative.ofAdd b₂) := by
  have hev : ∀ j, Even ((b₁ - b₂) j) := fun j ↦ by
    rw [Pi.sub_apply, even_iff_two_dvd]
    have hz : ((b₁ j - b₂ j : ℤ) : ZMod 2) = 0 := by simp [Int.cast_sub, hmod j]
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (b₁ j - b₂ j) 2).mp hz
  have hsplit : b₁ = (b₁ - b₂) + b₂ := by abel
  rw [hsplit, ofAdd_add, map_mul, twist_ofAdd_of_even φ hφ hev, one_mul]

/-- Descended twist homomorphism `Multiplicative (Fin k₂ → ZMod 2) →* GL(k₁, ℤ)` induced by `φ`. -/
def modTwoKleinTwist (hφ : ∀ g, φ g ^ 2 = 1) :
    Multiplicative (Fin k₂ → ZMod 2) →* Matrix.GeneralLinearGroup (Fin k₁) ℤ where
  toFun β := φ (Multiplicative.ofAdd fun j ↦ ((Multiplicative.toAdd β j).val : ℤ))
  map_one' := by
    have hz : (fun j : Fin k₂ ↦
        ((Multiplicative.toAdd (1 : Multiplicative (Fin k₂ → ZMod 2)) j).val : ℤ)) = 0 := rfl
    rw [hz, ofAdd_zero, map_one]
  map_mul' β₁ β₂ := by
    rw [← map_mul, ← ofAdd_add]
    exact twist_ofAdd_eq_of_mod_two_eq φ hφ fun j ↦ by simp [Int.cast_add]
theorem modTwoKleinTwist_def (hφ : ∀ g, φ g ^ 2 = 1) (β : Multiplicative (Fin k₂ → ZMod 2)) :
    modTwoKleinTwist φ hφ β =
      φ (Multiplicative.ofAdd fun j ↦ ((Multiplicative.toAdd β j).val : ℤ)) := by rfl
@[simp] theorem modTwoKleinTwist_ofAdd_intCast (hφ : ∀ g, φ g ^ 2 = 1) (b : Fin k₂ → ℤ) :
    modTwoKleinTwist φ hφ (Multiplicative.ofAdd fun j ↦ (b j : ZMod 2)) =
      φ (Multiplicative.ofAdd b) := by
  rw [modTwoKleinTwist_def]; exact twist_ofAdd_eq_of_mod_two_eq φ hφ fun j ↦ by simp
@[simp, grind =] theorem modTwoKleinTwist_sq (hφ : ∀ g, φ g ^ 2 = 1)
    (β : Multiplicative (Fin k₂ → ZMod 2)) :
    modTwoKleinTwist φ hφ β ^ 2 = 1 := by rw [modTwoKleinTwist_def]; exact hφ _
@[simp, grind =] theorem modTwoKleinTwist_inv (hφ : ∀ g, φ g ^ 2 = 1)
    (β : Multiplicative (Fin k₂ → ZMod 2)) :
    (modTwoKleinTwist φ hφ β)⁻¹ = modTwoKleinTwist φ hφ β :=
  inv_eq_of_mul_eq_one_right (by simpa [sq] using modTwoKleinTwist_sq φ hφ β)
/-- Uniqueness of the mod-2 descended twist homomorphism. -/
theorem modTwoKleinTwist_unique (hφ : ∀ g, φ g ^ 2 = 1)
    {ψ : Multiplicative (Fin k₂ → ZMod 2) →* Matrix.GeneralLinearGroup (Fin k₁) ℤ}
    (hψ : ∀ b : Fin k₂ → ℤ,
      ψ (Multiplicative.ofAdd fun j ↦ (b j : ZMod 2)) = φ (Multiplicative.ofAdd b)) :
    ψ = modTwoKleinTwist φ hφ :=
  MonoidHom.ext fun β ↦ by
    have hβ : β = Multiplicative.ofAdd
        (fun j ↦ ((((Multiplicative.toAdd β j).val : ℤ) : ZMod 2))) := by ext j; simp
    (conv_lhs => rw [hβ]); rw [hψ, modTwoKleinTwist_def]

end ModTwoTwist

section DiagModTwoTwist
variable {k₁ k₂ : ℕ}

/-- Specialization of `modTwoKleinTwist` to `diagonalKleinTwist B`. -/
def diagModTwoKleinTwist (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) :
    Multiplicative (Fin k₂ → ZMod 2) →* Matrix.GeneralLinearGroup (Fin k₁) ℤ :=
  modTwoKleinTwist (diagonalKleinTwist B) (diagonalKleinTwist_sq B)
theorem diagModTwoKleinTwist_def (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) :
    diagModTwoKleinTwist B =
      modTwoKleinTwist (diagonalKleinTwist B) (diagonalKleinTwist_sq B) := by rfl
@[simp] theorem diagModTwoKleinTwist_ofAdd_intCast (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    (b : Fin k₂ → ℤ) :
    diagModTwoKleinTwist B (Multiplicative.ofAdd fun j ↦ (b j : ZMod 2)) =
      diagonalKleinTwist B (Multiplicative.ofAdd b) :=
  modTwoKleinTwist_ofAdd_intCast (diagonalKleinTwist B) (diagonalKleinTwist_sq B) b
/-- Explicit diagonal matrix formula for `diagModTwoKleinTwist B`. -/
theorem val_diagModTwoKleinTwist (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    (β : Multiplicative (Fin k₂ → ZMod 2)) :
    (diagModTwoKleinTwist B β).1 =
      Matrix.diagonal fun i ↦ (-1 : ℤ) ^ (B.mulVec (Multiplicative.toAdd β) i).val := by
  let b : Fin k₂ → ℤ := fun j ↦ ((Multiplicative.toAdd β j).val : ℤ)
  have hβ : β = Multiplicative.ofAdd fun j ↦ (b j : ZMod 2) := by ext j; simp [b]
  rw [hβ, diagModTwoKleinTwist_ofAdd_intCast]
  ext i l; by_cases hil : i = l
  · subst hil
    have hact := glIntAction_diagonalKleinTwist_apply_ite B b (EuclideanSpace.single i 1) i
    rw [glIntAction_apply, Fintype.sum_eq_single i (fun m hm ↦ by simp [hm.symm])] at hact
    simp only [PiLp.single_apply, ↓reduceIte, mul_one, Matrix.diagonal_apply_eq] at hact ⊢
    have hb : (fun j ↦ (b j : ZMod 2)) =
        Multiplicative.toAdd (Multiplicative.ofAdd fun j ↦ (b j : ZMod 2)) := rfl
    rw [hb] at hact
    rcases zmod_two_cases
        (B.mulVec (Multiplicative.toAdd (Multiplicative.ofAdd fun j ↦ (b j : ZMod 2))) i) with
      h0 | h1
    · rw [h0] at hact ⊢; exact Int.cast_injective (α := ℝ) (by simpa using hact)
    · rw [h1] at hact ⊢
      have hne : (1 : ZMod 2) ≠ 0 := by decide
      have hval : (1 : ZMod 2).val = 1 := rfl
      rw [hval, pow_one]; exact Int.cast_injective (α := ℝ) (by simpa [hne] using hact)
  · rw [val_diagonalKleinTwist_ofAdd, Matrix.diagonal_apply_ne _ hil,
      Matrix.diagonal_apply_ne _ hil]
/-- Coordinate action of `diagModTwoKleinTwist B` on `EuclideanSpace ℝ (Fin k₁)`. -/
@[grind =] theorem glIntAction_diagModTwoKleinTwist_apply_ite
    (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (β : Multiplicative (Fin k₂ → ZMod 2))
    (x : EuclideanSpace ℝ (Fin k₁)) (i : Fin k₁) :
    glIntAction (diagModTwoKleinTwist B β) x i =
      if B.mulVec (Multiplicative.toAdd β) i = 0 then x i else -x i := by
  let b : Fin k₂ → ℤ := fun j ↦ ((Multiplicative.toAdd β j).val : ℤ)
  have hβ : β = Multiplicative.ofAdd fun j ↦ (b j : ZMod 2) := by ext j; simp [b]
  have hb : (fun j ↦ (b j : ZMod 2)) = Multiplicative.toAdd β := by ext j; simp [b]
  conv_lhs => rw [hβ]
  rw [diagModTwoKleinTwist_ofAdd_intCast, glIntAction_diagonalKleinTwist_apply_ite, hb]

end DiagModTwoTwist

/-! ### Section 2: Normal subgroup $H$ and quotient $G / H \cong (\mathbb{Z}/2\mathbb{Z})^{k_2}$ -/

section EvenSubgroup
variable {k₁ k₂ : ℕ}
  (φ : Multiplicative (Fin k₂ → ℤ) →* Matrix.GeneralLinearGroup (Fin k₁) ℤ)

/-- Group homomorphism `KleinDeckGroup φ →* Multiplicative (Fin k₂ → ZMod 2)` reducing the Klein
shift component modulo `2`. -/
def deckModTwoHom : KleinDeckGroup φ →* Multiplicative (Fin k₂ → ZMod 2) where
  toFun g := Multiplicative.ofAdd fun j ↦ (Multiplicative.toAdd g.right j : ZMod 2)
  map_one' := by
    have hz : Multiplicative.toAdd (1 : Multiplicative (Fin k₂ → ℤ)) = 0 := rfl
    ext j; simp [hz]
  map_mul' g₁ g₂ := by ext j; simp [SemidirectProduct.mul_right, Int.cast_add]
theorem deckModTwoHom_def (g : KleinDeckGroup φ) :
    deckModTwoHom φ g =
      Multiplicative.ofAdd fun j ↦ (Multiplicative.toAdd g.right j : ZMod 2) := by rfl
@[simp, grind =] theorem deckModTwoHom_deckMk (a : Fin k₁ → ℤ) (b : Fin k₂ → ℤ) :
    deckModTwoHom φ (deckMk φ a b) = Multiplicative.ofAdd fun j ↦ (b j : ZMod 2) := by rfl
/-- The modulo-2 projection `deckModTwoHom φ` is surjective. -/
theorem deckModTwoHom_surjective : Function.Surjective (deckModTwoHom φ) := fun β ↦
  ⟨deckMk φ 0 fun j ↦ ((Multiplicative.toAdd β j).val : ℤ), by ext j; simp⟩
/-- The even-shift normal subgroup $H = \ker(\mathrm{deckModTwoHom}\,\varphi)$ of
`KleinDeckGroup φ`. -/
def evenKleinSubgroup : Subgroup (KleinDeckGroup φ) := (deckModTwoHom φ).ker
theorem evenKleinSubgroup_def : evenKleinSubgroup φ = (deckModTwoHom φ).ker := by rfl
theorem mem_evenKleinSubgroup_iff {g : KleinDeckGroup φ} :
    g ∈ evenKleinSubgroup φ ↔ deckModTwoHom φ g = 1 := by
  rw [evenKleinSubgroup_def, MonoidHom.mem_ker]
@[simp, grind =] theorem deckMk_mem_evenKleinSubgroup_iff {a : Fin k₁ → ℤ} {b : Fin k₂ → ℤ} :
    deckMk φ a b ∈ evenKleinSubgroup φ ↔ ∀ j, Even (b j) := by
  rw [mem_evenKleinSubgroup_iff, deckModTwoHom_deckMk]
  change Multiplicative.ofAdd (fun j ↦ (b j : ZMod 2)) = Multiplicative.ofAdd 0 ↔ _
  rw [Multiplicative.ofAdd.injective.eq_iff, funext_iff]
  exact forall_congr' fun j ↦ by
    rw [Pi.zero_apply, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_ofNat, even_iff_two_dvd]
/-- Membership of `deckMk φ a b` in `evenKleinSubgroup φ` is equivalent to `b = 2 • c`. -/
theorem deckMk_mem_evenKleinSubgroup_iff_exists_two_smul {a : Fin k₁ → ℤ} {b : Fin k₂ → ℤ} :
    deckMk φ a b ∈ evenKleinSubgroup φ ↔ ∃ c : Fin k₂ → ℤ, b = 2 • c := by
  rw [deckMk_mem_evenKleinSubgroup_iff]
  refine ⟨fun hb ↦ ?_, fun ⟨c, hc⟩ j ↦ hc ▸ even_iff_two_dvd.mpr ⟨c j, rfl⟩⟩
  choose c hc using fun j ↦ even_iff_two_dvd.mp (hb j); exact ⟨c, funext hc⟩
/-- Every element `deckMk φ lam (2 • zeta)` belongs to `evenKleinSubgroup φ`. -/
theorem deckMk_two_smul_mem_evenKleinSubgroup (lam : Fin k₁ → ℤ) (zeta : Fin k₂ → ℤ) :
    deckMk φ lam (2 • zeta) ∈ evenKleinSubgroup φ :=
  (deckMk_mem_evenKleinSubgroup_iff_exists_two_smul φ).mpr ⟨zeta, rfl⟩
/-- `evenKleinSubgroup φ` is a normal subgroup of `KleinDeckGroup φ`. -/
instance instNormalEvenKleinSubgroup : Subgroup.Normal (evenKleinSubgroup φ) := by
  rw [evenKleinSubgroup_def]; infer_instance
/-- When `∀ g, φ g ^ 2 = 1`, any two elements of `evenKleinSubgroup φ` commute. -/
theorem mul_comm_of_mem_evenKleinSubgroup (hφ : ∀ g, φ g ^ 2 = 1)
    {g₁ g₂ : KleinDeckGroup φ} (hg₁ : g₁ ∈ evenKleinSubgroup φ)
    (hg₂ : g₂ ∈ evenKleinSubgroup φ) : g₁ * g₂ = g₂ * g₁ := by
  obtain ⟨a₁, b₁, rfl⟩ := deckMk_surjective φ g₁; obtain ⟨a₂, b₂, rfl⟩ := deckMk_surjective φ g₂
  obtain ⟨c₁, rfl⟩ := (deckMk_mem_evenKleinSubgroup_iff_exists_two_smul φ).mp hg₁
  obtain ⟨c₂, rfl⟩ := (deckMk_mem_evenKleinSubgroup_iff_exists_two_smul φ).mp hg₂
  rw [deckMk_mul, deckMk_mul, twist_ofAdd_two_smul φ hφ c₁, twist_ofAdd_two_smul φ hφ c₂]
  simp [add_comm]
/-- Commutative group structure on `evenKleinSubgroup φ` when `∀ g, φ g ^ 2 = 1`. -/
@[instance_reducible]
def evenKleinSubgroupCommGroup (hφ : ∀ g, φ g ^ 2 = 1) : CommGroup (evenKleinSubgroup φ) :=
  { (inferInstance : Group (evenKleinSubgroup φ)) with
    mul_comm := fun h₁ h₂ ↦ Subtype.ext (mul_comm_of_mem_evenKleinSubgroup φ hφ h₁.2 h₂.2) }
/-- When `∀ g, φ g ^ 2 = 1`, elements `(λ, 2ζ) ∈ H` act on `KleinCover φ` by pure untwisted lattice
translations `(x, y) ↦ (x + λ, y + 2ζ)`. -/
theorem deckMk_two_smul_smul_ofProd (hφ : ∀ g, φ g ^ 2 = 1)
    (lam : Fin k₁ → ℤ) (zeta : Fin k₂ → ℤ)
    (x : EuclideanSpace ℝ (Fin k₁)) (y : EuclideanSpace ℝ (Fin k₂)) :
    deckMk φ lam (2 • zeta) • ofProd φ (x, y) =
      ofProd φ (x + intVec lam, y + intVec (2 • zeta)) := by
  rw [deckMk_smul_ofProd, twist_ofAdd_two_smul φ hφ zeta, glIntAction_one,
    ContinuousLinearEquiv.refl_apply]
/-- Canonical group isomorphism `(KleinDeckGroup φ ⧸ evenKleinSubgroup φ) ≃*
Multiplicative (Fin k₂ → ZMod 2)` induced by `deckModTwoHom φ`. -/
def kleinDeckQuotEvenEquiv :
    (KleinDeckGroup φ ⧸ evenKleinSubgroup φ) ≃* Multiplicative (Fin k₂ → ZMod 2) :=
  (QuotientGroup.quotientMulEquivOfEq (evenKleinSubgroup_def φ)).trans
    (QuotientGroup.quotientKerEquivOfSurjective (deckModTwoHom φ) (deckModTwoHom_surjective φ))
@[simp, grind =] theorem kleinDeckQuotEvenEquiv_mk (g : KleinDeckGroup φ) :
    kleinDeckQuotEvenEquiv φ (QuotientGroup.mk g) = deckModTwoHom φ g := by rfl
@[simp] theorem kleinDeckQuotEvenEquiv_symm_ofAdd_intCast (b : Fin k₂ → ℤ) :
    (kleinDeckQuotEvenEquiv φ).symm (Multiplicative.ofAdd fun j ↦ (b j : ZMod 2)) =
      QuotientGroup.mk (deckMk φ 0 b) :=
  (kleinDeckQuotEvenEquiv φ).injective (by simp)

end EvenSubgroup

/-- Commutative group instance on `evenKleinSubgroup (diagonalKleinTwist B)`. -/
instance instCommGroupEvenKleinSubgroupDiagonal {k₁ k₂ : ℕ}
    (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) :
    CommGroup (evenKleinSubgroup (diagonalKleinTwist B)) :=
  evenKleinSubgroupCommGroup (diagonalKleinTwist B) (diagonalKleinTwist_sq B)

/-! ### Section 3: Intermediate $1{:}2$-aspect-ratio smooth torus $\mathbb{R}^n / H$ -/

section IntermediateTorus
variable {k₁ k₂ : ℕ}
  (φ : Multiplicative (Fin k₂ → ℤ) →* Matrix.GeneralLinearGroup (Fin k₁) ℤ)

/-- `evenKleinSubgroup φ` acts freely on `KleinCover φ`. -/
instance instIsCancelSMulEvenKleinSubgroup :
    IsCancelSMul (evenKleinSubgroup φ) (KleinCover φ) where
  left_cancel' h _ _ eq := smul_left_cancel h eq
  right_cancel' h₁ h₂ z eq := Subtype.ext (IsCancelSMul.right_cancel' h₁.1 h₂.1 z eq)
/-- `evenKleinSubgroup φ` acts properly discontinuously on `KleinCover φ`. -/
instance instProperlyDiscontinuousSMulEvenKleinSubgroup :
    ProperlyDiscontinuousSMul (evenKleinSubgroup φ) (KleinCover φ) where
  finite_disjoint_inter_image hK hL :=
    (ProperlyDiscontinuousSMul.finite_disjoint_inter_image
      (Γ := KleinDeckGroup φ) (T := KleinCover φ) hK hL).preimage Subtype.val_injective.injOn

/-- The intermediate quotient manifold $\mathbb{R}^n / H$ of `KleinCover φ` by
`evenKleinSubgroup φ`. -/
@[expose] def KleinIntermediateTorus : Type :=
  MulAction.orbitRel.Quotient (evenKleinSubgroup φ) (KleinCover φ)
/-- Quotient topology on `KleinIntermediateTorus φ`. -/
instance instTopologicalSpaceKleinIntermediateTorus :
    TopologicalSpace (KleinIntermediateTorus φ) :=
  inferInstanceAs
    (TopologicalSpace (MulAction.orbitRel.Quotient (evenKleinSubgroup φ) (KleinCover φ)))
/-- `KleinIntermediateTorus φ` is Hausdorff. -/
instance instT2SpaceKleinIntermediateTorus : T2Space (KleinIntermediateTorus φ) :=
  inferInstanceAs (T2Space (MulAction.orbitRel.Quotient (evenKleinSubgroup φ) (KleinCover φ)))
/-- `KleinIntermediateTorus φ` is second countable. -/
instance instSecondCountableTopologyKleinIntermediateTorus :
    SecondCountableTopology (KleinIntermediateTorus φ) :=
  ContinuousConstSMul.secondCountableTopology (Γ := evenKleinSubgroup φ) (T := KleinCover φ)
/-- `KleinIntermediateTorus φ` is path connected. -/
instance instPathConnectedSpaceKleinIntermediateTorus :
    PathConnectedSpace (KleinIntermediateTorus φ) :=
  inferInstanceAs
    (PathConnectedSpace (MulAction.orbitRel.Quotient (evenKleinSubgroup φ) (KleinCover φ)))
/-- `KleinIntermediateTorus φ` is connected. -/
instance instConnectedSpaceKleinIntermediateTorus :
    ConnectedSpace (KleinIntermediateTorus φ) := inferInstance
/-- Charted space structure on `KleinIntermediateTorus φ`. -/
instance instChartedSpaceKleinIntermediateTorus :
    ChartedSpace (EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂))
      (KleinIntermediateTorus φ) :=
  inferInstanceAs
    (ChartedSpace (EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂))
      (MulAction.orbitRel.Quotient (evenKleinSubgroup φ) (KleinCover φ)))
/-- Smooth $C^n$ manifold structure on `KleinIntermediateTorus φ` via
`TauCeti.instIsManifoldQuotient`. -/
instance instIsManifoldKleinIntermediateTorus {n : ℕ∞ω} :
    IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) n
      (KleinIntermediateTorus φ) :=
  TauCeti.instIsManifoldQuotient
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)))
    (n := n) (G := evenKleinSubgroup φ) (M := KleinCover φ)
/-- Canonical orbit quotient map $\mathbb{R}^n / H \twoheadrightarrow \mathbb{R}^n / G$ from
`KleinIntermediateTorus φ` to `GeneralizedKleinBottle φ`. -/
def intermediateToKlein : KleinIntermediateTorus φ → GeneralizedKleinBottle φ :=
  TauCeti.MulAction.orbitRelQuotientLift
    (G := evenKleinSubgroup φ) (X := KleinCover φ)
    (fun w ↦ Quotient.mk (MulAction.orbitRel (KleinDeckGroup φ) (KleinCover φ)) w)
    (fun ⟨g, _⟩ _ ↦ Quotient.sound ⟨g, rfl⟩)
@[simp, grind =] theorem intermediateToKlein_mk_ofProd
    (p : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) :
    intermediateToKlein φ (Quotient.mk _ (ofProd φ p)) = quotientMk φ p := by
  unfold intermediateToKlein
  exact TauCeti.MulAction.orbitRelQuotientLift_mk
    (G := evenKleinSubgroup φ) (X := KleinCover φ) (ofProd φ p)

end IntermediateTorus

section EuclidToTorus
variable {k₁ k₂ : ℕ}

/-- Euclidean-to-torus $1{:}2$-aspect-ratio covering projection $(x, y) \mapsto ([x_i], [y_j/2])$.
-/
def euclidToTorus (p : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) :
    UnitAddTorus (Fin k₁ ⊕ Fin k₂) :=
  Sum.elim (fun i ↦ (p.1 i : UnitAddCircle)) (fun j ↦ ((p.2 j / 2 : ℝ) : UnitAddCircle))
theorem euclidToTorus_def (p : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) :
    euclidToTorus p = Sum.elim (fun i ↦ (p.1 i : UnitAddCircle))
      (fun j ↦ ((p.2 j / 2 : ℝ) : UnitAddCircle)) := by rfl
@[simp, grind =] theorem euclidToTorus_inl
    (p : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) (i : Fin k₁) :
    euclidToTorus p (Sum.inl i) = (p.1 i : UnitAddCircle) := by rfl
@[simp, grind =] theorem euclidToTorus_inr
    (p : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) (j : Fin k₂) :
    euclidToTorus p (Sum.inr j) = ((p.2 j / 2 : ℝ) : UnitAddCircle) := by rfl
@[simp, grind =] theorem euclidToTorus_zero :
    euclidToTorus (0 : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) = 0 := by
  ext s; rcases s with i | j <;> simp
@[simp, grind =] theorem euclidToTorus_add
    (p q : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) :
    euclidToTorus (p + q) = euclidToTorus p + euclidToTorus q := by
  ext s; rcases s with i | j <;> simp [add_div]
@[simp, grind =] theorem euclidToTorus_add_intVec_left (x : EuclideanSpace ℝ (Fin k₁))
    (y : EuclideanSpace ℝ (Fin k₂)) (lam : Fin k₁ → ℤ) :
    euclidToTorus (x + intVec lam, y) = euclidToTorus (x, y) := by
  ext s; rcases s with i | j; · simp
  rfl
theorem euclidToTorus_add_two_smul_intVec_right (x : EuclideanSpace ℝ (Fin k₁))
    (y : EuclideanSpace ℝ (Fin k₂)) (zeta : Fin k₂ → ℤ) :
    euclidToTorus (x, y + intVec (2 • zeta)) = euclidToTorus (x, y) := by
  ext s; rcases s with i | j; · rfl
  rw [euclidToTorus_inr, euclidToTorus_inr, PiLp.add_apply, intVec_apply]
  have hsplit : (y j + (((2 • zeta) j : ℤ) : ℝ)) / 2 = y j / 2 + (zeta j : ℝ) := by
    simp only [two_smul, Pi.add_apply, Int.cast_add]; ring
  rw [hsplit, unitAddCircle_coe_add_int]
/-- The $1{:}2$-aspect-ratio projection `euclidToTorus` is surjective. -/
theorem euclidToTorus_surjective : Function.Surjective (@euclidToTorus k₁ k₂) := fun z ↦ by
  obtain ⟨θ, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
  refine ⟨(WithLp.toLp 2 fun i ↦ θ (Sum.inl i), WithLp.toLp 2 fun j ↦ 2 * θ (Sum.inr j)), ?_⟩
  ext s; rcases s with i | j <;> simp
private def euclidProdToPiHalf (k₁ k₂ : ℕ) :
    (EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) ≃L[ℝ] (Fin k₁ ⊕ Fin k₂ → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p ↦ Sum.elim (fun i ↦ p.1 i) (fun j ↦ p.2 j / 2)
      map_add' := fun p q ↦ by ext s; rcases s with i | j <;> simp [add_div]
      map_smul' := fun c p ↦ by ext s; rcases s with i | j <;> simp [mul_div_assoc]
      invFun := fun w ↦
        (WithLp.toLp 2 fun i ↦ w (Sum.inl i), WithLp.toLp 2 fun j ↦ 2 * w (Sum.inr j))
      left_inv := fun p ↦ Prod.ext (by ext i; simp) (by ext j; simp [mul_div_cancel₀])
      right_inv := fun w ↦ by ext s; rcases s with i | j <;> simp }
private lemma euclidToTorus_eq_coe_euclidProdToPiHalf (p : EucProd k₁ k₂) :
    euclidToTorus p = fun s ↦ (euclidProdToPiHalf k₁ k₂ p s : UnitAddCircle) := by
  ext s; rcases s with i | j <;> simp [euclidProdToPiHalf]
private lemma isLocalDiffeomorph_pi_coe {ι : Type*} [Fintype ι] (n : ℕ∞ω) :
    IsLocalDiffeomorph 𝓘(ℝ, ι → ℝ) (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) n
      (fun w : ι → ℝ ↦ fun s ↦ (w s : UnitAddCircle)) := fun w ↦ by
  let Iπ := ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)
  let π : (ι → ℝ) → UnitAddTorus ι := fun u s ↦ (u s : UnitAddCircle)
  let z : UnitAddTorus ι := π w
  let c := TauCeti.extChartPartialDiffeomorph Iπ n z
  have hz_src : z ∈ c.source :=
    (TauCeti.mem_extChartPartialDiffeomorph_source Iπ n z).mpr BoundarylessManifold.isInteriorPoint
  have hcz_tgt : c z ∈ c.target := c.toPartialEquiv.map_source hz_src
  have hsymm_coe : ∀ u ∈ c.target, c.symm u = π u := fun u hu ↦ by
    have hu' : u ∈ (extChartAt Iπ z).target :=
      interior_subset (by rwa [TauCeti.extChartPartialDiffeomorph_target] at hu)
    rw [TauCeti.extChartAt_pi] at hu'
    change c.toPartialEquiv.symm u = _
    rw [TauCeti.extChartPartialDiffeomorph_symm_apply, TauCeti.extChartAt_pi]
    ext s; exact AddCircle.extChartAt_symm_apply (z s) (hu' s (Set.mem_univ s))
  have hcz_eq : π (c z) = z :=
    (hsymm_coe (c z) hcz_tgt).symm.trans (c.toPartialEquiv.left_inv hz_src)
  obtain ⟨m, hm⟩ := TauCeti.UnitAddTorus.coe_eq_coe_iff.mp hcz_eq.symm
  let shift : (ι → ℝ) ≃ₘ^n⟮𝓘(ℝ, ι → ℝ), 𝓘(ℝ, ι → ℝ)⟯ (ι → ℝ) :=
    { toFun := fun v ↦ v + fun s ↦ (m s : ℝ), invFun := fun v ↦ v - fun s ↦ (m s : ℝ)
      left_inv := fun v ↦ by simp, right_inv := fun v ↦ by simp
      contMDiff_toFun := contMDiff_iff_contDiff.mpr (contDiff_id.add contDiff_const)
      contMDiff_invFun := contMDiff_iff_contDiff.mpr (contDiff_id.sub contDiff_const) }
  have hshift_mem : shift w ∈ c.symm.source := by
    change w + (fun s ↦ (m s : ℝ)) ∈ c.target; rwa [← hm]
  have hc_at : IsLocalDiffeomorphAt 𝓘(ℝ, ι → ℝ) Iπ n π (shift w) :=
    TauCeti.isLocalDiffeomorphAt_of_eqOn (Φ := c.symm) hshift_mem fun u hu ↦ (hsymm_coe u hu).symm
  have hcomp_eq : (fun u : ι → ℝ ↦ fun s ↦ (u s : UnitAddCircle)) ∘ shift =
      fun u s ↦ (u s : UnitAddCircle) :=
    funext fun v ↦ funext fun s ↦ unitAddCircle_coe_add_int (v s) (m s)
  rw [← hcomp_eq]; exact (shift.isLocalDiffeomorph w).comp _ _ hc_at
/-- `euclidToTorus` is a $C^n$ local diffeomorphism for every $n \in \mathbb{N}_\infty^\omega$. -/
theorem isLocalDiffeomorph_euclidToTorus (n : ℕ∞ω) :
    IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂))
      (ModelWithCorners.pi fun _ : Fin k₁ ⊕ Fin k₂ ↦ 𝓘(ℝ)) n (@euclidToTorus k₁ k₂) := fun p ↦ by
  let eD : EucProd k₁ k₂ ≃ₘ^n⟮kleinModel k₁ k₂, 𝓘(ℝ, Fin k₁ ⊕ Fin k₂ → ℝ)⟯ (Fin k₁ ⊕ Fin k₂ → ℝ) :=
    { toEquiv := (euclidProdToPiHalf k₁ k₂).toEquiv
      contMDiff_toFun := (euclidProdToPiHalf k₁ k₂).contDiff.contMDiff
      contMDiff_invFun := (euclidProdToPiHalf k₁ k₂).symm.contDiff.contMDiff }
  have heq : (@euclidToTorus k₁ k₂) =
      (fun w : Fin k₁ ⊕ Fin k₂ → ℝ ↦ fun s ↦ (w s : UnitAddCircle)) ∘ eD :=
    funext euclidToTorus_eq_coe_euclidProdToPiHalf
  rw [heq]; exact (eD.isLocalDiffeomorph p).comp _ _ (isLocalDiffeomorph_pi_coe n _)
/-- `euclidToTorus` is $C^n$ smooth for every $n \in \mathbb{N}_\infty^\omega$. -/
theorem contMDiff_euclidToTorus (n : ℕ∞ω) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂))
      (ModelWithCorners.pi fun _ : Fin k₁ ⊕ Fin k₂ ↦ 𝓘(ℝ)) n (@euclidToTorus k₁ k₂) :=
  (isLocalDiffeomorph_euclidToTorus n).contMDiff
/-- `euclidToTorus` is continuous. -/
theorem continuous_euclidToTorus : Continuous (@euclidToTorus k₁ k₂) :=
  (contMDiff_euclidToTorus 0).continuous

/-- Coordinate fiber characterization of `euclidToTorus`: two Euclidean points have the same image
in `UnitAddTorus (Fin k₁ ⊕ Fin k₂)` iff they differ by `(λ, 2ζ)` for integer vectors `λ, ζ`. -/
theorem euclidToTorus_eq_iff_exists_intVec
    {p q : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)} :
    euclidToTorus p = euclidToTorus q ↔
      ∃ (lam : Fin k₁ → ℤ) (zeta : Fin k₂ → ℤ),
        q.1 = p.1 + intVec lam ∧ q.2 = p.2 + intVec (2 • zeta) := by
  rw [euclidToTorus_eq_coe_euclidProdToPiHalf p, euclidToTorus_eq_coe_euclidProdToPiHalf q,
    TauCeti.UnitAddTorus.coe_eq_coe_iff]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨fun i ↦ m (Sum.inl i), fun j ↦ m (Sum.inr j), ?_, ?_⟩
    · ext i; simpa [euclidProdToPiHalf] using congr_fun hm (Sum.inl i)
    · ext j
      have hj : q.2 j / 2 = p.2 j / 2 + (m (Sum.inr j) : ℝ) := by
        simpa [euclidProdToPiHalf] using congr_fun hm (Sum.inr j)
      rw [PiLp.add_apply, intVec_apply]; simp only [two_smul, Pi.add_apply, Int.cast_add]; linarith
  · rintro ⟨lam, zeta, hx, hy⟩
    refine ⟨Sum.elim lam zeta, funext fun s ↦ ?_⟩
    rcases s with i | j
    · simpa [euclidProdToPiHalf] using congrArg (fun v ↦ v i) hx
    · have hj := congrArg (fun v ↦ v j) hy
      rw [PiLp.add_apply, intVec_apply] at hj
      simp only [two_smul, Pi.add_apply, Int.cast_add] at hj
      change q.2 j / 2 = p.2 j / 2 + (zeta j : ℝ); linarith

/-- Under `∀ g, φ g ^ 2 = 1`, `euclidToTorus p = euclidToTorus q` iff `p` and `q` represent the
same `evenKleinSubgroup φ`-orbit in `KleinIntermediateTorus φ`. -/
theorem euclidToTorus_eq_iff
    (φ : Multiplicative (Fin k₂ → ℤ) →* Matrix.GeneralLinearGroup (Fin k₁) ℤ)
    (hφ : ∀ g, φ g ^ 2 = 1) {p q : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)} :
    euclidToTorus p = euclidToTorus q ↔
      (Quotient.mk _ (ofProd φ p) : KleinIntermediateTorus φ) = Quotient.mk _ (ofProd φ q) := by
  rw [euclidToTorus_eq_iff_exists_intVec, eq_comm, Quotient.eq, MulAction.orbitRel_apply,
    MulAction.mem_orbit_iff]
  rcases p with ⟨x₁, y₁⟩; rcases q with ⟨x₂, y₂⟩
  constructor
  · rintro ⟨lam, zeta, rfl, rfl⟩
    exact ⟨⟨deckMk φ lam (2 • zeta), deckMk_two_smul_mem_evenKleinSubgroup φ lam zeta⟩,
      deckMk_two_smul_smul_ofProd φ hφ lam zeta x₁ y₁⟩
  · rintro ⟨⟨g, hg⟩, hsmul⟩
    obtain ⟨lam, b, rfl⟩ := deckMk_surjective φ g
    obtain ⟨zeta, rfl⟩ := (deckMk_mem_evenKleinSubgroup_iff_exists_two_smul φ).mp hg
    have hp := congrArg (ofProd φ).symm
      ((deckMk_two_smul_smul_ofProd φ hφ lam zeta x₁ y₁).symm.trans hsmul)
    simp only [Equiv.symm_apply_apply, Prod.mk.injEq] at hp
    exact ⟨lam, zeta, hp.1.symm, hp.2.symm⟩
private def intermediateTorusToUnitAddTorusFun
    (φ : Multiplicative (Fin k₂ → ℤ) →* Matrix.GeneralLinearGroup (Fin k₁) ℤ)
    (hφ : ∀ g, φ g ^ 2 = 1) : KleinIntermediateTorus φ → UnitAddTorus (Fin k₁ ⊕ Fin k₂) :=
  TauCeti.MulAction.orbitRelQuotientLift
    (G := evenKleinSubgroup φ) (X := KleinCover φ) (fun w ↦ euclidToTorus ((ofProd φ).symm w))
    (fun ⟨g, hg⟩ w ↦ by
      obtain ⟨lam, b, rfl⟩ := deckMk_surjective φ g
      obtain ⟨zeta, rfl⟩ := (deckMk_mem_evenKleinSubgroup_iff_exists_two_smul φ).mp hg
      obtain ⟨⟨x, y⟩, rfl⟩ := (ofProd φ).surjective w
      change euclidToTorus ((ofProd φ).symm (deckMk φ lam (2 • zeta) • ofProd φ (x, y))) =
        euclidToTorus ((ofProd φ).symm (ofProd φ (x, y)))
      rw [deckMk_two_smul_smul_ofProd φ hφ, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        euclidToTorus_add_intVec_left, euclidToTorus_add_two_smul_intVec_right])
private lemma intermediateTorusToUnitAddTorusFun_mk_ofProd
    (φ : Multiplicative (Fin k₂ → ℤ) →* Matrix.GeneralLinearGroup (Fin k₁) ℤ)
    (hφ : ∀ g, φ g ^ 2 = 1) (p : EucProd k₁ k₂) :
    intermediateTorusToUnitAddTorusFun φ hφ (Quotient.mk _ (ofProd φ p)) = euclidToTorus p :=
  (TauCeti.MulAction.orbitRelQuotientLift_mk (G := evenKleinSubgroup φ) (X := KleinCover φ)
    (ofProd φ p)).trans (congrArg euclidToTorus ((ofProd φ).symm_apply_apply p))
private lemma intermediateTorusToUnitAddTorusFun_bijective
    (φ : Multiplicative (Fin k₂ → ℤ) →* Matrix.GeneralLinearGroup (Fin k₁) ℤ)
    (hφ : ∀ g, φ g ^ 2 = 1) : Function.Bijective (intermediateTorusToUnitAddTorusFun φ hφ) := by
  refine ⟨fun q₁ q₂ h ↦ ?_, fun z ↦ ?_⟩
  · induction q₁ using Quotient.inductionOn with | h w₁ =>
    induction q₂ using Quotient.inductionOn with | h w₂ =>
    obtain ⟨p₁, rfl⟩ := (ofProd φ).surjective w₁; obtain ⟨p₂, rfl⟩ := (ofProd φ).surjective w₂
    exact (euclidToTorus_eq_iff φ hφ).mp (by
      rwa [intermediateTorusToUnitAddTorusFun_mk_ofProd,
        intermediateTorusToUnitAddTorusFun_mk_ofProd] at h)
  · obtain ⟨p, rfl⟩ := euclidToTorus_surjective z
    exact ⟨Quotient.mk _ (ofProd φ p), intermediateTorusToUnitAddTorusFun_mk_ofProd φ hφ p⟩
private lemma isLocalDiffeomorph_intermediateTorusToUnitAddTorusFun
    (φ : Multiplicative (Fin k₂ → ℤ) →* Matrix.GeneralLinearGroup (Fin k₁) ℤ)
    (hφ : ∀ g, φ g ^ 2 = 1) (n : ℕ∞ω) :
    IsLocalDiffeomorph (kleinModel k₁ k₂) (torusModel k₁ k₂) n
      (intermediateTorusToUnitAddTorusFun φ hφ) := fun q ↦ by
  induction q using Quotient.inductionOn with | h w =>
  obtain ⟨p, rfl⟩ := (ofProd φ).surjective w
  let πH : EucProd k₁ k₂ → KleinIntermediateTorus φ := fun r ↦ Quotient.mk _ (ofProd φ r)
  have hπH : IsLocalDiffeomorphAt (kleinModel k₁ k₂) (kleinModel k₁ k₂) n πH p :=
    (isLocalDiffeomorph_ofProd φ n p).comp _ _ (TauCeti.isLocalDiffeomorph_quotientMk
      (I := kleinModel k₁ k₂) (n := n) (G := evenKleinSubgroup φ) (M := KleinCover φ) _)
  have hcomp : intermediateTorusToUnitAddTorusFun φ hφ ∘ πH = euclidToTorus :=
    funext (intermediateTorusToUnitAddTorusFun_mk_ofProd φ hφ)
  exact ((hcomp ▸ isLocalDiffeomorph_euclidToTorus n p :
    IsLocalDiffeomorphAt _ _ n (intermediateTorusToUnitAddTorusFun φ hφ ∘ πH) p)).of_comp_right hπH

/-- Explicit $C^\infty$ diffeomorphism between `KleinIntermediateTorus φ` and
`UnitAddTorus (Fin k₁ ⊕ Fin k₂)` when `∀ g, φ g ^ 2 = 1`. -/
def intermediateTorusDiffeomorphUnitAddTorus
    (φ : Multiplicative (Fin k₂ → ℤ) →* Matrix.GeneralLinearGroup (Fin k₁) ℤ)
    (hφ : ∀ g, φ g ^ 2 = 1) :
    KleinIntermediateTorus φ
      ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)),
        ModelWithCorners.pi fun _ : Fin k₁ ⊕ Fin k₂ ↦ 𝓘(ℝ)⟯
      UnitAddTorus (Fin k₁ ⊕ Fin k₂) :=
  (isLocalDiffeomorph_intermediateTorusToUnitAddTorusFun φ hφ ∞).diffeomorphOfBijective
    (intermediateTorusToUnitAddTorusFun_bijective φ hφ)
@[simp, grind =] theorem intermediateTorusDiffeomorphUnitAddTorus_mk_ofProd
    (φ : Multiplicative (Fin k₂ → ℤ) →* Matrix.GeneralLinearGroup (Fin k₁) ℤ)
    (hφ : ∀ g, φ g ^ 2 = 1) (p : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) :
    intermediateTorusDiffeomorphUnitAddTorus φ hφ (Quotient.mk _ (ofProd φ p)) =
      euclidToTorus p := by
  change (isLocalDiffeomorph_intermediateTorusToUnitAddTorusFun φ hφ ∞).diffeomorphOfBijective
      (intermediateTorusToUnitAddTorusFun_bijective φ hφ) (Quotient.mk _ (ofProd φ p)) = _
  rw [IsLocalDiffeomorph.coe_diffeomorphOfBijective]
  exact intermediateTorusToUnitAddTorusFun_mk_ofProd φ hφ p
@[simp, grind =] theorem intermediateTorusDiffeomorphUnitAddTorus_symm_euclidToTorus
    (φ : Multiplicative (Fin k₂ → ℤ) →* Matrix.GeneralLinearGroup (Fin k₁) ℤ)
    (hφ : ∀ g, φ g ^ 2 = 1) (p : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) :
    (intermediateTorusDiffeomorphUnitAddTorus φ hφ).symm (euclidToTorus p) =
      Quotient.mk _ (ofProd φ p) :=
  (intermediateTorusDiffeomorphUnitAddTorus φ hφ).injective (by simp)

/-- Specialization of `intermediateTorusDiffeomorphUnitAddTorus` to `diagonalKleinTwist B`. -/
def diagIntermediateTorusDiffeomorphUnitAddTorus (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) :
    KleinIntermediateTorus (diagonalKleinTwist B)
      ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)),
        ModelWithCorners.pi fun _ : Fin k₁ ⊕ Fin k₂ ↦ 𝓘(ℝ)⟯
      UnitAddTorus (Fin k₁ ⊕ Fin k₂) :=
  intermediateTorusDiffeomorphUnitAddTorus (diagonalKleinTwist B) (diagonalKleinTwist_sq B)
/-- `euclidToTorus` is a topological covering map. -/
theorem isCoveringMap_euclidToTorus : IsCoveringMap (@euclidToTorus k₁ k₂) := by
  let φ₀ : Multiplicative (Fin k₂ → ℤ) →* Matrix.GeneralLinearGroup (Fin k₁) ℤ := 1
  have hφ₀ : ∀ g, φ₀ g ^ 2 = 1 := fun _ ↦ by simp [φ₀]
  have hcovH : IsCoveringMap
      (Quotient.mk (MulAction.orbitRel (evenKleinSubgroup φ₀) (KleinCover φ₀)) :
        KleinCover φ₀ → KleinIntermediateTorus φ₀) :=
    (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
      (G := evenKleinSubgroup φ₀) (E := KleinCover φ₀)).isCoveringMap
  have hfac : (@euclidToTorus k₁ k₂) =
      (intermediateTorusDiffeomorphUnitAddTorus φ₀ hφ₀).toHomeomorph ∘
        (Quotient.mk (MulAction.orbitRel (evenKleinSubgroup φ₀) (KleinCover φ₀)) ∘
          (ofProdDiffeomorph φ₀ ∞).toHomeomorph) :=
    funext fun p ↦ (intermediateTorusDiffeomorphUnitAddTorus_mk_ofProd φ₀ hφ₀ p).symm
  rw [hfac]
  exact (hcovH.comp_homeomorph (ofProdDiffeomorph φ₀ ∞).toHomeomorph).homeomorph_comp
    (intermediateTorusDiffeomorphUnitAddTorus φ₀ hφ₀).toHomeomorph

end EuclidToTorus

/-! ### Section 4: Induced $(\mathbb{Z}/2\mathbb{Z})^{k_2}$ action and two-stage factorization -/

section HalfShift
variable {k₁ k₂ : ℕ}

private lemma mod_two_group_mul_self (β : Multiplicative (Fin k₂ → ZMod 2)) : β * β = 1 := by
  ext j; exact CharTwo.add_self_eq_zero (Multiplicative.toAdd β j)
private lemma mod_two_group_inv_eq_self (β : Multiplicative (Fin k₂ → ZMod 2)) : β⁻¹ = β :=
  inv_eq_of_mul_eq_one_right (mod_two_group_mul_self β)

/-- Half-integer translation part `(0, β / 2)` of the $(\mathbb{Z}/2\mathbb{Z})^{k_2}$ affine
action on `UnitAddTorus (Fin k₁ ⊕ Fin k₂)`. -/
def kleinTorusHalfShift (β : Multiplicative (Fin k₂ → ZMod 2)) : Fin k₁ ⊕ Fin k₂ → ℝ :=
  Sum.elim (0 : Fin k₁ → ℝ) fun j ↦ ((Multiplicative.toAdd β j).val : ℝ) / 2
theorem kleinTorusHalfShift_def (β : Multiplicative (Fin k₂ → ZMod 2)) :
    kleinTorusHalfShift (k₁ := k₁) β =
      Sum.elim (0 : Fin k₁ → ℝ) fun j ↦ ((Multiplicative.toAdd β j).val : ℝ) / 2 := by rfl
@[simp, grind =] theorem kleinTorusHalfShift_inl (β : Multiplicative (Fin k₂ → ZMod 2))
    (i : Fin k₁) : kleinTorusHalfShift (k₁ := k₁) β (Sum.inl i) = 0 := by rfl
@[simp, grind =] theorem kleinTorusHalfShift_inr (β : Multiplicative (Fin k₂ → ZMod 2))
    (j : Fin k₂) :
    kleinTorusHalfShift (k₁ := k₁) β (Sum.inr j) =
      ((Multiplicative.toAdd β j).val : ℝ) / 2 := by rfl
@[simp, grind =] theorem kleinTorusHalfShift_one :
    kleinTorusHalfShift (k₁ := k₁) (1 : Multiplicative (Fin k₂ → ZMod 2)) = 0 := by
  ext s; rcases s with i | j; · simp
  have hz : Multiplicative.toAdd (1 : Multiplicative (Fin k₂ → ZMod 2)) j = 0 := rfl; simp [hz]

private lemma coe_toCircle_unitAddCircle (r : ℝ) :
    (AddCircle.toCircle (r : UnitAddCircle) : ℂ) = Complex.exp (2 * Real.pi * Complex.I * r) := by
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]; congr 1; push_cast; ring
private lemma coe_toCircle_half_unitAddCircle (r : ℝ) :
    (AddCircle.toCircle (((r / 2 : ℝ) : UnitAddCircle)) : ℂ) =
      Complex.exp (Real.pi * Complex.I * r) := by
  rw [coe_toCircle_unitAddCircle]; congr 1; push_cast; ring
/-- Multiplicative complex-exponential evaluation of toroidal coordinates of `euclidToTorus p`. -/
theorem coe_toCircle_euclidToTorus_inl
    (p : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) (i : Fin k₁) :
    (AddCircle.toCircle (euclidToTorus p (Sum.inl i)) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * p.1 i) :=
  coe_toCircle_unitAddCircle (p.1 i)
/-- Multiplicative complex-exponential evaluation of Klein coordinates of `euclidToTorus p`. -/
theorem coe_toCircle_euclidToTorus_inr
    (p : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) (j : Fin k₂) :
    (AddCircle.toCircle (euclidToTorus p (Sum.inr j)) : ℂ) =
      Complex.exp (Real.pi * Complex.I * p.2 j) :=
  coe_toCircle_half_unitAddCircle (p.2 j)
/-- Multivariate Fourier mode evaluation on `euclidToTorus (x, y)` in Euclidean coordinates:
$e^{2\pi i \lambda \cdot x + \pi i \zeta \cdot y}$. -/
theorem mFourier_euclidToTorus (lam : Fin k₁ → ℤ) (zeta : Fin k₂ → ℤ)
    (x : EuclideanSpace ℝ (Fin k₁)) (y : EuclideanSpace ℝ (Fin k₂)) :
    UnitAddTorus.mFourier (Sum.elim lam zeta) (euclidToTorus (x, y)) =
      Complex.exp (2 * Real.pi * Complex.I * (∑ i : Fin k₁, (lam i : ℂ) * x i) +
        Real.pi * Complex.I * (∑ j : Fin k₂, (zeta j : ℂ) * y j)) := by
  rw [euclidToTorus_eq_coe_euclidProdToPiHalf (x, y), TauCeti.UnitAddTorus.mFourier_coe_apply]
  congr 1; rw [Fintype.sum_sum_type, mul_add]; congr 1
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hinr : euclidProdToPiHalf k₁ k₂ (x, y) (Sum.inr j) = y j / 2 := rfl
  rw [Sum.elim_inr, hinr, Complex.ofReal_div, Complex.ofReal_ofNat]; ring

end HalfShift

section TorusActionAndCover
variable {k₁ k₂ : ℕ}
  (φ : Multiplicative (Fin k₂ → ℤ) →* Matrix.GeneralLinearGroup (Fin k₁) ℤ)

/-- Block-diagonal linear part $\beta \mapsto \varphi(\beta) \oplus I_{k_2}$ in
`Matrix.GeneralLinearGroup (Fin k₁ ⊕ Fin k₂) ℤ` of the $(\mathbb{Z}/2\mathbb{Z})^{k_2}$ torus
action. -/
def kleinTorusMatrixHom (hφ : ∀ g, φ g ^ 2 = 1) :
    Multiplicative (Fin k₂ → ZMod 2) →* Matrix.GeneralLinearGroup (Fin k₁ ⊕ Fin k₂) ℤ where
  toFun β :=
    { val := Matrix.fromBlocks (modTwoKleinTwist φ hφ β).1 0 0 1
      inv := Matrix.fromBlocks (modTwoKleinTwist φ hφ β⁻¹).1 0 0 1
      val_inv := by
        have hm : (modTwoKleinTwist φ hφ β).1 * (modTwoKleinTwist φ hφ β⁻¹).1 = 1 := by
          rw [map_inv, ← Units.val_mul, mul_inv_cancel, Units.val_one]
        rw [Matrix.fromBlocks_multiply, hm]; simp [Matrix.fromBlocks_one]
      inv_val := by
        have hm : (modTwoKleinTwist φ hφ β⁻¹).1 * (modTwoKleinTwist φ hφ β).1 = 1 := by
          rw [map_inv, ← Units.val_mul, inv_mul_cancel, Units.val_one]
        rw [Matrix.fromBlocks_multiply, hm]; simp [Matrix.fromBlocks_one] }
  map_one' := Units.ext (by simp [Matrix.fromBlocks_one])
  map_mul' β₁ β₂ := Units.ext (by simp [Matrix.fromBlocks_multiply])
theorem kleinTorusMatrixHom_def (hφ : ∀ g, φ g ^ 2 = 1) (β : Multiplicative (Fin k₂ → ZMod 2)) :
    (kleinTorusMatrixHom φ hφ β).1 = Matrix.fromBlocks (modTwoKleinTwist φ hφ β).1 0 0 1 := by rfl
@[simp, grind =] theorem val_kleinTorusMatrixHom (hφ : ∀ g, φ g ^ 2 = 1)
    (β : Multiplicative (Fin k₂ → ZMod 2)) :
    (kleinTorusMatrixHom φ hφ β : Matrix (Fin k₁ ⊕ Fin k₂) (Fin k₁ ⊕ Fin k₂) ℤ) =
      Matrix.fromBlocks (modTwoKleinTwist φ hφ β).1 0 0 1 := by rfl
@[simp, grind =] theorem kleinTorusMatrixHom_sq (hφ : ∀ g, φ g ^ 2 = 1)
    (β : Multiplicative (Fin k₂ → ZMod 2)) : kleinTorusMatrixHom φ hφ β ^ 2 = 1 := by
  apply Units.ext; rw [sq, Units.val_mul, val_kleinTorusMatrixHom, Matrix.fromBlocks_multiply]
  have hsq : (modTwoKleinTwist φ hφ β).1 * (modTwoKleinTwist φ hφ β).1 = 1 := by
    rw [← Units.val_mul, ← sq, modTwoKleinTwist_sq, Units.val_one]
  simp [hsq]
@[simp, grind =] theorem kleinTorusMatrixHom_inv (hφ : ∀ g, φ g ^ 2 = 1)
    (β : Multiplicative (Fin k₂ → ZMod 2)) :
    (kleinTorusMatrixHom φ hφ β)⁻¹ = kleinTorusMatrixHom φ hφ β :=
  inv_eq_of_mul_eq_one_right (by simpa [sq] using kleinTorusMatrixHom_sq φ hφ β)
theorem transpose_kleinTorusMatrixHom_mulVec_sumElim (hφ : ∀ g, φ g ^ 2 = 1)
    (β : Multiplicative (Fin k₂ → ZMod 2)) (lam : Fin k₁ → ℤ) (zeta : Fin k₂ → ℤ) :
    (kleinTorusMatrixHom φ hφ β).1ᵀ.mulVec (Sum.elim lam zeta) =
      Sum.elim ((modTwoKleinTwist φ hφ β).1ᵀ.mulVec lam) zeta := by
  rw [val_kleinTorusMatrixHom, Matrix.fromBlocks_transpose, Matrix.fromBlocks_mulVec]; simp
theorem mulVec_kleinTorusMatrixHom_kleinTorusHalfShift (hφ : ∀ g, φ g ^ 2 = 1)
    (β₁ β₂ : Multiplicative (Fin k₂ → ZMod 2)) :
    ((kleinTorusMatrixHom φ hφ β₁).1.map (Int.cast : ℤ → ℝ)).mulVec (kleinTorusHalfShift β₂) =
      kleinTorusHalfShift β₂ := by
  ext s; rcases s with i | j
  · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
/-- Modulo-1 1-cocycle law for `(kleinTorusMatrixHom φ hφ, kleinTorusHalfShift)` matching
`EquivariantProjection.torusAffineAction`. -/
theorem kleinTorusHalfShift_cocycle (hφ : ∀ g, φ g ^ 2 = 1)
    (β₁ β₂ : Multiplicative (Fin k₂ → ZMod 2)) :
    ∃ m : Fin k₁ ⊕ Fin k₂ → ℤ, ∀ s : Fin k₁ ⊕ Fin k₂,
      kleinTorusHalfShift (k₁ := k₁) (β₁ * β₂) s =
        ((((kleinTorusMatrixHom φ hφ β₁).1.map Int.cast).mulVec
            (kleinTorusHalfShift β₂) s + kleinTorusHalfShift β₁ s) + (m s : ℝ)) := by
  refine ⟨Sum.elim 0 fun j ↦
      if Multiplicative.toAdd β₁ j = 1 ∧ Multiplicative.toAdd β₂ j = 1 then -1 else 0, fun s ↦ ?_⟩
  rw [congr_fun (mulVec_kleinTorusMatrixHom_kleinTorusHalfShift φ hφ β₁ β₂) s]
  rcases s with i | j; · simp
  simp only [kleinTorusHalfShift_inr, toAdd_mul, Pi.add_apply, Sum.elim_inr]
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  rcases zmod_two_cases (Multiplicative.toAdd β₁ j) with h₁ | h₁ <;>
    rcases zmod_two_cases (Multiplicative.toAdd β₂ j) with h₂ | h₂
  · simp [h₁, h₂]
  · simp [h₁, h₂, h01]
  · simp [h₁, h₂, h01]
  · have hval1 : (1 : ZMod 2).val = 1 := rfl
    have h11 : (1 + 1 : ZMod 2) = 0 := by decide
    simp only [h₁, h₂, and_self, ↓reduceIte, h11, ZMod.val_zero, Nat.cast_zero, zero_div,
      hval1, Nat.cast_one, Int.cast_neg, Int.cast_one]; norm_num

/-- Induced $(\mathbb{Z}/2\mathbb{Z})^{k_2}$ affine homeomorphism action on `UnitAddTorus`. -/
def kleinTorusAction (hφ : ∀ g, φ g ^ 2 = 1) (β : Multiplicative (Fin k₂ → ZMod 2)) :
    UnitAddTorus (Fin k₁ ⊕ Fin k₂) ≃ₜ UnitAddTorus (Fin k₁ ⊕ Fin k₂) :=
  EquivariantProjection.torusAffineAction (kleinTorusMatrixHom φ hφ) kleinTorusHalfShift β
theorem kleinTorusAction_def (hφ : ∀ g, φ g ^ 2 = 1) (β : Multiplicative (Fin k₂ → ZMod 2)) :
    kleinTorusAction φ hφ β =
      EquivariantProjection.torusAffineAction (kleinTorusMatrixHom φ hφ) kleinTorusHalfShift β :=
  by rfl
@[simp, grind =] theorem kleinTorusAction_one (hφ : ∀ g, φ g ^ 2 = 1) :
    kleinTorusAction φ hφ 1 = Homeomorph.refl (UnitAddTorus (Fin k₁ ⊕ Fin k₂)) :=
  EquivariantProjection.torusAffineAction_one (kleinTorusMatrixHom φ hφ) kleinTorusHalfShift
    (kleinTorusHalfShift_cocycle φ hφ)
/-- Group action composition law for `kleinTorusAction`. -/
theorem kleinTorusAction_mul (hφ : ∀ g, φ g ^ 2 = 1) (β₁ β₂ : Multiplicative (Fin k₂ → ZMod 2)) :
    kleinTorusAction φ hφ (β₁ * β₂) =
      (kleinTorusAction φ hφ β₂).trans (kleinTorusAction φ hφ β₁) :=
  EquivariantProjection.torusAffineAction_mul (kleinTorusMatrixHom φ hφ) kleinTorusHalfShift
    (kleinTorusHalfShift_cocycle φ hφ) β₁ β₂
@[simp, grind =] theorem kleinTorusAction_mul_apply (hφ : ∀ g, φ g ^ 2 = 1)
    (β₁ β₂ : Multiplicative (Fin k₂ → ZMod 2)) (z : UnitAddTorus (Fin k₁ ⊕ Fin k₂)) :
    kleinTorusAction φ hφ (β₁ * β₂) z =
      kleinTorusAction φ hφ β₁ (kleinTorusAction φ hφ β₂ z) :=
  EquivariantProjection.torusAffineAction_mul_apply (kleinTorusMatrixHom φ hφ) kleinTorusHalfShift
    (kleinTorusHalfShift_cocycle φ hφ) β₁ β₂ z
@[simp, grind =] theorem kleinTorusAction_self_apply (hφ : ∀ g, φ g ^ 2 = 1)
    (β : Multiplicative (Fin k₂ → ZMod 2)) (z : UnitAddTorus (Fin k₁ ⊕ Fin k₂)) :
    kleinTorusAction φ hφ β (kleinTorusAction φ hφ β z) = z := by
  rw [← kleinTorusAction_mul_apply, mod_two_group_mul_self, kleinTorusAction_one]; rfl
@[simp, grind =] theorem kleinTorusAction_symm (hφ : ∀ g, φ g ^ 2 = 1)
    (β : Multiplicative (Fin k₂ → ZMod 2)) :
    (kleinTorusAction φ hφ β).symm = kleinTorusAction φ hφ β := by
  ext z : 1; exact (kleinTorusAction φ hφ β).injective
    (by rw [Homeomorph.apply_symm_apply, kleinTorusAction_self_apply])
@[simp, grind =] theorem kleinTorusAction_apply_inl (hφ : ∀ g, φ g ^ 2 = 1)
    (β : Multiplicative (Fin k₂ → ZMod 2)) (z : UnitAddTorus (Fin k₁ ⊕ Fin k₂)) (i : Fin k₁) :
    kleinTorusAction φ hφ β z (Sum.inl i) =
      ∑ i' : Fin k₁, (modTwoKleinTwist φ hφ β).1 i i' • z (Sum.inl i') := by
  simp [kleinTorusAction_def, Fintype.sum_sum_type]
@[simp, grind =] theorem kleinTorusAction_apply_inr (hφ : ∀ g, φ g ^ 2 = 1)
    (β : Multiplicative (Fin k₂ → ZMod 2)) (z : UnitAddTorus (Fin k₁ ⊕ Fin k₂)) (j : Fin k₂) :
    kleinTorusAction φ hφ β z (Sum.inr j) =
      z (Sum.inr j) + ((((Multiplicative.toAdd β j).val : ℝ) / 2 : ℝ) : UnitAddCircle) := by
  simp [kleinTorusAction_def, Fintype.sum_sum_type, Matrix.one_apply]
/-- `kleinTorusAction` intertwines `euclidToTorus` with the Euclidean Klein deck action. -/
@[simp] theorem kleinTorusAction_ofAdd_euclidToTorus (hφ : ∀ g, φ g ^ 2 = 1) (b : Fin k₂ → ℤ)
    (x : EuclideanSpace ℝ (Fin k₁)) (y : EuclideanSpace ℝ (Fin k₂)) :
    kleinTorusAction φ hφ (Multiplicative.ofAdd fun j ↦ (b j : ZMod 2)) (euclidToTorus (x, y)) =
      euclidToTorus (glIntAction (φ (Multiplicative.ofAdd b)) x, y + intVec b) := by
  ext s; rcases s with i | j
  · rw [kleinTorusAction_apply_inl, modTwoKleinTwist_ofAdd_intCast, euclidToTorus_inl,
      glIntAction_apply]
    simp only [euclidToTorus_inl, ← zsmul_eq_mul, QuotientAddGroup.mk_sum, AddCircle.coe_zsmul]
  · rw [kleinTorusAction_apply_inr, euclidToTorus_inr, euclidToTorus_inr, PiLp.add_apply,
      intVec_apply, toAdd_ofAdd]
    have hdvd : (2 : ℤ) ∣ b j - ((b j : ZMod 2).val : ℤ) := by
      have hz : ((b j - ((b j : ZMod 2).val : ℤ) : ℤ) : ZMod 2) = 0 := by simp
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (b j - ((b j : ZMod 2).val : ℤ)) 2).mp hz
    obtain ⟨m, hm⟩ := hdvd
    have hsum : (y j + (b j : ℝ)) / 2 = (y j / 2 + ((b j : ZMod 2).val : ℝ) / 2) + (m : ℝ) := by
      have hmR : (b j : ℝ) - ((b j : ZMod 2).val : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hm
      linarith
    rw [hsum, unitAddCircle_coe_add_int, AddCircle.coe_add]
/-- Intertwining of `kleinTorusAction` along `deckModTwoHom φ` with `KleinDeckGroup φ`. -/
theorem kleinTorusAction_deckModTwoHom_euclidToTorus (hφ : ∀ g, φ g ^ 2 = 1)
    (g : KleinDeckGroup φ) (w : KleinCover φ) :
    kleinTorusAction φ hφ (deckModTwoHom φ g) (euclidToTorus ((ofProd φ).symm w)) =
      euclidToTorus ((ofProd φ).symm (g • w)) := by
  obtain ⟨a, b, rfl⟩ := deckMk_surjective φ g; obtain ⟨⟨x, y⟩, rfl⟩ := (ofProd φ).surjective w
  rw [deckModTwoHom_deckMk, deckMk_smul_ofProd, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    kleinTorusAction_ofAdd_euclidToTorus, euclidToTorus_add_intVec_left]
/-- Intrinsic multiplicative `Circle` formula for toroidal coordinates of `kleinTorusAction`. -/
theorem toCircle_kleinTorusAction_inl (hφ : ∀ g, φ g ^ 2 = 1)
    (β : Multiplicative (Fin k₂ → ZMod 2)) (z : UnitAddTorus (Fin k₁ ⊕ Fin k₂)) (i : Fin k₁) :
    AddCircle.toCircle (kleinTorusAction φ hφ β z (Sum.inl i)) =
      ∏ i' : Fin k₁, AddCircle.toCircle (z (Sum.inl i')) ^ (modTwoKleinTwist φ hφ β).1 i i' := by
  rw [kleinTorusAction_apply_inl]
  let toCircleHom : Multiplicative UnitAddCircle →* Circle :=
    { toFun := fun u ↦ AddCircle.toCircle (Multiplicative.toAdd u)
      map_one' := AddCircle.toCircle_zero, map_mul' := fun _ _ ↦ AddCircle.toCircle_add _ _ }
  have hsum : AddCircle.toCircle (∑ i' : Fin k₁,
      (modTwoKleinTwist φ hφ β).1 i i' • z (Sum.inl i')) = toCircleHom (∏ i' : Fin k₁,
        Multiplicative.ofAdd ((modTwoKleinTwist φ hφ β).1 i i' • z (Sum.inl i'))) := by
    rw [← ofAdd_sum]; rfl
  rw [hsum, map_prod]; exact Finset.prod_congr rfl fun _ _ ↦ AddCircle.toCircle_zsmul _ _
/-- Intrinsic complex-circle formula for Klein coordinates of `kleinTorusAction φ hφ β z`. -/
theorem coe_toCircle_kleinTorusAction_inr (hφ : ∀ g, φ g ^ 2 = 1)
    (β : Multiplicative (Fin k₂ → ZMod 2)) (z : UnitAddTorus (Fin k₁ ⊕ Fin k₂)) (j : Fin k₂) :
    (AddCircle.toCircle (kleinTorusAction φ hφ β z (Sum.inr j)) : ℂ) =
      (-1 : ℂ) ^ (Multiplicative.toAdd β j).val * (AddCircle.toCircle (z (Sum.inr j)) : ℂ) := by
  rw [kleinTorusAction_apply_inr, AddCircle.toCircle_add, Circle.coe_mul,
    coe_toCircle_half_unitAddCircle, mul_comm]
  congr 1; rcases zmod_two_cases (Multiplicative.toAdd β j) with h0 | h1
  · simp [h0]
  · have hval1 : (1 : ZMod 2).val = 1 := rfl
    rw [h1, hval1, pow_one, Nat.cast_one, Complex.ofReal_one, mul_one, Complex.exp_pi_mul_I]
/-- Multiplicative complex-exponential toroidal formula on `euclidToTorus (x, y)`. -/
theorem coe_toCircle_kleinTorusAction_euclidToTorus_inl (hφ : ∀ g, φ g ^ 2 = 1)
    (β : Multiplicative (Fin k₂ → ZMod 2))
    (x : EuclideanSpace ℝ (Fin k₁)) (y : EuclideanSpace ℝ (Fin k₂)) (i : Fin k₁) :
    (AddCircle.toCircle (kleinTorusAction φ hφ β (euclidToTorus (x, y)) (Sum.inl i)) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * glIntAction (modTwoKleinTwist φ hφ β) x i) := by
  let b : Fin k₂ → ℤ := fun j ↦ ((Multiplicative.toAdd β j).val : ℤ)
  have hβ : β = Multiplicative.ofAdd fun j ↦ (b j : ZMod 2) := by ext j; simp [b]
  conv_lhs => rw [hβ]
  rw [kleinTorusAction_ofAdd_euclidToTorus, euclidToTorus_inl, coe_toCircle_unitAddCircle,
    ← modTwoKleinTwist_ofAdd_intCast φ hφ b, ← hβ]
/-- Multiplicative complex-exponential Klein formula on `euclidToTorus (x, y)`. -/
theorem coe_toCircle_kleinTorusAction_euclidToTorus_inr (hφ : ∀ g, φ g ^ 2 = 1)
    (β : Multiplicative (Fin k₂ → ZMod 2))
    (x : EuclideanSpace ℝ (Fin k₁)) (y : EuclideanSpace ℝ (Fin k₂)) (j : Fin k₂) :
    (AddCircle.toCircle (kleinTorusAction φ hφ β (euclidToTorus (x, y)) (Sum.inr j)) : ℂ) =
      Complex.exp (Real.pi * Complex.I * (y j + (Multiplicative.toAdd β j).val)) := by
  let b : Fin k₂ → ℤ := fun m ↦ ((Multiplicative.toAdd β m).val : ℤ)
  have hβ : β = Multiplicative.ofAdd fun m ↦ (b m : ZMod 2) := by ext m; simp [b]
  conv_lhs => rw [hβ]
  rw [kleinTorusAction_ofAdd_euclidToTorus, euclidToTorus_inr, coe_toCircle_half_unitAddCircle,
    PiLp.add_apply, intVec_apply]
  dsimp only [b]; push_cast; rfl
/-- Every `kleinTorusAction φ hφ β` is $C^n$ smooth on `UnitAddTorus (Fin k₁ ⊕ Fin k₂)`. -/
theorem contMDiff_kleinTorusAction (hφ : ∀ g, φ g ^ 2 = 1) (n : ℕ∞ω)
    (β : Multiplicative (Fin k₂ → ZMod 2)) :
    ContMDiff (ModelWithCorners.pi fun _ : Fin k₁ ⊕ Fin k₂ ↦ 𝓘(ℝ))
      (ModelWithCorners.pi fun _ : Fin k₁ ⊕ Fin k₂ ↦ 𝓘(ℝ)) n (kleinTorusAction φ hφ β) := by
  refine contMDiff_pi_iff.2 fun s ↦ ?_
  have hfn : (fun z : UnitAddTorus (Fin k₁ ⊕ Fin k₂) ↦ kleinTorusAction φ hφ β z s) =
      fun z ↦ (∑ s' : Fin k₁ ⊕ Fin k₂, (kleinTorusMatrixHom φ hφ β).1 s s' • z s') +
        (kleinTorusHalfShift β s : UnitAddCircle) := by ext z; simp [kleinTorusAction_def]
  rw [hfn]; exact (ContMDiff.sum fun _ _ ↦
    (TauCeti.contMDiff_zsmul (I := 𝓘(ℝ)) _).comp contMDiff_apply).add contMDiff_const
/-- Bundled $C^n$ diffeomorphism action of `β : Multiplicative (Fin k₂ → ZMod 2)`. -/
def kleinTorusDiffeomorph (hφ : ∀ g, φ g ^ 2 = 1) (n : ℕ∞ω)
    (β : Multiplicative (Fin k₂ → ZMod 2)) :
    UnitAddTorus (Fin k₁ ⊕ Fin k₂)
      ≃ₘ^n⟮ModelWithCorners.pi fun _ : Fin k₁ ⊕ Fin k₂ ↦ 𝓘(ℝ),
        ModelWithCorners.pi fun _ : Fin k₁ ⊕ Fin k₂ ↦ 𝓘(ℝ)⟯
      UnitAddTorus (Fin k₁ ⊕ Fin k₂) where
  toEquiv := (kleinTorusAction φ hφ β).toEquiv
  contMDiff_toFun := contMDiff_kleinTorusAction φ hφ n β
  contMDiff_invFun := by
    change ContMDiff _ _ n (kleinTorusAction φ hφ β).symm
    rw [kleinTorusAction_symm]; exact contMDiff_kleinTorusAction φ hφ n β
@[simp] theorem coe_kleinTorusDiffeomorph (hφ : ∀ g, φ g ^ 2 = 1) (n : ℕ∞ω)
    (β : Multiplicative (Fin k₂ → ZMod 2)) :
    ⇑(kleinTorusDiffeomorph φ hφ n β) = kleinTorusAction φ hφ β := by rfl
@[simp] theorem kleinTorusDiffeomorph_symm (hφ : ∀ g, φ g ^ 2 = 1) (n : ℕ∞ω)
    (β : Multiplicative (Fin k₂ → ZMod 2)) :
    (kleinTorusDiffeomorph φ hφ n β).symm = kleinTorusDiffeomorph φ hφ n β :=
  Diffeomorph.ext fun z ↦ congr_arg (· z) (kleinTorusAction_symm φ hφ β)
/-- Jacobian of `kleinTorusAction φ hφ β` at `z : UnitAddTorus (Fin k₁ ⊕ Fin k₂)`: its manifold
differential multiplies tangent vectors by `kleinTorusMatrixHom φ hφ β = φ(β) ⊕ I_{k₂}`. -/
@[simp, grind =] theorem mfderiv_kleinTorusAction_apply (hφ : ∀ g, φ g ^ 2 = 1)
    (β : Multiplicative (Fin k₂ → ZMod 2)) (z : UnitAddTorus (Fin k₁ ⊕ Fin k₂))
    (v : Fin k₁ ⊕ Fin k₂ → ℝ) :
    mfderiv (ModelWithCorners.pi fun _ : Fin k₁ ⊕ Fin k₂ ↦ 𝓘(ℝ))
        (ModelWithCorners.pi fun _ : Fin k₁ ⊕ Fin k₂ ↦ 𝓘(ℝ)) (kleinTorusAction φ hφ β) z v =
      ((kleinTorusMatrixHom φ hφ β).1.map (Int.cast : ℤ → ℝ)).mulVec v := by
  obtain ⟨θ, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
  let A := kleinTorusMatrixHom φ hφ β
  let b := kleinTorusHalfShift (k₁ := k₁) β
  let L := LinearMap.toContinuousLinearMap
    (Matrix.toLin' ((A : Matrix (Fin k₁ ⊕ Fin k₂) (Fin k₁ ⊕ Fin k₂) ℤ).map ((↑) : ℤ → ℝ)))
  let π : (Fin k₁ ⊕ Fin k₂ → ℝ) → UnitAddTorus (Fin k₁ ⊕ Fin k₂) :=
    fun t s ↦ (t s : UnitAddCircle)
  have hinter : (kleinTorusAction φ hφ β : _ → _) ∘ π = π ∘ fun t ↦ L t + b := by
    ext t s; rw [Function.comp_apply, kleinTorusAction_def,
      EquivariantProjection.torusAffineAction_coe]; rfl
  have hcomp : HasMFDerivAt 𝓘(ℝ, Fin k₁ ⊕ Fin k₂ → ℝ) (torusModel k₁ k₂)
      ((kleinTorusAction φ hφ β : _ → _) ∘ π) θ L := by
    rw [hinter]
    exact ((AddCircle.hasMFDerivAt_coe_pi 1 (L θ + b)).comp θ
      (L.hasFDerivAt.add_const b).hasMFDerivAt).congr_mfderiv (ContinuousLinearMap.id_comp L)
  have hd : MDifferentiableAt (torusModel k₁ k₂) (torusModel k₁ k₂)
      (kleinTorusAction φ hφ β) (π θ) :=
    (contMDiff_kleinTorusAction φ hφ 1 β (π θ)).mdifferentiableAt one_ne_zero
  have hchain := mfderiv_comp θ hd (AddCircle.hasMFDerivAt_coe_pi 1 θ).mdifferentiableAt
  rw [hcomp.mfderiv, (AddCircle.hasMFDerivAt_coe_pi 1 θ).mfderiv] at hchain
  exact (DFunLike.congr_fun hchain.symm v).trans (Matrix.toLin'_apply _ v)
/-- The $(\mathbb{Z}/2\mathbb{Z})^{k_2}$ action `kleinTorusAction φ hφ` is free. -/
@[simp] theorem kleinTorusAction_eq_self_iff (hφ : ∀ g, φ g ^ 2 = 1)
    {β : Multiplicative (Fin k₂ → ZMod 2)} {z : UnitAddTorus (Fin k₁ ⊕ Fin k₂)} :
    kleinTorusAction φ hφ β z = z ↔ β = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, kleinTorusAction_one]; rfl⟩
  ext j; have hj := congr_fun h (Sum.inr j)
  rw [kleinTorusAction_apply_inr, add_eq_left] at hj
  rcases zmod_two_cases (Multiplicative.toAdd β j) with h0 | h1; · exact h0
  exfalso; have hval1 : (1 : ZMod 2).val = 1 := rfl
  rw [h1, hval1, Nat.cast_one, AddCircle.coe_eq_zero_iff] at hj
  obtain ⟨m, hm⟩ := hj; rw [zsmul_one] at hm
  have hm2 : ((2 * m : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
  have hm2' : 2 * m = 1 := Int.cast_injective hm2; omega
private lemma kleinTorusAction_right_injective (hφ : ∀ g, φ g ^ 2 = 1)
    (z : UnitAddTorus (Fin k₁ ⊕ Fin k₂)) :
    Function.Injective fun β ↦ kleinTorusAction φ hφ β z := fun β₁ β₂ h ↦ by
  dsimp only at h
  have hfix : kleinTorusAction φ hφ (β₁⁻¹ * β₂) z = z := by
    rw [kleinTorusAction_mul_apply, ← h, mod_two_group_inv_eq_self, kleinTorusAction_self_apply]
  exact inv_mul_eq_one.mp ((kleinTorusAction_eq_self_iff φ hφ).mp hfix)

/-- Type synonym of `UnitAddTorus (Fin k₁ ⊕ Fin k₂)` carrying the free smooth covering action of
`Multiplicative (Fin k₂ → ZMod 2)` via `kleinTorusAction φ hφ`. -/
@[expose] def KleinTorusCover
    (_φ : Multiplicative (Fin k₂ → ℤ) →* Matrix.GeneralLinearGroup (Fin k₁) ℤ)
    (_hφ : ∀ g, _φ g ^ 2 = 1) : Type :=
  UnitAddTorus (Fin k₁ ⊕ Fin k₂)
/-- Product topology on `KleinTorusCover φ hφ`. -/
instance instTopologicalSpaceKleinTorusCover (hφ : ∀ g, φ g ^ 2 = 1) :
    TopologicalSpace (KleinTorusCover φ hφ) :=
  inferInstanceAs (TopologicalSpace (UnitAddTorus (Fin k₁ ⊕ Fin k₂)))
/-- `KleinTorusCover φ hφ` is Hausdorff. -/
instance instT2SpaceKleinTorusCover (hφ : ∀ g, φ g ^ 2 = 1) : T2Space (KleinTorusCover φ hφ) :=
  inferInstanceAs (T2Space (UnitAddTorus (Fin k₁ ⊕ Fin k₂)))
/-- `KleinTorusCover φ hφ` is compact. -/
instance instCompactSpaceKleinTorusCover (hφ : ∀ g, φ g ^ 2 = 1) :
    CompactSpace (KleinTorusCover φ hφ) :=
  inferInstanceAs (CompactSpace (UnitAddTorus (Fin k₁ ⊕ Fin k₂)))
/-- `KleinTorusCover φ hφ` is locally compact. -/
instance instLocallyCompactSpaceKleinTorusCover (hφ : ∀ g, φ g ^ 2 = 1) :
    LocallyCompactSpace (KleinTorusCover φ hφ) :=
  inferInstanceAs (LocallyCompactSpace (UnitAddTorus (Fin k₁ ⊕ Fin k₂)))
/-- `KleinTorusCover φ hφ` is second countable. -/
instance instSecondCountableTopologyKleinTorusCover (hφ : ∀ g, φ g ^ 2 = 1) :
    SecondCountableTopology (KleinTorusCover φ hφ) :=
  inferInstanceAs (SecondCountableTopology (UnitAddTorus (Fin k₁ ⊕ Fin k₂)))
/-- `KleinTorusCover φ hφ` is path connected. -/
instance instPathConnectedSpaceKleinTorusCover (hφ : ∀ g, φ g ^ 2 = 1) :
    PathConnectedSpace (KleinTorusCover φ hφ) :=
  inferInstanceAs (PathConnectedSpace (UnitAddTorus (Fin k₁ ⊕ Fin k₂)))
/-- Charted space structure on `KleinTorusCover φ hφ`. -/
instance instChartedSpaceKleinTorusCover (hφ : ∀ g, φ g ^ 2 = 1) :
    ChartedSpace (ModelPi fun _ : Fin k₁ ⊕ Fin k₂ ↦ ℝ) (KleinTorusCover φ hφ) :=
  inferInstanceAs
    (ChartedSpace (ModelPi fun _ : Fin k₁ ⊕ Fin k₂ ↦ ℝ) (UnitAddTorus (Fin k₁ ⊕ Fin k₂)))
/-- $C^n$ manifold structure on `KleinTorusCover φ hφ`. -/
instance instIsManifoldKleinTorusCover (hφ : ∀ g, φ g ^ 2 = 1) {n : ℕ∞ω} :
    IsManifold (ModelWithCorners.pi fun _ : Fin k₁ ⊕ Fin k₂ ↦ 𝓘(ℝ)) n (KleinTorusCover φ hφ) :=
  inferInstanceAs
    (IsManifold (ModelWithCorners.pi fun _ : Fin k₁ ⊕ Fin k₂ ↦ 𝓘(ℝ)) n
      (UnitAddTorus (Fin k₁ ⊕ Fin k₂)))

/-- Identification of `UnitAddTorus (Fin k₁ ⊕ Fin k₂)` with `KleinTorusCover φ hφ`. -/
def ofTorus (hφ : ∀ g, φ g ^ 2 = 1) :
    UnitAddTorus (Fin k₁ ⊕ Fin k₂) ≃ KleinTorusCover φ hφ := Equiv.refl _
theorem ofTorus_def (hφ : ∀ g, φ g ^ 2 = 1) :
    ofTorus φ hφ = Equiv.refl (UnitAddTorus (Fin k₁ ⊕ Fin k₂)) := by rfl
/-- Identification of `UnitAddTorus (Fin k₁ ⊕ Fin k₂)` with `KleinTorusCover φ hφ` as a $C^n$
diffeomorphism. -/
def ofTorusDiffeomorph (hφ : ∀ g, φ g ^ 2 = 1) (n : ℕ∞ω) :
    UnitAddTorus (Fin k₁ ⊕ Fin k₂)
      ≃ₘ^n⟮ModelWithCorners.pi fun _ : Fin k₁ ⊕ Fin k₂ ↦ 𝓘(ℝ),
        ModelWithCorners.pi fun _ : Fin k₁ ⊕ Fin k₂ ↦ 𝓘(ℝ)⟯
      KleinTorusCover φ hφ where
  toEquiv := ofTorus φ hφ
  contMDiff_toFun := contMDiff_id
  contMDiff_invFun := contMDiff_id
@[simp] theorem coe_ofTorusDiffeomorph (hφ : ∀ g, φ g ^ 2 = 1) (n : ℕ∞ω) :
    ⇑(ofTorusDiffeomorph φ hφ n) = ofTorus φ hφ := by rfl
@[simp] theorem coe_ofTorusDiffeomorph_symm (hφ : ∀ g, φ g ^ 2 = 1) (n : ℕ∞ω) :
    ⇑(ofTorusDiffeomorph φ hφ n).symm = (ofTorus φ hφ).symm := by rfl

/-- Scalar multiplication of `Multiplicative (Fin k₂ → ZMod 2)` on `KleinTorusCover φ hφ`. -/
instance instSMulKleinTorusCover (hφ : ∀ g, φ g ^ 2 = 1) :
    SMul (Multiplicative (Fin k₂ → ZMod 2)) (KleinTorusCover φ hφ) where
  smul β w := ofTorus φ hφ (kleinTorusAction φ hφ β ((ofTorus φ hφ).symm w))
@[simp, grind =] theorem smul_ofTorus (hφ : ∀ g, φ g ^ 2 = 1)
    (β : Multiplicative (Fin k₂ → ZMod 2)) (z : UnitAddTorus (Fin k₁ ⊕ Fin k₂)) :
    β • ofTorus φ hφ z = ofTorus φ hφ (kleinTorusAction φ hφ β z) := by rfl
@[simp, grind =] theorem ofTorus_symm_smul (hφ : ∀ g, φ g ^ 2 = 1)
    (β : Multiplicative (Fin k₂ → ZMod 2)) (w : KleinTorusCover φ hφ) :
    (ofTorus φ hφ).symm (β • w) = kleinTorusAction φ hφ β ((ofTorus φ hφ).symm w) := by rfl
/-- Group action of `Multiplicative (Fin k₂ → ZMod 2)` on `KleinTorusCover φ hφ`. -/
instance instMulActionKleinTorusCover (hφ : ∀ g, φ g ^ 2 = 1) :
    MulAction (Multiplicative (Fin k₂ → ZMod 2)) (KleinTorusCover φ hφ) where
  one_smul w := by obtain ⟨z, rfl⟩ := (ofTorus φ hφ).surjective w; simp
  mul_smul _ _ w := by obtain ⟨z, rfl⟩ := (ofTorus φ hφ).surjective w; simp
/-- `Multiplicative (Fin k₂ → ZMod 2)` acts freely on `KleinTorusCover φ hφ`. -/
instance instIsCancelSMulKleinTorusCover (hφ : ∀ g, φ g ^ 2 = 1) :
    IsCancelSMul (Multiplicative (Fin k₂ → ZMod 2)) (KleinTorusCover φ hφ) where
  left_cancel' β _ _ h := smul_left_cancel β h
  right_cancel' _ _ w h := by
    obtain ⟨z, rfl⟩ := (ofTorus φ hφ).surjective w
    exact kleinTorusAction_right_injective φ hφ z (by simpa using congrArg (ofTorus φ hφ).symm h)
/-- `Multiplicative (Fin k₂ → ZMod 2)` acts properly discontinuously on `KleinTorusCover φ hφ`. -/
instance instProperlyDiscontinuousSMulKleinTorusCover (hφ : ∀ g, φ g ^ 2 = 1) :
    ProperlyDiscontinuousSMul (Multiplicative (Fin k₂ → ZMod 2)) (KleinTorusCover φ hφ) where
  finite_disjoint_inter_image _ _ := Set.toFinite _
/-- `Multiplicative (Fin k₂ → ZMod 2)` acts continuously on `KleinTorusCover φ hφ`. -/
instance instContinuousConstSMulKleinTorusCover (hφ : ∀ g, φ g ^ 2 = 1) :
    ContinuousConstSMul (Multiplicative (Fin k₂ → ZMod 2)) (KleinTorusCover φ hφ) where
  continuous_const_smul β := (kleinTorusAction φ hφ β).continuous
/-- `Multiplicative (Fin k₂ → ZMod 2)` acts by $C^n$ maps on `KleinTorusCover φ hφ`. -/
instance instContMDiffConstSMulKleinTorusCover (hφ : ∀ g, φ g ^ 2 = 1) {n : ℕ∞ω} :
    ContMDiffConstSMul (ModelWithCorners.pi fun _ : Fin k₁ ⊕ Fin k₂ ↦ 𝓘(ℝ)) n
      (Multiplicative (Fin k₂ → ZMod 2)) (KleinTorusCover φ hφ) where
  contMDiff_const_smul β := contMDiff_kleinTorusAction φ hφ n β

/-- Second-stage covering projection $q : \mathbb{T} \twoheadrightarrow \mathbb{K}$ from
`UnitAddTorus (Fin k₁ ⊕ Fin k₂)` onto `GeneralizedKleinBottle φ`. -/
def torusToKlein (hφ : ∀ g, φ g ^ 2 = 1)
    (z : UnitAddTorus (Fin k₁ ⊕ Fin k₂)) : GeneralizedKleinBottle φ :=
  intermediateToKlein φ ((intermediateTorusDiffeomorphUnitAddTorus φ hφ).symm z)
theorem torusToKlein_def (hφ : ∀ g, φ g ^ 2 = 1) (z : UnitAddTorus (Fin k₁ ⊕ Fin k₂)) :
    torusToKlein φ hφ z =
      intermediateToKlein φ ((intermediateTorusDiffeomorphUnitAddTorus φ hφ).symm z) := by rfl
/-- Two-stage quotient factorization: `torusToKlein φ hφ (euclidToTorus p) = quotientMk φ p`. -/
@[simp, grind =] theorem torusToKlein_euclidToTorus (hφ : ∀ g, φ g ^ 2 = 1)
    (p : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) :
    torusToKlein φ hφ (euclidToTorus p) = quotientMk φ p := by
  rw [torusToKlein_def, intermediateTorusDiffeomorphUnitAddTorus_symm_euclidToTorus,
    intermediateToKlein_mk_ofProd]
/-- `torusToKlein φ hφ` is surjective. -/
theorem torusToKlein_surjective (hφ : ∀ g, φ g ^ 2 = 1) :
    Function.Surjective (torusToKlein φ hφ) := fun w ↦ by
  obtain ⟨p, rfl⟩ := quotientMk_surjective φ w
  exact ⟨euclidToTorus p, torusToKlein_euclidToTorus φ hφ p⟩
/-- `torusToKlein φ hφ` is invariant under `kleinTorusAction φ hφ`. -/
@[simp, grind =] theorem torusToKlein_kleinTorusAction (hφ : ∀ g, φ g ^ 2 = 1)
    (β : Multiplicative (Fin k₂ → ZMod 2)) (z : UnitAddTorus (Fin k₁ ⊕ Fin k₂)) :
    torusToKlein φ hφ (kleinTorusAction φ hφ β z) = torusToKlein φ hφ z := by
  obtain ⟨⟨x, y⟩, rfl⟩ := euclidToTorus_surjective z
  let b : Fin k₂ → ℤ := fun j ↦ ((Multiplicative.toAdd β j).val : ℤ)
  have hβ : β = Multiplicative.ofAdd fun j ↦ (b j : ZMod 2) := by ext j; simp [b]
  rw [hβ, kleinTorusAction_ofAdd_euclidToTorus, torusToKlein_euclidToTorus,
    torusToKlein_euclidToTorus]
  exact ((quotientMk_eq_iff φ).mpr ⟨0, b, by simp, rfl⟩).symm
/-- Orbit characterization of the fibers of `torusToKlein φ hφ`. -/
theorem torusToKlein_eq_iff (hφ : ∀ g, φ g ^ 2 = 1) {z₁ z₂ : UnitAddTorus (Fin k₁ ⊕ Fin k₂)} :
    torusToKlein φ hφ z₁ = torusToKlein φ hφ z₂ ↔
      ∃ β : Multiplicative (Fin k₂ → ZMod 2), kleinTorusAction φ hφ β z₁ = z₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨β, hβ⟩ ↦ by rw [← hβ, torusToKlein_kleinTorusAction]⟩
  obtain ⟨⟨x₁, y₁⟩, rfl⟩ := euclidToTorus_surjective z₁
  obtain ⟨⟨x₂, y₂⟩, rfl⟩ := euclidToTorus_surjective z₂
  rw [torusToKlein_euclidToTorus, torusToKlein_euclidToTorus, quotientMk_eq_iff] at h
  obtain ⟨a, b, rfl, rfl⟩ := h
  exact ⟨Multiplicative.ofAdd fun j ↦ (b j : ZMod 2),
    by rw [kleinTorusAction_ofAdd_euclidToTorus, euclidToTorus_add_intVec_left]⟩
/-- Unique-deck-element fiber characterization of `torusToKlein φ hφ`. -/
theorem torusToKlein_eq_iff_existsUnique (hφ : ∀ g, φ g ^ 2 = 1)
    {z₁ z₂ : UnitAddTorus (Fin k₁ ⊕ Fin k₂)} :
    torusToKlein φ hφ z₁ = torusToKlein φ hφ z₂ ↔
      ∃! β : Multiplicative (Fin k₂ → ZMod 2), kleinTorusAction φ hφ β z₁ = z₂ := by
  rw [torusToKlein_eq_iff]
  exact ⟨fun ⟨β, hβ⟩ ↦ ⟨β, hβ, fun _ hβ' ↦
    kleinTorusAction_right_injective φ hφ z₁ (hβ'.trans hβ.symm)⟩, fun ⟨β, hβ, _⟩ ↦ ⟨β, hβ⟩⟩
/-- Every fiber of `torusToKlein φ hφ` has cardinality $2^{k_2}$. -/
@[simp] theorem natCard_fiber_torusToKlein (hφ : ∀ g, φ g ^ 2 = 1)
    (w : GeneralizedKleinBottle φ) :
    Nat.card {z : UnitAddTorus (Fin k₁ ⊕ Fin k₂) // torusToKlein φ hφ z = w} = 2 ^ k₂ := by
  obtain ⟨z₀, rfl⟩ := torusToKlein_surjective φ hφ w
  let e : Multiplicative (Fin k₂ → ZMod 2) ≃
      {z : UnitAddTorus (Fin k₁ ⊕ Fin k₂) // torusToKlein φ hφ z = torusToKlein φ hφ z₀} :=
    Equiv.ofBijective
      (fun β ↦ ⟨kleinTorusAction φ hφ β z₀, torusToKlein_kleinTorusAction φ hφ β z₀⟩)
      ⟨fun _ _ h ↦ kleinTorusAction_right_injective φ hφ z₀ (congrArg Subtype.val h),
       fun ⟨z, hz⟩ ↦ by obtain ⟨β, rfl⟩ := (torusToKlein_eq_iff φ hφ).mp hz.symm; exact ⟨β, rfl⟩⟩
  rw [← Nat.card_congr e]; simp [Nat.card_eq_fintype_card, Fintype.card_pi]
/-- `torusToKlein φ hφ` is a $C^n$ local diffeomorphism. -/
theorem isLocalDiffeomorph_torusToKlein (hφ : ∀ g, φ g ^ 2 = 1) (n : ℕ∞ω) :
    IsLocalDiffeomorph (ModelWithCorners.pi fun _ : Fin k₁ ⊕ Fin k₂ ↦ 𝓘(ℝ))
      𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) n
      (torusToKlein φ hφ) := fun z ↦ by
  obtain ⟨p, rfl⟩ := euclidToTorus_surjective z
  have hcomp : torusToKlein φ hφ ∘ (@euclidToTorus k₁ k₂) = quotientMk φ :=
    funext (torusToKlein_euclidToTorus φ hφ)
  exact ((hcomp ▸ isLocalDiffeomorph_quotientMk φ n p :
    IsLocalDiffeomorphAt _ _ n (torusToKlein φ hφ ∘ euclidToTorus) p)).of_comp_right
    (isLocalDiffeomorph_euclidToTorus n p)
/-- `torusToKlein φ hφ` is $C^n$ smooth. -/
theorem contMDiff_torusToKlein (hφ : ∀ g, φ g ^ 2 = 1) (n : ℕ∞ω) :
    ContMDiff (ModelWithCorners.pi fun _ : Fin k₁ ⊕ Fin k₂ ↦ 𝓘(ℝ))
      𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) n (torusToKlein φ hφ) :=
  (isLocalDiffeomorph_torusToKlein φ hφ n).contMDiff
/-- `torusToKlein φ hφ` is continuous. -/
theorem continuous_torusToKlein (hφ : ∀ g, φ g ^ 2 = 1) : Continuous (torusToKlein φ hφ) :=
  (contMDiff_torusToKlein φ hφ 0).continuous

private def torusOrbitQuotientToKleinFun (hφ : ∀ g, φ g ^ 2 = 1) :
    MulAction.orbitRel.Quotient (Multiplicative (Fin k₂ → ZMod 2)) (KleinTorusCover φ hφ) →
      GeneralizedKleinBottle φ :=
  TauCeti.MulAction.orbitRelQuotientLift
    (G := Multiplicative (Fin k₂ → ZMod 2)) (X := KleinTorusCover φ hφ)
    (fun w ↦ torusToKlein φ hφ ((ofTorus φ hφ).symm w)) (fun _ _ ↦ by simp)
private lemma torusOrbitQuotientToKleinFun_bijective (hφ : ∀ g, φ g ^ 2 = 1) :
    Function.Bijective (torusOrbitQuotientToKleinFun φ hφ) := by
  refine ⟨fun q₁ q₂ h ↦ ?_, fun x ↦ ?_⟩
  · induction q₁ using Quotient.inductionOn with | h w₁ =>
    induction q₂ using Quotient.inductionOn with | h w₂ =>
    obtain ⟨z₁, rfl⟩ := (ofTorus φ hφ).surjective w₁
    obtain ⟨z₂, rfl⟩ := (ofTorus φ hφ).surjective w₂
    obtain ⟨β, hβ⟩ := (torusToKlein_eq_iff φ hφ).mp
      (by simpa [torusOrbitQuotientToKleinFun] using h)
    have horb : MulAction.orbitRel (Multiplicative (Fin k₂ → ZMod 2)) (KleinTorusCover φ hφ)
        (ofTorus φ hφ z₂) (ofTorus φ hφ z₁) :=
      MulAction.orbitRel_apply.mpr ⟨β, by dsimp only; rw [smul_ofTorus, hβ]⟩
    exact (Quotient.sound horb).symm
  · obtain ⟨z, rfl⟩ := torusToKlein_surjective φ hφ x
    exact ⟨Quotient.mk _ (ofTorus φ hφ z), by simp [torusOrbitQuotientToKleinFun]⟩
private lemma isLocalDiffeomorph_torusOrbitQuotientToKleinFun
    (hφ : ∀ g, φ g ^ 2 = 1) (n : ℕ∞ω) :
    IsLocalDiffeomorph (torusModel k₁ k₂) (kleinModel k₁ k₂) n
      (torusOrbitQuotientToKleinFun φ hφ) := fun q ↦ by
  induction q using Quotient.inductionOn with | h w =>
  obtain ⟨z, rfl⟩ := (ofTorus φ hφ).surjective w
  let πT : UnitAddTorus (Fin k₁ ⊕ Fin k₂) →
      MulAction.orbitRel.Quotient (Multiplicative (Fin k₂ → ZMod 2)) (KleinTorusCover φ hφ) :=
    fun u ↦ Quotient.mk _ (ofTorus φ hφ u)
  have hπT : IsLocalDiffeomorphAt (torusModel k₁ k₂) (torusModel k₁ k₂) n πT z :=
    ((ofTorusDiffeomorph φ hφ n).isLocalDiffeomorph z).comp _ _
      (TauCeti.isLocalDiffeomorph_quotientMk (I := torusModel k₁ k₂) (n := n)
        (G := Multiplicative (Fin k₂ → ZMod 2)) (M := KleinTorusCover φ hφ) _)
  have hcomp : torusOrbitQuotientToKleinFun φ hφ ∘ πT = torusToKlein φ hφ :=
    funext fun u ↦ by simp [πT, torusOrbitQuotientToKleinFun]
  exact ((hcomp ▸ isLocalDiffeomorph_torusToKlein φ hφ n z :
    IsLocalDiffeomorphAt _ _ n (torusOrbitQuotientToKleinFun φ hφ ∘ πT) z)).of_comp_right hπT

/-- Explicit $C^\infty$ diffeomorphism between the $(\mathbb{Z}/2\mathbb{Z})^{k_2}$ orbit space of
`KleinTorusCover φ hφ` and `GeneralizedKleinBottle φ`. -/
def torusOrbitQuotientDiffeomorph (hφ : ∀ g, φ g ^ 2 = 1) :
    MulAction.orbitRel.Quotient (Multiplicative (Fin k₂ → ZMod 2)) (KleinTorusCover φ hφ)
      ≃ₘ^∞⟮ModelWithCorners.pi fun _ : Fin k₁ ⊕ Fin k₂ ↦ 𝓘(ℝ),
        𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂))⟯
      GeneralizedKleinBottle φ :=
  (isLocalDiffeomorph_torusOrbitQuotientToKleinFun φ hφ ∞).diffeomorphOfBijective
    (torusOrbitQuotientToKleinFun_bijective φ hφ)
@[simp, grind =] theorem torusOrbitQuotientDiffeomorph_mk_ofTorus (hφ : ∀ g, φ g ^ 2 = 1)
    (z : UnitAddTorus (Fin k₁ ⊕ Fin k₂)) :
    torusOrbitQuotientDiffeomorph φ hφ
        (Quotient.mk (MulAction.orbitRel (Multiplicative (Fin k₂ → ZMod 2)) (KleinTorusCover φ hφ))
          (ofTorus φ hφ z)) = torusToKlein φ hφ z := by
  change (isLocalDiffeomorph_torusOrbitQuotientToKleinFun φ hφ ∞).diffeomorphOfBijective
      (torusOrbitQuotientToKleinFun_bijective φ hφ) _ = _
  rw [IsLocalDiffeomorph.coe_diffeomorphOfBijective]; simp [torusOrbitQuotientToKleinFun]
@[simp, grind =] theorem torusOrbitQuotientDiffeomorph_symm_torusToKlein (hφ : ∀ g, φ g ^ 2 = 1)
    (z : UnitAddTorus (Fin k₁ ⊕ Fin k₂)) :
    (torusOrbitQuotientDiffeomorph φ hφ).symm (torusToKlein φ hφ z) =
      Quotient.mk (MulAction.orbitRel (Multiplicative (Fin k₂ → ZMod 2)) (KleinTorusCover φ hφ))
        (ofTorus φ hφ z) :=
  (torusOrbitQuotientDiffeomorph φ hφ).injective (by simp)
/-- `torusToKlein φ hφ` is a topological covering map. -/
theorem isCoveringMap_torusToKlein (hφ : ∀ g, φ g ^ 2 = 1) :
    IsCoveringMap (torusToKlein φ hφ) := by
  have hcov := (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
    (G := Multiplicative (Fin k₂ → ZMod 2)) (E := KleinTorusCover φ hφ)).isCoveringMap
  have hfac : torusToKlein φ hφ = (torusOrbitQuotientDiffeomorph φ hφ).toHomeomorph ∘
      (Quotient.mk (MulAction.orbitRel (Multiplicative (Fin k₂ → ZMod 2)) (KleinTorusCover φ hφ)) ∘
        (ofTorusDiffeomorph φ hφ ∞).toHomeomorph) :=
    funext fun z ↦ (torusOrbitQuotientDiffeomorph_mk_ofTorus φ hφ z).symm
  rw [hfac]
  exact (hcov.comp_homeomorph (ofTorusDiffeomorph φ hφ ∞).toHomeomorph).homeomorph_comp
    (torusOrbitQuotientDiffeomorph φ hφ).toHomeomorph
/-- `torusToKlein φ hφ` is an open quotient map. -/
theorem isOpenQuotientMap_torusToKlein (hφ : ∀ g, φ g ^ 2 = 1) :
    IsOpenQuotientMap (torusToKlein φ hφ) := by
  have hq : IsOpenQuotientMap (Quotient.mk (MulAction.orbitRel
    (Multiplicative (Fin k₂ → ZMod 2)) (KleinTorusCover φ hφ))) :=
    MulAction.isOpenQuotientMap_quotientMk
  have hfac : torusToKlein φ hφ = (torusOrbitQuotientDiffeomorph φ hφ).toHomeomorph ∘
      (Quotient.mk (MulAction.orbitRel (Multiplicative (Fin k₂ → ZMod 2)) (KleinTorusCover φ hφ)) ∘
        (ofTorusDiffeomorph φ hφ ∞).toHomeomorph) :=
    funext fun z ↦ (torusOrbitQuotientDiffeomorph_mk_ofTorus φ hφ z).symm
  rw [hfac]
  exact (torusOrbitQuotientDiffeomorph φ hφ).toHomeomorph.isOpenQuotientMap.comp
    (hq.comp (ofTorusDiffeomorph φ hφ ∞).toHomeomorph.isOpenQuotientMap)
/-- `torusToKlein φ hφ` is a quotient map. -/
theorem isQuotientMap_torusToKlein (hφ : ∀ g, φ g ^ 2 = 1) :
    IsQuotientMap (torusToKlein φ hφ) := (isOpenQuotientMap_torusToKlein φ hφ).isQuotientMap

end TorusActionAndCover

section DiagTorusCover
variable {k₁ k₂ : ℕ}

/-- Specialization of `kleinTorusMatrixHom` to `diagonalKleinTwist B`. -/
def diagKleinTorusMatrixHom (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) :
    Multiplicative (Fin k₂ → ZMod 2) →* Matrix.GeneralLinearGroup (Fin k₁ ⊕ Fin k₂) ℤ :=
  kleinTorusMatrixHom (diagonalKleinTwist B) (diagonalKleinTwist_sq B)
theorem diagKleinTorusMatrixHom_def (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) :
    diagKleinTorusMatrixHom B =
      kleinTorusMatrixHom (diagonalKleinTwist B) (diagonalKleinTwist_sq B) := by rfl
/-- Specialization of `kleinTorusAction` to `diagonalKleinTwist B`. -/
def diagKleinTorusAction (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    (β : Multiplicative (Fin k₂ → ZMod 2)) :
    UnitAddTorus (Fin k₁ ⊕ Fin k₂) ≃ₜ UnitAddTorus (Fin k₁ ⊕ Fin k₂) :=
  kleinTorusAction (diagonalKleinTwist B) (diagonalKleinTwist_sq B) β
theorem diagKleinTorusAction_def (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    (β : Multiplicative (Fin k₂ → ZMod 2)) :
    diagKleinTorusAction B β =
      kleinTorusAction (diagonalKleinTwist B) (diagonalKleinTwist_sq B) β := by rfl
/-- Specialization of `torusToKlein` to `diagonalKleinTwist B`. -/
def diagTorusToKlein (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    (z : UnitAddTorus (Fin k₁ ⊕ Fin k₂)) : DiagonalKleinBottle B :=
  torusToKlein (diagonalKleinTwist B) (diagonalKleinTwist_sq B) z
theorem diagTorusToKlein_def (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    (z : UnitAddTorus (Fin k₁ ⊕ Fin k₂)) :
    diagTorusToKlein B z =
      torusToKlein (diagonalKleinTwist B) (diagonalKleinTwist_sq B) z := by rfl
@[simp, grind =] theorem diagTorusToKlein_euclidToTorus (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    (p : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) :
    diagTorusToKlein B (euclidToTorus p) = diagQuotientMk B p := by
  rw [diagTorusToKlein_def, torusToKlein_euclidToTorus, diagQuotientMk_def]
/-- `diagTorusToKlein B` is a covering map onto `DiagonalKleinBottle B`. -/
theorem isCoveringMap_diagTorusToKlein (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) :
    IsCoveringMap (diagTorusToKlein B) :=
  isCoveringMap_torusToKlein (diagonalKleinTwist B) (diagonalKleinTwist_sq B)
/-- `diagTorusToKlein B` is a $C^n$ local diffeomorphism. -/
theorem isLocalDiffeomorph_diagTorusToKlein (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (n : ℕ∞ω) :
    IsLocalDiffeomorph (ModelWithCorners.pi fun _ : Fin k₁ ⊕ Fin k₂ ↦ 𝓘(ℝ))
      𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) n (diagTorusToKlein B) :=
  isLocalDiffeomorph_torusToKlein (diagonalKleinTwist B) (diagonalKleinTwist_sq B) n

end DiagTorusCover

/-! ### Section 5: Pullback and descent along $q : \mathbb{T} \twoheadrightarrow \mathbb{K}$ -/

section PullbackAndDescent
variable {k₁ k₂ : ℕ}
  (φ : Multiplicative (Fin k₂ → ℤ) →* Matrix.GeneralLinearGroup (Fin k₁) ℤ)

/-- Pullback $q^* f = f \circ q$ of a function `f : GeneralizedKleinBottle φ → α` along the
covering projection `torusToKlein φ hφ`. -/
def torusPullback (hφ : ∀ g, φ g ^ 2 = 1) {α : Type*} (f : GeneralizedKleinBottle φ → α) :
    UnitAddTorus (Fin k₁ ⊕ Fin k₂) → α := f ∘ torusToKlein φ hφ
theorem torusPullback_def (hφ : ∀ g, φ g ^ 2 = 1) {α : Type*} (f : GeneralizedKleinBottle φ → α) :
    torusPullback φ hφ f = f ∘ torusToKlein φ hφ := by rfl
@[simp, grind =] theorem torusPullback_apply (hφ : ∀ g, φ g ^ 2 = 1) {α : Type*}
    (f : GeneralizedKleinBottle φ → α) (z : UnitAddTorus (Fin k₁ ⊕ Fin k₂)) :
    torusPullback φ hφ f z = f (torusToKlein φ hφ z) := by rfl
/-- Every pulled-back function is invariant under `kleinTorusAction φ hφ`. -/
theorem torusPullback_kleinTorusAction (hφ : ∀ g, φ g ^ 2 = 1) {α : Type*}
    (f : GeneralizedKleinBottle φ → α) (β : Multiplicative (Fin k₂ → ZMod 2))
    (z : UnitAddTorus (Fin k₁ ⊕ Fin k₂)) :
    torusPullback φ hφ f (kleinTorusAction φ hφ β z) = torusPullback φ hφ f z := by simp
/-- Pullback along the surjective covering map `torusToKlein φ hφ` is injective. -/
theorem torusPullback_injective (hφ : ∀ g, φ g ^ 2 = 1) {α : Type*} :
    Function.Injective (@torusPullback k₁ k₂ φ hφ α) := fun _ _ h ↦
  (torusToKlein_surjective φ hφ).injective_comp_right h

/-- Descent of a `kleinTorusAction φ hφ`-invariant function on `UnitAddTorus (Fin k₁ ⊕ Fin k₂)` to
`GeneralizedKleinBottle φ`. -/
def torusDescend (hφ : ∀ g, φ g ^ 2 = 1) {α : Type*} (h : UnitAddTorus (Fin k₁ ⊕ Fin k₂) → α)
    (hh : ∀ β z, h (kleinTorusAction φ hφ β z) = h z) : GeneralizedKleinBottle φ → α :=
  TauCeti.MulAction.orbitRelQuotientLift
    (G := Multiplicative (Fin k₂ → ZMod 2)) (X := KleinTorusCover φ hφ)
    (fun w ↦ h ((ofTorus φ hφ).symm w))
    (fun β w ↦ by rw [ofTorus_symm_smul]; exact hh β ((ofTorus φ hφ).symm w)) ∘
      (torusOrbitQuotientDiffeomorph φ hφ).symm
@[simp, grind =] theorem torusDescend_torusToKlein (hφ : ∀ g, φ g ^ 2 = 1) {α : Type*}
    (h : UnitAddTorus (Fin k₁ ⊕ Fin k₂) → α) (hh : ∀ β z, h (kleinTorusAction φ hφ β z) = h z)
    (z : UnitAddTorus (Fin k₁ ⊕ Fin k₂)) :
    torusDescend φ hφ h hh (torusToKlein φ hφ z) = h z := by
  unfold torusDescend
  rw [Function.comp_apply, torusOrbitQuotientDiffeomorph_symm_torusToKlein,
    TauCeti.MulAction.orbitRelQuotientLift_mk, Equiv.symm_apply_apply]
@[simp, grind =] theorem torusPullback_torusDescend (hφ : ∀ g, φ g ^ 2 = 1) {α : Type*}
    (h : UnitAddTorus (Fin k₁ ⊕ Fin k₂) → α) (hh : ∀ β z, h (kleinTorusAction φ hφ β z) = h z) :
    torusPullback φ hφ (torusDescend φ hφ h hh) = h :=
  funext (torusDescend_torusToKlein φ hφ h hh)
@[simp, grind =] theorem torusDescend_torusPullback (hφ : ∀ g, φ g ^ 2 = 1) {α : Type*}
    (f : GeneralizedKleinBottle φ → α)
    (hh : ∀ β z, torusPullback φ hφ f (kleinTorusAction φ hφ β z) = torusPullback φ hφ f z) :
    torusDescend φ hφ (torusPullback φ hφ f) hh = f :=
  torusPullback_injective φ hφ (torusPullback_torusDescend φ hφ _ hh)
/-- Range characterization of `torusPullback`: a function `h` on `UnitAddTorus (Fin k₁ ⊕ Fin k₂)`
is the pullback of a function on `GeneralizedKleinBottle φ` iff `h` is invariant under
`kleinTorusAction φ hφ`. -/
theorem exists_torusPullback_eq_iff (hφ : ∀ g, φ g ^ 2 = 1) {α : Type*}
    {h : UnitAddTorus (Fin k₁ ⊕ Fin k₂) → α} :
    (∃ f : GeneralizedKleinBottle φ → α, torusPullback φ hφ f = h) ↔
      ∀ β z, h (kleinTorusAction φ hφ β z) = h z :=
  ⟨fun ⟨f, hf⟩ β z ↦ by rw [← hf, torusPullback_kleinTorusAction],
   fun hh ↦ ⟨torusDescend φ hφ h hh, torusPullback_torusDescend φ hφ h hh⟩⟩
/-- Equivalent `KleinDeckGroup φ`-invariance form of `exists_torusPullback_eq_iff` via
`deckModTwoHom φ`. -/
theorem exists_torusPullback_eq_iff_deck (hφ : ∀ g, φ g ^ 2 = 1) {α : Type*}
    {h : UnitAddTorus (Fin k₁ ⊕ Fin k₂) → α} :
    (∃ f : GeneralizedKleinBottle φ → α, torusPullback φ hφ f = h) ↔
      ∀ g z, h (kleinTorusAction φ hφ (deckModTwoHom φ g) z) = h z := by
  rw [exists_torusPullback_eq_iff]
  refine ⟨fun hh g z ↦ hh (deckModTwoHom φ g) z, fun hg β z ↦ ?_⟩
  obtain ⟨g, rfl⟩ := deckModTwoHom_surjective φ β; exact hg g z
/-- `torusDescend φ hφ h hh` is continuous iff `h` is continuous. -/
@[simp] theorem continuous_torusDescend_iff (hφ : ∀ g, φ g ^ 2 = 1) {α : Type*}
    [TopologicalSpace α] {h : UnitAddTorus (Fin k₁ ⊕ Fin k₂) → α}
    (hh : ∀ β z, h (kleinTorusAction φ hφ β z) = h z) :
    Continuous (torusDescend φ hφ h hh) ↔ Continuous h := by
  rw [(isQuotientMap_torusToKlein φ hφ).continuous_iff,
    show torusDescend φ hφ h hh ∘ torusToKlein φ hφ = h from
      funext (torusDescend_torusToKlein φ hφ h hh)]
/-- `torusPullback φ hφ f` is continuous iff `f` is continuous. -/
@[simp] theorem continuous_torusPullback_iff (hφ : ∀ g, φ g ^ 2 = 1) {α : Type*}
    [TopologicalSpace α] {f : GeneralizedKleinBottle φ → α} :
    Continuous (torusPullback φ hφ f) ↔ Continuous f := by
  rw [torusPullback_def, ← (isQuotientMap_torusToKlein φ hφ).continuous_iff]

/-- Submodule of `kleinTorusAction φ hφ`-invariant continuous maps
`C(UnitAddTorus (Fin k₁ ⊕ Fin k₂), E)`. -/
def invariantTorusContinuousSubmodule (hφ : ∀ g, φ g ^ 2 = 1) (E : Type*)
    [TopologicalSpace E] [AddCommMonoid E] [ContinuousAdd E]
    [Module ℂ E] [ContinuousConstSMul ℂ E] :
    Submodule ℂ C(UnitAddTorus (Fin k₁ ⊕ Fin k₂), E) where
  carrier := {h | ∀ β z, h (kleinTorusAction φ hφ β z) = h z}
  zero_mem' _ _ := rfl
  add_mem' ha hb β z := by simp [ha β z, hb β z]
  smul_mem' _ _ ha β z := by simp [ha β z]
@[simp, grind =] theorem mem_invariantTorusContinuousSubmodule_iff (hφ : ∀ g, φ g ^ 2 = 1)
    {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [ContinuousAdd E]
    [Module ℂ E] [ContinuousConstSMul ℂ E] {h : C(UnitAddTorus (Fin k₁ ⊕ Fin k₂), E)} :
    h ∈ invariantTorusContinuousSubmodule φ hφ E ↔
      ∀ β z, h (kleinTorusAction φ hφ β z) = h z := by rfl
/-- `ℂ`-linear isomorphism between `C(GeneralizedKleinBottle φ, E)` and the submodule of
`kleinTorusAction φ hφ`-invariant continuous functions on `UnitAddTorus (Fin k₁ ⊕ Fin k₂)`. -/
def torusPullbackContinuousLinearEquiv (hφ : ∀ g, φ g ^ 2 = 1) (E : Type*)
    [TopologicalSpace E] [AddCommMonoid E] [ContinuousAdd E]
    [Module ℂ E] [ContinuousConstSMul ℂ E] :
    C(GeneralizedKleinBottle φ, E) ≃ₗ[ℂ] invariantTorusContinuousSubmodule φ hφ E where
  toFun f := ⟨⟨torusPullback φ hφ f, f.continuous.comp (continuous_torusToKlein φ hφ)⟩,
    fun β z ↦ torusPullback_kleinTorusAction φ hφ f β z⟩
  map_add' _ _ := by ext z; rfl
  map_smul' _ _ := by ext z; rfl
  invFun h := ⟨torusDescend φ hφ h.1 h.2, (continuous_torusDescend_iff φ hφ h.2).mpr h.1.continuous⟩
  left_inv f := by
    ext w; obtain ⟨z, rfl⟩ := torusToKlein_surjective φ hφ w
    exact torusDescend_torusToKlein φ hφ (torusPullback φ hφ f)
      (fun β u ↦ torusPullback_kleinTorusAction φ hφ f β u) z
  right_inv h := by ext z; exact torusDescend_torusToKlein φ hφ h.1 h.2 z
@[simp, grind =] theorem torusPullbackContinuousLinearEquiv_apply (hφ : ∀ g, φ g ^ 2 = 1)
    {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [ContinuousAdd E]
    [Module ℂ E] [ContinuousConstSMul ℂ E]
    (f : C(GeneralizedKleinBottle φ, E)) (z : UnitAddTorus (Fin k₁ ⊕ Fin k₂)) :
    (torusPullbackContinuousLinearEquiv φ hφ E f : C(UnitAddTorus (Fin k₁ ⊕ Fin k₂), E)) z =
      f (torusToKlein φ hφ z) := by rfl
@[simp, grind =] theorem torusPullbackContinuousLinearEquiv_symm_apply_torusToKlein
    (hφ : ∀ g, φ g ^ 2 = 1) {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [ContinuousAdd E]
    [Module ℂ E] [ContinuousConstSMul ℂ E]
    (h : invariantTorusContinuousSubmodule φ hφ E) (z : UnitAddTorus (Fin k₁ ⊕ Fin k₂)) :
    (torusPullbackContinuousLinearEquiv φ hφ E).symm h (torusToKlein φ hφ z) = h.1 z :=
  torusDescend_torusToKlein φ hφ h.1 h.2 z
/-- Smooth regularity equivalence for descended maps: `torusDescend φ hφ h hh` is $C^m$ on
`GeneralizedKleinBottle φ` iff `h` is $C^m$ on `UnitAddTorus (Fin k₁ ⊕ Fin k₂)`. -/
theorem contMDiff_torusDescend_iff (hφ : ∀ g, φ g ^ 2 = 1) {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    {m : ℕ∞ω} {h : UnitAddTorus (Fin k₁ ⊕ Fin k₂) → N}
    (hh : ∀ β z, h (kleinTorusAction φ hφ β z) = h z) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) I' m
        (torusDescend φ hφ h hh) ↔
      ContMDiff (ModelWithCorners.pi fun _ : Fin k₁ ⊕ Fin k₂ ↦ 𝓘(ℝ)) I' m h := by
  rw [← (isLocalDiffeomorph_torusToKlein φ hφ m).contMDiff_comp_iff
    (torusToKlein_surjective φ hφ) le_rfl,
    show torusDescend φ hφ h hh ∘ torusToKlein φ hφ = h from
      funext (torusDescend_torusToKlein φ hφ h hh)]
/-- Smooth regularity equivalence for pulled-back maps along `torusToKlein φ hφ`. -/
@[simp] theorem contMDiff_torusPullback_iff (hφ : ∀ g, φ g ^ 2 = 1) {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    {m : ℕ∞ω} {f : GeneralizedKleinBottle φ → N} :
    ContMDiff (ModelWithCorners.pi fun _ : Fin k₁ ⊕ Fin k₂ ↦ 𝓘(ℝ)) I' m
        (torusPullback φ hφ f) ↔
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) I' m f := by
  rw [torusPullback_def]
  exact (isLocalDiffeomorph_torusToKlein φ hφ m).contMDiff_comp_iff
    (torusToKlein_surjective φ hφ) le_rfl

end PullbackAndDescent

section DiagPullbackDescent
variable {k₁ k₂ : ℕ}

/-- Specialization of `torusPullback` to `DiagonalKleinBottle B`. -/
def diagTorusPullback (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) {α : Type*}
    (f : DiagonalKleinBottle B → α) : UnitAddTorus (Fin k₁ ⊕ Fin k₂) → α :=
  torusPullback (diagonalKleinTwist B) (diagonalKleinTwist_sq B) f
theorem diagTorusPullback_def (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) {α : Type*}
    (f : DiagonalKleinBottle B → α) :
    diagTorusPullback B f =
      torusPullback (diagonalKleinTwist B) (diagonalKleinTwist_sq B) f := by rfl
/-- Specialization of `torusDescend` to `DiagonalKleinBottle B`. -/
def diagTorusDescend (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) {α : Type*}
    (h : UnitAddTorus (Fin k₁ ⊕ Fin k₂) → α)
    (hh : ∀ β z, h (diagKleinTorusAction B β z) = h z) : DiagonalKleinBottle B → α :=
  torusDescend (diagonalKleinTwist B) (diagonalKleinTwist_sq B) h
    (fun β z ↦ by rw [← diagKleinTorusAction_def]; exact hh β z)
@[simp, grind =] theorem diagTorusDescend_diagTorusToKlein (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    {α : Type*} (h : UnitAddTorus (Fin k₁ ⊕ Fin k₂) → α)
    (hh : ∀ β z, h (diagKleinTorusAction B β z) = h z) (z : UnitAddTorus (Fin k₁ ⊕ Fin k₂)) :
    diagTorusDescend B h hh (diagTorusToKlein B z) = h z := by
  unfold diagTorusDescend; rw [diagTorusToKlein_def, torusDescend_torusToKlein]
end DiagPullbackDescent
end Papers.arxiv_2411_06215.GeneralizedKleinBottle
