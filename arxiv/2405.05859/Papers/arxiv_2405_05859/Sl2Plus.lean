module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amir Fernández Ouaridi, Rosa María Navarro, and David A. Towers, "Abelian Subalgebras and Ideals of
Maximal Dimension in Poisson algebras", arXiv:2405.05859, https://arxiv.org/abs/2405.05859
(Journal of Algebra, 2024, https://doi.org/10.1016/j.jalgebra.2024.07.032). Original paper
copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2405_05859.CodimOne
public import Papers.arxiv_2405_05859.Models

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Classification of `L₁(γ) ⊕ F^{n-3}` Poisson Algebras and `𝔭ₙ(γ)` Annihilator Invariants

Annihilator, Lie center, and maximal abelian ideal dimension invariants for `𝔭ₙ(γ)` (`Pn`), product
center lemmas for `L × AbelianLie F k`, and the arbitrary-characteristic classification of
non-trivial Poisson algebras with Lie part `L₁(γ) ⊕ F^{n-3}` and a codimension-two abelian
subalgebra:
- General center and `beta` formulas for `L × AbelianLie F k` when `L` has no nonzero abelian Lie
  ideals (`LieAlgebra.mem_center_prod_abelianLie_iff`, `LieAlgebra.beta_prod_abelianLie`).
- Identification `annihilator (PnBracket R γ m) = lieCenter (PnBracket R γ m)` with dimension
  `m + 1` and `beta F (PnBracket F γ m) = m + 1`.
- Arbitrary-field classification (`PoissonAlgebra.nonempty_poissonEquiv_Pn_of_lieAlg_equiv_L1Prod`,
  `PoissonAlgebra.sl2Plus_classification`, `PoissonAlgebra.sl2Plus_classification_zero`).

## Main declarations

- `LieAlgebra.mem_center_prod_abelianLie_iff`, `LieAlgebra.abelian_lieIdeal_prod_le_center`,
  `LieAlgebra.finrank_center_prod_abelianLie`, `LieAlgebra.beta_prod_abelianLie`
- `PoissonAlgebra.Pn.mem_lieCenter_iff`, `PoissonAlgebra.Pn.mem_annihilator_iff`,
  `PoissonAlgebra.Pn.annihilator_eq_lieCenter`, `PoissonAlgebra.Pn.finrank_annihilator`,
  `PoissonAlgebra.Pn.finrank_lieCenter`, `PoissonAlgebra.Pn.betaL_eq`, `PoissonAlgebra.Pn.beta_eq`
- `PoissonAlgebra.nonempty_poissonEquiv_Pn_of_lieAlg_equiv_L1Prod`,
  `PoissonAlgebra.sl2Plus_classification`, `PoissonAlgebra.sl2Plus_classification_zero`

## Source correspondence

- Section 3, Lemma `\label{sl2+}`:
  `PoissonAlgebra.nonempty_poissonEquiv_Pn_of_lieAlg_equiv_L1Prod`,
  `PoissonAlgebra.sl2Plus_classification`, `PoissonAlgebra.sl2Plus_classification_zero`,
  `PoissonAlgebra.Pn.annihilator_eq_lieCenter`, `PoissonAlgebra.Pn.beta_eq`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_05859

namespace LieAlgebra

section ProdAbelianCenter

variable {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]

/-- In `L × AbelianLie F k`, when `L` has no nonzero abelian Lie ideals, the center consists
precisely of `{0} × AbelianLie F k`. -/
theorem mem_center_prod_abelianLie_iff
    (hL : ∀ J : LieIdeal F L, _root_.IsLieAbelian J → J = ⊥) {k : ℕ}
    {p : L × AbelianLie F k} :
    p ∈ _root_.LieAlgebra.center F (L × AbelianLie F k) ↔ p.1 = 0 := by
  have hcentL : _root_.LieAlgebra.center F L = ⊥ := hL (_root_.LieAlgebra.center F L) inferInstance
  refine ⟨fun hp ↦ ?_, fun hp1 q ↦ Prod.ext (by change ⁅q.1, p.1⁆ = 0; rw [hp1, lie_zero]) rfl⟩
  have hu : p.1 ∈ _root_.LieAlgebra.center F L := fun x ↦
    congrArg Prod.fst (hp (x, (0 : AbelianLie F k)))
  rwa [hcentL, LieSubmodule.mem_bot] at hu

/-- In `L × AbelianLie F k`, when `L` has no nonzero abelian Lie ideals, every abelian Lie ideal is
contained in the Lie center. -/
theorem abelian_lieIdeal_prod_le_center
    (hL : ∀ J : LieIdeal F L, _root_.IsLieAbelian J → J = ⊥) {k : ℕ}
    (I : LieIdeal F (L × AbelianLie F k)) (hAb : _root_.IsLieAbelian I) :
    I ≤ _root_.LieAlgebra.center F (L × AbelianLie F k) := by
  let J : LieIdeal F L :=
    { carrier := {x : L | ∃ w : AbelianLie F k, (x, w) ∈ I}
      zero_mem' := ⟨0, I.zero_mem⟩
      add_mem' := fun ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ ↦ ⟨w₁ + w₂, I.add_mem hw₁ hw₂⟩
      smul_mem' := fun r _ ⟨w, hw⟩ ↦ ⟨r • w, I.smul_mem r hw⟩
      lie_mem := fun {x y} ⟨w, hw⟩ ↦ ⟨0, by simpa using I.lie_mem (x := (x, 0)) hw⟩ }
  have hJAb : _root_.IsLieAbelian J := ⟨fun a b ↦ Subtype.ext <| by
    obtain ⟨w₁, hw₁⟩ := a.2; obtain ⟨w₂, hw₂⟩ := b.2
    exact congrArg Prod.fst (congrArg Subtype.val (hAb.trivial ⟨_, hw₁⟩ ⟨_, hw₂⟩))⟩
  have hJbot : J = ⊥ := hL J hJAb
  intro p hp
  rw [mem_center_prod_abelianLie_iff hL]
  have hpJ : p.1 ∈ J := ⟨p.2, hp⟩
  rwa [hJbot, LieSubmodule.mem_bot] at hpJ

/-- In `L × AbelianLie F k`, when `L` has no nonzero abelian Lie ideals, the Lie center has
dimension `k`. -/
theorem finrank_center_prod_abelianLie
    (hL : ∀ J : LieIdeal F L, _root_.IsLieAbelian J → J = ⊥) (k : ℕ) :
    Module.finrank F (_root_.LieAlgebra.center F (L × AbelianLie F k)) = k := by
  let e : _root_.LieAlgebra.center F (L × AbelianLie F k) ≃ₗ[F] (Fin k → F) :=
    { toFun := fun u ↦ u.1.2.coords, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun f ↦ ⟨(0, ⟨f⟩), (mem_center_prod_abelianLie_iff hL).mpr rfl⟩
      left_inv := fun u ↦ Subtype.ext <| Prod.ext
        ((mem_center_prod_abelianLie_iff hL).mp u.2).symm rfl
      right_inv := fun _ ↦ rfl }
  exact e.finrank_eq.trans (Module.finrank_fin_fun F)

/-- In `L × AbelianLie F k`, when `L` is finite-dimensional with no nonzero abelian Lie ideals,
`LieAlgebra.beta F (L × AbelianLie F k) = k`. -/
theorem beta_prod_abelianLie [FiniteDimensional F L]
    (hL : ∀ J : LieIdeal F L, _root_.IsLieAbelian J → J = ⊥) (k : ℕ) :
    beta F (L × AbelianLie F k) = k := by
  apply le_antisymm
  · obtain ⟨I, hI, hfin⟩ := exists_lieIdeal_finrank_eq_beta F (L := L × AbelianLie F k)
    have hle : Module.finrank F I ≤
        Module.finrank F (_root_.LieAlgebra.center F (L × AbelianLie F k)) :=
      Submodule.finrank_mono (abelian_lieIdeal_prod_le_center hL I hI)
    rwa [hfin, finrank_center_prod_abelianLie hL k] at hle
  · have hle := finrank_le_beta F (_root_.LieAlgebra.center F (L × AbelianLie F k)) inferInstance
    rwa [finrank_center_prod_abelianLie hL k] at hle

end ProdAbelianCenter

end LieAlgebra

namespace PoissonAlgebra

namespace Pn

section CommRing

variable {R : Type*} [CommRing R] {γ : R} {m : ℕ}

/-- Characterization of the Lie center of `Pn R γ m` via vanishing of the first three `P4`
coordinates. -/
theorem mem_lieCenter_iff {u : Pn R γ m} :
    u ∈ lieCenter (PnBracket R γ m) ↔
      u.1.coords 0 = 0 ∧ u.1.coords 1 = 0 ∧ u.1.coords 2 = 0 := by
  constructor
  · intro hu
    have h2 : P4Bracket R γ u.1 (P4.e2 R γ) = 0 := congrArg Prod.fst (hu (P4.e2 R γ, 0))
    have h3 : P4Bracket R γ u.1 (P4.e3 R γ) = 0 := congrArg Prod.fst (hu (P4.e3 R γ, 0))
    have hc2 : u.1.coords 2 = 0 :=
      neg_eq_zero.mp (by simpa using congrFun (congrArg P4.coords h2) 0)
    have hc1 : u.1.coords 1 = 0 := by simpa using congrFun (congrArg P4.coords h3) 0
    have hc0 : u.1.coords 0 = 0 := by simpa [hc2] using congrFun (congrArg P4.coords h2) 1
    exact ⟨hc0, hc1, hc2⟩
  · rintro ⟨hc0, hc1, hc2⟩ v
    exact Prod.ext (by ext i; fin_cases i <;> simp [hc0, hc1, hc2]) rfl

/-- Characterization of the Poisson annihilator of `Pn R γ m` via vanishing of the first three `P4`
coordinates. -/
theorem mem_annihilator_iff {u : Pn R γ m} :
    u ∈ annihilator (PnBracket R γ m) ↔
      u.1.coords 0 = 0 ∧ u.1.coords 1 = 0 ∧ u.1.coords 2 = 0 := by
  refine ⟨fun hu ↦ mem_lieCenter_iff.mp (annihilator_le_lieCenter (PnBracket R γ m) hu), ?_⟩
  rintro ⟨hc0, hc1, hc2⟩ v
  exact ⟨Prod.ext (by ext i; fin_cases i <;> simp [hc0, hc1, hc2]) rfl,
    Prod.ext (by ext i; fin_cases i <;> simp [hc0, hc1, hc2]) rfl⟩

end CommRing

/-- In `Pn R γ m`, the Poisson annihilator coincides with the Lie center. -/
theorem annihilator_eq_lieCenter (R : Type*) [CommRing R] (γ : R) (m : ℕ) :
    annihilator (PnBracket R γ m) = lieCenter (PnBracket R γ m) := by
  ext u; rw [mem_annihilator_iff, mem_lieCenter_iff]

/-- The annihilator of `Pn R γ m` is an abelian Poisson ideal. -/
theorem isIdeal_annihilator_Pn (R : Type*) [CommRing R] (γ : R) (m : ℕ) :
    IsIdeal (PnBracket R γ m) (annihilator (PnBracket R γ m)) :=
  isIdeal_annihilator (isPoissonBracket_PnBracket R γ m)

/-- The annihilator of `Pn R γ m` is Poisson-abelian. -/
theorem isAbelian_annihilator_Pn (R : Type*) [CommRing R] (γ : R) (m : ℕ) :
    IsAbelian (PnBracket R γ m) (annihilator (PnBracket R γ m)) :=
  isAbelian_annihilator (PnBracket R γ m)

section Field

variable (F : Type*) [Field F] (γ : F) (m : ℕ)

/-- The Poisson annihilator of `Pn F γ m` has dimension `m + 1`. -/
@[simp]
theorem finrank_annihilator :
    Module.finrank F (annihilator (PnBracket F γ m)) = m + 1 := by
  let e : annihilator (PnBracket F γ m) ≃ₗ[F] F × (Fin m → F) :=
    { toFun := fun u ↦ (u.1.1.coords 3, u.1.2.coords)
      invFun := fun q ↦ ⟨(⟨![0, 0, 0, q.1]⟩, ⟨q.2⟩), mem_annihilator_iff.mpr ⟨rfl, rfl, rfl⟩⟩
      left_inv := fun u ↦ Subtype.ext <| Prod.ext (by
        obtain ⟨h0, h1, h2⟩ := mem_annihilator_iff.mp u.2
        ext i; fin_cases i <;> simp [h0, h1, h2]) rfl
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun, add_comm]

/-- The Lie center of `Pn F γ m` has dimension `m + 1`. -/
@[simp]
theorem finrank_lieCenter :
    Module.finrank F (lieCenter (PnBracket F γ m)) = m + 1 := by
  rw [← annihilator_eq_lieCenter, finrank_annihilator]

/-- The maximal dimension of a Lie-abelian ideal of `Pn F γ m` is `m + 1`. -/
@[simp]
theorem betaL_eq : betaL F (PnBracket F γ m) = m + 1 := by
  rw [betaL_eq_lieAlgebra_beta F (isPoissonBracket_PnBracket F γ m),
    LieAlgebra.beta_congr F (lieAlgEquiv F γ m)]
  exact LieAlgebra.beta_prod_abelianLie
    ((_root_.LieAlgebra.hasTrivialRadical_iff_no_abelian_ideals F (LieAlgebra.L1 F γ)).mp
      inferInstance) (m + 1)

/-- The maximal dimension of an abelian Poisson ideal of `Pn F γ m` is `m + 1`. -/
@[simp]
theorem beta_eq : beta F (PnBracket F γ m) = m + 1 := by
  refine le_antisymm ((beta_le_betaL F (PnBracket F γ m)).trans (betaL_eq F γ m).le) ?_
  rw [← finrank_annihilator F γ m]
  exact finrank_le_beta F (isIdeal_annihilator_Pn F γ m) (isAbelian_annihilator_Pn F γ m)

end Field

end Pn

section Sl2Plus

/-- Explicit linear equivalence `F × (Fin (k - 1) → F) ≃ₗ[F] (Fin k → F)` sending `(1, 0)` to a
given vector `f₀` with `f₀ i₀ ≠ 0`. -/
private noncomputable def splitFinFunEquiv {F : Type*} [Field F] {k : ℕ} (hk : 1 ≤ k)
    (f₀ : Fin k → F) (i₀ : Fin k) (hi₀ : f₀ i₀ ≠ 0) :
    (F × (Fin (k - 1) → F)) ≃ₗ[F] (Fin k → F) := by
  let eFin : Fin ((k - 1) + 1) ≃ Fin k := finCongr (by omega)
  let σ : Fin ((k - 1) + 1) ≃ Fin k := (Equiv.swap 0 (eFin.symm i₀)).trans eFin
  have hσ0 : σ 0 = i₀ := by simp [σ]
  let pad : (Fin (k - 1) → F) → (Fin ((k - 1) + 1) → F) :=
    fun g ↦ Fin.cases (motive := fun _ ↦ F) 0 g
  refine
    { toFun := fun q j ↦ q.1 * f₀ j + pad q.2 (σ.symm j)
      invFun := fun h ↦
        (h i₀ * (f₀ i₀)⁻¹, fun r ↦ h (σ r.succ) - h i₀ * (f₀ i₀)⁻¹ * f₀ (σ r.succ))
      left_inv := fun q ↦ Prod.ext ?_ ?_
      right_inv := fun h ↦ ?_
      map_add' := fun p q ↦ by
        ext j
        have hpad : pad (p.2 + q.2) (σ.symm j) = pad p.2 (σ.symm j) + pad q.2 (σ.symm j) := by
          dsimp only [pad]
          refine Fin.cases ?_ (fun _ ↦ rfl) (σ.symm j)
          simp
        change (p.1 + q.1) * f₀ j + pad (p.2 + q.2) (σ.symm j) =
          (p.1 * f₀ j + pad p.2 (σ.symm j)) + (q.1 * f₀ j + pad q.2 (σ.symm j))
        rw [hpad]; ring
      map_smul' := fun r q ↦ by
        ext j
        have hpad : pad (r • q.2) (σ.symm j) = r * pad q.2 (σ.symm j) := by
          dsimp only [pad]
          refine Fin.cases ?_ (fun _ ↦ rfl) (σ.symm j)
          simp
        change (r * q.1) * f₀ j + pad (r • q.2) (σ.symm j) =
          r * (q.1 * f₀ j + pad q.2 (σ.symm j))
        rw [hpad]; ring }
  · dsimp only
    have hpad0 : pad q.2 (σ.symm i₀) = 0 := by rw [← hσ0, σ.symm_apply_apply]; rfl
    rw [hpad0, add_zero, mul_assoc, mul_inv_cancel₀ hi₀, mul_one]
  · ext r; dsimp only
    have hpad0 : pad q.2 (σ.symm i₀) = 0 := by rw [← hσ0, σ.symm_apply_apply]; rfl
    have hpadr : pad q.2 (σ.symm (σ r.succ)) = q.2 r := by rw [σ.symm_apply_apply]; rfl
    rw [hpad0, hpadr]; field_simp [hi₀]; ring
  · ext j; dsimp only; have hj : j = σ (σ.symm j) := (σ.apply_symm_apply j).symm
    conv_lhs => rw [hj]
    conv_rhs => rw [hj]
    refine Fin.cases ?_ (fun r ↦ ?_) (σ.symm j)
    · have hp0 : pad (fun r ↦ h (σ r.succ) - h i₀ * (f₀ i₀)⁻¹ * f₀ (σ r.succ))
          (σ.symm (σ 0)) = 0 := by rw [σ.symm_apply_apply]; rfl
      rw [hp0, hσ0, add_zero, mul_assoc, inv_mul_cancel₀ hi₀, mul_one]
    · have hpr : pad (fun r ↦ h (σ r.succ) - h i₀ * (f₀ i₀)⁻¹ * f₀ (σ r.succ))
          (σ.symm (σ r.succ)) = h (σ r.succ) - h i₀ * (f₀ i₀)⁻¹ * f₀ (σ r.succ) := by
        rw [σ.symm_apply_apply]; rfl
      rw [hpr, add_sub_cancel]

private lemma splitFinFunEquiv_apply_zero {F : Type*} [Field F] {k : ℕ} (hk : 1 ≤ k)
    (f₀ : Fin k → F) (i₀ : Fin k) (hi₀ : f₀ i₀ ≠ 0) (c : F) :
    splitFinFunEquiv hk f₀ i₀ hi₀ (c, 0) = c • f₀ := by
  ext j
  change c * f₀ j + Fin.cases (motive := fun _ ↦ F) 0 0 _ = c * f₀ j
  have h0 : ∀ m : Fin ((k - 1) + 1), Fin.cases (motive := fun _ ↦ F) 0 0 m = 0 :=
    Fin.cases (motive := fun m ↦ Fin.cases (motive := fun _ ↦ F) 0 0 m = 0) rfl (fun _ ↦ rfl)
  rw [h0, add_zero]

section Classification

variable {F P : Type*} [Field F] [NonUnitalCommRing P] [Module F P] [IsScalarTower F P P]

/-- Over any field `F` of arbitrary characteristic, if `(P, *, B)` is a non-trivial Poisson algebra
admitting an abelian subalgebra `A` of codimension two and `P_L ≃ₗ⁅F⁆ L₁(γ) ⊕ F^k`, then `1 ≤ k`
(`4 ≤ dim P`) and `P` is isomorphic as a Poisson algebra to `𝔭ₙ(γ) = 𝔭₄(γ) ⊕ F^{k - 1}`. -/
theorem nonempty_poissonEquiv_Pn_of_lieAlg_equiv_L1Prod {B : P →ₗ[F] P →ₗ[F] P}
    (hB : IsPoissonBracket B) (hnt : IsNonTrivial B) {A : Submodule F P} (hA : IsAbelian B A)
    (hcodim : Module.finrank F A + 2 = Module.finrank F P) {γ : F} {k : ℕ}
    (eL : hB.LieAlg ≃ₗ⁅F⁆ LieAlgebra.L1Prod F γ k) :
    1 ≤ k ∧ Nonempty (PoissonEquiv F B (PnBracket F γ (k - 1))) := by
  have hmul_smul : ∀ (c : F) (x y : P), x * (c • y) = c • (x * y) := fun c x y ↦ by
    rw [mul_comm, smul_mul_assoc, mul_comm]
  let eP : LieAlgebra.L1Prod F γ k ≃ₗ[F] P := eL.symm.toLinearEquiv.trans LiePart.toLinearEquiv
  have hB_eP : ∀ u v : LieAlgebra.L1Prod F γ k, B (eP u) (eP v) = eP ⁅u, v⁆ := fun u v ↦
    (congrArg LiePart.val (eL.symm.map_lie (x := u) (y := v))).symm
  have hdimP : Module.finrank F P = 3 + k :=
    eP.symm.finrank_eq.trans (LieAlgebra.finrank_L1Prod F γ k)
  have hdimA : Module.finrank F A = k + 1 := by omega
  let e₁ : P := eP (LieAlgebra.L1.e1 F γ, 0)
  let e₂ : P := eP (LieAlgebra.L1.e2 F γ, 0)
  let e₃ : P := eP (LieAlgebra.L1.e3 F γ, 0)
  let inrZ : (Fin k → F) →ₗ[F] P :=
    eP.toLinearMap.comp ((LinearMap.inr F (LieAlgebra.L1 F γ) (LieAlgebra.AbelianLie F k)).comp
      (LieAlgebra.AbelianLie.toLinearEquiv F k).symm.toLinearMap)
  have hinrZ_inj : Function.Injective inrZ :=
    eP.injective.comp (Prod.mk_right_injective 0 |>.comp
      (LieAlgebra.AbelianLie.toLinearEquiv F k).symm.injective)
  let Z : Submodule F P := LinearMap.range inrZ
  let eZ0 : (Fin k → F) ≃ₗ[F] Z := LinearEquiv.ofInjective inrZ hinrZ_inj
  have hdimZ : Module.finrank F Z = k := eZ0.symm.finrank_eq.trans (Module.finrank_fin_fun F)
  have hBZ_left : ∀ z ∈ Z, ∀ y : P, B z y = 0 := by
    rintro _ ⟨f, rfl⟩ y; change B (eP (0, ⟨f⟩)) y = 0
    conv_lhs => rw [← eP.apply_symm_apply y]
    rw [hB_eP]; convert map_zero eP; exact Prod.ext (zero_lie _) rfl
  have hBZ_right : ∀ x : P, ∀ z ∈ Z, B x z = 0 := fun x z hz ↦ by
    rw [hB.skew x z, hBZ_left z hz x, neg_zero]
  have hBe₁e₂ : B e₁ e₂ = e₂ := by
    change B (eP _) (eP _) = eP _; rw [hB_eP]; congr 1
    exact Prod.ext LieAlgebra.L1.lie_e1_e2 rfl
  have hBe₁e₃ : B e₁ e₃ = γ • e₂ - e₃ := by
    change B (eP _) (eP _) = γ • eP _ - eP _
    rw [hB_eP, ← map_smul, ← map_sub]; congr 1
    exact Prod.ext LieAlgebra.L1.lie_e1_e3 (by simp)
  have hBe₂e₃ : B e₂ e₃ = e₁ := by
    change B (eP _) (eP _) = eP _; rw [hB_eP]; congr 1
    exact Prod.ext LieAlgebra.L1.lie_e2_e3 rfl
  let cL : P →ₗ[F] LieAlgebra.L1 F γ :=
    (LinearMap.fst F (LieAlgebra.L1 F γ) (LieAlgebra.AbelianLie F k)).comp eP.symm.toLinearMap
  have hcL_Z : ∀ z ∈ Z, cL z = 0 := by
    rintro _ ⟨f, rfl⟩; change (eP.symm (eP (0, ⟨f⟩))).1 = 0; rw [eP.symm_apply_apply]
  have hcL_e₁ : cL e₁ = LieAlgebra.L1.e1 F γ := by
    change (eP.symm (eP _)).1 = _; rw [eP.symm_apply_apply]
  have hcL_e₂ : cL e₂ = LieAlgebra.L1.e2 F γ := by
    change (eP.symm (eP _)).1 = _; rw [eP.symm_apply_apply]
  have hcL_e₃ : cL e₃ = LieAlgebra.L1.e3 F γ := by
    change (eP.symm (eP _)).1 = _; rw [eP.symm_apply_apply]
  have hdecomp : ∀ u : P,
      u - (cL u).coords 0 • e₁ - (cL u).coords 1 • e₂ - (cL u).coords 2 • e₃ ∈ Z := fun u ↦ by
    refine ⟨(eP.symm u).2.coords, eP.symm.injective ?_⟩
    have he₁' : eP.symm e₁ = (LieAlgebra.L1.e1 F γ, 0) := eP.symm_apply_apply _
    have he₂' : eP.symm e₂ = (LieAlgebra.L1.e2 F γ, 0) := eP.symm_apply_apply _
    have he₃' : eP.symm e₃ = (LieAlgebra.L1.e3 F γ, 0) := eP.symm_apply_apply _
    have hinr : eP.symm (inrZ (eP.symm u).2.coords) = (0, (eP.symm u).2) := eP.symm_apply_apply _
    simp only [cL, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.fst_apply,
      map_sub, map_smul, he₁', he₂', he₃', hinr]
    exact Prod.ext (by ext i; fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail]) (by simp)
  let A_L : LieSubalgebra F (LieAlgebra.L1Prod F γ k) :=
    { toSubmodule := A.map eP.symm.toLinearMap
      lie_mem' := fun {u v} hu hv ↦ by
        rcases Submodule.mem_map.mp hu with ⟨x, hx, rfl⟩
        rcases Submodule.mem_map.mp hv with ⟨y, hy, rfl⟩
        refine Submodule.mem_map.mpr ⟨0, A.zero_mem, eP.injective ?_⟩
        simp only [LinearEquiv.coe_coe, eP.apply_symm_apply, map_zero, ← hB_eP]
        exact (hA x hx y hy).2.symm }
  have hA_L_ab : _root_.IsLieAbelian A_L := ⟨fun u v ↦ Subtype.ext <| eP.injective <| by
    rcases Submodule.mem_map.mp u.2 with ⟨x, hx, hxu⟩
    rcases Submodule.mem_map.mp v.2 with ⟨y, hy, hyv⟩
    simp only [LinearEquiv.coe_coe] at hxu hyv
    change eP ⁅u.1, v.1⁆ = eP 0
    rw [map_zero, ← hB_eP, ← hxu, ← hyv, eP.apply_symm_apply, eP.apply_symm_apply]
    exact (hA x hx y hy).2⟩
  have hdimAL : Module.finrank F A_L = k + 1 :=
    (LinearEquiv.submoduleMap eP.symm A).finrank_eq.symm.trans hdimA
  let π₁ : A_L →ₗ⁅F⁆ LieAlgebra.L1 F γ :=
    { toFun := fun u ↦ u.1.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      map_lie' := rfl }
  have hπ₁_ab : _root_.IsLieAbelian π₁.range := ⟨fun a b ↦ Subtype.ext <| by
    obtain ⟨u, hau⟩ := a.2; obtain ⟨v, hbv⟩ := b.2
    change ⁅a.1, b.1⁆ = 0; rw [← hau, ← hbv]
    change π₁ ⁅u, v⁆ = 0; rw [hA_L_ab.trivial u v, map_zero]⟩
  have hrange_le : Module.finrank F (LinearMap.range π₁.toLinearMap) ≤ 1 := by
    have hle := LieAlgebra.finrank_le_alpha F π₁.range hπ₁_ab
    rwa [LieAlgebra.L1.alpha_eq_one F γ] at hle
  have hrk : Module.finrank F (LinearMap.range π₁.toLinearMap) +
      Module.finrank F (LinearMap.ker π₁.toLinearMap) = k + 1 := by
    simpa [hdimAL] using LinearMap.finrank_range_add_finrank_ker π₁.toLinearMap
  let K : Submodule F P :=
    (LinearMap.ker π₁.toLinearMap).map (eP.toLinearMap.comp A_L.toSubmodule.subtype)
  have hK_le_Z : K ≤ Z := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨u.1.2.coords, congrArg eP (Prod.ext (show (0 : LieAlgebra.L1 F γ) = u.1.1 from hu.symm)
      rfl)⟩
  have hK_le_A : K ≤ A := by
    rintro _ ⟨u, _, rfl⟩
    rcases Submodule.mem_map.mp u.2 with ⟨x, hx, hxu⟩
    simp only [LinearEquiv.coe_coe] at hxu
    change eP u.1 ∈ A; rw [← hxu, eP.apply_symm_apply]; exact hx
  have hdimK : Module.finrank F K = Module.finrank F (LinearMap.ker π₁.toLinearMap) :=
    (Submodule.equivMapOfInjective (eP.toLinearMap.comp A_L.toSubmodule.subtype)
      (eP.injective.comp Subtype.val_injective) (LinearMap.ker π₁.toLinearMap)).finrank_eq.symm
  have hK_eq_Z : K = Z := Submodule.eq_of_le_of_finrank_le hK_le_Z (by omega)
  have hZ_le_A : Z ≤ A := hK_eq_Z ▸ hK_le_A
  have hrange_eq : Module.finrank F (LinearMap.range π₁.toLinearMap) = 1 := by
    have : Module.finrank F K = k := hK_eq_Z ▸ hdimZ
    omega
  obtain ⟨u₀, hu₀_mem, hu₀_ne⟩ : ∃ u₀ ∈ LinearMap.range π₁.toLinearMap, u₀ ≠ 0 := by
    by_contra! hall
    have hbot : LinearMap.range π₁.toLinearMap = ⊥ :=
      eq_bot_iff.mpr fun x hx ↦ (Submodule.mem_bot F).mpr (hall x hx)
    rw [hbot, finrank_bot] at hrange_eq; exact zero_ne_one hrange_eq
  obtain ⟨⟨⟨u₀', w₀⟩, hwA⟩, rfl⟩ := hu₀_mem
  have hw₀A : eP (u₀', 0) ∈ A := by
    rcases Submodule.mem_map.mp hwA with ⟨x, hx, hxu⟩
    simp only [LinearEquiv.coe_coe] at hxu
    have hsub : eP (u₀', 0) = x - eP (0, w₀) := by
      rw [← eP.apply_symm_apply x, hxu, ← map_sub]
      exact congrArg eP (Prod.ext (sub_zero u₀').symm (sub_self w₀).symm)
    rw [hsub]; exact A.sub_mem hx (hZ_le_A ⟨w₀.coords, rfl⟩)
  let lam := u₀'.coords 0; let mu := u₀'.coords 1; let eta := u₀'.coords 2
  have hv_mem : lam • e₁ + mu • e₂ + eta • e₃ ∈ A := by
    have heq : lam • e₁ + mu • e₂ + eta • e₃ = eP (u₀', 0) := by
      simp only [e₁, e₂, e₃, ← map_smul, ← map_add]
      exact congrArg eP (Prod.ext (LieAlgebra.L1.coords_eq_sum u₀').symm (by simp))
    rwa [heq]
  have hv_ne : lam ≠ 0 ∨ mu ≠ 0 ∨ eta ≠ 0 := by
    by_contra! h0; apply hu₀_ne; change u₀' = 0
    ext i; fin_cases i
    · exact h0.1
    · exact h0.2.1
    · exact h0.2.2
  have hBmulZ_left : ∀ x y : P, ∀ z ∈ Z, B (x * z) y = B x y * z := fun x y z hz ↦ by
    rw [hB.leibniz_left x z y, hBZ_left z hz y, mul_zero, add_zero]
  have hBmulZ_right : ∀ x y : P, ∀ z ∈ Z, B x (y * z) = B x y * z := fun x y z hz ↦ by
    rw [hB.leibniz_right x y z, hBZ_right x z hz, mul_zero, add_zero]
  have heZ_mul : ∀ z ∈ Z, e₁ * z = 0 ∧ e₂ * z = 0 ∧ e₃ * z = 0 := fun z hz ↦ by
    have hvz : lam • (e₁ * z) + mu • (e₂ * z) + eta • (e₃ * z) = 0 := by
      simpa [add_mul, smul_mul_assoc] using (isAbelian_iff.mp hA _ hv_mem z (hZ_le_A hz)).1
    have heq1 : lam • (e₂ * z) = eta • (e₁ * z) := by
      have h0 : B (lam • (e₁ * z) + mu • (e₂ * z) + eta • (e₃ * z)) e₂ = 0 := by
        rw [hvz, map_zero, LinearMap.zero_apply]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        hBmulZ_left _ _ z hz, hBe₁e₂, hB.apply_self, zero_mul, smul_zero, add_zero,
        hB.skew e₃ e₂, hBe₂e₃, neg_mul, smul_neg] at h0
      exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h0)
    have heq2 : eta • (e₃ * z) = (mu + eta * γ) • (e₂ * z) := by
      have h0 : B e₁ (lam • (e₁ * z) + mu • (e₂ * z) + eta • (e₃ * z)) = 0 := by
        rw [hvz, map_zero]
      simp only [map_add, map_smul, hBmulZ_right _ _ z hz, hB.apply_self, zero_mul, smul_zero,
        zero_add, hBe₁e₂, hBe₁e₃, sub_mul, smul_mul_assoc, smul_sub, smul_smul] at h0
      exact (eq_of_sub_eq_zero (by rw [← add_sub_assoc, ← add_smul] at h0; exact h0)).symm
    have heq3 : lam • (e₃ * z) = mu • (e₁ * z) + (lam * γ) • (e₂ * z) := by
      have h0 : B (lam • (e₁ * z) + mu • (e₂ * z) + eta • (e₃ * z)) e₃ = 0 := by
        rw [hvz, map_zero, LinearMap.zero_apply]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        hBmulZ_left _ _ z hz, hBe₁e₃, hBe₂e₃, hB.apply_self, zero_mul, smul_zero, add_zero,
        sub_mul, smul_mul_assoc, smul_sub, smul_smul] at h0
      exact eq_of_sub_eq_zero (by
        calc lam • (e₃ * z) - (mu • (e₁ * z) + (lam * γ) • (e₂ * z))
            = -((lam * γ) • (e₂ * z) - lam • (e₃ * z) + mu • (e₁ * z)) := by abel
          _ = 0 := by rw [h0, neg_zero])
    by_cases hlam : lam ≠ 0
    · have he₂z : e₂ * z = (lam⁻¹ * eta) • (e₁ * z) := by
        rw [← inv_smul_smul₀ hlam (e₂ * z), heq1, smul_smul]
      have he₃z_lin : e₃ * z = (lam⁻¹ * mu) • (e₁ * z) + γ • (e₂ * z) := by
        rw [← inv_smul_smul₀ hlam (e₃ * z), heq3, smul_add, smul_smul, smul_smul, ← mul_assoc,
          inv_mul_cancel₀ hlam, one_mul]
      have he₃_id : e₃ = γ • e₂ - B e₁ e₃ := by rw [hBe₁e₃, sub_sub_cancel]
      have he₃z : e₃ * z = 0 := by
        calc e₃ * z = (γ • e₂ - B e₁ e₃) * z := congrArg (· * z) he₃_id
          _ = γ • (e₂ * z) - B e₁ ((lam⁻¹ * mu) • (e₁ * z) + γ • (e₂ * z)) := by
              rw [sub_mul, smul_mul_assoc, ← hBmulZ_right e₁ e₃ z hz, he₃z_lin]
          _ = 0 := by
              rw [map_add, map_smul, map_smul, hBmulZ_right e₁ e₁ z hz, hBmulZ_right e₁ e₂ z hz,
                hB.apply_self, zero_mul, smul_zero, zero_add, hBe₁e₂, sub_self]
      have he₁z : e₁ * z = 0 := by
        rw [← hBe₂e₃, ← hBmulZ_right e₂ e₃ z hz, he₃z, map_zero]
      rw [he₁z, smul_zero] at he₂z; exact ⟨he₁z, he₂z, he₃z⟩
    · push Not at hlam
      by_cases hmu : mu ≠ 0
      · rw [hlam, zero_smul, zero_mul, zero_smul, add_zero] at heq3
        have he₁z : e₁ * z = 0 := (smul_eq_zero.mp heq3.symm).resolve_left hmu
        have he₂z : e₂ * z = 0 := by
          rw [← hBe₁e₂, ← hBmulZ_left e₁ e₂ z hz, he₁z, map_zero, LinearMap.zero_apply]
        have he₃z : e₃ * z = 0 := by
          have he₃_id : e₃ = γ • e₂ - B e₁ e₃ := by rw [hBe₁e₃, sub_sub_cancel]
          calc e₃ * z = (γ • e₂ - B e₁ e₃) * z := congrArg (· * z) he₃_id
            _ = γ • (e₂ * z) - B (e₁ * z) e₃ := by
                rw [sub_mul, smul_mul_assoc, ← hBmulZ_left e₁ e₃ z hz]
            _ = 0 := by rw [he₂z, he₁z, smul_zero, map_zero, LinearMap.zero_apply, sub_zero]
        exact ⟨he₁z, he₂z, he₃z⟩
      · push Not at hmu
        have heta : eta ≠ 0 := hv_ne.elim (absurd hlam) (·.elim (absurd hmu) id)
        rw [hlam, zero_smul] at heq1
        have he₁z : e₁ * z = 0 := (smul_eq_zero.mp heq1.symm).resolve_left heta
        have he₂z : e₂ * z = 0 := by
          rw [← hBe₁e₂, ← hBmulZ_left e₁ e₂ z hz, he₁z, map_zero, LinearMap.zero_apply]
        rw [he₂z, smul_zero] at heq2
        exact ⟨he₁z, he₂z, (smul_eq_zero.mp heq2).resolve_left heta⟩
  have hmulZ_right : ∀ x : P, ∀ z ∈ Z, x * z = 0 := fun x z hz ↦ by
    let zx := x - (cL x).coords 0 • e₁ - (cL x).coords 1 • e₂ - (cL x).coords 2 • e₃
    have hx_eq : x = (cL x).coords 0 • e₁ + (cL x).coords 1 • e₂ + (cL x).coords 2 • e₃ + zx := by
      dsimp only [zx]; abel
    obtain ⟨h1, h2, h3⟩ := heZ_mul z hz
    have hzz : zx * z = 0 := (isAbelian_iff.mp hA zx (hZ_le_A (hdecomp x)) z (hZ_le_A hz)).1
    rw [hx_eq, add_mul, add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
      h1, h2, h3, hzz]; simp
  have hmulZ_left : ∀ z ∈ Z, ∀ x : P, z * x = 0 := fun z hz x ↦ by
    rw [mul_comm, hmulZ_right x z hz]
  have hB_e₁_apply : ∀ u : P,
      B e₁ u = ((cL u).coords 1 + γ * (cL u).coords 2) • e₂ - (cL u).coords 2 • e₃ := fun u ↦ by
    let zu := u - (cL u).coords 0 • e₁ - (cL u).coords 1 • e₂ - (cL u).coords 2 • e₃
    have hu_eq : u = (cL u).coords 0 • e₁ + (cL u).coords 1 • e₂ + (cL u).coords 2 • e₃ + zu := by
      dsimp only [zu]; abel
    conv_lhs => rw [hu_eq]
    simp only [map_add, map_smul, hB.apply_self, hBe₁e₂, hBe₁e₃, hBZ_right e₁ zu (hdecomp u),
      smul_zero, zero_add, add_zero, smul_sub, smul_smul]
    rw [mul_comm _ γ, add_smul]; abel
  have hBe₁_e₁e₁ : B e₁ (e₁ * e₁) = 0 := by
    rw [hB.leibniz_right e₁ e₁ e₁, hB.apply_self, zero_mul, mul_zero, add_zero]
  have hcL_e₁e₁_2 : (cL (e₁ * e₁)).coords 2 = 0 := by
    have h := hB_e₁_apply (e₁ * e₁); rw [hBe₁_e₁e₁] at h
    simpa [hcL_e₂, hcL_e₃] using (congrFun (congrArg LieAlgebra.L1.coords (congrArg cL h)) 2).symm
  have hcL_e₁e₁_1 : (cL (e₁ * e₁)).coords 1 = 0 := by
    have h := hB_e₁_apply (e₁ * e₁)
    rw [hBe₁_e₁e₁, hcL_e₁e₁_2, mul_zero, add_zero, zero_smul, sub_zero] at h
    simpa [hcL_e₂] using (congrFun (congrArg LieAlgebra.L1.coords (congrArg cL h)) 1).symm
  let lam₁ : F := (cL (e₁ * e₁)).coords 0
  let a₁ : P := e₁ * e₁ - lam₁ • e₁
  have ha₁Z : a₁ ∈ Z := by simpa [a₁, lam₁, hcL_e₁e₁_1, hcL_e₁e₁_2] using hdecomp (e₁ * e₁)
  have he₁e₁_eq : e₁ * e₁ = lam₁ • e₁ + a₁ := by dsimp only [a₁]; abel
  have he₁e₂_self : B e₁ (e₁ * e₂) = e₁ * e₂ := by
    rw [hB.leibniz_right e₁ e₁ e₂, hB.apply_self, zero_mul, zero_add, hBe₁e₂]
  let lam₂ : F := (cL (e₁ * e₂)).coords 1 + γ * (cL (e₁ * e₂)).coords 2
  let lam₃ : F := -(cL (e₁ * e₂)).coords 2
  have he₁e₂_eq : e₁ * e₂ = lam₂ • e₂ + lam₃ • e₃ := by
    rw [← he₁e₂_self, hB_e₁_apply (e₁ * e₂)]; dsimp only [lam₂, lam₃]
    rw [neg_smul, sub_eq_add_neg]
  have he₂e₂_eq : e₂ * e₂ = (-lam₃) • e₁ := by
    calc e₂ * e₂ = B e₁ e₂ * e₂ := by rw [hBe₁e₂]
      _ = B (e₁ * e₂) e₂ - e₁ * B e₂ e₂ := eq_sub_of_add_eq (hB.leibniz_left e₁ e₂ e₂).symm
      _ = B (lam₂ • e₂ + lam₃ • e₃) e₂ := by rw [hB.apply_self, mul_zero, sub_zero, he₁e₂_eq]
      _ = (-lam₃) • e₁ := by
          rw [map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
            LinearMap.smul_apply, hB.apply_self, smul_zero, zero_add, hB.skew e₃ e₂, hBe₂e₃,
            smul_neg, ← neg_smul]
  have hBe₁_e₂e₃ : B e₁ (e₂ * e₃) = γ • (e₂ * e₂) := by
    rw [hB.leibniz_right e₁ e₂ e₃, hBe₁e₂, hBe₁e₃, mul_sub, hmul_smul]; abel
  have hcL_e₂e₃_2 : (cL (e₂ * e₃)).coords 2 = 0 := by
    have h := hB_e₁_apply (e₂ * e₃); rw [hBe₁_e₂e₃, he₂e₂_eq, smul_smul] at h
    simpa [hcL_e₁, hcL_e₂, hcL_e₃] using
      (congrFun (congrArg LieAlgebra.L1.coords (congrArg cL h)) 2).symm
  have hcL_e₂e₃_1 : (cL (e₂ * e₃)).coords 1 = 0 := by
    have h := hB_e₁_apply (e₂ * e₃)
    rw [hBe₁_e₂e₃, he₂e₂_eq, smul_smul, hcL_e₂e₃_2, mul_zero, add_zero, zero_smul, sub_zero] at h
    simpa [hcL_e₁, hcL_e₂] using (congrFun (congrArg LieAlgebra.L1.coords (congrArg cL h)) 1).symm
  let lam₆ : F := (cL (e₂ * e₃)).coords 0
  let a₂ : P := e₂ * e₃ - lam₆ • e₁
  have ha₂Z : a₂ ∈ Z := by simpa [a₂, lam₆, hcL_e₂e₃_1, hcL_e₂e₃_2] using hdecomp (e₂ * e₃)
  have he₂e₃_eq : e₂ * e₃ = lam₆ • e₁ + a₂ := by dsimp only [a₂]; abel
  have he₁e₂_alt : e₁ * e₂ = (-lam₆) • e₂ := by
    calc e₁ * e₂ = B e₂ (e₂ * e₃) - B e₂ e₂ * e₃ := by
            rw [← hBe₂e₃, mul_comm]; exact eq_sub_of_add_eq' (hB.leibniz_right e₂ e₂ e₃).symm
      _ = B e₂ (lam₆ • e₁ + a₂) := by rw [hB.apply_self, zero_mul, sub_zero, he₂e₃_eq]
      _ = (-lam₆) • e₂ := by
          rw [map_add, map_smul, hBZ_right e₂ a₂ ha₂Z, add_zero, hB.skew e₂ e₁, hBe₁e₂,
            smul_neg, neg_smul]
  have hlam₃_zero : lam₃ = 0 := by
    have h := he₁e₂_eq.symm.trans he₁e₂_alt
    simpa [hcL_e₂, hcL_e₃] using congrFun (congrArg LieAlgebra.L1.coords (congrArg cL h)) 2
  have hlam₆_eq : lam₆ = -lam₂ := by
    have h := he₁e₂_eq.symm.trans he₁e₂_alt
    rw [hlam₃_zero, zero_smul, add_zero] at h
    have h' : lam₂ = -lam₆ := by
      simpa [hcL_e₂] using congrFun (congrArg LieAlgebra.L1.coords (congrArg cL h)) 1
    rw [h', neg_neg]
  rw [hlam₃_zero, neg_zero, zero_smul] at he₂e₂_eq
  rw [hlam₃_zero, zero_smul, add_zero] at he₁e₂_eq
  rw [hlam₆_eq] at he₂e₃_eq
  have he₁e₃_eq : e₁ * e₃ = (-(lam₂ * γ)) • e₂ + lam₂ • e₃ := by
    calc e₁ * e₃ = B (e₂ * e₃) e₃ - e₂ * B e₃ e₃ := by
            rw [← hBe₂e₃]; exact eq_sub_of_add_eq (hB.leibniz_left e₂ e₃ e₃).symm
      _ = B ((-lam₂) • e₁ + a₂) e₃ := by rw [hB.apply_self, mul_zero, sub_zero, he₂e₃_eq]
      _ = (-(lam₂ * γ)) • e₂ + lam₂ • e₃ := by
          rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hBZ_left a₂ ha₂Z e₃,
            add_zero, hBe₁e₃, smul_sub, smul_smul, neg_mul, neg_smul, neg_smul, sub_eq_add_neg,
            neg_neg]
  have hrel_a : lam₂ • e₁ = (lam₁ + lam₂) • e₁ + (a₁ - a₂) := by
    have hleib := hB.leibniz_left e₂ e₁ e₃
    rw [mul_comm e₂ e₁, he₁e₂_eq, map_smul, LinearMap.smul_apply, hBe₂e₃, hBe₁e₃, he₁e₁_eq,
      mul_sub, hmul_smul, he₂e₂_eq, smul_zero, zero_sub, he₂e₃_eq] at hleib
    calc lam₂ • e₁ = lam₁ • e₁ + a₁ + -((-lam₂) • e₁ + a₂) := hleib
      _ = (lam₁ + lam₂) • e₁ + (a₁ - a₂) := by rw [add_smul, neg_smul]; abel
  have hlam₁_zero : lam₁ = 0 := by
    have h0 : lam₁ • e₁ + (a₁ - a₂) = 0 := by
      have h1 : lam₁ • e₁ + (a₁ - a₂) = ((lam₁ + lam₂) • e₁ + (a₁ - a₂)) - lam₂ • e₁ := by
        rw [add_smul]; abel
      rw [h1, ← hrel_a, sub_self]
    have hza : cL (a₁ - a₂) = 0 := hcL_Z (a₁ - a₂) (Z.sub_mem ha₁Z ha₂Z)
    simpa [map_add, map_smul, hza, hcL_e₁] using
      congrFun (congrArg LieAlgebra.L1.coords (congrArg cL h0)) 0
  have ha₂_eq_a₁ : a₂ = a₁ := by
    rw [hlam₁_zero, zero_add] at hrel_a
    exact (sub_eq_zero.mp (add_left_cancel (hrel_a.symm.trans (add_zero _).symm))).symm
  rw [hlam₁_zero, zero_smul, zero_add] at he₁e₁_eq
  rw [ha₂_eq_a₁] at he₂e₃_eq
  have hlam₂_zero : lam₂ = 0 := by
    have hassoc : (e₂ * e₃) * e₁ = e₂ * (e₁ * e₃) := by rw [mul_assoc, mul_comm e₃ e₁]
    have hlhs : (e₂ * e₃) * e₁ = (-lam₂) • a₁ := by
      rw [he₂e₃_eq, add_mul, smul_mul_assoc, he₁e₁_eq, hmulZ_left a₁ ha₁Z e₁, add_zero]
    have hrhs : e₂ * (e₁ * e₃) = (-(lam₂ * lam₂)) • e₁ + lam₂ • a₁ := by
      rw [he₁e₃_eq, mul_add, hmul_smul, hmul_smul, he₂e₂_eq, smul_zero, zero_add, he₂e₃_eq,
        smul_add, smul_smul, mul_neg]
    rw [hlhs, hrhs] at hassoc
    have hza : cL a₁ = 0 := hcL_Z a₁ ha₁Z
    have hsq : -(lam₂ * lam₂) = 0 := by
      simpa [map_add, map_smul, map_neg, hza, hcL_e₁] using
        (congrFun (congrArg LieAlgebra.L1.coords (congrArg cL hassoc)) 0).symm
    exact mul_self_eq_zero.mp (neg_eq_zero.mp hsq)
  rw [hlam₂_zero, zero_smul] at he₁e₂_eq
  simp only [hlam₂_zero, zero_mul, neg_zero, zero_smul, zero_add] at he₁e₃_eq he₂e₃_eq
  have he₃e₃_eq : e₃ * e₃ = γ • a₁ := by
    have h0 : B (e₁ * e₃) e₃ = 0 := by rw [he₁e₃_eq, map_zero, LinearMap.zero_apply]
    rw [hB.leibniz_left e₁ e₃ e₃, hB.apply_self, mul_zero, add_zero, hBe₁e₃, sub_mul,
      smul_mul_assoc, he₂e₃_eq] at h0
    exact (sub_eq_zero.mp h0).symm
  have ha₁_ne : a₁ ≠ 0 := fun ha0 ↦ by
    obtain ⟨⟨x, y, hxy⟩, -⟩ := hnt
    apply hxy
    let zx := x - (cL x).coords 0 • e₁ - (cL x).coords 1 • e₂ - (cL x).coords 2 • e₃
    let zy := y - (cL y).coords 0 • e₁ - (cL y).coords 1 • e₂ - (cL y).coords 2 • e₃
    have hx_eq : x = (cL x).coords 0 • e₁ + (cL x).coords 1 • e₂ + (cL x).coords 2 • e₃ + zx := by
      dsimp only [zx]; abel
    have hy_eq : y = (cL y).coords 0 • e₁ + (cL y).coords 1 • e₂ + (cL y).coords 2 • e₃ + zy := by
      dsimp only [zy]; abel
    rw [hx_eq, hy_eq, add_mul, hmulZ_left zx (hdecomp x) _, add_zero, mul_add,
      hmulZ_right _ zy (hdecomp y), add_zero]
    have he₂e₁ : e₂ * e₁ = 0 := by rw [mul_comm, he₁e₂_eq]
    have he₃e₁ : e₃ * e₁ = 0 := by rw [mul_comm, he₁e₃_eq]
    have he₃e₂ : e₃ * e₂ = a₁ := by rw [mul_comm, he₂e₃_eq]
    simp only [add_mul, mul_add, smul_mul_assoc, hmul_smul, he₁e₁_eq, he₁e₂_eq, he₁e₃_eq,
      he₂e₁, he₂e₂_eq, he₂e₃_eq, he₃e₁, he₃e₂, he₃e₃_eq, ha0, smul_zero, add_zero]
  let f₀ : Fin k → F := eZ0.symm ⟨a₁, ha₁Z⟩
  have hf₀_ne : f₀ ≠ 0 := fun hf0 ↦ ha₁_ne <| by
    have h := congrArg Subtype.val (eZ0.apply_symm_apply ⟨a₁, ha₁Z⟩)
    change (eZ0 f₀).1 = a₁ at h; rw [hf0, map_zero] at h; exact h.symm
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin k, f₀ i₀ ≠ 0 := Function.ne_iff.mp hf₀_ne
  have hk_pos : 1 ≤ k := Nat.succ_le_of_lt i₀.pos
  refine ⟨hk_pos, ?_⟩
  let eSplit := splitFinFunEquiv hk_pos f₀ i₀ hi₀
  let ePack : Pn F γ (k - 1) ≃ₗ[F] LieAlgebra.L1Prod F γ k :=
    { toFun := fun u ↦ (⟨![u.1.coords 0, u.1.coords 1, u.1.coords 2]⟩,
        ⟨eSplit (u.1.coords 3, u.2.coords)⟩)
      invFun := fun p ↦ let q := eSplit.symm p.2.coords
        (⟨![p.1.coords 0, p.1.coords 1, p.1.coords 2, q.1]⟩, ⟨q.2⟩)
      left_inv := fun u ↦ by
        dsimp only; rw [eSplit.symm_apply_apply]
        exact Prod.ext (by ext i; fin_cases i <;> rfl) rfl
      right_inv := fun p ↦ Prod.ext (by ext i; fin_cases i <;> rfl)
        (LieAlgebra.AbelianLie.ext (eSplit.apply_symm_apply p.2.coords))
      map_add' := fun u v ↦ Prod.ext (by ext i; fin_cases i <;> rfl)
        (LieAlgebra.AbelianLie.ext
          (eSplit.map_add (u.1.coords 3, u.2.coords) (v.1.coords 3, v.2.coords)))
      map_smul' := fun r u ↦ Prod.ext (by ext i; fin_cases i <;> rfl)
        (LieAlgebra.AbelianLie.ext (eSplit.map_smul r (u.1.coords 3, u.2.coords))) }
  let φ : Pn F γ (k - 1) ≃ₗ[F] P := ePack.trans eP
  have hφ_decomp : ∀ u : Pn F γ (k - 1),
      φ u = u.1.coords 0 • e₁ + u.1.coords 1 • e₂ + u.1.coords 2 • e₃ +
        inrZ (eSplit (u.1.coords 3, u.2.coords)) := fun u ↦ by
    have hp : ePack u = u.1.coords 0 • (LieAlgebra.L1.e1 F γ, 0) +
        u.1.coords 1 • (LieAlgebra.L1.e2 F γ, 0) + u.1.coords 2 • (LieAlgebra.L1.e3 F γ, 0) +
        (0, ⟨eSplit (u.1.coords 3, u.2.coords)⟩) :=
      Prod.ext (by ext i; fin_cases i <;> simp [ePack]) (by simp [ePack])
    change eP (ePack u) = _
    rw [hp, map_add, map_add, map_add, map_smul, map_smul, map_smul]; rfl
  have hinrZ_f₀ : inrZ f₀ = a₁ := congrArg Subtype.val (eZ0.apply_symm_apply ⟨a₁, ha₁Z⟩)
  let eqvInv : PoissonEquiv F (PnBracket F γ (k - 1)) B :=
    { toLinearEquiv := φ
      map_mul' := fun u v ↦ by
        change φ (u * v) = φ u * φ v
        have hmul_uv : φ (u * v) =
            (u.1.coords 0 * v.1.coords 0 + u.1.coords 1 * v.1.coords 2 +
              u.1.coords 2 * v.1.coords 1 + γ * (u.1.coords 2 * v.1.coords 2)) • a₁ := by
          rw [hφ_decomp (u * v)]
          have hc0 : (u * v).1.coords 0 = 0 := rfl
          have hc1 : (u * v).1.coords 1 = 0 := rfl
          have hc2 : (u * v).1.coords 2 = 0 := rfl
          have hc3 : (u * v).1.coords 3 = u.1.coords 0 * v.1.coords 0 +
              u.1.coords 1 * v.1.coords 2 + u.1.coords 2 * v.1.coords 1 +
              γ * (u.1.coords 2 * v.1.coords 2) := rfl
          have h20 : (u * v).2.coords = 0 := rfl
          rw [hc0, hc1, hc2, hc3, h20]; simp only [zero_smul, zero_add]
          dsimp only [eSplit]
          rw [splitFinFunEquiv_apply_zero hk_pos f₀ i₀ hi₀, map_smul, hinrZ_f₀]
        rw [hmul_uv, hφ_decomp u, hφ_decomp v]
        rw [add_mul, hmulZ_left _ ⟨_, rfl⟩ _, add_zero, mul_add, hmulZ_right _ _ ⟨_, rfl⟩,
          add_zero]
        have he₂e₁ : e₂ * e₁ = 0 := by rw [mul_comm, he₁e₂_eq]
        have he₃e₁ : e₃ * e₁ = 0 := by rw [mul_comm, he₁e₃_eq]
        have he₃e₂ : e₃ * e₂ = a₁ := by rw [mul_comm, he₂e₃_eq]
        simp only [add_mul, mul_add, smul_mul_assoc, hmul_smul, he₁e₁_eq, he₁e₂_eq, he₁e₃_eq,
          he₂e₁, he₂e₂_eq, he₂e₃_eq, he₃e₁, he₃e₂, he₃e₃_eq, smul_zero, add_zero, zero_add,
          smul_smul, ← add_smul]
        congr 1; ring
      map_bracket' := fun u v ↦ by
        change eP (ePack (PnBracket F γ (k - 1) u v)) = B (eP (ePack u)) (eP (ePack v))
        rw [hB_eP]; congr 1
        exact Prod.ext (by ext i; fin_cases i <;> rfl) (LieAlgebra.AbelianLie.ext eSplit.map_zero) }
  exact ⟨eqvInv.symm⟩

/-- If `P` is a non-trivial Poisson algebra with a codimension-two abelian subalgebra `A` and
`P_L ≃ₗ⁅F⁆ L₁(γ) ⊕ F^{finrank P - 3}`, then `4 ≤ finrank F P` and
`P ≅ 𝔭ₙ(γ) = 𝔭₄(γ) ⊕ F^{finrank P - 4}`. -/
theorem sl2Plus_classification {B : P →ₗ[F] P →ₗ[F] P} (hB : IsPoissonBracket B)
    (hnt : IsNonTrivial B) {A : Submodule F P} (hA : IsAbelian B A)
    (hcodim : Module.finrank F A + 2 = Module.finrank F P) {γ : F}
    (hL : Nonempty (hB.LieAlg ≃ₗ⁅F⁆ LieAlgebra.L1Prod F γ (Module.finrank F P - 3))) :
    4 ≤ Module.finrank F P ∧
      Nonempty (PoissonEquiv F B (PnBracket F γ (Module.finrank F P - 4))) := by
  obtain ⟨eL⟩ := hL
  have hdim : Module.finrank F P = 3 + (Module.finrank F P - 3) :=
    (LiePart.finrank_liePart (F := F) (B := B) (hself := hB.apply_self)
      (hjac := hB.jacobi)).symm.trans
      (eL.toLinearEquiv.finrank_eq.trans (LieAlgebra.finrank_L1Prod F γ (Module.finrank F P - 3)))
  obtain ⟨hk, heqv⟩ := nonempty_poissonEquiv_Pn_of_lieAlg_equiv_L1Prod hB hnt hA hcodim eL
  refine ⟨by omega, ?_⟩
  have hsub : Module.finrank F P - 3 - 1 = Module.finrank F P - 4 := by omega
  rwa [hsub] at heqv

/-- Away from characteristic `2`, if `P` is a non-trivial Poisson algebra with a codimension-two
abelian subalgebra `A` and `P_L ≃ₗ⁅F⁆ L₁(γ) ⊕ F^{finrank P - 3}`, then `P` is isomorphic as a
Poisson algebra to `𝔭ₙ(0) = 𝔭₄(0) ⊕ F^{finrank P - 4}`. -/
theorem sl2Plus_classification_zero {B : P →ₗ[F] P →ₗ[F] P} (hB : IsPoissonBracket B)
    (hnt : IsNonTrivial B) {A : Submodule F P} (hA : IsAbelian B A)
    (hcodim : Module.finrank F A + 2 = Module.finrank F P) {γ : F} (hchar : (2 : F) ≠ 0)
    (hL : Nonempty (hB.LieAlg ≃ₗ⁅F⁆ LieAlgebra.L1Prod F γ (Module.finrank F P - 3))) :
    4 ≤ Module.finrank F P ∧
      Nonempty (PoissonEquiv F B (PnBracket F 0 (Module.finrank F P - 4))) := by
  obtain ⟨h4, ⟨e⟩⟩ := sl2Plus_classification hB hnt hA hcodim hL
  exact ⟨h4, ⟨e.trans (Pn.equivZero γ (Module.finrank F P - 4) hchar)⟩⟩

end Classification

end Sl2Plus

end PoissonAlgebra

end Papers.arxiv_2405_05859
