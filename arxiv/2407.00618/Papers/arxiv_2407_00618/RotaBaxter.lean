module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sami Mabrouk, Othmen Ncib, "Superalgebras
   with Homogeneous structures of Lie type", arXiv:2407.00618, https://arxiv.org/abs/2407.00618.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2407_00618/README.md.
-/

public import Papers.arxiv_2407_00618.Defs
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp

/-!
# Rota-Baxter Operators on Super-Lie Superalgebras

This module formalizes Section 3 of Mabrouk and Ncib (`arXiv:2407.00618v1`): left and right
Rota-Baxter operators of arbitrary parity on Super-Lie superalgebras, the induced
Super-left-symmetric and Super-right-symmetric superalgebra structures, and the explicit
5-dimensional orthosymplectic Lie superalgebra `osp(1|2)` examples.

## Main declarations

- `IsLeftRotaBaxterSuper`: left Rota-Baxter operator of parity `δ` (Definition 3.1).
- `leftRotaBaxterMul`, `isSuperLeftSymmetricSuper_leftRotaBaxterMul`: induced
  Super-left-symmetric superalgebra of parity `δ + γ` (Theorem 3.1).
- `IsRightRotaBaxterSuper`: right Rota-Baxter operator of parity `δ` (Definition 3.2).
- `rightRotaBaxterMul`, `isSuperRightSymmetricSuper_rightRotaBaxterMul`: induced
  Super-right-symmetric superalgebra of parity `δ + γ` (Theorem 3.2).
- `osp12Grading`, `osp12Bracket`, `isSuperLieSuperalgebra_osp12`: the 5-dimensional
  orthosymplectic Lie superalgebra `osp(1|2)` over a field `K` with `NeZero (2 : K)`.
- `osp12RL`, `isLeftRotaBaxterSuper_osp12RL`, `isSuperLeftSymmetricSuper_osp12RL`:
  Example 3.1 (including the corrected signs `E_+ ▷ Y = -(1/2) • G` and `E_+ ▷ F = Y`).
- `osp12RR`, `isRightRotaBaxterSuper_osp12RR`, `isSuperRightSymmetricSuper_osp12RR`:
  Example 3.2.
-/

@[expose] public section

namespace Papers.arxiv_2407_00618

open Superalgebra

/-! ### Section 3.1: Left and right Rota-Baxter operators of arbitrary parity -/

section RotaBaxterGeneral

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable (ℳ : ZMod 2 → Submodule R M)

/-- Definition 3.1: a *left Rota-Baxter operator* of parity `δ : ZMod 2`
on `(M, br)` of parity `γ : ZMod 2` is a homogeneous linear map `Rop : M →ₗ[R] M` of degree `δ`
satisfying `[R(x), R(y)] = R([R(x), y] + (-1)^(δ(j + δ + γ)) [x, R(y)])` for `x ∈ ℳ i`,
`y ∈ ℳ j`. -/
def IsLeftRotaBaxterSuper (γ : ZMod 2) (br : M →ₗ[R] M →ₗ[R] M)
    (δ : ZMod 2) (Rop : M →ₗ[R] M) : Prop :=
  TauCeti.LinearMap.IsHomogeneous Rop ℳ ℳ δ ∧
    ∀ ⦃i j : ZMod 2⦄ ⦃x y : M⦄, x ∈ ℳ i → y ∈ ℳ j →
      br (Rop x) (Rop y) =
        Rop (br (Rop x) y + koszulSign δ (j + δ + γ) • br x (Rop y))

theorem isLeftRotaBaxterSuper_def (γ : ZMod 2) (br : M →ₗ[R] M →ₗ[R] M)
    (δ : ZMod 2) (Rop : M →ₗ[R] M) :
    IsLeftRotaBaxterSuper ℳ γ br δ Rop = (TauCeti.LinearMap.IsHomogeneous Rop ℳ ℳ δ ∧
      ∀ ⦃i j : ZMod 2⦄ ⦃x y : M⦄, x ∈ ℳ i → y ∈ ℳ j →
        br (Rop x) (Rop y) = Rop (br (Rop x) y + koszulSign δ (j + δ + γ) • br x (Rop y))) := rfl

@[simp]
theorem isLeftRotaBaxterSuper_iff {γ : ZMod 2} {br : M →ₗ[R] M →ₗ[R] M}
    {δ : ZMod 2} {Rop : M →ₗ[R] M} :
    IsLeftRotaBaxterSuper ℳ γ br δ Rop ↔ TauCeti.LinearMap.IsHomogeneous Rop ℳ ℳ δ ∧
      ∀ (i j : ZMod 2) (x y : M), x ∈ ℳ i → y ∈ ℳ j →
        br (Rop x) (Rop y) = Rop (br (Rop x) y + koszulSign δ (j + δ + γ) • br x (Rop y)) :=
  ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun _ _ _ _ hx hy ↦ h₂ hx hy⟩,
   fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun _ _ _ _ hx hy ↦ h₂ _ _ _ _ hx hy⟩⟩

/-- Left Rota-Baxter multiplication `x ▷ y = [R(x), y]` (Eq.
`\eqref{grad-Lie-superalg-to-left-symm}`). -/
def leftRotaBaxterMul (br : M →ₗ[R] M →ₗ[R] M) (Rop : M →ₗ[R] M) : M →ₗ[R] M →ₗ[R] M :=
  br.comp Rop

theorem leftRotaBaxterMul_def (br : M →ₗ[R] M →ₗ[R] M) (Rop : M →ₗ[R] M) :
    leftRotaBaxterMul br Rop = br.comp Rop := rfl

@[simp]
theorem leftRotaBaxterMul_apply (br : M →ₗ[R] M →ₗ[R] M) (Rop : M →ₗ[R] M) (x y : M) :
    leftRotaBaxterMul br Rop x y = br (Rop x) y := rfl

/-- Definition 3.2: a *right Rota-Baxter operator* of parity
`δ : ZMod 2` on `(M, br)` of parity `γ : ZMod 2` is a homogeneous linear map `Rop : M →ₗ[R] M`
of degree `δ` satisfying `[R(x), R(y)] = R((-1)^(δ(i + δ + γ)) [R(x), y] + [x, R(y)])` for
`x ∈ ℳ i`, `y ∈ ℳ j`. -/
def IsRightRotaBaxterSuper (γ : ZMod 2) (br : M →ₗ[R] M →ₗ[R] M)
    (δ : ZMod 2) (Rop : M →ₗ[R] M) : Prop :=
  TauCeti.LinearMap.IsHomogeneous Rop ℳ ℳ δ ∧
    ∀ ⦃i j : ZMod 2⦄ ⦃x y : M⦄, x ∈ ℳ i → y ∈ ℳ j →
      br (Rop x) (Rop y) =
        Rop (koszulSign δ (i + δ + γ) • br (Rop x) y + br x (Rop y))

theorem isRightRotaBaxterSuper_def (γ : ZMod 2) (br : M →ₗ[R] M →ₗ[R] M)
    (δ : ZMod 2) (Rop : M →ₗ[R] M) :
    IsRightRotaBaxterSuper ℳ γ br δ Rop = (TauCeti.LinearMap.IsHomogeneous Rop ℳ ℳ δ ∧
      ∀ ⦃i j : ZMod 2⦄ ⦃x y : M⦄, x ∈ ℳ i → y ∈ ℳ j →
        br (Rop x) (Rop y) = Rop (koszulSign δ (i + δ + γ) • br (Rop x) y + br x (Rop y))) := rfl

@[simp]
theorem isRightRotaBaxterSuper_iff {γ : ZMod 2} {br : M →ₗ[R] M →ₗ[R] M}
    {δ : ZMod 2} {Rop : M →ₗ[R] M} :
    IsRightRotaBaxterSuper ℳ γ br δ Rop ↔ TauCeti.LinearMap.IsHomogeneous Rop ℳ ℳ δ ∧
      ∀ (i j : ZMod 2) (x y : M), x ∈ ℳ i → y ∈ ℳ j →
        br (Rop x) (Rop y) = Rop (koszulSign δ (i + δ + γ) • br (Rop x) y + br x (Rop y)) :=
  ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun _ _ _ _ hx hy ↦ h₂ hx hy⟩,
   fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun _ _ _ _ hx hy ↦ h₂ _ _ _ _ hx hy⟩⟩

/-- Right Rota-Baxter multiplication `x ◁ y = [x, R(y)]` (Eq.
`\eqref{grad-Lie-superalg-to-right-symm}`). -/
def rightRotaBaxterMul (br : M →ₗ[R] M →ₗ[R] M) (Rop : M →ₗ[R] M) : M →ₗ[R] M →ₗ[R] M :=
  br.compl₂ Rop

theorem rightRotaBaxterMul_def (br : M →ₗ[R] M →ₗ[R] M) (Rop : M →ₗ[R] M) :
    rightRotaBaxterMul br Rop = br.compl₂ Rop := rfl

@[simp]
theorem rightRotaBaxterMul_apply (br : M →ₗ[R] M →ₗ[R] M) (Rop : M →ₗ[R] M) (x y : M) :
    rightRotaBaxterMul br Rop x y = br x (Rop y) := rfl

private lemma map_units_smul (f : M →ₗ[R] M) (u : ℤˣ) (x : M) : f (u • x) = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma units_smul_smul (u v : ℤˣ) (x : M) : u • (v • x) = (u * v) • x := by
  rw [mul_smul]

private lemma superLie_left_leibniz_hom {γ : ZMod 2} {br : M →ₗ[R] M →ₗ[R] M}
    (hbr : IsSuperLieSuperalgebra ℳ γ br) {i j k : ZMod 2} {x y z : M}
    (hx : x ∈ ℳ i) (hy : y ∈ ℳ j) (hz : z ∈ ℳ k) :
    br (br x y) z = br x (br y z) - shiftedKoszulSign γ i j • br y (br x z) := by
  have hjac := hbr.2.2 hx hy hz
  have h1 : br z x = -(shiftedKoszulSign γ k i • br x z) := hbr.2.1 hz hx
  have h2 : br z (br x y) = -(shiftedKoszulSign γ k (i + j + γ) • br (br x y) z) :=
    hbr.2.1 hz (hbr.1 hx hy)
  rw [h1, h2] at hjac
  simp only [map_neg, map_units_smul, smul_neg] at hjac
  have hs1 : shiftedKoszulSign γ j i * shiftedKoszulSign γ k i =
      shiftedKoszulSign γ i k * shiftedKoszulSign γ i j := by
    simp only [shiftedKoszulSign_def, koszulSign_def]; rw [← uzpow_add, ← uzpow_add]; congr 1; ring
  have hs2 : shiftedKoszulSign γ k j * shiftedKoszulSign γ k (i + j + γ) =
      shiftedKoszulSign γ i k := by
    simp only [shiftedKoszulSign_def, koszulSign_def]; rw [← uzpow_add]; congr 1
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases γ <;> decide
  have hjac' := congr_arg (fun w : M ↦ shiftedKoszulSign γ i k • w) hjac
  simp only [smul_add, smul_neg, smul_zero, units_smul_smul, hs1, hs2] at hjac'
  rw [← mul_assoc, shiftedKoszulSign_mul_self γ i k, one_mul] at hjac'
  simp only [one_smul] at hjac'
  calc br (br x y) z
      = br (br x y) z + 0 := (add_zero _).symm
    _ = br (br x y) z + (br x (br y z) + -(shiftedKoszulSign γ i j • br y (br x z)) +
          -(br (br x y) z)) := by rw [hjac']
    _ = br x (br y z) - shiftedKoszulSign γ i j • br y (br x z) := by abel

private lemma superLie_right_leibniz_hom {γ : ZMod 2} {br : M →ₗ[R] M →ₗ[R] M}
    (hbr : IsSuperLieSuperalgebra ℳ γ br) {i j k : ZMod 2} {x y z : M}
    (hx : x ∈ ℳ i) (hy : y ∈ ℳ j) (hz : z ∈ ℳ k) :
    br (br x y) z = br x (br y z) + shiftedKoszulSign γ j k • br (br x z) y := by
  have hleib := superLie_left_leibniz_hom ℳ hbr hz hx hy
  have h2 : br z x = -(shiftedKoszulSign γ k i • br x z) := hbr.2.1 hz hx
  have h3 : br z y = -(shiftedKoszulSign γ k j • br y z) := hbr.2.1 hz hy
  have h5 : br z (br x y) = -(shiftedKoszulSign γ k (i + j + γ) • br (br x y) z) :=
    hbr.2.1 hz (hbr.1 hx hy)
  have hs1 : shiftedKoszulSign γ k (i + j + γ) * shiftedKoszulSign γ k i =
      shiftedKoszulSign γ j k := by
    simp only [shiftedKoszulSign_def, koszulSign_def]; rw [← uzpow_add]; congr 1
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases γ <;> decide
  have hs2 : shiftedKoszulSign γ k (i + j + γ) * (shiftedKoszulSign γ k i *
      shiftedKoszulSign γ k j) = 1 := by
    simp only [shiftedKoszulSign_def, koszulSign_def]; rw [← uzpow_add, ← uzpow_add]
    rw [show (k + γ) * (i + j + γ + γ) + ((k + γ) * (i + γ) + (k + γ) * (j + γ)) = 0 by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases γ <;> decide]; rfl
  have hbrz : br (br z x) y = -(shiftedKoszulSign γ k i • br (br x z) y) := by
    rw [h2, map_neg, LinearMap.neg_apply, ← LinearMap.flip_apply br (br x z) y,
      ← LinearMap.flip_apply br (_ • _) y, map_units_smul, LinearMap.flip_apply]
  rw [hbrz, h5, h3] at hleib
  simp only [map_neg, map_units_smul, smul_neg, units_smul_smul] at hleib
  have hleib' := congr_arg (fun w : M ↦ shiftedKoszulSign γ k (i + j + γ) • w) hleib
  simp only [smul_neg, smul_sub, units_smul_smul, shiftedKoszulSign_mul_self, one_smul,
    hs1, hs2] at hleib'
  have h0 : -(shiftedKoszulSign γ j k • br (br x z) y) -
      (-(br (br x y) z) - -(br x (br y z))) = 0 := sub_eq_zero.mpr hleib'
  calc br (br x y) z
      = br (br x y) z - 0 := (sub_zero _).symm
    _ = _ := by rw [← h0]; abel

variable [DirectSum.Decomposition ℳ]

private lemma superLie_left_leibniz {γ : ZMod 2} {br : M →ₗ[R] M →ₗ[R] M}
    (hbr : IsSuperLieSuperalgebra ℳ γ br) {i j : ZMod 2} {x y : M} (z : M)
    (hx : x ∈ ℳ i) (hy : y ∈ ℳ j) :
    br (br x y) z = br x (br y z) - shiftedKoszulSign γ i j • br y (br x z) := by
  rw [← proj_zero_add_proj_one ℳ z]; simp only [map_add, smul_add]
  rw [superLie_left_leibniz_hom ℳ hbr hx hy (proj_mem ℳ 0 z),
    superLie_left_leibniz_hom ℳ hbr hx hy (proj_mem ℳ 1 z)]; abel

private lemma superLie_right_leibniz {γ : ZMod 2} {br : M →ₗ[R] M →ₗ[R] M}
    (hbr : IsSuperLieSuperalgebra ℳ γ br) {j k : ZMod 2} (x : M) {y z : M}
    (hy : y ∈ ℳ j) (hz : z ∈ ℳ k) :
    br (br x y) z = br x (br y z) + shiftedKoszulSign γ j k • br (br x z) y := by
  rw [← proj_zero_add_proj_one ℳ x]; simp only [map_add, LinearMap.add_apply, smul_add]
  rw [superLie_right_leibniz_hom ℳ hbr (proj_mem ℳ 0 x) hy hz,
    superLie_right_leibniz_hom ℳ hbr (proj_mem ℳ 1 x) hy hz]; abel

/-- Theorem 3.1: if `(M, br)` is a Super-Lie superalgebra of
parity `γ` and `Rop` is a left Rota-Baxter operator of parity `δ` on `(M, br)`, then
`leftRotaBaxterMul br Rop` defines a Super-left-symmetric superalgebra of parity `δ + γ`. -/
theorem isSuperLeftSymmetricSuper_leftRotaBaxterMul {γ δ : ZMod 2}
    {br : M →ₗ[R] M →ₗ[R] M} {Rop : M →ₗ[R] M}
    (hbr : IsSuperLieSuperalgebra ℳ γ br) (hR : IsLeftRotaBaxterSuper ℳ γ br δ Rop) :
    IsSuperLeftSymmetricSuper ℳ (δ + γ) (leftRotaBaxterMul br Rop) := by
  refine ⟨?_, ?_⟩
  · intro i j x y hx hy
    have heq : i + δ + j + γ = i + j + (δ + γ) := by ring
    simpa [leftRotaBaxterMul_apply, heq] using hbr.1 (hR.1.map_mem hx) hy
  · intro i j x y z hx hy
    have hRx : Rop x ∈ ℳ (i + δ) := hR.1.map_mem hx
    have hRy : Rop y ∈ ℳ (j + δ) := hR.1.map_mem hy
    have hskew : br (Rop y) x = -(shiftedKoszulSign γ (j + δ) i • br x (Rop y)) :=
      hbr.2.1 hRy hx
    have hs1 : shiftedKoszulSign (δ + γ) i j * shiftedKoszulSign γ (j + δ) i =
        koszulSign δ (j + δ + γ) := by
      simp only [shiftedKoszulSign_def, koszulSign_def]; rw [← uzpow_add]; congr 1
      fin_cases i <;> fin_cases j <;> fin_cases δ <;> fin_cases γ <;> decide
    have hs2 : shiftedKoszulSign γ (i + δ) (j + δ) = shiftedKoszulSign (δ + γ) i j := by
      simp only [shiftedKoszulSign_def, koszulSign_def]; congr 1; ring
    have hleib := superLie_left_leibniz ℳ hbr z hRx hRy; rw [hs2] at hleib
    have hRopz : br (Rop (br (Rop y) x)) z =
        -(shiftedKoszulSign γ (j + δ) i • br (Rop (br x (Rop y))) z) := by
      rw [hskew, map_neg, map_units_smul Rop, map_neg, LinearMap.neg_apply,
        ← LinearMap.flip_apply br (Rop (br x (Rop y))) z,
        ← LinearMap.flip_apply br (_ • _) z, map_units_smul, LinearMap.flip_apply]
    have hRB : br (br (Rop x) (Rop y)) z =
        br (Rop (br (Rop x) y)) z + koszulSign δ (j + δ + γ) • br (Rop (br x (Rop y))) z := by
      rw [hR.2 hx hy, map_add, map_add, LinearMap.add_apply, map_units_smul Rop,
        ← LinearMap.flip_apply br (Rop (br x (Rop y))) z,
        ← LinearMap.flip_apply br (_ • _) z, map_units_smul, LinearMap.flip_apply]
    have h0 := sub_eq_zero.mpr (hRB.symm.trans hleib)
    simp only [LinearMap.mulAssociator_apply, leftRotaBaxterMul_apply]
    rw [hRopz, smul_sub, smul_neg, units_smul_smul, hs1]
    calc br (Rop (br (Rop x) y)) z - br (Rop x) (br (Rop y) z)
        = br (Rop (br (Rop x) y)) z - br (Rop x) (br (Rop y) z) - 0 := (sub_zero _).symm
      _ = _ := by rw [← h0]; abel

/-- Theorem 3.2: if `(M, br)` is a Super-Lie superalgebra of
parity `γ` and `Rop` is a right Rota-Baxter operator of parity `δ` on `(M, br)`, then
`rightRotaBaxterMul br Rop` defines a Super-right-symmetric superalgebra of parity `δ + γ`. -/
theorem isSuperRightSymmetricSuper_rightRotaBaxterMul {γ δ : ZMod 2}
    {br : M →ₗ[R] M →ₗ[R] M} {Rop : M →ₗ[R] M}
    (hbr : IsSuperLieSuperalgebra ℳ γ br) (hR : IsRightRotaBaxterSuper ℳ γ br δ Rop) :
    IsSuperRightSymmetricSuper ℳ (δ + γ) (rightRotaBaxterMul br Rop) := by
  refine ⟨?_, ?_⟩
  · intro i j x y hx hy
    have heq : i + (j + δ) + γ = i + j + (δ + γ) := by ring
    simpa [rightRotaBaxterMul_apply, heq] using hbr.1 hx (hR.1.map_mem hy)
  · intro j k x y z hy hz
    have hRy : Rop y ∈ ℳ (j + δ) := hR.1.map_mem hy
    have hRz : Rop z ∈ ℳ (k + δ) := hR.1.map_mem hz
    have hskew : br z (Rop y) = -(shiftedKoszulSign γ k (j + δ) • br (Rop y) z) :=
      hbr.2.1 hz hRy
    have hs1 : shiftedKoszulSign (δ + γ) j k * shiftedKoszulSign γ k (j + δ) =
        koszulSign δ (j + δ + γ) := by
      simp only [shiftedKoszulSign_def, koszulSign_def]; rw [← uzpow_add]; congr 1
      fin_cases j <;> fin_cases k <;> fin_cases δ <;> fin_cases γ <;> decide
    have hs2 : shiftedKoszulSign γ (j + δ) (k + δ) = shiftedKoszulSign (δ + γ) j k := by
      simp only [shiftedKoszulSign_def, koszulSign_def]; congr 1; ring
    have hleib := superLie_right_leibniz ℳ hbr x hRy hRz; rw [hs2] at hleib
    have hRopz : Rop (br z (Rop y)) = -(shiftedKoszulSign γ k (j + δ) • Rop (br (Rop y) z)) := by
      rw [hskew, map_neg, map_units_smul Rop]
    have hRB : br x (br (Rop y) (Rop z)) =
        koszulSign δ (j + δ + γ) • br x (Rop (br (Rop y) z)) + br x (Rop (br y (Rop z))) := by
      rw [hR.2 hy hz, map_add, map_units_smul Rop, map_add, map_units_smul (br x)]
    have hleibRB := hleib; rw [hRB] at hleibRB
    have h0 := sub_eq_zero.mpr hleibRB
    simp only [LinearMap.mulAssociator_apply, rightRotaBaxterMul_apply]
    rw [hRopz, map_neg, map_units_smul (br x), sub_neg_eq_add, smul_add, units_smul_smul, hs1]
    calc br (br x (Rop y)) (Rop z) - br x (Rop (br y (Rop z)))
        = br (br x (Rop y)) (Rop z) - br x (Rop (br y (Rop z))) - 0 := (sub_zero _).symm
      _ = _ := by rw [← h0]; abel

end RotaBaxterGeneral

/-! ### Section 3.2: Examples 3.1 and 3.2 on the orthosymplectic Lie superalgebra `osp(1|2)` -/

private lemma fin5_ext {α : Type*} {f g : Fin 5 → α}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) (h3 : f 3 = g 3) (h4 : f 4 = g 4) :
    f = g := by
  ext i; fin_cases i <;> assumption

private lemma forall_fin5_iff (P : Fin 5 → Prop) :
    (∀ k : Fin 5, P k) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3, h 4⟩, fun ⟨h0, h1, h2, h3, h4⟩ k ↦ by
    fin_cases k <;> assumption⟩

section Osp12

variable (K : Type*) [Field K]

/-- Parities `![0, 0, 0, 1, 1]` of the standard basis `{Y, F, G, E_+, E_-}` of `osp(1|2)`. -/
def osp12Parity : Fin 5 → ZMod 2 := ![0, 0, 0, 1, 1]

/-- Standard basis vectors `0 ↦ Y`, `1 ↦ F`, `2 ↦ G`, `3 ↦ E_+`, `4 ↦ E_-` of `osp(1|2)`. -/
def osp12Basis (i : Fin 5) : Fin 5 → K := Pi.single i 1

/-- Basis element `Y` of `osp(1|2)_0`. -/
def osp12Y : Fin 5 → K := osp12Basis K 0
/-- Basis element `F` of `osp(1|2)_0`. -/
def osp12F : Fin 5 → K := osp12Basis K 1
/-- Basis element `G` of `osp(1|2)_0`. -/
def osp12G : Fin 5 → K := osp12Basis K 2
/-- Basis element `E_+` of `osp(1|2)_1`. -/
def osp12Ep : Fin 5 → K := osp12Basis K 3
/-- Basis element `E_-` of `osp(1|2)_1`. -/
def osp12Em : Fin 5 → K := osp12Basis K 4

/-- The `ZMod 2`-grading `osp(1|2) = osp(1|2)_0 ⊕ osp(1|2)_1` on `Fin 5 → K`. -/
def osp12Grading (p : ZMod 2) : Submodule K (Fin 5 → K) where
  carrier := {v | ∀ i : Fin 5, osp12Parity i ≠ p → v i = 0}
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  zero_mem' _ _ := rfl
  smul_mem' c _ hv i hi := by simp [hv i hi]

theorem mem_osp12Grading_iff {p : ZMod 2} {v : Fin 5 → K} :
    v ∈ osp12Grading K p ↔ ∀ i : Fin 5, osp12Parity i ≠ p → v i = 0 := Iff.rfl

theorem osp12Basis_mem_osp12Grading (i : Fin 5) :
    osp12Basis K i ∈ osp12Grading K (osp12Parity i) := by
  intro j hj; fin_cases i <;> fin_cases j <;> simp_all [osp12Basis, osp12Parity]

/-- Computable internal `ZMod 2`-direct-sum decomposition for `osp12Grading K`. -/
@[instance_reducible]
def decompositionOsp12Grading : DirectSum.Decomposition (osp12Grading K) :=
  let p0 : (Fin 5 → K) →ₗ[K] ↥(osp12Grading K 0) :=
    { toFun := fun v ↦ ⟨![v 0, v 1, v 2, 0, 0],
        fun i hi ↦ by fin_cases i <;> simp_all [osp12Parity]⟩
      map_add' := fun u v ↦ Subtype.ext <| by apply fin5_ext <;> simp
      map_smul' := fun c v ↦ Subtype.ext <| by apply fin5_ext <;> simp }
  let p1 : (Fin 5 → K) →ₗ[K] ↥(osp12Grading K 1) :=
    { toFun := fun v ↦ ⟨![0, 0, 0, v 3, v 4],
        fun i hi ↦ by fin_cases i <;> simp_all [osp12Parity]⟩
      map_add' := fun u v ↦ Subtype.ext <| by apply fin5_ext <;> simp
      map_smul' := fun c v ↦ Subtype.ext <| by apply fin5_ext <;> simp }
  DirectSum.Decomposition.ofLinearMap (osp12Grading K)
    ((DirectSum.lof K (ZMod 2) (fun p ↦ ↥(osp12Grading K p)) 0).comp p0 +
      (DirectSum.lof K (ZMod 2) (fun p ↦ ↥(osp12Grading K p)) 1).comp p1)
    (LinearMap.ext fun v ↦ by apply fin5_ext <;> simp [p0, p1])
    (DirectSum.linearMap_ext K fun p ↦ LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      rcases eq_zero_or_eq_one p with rfl | rfl
      · have hp0 : p0 y = y := Subtype.ext <| by
          apply fin5_ext <;> simp [p0, y.2 3 (by decide), y.2 4 (by decide)]
        have hp1 : p1 y = 0 := Subtype.ext <| by
          apply fin5_ext <;> simp [p1, y.2 3 (by decide), y.2 4 (by decide)]
        rw [hp0, hp1, map_zero, add_zero]
      · have hp0 : p0 y = 0 := Subtype.ext <| by
          apply fin5_ext <;> simp [p0, y.2 0 (by decide), y.2 1 (by decide), y.2 2 (by decide)]
        have hp1 : p1 y = y := Subtype.ext <| by
          apply fin5_ext <;> simp [p1, y.2 0 (by decide), y.2 1 (by decide), y.2 2 (by decide)]
        rw [hp0, hp1, map_zero, zero_add])

attribute [local instance] decompositionOsp12Grading

/-- The even Lie superbracket on `osp(1|2)` from Example 3.1. -/
def osp12Bracket : (Fin 5 → K) →ₗ[K] (Fin 5 → K) →ₗ[K] (Fin 5 → K) :=
  LinearMap.mk₂ K
    (fun x y ↦
      ![2 * (x 1 * y 2 - x 2 * y 1) + (x 3 * y 4 + x 4 * y 3),
        (x 0 * y 1 - x 1 * y 0) + x 3 * y 3,
        -(x 0 * y 2 - x 2 * y 0) - x 4 * y 4,
        (2 : K)⁻¹ * (x 0 * y 3 - x 3 * y 0) - (x 1 * y 4 - x 4 * y 1),
        -(2 : K)⁻¹ * (x 0 * y 4 - x 4 * y 0) - (x 2 * y 3 - x 3 * y 2)])
    (fun x₁ x₂ y ↦ by apply fin5_ext <;> simp <;> ring)
    (fun c x y ↦ by apply fin5_ext <;> simp <;> ring)
    (fun x y₁ y₂ ↦ by apply fin5_ext <;> simp <;> ring)
    (fun c x y ↦ by apply fin5_ext <;> simp <;> ring)

private lemma osp12Bracket_0 (x y : Fin 5 → K) :
    osp12Bracket K x y 0 = 2 * (x 1 * y 2 - x 2 * y 1) + (x 3 * y 4 + x 4 * y 3) := rfl
private lemma osp12Bracket_1 (x y : Fin 5 → K) :
    osp12Bracket K x y 1 = (x 0 * y 1 - x 1 * y 0) + x 3 * y 3 := rfl
private lemma osp12Bracket_2 (x y : Fin 5 → K) :
    osp12Bracket K x y 2 = -(x 0 * y 2 - x 2 * y 0) - x 4 * y 4 := rfl
private lemma osp12Bracket_3 (x y : Fin 5 → K) :
    osp12Bracket K x y 3 = (2 : K)⁻¹ * (x 0 * y 3 - x 3 * y 0) - (x 1 * y 4 - x 4 * y 1) := rfl
private lemma osp12Bracket_4 (x y : Fin 5 → K) :
    osp12Bracket K x y 4 = -(2 : K)⁻¹ * (x 0 * y 4 - x 4 * y 0) - (x 2 * y 3 - x 3 * y 2) := rfl

/-- The odd linear map `R_L : osp(1|2) → osp(1|2)` from Example 3.1, sending
`F ↦ E_-`, `E_+ ↦ -(1/2) G`, and `Y, G, E_- ↦ 0`. -/
def osp12RL : (Fin 5 → K) →ₗ[K] (Fin 5 → K) where
  toFun v := ![0, 0, -(2 : K)⁻¹ * v 3, 0, v 1]
  map_add' u v := by
    apply fin5_ext <;> first
      | exact (add_zero (0 : K)).symm
      | exact Pi.add_apply u v 1
      | (change -(2 : K)⁻¹ * (u 3 + v 3) = -(2 : K)⁻¹ * u 3 + -(2 : K)⁻¹ * v 3; ring)
  map_smul' c v := by
    apply fin5_ext <;> first
      | exact (mul_zero c).symm
      | rfl
      | (change -(2 : K)⁻¹ * (c * v 3) = c * (-(2 : K)⁻¹ * v 3); ring)

private lemma osp12RL_0 (v : Fin 5 → K) : osp12RL K v 0 = 0 := rfl
private lemma osp12RL_1 (v : Fin 5 → K) : osp12RL K v 1 = 0 := rfl
private lemma osp12RL_2 (v : Fin 5 → K) : osp12RL K v 2 = -(2 : K)⁻¹ * v 3 := rfl
private lemma osp12RL_3 (v : Fin 5 → K) : osp12RL K v 3 = 0 := rfl
private lemma osp12RL_4 (v : Fin 5 → K) : osp12RL K v 4 = v 1 := rfl

/-- The odd linear map `R_R : osp(1|2) → osp(1|2)` from Example 3.2, sending
`F ↦ E_-`, `E_+ ↦ (1/2) G`, and `Y, G, E_- ↦ 0`. -/
def osp12RR : (Fin 5 → K) →ₗ[K] (Fin 5 → K) where
  toFun v := ![0, 0, (2 : K)⁻¹ * v 3, 0, v 1]
  map_add' u v := by
    apply fin5_ext <;> first
      | exact (add_zero (0 : K)).symm
      | exact Pi.add_apply u v 1
      | (change (2 : K)⁻¹ * (u 3 + v 3) = (2 : K)⁻¹ * u 3 + (2 : K)⁻¹ * v 3; ring)
  map_smul' c v := by
    apply fin5_ext <;> first
      | exact (mul_zero c).symm
      | rfl
      | (change (2 : K)⁻¹ * (c * v 3) = c * ((2 : K)⁻¹ * v 3); ring)

private lemma osp12RR_0 (v : Fin 5 → K) : osp12RR K v 0 = 0 := rfl
private lemma osp12RR_1 (v : Fin 5 → K) : osp12RR K v 1 = 0 := rfl
private lemma osp12RR_2 (v : Fin 5 → K) : osp12RR K v 2 = (2 : K)⁻¹ * v 3 := rfl
private lemma osp12RR_3 (v : Fin 5 → K) : osp12RR K v 3 = 0 := rfl
private lemma osp12RR_4 (v : Fin 5 → K) : osp12RR K v 4 = v 1 := rfl

variable [NeZero (2 : K)]

/-- `osp(1|2)` with `osp12Bracket` is an even (`γ = 0`) Super-Lie superalgebra. -/
theorem isSuperLieSuperalgebra_osp12 :
    IsSuperLieSuperalgebra (osp12Grading K) 0 (osp12Bracket K) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  refine ⟨?_, ?_, ?_⟩
  · intro i j x y hx hy
    rw [mem_osp12Grading_iff, forall_fin5_iff]
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd rfl h, fun h ↦ absurd rfl h,
        fun _ ↦ by simp [osp12Bracket_3, hx 3 (by decide), hx 4 (by decide), hy 3 (by decide),
          hy 4 (by decide)],
        fun _ ↦ by simp [osp12Bracket_4, hx 3 (by decide), hx 4 (by decide), hy 3 (by decide),
          hy 4 (by decide)]⟩
    · exact ⟨fun _ ↦ by simp [osp12Bracket_0, hx 3 (by decide), hx 4 (by decide),
          hy 1 (by decide), hy 2 (by decide)],
        fun _ ↦ by simp [osp12Bracket_1, hx 3 (by decide), hy 0 (by decide), hy 1 (by decide)],
        fun _ ↦ by simp [osp12Bracket_2, hx 4 (by decide), hy 0 (by decide), hy 2 (by decide)],
        fun h ↦ absurd rfl h, fun h ↦ absurd rfl h⟩
    · exact ⟨fun _ ↦ by simp [osp12Bracket_0, hx 1 (by decide), hx 2 (by decide),
          hy 3 (by decide), hy 4 (by decide)],
        fun _ ↦ by simp [osp12Bracket_1, hx 0 (by decide), hx 1 (by decide), hy 3 (by decide)],
        fun _ ↦ by simp [osp12Bracket_2, hx 0 (by decide), hx 2 (by decide), hy 4 (by decide)],
        fun h ↦ absurd rfl h, fun h ↦ absurd rfl h⟩
    · exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd rfl h, fun h ↦ absurd rfl h,
        fun _ ↦ by simp [osp12Bracket_3, hx 0 (by decide), hx 1 (by decide), hy 0 (by decide),
          hy 1 (by decide)],
        fun _ ↦ by simp [osp12Bracket_4, hx 0 (by decide), hx 2 (by decide), hy 0 (by decide),
          hy 2 (by decide)]⟩
  · intro i j x y hx hy
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · apply fin5_ext <;> simp only [shiftedKoszulSign_zero, koszulSign_zero_left,
        one_smul, Pi.neg_apply, osp12Bracket_0, osp12Bracket_1, osp12Bracket_2,
        osp12Bracket_3, osp12Bracket_4, hx 3 (by decide), hx 4 (by decide),
        hy 3 (by decide), hy 4 (by decide)] <;> ring
    · apply fin5_ext <;> simp only [shiftedKoszulSign_zero, koszulSign_zero_left,
        one_smul, Pi.neg_apply, osp12Bracket_0, osp12Bracket_1, osp12Bracket_2,
        osp12Bracket_3, osp12Bracket_4, hx 3 (by decide), hx 4 (by decide),
        hy 0 (by decide), hy 1 (by decide), hy 2 (by decide)] <;> ring
    · apply fin5_ext <;> simp only [shiftedKoszulSign_zero, koszulSign_zero_right,
        one_smul, Pi.neg_apply, osp12Bracket_0, osp12Bracket_1, osp12Bracket_2,
        osp12Bracket_3, osp12Bracket_4, hx 0 (by decide), hx 1 (by decide),
        hx 2 (by decide), hy 3 (by decide), hy 4 (by decide)] <;> ring
    · apply fin5_ext <;> simp only [shiftedKoszulSign_zero, koszulSign_one_one,
        Units.neg_smul, one_smul, Pi.neg_apply, osp12Bracket_0, osp12Bracket_1,
        osp12Bracket_2, osp12Bracket_3, osp12Bracket_4, hx 0 (by decide),
        hx 1 (by decide), hx 2 (by decide), hy 0 (by decide), hy 1 (by decide),
        hy 2 (by decide)] <;> ring
  · intro i j k x y z hx hy hz
    rcases eq_zero_or_eq_one i with rfl | rfl <;>
      rcases eq_zero_or_eq_one j with rfl | rfl <;>
      rcases eq_zero_or_eq_one k with rfl | rfl
    · apply fin5_ext <;> simp only [shiftedKoszulSign_zero, koszulSign_zero_left,
        one_smul, Pi.add_apply, Pi.zero_apply, osp12Bracket_0, osp12Bracket_1, osp12Bracket_2,
        osp12Bracket_3, osp12Bracket_4, hx 3 (by decide), hx 4 (by decide),
        hy 3 (by decide), hy 4 (by decide), hz 3 (by decide), hz 4 (by decide)] <;> ring
    · apply fin5_ext <;> simp only [shiftedKoszulSign_zero, koszulSign_zero_left,
        koszulSign_zero_right, one_smul, Pi.add_apply, Pi.zero_apply, osp12Bracket_0,
        osp12Bracket_1, osp12Bracket_2, osp12Bracket_3, osp12Bracket_4,
        hx 3 (by decide), hx 4 (by decide), hy 3 (by decide), hy 4 (by decide),
        hz 0 (by decide), hz 1 (by decide), hz 2 (by decide)] <;> (field_simp [h2]; ring)
    · apply fin5_ext <;> simp only [shiftedKoszulSign_zero, koszulSign_zero_left,
        koszulSign_zero_right, one_smul, Pi.add_apply, Pi.zero_apply, osp12Bracket_0,
        osp12Bracket_1, osp12Bracket_2, osp12Bracket_3, osp12Bracket_4,
        hx 3 (by decide), hx 4 (by decide), hy 0 (by decide), hy 1 (by decide),
        hy 2 (by decide), hz 3 (by decide), hz 4 (by decide)] <;> (field_simp [h2]; ring)
    · apply fin5_ext <;> simp only [shiftedKoszulSign_zero, koszulSign_zero_left,
        koszulSign_zero_right, koszulSign_one_one, one_smul, Units.neg_smul, Pi.add_apply,
        Pi.neg_apply, Pi.zero_apply, osp12Bracket_0, osp12Bracket_1, osp12Bracket_2,
        osp12Bracket_3, osp12Bracket_4, hx 3 (by decide), hx 4 (by decide), hy 0 (by decide),
        hy 1 (by decide), hy 2 (by decide), hz 0 (by decide), hz 1 (by decide),
        hz 2 (by decide)] <;> (field_simp [h2]; ring)
    · apply fin5_ext <;> simp only [shiftedKoszulSign_zero, koszulSign_zero_left,
        koszulSign_zero_right, one_smul, Pi.add_apply, Pi.zero_apply, osp12Bracket_0,
        osp12Bracket_1, osp12Bracket_2, osp12Bracket_3, osp12Bracket_4, hx 0 (by decide),
        hx 1 (by decide), hx 2 (by decide), hy 3 (by decide), hy 4 (by decide),
        hz 3 (by decide), hz 4 (by decide)] <;> (field_simp [h2]; ring)
    · apply fin5_ext <;> simp only [shiftedKoszulSign_zero, koszulSign_zero_left,
        koszulSign_zero_right, koszulSign_one_one, one_smul, Units.neg_smul, Pi.add_apply,
        Pi.neg_apply, Pi.zero_apply, osp12Bracket_0, osp12Bracket_1, osp12Bracket_2,
        osp12Bracket_3, osp12Bracket_4, hx 0 (by decide), hx 1 (by decide), hx 2 (by decide),
        hy 3 (by decide), hy 4 (by decide), hz 0 (by decide), hz 1 (by decide),
        hz 2 (by decide)] <;> (field_simp [h2]; ring)
    · apply fin5_ext <;> simp only [shiftedKoszulSign_zero, koszulSign_zero_left,
        koszulSign_zero_right, koszulSign_one_one, one_smul, Units.neg_smul, Pi.add_apply,
        Pi.neg_apply, Pi.zero_apply, osp12Bracket_0, osp12Bracket_1, osp12Bracket_2,
        osp12Bracket_3, osp12Bracket_4, hx 0 (by decide), hx 1 (by decide), hx 2 (by decide),
        hy 0 (by decide), hy 1 (by decide), hy 2 (by decide), hz 3 (by decide),
        hz 4 (by decide)] <;> (field_simp [h2]; ring)
    · apply fin5_ext <;> simp only [shiftedKoszulSign_zero, koszulSign_one_one,
        Units.neg_smul, one_smul, Pi.add_apply, Pi.neg_apply, Pi.zero_apply, osp12Bracket_0,
        osp12Bracket_1, osp12Bracket_2, osp12Bracket_3, osp12Bracket_4, hx 0 (by decide),
        hx 1 (by decide), hx 2 (by decide), hy 0 (by decide), hy 1 (by decide),
        hy 2 (by decide), hz 0 (by decide), hz 1 (by decide), hz 2 (by decide)] <;>
        (field_simp [h2]; ring)

/-! #### Example 3.1: Odd left Rota-Baxter operator `R_L` on `osp(1|2)` -/

/-- `osp12RL` is a left Rota-Baxter operator of odd parity (`δ = 1`) on `osp(1|2)`. -/
theorem isLeftRotaBaxterSuper_osp12RL :
    IsLeftRotaBaxterSuper (osp12Grading K) 0 (osp12Bracket K) 1 (osp12RL K) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  refine ⟨?_, ?_⟩
  · rw [TauCeti.LinearMap.isHomogeneous_def]; intro i v hv
    rw [mem_osp12Grading_iff, forall_fin5_iff]
    rcases eq_zero_or_eq_one i with rfl | rfl
    · exact ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ by simp [osp12RL_2, hv 3 (by decide)],
        fun h ↦ absurd rfl h, fun h ↦ absurd rfl h⟩
    · exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd rfl h, fun h ↦ absurd rfl h,
        fun _ ↦ rfl, fun _ ↦ by simp [osp12RL_4, hv 1 (by decide)]⟩
  · intro i j x y hx hy
    have h10 : (1 : ZMod 2) + 1 + 0 = 0 := by decide
    have h00 : (0 : ZMod 2) + 1 + 0 = 1 := by decide
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · apply fin5_ext <;> simp only [h00, koszulSign_one_one, Units.neg_smul, one_smul,
        Pi.add_apply, Pi.neg_apply, osp12Bracket_0, osp12Bracket_1, osp12Bracket_2,
        osp12Bracket_3, osp12Bracket_4, osp12RL_0, osp12RL_1, osp12RL_2, osp12RL_3, osp12RL_4,
        hx 3 (by decide), hy 3 (by decide)] <;> (field_simp [h2]; ring)
    · apply fin5_ext <;> simp only [h10, koszulSign_zero_right, one_smul, Pi.add_apply,
        osp12Bracket_0, osp12Bracket_1, osp12Bracket_2, osp12Bracket_3, osp12Bracket_4,
        osp12RL_0, osp12RL_1, osp12RL_2, osp12RL_3, osp12RL_4, hx 3 (by decide),
        hy 1 (by decide)] <;> (field_simp [h2]; ring)
    · apply fin5_ext <;> simp only [h00, koszulSign_one_one, Units.neg_smul, one_smul,
        Pi.add_apply, Pi.neg_apply, osp12Bracket_0, osp12Bracket_1, osp12Bracket_2,
        osp12Bracket_3, osp12Bracket_4, osp12RL_0, osp12RL_1, osp12RL_2, osp12RL_3, osp12RL_4,
        hx 1 (by decide), hy 3 (by decide)] <;> (field_simp [h2]; ring)
    · apply fin5_ext <;> simp only [h10, koszulSign_zero_right, one_smul, Pi.add_apply,
        osp12Bracket_0, osp12Bracket_1, osp12Bracket_2, osp12Bracket_3, osp12Bracket_4,
        osp12RL_0, osp12RL_1, osp12RL_2, osp12RL_3, osp12RL_4, hx 1 (by decide),
        hy 1 (by decide)] <;> (field_simp [h2]; ring)

/-- By Theorem 3.1, `osp12RL` induces an odd Super-left-symmetric superalgebra on `osp(1|2)`. -/
theorem isSuperLeftSymmetricSuper_osp12RL :
    IsSuperLeftSymmetricSuper (osp12Grading K) 1
      (leftRotaBaxterMul (osp12Bracket K) (osp12RL K)) := by
  simpa using isSuperLeftSymmetricSuper_leftRotaBaxterMul (osp12Grading K)
    (isSuperLieSuperalgebra_osp12 K) (isLeftRotaBaxterSuper_osp12RL K)

/-- The 7 nontrivial basis products for `x ▷ y = [R_L(x), y]` in Example 3.1 (with corrected
signs `E_+ ▷ Y = -(1/2) • G` and `E_+ ▷ F = Y`). -/
theorem osp12RL_basis_products :
    let mul := leftRotaBaxterMul (osp12Bracket K) (osp12RL K)
    mul (osp12F K) (osp12Y K) = (2 : K)⁻¹ • osp12Em K ∧ mul (osp12F K) (osp12F K) = osp12Ep K ∧
    mul (osp12F K) (osp12Ep K) = osp12Y K ∧ mul (osp12F K) (osp12Em K) = -osp12G K ∧
    mul (osp12Ep K) (osp12Y K) = -(2 : K)⁻¹ • osp12G K ∧ mul (osp12Ep K) (osp12F K) = osp12Y K ∧
    mul (osp12Ep K) (osp12Ep K) = (2 : K)⁻¹ • osp12Em K := by
  have h2 : (2 : K) * (2 : K)⁻¹ = 1 := mul_inv_cancel₀ (NeZero.ne (2 : K))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext i; fin_cases i <;> simp [leftRotaBaxterMul_apply, osp12Bracket, osp12RL, osp12Y,
      osp12F, osp12G, osp12Ep, osp12Em, osp12Basis, h2])

/-! #### Example 3.2: Odd right Rota-Baxter operator `R_R` on `osp(1|2)` -/

/-- `osp12RR` is a right Rota-Baxter operator of odd parity (`δ = 1`) on `osp(1|2)`. -/
theorem isRightRotaBaxterSuper_osp12RR :
    IsRightRotaBaxterSuper (osp12Grading K) 0 (osp12Bracket K) 1 (osp12RR K) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  refine ⟨?_, ?_⟩
  · rw [TauCeti.LinearMap.isHomogeneous_def]; intro i v hv
    rw [mem_osp12Grading_iff, forall_fin5_iff]
    rcases eq_zero_or_eq_one i with rfl | rfl
    · exact ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ by simp [osp12RR_2, hv 3 (by decide)],
        fun h ↦ absurd rfl h, fun h ↦ absurd rfl h⟩
    · exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd rfl h, fun h ↦ absurd rfl h,
        fun _ ↦ rfl, fun _ ↦ by simp [osp12RR_4, hv 1 (by decide)]⟩
  · intro i j x y hx hy
    have h10 : (1 : ZMod 2) + 1 + 0 = 0 := by decide
    have h00 : (0 : ZMod 2) + 1 + 0 = 1 := by decide
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · apply fin5_ext <;> simp only [h00, koszulSign_one_one, Units.neg_smul, one_smul,
        Pi.add_apply, Pi.neg_apply, osp12Bracket_0, osp12Bracket_1, osp12Bracket_2,
        osp12Bracket_3, osp12Bracket_4, osp12RR_0, osp12RR_1, osp12RR_2, osp12RR_3, osp12RR_4,
        hx 3 (by decide), hy 3 (by decide)] <;> (field_simp [h2]; ring)
    · apply fin5_ext <;> simp only [h00, koszulSign_one_one, Units.neg_smul, one_smul,
        Pi.add_apply, Pi.neg_apply, osp12Bracket_0, osp12Bracket_1, osp12Bracket_2,
        osp12Bracket_3, osp12Bracket_4, osp12RR_0, osp12RR_1, osp12RR_2, osp12RR_3, osp12RR_4,
        hx 3 (by decide), hy 1 (by decide)] <;> (field_simp [h2]; ring)
    · apply fin5_ext <;> simp only [h10, koszulSign_zero_right, one_smul, Pi.add_apply,
        osp12Bracket_0, osp12Bracket_1, osp12Bracket_2, osp12Bracket_3, osp12Bracket_4,
        osp12RR_0, osp12RR_1, osp12RR_2, osp12RR_3, osp12RR_4, hx 1 (by decide),
        hy 3 (by decide)] <;> (field_simp [h2]; ring)
    · apply fin5_ext <;> simp only [h10, koszulSign_zero_right, one_smul, Pi.add_apply,
        osp12Bracket_0, osp12Bracket_1, osp12Bracket_2, osp12Bracket_3, osp12Bracket_4,
        osp12RR_0, osp12RR_1, osp12RR_2, osp12RR_3, osp12RR_4, hx 1 (by decide),
        hy 1 (by decide)] <;> (field_simp [h2]; ring)

/-- By Theorem 3.2, `osp12RR` induces an odd Super-right-symmetric superalgebra on `osp(1|2)`. -/
theorem isSuperRightSymmetricSuper_osp12RR :
    IsSuperRightSymmetricSuper (osp12Grading K) 1
      (rightRotaBaxterMul (osp12Bracket K) (osp12RR K)) := by
  simpa using isSuperRightSymmetricSuper_rightRotaBaxterMul (osp12Grading K)
    (isSuperLieSuperalgebra_osp12 K) (isRightRotaBaxterSuper_osp12RR K)

/-- The 7 nontrivial basis products for `x ◁ y = [x, R_R(y)]` in Example 3.2. -/
theorem osp12RR_basis_products :
    let mul := rightRotaBaxterMul (osp12Bracket K) (osp12RR K)
    mul (osp12Y K) (osp12F K) = -(2 : K)⁻¹ • osp12Em K ∧ mul (osp12F K) (osp12F K) = -osp12Ep K ∧
    mul (osp12F K) (osp12Ep K) = osp12Y K ∧ mul (osp12Em K) (osp12F K) = -osp12G K ∧
    mul (osp12Y K) (osp12Ep K) = -(2 : K)⁻¹ • osp12G K ∧ mul (osp12Ep K) (osp12F K) = osp12Y K ∧
    mul (osp12Ep K) (osp12Ep K) = (2 : K)⁻¹ • osp12Em K := by
  have h2 : (2 : K) * (2 : K)⁻¹ = 1 := mul_inv_cancel₀ (NeZero.ne (2 : K))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext i; fin_cases i <;> simp [rightRotaBaxterMul_apply, osp12Bracket, osp12RR, osp12Y,
      osp12F, osp12G, osp12Ep, osp12Em, osp12Basis, h2])

end Osp12

end Papers.arxiv_2407_00618
