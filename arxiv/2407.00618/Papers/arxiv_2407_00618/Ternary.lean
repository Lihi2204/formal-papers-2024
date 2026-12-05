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

/-!
# Ternary Super-Leibniz and 3-Super-Lie Superalgebras

This module formalizes Section 5 of Mabrouk and Ncib (`arXiv:2407.00618v1`): left and right
ternary Super-Leibniz superalgebras, `3`-Super-Lie superalgebras of arbitrary parity `q : ZMod 2`,
ternary Rota-Baxter operators of parity `r : ZMod 2`, induced binary superbrackets `[a, ·, ·]`,
and concrete finite-dimensional examples and counterexamples (Examples 5.1–5.2, Proposition 5.1,
and Theorem 5.1).

## Main declarations

- `IsHomogeneousTrilinearMap`: parity-`q` homogeneity for trilinear maps.
- `IsLeftTernarySuperLeibnizSuper`, `adTernaryLeft`: Definition 5.1.
- `IsRightTernarySuperLeibnizSuper`, `adTernaryRight`: Definition 5.2.
- `IsThreeSuperLieSuperalgebra`: Definition 5.3.
- `IsTernaryRotaBaxterSuper`, `ternaryRotaBaxterBracket`: Definition 5.4 and Proposition 5.1.
- `inducedBinaryBracket`, `IsThreeSuperLieSuperalgebra.even_isSuperLieSuperalgebra`,
  `IsThreeSuperLieSuperalgebra.even_toLieSuperalgebra`,
  `IsThreeSuperLieSuperalgebra.induced_general_leibniz`,
  `IsThreeSuperLieSuperalgebra.mem_center_induced`: Theorem 5.1.
- `ex5_1_not_isThreeSuperLieSuperalgebra`, `ex5_1_repaired_isThreeSuperLieSuperalgebra`,
  `prop5_1_odd_counterexample`, `thm5_1_odd_counterexample`: concrete examples and errata
  witnesses for Section 5.
-/

@[expose] public section

namespace Papers.arxiv_2407_00618

open Superalgebra

/-! ### Section 5: Ternary Super-Leibniz and 3-Super-Lie superalgebras -/

section TernaryDefs
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable (ℳ : ZMod 2 → Submodule R M)

/-- A trilinear map `br3 : M →ₗ[R] M →ₗ[R] M →ₗ[R] M` is homogeneous of parity `q : ZMod 2` if
`br3 (ℳ i) (ℳ j) (ℳ k) ⊆ ℳ (i + j + k + q)`. -/
def IsHomogeneousTrilinearMap (q : ZMod 2) (br3 : M →ₗ[R] M →ₗ[R] M →ₗ[R] M) : Prop :=
  ∀ ⦃i j k : ZMod 2⦄ ⦃x y z : M⦄, x ∈ ℳ i → y ∈ ℳ j → z ∈ ℳ k →
    br3 x y z ∈ ℳ (i + j + k + q)

/-- Definition 5.1: a *left ternary Super-Leibniz
superalgebra* of parity `q : ZMod 2`. -/
def IsLeftTernarySuperLeibnizSuper (q : ZMod 2)
    (br3 : M →ₗ[R] M →ₗ[R] M →ₗ[R] M) : Prop :=
  IsHomogeneousTrilinearMap ℳ q br3 ∧
    ∀ ⦃i₁ i₂ j₁ j₂ : ZMod 2⦄ ⦃x₁ x₂ y₁ y₂ : M⦄ (y₃ : M),
      x₁ ∈ ℳ i₁ → x₂ ∈ ℳ i₂ → y₁ ∈ ℳ j₁ → y₂ ∈ ℳ j₂ →
        br3 x₁ x₂ (br3 y₁ y₂ y₃) =
          br3 (br3 x₁ x₂ y₁) y₂ y₃ +
            koszulSign (i₁ + i₂ + q) (j₁ + q) • br3 y₁ (br3 x₁ x₂ y₂) y₃ +
            koszulSign (i₁ + i₂ + q) (j₁ + j₂) • br3 y₁ y₂ (br3 x₁ x₂ y₃)

/-- Left ternary adjoint operator `ad^L_{x₁, x₂}(y) = [x₁, x₂, y]` (Eq. `\eqref{left-ter-adj}`). -/
def adTernaryLeft (br3 : M →ₗ[R] M →ₗ[R] M →ₗ[R] M) (x₁ x₂ : M) : M →ₗ[R] M :=
  br3 x₁ x₂

/-- Definition 5.2: a *right ternary Super-Leibniz
superalgebra* of parity `q : ZMod 2`. -/
def IsRightTernarySuperLeibnizSuper (q : ZMod 2)
    (br3 : M →ₗ[R] M →ₗ[R] M →ₗ[R] M) : Prop :=
  IsHomogeneousTrilinearMap ℳ q br3 ∧
    ∀ ⦃i₂ j₁ j₂ j₃ : ZMod 2⦄ (x₁ : M) ⦃x₂ y₁ y₂ y₃ : M⦄,
      x₂ ∈ ℳ i₂ → y₁ ∈ ℳ j₁ → y₂ ∈ ℳ j₂ → y₃ ∈ ℳ j₃ →
        br3 (br3 x₁ x₂ y₁) y₂ y₃ =
          br3 x₁ x₂ (br3 y₁ y₂ y₃) +
            koszulSign (j₂ + j₃ + q) (j₁ + q) • br3 x₁ (br3 x₂ y₂ y₃) y₁ +
            koszulSign (i₂ + j₁) (j₂ + j₃ + q) • br3 (br3 x₁ y₂ y₃) x₂ y₁

/-- Right ternary adjoint operator `ad^R_{x₁, x₂}(y) = [y, x₁, x₂]`. -/
def adTernaryRight (br3 : M →ₗ[R] M →ₗ[R] M →ₗ[R] M) (x₁ x₂ : M) : M →ₗ[R] M :=
  (br3.flip x₁).flip x₂

@[simp]
theorem adTernaryRight_apply (br3 : M →ₗ[R] M →ₗ[R] M →ₗ[R] M) (x₁ x₂ y : M) :
    adTernaryRight br3 x₁ x₂ y = br3 y x₁ x₂ := rfl

/-- Definition 5.3: a *3-Super-Lie superalgebra* of degree
`q : ZMod 2`. -/
def IsThreeSuperLieSuperalgebra (q : ZMod 2)
    (br3 : M →ₗ[R] M →ₗ[R] M →ₗ[R] M) : Prop :=
  IsHomogeneousTrilinearMap ℳ q br3 ∧
    (∀ ⦃i j : ZMod 2⦄ ⦃x y : M⦄ (z : M), x ∈ ℳ i → y ∈ ℳ j →
      br3 x y z = -(shiftedKoszulSign q i j • br3 y x z)) ∧
    (∀ ⦃j k : ZMod 2⦄ (x : M) ⦃y z : M⦄, y ∈ ℳ j → z ∈ ℳ k →
      br3 x y z = -(shiftedKoszulSign q j k • br3 x z y)) ∧
    (∀ ⦃i j k l : ZMod 2⦄ ⦃x y z t : M⦄ (u : M),
      x ∈ ℳ i → y ∈ ℳ j → z ∈ ℳ k → t ∈ ℳ l →
        br3 x y (br3 z t u) =
          br3 (br3 x y z) t u +
            koszulSign (i + j + q) (k + q) • br3 z (br3 x y t) u +
            koszulSign (i + j + q) (k + l) • br3 z t (br3 x y u))

/-- Every `3`-Super-Lie superalgebra is a left ternary Super-Leibniz superalgebra. -/
theorem IsThreeSuperLieSuperalgebra.isLeftTernarySuperLeibnizSuper {q : ZMod 2}
    {br3 : M →ₗ[R] M →ₗ[R] M →ₗ[R] M} (h : IsThreeSuperLieSuperalgebra ℳ q br3) :
    IsLeftTernarySuperLeibnizSuper ℳ q br3 :=
  ⟨h.1, fun _ _ _ _ _ _ _ _ u hx₁ hx₂ hy₁ hy₂ ↦ h.2.2.2 u hx₁ hx₂ hy₁ hy₂⟩

/-- Definition 5.4: a homogeneous linear map `Rop : M →ₗ[R] M` of
parity `r : ZMod 2` is a *ternary Rota-Baxter operator* on `(M, br3)` if
`[Rx, Ry, Rz] = R([Rx, Ry, z] + (-1)^(r(r+j+q)) [Rx, y, Rz] + (-1)^(r(i+j)) [x, Ry, Rz])`. -/
def IsTernaryRotaBaxterSuper (q : ZMod 2) (br3 : M →ₗ[R] M →ₗ[R] M →ₗ[R] M)
    (r : ZMod 2) (Rop : M →ₗ[R] M) : Prop :=
  TauCeti.LinearMap.IsHomogeneous Rop ℳ ℳ r ∧
    ∀ ⦃i j : ZMod 2⦄ ⦃x y : M⦄ (z : M), x ∈ ℳ i → y ∈ ℳ j →
      br3 (Rop x) (Rop y) (Rop z) =
        Rop (br3 (Rop x) (Rop y) z +
          koszulSign r (r + j + q) • br3 (Rop x) y (Rop z) +
          koszulSign r (i + j) • br3 x (Rop y) (Rop z))

/-- The induced binary bracket `[x, y]_a = [a, x, y]` from Theorem 5.1. -/
def inducedBinaryBracket (br3 : M →ₗ[R] M →ₗ[R] M →ₗ[R] M) (a : M) : M →ₗ[R] M →ₗ[R] M :=
  br3 a

@[simp]
theorem inducedBinaryBracket_apply (br3 : M →ₗ[R] M →ₗ[R] M →ₗ[R] M) (a x y : M) :
    inducedBinaryBracket br3 a x y = br3 a x y := rfl

end TernaryDefs

/-! ### Proposition 5.1 -/

section TernaryRotaBaxter
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ]

/-- Auxiliary homogeneous-cell projection summand for `ternaryRotaBaxterBracket`. -/
noncomputable def ternaryProjCell (q : ZMod 2)
    (br3 : M →ₗ[R] M →ₗ[R] M →ₗ[R] M) (r : ZMod 2) (Rop : M →ₗ[R] M)
    (i j : ZMod 2) : M →ₗ[R] M →ₗ[R] M →ₗ[R] M :=
  LinearMap.mk₂ R
    (fun x y ↦
      (br3 (Rop (proj ℳ i x)) (Rop (proj ℳ j y)) +
        koszulSign r (r + j + q) • (br3 (Rop (proj ℳ i x)) (proj ℳ j y)).comp Rop +
        koszulSign r (i + j) • (br3 (proj ℳ i x) (Rop (proj ℳ j y))).comp Rop))
    (fun x₁ x₂ y ↦ by
      ext z
      simp only [map_add, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        smul_add]
      abel)
    (fun c x y ↦ LinearMap.ext fun z ↦ by
      simp only [map_smul, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.add_apply,
        smul_add, smul_comm _ c])
    (fun x y₁ y₂ ↦ by
      ext z
      simp only [map_add, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        smul_add]
      abel)
    (fun c x y ↦ LinearMap.ext fun z ↦ by
      simp only [map_smul, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.add_apply,
        smul_add, smul_comm _ c])

/-- The Rota-Baxter-deformed ternary bracket `[x, y, z]_R` from Proposition 5.1
(Eq. `\eqref{l-R-B-ternary}`), extended trilinearly to all of `M`. -/
noncomputable def ternaryRotaBaxterBracket (q : ZMod 2)
    (br3 : M →ₗ[R] M →ₗ[R] M →ₗ[R] M) (r : ZMod 2) (Rop : M →ₗ[R] M) :
    M →ₗ[R] M →ₗ[R] M →ₗ[R] M :=
  ternaryProjCell ℳ q br3 r Rop 0 0 +
  ternaryProjCell ℳ q br3 r Rop 0 1 +
  ternaryProjCell ℳ q br3 r Rop 1 0 +
  ternaryProjCell ℳ q br3 r Rop 1 1

theorem ternaryRotaBaxterBracket_apply_of_mem (q : ZMod 2)
    (br3 : M →ₗ[R] M →ₗ[R] M →ₗ[R] M) (r : ZMod 2) (Rop : M →ₗ[R] M)
    {i j : ZMod 2} {x y : M} (z : M) (hx : x ∈ ℳ i) (hy : y ∈ ℳ j) :
    ternaryRotaBaxterBracket ℳ q br3 r Rop x y z =
      br3 (Rop x) (Rop y) z +
        koszulSign r (r + j + q) • br3 (Rop x) y (Rop z) +
        koszulSign r (i + j) • br3 x (Rop y) (Rop z) := by
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
  · simp [ternaryRotaBaxterBracket, ternaryProjCell,
      proj_of_mem_same ℳ hx, proj_of_mem_same ℳ hy,
      proj_of_mem_ne ℳ hx (by decide : (0 : ZMod 2) ≠ 1),
      proj_of_mem_ne ℳ hy (by decide : (0 : ZMod 2) ≠ 1)]
  · simp [ternaryRotaBaxterBracket, ternaryProjCell,
      proj_of_mem_same ℳ hx, proj_of_mem_same ℳ hy,
      proj_of_mem_ne ℳ hx (by decide : (0 : ZMod 2) ≠ 1),
      proj_of_mem_ne ℳ hy (by decide : (1 : ZMod 2) ≠ 0)]
  · simp [ternaryRotaBaxterBracket, ternaryProjCell,
      proj_of_mem_same ℳ hx, proj_of_mem_same ℳ hy,
      proj_of_mem_ne ℳ hx (by decide : (1 : ZMod 2) ≠ 0),
      proj_of_mem_ne ℳ hy (by decide : (0 : ZMod 2) ≠ 1)]
  · simp [ternaryRotaBaxterBracket, ternaryProjCell,
      proj_of_mem_same ℳ hx, proj_of_mem_same ℳ hy,
      proj_of_mem_ne ℳ hx (by decide : (1 : ZMod 2) ≠ 0),
      proj_of_mem_ne ℳ hy (by decide : (1 : ZMod 2) ≠ 0)]

/-- Proposition 5.1 (parity preservation): `[·, ·, ·]_R` has parity `q` for any homogeneous
`Rop` of parity `r : ZMod 2`. -/
theorem ternaryRotaBaxterBracket_isHomogeneousTrilinearMap {q r : ZMod 2}
    {br3 : M →ₗ[R] M →ₗ[R] M →ₗ[R] M} {Rop : M →ₗ[R] M}
    (hbr : IsHomogeneousTrilinearMap ℳ q br3)
    (hR : TauCeti.LinearMap.IsHomogeneous Rop ℳ ℳ r) :
    IsHomogeneousTrilinearMap ℳ q (ternaryRotaBaxterBracket ℳ q br3 r Rop) := by
  intro i j k x y z hx hy hz
  rw [ternaryRotaBaxterBracket_apply_of_mem ℳ q br3 r Rop z hx hy]
  have hr : r + r = 0 := by rcases eq_zero_or_eq_one r with rfl | rfl <;> decide
  have h1 : br3 (Rop x) (Rop y) z ∈ ℳ (i + j + k + q) := by
    have hm := hbr (hR.map_mem hx) (hR.map_mem hy) hz
    have hp : i + r + (j + r) + k + q = i + j + k + q := by
      calc
        i + r + (j + r) + k + q = (i + j + k + q) + (r + r) := by abel
        _ = i + j + k + q := by rw [hr, add_zero]
    rwa [hp] at hm
  have h2 : br3 (Rop x) y (Rop z) ∈ ℳ (i + j + k + q) := by
    have hm := hbr (hR.map_mem hx) hy (hR.map_mem hz)
    have hp : i + r + j + (k + r) + q = i + j + k + q := by
      calc
        i + r + j + (k + r) + q = (i + j + k + q) + (r + r) := by abel
        _ = i + j + k + q := by rw [hr, add_zero]
    rwa [hp] at hm
  have h3 : br3 x (Rop y) (Rop z) ∈ ℳ (i + j + k + q) := by
    have hm := hbr hx (hR.map_mem hy) (hR.map_mem hz)
    have hp : i + (j + r) + (k + r) + q = i + j + k + q := by
      calc
        i + (j + r) + (k + r) + q = (i + j + k + q) + (r + r) := by abel
        _ = i + j + k + q := by rw [hr, add_zero]
    rwa [hp] at hm
  exact add_mem (add_mem h1 (Submodule.smul_of_tower_mem _ _ h2))
    (Submodule.smul_of_tower_mem _ _ h3)

/-- Proposition 5.1 (even case `r = 0`): an even ternary Rota-Baxter operator on a `3`-Super-Lie
superalgebra induces a `3`-Super-Lie superalgebra structure `[·, ·, ·]_R`. -/
theorem IsTernaryRotaBaxterSuper.even_isThreeSuperLieSuperalgebra {q : ZMod 2}
    {br3 : M →ₗ[R] M →ₗ[R] M →ₗ[R] M} {Rop : M →ₗ[R] M}
    (hL : IsThreeSuperLieSuperalgebra ℳ q br3)
    (hRB : IsTernaryRotaBaxterSuper ℳ q br3 0 Rop) :
    IsThreeSuperLieSuperalgebra ℳ q (ternaryRotaBaxterBracket ℳ q br3 0 Rop) := by
  have hR0 : ∀ {i : ZMod 2} {x : M}, x ∈ ℳ i → Rop x ∈ ℳ i := fun hx ↦ by
    simpa using hRB.1.map_mem hx
  have hhom := ternaryRotaBaxterBracket_isHomogeneousTrilinearMap ℳ hL.1 hRB.1
  have hmor : ∀ {i j : ZMod 2} {x y : M} (z : M), x ∈ ℳ i → y ∈ ℳ j →
      Rop (ternaryRotaBaxterBracket ℳ q br3 0 Rop x y z) = br3 (Rop x) (Rop y) (Rop z) := by
    intro i j x y z hx hy
    rw [ternaryRotaBaxterBracket_apply_of_mem ℳ q br3 0 Rop z hx hy]
    exact (hRB.2 z hx hy).symm
  refine ⟨hhom, ?_, ?_, ?_⟩
  · intro i j x y z hx hy
    rw [ternaryRotaBaxterBracket_apply_of_mem ℳ q br3 0 Rop z hx hy,
      ternaryRotaBaxterBracket_apply_of_mem ℳ q br3 0 Rop z hy hx]
    simp only [koszulSign_zero_left, one_smul]
    rw [hL.2.1 z (hR0 hx) (hR0 hy), hL.2.1 (Rop z) (hR0 hx) hy, hL.2.1 (Rop z) hx (hR0 hy)]
    rcases Int.units_eq_one_or (shiftedKoszulSign q i j) with hs | hs <;>
      simp [hs] <;> abel
  · intro j k x y z hy hz
    rw [← proj_zero_add_proj_one ℳ x]
    simp only [map_add, LinearMap.add_apply]
    have hcell : ∀ (i : ZMod 2) (u : M), u ∈ ℳ i →
        ternaryRotaBaxterBracket ℳ q br3 0 Rop u y z =
          -(shiftedKoszulSign q j k • ternaryRotaBaxterBracket ℳ q br3 0 Rop u z y) := by
      intro i u hu
      rw [ternaryRotaBaxterBracket_apply_of_mem ℳ q br3 0 Rop z hu hy,
        ternaryRotaBaxterBracket_apply_of_mem ℳ q br3 0 Rop y hu hz]
      simp only [koszulSign_zero_left, one_smul]
      rw [hL.2.2.1 (Rop u) (hR0 hy) hz, hL.2.2.1 (Rop u) hy (hR0 hz),
        hL.2.2.1 u (hR0 hy) (hR0 hz)]
      rcases Int.units_eq_one_or (shiftedKoszulSign q j k) with hs | hs <;>
        simp [hs] <;> abel
    rw [hcell 0 _ (proj_mem ℳ 0 x), hcell 1 _ (proj_mem ℳ 1 x), smul_add, neg_add]
  · intro i j k l x y z t u hx hy hz ht
    rw [← proj_zero_add_proj_one ℳ u]
    simp only [map_add, smul_add]
    have hfil : ∀ (m : ZMod 2) (w : M), w ∈ ℳ m →
        ternaryRotaBaxterBracket ℳ q br3 0 Rop x y
            (ternaryRotaBaxterBracket ℳ q br3 0 Rop z t w) =
          ternaryRotaBaxterBracket ℳ q br3 0 Rop
              (ternaryRotaBaxterBracket ℳ q br3 0 Rop x y z) t w +
            koszulSign (i + j + q) (k + q) •
              ternaryRotaBaxterBracket ℳ q br3 0 Rop z
                (ternaryRotaBaxterBracket ℳ q br3 0 Rop x y t) w +
            koszulSign (i + j + q) (k + l) •
              ternaryRotaBaxterBracket ℳ q br3 0 Rop z t
                (ternaryRotaBaxterBracket ℳ q br3 0 Rop x y w) := by
      intro m w hw
      have hxyz : ternaryRotaBaxterBracket ℳ q br3 0 Rop x y z ∈ ℳ (i + j + k + q) :=
        hhom hx hy hz
      have hxyt : ternaryRotaBaxterBracket ℳ q br3 0 Rop x y t ∈ ℳ (i + j + l + q) :=
        hhom hx hy ht
      have e1 := ternaryRotaBaxterBracket_apply_of_mem ℳ q br3 0 Rop
        (ternaryRotaBaxterBracket ℳ q br3 0 Rop z t w) hx hy
      have e2 := ternaryRotaBaxterBracket_apply_of_mem ℳ q br3 0 Rop w hxyz ht
      have e3 := ternaryRotaBaxterBracket_apply_of_mem ℳ q br3 0 Rop w hz hxyt
      have e4 := ternaryRotaBaxterBracket_apply_of_mem ℳ q br3 0 Rop w hz ht
      have e5 := ternaryRotaBaxterBracket_apply_of_mem ℳ q br3 0 Rop z hx hy
      have e6 := ternaryRotaBaxterBracket_apply_of_mem ℳ q br3 0 Rop t hx hy
      have e7 := ternaryRotaBaxterBracket_apply_of_mem ℳ q br3 0 Rop w hx hy
      rw [e1, e2, e3, hmor w hz ht, hmor z hx hy, hmor t hx hy, e4, e5, e6]
      simp only [ternaryRotaBaxterBracket_apply_of_mem ℳ q br3 0 Rop _ hz ht, hmor w hx hy,
        koszulSign_zero_left, one_smul, map_add, LinearMap.add_apply, smul_add]
      have f2 := hL.2.2.2 w (hR0 hx) (hR0 hy) (hR0 hz) (hR0 ht)
      have f3 := hL.2.2.2 (Rop w) (hR0 hx) (hR0 hy) (hR0 hz) ht
      have f4 := hL.2.2.2 (Rop w) (hR0 hx) (hR0 hy) hz (hR0 ht)
      have f5 := hL.2.2.2 (Rop w) (hR0 hx) hy (hR0 hz) (hR0 ht)
      have f6 := hL.2.2.2 (Rop w) hx (hR0 hy) (hR0 hz) (hR0 ht)
      rw [e7, f2, f3, f4, f5, f6]
      rcases Int.units_eq_one_or (koszulSign (i + j + q) (k + q)) with hs1 | hs1 <;>
        rcases Int.units_eq_one_or (koszulSign (i + j + q) (k + l)) with hs2 | hs2 <;>
        simp [hs1, hs2] <;> abel
    rw [hfil 0 _ (proj_mem ℳ 0 u), hfil 1 _ (proj_mem ℳ 1 u)]
    abel

/-- Proposition 5.1 (morphism property): `Rop` intertwines `[·, ·, ·]_R` and `br3` for any parity
`r : ZMod 2`. -/
theorem IsTernaryRotaBaxterSuper.isHomomorphism {q r : ZMod 2}
    {br3 : M →ₗ[R] M →ₗ[R] M →ₗ[R] M} {Rop : M →ₗ[R] M}
    (hRB : IsTernaryRotaBaxterSuper ℳ q br3 r Rop) (x y z : M) :
    Rop (ternaryRotaBaxterBracket ℳ q br3 r Rop x y z) = br3 (Rop x) (Rop y) (Rop z) := by
  rw [← proj_zero_add_proj_one ℳ x, ← proj_zero_add_proj_one ℳ y]
  simp only [map_add, LinearMap.add_apply]
  rw [ternaryRotaBaxterBracket_apply_of_mem ℳ q br3 r Rop z (proj_mem ℳ 0 x) (proj_mem ℳ 0 y),
    ternaryRotaBaxterBracket_apply_of_mem ℳ q br3 r Rop z (proj_mem ℳ 0 x) (proj_mem ℳ 1 y),
    ternaryRotaBaxterBracket_apply_of_mem ℳ q br3 r Rop z (proj_mem ℳ 1 x) (proj_mem ℳ 0 y),
    ternaryRotaBaxterBracket_apply_of_mem ℳ q br3 r Rop z (proj_mem ℳ 1 x) (proj_mem ℳ 1 y)]
  simp only [← hRB.2 z (proj_mem ℳ 0 x) (proj_mem ℳ 0 y),
    ← hRB.2 z (proj_mem ℳ 0 x) (proj_mem ℳ 1 y),
    ← hRB.2 z (proj_mem ℳ 1 x) (proj_mem ℳ 0 y),
    ← hRB.2 z (proj_mem ℳ 1 x) (proj_mem ℳ 1 y)]

end TernaryRotaBaxter

/-! ### Theorem 5.1: Induced binary bracket `[x, y]_a = [a, x, y]` -/

section InducedBinaryBracket
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable (ℳ : ZMod 2 → Submodule R M)

/-- Theorem 5.1 (homogeneity): for `a ∈ ℳ q`, `[x, y]_a = [a, x, y]` is an even bilinear map. -/
theorem IsThreeSuperLieSuperalgebra.induced_isHomogeneous {q : ZMod 2}
    {br3 : M →ₗ[R] M →ₗ[R] M →ₗ[R] M} {a : M}
    (hL : IsThreeSuperLieSuperalgebra ℳ q br3) (ha : a ∈ ℳ q) :
    IsHomogeneousBilinearMap ℳ 0 (inducedBinaryBracket br3 a) := by
  intro i j x y hx hy
  have hm := hL.1 ha hx hy
  have hp : q + i + j + q = i + j + 0 := by
    rcases eq_zero_or_eq_one q with rfl | rfl <;>
      rcases eq_zero_or_eq_one i with rfl | rfl <;>
      rcases eq_zero_or_eq_one j with rfl | rfl <;> decide
  rwa [hp] at hm

/-- Theorem 5.1 (shifted skew-symmetry for any `q : ZMod 2`):
`[x, y]_a = -(-1)^((i+q)(j+q)) [y, x]_a`. -/
theorem IsThreeSuperLieSuperalgebra.induced_skew_shifted {q : ZMod 2}
    {br3 : M →ₗ[R] M →ₗ[R] M →ₗ[R] M} (a : M)
    (hL : IsThreeSuperLieSuperalgebra ℳ q br3) {i j : ZMod 2} {x y : M}
    (hx : x ∈ ℳ i) (hy : y ∈ ℳ j) :
    inducedBinaryBracket br3 a x y =
      -(shiftedKoszulSign q i j • inducedBinaryBracket br3 a y x) :=
  hL.2.2.1 a hx hy

private lemma IsThreeSuperLieSuperalgebra.br3_self_left_eq_zero [Invertible (2 : R)] {q : ZMod 2}
    {br3 : M →ₗ[R] M →ₗ[R] M →ₗ[R] M} {a : M}
    (hL : IsThreeSuperLieSuperalgebra ℳ q br3) (ha : a ∈ ℳ q) (z : M) :
    br3 a a z = 0 := by
  have hsk := hL.2.1 z ha ha
  have hqq : q + q = 0 := by rcases eq_zero_or_eq_one q with rfl | rfl <;> decide
  simp only [shiftedKoszulSign_def, hqq, koszulSign_zero_left, one_smul] at hsk
  have h2 : (2 : R) • br3 a a z = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp hsk
  calc
    br3 a a z = (1 : R) • br3 a a z := (one_smul R _).symm
    _ = (⅟(2 : R) * (2 : R)) • br3 a a z := by rw [invOf_mul_self]
    _ = ⅟(2 : R) • ((2 : R) • br3 a a z) := mul_smul _ _ _
    _ = 0 := by rw [h2, smul_zero]

/-- Theorem 5.1 (center membership): for `a ∈ ℳ q`, `a` lies in the center of `[·, ·]_a`. -/
theorem IsThreeSuperLieSuperalgebra.mem_center_induced [DirectSum.Decomposition ℳ]
    [Invertible (2 : R)] {q : ZMod 2}
    {br3 : M →ₗ[R] M →ₗ[R] M →ₗ[R] M} {a : M}
    (hL : IsThreeSuperLieSuperalgebra ℳ q br3) (ha : a ∈ ℳ q) (y : M) :
    inducedBinaryBracket br3 a a y = 0 ∧ inducedBinaryBracket br3 a y a = 0 := by
  have haa : br3 a a y = 0 := hL.br3_self_left_eq_zero ℳ ha y
  refine ⟨haa, ?_⟩
  have hqq : q + q = 0 := by rcases eq_zero_or_eq_one q with rfl | rfl <;> decide
  have hhom : ∀ {i : ZMod 2} {u : M}, u ∈ ℳ i → br3 a u a = 0 := by
    intro i u hu
    have hsk := hL.2.2.1 u ha ha
    simp only [shiftedKoszulSign_def, hqq, koszulSign_zero_left, one_smul] at hsk
    have h2 : (2 : R) • br3 u a a = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp hsk
    have huaa : br3 u a a = 0 := by
      calc
        br3 u a a = (1 : R) • br3 u a a := (one_smul R _).symm
        _ = (⅟(2 : R) * (2 : R)) • br3 u a a := by rw [invOf_mul_self]
        _ = ⅟(2 : R) • ((2 : R) • br3 u a a) := mul_smul _ _ _
        _ = 0 := by rw [h2, smul_zero]
    rw [hL.2.1 a ha hu, huaa, smul_zero, neg_zero]
  rw [inducedBinaryBracket_apply, ← proj_zero_add_proj_one ℳ y, map_add, LinearMap.add_apply,
    hhom (proj_mem ℳ 0 y), hhom (proj_mem ℳ 1 y), add_zero]

/-- Theorem 5.1 (general Leibniz identity for `[·, ·]_a` for arbitrary parity `q : ZMod 2`):
`[x, [y, z]_a]_a = [[x, y]_a, z]_a + (-1)^(i(j + q)) [y, [x, z]_a]_a`. -/
theorem IsThreeSuperLieSuperalgebra.induced_general_leibniz [DirectSum.Decomposition ℳ]
    [Invertible (2 : R)]
    {q : ZMod 2} {br3 : M →ₗ[R] M →ₗ[R] M →ₗ[R] M} {a : M}
    (hL : IsThreeSuperLieSuperalgebra ℳ q br3) (ha : a ∈ ℳ q)
    {i j : ZMod 2} {x y : M} (z : M) (hx : x ∈ ℳ i) (hy : y ∈ ℳ j) :
    inducedBinaryBracket br3 a x (inducedBinaryBracket br3 a y z) =
      inducedBinaryBracket br3 a (inducedBinaryBracket br3 a x y) z +
        koszulSign i (j + q) •
          inducedBinaryBracket br3 a y (inducedBinaryBracket br3 a x z) := by
  simp only [inducedBinaryBracket_apply]
  have hfil := hL.2.2.2 z ha hx ha hy
  have haxa : br3 a x a = 0 := (hL.mem_center_induced ℳ ha x).2
  have hs1 : koszulSign (q + i + q) (q + q) = 1 := by
    have hqq : q + q = 0 := by rcases eq_zero_or_eq_one q with rfl | rfl <;> decide
    rw [hqq, koszulSign_zero_right]
  have hs2 : koszulSign (q + i + q) (q + j) = koszulSign i (j + q) := by
    have hqi : q + i + q = i := by
      rcases eq_zero_or_eq_one q with rfl | rfl <;>
        rcases eq_zero_or_eq_one i with rfl | rfl <;> decide
    rw [hqi, add_comm q j]
  rw [hfil, haxa, map_zero, LinearMap.zero_apply, LinearMap.zero_apply, zero_add,
    hs1, one_smul, hs2]

/-- Theorem 5.1 (`\label{3-Lie-to-Lie}`, even case `q = 0`): for `a ∈ ℳ 0`, `(M, [a, ·, ·])`
is an (even) Super-Lie superalgebra. -/
theorem IsThreeSuperLieSuperalgebra.even_isSuperLieSuperalgebra [DirectSum.Decomposition ℳ]
    [Invertible (2 : R)]
    {br3 : M →ₗ[R] M →ₗ[R] M →ₗ[R] M} {a : M}
    (hL : IsThreeSuperLieSuperalgebra ℳ 0 br3) (ha : a ∈ ℳ 0) :
    IsSuperLieSuperalgebra ℳ 0 (inducedBinaryBracket br3 a) := by
  refine ⟨hL.induced_isHomogeneous ℳ ha, fun i j x y hx hy ↦ ?_, fun i j k x y z hx hy hz ↦ ?_⟩
  · simpa using hL.induced_skew_shifted ℳ a hx hy
  · have hleib := hL.induced_general_leibniz ℳ ha z hx hy
    simp only [add_zero] at hleib
    have hsk1 : inducedBinaryBracket br3 a z (inducedBinaryBracket br3 a x y) =
        -(koszulSign k (i + j) •
          inducedBinaryBracket br3 a (inducedBinaryBracket br3 a x y) z) := by
      have hxy := hL.induced_isHomogeneous ℳ ha hx hy
      rw [add_zero] at hxy
      simpa using hL.induced_skew_shifted ℳ a hz hxy
    have hsk2 : inducedBinaryBracket br3 a y (inducedBinaryBracket br3 a z x) =
        -(koszulSign k i •
          inducedBinaryBracket br3 a y (inducedBinaryBracket br3 a x z)) := by
      have hzx := hL.induced_skew_shifted ℳ a hz hx
      simp only [shiftedKoszulSign_zero] at hzx
      rw [hzx, map_neg, LinearMap.map_smul_of_tower]
    simp only [shiftedKoszulSign_zero]
    rw [hleib, hsk1, hsk2]
    have h11 : (1 : ZMod 2) + 1 = 0 := rfl
    rcases eq_zero_or_eq_one i with rfl | rfl <;>
      rcases eq_zero_or_eq_one j with rfl | rfl <;>
      rcases eq_zero_or_eq_one k with rfl | rfl <;>
      simp [h11]

/-- Theorem 5.1 (`\label{3-Lie-to-Lie}`, `LieSuperalgebra` instance for `q = 0`, `a ∈ ℳ 0`). -/
@[instance_reducible]
def IsThreeSuperLieSuperalgebra.even_toLieSuperalgebra [DirectSum.Decomposition ℳ]
    [Invertible (2 : R)] {br3 : M →ₗ[R] M →ₗ[R] M →ₗ[R] M} {a : M}
    (hL : IsThreeSuperLieSuperalgebra ℳ 0 br3) (ha : a ∈ ℳ 0) :
    LieSuperalgebra R ℳ where
  bracket := inducedBinaryBracket br3 a
  bracket_mem_grading := by
    intro i j x y hx hy
    simpa using hL.induced_isHomogeneous ℳ ha hx hy
  bracket_skew := by
    intro i j x y hx hy
    simpa using hL.induced_skew_shifted ℳ a hx hy
  bracket_jacobi := by
    intro i j x y z hx hy
    have hleib := hL.induced_general_leibniz ℳ ha z hx hy
    simpa using hleib

end InducedBinaryBracket

/-! ### Section 5 Examples and Errata Counterexamples -/

section TernaryExamples
variable {R : Type*} [CommRing R]

/-- Coordinate `ZMod 2`-grading on `Fin n → R` induced by a parity vector `p : Fin n → ZMod 2`. -/
def coordGradingFin {n : ℕ} (p : Fin n → ZMod 2) (i : ZMod 2) :
    Submodule R (Fin n → R) where
  carrier := {v | ∀ k : Fin n, p k ≠ i → v k = 0}
  zero_mem' k _ := show (0 : Fin n → R) k = 0 from rfl
  add_mem' ha hb k hk := by simp [ha k hk, hb k hk]
  smul_mem' c _ ha k hk := by simp [ha k hk]

lemma single_mem_coordGradingFin {n : ℕ} (p : Fin n → ZMod 2) (k : Fin n) :
    (Pi.single k (1 : R) : Fin n → R) ∈ coordGradingFin p (p k) := by
  intro j hj
  simp only [Pi.single_apply, ite_eq_right_iff]
  rintro rfl
  exact absurd rfl hj

/-- Bilinear map on `Fin n → R` defined by structure constants `c : Fin n → Fin n → Fin n → R`. -/
def bilinOfTableFin {n : ℕ} (c : Fin n → Fin n → Fin n → R) :
    (Fin n → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin n → R) :=
  LinearMap.mk₂ R
    (fun x y m ↦ ∑ i : Fin n, ∑ j : Fin n, x i * y j * c i j m)
    (fun x₁ x₂ y ↦ by ext m; simp [add_mul, Finset.sum_add_distrib])
    (fun r x y ↦ by
      ext m
      simp [mul_assoc, Finset.mul_sum])
    (fun x y₁ y₂ ↦ by
      ext m
      simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib])
    (fun r x y ↦ by
      ext m
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring)

/-- Trilinear map on `Fin n → R` defined by structure constants
`c : Fin n → Fin n → Fin n → Fin n → R`. -/
def trilinOfTableFin {n : ℕ} (c : Fin n → Fin n → Fin n → Fin n → R) :
    (Fin n → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin n → R) where
  toFun x := bilinOfTableFin (fun j k m ↦ ∑ i : Fin n, x i * c i j k m)
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ LinearMap.ext fun z ↦ funext fun m ↦ by
    simp [bilinOfTableFin, add_mul, Finset.sum_add_distrib, mul_add]
  map_smul' r x := LinearMap.ext fun y ↦ LinearMap.ext fun z ↦ funext fun m ↦ by
    simp only [bilinOfTableFin, LinearMap.mk₂_apply, LinearMap.smul_apply, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun i _ ↦ by ring

theorem trilinOfTableFin_apply {n : ℕ} (c : Fin n → Fin n → Fin n → Fin n → R)
    (x y z : Fin n → R) (m : Fin n) :
    trilinOfTableFin c x y z m =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, x i * y j * z k * c i j k m := by
  simp only [trilinOfTableFin, bilinOfTableFin, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.mk₂_apply, Finset.mul_sum]
  conv_lhs =>
    arg 2; ext j
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ by ring

/-- Structure constants of the `4`-dimensional odd `3`-Super-Lie superalgebra on
`⟨e₀⟩ ⊕ ⟨e₁, e₂, e₃⟩` with `[e₁, e₂, e₃] = e₀`. -/
def odd3Lie4Table (i j k m : Fin 4) : R :=
  if m ≠ 0 then 0
  else if (i = 1 ∧ j = 2 ∧ k = 3) ∨ (i = 2 ∧ j = 3 ∧ k = 1) ∨ (i = 3 ∧ j = 1 ∧ k = 2) then 1
  else if (i = 2 ∧ j = 1 ∧ k = 3) ∨ (i = 1 ∧ j = 3 ∧ k = 2) ∨ (i = 3 ∧ j = 2 ∧ k = 1) then -1
  else 0

theorem odd3Lie4_zero (x y z : Fin 4 → R) :
    trilinOfTableFin (odd3Lie4Table (R := R)) x y z 0 =
      x 1 * y 2 * z 3 - x 1 * y 3 * z 2 +
      x 2 * y 3 * z 1 - x 2 * y 1 * z 3 +
      x 3 * y 1 * z 2 - x 3 * y 2 * z 1 := by
  rw [trilinOfTableFin_apply]
  simp only [Fin.sum_univ_four, odd3Lie4Table]
  norm_num
  ring

theorem odd3Lie4_ne_zero (x y z : Fin 4 → R) {m : Fin 4} (hm : m ≠ 0) :
    trilinOfTableFin (odd3Lie4Table (R := R)) x y z m = 0 := by
  rw [trilinOfTableFin_apply]
  simp [odd3Lie4Table, hm]

/-- Example 5.1 counterexample: on `⟨e₀⟩ ⊕ ⟨e₁⟩` with `q = 1`,
setting `[e₁, e₁, e₁] = e₀` violates `ZMod 2`-graded super-skewsymmetry whenever `(2 : R) ≠ 0`. -/
theorem ex5_1_not_isThreeSuperLieSuperalgebra (h2 : (2 : R) ≠ 0) :
    let p : Fin 2 → ZMod 2 := ![0, 1]
    let br3 : (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R) :=
      trilinOfTableFin (fun i j k m ↦ if i = 1 ∧ j = 1 ∧ k = 1 ∧ m = 0 then 1 else 0)
    ¬ IsThreeSuperLieSuperalgebra (coordGradingFin (R := R) p) 1 br3 := by
  intro p br3 hL
  let e1 : Fin 2 → R := Pi.single 1 1
  have he1 : e1 ∈ coordGradingFin p 1 := single_mem_coordGradingFin p 1
  have hsk := hL.2.1 e1 he1 he1
  have hval : br3 e1 e1 e1 0 = 1 := by
    rw [trilinOfTableFin_apply]
    simp [e1, Fin.sum_univ_two]
  have hval' : (-(shiftedKoszulSign 1 1 1 • br3 e1 e1 e1)) 0 = -1 := by
    have hs : shiftedKoszulSign 1 1 1 = 1 := by decide
    simp [hs, hval]
  have h0 : (1 : R) = -1 := by
    have hc := congrFun hsk 0
    rw [hval, hval'] at hc
    exact hc
  apply h2
  calc
    (2 : R) = 1 + 1 := one_add_one_eq_two.symm
    _ = 1 + -1 := by nth_rw 2 [h0]
    _ = 0 := add_neg_cancel 1

/-- Repaired odd `3`-Super-Lie superalgebra in dimension `4`: on `⟨e₀⟩ ⊕ ⟨e₁, e₂, e₃⟩` with
`q = 1`, `[e₁, e₂, e₃] = e₀` (extended alternatingly on `{e₁, e₂, e₃}`) defines a genuine odd
`3`-Super-Lie superalgebra. -/
theorem ex5_1_repaired_isThreeSuperLieSuperalgebra :
    let p : Fin 4 → ZMod 2 := ![0, 1, 1, 1]
    IsThreeSuperLieSuperalgebra (coordGradingFin (R := R) p) 1
      (trilinOfTableFin (odd3Lie4Table (R := R))) := by
  intro p
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j k x y z hx hy hz m hm
    rcases m with ⟨_ | _ | _ | _ | m, hm'⟩
    · have h0 : (⟨0, hm'⟩ : Fin 4) = 0 := rfl
      rw [h0] at hm ⊢
      rcases eq_zero_or_eq_one i with rfl | rfl <;>
        rcases eq_zero_or_eq_one j with rfl | rfl <;>
        rcases eq_zero_or_eq_one k with rfl | rfl
      · rw [odd3Lie4_zero]
        have hx1 := hx 1 (by decide); have hx2 := hx 2 (by decide); have hx3 := hx 3 (by decide)
        simp [hx1, hx2, hx3]
      · exact absurd rfl hm
      · exact absurd rfl hm
      · rw [odd3Lie4_zero]
        have hx1 := hx 1 (by decide); have hx2 := hx 2 (by decide); have hx3 := hx 3 (by decide)
        simp [hx1, hx2, hx3]
      · exact absurd rfl hm
      · rw [odd3Lie4_zero]
        have hy1 := hy 1 (by decide); have hy2 := hy 2 (by decide); have hy3 := hy 3 (by decide)
        simp [hy1, hy2, hy3]
      · rw [odd3Lie4_zero]
        have hz1 := hz 1 (by decide); have hz2 := hz 2 (by decide); have hz3 := hz 3 (by decide)
        simp [hz1, hz2, hz3]
      · exact absurd rfl hm
    · have h1 : (⟨1, hm'⟩ : Fin 4) = 1 := rfl
      rw [h1]; exact odd3Lie4_ne_zero x y z (by decide)
    · have h2 : (⟨2, hm'⟩ : Fin 4) = 2 := rfl
      rw [h2]; exact odd3Lie4_ne_zero x y z (by decide)
    · have h3 : (⟨3, hm'⟩ : Fin 4) = 3 := rfl
      rw [h3]; exact odd3Lie4_ne_zero x y z (by decide)
    · omega
  · intro i j x y z hx hy
    ext m
    simp only [Pi.neg_apply, Pi.smul_apply]
    rcases m with ⟨_ | _ | _ | _ | m, hm'⟩
    · have h0 : (⟨0, hm'⟩ : Fin 4) = 0 := rfl
      rw [h0, odd3Lie4_zero, odd3Lie4_zero]
      rcases eq_zero_or_eq_one i with rfl | rfl <;>
        rcases eq_zero_or_eq_one j with rfl | rfl
      · have hx1 := hx 1 (by decide); have hx2 := hx 2 (by decide); have hx3 := hx 3 (by decide)
        have hs : shiftedKoszulSign 1 0 0 = -1 := by decide
        simp [hs, hx1, hx2, hx3]
      · have hx1 := hx 1 (by decide); have hx2 := hx 2 (by decide); have hx3 := hx 3 (by decide)
        have hs : shiftedKoszulSign 1 0 1 = 1 := by decide
        simp [hs, hx1, hx2, hx3]
      · have hy1 := hy 1 (by decide); have hy2 := hy 2 (by decide); have hy3 := hy 3 (by decide)
        have hs : shiftedKoszulSign 1 1 0 = 1 := by decide
        simp [hs, hy1, hy2, hy3]
      · have hs : shiftedKoszulSign 1 1 1 = 1 := by decide
        simp only [hs, one_smul]
        ring
    · have h1 : (⟨1, hm'⟩ : Fin 4) = 1 := rfl
      rw [h1]; simp [odd3Lie4_ne_zero]
    · have h2 : (⟨2, hm'⟩ : Fin 4) = 2 := rfl
      rw [h2]; simp [odd3Lie4_ne_zero]
    · have h3 : (⟨3, hm'⟩ : Fin 4) = 3 := rfl
      rw [h3]; simp [odd3Lie4_ne_zero]
    · omega
  · intro j k x y z hy hz
    ext m
    simp only [Pi.neg_apply, Pi.smul_apply]
    rcases m with ⟨_ | _ | _ | _ | m, hm'⟩
    · have h0 : (⟨0, hm'⟩ : Fin 4) = 0 := rfl
      rw [h0, odd3Lie4_zero, odd3Lie4_zero]
      rcases eq_zero_or_eq_one j with rfl | rfl <;>
        rcases eq_zero_or_eq_one k with rfl | rfl
      · have hy1 := hy 1 (by decide); have hy2 := hy 2 (by decide); have hy3 := hy 3 (by decide)
        have hs : shiftedKoszulSign 1 0 0 = -1 := by decide
        simp [hs, hy1, hy2, hy3]
      · have hy1 := hy 1 (by decide); have hy2 := hy 2 (by decide); have hy3 := hy 3 (by decide)
        have hs : shiftedKoszulSign 1 0 1 = 1 := by decide
        simp [hs, hy1, hy2, hy3]
      · have hz1 := hz 1 (by decide); have hz2 := hz 2 (by decide); have hz3 := hz 3 (by decide)
        have hs : shiftedKoszulSign 1 1 0 = 1 := by decide
        simp [hs, hz1, hz2, hz3]
      · have hs : shiftedKoszulSign 1 1 1 = 1 := by decide
        simp only [hs, one_smul]
        ring
    · have h1 : (⟨1, hm'⟩ : Fin 4) = 1 := rfl
      rw [h1]; simp [odd3Lie4_ne_zero]
    · have h2 : (⟨2, hm'⟩ : Fin 4) = 2 := rfl
      rw [h2]; simp [odd3Lie4_ne_zero]
    · have h3 : (⟨3, hm'⟩ : Fin 4) = 3 := rfl
      rw [h3]; simp [odd3Lie4_ne_zero]
    · omega
  · intro i j k l x y z t u hx hy hz ht
    ext m
    simp only [Pi.add_apply, Pi.smul_apply]
    rcases m with ⟨_ | _ | _ | _ | m, hm'⟩
    · have h0 : (⟨0, hm'⟩ : Fin 4) = 0 := rfl
      rw [h0, odd3Lie4_zero, odd3Lie4_zero, odd3Lie4_zero, odd3Lie4_zero]
      simp [odd3Lie4_ne_zero]
    · have h1 : (⟨1, hm'⟩ : Fin 4) = 1 := rfl
      rw [h1]; simp [odd3Lie4_ne_zero]
    · have h2 : (⟨2, hm'⟩ : Fin 4) = 2 := rfl
      rw [h2]; simp [odd3Lie4_ne_zero]
    · have h3 : (⟨3, hm'⟩ : Fin 4) = 3 := rfl
      rw [h3]; simp [odd3Lie4_ne_zero]
    · omega

/-- Theorem 5.1 odd-`q` counterexample: for the repaired `4`-dimensional
odd `3`-Super-Lie superalgebra (`q = 1`) and `a = e₁ ∈ ℳ 1`, the induced bracket `[e₂, e₃]_{e₁}`
satisfies `[e₂, e₃]_{e₁} = e₀` while `[e₃, e₂]_{e₁} = -e₀`, violating even Lie superalgebra
skew-symmetry whenever `(2 : R) ≠ 0`. -/
theorem thm5_1_odd_counterexample (h2 : (2 : R) ≠ 0) :
    let p : Fin 4 → ZMod 2 := ![0, 1, 1, 1]
    let e1 : Fin 4 → R := Pi.single 1 1
    ¬ IsSuperLieSuperalgebra (coordGradingFin (R := R) p) 0
      (inducedBinaryBracket (trilinOfTableFin (odd3Lie4Table (R := R))) e1) := by
  intro p e1 hLie
  let e2 : Fin 4 → R := Pi.single 2 1
  let e3 : Fin 4 → R := Pi.single 3 1
  have he2 : e2 ∈ coordGradingFin p 1 := single_mem_coordGradingFin p 2
  have he3 : e3 ∈ coordGradingFin p 1 := single_mem_coordGradingFin p 3
  have hsk := hLie.2.1 he2 he3
  have hv1 :
      inducedBinaryBracket (trilinOfTableFin (odd3Lie4Table (R := R))) e1 e2 e3 0 = 1 := by
    rw [inducedBinaryBracket_apply, odd3Lie4_zero]
    simp [e1, e2, e3]
  have hv2' : (-(shiftedKoszulSign 0 1 1 •
      inducedBinaryBracket (trilinOfTableFin (odd3Lie4Table (R := R))) e1 e3 e2)) 0 = -1 := by
    have hs : shiftedKoszulSign 0 1 1 = -1 := by decide
    have hv3 :
        inducedBinaryBracket (trilinOfTableFin (odd3Lie4Table (R := R))) e1 e3 e2 0 = -1 := by
      rw [inducedBinaryBracket_apply, odd3Lie4_zero]
      simp [e1, e2, e3]
    simp only [Pi.neg_apply, Pi.smul_apply, hs, hv3]
    simp
  have h0 : (1 : R) = -1 := by
    have hc := congrFun hsk 0
    rw [hv1, hv2'] at hc
    exact hc
  apply h2
  calc
    (2 : R) = 1 + 1 := one_add_one_eq_two.symm
    _ = 1 + -1 := by nth_rw 2 [h0]
    _ = 0 := add_neg_cancel 1

/-- Structure constants of the `4`-dimensional even `3`-Lie superalgebra on
`⟨e₀, e₁⟩ ⊕ ⟨e₂, e₃⟩` with `[e₀, e₁, e₂] = e₃`. -/
def even3Lie4Table (i j k m : Fin 4) : R :=
  if m ≠ 3 then 0
  else if (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 1 ∧ j = 2 ∧ k = 0) ∨ (i = 2 ∧ j = 0 ∧ k = 1) then 1
  else if (i = 1 ∧ j = 0 ∧ k = 2) ∨ (i = 0 ∧ j = 2 ∧ k = 1) ∨ (i = 2 ∧ j = 1 ∧ k = 0) then -1
  else 0

theorem even3Lie4_three (x y z : Fin 4 → R) :
    trilinOfTableFin (even3Lie4Table (R := R)) x y z 3 =
      x 0 * y 1 * z 2 - x 0 * y 2 * z 1 +
      x 1 * y 2 * z 0 - x 1 * y 0 * z 2 +
      x 2 * y 0 * z 1 - x 2 * y 1 * z 0 := by
  rw [trilinOfTableFin_apply]
  simp only [Fin.sum_univ_four, even3Lie4Table]
  norm_num
  ring

theorem even3Lie4_ne_three (x y z : Fin 4 → R) {m : Fin 4} (hm : m ≠ 3) :
    trilinOfTableFin (even3Lie4Table (R := R)) x y z m = 0 := by
  rw [trilinOfTableFin_apply]
  simp [even3Lie4Table, hm]

/-- The `4`-dimensional graded bracket `even3Lie4Table` with parity `p = ![0, 0, 1, 1]` is a
genuine even (`q = 0`) `3`-Super-Lie superalgebra. -/
theorem even3Lie4_isThreeSuperLieSuperalgebra :
    let p : Fin 4 → ZMod 2 := ![0, 0, 1, 1]
    IsThreeSuperLieSuperalgebra (coordGradingFin (R := R) p) 0
      (trilinOfTableFin (even3Lie4Table (R := R))) := by
  intro p
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j k x y z hx hy hz m hm
    rcases m with ⟨_ | _ | _ | _ | m, hm'⟩
    · have h0 : (⟨0, hm'⟩ : Fin 4) = 0 := rfl
      rw [h0]; exact even3Lie4_ne_three x y z (by decide)
    · have h1 : (⟨1, hm'⟩ : Fin 4) = 1 := rfl
      rw [h1]; exact even3Lie4_ne_three x y z (by decide)
    · have h2 : (⟨2, hm'⟩ : Fin 4) = 2 := rfl
      rw [h2]; exact even3Lie4_ne_three x y z (by decide)
    · have h3 : (⟨3, hm'⟩ : Fin 4) = 3 := rfl
      rw [h3] at hm ⊢
      rcases eq_zero_or_eq_one i with rfl | rfl <;>
        rcases eq_zero_or_eq_one j with rfl | rfl <;>
        rcases eq_zero_or_eq_one k with rfl | rfl
      · rw [even3Lie4_three]
        simp [hx 2 (by decide), hy 2 (by decide), hz 2 (by decide)]
      · exact absurd rfl hm
      · exact absurd rfl hm
      · rw [even3Lie4_three]
        simp [hx 2 (by decide), hy 0 (by decide), hy 1 (by decide),
          hz 0 (by decide), hz 1 (by decide)]
      · exact absurd rfl hm
      · rw [even3Lie4_three]
        simp [hx 0 (by decide), hx 1 (by decide), hy 2 (by decide),
          hz 0 (by decide), hz 1 (by decide)]
      · rw [even3Lie4_three]
        simp [hx 0 (by decide), hx 1 (by decide), hy 0 (by decide),
          hy 1 (by decide), hz 2 (by decide)]
      · exact absurd rfl hm
    · omega
  · intro i j x y z hx hy
    ext m
    simp only [Pi.neg_apply, Pi.smul_apply]
    rcases m with ⟨_ | _ | _ | _ | m, hm'⟩
    · have h0 : (⟨0, hm'⟩ : Fin 4) = 0 := rfl
      rw [h0]; simp [even3Lie4_ne_three]
    · have h1 : (⟨1, hm'⟩ : Fin 4) = 1 := rfl
      rw [h1]; simp [even3Lie4_ne_three]
    · have h2 : (⟨2, hm'⟩ : Fin 4) = 2 := rfl
      rw [h2]; simp [even3Lie4_ne_three]
    · have h3 : (⟨3, hm'⟩ : Fin 4) = 3 := rfl
      rw [h3, even3Lie4_three, even3Lie4_three]
      rcases eq_zero_or_eq_one i with rfl | rfl <;>
        rcases eq_zero_or_eq_one j with rfl | rfl
      · have hs : shiftedKoszulSign 0 0 0 = 1 := by decide
        simp only [hs, one_smul]; ring
      · have hs : shiftedKoszulSign 0 0 1 = 1 := by decide
        simp only [hs, one_smul]; ring
      · have hs : shiftedKoszulSign 0 1 0 = 1 := by decide
        simp only [hs, one_smul]; ring
      · have hs : shiftedKoszulSign 0 1 1 = -1 := by decide
        simp [hs, hx 0 (by decide), hx 1 (by decide), hy 0 (by decide), hy 1 (by decide)]
    · omega
  · intro j k x y z hy hz
    ext m
    simp only [Pi.neg_apply, Pi.smul_apply]
    rcases m with ⟨_ | _ | _ | _ | m, hm'⟩
    · have h0 : (⟨0, hm'⟩ : Fin 4) = 0 := rfl
      rw [h0]; simp [even3Lie4_ne_three]
    · have h1 : (⟨1, hm'⟩ : Fin 4) = 1 := rfl
      rw [h1]; simp [even3Lie4_ne_three]
    · have h2 : (⟨2, hm'⟩ : Fin 4) = 2 := rfl
      rw [h2]; simp [even3Lie4_ne_three]
    · have h3 : (⟨3, hm'⟩ : Fin 4) = 3 := rfl
      rw [h3, even3Lie4_three, even3Lie4_three]
      rcases eq_zero_or_eq_one j with rfl | rfl <;>
        rcases eq_zero_or_eq_one k with rfl | rfl
      · have hs : shiftedKoszulSign 0 0 0 = 1 := by decide
        simp only [hs, one_smul]; ring
      · have hs : shiftedKoszulSign 0 0 1 = 1 := by decide
        simp only [hs, one_smul]; ring
      · have hs : shiftedKoszulSign 0 1 0 = 1 := by decide
        simp only [hs, one_smul]; ring
      · have hs : shiftedKoszulSign 0 1 1 = -1 := by decide
        simp [hs, hy 0 (by decide), hy 1 (by decide), hz 0 (by decide), hz 1 (by decide)]
    · omega
  · intro i j k l x y z t u hx hy hz ht
    ext m
    simp only [Pi.add_apply, Pi.smul_apply]
    rcases m with ⟨_ | _ | _ | _ | m, hm'⟩
    · have h0 : (⟨0, hm'⟩ : Fin 4) = 0 := rfl
      rw [h0]; simp [even3Lie4_ne_three]
    · have h1 : (⟨1, hm'⟩ : Fin 4) = 1 := rfl
      rw [h1]; simp [even3Lie4_ne_three]
    · have h2 : (⟨2, hm'⟩ : Fin 4) = 2 := rfl
      rw [h2]; simp [even3Lie4_ne_three]
    · have h3 : (⟨3, hm'⟩ : Fin 4) = 3 := rfl
      rw [h3, even3Lie4_three, even3Lie4_three, even3Lie4_three, even3Lie4_three]
      simp [even3Lie4_ne_three]
    · omega

/-- Odd linear operator `R(e₀) = R(e₁) = e₂`, `R(e₂) = e₁`, `R(e₃) = 0` on `Fin 4 → R`. -/
def oddRB4Op : (Fin 4 → R) →ₗ[R] (Fin 4 → R) where
  toFun v := ![0, v 2, v 0 + v 1, 0]
  map_add' u v := by
    ext m
    rcases m with ⟨_ | _ | _ | _ | m, hm'⟩
    · simp
    · rfl
    · change (u 0 + v 0) + (u 1 + v 1) = (u 0 + u 1) + (v 0 + v 1); ring
    · simp
    · omega
  map_smul' r v := by
    ext m
    rcases m with ⟨_ | _ | _ | _ | m, hm'⟩
    · change (0 : R) = r * 0; ring
    · rfl
    · change r * v 0 + r * v 1 = r * (v 0 + v 1); ring
    · change (0 : R) = r * 0; ring
    · omega

/-- Proposition 5.1 odd-`r` counterexample: on the `4`-dimensional even `3`-Lie superalgebra
`even3Lie4Table` (`q = 0`), `oddRB4Op` is an odd (`r = 1`) ternary Rota-Baxter operator, yet
`ternaryRotaBaxterBracket` violates `ZMod 2`-graded super-skewsymmetry in the last two slots
whenever `(2 : R) ≠ 0`. -/
theorem prop5_1_odd_counterexample (h2 : (2 : R) ≠ 0) :
    let p : Fin 4 → ZMod 2 := ![0, 0, 1, 1]
    let br3 := trilinOfTableFin (even3Lie4Table (R := R))
    IsThreeSuperLieSuperalgebra (coordGradingFin (R := R) p) 0 br3 ∧
    IsTernaryRotaBaxterSuper (coordGradingFin (R := R) p) 0 br3 1 (oddRB4Op (R := R)) ∧
    ∀ [DirectSum.Decomposition (coordGradingFin (R := R) p)],
      ¬ IsThreeSuperLieSuperalgebra (coordGradingFin (R := R) p) 0
        (ternaryRotaBaxterBracket (coordGradingFin (R := R) p) 0 br3 1 (oddRB4Op (R := R))) := by
  intro p br3
  refine ⟨even3Lie4_isThreeSuperLieSuperalgebra, ⟨?_, ?_⟩, ?_⟩
  · rw [TauCeti.LinearMap.isHomogeneous_def]
    intro i v hv m hm
    rcases m with ⟨_ | _ | _ | _ | m, hm'⟩
    · rfl
    · have h1 : (⟨1, hm'⟩ : Fin 4) = 1 := rfl
      rw [h1] at hm ⊢
      rcases eq_zero_or_eq_one i with rfl | rfl
      · exact hv 2 (by decide)
      · exact absurd rfl hm
    · have h2' : (⟨2, hm'⟩ : Fin 4) = 2 := rfl
      rw [h2'] at hm ⊢
      rcases eq_zero_or_eq_one i with rfl | rfl
      · exact absurd rfl hm
      · simp [oddRB4Op, hv 0 (by decide), hv 1 (by decide)]
    · rfl
    · omega
  · intro i j x y z _ _
    have hzero : ∀ u v w : Fin 4 → R,
        br3 (oddRB4Op u) (oddRB4Op v) (oddRB4Op w) = 0 := by
      intro u v w
      ext m
      rcases m with ⟨_ | _ | _ | _ | m, hm'⟩
      · have h0 : (⟨0, hm'⟩ : Fin 4) = 0 := rfl
        rw [h0]; exact even3Lie4_ne_three _ _ _ (by decide)
      · have h1 : (⟨1, hm'⟩ : Fin 4) = 1 := rfl
        rw [h1]; exact even3Lie4_ne_three _ _ _ (by decide)
      · have h2' : (⟨2, hm'⟩ : Fin 4) = 2 := rfl
        rw [h2']; exact even3Lie4_ne_three _ _ _ (by decide)
      · have h3 : (⟨3, hm'⟩ : Fin 4) = 3 := rfl
        rw [h3, even3Lie4_three]
        simp [oddRB4Op]
      · omega
    rw [hzero]
    ext m
    rcases m with ⟨_ | _ | _ | _ | m, hm'⟩
    · rfl
    · have h1 : (⟨1, hm'⟩ : Fin 4) = 1 := rfl
      rw [h1]
      simp only [oddRB4Op, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply]
      dsimp only [br3]
      repeat rw [even3Lie4_ne_three _ _ _ (by decide)]
      simp
    · have h2' : (⟨2, hm'⟩ : Fin 4) = 2 := rfl
      rw [h2']
      simp only [oddRB4Op, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply]
      dsimp only [br3]
      repeat rw [even3Lie4_ne_three _ _ _ (by decide)]
      simp
    · rfl
    · omega
  · intro _ hL
    let e0 : Fin 4 → R := Pi.single 0 1
    let e1 : Fin 4 → R := Pi.single 1 1
    let e2 : Fin 4 → R := Pi.single 2 1
    have he0 : e0 ∈ coordGradingFin p 0 := single_mem_coordGradingFin p 0
    have he1 : e1 ∈ coordGradingFin p 0 := single_mem_coordGradingFin p 1
    have he2 : e2 ∈ coordGradingFin p 1 := single_mem_coordGradingFin p 2
    have hsk := hL.2.2.1 e0 he1 he2
    have hv1 :
        ternaryRotaBaxterBracket (coordGradingFin (R := R) p) 0 br3 1 (oddRB4Op (R := R))
          e0 e1 e2 3 = -1 := by
      rw [ternaryRotaBaxterBracket_apply_of_mem _ 0 br3 1 _ e2 he0 he1]
      have hk1 : koszulSign (1 : ZMod 2) (1 + 0 + 0) = -1 := by decide
      have hk2 : koszulSign (1 : ZMod 2) (0 + 0) = 1 := by decide
      dsimp only [br3]
      simp only [Pi.add_apply, Pi.neg_apply, hk1, hk2, Units.neg_smul, one_smul]
      rw [even3Lie4_three, even3Lie4_three, even3Lie4_three]
      simp [oddRB4Op, e0, e1, e2]
    have hv2 :
        ternaryRotaBaxterBracket (coordGradingFin (R := R) p) 0 br3 1 (oddRB4Op (R := R))
          e0 e2 e1 3 = -1 := by
      rw [ternaryRotaBaxterBracket_apply_of_mem _ 0 br3 1 _ e1 he0 he2]
      have hk1 : koszulSign (1 : ZMod 2) (1 + 1 + 0) = 1 := by decide
      have hk2 : koszulSign (1 : ZMod 2) (0 + 1) = -1 := by decide
      dsimp only [br3]
      simp only [Pi.add_apply, Pi.neg_apply, hk1, hk2, Units.neg_smul, one_smul]
      rw [even3Lie4_three, even3Lie4_three, even3Lie4_three]
      simp [oddRB4Op, e0, e1, e2]
    have hs : shiftedKoszulSign 0 0 1 = 1 := by decide
    have h0 : (-1 : R) = 1 := by
      have hc := congrFun hsk 3
      rw [hv1] at hc
      simp only [Pi.neg_apply, hs, one_smul, hv2, neg_neg] at hc
      exact hc
    apply h2
    calc
      (2 : R) = 1 + 1 := one_add_one_eq_two.symm
      _ = 1 + -1 := by nth_rw 2 [← h0]
      _ = 0 := add_neg_cancel 1

end TernaryExamples

end Papers.arxiv_2407_00618
