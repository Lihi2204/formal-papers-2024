module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Natalia S. Dergacheva and Anton A. Klyachko, "Forester's lattices and small non-Leighton
complexes", arXiv:2407.06680, https://arxiv.org/abs/2407.06680 (DOI: 10.1142/S1793525324500547).
Original paper copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Combinatorics.PolygonalComplex.Cover
public import PaperLib.GroupTheory.SpecificGroups.BaumslagSolitarCommensurability
public import Papers.arxiv_2407_06680.Complexes

import Mathlib.Tactic.Group

/-!
# Commensurability of $\pi_1(L)$ with $\mathrm{BS}(4, 16)$ and the Double Cover $\tilde{L}$

This module formalizes Section 3 and Fact (1) of `arXiv:2407.06680`:

1. We define the surjective modulo-$2$ homomorphism
   `pi1LModTwoHom : Pi1L →* Multiplicative (ZMod 2)` sending $c_\circ \mapsto 1$ and
   $y, t \mapsto 0$, and show that its kernel `pi1LKerTwo` has index $2$ in `Pi1L`.
2. We construct the five-generator, four-relator Schreier presentation `Pi1LKerSchreier`
   $\langle q, y, t, \hat{y}, \hat{t} \mid [y, q] = 1,\; [\hat{y}, q] = 1,\;
   t^{-1} q t = q^4,\; \hat{t}^{-1} q \hat{t} = q^4 \rangle$, prove the Schreier isomorphism
   `pi1LKerTwoEquivSchreier : pi1LKerTwo ≃* Pi1LKerSchreier` using the permutation action on
   `Fin 2 × Pi1LKerSchreier` corresponding to the transversal $T = \{1, c_\circ^{-1}\}$, and
   establish the Tietze simplification isomorphism
   `pi1LKerSchreierEquivAscendingGBS : Pi1LKerSchreier ≃* BaumslagSolitar.AscendingGBS 4 4 _`
   via the substitutions $y' = y t$ and $y'' = \hat{y} t$.
3. Composing with `BaumslagSolitar.bs416KerFourMulEquiv`, we identify `pi1LKerTwo` with the
   index-$4$ kernel `BaumslagSolitar.bs416KerFour ≤ BaumslagSolitar 4 16`, deduce that
   $\pi_1(L)$ is abstractly commensurable with $\mathrm{BS}(4, 16)$, and conclude that
   $\pi_1(K) \cong \mathrm{BS}(2, 4)$ and $\pi_1(L)$ are not abstractly commensurable.
4. Realizing the index-$2$ kernel geometrically via an explicit `Equiv.Perm (Fin 2)` $1$-cocycle
   `lDoubleCoverCocycle` on `complexL` (assigning the transposition `Equiv.swap 0 1` to $c_\circ$
   and $t_1$, and `1` to $c_\bullet, y, z, t$), we build the connected finite $2$-sheeted cover
   `complexLTilde` with $4$ vertices, $12$ geometric edges, and $8$ faces, prove
   $\pi_1(\tilde{L}) \cong \mathrm{bs416KerFour}$ (an index-$4$ subgroup of the one-relator group
   $\mathrm{BS}(4, 16)$), and conclude that $\pi_1(K)$ and $\pi_1(\tilde{L})$ are not abstractly
   commensurable.

## Main declarations

- `pi1LModTwoHom`, `pi1LModTwoHom_surjective`, `pi1LKerTwo`, `pi1LKerTwo_index`,
  `instFiniteIndexPi1LKerTwo`: index-$2$ kernel of $\pi_1(L) \to \mathbb{Z}/2\mathbb{Z}$.
- `Pi1LKerSchreier`, `Pi1LKerSchreier.q`, `Pi1LKerSchreier.y`, `Pi1LKerSchreier.t`,
  `Pi1LKerSchreier.yHat`, `Pi1LKerSchreier.tHat`, `Pi1LKerSchreier.lift`,
  `Pi1LKerSchreier.hom_ext`, `pi1LKerTwoEquivSchreier`: Schreier presentation and isomorphism for
  `pi1LKerTwo`.
- `pi1LKerSchreierEquivAscendingGBS`, `pi1LKerTwoEquivBS416KerFour`: Tietze simplification to
  `BaumslagSolitar.AscendingGBS 4 4 _` and identification with `BaumslagSolitar.bs416KerFour`.
- `isAbstractlyCommensurable_pi1L_bs416`, `isAbstractlyCommensurable_complexL_bs416`,
  `not_isAbstractlyCommensurable_pi1K_pi1L`: commensurability of $\pi_1(L)$ with
  $\mathrm{BS}(4, 16)$ and incommensurability of $\pi_1(K)$ and $\pi_1(L)$.
- `lDoubleCoverCocycle`, `isCocycle1_lDoubleCoverCocycle`, `complexLTilde`,
  `complexLTildeBase`, `card_complexLTilde_vertices`, `card_complexLTilde_geomEdges`,
  `card_complexLTilde_faces`, `isPathConnected_complexLTilde`,
  `complexLTildeFundamentalGroupEquiv`, `not_isAbstractlyCommensurable_pi1K_pi1LTilde`:
  the $2$-sheeted cover $\tilde{L}$ of $L$, its cell counts, connectedness, fundamental group
  isomorphism with `BaumslagSolitar.bs416KerFour`, and incommensurability with $\pi_1(K)$.

## Source correspondence

- `arXiv:2407.06680`, Section 3 (index-$2$ subgroup $H \le \pi_1(L)$, Schreier presentation with
  transversal $T = \{1, c_\circ^{-1}\}$, Tietze simplification via $y' = y t$ and
  $y'' = \hat{y} t$, isomorphism $H \cong \tilde{H} \le \mathrm{BS}(4, 16)$, commensurability
  with $\mathrm{BS}(4, 16)$, and incommensurability with $\pi_1(K) \cong \mathrm{BS}(2, 4)$).
- `arXiv:2407.06680`, Section 1, Fact (1) (finite cover $\tilde{L}$ of $L$ whose fundamental group
  is a finite-index subgroup of the one-relator group $\mathrm{BS}(4, 16)$).
-/

public section

namespace Papers.arxiv_2407_06680

open TauCeti TauCeti.PolygonalComplex BaumslagSolitar

/-! ### 1. The Index-2 Kernel `pi1LKerTwo ≤ Pi1L` -/

/-- Surjective modulo-$2$ homomorphism `Pi1L →* Multiplicative (ZMod 2)` sending $c_\circ \mapsto 1$
and $y, t \mapsto 0$. -/
def pi1LModTwoHom : Pi1L →* Multiplicative (ZMod 2) :=
  Pi1L.lift (Multiplicative.ofAdd (1 : ZMod 2)) 1 1 (by simp)
    (Multiplicative.toAdd.injective (by decide))

@[simp] theorem pi1LModTwoHom_cWhite :
    pi1LModTwoHom Pi1L.cWhite = Multiplicative.ofAdd (1 : ZMod 2) := Pi1L.lift_cWhite _ _ _ _ _
@[simp] theorem pi1LModTwoHom_y : pi1LModTwoHom Pi1L.y = 1 := Pi1L.lift_y _ _ _ _ _
@[simp] theorem pi1LModTwoHom_t : pi1LModTwoHom Pi1L.t = 1 := Pi1L.lift_t _ _ _ _ _

/-- `pi1LModTwoHom` is surjective onto `Multiplicative (ZMod 2)`. -/
theorem pi1LModTwoHom_surjective : Function.Surjective pi1LModTwoHom := fun z ↦ by
  rcases eq_or_ne z 1 with rfl | hz
  · exact ⟨1, map_one _⟩
  · refine ⟨Pi1L.cWhite, ?_⟩
    rw [pi1LModTwoHom_cWhite]
    have hadd : Multiplicative.toAdd z ≠ 0 := fun h ↦ hz (Multiplicative.toAdd.injective h)
    have haux : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    exact Multiplicative.toAdd.injective (haux (Multiplicative.toAdd z) hadd).symm

/-- The index-$2$ kernel $H = \ker(\mathrm{Pi1L} \to \mathbb{Z}/2\mathbb{Z})$. -/
def pi1LKerTwo : Subgroup Pi1L := pi1LModTwoHom.ker

/-- Definitional unfolding of `pi1LKerTwo`. -/
theorem pi1LKerTwo_def : pi1LKerTwo = pi1LModTwoHom.ker := by rfl

@[simp] theorem mem_pi1LKerTwo_iff {g : Pi1L} : g ∈ pi1LKerTwo ↔ pi1LModTwoHom g = 1 := Iff.rfl

/-- `pi1LKerTwo` has index `2` in `Pi1L`. -/
theorem pi1LKerTwo_index : pi1LKerTwo.index = 2 := by
  rw [Subgroup.index, pi1LKerTwo_def,
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective pi1LModTwoHom
      pi1LModTwoHom_surjective).toEquiv,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- `pi1LKerTwo` has finite index in `Pi1L`. -/
instance instFiniteIndexPi1LKerTwo : pi1LKerTwo.FiniteIndex :=
  ⟨by rw [pi1LKerTwo_index]; decide⟩

/-! ### 2. The Schreier Presentation `Pi1LKerSchreier` -/

/-- First Schreier relator $[y, q] = y^{-1} q^{-1} y q$ on `Fin 5`
(`0 = q`, `1 = y`, `2 = t`, `3 = yHat`, `4 = tHat`). -/
@[expose] def pi1LKerRel1 : FreeGroup (Fin 5) :=
  (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0)⁻¹ * FreeGroup.of 1 * FreeGroup.of 0

/-- Second Schreier relator $[\hat{y}, q] = \hat{y}^{-1} q^{-1} \hat{y} q$ on `Fin 5`. -/
@[expose] def pi1LKerRel2 : FreeGroup (Fin 5) :=
  (FreeGroup.of 3)⁻¹ * (FreeGroup.of 0)⁻¹ * FreeGroup.of 3 * FreeGroup.of 0

/-- Third Schreier relator $t^{-1} q t q^{-4}$ on `Fin 5`. -/
@[expose] def pi1LKerRel3 : FreeGroup (Fin 5) :=
  (FreeGroup.of 2)⁻¹ * FreeGroup.of 0 * FreeGroup.of 2 * (FreeGroup.of 0) ^ (-4 : ℤ)

/-- Fourth Schreier relator $\hat{t}^{-1} q \hat{t} q^{-4}$ on `Fin 5`. -/
@[expose] def pi1LKerRel4 : FreeGroup (Fin 5) :=
  (FreeGroup.of 4)⁻¹ * FreeGroup.of 0 * FreeGroup.of 4 * (FreeGroup.of 0) ^ (-4 : ℤ)

/-- Definitional unfolding of `pi1LKerRel1`. -/
theorem pi1LKerRel1_def :
    pi1LKerRel1 = (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0)⁻¹ * FreeGroup.of 1 * FreeGroup.of 0 := rfl

/-- Definitional unfolding of `pi1LKerRel2`. -/
theorem pi1LKerRel2_def :
    pi1LKerRel2 = (FreeGroup.of 3)⁻¹ * (FreeGroup.of 0)⁻¹ * FreeGroup.of 3 * FreeGroup.of 0 := rfl

/-- Definitional unfolding of `pi1LKerRel3`. -/
theorem pi1LKerRel3_def :
    pi1LKerRel3 =
      (FreeGroup.of 2)⁻¹ * FreeGroup.of 0 * FreeGroup.of 2 * (FreeGroup.of 0) ^ (-4 : ℤ) := rfl

/-- Definitional unfolding of `pi1LKerRel4`. -/
theorem pi1LKerRel4_def :
    pi1LKerRel4 =
      (FreeGroup.of 4)⁻¹ * FreeGroup.of 0 * FreeGroup.of 4 * (FreeGroup.of 0) ^ (-4 : ℤ) := rfl

/-- The four-relator set for the Schreier presentation of `pi1LKerTwo`. -/
@[expose] def pi1LKerSchreierRels : Set (FreeGroup (Fin 5)) :=
  {pi1LKerRel1, pi1LKerRel2, pi1LKerRel3, pi1LKerRel4}

/-- The five-generator, four-relator Schreier presentation
$\langle q, y, t, \hat{y}, \hat{t} \mid [y, q] = 1,\; [\hat{y}, q] = 1,\;
t^{-1} q t = q^4,\; \hat{t}^{-1} q \hat{t} = q^4 \rangle$ on `Fin 5`. -/
abbrev Pi1LKerSchreier : Type := PresentedGroup pi1LKerSchreierRels

namespace Pi1LKerSchreier

/-- Generator $q$ (`0 : Fin 5`) of `Pi1LKerSchreier`. -/
@[expose] def q : Pi1LKerSchreier := PresentedGroup.of 0
/-- Generator $y$ (`1 : Fin 5`) of `Pi1LKerSchreier`. -/
@[expose] def y : Pi1LKerSchreier := PresentedGroup.of 1
/-- Generator $t$ (`2 : Fin 5`) of `Pi1LKerSchreier`. -/
@[expose] def t : Pi1LKerSchreier := PresentedGroup.of 2
/-- Generator $\hat{y}$ (`3 : Fin 5`) of `Pi1LKerSchreier`. -/
@[expose] def yHat : Pi1LKerSchreier := PresentedGroup.of 3
/-- Generator $\hat{t}$ (`4 : Fin 5`) of `Pi1LKerSchreier`. -/
@[expose] def tHat : Pi1LKerSchreier := PresentedGroup.of 4

/-- Definitional unfolding of `Pi1LKerSchreier.q`. -/
theorem q_def : q = PresentedGroup.of 0 := rfl
/-- Definitional unfolding of `Pi1LKerSchreier.y`. -/
theorem y_def : y = PresentedGroup.of 1 := rfl
/-- Definitional unfolding of `Pi1LKerSchreier.t`. -/
theorem t_def : t = PresentedGroup.of 2 := rfl
/-- Definitional unfolding of `Pi1LKerSchreier.yHat`. -/
theorem yHat_def : yHat = PresentedGroup.of 3 := rfl
/-- Definitional unfolding of `Pi1LKerSchreier.tHat`. -/
theorem tHat_def : tHat = PresentedGroup.of 4 := rfl

/-- First defining relation $y^{-1} q y = q$ of `Pi1LKerSchreier`. -/
theorem conj_y_inv_q : y⁻¹ * q * y = q := by
  have hof (i : Fin 5) :
      PresentedGroup.mk pi1LKerSchreierRels (FreeGroup.of i) = PresentedGroup.of i := rfl
  have hone : y⁻¹ * q⁻¹ * y * q = 1 := by
    have h := PresentedGroup.one_of_mem (rels := pi1LKerSchreierRels) (x := pi1LKerRel1)
      (by simp [pi1LKerSchreierRels])
    rw [pi1LKerRel1_def] at h; simpa only [map_mul, map_inv, hof, ← q_def, ← y_def] using h
  calc y⁻¹ * q * y = y⁻¹ * q * y * (y⁻¹ * q⁻¹ * y * q) := by rw [hone, mul_one]
    _ = q := by group

/-- Second defining relation $\hat{y}^{-1} q \hat{y} = q$ of `Pi1LKerSchreier`. -/
theorem conj_yHat_inv_q : yHat⁻¹ * q * yHat = q := by
  have hof (i : Fin 5) :
      PresentedGroup.mk pi1LKerSchreierRels (FreeGroup.of i) = PresentedGroup.of i := rfl
  have hone : yHat⁻¹ * q⁻¹ * yHat * q = 1 := by
    have h := PresentedGroup.one_of_mem (rels := pi1LKerSchreierRels) (x := pi1LKerRel2)
      (by simp [pi1LKerSchreierRels])
    rw [pi1LKerRel2_def] at h; simpa only [map_mul, map_inv, hof, ← q_def, ← yHat_def] using h
  calc yHat⁻¹ * q * yHat = yHat⁻¹ * q * yHat * (yHat⁻¹ * q⁻¹ * yHat * q) := by rw [hone, mul_one]
    _ = q := by group

/-- Third defining relation $t^{-1} q t = q^4$ of `Pi1LKerSchreier`. -/
theorem conj_t_inv_q : t⁻¹ * q * t = q ^ (4 : ℤ) := by
  have hone : PresentedGroup.mk pi1LKerSchreierRels pi1LKerRel3 = 1 :=
    PresentedGroup.one_of_mem (by simp [pi1LKerSchreierRels])
  rw [pi1LKerRel3_def] at hone; simp only [map_mul, map_inv, map_zpow, zpow_neg] at hone
  exact eq_of_mul_inv_eq_one hone

/-- Fourth defining relation $\hat{t}^{-1} q \hat{t} = q^4$ of `Pi1LKerSchreier`. -/
theorem conj_tHat_inv_q : tHat⁻¹ * q * tHat = q ^ (4 : ℤ) := by
  have hone : PresentedGroup.mk pi1LKerSchreierRels pi1LKerRel4 = 1 :=
    PresentedGroup.one_of_mem (by simp [pi1LKerSchreierRels])
  rw [pi1LKerRel4_def] at hone; simp only [map_mul, map_inv, map_zpow, zpow_neg] at hone
  exact eq_of_mul_inv_eq_one hone

/-- Universal homomorphism out of `Pi1LKerSchreier` determined by images
`(gq, gy, gt, gyHat, gtHat)` satisfying the four defining relations. -/
def lift {G : Type*} [Group G] (gq gy gt gyHat gtHat : G)
    (h1 : gy⁻¹ * gq * gy = gq) (h2 : gyHat⁻¹ * gq * gyHat = gq)
    (h3 : gt⁻¹ * gq * gt = gq ^ (4 : ℤ)) (h4 : gtHat⁻¹ * gq * gtHat = gq ^ (4 : ℤ)) :
    Pi1LKerSchreier →* G :=
  PresentedGroup.toGroup (f := ![gq, gy, gt, gyHat, gtHat]) fun r hr ↦ by
    rcases hr with rfl | rfl | rfl | rfl
    · simp only [pi1LKerRel1, map_mul, map_inv, FreeGroup.lift_apply_of,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      calc gy⁻¹ * gq⁻¹ * gy * gq = (gy⁻¹ * gq * gy)⁻¹ * gq := by group
        _ = 1 := by rw [h1, inv_mul_cancel]
    · simp only [pi1LKerRel2, map_mul, map_inv, FreeGroup.lift_apply_of,
        Matrix.cons_val_zero, Matrix.cons_val]
      calc gyHat⁻¹ * gq⁻¹ * gyHat * gq = (gyHat⁻¹ * gq * gyHat)⁻¹ * gq := by group
        _ = 1 := by rw [h2, inv_mul_cancel]
    · simp only [pi1LKerRel3, map_mul, map_inv, map_zpow, FreeGroup.lift_apply_of,
        Matrix.cons_val_zero, Matrix.cons_val, zpow_neg]
      rw [h3, mul_inv_cancel]
    · simp only [pi1LKerRel4, map_mul, map_inv, map_zpow, FreeGroup.lift_apply_of,
        Matrix.cons_val_zero, Matrix.cons_val, zpow_neg]
      rw [h4, mul_inv_cancel]

@[simp] theorem lift_q {G : Type*} [Group G] (gq gy gt gyHat gtHat : G)
    (h1 : gy⁻¹ * gq * gy = gq) (h2 : gyHat⁻¹ * gq * gyHat = gq)
    (h3 : gt⁻¹ * gq * gt = gq ^ (4 : ℤ)) (h4 : gtHat⁻¹ * gq * gtHat = gq ^ (4 : ℤ)) :
    lift gq gy gt gyHat gtHat h1 h2 h3 h4 q = gq :=
  (PresentedGroup.toGroup.of (f := ![gq, gy, gt, gyHat, gtHat]) _ (x := 0)).trans rfl

@[simp] theorem lift_y {G : Type*} [Group G] (gq gy gt gyHat gtHat : G)
    (h1 : gy⁻¹ * gq * gy = gq) (h2 : gyHat⁻¹ * gq * gyHat = gq)
    (h3 : gt⁻¹ * gq * gt = gq ^ (4 : ℤ)) (h4 : gtHat⁻¹ * gq * gtHat = gq ^ (4 : ℤ)) :
    lift gq gy gt gyHat gtHat h1 h2 h3 h4 y = gy :=
  (PresentedGroup.toGroup.of (f := ![gq, gy, gt, gyHat, gtHat]) _ (x := 1)).trans rfl

@[simp] theorem lift_t {G : Type*} [Group G] (gq gy gt gyHat gtHat : G)
    (h1 : gy⁻¹ * gq * gy = gq) (h2 : gyHat⁻¹ * gq * gyHat = gq)
    (h3 : gt⁻¹ * gq * gt = gq ^ (4 : ℤ)) (h4 : gtHat⁻¹ * gq * gtHat = gq ^ (4 : ℤ)) :
    lift gq gy gt gyHat gtHat h1 h2 h3 h4 t = gt :=
  (PresentedGroup.toGroup.of (f := ![gq, gy, gt, gyHat, gtHat]) _ (x := 2)).trans rfl

@[simp] theorem lift_yHat {G : Type*} [Group G] (gq gy gt gyHat gtHat : G)
    (h1 : gy⁻¹ * gq * gy = gq) (h2 : gyHat⁻¹ * gq * gyHat = gq)
    (h3 : gt⁻¹ * gq * gt = gq ^ (4 : ℤ)) (h4 : gtHat⁻¹ * gq * gtHat = gq ^ (4 : ℤ)) :
    lift gq gy gt gyHat gtHat h1 h2 h3 h4 yHat = gyHat :=
  (PresentedGroup.toGroup.of (f := ![gq, gy, gt, gyHat, gtHat]) _ (x := 3)).trans rfl

@[simp] theorem lift_tHat {G : Type*} [Group G] (gq gy gt gyHat gtHat : G)
    (h1 : gy⁻¹ * gq * gy = gq) (h2 : gyHat⁻¹ * gq * gyHat = gq)
    (h3 : gt⁻¹ * gq * gt = gq ^ (4 : ℤ)) (h4 : gtHat⁻¹ * gq * gtHat = gq ^ (4 : ℤ)) :
    lift gq gy gt gyHat gtHat h1 h2 h3 h4 tHat = gtHat :=
  (PresentedGroup.toGroup.of (f := ![gq, gy, gt, gyHat, gtHat]) _ (x := 4)).trans rfl

/-- Two homomorphisms out of `Pi1LKerSchreier` agree if they agree on all five generators. -/
@[ext] theorem hom_ext {G : Type*} [Group G] {φ ψ : Pi1LKerSchreier →* G}
    (hq : φ q = ψ q) (hy : φ y = ψ y) (ht : φ t = ψ t)
    (hyHat : φ yHat = ψ yHat) (htHat : φ tHat = ψ tHat) : φ = ψ :=
  PresentedGroup.ext fun i ↦ by fin_cases i <;> assumption

/-- The five generators generate `Pi1LKerSchreier`. -/
@[simp] theorem closure_gens :
    Subgroup.closure ({q, y, t, yHat, tHat} : Set Pi1LKerSchreier) = ⊤ := by
  set S := Subgroup.closure ({q, y, t, yHat, tHat} : Set Pi1LKerSchreier)
  let φ : Pi1LKerSchreier →* S :=
    lift ⟨q, Subgroup.subset_closure (by simp)⟩ ⟨y, Subgroup.subset_closure (by simp)⟩
      ⟨t, Subgroup.subset_closure (by simp)⟩ ⟨yHat, Subgroup.subset_closure (by simp)⟩
      ⟨tHat, Subgroup.subset_closure (by simp)⟩
      (Subtype.ext conj_y_inv_q) (Subtype.ext conj_yHat_inv_q)
      (Subtype.ext conj_t_inv_q) (Subtype.ext conj_tHat_inv_q)
  have hcomp : S.subtype.comp φ = MonoidHom.id Pi1LKerSchreier :=
    hom_ext (by simp [φ]) (by simp [φ]) (by simp [φ]) (by simp [φ]) (by simp [φ])
  refine eq_top_iff.mpr fun x _ ↦ ?_
  have hx : (φ x : Pi1LKerSchreier) = x := DFunLike.congr_fun hcomp x
  exact hx ▸ (φ x).2

end Pi1LKerSchreier

/-! ### 3. Schreier Isomorphism `pi1LKerTwo ≃* Pi1LKerSchreier` -/

private theorem closure_pi1L_gens :
    Subgroup.closure ({Pi1L.cWhite, Pi1L.y, Pi1L.t} : Set Pi1L) = ⊤ := by
  set S := Subgroup.closure ({Pi1L.cWhite, Pi1L.y, Pi1L.t} : Set Pi1L)
  let φ : Pi1L →* S :=
    Pi1L.lift ⟨Pi1L.cWhite, Subgroup.subset_closure (by simp)⟩
      ⟨Pi1L.y, Subgroup.subset_closure (by simp)⟩ ⟨Pi1L.t, Subgroup.subset_closure (by simp)⟩
      (Subtype.ext Pi1L.conj_y_inv_cWhite_sq) (Subtype.ext Pi1L.conj_t_inv_cWhite_sq)
  have hcomp : S.subtype.comp φ = MonoidHom.id Pi1L :=
    Pi1L.hom_ext (by simp [φ]) (by simp [φ]) (by simp [φ])
  refine eq_top_iff.mpr fun x _ ↦ ?_
  have hx : (φ x : Pi1L) = x := DFunLike.congr_fun hcomp x
  exact hx ▸ (φ x).2

private def schreierPermC : Equiv.Perm (Fin 2 × Pi1LKerSchreier) where
  toFun | (0, g) => (1, g) | (1, g) => (0, Pi1LKerSchreier.q * g)
  invFun | (0, g) => (1, Pi1LKerSchreier.q⁻¹ * g) | (1, g) => (0, g)
  left_inv := fun ⟨i, g⟩ ↦ by fin_cases i <;> simp
  right_inv := fun ⟨i, g⟩ ↦ by fin_cases i <;> simp

private def schreierPermDiag (g₀ g₁ : Pi1LKerSchreier) :
    Equiv.Perm (Fin 2 × Pi1LKerSchreier) where
  toFun | (0, g) => (0, g₀ * g) | (1, g) => (1, g₁ * g)
  invFun | (0, g) => (0, g₀⁻¹ * g) | (1, g) => (1, g₁⁻¹ * g)
  left_inv := fun ⟨i, g⟩ ↦ by fin_cases i <;> simp
  right_inv := fun ⟨i, g⟩ ↦ by fin_cases i <;> simp

private theorem schreierPermC_sq (p : Fin 2 × Pi1LKerSchreier) :
    (schreierPermC ^ (2 : ℤ)) p = (p.1, Pi1LKerSchreier.q * p.2) := by
  rcases p with ⟨i, g⟩
  change (schreierPermC * schreierPermC) (i, g) = _
  rw [Equiv.Perm.mul_apply]; fin_cases i <;> rfl

private theorem schreierPermC_eight (p : Fin 2 × Pi1LKerSchreier) :
    (schreierPermC ^ (8 : ℤ)) p = (p.1, Pi1LKerSchreier.q ^ (4 : ℤ) * p.2) := by
  have h8 : schreierPermC ^ (8 : ℤ) = (schreierPermC ^ (2 : ℤ)) ^ (4 : ℤ) := by
    rw [← zpow_mul]; rfl
  rw [h8]
  change ((schreierPermC ^ (2 : ℤ)) * (schreierPermC ^ (2 : ℤ)) *
    (schreierPermC ^ (2 : ℤ)) * (schreierPermC ^ (2 : ℤ))) p = _
  simp only [Equiv.Perm.mul_apply, schreierPermC_sq]
  refine Prod.ext rfl ?_
  have hq4 : Pi1LKerSchreier.q ^ (4 : ℤ) =
      Pi1LKerSchreier.q * Pi1LKerSchreier.q * Pi1LKerSchreier.q * Pi1LKerSchreier.q := by
    rw [show (4 : ℤ) = (4 : ℕ) from rfl, zpow_natCast]; simp [pow_succ]
  rw [hq4, mul_assoc, mul_assoc, mul_assoc]

private def pi1LKerFromSchreier : Pi1LKerSchreier →* pi1LKerTwo :=
  Pi1LKerSchreier.lift
    ⟨Pi1L.cWhite ^ (2 : ℤ), by
      rw [mem_pi1LKerTwo_iff, map_zpow, pi1LModTwoHom_cWhite]
      exact Multiplicative.toAdd.injective (by decide)⟩
    ⟨Pi1L.y, by rw [mem_pi1LKerTwo_iff, pi1LModTwoHom_y]⟩
    ⟨Pi1L.t, by rw [mem_pi1LKerTwo_iff, pi1LModTwoHom_t]⟩
    ⟨Pi1L.cWhite⁻¹ * Pi1L.y * Pi1L.cWhite, by
      rw [mem_pi1LKerTwo_iff, map_mul, map_mul, map_inv, pi1LModTwoHom_cWhite, pi1LModTwoHom_y,
        mul_one, inv_mul_cancel]⟩
    ⟨Pi1L.cWhite⁻¹ * Pi1L.t * Pi1L.cWhite, by
      rw [mem_pi1LKerTwo_iff, map_mul, map_mul, map_inv, pi1LModTwoHom_cWhite, pi1LModTwoHom_t,
        mul_one, inv_mul_cancel]⟩
    (Subtype.ext Pi1L.conj_y_inv_cWhite_sq)
    (Subtype.ext <| by
      change (Pi1L.cWhite⁻¹ * Pi1L.y * Pi1L.cWhite)⁻¹ * Pi1L.cWhite ^ (2 : ℤ) *
          (Pi1L.cWhite⁻¹ * Pi1L.y * Pi1L.cWhite) = Pi1L.cWhite ^ (2 : ℤ)
      calc (Pi1L.cWhite⁻¹ * Pi1L.y * Pi1L.cWhite)⁻¹ * Pi1L.cWhite ^ (2 : ℤ) *
              (Pi1L.cWhite⁻¹ * Pi1L.y * Pi1L.cWhite)
          = Pi1L.cWhite⁻¹ * (Pi1L.y⁻¹ * Pi1L.cWhite ^ (2 : ℤ) * Pi1L.y) * Pi1L.cWhite := by group
        _ = Pi1L.cWhite ^ (2 : ℤ) := by rw [Pi1L.conj_y_inv_cWhite_sq]; group)
    (Subtype.ext <| by
      change Pi1L.t⁻¹ * Pi1L.cWhite ^ (2 : ℤ) * Pi1L.t = (Pi1L.cWhite ^ (2 : ℤ)) ^ (4 : ℤ)
      rw [← zpow_mul]; exact Pi1L.conj_t_inv_cWhite_sq)
    (Subtype.ext <| by
      change (Pi1L.cWhite⁻¹ * Pi1L.t * Pi1L.cWhite)⁻¹ * Pi1L.cWhite ^ (2 : ℤ) *
          (Pi1L.cWhite⁻¹ * Pi1L.t * Pi1L.cWhite) = (Pi1L.cWhite ^ (2 : ℤ)) ^ (4 : ℤ)
      calc (Pi1L.cWhite⁻¹ * Pi1L.t * Pi1L.cWhite)⁻¹ * Pi1L.cWhite ^ (2 : ℤ) *
              (Pi1L.cWhite⁻¹ * Pi1L.t * Pi1L.cWhite)
          = Pi1L.cWhite⁻¹ * (Pi1L.t⁻¹ * Pi1L.cWhite ^ (2 : ℤ) * Pi1L.t) * Pi1L.cWhite := by group
        _ = Pi1L.cWhite⁻¹ * Pi1L.cWhite ^ (8 : ℤ) * Pi1L.cWhite := by rw [Pi1L.conj_t_inv_cWhite_sq]
        _ = (Pi1L.cWhite ^ (2 : ℤ)) ^ (4 : ℤ) := by group)

private theorem pi1LKerFromSchreier_injective : Function.Injective pi1LKerFromSchreier := by
  let permY := schreierPermDiag Pi1LKerSchreier.y Pi1LKerSchreier.yHat
  let permT := schreierPermDiag Pi1LKerSchreier.t Pi1LKerSchreier.tHat
  let ρ : Pi1L →* Equiv.Perm (Fin 2 × Pi1LKerSchreier) :=
    Pi1L.lift schreierPermC permY permT
      (Equiv.ext fun ⟨i, g⟩ ↦ by
        rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, schreierPermC_sq, schreierPermC_sq]
        fin_cases i
        · change (0, Pi1LKerSchreier.y⁻¹ * (Pi1LKerSchreier.q * (Pi1LKerSchreier.y * g))) = _
          exact Prod.ext rfl (by rw [← mul_assoc, ← mul_assoc, Pi1LKerSchreier.conj_y_inv_q])
        · change (1, Pi1LKerSchreier.yHat⁻¹ *
              (Pi1LKerSchreier.q * (Pi1LKerSchreier.yHat * g))) = _
          exact Prod.ext rfl (by rw [← mul_assoc, ← mul_assoc, Pi1LKerSchreier.conj_yHat_inv_q]))
      (Equiv.ext fun ⟨i, g⟩ ↦ by
        rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, schreierPermC_sq, schreierPermC_eight]
        fin_cases i
        · change (0, Pi1LKerSchreier.t⁻¹ * (Pi1LKerSchreier.q * (Pi1LKerSchreier.t * g))) = _
          exact Prod.ext rfl (by rw [← mul_assoc, ← mul_assoc, Pi1LKerSchreier.conj_t_inv_q])
        · change (1, Pi1LKerSchreier.tHat⁻¹ *
              (Pi1LKerSchreier.q * (Pi1LKerSchreier.tHat * g))) = _
          exact Prod.ext rfl (by rw [← mul_assoc, ← mul_assoc, Pi1LKerSchreier.conj_tHat_inv_q]))
  let S : Subgroup Pi1LKerSchreier :=
    { carrier := {x | ∀ g : Pi1LKerSchreier, ρ (pi1LKerFromSchreier x : Pi1L) (0, g) = (0, x * g)}
      one_mem' := fun g ↦ by simp
      mul_mem' := fun {x y} hx hy g ↦ by
        rw [map_mul, Subgroup.coe_mul, map_mul, Equiv.Perm.mul_apply, hy g, hx (y * g), mul_assoc]
      inv_mem' := fun {x} hx g ↦ by
        have h0 := hx (x⁻¹ * g); rw [mul_inv_cancel_left] at h0
        simpa only [← Equiv.Perm.mul_apply, ← map_mul, ← Subgroup.coe_mul, inv_mul_cancel,
          OneMemClass.coe_one, map_one, Equiv.Perm.one_apply] using
          (congrArg (ρ (pi1LKerFromSchreier x⁻¹ : Pi1L)) h0).symm }
  have hρC : ρ Pi1L.cWhite = schreierPermC := Pi1L.lift_cWhite _ _ _ _ _
  have hρY : ρ Pi1L.y = permY := Pi1L.lift_y _ _ _ _ _
  have hρT : ρ Pi1L.t = permT := Pi1L.lift_t _ _ _ _ _
  have hS_top : S = ⊤ := eq_top_iff.mpr <| by
    rw [← Pi1LKerSchreier.closure_gens, Subgroup.closure_le]
    rintro _ (rfl | rfl | rfl | rfl | rfl) g
    · change ρ (Pi1L.cWhite ^ (2 : ℤ)) (0, g) = (0, Pi1LKerSchreier.q * g)
      rw [map_zpow, hρC, schreierPermC_sq]
    · change ρ Pi1L.y (0, g) = (0, Pi1LKerSchreier.y * g); rw [hρY]; rfl
    · change ρ Pi1L.t (0, g) = (0, Pi1LKerSchreier.t * g); rw [hρT]; rfl
    · change ρ (Pi1L.cWhite⁻¹ * Pi1L.y * Pi1L.cWhite) (0, g) = (0, Pi1LKerSchreier.yHat * g)
      rw [map_mul, map_mul, map_inv, hρC, hρY, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]; rfl
    · change ρ (Pi1L.cWhite⁻¹ * Pi1L.t * Pi1L.cWhite) (0, g) = (0, Pi1LKerSchreier.tHat * g)
      rw [map_mul, map_mul, map_inv, hρC, hρT, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]; rfl
  intro x₁ x₂ h
  have h1 : ρ (pi1LKerFromSchreier x₁ : Pi1L) (0, 1) = (0, x₁) := by
    simpa only [mul_one] using (show x₁ ∈ S from hS_top ▸ Subgroup.mem_top x₁) 1
  have h2 : ρ (pi1LKerFromSchreier x₂ : Pi1L) (0, 1) = (0, x₂) := by
    simpa only [mul_one] using (show x₂ ∈ S from hS_top ▸ Subgroup.mem_top x₂) 1
  exact congrArg Prod.snd (show ((0, x₁) : Fin 2 × Pi1LKerSchreier) = (0, x₂) by rw [← h1, ← h2, h])

private theorem pi1LKerFromSchreier_surjective : Function.Surjective pi1LKerFromSchreier := by
  let R : Subgroup Pi1L := (pi1LKerTwo.subtype.comp pi1LKerFromSchreier).range
  have hqR : Pi1L.cWhite ^ (2 : ℤ) ∈ R := ⟨Pi1LKerSchreier.q, rfl⟩
  let U : Set Pi1L := {x | x ∈ R ∨ Pi1L.cWhite⁻¹ * x ∈ R}
  have hstab_diag {g : Pi1L} (hg : g ∈ R) (hgHat : Pi1L.cWhite⁻¹ * g * Pi1L.cWhite ∈ R)
      {x : Pi1L} (hx : x ∈ U) : g * x ∈ U ∧ g⁻¹ * x ∈ U := by
    constructor
    · rcases hx with hxR | hxR
      · exact Or.inl (R.mul_mem hg hxR)
      · refine Or.inr ?_
        have heq : Pi1L.cWhite⁻¹ * (g * x) =
            (Pi1L.cWhite⁻¹ * g * Pi1L.cWhite) * (Pi1L.cWhite⁻¹ * x) := by group
        rw [heq]; exact R.mul_mem hgHat hxR
    · rcases hx with hxR | hxR
      · exact Or.inl (R.mul_mem (R.inv_mem hg) hxR)
      · refine Or.inr ?_
        have heq : Pi1L.cWhite⁻¹ * (g⁻¹ * x) =
            (Pi1L.cWhite⁻¹ * g * Pi1L.cWhite)⁻¹ * (Pi1L.cWhite⁻¹ * x) := by group
        rw [heq]; exact R.mul_mem (R.inv_mem hgHat) hxR
  let Stab : Subgroup Pi1L :=
    { carrier := {g | ∀ x ∈ U, g * x ∈ U ∧ g⁻¹ * x ∈ U}
      one_mem' := fun x hx ↦ ⟨by simpa using hx, by simpa using hx⟩
      mul_mem' := fun {g₁ g₂} h₁ h₂ x hx ↦
        ⟨by rw [mul_assoc]; exact (h₁ _ (h₂ x hx).1).1,
          by rw [mul_inv_rev, mul_assoc]; exact (h₂ _ (h₁ x hx).2).2⟩
      inv_mem' := fun {g} hg x hx ↦ ⟨(hg x hx).2, by simpa only [inv_inv] using (hg x hx).1⟩ }
  have hStab_top : Stab = ⊤ := eq_top_iff.mpr <| by
    rw [← closure_pi1L_gens, Subgroup.closure_le]
    rintro _ (rfl | rfl | rfl) x hx
    · constructor
      · rcases hx with hxR | hxR
        · exact Or.inr (by simpa only [inv_mul_cancel_left] using hxR)
        · refine Or.inl ?_
          have heq : Pi1L.cWhite * x = Pi1L.cWhite ^ (2 : ℤ) * (Pi1L.cWhite⁻¹ * x) := by group
          rw [heq]; exact R.mul_mem hqR hxR
      · rcases hx with hxR | hxR
        · refine Or.inr ?_
          have heq : Pi1L.cWhite⁻¹ * (Pi1L.cWhite⁻¹ * x) = (Pi1L.cWhite ^ (2 : ℤ))⁻¹ * x := by group
          rw [heq]; exact R.mul_mem (R.inv_mem hqR) hxR
        · exact Or.inl hxR
    · exact hstab_diag ⟨Pi1LKerSchreier.y, rfl⟩ ⟨Pi1LKerSchreier.yHat, rfl⟩ hx
    · exact hstab_diag ⟨Pi1LKerSchreier.t, rfl⟩ ⟨Pi1LKerSchreier.tHat, rfl⟩ hx
  intro ⟨x, hx⟩
  have hxU : x ∈ U := by
    simpa only [mul_one] using
      ((show x ∈ Stab from hStab_top ▸ Subgroup.mem_top x) 1 (Or.inl R.one_mem)).1
  rcases hxU with ⟨g, hg⟩ | ⟨g, hg⟩
  · exact ⟨g, Subtype.ext hg⟩
  · exfalso
    have hmod : pi1LModTwoHom (Pi1L.cWhite⁻¹ * x) = 1 := by
      rw [← hg]; exact (pi1LKerFromSchreier g).2
    rw [map_mul, map_inv, pi1LModTwoHom_cWhite, mem_pi1LKerTwo_iff.mp hx, mul_one] at hmod
    exact (by decide : (-1 : ZMod 2) ≠ 0) (by simpa using congrArg Multiplicative.toAdd hmod)

/-- Explicit Schreier isomorphism `pi1LKerTwo ≃* Pi1LKerSchreier` corresponding to the transversal
$T = \{1, c_\circ^{-1}\}$, sending $q \leftrightarrow c_\circ^2$, $y \leftrightarrow y$,
$t \leftrightarrow t$, $\hat{y} \leftrightarrow c_\circ^{-1} y c_\circ$, and
$\hat{t} \leftrightarrow c_\circ^{-1} t c_\circ$. -/
noncomputable def pi1LKerTwoEquivSchreier : pi1LKerTwo ≃* Pi1LKerSchreier :=
  (MulEquiv.ofBijective pi1LKerFromSchreier
    ⟨pi1LKerFromSchreier_injective, pi1LKerFromSchreier_surjective⟩).symm

@[simp] theorem pi1LKerTwoEquivSchreier_symm_q :
    (pi1LKerTwoEquivSchreier.symm Pi1LKerSchreier.q : Pi1L) = Pi1L.cWhite ^ (2 : ℤ) := by
  change (pi1LKerFromSchreier Pi1LKerSchreier.q : Pi1L) = _; simp [pi1LKerFromSchreier]

@[simp] theorem pi1LKerTwoEquivSchreier_symm_y :
    (pi1LKerTwoEquivSchreier.symm Pi1LKerSchreier.y : Pi1L) = Pi1L.y := by
  change (pi1LKerFromSchreier Pi1LKerSchreier.y : Pi1L) = _; simp [pi1LKerFromSchreier]

@[simp] theorem pi1LKerTwoEquivSchreier_symm_t :
    (pi1LKerTwoEquivSchreier.symm Pi1LKerSchreier.t : Pi1L) = Pi1L.t := by
  change (pi1LKerFromSchreier Pi1LKerSchreier.t : Pi1L) = _; simp [pi1LKerFromSchreier]

@[simp] theorem pi1LKerTwoEquivSchreier_symm_yHat :
    (pi1LKerTwoEquivSchreier.symm Pi1LKerSchreier.yHat : Pi1L) =
      Pi1L.cWhite⁻¹ * Pi1L.y * Pi1L.cWhite := by
  change (pi1LKerFromSchreier Pi1LKerSchreier.yHat : Pi1L) = _; simp [pi1LKerFromSchreier]

@[simp] theorem pi1LKerTwoEquivSchreier_symm_tHat :
    (pi1LKerTwoEquivSchreier.symm Pi1LKerSchreier.tHat : Pi1L) =
      Pi1L.cWhite⁻¹ * Pi1L.t * Pi1L.cWhite := by
  change (pi1LKerFromSchreier Pi1LKerSchreier.tHat : Pi1L) = _; simp [pi1LKerFromSchreier]

/-! ### 4. Tietze Simplification and Identification with `BaumslagSolitar.bs416KerFour` -/

private def tietzeTarget (i : Fin 4) : Pi1LKerSchreier :=
  match i with
  | ⟨0, _⟩ => Pi1LKerSchreier.t⁻¹
  | ⟨1, _⟩ => Pi1LKerSchreier.tHat⁻¹
  | ⟨2, _⟩ => (Pi1LKerSchreier.y * Pi1LKerSchreier.t)⁻¹
  | ⟨3, _⟩ => (Pi1LKerSchreier.yHat * Pi1LKerSchreier.t)⁻¹

/-- Explicit Tietze simplification isomorphism `Pi1LKerSchreier ≃* AscendingGBS 4 4 _` given by
$q \mapsto q$, $t \mapsto t_0^{-1}$, $\hat{t} \mapsto t_1^{-1}$, $y \mapsto t_2^{-1} t_0$, and
$\hat{y} \mapsto t_3^{-1} t_0$ (corresponding to $y' = y t \mapsto t_2^{-1}$ and
$y'' = \hat{y} t \mapsto t_3^{-1}$). -/
def pi1LKerSchreierEquivAscendingGBS : Pi1LKerSchreier ≃* AscendingGBS 4 4 (by decide) := by
  let q0 := AscendingGBS.q 4 4 (by decide)
  let t0 := AscendingGBS.t 4 4 (by decide) 0
  let t1 := AscendingGBS.t 4 4 (by decide) 1
  let t2 := AscendingGBS.t 4 4 (by decide) 2
  let t3 := AscendingGBS.t 4 4 (by decide) 3
  have ht0 : t0 * q0 * t0⁻¹ = q0 ^ (4 : ℤ) := AscendingGBS.conj_t_q 4 4 (by decide) 0
  have ht1 : t1 * q0 * t1⁻¹ = q0 ^ (4 : ℤ) := AscendingGBS.conj_t_q 4 4 (by decide) 1
  have ht2 : t2 * q0 * t2⁻¹ = q0 ^ (4 : ℤ) := AscendingGBS.conj_t_q 4 4 (by decide) 2
  have ht3 : t3 * q0 * t3⁻¹ = q0 ^ (4 : ℤ) := AscendingGBS.conj_t_q 4 4 (by decide) 3
  have ht0_inv : t0⁻¹ * q0 ^ (4 : ℤ) * t0 = q0 := AscendingGBS.conj_t_inv_q 4 4 (by decide) 0
  let fwd : Pi1LKerSchreier →* AscendingGBS 4 4 (by decide) :=
    Pi1LKerSchreier.lift q0 (t2⁻¹ * t0) t0⁻¹ (t3⁻¹ * t0) t1⁻¹
      (by calc (t2⁻¹ * t0)⁻¹ * q0 * (t2⁻¹ * t0) = t0⁻¹ * (t2 * q0 * t2⁻¹) * t0 := by group
            _ = t0⁻¹ * q0 ^ (4 : ℤ) * t0 := by rw [ht2]
            _ = q0 := ht0_inv)
      (by calc (t3⁻¹ * t0)⁻¹ * q0 * (t3⁻¹ * t0) = t0⁻¹ * (t3 * q0 * t3⁻¹) * t0 := by group
            _ = t0⁻¹ * q0 ^ (4 : ℤ) * t0 := by rw [ht3]
            _ = q0 := ht0_inv)
      (by simpa only [inv_inv] using ht0) (by simpa only [inv_inv] using ht1)
  let bwd : AscendingGBS 4 4 (by decide) →* Pi1LKerSchreier :=
    AscendingGBS.lift Pi1LKerSchreier.q tietzeTarget fun i ↦ by
      fin_cases i
      · change Pi1LKerSchreier.t⁻¹ * Pi1LKerSchreier.q * (Pi1LKerSchreier.t⁻¹)⁻¹ = _
        rw [inv_inv]; exact Pi1LKerSchreier.conj_t_inv_q
      · change Pi1LKerSchreier.tHat⁻¹ * Pi1LKerSchreier.q * (Pi1LKerSchreier.tHat⁻¹)⁻¹ = _
        rw [inv_inv]; exact Pi1LKerSchreier.conj_tHat_inv_q
      · change (Pi1LKerSchreier.y * Pi1LKerSchreier.t)⁻¹ * Pi1LKerSchreier.q *
            ((Pi1LKerSchreier.y * Pi1LKerSchreier.t)⁻¹)⁻¹ = _
        calc (Pi1LKerSchreier.y * Pi1LKerSchreier.t)⁻¹ * Pi1LKerSchreier.q *
                ((Pi1LKerSchreier.y * Pi1LKerSchreier.t)⁻¹)⁻¹
            = Pi1LKerSchreier.t⁻¹ * (Pi1LKerSchreier.y⁻¹ * Pi1LKerSchreier.q * Pi1LKerSchreier.y) *
                Pi1LKerSchreier.t := by group
          _ = Pi1LKerSchreier.t⁻¹ * Pi1LKerSchreier.q * Pi1LKerSchreier.t := by
              rw [Pi1LKerSchreier.conj_y_inv_q]
          _ = Pi1LKerSchreier.q ^ (4 : ℤ) := Pi1LKerSchreier.conj_t_inv_q
      · change (Pi1LKerSchreier.yHat * Pi1LKerSchreier.t)⁻¹ * Pi1LKerSchreier.q *
            ((Pi1LKerSchreier.yHat * Pi1LKerSchreier.t)⁻¹)⁻¹ = _
        calc (Pi1LKerSchreier.yHat * Pi1LKerSchreier.t)⁻¹ * Pi1LKerSchreier.q *
                ((Pi1LKerSchreier.yHat * Pi1LKerSchreier.t)⁻¹)⁻¹
            = Pi1LKerSchreier.t⁻¹ *
                (Pi1LKerSchreier.yHat⁻¹ * Pi1LKerSchreier.q * Pi1LKerSchreier.yHat) *
                Pi1LKerSchreier.t := by group
          _ = Pi1LKerSchreier.t⁻¹ * Pi1LKerSchreier.q * Pi1LKerSchreier.t := by
              rw [Pi1LKerSchreier.conj_yHat_inv_q]
          _ = Pi1LKerSchreier.q ^ (4 : ℤ) := Pi1LKerSchreier.conj_t_inv_q
  refine MonoidHom.toMulEquiv fwd bwd ?_ ?_
  · refine Pi1LKerSchreier.hom_ext (by simp [fwd, bwd, q0]) ?_ ?_ ?_ ?_
    · simp only [MonoidHom.comp_apply, MonoidHom.id_apply, fwd, Pi1LKerSchreier.lift_y, map_mul,
        map_inv, bwd, t2, t0, AscendingGBS.lift_t]
      change ((Pi1LKerSchreier.y * Pi1LKerSchreier.t)⁻¹)⁻¹ * Pi1LKerSchreier.t⁻¹ =
        Pi1LKerSchreier.y; group
    · simp only [MonoidHom.comp_apply, MonoidHom.id_apply, fwd, Pi1LKerSchreier.lift_t, map_inv,
        bwd, t0, AscendingGBS.lift_t]
      change (Pi1LKerSchreier.t⁻¹)⁻¹ = Pi1LKerSchreier.t; exact inv_inv _
    · simp only [MonoidHom.comp_apply, MonoidHom.id_apply, fwd, Pi1LKerSchreier.lift_yHat, map_mul,
        map_inv, bwd, t3, t0, AscendingGBS.lift_t]
      change ((Pi1LKerSchreier.yHat * Pi1LKerSchreier.t)⁻¹)⁻¹ * Pi1LKerSchreier.t⁻¹ =
        Pi1LKerSchreier.yHat; group
    · simp only [MonoidHom.comp_apply, MonoidHom.id_apply, fwd, Pi1LKerSchreier.lift_tHat, map_inv,
        bwd, t1, AscendingGBS.lift_t]
      change (Pi1LKerSchreier.tHat⁻¹)⁻¹ = Pi1LKerSchreier.tHat; exact inv_inv _
  · refine AscendingGBS.hom_ext (by simp [fwd, bwd, q0]) fun i ↦ ?_
    fin_cases i
    · simp only [MonoidHom.comp_apply, MonoidHom.id_apply, bwd, AscendingGBS.lift_t]
      change fwd Pi1LKerSchreier.t⁻¹ = t0; rw [map_inv, Pi1LKerSchreier.lift_t, inv_inv]
    · simp only [MonoidHom.comp_apply, MonoidHom.id_apply, bwd, AscendingGBS.lift_t]
      change fwd Pi1LKerSchreier.tHat⁻¹ = t1; rw [map_inv, Pi1LKerSchreier.lift_tHat, inv_inv]
    · simp only [MonoidHom.comp_apply, MonoidHom.id_apply, bwd, AscendingGBS.lift_t]
      change fwd (Pi1LKerSchreier.y * Pi1LKerSchreier.t)⁻¹ = t2
      rw [map_inv, map_mul, Pi1LKerSchreier.lift_y, Pi1LKerSchreier.lift_t]; group
    · simp only [MonoidHom.comp_apply, MonoidHom.id_apply, bwd, AscendingGBS.lift_t]
      change fwd (Pi1LKerSchreier.yHat * Pi1LKerSchreier.t)⁻¹ = t3
      rw [map_inv, map_mul, Pi1LKerSchreier.lift_yHat, Pi1LKerSchreier.lift_t]; group

/-- Explicit isomorphism identifying the index-$2$ kernel `pi1LKerTwo ≤ Pi1L` with the index-$4$
kernel `BaumslagSolitar.bs416KerFour ≤ BaumslagSolitar 4 16`. -/
noncomputable def pi1LKerTwoEquivBS416KerFour : pi1LKerTwo ≃* BaumslagSolitar.bs416KerFour :=
  (pi1LKerTwoEquivSchreier.trans pi1LKerSchreierEquivAscendingGBS).trans
    BaumslagSolitar.bs416KerFourMulEquiv.symm

/-! ### 5. Commensurability and Incommensurability Results -/

/-- `Pi1L` is abstractly commensurable with `BaumslagSolitar 4 16`. -/
theorem isAbstractlyCommensurable_pi1L_bs416 :
    Group.IsAbstractlyCommensurable Pi1L (BaumslagSolitar 4 16) :=
  ((Group.IsAbstractlyCommensurable.of_finiteIndex pi1LKerTwo).trans
    (Group.IsAbstractlyCommensurable.of_mulEquiv pi1LKerTwoEquivBS416KerFour)).trans
    (Group.IsAbstractlyCommensurable.of_finiteIndex_left BaumslagSolitar.bs416KerFour)

/-- $\pi_1(L, \circ)$ is abstractly commensurable with `BaumslagSolitar 4 16`. -/
theorem isAbstractlyCommensurable_complexL_bs416 :
    Group.IsAbstractlyCommensurable
      (complexL.FundamentalGroup LVertex.white) (BaumslagSolitar 4 16) :=
  (Group.IsAbstractlyCommensurable.of_mulEquiv complexLFundamentalGroupEquiv).trans
    isAbstractlyCommensurable_pi1L_bs416

/-- The fundamental groups $\pi_1(K, ()) \cong \mathrm{BS}(2, 4)$ and $\pi_1(L, \circ)$ are not
abstractly commensurable. -/
theorem not_isAbstractlyCommensurable_pi1K_pi1L :
    ¬ Group.IsAbstractlyCommensurable
        (complexK.FundamentalGroup ()) (complexL.FundamentalGroup LVertex.white) := by
  intro h
  have hbs : Group.IsAbstractlyCommensurable (BaumslagSolitar 2 4) (BaumslagSolitar 4 16) :=
    ((Group.IsAbstractlyCommensurable.of_mulEquiv complexKFundamentalGroupEquiv.symm).trans h).trans
      isAbstractlyCommensurable_complexL_bs416
  exact BaumslagSolitar.not_isAbstractlyCommensurable_two_four_four_sixteen hbs

/-! ### 6. The 2-Sheeted Cover `complexLTilde` of `complexL` (Fact (1)) -/

/-- Permutation $1$-cochain on `complexL` with coefficients in `Equiv.Perm (Fin 2)` assigning the
transposition `Equiv.swap 0 1` to the edges `cWhite` and `t1`, and `1` to `cBlack`, `y`, `z`,
and `t`. -/
@[expose] def lDoubleCoverCocycle : Cochain1 complexL (Equiv.Perm (Fin 2)) where
  toFun d := match d.1 with
    | .cWhite | .t1 => Equiv.swap 0 1
    | .cBlack | .y | .z | .t => 1
  map_rev' d := by rcases d with ⟨e, b⟩; cases e <;> simp

@[simp] theorem lDoubleCoverCocycle_cBlack (b : Bool) : lDoubleCoverCocycle (.cBlack, b) = 1 := rfl
@[simp] theorem lDoubleCoverCocycle_cWhite (b : Bool) :
    lDoubleCoverCocycle (.cWhite, b) = Equiv.swap 0 1 := rfl
@[simp] theorem lDoubleCoverCocycle_y (b : Bool) : lDoubleCoverCocycle (.y, b) = 1 := rfl
@[simp] theorem lDoubleCoverCocycle_z (b : Bool) : lDoubleCoverCocycle (.z, b) = 1 := rfl
@[simp] theorem lDoubleCoverCocycle_t (b : Bool) : lDoubleCoverCocycle (.t, b) = 1 := rfl
@[simp] theorem lDoubleCoverCocycle_t1 (b : Bool) :
    lDoubleCoverCocycle (.t1, b) = Equiv.swap 0 1 := rfl

/-- `lDoubleCoverCocycle` is a $1$-cocycle on `complexL`: all four face boundaries evaluate to
`1` in `Equiv.Perm (Fin 2)`. -/
theorem isCocycle1_lDoubleCoverCocycle : IsCocycle1 lDoubleCoverCocycle := by
  intro f; rw [coboundary1_def, evalPath_eq_prod_darts, complexL.darts_faceBoundary]
  cases f <;> decide

/-- The $2$-sheeted permutation covering complex $\tilde{L}$ of `complexL` associated to
`lDoubleCoverCocycle`. -/
@[expose] def complexLTilde : PolygonalComplex.{0, 0, 0} :=
  complexL.permCover lDoubleCoverCocycle isCocycle1_lDoubleCoverCocycle

/-- Definitional unfolding of `complexLTilde`. -/
theorem complexLTilde_def :
    complexLTilde = complexL.permCover lDoubleCoverCocycle isCocycle1_lDoubleCoverCocycle := rfl

/-- Canonical upstairs basepoint `(LVertex.white, 0)` of `complexLTilde`. -/
@[expose] def complexLTildeBase : complexLTilde.graph.V :=
  complexL.coverVert lDoubleCoverCocycle isCocycle1_lDoubleCoverCocycle LVertex.white 0

/-- Group instance on `complexLTilde.FundamentalGroup v`. -/
instance instGroupComplexLTildeFundamentalGroup (v : complexLTilde.graph.V) :
    Group (complexLTilde.FundamentalGroup v) := instGroupFundamentalGroup complexLTilde v

/-- `complexLTilde` has finitely many vertices. -/
instance instFiniteComplexLTildeVertices : Finite complexLTilde.graph.V :=
  Finite.of_equiv (Fin 2 × Fin 2)
    ((complexL.permCoverVertEquiv lDoubleCoverCocycle isCocycle1_lDoubleCoverCocycle).trans
      (Equiv.prodCongr lVertexEquivFin2 (Equiv.refl (Fin 2)))).symm

/-- `complexLTilde` has finitely many darts. -/
instance instFiniteComplexLTildeDarts : Finite complexLTilde.graph.E :=
  Finite.of_equiv ((Fin 6 × Bool) × Fin 2)
    ((complexL.permCoverDartEquiv lDoubleCoverCocycle isCocycle1_lDoubleCoverCocycle).trans
      (Equiv.prodCongr (Equiv.prodCongr lEdgeEquivFin6 (Equiv.refl Bool))
        (Equiv.refl (Fin 2)))).symm

/-- `complexLTilde` has finitely many faces. -/
instance instFiniteComplexLTildeFaces : Finite complexLTilde.Face :=
  Finite.of_equiv (Fin 4 × Fin 2)
    ((complexL.permCoverFaceEquiv lDoubleCoverCocycle isCocycle1_lDoubleCoverCocycle).trans
      (Equiv.prodCongr lFaceEquivFin4 (Equiv.refl (Fin 2)))).symm

/-- `complexLTilde` has `4` vertices. -/
theorem card_complexLTilde_vertices : Nat.card complexLTilde.graph.V = 4 := by
  have e : complexLTilde.graph.V ≃ Fin 2 × Fin 2 :=
    (complexL.permCoverVertEquiv lDoubleCoverCocycle isCocycle1_lDoubleCoverCocycle).trans
      (Equiv.prodCongr lVertexEquivFin2 (Equiv.refl (Fin 2)))
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_fin]

private def lVert' (v : LVertex) : complexL.graph.V := v
private def lDart' (e : LEdge) (b : Bool) : complexL.graph.E := (e, b)
private def lFace' (f : LFace) : complexL.Face := f

private def lTildeDartToPair (d : (complexL.permCover lDoubleCoverCocycle
    isCocycle1_lDoubleCoverCocycle).graph.E) : LEdge × Fin 2 :=
  let p := complexL.permCoverDartEquiv lDoubleCoverCocycle isCocycle1_lDoubleCoverCocycle d
  (p.1.1, if p.1.2 then (lDoubleCoverCocycle p.1)⁻¹ p.2 else p.2)

private def lTildeGeomEdgeEquiv :
    (complexL.permCover lDoubleCoverCocycle isCocycle1_lDoubleCoverCocycle).graph.GeomEdge ≃
      LEdge × Fin 2 where
  toFun := SerreGraph.GeomEdge.lift
    (complexL.permCover lDoubleCoverCocycle isCocycle1_lDoubleCoverCocycle).graph
    lTildeDartToPair fun d ↦ by
      rcases d with ⟨⟨ed, b⟩, i⟩
      cases b with
      | false =>
          change (ed, (lDoubleCoverCocycle (lDart' ed true))⁻¹
            ((lDoubleCoverCocycle (lDart' ed false))⁻¹ i)) = (ed, i)
          have hinv : lDoubleCoverCocycle (lDart' ed true) =
              (lDoubleCoverCocycle (lDart' ed false))⁻¹ :=
            lDoubleCoverCocycle.map_rev (lDart' ed false)
          rw [hinv, inv_inv, Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
      | true => rfl
  invFun p :=
    (complexL.permCover lDoubleCoverCocycle isCocycle1_lDoubleCoverCocycle).graph.toGeomEdge
      (complexL.coverDart lDoubleCoverCocycle isCocycle1_lDoubleCoverCocycle
        (lDart' p.1 false) p.2)
  left_inv x := by
    let G := (complexL.permCover lDoubleCoverCocycle isCocycle1_lDoubleCoverCocycle).graph
    obtain ⟨d, rfl⟩ := G.toGeomEdge_surjective x
    rw [SerreGraph.GeomEdge.lift_toGeomEdge]
    refine (G.toGeomEdge_eq_toGeomEdge_iff).2 ?_
    rcases d with ⟨⟨ed, b⟩, i⟩
    cases b with
    | false => exact Or.inl rfl
    | true =>
        refine Or.inr ?_
        change complexL.coverDart lDoubleCoverCocycle isCocycle1_lDoubleCoverCocycle
            (lDart' ed true) i =
          (complexL.permCover lDoubleCoverCocycle isCocycle1_lDoubleCoverCocycle).graph.rev
            (complexL.coverDart lDoubleCoverCocycle isCocycle1_lDoubleCoverCocycle
              (lDart' ed false) ((lDoubleCoverCocycle (lDart' ed true))⁻¹ i))
        rw [complexL.permCover_rev]
        have hinv : (lDoubleCoverCocycle (lDart' ed false))⁻¹
            ((lDoubleCoverCocycle (lDart' ed true))⁻¹ i) = i := by
          have h := lDoubleCoverCocycle.map_rev (lDart' ed false)
          change lDoubleCoverCocycle (lDart' ed true) =
            (lDoubleCoverCocycle (lDart' ed false))⁻¹ at h
          rw [h, inv_inv, Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
        exact complexL.coverDart_ext lDoubleCoverCocycle isCocycle1_lDoubleCoverCocycle
          rfl hinv.symm
  right_inv := fun ⟨ed, i⟩ ↦
    SerreGraph.GeomEdge.lift_toGeomEdge
      (complexL.permCover lDoubleCoverCocycle isCocycle1_lDoubleCoverCocycle).graph
      lTildeDartToPair _
      (complexL.coverDart lDoubleCoverCocycle isCocycle1_lDoubleCoverCocycle
        (lDart' ed false) i)

/-- `complexLTilde` has `12` geometric edges. -/
theorem card_complexLTilde_geomEdges : Nat.card complexLTilde.graph.GeomEdge = 12 := by
  have e' : complexLTilde.graph.GeomEdge ≃ Fin 6 × Fin 2 :=
    lTildeGeomEdgeEquiv.trans (Equiv.prodCongr lEdgeEquivFin6 (Equiv.refl (Fin 2)))
  rw [Nat.card_congr e', Nat.card_prod, Nat.card_fin, Nat.card_fin]

/-- `complexLTilde` has `8` faces. -/
theorem card_complexLTilde_faces : Nat.card complexLTilde.Face = 8 := by
  have e : complexLTilde.Face ≃ Fin 4 × Fin 2 :=
    (complexL.permCoverFaceEquiv lDoubleCoverCocycle isCocycle1_lDoubleCoverCocycle).trans
      (Equiv.prodCongr lFaceEquivFin4 (Equiv.refl (Fin 2)))
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_fin, Nat.card_fin]

/-- The $2$-sheeted cover `complexLTilde` is path-connected. -/
theorem isPathConnected_complexLTilde : complexLTilde.IsPathConnected := by
  rw [complexLTilde_def,
    complexL.permCover_isPathConnected_iff isPathConnected_complexL lDoubleCoverCocycle
      isCocycle1_lDoubleCoverCocycle (lVert' .white)]
  let cLoop : complexL.FundamentalGroup (lVert' .white) :=
    PathClass.mk (C := complexL) (complexL.dartPath (lDart' .cWhite false) rfl rfl)
  have hcLoop : isCocycle1_lDoubleCoverCocycle.fundamentalGroupHom (lVert' .white) cLoop =
      Equiv.swap 0 1 := by
    change evalPath lDoubleCoverCocycle (complexL.dartPath (lDart' .cWhite false) rfl rfl) = _
    rw [evalPath_dartPath]; rfl
  intro i j
  by_cases hij : i = j
  · subst hij; exact ⟨1, by simp⟩
  · refine ⟨cLoop, ?_⟩; rw [hcLoop]
    fin_cases i <;> fin_cases j <;> first | contradiction | decide

private def lTreePath' : (v : complexL.graph.V) → complexL.graph.Path (lVert' .white) v
  | .white => .nil
  | .black => complexL.dartPath (lDart' .z true) rfl rfl

private def lDartLoop' (d : complexL.graph.E) : complexL.FundamentalGroup (lVert' .white) :=
  PathClass.mk (C := complexL)
    (((lTreePath' (complexL.graph.src d)).comp (complexL.dartPath d rfl rfl)).comp
      (lTreePath' (complexL.graph.tgt d)).reverse)

private theorem lDartLoop'_rev (d : complexL.graph.E) :
    lDartLoop' (complexL.graph.rev d) = (lDartLoop' d)⁻¹ := by
  change PathClass.mk (C := complexL) _ = PathClass.inv (PathClass.mk (C := complexL) _)
  rw [PathClass.inv_mk]
  refine congrArg (PathClass.mk (C := complexL)) (serrePath_eq_of_darts_eq ?_)
  have hrev_rev (l : List complexL.graph.E) :
      (l.reverse.map complexL.graph.rev).reverse.map complexL.graph.rev = l := by
    rw [← List.map_reverse, List.reverse_reverse, List.map_map]
    exact List.map_id'' (fun e ↦ complexL.graph.rev_rev e) l
  rw [SerreGraph.Path.darts_comp, SerreGraph.Path.darts_comp, SerreGraph.Path.darts_reverse,
    SerreGraph.Path.darts_reverse, SerreGraph.Path.darts_comp, SerreGraph.Path.darts_comp,
    SerreGraph.Path.darts_reverse, darts_dartPath, darts_dartPath,
    List.reverse_append, List.reverse_append, List.reverse_singleton, List.map_append,
    List.map_append, List.map_singleton, hrev_rev, List.append_assoc,
    complexL.graph.src_rev, complexL.graph.tgt_rev]

private theorem lDartLoop'_prod_path {u v : complexL.graph.V} (p : complexL.graph.Path u v) :
    ((SerreGraph.Path.darts complexL.graph p).map lDartLoop').prod =
      PathClass.mk (C := complexL) (((lTreePath' u).comp p).comp (lTreePath' v).reverse) := by
  induction p with
  | nil =>
      simp only [SerreGraph.Path.darts_nil, List.map_nil, List.prod_nil]
      exact ((PathClass.mk_eq_mk_iff (C := complexL)).mpr
        (PathHomotopic.comp_reverse_self (C := complexL) (lTreePath' u))).symm
  | @cons b c p e ih =>
      rcases e with ⟨d, rfl, rfl⟩
      rw [SerreGraph.Path.darts_cons, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton, ih, lDartLoop']
      refine (PathClass.mk_eq_mk_iff (C := complexL)).mpr ?_
      change complexL.PathHomotopic
        ((((lTreePath' u).comp p).comp (lTreePath' (complexL.graph.src d)).reverse).comp
          (((lTreePath' (complexL.graph.src d)).comp (complexL.dartPath d rfl rfl)).comp
            (lTreePath' (complexL.graph.tgt d)).reverse))
        (((lTreePath' u).comp (p.cons ⟨d, rfl, rfl⟩)).comp
          (lTreePath' (complexL.graph.tgt d)).reverse)
      have hmid : complexL.PathHomotopic
          ((lTreePath' (complexL.graph.src d)).reverse.comp
            (lTreePath' (complexL.graph.src d))) .nil :=
        PathHomotopic.reverse_comp_self (C := complexL) _
      have h1 := ((hmid.comp_left ((lTreePath' u).comp p)).comp_right
        ((complexL.dartPath d rfl rfl).comp (lTreePath' (complexL.graph.tgt d)).reverse))
      simp only [Quiver.Path.comp_assoc, Quiver.Path.comp_nil] at h1 ⊢
      let arr : @Quiver.Hom complexL.graph.V complexL.graph.toQuiver
          (complexL.graph.src d) (complexL.graph.tgt d) := ⟨d, rfl, rfl⟩
      have hcons : (complexL.dartPath d rfl rfl : complexL.graph.Path _ _) = arr.toPath := rfl
      rw [← Quiver.Path.comp_toPath_eq_cons p arr, ← hcons]
      simpa only [Quiver.Path.comp_assoc] using h1

private theorem darts_faceBoundary_complexL' (f : LFace) :
    SerreGraph.Path.darts complexL.graph (complexL.faceBoundary (lFace' f)) =
      (lFaceDarts f).map (fun p ↦ lDart' p.1 p.2) := by
  rw [complexL.darts_faceBoundary]; cases f <;> rfl

private def lPi1LDirectCocycle : Cochain1 complexL Pi1L where
  toFun d :=
    let g : Pi1L := match d.1 with
      | .cBlack => Pi1L.cWhite ^ (2 : ℤ)
      | .cWhite => Pi1L.cWhite
      | .y => Pi1L.y
      | .z => 1
      | .t => Pi1L.t
      | .t1 => Pi1L.cWhite⁻¹ * Pi1L.t * Pi1L.cWhite ^ (4 : ℤ)
    if d.2 then g⁻¹ else g
  map_rev' d := by rcases d with ⟨e, b⟩; cases b <;> simp

private theorem isCocycle1_lPi1LDirectCocycle : IsCocycle1 lPi1LDirectCocycle := by
  intro f
  rw [coboundary1_def, evalPath_eq_prod_darts, complexL.darts_faceBoundary]
  have hsq : Pi1L.cWhite ^ (2 : ℤ) = Pi1L.cWhite * Pi1L.cWhite := by
    rw [show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, sq]
  cases f with
  | A =>
      change Pi1L.y⁻¹ * (Pi1L.cWhite ^ (2 : ℤ) * (Pi1L.y * (Pi1L.cWhite⁻¹ * (Pi1L.cWhite⁻¹ * 1)))) =
        1
      calc Pi1L.y⁻¹ * (Pi1L.cWhite ^ (2 : ℤ) * (Pi1L.y * (Pi1L.cWhite⁻¹ * (Pi1L.cWhite⁻¹ * 1))))
          = (Pi1L.y⁻¹ * Pi1L.cWhite ^ (2 : ℤ) * Pi1L.y) * Pi1L.cWhite ^ (-2 : ℤ) := by group
        _ = 1 := by rw [Pi1L.conj_y_inv_cWhite_sq]; group
  | B =>
      change 1⁻¹ * (Pi1L.cWhite ^ (2 : ℤ) * (1 * (Pi1L.cWhite⁻¹ * (Pi1L.cWhite⁻¹ * 1)))) = 1; group
  | C =>
      change (Pi1L.cWhite⁻¹ * Pi1L.t * Pi1L.cWhite ^ (4 : ℤ))⁻¹ *
          (Pi1L.cWhite * (Pi1L.t * ((Pi1L.cWhite ^ (2 : ℤ))⁻¹ *
            ((Pi1L.cWhite ^ (2 : ℤ))⁻¹ * 1)))) = 1
      calc (Pi1L.cWhite⁻¹ * Pi1L.t * Pi1L.cWhite ^ (4 : ℤ))⁻¹ *
              (Pi1L.cWhite * (Pi1L.t * ((Pi1L.cWhite ^ (2 : ℤ))⁻¹ *
                ((Pi1L.cWhite ^ (2 : ℤ))⁻¹ * 1))))
          = Pi1L.cWhite ^ (-4 : ℤ) * (Pi1L.t⁻¹ * Pi1L.cWhite ^ (2 : ℤ) * Pi1L.t) *
              Pi1L.cWhite ^ (-4 : ℤ) := by rw [hsq]; group
        _ = 1 := by rw [Pi1L.conj_t_inv_cWhite_sq]; group
  | D =>
      change Pi1L.t⁻¹ * (Pi1L.cWhite * ((Pi1L.cWhite⁻¹ * Pi1L.t * Pi1L.cWhite ^ (4 : ℤ)) *
          ((Pi1L.cWhite ^ (2 : ℤ))⁻¹ * ((Pi1L.cWhite ^ (2 : ℤ))⁻¹ * 1)))) = 1; group

private theorem lDoubleCover_eq_map_direct :
    lDoubleCoverCocycle =
      lPi1LDirectCocycle.map (zmod2ToPerm2MulEquiv.toMonoidHom.comp pi1LModTwoHom) := by
  refine Cochain1.ext fun d ↦ ?_
  rcases d with ⟨e, b⟩
  change lDoubleCoverCocycle (lDart' e b) =
    zmod2ToPerm2MulEquiv (pi1LModTwoHom (lPi1LDirectCocycle (lDart' e b)))
  have hswap : zmod2ToPerm2MulEquiv (Multiplicative.ofAdd (1 : ZMod 2)) = Equiv.swap 0 1 := by
    decide
  have hsq2 : (Equiv.swap (0 : Fin 2) 1) ^ (2 : ℕ) = 1 := by decide
  have hsq4 : (Equiv.swap (0 : Fin 2) 1) ^ (4 : ℕ) = 1 := by decide
  cases e <;> cases b <;>
    simp [lDoubleCoverCocycle, lPi1LDirectCocycle, lDart', hswap, hsq2, hsq4]

private noncomputable def complexLFundamentalGroupDirectEquiv :
    complexL.FundamentalGroup (lVert' .white) ≃* Pi1L := by
  let fwd : complexL.FundamentalGroup (lVert' .white) →* Pi1L :=
    isCocycle1_lPi1LDirectCocycle.fundamentalGroupHom (lVert' .white)
  have hfaceRel : ∀ f : LFace,
      (((lFaceDarts f).map (fun p ↦ lDart' p.1 p.2)).map lDartLoop').prod = 1 := fun f ↦ by
    rw [← darts_faceBoundary_complexL' f, lDartLoop'_prod_path]
    refine (PathClass.mk_eq_mk_iff (C := complexL)).mpr ?_
    exact (PathHomotopic.cancel_face (C := complexL) (lFace' f)
      (lTreePath' _) (lTreePath' _).reverse).trans
      (PathHomotopic.comp_reverse_self (C := complexL) _)
  let gc := lDartLoop' (lDart' .cWhite false); let gb := lDartLoop' (lDart' .cBlack false)
  let gy := lDartLoop' (lDart' .y false); let gz := lDartLoop' (lDart' .z false)
  let gt := lDartLoop' (lDart' .t false); let gt1 := lDartLoop' (lDart' .t1 false)
  have hrev (e : LEdge) : lDartLoop' (lDart' e true) = (lDartLoop' (lDart' e false))⁻¹ :=
    lDartLoop'_rev (lDart' e false)
  have hZ : gz = 1 := by
    refine (PathClass.mk_eq_mk_iff (C := complexL)).mpr ?_
    let hsrcF : complexL.graph.src (lDart' .z false) = lVert' .black := rfl
    let htgtF : complexL.graph.tgt (lDart' .z false) = lVert' .white := rfl
    let hsrcT : complexL.graph.src (lDart' .z true) = lVert' .white := rfl
    let htgtT : complexL.graph.tgt (lDart' .z true) = lVert' .black := rfl
    let pz : complexL.graph.Path (lVert' .white) (lVert' .black) :=
      complexL.dartPath (lDart' .z true) hsrcT htgtT
    have hpath : ((lTreePath' (lVert' .black)).comp
        (complexL.dartPath (lDart' .z false) hsrcF htgtF) :
        complexL.graph.Path (lVert' .white) (lVert' .white)) = pz.comp pz.reverse :=
      serrePath_eq_of_darts_eq <| by
        have hpz : SerreGraph.Path.darts complexL.graph pz = [lDart' .z true] :=
          darts_dartPath complexL (lDart' .z true) hsrcT htgtT
        have htree : SerreGraph.Path.darts complexL.graph (lTreePath' (lVert' .black)) =
            [lDart' .z true] := hpz
        rw [SerreGraph.Path.darts_comp, SerreGraph.Path.darts_comp,
          SerreGraph.Path.darts_reverse, darts_dartPath complexL (lDart' .z false) hsrcF htgtF,
          hpz, htree]; rfl
    change complexL.PathHomotopic
      (((lTreePath' (lVert' .black)).comp
        (complexL.dartPath (lDart' .z false) hsrcF htgtF)).comp Quiver.Path.nil) .nil
    rw [Quiver.Path.comp_nil, hpath]
    exact PathHomotopic.comp_reverse_self (C := complexL) pz
  have hA : gy⁻¹ * gb * gy * gc⁻¹ * gc⁻¹ = 1 := by
    have h := hfaceRel .A
    simp only [lFaceDarts_A, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, hrev] at h; simpa only [mul_assoc] using h
  have hB : gz⁻¹ * gb * gz * gc⁻¹ * gc⁻¹ = 1 := by
    have h := hfaceRel .B
    simp only [lFaceDarts_B, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, hrev] at h; simpa only [mul_assoc] using h
  have hC : gt1⁻¹ * gc * gt * gb⁻¹ * gb⁻¹ = 1 := by
    have h := hfaceRel .C
    simp only [lFaceDarts_C, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, hrev] at h; simpa only [mul_assoc] using h
  have hD : gt⁻¹ * gc * gt1 * gb⁻¹ * gb⁻¹ = 1 := by
    have h := hfaceRel .D
    simp only [lFaceDarts_D, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, hrev] at h; simpa only [mul_assoc] using h
  have hgb : gb = gc ^ (2 : ℤ) := by
    rw [hZ] at hB; apply eq_of_mul_inv_eq_one
    calc gb * (gc ^ (2 : ℤ))⁻¹ = 1⁻¹ * gb * 1 * gc⁻¹ * gc⁻¹ := by group
      _ = 1 := hB
  have hgt1 : gt1 = gc⁻¹ * gt * gc ^ (4 : ℤ) := by
    rw [hgb] at hD; apply eq_of_mul_inv_eq_one
    calc gt1 * (gc⁻¹ * gt * gc ^ (4 : ℤ))⁻¹
        = gc⁻¹ * gt * (gt⁻¹ * gc * gt1 * (gc ^ (2 : ℤ))⁻¹ * (gc ^ (2 : ℤ))⁻¹) * gt⁻¹ * gc := by
            group
      _ = 1 := by rw [hD]; group
  have hrel1 : gy⁻¹ * gc ^ (2 : ℤ) * gy = gc ^ (2 : ℤ) := by
    rw [hgb] at hA; apply eq_of_mul_inv_eq_one
    calc gy⁻¹ * gc ^ (2 : ℤ) * gy * (gc ^ (2 : ℤ))⁻¹ =
          gy⁻¹ * gc ^ (2 : ℤ) * gy * gc⁻¹ * gc⁻¹ := by group
      _ = 1 := hA
  have hrel2 : gt⁻¹ * gc ^ (2 : ℤ) * gt = gc ^ (8 : ℤ) := by
    rw [hgb, hgt1] at hC
    have hsq : gc ^ (2 : ℤ) = gc * gc := by rw [show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, sq]
    apply eq_of_mul_inv_eq_one
    calc gt⁻¹ * gc ^ (2 : ℤ) * gt * (gc ^ (8 : ℤ))⁻¹
        = gc ^ (4 : ℤ) *
            ((gc⁻¹ * gt * gc ^ (4 : ℤ))⁻¹ * gc * gt * (gc ^ (2 : ℤ))⁻¹ * (gc ^ (2 : ℤ))⁻¹) *
            gc ^ (-4 : ℤ) := by rw [hsq]; group
      _ = 1 := by rw [hC]; group
  let bwd : Pi1L →* complexL.FundamentalGroup (lVert' .white) := Pi1L.lift gc gy gt hrel1 hrel2
  have hbwd_false : ∀ e : LEdge, bwd (lPi1LDirectCocycle (lDart' e false)) =
      lDartLoop' (lDart' e false) := fun e ↦ by
    cases e with
    | cBlack => change bwd (Pi1L.cWhite ^ (2 : ℤ)) = gb; rw [map_zpow, Pi1L.lift_cWhite, ← hgb]
    | cWhite => exact Pi1L.lift_cWhite _ _ _ _ _
    | y => exact Pi1L.lift_y _ _ _ _ _
    | z => change bwd 1 = gz; rw [map_one, hZ]
    | t => exact Pi1L.lift_t _ _ _ _ _
    | t1 =>
        change bwd (Pi1L.cWhite⁻¹ * Pi1L.t * Pi1L.cWhite ^ (4 : ℤ)) = gt1
        rw [map_mul, map_mul, map_inv, map_zpow, Pi1L.lift_cWhite, Pi1L.lift_t, ← hgt1]
  have hbwd_dart : ∀ d : complexL.graph.E, bwd (lPi1LDirectCocycle d) = lDartLoop' d := by
    rintro ⟨e, b⟩
    change bwd (lPi1LDirectCocycle (lDart' e b)) = lDartLoop' (lDart' e b)
    cases b with
    | false => exact hbwd_false e
    | true =>
        have hcoc : lPi1LDirectCocycle (lDart' e true) = (lPi1LDirectCocycle (lDart' e false))⁻¹ :=
          lPi1LDirectCocycle.map_rev (lDart' e false)
        rw [hcoc, map_inv, hbwd_false e, ← hrev e]
  have htree : ∀ v : complexL.graph.V, evalPath lPi1LDirectCocycle (lTreePath' v) = 1 := fun v ↦ by
    cases v with
    | white => exact evalPath_nil lPi1LDirectCocycle (lVert' .white)
    | black =>
        change evalPath lPi1LDirectCocycle (complexL.dartPath (lDart' .z true) rfl rfl) = 1
        rw [evalPath_dartPath]; simp [lPi1LDirectCocycle, lDart']
  have hfwd_dart (e : LEdge) :
      fwd (lDartLoop' (lDart' e false)) = lPi1LDirectCocycle (lDart' e false) := by
    change evalPath lPi1LDirectCocycle _ = _
    rw [evalPath_comp, evalPath_comp, evalPath_reverse, htree, htree, inv_one, one_mul, mul_one,
      evalPath_dartPath]
  refine MonoidHom.toMulEquiv fwd bwd ?_ ?_
  · refine MonoidHom.ext fun γ ↦ ?_
    obtain ⟨p, rfl⟩ : ∃ p : complexL.graph.Path (lVert' .white) (lVert' .white),
        PathClass.mk (C := complexL) p = γ := Quotient.inductionOn γ fun p ↦ ⟨p, rfl⟩
    change bwd (evalPath lPi1LDirectCocycle p) = PathClass.mk (C := complexL) p
    rw [evalPath_eq_prod_darts, map_list_prod, List.map_map,
      show (bwd ∘ lPi1LDirectCocycle) = lDartLoop' from funext hbwd_dart, lDartLoop'_prod_path]
    change PathClass.mk (C := complexL) ((Quiver.Path.nil.comp p).comp Quiver.Path.nil) = _
    rw [Quiver.Path.nil_comp, Quiver.Path.comp_nil]
  · refine Pi1L.hom_ext ?_ ?_ ?_
    · rw [MonoidHom.comp_apply, MonoidHom.id_apply, Pi1L.lift_cWhite]; exact (hfwd_dart .cWhite)
    · rw [MonoidHom.comp_apply, MonoidHom.id_apply, Pi1L.lift_y]; exact (hfwd_dart .y)
    · rw [MonoidHom.comp_apply, MonoidHom.id_apply, Pi1L.lift_t]; exact (hfwd_dart .t)

private theorem lDoubleCover_monodromy_eq :
    isCocycle1_lDoubleCoverCocycle.fundamentalGroupHom (lVert' .white) =
      (zmod2ToPerm2MulEquiv.toMonoidHom.comp pi1LModTwoHom).comp
        complexLFundamentalGroupDirectEquiv.toMonoidHom := by
  refine MonoidHom.ext fun γ ↦ ?_
  obtain ⟨p, rfl⟩ : ∃ p : complexL.graph.Path (lVert' .white) (lVert' .white),
      PathClass.mk (C := complexL) p = γ := Quotient.inductionOn γ fun p ↦ ⟨p, rfl⟩
  change evalPath lDoubleCoverCocycle p =
    (zmod2ToPerm2MulEquiv.toMonoidHom.comp pi1LModTwoHom) (evalPath lPi1LDirectCocycle p)
  rw [lDoubleCover_eq_map_direct, evalPath_map]

private theorem permCoverSubgroup_complexLTilde_eq_comap :
    complexL.permCoverSubgroup lDoubleCoverCocycle isCocycle1_lDoubleCoverCocycle
      (lVert' .white) 0 =
      pi1LKerTwo.comap complexLFundamentalGroupDirectEquiv.toMonoidHom := by
  ext γ
  rw [complexL.mem_permCoverSubgroup_iff, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom,
    mem_pi1LKerTwo_iff, lDoubleCover_monodromy_eq]
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  generalize pi1LModTwoHom (complexLFundamentalGroupDirectEquiv γ) = x
  have haux : ∀ y : Multiplicative (ZMod 2), zmod2ToPerm2MulEquiv y 0 = 0 ↔ y = 1 := by decide
  exact haux x

/-- Explicit isomorphism $\pi_1(\tilde{L}, (\circ, 0)) \cong \mathrm{bs416KerFour}$, identifying
the fundamental group of the $2$-sheeted cover $\tilde{L}$ with an index-$4$ subgroup of the
one-relator group $\mathrm{BS}(4, 16)$. -/
noncomputable def complexLTildeFundamentalGroupEquiv :
    complexLTilde.FundamentalGroup complexLTildeBase ≃* BaumslagSolitar.bs416KerFour := by
  let hproj := complexL.permCoverFundamentalGroupHom lDoubleCoverCocycle
    isCocycle1_lDoubleCoverCocycle (lVert' .white) 0
  have hinj : Function.Injective hproj :=
    complexL.permCoverFundamentalGroupHom_injective lDoubleCoverCocycle
      isCocycle1_lDoubleCoverCocycle (lVert' .white) 0
  let eRange : complexLTilde.FundamentalGroup complexLTildeBase ≃*
      complexL.permCoverSubgroup lDoubleCoverCocycle isCocycle1_lDoubleCoverCocycle
        (lVert' .white) 0 :=
    MulEquiv.ofBijective hproj.rangeRestrict ⟨fun a b hab ↦ hinj (congrArg Subtype.val hab),
      hproj.rangeRestrict_surjective⟩
  let eKer : pi1LKerTwo.comap complexLFundamentalGroupDirectEquiv.toMonoidHom ≃* pi1LKerTwo :=
    (complexLFundamentalGroupDirectEquiv.subgroupMap _).trans
      (MulEquiv.subgroupCongr
        (Subgroup.map_comap_eq_self_of_surjective complexLFundamentalGroupDirectEquiv.surjective
          pi1LKerTwo))
  exact ((eRange.trans (MulEquiv.subgroupCongr permCoverSubgroup_complexLTilde_eq_comap)).trans
    eKer).trans pi1LKerTwoEquivBS416KerFour

/-- The fundamental groups $\pi_1(K, ())$ and $\pi_1(\tilde{L}, (\circ, 0))$ are not abstractly
commensurable. -/
theorem not_isAbstractlyCommensurable_pi1K_pi1LTilde :
    ¬ Group.IsAbstractlyCommensurable
        (complexK.FundamentalGroup ()) (complexLTilde.FundamentalGroup complexLTildeBase) := by
  intro h
  have h1 :=
    (Group.IsAbstractlyCommensurable.of_mulEquiv complexKFundamentalGroupEquiv.symm).trans h
  have h2 := h1.trans
    (Group.IsAbstractlyCommensurable.of_mulEquiv complexLTildeFundamentalGroupEquiv)
  have hbs : Group.IsAbstractlyCommensurable (BaumslagSolitar 2 4) (BaumslagSolitar 4 16) :=
    h2.trans (Group.IsAbstractlyCommensurable.of_finiteIndex_left BaumslagSolitar.bs416KerFour)
  exact BaumslagSolitar.not_isAbstractlyCommensurable_two_four_four_sixteen hbs

end Papers.arxiv_2407_06680
