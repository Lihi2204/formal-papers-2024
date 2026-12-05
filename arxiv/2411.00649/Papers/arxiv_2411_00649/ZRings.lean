module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Busenhart, "Geometric Aspects to
   Diophantine Equations of the Form $x^2 + zxy + y^2 = M$ and $z$-Rings", arXiv:2411.00649,
   https://arxiv.org/abs/2411.00649. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.QuadraticAlgebra.Matrix
public import PaperLib.Algebra.QuadraticAlgebra.Polynomial
public import PaperLib.Algebra.QuadraticAlgebra.Structure
public import Mathlib.Algebra.QuadraticAlgebra.Discriminant
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Sym.Sym2
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.Connected.PathConnected

import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Construction of $z$-Rings, Conjugation, Norm, and Real Level Sets

This module formalizes Sections 2, 3, 4.1, and the imaginary-unit multiplication operators of
Section 4.2 of Chris Busenhart, *Geometric Aspects to Diophantine Equations of the Form
$x^2 + zxy + y^2 = M$ and $z$-Rings* (`arXiv:2411.00649v1`), under standard Lean axioms.

We represent the integer $z$-ring $\mathbf{R}_z = \mathbb{Z}[i_z]$ (`i_z^2 - z i_z + 1 = 0`) and
its real extension $\mathbb{R}[i_z]$ on the canonical `QuadraticAlgebra` carrier as
`QuadraticAlgebra ℤ (-1) z` and `QuadraticAlgebra ℝ (-1) (z : ℝ)`.

## Main declarations

- `Papers.«arxiv-2411.00649».ZRing`, `Papers.«arxiv-2411.00649».zRing_mul_re`,
  `Papers.«arxiv-2411.00649».zRing_mul_im`, `Papers.«arxiv-2411.00649».zRing_omega_sq`,
  `Papers.«arxiv-2411.00649».prop_ring`: integer $z$-ring and commutative unital ring laws.
- `Papers.«arxiv-2411.00649».conj_properties`, `Papers.«arxiv-2411.00649».zRing_norm_eq`,
  `Papers.«arxiv-2411.00649».Nz_lemma`, `Papers.«arxiv-2411.00649».unitOmega`: conjugation,
  norm, norm-zero classification, unit criterion, and canonical generator unit.
- `Papers.«arxiv-2411.00649».matrixEmbed`, `Papers.«arxiv-2411.00649».det_matrixEmbed`,
  `Papers.«arxiv-2411.00649».unitMatrixEmbed`: faithful $2 \times 2$ real matrix embedding and
  determinant-norm compatibility.
- `Papers.«arxiv-2411.00649».isDomain_zRing_iff`, `Papers.«arxiv-2411.00649».mirrorConj`,
  `Papers.«arxiv-2411.00649».lemma_mirror`, `Papers.«arxiv-2411.00649».orientedArea`,
  `Papers.«arxiv-2411.00649».lemma_oriented_area`: integral domain criterion, mirror conjugation,
  and oriented parallelogram area.
- `Papers.«arxiv-2411.00649».phi`, `Papers.«arxiv-2411.00649».lem_isomorphy`,
  `Papers.«arxiv-2411.00649».quotientSubEquivZRing`,
  `Papers.«arxiv-2411.00649».quotientAddEquivZRing`,
  `Papers.«arxiv-2411.00649».zRing_iso_quotient_poly`: isomorphism classification and polynomial
  quotient presentations $\mathbb{Z}[X]/(X^2 \pm zX + 1) \simeq \mathbf{R}_z$.
- `Papers.«arxiv-2411.00649».RealZRing`, `Papers.«arxiv-2411.00649».toRealZRing`,
  `Papers.«arxiv-2411.00649».toPlane`, `Papers.«arxiv-2411.00649».Phi`,
  `Papers.«arxiv-2411.00649».realMirrorConj`, `Papers.«arxiv-2411.00649».realOrientedArea`: real
  extension $\mathbb{R}[i_z]$ and coordinate plane equivalence.
- `Papers.«arxiv-2411.00649».IsDiophantineSolution`, `Papers.«arxiv-2411.00649».IsPosSolution`,
  `Papers.«arxiv-2411.00649».IsPrimSolution`, `Papers.«arxiv-2411.00649».IsPosPrimSolution`,
  `Papers.«arxiv-2411.00649».IsRepresented`, `Papers.«arxiv-2411.00649».posSolPairs`,
  `Papers.«arxiv-2411.00649».posPrimSolPairs`, `Papers.«arxiv-2411.00649».finite_posSolPairs`:
  Diophantine solution predicates and unordered positive solution pairs.
- `Papers.«arxiv-2411.00649».levelSet`, `Papers.«arxiv-2411.00649».branchOf`,
  `Papers.«arxiv-2411.00649».IsBranch`, `Papers.«arxiv-2411.00649».ex_non_neg_sol`,
  `Papers.«arxiv-2411.00649».ex_level_set`, `Papers.«arxiv-2411.00649».ex_unit_ellipse`,
  `Papers.«arxiv-2411.00649».lem_orient_prod_zero`, `Papers.«arxiv-2411.00649».origLine`,
  `Papers.«arxiv-2411.00649».SeparatesLevelSet`,
  `Papers.«arxiv-2411.00649».lem_at_most_two_solutions`: level sets, path-connected branches, and
  separation by lines through the origin.
- `Papers.«arxiv-2411.00649».Ipos`, `Papers.«arxiv-2411.00649».Ineg`: positive and negative
  imaginary-unit multiplication permutations on $\mathbb{R}[i_z]$.

## Source correspondence

- Section 2, Def. 2.1 (line 131) & Prop. 2.2 (`\label{prop_ring}`, line 140):
  `ZRing`, `zRing_mul_re`, `zRing_mul_im`, `zRing_omega_sq`, `prop_ring`.
- Section 3, Defs. 3.1–3.2 (lines 187–194) & Lem. 3.3 (line 198):
  `zRing_star_def`, `zRing_star_re`, `zRing_star_im`, `mem_range_algebraMap_zRing_iff`,
  `conj_properties`.
- Section 3, Def. 3.4 (line 229), Lem. 3.5 (`\label{Nz_lemma}`, line 238), matrix diagram
  (lines 272–289), Ex. 3.6 (line 291), & Cor. 3.7 (line 403):
  `zRing_norm_eq`, `Nz_lemma_zero`, `Nz_lemma_mul`, `Nz_lemma_conj`, `Nz_lemma_unit`, `Nz_lemma`,
  `isUnit_omega`, `unitOmega`, `matrixEmbed`, `det_matrixEmbed`, `unitMatrixEmbed`,
  `example_conj_norm`, `isDomain_zRing_iff`.
- Section 3, Defs. 3.8 & 3.10, Lem. 3.9 (`\label{lemma_mirror}`, line 422), Lem. 3.11
  (`\label{lemma_oriented_area}`, line 471), & Lem. 3.12 (`\label{lem_isomorphy}`, line 511):
  `mirrorConj`, `lemma_mirror`, `orientedArea`, `lemma_oriented_area`, `phi`, `lem_isomorphy`,
  `quotientSubEquivZRing`, `quotientAddEquivZRing`, `zRing_iso_quotient_poly`.
- Section 4.1, Defs. 4.1, 4.2, & 4.7, Exs. 4.3 (`\label{ex_non_neg_sol}`, line 610),
  4.4 (`\label{ex_level_set}`, line 752), & 4.5 (`\label{ex_unit_ellipse}`, line 756), Lem. 4.6
  (`\label{lem_orient_prod_zero}`, line 818), & Lem. 4.8 (`\label{lem_at_most_two_solutions}`,
  line 840): `RealZRing`, `toRealZRing`, `toPlane`, `Phi`, `realMirrorConj`, `realOrientedArea`,
  `IsDiophantineSolution`, `IsPosSolution`, `IsPrimSolution`, `IsPosPrimSolution`, `IsRepresented`,
  `solPair`, `posSolPairs`, `posPrimSolPairs`, `finite_posSolPairs`, `finite_posPrimSolPairs`,
  `levelSet`, `branchOf`, `IsBranch`, `ex_non_neg_sol`, `ex_level_set`, `ex_unit_ellipse`,
  `lem_orient_prod_zero`, `origLine`, `LiesAbove`, `LiesBelow`, `LiesOn`, `SeparatesLevelSet`,
  `lem_at_most_two_solutions`.
- Section 4.2, Def. 4.9 (`\label{def_algebraic}`, line 882): `Ipos`, `Ineg`.
-/

public section

namespace Papers.arxiv_2411_00649

open scoped QuadraticAlgebra
open Polynomial

/-! ### Section 2: Construction of $z$-rings -/

/-- The integer $z$-ring $\mathbf{R}_z = \mathbb{Z}[i_z]$ (`i_z^2 = -1 + z i_z`). -/
abbrev ZRing (z : ℤ) : Type := QuadraticAlgebra ℤ (-1) z

/-- Real part of the $z$-product in `ZRing z`. -/
theorem zRing_mul_re {z : ℤ} (α β : ZRing z) :
    (α * β).re = α.re * β.re - α.im * β.im := by
  rw [QuadraticAlgebra.re_mul]; ring

/-- Imaginary part of the $z$-product in `ZRing z`. -/
theorem zRing_mul_im {z : ℤ} (α β : ZRing z) :
    (α * β).im = α.re * β.im + α.im * β.re + z * α.im * β.im := by rfl

/-- Defining quadratic equation $\omega^2 - z \omega + 1 = 0$ in `ZRing z`. -/
theorem zRing_omega_sq (z : ℤ) : (ω : ZRing z) ^ 2 - z • (ω : ZRing z) + 1 = 0 := by
  rw [QuadraticAlgebra.omega_pow_two_eq_add]; ext <;> simp

/-- Explicit commutative unital ring laws for `ZRing z` for every $z \in \mathbb{Z}$. -/
theorem prop_ring (z : ℤ) :
    (∀ α β : ZRing z, α + β = β + α) ∧
    (∀ α β γ : ZRing z, α + β + γ = α + (β + γ)) ∧
    (∀ α : ZRing z, α + 0 = α ∧ α + (-α) = 0) ∧
    (∀ α β : ZRing z, α * β = β * α) ∧
    (∀ α β γ : ZRing z, α * β * γ = α * (β * γ)) ∧
    (∀ α : ZRing z, α * 1 = α ∧ 1 * α = α) ∧
    (∀ α β γ : ZRing z, α * (β + γ) = α * β + α * γ) :=
  ⟨add_comm, add_assoc, fun α ↦ ⟨add_zero α, add_neg_cancel α⟩,
    mul_comm, mul_assoc, fun α ↦ ⟨mul_one α, one_mul α⟩, mul_add⟩

/-! ### Section 3: Conjugate, norm, matrix embedding, mirror conjugate, and oriented area -/

/-- Explicit coordinate formula for quadratic conjugation in `ZRing z`. -/
theorem zRing_star_def {z : ℤ} (α : ZRing z) : star α = ⟨α.re + z * α.im, -α.im⟩ := by rfl

/-- Real part of the conjugate in `ZRing z`. -/
theorem zRing_star_re {z : ℤ} (α : ZRing z) : (star α).re = α.re + z * α.im := by rfl

/-- Imaginary part of the conjugate in `ZRing z`. -/
theorem zRing_star_im {z : ℤ} (α : ZRing z) : (star α).im = -α.im := by rfl

/-- An element of `ZRing z` lies in the image of $\mathbb{Z}$ iff its imaginary part vanishes. -/
@[scoped grind =]
theorem mem_range_algebraMap_zRing_iff {z : ℤ} {α : ZRing z} :
    α ∈ Set.range (algebraMap ℤ (ZRing z)) ↔ α.im = 0 :=
  ⟨fun ⟨_, hk⟩ ↦ hk ▸ rfl, fun h ↦ ⟨α.re, QuadraticAlgebra.ext rfl h.symm⟩⟩

/-- An element of `ZRing z` is fixed by conjugation iff its imaginary part vanishes. -/
theorem eq_star_iff_im_eq_zero {z : ℤ} {α : ZRing z} : α = star α ↔ α.im = 0 := by
  rw [QuadraticAlgebra.ext_iff, zRing_star_re, zRing_star_im]
  exact ⟨fun ⟨_, h⟩ ↦ by omega, fun h ↦ ⟨by simp [h], by omega⟩⟩

/-- Algebraic properties of conjugation on `ZRing z`: additivity, multiplicativity, involutivity,
and fixed-point characterization by scalar integers. -/
theorem conj_properties {z : ℤ} (α β : ZRing z) :
    star (α + β) = star α + star β ∧
    star (α * β) = star α * star β ∧
    star (star α) = α ∧
    (α = star α ↔ α ∈ Set.range (algebraMap ℤ (ZRing z))) :=
  ⟨star_add α β, star_mul' α β, star_star α,
    eq_star_iff_im_eq_zero.trans mem_range_algebraMap_zRing_iff.symm⟩

/-- Explicit quadratic form $\mathrm{N}(\alpha) = a_1^2 + z a_1 a_2 + a_2^2$ on `ZRing z`. -/
theorem zRing_norm_eq {z : ℤ} (α : ZRing z) :
    α.norm = α.re ^ 2 + z * α.re * α.im + α.im ^ 2 := by
  rw [QuadraticAlgebra.norm_def]; ring

/-- Characterization of norm-zero elements in `ZRing z`: $\mathrm{N}(\alpha) = 0$ iff $\alpha = 0$,
or $z = 2$ and $\alpha = (-k, k)$, or $z = -2$ and $\alpha = (k, k)$. -/
theorem Nz_lemma_zero {z : ℤ} (α : ZRing z) :
    α.norm = 0 ↔
      α = 0 ∨ (z = 2 ∧ ∃ k : ℤ, α = ⟨-k, k⟩) ∨ (z = -2 ∧ ∃ k : ℤ, α = ⟨k, k⟩) := by
  constructor
  · intro hnorm
    rw [zRing_norm_eq] at hnorm
    by_cases him : α.im = 0
    · rw [him] at hnorm
      exact Or.inl (QuadraticAlgebra.ext (sq_eq_zero_iff.mp (by linear_combination hnorm)) him)
    · let g : ℤ := Int.gcd α.re α.im
      have hg_pos : 0 < Int.gcd α.re α.im := Int.gcd_pos_of_ne_zero_right α.re him
      have hg_ne : g ≠ 0 := by positivity
      obtain ⟨a', ha'⟩ := Int.gcd_dvd_left (a := α.re) (b := α.im)
      obtain ⟨b', hb'⟩ := Int.gcd_dvd_right (a := α.re) (b := α.im)
      have hcop : IsCoprime a' b' := by
        rw [Int.isCoprime_iff_gcd_eq_one]
        apply Nat.eq_of_mul_eq_mul_left hg_pos
        calc
          Int.gcd α.re α.im * Int.gcd a' b' = Int.gcd (g * a') (g * b') := by
            rw [Int.gcd_mul_left, Int.natAbs_natCast]
          _ = Int.gcd α.re α.im * 1 := by rw [← ha', ← hb', mul_one]
      have hprim : a' ^ 2 + z * a' * b' + b' ^ 2 = 0 := by
        have hscaled : g ^ 2 * (a' ^ 2 + z * a' * b' + b' ^ 2) = 0 := by
          calc
            g ^ 2 * (a' ^ 2 + z * a' * b' + b' ^ 2) =
                (g * a') ^ 2 + z * (g * a') * (g * b') + (g * b') ^ 2 := by ring
            _ = α.re ^ 2 + z * α.re * α.im + α.im ^ 2 := by rw [← ha', ← hb']
            _ = 0 := hnorm
        exact (mul_eq_zero.mp hscaled).resolve_left (pow_ne_zero 2 hg_ne)
      have ha'_unit : IsUnit a' :=
        (hcop.pow_right (n := 2)).isUnit_of_dvd' dvd_rfl
          ⟨-a' - z * b', by linear_combination hprim⟩
      have hb'_unit : IsUnit b' :=
        (hcop.symm.pow_right (n := 2)).isUnit_of_dvd' dvd_rfl
          ⟨-b' - z * a', by linear_combination hprim⟩
      rcases Int.isUnit_iff.mp ha'_unit with rfl | rfl <;>
        rcases Int.isUnit_iff.mp hb'_unit with rfl | rfl
      · have hz : z = -2 := by omega
        exact Or.inr (Or.inr ⟨hz, α.im, QuadraticAlgebra.ext (by dsimp; omega) rfl⟩)
      · have hz : z = 2 := by omega
        exact Or.inr (Or.inl ⟨hz, α.im, QuadraticAlgebra.ext (by dsimp; omega) rfl⟩)
      · have hz : z = 2 := by omega
        exact Or.inr (Or.inl ⟨hz, α.im, QuadraticAlgebra.ext (by dsimp; omega) rfl⟩)
      · have hz : z = -2 := by omega
        exact Or.inr (Or.inr ⟨hz, α.im, QuadraticAlgebra.ext (by dsimp; omega) rfl⟩)
  · rintro (rfl | ⟨rfl, k, rfl⟩ | ⟨rfl, k, rfl⟩)
    · exact QuadraticAlgebra.norm_zero
    · rw [zRing_norm_eq]; ring
    · rw [zRing_norm_eq]; ring

/-- Multiplicativity of the quadratic norm on `ZRing z`. -/
theorem Nz_lemma_mul {z : ℤ} (α β : ZRing z) : (α * β).norm = α.norm * β.norm :=
  map_mul QuadraticAlgebra.norm α β

/-- Product with the conjugate equals the scalar norm, and conjugation preserves the norm. -/
theorem Nz_lemma_conj {z : ℤ} (α : ZRing z) :
    α * star α = algebraMap ℤ (ZRing z) α.norm ∧ (star α).norm = α.norm :=
  ⟨(QuadraticAlgebra.algebraMap_norm_eq_mul_star α).symm, QuadraticAlgebra.norm_star α⟩

/-- Unit characterization in `ZRing z` by $\mathrm{N}(\alpha) = \pm 1$ and inverse $\pm
\overline{\alpha}$. -/
theorem Nz_lemma_unit {z : ℤ} (α : ZRing z) :
    ((α.norm = 1 ∨ α.norm = -1) ↔ IsUnit α) ∧
    (α.norm = 1 → α * star α = 1) ∧
    (α.norm = -1 → α * (-star α) = 1) := by
  refine ⟨?_, fun h1 ↦ ?_, fun hm1 ↦ ?_⟩
  · rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, Int.isUnit_iff]
  · rw [(Nz_lemma_conj α).1, h1, map_one]
  · rw [mul_neg, (Nz_lemma_conj α).1, hm1, map_neg, map_one, neg_neg]

/-- Equivalence between `IsUnit α` and `α.norm = 1 ∨ α.norm = -1` in `ZRing z`. -/
theorem isUnit_zRing_iff {z : ℤ} {α : ZRing z} : IsUnit α ↔ α.norm = 1 ∨ α.norm = -1 :=
  (Nz_lemma_unit α).1.symm

/-- Combined statement of the four fundamental properties of the norm on `ZRing z`. -/
theorem Nz_lemma {z : ℤ} (α β : ZRing z) :
    (α.norm = 0 ↔
      α = 0 ∨ (z = 2 ∧ ∃ k : ℤ, α = ⟨-k, k⟩) ∨ (z = -2 ∧ ∃ k : ℤ, α = ⟨k, k⟩)) ∧
    (α * β).norm = α.norm * β.norm ∧
    (α * star α = algebraMap ℤ (ZRing z) α.norm ∧ (star α).norm = α.norm) ∧
    (((α.norm = 1 ∨ α.norm = -1) ↔ IsUnit α) ∧
      (α.norm = 1 → α * star α = 1) ∧
      (α.norm = -1 → α * (-star α) = 1)) :=
  ⟨Nz_lemma_zero α, Nz_lemma_mul α β, Nz_lemma_conj α, Nz_lemma_unit α⟩

/-- The canonical generator $\omega = (0, 1)$ has norm $1$ in `ZRing z`. -/
@[scoped simp, scoped grind =]
theorem norm_omega_zRing (z : ℤ) : (ω : ZRing z).norm = 1 := by rw [zRing_norm_eq]; simp

/-- The canonical generator $\omega = (0, 1)$ is a unit in `ZRing z` for every $z \in \mathbb{Z}$.
-/
theorem isUnit_omega (z : ℤ) : IsUnit (ω : ZRing z) :=
  isUnit_zRing_iff.mpr (Or.inl (norm_omega_zRing z))

/-- The canonical generator $\omega = (0, 1)$ packaged as an explicit unit of `ZRing z`. -/
def unitOmega (z : ℤ) : (ZRing z)ˣ where
  val := ω
  inv := ⟨z, -1⟩
  val_inv := by ext <;> simp
  inv_val := by ext <;> simp

/-- Explicit definition of `unitOmega z`. -/
theorem unitOmega_def (z : ℤ) :
    unitOmega z = ⟨ω, ⟨z, -1⟩, by ext <;> simp, by ext <;> simp⟩ := by rfl

/-- Coercion of `unitOmega z` to `ZRing z` is $\omega$. -/
@[simp, grind =]
theorem val_unitOmega (z : ℤ) : ((unitOmega z : (ZRing z)ˣ) : ZRing z) = ω := by rfl

/-- Coercion of `(unitOmega z)⁻¹` to `ZRing z` is $(z, -1)$. -/
@[simp, grind =]
theorem val_unitOmega_inv (z : ℤ) : (((unitOmega z)⁻¹ : (ZRing z)ˣ) : ZRing z) = ⟨z, -1⟩ := by
  rfl

/-- Faithful ring embedding of `ZRing z` into $2 \times 2$ real matrices sending $(a, b)$ to
$\begin{pmatrix} a & -b \\ b & a + zb \end{pmatrix}$. -/
def matrixEmbed (z : ℤ) : ZRing z →+* Matrix (Fin 2) (Fin 2) ℝ :=
  (RingHom.mapMatrix (Int.castRingHom ℝ)).comp
    (QuadraticAlgebra.leftMulMatrixAlgHom ℤ (-1) z).toRingHom

/-- Explicit definition of `matrixEmbed z`. -/
theorem matrixEmbed_def (z : ℤ) (α : ZRing z) :
    matrixEmbed z α =
      (QuadraticAlgebra.leftMulMatrixAlgHom ℤ (-1) z α).map (Int.castRingHom ℝ) := by rfl

@[simp, grind =] theorem matrixEmbed_apply_zero_zero (z : ℤ) (α : ZRing z) :
    matrixEmbed z α 0 0 = (α.re : ℝ) := by simp [matrixEmbed_def]

@[simp, grind =] theorem matrixEmbed_apply_zero_one (z : ℤ) (α : ZRing z) :
    matrixEmbed z α 0 1 = -(α.im : ℝ) := by simp [matrixEmbed_def]

@[simp, grind =] theorem matrixEmbed_apply_one_zero (z : ℤ) (α : ZRing z) :
    matrixEmbed z α 1 0 = (α.im : ℝ) := by simp [matrixEmbed_def]

@[simp, grind =] theorem matrixEmbed_apply_one_one (z : ℤ) (α : ZRing z) :
    matrixEmbed z α 1 1 = (α.re : ℝ) + (z : ℝ) * (α.im : ℝ) := by simp [matrixEmbed_def]

/-- `matrixEmbed z` is injective for every $z \in \mathbb{Z}$. -/
theorem matrixEmbed_injective (z : ℤ) : Function.Injective (matrixEmbed z) := by
  intro α β h
  have h00 := congrArg (fun M ↦ M 0 0) h
  have h10 := congrArg (fun M ↦ M 1 0) h
  simp only [matrixEmbed_apply_zero_zero, matrixEmbed_apply_one_zero] at h00 h10
  exact QuadraticAlgebra.ext (Int.cast_injective h00) (Int.cast_injective h10)

/-- Determinant-norm compatibility: $\det(\iota(\alpha)) = \mathrm{N}(\alpha)$. -/
@[simp, grind =]
theorem det_matrixEmbed (z : ℤ) (α : ZRing z) :
    (matrixEmbed z α).det = (α.norm : ℝ) := by
  rw [Matrix.det_fin_two, zRing_norm_eq]
  simp only [matrixEmbed_apply_zero_zero, matrixEmbed_apply_zero_one,
    matrixEmbed_apply_one_zero, matrixEmbed_apply_one_one, Int.cast_add, Int.cast_mul,
    Int.cast_pow]
  ring

/-- Group homomorphism from `(ZRing z)ˣ` into $\mathrm{GL}_2(\mathbb{R})$ induced by `matrixEmbed`.
-/
def unitMatrixEmbed (z : ℤ) : (ZRing z)ˣ →* Matrix.GeneralLinearGroup (Fin 2) ℝ :=
  Units.map (matrixEmbed z).toMonoidHom

/-- Explicit definition of `unitMatrixEmbed z`. -/
theorem unitMatrixEmbed_def (z : ℤ) :
    unitMatrixEmbed z = Units.map (matrixEmbed z).toMonoidHom := by rfl

@[simp, grind =] theorem coe_unitMatrixEmbed (z : ℤ) (u : (ZRing z)ˣ) :
    (unitMatrixEmbed z u : Matrix (Fin 2) (Fin 2) ℝ) = matrixEmbed z u := by rfl

/-- `unitMatrixEmbed z` is injective on `(ZRing z)ˣ`. -/
theorem unitMatrixEmbed_injective (z : ℤ) : Function.Injective (unitMatrixEmbed z) :=
  Units.map_injective (matrixEmbed_injective z)

/-- Concrete norm and conjugation computations for $(1, 4) \in \mathbf{R}_1$,
$(3, 1) \in \mathbf{R}_3$, and $(-1, 2) \in \mathbf{R}_4$. -/
theorem example_conj_norm :
    (⟨1, 4⟩ : ZRing 1).norm = 21 ∧ star (⟨1, 4⟩ : ZRing 1) = ⟨5, -4⟩ ∧
    (⟨3, 1⟩ : ZRing 3).norm = 19 ∧ star (⟨3, 1⟩ : ZRing 3) = ⟨6, -1⟩ ∧
    (⟨-1, 2⟩ : ZRing 4).norm = -3 ∧ star (⟨-1, 2⟩ : ZRing 4) = ⟨7, -2⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- `ZRing z` is an integral domain if and only if $z \notin \{-2, 2\}$. -/
theorem isDomain_zRing_iff {z : ℤ} : IsDomain (ZRing z) ↔ z ≠ -2 ∧ z ≠ 2 := by
  rw [QuadraticAlgebra.isDomain_iff_norm_eq_zero_imp]
  constructor
  · intro hdom
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> subst h
    · exact absurd (congrArg QuadraticAlgebra.im (hdom ⟨1, 1⟩ (by decide))) (by decide)
    · exact absurd (congrArg QuadraticAlgebra.im (hdom ⟨-1, 1⟩ (by decide))) (by decide)
  · rintro ⟨hzm2, hz2⟩ α hnorm
    rcases (Nz_lemma_zero α).mp hnorm with rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · rfl
    · exact absurd rfl hz2
    · exact absurd rfl hzm2

/-- Mirror conjugate $\widetilde{\alpha} = (\mathrm{Im}(\alpha), \mathrm{Re}(\alpha))$ on `ZRing z`.
-/
def mirrorConj {z : ℤ} (α : ZRing z) : ZRing z := ⟨α.im, α.re⟩

theorem mirrorConj_def {z : ℤ} (α : ZRing z) : mirrorConj α = ⟨α.im, α.re⟩ := by rfl
@[simp, grind =] theorem re_mirrorConj {z : ℤ} (α : ZRing z) : (mirrorConj α).re = α.im := by rfl
@[simp, grind =] theorem im_mirrorConj {z : ℤ} (α : ZRing z) : (mirrorConj α).im = α.re := by rfl

@[simp, grind =] theorem mirrorConj_mirrorConj {z : ℤ} (α : ZRing z) :
    mirrorConj (mirrorConj α) = α := QuadraticAlgebra.ext (by simp) (by simp)

@[simp, grind =] theorem norm_mirrorConj {z : ℤ} (α : ZRing z) :
    (mirrorConj α).norm = α.norm := by
  rw [zRing_norm_eq, zRing_norm_eq, re_mirrorConj, im_mirrorConj]; ring

/-- Factorization $\widetilde{\alpha} = \omega * \overline{\alpha}$ in `ZRing z`. -/
theorem lemma_mirror {z : ℤ} (α : ZRing z) : mirrorConj α = (ω : ZRing z) * star α := by
  ext <;> simp

/-- Oriented parallelogram area $\langle \alpha, \beta \rangle = a_1 b_2 - a_2 b_1$ on `ZRing z`. -/
def orientedArea {z : ℤ} (α β : ZRing z) : ℤ := α.re * β.im - α.im * β.re

theorem orientedArea_def {z : ℤ} (α β : ZRing z) :
    orientedArea α β = α.re * β.im - α.im * β.re := by rfl

@[simp] theorem orientedArea_self {z : ℤ} (α : ZRing z) : orientedArea α α = 0 := by
  rw [orientedArea_def]; ring

theorem orientedArea_swap {z : ℤ} (α β : ZRing z) : orientedArea β α = -orientedArea α β := by
  rw [orientedArea_def, orientedArea_def]; ring

@[simp] theorem orientedArea_zero_left {z : ℤ} (β : ZRing z) : orientedArea 0 β = 0 := by
  simp [orientedArea_def]

@[simp] theorem orientedArea_zero_right {z : ℤ} (α : ZRing z) : orientedArea α 0 = 0 := by
  simp [orientedArea_def]

@[simp] theorem orientedArea_add_left {z : ℤ} (α₁ α₂ β : ZRing z) :
    orientedArea (α₁ + α₂) β = orientedArea α₁ β + orientedArea α₂ β := by
  simp only [orientedArea_def, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]; ring

@[simp] theorem orientedArea_add_right {z : ℤ} (α β₁ β₂ : ZRing z) :
    orientedArea α (β₁ + β₂) = orientedArea α β₁ + orientedArea α β₂ := by
  simp only [orientedArea_def, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]; ring

@[simp] theorem orientedArea_neg_left {z : ℤ} (α β : ZRing z) :
    orientedArea (-α) β = -orientedArea α β := by
  simp only [orientedArea_def, QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg]; ring

@[simp] theorem orientedArea_neg_right {z : ℤ} (α β : ZRing z) :
    orientedArea α (-β) = -orientedArea α β := by
  simp only [orientedArea_def, QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg]; ring

theorem orientedArea_smul_left {z : ℤ} (k : ℤ) (α β : ZRing z) :
    orientedArea (k • α) β = k * orientedArea α β := by
  simp only [orientedArea_def, QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, smul_eq_mul]
  ring

theorem orientedArea_smul_right {z : ℤ} (k : ℤ) (α β : ZRing z) :
    orientedArea α (k • β) = k * orientedArea α β := by
  simp only [orientedArea_def, QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, smul_eq_mul]
  ring

/-- Oriented area identities relating `orientedArea`, `mirrorConj`, `star`, and `norm` on
`ZRing z`. -/
theorem lemma_oriented_area {z : ℤ} (α β : ZRing z) :
    orientedArea α (mirrorConj (star α)) = α.norm ∧
    orientedArea (star (mirrorConj α)) α = α.norm ∧
    orientedArea (mirrorConj β) (mirrorConj α) = orientedArea α β ∧
    orientedArea (star β) (star α) = orientedArea α β := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [orientedArea_def, zRing_norm_eq, re_mirrorConj, im_mirrorConj,
      zRing_star_re, zRing_star_im] <;> ring

/-! ### Section 3 (cont.): Isomorphism classification and polynomial quotients -/

/-- Canonical ring isomorphism $\phi : \mathbf{R}_z \xrightarrow{\sim} \mathbf{R}_{-z}$ sending
$(a, b)$ to $(a, -b)$. -/
def phi (z : ℤ) : ZRing z ≃+* ZRing (-z) where
  toFun α := ⟨α.re, -α.im⟩
  invFun α := ⟨α.re, -α.im⟩
  left_inv α := by ext <;> simp
  right_inv α := by ext <;> simp
  map_mul' α β := by
    ext
    · simp
    · simp; ring
  map_add' α β := by
    ext
    · simp
    · simp; ring

theorem phi_def (z : ℤ) (α : ZRing z) : phi z α = ⟨α.re, -α.im⟩ := by rfl
@[simp, grind =] theorem re_phi (z : ℤ) (α : ZRing z) : (phi z α).re = α.re := by rfl
@[simp, grind =] theorem im_phi (z : ℤ) (α : ZRing z) : (phi z α).im = -α.im := by rfl
theorem phi_symm_apply (z : ℤ) (α : ZRing (-z)) : (phi z).symm α = ⟨α.re, -α.im⟩ := by rfl
@[simp, grind =] theorem re_phi_symm (z : ℤ) (α : ZRing (-z)) : ((phi z).symm α).re = α.re := by
  rfl
@[simp, grind =] theorem im_phi_symm (z : ℤ) (α : ZRing (-z)) : ((phi z).symm α).im = -α.im := by
  rfl

@[simp, grind =] theorem phi_omega (z : ℤ) : phi z ω = -ω := by ext <;> simp

@[simp, grind =] theorem phi_star (z : ℤ) (α : ZRing z) : phi z (star α) = star (phi z α) := by
  ext <;> simp

@[simp, grind =] theorem norm_phi (z : ℤ) (α : ZRing z) : (phi z α).norm = α.norm := by
  rw [zRing_norm_eq, zRing_norm_eq, re_phi, im_phi]; ring

@[simp, grind =] theorem orientedArea_phi (z : ℤ) (α β : ZRing z) :
    orientedArea (phi z α) (phi z β) = -orientedArea α β := by
  simp only [orientedArea_def, re_phi, im_phi]; ring

/-- For $z = 0$, `phi 0` coincides with `star` on `ZRing 0`. -/
theorem phi_zero_eq_star (α : ZRing 0) : phi 0 α = star α := by
  ext
  · rw [re_phi]; simp
  · rw [im_phi]; simp

/-- Complete isomorphism classification of integer $z$-rings: $\mathbf{R}_{z_1} \simeq
\mathbf{R}_{z_2}$ iff $z_1 = z_2$ or $z_1 = -z_2$. -/
theorem lem_isomorphy (z₁ z₂ : ℤ) :
    Nonempty (ZRing z₁ ≃+* ZRing z₂) ↔ z₁ = z₂ ∨ z₁ = -z₂ := by
  constructor
  · rintro ⟨e⟩
    let eAlg : ZRing z₁ ≃ₐ[ℤ] ZRing z₂ := AlgEquiv.ofRingEquiv (f := e) fun n ↦ by simp
    have hdiscr : QuadraticAlgebra.discr (-1 : ℤ) z₁ = QuadraticAlgebra.discr (-1 : ℤ) z₂ :=
      QuadraticAlgebra.nonempty_algEquiv_int_iff.mp ⟨eAlg⟩
    rw [QuadraticAlgebra.discr_def, QuadraticAlgebra.discr_def] at hdiscr
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (by omega)
  · rintro (rfl | rfl)
    · exact ⟨RingEquiv.refl _⟩
    · exact ⟨(phi z₂).symm⟩

private theorem span_sub_eq_span_defPoly (z : ℤ) :
    Ideal.span ({X ^ 2 - C z * X + 1} : Set ℤ[X]) =
      Ideal.span ({QuadraticAlgebra.defPoly (-1 : ℤ) z} : Set ℤ[X]) := by
  congr 2; rw [QuadraticAlgebra.defPoly_def, map_neg, map_one, sub_neg_eq_add]

private theorem span_add_eq_span_defPoly_neg (z : ℤ) :
    Ideal.span ({X ^ 2 + C z * X + 1} : Set ℤ[X]) =
      Ideal.span ({QuadraticAlgebra.defPoly (-1 : ℤ) (-z)} : Set ℤ[X]) := by
  congr 2; rw [QuadraticAlgebra.defPoly_def, map_neg, map_neg, map_one]; ring

/-- Ring isomorphism $\mathbb{Z}[X] / (X^2 - zX + 1) \simeq \mathbf{R}_z$. -/
noncomputable def quotientSubEquivZRing (z : ℤ) :
    (ℤ[X] ⧸ Ideal.span ({X ^ 2 - C z * X + 1} : Set ℤ[X])) ≃+* ZRing z :=
  (Ideal.quotientEquivAlgOfEq ℤ (span_sub_eq_span_defPoly z)).toRingEquiv.trans
    (QuadraticAlgebra.quotientSpanAlgEquiv (-1 : ℤ) z).toRingEquiv

@[simp] theorem quotientSubEquivZRing_mk (z : ℤ) (p : ℤ[X]) :
    quotientSubEquivZRing z (Ideal.Quotient.mk _ p) = aeval (ω : ZRing z) p := by
  simp [quotientSubEquivZRing]

/-- Ring isomorphism $\mathbb{Z}[X] / (X^2 + zX + 1) \simeq \mathbf{R}_z$. -/
noncomputable def quotientAddEquivZRing (z : ℤ) :
    (ℤ[X] ⧸ Ideal.span ({X ^ 2 + C z * X + 1} : Set ℤ[X])) ≃+* ZRing z :=
  ((Ideal.quotientEquivAlgOfEq ℤ (span_add_eq_span_defPoly_neg z)).toRingEquiv.trans
    (QuadraticAlgebra.quotientSpanAlgEquiv (-1 : ℤ) (-z)).toRingEquiv).trans
    (phi z).symm

@[simp] theorem quotientAddEquivZRing_mk (z : ℤ) (p : ℤ[X]) :
    quotientAddEquivZRing z (Ideal.Quotient.mk _ p) =
      (phi z).symm (aeval (ω : ZRing (-z)) p) := by
  simp [quotientAddEquivZRing]

/-- Both polynomial quotients $\mathbb{Z}[X]/(X^2 \pm zX + 1)$ are isomorphic to `ZRing z`. -/
theorem zRing_iso_quotient_poly (z : ℤ) :
    Nonempty ((ℤ[X] ⧸ Ideal.span ({X ^ 2 - C z * X + 1} : Set ℤ[X])) ≃+* ZRing z) ∧
    Nonempty ((ℤ[X] ⧸ Ideal.span ({X ^ 2 + C z * X + 1} : Set ℤ[X])) ≃+* ZRing z) :=
  ⟨⟨quotientSubEquivZRing z⟩, ⟨quotientAddEquivZRing z⟩⟩

/-! ### Section 4.1: Extension to $\mathbb{R}[i_z]$, Diophantine solutions, and level sets -/

/-- The real $z$-ring $\mathbb{R}[i_z]$ (`i_z^2 = -1 + z i_z`). -/
abbrev RealZRing (z : ℤ) : Type := QuadraticAlgebra ℝ (-1) (z : ℝ)

/-- Explicit quadratic form $\mathrm{N}(\alpha) = x^2 + zxy + y^2$ on `RealZRing z`. -/
theorem realZRing_norm_eq {z : ℤ} (α : RealZRing z) :
    α.norm = α.re ^ 2 + (z : ℝ) * α.re * α.im + α.im ^ 2 := by
  rw [QuadraticAlgebra.norm_def]; ring

@[scoped simp, scoped grind =]
theorem norm_omega_realZRing (z : ℤ) : (ω : RealZRing z).norm = 1 := by
  rw [realZRing_norm_eq]; simp

/-- Canonical ring embedding $\mathbb{Z}[i_z] \hookrightarrow \mathbb{R}[i_z]$. -/
def toRealZRing (z : ℤ) : ZRing z →+* RealZRing z where
  toFun α := ⟨(α.re : ℝ), (α.im : ℝ)⟩
  map_one' := by ext <;> simp
  map_mul' α β := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' α β := by ext <;> simp

theorem toRealZRing_def (z : ℤ) (α : ZRing z) :
    toRealZRing z α = ⟨(α.re : ℝ), (α.im : ℝ)⟩ := by rfl

@[simp, grind =] theorem re_toRealZRing (z : ℤ) (α : ZRing z) :
    (toRealZRing z α).re = (α.re : ℝ) := by rfl

@[simp, grind =] theorem im_toRealZRing (z : ℤ) (α : ZRing z) :
    (toRealZRing z α).im = (α.im : ℝ) := by rfl

theorem toRealZRing_injective (z : ℤ) : Function.Injective (toRealZRing z) := fun α β h ↦
  QuadraticAlgebra.ext (by simpa using congrArg QuadraticAlgebra.re h)
    (by simpa using congrArg QuadraticAlgebra.im h)

@[simp, grind =] theorem toRealZRing_omega (z : ℤ) : toRealZRing z ω = ω := by ext <;> simp

@[simp, grind =] theorem toRealZRing_star (z : ℤ) (α : ZRing z) :
    toRealZRing z (star α) = star (toRealZRing z α) := by ext <;> simp

@[simp, grind =] theorem norm_toRealZRing (z : ℤ) (α : ZRing z) :
    (toRealZRing z α).norm = (α.norm : ℝ) := by
  rw [realZRing_norm_eq, zRing_norm_eq]; simp

/-- Characterization of the integer lattice `Set.range (toRealZRing z)` inside `RealZRing z`. -/
theorem mem_range_toRealZRing_iff {z : ℤ} (β : RealZRing z) :
    β ∈ Set.range (toRealZRing z) ↔ (∃ a : ℤ, β.re = a) ∧ (∃ b : ℤ, β.im = b) :=
  ⟨fun ⟨α, hα⟩ ↦ ⟨⟨α.re, by simp [← hα]⟩, ⟨α.im, by simp [← hα]⟩⟩,
    fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ⟨⟨a, b⟩, QuadraticAlgebra.ext ha.symm hb.symm⟩⟩

/-- Coordinate bijection identifying `RealZRing z` with $\mathbb{R} \times \mathbb{R}$. -/
def toPlane (z : ℤ) : RealZRing z ≃ ℝ × ℝ := QuadraticAlgebra.equivProd (-1) (z : ℝ)

theorem toPlane_def (z : ℤ) : toPlane z = QuadraticAlgebra.equivProd (-1) (z : ℝ) := by rfl
theorem toPlane_apply (z : ℤ) (α : RealZRing z) : toPlane z α = (α.re, α.im) := by rfl
@[simp, grind =] theorem fst_toPlane (z : ℤ) (α : RealZRing z) : (toPlane z α).1 = α.re := by rfl
@[simp, grind =] theorem snd_toPlane (z : ℤ) (α : RealZRing z) : (toPlane z α).2 = α.im := by rfl
@[simp, grind =] theorem re_toPlane_symm (z : ℤ) (p : ℝ × ℝ) :
    ((toPlane z).symm p).re = p.1 := by rfl
@[simp, grind =] theorem im_toPlane_symm (z : ℤ) (p : ℝ × ℝ) :
    ((toPlane z).symm p).im = p.2 := by rfl
@[simp] theorem toPlane_neg (z : ℤ) (α : RealZRing z) : toPlane z (-α) = -toPlane z α := by rfl

/-- Canonical ring isomorphism $\Phi_{z,-z} : \mathbb{R}[i_z] \xrightarrow{\sim} \mathbb{R}[i_{-z}]$
sending $r_1 + r_2 i_z \mapsto r_1 - r_2 i_{-z}$. -/
def Phi (z : ℤ) : RealZRing z ≃+* RealZRing (-z) where
  toFun α := ⟨α.re, -α.im⟩
  invFun α := ⟨α.re, -α.im⟩
  left_inv α := by ext <;> simp
  right_inv α := by ext <;> simp
  map_mul' α β := by
    ext
    · simp
    · simp [Int.cast_neg]; ring
  map_add' α β := by
    ext
    · simp
    · simp; ring

theorem Phi_def (z : ℤ) (α : RealZRing z) : Phi z α = ⟨α.re, -α.im⟩ := by rfl
@[simp, grind =] theorem re_Phi (z : ℤ) (α : RealZRing z) : (Phi z α).re = α.re := by rfl
@[simp, grind =] theorem im_Phi (z : ℤ) (α : RealZRing z) : (Phi z α).im = -α.im := by rfl
theorem Phi_symm_apply (z : ℤ) (α : RealZRing (-z)) : (Phi z).symm α = ⟨α.re, -α.im⟩ := by rfl
@[simp, grind =] theorem re_Phi_symm (z : ℤ) (α : RealZRing (-z)) :
    ((Phi z).symm α).re = α.re := by rfl
@[simp, grind =] theorem im_Phi_symm (z : ℤ) (α : RealZRing (-z)) :
    ((Phi z).symm α).im = -α.im := by rfl

@[simp, grind =] theorem Phi_omega (z : ℤ) : Phi z ω = -ω := by ext <;> simp

@[simp, grind =] theorem Phi_star (z : ℤ) (α : RealZRing z) : Phi z (star α) = star (Phi z α) := by
  ext
  · simp [Int.cast_neg]
  · simp

@[simp, grind =] theorem norm_Phi (z : ℤ) (α : RealZRing z) : (Phi z α).norm = α.norm := by
  rw [realZRing_norm_eq, realZRing_norm_eq, re_Phi, im_Phi, Int.cast_neg]; ring

@[simp, grind =] theorem norm_Phi_symm (z : ℤ) (α : RealZRing (-z)) :
    ((Phi z).symm α).norm = α.norm := by
  simpa using (norm_Phi z ((Phi z).symm α)).symm

@[simp, grind =] theorem Phi_toRealZRing (z : ℤ) (α : ZRing z) :
    Phi z (toRealZRing z α) = toRealZRing (-z) (phi z α) := by ext <;> simp

@[grind =] theorem mem_range_toRealZRing_Phi_iff {z : ℤ} {α : RealZRing z} :
    Phi z α ∈ Set.range (toRealZRing (-z)) ↔ α ∈ Set.range (toRealZRing z) := by
  constructor
  · rintro ⟨β, hβ⟩
    refine ⟨(phi z).symm β, (Phi z).injective ?_⟩
    rw [Phi_toRealZRing, RingEquiv.apply_symm_apply, hβ]
  · rintro ⟨β, rfl⟩
    exact ⟨phi z β, (Phi_toRealZRing z β).symm⟩

/-- Mirror conjugate $\widetilde{\alpha} = (\mathrm{Im}(\alpha), \mathrm{Re}(\alpha))$ on
`RealZRing z`. -/
def realMirrorConj {z : ℤ} (α : RealZRing z) : RealZRing z := ⟨α.im, α.re⟩

theorem realMirrorConj_def {z : ℤ} (α : RealZRing z) : realMirrorConj α = ⟨α.im, α.re⟩ := by rfl
@[simp, grind =] theorem re_realMirrorConj {z : ℤ} (α : RealZRing z) :
    (realMirrorConj α).re = α.im := by rfl
@[simp, grind =] theorem im_realMirrorConj {z : ℤ} (α : RealZRing z) :
    (realMirrorConj α).im = α.re := by rfl

@[simp, grind =] theorem realMirrorConj_realMirrorConj {z : ℤ} (α : RealZRing z) :
    realMirrorConj (realMirrorConj α) = α := QuadraticAlgebra.ext (by simp) (by simp)

@[simp, grind =] theorem norm_realMirrorConj {z : ℤ} (α : RealZRing z) :
    (realMirrorConj α).norm = α.norm := by
  rw [realZRing_norm_eq, realZRing_norm_eq, re_realMirrorConj, im_realMirrorConj]; ring

theorem realMirrorConj_eq_omega_mul_star {z : ℤ} (α : RealZRing z) :
    realMirrorConj α = (ω : RealZRing z) * star α := by
  ext <;> simp

@[simp, grind =] theorem realMirrorConj_toRealZRing (z : ℤ) (α : ZRing z) :
    realMirrorConj (toRealZRing z α) = toRealZRing z (mirrorConj α) := by rfl

/-- Oriented parallelogram area $\langle \alpha, \beta \rangle = a_1 b_2 - a_2 b_1$ on
`RealZRing z`. -/
def realOrientedArea {z : ℤ} (α β : RealZRing z) : ℝ := α.re * β.im - α.im * β.re

theorem realOrientedArea_def {z : ℤ} (α β : RealZRing z) :
    realOrientedArea α β = α.re * β.im - α.im * β.re := by rfl

@[simp] theorem realOrientedArea_self {z : ℤ} (α : RealZRing z) : realOrientedArea α α = 0 := by
  rw [realOrientedArea_def]; ring

theorem realOrientedArea_swap {z : ℤ} (α β : RealZRing z) :
    realOrientedArea β α = -realOrientedArea α β := by
  rw [realOrientedArea_def, realOrientedArea_def]; ring

@[simp] theorem realOrientedArea_zero_left {z : ℤ} (β : RealZRing z) :
    realOrientedArea 0 β = 0 := by simp [realOrientedArea_def]

@[simp] theorem realOrientedArea_zero_right {z : ℤ} (α : RealZRing z) :
    realOrientedArea α 0 = 0 := by simp [realOrientedArea_def]

@[simp] theorem realOrientedArea_add_left {z : ℤ} (α₁ α₂ β : RealZRing z) :
    realOrientedArea (α₁ + α₂) β = realOrientedArea α₁ β + realOrientedArea α₂ β := by
  simp only [realOrientedArea_def, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]; ring

@[simp] theorem realOrientedArea_add_right {z : ℤ} (α β₁ β₂ : RealZRing z) :
    realOrientedArea α (β₁ + β₂) = realOrientedArea α β₁ + realOrientedArea α β₂ := by
  simp only [realOrientedArea_def, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]; ring

@[simp] theorem realOrientedArea_neg_left {z : ℤ} (α β : RealZRing z) :
    realOrientedArea (-α) β = -realOrientedArea α β := by
  simp only [realOrientedArea_def, QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg]; ring

@[simp] theorem realOrientedArea_neg_right {z : ℤ} (α β : RealZRing z) :
    realOrientedArea α (-β) = -realOrientedArea α β := by
  simp only [realOrientedArea_def, QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg]; ring

@[simp] theorem realOrientedArea_smul_left {z : ℤ} (c : ℝ) (α β : RealZRing z) :
    realOrientedArea (c • α) β = c * realOrientedArea α β := by
  simp only [realOrientedArea_def, QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, smul_eq_mul]
  ring

@[simp] theorem realOrientedArea_smul_right {z : ℤ} (c : ℝ) (α β : RealZRing z) :
    realOrientedArea α (c • β) = c * realOrientedArea α β := by
  simp only [realOrientedArea_def, QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, smul_eq_mul]
  ring

@[simp, grind =] theorem realOrientedArea_Phi {z : ℤ} (α β : RealZRing z) :
    realOrientedArea (Phi z α) (Phi z β) = -realOrientedArea α β := by
  simp only [realOrientedArea_def, re_Phi, im_Phi]; ring

@[simp, grind =] theorem realOrientedArea_toRealZRing (z : ℤ) (α β : ZRing z) :
    realOrientedArea (toRealZRing z α) (toRealZRing z β) = (orientedArea α β : ℝ) := by
  simp [realOrientedArea_def, orientedArea_def]

/-- `realOrientedArea` identities for `realMirrorConj` and `star` on `RealZRing z`. -/
theorem realOrientedArea_identities {z : ℤ} (α β : RealZRing z) :
    realOrientedArea α (realMirrorConj (star α)) = α.norm ∧
    realOrientedArea (star (realMirrorConj α)) α = α.norm ∧
    realOrientedArea (realMirrorConj β) (realMirrorConj α) = realOrientedArea α β ∧
    realOrientedArea (star β) (star α) = realOrientedArea α β := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [realOrientedArea_def, realZRing_norm_eq, re_realMirrorConj, im_realMirrorConj,
      QuadraticAlgebra.re_star, QuadraticAlgebra.im_star] <;> ring

/-! ### Section 4.1 (cont.): Diophantine solutions, level sets, branches, and separation -/

/-- Solution predicate $\mathrm{N}(\alpha) = M$ for $x^2 + zxy + y^2 = M$ in `ZRing z`. -/
def IsDiophantineSolution (z M : ℤ) (α : ZRing z) : Prop := α.norm = M

@[simp, grind =] theorem isDiophantineSolution_iff {z M : ℤ} {α : ZRing z} :
    IsDiophantineSolution z M α ↔ α.norm = M := by rfl

/-- Nonnegative-quadrant solution predicate for $x^2 + zxy + y^2 = M$ in `ZRing z`. -/
def IsPosSolution (z M : ℤ) (α : ZRing z) : Prop := α.norm = M ∧ 0 ≤ α.re ∧ 0 ≤ α.im

@[simp, grind =] theorem isPosSolution_iff {z M : ℤ} {α : ZRing z} :
    IsPosSolution z M α ↔ α.norm = M ∧ 0 ≤ α.re ∧ 0 ≤ α.im := by rfl

/-- Primitive solution predicate (`IsCoprime α.re α.im`) for $x^2 + zxy + y^2 = M$. -/
def IsPrimSolution (z M : ℤ) (α : ZRing z) : Prop := α.norm = M ∧ IsCoprime α.re α.im

@[simp, grind =] theorem isPrimSolution_iff {z M : ℤ} {α : ZRing z} :
    IsPrimSolution z M α ↔ α.norm = M ∧ IsCoprime α.re α.im := by rfl

/-- Positive primitive solution predicate for $x^2 + zxy + y^2 = M$ in `ZRing z`. -/
def IsPosPrimSolution (z M : ℤ) (α : ZRing z) : Prop :=
  α.norm = M ∧ 0 ≤ α.re ∧ 0 ≤ α.im ∧ IsCoprime α.re α.im

@[simp, grind =] theorem isPosPrimSolution_iff {z M : ℤ} {α : ZRing z} :
    IsPosPrimSolution z M α ↔ α.norm = M ∧ 0 ≤ α.re ∧ 0 ≤ α.im ∧ IsCoprime α.re α.im := by rfl

/-- Solvability predicate: $M$ is represented by $x^2 + zxy + y^2$ over $\mathbb{Z}$. -/
def IsRepresented (z M : ℤ) : Prop := ∃ α : ZRing z, α.norm = M

@[simp, grind =] theorem isRepresented_iff {z M : ℤ} :
    IsRepresented z M ↔ ∃ α : ZRing z, α.norm = M := by rfl

/-- Unordered coordinate pair $\{\mathrm{Re}(\alpha), \mathrm{Im}(\alpha)\} \in \mathrm{Sym}^2
\mathbb{Z}$. -/
def solPair {z : ℤ} (α : ZRing z) : Sym2 ℤ := s(α.re, α.im)

theorem solPair_def {z : ℤ} (α : ZRing z) : solPair α = s(α.re, α.im) := by rfl

@[simp, grind =] theorem solPair_mirrorConj {z : ℤ} (α : ZRing z) :
    solPair (mirrorConj α) = solPair α := by
  rw [solPair_def, solPair_def, re_mirrorConj, im_mirrorConj, Sym2.eq_swap]

/-- Two elements yield the same `solPair` iff they are equal or mirror conjugates. -/
theorem solPair_eq_iff {z : ℤ} {α β : ZRing z} :
    solPair α = solPair β ↔ β = α ∨ β = mirrorConj α := by
  rw [solPair_def, solPair_def, Sym2.eq_iff, QuadraticAlgebra.ext_iff, QuadraticAlgebra.ext_iff,
    re_mirrorConj, im_mirrorConj]
  tauto

/-- Set of unordered positive solution pairs $\{x, y\}$ to $x^2 + zxy + y^2 = M$. -/
def posSolPairs (z M : ℤ) : Set (Sym2 ℤ) :=
  {p | ∃ α : ZRing z, IsPosSolution z M α ∧ solPair α = p}

@[simp, grind =] theorem mem_posSolPairs_iff {z M : ℤ} {p : Sym2 ℤ} :
    p ∈ posSolPairs z M ↔ ∃ α : ZRing z, IsPosSolution z M α ∧ solPair α = p := by rfl

/-- Set of unordered positive primitive solution pairs $\{x, y\}$ to $x^2 + zxy + y^2 = M$. -/
def posPrimSolPairs (z M : ℤ) : Set (Sym2 ℤ) :=
  {p | ∃ α : ZRing z, IsPosPrimSolution z M α ∧ solPair α = p}

@[simp, grind =] theorem mem_posPrimSolPairs_iff {z M : ℤ} {p : Sym2 ℤ} :
    p ∈ posPrimSolPairs z M ↔ ∃ α : ZRing z, IsPosPrimSolution z M α ∧ solPair α = p := by rfl

theorem posPrimSolPairs_subset_posSolPairs (z M : ℤ) :
    posPrimSolPairs z M ⊆ posSolPairs z M := by
  rintro _ ⟨α, hα, rfl⟩
  rw [isPosPrimSolution_iff] at hα
  exact mem_posSolPairs_iff.mpr ⟨α, isPosSolution_iff.mpr ⟨hα.1, hα.2.1, hα.2.2.1⟩, rfl⟩

/-- For $z \ge 0$ and $M \ge 0$, `posSolPairs z M` is finite. -/
theorem finite_posSolPairs {z M : ℤ} (hz : 0 ≤ z) (hM : 0 ≤ M) :
    (posSolPairs z M).Finite := by
  refine ((Set.finite_Icc 0 M).prod (Set.finite_Icc 0 M) |>.image
    (fun p : ℤ × ℤ ↦ s(p.1, p.2))).subset ?_
  intro p hp
  obtain ⟨α, hα, rfl⟩ := mem_posSolPairs_iff.mp hp
  obtain ⟨hnorm, hre, him⟩ := isPosSolution_iff.mp hα
  rw [zRing_norm_eq] at hnorm
  have hmid : 0 ≤ z * α.re * α.im := mul_nonneg (mul_nonneg hz hre) him
  have hre_le : α.re ≤ M := by nlinarith [sq_nonneg α.im, sq_nonneg (α.re - 1)]
  have him_le : α.im ≤ M := by nlinarith [sq_nonneg α.re, sq_nonneg (α.im - 1)]
  exact ⟨(α.re, α.im), ⟨⟨hre, hre_le⟩, ⟨him, him_le⟩⟩, solPair_def α⟩

/-- For $z \ge 0$ and $M \ge 0$, `posPrimSolPairs z M` is finite. -/
theorem finite_posPrimSolPairs {z M : ℤ} (hz : 0 ≤ z) (hM : 0 ≤ M) :
    (posPrimSolPairs z M).Finite :=
  (finite_posSolPairs hz hM).subset (posPrimSolPairs_subset_posSolPairs z M)

/-- The $M$-level set $S_M = \{\alpha \in \mathbb{R}[i_z] \mid \mathrm{N}(\alpha) = M\}$. -/
def levelSet (z M : ℤ) : Set (RealZRing z) := {α : RealZRing z | α.norm = (M : ℝ)}

theorem levelSet_def (z M : ℤ) : levelSet z M = {α : RealZRing z | α.norm = (M : ℝ)} := by rfl

@[simp, grind =] theorem mem_levelSet_iff {z M : ℤ} {α : RealZRing z} :
    α ∈ levelSet z M ↔ α.norm = (M : ℝ) := by rfl

@[grind =] theorem neg_mem_levelSet_iff {z M : ℤ} {α : RealZRing z} :
    -α ∈ levelSet z M ↔ α ∈ levelSet z M := by simp [mem_levelSet_iff]

@[grind =] theorem star_mem_levelSet_iff {z M : ℤ} {α : RealZRing z} :
    star α ∈ levelSet z M ↔ α ∈ levelSet z M := by simp [mem_levelSet_iff]

@[grind =] theorem realMirrorConj_mem_levelSet_iff {z M : ℤ} {α : RealZRing z} :
    realMirrorConj α ∈ levelSet z M ↔ α ∈ levelSet z M := by simp [mem_levelSet_iff]

@[grind =] theorem toRealZRing_mem_levelSet_iff {z M : ℤ} {α : ZRing z} :
    toRealZRing z α ∈ levelSet z M ↔ α.norm = M := by
  rw [mem_levelSet_iff, norm_toRealZRing, Int.cast_inj]

@[simp] theorem Phi_image_levelSet (z M : ℤ) : Phi z '' levelSet z M = levelSet (-z) M := by
  ext β
  exact ⟨by rintro ⟨α, hα, rfl⟩; simpa using hα,
    fun hβ ↦ ⟨(Phi z).symm β, by simpa using hβ, (Phi z).apply_symm_apply β⟩⟩

theorem neg_image_levelSet (z M : ℤ) : (- ·) '' levelSet z M = levelSet z M := by
  ext α
  exact ⟨fun ⟨β, hβ, h⟩ ↦ h ▸ neg_mem_levelSet_iff.mpr hβ,
    fun hα ↦ ⟨-α, neg_mem_levelSet_iff.mpr hα, neg_neg α⟩⟩

/-- Path-connected component of $\alpha$ inside `levelSet z M` via `toPlane z`. -/
def branchOf (z M : ℤ) (α : RealZRing z) : Set (RealZRing z) :=
  toPlane z ⁻¹' pathComponentIn (toPlane z '' levelSet z M) (toPlane z α)

theorem branchOf_def (z M : ℤ) (α : RealZRing z) :
    branchOf z M α =
      toPlane z ⁻¹' pathComponentIn (toPlane z '' levelSet z M) (toPlane z α) := by rfl

theorem mem_branchOf_iff {z M : ℤ} {α β : RealZRing z} :
    β ∈ branchOf z M α ↔ JoinedIn (toPlane z '' levelSet z M) (toPlane z α) (toPlane z β) := by
  rfl

@[simp] theorem toPlane_image_branchOf (z M : ℤ) (α : RealZRing z) :
    toPlane z '' branchOf z M α = pathComponentIn (toPlane z '' levelSet z M) (toPlane z α) := by
  rw [branchOf_def, (toPlane z).image_preimage]

theorem mem_branchOf_self {z M : ℤ} {α : RealZRing z} (hα : α ∈ levelSet z M) :
    α ∈ branchOf z M α :=
  mem_pathComponentIn_self ⟨α, hα, rfl⟩

theorem branchOf_subset_levelSet (z M : ℤ) (α : RealZRing z) :
    branchOf z M α ⊆ levelSet z M := by
  intro β hβ
  obtain ⟨γ, hγ, hplane⟩ := pathComponentIn_subset hβ
  exact (toPlane z).injective hplane ▸ hγ

theorem branchOf_eq_of_mem {z M : ℤ} {α β : RealZRing z} (h : β ∈ branchOf z M α) :
    branchOf z M β = branchOf z M α := by
  rw [branchOf_def, branchOf_def, pathComponentIn_congr h]

/-- A subset $B \subseteq \mathbb{R}[i_z]$ is a branch of `levelSet z M` if $B =
\mathrm{branchOf}\,z\,M\,\alpha$ for some $\alpha \in S_M$. -/
def IsBranch (z M : ℤ) (B : Set (RealZRing z)) : Prop :=
  ∃ α ∈ levelSet z M, B = branchOf z M α

@[simp, grind =] theorem isBranch_iff {z M : ℤ} {B : Set (RealZRing z)} :
    IsBranch z M B ↔ ∃ α ∈ levelSet z M, B = branchOf z M α := by rfl

theorem isBranch_branchOf {z M : ℤ} {α : RealZRing z} (hα : α ∈ levelSet z M) :
    IsBranch z M (branchOf z M α) := ⟨α, hα, rfl⟩

theorem IsBranch.subset_levelSet {z M : ℤ} {B : Set (RealZRing z)} (hB : IsBranch z M B) :
    B ⊆ levelSet z M := by
  obtain ⟨α, _, rfl⟩ := isBranch_iff.mp hB
  exact branchOf_subset_levelSet z M α

theorem IsBranch.nonempty {z M : ℤ} {B : Set (RealZRing z)} (hB : IsBranch z M B) :
    B.Nonempty := by
  obtain ⟨α, hα, rfl⟩ := isBranch_iff.mp hB
  exact ⟨α, mem_branchOf_self hα⟩

theorem IsBranch.isPathConnected_toPlane_image {z M : ℤ} {B : Set (RealZRing z)}
    (hB : IsBranch z M B) : IsPathConnected (toPlane z '' B) := by
  obtain ⟨α, hα, rfl⟩ := isBranch_iff.mp hB
  rw [toPlane_image_branchOf]
  exact isPathConnected_pathComponentIn ⟨α, hα, rfl⟩

theorem IsBranch.eq_branchOf_of_mem {z M : ℤ} {B : Set (RealZRing z)} (hB : IsBranch z M B)
    {β : RealZRing z} (hβ : β ∈ B) : B = branchOf z M β := by
  obtain ⟨_, _, rfl⟩ := isBranch_iff.mp hB
  exact (branchOf_eq_of_mem hβ).symm

theorem IsBranch.eq_or_disjoint {z M : ℤ} {B₁ B₂ : Set (RealZRing z)}
    (h₁ : IsBranch z M B₁) (h₂ : IsBranch z M B₂) : B₁ = B₂ ∨ Disjoint B₁ B₂ := by
  by_cases h : (B₁ ∩ B₂).Nonempty
  · obtain ⟨β, hβ₁, hβ₂⟩ := h
    exact Or.inl ((h₁.eq_branchOf_of_mem hβ₁).trans (h₂.eq_branchOf_of_mem hβ₂).symm)
  · exact Or.inr (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp h))

/-- General transport of `branchOf` along a bijection whose plane coordinate map and inverse are
continuous and preserve `levelSet`. -/
theorem equiv_image_branchOf {z₁ z₂ M : ℤ} (e : RealZRing z₁ ≃ RealZRing z₂)
    {g g' : ℝ × ℝ → ℝ × ℝ} (hg : Continuous g) (hg' : Continuous g')
    (he : ∀ α, toPlane z₂ (e α) = g (toPlane z₁ α))
    (hesym : ∀ β, toPlane z₁ (e.symm β) = g' (toPlane z₂ β))
    (hL : e '' levelSet z₁ M = levelSet z₂ M) (α : RealZRing z₁) :
    e '' branchOf z₁ M α = branchOf z₂ M (e α) := by
  have hgL : g '' (toPlane z₁ '' levelSet z₁ M) = toPlane z₂ '' levelSet z₂ M := by
    rw [← Set.image_comp, show g ∘ toPlane z₁ = toPlane z₂ ∘ e from funext fun x ↦ (he x).symm,
      Set.image_comp, hL]
  have hg'L : g' '' (toPlane z₂ '' levelSet z₂ M) = toPlane z₁ '' levelSet z₁ M := by
    rw [← Set.image_comp,
      show g' ∘ toPlane z₂ = toPlane z₁ ∘ e.symm from funext fun x ↦ (hesym x).symm,
      Set.image_comp, ← hL, e.symm_image_image]
  ext β
  simp only [Set.mem_image, mem_branchOf_iff]
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    have hmap := JoinedIn.map hγ hg.continuousOn
    rwa [hgL, ← he α, ← he γ] at hmap
  · intro hβ
    refine ⟨e.symm β, ?_, e.apply_symm_apply β⟩
    have hmap := JoinedIn.map hβ hg'.continuousOn
    rwa [hg'L, ← hesym (e α), e.symm_apply_apply, ← hesym β] at hmap

@[simp] theorem Phi_image_branchOf (z M : ℤ) (α : RealZRing z) :
    Phi z '' branchOf z M α = branchOf (-z) M (Phi z α) :=
  equiv_image_branchOf (Phi z).toEquiv (g := fun p ↦ (p.1, -p.2)) (g' := fun p ↦ (p.1, -p.2))
    (by fun_prop) (by fun_prop) (fun α ↦ by ext <;> simp) (fun β ↦ by ext <;> simp)
    (Phi_image_levelSet z M) α

theorem IsBranch.Phi_image {z M : ℤ} {B : Set (RealZRing z)} (hB : IsBranch z M B) :
    IsBranch (-z) M (Phi z '' B) := by
  obtain ⟨α, hα, rfl⟩ := isBranch_iff.mp hB
  rw [Phi_image_branchOf]
  exact isBranch_branchOf (by simpa using hα)

theorem neg_image_branchOf (z M : ℤ) (α : RealZRing z) :
    (- ·) '' branchOf z M α = branchOf z M (-α) :=
  equiv_image_branchOf (Equiv.neg (RealZRing z)) (g := fun p ↦ -p) (g' := fun p ↦ -p)
    (by fun_prop) (by fun_prop) (fun α ↦ by simp) (fun β ↦ by simp)
    (neg_image_levelSet z M) α

theorem IsBranch.neg_image {z M : ℤ} {B : Set (RealZRing z)} (hB : IsBranch z M B) :
    IsBranch z M ((- ·) '' B) := by
  obtain ⟨α, hα, rfl⟩ := isBranch_iff.mp hB
  rw [neg_image_branchOf]
  exact isBranch_branchOf (neg_mem_levelSet_iff.mpr hα)

/-- Lower bound $(|\mathrm{Re}(\alpha)| - |\mathrm{Im}(\alpha)|)^2 \le \mathrm{N}(\alpha)$ for
$|z| \le 2$. -/
theorem sq_abs_sub_le_norm_realZRing {z : ℤ} (hz : |z| ≤ 2) (α : RealZRing z) :
    (|α.re| - |α.im|) ^ 2 ≤ α.norm := by
  obtain ⟨hz1, hz2⟩ := abs_le.mp hz
  have hz1' : (-2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz1
  have hz2' : (z : ℝ) ≤ 2 := by exact_mod_cast hz2
  rw [realZRing_norm_eq]
  have habs : -|α.re * α.im| ≤ α.re * α.im ∧ α.re * α.im ≤ |α.re * α.im| := abs_le.mp le_rfl
  rw [abs_mul] at habs
  nlinarith [sq_abs α.re, sq_abs α.im]

/-- For $|z| \le 2$ and $M < 0$, $S_M = \emptyset$ and $x^2 + zxy + y^2 = M$ is unsolvable. -/
theorem ex_non_neg_sol {z M : ℤ} (hz : |z| ≤ 2) (hM : M < 0) :
    levelSet z M = ∅ ∧ ¬ IsRepresented z M := by
  have hempty : levelSet z M = ∅ := by
    ext α
    simp only [mem_levelSet_iff, Set.mem_empty_iff_false, iff_false]
    intro hnorm
    have hnonneg : (0 : ℝ) ≤ α.norm := (sq_nonneg _).trans (sq_abs_sub_le_norm_realZRing hz α)
    have hMneg : (M : ℝ) < 0 := by exact_mod_cast hM
    linarith
  refine ⟨hempty, ?_⟩
  intro hrep
  obtain ⟨α, hα⟩ := isRepresented_iff.mp hrep
  have hmem : toRealZRing z α ∈ levelSet z M := toRealZRing_mem_levelSet_iff.mpr hα
  rw [hempty] at hmem
  exact hmem

/-- Sample lattice points $-1 + 4 \omega, \omega, 1, 4 - \omega \in S_1 \subset \mathbb{R}[i_4]$. -/
theorem ex_level_set :
    (-1 + 4 * (ω : RealZRing 4)) ∈ levelSet 4 1 ∧
    (ω : RealZRing 4) ∈ levelSet 4 1 ∧
    (1 : RealZRing 4) ∈ levelSet 4 1 ∧
    (4 - (ω : RealZRing 4)) ∈ levelSet 4 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mem_levelSet_iff, realZRing_norm_eq]; simp; norm_num
  · rw [mem_levelSet_iff, realZRing_norm_eq]; simp
  · rw [mem_levelSet_iff, realZRing_norm_eq]; simp
  · rw [mem_levelSet_iff, realZRing_norm_eq]; simp; norm_num

/-- Powers, multiplicative orders, and complete unit list for `ZRing 1` and `ZRing (-1)`. -/
theorem ex_unit_ellipse :
    (ω : ZRing 1) ^ 0 = 1 ∧ (ω : ZRing 1) ^ 1 = ω ∧ (ω : ZRing 1) ^ 2 = ω - 1 ∧
    (ω : ZRing 1) ^ 3 = -1 ∧ (ω : ZRing 1) ^ 4 = -ω ∧ (ω : ZRing 1) ^ 5 = 1 - ω ∧
    (ω : ZRing 1) ^ 6 = 1 ∧ orderOf (ω : ZRing 1) = 6 ∧
    (ω : ZRing (-1)) ^ 3 = 1 ∧ orderOf (ω : ZRing (-1)) = 3 ∧
    orderOf (-(ω : ZRing (-1))) = 6 ∧
    {u : ZRing 1 | IsUnit u} = {1, ω, ω - 1, -1, -ω, 1 - ω} := by
  refine ⟨rfl, pow_one _, by decide, by decide, by decide, by decide, by decide, ?_,
    by decide, ?_, ?_, ?_⟩
  · rw [orderOf_eq_iff (by norm_num : 0 < 6)]
    exact ⟨by decide, fun m hm6 hm0 ↦ by interval_cases m <;> decide⟩
  · rw [orderOf_eq_iff (by norm_num : 0 < 3)]
    exact ⟨by decide, fun m hm3 hm0 ↦ by interval_cases m <;> decide⟩
  · rw [orderOf_eq_iff (by norm_num : 0 < 6)]
    exact ⟨by decide, fun m hm6 hm0 ↦ by interval_cases m <;> decide⟩
  · ext u
    simp only [Set.mem_ofPred_eq, isUnit_zRing_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hu
      rw [zRing_norm_eq] at hu
      have h4 : (2 * u.re + u.im) ^ 2 + 3 * u.im ^ 2 =
          4 * (u.re ^ 2 + 1 * u.re * u.im + u.im ^ 2) := by ring
      have hnonneg : 0 ≤ (2 * u.re + u.im) ^ 2 := sq_nonneg _
      have him_nonneg : 0 ≤ u.im ^ 2 := sq_nonneg _
      rcases hu with h1 | hm1
      · have him_lo : -1 ≤ u.im := by nlinarith
        have him_hi : u.im ≤ 1 := by nlinarith
        interval_cases him : u.im
        · have hfac : u.re * (u.re - 1) = 0 := by linear_combination h1
          rcases mul_eq_zero.mp hfac with h0 | h1'
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (QuadraticAlgebra.ext h0 him)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (QuadraticAlgebra.ext (by simp; omega) him)))))
        · rcases sq_eq_one_iff.mp (by linear_combination h1 : u.re ^ 2 = 1) with hre | hre
          · exact Or.inl (QuadraticAlgebra.ext hre him)
          · exact Or.inr (Or.inr (Or.inr (Or.inl (QuadraticAlgebra.ext hre him))))
        · have hfac : u.re * (u.re + 1) = 0 := by linear_combination h1
          rcases mul_eq_zero.mp hfac with h0 | h1'
          · exact Or.inr (Or.inl (QuadraticAlgebra.ext h0 him))
          · exact Or.inr (Or.inr (Or.inl (QuadraticAlgebra.ext (by simp; omega) him)))
      · exfalso; nlinarith
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide

/-- Two elements on a nonzero level set $S_M$ ($M \ne 0$) with zero oriented area satisfy
$\beta \in \{-\alpha, \alpha\}$. -/
theorem lem_orient_prod_zero {z M : ℤ} (hM : M ≠ 0) {α β : RealZRing z}
    (hα : α ∈ levelSet z M) (hβ : β ∈ levelSet z M)
    (harea : realOrientedArea α β = 0) :
    β = -α ∨ β = α := by
  have hM' : (M : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hM
  rw [mem_levelSet_iff] at hα hβ
  rw [realOrientedArea_def] at harea
  have hcol : ∃ t : ℝ, β = t • α := by
    by_cases hre : α.re = 0
    · have him : α.im ≠ 0 := by
        intro him
        have hzero : α = 0 := by ext <;> simp [hre, him]
        rw [hzero, QuadraticAlgebra.norm_zero] at hα
        exact hM' hα.symm
      have hβre : β.re = 0 := by
        rw [hre, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at harea
        exact harea.resolve_left him
      exact ⟨β.im / α.im, QuadraticAlgebra.ext (by simp [hre, hβre])
        (by simp [div_mul_cancel₀ _ him])⟩
    · refine ⟨β.re / α.re, QuadraticAlgebra.ext (by simp [div_mul_cancel₀ _ hre]) ?_⟩
      simp only [QuadraticAlgebra.im_smul, smul_eq_mul]
      apply mul_left_cancel₀ hre
      calc
        α.re * β.im = α.im * β.re := sub_eq_zero.mp harea
        _ = α.im * (α.re * (β.re / α.re)) := by rw [mul_div_cancel₀ _ hre]
        _ = α.re * (β.re / α.re * α.im) := by ring
  obtain ⟨t, rfl⟩ := hcol
  rw [QuadraticAlgebra.norm_smul, smul_eq_mul, hα] at hβ
  have ht2 : t ^ 2 = 1 :=
    mul_right_cancel₀ hM' (by linear_combination hβ : t ^ 2 * (M : ℝ) = 1 * (M : ℝ))
  rcases sq_eq_one_iff.mp ht2 with rfl | rfl
  · exact Or.inr (one_smul ℝ α)
  · exact Or.inl (neg_one_smul ℝ α)

/-- Line through the origin $l_{c_1, c_2} = \{\beta \in \mathbb{R}[i_z] \mid
c_1 \mathrm{Re}(\beta) + c_2 \mathrm{Im}(\beta) = 0\}$. -/
def origLine (z c₁ c₂ : ℤ) : Set (RealZRing z) :=
  {β : RealZRing z | (c₁ : ℝ) * β.re + (c₂ : ℝ) * β.im = 0}

theorem origLine_def (z c₁ c₂ : ℤ) :
    origLine z c₁ c₂ = {β : RealZRing z | (c₁ : ℝ) * β.re + (c₂ : ℝ) * β.im = 0} := by rfl

@[simp, grind =] theorem mem_origLine_iff {z c₁ c₂ : ℤ} {β : RealZRing z} :
    β ∈ origLine z c₁ c₂ ↔ (c₁ : ℝ) * β.re + (c₂ : ℝ) * β.im = 0 := by rfl

@[grind =] theorem neg_mem_origLine_iff {z c₁ c₂ : ℤ} {β : RealZRing z} :
    -β ∈ origLine z c₁ c₂ ↔ β ∈ origLine z c₁ c₂ := by
  simp only [mem_origLine_iff, QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Point $\alpha \in \mathbb{R}[i_z]$ lies strictly above $l_{c_1, c_2}$. -/
def LiesAbove {z : ℤ} (c₁ c₂ : ℤ) (α : RealZRing z) : Prop :=
  0 < (c₁ : ℝ) * α.re + (c₂ : ℝ) * α.im

@[simp, grind =] theorem liesAbove_iff {z : ℤ} {c₁ c₂ : ℤ} {α : RealZRing z} :
    LiesAbove c₁ c₂ α ↔ 0 < (c₁ : ℝ) * α.re + (c₂ : ℝ) * α.im := by rfl

/-- Point $\alpha \in \mathbb{R}[i_z]$ lies strictly below $l_{c_1, c_2}$. -/
def LiesBelow {z : ℤ} (c₁ c₂ : ℤ) (α : RealZRing z) : Prop :=
  (c₁ : ℝ) * α.re + (c₂ : ℝ) * α.im < 0

@[simp, grind =] theorem liesBelow_iff {z : ℤ} {c₁ c₂ : ℤ} {α : RealZRing z} :
    LiesBelow c₁ c₂ α ↔ (c₁ : ℝ) * α.re + (c₂ : ℝ) * α.im < 0 := by rfl

/-- Point $\alpha \in \mathbb{R}[i_z]$ lies on $l_{c_1, c_2}$. -/
def LiesOn {z : ℤ} (c₁ c₂ : ℤ) (α : RealZRing z) : Prop := α ∈ origLine z c₁ c₂

@[simp, grind =] theorem liesOn_iff {z : ℤ} {c₁ c₂ : ℤ} {α : RealZRing z} :
    LiesOn c₁ c₂ α ↔ (c₁ : ℝ) * α.re + (c₂ : ℝ) * α.im = 0 := by rfl

theorem liesAbove_neg_iff {z : ℤ} {c₁ c₂ : ℤ} {α : RealZRing z} :
    LiesAbove c₁ c₂ (-α) ↔ LiesBelow c₁ c₂ α := by
  simp only [liesAbove_iff, liesBelow_iff, QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

theorem liesBelow_neg_iff {z : ℤ} {c₁ c₂ : ℤ} {α : RealZRing z} :
    LiesBelow c₁ c₂ (-α) ↔ LiesAbove c₁ c₂ α := by
  simp only [liesAbove_iff, liesBelow_iff, QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Line $l_{c_1, c_2}$ separates `levelSet z M` if it misses $S_M$ and $S_M$ meets both open
half-planes. -/
def SeparatesLevelSet (z M c₁ c₂ : ℤ) : Prop :=
  origLine z c₁ c₂ ∩ levelSet z M = ∅ ∧
  (∃ γ₁ ∈ levelSet z M, LiesAbove c₁ c₂ γ₁) ∧
  (∃ γ₂ ∈ levelSet z M, LiesBelow c₁ c₂ γ₂)

@[simp, grind =] theorem separatesLevelSet_iff {z M c₁ c₂ : ℤ} :
    SeparatesLevelSet z M c₁ c₂ ↔
      origLine z c₁ c₂ ∩ levelSet z M = ∅ ∧
      (∃ γ₁ ∈ levelSet z M, LiesAbove c₁ c₂ γ₁) ∧
      (∃ γ₂ ∈ levelSet z M, LiesBelow c₁ c₂ γ₂) := by rfl

/-- Any nonzero line through the origin intersects a nonzero level set $S_M$ ($M \ne 0$) either in
$\emptyset$ or in an antipodal pair $\{\gamma, -\gamma\}$ of cardinality $2$. -/
theorem lem_at_most_two_solutions {z M c₁ c₂ : ℤ} (hM : M ≠ 0) (hc : c₁ ≠ 0 ∨ c₂ ≠ 0) :
    (origLine z c₁ c₂ ∩ levelSet z M = ∅ ∨
      ((origLine z c₁ c₂ ∩ levelSet z M).Finite ∧
        (origLine z c₁ c₂ ∩ levelSet z M).ncard = 2)) ∧
    (∀ γ₁ ∈ origLine z c₁ c₂ ∩ levelSet z M,
      ∀ γ₂ ∈ origLine z c₁ c₂ ∩ levelSet z M, γ₁ ≠ γ₂ → γ₁ = -γ₂) := by
  have hanti : ∀ γ₁ ∈ origLine z c₁ c₂ ∩ levelSet z M,
      ∀ γ₂ ∈ origLine z c₁ c₂ ∩ levelSet z M, γ₂ = -γ₁ ∨ γ₂ = γ₁ := by
    rintro γ₁ ⟨h1L, h1M⟩ γ₂ ⟨h2L, h2M⟩
    rw [mem_origLine_iff] at h1L h2L
    have harea : realOrientedArea γ₁ γ₂ = 0 := by
      rw [realOrientedArea_def]
      rcases hc with h1 | h2
      · apply mul_left_cancel₀ (Int.cast_ne_zero.mpr h1 : (c₁ : ℝ) ≠ 0)
        linear_combination γ₂.im * h1L - γ₁.im * h2L
      · apply mul_left_cancel₀ (Int.cast_ne_zero.mpr h2 : (c₂ : ℝ) ≠ 0)
        linear_combination γ₁.re * h2L - γ₂.re * h1L
    exact lem_orient_prod_zero hM h1M h2M harea
  refine ⟨?_, fun γ₁ h₁ γ₂ h₂ hne ↦ (hanti γ₂ h₂ γ₁ h₁).resolve_right hne⟩
  by_cases hempty : origLine z c₁ c₂ ∩ levelSet z M = ∅
  · exact Or.inl hempty
  · obtain ⟨γ, hγ⟩ := Set.nonempty_iff_ne_empty.mpr hempty
    have hneg_mem : -γ ∈ origLine z c₁ c₂ ∩ levelSet z M :=
      ⟨neg_mem_origLine_iff.mpr hγ.1, neg_mem_levelSet_iff.mpr hγ.2⟩
    have hpair : origLine z c₁ c₂ ∩ levelSet z M = {γ, -γ} := by
      ext δ
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun hδ ↦ (hanti γ hγ δ hδ).symm, by rintro (rfl | rfl); exacts [hγ, hneg_mem]⟩
    have hne : γ ≠ -γ := by
      intro heq
      have hre0 : γ.re = 0 := by
        have := congrArg QuadraticAlgebra.re heq
        simp only [QuadraticAlgebra.re_neg] at this; linarith
      have him0 : γ.im = 0 := by
        have := congrArg QuadraticAlgebra.im heq
        simp only [QuadraticAlgebra.im_neg] at this; linarith
      have hzero : γ = 0 := by ext <;> simp [hre0, him0]
      have hM0 : (0 : ℝ) = (M : ℝ) := by simpa [hzero] using hγ.2
      exact Int.cast_ne_zero.mpr hM hM0.symm
    rw [hpair]
    exact Or.inr ⟨(Set.finite_singleton (-γ)).insert γ, Set.ncard_pair hne⟩

/-! ### Section 4.2: Positive and negative imaginary-unit multiplication operators -/

/-- Canonical generator $\omega = (0, 1)$ as a unit of `RealZRing z`. -/
def realUnitOmega (z : ℤ) : (RealZRing z)ˣ :=
  Units.map (toRealZRing z).toMonoidHom (unitOmega z)

@[simp, grind =] theorem val_realUnitOmega (z : ℤ) :
    ((realUnitOmega z : (RealZRing z)ˣ) : RealZRing z) = ω := toRealZRing_omega z

@[simp, grind =] theorem val_realUnitOmega_inv (z : ℤ) :
    (((realUnitOmega z)⁻¹ : (RealZRing z)ˣ) : RealZRing z) = ⟨(z : ℝ), -1⟩ := by
  change toRealZRing z (((unitOmega z)⁻¹ : (ZRing z)ˣ) : ZRing z) = ⟨(z : ℝ), -1⟩
  ext <;> simp

/-- Positive imaginary-unit multiplication operator $\mathrm{I}_+(\alpha) = i_z \alpha$ on
`RealZRing z`. -/
def Ipos (z : ℤ) : Equiv.Perm (RealZRing z) where
  toFun α := (ω : RealZRing z) * α
  invFun α := (⟨(z : ℝ), -1⟩ : RealZRing z) * α
  left_inv α := by
    dsimp only
    rw [← mul_assoc, show (⟨(z : ℝ), -1⟩ : RealZRing z) * ω = 1 by ext <;> simp, one_mul]
  right_inv α := by
    dsimp only
    rw [← mul_assoc, show (ω : RealZRing z) * ⟨(z : ℝ), -1⟩ = 1 by ext <;> simp, one_mul]

theorem Ipos_def (z : ℤ) (α : RealZRing z) : Ipos z α = (ω : RealZRing z) * α := by rfl

@[grind =] theorem Ipos_apply (z : ℤ) (α : RealZRing z) :
    Ipos z α = (ω : RealZRing z) * α := by rfl

@[simp, grind =] theorem Ipos_symm_apply (z : ℤ) (α : RealZRing z) :
    (Ipos z).symm α = (⟨(z : ℝ), -1⟩ : RealZRing z) * α := by rfl

@[simp, grind =] theorem re_Ipos (z : ℤ) (α : RealZRing z) : (Ipos z α).re = -α.im := by
  simp [Ipos_apply]

@[simp, grind =] theorem im_Ipos (z : ℤ) (α : RealZRing z) :
    (Ipos z α).im = α.re + (z : ℝ) * α.im := by
  simp [Ipos_apply]

theorem re_Ipos_inv (z : ℤ) (α : RealZRing z) :
    ((Ipos z)⁻¹ α).re = (z : ℝ) * α.re + α.im := by
  change ((Ipos z).symm α).re = _; simp

theorem im_Ipos_inv (z : ℤ) (α : RealZRing z) : ((Ipos z)⁻¹ α).im = -α.re := by
  change ((Ipos z).symm α).im = _; simp

/-- Negative imaginary-unit multiplication operator $\mathrm{I}_-(\alpha) = -i_z \alpha$ on
`RealZRing z`. -/
def Ineg (z : ℤ) : Equiv.Perm (RealZRing z) where
  toFun α := -(ω : RealZRing z) * α
  invFun α := (⟨-(z : ℝ), 1⟩ : RealZRing z) * α
  left_inv α := by
    dsimp only
    rw [← mul_assoc, show (⟨-(z : ℝ), 1⟩ : RealZRing z) * -(ω : RealZRing z) = 1 by ext <;> simp,
      one_mul]
  right_inv α := by
    dsimp only
    rw [← mul_assoc, show -(ω : RealZRing z) * ⟨-(z : ℝ), 1⟩ = 1 by ext <;> simp, one_mul]

theorem Ineg_def (z : ℤ) (α : RealZRing z) : Ineg z α = -(ω : RealZRing z) * α := by rfl

@[grind =] theorem Ineg_apply (z : ℤ) (α : RealZRing z) :
    Ineg z α = -(ω : RealZRing z) * α := by rfl

@[simp, grind =] theorem Ineg_symm_apply (z : ℤ) (α : RealZRing z) :
    (Ineg z).symm α = (⟨-(z : ℝ), 1⟩ : RealZRing z) * α := by rfl

@[simp, grind =] theorem re_Ineg (z : ℤ) (α : RealZRing z) : (Ineg z α).re = α.im := by
  simp [Ineg_apply]

@[simp, grind =] theorem im_Ineg (z : ℤ) (α : RealZRing z) :
    (Ineg z α).im = -α.re - (z : ℝ) * α.im := by
  simp [Ineg_apply]; ring

theorem re_Ineg_inv (z : ℤ) (α : RealZRing z) :
    ((Ineg z)⁻¹ α).re = -(z : ℝ) * α.re - α.im := by
  change ((Ineg z).symm α).re = _; simp; ring

theorem im_Ineg_inv (z : ℤ) (α : RealZRing z) : ((Ineg z)⁻¹ α).im = α.re := by
  change ((Ineg z).symm α).im = _; simp

theorem Ineg_eq_neg_Ipos (z : ℤ) (α : RealZRing z) : Ineg z α = -Ipos z α := by
  simp [Ipos_apply, Ineg_apply, neg_mul]

/-- Iterates `(Ipos z ^ n) α` for all $n \in \mathbb{Z}$ act by left multiplication by
`(realUnitOmega z ^ n : RealZRing z)`. -/
theorem Ipos_zpow_apply (z n : ℤ) (α : RealZRing z) :
    (Ipos z ^ n) α = ((realUnitOmega z ^ n : (RealZRing z)ˣ) : RealZRing z) * α := by
  induction n using Int.induction_on generalizing α with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply, ih, zpow_add_one, Units.val_mul, val_realUnitOmega,
      Ipos_apply, mul_assoc]
  | pred k ih =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, zpow_sub_one, Units.val_mul,
      val_realUnitOmega_inv]
    change _ * (Ipos z).symm α = _
    rw [Ipos_symm_apply, mul_assoc]

/-- Iterates `(Ineg z ^ n) α` for all $n \in \mathbb{Z}$ act by left multiplication by
`((-realUnitOmega z) ^ n : RealZRing z)`. -/
theorem Ineg_zpow_apply (z n : ℤ) (α : RealZRing z) :
    (Ineg z ^ n) α = (((-realUnitOmega z) ^ n : (RealZRing z)ˣ) : RealZRing z) * α := by
  induction n using Int.induction_on generalizing α with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply, ih, zpow_add_one, Units.val_mul, Units.val_neg,
      val_realUnitOmega, Ineg_apply, mul_assoc]
  | pred k ih =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, zpow_sub_one, Units.val_mul]
    have hinv : ((-realUnitOmega z)⁻¹ : (RealZRing z)ˣ) = -(realUnitOmega z)⁻¹ :=
      Units.ext (by simp)
    rw [hinv, Units.val_neg, val_realUnitOmega_inv]
    change _ * (Ineg z).symm α = _
    have hneg : -((⟨(z : ℝ), -1⟩ : RealZRing z)) = ⟨-(z : ℝ), 1⟩ := by ext <;> simp
    rw [hneg, Ineg_symm_apply, mul_assoc]

/-- `Ipos z` and `Ineg z` commute in `Equiv.Perm (RealZRing z)`. -/
theorem Ipos_comm_Ineg (z : ℤ) : Commute (Ipos z) (Ineg z) := by
  apply Equiv.Perm.ext
  intro α
  simp only [Equiv.Perm.mul_apply, Ipos_apply, Ineg_apply]
  ring

@[simp, grind =] theorem Phi_Ipos (z : ℤ) (α : RealZRing z) :
    Phi z (Ipos z α) = Ineg (-z) (Phi z α) := by
  rw [Ipos_apply, map_mul, Phi_omega, Ineg_apply]

@[simp, grind =] theorem Phi_Ineg (z : ℤ) (α : RealZRing z) :
    Phi z (Ineg z α) = Ipos (-z) (Phi z α) := by
  rw [Ineg_apply, neg_mul, map_neg, map_mul, Phi_omega, neg_mul, neg_neg, Ipos_apply]

@[simp, grind =] theorem Phi_Ipos_zpow (z n : ℤ) (α : RealZRing z) :
    Phi z ((Ipos z ^ n) α) = (Ineg (-z) ^ n) (Phi z α) := by
  induction n using Int.induction_on generalizing α with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, zpow_add_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, Phi_Ipos]
  | pred k ih =>
    have hinv : Phi z ((Ipos z)⁻¹ α) = (Ineg (-z))⁻¹ (Phi z α) := by
      apply (Ineg (-z)).injective
      change Ineg (-z) _ = Ineg (-z) ((Ineg (-z)).symm _)
      rw [(Ineg (-z)).apply_symm_apply, ← Phi_Ipos]
      change Phi z (Ipos z ((Ipos z).symm α)) = _
      rw [(Ipos z).apply_symm_apply]
    rw [zpow_sub_one, zpow_sub_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, hinv]

@[simp, grind =] theorem Phi_Ineg_zpow (z n : ℤ) (α : RealZRing z) :
    Phi z ((Ineg z ^ n) α) = (Ipos (-z) ^ n) (Phi z α) := by
  induction n using Int.induction_on generalizing α with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, zpow_add_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, Phi_Ineg]
  | pred k ih =>
    have hinv : Phi z ((Ineg z)⁻¹ α) = (Ipos (-z))⁻¹ (Phi z α) := by
      apply (Ipos (-z)).injective
      change Ipos (-z) _ = Ipos (-z) ((Ipos (-z)).symm _)
      rw [(Ipos (-z)).apply_symm_apply, ← Phi_Ineg]
      change Phi z (Ineg z ((Ineg z).symm α)) = _
      rw [(Ineg z).apply_symm_apply]
    rw [zpow_sub_one, zpow_sub_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, hinv]

theorem Ipos_inv_apply (z : ℤ) (α : RealZRing z) :
    ((Ipos z)⁻¹ : Equiv.Perm (RealZRing z)) α = (⟨(z : ℝ), -1⟩ : RealZRing z) * α := by rfl

theorem Ineg_inv_apply (z : ℤ) (α : RealZRing z) :
    ((Ineg z)⁻¹ : Equiv.Perm (RealZRing z)) α = (⟨-(z : ℝ), 1⟩ : RealZRing z) * α := by rfl

end Papers.arxiv_2411_00649
