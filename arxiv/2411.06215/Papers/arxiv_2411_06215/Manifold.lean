module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Peter Grindrod and Ka Man Yim, "Dynamical Systems On Generalised Klein Bottles",
   arXiv:2411.06215 (v2), https://arxiv.org/abs/2411.06215. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import TauCeti.Geometry.Manifold.Instances.Quotient
public import TauCeti.Topology.MappingTorus.Basic

/-!
# Generalised Klein Bottles as Smooth Closed Quotient Manifolds

This module constructs generalised Klein bottles $\mathbb{K}(k_1, k_2; \varphi)$ and their binary
diagonal special cases $\mathbb{K}(k_1, k_2, B)$ as smooth closed Hausdorff manifolds obtained as
quotients of $\mathbb{R}^{k_1} \times \mathbb{R}^{k_2}$ by the free, properly discontinuous,
smooth affine action of the semidirect product deck group
$G = \mathbb{Z}^{k_1} \rtimes_\varphi \mathbb{Z}^{k_2}$.

## Main declarations

- **Euclidean integer lattice and $\mathrm{GL}(k_1, \mathbb{Z})$ action**:
  `GeneralizedKleinBottle.intVec`, `GeneralizedKleinBottle.glIntAction`.
- **Commuting-matrix and diagonal twist homomorphisms**:
  `GeneralizedKleinBottle.kleinTwistOfCommuting`, `GeneralizedKleinBottle.twistGenerator`,
  `GeneralizedKleinBottle.twist_ofAdd_eq_prod_zpow`,
  `GeneralizedKleinBottle.diagonalIntKleinTwist`, `GeneralizedKleinBottle.diagonalKleinTwist`,
  `GeneralizedKleinBottle.diagonalColumnGL`.
- **Semidirect deck group, universal cover, and smooth closed manifold**:
  `GeneralizedKleinBottle.kleinMulAut`, `GeneralizedKleinBottle.KleinDeckGroup`,
  `GeneralizedKleinBottle.deckMk`, `GeneralizedKleinBottle.KleinCover`,
  `GeneralizedKleinBottle.ofProd`, `GeneralizedKleinBottle.ofProdDiffeomorph`,
  `GeneralizedKleinBottle`, `GeneralizedKleinBottle.DiagonalKleinBottle`,
  `GeneralizedKleinBottle.quotientMk`, `GeneralizedKleinBottle.diagQuotientMk`.
- **Symmetry identities and special cases**:
  `GeneralizedKleinBottle.quotientMk_add_intVec_of_sq_eq_one`,
  `GeneralizedKleinBottle.diagQuotientMk_add_intVec`, `GeneralizedKleinBottle.quotientMk_eq_iff`,
  `GeneralizedKleinBottle.comp_quotientMk_deck_invariant`,
  `GeneralizedKleinBottle.existsUnique_comp_quotientMk_eq_iff`,
  `GeneralizedKleinBottle.existsUnique_comp_diagQuotientMk_eq_iff`,
  `GeneralizedKleinBottle.printedEquivRel`, `GeneralizedKleinBottle.homeomorphUnitAddTorusZero`,
  `GeneralizedKleinBottle.standardKleinBottleHomeomorphMappingTorus`,
  `GeneralizedKleinBottle.diagonalKleinBottleBlockDiagHomeomorphProd`.

## Source correspondence

Anchored to `main.tex`:
- Section 2 (`lines 140–196`, Eq. (1)): `diagonalKleinTwist`, `DiagonalKleinBottle`,
  `unitClosedCube`, `unitHalfOpenCube`, `existsUnique_mem_unitHalfOpenCube_quotientMk_eq`,
  `image_quotientMk_unitClosedCube`, `diagQuotientMk_add_intVec`,
  `homeomorphUnitAddTorusZero`, `standardKleinBottleHomeomorphMappingTorus`,
  `diagonalKleinBottleBlockDiagHomeomorphProd`.
- Section 3 (`lines 198–232, 311–317`, Eqs. (2)–(6), (17)) and Appendix A
  (`lines 551–557`): `glIntAction`, `kleinTwistOfCommuting`,
  `diagonalIntKleinTwist`, `KleinDeckGroup`, `KleinCover`, `GeneralizedKleinBottle`,
  `lift`, `comp_quotientMk_deck_invariant`, `existsUnique_comp_quotientMk_eq_iff`,
  `existsUnique_comp_diagQuotientMk_eq_iff`, `isQuotientCoveringMap_orbitQuotientMk`,
  `isCoveringMap_quotientMk`, `isLocalDiffeomorph_quotientMk`, `quotientMk_eq_iff`,
  `printedEquivRel`.
-/

public section
noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Papers.arxiv_2411_06215
namespace GeneralizedKleinBottle

/-! ### Euclidean integer embedding and $\mathrm{GL}(k_1, \mathbb{Z})$ action -/

section IntVec
variable {d : ℕ}

/-- Embeds an integer vector in $\mathbb{Z}^d$ into Euclidean space $\mathbb{R}^d$. -/
@[expose] def intVec (a : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ (a i : ℝ)
theorem intVec_def (a : Fin d → ℤ) : intVec a = WithLp.toLp 2 fun i ↦ (a i : ℝ) := rfl
@[simp, grind =] theorem intVec_apply (a : Fin d → ℤ) (i : Fin d) : intVec a i = (a i : ℝ) := rfl
@[simp, grind =] theorem intVec_zero : intVec (0 : Fin d → ℤ) = 0 := by ext i; simp
@[simp, grind =] theorem intVec_add (a b : Fin d → ℤ) : intVec (a + b) = intVec a + intVec b := by
  ext i; simp
@[simp, grind =] theorem intVec_neg (a : Fin d → ℤ) : intVec (-a) = -intVec a := by ext i; simp
@[simp, grind =] theorem intVec_sub (a b : Fin d → ℤ) : intVec (a - b) = intVec a - intVec b := by
  ext i; simp
@[simp, grind =] theorem intVec_single (i : Fin d) (m : ℤ) :
    intVec (Pi.single i m) = EuclideanSpace.single i (m : ℝ) := by
  ext j; simp [PiLp.single_apply, Pi.single_apply]

/-- The integer lattice embedding into Euclidean space is injective. -/
theorem intVec_injective : Function.Injective (@intVec d) := fun _ _ h ↦ by
  ext i; exact Int.cast_injective (α := ℝ) (congrArg (fun v ↦ v i) h)
@[simp, grind =] theorem intVec_inj {a b : Fin d → ℤ} : intVec a = intVec b ↔ a = b :=
  intVec_injective.eq_iff
@[simp, grind =] theorem intVec_eq_zero {a : Fin d → ℤ} : intVec a = 0 ↔ a = 0 := by
  rw [← intVec_zero, intVec_inj]

end IntVec

section GLIntAction
variable {k₁ : ℕ}

private lemma map_intCast_mul_eq_one {A B : Matrix (Fin k₁) (Fin k₁) ℤ} (h : A * B = 1) :
    A.map (Int.cast : ℤ → ℝ) * B.map (Int.cast : ℤ → ℝ) = 1 := by
  ext r s
  have hrs := congrArg (fun C : Matrix (Fin k₁) (Fin k₁) ℤ ↦ (C r s : ℝ)) h
  simpa [Matrix.mul_apply, Matrix.one_apply, apply_ite (Int.cast : ℤ → ℝ)] using hrs

/-- Continuous linear equivalence action of $\mathrm{GL}(k_1, \mathbb{Z})$ on
`EuclideanSpace ℝ (Fin k₁)` by integer matrix multiplication. -/
@[expose] def glIntAction (M : Matrix.GeneralLinearGroup (Fin k₁) ℤ) :
    EuclideanSpace ℝ (Fin k₁) ≃L[ℝ] EuclideanSpace ℝ (Fin k₁) :=
  LinearEquiv.toContinuousLinearEquiv
    { toLinearMap := Matrix.toEuclideanLin (M.1.map (Int.cast : ℤ → ℝ))
      invFun := Matrix.toEuclideanLin ((M⁻¹).1.map (Int.cast : ℤ → ℝ))
      left_inv := fun x ↦ by
        ext i
        change ((M⁻¹).1.map (Int.cast : ℤ → ℝ)).mulVec
          ((M.1.map (Int.cast : ℤ → ℝ)).mulVec x.ofLp) i = x i
        rw [Matrix.mulVec_mulVec, map_intCast_mul_eq_one (Units.inv_mul M), Matrix.one_mulVec]
      right_inv := fun x ↦ by
        ext i
        change (M.1.map (Int.cast : ℤ → ℝ)).mulVec
          (((M⁻¹).1.map (Int.cast : ℤ → ℝ)).mulVec x.ofLp) i = x i
        rw [Matrix.mulVec_mulVec, map_intCast_mul_eq_one (Units.mul_inv M), Matrix.one_mulVec] }
theorem glIntAction_def (M : Matrix.GeneralLinearGroup (Fin k₁) ℤ)
    (x : EuclideanSpace ℝ (Fin k₁)) :
    glIntAction M x = WithLp.toLp 2 fun i ↦ ∑ j, (M.1 i j : ℝ) * x j := by ext i; rfl
@[simp, grind =] theorem glIntAction_apply (M : Matrix.GeneralLinearGroup (Fin k₁) ℤ)
    (x : EuclideanSpace ℝ (Fin k₁)) (i : Fin k₁) :
    glIntAction M x i = ∑ j, (M.1 i j : ℝ) * x j := rfl
@[simp, grind =] theorem glIntAction_one :
    glIntAction (1 : Matrix.GeneralLinearGroup (Fin k₁) ℤ) =
      ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin k₁)) := by
  ext x i; simp [Matrix.one_apply]

/-- Multiplication in $\mathrm{GL}(k_1, \mathbb{Z})$ acts by composition of equivalences. -/
theorem glIntAction_mul (M₁ M₂ : Matrix.GeneralLinearGroup (Fin k₁) ℤ) :
    glIntAction (M₁ * M₂) = (glIntAction M₂).trans (glIntAction M₁) := by
  ext x i
  simp only [glIntAction_apply, Units.val_mul, Matrix.mul_apply, Int.cast_sum, Int.cast_mul,
    ContinuousLinearEquiv.trans_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
@[simp, grind =] theorem glIntAction_mul_apply (M₁ M₂ : Matrix.GeneralLinearGroup (Fin k₁) ℤ)
    (x : EuclideanSpace ℝ (Fin k₁)) :
    glIntAction (M₁ * M₂) x = glIntAction M₁ (glIntAction M₂ x) := by rw [glIntAction_mul]; rfl
@[simp, grind =] theorem glIntAction_inv (M : Matrix.GeneralLinearGroup (Fin k₁) ℤ) :
    (glIntAction M).symm = glIntAction M⁻¹ := by
  ext x i
  have h := congrArg (fun e ↦ (glIntAction M).symm (e x)) (glIntAction_mul M M⁻¹)
  simp only [mul_inv_cancel, glIntAction_one, ContinuousLinearEquiv.refl_apply,
    ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.symm_apply_apply] at h
  exact congrArg (fun v ↦ v i) h
@[simp, grind =] theorem glIntAction_intVec (M : Matrix.GeneralLinearGroup (Fin k₁) ℤ)
    (a : Fin k₁ → ℤ) : glIntAction M (intVec a) = intVec (M.1.mulVec a) := by
  ext i; simp [Matrix.mulVec, dotProduct]

end GLIntAction

/-! ### Commuting-matrix and diagonal twist homomorphisms -/

private lemma zpow_eq_ite_even_of_sq_eq_one {G : Type*} [Group G] {g : G}
    (hg : g ^ 2 = 1) (n : ℤ) : g ^ n = if Even n then 1 else g := by
  have hmul : g * g = 1 := by simpa [sq] using hg
  split_ifs with hn
  · rcases hn with ⟨m, rfl⟩; rw [← two_mul, zpow_mul, zpow_two, hmul, one_zpow]
  · rcases Int.not_even_iff_odd.mp hn with ⟨m, rfl⟩
    rw [zpow_add, zpow_mul, zpow_two, hmul, one_zpow, one_mul, zpow_one]

private lemma list_ofFn_prod_mul_of_comm {G : Type*} [Monoid G] {n : ℕ} (f g : Fin n → G)
    (hcomm : ∀ i j : Fin n, Commute (f i) (g j)) :
    (List.ofFn fun i ↦ f i * g i).prod = (List.ofFn f).prod * (List.ofFn g).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
      List.prod_cons, ih (fun i ↦ f i.succ) (fun i ↦ g i.succ) (fun i j ↦ hcomm i.succ j.succ)]
    have hc : Commute (g 0) (List.ofFn fun i : Fin n ↦ f i.succ).prod :=
      Commute.list_prod_right _ _ fun x hx ↦ by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; exact (hcomm i.succ 0).symm
    calc
      f 0 * g 0 * ((List.ofFn fun i ↦ f i.succ).prod * (List.ofFn fun i ↦ g i.succ).prod)
          = f 0 * (g 0 * (List.ofFn fun i ↦ f i.succ).prod) *
              (List.ofFn fun i ↦ g i.succ).prod := by simp only [mul_assoc]
      _ = f 0 * ((List.ofFn fun i ↦ f i.succ).prod * g 0) *
              (List.ofFn fun i ↦ g i.succ).prod := by rw [hc.eq]
      _ = (f 0 * (List.ofFn fun i ↦ f i.succ).prod) *
              (g 0 * (List.ofFn fun i ↦ g i.succ).prod) := by simp only [mul_assoc]

private lemma list_ofFn_prod_eq_single {G : Type*} [Monoid G] {n : ℕ} (f : Fin n → G)
    (j : Fin n) (hj : ∀ i, i ≠ j → f i = 1) : (List.ofFn f).prod = f j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    revert hj
    refine Fin.cases (fun hj ↦ ?_) (fun k hj ↦ ?_) j
    · rw [List.ofFn_succ, List.prod_cons, List.prod_eq_one fun x hx ↦ by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; exact hj i.succ (Fin.succ_ne_zero i), mul_one]
    · rw [List.ofFn_succ, List.prod_cons, hj 0 (Fin.succ_ne_zero k).symm, one_mul]
      exact ih (fun i ↦ f i.succ) k fun i hi ↦ hj i.succ (Fin.succ_inj.ne.mpr hi)

section Twists
variable {k₁ k₂ : ℕ}

/-- Constructs a group homomorphism $\mathbb{Z}^{k_2} \to \mathrm{GL}(k_1, \mathbb{Z})$ from
pairwise commuting matrices $M_1, \ldots, M_{k_2}$ by ordered matrix power multiplication. -/
@[expose] def kleinTwistOfCommuting (M : Fin k₂ → Matrix.GeneralLinearGroup (Fin k₁) ℤ)
    (hcomm : Pairwise fun i j ↦ Commute (M i) (M j)) :
    Multiplicative (Fin k₂ → ℤ) →* Matrix.GeneralLinearGroup (Fin k₁) ℤ where
  toFun g := (List.ofFn fun j : Fin k₂ ↦ M j ^ (Multiplicative.toAdd g j)).prod
  map_one' := List.prod_eq_one fun x hx ↦ by obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx; simp
  map_mul' g₁ g₂ := by
    simp only [toAdd_mul, Pi.add_apply, zpow_add]
    refine list_ofFn_prod_mul_of_comm _ _ fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij; exact Commute.zpow_zpow_self (M i) _ _
    · exact (hcomm hij).zpow_zpow _ _
theorem kleinTwistOfCommuting_def (M : Fin k₂ → Matrix.GeneralLinearGroup (Fin k₁) ℤ)
    (hcomm : Pairwise fun i j ↦ Commute (M i) (M j)) (g : Multiplicative (Fin k₂ → ℤ)) :
    kleinTwistOfCommuting M hcomm g =
      (List.ofFn fun j : Fin k₂ ↦ M j ^ (Multiplicative.toAdd g j)).prod := rfl
@[simp, grind =] theorem kleinTwistOfCommuting_ofAdd
    (M : Fin k₂ → Matrix.GeneralLinearGroup (Fin k₁) ℤ)
    (hcomm : Pairwise fun i j ↦ Commute (M i) (M j)) (b : Fin k₂ → ℤ) :
    kleinTwistOfCommuting M hcomm (Multiplicative.ofAdd b) =
      (List.ofFn fun j : Fin k₂ ↦ M j ^ b j).prod := rfl
@[simp high, grind =] theorem kleinTwistOfCommuting_single_one
    (M : Fin k₂ → Matrix.GeneralLinearGroup (Fin k₁) ℤ)
    (hcomm : Pairwise fun i j ↦ Commute (M i) (M j)) (j : Fin k₂) :
    kleinTwistOfCommuting M hcomm (Multiplicative.ofAdd (Pi.single j 1)) = M j := by
  rw [kleinTwistOfCommuting_ofAdd, list_ofFn_prod_eq_single _ j]
  · simp
  · intro i hij; simp [Pi.single_eq_of_ne hij]

/-- The $j$-th coordinate generator matrix $\varphi(e_j)$ of a twist homomorphism $\varphi$. -/
@[expose] def twistGenerator
    (φ : Multiplicative (Fin k₂ → ℤ) →* Matrix.GeneralLinearGroup (Fin k₁) ℤ)
    (j : Fin k₂) : Matrix.GeneralLinearGroup (Fin k₁) ℤ := φ (Multiplicative.ofAdd (Pi.single j 1))
theorem twistGenerator_def
    (φ : Multiplicative (Fin k₂ → ℤ) →* Matrix.GeneralLinearGroup (Fin k₁) ℤ) (j : Fin k₂) :
    twistGenerator φ j = φ (Multiplicative.ofAdd (Pi.single j 1)) := rfl
/-- Any two coordinate generators of a twist homomorphism $\varphi$ commute. -/
theorem commute_twistGenerator
    (φ : Multiplicative (Fin k₂ → ℤ) →* Matrix.GeneralLinearGroup (Fin k₁) ℤ) (i j : Fin k₂) :
    Commute (twistGenerator φ i) (twistGenerator φ j) := (Commute.all _ _).map φ
/-- The coordinate generators of any twist homomorphism $\varphi$ are pairwise commuting. -/
theorem pairwise_commute_twistGenerator
    (φ : Multiplicative (Fin k₂ → ℤ) →* Matrix.GeneralLinearGroup (Fin k₁) ℤ) :
    Pairwise fun i j ↦ Commute (twistGenerator φ i) (twistGenerator φ j) :=
  fun i j _ ↦ commute_twistGenerator φ i j
/-- Every pair of elements in the image subgroup of a twist homomorphism $\varphi$ commutes. -/
theorem commute_of_mem_range_twist
    (φ : Multiplicative (Fin k₂ → ℤ) →* Matrix.GeneralLinearGroup (Fin k₁) ℤ)
    {x y : Matrix.GeneralLinearGroup (Fin k₁) ℤ} (hx : x ∈ φ.range) (hy : y ∈ φ.range) :
    Commute x y := by
  obtain ⟨g₁, rfl⟩ := hx; obtain ⟨g₂, rfl⟩ := hy; exact (Commute.all g₁ g₂).map φ
/-- The image subgroup of any twist homomorphism $\varphi$ is an abelian group. -/
scoped instance instCommGroupRangeTwist
    (φ : Multiplicative (Fin k₂ → ℤ) →* Matrix.GeneralLinearGroup (Fin k₁) ℤ) :
    CommGroup φ.range where
  mul_comm a b := Subtype.ext (commute_of_mem_range_twist φ a.2 b.2).eq

private lemma ofAdd_eq_prod_single (b : Fin k₂ → ℤ) :
    Multiplicative.ofAdd b = ∏ j : Fin k₂, Multiplicative.ofAdd (Pi.single j (1 : ℤ)) ^ b j := by
  conv_lhs => rw [← Finset.univ_sum_single b, ofAdd_sum]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hsmul : Pi.single j (b j) = b j • Pi.single (M := fun _ : Fin k₂ ↦ ℤ) j 1 := by
    ext i; simp [Pi.single_apply]
  rw [hsmul, ofAdd_zsmul]

/-- Reconstructing `kleinTwistOfCommuting` from `twistGenerator φ` recovers $\varphi$. -/
@[simp] theorem kleinTwistOfCommuting_twistGenerator
    (φ : Multiplicative (Fin k₂ → ℤ) →* Matrix.GeneralLinearGroup (Fin k₁) ℤ) :
    kleinTwistOfCommuting (twistGenerator φ) (pairwise_commute_twistGenerator φ) = φ := by
  refine MonoidHom.ext fun g ↦ ?_
  obtain ⟨b, rfl⟩ := Multiplicative.ofAdd.surjective g; rw [ofAdd_eq_prod_single b]
  suffices ∀ s : Finset (Fin k₂),
      kleinTwistOfCommuting (twistGenerator φ) (pairwise_commute_twistGenerator φ)
          (∏ j ∈ s, Multiplicative.ofAdd (Pi.single j (1 : ℤ)) ^ b j) =
        φ (∏ j ∈ s, Multiplicative.ofAdd (Pi.single j (1 : ℤ)) ^ b j) from this Finset.univ
  intro s; classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, map_mul, map_mul, map_zpow, map_zpow,
      kleinTwistOfCommuting_single_one, twistGenerator_def, ih]

/-- Every twist homomorphism $\varphi$ factors as the ordered product of coordinate powers. -/
theorem twist_ofAdd_eq_prod_zpow
    (φ : Multiplicative (Fin k₂ → ℤ) →* Matrix.GeneralLinearGroup (Fin k₁) ℤ) (b : Fin k₂ → ℤ) :
    φ (Multiplicative.ofAdd b) =
      (List.ofFn fun j : Fin k₂ ↦ φ (Multiplicative.ofAdd (Pi.single j 1)) ^ b j).prod := by
  conv_lhs => rw [← kleinTwistOfCommuting_twistGenerator φ]
  rfl

/-- Diagonal sign twist homomorphism $\mathbb{Z}^{k_2} \to \mathrm{GL}(k_1, \mathbb{Z})$ attached
to $B \in \mathbb{Z}^{k_1 \times k_2}$, sending $b$ to $\mathrm{Diag}\{(-1)^{(B \cdot b)_i}\}$. -/
@[expose] def diagonalIntKleinTwist (B : Matrix (Fin k₁) (Fin k₂) ℤ) :
    Multiplicative (Fin k₂ → ℤ) →* Matrix.GeneralLinearGroup (Fin k₁) ℤ where
  toFun g :=
    { val := Matrix.diagonal fun i ↦
        (((-1 : ℤˣ) ^ (B.mulVec (Multiplicative.toAdd g) i) : ℤˣ) : ℤ)
      inv := Matrix.diagonal fun i ↦
        (((((-1 : ℤˣ) ^ (B.mulVec (Multiplicative.toAdd g) i))⁻¹ : ℤˣ)) : ℤ)
      val_inv := by rw [Matrix.diagonal_mul_diagonal]; simp [Matrix.diagonal_one]
      inv_val := by rw [Matrix.diagonal_mul_diagonal]; simp [Matrix.diagonal_one] }
  map_one' := Units.ext (by
    have hz : Multiplicative.toAdd (1 : Multiplicative (Fin k₂ → ℤ)) = 0 := rfl
    simp [hz, Matrix.diagonal_one])
  map_mul' g₁ g₂ := Units.ext (by
    ext i l; by_cases h : i = l <;> simp [h, Matrix.mulVec_add, zpow_add])
theorem diagonalIntKleinTwist_def (B : Matrix (Fin k₁) (Fin k₂) ℤ) (b : Fin k₂ → ℤ) :
    (diagonalIntKleinTwist B (Multiplicative.ofAdd b)).1 =
      Matrix.diagonal fun i ↦ (((-1 : ℤˣ) ^ (B.mulVec b i) : ℤˣ) : ℤ) := rfl
@[simp, grind =] theorem val_diagonalIntKleinTwist_ofAdd (B : Matrix (Fin k₁) (Fin k₂) ℤ)
    (b : Fin k₂ → ℤ) :
    (diagonalIntKleinTwist B (Multiplicative.ofAdd b)).1 =
      Matrix.diagonal fun i ↦ (((-1 : ℤˣ) ^ (B.mulVec b i) : ℤˣ) : ℤ) := rfl

/-- Diagonal sign twist homomorphism $\mathbb{Z}^{k_2} \to \mathrm{GL}(k_1, \mathbb{Z})$ attached
to $B \in (\mathbb{Z}/2\mathbb{Z})^{k_1 \times k_2}$ via `ZMod.val`. -/
@[expose] def diagonalKleinTwist (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) :
    Multiplicative (Fin k₂ → ℤ) →* Matrix.GeneralLinearGroup (Fin k₁) ℤ :=
  diagonalIntKleinTwist ((B.map ZMod.val).map Nat.cast)
theorem diagonalKleinTwist_def (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) :
    diagonalKleinTwist B = diagonalIntKleinTwist ((B.map ZMod.val).map Nat.cast) := rfl
theorem val_diagonalKleinTwist_ofAdd (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (b : Fin k₂ → ℤ) :
    (diagonalKleinTwist B (Multiplicative.ofAdd b)).1 =
      Matrix.diagonal fun i ↦
        (((-1 : ℤˣ) ^ (((B.map ZMod.val).map Nat.cast).mulVec b i) : ℤˣ) : ℤ) := rfl

private lemma cast_neg_one_units_zpow (n : ℤ) :
    (((((-1 : ℤˣ) ^ n : ℤˣ) : ℤ) : ℝ)) = (-1 : ℝ) ^ n := by
  let f : ℤˣ →* ℝˣ := Units.map (Int.castRingHom ℝ).toMonoidHom
  change ((f ((-1 : ℤˣ) ^ n) : ℝˣ) : ℝ) = (-1 : ℝ) ^ n
  rw [map_zpow, Units.val_zpow_eq_zpow_val]
  have hf : ((f (-1 : ℤˣ) : ℝˣ) : ℝ) = -1 := by simp [f]
  rw [hf]

/-- Evaluates the Euclidean action of an integer diagonal twist matrix at coordinate $i$. -/
@[grind =] theorem glIntAction_diagonalIntKleinTwist_apply
    (B : Matrix (Fin k₁) (Fin k₂) ℤ) (b : Fin k₂ → ℤ)
    (x : EuclideanSpace ℝ (Fin k₁)) (i : Fin k₁) :
    glIntAction (diagonalIntKleinTwist B (Multiplicative.ofAdd b)) x i =
      (-1 : ℝ) ^ (B.mulVec b i) * x i := by
  rw [glIntAction_apply, val_diagonalIntKleinTwist_ofAdd, Fintype.sum_eq_single i]
  · simp [Matrix.diagonal_apply_eq, cast_neg_one_units_zpow]
  · intro j hij; simp [Matrix.diagonal_apply_ne _ hij.symm]

/-- Evaluates the Euclidean action of a binary diagonal twist matrix at coordinate $i$. -/
@[grind =] theorem glIntAction_diagonalKleinTwist_apply
    (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (b : Fin k₂ → ℤ)
    (x : EuclideanSpace ℝ (Fin k₁)) (i : Fin k₁) :
    glIntAction (diagonalKleinTwist B (Multiplicative.ofAdd b)) x i =
      (-1 : ℝ) ^ (((B.map ZMod.val).map Nat.cast).mulVec b i) * x i :=
  glIntAction_diagonalIntKleinTwist_apply _ b x i

/-- The diagonal binary twist flips $x_i$ when $(B \cdot b)_i \neq 0$ in $\mathbb{Z}/2\mathbb{Z}$
and leaves $x_i$ unchanged otherwise. -/
theorem glIntAction_diagonalKleinTwist_apply_ite (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    (b : Fin k₂ → ℤ) (x : EuclideanSpace ℝ (Fin k₁)) (i : Fin k₁) :
    glIntAction (diagonalKleinTwist B (Multiplicative.ofAdd b)) x i =
      if B.mulVec (fun j ↦ (b j : ZMod 2)) i = 0 then x i else -x i := by
  rw [glIntAction_diagonalKleinTwist_apply]
  set n : ℤ := ((B.map ZMod.val).map Nat.cast).mulVec b i
  have hn_mod : B.mulVec (fun j ↦ (b j : ZMod 2)) i = (n : ZMod 2) := by
    simp only [n, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.cast_sum, Int.cast_mul,
      Int.cast_natCast, ZMod.natCast_zmod_val]
  have hpow : (-1 : ℝ) ^ n = if Even n then 1 else -1 := by
    have hu := congrArg (fun u : ℝˣ ↦ (u : ℝ))
      (zpow_eq_ite_even_of_sq_eq_one (g := (-1 : ℝˣ)) (by ext; norm_num) n)
    simpa [Units.val_zpow_eq_zpow_val, apply_ite (Units.val : ℝˣ → ℝ)] using hu
  have hev_iff : B.mulVec (fun j ↦ (b j : ZMod 2)) i = 0 ↔ Even n := by
    rw [hn_mod, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_ofNat, ← even_iff_two_dvd]
  by_cases hev : Even n
  · simp [hpow, hev, hev_iff.mpr hev]
  · simp [hpow, hev, mt hev_iff.mp hev]
/-- Every element in the image of `diagonalIntKleinTwist B` has square equal to $1$. -/
@[simp, grind =] theorem diagonalIntKleinTwist_sq (B : Matrix (Fin k₁) (Fin k₂) ℤ)
    (g : Multiplicative (Fin k₂ → ℤ)) : diagonalIntKleinTwist B g ^ 2 = 1 := by
  obtain ⟨b, rfl⟩ := Multiplicative.ofAdd.surjective g; apply Units.ext
  rw [sq, Units.val_mul, val_diagonalIntKleinTwist_ofAdd, Matrix.diagonal_mul_diagonal]
  have hsq : ∀ i : Fin k₁, ((((-1 : ℤˣ) ^ (B.mulVec b i) : ℤˣ) : ℤ) *
      (((-1 : ℤˣ) ^ (B.mulVec b i) : ℤˣ) : ℤ)) = 1 := fun i ↦ by
    rw [← Units.val_mul, ← sq, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
    have h1 : (-1 : ℤˣ) ^ (2 : ℕ) = 1 := by decide
    rw [zpow_natCast, h1, one_zpow, Units.val_one]
  simp [hsq, Matrix.diagonal_one]
/-- Every element in the image of `diagonalKleinTwist B` has square equal to $1$. -/
@[simp, grind =] theorem diagonalKleinTwist_sq (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    (g : Multiplicative (Fin k₂ → ℤ)) : diagonalKleinTwist B g ^ 2 = 1 :=
  diagonalIntKleinTwist_sq _ g
private def signDiagHom : (Fin k₁ → ℤˣ) →* Matrix.GeneralLinearGroup (Fin k₁) ℤ where
  toFun u :=
    { val := Matrix.diagonal fun i ↦ (u i : ℤ)
      inv := Matrix.diagonal fun i ↦ (((u i)⁻¹ : ℤˣ) : ℤ)
      val_inv := by rw [Matrix.diagonal_mul_diagonal]; simp [Matrix.diagonal_one]
      inv_val := by rw [Matrix.diagonal_mul_diagonal]; simp [Matrix.diagonal_one] }
  map_one' := Units.ext (by simp [Matrix.diagonal_one])
  map_mul' u v := Units.ext (by ext i l; by_cases h : i = l <;> simp [h])
private lemma signDiagHom_injective : Function.Injective (@signDiagHom k₁) := fun _ _ h ↦ by
  ext i; simpa [signDiagHom] using congrArg (fun M ↦ M.1 i i) h
private lemma range_diagonalIntKleinTwist_le_signDiagHom (B : Matrix (Fin k₁) (Fin k₂) ℤ) :
    (diagonalIntKleinTwist B).range ≤ (@signDiagHom k₁).range := by
  rintro _ ⟨g, rfl⟩
  exact ⟨fun i ↦ (-1 : ℤˣ) ^ (B.mulVec (Multiplicative.toAdd g) i), Units.ext rfl⟩
/-- The image subgroup of `diagonalIntKleinTwist B` in $\mathrm{GL}(k_1, \mathbb{Z})$ is finite. -/
instance instFiniteRangeDiagonalIntKleinTwist (B : Matrix (Fin k₁) (Fin k₂) ℤ) :
    Finite (diagonalIntKleinTwist B).range :=
  let _ : Finite (@signDiagHom k₁).range := Set.finite_range signDiagHom
  Finite.Set.subset (@signDiagHom k₁).range (range_diagonalIntKleinTwist_le_signDiagHom B)
/-- The image subgroup of `diagonalKleinTwist B` in $\mathrm{GL}(k_1, \mathbb{Z})$ is finite. -/
instance instFiniteRangeDiagonalKleinTwist (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) :
    Finite (diagonalKleinTwist B).range := instFiniteRangeDiagonalIntKleinTwist _
/-- The image subgroup of `diagonalIntKleinTwist B` has cardinality at most $2^{k_1}$. -/
theorem natCard_range_diagonalIntKleinTwist_le (B : Matrix (Fin k₁) (Fin k₂) ℤ) :
    Nat.card (diagonalIntKleinTwist B).range ≤ 2 ^ k₁ := by
  have _ : Finite (@signDiagHom k₁).range := Set.finite_range signDiagHom
  calc
    Nat.card (diagonalIntKleinTwist B).range
        ≤ Nat.card (@signDiagHom k₁).range := Nat.card_le_card_of_injective _
          (Set.inclusion_injective (range_diagonalIntKleinTwist_le_signDiagHom B))
    _ = Nat.card (Fin k₁ → ℤˣ) :=
          (Nat.card_congr (Equiv.ofInjective signDiagHom signDiagHom_injective)).symm
    _ = 2 ^ k₁ := by simp [Nat.card_eq_fintype_card, Fintype.card_pi]
/-- The image subgroup of `diagonalKleinTwist B` has cardinality at most $2^{k_1}$. -/
theorem natCard_range_diagonalKleinTwist_le (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) :
    Nat.card (diagonalKleinTwist B).range ≤ 2 ^ k₁ := natCard_range_diagonalIntKleinTwist_le _
/-- The $j$-th diagonal generator matrix $D_j \in \mathrm{GL}(k_1, \mathbb{Z})$ of $B$. -/
@[expose] def diagonalColumnGL (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (j : Fin k₂) :
    Matrix.GeneralLinearGroup (Fin k₁) ℤ :=
  diagonalKleinTwist B (Multiplicative.ofAdd (Pi.single j 1))
theorem diagonalColumnGL_def (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (j : Fin k₂) :
    diagonalColumnGL B j = diagonalKleinTwist B (Multiplicative.ofAdd (Pi.single j 1)) := rfl
/-- Every column generator matrix $D_j$ is diagonal with $\pm 1$ entries $(-1)^{B_{i, j}}$. -/
theorem val_diagonalColumnGL (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (j : Fin k₂) :
    (diagonalColumnGL B j).1 = Matrix.diagonal fun i ↦ (-1 : ℤ) ^ (B i j).val := by
  ext i l; rw [diagonalColumnGL_def, diagonalKleinTwist_def, val_diagonalIntKleinTwist_ofAdd]
  by_cases hil : i = l
  · subst hil; simp only [Matrix.diagonal_apply_eq, Matrix.mulVec, dotProduct, Matrix.map_apply]
    rw [Fintype.sum_eq_single j (fun m hm ↦ by simp [Pi.single_eq_of_ne hm]),
      Pi.single_eq_same, mul_one, zpow_natCast, Units.val_pow_eq_pow_val]; rfl
  · simp [Matrix.diagonal_apply_ne _ hil]
/-- Every column generator matrix $D_j$ is diagonal. -/
theorem isDiag_diagonalColumnGL (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (j : Fin k₂) :
    Matrix.IsDiag (diagonalColumnGL B j).1 := by
  rw [val_diagonalColumnGL]; exact Matrix.isDiag_diagonal _
/-- Natural column-diagonal factorisation $H(b) = D_1^{b_1} \cdots D_{k_2}^{b_{k_2}}$ of
`diagonalKleinTwist B`. -/
theorem diagonalKleinTwist_ofAdd_eq_prod (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    (b : Fin k₂ → ℤ) :
    diagonalKleinTwist B (Multiplicative.ofAdd b) =
      (List.ofFn fun j : Fin k₂ ↦ diagonalColumnGL B j ^ b j).prod :=
  twist_ofAdd_eq_prod_zpow (diagonalKleinTwist B) b
end Twists

/-! ### Semidirect deck group, universal cover, and smooth closed quotient manifold -/

section DeckAndCover
variable {k₁ k₂ : ℕ}
  (φ : Multiplicative (Fin k₂ → ℤ) →* Matrix.GeneralLinearGroup (Fin k₁) ℤ)

/-- Multiplicative automorphism action of $\mathbb{Z}^{k_2}$ on $\mathbb{Z}^{k_1}$ via $\varphi$. -/
@[expose] def kleinMulAut :
    Multiplicative (Fin k₂ → ℤ) →* MulAut (Multiplicative (Fin k₁ → ℤ)) where
  toFun g :=
    { toFun := fun a ↦ Multiplicative.ofAdd ((φ g).1.mulVec (Multiplicative.toAdd a))
      invFun := fun a ↦ Multiplicative.ofAdd (((φ g)⁻¹).1.mulVec (Multiplicative.toAdd a))
      left_inv := fun a ↦ by simp [Matrix.mulVec_mulVec]
      right_inv := fun a ↦ by simp [Matrix.mulVec_mulVec]
      map_mul' := fun a₁ a₂ ↦ by simp [Matrix.mulVec_add] }
  map_one' := by ext a; simp
  map_mul' g₁ g₂ := by ext a; simp [Matrix.mulVec_mulVec]
theorem kleinMulAut_def (b : Fin k₂ → ℤ) (a : Fin k₁ → ℤ) :
    kleinMulAut φ (Multiplicative.ofAdd b) (Multiplicative.ofAdd a) =
      Multiplicative.ofAdd ((φ (Multiplicative.ofAdd b)).1.mulVec a) := rfl
@[simp, grind =] theorem kleinMulAut_ofAdd_apply (b : Fin k₂ → ℤ) (a : Fin k₁ → ℤ) :
    kleinMulAut φ (Multiplicative.ofAdd b) (Multiplicative.ofAdd a) =
      Multiplicative.ofAdd ((φ (Multiplicative.ofAdd b)).1.mulVec a) := rfl

/-- The semidirect product deck group $G = \mathbb{Z}^{k_1} \rtimes_\varphi \mathbb{Z}^{k_2}$. -/
abbrev KleinDeckGroup : Type :=
  Multiplicative (Fin k₁ → ℤ) ⋊[kleinMulAut φ] Multiplicative (Fin k₂ → ℤ)

/-- Constructs an element $(a, b) \in \mathbb{Z}^{k_1} \rtimes_\varphi \mathbb{Z}^{k_2}$. -/
@[expose] def deckMk (a : Fin k₁ → ℤ) (b : Fin k₂ → ℤ) : KleinDeckGroup φ :=
  ⟨Multiplicative.ofAdd a, Multiplicative.ofAdd b⟩
theorem deckMk_def (a : Fin k₁ → ℤ) (b : Fin k₂ → ℤ) :
    deckMk φ a b = ⟨Multiplicative.ofAdd a, Multiplicative.ofAdd b⟩ := rfl
@[simp, grind =] theorem deckMk_zero_zero : deckMk φ 0 0 = 1 := rfl
@[simp, grind =] theorem deckMk_mul (a' a : Fin k₁ → ℤ) (b' b : Fin k₂ → ℤ) :
    deckMk φ a' b' * deckMk φ a b =
      deckMk φ ((φ (Multiplicative.ofAdd b')).1.mulVec a + a') (b + b') :=
  SemidirectProduct.ext (by simp [deckMk, add_comm]) (by simp [deckMk, add_comm])
@[simp, grind =] theorem deckMk_inv (a : Fin k₁ → ℤ) (b : Fin k₂ → ℤ) :
    (deckMk φ a b)⁻¹ = deckMk φ (-((φ (Multiplicative.ofAdd (-b))).1.mulVec a)) (-b) :=
  SemidirectProduct.ext
    (by
      change Multiplicative.ofAdd ((φ (Multiplicative.ofAdd b)⁻¹).1.mulVec (-a)) = _
      rw [← ofAdd_neg, Matrix.mulVec_neg]; rfl)
    (by simp [deckMk])
/-- Every element of `KleinDeckGroup φ` is of the form `deckMk φ a b`. -/
theorem deckMk_surjective (g : KleinDeckGroup φ) :
    ∃ (a : Fin k₁ → ℤ) (b : Fin k₂ → ℤ), deckMk φ a b = g :=
  ⟨Multiplicative.toAdd g.left, Multiplicative.toAdd g.right, rfl⟩
@[simp, grind =] theorem deckMk_inj {a₁ a₂ : Fin k₁ → ℤ} {b₁ b₂ : Fin k₂ → ℤ} :
    deckMk φ a₁ b₁ = deckMk φ a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ :=
  ⟨fun h ↦ ⟨Multiplicative.ofAdd.injective (congrArg SemidirectProduct.left h),
    Multiplicative.ofAdd.injective (congrArg SemidirectProduct.right h)⟩,
   fun ⟨ha, hb⟩ ↦ ha ▸ hb ▸ rfl⟩

/-- Type synonym of $\mathbb{R}^{k_1} \times \mathbb{R}^{k_2}$ carrying the deck action of
`KleinDeckGroup φ`. -/
@[expose] def KleinCover
    (_φ : Multiplicative (Fin k₂ → ℤ) →* Matrix.GeneralLinearGroup (Fin k₁) ℤ) : Type :=
  EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)
/-- Euclidean product topology on `KleinCover φ`. -/
instance instTopologicalSpaceKleinCover : TopologicalSpace (KleinCover φ) :=
  inferInstanceAs (TopologicalSpace (EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)))
/-- `KleinCover φ` is Hausdorff. -/
instance instT2SpaceKleinCover : T2Space (KleinCover φ) :=
  inferInstanceAs (T2Space (EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)))
/-- `KleinCover φ` is locally compact. -/
instance instLocallyCompactSpaceKleinCover : LocallyCompactSpace (KleinCover φ) :=
  inferInstanceAs (LocallyCompactSpace (EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)))
/-- `KleinCover φ` is second countable. -/
instance instSecondCountableTopologyKleinCover : SecondCountableTopology (KleinCover φ) :=
  inferInstanceAs
    (SecondCountableTopology (EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)))
/-- `KleinCover φ` is path connected. -/
instance instPathConnectedSpaceKleinCover : PathConnectedSpace (KleinCover φ) :=
  inferInstanceAs (PathConnectedSpace (EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)))
/-- `KleinCover φ` is charted over `EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)`. -/
instance instChartedSpaceKleinCover :
    ChartedSpace (EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) (KleinCover φ) :=
  inferInstanceAs
    (ChartedSpace (EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂))
      (EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)))
/-- `KleinCover φ` is a $C^n$ manifold. -/
instance instIsManifoldKleinCover {n : ℕ∞ω} :
    IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) n (KleinCover φ) :=
  inferInstanceAs
    (IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) n
      (EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)))

/-- Identification of the Euclidean product with `KleinCover φ`. -/
@[expose] def ofProd :
    (EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) ≃ KleinCover φ := Equiv.refl _
theorem ofProd_def :
    ofProd φ = Equiv.refl (EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) := rfl
/-- `ofProd φ` is continuous. -/
theorem continuous_ofProd : Continuous (ofProd φ) := continuous_id
/-- `(ofProd φ).symm` is continuous. -/
theorem continuous_ofProd_symm : Continuous (ofProd φ).symm := continuous_id
/-- `ofProd φ` is $C^n$ for every $n$. -/
theorem contMDiff_ofProd (n : ℕ∞ω) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂))
      𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) n (ofProd φ) := contMDiff_id
/-- `(ofProd φ).symm` is $C^n$ for every $n$. -/
theorem contMDiff_ofProd_symm (n : ℕ∞ω) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂))
      𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) n (ofProd φ).symm := contMDiff_id

/-- Identification of the Euclidean product with `KleinCover φ` as a $C^n$ diffeomorphism. -/
@[expose] def ofProdDiffeomorph (n : ℕ∞ω) :
    (EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂))
      ≃ₘ^n⟮𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)),
        𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂))⟯ KleinCover φ where
  toEquiv := ofProd φ
  contMDiff_toFun := contMDiff_ofProd φ n
  contMDiff_invFun := contMDiff_ofProd_symm φ n
@[simp] theorem coe_ofProdDiffeomorph (n : ℕ∞ω) : ⇑(ofProdDiffeomorph φ n) = ofProd φ := rfl
@[simp] theorem coe_ofProdDiffeomorph_symm (n : ℕ∞ω) :
    ⇑(ofProdDiffeomorph φ n).symm = (ofProd φ).symm := rfl
/-- `ofProd φ` is a $C^n$ local diffeomorphism. -/
theorem isLocalDiffeomorph_ofProd (n : ℕ∞ω) :
    IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂))
      𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) n (ofProd φ) :=
  (ofProdDiffeomorph φ n).isLocalDiffeomorph
/-- `(ofProd φ).symm` is a $C^n$ local diffeomorphism. -/
theorem isLocalDiffeomorph_ofProd_symm (n : ℕ∞ω) :
    IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂))
      𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) n (ofProd φ).symm :=
  (ofProdDiffeomorph φ n).symm.isLocalDiffeomorph

/-- Scalar multiplication of `KleinDeckGroup φ` on `KleinCover φ` by
$(a, b) \cdot (x, y) = (\varphi(b) x + a, y + b)$. -/
instance instSMulKleinDeckGroup : SMul (KleinDeckGroup φ) (KleinCover φ) where
  smul g z := ofProd φ
    (glIntAction (φ g.right) ((ofProd φ).symm z).1 + intVec (Multiplicative.toAdd g.left),
      ((ofProd φ).symm z).2 + intVec (Multiplicative.toAdd g.right))
theorem smul_def (g : KleinDeckGroup φ) (z : KleinCover φ) :
    g • z = ofProd φ
      (glIntAction (φ g.right) ((ofProd φ).symm z).1 + intVec (Multiplicative.toAdd g.left),
        ((ofProd φ).symm z).2 + intVec (Multiplicative.toAdd g.right)) := rfl
@[simp] theorem ofProd_symm_smul (g : KleinDeckGroup φ) (z : KleinCover φ) :
    (ofProd φ).symm (g • z) =
      (glIntAction (φ g.right) ((ofProd φ).symm z).1 + intVec (Multiplicative.toAdd g.left),
        ((ofProd φ).symm z).2 + intVec (Multiplicative.toAdd g.right)) := rfl
@[simp, grind =] theorem deckMk_smul_ofProd (a : Fin k₁ → ℤ) (b : Fin k₂ → ℤ)
    (x : EuclideanSpace ℝ (Fin k₁)) (y : EuclideanSpace ℝ (Fin k₂)) :
    deckMk φ a b • ofProd φ (x, y) =
      ofProd φ (glIntAction (φ (Multiplicative.ofAdd b)) x + intVec a, y + intVec b) := rfl

/-- Group action of `KleinDeckGroup φ` on `KleinCover φ`. -/
instance instMulActionKleinDeckGroup : MulAction (KleinDeckGroup φ) (KleinCover φ) where
  one_smul z := by simp [smul_def]
  mul_smul g₁ g₂ z := by
    obtain ⟨a', b', rfl⟩ := deckMk_surjective φ g₁; obtain ⟨a, b, rfl⟩ := deckMk_surjective φ g₂
    obtain ⟨⟨x, y⟩, rfl⟩ := (ofProd φ).surjective z
    rw [deckMk_mul, deckMk_smul_ofProd, deckMk_smul_ofProd, deckMk_smul_ofProd]
    congr 1; refine Prod.ext ?_ (by simp [add_assoc])
    have hb : Multiplicative.ofAdd (b + b') =
        Multiplicative.ofAdd b' * Multiplicative.ofAdd b := by rw [← ofAdd_add, add_comm]
    rw [hb, map_mul, glIntAction_mul_apply, map_add, glIntAction_intVec, intVec_add,
      add_comm (intVec _), add_assoc, add_comm (intVec a')]
/-- `KleinDeckGroup φ` acts freely on `KleinCover φ`. -/
instance instIsCancelSMulKleinDeckGroup : IsCancelSMul (KleinDeckGroup φ) (KleinCover φ) where
  left_cancel' g _ _ h := smul_left_cancel g h
  right_cancel' g₁ g₂ z h := by
    obtain ⟨a₁, b₁, rfl⟩ := deckMk_surjective φ g₁; obtain ⟨a₂, b₂, rfl⟩ := deckMk_surjective φ g₂
    obtain ⟨⟨x, y⟩, rfl⟩ := (ofProd φ).surjective z; have hp := congrArg (ofProd φ).symm h
    simp only [deckMk_smul_ofProd, Equiv.symm_apply_apply, Prod.mk.injEq, add_right_inj,
      intVec_inj] at hp; obtain ⟨hx, rfl⟩ := hp; rw [intVec_injective (add_left_cancel hx)]
/-- The action of `KleinDeckGroup φ` on `KleinCover φ` is free: $g \cdot z = z \iff g = 1$. -/
@[simp] theorem smul_eq_self_iff {g : KleinDeckGroup φ} {z : KleinCover φ} :
    g • z = z ↔ g = 1 :=
  ⟨fun h ↦ IsCancelSMul.right_cancel' g 1 z (by simpa using h), fun h ↦ h ▸ one_smul _ z⟩
private lemma finite_preimage_intVec {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : IsCompact C) : (intVec ⁻¹' C).Finite := by
  have hcoord :
      ∀ i : Fin d, {m : ℤ | (m : ℝ) ∈ (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) '' C}.Finite :=
    fun i ↦ tendsto_cofinite_cocompact_iff.mp Int.tendsto_coe_cofinite _
      (hC.image (PiLp.continuous_apply 2 _ i))
  exact (Set.Finite.pi' hcoord).subset fun a ha i ↦ ⟨intVec a, ha, intVec_apply a i⟩
/-- `KleinDeckGroup φ` acts properly discontinuously on `KleinCover φ`. -/
instance instProperlyDiscontinuousSMulKleinDeckGroup :
    ProperlyDiscontinuousSMul (KleinDeckGroup φ) (KleinCover φ) where
  finite_disjoint_inter_image {K L} hK hL := by
    let diffY : KleinCover φ × KleinCover φ → EuclideanSpace ℝ (Fin k₂) :=
      fun p ↦ ((ofProd φ).symm p.1).2 - ((ofProd φ).symm p.2).2
    have hB : (intVec ⁻¹' (diffY '' (L ×ˢ K))).Finite :=
      finite_preimage_intVec ((hL.prod hK).image <|
        (((continuous_ofProd_symm φ).comp continuous_fst).snd).sub
          (((continuous_ofProd_symm φ).comp continuous_snd).snd))
    let diffX (b : Fin k₂ → ℤ) : KleinCover φ × KleinCover φ → EuclideanSpace ℝ (Fin k₁) :=
      fun p ↦ ((ofProd φ).symm p.1).1 -
        glIntAction (φ (Multiplicative.ofAdd b)) (((ofProd φ).symm p.2).1)
    have hA : ∀ b : Fin k₂ → ℤ, (intVec ⁻¹' (diffX b '' (L ×ˢ K))).Finite := fun b ↦
      finite_preimage_intVec ((hL.prod hK).image <|
        (((continuous_ofProd_symm φ).comp continuous_fst).fst).sub
          ((glIntAction (φ (Multiplicative.ofAdd b))).continuous.comp
            (((continuous_ofProd_symm φ).comp continuous_snd).fst)))
    refine (hB.biUnion fun b _ ↦ (hA b).image fun a ↦ deckMk φ a b).subset ?_
    rintro g ⟨_, ⟨z, hzK, rfl⟩, hgzL⟩
    obtain ⟨a, b, rfl⟩ := deckMk_surjective φ g; obtain ⟨⟨x, y⟩, rfl⟩ := (ofProd φ).surjective z
    exact Set.mem_biUnion
      ⟨(deckMk φ a b • ofProd φ (x, y), ofProd φ (x, y)), ⟨hgzL, hzK⟩, by simp [diffY]⟩
      ⟨a, ⟨(deckMk φ a b • ofProd φ (x, y), ofProd φ (x, y)), ⟨hgzL, hzK⟩, by simp [diffX]⟩, rfl⟩
/-- `KleinDeckGroup φ` acts by continuous maps on `KleinCover φ`. -/
instance instContinuousConstSMulKleinDeckGroup :
    ContinuousConstSMul (KleinDeckGroup φ) (KleinCover φ) where
  continuous_const_smul g := by
    simp_rw [smul_def]
    exact (continuous_ofProd φ).comp
      ((((glIntAction (φ g.right)).continuous.comp
        ((continuous_ofProd_symm φ).fst)).add continuous_const).prodMk
          (((continuous_ofProd_symm φ).snd).add continuous_const))
/-- `KleinDeckGroup φ` acts by $C^n$ maps on `KleinCover φ` for every $n$. -/
instance instContMDiffConstSMulKleinDeckGroup {n : ℕ∞ω} :
    ContMDiffConstSMul 𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) n
      (KleinDeckGroup φ) (KleinCover φ) where
  contMDiff_const_smul g := by
    simp_rw [smul_def]
    have haff : ContDiff ℝ n
        (fun p : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂) ↦
          (glIntAction (φ g.right) p.1 + intVec (Multiplicative.toAdd g.left),
            p.2 + intVec (Multiplicative.toAdd g.right))) :=
      (((glIntAction (φ g.right)).contDiff.comp contDiff_fst).add contDiff_const).prodMk
        (contDiff_snd.add contDiff_const)
    exact (contMDiff_ofProd φ n).comp (haff.contMDiff.comp (contMDiff_ofProd_symm φ n))
end DeckAndCover
end GeneralizedKleinBottle

/-- The generalised Klein bottle $\mathbb{K}(k_1, k_2; \varphi)$, defined as the orbit space of
$\mathbb{R}^{k_1} \times \mathbb{R}^{k_2}$ under `GeneralizedKleinBottle.KleinDeckGroup φ`. -/
@[expose] def GeneralizedKleinBottle {k₁ k₂ : ℕ}
    (φ : Multiplicative (Fin k₂ → ℤ) →* Matrix.GeneralLinearGroup (Fin k₁) ℤ) : Type :=
  MulAction.orbitRel.Quotient
    (GeneralizedKleinBottle.KleinDeckGroup φ) (GeneralizedKleinBottle.KleinCover φ)

namespace GeneralizedKleinBottle
/-- The binary diagonal generalised Klein bottle $\mathbb{K}(k_1, k_2, B)$. -/
@[expose] def DiagonalKleinBottle {k₁ k₂ : ℕ} (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) : Type :=
  GeneralizedKleinBottle (diagonalKleinTwist B)
/-- Canonical quotient projection $\mathbb{R}^{k_1} \times \mathbb{R}^{k_2} \to
\mathbb{K}(k_1, k_2; \varphi)$. -/
@[expose] def quotientMk {k₁ k₂ : ℕ}
    (φ : Multiplicative (Fin k₂ → ℤ) →* Matrix.GeneralLinearGroup (Fin k₁) ℤ)
    (p : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) : GeneralizedKleinBottle φ :=
  Quotient.mk _ (ofProd φ p)
theorem quotientMk_def {k₁ k₂ : ℕ}
    (φ : Multiplicative (Fin k₂ → ℤ) →* Matrix.GeneralLinearGroup (Fin k₁) ℤ)
    (p : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) :
    quotientMk φ p = Quotient.mk (MulAction.orbitRel (KleinDeckGroup φ) (KleinCover φ))
      (ofProd φ p) := rfl
/-- Canonical quotient projection $\mathbb{R}^{k_1} \times \mathbb{R}^{k_2} \to
\mathbb{K}(k_1, k_2, B)$. -/
@[expose] def diagQuotientMk {k₁ k₂ : ℕ} (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    (p : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) : DiagonalKleinBottle B :=
  quotientMk (diagonalKleinTwist B) p
theorem diagQuotientMk_def {k₁ k₂ : ℕ} (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    (p : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) :
    diagQuotientMk B p = quotientMk (diagonalKleinTwist B) p := rfl

section QuotientManifold
variable {k₁ k₂ : ℕ}
  (φ : Multiplicative (Fin k₂ → ℤ) →* Matrix.GeneralLinearGroup (Fin k₁) ℤ)
  (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))

/-- Quotient topology on `GeneralizedKleinBottle φ`. -/
instance instTopologicalSpaceGeneralizedKleinBottle :
    TopologicalSpace (GeneralizedKleinBottle φ) :=
  inferInstanceAs (TopologicalSpace (MulAction.orbitRel.Quotient (KleinDeckGroup φ) (KleinCover φ)))
/-- `GeneralizedKleinBottle φ` is Hausdorff. -/
instance instT2SpaceGeneralizedKleinBottle : T2Space (GeneralizedKleinBottle φ) :=
  inferInstanceAs (T2Space (MulAction.orbitRel.Quotient (KleinDeckGroup φ) (KleinCover φ)))
/-- `GeneralizedKleinBottle φ` is second countable. -/
instance instSecondCountableTopologyGeneralizedKleinBottle :
    SecondCountableTopology (GeneralizedKleinBottle φ) :=
  ContinuousConstSMul.secondCountableTopology (Γ := KleinDeckGroup φ) (T := KleinCover φ)
/-- `GeneralizedKleinBottle φ` is path connected. -/
instance instPathConnectedSpaceGeneralizedKleinBottle :
    PathConnectedSpace (GeneralizedKleinBottle φ) :=
  inferInstanceAs
    (PathConnectedSpace (MulAction.orbitRel.Quotient (KleinDeckGroup φ) (KleinCover φ)))
/-- `GeneralizedKleinBottle φ` is connected. -/
instance instConnectedSpaceGeneralizedKleinBottle :
    ConnectedSpace (GeneralizedKleinBottle φ) := inferInstance
/-- Charted space structure on `GeneralizedKleinBottle φ`. -/
instance instChartedSpaceGeneralizedKleinBottle :
    ChartedSpace (EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂))
      (GeneralizedKleinBottle φ) :=
  inferInstanceAs
    (ChartedSpace (EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂))
      (MulAction.orbitRel.Quotient (KleinDeckGroup φ) (KleinCover φ)))
/-- $C^n$ manifold structure on `GeneralizedKleinBottle φ` via `TauCeti.instIsManifoldQuotient`. -/
instance instIsManifoldGeneralizedKleinBottle {n : ℕ∞ω} :
    IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) n
      (GeneralizedKleinBottle φ) :=
  TauCeti.instIsManifoldQuotient
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)))
    (n := n) (G := KleinDeckGroup φ) (M := KleinCover φ)

/-- Quotient topology on `DiagonalKleinBottle B`. -/
instance instTopologicalSpaceDiagonalKleinBottle :
    TopologicalSpace (DiagonalKleinBottle B) :=
  instTopologicalSpaceGeneralizedKleinBottle (diagonalKleinTwist B)
/-- `DiagonalKleinBottle B` is Hausdorff. -/
instance instT2SpaceDiagonalKleinBottle : T2Space (DiagonalKleinBottle B) :=
  instT2SpaceGeneralizedKleinBottle (diagonalKleinTwist B)
/-- `DiagonalKleinBottle B` is path connected. -/
instance instPathConnectedSpaceDiagonalKleinBottle : PathConnectedSpace (DiagonalKleinBottle B) :=
  instPathConnectedSpaceGeneralizedKleinBottle (diagonalKleinTwist B)
/-- `DiagonalKleinBottle B` is connected. -/
instance instConnectedSpaceDiagonalKleinBottle : ConnectedSpace (DiagonalKleinBottle B) :=
  instConnectedSpaceGeneralizedKleinBottle (diagonalKleinTwist B)
/-- `DiagonalKleinBottle B` is second countable. -/
instance instSecondCountableTopologyDiagonalKleinBottle :
    SecondCountableTopology (DiagonalKleinBottle B) :=
  instSecondCountableTopologyGeneralizedKleinBottle (diagonalKleinTwist B)
/-- Charted space structure on `DiagonalKleinBottle B`. -/
instance instChartedSpaceDiagonalKleinBottle :
    ChartedSpace (EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂))
      (DiagonalKleinBottle B) :=
  instChartedSpaceGeneralizedKleinBottle (diagonalKleinTwist B)
/-- $C^n$ manifold structure on `DiagonalKleinBottle B`. -/
instance instIsManifoldDiagonalKleinBottle {n : ℕ∞ω} :
    IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) n
      (DiagonalKleinBottle B) :=
  instIsManifoldGeneralizedKleinBottle (diagonalKleinTwist B)

/-- Every point of `GeneralizedKleinBottle φ` has a Euclidean representative. -/
theorem quotientMk_surjective : Function.Surjective (quotientMk φ) := fun z ↦ by
  obtain ⟨w, rfl⟩ := Quotient.mk_surjective z; exact ⟨(ofProd φ).symm w, rfl⟩

/-- The quotient projection `quotientMk φ` is continuous. -/
theorem continuous_quotientMk : Continuous (quotientMk φ) :=
  continuous_quot_mk.comp (continuous_ofProd φ)

/-- Two points of $\mathbb{R}^{k_1} \times \mathbb{R}^{k_2}$ map to the same point in
`GeneralizedKleinBottle φ` if and only if they lie in the same `KleinDeckGroup φ`-orbit. -/
theorem quotientMk_eq_iff {x₁ x₂ : EuclideanSpace ℝ (Fin k₁)}
    {y₁ y₂ : EuclideanSpace ℝ (Fin k₂)} :
    quotientMk φ (x₁, y₁) = quotientMk φ (x₂, y₂) ↔
      ∃ (a : Fin k₁ → ℤ) (b : Fin k₂ → ℤ),
        x₂ = glIntAction (φ (Multiplicative.ofAdd b)) x₁ + intVec a ∧
          y₂ = y₁ + intVec b := by
  change Quotient.mk (MulAction.orbitRel (KleinDeckGroup φ) (KleinCover φ)) (ofProd φ (x₁, y₁)) =
      Quotient.mk (MulAction.orbitRel (KleinDeckGroup φ) (KleinCover φ)) (ofProd φ (x₂, y₂)) ↔ _
  rw [eq_comm, Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨a, b, rfl⟩ := deckMk_surjective φ g
    have h := congrArg (ofProd φ).symm hg
    simp only [deckMk_smul_ofProd, Equiv.symm_apply_apply, Prod.mk.injEq] at h
    exact ⟨a, b, h.1.symm, h.2.symm⟩
  · rintro ⟨a, b, rfl, rfl⟩; exact ⟨deckMk φ a b, rfl⟩

theorem diagQuotientMk_eq_iff {x₁ x₂ : EuclideanSpace ℝ (Fin k₁)}
    {y₁ y₂ : EuclideanSpace ℝ (Fin k₂)} :
    diagQuotientMk B (x₁, y₁) = diagQuotientMk B (x₂, y₂) ↔
      ∃ (a : Fin k₁ → ℤ) (b : Fin k₂ → ℤ),
        x₂ = glIntAction (diagonalKleinTwist B (Multiplicative.ofAdd b)) x₁ + intVec a ∧
          y₂ = y₁ + intVec b :=
  quotientMk_eq_iff (diagonalKleinTwist B)

/-- Closed unit cube $[0, 1]^d \subseteq \mathbb{R}^d$ in `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def unitClosedCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}
theorem unitClosedCube_def (d : ℕ) : unitClosedCube d = {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} := rfl
@[simp, grind =] theorem mem_unitClosedCube_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitClosedCube d ↔ ∀ i, x i ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

/-- Half-open unit cube $[0, 1)^d \subseteq \mathbb{R}^d$ in `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def unitHalfOpenCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Set.Ico (0 : ℝ) 1}
theorem unitHalfOpenCube_def (d : ℕ) :
    unitHalfOpenCube d = {x | ∀ i, x i ∈ Set.Ico (0 : ℝ) 1} := rfl
@[simp, grind =] theorem mem_unitHalfOpenCube_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitHalfOpenCube d ↔ ∀ i, x i ∈ Set.Ico (0 : ℝ) 1 := Iff.rfl
private lemma add_neg_floor_mem_unitHalfOpenCube {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    v + intVec (fun i ↦ -⌊v i⌋) ∈ unitHalfOpenCube d := fun i ↦
  ⟨by simp only [PiLp.add_apply, intVec_apply, Int.cast_neg]; linarith [Int.floor_le (v i)],
   by simp only [PiLp.add_apply, intVec_apply, Int.cast_neg]; linarith [Int.lt_floor_add_one (v i)]⟩
private lemma eq_zero_of_mem_Ico_add_int {r s : ℝ} {m : ℤ}
    (hr : r ∈ Set.Ico (0 : ℝ) 1) (hs : s ∈ Set.Ico (0 : ℝ) 1) (h : r = s + m) : m = 0 := by
  have h1 : (-1 : ℤ) < m := by exact_mod_cast (by linarith [hr.1, hs.2] : (-1 : ℝ) < m)
  have h2 : m < (1 : ℤ) := by exact_mod_cast (by linarith [hr.2, hs.1] : (m : ℝ) < 1)
  omega
/-- Every orbit in `GeneralizedKleinBottle φ` has a unique representative in
$[0, 1)^{k_1} \times [0, 1)^{k_2}$. -/
theorem existsUnique_mem_unitHalfOpenCube_quotientMk_eq (z : GeneralizedKleinBottle φ) :
    ∃! p : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂),
      p ∈ unitHalfOpenCube k₁ ×ˢ unitHalfOpenCube k₂ ∧ quotientMk φ p = z := by
  obtain ⟨⟨x₀, y₀⟩, hz⟩ := quotientMk_surjective φ z
  let b₀ : Fin k₂ → ℤ := fun j ↦ -⌊y₀ j⌋
  let x₁ : EuclideanSpace ℝ (Fin k₁) := glIntAction (φ (Multiplicative.ofAdd b₀)) x₀
  let a₀ : Fin k₁ → ℤ := fun i ↦ -⌊x₁ i⌋
  have hx_mem : x₁ + intVec a₀ ∈ unitHalfOpenCube k₁ := add_neg_floor_mem_unitHalfOpenCube x₁
  have hy_mem : y₀ + intVec b₀ ∈ unitHalfOpenCube k₂ := add_neg_floor_mem_unitHalfOpenCube y₀
  have hrep : quotientMk φ (x₁ + intVec a₀, y₀ + intVec b₀) = z :=
    (((quotientMk_eq_iff φ).mpr ⟨a₀, b₀, rfl, rfl⟩).symm).trans hz
  refine ⟨(x₁ + intVec a₀, y₀ + intVec b₀), ⟨⟨hx_mem, hy_mem⟩, hrep⟩, ?_⟩
  rintro ⟨x₂, y₂⟩ ⟨⟨hx₂, hy₂⟩, hq⟩
  obtain ⟨a, b, hx_eq, hy_eq⟩ := (quotientMk_eq_iff φ).mp (hq.trans hrep.symm)
  have hb : b = 0 := funext fun j ↦ eq_zero_of_mem_Ico_add_int (hy_mem j) (hy₂ j)
    (by simpa using congrArg (fun v ↦ v j) hy_eq)
  subst hb; simp only [ofAdd_zero, map_one, glIntAction_one, ContinuousLinearEquiv.refl_apply,
    intVec_zero, add_zero] at hx_eq hy_eq
  have ha : a = 0 := funext fun i ↦ eq_zero_of_mem_Ico_add_int (hx_mem i) (hx₂ i)
    (by simpa using congrArg (fun v ↦ v i) hx_eq)
  subst ha; simp only [intVec_zero, add_zero] at hx_eq; exact Prod.ext hx_eq.symm hy_eq.symm
/-- The closed unit cube $[0, 1]^{k_1} \times [0, 1]^{k_2}$ surjects onto
`GeneralizedKleinBottle φ` under `quotientMk φ`. -/
theorem image_quotientMk_unitClosedCube :
    quotientMk φ '' (unitClosedCube k₁ ×ˢ unitClosedCube k₂) = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun z ↦ ?_
  obtain ⟨⟨x, y⟩, ⟨⟨hx, hy⟩, rfl⟩, -⟩ := existsUnique_mem_unitHalfOpenCube_quotientMk_eq φ z
  exact ⟨(x, y), ⟨fun i ↦ Set.Ico_subset_Icc_self (hx i),
    fun j ↦ Set.Ico_subset_Icc_self (hy j)⟩, rfl⟩
private lemma isCompact_unitClosedCube (d : ℕ) : IsCompact (unitClosedCube d) := by
  have himg : unitClosedCube d =
      (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ''
        (Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) := by
    ext x
    exact ⟨fun hx ↦ ⟨x.ofLp, fun i _ ↦ hx i, rfl⟩, fun ⟨v, hv, h⟩ i ↦ h ▸ hv i (Set.mem_univ i)⟩
  rw [himg]; exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)
/-- `GeneralizedKleinBottle φ` is compact. -/
instance instCompactSpaceGeneralizedKleinBottle : CompactSpace (GeneralizedKleinBottle φ) := by
  rw [← isCompact_univ_iff, ← image_quotientMk_unitClosedCube φ]
  exact ((isCompact_unitClosedCube k₁).prod (isCompact_unitClosedCube k₂)).image
    (continuous_quotientMk φ)
/-- `DiagonalKleinBottle B` is compact. -/
instance instCompactSpaceDiagonalKleinBottle : CompactSpace (DiagonalKleinBottle B) :=
  instCompactSpaceGeneralizedKleinBottle (diagonalKleinTwist B)

/-- The orbit projection `KleinCover φ → GeneralizedKleinBottle φ` is a regular quotient covering
map with deck group `KleinDeckGroup φ`. -/
theorem isQuotientCoveringMap_orbitQuotientMk :
    IsQuotientCoveringMap
      (Quotient.mk (MulAction.orbitRel (KleinDeckGroup φ) (KleinCover φ)) :
        KleinCover φ → GeneralizedKleinBottle φ) (KleinDeckGroup φ) :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
    (G := KleinDeckGroup φ) (E := KleinCover φ)
/-- The Euclidean projection `quotientMk φ` is an open quotient map. -/
theorem isOpenQuotientMap_quotientMk : IsOpenQuotientMap (quotientMk φ) :=
  (isQuotientCoveringMap_orbitQuotientMk φ).isOpenQuotientMap.comp
    ({ toEquiv := ofProd φ, continuous_toFun := continuous_ofProd φ,
       continuous_invFun := continuous_ofProd_symm φ } : _ ≃ₜ _).isOpenQuotientMap
/-- The Euclidean projection `quotientMk φ` is a quotient map. -/
theorem isQuotientMap_quotientMk : IsQuotientMap (quotientMk φ) :=
  (isOpenQuotientMap_quotientMk φ).isQuotientMap
/-- Universal property of `GeneralizedKleinBottle φ`: a deck-invariant function on
$\mathbb{R}^{k_1} \times \mathbb{R}^{k_2}$ descends to `GeneralizedKleinBottle φ`. -/
@[expose] def lift {β : Sort*} (f : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂) → β)
    (hf : ∀ (a : Fin k₁ → ℤ) (b : Fin k₂ → ℤ)
      (x : EuclideanSpace ℝ (Fin k₁)) (y : EuclideanSpace ℝ (Fin k₂)),
      f (glIntAction (φ (Multiplicative.ofAdd b)) x + intVec a, y + intVec b) = f (x, y)) :
    GeneralizedKleinBottle φ → β :=
  Quotient.lift (fun z : KleinCover φ ↦ f ((ofProd φ).symm z)) fun z₁ z₂ hz ↦ by
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp hz
    obtain ⟨a, b, rfl⟩ := deckMk_surjective φ g
    obtain ⟨⟨x, y⟩, rfl⟩ := (ofProd φ).surjective z₂
    exact hf a b x y
@[simp] theorem lift_quotientMk {β : Sort*}
    (f : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂) → β)
    (hf : ∀ (a : Fin k₁ → ℤ) (b : Fin k₂ → ℤ)
      (x : EuclideanSpace ℝ (Fin k₁)) (y : EuclideanSpace ℝ (Fin k₂)),
      f (glIntAction (φ (Multiplicative.ofAdd b)) x + intVec a, y + intVec b) = f (x, y))
    (p : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) :
    lift φ f hf (quotientMk φ p) = f p := rfl
/-- A continuous deck-invariant map descends to a continuous map on `GeneralizedKleinBottle φ`. -/
theorem continuous_lift {β : Type*} [TopologicalSpace β]
    {f : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂) → β}
    (hf : ∀ (a : Fin k₁ → ℤ) (b : Fin k₂ → ℤ)
      (x : EuclideanSpace ℝ (Fin k₁)) (y : EuclideanSpace ℝ (Fin k₂)),
      f (glIntAction (φ (Multiplicative.ofAdd b)) x + intVec a, y + intVec b) = f (x, y))
    (hc : Continuous f) : Continuous (lift φ f hf) :=
  (isQuotientMap_quotientMk φ).continuous_iff.mpr hc
/-- Pulling back any function $f : \mathbb{K}(k_1, k_2; \varphi) \to \beta$ along `quotientMk φ`
yields a deck-invariant function on $\mathbb{R}^{k_1} \times \mathbb{R}^{k_2}$. -/
theorem comp_quotientMk_deck_invariant {β : Sort*} (f : GeneralizedKleinBottle φ → β)
    (a : Fin k₁ → ℤ) (b : Fin k₂ → ℤ)
    (x : EuclideanSpace ℝ (Fin k₁)) (y : EuclideanSpace ℝ (Fin k₂)) :
    (f ∘ quotientMk φ) (glIntAction (φ (Multiplicative.ofAdd b)) x + intVec a, y + intVec b) =
      (f ∘ quotientMk φ) (x, y) :=
  congrArg f ((quotientMk_eq_iff φ).mpr ⟨a, b, rfl, rfl⟩).symm
/-- Pulling back any function $f : \mathbb{K}(k_1, k_2, B) \to \beta$ along `diagQuotientMk B`
yields a deck-invariant function on $\mathbb{R}^{k_1} \times \mathbb{R}^{k_2}$. -/
theorem comp_diagQuotientMk_deck_invariant {β : Sort*} (f : DiagonalKleinBottle B → β)
    (a : Fin k₁ → ℤ) (b : Fin k₂ → ℤ)
    (x : EuclideanSpace ℝ (Fin k₁)) (y : EuclideanSpace ℝ (Fin k₂)) :
    (f ∘ diagQuotientMk B)
        (glIntAction (diagonalKleinTwist B (Multiplicative.ofAdd b)) x + intVec a, y + intVec b) =
      (f ∘ diagQuotientMk B) (x, y) :=
  comp_quotientMk_deck_invariant (diagonalKleinTwist B) f a b x y
/-- Descending the pullback $f \circ \mathrm{quotientMk}\,\varphi$ via `lift` recovers $f$. -/
@[simp] theorem lift_comp_quotientMk {β : Sort*} (f : GeneralizedKleinBottle φ → β)
    (hf : ∀ (a : Fin k₁ → ℤ) (b : Fin k₂ → ℤ)
      (x : EuclideanSpace ℝ (Fin k₁)) (y : EuclideanSpace ℝ (Fin k₂)),
      (f ∘ quotientMk φ) (glIntAction (φ (Multiplicative.ofAdd b)) x + intVec a, y + intVec b) =
        (f ∘ quotientMk φ) (x, y)) :
    lift φ (f ∘ quotientMk φ) hf = f :=
  (quotientMk_surjective φ).injective_comp_right (funext (lift_quotientMk φ (f ∘ quotientMk φ) hf))
/-- Unique universal-cover lift characterization (Eq. (17)): a map
$F : \mathbb{R}^{k_1} \times \mathbb{R}^{k_2} \to \beta$ factors uniquely through `quotientMk φ`
if and only if $F$ is deck-invariant. -/
theorem existsUnique_comp_quotientMk_eq_iff {β : Sort*}
    {F : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂) → β} :
    (∃! f : GeneralizedKleinBottle φ → β, f ∘ quotientMk φ = F) ↔
      ∀ (a : Fin k₁ → ℤ) (b : Fin k₂ → ℤ)
        (x : EuclideanSpace ℝ (Fin k₁)) (y : EuclideanSpace ℝ (Fin k₂)),
        F (glIntAction (φ (Multiplicative.ofAdd b)) x + intVec a, y + intVec b) = F (x, y) := by
  refine ⟨fun ⟨f, hf, _⟩ a b x y ↦ ?_, fun hF ↦ ⟨lift φ F hF, funext (lift_quotientMk φ F hF),
    fun f hf ↦ (quotientMk_surjective φ).injective_comp_right
      (hf.trans (funext (lift_quotientMk φ F hF)).symm)⟩⟩
  rw [← hf]; exact comp_quotientMk_deck_invariant φ f a b x y
/-- Binary diagonal universal-cover lift characterization (Eq. (17)): a map
$F : \mathbb{R}^{k_1} \times \mathbb{R}^{k_2} \to \beta$ factors uniquely through
`diagQuotientMk B` if and only if $F$ is deck-invariant. -/
theorem existsUnique_comp_diagQuotientMk_eq_iff {β : Sort*}
    {F : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂) → β} :
    (∃! f : DiagonalKleinBottle B → β, f ∘ diagQuotientMk B = F) ↔
      ∀ (a : Fin k₁ → ℤ) (b : Fin k₂ → ℤ)
        (x : EuclideanSpace ℝ (Fin k₁)) (y : EuclideanSpace ℝ (Fin k₂)),
        F (glIntAction (diagonalKleinTwist B (Multiplicative.ofAdd b)) x + intVec a,
          y + intVec b) = F (x, y) :=
  existsUnique_comp_quotientMk_eq_iff (diagonalKleinTwist B)
/-- The Euclidean projection `quotientMk φ` is a covering map. -/
theorem isCoveringMap_quotientMk : IsCoveringMap (quotientMk φ) :=
  isCoveringMap_iff_isCoveringMapOn_univ.mpr <|
    (isQuotientCoveringMap_orbitQuotientMk φ).isCoveringMap.isCoveringMapOn.comp_homeomorph
      { toEquiv := ofProd φ, continuous_toFun := continuous_ofProd φ,
        continuous_invFun := continuous_ofProd_symm φ }
/-- The Euclidean projection `quotientMk φ` is a $C^n$ local diffeomorphism for every $n$. -/
theorem isLocalDiffeomorph_quotientMk (n : ℕ∞ω) :
    IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂))
      𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) n (quotientMk φ) := fun p ↦
  (isLocalDiffeomorph_ofProd φ n p).comp _ _
    (TauCeti.isLocalDiffeomorph_quotientMk
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)))
      (n := n) (G := KleinDeckGroup φ) (M := KleinCover φ) _)
/-- The Euclidean projection `quotientMk φ` is $C^n$ for every $n$. -/
theorem contMDiff_quotientMk (n : ℕ∞ω) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂))
      𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) n (quotientMk φ) :=
  (isLocalDiffeomorph_quotientMk φ n).contMDiff

/-- Restricted action of `KleinDeckGroup φ` on the fiber over $z$. -/
instance instMulActionFiber (z : GeneralizedKleinBottle φ) :
    MulAction (KleinDeckGroup φ)
      {w : KleinCover φ // (Quotient.mk (MulAction.orbitRel (KleinDeckGroup φ) (KleinCover φ)) w :
        GeneralizedKleinBottle φ) = z} where
  smul g w := ⟨g • w.1,
    (Quotient.sound (s := MulAction.orbitRel (KleinDeckGroup φ) (KleinCover φ)) ⟨g, rfl⟩).trans
      w.2⟩
  one_smul w := Subtype.ext (one_smul _ w.1)
  mul_smul g₁ g₂ w := Subtype.ext (mul_smul g₁ g₂ w.1)
/-- `KleinDeckGroup φ` acts transitively on every fiber over `GeneralizedKleinBottle φ`. -/
instance instIsPretransitiveFiber (z : GeneralizedKleinBottle φ) :
    MulAction.IsPretransitive (KleinDeckGroup φ)
      {w : KleinCover φ // (Quotient.mk (MulAction.orbitRel (KleinDeckGroup φ) (KleinCover φ)) w :
        GeneralizedKleinBottle φ) = z} where
  exists_smul_eq w₁ w₂ := by
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp
      (Quotient.exact (s := MulAction.orbitRel (KleinDeckGroup φ) (KleinCover φ))
        (w₂.2.trans w₁.2.symm))
    exact ⟨g, Subtype.ext hg⟩
/-- `KleinDeckGroup φ` acts freely on every fiber over `GeneralizedKleinBottle φ`. -/
instance instIsCancelSMulFiber (z : GeneralizedKleinBottle φ) :
    IsCancelSMul (KleinDeckGroup φ)
      {w : KleinCover φ // (Quotient.mk (MulAction.orbitRel (KleinDeckGroup φ) (KleinCover φ)) w :
        GeneralizedKleinBottle φ) = z} where
  left_cancel' g _ _ h := smul_left_cancel g h
  right_cancel' g₁ g₂ w h := IsCancelSMul.right_cancel' g₁ g₂ w.1 (congrArg Subtype.val h)

/-- Two points in `KleinCover φ` lie in the same fiber if and only if a unique deck transformation
carries the first to the second. -/
theorem existsUnique_smul_eq_of_orbitQuotientMk_eq {w₁ w₂ : KleinCover φ}
    (h : (Quotient.mk (MulAction.orbitRel (KleinDeckGroup φ) (KleinCover φ)) w₁ :
      GeneralizedKleinBottle φ) =
      Quotient.mk (MulAction.orbitRel (KleinDeckGroup φ) (KleinCover φ)) w₂) :
    ∃! g : KleinDeckGroup φ, g • w₁ = w₂ := by
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp
    (Quotient.exact (s := MulAction.orbitRel (KleinDeckGroup φ) (KleinCover φ)) h.symm)
  exact ⟨g, hg, fun g' hg' ↦ IsCancelSMul.right_cancel' g' g w₁ (hg'.trans hg.symm)⟩

/-- Two Euclidean points have the same `quotientMk φ` only via a unique deck pair $(a, b)$. -/
theorem existsUnique_deck_of_quotientMk_eq
    {x₁ x₂ : EuclideanSpace ℝ (Fin k₁)} {y₁ y₂ : EuclideanSpace ℝ (Fin k₂)}
    (h : quotientMk φ (x₁, y₁) = quotientMk φ (x₂, y₂)) :
    ∃! ab : (Fin k₁ → ℤ) × (Fin k₂ → ℤ),
      x₂ = glIntAction (φ (Multiplicative.ofAdd ab.2)) x₁ + intVec ab.1 ∧
        y₂ = y₁ + intVec ab.2 := by
  obtain ⟨g, hg, huniq⟩ := existsUnique_smul_eq_of_orbitQuotientMk_eq φ h
  obtain ⟨a, b, rfl⟩ := deckMk_surjective φ g
  have hab := congrArg (ofProd φ).symm hg
  simp only [deckMk_smul_ofProd, Equiv.symm_apply_apply, Prod.mk.injEq] at hab
  refine ⟨(a, b), ⟨hab.1.symm, hab.2.symm⟩, fun ⟨a', b'⟩ ⟨hx', hy'⟩ ↦ ?_⟩
  have hg' : deckMk φ a' b' • ofProd φ (x₁, y₁) = ofProd φ (x₂, y₂) := by
    rw [deckMk_smul_ofProd, hx', hy']
  have heq := (deckMk_inj φ).mp (huniq (deckMk φ a' b') hg')
  exact Prod.ext heq.1 heq.2

end QuotientManifold

/-! ### Symmetry relation, printed equivalence erratum, special cases, and coordinate swap -/

/-- Symmetry relation $[x + a, y + b] = [\varphi(b) x, y]$ when $\forall g,\; \varphi(g)^2 = 1$. -/
theorem quotientMk_add_intVec_of_sq_eq_one {k₁ k₂ : ℕ}
    (φ : Multiplicative (Fin k₂ → ℤ) →* Matrix.GeneralLinearGroup (Fin k₁) ℤ)
    (hφ : ∀ g, φ g ^ 2 = 1) (x : EuclideanSpace ℝ (Fin k₁)) (y : EuclideanSpace ℝ (Fin k₂))
    (a : Fin k₁ → ℤ) (b : Fin k₂ → ℤ) :
    quotientMk φ (x + intVec a, y + intVec b) =
      quotientMk φ (glIntAction (φ (Multiplicative.ofAdd b)) x, y) := by
  have hinv : φ (Multiplicative.ofAdd (-b)) = φ (Multiplicative.ofAdd b) := by
    rw [ofAdd_neg, map_inv]
    exact inv_eq_of_mul_eq_one_right (by simpa [sq] using hφ (Multiplicative.ofAdd b))
  rw [← hinv]
  refine (quotientMk_eq_iff φ).mpr ⟨-((φ (Multiplicative.ofAdd (-b))).1.mulVec a), -b, ?_, by simp⟩
  rw [map_add, glIntAction_intVec, intVec_neg, add_assoc, add_neg_cancel, add_zero]
/-- Symmetry relation $[x + a, y + b] = [\varphi_B(b) x, y]$ on `DiagonalKleinBottle B`. -/
@[simp] theorem diagQuotientMk_add_intVec {k₁ k₂ : ℕ} (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    (x : EuclideanSpace ℝ (Fin k₁)) (y : EuclideanSpace ℝ (Fin k₂))
    (a : Fin k₁ → ℤ) (b : Fin k₂ → ℤ) :
    diagQuotientMk B (x + intVec a, y + intVec b) =
      diagQuotientMk B (glIntAction (diagonalKleinTwist B (Multiplicative.ofAdd b)) x, y) :=
  quotientMk_add_intVec_of_sq_eq_one (diagonalKleinTwist B) (diagonalKleinTwist_sq B) x y a b
/-- Literal binary relation for the printed two-sided formula
$(x + a, y + b) \sim (\varphi(b) x + a, y + b)$. -/
def printedEquivRel {k₁ k₂ : ℕ}
    (φ : Multiplicative (Fin k₂ → ℤ) →* Matrix.GeneralLinearGroup (Fin k₁) ℤ)
    (p₁ p₂ : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) : Prop :=
  ∃ (a : Fin k₁ → ℤ) (b : Fin k₂ → ℤ) (x : EuclideanSpace ℝ (Fin k₁))
    (y : EuclideanSpace ℝ (Fin k₂)),
    p₁ = (x + intVec a, y + intVec b) ∧
      p₂ = (glIntAction (φ (Multiplicative.ofAdd b)) x + intVec a, y + intVec b)
theorem printedEquivRel_def {k₁ k₂ : ℕ}
    (φ : Multiplicative (Fin k₂ → ℤ) →* Matrix.GeneralLinearGroup (Fin k₁) ℤ)
    (p₁ p₂ : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) :
    printedEquivRel φ p₁ p₂ ↔
      ∃ (a : Fin k₁ → ℤ) (b : Fin k₂ → ℤ) (x : EuclideanSpace ℝ (Fin k₁))
        (y : EuclideanSpace ℝ (Fin k₂)),
        p₁ = (x + intVec a, y + intVec b) ∧
          p₂ = (glIntAction (φ (Multiplicative.ofAdd b)) x + intVec a, y + intVec b) := Iff.rfl
/-- On $\mathbb{K}(1, 1, (1))$, $(0, 0)$ and $(0, 1)$ represent the same point in the quotient. -/
theorem diagQuotientMk_standard_zero_eq_one_snd :
    diagQuotientMk (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : ZMod 2)) (0, 0) =
      diagQuotientMk (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : ZMod 2))
        (0, intVec (fun _ ↦ 1)) :=
  (diagQuotientMk_eq_iff _).mpr ⟨0, fun _ ↦ 1, by simp, by simp⟩
/-- On $\mathbb{K}(1, 1, (1))$, $(0, 0)$ and $(0, 1)$ do not satisfy `printedEquivRel`. -/
theorem not_printedEquivRel_standard_zero_one_snd :
    ¬ printedEquivRel
        (diagonalKleinTwist (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : ZMod 2)))
        (0, 0) (0, intVec (fun _ ↦ 1)) := by
  rintro ⟨_, b, _, y, hp₁, hp₂⟩
  have h01 : (0 : ℝ) = 1 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0)
      ((congrArg Prod.snd hp₁).trans (congrArg Prod.snd hp₂).symm)
  norm_num at h01
/-- On $\mathbb{K}(1, 1, (1))$, $(1/4, 1)$ and $(-1/4, 1)$ satisfy `printedEquivRel`. -/
theorem printedEquivRel_standard_quarter :
    printedEquivRel
      (diagonalKleinTwist (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : ZMod 2)))
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 4 : ℝ)), intVec 1)
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ (-1 / 4 : ℝ)), intVec 1) := by
  refine ⟨0, 1, WithLp.toLp 2 (fun _ ↦ (1 / 4 : ℝ)), 0, by simp, Prod.ext ?_ (by simp)⟩
  ext i; obtain rfl := Subsingleton.elim i 0
  rw [intVec_zero, add_zero, glIntAction_diagonalKleinTwist_apply_ite]
  have h1 : (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : ZMod 2)).mulVec
      (fun j ↦ ((1 : Fin 1 → ℤ) j : ZMod 2)) 0 = 1 := rfl
  rw [h1]; norm_num
/-- On $\mathbb{K}(1, 1, (1))$, $(1/4, 1)$ and $(-1/4, 1)$ have distinct `diagQuotientMk`. -/
theorem diagQuotientMk_standard_quarter_ne :
    diagQuotientMk (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : ZMod 2))
        (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 4 : ℝ)), intVec 1) ≠
      diagQuotientMk (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : ZMod 2))
        (WithLp.toLp 2 (fun _ : Fin 1 ↦ (-1 / 4 : ℝ)), intVec 1) := by
  intro h; obtain ⟨a, b, hx, hy⟩ := (diagQuotientMk_eq_iff _).mp h
  have hb : b = 0 := by simpa using hy.symm
  subst hb; simp only [ofAdd_zero, map_one, glIntAction_one, ContinuousLinearEquiv.refl_apply] at hx
  have hx0 : (-1 / 4 : ℝ) = (1 / 4 : ℝ) + (a 0 : ℝ) := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hx
  have ha2 : (2 * a 0 : ℤ) = -1 := Int.cast_injective (α := ℝ) (by push_cast; linarith [hx0])
  omega

/-! #### Special cases and coordinate-swap Klein bottle -/

/-- When $k_2 = 0$, $\mathbb{K}(k_1, 0; \varphi)$ is homeomorphic to `UnitAddTorus (Fin k₁)`. -/
@[expose] def homeomorphUnitAddTorusZero {k₁ : ℕ}
    (φ : Multiplicative (Fin 0 → ℤ) →* Matrix.GeneralLinearGroup (Fin k₁) ℤ) :
    GeneralizedKleinBottle φ ≃ₜ UnitAddTorus (Fin k₁) :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective
      (lift φ (fun p i ↦ (p.1 i : UnitAddCircle)) fun a b x _ ↦ by
        rw [Subsingleton.elim b 0, ofAdd_zero, map_one, glIntAction_one,
          ContinuousLinearEquiv.refl_apply]; ext i; simp)
      ⟨fun z₁ z₂ h ↦ by
        obtain ⟨⟨x₁, y₁⟩, rfl⟩ := quotientMk_surjective φ z₁
        obtain ⟨⟨x₂, y₂⟩, rfl⟩ := quotientMk_surjective φ z₂
        simp only [lift_quotientMk] at h
        have ha_ex : ∀ i : Fin k₁, ∃ m : ℤ, x₂ i = x₁ i + (m : ℝ) := fun i ↦ by
          obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp
            (QuotientAddGroup.eq.mp (congrFun h i))
          exact ⟨m, by rw [zsmul_one] at hm; linarith⟩
        choose a ha using ha_ex
        refine (quotientMk_eq_iff φ).mpr ⟨a, 0, ?_, by ext j; exact Fin.elim0 j⟩
        rw [ofAdd_zero, map_one, glIntAction_one, ContinuousLinearEquiv.refl_apply]
        ext i; simpa using ha i,
        fun u ↦ by
          choose t ht using fun i ↦ QuotientAddGroup.mk_surjective (u i)
          exact ⟨quotientMk φ (WithLp.toLp 2 t, 0), funext ht⟩⟩)
    ((isQuotientMap_quotientMk φ).continuous_iff.mpr <| continuous_pi fun i ↦
      (AddCircle.continuous_mk' 1).comp ((PiLp.continuous_apply 2 _ i).comp continuous_fst))
@[simp] theorem homeomorphUnitAddTorusZero_quotientMk {k₁ : ℕ}
    (φ : Multiplicative (Fin 0 → ℤ) →* Matrix.GeneralLinearGroup (Fin k₁) ℤ)
    (x : EuclideanSpace ℝ (Fin k₁)) (y : EuclideanSpace ℝ (Fin 0)) (i : Fin k₁) :
    homeomorphUnitAddTorusZero φ (quotientMk φ (x, y)) i = (x i : UnitAddCircle) := rfl
@[simp] theorem homeomorphUnitAddTorusZero_symm_coe {k₁ : ℕ}
    (φ : Multiplicative (Fin 0 → ℤ) →* Matrix.GeneralLinearGroup (Fin k₁) ℤ)
    (x : EuclideanSpace ℝ (Fin k₁)) :
    (homeomorphUnitAddTorusZero φ).symm (fun i ↦ (x i : UnitAddCircle)) =
      quotientMk φ (x, 0) :=
  (homeomorphUnitAddTorusZero φ).injective (by ext i; simp)

private lemma homeomorph_neg_unitAddCircle_zpow (n : ℤ) (s : ℝ) :
    ((Homeomorph.neg UnitAddCircle ^ n) (s : UnitAddCircle)) =
      (((-1 : ℝ) ^ n * s : ℝ) : UnitAddCircle) := by
  have h1 := zpow_eq_ite_even_of_sq_eq_one (g := Homeomorph.neg UnitAddCircle)
    (by ext u; simp [sq]) n
  have h2 := congrArg (fun u : ℝˣ ↦ (u : ℝ))
    (zpow_eq_ite_even_of_sq_eq_one (g := (-1 : ℝˣ)) (by ext; norm_num) n)
  simp only [Units.val_zpow_eq_zpow_val, apply_ite (Units.val : ℝˣ → ℝ),
    Units.val_one, Units.val_neg] at h2
  rw [h1, h2]; split_ifs
  · simp
  · change -(s : UnitAddCircle) = ((-1 * s : ℝ) : UnitAddCircle)
    rw [neg_one_mul, AddCircle.coe_neg]

private lemma standard_mulVec_apply (b : Fin 1 → ℤ) (i : Fin 1) :
    (((Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : ZMod 2)).map ZMod.val).map Nat.cast).mulVec
      b i = b 0 := by
  fin_cases i
  have hval : ZMod.val (1 : ZMod 2) = 1 := rfl
  simp [Matrix.mulVec, dotProduct, hval]

/-- Homeomorphism between the standard $2$-dimensional Klein bottle $\mathbb{K}(1, 1, (1))$ and
`TauCeti.MappingTorus (Homeomorph.neg UnitAddCircle)`. -/
@[expose] def standardKleinBottleHomeomorphMappingTorus :
    DiagonalKleinBottle (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : ZMod 2)) ≃ₜ
      TauCeti.MappingTorus (Homeomorph.neg UnitAddCircle) where
  toFun := lift (diagonalKleinTwist (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : ZMod 2)))
    (fun p ↦ TauCeti.MappingTorus.mk (Homeomorph.neg UnitAddCircle) (p.1 0 : UnitAddCircle) (p.2 0))
    fun a b x y ↦ by
      have hx0 : ((glIntAction (diagonalKleinTwist
          (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : ZMod 2))
          (Multiplicative.ofAdd b)) x + intVec a) 0 : UnitAddCircle) =
          (Homeomorph.neg UnitAddCircle ^ (b 0)) (x 0 : UnitAddCircle) := by
        rw [PiLp.add_apply, glIntAction_diagonalKleinTwist_apply, standard_mulVec_apply,
          intVec_apply, homeomorph_neg_unitAddCircle_zpow]; simp
      rw [hx0]
      exact TauCeti.MappingTorus.mk_vadd (Homeomorph.neg UnitAddCircle)
        (b 0) (x 0 : UnitAddCircle) (y 0)
  invFun := TauCeti.MappingTorus.lift (Homeomorph.neg UnitAddCircle)
    (fun p : UnitAddCircle × ℝ ↦ Quotient.liftOn p.1
      (fun s : ℝ ↦ diagQuotientMk (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : ZMod 2))
        (WithLp.toLp 2 (fun _ ↦ s), WithLp.toLp 2 (fun _ ↦ p.2)))
      fun s₁ s₂ hs ↦ by
        obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.leftRel_apply.mp hs)
        refine (diagQuotientMk_eq_iff _).mpr ⟨fun _ ↦ m, 0, ?_, by simp⟩
        ext i; fin_cases i
        simp only [ofAdd_zero, map_one, glIntAction_one, ContinuousLinearEquiv.refl_apply,
          PiLp.add_apply, intVec_apply]
        rw [zsmul_one] at hm; change s₂ = s₁ + (m : ℝ); linarith)
    fun n u t ↦ by
      obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective u
      rw [homeomorph_neg_unitAddCircle_zpow]; symm
      refine (diagQuotientMk_eq_iff _).mpr ⟨0, fun _ ↦ n, ?_, by ext j; fin_cases j; simp⟩
      ext i
      rw [intVec_zero, add_zero, glIntAction_diagonalKleinTwist_apply, standard_mulVec_apply]
  left_inv z := by
    obtain ⟨⟨x, y⟩, rfl⟩ := quotientMk_surjective _ z
    rw [lift_quotientMk, TauCeti.MappingTorus.lift_mk]
    exact congrArg (diagQuotientMk _) (Prod.ext (by ext i; fin_cases i; rfl)
      (by ext i; fin_cases i; rfl))
  right_inv w := by
    obtain ⟨⟨u, t⟩, rfl⟩ := TauCeti.MappingTorus.mk_surjective (Homeomorph.neg UnitAddCircle) w
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective u
    rw [TauCeti.MappingTorus.lift_mk]; rfl
  continuous_toFun := by
    refine (isQuotientMap_quotientMk _).continuous_iff.mpr ?_
    exact ((TauCeti.MappingTorus.continuous_mk (Homeomorph.neg UnitAddCircle)).comp
      (((AddCircle.continuous_mk' 1).comp
        ((PiLp.continuous_apply 2 _ 0).comp continuous_fst)).prodMk
        ((PiLp.continuous_apply 2 _ 0).comp continuous_snd))).congr fun _ ↦ rfl
  continuous_invFun := by
    refine TauCeti.MappingTorus.continuous_lift (Homeomorph.neg UnitAddCircle) _ ?_
    have hq : IsQuotientMap (Prod.map ((↑) : ℝ → UnitAddCircle) (id : ℝ → ℝ)) :=
      (QuotientAddGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id).isQuotientMap
    exact hq.continuous_iff.mpr <| (continuous_quotientMk _).comp
      (((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_fst)).prodMk
        ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_snd)))
@[simp] theorem standardKleinBottleHomeomorphMappingTorus_apply (x y : EuclideanSpace ℝ (Fin 1)) :
    standardKleinBottleHomeomorphMappingTorus
        (diagQuotientMk (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : ZMod 2)) (x, y)) =
      TauCeti.MappingTorus.mk (Homeomorph.neg UnitAddCircle) (x 0 : UnitAddCircle) (y 0) := rfl
@[simp] theorem standardKleinBottleHomeomorphMappingTorus_symm_mk (s t : ℝ) :
    standardKleinBottleHomeomorphMappingTorus.symm
        (TauCeti.MappingTorus.mk (Homeomorph.neg UnitAddCircle) (s : UnitAddCircle) t) =
      diagQuotientMk (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : ZMod 2))
        (WithLp.toLp 2 (fun _ ↦ s), WithLp.toLp 2 (fun _ ↦ t)) :=
  standardKleinBottleHomeomorphMappingTorus.injective
    (by rw [Homeomorph.apply_symm_apply, standardKleinBottleHomeomorphMappingTorus_apply])

private lemma finAddEquivProd_fst_apply {n m : ℕ}
    (x : EuclideanSpace ℝ (Fin (n + m))) (i : Fin n) :
    (EuclideanSpace.finAddEquivProd x).1 i = x (finSumFinEquiv (Sum.inl i)) := rfl
private lemma finAddEquivProd_snd_apply {n m : ℕ}
    (x : EuclideanSpace ℝ (Fin (n + m))) (i : Fin m) :
    (EuclideanSpace.finAddEquivProd x).2 i = x (finSumFinEquiv (Sum.inr i)) := rfl
private lemma blockDiag_mulVec_inl {k₁ k₂ k₁' k₂' : ℕ}
    (B₁ : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (B₂ : Matrix (Fin k₁') (Fin k₂') (ZMod 2))
    (v : Fin (k₂ + k₂') → ZMod 2) (i : Fin k₁) :
    (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks B₁ 0 0 B₂)).mulVec v
        (finSumFinEquiv (Sum.inl i)) = B₁.mulVec (fun j ↦ v (finSumFinEquiv (Sum.inl j))) i := by
  simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply]; rw [← finSumFinEquiv.sum_comp]
  simp [Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂]
private lemma blockDiag_mulVec_inr {k₁ k₂ k₁' k₂' : ℕ}
    (B₁ : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (B₂ : Matrix (Fin k₁') (Fin k₂') (ZMod 2))
    (v : Fin (k₂ + k₂') → ZMod 2) (i : Fin k₁') :
    (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks B₁ 0 0 B₂)).mulVec v
        (finSumFinEquiv (Sum.inr i)) = B₂.mulVec (fun j ↦ v (finSumFinEquiv (Sum.inr j))) i := by
  simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply]; rw [← finSumFinEquiv.sum_comp]
  simp [Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
private lemma diagQuotientMk_blockDiag_eq_iff {k₁ k₂ k₁' k₂' : ℕ}
    (B₁ : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (B₂ : Matrix (Fin k₁') (Fin k₂') (ZMod 2))
    (p q : EuclideanSpace ℝ (Fin (k₁ + k₁')) × EuclideanSpace ℝ (Fin (k₂ + k₂'))) :
    diagQuotientMk (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks B₁ 0 0 B₂)) p =
      diagQuotientMk (Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks B₁ 0 0 B₂)) q ↔
      diagQuotientMk B₁ ((EuclideanSpace.finAddEquivProd p.1).1,
          (EuclideanSpace.finAddEquivProd p.2).1) =
        diagQuotientMk B₁ ((EuclideanSpace.finAddEquivProd q.1).1,
          (EuclideanSpace.finAddEquivProd q.2).1) ∧
      diagQuotientMk B₂ ((EuclideanSpace.finAddEquivProd p.1).2,
          (EuclideanSpace.finAddEquivProd p.2).2) =
        diagQuotientMk B₂ ((EuclideanSpace.finAddEquivProd q.1).2,
          (EuclideanSpace.finAddEquivProd q.2).2) := by
  rcases p with ⟨x, y⟩; rcases q with ⟨x', y'⟩
  rw [diagQuotientMk_eq_iff, diagQuotientMk_eq_iff, diagQuotientMk_eq_iff]
  constructor
  · rintro ⟨a, b, hx, hy⟩
    refine ⟨⟨fun i ↦ a (finSumFinEquiv (Sum.inl i)),
      fun j ↦ b (finSumFinEquiv (Sum.inl j)), ?_, ?_⟩,
      ⟨fun i ↦ a (finSumFinEquiv (Sum.inr i)),
      fun j ↦ b (finSumFinEquiv (Sum.inr j)), ?_, ?_⟩⟩
    · ext i; simpa only [finAddEquivProd_fst_apply, PiLp.add_apply,
        glIntAction_diagonalKleinTwist_apply_ite, blockDiag_mulVec_inl, intVec_apply] using
          congrArg (fun v ↦ v (finSumFinEquiv (Sum.inl i))) hx
    · ext j; simpa only [finAddEquivProd_fst_apply, PiLp.add_apply, intVec_apply] using
        congrArg (fun v ↦ v (finSumFinEquiv (Sum.inl j))) hy
    · ext i; simpa only [finAddEquivProd_snd_apply, PiLp.add_apply,
        glIntAction_diagonalKleinTwist_apply_ite, blockDiag_mulVec_inr, intVec_apply] using
          congrArg (fun v ↦ v (finSumFinEquiv (Sum.inr i))) hx
    · ext j; simpa only [finAddEquivProd_snd_apply, PiLp.add_apply, intVec_apply] using
        congrArg (fun v ↦ v (finSumFinEquiv (Sum.inr j))) hy
  · rintro ⟨⟨a₁, b₁, hx₁, hy₁⟩, ⟨a₂, b₂, hx₂, hy₂⟩⟩
    let a : Fin (k₁ + k₁') → ℤ := Sum.elim a₁ a₂ ∘ finSumFinEquiv.symm
    let b : Fin (k₂ + k₂') → ℤ := Sum.elim b₁ b₂ ∘ finSumFinEquiv.symm
    refine ⟨a, b, ?_, ?_⟩
    · ext l; obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective l
      · have hb : (fun j ↦ (b (finSumFinEquiv (Sum.inl j)) : ZMod 2)) = fun j ↦ (b₁ j : ZMod 2) :=
          funext fun j ↦ by simp [b]
        simpa only [finAddEquivProd_fst_apply, PiLp.add_apply,
          glIntAction_diagonalKleinTwist_apply_ite, blockDiag_mulVec_inl, hb, intVec_apply, a,
          Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl] using
            congrArg (fun v ↦ v i) hx₁
      · have hb : (fun j ↦ (b (finSumFinEquiv (Sum.inr j)) : ZMod 2)) = fun j ↦ (b₂ j : ZMod 2) :=
          funext fun j ↦ by simp [b]
        simpa only [finAddEquivProd_snd_apply, PiLp.add_apply,
          glIntAction_diagonalKleinTwist_apply_ite, blockDiag_mulVec_inr, hb, intVec_apply, a,
          Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr] using
            congrArg (fun v ↦ v i) hx₂
    · ext l; obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective l
      · simpa only [finAddEquivProd_fst_apply, PiLp.add_apply, intVec_apply, b, Function.comp_apply,
          Equiv.symm_apply_apply, Sum.elim_inl] using congrArg (fun v ↦ v j) hy₁
      · simpa only [finAddEquivProd_snd_apply, PiLp.add_apply, intVec_apply, b, Function.comp_apply,
          Equiv.symm_apply_apply, Sum.elim_inr] using congrArg (fun v ↦ v j) hy₂

/-- Product decomposition of `DiagonalKleinBottle` for a block-diagonal coupling matrix
`Matrix.fromBlocks B₁ 0 0 B₂` (reindexed along `finSumFinEquiv`). -/
@[expose] def diagonalKleinBottleBlockDiagHomeomorphProd {k₁ k₂ k₁' k₂' : ℕ}
    (B₁ : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (B₂ : Matrix (Fin k₁') (Fin k₂') (ZMod 2)) :
    DiagonalKleinBottle
        (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks B₁ 0 0 B₂)) ≃ₜ
      DiagonalKleinBottle B₁ × DiagonalKleinBottle B₂ where
  toFun := lift
    (diagonalKleinTwist
      (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks B₁ 0 0 B₂)))
    (fun p ↦
      (diagQuotientMk B₁ ((EuclideanSpace.finAddEquivProd p.1).1,
          (EuclideanSpace.finAddEquivProd p.2).1),
        diagQuotientMk B₂ ((EuclideanSpace.finAddEquivProd p.1).2,
          (EuclideanSpace.finAddEquivProd p.2).2)))
    fun a b x y ↦ by
      have hq : diagQuotientMk
          (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks B₁ 0 0 B₂))
          (glIntAction (diagonalKleinTwist (Matrix.reindex finSumFinEquiv finSumFinEquiv
            (Matrix.fromBlocks B₁ 0 0 B₂)) (Multiplicative.ofAdd b)) x + intVec a, y + intVec b) =
          diagQuotientMk
          (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks B₁ 0 0 B₂)) (x, y) :=
        ((diagQuotientMk_eq_iff _).mpr ⟨a, b, rfl, rfl⟩).symm
      obtain ⟨h1, h2⟩ := (diagQuotientMk_blockDiag_eq_iff B₁ B₂ _ _).mp hq
      exact Prod.ext h1 h2
  invFun pq := Quotient.lift₂
    (fun (w₁ : KleinCover (diagonalKleinTwist B₁)) (w₂ : KleinCover (diagonalKleinTwist B₂)) ↦
      diagQuotientMk (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks B₁ 0 0 B₂))
        (EuclideanSpace.finAddEquivProd.symm
            (((ofProd (diagonalKleinTwist B₁)).symm w₁).1,
              ((ofProd (diagonalKleinTwist B₂)).symm w₂).1),
          EuclideanSpace.finAddEquivProd.symm
            (((ofProd (diagonalKleinTwist B₁)).symm w₁).2,
              ((ofProd (diagonalKleinTwist B₂)).symm w₂).2)))
    (fun w₁ w₂ w₁' w₂' hw₁ hw₂ ↦ by
      have h1 : diagQuotientMk B₁ ((ofProd (diagonalKleinTwist B₁)).symm w₁) =
          diagQuotientMk B₁ ((ofProd (diagonalKleinTwist B₁)).symm w₁') := Quotient.sound hw₁
      have h2 : diagQuotientMk B₂ ((ofProd (diagonalKleinTwist B₂)).symm w₂) =
          diagQuotientMk B₂ ((ofProd (diagonalKleinTwist B₂)).symm w₂') := Quotient.sound hw₂
      refine (diagQuotientMk_blockDiag_eq_iff B₁ B₂ _ _).mpr ?_
      simp only [ContinuousLinearEquiv.apply_symm_apply]
      exact ⟨h1, h2⟩)
    pq.1 pq.2
  left_inv z := by
    obtain ⟨⟨x, y⟩, rfl⟩ := quotientMk_surjective _ z
    simp only [diagQuotientMk_def, lift_quotientMk]
    change quotientMk _
        (EuclideanSpace.finAddEquivProd.symm
          ((EuclideanSpace.finAddEquivProd x).1, (EuclideanSpace.finAddEquivProd x).2),
          EuclideanSpace.finAddEquivProd.symm
          ((EuclideanSpace.finAddEquivProd y).1, (EuclideanSpace.finAddEquivProd y).2)) = _
    rw [Prod.mk.eta, Prod.mk.eta, ContinuousLinearEquiv.symm_apply_apply,
      ContinuousLinearEquiv.symm_apply_apply]
  right_inv := fun ⟨z₁, z₂⟩ ↦ by
    obtain ⟨⟨x₁, y₁⟩, rfl⟩ := quotientMk_surjective _ z₁
    obtain ⟨⟨x₂, y₂⟩, rfl⟩ := quotientMk_surjective _ z₂
    change (diagQuotientMk B₁ ((EuclideanSpace.finAddEquivProd
        (EuclideanSpace.finAddEquivProd.symm (x₁, x₂))).1,
        (EuclideanSpace.finAddEquivProd (EuclideanSpace.finAddEquivProd.symm (y₁, y₂))).1),
      diagQuotientMk B₂ ((EuclideanSpace.finAddEquivProd
        (EuclideanSpace.finAddEquivProd.symm (x₁, x₂))).2,
        (EuclideanSpace.finAddEquivProd (EuclideanSpace.finAddEquivProd.symm (y₁, y₂))).2)) = _
    simp only [ContinuousLinearEquiv.apply_symm_apply]; rfl
  continuous_toFun := continuous_lift _ _ <|
    ((continuous_quotientMk _).comp
      (((EuclideanSpace.finAddEquivProd.continuous.comp continuous_fst).fst).prodMk
        ((EuclideanSpace.finAddEquivProd.continuous.comp continuous_snd).fst))).prodMk
      ((continuous_quotientMk _).comp
        (((EuclideanSpace.finAddEquivProd.continuous.comp continuous_fst).snd).prodMk
          ((EuclideanSpace.finAddEquivProd.continuous.comp continuous_snd).snd)))
  continuous_invFun := by
    have hq : IsQuotientMap (Prod.map (diagQuotientMk B₁) (diagQuotientMk B₂)) :=
      ((isOpenQuotientMap_quotientMk (diagonalKleinTwist B₁)).prodMap
        (isOpenQuotientMap_quotientMk (diagonalKleinTwist B₂))).isQuotientMap
    exact hq.continuous_iff.mpr <| (continuous_quotientMk _).comp <|
      (EuclideanSpace.finAddEquivProd.symm.continuous.comp
        ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))).prodMk
        (EuclideanSpace.finAddEquivProd.symm.continuous.comp
          ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)))
/-- Evaluates the block-diagonal product homeomorphism on a quotient representative. -/
@[grind =] theorem diagonalKleinBottleBlockDiagHomeomorphProd_apply {k₁ k₂ k₁' k₂' : ℕ}
    (B₁ : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (B₂ : Matrix (Fin k₁') (Fin k₂') (ZMod 2))
    (x : EuclideanSpace ℝ (Fin (k₁ + k₁'))) (y : EuclideanSpace ℝ (Fin (k₂ + k₂'))) :
    diagonalKleinBottleBlockDiagHomeomorphProd B₁ B₂
        (diagQuotientMk
          (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks B₁ 0 0 B₂)) (x, y)) =
      (diagQuotientMk B₁
          ((EuclideanSpace.finAddEquivProd x).1, (EuclideanSpace.finAddEquivProd y).1),
        diagQuotientMk B₂
          ((EuclideanSpace.finAddEquivProd x).2, (EuclideanSpace.finAddEquivProd y).2)) := rfl

/-- Evaluates the inverse block-diagonal product homeomorphism on quotient representatives. -/
@[grind =] theorem diagonalKleinBottleBlockDiagHomeomorphProd_symm_apply {k₁ k₂ k₁' k₂' : ℕ}
    (B₁ : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (B₂ : Matrix (Fin k₁') (Fin k₂') (ZMod 2))
    (x₁ : EuclideanSpace ℝ (Fin k₁)) (y₁ : EuclideanSpace ℝ (Fin k₂))
    (x₂ : EuclideanSpace ℝ (Fin k₁')) (y₂ : EuclideanSpace ℝ (Fin k₂')) :
    (diagonalKleinBottleBlockDiagHomeomorphProd B₁ B₂).symm
        (diagQuotientMk B₁ (x₁, y₁), diagQuotientMk B₂ (x₂, y₂)) =
      diagQuotientMk
        (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks B₁ 0 0 B₂))
        (EuclideanSpace.finAddEquivProd.symm (x₁, x₂),
          EuclideanSpace.finAddEquivProd.symm (y₁, y₂)) := rfl

/-- The $2 \times 2$ coordinate-swap matrix $\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ in
$\mathrm{GL}(2, \mathbb{Z})$. -/
@[expose] def swapGL2 : Matrix.GeneralLinearGroup (Fin 2) ℤ where
  val := Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 1
  inv := Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 1
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem swapGL2_def : swapGL2.1 = Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 1 := rfl

/-- The coordinate-swap matrix `swapGL2` is not diagonal. -/
theorem not_isDiag_swapGL2 : ¬ Matrix.IsDiag swapGL2.1 := fun h ↦ by
  have h01 : swapGL2.1 0 1 = 0 := h (by decide)
  have hval : swapGL2.1 0 1 = 1 := rfl
  omega

/-- The coordinate-swap matrix `swapGL2` has order dividing $2$. -/
@[simp, grind =] theorem swapGL2_sq : swapGL2 ^ 2 = 1 := by
  ext i j; rw [sq, Units.val_mul]
  fin_cases i <;> fin_cases j <;> simp [swapGL2_def, Matrix.mul_apply, Fin.sum_univ_two]

/-- The coordinate-swap matrix `swapGL2` is distinct from the identity. -/
theorem swapGL2_ne_one : swapGL2 ≠ 1 := fun h ↦ by
  have h00 : swapGL2.1 0 0 = (1 : Matrix (Fin 2) (Fin 2) ℤ) 0 0 := congrArg (fun M ↦ M.1 0 0) h
  have hval : swapGL2.1 0 0 = 0 := rfl
  simp [hval] at h00

end GeneralizedKleinBottle
end Papers.arxiv_2411_06215
