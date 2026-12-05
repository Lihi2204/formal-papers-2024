module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Elhamdadi, Jan Kim, "Connections
   between conjugation quandles and their underlying groups via residual finiteness and the Hopf
   property", arXiv:2411.12475v2, https://arxiv.org/abs/2411.12475v2. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.SpecificGroups.BaumslagSolitar
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.GroupTheory.Subgroup.Center
public import TauCeti.GroupTheory.HNNExtension

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Basic

/-!
# Baumslag–Solitar Group Structure, Britton's Lemma, and Meskin's Classification

This module formalizes under standard Lean axioms the group-theoretic structure of the
Baumslag–Solitar groups $\mathrm{BS}(m, n) = \langle a, b \mid b^{-1} a^m b = a^n \rangle$
underlying the conjugation-quandle classifications in Section 4 of Elhamdadi and Kim
(`arXiv:2411.12475`).

We bridge the paper's presentation $\langle a, b \mid b^{-1} a^m b = a^n \rangle$ to
`BaumslagSolitar m n` via `bsA m n = BaumslagSolitar.a m n` and
`bsB m n = (BaumslagSolitar.t m n)⁻¹`, construct the canonical HNN extension isomorphism
`baumslagSolitarEquivHNN` for $m \neq 0$ and $n \neq 0$, deduce Britton's lemma consequences
(infinite order of $a$, commutator non-triviality witnesses, injectivity of the subgroup
homomorphism $\mathrm{BS}(m/k, n/k) \hookrightarrow \mathrm{BS}(m, n)$, and triviality of the
center for $2 \le |m|, |n|$ with $|m| \neq |n|$), prove residual finiteness when $|m| = |n|$ via
explicit finite permutation quotients, establish Meskin's complete classification of residual
finiteness for $\mathrm{BS}(m, n)$ (`baumslagSolitar_residuallyFinite_iff`), and prove that
$\mathrm{BS}(m, n)$ is non-Hopfian whenever $|m| \neq 1 \neq |n|$ and $\pi(m) \neq \pi(n)$
(`not_isHopfian_baumslagSolitar_of_primeDivisors_ne`).

## Main declarations

- `Papers.arxiv_2411_12475.bsA`, `Papers.arxiv_2411_12475.bsB`,
  `Papers.arxiv_2411_12475.bsB_inv_mul_bsA_zpow_mul_bsB`,
  `Papers.arxiv_2411_12475.closure_bsA_bsB`, `Papers.arxiv_2411_12475.bsLift`,
  `Papers.arxiv_2411_12475.paperBSRelator`, `Papers.arxiv_2411_12475.paperBSMulEquiv`:
  the paper's generators $a, b$ and presentation isomorphism with `BaumslagSolitar m n`.
- `Papers.arxiv_2411_12475.bsZpowers`, `Papers.arxiv_2411_12475.bsZpowersEquiv`,
  `Papers.arxiv_2411_12475.baumslagSolitarEquivHNN`: canonical realization of
  `BaumslagSolitar m n` as an HNN extension of `Multiplicative ℤ` for $m, n \neq 0$.
- `Papers.arxiv_2411_12475.injective_bsA_zpow`,
  `Papers.arxiv_2411_12475.not_commute_conj_t_inv_a_zpow`,
  `Papers.arxiv_2411_12475.not_commute_conj_t_a_zpow`,
  `Papers.arxiv_2411_12475.divSubgroupHom`,
  `Papers.arxiv_2411_12475.divSubgroupHom_injective`,
  `Papers.arxiv_2411_12475.center_baumslagSolitar_eq_bot`: Britton's lemma consequences.
- `Papers.arxiv_2411_12475.residuallyFinite_baumslagSolitar_of_abs_eq`,
  `Papers.arxiv_2411_12475.not_residuallyFinite_baumslagSolitar_of_dvd`,
  `Papers.arxiv_2411_12475.baumslagSolitar_residuallyFinite_iff`: Meskin's residual finiteness
  classification of $\mathrm{BS}(m, n)$ for $m, n \neq 0$.
- `Papers.arxiv_2411_12475.primeDivisors`,
  `Papers.arxiv_2411_12475.not_isHopfian_baumslagSolitar_of_primeDivisors_ne`: prime divisor
  sets $\pi(m)$ and non-Hopficity of $\mathrm{BS}(m, n)$ when $\pi(m) \neq \pi(n)$.

## Source correspondence

- Section 4 of Elhamdadi and Kim (`arXiv:2411.12475`, lines 261–388):
  - Presentation $\mathrm{BS}(m, n) = \langle a, b \mid b^{-1} a^m b = a^n \rangle$:
    `bsA`, `bsB`, `bsLift`, `paperBSRelator`, `paperBSMulEquiv`, `isConj_bsB_zpow_iff`.
  - Meskin's residual finiteness classification (line 270) and Britton's lemma steps (lines
    349–386): `baumslagSolitarEquivHNN`, `not_commute_conj_t_inv_a_zpow`,
    `not_commute_conj_t_a_zpow`, `divSubgroupHom_injective`,
    `residuallyFinite_baumslagSolitar_of_abs_eq`, `not_residuallyFinite_baumslagSolitar_of_dvd`,
    `baumslagSolitar_residuallyFinite_iff`.
  - Prime divisor sets $\pi(m), \pi(n)$ and non-Hopfian criterion (lines 271–274, 379–383):
    `primeDivisors`, `not_isHopfian_baumslagSolitar_of_primeDivisors_ne`,
    `primeDivisors_ediv_gcd_ne`.
-/

public section

open scoped commutatorElement

namespace Papers.arxiv_2411_12475

/-! ### Paper Generators `bsA`, `bsB` and Presentation Bridge -/

/-- Base generator $a$ of $\mathrm{BS}(m, n) = \langle a, b \mid b^{-1} a^m b = a^n \rangle$,
agreeing with `BaumslagSolitar.a m n`. -/
@[expose] def bsA (m n : ℤ) : BaumslagSolitar m n :=
  BaumslagSolitar.a m n

/-- Definitional unfolding of `bsA`. -/
theorem bsA_def (m n : ℤ) : bsA m n = BaumslagSolitar.a m n := rfl

/-- Conjugating generator $b$ of $\mathrm{BS}(m, n) = \langle a, b \mid b^{-1} a^m b = a^n \rangle$,
defined as `(BaumslagSolitar.t m n)⁻¹` so that $b^{-1} a^m b = t a^m t^{-1} = a^n$. -/
@[expose] def bsB (m n : ℤ) : BaumslagSolitar m n :=
  (BaumslagSolitar.t m n)⁻¹

/-- Definitional unfolding of `bsB`. -/
theorem bsB_def (m n : ℤ) : bsB m n = (BaumslagSolitar.t m n)⁻¹ := rfl

/-- Inverting `bsB m n` recovers `BaumslagSolitar.t m n`. -/
@[simp, grind =] theorem inv_bsB (m n : ℤ) : (bsB m n)⁻¹ = BaumslagSolitar.t m n :=
  inv_inv (BaumslagSolitar.t m n)

/-- Defining conjugation relation $b^{-1} a^m b = a^n$ in `BaumslagSolitar m n`. -/
theorem bsB_inv_mul_bsA_zpow_mul_bsB (m n : ℤ) :
    (bsB m n)⁻¹ * (bsA m n) ^ m * bsB m n = (bsA m n) ^ n := by
  simpa only [bsA_def, bsB_def, inv_inv] using BaumslagSolitar.conj_t_a_zpow m n

/-- Companion conjugation relation $b a^n b^{-1} = a^m$ in `BaumslagSolitar m n`. -/
theorem bsB_mul_bsA_zpow_mul_bsB_inv (m n : ℤ) :
    bsB m n * (bsA m n) ^ n * (bsB m n)⁻¹ = (bsA m n) ^ m := by
  simpa only [bsA_def, bsB_def, inv_inv] using BaumslagSolitar.conj_t_inv_a_zpow m n

/-- The generators `bsA m n` and `bsB m n` generate `BaumslagSolitar m n`. -/
@[simp] theorem closure_bsA_bsB (m n : ℤ) :
    Subgroup.closure ({bsA m n, bsB m n} : Set (BaumslagSolitar m n)) = ⊤ := by
  rw [eq_top_iff, ← BaumslagSolitar.closure_a_t m n, Subgroup.closure_le]
  rintro x (rfl | rfl)
  · exact Subgroup.subset_closure (Set.mem_insert _ _)
  · rw [← inv_bsB m n]
    exact inv_mem (Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

/-- Universal homomorphism out of `BaumslagSolitar m n` sending `bsA m n ↦ g` and `bsB m n ↦ h`
whenever `h⁻¹ * g ^ m * h = g ^ n`. -/
@[expose] def bsLift {G : Type*} [Group G] {m n : ℤ} (g h : G) (hrel : h⁻¹ * g ^ m * h = g ^ n) :
    BaumslagSolitar m n →* G :=
  BaumslagSolitar.lift g h⁻¹ (by simpa only [inv_inv] using hrel)

/-- Definitional unfolding of `bsLift`. -/
theorem bsLift_def {G : Type*} [Group G] {m n : ℤ} (g h : G) (hrel : h⁻¹ * g ^ m * h = g ^ n) :
    bsLift g h hrel = BaumslagSolitar.lift g h⁻¹ (by simpa only [inv_inv] using hrel) := rfl

/-- Evaluation of `bsLift` on `bsA m n`. -/
@[simp, grind =] theorem bsLift_bsA {G : Type*} [Group G] {m n : ℤ} (g h : G)
    (hrel : h⁻¹ * g ^ m * h = g ^ n) :
    bsLift g h hrel (bsA m n) = g :=
  BaumslagSolitar.lift_a g h⁻¹ _

/-- Evaluation of `bsLift` on `bsB m n`. -/
@[simp, grind =] theorem bsLift_bsB {G : Type*} [Group G] {m n : ℤ} (g h : G)
    (hrel : h⁻¹ * g ^ m * h = g ^ n) :
    bsLift g h hrel (bsB m n) = h := by
  rw [bsB_def, map_inv, bsLift_def, BaumslagSolitar.lift_t, inv_inv]

/-- Two homomorphisms out of `BaumslagSolitar m n` are equal if they agree on `bsA m n` and
`bsB m n`. -/
theorem bsHom_ext {G : Type*} [Group G] {m n : ℤ} {φ ψ : BaumslagSolitar m n →* G}
    (ha : φ (bsA m n) = ψ (bsA m n)) (hb : φ (bsB m n) = ψ (bsB m n)) : φ = ψ :=
  BaumslagSolitar.hom_ext ha (inv_injective (by simpa only [bsB_def, map_inv] using hb))

/-- Defining relator $x_1^{-1} x_0^m x_1 x_0^{-n}$ for the presentation
$\langle a, b \mid b^{-1} a^m b = a^n \rangle$ in `FreeGroup (Fin 2)`. -/
@[expose] def paperBSRelator (m n : ℤ) : FreeGroup (Fin 2) :=
  (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0) ^ m * FreeGroup.of 1 * (FreeGroup.of 0) ^ (-n)

/-- Definitional unfolding of `paperBSRelator`. -/
theorem paperBSRelator_def (m n : ℤ) : paperBSRelator m n =
    (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0) ^ m * FreeGroup.of 1 * (FreeGroup.of 0) ^ (-n) := rfl

/-- Canonical group isomorphism identifying `PresentedGroup {paperBSRelator m n}` with
`BaumslagSolitar m n` via `of 0 ↦ bsA m n` and `of 1 ↦ bsB m n`. -/
@[expose] def paperBSMulEquiv (m n : ℤ) :
    PresentedGroup {paperBSRelator m n} ≃* BaumslagSolitar m n :=
  MonoidHom.toMulEquiv
    (PresentedGroup.toGroup (f := ![bsA m n, bsB m n]) fun r hr ↦ by
      rw [Set.mem_singleton_iff.mp hr, paperBSRelator_def]
      simp only [map_mul, map_inv, map_zpow, FreeGroup.lift_apply_of]
      change (bsB m n)⁻¹ * (bsA m n) ^ m * bsB m n * (bsA m n) ^ (-n) = 1
      rw [bsB_inv_mul_bsA_zpow_mul_bsB, zpow_neg, mul_inv_cancel])
    (bsLift (PresentedGroup.of 0) (PresentedGroup.of 1) (by
      have hone : PresentedGroup.mk {paperBSRelator m n}
          ((FreeGroup.of 1)⁻¹ * (FreeGroup.of 0) ^ m * FreeGroup.of 1 *
            (FreeGroup.of 0) ^ (-n)) = 1 :=
        PresentedGroup.one_of_mem (Set.mem_singleton _)
      simp only [map_mul, map_inv, map_zpow, zpow_neg] at hone
      exact eq_of_mul_inv_eq_one hone))
    (PresentedGroup.ext <| Fin.forall_fin_two.mpr ⟨by simp, by simp⟩)
    (bsHom_ext (by simp) (by simp))

/-- Forward evaluation of `paperBSMulEquiv` on `PresentedGroup.of 0`. -/
@[simp, grind =] theorem paperBSMulEquiv_of_zero (m n : ℤ) :
    paperBSMulEquiv m n (PresentedGroup.of 0) = bsA m n := by
  simp [paperBSMulEquiv]

/-- Forward evaluation of `paperBSMulEquiv` on `PresentedGroup.of 1`. -/
@[simp, grind =] theorem paperBSMulEquiv_of_one (m n : ℤ) :
    paperBSMulEquiv m n (PresentedGroup.of 1) = bsB m n := by
  simp [paperBSMulEquiv]

/-- Inverse evaluation of `paperBSMulEquiv` on `bsA m n`. -/
@[simp, grind =] theorem paperBSMulEquiv_symm_bsA (m n : ℤ) :
    (paperBSMulEquiv m n).symm (bsA m n) = PresentedGroup.of 0 := by
  simp [paperBSMulEquiv]

/-- Inverse evaluation of `paperBSMulEquiv` on `bsB m n`. -/
@[simp, grind =] theorem paperBSMulEquiv_symm_bsB (m n : ℤ) :
    (paperBSMulEquiv m n).symm (bsB m n) = PresentedGroup.of 1 := by
  simp [paperBSMulEquiv]

/-- Evaluation of `BaumslagSolitar.exponentHom m n` on `bsB m n`. -/
@[simp, grind =] theorem exponentHom_bsB (m n : ℤ) :
    BaumslagSolitar.exponentHom m n (bsB m n) = Multiplicative.ofAdd (-1) := by
  rw [bsB_def, map_inv, BaumslagSolitar.exponentHom_t, ofAdd_neg]

/-- Integer powers `(bsB m n) ^ k` and `(bsB m n) ^ l` are conjugate in `BaumslagSolitar m n` if
and only if `k = l`. -/
@[grind =] theorem isConj_bsB_zpow_iff {m n k l : ℤ} :
    IsConj ((bsB m n) ^ k) ((bsB m n) ^ l) ↔ k = l := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ IsConj.refl _⟩
  obtain ⟨u, hu⟩ := isConj_iff.mp h
  have hmap := congrArg (fun x ↦ Multiplicative.toAdd (BaumslagSolitar.exponentHom m n x)) hu
  simp only [map_mul, map_zpow, map_inv, exponentHom_bsB, toAdd_mul,
    toAdd_zpow, toAdd_inv, toAdd_ofAdd, zsmul_eq_mul, Int.cast_id] at hmap
  linarith

/-! ### HNN Extension Realization and Britton's Lemma Consequences -/

/-- Cyclic subgroup of `Multiplicative ℤ` generated by `Multiplicative.ofAdd k`. -/
@[expose] def bsZpowers (k : ℤ) : Subgroup (Multiplicative ℤ) :=
  Subgroup.zpowers (Multiplicative.ofAdd k)

/-- Definitional unfolding of `bsZpowers`. -/
theorem bsZpowers_def (k : ℤ) : bsZpowers k = Subgroup.zpowers (Multiplicative.ofAdd k) := rfl

/-- Membership of `Multiplicative.ofAdd x` in `bsZpowers k` is integer divisibility `k ∣ x`. -/
@[simp, grind =] theorem mem_bsZpowers_ofAdd_iff {k x : ℤ} :
    Multiplicative.ofAdd x ∈ bsZpowers k ↔ k ∣ x := by
  rw [bsZpowers_def, Subgroup.mem_zpowers_iff]
  refine ⟨fun ⟨r, hr⟩ ↦ ⟨r, ?_⟩, fun ⟨r, hr⟩ ↦ ⟨r, ?_⟩⟩
  · have h := congrArg Multiplicative.toAdd hr
    simp only [toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul] at h
    exact h.symm.trans (mul_comm r k)
  · apply Multiplicative.toAdd.injective
    simp only [toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul]
    exact (mul_comm r k).trans hr.symm

/-- Membership of `g : Multiplicative ℤ` in `bsZpowers k` is `k ∣ Multiplicative.toAdd g`. -/
theorem mem_bsZpowers_iff {k : ℤ} {g : Multiplicative ℤ} :
    g ∈ bsZpowers k ↔ k ∣ Multiplicative.toAdd g :=
  mem_bsZpowers_ofAdd_iff (x := Multiplicative.toAdd g)

/-- Negating the generator leaves `bsZpowers` unchanged. -/
@[simp] theorem bsZpowers_neg (k : ℤ) : bsZpowers (-k) = bsZpowers k := by
  ext g; simp [mem_bsZpowers_iff, neg_dvd]

/-- Homomorphism `bsZpowers m →* bsZpowers n` for `m ≠ 0` sending
`Multiplicative.ofAdd (m * r)` to `Multiplicative.ofAdd (n * r)`. -/
@[expose] def bsZpowersHom {m n : ℤ} (hm : m ≠ 0) : bsZpowers m →* bsZpowers n where
  toFun x :=
    ⟨Multiplicative.ofAdd ((Multiplicative.toAdd (x : Multiplicative ℤ) / m) * n),
      mem_bsZpowers_ofAdd_iff.mpr ⟨Multiplicative.toAdd (x : Multiplicative ℤ) / m, by ring⟩⟩
  map_one' := by ext; simp
  map_mul' x y := by
    obtain ⟨rx, hrx⟩ := mem_bsZpowers_iff.mp x.2
    obtain ⟨ry, hry⟩ := mem_bsZpowers_iff.mp y.2
    ext
    apply Multiplicative.toAdd.injective
    change ((Multiplicative.toAdd (x : Multiplicative ℤ) +
        Multiplicative.toAdd (y : Multiplicative ℤ)) / m) * n =
      (Multiplicative.toAdd (x : Multiplicative ℤ) / m) * n +
        (Multiplicative.toAdd (y : Multiplicative ℤ) / m) * n
    rw [hrx, hry, show m * rx + m * ry = m * (rx + ry) by ring,
      Int.mul_ediv_cancel_left _ hm, Int.mul_ediv_cancel_left _ hm, Int.mul_ediv_cancel_left _ hm]
    ring

/-- Canonical isomorphism `bsZpowers m ≃* bsZpowers n` for `m ≠ 0` and `n ≠ 0` sending
`Multiplicative.ofAdd (m * r)` to `Multiplicative.ofAdd (n * r)`. -/
@[expose] def bsZpowersEquiv {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0) :
    bsZpowers m ≃* bsZpowers n :=
  MonoidHom.toMulEquiv (bsZpowersHom hm) (bsZpowersHom hn)
    (MonoidHom.ext fun x ↦ by
      obtain ⟨r, hr⟩ := mem_bsZpowers_iff.mp x.2
      ext; apply Multiplicative.toAdd.injective
      change (((Multiplicative.toAdd (x : Multiplicative ℤ) / m) * n) / n) * m =
        Multiplicative.toAdd (x : Multiplicative ℤ)
      rw [hr, Int.mul_ediv_cancel_left r hm, mul_comm r n, Int.mul_ediv_cancel_left r hn,
        mul_comm r m])
    (MonoidHom.ext fun y ↦ by
      obtain ⟨r, hr⟩ := mem_bsZpowers_iff.mp y.2
      ext; apply Multiplicative.toAdd.injective
      change (((Multiplicative.toAdd (y : Multiplicative ℤ) / n) * m) / m) * n =
        Multiplicative.toAdd (y : Multiplicative ℤ)
      rw [hr, Int.mul_ediv_cancel_left r hn, mul_comm r m, Int.mul_ediv_cancel_left r hm,
        mul_comm r n])

/-- Underlying group value of `bsZpowersEquiv hm hn x`. -/
theorem bsZpowersEquiv_apply_coe {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0) (x : bsZpowers m) :
    ((bsZpowersEquiv hm hn x : bsZpowers n) : Multiplicative ℤ) =
      Multiplicative.ofAdd ((Multiplicative.toAdd (x : Multiplicative ℤ) / m) * n) := rfl

/-- Evaluation of `bsZpowersEquiv hm hn` on `Multiplicative.ofAdd (m * r)`. -/
@[simp, grind =] theorem bsZpowersEquiv_apply_mul {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0) (r : ℤ) :
    ((bsZpowersEquiv hm hn
        ⟨Multiplicative.ofAdd (m * r), mem_bsZpowers_ofAdd_iff.mpr ⟨r, rfl⟩⟩ : bsZpowers n) :
        Multiplicative ℤ) =
      Multiplicative.ofAdd (n * r) := by
  rw [bsZpowersEquiv_apply_coe, toAdd_ofAdd, Int.mul_ediv_cancel_left r hm, mul_comm]

private lemma ofAdd_one_zpow (k : ℤ) :
    (Multiplicative.ofAdd (1 : ℤ)) ^ k = Multiplicative.ofAdd k :=
  Multiplicative.toAdd.injective (by simp)

/-- Canonical group isomorphism identifying `BaumslagSolitar m n` (`m ≠ 0`, `n ≠ 0`) with the HNN
extension of `Multiplicative ℤ` along `bsZpowersEquiv hm hn` (`a ↦ of (ofAdd 1)`, `t ↦ t`). -/
@[expose] def baumslagSolitarEquivHNN {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0) :
    BaumslagSolitar m n ≃*
      HNNExtension (Multiplicative ℤ) (bsZpowers m) (bsZpowers n) (bsZpowersEquiv hm hn) :=
  MonoidHom.toMulEquiv
    (BaumslagSolitar.lift
      (HNNExtension.of (φ := bsZpowersEquiv hm hn) (Multiplicative.ofAdd 1))
      (HNNExtension.t (φ := bsZpowersEquiv hm hn))
      (by
        rw [← HNNExtension.of.map_zpow, ← HNNExtension.of.map_zpow, ofAdd_one_zpow, ofAdd_one_zpow]
        have hconj := HNNExtension.equiv_eq_conj (φ := bsZpowersEquiv hm hn)
          ⟨Multiplicative.ofAdd m, mem_bsZpowers_ofAdd_iff.mpr dvd_rfl⟩
        rw [bsZpowersEquiv_apply_coe, toAdd_ofAdd, Int.ediv_self hm, one_mul] at hconj
        exact hconj.symm))
    (HNNExtension.lift (zpowersHom (BaumslagSolitar m n) (BaumslagSolitar.a m n))
      (BaumslagSolitar.t m n) fun x ↦ by
        obtain ⟨r, hr⟩ := mem_bsZpowers_iff.mp x.2
        have hx : (x : Multiplicative ℤ) = Multiplicative.ofAdd (m * r) := hr
        have hφx : ((bsZpowersEquiv hm hn x : bsZpowers n) : Multiplicative ℤ) =
            Multiplicative.ofAdd (n * r) := by
          rw [bsZpowersEquiv_apply_coe, hr, Int.mul_ediv_cancel_left r hm, mul_comm]
        rw [hx, hφx, zpowersHom_apply, zpowersHom_apply, toAdd_ofAdd, toAdd_ofAdd]
        have hconj := map_zpow (MulAut.conj (BaumslagSolitar.t m n)).toMonoidHom
          ((BaumslagSolitar.a m n) ^ m) r
        simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
          BaumslagSolitar.conj_t_a_zpow] at hconj
        rw [zpow_mul, zpow_mul, ← hconj, inv_mul_cancel_right])
    (by ext <;> simp)
    (HNNExtension.hom_ext (MonoidHom.ext_mint (by simp)) (by simp))

/-- Forward evaluation of `baumslagSolitarEquivHNN` on `BaumslagSolitar.a m n`. -/
@[simp, grind =] theorem baumslagSolitarEquivHNN_a {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0) :
    baumslagSolitarEquivHNN hm hn (BaumslagSolitar.a m n) =
      HNNExtension.of (Multiplicative.ofAdd 1) := by
  simp [baumslagSolitarEquivHNN]

/-- Forward evaluation of `baumslagSolitarEquivHNN` on `BaumslagSolitar.t m n`. -/
@[simp, grind =] theorem baumslagSolitarEquivHNN_t {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0) :
    baumslagSolitarEquivHNN hm hn (BaumslagSolitar.t m n) = HNNExtension.t := by
  simp [baumslagSolitarEquivHNN]

/-- Forward evaluation of `baumslagSolitarEquivHNN` on `bsA m n`. -/
@[simp, grind =] theorem baumslagSolitarEquivHNN_bsA {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0) :
    baumslagSolitarEquivHNN hm hn (bsA m n) = HNNExtension.of (Multiplicative.ofAdd 1) := by
  simp [bsA_def]

/-- Forward evaluation of `baumslagSolitarEquivHNN` on `bsB m n`. -/
@[simp, grind =] theorem baumslagSolitarEquivHNN_bsB {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0) :
    baumslagSolitarEquivHNN hm hn (bsB m n) = HNNExtension.t⁻¹ := by
  simp [bsB_def]

/-- Inverse evaluation of `baumslagSolitarEquivHNN` on `HNNExtension.of x`. -/
@[simp, grind =] theorem baumslagSolitarEquivHNN_symm_of {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0)
    (x : Multiplicative ℤ) :
    (baumslagSolitarEquivHNN hm hn).symm (HNNExtension.of x) =
      (BaumslagSolitar.a m n) ^ Multiplicative.toAdd x := by
  simp [baumslagSolitarEquivHNN]

/-- Inverse evaluation of `baumslagSolitarEquivHNN` on `HNNExtension.t`. -/
@[simp, grind =] theorem baumslagSolitarEquivHNN_symm_t {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0) :
    (baumslagSolitarEquivHNN hm hn).symm HNNExtension.t = BaumslagSolitar.t m n := by
  simp [baumslagSolitarEquivHNN]

/-- For nonzero `m, n : ℤ`, integer powers of `bsA m n` inject `ℤ` into `BaumslagSolitar m n`. -/
theorem injective_bsA_zpow {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0) :
    Function.Injective (fun k : ℤ ↦ (bsA m n) ^ k) := by
  intro j k hjk
  have h := congrArg (baumslagSolitarEquivHNN hm hn) hjk
  simp only [map_zpow, baumslagSolitarEquivHNN_bsA, ← HNNExtension.of.map_zpow,
    ofAdd_one_zpow] at h
  exact Multiplicative.ofAdd.injective
    (HNNExtension.of_injective (φ := bsZpowersEquiv hm hn) h)

private lemma not_dvd_one_of_abs_ne_one {m : ℤ} (hm1 : |m| ≠ 1) : ¬ m ∣ (1 : ℤ) := by
  intro hdvd
  have h1 : m.natAbs = 1 := Nat.dvd_one.mp (Int.natAbs_dvd_natAbs.mpr hdvd)
  have habs := Int.natCast_natAbs m
  exact hm1 (by omega)

private lemma not_dvd_neg_one_of_abs_ne_one {m : ℤ} (hm1 : |m| ≠ 1) : ¬ m ∣ (-1 : ℤ) :=
  fun hdvd ↦ not_dvd_one_of_abs_ne_one hm1 (dvd_neg.mp hdvd)

/-- By Britton's lemma, `(t m n)⁻¹ * (a m n) ^ k * t m n` does not commute with `a m n` whenever
`m ≠ 0`, `n ≠ 0`, `¬ n ∣ k`, and `|m| ≠ 1`. -/
theorem not_commute_conj_t_inv_a_zpow {m n k : ℤ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hndvd : ¬ n ∣ k) (hm1 : |m| ≠ 1) :
    ¬ Commute ((BaumslagSolitar.t m n)⁻¹ * (BaumslagSolitar.a m n) ^ k * BaumslagSolitar.t m n)
      (BaumslagSolitar.a m n) := by
  intro hcomm
  let φ := bsZpowersEquiv hm hn
  have hrel : (BaumslagSolitar.t m n)⁻¹ * (BaumslagSolitar.a m n) ^ (-k) * BaumslagSolitar.t m n *
      (BaumslagSolitar.a m n) ^ (-1 : ℤ) * (BaumslagSolitar.t m n)⁻¹ *
      (BaumslagSolitar.a m n) ^ k * BaumslagSolitar.t m n * BaumslagSolitar.a m n = 1 := by
    have heq : (BaumslagSolitar.t m n)⁻¹ * (BaumslagSolitar.a m n) ^ k * BaumslagSolitar.t m n *
        BaumslagSolitar.a m n =
        BaumslagSolitar.a m n *
          ((BaumslagSolitar.t m n)⁻¹ * (BaumslagSolitar.a m n) ^ k * BaumslagSolitar.t m n) :=
      hcomm.eq
    calc (BaumslagSolitar.t m n)⁻¹ * (BaumslagSolitar.a m n) ^ (-k) * BaumslagSolitar.t m n *
          (BaumslagSolitar.a m n) ^ (-1 : ℤ) * (BaumslagSolitar.t m n)⁻¹ *
          (BaumslagSolitar.a m n) ^ k * BaumslagSolitar.t m n * BaumslagSolitar.a m n
        = (BaumslagSolitar.a m n *
            ((BaumslagSolitar.t m n)⁻¹ * (BaumslagSolitar.a m n) ^ k * BaumslagSolitar.t m n))⁻¹ *
          ((BaumslagSolitar.t m n)⁻¹ * (BaumslagSolitar.a m n) ^ k * BaumslagSolitar.t m n *
            BaumslagSolitar.a m n) := by
              rw [zpow_neg, zpow_neg_one]; group
      _ = 1 := by rw [← heq, inv_mul_cancel]
  have hhnn := congrArg (baumslagSolitarEquivHNN hm hn) hrel
  simp only [map_mul, map_inv, map_zpow, map_one, baumslagSolitarEquivHNN_t,
    baumslagSolitarEquivHNN_a, ← HNNExtension.of.map_zpow, ofAdd_one_zpow] at hhnn
  have hmdvd_one : ¬ m ∣ (1 : ℤ) := not_dvd_one_of_abs_ne_one hm1
  let w : HNNExtension.NormalWord.ReducedWord (Multiplicative ℤ) (bsZpowers m) (bsZpowers n) :=
    { head := 1
      toList := [(-1, Multiplicative.ofAdd (-k)), (1, Multiplicative.ofAdd (-1)),
                 (-1, Multiplicative.ofAdd k), (1, Multiplicative.ofAdd 1)]
      chain := by simp [hndvd, hmdvd_one] }
  have hw : w.prod φ = 1 := by
    simpa only [w, HNNExtension.NormalWord.ReducedWord.prod, map_one, one_mul, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one, Units.val_neg, Units.val_one, zpow_neg,
      zpow_one, mul_assoc] using hhnn
  have hnil := HNNExtension.ReducedWord.toList_eq_nil_of_mem_of_range φ w
    ⟨1, (map_one _).trans hw.symm⟩
  simp [w] at hnil

/-- By Britton's lemma, `t m n * (a m n) ^ k * (t m n)⁻¹` does not commute with `a m n` whenever
`m ≠ 0`, `n ≠ 0`, `¬ m ∣ k`, and `|n| ≠ 1`. -/
theorem not_commute_conj_t_a_zpow {m n k : ℤ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hmdvd : ¬ m ∣ k) (hn1 : |n| ≠ 1) :
    ¬ Commute (BaumslagSolitar.t m n * (BaumslagSolitar.a m n) ^ k * (BaumslagSolitar.t m n)⁻¹)
      (BaumslagSolitar.a m n) := by
  intro hcomm
  have hswap := hcomm.map (BaumslagSolitar.swapMulEquiv m n).symm.toMonoidHom
  simp only [MulEquiv.coe_toMonoidHom, map_mul, map_zpow, map_inv,
    BaumslagSolitar.swapMulEquiv_symm_t, BaumslagSolitar.swapMulEquiv_symm_a, inv_inv] at hswap
  exact not_commute_conj_t_inv_a_zpow hn hm hmdvd hn1 hswap

/-- Subgroup homomorphism `BaumslagSolitar (m / k) (n / k) →* BaumslagSolitar m n` sending
`a ↦ (a m n) ^ k` and `t ↦ t m n` for `k ≠ 0` dividing both `m` and `n`. -/
@[expose] def divSubgroupHom {m n k : ℤ} (hk : k ≠ 0) (hkm : k ∣ m) (hkn : k ∣ n) :
    BaumslagSolitar (m / k) (n / k) →* BaumslagSolitar m n :=
  BaumslagSolitar.lift ((BaumslagSolitar.a m n) ^ k) (BaumslagSolitar.t m n) (by
    obtain ⟨qm, rfl⟩ := hkm
    obtain ⟨qn, rfl⟩ := hkn
    rw [Int.mul_ediv_cancel_left qm hk, Int.mul_ediv_cancel_left qn hk, ← zpow_mul, ← zpow_mul,
      BaumslagSolitar.conj_t_a_zpow])

/-- Definitional unfolding of `divSubgroupHom`. -/
theorem divSubgroupHom_def {m n k : ℤ} (hk : k ≠ 0) (hkm : k ∣ m) (hkn : k ∣ n) :
    divSubgroupHom hk hkm hkn =
      BaumslagSolitar.lift ((BaumslagSolitar.a m n) ^ k) (BaumslagSolitar.t m n) (by
        obtain ⟨qm, rfl⟩ := hkm
        obtain ⟨qn, rfl⟩ := hkn
        rw [Int.mul_ediv_cancel_left qm hk, Int.mul_ediv_cancel_left qn hk, ← zpow_mul, ← zpow_mul,
          BaumslagSolitar.conj_t_a_zpow]) := rfl

/-- Evaluation of `divSubgroupHom` on `BaumslagSolitar.a (m / k) (n / k)`. -/
@[simp, grind =] theorem divSubgroupHom_a {m n k : ℤ} (hk : k ≠ 0) (hkm : k ∣ m) (hkn : k ∣ n) :
    divSubgroupHom hk hkm hkn (BaumslagSolitar.a (m / k) (n / k)) = (BaumslagSolitar.a m n) ^ k :=
  BaumslagSolitar.lift_a _ _ _

/-- Evaluation of `divSubgroupHom` on `BaumslagSolitar.t (m / k) (n / k)`. -/
@[simp, grind =] theorem divSubgroupHom_t {m n k : ℤ} (hk : k ≠ 0) (hkm : k ∣ m) (hkn : k ∣ n) :
    divSubgroupHom hk hkm hkn (BaumslagSolitar.t (m / k) (n / k)) = BaumslagSolitar.t m n :=
  BaumslagSolitar.lift_t _ _ _

/-- Evaluation of `divSubgroupHom` on `bsA (m / k) (n / k)`. -/
@[simp, grind =] theorem divSubgroupHom_bsA {m n k : ℤ} (hk : k ≠ 0) (hkm : k ∣ m) (hkn : k ∣ n) :
    divSubgroupHom hk hkm hkn (bsA (m / k) (n / k)) = (bsA m n) ^ k :=
  divSubgroupHom_a hk hkm hkn

/-- Evaluation of `divSubgroupHom` on `bsB (m / k) (n / k)`. -/
@[simp, grind =] theorem divSubgroupHom_bsB {m n k : ℤ} (hk : k ≠ 0) (hkm : k ∣ m) (hkn : k ∣ n) :
    divSubgroupHom hk hkm hkn (bsB (m / k) (n / k)) = bsB m n := by
  rw [bsB_def, bsB_def, map_inv, divSubgroupHom_t]

private def scaleMultIntHom (k : ℤ) : Multiplicative ℤ →* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd (k * Multiplicative.toAdd x)
  map_one' := by simp
  map_mul' x y := Multiplicative.toAdd.injective (by simp [mul_add])

private lemma mem_toSubgroup_scaleMultIntHom_iff {m n k : ℤ} (hk : k ≠ 0) (hkm : k ∣ m)
    (hkn : k ∣ n) (u : ℤˣ) (g : Multiplicative ℤ) :
    scaleMultIntHom k g ∈ HNNExtension.toSubgroup (bsZpowers m) (bsZpowers n) u ↔
      g ∈ HNNExtension.toSubgroup (bsZpowers (m / k)) (bsZpowers (n / k)) u := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp only [HNNExtension.toSubgroup_one, scaleMultIntHom, MonoidHom.coe_mk, OneHom.coe_mk,
      mem_bsZpowers_iff, toAdd_ofAdd]
    conv_lhs => rw [← Int.mul_ediv_cancel' hkm]
    exact mul_dvd_mul_iff_left hk
  · simp only [HNNExtension.toSubgroup_neg_one, scaleMultIntHom, MonoidHom.coe_mk, OneHom.coe_mk,
      mem_bsZpowers_iff, toAdd_ofAdd]
    conv_lhs => rw [← Int.mul_ediv_cancel' hkn]
    exact mul_dvd_mul_iff_left hk

/-- For nonzero `m, n, k : ℤ` with `k ∣ m` and `k ∣ n`, the canonical subgroup homomorphism
`divSubgroupHom hk hkm hkn : BaumslagSolitar (m / k) (n / k) →* BaumslagSolitar m n` is
injective. -/
theorem divSubgroupHom_injective {m n k : ℤ} (hm : m ≠ 0) (hn : n ≠ 0) (hk : k ≠ 0)
    (hkm : k ∣ m) (hkn : k ∣ n) :
    Function.Injective (divSubgroupHom hk hkm hkn) := by
  have hm' : m / k ≠ 0 := fun h0 ↦ hm (by rw [← Int.mul_ediv_cancel' hkm, h0, mul_zero])
  have hn' : n / k ≠ 0 := fun h0 ↦ hn (by rw [← Int.mul_ediv_cancel' hkn, h0, mul_zero])
  let φ' := bsZpowersEquiv hm' hn'
  let φ := bsZpowersEquiv hm hn
  let ψ : HNNExtension (Multiplicative ℤ) (bsZpowers (m / k)) (bsZpowers (n / k)) φ' →*
      HNNExtension (Multiplicative ℤ) (bsZpowers m) (bsZpowers n) φ :=
    HNNExtension.lift (HNNExtension.of.comp (scaleMultIntHom k)) HNNExtension.t fun x ↦ by
      obtain ⟨r, hr⟩ := mem_bsZpowers_iff.mp x.2
      have hkx : scaleMultIntHom k (x : Multiplicative ℤ) = Multiplicative.ofAdd (m * r) := by
        simp only [scaleMultIntHom, MonoidHom.coe_mk, OneHom.coe_mk, hr, ← mul_assoc,
          Int.mul_ediv_cancel' hkm]
      have hkφx : scaleMultIntHom k ((φ' x : bsZpowers (n / k)) : Multiplicative ℤ) =
          Multiplicative.ofAdd (n * r) := by
        rw [bsZpowersEquiv_apply_coe, hr, Int.mul_ediv_cancel_left r hm', mul_comm r (n / k)]
        simp only [scaleMultIntHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, ← mul_assoc,
          Int.mul_ediv_cancel' hkn]
      simp only [MonoidHom.comp_apply, hkx, hkφx]
      have hconj := HNNExtension.t_mul_of (φ := φ)
        ⟨Multiplicative.ofAdd (m * r), mem_bsZpowers_ofAdd_iff.mpr ⟨r, rfl⟩⟩
      rwa [bsZpowersEquiv_apply_mul hm hn r] at hconj
  have hcomp : (baumslagSolitarEquivHNN hm hn).toMonoidHom.comp (divSubgroupHom hk hkm hkn) =
      ψ.comp (baumslagSolitarEquivHNN hm' hn').toMonoidHom := by
    ext
    · simp [ψ, scaleMultIntHom, ← HNNExtension.of.map_zpow, ofAdd_one_zpow]
    · simp [ψ]
  suffices hψ_inj : Function.Injective ψ by
    have hinj := hψ_inj.comp (baumslagSolitarEquivHNN hm' hn').injective
    intro x y hxy
    have hx_eq : ψ (baumslagSolitarEquivHNN hm' hn' x) =
        baumslagSolitarEquivHNN hm hn (divSubgroupHom hk hkm hkn x) :=
      (DFunLike.congr_fun hcomp x).symm
    have hy_eq : ψ (baumslagSolitarEquivHNN hm' hn' y) =
        baumslagSolitarEquivHNN hm hn (divSubgroupHom hk hkm hkn y) :=
      (DFunLike.congr_fun hcomp y).symm
    exact hinj (hx_eq.trans ((congrArg (baumslagSolitarEquivHNN hm hn) hxy).trans hy_eq.symm))
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  intro x hx
  rw [MonoidHom.mem_ker] at hx
  obtain ⟨d⟩ := HNNExtension.NormalWord.TransversalPair.nonempty
    (Multiplicative ℤ) (bsZpowers (m / k)) (bsZpowers (n / k))
  let w := (HNNExtension.NormalWord.equiv φ' d x).toReducedWord
  have hw_prod : w.prod φ' = x := (HNNExtension.NormalWord.equiv φ' d).symm_apply_apply x
  let wk : HNNExtension.NormalWord.ReducedWord (Multiplicative ℤ) (bsZpowers m) (bsZpowers n) :=
    { head := scaleMultIntHom k w.head
      toList := w.toList.map (fun p ↦ (p.1, scaleMultIntHom k p.2))
      chain := List.isChain_map_of_isChain (fun p ↦ (p.1, scaleMultIntHom k p.2))
        (fun p q hpq hp ↦ hpq ((mem_toSubgroup_scaleMultIntHom_iff hk hkm hkn p.1 p.2).mp hp))
        w.chain }
  have hwk_prod : wk.prod φ = ψ (w.prod φ') := by
    simp only [HNNExtension.NormalWord.ReducedWord.prod, wk, map_mul, map_list_prod, List.map_map]
    have hhead_ψ : HNNExtension.of (φ := φ) (scaleMultIntHom k w.head) =
        ψ (HNNExtension.of w.head) := by simp [ψ]
    have hlist_ψ : w.toList.map
        ((fun x : ℤˣ × Multiplicative ℤ ↦
          (HNNExtension.t (φ := φ)) ^ (x.1 : ℤ) * HNNExtension.of x.2) ∘
          fun p ↦ (p.1, scaleMultIntHom k p.2)) =
        w.toList.map (ψ ∘ fun x : ℤˣ × Multiplicative ℤ ↦
          (HNNExtension.t (φ := φ')) ^ (x.1 : ℤ) * HNNExtension.of x.2) :=
      List.map_congr_left fun ⟨u, g⟩ _ ↦ by simp [ψ]
    rw [hhead_ψ, hlist_ψ]
  rw [hw_prod, hx] at hwk_prod
  have hnil := HNNExtension.ReducedWord.toList_eq_nil_of_mem_of_range φ wk
    ⟨1, (map_one _).trans hwk_prod.symm⟩
  have hw_nil : w.toList = [] := List.map_eq_nil_iff.mp hnil
  have hhead_eq : HNNExtension.of (φ := φ) (scaleMultIntHom k w.head) = HNNExtension.of 1 := by
    simpa [HNNExtension.NormalWord.ReducedWord.prod, wk, hw_nil] using hwk_prod
  have hk_head : k * Multiplicative.toAdd w.head = 0 := by
    simpa [scaleMultIntHom] using
      congrArg Multiplicative.toAdd (HNNExtension.of_injective (φ := φ) hhead_eq)
  have hw_head : w.head = 1 :=
    Multiplicative.toAdd.injective ((mul_eq_zero.mp hk_head).resolve_left hk)
  rw [← hw_prod]
  simp [HNNExtension.NormalWord.ReducedWord.prod, hw_nil, hw_head]

private def mulLast {G : Type*} [Mul G] : List (ℤˣ × G) → G → List (ℤˣ × G)
  | [], _ => []
  | [(u, g)], g₀ => [(u, g * g₀)]
  | p :: q :: rest, g₀ => p :: mulLast (q :: rest) g₀

private lemma map_fst_mulLast {G : Type*} [Mul G] (l : List (ℤˣ × G)) (g₀ : G) :
    (mulLast l g₀).map Prod.fst = l.map Prod.fst := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    cases rest with
    | nil => rfl
    | cons q tail => exact congrArg (p.1 :: ·) ih

private lemma isChain_mulLast {G : Type*} [Group G] {S : ℤˣ → Subgroup G}
    {l : List (ℤˣ × G)}
    (hl : l.IsChain (fun a b ↦ a.2 ∈ S a.1 → a.1 = b.1)) (g₀ : G) :
    (mulLast l g₀).IsChain (fun a b ↦ a.2 ∈ S a.1 → a.1 = b.1) := by
  induction l with
  | nil => exact List.isChain_nil
  | cons p rest ih =>
    cases rest with
    | nil => exact List.isChain_singleton _
    | cons q tail =>
      obtain ⟨hpq, hrest⟩ := List.isChain_cons.mp hl
      refine List.isChain_cons.mpr ⟨?_, ih hrest⟩
      intro b hb hp
      have hfst : Option.map Prod.fst (mulLast (q :: tail) g₀).head? = some q.1 := by
        rw [← List.head?_map, map_fst_mulLast]; rfl
      rw [Option.mem_def.mp hb] at hfst
      have hbq : b.1 = q.1 := Option.some.inj hfst
      exact (hpq q List.head?_cons hp).trans hbq.symm

private lemma prod_map_mulLast {G : Type*} [Group G] {A B : Subgroup G} {φ : A ≃* B}
    {l : List (ℤˣ × G)} (hl : l ≠ []) (g₀ : G) :
    ((mulLast l g₀).map
        (fun x ↦ (HNNExtension.t (φ := φ)) ^ (x.1 : ℤ) * HNNExtension.of x.2)).prod =
      (l.map (fun x ↦ (HNNExtension.t (φ := φ)) ^ (x.1 : ℤ) * HNNExtension.of x.2)).prod *
        HNNExtension.of g₀ := by
  induction l with
  | nil => exact absurd rfl hl
  | cons p rest ih =>
    cases rest with
    | nil => simp [mulLast, mul_assoc]
    | cons q tail =>
      simp only [mulLast, List.map_cons, List.prod_cons, ih (List.cons_ne_nil q tail), mul_assoc]

/-- Whenever `2 ≤ |m|`, `2 ≤ |n|`, and `|m| ≠ |n|`, `BaumslagSolitar m n` has trivial center. -/
theorem center_baumslagSolitar_eq_bot {m n : ℤ} (hm : 2 ≤ |m|) (hn : 2 ≤ |n|) (hmn : |m| ≠ |n|) :
    Subgroup.center (BaumslagSolitar m n) = ⊥ := by
  have hm0 : m ≠ 0 := fun h ↦ by simp [h] at hm
  have hn0 : n ≠ 0 := fun h ↦ by simp [h] at hn
  have hm1 : |m| ≠ 1 := by omega
  have hn1 : |n| ≠ 1 := by omega
  rw [Subgroup.eq_bot_iff_forall]
  intro z hz
  let φ := bsZpowersEquiv hm0 hn0
  let e := baumslagSolitarEquivHNN hm0 hn0
  let x := e z
  have ha : HNNExtension.of (φ := φ) (Multiplicative.ofAdd 1) * x =
      x * HNNExtension.of (φ := φ) (Multiplicative.ofAdd 1) := by
    have hza := congrArg e (Subgroup.mem_center_iff.mp hz (BaumslagSolitar.a m n))
    simpa only [x, e, map_mul, baumslagSolitarEquivHNN_a] using hza
  have ht : Commute x (HNNExtension.t (φ := φ)) := by
    rw [commute_iff_eq]
    have hzt := (congrArg e (Subgroup.mem_center_iff.mp hz (BaumslagSolitar.t m n))).symm
    simpa only [x, e, map_mul, baumslagSolitarEquivHNN_t] using hzt
  obtain ⟨d⟩ := HNNExtension.NormalWord.TransversalPair.nonempty
    (Multiplicative ℤ) (bsZpowers m) (bsZpowers n)
  let w := (HNNExtension.NormalWord.equiv φ d x).toReducedWord
  have hw_prod : w.prod φ = x := (HNNExtension.NormalWord.equiv φ d).symm_apply_apply x
  have hnil : w.toList = [] := by
    by_contra hne
    let w₁ : HNNExtension.NormalWord.ReducedWord (Multiplicative ℤ) (bsZpowers m) (bsZpowers n) :=
      { head := Multiplicative.ofAdd 1 * w.head
        toList := w.toList
        chain := w.chain }
    let w₂ : HNNExtension.NormalWord.ReducedWord (Multiplicative ℤ) (bsZpowers m) (bsZpowers n) :=
      { head := w.head
        toList := mulLast w.toList (Multiplicative.ofAdd 1)
        chain := isChain_mulLast w.chain (Multiplicative.ofAdd 1) }
    have hprod_eq : w₁.prod φ = w₂.prod φ := by
      have hw₁ : w₁.prod φ = HNNExtension.of (Multiplicative.ofAdd 1) * x := by
        simp [HNNExtension.NormalWord.ReducedWord.prod, w₁, ← hw_prod, mul_assoc]
      have hw₂ : w₂.prod φ = x * HNNExtension.of (Multiplicative.ofAdd 1) := by
        simp only [HNNExtension.NormalWord.ReducedWord.prod, w₂, prod_map_mulLast hne, ← mul_assoc]
        rw [← HNNExtension.NormalWord.ReducedWord.prod, hw_prod]
      rw [hw₁, hw₂, ha]
    obtain ⟨_, hcoset⟩ := HNNExtension.ReducedWord.map_fst_eq_and_of_prod_eq φ hprod_eq
    let u := (w.toList.head hne).1
    have hu_mem : u ∈ w₁.toList.head?.map Prod.fst := by
      simp [w₁, u, List.head?_eq_some_head hne]
    have hmem := hcoset u hu_mem
    have hhead : w₁.head⁻¹ * w₂.head = Multiplicative.ofAdd (-1) :=
      Multiplicative.toAdd.injective (by simp [w₁, w₂])
    rw [hhead] at hmem
    rcases Int.units_eq_one_or (-u) with hu1 | hu1 <;> rw [hu1] at hmem
    · exact not_dvd_neg_one_of_abs_ne_one hm1 (mem_bsZpowers_ofAdd_iff.mp hmem)
    · exact not_dvd_neg_one_of_abs_ne_one hn1 (mem_bsZpowers_ofAdd_iff.mp hmem)
  have hx_of : x = HNNExtension.of w.head := by
    simpa [HNNExtension.NormalWord.ReducedWord.prod, hnil] using hw_prod.symm
  rw [hx_of] at ht
  obtain ⟨hc, hφc⟩ := HNNExtension.commute_of_t_iff.mp ht
  obtain ⟨r, hr⟩ := mem_bsZpowers_iff.mp hc
  have hnr : n * r = m * r := by
    have h1 := congrArg Multiplicative.toAdd hφc
    rw [bsZpowersEquiv_apply_coe, hr, Int.mul_ediv_cancel_left r hm0, toAdd_ofAdd,
      mul_comm r n] at h1
    exact h1
  have hnm : n ≠ m := fun heq ↦ hmn (heq ▸ rfl)
  have hr0 : r = 0 := by
    have hsub : (n - m) * r = 0 := by linarith
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hnm)
  have hw_head : w.head = 1 := Multiplicative.toAdd.injective (by simp [hr, hr0])
  exact e.injective (by simp [x, hx_of, hw_head])

/-! ### Residual Finiteness when `|m| = |n|` -/

private lemma addRight_one_zpow_apply {M : ℕ} (k : ℤ) (z : ZMod M) :
    ((Equiv.addRight (1 : ZMod M)) ^ k) z = z + (k : ZMod M) := by
  induction k using Int.induction_on generalizing z with
  | zero => simp
  | succ m ih =>
    rw [zpow_add, zpow_one, Equiv.Perm.mul_apply,
      show Equiv.addRight (1 : ZMod M) z = z + 1 from rfl, ih]
    push_cast; ring
  | pred m ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply,
      show (Equiv.addRight (1 : ZMod M))⁻¹ z = z + -1 from rfl, ih]
    push_cast; ring

private lemma intCast_zmod_ne_zero_of_natAbs_lt {z : ℤ} (hz : z ≠ 0) {M : ℕ}
    (hM : z.natAbs < M) : (z : ZMod M) ≠ 0 := fun h0 ↦ by
  have hdvd : (M : ℤ) ∣ z := (ZMod.intCast_zmod_eq_zero_iff_dvd z M).mp h0
  have hle : M ≤ z.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hz) (Int.natCast_dvd.mp hdvd)
  omega

private lemma compressed_syllables {d : ℕ} :
    ∀ (l : List (ℤˣ × Multiplicative ℤ)) (hne : l ≠ [])
      (_ : l.IsChain (fun p q ↦ (d : ℤ) ∣ Multiplicative.toAdd p.2 → p.1 = q.1)),
      ∃ (k₀ : ℕ) (pairs : List (ℤ × ℤ)) (cLast : ℤ),
        (1 ≤ k₀ ∧ k₀ ≤ l.length) ∧
        (∀ p ∈ pairs, ¬ (d : ℤ) ∣ p.1 ∧ 1 ≤ p.2.natAbs ∧ p.2.natAbs ≤ l.length) ∧
        ∀ {G : Type*} [Group G] (sa st : G), sa ^ (d : ℤ) = 1 →
          (l.map (fun x ↦ st ^ (x.1 : ℤ) * sa ^ Multiplicative.toAdd x.2)).prod =
            st ^ ((k₀ : ℤ) * ((l.head hne).1 : ℤ)) *
              (pairs.map (fun p ↦ sa ^ p.1 * st ^ p.2)).prod * sa ^ cLast
  | [], hne, _ => absurd rfl hne
  | [(u, x)], _, _ =>
    ⟨1, [], Multiplicative.toAdd x, ⟨le_rfl, le_rfl⟩, by simp, fun _ _ _ ↦ by simp⟩
  | (u, x) :: q :: tail, _, hchain => by
    obtain ⟨hq, htail⟩ := List.isChain_cons.mp hchain
    obtain ⟨k', pairs', cLast, ⟨hk'1, hk'len⟩, hpairs', hprod'⟩ :=
      compressed_syllables (q :: tail) (List.cons_ne_nil q tail) htail
    by_cases hdvd : (d : ℤ) ∣ Multiplicative.toAdd x
    · have huq : u = q.1 := hq q List.head?_cons hdvd
      refine ⟨k' + 1, pairs', cLast, ⟨by omega, by simpa using Nat.succ_le_succ hk'len⟩,
        fun p hp ↦ ⟨(hpairs' p hp).1, (hpairs' p hp).2.1,
          le_trans (hpairs' p hp).2.2 (Nat.le_succ _)⟩, ?_⟩
      intro G _ sa st hsa
      obtain ⟨r, hr⟩ := hdvd
      have hsax : sa ^ Multiplicative.toAdd x = 1 := by rw [hr, zpow_mul, hsa, one_zpow]
      have hih := hprod' sa st hsa
      simp only [List.head_cons] at hih ⊢
      rw [List.map_cons, List.prod_cons, hih, hsax, mul_one, ← huq, ← mul_assoc, ← mul_assoc,
        ← zpow_add]
      congr 2; congr 1; push_cast; ring
    · refine ⟨1, (Multiplicative.toAdd x, (k' : ℤ) * (q.1 : ℤ)) :: pairs', cLast,
        ⟨le_rfl, Nat.succ_pos _⟩, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · have hu_abs : (q.1 : ℤ).natAbs = 1 := by
            rcases Int.units_eq_one_or q.1 with h | h <;> simp [h]
          have hnatAbs : ((k' : ℤ) * (q.1 : ℤ)).natAbs = k' := by
            rw [Int.natAbs_mul, Int.natAbs_natCast, hu_abs, mul_one]
          exact ⟨hdvd, by omega, by simpa [hnatAbs] using le_trans hk'len (Nat.le_succ _)⟩
        · exact ⟨(hpairs' p hp').1, (hpairs' p hp').2.1,
            le_trans (hpairs' p hp').2.2 (Nat.le_succ _)⟩
      · intro G _ sa st hsa
        have hih := hprod' sa st hsa
        simp only [List.head_cons] at hih ⊢
        rw [List.map_cons, List.prod_cons, hih, List.map_cons, List.prod_cons]
        simp only [Nat.cast_one, one_mul, mul_assoc]

private def stepShiftA {L d M : ℕ} : Equiv.Perm (Fin (L + 1) × ZMod d × ZMod M) where
  toFun p := (p.1, p.2.1 + 1, p.2.2)
  invFun p := (p.1, p.2.1 - 1, p.2.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

private lemma stepShiftA_zpow_apply {L d M : ℕ} (k : ℤ) (i : Fin (L + 1)) (x : ZMod d)
    (y : ZMod M) :
    ((stepShiftA : Equiv.Perm (Fin (L + 1) × ZMod d × ZMod M)) ^ k) (i, x, y) =
      (i, x + (k : ZMod d), y) := by
  induction k using Int.induction_on generalizing x with
  | zero => simp
  | succ m ih =>
    rw [zpow_add, zpow_one, Equiv.Perm.mul_apply,
      show stepShiftA (i, x, y) = (i, x + 1, y) from rfl, ih]
    ext <;> simp; ring
  | pred m ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply,
      show stepShiftA⁻¹ (i, x, y) = (i, x - 1, y) from rfl, ih]
    ext <;> simp; ring

private lemma stepShiftA_zpow_self (L d M : ℕ) :
    (stepShiftA : Equiv.Perm (Fin (L + 1) × ZMod d × ZMod M)) ^ (d : ℤ) = 1 :=
  Equiv.Perm.ext fun ⟨i, x, y⟩ ↦ by
    rw [stepShiftA_zpow_apply]
    simp

private def stepShiftB {L d M : ℕ} : Equiv.Perm (Fin (L + 1) × ZMod d × ZMod M) where
  toFun p := (p.1, p.2.1, p.2.2 + 1)
  invFun p := (p.1, p.2.1, p.2.2 - 1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

private lemma stepShiftB_zpow_apply {L d M : ℕ} (k : ℤ) (i : Fin (L + 1)) (x : ZMod d)
    (y : ZMod M) :
    ((stepShiftB : Equiv.Perm (Fin (L + 1) × ZMod d × ZMod M)) ^ k) (i, x, y) =
      (i, x, y + (k : ZMod M)) := by
  induction k using Int.induction_on generalizing y with
  | zero => simp
  | succ m ih =>
    rw [zpow_add, zpow_one, Equiv.Perm.mul_apply,
      show stepShiftB (i, x, y) = (i, x, y + 1) from rfl, ih]
    ext <;> simp; ring
  | pred m ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply,
      show stepShiftB⁻¹ (i, x, y) = (i, x, y - 1) from rfl, ih]
    ext <;> simp; ring

private def stepTauFun {L d M : ℕ} (a : Fin L → ZMod d) (b : Fin (L + 1) → ZMod M)
    (p : Fin (L + 1) × ZMod d × ZMod M) : Fin (L + 1) × ZMod d × ZMod M :=
  if p.2 = (0, 0) then
    if hlt : p.1.val < L then
      let j : Fin L := ⟨p.1.val, hlt⟩
      (j.succ, a j, b j.succ)
    else p
  else if hpos : 0 < p.1.val then
    let j : Fin L := ⟨p.1.val - 1, by omega⟩
    if p.2 = (a j, b p.1) then
      (j.castSucc, 0, 0)
    else p
  else p

private lemma stepTauFun_zero_zero_of_lt {L d M : ℕ} (a : Fin L → ZMod d)
    (b : Fin (L + 1) → ZMod M) {i : Fin (L + 1)} (hlt : i.val < L) :
    stepTauFun a b (i, 0, 0) = ((⟨i.val, hlt⟩ : Fin L).succ, a ⟨i.val, hlt⟩,
      b (⟨i.val, hlt⟩ : Fin L).succ) := by
  simp [stepTauFun, hlt]

private lemma stepTauFun_zero_zero_of_not_lt {L d M : ℕ} (a : Fin L → ZMod d)
    (b : Fin (L + 1) → ZMod M) {i : Fin (L + 1)} (hlt : ¬ i.val < L) :
    stepTauFun a b (i, 0, 0) = (i, 0, 0) := by
  simp [stepTauFun, hlt]

private lemma stepTauFun_succ_ab {L d M : ℕ} {a : Fin L → ZMod d} (ha : ∀ j, a j ≠ 0)
    (b : Fin (L + 1) → ZMod M) (j : Fin L) :
    stepTauFun a b (j.succ, a j, b j.succ) = (j.castSucc, 0, 0) := by
  unfold stepTauFun
  have hne : (a j, b j.succ) ≠ (0, 0) := fun h ↦ ha j (Prod.mk.inj h).1
  simp only [hne, ↓reduceIte, Fin.val_succ, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]

private lemma stepTauFun_involutive {L d M : ℕ} {a : Fin L → ZMod d} (ha : ∀ j, a j ≠ 0)
    (b : Fin (L + 1) → ZMod M) :
    Function.Involutive (stepTauFun a b) := by
  rintro ⟨i, x, y⟩
  by_cases hxy : (x, y) = (0, 0)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
    by_cases hlt : i.val < L
    · rw [stepTauFun_zero_zero_of_lt a b hlt, stepTauFun_succ_ab ha b ⟨i.val, hlt⟩]
      exact Prod.ext (Fin.ext rfl) rfl
    · rw [stepTauFun_zero_zero_of_not_lt a b hlt, stepTauFun_zero_zero_of_not_lt a b hlt]
  · by_cases hpos : 0 < i.val
    · let j : Fin L := ⟨i.val - 1, by omega⟩
      have hi : j.succ = i := Fin.ext (by simp [j]; omega)
      by_cases hpab : (x, y) = (a ⟨i.val - 1, by omega⟩, b i)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpab
        change stepTauFun a b (stepTauFun a b (i, a j, b i)) = (i, a j, b i)
        rw [← hi, stepTauFun_succ_ab ha b j, stepTauFun_zero_zero_of_lt a b j.isLt]
        simp [Fin.eta]
      · have hfix : stepTauFun a b (i, x, y) = (i, x, y) := by
          unfold stepTauFun
          simp only [hxy, ↓reduceIte, hpos, ↓reduceDIte, hpab]
        rw [hfix, hfix]
    · have hfix : stepTauFun a b (i, x, y) = (i, x, y) := by
        unfold stepTauFun
        simp only [hxy, ↓reduceIte, hpos, ↓reduceDIte]
      rw [hfix, hfix]

private def stepTau {L d M : ℕ} {a : Fin L → ZMod d} (ha : ∀ j, a j ≠ 0)
    (b : Fin (L + 1) → ZMod M) : Equiv.Perm (Fin (L + 1) × ZMod d × ZMod M) where
  toFun := stepTauFun a b
  invFun := stepTauFun a b
  left_inv := stepTauFun_involutive ha b
  right_inv := stepTauFun_involutive ha b

private lemma stepTau_inv {L d M : ℕ} {a : Fin L → ZMod d} (ha : ∀ j, a j ≠ 0)
    (b : Fin (L + 1) → ZMod M) :
    (stepTau ha b)⁻¹ = stepTau ha b := rfl

private lemma stepTau_last_zero {L d M : ℕ} {a : Fin L → ZMod d} (ha : ∀ j, a j ≠ 0)
    (b : Fin (L + 1) → ZMod M) :
    stepTau ha b (Fin.last L, 0, 0) = (Fin.last L, 0, 0) :=
  stepTauFun_zero_zero_of_not_lt a b (by simp)

private lemma stepTau_zero_ne_zero {L d M : ℕ} {a : Fin L → ZMod d} (ha : ∀ j, a j ≠ 0)
    (b : Fin (L + 1) → ZMod M) (i : Fin (L + 1)) {y : ZMod M} (hy : y ≠ 0) :
    stepTau ha b (i, 0, y) = (i, 0, y) := by
  change stepTauFun a b (i, 0, y) = (i, 0, y)
  unfold stepTauFun
  have hxy : ((0 : ZMod d), y) ≠ (0, 0) := fun h ↦ hy (Prod.mk.inj h).2
  simp only [hxy, ↓reduceIte]
  split_ifs with hpos hpab
  · exact absurd (Prod.mk.inj hpab).1.symm (ha _)
  · rfl
  · rfl

private lemma stepTau_succ_ab {L d M : ℕ} {a : Fin L → ZMod d} (ha : ∀ j, a j ≠ 0)
    (b : Fin (L + 1) → ZMod M) (j : Fin L) :
    stepTau ha b (j.succ, a j, b j.succ) = (j.castSucc, 0, 0) :=
  stepTauFun_succ_ab ha b j

private def suffixFrom {G : Type*} [Group G] (sa st : G) {L : ℕ}
    (c : Fin L → ℤ) (e : Fin (L + 1) → ℤ) (k : ℕ) (_ : k ≤ L) : G :=
  if hlt : k < L then
    st ^ e ⟨k, by omega⟩ * sa ^ c ⟨k, hlt⟩ * suffixFrom sa st c e (k + 1) (by omega)
  else
    st ^ e (Fin.last L)
termination_by L - k

private lemma suffixFrom_eq_drop {G : Type*} [Group G] (sa st : G) (e₀ : ℤ)
    (pairs : List (ℤ × ℤ)) (k : ℕ) (hk : k ≤ pairs.length) :
    suffixFrom sa st (fun j : Fin pairs.length ↦ pairs[j.val].1)
      (Fin.cons (α := fun _ ↦ ℤ) e₀ (fun j : Fin pairs.length ↦ pairs[j.val].2)) k hk =
      st ^ (Fin.cons (α := fun _ ↦ ℤ) e₀ (fun j : Fin pairs.length ↦ pairs[j.val].2)
          ⟨k, by omega⟩) *
        ((pairs.drop k).map (fun p ↦ sa ^ p.1 * st ^ p.2)).prod := by
  unfold suffixFrom
  split_ifs with hlt
  · rw [suffixFrom_eq_drop sa st e₀ pairs (k + 1) (by omega), List.drop_eq_getElem_cons hlt]
    simp only [List.map_cons, List.prod_cons, mul_assoc]
    have he_succ : Fin.cons (α := fun _ ↦ ℤ) e₀ (fun j : Fin pairs.length ↦ pairs[j.val].2)
        ⟨k + 1, by omega⟩ = pairs[k].2 :=
      Fin.cons_succ (α := fun _ ↦ ℤ) e₀ (fun j : Fin pairs.length ↦ pairs[j.val].2) ⟨k, hlt⟩
    rw [he_succ]
  · have hk_eq : k = pairs.length := by omega
    subst hk_eq
    simp [Fin.last]
termination_by pairs.length - k

private lemma suffixFrom_apply_last {L d M : ℕ} (c : Fin L → ℤ) (e : Fin (L + 1) → ℤ)
    (hc : ∀ j, (c j : ZMod d) ≠ 0) (he : ∀ i, (e i : ZMod M) ≠ 0) (k : ℕ) (hk : k ≤ L) :
    let b : Fin (L + 1) → ZMod M := fun i ↦ (e i : ZMod M)
    let st := stepTau hc b * stepShiftB * (stepTau hc b)⁻¹
    (suffixFrom stepShiftA st c e k hk) (Fin.last L, 0, 0) =
      (⟨k, by omega⟩, 0, b ⟨k, by omega⟩) := by
  intro b st
  have hst_zpow : ∀ r : ℤ, st ^ r = stepTau hc b * stepShiftB ^ r * (stepTau hc b)⁻¹ := fun r ↦ by
    simpa only [st, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] using
      (map_zpow (MulAut.conj (stepTau hc b)).toMonoidHom stepShiftB r).symm
  unfold suffixFrom
  split_ifs with hlt
  · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, suffixFrom_apply_last c e hc he (k + 1) _]
    let j : Fin L := ⟨k, hlt⟩
    change (st ^ e j.castSucc) ((stepShiftA ^ c j) (j.succ, 0, b j.succ)) =
      (j.castSucc, 0, b j.castSucc)
    rw [stepShiftA_zpow_apply, zero_add, hst_zpow, stepTau_inv, Equiv.Perm.mul_apply,
      Equiv.Perm.mul_apply, stepTau_succ_ab hc b j, stepShiftB_zpow_apply, zero_add,
      stepTau_zero_ne_zero hc b j.castSucc (he j.castSucc)]
  · have hk_eq : k = L := by omega
    have hfin : (⟨k, by omega⟩ : Fin (L + 1)) = Fin.last L := Fin.ext hk_eq
    rw [hst_zpow, stepTau_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      stepTau_last_zero hc b, stepShiftB_zpow_apply, zero_add,
      stepTau_zero_ne_zero hc b (Fin.last L) (he (Fin.last L)), hfin]
termination_by L - k

private lemma residuallyFinite_baumslagSolitar_pos_of_abs_eq {d : ℕ} (hd : 2 ≤ d) {n : ℤ}
    (hn_cases : n = (d : ℤ) ∨ n = -(d : ℤ)) :
    Group.ResiduallyFinite (BaumslagSolitar (d : ℤ) n) := by
  have hd0 : (d : ℤ) ≠ 0 := by omega
  have hn0 : n ≠ 0 := by rcases hn_cases with rfl | rfl <;> omega
  refine Group.residuallyFinite_of_forall_exists_finite_monoidHom.{0} fun g hg ↦ ?_
  let φ := bsZpowersEquiv hd0 hn0
  let eHNN := baumslagSolitarEquivHNN hd0 hn0
  obtain ⟨tr⟩ := HNNExtension.NormalWord.TransversalPair.nonempty
    (Multiplicative ℤ) (bsZpowers (d : ℤ)) (bsZpowers n)
  let nw := HNNExtension.NormalWord.equiv φ tr (eHNN g)
  let w := nw.toReducedWord
  have hw_prod : eHNN.symm (w.prod φ) = g := by
    have hnw : nw.prod φ = eHNN g := (HNNExtension.NormalWord.equiv φ tr).symm_apply_apply (eHNN g)
    change eHNN.symm (nw.prod φ) = g
    rw [hnw, eHNN.symm_apply_apply]
  have hg_word : g = (BaumslagSolitar.a (d : ℤ) n) ^ Multiplicative.toAdd w.head *
      (w.toList.map (fun x ↦ (BaumslagSolitar.t (d : ℤ) n) ^ (x.1 : ℤ) *
        (BaumslagSolitar.a (d : ℤ) n) ^ Multiplicative.toAdd x.2)).prod := by
    rw [← hw_prod, HNNExtension.NormalWord.ReducedWord.prod, map_mul, map_list_prod, List.map_map]
    have hhead_symm : eHNN.symm (HNNExtension.of w.head) =
        (BaumslagSolitar.a (d : ℤ) n) ^ Multiplicative.toAdd w.head :=
      baumslagSolitarEquivHNN_symm_of hd0 hn0 w.head
    have hlist_symm : w.toList.map
        (eHNN.symm ∘ fun x : ℤˣ × Multiplicative ℤ ↦
          (HNNExtension.t (φ := φ)) ^ (x.1 : ℤ) * HNNExtension.of x.2) =
        w.toList.map (fun x : ℤˣ × Multiplicative ℤ ↦
          (BaumslagSolitar.t (d : ℤ) n) ^ (x.1 : ℤ) *
            (BaumslagSolitar.a (d : ℤ) n) ^ Multiplicative.toAdd x.2) :=
      List.map_congr_left fun ⟨u, x⟩ _ ↦ by
        simp only [Function.comp_apply, map_mul, map_zpow]
        rw [show eHNN.symm (HNNExtension.t (φ := φ)) = BaumslagSolitar.t (d : ℤ) n from
              baumslagSolitarEquivHNN_symm_t hd0 hn0,
            show eHNN.symm (HNNExtension.of x) =
              (BaumslagSolitar.a (d : ℤ) n) ^ Multiplicative.toAdd x from
              baumslagSolitarEquivHNN_symm_of hd0 hn0 x]
    rw [hhead_symm, hlist_symm]
  by_cases hnil : w.toList = []
  · let c := Multiplicative.toAdd w.head
    have hc : c ≠ 0 := fun hc0 ↦ hg (by simp [hg_word, hnil, c, hc0])
    let M : ℕ := c.natAbs + 1
    have : NeZero M := ⟨Nat.succ_ne_zero _⟩
    let α : Equiv.Perm (ZMod M) := Equiv.addRight (1 : ZMod M)
    let β : Equiv.Perm (ZMod M) := if n = (d : ℤ) then Equiv.refl (ZMod M) else Equiv.neg (ZMod M)
    have hrel : β * α ^ (d : ℤ) * β⁻¹ = α ^ n := by
      rcases hn_cases with rfl | rfl
      · have hβ : β = 1 := ite_eq_left rfl
        rw [hβ, one_mul, inv_one, mul_one]
      · have hne : -(d : ℤ) ≠ (d : ℤ) := by omega
        have hβ : β = Equiv.neg (ZMod M) := ite_eq_right hne
        rw [hβ]
        apply Equiv.Perm.ext; intro z
        have hneg_inv : (Equiv.neg (ZMod M))⁻¹ = Equiv.neg (ZMod M) := by ext; rfl
        rw [hneg_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
        change -(((Equiv.addRight (1 : ZMod M)) ^ (d : ℤ)) (-z)) =
          ((Equiv.addRight (1 : ZMod M)) ^ (-(d : ℤ))) z
        rw [addRight_one_zpow_apply, addRight_one_zpow_apply]
        push_cast; ring
    refine ⟨Equiv.Perm (ZMod M), inferInstance, inferInstance, BaumslagSolitar.lift α β hrel,
      fun hmap ↦ ?_⟩
    have heval := congrArg (fun σ : Equiv.Perm (ZMod M) ↦ σ 0) hmap
    simp only [hg_word, hnil, List.map_nil, List.prod_nil, mul_one, map_zpow,
      BaumslagSolitar.lift_a, Equiv.Perm.one_apply] at heval
    change ((Equiv.addRight (1 : ZMod M)) ^ c) 0 = 0 at heval
    rw [addRight_one_zpow_apply, zero_add] at heval
    exact intCast_zmod_ne_zero_of_natAbs_lt hc (Nat.lt_succ_self _) heval
  · have hchain_d : w.toList.IsChain
        (fun p q ↦ (d : ℤ) ∣ Multiplicative.toAdd p.2 → p.1 = q.1) := by
      refine w.chain.imp fun p q hpq hdvd ↦ hpq ?_
      rcases Int.units_eq_one_or p.1 with hp1 | hp1 <;> rw [hp1]
      · exact mem_bsZpowers_iff.mpr hdvd
      · rcases hn_cases with rfl | rfl
        · exact mem_bsZpowers_iff.mpr hdvd
        · simpa only [HNNExtension.toSubgroup_neg_one, bsZpowers_neg] using
            mem_bsZpowers_iff.mpr hdvd
    obtain ⟨k₀, pairs, cLast, ⟨hk₀1, hk₀len⟩, hpairs, hcomp_prod⟩ :=
      compressed_syllables w.toList hnil hchain_d
    let M : ℕ := w.toList.length + 2
    have : NeZero d := ⟨by omega⟩
    have : NeZero M := ⟨by omega⟩
    let L : ℕ := pairs.length
    let e₀ : ℤ := (k₀ : ℤ) * ((w.toList.head hnil).1 : ℤ)
    let cVec : Fin L → ℤ := fun j ↦ pairs[j.val].1
    let eVec : Fin (L + 1) → ℤ := Fin.cons e₀ (fun j ↦ pairs[j.val].2)
    have hc_ne : ∀ j : Fin L, (cVec j : ZMod d) ≠ 0 := fun j hj0 ↦
      (hpairs pairs[j.val] (List.getElem_mem _)).1
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp hj0)
    have he_ne : ∀ i : Fin (L + 1), (eVec i : ZMod M) ≠ 0 := by
      refine Fin.cases ?_ (fun j ↦ ?_)
      · have hu_abs : ((w.toList.head hnil).1 : ℤ).natAbs = 1 := by
          rcases Int.units_eq_one_or (w.toList.head hnil).1 with h | h <;> simp [h]
        have he₀_abs : e₀.natAbs = k₀ := by
          rw [Int.natAbs_mul, Int.natAbs_natCast, hu_abs, mul_one]
        have he₀_ne : e₀ ≠ 0 := Int.natAbs_pos.mp (by omega)
        exact intCast_zmod_ne_zero_of_natAbs_lt he₀_ne (by omega)
      · obtain ⟨_, hpj1, hpjlen⟩ := hpairs pairs[j.val] (List.getElem_mem _)
        simp only [eVec, Fin.cons_succ]
        have hpj_ne : pairs[j.val].2 ≠ 0 := Int.natAbs_pos.mp (by omega)
        exact intCast_zmod_ne_zero_of_natAbs_lt hpj_ne (by omega)
    let bVec : Fin (L + 1) → ZMod M := fun i ↦ (eVec i : ZMod M)
    let σa : Equiv.Perm (Fin (L + 1) × ZMod d × ZMod M) := stepShiftA
    let σt : Equiv.Perm (Fin (L + 1) × ZMod d × ZMod M) :=
      stepTau hc_ne bVec * stepShiftB * (stepTau hc_ne bVec)⁻¹
    have hrel : σt * σa ^ (d : ℤ) * σt⁻¹ = σa ^ n := by
      change σt * stepShiftA ^ (d : ℤ) * σt⁻¹ = stepShiftA ^ n
      rw [stepShiftA_zpow_self, mul_one, mul_inv_cancel]
      rcases hn_cases with rfl | rfl
      · exact (stepShiftA_zpow_self L d M).symm
      · rw [zpow_neg, stepShiftA_zpow_self, inv_one]
    let ψ : BaumslagSolitar (d : ℤ) n →* Equiv.Perm (Fin (L + 1) × ZMod d × ZMod M) :=
      BaumslagSolitar.lift σa σt hrel
    refine ⟨Equiv.Perm (Fin (L + 1) × ZMod d × ZMod M), inferInstance, inferInstance, ψ,
      fun hmap ↦ ?_⟩
    let pStart : Fin (L + 1) × ZMod d × ZMod M := (Fin.last L, -(cLast : ZMod d), 0)
    have hψg : ψ g = σa ^ Multiplicative.toAdd w.head *
        (suffixFrom σa σt cVec eVec 0 (Nat.zero_le L) * σa ^ cLast) := by
      rw [hg_word, map_mul, map_zpow, map_list_prod, List.map_map]
      have hψa : ψ (BaumslagSolitar.a (d : ℤ) n) = σa := BaumslagSolitar.lift_a _ _ _
      rw [hψa]
      have hmap_eq : w.toList.map
          (ψ ∘ fun x ↦ (BaumslagSolitar.t (d : ℤ) n) ^ (x.1 : ℤ) *
            (BaumslagSolitar.a (d : ℤ) n) ^ Multiplicative.toAdd x.2) =
          w.toList.map (fun x ↦ σt ^ (x.1 : ℤ) * σa ^ Multiplicative.toAdd x.2) :=
        List.map_congr_left fun ⟨u, x⟩ _ ↦ by simp [ψ]
      rw [hmap_eq, hcomp_prod σa σt (stepShiftA_zpow_self L d M)]
      have hdrop0 := suffixFrom_eq_drop σa σt e₀ pairs 0 (Nat.zero_le L)
      simp only [Fin.zero_eta, Fin.cons_zero, List.drop_zero] at hdrop0
      change σa ^ Multiplicative.toAdd w.head *
          (σt ^ e₀ * (pairs.map (fun p ↦ σa ^ p.1 * σt ^ p.2)).prod * σa ^ cLast) =
        σa ^ Multiplicative.toAdd w.head *
          (suffixFrom σa σt cVec eVec 0 (Nat.zero_le L) * σa ^ cLast)
      rw [hdrop0, mul_assoc]
    have heval : (ψ g) pStart = (0, ((Multiplicative.toAdd w.head : ℤ) : ZMod d), bVec 0) := by
      rw [hψg, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      have h1 : (σa ^ cLast) pStart = (Fin.last L, 0, 0) := by
        change (stepShiftA ^ cLast) (Fin.last L, -(cLast : ZMod d), 0) = (Fin.last L, 0, 0)
        rw [stepShiftA_zpow_apply, neg_add_cancel]
      rw [h1, suffixFrom_apply_last cVec eVec hc_ne he_ne 0 (Nat.zero_le L)]
      change (stepShiftA ^ Multiplicative.toAdd w.head) (0, 0, bVec 0) = _
      rw [stepShiftA_zpow_apply, zero_add]
    have hfix : (ψ g) pStart = pStart := by rw [hmap]; rfl
    have hb0 : bVec 0 = 0 := (Prod.mk.inj (Prod.mk.inj (heval.symm.trans hfix)).2).2
    exact he_ne 0 hb0

/-- Whenever `m ≠ 0` and `|m| = |n|`, `BaumslagSolitar m n` is residually finite. -/
theorem residuallyFinite_baumslagSolitar_of_abs_eq {m n : ℤ} (hm : m ≠ 0) (hmn : |m| = |n|) :
    Group.ResiduallyFinite (BaumslagSolitar m n) := by
  have hpos : ∀ {x y : ℤ}, 0 < x → |x| = |y| → Group.ResiduallyFinite (BaumslagSolitar x y) := by
    intro x y hx hxy
    have hxd : x = (x.natAbs : ℤ) := (Int.natAbs_of_nonneg hx.le).symm
    rw [hxd] at hxy ⊢
    rcases eq_or_ne x.natAbs 1 with hd1 | hd1
    · rw [hd1]
      exact BaumslagSolitar.residuallyFinite_of_abs_eq_one (Or.inl (by simp))
    · have hd2 : 2 ≤ x.natAbs := by omega
      have hy : y = (x.natAbs : ℤ) ∨ y = -(x.natAbs : ℤ) := by
        rw [abs_of_nonneg (Nat.cast_nonneg x.natAbs)] at hxy
        exact eq_or_eq_neg_of_abs_eq hxy.symm
      exact residuallyFinite_baumslagSolitar_pos_of_abs_eq hd2 hy
  rcases lt_trichotomy m 0 with hneg | rfl | hpos_m
  · have hrf := hpos (x := -m) (y := -n) (by omega) (by simpa only [abs_neg] using hmn)
    exact (MulEquiv.residuallyFinite_iff (BaumslagSolitar.negMulEquiv m n)).mp hrf
  · exact absurd rfl hm
  · exact hpos hpos_m hmn

/-! ### Meskin's Complete Residual Finiteness Classification -/

/-- Whenever `2 ≤ |m|`, `n ≠ 0`, `|m| ≠ |n|`, and `m ∣ n`, `BaumslagSolitar m n` is not residually
finite. -/
theorem not_residuallyFinite_baumslagSolitar_of_dvd {m n : ℤ} (hm : 2 ≤ |m|) (hn : n ≠ 0)
    (hmn : |m| ≠ |n|) (hdvd : m ∣ n) :
    ¬ Group.ResiduallyFinite (BaumslagSolitar m n) := by
  have hm0 : m ≠ 0 := fun h ↦ by simp [h] at hm
  have hm1 : |m| ≠ 1 := by omega
  obtain ⟨ℓ, rfl⟩ := hdvd
  have hℓ0 : ℓ ≠ 0 := right_ne_zero_of_mul hn
  have hℓ1 : |ℓ| ≠ 1 := fun h1 ↦ hmn (by rw [abs_mul, h1, mul_one])
  have hndvd : ¬ (m * ℓ) ∣ m := by
    rintro ⟨q, hq⟩
    have h1 : ℓ * q = 1 := mul_left_cancel₀ hm0 (by linarith)
    have hℓ_unit : ℓ.natAbs = 1 := Nat.eq_one_of_mul_eq_one_right
      (by simpa [Int.natAbs_mul] using congrArg Int.natAbs h1)
    have hℓ_abs := Int.natCast_natAbs ℓ
    exact hℓ1 (by omega)
  let w : BaumslagSolitar m (m * ℓ) :=
    ⁅(BaumslagSolitar.t m (m * ℓ))⁻¹ * (BaumslagSolitar.a m (m * ℓ)) ^ m *
      BaumslagSolitar.t m (m * ℓ), BaumslagSolitar.a m (m * ℓ)⁆
  have hw : w ≠ 1 := fun h1 ↦ not_commute_conj_t_inv_a_zpow hm0 hn hndvd hm1
    (commutatorElement_eq_one_iff_commute.mp h1)
  intro hrf
  obtain ⟨Q, _, _, φ, hφw⟩ :=
    (Group.residuallyFinite_iff_forall_exists_fintype_monoidHom _).mp hrf w hw
  let A : Q := φ (BaumslagSolitar.a m (m * ℓ))
  let B : Q := A ^ m
  let T : Q := φ (BaumslagSolitar.t m (m * ℓ))
  have hconjB : T * B * T⁻¹ = B ^ ℓ := by
    have hc := congrArg φ (BaumslagSolitar.conj_t_a_zpow m (m * ℓ))
    simpa only [map_mul, map_zpow, map_inv, zpow_mul] using hc
  let H : Subgroup Q := Subgroup.zpowers B
  let f : H → H := fun x ↦ ⟨T * (x : Q) * T⁻¹, by
    obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.mp x.2
    rw [← hr]
    have hmap := map_zpow (MulAut.conj T).toMonoidHom B r
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hmap
    rw [hmap, hconjB, ← zpow_mul]
    exact Subgroup.zpow_mem_zpowers B (ℓ * r)⟩
  have hf_inj : Function.Injective f := fun x y hxy ↦
    Subtype.ext ((MulAut.conj T).injective (congrArg Subtype.val hxy))
  have hf_surj : Function.Surjective f := Finite.injective_iff_surjective.mp hf_inj
  obtain ⟨⟨x, hx⟩, hfx⟩ := hf_surj ⟨B, Subgroup.mem_zpowers B⟩
  have hx_eq : T⁻¹ * B * T = x := by
    have hval : T * x * T⁻¹ = B := congrArg Subtype.val hfx
    rw [← hval]; group
  obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.mp hx
  have hcommQ : Commute (T⁻¹ * B * T) A := by
    rw [hx_eq, ← hr, ← zpow_mul]
    exact (Commute.refl A).zpow_left (m * r)
  have hφw1 : φ w = 1 := by
    simpa only [w, map_commutatorElement, map_mul, map_inv, map_zpow] using
      commutatorElement_eq_one_iff_commute.mpr hcommQ
  exact hφw hφw1

/-- **Meskin's classification**: for nonzero integers `m ≠ 0` and `n ≠ 0`, `BaumslagSolitar m n`
is residually finite if and only if `|m| = 1`, `|n| = 1`, or `|m| = |n|`. -/
theorem baumslagSolitar_residuallyFinite_iff {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0) :
    Group.ResiduallyFinite (BaumslagSolitar m n) ↔ |m| = 1 ∨ |n| = 1 ∨ |m| = |n| := by
  refine ⟨fun hrf ↦ ?_, ?_⟩
  · by_contra hnot
    push Not at hnot
    obtain ⟨hm1, hn1, hmn⟩ := hnot
    have hm_pos : 0 < |m| := abs_pos.mpr hm
    have hn_pos : 0 < |n| := abs_pos.mpr hn
    have hm2 : 2 ≤ |m| := by omega
    have hn2 : 2 ≤ |n| := by omega
    by_cases hmn_dvd : m ∣ n
    · exact not_residuallyFinite_baumslagSolitar_of_dvd hm2 hn hmn hmn_dvd hrf
    · by_cases hnm_dvd : n ∣ m
      · have hrf_swap := (MulEquiv.residuallyFinite_iff (BaumslagSolitar.swapMulEquiv m n)).mpr hrf
        exact not_residuallyFinite_baumslagSolitar_of_dvd hn2 hm hmn.symm hnm_dvd hrf_swap
      · let d : ℕ := Int.gcd m n
        have hd_pos : 0 < d := Int.gcd_pos_of_ne_zero_left n hm
        let k : ℤ := (d : ℤ)
        have hk : k ≠ 0 := by omega
        have hkm : k ∣ m := Int.gcd_dvd_left m n
        have hkn : k ∣ n := Int.gcd_dvd_right m n
        have hm'0 : m / k ≠ 0 := fun h0 ↦ hm (by rw [← Int.mul_ediv_cancel' hkm, h0, mul_zero])
        have hn'0 : n / k ≠ 0 := fun h0 ↦ hn (by rw [← Int.mul_ediv_cancel' hkn, h0, mul_zero])
        have hm'_pos : 0 < |m / k| := abs_pos.mpr hm'0
        have hn'_pos : 0 < |n / k| := abs_pos.mpr hn'0
        have hm'1 : |m / k| ≠ 1 := by
          intro h1
          rcases eq_or_eq_neg_of_abs_eq h1 with h | h
          · have hmk : m = k := by simpa [h] using (Int.mul_ediv_cancel' hkm).symm
            exact hmn_dvd (hmk ▸ hkn)
          · have hmk : m = -k := by simpa [h] using (Int.mul_ediv_cancel' hkm).symm
            exact hmn_dvd (hmk ▸ neg_dvd.mpr hkn)
        have hn'1 : |n / k| ≠ 1 := by
          intro h1
          rcases eq_or_eq_neg_of_abs_eq h1 with h | h
          · have hnk : n = k := by simpa [h] using (Int.mul_ediv_cancel' hkn).symm
            exact hnm_dvd (hnk ▸ hkm)
          · have hnk : n = -k := by simpa [h] using (Int.mul_ediv_cancel' hkn).symm
            exact hnm_dvd (hnk ▸ neg_dvd.mpr hkm)
        have hcop : Int.gcd (m / k) (n / k) = 1 := by
          have hmul : d * Int.gcd (m / k) (n / k) = d * 1 := by
            calc d * Int.gcd (m / k) (n / k)
                = k.natAbs * Int.gcd (m / k) (n / k) := rfl
              _ = Int.gcd (k * (m / k)) (k * (n / k)) := (Int.gcd_mul_left k _ _).symm
              _ = d * 1 := by rw [Int.mul_ediv_cancel' hkm, Int.mul_ediv_cancel' hkn, mul_one]
          exact Nat.eq_of_mul_eq_mul_left hd_pos hmul
        have hrf_sub : Group.ResiduallyFinite (BaumslagSolitar (m / k) (n / k)) :=
          Group.ResiduallyFinite.of_injective (divSubgroupHom_injective hm hn hk hkm hkn)
        exact BaumslagSolitar.not_residuallyFinite (by omega) (by omega) hcop hrf_sub
  · rintro (hm1 | hn1 | hmn)
    · exact BaumslagSolitar.residuallyFinite_of_abs_eq_one (Or.inl hm1)
    · exact BaumslagSolitar.residuallyFinite_of_abs_eq_one (Or.inr hn1)
    · exact residuallyFinite_baumslagSolitar_of_abs_eq hm hmn

/-! ### Prime Divisor Sets $\pi(m)$ and Non-Hopficity when $\pi(m) \neq \pi(n)$ -/

/-- Set $\pi(m)$ of natural primes dividing the integer $m$. -/
@[expose] def primeDivisors (m : ℤ) : Set ℕ :=
  {p : ℕ | Nat.Prime p ∧ (p : ℤ) ∣ m}

/-- Definitional unfolding of `primeDivisors`. -/
theorem primeDivisors_def (m : ℤ) :
    primeDivisors m = {p : ℕ | Nat.Prime p ∧ (p : ℤ) ∣ m} := rfl

/-- Membership in `primeDivisors m`. -/
@[simp, grind =] theorem mem_primeDivisors_iff {m : ℤ} {p : ℕ} :
    p ∈ primeDivisors m ↔ Nat.Prime p ∧ (p : ℤ) ∣ m := Iff.rfl

/-- Negating an integer preserves its set of prime divisors. -/
@[simp] theorem primeDivisors_neg (m : ℤ) : primeDivisors (-m) = primeDivisors m := by
  ext p; simp [dvd_neg]

private lemma not_isHopfian_of_prime_dvd_left {m n : ℤ} {p : ℕ}
    (hm0 : m ≠ 0) (hn0 : n ≠ 0) (hn1 : |n| ≠ 1)
    (hp : Nat.Prime p) (hpm : (p : ℤ) ∣ m) (hpn : ¬ (p : ℤ) ∣ n) :
    ¬ Group.IsHopfian (BaumslagSolitar m n) := by
  let ψ : BaumslagSolitar m n →* BaumslagSolitar m n :=
    BaumslagSolitar.lift ((BaumslagSolitar.a m n) ^ (p : ℤ)) (BaumslagSolitar.t m n) (by
      have hconj := map_zpow (MulAut.conj (BaumslagSolitar.t m n)).toMonoidHom
        ((BaumslagSolitar.a m n) ^ m) (p : ℤ)
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
        BaumslagSolitar.conj_t_a_zpow] at hconj
      rw [← zpow_mul, mul_comm (p : ℤ) m, zpow_mul, hconj, ← zpow_mul, mul_comm n (p : ℤ),
        zpow_mul])
  have hsurj : Function.Surjective ψ := by
    have hpn_nat : ¬ p ∣ n.natAbs := fun hdvd ↦
      hpn (Int.natCast_dvd.mpr hdvd)
    have hcop_nat : Nat.Coprime p n.natAbs := hp.coprime_iff_not_dvd.mpr hpn_nat
    have hgcd : Int.gcd (p : ℤ) n = 1 := by simpa [Int.gcd] using hcop_nat
    obtain ⟨u, v, huv⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hgcd
    obtain ⟨q, hmq⟩ := hpm
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← BaumslagSolitar.closure_a_t m n,
      Subgroup.closure_le]
    rintro x (rfl | rfl)
    · have ht : BaumslagSolitar.t m n ∈ ψ.range := ⟨BaumslagSolitar.t m n,
        BaumslagSolitar.lift_t _ _ _⟩
      have hap : (BaumslagSolitar.a m n) ^ (p : ℤ) ∈ ψ.range := ⟨BaumslagSolitar.a m n,
        BaumslagSolitar.lift_a _ _ _⟩
      have ham : (BaumslagSolitar.a m n) ^ m ∈ ψ.range := by
        rw [show (BaumslagSolitar.a m n) ^ m = ((BaumslagSolitar.a m n) ^ (p : ℤ)) ^ q by
          rw [← zpow_mul, ← hmq]]
        exact zpow_mem hap q
      have han : (BaumslagSolitar.a m n) ^ n ∈ ψ.range := by
        rw [← BaumslagSolitar.conj_t_a_zpow m n]
        exact mul_mem (mul_mem ht ham) (inv_mem ht)
      rw [show BaumslagSolitar.a m n =
          ((BaumslagSolitar.a m n) ^ (p : ℤ)) ^ u * ((BaumslagSolitar.a m n) ^ n) ^ v by
        rw [← zpow_mul, ← zpow_mul, ← zpow_add, mul_comm (p : ℤ) u, mul_comm n v, huv, zpow_one]]
      exact mul_mem (zpow_mem hap u) (zpow_mem han v)
    · exact ⟨BaumslagSolitar.t m n, BaumslagSolitar.lift_t _ _ _⟩
  obtain ⟨q, hmq⟩ := hpm
  have hmdvd_q : ¬ m ∣ q := by
    rintro ⟨r, hqr⟩
    have h1 : (p : ℤ) * r = 1 := mul_left_cancel₀ hm0 (by linear_combination -hmq - (p : ℤ) * hqr)
    have hp1 : p ∣ 1 := Int.natAbs_dvd_natAbs.mpr ⟨r, h1.symm⟩
    exact absurd (Nat.dvd_one.mp hp1) hp.ne_one
  let w : BaumslagSolitar m n :=
    ⁅BaumslagSolitar.t m n * (BaumslagSolitar.a m n) ^ q * (BaumslagSolitar.t m n)⁻¹,
      BaumslagSolitar.a m n⁆
  have hw : w ≠ 1 := fun h1 ↦ not_commute_conj_t_a_zpow hm0 hn0 hmdvd_q hn1
    (commutatorElement_eq_one_iff_commute.mp h1)
  have hψw : ψ w = 1 := by
    have hψaq : ψ ((BaumslagSolitar.a m n) ^ q) = (BaumslagSolitar.a m n) ^ m := by
      simp only [ψ, map_zpow, BaumslagSolitar.lift_a, ← zpow_mul, ← hmq]
    have hψconj : ψ (BaumslagSolitar.t m n * (BaumslagSolitar.a m n) ^ q *
        (BaumslagSolitar.t m n)⁻¹) = (BaumslagSolitar.a m n) ^ n := by
      rw [map_mul, map_mul, map_inv, hψaq]
      simp only [ψ, BaumslagSolitar.lift_t, BaumslagSolitar.conj_t_a_zpow]
    rw [show ψ w = ⁅ψ (BaumslagSolitar.t m n * (BaumslagSolitar.a m n) ^ q *
        (BaumslagSolitar.t m n)⁻¹), ψ (BaumslagSolitar.a m n)⁆ from map_commutatorElement ψ _ _,
      hψconj, show ψ (BaumslagSolitar.a m n) = (BaumslagSolitar.a m n) ^ (p : ℤ) from
        BaumslagSolitar.lift_a _ _ _]
    exact commutatorElement_eq_one_iff_commute.mpr ((Commute.refl _).zpow_zpow n (p : ℤ))
  exact fun hhopf ↦ hw (hhopf.injective_of_surjective hsurj (hψw.trans (map_one ψ).symm))

/-- Whenever `m ≠ 0`, `n ≠ 0`, `|m| ≠ 1`, `|n| ≠ 1`, and `primeDivisors m ≠ primeDivisors n`,
`BaumslagSolitar m n` is not Hopfian. -/
theorem not_isHopfian_baumslagSolitar_of_primeDivisors_ne {m n : ℤ}
    (hm0 : m ≠ 0) (hn0 : n ≠ 0) (hm1 : |m| ≠ 1) (hn1 : |n| ≠ 1)
    (hπ : primeDivisors m ≠ primeDivisors n) :
    ¬ Group.IsHopfian (BaumslagSolitar m n) := by
  have hex : ∃ p : ℕ, (p ∈ primeDivisors m ∧ p ∉ primeDivisors n) ∨
      (p ∈ primeDivisors n ∧ p ∉ primeDivisors m) := by
    by_contra h
    apply hπ
    ext p
    exact ⟨fun hm_p ↦ by_contra fun hn_p ↦ h ⟨p, Or.inl ⟨hm_p, hn_p⟩⟩,
      fun hn_p ↦ by_contra fun hm_p ↦ h ⟨p, Or.inr ⟨hn_p, hm_p⟩⟩⟩
  obtain ⟨p, ⟨⟨hp, hpm⟩, hpn⟩ | ⟨⟨hp, hpn⟩, hpm⟩⟩ := hex
  · exact not_isHopfian_of_prime_dvd_left hm0 hn0 hn1 hp hpm
      (fun hdvd ↦ hpn ⟨hp, hdvd⟩)
  · have hswap := not_isHopfian_of_prime_dvd_left hn0 hm0 hm1 hp hpn
      (fun hdvd ↦ hpm ⟨hp, hdvd⟩)
    exact fun hhopf ↦ hswap ((MulEquiv.isHopfian_iff (BaumslagSolitar.swapMulEquiv m n)).mpr hhopf)

/-- When `m ≠ 0` and `¬ m ∣ n`, dividing both `m` and `n` by `k = (Int.gcd m n : ℤ)` produces
parameters with distinct sets of prime divisors. -/
theorem primeDivisors_ediv_gcd_ne {m n : ℤ} (hm : m ≠ 0) (hmn_dvd : ¬ m ∣ n) :
    primeDivisors (m / (Int.gcd m n : ℤ)) ≠ primeDivisors (n / (Int.gcd m n : ℤ)) := by
  let d : ℕ := Int.gcd m n
  have hd_pos : 0 < d := Int.gcd_pos_of_ne_zero_left n hm
  let k : ℤ := (d : ℤ)
  have hkm : k ∣ m := Int.gcd_dvd_left m n
  have hkn : k ∣ n := Int.gcd_dvd_right m n
  have hm'1 : (m / k).natAbs ≠ 1 := by
    intro h1
    have habs : |m / k| = 1 := by
      have h := Int.natCast_natAbs (m / k); omega
    rcases eq_or_eq_neg_of_abs_eq habs with h | h
    · have hmk : m = k := by simpa [h] using (Int.mul_ediv_cancel' hkm).symm
      exact hmn_dvd (hmk ▸ hkn)
    · have hmk : m = -k := by simpa [h] using (Int.mul_ediv_cancel' hkm).symm
      exact hmn_dvd (hmk ▸ neg_dvd.mpr hkn)
  have hcop : Nat.Coprime (m / k).natAbs (n / k).natAbs := by
    change Int.gcd (m / k) (n / k) = 1
    have hmul : d * Int.gcd (m / k) (n / k) = d * 1 := by
      calc d * Int.gcd (m / k) (n / k)
          = k.natAbs * Int.gcd (m / k) (n / k) := rfl
        _ = Int.gcd (k * (m / k)) (k * (n / k)) := (Int.gcd_mul_left k _ _).symm
        _ = d * 1 := by rw [Int.mul_ediv_cancel' hkm, Int.mul_ediv_cancel' hkn, mul_one]
    exact Nat.eq_of_mul_eq_mul_left hd_pos hmul
  let p : ℕ := (m / k).natAbs.minFac
  have hp_prime : Nat.Prime p := Nat.minFac_prime hm'1
  have hpm : (p : ℤ) ∣ m / k := Int.natCast_dvd.mpr (Nat.minFac_dvd _)
  have hpn : ¬ (p : ℤ) ∣ n / k := fun hdvd ↦ by
    have hdvd_gcd : p ∣ Nat.gcd (m / k).natAbs (n / k).natAbs :=
      Nat.dvd_gcd (Nat.minFac_dvd _) (Int.natCast_dvd.mp hdvd)
    rw [hcop] at hdvd_gcd
    exact hp_prime.ne_one (Nat.dvd_one.mp hdvd_gcd)
  intro heq
  exact hpn ((heq ▸ ⟨hp_prime, hpm⟩ : p ∈ primeDivisors (n / k))).2

end Papers.arxiv_2411_12475

end
