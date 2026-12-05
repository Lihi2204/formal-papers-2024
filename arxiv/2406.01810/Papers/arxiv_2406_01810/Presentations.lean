module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Czesław Bagiński, Kamil Zabielski, "The
   Modular Isomorphism Problem – the alternative perspective on counterexamples",
   arXiv:2406.01810 (v1), https://arxiv.org/abs/2406.01810, DOI:
   https://doi.org/10.1016/j.jpaa.2024.107826. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.PresentedGroup
public import Papers.arxiv_2406_01810.GroupStructure

import PaperLib.GroupTheory.SpecificGroups.Dihedral
import TauCeti.Data.ZMod.Two
import TauCeti.GroupTheory.PGroup

/-!
# Three-Generator Presentations and Recognition of $G$ and $H$

We formalize Lemma 2 (`\label{lem:group-relations}`) and Lemma 3
(`arXiv:2406.01810v1`, `\label{lem:group-relations-reverse}`, lines 227–253) of Bagiński and
Zabielski:

1. Explicit three-generator presentations `PresentedGroupG k m n` and `PresentedGroupH k m n`
   matching Equation `(\ref{relations})` together with explicit group isomorphisms onto
   `groupG k m n` and `groupH k m n` for $n > m \ge k \ge 3$.
2. Universal homomorphisms `liftFromPresentedG` and `liftFromPresentedH` out of `groupG k m n`
   and `groupH k m n`.
3. The repaired generator-and-relation recognition theorem for $G$
   (`nonempty_mulEquiv_groupG_of_twoGroup`), including the necessary disjointness condition
   $\langle a^2 \rangle \cap \langle b^2 \rangle = 1$, together with a compiling counterexample
   (`CounterexampleLitLemma3`) showing that the literal un-repaired hypotheses are insufficient.

## Main declarations

* `Papers.«arxiv-2406.01810».GenG`, `Papers.«arxiv-2406.01810».relsG`,
  `Papers.«arxiv-2406.01810».PresentedGroupG`,
  `Papers.«arxiv-2406.01810».presentedGroupG_mulEquiv_groupG`: presentation of $G$.
* `Papers.«arxiv-2406.01810».GenH`, `Papers.«arxiv-2406.01810».relsH`,
  `Papers.«arxiv-2406.01810».PresentedGroupH`,
  `Papers.«arxiv-2406.01810».presentedGroupH_mulEquiv_groupH`: presentation of $H$.
* `Papers.«arxiv-2406.01810».liftFromPresentedG`,
  `Papers.«arxiv-2406.01810».liftFromPresentedH`: universal mapping out of $G$ and $H$.
* `Papers.«arxiv-2406.01810».nonempty_mulEquiv_groupG_of_twoGroup`: repaired recognition theorem
  for $G$.
* `Papers.«arxiv-2406.01810».CounterexampleLitLemma3`,
  `Papers.«arxiv-2406.01810».counterexampleLitLemma3_satisfies_literal_and_not_mulEquiv`: genuine
  $2$-group counterexample to the literal un-repaired hypotheses of
  `\label{lem:group-relations-reverse}`.

## Source correspondence

* `main.tex` (`arXiv:2406.01810v1`):
  * `\label{lem:group-relations}` (`\ref{relations}`): `PresentedGroupG`, `PresentedGroupH`,
    `presentedGroupG_mulEquiv_groupG`, `presentedGroupH_mulEquiv_groupH`.
  * `\label{lem:group-relations-reverse}`: `nonempty_mulEquiv_groupG_of_twoGroup`.

## Formalization notes

* `\label{lem:group-relations-reverse}` (`arXiv:2406.01810v1`, lines 244–253): the literal
  statement omits the condition $\langle a^2 \rangle \cap \langle b^2 \rangle = 1$, which is
  refuted by `CounterexampleLitLemma3`.
-/

public section

open Subgroup
open scoped commutatorElement

namespace Papers.arxiv_2406_01810

/-! ### 1. Generator-Relation Presentations for $G$ and $H$ -/

section Presentations

/-- Generators $x, y, u$ for the three-generator presentation of $G$. -/
inductive GenG : Type
  | x
  | y
  | u
  deriving DecidableEq

/-- Generators $x, z, u$ for the three-generator presentation of $H$. -/
inductive GenH : Type
  | x
  | z
  | u
  deriving DecidableEq

/-- Defining relators for $G$: $x^{2^n}$, $y^{2^m}$, $u^{2^{k-1}}$, $x^{-1} y x (y u)^{-1}$,
$x^{-1} u x u$, and $y^{-1} u y u$. -/
@[expose] def relsG (k m n : ℕ) : Set (FreeGroup GenG) :=
  let gx := FreeGroup.of GenG.x
  let gy := FreeGroup.of GenG.y
  let gu := FreeGroup.of GenG.u
  { gx ^ (2 ^ n), gy ^ (2 ^ m), gu ^ (2 ^ (k - 1)),
    gx⁻¹ * gy * gx * (gy * gu)⁻¹, gx⁻¹ * gu * gx * gu, gy⁻¹ * gu * gy * gu }

/-- Defining relators for $H$: $x^{2^n}$, $z^{2^m}$, $u^{2^{k-1}}$, $x^{-1} z x (z u)^{-1}$,
$x^{-1} u x u$, and $z^{-1} u z u^{-1}$. -/
@[expose] def relsH (k m n : ℕ) : Set (FreeGroup GenH) :=
  let gx := FreeGroup.of GenH.x
  let gz := FreeGroup.of GenH.z
  let gu := FreeGroup.of GenH.u
  { gx ^ (2 ^ n), gz ^ (2 ^ m), gu ^ (2 ^ (k - 1)),
    gx⁻¹ * gz * gx * (gz * gu)⁻¹, gx⁻¹ * gu * gx * gu, gz⁻¹ * gu * gz * gu⁻¹ }

/-- Presented group $G_{\mathrm{pres}}(k, m, n)$ from the three-generator presentation of $G$. -/
abbrev PresentedGroupG (k m n : ℕ) : Type := PresentedGroup (relsG k m n)

/-- Presented group $H_{\mathrm{pres}}(k, m, n)$ from the three-generator presentation of $H$. -/
abbrev PresentedGroupH (k m n : ℕ) : Type := PresentedGroup (relsH k m n)

/-- Unfolding equation for `relsG`. -/
theorem relsG_def (k m n : ℕ) :
    relsG k m n =
      { FreeGroup.of GenG.x ^ (2 ^ n), FreeGroup.of GenG.y ^ (2 ^ m),
        FreeGroup.of GenG.u ^ (2 ^ (k - 1)),
        (FreeGroup.of GenG.x)⁻¹ * FreeGroup.of GenG.y * FreeGroup.of GenG.x *
          (FreeGroup.of GenG.y * FreeGroup.of GenG.u)⁻¹,
        (FreeGroup.of GenG.x)⁻¹ * FreeGroup.of GenG.u * FreeGroup.of GenG.x * FreeGroup.of GenG.u,
        (FreeGroup.of GenG.y)⁻¹ * FreeGroup.of GenG.u * FreeGroup.of GenG.y *
          FreeGroup.of GenG.u } :=
  rfl

/-- Unfolding equation for `relsH`. -/
theorem relsH_def (k m n : ℕ) :
    relsH k m n =
      { FreeGroup.of GenH.x ^ (2 ^ n), FreeGroup.of GenH.z ^ (2 ^ m),
        FreeGroup.of GenH.u ^ (2 ^ (k - 1)),
        (FreeGroup.of GenH.x)⁻¹ * FreeGroup.of GenH.z * FreeGroup.of GenH.x *
          (FreeGroup.of GenH.z * FreeGroup.of GenH.u)⁻¹,
        (FreeGroup.of GenH.x)⁻¹ * FreeGroup.of GenH.u * FreeGroup.of GenH.x * FreeGroup.of GenH.u,
        (FreeGroup.of GenH.z)⁻¹ * FreeGroup.of GenH.u * FreeGroup.of GenH.z *
          (FreeGroup.of GenH.u)⁻¹ } :=
  rfl

/-- Membership of $(ts)^{-2}$ in `groupG k m n`. -/
theorem mem_groupG_inv_comm_sq (k m n : ℕ) :
    ((tElem k m n * sElem k m n) ^ 2)⁻¹ ∈ groupG k m n := by
  rw [← commutatorElement_xElem_yElem, commutatorElement_def]
  exact (groupG k m n).inv_mem ((groupG k m n).mul_mem ((groupG k m n).mul_mem
    ((groupG k m n).mul_mem (xElem_mem_groupG k m n) (yElem_mem_groupG k m n))
    ((groupG k m n).inv_mem (xElem_mem_groupG k m n)))
    ((groupG k m n).inv_mem (yElem_mem_groupG k m n)))

/-- Membership of $(ts)^{-2}$ in `groupH k m n`. -/
theorem mem_groupH_inv_comm_sq (k m n : ℕ) :
    ((tElem k m n * sElem k m n) ^ 2)⁻¹ ∈ groupH k m n := by
  rw [← commutatorElement_zElem_xElem, commutatorElement_def]
  exact (groupH k m n).inv_mem ((groupH k m n).mul_mem ((groupH k m n).mul_mem
    ((groupH k m n).mul_mem (zElem_mem_groupH k m n) (xElem_mem_groupH k m n))
    ((groupH k m n).inv_mem (zElem_mem_groupH k m n)))
    ((groupH k m n).inv_mem (xElem_mem_groupH k m n)))

/-- The commutator element $u = (t s)^{-2} = r^{-2}$ viewed in `groupG`. -/
@[expose] def uG (k m n : ℕ) : ↥(groupG k m n) :=
  ⟨((tElem k m n * sElem k m n) ^ 2)⁻¹, mem_groupG_inv_comm_sq k m n⟩

/-- The commutator element $u = (t s)^{-2} = r^{-2}$ viewed in `groupH`. -/
@[expose] def uH (k m n : ℕ) : ↥(groupH k m n) :=
  ⟨((tElem k m n * sElem k m n) ^ 2)⁻¹, mem_groupH_inv_comm_sq k m n⟩

private lemma coe_uG_fst (k m n : ℕ) :
    (uG k m n : AmbientGroup k m n).1 = (rK k ^ 2)⁻¹ := by
  change (((tElem k m n * sElem k m n) ^ 2)⁻¹).1 = (rK k ^ 2)⁻¹
  rw [tElem_mul_sElem, Prod.fst_inv, sq, Prod.fst_mul, rElem_eq, sq]

private lemma coe_uH_fst (k m n : ℕ) :
    (uH k m n : AmbientGroup k m n).1 = (rK k ^ 2)⁻¹ := coe_uG_fst k m n

private lemma coe_uG_snd (k m n : ℕ) : (uG k m n : AmbientGroup k m n).2 = 1 := by
  change (((tElem k m n * sElem k m n) ^ 2)⁻¹).2 = 1
  rw [tElem_mul_sElem, rElem_eq]
  simp

private lemma coe_uH_snd (k m n : ℕ) : (uH k m n : AmbientGroup k m n).2 = 1 :=
  coe_uG_snd k m n

private lemma orderOf_tK (k : ℕ) : orderOf (tK k) = 2 := by
  rw [tK_def]; exact DihedralGroup.orderOf_sr _

private lemma orderOf_sK (k : ℕ) : orderOf (sK k) = 2 := by
  rw [sK_def]; exact DihedralGroup.orderOf_sr _

/-- Order of `xG k m n` equals $2^n$ for $n \ge 1$. -/
theorem orderOf_xG {k m n : ℕ} (hn : 1 ≤ n) : orderOf (xG k m n) = 2 ^ n := by
  rw [← orderOf_injective (groupG k m n).subtype Subtype.coe_injective]
  change orderOf (xElem k m n) = 2 ^ n
  rw [xElem_eq, Prod.orderOf, Prod.orderOf, orderOf_cGen, orderOf_one, Nat.lcm_one_right,
    orderOf_tK]
  exact Nat.lcm_eq_right (dvd_pow_self 2 (by omega))

/-- Order of `yG k m n` equals $2^m$ for $m \ge 1$. -/
theorem orderOf_yG {k m n : ℕ} (hm : 1 ≤ m) : orderOf (yG k m n) = 2 ^ m := by
  rw [← orderOf_injective (groupG k m n).subtype Subtype.coe_injective]
  change orderOf (yElem k m n) = 2 ^ m
  rw [yElem_eq, Prod.orderOf, Prod.orderOf, orderOf_one, orderOf_dGen, Nat.lcm_one_left,
    orderOf_sK]
  exact Nat.lcm_eq_right (dvd_pow_self 2 (by omega))

/-- Order of `xH k m n` equals $2^n$ for $n \ge 1$. -/
theorem orderOf_xH {k m n : ℕ} (hn : 1 ≤ n) : orderOf (xH k m n) = 2 ^ n := by
  rw [← orderOf_injective (groupH k m n).subtype Subtype.coe_injective]
  change orderOf (xElem k m n) = 2 ^ n
  rw [xElem_eq, Prod.orderOf, Prod.orderOf, orderOf_cGen, orderOf_one, Nat.lcm_one_right,
    orderOf_tK]
  exact Nat.lcm_eq_right (dvd_pow_self 2 (by omega))

/-- Order of `zH k m n` equals $2^m$ for $m \ge k \ge 1$. -/
theorem orderOf_zH {k m n : ℕ} (hmk : k ≤ m) : orderOf (zH k m n) = 2 ^ m := by
  rw [← orderOf_injective (groupH k m n).subtype Subtype.coe_injective]
  change orderOf (zElem k m n) = 2 ^ m
  rw [zElem_eq, Prod.orderOf, Prod.orderOf, orderOf_rK, orderOf_one, orderOf_dGen,
    Nat.lcm_one_left]
  exact Nat.lcm_eq_right (pow_dvd_pow 2 hmk)

/-- Order of `uG k m n` equals $2^{k-1}$ for $k \ge 1$. -/
theorem orderOf_uG {k m n : ℕ} (hk : 1 ≤ k) : orderOf (uG k m n) = 2 ^ (k - 1) := by
  rw [← orderOf_injective (groupG k m n).subtype Subtype.coe_injective]
  change orderOf (((tElem k m n * sElem k m n) ^ 2)⁻¹) = 2 ^ (k - 1)
  rw [orderOf_inv, orderOf_tElem_mul_sElem_sq hk]

/-- Order of `uH k m n` equals $2^{k-1}$ for $k \ge 1$. -/
theorem orderOf_uH {k m n : ℕ} (hk : 1 ≤ k) : orderOf (uH k m n) = 2 ^ (k - 1) := by
  rw [← orderOf_injective (groupH k m n).subtype Subtype.coe_injective]
  change orderOf (((tElem k m n * sElem k m n) ^ 2)⁻¹) = 2 ^ (k - 1)
  rw [orderOf_inv, orderOf_tElem_mul_sElem_sq hk]

private lemma groupG_gen_relations {k m n : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    xG k m n ^ (2 ^ n) = 1 ∧ yG k m n ^ (2 ^ m) = 1 ∧ uG k m n ^ (2 ^ (k - 1)) = 1 ∧
      (xG k m n)⁻¹ * yG k m n * xG k m n = yG k m n * uG k m n ∧
      (xG k m n)⁻¹ * uG k m n * xG k m n = (uG k m n)⁻¹ ∧
      (yG k m n)⁻¹ * uG k m n * yG k m n = (uG k m n)⁻¹ := by
  have hx0 : xG k m n ^ (2 ^ n) = 1 := by
    have h1 := pow_orderOf_eq_one (xG k m n)
    rwa [orderOf_xG hn] at h1
  have hy0 : yG k m n ^ (2 ^ m) = 1 := by
    have h1 := pow_orderOf_eq_one (yG k m n)
    rwa [orderOf_yG hm] at h1
  have hu0 : uG k m n ^ (2 ^ (k - 1)) = 1 := by
    have h1 := pow_orderOf_eq_one (uG k m n)
    rwa [orderOf_uG hk] at h1
  refine ⟨hx0, hy0, hu0, ?_, ?_, ?_⟩
  · apply Subtype.ext; refine Prod.ext ?_ ?_
    · change ((xG k m n : AmbientGroup k m n)⁻¹ * (yG k m n : AmbientGroup k m n) *
          (xG k m n : AmbientGroup k m n)).1 =
        ((yG k m n : AmbientGroup k m n) * (uG k m n : AmbientGroup k m n)).1
      simp only [Prod.fst_mul, Prod.fst_inv, coe_xG, coe_yG, coe_uG_fst, xElem_eq, yElem_eq]
      rw [tK_def, sK_def, rK_def, sq]
      simp only [DihedralGroup.inv_sr, DihedralGroup.r_mul_r, DihedralGroup.inv_r,
        DihedralGroup.sr_mul_sr, DihedralGroup.r_mul_sr]
      congr 1; ring
    · change ((xG k m n : AmbientGroup k m n)⁻¹ * (yG k m n : AmbientGroup k m n) *
          (xG k m n : AmbientGroup k m n)).2 =
        ((yG k m n : AmbientGroup k m n) * (uG k m n : AmbientGroup k m n)).2
      simp only [Prod.snd_mul, Prod.snd_inv, coe_xG, coe_yG, coe_uG_snd, xElem_eq, yElem_eq]
      exact Prod.ext (by simp) (by simp)
  · apply Subtype.ext; refine Prod.ext ?_ ?_
    · change ((xG k m n : AmbientGroup k m n)⁻¹ * (uG k m n : AmbientGroup k m n) *
          (xG k m n : AmbientGroup k m n)).1 = ((uG k m n : AmbientGroup k m n)⁻¹).1
      simp only [Prod.fst_mul, Prod.fst_inv, coe_xG, coe_uG_fst, xElem_eq, inv_inv]
      rw [tK_def, rK_def, sq]
      simp only [DihedralGroup.inv_sr, DihedralGroup.r_mul_r, DihedralGroup.inv_r,
        DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr]
      congr 1; ring
    · change ((xG k m n : AmbientGroup k m n)⁻¹ * (uG k m n : AmbientGroup k m n) *
          (xG k m n : AmbientGroup k m n)).2 = ((uG k m n : AmbientGroup k m n)⁻¹).2
      simp only [Prod.snd_mul, Prod.snd_inv, coe_uG_snd]; group
  · apply Subtype.ext; refine Prod.ext ?_ ?_
    · change ((yG k m n : AmbientGroup k m n)⁻¹ * (uG k m n : AmbientGroup k m n) *
          (yG k m n : AmbientGroup k m n)).1 = ((uG k m n : AmbientGroup k m n)⁻¹).1
      simp only [Prod.fst_mul, Prod.fst_inv, coe_yG, coe_uG_fst, yElem_eq, inv_inv]
      rw [sK_def, rK_def, sq]
      simp only [DihedralGroup.inv_sr, DihedralGroup.r_mul_r, DihedralGroup.inv_r,
        DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr]
      congr 1; ring
    · change ((yG k m n : AmbientGroup k m n)⁻¹ * (uG k m n : AmbientGroup k m n) *
          (yG k m n : AmbientGroup k m n)).2 = ((uG k m n : AmbientGroup k m n)⁻¹).2
      simp only [Prod.snd_mul, Prod.snd_inv, coe_uG_snd]; group

private lemma groupH_gen_relations {k m n : ℕ} (hk : 1 ≤ k) (hmk : k ≤ m) (hn : 1 ≤ n) :
    xH k m n ^ (2 ^ n) = 1 ∧ zH k m n ^ (2 ^ m) = 1 ∧ uH k m n ^ (2 ^ (k - 1)) = 1 ∧
      (xH k m n)⁻¹ * zH k m n * xH k m n = zH k m n * uH k m n ∧
      (xH k m n)⁻¹ * uH k m n * xH k m n = (uH k m n)⁻¹ ∧
      (zH k m n)⁻¹ * uH k m n * zH k m n = uH k m n := by
  have hx0 : xH k m n ^ (2 ^ n) = 1 := by
    have h1 := pow_orderOf_eq_one (xH k m n); rwa [orderOf_xH hn] at h1
  have hz0 : zH k m n ^ (2 ^ m) = 1 := by
    have h1 := pow_orderOf_eq_one (zH k m n); rwa [orderOf_zH hmk] at h1
  have hu0 : uH k m n ^ (2 ^ (k - 1)) = 1 := by
    have h1 := pow_orderOf_eq_one (uH k m n); rwa [orderOf_uH hk] at h1
  refine ⟨hx0, hz0, hu0, ?_, ?_, ?_⟩
  · apply Subtype.ext; refine Prod.ext ?_ ?_
    · change ((xH k m n : AmbientGroup k m n)⁻¹ * (zH k m n : AmbientGroup k m n) *
          (xH k m n : AmbientGroup k m n)).1 =
        ((zH k m n : AmbientGroup k m n) * (uH k m n : AmbientGroup k m n)).1
      simp only [Prod.fst_mul, Prod.fst_inv, coe_xH, coe_zH, coe_uH_fst, xElem_eq, zElem_eq]
      rw [tK_def, rK_def, sq]
      simp only [DihedralGroup.inv_sr, DihedralGroup.r_mul_r, DihedralGroup.inv_r,
        DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr]
      congr 1; ring
    · change ((xH k m n : AmbientGroup k m n)⁻¹ * (zH k m n : AmbientGroup k m n) *
          (xH k m n : AmbientGroup k m n)).2 =
        ((zH k m n : AmbientGroup k m n) * (uH k m n : AmbientGroup k m n)).2
      simp only [Prod.snd_mul, Prod.snd_inv, coe_xH, coe_zH, coe_uH_snd, xElem_eq, zElem_eq]
      exact Prod.ext (by simp) (by simp)
  · apply Subtype.ext; refine Prod.ext ?_ ?_
    · change ((xH k m n : AmbientGroup k m n)⁻¹ * (uH k m n : AmbientGroup k m n) *
          (xH k m n : AmbientGroup k m n)).1 = ((uH k m n : AmbientGroup k m n)⁻¹).1
      simp only [Prod.fst_mul, Prod.fst_inv, coe_xH, coe_uH_fst, xElem_eq, inv_inv]
      rw [tK_def, rK_def, sq]
      simp only [DihedralGroup.inv_sr, DihedralGroup.r_mul_r, DihedralGroup.inv_r,
        DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr]
      congr 1; ring
    · change ((xH k m n : AmbientGroup k m n)⁻¹ * (uH k m n : AmbientGroup k m n) *
          (xH k m n : AmbientGroup k m n)).2 = ((uH k m n : AmbientGroup k m n)⁻¹).2
      simp only [Prod.snd_mul, Prod.snd_inv, coe_uH_snd]; group
  · apply Subtype.ext; refine Prod.ext ?_ ?_
    · change ((zH k m n : AmbientGroup k m n)⁻¹ * (uH k m n : AmbientGroup k m n) *
          (zH k m n : AmbientGroup k m n)).1 = (uH k m n : AmbientGroup k m n).1
      simp only [Prod.fst_mul, Prod.fst_inv, coe_zH, coe_uH_fst, zElem_eq]
      rw [rK_def, sq]
      simp only [DihedralGroup.inv_r, DihedralGroup.r_mul_r]
      congr 1; ring
    · change ((zH k m n : AmbientGroup k m n)⁻¹ * (uH k m n : AmbientGroup k m n) *
          (zH k m n : AmbientGroup k m n)).2 = (uH k m n : AmbientGroup k m n).2
      simp only [Prod.snd_mul, Prod.snd_inv, coe_uH_snd]; group

private lemma mem_center_of_commute_of {α : Type*} {rels : Set (FreeGroup α)}
    {g : PresentedGroup rels} (h : ∀ a : α, g * PresentedGroup.of a = PresentedGroup.of a * g) :
    g ∈ Subgroup.center (PresentedGroup rels) := by
  rw [Subgroup.mem_center_iff]
  intro z
  have hle : (⊤ : Subgroup (PresentedGroup rels)) ≤ Subgroup.centralizer {g} := by
    rw [← PresentedGroup.closure_range_of rels, Subgroup.closure_le]
    rintro _ ⟨a, rfl⟩
    exact Subgroup.mem_centralizer_singleton_iff.mpr (h a).symm
  exact Subgroup.mem_centralizer_singleton_iff.mp (hle (Subgroup.mem_top z))

private lemma card_quotient_prod_le {X : Type*} [Group X] (N : Subgroup X) [N.Normal]
    {a b : ℕ} [Finite ↥N] [Finite (X ⧸ N)]
    (hN : Nat.card ↥N ≤ a) (hQ : Nat.card (X ⧸ N) ≤ b) :
    Finite X ∧ Nat.card X ≤ b * a := by
  let e : X ≃ (X ⧸ N) × ↥N :=
    { toFun := fun x ↦
        let q : X ⧸ N := QuotientGroup.mk x
        ⟨q, ⟨q.out⁻¹ * x, (QuotientGroup.eq).mp (by rw [QuotientGroup.out_eq'])⟩⟩
      invFun := fun ⟨q, n⟩ ↦ q.out * n.1
      left_inv := fun x ↦ by simp
      right_inv := fun ⟨q, n⟩ ↦ by
        apply Prod.ext
        · change QuotientGroup.mk (q.out * n.1) = q
          rw [QuotientGroup.mk_mul, QuotientGroup.out_eq',
            (QuotientGroup.eq_one_iff _).mpr n.2, mul_one]
        · apply Subtype.ext
          change (QuotientGroup.mk (q.out * n.1)).out⁻¹ * (q.out * n.1) = n.1
          have hq : QuotientGroup.mk (q.out * n.1) = q := by
            rw [QuotientGroup.mk_mul, QuotientGroup.out_eq',
              (QuotientGroup.eq_one_iff _).mpr n.2, mul_one]
          rw [hq, inv_mul_cancel_left] }
  have : Finite X := Finite.of_equiv _ e.symm
  refine ⟨inferInstance, ?_⟩
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup N]
  exact Nat.mul_le_mul hQ hN

private lemma natCard_abelian_two_gen_le {X : Type*} [Group X] {u v : X}
    (hcomm : Commute u v) {a b : ℕ} (ha : u ^ a = 1) (hb : v ^ b = 1)
    [NeZero a] [NeZero b] :
    Finite ↥(Subgroup.closure ({u, v} : Set X)) ∧
      Nat.card ↥(Subgroup.closure ({u, v} : Set X)) ≤ a * b := by
  let S := Subgroup.closure ({u, v} : Set X)
  let uS : ↥S := ⟨u, Subgroup.subset_closure (by simp)⟩
  let vS : ↥S := ⟨v, Subgroup.subset_closure (by simp)⟩
  have huS : uS ^ a = 1 := Subtype.ext ha
  have hvS : vS ^ b = 1 := Subtype.ext hb
  let pu : {f : ℤ →+ Additive ↥S // f a = 0} :=
    ⟨zmultiplesHom _ (Additive.ofMul uS), by simpa using congrArg Additive.ofMul huS⟩
  let pv : {f : ℤ →+ Additive ↥S // f b = 0} :=
    ⟨zmultiplesHom _ (Additive.ofMul vS), by simpa using congrArg Additive.ofMul hvS⟩
  let fu : Multiplicative (ZMod a) →* ↥S := (ZMod.lift a pu).toMultiplicativeLeft
  let fv : Multiplicative (ZMod b) →* ↥S := (ZMod.lift b pv).toMultiplicativeLeft
  let f : Multiplicative (ZMod a) × Multiplicative (ZMod b) →* ↥S :=
    { toFun := fun p ↦ fu p.1 * fv p.2
      map_one' := by simp
      map_mul' := fun p q ↦ by
        have hfu_z (z : ZMod a) : ∃ i : ℤ, fu (Multiplicative.ofAdd z) = uS ^ i := by
          refine ⟨ZMod.cast z, ?_⟩
          have h := ZMod.lift_coe a pu (ZMod.cast z : ℤ)
          rw [ZMod.intCast_zmod_cast] at h
          simpa only [fu, pu, AddMonoidHom.coe_toMultiplicativeLeft, Function.comp_apply,
            toAdd_ofAdd, zmultiplesHom_apply, toMul_zsmul, toMul_ofMul] using
            congrArg Additive.toMul h
        have hfv_z (z : ZMod b) : ∃ j : ℤ, fv (Multiplicative.ofAdd z) = vS ^ j := by
          refine ⟨ZMod.cast z, ?_⟩
          have h := ZMod.lift_coe b pv (ZMod.cast z : ℤ)
          rw [ZMod.intCast_zmod_cast] at h
          simpa only [fv, pv, AddMonoidHom.coe_toMultiplicativeLeft, Function.comp_apply,
            toAdd_ofAdd, zmultiplesHom_apply, toMul_zsmul, toMul_ofMul] using
            congrArg Additive.toMul h
        have hcomm_fv_fu : Commute (fv p.2) (fu q.1) := by
          obtain ⟨j, hj⟩ := hfv_z (Multiplicative.toAdd p.2)
          obtain ⟨i, hi⟩ := hfu_z (Multiplicative.toAdd q.1)
          rw [ofAdd_toAdd] at hj hi
          rw [hj, hi]
          have huv : Commute uS vS := Subtype.ext hcomm.eq
          exact (huv.symm.zpow_left j).zpow_right i
        simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
        rw [mul_assoc (fu p.1), ← mul_assoc (fu q.1), ← hcomm_fv_fu.eq, mul_assoc (fv p.2),
          ← mul_assoc (fu p.1)] }
  have hsurj : Function.Surjective f := by
    rw [← MonoidHom.range_eq_top, eq_top_iff]
    rintro ⟨x, hx⟩ _
    have hle : S ≤ Subgroup.map S.subtype f.range := by
      rw [Subgroup.closure_le]
      rintro w (rfl | rfl)
      · refine ⟨uS, ?_, rfl⟩
        refine ⟨(Multiplicative.ofAdd 1, 1), ?_⟩
        have h := ZMod.lift_coe a pu 1
        have hf1 : fu (Multiplicative.ofAdd (1 : ZMod a)) = uS := by
          simpa only [fu, pu, AddMonoidHom.coe_toMultiplicativeLeft, Function.comp_apply,
            toAdd_ofAdd, zmultiplesHom_apply, one_zsmul, toMul_ofMul, Int.cast_one] using
            congrArg Additive.toMul h
        simp [f, hf1]
      · refine ⟨vS, ?_, rfl⟩
        refine ⟨(1, Multiplicative.ofAdd 1), ?_⟩
        have h := ZMod.lift_coe b pv 1
        have hf1 : fv (Multiplicative.ofAdd (1 : ZMod b)) = vS := by
          simpa only [fv, pv, AddMonoidHom.coe_toMultiplicativeLeft, Function.comp_apply,
            toAdd_ofAdd, zmultiplesHom_apply, one_zsmul, toMul_ofMul, Int.cast_one] using
            congrArg Additive.toMul h
        simp [f, hf1]
    obtain ⟨y, hy, hyx⟩ := hle hx
    obtain rfl : y = ⟨x, hx⟩ := Subtype.ext hyx
    exact hy
  have : Finite ↥S := Finite.of_surjective f hsurj
  refine ⟨inferInstance, ?_⟩
  calc Nat.card ↥S
      ≤ Nat.card (Multiplicative (ZMod a) × Multiplicative (ZMod b)) :=
        Nat.card_le_card_of_surjective f hsurj
    _ = a * b := by
        rw [Nat.card_prod, Nat.card_congr Multiplicative.toAdd,
          Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, Nat.card_zmod]

private lemma presentedGroupG_card_le {k m n : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Finite (PresentedGroupG k m n) ∧ Nat.card (PresentedGroupG k m n) ≤ 2 ^ (n + m + k - 1) := by
  let gx : PresentedGroupG k m n := PresentedGroup.of GenG.x
  let gy : PresentedGroupG k m n := PresentedGroup.of GenG.y
  let gu : PresentedGroupG k m n := PresentedGroup.of GenG.u
  have hx_pow : gx ^ (2 ^ n) = 1 := PresentedGroup.one_of_mem (by simp [relsG])
  have hy_pow : gy ^ (2 ^ m) = 1 := PresentedGroup.one_of_mem (by simp [relsG])
  have hu_pow : gu ^ (2 ^ (k - 1)) = 1 := PresentedGroup.one_of_mem (by simp [relsG])
  have hyx : gx⁻¹ * gy * gx = gy * gu := by
    have h : gx⁻¹ * gy * gx * (gy * gu)⁻¹ = 1 :=
      PresentedGroup.one_of_mem (rels := relsG k m n) (by simp [relsG])
    exact eq_of_mul_inv_eq_one h
  have hux : gx⁻¹ * gu * gx = gu⁻¹ := by
    have h : gx⁻¹ * gu * gx * gu = 1 :=
      PresentedGroup.one_of_mem (rels := relsG k m n) (by simp [relsG])
    exact eq_inv_of_mul_eq_one_left h
  have huy : gy⁻¹ * gu * gy = gu⁻¹ := by
    have h : gy⁻¹ * gu * gy * gu = 1 :=
      PresentedGroup.one_of_mem (rels := relsG k m n) (by simp [relsG])
    exact eq_inv_of_mul_eq_one_left h
  have hux' : gu * gx = gx * gu⁻¹ := by
    calc gu * gx = gx * (gx⁻¹ * gu * gx) := by group
      _ = gx * gu⁻¹ := by rw [hux]
  have huy' : gu * gy = gy * gu⁻¹ := by
    calc gu * gy = gy * (gy⁻¹ * gu * gy) := by group
      _ = gy * gu⁻¹ := by rw [huy]
  have hyx' : gy * gx = gx * gy * gu := by
    calc gy * gx = gx * (gx⁻¹ * gy * gx) := by group
      _ = gx * gy * gu := by rw [hyx]; group
  have hx2_center : gx ^ 2 ∈ Subgroup.center (PresentedGroupG k m n) := by
    refine mem_center_of_commute_of ?_
    rintro (_ | _ | _)
    · change (gx * gx) * gx = gx * (gx * gx); group
    · have hgxgy : gx * gy = gy * gx * gu⁻¹ := by
        rw [hyx', mul_assoc, mul_inv_cancel, mul_one]
      calc gx ^ 2 * gy = gx * (gx * gy) := by simp [sq, mul_assoc]
        _ = gx * (gy * gx * gu⁻¹) := by rw [hgxgy]
        _ = (gx * gy) * (gx * gu⁻¹) := by group
        _ = (gx * gy) * (gu * gx) := by rw [hux']
        _ = (gx * gy * gu) * gx := by group
        _ = gy * gx ^ 2 := by rw [← hyx', sq, mul_assoc]
    · have hgxgu : gx * gu = gu⁻¹ * gx := by
        calc gx * gu = gu⁻¹ * (gu * gx * gu) := by group
          _ = gu⁻¹ * gx := by rw [hux', mul_assoc, inv_mul_cancel, mul_one]
      calc gx ^ 2 * gu = gx * (gx * gu) := by simp [sq, mul_assoc]
        _ = gx * (gu⁻¹ * gx) := by rw [hgxgu]
        _ = (gx * gu⁻¹) * gx := by group
        _ = gu * gx ^ 2 := by rw [← hux', sq, mul_assoc]
  have hy2_center : gy ^ 2 ∈ Subgroup.center (PresentedGroupG k m n) := by
    refine mem_center_of_commute_of ?_
    rintro (_ | _ | _)
    · have hgygx : gy * gx * gu⁻¹ = gx * gy := by rw [hyx', mul_assoc, mul_inv_cancel, mul_one]
      calc gy ^ 2 * gx = gy * (gy * gx) := by simp [sq, mul_assoc]
        _ = gy * (gx * gy * gu) := by rw [hyx']
        _ = (gy * gx) * (gy * gu) := by group
        _ = (gy * gx) * (gu⁻¹ * gy) := by
          have : gy * gu = gu⁻¹ * gy := by
            calc gy * gu = gu⁻¹ * (gu * gy * gu) := by group
              _ = gu⁻¹ * gy := by rw [huy', mul_assoc, inv_mul_cancel, mul_one]
          rw [this]
        _ = (gy * gx * gu⁻¹) * gy := by group
        _ = gx * gy ^ 2 := by rw [hgygx, sq, mul_assoc]
    · change (gy * gy) * gy = gy * (gy * gy); group
    · have hgygu : gy * gu = gu⁻¹ * gy := by
        calc gy * gu = gu⁻¹ * (gu * gy * gu) := by group
          _ = gu⁻¹ * gy := by rw [huy', mul_assoc, inv_mul_cancel, mul_one]
      calc gy ^ 2 * gu = gy * (gy * gu) := by simp [sq, mul_assoc]
        _ = gy * (gu⁻¹ * gy) := by rw [hgygu]
        _ = (gy * gu⁻¹) * gy := by group
        _ = gu * gy ^ 2 := by rw [← huy', sq, mul_assoc]
  let N := Subgroup.closure ({gx ^ 2, gy ^ 2} : Set (PresentedGroupG k m n))
  have hN_center : N ≤ Subgroup.center (PresentedGroupG k m n) := by
    rw [Subgroup.closure_le]; rintro z (rfl | rfl) <;> assumption
  have : N.Normal := Subgroup.normal_of_le_center hN_center
  have hcomm2 : Commute (gx ^ 2) (gy ^ 2) := (Subgroup.mem_center_iff.mp hx2_center (gy ^ 2)).symm
  have hx2_pow : (gx ^ 2) ^ (2 ^ (n - 1)) = 1 := by
    have hexp : 2 ^ n = 2 ^ (n - 1) * 2 := by nth_rw 1 [← Nat.sub_add_cancel hn, pow_succ]
    rw [← pow_mul, mul_comm, ← hexp, hx_pow]
  have hy2_pow : (gy ^ 2) ^ (2 ^ (m - 1)) = 1 := by
    have hexp : 2 ^ m = 2 ^ (m - 1) * 2 := by nth_rw 1 [← Nat.sub_add_cancel hm, pow_succ]
    rw [← pow_mul, mul_comm, ← hexp, hy_pow]
  have : NeZero (2 ^ (n - 1)) := ⟨pow_ne_zero _ (by decide)⟩
  have : NeZero (2 ^ (m - 1)) := ⟨pow_ne_zero _ (by decide)⟩
  obtain ⟨hN_fin, hN_card⟩ := natCard_abelian_two_gen_le hcomm2 hx2_pow hy2_pow
  let qx : PresentedGroupG k m n ⧸ N := QuotientGroup.mk gx
  let qy : PresentedGroupG k m n ⧸ N := QuotientGroup.mk gy
  let qu : PresentedGroupG k m n ⧸ N := QuotientGroup.mk gu
  have hqx2 : qx * qx = 1 := by
    rw [← sq, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact Subgroup.subset_closure (by simp)
  have hqy2 : qy * qy = 1 := by
    rw [← sq, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact Subgroup.subset_closure (by simp)
  have hq_rel1 : qx⁻¹ * qy * qx = qy * qu := by
    simpa [qx, qy, qu, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_inv] using
      congrArg (QuotientGroup.mk : PresentedGroupG k m n → PresentedGroupG k m n ⧸ N) hyx
  have hq_rel2 : qy⁻¹ * qu * qy = qu⁻¹ := by
    simpa [qy, qu, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_inv] using
      congrArg (QuotientGroup.mk : PresentedGroupG k m n → PresentedGroupG k m n ⧸ N) huy
  have hq_sq : (qx * qy) ^ 2 = qu⁻¹ := by
    have hqxi : qx⁻¹ = qx := inv_eq_of_mul_eq_one_right hqx2
    have hqyi : qy⁻¹ = qy := inv_eq_of_mul_eq_one_right hqy2
    calc (qx * qy) ^ 2 = (qx * qy) * (qx * qy) := sq _
      _ = (qx⁻¹ * qy * qx) * qy := by rw [hqxi]; group
      _ = qy * qu * qy := by rw [hq_rel1]
      _ = qy * (qy * (qy⁻¹ * qu * qy)) := by group
      _ = (qy * qy) * qu⁻¹ := by rw [hq_rel2]; group
      _ = qu⁻¹ := by rw [hqy2, one_mul]
  have hq_pow : (qx * qy) ^ (2 ^ k) = 1 := by
    have hexp : 2 ^ k = 2 ^ (k - 1) * 2 := by nth_rw 1 [← Nat.sub_add_cancel hk, pow_succ]
    rw [hexp, mul_comm, pow_mul, hq_sq, inv_pow, ← QuotientGroup.mk_pow, hu_pow,
      QuotientGroup.mk_one, inv_one]
  let φQ := TauCeti.dihedralHom hqx2 hqy2 hq_pow
  have hφQ_surj : Function.Surjective φQ := by
    rw [← MonoidHom.range_eq_top, TauCeti.range_dihedralHom, eq_top_iff]
    have hle : Subgroup.closure (Set.range (PresentedGroup.of : GenG → PresentedGroupG k m n)) ≤
        Subgroup.comap (QuotientGroup.mk' N) (Subgroup.closure {qx, qy}) := by
      rw [Subgroup.closure_le]
      rintro _ (⟨(_ | _ | _), rfl⟩)
      · exact Subgroup.subset_closure (Or.inl rfl)
      · exact Subgroup.subset_closure (Or.inr rfl)
      · change qu ∈ Subgroup.closure {qx, qy}
        rw [show qu = ((qx * qy) ^ 2)⁻¹ by rw [hq_sq, inv_inv]]
        exact inv_mem (pow_mem (Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
          (Subgroup.subset_closure (by simp))) 2)
    rw [PresentedGroup.closure_range_of] at hle
    intro q _
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact hle (Subgroup.mem_top g)
  have : Finite (PresentedGroupG k m n ⧸ N) := Finite.of_surjective φQ hφQ_surj
  have hQ_card : Nat.card (PresentedGroupG k m n ⧸ N) ≤ 2 ^ (k + 1) := by
    have hk0 : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
    calc Nat.card (PresentedGroupG k m n ⧸ N)
        ≤ Nat.card (DihedralGroup (2 ^ k)) := Nat.card_le_card_of_surjective φQ hφQ_surj
      _ = 2 ^ (k + 1) := by rw [DihedralGroup.nat_card, pow_succ']
  obtain ⟨hfin, hcard⟩ := card_quotient_prod_le N hN_card hQ_card
  refine ⟨hfin, ?_⟩
  refine hcard.trans_eq ?_
  rw [← pow_add, ← pow_add]
  congr 1; omega

private lemma presentedGroupH_card_le {k m n : ℕ} (hk : 1 ≤ k) (hmk : k ≤ m) (hn : 1 ≤ n) :
    Finite (PresentedGroupH k m n) ∧ Nat.card (PresentedGroupH k m n) ≤ 2 ^ (n + m + k - 1) := by
  let gx : PresentedGroupH k m n := PresentedGroup.of GenH.x
  let gz : PresentedGroupH k m n := PresentedGroup.of GenH.z
  let gu : PresentedGroupH k m n := PresentedGroup.of GenH.u
  have hx_pow : gx ^ (2 ^ n) = 1 := PresentedGroup.one_of_mem (by simp [relsH])
  have hz_pow : gz ^ (2 ^ m) = 1 := PresentedGroup.one_of_mem (by simp [relsH])
  have hu_pow : gu ^ (2 ^ (k - 1)) = 1 := PresentedGroup.one_of_mem (by simp [relsH])
  have hzx : gx⁻¹ * gz * gx = gz * gu := by
    have h : gx⁻¹ * gz * gx * (gz * gu)⁻¹ = 1 :=
      PresentedGroup.one_of_mem (rels := relsH k m n) (by simp [relsH])
    exact eq_of_mul_inv_eq_one h
  have hux : gx⁻¹ * gu * gx = gu⁻¹ := by
    have h : gx⁻¹ * gu * gx * gu = 1 :=
      PresentedGroup.one_of_mem (rels := relsH k m n) (by simp [relsH])
    exact eq_inv_of_mul_eq_one_left h
  have huz : gz⁻¹ * gu * gz = gu := by
    have h : gz⁻¹ * gu * gz * gu⁻¹ = 1 :=
      PresentedGroup.one_of_mem (rels := relsH k m n) (by simp [relsH])
    exact eq_of_mul_inv_eq_one h
  have hcomm_zu : Commute gz gu := by
    calc gz * gu = gz * (gz⁻¹ * gu * gz) := by rw [huz]
      _ = gu * gz := by group
  have hux' : gu * gx = gx * gu⁻¹ := by
    calc gu * gx = gx * (gx⁻¹ * gu * gx) := by group
      _ = gx * gu⁻¹ := by rw [hux]
  have hzx' : gz * gx = gx * gz * gu := by
    calc gz * gx = gx * (gx⁻¹ * gz * gx) := by group
      _ = gx * gz * gu := by rw [hzx]; group
  have hx2_center : gx ^ 2 ∈ Subgroup.center (PresentedGroupH k m n) := by
    refine mem_center_of_commute_of ?_
    rintro (_ | _ | _)
    · change (gx * gx) * gx = gx * (gx * gx); group
    · have hgxgz : gx * gz = gz * gx * gu⁻¹ := by
        rw [hzx', mul_assoc, mul_inv_cancel, mul_one]
      calc gx ^ 2 * gz = gx * (gx * gz) := by simp [sq, mul_assoc]
        _ = gx * (gz * gx * gu⁻¹) := by rw [hgxgz]
        _ = (gx * gz) * (gx * gu⁻¹) := by group
        _ = (gx * gz) * (gu * gx) := by rw [hux']
        _ = (gx * gz * gu) * gx := by group
        _ = gz * gx ^ 2 := by rw [← hzx', sq, mul_assoc]
    · have hgxgu : gx * gu = gu⁻¹ * gx := by
        calc gx * gu = gu⁻¹ * (gu * gx * gu) := by group
          _ = gu⁻¹ * gx := by rw [hux', mul_assoc, inv_mul_cancel, mul_one]
      calc gx ^ 2 * gu = gx * (gx * gu) := by simp [sq, mul_assoc]
        _ = gx * (gu⁻¹ * gx) := by rw [hgxgu]
        _ = (gx * gu⁻¹) * gx := by group
        _ = gu * gx ^ 2 := by rw [← hux', sq, mul_assoc]
  have hz2u_center : gz ^ 2 * gu ∈ Subgroup.center (PresentedGroupH k m n) := by
    refine mem_center_of_commute_of ?_
    rintro (_ | _ | _)
    · have hconj : gx⁻¹ * (gz ^ 2 * gu) * gx = gz ^ 2 * gu := by
        calc gx⁻¹ * (gz ^ 2 * gu) * gx
            = (gx⁻¹ * gz * gx) * (gx⁻¹ * gz * gx) * (gx⁻¹ * gu * gx) := by
              rw [sq]; group
          _ = (gz * gu) ^ 2 * gu⁻¹ := by rw [hzx, hux, sq]
          _ = gz ^ 2 * gu ^ 2 * gu⁻¹ := by rw [hcomm_zu.mul_pow]
          _ = gz ^ 2 * gu := by rw [sq]; group
      calc gz ^ 2 * gu * gx = gx * (gx⁻¹ * (gz ^ 2 * gu) * gx) := by group
        _ = gx * (gz ^ 2 * gu) := by rw [hconj]
    · calc (gz ^ 2 * gu) * gz = gz ^ 2 * (gu * gz) := by group
        _ = gz ^ 2 * (gz * gu) := by rw [hcomm_zu.eq]
        _ = gz * (gz ^ 2 * gu) := by group
    · exact ((hcomm_zu.pow_left 2).mul_left (Commute.refl gu)).eq
  let N := Subgroup.closure ({gx ^ 2, gz ^ 2 * gu} : Set (PresentedGroupH k m n))
  have hN_center : N ≤ Subgroup.center (PresentedGroupH k m n) := by
    rw [Subgroup.closure_le]; rintro z (rfl | rfl) <;> assumption
  have : N.Normal := Subgroup.normal_of_le_center hN_center
  have hcomm2 : Commute (gx ^ 2) (gz ^ 2 * gu) :=
    (Subgroup.mem_center_iff.mp hx2_center _).symm
  have hx2_pow : (gx ^ 2) ^ (2 ^ (n - 1)) = 1 := by
    have hexp : 2 ^ n = 2 ^ (n - 1) * 2 := by nth_rw 1 [← Nat.sub_add_cancel hn, pow_succ]
    rw [← pow_mul, mul_comm, ← hexp, hx_pow]
  have hz2u_pow : (gz ^ 2 * gu) ^ (2 ^ (m - 1)) = 1 := by
    have hexp : 2 ^ m = 2 ^ (m - 1) * 2 := by
      nth_rw 1 [← Nat.sub_add_cancel (hk.trans hmk), pow_succ]
    rw [(hcomm_zu.pow_left 2).mul_pow, ← pow_mul, mul_comm, ← hexp, hz_pow, one_mul]
    have hdvd : 2 ^ (k - 1) ∣ 2 ^ (m - 1) := pow_dvd_pow 2 (Nat.sub_le_sub_right hmk 1)
    obtain ⟨q, hq⟩ := hdvd
    rw [hq, pow_mul, hu_pow, one_pow]
  have : NeZero (2 ^ (n - 1)) := ⟨pow_ne_zero _ (by decide)⟩
  have : NeZero (2 ^ (m - 1)) := ⟨pow_ne_zero _ (by decide)⟩
  obtain ⟨hN_fin, hN_card⟩ := natCard_abelian_two_gen_le hcomm2 hx2_pow hz2u_pow
  let qx : PresentedGroupH k m n ⧸ N := QuotientGroup.mk gx
  let qz : PresentedGroupH k m n ⧸ N := QuotientGroup.mk gz
  let qu : PresentedGroupH k m n ⧸ N := QuotientGroup.mk gu
  have hqx2 : qx * qx = 1 := by
    rw [← sq, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact Subgroup.subset_closure (by simp)
  have hqz2u : qz ^ 2 * qu = 1 := by
    change QuotientGroup.mk (gz ^ 2 * gu) = 1
    rw [QuotientGroup.eq_one_iff]
    exact Subgroup.subset_closure (by simp)
  have hqu_eq : qu = (qz ^ 2)⁻¹ := eq_inv_of_mul_eq_one_right hqz2u
  have hq_rel1 : qx⁻¹ * qz * qx = qz * qu := by
    simpa [qx, qz, qu, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_inv] using
      congrArg (QuotientGroup.mk : PresentedGroupH k m n → PresentedGroupH k m n ⧸ N) hzx
  have hqt2 : (qx * qz) * (qx * qz) = 1 := by
    have hqxi : qx⁻¹ = qx := inv_eq_of_mul_eq_one_right hqx2
    calc (qx * qz) * (qx * qz) = (qx⁻¹ * qz * qx) * qz := by rw [hqxi]; group
      _ = qz * qu * qz := by rw [hq_rel1]
      _ = qz * (qz ^ 2)⁻¹ * qz := by rw [hqu_eq]
      _ = 1 := by rw [sq]; group
  have hq_pow : (qx * (qx * qz)) ^ (2 ^ k) = 1 := by
    have hmul : qx * (qx * qz) = qz := by rw [← mul_assoc, hqx2, one_mul]
    have hexp : 2 ^ k = 2 ^ (k - 1) * 2 := by nth_rw 1 [← Nat.sub_add_cancel hk, pow_succ]
    rw [hmul, hexp, mul_comm, pow_mul]
    have hqz2 : qz ^ 2 = qu⁻¹ := eq_inv_of_mul_eq_one_left hqz2u
    rw [hqz2, inv_pow, ← QuotientGroup.mk_pow, hu_pow, QuotientGroup.mk_one, inv_one]
  let φQ := TauCeti.dihedralHom hqx2 hqt2 hq_pow
  have hφQ_surj : Function.Surjective φQ := by
    rw [← MonoidHom.range_eq_top, TauCeti.range_dihedralHom, eq_top_iff]
    have hle : Subgroup.closure (Set.range (PresentedGroup.of : GenH → PresentedGroupH k m n)) ≤
        Subgroup.comap (QuotientGroup.mk' N) (Subgroup.closure {qx, qx * qz}) := by
      rw [Subgroup.closure_le]
      have hqx_mem : qx ∈ Subgroup.closure {qx, qx * qz} := Subgroup.subset_closure (by simp)
      have hqz_mem : qz ∈ Subgroup.closure {qx, qx * qz} := by
        have hqx_inv : qx⁻¹ ∈ Subgroup.closure {qx, qx * qz} := inv_mem hqx_mem
        have hprod_mem : qx * qz ∈ Subgroup.closure {qx, qx * qz} :=
          Subgroup.subset_closure (Or.inr rfl)
        simpa [inv_mul_cancel_left] using (Subgroup.closure {qx, qx * qz}).mul_mem hqx_inv hprod_mem
      rintro _ (⟨(_ | _ | _), rfl⟩)
      · exact hqx_mem
      · exact hqz_mem
      · change qu ∈ Subgroup.closure {qx, qx * qz}
        rw [hqu_eq]
        exact inv_mem (pow_mem hqz_mem 2)
    rw [PresentedGroup.closure_range_of] at hle
    intro q _
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact hle (Subgroup.mem_top g)
  have : Finite (PresentedGroupH k m n ⧸ N) := Finite.of_surjective φQ hφQ_surj
  have hQ_card : Nat.card (PresentedGroupH k m n ⧸ N) ≤ 2 ^ (k + 1) := by
    have hk0 : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
    calc Nat.card (PresentedGroupH k m n ⧸ N)
        ≤ Nat.card (DihedralGroup (2 ^ k)) := Nat.card_le_card_of_surjective φQ hφQ_surj
      _ = 2 ^ (k + 1) := by rw [DihedralGroup.nat_card, pow_succ']
  obtain ⟨hfin, hcard⟩ := card_quotient_prod_le N hN_card hQ_card
  refine ⟨hfin, hcard.trans_eq ?_⟩
  rw [← pow_add, ← pow_add]; congr 1; omega

private lemma bij_of_surj_of_card_le {α β : Type*} [Finite α] [Finite β]
    {f : α → β} (hsurj : Function.Surjective f) (hcard : Nat.card α ≤ Nat.card β) :
    Function.Bijective f := by
  have : Fintype α := Fintype.ofFinite α
  have : Fintype β := Fintype.ofFinite β
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard
  exact (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj,
    le_antisymm hcard (Fintype.card_le_of_surjective f hsurj)⟩

private lemma relsG_hold {k m n : ℕ} (hk : 3 ≤ k) (hmk : k ≤ m) (hnm : m < n) :
    ∀ r ∈ relsG k m n, FreeGroup.lift (fun g : GenG ↦
      match g with
      | GenG.x => xG k m n
      | GenG.y => yG k m n
      | GenG.u => uG k m n) r = 1 := by
  have hk1 : 1 ≤ k := by omega
  have hm1 : 1 ≤ m := by omega
  have hn1 : 1 ≤ n := by omega
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := groupG_gen_relations hk1 hm1 hn1
  rintro r (rfl | rfl | rfl | rfl | rfl | rfl)
  · simpa using h1
  · simpa using h2
  · simpa using h3
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]; rw [h4, mul_inv_cancel]
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]; rw [h5, inv_mul_cancel]
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]; rw [h6, inv_mul_cancel]

private lemma relsH_hold {k m n : ℕ} (hk : 3 ≤ k) (hmk : k ≤ m) (hnm : m < n) :
    ∀ r ∈ relsH k m n, FreeGroup.lift (fun g : GenH ↦
      match g with
      | GenH.x => xH k m n
      | GenH.z => zH k m n
      | GenH.u => uH k m n) r = 1 := by
  have hk1 : 1 ≤ k := by omega
  have hn1 : 1 ≤ n := by omega
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := groupH_gen_relations hk1 hmk hn1
  rintro r (rfl | rfl | rfl | rfl | rfl | rfl)
  · simpa using h1
  · simpa using h2
  · simpa using h3
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]; rw [h4, mul_inv_cancel]
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]; rw [h5, inv_mul_cancel]
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]; rw [h6, mul_inv_cancel]

/-- **Three-generator presentation of $G$**: `PresentedGroupG k m n` is isomorphic to
`groupG k m n` for $n > m \ge k \ge 3$, sending $x \mapsto x_G$, $y \mapsto y_G$, and
$u \mapsto (t s)^{-2}$. -/
noncomputable def presentedGroupG_mulEquiv_groupG {k m n : ℕ}
    (hk : 3 ≤ k) (hmk : k ≤ m) (hnm : m < n) :
    PresentedGroupG k m n ≃* ↥(groupG k m n) :=
  let φ : PresentedGroupG k m n →* ↥(groupG k m n) :=
    PresentedGroup.toGroup (relsG_hold hk hmk hnm)
  have hsurj : Function.Surjective φ := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← closure_xG_yG, Subgroup.closure_le]
    rintro g (rfl | rfl)
    · exact ⟨PresentedGroup.of GenG.x, PresentedGroup.toGroup.of (relsG_hold hk hmk hnm)⟩
    · exact ⟨PresentedGroup.of GenG.y, PresentedGroup.toGroup.of (relsG_hold hk hmk hnm)⟩
  have hle := presentedGroupG_card_le (by omega) (by omega) (by omega)
  have : Finite (PresentedGroupG k m n) := hle.1
  have hcard : Nat.card (PresentedGroupG k m n) ≤ Nat.card ↥(groupG k m n) := by
    rw [natCard_groupG hk hmk hnm]; exact hle.2
  MulEquiv.ofBijective φ (bij_of_surj_of_card_le hsurj hcard)

/-- Evaluation of `presentedGroupG_mulEquiv_groupG` on generators. -/
@[simp]
theorem presentedGroupG_mulEquiv_groupG_of {k m n : ℕ}
    (hk : 3 ≤ k) (hmk : k ≤ m) (hnm : m < n) (g : GenG) :
    presentedGroupG_mulEquiv_groupG hk hmk hnm (PresentedGroup.of g) =
      match g with
      | GenG.x => xG k m n
      | GenG.y => yG k m n
      | GenG.u => uG k m n :=
  PresentedGroup.toGroup.of (relsG_hold hk hmk hnm)

/-- **Three-generator presentation of $H$**: `PresentedGroupH k m n` is isomorphic to
`groupH k m n` for $n > m \ge k \ge 3$, sending $x \mapsto x_H$, $z \mapsto z_H$, and
$u \mapsto (t s)^{-2}$. -/
noncomputable def presentedGroupH_mulEquiv_groupH {k m n : ℕ}
    (hk : 3 ≤ k) (hmk : k ≤ m) (hnm : m < n) :
    PresentedGroupH k m n ≃* ↥(groupH k m n) :=
  let φ : PresentedGroupH k m n →* ↥(groupH k m n) :=
    PresentedGroup.toGroup (relsH_hold hk hmk hnm)
  have hsurj : Function.Surjective φ := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← closure_xH_zH, Subgroup.closure_le]
    rintro g (rfl | rfl)
    · exact ⟨PresentedGroup.of GenH.x, PresentedGroup.toGroup.of (relsH_hold hk hmk hnm)⟩
    · exact ⟨PresentedGroup.of GenH.z, PresentedGroup.toGroup.of (relsH_hold hk hmk hnm)⟩
  have hle := presentedGroupH_card_le (by omega) hmk (by omega)
  have : Finite (PresentedGroupH k m n) := hle.1
  have hcard : Nat.card (PresentedGroupH k m n) ≤ Nat.card ↥(groupH k m n) := by
    rw [natCard_groupH hk hmk hnm]; exact hle.2
  MulEquiv.ofBijective φ (bij_of_surj_of_card_le hsurj hcard)

/-- Evaluation of `presentedGroupH_mulEquiv_groupH` on generators. -/
@[simp]
theorem presentedGroupH_mulEquiv_groupH_of {k m n : ℕ}
    (hk : 3 ≤ k) (hmk : k ≤ m) (hnm : m < n) (g : GenH) :
    presentedGroupH_mulEquiv_groupH hk hmk hnm (PresentedGroup.of g) =
      match g with
      | GenH.x => xH k m n
      | GenH.z => zH k m n
      | GenH.u => uH k m n :=
  PresentedGroup.toGroup.of (relsH_hold hk hmk hnm)

/-- Universal homomorphism out of `groupG k m n` induced by elements satisfying the defining
relations of $G$. -/
noncomputable def liftFromPresentedG {k m n : ℕ}
    (hk : 3 ≤ k) (hmk : k ≤ m) (hnm : m < n)
    {A : Type*} [Group A] {a b w : A}
    (ha : a ^ (2 ^ n) = 1) (hb : b ^ (2 ^ m) = 1) (hw : w ^ (2 ^ (k - 1)) = 1)
    (hba : a⁻¹ * b * a = b * w) (hwa : a⁻¹ * w * a = w⁻¹) (hwb : b⁻¹ * w * b = w⁻¹) :
    ↥(groupG k m n) →* A :=
  let f : GenG → A
    | GenG.x => a
    | GenG.y => b
    | GenG.u => w
  have hrels : ∀ r ∈ relsG k m n, FreeGroup.lift f r = 1 := by
    rintro r (rfl | rfl | rfl | rfl | rfl | rfl)
    · simpa [f] using ha
    · simpa [f] using hb
    · simpa [f] using hw
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, f]; rw [hba, mul_inv_cancel]
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, f]; rw [hwa, inv_mul_cancel]
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, f]; rw [hwb, inv_mul_cancel]
  (PresentedGroup.toGroup hrels).comp
    (presentedGroupG_mulEquiv_groupG hk hmk hnm).symm.toMonoidHom

/-- Evaluation of `liftFromPresentedG` on `xG`. -/
@[simp]
theorem liftFromPresentedG_xG {k m n : ℕ} (hk : 3 ≤ k) (hmk : k ≤ m) (hnm : m < n)
    {A : Type*} [Group A] {a b w : A}
    (ha : a ^ (2 ^ n) = 1) (hb : b ^ (2 ^ m) = 1) (hw : w ^ (2 ^ (k - 1)) = 1)
    (hba : a⁻¹ * b * a = b * w) (hwa : a⁻¹ * w * a = w⁻¹) (hwb : b⁻¹ * w * b = w⁻¹) :
    liftFromPresentedG hk hmk hnm ha hb hw hba hwa hwb (xG k m n) = a := by
  dsimp only [liftFromPresentedG]
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  have hx : xG k m n = presentedGroupG_mulEquiv_groupG hk hmk hnm (PresentedGroup.of GenG.x) :=
    (presentedGroupG_mulEquiv_groupG_of hk hmk hnm GenG.x).symm
  rw [hx, MulEquiv.symm_apply_apply]
  exact PresentedGroup.toGroup.of _

/-- Evaluation of `liftFromPresentedG` on `yG`. -/
@[simp]
theorem liftFromPresentedG_yG {k m n : ℕ} (hk : 3 ≤ k) (hmk : k ≤ m) (hnm : m < n)
    {A : Type*} [Group A] {a b w : A}
    (ha : a ^ (2 ^ n) = 1) (hb : b ^ (2 ^ m) = 1) (hw : w ^ (2 ^ (k - 1)) = 1)
    (hba : a⁻¹ * b * a = b * w) (hwa : a⁻¹ * w * a = w⁻¹) (hwb : b⁻¹ * w * b = w⁻¹) :
    liftFromPresentedG hk hmk hnm ha hb hw hba hwa hwb (yG k m n) = b := by
  dsimp only [liftFromPresentedG]
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  have hy : yG k m n = presentedGroupG_mulEquiv_groupG hk hmk hnm (PresentedGroup.of GenG.y) :=
    (presentedGroupG_mulEquiv_groupG_of hk hmk hnm GenG.y).symm
  rw [hy, MulEquiv.symm_apply_apply]
  exact PresentedGroup.toGroup.of _

/-- Universal homomorphism out of `groupH k m n` induced by elements satisfying the defining
relations of $H$. -/
noncomputable def liftFromPresentedH {k m n : ℕ}
    (hk : 3 ≤ k) (hmk : k ≤ m) (hnm : m < n)
    {A : Type*} [Group A] {a b w : A}
    (ha : a ^ (2 ^ n) = 1) (hb : b ^ (2 ^ m) = 1) (hw : w ^ (2 ^ (k - 1)) = 1)
    (hba : a⁻¹ * b * a = b * w) (hwa : a⁻¹ * w * a = w⁻¹) (hwb : b⁻¹ * w * b = w) :
    ↥(groupH k m n) →* A :=
  let f : GenH → A
    | GenH.x => a
    | GenH.z => b
    | GenH.u => w
  have hrels : ∀ r ∈ relsH k m n, FreeGroup.lift f r = 1 := by
    rintro r (rfl | rfl | rfl | rfl | rfl | rfl)
    · simpa [f] using ha
    · simpa [f] using hb
    · simpa [f] using hw
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, f]; rw [hba, mul_inv_cancel]
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, f]; rw [hwa, inv_mul_cancel]
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, f]; rw [hwb, mul_inv_cancel]
  (PresentedGroup.toGroup hrels).comp
    (presentedGroupH_mulEquiv_groupH hk hmk hnm).symm.toMonoidHom

/-- Evaluation of `liftFromPresentedH` on `xH`. -/
@[simp]
theorem liftFromPresentedH_xH {k m n : ℕ} (hk : 3 ≤ k) (hmk : k ≤ m) (hnm : m < n)
    {A : Type*} [Group A] {a b w : A}
    (ha : a ^ (2 ^ n) = 1) (hb : b ^ (2 ^ m) = 1) (hw : w ^ (2 ^ (k - 1)) = 1)
    (hba : a⁻¹ * b * a = b * w) (hwa : a⁻¹ * w * a = w⁻¹) (hwb : b⁻¹ * w * b = w) :
    liftFromPresentedH hk hmk hnm ha hb hw hba hwa hwb (xH k m n) = a := by
  dsimp only [liftFromPresentedH]
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  have hx : xH k m n = presentedGroupH_mulEquiv_groupH hk hmk hnm (PresentedGroup.of GenH.x) :=
    (presentedGroupH_mulEquiv_groupH_of hk hmk hnm GenH.x).symm
  rw [hx, MulEquiv.symm_apply_apply]
  exact PresentedGroup.toGroup.of _

/-- Evaluation of `liftFromPresentedH` on `zH`. -/
@[simp]
theorem liftFromPresentedH_zH {k m n : ℕ} (hk : 3 ≤ k) (hmk : k ≤ m) (hnm : m < n)
    {A : Type*} [Group A] {a b w : A}
    (ha : a ^ (2 ^ n) = 1) (hb : b ^ (2 ^ m) = 1) (hw : w ^ (2 ^ (k - 1)) = 1)
    (hba : a⁻¹ * b * a = b * w) (hwa : a⁻¹ * w * a = w⁻¹) (hwb : b⁻¹ * w * b = w) :
    liftFromPresentedH hk hmk hnm ha hb hw hba hwa hwb (zH k m n) = b := by
  dsimp only [liftFromPresentedH]
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  have hz : zH k m n = presentedGroupH_mulEquiv_groupH hk hmk hnm (PresentedGroup.of GenH.z) :=
    (presentedGroupH_mulEquiv_groupH_of hk hmk hnm GenH.z).symm
  rw [hz, MulEquiv.symm_apply_apply]
  exact PresentedGroup.toGroup.of _

end Presentations

/-! ### 2. Recognition Theorem for $G$ and Counterexample to the Un-repaired Statement -/

section Recognition

/-- **Repaired recognition theorem for $G$** (`\label{lem:group-relations-reverse}`):
if $A$ is a $2$-group generated by elements $a, b$ of orders $2^n, 2^m$ respectively
($n > m \ge k \ge 3$) such that $a^2, b^2 \in Z(A)$, $|A'| = 2^{k-1}$,
$\langle a^2, b^2 \rangle \cap A' = 1$, and $\langle a^2 \rangle \cap \langle b^2 \rangle = 1$,
then $A \cong G$. -/
theorem nonempty_mulEquiv_groupG_of_twoGroup {k m n : ℕ}
    (hk : 3 ≤ k) (hmk : k ≤ m) (hnm : m < n)
    {A : Type*} [Group A] (hA2 : IsPGroup 2 A) {a b : A}
    (hgen : Subgroup.closure ({a, b} : Set A) = ⊤)
    (ha : orderOf a = 2 ^ n) (hb : orderOf b = 2 ^ m)
    (ha2 : a ^ 2 ∈ Subgroup.center A) (hb2 : b ^ 2 ∈ Subgroup.center A)
    (hcomm : Nat.card ↥(commutator A) = 2 ^ (k - 1))
    (hdisj_comm : Subgroup.closure ({a ^ 2, b ^ 2} : Set A) ⊓ commutator A = ⊥)
    (hdisj_sq : Subgroup.zpowers (a ^ 2) ⊓ Subgroup.zpowers (b ^ 2) = ⊥) :
    Nonempty (A ≃* ↥(groupG k m n)) := by
  let w : A := b⁻¹ * a⁻¹ * b * a
  have ha_inv : a⁻¹ = a * (a ^ 2)⁻¹ := by rw [sq]; group
  have hb_inv : b⁻¹ = b * (b ^ 2)⁻¹ := by rw [sq]; group
  have ha2_comm (x : A) : Commute (a ^ 2) x := (Subgroup.mem_center_iff.mp ha2 x).symm
  have hb2_comm (x : A) : Commute (b ^ 2) x := (Subgroup.mem_center_iff.mp hb2 x).symm
  have hw_eq : w = (a ^ 2)⁻¹ * (b ^ 2)⁻¹ * (b * a) ^ 2 := by
    have ha' : (a ^ 2)⁻¹ * b = b * (a ^ 2)⁻¹ := (ha2_comm b).inv_left.eq
    have hb' : (b ^ 2)⁻¹ * a = a * (b ^ 2)⁻¹ := (hb2_comm a).inv_left.eq
    have hba2_c : ((b * a) * (b * a)) * (b ^ 2)⁻¹ = (b ^ 2)⁻¹ * ((b * a) * (b * a)) :=
      (hb2_comm ((b * a) * (b * a))).inv_left.eq.symm
    have hba2_b : ((b * a) * (b * a)) * (a ^ 2)⁻¹ = (a ^ 2)⁻¹ * ((b * a) * (b * a)) :=
      (ha2_comm ((b * a) * (b * a))).inv_left.eq.symm
    have hmid : (b * (b ^ 2)⁻¹) * (a * (a ^ 2)⁻¹) * b * a =
        b * a * (b * (b ^ 2)⁻¹) * (a * (a ^ 2)⁻¹) := by
      calc (b * (b ^ 2)⁻¹) * (a * (a ^ 2)⁻¹) * b * a
          = b * ((b ^ 2)⁻¹ * a) * ((a ^ 2)⁻¹ * b) * a := by group
        _ = b * (a * (b ^ 2)⁻¹) * (b * (a ^ 2)⁻¹) * a := by rw [hb', ha']
        _ = b * a * (b ^ 2)⁻¹ * b * ((a ^ 2)⁻¹ * a) := by group
        _ = b * a * (b ^ 2)⁻¹ * b * (a * (a ^ 2)⁻¹) := by rw [(ha2_comm a).inv_left.eq]
        _ = b * a * ((b ^ 2)⁻¹ * b) * (a * (a ^ 2)⁻¹) := by group
        _ = b * a * (b * (b ^ 2)⁻¹) * (a * (a ^ 2)⁻¹) := by rw [← (hb2_comm b).inv_left.eq]
    calc w = (b * (b ^ 2)⁻¹) * (a * (a ^ 2)⁻¹) * b * a := by rw [← ha_inv, ← hb_inv]
      _ = b * a * (b * (b ^ 2)⁻¹) * (a * (a ^ 2)⁻¹) := hmid
      _ = b * a * b * ((b ^ 2)⁻¹ * a) * (a ^ 2)⁻¹ := by group
      _ = b * a * b * (a * (b ^ 2)⁻¹) * (a ^ 2)⁻¹ := by rw [hb']
      _ = ((b * a) * (b * a)) * (b ^ 2)⁻¹ * (a ^ 2)⁻¹ := by group
      _ = (b ^ 2)⁻¹ * ((b * a) * (b * a)) * (a ^ 2)⁻¹ := by rw [hba2_c]
      _ = (b ^ 2)⁻¹ * (((b * a) * (b * a)) * (a ^ 2)⁻¹) := by group
      _ = (b ^ 2)⁻¹ * ((a ^ 2)⁻¹ * ((b * a) * (b * a))) := by rw [hba2_b]
      _ = (a ^ 2)⁻¹ * (b ^ 2)⁻¹ * (b * a) ^ 2 := by
        rw [← mul_assoc, ← mul_assoc, (ha2_comm (b ^ 2)).inv_left.inv_right.eq, mul_assoc]
        simp only [sq, mul_assoc]
  have hba_ab : (b * a) * (a * b) = a ^ 2 * b ^ 2 := by
    calc (b * a) * (a * b) = b * a ^ 2 * b := by simp only [sq]; group
      _ = a ^ 2 * b ^ 2 := by rw [← (ha2_comm b).eq]; simp only [sq]; group
  have hsq_prod : (b * a) ^ 2 * (a * b) ^ 2 = (a ^ 2) ^ 2 * (b ^ 2) ^ 2 := by
    calc (b * a) ^ 2 * (a * b) ^ 2
        = (b * a) * ((b * a) * (a * b)) * (a * b) := by simp [sq, mul_assoc]
      _ = (b * a) * (a ^ 2 * b ^ 2) * (a * b) := by rw [hba_ab]
      _ = (b * a * (a * b)) * (a ^ 2 * b ^ 2) := by
        have h1 := ((ha2_comm (a * b)).mul_left (hb2_comm (a * b))).eq
        rw [mul_assoc, h1, ← mul_assoc]
      _ = (a ^ 2 * b ^ 2) * (a ^ 2 * b ^ 2) := by rw [hba_ab]
      _ = a ^ 2 * (b ^ 2 * a ^ 2) * b ^ 2 := by group
      _ = a ^ 2 * (a ^ 2 * b ^ 2) * b ^ 2 := by rw [(ha2_comm (b ^ 2)).eq]
      _ = (a ^ 2) ^ 2 * (b ^ 2) ^ 2 := by simp only [sq]; group
  have hw_inv : w⁻¹ = (a ^ 2)⁻¹ * (b ^ 2)⁻¹ * (a * b) ^ 2 := by
    apply inv_eq_of_mul_eq_one_right
    rw [hw_eq]
    have hca : (b * a) ^ 2 * (a ^ 2)⁻¹ = (a ^ 2)⁻¹ * (b * a) ^ 2 :=
      (ha2_comm _).inv_left.eq.symm
    have hcb : (b * a) ^ 2 * (b ^ 2)⁻¹ = (b ^ 2)⁻¹ * (b * a) ^ 2 :=
      (hb2_comm _).inv_left.eq.symm
    have hcomm_inv : (b ^ 2)⁻¹ * (a ^ 2)⁻¹ = (a ^ 2)⁻¹ * (b ^ 2)⁻¹ :=
      (ha2_comm (b ^ 2)).inv_left.inv_right.eq.symm
    have hcomm_sq : (b ^ 2)⁻¹ ^ 2 * (a ^ 2) ^ 2 = (a ^ 2) ^ 2 * (b ^ 2)⁻¹ ^ 2 :=
      ((ha2_comm (b ^ 2)).inv_right.pow_left 2).pow_right 2 |>.symm.eq
    calc ((a ^ 2)⁻¹ * (b ^ 2)⁻¹ * (b * a) ^ 2) * ((a ^ 2)⁻¹ * (b ^ 2)⁻¹ * (a * b) ^ 2)
        = (a ^ 2)⁻¹ * (b ^ 2)⁻¹ * ((b * a) ^ 2 * (a ^ 2)⁻¹) * (b ^ 2)⁻¹ * (a * b) ^ 2 := by
          group
      _ = (a ^ 2)⁻¹ * ((b ^ 2)⁻¹ * (a ^ 2)⁻¹) * ((b * a) ^ 2 * (b ^ 2)⁻¹) * (a * b) ^ 2 := by
          rw [hca]; group
      _ = (a ^ 2)⁻¹ ^ 2 * (b ^ 2)⁻¹ * ((b ^ 2)⁻¹ * (b * a) ^ 2) * (a * b) ^ 2 := by
          rw [hcomm_inv, hcb, sq]; group
      _ = (a ^ 2)⁻¹ ^ 2 * (b ^ 2)⁻¹ ^ 2 * ((b * a) ^ 2 * (a * b) ^ 2) := by
          rw [sq]; group
      _ = (a ^ 2)⁻¹ ^ 2 * ((b ^ 2)⁻¹ ^ 2 * (a ^ 2) ^ 2) * (b ^ 2) ^ 2 := by
          rw [hsq_prod]; group
      _ = 1 := by
          rw [hcomm_sq, ← inv_pow, ← inv_pow]; group
  have hwa : a⁻¹ * w * a = w⁻¹ := by
    have hconj_ba : a⁻¹ * (b * a) ^ 2 * a = (a * b) ^ 2 := by
      calc a⁻¹ * (b * a) ^ 2 * a = (a⁻¹ * b) * (a * b) * (a * a) := by
            simp only [sq, mul_assoc]
        _ = (a * ((a ^ 2)⁻¹ * b)) * (a * b) * a ^ 2 := by
            rw [ha_inv, sq]; group
        _ = (a * b) * (a ^ 2)⁻¹ * (a * b) * a ^ 2 := by
            rw [(ha2_comm b).inv_left.eq]; group
        _ = (a * b) * (a * b) * ((a ^ 2)⁻¹ * a ^ 2) := by
            rw [mul_assoc (a * b) (a ^ 2)⁻¹ (a * b), (ha2_comm (a * b)).inv_left.eq]; group
        _ = (a * b) ^ 2 := by simp [sq]
    have hca : a⁻¹ * ((a ^ 2)⁻¹ * (b ^ 2)⁻¹) = (a ^ 2)⁻¹ * (b ^ 2)⁻¹ * a⁻¹ := by
      calc a⁻¹ * ((a ^ 2)⁻¹ * (b ^ 2)⁻¹)
          = (a⁻¹ * (a ^ 2)⁻¹) * (b ^ 2)⁻¹ := by group
        _ = ((a ^ 2)⁻¹ * a⁻¹) * (b ^ 2)⁻¹ := by rw [(ha2_comm a⁻¹).inv_left.eq]
        _ = (a ^ 2)⁻¹ * (a⁻¹ * (b ^ 2)⁻¹) := by group
        _ = (a ^ 2)⁻¹ * ((b ^ 2)⁻¹ * a⁻¹) := by rw [(hb2_comm a⁻¹).inv_left.eq]
        _ = (a ^ 2)⁻¹ * (b ^ 2)⁻¹ * a⁻¹ := by group
    calc a⁻¹ * w * a
        = a⁻¹ * ((a ^ 2)⁻¹ * (b ^ 2)⁻¹) * (b * a) ^ 2 * a := by rw [hw_eq]; group
      _ = (a ^ 2)⁻¹ * (b ^ 2)⁻¹ * (a⁻¹ * (b * a) ^ 2 * a) := by rw [hca]; group
      _ = (a ^ 2)⁻¹ * (b ^ 2)⁻¹ * (a * b) ^ 2 := by rw [hconj_ba]
      _ = w⁻¹ := hw_inv.symm
  have hwb : b⁻¹ * w * b = w⁻¹ := by
    have hconj_ba : b⁻¹ * (b * a) ^ 2 * b = (a * b) ^ 2 := by
      simp [sq, mul_assoc]
    have hcb : b⁻¹ * ((a ^ 2)⁻¹ * (b ^ 2)⁻¹) = (a ^ 2)⁻¹ * (b ^ 2)⁻¹ * b⁻¹ := by
      calc b⁻¹ * ((a ^ 2)⁻¹ * (b ^ 2)⁻¹)
          = (b⁻¹ * (a ^ 2)⁻¹) * (b ^ 2)⁻¹ := by group
        _ = ((a ^ 2)⁻¹ * b⁻¹) * (b ^ 2)⁻¹ := by rw [(ha2_comm b⁻¹).inv_left.eq]
        _ = (a ^ 2)⁻¹ * (b⁻¹ * (b ^ 2)⁻¹) := by group
        _ = (a ^ 2)⁻¹ * ((b ^ 2)⁻¹ * b⁻¹) := by rw [(hb2_comm b⁻¹).inv_left.eq]
        _ = (a ^ 2)⁻¹ * (b ^ 2)⁻¹ * b⁻¹ := by group
    calc b⁻¹ * w * b
        = b⁻¹ * ((a ^ 2)⁻¹ * (b ^ 2)⁻¹) * (b * a) ^ 2 * b := by rw [hw_eq]; group
      _ = (a ^ 2)⁻¹ * (b ^ 2)⁻¹ * (b⁻¹ * (b * a) ^ 2 * b) := by rw [hcb]; group
      _ = (a ^ 2)⁻¹ * (b ^ 2)⁻¹ * (a * b) ^ 2 := by rw [hconj_ba]
      _ = w⁻¹ := hw_inv.symm
  have hw_comm : w ∈ commutator A := by
    rw [show w = ⁅b⁻¹, a⁻¹⁆ by simp [w, commutatorElement_def, mul_assoc]]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hw_zpowers : Subgroup.zpowers w = commutator A := by
    refine le_antisymm (Subgroup.zpowers_le.mpr hw_comm) ?_
    let W := Subgroup.zpowers w
    have hWnorm : W.Normal := by
      have hconj_a : a * w * a⁻¹ = w⁻¹ := by
        have h1 : a * (a⁻¹ * w * a) * a⁻¹ = w := by group
        have h2 : a * w⁻¹ * a⁻¹ = w := by rw [← hwa]; exact h1
        simpa [mul_assoc] using congrArg Inv.inv h2
      have hconj_b : b * w * b⁻¹ = w⁻¹ := by
        have h1 : b * (b⁻¹ * w * b) * b⁻¹ = w := by group
        have h2 : b * w⁻¹ * b⁻¹ = w := by rw [← hwb]; exact h1
        simpa [mul_assoc] using congrArg Inv.inv h2
      have hWle : (⊤ : Subgroup A) ≤ Subgroup.normalizer (W : Set A) := by
        rw [← hgen, Subgroup.closure_le]
        rintro g (rfl | rfl) <;> rw [SetLike.mem_coe, Subgroup.mem_normalizer_iff] <;>
          intro n <;> constructor
        · rintro ⟨i, rfl⟩; refine ⟨-i, ?_⟩
          dsimp only; rw [zpow_neg, ← inv_zpow, ← hconj_a, conj_zpow]
        · rintro ⟨i, hi⟩
          have hconj : g⁻¹ * (g * n * g⁻¹) * g = n := by group
          rw [← hconj, ← hi]; refine ⟨-i, ?_⟩
          dsimp only; rw [zpow_neg, ← inv_zpow, ← hwa]
          simpa using conj_zpow (a := g⁻¹) (b := w) (i := i)
        · rintro ⟨i, rfl⟩; refine ⟨-i, ?_⟩
          dsimp only; rw [zpow_neg, ← inv_zpow, ← hconj_b, conj_zpow]
        · rintro ⟨i, hi⟩
          have hconj : g⁻¹ * (g * n * g⁻¹) * g = n := by group
          rw [← hconj, ← hi]; refine ⟨-i, ?_⟩
          dsimp only; rw [zpow_neg, ← inv_zpow, ← hwb]
          simpa using conj_zpow (a := g⁻¹) (b := w) (i := i)
      exact ⟨fun n hn g ↦ (Subgroup.mem_normalizer_iff.mp (hWle (Subgroup.mem_top g)) n).mp hn⟩
    have hcomm_quot : IsMulCommutative (A ⧸ W) := by
      have hcomm_gens : Commute (QuotientGroup.mk a : A ⧸ W) (QuotientGroup.mk b) := by
        have hba' : a⁻¹ * b * a = b * w := by simp [w, mul_assoc]
        have hq := congrArg (QuotientGroup.mk : A → A ⧸ W) hba'
        simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at hq
        have hw1 : (QuotientGroup.mk w : A ⧸ W) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers w)
        rw [hw1, mul_one] at hq
        calc QuotientGroup.mk a * QuotientGroup.mk b
            = QuotientGroup.mk a * ((QuotientGroup.mk a)⁻¹ * QuotientGroup.mk b *
                QuotientGroup.mk a) := by rw [hq]
          _ = QuotientGroup.mk b * QuotientGroup.mk a := by group
      have hle_ab : ∀ x : A ⧸ W, Commute (QuotientGroup.mk a : A ⧸ W) x ∧
          Commute (QuotientGroup.mk b : A ⧸ W) x := by
        have hle1 : (⊤ : Subgroup A) ≤ Subgroup.comap (QuotientGroup.mk' W)
            (Subgroup.centralizer {QuotientGroup.mk a}) := by
          rw [← hgen, Subgroup.closure_le]
          rintro g (rfl | rfl)
          · exact Subgroup.mem_centralizer_singleton_iff.mpr rfl
          · exact Subgroup.mem_centralizer_singleton_iff.mpr hcomm_gens.symm
        have hle2 : (⊤ : Subgroup A) ≤ Subgroup.comap (QuotientGroup.mk' W)
            (Subgroup.centralizer {QuotientGroup.mk b}) := by
          rw [← hgen, Subgroup.closure_le]
          rintro g (rfl | rfl)
          · exact Subgroup.mem_centralizer_singleton_iff.mpr hcomm_gens
          · exact Subgroup.mem_centralizer_singleton_iff.mpr rfl
        intro x
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
        exact ⟨(Subgroup.mem_centralizer_singleton_iff.mp (hle1 (Subgroup.mem_top g))).symm,
          (Subgroup.mem_centralizer_singleton_iff.mp (hle2 (Subgroup.mem_top g))).symm⟩
      refine ⟨⟨fun x y ↦ ?_⟩⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      have hle3 : (⊤ : Subgroup A) ≤ Subgroup.comap (QuotientGroup.mk' W)
          (Subgroup.centralizer {y}) := by
        rw [← hgen, Subgroup.closure_le]
        rintro z (rfl | rfl)
        · exact Subgroup.mem_centralizer_singleton_iff.mpr (hle_ab y).1.eq
        · exact Subgroup.mem_centralizer_singleton_iff.mpr (hle_ab y).2.eq
      exact Subgroup.mem_centralizer_singleton_iff.mp (hle3 (Subgroup.mem_top g))
    exact Subgroup.Normal.quotient_commutative_iff_commutator_le.mp hcomm_quot
  have hord_w : orderOf w = 2 ^ (k - 1) := by rw [← Nat.card_zpowers, hw_zpowers, hcomm]
  have ha_pow : a ^ (2 ^ n) = 1 := ha ▸ pow_orderOf_eq_one a
  have hb_pow : b ^ (2 ^ m) = 1 := hb ▸ pow_orderOf_eq_one b
  have hw_pow : w ^ (2 ^ (k - 1)) = 1 := hord_w ▸ pow_orderOf_eq_one w
  have hba : a⁻¹ * b * a = b * w := by simp [w, mul_assoc]
  let φ := liftFromPresentedG hk hmk hnm ha_pow hb_pow hw_pow hba hwa hwb
  have hφ_surj : Function.Surjective φ := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← hgen, Subgroup.closure_le]
    rintro g (rfl | rfl)
    · exact ⟨xG k m n, liftFromPresentedG_xG hk hmk hnm ha_pow hb_pow hw_pow hba hwa hwb⟩
    · exact ⟨yG k m n, liftFromPresentedG_yG hk hmk hnm ha_pow hb_pow hw_pow hba hwa hwb⟩
  have : Finite A := Finite.of_surjective φ hφ_surj
  let N := Subgroup.closure ({a ^ 2, b ^ 2} : Set A)
  have hN_center : N ≤ Subgroup.center A := by
    rw [Subgroup.closure_le]; rintro z (rfl | rfl) <;> assumption
  have : N.Normal := Subgroup.normal_of_le_center hN_center
  let eN : ↥(Subgroup.zpowers (a ^ 2)) × ↥(Subgroup.zpowers (b ^ 2)) ≃* ↥N :=
    let fN : ↥(Subgroup.zpowers (a ^ 2)) × ↥(Subgroup.zpowers (b ^ 2)) →* ↥N :=
      { toFun := fun p ↦ ⟨p.1.1 * p.2.1, N.mul_mem
          ((Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp))) p.1.2)
          ((Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp))) p.2.2)⟩
        map_one' := by simp
        map_mul' := fun p q ↦ by
          apply Subtype.ext
          have hc : Commute p.2.1 q.1.1 := by
            have hq1 : q.1.1 ∈ Subgroup.center A :=
              hN_center ((Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp))) q.1.2)
            exact Subgroup.mem_center_iff.mp hq1 p.2.1
          simp [mul_assoc, ← mul_assoc p.2.1 q.1.1, hc.eq] }
    have hfN_inj : Function.Injective fN := by
      rw [injective_iff_map_eq_one]
      rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ hxy
      have heq : x * y = 1 := congrArg Subtype.val hxy
      have hx_inf : x ∈ Subgroup.zpowers (a ^ 2) ⊓ Subgroup.zpowers (b ^ 2) :=
        ⟨hx, eq_inv_of_mul_eq_one_left heq ▸ (Subgroup.zpowers (b ^ 2)).inv_mem hy⟩
      rw [hdisj_sq, Subgroup.mem_bot] at hx_inf
      subst hx_inf; simp only [one_mul] at heq; subst heq; rfl
    have hfN_surj : Function.Surjective fN := by
      rw [← MonoidHom.range_eq_top, eq_top_iff]
      rintro ⟨z, hz⟩ _
      have hle : N ≤ Subgroup.map N.subtype fN.range := by
        rw [Subgroup.closure_le]
        rintro w (rfl | rfl)
        · exact ⟨⟨a ^ 2, Subgroup.subset_closure (by simp)⟩,
            ⟨(⟨a ^ 2, Subgroup.mem_zpowers _⟩, 1), Subtype.ext (mul_one _)⟩, rfl⟩
        · exact ⟨⟨b ^ 2, Subgroup.subset_closure (by simp)⟩,
            ⟨(1, ⟨b ^ 2, Subgroup.mem_zpowers _⟩), Subtype.ext (one_mul _)⟩, rfl⟩
      obtain ⟨y, hy, hyz⟩ := hle hz
      obtain rfl : y = ⟨z, hz⟩ := Subtype.ext hyz
      exact hy
    MulEquiv.ofBijective fN ⟨hfN_inj, hfN_surj⟩
  have hord_a2 : orderOf (a ^ 2) = 2 ^ (n - 1) := by
    rw [orderOf_pow, ha, Nat.gcd_eq_right (dvd_pow_self 2 (by omega))]
    nth_rw 1 [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ]
    exact Nat.mul_div_cancel _ (by decide : 0 < 2)
  have hord_b2 : orderOf (b ^ 2) = 2 ^ (m - 1) := by
    rw [orderOf_pow, hb, Nat.gcd_eq_right (dvd_pow_self 2 (by omega))]
    nth_rw 1 [← Nat.sub_add_cancel (by omega : 1 ≤ m), pow_succ]
    exact Nat.mul_div_cancel _ (by decide : 0 < 2)
  have hN_card : Nat.card ↥N = 2 ^ (n - 1) * 2 ^ (m - 1) := by
    rw [← Nat.card_congr eN.toEquiv, Nat.card_prod, Nat.card_zpowers, Nat.card_zpowers,
      hord_a2, hord_b2]
  let qa : A ⧸ N := QuotientGroup.mk a
  let qb : A ⧸ N := QuotientGroup.mk b
  have hqa2 : qa * qa = 1 := by
    rw [← sq, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact Subgroup.subset_closure (by simp)
  have hqb2 : qb * qb = 1 := by
    rw [← sq, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact Subgroup.subset_closure (by simp)
  have hQ_gen : Subgroup.closure ({qa, qb} : Set (A ⧸ N)) = ⊤ := by
    rw [eq_top_iff]
    intro q _
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have hle : (⊤ : Subgroup A) ≤ Subgroup.comap (QuotientGroup.mk' N)
        (Subgroup.closure {qa, qb}) := by
      rw [← hgen, Subgroup.closure_le]
      rintro z (rfl | rfl)
      · exact Subgroup.subset_closure (by simp [qa])
      · exact Subgroup.subset_closure (by simp [qb])
    exact hle (Subgroup.mem_top g)
  have hQ_comm : Nat.card ↥(commutator (A ⧸ N)) = 2 ^ (k - 1) := by
    have hmap : Subgroup.map (QuotientGroup.mk' N) (commutator A) = commutator (A ⧸ N) :=
      _root_.map_commutator_of_surjective (QuotientGroup.mk'_surjective N)
    let fC : ↥(commutator A) →* A ⧸ N := (QuotientGroup.mk' N).comp (commutator A).subtype
    have hfC_inj : Function.Injective fC := by
      rw [injective_iff_map_eq_one]
      rintro ⟨c, hc⟩ hc1
      apply Subtype.ext
      have hmem : c ∈ N := (QuotientGroup.eq_one_iff _).mp hc1
      have hinf : c ∈ N ⊓ commutator A := ⟨hmem, hc⟩
      rw [hdisj_comm, Subgroup.mem_bot] at hinf
      exact hinf
    have hrange : fC.range = commutator (A ⧸ N) := by
      rw [MonoidHom.range_eq_map, show fC = (QuotientGroup.mk' N).comp (commutator A).subtype
        from rfl, ← Subgroup.map_map, Subgroup.map_top, Subgroup.range_subtype, hmap]
    let eC : ↥(commutator A) ≃* ↥(commutator (A ⧸ N)) :=
      (MulEquiv.ofBijective fC.rangeRestrict ⟨fun x y h ↦ hfC_inj (congrArg Subtype.val h),
        fC.rangeRestrict_surjective⟩).trans (MulEquiv.subgroupCongr hrange)
    rw [← Nat.card_congr eC.toEquiv, hcomm]
  have hqa_ne : qa ≠ 1 := by
    intro h1
    have hcyc : IsCyclic (A ⧸ N) := by
      rw [isCyclic_iff_exists_zpowers_eq_top]
      refine ⟨qb, eq_top_iff.mpr fun z _ ↦ ?_⟩
      have hle : (⊤ : Subgroup (A ⧸ N)) ≤ Subgroup.zpowers qb := by
        rw [← hQ_gen, Subgroup.closure_le]
        rintro t (rfl | rfl)
        · rw [h1]; exact one_mem _
        · exact Subgroup.mem_zpowers qb
      exact hle (Subgroup.mem_top z)
    have : IsMulCommutative (A ⧸ N) := hcyc.isMulCommutative
    have hbot : commutator (A ⧸ N) = ⊥ := _root_.commutator_eq_bot (A ⧸ N)
    rw [hbot, Subgroup.card_bot] at hQ_comm
    have hge4 : 4 ≤ 2 ^ (k - 1) := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hqb_ne : qb ≠ 1 := by
    intro h1
    have hcyc : IsCyclic (A ⧸ N) := by
      rw [isCyclic_iff_exists_zpowers_eq_top]
      refine ⟨qa, eq_top_iff.mpr fun z _ ↦ ?_⟩
      have hle : (⊤ : Subgroup (A ⧸ N)) ≤ Subgroup.zpowers qa := by
        rw [← hQ_gen, Subgroup.closure_le]
        rintro t (rfl | rfl)
        · exact Subgroup.mem_zpowers qa
        · rw [h1]; exact one_mem _
      exact hle (Subgroup.mem_top z)
    have : IsMulCommutative (A ⧸ N) := hcyc.isMulCommutative
    have hbot : commutator (A ⧸ N) = ⊥ := _root_.commutator_eq_bot (A ⧸ N)
    rw [hbot, Subgroup.card_bot] at hQ_comm
    have hge4 : 4 ≤ 2 ^ (k - 1) := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  let eD : DihedralGroup (orderOf (qa * qb)) ≃* (A ⧸ N) :=
    TauCeti.dihedralGroupMulEquiv hqa2 hqb2 hqa_ne hqb_ne rfl hQ_gen
  have hQ2 : IsPGroup 2 (A ⧸ N) := hA2.to_quotient N
  have hD2 : IsPGroup 2 (DihedralGroup (orderOf (qa * qb))) :=
    hQ2.of_surjective eD.symm.toMonoidHom eD.symm.surjective
  have hord_pos : 0 < orderOf (qa * qb) := orderOf_pos _
  have hne_one : orderOf (qa * qb) ≠ 1 := by
    intro h1
    have hqab1 : qa * qb = 1 := orderOf_eq_one_iff.mp h1
    have hqb_eq : qb = qa := (eq_inv_of_mul_eq_one_right hqab1).trans
      (inv_eq_of_mul_eq_one_right hqa2)
    have hcyc : IsCyclic (A ⧸ N) := by
      rw [isCyclic_iff_exists_zpowers_eq_top]
      refine ⟨qa, eq_top_iff.mpr fun z _ ↦ ?_⟩
      have hle : (⊤ : Subgroup (A ⧸ N)) ≤ Subgroup.zpowers qa := by
        rw [← hQ_gen, hqb_eq, Subgroup.closure_le]
        rintro t (rfl | rfl) <;> exact Subgroup.mem_zpowers qa
      exact hle (Subgroup.mem_top z)
    have : IsMulCommutative (A ⧸ N) := hcyc.isMulCommutative
    have hbot : commutator (A ⧸ N) = ⊥ := _root_.commutator_eq_bot (A ⧸ N)
    rw [hbot, Subgroup.card_bot] at hQ_comm
    have hge4 : 4 ≤ 2 ^ (k - 1) := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have : NeZero (orderOf (qa * qb)) := ⟨hord_pos.ne'⟩
  have : Finite (DihedralGroup (orderOf (qa * qb))) := inferInstance
  have hdvd_card : orderOf (qa * qb) ∣ Nat.card (DihedralGroup (orderOf (qa * qb))) := by
    rw [DihedralGroup.nat_card]; exact dvd_mul_left _ _
  have heven_ord : Even (orderOf (qa * qb)) := by
    obtain ⟨u, hu⟩ := hD2.exists_card_eq
    rw [hu] at hdvd_card
    obtain ⟨t, _, ht⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd_card
    rcases t with _ | t
    · exact absurd ht (by simpa using hne_one)
    · rw [ht, pow_succ']; exact even_two_mul _
  obtain ⟨r, hr⟩ := even_iff_two_dvd.mp heven_ord
  have hr_eq : r = 2 ^ (k - 1) := by
    have hcomm_map :
        (commutator (DihedralGroup (orderOf (qa * qb)))).map eD.toMonoidHom =
          commutator (A ⧸ N) :=
      _root_.map_commutator_of_surjective eD.surjective
    have hmap : Nat.card (commutator (DihedralGroup (orderOf (qa * qb)))) =
        Nat.card (commutator (A ⧸ N)) := by
      rw [← hcomm_map]
      exact Nat.card_congr (Subgroup.equivMapOfInjective (commutator _) eD.toMonoidHom
        eD.injective).toEquiv
    rw [hr, DihedralGroup.natCard_commutator_mul_two, hQ_comm] at hmap
    exact hmap
  have hQ_card : Nat.card (A ⧸ N) = 2 ^ (k + 1) := by
    rw [← Nat.card_congr eD.toEquiv, DihedralGroup.nat_card, hr, hr_eq,
      show 2 * 2 ^ (k - 1) = 2 ^ k by
        have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel (by omega)
        rw [mul_comm, ← pow_succ, hk1],
      pow_succ']
  have hA_card : Nat.card A = Nat.card ↥(groupG k m n) := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup N, hQ_card, hN_card,
      natCard_groupG hk hmk hnm, ← pow_add, ← pow_add]
    congr 1; omega
  have hφ_bij : Function.Bijective φ :=
    bij_of_surj_of_card_le hφ_surj (by rw [hA_card])
  exact ⟨(MulEquiv.ofBijective φ hφ_bij).symm⟩

/-- Literal un-repaired counterexample group for `\label{lem:group-relations-reverse}`:
$A_0 = \langle (t_K, c),\, (s_K, c^{2^{n-m}}) \rangle \le K_k \times C_{2^n}$. It satisfies every
literal hypothesis of `\label{lem:group-relations-reverse}` without $\langle a^2 \rangle \cap
\langle b^2 \rangle = 1$, yet $|A_0| \le 2^{n+k+1} < 2^{n+m+k-1} = |G|$ when $m \ge 3$, so
$A_0 \not\cong G$. -/
@[expose] def CounterexampleLitLemma3 (k m n : ℕ) : Subgroup (K k × C n) :=
  Subgroup.closure { (tK k, cGen n), (sK k, cGen n ^ 2 ^ (n - m)) }

/-- First generator $a_0 = (t_K, c)$ of `CounterexampleLitLemma3`. -/
@[expose] def counterGenA (k m n : ℕ) : ↥(CounterexampleLitLemma3 k m n) :=
  ⟨(tK k, cGen n), Subgroup.subset_closure (by simp)⟩

/-- Second generator $b_0 = (s_K, c^{2^{n-m}})$ of `CounterexampleLitLemma3`. -/
@[expose] def counterGenB (k m n : ℕ) : ↥(CounterexampleLitLemma3 k m n) :=
  ⟨(sK k, cGen n ^ 2 ^ (n - m)), Subgroup.subset_closure (by simp)⟩

/-- `CounterexampleLitLemma3` is a $2$-group generated by `counterGenA` and `counterGenB`. -/
theorem counterexampleLitLemma3_isPGroup_and_closure (k m n : ℕ) :
    IsPGroup 2 ↥(CounterexampleLitLemma3 k m n) ∧
      Subgroup.closure ({counterGenA k m n, counterGenB k m n} :
        Set ↥(CounterexampleLitLemma3 k m n)) = ⊤ := by
  have hk0 : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
  have hn0 : NeZero (2 ^ n) := ⟨pow_ne_zero n (by decide)⟩
  have hP : IsPGroup 2 (K k × C n) := IsPGroup.of_card (n := k + 1 + n) (by
    rw [Nat.card_prod, DihedralGroup.nat_card, Nat.card_congr Multiplicative.toAdd,
      Nat.card_zmod]; ring)
  refine ⟨hP.to_subgroup _, ?_⟩
  rw [← Subgroup.map_subtype_inj, Subgroup.map_top, Subgroup.range_subtype, MonoidHom.map_closure]
  simp only [Set.image_insert_eq, Set.image_singleton, Subgroup.coe_subtype]; rfl

/-- `counterGenA` and `counterGenB` have orders $2^n$ and $2^m$ and central squares,
$|A_0'| = 2^{k-1}$, and $\langle a_0^2, b_0^2 \rangle \cap A_0' = 1$, yet $A_0 \not\cong G$
for all $n > m \ge k \ge 3$. -/
theorem counterexampleLitLemma3_satisfies_literal_and_not_mulEquiv {k m n : ℕ}
    (hk : 3 ≤ k) (hmk : k ≤ m) (hnm : m < n) :
    orderOf (counterGenA k m n) = 2 ^ n ∧
      orderOf (counterGenB k m n) = 2 ^ m ∧
      counterGenA k m n ^ 2 ∈ Subgroup.center ↥(CounterexampleLitLemma3 k m n) ∧
      counterGenB k m n ^ 2 ∈ Subgroup.center ↥(CounterexampleLitLemma3 k m n) ∧
      Nat.card ↥(commutator ↥(CounterexampleLitLemma3 k m n)) = 2 ^ (k - 1) ∧
      Subgroup.closure ({counterGenA k m n ^ 2, counterGenB k m n ^ 2} :
        Set ↥(CounterexampleLitLemma3 k m n)) ⊓
          commutator ↥(CounterexampleLitLemma3 k m n) = ⊥ ∧
      IsEmpty (↥(CounterexampleLitLemma3 k m n) ≃* ↥(groupG k m n)) := by
  have ha_ord : orderOf (counterGenA k m n) = 2 ^ n := by
    rw [← orderOf_injective (CounterexampleLitLemma3 k m n).subtype Subtype.coe_injective]
    change orderOf (tK k, cGen n) = 2 ^ n
    rw [Prod.orderOf, orderOf_cGen, orderOf_tK]; exact Nat.lcm_eq_right (dvd_pow_self 2 (by omega))
  have hb_ord : orderOf (counterGenB k m n) = 2 ^ m := by
    rw [← orderOf_injective (CounterexampleLitLemma3 k m n).subtype Subtype.coe_injective]
    change orderOf (sK k, cGen n ^ 2 ^ (n - m)) = 2 ^ m
    have hdiv : 2 ^ n / 2 ^ (n - m) = 2 ^ m := by
      rw [Nat.div_eq_of_eq_mul_left (pow_pos (by decide) _)
        (by rw [← pow_add, Nat.add_sub_cancel' hnm.le])]
    rw [Prod.orderOf, orderOf_pow, orderOf_cGen,
      Nat.gcd_eq_right (pow_dvd_pow 2 (by omega)), hdiv, orderOf_sK]
    exact Nat.lcm_eq_right (dvd_pow_self 2 (by omega))
  have ha2_eq : ((counterGenA k m n ^ 2 : ↥(CounterexampleLitLemma3 k m n)) : K k × C n) =
      (1, cGen n ^ 2) := by
    change (tK k, cGen n) ^ 2 = (1, cGen n ^ 2); exact Prod.ext (tK_sq k) rfl
  have hb2_eq : ((counterGenB k m n ^ 2 : ↥(CounterexampleLitLemma3 k m n)) : K k × C n) =
      (1, (cGen n ^ 2 ^ (n - m)) ^ 2) := by
    change (sK k, cGen n ^ 2 ^ (n - m)) ^ 2 = (1, (cGen n ^ 2 ^ (n - m)) ^ 2)
    exact Prod.ext (sK_sq k) rfl
  have ha2_cent : counterGenA k m n ^ 2 ∈ Subgroup.center ↥(CounterexampleLitLemma3 k m n) := by
    rw [Subgroup.mem_center_iff]; intro x; apply Subtype.ext
    rw [Subgroup.coe_mul, Subgroup.coe_mul, ha2_eq]; exact Prod.ext (by simp) (mul_comm _ _)
  have hb2_cent : counterGenB k m n ^ 2 ∈ Subgroup.center ↥(CounterexampleLitLemma3 k m n) := by
    rw [Subgroup.mem_center_iff]; intro x; apply Subtype.ext
    rw [Subgroup.coe_mul, Subgroup.coe_mul, hb2_eq]; exact Prod.ext (by simp) (mul_comm _ _)
  have hcomm_ts : ⁅tK k, sK k⁆ = rK k ^ 2 := by
    rw [commutatorElement_def, tK_def, sK_def, rK_def, sq]
    simp only [DihedralGroup.inv_sr, DihedralGroup.sr_mul_sr, DihedralGroup.r_mul_r,
      DihedralGroup.r_mul_sr]
    congr 1; ring
  have hcomm_eq : (commutator ↥(CounterexampleLitLemma3 k m n)).map
      (CounterexampleLitLemma3 k m n).subtype = Subgroup.zpowers (rK k ^ 2, (1 : C n)) := by
    have hr2_in : (rK k ^ 2, (1 : C n)) ∈
        (commutator ↥(CounterexampleLitLemma3 k m n)).map
          (CounterexampleLitLemma3 k m n).subtype :=
      ⟨⁅counterGenA k m n, counterGenB k m n⁆,
        Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _),
        Prod.ext hcomm_ts (by simp [commutatorElement_def])⟩
    refine le_antisymm ?_ (Subgroup.zpowers_le.mpr hr2_in)
    rw [Subgroup.map_subtype_commutator]
    refine (Subgroup.commutator_mono (le_top : CounterexampleLitLemma3 k m n ≤ ⊤) le_top).trans ?_
    rw [← _root_.commutator_def]
    have hprod : commutator (K k × C n) = (commutator (K k)).prod (commutator (C n)) := by
      rw [_root_.commutator_def, ← Subgroup.top_prod_top, Subgroup.commutator_prod_prod]; rfl
    rw [hprod, _root_.commutator_eq_bot (C n), DihedralGroup.commutator_eq_zpowers_r_two]
    rintro ⟨gK, gC⟩ ⟨⟨a, ha⟩, hgC⟩
    have hgC1 : gC = 1 := by simpa using hgC
    subst hgC1
    refine ⟨a, Prod.ext ?_ (by simp)⟩
    change (rK k ^ 2) ^ a = gK
    have ha' : DihedralGroup.r ((2 : ZMod (2 ^ k)) * (a : ZMod (2 ^ k))) = gK := by
      simpa [DihedralGroup.r_zpow] using ha
    rw [rK_def, sq, DihedralGroup.r_mul_r, show (1 : ZMod (2 ^ k)) + 1 = 2 by ring,
      DihedralGroup.r_zpow]
    exact ha'
  have hcomm_card : Nat.card ↥(commutator ↥(CounterexampleLitLemma3 k m n)) = 2 ^ (k - 1) := by
    rw [Nat.card_congr (Subgroup.equivMapOfInjective _
        (CounterexampleLitLemma3 k m n).subtype Subtype.coe_injective).toEquiv, hcomm_eq,
      Nat.card_zpowers, Prod.orderOf, orderOf_one, Nat.lcm_one_right, orderOf_rK_sq (by omega)]
  have hdisj : Subgroup.closure ({counterGenA k m n ^ 2, counterGenB k m n ^ 2} :
        Set ↥(CounterexampleLitLemma3 k m n)) ⊓
      commutator ↥(CounterexampleLitLemma3 k m n) = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hx_sq, hx_comm⟩
    have hx_fst : (x : K k × C n).1 = 1 := by
      have hle : Subgroup.closure ({counterGenA k m n ^ 2, counterGenB k m n ^ 2} :
            Set ↥(CounterexampleLitLemma3 k m n)) ≤
          Subgroup.comap ((CounterexampleLitLemma3 k m n).subtype)
            (Subgroup.comap (MonoidHom.fst (K k) (C n)) ⊥) := by
        rw [Subgroup.closure_le]
        rintro g (rfl | rfl)
        · change ((counterGenA k m n ^ 2 : ↥(CounterexampleLitLemma3 k m n)) : K k × C n).1 = 1
          rw [ha2_eq]
        · change ((counterGenB k m n ^ 2 : ↥(CounterexampleLitLemma3 k m n)) : K k × C n).1 = 1
          rw [hb2_eq]
      exact hle hx_sq
    have hx_snd : (x : K k × C n).2 = 1 := by
      have hmem : (x : K k × C n) ∈ (commutator ↥(CounterexampleLitLemma3 k m n)).map
          (CounterexampleLitLemma3 k m n).subtype := ⟨x, hx_comm, rfl⟩
      rw [hcomm_eq] at hmem
      obtain ⟨i, hi⟩ := hmem
      rw [← hi]; simp
    exact Subgroup.mem_bot.mpr (Subtype.ext (Prod.ext hx_fst hx_snd))
  have hempty : IsEmpty (↥(CounterexampleLitLemma3 k m n) ≃* ↥(groupG k m n)) := by
    refine ⟨fun e ↦ ?_⟩
    have hcard_eq := Nat.card_congr e.toEquiv
    have hcard_le : Nat.card ↥(CounterexampleLitLemma3 k m n) ≤ Nat.card (K k × C n) :=
      Nat.card_le_card_of_injective (CounterexampleLitLemma3 k m n).subtype Subtype.coe_injective
    have hk0 : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
    have hn0 : NeZero (2 ^ n) := ⟨pow_ne_zero n (by decide)⟩
    have hKC : Nat.card (K k × C n) = 2 ^ (n + k + 1) := by
      rw [Nat.card_prod, DihedralGroup.nat_card, Nat.card_congr Multiplicative.toAdd,
        Nat.card_zmod]
      ring
    rw [hcard_eq, natCard_groupG hk hmk hnm, hKC] at hcard_le
    have hexp := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hcard_le
    omega
  exact ⟨ha_ord, hb_ord, ha2_cent, hb2_cent, hcomm_card, hdisj, hempty⟩
end Recognition
end Papers.arxiv_2406_01810
end
