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

public import PaperLib.Algebra.MonoidAlgebra.Jennings
public import Papers.arxiv_2406_01810.Presentations

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import TauCeti.Algebra.MonoidAlgebra.Basic

/-!
# Group-Algebra Unit Construction for $\tilde{\beta} = \zeta + \tilde{x}(1 + z)$

We develop the general modular group-algebra unit construction inside $F[H]$ over any field $F$
of characteristic $2$ for $3 \le k \le m < n$: for any central unit $\zeta \in Z(F[H])^\times$ of
augmentation $1$ satisfying $\zeta^{2^{m-1}} = 1$ and any $\tilde{x} \in H$ satisfying
$z^{\tilde{x}} \ne z$, the element $\tilde{\beta} = \zeta + \tilde{x}(1 + z)$ is a unit of $F[H]$
whose square is central, whose multiplicative order is $2^m$, and which together with $x \in H$
generates a unit subgroup $\langle x, \tilde{\beta} \rangle \le (F[H])^\times$ isomorphic to $G$.

## Main declarations

* `Papers.«arxiv-2406.01810».dSqH`, `Papers.«arxiv-2406.01810».dSqUnit`,
  `Papers.«arxiv-2406.01810».xUnit`, `Papers.«arxiv-2406.01810».tildeBetaElem`,
  `Papers.«arxiv-2406.01810».tildeBetaUnit`, `Papers.«arxiv-2406.01810».tildeBetaGroupG`: the
  central element $d^2 \in H$, generator unit $x$, and unit subgroup
  $\langle x, \tilde{\beta} \rangle \le (F[H])^\times$.
* `Papers.«arxiv-2406.01810».tildeBetaElem_sq_mem_center`,
  `Papers.«arxiv-2406.01810».orderOf_tildeBetaUnit_of_pow`,
  `Papers.«arxiv-2406.01810».nonempty_mulEquiv_tildeBetaGroupG_of_pow`,
  `Papers.«arxiv-2406.01810».span_tildeBetaGroupG_of_mem_sq`,
  `Papers.«arxiv-2406.01810».algEquivOfMulEquivAndSpan`: structural isomorphism and spanning
  infrastructure for Lemma 4 and Remark 6(i)–(ii).

## Source correspondence

* `main.tex` (`arXiv:2406.01810v1`):
  * Unified unit infrastructure supporting `\label{lem:group-in-group-algebra}` and
    `\label{rem:last-remarkable}` (i)–(ii) (lines 255–325).

## Formalization notes

None (see `Papers/arxiv-2406.01810/GroupAlgebraIso.lean` for the Lemma 4(i) order erratum).
-/

public section

open Subgroup
open scoped commutatorElement

namespace Papers.arxiv_2406_01810

private abbrev AlgH (F : Type*) [CommSemiring F] (k m n : ℕ) : Type _ :=
  MonoidAlgebra F ↥(groupH k m n)

/-! ### 1. Group-Algebra Generators and $\tilde{\beta} = \zeta + \tilde{x}(1 + z)$ -/

section Definitions

/-- The element $d^2 = (1, 1, d_{\mathrm{gen}}^2)$ lies in `groupH k m n` via $z^x z = d^2$. -/
theorem dElem_sq_mem_groupH (k m n : ℕ) : dElem k m n ^ 2 ∈ groupH k m n := by
  have heq : dElem k m n ^ 2 = (xElem k m n)⁻¹ * zElem k m n * xElem k m n * zElem k m n :=
    prod3_ext (by simp [tK_def, rK_def, sq]) (by simp [sq]) (by simp [sq])
  rw [heq]
  exact mul_mem (mul_mem (mul_mem (inv_mem (xElem_mem_groupH k m n)) (zElem_mem_groupH k m n))
    (xElem_mem_groupH k m n)) (zElem_mem_groupH k m n)

/-- Central element $d^2 \in H$. -/
def dSqH (k m n : ℕ) : ↥(groupH k m n) := ⟨dElem k m n ^ 2, dElem_sq_mem_groupH k m n⟩

/-- Unfolding equation for `dSqH`. -/
theorem dSqH_def (k m n : ℕ) : dSqH k m n = ⟨dElem k m n ^ 2, dElem_sq_mem_groupH k m n⟩ := by rfl

/-- Coercion of `dSqH` to `AmbientGroup`. -/
@[simp] theorem coe_dSqH (k m n : ℕ) :
    (dSqH k m n : AmbientGroup k m n) = dElem k m n ^ 2 := by rfl

/-- Order of `dSqH k m n` equals $2^{m-1}$ for $m \ge 1$. -/
theorem orderOf_dSqH {k m n : ℕ} (hm : 1 ≤ m) : orderOf (dSqH k m n) = 2 ^ (m - 1) := by
  rw [← orderOf_injective (groupH k m n).subtype Subtype.coe_injective]
  change orderOf (dElem k m n ^ 2) = 2 ^ (m - 1)
  have heq : dElem k m n ^ 2 = ((1 : K k), (1 : C n), dGen m ^ 2) :=
    prod3_ext (by simp [sq]) (by simp [sq]) (by simp [sq])
  rw [heq, Prod.orderOf, Prod.orderOf, orderOf_one, orderOf_one, orderOf_dGen_sq hm]
  simp [Nat.lcm_one_left]

/-- The generator $x \in H$ viewed as a unit of $F[H]$. -/
noncomputable def xUnit (F : Type*) [CommSemiring F] (k m n : ℕ) :
    (MonoidAlgebra F ↥(groupH k m n))ˣ :=
  (MonoidAlgebra.of F ↥(groupH k m n)).toHomUnits (xH k m n)

/-- Unfolding equation for `xUnit`. -/
theorem xUnit_def (F : Type*) [CommSemiring F] (k m n : ℕ) :
    xUnit F k m n = (MonoidAlgebra.of F ↥(groupH k m n)).toHomUnits (xH k m n) := by rfl

/-- Coercion of `xUnit` to `MonoidAlgebra F ↥(groupH k m n)`. -/
@[simp] theorem coe_xUnit (F : Type*) [CommSemiring F] (k m n : ℕ) :
    ((xUnit F k m n : (MonoidAlgebra F ↥(groupH k m n))ˣ) :
      MonoidAlgebra F ↥(groupH k m n)) = MonoidAlgebra.single (xH k m n) 1 := by rfl

/-- Central unit $d^2 \in (F[H])^\times$ corresponding to `dSqH`. -/
noncomputable def dSqUnit (F : Type*) [CommSemiring F] (k m n : ℕ) :
    (MonoidAlgebra F ↥(groupH k m n))ˣ :=
  (MonoidAlgebra.of F ↥(groupH k m n)).toHomUnits (dSqH k m n)

/-- Unfolding equation for `dSqUnit`. -/
theorem dSqUnit_def (F : Type*) [CommSemiring F] (k m n : ℕ) :
    dSqUnit F k m n = (MonoidAlgebra.of F ↥(groupH k m n)).toHomUnits (dSqH k m n) := by rfl

/-- Coercion of `dSqUnit` to `MonoidAlgebra F ↥(groupH k m n)`. -/
@[simp] theorem coe_dSqUnit (F : Type*) [CommSemiring F] (k m n : ℕ) :
    ((dSqUnit F k m n : (MonoidAlgebra F ↥(groupH k m n))ˣ) :
      MonoidAlgebra F ↥(groupH k m n)) = MonoidAlgebra.single (dSqH k m n) 1 := by rfl

/-- General Remark 6(i) element $\tilde{\beta} = \zeta + \tilde{x}(1 + z) \in F[H]$. -/
noncomputable def tildeBetaElem {F : Type*} [CommSemiring F] {k m n : ℕ}
    (ζ : (MonoidAlgebra F ↥(groupH k m n))ˣ) (xTilde : ↥(groupH k m n)) :
    MonoidAlgebra F ↥(groupH k m n) :=
  (ζ : MonoidAlgebra F ↥(groupH k m n)) +
    MonoidAlgebra.single xTilde 1 * (1 + MonoidAlgebra.single (zH k m n) 1)

/-- Unfolding equation for `tildeBetaElem`. -/
theorem tildeBetaElem_def {F : Type*} [CommSemiring F] {k m n : ℕ}
    (ζ : (MonoidAlgebra F ↥(groupH k m n))ˣ) (xTilde : ↥(groupH k m n)) :
    tildeBetaElem ζ xTilde = (ζ : MonoidAlgebra F ↥(groupH k m n)) +
      MonoidAlgebra.single xTilde 1 * (1 + MonoidAlgebra.single (zH k m n) 1) := by rfl

/-- Over any field $F$ of characteristic $2$, `tildeBetaElem ζ xTilde` is a unit of $F[H]$. -/
theorem isUnit_tildeBetaElem {F : Type*} [Field F] [CharP F 2] {k m n : ℕ}
    (ζ : (MonoidAlgebra F ↥(groupH k m n))ˣ) (xTilde : ↥(groupH k m n)) :
    IsUnit (tildeBetaElem ζ xTilde) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h11 : (1 : F) + 1 = 0 := by
    rw [← Nat.cast_one, ← Nat.cast_add]; exact CharP.cast_eq_zero F 2
  have hζ := (MonoidAlgebra.isUnit_iff_augmentation_ne_zero (isPGroup_groupH k m n) _).mp ζ.isUnit
  rw [MonoidAlgebra.isUnit_iff_augmentation_ne_zero (isPGroup_groupH k m n)]
  simpa [tildeBetaElem, h11] using hζ

/-- The unit $\tilde{\beta} \in (F[H])^\times$ corresponding to `tildeBetaElem`. -/
noncomputable def tildeBetaUnit {F : Type*} [Field F] [CharP F 2] {k m n : ℕ}
    (ζ : (MonoidAlgebra F ↥(groupH k m n))ˣ) (xTilde : ↥(groupH k m n)) :
    (MonoidAlgebra F ↥(groupH k m n))ˣ :=
  (isUnit_tildeBetaElem ζ xTilde).unit

/-- Coercion of `tildeBetaUnit` to `MonoidAlgebra F ↥(groupH k m n)`. -/
@[simp] theorem coe_tildeBetaUnit {F : Type*} [Field F] [CharP F 2] {k m n : ℕ}
    (ζ : (MonoidAlgebra F ↥(groupH k m n))ˣ) (xTilde : ↥(groupH k m n)) :
    ((tildeBetaUnit ζ xTilde : (MonoidAlgebra F ↥(groupH k m n))ˣ) :
      MonoidAlgebra F ↥(groupH k m n)) = tildeBetaElem ζ xTilde :=
  (isUnit_tildeBetaElem ζ xTilde).unit_spec

/-- The Remark 6(i) unit subgroup $\langle x, \tilde{\beta} \rangle \le (F[H])^\times$. -/
noncomputable def tildeBetaGroupG {F : Type*} [Field F] [CharP F 2] {k m n : ℕ}
    (ζ : (MonoidAlgebra F ↥(groupH k m n))ˣ) (xTilde : ↥(groupH k m n)) :
    Subgroup (MonoidAlgebra F ↥(groupH k m n))ˣ :=
  Subgroup.closure {xUnit F k m n, tildeBetaUnit ζ xTilde}

/-- Unfolding equation for `tildeBetaGroupG`. -/
theorem tildeBetaGroupG_def {F : Type*} [Field F] [CharP F 2] {k m n : ℕ}
    (ζ : (MonoidAlgebra F ↥(groupH k m n))ˣ) (xTilde : ↥(groupH k m n)) :
    tildeBetaGroupG ζ xTilde = Subgroup.closure {xUnit F k m n, tildeBetaUnit ζ xTilde} := by rfl

end Definitions

/-! ### 2. Characteristic-2 Algebra Identities and `groupH` Structure Helpers -/

section Helpers

private lemma two_eq_zero_alg {F A : Type*} [CommRing F] [CharP F 2] [Ring A] [Algebra F A] :
    (2 : A) = 0 := by
  rw [← map_ofNat (algebraMap F A) 2]
  exact (congrArg (algebraMap F A) (CharP.cast_eq_zero F 2)).trans (map_zero _)

private lemma add_self_alg {F A : Type*} [CommRing F] [CharP F 2] [Ring A] [Algebra F A]
    (a : A) : a + a = 0 := by rw [← two_mul, two_eq_zero_alg (F := F), zero_mul]

private lemma neg_eq_self_alg {F A : Type*} [CommRing F] [CharP F 2] [Ring A] [Algebra F A]
    (a : A) : -a = a := neg_eq_iff_add_eq_zero.mpr (add_self_alg (F := F) a)

private lemma sub_eq_add_alg {F A : Type*} [CommRing F] [CharP F 2] [Ring A] [Algebra F A]
    (a b : A) : a - b = a + b := by rw [sub_eq_add_neg, neg_eq_self_alg (F := F)]

private lemma commute_add_sq_alg {F A : Type*} [CommRing F] [CharP F 2] [Ring A] [Algebra F A]
    {a b : A} (h : Commute a b) : (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  rw [sq, mul_add, add_mul, add_mul, h.eq, ← sq, ← sq]
  calc a ^ 2 + b * a + (b * a + b ^ 2) = a ^ 2 + ((b * a + b * a) + b ^ 2) := by abel
    _ = a ^ 2 + b ^ 2 := by rw [add_self_alg (F := F), zero_add]

private lemma commute_add_two_pow_alg {F A : Type*} [CommRing F] [CharP F 2] [Ring A]
    [Algebra F A] {a b : A} (h : Commute a b) (j : ℕ) :
    (a + b) ^ (2 ^ j) = a ^ (2 ^ j) + b ^ (2 ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, pow_mul, ih, commute_add_sq_alg (F := F) ((h.pow_left _).pow_right _),
      ← pow_mul, ← pow_mul, ← pow_succ]

private lemma sub_one_two_pow_alg {F A : Type*} [CommRing F] [CharP F 2] [Ring A] [Algebra F A]
    (a : A) (j : ℕ) : (a - 1) ^ (2 ^ j) = a ^ (2 ^ j) - 1 := by
  rw [sub_eq_add_alg (F := F), sub_eq_add_alg (F := F),
    commute_add_two_pow_alg (F := F) (Commute.one_right a) j, one_pow]

private lemma coeff_add_apply {R M : Type*} [Semiring R] (x y : MonoidAlgebra R M) (g : M) :
    (x + y).coeff g = x.coeff g + y.coeff g := by rw [MonoidAlgebra.coeff_add, Finsupp.add_apply]

private lemma coeff_single_eq {R M : Type*} [Semiring R] [DecidableEq M] (g h : M) (r : R) :
    (MonoidAlgebra.single g r).coeff h = if g = h then r else 0 := by
  rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- Product of two elements in the kernel of augmentation lies in the square of the kernel. -/
theorem ideal_ker_mul_mem_sq {F G : Type*} [CommRing F] [Group G] {x y : MonoidAlgebra F G}
    (hx : x ∈ RingHom.ker (MonoidAlgebra.augmentation F G))
    (hy : y ∈ RingHom.ker (MonoidAlgebra.augmentation F G)) :
    x * y ∈ (RingHom.ker (MonoidAlgebra.augmentation F G)) ^ 2 := by
  let I := RingHom.ker (MonoidAlgebra.augmentation F G)
  rw [show (2 : ℕ) = 1 + 1 from rfl, Ideal.IsTwoSided.pow_add (I := I) 1 1, Submodule.pow_one]
  exact Ideal.mul_mem_mul hx hy

/-- Canonical group-to-units map into `(F[G])ˣ` is injective for nontrivial `F`. -/
theorem ofHomUnits_injective (F : Type*) [CommSemiring F] [Nontrivial F]
    (G : Type*) [Group G] : Function.Injective ((MonoidAlgebra.of F G).toHomUnits) := fun _ _ h ↦
  MonoidAlgebra.single_left_injective one_ne_zero (congrArg Units.val h)

private lemma orderOf_xUnit (F : Type*) [CommSemiring F] [Nontrivial F] {k m n : ℕ}
    (hn : 1 ≤ n) : orderOf (xUnit F k m n) = 2 ^ n := by
  rw [xUnit_def, orderOf_injective _ (ofHomUnits_injective F _), orderOf_xH hn]

/-- Coercion of `uH k m n` to `AmbientGroup k m n`. -/
theorem coe_uH_eq (k m n : ℕ) :
    (uH k m n : AmbientGroup k m n) = (DihedralGroup.r (-2), 1, 1) := by
  change (((tElem k m n * sElem k m n) ^ 2)⁻¹ : AmbientGroup k m n) = _
  rw [tElem_mul_sElem]
  refine prod3_ext ?_ (by simp [sq]) (by simp [sq])
  simp only [Prod.fst_inv, sq, Prod.fst_mul, rElem_eq, rK_def, DihedralGroup.r_mul_r,
    DihedralGroup.inv_r]
  congr 1; ring

private lemma exists_sr_fst_of_conj_zH_ne {k m n : ℕ} {xTilde : ↥(groupH k m n)}
    (hx : xTilde⁻¹ * zH k m n * xTilde ≠ zH k m n) :
    ∃ i : ZMod (2 ^ k), (xTilde : AmbientGroup k m n).1 = DihedralGroup.sr i := by
  rcases h1 : (xTilde : AmbientGroup k m n).1 with i | i
  · refine absurd (Subtype.ext (prod3_ext ?_ ?_ ?_)) hx
    · simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_zH, Prod.fst_mul, Prod.fst_inv, h1,
        zElem_eq, rK_def, DihedralGroup.inv_r, DihedralGroup.r_mul_r]
      congr 1; ring
    · simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_zH, Prod.snd_mul, Prod.fst_mul,
        Prod.snd_inv, Prod.fst_inv, zElem_eq]
      group
    · simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_zH, Prod.snd_mul, Prod.snd_inv, zElem_eq]
      exact (mul_right_comm _ _ _).trans (by simp)
  · exact ⟨i, rfl⟩

private lemma conj_zH_eq_of_conj_zH_ne {k m n : ℕ} {xTilde : ↥(groupH k m n)}
    (hx : xTilde⁻¹ * zH k m n * xTilde ≠ zH k m n) :
    xTilde⁻¹ * zH k m n * xTilde = (xH k m n)⁻¹ * zH k m n * xH k m n := by
  obtain ⟨i, hi⟩ := exists_sr_fst_of_conj_zH_ne hx
  refine Subtype.ext (prod3_ext ?_ ?_ ?_)
  · simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_xH, coe_zH, Prod.fst_mul, Prod.fst_inv, hi,
      xElem_eq, zElem_eq, tK_def, rK_def, DihedralGroup.inv_sr, DihedralGroup.sr_mul_r,
      DihedralGroup.sr_mul_sr]
    congr 1; ring
  · simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_xH, coe_zH, Prod.snd_mul, Prod.fst_mul,
      Prod.snd_inv, Prod.fst_inv, xElem_eq, zElem_eq]
    group
  · simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_xH, coe_zH, Prod.snd_mul, Prod.snd_inv,
      xElem_eq, zElem_eq, inv_one, one_mul, mul_one]
    exact (mul_right_comm _ _ _).trans (by simp)

/-- Any element of `groupH k m n` commuting with `zH k m n` has rotation $K$-component. -/
theorem fst_eq_r_of_commute_zH {k m n : ℕ} (hk : 2 ≤ k) {g : ↥(groupH k m n)}
    (h : g⁻¹ * zH k m n * g = zH k m n) :
    ∃ i : ZMod (2 ^ k), (g : AmbientGroup k m n).1 = DihedralGroup.r i := by
  rcases h1 : (g : AmbientGroup k m n).1 with i | i
  · exact ⟨i, rfl⟩
  · exfalso
    have hf := congrArg (fun u : ↥(groupH k m n) ↦ (u : AmbientGroup k m n).1) h
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_zH, Prod.fst_mul, Prod.fst_inv, h1,
      zElem_eq, rK_def, DihedralGroup.inv_sr, DihedralGroup.sr_mul_r,
      DihedralGroup.sr_mul_sr] at hf
    have hinj := DihedralGroup.r.inj hf
    have hr2 : rK k ^ 2 = 1 := by
      rw [rK_def, sq, DihedralGroup.r_mul_r,
        show (1 : ZMod (2 ^ k)) + 1 = 0 by linear_combination -hinj, DihedralGroup.r_zero]
    have hord := orderOf_rK_sq (k := k) (by omega)
    rw [hr2, orderOf_one] at hord
    have hge : 2 ^ 1 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    omega

/-- In `groupH k m n` ($k \ge 2$), conjugation by $x$ moves $z$. -/
theorem xH_conj_zH_ne {k m n : ℕ} (hk : 2 ≤ k) :
    (xH k m n)⁻¹ * zH k m n * xH k m n ≠ zH k m n := fun h ↦ by
  obtain ⟨i, hi⟩ := fst_eq_r_of_commute_zH hk h
  rw [coe_xH, xElem_eq, tK_def] at hi; cases hi

/-- Elements of `groupH k m n` with trivial $K$-component lie in the center of `groupH`. -/
theorem mem_center_groupH_of_fst_eq_one {k m n : ℕ} {g : ↥(groupH k m n)}
    (hg : (g : AmbientGroup k m n).1 = 1) : g ∈ Subgroup.center ↥(groupH k m n) :=
  Subgroup.mem_center_iff.mpr fun _ ↦ Subtype.ext (prod3_ext (by simp [hg]) (mul_comm _ _)
    (mul_comm _ _))

private lemma sq_fst_eq_one_of_conj_zH_ne {k m n : ℕ} {xTilde : ↥(groupH k m n)}
    (hx : xTilde⁻¹ * zH k m n * xTilde ≠ zH k m n) :
    ((xTilde ^ 2 : ↥(groupH k m n)) : AmbientGroup k m n).1 = 1 := by
  obtain ⟨i, hi⟩ := exists_sr_fst_of_conj_zH_ne hx
  rw [Subgroup.coe_pow, Prod.pow_fst, hi, sq, DihedralGroup.sr_mul_sr, sub_self,
    DihedralGroup.r_zero]

/-- The square $x^2$ lies in the center of `groupH k m n`. -/
theorem xH_sq_mem_center (k m n : ℕ) : xH k m n ^ 2 ∈ Subgroup.center ↥(groupH k m n) :=
  mem_center_groupH_of_fst_eq_one (by rw [Subgroup.coe_pow, Prod.pow_fst, coe_xH, xElem_eq, tK_sq])

/-- The element $d^2$ lies in the center of `groupH k m n`. -/
theorem dSqH_mem_center (k m n : ℕ) : dSqH k m n ∈ Subgroup.center ↥(groupH k m n) :=
  mem_center_groupH_of_fst_eq_one (by simp)

private lemma conj_zH_mul_zH (k m n : ℕ) :
    (xH k m n)⁻¹ * zH k m n * xH k m n * zH k m n = dSqH k m n :=
  Subtype.ext (prod3_ext (by simp [tK_def, rK_def]) (by simp) (by simp [sq]))

private lemma commute_zH_conj_zH (k m n : ℕ) :
    Commute (zH k m n) ((xH k m n)⁻¹ * zH k m n * xH k m n) :=
  Subtype.ext (prod3_ext (by simp [Subgroup.coe_mul, inv_tK_mul_rK_mul_tK])
    (mul_comm _ _) (mul_comm _ _))

/-- Conjugating $z$ by $x$ inside $H$ satisfies $x^{-1} z x = z u$. -/
theorem conj_zH_eq_zH_mul_uH (k m n : ℕ) :
    (xH k m n)⁻¹ * zH k m n * xH k m n = zH k m n * uH k m n := by
  refine Subtype.ext (prod3_ext ?_ (by simp [coe_uH_eq]) (by simp [coe_uH_eq]))
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_xH, coe_zH, coe_uH_eq, Prod.fst_mul,
    Prod.fst_inv, xElem_eq, zElem_eq, inv_tK_mul_rK_mul_tK]
  rw [rK_def, DihedralGroup.inv_r, DihedralGroup.r_mul_r]
  congr 1; ring

/-- $z$ and $u = [z, x]$ commute in `groupH k m n`. -/
theorem commute_zH_uH (k m n : ℕ) : Commute (zH k m n) (uH k m n) := by
  refine Subtype.ext (prod3_ext ?_ (by simp [coe_uH_eq]) (by simp [coe_uH_eq]))
  simp only [Subgroup.coe_mul, coe_zH, coe_uH_eq, Prod.fst_mul, zElem_eq, rK_def,
    DihedralGroup.r_mul_r]
  congr 1; ring

/-- Every product element $(r^i, g_C, g_D)$ lies in `subgroupM k m n`. -/
theorem rotation_mem_subgroupM {k m n : ℕ} (i : ZMod (2 ^ k)) (gC : C n) (gD : D m) :
    (DihedralGroup.r i, gC, gD) ∈ subgroupM k m n := by
  have hr : rElem k m n ∈ subgroupM k m n := by
    rw [← tElem_mul_sElem, subgroupM_def]; exact Subgroup.subset_closure (by simp)
  have hc : cElem k m n ∈ subgroupM k m n := by
    rw [subgroupM_def]; exact Subgroup.subset_closure (by simp)
  have hd : dElem k m n ∈ subgroupM k m n := by
    rw [subgroupM_def]; exact Subgroup.subset_closure (by simp)
  rw [show (DihedralGroup.r i, gC, gD) = rElem k m n ^ (ZMod.cast i : ℤ) *
      cElem k m n ^ (ZMod.cast (Multiplicative.toAdd gC) : ℤ) *
      dElem k m n ^ (ZMod.cast (Multiplicative.toAdd gD) : ℤ) from
    prod3_ext (by simp [rK_def, DihedralGroup.r_zpow])
      (Multiplicative.toAdd.injective (by simp [cGen_def]))
      (Multiplicative.toAdd.injective (by simp [dGen_def]))]
  exact mul_mem (mul_mem (zpow_mem hr _) (zpow_mem hc _)) (zpow_mem hd _)

private lemma snd_fst_pow_two_pow_sub_one_ne_one_of_conj_zH_ne {k m n : ℕ}
    (hk : 3 ≤ k) (hmk : k ≤ m) (hnm : m < n) {xTilde : ↥(groupH k m n)}
    (hx : xTilde⁻¹ * zH k m n * xTilde ≠ zH k m n) :
    ((xTilde ^ (2 ^ (m - 1)) : ↥(groupH k m n)) : AmbientGroup k m n).2.1 ≠ 1 := by
  obtain ⟨i, hi⟩ := exists_sr_fst_of_conj_zH_ne hx
  let h : AmbientGroup k m n := xElem k m n * (xTilde : AmbientGroup k m n)
  have hh_mem : h ∈ groupH k m n ⊓ subgroupM k m n := by
    refine ⟨mul_mem (xElem_mem_groupH k m n) xTilde.2, ?_⟩
    have h1 : h.1 = DihedralGroup.r i := by
      simp only [h, Prod.fst_mul, xElem_eq, hi, tK_def, DihedralGroup.sr_mul_sr, sub_zero]
    rw [show h = (DihedralGroup.r i, h.2.1, h.2.2) from prod3_ext h1 rfl rfl]
    exact rotation_mem_subgroupM i h.2.1 h.2.2
  rw [groupH_inf_subgroupM hk hmk hnm] at hh_mem
  have hhC : h.2.1 ∈ Subgroup.zpowers (cGen n ^ 2) := by
    have hle : Subgroup.closure {zElem k m n, cElem k m n ^ 2, dElem k m n ^ 2} ≤
        Subgroup.comap ((MonoidHom.fst (C n) (D m)).comp (MonoidHom.snd (K k) (C n × D m)))
          (Subgroup.zpowers (cGen n ^ 2)) := by
      rw [Subgroup.closure_le]
      rintro g (rfl | rfl | rfl)
      exacts [⟨0, by simp⟩, ⟨1, by simp [sq]⟩, ⟨0, by simp⟩]
    exact hle hh_mem
  obtain ⟨b, hb⟩ := hhC
  have hxC : (xTilde : AmbientGroup k m n).2.1 = cGen n ^ (2 * b - 1) := by
    rw [eq_inv_mul_of_mul_eq (by simpa [h] using hb.symm :
      cGen n * (xTilde : AmbientGroup k m n).2.1 = (cGen n ^ 2) ^ b), ← zpow_natCast, ← zpow_mul]
    group
  intro hpow1
  have hpowC : ((xTilde : AmbientGroup k m n).2.1) ^ (2 ^ (m - 1)) = 1 := hpow1
  rw [hxC, ← zpow_natCast, ← zpow_mul] at hpowC
  have hdvd : ((2 ^ n : ℕ) : ℤ) ∣ (2 * b - 1) * ((2 ^ (m - 1) : ℕ) : ℤ) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      (by simpa [cGen_def, zsmul_eq_mul] using congrArg Multiplicative.toAdd hpowC)
  rw [show (2 ^ n : ℕ) = 2 ^ (n - (m - 1)) * 2 ^ (m - 1) by
    rw [← pow_add, Nat.sub_add_cancel (by omega)], Nat.cast_mul] at hdvd
  have hdvd' := (mul_dvd_mul_iff_right (by positivity : ((2 ^ (m - 1) : ℕ) : ℤ) ≠ 0)).mp hdvd
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n - (m - 1) ≠ 0)
  obtain ⟨q, hq⟩ := dvd_trans (show (2 : ℤ) ∣ ((2 ^ (n - (m - 1)) : ℕ) : ℤ) by
    rw [ht, pow_succ', Nat.cast_mul]; exact dvd_mul_right 2 _) hdvd'
  omega

private lemma mem_center_monoidAlgebra_of_commute_xH_zH {F : Type*} [CommSemiring F]
    {k m n : ℕ} {w : AlgH F k m n}
    (hx : Commute w (MonoidAlgebra.single (xH k m n) 1))
    (hz : Commute w (MonoidAlgebra.single (zH k m n) 1)) :
    w ∈ Subalgebra.center F (AlgH F k m n) := by
  have hg_all (g : ↥(groupH k m n)) : Commute w (MonoidAlgebra.single g 1) := by
    have hg_top : g ∈ Subgroup.closure ({xH k m n, zH k m n} : Set ↥(groupH k m n)) := by
      rw [closure_xH_zH]; exact Subgroup.mem_top g
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hg_top
    · rintro u (rfl | rfl); exacts [hx, hz]
    · simpa [MonoidAlgebra.one_def] using Commute.one_right w
    · intro a b _ _ ha hb
      rw [← mul_one (1 : F), ← MonoidAlgebra.single_mul_single]; exact ha.mul_right hb
    · intro a _ ha
      change w * MonoidAlgebra.single a⁻¹ 1 = MonoidAlgebra.single a⁻¹ 1 * w
      have h1 : MonoidAlgebra.single a⁻¹ (1 : F) * MonoidAlgebra.single a 1 = 1 := by
        rw [MonoidAlgebra.single_mul_single, inv_mul_cancel, mul_one, MonoidAlgebra.one_def]
      have h2 : MonoidAlgebra.single a (1 : F) * MonoidAlgebra.single a⁻¹ 1 = 1 := by
        rw [MonoidAlgebra.single_mul_single, mul_inv_cancel, mul_one, MonoidAlgebra.one_def]
      calc w * MonoidAlgebra.single a⁻¹ 1
          = MonoidAlgebra.single a⁻¹ 1 * (MonoidAlgebra.single a 1 * w) *
              MonoidAlgebra.single a⁻¹ 1 := by simp only [← mul_assoc, h1, one_mul]
        _ = MonoidAlgebra.single a⁻¹ 1 * w := by rw [← ha.eq, mul_assoc, mul_assoc, h2, mul_one]
  rw [Subalgebra.mem_center_iff]; intro y
  exact MonoidAlgebra.induction_on (motive := fun y : AlgH F k m n ↦ y * w = w * y) y
    (fun g ↦ (hg_all g).symm.eq)
    (fun _ _ ha hb ↦ by rw [add_mul, mul_add, ha, hb])
    (fun _ _ ha ↦ by rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ha])

/-- A single group element in the center of `groupH` spans a central element in $F[H]$. -/
theorem single_mem_center_of_mem_center {F : Type*} [CommSemiring F] {k m n : ℕ}
    {g : ↥(groupH k m n)} (hg : g ∈ Subgroup.center ↥(groupH k m n)) :
    MonoidAlgebra.single g (1 : F) ∈ Subalgebra.center F (MonoidAlgebra F ↥(groupH k m n)) := by
  refine mem_center_monoidAlgebra_of_commute_xH_zH ?_ ?_ <;>
    change MonoidAlgebra.single g 1 * MonoidAlgebra.single _ 1 =
      MonoidAlgebra.single _ 1 * MonoidAlgebra.single g 1 <;>
    rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
      (Subgroup.mem_center_iff.mp hg _).symm]

private noncomputable def gammaElem (F : Type*) [CommSemiring F] (k m n : ℕ) : AlgH F k m n :=
  MonoidAlgebra.single (zH k m n) 1 +
    MonoidAlgebra.single ((xH k m n)⁻¹ * zH k m n * xH k m n) 1

private lemma gammaElem_mem_center (F : Type*) [CommSemiring F] (k m n : ℕ) :
    gammaElem F k m n ∈ Subalgebra.center F (AlgH F k m n) := by
  refine mem_center_monoidAlgebra_of_commute_xH_zH ?_ ?_
  · change gammaElem F k m n * MonoidAlgebra.single (xH k m n) 1 =
      MonoidAlgebra.single (xH k m n) 1 * gammaElem F k m n
    have h1 : xH k m n * ((xH k m n)⁻¹ * zH k m n * xH k m n) = zH k m n * xH k m n := by group
    have h2 : (xH k m n)⁻¹ * zH k m n * xH k m n * xH k m n = xH k m n * zH k m n := by
      have hx2 := (Subgroup.mem_center_iff.mp (xH_sq_mem_center k m n) (zH k m n)).symm
      calc (xH k m n)⁻¹ * zH k m n * xH k m n * xH k m n
          = (xH k m n)⁻¹ * (zH k m n * xH k m n ^ 2) := by simp [sq, mul_assoc]
        _ = xH k m n * zH k m n := by rw [← hx2]; simp [sq]; group
    simp only [gammaElem, add_mul, mul_add, MonoidAlgebra.single_mul_single, mul_one, h1, h2,
      add_comm]
  · change gammaElem F k m n * MonoidAlgebra.single (zH k m n) 1 =
      MonoidAlgebra.single (zH k m n) 1 * gammaElem F k m n
    simp only [gammaElem, add_mul, mul_add, MonoidAlgebra.single_mul_single,
      (commute_zH_conj_zH k m n).eq]

end Helpers

/-! ### 3. Central Square, Unit Order, Commutator Order, and Disjointness for $\tilde{\beta}$ -/

section TiltedUnitTheory

private lemma tildeBetaElem_sq_eq_of_conj {F : Type*} [Field F] [CharP F 2] {k m n : ℕ}
    {ζ : (AlgH F k m n)ˣ} (hζ : (ζ : AlgH F k m n) ∈ Subalgebra.center F (AlgH F k m n))
    {xTilde : ↥(groupH k m n)}
    (hx_conj : xTilde⁻¹ * zH k m n * xTilde = (xH k m n)⁻¹ * zH k m n * xH k m n) :
    tildeBetaElem ζ xTilde ^ 2 =
      (ζ : AlgH F k m n) ^ 2 + MonoidAlgebra.single (xTilde ^ 2) 1 *
        (1 + gammaElem F k m n + MonoidAlgebra.single (dSqH k m n) 1) := by
  rw [tildeBetaElem_def, commute_add_sq_alg (F := F) (Subalgebra.mem_center_iff.mp hζ _).symm]
  congr 1
  have hshift : (1 + MonoidAlgebra.single (zH k m n) (1 : F)) * MonoidAlgebra.single xTilde 1 =
      MonoidAlgebra.single xTilde 1 *
        (1 + MonoidAlgebra.single ((xH k m n)⁻¹ * zH k m n * xH k m n) 1) := by
    rw [add_mul, one_mul, mul_add, mul_one, MonoidAlgebra.single_mul_single,
      MonoidAlgebra.single_mul_single, ← hx_conj,
      show xTilde * (xTilde⁻¹ * zH k m n * xTilde) = zH k m n * xTilde by group]
  calc (MonoidAlgebra.single xTilde (1 : F) * (1 + MonoidAlgebra.single (zH k m n) 1)) ^ 2
      = (MonoidAlgebra.single xTilde 1 * MonoidAlgebra.single xTilde 1) *
          ((1 + MonoidAlgebra.single ((xH k m n)⁻¹ * zH k m n * xH k m n) 1) *
            (1 + MonoidAlgebra.single (zH k m n) 1)) := by
        simp only [sq, mul_assoc]; rw [← mul_assoc (1 + _), hshift]; simp only [mul_assoc]
    _ = _ := by
        rw [MonoidAlgebra.single_mul_single, ← sq, mul_one]; congr 1
        rw [add_mul, one_mul, mul_add, mul_one, MonoidAlgebra.single_mul_single, mul_one,
          conj_zH_mul_zH, gammaElem]
        abel

/-- Unconditional central square for $\tilde{\beta}$ whenever $\tilde{x}^{-1} z \tilde{x} =
x^{-1} z x$ and $\tilde{x}^2 \in Z(H)$. -/
theorem tildeBetaElem_sq_mem_center_of_conj {F : Type*} [Field F] [CharP F 2] {k m n : ℕ}
    {ζ : (MonoidAlgebra F ↥(groupH k m n))ˣ}
    (hζ : (ζ : MonoidAlgebra F ↥(groupH k m n)) ∈
      Subalgebra.center F (MonoidAlgebra F ↥(groupH k m n)))
    {xTilde : ↥(groupH k m n)}
    (hx_conj : xTilde⁻¹ * zH k m n * xTilde = (xH k m n)⁻¹ * zH k m n * xH k m n)
    (hx2_cent : xTilde ^ 2 ∈ Subgroup.center ↥(groupH k m n)) :
    tildeBetaElem ζ xTilde ^ 2 ∈ Subalgebra.center F (MonoidAlgebra F ↥(groupH k m n)) := by
  rw [tildeBetaElem_sq_eq_of_conj hζ hx_conj]
  let Z := Subalgebra.center F (MonoidAlgebra F ↥(groupH k m n))
  exact Z.add_mem (Z.pow_mem hζ 2)
    (Z.mul_mem (single_mem_center_of_mem_center (F := F) hx2_cent)
      (Z.add_mem (Z.add_mem Z.one_mem (gammaElem_mem_center F k m n))
        (single_mem_center_of_mem_center (F := F) (dSqH_mem_center k m n))))

/-- **Remark 6(i), central square** (`\label{rem:last-remarkable}` (i)): for any central unit
$\zeta$ of $F[H]$ and $\tilde{x} \in H$ with $z^{\tilde{x}} \ne z$, $\tilde{\beta}^2 \in Z(F[H])$.
-/
theorem tildeBetaElem_sq_mem_center {F : Type*} [Field F] [CharP F 2] {k m n : ℕ}
    {ζ : (MonoidAlgebra F ↥(groupH k m n))ˣ}
    (hζ : (ζ : MonoidAlgebra F ↥(groupH k m n)) ∈
      Subalgebra.center F (MonoidAlgebra F ↥(groupH k m n)))
    {xTilde : ↥(groupH k m n)} (hx : xTilde⁻¹ * zH k m n * xTilde ≠ zH k m n) :
    tildeBetaElem ζ xTilde ^ 2 ∈ Subalgebra.center F (MonoidAlgebra F ↥(groupH k m n)) :=
  tildeBetaElem_sq_mem_center_of_conj hζ (conj_zH_eq_of_conj_zH_ne hx)
    (mem_center_groupH_of_fst_eq_one (sq_fst_eq_one_of_conj_zH_ne hx))

private lemma gammaElem_two_pow {F : Type*} [Field F] [CharP F 2] (k m n j : ℕ) :
    gammaElem F k m n ^ (2 ^ j) = MonoidAlgebra.single (zH k m n ^ (2 ^ j)) 1 +
      MonoidAlgebra.single (((xH k m n)⁻¹ * zH k m n * xH k m n) ^ (2 ^ j)) 1 := by
  have hc : Commute (MonoidAlgebra.single (zH k m n) (1 : F))
      (MonoidAlgebra.single ((xH k m n)⁻¹ * zH k m n * xH k m n) 1) := by
    change MonoidAlgebra.single _ 1 * MonoidAlgebra.single _ 1 =
      MonoidAlgebra.single _ 1 * MonoidAlgebra.single _ 1
    rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
      (commute_zH_conj_zH k m n).eq]
  rw [gammaElem, commute_add_two_pow_alg (F := F) hc, MonoidAlgebra.single_pow,
    MonoidAlgebra.single_pow, one_pow]

private lemma zH_pow_two_pow_sub_one_eq_conj {k m n : ℕ} (hm : 1 ≤ m) (hmk : k ≤ m) :
    zH k m n ^ (2 ^ (m - 1)) = ((xH k m n)⁻¹ * zH k m n * xH k m n) ^ (2 ^ (m - 1)) := by
  refine Subtype.ext (prod3_ext ?_ (by simp) (by simp))
  simp only [Subgroup.coe_pow, Subgroup.coe_mul, Subgroup.coe_inv, coe_xH, coe_zH, Prod.pow_fst,
    Prod.fst_mul, Prod.fst_inv, xElem_eq, zElem_eq, inv_tK_mul_rK_mul_tK]
  rw [rK_def, DihedralGroup.inv_r, DihedralGroup.r_pow, DihedralGroup.r_pow]
  congr 1
  rw [one_mul, neg_one_mul, eq_neg_iff_add_eq_zero, ← Nat.cast_add,
    show (2 ^ (m - 1) : ℕ) + 2 ^ (m - 1) = 2 ^ m by
      rw [← two_mul, ← pow_succ', Nat.sub_add_cancel hm], ZMod.natCast_eq_zero_iff]
  exact pow_dvd_pow 2 hmk

private lemma tildeBetaElem_two_pow_sub_one_and_m {F : Type*} [Field F] [CharP F 2] {k m n : ℕ}
    (hk : 3 ≤ k) (hmk : k ≤ m) {ζ : (AlgH F k m n)ˣ}
    (hζ : (ζ : AlgH F k m n) ∈ Subalgebra.center F (AlgH F k m n))
    (hζ_pow : ζ ^ (2 ^ (m - 1)) = 1)
    {xTilde : ↥(groupH k m n)} (hx : xTilde⁻¹ * zH k m n * xTilde ≠ zH k m n) :
    tildeBetaElem ζ xTilde ^ (2 ^ (m - 1)) =
        1 + MonoidAlgebra.single (xTilde ^ (2 ^ (m - 1))) 1 *
          (1 + gammaElem F k m n ^ (2 ^ (m - 2)) +
            MonoidAlgebra.single (dSqH k m n ^ (2 ^ (m - 2))) 1) ∧
      tildeBetaElem ζ xTilde ^ (2 ^ m) = 1 := by
  let Z := Subalgebra.center F (AlgH F k m n)
  have hx2Z : MonoidAlgebra.single (xTilde ^ 2) (1 : F) ∈ Z :=
    single_mem_center_of_mem_center (F := F)
      (mem_center_groupH_of_fst_eq_one (sq_fst_eq_one_of_conj_zH_ne hx))
  have hdZ : MonoidAlgebra.single (dSqH k m n) (1 : F) ∈ Z :=
    single_mem_center_of_mem_center (F := F) (dSqH_mem_center k m n)
  have hW_pow (j : ℕ) : (tildeBetaElem ζ xTilde ^ 2) ^ (2 ^ j) =
      ((ζ : AlgH F k m n) ^ 2) ^ (2 ^ j) + MonoidAlgebra.single ((xTilde ^ 2) ^ (2 ^ j)) 1 *
        (1 + gammaElem F k m n ^ (2 ^ j) + MonoidAlgebra.single (dSqH k m n ^ (2 ^ j)) 1) := by
    have hc1 := (Subalgebra.mem_center_iff.mp (Z.pow_mem hζ 2)
      (MonoidAlgebra.single (xTilde ^ 2) 1 *
        (1 + gammaElem F k m n + MonoidAlgebra.single (dSqH k m n) 1))).symm
    have hc2 := (Subalgebra.mem_center_iff.mp hx2Z
      (1 + gammaElem F k m n + MonoidAlgebra.single (dSqH k m n) 1)).symm
    have hc3 : Commute (1 + gammaElem F k m n) (MonoidAlgebra.single (dSqH k m n) 1) :=
      Subalgebra.mem_center_iff.mp hdZ _
    rw [tildeBetaElem_sq_eq_of_conj hζ (conj_zH_eq_of_conj_zH_ne hx),
      commute_add_two_pow_alg (F := F) hc1 j, Commute.mul_pow hc2,
      MonoidAlgebra.single_pow, one_pow, commute_add_two_pow_alg (F := F) hc3 j,
      commute_add_two_pow_alg (F := F) (Commute.one_left _) j, one_pow,
      MonoidAlgebra.single_pow, one_pow]
  have hζ_val : (ζ : AlgH F k m n) ^ (2 ^ (m - 1)) = 1 := by simpa using congrArg Units.val hζ_pow
  refine ⟨?_, ?_⟩
  · have hexp : 2 ^ (m - 1) = 2 * 2 ^ (m - 2) := by
      rw [← pow_succ', show m - 2 + 1 = m - 1 by omega]
    calc tildeBetaElem ζ xTilde ^ (2 ^ (m - 1))
        = (tildeBetaElem ζ xTilde ^ 2) ^ (2 ^ (m - 2)) := by
          rw [← pow_mul]; exact congrArg (tildeBetaElem ζ xTilde ^ ·) hexp
      _ = _ := by rw [hW_pow (m - 2), ← pow_mul, ← pow_mul, ← hexp, hζ_val]
  · have hexp : 2 ^ m = 2 * 2 ^ (m - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ m)]
    have hd1 : dSqH k m n ^ (2 ^ (m - 1)) = 1 := by
      rw [← orderOf_dSqH (k := k) (n := n) (by omega)]; exact pow_orderOf_eq_one _
    calc tildeBetaElem ζ xTilde ^ (2 ^ m)
        = (tildeBetaElem ζ xTilde ^ 2) ^ (2 ^ (m - 1)) := by
          rw [← pow_mul]; exact congrArg (tildeBetaElem ζ xTilde ^ ·) hexp
      _ = 1 := by
          rw [hW_pow (m - 1), ← pow_mul, mul_comm 2, pow_mul, hζ_val, one_pow,
            gammaElem_two_pow, zH_pow_two_pow_sub_one_eq_conj (by omega) hmk,
            add_self_alg (F := F), hd1, add_zero, MonoidAlgebra.one_def,
            add_self_alg (F := F), mul_zero, add_zero]

private lemma dGen_pow_ne_one {m r : ℕ} (hr : r < m) : dGen m ^ (2 ^ r) ≠ 1 := fun hd ↦ by
  have hdvd := orderOf_dvd_iff_pow_eq_one.mpr hd
  rw [orderOf_dGen] at hdvd
  exact absurd ((Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hdvd) (by omega)

/-- Order $2^m$ of $\tilde{\beta}$ assuming central $\zeta$ with $\zeta^{2^{m-1}} = 1$ and
$z^{\tilde{x}} \ne z$. -/
theorem orderOf_tildeBetaUnit_of_pow {F : Type*} [Field F] [CharP F 2] {k m n : ℕ}
    (hk : 3 ≤ k) (hmk : k ≤ m) (hnm : m < n) {ζ : (MonoidAlgebra F ↥(groupH k m n))ˣ}
    (hζ : (ζ : MonoidAlgebra F ↥(groupH k m n)) ∈
      Subalgebra.center F (MonoidAlgebra F ↥(groupH k m n)))
    (hζ_pow : ζ ^ (2 ^ (m - 1)) = 1)
    {xTilde : ↥(groupH k m n)} (hx : xTilde⁻¹ * zH k m n * xTilde ≠ zH k m n) :
    orderOf (tildeBetaUnit ζ xTilde) = 2 ^ m := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨hsub1, hm_eq⟩ := tildeBetaElem_two_pow_sub_one_and_m hk hmk hζ hζ_pow hx
  have hm_unit : tildeBetaUnit ζ xTilde ^ (2 ^ ((m - 1) + 1)) = 1 := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]; exact Units.ext (by simpa using hm_eq)
  have hne_unit : tildeBetaUnit ζ xTilde ^ (2 ^ (m - 1)) ≠ 1 := fun h1 ↦ by
    have hval : tildeBetaElem ζ xTilde ^ (2 ^ (m - 1)) = 1 := by simpa using congrArg Units.val h1
    rw [hsub1] at hval
    let g0 : ↥(groupH k m n) := xTilde ^ (2 ^ (m - 1))
    have hg0_ne : g0 ≠ 1 := fun hg0 ↦
      snd_fst_pow_two_pow_sub_one_ne_one_of_conj_zH_ne hk hmk hnm hx
        (congrArg (fun u : ↥(groupH k m n) ↦ (u : AmbientGroup k m n).2.1) hg0)
    have hz_ne : zH k m n ^ (2 ^ (m - 2)) ≠ 1 := fun hz ↦
      dGen_pow_ne_one (m := m) (r := m - 2) (by omega)
        (by simpa using congrArg (fun u : ↥(groupH k m n) ↦ (u : AmbientGroup k m n).2.2) hz)
    have hzx_ne : ((xH k m n)⁻¹ * zH k m n * xH k m n) ^ (2 ^ (m - 2)) ≠ 1 := fun hzx ↦
      dGen_pow_ne_one (m := m) (r := m - 2) (by omega)
        (by simpa using congrArg (fun u : ↥(groupH k m n) ↦ (u : AmbientGroup k m n).2.2) hzx)
    have hdSq_ne : dSqH k m n ^ (2 ^ (m - 2)) ≠ 1 := fun hd ↦
      dGen_pow_ne_one (m := m) (r := m - 1) (by omega) (by
        have hexp : 2 * 2 ^ (m - 2) = 2 ^ (m - 1) := by
          rw [← pow_succ', show m - 2 + 1 = m - 1 by omega]
        have h2 := congrArg (fun u : ↥(groupH k m n) ↦ (u : AmbientGroup k m n).2.2) hd
        simp only [Subgroup.coe_pow, coe_dSqH, Prod.pow_snd, dElem_eq] at h2
        rwa [← pow_mul, hexp] at h2)
    classical
    have hcoeff := congrArg (fun w : AlgH F k m n ↦ w.coeff g0) hval
    rw [coeff_add_apply, MonoidAlgebra.coeff_single_mul_apply, inv_mul_cancel, one_mul,
      gammaElem_two_pow] at hcoeff
    simp only [MonoidAlgebra.one_def, coeff_add_apply, coeff_single_eq, hg0_ne.symm, hz_ne,
      hzx_ne, hdSq_ne, ↓reduceIte, add_zero, zero_add] at hcoeff
    exact one_ne_zero hcoeff
  exact (orderOf_eq_prime_pow hne_unit hm_unit).trans
    (by rw [Nat.sub_add_cancel (by omega : 1 ≤ m)])

private noncomputable def deltaElem (F : Type*) [CommSemiring F] (k m n : ℕ) : AlgH F k m n :=
  MonoidAlgebra.single (uH k m n) 1 + 1

private lemma uH_mul_of_fst_r {k m n : ℕ} {g : ↥(groupH k m n)} {i : ZMod (2 ^ k)}
    (hg : (g : AmbientGroup k m n).1 = DihedralGroup.r i) : Commute (uH k m n) g := by
  refine Subtype.ext (prod3_ext ?_ (by simp [coe_uH_eq]) (by simp [coe_uH_eq]))
  simp only [Subgroup.coe_mul, coe_uH_eq, Prod.fst_mul, hg, DihedralGroup.r_mul_r]
  congr 1; ring

private lemma uH_mul_of_fst_sr {k m n : ℕ} {g : ↥(groupH k m n)} {i : ZMod (2 ^ k)}
    (hg : (g : AmbientGroup k m n).1 = DihedralGroup.sr i) :
    uH k m n * g = g * (uH k m n)⁻¹ := by
  refine Subtype.ext (prod3_ext ?_ (by simp [coe_uH_eq]) (by simp [coe_uH_eq]))
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_uH_eq, Prod.fst_mul, Prod.fst_inv, hg,
    DihedralGroup.inv_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r]
  congr 1; ring

private def thetaH (k m n : ℕ) : ↥(groupH k m n) →* ↥(groupH k m n) where
  toFun g := match (g : AmbientGroup k m n).1 with
    | DihedralGroup.r _ => g
    | DihedralGroup.sr _ => g * (uH k m n)⁻¹
  map_one' := rfl
  map_mul' g1 g2 := by
    have hm : ((g1 * g2 : ↥(groupH k m n)) : AmbientGroup k m n).1 =
        (g1 : AmbientGroup k m n).1 * (g2 : AmbientGroup k m n).1 := rfl
    rcases h1 : (g1 : AmbientGroup k m n).1 with i | i <;>
      rcases h2 : (g2 : AmbientGroup k m n).1 with j | j
    · have hp : ((g1 * g2 : ↥(groupH k m n)) : AmbientGroup k m n).1 =
          DihedralGroup.r (i + j) := by rw [hm, h1, h2, DihedralGroup.r_mul_r]
      dsimp only; rw [hp]
    · have hp : ((g1 * g2 : ↥(groupH k m n)) : AmbientGroup k m n).1 =
          DihedralGroup.sr (j - i) := by rw [hm, h1, h2, DihedralGroup.r_mul_sr]
      dsimp only; rw [hp, mul_assoc]
    · have hp : ((g1 * g2 : ↥(groupH k m n)) : AmbientGroup k m n).1 =
          DihedralGroup.sr (i + j) := by rw [hm, h1, h2, DihedralGroup.sr_mul_r]
      dsimp only; rw [hp]
      rw [mul_assoc, ← ((uH_mul_of_fst_r h2).inv_left).eq, ← mul_assoc]
    · have hp : ((g1 * g2 : ↥(groupH k m n)) : AmbientGroup k m n).1 =
          DihedralGroup.r (j - i) := by rw [hm, h1, h2, DihedralGroup.sr_mul_sr]
      have hinv : (uH k m n)⁻¹ * g2 = g2 * uH k m n := by
        calc (uH k m n)⁻¹ * g2 = (uH k m n)⁻¹ * (g2 * (uH k m n)⁻¹ * uH k m n) := by group
          _ = (uH k m n)⁻¹ * (uH k m n * g2 * uH k m n) := by rw [← uH_mul_of_fst_sr h2]
          _ = g2 * uH k m n := by group
      dsimp only; rw [hp]
      calc g1 * g2 = g1 * (g2 * uH k m n) * (uH k m n)⁻¹ := by group
        _ = g1 * (uH k m n)⁻¹ * (g2 * (uH k m n)⁻¹) := by rw [← hinv]; group

private lemma thetaH_r {k m n : ℕ} {g : ↥(groupH k m n)} {i : ZMod (2 ^ k)}
    (hg : (g : AmbientGroup k m n).1 = DihedralGroup.r i) : thetaH k m n g = g := by
  change (match (g : AmbientGroup k m n).1 with
    | DihedralGroup.r _ => g | DihedralGroup.sr _ => g * (uH k m n)⁻¹) = g
  rw [hg]

private lemma thetaH_sr {k m n : ℕ} {g : ↥(groupH k m n)} {i : ZMod (2 ^ k)}
    (hg : (g : AmbientGroup k m n).1 = DihedralGroup.sr i) :
    thetaH k m n g = g * (uH k m n)⁻¹ := by
  change (match (g : AmbientGroup k m n).1 with
    | DihedralGroup.r _ => g | DihedralGroup.sr _ => g * (uH k m n)⁻¹) = g * (uH k m n)⁻¹
  rw [hg]

private lemma deltaElem_mul_eq_map {F : Type*} [CommRing F] {k m n : ℕ}
    (a : AlgH F k m n) : deltaElem F k m n * a =
      MonoidAlgebra.mapDomainAlgHom F F (thetaH k m n) a * deltaElem F k m n :=
  MonoidAlgebra.induction_on
    (motive := fun a : AlgH F k m n ↦ deltaElem F k m n * a =
      MonoidAlgebra.mapDomainAlgHom F F (thetaH k m n) a * deltaElem F k m n) a
    (fun g ↦ by
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomainAlgHom_apply,
        MonoidAlgebra.mapDomain_single]
      rcases hg : (g : AmbientGroup k m n).1 with i | i
      · rw [thetaH_r hg]
        simp [deltaElem, add_mul, mul_add, MonoidAlgebra.single_mul_single, (uH_mul_of_fst_r hg).eq]
      · rw [thetaH_sr hg]
        simp only [deltaElem, add_mul, mul_add, one_mul, mul_one, MonoidAlgebra.single_mul_single,
          uH_mul_of_fst_sr hg, inv_mul_cancel_right]
        exact add_comm _ _)
    (fun _ _ hx hy ↦ by rw [mul_add, map_add, add_mul, hx, hy])
    (fun _ _ hx ↦ by rw [Algebra.mul_smul_comm, map_smul, Algebra.smul_mul_assoc, hx])

private lemma pow_mul_deltaElem_eq {F : Type*} [CommRing F] {k m n : ℕ}
    {u : AlgH F k m n} (hu : IsUnit u) (t : ℕ) :
    ∃ v : AlgH F k m n, IsUnit v ∧ (u * deltaElem F k m n) ^ t = v * deltaElem F k m n ^ t := by
  let Θ := MonoidAlgebra.mapDomainAlgHom F F (thetaH k m n)
  have hcomm (r : ℕ) (a : AlgH F k m n) :
      deltaElem F k m n ^ r * a = (Θ^[r] a) * deltaElem F k m n ^ r := by
    induction r generalizing a with
    | zero => simp
    | succ r ih =>
      rw [pow_succ, mul_assoc, deltaElem_mul_eq_map, ← mul_assoc, ih, mul_assoc, ← pow_succ,
        Function.iterate_succ_apply]
  have hunit (r : ℕ) : IsUnit (Θ^[r] u) := by
    induction r with
    | zero => exact hu
    | succ r ih => rw [Function.iterate_succ_apply']; exact ih.map Θ
  induction t with
  | zero => exact ⟨1, isUnit_one, by simp⟩
  | succ t ih =>
    obtain ⟨v, hv, ht⟩ := ih
    refine ⟨v * (Θ^[t] u), hv.mul (hunit t), ?_⟩
    rw [pow_succ, ht, mul_assoc v, ← mul_assoc (deltaElem F k m n ^ t), hcomm,
      mul_assoc, ← pow_succ, ← mul_assoc]

private lemma single_uH_zpow_add_one_eq_mul_deltaElem {F : Type*} [Field F] [CharP F 2]
    (k m n : ℕ) (hk : 2 ≤ k) (q : ℤ) :
    ∃ s : AlgH F k m n, MonoidAlgebra.augmentation F ↥(groupH k m n) s = (q : F) ∧
      MonoidAlgebra.single (uH k m n ^ q) 1 + 1 = s * deltaElem F k m n := by
  have hnat (r : ℕ) : ∃ s : AlgH F k m n,
      MonoidAlgebra.augmentation F ↥(groupH k m n) s = (r : F) ∧
        MonoidAlgebra.single (uH k m n ^ r) 1 + 1 = s * deltaElem F k m n := by
    induction r with
    | zero => exact ⟨0, by simp, by simp [MonoidAlgebra.one_def, add_self_alg (F := F)]⟩
    | succ r ih =>
      obtain ⟨s, hs_aug, hs_eq⟩ := ih
      refine ⟨MonoidAlgebra.single (uH k m n ^ r) 1 + s, by simp [hs_aug, add_comm], ?_⟩
      rw [add_mul, ← hs_eq, deltaElem, mul_add, mul_one, MonoidAlgebra.single_mul_single,
        mul_one, ← pow_succ]
      calc MonoidAlgebra.single (uH k m n ^ (r + 1)) (1 : F) + 1
          = MonoidAlgebra.single (uH k m n ^ (r + 1)) 1 +
              (MonoidAlgebra.single (uH k m n ^ r) 1 +
                MonoidAlgebra.single (uH k m n ^ r) 1) + 1 := by
            rw [add_self_alg (F := F), add_zero]
        _ = _ := by abel
  let r : ℕ := (q % (2 ^ (k - 1) : ℕ)).toNat
  have hr_eq : (r : ℤ) = q % (2 ^ (k - 1) : ℕ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg q (by positivity))
  have hu_pow : uH k m n ^ q = uH k m n ^ r := by
    rw [← zpow_natCast, hr_eq, ← zpow_mod_orderOf, orderOf_uH (by omega)]
  have h20 : ((2 ^ (k - 1) : ℕ) : F) = 0 := by
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k - 1 ≠ 0)
    rw [ht, pow_succ', Nat.cast_mul, CharP.cast_eq_zero F 2, zero_mul]
  have hdiv : q = (r : ℤ) + (2 ^ (k - 1) : ℕ) * (q / (2 ^ (k - 1) : ℕ)) := by
    rw [hr_eq, Int.emod_add_mul_ediv]
  have hcast_eq : (q : F) = (r : F) := by
    conv_lhs => rw [hdiv]
    rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, h20, zero_mul, add_zero]
  rw [hu_pow, hcast_eq]; exact hnat r

private lemma orderOf_commutator_tildeBetaUnit_xUnit {F : Type*} [Field F] [CharP F 2] {k m n : ℕ}
    (hk : 3 ≤ k) {ζ : (AlgH F k m n)ˣ}
    (hζ : (ζ : AlgH F k m n) ∈ Subalgebra.center F (AlgH F k m n))
    (xTilde : ↥(groupH k m n)) :
    orderOf ((tildeBetaUnit ζ xTilde)⁻¹ * (xUnit F k m n)⁻¹ *
      tildeBetaUnit ζ xTilde * xUnit F k m n) = 2 ^ (k - 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let a := xUnit F k m n
  let b := tildeBetaUnit ζ xTilde
  let w := b⁻¹ * a⁻¹ * b * a
  let v : ↥(groupH k m n) := xTilde⁻¹ * (xH k m n)⁻¹ * xTilde * xH k m n
  have hv_mem : (v : AmbientGroup k m n) ∈
      (commutator ↥(groupH k m n)).map (groupH k m n).subtype :=
    ⟨v, (show v = ⁅xTilde⁻¹, (xH k m n)⁻¹⁆ by simp [v, commutatorElement_def, mul_assoc]) ▸
      Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _), rfl⟩
  rw [map_subtype_commutator_groupH] at hv_mem
  obtain ⟨q0, hq0⟩ := hv_mem
  let q : ℤ := -q0
  have hv_q : v = uH k m n ^ q := Subtype.ext (by
    change (v : AmbientGroup k m n) = (((tElem k m n * sElem k m n) ^ 2)⁻¹) ^ (-q0)
    rw [inv_zpow, zpow_neg, inv_inv]; exact hq0.symm)
  have hconj_b : ((a⁻¹ * b * a : (AlgH F k m n)ˣ) : AlgH F k m n) + (b : AlgH F k m n) =
      MonoidAlgebra.single xTilde 1 * ((MonoidAlgebra.single (uH k m n ^ q) 1 + 1) +
        MonoidAlgebra.single (zH k m n) 1 *
          (MonoidAlgebra.single (uH k m n ^ (q + 1)) 1 + 1)) := by
    have hainv : ((a⁻¹ : (AlgH F k m n)ˣ) : AlgH F k m n) =
        MonoidAlgebra.single (xH k m n)⁻¹ 1 := by simp [a, xUnit, ← map_inv]
    have hζ_conj : MonoidAlgebra.single (xH k m n)⁻¹ (1 : F) * (ζ : AlgH F k m n) *
        MonoidAlgebra.single (xH k m n) 1 = (ζ : AlgH F k m n) := by
      rw [mul_assoc, ← Subalgebra.mem_center_iff.mp hζ (MonoidAlgebra.single (xH k m n) 1),
        ← mul_assoc, MonoidAlgebra.single_mul_single, inv_mul_cancel, mul_one,
        ← MonoidAlgebra.one_def, one_mul]
    have hx_conj : (xH k m n)⁻¹ * xTilde * xH k m n = xTilde * uH k m n ^ q := by
      rw [← hv_q]; simp [v, mul_assoc]
    have hxz_conj : (xH k m n)⁻¹ * (xTilde * zH k m n) * xH k m n =
        xTilde * zH k m n * uH k m n ^ (q + 1) := by
      calc (xH k m n)⁻¹ * (xTilde * zH k m n) * xH k m n
          = ((xH k m n)⁻¹ * xTilde * xH k m n) * ((xH k m n)⁻¹ * zH k m n * xH k m n) := by group
        _ = xTilde * zH k m n * uH k m n ^ (q + 1) := by
            rw [hx_conj, conj_zH_eq_zH_mul_uH, mul_assoc xTilde, ← mul_assoc (uH k m n ^ q),
              ((commute_zH_uH k m n).zpow_right q).symm.eq, zpow_add_one]
            simp only [mul_assoc]
    have hm1 : ((a⁻¹ * b * a : (AlgH F k m n)ˣ) : AlgH F k m n) =
        (ζ : AlgH F k m n) + (MonoidAlgebra.single (xTilde * uH k m n ^ q) 1 +
          MonoidAlgebra.single (xTilde * (zH k m n * uH k m n ^ (q + 1))) 1) := by
      rw [Units.val_mul, Units.val_mul, hainv, coe_xUnit]
      change _ * (tildeBetaUnit ζ xTilde : AlgH F k m n) * _ = _
      rw [coe_tildeBetaUnit, tildeBetaElem_def, mul_add, add_mul, hζ_conj, mul_add, mul_one,
        MonoidAlgebra.single_mul_single, mul_one, mul_add, add_mul, MonoidAlgebra.single_mul_single,
        MonoidAlgebra.single_mul_single, mul_one, MonoidAlgebra.single_mul_single,
        MonoidAlgebra.single_mul_single, mul_one, hx_conj, hxz_conj, mul_assoc xTilde (zH k m n),
        mul_one]
    have hm2 : (b : AlgH F k m n) = (ζ : AlgH F k m n) +
        (MonoidAlgebra.single xTilde 1 + MonoidAlgebra.single (xTilde * zH k m n) 1) := by
      change (tildeBetaUnit ζ xTilde : AlgH F k m n) = _
      rw [coe_tildeBetaUnit, tildeBetaElem_def, mul_add, mul_one, MonoidAlgebra.single_mul_single,
        mul_one]
    rw [hm1, hm2]
    calc (ζ : AlgH F k m n) + (MonoidAlgebra.single (xTilde * uH k m n ^ q) 1 +
            MonoidAlgebra.single (xTilde * (zH k m n * uH k m n ^ (q + 1))) 1) +
          ((ζ : AlgH F k m n) +
            (MonoidAlgebra.single xTilde 1 + MonoidAlgebra.single (xTilde * zH k m n) 1))
        = ((ζ : AlgH F k m n) + (ζ : AlgH F k m n)) +
            ((MonoidAlgebra.single (xTilde * uH k m n ^ q) 1 + MonoidAlgebra.single xTilde 1) +
              (MonoidAlgebra.single (xTilde * (zH k m n * uH k m n ^ (q + 1))) 1 +
                MonoidAlgebra.single (xTilde * zH k m n) 1)) := by abel
      _ = _ := by
          rw [add_self_alg (F := F), zero_add]
          simp only [mul_add, mul_one, MonoidAlgebra.single_mul_single]
  obtain ⟨s1, hs1_aug, hs1⟩ := single_uH_zpow_add_one_eq_mul_deltaElem (F := F) k m n (by omega) q
  obtain ⟨s2, hs2_aug, hs2⟩ :=
    single_uH_zpow_add_one_eq_mul_deltaElem (F := F) k m n (by omega) (q + 1)
  let s0 : AlgH F k m n := s1 + MonoidAlgebra.single (zH k m n) 1 * s2
  have hs0_unit : IsUnit s0 := by
    rw [MonoidAlgebra.isUnit_iff_augmentation_ne_zero (isPGroup_groupH k m n)]
    have haug : MonoidAlgebra.augmentation F ↥(groupH k m n) s0 = 1 := by
      simp only [s0, map_add, map_mul, MonoidAlgebra.augmentation_single, one_mul,
        hs1_aug, hs2_aug, Int.cast_add, Int.cast_one, ← add_assoc, add_self_alg (F := F), zero_add]
    rw [haug]; exact one_ne_zero
  let u0 : AlgH F k m n :=
    ((b⁻¹ : (AlgH F k m n)ˣ) : AlgH F k m n) * MonoidAlgebra.single xTilde 1 * s0
  have hu0_unit : IsUnit u0 :=
    ((b⁻¹).isUnit.mul (((MonoidAlgebra.of F ↥(groupH k m n)).toHomUnits xTilde).isUnit)).mul
      hs0_unit
  have hw_eq : (w : AlgH F k m n) - 1 = u0 * deltaElem F k m n := by
    have hmul_b : ((b⁻¹ : (AlgH F k m n)ˣ) : AlgH F k m n) *
        (((a⁻¹ * b * a : (AlgH F k m n)ˣ) : AlgH F k m n) + (b : AlgH F k m n)) =
        (w : AlgH F k m n) + 1 := by
      rw [mul_add, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      congr 1; simp only [w, mul_assoc]
    calc (w : AlgH F k m n) - 1
        = (w : AlgH F k m n) + 1 := sub_eq_add_alg (F := F) _ _
      _ = ((b⁻¹ : (AlgH F k m n)ˣ) : AlgH F k m n) *
            (((a⁻¹ * b * a : (AlgH F k m n)ˣ) : AlgH F k m n) + (b : AlgH F k m n)) :=
          hmul_b.symm
      _ = u0 * deltaElem F k m n := by
          rw [hconj_b, hs1, hs2]; dsimp only [u0, s0]; simp only [mul_add, add_mul, mul_assoc]
  have hd_pow (j : ℕ) :
      deltaElem F k m n ^ (2 ^ j) = MonoidAlgebra.single (uH k m n ^ (2 ^ j)) 1 + 1 := by
    rw [deltaElem, commute_add_two_pow_alg (F := F) (Commute.one_right _) j,
      MonoidAlgebra.single_pow, one_pow, one_pow]
  have hw_pow_one : w ^ (2 ^ ((k - 2) + 1)) = 1 := by
    rw [show (k - 2) + 1 = k - 1 by omega]
    obtain ⟨vk, -, hvk⟩ := pow_mul_deltaElem_eq hu0_unit (2 ^ (k - 1))
    have hd_zero : deltaElem F k m n ^ (2 ^ (k - 1)) = 0 := by
      rw [hd_pow, show uH k m n ^ (2 ^ (k - 1)) = 1 by
        rw [← orderOf_uH (k := k) (m := m) (n := n) (by omega)]; exact pow_orderOf_eq_one _,
        MonoidAlgebra.one_def, add_self_alg (F := F)]
    have hsub0 : ((w : AlgH F k m n) - 1) ^ (2 ^ (k - 1)) = 0 := by
      rw [hw_eq, hvk, hd_zero, mul_zero]
    rw [sub_one_two_pow_alg (F := F)] at hsub0
    exact Units.ext (by simpa using sub_eq_zero.mp hsub0)
  have hw_pow_ne : w ^ (2 ^ (k - 2)) ≠ 1 := fun hw1 ↦ by
    obtain ⟨vk, ⟨uvk, rfl⟩, hvk⟩ := pow_mul_deltaElem_eq hu0_unit (2 ^ (k - 2))
    have hsub0 : ((w : AlgH F k m n) - 1) ^ (2 ^ (k - 2)) = 0 := by
      rw [sub_one_two_pow_alg (F := F),
        show (w : AlgH F k m n) ^ (2 ^ (k - 2)) = 1 by simpa using congrArg Units.val hw1, sub_self]
    rw [hw_eq, hvk] at hsub0
    have hd_zero : deltaElem F k m n ^ (2 ^ (k - 2)) = 0 := by
      calc deltaElem F k m n ^ (2 ^ (k - 2))
          = ((uvk⁻¹ : (AlgH F k m n)ˣ) : AlgH F k m n) *
              ((uvk : AlgH F k m n) * deltaElem F k m n ^ (2 ^ (k - 2))) := by
            rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
        _ = 0 := by rw [hsub0, mul_zero]
    rw [hd_pow] at hd_zero
    have hu_ne : uH k m n ^ (2 ^ (k - 2)) ≠ 1 := fun hu1 ↦ by
      have hdvd := orderOf_dvd_iff_pow_eq_one.mpr hu1
      rw [orderOf_uH (by omega)] at hdvd
      exact absurd ((Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hdvd) (by omega)
    classical
    have hcoeff := congrArg (fun x : AlgH F k m n ↦ x.coeff 1) hd_zero
    rw [MonoidAlgebra.one_def, coeff_add_apply, coeff_single_eq, coeff_single_eq,
      MonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
    simp only [hu_ne, ↓reduceIte, zero_add] at hcoeff
    exact one_ne_zero hcoeff
  exact (orderOf_eq_prime_pow hw_pow_ne hw_pow_one).trans (by rw [show k - 2 + 1 = k - 1 by omega])

private lemma commutator_eq_zpowers_of_sq_central {A : Type*} [Group A] {a b : A}
    (hgen : Subgroup.closure ({a, b} : Set A) = ⊤)
    (ha2 : a ^ 2 ∈ Subgroup.center A) (hb2 : b ^ 2 ∈ Subgroup.center A) :
    commutator A = Subgroup.zpowers (b⁻¹ * a⁻¹ * b * a) := by
  let w := b⁻¹ * a⁻¹ * b * a
  have hw_mem : w ∈ commutator A :=
    (show w = ⁅b⁻¹, a⁻¹⁆ by simp [w, commutatorElement_def, mul_assoc]) ▸
      Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  refine le_antisymm ?_ (Subgroup.zpowers_le.mpr hw_mem)
  have hwa : a⁻¹ * w * a = w⁻¹ := by
    calc a⁻¹ * w * a = a⁻¹ * b⁻¹ * a⁻¹ * (b * a ^ 2) := by simp [w, sq, mul_assoc]
      _ = a⁻¹ * b⁻¹ * a⁻¹ * (a ^ 2 * b) := by rw [Subgroup.mem_center_iff.mp ha2 b]
      _ = w⁻¹ := by simp [w, sq]; group
  have hwb : b⁻¹ * w * b = w⁻¹ := by
    calc b⁻¹ * w * b = (b ^ 2)⁻¹ * (a⁻¹ * b ^ 2) * b⁻¹ * a * b := by simp [w, sq]; group
      _ = (b ^ 2)⁻¹ * (b ^ 2 * a⁻¹) * b⁻¹ * a * b := by rw [Subgroup.mem_center_iff.mp hb2 a⁻¹]
      _ = w⁻¹ := by simp [w]; group
  let W := Subgroup.zpowers w
  have hnorm_gen : ∀ g ∈ ({a, b} : Set A), g ∈ Subgroup.normalizer (W : Set A) := by
    have hconj_inv {g : A} (hg : g⁻¹ * w * g = w⁻¹) : g ∈ Subgroup.normalizer (W : Set A) := by
      have hg' : g * w * g⁻¹ = w⁻¹ := by
        simpa [mul_assoc] using congrArg Inv.inv (show g * w⁻¹ * g⁻¹ = w by rw [← hg]; group)
      rw [Subgroup.mem_normalizer_iff]; intro x; constructor
      · rintro ⟨i, rfl⟩; exact ⟨-i, by dsimp; rw [zpow_neg, ← inv_zpow, ← hg', conj_zpow]⟩
      · rintro ⟨i, hi⟩
        rw [show x = g⁻¹ * (g * x * g⁻¹) * g by group, ← hi]
        exact ⟨-i, by dsimp; rw [zpow_neg, ← inv_zpow, ← hg]; simpa using conj_zpow (a := g⁻¹)⟩
    rintro g (rfl | rfl); exacts [hconj_inv hwa, hconj_inv hwb]
  have hWle : (⊤ : Subgroup A) ≤ Subgroup.normalizer (W : Set A) := by
    rw [← hgen, Subgroup.closure_le]; exact hnorm_gen
  have : W.Normal :=
    ⟨fun x hx g ↦ (Subgroup.mem_normalizer_iff.mp (hWle (Subgroup.mem_top g)) x).mp hx⟩
  have hcomm_gens : Commute (QuotientGroup.mk a : A ⧸ W) (QuotientGroup.mk b) := by
    have hq := congrArg (QuotientGroup.mk : A → A ⧸ W)
      (show a⁻¹ * b * a = b * w by simp [w, mul_assoc])
    have hwq : (QuotientGroup.mk w : A ⧸ W) = 1 :=
      (QuotientGroup.eq_one_iff w).mpr (Subgroup.mem_zpowers w)
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at hq
    rw [hwq, mul_one] at hq
    calc QuotientGroup.mk a * QuotientGroup.mk b
        = QuotientGroup.mk a * ((QuotientGroup.mk a)⁻¹ * QuotientGroup.mk b *
            QuotientGroup.mk a) := by rw [hq]
      _ = QuotientGroup.mk b * QuotientGroup.mk a := by group
  have hcomm_quot : IsMulCommutative (A ⧸ W) := ⟨⟨fun x y ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective y
    have hg : (⊤ : Subgroup A) ≤ Subgroup.comap (QuotientGroup.mk' W) (Subgroup.centralizer
        {QuotientGroup.mk a} ⊓ Subgroup.centralizer {QuotientGroup.mk b}) := by
      rw [← hgen, Subgroup.closure_le]; rintro t (rfl | rfl)
      · exact ⟨Subgroup.mem_centralizer_singleton_iff.mpr rfl,
          Subgroup.mem_centralizer_singleton_iff.mpr hcomm_gens⟩
      · exact ⟨Subgroup.mem_centralizer_singleton_iff.mpr hcomm_gens.symm,
          Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩
    obtain ⟨ha_h, hb_h⟩ := hg (Subgroup.mem_top h)
    have hh : (⊤ : Subgroup A) ≤
        Subgroup.comap (QuotientGroup.mk' W) (Subgroup.centralizer {QuotientGroup.mk h}) := by
      rw [← hgen, Subgroup.closure_le]; rintro t (rfl | rfl)
      · exact Subgroup.mem_centralizer_singleton_iff.mpr
          (Subgroup.mem_centralizer_singleton_iff.mp ha_h).symm
      · exact Subgroup.mem_centralizer_singleton_iff.mpr
          (Subgroup.mem_centralizer_singleton_iff.mp hb_h).symm
    exact Subgroup.mem_centralizer_singleton_iff.mp (hh (Subgroup.mem_top g))⟩⟩
  exact Subgroup.Normal.quotient_commutative_iff_commutator_le.mp hcomm_quot

private lemma mem_zpowers_sq_eq_one_or_involution {X : Type*} [Group X] {x : X} {s : ℕ}
    (hs : 1 ≤ s) (hx : orderOf x = 2 ^ s) {g : X}
    (hg : g ∈ Subgroup.zpowers x) (hg2 : g ^ 2 = 1) :
    g = 1 ∨ g = x ^ (2 ^ (s - 1)) := by
  obtain ⟨i, rfl⟩ := hg
  change (x ^ i) ^ 2 = 1 at hg2
  have hdvd : ((2 ^ s : ℕ) : ℤ) ∣ 2 * i := by
    rw [← hx]
    exact orderOf_dvd_iff_zpow_eq_one.mpr (by rw [mul_comm, zpow_mul, zpow_two, ← sq, hg2])
  have hsplit : ((2 ^ s : ℕ) : ℤ) = 2 * ((2 ^ (s - 1) : ℕ) : ℤ) := by
    nth_rw 1 [← Nat.sub_add_cancel hs, pow_succ', Nat.cast_mul, Nat.cast_ofNat]
  rw [hsplit] at hdvd
  obtain ⟨q, hq⟩ := (mul_dvd_mul_iff_left (by decide : (2 : ℤ) ≠ 0)).mp hdvd
  have hx0 : x ^ (2 ^ s) = 1 := hx ▸ pow_orderOf_eq_one x
  change x ^ i = 1 ∨ x ^ i = x ^ (2 ^ (s - 1))
  rcases Int.even_or_odd q with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · left; rw [show i = ((2 ^ s : ℕ) : ℤ) * r by rw [hq, hsplit]; ring,
      zpow_mul, zpow_natCast, hx0, one_zpow]
  · right; rw [show i = ((2 ^ s : ℕ) : ℤ) * r + (2 ^ (s - 1) : ℕ) by rw [hq, hsplit]; ring,
      zpow_add, zpow_mul, zpow_natCast, hx0, one_zpow, one_mul, zpow_natCast]

private lemma exists_pow_two_pow_ne_one_and_sq_eq_one {X : Type*} [Group X] {s : ℕ} {g : X}
    (hg_pow : g ^ (2 ^ s) = 1) (hg_ne : g ≠ 1) :
    ∃ r : ℕ, g ^ (2 ^ r) ≠ 1 ∧ (g ^ (2 ^ r)) ^ 2 = 1 := by
  induction s with
  | zero => rw [pow_zero, pow_one] at hg_pow; exact absurd hg_pow hg_ne
  | succ s ih =>
    by_cases hs : g ^ (2 ^ s) = 1
    · exact ih hs
    · exact ⟨s, hs, by rw [← pow_mul, ← pow_succ, hg_pow]⟩

private lemma closure_pair_commute_decomp {X : Type*} [Group X] {u v : X} (huv : Commute u v)
    {x : X} (hx : x ∈ Subgroup.closure ({u, v} : Set X)) :
    ∃ x1 ∈ Subgroup.zpowers u, ∃ x2 ∈ Subgroup.zpowers v, x = x1 * x2 := by
  refine Subgroup.closure_induction
    (p := fun x _ ↦ ∃ x1 ∈ Subgroup.zpowers u, ∃ x2 ∈ Subgroup.zpowers v, x = x1 * x2)
    ?_ ?_ ?_ ?_ hx
  · intro t ht
    rcases ht with ht | ht
    · exact ⟨u, Subgroup.mem_zpowers u, 1, one_mem _, by rw [ht, mul_one]⟩
    · exact ⟨1, one_mem _, v, Subgroup.mem_zpowers v, by rw [ht, one_mul]⟩
  · exact ⟨1, one_mem _, 1, one_mem _, (mul_one 1).symm⟩
  · rintro _ _ _ _ ⟨_, ⟨i1, rfl⟩, _, ⟨i2, rfl⟩, h1⟩ ⟨_, ⟨j1, rfl⟩, _, ⟨j2, rfl⟩, h2⟩
    have hc := (huv.symm.zpow_left i2).zpow_right j1
    exact ⟨u ^ (i1 + j1), zpow_mem (Subgroup.mem_zpowers u) _,
      v ^ (i2 + j2), zpow_mem (Subgroup.mem_zpowers v) _, by
      rw [h1, h2, zpow_add, zpow_add, mul_assoc (u ^ i1) (v ^ i2), ← mul_assoc (v ^ i2), hc.eq,
        mul_assoc (u ^ j1), ← mul_assoc]⟩
  · rintro _ _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, h1⟩
    have hc := ((huv.zpow_left i).zpow_right j).inv_left.inv_right
    exact ⟨(u ^ i)⁻¹, inv_mem (zpow_mem (Subgroup.mem_zpowers u) _),
      (v ^ j)⁻¹, inv_mem (zpow_mem (Subgroup.mem_zpowers v) _), by
      rw [h1, mul_inv_rev, hc.symm.eq]⟩

private def projCD (k m n : ℕ) : ↥(groupH k m n) →* C n × D m :=
  (MonoidHom.snd (K k) (C n × D m)).comp (groupH k m n).subtype

private noncomputable def projCDAlg (F : Type*) [CommSemiring F] (k m n : ℕ) :
    AlgH F k m n →ₐ[F] MonoidAlgebra F (C n × D m) :=
  MonoidAlgebra.mapDomainAlgHom F F (projCD k m n)

private lemma projCDAlg_single {F : Type*} [CommSemiring F] {k m n : ℕ} (g : ↥(groupH k m n)) :
    projCDAlg F k m n (MonoidAlgebra.single g 1) = MonoidAlgebra.single (projCD k m n g) 1 :=
  MonoidAlgebra.mapDomain_single

private lemma projCD_involution_vals {F : Type*} [Field F] [CharP F 2] {k m n : ℕ}
    (hk : 3 ≤ k) (hmk : k ≤ m) (hnm : m < n) {ζ : (AlgH F k m n)ˣ}
    (hζ : (ζ : AlgH F k m n) ∈ Subalgebra.center F (AlgH F k m n))
    (hζ_pow : ζ ^ (2 ^ (m - 1)) = 1)
    {xTilde : ↥(groupH k m n)} (hx : xTilde⁻¹ * zH k m n * xTilde ≠ zH k m n) :
    let π := projCDAlg F k m n
    let w1 := π (((xUnit F k m n ^ 2) ^ (2 ^ (n - 2)) : (AlgH F k m n)ˣ) : AlgH F k m n)
    let w2 := π (((tildeBetaUnit ζ xTilde ^ 2) ^ (2 ^ (m - 2)) : (AlgH F k m n)ˣ) : AlgH F k m n)
    w1 ≠ w2 ∧ w1 ≠ 1 ∧ w2 ≠ 1 := by
  intro π w1 w2
  let g0 : C n × D m := projCD k m n (xTilde ^ (2 ^ (m - 1)))
  have hw1 : w1 = MonoidAlgebra.single (cGen n ^ (2 ^ (n - 1)), (1 : D m)) 1 := by
    have hexp : 2 * 2 ^ (n - 2) = 2 ^ (n - 1) := by
      rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]
    change π (((xUnit F k m n ^ 2) ^ (2 ^ (n - 2)) : (AlgH F k m n)ˣ) : AlgH F k m n) = _
    rw [← pow_mul, hexp, Units.val_pow_eq_pow_val, coe_xUnit, MonoidAlgebra.single_pow, one_pow,
      projCDAlg_single]
    simp [projCD]
  have hw2 : w2 = 1 + MonoidAlgebra.single g0 1 +
      MonoidAlgebra.single (g0 * (1, dGen m ^ (2 ^ (m - 1)))) 1 := by
    have hexp : 2 * 2 ^ (m - 2) = 2 ^ (m - 1) := by
      rw [← pow_succ', show m - 2 + 1 = m - 1 by omega]
    obtain ⟨hsub1, -⟩ := tildeBetaElem_two_pow_sub_one_and_m hk hmk hζ hζ_pow hx
    change π (((tildeBetaUnit ζ xTilde ^ 2) ^ (2 ^ (m - 2)) : _) : AlgH F k m n) = _
    rw [← pow_mul, hexp, Units.val_pow_eq_pow_val, coe_tildeBetaUnit, hsub1]
    have hπ_gam : π (gammaElem F k m n) = 0 := by
      have hz_eq : projCD k m n ((xH k m n)⁻¹ * zH k m n * xH k m n) =
          projCD k m n (zH k m n) := by simp [projCD]
      dsimp only [gammaElem]
      rw [map_add, projCDAlg_single, projCDAlg_single, hz_eq]
      exact add_self_alg (F := F) _
    have hπ_dSq : projCD k m n (dSqH k m n ^ (2 ^ (m - 2))) =
        ((1 : C n), dGen m ^ (2 ^ (m - 1))) := by
      rw [map_pow, show projCD k m n (dSqH k m n) = ((1 : C n), dGen m ^ 2) by simp [projCD],
        Prod.ext_iff]
      exact ⟨by simp, by rw [Prod.pow_snd, ← pow_mul, hexp]⟩
    rw [map_add, map_one, map_mul, map_add, map_add, map_one, map_pow, hπ_gam,
      zero_pow (pow_ne_zero _ (by decide)), add_zero, projCDAlg_single, projCDAlg_single, hπ_dSq,
      mul_add, mul_one, MonoidAlgebra.single_mul_single, mul_one, add_assoc]
  have hc_ne : cGen n ^ (2 ^ (n - 1)) ≠ 1 := dGen_pow_ne_one (by omega)
  have hd_ne : dGen m ^ (2 ^ (m - 1)) ≠ 1 := dGen_pow_ne_one (by omega)
  have hg0_fst : g0.1 ≠ 1 := snd_fst_pow_two_pow_sub_one_ne_one_of_conj_zH_ne hk hmk hnm hx
  have hg0_ne1 : g0 ≠ 1 := fun h ↦ hg0_fst (congrArg Prod.fst h)
  have hg0d_ne1 : g0 * (1, dGen m ^ (2 ^ (m - 1))) ≠ 1 := fun h ↦
    hg0_fst (by simpa using congrArg Prod.fst h)
  have hg0d_neg0 : g0 * (1, dGen m ^ (2 ^ (m - 1))) ≠ g0 := fun h ↦
    hd_ne (mul_left_cancel (a := g0.2) (by simpa using congrArg Prod.snd h))
  classical
  refine ⟨fun heq ↦ ?_, fun h1 ↦ ?_, fun h1 ↦ ?_⟩
  · have hval := congrArg (fun x : MonoidAlgebra F (C n × D m) ↦ x.coeff 1) heq
    have hp1 : (cGen n ^ (2 ^ (n - 1)), (1 : D m)) ≠ 1 := fun h ↦ hc_ne (congrArg Prod.fst h)
    rw [hw1, hw2] at hval
    simp only [MonoidAlgebra.one_def, coeff_add_apply, coeff_single_eq, hp1, hg0_ne1, hg0d_ne1,
      ↓reduceIte, add_zero] at hval
    exact zero_ne_one hval
  · have hval := congrArg (fun x : MonoidAlgebra F (C n × D m) ↦
      x.coeff (cGen n ^ (2 ^ (n - 1)), 1)) h1
    have hp1 : (1 : C n × D m) ≠ (cGen n ^ (2 ^ (n - 1)), 1) := fun h ↦
      hc_ne (congrArg Prod.fst h).symm
    rw [hw1] at hval
    simp only [MonoidAlgebra.one_def, coeff_single_eq, hp1, ↓reduceIte] at hval
    exact one_ne_zero hval
  · have hval := congrArg (fun x : MonoidAlgebra F (C n × D m) ↦ x.coeff g0) h1
    rw [hw2] at hval
    simp only [MonoidAlgebra.one_def, coeff_add_apply, coeff_single_eq, hg0_ne1.symm, hg0d_neg0,
      ↓reduceIte, zero_add, add_zero] at hval
    exact one_ne_zero hval

private lemma sq_subgroups_disjoint_of_hom {U Q : Type*} [Group U] [Group Q]
    {a b : U} {m n : ℕ} (hm : 2 ≤ m) (hnm : m < n)
    (ha_ord : orderOf a = 2 ^ n) (hb_ord : orderOf b = 2 ^ m)
    (hcomm_ab2 : Commute (a ^ 2) (b ^ 2))
    (πU : U →* Q) (hcomm_Q : ∀ x y : Q, x * y = y * x)
    (hπ12 : πU ((a ^ 2) ^ (2 ^ (n - 2))) ≠ πU ((b ^ 2) ^ (2 ^ (m - 2))))
    (hπ11 : πU ((a ^ 2) ^ (2 ^ (n - 2))) ≠ 1)
    (hπ21 : πU ((b ^ 2) ^ (2 ^ (m - 2))) ≠ 1) :
    Subgroup.zpowers (a ^ 2) ⊓ Subgroup.zpowers (b ^ 2) = ⊥ ∧
      Subgroup.closure ({a ^ 2, b ^ 2} : Set U) ⊓ commutator U = ⊥ := by
  have ha2_ord : orderOf (a ^ 2) = 2 ^ (n - 1) := by
    rw [orderOf_pow_of_dvd (by decide) (by rw [ha_ord]; exact dvd_pow_self 2 (by omega)), ha_ord]
    nth_rw 1 [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ]
    exact Nat.mul_div_cancel _ (by decide : 0 < 2)
  have hb2_ord : orderOf (b ^ 2) = 2 ^ (m - 1) := by
    rw [orderOf_pow_of_dvd (by decide) (by rw [hb_ord]; exact dvd_pow_self 2 (by omega)), hb_ord]
    nth_rw 1 [← Nat.sub_add_cancel (by omega : 1 ≤ m), pow_succ]
    exact Nat.mul_div_cancel _ (by decide : 0 < 2)
  let u1 : U := (a ^ 2) ^ (2 ^ (n - 2))
  let u2 : U := (b ^ 2) ^ (2 ^ (m - 2))
  have hn2 : n - 1 - 1 = n - 2 := by omega
  have hm2 : m - 1 - 1 = m - 2 := by omega
  have ha2_pow : (a ^ 2) ^ (2 ^ (n - 1)) = 1 := ha2_ord ▸ pow_orderOf_eq_one (a ^ 2)
  have hb2_pow : (b ^ 2) ^ (2 ^ (m - 1)) = 1 := hb2_ord ▸ pow_orderOf_eq_one (b ^ 2)
  have hdisj_sq : Subgroup.zpowers (a ^ 2) ⊓ Subgroup.zpowers (b ^ 2) = ⊥ := by
    rw [eq_bot_iff]; intro g ⟨hga, hgb⟩; rw [Subgroup.mem_bot]
    by_contra hg_ne
    have hg_pow : g ^ (2 ^ (n - 1)) = 1 := by
      obtain ⟨i, rfl⟩ := hga
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ha2_pow, one_zpow]
    obtain ⟨r, hgr_ne, hgr_sq⟩ := exists_pow_two_pow_ne_one_and_sq_eq_one hg_pow hg_ne
    rcases mem_zpowers_sq_eq_one_or_involution (by omega) ha2_ord (pow_mem hga (2 ^ r)) hgr_sq
      with h1 | h1
    · exact hgr_ne h1
    · rcases mem_zpowers_sq_eq_one_or_involution (by omega) hb2_ord (pow_mem hgb (2 ^ r)) hgr_sq
        with h2 | h2
      · exact hgr_ne h2
      · rw [hn2] at h1; rw [hm2] at h2
        exact hπ12 (congrArg πU (h1.symm.trans h2))
  refine ⟨hdisj_sq, eq_bot_iff.mpr fun g ⟨hg_cl, hg_comm⟩ ↦ Subgroup.mem_bot.mpr ?_⟩
  have hcomm_ker : commutator U ≤ πU.ker := by
    rw [_root_.commutator_def, Subgroup.commutator_le]; intro p _ q _
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact hcomm_Q _ _
  by_contra hg_ne
  have hg_pow : g ^ (2 ^ (n - 1)) = 1 := by
    obtain ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩ := closure_pair_commute_decomp hcomm_ab2 hg_cl
    obtain ⟨t, ht⟩ : 2 ^ (m - 1) ∣ 2 ^ (n - 1) := pow_dvd_pow 2 (by omega)
    rw [((hcomm_ab2.zpow_left i).zpow_right j).mul_pow, ← zpow_natCast, ← zpow_mul, mul_comm i,
      zpow_mul, zpow_natCast, ha2_pow, one_zpow, one_mul, ht, pow_mul,
      ← zpow_natCast ((b ^ 2) ^ j), ← zpow_mul, mul_comm j, zpow_mul, zpow_natCast, hb2_pow,
      one_zpow, one_pow]
  obtain ⟨r, hgr_ne, hgr_sq⟩ := exists_pow_two_pow_ne_one_and_sq_eq_one hg_pow hg_ne
  obtain ⟨x1, hx1, x2, hx2, hv_eq⟩ := closure_pair_commute_decomp hcomm_ab2 (pow_mem hg_cl (2 ^ r))
  have hc12 : Commute x1 x2 := by
    obtain ⟨i, rfl⟩ := hx1; obtain ⟨j, rfl⟩ := hx2
    exact (hcomm_ab2.zpow_left i).zpow_right j
  have hmul1 : x1 ^ 2 * x2 ^ 2 = 1 := by rw [← hc12.mul_pow, ← hv_eq, hgr_sq]
  have hx1_sq : x1 ^ 2 = 1 := by
    have hx1_mem : x1 ^ 2 ∈ Subgroup.zpowers (a ^ 2) ⊓ Subgroup.zpowers (b ^ 2) :=
      ⟨(Subgroup.zpowers (a ^ 2)).pow_mem hx1 2,
        eq_inv_of_mul_eq_one_left hmul1 ▸
          (Subgroup.zpowers (b ^ 2)).inv_mem ((Subgroup.zpowers (b ^ 2)).pow_mem hx2 2)⟩
    rw [hdisj_sq, Subgroup.mem_bot] at hx1_mem
    exact hx1_mem
  have hx2_sq : x2 ^ 2 = 1 := by rwa [hx1_sq, one_mul] at hmul1
  have hπv : πU (g ^ (2 ^ r)) = 1 := hcomm_ker (pow_mem hg_comm (2 ^ r))
  rcases mem_zpowers_sq_eq_one_or_involution (by omega) ha2_ord hx1 hx1_sq with hx1_eq | hx1_eq <;>
    rcases mem_zpowers_sq_eq_one_or_involution (by omega) hb2_ord hx2 hx2_sq with hx2_eq | hx2_eq
  · rw [hx1_eq, hx2_eq, mul_one] at hv_eq; exact hgr_ne hv_eq
  · rw [hm2] at hx2_eq
    rw [hx1_eq, hx2_eq, one_mul] at hv_eq; rw [hv_eq] at hπv; exact hπ21 hπv
  · rw [hn2] at hx1_eq
    rw [hx1_eq, hx2_eq, mul_one] at hv_eq; rw [hv_eq] at hπv; exact hπ11 hπv
  · rw [hn2] at hx1_eq; rw [hm2] at hx2_eq
    rw [hx1_eq, hx2_eq] at hv_eq; rw [hv_eq, map_mul] at hπv
    have hu2_sq : u2 ^ 2 = 1 := by
      dsimp only [u2]
      rw [← pow_mul, show 2 ^ (m - 2) * 2 = 2 ^ (m - 1) by
        rw [mul_comm, ← pow_succ', show m - 2 + 1 = m - 1 by omega], hb2_pow]
    have hπu2_inv : πU u2 = (πU u2)⁻¹ :=
      (inv_eq_of_mul_eq_one_right (by rw [← sq, ← map_pow, hu2_sq, map_one])).symm
    exact hπ12 ((eq_inv_of_mul_eq_one_left hπv).trans hπu2_inv.symm)

private lemma sq_subgroups_disjoint_aux {F : Type*} [Field F] [CharP F 2] {k m n : ℕ}
    (hk : 3 ≤ k) (hmk : k ≤ m) (hnm : m < n) {ζ : (AlgH F k m n)ˣ}
    (hζ : (ζ : AlgH F k m n) ∈ Subalgebra.center F (AlgH F k m n))
    (hζ_pow : ζ ^ (2 ^ (m - 1)) = 1)
    {xTilde : ↥(groupH k m n)} (hx : xTilde⁻¹ * zH k m n * xTilde ≠ zH k m n) :
    let U := tildeBetaGroupG ζ xTilde
    let a : ↥U := ⟨xUnit F k m n, Subgroup.subset_closure (by simp)⟩
    let b : ↥U := ⟨tildeBetaUnit ζ xTilde, Subgroup.subset_closure (by simp)⟩
    Subgroup.zpowers (a ^ 2) ⊓ Subgroup.zpowers (b ^ 2) = ⊥ ∧
      Subgroup.closure ({a ^ 2, b ^ 2} : Set ↥U) ⊓ commutator ↥U = ⊥ := by
  intro U a b
  have ha_ord : orderOf a = 2 ^ n := by
    rw [← orderOf_injective U.subtype Subtype.coe_injective]; exact orderOf_xUnit F (by omega)
  have hb_ord : orderOf b = 2 ^ m := by
    rw [← orderOf_injective U.subtype Subtype.coe_injective]
    exact orderOf_tildeBetaUnit_of_pow hk hmk hnm hζ hζ_pow hx
  have hcomm_ab2 : Commute (a ^ 2) (b ^ 2) := Subtype.ext (Units.ext (by
    have hz := Subalgebra.mem_center_iff.mp (tildeBetaElem_sq_mem_center hζ hx)
      (MonoidAlgebra.single (xH k m n) 1 ^ 2)
    simpa only [a, b, Subgroup.coe_mul, Subgroup.coe_pow, Units.val_mul,
      Units.val_pow_eq_pow_val, coe_tildeBetaUnit, coe_xUnit] using hz))
  let πU : ↥U →* (MonoidAlgebra F (C n × D m))ˣ :=
    (Units.map (projCDAlg F k m n).toMonoidHom).comp U.subtype
  have hπu1_val : ((πU ((a ^ 2) ^ (2 ^ (n - 2))) : (MonoidAlgebra F (C n × D m))ˣ) :
        MonoidAlgebra F (C n × D m)) =
      projCDAlg F k m n
        (((xUnit F k m n ^ 2) ^ (2 ^ (n - 2)) : (AlgH F k m n)ˣ) : AlgH F k m n) := by
    simp only [πU, a, MonoidHom.comp_apply, Subgroup.coe_subtype, Subgroup.coe_pow,
      Units.coe_map]
    rfl
  have hπu2_val : ((πU ((b ^ 2) ^ (2 ^ (m - 2))) : (MonoidAlgebra F (C n × D m))ˣ) :
        MonoidAlgebra F (C n × D m)) =
      projCDAlg F k m n
        (((tildeBetaUnit ζ xTilde ^ 2) ^ (2 ^ (m - 2)) : (AlgH F k m n)ˣ) : AlgH F k m n) := by
    simp only [πU, b, MonoidHom.comp_apply, Subgroup.coe_subtype, Subgroup.coe_pow,
      Units.coe_map]
    rfl
  obtain ⟨hw12, hw11, hw21⟩ := projCD_involution_vals hk hmk hnm hζ hζ_pow hx
  refine sq_subgroups_disjoint_of_hom (by omega) hnm ha_ord hb_ord hcomm_ab2 πU
    (fun x y ↦ Units.ext (mul_comm _ _)) ?_ ?_ ?_
  · exact fun heq ↦ hw12 (hπu1_val.symm.trans ((congrArg Units.val heq).trans hπu2_val))
  · exact fun heq ↦ hw11 (hπu1_val.symm.trans ((congrArg Units.val heq).trans Units.val_one))
  · exact fun heq ↦ hw21 (hπu2_val.symm.trans ((congrArg Units.val heq).trans Units.val_one))

private lemma exists_pow_two_pow_eq_one_of_augmentation_eq_one {F : Type*} [Field F] [CharP F 2]
    {k m n : ℕ} {u : (AlgH F k m n)ˣ}
    (haug : MonoidAlgebra.augmentation F ↥(groupH k m n) u = 1) :
    ∃ M : ℕ, u ^ (2 ^ M) = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨M, hM⟩ :=
    MonoidAlgebra.augmentationIdeal_pow_eq_bot_of_isPGroup F ↥(groupH k m n) (isPGroup_groupH k m n)
  have hker : (u : AlgH F k m n) - 1 ∈
      RingHom.ker (MonoidAlgebra.augmentation F ↥(groupH k m n)) := by
    rw [RingHom.mem_ker, map_sub, haug, map_one, sub_self]
  have hpow0 : ((u : AlgH F k m n) - 1) ^ (2 ^ M) = 0 := by
    rw [← Ideal.mem_bot, ← hM]
    exact Ideal.pow_le_pow_right Nat.lt_two_pow_self.le (Ideal.pow_mem_pow hker (2 ^ M))
  rw [sub_one_two_pow_alg (F := F)] at hpow0
  exact ⟨M, Units.ext (by simpa using sub_eq_zero.mp hpow0)⟩

/-- For any unit $\zeta$ of augmentation $1$, $\langle x, \tilde{\beta} \rangle$ is a $2$-group.
-/
theorem isPGroup_tildeBetaGroupG {F : Type*} [Field F] [CharP F 2] {k m n : ℕ}
    {ζ : (MonoidAlgebra F ↥(groupH k m n))ˣ}
    (hζ_aug : MonoidAlgebra.augmentation F ↥(groupH k m n) ζ = 1)
    (xTilde : ↥(groupH k m n)) : IsPGroup 2 ↥(tildeBetaGroupG ζ xTilde) := by
  rintro ⟨u, hu⟩
  have haug_u : MonoidAlgebra.augmentation F ↥(groupH k m n) u = 1 := by
    rw [tildeBetaGroupG_def] at hu
    refine Subgroup.closure_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [Units.val_mul, map_mul, hx, hy, one_mul])
      (fun x _ hx ↦ by
        have h1 : MonoidAlgebra.augmentation F ↥(groupH k m n) (x * x⁻¹ : _) = 1 := by simp
        rwa [Units.val_mul, map_mul, hx, one_mul] at h1) hu
    rintro v (rfl | rfl)
    · simp
    · have h11 : (1 : F) + 1 = 0 := by
        rw [← Nat.cast_one, ← Nat.cast_add]; exact CharP.cast_eq_zero F 2
      simp [tildeBetaElem, hζ_aug, h11]
  obtain ⟨M, hM⟩ := exists_pow_two_pow_eq_one_of_augmentation_eq_one haug_u
  exact ⟨M, Subtype.ext hM⟩

/-- **Subgroup isomorphism $\langle x, \tilde{\beta} \rangle \cong G$** for $3 \le k \le m < n$
when $\zeta$ is central of augmentation $1$ with $\zeta^{2^{m-1}} = 1$ and $z^{\tilde{x}} \ne z$.
-/
theorem nonempty_mulEquiv_tildeBetaGroupG_of_pow {F : Type*} [Field F] [CharP F 2] {k m n : ℕ}
    (hk : 3 ≤ k) (hmk : k ≤ m) (hnm : m < n) {ζ : (MonoidAlgebra F ↥(groupH k m n))ˣ}
    (hζ : (ζ : MonoidAlgebra F ↥(groupH k m n)) ∈
      Subalgebra.center F (MonoidAlgebra F ↥(groupH k m n)))
    (hζ_aug : MonoidAlgebra.augmentation F ↥(groupH k m n) ζ = 1)
    (hζ_pow : ζ ^ (2 ^ (m - 1)) = 1)
    {xTilde : ↥(groupH k m n)} (hx : xTilde⁻¹ * zH k m n * xTilde ≠ zH k m n) :
    Nonempty (↥(tildeBetaGroupG ζ xTilde) ≃* ↥(groupG k m n)) := by
  let U := tildeBetaGroupG ζ xTilde
  let a : ↥U := ⟨xUnit F k m n, Subgroup.subset_closure (by simp)⟩
  let b : ↥U := ⟨tildeBetaUnit ζ xTilde, Subgroup.subset_closure (by simp)⟩
  have hgen : Subgroup.closure ({a, b} : Set ↥U) = ⊤ := by
    rw [← Subgroup.map_subtype_inj, Subgroup.map_top, Subgroup.range_subtype, MonoidHom.map_closure]
    simp only [Set.image_insert_eq, Set.image_singleton, Subgroup.coe_subtype, a, b]
    exact (tildeBetaGroupG_def ζ xTilde).symm
  have ha_ord : orderOf a = 2 ^ n := by
    rw [← orderOf_injective U.subtype Subtype.coe_injective]; exact orderOf_xUnit F (by omega)
  have hb_ord : orderOf b = 2 ^ m := by
    rw [← orderOf_injective U.subtype Subtype.coe_injective]
    exact orderOf_tildeBetaUnit_of_pow hk hmk hnm hζ hζ_pow hx
  have ha2_cent : a ^ 2 ∈ Subgroup.center ↥U := Subgroup.mem_center_iff.mpr fun g ↦
    Subtype.ext (Units.ext (by
      simpa [a, MonoidAlgebra.single_pow] using Subalgebra.mem_center_iff.mp
        (single_mem_center_of_mem_center (F := F) (xH_sq_mem_center k m n)) g.1.1))
  have hb2_cent : b ^ 2 ∈ Subgroup.center ↥U := Subgroup.mem_center_iff.mpr fun g ↦
    Subtype.ext (Units.ext (by
      simpa [b] using Subalgebra.mem_center_iff.mp (tildeBetaElem_sq_mem_center hζ hx) g.1.1))
  have hcomm_card : Nat.card ↥(commutator ↥U) = 2 ^ (k - 1) := by
    rw [commutator_eq_zpowers_of_sq_central hgen ha2_cent hb2_cent, Nat.card_zpowers,
      ← orderOf_injective U.subtype Subtype.coe_injective]
    simpa [a, b] using orderOf_commutator_tildeBetaUnit_xUnit hk hζ xTilde
  obtain ⟨hdisj_sq, hdisj_comm⟩ := sq_subgroups_disjoint_aux hk hmk hnm hζ hζ_pow hx
  exact nonempty_mulEquiv_groupG_of_twoGroup hk hmk hnm
    (isPGroup_tildeBetaGroupG hζ_aug xTilde) hgen ha_ord hb_ord ha2_cent hb2_cent
    hcomm_card hdisj_comm hdisj_sq

private lemma ker_augmentation_le_span_gens_sup_sq {F : Type*} [Field F] (k m n : ℕ) :
    (RingHom.ker (MonoidAlgebra.augmentation F ↥(groupH k m n))).restrictScalars F ≤
      Submodule.span F {MonoidAlgebra.single (xH k m n) 1 - 1,
          MonoidAlgebra.single (zH k m n) 1 - 1} ⊔
        ((RingHom.ker (MonoidAlgebra.augmentation F ↥(groupH k m n))) ^ 2).restrictScalars
          F := by
  let I := RingHom.ker (MonoidAlgebra.augmentation F ↥(groupH k m n))
  let M := Submodule.span F {MonoidAlgebra.single (xH k m n) (1 : F) - 1,
    MonoidAlgebra.single (zH k m n) 1 - 1} ⊔ (I ^ 2).restrictScalars F
  have hker (g : ↥(groupH k m n)) : MonoidAlgebra.single g (1 : F) - 1 ∈ I := by
    rw [RingHom.mem_ker, map_sub, MonoidAlgebra.augmentation_single, map_one, sub_self]
  have hg_mem (g : ↥(groupH k m n)) : MonoidAlgebra.single g (1 : F) - 1 ∈ M := by
    have hg_top : g ∈ Subgroup.closure ({xH k m n, zH k m n} : Set ↥(groupH k m n)) := by
      rw [closure_xH_zH]; exact Subgroup.mem_top g
    refine Subgroup.closure_induction
      (p := fun g _ ↦ MonoidAlgebra.single g (1 : F) - 1 ∈ M) ?_ ?_ ?_ ?_ hg_top
    · intro u hu
      rcases hu with rfl | rfl <;>
        exact Submodule.mem_sup_left (Submodule.subset_span (by simp))
    · rw [MonoidAlgebra.one_def, sub_self]; exact zero_mem M
    · intro a b _ _ ha hb
      have heq : MonoidAlgebra.single (a * b) (1 : F) - 1 = (MonoidAlgebra.single a 1 - 1) +
          (MonoidAlgebra.single b 1 - 1) +
          (MonoidAlgebra.single a 1 - 1) * (MonoidAlgebra.single b 1 - 1) := by
        rw [← mul_one (1 : F), ← MonoidAlgebra.single_mul_single]
        simp only [sub_mul, mul_sub, one_mul, mul_one]
        abel
      rw [heq]
      exact add_mem (add_mem ha hb)
        (Submodule.mem_sup_right (ideal_ker_mul_mem_sq (hker a) (hker b)))
    · intro a _ ha
      have h1 : MonoidAlgebra.single a⁻¹ (1 : F) * MonoidAlgebra.single a 1 = 1 := by
        rw [MonoidAlgebra.single_mul_single, inv_mul_cancel, mul_one, MonoidAlgebra.one_def]
      have heq : MonoidAlgebra.single a⁻¹ (1 : F) - 1 = -(MonoidAlgebra.single a 1 - 1) -
          (MonoidAlgebra.single a⁻¹ 1 - 1) * (MonoidAlgebra.single a 1 - 1) := by
        simp only [sub_mul, mul_sub, h1, one_mul, mul_one]
        abel
      rw [heq]
      exact sub_mem (neg_mem ha)
        (Submodule.mem_sup_right (ideal_ker_mul_mem_sq (hker a⁻¹) (hker a)))
  intro w hw
  have hw_aug : MonoidAlgebra.augmentation F ↥(groupH k m n) w = 0 := hw
  have hw_eq : w - (MonoidAlgebra.augmentation F ↥(groupH k m n) w) •
      (1 : AlgH F k m n) ∈ M :=
    MonoidAlgebra.induction_on
      (motive := fun w : AlgH F k m n ↦
        w - (MonoidAlgebra.augmentation F ↥(groupH k m n) w) • (1 : AlgH F k m n) ∈ M)
      w (fun g ↦ by simpa [MonoidAlgebra.augmentation_single] using hg_mem g)
      (fun a b ha hb ↦ by
        rw [map_add, add_smul, show a + b - (MonoidAlgebra.augmentation F _ a • 1 +
            MonoidAlgebra.augmentation F _ b • 1) =
            (a - MonoidAlgebra.augmentation F _ a • 1) +
              (b - MonoidAlgebra.augmentation F _ b • 1) by abel]
        exact add_mem ha hb)
      (fun c a ha ↦ by
        rw [← MonoidAlgebra.augmentationLinearMap_apply, LinearMap.map_smul,
          MonoidAlgebra.augmentationLinearMap_apply, smul_eq_mul, mul_smul, ← smul_sub]
        exact M.smul_mem c ha)
  simpa [hw_aug] using hw_eq

/-- **Jennings spanning for $\langle x, \tilde{\beta} \rangle$** whenever $\zeta - 1 \in
\Delta_F(H)^2$. -/
theorem span_tildeBetaGroupG_of_mem_sq {F : Type*} [Field F] [CharP F 2] {k m n : ℕ}
    {ζ : (MonoidAlgebra F ↥(groupH k m n))ˣ}
    (hζ_sq : (ζ : MonoidAlgebra F ↥(groupH k m n)) - 1 ∈
      (RingHom.ker (MonoidAlgebra.augmentation F ↥(groupH k m n))) ^ 2)
    (xTilde : ↥(groupH k m n)) :
    Submodule.span F
      ((Units.val : (MonoidAlgebra F ↥(groupH k m n))ˣ → MonoidAlgebra F ↥(groupH k m n)) ''
        (tildeBetaGroupG ζ xTilde : Set (MonoidAlgebra F ↥(groupH k m n))ˣ)) = ⊤ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let I := RingHom.ker (MonoidAlgebra.augmentation F ↥(groupH k m n))
  let U := tildeBetaGroupG ζ xTilde
  let SU := Submodule.span F
    ((fun u : (AlgH F k m n)ˣ ↦ (u : AlgH F k m n) - 1) '' (U : Set (AlgH F k m n)ˣ))
  refine MonoidAlgebra.span_units_eq_top_of_ker_le_sup_sq (isPGroup_groupH k m n) U
    ((ker_augmentation_le_span_gens_sup_sq k m n).trans (sup_le ?_ le_sup_right))
  rw [Submodule.span_le]
  rintro w (rfl | rfl)
  · exact Submodule.mem_sup_left
      (Submodule.subset_span ⟨xUnit F k m n, Subgroup.subset_closure (by simp), rfl⟩)
  · have hb_mem : tildeBetaElem ζ xTilde - 1 ∈ SU :=
      Submodule.subset_span ⟨tildeBetaUnit ζ xTilde, Subgroup.subset_closure (by simp), by simp⟩
    have hker (g : ↥(groupH k m n)) : MonoidAlgebra.single g (1 : F) - 1 ∈ I := by
      rw [RingHom.mem_ker, map_sub, MonoidAlgebra.augmentation_single, map_one, sub_self]
    have hprod_sq : (MonoidAlgebra.single xTilde (1 : F) - 1) *
        (MonoidAlgebra.single (zH k m n) 1 - 1) ∈ I ^ 2 :=
      ideal_ker_mul_mem_sq (hker xTilde) (hker (zH k m n))
    have hz_eq : MonoidAlgebra.single (zH k m n) (1 : F) - 1 = (tildeBetaElem ζ xTilde - 1) +
        (((ζ : AlgH F k m n) - 1) +
          (MonoidAlgebra.single xTilde 1 - 1) * (MonoidAlgebra.single (zH k m n) 1 - 1)) := by
      rw [tildeBetaElem_def]
      simp only [sub_eq_add_alg (F := F), mul_add, add_mul, mul_one, one_mul]
      calc MonoidAlgebra.single (zH k m n) (1 : F) + 1
          = ((ζ : AlgH F k m n) + (ζ : AlgH F k m n)) +
              (MonoidAlgebra.single xTilde 1 + MonoidAlgebra.single xTilde 1) +
              (MonoidAlgebra.single xTilde 1 * MonoidAlgebra.single (zH k m n) 1 +
                MonoidAlgebra.single xTilde 1 * MonoidAlgebra.single (zH k m n) 1) +
              ((1 : AlgH F k m n) + 1) + (MonoidAlgebra.single (zH k m n) 1 + 1) := by
            simp only [add_self_alg (F := F), zero_add]
        _ = _ := by abel
    rw [SetLike.mem_coe, hz_eq]
    exact add_mem (Submodule.mem_sup_left hb_mem)
      (Submodule.mem_sup_right (add_mem hζ_sq hprod_sq))

/-- Linear extension of a group isomorphism $U \simeq* G$ to an algebra isomorphism
$F[G] \simeq_F F[H]$ whenever $U \le (F[H])^\times$ spans $F[H]$. -/
noncomputable def algEquivOfMulEquivAndSpan {F : Type*} [Field F] {k m n : ℕ}
    (hk : 3 ≤ k) (hmk : k ≤ m) (hnm : m < n)
    {U : Subgroup (MonoidAlgebra F ↥(groupH k m n))ˣ} (e : ↥U ≃* ↥(groupG k m n))
    (hspan : Submodule.span F
      ((Units.val : (MonoidAlgebra F ↥(groupH k m n))ˣ → MonoidAlgebra F ↥(groupH k m n)) ''
        (U : Set (MonoidAlgebra F ↥(groupH k m n))ˣ)) = ⊤) :
    MonoidAlgebra F ↥(groupG k m n) ≃ₐ[F] MonoidAlgebra F ↥(groupH k m n) := by
  let ι : ↥(groupG k m n) →* AlgH F k m n :=
    (Units.coeHom (AlgH F k m n)).comp (U.subtype.comp e.symm.toMonoidHom)
  let Φ : MonoidAlgebra F ↥(groupG k m n) →ₐ[F] AlgH F k m n :=
    MonoidAlgebra.lift F (AlgH F k m n) ↥(groupG k m n) ι
  have hsurj : Function.Surjective Φ := by
    rw [← AlgHom.range_eq_top, eq_top_iff]; intro x _
    have hle : Submodule.span F ((Units.val : (AlgH F k m n)ˣ → AlgH F k m n) ''
        (U : Set (AlgH F k m n)ˣ)) ≤ Φ.range.toSubmodule := by
      rw [Submodule.span_le]; rintro _ ⟨u, hu, rfl⟩
      exact ⟨MonoidAlgebra.single (e ⟨u, hu⟩) 1, by simp [Φ, ι]⟩
    exact hle (hspan ▸ Submodule.mem_top)
  classical
  let _ : Fintype ↥(groupG k m n) := Fintype.ofFinite _
  let _ : Fintype ↥(groupH k m n) := Fintype.ofFinite _
  let bG : Module.Basis ↥(groupG k m n) F (MonoidAlgebra F ↥(groupG k m n)) :=
    Finsupp.basisSingleOne.map (MonoidAlgebra.coeffLinearEquiv F).symm
  let bH : Module.Basis ↥(groupH k m n) F (AlgH F k m n) :=
    Finsupp.basisSingleOne.map (MonoidAlgebra.coeffLinearEquiv F).symm
  have _ : Module.Finite F (MonoidAlgebra F ↥(groupG k m n)) := Module.Finite.of_basis bG
  have _ : Module.Finite F (AlgH F k m n) := Module.Finite.of_basis bH
  have hfinrank : Module.finrank F (MonoidAlgebra F ↥(groupG k m n)) =
      Module.finrank F (AlgH F k m n) := by
    rw [Module.finrank_eq_card_basis bG, Module.finrank_eq_card_basis bH,
      ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      natCard_groupG hk hmk hnm, natCard_groupH hk hmk hnm]
  have hinj : Function.Injective Φ.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinrank).mpr hsurj
  exact AlgEquiv.ofBijective Φ ⟨hinj, hsurj⟩

end TiltedUnitTheory

end Papers.arxiv_2406_01810

end
