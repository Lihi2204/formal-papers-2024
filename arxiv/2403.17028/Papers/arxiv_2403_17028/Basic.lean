module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Matczak, A. Mućka, A. B. Romanowska,
   "Finitely generated dyadic convex sets", arXiv:2403.17028, https://arxiv.org/abs/2403.17028v1,
   DOI: https://doi.org/10.1142/S0218196723500273. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Group.Subgroup.RatLocalizedSubgroup
public import PaperLib.Data.Rat.DyadicUnit
public import PaperLib.RepresentationTheory.BurnsideRing.MappingTelescope
public import Mathlib.Algebra.Ring.Subring.Order
public import Mathlib.LinearAlgebra.AffineSpace.Basis
public import Mathlib.LinearAlgebra.AffineSpace.Midpoint
public import Mathlib.RingTheory.PrincipalIdealDomain

import Mathlib.Algebra.CharP.Invertible
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.RingTheory.Localization.PrincipalIdealRing

/-!
# Dyadic Rationals, Dyadic Affine Spaces, and Dyadic Midpoint Groupoids

This file establishes the algebraic and affine foundations for dyadic convex sets over the ring
`DyadicRat` ($\mathbb{D} = \mathbb{Z}[1/2] \le \mathbb{Q}$):

1. **The ring `DyadicRat` ($\mathbb{D} = \mathbb{Z}[1/2]$)**:
   ordered integral domain and principal ideal domain (`IsPrincipalIdealRing DyadicRat`),
   representation of elements as $a / 2^k$ ($a \in \mathbb{Z}, k \in \mathbb{N}$), characterization
   of `Ioo`, `Icc`, and `1 - r` on `DyadicRat`, order density between distinct real numbers, and
   dyadic affine combinations $ab\,\underline{r} = (1 - r)a + rb$.
2. **Dyadic midpoint operation and commutative binary modes ($\mathcal{CB}$-modes)**:
   the binary midpoint operation $x \circ_{\mathbb{D}} y = \frac{1}{2}(x + y)$ (`dyadicMid`),
   idempotence, commutativity, entropic law, cancellativity, midpoint subgroupoids
   (`DyadicGroupoid`), and subgroupoid closure (`dyadicClosure`).
3. **Dyadic affine spaces $\mathbb{D}^n$, submodules, and affine $\mathbb{D}$-hulls**:
   the standard embedding $\mathbb{D}^n \hookrightarrow \mathbb{R}^n$ (`dyadicToRealVec`),
   binary dyadic combinations generating $\mathbb{D}$-affine combinations, affine
   $\mathbb{D}$-subspaces and $\mathbb{D}$-affine hulls (`dyadicAffineHull`), structure of
   nonzero affine $\mathbb{D}$-subspaces of $\mathbb{D}$ as $m\mathbb{D} + c$ with $2^k\mathbb{D} =
   \mathbb{D}$ and $2^k(2l+1)\mathbb{D} = (2l+1)\mathbb{D}$, finite-dimensional subspaces and
   dimension (`dyadicDim`), and equivalence of subgroupoid closure with $\mathbb{D}_1$-affine
   combinations on finite generating sets (`mem_dyadicClosure_iff_exists_sum`).
4. **The dyadic affine group $\mathrm{GA}(n, \mathbb{D})$**:
   invertible affine equivalences of $\mathbb{D}^n$, their unique extension to $\mathbb{R}^n$, and
   preservation of midpoint operations, $\mathbb{D}$-affine hulls, and real convex hulls.

## Main declarations

- `DyadicRat`, `dyadicMid`, `DyadicGroupoid`, `dyadicClosure`
- `dyadicToReal`, `dyadicToRealVec`, `dyadicAffineHull`, `dyadicDim`
- `dyadicClosure_eq_setOf_dyadicUnitWeights`, `dyadicClosure_pair_eq_interval`
- `DyadicAffineEquiv`, `dyadicAffineEquivToReal`, `exists_dyadicAffineEquiv_standardSimplex`

## Source correspondence

Formalizes Section 1 and Sections 2.1, 2.5 (plus foundational lemmas of Section 3) of
K. Matczak, A. Mućka, and A. B. Romanowska, *Finitely generated dyadic convex sets*
(`arXiv:2403.17028v1`), including the characterization of $\mathbb{D}$ as a PID, subspaces
$m\mathbb{D}$ of $\mathbb{D}$, algebraic simplices in $\mathbb{D}^n$, and the affine group
$\mathrm{GA}(n, \mathbb{D})$.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function Set
open scoped BigOperators Pointwise

namespace Papers.arxiv_2403_17028

/-! ### The ring of dyadic rationals `DyadicRat` -/

/-- The commutative ring $\mathbb{D} = \mathbb{Z}[1/2] \le \mathbb{Q}$ of dyadic rational
numbers, realized as `Rat.subringInvPrime 2`. -/
abbrev DyadicRat : Type := Rat.subringInvPrime 2

private local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- `DyadicRat` is a principal ideal domain. -/
instance instIsPrincipalIdealRingDyadicRat : IsPrincipalIdealRing DyadicRat :=
  have : IsLocalization (Submonoid.powers (2 : ℤ)) DyadicRat :=
    Rat.instIsLocalizationAwaySubringInvPrime 2
  IsLocalization.isPrincipalIdealRing (Submonoid.powers (2 : ℤ)) DyadicRat

/-- The canonical ordered ring embedding $\mathbb{D} \hookrightarrow \mathbb{R}$. -/
noncomputable def dyadicToReal : DyadicRat →+*o ℝ where
  toFun d := (d.1 : ℝ)
  map_one' := by simp
  map_mul' _ _ := by push_cast; rfl
  map_zero' := by simp
  map_add' _ _ := by push_cast; rfl
  monotone' _ _ h := by exact Rat.cast_le.mpr h

/-- Unfolding `dyadicToReal` on `d : DyadicRat`. -/
theorem dyadicToReal_def (d : DyadicRat) : dyadicToReal d = (d.1 : ℝ) := rfl

@[simp, grind =]
theorem dyadicToReal_apply (d : DyadicRat) : dyadicToReal d = (d.1 : ℝ) := rfl

/-- `dyadicToReal` is injective. -/
theorem dyadicToReal_injective : Function.Injective dyadicToReal := by
  intro a b h
  apply Subtype.ext
  exact Rat.cast_injective (α := ℝ) h

/-- `dyadicToReal` preserves and reflects `<`. -/
theorem dyadicToReal_lt_iff {a b : DyadicRat} : dyadicToReal a < dyadicToReal b ↔ a < b := by
  change (a.1 : ℝ) < (b.1 : ℝ) ↔ a < b
  exact Rat.cast_lt.trans Iff.rfl

/-- `dyadicToReal` preserves and reflects `≤`. -/
theorem dyadicToReal_le_iff {a b : DyadicRat} : dyadicToReal a ≤ dyadicToReal b ↔ a ≤ b := by
  change (a.1 : ℝ) ≤ (b.1 : ℝ) ↔ a ≤ b
  exact Rat.cast_le.trans Iff.rfl

/-- Compatibility of `DyadicRat` with `ℝ` as an algebra via `dyadicToReal`. -/
noncomputable instance instAlgebraDyadicRatReal : Algebra DyadicRat ℝ :=
  RingHom.toAlgebra dyadicToReal.toRingHom

/-- An element $q \in \mathbb{Q}$ belongs to `DyadicRat` iff $q = a / 2^k$ for some
$a \in \mathbb{Z}$ and $k \in \mathbb{N}$. -/
theorem mem_dyadicRat_iff {q : ℚ} :
    q ∈ Rat.subringInvPrime 2 ↔ ∃ a : ℤ, ∃ k : ℕ, q = (a : ℚ) / (2 : ℚ) ^ k :=
  Rat.mem_subringInvPrime_iff_exists_div_pow Nat.prime_two

/-- Every dyadic rational can be written as $a / 2^k$ for some $a \in \mathbb{Z}$ and
$k \in \mathbb{N}$. -/
theorem exists_int_div_two_pow (d : DyadicRat) :
    ∃ a : ℤ, ∃ k : ℕ, d.1 = (a : ℚ) / (2 : ℚ) ^ k :=
  mem_dyadicRat_iff.mp d.2

/-- $1/2$ as an element of `DyadicRat`. -/
def dyadicHalf : DyadicRat :=
  ⟨1 / 2, by
    rw [mem_dyadicRat_iff]
    exact ⟨1, 1, by norm_num⟩⟩

/-- Unfolding `dyadicHalf`. -/
theorem dyadicHalf_def : dyadicHalf = ⟨1 / 2, mem_dyadicRat_iff.mpr ⟨1, 1, by norm_num⟩⟩ := rfl

@[simp, grind =]
theorem coe_dyadicHalf : (dyadicHalf : ℚ) = 1 / 2 := rfl

theorem dyadicToReal_dyadicHalf : dyadicToReal dyadicHalf = (1 / 2 : ℝ) := by
  simp

@[simp]
theorem two_mul_dyadicHalf : (2 : DyadicRat) * dyadicHalf = 1 := by
  apply Subtype.ext
  change ((2 : DyadicRat) : ℚ) * (dyadicHalf : ℚ) = (1 : ℚ)
  have h2 : ((2 : DyadicRat) : ℚ) = 2 := by norm_cast
  rw [h2, coe_dyadicHalf]
  norm_num

@[simp]
theorem dyadicHalf_mul_two : dyadicHalf * (2 : DyadicRat) = 1 := by
  apply Subtype.ext
  change (dyadicHalf : ℚ) * ((2 : DyadicRat) : ℚ) = (1 : ℚ)
  have h2 : ((2 : DyadicRat) : ℚ) = 2 := by norm_cast
  rw [h2, coe_dyadicHalf]
  norm_num

@[simp]
theorem dyadicHalf_add_dyadicHalf : dyadicHalf + dyadicHalf = 1 := by
  apply Subtype.ext
  change (dyadicHalf : ℚ) + (dyadicHalf : ℚ) = (1 : ℚ)
  rw [coe_dyadicHalf]
  norm_num

/-- Order density of `DyadicRat` in `ℝ`: between any $x < y$ in `ℝ` there lies a dyadic rational.
(Density Lemma in 1D.) -/
theorem exists_dyadicRat_btwn {x y : ℝ} (hxy : x < y) :
    ∃ d : DyadicRat, x < dyadicToReal d ∧ dyadicToReal d < y := by
  let k : ℤ := ⌊x⌋
  have hk_le : (k : ℝ) ≤ x := Int.floor_le x
  let N : ℕ := Nat.ceil (y - k) + 1
  have hN_pos : (0 : ℝ) < N := by positivity
  have hN_gt : y - k < N := by
    have := Nat.le_ceil (y - k)
    have : ((Nat.ceil (y - k) : ℕ) : ℝ) + 1 = (N : ℝ) := by push_cast [N]; ring
    linarith
  have hx0 : 0 ≤ (x - k) / N := div_nonneg (sub_nonneg.mpr hk_le) hN_pos.le
  have hy1 : (y - k) / N < 1 := (div_lt_one hN_pos).mpr hN_gt
  have hxy_div : (x - k) / N < (y - k) / N := div_lt_div_of_pos_right (by linarith) hN_pos
  obtain ⟨q, hq_mem, hxq, hqy⟩ :=
    Rat.exists_mem_dyadicUnitOpen_btwn hx0 hxy_div hy1.le
  rw [Rat.dyadicUnitOpen_def] at hq_mem
  obtain ⟨num, exp, -, -, rfl⟩ := hq_mem
  let d : DyadicRat :=
    ⟨k + (N : ℚ) * ((num : ℚ) / (2 : ℚ) ^ exp), by
      refine mem_dyadicRat_iff.mpr ⟨k * (2 : ℤ) ^ exp + (N : ℤ) * num, exp, ?_⟩
      push_cast
      have h2 : (2 : ℚ) ^ exp ≠ 0 := by positivity
      field_simp [h2]⟩
  refine ⟨d, ?_, ?_⟩
  · have hq1 : (x - k) / N < ((num : ℝ) / (2 : ℝ) ^ exp) := by simpa using hxq
    have hmul : x - k < N * ((num : ℝ) / (2 : ℝ) ^ exp) := (div_lt_iff₀' hN_pos).mp hq1
    have hd : dyadicToReal d = (k : ℝ) + (N : ℝ) * ((num : ℝ) / (2 : ℝ) ^ exp) := by
      simp [d]
    linarith
  · have hq2 : ((num : ℝ) / (2 : ℝ) ^ exp) < (y - k) / N := by simpa using hqy
    have hmul : (N : ℝ) * ((num : ℝ) / (2 : ℝ) ^ exp) < y - k := (lt_div_iff₀' hN_pos).mp hq2
    have hd : dyadicToReal d = (k : ℝ) + (N : ℝ) * ((num : ℝ) / (2 : ℝ) ^ exp) := by
      simp [d]
    linarith

/-- Multiplying by $1/2$ maps $[0, 2] \cap \mathbb{D}$ onto $[0, 1] \cap \mathbb{D}$. -/
theorem dyadicRat_mul_dyadicHalf_mem_Icc_iff (d : DyadicRat) :
    d * dyadicHalf ∈ Set.Icc (0 : DyadicRat) 1 ↔ d ∈ Set.Icc (0 : DyadicRat) 2 := by
  simp only [Set.mem_Icc, ← dyadicToReal_le_iff, map_mul, map_zero, map_one,
    dyadicToReal_dyadicHalf, map_ofNat]
  constructor <;> rintro ⟨h0, h1⟩ <;> constructor <;> linarith

/-- Dyadic rationals in `(0, 1)` are precisely elements of `Rat.dyadicUnitOpen`. -/
theorem mem_Ioo_dyadicRat_iff_mem_dyadicUnitOpen (d : DyadicRat) :
    d ∈ Set.Ioo (0 : DyadicRat) 1 ↔ d.1 ∈ Rat.dyadicUnitOpen := by
  rw [Set.mem_Ioo, Rat.mem_dyadicUnitOpen_iff_den_dvd_two_pow]
  change ((0 : ℚ) < d.1 ∧ d.1 < 1) ↔
    (0 < d.1 ∧ d.1 < 1 ∧ ∃ n : ℕ, d.1.den ∣ 2 ^ n)
  constructor
  · rintro ⟨h0, h1⟩
    obtain ⟨a, k, hk⟩ := exists_int_div_two_pow d
    refine ⟨h0, h1, k, ?_⟩
    have hdiv : d.1 = Rat.divInt a ((2 ^ k : ℕ) : ℤ) := by
      rw [hk, Rat.divInt_eq_div, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat]
    rw [hdiv]
    exact_mod_cast Rat.den_dvd a ((2 ^ k : ℕ) : ℤ)
  · rintro ⟨h0, h1, _⟩
    exact ⟨h0, h1⟩

/-! ### Dyadic midpoint operation and subgroupoids -/

section Midpoint

variable {E : Type*} [AddCommGroup E] [Module DyadicRat E]

/-- The binary dyadic midpoint (arithmetic mean) operation $x \circ y = \frac{1}{2}(x + y)$
on any `DyadicRat`-module `E`. -/
def dyadicMid (x y : E) : E := dyadicHalf • (x + y)

/-- Unfolding `dyadicMid`. -/
theorem dyadicMid_def (x y : E) : dyadicMid x y = dyadicHalf • (x + y) := rfl

@[simp, grind =]
theorem dyadicMid_self (x : E) : dyadicMid x x = x := by
  rw [dyadicMid_def, ← two_nsmul, ← Nat.cast_smul_eq_nsmul DyadicRat 2 x, smul_smul]
  change (dyadicHalf * (2 : DyadicRat)) • x = x
  rw [dyadicHalf_mul_two, one_smul]

theorem dyadicMid_comm (x y : E) : dyadicMid x y = dyadicMid y x := by
  rw [dyadicMid_def, dyadicMid_def, add_comm]

theorem dyadicMid_entropic (x y z w : E) :
    dyadicMid (dyadicMid x y) (dyadicMid z w) = dyadicMid (dyadicMid x z) (dyadicMid y w) := by
  simp only [dyadicMid_def, ← smul_add]
  congr 1
  abel_nf

theorem dyadicMid_left_cancel {x y z : E} (h : dyadicMid x y = dyadicMid x z) : y = z := by
  have h2 := congrArg ((2 : DyadicRat) • ·) h
  simp only [dyadicMid_def, smul_smul, two_mul_dyadicHalf, one_smul] at h2
  exact add_left_cancel h2

theorem dyadicMid_right_cancel {x y z : E} (h : dyadicMid x z = dyadicMid y z) : x = y := by
  rw [dyadicMid_comm x z, dyadicMid_comm y z] at h
  exact dyadicMid_left_cancel h

theorem dyadicMid_eq_affineCombo (x y : E) :
    dyadicMid x y = (1 - dyadicHalf) • x + dyadicHalf • y := by
  have h1 : (1 - dyadicHalf : DyadicRat) = dyadicHalf := by
    apply Subtype.ext; change 1 - (dyadicHalf : ℚ) = dyadicHalf; norm_num
  rw [h1, dyadicMid_def, smul_add]

theorem add_dyadicMid_right (a x y : E) :
    a + dyadicMid x y = dyadicMid (a + x) (a + y) := by
  have h2 : a = dyadicMid a a := (dyadicMid_self a).symm
  rw [dyadicMid_def, dyadicMid_def]
  nth_rw 1 [h2]
  rw [dyadicMid_def, ← smul_add]
  congr 1
  abel

theorem smul_dyadicMid (r : DyadicRat) (x y : E) :
    r • dyadicMid x y = dyadicMid (r • x) (r • y) := by
  rw [dyadicMid_def, dyadicMid_def, smul_comm, smul_add]

theorem linearMap_dyadicMid {F : Type*} [AddCommGroup F] [Module DyadicRat F]
    (f : E →ₗ[DyadicRat] F) (x y : E) :
    f (dyadicMid x y) = dyadicMid (f x) (f y) := by
  rw [dyadicMid_def, dyadicMid_def, map_smul, map_add]

theorem affineMap_dyadicMid {F : Type*} [AddCommGroup F] [Module DyadicRat F]
    (f : E →ᵃ[DyadicRat] F) (x y : E) :
    f (dyadicMid x y) = dyadicMid (f x) (f y) := by
  rw [dyadicMid_eq_affineCombo, dyadicMid_eq_affineCombo]
  have hxy : (1 - dyadicHalf) • x + dyadicHalf • y = (dyadicHalf • (y -ᵥ x)) +ᵥ x := by
    rw [vadd_eq_add, vsub_eq_sub, sub_smul, one_smul, smul_sub]
    abel
  have hlin : f.linear (dyadicHalf • (y -ᵥ x)) +ᵥ f x =
      (1 - dyadicHalf) • f x + dyadicHalf • f y := by
    rw [map_smul, f.linear_apply_vsub, vsub_eq_sub, vadd_eq_add, smul_sub, sub_smul, one_smul]
    abel
  rw [hxy, f.map_vadd, hlin]

end Midpoint

/-- Compatibility between `dyadicMid` on `Fin n → DyadicRat` and Mathlib's `midpoint ℝ`
coordinatewise under `dyadicToReal`. -/
theorem dyadicToRealVec_dyadicMid {n : ℕ} (x y : Fin n → DyadicRat) (i : Fin n) :
    let _ : Invertible (2 : ℝ) := ⟨2⁻¹, by norm_num, by norm_num⟩
    dyadicToReal (dyadicMid x y i) = midpoint ℝ (dyadicToReal (x i)) (dyadicToReal (y i)) := by
  let _ : Invertible (2 : ℝ) := ⟨2⁻¹, by norm_num, by norm_num⟩
  simp only [dyadicMid_def, Pi.smul_apply, Pi.add_apply, smul_eq_mul, dyadicToReal_apply]
  rw [midpoint_eq_smul_add (R := ℝ), invOf_eq_inv, smul_eq_mul, mul_add]
  have hhalf : ((dyadicHalf : ℚ) : ℝ) = 1 / 2 := by rw [coe_dyadicHalf]; norm_num
  push_cast
  rw [hhalf]
  ring

/-! ### Algebraic dyadic convex sets (midpoint subgroupoids) -/

section DyadicGroupoid

/-- A subset $G \subseteq E$ closed under the binary dyadic midpoint operation `dyadicMid`,
representing an algebraic dyadic convex subset (subgroupoid of $(E, \circ)$). -/
structure DyadicGroupoid (E : Type*) [AddCommGroup E] [Module DyadicRat E] where
  /-- The underlying set of the midpoint subgroupoid. -/
  carrier : Set E
  /-- Closure under binary dyadic midpoints. -/
  mid_mem' : ∀ {x y}, x ∈ carrier → y ∈ carrier → dyadicMid x y ∈ carrier

variable {E : Type*} [AddCommGroup E] [Module DyadicRat E]

instance : SetLike (DyadicGroupoid E) E where
  coe := DyadicGroupoid.carrier
  coe_injective p q h := by cases p; cases q; congr

@[ext]
theorem DyadicGroupoid.ext {G₁ G₂ : DyadicGroupoid E} (h : ∀ x, x ∈ G₁ ↔ x ∈ G₂) : G₁ = G₂ :=
  SetLike.ext h

theorem DyadicGroupoid.mid_mem (G : DyadicGroupoid E) {x y : E} (hx : x ∈ G) (hy : y ∈ G) :
    dyadicMid x y ∈ G :=
  G.mid_mem' hx hy

/-- Copy a `DyadicGroupoid` with a definitionally equal carrier set. -/
def DyadicGroupoid.copy (G : DyadicGroupoid E) (s : Set E) (hs : s = G) : DyadicGroupoid E where
  carrier := s
  mid_mem' := hs.symm ▸ G.mid_mem'

instance : PartialOrder (DyadicGroupoid E) := .ofSetLike (DyadicGroupoid E)

instance : Min (DyadicGroupoid E) where
  min G₁ G₂ := ⟨G₁ ∩ G₂, fun hx hy ↦ ⟨G₁.mid_mem hx.1 hy.1, G₂.mid_mem hx.2 hy.2⟩⟩

instance : InfSet (DyadicGroupoid E) where
  sInf S :=
    { carrier := ⋂ G ∈ S, (G : Set E)
      mid_mem' := fun hx hy ↦ Set.mem_biInter fun G hG ↦
        G.mid_mem (Set.mem_iInter₂.mp hx G hG) (Set.mem_iInter₂.mp hy G hG) }

instance : Top (DyadicGroupoid E) where
  top := ⟨Set.univ, fun _ _ ↦ Set.mem_univ _⟩

instance : Bot (DyadicGroupoid E) where
  bot := ⟨∅, False.elim⟩

instance : CompleteLattice (DyadicGroupoid E) :=
  { completeLatticeOfInf (DyadicGroupoid E) fun _ ↦
      IsGLB.of_image SetLike.coe_subset_coe isGLB_biInf with
    le := (· ≤ ·)
    lt := (· < ·)
    bot := ⊥
    bot_le := fun _ _ ↦ False.elim
    top := ⊤
    le_top := fun _ _ _ ↦ Set.mem_univ _
    inf := (· ⊓ ·)
    sInf := InfSet.sInf
    le_inf := fun _ _ _ ha hb _ hx ↦ ⟨ha hx, hb hx⟩
    inf_le_left := fun _ _ _ ↦ And.left
    inf_le_right := fun _ _ _ ↦ And.right }

@[simp, norm_cast]
theorem DyadicGroupoid.coe_sInf (S : Set (DyadicGroupoid E)) :
    ((sInf S : DyadicGroupoid E) : Set E) = ⋂ G ∈ S, (G : Set E) := rfl

@[simp]
theorem DyadicGroupoid.mem_sInf {S : Set (DyadicGroupoid E)} {x : E} :
    x ∈ sInf S ↔ ∀ G ∈ S, x ∈ G :=
  Set.mem_iInter₂

@[simp]
theorem DyadicGroupoid.mem_top (x : E) : x ∈ (⊤ : DyadicGroupoid E) := Set.mem_univ x

@[simp]
theorem DyadicGroupoid.notMem_bot (x : E) : x ∉ (⊥ : DyadicGroupoid E) := Set.notMem_empty x

/-- The dyadic midpoint subgroupoid generated by a subset $S \subseteq E$. -/
def dyadicClosure (S : Set E) : DyadicGroupoid E :=
  sInf {G : DyadicGroupoid E | S ⊆ G}

/-- Unfolding `dyadicClosure S`. -/
theorem dyadicClosure_def (S : Set E) : dyadicClosure S = sInf {G : DyadicGroupoid E | S ⊆ G} := rfl

theorem mem_dyadicClosure_iff {S : Set E} {x : E} :
    x ∈ dyadicClosure S ↔ ∀ G : DyadicGroupoid E, S ⊆ G → x ∈ G :=
  DyadicGroupoid.mem_sInf

theorem subset_dyadicClosure (S : Set E) : S ⊆ dyadicClosure S :=
  fun _ hx ↦ mem_dyadicClosure_iff.mpr fun _ hG ↦ hG hx

@[simp]
theorem dyadicClosure_le {S : Set E} {G : DyadicGroupoid E} :
    dyadicClosure S ≤ G ↔ S ⊆ G :=
  ⟨fun h ↦ (subset_dyadicClosure S).trans h, fun h ↦ sInf_le h⟩

theorem dyadicClosure_mono {S T : Set E} (h : S ⊆ T) :
    dyadicClosure S ≤ dyadicClosure T :=
  dyadicClosure_le.mpr (h.trans (subset_dyadicClosure T))

theorem dyadicClosure_induction {S : Set E} {p : E → Prop}
    (hs : ∀ x ∈ S, p x)
    (hmid : ∀ x y, p x → p y → p (dyadicMid x y))
    {x : E} (hx : x ∈ dyadicClosure S) : p x :=
  mem_dyadicClosure_iff.mp hx ⟨{y | p y}, fun hx' hy' ↦ hmid _ _ hx' hy'⟩ hs

/-- A subgroupoid is closed under weighted dyadic averages with weights $k / 2^n$ ($k \le 2^n$). -/
theorem DyadicGroupoid.lineMap_mem_of_div_two_pow (G : DyadicGroupoid E) {x y : E}
    (hx : x ∈ G) (hy : y ∈ G) (n k : ℕ) (hk : k ≤ 2 ^ n) :
    (1 - (k : DyadicRat) * dyadicHalf ^ n) • x + ((k : DyadicRat) * dyadicHalf ^ n) • y ∈ G := by
  induction n generalizing k with
  | zero =>
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl
    · simpa using hx
    · simpa using hy
  | succ n ih =>
    by_cases hle : k ≤ 2 ^ n
    · have hhalf :
          (1 - (k : DyadicRat) * dyadicHalf ^ (n + 1)) • x +
            ((k : DyadicRat) * dyadicHalf ^ (n + 1)) • y =
          dyadicMid x ((1 - (k : DyadicRat) * dyadicHalf ^ n) • x +
            ((k : DyadicRat) * dyadicHalf ^ n) • y) := by
        rw [dyadicMid_def, smul_add, smul_add, smul_smul, smul_smul, pow_succ]
        have h2 : dyadicHalf + dyadicHalf = (1 : DyadicRat) := dyadicHalf_add_dyadicHalf
        have hid : (1 - (k : DyadicRat) * (dyadicHalf ^ n * dyadicHalf)) =
            dyadicHalf + dyadicHalf * (1 - (k : DyadicRat) * dyadicHalf ^ n) := by
          calc (1 : DyadicRat) - (k : DyadicRat) * (dyadicHalf ^ n * dyadicHalf)
              = (dyadicHalf + dyadicHalf) - (k : DyadicRat) * (dyadicHalf ^ n * dyadicHalf) := by
                rw [h2]
            _ = dyadicHalf + dyadicHalf * (1 - (k : DyadicRat) * dyadicHalf ^ n) := by ring
        rw [hid, add_smul, mul_left_comm]
        module
      rw [hhalf]
      exact G.mid_mem hx (ih k hle)
    · have hge : 2 ^ n ≤ k := by omega
      let k' : ℕ := k - 2 ^ n
      have hk' : k' ≤ 2 ^ n := by omega
      have hk_eq : (k : DyadicRat) = (2 ^ n : ℕ) + (k' : DyadicRat) := by
        norm_cast; omega
      have hpow_half : ((2 ^ n : ℕ) : DyadicRat) * dyadicHalf ^ n = 1 := by
        have h : ((2 ^ n : ℕ) : DyadicRat) = (2 : DyadicRat) ^ n := by norm_cast
        rw [h, ← mul_pow, two_mul_dyadicHalf, one_pow]
      have hhalf :
          (1 - (k : DyadicRat) * dyadicHalf ^ (n + 1)) • x +
            ((k : DyadicRat) * dyadicHalf ^ (n + 1)) • y =
          dyadicMid ((1 - (k' : DyadicRat) * dyadicHalf ^ n) • x +
            ((k' : DyadicRat) * dyadicHalf ^ n) • y) y := by
        rw [dyadicMid_def, smul_add, smul_add, smul_smul, smul_smul, pow_succ, hk_eq]
        have h2 : dyadicHalf + dyadicHalf = (1 : DyadicRat) := dyadicHalf_add_dyadicHalf
        have h1d : (1 - dyadicHalf : DyadicRat) = dyadicHalf := by rw [← h2]; ring
        have hmul1 : ((2 ^ n : ℕ) : DyadicRat) * (dyadicHalf ^ n * dyadicHalf) = dyadicHalf := by
          rw [← mul_assoc, hpow_half, one_mul]
        have hcx : (1 - (((2 ^ n : ℕ) : DyadicRat) + (k' : DyadicRat)) *
              (dyadicHalf ^ n * dyadicHalf)) =
            dyadicHalf * (1 - (k' : DyadicRat) * dyadicHalf ^ n) := by
          rw [add_mul, hmul1]
          calc 1 - (dyadicHalf + (k' : DyadicRat) * (dyadicHalf ^ n * dyadicHalf))
              = (1 - dyadicHalf) - (k' : DyadicRat) * (dyadicHalf ^ n * dyadicHalf) := by ring
            _ = dyadicHalf - (k' : DyadicRat) * (dyadicHalf ^ n * dyadicHalf) := by rw [h1d]
            _ = dyadicHalf * (1 - (k' : DyadicRat) * dyadicHalf ^ n) := by ring
        have hcy : (((2 ^ n : ℕ) : DyadicRat) + (k' : DyadicRat)) *
              (dyadicHalf ^ n * dyadicHalf) =
            dyadicHalf * ((k' : DyadicRat) * dyadicHalf ^ n) + dyadicHalf := by
          rw [add_mul, hmul1]; ring
        rw [hcx, hcy]
        module
      rw [hhalf]
      exact G.mid_mem (ih k' hk') hy

/-- Every `r ∈ DyadicRat` with `0 ≤ r ≤ 1` has the form `k * dyadicHalf ^ n` with `k ≤ 2 ^ n`. -/
theorem exists_nat_mul_dyadicHalf_pow {r : DyadicRat} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∃ n k : ℕ, k ≤ 2 ^ n ∧ r = (k : DyadicRat) * dyadicHalf ^ n := by
  obtain ⟨a, n, ha⟩ := exists_int_div_two_pow r
  have ha0 : 0 ≤ a := by
    have hrq : (0 : ℚ) ≤ r.1 := hr0
    rw [ha] at hrq
    have h2 : (0 : ℚ) < (2 : ℚ) ^ n := by positivity
    exact (Int.cast_nonneg_iff (R := ℚ)).mp (by
      have := mul_nonneg hrq h2.le
      rwa [div_mul_cancel₀ _ h2.ne'] at this)
  lift a to ℕ using ha0
  have ha_le : a ≤ 2 ^ n := by
    have hrq1 : r.1 ≤ 1 := hr1
    rw [ha] at hrq1
    have h2 : (0 : ℚ) < (2 : ℚ) ^ n := by positivity
    have hlt : ((a : ℕ) : ℚ) ≤ ((2 ^ n : ℕ) : ℚ) := by
      push_cast
      exact (div_le_one h2).mp (by simpa using hrq1)
    exact Nat.cast_le.mp hlt
  refine ⟨n, a, ha_le, ?_⟩
  apply Subtype.ext
  change (r : ℚ) = ((a : ℕ) : ℚ) * ((dyadicHalf : ℚ) ^ n)
  rw [ha, coe_dyadicHalf, div_eq_mul_inv, one_div, inv_pow]
  push_cast
  rfl

/-- Any dyadic subgroupoid `G` is closed under binary dyadic convex combinations
`(1 - r) • x + r • y` for `r ∈ [0, 1] ∩ 𝔻`. -/
theorem DyadicGroupoid.combo_mem (G : DyadicGroupoid E) {x y : E} (hx : x ∈ G) (hy : y ∈ G)
    {r : DyadicRat} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (1 - r) • x + r • y ∈ G := by
  obtain ⟨n, k, hk, rfl⟩ := exists_nat_mul_dyadicHalf_pow hr0 hr1
  exact G.lineMap_mem_of_div_two_pow hx hy n k hk

private lemma list_split_weights {ι : Type*} (k : ι → ℕ) (L : List ι) (hL : L.Nodup) (T : ℕ)
    (hT : T ≤ (L.map k).sum) :
    ∃ a b : ι → ℕ, (∀ i ∈ L, a i + b i = k i) ∧ (L.map a).sum = T := by
  classical
  induction L generalizing T with
  | nil =>
    simp only [List.map_nil, List.sum_nil] at hT
    obtain rfl : T = 0 := by omega
    exact ⟨fun _ ↦ 0, fun _ ↦ 0, by simp, rfl⟩
  | cons hd tl ih =>
    simp only [List.nodup_cons] at hL
    simp only [List.map_cons, List.sum_cons] at hT
    by_cases hhd : k hd ≤ T
    · obtain ⟨a', b', hab', hsum'⟩ := ih hL.2 (T - k hd) (by omega)
      refine ⟨fun i ↦ if i = hd then k hd else a' i,
        fun i ↦ if i = hd then 0 else b' i, fun i hi ↦ ?_, ?_⟩
      · rcases List.mem_cons.mp hi with rfl | hitl
        · simp
        · have hne : i ≠ hd := fun heq ↦ hL.1 (heq ▸ hitl)
          simp [hne, hab' i hitl]
      · simp only [List.map_cons, List.sum_cons, ite_true]
        have htl_eq : (tl.map (fun i ↦ if i = hd then k hd else a' i)) = tl.map a' :=
          List.map_congr_left fun i hi ↦ by
            have hne : i ≠ hd := fun heq ↦ hL.1 (heq ▸ hi)
            simp [hne]
        rw [htl_eq, hsum']
        omega
    · obtain ⟨a', b', hab', hsum'⟩ := ih hL.2 0 (Nat.zero_le _)
      refine ⟨fun i ↦ if i = hd then T else a' i,
        fun i ↦ if i = hd then k hd - T else b' i, fun i hi ↦ ?_, ?_⟩
      · rcases List.mem_cons.mp hi with rfl | hitl
        · simp; omega
        · have hne : i ≠ hd := fun heq ↦ hL.1 (heq ▸ hitl)
          simp [hne, hab' i hitl]
      · simp only [List.map_cons, List.sum_cons, ite_true]
        have htl_eq : (tl.map (fun i ↦ if i = hd then T else a' i)) = tl.map a' :=
          List.map_congr_left fun i hi ↦ by
            have hne : i ≠ hd := fun heq ↦ hL.1 (heq ▸ hi)
            simp [hne]
        rw [htl_eq, hsum', add_zero]

/-- Any finite convex combination with weights $k_i / 2^n$ ($k_i \in \mathbb{N}, \sum k_i = 2^n$)
lies in the dyadic subgroupoid generated by the points (proved by induction on $n$ via midpoint
pairing of weights). -/
theorem DyadicGroupoid.sum_div_two_pow_mem (G : DyadicGroupoid E) {ι : Type*} (s : Finset ι)
    (n : ℕ) (k : ι → ℕ) (z : ι → E) (hk : ∑ i ∈ s, k i = 2 ^ n) (hz : ∀ i ∈ s, z i ∈ G) :
    ∑ i ∈ s, ((k i : DyadicRat) * dyadicHalf ^ n) • z i ∈ G := by
  classical
  induction n generalizing k with
  | zero =>
    rw [pow_zero] at hk
    obtain ⟨i₀, hi₀, hi₀_pos⟩ : ∃ i ∈ s, 0 < k i := by
      by_contra hnone
      push Not at hnone
      have h0 : ∑ i ∈ s, k i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ Nat.eq_zero_of_le_zero (hnone i hi)
      omega
    have hk1 : k i₀ = 1 := by
      have hle : k i₀ ≤ ∑ i ∈ s, k i := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi₀
      omega
    have hk0 : ∀ j ∈ s, j ≠ i₀ → k j = 0 := by
      intro j hj hne
      have := Finset.add_sum_erase s k hi₀
      have hle := Finset.single_le_sum (f := k) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_erase.mpr ⟨hne, hj⟩)
      omega
    rw [Finset.sum_eq_single i₀ (fun j hj hne ↦ by simp [hk0 j hj hne]) (fun h ↦ absurd hi₀ h)]
    simpa [hk1] using hz i₀ hi₀
  | succ n ih =>
    have hpow : 2 ^ n + 2 ^ n = 2 ^ (n + 1) := by ring
    obtain ⟨L, hL_nodup, hL_mem⟩ : ∃ L : List ι, L.Nodup ∧ ∀ x, x ∈ L ↔ x ∈ s :=
      ⟨s.toList, Finset.nodup_toList s, fun x ↦ Finset.mem_toList⟩
    have hL_toFinset : L.toFinset = s := by ext x; simp [hL_mem]
    have hsumL : (L.map k).sum = 2 ^ n + 2 ^ n := by
      rw [← hL_toFinset] at hk
      rw [List.sum_toFinset k hL_nodup] at hk
      exact hk.trans hpow.symm
    obtain ⟨a, b, hab, hsum_a⟩ := list_split_weights k L hL_nodup (2 ^ n) (by omega)
    have hsum_a_fin : ∑ i ∈ s, a i = 2 ^ n := by
      rw [← hL_toFinset, List.sum_toFinset a hL_nodup]; exact hsum_a
    have hsum_b_fin : ∑ i ∈ s, b i = 2 ^ n := by
      have htot : ∑ i ∈ s, (a i + b i) = ∑ i ∈ s, k i :=
        Finset.sum_congr rfl fun i hi ↦ hab i ((hL_mem i).mpr hi)
      rw [Finset.sum_add_distrib, hk, hsum_a_fin] at htot
      omega
    have hmid_eq :
        ∑ i ∈ s, ((k i : DyadicRat) * dyadicHalf ^ (n + 1)) • z i =
        dyadicMid (∑ i ∈ s, ((a i : DyadicRat) * dyadicHalf ^ n) • z i)
          (∑ i ∈ s, ((b i : DyadicRat) * dyadicHalf ^ n) • z i) := by
      rw [dyadicMid_def, ← Finset.sum_add_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hab_i : (k i : DyadicRat) = (a i : DyadicRat) + (b i : DyadicRat) := by
        exact_mod_cast (hab i ((hL_mem i).mpr hi)).symm
      rw [hab_i, pow_succ]
      simp only [← add_smul, smul_smul]
      congr 1
      ring
    rw [hmid_eq]
    exact G.mid_mem (ih a hsum_a_fin) (ih b hsum_b_fin)

/-- Every finite dyadic convex combination of elements of a `DyadicGroupoid` lies in the
groupoid. -/
theorem DyadicGroupoid.sum_mem (G : DyadicGroupoid E) {ι : Type*} {s : Finset ι}
    {w : ι → DyadicRat} {z : ι → E} (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (hz : ∀ i ∈ s, z i ∈ G) :
    ∑ i ∈ s, w i • z i ∈ G := by
  classical
  have hrep : ∀ i ∈ s, ∃ a k : ℕ, (w i : ℚ) = (a : ℚ) / (2 : ℚ) ^ k := fun i hi ↦ by
    obtain ⟨a, k, ha⟩ := exists_int_div_two_pow (w i)
    have ha0 : 0 ≤ a := by
      have hwi0 : (0 : ℚ) ≤ (w i : ℚ) := hw0 i hi
      rw [ha] at hwi0
      have h2 : (0 : ℚ) < (2 : ℚ) ^ k := by positivity
      exact (Int.cast_nonneg_iff (R := ℚ)).mp (by
        have := mul_nonneg hwi0 h2.le
        rwa [div_mul_cancel₀ _ h2.ne'] at this)
    lift a to ℕ using ha0
    exact ⟨a, k, by simpa using ha⟩
  choose num exp hexp using fun i : {x // x ∈ s} ↦ hrep i.1 i.2
  let N : ℕ := s.attach.sup exp
  let k : ι → ℕ := fun i ↦
    if hi : i ∈ s then num ⟨i, hi⟩ * 2 ^ (N - exp ⟨i, hi⟩) else 0
  have hw_eq : ∀ i ∈ s, w i = (k i : DyadicRat) * dyadicHalf ^ N := by
    intro i hi
    have hle : exp ⟨i, hi⟩ ≤ N := Finset.le_sup (Finset.mem_attach s ⟨i, hi⟩)
    apply Subtype.ext
    change (w i : ℚ) = ((k i : ℕ) : ℚ) * ((dyadicHalf : ℚ) ^ N)
    simp only [k, dite_eq_left hi, hexp ⟨i, hi⟩, coe_dyadicHalf]
    push_cast
    rw [one_div, inv_pow, ← div_eq_mul_inv]
    have hpow : (2 : ℚ) ^ N = (2 : ℚ) ^ (exp ⟨i, hi⟩) * (2 : ℚ) ^ (N - exp ⟨i, hi⟩) := by
      rw [← pow_add, Nat.add_sub_cancel' hle]
    have h2 : (2 : ℚ) ^ (exp ⟨i, hi⟩) ≠ 0 := by positivity
    have h2' : (2 : ℚ) ^ (N - exp ⟨i, hi⟩) ≠ 0 := by positivity
    rw [hpow]
    field_simp [h2, h2']
  have hksum : ∑ i ∈ s, k i = 2 ^ N := by
    have hsum_dy : ∑ i ∈ s, (k i : DyadicRat) * dyadicHalf ^ N = 1 := by
      rw [← hw1]
      exact Finset.sum_congr rfl fun i hi ↦ (hw_eq i hi).symm
    have hsum_q : ∑ i ∈ s, ((k i : ℚ) / (2 : ℚ) ^ N) = 1 := by
      have h := congrArg (fun x : DyadicRat ↦ (x : ℚ)) hsum_dy
      simpa [div_eq_mul_inv, one_div, inv_pow] using h
    have hsum_q' : (∑ i ∈ s, (k i : ℚ)) / (2 : ℚ) ^ N = 1 := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      simpa [div_eq_mul_inv] using hsum_q
    rw [div_eq_one_iff_eq (by positivity)] at hsum_q'
    exact_mod_cast hsum_q'
  rw [Finset.sum_congr rfl fun i hi ↦ by rw [hw_eq i hi]]
  exact G.sum_div_two_pow_mem s N k z hksum hz

/-- Characterization of `dyadicClosure S`: an element lies in `dyadicClosure S` iff it is a
finite dyadic convex combination of elements of `S`. -/
theorem mem_dyadicClosure_iff_exists_sum {S : Set E} {x : E} :
    x ∈ dyadicClosure S ↔
      ∃ (s : Finset E) (w : E → DyadicRat), (s : Set E) ⊆ S ∧
        (∀ y ∈ s, 0 ≤ w y) ∧ ∑ y ∈ s, w y = 1 ∧ ∑ y ∈ s, w y • y = x := by
  classical
  constructor
  · intro hx
    let G : DyadicGroupoid E :=
      { carrier := {x | ∃ (s : Finset E) (w : E → DyadicRat), (s : Set E) ⊆ S ∧
          (∀ y ∈ s, 0 ≤ w y) ∧ ∑ y ∈ s, w y = 1 ∧ ∑ y ∈ s, w y • y = x}
        mid_mem' := by
          rintro a b ⟨sa, wa, hsa, hwa0, hwa1, rfl⟩ ⟨sb, wb, hsb, hwb0, hwb1, rfl⟩
          let s := sa ∪ sb
          let w : E → DyadicRat := fun y ↦
            dyadicHalf * (if y ∈ sa then wa y else 0) +
            dyadicHalf * (if y ∈ sb then wb y else 0)
          refine ⟨s, w, Finset.coe_union sa sb ▸ Set.union_subset hsa hsb, fun y _ ↦ ?_, ?_, ?_⟩
          · have hhalf : (0 : DyadicRat) ≤ dyadicHalf := by
              rw [← dyadicToReal_le_iff]; simp
            have h1 : 0 ≤ (if y ∈ sa then wa y else 0) := by
              split_ifs with hy
              · exact hwa0 y hy
              · exact le_rfl
            have h2 : 0 ≤ (if y ∈ sb then wb y else 0) := by
              split_ifs with hy
              · exact hwb0 y hy
              · exact le_rfl
            exact add_nonneg (mul_nonneg hhalf h1) (mul_nonneg hhalf h2)
          · simp only [w, Finset.sum_add_distrib, ← Finset.mul_sum]
            have hsum_a : ∑ y ∈ s, (if y ∈ sa then wa y else 0) = 1 := by
              rw [← hwa1, ← Finset.sum_filter]
              exact Finset.sum_congr (by ext y; simp [s]) fun y hy ↦ rfl
            have hsum_b : ∑ y ∈ s, (if y ∈ sb then wb y else 0) = 1 := by
              rw [← hwb1, ← Finset.sum_filter]
              exact Finset.sum_congr (by ext y; simp [s]) fun y hy ↦ rfl
            rw [hsum_a, hsum_b, mul_one, dyadicHalf_add_dyadicHalf]
          · have hsum_a : ∑ y ∈ s, (if y ∈ sa then wa y else 0) • y = ∑ y ∈ sa, wa y • y := by
              have hcongr : ∑ y ∈ s, (if y ∈ sa then wa y else 0) • y =
                  ∑ y ∈ s, (if y ∈ sa then wa y • y else 0) :=
                Finset.sum_congr rfl fun y _ ↦ by
                  by_cases hy : y ∈ sa <;> simp [hy]
              rw [hcongr, Finset.sum_ite_mem, Finset.union_inter_cancel_left]
            have hsum_b : ∑ y ∈ s, (if y ∈ sb then wb y else 0) • y = ∑ y ∈ sb, wb y • y := by
              have hcongr : ∑ y ∈ s, (if y ∈ sb then wb y else 0) • y =
                  ∑ y ∈ s, (if y ∈ sb then wb y • y else 0) :=
                Finset.sum_congr rfl fun y _ ↦ by
                  by_cases hy : y ∈ sb <;> simp [hy]
              rw [hcongr, Finset.sum_ite_mem, Finset.union_inter_cancel_right]
            rw [dyadicMid_def, ← hsum_a, ← hsum_b, ← Finset.sum_add_distrib, Finset.smul_sum]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            simp only [w, add_smul, smul_smul, smul_add] }
    refine mem_dyadicClosure_iff.mp hx G fun y hy ↦ ?_
    exact ⟨{y}, fun _ ↦ 1, by simp [hy], fun _ _ ↦ zero_le_one, by simp, by simp⟩
  · rintro ⟨s, w, hsS, hw0, hw1, rfl⟩
    exact (dyadicClosure S).sum_mem hw0 hw1 fun y hy ↦ subset_dyadicClosure S (hsS hy)

end DyadicGroupoid

end Papers.arxiv_2403_17028
