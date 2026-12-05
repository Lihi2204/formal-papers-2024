module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jung Won Cho, Nik Ruskuc, "On Finite
   Presentability of Subsemigroups of the Monogenic Free Inverse Semigroup", arXiv:2404.05244,
   https://arxiv.org/abs/2404.05244. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_05244.ForwardDirection

import PaperLib.GroupTheory.FinitelyPresentedSemigroup.BandUnion
import PaperLib.GroupTheory.FinitelyPresentedSemigroup.Commutative
import PaperLib.GroupTheory.FinitelyPresentedSemigroup.LargeSubsemigroup

/-!
# Finitely Many Idempotents, Main Characterization, and Semilattice Corollary in $FI_1$

This module completes the characterization of finitely presented subsemigroups and inverse
subsemigroups of the monogenic free inverse semigroup $FI_1$
(`InverseSemigroup.MonogenicFreeInverse`) and `FreeInverseSemigroup Unit`:

1. **Positive subsemigroup $P$, monogenic rays $N_{x, y}$, and ascending chain $T_n$**:
   `posSubsemigroup`, the pairwise disjoint ray subsemigroups `raySubsemigroup x y` isomorphic to
   `Multiplicative ℕ+` (`rayMulEquiv`) covering $P$, the ascending subsemigroup chain
   `posChainSubsemigroup n` exhausting $P$, and finiteness of rays meeting any finitely generated
   subsemigroup of $P$ (`finite_inter_raySubsemigroup_of_fg`).
2. **Ray-stable generating sets and positive subsemigroups**:
   the generator stability condition `IsRayStableSet`, product coordinate formulas
   (`listProd_mem_nicePiece_of_isRayStableSet`), rectangular band congruence `niceCon` on
   $S = \langle A \rangle \le P$, finite presentability under `IsRayStableSet`
   (`isFinitelyPresented_of_isRayStableSet`), and extension to arbitrary finitely generated
   subsemigroups of $P$ (`isFinitelyPresented_of_le_posSubsemigroup_of_fg`) and to arbitrary
   finitely generated subsemigroups of $FI_1$ with finitely many idempotents
   (`isFinitelyPresented_of_fg_of_finite_idempotents`).
3. **Main Theorem and Inverse-Subsemigroup Semilattice Corollary**:
   `isFinitelyPresented_subsemigroup_iff_finite_idempotents` (and subtype / `FreeInverseSemigroup`
   counterparts) and the characterization of finitely presented inverse subsemigroups of $FI_1$ as
   finite semilattices (`isFinitelyPresented_inverseSubsemigroup_iff_finite_semilattice`,
   `isFinitelyPresented_inverseSubsemigroup_iff`).
4. **Concrete non-degenerate witnesses in $FI_1$**:
   `examplePosIdemSubsemigroup` (finitely generated, infinite, non-commutative, mixed positive and
   idempotent elements, finitely presented), `exampleSquarePairSubsemigroup` (proper finitely
   generated subsemigroup with infinitely many idempotents, not finitely presented), and
   `exampleBoxSemilattice` (nontrivial finite inverse subsemigroup with incomparable idempotents,
   finitely presented semilattice).

## Main declarations

- `InverseSemigroup.MonogenicFreeInverse.posSubsemigroup`,
  `InverseSemigroup.MonogenicFreeInverse.raySubsemigroup`,
  `InverseSemigroup.MonogenicFreeInverse.rayGen`,
  `InverseSemigroup.MonogenicFreeInverse.rayMulEquiv`,
  `InverseSemigroup.MonogenicFreeInverse.pairwise_disjoint_raySubsemigroup`,
  `InverseSemigroup.MonogenicFreeInverse.biUnion_raySubsemigroup_eq_posSubsemigroup`,
  `InverseSemigroup.MonogenicFreeInverse.posChainSubsemigroup`,
  `InverseSemigroup.MonogenicFreeInverse.monotone_posChainSubsemigroup`,
  `InverseSemigroup.MonogenicFreeInverse.iUnion_posChainSubsemigroup_eq_posSubsemigroup`,
  `InverseSemigroup.MonogenicFreeInverse.finite_inter_raySubsemigroup_of_fg`.
- `InverseSemigroup.MonogenicFreeInverse.IsRayStableSet`,
  `InverseSemigroup.MonogenicFreeInverse.niceIndexSet`,
  `InverseSemigroup.MonogenicFreeInverse.nicePiece`,
  `InverseSemigroup.MonogenicFreeInverse.listProd_mem_nicePiece_of_isRayStableSet`,
  `InverseSemigroup.MonogenicFreeInverse.nicePiece_partition_of_isRayStableSet`,
  `InverseSemigroup.MonogenicFreeInverse.mul_mem_nicePiece_of_isRayStableSet`,
  `InverseSemigroup.MonogenicFreeInverse.niceCon`,
  `InverseSemigroup.MonogenicFreeInverse.isFinitelyPresented_of_isRayStableSet`,
  `InverseSemigroup.MonogenicFreeInverse.isFinitelyPresented_of_le_posSubsemigroup_of_fg`,
  `InverseSemigroup.MonogenicFreeInverse.isFinitelyPresented_of_fg_of_finite_idempotents`,
  `InverseSemigroup.MonogenicFreeInverse.isFinitelyPresented_of_fg_of_finite_subtype_idempotents`.
- `InverseSemigroup.MonogenicFreeInverse.isFinitelyPresented_subsemigroup_iff_finite_idempotents`,
  `isFinitelyPresented_subsemigroup_iff_finite_subtype_idempotents`,
  `FreeInverseSemigroup.isFinitelyPresented_subsemigroup_unit_iff_finite_idempotents`.
- `isFinitelyPresented_inverseSubsemigroup_iff_finite_semilattice`,
  `InverseSemigroup.MonogenicFreeInverse.isFinitelyPresented_inverseSubsemigroup_iff`,
  `FreeInverseSemigroup.isFinitelyPresented_inverseSubsemigroup_unit_iff_finite_semilattice`,
  `FreeInverseSemigroup.isFinitelyPresented_inverseSubsemigroup_unit_iff`.
- `InverseSemigroup.MonogenicFreeInverse.examplePosIdemSubsemigroup`,
  `InverseSemigroup.MonogenicFreeInverse.examplePosIdemSubsemigroup_spec`,
  `InverseSemigroup.MonogenicFreeInverse.exampleSquarePairSubsemigroup`,
  `InverseSemigroup.MonogenicFreeInverse.exampleSquarePairSubsemigroup_spec`,
  `InverseSemigroup.MonogenicFreeInverse.exampleBoxSemilattice`,
  `InverseSemigroup.MonogenicFreeInverse.exampleBoxSemilattice_spec`.

## Source correspondence

- `main.tex` (`arXiv:2404.05244v2`, Jung Won Cho and Nik Ruškuc,
  *On Finite Presentability of Subsemigroups of the Monogenic Free Inverse Semigroup*):
  - Main Theorem (`\label{thm:main}`):
    `isFinitelyPresented_subsemigroup_iff_finite_idempotents`,
    `isFinitelyPresented_subsemigroup_iff_finite_subtype_idempotents`,
    `FreeInverseSemigroup.isFinitelyPresented_subsemigroup_unit_iff_finite_idempotents`.
  - Corollary (`\label{cor:inv_fp}`):
    `isFinitelyPresented_inverseSubsemigroup_iff_finite_semilattice`,
    `isFinitelyPresented_inverseSubsemigroup_iff`,
    `FreeInverseSemigroup.isFinitelyPresented_inverseSubsemigroup_unit_iff_finite_semilattice`,
    `FreeInverseSemigroup.isFinitelyPresented_inverseSubsemigroup_unit_iff`.
  - Section 4 (`\label{sec:backward}`), Proposition 4.1 (`\label{prop:backward}`):
    `isFinitelyPresented_of_fg_of_finite_idempotents`,
    `isFinitelyPresented_of_fg_of_finite_subtype_idempotents`.
  - Proposition 4.2 (`\label{prop:nik_large}`): `Subsemigroup.fg_iff_of_le_of_sdiff_finite`,
    `Subsemigroup.isFinitelyPresented_iff_of_le_of_sdiff_finite`,
    `Subsemigroup.isMulFG_iff_fg_of_compl_finite`,
    `Semigroup.isFinitelyPresented_iff_subsemigroup_of_compl_finite`.
  - Proposition 4.3 (`\label{prop:union}`): `Semigroup.isFinitelyPresented_of_finite_band_quotient`,
    `Semigroup.isFinitelyPresented_of_finiteIndex_con_subsemigroup`.
  - Proposition 4.4 (`\label{prop:sub_N}`): `Subsemigroup.fg_multiplicative_pnat`,
    `Subsemigroup.isFinitelyPresented_multiplicative_pnat`,
    `Semigroup.isMulFG_and_isFinitelyPresented_of_injective_multiplicative_pnat`.
  - Lemma 4.5 (`\label{la:decompose}`): `\label{it:dec1}`
    (`raySubsemigroup_le_posSubsemigroup`, `closure_rayGen_eq`, `rayMulEquiv`),
    `\label{it:dec2}` (`pairwise_disjoint_raySubsemigroup`),
    `\label{it:dec3}` (`biUnion_raySubsemigroup_eq_posSubsemigroup`,
    `iSup_raySubsemigroup_eq_posSubsemigroup`).
  - Lemma 4.6 (`\label{lem:chain}`): `\label{it:cha1}` (`posChainSubsemigroup`,
    `posChainSubsemigroup_le_posSubsemigroup`), `\label{it:cha2}`
    (`monotone_posChainSubsemigroup`), `\label{it:cha3}`
    (`iUnion_posChainSubsemigroup_eq_posSubsemigroup`,
    `iSup_posChainSubsemigroup_eq_posSubsemigroup`).
  - Lemma 4.7 (`\label{la:fini}`): `finite_inter_raySubsemigroup_of_fg`.
  - Lemma 4.8 (`\label{lem:nice}`): `IsRayStableSet` (`\label{eq:nice_cond}`),
    `listProd_mem_nicePiece_of_isRayStableSet` (`\label{cl:prods}`),
    `nicePiece_partition_of_isRayStableSet` (`\label{nice_1a}`),
    `mul_mem_nicePiece_of_isRayStableSet` and `niceCon` (`\label{nice_1b}`),
    `isFinitelyPresented_of_isRayStableSet` (`\label{nice_2}`).
  - Lemma 4.9 (`\label{la:subP}`): `isFinitelyPresented_of_le_posSubsemigroup_of_fg`.
-/

@[expose] public section

namespace Papers.arxiv_2404_05244

open _root_.InverseSemigroup
open _root_.InverseSemigroup.MonogenicFreeInverse

private def subsemigroupMapMulEquiv {M N : Type*} [Semigroup M] [Semigroup N] (e : M ≃* N)
    (S : Subsemigroup M) : S ≃* S.map e.toMulHom where
  toFun x := ⟨e x.1, x.1, x.2, rfl⟩
  invFun y := ⟨e.symm y.1, by
    rcases y.2 with ⟨x, hx, hxe⟩; rw [← hxe, MulEquiv.coe_toMulHom, e.symm_apply_apply]; exact hx⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_mul' x₁ x₂ := Subtype.ext (map_mul e x₁.1 x₂.1)

private lemma ppow_mem_setLike {M S : Type*} [Semigroup M] [SetLike S M] [MulMemClass S M]
    (T : S) {u : M} (hu : u ∈ T) (k : ℕ+) : Semigroup.ppow u k ∈ T := by
  induction k using PNat.recOn with
  | one => simpa only [Semigroup.ppow_one] using hu
  | succ _ ih => rw [Semigroup.ppow_succ]; exact MulMemClass.mul_mem ih hu

/-! ### 1. Positive Subsemigroup $P$, Rays $N_{x, y}$, and Ascending Chain $T_n$ -/

namespace InverseSemigroup.MonogenicFreeInverse

/-- The subsemigroup $P = \{(-a, p, b) \in FI_1 : 0 < p\}$ of positive elements in $FI_1$. -/
def posSubsemigroup : Subsemigroup MonogenicFreeInverse where
  carrier := {s : MonogenicFreeInverse | 0 < s.p}
  mul_mem' {u v} (hu : 0 < u.p) (hv : 0 < v.p) := by
    rw [Set.mem_ofPred_eq, mul_p]; exact _root_.add_pos hu hv
lemma posSubsemigroup_def : posSubsemigroup.carrier = {s : MonogenicFreeInverse | 0 < s.p} := rfl
@[simp, grind =] theorem mem_posSubsemigroup_iff {s : MonogenicFreeInverse} :
    s ∈ posSubsemigroup ↔ 0 < s.p := Iff.rfl
/-- Membership in `posSubsemigroup` coincides with `IsPositiveElem`. -/
theorem mem_posSubsemigroup_iff_isPositiveElem {s : MonogenicFreeInverse} :
    s ∈ posSubsemigroup ↔ IsPositiveElem s := Iff.rfl
@[simp, grind =] theorem coe_posSubsemigroup :
    (posSubsemigroup : Set MonogenicFreeInverse) = {s : MonogenicFreeInverse | 0 < s.p} := rfl

/-- The ray subsemigroup $N_{x, y} = \{(-x, p, p + (y - 1)) : p \in \mathbb{N}_+\}$ of
`MonogenicFreeInverse` for `x : ℕ` and `y : ℕ+`. -/
def raySubsemigroup (x : ℕ) (y : ℕ+) : Subsemigroup MonogenicFreeInverse where
  carrier := {s : MonogenicFreeInverse |
    ∃ p : ℕ+, s.a = x ∧ s.p = (p : ℕ) ∧ s.b = (p : ℕ) + ((y : ℕ) - 1)}
  mul_mem' {u v} := by
    rintro ⟨p, hua, hup, hub⟩ ⟨q, hva, hvp, hvb⟩
    refine ⟨p + q, ?_, by rw [mul_p, hup, hvp, PNat.add_coe]; push_cast; rfl, ?_⟩
    · apply Nat.cast_injective (R := ℤ); rw [coe_mul_a, hua, hva, hup]; have := p.pos; omega
    · apply Nat.cast_injective (R := ℤ); rw [coe_mul_b, hub, hvb, hup, PNat.add_coe]
      have := q.pos; push_cast; omega
lemma raySubsemigroup_def (x : ℕ) (y : ℕ+) :
    (raySubsemigroup x y).carrier =
      {s : MonogenicFreeInverse |
        ∃ p : ℕ+, s.a = x ∧ s.p = (p : ℕ) ∧ s.b = (p : ℕ) + ((y : ℕ) - 1)} := rfl
@[simp, grind =] theorem mem_raySubsemigroup_iff {x : ℕ} {y : ℕ+} {s : MonogenicFreeInverse} :
    s ∈ raySubsemigroup x y ↔
      ∃ p : ℕ+, s.a = x ∧ s.p = (p : ℕ) ∧ s.b = (p : ℕ) + ((y : ℕ) - 1) := Iff.rfl

/-- Coordinate characterization: `s ∈ raySubsemigroup x y` iff `0 < s.p`, `s.a = x`, and
`(s.b : ℤ) - s.p = (y : ℕ) - 1`. -/
theorem mem_raySubsemigroup_iff_coord {x : ℕ} {y : ℕ+} {s : MonogenicFreeInverse} :
    s ∈ raySubsemigroup x y ↔ 0 < s.p ∧ s.a = x ∧ (s.b : ℤ) - s.p = (y : ℕ) - 1 := by
  rw [mem_raySubsemigroup_iff]; have hy_pos : 0 < (y : ℕ) := y.pos
  refine ⟨?_, fun ⟨hp, ha, hb⟩ ↦ ⟨s.p.toNat.toPNat (by omega), ha, ?_, ?_⟩⟩
  · rintro ⟨p, rfl, hp, hb⟩; have := p.pos; exact ⟨by omega, rfl, by omega⟩
  · change s.p = ((s.p.toNat : ℕ) : ℤ); omega
  · change s.b = s.p.toNat + ((y : ℕ) - 1); omega

/-- The monogenic generator `(-x, 1, y)` of `raySubsemigroup x y`. -/
def rayGen (x : ℕ) (y : ℕ+) : MonogenicFreeInverse :=
  ⟨x, 1, (y : ℕ), Nat.add_pos_right x y.pos, by omega, by have := y.pos; omega⟩
lemma rayGen_def (x : ℕ) (y : ℕ+) :
    rayGen x y = ⟨x, 1, (y : ℕ), Nat.add_pos_right x y.pos, by omega, by have := y.pos; omega⟩ :=
  rfl
@[simp, grind =] lemma rayGen_a (x : ℕ) (y : ℕ+) : (rayGen x y).a = x := rfl
@[simp, grind =] lemma rayGen_p (x : ℕ) (y : ℕ+) : (rayGen x y).p = 1 := rfl
@[simp, grind =] lemma rayGen_b (x : ℕ) (y : ℕ+) : (rayGen x y).b = (y : ℕ) := rfl
@[simp, grind =] theorem toIntTriple_rayGen (x : ℕ) (y : ℕ+) :
    toIntTriple (rayGen x y) = (-(x : ℤ), 1, ((y : ℕ) : ℤ)) := rfl

/-- Positive power coordinate formula for `Semigroup.ppow (rayGen x y) p`. -/
theorem ppow_rayGen_eq (x : ℕ) (y p : ℕ+) :
    Semigroup.ppow (rayGen x y) p =
      ⟨x, (p : ℕ), (p : ℕ) + ((y : ℕ) - 1),
        Nat.add_pos_right x (Nat.add_pos_left p.pos _), by omega, by omega⟩ := by
  have hy_pos : 0 < (y : ℕ) := y.pos
  refine MonogenicFreeInverse.ext
    (by simpa only [rayGen_a] using ppow_a_of_p_pos (x := rayGen x y) (by simp) p)
    (by simp only [ppow_p, rayGen_p, mul_one]) (Nat.cast_injective (R := ℤ) ?_)
  rw [coe_ppow_b_of_p_pos (x := rayGen x y) (by simp) p, rayGen_b, rayGen_p]; push_cast; omega

/-- Every positive power `Semigroup.ppow (rayGen x y) p` belongs to `raySubsemigroup x y`. -/
theorem ppow_rayGen_mem (x : ℕ) (y p : ℕ+) :
    Semigroup.ppow (rayGen x y) p ∈ raySubsemigroup x y := by
  rw [ppow_rayGen_eq]; exact ⟨p, rfl, rfl, rfl⟩

/-- `rayGen x y` belongs to `raySubsemigroup x y`. -/
theorem rayGen_mem_raySubsemigroup (x : ℕ) (y : ℕ+) : rayGen x y ∈ raySubsemigroup x y := by
  simpa only [Semigroup.ppow_one] using ppow_rayGen_mem x y 1

/-- Every `raySubsemigroup x y` is contained in `posSubsemigroup`. -/
theorem raySubsemigroup_le_posSubsemigroup (x : ℕ) (y : ℕ+) :
    raySubsemigroup x y ≤ posSubsemigroup :=
  fun _ hs ↦ (mem_raySubsemigroup_iff_coord.mp hs).1

/-- `raySubsemigroup x y` is generated by `rayGen x y`. -/
theorem closure_rayGen_eq (x : ℕ) (y : ℕ+) :
    Subsemigroup.closure ({rayGen x y} : Set MonogenicFreeInverse) = raySubsemigroup x y := by
  refine le_antisymm
    (Subsemigroup.closure_le.mpr (Set.singleton_subset_iff.mpr (rayGen_mem_raySubsemigroup x y)))
    fun s hs ↦ ?_
  obtain ⟨p, hsa, hsp, hsb⟩ := mem_raySubsemigroup_iff.mp hs
  have hs_eq : s = Semigroup.ppow (rayGen x y) p := by
    rw [ppow_rayGen_eq]; exact MonogenicFreeInverse.ext hsa hsp hsb
  exact hs_eq ▸ ppow_mem_setLike (Subsemigroup.closure _)
    (Subsemigroup.subset_closure (Set.mem_singleton _)) p

/-- Explicit semigroup isomorphism `raySubsemigroup x y ≃* Multiplicative ℕ+`, sending
`(-x, p, p + (y - 1))` to `Multiplicative.ofAdd p`. -/
def rayMulEquiv (x : ℕ) (y : ℕ+) : raySubsemigroup x y ≃* Multiplicative ℕ+ :=
  let fwd : raySubsemigroup x y → Multiplicative ℕ+ := fun u ↦
    Multiplicative.ofAdd <| u.1.p.toNat.toPNat (by
      have hp : 0 < u.1.p := raySubsemigroup_le_posSubsemigroup x y u.2; omega)
  let bwd : Multiplicative ℕ+ → raySubsemigroup x y := fun m ↦
    ⟨Semigroup.ppow (rayGen x y) (Multiplicative.toAdd m),
      ppow_rayGen_mem x y (Multiplicative.toAdd m)⟩
  { toFun := fwd, invFun := bwd
    left_inv := fun u ↦ by
      obtain ⟨p, hua, hup, hub⟩ := mem_raySubsemigroup_iff.mp u.2
      apply Subtype.ext; dsimp only [fwd, bwd]
      have hp_eq : u.1.p.toNat.toPNat (by have := p.pos; omega) = p :=
        PNat.eq (by change u.1.p.toNat = (p : ℕ); omega)
      rw [toAdd_ofAdd, hp_eq, ppow_rayGen_eq]
      exact MonogenicFreeInverse.ext hua.symm hup.symm hub.symm
    right_inv := fun m ↦ by
      apply Multiplicative.toAdd.injective; dsimp only [fwd, bwd]; rw [toAdd_ofAdd]; apply PNat.eq
      change (Semigroup.ppow (rayGen x y) (Multiplicative.toAdd m)).p.toNat =
        (Multiplicative.toAdd m).val
      rw [ppow_p, rayGen_p, mul_one]; exact Int.toNat_natCast _
    map_mul' := fun u v ↦ by
      apply Multiplicative.toAdd.injective; dsimp only [fwd]
      rw [toAdd_mul, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd]; apply PNat.eq
      have hu : 0 < u.1.p := raySubsemigroup_le_posSubsemigroup x y u.2
      have hv : 0 < v.1.p := raySubsemigroup_le_posSubsemigroup x y v.2
      change (u.1.p + v.1.p).toNat = u.1.p.toNat + v.1.p.toNat; omega }
@[simp, grind =] theorem rayMulEquiv_apply (x : ℕ) (y : ℕ+) (u : raySubsemigroup x y) :
    rayMulEquiv x y u = Multiplicative.ofAdd (u.1.p.toNat.toPNat (by
      have hp : 0 < u.1.p := raySubsemigroup_le_posSubsemigroup x y u.2; omega)) := rfl
@[simp, grind =] theorem rayMulEquiv_symm_apply (x : ℕ) (y : ℕ+) (m : Multiplicative ℕ+) :
    (rayMulEquiv x y).symm m =
      ⟨Semigroup.ppow (rayGen x y) (Multiplicative.toAdd m),
        ppow_rayGen_mem x y (Multiplicative.toAdd m)⟩ := rfl

/-- The ray subsemigroups `raySubsemigroup x y` (`(x, y) : ℕ × ℕ+`) are pairwise disjoint. -/
theorem pairwise_disjoint_raySubsemigroup :
    Pairwise fun p q : ℕ × ℕ+ ↦
      Disjoint (raySubsemigroup p.1 p.2 : Set MonogenicFreeInverse)
        (raySubsemigroup q.1 q.2 : Set MonogenicFreeInverse) := by
  intro p q hpq; refine Set.disjoint_left.mpr fun s hsp hsq ↦ hpq ?_
  obtain ⟨_, hap, hbp⟩ := mem_raySubsemigroup_iff_coord.mp hsp
  obtain ⟨_, haq, hbq⟩ := mem_raySubsemigroup_iff_coord.mp hsq
  have := p.2.pos; have := q.2.pos
  exact Prod.ext (hap.symm.trans haq) (PNat.eq (by omega))

/-- Set-theoretic decomposition of `posSubsemigroup` into the union of all `raySubsemigroup x y`. -/
theorem biUnion_raySubsemigroup_eq_posSubsemigroup :
    (⋃ (x : ℕ) (y : ℕ+), (raySubsemigroup x y : Set MonogenicFreeInverse)) =
      (posSubsemigroup : Set MonogenicFreeInverse) := by
  refine Set.Subset.antisymm
    (Set.iUnion₂_subset fun x y ↦ raySubsemigroup_le_posSubsemigroup x y) fun s hs ↦ ?_
  rw [SetLike.mem_coe, mem_posSubsemigroup_iff] at hs; have := s.le_b
  let y : ℕ+ := ⟨((s.b : ℤ) - s.p).toNat + 1, Nat.succ_pos _⟩
  refine Set.mem_iUnion.mpr ⟨s.a, Set.mem_iUnion.mpr ⟨y, ?_⟩⟩
  rw [SetLike.mem_coe, mem_raySubsemigroup_iff_coord]; refine ⟨hs, rfl, ?_⟩
  change (s.b : ℤ) - s.p = ((((s.b : ℤ) - s.p).toNat + 1 : ℕ) : ℤ) - 1; omega

/-- Lattice supremum form of the ray decomposition of `posSubsemigroup`. -/
theorem iSup_raySubsemigroup_eq_posSubsemigroup :
    ⨆ (x : ℕ) (y : ℕ+), raySubsemigroup x y = posSubsemigroup := by
  refine le_antisymm (iSup₂_le raySubsemigroup_le_posSubsemigroup) fun s hs ↦ ?_
  have hs' : s ∈ ⋃ (x : ℕ) (y : ℕ+), (raySubsemigroup x y : Set MonogenicFreeInverse) := by
    rw [biUnion_raySubsemigroup_eq_posSubsemigroup]; exact hs
  rcases Set.mem_iUnion.mp hs' with ⟨x, hx⟩; rcases Set.mem_iUnion.mp hx with ⟨y, hy⟩
  exact le_iSup₂ (f := raySubsemigroup) x y hy

private lemma mem_posChainCarrier_iff (n : ℕ) (s : MonogenicFreeInverse) :
    s ∈ (⋃ x ∈ Set.Iic n, ⋃ y ∈ {y : ℕ+ | (y : ℕ) ≤ n + 1},
        (raySubsemigroup x y : Set MonogenicFreeInverse)) ↔
      0 < s.p ∧ s.a ≤ n ∧ (s.b : ℤ) - s.p ≤ n := by
  simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_ofPred_eq, SetLike.mem_coe,
    mem_raySubsemigroup_iff_coord]
  refine ⟨fun ⟨_, hx, _, hy, hp, rfl, _⟩ ↦ ⟨hp, hx, by omega⟩, fun ⟨hp, ha, hb⟩ ↦ ?_⟩
  have := s.le_b
  refine ⟨s.a, ha, ⟨((s.b : ℤ) - s.p).toNat + 1, Nat.succ_pos _⟩, ?_, hp, rfl, ?_⟩
  · change ((s.b : ℤ) - s.p).toNat + 1 ≤ n + 1; omega
  · change (s.b : ℤ) - s.p = ((((s.b : ℤ) - s.p).toNat + 1 : ℕ) : ℤ) - 1; omega

/-- The $n$-th subsemigroup $T_n = \bigcup_{0 \le x \le n,\, 1 \le y \le n + 1} N_{x, y}$ in the
ascending exhaustion of `posSubsemigroup`. -/
def posChainSubsemigroup (n : ℕ) : Subsemigroup MonogenicFreeInverse where
  carrier := ⋃ x ∈ Set.Iic n, ⋃ y ∈ {y : ℕ+ | (y : ℕ) ≤ n + 1},
    (raySubsemigroup x y : Set MonogenicFreeInverse)
  mul_mem' {u v} hu hv := by
    rw [mem_posChainCarrier_iff] at hu hv ⊢
    rcases hu with ⟨hup, hua, hub⟩; rcases hv with ⟨hvp, hva, hvb⟩
    exact ⟨by rw [mul_p]; exact _root_.add_pos hup hvp,
      Int.ofNat_le.mp (by rw [coe_mul_a]; omega), by rw [coe_mul_b, mul_p]; omega⟩
lemma posChainSubsemigroup_def (n : ℕ) :
    (posChainSubsemigroup n).carrier =
      ⋃ x ∈ Set.Iic n, ⋃ y ∈ {y : ℕ+ | (y : ℕ) ≤ n + 1},
        (raySubsemigroup x y : Set MonogenicFreeInverse) := rfl
/-- Underlying set of `posChainSubsemigroup n` as the bounded union of `raySubsemigroup x y`. -/
theorem coe_posChainSubsemigroup (n : ℕ) :
    (posChainSubsemigroup n : Set MonogenicFreeInverse) =
      ⋃ x ∈ Set.Iic n, ⋃ y ∈ {y : ℕ+ | (y : ℕ) ≤ n + 1},
        (raySubsemigroup x y : Set MonogenicFreeInverse) := rfl
@[simp, grind =] theorem mem_posChainSubsemigroup_iff {n : ℕ} {s : MonogenicFreeInverse} :
    s ∈ posChainSubsemigroup n ↔ 0 < s.p ∧ s.a ≤ n ∧ (s.b : ℤ) - s.p ≤ n :=
  mem_posChainCarrier_iff n s

/-- Every `posChainSubsemigroup n` is a subsemigroup of `posSubsemigroup`. -/
theorem posChainSubsemigroup_le_posSubsemigroup (n : ℕ) :
    posChainSubsemigroup n ≤ posSubsemigroup :=
  fun _ hs ↦ (mem_posChainSubsemigroup_iff.mp hs).1

/-- The subsemigroups `posChainSubsemigroup n` form an ascending chain $T_0 \le T_1 \le \dots$. -/
theorem monotone_posChainSubsemigroup : Monotone posChainSubsemigroup :=
  fun _ _ hmn _ hs ↦
    let ⟨hp, ha, hb⟩ := mem_posChainSubsemigroup_iff.mp hs
    mem_posChainSubsemigroup_iff.mpr ⟨hp, le_trans ha hmn, le_trans hb (Nat.cast_le.mpr hmn)⟩

/-- Set-theoretic exhaustion $P = \bigcup_{n \in \mathbb{N}} T_n$ of `posSubsemigroup`. -/
theorem iUnion_posChainSubsemigroup_eq_posSubsemigroup :
    (⋃ n : ℕ, (posChainSubsemigroup n : Set MonogenicFreeInverse)) =
      (posSubsemigroup : Set MonogenicFreeInverse) := by
  refine Set.Subset.antisymm
    (Set.iUnion_subset posChainSubsemigroup_le_posSubsemigroup) fun s hs ↦ ?_
  rw [SetLike.mem_coe, mem_posSubsemigroup_iff] at hs; have := s.le_b
  let n : ℕ := max s.a ((s.b : ℤ) - s.p).toNat
  refine Set.mem_iUnion.mpr ⟨n, ?_⟩
  rw [SetLike.mem_coe, mem_posChainSubsemigroup_iff]
  exact ⟨hs, le_max_left _ _, by dsimp only [n]; omega⟩

/-- Lattice supremum exhaustion $\bigsqcup_{n \in \mathbb{N}} T_n = P$ of `posSubsemigroup`. -/
theorem iSup_posChainSubsemigroup_eq_posSubsemigroup :
    ⨆ n : ℕ, posChainSubsemigroup n = posSubsemigroup := by
  refine le_antisymm (iSup_le posChainSubsemigroup_le_posSubsemigroup) fun s hs ↦ ?_
  have hs' : s ∈ ⋃ n : ℕ, (posChainSubsemigroup n : Set MonogenicFreeInverse) := by
    rw [iUnion_posChainSubsemigroup_eq_posSubsemigroup]; exact hs
  rcases Set.mem_iUnion.mp hs' with ⟨n, hn⟩; exact le_iSup posChainSubsemigroup n hn

/-! ### 2. Ray-Stable Generating Sets and Finite Presentability in $P$ and $FI_1$ -/

/-- Every finitely generated subsemigroup `S` of `posSubsemigroup` intersects only finitely many
rays `raySubsemigroup x y`. -/
theorem finite_inter_raySubsemigroup_of_fg {S : Subsemigroup MonogenicFreeInverse}
    (hSP : S ≤ posSubsemigroup) (hFG : S.FG) :
    {q : ℕ × ℕ+ | ((raySubsemigroup q.1 q.2 : Set MonogenicFreeInverse) ∩
      (S : Set MonogenicFreeInverse)).Nonempty}.Finite := by
  classical
  obtain ⟨A, hgen, hA⟩ := Subsemigroup.fg_iff.mp hFG
  let N : ℕ := hA.toFinset.sup fun u ↦ max u.a ((u.b : ℤ) - u.p).toNat
  have hS_le : S ≤ posChainSubsemigroup N := by
    rw [← hgen, Subsemigroup.closure_le]; intro u hu
    have hup : 0 < u.p := hSP (hgen ▸ Subsemigroup.subset_closure hu); have := u.le_b
    have hsup := Finset.le_sup
      (f := fun v : MonogenicFreeInverse ↦ max v.a ((v.b : ℤ) - v.p).toNat)
      (hA.mem_toFinset.mpr hu)
    rw [SetLike.mem_coe, mem_posChainSubsemigroup_iff]; exact ⟨hup, by omega, by omega⟩
  let B : Set (ℕ × ℕ+) := {q : ℕ × ℕ+ | q.1 ≤ N ∧ (q.2 : ℕ) ≤ N + 1}
  have hB_fin : B.Finite := by
    let enc : B → Fin (N + 1) × Fin (N + 2) := fun q ↦
      (⟨q.1.1, Nat.lt_succ_of_le q.2.1⟩, ⟨(q.1.2 : ℕ), Nat.lt_succ_of_le q.2.2⟩)
    exact Set.finite_coe_iff.mp <| Finite.of_injective enc fun _ _ h ↦
      Subtype.ext (Prod.ext (congrArg (fun p ↦ p.1.1) h) (PNat.eq (congrArg (fun p ↦ p.2.1) h)))
  refine hB_fin.subset fun q ⟨s, hsRay, hsS⟩ ↦ ?_
  obtain ⟨_, hsa, _⟩ := mem_raySubsemigroup_iff_coord.mp hsRay
  obtain ⟨_, haN, _⟩ := mem_posChainSubsemigroup_iff.mp (hS_le hsS)
  have := q.2.pos; exact ⟨hsa ▸ haN, by omega⟩

/-- Ray-stability condition on `A ⊆ MonogenicFreeInverse`: for all `u, v ∈ A`,
`(v.a : ℤ) - u.p ≤ (u.a : ℤ)` and `(u.b : ℤ) ≤ (v.b : ℤ) + u.p`. -/
def IsRayStableSet (A : Set MonogenicFreeInverse) : Prop :=
  ∀ ⦃u : MonogenicFreeInverse⦄, u ∈ A → ∀ ⦃v : MonogenicFreeInverse⦄, v ∈ A →
    (v.a : ℤ) - u.p ≤ (u.a : ℤ) ∧ (u.b : ℤ) ≤ (v.b : ℤ) + u.p
lemma isRayStableSet_def (A : Set MonogenicFreeInverse) :
    IsRayStableSet A = (∀ ⦃u : MonogenicFreeInverse⦄, u ∈ A → ∀ ⦃v : MonogenicFreeInverse⦄, v ∈ A →
      (v.a : ℤ) - u.p ≤ (u.a : ℤ) ∧ (u.b : ℤ) ≤ (v.b : ℤ) + u.p) := rfl
@[simp, grind =] theorem isRayStableSet_iff {A : Set MonogenicFreeInverse} :
    IsRayStableSet A ↔ ∀ ⦃u : MonogenicFreeInverse⦄, u ∈ A → ∀ ⦃v : MonogenicFreeInverse⦄, v ∈ A →
      (v.a : ℤ) - u.p ≤ (u.a : ℤ) ∧ (u.b : ℤ) ≤ (v.b : ℤ) + u.p := Iff.rfl

/-- Cartesian index set $I = \{a : (-a, p, b) \in A\} \times \{b - p : (-a, p, b) \in A\}$. -/
def niceIndexSet (A : Set MonogenicFreeInverse) : Set (ℕ × ℕ) :=
  (MonogenicFreeInverse.a '' A) ×ˢ ((fun u : MonogenicFreeInverse ↦ ((u.b : ℤ) - u.p).toNat) '' A)
lemma niceIndexSet_def (A : Set MonogenicFreeInverse) :
    niceIndexSet A = (MonogenicFreeInverse.a '' A) ×ˢ
      ((fun u : MonogenicFreeInverse ↦ ((u.b : ℤ) - u.p).toNat) '' A) := rfl
@[simp, grind =] theorem mem_niceIndexSet_iff {A : Set MonogenicFreeInverse} {q : ℕ × ℕ} :
    q ∈ niceIndexSet A ↔
      (∃ u ∈ A, u.a = q.1) ∧ (∃ v ∈ A, ((v.b : ℤ) - v.p).toNat = q.2) := Iff.rfl
/-- `niceIndexSet A` is finite whenever `A` is finite. -/
theorem finite_niceIndexSet {A : Set MonogenicFreeInverse} (hA : A.Finite) :
    (niceIndexSet A).Finite := (hA.image _).prod (hA.image _)

/-- The ray-intersection subsemigroup $S_{x, y} = N_{x, y + 1} \cap S$ for `x, y : ℕ`. -/
def nicePiece (S : Subsemigroup MonogenicFreeInverse) (x y : ℕ) :
    Subsemigroup MonogenicFreeInverse :=
  raySubsemigroup x (⟨y + 1, Nat.succ_pos y⟩ : ℕ+) ⊓ S
lemma nicePiece_def (S : Subsemigroup MonogenicFreeInverse) (x y : ℕ) :
    nicePiece S x y = raySubsemigroup x (⟨y + 1, Nat.succ_pos y⟩ : ℕ+) ⊓ S := rfl
@[simp, grind =] theorem mem_nicePiece_iff {S : Subsemigroup MonogenicFreeInverse} {x y : ℕ}
    {s : MonogenicFreeInverse} :
    s ∈ nicePiece S x y ↔ s ∈ raySubsemigroup x (⟨y + 1, Nat.succ_pos y⟩ : ℕ+) ∧ s ∈ S := Iff.rfl
/-- Coordinate characterization of membership in `nicePiece S x y`. -/
theorem mem_nicePiece_iff_coord {S : Subsemigroup MonogenicFreeInverse} {x y : ℕ}
    {s : MonogenicFreeInverse} :
    s ∈ nicePiece S x y ↔ (0 < s.p ∧ s.a = x ∧ (s.b : ℤ) - s.p = y) ∧ s ∈ S := by
  rw [mem_nicePiece_iff, mem_raySubsemigroup_iff_coord (y := ⟨y + 1, Nat.succ_pos y⟩)]
  change (0 < s.p ∧ s.a = x ∧ (s.b : ℤ) - s.p = ((y + 1 : ℕ) : ℤ) - 1) ∧ s ∈ S ↔ _
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]

private lemma foldl_mul_assoc {M : Type*} [Semigroup M] (a b : M) (zs : List M) :
    zs.foldl (· * ·) (a * b) = a * zs.foldl (· * ·) b := by
  induction zs generalizing b with
  | nil => rfl
  | cons z zs ih => simp only [List.foldl_cons, mul_assoc]; exact ih (b * z)

private lemma exists_cons_foldl_of_mem_closure {M : Type*} [Semigroup M] {A : Set M} {s : M}
    (hs : s ∈ Subsemigroup.closure A) :
    ∃ (u : M) (vs : List M), u ∈ A ∧ (∀ v ∈ vs, v ∈ A) ∧ vs.foldl (· * ·) u = s := by
  induction hs using Subsemigroup.closure_induction with
  | mem a ha => exact ⟨a, [], ha, nofun, rfl⟩
  | mul _ _ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨u₁, vs₁, hu₁, hvs₁, rfl⟩; rcases ih₂ with ⟨u₂, vs₂, hu₂, hvs₂, rfl⟩
    refine ⟨u₁, vs₁ ++ u₂ :: vs₂, hu₁, fun z hz ↦ (List.mem_append.mp hz).elim (hvs₁ z) fun hz₂ ↦
      (List.mem_cons.mp hz₂).elim (· ▸ hu₂) (hvs₂ z), ?_⟩
    rw [List.foldl_append, List.foldl_cons, foldl_mul_assoc]

private lemma sum_map_p_nonneg_of_subset_pos {A : Set MonogenicFreeInverse}
    (hAP : A ⊆ (posSubsemigroup : Set MonogenicFreeInverse)) (ys : List MonogenicFreeInverse)
    (hys : ∀ u ∈ ys, u ∈ A) : 0 ≤ (ys.map MonogenicFreeInverse.p).sum := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons]
    have hyp : 0 < y.p := hAP (hys y List.mem_cons_self)
    have hrest := ih fun u hu ↦ hys u (List.mem_cons_of_mem y hu); omega

/-- Product formula for nonempty lists of elements from a ray-stable positive subset `A`: the left
coordinate is fixed by the head, `.p` is the sum of displacements, `.b - .p` is fixed by the last
factor, and the product belongs to the corresponding `nicePiece` of `Subsemigroup.closure A`. -/
theorem listProd_mem_nicePiece_of_isRayStableSet {A : Set MonogenicFreeInverse}
    (hAP : A ⊆ (posSubsemigroup : Set MonogenicFreeInverse)) (hNice : IsRayStableSet A)
    (us : List MonogenicFreeInverse) (hne : us ≠ []) (hus : ∀ u ∈ us, u ∈ A) :
    let w := us.tail.foldl (· * ·) (us.head hne)
    w.a = (us.head hne).a ∧ w.p = (us.map MonogenicFreeInverse.p).sum ∧
      (w.b : ℤ) = (us.map MonogenicFreeInverse.p).sum +
        (((us.getLast hne).b : ℤ) - (us.getLast hne).p) ∧
      w ∈ nicePiece (Subsemigroup.closure A) (us.head hne).a
        (((us.getLast hne).b : ℤ) - (us.getLast hne).p).toNat := by
  intro w; dsimp only [w]
  rcases us with _ | ⟨u₀, vs⟩
  · exact (hne rfl).elim
  · dsimp only [List.head_cons, List.tail_cons]
    induction vs using List.reverseRecOn with
    | nil =>
      have hu₀A : u₀ ∈ A := hus u₀ List.mem_cons_self
      have hu₀P : 0 < u₀.p := hAP hu₀A; have := u₀.le_b
      have hsum : ([u₀].map MonogenicFreeInverse.p).sum = u₀.p := by simp
      have hlast : [u₀].getLast hne = u₀ := rfl
      refine ⟨rfl, hsum.symm, by rw [hsum, hlast]; dsimp only [List.foldl_nil]; omega, ?_⟩
      rw [hlast]; dsimp only [List.foldl_nil]
      exact mem_nicePiece_iff_coord.mpr ⟨⟨hu₀P, rfl, by omega⟩, Subsemigroup.subset_closure hu₀A⟩
    | append_singleton ys v ih =>
      have hus' : ∀ u ∈ u₀ :: ys, u ∈ A := fun u hu ↦
        (List.mem_cons.mp hu).elim (· ▸ hus u₀ List.mem_cons_self) fun huy ↦
          hus u (List.mem_cons_of_mem u₀ (List.mem_append_left _ huy))
      have hvA : v ∈ A := hus v (List.mem_cons_of_mem u₀ (List.mem_append_right _ (by simp)))
      have hu₀A : u₀ ∈ A := hus u₀ List.mem_cons_self
      have hvp : 0 < v.p := hAP hvA; have := v.le_b
      rcases ih (List.cons_ne_nil u₀ ys) hus' with ⟨hwa, hwp, hwb, hwPiece⟩
      rcases mem_nicePiece_iff_coord.mp hwPiece with ⟨⟨hwp_pos, -, -⟩, hwCl⟩
      set w' := ys.foldl (· * ·) u₀
      let uLast := (u₀ :: ys).getLast (List.cons_ne_nil u₀ ys)
      have hsum_ys : 0 ≤ (ys.map MonogenicFreeInverse.p).sum :=
        sum_map_p_nonneg_of_subset_pos hAP ys fun u hu ↦ hus' u (List.mem_cons_of_mem u₀ hu)
      have hw'_ge_u₀ : u₀.p ≤ w'.p := by rw [hwp, List.map_cons, List.sum_cons]; omega
      have hcond_head := (hNice hu₀A hvA).1
      have hcond_last := (hNice (hus' uLast (List.getLast_mem _)) hvA).2
      have hne_ysv : ys ++ [v] ≠ [] := List.append_ne_nil_of_right_ne_nil ys (List.cons_ne_nil v [])
      have hlast_eq : (u₀ :: (ys ++ [v])).getLast hne = v :=
        (List.getLast_cons hne_ysv).trans List.getLast_concat
      have hsum_eq : ((u₀ :: (ys ++ [v])).map MonogenicFreeInverse.p).sum = w'.p + v.p := by
        rw [hwp]; simp only [List.map_cons, List.map_append, List.map_nil, List.sum_cons,
          List.sum_append, List.sum_nil, add_zero, add_assoc]
      have hfold_eq : (ys ++ [v]).foldl (· * ·) u₀ = w' * v := by
        simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, w']
      have ha_prod : (w' * v).a = u₀.a :=
        Nat.cast_injective (R := ℤ) (by rw [coe_mul_a, hwa]; omega)
      have hp_prod : (w' * v).p = w'.p + v.p := mul_p w' v
      have hb_prod : ((w' * v).b : ℤ) = w'.p + v.p + ((v.b : ℤ) - v.p) := by
        rw [coe_mul_b, hwb, ← hwp]
        change max (w'.p + ((uLast.b : ℤ) - uLast.p)) ((v.b : ℤ) + w'.p) = _; omega
      rw [hfold_eq, hlast_eq, hsum_eq]
      exact ⟨ha_prod, hp_prod, hb_prod, mem_nicePiece_iff_coord.mpr
        ⟨⟨by rw [hp_prod]; omega, ha_prod, by rw [hb_prod, hp_prod]; omega⟩,
          (Subsemigroup.closure A).mul_mem hwCl (Subsemigroup.subset_closure hvA)⟩⟩

private lemma subset_posSubsemigroup_of_closure_eq {S : Subsemigroup MonogenicFreeInverse}
    {A : Set MonogenicFreeInverse} (hSP : S ≤ posSubsemigroup) (hgen : Subsemigroup.closure A = S) :
    A ⊆ (posSubsemigroup : Set MonogenicFreeInverse) :=
  fun _ hu ↦ hSP (hgen ▸ Subsemigroup.subset_closure hu)

/-- Partition of $S = \langle A \rangle \le P$ into nonempty pairwise disjoint subsemigroups
`nicePiece S q.1 q.2` indexed by `q ∈ niceIndexSet A` when `A` satisfies `IsRayStableSet`. -/
theorem nicePiece_partition_of_isRayStableSet {S : Subsemigroup MonogenicFreeInverse}
    {A : Set MonogenicFreeInverse} (hSP : S ≤ posSubsemigroup)
    (hgen : Subsemigroup.closure A = S) (hNice : IsRayStableSet A) :
    (∀ q ∈ niceIndexSet A, (nicePiece S q.1 q.2 : Set MonogenicFreeInverse).Nonempty) ∧
      (niceIndexSet A).PairwiseDisjoint
        (fun q ↦ (nicePiece S q.1 q.2 : Set MonogenicFreeInverse)) ∧
      (⋃ q ∈ niceIndexSet A, (nicePiece S q.1 q.2 : Set MonogenicFreeInverse)) =
        (S : Set MonogenicFreeInverse) := by
  have hAP := subset_posSubsemigroup_of_closure_eq hSP hgen
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, y⟩ ⟨⟨u, huA, rfl⟩, ⟨v, hvA, rfl⟩⟩
    have hprod := (listProd_mem_nicePiece_of_isRayStableSet hAP hNice [u, v]
      (List.cons_ne_nil _ _) (fun z hz ↦ (List.mem_cons.mp hz).elim (· ▸ huA)
        fun hz' ↦ List.mem_singleton.mp hz' ▸ hvA)).2.2.2
    rw [hgen] at hprod; exact ⟨u * v, hprod⟩
  · intro q₁ _ q₂ _ hne
    have hpne : (⟨q₁.1, ⟨q₁.2 + 1, Nat.succ_pos _⟩⟩ : ℕ × ℕ+) ≠
        ⟨q₂.1, ⟨q₂.2 + 1, Nat.succ_pos _⟩⟩ := fun h ↦ by
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      exact hne (Prod.ext h1 (Nat.succ.inj (congrArg PNat.val h2)))
    exact (pairwise_disjoint_raySubsemigroup hpne).mono
      (fun _ hs ↦ (mem_nicePiece_iff.mp hs).1) (fun _ hs ↦ (mem_nicePiece_iff.mp hs).1)
  · refine Set.Subset.antisymm
      (Set.iUnion₂_subset fun _ _ _ hs ↦ (mem_nicePiece_iff.mp hs).2) fun s hs ↦ ?_
    obtain ⟨u₀, vs, hu₀, hvs, rfl⟩ := exists_cons_foldl_of_mem_closure (hgen.symm ▸ hs)
    let us := u₀ :: vs; have hne : us ≠ [] := List.cons_ne_nil u₀ vs
    have hus : ∀ u ∈ us, u ∈ A := fun u hu ↦ (List.mem_cons.mp hu).elim (· ▸ hu₀) (hvs u)
    have hmem := (listProd_mem_nicePiece_of_isRayStableSet hAP hNice us hne hus).2.2.2
    rw [hgen] at hmem
    exact Set.mem_iUnion₂.mpr ⟨((us.head hne).a,
      (((us.getLast hne).b : ℤ) - (us.getLast hne).p).toNat),
      ⟨⟨us.head hne, hus _ (List.head_mem hne), rfl⟩,
        ⟨us.getLast hne, hus _ (List.getLast_mem hne), rfl⟩⟩, hmem⟩

/-- Rectangular multiplication law $S_{x, y} S_{z, t} \subseteq S_{x, t}$ for the ray-intersection
pieces of $S = \langle A \rangle \le P$ under `IsRayStableSet A`. -/
theorem mul_mem_nicePiece_of_isRayStableSet {S : Subsemigroup MonogenicFreeInverse}
    {A : Set MonogenicFreeInverse} (hSP : S ≤ posSubsemigroup)
    (hgen : Subsemigroup.closure A = S) (hNice : IsRayStableSet A) {x y z t : ℕ}
    {u v : MonogenicFreeInverse} (hu : u ∈ nicePiece S x y) (hv : v ∈ nicePiece S z t) :
    u * v ∈ nicePiece S x t := by
  have hAP := subset_posSubsemigroup_of_closure_eq hSP hgen
  rcases mem_nicePiece_iff_coord.mp hu with ⟨⟨_, hua, _⟩, huS⟩
  rcases mem_nicePiece_iff_coord.mp hv with ⟨⟨_, -, hvb⟩, hvS⟩
  obtain ⟨u₁, vs₁, hu₁A, hvs₁, rfl⟩ := exists_cons_foldl_of_mem_closure (hgen.symm ▸ huS)
  obtain ⟨u₂, vs₂, hu₂A, hvs₂, rfl⟩ := exists_cons_foldl_of_mem_closure (hgen.symm ▸ hvS)
  let us₁ := u₁ :: vs₁; let us₂ := u₂ :: vs₂
  have hne₁ : us₁ ≠ [] := List.cons_ne_nil _ _; have hne₂ : us₂ ≠ [] := List.cons_ne_nil _ _
  have hus₁ : ∀ w ∈ us₁, w ∈ A := fun w hw ↦ (List.mem_cons.mp hw).elim (· ▸ hu₁A) (hvs₁ w)
  have hus₂ : ∀ w ∈ us₂, w ∈ A := fun w hw ↦ (List.mem_cons.mp hw).elim (· ▸ hu₂A) (hvs₂ w)
  have hc₁ := listProd_mem_nicePiece_of_isRayStableSet hAP hNice us₁ hne₁ hus₁
  have hc₂ := listProd_mem_nicePiece_of_isRayStableSet hAP hNice us₂ hne₂ hus₂
  have hhead_a : u₁.a = x := hc₁.1.symm.trans hua
  have hlast_b : (((us₂.getLast hne₂).b : ℤ) - (us₂.getLast hne₂).p).toNat = t := by
    have := hc₂.2.1; have := hc₂.2.2.1; dsimp only [us₂, List.tail_cons, List.head_cons] at *; omega
  have happ_ne : us₁ ++ us₂ ≠ [] := List.append_ne_nil_of_left_ne_nil hne₁ us₂
  have happ_A : ∀ w ∈ us₁ ++ us₂, w ∈ A :=
    fun w hw ↦ (List.mem_append.mp hw).elim (hus₁ w) (hus₂ w)
  have hprod_eq : (us₁ ++ us₂).tail.foldl (· * ·) ((us₁ ++ us₂).head happ_ne) =
      vs₁.foldl (· * ·) u₁ * vs₂.foldl (· * ·) u₂ := by
    simp only [us₁, us₂, List.cons_append, List.tail_cons, List.head_cons, List.foldl_append,
      List.foldl_cons]
    exact foldl_mul_assoc _ u₂ vs₂
  have hmem := (listProd_mem_nicePiece_of_isRayStableSet hAP hNice (us₁ ++ us₂) happ_ne
    happ_A).2.2.2
  rw [hgen, hprod_eq, List.head_append_of_ne_nil hne₁, List.getLast_append_of_ne_nil _ hne₂,
    show (us₁.head hne₁).a = x from hhead_a, hlast_b] at hmem
  exact hmem

/-- Indexed rectangular multiplication on `niceIndexSet A`: for `q₁, q₂ ∈ niceIndexSet A`,
`(q₁.1, q₂.2) ∈ niceIndexSet A` and `nicePiece S q₁.1 q₁.2 * nicePiece S q₂.1 q₂.2` lies in
`nicePiece S q₁.1 q₂.2`. -/
theorem mem_nicePiece_mul_of_mem_niceIndexSet {S : Subsemigroup MonogenicFreeInverse}
    {A : Set MonogenicFreeInverse} (hSP : S ≤ posSubsemigroup)
    (hgen : Subsemigroup.closure A = S) (hNice : IsRayStableSet A)
    {q₁ q₂ : ℕ × ℕ} (hq₁ : q₁ ∈ niceIndexSet A) (hq₂ : q₂ ∈ niceIndexSet A)
    {u v : MonogenicFreeInverse} (hu : u ∈ nicePiece S q₁.1 q₁.2)
    (hv : v ∈ nicePiece S q₂.1 q₂.2) :
    (q₁.1, q₂.2) ∈ niceIndexSet A ∧ u * v ∈ nicePiece S q₁.1 q₂.2 :=
  ⟨⟨hq₁.1, hq₂.2⟩, mul_mem_nicePiece_of_isRayStableSet hSP hgen hNice hu hv⟩

/-- Bundled congruence on $S = \langle A \rangle \le P$ whose congruence classes are the sets
`nicePiece S q.1 q.2` for `q ∈ niceIndexSet A`. -/
def niceCon {S : Subsemigroup MonogenicFreeInverse} {A : Set MonogenicFreeInverse}
    (hSP : S ≤ posSubsemigroup) (hgen : Subsemigroup.closure A = S)
    (hNice : IsRayStableSet A) : Con S where
  r u v := ∃ q ∈ niceIndexSet A,
    (u : MonogenicFreeInverse) ∈ nicePiece S q.1 q.2 ∧
      (v : MonogenicFreeInverse) ∈ nicePiece S q.1 q.2
  iseqv :=
    { refl := fun u ↦ by
        have hcov := (nicePiece_partition_of_isRayStableSet hSP hgen hNice).2.2
        have huS : (u : MonogenicFreeInverse) ∈ (S : Set MonogenicFreeInverse) := u.2
        rcases Set.mem_iUnion₂.mp (hcov.symm ▸ huS) with ⟨q, hq, huq⟩; exact ⟨q, hq, huq, huq⟩
      symm := fun ⟨q, hq, hu, hv⟩ ↦ ⟨q, hq, hv, hu⟩
      trans := fun ⟨q₁, hq₁, hu, hv₁⟩ ⟨q₂, hq₂, hv₂, hw⟩ ↦ by
        have hdisj := (nicePiece_partition_of_isRayStableSet hSP hgen hNice).2.1
        have hq_eq : q₁ = q₂ := by
          by_contra hne; exact Set.disjoint_left.mp (hdisj hq₁ hq₂ hne) hv₁ hv₂
        subst hq_eq; exact ⟨q₁, hq₁, hu, hw⟩ }
  mul' := fun ⟨q₁, hq₁, hu₁, hu₂⟩ ⟨q₂, hq₂, hv₁, hv₂⟩ ↦
    ⟨(q₁.1, q₂.2), ⟨hq₁.1, hq₂.2⟩,
      mul_mem_nicePiece_of_isRayStableSet hSP hgen hNice hu₁ hv₁,
      mul_mem_nicePiece_of_isRayStableSet hSP hgen hNice hu₂ hv₂⟩
lemma niceCon_def {S : Subsemigroup MonogenicFreeInverse} {A : Set MonogenicFreeInverse}
    (hSP : S ≤ posSubsemigroup) (hgen : Subsemigroup.closure A = S)
    (hNice : IsRayStableSet A) (u v : S) :
    niceCon hSP hgen hNice u v = (∃ q ∈ niceIndexSet A,
      (u : MonogenicFreeInverse) ∈ nicePiece S q.1 q.2 ∧
        (v : MonogenicFreeInverse) ∈ nicePiece S q.1 q.2) := rfl
@[simp, grind =] theorem niceCon_iff {S : Subsemigroup MonogenicFreeInverse}
    {A : Set MonogenicFreeInverse} {hSP : S ≤ posSubsemigroup}
    {hgen : Subsemigroup.closure A = S} {hNice : IsRayStableSet A} {u v : S} :
    niceCon hSP hgen hNice u v ↔ ∃ q ∈ niceIndexSet A,
      (u : MonogenicFreeInverse) ∈ nicePiece S q.1 q.2 ∧
        (v : MonogenicFreeInverse) ∈ nicePiece S q.1 q.2 := Iff.rfl

/-- Every quotient `(niceCon hSP hgen hNice).Quotient` is a band. -/
theorem isBand_quotient_niceCon {S : Subsemigroup MonogenicFreeInverse}
    {A : Set MonogenicFreeInverse} (hSP : S ≤ posSubsemigroup)
    (hgen : Subsemigroup.closure A = S) (hNice : IsRayStableSet A) :
    Semigroup.IsBand (niceCon hSP hgen hNice).Quotient := by
  rw [Con.isBand_quotient_iff_forall_rel_mul_self]; intro u
  obtain ⟨q, hq, hu, _⟩ := (niceCon hSP hgen hNice).refl u
  exact ⟨q, hq, (nicePiece S q.1 q.2).mul_mem hu hu, hu⟩

/-- When `A` is finite, `(niceCon hSP hgen hNice).Quotient` is finite. -/
theorem finite_quotient_niceCon {S : Subsemigroup MonogenicFreeInverse}
    {A : Set MonogenicFreeInverse} (hA : A.Finite) (hSP : S ≤ posSubsemigroup)
    (hgen : Subsemigroup.closure A = S) (hNice : IsRayStableSet A) :
    Finite (niceCon hSP hgen hNice).Quotient := by
  have : Finite (niceIndexSet A) := (finite_niceIndexSet hA).to_subtype
  have coord_mem : ∀ u : S, (u.1.a, ((u.1.b : ℤ) - u.1.p).toNat) ∈ niceIndexSet A := fun u ↦ by
    obtain ⟨q, hq, hu, _⟩ := (niceCon hSP hgen hNice).refl u
    rcases (mem_nicePiece_iff_coord.mp hu).1 with ⟨_, ha, hb⟩
    rwa [show (u.1.a, ((u.1.b : ℤ) - u.1.p).toNat) = q from
      Prod.ext ha (by rw [hb]; exact Int.toNat_natCast q.2)]
  let idx : S → niceIndexSet A := fun u ↦ ⟨(u.1.a, ((u.1.b : ℤ) - u.1.p).toNat), coord_mem u⟩
  have hidx_con : ∀ u v : S, niceCon hSP hgen hNice u v → idx u = idx v := by
    rintro u v ⟨q, _, hu, hv⟩
    rcases (mem_nicePiece_iff_coord.mp hu).1 with ⟨_, hua, hub⟩
    rcases (mem_nicePiece_iff_coord.mp hv).1 with ⟨_, hva, hvb⟩
    exact Subtype.ext (Prod.ext (hua.trans hva.symm) (by dsimp only [idx]; rw [hub, hvb]))
  refine Finite.of_injective (fun c ↦ Con.liftOn c idx hidx_con) fun c₁ c₂ ↦
    Con.induction_on₂ c₁ c₂ fun u v hEq ↦ ?_
  change idx u = idx v at hEq; rcases Prod.mk.inj (congrArg Subtype.val hEq) with ⟨ha, hb⟩
  have hup : 0 < u.1.p := hSP u.2; have hvp : 0 < v.1.p := hSP v.2
  have := u.1.le_b; have := v.1.le_b; dsimp only [idx] at ha hb
  exact (niceCon hSP hgen hNice).eq.mpr ⟨(u.1.a, ((u.1.b : ℤ) - u.1.p).toNat), coord_mem u,
    mem_nicePiece_iff_coord.mpr ⟨⟨hup, rfl, by omega⟩, u.2⟩,
    mem_nicePiece_iff_coord.mpr ⟨⟨hvp, ha.symm, by omega⟩, v.2⟩⟩

/-- Any subsemigroup $S = \langle A \rangle \le P$ generated by a finite ray-stable subset `A` is
finitely presented as a semigroup. -/
theorem isFinitelyPresented_of_isRayStableSet {S : Subsemigroup MonogenicFreeInverse}
    {A : Set MonogenicFreeInverse} (hA : A.Finite) (hSP : S ≤ posSubsemigroup)
    (hgen : Subsemigroup.closure A = S) (hNice : IsRayStableSet A) :
    Semigroup.IsFinitelyPresented S := by
  let ρ := niceCon hSP hgen hNice
  have hFinQ : Finite ρ.Quotient := finite_quotient_niceCon hA hSP hgen hNice
  have hBand : Semigroup.IsBand ρ.Quotient := isBand_quotient_niceCon hSP hgen hNice
  refine @Semigroup.isFinitelyPresented_of_finite_band_quotient S _ ρ hFinQ hBand fun c ↦
    Con.induction_on c fun u ↦ ?_
  obtain ⟨q, _, huq, _⟩ := ρ.refl u
  have hsub_ray : ∀ w : ρ.classSubsemigroup hBand (ρ.mkMulHom u),
      w.1.1 ∈ raySubsemigroup q.1 (⟨q.2 + 1, Nat.succ_pos q.2⟩ : ℕ+) := fun w ↦ by
    obtain ⟨q', _, hw', hu'⟩ := ρ.eq.mp w.2
    rcases (mem_nicePiece_iff_coord.mp huq).1 with ⟨_, ha, hb⟩
    rcases (mem_nicePiece_iff_coord.mp hu').1 with ⟨_, ha', hb'⟩
    have hq_eq : q' = q := Prod.ext (ha'.symm.trans ha) (Int.ofNat.inj (hb'.symm.trans hb))
    subst hq_eq; exact (mem_nicePiece_iff.mp hw').1
  let ι : ρ.classSubsemigroup hBand (ρ.mkMulHom u) →ₙ*
      raySubsemigroup q.1 (⟨q.2 + 1, Nat.succ_pos q.2⟩ : ℕ+) :=
    ⟨fun w ↦ ⟨w.1.1, hsub_ray w⟩, fun _ _ ↦ rfl⟩
  let φ := (rayMulEquiv q.1 (⟨q.2 + 1, Nat.succ_pos q.2⟩ : ℕ+)).toMulHom.comp ι
  have hφ_inj : Function.Injective φ := fun w₁ w₂ hw ↦
    Subtype.ext <| Subtype.ext <| congrArg (fun z : raySubsemigroup _ _ ↦ z.1) <|
      (rayMulEquiv q.1 (⟨q.2 + 1, Nat.succ_pos q.2⟩ : ℕ+)).injective hw
  exact (Semigroup.isMulFG_and_isFinitelyPresented_of_injective_multiplicative_pnat φ hφ_inj).2

/-- Every finitely generated subsemigroup `S` of `posSubsemigroup` is finitely presented as a
semigroup. -/
theorem isFinitelyPresented_of_le_posSubsemigroup_of_fg {S : Subsemigroup MonogenicFreeInverse}
    (hSP : S ≤ posSubsemigroup) (hFG : S.FG) : Semigroup.IsFinitelyPresented S := by
  classical
  have hJ_fin := finite_inter_raySubsemigroup_of_fg hSP hFG
  let J := {q : ℕ × ℕ+ | ((raySubsemigroup q.1 q.2 : Set MonogenicFreeInverse) ∩
    (S : Set MonogenicFreeInverse)).Nonempty}
  let Q : ℕ := hJ_fin.toFinset.sup fun q : ℕ × ℕ+ ↦ max q.1 ((q.2 : ℕ) - 1)
  let U : Subsemigroup MonogenicFreeInverse :=
    { carrier := {s : MonogenicFreeInverse | s ∈ S ∧ (Q : ℤ) < s.p}
      mul_mem' := fun {u v} ⟨huS, huQ⟩ ⟨hvS, _⟩ ↦ by
        have hvp : 0 < v.p := hSP hvS; exact ⟨S.mul_mem huS hvS, by rw [mul_p]; omega⟩ }
  have hUS : U ≤ S := fun _ hs ↦ hs.1
  have hUP : U ≤ posSubsemigroup := hUS.trans hSP
  have hs_coords : ∀ s ∈ S, s.a ≤ Q ∧ (s.b : ℤ) - s.p ≤ Q := fun s hs ↦ by
    have hsRay : s ∈ ⋃ (x : ℕ) (y : ℕ+), (raySubsemigroup x y : Set MonogenicFreeInverse) := by
      rw [biUnion_raySubsemigroup_eq_posSubsemigroup]; exact hSP hs
    rcases Set.mem_iUnion.mp hsRay with ⟨x, hx⟩; rcases Set.mem_iUnion.mp hx with ⟨y, hy⟩
    have hsup := Finset.le_sup (f := fun q : ℕ × ℕ+ ↦ max q.1 ((q.2 : ℕ) - 1))
      (hJ_fin.mem_toFinset.mpr (⟨s, hy, hs⟩ : (x, y) ∈ J))
    dsimp only at hsup; obtain ⟨_, hsa, hsb⟩ := mem_raySubsemigroup_iff_coord.mp hy
    have := y.pos; exact ⟨by omega, by omega⟩
  have hpiece_fg : ∀ q : J, (raySubsemigroup q.1.1 q.1.2 ⊓ U).FG := fun q ↦ by
    let ι : (raySubsemigroup q.1.1 q.1.2 ⊓ U : Subsemigroup MonogenicFreeInverse) →ₙ*
        raySubsemigroup q.1.1 q.1.2 := ⟨fun w ↦ ⟨w.1, w.2.1⟩, fun _ _ ↦ rfl⟩
    let φ := (rayMulEquiv q.1.1 q.1.2).toMulHom.comp ι
    have hφ_inj : Function.Injective φ := fun w₁ w₂ hw ↦ Subtype.ext <|
      congrArg (fun z : raySubsemigroup _ _ ↦ z.1) ((rayMulEquiv q.1.1 q.1.2).injective hw)
    exact (Semigroup.isMulFG_and_isFinitelyPresented_of_injective_multiplicative_pnat φ hφ_inj).1
  have : Finite J := hJ_fin.to_subtype
  choose A_q hAq_gen hAq_fin using fun q : J ↦ Subsemigroup.fg_iff.mp (hpiece_fg q)
  let A : Set MonogenicFreeInverse := ⋃ q : J, A_q q
  have hA_gen : Subsemigroup.closure A = U := by
    refine le_antisymm (Subsemigroup.closure_le.mpr ?_) fun u hu ↦ ?_
    · rintro s hs; rcases Set.mem_iUnion.mp hs with ⟨q, hsq⟩
      exact (hAq_gen q ▸ Subsemigroup.subset_closure hsq : s ∈ raySubsemigroup _ _ ⊓ U).2
    · have huRay : u ∈ ⋃ (x : ℕ) (y : ℕ+), (raySubsemigroup x y : Set MonogenicFreeInverse) := by
        rw [biUnion_raySubsemigroup_eq_posSubsemigroup]; exact hUP hu
      rcases Set.mem_iUnion.mp huRay with ⟨x, hx⟩; rcases Set.mem_iUnion.mp hx with ⟨y, hy⟩
      let q : J := ⟨(x, y), ⟨u, hy, hu.1⟩⟩
      exact Subsemigroup.closure_mono (Set.subset_iUnion A_q q) (by rw [hAq_gen q]; exact ⟨hy, hu⟩)
  have hA_nice : IsRayStableSet A := fun u hu v hv ↦ by
    have huU : u ∈ U := hA_gen ▸ Subsemigroup.subset_closure hu
    have hvU : v ∈ U := hA_gen ▸ Subsemigroup.subset_closure hv
    obtain ⟨_, hub⟩ := hs_coords u huU.1; obtain ⟨hva, _⟩ := hs_coords v hvU.1
    have := huU.2; have := hvU.2; have := v.le_b; exact ⟨by omega, by omega⟩
  have hFP_U := isFinitelyPresented_of_isRayStableSet (Set.finite_iUnion hAq_fin) hUP hA_gen hA_nice
  have hSdiff_fin : ((S : Set MonogenicFreeInverse) \ (U : Set MonogenicFreeInverse)).Finite :=
    (finite_cSet (3 * Q)).subset fun s ⟨hsS, hsnotU⟩ ↦ by
      have : ¬ (Q : ℤ) < s.p := fun hgt ↦ hsnotU ⟨hsS, hgt⟩
      obtain ⟨hsa, hsb⟩ := hs_coords s hsS; rw [mem_cSet_iff]; omega
  exact (Subsemigroup.isFinitelyPresented_iff_of_le_of_sdiff_finite hUS hSdiff_fin).mp hFP_U

private lemma isFinitelyPresented_of_fg_of_finite_idempotents_of_nonneg
    {S : Subsemigroup MonogenicFreeInverse} (hFG : S.FG)
    (hFin : {e ∈ (S : Set MonogenicFreeInverse) | IsIdempotentElem e}.Finite)
    (hnonneg : ∀ x ∈ S, 0 ≤ x.p) : Semigroup.IsFinitelyPresented S := by
  let T : Subsemigroup MonogenicFreeInverse := S ⊓ posSubsemigroup
  have hSdiff_fin : ((S : Set MonogenicFreeInverse) \ (T : Set MonogenicFreeInverse)).Finite :=
    hFin.subset fun s ⟨hsS, hsnotT⟩ ↦ ⟨hsS, isIdempotentElem_iff_p_eq_zero.mpr <| by
      have : ¬ 0 < s.p := fun hp ↦ hsnotT ⟨hsS, hp⟩; have := hnonneg s hsS; omega⟩
  have hTFG : T.FG := (Subsemigroup.fg_iff_of_le_of_sdiff_finite inf_le_left hSdiff_fin).mpr hFG
  exact (Subsemigroup.isFinitelyPresented_iff_of_le_of_sdiff_finite inf_le_left hSdiff_fin).mp
    (isFinitelyPresented_of_le_posSubsemigroup_of_fg inf_le_right hTFG)

/-- Any finitely generated subsemigroup `S` of `MonogenicFreeInverse` containing only finitely many
idempotents is finitely presented as a semigroup. -/
theorem isFinitelyPresented_of_fg_of_finite_idempotents {S : Subsemigroup MonogenicFreeInverse}
    (hFG : S.FG) (hFin : {e ∈ (S : Set MonogenicFreeInverse) | IsIdempotentElem e}.Finite) :
    Semigroup.IsFinitelyPresented S := by
  rcases (finite_idempotents_iff_forall_nonneg_or_forall_nonpos hFG).mp hFin with hnonneg | hnonpos
  · exact isFinitelyPresented_of_fg_of_finite_idempotents_of_nonneg hFG hFin hnonneg
  · let S' : Subsemigroup MonogenicFreeInverse := S.map swapMulEquiv.toMulHom
    have hFin' : {e ∈ (S' : Set MonogenicFreeInverse) | IsIdempotentElem e}.Finite :=
      (hFin.image swapMulEquiv).subset fun _ ⟨⟨x, hxS, hyx⟩, hyI⟩ ↦
        ⟨x, ⟨hxS, isIdempotentElem_swapMulEquiv_iff.mp
          (show IsIdempotentElem (swapMulEquiv x) from hyx ▸ hyI)⟩, hyx⟩
    have hnonneg' : ∀ y ∈ S', 0 ≤ y.p := by
      rintro _ ⟨x, hxS, rfl⟩; have := hnonpos x hxS
      change 0 ≤ (swapMulEquiv x).p; rw [swapMulEquiv_p]; omega
    exact (Semigroup.mulEquiv_isFinitelyPresented_iff (subsemigroupMapMulEquiv swapMulEquiv S)).mpr
      (isFinitelyPresented_of_fg_of_finite_idempotents_of_nonneg (hFG.map swapMulEquiv.toMulHom)
        hFin' hnonneg')

/-- Subtype-idempotent form: a finitely generated subsemigroup `S` of `MonogenicFreeInverse` with
`{e : S | IsIdempotentElem e}.Finite` is finitely presented as a semigroup. -/
theorem isFinitelyPresented_of_fg_of_finite_subtype_idempotents
    {S : Subsemigroup MonogenicFreeInverse} (hFG : S.FG)
    (hFin : {e : S | IsIdempotentElem e}.Finite) : Semigroup.IsFinitelyPresented S :=
  isFinitelyPresented_of_fg_of_finite_idempotents hFG ((finite_idempotents_subtype_iff S).mp hFin)

/-! ### 3. Main Theorem and Semilattice Corollary -/

/-- Characterization of finitely presented subsemigroups of `MonogenicFreeInverse`: a finitely
generated subsemigroup `S` is finitely presented as a semigroup if and only if it contains only
finitely many idempotents. -/
theorem isFinitelyPresented_subsemigroup_iff_finite_idempotents
    {S : Subsemigroup MonogenicFreeInverse} (hFG : S.FG) :
    Semigroup.IsFinitelyPresented S ↔
      {e ∈ (S : Set MonogenicFreeInverse) | IsIdempotentElem e}.Finite :=
  ⟨fun hFP ↦ Set.not_infinite.mp fun hInf ↦
      not_isFinitelyPresented_of_fg_of_infinite_idempotents hFG hInf hFP,
    isFinitelyPresented_of_fg_of_finite_idempotents hFG⟩

/-- Subtype-idempotent form of `isFinitelyPresented_subsemigroup_iff_finite_idempotents`. -/
theorem isFinitelyPresented_subsemigroup_iff_finite_subtype_idempotents
    {S : Subsemigroup MonogenicFreeInverse} (hFG : S.FG) :
    Semigroup.IsFinitelyPresented S ↔ {e : S | IsIdempotentElem e}.Finite := by
  rw [finite_idempotents_subtype_iff, isFinitelyPresented_subsemigroup_iff_finite_idempotents hFG]

end InverseSemigroup.MonogenicFreeInverse

namespace FreeInverseSemigroup

/-- Characterization of finitely presented subsemigroups of `FreeInverseSemigroup Unit`: a finitely
generated subsemigroup `S` is finitely presented as a semigroup if and only if it contains only
finitely many idempotents. -/
theorem isFinitelyPresented_subsemigroup_unit_iff_finite_idempotents
    {S : Subsemigroup (FreeInverseSemigroup Unit)} (hFG : S.FG) :
    Semigroup.IsFinitelyPresented S ↔
      {e ∈ (S : Set (FreeInverseSemigroup Unit)) | IsIdempotentElem e}.Finite := by
  let φ := _root_.InverseSemigroup.MonogenicFreeInverse.freeInverseUnitMulEquiv
  let S' : Subsemigroup _root_.InverseSemigroup.MonogenicFreeInverse := S.map φ.toMulHom
  have himg : φ '' {e ∈ (S : Set (FreeInverseSemigroup Unit)) | IsIdempotentElem e} =
      {e ∈ (S' : Set _root_.InverseSemigroup.MonogenicFreeInverse) | IsIdempotentElem e} := by
    ext y; constructor
    · rintro ⟨x, ⟨hxS, hxI⟩, rfl⟩
      exact ⟨⟨x, hxS, rfl⟩, by change φ x * φ x = φ x; rw [← map_mul, hxI.eq]⟩
    · rintro ⟨⟨x, hxS, rfl⟩, hyI⟩
      exact ⟨x, ⟨hxS, φ.injective (by rw [map_mul]; exact hyI.eq)⟩, rfl⟩
  rw [Semigroup.mulEquiv_isFinitelyPresented_iff (subsemigroupMapMulEquiv φ S),
    InverseSemigroup.MonogenicFreeInverse.isFinitelyPresented_subsemigroup_iff_finite_idempotents
      (hFG.map φ.toMulHom),
    ← himg, Set.finite_image_iff φ.injective.injOn]

end FreeInverseSemigroup

namespace InverseSemigroup.MonogenicFreeInverse

private lemma infinite_idempotents_of_mem_inverseSubsemigroup_of_p_ne_zero
    {S : InverseSubsemigroup MonogenicFreeInverse} {a : MonogenicFreeInverse}
    (haS : a ∈ S) (hap : a.p ≠ 0) :
    {e ∈ (S : Set MonogenicFreeInverse) | IsIdempotentElem e}.Infinite := by
  let f : ℕ+ → MonogenicFreeInverse := fun n ↦ star (Semigroup.ppow a n) * Semigroup.ppow a n
  have hf_mem : ∀ n : ℕ+, f n ∈ {e ∈ (S : Set MonogenicFreeInverse) | IsIdempotentElem e} :=
    fun n ↦ let hpow := ppow_mem_setLike S haS n
      ⟨S.mul_mem (S.star_mem hpow) hpow, by
        dsimp only [f]; rw [star_mul_self]; exact isIdempotentElem_idem _ _ _⟩
  have hf_sum : ∀ n : ℕ+, (f n).a + (f n).b =
      (Semigroup.ppow a n).a + (Semigroup.ppow a n).b := fun n ↦ by
    dsimp only [f]; rw [star_mul_self, idem_a, idem_b, star_add_eq]
  have hf_inj : Function.Injective f := fun n₁ n₂ hEq ↦ by
    have hsum : (((f n₁).a + (f n₁).b : ℕ) : ℤ) = (((f n₂).a + (f n₂).b : ℕ) : ℤ) :=
      congrArg (fun x : MonogenicFreeInverse ↦ ((x.a + x.b : ℕ) : ℤ)) hEq
    rw [hf_sum, hf_sum] at hsum; push_cast at hsum
    rcases lt_trichotomy a.p 0 with hp_neg | hp0 | hp_pos
    · rw [coe_ppow_a_of_p_neg hp_neg, ppow_b_of_p_neg hp_neg,
        coe_ppow_a_of_p_neg hp_neg, ppow_b_of_p_neg hp_neg] at hsum
      have hmul : ((n₁ : ℕ) : ℤ) * (-a.p) = ((n₂ : ℕ) : ℤ) * (-a.p) := by omega
      exact PNat.eq (Nat.cast_injective (mul_right_cancel₀ (by omega) hmul))
    · exact (hap hp0).elim
    · rw [ppow_a_of_p_pos hp_pos, coe_ppow_b_of_p_pos hp_pos,
        ppow_a_of_p_pos hp_pos, coe_ppow_b_of_p_pos hp_pos] at hsum
      have hmul : ((n₁ : ℕ) : ℤ) * a.p = ((n₂ : ℕ) : ℤ) * a.p := by omega
      exact PNat.eq (Nat.cast_injective (mul_right_cancel₀ (ne_of_gt hp_pos) hmul))
  exact (Set.infinite_range_of_injective hf_inj).mono (Set.range_subset_iff.mpr hf_mem)

/-- A finitely generated inverse subsemigroup `S` of `MonogenicFreeInverse` ($FI_1$) is finitely
presented as a semigroup if and only if `S` is a finite semilattice. -/
theorem isFinitelyPresented_inverseSubsemigroup_iff_finite_semilattice
    {S : InverseSubsemigroup MonogenicFreeInverse} (hFG : S.FG) :
    Semigroup.IsFinitelyPresented S ↔ Finite S ∧ Semigroup.IsSemilattice S := by
  rw [Semigroup.mulEquiv_isFinitelyPresented_iff S.toSubsemigroupMulEquiv,
    isFinitelyPresented_subsemigroup_iff_finite_idempotents
      (InverseSubsemigroup.fg_iff_toSubsemigroup_fg.mp hFG),
    InverseSubsemigroup.coe_toSubsemigroup]
  refine ⟨fun hFin ↦ ?_, fun ⟨hFinS, _⟩ ↦ ?_⟩
  · have hAllIdem : ∀ x : S, IsIdempotentElem x := fun x ↦ by
      by_contra hnot
      have hxp : (x : MonogenicFreeInverse).p ≠ 0 := fun hp0 ↦
        hnot (Subtype.ext (isIdempotentElem_iff_p_eq_zero.mpr hp0).eq)
      exact infinite_idempotents_of_mem_inverseSubsemigroup_of_p_ne_zero x.2 hxp hFin
    have hSub : (S : Set MonogenicFreeInverse) ⊆
        {e ∈ (S : Set MonogenicFreeInverse) | IsIdempotentElem e} :=
      fun s hs ↦ ⟨hs, congrArg Subtype.val (hAllIdem ⟨s, hs⟩).eq⟩
    exact ⟨(hFin.subset hSub).to_subtype,
      Semigroup.isSemilattice_iff_forall_isIdempotentElem.mpr hAllIdem⟩
  · have : Finite (S : Set MonogenicFreeInverse) := hFinS
    exact (Set.toFinite (S : Set MonogenicFreeInverse)).subset fun _ h ↦ h.1

/-- Unconditional inverse-subsemigroup characterization: an arbitrary inverse subsemigroup `S` of
`MonogenicFreeInverse` is finitely presented as a semigroup iff `S` is a finite semilattice. -/
theorem isFinitelyPresented_inverseSubsemigroup_iff
    {S : InverseSubsemigroup MonogenicFreeInverse} :
    Semigroup.IsFinitelyPresented S ↔ Finite S ∧ Semigroup.IsSemilattice S :=
  ⟨fun hFP ↦
    (isFinitelyPresented_inverseSubsemigroup_iff_finite_semilattice
      (InverseSubsemigroup.fg_iff_isMulFG.mpr hFP.isMulFG)).mp hFP,
   fun ⟨hFin, _⟩ ↦ @Semigroup.isFinitelyPresented_of_finite S _ hFin⟩

end InverseSemigroup.MonogenicFreeInverse

namespace FreeInverseSemigroup

private def mapUnitInverseSubsemigroupMulEquiv
    (S : _root_.InverseSemigroup.InverseSubsemigroup (FreeInverseSemigroup Unit)) :
    S ≃* _root_.InverseSemigroup.InverseSubsemigroup.ofSet (S.isInverseSubsemigroup_coe.image
      _root_.InverseSemigroup.MonogenicFreeInverse.freeInverseUnitMulEquiv.toMulHom) :=
  let φ := _root_.InverseSemigroup.MonogenicFreeInverse.freeInverseUnitMulEquiv
  { toFun := fun x ↦ ⟨φ x.1, x.1, x.2, rfl⟩
    invFun := fun y ↦ ⟨φ.symm y.1, by
      rcases y.2 with ⟨x, hx, hxe⟩; change φ x = y.1 at hxe
      rw [← hxe, φ.symm_apply_apply]; exact hx⟩
    left_inv := fun x ↦ Subtype.ext (φ.symm_apply_apply x.1)
    right_inv := fun y ↦ Subtype.ext (φ.apply_symm_apply y.1)
    map_mul' := fun x₁ x₂ ↦ Subtype.ext (map_mul φ x₁.1 x₂.1) }

open InverseSemigroup.MonogenicFreeInverse in
/-- A finitely generated inverse subsemigroup `S` of `FreeInverseSemigroup Unit` is finitely
presented as a semigroup if and only if `S` is a finite semilattice. -/
theorem isFinitelyPresented_inverseSubsemigroup_unit_iff_finite_semilattice
    {S : _root_.InverseSemigroup.InverseSubsemigroup (FreeInverseSemigroup Unit)} (hFG : S.FG) :
    Semigroup.IsFinitelyPresented S ↔ Finite S ∧ Semigroup.IsSemilattice S := by
  let ev := mapUnitInverseSubsemigroupMulEquiv S
  have hFG' := _root_.InverseSemigroup.InverseSubsemigroup.fg_iff_isMulFG.mpr
    ((isMulFG_congr ev).mp (_root_.InverseSemigroup.InverseSubsemigroup.fg_iff_isMulFG.mp hFG))
  rw [Semigroup.mulEquiv_isFinitelyPresented_iff ev, Semigroup.mulEquiv_isSemilattice_iff ev,
    ev.toEquiv.finite_iff]
  exact isFinitelyPresented_inverseSubsemigroup_iff_finite_semilattice hFG'

open InverseSemigroup.MonogenicFreeInverse in
/-- Unconditional inverse-subsemigroup characterization on `FreeInverseSemigroup Unit`. -/
theorem isFinitelyPresented_inverseSubsemigroup_unit_iff
    {S : _root_.InverseSemigroup.InverseSubsemigroup (FreeInverseSemigroup Unit)} :
    Semigroup.IsFinitelyPresented S ↔ Finite S ∧ Semigroup.IsSemilattice S := by
  let ev := mapUnitInverseSubsemigroupMulEquiv S
  rw [Semigroup.mulEquiv_isFinitelyPresented_iff ev, Semigroup.mulEquiv_isSemilattice_iff ev,
    ev.toEquiv.finite_iff]
  exact isFinitelyPresented_inverseSubsemigroup_iff

end FreeInverseSemigroup

/-! ### 4. Concrete Non-Degenerate Witnesses in `MonogenicFreeInverse` -/

namespace InverseSemigroup.MonogenicFreeInverse

/-- Concrete subsemigroup $\langle \mathrm{gen}, (-1, 0, 0) \rangle$ of `MonogenicFreeInverse`,
combining the positive generator `(0, 1, 1)` with the idempotent `(-1, 0, 0)`. -/
def examplePosIdemSubsemigroup : Subsemigroup MonogenicFreeInverse :=
  Subsemigroup.closure ({gen, idem 1 0 (by decide)} : Set MonogenicFreeInverse)
lemma examplePosIdemSubsemigroup_def :
    examplePosIdemSubsemigroup =
      Subsemigroup.closure ({gen, idem 1 0 (by decide)} : Set MonogenicFreeInverse) := rfl

/-- `examplePosIdemSubsemigroup` is finitely generated. -/
theorem fg_examplePosIdemSubsemigroup : examplePosIdemSubsemigroup.FG :=
  Subsemigroup.fg_closure ((Set.finite_singleton _).insert gen)

/-- `examplePosIdemSubsemigroup` is infinite. -/
instance instInfiniteExamplePosIdemSubsemigroup : Infinite examplePosIdemSubsemigroup := by
  have hgen_mem : gen ∈ examplePosIdemSubsemigroup :=
    Subsemigroup.subset_closure (Set.mem_insert _ _)
  refine Infinite.of_injective (fun k : ℕ+ ↦
      (⟨Semigroup.ppow gen k, ppow_mem_setLike examplePosIdemSubsemigroup hgen_mem k⟩ :
        examplePosIdemSubsemigroup)) fun _ _ h ↦ ?_
  have hp := congrArg (fun u : examplePosIdemSubsemigroup ↦ u.1.p) h
  simp only [ppow_p, gen_p, mul_one] at hp; exact PNat.eq (Int.ofNat.inj hp)

/-- `examplePosIdemSubsemigroup` is nontrivial. -/
instance instNontrivialExamplePosIdemSubsemigroup : Nontrivial examplePosIdemSubsemigroup :=
  inferInstance

/-- `examplePosIdemSubsemigroup` is non-commutative. -/
theorem exists_mul_ne_comm_examplePosIdemSubsemigroup :
    ∃ x y : examplePosIdemSubsemigroup, x * y ≠ y * x := by
  refine ⟨⟨gen, Subsemigroup.subset_closure (Set.mem_insert _ _)⟩,
    ⟨idem 1 0 (by decide), Subsemigroup.subset_closure (Set.mem_insert_of_mem _ rfl)⟩, fun h ↦ ?_⟩
  have ha := congrArg (fun z : examplePosIdemSubsemigroup ↦ (z.1.a : ℤ)) h
  change ((gen * idem 1 0 (by decide)).a : ℤ) = ((idem 1 0 (by decide) * gen).a : ℤ) at ha
  simp only [coe_mul_a, gen_a, gen_p, idem_a, idem_p] at ha; omega

/-- `examplePosIdemSubsemigroup` contains a non-idempotent element. -/
theorem exists_not_isIdempotentElem_examplePosIdemSubsemigroup :
    ∃ x : examplePosIdemSubsemigroup, ¬ IsIdempotentElem x :=
  ⟨⟨gen, Subsemigroup.subset_closure (Set.mem_insert _ _)⟩, fun h ↦ by
    have hp := isIdempotentElem_iff_p_eq_zero.mp (isIdempotentElem_subsemigroup_iff.mp h)
    simp only [gen_p] at hp; omega⟩

/-- `examplePosIdemSubsemigroup` contains only finitely many idempotents. -/
theorem finite_idempotents_examplePosIdemSubsemigroup :
    {e ∈ (examplePosIdemSubsemigroup : Set MonogenicFreeInverse) | IsIdempotentElem e}.Finite := by
  refine (finite_idempotents_iff_forall_nonneg_or_forall_nonpos
    fg_examplePosIdemSubsemigroup).mpr (Or.inl fun s hs ↦ ?_)
  induction hs using Subsemigroup.closure_induction with
  | mem u hu =>
    rcases Set.mem_insert_iff.mp hu with rfl | hu'
    · simp only [gen_p, zero_le_one]
    · rw [Set.mem_singleton_iff.mp hu', idem_p]
  | mul _ _ _ _ ihu ihv => rw [mul_p]; exact _root_.add_nonneg ihu ihv

/-- `examplePosIdemSubsemigroup` is finitely presented as a semigroup. -/
theorem isFinitelyPresented_examplePosIdemSubsemigroup :
    Semigroup.IsFinitelyPresented examplePosIdemSubsemigroup :=
  isFinitelyPresented_of_fg_of_finite_idempotents fg_examplePosIdemSubsemigroup
    finite_idempotents_examplePosIdemSubsemigroup

/-- Joint benchmark summary for `examplePosIdemSubsemigroup`. -/
theorem examplePosIdemSubsemigroup_spec :
    examplePosIdemSubsemigroup.FG ∧ Infinite examplePosIdemSubsemigroup ∧
      Nontrivial examplePosIdemSubsemigroup ∧
      (∃ x y : examplePosIdemSubsemigroup, x * y ≠ y * x) ∧
      (∃ x : examplePosIdemSubsemigroup, ¬ IsIdempotentElem x) ∧
      {e ∈ (examplePosIdemSubsemigroup : Set MonogenicFreeInverse) | IsIdempotentElem e}.Finite ∧
      Semigroup.IsFinitelyPresented examplePosIdemSubsemigroup :=
  ⟨fg_examplePosIdemSubsemigroup, inferInstance, inferInstance,
    exists_mul_ne_comm_examplePosIdemSubsemigroup,
    exists_not_isIdempotentElem_examplePosIdemSubsemigroup,
    finite_idempotents_examplePosIdemSubsemigroup,
    isFinitelyPresented_examplePosIdemSubsemigroup⟩

/-- Concrete proper subsemigroup $\langle \mathrm{gen}^2, \mathrm{gen}^{-2} \rangle$ of
`MonogenicFreeInverse` generated by opposite-sign squares. -/
def exampleSquarePairSubsemigroup : Subsemigroup MonogenicFreeInverse :=
  Subsemigroup.closure ({Semigroup.ppow gen 2, Semigroup.ppow genInv 2} : Set MonogenicFreeInverse)
lemma exampleSquarePairSubsemigroup_def :
    exampleSquarePairSubsemigroup = Subsemigroup.closure
      ({Semigroup.ppow gen 2, Semigroup.ppow genInv 2} : Set MonogenicFreeInverse) := rfl

/-- `exampleSquarePairSubsemigroup` is a proper subsemigroup (`≠ ⊤`) of `MonogenicFreeInverse`. -/
theorem exampleSquarePairSubsemigroup_ne_top : exampleSquarePairSubsemigroup ≠ ⊤ := by
  intro htop
  have hdvd : ∀ s ∈ exampleSquarePairSubsemigroup, (2 : ℤ) ∣ s.p := fun s hs ↦ by
    induction hs using Subsemigroup.closure_induction with
    | mem u hu =>
      rcases Set.mem_insert_iff.mp hu with rfl | hu'
      · rw [ppow_p, gen_p]; exact ⟨1, rfl⟩
      · rw [Set.mem_singleton_iff.mp hu', ppow_p, genInv_p]; exact ⟨-1, rfl⟩
    | mul _ _ _ _ ihu ihv => rw [mul_p]; exact dvd_add ihu ihv
  have hgen : (2 : ℤ) ∣ gen.p := hdvd gen (htop ▸ Subsemigroup.mem_top gen)
  rw [gen_p] at hgen; omega

/-- `exampleSquarePairSubsemigroup` is finitely generated. -/
theorem fg_exampleSquarePairSubsemigroup : exampleSquarePairSubsemigroup.FG :=
  Subsemigroup.fg_closure ((Set.finite_singleton _).insert _)

/-- `exampleSquarePairSubsemigroup` contains infinitely many idempotents. -/
theorem infinite_idempotents_exampleSquarePairSubsemigroup :
    {e ∈ (exampleSquarePairSubsemigroup : Set MonogenicFreeInverse) |
      IsIdempotentElem e}.Infinite := by
  refine (infinite_idempotents_iff_pos_and_neg_mem fg_exampleSquarePairSubsemigroup).mpr ⟨?_, ?_⟩
  · refine ⟨Semigroup.ppow gen 2, Subsemigroup.subset_closure (Set.mem_insert _ _), ?_⟩
    rw [isPositiveElem_iff, ppow_p, gen_p]; decide
  · refine ⟨Semigroup.ppow genInv 2,
      Subsemigroup.subset_closure (Set.mem_insert_of_mem _ rfl), ?_⟩
    rw [isNegativeElem_iff, ppow_p, genInv_p]; decide

/-- `exampleSquarePairSubsemigroup` is not finitely presented as a semigroup. -/
theorem not_isFinitelyPresented_exampleSquarePairSubsemigroup :
    ¬ Semigroup.IsFinitelyPresented exampleSquarePairSubsemigroup :=
  not_isFinitelyPresented_of_fg_of_infinite_idempotents fg_exampleSquarePairSubsemigroup
    infinite_idempotents_exampleSquarePairSubsemigroup

/-- Joint benchmark summary for `exampleSquarePairSubsemigroup`. -/
theorem exampleSquarePairSubsemigroup_spec :
    exampleSquarePairSubsemigroup ≠ ⊤ ∧ exampleSquarePairSubsemigroup.FG ∧
      {e ∈ (exampleSquarePairSubsemigroup : Set MonogenicFreeInverse) |
        IsIdempotentElem e}.Infinite ∧
      ¬ Semigroup.IsFinitelyPresented exampleSquarePairSubsemigroup :=
  ⟨exampleSquarePairSubsemigroup_ne_top, fg_exampleSquarePairSubsemigroup,
    infinite_idempotents_exampleSquarePairSubsemigroup,
    not_isFinitelyPresented_exampleSquarePairSubsemigroup⟩

/-- Concrete 8-element inverse subsemigroup $\{(-a, 0, b) \in FI_1 : a \le 2,\, b \le 2\}$ of
`MonogenicFreeInverse`. -/
def exampleBoxSemilattice : InverseSubsemigroup MonogenicFreeInverse where
  carrier := {s : MonogenicFreeInverse | s.p = 0 ∧ s.a ≤ 2 ∧ s.b ≤ 2}
  mul_mem' {u v} := by
    rintro ⟨hup, hua, hub⟩ ⟨hvp, hva, hvb⟩
    exact ⟨by rw [mul_p, hup, hvp, add_zero],
      Int.ofNat_le.mp (by rw [coe_mul_a, hup, sub_zero]; omega),
      Int.ofNat_le.mp (by rw [coe_mul_b, hup, add_zero]; omega)⟩
  star_mem' {u} := by
    rintro ⟨hup, hua, hub⟩
    exact ⟨by rw [star_p, hup, neg_zero],
      Int.ofNat_le.mp (by rw [coe_star_a, hup, add_zero]; omega),
      Int.ofNat_le.mp (by rw [coe_star_b, hup, sub_zero]; omega)⟩
lemma exampleBoxSemilattice_def :
    exampleBoxSemilattice.carrier =
      {s : MonogenicFreeInverse | s.p = 0 ∧ s.a ≤ 2 ∧ s.b ≤ 2} := rfl
@[simp, grind =] theorem mem_exampleBoxSemilattice_iff {s : MonogenicFreeInverse} :
    s ∈ exampleBoxSemilattice ↔ s.p = 0 ∧ s.a ≤ 2 ∧ s.b ≤ 2 := Iff.rfl

/-- `exampleBoxSemilattice` is nontrivial. -/
instance instNontrivialExampleBoxSemilattice : Nontrivial exampleBoxSemilattice := by
  let e₁ : exampleBoxSemilattice := ⟨idem 1 0 (by decide), ⟨rfl, by decide, by decide⟩⟩
  let e₂ : exampleBoxSemilattice := ⟨idem 0 1 (by decide), ⟨rfl, by decide, by decide⟩⟩
  refine ⟨⟨e₁, e₂, fun h ↦ ?_⟩⟩
  have ha := congrArg (fun z : exampleBoxSemilattice ↦ z.1.a) h
  change (idem 1 0 (by decide)).a = (idem 0 1 (by decide)).a at ha
  simp only [idem_a] at ha; omega

/-- `exampleBoxSemilattice` is finite. -/
instance instFiniteExampleBoxSemilattice : Finite exampleBoxSemilattice := by
  have hSub : (exampleBoxSemilattice : Set MonogenicFreeInverse) ⊆ cSet 4 := fun s hs ↦ by
    obtain ⟨_, ha, hb⟩ := mem_exampleBoxSemilattice_iff.mp hs; rw [mem_cSet_iff]; omega
  exact ((finite_cSet 4).subset hSub).to_subtype

/-- `exampleBoxSemilattice` is finitely generated as an inverse subsemigroup. -/
theorem fg_exampleBoxSemilattice : exampleBoxSemilattice.FG :=
  InverseSubsemigroup.fg_iff_isMulFG.mpr
    (Semigroup.isFinitelyPresented_of_finite (S := exampleBoxSemilattice)).isMulFG

/-- `exampleBoxSemilattice` is a semilattice. -/
theorem isSemilattice_exampleBoxSemilattice : Semigroup.IsSemilattice exampleBoxSemilattice :=
  Semigroup.isSemilattice_iff_forall_isIdempotentElem.mpr fun x ↦
    Subtype.ext (isIdempotentElem_iff_p_eq_zero.mpr (mem_exampleBoxSemilattice_iff.mp x.2).1).eq

/-- `exampleBoxSemilattice` contains incomparable idempotents in the natural partial order. -/
theorem exists_incomparable_exampleBoxSemilattice :
    ∃ e f : exampleBoxSemilattice, AreIncomparableIdempotents e.1 f.1 := by
  let e : exampleBoxSemilattice := ⟨idem 2 1 (by decide), ⟨rfl, by decide, by decide⟩⟩
  let f : exampleBoxSemilattice := ⟨idem 1 2 (by decide), ⟨rfl, by decide, by decide⟩⟩
  refine ⟨e, f, (areIncomparableIdempotents_iff_lt_or_lt
    (isIdempotentElem_idem 2 1 (by decide)) (isIdempotentElem_idem 1 2 (by decide))).mpr ?_⟩
  simp only [idem_a, idem_b]; omega

/-- `exampleBoxSemilattice` is finitely presented as a semigroup. -/
theorem isFinitelyPresented_exampleBoxSemilattice :
    Semigroup.IsFinitelyPresented exampleBoxSemilattice :=
  (isFinitelyPresented_inverseSubsemigroup_iff_finite_semilattice fg_exampleBoxSemilattice).mpr
    ⟨inferInstance, isSemilattice_exampleBoxSemilattice⟩

/-- Joint benchmark summary for `exampleBoxSemilattice`. -/
theorem exampleBoxSemilattice_spec :
    Nontrivial exampleBoxSemilattice ∧ exampleBoxSemilattice.FG ∧ Finite exampleBoxSemilattice ∧
      Semigroup.IsSemilattice exampleBoxSemilattice ∧
      (∃ e f : exampleBoxSemilattice, AreIncomparableIdempotents e.1 f.1) ∧
      Semigroup.IsFinitelyPresented exampleBoxSemilattice :=
  ⟨inferInstance, fg_exampleBoxSemilattice, inferInstance, isSemilattice_exampleBoxSemilattice,
    exists_incomparable_exampleBoxSemilattice, isFinitelyPresented_exampleBoxSemilattice⟩

end InverseSemigroup.MonogenicFreeInverse

end Papers.arxiv_2404_05244
end
