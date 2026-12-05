module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongliang Lai, Qingzhu Luo, "Cartesian
   closed and stable subconstructs of [0,1]-Cat", arXiv:2401.01071,
   https://arxiv.org/abs/2401.01071. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Frame.Regular
public import Papers.arxiv_2401_01071.ContinuousTNorm
public import Papers.arxiv_2401_01071.OrdinalSum

import Mathlib.Order.CompleteLatticeIntervals
import Mathlib.Topology.Order.OrderClosed

/-!
# The Square-Idempotent Subquantale $M$ and Way-Below Approximation of $1$

This module formalizes the largest complete subquantale $M = \{a \in [0, 1] \mid T(a, a) \in
\mathbf{Idm}_T\}$ on which squares are idempotent, establishes explicit formulas for $M$ on the
Gödel, product, Łukasiewicz, and general continuous t-norms, constructs the concrete two-block
ordinal-sum example `exampleOrdinalTNorm`, and proves the way-below approximation theorem
$1 = \bigvee \{\alpha \in \mathbf{Idm}_T \mid \alpha \ll 1 \text{ in } M\}$ in Lean with
standard axioms.

## Main declarations

- `Papers.arxiv_2401_01071.IsCompleteSubquantale`,
  `Papers.arxiv_2401_01071.squareIdemSet`, `Papers.arxiv_2401_01071.squareIdemSublattice`,
  `Papers.arxiv_2401_01071.isCompleteSubquantale_squareIdemSet`: square-idempotent complete
  subquantale $M$.
- `Papers.arxiv_2401_01071.squareIdemSet_godel`,
  `Papers.arxiv_2401_01071.squareIdemSet_product`,
  `Papers.arxiv_2401_01071.squareIdemSet_lukasiewicz`,
  `Papers.arxiv_2401_01071.lukasiewiczThreeSet`,
  `Papers.arxiv_2401_01071.squareIdemSet_eq_idemSet_union_iUnion`,
  `Papers.arxiv_2401_01071.exists_lukasiewiczBlock_iso_squareIdemSet`: explicit formulas for $M$.
- `Papers.arxiv_2401_01071.exampleOrdinalTNorm`,
  `Papers.arxiv_2401_01071.isContinuousTNorm_exampleOrdinalTNorm`,
  `Papers.arxiv_2401_01071.idemSet_exampleOrdinalTNorm`,
  `Papers.arxiv_2401_01071.squareIdemSet_exampleOrdinalTNorm`: concrete two-block ordinal sum
  t-norm with $M = [1/2, 3/4] \cup \{0, 1\}$.
- `Papers.arxiv_2401_01071.sSup_idem_wayBelow_top_squareIdemSublattice`,
  `Papers.arxiv_2401_01071.sSup_idemSet_wayBelow_top_eq_one`: idempotent way-below
  approximation of $1$ in $M$.

## Source correspondence

From `main.tex`:

- Section 4 & Remark 4.8 (`\label{M}`, lines 764–799): `IsCompleteSubquantale`, `squareIdemSet`,
  `squareIdemSublattice`, `isCompleteSubquantale_squareIdemSet`, `squareIdemSet_godel`,
  `squareIdemSet_product`, `squareIdemSet_lukasiewicz`, `lukasiewiczThreeSet`,
  `lukasiewiczThreeSublattice`, `IsLukasiewiczBlock`, `LukasiewiczBlock`,
  `squareIdemSet_eq_idemSet_union_iUnion`, `exists_lukasiewiczBlock_iso_squareIdemSet`,
  `exampleOrdinalTNorm`, `isContinuousTNorm_exampleOrdinalTNorm`, `idemSet_exampleOrdinalTNorm`,
  `squareIdemSet_exampleOrdinalTNorm`.
- Proposition 5.9 (`\label{approx}`, lines 898–911):
  `sSup_idem_wayBelow_top_squareIdemSublattice`, `sSup_idemSet_wayBelow_top_eq_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_01071

open unitInterval

section SquareIdempotentSubquantale

/-- A subset $K \subseteq [0, 1]$ is a complete subquantale of $([0, 1], T, 1)$ if it is closed
under arbitrary suprema, arbitrary infima (hence $0, 1 \in K$), and the binary operation $T$. -/
def IsCompleteSubquantale (T : TNorm) (K : Set I) : Prop :=
  (∀ ⦃S : Set I⦄, S ⊆ K → sSup S ∈ K) ∧
    (∀ ⦃S : Set I⦄, S ⊆ K → sInf S ∈ K) ∧
    ∀ ⦃x y : I⦄, x ∈ K → y ∈ K → T x y ∈ K

/-- Definitional expansion of `IsCompleteSubquantale`. -/
lemma isCompleteSubquantale_def (T : TNorm) (K : Set I) :
    IsCompleteSubquantale T K =
      ((∀ ⦃S : Set I⦄, S ⊆ K → sSup S ∈ K) ∧
        (∀ ⦃S : Set I⦄, S ⊆ K → sInf S ∈ K) ∧
        ∀ ⦃x y : I⦄, x ∈ K → y ∈ K → T x y ∈ K) := rfl

/-- Unfolding characterization of `IsCompleteSubquantale`. -/
@[simp, grind =] lemma isCompleteSubquantale_iff {T : TNorm} {K : Set I} :
    IsCompleteSubquantale T K ↔
      (∀ ⦃S : Set I⦄, S ⊆ K → sSup S ∈ K) ∧
        (∀ ⦃S : Set I⦄, S ⊆ K → sInf S ∈ K) ∧
        ∀ ⦃x y : I⦄, x ∈ K → y ∈ K → T x y ∈ K := Iff.rfl

/-- Complete sublattice associated with a complete subquantale $K \subseteq [0, 1]$. -/
noncomputable def IsCompleteSubquantale.toCompleteSublattice {T : TNorm} {K : Set I}
    (hK : IsCompleteSubquantale T K) : CompleteSublattice I :=
  CompleteSublattice.mk' K hK.1 hK.2.1

/-- The square-idempotent set $M = \{a \in [0, 1] \mid T(a, a) \text{ is idempotent}\}$. -/
def squareIdemSet (T : TNorm) : Set I := {a : I | T (T a a) (T a a) = T a a}

/-- Definitional expansion of `squareIdemSet`. -/
lemma squareIdemSet_def (T : TNorm) :
    squareIdemSet T = {a : I | T (T a a) (T a a) = T a a} := rfl

/-- Membership criterion for `squareIdemSet T`. -/
@[simp, grind =] lemma mem_squareIdemSet_iff {T : TNorm} {a : I} :
    a ∈ squareIdemSet T ↔ T (T a a) (T a a) = T a a := Iff.rfl

/-- Equivalence of `a ∈ squareIdemSet T` with `T a a ∈ idemSet T`. -/
lemma mem_squareIdemSet_iff_idemSet {T : TNorm} {a : I} :
    a ∈ squareIdemSet T ↔ T a a ∈ idemSet T := Iff.rfl

/-- Every idempotent element belongs to `squareIdemSet T`. -/
lemma idemSet_subset_squareIdemSet (T : TNorm) : idemSet T ⊆ squareIdemSet T :=
  fun a ha ↦ by
    change T (T a a) (T a a) = T a a
    have ha' : T a a = a := ha
    rw [ha', ha']

/-- Zero belongs to `squareIdemSet T`. -/
lemma zero_mem_squareIdemSet (T : TNorm) : (0 : I) ∈ squareIdemSet T :=
  idemSet_subset_squareIdemSet T (zero_mem_idemSet T)

/-- One belongs to `squareIdemSet T`. -/
lemma one_mem_squareIdemSet (T : TNorm) : (1 : I) ∈ squareIdemSet T :=
  idemSet_subset_squareIdemSet T (one_mem_idemSet T)

/-- For a continuous t-norm $T$, `squareIdemSet T` is closed in $[0, 1]$. -/
lemma isClosed_squareIdemSet {T : TNorm} (hT : IsContinuousTNorm T) :
    IsClosed (squareIdemSet T) := (isClosed_idemSet hT).preimage hT.continuous_diag

/-- For a continuous t-norm $T$, `squareIdemSet T` is closed under arbitrary suprema. -/
lemma sSup_mem_squareIdemSet {T : TNorm} (hT : IsContinuousTNorm T) {S : Set I}
    (hS : S ⊆ squareIdemSet T) : sSup S ∈ squareIdemSet T :=
  isClosed_sSup_mem (isClosed_squareIdemSet hT) (zero_mem_squareIdemSet T) hS

/-- For a continuous t-norm $T$, `squareIdemSet T` is closed under arbitrary infima. -/
lemma sInf_mem_squareIdemSet {T : TNorm} (hT : IsContinuousTNorm T) {S : Set I}
    (hS : S ⊆ squareIdemSet T) : sInf S ∈ squareIdemSet T :=
  isClosed_sInf_mem (isClosed_squareIdemSet hT) (one_mem_squareIdemSet T) hS

/-- For a continuous t-norm $T$, `squareIdemSet T` is closed under $T$. -/
lemma mul_mem_squareIdemSet {T : TNorm} (hT : IsContinuousTNorm T) {x y : I}
    (hx : x ∈ squareIdemSet T) (hy : y ∈ squareIdemSet T) : T x y ∈ squareIdemSet T := by
  rw [mem_squareIdemSet_iff_idemSet] at hx hy ⊢
  have hcomm : T (T x y) (T x y) = T (T x x) (T y y) := by
    rw [T.assoc, ← T.assoc y, T.comm y x, T.assoc, ← T.assoc]
  rw [hcomm]; exact mul_mem_idemSet hT hx hy

/-- For a continuous t-norm $T$, $(M, T, 1)$ is a complete subquantale of $([0, 1], T, 1)$. -/
theorem isCompleteSubquantale_squareIdemSet {T : TNorm} (hT : IsContinuousTNorm T) :
    IsCompleteSubquantale T (squareIdemSet T) :=
  ⟨fun _ hS ↦ sSup_mem_squareIdemSet hT hS, fun _ hS ↦ sInf_mem_squareIdemSet hT hS,
   fun _ _ hx hy ↦ mul_mem_squareIdemSet hT hx hy⟩

/-- Maximality of `squareIdemSet T`: $K \subseteq [0, 1]$ has idempotent squares iff
$K \subseteq M$. -/
lemma subset_squareIdemSet_iff {T : TNorm} {K : Set I} :
    K ⊆ squareIdemSet T ↔ ∀ a ∈ K, T a a ∈ idemSet T := Iff.rfl

/-- The square-idempotent complete sublattice $M \subseteq [0, 1]$ of a continuous t-norm $T$. -/
noncomputable def squareIdemSublattice (T : TNorm) (hT : IsContinuousTNorm T) :
    CompleteSublattice I := (isCompleteSubquantale_squareIdemSet hT).toCompleteSublattice

/-- Carrier coercion of `squareIdemSublattice`. -/
@[simp] lemma coe_squareIdemSublattice (T : TNorm) (hT : IsContinuousTNorm T) :
    (squareIdemSublattice T hT : Set I) = squareIdemSet T := rfl

/-- Membership in `squareIdemSublattice` coincides with `squareIdemSet`. -/
@[simp, grind =] lemma mem_squareIdemSublattice_iff {T : TNorm} {hT : IsContinuousTNorm T}
    {x : I} : x ∈ squareIdemSublattice T hT ↔ x ∈ squareIdemSet T := Iff.rfl

/-- If $u, v \in M$ lie in the same open Archimedean block $(p, q)$, then $T(u, v) = p$. -/
lemma mul_eq_fst_of_mem_archimedeanBlock_of_mem_squareIdemSet {T : TNorm} {B : ArchimedeanBlock T}
    {u v : I} (huB : u ∈ Set.Ioo B.fst B.snd) (hvB : v ∈ Set.Ioo B.fst B.snd)
    (huM : u ∈ squareIdemSet T) (hvM : v ∈ squareIdemSet T) : T u v = B.fst := by
  have hsq_eq {w : I} (hwB : w ∈ Set.Ioo B.fst B.snd) (hwM : w ∈ squareIdemSet T) :
      T w w = B.fst := by
    have hge : B.fst ≤ T w w := B.fst_mem_idemSet.symm.trans_le (T.mono hwB.1.le hwB.1.le)
    rcases eq_or_lt_of_le hge with heq | hgt
    · exact heq.symm
    · exfalso; exact B.not_mem_idemSet hgt ((T.le_left w w).trans_lt hwB.2) hwM
  refine le_antisymm ?_ (B.fst_mem_idemSet.symm.trans_le (T.mono huB.1.le hvB.1.le))
  rcases le_total u v with huv | hvu
  · exact (T.mono huv le_rfl).trans_eq (hsq_eq hvB hvM)
  · exact (T.mono le_rfl hvu).trans_eq (hsq_eq huB huM)

/-- For the Gödel t-norm, every element of $[0, 1]$ is idempotent. -/
@[simp] lemma idemSet_godel : idemSet TNorm.godel = Set.univ := by ext x; simp

/-- For the Gödel t-norm, $M = [0, 1]$. -/
@[simp] theorem squareIdemSet_godel : squareIdemSet TNorm.godel = Set.univ := by ext x; simp

/-- For the product t-norm, $\mathbf{Idm}_{T_{\mathrm{P}}} = \{0, 1\}$. -/
@[simp] lemma idemSet_product : idemSet TNorm.product = {0, 1} := by
  ext x
  simp only [mem_idemSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> simp⟩
  have hval : (x : ℝ) * (x : ℝ) = (x : ℝ) := congrArg Subtype.val h
  rcases mul_eq_zero.mp (show (x : ℝ) * ((x : ℝ) - 1) = 0 by linarith) with hx0 | hx1
  · exact Or.inl (Subtype.ext (by simpa only [Set.Icc.coe_zero] using hx0))
  · exact Or.inr (Subtype.ext (by rw [Set.Icc.coe_one]; linarith))

/-- For the product t-norm, $M = \{0, 1\}$. -/
@[simp] theorem squareIdemSet_product : squareIdemSet TNorm.product = {0, 1} := by
  ext x; rw [mem_squareIdemSet_iff_idemSet, idemSet_product]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> simp⟩
  rcases h with h0 | h1
  · have hval : (x : ℝ) * (x : ℝ) = 0 := congrArg Subtype.val h0
    exact Or.inl (Subtype.ext (by rw [Set.Icc.coe_zero]; nlinarith [x.2.1]))
  · have hval : (x : ℝ) * (x : ℝ) = 1 := congrArg Subtype.val h1
    exact Or.inr (Subtype.ext (by rw [Set.Icc.coe_one]; nlinarith [x.2.1, x.2.2]))

/-- For the Łukasiewicz t-norm, $\mathbf{Idm}_{T_{\mathrm{L}}} = \{0, 1\}$. -/
@[simp] lemma idemSet_lukasiewicz : idemSet TNorm.lukasiewicz = {0, 1} := by
  ext x; simp only [mem_idemSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> simp⟩
  have hval : max 0 ((x : ℝ) + (x : ℝ) - 1) = (x : ℝ) := congrArg Subtype.val h
  rw [max_def] at hval; split_ifs at hval
  · exact Or.inr (Subtype.ext (by rw [Set.Icc.coe_one]; linarith))
  · exact Or.inl (Subtype.ext (by rw [Set.Icc.coe_zero]; linarith))

/-- For the Łukasiewicz t-norm, $M = [0, 1/2] \cup \{1\}$. -/
theorem squareIdemSet_lukasiewicz :
    squareIdemSet TNorm.lukasiewicz = Set.Icc 0 ⟨1 / 2, by norm_num⟩ ∪ {1} := by
  ext x; rw [mem_squareIdemSet_iff_idemSet, idemSet_lukasiewicz]
  simp only [Set.mem_union, Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with h0 | h1
    · have hval : max 0 ((x : ℝ) + (x : ℝ) - 1) = 0 := congrArg Subtype.val h0
      have hle : (x : ℝ) + (x : ℝ) - 1 ≤ 0 := (le_max_right 0 _).trans_eq hval
      exact Or.inl ⟨nonneg', Subtype.coe_le_coe.mp (by linarith)⟩
    · have hval : max 0 ((x : ℝ) + (x : ℝ) - 1) = 1 := congrArg Subtype.val h1
      rw [max_def] at hval; split_ifs at hval
      · exact Or.inr (Subtype.ext (by rw [Set.Icc.coe_one]; linarith))
      · exfalso; norm_num at hval
  · rcases h with ⟨-, hle⟩ | rfl
    · have hle' : (x : ℝ) ≤ 1 / 2 := hle
      exact Or.inl (Subtype.ext (by rw [TNorm.coe_lukasiewicz]; exact max_eq_left (by linarith)))
    · exact Or.inr (TNorm.lukasiewicz.one_left 1)

/-- The three-element Łukasiewicz subquantale $\mathsf{L}_3 = \{0, 1/2, 1\} \subseteq [0, 1]$. -/
noncomputable def lukasiewiczThreeSet : Set I := {0, ⟨1 / 2, by norm_num⟩, 1}

/-- Definitional expansion of `lukasiewiczThreeSet`. -/
lemma lukasiewiczThreeSet_def :
    lukasiewiczThreeSet = ({0, ⟨1 / 2, by norm_num⟩, 1} : Set I) := rfl

/-- Membership criterion for `lukasiewiczThreeSet`. -/
@[simp, grind =] lemma mem_lukasiewiczThreeSet_iff {x : I} :
    x ∈ lukasiewiczThreeSet ↔ x = 0 ∨ x = ⟨1 / 2, by norm_num⟩ ∨ x = 1 := by
  simp only [lukasiewiczThreeSet, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- `lukasiewiczThreeSet` is closed in $[0, 1]$. -/
lemma isClosed_lukasiewiczThreeSet : IsClosed lukasiewiczThreeSet :=
  ((Set.finite_singleton 1).insert _ |>.insert _).isClosed

/-- `lukasiewiczThreeSet` is a complete subquantale of $([0, 1], T_{\mathrm{L}}, 1)$. -/
theorem isCompleteSubquantale_lukasiewiczThreeSet :
    IsCompleteSubquantale TNorm.lukasiewicz lukasiewiczThreeSet := by
  refine ⟨fun _ hS ↦ isClosed_sSup_mem isClosed_lukasiewiczThreeSet
      (by simp) hS,
    fun _ hS ↦ isClosed_sInf_mem isClosed_lukasiewiczThreeSet
      (by simp) hS,
    fun x y hx hy ↦ ?_⟩
  simp only [mem_lukasiewiczThreeSet_iff] at hx hy ⊢
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact Or.inl (by simp)
  · exact Or.inl (by simp)
  · exact Or.inl (by simp)
  · exact Or.inl (by simp)
  · exact Or.inl (Subtype.ext (by rw [TNorm.coe_lukasiewicz]; norm_num))
  · exact Or.inr (Or.inl (by simp))
  · exact Or.inl (by simp)
  · exact Or.inr (Or.inl (by simp))
  · exact Or.inr (Or.inr (by simp))

/-- Complete sublattice structure on $\mathsf{L}_3 = \{0, 1/2, 1\}$. -/
noncomputable def lukasiewiczThreeSublattice : CompleteSublattice I :=
  isCompleteSubquantale_lukasiewiczThreeSet.toCompleteSublattice

/-- Inclusion $\mathsf{L}_3 \subseteq M$ for the Łukasiewicz t-norm. -/
lemma lukasiewiczThreeSet_subset_squareIdemSet :
    lukasiewiczThreeSet ⊆ squareIdemSet TNorm.lukasiewicz := by
  rw [squareIdemSet_lukasiewicz]
  rintro x (rfl | rfl | rfl)
  · exact Or.inl ⟨nonneg', Subtype.coe_le_coe.mp (by norm_num)⟩
  · exact Or.inl ⟨nonneg', le_rfl⟩
  · exact Or.inr rfl

/-- Strict inclusion $\mathsf{L}_3 \subset M$ for the Łukasiewicz t-norm, witnessed by $1/4$. -/
lemma lukasiewiczThreeSet_ssubset_squareIdemSet :
    lukasiewiczThreeSet ⊂ squareIdemSet TNorm.lukasiewicz := by
  refine ⟨lukasiewiczThreeSet_subset_squareIdemSet, fun hsub ↦ ?_⟩
  have hmem : (⟨1 / 4, by norm_num⟩ : I) ∈ lukasiewiczThreeSet :=
    hsub (by rw [squareIdemSet_lukasiewicz]; exact Or.inl ⟨nonneg',
      Subtype.coe_le_coe.mp (by norm_num)⟩)
  rw [mem_lukasiewiczThreeSet_iff] at hmem
  rcases hmem with h | h | h <;>
    { have hv := congrArg Subtype.val h; norm_num [Set.Icc.coe_zero, Set.Icc.coe_one] at hv }

private lemma orderIso_Icc_zero {a b : I} (hab : a ≤ b) (φ : I ≃o Set.Icc a b) :
    (φ 0 : I) = a :=
  le_antisymm (Subtype.mk_le_mk.mp ((φ.map_rel_iff.mpr (φ.symm ⟨a, le_rfl, hab⟩).2.1).trans_eq
    (φ.apply_symm_apply _))) (φ 0).2.1

private lemma orderIso_Icc_one {a b : I} (hab : a ≤ b) (φ : I ≃o Set.Icc a b) :
    (φ 1 : I) = b :=
  le_antisymm (φ 1).2.2 (Subtype.mk_le_mk.mp ((φ.apply_symm_apply ⟨b, hab, le_rfl⟩).symm.trans_le
    (φ.map_rel_iff.mpr (φ.symm ⟨b, hab, le_rfl⟩).2.2)))

private lemma not_mem_squareIdemSet_of_product_iso {T : TNorm} {p : ArchimedeanBlock T}
    {φ : I ≃o Set.Icc p.fst p.snd}
    (hφ : ∀ x y : I, (φ (TNorm.product x y) : I) = T (φ x) (φ y))
    {z : I} (hz : z ∈ Set.Ioo p.fst p.snd) : z ∉ squareIdemSet T := by
  let t : I := φ.symm ⟨z, hz.1.le, hz.2.le⟩
  have hzt : (φ t : I) = z := congrArg Subtype.val (φ.apply_symm_apply _)
  have ht0 : 0 < t := lt_of_le_of_ne nonneg' fun h0 ↦
    hz.1.ne ((orderIso_Icc_zero p.le φ).symm.trans (h0 ▸ hzt))
  have ht1 : t < 1 := lt_of_le_of_ne le_one' fun h1 ↦
    hz.2.ne (hzt.symm.trans (h1 ▸ orderIso_Icc_one p.le φ))
  have hsq0 : (0 : I) < TNorm.product t t := mul_pos ht0 ht0
  have ht0' : (0 : ℝ) < t := ht0
  have ht1' : (t : ℝ) < 1 := ht1
  have hsq1 : TNorm.product t t < 1 := Subtype.coe_lt_coe.mp (by
    rw [TNorm.coe_product, Set.Icc.coe_one]; nlinarith)
  have h_gt : p.fst < T z z :=
    (orderIso_Icc_zero p.le φ).symm.trans_lt
      ((Subtype.mk_lt_mk.mp (φ.strictMono hsq0)).trans_eq ((hφ t t).trans (by rw [hzt])))
  have h_lt : T z z < p.snd :=
    (((hφ t t).trans (by rw [hzt])).symm.trans_lt
      (Subtype.mk_lt_mk.mp (φ.strictMono hsq1))).trans_eq (orderIso_Icc_one p.le φ)
  exact p.not_mem_idemSet h_gt h_lt

private lemma mem_squareIdemSet_iff_of_lukasiewicz_iso {T : TNorm} {p : ArchimedeanBlock T}
    {φ : I ≃o Set.Icc p.fst p.snd}
    (hφ : ∀ x y : I, (φ (TNorm.lukasiewicz x y) : I) = T (φ x) (φ y))
    {z : I} (hz : z ∈ Set.Icc p.fst p.snd) :
    z ∈ squareIdemSet T ↔ z ∈ Set.Icc (φ 0 : I) (φ ⟨1 / 2, by norm_num⟩ : I) ∪ {p.snd} := by
  let t : I := φ.symm ⟨z, hz⟩
  have hzt : (φ t : I) = z := congrArg Subtype.val (φ.apply_symm_apply _)
  have h0 : (φ 0 : I) = p.fst := orderIso_Icc_zero p.le φ
  have h1 : (φ 1 : I) = p.snd := orderIso_Icc_one p.le φ
  have hsq_mem := mul_mem_Icc_of_idem p.fst_mem_idemSet p.snd_mem_idemSet hz hz
  have hidem_iff : T z z ∈ idemSet T ↔ T z z = (φ 0 : I) ∨ T z z = (φ 1 : I) := by
    rw [h0, h1]
    exact ⟨fun hid ↦ by
      rcases eq_or_lt_of_le hsq_mem.1 with heq | hgt
      · exact Or.inl heq.symm
      · rcases eq_or_lt_of_le hsq_mem.2 with heq | hlt
        · exact Or.inr heq
        · exfalso; exact p.not_mem_idemSet hgt hlt hid,
     fun h ↦ by rcases h with h | h <;> rw [h] <;>
       [exact p.fst_mem_idemSet; exact p.snd_mem_idemSet]⟩
  have hzz : T z z = (φ (TNorm.lukasiewicz t t) : I) := by rw [hφ t t, hzt]
  have hinj (u v : I) : (φ u : I) = (φ v : I) ↔ u = v :=
    ⟨fun h ↦ φ.injective (Subtype.ext h), fun h ↦ congrArg (fun w ↦ (φ w : I)) h⟩
  have hle_iff (u v : I) : (φ u : I) ≤ (φ v : I) ↔ u ≤ v := φ.map_rel_iff
  have hluk : TNorm.lukasiewicz t t = 0 ∨ TNorm.lukasiewicz t t = 1 ↔
      t ∈ Set.Icc 0 ⟨1 / 2, by norm_num⟩ ∪ {1} := by
    rw [← squareIdemSet_lukasiewicz, mem_squareIdemSet_iff_idemSet, idemSet_lukasiewicz]; rfl
  rw [mem_squareIdemSet_iff_idemSet, hidem_iff, hzz, hinj, hinj, hluk]
  have hp1 : z = p.snd ↔ t = 1 :=
    ⟨fun hz1 ↦ (hinj t 1).mp (hzt.trans (hz1.trans h1.symm)),
     fun ht1 ↦ hzt.symm.trans (ht1 ▸ h1)⟩
  have hp0 : (φ 0 : I) ≤ z ∧ z ≤ (φ ⟨1 / 2, by norm_num⟩ : I) ↔
      (0 : I) ≤ t ∧ t ≤ ⟨1 / 2, by norm_num⟩ := by rw [← hzt, hle_iff, hle_iff]
  simp only [Set.mem_union, Set.mem_Icc, Set.mem_singleton_iff, hp0, hp1]

/-- Predicate stating that an Archimedean block $p$ is isomorphic to the Łukasiewicz t-norm. -/
def IsLukasiewiczBlock (T : TNorm) (p : ArchimedeanBlock T) : Prop :=
  ∃ φ : I ≃o Set.Icc p.fst p.snd,
    ∀ x y : I, (φ (TNorm.lukasiewicz x y) : I) = T (φ x) (φ y)

/-- Subtype of all Łukasiewicz Archimedean blocks of a triangular norm $T$. -/
def LukasiewiczBlock (T : TNorm) : Type :=
  {p : ArchimedeanBlock T // IsLukasiewiczBlock T p}

/-- General explicit decomposition of $M = \mathrm{squareIdemSet}(T)$ for any continuous t-norm
$T$ and any choice of Łukasiewicz block isomorphisms $\varphi_i$. -/
theorem squareIdemSet_eq_idemSet_union_iUnion {T : TNorm} (hT : IsContinuousTNorm T)
    (φ : ∀ i : LukasiewiczBlock T, I ≃o Set.Icc i.1.fst i.1.snd)
    (hφ : ∀ (i : LukasiewiczBlock T) (x y : I),
      (φ i (TNorm.lukasiewicz x y) : I) = T (φ i x) (φ i y)) :
    squareIdemSet T =
      idemSet T ∪ ⋃ i : LukasiewiczBlock T,
        Set.Icc (φ i 0 : I) (φ i ⟨1 / 2, by norm_num⟩ : I) := by
  ext z; simp only [Set.mem_union, Set.mem_iUnion]
  refine ⟨fun hzM ↦ ?_, fun h ↦ ?_⟩
  · by_cases hzI : z ∈ idemSet T
    · exact Or.inl hzI
    · right
      rcases exists_archimedeanBlock_of_not_mem_idemSet hT hzI with ⟨p, hzp⟩
      have hpL : IsLukasiewiczBlock T p := by
        rcases p.exists_orderIso hT with ⟨ψ, hprod | hluk⟩
        · exfalso; exact not_mem_squareIdemSet_of_product_iso hprod hzp hzM
        · exact ⟨ψ, hluk⟩
      let i : LukasiewiczBlock T := ⟨p, hpL⟩
      exact ⟨i, ((mem_squareIdemSet_iff_of_lukasiewicz_iso (hφ i) ⟨hzp.1.le, hzp.2.le⟩).mp
        hzM).resolve_right hzp.2.ne⟩
  · rcases h with hzI | ⟨i, hzi⟩
    · exact idemSet_subset_squareIdemSet T hzI
    · have hz_ab : z ∈ Set.Icc i.1.fst i.1.snd :=
        ⟨(orderIso_Icc_zero i.1.le (φ i)).symm.trans_le hzi.1,
         hzi.2.trans (φ i ⟨1 / 2, by norm_num⟩).2.2⟩
      exact (mem_squareIdemSet_iff_of_lukasiewicz_iso (hφ i) hz_ab).mpr (Or.inl hzi)

/-- Existential form of the general explicit formula for `squareIdemSet T`. -/
theorem exists_lukasiewiczBlock_iso_squareIdemSet {T : TNorm} (hT : IsContinuousTNorm T) :
    ∃ φ : ∀ i : LukasiewiczBlock T, I ≃o Set.Icc i.1.fst i.1.snd,
      (∀ (i : LukasiewiczBlock T) (x y : I),
        (φ i (TNorm.lukasiewicz x y) : I) = T (φ i x) (φ i y)) ∧
      squareIdemSet T =
        idemSet T ∪ ⋃ i : LukasiewiczBlock T,
          Set.Icc (φ i 0 : I) (φ i ⟨1 / 2, by norm_num⟩ : I) := by
  classical
  let φ : ∀ i : LukasiewiczBlock T, I ≃o Set.Icc i.1.fst i.1.snd := fun i ↦ Classical.choose i.2
  have hφ (i : LukasiewiczBlock T) := Classical.choose_spec i.2
  exact ⟨φ, hφ, squareIdemSet_eq_idemSet_union_iUnion hT φ hφ⟩

/-- Every element $x \in (\varphi_i(0), \varphi_i(1/2)]$ of a Łukasiewicz block belongs to $M$
and is not idempotent. -/
lemma not_mem_idemSet_of_mem_Ioc_lukasiewiczBlock {T : TNorm} (i : LukasiewiczBlock T)
    (φ : I ≃o Set.Icc i.1.fst i.1.snd)
    (hφ : ∀ x y : I, (φ (TNorm.lukasiewicz x y) : I) = T (φ x) (φ y))
    {x : I} (hx : x ∈ Set.Ioc (φ 0 : I) (φ ⟨1 / 2, by norm_num⟩ : I)) :
    x ∈ squareIdemSet T ∧ x ∉ idemSet T := by
  have h0 : (φ 0 : I) = i.1.fst := orderIso_Icc_zero i.1.le φ
  have h1 : (φ 1 : I) = i.1.snd := orderIso_Icc_one i.1.le φ
  have hhalf_lt : (φ ⟨1 / 2, by norm_num⟩ : I) < i.1.snd :=
    (Subtype.mk_lt_mk.mp (φ.strictMono (Subtype.coe_lt_coe.mp (by norm_num)))).trans_eq h1
  have hx_ab : x ∈ Set.Icc i.1.fst i.1.snd := ⟨h0.symm.trans_le hx.1.le, hx.2.trans hhalf_lt.le⟩
  exact ⟨(mem_squareIdemSet_iff_of_lukasiewicz_iso hφ hx_ab).mpr (Or.inl ⟨hx.1.le, hx.2⟩),
    i.1.not_mem_idemSet (h0.symm.trans_lt hx.1) (hx.2.trans_lt hhalf_lt)⟩

/-- Concrete ordinal-sum t-norm on $[0, 1]$ equal to $2 x y$ on $[0, 1/2]^2$,
$\max(x + y - 1, 1/2)$ on $[1/2, 1]^2$, and $\min(x, y)$ otherwise. -/
noncomputable def exampleOrdinalTNorm : TNorm where
  toFun x y :=
    ⟨if max (x : ℝ) (y : ℝ) ≤ 1 / 2 then 2 * (x : ℝ) * (y : ℝ)
     else if 1 / 2 ≤ min (x : ℝ) (y : ℝ) then max ((x : ℝ) + (y : ℝ) - 1) (1 / 2)
     else min (x : ℝ) (y : ℝ), by
      split_ifs with h₁ h₂
      · rw [max_le_iff] at h₁
        exact ⟨by nlinarith [x.2.1, y.2.1], by nlinarith [x.2.1, y.2.1, h₁.1, h₁.2]⟩
      · exact ⟨le_trans (by norm_num) (le_max_right _ _),
          max_le (by linarith [x.2.2, y.2.2]) (by norm_num)⟩
      · exact ⟨le_min x.2.1 y.2.1, (min_le_left _ _).trans x.2.2⟩⟩
  comm' x y := by
    apply Subtype.ext; dsimp only
    rw [max_comm (x : ℝ) y, min_comm (x : ℝ) y, add_comm (x : ℝ) y]
    split_ifs <;> ring
  one_left' x := by
    apply Subtype.ext; dsimp only; rw [Set.Icc.coe_one]
    split_ifs with h₁ h₂
    · exfalso; have : (1 : ℝ) ≤ 1 / 2 := (le_max_left 1 (x : ℝ)).trans h₁; norm_num at this
    · rw [min_eq_right x.2.2] at h₂
      rw [show (1 : ℝ) + x - 1 = x by ring, max_eq_left h₂]
    · exact min_eq_right x.2.2
  mono' x₁ x₂ y₁ y₂ hx hy := by
    rw [← Subtype.coe_le_coe]; dsimp only
    let F (u v : ℝ) : ℝ :=
      if max u v ≤ 1 / 2 then 2 * u * v
      else if 1 / 2 ≤ min u v then max (u + v - 1) (1 / 2) else min u v
    change F x₁ y₁ ≤ F x₂ y₂
    have hlo {u v : ℝ} (hu : u ≤ 1 / 2) (hv : v ≤ 1 / 2) : F u v = 2 * u * v := by
      dsimp only [F]; split_ifs with h <;> [rfl; exfalso; exfalso] <;> exact h (max_le hu hv)
    have hhi {u v : ℝ} (hu : 1 / 2 ≤ u) (hv : 1 / 2 ≤ v) : F u v = max (u + v - 1) (1 / 2) := by
      dsimp only [F]; split_ifs with h₁ h₂
      · rw [max_le_iff] at h₁; rw [le_antisymm h₁.1 hu, le_antisymm h₁.2 hv]; norm_num
      · rfl
      · exfalso; exact h₂ (le_min hu hv)
    have hmix₁ {u v : ℝ} (hu : u ≤ 1 / 2) (hv : 1 / 2 ≤ v) (hv1 : v ≤ 1) : F u v = u := by
      dsimp only [F]; split_ifs with h₁ h₂
      · rw [max_le_iff] at h₁; rw [le_antisymm h₁.2 hv]; ring
      · rw [le_min_iff] at h₂; rw [le_antisymm hu h₂.1]; exact max_eq_right (by linarith)
      · exact min_eq_left (hu.trans hv)
    have hmix₂ {u v : ℝ} (hu : 1 / 2 ≤ u) (hu1 : u ≤ 1) (hv : v ≤ 1 / 2) : F u v = v := by
      have hc : F u v = F v u := by
        dsimp only [F]; rw [max_comm u v, min_comm u v, add_comm u v]; split_ifs <;> ring
      rw [hc]; exact hmix₁ hv hu hu1
    have hx' : (x₁ : ℝ) ≤ x₂ := hx
    have hy' : (y₁ : ℝ) ≤ y₂ := hy
    rcases le_or_gt (x₁ : ℝ) (1 / 2) with hx₁ | hx₁ <;>
      rcases le_or_gt (y₁ : ℝ) (1 / 2) with hy₁ | hy₁ <;>
      rcases le_or_gt (x₂ : ℝ) (1 / 2) with hx₂ | hx₂ <;>
      rcases le_or_gt (y₂ : ℝ) (1 / 2) with hy₂ | hy₂
    · rw [hlo hx₁ hy₁, hlo hx₂ hy₂]; nlinarith [x₁.2.1, y₁.2.1]
    · rw [hlo hx₁ hy₁, hmix₁ hx₂ hy₂.le y₂.2.2]; nlinarith [x₁.2.1, y₁.2.1]
    · rw [hlo hx₁ hy₁, hmix₂ hx₂.le x₂.2.2 hy₂]; nlinarith [x₁.2.1, y₁.2.1]
    · rw [hlo hx₁ hy₁, hhi hx₂.le hy₂.le]
      exact le_trans (by nlinarith [x₁.2.1, y₁.2.1]) (le_max_right _ _)
    · exfalso; linarith
    · rw [hmix₁ hx₁ hy₁.le y₁.2.2, hmix₁ hx₂ hy₂.le y₂.2.2]; exact hx'
    · exfalso; linarith
    · rw [hmix₁ hx₁ hy₁.le y₁.2.2, hhi hx₂.le hy₂.le]; exact hx₁.trans (le_max_right _ _)
    · exfalso; linarith
    · exfalso; linarith
    · rw [hmix₂ hx₁.le x₁.2.2 hy₁, hmix₂ hx₂.le x₂.2.2 hy₂]; exact hy'
    · rw [hmix₂ hx₁.le x₁.2.2 hy₁, hhi hx₂.le hy₂.le]; exact hy₁.trans (le_max_right _ _)
    · exfalso; linarith
    · exfalso; linarith
    · exfalso; linarith
    · rw [hhi hx₁.le hy₁.le, hhi hx₂.le hy₂.le]; exact max_le_max (by linarith) le_rfl
  assoc' x y z := by
    apply Subtype.ext; dsimp only
    let F (u v : ℝ) : ℝ :=
      if max u v ≤ 1 / 2 then 2 * u * v
      else if 1 / 2 ≤ min u v then max (u + v - 1) (1 / 2) else min u v
    change F (F x y) z = F x (F y z)
    have hcomm (u v : ℝ) : F u v = F v u := by
      dsimp only [F]; rw [max_comm u v, min_comm u v, add_comm u v]; split_ifs <;> ring
    have hlo {u v : ℝ} (hu : u ≤ 1 / 2) (hv : v ≤ 1 / 2) : F u v = 2 * u * v := by
      dsimp only [F]; split_ifs with h <;> [rfl; exfalso; exfalso] <;> exact h (max_le hu hv)
    have hhi {u v : ℝ} (hu : 1 / 2 ≤ u) (hv : 1 / 2 ≤ v) : F u v = max (u + v - 1) (1 / 2) := by
      dsimp only [F]; split_ifs with h₁ h₂
      · rw [max_le_iff] at h₁; rw [le_antisymm h₁.1 hu, le_antisymm h₁.2 hv]; norm_num
      · rfl
      · exfalso; exact h₂ (le_min hu hv)
    have hmix {u v : ℝ} (hu : u ≤ 1 / 2) (hv : 1 / 2 ≤ v) (hv1 : v ≤ 1) : F u v = u := by
      dsimp only [F]; split_ifs with h₁ h₂
      · rw [max_le_iff] at h₁; rw [le_antisymm h₁.2 hv]; ring
      · rw [le_min_iff] at h₂; rw [le_antisymm hu h₂.1]; exact max_eq_right (by linarith)
      · exact min_eq_left (hu.trans hv)
    rcases le_total (x : ℝ) (1 / 2) with hx | hx <;>
      rcases le_total (y : ℝ) (1 / 2) with hy | hy <;>
      rcases le_total (z : ℝ) (1 / 2) with hz | hz
    · rw [hlo hx hy, hlo hy hz, hlo (by nlinarith [x.2.1, y.2.1]) hz,
        hlo hx (by nlinarith [y.2.1, z.2.1])]; ring
    · rw [hlo hx hy, hmix (by nlinarith [x.2.1, y.2.1]) hz z.2.2, hmix hy hz z.2.2, hlo hx hy]
    · rw [hmix hx hy y.2.2, hlo hx hz, hcomm (y : ℝ) z, hmix hz hy y.2.2, hlo hx hz]
    · rw [hmix hx hy y.2.2, hmix hx hz z.2.2, hhi hy hz,
        hmix hx (le_max_right _ _) (max_le (by linarith [y.2.2, z.2.2]) (by norm_num))]
    · rw [hcomm (x : ℝ) y, hmix hy hx x.2.2, hlo hy hz, hcomm (x : ℝ),
        hmix (by nlinarith [y.2.1, z.2.1]) hx x.2.2]
    · rw [hcomm (x : ℝ) y, hmix hy hx x.2.2, hmix hy hz z.2.2, hcomm (x : ℝ) y, hmix hy hx x.2.2]
    · rw [hhi hx hy, hcomm _ (z : ℝ),
        hmix hz (le_max_right _ _) (max_le (by linarith [x.2.2, y.2.2]) (by norm_num)),
        hcomm (y : ℝ) z, hmix hz hy y.2.2, hcomm (x : ℝ) z, hmix hz hx x.2.2]
    · rw [hhi hx hy, hhi hy hz, hhi (le_max_right _ _) hz, hhi hx (le_max_right _ _)]
      simp only [max_def]; split_ifs <;> linarith [x.2.1, x.2.2, y.2.1, y.2.2, z.2.1, z.2.2]

/-- Real-valued piecewise formula for `exampleOrdinalTNorm`. -/
@[simp] lemma coe_exampleOrdinalTNorm (x y : I) :
    (exampleOrdinalTNorm x y : ℝ) =
      if max (x : ℝ) (y : ℝ) ≤ 1 / 2 then 2 * (x : ℝ) * (y : ℝ)
      else if 1 / 2 ≤ min (x : ℝ) (y : ℝ) then max ((x : ℝ) + (y : ℝ) - 1) (1 / 2)
      else min (x : ℝ) (y : ℝ) := rfl

/-- The two-block ordinal sum t-norm `exampleOrdinalTNorm` is continuous on $[0, 1]^2$. -/
theorem isContinuousTNorm_exampleOrdinalTNorm : IsContinuousTNorm exampleOrdinalTNorm := by
  refine Continuous.subtype_mk ?_ _
  have hc_fst : Continuous (fun p : I × I ↦ (p.1 : ℝ)) := continuous_fst.subtype_val
  have hc_snd : Continuous (fun p : I × I ↦ (p.2 : ℝ)) := continuous_snd.subtype_val
  have hg : Continuous (fun p : I × I ↦
      if (1 / 2 : ℝ) ≤ min (p.1 : ℝ) (p.2 : ℝ) then max ((p.1 : ℝ) + (p.2 : ℝ) - 1) (1 / 2)
      else min (p.1 : ℝ) (p.2 : ℝ)) := by
    refine Continuous.if_le (((hc_fst.add hc_snd).sub continuous_const).max continuous_const)
      (hc_fst.min hc_snd) continuous_const (hc_fst.min hc_snd) fun p hp ↦ ?_
    rw [← hp]
    have hp1 : (p.1 : ℝ) ≤ 1 := p.1.2.2
    have hp2 : (p.2 : ℝ) ≤ 1 := p.2.2.2
    rcases min_choice (p.1 : ℝ) (p.2 : ℝ) with hmin | hmin <;>
      { rw [hmin] at hp; exact max_eq_right (by linarith) }
  refine Continuous.if_le ((continuous_const.mul hc_fst).mul hc_snd) hg
    (hc_fst.max hc_snd) continuous_const fun p hp ↦ ?_
  have hle := hp.le; rw [max_le_iff] at hle
  have hmin_eq : 2 * (p.1 : ℝ) * (p.2 : ℝ) = min (p.1 : ℝ) (p.2 : ℝ) := by
    rcases max_choice (p.1 : ℝ) (p.2 : ℝ) with hmax | hmax
    · rw [hmax] at hp; rw [hp, min_eq_right (hp ▸ hle.2)]; ring
    · rw [hmax] at hp; rw [hp, min_eq_left (hp ▸ hle.1)]; ring
  split_ifs with hge
  · rw [le_min_iff] at hge
    rw [le_antisymm hle.1 hge.1, le_antisymm hle.2 hge.2]; norm_num
  · exact hmin_eq

/-- For `exampleOrdinalTNorm`, the idempotent set is $\{0, 1/2, 1\}$. -/
theorem idemSet_exampleOrdinalTNorm :
    idemSet exampleOrdinalTNorm = {0, ⟨1 / 2, by norm_num⟩, 1} := by
  ext x
  simp only [mem_idemSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    Subtype.ext_iff, coe_exampleOrdinalTNorm, max_self, min_self,
    Set.Icc.coe_zero, Set.Icc.coe_one]
  split_ifs with h₁ h₂
  · refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with h | h | h <;> nlinarith⟩
    rcases mul_eq_zero.mp (show (x : ℝ) * (2 * (x : ℝ) - 1) = 0 by linarith) with hx0 | hxh
    · exact Or.inl hx0
    · exact Or.inr (Or.inl (by linarith))
  · rw [max_def]; split_ifs
    · exact ⟨fun h ↦ Or.inr (Or.inl h.symm), fun h ↦ by rcases h with h | h | h <;> linarith⟩
    · exact ⟨fun h ↦ Or.inr (Or.inr (by linarith)),
        fun h ↦ by rcases h with h | h | h <;> linarith⟩
  · exfalso; linarith

/-- For `exampleOrdinalTNorm`, the square-idempotent set is $[1/2, 3/4] \cup \{0, 1\}$. -/
theorem squareIdemSet_exampleOrdinalTNorm :
    squareIdemSet exampleOrdinalTNorm =
      Set.Icc ⟨1 / 2, by norm_num⟩ ⟨3 / 4, by norm_num⟩ ∪ {0, 1} := by
  ext x
  rw [mem_squareIdemSet_iff_idemSet, idemSet_exampleOrdinalTNorm]
  simp only [Set.mem_union, Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff,
    ← Subtype.coe_le_coe, Subtype.ext_iff, coe_exampleOrdinalTNorm, max_self, min_self,
    Set.Icc.coe_zero, Set.Icc.coe_one]
  split_ifs with h₁ h₂
  · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h with h0 | hhalf | h1
      · exact Or.inr (Or.inl (by nlinarith [x.2.1]))
      · have hx_eq : (x : ℝ) = 1 / 2 := by nlinarith [x.2.1]
        exact Or.inl ⟨by linarith, by linarith⟩
      · exfalso; nlinarith [x.2.1, h₁]
    · rcases h with ⟨hge, _⟩ | (h0 | h1)
      · rw [le_antisymm h₁ hge]; exact Or.inr (Or.inl (by norm_num))
      · rw [h0]; exact Or.inl (by norm_num)
      · exfalso; linarith
  · rw [max_def]; split_ifs
    · exact ⟨fun _ ↦ Or.inl ⟨h₂, by linarith⟩, fun _ ↦ Or.inr (Or.inl rfl)⟩
    · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · rcases h with h0 | hhalf | h1 <;> [linarith; linarith; exact Or.inr (Or.inr (by linarith))]
      · rcases h with ⟨_, hle⟩ | (h0 | h1) <;>
          [linarith; linarith; exact Or.inr (Or.inr (by linarith))]
  · exfalso; linarith

end SquareIdempotentSubquantale

section WayBelowApproximationInM

/-- In the square-idempotent complete sublattice $M = \mathrm{squareIdemSublattice}(T)$, the top
element $\top$ equals the supremum of all elements $x \in M$ that are idempotent for $T$ and way
below $\top$ in $M$. -/
theorem sSup_idem_wayBelow_top_squareIdemSublattice (T : TNorm) (hT : IsContinuousTNorm T) :
    sSup {x : squareIdemSublattice T hT |
      (x : I) ∈ idemSet T ∧ Order.WayBelow x ⊤} = ⊤ := by
  let M := squareIdemSublattice T hT
  apply Subtype.ext
  rw [CompleteSublattice.coe_sSup, CompleteSublattice.coe_top]
  change sSup _ = (1 : I)
  refine le_antisymm le_one' ?_
  let A : Set I := {α : I | α ∈ idemSet T ∧ α < 1}
  let a : I := sSup A
  have ha_idem : a ∈ idemSet T := sSup_mem_idemSet (fun _ hα ↦ hα.1)
  rcases eq_or_lt_of_le (le_one' (t := a)) with ha1 | ha_lt
  · rw [← ha1]
    refine sSup_le fun α hα ↦ ?_
    have hαM : α ∈ M := idemSet_subset_squareIdemSet T hα.1
    have hwb : Order.WayBelow (⟨α, hαM⟩ : M) ⊤ := by
      rw [Order.wayBelow_iff_sSup]; intro D _ _ htop
      have htop_coe : (1 : I) ≤ sSup {(d : I) | d ∈ D} := by
        have h := Subtype.coe_le_coe.mpr htop
        rw [CompleteSublattice.coe_top, CompleteSublattice.coe_sSup] at h
        exact h
      by_contra! hnone
      have hlt_all : ∀ r ∈ {(d : I) | d ∈ D}, r ≤ α := by
        rintro _ ⟨d, hdD, rfl⟩; exact le_of_lt (Subtype.coe_lt_coe.mpr (hnone d hdD))
      exact hα.2.not_ge (htop_coe.trans (sSup_le hlt_all))
    exact le_sSup ⟨⟨α, hαM⟩, ⟨hα.1, hwb⟩, rfl⟩
  · have hab : IsArchimedeanBlock T a 1 :=
      ⟨ha_lt, ha_idem, one_mem_idemSet T, fun x hax hx1 hx_idem ↦
        hax.not_ge (le_sSup ⟨hx_idem, hx1⟩)⟩
    let p : ArchimedeanBlock T := ⟨(a, 1), hab⟩
    have hex_iso_gap : ∃ u : I, u < 1 ∧ ∀ z ∈ squareIdemSet T, z < 1 → z ≤ u := by
      rcases p.exists_orderIso hT with ⟨φ, hprod | hluk⟩
      · refine ⟨a, ha_lt, fun z hzM hz1 ↦ ?_⟩
        by_contra! hgt; exact not_mem_squareIdemSet_of_product_iso hprod ⟨hgt, hz1⟩ hzM
      · let u : I := (φ ⟨1 / 2, by norm_num⟩ : I)
        have hu_lt : u < 1 :=
          (Subtype.mk_lt_mk.mp (φ.strictMono (Subtype.coe_lt_coe.mp (by norm_num)))).trans_eq
            (orderIso_Icc_one p.le φ)
        refine ⟨u, hu_lt, fun z hzM hz1 ↦ ?_⟩
        rcases le_or_gt z a with hza | haz
        · exact hza.trans ((orderIso_Icc_zero p.le φ).symm.trans_le (φ.monotone nonneg'))
        · have hz_ab : z ∈ Set.Icc p.fst p.snd := ⟨haz.le, le_one'⟩
          exact ((mem_squareIdemSet_iff_of_lukasiewicz_iso hluk hz_ab).mp hzM).resolve_right
            hz1.ne |>.2
    rcases hex_iso_gap with ⟨u, hu_lt, hgap⟩
    have hwb_top : Order.WayBelow (⊤ : M) ⊤ := by
      rw [Order.wayBelow_iff_sSup]; intro D _ _ htop
      have htop_coe : (1 : I) ≤ sSup {(d : I) | d ∈ D} := by
        have h := Subtype.coe_le_coe.mpr htop
        rw [CompleteSublattice.coe_top, CompleteSublattice.coe_sSup] at h
        exact h
      by_contra! hnot
      have hle_u : sSup {(d : I) | d ∈ D} ≤ u := by
        refine sSup_le ?_; rintro _ ⟨d, hdD, rfl⟩
        have hd_lt : (d : I) < 1 := lt_of_le_of_ne le_one' fun hd1 ↦
          (hnot d hdD).ne (Subtype.ext hd1)
        exact hgap d d.2 hd_lt
      exact hu_lt.not_ge (htop_coe.trans hle_u)
    exact le_sSup ⟨⊤, ⟨one_mem_idemSet T, hwb_top⟩, rfl⟩

/-- Unit-interval form of the idempotent way-below approximation theorem in $M$:
$1 = \sup \{\alpha \in \mathbf{Idm}_T \mid \alpha \ll 1 \text{ in } M\}$. -/
theorem sSup_idemSet_wayBelow_top_eq_one (T : TNorm) (hT : IsContinuousTNorm T) :
    (1 : I) = sSup {α : I | α ∈ idemSet T ∧
      ∃ hα : α ∈ squareIdemSublattice T hT,
        Order.WayBelow (⟨α, hα⟩ : squareIdemSublattice T hT) ⊤} := by
  have h := congrArg (Subtype.val : squareIdemSublattice T hT → I)
    (sSup_idem_wayBelow_top_squareIdemSublattice T hT)
  rw [CompleteSublattice.coe_sSup, CompleteSublattice.coe_top] at h
  change sSup _ = (1 : I) at h
  rw [← h]; congr 1; ext α
  exact ⟨fun ⟨⟨β, hβ⟩, ⟨hI, hwb⟩, heq⟩ ↦ by subst heq; exact ⟨hI, hβ, hwb⟩,
    fun ⟨hI, hα, hwb⟩ ↦ ⟨⟨α, hα⟩, ⟨hI, hwb⟩, rfl⟩⟩

end WayBelowApproximationInM

end Papers.arxiv_2401_01071
