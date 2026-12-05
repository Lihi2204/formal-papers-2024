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

public import Papers.arxiv_2401_01071.ContinuousTNorm

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Hom.Set
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Mostert–Shields Ordinal Sum Decomposition for Continuous T-Norms

This module proves the Mostert–Shields ordinal sum theorem for continuous triangular norms on
$[0, 1]$ under standard Lean axioms: every continuous t-norm $T$ decomposes into countably many
pairwise disjoint Archimedean blocks $[a_i, b_i]$ such that on each block $T$ is isomorphic either
to the product t-norm or to the Łukasiewicz t-norm, while outside $\bigcup_i (a_i, b_i)^2$ one
has $T(x, y) = \min(x, y)$.

## Main declarations

- `Papers.arxiv_2401_01071.IsArchimedeanBlock`,
  `Papers.arxiv_2401_01071.ArchimedeanBlock`: predicate and bundled subtype for Archimedean
  blocks of a triangular norm $T$.
- `Papers.arxiv_2401_01071.pairwise_disjoint_archimedeanBlock`,
  `Papers.arxiv_2401_01071.ArchimedeanBlock.instCountable`,
  `Papers.arxiv_2401_01071.compl_idemSet_eq_iUnion`: disjointness, countability, and idempotent
  complement partition into Archimedean open intervals.
- `Papers.arxiv_2401_01071.IsArchimedeanBlock.exists_orderIso`,
  `Papers.arxiv_2401_01071.ArchimedeanBlock.exists_orderIso`: classification of each Archimedean
  block as isomorphic to `TNorm.product` or `TNorm.lukasiewicz`.
- `Papers.arxiv_2401_01071.mostertShields_ordinalSum`: full Mostert–Shields ordinal sum
  decomposition theorem.

## Source correspondence

From `main.tex`:

- Theorem 2.1 (`\label{Ordinal sum}`, lines 191–202): `IsArchimedeanBlock`, `ArchimedeanBlock`,
  `ArchimedeanBlock.instCountable`, `pairwise_disjoint_archimedeanBlock`,
  `compl_idemSet_eq_iUnion`, `apply_eq_min_of_not_mem_iUnion_archimedeanBlock`,
  `IsArchimedeanBlock.exists_orderIso`, `ArchimedeanBlock.exists_orderIso`,
  `mostertShields_ordinalSum`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_01071

open unitInterval

section MostertShieldsOrdinalSum

/-- Predicate characterizing an Archimedean block $[a, b]$ of a triangular norm $T$: $a < b$,
both $a$ and $b$ are idempotent, and no element strictly between $a$ and $b$ is idempotent. -/
def IsArchimedeanBlock (T : TNorm) (a b : I) : Prop :=
  a < b ∧ a ∈ idemSet T ∧ b ∈ idemSet T ∧ ∀ x : I, a < x → x < b → x ∉ idemSet T

/-- Definitional expansion of `IsArchimedeanBlock`. -/
lemma isArchimedeanBlock_def (T : TNorm) (a b : I) :
    IsArchimedeanBlock T a b =
      (a < b ∧ a ∈ idemSet T ∧ b ∈ idemSet T ∧ ∀ x : I, a < x → x < b → x ∉ idemSet T) := rfl

/-- Unfolding characterization of `IsArchimedeanBlock`. -/
@[simp, grind =] lemma isArchimedeanBlock_iff {T : TNorm} {a b : I} :
    IsArchimedeanBlock T a b ↔
      a < b ∧ a ∈ idemSet T ∧ b ∈ idemSet T ∧ ∀ x : I, a < x → x < b → x ∉ idemSet T := Iff.rfl

/-- Strict endpoint inequality of `IsArchimedeanBlock`. -/
lemma IsArchimedeanBlock.lt {T : TNorm} {a b : I} (h : IsArchimedeanBlock T a b) : a < b := h.1

/-- Left endpoint idempotence of `IsArchimedeanBlock`. -/
lemma IsArchimedeanBlock.fst_mem_idemSet {T : TNorm} {a b : I} (h : IsArchimedeanBlock T a b) :
    a ∈ idemSet T := h.2.1

/-- Right endpoint idempotence of `IsArchimedeanBlock`. -/
lemma IsArchimedeanBlock.snd_mem_idemSet {T : TNorm} {a b : I} (h : IsArchimedeanBlock T a b) :
    b ∈ idemSet T := h.2.2.1

/-- Absence of interior idempotents for `IsArchimedeanBlock`. -/
lemma IsArchimedeanBlock.not_mem_idemSet {T : TNorm} {a b x : I} (h : IsArchimedeanBlock T a b)
    (ha : a < x) (hb : x < b) : x ∉ idemSet T := h.2.2.2 x ha hb

/-- Bundled subtype of all Archimedean blocks $(a, b)$ of a triangular norm $T$. -/
def ArchimedeanBlock (T : TNorm) : Type := {p : I × I // IsArchimedeanBlock T p.1 p.2}

namespace ArchimedeanBlock

/-- Left endpoint $a_i$ of an Archimedean block. -/
def fst {T : TNorm} (p : ArchimedeanBlock T) : I := p.1.1

/-- Right endpoint $b_i$ of an Archimedean block. -/
def snd {T : TNorm} (p : ArchimedeanBlock T) : I := p.1.2

/-- Two Archimedean blocks are equal iff their left and right endpoints agree. -/
@[ext] lemma ext {T : TNorm} {p q : ArchimedeanBlock T} (h₁ : p.fst = q.fst) (h₂ : p.snd = q.snd) :
    p = q := Subtype.ext (Prod.ext h₁ h₂)

/-- Every Archimedean block satisfies `IsArchimedeanBlock`. -/
lemma isArchimedeanBlock {T : TNorm} (p : ArchimedeanBlock T) :
    IsArchimedeanBlock T p.fst p.snd := p.2

/-- Strict inequality $a_i < b_i$ of endpoints of an Archimedean block. -/
lemma lt {T : TNorm} (p : ArchimedeanBlock T) : p.fst < p.snd := p.2.lt

/-- Non-strict inequality $a_i \le b_i$ of endpoints of an Archimedean block. -/
lemma le {T : TNorm} (p : ArchimedeanBlock T) : p.fst ≤ p.snd := p.lt.le

/-- Left endpoint $a_i$ is idempotent. -/
lemma fst_mem_idemSet {T : TNorm} (p : ArchimedeanBlock T) : p.fst ∈ idemSet T :=
  p.2.fst_mem_idemSet

/-- Right endpoint $b_i$ is idempotent. -/
lemma snd_mem_idemSet {T : TNorm} (p : ArchimedeanBlock T) : p.snd ∈ idemSet T :=
  p.2.snd_mem_idemSet

/-- No interior point of $(a_i, b_i)$ is idempotent. -/
lemma not_mem_idemSet {T : TNorm} (p : ArchimedeanBlock T) {x : I}
    (ha : p.fst < x) (hb : x < p.snd) : x ∉ idemSet T := p.2.not_mem_idemSet ha hb

end ArchimedeanBlock

/-- Every non-idempotent element $x \notin \mathbf{Idm}_T$ of a continuous t-norm $T$ belongs to
the open interval $(a, b)$ of an Archimedean block. -/
lemma exists_archimedeanBlock_of_not_mem_idemSet {T : TNorm} (hT : IsContinuousTNorm T) {x : I}
    (hx : x ∉ idemSet T) : ∃ p : ArchimedeanBlock T, x ∈ Set.Ioo p.fst p.snd := by
  let L : Set I := {z : I | z ∈ idemSet T ∧ z ≤ x}
  let U : Set I := {z : I | z ∈ idemSet T ∧ x ≤ z}
  let a : I := sSup L
  let b : I := sInf U
  have haL : a ∈ L := isClosed_sSup_mem ((isClosed_idemSet hT).inter isClosed_Iic)
    ⟨zero_mem_idemSet T, nonneg'⟩ Set.Subset.rfl
  have hbU : b ∈ U := isClosed_sInf_mem ((isClosed_idemSet hT).inter isClosed_Ici)
    ⟨one_mem_idemSet T, le_one'⟩ Set.Subset.rfl
  have hax : a < x := lt_of_le_of_ne haL.2 fun h ↦ hx (h ▸ haL.1)
  have hxb : x < b := lt_of_le_of_ne hbU.2 fun h ↦ hx (h.symm ▸ hbU.1)
  refine ⟨⟨(a, b), hax.trans hxb, haL.1, hbU.1, fun y hay hyb hyIdem ↦ ?_⟩, hax, hxb⟩
  rcases le_total y x with hyx | hxy
  · exact hay.not_ge (le_sSup ⟨hyIdem, hyx⟩)
  · exact hyb.not_ge (sInf_le ⟨hyIdem, hxy⟩)

/-- Open intervals $(a_i, b_i)$ of distinct Archimedean blocks are pairwise disjoint. -/
theorem pairwise_disjoint_archimedeanBlock (T : TNorm) :
    Pairwise fun p q : ArchimedeanBlock T ↦
      Disjoint (Set.Ioo p.fst p.snd) (Set.Ioo q.fst q.snd) := by
  intro p q hpq; rw [Set.disjoint_left]; intro x hxp hxq; apply hpq
  have hfst : p.fst = q.fst := by
    rcases lt_trichotomy p.fst q.fst with hlt | heq | hgt
    · exfalso; exact p.not_mem_idemSet hlt (hxq.1.trans hxp.2) q.fst_mem_idemSet
    · exact heq
    · exfalso; exact q.not_mem_idemSet hgt (hxp.1.trans hxq.2) p.fst_mem_idemSet
  have hsnd : p.snd = q.snd := by
    rcases lt_trichotomy p.snd q.snd with hlt | heq | hgt
    · exfalso; exact q.not_mem_idemSet (hxq.1.trans hxp.2) hlt p.snd_mem_idemSet
    · exact heq
    · exfalso; exact p.not_mem_idemSet (hxp.1.trans hxq.2) hgt q.snd_mem_idemSet
  exact ArchimedeanBlock.ext hfst hsnd

/-- The set `ArchimedeanBlock T` of Archimedean blocks of any t-norm $T$ is countable. -/
instance ArchimedeanBlock.instCountable (T : TNorm) : Countable (ArchimedeanBlock T) := by
  classical
  have hrat : ∀ p : ArchimedeanBlock T, ∃ q : ℚ, (p.fst : ℝ) < q ∧ (q : ℝ) < p.snd :=
    fun p ↦ exists_rat_btwn p.lt
  let f : ArchimedeanBlock T → ℚ := fun p ↦ Classical.choose (hrat p)
  refine Function.Injective.countable (f := f) fun p₁ p₂ heq ↦ ?_
  by_contra hne
  have hq₁ : (p₁.fst : ℝ) < f p₁ ∧ (f p₁ : ℝ) < p₁.snd := Classical.choose_spec (hrat p₁)
  have hq₂ : (p₂.fst : ℝ) < f p₁ ∧ (f p₁ : ℝ) < p₂.snd := by
    rw [heq]; exact Classical.choose_spec (hrat p₂)
  let x : I := ⟨f p₁, p₁.fst.2.1.trans hq₁.1.le, hq₁.2.le.trans p₁.snd.2.2⟩
  exact Set.disjoint_left.mp (pairwise_disjoint_archimedeanBlock T hne)
    (show x ∈ Set.Ioo p₁.fst p₁.snd from hq₁) (show x ∈ Set.Ioo p₂.fst p₂.snd from hq₂)

/-- For a continuous t-norm $T$, the complement of $\mathbf{Idm}_T$ is the union of the open
intervals $(a_i, b_i)$ over all Archimedean blocks. -/
theorem compl_idemSet_eq_iUnion {T : TNorm} (hT : IsContinuousTNorm T) :
    (idemSet T)ᶜ = ⋃ p : ArchimedeanBlock T, Set.Ioo p.fst p.snd := by
  ext x; simp only [Set.mem_compl_iff, Set.mem_iUnion]
  exact ⟨exists_archimedeanBlock_of_not_mem_idemSet hT, fun ⟨p, hx⟩ ↦ p.not_mem_idemSet hx.1 hx.2⟩

/-- If there is no idempotent element in the closed interval between $u$ and $v$, then $u$ and $v$
lie in the same open Archimedean block $(a_i, b_i)$. -/
lemma exists_archimedeanBlock_of_no_idem_between {T : TNorm} (hT : IsContinuousTNorm T)
    {u v : I} (h : ∀ p ∈ idemSet T, p ∉ Set.uIcc u v) :
    ∃ B : ArchimedeanBlock T, u ∈ Set.Ioo B.fst B.snd ∧ v ∈ Set.Ioo B.fst B.snd := by
  rcases exists_archimedeanBlock_of_not_mem_idemSet hT
    (fun huIdem ↦ h u huIdem Set.left_mem_uIcc) with ⟨B, huB⟩
  refine ⟨B, huB, ?_⟩
  rcases le_total u v with huv | hvu
  · refine ⟨huB.1.trans_le huv, lt_of_not_ge fun hBv ↦ ?_⟩
    exact h B.snd B.snd_mem_idemSet (Set.uIcc_of_le huv ▸ ⟨huB.2.le, hBv⟩)
  · refine ⟨lt_of_not_ge fun hvB ↦ ?_, hvu.trans_lt huB.2⟩
    exact h B.fst B.fst_mem_idemSet (Set.uIcc_of_ge hvu ▸ ⟨hvB, huB.1.le⟩)

/-- Off-block evaluation formula: whenever $(x, y) \notin \bigcup_i (a_i, b_i)^2$, one has
$T(x, y) = \min(x, y)$. -/
theorem apply_eq_min_of_not_mem_iUnion_archimedeanBlock {T : TNorm} (hT : IsContinuousTNorm T)
    {x y : I}
    (hxy : (x, y) ∉ ⋃ p : ArchimedeanBlock T, Set.Ioo p.fst p.snd ×ˢ Set.Ioo p.fst p.snd) :
    T x y = min x y := by
  by_cases hidem : ∃ p ∈ idemSet T, p ∈ Set.uIcc x y
  · rcases hidem with ⟨p, hp, hp_mem⟩; exact apply_eq_min_of_mem_idemSet_uIcc hT hp hp_mem
  · push Not at hidem
    rcases exists_archimedeanBlock_of_no_idem_between hT hidem with ⟨B, hxB, hyB⟩
    exfalso; exact hxy (Set.mem_iUnion.mpr ⟨B, hxB, hyB⟩)

private def powT (T : TNorm) (b x : I) : ℕ → I
  | 0 => b
  | n + 1 => T x (powT T b x n)

@[simp] private lemma powT_zero (T : TNorm) (b x : I) : powT T b x 0 = b := rfl
@[simp] private lemma powT_succ (T : TNorm) (b x : I) (n : ℕ) :
    powT T b x (n + 1) = T x (powT T b x n) := rfl

private lemma powT_one {T : TNorm} (hT : IsContinuousTNorm T) {b x : I}
    (hb : b ∈ idemSet T) (hxb : x ≤ b) : powT T b x 1 = x := apply_idem_eq_left_of_le hT hb hxb

private lemma powT_two {T : TNorm} (hT : IsContinuousTNorm T) {b x : I}
    (hb : b ∈ idemSet T) (hxb : x ≤ b) : powT T b x 2 = T x x := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, powT_succ, powT_one hT hb hxb]

private lemma powT_mem_Icc {T : TNorm} {a b x : I} (hab : IsArchimedeanBlock T a b)
    (hx : x ∈ Set.Icc a b) : ∀ n : ℕ, powT T b x n ∈ Set.Icc a b
  | 0 => ⟨hab.lt.le, le_rfl⟩
  | n + 1 => mul_mem_Icc_of_idem hab.fst_mem_idemSet hab.snd_mem_idemSet hx (powT_mem_Icc hab hx n)

private lemma powT_le_right {T : TNorm} {b x : I} (hb : b ∈ idemSet T) (hxb : x ≤ b) :
    ∀ n : ℕ, powT T b x n ≤ b
  | 0 => le_rfl
  | n + 1 => (T.mono hxb (powT_le_right hb hxb n)).trans_eq hb

private lemma powT_add {T : TNorm} (hT : IsContinuousTNorm T) {b x : I}
    (hb : b ∈ idemSet T) (hxb : x ≤ b) (m n : ℕ) :
    powT T b x (m + n) = T (powT T b x m) (powT T b x n) := by
  induction m with
  | zero =>
    simp only [Nat.zero_add, powT_zero]
    exact (apply_idem_eq_right_of_le hT hb (powT_le_right hb hxb n)).symm
  | succ m ih => rw [Nat.succ_add, powT_succ, ih, powT_succ, T.assoc]

private lemma powT_mul {T : TNorm} (hT : IsContinuousTNorm T) {b x : I}
    (hb : b ∈ idemSet T) (hxb : x ≤ b) (m n : ℕ) :
    powT T b x (m * n) = powT T b (powT T b x m) n := by
  induction n with
  | zero => simp only [Nat.mul_zero, powT_zero]
  | succ n ih => rw [Nat.mul_succ, add_comm, powT_add hT hb hxb, ih, powT_succ]

private lemma powT_mul_distrib {T : TNorm} {b x y : I} (hb : b ∈ idemSet T) :
    ∀ n : ℕ, powT T b (T x y) n = T (powT T b x n) (powT T b y n)
  | 0 => hb.symm
  | n + 1 => by
    rw [powT_succ, powT_mul_distrib hb n, powT_succ, powT_succ,
      T.assoc, ← T.assoc y, T.comm y (powT T b x n), T.assoc, ← T.assoc]

private lemma powT_antitone (T : TNorm) (b x : I) : Antitone (powT T b x) :=
  antitone_nat_of_succ_le fun n ↦ T.le_right x (powT T b x n)

private lemma continuous_powT {T : TNorm} (hT : IsContinuousTNorm T) (b : I) :
    ∀ n : ℕ, Continuous (fun x : I ↦ powT T b x n)
  | 0 => continuous_const
  | n + 1 => hT.comp (continuous_id.prodMk (continuous_powT hT b n))

private lemma tendsto_powT_atTop {T : TNorm} (hT : IsContinuousTNorm T) {a b w : I}
    (hab : IsArchimedeanBlock T a b) (hw : w ∈ Set.Ico a b) :
    Filter.Tendsto (powT T b w) Filter.atTop (nhds a) := by
  have htend : Filter.Tendsto (powT T b w) Filter.atTop (nhds (⨅ n, powT T b w n)) :=
    tendsto_atTop_ciInf (powT_antitone T b w) (OrderBot.bddBelow _)
  set L : I := ⨅ n, powT T b w n
  have haL : a ≤ L := le_iInf fun n ↦ (powT_mem_Icc hab ⟨hw.1, hw.2.le⟩ n).1
  have hLb : L < b :=
    (iInf_le (powT T b w) 1).trans_lt ((powT_one hT hab.snd_mem_idemSet hw.2.le).trans_lt hw.2)
  have h2n : Filter.Tendsto (fun n : ℕ ↦ 2 * n) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.mul_le_mul_left 2 h)
      fun n ↦ ⟨n, by omega⟩
  have hsq₁ := hT.continuous_diag.continuousAt.tendsto.comp htend
  have hsq₂ : Filter.Tendsto (fun n ↦ T (powT T b w n) (powT T b w n)) Filter.atTop (nhds L) :=
    (htend.comp h2n).congr fun n ↦ by
      dsimp only [Function.comp_apply]; rw [two_mul, powT_add hT hab.snd_mem_idemSet hw.2.le]
  have hL_idem : L ∈ idemSet T := tendsto_nhds_unique hsq₁ hsq₂
  have hLa : L = a := by
    rcases eq_or_lt_of_le haL with rfl | hlt
    · rfl
    · exfalso; exact hab.not_mem_idemSet hlt hLb hL_idem
  simpa only [hLa] using htend

private lemma exists_mul_eq_on_block {T : TNorm} (hT : IsContinuousTNorm T) {a b x x' : I}
    (hab : IsArchimedeanBlock T a b) (hx : a ≤ x) (hxx' : x ≤ x') (hx' : x' ≤ b) :
    ∃ w ∈ Set.Icc a b, T x' w = x := by
  have hga : T x' a = a := by
    rw [T.comm]
    exact apply_eq_left_of_mem_idemSet_between hT hab.fst_mem_idemSet le_rfl (hx.trans hxx')
  have hgb : T x' b = x' := apply_idem_eq_left_of_le hT hab.snd_mem_idemSet hx'
  have hmem : x ∈ Set.Icc (T x' a) (T x' b) := by rw [hga, hgb]; exact ⟨hx, hxx'⟩
  exact intermediate_value_Icc hab.lt.le (hT.continuous_right x').continuousOn hmem

private lemma eq_left_of_mul_eq_on_block {T : TNorm} (hT : IsContinuousTNorm T) {a b x x' y : I}
    (hab : IsArchimedeanBlock T a b) (hx : x ∈ Set.Icc a b) (hx' : x' ∈ Set.Icc a b)
    (hy : y ∈ Set.Icc a b) (hlt : x < x') (heq : T x y = T x' y) : T x' y = a := by
  rcases exists_mul_eq_on_block hT hab hx.1 hlt.le hx'.2 with ⟨w, hw, hwx⟩
  have hwb : w < b := lt_of_le_of_ne hw.2 fun hwb_eq ↦ by
    rw [hwb_eq, apply_idem_eq_left_of_le hT hab.snd_mem_idemSet hx'.2] at hwx
    exact hlt.ne hwx.symm
  have hstep : T (T x' y) w = T x' y :=
    calc
      T (T x' y) w = T (T y x') w := by rw [T.comm x' y]
      _ = T y (T x' w) := T.assoc y x' w
      _ = T y x := by rw [hwx]
      _ = T x y := T.comm y x
      _ = T x' y := heq
  have hxy_mem := mul_mem_Icc_of_idem hab.fst_mem_idemSet hab.snd_mem_idemSet hx' hy
  have hiter : ∀ n : ℕ, T (T x' y) (powT T b w n) = T x' y := by
    intro n; induction n with
    | zero => exact apply_idem_eq_left_of_le hT hab.snd_mem_idemSet hxy_mem.2
    | succ n ih => rw [powT_succ, ← T.assoc, hstep, ih]
  have ht₁ := (hT.continuous_right (T x' y)).continuousAt.tendsto.comp
    (tendsto_powT_atTop hT hab ⟨hw.1, hwb⟩)
  have ht₂ : Filter.Tendsto (fun n ↦ T (T x' y) (powT T b w n)) Filter.atTop (nhds (T x' y)) := by
    simpa only [hiter] using tendsto_const_nhds
  have hTa : T (T x' y) a = a := by
    rw [T.comm]; exact apply_eq_left_of_mem_idemSet_between hT hab.fst_mem_idemSet le_rfl hxy_mem.1
  exact (tendsto_nhds_unique ht₁ ht₂).symm.trans hTa

private lemma lt_mul_of_lt_of_gt_left {T : TNorm} (hT : IsContinuousTNorm T) {a b x x' y : I}
    (hab : IsArchimedeanBlock T a b) (hx : x ∈ Set.Icc a b) (hx' : x' ∈ Set.Icc a b)
    (hy : y ∈ Set.Icc a b) (hlt : x < x') (hgt : a < T x' y) : T x y < T x' y :=
  lt_of_le_of_ne (T.mono hlt.le le_rfl) fun heq ↦
    hgt.ne (eq_left_of_mul_eq_on_block hT hab hx hx' hy hlt heq).symm

private lemma strictMonoOn_diag_of_gt_above {T : TNorm} (hT : IsContinuousTNorm T) {a b c : I}
    (hab : IsArchimedeanBlock T a b) (hac : a ≤ c)
    (hgt : ∀ z ∈ Set.Icc a b, c < z → a < T z z) :
    StrictMonoOn (fun z : I ↦ T z z) (Set.Icc c b) := by
  intro z₁ hz₁ z₂ hz₂ hlt
  have hz₁_ab : z₁ ∈ Set.Icc a b := ⟨hac.trans hz₁.1, hz₁.2⟩
  have hz₂_ab : z₂ ∈ Set.Icc a b := ⟨hac.trans hz₂.1, hz₂.2⟩
  have hlt_mul := lt_mul_of_lt_of_gt_left hT hab hz₁_ab hz₂_ab hz₂_ab hlt
    (hgt z₂ hz₂_ab (hz₁.1.trans_lt hlt))
  exact (T.mono hlt.le le_rfl).trans_lt (by dsimp only; rwa [T.comm z₂ z₁])

private lemma exists_sqrt_in_Ioo {T : TNorm} (hT : IsContinuousTNorm T) {a b c : I}
    (hab : IsArchimedeanBlock T a b) (hcb : c < b) (hcc : T c c = a) {y : I}
    (hy : y ∈ Set.Ioo a b) : ∃ z ∈ Set.Ioo c b, T z z = y := by
  have hmem : y ∈ Set.Icc (T c c) (T b b) := by
    rw [hcc, hab.snd_mem_idemSet]; exact ⟨hy.1.le, hy.2.le⟩
  rcases intermediate_value_Icc hcb.le hT.continuous_diag.continuousOn hmem with ⟨z, hz, hzy⟩
  dsimp only at hzy
  refine ⟨z, ⟨lt_of_le_of_ne hz.1 fun h ↦ ?_, lt_of_le_of_ne hz.2 fun h ↦ ?_⟩, hzy⟩
  · subst h; rw [hcc] at hzy; exact hy.1.ne hzy
  · subst h; rw [hab.snd_mem_idemSet] at hzy; exact hy.2.ne hzy.symm

private lemma tendsto_monotone_sqrt_chain {T : TNorm} (hT : IsContinuousTNorm T) {a b : I}
    (hab : IsArchimedeanBlock T a b) {r : ℕ → I} (hmono : Monotone r)
    (hgt_a : ∃ k₀, a < r k₀) (hle_b : ∀ m, r m ≤ b)
    (hsq : ∃ d, ∀ m, T (r (m + d + 1)) (r (m + d + 1)) = r (m + d)) :
    Filter.Tendsto r Filter.atTop (nhds b) := by
  have ht : Filter.Tendsto r Filter.atTop (nhds (⨆ m, r m)) :=
    tendsto_atTop_ciSup hmono (OrderTop.bddAbove _)
  set M : I := ⨆ m, r m
  rcases hgt_a with ⟨k₀, hk₀⟩
  have haM : a < M := hk₀.trans_le (le_ciSup (f := r) (OrderTop.bddAbove _) k₀)
  have hMb : M ≤ b := ciSup_le hle_b
  rcases hsq with ⟨d, hd⟩
  have ht₁ := ht.comp (Filter.tendsto_add_atTop_nat d)
  have ht₂ := ht.comp (Filter.tendsto_add_atTop_nat (d + 1))
  have hsqM := hT.continuous_diag.continuousAt.tendsto.comp ht₂
  have hM_idem : M ∈ idemSet T := tendsto_nhds_unique hsqM (ht₁.congr fun m ↦ (hd m).symm)
  have hMb_eq : M = b := by
    rcases eq_or_lt_of_le hMb with rfl | hlt
    · rfl
    · exfalso; exact hab.not_mem_idemSet haM hlt hM_idem
  simpa only [hMb_eq] using ht

private noncomputable def dyadicVal (m k : ℕ) : ℝ := (k : ℝ) / (2 : ℝ) ^ m

private lemma dyadicVal_nonneg (m k : ℕ) : 0 ≤ dyadicVal m k :=
  div_nonneg (Nat.cast_nonneg k) (pow_nonneg (by norm_num) m)

private lemma dyadicVal_le_iff {m₁ k₁ m₂ k₂ : ℕ} :
    dyadicVal m₁ k₁ ≤ dyadicVal m₂ k₂ ↔ 2 ^ m₂ * k₁ ≤ 2 ^ m₁ * k₂ := by
  have hp₁ : (0 : ℝ) < (2 : ℝ) ^ m₁ := pow_pos (by norm_num) m₁
  have hp₂ : (0 : ℝ) < (2 : ℝ) ^ m₂ := pow_pos (by norm_num) m₂
  rw [dyadicVal, dyadicVal, div_le_div_iff₀ hp₁ hp₂]
  norm_cast; rw [mul_comm k₁, mul_comm (2 ^ m₁)]

private lemma dyadicVal_lt_iff {m₁ k₁ m₂ k₂ : ℕ} :
    dyadicVal m₁ k₁ < dyadicVal m₂ k₂ ↔ 2 ^ m₂ * k₁ < 2 ^ m₁ * k₂ := by
  rw [← not_le, dyadicVal_le_iff, not_le]

private lemma dyadicVal_add (m₁ k₁ m₂ k₂ : ℕ) :
    dyadicVal m₁ k₁ + dyadicVal m₂ k₂ = dyadicVal (m₁ + m₂) (2 ^ m₂ * k₁ + 2 ^ m₁ * k₂) := by
  have hp₁ : ((2 : ℝ) ^ m₁) ≠ 0 := pow_ne_zero m₁ (by norm_num)
  have hp₂ : ((2 : ℝ) ^ m₂) ≠ 0 := pow_ne_zero m₂ (by norm_num)
  simp only [dyadicVal, pow_add, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

private lemma exists_dyadic_pair_between {u₁ u₂ : ℝ} (hu₁ : 0 ≤ u₁) (hlt : u₁ < u₂) :
    ∃ N k : ℕ, u₁ < dyadicVal N k ∧ dyadicVal N (k + 1) < u₂ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / (u₂ - u₁))
  have h2N : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self
  have hpos : 0 < u₂ - u₁ := sub_pos.mpr hlt
  have hpN : (0 : ℝ) < (2 : ℝ) ^ N := pow_pos (by norm_num) N
  have hN' : 2 < (N : ℝ) * (u₂ - u₁) := (div_lt_iff₀ hpos).mp hN
  have hgap : 2 < (u₂ - u₁) * (2 : ℝ) ^ N := by nlinarith
  let k : ℕ := ⌊u₁ * (2 : ℝ) ^ N⌋₊ + 1
  refine ⟨N, k, ?_, ?_⟩
  · rw [dyadicVal, lt_div_iff₀ hpN]
    simpa only [k, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (u₁ * (2 : ℝ) ^ N)
  · rw [dyadicVal, div_lt_iff₀ hpN]
    have hfl := Nat.floor_le (mul_nonneg hu₁ hpN.le)
    have hkcast : ((k + 1 : ℕ) : ℝ) = (⌊u₁ * (2 : ℝ) ^ N⌋₊ : ℝ) + 2 := by push_cast [k]; ring
    linarith

private structure DyadicRootSystem (T : TNorm) (a b : I) where
  r : ℕ → I
  mem_Icc : ∀ m, r m ∈ Set.Icc a b
  lt_right : ∀ m, r m < b
  tendsto_b : Filter.Tendsto r Filter.atTop (nhds b)
  pow_compat : ∀ m k, powT T b (r (m + 1)) (2 * k) = powT T b (r m) k

private lemma DyadicRootSystem.pow_compat_add {T : TNorm} {a b : I}
    (sys : DyadicRootSystem T a b) (m d k : ℕ) :
    powT T b (sys.r (m + d)) (2 ^ d * k) = powT T b (sys.r m) k := by
  induction d generalizing k with
  | zero => simp only [Nat.add_zero, pow_zero, one_mul]
  | succ d ih => rw [Nat.add_succ, pow_succ', mul_assoc, sys.pow_compat (m + d) (2 ^ d * k), ih]

private lemma DyadicRootSystem.grid_antitone {T : TNorm} {a b : I}
    (sys : DyadicRootSystem T a b) {m₁ k₁ m₂ k₂ : ℕ}
    (hle : dyadicVal m₁ k₁ ≤ dyadicVal m₂ k₂) :
    powT T b (sys.r m₂) k₂ ≤ powT T b (sys.r m₁) k₁ := by
  rw [← sys.pow_compat_add m₁ m₂ k₁, ← sys.pow_compat_add m₂ m₁ k₂, Nat.add_comm m₂ m₁]
  exact powT_antitone T b (sys.r (m₁ + m₂)) (dyadicVal_le_iff.mp hle)

private lemma DyadicRootSystem.dense_in_block {T : TNorm} (hT : IsContinuousTNorm T)
    {a b : I} (hab : IsArchimedeanBlock T a b) (sys : DyadicRootSystem T a b)
    {u v : I} (hu : a ≤ u) (huv : u < v) (hv : v ≤ b) :
    ∃ m k : ℕ, u < powT T b (sys.r m) k ∧ powT T b (sys.r m) k < v := by
  let ε : ℝ := ((v : ℝ) - (u : ℝ)) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr huv)
  let x : I := ⟨((u : ℝ) + (v : ℝ)) / 2, by linarith [u.2.1, v.2.1], by linarith [u.2.2, v.2.2]⟩
  have hax : a < x := Subtype.coe_lt_coe.mp (by
    have : (a : ℝ) ≤ u := hu; have : (u : ℝ) < v := huv; dsimp [x]; linarith)
  have hxv : x < v := Subtype.coe_lt_coe.mp (by
    have : (u : ℝ) < v := huv; dsimp [x]; linarith)
  rcases Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hT) ε hε
    with ⟨δ, hδ, hball⟩
  rcases (Metric.tendsto_atTop.mp sys.tendsto_b) δ hδ with ⟨m, hm⟩
  have hconv := tendsto_powT_atTop hT hab ⟨(sys.mem_Icc m).1, sys.lt_right m⟩
  have hex : ∃ k : ℕ, powT T b (sys.r m) k < x := by
    rcases (Metric.tendsto_atTop.mp hconv) ((x : ℝ) - (a : ℝ)) (sub_pos.mpr hax) with ⟨K, hK⟩
    have hdK := hK K le_rfl
    have hge_a : (a : ℝ) ≤ powT T b (sys.r m) K := (powT_mem_Icc hab (sys.mem_Icc m) K).1
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge_a)] at hdK
    exact ⟨K, Subtype.coe_lt_coe.mp (by linarith)⟩
  classical
  let k : ℕ := Nat.find hex
  have hk_lt : powT T b (sys.r m) k < x := Nat.find_spec hex
  have hk_ne : k ≠ 0 := fun hk0 ↦ by
    have hb_lt : b < x := by simpa only [hk0, powT_zero] using hk_lt
    exact (hxv.trans_le hv).not_gt hb_lt
  obtain ⟨j, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
  have hj_lt : j < k := by omega
  have hj_ge : x ≤ powT T b (sys.r m) j := not_lt.mp (Nat.find_min hex hj_lt)
  let y : I := powT T b (sys.r m) j
  have hy_mem : y ∈ Set.Icc a b := powT_mem_Icc hab (sys.mem_Icc m) j
  have hp_dist : dist ((sys.r m, y) : I × I) (b, y) < δ := by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hm m le_rfl
  have hstep_dist : dist (T (sys.r m) y) y < ε := by
    simpa only [apply_idem_eq_right_of_le hT hab.snd_mem_idemSet hy_mem.2] using hball hp_dist
  have hle_y : (T (sys.r m) y : ℝ) ≤ y := T.le_right (sys.r m) y
  rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle_y)]
    at hstep_dist
  have hgt_u : u < powT T b (sys.r m) (j + 1) := by
    rw [powT_succ]; refine Subtype.coe_lt_coe.mp ?_
    have hxy_coe : (x : ℝ) ≤ y := hj_ge
    dsimp [x, ε] at hxy_coe hstep_dist; linarith
  have hlt_v : powT T b (sys.r m) (j + 1) < v := by
    have hk_eq' : j + 1 = k := hk_eq.symm
    rw [hk_eq']; exact hk_lt.trans hxv
  exact ⟨m, j + 1, hgt_u, hlt_v⟩

private noncomputable def dyadicExt {T : TNorm} {a b : I} (sys : DyadicRootSystem T a b)
    (u : ℝ) : I := sInf {z : I | ∃ m k : ℕ, dyadicVal m k ≤ u ∧ z = powT T b (sys.r m) k}

private lemma dyadicExt_mem_Icc {T : TNorm} {a b : I} (hab : IsArchimedeanBlock T a b)
    (sys : DyadicRootSystem T a b) {u : ℝ} (hu : 0 ≤ u) : dyadicExt sys u ∈ Set.Icc a b := by
  refine ⟨le_sInf ?_, sInf_le ?_⟩
  · rintro z ⟨m, k, -, rfl⟩; exact (powT_mem_Icc hab (sys.mem_Icc m) k).1
  · exact ⟨0, 0, by simp [dyadicVal, hu], rfl⟩

private lemma dyadicExt_dyadicVal {T : TNorm} {a b : I} (sys : DyadicRootSystem T a b)
    (m₀ k₀ : ℕ) : dyadicExt sys (dyadicVal m₀ k₀) = powT T b (sys.r m₀) k₀ := by
  refine le_antisymm (sInf_le ⟨m₀, k₀, le_rfl, rfl⟩) (le_sInf ?_)
  rintro _ ⟨_, _, hle, rfl⟩; exact sys.grid_antitone hle

private lemma dyadicExt_zero {T : TNorm} {a b : I} (sys : DyadicRootSystem T a b) :
    dyadicExt sys 0 = b := by
  have h0 : (0 : ℝ) = dyadicVal 0 0 := by simp [dyadicVal]
  rw [h0, dyadicExt_dyadicVal, powT_zero]

private lemma dyadicExt_antitone {T : TNorm} {a b : I} (sys : DyadicRootSystem T a b) :
    Antitone (dyadicExt sys) :=
  fun _ _ h₁₂ ↦ sInf_le_sInf fun _ ⟨m, k, hle, hz⟩ ↦ ⟨m, k, hle.trans h₁₂, hz⟩

private lemma continuousOn_dyadicExt {T : TNorm} (hT : IsContinuousTNorm T) {a b : I}
    (hab : IsArchimedeanBlock T a b) (sys : DyadicRootSystem T a b) :
    ContinuousOn (dyadicExt sys) (Set.Ici 0) := by
  rw [Metric.continuousOn_iff]; intro u₀ hu₀ ε hε
  have hu₀_mem := dyadicExt_mem_Icc hab sys hu₀
  have hlow : ∃ δ₁ > 0, ∀ u ∈ Set.Ici (0 : ℝ), u < u₀ + δ₁ →
      (dyadicExt sys u₀ : ℝ) - ε < (dyadicExt sys u : ℝ) := by
    by_cases hcmp : (dyadicExt sys u₀ : ℝ) - ε < a
    · exact ⟨1, zero_lt_one, fun u hu _ ↦ hcmp.trans_le (dyadicExt_mem_Icc hab sys hu).1⟩
    · push Not at hcmp
      let low : I := ⟨(dyadicExt sys u₀ : ℝ) - ε, a.2.1.trans hcmp,
        by linarith [(dyadicExt sys u₀).2.2]⟩
      have hlt : low < dyadicExt sys u₀ := Subtype.coe_lt_coe.mp (by dsimp [low]; linarith)
      rcases sys.dense_in_block hT hab hcmp hlt hu₀_mem.2 with ⟨m, k, hgt, hlt'⟩
      rw [← dyadicExt_dyadicVal sys m k] at hgt hlt'
      have hu_lt : u₀ < dyadicVal m k := by
        by_contra hnot; exact hlt'.not_ge (dyadicExt_antitone sys (not_lt.mp hnot))
      exact ⟨dyadicVal m k - u₀, sub_pos.mpr hu_lt, fun u _ hu_ub ↦
        (Subtype.coe_lt_coe.mpr hgt).trans_le (dyadicExt_antitone sys (by linarith))⟩
  have hhigh : ∃ δ₂ > 0, ∀ u ∈ Set.Ici (0 : ℝ), u₀ - δ₂ < u →
      (dyadicExt sys u : ℝ) < (dyadicExt sys u₀ : ℝ) + ε := by
    by_cases hcmp : (b : ℝ) < (dyadicExt sys u₀ : ℝ) + ε
    · exact ⟨1, zero_lt_one, fun u hu _ ↦
        (Subtype.coe_le_coe.mpr (dyadicExt_mem_Icc hab sys hu).2).trans_lt hcmp⟩
    · push Not at hcmp
      let high : I := ⟨(dyadicExt sys u₀ : ℝ) + ε, by linarith [(dyadicExt sys u₀).2.1],
        hcmp.trans b.2.2⟩
      have hlt : dyadicExt sys u₀ < high := Subtype.coe_lt_coe.mp (by dsimp [high]; linarith)
      rcases sys.dense_in_block hT hab hu₀_mem.1 hlt hcmp with ⟨m, k, hgt, hlt'⟩
      rw [← dyadicExt_dyadicVal sys m k] at hgt hlt'
      have hq_lt : dyadicVal m k < u₀ := by
        by_contra hnot; exact hgt.not_ge (dyadicExt_antitone sys (not_lt.mp hnot))
      exact ⟨u₀ - dyadicVal m k, sub_pos.mpr hq_lt, fun u _ hu_lb ↦
        (Subtype.coe_le_coe.mpr (dyadicExt_antitone sys (by linarith))).trans_lt hlt'⟩
  rcases hlow with ⟨δ₁, hδ₁, h₁⟩; rcases hhigh with ⟨δ₂, hδ₂, h₂⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun u hu hdist ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hdist; rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
  exact ⟨by linarith [h₁ u hu (by linarith [min_le_left δ₁ δ₂])],
    by linarith [h₂ u hu (by linarith [min_le_right δ₁ δ₂])]⟩

private lemma dyadicExt_add {T : TNorm} (hT : IsContinuousTNorm T) {a b : I}
    (hab : IsArchimedeanBlock T a b) (sys : DyadicRootSystem T a b)
    {u₁ u₂ : ℝ} (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) :
    dyadicExt sys (u₁ + u₂) = T (dyadicExt sys u₁) (dyadicExt sys u₂) := by
  have hgrid (m₁ k₁ m₂ k₂ : ℕ) :
      dyadicExt sys (dyadicVal m₁ k₁ + dyadicVal m₂ k₂) =
        T (dyadicExt sys (dyadicVal m₁ k₁)) (dyadicExt sys (dyadicVal m₂ k₂)) := by
    rw [dyadicVal_add, dyadicExt_dyadicVal, dyadicExt_dyadicVal, dyadicExt_dyadicVal,
      ← sys.pow_compat_add m₁ m₂ k₁, ← sys.pow_compat_add m₂ m₁ k₂, Nat.add_comm m₂ m₁]
    exact powT_add hT hab.snd_mem_idemSet (sys.lt_right (m₁ + m₂)).le _ _
  have happrox : ∀ {u : ℝ}, 0 ≤ u →
      Filter.Tendsto (fun n : ℕ ↦ dyadicVal n ⌊u * (2 : ℝ) ^ n⌋₊) Filter.atTop (nhds u) := by
    intro u hu; rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hpn : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
    have hfl_le : dyadicVal n ⌊u * (2 : ℝ) ^ n⌋₊ ≤ u :=
      (div_le_iff₀ hpn).mpr (Nat.floor_le (mul_nonneg hu hpn.le))
    have hfl_gt : u - 1 / (2 : ℝ) ^ n < dyadicVal n ⌊u * (2 : ℝ) ^ n⌋₊ := by
      rw [dyadicVal, lt_div_iff₀ hpn, sub_mul, div_mul_cancel₀ 1 hpn.ne']
      linarith [Nat.lt_floor_add_one (u * (2 : ℝ) ^ n)]
    have h2n : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlt2 : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
    have hN_mul : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
    have hpow_mul : 1 < (2 : ℝ) ^ n * ε := by nlinarith
    have hbound : 1 / (2 : ℝ) ^ n < ε := (div_lt_iff₀ hpn).mpr (by linarith)
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hfl_le)]; linarith
  have hcont := continuousOn_dyadicExt hT hab sys
  have ht₁ := (hcont.continuousWithinAt hu₁).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (happrox hu₁)
      (Filter.Eventually.of_forall fun n ↦ dyadicVal_nonneg n _))
  have ht₂ := (hcont.continuousWithinAt hu₂).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (happrox hu₂)
      (Filter.Eventually.of_forall fun n ↦ dyadicVal_nonneg n _))
  have ht₁₂ := (hcont.continuousWithinAt (add_nonneg hu₁ hu₂)).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ((happrox hu₁).add (happrox hu₂))
      (Filter.Eventually.of_forall fun n ↦ add_nonneg (dyadicVal_nonneg n _)
        (dyadicVal_nonneg n _)))
  have hrhs : Filter.Tendsto (fun n ↦ dyadicExt sys (dyadicVal n ⌊u₁ * (2 : ℝ) ^ n⌋₊ +
        dyadicVal n ⌊u₂ * (2 : ℝ) ^ n⌋₊)) Filter.atTop
      (nhds (T (dyadicExt sys u₁) (dyadicExt sys u₂))) :=
    (hT.continuousAt.tendsto.comp (ht₁.prodMk_nhds ht₂)).congr fun n ↦ (hgrid n _ n _).symm
  exact tendsto_nhds_unique ht₁₂ hrhs

private lemma exists_product_iso_of_strict {T : TNorm} (hT : IsContinuousTNorm T) {a b : I}
    (hab : IsArchimedeanBlock T a b) (hstrict : ∀ x ∈ Set.Ioo a b, a < T x x) :
    ∃ φ : I ≃o Set.Icc a b, ∀ x y : I, (φ (TNorm.product x y) : I) = T (φ x) (φ y) := by
  have hpos_mul : ∀ x y : I, x ∈ Set.Ioc a b → y ∈ Set.Ioc a b → a < T x y := by
    intro x y hx hy
    rcases eq_or_lt_of_le ((min_le_left x y).trans hx.2) with hmb | hmb
    · have hxb : x = b := le_antisymm hx.2 (hmb ▸ min_le_left x y)
      have hyb : y = b := le_antisymm hy.2 (hmb ▸ min_le_right x y)
      rw [hxb, hyb, hab.snd_mem_idemSet]; exact hab.lt
    · exact (hstrict (min x y) ⟨lt_min hx.1 hy.1, hmb⟩).trans_le
        (T.mono (min_le_left x y) (min_le_right x y))
  classical
  let e : I := ⟨((a : ℝ) + (b : ℝ)) / 2, by linarith [a.2.1, b.2.1], by linarith [a.2.2, b.2.2]⟩
  have he : e ∈ Set.Ioo a b := by
    have : (a : ℝ) < b := hab.lt
    exact ⟨Subtype.coe_lt_coe.mp (by dsimp [e]; linarith),
      Subtype.coe_lt_coe.mp (by dsimp [e]; linarith)⟩
  have hex_sq (y : I) (hy : y ∈ Set.Ioo a b) :=
    exists_sqrt_in_Ioo hT hab hab.lt hab.fst_mem_idemSet hy
  let rAux : ℕ → {z : I // z ∈ Set.Ioo a b} :=
    Nat.rec ⟨e, he⟩ fun _ prev ↦
      ⟨Classical.choose (hex_sq prev.1 prev.2), (Classical.choose_spec (hex_sq prev.1 prev.2)).1⟩
  let r : ℕ → I := fun m ↦ (rAux m).1
  have hr_mem : ∀ m, r m ∈ Set.Ioo a b := fun m ↦ (rAux m).2
  have hr_sq : ∀ m, T (r (m + 1)) (r (m + 1)) = r m :=
    fun m ↦ (Classical.choose_spec (hex_sq (rAux m).1 (rAux m).2)).2
  have hr_mono : Monotone r :=
    monotone_nat_of_le_succ fun m ↦ (hr_sq m).symm.trans_le (T.le_left _ _)
  let sys : DyadicRootSystem T a b := {
    r := r
    mem_Icc := fun m ↦ ⟨(hr_mem m).1.le, (hr_mem m).2.le⟩
    lt_right := fun m ↦ (hr_mem m).2
    tendsto_b := tendsto_monotone_sqrt_chain hT hab hr_mono ⟨0, he.1⟩
      (fun m ↦ (hr_mem m).2.le) ⟨0, fun m ↦ by simpa only [Nat.add_zero] using hr_sq m⟩
    pow_compat := fun m k ↦ by
      rw [powT_mul hT hab.snd_mem_idemSet (hr_mem (m + 1)).2.le 2 k,
        powT_two hT hab.snd_mem_idemSet (hr_mem (m + 1)).2.le, hr_sq m]
  }
  have hpow_gt_a : ∀ m k : ℕ, a < powT T b (sys.r m) k := by
    intro m k; induction k with
    | zero => exact hab.lt
    | succ k ih =>
      rw [powT_succ]
      exact hpos_mul (sys.r m) (powT T b (sys.r m) k) ⟨(hr_mem m).1, (hr_mem m).2.le⟩
        ⟨ih, powT_le_right hab.snd_mem_idemSet (hr_mem m).2.le k⟩
  have hpow_strictAnti (m : ℕ) : StrictAnti (powT T b (sys.r m)) :=
    strictAnti_nat_of_succ_lt fun k ↦ by
      have hbk := apply_idem_eq_right_of_le hT hab.snd_mem_idemSet
        (powT_le_right hab.snd_mem_idemSet (hr_mem m).2.le k)
      have hlt := lt_mul_of_lt_of_gt_left hT hab (sys.mem_Icc m) ⟨hab.lt.le, le_rfl⟩
        (powT_mem_Icc hab (sys.mem_Icc m) k) (hr_mem m).2 ((hpow_gt_a m k).trans_eq hbk.symm)
      rwa [hbk] at hlt
  have hpsi_strict : StrictAntiOn (dyadicExt sys) (Set.Ici 0) := by
    intro u₁ hu₁ u₂ _ hlt
    obtain ⟨N, k, hk₁, hk₂⟩ := exists_dyadic_pair_between hu₁ hlt
    have h₁ : powT T b (sys.r N) k ≤ dyadicExt sys u₁ :=
      (dyadicExt_dyadicVal sys N k).symm.trans_le (dyadicExt_antitone sys hk₁.le)
    have h₂ : dyadicExt sys u₂ ≤ powT T b (sys.r N) (k + 1) :=
      (dyadicExt_antitone sys hk₂.le).trans_eq (dyadicExt_dyadicVal sys N (k + 1))
    exact h₂.trans_lt ((hpow_strictAnti N (Nat.lt_succ_self k)).trans_le h₁)
  have hpsi_gt_a {u : ℝ} (hu : 0 ≤ u) : a < dyadicExt sys u := by
    obtain ⟨K, hK⟩ := exists_nat_gt u
    have hKu : u < dyadicVal 0 K := by simp [dyadicVal, hK]
    exact (hpow_gt_a 0 K).trans_le
      ((dyadicExt_dyadicVal sys 0 K).symm.trans_le (dyadicExt_antitone sys hKu.le))
  let φFun : I → Set.Icc a b := fun t ↦
    if t = 0 then ⟨a, le_rfl, hab.lt.le⟩
    else ⟨dyadicExt sys (-Real.log t),
      dyadicExt_mem_Icc hab sys (neg_nonneg.mpr (Real.log_nonpos t.2.1 t.2.2))⟩
  have hφ_zero : (φFun 0 : I) = a := by simp only [φFun, ↓reduceIte]
  have hφ_ne {t : I} (ht : t ≠ 0) : (φFun t : I) = dyadicExt sys (-Real.log t) := by
    dsimp only [φFun]; split_ifs with h
    · exfalso; exact ht h
    · rfl
  have hφ_strict : StrictMono φFun := by
    intro t₁ t₂ hlt
    change (φFun t₁ : I) < (φFun t₂ : I)
    by_cases h₁ : t₁ = 0
    · have h₂ : t₂ ≠ 0 := (h₁ ▸ hlt).ne'
      rw [h₁, hφ_zero, hφ_ne h₂]
      exact hpsi_gt_a (neg_nonneg.mpr (Real.log_nonpos t₂.2.1 t₂.2.2))
    · have ht₁_pos : 0 < (t₁ : ℝ) := lt_of_le_of_ne t₁.2.1 (unitInterval.coe_ne_zero.mpr h₁).symm
      have h₂ : t₂ ≠ 0 := (nonneg'.trans_lt hlt).ne'
      rw [hφ_ne h₁, hφ_ne h₂]
      exact hpsi_strict (neg_nonneg.mpr (Real.log_nonpos t₂.2.1 t₂.2.2))
        (neg_nonneg.mpr (Real.log_nonpos t₁.2.1 t₁.2.2))
        (neg_lt_neg (Real.log_lt_log ht₁_pos hlt))
  have hφ_surj : Function.Surjective φFun := by
    rintro ⟨y, hy⟩
    rcases eq_or_lt_of_le hy.1 with rfl | hay
    · exact ⟨0, Subtype.ext hφ_zero⟩
    · rcases eq_or_lt_of_le hy.2 with rfl | hyb
      · refine ⟨1, Subtype.ext ?_⟩
        rw [hφ_ne one_ne_zero, Set.Icc.coe_one, Real.log_one, neg_zero, dyadicExt_zero]
      · have hconv := tendsto_powT_atTop hT hab ⟨(hr_mem 0).1.le, (hr_mem 0).2⟩
        rcases (Metric.tendsto_atTop.mp hconv) ((y : ℝ) - (a : ℝ)) (sub_pos.mpr hay) with ⟨K, hK⟩
        have hd := hK K le_rfl
        have hge_a : (a : ℝ) ≤ powT T b (sys.r 0) K := (powT_mem_Icc hab (sys.mem_Icc 0) K).1
        rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge_a)] at hd
        have hKy : dyadicExt sys K ≤ y := by
          have hval : dyadicVal 0 K = (K : ℝ) := by simp [dyadicVal]
          rw [← hval, dyadicExt_dyadicVal]; exact Subtype.coe_le_coe.mp (by linarith)
        have hcontK : ContinuousOn (dyadicExt sys) (Set.Icc 0 (K : ℝ)) :=
          (continuousOn_dyadicExt hT hab sys).mono fun _ hu ↦ hu.1
        have hivt : y ∈ Set.Icc (dyadicExt sys K) (dyadicExt sys 0) := by
          rw [dyadicExt_zero]; exact ⟨hKy, hy.2⟩
        rcases intermediate_value_Icc' (Nat.cast_nonneg K) hcontK hivt with ⟨u, hu, huy⟩
        let t : I := ⟨Real.exp (-u), (Real.exp_pos _).le,
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu.1)⟩
        have ht0 : t ≠ 0 := unitInterval.coe_ne_zero.mp (Real.exp_pos (-u)).ne'
        refine ⟨t, Subtype.ext ?_⟩
        rw [hφ_ne ht0]; simp only [t, Real.log_exp, neg_neg, huy]
  refine ⟨hφ_strict.orderIsoOfSurjective φFun hφ_surj, fun x y ↦ ?_⟩
  change (φFun (TNorm.product x y) : I) = T (φFun x) (φFun y)
  by_cases hx : x = 0
  · subst hx; rw [TNorm.product_apply, zero_mul, hφ_zero]
    exact (apply_eq_left_of_mem_idemSet_between hT hab.fst_mem_idemSet le_rfl (φFun y).2.1).symm
  · by_cases hy : y = 0
    · subst hy; rw [TNorm.product_apply, mul_zero, hφ_zero, T.comm]
      exact (apply_eq_left_of_mem_idemSet_between hT hab.fst_mem_idemSet le_rfl (φFun x).2.1).symm
    · have hxy : TNorm.product x y ≠ 0 := mul_ne_zero hx hy
      rw [hφ_ne hxy, hφ_ne hx, hφ_ne hy, TNorm.coe_product,
        Real.log_mul (unitInterval.coe_ne_zero.mpr hx) (unitInterval.coe_ne_zero.mpr hy), neg_add]
      exact dyadicExt_add hT hab sys (neg_nonneg.mpr (Real.log_nonpos x.2.1 x.2.2))
        (neg_nonneg.mpr (Real.log_nonpos y.2.1 y.2.2))

private lemma exists_lukasiewicz_iso_of_nilpotent {T : TNorm} (hT : IsContinuousTNorm T) {a b : I}
    (hab : IsArchimedeanBlock T a b) (hnil : ∃ x₀ ∈ Set.Ioo a b, T x₀ x₀ = a) :
    ∃ φ : I ≃o Set.Icc a b, ∀ x y : I, (φ (TNorm.lukasiewicz x y) : I) = T (φ x) (φ y) := by
  rcases hnil with ⟨x₀, hx₀, hx₀_sq⟩
  let Z : Set I := {z : I | z ∈ Set.Icc a b ∧ T z z = a}
  let c : I := sSup Z
  have hcZ : c ∈ Z := isClosed_sSup_mem_of_nonempty
    (isClosed_Icc.inter (isClosed_eq hT.continuous_diag continuous_const))
    ⟨a, ⟨le_rfl, hab.lt.le⟩, hab.fst_mem_idemSet⟩
  have hc_gt_a : a < c := hx₀.1.trans_le (le_sSup ⟨⟨hx₀.1.le, hx₀.2.le⟩, hx₀_sq⟩)
  have hc_lt_b : c < b := lt_of_le_of_ne hcZ.1.2 fun hcb ↦ by
    have hcc := hcZ.2; rw [hcb, hab.snd_mem_idemSet] at hcc; exact hab.lt.ne hcc.symm
  have hgt_above_c : ∀ z ∈ Set.Icc a b, c < z → a < T z z := fun z hz hcz ↦
    lt_of_le_of_ne (hab.fst_mem_idemSet.symm.trans_le (T.mono hz.1 hz.1))
      fun heq ↦ hcz.not_ge (le_sSup ⟨hz, heq.symm⟩)
  have hsq_strict_cb := strictMonoOn_diag_of_gt_above hT hab hc_gt_a.le hgt_above_c
  have hex_sq_cb (y : I) (hy : y ∈ Set.Ioo a b) := exists_sqrt_in_Ioo hT hab hc_lt_b hcZ.2 hy
  classical
  let rPos : ℕ → {z : I // z ∈ Set.Ioo a b} :=
    Nat.rec ⟨c, hc_gt_a, hc_lt_b⟩ fun _ prev ↦
      let hs := Classical.choose_spec (hex_sq_cb prev.1 prev.2)
      ⟨Classical.choose (hex_sq_cb prev.1 prev.2), hc_gt_a.trans hs.1.1, hs.1.2⟩
  let r : ℕ → I | 0 => a | m + 1 => (rPos m).1
  have hr_pos_sq : ∀ m : ℕ, T (r (m + 2)) (r (m + 2)) = r (m + 1) :=
    fun m ↦ (Classical.choose_spec (hex_sq_cb (rPos m).1 (rPos m).2)).2
  have hr_pos_mem : ∀ m : ℕ, r (m + 1) ∈ Set.Ioo a b := fun m ↦ (rPos m).2
  have hr_mem_Icc : ∀ m : ℕ, r m ∈ Set.Icc a b
    | 0 => ⟨le_rfl, hab.lt.le⟩
    | m + 1 => ⟨(hr_pos_mem m).1.le, (hr_pos_mem m).2.le⟩
  have hr_lt_b : ∀ m : ℕ, r m < b | 0 => hab.lt | m + 1 => (hr_pos_mem m).2
  have hr_mono : Monotone r := monotone_nat_of_le_succ fun
    | 0 => hc_gt_a.le
    | m + 1 => (hr_pos_sq m).symm.trans_le (T.le_left _ _)
  let sys : DyadicRootSystem T a b := {
    r := r
    mem_Icc := hr_mem_Icc
    lt_right := hr_lt_b
    tendsto_b := tendsto_monotone_sqrt_chain hT hab hr_mono ⟨1, hc_gt_a⟩
      (fun m ↦ (hr_mem_Icc m).2) ⟨1, fun m ↦ hr_pos_sq m⟩
    pow_compat := fun m k ↦ by
      cases m with
      | zero =>
        cases k with
        | zero => simp only [Nat.mul_zero, powT_zero]
        | succ k =>
          change powT T b c (2 * (k + 1)) = powT T b a (k + 1)
          rw [Nat.mul_succ, add_comm, powT_add hT hab.snd_mem_idemSet hc_lt_b.le 2 (2 * k),
            powT_two hT hab.snd_mem_idemSet hc_lt_b.le, hcZ.2,
            apply_eq_left_of_mem_idemSet_between hT hab.fst_mem_idemSet le_rfl
              (powT_mem_Icc hab ⟨hc_gt_a.le, hc_lt_b.le⟩ (2 * k)).1,
            powT_succ, apply_eq_left_of_mem_idemSet_between hT hab.fst_mem_idemSet le_rfl
              (powT_mem_Icc hab ⟨le_rfl, hab.lt.le⟩ k).1]
      | succ m =>
        rw [powT_mul hT hab.snd_mem_idemSet (hr_lt_b (m + 2)).le 2 k,
          powT_two hT hab.snd_mem_idemSet (hr_lt_b (m + 2)).le, hr_pos_sq m]
  }
  have hpow_top_eq_a (m : ℕ) : powT T b (sys.r m) (2 ^ m) = a := by
    have h := sys.pow_compat_add 0 m 1
    simp only [Nat.zero_add, mul_one] at h
    exact h.trans (powT_one hT hab.snd_mem_idemSet hab.lt.le)
  have hpow_half_eq_c (m : ℕ) : powT T b (sys.r (m + 1)) (2 ^ m) = c := by
    have h := sys.pow_compat_add 1 m 1
    simp only [Nat.add_comm 1 m, mul_one] at h
    exact h.trans (powT_one hT hab.snd_mem_idemSet hc_lt_b.le)
  have hgt_pow_of_gt_r : ∀ m : ℕ, ∀ z ∈ Set.Icc a b, sys.r (m + 1) < z →
      a < powT T b z (2 ^ (m + 1)) := by
    intro m; induction m with
    | zero =>
      intro z hz hcz
      rw [pow_one, powT_two hT hab.snd_mem_idemSet hz.2]; exact hgt_above_c z hz hcz
    | succ m ih =>
      intro z hz hrz
      have hc_le : c ≤ sys.r (m + 2) := hr_mono (Nat.succ_le_succ (Nat.zero_le (m + 1)))
      have hsq_lt : sys.r (m + 1) < T z z := by
        change r (m + 1) < T z z; rw [← hr_pos_sq m]
        exact hsq_strict_cb ⟨hc_le, (hr_lt_b (m + 2)).le⟩ ⟨hc_le.trans hrz.le, hz.2⟩ hrz
      have hpow := ih (T z z)
        (mul_mem_Icc_of_idem hab.fst_mem_idemSet hab.snd_mem_idemSet hz hz) hsq_lt
      rwa [← powT_two hT hab.snd_mem_idemSet hz.2,
        ← powT_mul hT hab.snd_mem_idemSet hz.2 2 (2 ^ (m + 1)), ← pow_succ'] at hpow
  have hpow_pred_gt_a : ∀ m : ℕ, a < powT T b (sys.r m) (2 ^ m - 1)
    | 0 => hab.lt
    | 1 => by
      change a < powT T b c 1; rw [powT_one hT hab.snd_mem_idemSet hc_lt_b.le]; exact hc_gt_a
    | m + 2 => by
      set n := m + 1
      have hn_pos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      let d : I := powT T b (sys.r (n + 1)) (2 ^ n - 1)
      have hd_mem := powT_mem_Icc hab (sys.mem_Icc (n + 1)) (2 ^ n - 1)
      have hcd_eq : T (sys.r (n + 1)) d = c := by
        have h := hpow_half_eq_c n
        have hexp : 2 ^ n = 1 + (2 ^ n - 1) := by omega
        rw [hexp, powT_add hT hab.snd_mem_idemSet (sys.lt_right (n + 1)).le 1 (2 ^ n - 1),
          powT_one hT hab.snd_mem_idemSet (sys.lt_right (n + 1)).le] at h
        exact h
      have hbd : T b d = d := apply_idem_eq_right_of_le hT hab.snd_mem_idemSet hd_mem.2
      have hcd_lt : c < d := by
        have hlt := lt_mul_of_lt_of_gt_left hT hab (sys.mem_Icc (n + 1)) ⟨hab.lt.le, le_rfl⟩
          hd_mem (sys.lt_right (n + 1))
          ((hc_gt_a.trans_le (hcd_eq ▸ T.le_right _ _)).trans_eq hbd.symm)
        rwa [hcd_eq, hbd] at hlt
      rcases Metric.continuousAt_iff.mp (continuous_powT hT b (2 ^ n)).continuousAt
        ((d : ℝ) - (c : ℝ)) (sub_pos.mpr hcd_lt) with ⟨δ, hδ, hball⟩
      let w : I := ⟨min (b : ℝ) ((sys.r (n + 1) : ℝ) + δ / 2),
        le_min b.2.1 (by linarith [(sys.r (n + 1)).2.1]), min_le_of_left_le b.2.2⟩
      have hw_mem : w ∈ Set.Icc a b := by
        have hra : (a : ℝ) ≤ sys.r (n + 1) := (sys.mem_Icc (n + 1)).1
        have hab' : (a : ℝ) ≤ b := hab.lt.le
        exact ⟨Subtype.coe_le_coe.mp (le_min hab' (by linarith)),
          Subtype.coe_le_coe.mp (min_le_left _ _)⟩
      have hrw_lt : sys.r (n + 1) < w := by
        have hrb : (sys.r (n + 1) : ℝ) < b := sys.lt_right (n + 1)
        exact Subtype.coe_lt_coe.mp (lt_min hrb (by linarith))
      have hw_dist : dist w (sys.r (n + 1)) < δ := by
        have hrw_le : (sys.r (n + 1) : ℝ) ≤ w := hrw_lt.le
        rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hrw_le)]
        have : (w : ℝ) ≤ (sys.r (n + 1) : ℝ) + δ / 2 := min_le_right _ _
        linarith
      have hpow_w_le : powT T b w (2 ^ n) ≤ d := by
        have hd_ball := hball hw_dist
        rw [hpow_half_eq_c n, Subtype.dist_eq, Real.dist_eq] at hd_ball
        exact Subtype.coe_le_coe.mp (by linarith [(abs_lt.mp hd_ball).2])
      let u : I := T (sys.r (n + 1)) w
      have hu_mem := mul_mem_Icc_of_idem hab.fst_mem_idemSet hab.snd_mem_idemSet
        (sys.mem_Icc (n + 1)) hw_mem
      have hru_lt : sys.r n < u := by
        have hsq_rn : T (sys.r (n + 1)) (sys.r (n + 1)) = sys.r n := hr_pos_sq m
        have hgt : a < T w (sys.r (n + 1)) := by
          rw [T.comm]
          exact ((hr_pos_mem m).1.trans_eq hsq_rn.symm).trans_le (T.mono le_rfl hrw_lt.le)
        have hlt := lt_mul_of_lt_of_gt_left hT hab (sys.mem_Icc (n + 1)) hw_mem
          (sys.mem_Icc (n + 1)) hrw_lt hgt
        rwa [hsq_rn, T.comm w] at hlt
      have hexp2 : 2 ^ n + (2 ^ n - 1) = 2 ^ (n + 1) - 1 := by
        have htwo : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
        rw [htwo]; omega
      calc
        a < powT T b u (2 ^ n) := hgt_pow_of_gt_r m u hu_mem hru_lt
        _ = T (powT T b (sys.r (n + 1)) (2 ^ n)) (powT T b w (2 ^ n)) :=
          powT_mul_distrib hab.snd_mem_idemSet (2 ^ n)
        _ ≤ T (powT T b (sys.r (n + 1)) (2 ^ n)) d := T.mono le_rfl hpow_w_le
        _ = powT T b (sys.r (n + 1)) (2 ^ n + (2 ^ n - 1)) :=
          (powT_add hT hab.snd_mem_idemSet (sys.lt_right (n + 1)).le (2 ^ n) (2 ^ n - 1)).symm
        _ = powT T b (sys.r (n + 1)) (2 ^ (n + 1) - 1) := congrArg _ hexp2
  have hpow_strict_on (m k : ℕ) (hk : k < 2 ^ m) :
      powT T b (sys.r m) (k + 1) < powT T b (sys.r m) k := by
    by_cases hlast : k + 1 = 2 ^ m
    · have hk_eq : k = 2 ^ m - 1 := by omega
      rw [hlast, hpow_top_eq_a m, hk_eq]; exact hpow_pred_gt_a m
    · have hgt : a < powT T b (sys.r m) (k + 1) :=
        (hpow_pred_gt_a m).trans_le (powT_antitone T b (sys.r m) (by omega))
      have hbk := apply_idem_eq_right_of_le hT hab.snd_mem_idemSet
        (powT_le_right hab.snd_mem_idemSet (sys.lt_right m).le k)
      have hlt := lt_mul_of_lt_of_gt_left hT hab (sys.mem_Icc m) ⟨hab.lt.le, le_rfl⟩
        (powT_mem_Icc hab (sys.mem_Icc m) k) (sys.lt_right m)
        (hgt.trans_le ((powT_antitone T b (sys.r m) (Nat.le_succ k)).trans_eq hbk.symm))
      rwa [← powT_succ, hbk] at hlt
  have hpsi_ge_one {u : ℝ} (hu : 1 ≤ u) : dyadicExt sys u = a := by
    refine le_antisymm ?_ (dyadicExt_mem_Icc hab sys (zero_le_one.trans hu)).1
    have h1 : dyadicVal 0 1 ≤ u := by simp [dyadicVal, hu]
    exact (dyadicExt_antitone sys h1).trans_eq
      ((dyadicExt_dyadicVal sys 0 1).trans (hpow_top_eq_a 0))
  have hpsi_strict_01 : StrictAntiOn (dyadicExt sys) (Set.Icc 0 1) := by
    intro u₁ hu₁ u₂ hu₂ hlt
    obtain ⟨N, k, hk₁, hk₂⟩ := exists_dyadic_pair_between hu₁.1 hlt
    have hk_step : dyadicVal N k < dyadicVal N (k + 1) :=
      dyadicVal_lt_iff.mpr (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self k) (Nat.two_pow_pos N))
    have hk_lt_top : k < 2 ^ N := by
      have hk_val : dyadicVal N k < 1 := (hk_step.trans hk₂).trans_le hu₂.2
      have h1 : (1 : ℝ) = dyadicVal N (2 ^ N) := by
        rw [dyadicVal, Nat.cast_pow, Nat.cast_ofNat, div_self (pow_ne_zero N (by norm_num))]
      rw [h1, dyadicVal_lt_iff] at hk_val
      exact Nat.lt_of_mul_lt_mul_left hk_val
    have h₁ : powT T b (sys.r N) k ≤ dyadicExt sys u₁ :=
      (dyadicExt_dyadicVal sys N k).symm.trans_le (dyadicExt_antitone sys hk₁.le)
    have h₂ : dyadicExt sys u₂ ≤ powT T b (sys.r N) (k + 1) :=
      (dyadicExt_antitone sys hk₂.le).trans_eq (dyadicExt_dyadicVal sys N (k + 1))
    exact h₂.trans_lt ((hpow_strict_on N k hk_lt_top).trans_le h₁)
  let φFun : I → Set.Icc a b := fun t ↦
    ⟨dyadicExt sys (1 - (t : ℝ)), dyadicExt_mem_Icc hab sys (one_sub_nonneg t)⟩
  have hφ_strict : StrictMono φFun := fun t₁ t₂ hlt ↦
    Subtype.mk_lt_mk.mpr (hpsi_strict_01 ⟨one_sub_nonneg t₂, one_sub_le_one t₂⟩
      ⟨one_sub_nonneg t₁, one_sub_le_one t₁⟩ (sub_lt_sub_left (Subtype.coe_lt_coe.mpr hlt) 1))
  have hφ_surj : Function.Surjective φFun := by
    rintro ⟨y, hy⟩
    have hcont01 : ContinuousOn (dyadicExt sys) (Set.Icc 0 1) :=
      (continuousOn_dyadicExt hT hab sys).mono fun _ hu ↦ hu.1
    have hivt : y ∈ Set.Icc (dyadicExt sys 1) (dyadicExt sys 0) := by
      rw [hpsi_ge_one le_rfl, dyadicExt_zero]; exact hy
    rcases intermediate_value_Icc' zero_le_one hcont01 hivt with ⟨u, hu, huy⟩
    refine ⟨⟨1 - u, by linarith [hu.2], by linarith [hu.1]⟩, Subtype.ext ?_⟩
    dsimp only [φFun]; rwa [sub_sub_cancel]
  refine ⟨hφ_strict.orderIsoOfSurjective φFun hφ_surj, fun x y ↦ ?_⟩
  change dyadicExt sys (1 - (TNorm.lukasiewicz x y : ℝ)) =
    T (dyadicExt sys (1 - (x : ℝ))) (dyadicExt sys (1 - (y : ℝ)))
  rw [← dyadicExt_add hT hab sys (one_sub_nonneg x) (one_sub_nonneg y), TNorm.coe_lukasiewicz]
  by_cases hsum : (x : ℝ) + (y : ℝ) - 1 ≤ 0
  · rw [max_eq_left hsum, sub_zero, hpsi_ge_one le_rfl, hpsi_ge_one (by linarith)]
  · push Not at hsum; rw [max_eq_right hsum.le]; congr 1; ring

/-- On any Archimedean block $[a, b]$ of a continuous t-norm $T$, there exists an order
isomorphism $\varphi : [0, 1] \simeq_o [a, b]$ transporting either the product t-norm or the
Łukasiewicz t-norm onto $T$. -/
theorem IsArchimedeanBlock.exists_orderIso {T : TNorm} (hT : IsContinuousTNorm T) {a b : I}
    (hab : IsArchimedeanBlock T a b) :
    ∃ φ : I ≃o Set.Icc a b,
      (∀ x y : I, (φ (TNorm.product x y) : I) = T (φ x) (φ y)) ∨
        (∀ x y : I, (φ (TNorm.lukasiewicz x y) : I) = T (φ x) (φ y)) := by
  by_cases hstrict : ∀ x ∈ Set.Ioo a b, a < T x x
  · rcases exists_product_iso_of_strict hT hab hstrict with ⟨φ, hφ⟩; exact ⟨φ, Or.inl hφ⟩
  · push Not at hstrict; rcases hstrict with ⟨x₀, hx₀, hle⟩
    have heq : T x₀ x₀ = a := le_antisymm hle
      (hab.fst_mem_idemSet.symm.trans_le (T.mono hx₀.1.le hx₀.1.le))
    rcases exists_lukasiewicz_iso_of_nilpotent hT hab ⟨x₀, hx₀, heq⟩ with ⟨φ, hφ⟩
    exact ⟨φ, Or.inr hφ⟩

/-- Bundled form of `IsArchimedeanBlock.exists_orderIso` for `p : ArchimedeanBlock T`. -/
theorem ArchimedeanBlock.exists_orderIso {T : TNorm} (hT : IsContinuousTNorm T)
    (p : ArchimedeanBlock T) :
    ∃ φ : I ≃o Set.Icc p.fst p.snd,
      (∀ x y : I, (φ (TNorm.product x y) : I) = T (φ x) (φ y)) ∨
        (∀ x y : I, (φ (TNorm.lukasiewicz x y) : I) = T (φ x) (φ y)) :=
  p.isArchimedeanBlock.exists_orderIso hT

/-- Mostert–Shields ordinal sum decomposition theorem: every continuous triangular norm $T$ on
$[0, 1]$ is an ordinal sum of countably many pairwise disjoint Archimedean blocks isomorphic to
either the product t-norm or the Łukasiewicz t-norm, with $T(x, y) = \min(x, y)$ outside their
open squares. -/
theorem mostertShields_ordinalSum {T : TNorm} (hT : IsContinuousTNorm T) :
    ∃ (ι : Type) (_ : Countable ι) (a b : ι → I),
      Pairwise (fun i j ↦ Disjoint (Set.Ioo (a i) (b i)) (Set.Ioo (a j) (b j))) ∧
      (∀ i, a i < b i ∧ a i ∈ idemSet T ∧ b i ∈ idemSet T ∧
        ∃ φ : I ≃o Set.Icc (a i) (b i),
          (∀ x y : I, (φ (TNorm.product x y) : I) = T (φ x) (φ y)) ∨
            (∀ x y : I, (φ (TNorm.lukasiewicz x y) : I) = T (φ x) (φ y))) ∧
      (∀ x y : I, (x, y) ∉ ⋃ i, Set.Ioo (a i) (b i) ×ˢ Set.Ioo (a i) (b i) →
        T x y = min x y) :=
  ⟨ArchimedeanBlock T, inferInstance, ArchimedeanBlock.fst, ArchimedeanBlock.snd,
    pairwise_disjoint_archimedeanBlock T,
    fun p ↦ ⟨p.lt, p.fst_mem_idemSet, p.snd_mem_idemSet, p.exists_orderIso hT⟩,
    fun _ _ ↦ apply_eq_min_of_not_mem_iUnion_archimedeanBlock hT⟩

end MostertShieldsOrdinalSum

end Papers.arxiv_2401_01071
