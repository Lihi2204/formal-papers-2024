module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thorben Tröbst, Rajan Udwani, "Almost Tight
   Bounds for Online Hypergraph Matching", arXiv:2402.08775, https://arxiv.org/abs/2402.08775.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08775.Integral
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Logic.Embedding.Set

/-!
# Integral Online Hypergraph Matching: Gadgets `G_k`, `H_k`, and Randomized Upper Bounds

This module formalizes the adversarial constructions `G_k` (`thm:4_over_k`, Figure 1,
`main.tex:180-288`) and `H_k` (`main.tex:290-322`) of Thorben Tröbst and Rajan Udwani,
*Almost Tight Bounds for Online Hypergraph Matching* (`arXiv:2402.08775`), under standard Lean
axioms.

## Main definitions

* `Papers.arxiv_2402_08775.GVert`, `Papers.arxiv_2402_08775.gadgetG`,
  `Papers.arxiv_2402_08775.gadgetGExtensionSet`: gadget `G_k` with `m` phases (`2 * m ≤ k + 1`)
  and its `k - m` disjoint vertex extension sets `A_0, ..., A_{k - m - 1}`.
* `Papers.arxiv_2402_08775.gadgetH`: recursive gadget `H_k` (`main.tex:296-322`) for every
  `k ≥ 1`.

## Main results

* `Papers.arxiv_2402_08775.thm_four_over_k`,
  `Papers.arxiv_2402_08775.thm_four_over_k_asymptotic` (`thm:4_over_k`, `main.tex:180-184`): no
  randomized online algorithm achieves competitive ratio `≥ 4 / k` (or `(4 + f(k)) / k`) on
  `k`-uniform instances (`k ≥ 2`).
* `Papers.arxiv_2402_08775.thm_two_over_k`,
  `Papers.arxiv_2402_08775.thm_two_over_k_asymptotic` (`main.tex:290-294`, Informal Theorem 1
  `main.tex:109-111`): no randomized online algorithm achieves competitive ratio `≥ 2 / k` (or
  `(2 + f(k)) / k`) on `k`-uniform instances (`k ≥ 2`).
-/

public section

namespace Papers.arxiv_2402_08775

/-! ### Gadget `G_k` and Theorem `thm:4_over_k` (`main.tex:180-288`) -/

section GadgetG

/-- Concrete vertex type for gadget `G_k` with `m` phases (`2 * m ≤ k + 1`):
* `shared p`: the vertex shared by the two arriving edges in phase `p`;
* `priv p side slot h`: the `slot`-th private fresh vertex of edge `(p, side)`. -/
inductive GVert (k m : ℕ) where
  | shared (p : Fin m)
  | priv (p : Fin m) (side : Bool) (slot : ℕ) (h : slot < k - p.1 - 1)
  deriving DecidableEq

/-- An explicit injection `GVert k m ↪ ℕ`. -/
def gVertEmb (k m : ℕ) : GVert k m ↪ ℕ where
  toFun
    | .shared p => Nat.pair 0 p.1
    | .priv p side slot _ => Nat.pair 1 (Nat.pair p.1 (Nat.pair (if side then 1 else 0) slot))
  inj' := by
    intro a b h
    cases a with
    | shared p =>
      cases b with
      | shared q =>
        have h1 := (Nat.pair_eq_pair.mp h).2
        exact congrArg GVert.shared (Fin.ext h1)
      | priv _ _ _ _ =>
        have h0 := (Nat.pair_eq_pair.mp h).1
        omega
    | priv p s1 sl1 h1 =>
      cases b with
      | shared _ =>
        have h0 := (Nat.pair_eq_pair.mp h).1
        omega
      | priv q s2 sl2 h2 =>
        have hrest := (Nat.pair_eq_pair.mp h).2
        have hpq : p = q := Fin.ext (Nat.pair_eq_pair.mp hrest).1
        have hrest2 := (Nat.pair_eq_pair.mp hrest).2
        have hs : s1 = s2 := by
          have hs' := (Nat.pair_eq_pair.mp hrest2).1
          cases s1 <;> cases s2 <;> simp at hs' ⊢
        have hsl : sl1 = sl2 := (Nat.pair_eq_pair.mp hrest2).2
        subst hpq; subst hs; subst hsl
        rfl

/-- Helper building the edge `(p, side)` of gadget `G_k` on `GVert k m` for `2 * m ≤ k + 1`.
Under coin vector `c`, edge `(p, c p)` is blue and edge `(p, !c p)` is red. -/
def gadgetGEdge {k m : ℕ} (hkm : 2 * m ≤ k + 1) (c : Fin m → Bool) (p : Fin m) (side : Bool) :
    Finset (GVert k m) :=
  let prevVerts : Finset (GVert k m) :=
    (Finset.univ.filter fun q : Fin m ↦ q.1 < p.1).attach.image fun q ↦
      GVert.priv q.1 (c q.1) (2 * (p.1 - q.1.1 - 1) + if side then 1 else 0) (by
        have hq : q.1.1 < p.1 := (Finset.mem_filter.mp q.2).2
        have hp : p.1 < m := p.2
        split_ifs <;> omega)
  let privVerts : Finset (GVert k m) :=
    (Finset.univ : Finset (Fin (k - p.1 - 1))).image fun s ↦ GVert.priv p side s.1 s.2
  insert (GVert.shared p) (prevVerts ∪ privVerts)

private theorem card_gadgetGEdge {k m : ℕ} (hkm : 2 * m ≤ k + 1) (c : Fin m → Bool)
    (p : Fin m) (side : Bool) :
    (gadgetGEdge hkm c p side).card = k := by
  have hp_lt_k : p.1 < k := by have := p.2; omega
  unfold gadgetGEdge
  dsimp only
  set prevVerts : Finset (GVert k m) :=
    (Finset.univ.filter fun q : Fin m ↦ q.1 < p.1).attach.image fun q ↦
      GVert.priv q.1 (c q.1) (2 * (p.1 - q.1.1 - 1) + if side then 1 else 0) (by
        have hq : q.1.1 < p.1 := (Finset.mem_filter.mp q.2).2
        have hp : p.1 < m := p.2
        split_ifs <;> omega)
  set privVerts : Finset (GVert k m) :=
    (Finset.univ : Finset (Fin (k - p.1 - 1))).image fun s ↦ GVert.priv p side s.1 s.2
  have hnotmem : GVert.shared p ∉ prevVerts ∪ privVerts := by
    simp [prevVerts, privVerts]
  have hdisj : Disjoint prevVerts privVerts := by
    refine Finset.disjoint_left.mpr fun v hv1 hv2 ↦ ?_
    simp only [prevVerts, privVerts, Finset.mem_image, Finset.mem_attach, Finset.mem_univ,
      true_and, Subtype.exists] at hv1 hv2
    rcases hv1 with ⟨q, hq, rfl⟩
    rcases hv2 with ⟨s, hEq⟩
    have hqlt : q.1 < p.1 := (Finset.mem_filter.mp hq).2
    injection hEq with hpq
    rw [hpq] at hqlt
    exact lt_irrefl _ hqlt
  have hprev_card : prevVerts.card = p.1 := by
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_attach]
      have hfilt : (Finset.univ.filter fun q : Fin m ↦ q.1 < p.1).card = p.1 := by
        let e : Fin p.1 ↪ Fin m :=
          ⟨fun i ↦ ⟨i.1, lt_trans i.2 p.2⟩, fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
        have heq : Finset.univ.filter (fun q : Fin m ↦ q.1 < p.1) = Finset.univ.map e := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e]
          constructor
          · intro hq
            exact ⟨⟨q.1, hq⟩, Fin.ext rfl⟩
          · rintro ⟨i, rfl⟩
            exact i.2
        rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      exact hfilt
    · intro a b h
      injection h with hpq
      exact Subtype.ext hpq
  have hpriv_card : privVerts.card = k - p.1 - 1 := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b h
      injection h with _ _ hsl
      exact Fin.ext hsl
  rw [Finset.card_insert_of_notMem hnotmem, Finset.card_union_of_disjoint hdisj,
    hprev_card, hpriv_card]
  omega

/-- **Gadget `G_k`** (`main.tex:186-288`, Figure 1) for any `m` phases with `2 * m ≤ k + 1`.
In particular, `m = k / 2` for even `k` is the paper's `G_k`, and `m = (k + 1) / 2` works for
all `k ≥ 1`. -/
def gadgetG (k m : ℕ) (hkm : 2 * m ≤ k + 1) : PhaseFamily k m (GVert k m) where
  e0 c p := gadgetGEdge hkm c p false
  e1 c p := gadgetGEdge hkm c p true
  card_e0 c p := card_gadgetGEdge hkm c p false
  card_e1 c p := card_gadgetGEdge hkm c p true
  causal_e0 c c' p h := by
    unfold gadgetGEdge
    dsimp only
    congr 2
    ext v
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q, hq, by rw [h q (Finset.mem_filter.mp hq).2]⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q, hq, by rw [h q (Finset.mem_filter.mp hq).2]⟩
  causal_e1 c c' p h := by
    unfold gadgetGEdge
    dsimp only
    congr 2
    ext v
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q, hq, by rw [h q (Finset.mem_filter.mp hq).2]⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q, hq, by rw [h q (Finset.mem_filter.mp hq).2]⟩
  not_disjoint_pair c p := by
    rw [Finset.not_disjoint_iff]
    exact ⟨GVert.shared p, by simp [gadgetGEdge], by simp [gadgetGEdge]⟩
  blue_inter_future c p q hpq := by
    have hp_lt_m : p.1 < m := p.2
    have hq_lt_m : q.1 < m := q.2
    have hblue_eq : (if c p then gadgetGEdge hkm c p true else gadgetGEdge hkm c p false) =
        gadgetGEdge hkm c p (c p) := by
      cases c p <;> simp
    rw [hblue_eq]
    constructor <;> rw [Finset.not_disjoint_iff]
    · let sl := 2 * (q.1 - p.1 - 1) + 0
      have hsl : sl < k - p.1 - 1 := by omega
      refine ⟨GVert.priv p (c p) sl hsl, ?_, ?_⟩
      · simp only [gadgetGEdge, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
          Finset.mem_univ, true_and]
        exact Or.inr (Or.inr ⟨⟨sl, hsl⟩, rfl⟩)
      · simp only [gadgetGEdge, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists]
        exact Or.inr (Or.inl ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpq⟩, by simp [sl]⟩)
    · let sl := 2 * (q.1 - p.1 - 1) + 1
      have hsl : sl < k - p.1 - 1 := by omega
      refine ⟨GVert.priv p (c p) sl hsl, ?_, ?_⟩
      · simp only [gadgetGEdge, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
          Finset.mem_univ, true_and]
        exact Or.inr (Or.inr ⟨⟨sl, hsl⟩, rfl⟩)
      · simp only [gadgetGEdge, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists]
        exact Or.inr (Or.inl ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpq⟩, by simp [sl]⟩)
  red_disjoint_future c p q hpq := by
    have hred_eq : (if c p then gadgetGEdge hkm c p false else gadgetGEdge hkm c p true) =
        gadgetGEdge hkm c p (!c p) := by
      cases c p <;> simp
    have hdisj_side : ∀ side : Bool, Disjoint (gadgetGEdge hkm c p (!c p))
        (gadgetGEdge hkm c q side) := by
      intro side
      refine Finset.disjoint_left.mpr fun v hv1 hv2 ↦ ?_
      simp only [gadgetGEdge, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Finset.mem_attach, Finset.mem_univ, true_and, Subtype.exists] at hv1 hv2
      rcases hv1 with rfl | ⟨r1, hr1, rfl⟩ | ⟨s1, rfl⟩
      · rcases hv2 with hEq | ⟨r2, _, hEq⟩ | ⟨s2, hEq⟩
        · injection hEq with hpq'
          rw [hpq'] at hpq
          exact lt_irrefl _ hpq
        · cases hEq
        · cases hEq
      · have hr1_lt : r1.1 < p.1 := (Finset.mem_filter.mp hr1).2
        rcases hv2 with hEq | ⟨r2, hr2, hEq⟩ | ⟨s2, hEq⟩
        · cases hEq
        · injection hEq with hr12 _ hsl
          subst hr12
          split_ifs at hsl <;> omega
        · injection hEq with hrq
          subst hrq
          omega
      · rcases hv2 with hEq | ⟨r2, hr2, hEq⟩ | ⟨s2, hEq⟩
        · cases hEq
        · injection hEq with hrp hside
          subst hrp
          exact Bool.not_ne_self (c r2) hside.symm
        · injection hEq with hpq'
          rw [hpq'] at hpq
          exact lt_irrefl _ hpq
    rw [hred_eq]
    exact ⟨hdisj_side false, hdisj_side true⟩

/-- The `k - m` disjoint vertex sets `A_0, ..., A_{k - m - 1}` of size `m` each extracted from
`gadgetG k m` (`main.tex:310-313`, Figure 1), used in the inductive construction of `H_k`. -/
def gadgetGExtensionSet {k m : ℕ} (hkm : 2 * m ≤ k + 1) (c : Fin m → Bool)
    (i : Fin (k - m)) : Finset (GVert k m) :=
  Finset.univ.image fun q : Fin m ↦
    let sl : ℕ :=
      if h : i.1 < m - 1 - q.1 then
        2 * i.1 + if c ⟨q.1 + 1 + i.1, by omega⟩ then 1 else 0
      else
        i.1 + (m - 1 - q.1)
    GVert.priv q (c q) sl (by
      have hq : q.1 < m := q.2
      have hi : i.1 < k - m := i.2
      dsimp only [sl]
      split_ifs <;> omega)

/-- Each extension set `A_i` has cardinality `m`. -/
theorem card_gadgetGExtensionSet {k m : ℕ} (hkm : 2 * m ≤ k + 1) (c : Fin m → Bool)
    (i : Fin (k - m)) :
    (gadgetGExtensionSet hkm c i).card = m := by
  unfold gadgetGExtensionSet
  rw [Finset.card_image_of_injective]
  · simp
  · intro q1 q2 h
    injection h with hq

/-- Distinct extension sets `A_i` and `A_j` (`i ≠ j`) are pairwise disjoint. -/
theorem disjoint_gadgetGExtensionSet {k m : ℕ} (hkm : 2 * m ≤ k + 1) (c : Fin m → Bool)
    {i j : Fin (k - m)} (hij : i ≠ j) :
    Disjoint (gadgetGExtensionSet hkm c i) (gadgetGExtensionSet hkm c j) := by
  refine Finset.disjoint_left.mpr fun v hvi hvj ↦ ?_
  simp only [gadgetGExtensionSet, Finset.mem_image, Finset.mem_univ, true_and] at hvi hvj
  rcases hvi with ⟨q1, rfl⟩
  rcases hvj with ⟨q2, hEq⟩
  injection hEq with hq _ hsl
  subst hq
  have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
  split_ifs at hsl <;> omega

/-- Each extension set `A_i` intersects every blue edge of `gadgetG k m`. -/
theorem gadgetGExtensionSet_inter_blue {k m : ℕ} (hkm : 2 * m ≤ k + 1) (c : Fin m → Bool)
    (i : Fin (k - m)) (q : Fin m) :
    ¬ Disjoint ((gadgetG k m hkm).blue c q) (gadgetGExtensionSet hkm c i) := by
  rw [Finset.not_disjoint_iff]
  let sl : ℕ :=
    if h : i.1 < m - 1 - q.1 then
      2 * i.1 + if c ⟨q.1 + 1 + i.1, by omega⟩ then 1 else 0
    else
      i.1 + (m - 1 - q.1)
  have hsl : sl < k - q.1 - 1 := by
    have hq : q.1 < m := q.2
    have hi : i.1 < k - m := i.2
    dsimp only [sl]
    split_ifs <;> omega
  refine ⟨GVert.priv q (c q) sl hsl, ?_, ?_⟩
  · have hblue : (gadgetG k m hkm).blue c q = gadgetGEdge hkm c q (c q) := by
      rw [PhaseFamily.blue_eq]
      dsimp only [gadgetG]
      cases c q <;> simp
    rw [hblue]
    simp only [gadgetGEdge, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and]
    exact Or.inr (Or.inr ⟨⟨sl, hsl⟩, rfl⟩)
  · simp only [gadgetGExtensionSet, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨q, rfl⟩

/-- Each extension set `A_i` is disjoint from every red edge of `gadgetG k m`. -/
theorem gadgetGExtensionSet_disjoint_red {k m : ℕ} (hkm : 2 * m ≤ k + 1) (c : Fin m → Bool)
    (i : Fin (k - m)) (p : Fin m) :
    Disjoint ((gadgetG k m hkm).red c p) (gadgetGExtensionSet hkm c i) := by
  have hred : (gadgetG k m hkm).red c p = gadgetGEdge hkm c p (!c p) := by
    rw [PhaseFamily.red_eq]
    dsimp only [gadgetG]
    cases c p <;> simp
  rw [hred]
  refine Finset.disjoint_left.mpr fun v hvp hvi ↦ ?_
  simp only [gadgetGEdge, gadgetGExtensionSet, Finset.mem_insert, Finset.mem_union,
    Finset.mem_image, Finset.mem_attach, Finset.mem_univ, true_and, Subtype.exists] at hvp hvi
  rcases hvi with ⟨q, rfl⟩
  rcases hvp with hEq | ⟨r, hr, hEq⟩ | ⟨s, hEq⟩
  · cases hEq
  · injection hEq with hrq _ hsl
    subst hrq
    have hrp : r.1 < p.1 := (Finset.mem_filter.mp hr).2
    have hp : p.1 < m := p.2
    by_cases hi : i.1 < m - 1 - r.1
    · simp only [hi, ↓reduceDIte] at hsl
      have hip : i.1 = p.1 - r.1 - 1 := by split_ifs at hsl <;> omega
      have hfin : (⟨r.1 + 1 + i.1, by omega⟩ : Fin m) = p := Fin.ext (by dsimp only; omega)
      rw [hfin] at hsl
      cases hcp : c p <;> simp [hcp] at hsl <;> omega
    · simp only [hi, ↓reduceDIte] at hsl
      split_ifs at hsl <;> omega
  · injection hEq with hpq hside
    subst hpq
    exact Bool.not_ne_self (c p) hside

/-- **Theorem (`thm:4_over_k`, `main.tex:180-184`)**: for every `k ≥ 2`, every infinite vertex set
`V`, and every `c ≥ 4 / k` (in particular `(4 + f(k)) / k` for any non-negative `f(k)` or
`(4 + ε) / k` for any `ε > 0`), no randomized online algorithm is `c`-competitive for `k`-uniform
online hypergraph matching. -/
theorem thm_four_over_k (V : Type*) [DecidableEq V] [Infinite V] {k : ℕ} (hk : 2 ≤ k)
    {c : ℝ} (hc : 4 / (k : ℝ) ≤ c) (μ : RandAlg V) :
    ¬ IsRandCompetitive k μ c := by
  let m : ℕ := (k + 1) / 2
  have hm : 1 ≤ m := by omega
  have hkm : 2 * m ≤ k + 1 := by omega
  have hk_le_2m : k ≤ 2 * m := by omega
  let F : PhaseFamily k m V :=
    (gadgetG k m hkm).map ((gVertEmb k m).trans (Infinite.natEmbedding V))
  have hc' : 2 / (m : ℝ) ≤ c := by
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have h2m : (k : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hk_le_2m
    have hfrac : 2 / (m : ℝ) ≤ 4 / (k : ℝ) := by
      rw [div_le_div_iff₀ hm_pos hk_pos]
      linarith
    exact hfrac.trans hc
  exact F.not_isRandCompetitive_of_ge hm hc' μ

/-- Asymptotic phrasing of `thm:4_over_k` (`main.tex:180-184`). -/
theorem thm_four_over_k_asymptotic (V : Type*) [DecidableEq V] [Infinite V]
    {f : ℕ → ℝ} (hf : AsymptoticError f) {k : ℕ} (hk : 2 ≤ k) (μ : RandAlg V) :
    ¬ IsRandCompetitive k μ ((4 + f k) / (k : ℝ)) := by
  refine thm_four_over_k V hk ?_ μ
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  exact div_le_div_of_nonneg_right (by linarith [(asymptoticError_iff.mp hf).1 k]) hkpos.le

end GadgetG

/-! ### Recursive Gadget `H_k` and Theorem (`main.tex:290-322`) -/

section GadgetH

/-- Injection `ℕ ↪ ℕ` into even natural numbers. -/
private def evenEmb : ℕ ↪ ℕ where
  toFun n := 2 * n
  inj' a b h := by dsimp only at h; omega

/-- Injection `ℕ ↪ ℕ` into odd natural numbers. -/
private def oddEmb : ℕ ↪ ℕ where
  toFun n := 2 * n + 1
  inj' a b h := by dsimp only at h; omega

private theorem disjoint_map_evenEmb_oddEmb (s t : Finset ℕ) :
    Disjoint (s.map evenEmb) (t.map oddEmb) := by
  refine Finset.disjoint_left.mpr fun v hv1 hv2 ↦ ?_
  simp only [Finset.mem_map] at hv1 hv2
  rcases hv1 with ⟨a, _, rfl⟩
  rcases hv2 with ⟨b, _, hEq⟩
  change 2 * b + 1 = 2 * a at hEq
  omega

/-- **Recursive gadget `H_k`** (`main.tex:296-322`) constructed on `ℕ` for every `k ≥ 1`:
* Base case `k = 1`: a single vertex `0` contained in both the red and blue singleton edges.
* Inductive step `k ≥ 2`: first `m₁ = k / 2` phases use `gadgetG k m₁` embedded in even naturals,
  and the remaining `m₂ = k - m₁` phases extend `gadgetH m₂` (embedded in odd naturals) by the
  disjoint `m₁`-vertex sets `A_0, ..., A_{m₂ - 1}` of `gadgetG k m₁`. -/
def gadgetH : (k : ℕ) → 1 ≤ k → PhaseFamily k k ℕ
  | 0, hk => (Nat.not_succ_le_zero 0 hk).elim
  | 1, _ =>
    { e0 := fun _ _ ↦ {0}
      e1 := fun _ _ ↦ {0}
      card_e0 := fun _ _ ↦ by simp
      card_e1 := fun _ _ ↦ by simp
      causal_e0 := fun _ _ _ _ ↦ rfl
      causal_e1 := fun _ _ _ _ ↦ rfl
      not_disjoint_pair := fun _ _ ↦ by simp
      blue_inter_future := fun _ p q hpq ↦ by omega
      red_disjoint_future := fun _ p q hpq ↦ by omega }
  | k + 2, _ =>
    let K := k + 2
    let m1 := K / 2
    let m2 := K - m1
    have hkm : 2 * m1 ≤ K + 1 := by omega
    have hm2_pos : 1 ≤ m2 := by omega
    have hm2_lt : m2 < K := by omega
    let G := (gadgetG K m1 hkm).map ((gVertEmb K m1).trans evenEmb)
    let Hsub := (gadgetH m2 hm2_pos).map oddEmb
    let c1 : (Fin K → Bool) → (Fin m1 → Bool) := fun c p ↦ c ⟨p.1, by omega⟩
    let c2 : (Fin K → Bool) → (Fin m2 → Bool) := fun c i ↦ c ⟨m1 + i.1, by omega⟩
    let extSet : (Fin K → Bool) → Fin m2 → Finset ℕ := fun c i ↦
      (gadgetGExtensionSet hkm (c1 c) i).map ((gVertEmb K m1).trans evenEmb)
    let mkEdge : (Fin K → Bool) → Fin K → Bool → Finset ℕ := fun c p side ↦
      if hp : p.1 < m1 then
        if side then G.e1 (c1 c) ⟨p.1, hp⟩ else G.e0 (c1 c) ⟨p.1, hp⟩
      else
        let i : Fin m2 := ⟨p.1 - m1, by omega⟩
        extSet c i ∪ (if side then Hsub.e1 (c2 c) i else Hsub.e0 (c2 c) i)
    have hcard : ∀ c p side, (mkEdge c p side).card = K := by
      intro c p side
      dsimp only [mkEdge]
      by_cases hp : p.1 < m1
      · simp only [hp, ↓reduceDIte]
        cases side
        · simpa using G.card_e0 (c1 c) ⟨p.1, hp⟩
        · simpa using G.card_e1 (c1 c) ⟨p.1, hp⟩
      · simp only [hp, ↓reduceDIte]
        let i : Fin m2 := ⟨p.1 - m1, by omega⟩
        cases side
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hdisj : Disjoint (extSet c i) (Hsub.e0 (c2 c) i) := by
            simpa only [extSet, Hsub, PhaseFamily.map_e0, Finset.map_map] using
              disjoint_map_evenEmb_oddEmb
                ((gadgetGExtensionSet hkm (c1 c) i).map (gVertEmb K m1))
                ((gadgetH m2 hm2_pos).e0 (c2 c) i)
          rw [Finset.card_union_of_disjoint hdisj, Finset.card_map,
            card_gadgetGExtensionSet hkm (c1 c), Hsub.card_e0]
          omega
        · simp only [↓reduceIte]
          have hdisj : Disjoint (extSet c i) (Hsub.e1 (c2 c) i) := by
            simpa only [extSet, Hsub, PhaseFamily.map_e1, Finset.map_map] using
              disjoint_map_evenEmb_oddEmb
                ((gadgetGExtensionSet hkm (c1 c) i).map (gVertEmb K m1))
                ((gadgetH m2 hm2_pos).e1 (c2 c) i)
          rw [Finset.card_union_of_disjoint hdisj, Finset.card_map,
            card_gadgetGExtensionSet hkm (c1 c), Hsub.card_e1]
          omega
    have hcausal : ∀ c c' p side, (∀ q : Fin K, q.1 < p.1 → c q = c' q) →
        mkEdge c p side = mkEdge c' p side := by
      intro c c' p side h
      dsimp only [mkEdge]
      by_cases hp : p.1 < m1
      · simp only [hp, ↓reduceDIte]
        cases side
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact G.causal_e0 (c1 c) (c1 c') ⟨p.1, hp⟩ fun q hq ↦ h ⟨q.1, by omega⟩ hq
        · simp only [↓reduceIte]
          exact G.causal_e1 (c1 c) (c1 c') ⟨p.1, hp⟩ fun q hq ↦ h ⟨q.1, by omega⟩ hq
      · simp only [hp, ↓reduceDIte]
        have hc1 : c1 c = c1 c' := funext fun q ↦ h ⟨q.1, by omega⟩ (by dsimp only; omega)
        have hext : extSet c ⟨p.1 - m1, by omega⟩ = extSet c' ⟨p.1 - m1, by omega⟩ := by
          simp only [extSet, hc1]
        rw [hext]
        congr 1
        cases side
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact Hsub.causal_e0 (c2 c) (c2 c') ⟨p.1 - m1, by omega⟩ fun q hq ↦
            h ⟨m1 + q.1, by omega⟩ (by dsimp only at hq ⊢; omega)
        · simp only [↓reduceIte]
          exact Hsub.causal_e1 (c2 c) (c2 c') ⟨p.1 - m1, by omega⟩ fun q hq ↦
            h ⟨m1 + q.1, by omega⟩ (by dsimp only at hq ⊢; omega)
    { e0 := fun c p ↦ mkEdge c p false
      e1 := fun c p ↦ mkEdge c p true
      card_e0 := fun c p ↦ hcard c p false
      card_e1 := fun c p ↦ hcard c p true
      causal_e0 := fun c c' p h ↦ hcausal c c' p false h
      causal_e1 := fun c c' p h ↦ hcausal c c' p true h
      not_disjoint_pair := fun c p ↦ by
        dsimp only [mkEdge]
        by_cases hp : p.1 < m1
        · simp only [hp, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
          exact G.not_disjoint_pair (c1 c) ⟨p.1, hp⟩
        · simp only [hp, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
          intro hdisj
          exact Hsub.not_disjoint_pair (c2 c) ⟨p.1 - m1, by omega⟩
            (hdisj.mono Finset.subset_union_right Finset.subset_union_right)
      blue_inter_future := fun c p q hpq ↦ by
        have hblue_side : ∀ side : Bool,
            ¬ Disjoint (if c p then mkEdge c p true else mkEdge c p false)
              (mkEdge c q side) := by
          intro side
          dsimp only [mkEdge]
          by_cases hp : p.1 < m1
          · by_cases hq : q.1 < m1
            · simp only [hp, hq, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
              have hG := G.blue_inter_future (c1 c) ⟨p.1, hp⟩ ⟨q.1, hq⟩ hpq
              have hcp : c1 c ⟨p.1, hp⟩ = c p := rfl
              rw [hcp] at hG
              cases side
              · simpa only [Bool.false_eq_true, ↓reduceIte] using hG.1
              · simpa only [↓reduceIte] using hG.2
            · simp only [hp, hq, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
              intro hdisj
              have hsub : Disjoint
                  (if c p then G.e1 (c1 c) ⟨p.1, hp⟩ else G.e0 (c1 c) ⟨p.1, hp⟩)
                  (extSet c ⟨q.1 - m1, by omega⟩) :=
                hdisj.mono_right Finset.subset_union_left
              have hinter := gadgetGExtensionSet_inter_blue hkm (c1 c)
                ⟨q.1 - m1, by omega⟩ ⟨p.1, hp⟩
              apply hinter
              have hmap : Disjoint
                  (((gadgetG K m1 hkm).blue (c1 c) ⟨p.1, hp⟩).map
                    ((gVertEmb K m1).trans evenEmb))
                  ((gadgetGExtensionSet hkm (c1 c) ⟨q.1 - m1, by omega⟩).map
                    ((gVertEmb K m1).trans evenEmb)) := by
                have heq :
                    ((gadgetG K m1 hkm).blue (c1 c) ⟨p.1, hp⟩).map
                      ((gVertEmb K m1).trans evenEmb) =
                    if c p then G.e1 (c1 c) ⟨p.1, hp⟩ else G.e0 (c1 c) ⟨p.1, hp⟩ := by
                  rw [PhaseFamily.blue_eq]
                  have hc1p : c1 c ⟨p.1, hp⟩ = c p := rfl
                  rw [hc1p]
                  by_cases hcp : c p <;> simp [hcp, G]
                rw [heq]
                exact hsub
              exact (Finset.disjoint_map (f := (gVertEmb K m1).trans evenEmb)).mp hmap
          · have hq : ¬ q.1 < m1 := by omega
            simp only [hp, hq, ↓reduceDIte]
            intro hdisj
            have hsub : Disjoint
                (if c p then Hsub.e1 (c2 c) ⟨p.1 - m1, by omega⟩
                  else Hsub.e0 (c2 c) ⟨p.1 - m1, by omega⟩)
                (if side then Hsub.e1 (c2 c) ⟨q.1 - m1, by omega⟩
                  else Hsub.e0 (c2 c) ⟨q.1 - m1, by omega⟩) := by
              cases hcp : c p <;> simp only [hcp, ↓reduceIte, Bool.false_eq_true] at hdisj ⊢ <;>
                exact hdisj.mono Finset.subset_union_right Finset.subset_union_right
            have hH := Hsub.blue_inter_future (c2 c)
              ⟨p.1 - m1, by omega⟩ ⟨q.1 - m1, by omega⟩ (by dsimp only; omega)
            have hcp2 : c2 c ⟨p.1 - m1, by omega⟩ = c p := by
              dsimp only [c2]
              congr 1
              exact Fin.ext (by dsimp only; omega)
            rw [hcp2] at hH
            cases side <;> simp only [↓reduceIte, Bool.false_eq_true] at hsub <;>
              [exact hH.1 hsub; exact hH.2 hsub]
        exact ⟨hblue_side false, hblue_side true⟩
      red_disjoint_future := fun c p q hpq ↦ by
        have hred_side : ∀ side : Bool,
            Disjoint (if c p then mkEdge c p false else mkEdge c p true)
              (mkEdge c q side) := by
          intro side
          dsimp only [mkEdge]
          by_cases hp : p.1 < m1
          · by_cases hq : q.1 < m1
            · simp only [hp, hq, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
              have hG := G.red_disjoint_future (c1 c) ⟨p.1, hp⟩ ⟨q.1, hq⟩ hpq
              have hcp : c1 c ⟨p.1, hp⟩ = c p := rfl
              rw [hcp] at hG
              cases side
              · simpa only [Bool.false_eq_true, ↓reduceIte] using hG.1
              · simpa only [↓reduceIte] using hG.2
            · simp only [hp, hq, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
              have hdisj_ext : Disjoint
                  (if c p then G.e0 (c1 c) ⟨p.1, hp⟩ else G.e1 (c1 c) ⟨p.1, hp⟩)
                  (extSet c ⟨q.1 - m1, by omega⟩) := by
                have hdisj := gadgetGExtensionSet_disjoint_red hkm (c1 c)
                  ⟨q.1 - m1, by omega⟩ ⟨p.1, hp⟩
                have hmap :=
                  (Finset.disjoint_map (f := (gVertEmb K m1).trans evenEmb)).mpr hdisj
                have heq :
                    ((gadgetG K m1 hkm).red (c1 c) ⟨p.1, hp⟩).map
                      ((gVertEmb K m1).trans evenEmb) =
                    if c p then G.e0 (c1 c) ⟨p.1, hp⟩ else G.e1 (c1 c) ⟨p.1, hp⟩ := by
                  rw [PhaseFamily.red_eq]
                  have hc1p : c1 c ⟨p.1, hp⟩ = c p := rfl
                  rw [hc1p]
                  by_cases hcp : c p <;> simp [hcp, G]
                rw [← heq]
                exact hmap
              have hdisj_H : Disjoint
                  (if c p then G.e0 (c1 c) ⟨p.1, hp⟩ else G.e1 (c1 c) ⟨p.1, hp⟩)
                  (if side then Hsub.e1 (c2 c) ⟨q.1 - m1, by omega⟩
                    else Hsub.e0 (c2 c) ⟨q.1 - m1, by omega⟩) := by
                cases hcp : c p <;> cases side <;>
                  simp only [Bool.false_eq_true, ↓reduceIte, G, Hsub, PhaseFamily.map_e0,
                    PhaseFamily.map_e1] <;>
                  rw [← Finset.map_map] <;>
                  exact disjoint_map_evenEmb_oddEmb _ _
              cases hcp : c p <;>
                simp only [hcp, Bool.false_eq_true, ↓reduceIte] at hdisj_ext hdisj_H ⊢ <;>
                exact Finset.disjoint_union_right.mpr ⟨hdisj_ext, hdisj_H⟩
          · have hq : ¬ q.1 < m1 := by omega
            simp only [hp, hq, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
            have hne_ij : (⟨p.1 - m1, by omega⟩ : Fin m2) ≠ ⟨q.1 - m1, by omega⟩ := by
              intro h
              have := congrArg Fin.val h
              dsimp only at this
              omega
            have hdisj_ext : Disjoint (extSet c ⟨p.1 - m1, by omega⟩)
                (extSet c ⟨q.1 - m1, by omega⟩) :=
              (Finset.disjoint_map (f := (gVertEmb K m1).trans evenEmb)).mpr
                (disjoint_gadgetGExtensionSet hkm (c1 c) hne_ij)
            have hH := Hsub.red_disjoint_future (c2 c)
              ⟨p.1 - m1, by omega⟩ ⟨q.1 - m1, by omega⟩ (by dsimp only; omega)
            have hcp2 : c2 c ⟨p.1 - m1, by omega⟩ = c p := by
              dsimp only [c2]
              congr 1
              exact Fin.ext (by dsimp only; omega)
            rw [hcp2] at hH
            have hdisj_H : Disjoint
                (if c p then Hsub.e0 (c2 c) ⟨p.1 - m1, by omega⟩
                  else Hsub.e1 (c2 c) ⟨p.1 - m1, by omega⟩)
                (if side then Hsub.e1 (c2 c) ⟨q.1 - m1, by omega⟩
                  else Hsub.e0 (c2 c) ⟨q.1 - m1, by omega⟩) := by
              cases side <;> [exact hH.1; exact hH.2]
            have hdisj_eo1 : Disjoint (extSet c ⟨p.1 - m1, by omega⟩)
                (if side then Hsub.e1 (c2 c) ⟨q.1 - m1, by omega⟩
                  else Hsub.e0 (c2 c) ⟨q.1 - m1, by omega⟩) := by
              cases side <;>
                simp only [extSet, Hsub, PhaseFamily.map_e0, PhaseFamily.map_e1,
                  ↓reduceIte, Bool.false_eq_true] <;>
                rw [← Finset.map_map] <;>
                exact disjoint_map_evenEmb_oddEmb _ _
            have hdisj_eo2 : Disjoint
                (if c p then Hsub.e0 (c2 c) ⟨p.1 - m1, by omega⟩
                  else Hsub.e1 (c2 c) ⟨p.1 - m1, by omega⟩)
                (extSet c ⟨q.1 - m1, by omega⟩) := by
              cases hcp : c p <;>
                simp only [extSet, Hsub, PhaseFamily.map_e0, PhaseFamily.map_e1,
                  ↓reduceIte, Bool.false_eq_true] <;>
                rw [← Finset.map_map] <;>
                exact (disjoint_map_evenEmb_oddEmb _ _).symm
            cases hcp : c p <;>
              simp only [hcp, Bool.false_eq_true, ↓reduceIte] at hdisj_H hdisj_eo2 ⊢ <;>
              exact Finset.disjoint_union_left.mpr
                ⟨Finset.disjoint_union_right.mpr ⟨hdisj_ext, hdisj_eo1⟩,
                 Finset.disjoint_union_right.mpr ⟨hdisj_eo2, hdisj_H⟩⟩
        exact ⟨hred_side false, hred_side true⟩ }
termination_by k => k

/-- **Theorem (`main.tex:290-294`, Informal Theorem 1 `main.tex:109-111`)**: for every `k ≥ 2`,
every infinite vertex set `V`, and every `c ≥ 2 / k`, no randomized online algorithm is
`c`-competitive for the `k`-uniform online hypergraph matching problem. -/
theorem thm_two_over_k (V : Type*) [DecidableEq V] [Infinite V] {k : ℕ} (hk : 2 ≤ k)
    {c : ℝ} (hc : 2 / (k : ℝ) ≤ c) (μ : RandAlg V) :
    ¬ IsRandCompetitive k μ c := by
  let F : PhaseFamily k k V := (gadgetH k (by omega)).map (Infinite.natEmbedding V)
  exact F.not_isRandCompetitive_of_ge (by omega) hc μ

/-- Asymptotic phrasing of the `2 / k` upper bound (`main.tex:109-111, 290-294`): for any
non-negative `f(k) → 0` and any `k ≥ 2`, no randomized online algorithm is
`(2 + f(k)) / k`-competitive. -/
theorem thm_two_over_k_asymptotic (V : Type*) [DecidableEq V] [Infinite V]
    {f : ℕ → ℝ} (hf : AsymptoticError f) {k : ℕ} (hk : 2 ≤ k) (μ : RandAlg V) :
    ¬ IsRandCompetitive k μ ((2 + f k) / (k : ℝ)) := by
  refine thm_two_over_k V hk ?_ μ
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  exact div_le_div_of_nonneg_right (by linarith [(asymptoticError_iff.mp hf).1 k]) hkpos.le

end GadgetH

end Papers.arxiv_2402_08775
