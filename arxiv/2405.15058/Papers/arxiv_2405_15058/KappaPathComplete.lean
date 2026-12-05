module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Dankelmann, Sonwabile Mafunda,
   Sufiyan Mallu, "Remoteness of graphs with given size and connectivity constraints",
   arXiv:2405.15058, https://arxiv.org/abs/2405.15058, DOI:
   https://doi.org/10.1016/j.disc.2025.114451. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Remoteness.SeqSum
public import Mathlib.Data.Nat.ModEq

/-!
# `κ`-Connected Path-Complete Graphs and `PK_{n,m,κ}`

Formalizes Definition 3.1, Lemma 3.2(a)–(c), and the extremal path-complete graph `PK_{n,m,κ}` from
Section 3 of Dankelmann, Mafunda, and Mallu (`arXiv:2405.15058v1`).

## Main declarations

- **Definition 3.1**: `kappaPathCompleteBlocks`, `kappaPathCompleteVerts`, `kappaPathCompleteGraph`,
  `IsKappaPathComplete`, `card_kappaPathCompleteVerts`, `isVertexConnected_kappaPathCompleteGraph`,
  `IsKappaPathComplete.isVertexConnected`, `two_mul_card_edgeFinset_kappaPathCompleteGraph`,
  `card_edgeFinset_kappaPathCompleteGraph_mod`, `two_mul_maxTransmission_kappaPathCompleteGraph`,
  `remoteness_kappaPathCompleteGraph`, `IsKappaPathComplete.remoteness_eq`.
- **Lemma 3.2(a)–(c)**: `IsKappaPathComplete.remoteness_lt_of_lt`,
  `IsKappaPathComplete.remoteness_addEdge_lt`,
  `IsKappaPathComplete.card_edgeFinset_lt_and_remoteness_gt_or_symm`,
  `IsKappaPathComplete.iso_of_card_edgeFinset_eq`, `kappaModResidue`, `kappaModResidue_spec`,
  `eq_kappaModResidue_of_modEq`, `kappaMinSize`, `two_mul_add_two_le_of_kappaMinSize_le`,
  `exists_fin_isKappaPathComplete_iff`, `exists_isKappaPathComplete_iff`,
  `erratum_lemma_3_2_c_counterexample`.
- **Extremal graph `PK_{n,m,κ}`**: `pkKappa`, `instDecidableRelPkKappaAdj`, `pkKappa_spec`,
  `isKappaPathComplete_pkKappa`, `isVertexConnected_pkKappa`, `le_card_edgeFinset_pkKappa`,
  `card_edgeFinset_pkKappa_le`, `remoteness_le_pkKappa`, `card_edgeFinset_pkKappa_eq_of_modEq`,
  `iso_pkKappa_of_card_edgeFinset_eq`, `remoteness_pkKappa_eq`.

## Source correspondence

Corresponds to `main.tex` (lines 200–306, `arXiv:2405.15058v1`):
Definition 3.1, Lemma 3.2, `PK_{n,m,κ}` (lines 302–306), and
Corollary 3.4 (lines 426–447).

## Formalization Notes

In Lemma 3.2(c) (`main.tex`, lines 219–225, `arXiv:2405.15058v1`),
"Given `n, κ`" omits `κ + 1 ≤ n`: at `(n, κ, m) = (3, 3, 1)`, `b = 2` satisfies all arithmetic
conditions of Lemma 3.2(c), yet every `3`-connected path-complete graph has order at least `8`
(`erratum_lemma_3_2_c_counterexample`). Adding `κ + 1 ≤ n` restores the equivalence.
-/

public section
namespace Papers.arxiv_2405_15058
open SimpleGraph
universe u

/-! ### 1. Definition 3.1: `κ`-Connected Path-Complete Graphs and Exact Metric API -/

/-- Block-size list `[1, κ, …, κ, a, b]` (`l` copies of `κ`) for `K_1 + [K_κ]^l + K_a + K_b`. -/
def kappaPathCompleteBlocks (κ l a b : ℕ) : List ℕ := [1] ++ repeatBlocks [κ] l ++ [a, b]
local notation "kpBlocks" => kappaPathCompleteBlocks

/-- Definitional unfolding of `kappaPathCompleteBlocks`. -/
theorem kappaPathCompleteBlocks_def (κ l a b : ℕ) :
    kappaPathCompleteBlocks κ l a b = [1] ++ repeatBlocks [κ] l ++ [a, b] := by rfl

private lemma kappaBlocks_eq_cons (κ l a b : ℕ) :
    kpBlocks κ l a b = 1 :: (List.replicate l κ ++ [a, b]) := by
  have hrep : repeatBlocks [κ] l = List.replicate l κ := by
    induction l with
    | zero => simp [repeatBlocks_def]
    | succ l ih =>
      rw [repeatBlocks_def, List.replicate_succ, List.flatten_cons, ← repeatBlocks_def, ih]; rfl
  simp [kappaPathCompleteBlocks_def, hrep]

/-- `kappaPathCompleteBlocks κ l a b` has `l + 3` blocks. -/
@[simp] theorem length_kappaPathCompleteBlocks (κ l a b : ℕ) :
    (kappaPathCompleteBlocks κ l a b).length = l + 3 := by simp [kappaBlocks_eq_cons]

/-- The sum of block sizes in `kappaPathCompleteBlocks κ l a b` is `1 + l * κ + a + b`. -/
@[simp] theorem sum_kappaPathCompleteBlocks (κ l a b : ℕ) :
    (kappaPathCompleteBlocks κ l a b).sum = 1 + l * κ + a + b := by simp [kappaBlocks_eq_cons]; ring

private def blockAt (κ l a b i : ℕ) : ℕ :=
  if i = 0 then 1 else if i ≤ l then κ else if i = l + 1 then a else b
private lemma blockAt_mid {κ l a b i : ℕ} (hi0 : 0 < i) (hil : i ≤ l) :
    blockAt κ l a b i = κ := by simp [blockAt, Nat.ne_of_gt hi0, hil]
private lemma getElem_kappaBlocks (κ l a b i : ℕ) (hi : i < (kpBlocks κ l a b).length) :
    (kpBlocks κ l a b)[i] = blockAt κ l a b i := by
  have hlen : i < l + 3 := by simpa using hi
  rcases i with _ | j
  · simp [kappaBlocks_eq_cons, blockAt]
  · by_cases hjl : j < l
    · have hr : j < (List.replicate l κ).length := by simp [hjl]
      simp [kappaBlocks_eq_cons, List.getElem_append_left hr, blockAt, show j + 1 ≤ l by omega]
    · by_cases hjeq : j = l
      · subst hjeq; have hr : (List.replicate j κ).length ≤ j := by simp
        simp [kappaBlocks_eq_cons, List.getElem_append_right hr, blockAt]
      · obtain rfl : j = l + 1 := by omega
        have hr : (List.replicate l κ).length ≤ l + 1 := by simp
        simp [kappaBlocks_eq_cons, List.getElem_append_right hr, blockAt,
          show ¬ (l + 1 + 1 ≤ l) by omega]
private lemma blocks_pos {κ l a b : ℕ} (hκ : 1 ≤ κ) (ha : κ ≤ a) (hb : 1 ≤ b)
    (i : Fin (kpBlocks κ l a b).length) : 0 < (kpBlocks κ l a b)[i] := by
  rw [Fin.getElem_fin, getElem_kappaBlocks _ _ _ _ i.val i.isLt]
  dsimp [blockAt]; split_ifs <;> omega
private lemma sum_range_add_three (m : ℕ) (g : ℕ → ℕ) :
    ∑ i ∈ Finset.range (m + 3), g i =
      g 0 + (∑ j ∈ Finset.range m, g (j + 1)) + g (m + 1) + g (m + 2) := by
  rw [show m + 3 = (m + 1) + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ']; ac_rfl
private lemma sum_fin_kappaBlocks (κ l a b : ℕ) (f : ℕ → ℕ → ℕ) :
    (∑ i : Fin _, f i.val (kpBlocks κ l a b)[i]) =
      f 0 1 + (∑ j ∈ Finset.range l, f (j + 1) κ) + f (l + 1) a + f (l + 2) b := by
  calc _ = ∑ i : Fin (kpBlocks κ l a b).length, f i.val (blockAt κ l a b i.val) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [Fin.getElem_fin, getElem_kappaBlocks κ l a b i.val i.isLt]
    _ = ∑ i ∈ Finset.range (l + 3), f i (blockAt κ l a b i) := by
        rw [Fin.sum_univ_eq_sum_range (fun i ↦ f i (blockAt κ l a b i)),
          length_kappaPathCompleteBlocks]
    _ = _ := by
        rw [sum_range_add_three]
        have hm : (∑ j ∈ Finset.range l, f (j + 1) (blockAt κ l a b (j + 1))) =
            ∑ j ∈ Finset.range l, f (j + 1) κ := Finset.sum_congr rfl fun j hj ↦ by
          have := Finset.mem_range.mp hj; rw [blockAt_mid (by omega) (by omega)]
        rw [hm]; simp [blockAt, show ¬ (l + 2 ≤ l) by omega]

/-- Vertex type of `K_1 + [K_κ]^l + K_a + K_b`. -/
abbrev kappaPathCompleteVerts (κ l a b : ℕ) : Type :=
  Σ i : Fin (kappaPathCompleteBlocks κ l a b).length, Fin (kappaPathCompleteBlocks κ l a b)[i]
local notation "kpVerts" => kappaPathCompleteVerts

/-- Exact vertex count `1 + l * κ + a + b` of `kappaPathCompleteVerts κ l a b`. -/
theorem card_kappaPathCompleteVerts (κ l a b : ℕ) :
    Fintype.card (kappaPathCompleteVerts κ l a b) = 1 + l * κ + a + b := by
  rw [card_cliqueListSeqSum_verts, sum_kappaPathCompleteBlocks]

/-- Every valid tuple (`1 ≤ l`, `κ ≤ a`, `1 ≤ b`) has at least `2 * κ + 2` vertices. -/
theorem two_mul_add_two_le_card_kappaPathCompleteVerts {κ l a b : ℕ}
    (hl : 1 ≤ l) (ha : κ ≤ a) (hb : 1 ≤ b) :
    2 * κ + 2 ≤ Fintype.card (kappaPathCompleteVerts κ l a b) := by
  rw [card_kappaPathCompleteVerts]; have := Nat.mul_le_mul_right κ hl; omega

/-- Canonical `κ`-connected path-complete graph `K_1 + [K_κ]^l + K_a + K_b` (Definition 3.1). -/
def kappaPathCompleteGraph (κ l a b : ℕ) : SimpleGraph (kappaPathCompleteVerts κ l a b) :=
  cliqueListSeqSum (kappaPathCompleteBlocks κ l a b)
local notation "kpGraph" => kappaPathCompleteGraph

/-- Definitional unfolding of `kappaPathCompleteGraph`. -/
theorem kappaPathCompleteGraph_def (κ l a b : ℕ) :
    kappaPathCompleteGraph κ l a b = cliqueListSeqSum (kappaPathCompleteBlocks κ l a b) := by rfl

/-- Decidable adjacency on `kappaPathCompleteGraph κ l a b`. -/
instance instDecidableRelKappaPathCompleteGraphAdj (κ l a b : ℕ) :
    DecidableRel (kappaPathCompleteGraph κ l a b).Adj := by
  rw [kappaPathCompleteGraph_def, cliqueListSeqSum_def, cliqueSeqSum_def]; infer_instance

/-- `G` is a `κ`-connected path-complete graph (Definition 3.1, `arXiv:2405.15058v1`). -/
def IsKappaPathComplete (κ : ℕ) {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ l a b : ℕ, 1 ≤ l ∧ κ ≤ a ∧ 1 ≤ b ∧ Nonempty (G ≃g kappaPathCompleteGraph κ l a b)

/-- Definitional unfolding of `IsKappaPathComplete`. -/
theorem isKappaPathComplete_def (κ : ℕ) {V : Type*} (G : SimpleGraph V) :
    IsKappaPathComplete κ G ↔
      ∃ l a b : ℕ, 1 ≤ l ∧ κ ≤ a ∧ 1 ≤ b ∧ Nonempty (G ≃g kappaPathCompleteGraph κ l a b) := by rfl

/-- `kappaPathCompleteGraph κ l a b` satisfies `IsKappaPathComplete κ` for valid parameters. -/
theorem isKappaPathComplete_kappaPathCompleteGraph {κ l a b : ℕ}
    (hl : 1 ≤ l) (ha : κ ≤ a) (hb : 1 ≤ b) :
    IsKappaPathComplete κ (kappaPathCompleteGraph κ l a b) :=
  ⟨l, a, b, hl, ha, hb, ⟨SimpleGraph.Iso.refl⟩⟩

/-- `IsKappaPathComplete κ` is invariant under graph isomorphism. -/
theorem IsKappaPathComplete.iso {κ : ℕ} {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : IsKappaPathComplete κ G) (e : G ≃g H) : IsKappaPathComplete κ H := by
  rcases hG with ⟨l, a, b, hl, ha, hb, ⟨f⟩⟩; exact ⟨l, a, b, hl, ha, hb, ⟨f.comp e.symm⟩⟩

/-- Every finite `κ`-connected path-complete graph has order at least `2 * κ + 2`. -/
theorem IsKappaPathComplete.two_mul_add_two_le_card {κ : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : IsKappaPathComplete κ G) : 2 * κ + 2 ≤ Fintype.card V := by
  rcases hG with ⟨l, a, b, hl, ha, hb, ⟨e⟩⟩
  rw [Fintype.card_congr e.toEquiv]; exact two_mul_add_two_le_card_kappaPathCompleteVerts hl ha hb

/-- `kappaPathCompleteGraph κ l a b` is `κ`-vertex-connected for valid parameters. -/
theorem isVertexConnected_kappaPathCompleteGraph {κ l a b : ℕ}
    (hκ : 1 ≤ κ) (hl : 1 ≤ l) (ha : κ ≤ a) (hb : 1 ≤ b) :
    (kappaPathCompleteGraph κ l a b).IsVertexConnected κ := by
  rw [kappaPathCompleteGraph_def, cliqueListSeqSum_def]
  refine isVertexConnected_cliqueSeqSum (by simp) (blocks_pos hκ ha hb) ?_ (fun i hi0 hik ↦ ?_)
  · rw [← card_cliqueSeqSum_verts]; change κ + 1 ≤ Fintype.card (kpVerts κ l a b)
    have := two_mul_add_two_le_card_kappaPathCompleteVerts hl ha hb; omega
  · rw [Fin.getElem_fin, getElem_kappaBlocks _ _ _ _ i.val i.isLt]
    have hik' : i.val + 1 < l + 3 := by simpa using hik
    by_cases hil : i.val ≤ l
    · rw [blockAt_mid hi0 hil]
    · rw [show i.val = l + 1 by omega]; simp [blockAt, ha]

/-- Every graph satisfying `IsKappaPathComplete κ` (`1 ≤ κ`) is `κ`-vertex-connected. -/
theorem IsKappaPathComplete.isVertexConnected {κ : ℕ} {V : Type*} {G : SimpleGraph V}
    (hκ : 1 ≤ κ) (hG : IsKappaPathComplete κ G) : G.IsVertexConnected κ := by
  rcases hG with ⟨l, a, b, hl, ha, hb, ⟨e⟩⟩
  exact e.isVertexConnected_iff.mp (isVertexConnected_kappaPathCompleteGraph hκ hl ha hb)

/-- Every graph satisfying `IsKappaPathComplete κ` (`1 ≤ κ`) is connected. -/
theorem IsKappaPathComplete.connected {κ : ℕ} {V : Type*} {G : SimpleGraph V}
    (hκ : 1 ≤ κ) (hG : IsKappaPathComplete κ G) : G.Connected :=
  (hG.isVertexConnected hκ).connected (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hκ))

private lemma two_mul_choose_two (k : ℕ) : 2 * k.choose 2 = k * (k - 1) := by
  rw [Nat.choose_two_right]; rcases Nat.even_or_odd k with ⟨q, hq⟩ | ⟨q, hq⟩
  · exact Nat.mul_div_cancel' ⟨q * (k - 1), by rw [hq]; ring⟩
  · exact Nat.mul_div_cancel' ⟨k * q, by rw [hq, Nat.add_sub_cancel]; ring⟩
private lemma cast_two_mul_choose_two (k : ℕ) :
    (2 : ℤ) * (k.choose 2 : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by
  have h := congrArg (Nat.cast (R := ℤ)) (two_mul_choose_two k)
  rcases Nat.eq_zero_or_pos k with rfl | hk <;> [simp at h ⊢; (push_cast [hk] at h; linarith)]
private lemma two_mul_card_edgeFinset_int {κ l a b : ℕ} (hl : 1 ≤ l) :
    (2 : ℤ) * ((kpGraph κ l a b).edgeFinset.card : ℤ) =
      (κ : ℤ) * ((l : ℤ) - 1) * (3 * (κ : ℤ) - 1) + 2 * (κ : ℤ) +
        ((a : ℤ) + (b : ℤ) + (κ : ℤ)) * ((a : ℤ) + (b : ℤ) + (κ : ℤ) - 1) -
        2 * (b : ℤ) * (κ : ℤ) := by
  let L := kpBlocks κ l a b
  have hcard : (kpGraph κ l a b).edgeFinset.card = (∑ i : Fin L.length, L[i].choose 2) +
      ∑ i : Fin (L.length - 1),
        L[i.val]'(by have := i.isLt; omega) * L[i.val + 1]'(by have := i.isLt; omega) := by
    classical
    have e : kpGraph κ l a b ≃g cliqueListSeqSum L :=
      ⟨Equiv.refl _, by rw [kappaPathCompleteGraph_def]; intro _ _; rfl⟩
    rw [e.card_edgeFinset_eq, card_edgeFinset_cliqueListSeqSum]
  have hs1 : 2 * (∑ i : Fin L.length, L[i].choose 2) =
      l * (κ * (κ - 1)) + a * (a - 1) + b * (b - 1) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ ↦ two_mul_choose_two L[i],
      sum_fin_kappaBlocks κ l a b (fun _ s ↦ s * (s - 1)), Finset.sum_const, Finset.card_range,
      smul_eq_mul]; ring
  have hs2 : (∑ i : Fin (L.length - 1),
      L[i.val]'(by have := i.isLt; omega) * L[i.val + 1]'(by have := i.isLt; omega)) =
      (l - 1) * (κ * κ) + κ + κ * a + a * b := by
    calc _ = ∑ i : Fin (L.length - 1), blockAt κ l a b i.val * blockAt κ l a b (i.val + 1) :=
          Finset.sum_congr rfl fun i _ ↦ by
            have hi : i.val + 1 < (kpBlocks κ l a b).length := by simpa [L] using i.isLt
            dsimp [L]; rw [getElem_kappaBlocks κ l a b i.val (by omega),
              getElem_kappaBlocks κ l a b (i.val + 1) hi]
      _ = ∑ i ∈ Finset.range ((l - 1) + 3), blockAt κ l a b i * blockAt κ l a b (i + 1) := by
          rw [Fin.sum_univ_eq_sum_range (fun i ↦ blockAt κ l a b i * blockAt κ l a b (i + 1)),
            show L.length - 1 = (l - 1) + 3 by dsimp [L]; simp; omega]
      _ = _ := by
          rw [sum_range_add_three]
          have hm : (∑ j ∈ Finset.range (l - 1),
              blockAt κ l a b (j + 1) * blockAt κ l a b (j + 1 + 1)) =
              ∑ _j ∈ Finset.range (l - 1), κ * κ := Finset.sum_congr rfl fun j hj ↦ by
            have := Finset.mem_range.mp hj
            rw [blockAt_mid (by omega) (by omega), blockAt_mid (by omega) (by omega)]
          rw [hm, Finset.sum_const, Finset.card_range, smul_eq_mul,
            blockAt_mid (i := 1) (by omega) hl, show l - 1 + 1 = l by omega,
            show l - 1 + 2 = l + 1 by omega, blockAt_mid hl (le_refl l)]
          have hb1 : blockAt κ l a b 0 = 1 := rfl
          have hba : blockAt κ l a b (l + 1) = a := by simp [blockAt]
          have hbb : blockAt κ l a b (l + 1 + 1) = b := by
            simp [blockAt, show ¬ (l + 1 + 1 ≤ l) by omega]
          rw [hb1, hba, hbb]; ring
  have hraw : ((2 * (kpGraph κ l a b).edgeFinset.card : ℕ) : ℤ) =
      ((l * (κ * (κ - 1)) + a * (a - 1) + b * (b - 1) +
        2 * ((l - 1) * (κ * κ) + κ + κ * a + a * b) : ℕ) : ℤ) := by rw [hcard, mul_add, hs1, hs2]
  have hsub : ∀ x : ℕ, (x : ℤ) * ((x - 1 : ℕ) : ℤ) = (x : ℤ) * ((x : ℤ) - 1) := fun x ↦ by
    rcases Nat.eq_zero_or_pos x with rfl | h <;> [simp; (rw [Nat.cast_sub h]; simp)]
  push_cast [Nat.cast_sub hl] at hraw; rw [hsub κ, hsub a, hsub b] at hraw; linarith

/-- Exact doubled edge count of `kappaPathCompleteGraph κ l a b` (`1 ≤ l`). -/
theorem two_mul_card_edgeFinset_kappaPathCompleteGraph {κ l a b : ℕ} (hl : 1 ≤ l) :
    2 * (kappaPathCompleteGraph κ l a b).edgeFinset.card =
      κ * (l - 1) * (3 * κ - 1) + 2 * κ + (a + b + κ) * (a + b + κ - 1) - 2 * b * κ := by
  have hz := two_mul_card_edgeFinset_int (κ := κ) (l := l) (a := a) (b := b) hl
  let R := κ * (l - 1) * (3 * κ - 1) + 2 * κ + (a + b + κ) * (a + b + κ - 1)
  have hR : ((R : ℕ) : ℤ) = (κ : ℤ) * ((l : ℤ) - 1) * (3 * (κ : ℤ) - 1) + 2 * (κ : ℤ) +
      ((a : ℤ) + (b : ℤ) + (κ : ℤ)) * ((a : ℤ) + (b : ℤ) + (κ : ℤ) - 1) := by
    dsimp [R]; rcases Nat.eq_zero_or_pos κ with rfl | hκ
    · rcases Nat.eq_zero_or_pos (a + b) with _ | _
      · rw [show a = 0 by omega, show b = 0 by omega]; simp
      · push_cast [Nat.cast_sub (show 1 ≤ a + b + 0 by omega)]; ring
    · push_cast [hl, show 1 ≤ 3 * κ by omega, show 1 ≤ a + b + κ by omega]; ring
  rw [← hR, show 2 * (b : ℤ) * (κ : ℤ) = ((2 * b * κ : ℕ) : ℤ) by push_cast; ring] at hz
  have hle : 2 * b * κ ≤ R := by omega
  change 2 * _ = R - 2 * b * κ; omega

private lemma maxTransmission_eq_zero_and_block_eq_one {κ l a b : ℕ}
    (hκ : 1 ≤ κ) (_hl : 1 ≤ l) (ha : κ ≤ a) (hb : 1 ≤ b) :
    2 * (kpGraph κ l a b).maxTransmission = κ * l * (l + 1) + 2 * (l + 1) * (a + b) + 2 * b ∧
      ∀ w : kpVerts κ l a b,
        (kpGraph κ l a b).transmission w = (kpGraph κ l a b).maxTransmission →
        (kpBlocks κ l a b)[w.1] = 1 := by
  have hbs := blocks_pos (l := l) hκ ha hb
  have htr0 : ∀ u : kpVerts κ l a b, u.1.val = 0 →
      (kpGraph κ l a b).transmission u = ∑ j : Fin _, j.val * (kpBlocks κ l a b)[j] :=
    fun ⟨ru, _⟩ hu ↦ by
      dsimp only at hu
      rw [kappaPathCompleteGraph_def, cliqueListSeqSum_def, transmission_cliqueSeqSum hbs]
      have hb0 : (kpBlocks κ l a b)[ru] = 1 := by
        rw [Fin.getElem_fin, getElem_kappaBlocks _ _ _ _ ru.val ru.isLt, hu]; rfl
      rw [hb0, Nat.sub_self, zero_add]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hu]; simp
  have h2s0 : 2 * (∑ j : Fin _, j.val * (kpBlocks κ l a b)[j]) =
      κ * l * (l + 1) + 2 * (l + 1) * (a + b) + 2 * b := by
    have hr : ∀ m : ℕ, 2 * ∑ j ∈ Finset.range m, (j + 1) = m * (m + 1) := fun m ↦ by
      induction m with | zero => simp | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
    rw [sum_fin_kappaBlocks κ l a b (fun i s ↦ i * s)]
    linarith [show 2 * (∑ j ∈ Finset.range l, (j + 1) * κ) = κ * l * (l + 1) by
      rw [← Finset.sum_mul, ← mul_assoc, hr l]; ring]
  let v0 : kpVerts κ l a b := ⟨⟨0, by simp⟩, ⟨0, hbs _⟩⟩
  have hcheck : ∀ w : kpVerts κ l a b,
      (kpGraph κ l a b).transmission w = (kpGraph κ l a b).maxTransmission →
      (kpGraph κ l a b).maxTransmission = (kpGraph κ l a b).transmission v0 ∧
        (kpBlocks κ l a b)[w.1] = 1 := fun w hw ↦ by
    have hw' : (cliqueSeqSum fun i : Fin _ ↦ (kpBlocks κ l a b)[i]).transmission w =
        (cliqueSeqSum fun i : Fin _ ↦ (kpBlocks κ l a b)[i]).maxTransmission := by
      simpa [kappaPathCompleteGraph_def, cliqueListSeqSum_def] using hw
    have hle0 := (kpGraph κ l a b).transmission_le_maxTransmission v0
    rcases fst_eq_zero_or_eq_sub_one_of_transmission_eq_maxTransmission hbs hw' with hw0 | hwk
    · have := htr0 w hw0; have := htr0 v0 rfl
      exact ⟨by omega,
        by rw [Fin.getElem_fin, getElem_kappaBlocks _ _ _ _ w.1.val w.1.isLt, hw0]; rfl⟩
    · have hlen := length_kappaPathCompleteBlocks κ l a b
      have hw_last : w.1.val = l + 2 := by omega
      have hLb : (kpBlocks κ l a b)[w.1] = b := by
        rw [Fin.getElem_fin, getElem_kappaBlocks _ _ _ _ w.1.val w.1.isLt, hw_last]
        simp [blockAt, show ¬ (l + 2 ≤ l) by omega]
      have htr_w : (kpGraph κ l a b).transmission w =
          (b - 1) + ∑ j : Fin _, (l + 2 - j.val) * (kpBlocks κ l a b)[j] := by
        rcases w with ⟨rw, _⟩; dsimp only at hw_last hLb
        rw [kappaPathCompleteGraph_def, cliqueListSeqSum_def, transmission_cliqueSeqSum hbs, hLb]
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj : j.val < l + 3 := by simpa using j.isLt
        rw [hw_last, show Int.natAbs ((j.val : ℤ) - ((l + 2 : ℕ) : ℤ)) = l + 2 - j.val by omega]
      have htot : (∑ j : Fin _, (l + 2 - j.val) * (kpBlocks κ l a b)[j]) +
          (∑ j : Fin _, j.val * (kpBlocks κ l a b)[j]) = (l + 2) * (1 + l * κ + a + b) := by
        rw [← Finset.sum_add_distrib]
        calc _ = ∑ j : Fin _, (l + 2) * (kpBlocks κ l a b)[j] := Finset.sum_congr rfl fun j _ ↦ by
              have hj : j.val < l + 3 := by simpa using j.isLt
              rw [← add_mul, Nat.sub_add_cancel (by omega)]
          _ = _ := by
              rw [sum_fin_kappaBlocks κ l a b (fun _ s ↦ (l + 2) * s), Finset.sum_const,
                Finset.card_range, smul_eq_mul]; ring
      have hsum : (kpGraph κ l a b).transmission w + (kpGraph κ l a b).transmission v0 =
          (b - 1) + (l + 2) * (1 + l * κ + a + b) := by rw [htr_w, htr0 v0 rfl, add_assoc, htot]
      have h2v0 : 2 * (kpGraph κ l a b).transmission v0 =
          κ * l * (l + 1) + 2 * (l + 1) * (a + b) + 2 * b := by rw [htr0 v0 rfl, h2s0]
      have hrel : (kpGraph κ l a b).transmission w + l * (a - κ) + (l + 1) * (b - 1) =
          (kpGraph κ l a b).transmission v0 := by zify [ha, hb] at hsum h2v0 ⊢; linarith
      have hb1 : b = 1 := by
        rcases mul_eq_zero.mp (show (l + 1) * (b - 1) = 0 by omega) with h | h <;> omega
      exact ⟨by omega, by rw [hLb, hb1]⟩
  have : Nonempty (kpVerts κ l a b) := ⟨v0⟩
  obtain ⟨w, hw⟩ := (kpGraph κ l a b).exists_transmission_eq_maxTransmission
  exact ⟨by rw [(hcheck w hw).1, htr0 v0 rfl, h2s0], fun u hu ↦ (hcheck u hu).2⟩

/-- Exact doubled maximum transmission of `kappaPathCompleteGraph κ l a b`. -/
theorem two_mul_maxTransmission_kappaPathCompleteGraph {κ l a b : ℕ}
    (hκ : 1 ≤ κ) (hl : 1 ≤ l) (ha : κ ≤ a) (hb : 1 ≤ b) :
    2 * (kappaPathCompleteGraph κ l a b).maxTransmission =
      κ * l * (l + 1) + 2 * (l + 1) * (a + b) + 2 * b :=
  (maxTransmission_eq_zero_and_block_eq_one hκ hl ha hb).1

/-- Exact linear evaluation of `(kappaPathCompleteGraph κ l a b).remoteness` (Corollary 3.4). -/
theorem remoteness_kappaPathCompleteGraph {κ l a b : ℕ}
    (hκ : 1 ≤ κ) (hl : 1 ≤ l) (ha : κ ≤ a) (hb : 1 ≤ b) :
    let n := 1 + l * κ + a + b; let m := (kappaPathCompleteGraph κ l a b).edgeFinset.card
    (kappaPathCompleteGraph κ l a b).remoteness =
      (n : ℝ) / (2 * (κ : ℝ)) + 2 - 1 / (κ : ℝ) - ((κ : ℝ) - 1) / ((n : ℝ) - 1) -
        (m : ℝ) / ((κ : ℝ) * ((n : ℝ) - 1)) := by
  intro n m; rw [remoteness_def, card_kappaPathCompleteVerts]
  change ((kpGraph κ l a b).maxTransmission : ℝ) / ((n : ℝ) - 1) = _
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (show 4 ≤ n by dsimp [n]; have := Nat.mul_le_mul hl hκ; omega)
  have htr : (2 : ℝ) * ((kpGraph κ l a b).maxTransmission : ℝ) =
      (κ : ℝ) * (l : ℝ) * ((l : ℝ) + 1) + 2 * ((l : ℝ) + 1) * ((a : ℝ) + (b : ℝ)) + 2 * (b : ℝ) :=
    by exact_mod_cast two_mul_maxTransmission_kappaPathCompleteGraph hκ hl ha hb
  have hm2 : (2 : ℝ) * (m : ℝ) = (κ : ℝ) * ((l : ℝ) - 1) * (3 * (κ : ℝ) - 1) + 2 * (κ : ℝ) +
      ((a : ℝ) + (b : ℝ) + (κ : ℝ)) * ((a : ℝ) + (b : ℝ) + (κ : ℝ) - 1) - 2 * (b : ℝ) * (κ : ℝ) :=
    by exact_mod_cast two_mul_card_edgeFinset_int hl
  have hn_eq : (n : ℝ) = 1 + (l : ℝ) * (κ : ℝ) + (a : ℝ) + (b : ℝ) := by dsimp [n]; push_cast; ring
  have hid : (κ : ℝ) * ((2 : ℝ) * ((kpGraph κ l a b).maxTransmission : ℝ)) =
      (n : ℝ) * ((n : ℝ) - 1) + 4 * (κ : ℝ) * ((n : ℝ) - 1) - 2 * ((n : ℝ) - 1) -
        2 * (κ : ℝ) * ((κ : ℝ) - 1) - (2 : ℝ) * (m : ℝ) := by rw [htr, hm2, hn_eq]; ring
  field_simp [show (κ : ℝ) ≠ 0 by positivity, show (n : ℝ) - 1 ≠ 0 by linarith]; linarith [hid]

/-- Exact linear remoteness formula for any finite graph satisfying `IsKappaPathComplete κ`. -/
theorem IsKappaPathComplete.remoteness_eq {κ : ℕ} {V : Type*} [Fintype V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (hκ : 1 ≤ κ) (hH : IsKappaPathComplete κ H) :
    H.remoteness = (Fintype.card V : ℝ) / (2 * (κ : ℝ)) + 2 - 1 / (κ : ℝ) -
      ((κ : ℝ) - 1) / ((Fintype.card V : ℝ) - 1) -
      (H.edgeFinset.card : ℝ) / ((κ : ℝ) * ((Fintype.card V : ℝ) - 1)) := by
  rcases hH with ⟨l, a, b, hl, ha, hb, ⟨e⟩⟩
  rw [e.remoteness_eq, Fintype.card_congr e.toEquiv, card_kappaPathCompleteVerts,
    e.card_edgeFinset_eq]
  exact remoteness_kappaPathCompleteGraph hκ hl ha hb

/-! ### 2. Lemma 3.2(a): Strict Remoteness Drop Upon Edge Addition -/

/-- Lemma 3.2(a) (supergraph form, `arXiv:2405.15058v1`): strictly adding edges strictly decreases
remoteness on `κ`-connected path-complete graphs. -/
theorem IsKappaPathComplete.remoteness_lt_of_lt {κ : ℕ} {V : Type*} [Fintype V]
    {H H' : SimpleGraph V} (hκ : 1 ≤ κ) (hH : IsKappaPathComplete κ H)
    (hle : H ≤ H') (hne : H ≠ H') : H'.remoteness < H.remoteness := by
  rcases hH with ⟨l, a, b, hl, ha, hb, ⟨e⟩⟩
  let L := kpBlocks κ l a b; let G0 := kpGraph κ l a b
  let G1 : SimpleGraph (kpVerts κ l a b) := H'.comap e.toEquiv.symm
  have hG0_eq : G0 = cliqueSeqSum fun i : Fin L.length ↦ L[i] :=
    (kappaPathCompleteGraph_def κ l a b).trans (cliqueListSeqSum_def L)
  have hmax : ∀ w : kpVerts κ l a b,
      (cliqueSeqSum fun i : Fin L.length ↦ L[i]).transmission w =
        (cliqueSeqSum fun i : Fin L.length ↦ L[i]).maxTransmission → L[w.1] = 1 := fun w hw ↦
    (maxTransmission_eq_zero_and_block_eq_one hκ hl ha hb).2 w
      (by change G0.transmission w = G0.maxTransmission; rwa [hG0_eq])
  have hG01 : G0 ≤ G1 := fun x y hxy ↦ hle (e.symm.map_adj_iff.mpr hxy)
  have hne01 : G0 ≠ G1 := fun heq ↦ hne <| by
    ext u v
    calc H.Adj u v ↔ G0.Adj (e u) (e v) := e.map_adj_iff.symm
      _ ↔ G1.Adj (e u) (e v) := by rw [heq]
      _ ↔ H'.Adj u v := by change H'.Adj (e.symm (e u)) (e.symm (e v)) ↔ _; simp
  have hdrop := @cliqueSeqSum_remoteness_lt_of_addEdge L.length (fun i ↦ L[i]) (by simp [L])
    (blocks_pos hκ ha hb) hmax G1 (hG0_eq ▸ hG01) (hG0_eq ▸ hne01)
  rw [← hG0_eq] at hdrop
  linarith [e.remoteness_eq, (SimpleGraph.Iso.comap e.toEquiv.symm H').remoteness_eq]

/-- Lemma 3.2(a) (`\label{la:size-vs-remoteness-in-kappa-connected-pc}`, `arXiv:2405.15058v1`). -/
theorem IsKappaPathComplete.remoteness_addEdge_lt {κ : ℕ} {V : Type*} [Fintype V]
    {H : SimpleGraph V} (hκ : 1 ≤ κ) (hH : IsKappaPathComplete κ H)
    {u v : V} (huv : u ≠ v) (hadj : ¬ H.Adj u v) :
    (H ⊔ SimpleGraph.edge u v).remoteness < H.remoteness := by
  refine hH.remoteness_lt_of_lt hκ le_sup_left fun heq ↦ hadj ?_
  have hmem : (H ⊔ SimpleGraph.edge u v).Adj u v := by simp [SimpleGraph.edge, huv]
  rwa [← heq] at hmem

/-! ### 3. Lemma 3.2(b): Size-Remoteness Anti-Monotonicity and Uniqueness by Size -/

private def edgeDefect (κ l a b : ℕ) : ℕ := (l - 1) * (a - κ + b) + l.choose 2 * κ + (b - 1)
private lemma card_edgeFinset_add_defect {κ l a b : ℕ}
    (_hκ : 1 ≤ κ) (hl : 1 ≤ l) (ha : κ ≤ a) (hb : 1 ≤ b) :
    (kpGraph κ l a b).edgeFinset.card + κ * edgeDefect κ l a b = (1 + l * κ + a + b - 1).choose 2 :=
  by
  let N := l * κ + a + b
  have hm := two_mul_card_edgeFinset_int (κ := κ) (a := a) (b := b) hl
  have hcN := cast_two_mul_choose_two N; have hcl := cast_two_mul_choose_two l
  rw [show 1 + l * κ + a + b - 1 = N by dsimp [N]; omega]
  have hN_eq : (N : ℤ) = (l : ℤ) * (κ : ℤ) + (a : ℤ) + (b : ℤ) := by dsimp [N]
  suffices (2 : ℤ) * ((kpGraph κ l a b).edgeFinset.card : ℤ) +
      (2 : ℤ) * ((κ : ℤ) * (edgeDefect κ l a b : ℤ)) = (2 : ℤ) * (N.choose 2 : ℤ) by omega
  dsimp [edgeDefect]; push_cast [hl, ha, hb]
  have h2l : (2 : ℤ) * ((κ : ℤ) * ((l.choose 2 : ℤ) * (κ : ℤ))) =
      ((2 : ℤ) * (l.choose 2 : ℤ)) * (κ : ℤ) ^ 2 := by ring
  rw [hm, hcN, hN_eq]; linarith [h2l, show ((2 : ℤ) * (l.choose 2 : ℤ)) * (κ : ℤ) ^ 2 =
    ((l : ℤ) * ((l : ℤ) - 1)) * (κ : ℤ) ^ 2 by rw [hcl], show
    (κ : ℤ) * ((l : ℤ) - 1) * (3 * (κ : ℤ) - 1) + 2 * (κ : ℤ) +
      ((a : ℤ) + (b : ℤ) + (κ : ℤ)) * ((a : ℤ) + (b : ℤ) + (κ : ℤ) - 1) - 2 * (b : ℤ) * (κ : ℤ) +
      (2 * (κ : ℤ) * ((l : ℤ) - 1) * ((a : ℤ) - (κ : ℤ) + (b : ℤ)) +
        ((l : ℤ) * ((l : ℤ) - 1)) * (κ : ℤ) ^ 2 + 2 * (κ : ℤ) * ((b : ℤ) - 1)) =
      ((l : ℤ) * (κ : ℤ) + (a : ℤ) + (b : ℤ)) *
        ((l : ℤ) * (κ : ℤ) + (a : ℤ) + (b : ℤ) - 1) by ring]
private lemma card_edgeFinset_one_one {n κ : ℕ} (hκ : 1 ≤ κ) (hn : 2 * κ + 2 ≤ n) :
    (kpGraph κ 1 (n - 2 - κ) 1).edgeFinset.card = (n - 1).choose 2 := by
  have h := card_edgeFinset_add_defect hκ (le_refl 1) (show κ ≤ n - 2 - κ by omega) (le_refl 1)
  rw [show 1 + 1 * κ + (n - 2 - κ) + 1 - 1 = n - 1 by omega] at h; simpa [edgeDefect] using h
private lemma card_edgeFinset_le_choose_two {κ l a b : ℕ}
    (hκ : 1 ≤ κ) (hl : 1 ≤ l) (ha : κ ≤ a) (hb : 1 ≤ b) :
    (kpGraph κ l a b).edgeFinset.card ≤ (1 + l * κ + a + b - 1).choose 2 := by
  have := card_edgeFinset_add_defect hκ hl ha hb; omega

/-- `(kappaPathCompleteGraph κ l a b).edgeFinset.card ≡ (n - 1).choose 2 [MOD κ]`. -/
theorem card_edgeFinset_kappaPathCompleteGraph_mod {κ l a b : ℕ}
    (hκ : 1 ≤ κ) (hl : 1 ≤ l) (ha : κ ≤ a) (hb : 1 ≤ b) :
    (kappaPathCompleteGraph κ l a b).edgeFinset.card ≡
      (1 + l * κ + a + b - 1).choose 2 [MOD κ] := by
  rw [← card_edgeFinset_add_defect hκ hl ha hb, Nat.ModEq, mul_comm κ, Nat.add_mul_mod_self_right]

private lemma card_edgeFinset_lt_of_lex {n κ l a b l' a' b' : ℕ}
    (hκ : 1 ≤ κ) (hl : 1 ≤ l) (ha : κ ≤ a) (hb : 1 ≤ b) (hl' : 1 ≤ l') (ha' : κ ≤ a')
    (hb' : 1 ≤ b') (hn : 1 + l * κ + a + b = n) (hn' : 1 + l' * κ + a' + b' = n)
    (hlex : l < l' ∨ (l = l' ∧ b < b')) :
    (kpGraph κ l' a' b').edgeFinset.card + κ ≤ (kpGraph κ l a b).edgeFinset.card := by
  have hd := card_edgeFinset_add_defect hκ hl ha hb
  have hd' := card_edgeFinset_add_defect hκ hl' ha' hb'
  rw [hn] at hd; rw [hn'] at hd'
  suffices edgeDefect κ l a b + 1 ≤ edgeDefect κ l' a' b' by
    have := Nat.mul_le_mul_left κ this; linarith [mul_add κ (edgeDefect κ l a b) 1]
  dsimp [edgeDefect]; rcases hlex with hll | ⟨rfl, hbb⟩
  · let t := l' - l - 1; have hl'_eq : l' = l + 1 + t := by dsimp [t]; omega
    have hab : a - κ + b = (t + 1) * κ + (a' - κ + b') := by
      have h1 : l * κ + a + b = (l + 1 + t) * κ + a' + b' := by rw [← hl'_eq]; omega
      have : a + b = (t + 1) * κ + a' + b' := by
        linarith [show (l + 1 + t) * κ = l * κ + (t + 1) * κ by ring]
      omega
    have hlt1 : (l - 1) * (a - κ + b) + (b - 1) < l * (t + 1) * κ + l * (a' - κ + b') := by
      have h1 : (l - 1) * (a - κ + b) + (b - 1) < (l - 1 + 1) * (a - κ + b) := by
        rw [add_mul, one_mul]; omega
      rw [Nat.sub_add_cancel hl] at h1; rw [hab] at h1 ⊢
      linarith [show l * ((t + 1) * κ + (a' - κ + b')) =
        l * (t + 1) * κ + l * (a' - κ + b') by ring]
    have hch : l.choose 2 + l * (t + 1) ≤ l'.choose 2 := by
      have hc1 := two_mul_choose_two l; have hc2 := two_mul_choose_two l'
      rw [hl'_eq, show l + 1 + t - 1 = l + t by omega] at hc2
      rw [hl'_eq]; zify [hl] at hc1 hc2 ⊢; nlinarith
    have := Nat.mul_le_mul_right (a' - κ + b') (show l ≤ l' - 1 by omega)
    have := Nat.mul_le_mul_right κ hch; linarith [add_mul (l.choose 2) (l * (t + 1)) κ]
  · rw [show a - κ + b = a' - κ + b' by omega]; omega
private lemma remoteness_lt_of_card_edgeFinset_lt {κ : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    {H : SimpleGraph V} {H' : SimpleGraph W} [DecidableRel H.Adj] [DecidableRel H'.Adj]
    (hκ : 1 ≤ κ) (hH : IsKappaPathComplete κ H) (hH' : IsKappaPathComplete κ H')
    (hcard : Fintype.card V = Fintype.card W) (hedge : H.edgeFinset.card < H'.edgeFinset.card) :
    H'.remoteness < H.remoteness := by
  have hn : (4 : ℝ) ≤ (Fintype.card V : ℝ) := by
    have := hH.two_mul_add_two_le_card; exact_mod_cast (show 4 ≤ Fintype.card V by omega)
  have hden : (0 : ℝ) < (κ : ℝ) * ((Fintype.card V : ℝ) - 1) :=
    mul_pos (by positivity) (by linarith)
  rw [hH.remoteness_eq hκ, hH'.remoteness_eq hκ, ← hcard]
  linarith [div_lt_div_of_pos_right (by exact_mod_cast hedge :
    (H.edgeFinset.card : ℝ) < (H'.edgeFinset.card : ℝ)) hden]

/-- Lemma 3.2(b) (`\label{la:size-vs-remoteness-in-kappa-connected-pc}`, `arXiv:2405.15058v1`):
non-isomorphic `κ`-connected path-complete graphs of equal order have opposite size and remoteness
strict inequalities. -/
theorem IsKappaPathComplete.card_edgeFinset_lt_and_remoteness_gt_or_symm {κ : ℕ} {V W : Type*}
    [Fintype V] [Fintype W] {H : SimpleGraph V} {H' : SimpleGraph W}
    [DecidableRel H.Adj] [DecidableRel H'.Adj] (hκ : 1 ≤ κ)
    (hH : IsKappaPathComplete κ H) (hH' : IsKappaPathComplete κ H')
    (hcard : Fintype.card V = Fintype.card W) (hne : ¬ Nonempty (H ≃g H')) :
    (H.edgeFinset.card < H'.edgeFinset.card ∧ H'.remoteness < H.remoteness) ∨
      (H'.edgeFinset.card < H.edgeFinset.card ∧ H.remoteness < H'.remoteness) := by
  rcases hH with ⟨l, a, b, hl, ha, hb, ⟨e⟩⟩; rcases hH' with ⟨l', a', b', hl', ha', hb', ⟨e'⟩⟩
  have hH0 : IsKappaPathComplete κ H := ⟨l, a, b, hl, ha, hb, ⟨e⟩⟩
  have hH0' : IsKappaPathComplete κ H' := ⟨l', a', b', hl', ha', hb', ⟨e'⟩⟩
  have hn : 1 + l * κ + a + b = Fintype.card V := by
    rw [Fintype.card_congr e.toEquiv, card_kappaPathCompleteVerts]
  have hn' : 1 + l' * κ + a' + b' = Fintype.card V := by
    rw [hcard, Fintype.card_congr e'.toEquiv, card_kappaPathCompleteVerts]
  have hne_lb : ¬ (l = l' ∧ b = b') := by
    rintro ⟨rfl, rfl⟩; obtain rfl : a = a' := by omega
    exact hne ⟨e'.symm.comp e⟩
  rcases (by omega : (l < l' ∨ (l = l' ∧ b < b')) ∨ (l' < l ∨ (l' = l ∧ b' < b))) with h1 | h2
  · have := card_edgeFinset_lt_of_lex hκ hl ha hb hl' ha' hb' hn hn' h1
    have hedge : H'.edgeFinset.card < H.edgeFinset.card := by
      rw [e.card_edgeFinset_eq, e'.card_edgeFinset_eq]; omega
    exact Or.inr ⟨hedge, remoteness_lt_of_card_edgeFinset_lt hκ hH0' hH0 hcard.symm hedge⟩
  · have := card_edgeFinset_lt_of_lex hκ hl' ha' hb' hl ha hb hn' hn h2
    have hedge : H.edgeFinset.card < H'.edgeFinset.card := by
      rw [e.card_edgeFinset_eq, e'.card_edgeFinset_eq]; omega
    exact Or.inl ⟨hedge, remoteness_lt_of_card_edgeFinset_lt hκ hH0 hH0' hcard hedge⟩

/-- Equal order and equal size imply isomorphism for `κ`-connected path-complete graphs. -/
theorem IsKappaPathComplete.iso_of_card_edgeFinset_eq {κ : ℕ} {V W : Type*}
    [Fintype V] [Fintype W] {H : SimpleGraph V} {H' : SimpleGraph W}
    [DecidableRel H.Adj] [DecidableRel H'.Adj] (hκ : 1 ≤ κ)
    (hH : IsKappaPathComplete κ H) (hH' : IsKappaPathComplete κ H')
    (hcard : Fintype.card V = Fintype.card W) (hedge : H.edgeFinset.card = H'.edgeFinset.card) :
    Nonempty (H ≃g H') := by
  by_contra hne
  rcases hH.card_edgeFinset_lt_and_remoteness_gt_or_symm hκ hH' hcard hne with ⟨h, _⟩ | ⟨h, _⟩ <;>
    omega

/-! ### 4. Lemma 3.2(c): Existence Criterion and Source Erratum Counterexample -/

/-- Unique integer `b ∈ {1, …, κ}` congruent to `n - 1` modulo `κ` (Lemma 3.2(c)). -/
def kappaModResidue (n κ : ℕ) : ℕ := (n - 1 + κ - 1) % κ + 1

/-- Definitional unfolding of `kappaModResidue`. -/
theorem kappaModResidue_def (n κ : ℕ) : kappaModResidue n κ = (n - 1 + κ - 1) % κ + 1 := by rfl

/-- `kappaModResidue n κ ∈ {1, …, κ}` and `kappaModResidue n κ ≡ n - 1 [MOD κ]` for `1 ≤ κ`. -/
theorem kappaModResidue_spec {n κ : ℕ} (hκ : 1 ≤ κ) :
    1 ≤ kappaModResidue n κ ∧ kappaModResidue n κ ≤ κ ∧ kappaModResidue n κ ≡ n - 1 [MOD κ] := by
  rw [kappaModResidue_def]; refine ⟨by omega, by have := Nat.mod_lt (n - 1 + κ - 1) hκ; omega, ?_⟩
  rw [Nat.ModEq]; have := Nat.div_add_mod (n - 1 + κ - 1) κ
  have hrew : (n - 1 + κ - 1) % κ + 1 + κ * ((n - 1 + κ - 1) / κ) = (n - 1) + κ * 1 := by omega
  simpa [Nat.add_mul_mod_self_left] using congrArg (· % κ) hrew

/-- Uniqueness of `b ∈ {1, …, κ}` with `b ≡ n - 1 [MOD κ]`. -/
theorem eq_kappaModResidue_of_modEq {n κ b : ℕ} (hκ : 1 ≤ κ)
    (hb1 : 1 ≤ b) (hbκ : b ≤ κ) (hmod : b ≡ n - 1 [MOD κ]) : b = kappaModResidue n κ := by
  obtain ⟨hr1, hrκ, hrmod⟩ := kappaModResidue_spec (n := n) hκ
  have hbm : b % κ = kappaModResidue n κ % κ := hmod.trans hrmod.symm
  rcases eq_or_lt_of_le hbκ with hbeq | hblt <;> rcases eq_or_lt_of_le hrκ with hreq | hrlt
  · omega
  · rw [hbeq, Nat.mod_self, Nat.mod_eq_of_lt hrlt] at hbm; omega
  · rw [hreq, Nat.mod_self, Nat.mod_eq_of_lt hblt] at hbm; omega
  · rwa [Nat.mod_eq_of_lt hblt, Nat.mod_eq_of_lt hrlt] at hbm

private lemma dvd_sub_of_modEq {x y κ : ℕ} (hle : y ≤ x) (hmod : x ≡ y [MOD κ]) : κ ∣ x - y := by
  have heq : x % κ = y % κ := hmod; have := Nat.div_add_mod x κ; have := Nat.div_add_mod y κ
  exact ⟨x / κ - y / κ, by zify [hle, Nat.div_le_div_right hle]; linarith⟩

/-- Minimum size `(n(3κ - 1) - 2κ^2 - κ + 1 - b(κ - b)) / 2` in Lemma 3.2(c). -/
noncomputable def kappaMinSize (n κ : ℕ) : ℝ :=
  ((n : ℝ) * (3 * (κ : ℝ) - 1) - 2 * (κ : ℝ) ^ 2 - (κ : ℝ) + 1 -
    (kappaModResidue n κ : ℝ) * ((κ : ℝ) - (kappaModResidue n κ : ℝ))) / 2

/-- Definitional unfolding of `kappaMinSize`. -/
theorem kappaMinSize_def (n κ : ℕ) :
    kappaMinSize n κ = ((n : ℝ) * (3 * (κ : ℝ) - 1) - 2 * (κ : ℝ) ^ 2 - (κ : ℝ) + 1 -
      (kappaModResidue n κ : ℝ) * ((κ : ℝ) - (kappaModResidue n κ : ℝ))) / 2 := by rfl

/-- Under `1 ≤ κ` and `κ + 1 ≤ n`, `kappaMinSize n κ ≤ (n - 1).choose 2` forces `2 * κ + 2 ≤ n`. -/
theorem two_mul_add_two_le_of_kappaMinSize_le {n κ : ℕ}
    (hκ : 1 ≤ κ) (hn : κ + 1 ≤ n) (hle : kappaMinSize n κ ≤ ((n - 1).choose 2 : ℝ)) :
    2 * κ + 2 ≤ n := by
  by_contra hlt
  have hc : (2 : ℝ) * ((n - 1).choose 2 : ℝ) = ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
    have h := congrArg (Int.cast (R := ℝ)) (cast_two_mul_choose_two (n - 1))
    push_cast [Nat.cast_sub (show 1 ≤ n by omega)] at h; linarith
  rw [kappaMinSize_def] at hle; have hκr : (0 : ℝ) < (κ : ℝ) := by positivity
  rcases eq_or_lt_of_le hn with rfl | hgt
  · rw [(eq_kappaModResidue_of_modEq hκ hκ (le_refl κ) (by simp [Nat.ModEq])).symm] at hle
    push_cast at hc hle; nlinarith
  · let b0 := n - 1 - κ; have hn_eq : n = κ + 1 + b0 := by dsimp [b0]; omega
    have hb : kappaModResidue n κ = b0 := (eq_kappaModResidue_of_modEq hκ (by dsimp [b0]; omega)
      (by dsimp [b0]; omega) (by
        rw [Nat.ModEq, hn_eq, show κ + 1 + b0 - 1 = b0 + κ * 1 by omega,
          Nat.add_mul_mod_self_left])).symm
    rw [hb, hn_eq] at hle; rw [hn_eq] at hc; push_cast at hc hle; nlinarith

private lemma min_triple_kappa {n κ : ℕ} (hκ : 1 ≤ κ) (hn : 2 * κ + 2 ≤ n) :
    let b0 := kappaModResidue n κ; let l0 := (n - 1 - b0) / κ - 1
    1 ≤ l0 ∧ 1 ≤ b0 ∧ b0 ≤ κ ∧ 1 + l0 * κ + κ + b0 = n ∧
      ((kpGraph κ l0 κ b0).edgeFinset.card : ℝ) = kappaMinSize n κ := by
  intro b0 l0; obtain ⟨hb1, hbκ, hbmod⟩ := kappaModResidue_spec (n := n) hκ
  obtain ⟨q, hq⟩ := dvd_sub_of_modEq (show b0 ≤ n - 1 by omega) hbmod.symm
  have hq2 : 2 ≤ q := by
    by_contra hlt; have : κ * q ≤ κ := by nlinarith [show q ≤ 1 by omega]
    omega
  have hl0_eq : l0 = q - 1 := by dsimp [l0]; rw [hq, Nat.mul_div_cancel_left q hκ]
  have hl0_1 : 1 ≤ l0 := by omega
  have hn_sum : 1 + l0 * κ + κ + b0 = n := by
    have : l0 * κ + κ = n - 1 - b0 := by
      calc l0 * κ + κ = (l0 + 1) * κ := by ring
        _ = n - 1 - b0 := by rw [hl0_eq, Nat.sub_add_cancel (by omega), mul_comm, hq]
    omega
  refine ⟨hl0_1, hb1, hbκ, hn_sum, ?_⟩
  have hm : (2 : ℝ) * ((kpGraph κ l0 κ b0).edgeFinset.card : ℝ) =
      (κ : ℝ) * ((l0 : ℝ) - 1) * (3 * (κ : ℝ) - 1) + 2 * (κ : ℝ) +
        ((κ : ℝ) + (b0 : ℝ) + (κ : ℝ)) * ((κ : ℝ) + (b0 : ℝ) + (κ : ℝ) - 1) -
        2 * (b0 : ℝ) * (κ : ℝ) := by exact_mod_cast two_mul_card_edgeFinset_int hl0_1
  have hn_cast : (n : ℝ) = 1 + (l0 : ℝ) * (κ : ℝ) + (κ : ℝ) + (b0 : ℝ) := by
    rw [← hn_sum]; push_cast; ring
  rw [kappaMinSize_def]
  change _ = ((n : ℝ) * _ - _ - _ + 1 - (b0 : ℝ) * ((κ : ℝ) - (b0 : ℝ))) / 2; rw [hn_cast]; linarith
private lemma mem_size_bounds {κ : ℕ} {V : Type*} [Fintype V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (hκ : 1 ≤ κ) (hH : IsKappaPathComplete κ H) :
    H.edgeFinset.card ≡ (Fintype.card V - 1).choose 2 [MOD κ] ∧
      kappaMinSize (Fintype.card V) κ ≤ (H.edgeFinset.card : ℝ) ∧
      H.edgeFinset.card ≤ (Fintype.card V - 1).choose 2 := by
  rcases hH with ⟨l, a, b, hl, ha, hb, ⟨e⟩⟩; let n := Fintype.card V
  have hn_eq : 1 + l * κ + a + b = n := by
    dsimp [n]; rw [Fintype.card_congr e.toEquiv, card_kappaPathCompleteVerts]
  have := Nat.mul_le_mul_right κ hl; rw [e.card_edgeFinset_eq]
  have hmod := card_edgeFinset_kappaPathCompleteGraph_mod hκ hl ha hb
  have hub := card_edgeFinset_le_choose_two hκ hl ha hb; rw [hn_eq] at hmod hub
  obtain ⟨hl0, hb0_1, _, hn0, hmin_eq⟩ := min_triple_kappa hκ (show 2 * κ + 2 ≤ n by omega)
  set b0 := kappaModResidue n κ; set l0 := (n - 1 - b0) / κ - 1
  have hll0 : l ≤ l0 := by
    by_contra hgt; have := Nat.mul_le_mul_right κ (show l0 + 1 ≤ l by omega); nlinarith
  have hlb : (kpGraph κ l0 κ b0).edgeFinset.card ≤ (kpGraph κ l a b).edgeFinset.card := by
    rcases eq_or_lt_of_le hll0 with rfl | hlt_l
    · rcases eq_or_lt_of_le (show b ≤ b0 by omega) with rfl | hlt_b
      · rw [show a = κ by omega]
      · have := card_edgeFinset_lt_of_lex hκ hl ha hb hl0 (le_refl κ) hb0_1 hn_eq hn0
          (Or.inr ⟨rfl, hlt_b⟩); omega
    · have := card_edgeFinset_lt_of_lex hκ hl ha hb hl0 (le_refl κ) hb0_1 hn_eq hn0
        (Or.inl hlt_l); omega
  exact ⟨hmod, hmin_eq ▸ by exact_mod_cast hlb, hub⟩
private noncomputable def finKappaGraph {n κ l a b : ℕ} (hn : 1 + l * κ + a + b = n) :
    SimpleGraph (Fin n) :=
  (kpGraph κ l a b).comap (Fintype.equivFinOfCardEq (by rw [card_kappaPathCompleteVerts, hn])).symm
private lemma finKappaGraph_iso {n κ l a b : ℕ} (hn : 1 + l * κ + a + b = n) :
    Nonempty (finKappaGraph hn ≃g kpGraph κ l a b) := ⟨SimpleGraph.Iso.comap _ _⟩

private lemma exists_triple_of_defect {n κ : ℕ} (hκ : 1 ≤ κ) {d d0 : ℕ} (hd : d ≤ d0)
    (h0 : ∃ l a b, 1 ≤ l ∧ κ ≤ a ∧ 1 ≤ b ∧ 1 + l * κ + a + b = n ∧ edgeDefect κ l a b = d0) :
    ∃ l a b, 1 ≤ l ∧ κ ≤ a ∧ 1 ≤ b ∧ 1 + l * κ + a + b = n ∧ edgeDefect κ l a b = d := by
  suffices ∀ s, d + s = d0 →
      ∃ l a b, 1 ≤ l ∧ κ ≤ a ∧ 1 ≤ b ∧ 1 + l * κ + a + b = n ∧ edgeDefect κ l a b = d from
    this (d0 - d) (by omega)
  intro s; induction s generalizing d with
  | zero => intro hs; simpa [show d0 = d by omega] using h0
  | succ s ih =>
    intro hs
    obtain ⟨l, a, b, hl, ha, hb, hn, hdef⟩ := ih (d := d + 1) (by omega) (by omega)
    by_cases hb2 : 2 ≤ b
    · refine ⟨l, a + 1, b - 1, hl, by omega, by omega, by omega, ?_⟩
      dsimp [edgeDefect] at hdef ⊢; rw [show a + 1 - κ + (b - 1) = a - κ + b by omega]; omega
    · obtain rfl : b = 1 := by omega
      have hl2 : 2 ≤ l := by
        by_contra hlt; obtain rfl : l = 1 := by omega
        simp [edgeDefect] at hdef
      have hn' : 1 + (l - 1) * κ + κ + (a + 1) = n := by
        calc 1 + (l - 1) * κ + κ + (a + 1) = 1 + (l - 1 + 1) * κ + a + 1 := by ring
          _ = n := by rw [Nat.sub_add_cancel (by omega), hn]
      refine ⟨l - 1, κ, a + 1, by omega, le_refl κ, by omega, hn', ?_⟩
      have hch : l.choose 2 = (l - 1).choose 2 + (l - 1) := by
        have hc1 := cast_two_mul_choose_two l; have hc2 := cast_two_mul_choose_two (l - 1)
        zify [hl, show 1 ≤ l - 1 by omega]; nlinarith
      have hstep : edgeDefect κ l a 1 = edgeDefect κ (l - 1) κ (a + 1) + 1 := by
        dsimp [edgeDefect]; simp only [Nat.sub_self, zero_add]
        rw [hch]; zify [hl, ha, show 1 ≤ l - 1 by omega]; ring
      omega

/-- Lemma 3.2(c) (`Fin n` version). -/
theorem exists_fin_isKappaPathComplete_iff {n m κ : ℕ} (hκ : 1 ≤ κ) (hn : κ + 1 ≤ n) :
    (∃ (H : SimpleGraph (Fin n)) (_ : DecidableRel H.Adj),
      IsKappaPathComplete κ H ∧ H.edgeFinset.card = m) ↔
      m ≡ (n - 1).choose 2 [MOD κ] ∧ kappaMinSize n κ ≤ (m : ℝ) ∧ m ≤ (n - 1).choose 2 := by
  refine ⟨fun ⟨H, _, hH, hcard⟩ ↦ hcard ▸ by simpa using mem_size_bounds hκ hH, ?_⟩
  rintro ⟨hmod, hmin, hub⟩; classical
  have hn2 := two_mul_add_two_le_of_kappaMinSize_le hκ hn (hmin.trans (by exact_mod_cast hub))
  obtain ⟨hl0, hb0_1, _, hn0, hmin_eq⟩ := min_triple_kappa hκ hn2
  set b0 := kappaModResidue n κ; set l0 := (n - 1 - b0) / κ - 1
  have hm0_le : (kpGraph κ l0 κ b0).edgeFinset.card ≤ m := by
    exact_mod_cast (show ((kpGraph κ l0 κ b0).edgeFinset.card : ℝ) ≤ (m : ℝ) by rwa [hmin_eq])
  obtain ⟨d, hd⟩ := dvd_sub_of_modEq hub hmod.symm
  have hd0 := card_edgeFinset_add_defect hκ hl0 (le_refl κ) hb0_1; rw [hn0] at hd0
  have hd_le : d ≤ edgeDefect κ l0 κ b0 := by nlinarith [show m + κ * d = (n - 1).choose 2 by omega]
  obtain ⟨l, a, b, hl, ha, hb, hn_lab, hdef⟩ :=
    exists_triple_of_defect hκ hd_le ⟨l0, κ, b0, hl0, le_refl κ, hb0_1, hn0, rfl⟩
  have hm_lab := card_edgeFinset_add_defect hκ hl ha hb; rw [hn_lab, hdef] at hm_lab
  obtain ⟨e⟩ := finKappaGraph_iso hn_lab
  exact ⟨finKappaGraph hn_lab, inferInstance, ⟨l, a, b, hl, ha, hb, ⟨e⟩⟩,
    by rw [e.card_edgeFinset_eq]; omega⟩

/-- Lemma 3.2(c) (`\label{la:size-vs-remoteness-in-kappa-connected-pc}`, `arXiv:2405.15058v1`,
repaired with `κ + 1 ≤ n`). -/
theorem exists_isKappaPathComplete_iff {n m κ : ℕ} (hκ : 1 ≤ κ) (hn : κ + 1 ≤ n) :
    (∃ (V : Type u) (_ : Fintype V) (H : SimpleGraph V) (_ : DecidableRel H.Adj),
      Fintype.card V = n ∧ IsKappaPathComplete κ H ∧ H.edgeFinset.card = m) ↔
      m ≡ (n - 1).choose 2 [MOD κ] ∧ kappaMinSize n κ ≤ (m : ℝ) ∧ m ≤ (n - 1).choose 2 := by
  refine ⟨fun ⟨_, _, H, _, hV, hH, hm⟩ ↦ hV ▸ hm ▸ mem_size_bounds hκ hH, fun h ↦ ?_⟩
  classical
  obtain ⟨H, _, hH, hm⟩ := (exists_fin_isKappaPathComplete_iff hκ hn).mpr h
  let H' : SimpleGraph (ULift.{u} (Fin n)) := H.comap Equiv.ulift
  have e : H' ≃g H := SimpleGraph.Iso.comap Equiv.ulift H
  exact ⟨ULift.{u} (Fin n), inferInstance, H', inferInstance, by simp, hH.iso e.symm,
    by rw [e.card_edgeFinset_eq, hm]⟩

/-- Counterexample to Lemma 3.2(c) of `arXiv:2405.15058v1` without `κ + 1 ≤ n` at `(3, 3, 1)`. -/
theorem erratum_lemma_3_2_c_counterexample :
    2 ≤ (3 : ℕ) ∧ 1 ≤ (3 : ℕ) ∧ 1 ≤ (1 : ℕ) ∧ kappaModResidue 3 3 = 2 ∧
      (1 : ℕ) ≡ (3 - 1).choose 2 [MOD 3] ∧ kappaMinSize 3 3 ≤ (1 : ℝ) ∧ 1 ≤ (3 - 1).choose 2 ∧
      ¬ ∃ (V : Type u) (_ : Fintype V) (H : SimpleGraph V),
        Fintype.card V = 3 ∧ IsKappaPathComplete 3 H := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, by decide, ?_⟩
  · rw [kappaMinSize_def, show kappaModResidue 3 3 = 2 by decide]; norm_num
  · rintro ⟨_, _, _, hcard, hH⟩; have := hH.two_mul_add_two_le_card; omega

/-! ### 5. Extremal Path-Complete Graph `PK_{n,m,κ}` (`pkKappa`) -/

private def ExistsKappaPCTripleOfSize (n κ m' : ℕ) : Prop :=
  ∃ l a b : ℕ, 1 ≤ l ∧ κ ≤ a ∧ 1 ≤ b ∧ 1 + l * κ + a + b = n ∧
    (kpGraph κ l a b).edgeFinset.card = m'
private lemma exists_kappaPCTriple_ge {n m κ : ℕ}
    (hκ : 1 ≤ κ) (hn : 2 * κ + 2 ≤ n) (hm : m ≤ (n - 1).choose 2) :
    ∃ m' : ℕ, m ≤ m' ∧ ExistsKappaPCTripleOfSize n κ m' :=
  ⟨(n - 1).choose 2, hm, 1, n - 2 - κ, 1, le_refl 1, by omega, le_refl 1, by omega,
    card_edgeFinset_one_one hκ hn⟩

/-- Extremal `κ`-connected path-complete `(n, m)`-graph `PK_{n,m,κ}` on `Fin n` of minimum size at
least `m` (`main.tex`, lines 302–306, `arXiv:2405.15058v1`), defaulting to `⊥` outside domain. -/
noncomputable def pkKappa (n m κ : ℕ) : SimpleGraph (Fin n) :=
  if h : 1 ≤ κ ∧ 2 * κ + 2 ≤ n ∧ m ≤ (n - 1).choose 2 then
    let hspec :=
      (@Nat.find_spec _ (Classical.decPred _) (exists_kappaPCTriple_ge h.1 h.2.1 h.2.2)).2
    let hb := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hspec))
    finKappaGraph hb.2.2.2.1
  else ⊥

/-- Classical decidability instance on `(pkKappa n m κ).Adj`. -/
noncomputable instance instDecidableRelPkKappaAdj (n m κ : ℕ) :
    DecidableRel (pkKappa n m κ).Adj := Classical.decRel _

private lemma pkKappa_spec_aux {n m κ : ℕ}
    (hκ : 1 ≤ κ) (hn : 2 * κ + 2 ≤ n) (hm : m ≤ (n - 1).choose 2) :
    IsKappaPathComplete κ (pkKappa n m κ) ∧ m ≤ (pkKappa n m κ).edgeFinset.card ∧
      ∀ l a b : ℕ, 1 ≤ l → κ ≤ a → 1 ≤ b → 1 + l * κ + a + b = n →
        m ≤ (kpGraph κ l a b).edgeFinset.card →
        (pkKappa n m κ).edgeFinset.card ≤ (kpGraph κ l a b).edgeFinset.card := by
  have h : 1 ≤ κ ∧ 2 * κ + 2 ≤ n ∧ m ≤ (n - 1).choose 2 := ⟨hκ, hn, hm⟩
  let dec := Classical.decPred (fun m' ↦ m ≤ m' ∧ ExistsKappaPCTripleOfSize n κ m')
  let ex := exists_kappaPCTriple_ge h.1 h.2.1 h.2.2
  let hfind := @Nat.find_spec _ dec ex; let hspec := hfind.2
  let l := Classical.choose hspec; let a := Classical.choose (Classical.choose_spec hspec)
  let b := Classical.choose (Classical.choose_spec (Classical.choose_spec hspec))
  let hb := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hspec))
  have hpk : pkKappa n m κ = finKappaGraph hb.2.2.2.1 := dite_eq_left_of_eq_true (eq_true h)
  obtain ⟨e⟩ := finKappaGraph_iso hb.2.2.2.1
  rcases (⟨hpk ▸ e⟩ : Nonempty (pkKappa n m κ ≃g kpGraph κ l a b)) with ⟨f⟩
  have hcard : (pkKappa n m κ).edgeFinset.card = @Nat.find _ dec ex := by
    rw [f.card_edgeFinset_eq, hb.2.2.2.2]
  refine ⟨⟨l, a, b, hb.1, hb.2.1, hb.2.2.1, ⟨f⟩⟩, hcard ▸ hfind.1,
    fun l' a' b' hl' ha' hb' hn' hm' ↦ ?_⟩
  rw [hcard]; exact @Nat.find_min' _ dec ex _ ⟨hm', l', a', b', hl', ha', hb', hn', rfl⟩

/-- `pkKappa n m κ` satisfies `IsKappaPathComplete κ` on its admissible domain. -/
theorem isKappaPathComplete_pkKappa {n m κ : ℕ}
    (hκ : 1 ≤ κ) (hn : 2 * κ + 2 ≤ n) (hm : m ≤ (n - 1).choose 2) :
    IsKappaPathComplete κ (pkKappa n m κ) := (pkKappa_spec_aux hκ hn hm).1

/-- `pkKappa n m κ` is `κ`-vertex-connected on its admissible domain. -/
theorem isVertexConnected_pkKappa {n m κ : ℕ}
    (hκ : 1 ≤ κ) (hn : 2 * κ + 2 ≤ n) (hm : m ≤ (n - 1).choose 2) :
    (pkKappa n m κ).IsVertexConnected κ :=
  (isKappaPathComplete_pkKappa hκ hn hm).isVertexConnected hκ

/-- `pkKappa n m κ` has size at least `m` on its admissible domain. -/
theorem le_card_edgeFinset_pkKappa {n m κ : ℕ}
    (hκ : 1 ≤ κ) (hn : 2 * κ + 2 ≤ n) (hm : m ≤ (n - 1).choose 2) :
    m ≤ (pkKappa n m κ).edgeFinset.card := (pkKappa_spec_aux hκ hn hm).2.1

/-- Size minimality of `pkKappa n m κ` among all `κ`-connected path-complete `(n, m)`-graphs. -/
theorem card_edgeFinset_pkKappa_le {n m κ : ℕ} {V : Type*} [Fintype V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (hκ : 1 ≤ κ) (hn : 2 * κ + 2 ≤ n) (hm : m ≤ (n - 1).choose 2)
    (hcard : Fintype.card V = n) (hH : IsKappaPathComplete κ H) (hmH : m ≤ H.edgeFinset.card) :
    (pkKappa n m κ).edgeFinset.card ≤ H.edgeFinset.card := by
  rcases hH with ⟨l, a, b, hl, ha, hb, ⟨e⟩⟩; rw [e.card_edgeFinset_eq]
  exact (pkKappa_spec_aux hκ hn hm).2.2 l a b hl ha hb
    (by rw [← hcard, Fintype.card_congr e.toEquiv, card_kappaPathCompleteVerts])
    (e.card_edgeFinset_eq ▸ hmH)

/-- Remoteness maximality of `pkKappa n m κ` among `κ`-connected path-complete `(n, m)`-graphs. -/
theorem remoteness_le_pkKappa {n m κ : ℕ} {V : Type*} [Fintype V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (hκ : 1 ≤ κ) (hn : 2 * κ + 2 ≤ n) (hm : m ≤ (n - 1).choose 2)
    (hcard : Fintype.card V = n) (hH : IsKappaPathComplete κ H) (hmH : m ≤ H.edgeFinset.card) :
    H.remoteness ≤ (pkKappa n m κ).remoteness := by
  have hpk := isKappaPathComplete_pkKappa hκ hn hm
  rcases lt_or_eq_of_le (card_edgeFinset_pkKappa_le hκ hn hm hcard hH hmH) with hlt | heq
  · exact (remoteness_lt_of_card_edgeFinset_lt hκ hpk hH (by simp [hcard]) hlt).le
  · rw [hH.remoteness_eq hκ, hpk.remoteness_eq hκ, hcard, Fintype.card_fin, heq]

private lemma card_edgeFinset_pkKappa_le_of_modEq {n m m' κ : ℕ}
    (hκ : 1 ≤ κ) (hn : 2 * κ + 2 ≤ n) (hm : m ≤ (n - 1).choose 2)
    (hmin : kappaMinSize n κ ≤ (m : ℝ)) (hmm' : m ≤ m') (hmod : m' ≡ (n - 1).choose 2 [MOD κ]) :
    (pkKappa n m κ).edgeFinset.card ≤ m' := by
  rcases le_or_gt m' ((n - 1).choose 2) with hub' | hgt'
  · obtain ⟨H, _, hH, rfl⟩ := (exists_fin_isKappaPathComplete_iff hκ (by omega)).mpr
      ⟨hmod, hmin.trans (by exact_mod_cast hmm'), hub'⟩
    exact card_edgeFinset_pkKappa_le hκ hn hm (Fintype.card_fin n) hH hmm'
  · have hub : (pkKappa n m κ).edgeFinset.card ≤ (n - 1).choose 2 := by
      simpa using (mem_size_bounds hκ (isKappaPathComplete_pkKappa hκ hn hm)).2.2
    exact hub.trans hgt'.le

/-- When `kappaMinSize n κ ≤ m ≤ (n - 1).choose 2` and `m ≡ (n - 1).choose 2 [MOD κ]`,
`pkKappa n m κ` has size `m`. -/
theorem card_edgeFinset_pkKappa_eq_of_modEq {n m κ : ℕ}
    (hκ : 1 ≤ κ) (hn : 2 * κ + 2 ≤ n) (hm : m ≤ (n - 1).choose 2)
    (hmin : kappaMinSize n κ ≤ (m : ℝ)) (hmod : m ≡ (n - 1).choose 2 [MOD κ]) :
    (pkKappa n m κ).edgeFinset.card = m :=
  le_antisymm (card_edgeFinset_pkKappa_le_of_modEq hκ hn hm hmin (le_refl m) hmod)
    (le_card_edgeFinset_pkKappa hκ hn hm)

/-- Uniqueness of `pkKappa n m κ` up to isomorphism among `κ`-connected path-complete graphs of
order `n` having size `(pkKappa n m κ).edgeFinset.card`. -/
theorem iso_pkKappa_of_card_edgeFinset_eq {n m κ : ℕ} {V : Type*} [Fintype V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (hκ : 1 ≤ κ) (hn : 2 * κ + 2 ≤ n) (hm : m ≤ (n - 1).choose 2)
    (hcard : Fintype.card V = n) (hH : IsKappaPathComplete κ H)
    (hedge : H.edgeFinset.card = (pkKappa n m κ).edgeFinset.card) :
    Nonempty (H ≃g pkKappa n m κ) :=
  hH.iso_of_card_edgeFinset_eq hκ (isKappaPathComplete_pkKappa hκ hn hm) (by simp [hcard]) hedge

/-- Closed-form linear remoteness evaluation of `pkKappa n m κ` (Corollary 3.4). -/
theorem remoteness_pkKappa_eq {n m κ : ℕ}
    (hκ : 1 ≤ κ) (hn : 2 * κ + 2 ≤ n) (hm : m ≤ (n - 1).choose 2) :
    (pkKappa n m κ).remoteness =
      (n : ℝ) / (2 * (κ : ℝ)) + 2 - 1 / (κ : ℝ) - ((κ : ℝ) - 1) / ((n : ℝ) - 1) -
        ((pkKappa n m κ).edgeFinset.card : ℝ) / ((κ : ℝ) * ((n : ℝ) - 1)) := by
  simpa [Fintype.card_fin] using (isKappaPathComplete_pkKappa hκ hn hm).remoteness_eq hκ

/-- Complete specification of `PK_{n,m,κ}` (`pkKappa n m κ`, `main.tex` lines 302–306,
`arXiv:2405.15058v1`). -/
theorem pkKappa_spec {n m κ : ℕ}
    (hκ : 1 ≤ κ) (hn : 2 * κ + 2 ≤ n) (hm : m ≤ (n - 1).choose 2) :
    IsKappaPathComplete κ (pkKappa n m κ) ∧ (pkKappa n m κ).IsVertexConnected κ ∧
      m ≤ (pkKappa n m κ).edgeFinset.card ∧
      (∀ (V : Type u) [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj],
        Fintype.card V = n → IsKappaPathComplete κ H → m ≤ H.edgeFinset.card →
        (pkKappa n m κ).edgeFinset.card ≤ H.edgeFinset.card ∧
          H.remoteness ≤ (pkKappa n m κ).remoteness) ∧
      (kappaMinSize n κ ≤ (m : ℝ) →
        (pkKappa n m κ).edgeFinset.card ≡ (n - 1).choose 2 [MOD κ] ∧
        ∀ m' : ℕ, m ≤ m' → m' ≡ (n - 1).choose 2 [MOD κ] →
          (pkKappa n m κ).edgeFinset.card ≤ m') ∧
      (∀ (V : Type u) [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj],
        Fintype.card V = n → IsKappaPathComplete κ H →
        H.edgeFinset.card = (pkKappa n m κ).edgeFinset.card →
        Nonempty (H ≃g pkKappa n m κ)) :=
  ⟨isKappaPathComplete_pkKappa hκ hn hm, isVertexConnected_pkKappa hκ hn hm,
    le_card_edgeFinset_pkKappa hκ hn hm,
    fun _ _ _ _ hcard hH hmH ↦ ⟨card_edgeFinset_pkKappa_le hκ hn hm hcard hH hmH,
      remoteness_le_pkKappa hκ hn hm hcard hH hmH⟩,
    fun hmin ↦ ⟨by simpa using (mem_size_bounds hκ (isKappaPathComplete_pkKappa hκ hn hm)).1,
      fun _ hmm' hmod ↦ card_edgeFinset_pkKappa_le_of_modEq hκ hn hm hmin hmm' hmod⟩,
    fun _ _ _ _ hcard hH hedge ↦ iso_pkKappa_of_card_edgeFinset_eq hκ hn hm hcard hH hedge⟩

end Papers.arxiv_2405_15058
