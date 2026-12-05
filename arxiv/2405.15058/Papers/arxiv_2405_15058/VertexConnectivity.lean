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

public import PaperLib.Combinatorics.SimpleGraph.Remoteness.ClassicBounds
public import Papers.arxiv_2405_15058.KappaPathComplete

/-!
# Maximum Remoteness of `κ`-Vertex-Connected Graphs with Given Order and Size

Formalizes Theorem 3.3(a)–(b), Corollaries 3.4 and 3.5, the Theorem 3.3(a) order-threshold
erratum counterexamples (`C_5` and `P_3`), and concrete joint witnesses from Section 3 of
Dankelmann, Mafunda, and Mallu (`arXiv:2405.15058v1`), under standard Lean axioms.

## Main declarations

- **Theorem 3.3(a) via Claims 1–3**: `exists_isKappaPathComplete_remoteness_ge`,
  `remoteness_le_pkKappa_of_isVertexConnected`.
- **Theorem 3.3(a) erratum counterexamples**: `erratum_thm_3_3_a_c5_counterexample`,
  `erratum_thm_3_3_a_p3_counterexample`.
- **Theorem 3.3(b)**: `remoteness_eq_pkKappa_iff`.
- **Corollary 3.4**: `kappaMStar`, `kappaMStar_def`, `kappaMStar_spec`,
  `kappaMStar_eq_self_of_modEq`, `kappaMStar_one`, `card_edgeFinset_pkKappa_eq_kappaMStar`,
  `remoteness_le_linear_of_isVertexConnected_of_le`,
  `remoteness_le_linear_of_isVertexConnected`, `remoteness_pkKappa_eq_linear`,
  `exists_isVertexConnected_remoteness_eq_linear`.
- **Corollary 3.5**: `remoteness_le_entringer_jackson_and_eq_iff_of_le`,
  `remoteness_le_entringer_jackson_and_eq_iff`.
- **Joint witness**: `thm_3_3_and_cor_3_4_fin_eight_witness`.

## Source correspondence

Corresponds to `main.tex` (lines 310–459, `arXiv:2405.15058v1`):
Theorem 3.3 (`\label{th:k-rho}`, lines 310–407), Corollary 3.4
(`\label{coro:evaluation-of-kappa-connected-path-complete}`, lines 412–448), and Corollary 3.5
(`\label{coro:extremal-graphs-for-Entringer-Jackson}`, lines 454–458).

## Formalization Notes

In Theorem 3.3(a) (`main.tex`, lines 311–314, `arXiv:2405.15058v1`),
omitting `2 * κ + 2 ≤ n` fails when no `κ`-connected path-complete graph of order `n` exists: at
`(n, m, κ) = (5, 5, 2)` on `cycleGraph 5` (`erratum_thm_3_3_a_c5_counterexample`) and at
`(n, m, κ) = (3, 1, 1)` on `pathGraph 3` (`erratum_thm_3_3_a_p3_counterexample`), every
`κ`-connected path-complete graph has order at least `2 * κ + 2`. Adding `2 * κ + 2 ≤ n` repairs
Theorem 3.3(a), while Theorem 3.3(b) and Corollaries 3.4–3.5 already imply `2 * κ + 2 ≤ n` from
their size bounds.
-/

public section

namespace Papers.arxiv_2405_15058

open SimpleGraph

universe u

/-! ### 1. Proof of Theorem 3.3(a) via Claims 1–3 -/

private lemma exists_argmax_bdd {α : Type*} {P : α → Prop} (f : α → ℕ) :
    ∀ B, (∃ x, P x) → (∀ x, P x → f x ≤ B) → ∃ x, P x ∧ ∀ y, P y → f y ≤ f x
  | 0, ⟨x, hx⟩, hB => ⟨x, hx, fun y hy ↦ by have := hB y hy; omega⟩
  | B + 1, hex, hB => by
    by_cases htop : ∃ x, P x ∧ f x = B + 1
    · obtain ⟨x, hx, hfx⟩ := htop; exact ⟨x, hx, fun y hy ↦ by have := hB y hy; omega⟩
    · exact exists_argmax_bdd f B hex fun x hx ↦ by
        have := hB x hx; have : f x ≠ B + 1 := fun h ↦ htop ⟨x, hx, h⟩; omega

private lemma sum_range_window {M : Type*} [AddCommMonoid M] (F : ℕ → M) {a c m : ℕ}
    (h : a + c ≤ m) :
    ∑ i ∈ Finset.range m, F i = (∑ i ∈ Finset.range a, F i) +
      (∑ t ∈ Finset.range c, F (a + t)) + ∑ i ∈ Finset.range (m - a - c), F (a + c + i) := by
  conv_lhs => rw [show m = (a + c) + (m - a - c) by omega]
  rw [Finset.sum_range_add, Finset.sum_range_add]

private lemma sum_range_eq_of_window {M : Type*} [AddCommMonoid M] (F G : ℕ → M)
    {a c c' m m' : ℕ} (h : a + c ≤ m) (h' : a + c' ≤ m') (hsuf : m - a - c = m' - a - c')
    (hpre : ∀ i < a, F i = G i) (hpost : ∀ i < m - a - c, F (a + c + i) = G (a + c' + i))
    (hmid : ∑ t ∈ Finset.range c, F (a + t) = ∑ t ∈ Finset.range c', G (a + t)) :
    ∑ i ∈ Finset.range m, F i = ∑ i ∈ Finset.range m', G i := by
  rw [sum_range_window F h, sum_range_window G h',
    Finset.sum_congr rfl fun i hi ↦ hpre i (Finset.mem_range.mp hi), hmid, ← hsuf,
    Finset.sum_congr rfl fun i hi ↦ hpost i (Finset.mem_range.mp hi)]

private lemma sum_range_sub_window (F G : ℕ → ℤ) {a c c' m m' : ℕ}
    (h : a + c ≤ m) (h' : a + c' ≤ m') (hsuf : m - a - c = m' - a - c')
    (hpre : ∀ i < a, F i = G i) (hpost : ∀ i < m - a - c, F (a + c + i) = G (a + c' + i)) :
    (∑ i ∈ Finset.range m, F i) - (∑ i ∈ Finset.range m', G i) =
      (∑ t ∈ Finset.range c, F (a + t)) - ∑ t ∈ Finset.range c', G (a + t) := by
  rw [sum_range_window F h, sum_range_window G h',
    Finset.sum_congr rfl fun i hi ↦ hpre i (Finset.mem_range.mp hi), ← hsuf,
    Finset.sum_congr rfl fun i hi ↦ hpost i (Finset.mem_range.mp hi)]
  ring

private lemma repeatBlocks_singleton (κ l : ℕ) : repeatBlocks [κ] l = List.replicate l κ := by
  induction l with
  | zero => simp [repeatBlocks_def]
  | succ t ih =>
    rw [repeatBlocks_def, List.replicate_succ, List.flatten_cons, ← repeatBlocks_def, ih]; rfl

private lemma two_mul_choose_two_nat (k : ℕ) : 2 * k.choose 2 = k * (k - 1) := by
  rw [Nat.choose_two_right]; rcases Nat.even_or_odd k with ⟨q, hq⟩ | ⟨q, hq⟩
  · exact Nat.mul_div_cancel' ⟨q * (k - 1), by rw [hq]; ring⟩
  · exact Nat.mul_div_cancel' ⟨k * q, by rw [hq, Nat.add_sub_cancel]; ring⟩

private lemma mul_sub_one_cast_int (x : ℕ) : ((x * (x - 1) : ℕ) : ℤ) = (x : ℤ) * ((x : ℤ) - 1) := by
  rcases Nat.eq_zero_or_pos x with rfl | hx <;> [simp; (push_cast [Nat.cast_sub hx]; ring)]

private def bsAt {k : ℕ} (bs : Fin k → ℕ) (i : ℕ) : ℕ :=
  if h : i < k then bs ⟨i, h⟩ else 0

private lemma bsAt_lt {k : ℕ} (bs : Fin k → ℕ) {i : ℕ} (hi : i < k) :
    bsAt bs i = bs ⟨i, hi⟩ := by simp [bsAt, hi]

private lemma sum_bs_eq_range {k : ℕ} (bs : Fin k → ℕ) :
    ∑ i : Fin k, bs i = ∑ i ∈ Finset.range k, bsAt bs i := by
  calc ∑ i : Fin k, bs i = ∑ i : Fin k, bsAt bs i.val :=
        Finset.sum_congr rfl fun i _ ↦ (bsAt_lt bs i.isLt).symm
    _ = ∑ i ∈ Finset.range k, bsAt bs i := Fin.sum_univ_eq_sum_range (bsAt bs) k

private lemma transmission_zero_cliqueSeqSum {k : ℕ} {bs : Fin k → ℕ}
    (hk : 1 ≤ k) (hbs : ∀ i, 0 < bs i) (hb0 : bs ⟨0, hk⟩ = 1) (x : Fin (bs ⟨0, hk⟩)) :
    (cliqueSeqSum bs).transmission ⟨⟨0, hk⟩, x⟩ = ∑ i ∈ Finset.range k, i * bsAt bs i := by
  rw [transmission_cliqueSeqSum hbs ⟨0, hk⟩ x, hb0, Nat.sub_self, zero_add]
  calc (∑ j : Fin k, Int.natAbs ((j.val : ℤ) - ((0 : ℕ) : ℤ)) * bs j)
      = ∑ j : Fin k, j.val * bsAt bs j.val :=
        Finset.sum_congr rfl fun j _ ↦ by simp [bsAt_lt bs j.isLt]
    _ = ∑ i ∈ Finset.range k, i * bsAt bs i :=
        Fin.sum_univ_eq_sum_range (fun i ↦ i * bsAt bs i) k

private lemma two_mul_edges_cliqueSeqSum_int {k : ℕ} (bs : Fin k → ℕ)
    [DecidableRel (cliqueSeqSum bs).Adj] :
    (2 : ℤ) * ((cliqueSeqSum bs).edgeFinset.card : ℤ) =
      (∑ i ∈ Finset.range k, (bsAt bs i : ℤ) * ((bsAt bs i : ℤ) - 1)) +
        2 * ∑ i ∈ Finset.range (k - 1), (bsAt bs i : ℤ) * (bsAt bs (i + 1) : ℤ) := by
  have h := congrArg (Nat.cast (R := ℤ)) (two_mul_card_edgeFinset_cliqueSeqSum bs)
  push_cast at h; rw [h]; congr 1
  · calc (∑ x : Fin k, (bs x : ℤ) * ((bs x - 1 : ℕ) : ℤ))
        = ∑ x : Fin k, (bsAt bs x.val : ℤ) * ((bsAt bs x.val : ℤ) - 1) :=
          Finset.sum_congr rfl fun x _ ↦ by
            rw [bsAt_lt bs x.isLt, ← mul_sub_one_cast_int (bs x)]; push_cast; rfl
      _ = ∑ i ∈ Finset.range k, (bsAt bs i : ℤ) * ((bsAt bs i : ℤ) - 1) :=
          Fin.sum_univ_eq_sum_range (fun i ↦ (bsAt bs i : ℤ) * ((bsAt bs i : ℤ) - 1)) k
  · congr 1
    calc (∑ i : Fin (k - 1), (bs ⟨i.val, by have := i.isLt; omega⟩ : ℤ) *
            (bs ⟨i.val + 1, by have := i.isLt; omega⟩ : ℤ))
        = ∑ i : Fin (k - 1), (bsAt bs i.val : ℤ) * (bsAt bs (i.val + 1) : ℤ) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [bsAt_lt bs (by have := i.isLt; omega), bsAt_lt bs (by have := i.isLt; omega)]
      _ = ∑ i ∈ Finset.range (k - 1), (bsAt bs i : ℤ) * (bsAt bs (i + 1) : ℤ) :=
          Fin.sum_univ_eq_sum_range (fun i ↦ (bsAt bs i : ℤ) * (bsAt bs (i + 1) : ℤ)) (k - 1)

private lemma iso_kappaPathCompleteGraph_of_blocks {k κ : ℕ} {bs : Fin k → ℕ}
    (hk4 : 4 ≤ k) (hb0 : bs ⟨0, by omega⟩ = 1)
    (hmid : ∀ i : Fin k, 1 ≤ i.val → i.val + 2 < k → bs i = κ) :
    Nonempty (cliqueSeqSum bs ≃g
      kappaPathCompleteGraph κ (k - 3) (bs ⟨k - 2, by omega⟩) (bs ⟨k - 1, by omega⟩)) := by
  let l := k - 3; let a := bs ⟨k - 2, by omega⟩; let b := bs ⟨k - 1, by omega⟩
  have hLcons : kappaPathCompleteBlocks κ l a b = 1 :: (List.replicate l κ ++ [a, b]) := by
    simp [kappaPathCompleteBlocks_def, repeatBlocks_singleton]
  have hlen : (kappaPathCompleteBlocks κ l a b).length = k := by
    rw [length_kappaPathCompleteBlocks]; omega
  have hget : ∀ i : Fin (kappaPathCompleteBlocks κ l a b).length,
      (kappaPathCompleteBlocks κ l a b)[i] = bs ⟨i.val, by omega⟩ := fun ⟨i, hi⟩ ↦ by
    rw [Fin.getElem_fin]
    rcases i with _ | j
    · simp [hLcons, hb0]
    · by_cases hjl : j < l
      · have hr : j < (List.replicate l κ).length := by simp [hjl]
        simp only [hLcons, List.getElem_cons_succ, List.getElem_append_left hr,
          List.getElem_replicate]
        exact (hmid ⟨j + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)).symm
      · by_cases hjeq : j = l
        · subst hjeq; have hr : (List.replicate l κ).length ≤ l := by simp
          simp only [hLcons, List.getElem_cons_succ, List.getElem_append_right hr,
            List.length_replicate, Nat.sub_self, List.getElem_cons_zero]
          exact congrArg bs (Fin.ext (by dsimp [l]; omega))
        · obtain rfl : j = l + 1 := by omega
          have hr : (List.replicate l κ).length ≤ l + 1 := by simp
          simp only [hLcons, List.getElem_cons_succ, List.getElem_append_right hr,
            List.length_replicate, show l + 1 - l = 1 by omega, List.getElem_cons_succ,
            List.getElem_cons_zero]
          exact congrArg bs (Fin.ext (by dsimp [l]; omega))
  let toV : (Σ i : Fin k, Fin (bs i)) → kappaPathCompleteVerts κ l a b :=
    fun ⟨i, x⟩ ↦ ⟨⟨i.val, by rw [hlen]; exact i.isLt⟩,
      finCongr (hget ⟨i.val, by rw [hlen]; exact i.isLt⟩).symm x⟩
  let invV : kappaPathCompleteVerts κ l a b → (Σ i : Fin k, Fin (bs i)) :=
    fun ⟨j, y⟩ ↦ ⟨⟨j.val, hlen ▸ j.isLt⟩, finCongr (hget j) y⟩
  let eTot : (Σ i : Fin k, Fin (bs i)) ≃ kappaPathCompleteVerts κ l a b :=
    { toFun := toV, invFun := invV,
      left_inv := fun ⟨_, _⟩ ↦ by ext <;> simp [toV, invV],
      right_inv := fun ⟨_, _⟩ ↦ by ext <;> simp [toV, invV] }
  refine ⟨⟨eTot, fun {u v} ↦ ?_⟩⟩
  rw [kappaPathCompleteGraph_def, cliqueListSeqSum_def, cliqueSeqSum_adj_iff, cliqueSeqSum_adj_iff]
  have hfst : ∀ z : Σ i : Fin k, Fin (bs i), (eTot z).1.val = z.1.val := fun _ ↦ rfl
  refine ⟨fun ⟨hne, h⟩ ↦ ⟨eTot.injective.ne_iff.mp hne, ?_⟩,
    fun ⟨hne, h⟩ ↦ ⟨eTot.injective.ne hne, ?_⟩⟩
  · rcases h with h | h | h
    · exact Or.inl (Fin.ext (by have := congrArg Fin.val h; rwa [hfst, hfst] at this))
    · exact Or.inr (Or.inl (by rwa [hfst, hfst] at h))
    · exact Or.inr (Or.inr (by rwa [hfst, hfst] at h))
  · rcases h with h | h | h
    · exact Or.inl (Fin.ext (by rw [hfst, hfst, congrArg Fin.val h]))
    · exact Or.inr (Or.inl (by rw [hfst, hfst]; exact h))
    · exact Or.inr (Or.inr (by rw [hfst, hfst]; exact h))

private lemma card_edgeFinset_congr {V : Type*} (H : SimpleGraph V)
    (f₁ f₂ : Fintype H.edgeSet) :
    (@SimpleGraph.edgeFinset V H f₁).card = (@SimpleGraph.edgeFinset V H f₂).card := by
  rw [Subsingleton.elim f₁ f₂]

private lemma card_edgeFinset_eq_natCard {V : Type*} (H : SimpleGraph V) [Fintype H.edgeSet] :
    H.edgeFinset.card = Nat.card H.edgeSet := by
  rw [SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card]

private lemma claim_two_step {k n m κ T : ℕ} {bs : Fin k → ℕ}
    [DecidableRel (cliqueSeqSum bs).Adj]
    (hκ : 1 ≤ κ) (hk4 : 4 ≤ k) (hbs : ∀ i, 0 < bs i) (hb0 : bs ⟨0, by omega⟩ = 1)
    (hsum : ∑ i : Fin k, bs i = n) (hcs_m : m ≤ (cliqueSeqSum bs).edgeFinset.card)
    (htr0 : (cliqueSeqSum bs).transmission ⟨⟨0, by omega⟩, ⟨0, hbs _⟩⟩ = T)
    (hint : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → κ ≤ bs i)
    (hvalid_tr : ∀ (bs' : Fin k → ℕ) [DecidableRel (cliqueSeqSum bs').Adj],
      (∀ i, 0 < bs' i) → ∑ i : Fin k, bs' i = n →
      (∀ i : Fin k, 0 < i.val → i.val + 1 < k → κ ≤ bs' i) →
      m ≤ (cliqueSeqSum bs').edgeFinset.card → (cliqueSeqSum bs').maxTransmission ≤ T)
    {j : ℕ} (hj1 : 1 ≤ j) (hjk : j + 3 < k) (hprev : bs ⟨j - 1, by omega⟩ ≤ κ) :
    bs ⟨j, by omega⟩ = κ := by
  classical
  have hk1 : 1 ≤ k := by omega
  have hge : κ ≤ bs ⟨j, by omega⟩ := hint ⟨j, by omega⟩ (by dsimp; omega) (by dsimp; omega)
  by_contra hne
  have hgt : κ + 1 ≤ bs ⟨j, by omega⟩ := by omega
  let bs' : Fin k → ℕ := fun i ↦
    if i.val = j then bs i - 1 else if i.val = j + 1 then bs i + 1 else bs i
  have hbs'_out : ∀ {i : ℕ} (hi : i < k), i ≠ j → i ≠ j + 1 → bsAt bs' i = bsAt bs i :=
    fun {i} hi h1 h2 ↦ by rw [bsAt_lt bs' hi, bsAt_lt bs hi]; simp [bs', h1, h2]
  have hbj' : bsAt bs' j = bs ⟨j, by omega⟩ - 1 := by
    rw [bsAt_lt bs' (by omega)]; simp only [bs']; split_ifs <;> omega
  have hbj1' : bsAt bs' (j + 1) = bs ⟨j + 1, by omega⟩ + 1 := by
    rw [bsAt_lt bs' (by omega)]; simp only [bs']; split_ifs <;> omega
  have hbs' : ∀ i, 0 < bs' i := fun i ↦ by
    simp only [bs']; split_ifs with h1 h2
    · have hi : i = ⟨j, by omega⟩ := Fin.ext h1; rw [hi]; omega
    · omega
    · exact hbs i
  have hsum' : ∑ i : Fin k, bs' i = n := by
    rw [sum_bs_eq_range, ← hsum, sum_bs_eq_range]
    refine sum_range_eq_of_window (bsAt bs') (bsAt bs) (a := j) (c := 2) (c' := 2)
      (by omega) (by omega) rfl (fun i hi ↦ hbs'_out (by omega) (by omega) (by omega))
      (fun i hi ↦ hbs'_out (by omega) (by omega) (by omega)) ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero, hbj', hbj1']
    rw [bsAt_lt bs (i := j) (by omega), bsAt_lt bs (i := j + 1) (by omega)]; omega
  have hint' : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → κ ≤ bs' i := fun i hi0 hik ↦ by
    simp only [bs']; split_ifs with h1 h2
    · have hi : i = ⟨j, by omega⟩ := Fin.ext h1; rw [hi]; omega
    · have := hint i hi0 hik; omega
    · exact hint i hi0 hik
  have hedges' : (cliqueSeqSum bs).edgeFinset.card ≤ (cliqueSeqSum bs').edgeFinset.card := by
    have he1 := two_mul_edges_cliqueSeqSum_int bs
    have he2 := two_mul_edges_cliqueSeqSum_int bs'
    have hcl := sum_range_sub_window
      (fun i ↦ (bsAt bs' i : ℤ) * ((bsAt bs' i : ℤ) - 1))
      (fun i ↦ (bsAt bs i : ℤ) * ((bsAt bs i : ℤ) - 1))
      (a := j) (c := 2) (c' := 2) (m := k) (m' := k) (by omega) (by omega) rfl
      (fun i hi ↦ by rw [hbs'_out (by omega) (by omega) (by omega)])
      (fun i hi ↦ by rw [hbs'_out (by omega) (by omega) (by omega)])
    have hcr := sum_range_sub_window
      (fun i ↦ (bsAt bs' i : ℤ) * (bsAt bs' (i + 1) : ℤ))
      (fun i ↦ (bsAt bs i : ℤ) * (bsAt bs (i + 1) : ℤ))
      (a := j - 1) (c := 3) (c' := 3) (m := k - 1) (m' := k - 1) (by omega) (by omega) rfl
      (fun i hi ↦ by rw [hbs'_out (by omega) (by omega) (by omega),
        hbs'_out (by omega) (by omega) (by omega)])
      (fun i hi ↦ by rw [hbs'_out (by omega) (by omega) (by omega),
        hbs'_out (by omega) (by omega) (by omega)])
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero] at hcl hcr
    rw [hbj', hbj1', bsAt_lt bs (i := j) (by omega), bsAt_lt bs (i := j + 1) (by omega)] at hcl
    rw [show j - 1 + 1 = j by omega, show j - 1 + 2 = j + 1 by omega,
      show j + 1 + 1 = j + 2 by omega, hbj', hbj1',
      hbs'_out (i := j - 1) (by omega) (by omega) (by omega),
      hbs'_out (i := j + 2) (by omega) (by omega) (by omega),
      bsAt_lt bs (i := j - 1) (by omega), bsAt_lt bs (i := j) (by omega),
      bsAt_lt bs (i := j + 1) (by omega), bsAt_lt bs (i := j + 2) (by omega)] at hcr
    push_cast [Nat.cast_sub (show 1 ≤ bs ⟨j, by omega⟩ by omega)] at hcl hcr
    have hbj2_ge : κ ≤ bs ⟨j + 2, by omega⟩ :=
      hint ⟨j + 2, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    have hdiff : (2 : ℤ) * ((cliqueSeqSum bs').edgeFinset.card : ℤ) -
        (2 : ℤ) * ((cliqueSeqSum bs).edgeFinset.card : ℤ) =
        2 * ((bs ⟨j + 2, by omega⟩ : ℤ) - (bs ⟨j - 1, by omega⟩ : ℤ)) := by
      linarith [he1, he2, hcl, hcr]
    simp_rw [card_edgeFinset_eq_natCard] at hdiff ⊢; omega
  have htr' : T < (cliqueSeqSum bs').maxTransmission := by
    have hb0' : bs' ⟨0, hk1⟩ = 1 := by simp [bs', show ¬ (0 = j) by omega, hb0]
    have hu0 := transmission_zero_cliqueSeqSum hk1 hbs' hb0' ⟨0, hbs' _⟩
    have hu := (transmission_zero_cliqueSeqSum hk1 hbs hb0 ⟨0, hbs _⟩).symm.trans htr0
    have htd := sum_range_sub_window (fun i ↦ ((i * bsAt bs' i : ℕ) : ℤ))
      (fun i ↦ ((i * bsAt bs i : ℕ) : ℤ)) (a := j) (c := 2) (c' := 2) (m := k) (m' := k)
      (by omega) (by omega) rfl (fun i hi ↦ by rw [hbs'_out (by omega) (by omega) (by omega)])
      (fun i hi ↦ by rw [hbs'_out (by omega) (by omega) (by omega)])
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero, hbj', hbj1'] at htd
    rw [bsAt_lt bs (i := j) (by omega), bsAt_lt bs (i := j + 1) (by omega)] at htd
    push_cast [Nat.cast_sub (show 1 ≤ bs ⟨j, by omega⟩ by omega)] at htd
    have hu0z := congrArg (Nat.cast (R := ℤ)) hu0
    have huz := congrArg (Nat.cast (R := ℤ)) hu
    push_cast at hu0z huz
    have hgt_tr : T < (cliqueSeqSum bs').transmission ⟨⟨0, hk1⟩, ⟨0, hbs' _⟩⟩ := by
      have : (T : ℤ) + 1 = ((cliqueSeqSum bs').transmission ⟨⟨0, hk1⟩, ⟨0, hbs' _⟩⟩ : ℤ) := by
        linarith [htd, hu0z, huz]
      omega
    exact hgt_tr.trans_le ((cliqueSeqSum bs').transmission_le_maxTransmission _)
  have := hvalid_tr bs' hbs' hsum' hint' (hcs_m.trans hedges'); omega

private lemma claim_three_eq_kappa {k n m κ T : ℕ} {bs : Fin k → ℕ}
    [DecidableRel (cliqueSeqSum bs).Adj]
    (hκ : 1 ≤ κ) (hk4 : 4 ≤ k) (hbs : ∀ i, 0 < bs i) (hb0 : bs ⟨0, by omega⟩ = 1)
    (hsum : ∑ i : Fin k, bs i = n) (hcs_m : m ≤ (cliqueSeqSum bs).edgeFinset.card)
    (htr0 : (cliqueSeqSum bs).transmission ⟨⟨0, by omega⟩, ⟨0, hbs _⟩⟩ = T)
    (hint : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → κ ≤ bs i)
    (hkm4 : bs ⟨k - 4, by omega⟩ ≤ κ)
    (hvalid : ∀ {k' : ℕ} (bs' : Fin k' → ℕ) [DecidableRel (cliqueSeqSum bs').Adj],
      1 ≤ k' → (∀ i, 0 < bs' i) → ∑ i : Fin k', bs' i = n →
      (∀ i : Fin k', 0 < i.val → i.val + 1 < k' → κ ≤ bs' i) →
      m ≤ (cliqueSeqSum bs').edgeFinset.card →
      (cliqueSeqSum bs').maxTransmission ≤ T ∧
        ((cliqueSeqSum bs').maxTransmission = T →
          (cliqueSeqSum bs').edgeFinset.card ≤ (cliqueSeqSum bs).edgeFinset.card)) :
    bs ⟨k - 3, by omega⟩ = κ := by
  classical
  have hk1 : 1 ≤ k := by omega
  have hge : κ ≤ bs ⟨k - 3, by omega⟩ := hint ⟨k - 3, by omega⟩ (by dsimp; omega) (by dsimp; omega)
  by_contra hne
  have hgt : κ + 1 ≤ bs ⟨k - 3, by omega⟩ := by omega
  have hlast_pos : 1 ≤ bs ⟨k - 1, by omega⟩ := hbs _
  by_cases hlast2 : 2 ≤ bs ⟨k - 1, by omega⟩
  · -- Subcase A: `2 ≤ bs (k - 1)` (`k` blocks remain)
    let bs' : Fin k → ℕ := fun i ↦
      if i.val = k - 3 then bs i - 1
      else if i.val = k - 2 then bs i + 2
      else if i.val = k - 1 then bs i - 1
      else bs i
    have hbs'_pre : ∀ {i : ℕ}, i < k - 3 → bsAt bs' i = bsAt bs i := fun {i} hi ↦ by
      rw [bsAt_lt bs' (by omega), bsAt_lt bs (by omega)]; simp only [bs']; split_ifs <;> omega
    have hx' : bsAt bs' (k - 3) = bs ⟨k - 3, by omega⟩ - 1 := by
      rw [bsAt_lt bs' (by omega)]; simp only [bs']; split_ifs <;> omega
    have hy' : bsAt bs' (k - 2) = bs ⟨k - 2, by omega⟩ + 2 := by
      rw [bsAt_lt bs' (by omega)]; simp only [bs']; split_ifs <;> omega
    have hz' : bsAt bs' (k - 1) = bs ⟨k - 1, by omega⟩ - 1 := by
      rw [bsAt_lt bs' (by omega)]; simp only [bs']; split_ifs <;> omega
    have hbs' : ∀ i, 0 < bs' i := fun i ↦ by
      simp only [bs']; split_ifs with h1 h2 h3
      · have hi : i = ⟨k - 3, by omega⟩ := Fin.ext h1; rw [hi]; omega
      · omega
      · have hi : i = ⟨k - 1, by omega⟩ := Fin.ext h3; rw [hi]; omega
      · exact hbs i
    have hsum' : ∑ i : Fin k, bs' i = n := by
      rw [sum_bs_eq_range, ← hsum, sum_bs_eq_range]
      refine sum_range_eq_of_window (bsAt bs') (bsAt bs) (a := k - 3) (c := 3) (c' := 3)
        (by omega) (by omega) rfl (fun _ hi ↦ hbs'_pre hi) (fun _ hi ↦ by omega) ?_
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero]
      rw [show k - 3 + 1 = k - 2 by omega, show k - 3 + 2 = k - 1 by omega, hx', hy', hz',
        bsAt_lt bs (i := k - 3) (by omega), bsAt_lt bs (i := k - 2) (by omega),
        bsAt_lt bs (i := k - 1) (by omega)]; omega
    have hint' : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → κ ≤ bs' i := fun i hi0 hik ↦ by
      simp only [bs']; split_ifs with h1 h2 h3
      · have hi : i = ⟨k - 3, by omega⟩ := Fin.ext h1; rw [hi]; omega
      · have := hint i hi0 hik; omega
      · omega
      · exact hint i hi0 hik
    have hedges_gt : (cliqueSeqSum bs).edgeFinset.card < (cliqueSeqSum bs').edgeFinset.card := by
      have he1 := two_mul_edges_cliqueSeqSum_int bs
      have he2 := two_mul_edges_cliqueSeqSum_int bs'
      have hcl := sum_range_sub_window
        (fun i ↦ (bsAt bs' i : ℤ) * ((bsAt bs' i : ℤ) - 1))
        (fun i ↦ (bsAt bs i : ℤ) * ((bsAt bs i : ℤ) - 1))
        (a := k - 3) (c := 3) (c' := 3) (m := k) (m' := k) (by omega) (by omega) rfl
        (fun _ hi ↦ by rw [hbs'_pre hi]) (fun _ hi ↦ by omega)
      have hcr := sum_range_sub_window
        (fun i ↦ (bsAt bs' i : ℤ) * (bsAt bs' (i + 1) : ℤ))
        (fun i ↦ (bsAt bs i : ℤ) * (bsAt bs (i + 1) : ℤ))
        (a := k - 4) (c := 3) (c' := 3) (m := k - 1) (m' := k - 1) (by omega) (by omega) rfl
        (fun _ hi ↦ by rw [hbs'_pre (by omega), hbs'_pre (by omega)]) (fun _ hi ↦ by omega)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero] at hcl hcr
      rw [show k - 3 + 1 = k - 2 by omega, show k - 3 + 2 = k - 1 by omega, hx', hy', hz',
        bsAt_lt bs (i := k - 3) (by omega), bsAt_lt bs (i := k - 2) (by omega),
        bsAt_lt bs (i := k - 1) (by omega)] at hcl
      rw [show k - 4 + 1 = k - 3 by omega, show k - 4 + 2 = k - 2 by omega,
        show k - 3 + 1 = k - 2 by omega, show k - 2 + 1 = k - 1 by omega,
        hbs'_pre (i := k - 4) (by omega), hx', hy', hz',
        bsAt_lt bs (i := k - 4) (by omega), bsAt_lt bs (i := k - 3) (by omega),
        bsAt_lt bs (i := k - 2) (by omega), bsAt_lt bs (i := k - 1) (by omega)] at hcr
      push_cast [Nat.cast_sub (show 1 ≤ bs ⟨k - 3, by omega⟩ by omega),
        Nat.cast_sub (show 1 ≤ bs ⟨k - 1, by omega⟩ by omega)] at hcl hcr
      have hdiff : (2 : ℤ) * ((cliqueSeqSum bs').edgeFinset.card : ℤ) -
          (2 : ℤ) * ((cliqueSeqSum bs).edgeFinset.card : ℤ) =
          2 * ((bs ⟨k - 1, by omega⟩ : ℤ) + (bs ⟨k - 3, by omega⟩ : ℤ) -
            (bs ⟨k - 4, by omega⟩ : ℤ) - 1) := by linarith [he1, he2, hcl, hcr]
      simp_rw [card_edgeFinset_eq_natCard] at hdiff ⊢; omega
    have hv_pair := hvalid bs' hk1 hbs' hsum' hint' (hcs_m.trans hedges_gt.le)
    have htr_ge : T ≤ (cliqueSeqSum bs').maxTransmission := by
      have hb0' : bs' ⟨0, hk1⟩ = 1 := by
        simp [bs', show ¬ (0 = k - 3) by omega, show ¬ (0 = k - 2) by omega,
          show ¬ (0 = k - 1) by omega, hb0]
      have hu0 := transmission_zero_cliqueSeqSum hk1 hbs' hb0' ⟨0, hbs' _⟩
      have hu := (transmission_zero_cliqueSeqSum hk1 hbs hb0 ⟨0, hbs _⟩).symm.trans htr0
      have htd := sum_range_sub_window (fun i ↦ ((i * bsAt bs' i : ℕ) : ℤ))
        (fun i ↦ ((i * bsAt bs i : ℕ) : ℤ)) (a := k - 3) (c := 3) (c' := 3) (m := k) (m' := k)
        (by omega) (by omega) rfl (fun _ hi ↦ by rw [hbs'_pre hi]) (fun _ hi ↦ by omega)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero] at htd
      rw [show k - 3 + 1 = k - 2 by omega, show k - 3 + 2 = k - 1 by omega, hx', hy', hz',
        bsAt_lt bs (i := k - 3) (by omega), bsAt_lt bs (i := k - 2) (by omega),
        bsAt_lt bs (i := k - 1) (by omega)] at htd
      push_cast [Nat.cast_sub (show 1 ≤ bs ⟨k - 3, by omega⟩ by omega),
        Nat.cast_sub (show 1 ≤ bs ⟨k - 1, by omega⟩ by omega),
        Nat.cast_sub (show 3 ≤ k by omega), Nat.cast_sub (show 2 ≤ k by omega),
        Nat.cast_sub hk1] at htd
      have hu0z := congrArg (Nat.cast (R := ℤ)) hu0
      have huz := congrArg (Nat.cast (R := ℤ)) hu
      push_cast at hu0z huz
      have heq_tr : (cliqueSeqSum bs').transmission ⟨⟨0, hk1⟩, ⟨0, hbs' _⟩⟩ = T := by
        have : ((cliqueSeqSum bs').transmission ⟨⟨0, hk1⟩, ⟨0, hbs' _⟩⟩ : ℤ) = (T : ℤ) := by
          linarith [htd, hu0z, huz]
        exact_mod_cast this
      exact heq_tr ▸ (cliqueSeqSum bs').transmission_le_maxTransmission _
    have := hv_pair.2 (le_antisymm hv_pair.1 htr_ge); omega
  · -- Subcase B: `bs (k - 1) = 1` (`k - 1 ≥ 3` blocks remain)
    have hlast1 : bs ⟨k - 1, by omega⟩ = 1 := by omega
    let bs' : Fin (k - 1) → ℕ := fun i ↦
      if i.val = k - 3 then bs ⟨i.val, by omega⟩ - 1
      else if i.val = k - 2 then bs ⟨i.val, by omega⟩ + 2
      else bs ⟨i.val, by omega⟩
    have hk1' : 1 ≤ k - 1 := by omega
    have hbs'_pre : ∀ {i : ℕ}, i < k - 3 → bsAt bs' i = bsAt bs i := fun {i} hi ↦ by
      rw [bsAt_lt bs' (by omega), bsAt_lt bs (by omega)]; simp only [bs']; split_ifs <;> omega
    have hx' : bsAt bs' (k - 3) = bs ⟨k - 3, by omega⟩ - 1 := by
      rw [bsAt_lt bs' (by omega)]; simp only [bs']; split_ifs <;> omega
    have hy' : bsAt bs' (k - 2) = bs ⟨k - 2, by omega⟩ + 2 := by
      rw [bsAt_lt bs' (by omega)]; simp only [bs']; split_ifs <;> omega
    have hbs' : ∀ i, 0 < bs' i := fun i ↦ by
      simp only [bs']; split_ifs with h1 h2
      · have hi : (⟨i.val, by omega⟩ : Fin k) = ⟨k - 3, by omega⟩ := Fin.ext h1
        rw [hi]; omega
      · omega
      · exact hbs _
    have hsum' : ∑ i : Fin (k - 1), bs' i = n := by
      rw [sum_bs_eq_range, ← hsum, sum_bs_eq_range]
      refine sum_range_eq_of_window (bsAt bs') (bsAt bs) (a := k - 3) (c := 2) (c' := 3)
        (by omega) (by omega) (by omega) (fun _ hi ↦ hbs'_pre hi) (fun _ hi ↦ by omega) ?_
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero]
      rw [show k - 3 + 1 = k - 2 by omega, show k - 3 + 2 = k - 1 by omega, hx', hy',
        bsAt_lt bs (i := k - 3) (by omega), bsAt_lt bs (i := k - 2) (by omega),
        bsAt_lt bs (i := k - 1) (by omega), hlast1]; omega
    have hint' : ∀ i : Fin (k - 1), 0 < i.val → i.val + 1 < k - 1 → κ ≤ bs' i :=
      fun i hi0 hik ↦ by
        simp only [bs']; split_ifs with h1 h2
        · have hi : (⟨i.val, by omega⟩ : Fin k) = ⟨k - 3, by omega⟩ := Fin.ext h1
          rw [hi]; omega
        · omega
        · exact hint ⟨i.val, by omega⟩ hi0 (by dsimp; omega)
    have hedges_gt : (cliqueSeqSum bs).edgeFinset.card < (cliqueSeqSum bs').edgeFinset.card := by
      have he1 := two_mul_edges_cliqueSeqSum_int bs
      have he2 := two_mul_edges_cliqueSeqSum_int bs'
      have hcl := sum_range_sub_window
        (fun i ↦ (bsAt bs' i : ℤ) * ((bsAt bs' i : ℤ) - 1))
        (fun i ↦ (bsAt bs i : ℤ) * ((bsAt bs i : ℤ) - 1))
        (a := k - 3) (c := 2) (c' := 3) (m := k - 1) (m' := k) (by omega) (by omega) (by omega)
        (fun _ hi ↦ by rw [hbs'_pre hi]) (fun _ hi ↦ by omega)
      have hcr := sum_range_sub_window
        (fun i ↦ (bsAt bs' i : ℤ) * (bsAt bs' (i + 1) : ℤ))
        (fun i ↦ (bsAt bs i : ℤ) * (bsAt bs (i + 1) : ℤ))
        (a := k - 4) (c := 2) (c' := 3) (m := k - 1 - 1) (m' := k - 1) (by omega) (by omega)
        (by omega) (fun _ hi ↦ by rw [hbs'_pre (by omega), hbs'_pre (by omega)])
        (fun _ hi ↦ by omega)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero] at hcl hcr
      rw [show k - 3 + 1 = k - 2 by omega, show k - 3 + 2 = k - 1 by omega, hx', hy',
        bsAt_lt bs (i := k - 3) (by omega), bsAt_lt bs (i := k - 2) (by omega),
        bsAt_lt bs (i := k - 1) (by omega), hlast1] at hcl
      rw [show k - 4 + 1 = k - 3 by omega, show k - 4 + 2 = k - 2 by omega,
        show k - 3 + 1 = k - 2 by omega, show k - 2 + 1 = k - 1 by omega,
        hbs'_pre (i := k - 4) (by omega), hx', hy',
        bsAt_lt bs (i := k - 4) (by omega), bsAt_lt bs (i := k - 3) (by omega),
        bsAt_lt bs (i := k - 2) (by omega), bsAt_lt bs (i := k - 1) (by omega), hlast1] at hcr
      push_cast [Nat.cast_sub (show 1 ≤ bs ⟨k - 3, by omega⟩ by omega)] at hcl hcr
      have hdiff : (2 : ℤ) * ((cliqueSeqSum bs').edgeFinset.card : ℤ) -
          (2 : ℤ) * ((cliqueSeqSum bs).edgeFinset.card : ℤ) =
          2 * ((bs ⟨k - 3, by omega⟩ : ℤ) - (bs ⟨k - 4, by omega⟩ : ℤ)) := by
        linarith [he1, he2, hcl, hcr]
      simp_rw [card_edgeFinset_eq_natCard] at hdiff ⊢; omega
    have hv_pair := hvalid bs' hk1' hbs' hsum' hint' (hcs_m.trans hedges_gt.le)
    have htr_ge : T ≤ (cliqueSeqSum bs').maxTransmission := by
      have hb0' : bs' ⟨0, hk1'⟩ = 1 := by
        simp [bs', show ¬ (0 = k - 3) by omega, show ¬ (0 = k - 2) by omega, hb0]
      have hu0 := transmission_zero_cliqueSeqSum hk1' hbs' hb0' ⟨0, hbs' _⟩
      have hu := (transmission_zero_cliqueSeqSum hk1 hbs hb0 ⟨0, hbs _⟩).symm.trans htr0
      have htd := sum_range_sub_window (fun i ↦ ((i * bsAt bs' i : ℕ) : ℤ))
        (fun i ↦ ((i * bsAt bs i : ℕ) : ℤ)) (a := k - 3) (c := 2) (c' := 3)
        (m := k - 1) (m' := k) (by omega) (by omega) (by omega)
        (fun _ hi ↦ by rw [hbs'_pre hi]) (fun _ hi ↦ by omega)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero] at htd
      rw [show k - 3 + 1 = k - 2 by omega, show k - 3 + 2 = k - 1 by omega, hx', hy',
        bsAt_lt bs (i := k - 3) (by omega), bsAt_lt bs (i := k - 2) (by omega),
        bsAt_lt bs (i := k - 1) (by omega), hlast1] at htd
      push_cast [Nat.cast_sub (show 1 ≤ bs ⟨k - 3, by omega⟩ by omega),
        Nat.cast_sub (show 3 ≤ k by omega), Nat.cast_sub (show 2 ≤ k by omega),
        Nat.cast_sub hk1] at htd
      have hu0z := congrArg (Nat.cast (R := ℤ)) hu0
      have huz := congrArg (Nat.cast (R := ℤ)) hu
      push_cast at hu0z huz
      have heq_tr : (cliqueSeqSum bs').transmission ⟨⟨0, hk1'⟩, ⟨0, hbs' _⟩⟩ = T := by
        have : ((cliqueSeqSum bs').transmission ⟨⟨0, hk1'⟩, ⟨0, hbs' _⟩⟩ : ℤ) = (T : ℤ) := by
          linarith [htd, hu0z, huz]
        exact_mod_cast this
      exact heq_tr ▸ (cliqueSeqSum bs').transmission_le_maxTransmission _
    have := hv_pair.2 (le_antisymm hv_pair.1 htr_ge); omega

private lemma isKappaPathComplete_of_maximal {n m κ : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hκ : 1 ≤ κ) (hn : 2 * κ + 2 ≤ n) (hm_ub : m ≤ (n - 1).choose 2)
    (hcard : Fintype.card V = n) (hconn : G.IsVertexConnected κ) (hm : m ≤ G.edgeFinset.card)
    (hmax_tr : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      H.IsVertexConnected κ → m ≤ H.edgeFinset.card → H.maxTransmission ≤ G.maxTransmission)
    (hmax_edge : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      H.IsVertexConnected κ → m ≤ H.edgeFinset.card →
      H.maxTransmission = G.maxTransmission → H.edgeFinset.card ≤ G.edgeFinset.card) :
    IsKappaPathComplete κ G := by
  classical
  have hG_conn : G.Connected := hconn.connected (Nat.cast_ne_zero.mpr (by omega))
  have : Nonempty V := hconn.nonempty
  -- Step 0: Lower bound `2 * n - κ - 1 ≤ G.maxTransmission`
  have htr_lb : 2 * n - κ - 1 ≤ G.maxTransmission := by
    let P0 := pkKappa n ((n - 1).choose 2) κ
    have eV : V ≃ Fin n := Fintype.equivFinOfCardEq hcard
    let H0 : SimpleGraph V := P0.comap eV
    have iso0 : H0 ≃g P0 := ⟨eV, Iff.rfl⟩
    have hH0_conn : H0.IsVertexConnected κ :=
      iso0.isVertexConnected_iff.mp (isVertexConnected_pkKappa hκ hn (le_refl _))
    have hH0_m : m ≤ H0.edgeFinset.card := by
      rw [iso0.card_edgeFinset_eq]
      exact hm_ub.trans (le_card_edgeFinset_pkKappa hκ hn (le_refl _))
    let G_top := kappaPathCompleteGraph κ 1 (n - 2 - κ) 1
    have hGtop_pc : IsKappaPathComplete κ G_top :=
      isKappaPathComplete_kappaPathCompleteGraph (le_refl 1) (by omega) (le_refl 1)
    have hGtop_card : Fintype.card (kappaPathCompleteVerts κ 1 (n - 2 - κ) 1) = n := by
      rw [card_kappaPathCompleteVerts]; omega
    have hGtop_edges : G_top.edgeFinset.card = (n - 1).choose 2 := by
      have h2 := two_mul_card_edgeFinset_kappaPathCompleteGraph (κ := κ) (l := 1)
        (a := n - 2 - κ) (b := 1) (le_refl 1)
      have hc := two_mul_choose_two_nat (n - 1)
      rw [show n - 2 - κ + 1 + κ = n - 1 by omega, show n - 1 - 1 = n - 2 by omega] at h2
      rw [show n - 1 - 1 = n - 2 by omega] at hc
      simp only [Nat.sub_self, mul_zero, zero_mul, zero_add, mul_one] at h2
      dsimp [G_top]; omega
    have hrem_le : G_top.remoteness ≤ P0.remoteness :=
      remoteness_le_pkKappa hκ hn (le_refl _) hGtop_card hGtop_pc hGtop_edges.ge
    have hden_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 4 ≤ n by omega)
      linarith
    rw [remoteness_def, remoteness_def, hGtop_card, Fintype.card_fin,
      div_le_div_iff_of_pos_right hden_pos] at hrem_le
    have htr_top : G_top.maxTransmission = 2 * n - κ - 1 := by
      have h2 := two_mul_maxTransmission_kappaPathCompleteGraph (κ := κ) (l := 1)
        (a := n - 2 - κ) (b := 1) hκ (le_refl 1) (by omega) (le_refl 1)
      have : 2 * G_top.maxTransmission = 4 * n - 2 * κ - 2 := by
        dsimp [G_top]; rw [h2, show n - 2 - κ + 1 = n - 1 - κ by omega]; omega
      omega
    have hle1 : 2 * n - κ - 1 ≤ P0.maxTransmission := by
      rw [← htr_top]; exact_mod_cast hrem_le
    exact hle1.trans (iso0.maxTransmission_eq ▸ hmax_tr H0 hH0_conn hH0_m)
  -- Step 1: Distance-layer partition & Claim 1 (`G ≃g cliqueSeqSum bs`)
  obtain ⟨v, hv⟩ := G.exists_transmission_eq_maxTransmission
  obtain ⟨k, bs, e, hk1, hbs, hbs0_fn, hev0, _, hle_map, htr_v⟩ :=
    hG_conn.exists_iso_le_cliqueSeqSum_of_dist v
  have hbs0 : bs ⟨0, hk1⟩ = 1 := hbs0_fn hk1
  have hsum_bs : ∑ i : Fin k, bs i = n := by
    rw [← card_cliqueSeqSum_verts, ← Fintype.card_congr e, hcard]
  let H1 : SimpleGraph V := (cliqueSeqSum bs).comap e
  let iso1 : H1 ≃g cliqueSeqSum bs := ⟨e, Iff.rfl⟩
  have hGH1 : G ≤ H1 := fun x y hadj ↦
    hle_map ⟨e.injective.ne hadj.ne, x, y, hadj, rfl, rfl⟩
  have hH1_vc : H1.IsVertexConnected κ := hconn.mono hGH1
  have hsub_ef : G.edgeFinset ⊆ H1.edgeFinset := by
    intro ed hed; simp only [mem_edgeFinset] at hed ⊢; exact SimpleGraph.edgeSet_mono hGH1 hed
  have hH1_m : m ≤ H1.edgeFinset.card :=
    (card_edgeFinset_congr G _ _ ▸ hm).trans (Finset.card_le_card hsub_ef)
  have hH1_tr : H1.maxTransmission = G.maxTransmission := by
    refine le_antisymm (hG_conn.maxTransmission_anti hGH1) ?_
    have hv1 : H1.transmission v = G.maxTransmission := by
      rw [← iso1.transmission_eq v]; exact htr_v.symm.trans hv
    exact hv1 ▸ H1.transmission_le_maxTransmission v
  have hG_eq_H1 : G = H1 := by
    have hle_card := hmax_edge H1 hH1_vc hH1_m hH1_tr
    simp_rw [card_edgeFinset_eq_natCard] at hle_card
    have hle_ef : H1.edgeFinset.card ≤ G.edgeFinset.card := by
      simp_rw [card_edgeFinset_eq_natCard]; exact hle_card
    have heq_ef := Finset.eq_of_subset_of_card_le hsub_ef hle_ef
    ext x y; rw [← mem_edgeSet, ← mem_edgeSet, ← mem_edgeFinset, ← mem_edgeFinset, heq_ef]
  have iso_cs : G ≃g cliqueSeqSum bs := hG_eq_H1 ▸ iso1
  have hcs_vc : (cliqueSeqSum bs).IsVertexConnected κ := iso_cs.isVertexConnected_iff.mpr hconn
  have hcs_m : m ≤ (cliqueSeqSum bs).edgeFinset.card := by
    have hm' : m ≤ G.edgeFinset.card := card_edgeFinset_congr G _ _ ▸ hm
    rwa [← iso_cs.card_edgeFinset_eq]
  have hint_bs : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → κ ≤ bs i :=
    fun i hi0 hik ↦ cliqueSeqSum_isVertexConnected_le hcs_vc hi0 hik (hbs _) (hbs _)
  have htr_ev : (cliqueSeqSum bs).transmission ⟨⟨0, hk1⟩, ⟨0, hbs _⟩⟩ = G.maxTransmission := by
    rcases hx : e v with ⟨ri, rx⟩
    have hri_val : ri.val = 0 := by
      have h1 := congrArg (fun z : Σ i : Fin k, Fin (bs i) ↦ z.1.val) hx
      dsimp at h1; omega
    obtain rfl : ri = ⟨0, hk1⟩ := Fin.ext hri_val
    have hsub : Subsingleton (Fin (bs ⟨0, hk1⟩)) := by rw [hbs0]; infer_instance
    rw [hsub.elim ⟨0, hbs _⟩ rx, ← hx, ← htr_v, hv]
  have hvalid : ∀ {k' : ℕ} (bs' : Fin k' → ℕ) [DecidableRel (cliqueSeqSum bs').Adj],
      1 ≤ k' → (∀ i, 0 < bs' i) → ∑ i : Fin k', bs' i = n →
      (∀ i : Fin k', 0 < i.val → i.val + 1 < k' → κ ≤ bs' i) →
      m ≤ (cliqueSeqSum bs').edgeFinset.card →
      (cliqueSeqSum bs').maxTransmission ≤ G.maxTransmission ∧
        ((cliqueSeqSum bs').maxTransmission = G.maxTransmission →
          (cliqueSeqSum bs').edgeFinset.card ≤ (cliqueSeqSum bs).edgeFinset.card) := by
    intro k' bs' _ hk' hbs' hsum' hint' hm'
    have hvc' : (cliqueSeqSum bs').IsVertexConnected κ :=
      isVertexConnected_cliqueSeqSum hk' hbs' (by omega) hint'
    have e' : V ≃ Σ i : Fin k', Fin (bs' i) :=
      Fintype.equivOfCardEq (by rw [hcard, card_cliqueSeqSum_verts, hsum'])
    let H' : SimpleGraph V := (cliqueSeqSum bs').comap e'
    have iso' : H' ≃g cliqueSeqSum bs' := ⟨e', Iff.rfl⟩
    have hH'_vc : H'.IsVertexConnected κ := iso'.isVertexConnected_iff.mp hvc'
    have hH'_m : m ≤ H'.edgeFinset.card := by
      rw [iso'.card_edgeFinset_eq]; simp_rw [card_edgeFinset_eq_natCard] at hm' ⊢; exact hm'
    refine ⟨iso'.maxTransmission_eq ▸ hmax_tr H' hH'_vc hH'_m, fun heq ↦ ?_⟩
    have hle := hmax_edge H' hH'_vc hH'_m (iso'.maxTransmission_eq.trans heq)
    have h1 := iso'.card_edgeFinset_eq; have h2 := iso_cs.card_edgeFinset_eq
    simp_rw [card_edgeFinset_eq_natCard] at hle h1 h2 ⊢; omega
  -- Step 2: `4 ≤ k` (`ecc ≥ 3`)
  have hk4 : 4 ≤ k := by
    have htr0 := (transmission_zero_cliqueSeqSum hk1 hbs hbs0 ⟨0, hbs _⟩).symm.trans htr_ev
    have hsum0 := (sum_bs_eq_range bs).symm.trans hsum_bs
    rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k) with rfl | rfl | rfl | hk4
    · simp at htr0; omega
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero] at htr0 hsum0
      rw [bsAt_lt bs (by decide), bsAt_lt bs (by decide)] at htr0 hsum0
      change 0 + bs ⟨0, hk1⟩ + bs ⟨1, by decide⟩ = n at hsum0
      rw [hbs0] at hsum0; omega
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero] at htr0 hsum0
      rw [bsAt_lt bs (by decide), bsAt_lt bs (by decide), bsAt_lt bs (by decide)] at htr0 hsum0
      change 0 + bs ⟨0, hk1⟩ + bs ⟨1, by decide⟩ + bs ⟨2, by decide⟩ = n at hsum0
      rw [hbs0] at hsum0
      have hb1 : κ ≤ bs ⟨1, by decide⟩ := hint_bs ⟨1, by decide⟩ (by decide) (by decide)
      omega
    · exact hk4
  -- Step 3: Claim 2 (`bs (d + 1) = κ` for `d + 4 < k`)
  have hclaim2 : ∀ d : ℕ, (hd : d + 4 < k) → bs ⟨d + 1, by omega⟩ = κ := by
    intro d; induction d with
    | zero =>
      intro hd
      exact claim_two_step hκ hk4 hbs hbs0 hsum_bs hcs_m htr_ev hint_bs
        (fun bs' _ hbs' hsum' hint' hm' ↦ (hvalid bs' hk1 hbs' hsum' hint' hm').1)
        (le_refl 1) hd (by simpa [hbs0] using hκ)
    | succ d ih =>
      intro hd
      have hprev : bs ⟨d + 1, by omega⟩ = κ := ih (by omega)
      exact claim_two_step hκ hk4 hbs hbs0 hsum_bs hcs_m htr_ev hint_bs
        (fun bs' _ hbs' hsum' hint' hm' ↦ (hvalid bs' hk1 hbs' hsum' hint' hm').1)
        (j := d + 2) (by omega) hd (by simpa using hprev.le)
  -- Step 4: Claim 3 (`bs (k - 3) = κ`)
  have hkm4 : bs ⟨k - 4, by omega⟩ ≤ κ := by
    rcases eq_or_lt_of_le hk4 with rfl | hk5
    · rw [show (⟨4 - 4, by omega⟩ : Fin 4) = ⟨0, hk1⟩ from rfl, hbs0]; exact hκ
    · have h2 := hclaim2 (k - 5) (by omega)
      rw [show (⟨k - 4, by omega⟩ : Fin k) = ⟨k - 5 + 1, by omega⟩ from Fin.ext (by dsimp; omega)]
      exact h2.le
  have hclaim3 : bs ⟨k - 3, by omega⟩ = κ :=
    claim_three_eq_kappa hκ hk4 hbs hbs0 hsum_bs hcs_m htr_ev hint_bs hkm4 hvalid
  -- Step 5: Assemble `IsKappaPathComplete κ G`
  have hmid : ∀ i : Fin k, 1 ≤ i.val → i.val + 2 < k → bs i = κ := fun i hi1 hik ↦ by
    by_cases hi3 : i.val + 3 < k
    · have h := hclaim2 (i.val - 1) (by omega)
      rwa [show (⟨i.val - 1 + 1, by omega⟩ : Fin k) = i from Fin.ext (by dsimp; omega)] at h
    · have hi_eq : i = ⟨k - 3, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hi_eq]; exact hclaim3
  obtain ⟨iso_kp⟩ := iso_kappaPathCompleteGraph_of_blocks hk4 hbs0 hmid
  rw [isKappaPathComplete_def]
  exact ⟨k - 3, bs ⟨k - 2, by omega⟩, bs ⟨k - 1, by omega⟩, by omega,
    hint_bs ⟨k - 2, by omega⟩ (by dsimp; omega) (by dsimp; omega), hbs _, ⟨iso_cs.trans iso_kp⟩⟩

private lemma exists_maximal_isVertexConnected {n m κ : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hκ : 1 ≤ κ) (hcard : Fintype.card V = n) (hconn : G.IsVertexConnected κ)
    (hm : m ≤ G.edgeFinset.card) :
    ∃ (G' : SimpleGraph V) (inst : DecidableRel G'.Adj),
      G'.IsVertexConnected κ ∧ m ≤ (@SimpleGraph.edgeFinset V G'
        (@SimpleGraph.fintypeEdgeSet V G' _ inst)).card ∧
      G.maxTransmission ≤ G'.maxTransmission ∧
      (∀ (H : SimpleGraph V) [DecidableRel H.Adj],
        H.IsVertexConnected κ → m ≤ H.edgeFinset.card →
        H.maxTransmission ≤ G'.maxTransmission) ∧
      (∀ (H : SimpleGraph V) [DecidableRel H.Adj],
        H.IsVertexConnected κ → m ≤ H.edgeFinset.card →
        H.maxTransmission = G'.maxTransmission →
        H.edgeFinset.card ≤ (@SimpleGraph.edgeFinset V G'
          (@SimpleGraph.fintypeEdgeSet V G' _ inst)).card) := by
  classical
  let M : ℕ := n * n + 1
  let P : SimpleGraph V → Prop := fun H ↦ H.IsVertexConnected κ ∧ m ≤ H.edgeFinset.card
  let score : SimpleGraph V → ℕ := fun H ↦ H.maxTransmission * M + H.edgeFinset.card
  have hed_lt : ∀ H : SimpleGraph V, H.edgeFinset.card < M := fun H ↦ by
    have hsub : H.edgeFinset ⊆ (⊤ : SimpleGraph V).edgeFinset := by
      intro e he; simp only [mem_edgeFinset] at he ⊢; exact SimpleGraph.edgeSet_mono le_top he
    have hle := (Finset.card_le_card hsub).trans_eq card_edgeFinset_top_eq_card_choose_two
    rw [hcard] at hle
    have hc : 2 * n.choose 2 ≤ n * n :=
      (two_mul_choose_two_nat n).trans_le (Nat.mul_le_mul_left n (Nat.sub_le n 1))
    dsimp [M]; omega
  have htr_bdd : ∀ H : SimpleGraph V, P H → H.maxTransmission ≤ n * n := fun H hH ↦ by
    have hHc : H.Connected := hH.1.connected (Nat.cast_ne_zero.mpr (by omega))
    have : Nonempty V := hH.1.nonempty
    obtain ⟨u, hu⟩ := H.exists_transmission_eq_maxTransmission
    have hzel := hHc.two_mul_transmission_le_mul_sub_one u
    rw [hu, hcard] at hzel
    have : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
    omega
  have hG_P : P G := ⟨hconn, by simp_rw [card_edgeFinset_eq_natCard] at hm ⊢; exact hm⟩
  obtain ⟨G', hG'P, hG'max⟩ := exists_argmax_bdd score (n * n * M + M) ⟨G, hG_P⟩ fun H hH ↦ by
    have := Nat.mul_le_mul_right M (htr_bdd H hH)
    have := hed_lt H; dsimp [score]; omega
  have htr_le : ∀ H : SimpleGraph V, P H → H.maxTransmission ≤ G'.maxTransmission := fun H hH ↦ by
    by_contra! hgt
    have hsc := hG'max H hH
    have hed := hed_lt G'
    have : (G'.maxTransmission + 1) * M ≤ H.maxTransmission * M := Nat.mul_le_mul_right M hgt
    dsimp [score] at hsc; linarith [add_mul G'.maxTransmission 1 M]
  refine ⟨G', Classical.decRel G'.Adj, hG'P.1, hG'P.2, htr_le G hG_P,
    fun H _ hH1 hH2 ↦ htr_le H ⟨hH1, by simp_rw [card_edgeFinset_eq_natCard] at hH2 ⊢; exact hH2⟩,
    fun H _ hH1 hH2 heq ↦ ?_⟩
  have hsc := hG'max H ⟨hH1, by simp_rw [card_edgeFinset_eq_natCard] at hH2 ⊢; exact hH2⟩
  dsimp [score] at hsc
  rw [heq] at hsc
  simp_rw [card_edgeFinset_eq_natCard] at hsc ⊢
  omega

/-- Every `κ`-vertex-connected graph `G` of order `n ≥ 2 * κ + 2` and size at least `m`
(`m ≤ (n - 1).choose 2`) is dominated in remoteness by some `κ`-connected path-complete graph `G'`
on the same vertex type with size at least `m`. -/
theorem exists_isKappaPathComplete_remoteness_ge {n m κ : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hκ : 1 ≤ κ) (hn : 2 * κ + 2 ≤ n) (hm_ub : m ≤ (n - 1).choose 2)
    (hcard : Fintype.card V = n) (hconn : G.IsVertexConnected κ) (hm : m ≤ G.edgeFinset.card) :
    ∃ (G' : SimpleGraph V) (inst : DecidableRel G'.Adj),
      IsKappaPathComplete κ G' ∧ G'.IsVertexConnected κ ∧
      m ≤ (@SimpleGraph.edgeFinset V G' (@SimpleGraph.fintypeEdgeSet V G' _ inst)).card ∧
      G.remoteness ≤ G'.remoteness := by
  obtain ⟨G', inst, hG'vc, hG'm, htr_le, hmax_tr, hmax_ed⟩ :=
    exists_maximal_isVertexConnected hκ hcard hconn hm
  let _ : DecidableRel G'.Adj := inst
  have hpc : IsKappaPathComplete κ G' :=
    isKappaPathComplete_of_maximal hκ hn hm_ub hcard hG'vc hG'm hmax_tr hmax_ed
  have hden : (0 : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
    rw [hcard]; have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 4 ≤ n by omega)
    linarith
  refine ⟨G', inst, hpc, hG'vc, hG'm, ?_⟩
  rw [remoteness_def, remoteness_def]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr htr_le) hden

/-- Every `κ`-vertex-connected `(n, m)`-graph `G` (`1 ≤ κ`, `2 * κ + 2 ≤ n`,
`m ≤ (n - 1).choose 2`) satisfies `G.remoteness ≤ (pkKappa n m κ).remoteness`. -/
theorem remoteness_le_pkKappa_of_isVertexConnected {n m κ : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hκ : 1 ≤ κ) (hn : 2 * κ + 2 ≤ n) (hm_ub : m ≤ (n - 1).choose 2)
    (hcard : Fintype.card V = n) (hconn : G.IsVertexConnected κ) (hm : m ≤ G.edgeFinset.card) :
    G.remoteness ≤ (pkKappa n m κ).remoteness := by
  obtain ⟨G', inst, hpc, _, hG'm, hrem⟩ :=
    exists_isKappaPathComplete_remoteness_ge hκ hn hm_ub hcard hconn hm
  let _ : DecidableRel G'.Adj := inst
  exact hrem.trans (remoteness_le_pkKappa hκ hn hm_ub hcard hpc hG'm)

/-! ### 2. Erratum 2 Counterexamples for Theorem 3.3(a) -/

private lemma isVertexConnected_two_cycleGraph_five : (cycleGraph 5).IsVertexConnected 2 := by
  have hstep : ∀ z : Fin 5, ∀ x : Fin 5, x ≠ z →
      ∃ p : (cycleGraph 5).Walk (z + 1) x, z ∉ p.support := fun z x hxz ↦ by
    have h12 : (cycleGraph 5).Adj (z + 1) (z + 2) := by fin_cases z <;> decide
    have h23 : (cycleGraph 5).Adj (z + 2) (z + 3) := by fin_cases z <;> decide
    have h34 : (cycleGraph 5).Adj (z + 3) (z + 4) := by fin_cases z <;> decide
    have hcases : x = z + 1 ∨ x = z + 2 ∨ x = z + 3 ∨ x = z + 4 := by
      fin_cases z <;> fin_cases x <;> first | exact absurd rfl hxz | decide
    rcases hcases with rfl | rfl | rfl | rfl
    · exact ⟨.nil, by fin_cases z <;> decide⟩
    · exact ⟨.cons h12 .nil,
        by simp only [Walk.support_cons, Walk.support_nil]; fin_cases z <;> decide⟩
    · exact ⟨.cons h12 (.cons h23 .nil),
        by simp only [Walk.support_cons, Walk.support_nil]; fin_cases z <;> decide⟩
    · exact ⟨.cons h12 (.cons h23 (.cons h34 .nil)),
        by simp only [Walk.support_cons, Walk.support_nil]; fin_cases z <;> decide⟩
  rw [isVertexConnected_def]
  refine ⟨by rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]; norm_num, fun u v ↦ ?_⟩
  rw [isVertexReachable_iff_exists_walk]
  intro s hs hu hv
  rcases s.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · obtain ⟨p⟩ := (connected_cycleGraph_add_one (n := 4)) u v; exact ⟨p, by simp⟩
  · have hs1 : s.encard ≤ 1 := Order.le_of_lt_add_one (by change s.encard < 1 + 1; exact hs)
    have hsub : s.Subsingleton := Set.encard_le_one_iff_subsingleton.mp hs1
    obtain ⟨pu, hpu⟩ := hstep z u (fun h ↦ hu (h ▸ hz))
    obtain ⟨pv, hpv⟩ := hstep z v (fun h ↦ hv (h ▸ hz))
    refine ⟨pu.reverse.append pv, fun x hx hxs ↦ ?_⟩
    rw [hsub hxs hz] at hx
    rcases (Walk.mem_support_append_iff _ _).mp hx with h1 | h2
    · exact hpu (List.mem_reverse.mp (pu.support_reverse ▸ h1))
    · exact hpv h2

/-- Counterexample to the unguarded statement of Theorem 3.3(a) (`arXiv:2405.15058v1`) without
`2 * κ + 2 ≤ n` at `(n, m, κ) = (5, 5, 2)`: `cycleGraph 5` is `2`-vertex-connected of order `5` and
size `5 ≤ (5 - 1).choose 2`, whereas no `2`-connected path-complete graph of order `5` exists. -/
theorem erratum_thm_3_3_a_c5_counterexample :
    Fintype.card (Fin 5) = 5 ∧ (cycleGraph 5).IsVertexConnected 2 ∧
      (cycleGraph 5).edgeFinset.card = 5 ∧ 5 ≤ (5 - 1).choose 2 ∧
      ¬ ∃ (V : Type u) (_ : Fintype V) (H : SimpleGraph V),
        Fintype.card V = 5 ∧ IsKappaPathComplete 2 H := by
  refine ⟨Fintype.card_fin 5, isVertexConnected_two_cycleGraph_five, by decide, by decide, ?_⟩
  rintro ⟨_, _, _, hcard, hH⟩; have := hH.two_mul_add_two_le_card; omega

/-- Counterexample to the unguarded statement of Theorem 3.3(a) (`arXiv:2405.15058v1`) without
`2 * κ + 2 ≤ n` at `(n, m, κ) = (3, 1, 1)`: `pathGraph 3` is `1`-vertex-connected of order `3` with
`1 ≤ |E(P_3)|` and `1 ≤ (3 - 1).choose 2`, whereas no `1`-connected path-complete graph of order
`3` exists. -/
theorem erratum_thm_3_3_a_p3_counterexample :
    Fintype.card (Fin 3) = 3 ∧ (pathGraph 3).IsVertexConnected 1 ∧
      1 ≤ (pathGraph 3).edgeFinset.card ∧ 1 ≤ (3 - 1).choose 2 ∧
      ¬ ∃ (V : Type u) (_ : Fintype V) (H : SimpleGraph V),
        Fintype.card V = 3 ∧ IsKappaPathComplete 1 H := by
  refine ⟨Fintype.card_fin 3, isVertexConnected_one.mpr ⟨connected_pathGraph_add_one 2,
    inferInstance⟩, by decide, by decide, ?_⟩
  rintro ⟨_, _, _, hcard, hH⟩; have := hH.two_mul_add_two_le_card; omega

/-! ### 3. Theorem 3.3(b): Equality Characterization -/

/-- Equality characterization for `κ`-vertex-connected `(n, m)`-graphs when
`m ≡ (n - 1).choose 2 [MOD κ]` and `kappaMinSize n κ ≤ m ≤ (n - 1).choose 2`: equality
`G.remoteness = (pkKappa n m κ).remoteness` holds if and only if `G` is isomorphic to
`pkKappa n m κ` (with `2 * κ + 2 ≤ n` deduced automatically without an extra binder). -/
theorem remoteness_eq_pkKappa_iff {n m κ : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hκ : 1 ≤ κ) (hcard : Fintype.card V = n) (hconn : G.IsVertexConnected κ)
    (hm : m ≤ G.edgeFinset.card) (hmod : m ≡ (n - 1).choose 2 [MOD κ])
    (hmin : kappaMinSize n κ ≤ (m : ℝ)) (hm_ub : m ≤ (n - 1).choose 2) :
    G.remoteness = (pkKappa n m κ).remoteness ↔ Nonempty (G ≃g pkKappa n m κ) := by
  refine ⟨fun hrem ↦ ?_, fun ⟨e⟩ ↦ e.remoteness_eq⟩
  have hn_k1 : κ + 1 ≤ n := by
    have h := hconn.add_one_le_natCard; rwa [Nat.card_eq_fintype_card, hcard] at h
  have hn : 2 * κ + 2 ≤ n :=
    two_mul_add_two_le_of_kappaMinSize_le hκ hn_k1 (hmin.trans (by exact_mod_cast hm_ub))
  have hpk_card : (pkKappa n m κ).edgeFinset.card = m :=
    card_edgeFinset_pkKappa_eq_of_modEq hκ hn hm_ub hmin hmod
  obtain ⟨G', inst, hG'vc, hG'm, htr_le, hmax_tr, hmax_ed⟩ :=
    exists_maximal_isVertexConnected hκ hcard hconn hm
  let _ : DecidableRel G'.Adj := inst
  have hG'pc : IsKappaPathComplete κ G' :=
    isKappaPathComplete_of_maximal hκ hn hm_ub hcard hG'vc hG'm hmax_tr hmax_ed
  have hden_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 4 ≤ n by omega)
    linarith
  have hG'_rem_le : G'.remoteness ≤ (pkKappa n m κ).remoteness :=
    remoteness_le_pkKappa hκ hn hm_ub hcard hG'pc hG'm
  have hG_le_G'_rem : G.remoteness ≤ G'.remoteness := by
    rw [remoteness_def, remoteness_def, hcard]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr htr_le) hden_pos.le
  have hG'_rem_eq : G'.remoteness = (pkKappa n m κ).remoteness :=
    le_antisymm hG'_rem_le (hrem ▸ hG_le_G'_rem)
  have htr_eq : G.maxTransmission = G'.maxTransmission := by
    have h := hrem.trans hG'_rem_eq.symm
    rw [remoteness_def, remoteness_def, hcard, div_eq_div_iff hden_pos.ne' hden_pos.ne'] at h
    exact_mod_cast (show (G.maxTransmission : ℝ) = (G'.maxTransmission : ℝ) by nlinarith)
  have hG'_card_eq : G'.edgeFinset.card = m := by
    have hpk_pc := isKappaPathComplete_pkKappa hκ hn hm_ub
    have h1 := hG'pc.remoteness_eq hκ; have h2 := hpk_pc.remoteness_eq hκ
    rw [hcard] at h1; rw [Fintype.card_fin, hpk_card] at h2
    have heq_div : (G'.edgeFinset.card : ℝ) / ((κ : ℝ) * ((n : ℝ) - 1)) =
        (m : ℝ) / ((κ : ℝ) * ((n : ℝ) - 1)) := by linarith [hG'_rem_eq, h1, h2]
    have hκn_ne : (κ : ℝ) * ((n : ℝ) - 1) ≠ 0 := mul_ne_zero (by positivity) hden_pos.ne'
    rw [div_eq_div_iff hκn_ne hκn_ne] at heq_div
    exact_mod_cast mul_right_cancel₀ hκn_ne heq_div
  have hG_card_eq : G.edgeFinset.card = m :=
    le_antisymm ((hmax_ed G hconn hm htr_eq).trans_eq hG'_card_eq) hm
  have hG_pc : IsKappaPathComplete κ G :=
    isKappaPathComplete_of_maximal hκ hn hm_ub hcard hconn hm
      (fun H _ hHvc hHm ↦ htr_eq.symm ▸ hmax_tr H hHvc hHm)
      (fun H _ hHvc hHm hHtr ↦
        (hmax_ed H hHvc hHm (hHtr.trans htr_eq)).trans_eq (hG'_card_eq.trans hG_card_eq.symm))
  exact iso_pkKappa_of_card_edgeFinset_eq hκ hn hm_ub hcard hG_pc (hG_card_eq.trans hpk_card.symm)

/-! ### 4. Corollary 3.4: Closed-Form Linear Upper Bound and Sharpness -/

/-- Smallest integer `m* ≥ m` congruent to `(n - 1).choose 2` modulo `κ` (for `1 ≤ κ`). -/
def kappaMStar (n m κ : ℕ) : ℕ :=
  m + (((n - 1).choose 2) % κ + κ - m % κ) % κ

/-- Definitional unfolding of `kappaMStar`. -/
theorem kappaMStar_def (n m κ : ℕ) :
    kappaMStar n m κ = m + (((n - 1).choose 2) % κ + κ - m % κ) % κ := by rfl

/-- Least-element specification of `kappaMStar n m κ` for `1 ≤ κ`. -/
theorem kappaMStar_spec {n m κ : ℕ} (hκ : 1 ≤ κ) :
    m ≤ kappaMStar n m κ ∧ kappaMStar n m κ ≡ (n - 1).choose 2 [MOD κ] ∧
      ∀ m' : ℕ, m ≤ m' → m' ≡ (n - 1).choose 2 [MOD κ] → kappaMStar n m κ ≤ m' := by
  rw [kappaMStar_def]
  let a := m % κ; let b := ((n - 1).choose 2) % κ
  have ha : a < κ := Nat.mod_lt _ hκ; have hb : b < κ := Nat.mod_lt _ hκ
  have hm_div : κ * (m / κ) + a = m := Nat.div_add_mod m κ
  rcases le_or_gt a b with hab | hba
  · have hmod_diff : (b + κ - a) % κ = b - a := by
      rw [show b + κ - a = (b - a) + κ * 1 by omega, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega)]
    rw [hmod_diff]; refine ⟨by omega, ?_, fun m' hmm' hmod' ↦ ?_⟩
    · rw [Nat.ModEq, show m + (b - a) = b + κ * (m / κ) by omega, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt hb
    · have hm'_div : κ * (m' / κ) + b = m' := by
        have h1 := Nat.div_add_mod m' κ; have h2 : m' % κ = b := hmod'; omega
      by_contra! hlt
      have hdiv_lt : m' / κ < m / κ := by
        by_contra! hge; have := Nat.mul_le_mul_left κ hge; omega
      have hmul := Nat.mul_le_mul_left κ (show m' / κ + 1 ≤ m / κ by omega)
      rw [mul_add, mul_one] at hmul; omega
  · have hmod_diff : (b + κ - a) % κ = b + κ - a := Nat.mod_eq_of_lt (by omega)
    rw [hmod_diff]; refine ⟨by omega, ?_, fun m' hmm' hmod' ↦ ?_⟩
    · have heq : m + (b + κ - a) = b + κ * (m / κ + 1) := by rw [mul_add, mul_one]; omega
      rw [Nat.ModEq, heq, Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt hb
    · have hm'_div : κ * (m' / κ) + b = m' := by
        have h1 := Nat.div_add_mod m' κ; have h2 : m' % κ = b := hmod'; omega
      have hdiv_gt : m / κ + 1 ≤ m' / κ := by
        by_contra! hle; have := Nat.mul_le_mul_left κ (show m' / κ ≤ m / κ by omega); omega
      have hmul := Nat.mul_le_mul_left κ hdiv_gt; rw [mul_add, mul_one] at hmul; omega

/-- Whenever `m ≡ (n - 1).choose 2 [MOD κ]` (`1 ≤ κ`), `kappaMStar n m κ = m`. -/
theorem kappaMStar_eq_self_of_modEq {n m κ : ℕ} (hκ : 1 ≤ κ)
    (hmod : m ≡ (n - 1).choose 2 [MOD κ]) : kappaMStar n m κ = m :=
  le_antisymm ((kappaMStar_spec hκ).2.2 m (le_refl m) hmod) (kappaMStar_spec hκ).1

/-- At `κ = 1`, `kappaMStar n m 1 = m`. -/
@[simp] theorem kappaMStar_one (n m : ℕ) : kappaMStar n m 1 = m := by
  simp [kappaMStar_def, Nat.mod_one]

/-- Under `1 ≤ κ`, `κ + 1 ≤ n`, and `kappaMinSize n κ ≤ m ≤ (n - 1).choose 2`, the extremal graph
`pkKappa n m κ` has exact size `kappaMStar n m κ`. -/
theorem card_edgeFinset_pkKappa_eq_kappaMStar {n m κ : ℕ}
    (hκ : 1 ≤ κ) (hn : κ + 1 ≤ n) (hmin : kappaMinSize n κ ≤ (m : ℝ))
    (hm_ub : m ≤ (n - 1).choose 2) :
    (pkKappa n m κ).edgeFinset.card = kappaMStar n m κ := by
  have hn2 := two_mul_add_two_le_of_kappaMinSize_le hκ hn (hmin.trans (by exact_mod_cast hm_ub))
  obtain ⟨_, _, hm_pk, _, hmin_pk, _⟩ := pkKappa_spec.{0} hκ hn2 hm_ub
  obtain ⟨hmod_pk, hleast_pk⟩ := hmin_pk hmin
  obtain ⟨hm_st, hmod_st, hleast_st⟩ := kappaMStar_spec (n := n) (m := m) hκ
  exact le_antisymm (hleast_pk _ hm_st hmod_st) (hleast_st _ hm_pk hmod_pk)

/-- Closed-form linear remoteness evaluation of `pkKappa n m κ` in terms of `kappaMStar n m κ`. -/
theorem remoteness_pkKappa_eq_linear {n m κ : ℕ}
    (hκ : 1 ≤ κ) (hn : κ + 1 ≤ n) (hmin : kappaMinSize n κ ≤ (m : ℝ))
    (hm_ub : m ≤ (n - 1).choose 2) :
    (pkKappa n m κ).remoteness =
      (n : ℝ) / (2 * (κ : ℝ)) + 2 - 1 / (κ : ℝ) - ((κ : ℝ) - 1) / ((n : ℝ) - 1) -
        (kappaMStar n m κ : ℝ) / ((κ : ℝ) * ((n : ℝ) - 1)) := by
  have hn2 := two_mul_add_two_le_of_kappaMinSize_le hκ hn (hmin.trans (by exact_mod_cast hm_ub))
  rw [remoteness_pkKappa_eq hκ hn2 hm_ub, card_edgeFinset_pkKappa_eq_kappaMStar hκ hn hmin hm_ub]

/-- Closed-form linear remoteness upper bound for `κ`-vertex-connected `(n, m)`-graphs with size
at least `m`. -/
theorem remoteness_le_linear_of_isVertexConnected_of_le {n m κ : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hκ : 1 ≤ κ) (hcard : Fintype.card V = n) (hconn : G.IsVertexConnected κ)
    (hm : m ≤ G.edgeFinset.card) (hmin : kappaMinSize n κ ≤ (m : ℝ))
    (hm_ub : m ≤ (n - 1).choose 2) :
    G.remoteness ≤
      (n : ℝ) / (2 * (κ : ℝ)) + 2 - 1 / (κ : ℝ) - ((κ : ℝ) - 1) / ((n : ℝ) - 1) -
        (kappaMStar n m κ : ℝ) / ((κ : ℝ) * ((n : ℝ) - 1)) := by
  have hn_k1 : κ + 1 ≤ n := by
    have h := hconn.add_one_le_natCard; rwa [Nat.card_eq_fintype_card, hcard] at h
  have hn2 := two_mul_add_two_le_of_kappaMinSize_le hκ hn_k1 (hmin.trans (by exact_mod_cast hm_ub))
  exact (remoteness_le_pkKappa_of_isVertexConnected hκ hn2 hm_ub hcard hconn hm).trans_eq
    (remoteness_pkKappa_eq_linear hκ hn_k1 hmin hm_ub)

/-- Closed-form linear remoteness upper bound for `κ`-vertex-connected graphs of order `n` and
exact size `m` (`kappaMinSize n κ ≤ m ≤ (n - 1).choose 2`). -/
theorem remoteness_le_linear_of_isVertexConnected {n m κ : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hκ : 1 ≤ κ) (hcard : Fintype.card V = n) (hconn : G.IsVertexConnected κ)
    (hm : G.edgeFinset.card = m) (hmin : kappaMinSize n κ ≤ (m : ℝ))
    (hm_ub : m ≤ (n - 1).choose 2) :
    G.remoteness ≤
      (n : ℝ) / (2 * (κ : ℝ)) + 2 - 1 / (κ : ℝ) - ((κ : ℝ) - 1) / ((n : ℝ) - 1) -
        (kappaMStar n m κ : ℝ) / ((κ : ℝ) * ((n : ℝ) - 1)) :=
  remoteness_le_linear_of_isVertexConnected_of_le hκ hcard hconn hm.ge hmin hm_ub

/-- Sharpness of the linear upper bound for every admissible `(n, m, κ)`: there exists a
`κ`-vertex-connected graph `H` on `Fin n` of exact size `m` attaining the bound with equality. -/
theorem exists_isVertexConnected_remoteness_eq_linear {n m κ : ℕ}
    (hκ : 1 ≤ κ) (hn : κ + 1 ≤ n) (hmin : kappaMinSize n κ ≤ (m : ℝ))
    (hm_ub : m ≤ (n - 1).choose 2) :
    ∃ (H : SimpleGraph (Fin n)) (inst : DecidableRel H.Adj),
      H.IsVertexConnected κ ∧
      (@SimpleGraph.edgeFinset (Fin n) H (@SimpleGraph.fintypeEdgeSet (Fin n) H _ inst)).card = m ∧
      H.remoteness =
        (n : ℝ) / (2 * (κ : ℝ)) + 2 - 1 / (κ : ℝ) - ((κ : ℝ) - 1) / ((n : ℝ) - 1) -
          (kappaMStar n m κ : ℝ) / ((κ : ℝ) * ((n : ℝ) - 1)) := by
  classical
  have hn2 := two_mul_add_two_le_of_kappaMinSize_le hκ hn (hmin.trans (by exact_mod_cast hm_ub))
  have hpk_pc := isKappaPathComplete_pkKappa hκ hn2 hm_ub
  have hpk_ed := card_edgeFinset_pkKappa_eq_kappaMStar hκ hn hmin hm_ub
  rw [isKappaPathComplete_def] at hpk_pc
  rcases hpk_pc with ⟨l, a, b, hl, ha, hb, ⟨e⟩⟩
  let G0 := kappaPathCompleteGraph κ l a b
  have hG0_card : Fintype.card (kappaPathCompleteVerts κ l a b) = n := by
    rw [← Fintype.card_congr e.toEquiv, Fintype.card_fin]
  have hG0_ed : G0.edgeFinset.card = kappaMStar n m κ := by
    rw [← hpk_ed, ← e.card_edgeFinset_eq]
  have hm_le : m ≤ kappaMStar n m κ := (kappaMStar_spec hκ).1
  let d := kappaMStar n m κ - m
  have hd_lt : d < κ := by
    dsimp [d]; rw [kappaMStar_def]
    have := Nat.mod_lt (((n - 1).choose 2) % κ + κ - m % κ) hκ; omega
  let idx : ∀ t : ℕ, t < l + 3 → Fin (kappaPathCompleteBlocks κ l a b).length :=
    fun t ht ↦ ⟨t, by simp; omega⟩
  let rA := idx (l + 1) (by omega)
  have hLa : (kappaPathCompleteBlocks κ l a b)[rA] = a := by
    have hr : (List.replicate l κ).length ≤ l := by simp
    simp [rA, idx, kappaPathCompleteBlocks_def, repeatBlocks_singleton,
      List.getElem_append_right hr]
  let embA : Sym2 (Fin a) → Sym2 (kappaPathCompleteVerts κ l a b) :=
    Sym2.map fun x ↦ ⟨rA, finCongr hLa.symm x⟩
  have hemb_inj : Function.Injective embA := by
    intro e1 e2 heq; induction e1 using Sym2.ind; induction e2 using Sym2.ind
    simp only [embA, Sym2.map_mk, Sym2.eq_iff, Sigma.mk.injEq, heq_eq_eq, true_and] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Sym2.eq_iff.mpr (Or.inl ⟨(finCongr hLa.symm).injective h1,
        (finCongr hLa.symm).injective h2⟩)
    · exact Sym2.eq_iff.mpr (Or.inr ⟨(finCongr hLa.symm).injective h1,
        (finCongr hLa.symm).injective h2⟩)
  let Ea : Finset (Sym2 (kappaPathCompleteVerts κ l a b)) :=
    (⊤ : SimpleGraph (Fin a)).edgeFinset.map ⟨embA, hemb_inj⟩
  have hEa_sub : Ea ⊆ G0.edgeFinset := by
    intro ed hed; obtain ⟨ed0, hed0, rfl⟩ := Finset.mem_map.mp hed
    induction ed0 using Sym2.ind with | _ x y =>
    rw [mem_edgeFinset, mem_edgeSet, top_adj] at hed0
    dsimp only [G0]; rw [mem_edgeFinset, kappaPathCompleteGraph_def, cliqueListSeqSum_def]
    exact cliqueSeqSum_adj_iff.mpr ⟨fun h ↦ hed0 ((finCongr hLa.symm).injective (by simpa using h)),
      Or.inl rfl⟩
  have hEa_card : d ≤ Ea.card := by
    rw [Finset.card_map, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    have hch : κ - 1 ≤ a.choose 2 := by
      rcases eq_or_lt_of_le hκ with rfl | hκ2
      · omega
      · have hc := two_mul_choose_two_nat a
        have hmul : 2 * (κ - 1) ≤ a * (a - 1) :=
          (Nat.mul_le_mul_left 2 (show κ - 1 ≤ a - 1 by omega)).trans
            (Nat.mul_le_mul_right (a - 1) (by omega))
        omega
    omega
  obtain ⟨F, hFEa, hFcard⟩ := Finset.exists_subset_card_eq hEa_card
  have hFG0 : F ⊆ G0.edgeFinset := hFEa.trans hEa_sub
  let G1 := G0.deleteEdges (F : Set _)
  have hcross : ∀ {u v : kappaPathCompleteVerts κ l a b},
      u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val → G1.Adj u v := fun {u v} hst ↦ by
    refine deleteEdges_adj.mpr ⟨?_, fun hmem ↦ ?_⟩
    · dsimp only [G0]
      rw [kappaPathCompleteGraph_def, cliqueListSeqSum_def, cliqueSeqSum_adj_iff]
      exact ⟨fun heq ↦ by have := congrArg (fun z ↦ z.1.val) heq; omega, Or.inr hst⟩
    · obtain ⟨ed0, _, hed0⟩ := Finset.mem_map.mp (hFEa (Finset.mem_coe.mp hmem))
      induction ed0 using Sym2.ind with | _ x y =>
      simp only [Function.Embedding.coeFn_mk, embA, Sym2.map_mk, Sym2.eq_iff] at hed0
      rcases hed0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [rA, idx] at hst
  have hLpos : ∀ i : Fin (kappaPathCompleteBlocks κ l a b).length,
      0 < (kappaPathCompleteBlocks κ l a b)[i] := fun i ↦ by
    have heqL : kappaPathCompleteBlocks κ l a b = 1 :: (List.replicate l κ ++ [a, b]) := by
      simp [kappaPathCompleteBlocks_def, repeatBlocks_singleton]
    have hmem : (kappaPathCompleteBlocks κ l a b)[i] ∈
        (1 :: (List.replicate l κ ++ [a, b])) := by
      rw [← heqL]; exact List.getElem_mem i.isLt
    simp only [List.mem_cons, List.mem_append, List.mem_replicate, List.not_mem_nil,
      or_false] at hmem
    rcases hmem with h | ⟨_, h⟩ | h | h <;> (rw [h]; omega)
  have hLmid : ∀ i : Fin (kappaPathCompleteBlocks κ l a b).length,
      0 < i.val → i.val + 1 < l + 3 → κ ≤ (kappaPathCompleteBlocks κ l a b)[i] :=
    fun i hi0 hik ↦ by
      have hvc0 := isVertexConnected_kappaPathCompleteGraph hκ hl ha hb
      rw [kappaPathCompleteGraph_def, cliqueListSeqSum_def] at hvc0
      exact cliqueSeqSum_isVertexConnected_le hvc0 hi0
        (by simpa [length_kappaPathCompleteBlocks] using hik) (hLpos _) (hLpos _)
  have hG1_vc : G1.IsVertexConnected κ := by
    rw [isVertexConnected_iff]
    refine ⟨by rw [ENat.card_eq_coe_fintype_card, hG0_card]; exact_mod_cast hn, fun s hs ↦ ?_⟩
    have hex_surv : ∀ (t : ℕ) (ht0 : 0 < t) (htk : t + 1 < l + 3),
        ∃ y : Fin (kappaPathCompleteBlocks κ l a b)[idx t (by omega)],
          (⟨idx t (by omega), y⟩ : kappaPathCompleteVerts κ l a b) ∉ s := by
      intro t ht0 htk; by_contra hnone; push Not at hnone
      let it := idx t (by omega)
      let f : Fin (kappaPathCompleteBlocks κ l a b)[it] → kappaPathCompleteVerts κ l a b :=
        fun y ↦ ⟨it, y⟩
      have hfinj : Function.Injective f := fun x y hxy ↦ by simpa [f] using hxy
      have hle_s : ((kappaPathCompleteBlocks κ l a b)[it] : ℕ∞) ≤ s.encard := by
        rw [← Fintype.card_fin (kappaPathCompleteBlocks κ l a b)[it],
          ← ENat.card_eq_coe_fintype_card, ← hfinj.encard_range]
        exact Set.encard_le_encard (by rintro _ ⟨y, rfl⟩; exact hnone y)
      exact (hLmid it (by dsimp [it, idx]; omega) (by dsimp [it, idx]; omega)).not_gt
        (Nat.cast_lt.mp (hle_s.trans_lt hs))
    let y : ∀ (t : ℕ) (ht0 : 0 < t) (htk : t + 1 < l + 3), ↑(sᶜ : Set _) :=
      fun t ht0 htk ↦ ⟨⟨idx t (by omega), (hex_surv t ht0 htk).choose⟩,
        (hex_surv t ht0 htk).choose_spec⟩
    have hy_chain : ∀ (q : ℕ) {t : ℕ} (ht0 : 0 < t) (htq : t + q + 1 < l + 3),
        (G1.induce sᶜ).Reachable (y t ht0 (by omega)) (y (t + q) (by omega) htq) := by
      intro q; induction q with
      | zero => intro t ht0 htq; simp
      | succ q ih =>
        intro t ht0 htq
        have hadj : (G1.induce sᶜ).Adj (y (t + q) (by omega) (by omega))
            (y (t + (q + 1)) (by omega) htq) := induce_adj.mpr (hcross (Or.inl rfl))
        exact (ih ht0 (by omega)).trans hadj.reachable
    have hto_y1 : ∀ u : ↑(sᶜ : Set (kappaPathCompleteVerts κ l a b)),
        (G1.induce sᶜ).Reachable (y 1 (by omega) (by omega)) u := fun u ↦ by
      have hut : u.1.1.val < l + 3 := by simpa using u.1.1.isLt
      by_cases hu0 : u.1.1.val = 0
      · exact Adj.reachable (induce_adj.mpr (hcross (Or.inr (by dsimp [y, idx]; omega))))
      · by_cases hul1 : u.1.1.val ≤ l
        · exact (hy_chain u.1.1.val (t := 1) (by omega) (by omega)).trans
            (Adj.reachable (induce_adj.mpr (hcross (Or.inr (by dsimp [y, idx]; omega)))))
        · by_cases hul2 : u.1.1.val = l + 1
          · exact (hy_chain (l - 1) (t := 1) (by omega) (by omega)).trans
              (Adj.reachable (induce_adj.mpr (hcross (Or.inl (by dsimp [y, idx]; omega)))))
          · exact (hy_chain l (t := 1) (by omega) (by omega)).trans
              (Adj.reachable (induce_adj.mpr (hcross (Or.inl (by dsimp [y, idx]; omega)))))
    exact fun u v ↦ (hto_y1 u).symm.trans (hto_y1 v)
  have hG1_ed : G1.edgeFinset.card = m := by
    have heq_ef : G1.edgeFinset = G0.edgeFinset \ F := by ext ed; simp [G1, Finset.mem_sdiff]
    rw [heq_ef, Finset.card_sdiff, Finset.inter_eq_left.mpr hFG0, hG0_ed, hFcard]
    dsimp [d]; omega
  have hG1_rem : G1.remoteness = G0.remoteness := by
    have hG1_conn : G1.Connected := hG1_vc.connected (Nat.cast_ne_zero.mpr (by omega))
    refine le_antisymm ?_ ?_
    · have hlin := remoteness_le_linear_of_isVertexConnected hκ hG0_card hG1_vc hG1_ed hmin hm_ub
      have hG0_lin := (isKappaPathComplete_kappaPathCompleteGraph hl ha hb).remoteness_eq hκ
      rw [hG0_card] at hG0_lin
      have hG0_ed' : (kappaPathCompleteGraph κ l a b).edgeFinset.card = kappaMStar n m κ := by
        simp_rw [card_edgeFinset_eq_natCard] at hG0_ed ⊢; exact hG0_ed
      rw [hG0_ed'] at hG0_lin
      exact hlin.trans_eq hG0_lin.symm
    · let idx0 := idx 0 (by omega)
      have hL0 : (kappaPathCompleteBlocks κ l a b)[idx0] = 1 := by
        simp [idx0, idx, kappaPathCompleteBlocks_def]
      let v0 : kappaPathCompleteVerts κ l a b := ⟨idx0, ⟨0, hLpos _⟩⟩
      have hreach : ∀ (s : ℕ) (z : kappaPathCompleteVerts κ l a b),
          z.1.val = s → G1.dist v0 z ≤ s := by
        intro s; induction s with
        | zero =>
          intro z hz; rcases z with ⟨rz, xz⟩
          obtain rfl : rz = idx0 := Fin.ext hz
          have : Subsingleton (Fin (kappaPathCompleteBlocks κ l a b)[idx0]) := by
            rw [hL0]; infer_instance
          rw [Subsingleton.elim xz ⟨0, hLpos _⟩]; simp [v0]
        | succ s ih =>
          intro z hz
          have hs_lt : s < l + 3 := by have := z.1.isLt; simp at this; omega
          let w : kappaPathCompleteVerts κ l a b := ⟨idx s hs_lt, ⟨0, hLpos _⟩⟩
          have hadj : G1.Adj w z := hcross (Or.inl (by dsimp [w, idx]; omega))
          have htri := hG1_conn.dist_triangle (u := v0) (v := w) (w := z)
          rw [dist_eq_one_iff_adj.mpr hadj] at htri
          exact htri.trans (Nat.add_le_add_right (ih w rfl) 1)
      have hdist_eq : ∀ z : kappaPathCompleteVerts κ l a b, G1.dist v0 z = G0.dist v0 z :=
        fun z ↦ by
          refine le_antisymm ?_ ((hG1_conn v0 z).dist_anti (deleteEdges_le _))
          by_cases hzv : z = v0
          · subst hzv; simp
          · have hzfst : v0.1 ≠ z.1 := fun h ↦ hzv <| by
              rcases z with ⟨rz, xz⟩; dsimp [v0] at h; subst h
              have : Subsingleton (Fin (kappaPathCompleteBlocks κ l a b)[idx0]) := by
                rw [hL0]; infer_instance
              exact Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _))
            have hvz : v0 ≠ z := Ne.symm hzv
            have hd0 : G0.dist v0 z = z.1.val := by
              dsimp only [G0]
              rw [kappaPathCompleteGraph_def, cliqueListSeqSum_def, dist_cliqueSeqSum hLpos v0 z]
              simp [hvz, hzfst, v0, idx0, idx]
            rw [hd0]; exact hreach z.1.val z rfl
      have htr_v0 : G1.transmission v0 = G0.transmission v0 := by
        rw [transmission_def, transmission_def]
        exact Finset.sum_congr rfl fun z _ ↦ hdist_eq z
      have h2G0 := two_mul_maxTransmission_kappaPathCompleteGraph hκ hl ha hb
      have h2v0 : 2 * G0.transmission v0 =
          κ * l * (l + 1) + 2 * (l + 1) * (a + b) + 2 * b := by
        dsimp only [G0]
        rw [kappaPathCompleteGraph_def, cliqueListSeqSum_def]
        change 2 * (cliqueSeqSum _).transmission ⟨⟨0, _⟩, ⟨0, _⟩⟩ = _
        rw [transmission_zero_cliqueSeqSum (by simp) hLpos hL0 ⟨0, hLpos _⟩]
        have hsum_r : ∀ q : ℕ, 2 * ∑ j ∈ Finset.range q, (j + 1) = q * (q + 1) := fun q ↦ by
          induction q with
          | zero => simp
          | succ q ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
        let fL := fun i : Fin (kappaPathCompleteBlocks κ l a b).length ↦
          (kappaPathCompleteBlocks κ l a b)[i]
        change 2 * ∑ i ∈ Finset.range (kappaPathCompleteBlocks κ l a b).length, i * bsAt fL i = _
        have hrng : Finset.range (kappaPathCompleteBlocks κ l a b).length =
            Finset.range (l + 3) := by rw [length_kappaPathCompleteBlocks]
        rw [hrng, sum_range_window (fun i ↦ i * bsAt fL i) (a := 1) (c := l) (by omega),
          show l + 3 - 1 - l = 2 by omega]
        simp only [zero_mul, zero_add, Finset.sum_range_succ, Finset.sum_range_zero]
        have hmid_s : (∑ t ∈ Finset.range l, (1 + t) * bsAt fL (1 + t)) =
            ∑ t ∈ Finset.range l, (t + 1) * κ := Finset.sum_congr rfl fun t ht ↦ by
          have htl := Finset.mem_range.mp ht
          rw [bsAt_lt fL (by simp; omega)]
          have hr : t < (List.replicate l κ).length := by simp [htl]
          have hval : fL ⟨1 + t, by simp; omega⟩ = κ := by
            dsimp [fL]
            simp [kappaPathCompleteBlocks_def, repeatBlocks_singleton, add_comm 1 t,
              List.getElem_append_left hr]
          rw [hval, add_comm 1 t]
        have hla : bsAt fL (1 + l + 0) = a := by
          rw [bsAt_lt fL (by simp; omega)]; dsimp [fL]
          have hr : (List.replicate l κ).length ≤ l := by simp
          simp [kappaPathCompleteBlocks_def, repeatBlocks_singleton, add_comm 1 l,
            List.getElem_append_right hr]
        have hlb : bsAt fL (1 + l + 1) = b := by
          rw [bsAt_lt fL (by simp; omega)]; dsimp [fL]
          have hr : (List.replicate l κ).length ≤ l + 1 := by simp
          simp [kappaPathCompleteBlocks_def, repeatBlocks_singleton, add_comm 1 l,
            List.getElem_append_right hr, show l + 1 - l = 1 by omega]
        rw [hmid_s, hla, hlb]
        linarith [show 2 * ∑ t ∈ Finset.range l, (t + 1) * κ = κ * l * (l + 1) by
          rw [← Finset.sum_mul, ← mul_assoc, hsum_r l]; ring]
      have hmax_le : G0.maxTransmission ≤ G1.maxTransmission := by
        have hv0_eq : G0.transmission v0 = G0.maxTransmission := by dsimp [G0] at *; omega
        rw [← hv0_eq, ← htr_v0]; exact G1.transmission_le_maxTransmission v0
      have hden_nn : (0 : ℝ) ≤ (Fintype.card (kappaPathCompleteVerts κ l a b) : ℝ) - 1 := by
        rw [hG0_card]; have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 4 ≤ n by omega)
        linarith
      rw [remoteness_def, remoteness_def]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hmax_le) hden_nn
  let H : SimpleGraph (Fin n) := G1.comap e.toEquiv
  have isoH : H ≃g G1 := ⟨e.toEquiv, Iff.rfl⟩
  refine ⟨H, Classical.decRel H.Adj, isoH.isVertexConnected_iff.mp hG1_vc, ?_, ?_⟩
  · rw [card_edgeFinset_congr H _ _, isoH.card_edgeFinset_eq, card_edgeFinset_congr G1 _ _]
    exact hG1_ed
  · rw [isoH.remoteness_eq, hG1_rem, ← e.remoteness_eq]
    exact remoteness_pkKappa_eq_linear hκ hn hmin hm_ub

/-! ### 5. Corollary 3.5: Extremal Graphs for Entringer–Jackson–Snyder -/

/-- Sharp Entringer–Jackson–Snyder remoteness bound with complete extremal-graph characterization
for connected `(n, m)`-graphs (`2 ≤ n`, `n - 1 ≤ m ≤ (n - 1).choose 2`, `m ≤ |E(G)|`). -/
theorem remoteness_le_entringer_jackson_and_eq_iff_of_le {n m : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hn : 2 ≤ n) (hcard : Fintype.card V = n) (hconn : G.Connected)
    (hm : m ≤ G.edgeFinset.card) (hm_lb : n - 1 ≤ m) (hm_ub : m ≤ (n - 1).choose 2) :
    G.remoteness ≤ ((n : ℝ) + 2) / 2 - (m : ℝ) / ((n : ℝ) - 1) ∧
      (G.remoteness = ((n : ℝ) + 2) / 2 - (m : ℝ) / ((n : ℝ) - 1) ↔
        Nonempty (G ≃g pkKappa n m 1)) := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hvc : G.IsVertexConnected 1 := isVertexConnected_one.mpr ⟨hconn, hnt⟩
  have hmin1 : kappaMinSize n 1 = (n : ℝ) - 1 := by
    rw [kappaMinSize_def, show kappaModResidue n 1 = 1 by simp [kappaModResidue_def, Nat.mod_one]]
    push_cast; ring
  have hmin : kappaMinSize n 1 ≤ (m : ℝ) := by
    rw [hmin1]
    have hcast : ((n - 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm_lb
    rwa [Nat.cast_sub (by omega), Nat.cast_one] at hcast
  have hpk_eq : (pkKappa n m 1).remoteness = ((n : ℝ) + 2) / 2 - (m : ℝ) / ((n : ℝ) - 1) := by
    rw [remoteness_pkKappa_eq_linear (le_refl 1) hn hmin hm_ub, kappaMStar_one]
    push_cast; ring
  have hn4 : 2 * 1 + 2 ≤ n :=
    two_mul_add_two_le_of_kappaMinSize_le (le_refl 1) hn (hmin.trans (by exact_mod_cast hm_ub))
  refine ⟨hpk_eq ▸ remoteness_le_pkKappa_of_isVertexConnected (le_refl 1) hn4 hm_ub hcard hvc hm,
    ?_⟩
  rw [← hpk_eq]
  exact remoteness_eq_pkKappa_iff (le_refl 1) hcard hvc hm Nat.modEq_one hmin hm_ub

/-- Sharp Entringer–Jackson–Snyder remoteness bound and extremal-graph characterization for
connected graphs of order `n` (`2 ≤ n`) and exact size `m` (`n - 1 ≤ m ≤ (n - 1).choose 2`). -/
theorem remoteness_le_entringer_jackson_and_eq_iff {n m : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hn : 2 ≤ n) (hcard : Fintype.card V = n) (hconn : G.Connected)
    (hm : G.edgeFinset.card = m) (hm_lb : n - 1 ≤ m) (hm_ub : m ≤ (n - 1).choose 2) :
    G.remoteness ≤ ((n : ℝ) + 2) / 2 - (m : ℝ) / ((n : ℝ) - 1) ∧
      (G.remoteness = ((n : ℝ) + 2) / 2 - (m : ℝ) / ((n : ℝ) - 1) ↔
        Nonempty (G ≃g pkKappa n m 1)) :=
  remoteness_le_entringer_jackson_and_eq_iff_of_le hn hcard hconn hm.ge hm_lb hm_ub

/-! ### 6. Concrete Joint Non-Vacuity and Sharpness Witness -/

/-- Concrete intended-domain witness at `(n, m, κ) = (8, 17, 2)`
(`15 = kappaMinSize 8 2 < 17 < 21`): `pkKappa 8 17 2` is `2`-vertex-connected of exact size `17`
attaining the linear bound `15 / 7`, whereas `pkKappa 8 19 2` is a `2`-vertex-connected
`(8, 17)`-graph of size `19` with strictly smaller remoteness `2 < 15 / 7` and is not isomorphic
to `pkKappa 8 17 2`. -/
theorem thm_3_3_and_cor_3_4_fin_eight_witness :
    let G₁ := pkKappa 8 17 2
    let G₂ := pkKappa 8 19 2
    1 ≤ (2 : ℕ) ∧ Fintype.card (Fin 8) = 8 ∧
      (17 : ℕ) ≡ (8 - 1).choose 2 [MOD 2] ∧ kappaMinSize 8 2 ≤ (17 : ℝ) ∧
      17 ≤ (8 - 1).choose 2 ∧
      G₁.IsVertexConnected 2 ∧ G₁.edgeFinset.card = 17 ∧ G₁.remoteness = 15 / 7 ∧
      G₂.IsVertexConnected 2 ∧ 17 ≤ G₂.edgeFinset.card ∧ G₂.remoteness = 2 ∧
      G₂.remoteness < G₁.remoteness ∧ ¬ Nonempty (G₂ ≃g G₁) := by
  intro G₁ G₂
  have hmin17 : kappaMinSize 8 2 ≤ (17 : ℝ) := by
    rw [kappaMinSize_def, show kappaModResidue 8 2 = 1 by rw [kappaModResidue_def]]
    norm_num
  have hmin19 : kappaMinSize 8 2 ≤ (19 : ℝ) := hmin17.trans (by norm_num)
  have hvc1 : G₁.IsVertexConnected 2 :=
    isVertexConnected_pkKappa (by decide) (by decide) (by decide)
  have hvc2 : G₂.IsVertexConnected 2 :=
    isVertexConnected_pkKappa (by decide) (by decide) (by decide)
  have hed1 : G₁.edgeFinset.card = 17 :=
    card_edgeFinset_pkKappa_eq_of_modEq (by decide) (by decide) (by decide) hmin17 (by decide)
  have hed2 : G₂.edgeFinset.card = 19 :=
    card_edgeFinset_pkKappa_eq_of_modEq (by decide) (by decide) (by decide) hmin19 (by decide)
  have hrem1 : G₁.remoteness = 15 / 7 := by
    rw [remoteness_pkKappa_eq (by decide) (by decide) (by decide), hed1]; norm_num
  have hrem2 : G₂.remoteness = 2 := by
    rw [remoteness_pkKappa_eq (by decide) (by decide) (by decide), hed2]; norm_num
  have hniso : ¬ Nonempty (G₂ ≃g G₁) := by
    rw [← remoteness_eq_pkKappa_iff (by decide) (Fintype.card_fin 8) hvc2
      (show 17 ≤ G₂.edgeFinset.card by omega) (by decide) hmin17 (by decide)]
    rw [hrem1, hrem2]; norm_num
  exact ⟨by decide, Fintype.card_fin 8, by decide, hmin17, by decide, hvc1, hed1, hrem1,
    hvc2, by omega, hrem2, by linarith, hniso⟩

end Papers.arxiv_2405_15058
