module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Dudek, Jarosław Grytczuk, Andrzej
   Ruciński, "Largest bipartite sub-matchings of a random ordered matching or a problem with
   socks", arXiv:2402.02223v1, https://arxiv.org/abs/2402.02223. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_02223.Sockuence

/-!
# Edge Lengths, Double-Counting Identities, and Paper Benchmark Matchings

Weighted edge lengths `edgeLength`, total length `totalLength`, normalized average length
`avgLength`, double-counting identity `∑ k, x_k(M) = ∑ e, ℓ(e)`, and the concrete paper
benchmark matchings (`ABBCAC`, `ABCBAC`, and `AABCDDDCBCBA`) for Andrzej Dudek,
Jarosław Grytczuk, and Andrzej Ruciński, *Largest bipartite sub-matchings of a random ordered
matching or a problem with socks* (`arXiv:2402.02223v1`, `main.tex`).

## Main declarations

- `Papers.arxiv_2402_02223.OrderedMatching.edgeLength`,
  `Papers.arxiv_2402_02223.OrderedMatching.edgeLength_eq_sum_gap`,
  `Papers.arxiv_2402_02223.OrderedMatching.totalLength`,
  `Papers.arxiv_2402_02223.OrderedMatching.avgLength`: weighted edge lengths and sums.
- `Papers.arxiv_2402_02223.OrderedMatching.sum_sockuence_eq_totalLength`,
  `Papers.arxiv_2402_02223.OrderedMatching.avgLength_eq_mul_avgSockuence`: double counting and
  `\bar L^{(r)} = r \bar X^{(r)}`.
- `Papers.arxiv_2402_02223.OrderedMatching.exampleMatchingA`,
  `Papers.arxiv_2402_02223.OrderedMatching.exampleMatchingB`,
  `Papers.arxiv_2402_02223.OrderedMatching.exampleMatchingC`: concrete paper benchmarks
  (`ABBCAC`, `ABCBAC`, `AABCDDDCBCBA`) with verified `sockuence`, `sockNumber`, and `avgSockuence`.

## Source correspondence

- `main.tex`:
  - Section 1 (`line 317`, `line 353`, `lines 378–395`): concrete examples `ABBCAC`, `ABCBAC`,
    `AABCDDDCBCBA`, weighted edge length `\ell(e)`, and double-counting identities.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_02223

open Finset

namespace OrderedMatching

/-! ### 1. Edge Lengths and Double-Counting Identities -/

section EdgeLengths

private lemma max_pair_of_lt_fin {N : ℕ} {a b : Fin N} (hab : a ≤ b)
    (h : ({a, b} : Finset (Fin N)).Nonempty) : ({a, b} : Finset (Fin N)).max' h = b := by
  rw [Finset.max'_eq_iff]
  refine ⟨by simp, fun y hy ↦ ?_⟩
  rcases Finset.mem_insert.mp hy with rfl | hy'
  · exact hab
  · rw [Finset.mem_singleton.mp hy']

/-- The **length `ℓ(e)`** of a nonempty edge `e ⊆ Fin N` with maximum vertex `i_r`:
`ℓ(e) = ∑ i ∈ e, (i_r - i) = (i_2 - i_1) + 2(i_3 - i_2) + ⋯ + (r - 1)(i_r - i_{r-1})`. -/
@[expose] def edgeLength {N : ℕ} (e : Finset (Fin N)) : ℕ :=
  if he : e.Nonempty then ∑ i ∈ e, ((e.max' he : ℕ) - (i : ℕ)) else 0

lemma edgeLength_def {N : ℕ} (e : Finset (Fin N)) :
    edgeLength e = if he : e.Nonempty then ∑ i ∈ e, ((e.max' he : ℕ) - (i : ℕ)) else 0 :=
  rfl

lemma edgeLength_of_nonempty {N : ℕ} {e : Finset (Fin N)} (he : e.Nonempty) :
    edgeLength e = ∑ i ∈ e, ((e.max' he : ℕ) - (i : ℕ)) := by
  simp [edgeLength_def, he]

@[simp]
lemma edgeLength_empty {N : ℕ} : edgeLength (∅ : Finset (Fin N)) = 0 := by
  simp [edgeLength_def]

/-- For a `2`-element edge `{a, b}` with `a < b`, `edgeLength {a, b} = b - a`. -/
theorem edgeLength_pair {N : ℕ} {a b : Fin N} (hab : a < b) :
    edgeLength ({a, b} : Finset (Fin N)) = (b : ℕ) - (a : ℕ) := by
  have hne : ({a, b} : Finset (Fin N)).Nonempty := ⟨a, by simp⟩
  rw [edgeLength_of_nonempty hne, max_pair_of_lt_fin hab.le hne,
    Finset.sum_pair hab.ne, Nat.sub_self, add_zero]

/-- Equivalence between `∑ i ∈ e, (max(e) - i)` and the telescoping difference formula
`∑ m : Fin (#e - 1), (m.1 + 1) * (sorted (m.succ) - sorted (m.castSucc))`. -/
theorem edgeLength_eq_sum_gap {N : ℕ} {e : Finset (Fin N)} (he : e.Nonempty) :
    edgeLength e =
      ∑ m : Fin (#e - 1), (m.1 + 1) *
        ((e.orderIsoOfFin rfl ⟨m.1 + 1, by omega⟩ : ℕ) -
          (e.orderIsoOfFin rfl ⟨m.1, by omega⟩ : ℕ)) := by
  let iso := e.orderIsoOfFin rfl
  have hpos : 0 < #e := he.card_pos
  have hmax : e.max' he = iso ⟨#e - 1, Nat.sub_lt hpos zero_lt_one⟩ := by
    apply le_antisymm
    · rw [Finset.max'_le_iff]
      intro x hx
      obtain ⟨idx, hidx⟩ := iso.surjective ⟨x, hx⟩
      have hle : idx ≤ ⟨#e - 1, Nat.sub_lt hpos zero_lt_one⟩ :=
        Fin.le_def.mpr (Nat.le_pred_of_lt idx.isLt)
      have hmono : (iso idx : Fin N) ≤ (iso ⟨#e - 1, Nat.sub_lt hpos zero_lt_one⟩ : Fin N) :=
        iso.monotone hle
      have hx_eq : (iso idx : Fin N) = x := congrArg Subtype.val hidx
      rwa [hx_eq] at hmono
    · exact e.le_max' _ (iso ⟨#e - 1, Nat.sub_lt hpos zero_lt_one⟩).2
  have hsum_ord : edgeLength e =
      ∑ j : Fin #e, ((iso ⟨#e - 1, Nat.sub_lt hpos zero_lt_one⟩ : ℕ) - (iso j : ℕ)) := by
    rw [edgeLength_of_nonempty he, hmax, ← Finset.sum_coe_sort e]
    refine Finset.sum_bij (fun x _ ↦ iso.symm x) (fun _ _ ↦ Finset.mem_univ _)
      (fun x₁ _ x₂ _ h ↦ iso.symm.injective h)
      (fun j _ ↦ ⟨iso j, Finset.mem_univ _, by simp⟩)
      (fun x _ ↦ by simp)
  rw [hsum_ord]
  have htele : ∀ j : Fin #e,
      ((iso ⟨#e - 1, Nat.sub_lt hpos zero_lt_one⟩ : ℕ) - (iso j : ℕ)) =
        ∑ m : Fin (#e - 1), if j.1 ≤ m.1 then
          ((iso ⟨m.1 + 1, by omega⟩ : ℕ) - (iso ⟨m.1, by omega⟩ : ℕ)) else 0 := by
    intro j
    have hsplit : ∑ m : Fin (#e - 1), (if j.1 ≤ m.1 then
          ((iso ⟨m.1 + 1, by omega⟩ : ℕ) - (iso ⟨m.1, by omega⟩ : ℕ)) else 0) =
        ∑ m ∈ Finset.Ico j.1 (#e - 1),
          if hm : m < #e - 1 then
            ((iso ⟨m + 1, by omega⟩ : ℕ) - (iso ⟨m, by omega⟩ : ℕ)) else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun m _ ↦ m.1)
        (fun m hm ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hm).2, m.2⟩)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun m hm ↦ ⟨⟨m, (Finset.mem_Ico.mp hm).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hm).1⟩, rfl⟩)
        (fun m _ ↦ by rw [dite_eq_left m.2])
    rw [hsplit]
    have hmono : ∀ a b (ha : a < #e) (hb : b < #e), a ≤ b →
        ((iso ⟨a, ha⟩ : Fin N) : ℕ) ≤ ((iso ⟨b, hb⟩ : Fin N) : ℕ) := fun a b ha hb hab ↦
      Fin.le_def.mp (iso.monotone (Fin.le_def.mpr hab))
    have hbase : ∀ a b (hb : b ≤ #e - 1) (hab : a ≤ b),
        (∑ m ∈ Finset.Ico a b,
          if hm : m < #e - 1 then
            ((iso ⟨m + 1, by omega⟩ : ℕ) - (iso ⟨m, by omega⟩ : ℕ)) else 0) =
          (iso ⟨b, by omega⟩ : ℕ) - (iso ⟨a, by omega⟩ : ℕ) := by
      intro a b hb hab
      induction b, hab using Nat.le_induction with
      | base => simp
      | succ k hak ih =>
        rw [Finset.sum_Ico_succ_top hak, ih (by omega), dite_eq_left (by omega)]
        have hk1 := hmono a k (by omega) (by omega) hak
        have hk2 := hmono k (k + 1) (by omega) (by omega) (Nat.le_succ k)
        omega
    exact (hbase j.1 (#e - 1) le_rfl (Nat.le_pred_of_lt j.isLt)).symm
  simp_rw [htele]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  congr 1
  have hm_lt : m.1 + 1 ≤ #e := by have := m.isLt; omega
  have hflt : (Finset.univ.filter (fun j : Fin #e ↦ j.1 ≤ m.1)).card = m.1 + 1 := by
    have hbij : (Finset.univ.filter (fun j : Fin #e ↦ j.1 ≤ m.1)).card =
        Fintype.card (Fin (m.1 + 1)) := by
      refine Finset.card_bij
        (fun j hj ↦ (⟨j.1, Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2⟩ : Fin (m.1 + 1)))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun k _ ↦ ⟨⟨k.1, lt_of_lt_of_le k.isLt hm_lt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ k.isLt⟩, rfl⟩)
    rw [hbij, Fintype.card_fin]
  exact hflt

/-- The total edge length `L^{(r)}(M) = ∑ e ∈ M.parts, ℓ(e)`. -/
@[expose] def totalLength {r n : ℕ} (M : OrderedMatching r n) : ℕ :=
  ∑ e ∈ M.parts, edgeLength e

lemma totalLength_def {r n : ℕ} (M : OrderedMatching r n) :
    M.totalLength = ∑ e ∈ M.parts, edgeLength e := rfl

/-- The normalized edge length `L̄^{(r)}(M) = L^{(r)}(M) / n`. -/
@[expose] noncomputable def avgLength {r n : ℕ} (M : OrderedMatching r n) : ℝ :=
  (M.totalLength : ℝ) / (n : ℝ)

lemma avgLength_def {r n : ℕ} (M : OrderedMatching r n) :
    M.avgLength = (M.totalLength : ℝ) / (n : ℝ) := rfl

/-- **Double-counting identity**:
`∑ k ∈ Icc 1 (r * n), x_k(M) = ∑ e ∈ M.parts, ℓ(e)`. -/
theorem sum_sockuence_eq_totalLength {r n : ℕ} (M : OrderedMatching r n) :
    ∑ k ∈ Finset.Icc 1 (r * n), M.sockuence k = M.totalLength := by
  have h1 : ∀ k ∈ Finset.Icc 1 (r * n),
      M.sockuence k = ∑ e ∈ M.parts,
        if (e ∩ prefixFinset (r * n) k).Nonempty ∧ (e \ prefixFinset (r * n) k).Nonempty then
          #(e ∩ prefixFinset (r * n) k) else 0 := fun k _ ↦ by
    rw [sockuence_def, crossingEdges_def, Finset.sum_filter]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, totalLength_def]
  refine Finset.sum_congr rfl fun e heM ↦ ?_
  have hne : e.Nonempty := M.toFinpartition.nonempty_of_mem_parts heM
  let m := e.max' hne
  have hite : ∀ k : ℕ,
      (if (e ∩ prefixFinset (r * n) k).Nonempty ∧ (e \ prefixFinset (r * n) k).Nonempty then
        #(e ∩ prefixFinset (r * n) k) else 0) =
      ∑ i ∈ e, if (i : ℕ) < k ∧ k ≤ (m : ℕ) then 1 else 0 := fun k ↦ by
    by_cases hkm : k ≤ (m : ℕ)
    · have hdiff : (e \ prefixFinset (r * n) k).Nonempty :=
        ⟨m, Finset.mem_sdiff.mpr ⟨e.max'_mem hne, fun h ↦
          absurd (mem_prefixFinset.mp h) (not_lt.mpr hkm)⟩⟩
      by_cases hne_inter : (e ∩ prefixFinset (r * n) k).Nonempty
      · rw [ite_eq_left ⟨hne_inter, hdiff⟩, Finset.card_eq_sum_ones, ← Finset.sum_filter]
        have hflt : e.filter (fun i : Fin (r * n) ↦ (i : ℕ) < k ∧ k ≤ (m : ℕ)) =
            e ∩ prefixFinset (r * n) k := by
          ext i
          simp [hkm]
        rw [← hflt, Finset.sum_filter]
      · rw [ite_eq_right (fun h ↦ (hne_inter h.1).elim)]
        symm
        refine Finset.sum_eq_zero fun i hi ↦ ite_eq_right fun ⟨hik, _⟩ ↦
          (hne_inter ⟨i, Finset.mem_inter.mpr ⟨hi, mem_prefixFinset.mpr hik⟩⟩).elim
    · have hnot : ¬ (e \ prefixFinset (r * n) k).Nonempty := by
        rintro ⟨x, hx⟩
        rcases Finset.mem_sdiff.mp hx with ⟨hxe, hxk⟩
        have hxm : (x : ℕ) ≤ (m : ℕ) := Fin.le_def.mp (e.le_max' x hxe)
        exact hxk (mem_prefixFinset.mpr (lt_of_le_of_lt hxm (not_le.mp hkm)))
      rw [ite_eq_right (fun h ↦ (hnot h.2).elim)]
      symm
      exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right fun h ↦ (hkm h.2).elim
  simp_rw [hite]
  rw [Finset.sum_comm, edgeLength_of_nonempty hne]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him : (i : ℕ) ≤ (m : ℕ) := Fin.le_def.mp (e.le_max' i hi)
  have hm_lt : (m : ℕ) < r * n := m.isLt
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  have hflt : (Finset.Icc 1 (r * n)).filter (fun k ↦ (i : ℕ) < k ∧ k ≤ (m : ℕ)) =
      Finset.Icc ((i : ℕ) + 1) (m : ℕ) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [hflt, Nat.card_Icc]
  omega

/-- Relation between average edge length and average sockuence: `L̄^{(r)} = r * X̄^{(r)}`. -/
theorem avgLength_eq_mul_avgSockuence {r n : ℕ} (M : OrderedMatching r n)
    (hr : r ≠ 0) (hn : n ≠ 0) :
    M.avgLength = (r : ℝ) * M.avgSockuence := by
  rw [avgLength_def, avgSockuence_def, ← sum_sockuence_eq_totalLength M]
  push_cast
  have hrR : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  field_simp

end EdgeLengths

/-! ### 2. Paper Benchmark Examples -/

section Examples

/-- Constructs an `OrderedMatching r n` (`1 ≤ r`) from an explicit finset of `r`-element disjoint
parts covering `Fin (r * n)`. -/
@[expose] def mkExampleMatching (r n : ℕ) (hr : 1 ≤ r) (parts : Finset (Finset (Fin (r * n))))
    (hs : ∀ e ∈ parts, #e = r) (hd : ∀ e₁ ∈ parts, ∀ e₂ ∈ parts, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hu : parts.sup id = Finset.univ) : OrderedMatching r n where
  toFinpartition :=
    { parts := parts
      supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr
        (fun e₁ he₁ e₂ he₂ hne ↦ hd e₁ (Finset.mem_coe.mp he₁) e₂ (Finset.mem_coe.mp he₂) hne)
      sup_parts := hu
      bot_notMem := fun h ↦ by have hc := hs ∅ h; rw [Finset.card_empty] at hc; omega }
  card_part := hs

private lemma sockuence_eq_fun {r n : ℕ} (M : OrderedMatching r n) :
    M.sockuence = fun k ↦
      min k (r * n) -
        r * #(M.parts.filter (fun e ↦ ∀ x : Fin (r * n), x ∈ e → (x : ℕ) < k)) := by
  funext k
  have hflt : M.parts.filter (· ⊆ prefixFinset (r * n) k) =
      M.parts.filter (fun e ↦ ∀ x : Fin (r * n), x ∈ e → (x : ℕ) < k) := by
    ext e; simp [Finset.subset_iff, mem_prefixFinset]
  rw [sockuence_eq_sub_mul_card_subset, hflt]

/-- First concrete example matching (`ABBCAC`, 0-indexed `{{0,4},{1,2},{3,5}}`), having
`y(M) = 2` and `X̄(M) = 7/6`. -/
@[expose] def exampleMatchingA : OrderedMatching 2 3 :=
  mkExampleMatching 2 3 (by omega) {{0, 4}, {1, 2}, {3, 5}} (by decide) (by decide) (by decide)

/-- The sock number of `exampleMatchingA` (`ABBCAC`) is `2`. -/
theorem exampleMatchingA_sockNumber : exampleMatchingA.sockNumber = 2 := by
  rw [sockNumber_def, sockuence_eq_fun]; decide

/-- The average sockuence of `exampleMatchingA` (`ABBCAC`) is `7 / 6`. -/
theorem exampleMatchingA_avgSockuence : exampleMatchingA.avgSockuence = 7 / 6 := by
  rw [avgSockuence_def]
  have hsum : ∑ k ∈ Finset.Icc 1 (2 * 3), exampleMatchingA.sockuence k = 7 := by
    rw [sum_sockuence_eq_totalLength]; decide
  have hsumR : ∑ k ∈ Finset.Icc 1 (2 * 3), (exampleMatchingA.sockuence k : ℝ) = 7 := by
    exact_mod_cast hsum
  rw [hsumR]; norm_num

/-- Second concrete example matching (`ABCBAC`, 0-indexed `{{0,4},{1,3},{2,5}}`), having
`y(M) = 3` and `X̄(M) = 3/2`. -/
@[expose] def exampleMatchingB : OrderedMatching 2 3 :=
  mkExampleMatching 2 3 (by omega) {{0, 4}, {1, 3}, {2, 5}} (by decide) (by decide) (by decide)

/-- The sock number of `exampleMatchingB` (`ABCBAC`) is `3`. -/
theorem exampleMatchingB_sockNumber : exampleMatchingB.sockNumber = 3 := by
  rw [sockNumber_def, sockuence_eq_fun]; decide

/-- The average sockuence of `exampleMatchingB` (`ABCBAC`) is `3 / 2`. -/
theorem exampleMatchingB_avgSockuence : exampleMatchingB.avgSockuence = 3 / 2 := by
  rw [avgSockuence_def]
  have hsum : ∑ k ∈ Finset.Icc 1 (2 * 3), exampleMatchingB.sockuence k = 9 := by
    rw [sum_sockuence_eq_totalLength]; decide
  have hsumR : ∑ k ∈ Finset.Icc 1 (2 * 3), (exampleMatchingB.sockuence k : ℝ) = 9 := by
    exact_mod_cast hsum
  rw [hsumR]; norm_num

/-- Third concrete example matching (`r = 3, n = 4`, `AABCDDDCBCBA`), having `x_8 = 5`, `y = 6`,
and `X̄ = 7/2`. -/
@[expose] def exampleMatchingC : OrderedMatching 3 4 :=
  mkExampleMatching 3 4 (by omega) {{0, 1, 11}, {2, 8, 10}, {3, 7, 9}, {4, 5, 6}}
    (by
      intro e he
      rcases Finset.mem_insert.mp he with rfl | he; · decide
      rcases Finset.mem_insert.mp he with rfl | he; · decide
      rcases Finset.mem_insert.mp he with rfl | he; · decide
      rw [Finset.mem_singleton.mp he]; decide)
    (by
      intro e₁ he₁ e₂ he₂ hne
      simp only [Finset.mem_insert, Finset.mem_singleton] at he₁ he₂
      rcases he₁ with rfl | rfl | rfl | rfl <;> rcases he₂ with rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl hne | decide)
    (by
      ext x
      simp only [Finset.mem_sup, id_eq, Finset.mem_univ, iff_true]
      fin_cases x <;>
        first
        | exact ⟨{0, 1, 11}, by simp, by decide⟩
        | exact ⟨{2, 8, 10}, by simp, by decide⟩
        | exact ⟨{3, 7, 9}, by simp, by decide⟩
        | exact ⟨{4, 5, 6}, by simp, by decide⟩)

private lemma notMem_of_forall {α : Type*} {a : α} {s : Finset α} {T : Finset (Finset α)}
    (ha : a ∈ s) (hT : ∀ t ∈ T, a ∉ t) : s ∉ T := fun hs ↦ hT s hs ha

private lemma forall_mem_triple_lt {N : ℕ} {a b c : Fin N} {k : ℕ} (ha : (a : ℕ) ≤ c)
    (hb : (b : ℕ) ≤ c) :
    (∀ x : Fin N, x ∈ ({a, b, c} : Finset (Fin N)) → (x : ℕ) < k) ↔ (c : ℕ) < k := by
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; omega

private lemma exampleMatchingC_sockuence_fun :
    exampleMatchingC.sockuence = fun k ↦
      min k 12 - 3 *
        ((if 11 < k then 1 else 0) + (if 10 < k then 1 else 0) +
          (if 9 < k then 1 else 0) + (if 6 < k then 1 else 0)) := by
  funext k
  rw [sockuence_eq_fun]; dsimp only; rw [Finset.card_filter]
  have hn1 : ({0, 1, 11} : Finset (Fin 12)) ∉ ({ {2, 8, 10}, {3, 7, 9}, {4, 5, 6} } :
      Finset (Finset (Fin 12))) := notMem_of_forall (a := (0 : Fin 12)) (by decide)
    (by rintro t ht; rcases Finset.mem_insert.mp ht with rfl | ht; · decide
        rcases Finset.mem_insert.mp ht with rfl | ht; · decide
        rw [Finset.mem_singleton.mp ht]; decide)
  have hn2 : ({2, 8, 10} : Finset (Fin 12)) ∉ ({ {3, 7, 9}, {4, 5, 6} } :
      Finset (Finset (Fin 12))) := notMem_of_forall (a := (2 : Fin 12)) (by decide)
    (by rintro t ht; rcases Finset.mem_insert.mp ht with rfl | ht; · decide
        rw [Finset.mem_singleton.mp ht]; decide)
  have hn3 : ({3, 7, 9} : Finset (Fin 12)) ∉ ({ {4, 5, 6} } : Finset (Finset (Fin 12))) :=
    notMem_of_forall (a := (3 : Fin 12)) (by decide)
      (by intro t ht; rw [Finset.mem_singleton.mp ht]; decide)
  change min k 12 - 3 * ∑ e ∈ ({ {0, 1, 11}, {2, 8, 10}, {3, 7, 9}, {4, 5, 6} } :
      Finset (Finset (Fin 12))), _ = _
  rw [Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_insert hn3, Finset.sum_singleton]
  simp only [forall_mem_triple_lt (a := (0 : Fin 12)) (b := 1) (c := 11) (by decide) (by decide),
    forall_mem_triple_lt (a := (2 : Fin 12)) (b := 8) (c := 10) (by decide) (by decide),
    forall_mem_triple_lt (a := (3 : Fin 12)) (b := 7) (c := 9) (by decide) (by decide),
    forall_mem_triple_lt (a := (4 : Fin 12)) (b := 5) (c := 6) (by decide) (by decide),
    add_assoc]
  rfl

/-- At `k = 8`, `exampleMatchingC` (`AABCDDDCBCBA`) has `x_8 = 5`. -/
theorem exampleMatchingC_sockuence_eight : exampleMatchingC.sockuence 8 = 5 := by
  rw [exampleMatchingC_sockuence_fun]; simp

/-- The sock number of `exampleMatchingC` (`AABCDDDCBCBA`) is `6`. -/
theorem exampleMatchingC_sockNumber : exampleMatchingC.sockNumber = 6 := by
  rw [sockNumber_def, exampleMatchingC_sockuence_fun]; decide

/-- The average sockuence of `exampleMatchingC` (`AABCDDDCBCBA`) is `7 / 2`. -/
theorem exampleMatchingC_avgSockuence : exampleMatchingC.avgSockuence = 7 / 2 := by
  rw [avgSockuence_def]
  have hsum : ∑ k ∈ Finset.Icc 1 (3 * 4), exampleMatchingC.sockuence k = 42 := by
    rw [exampleMatchingC_sockuence_fun]; decide
  have hsumR : ∑ k ∈ Finset.Icc 1 (3 * 4), (exampleMatchingC.sockuence k : ℝ) = 42 := by
    exact_mod_cast hsum
  rw [hsumR]; norm_num

end Examples

end OrderedMatching

end Papers.arxiv_2402_02223
