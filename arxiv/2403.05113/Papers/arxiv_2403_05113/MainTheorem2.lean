module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunseo Choi, Katelyn Gan, Andrew Li,
   Tiffany Zhu, "On the set partitions that require maximum sorts through the $aba-$avoiding
   stack", arXiv:2403.05113, https://arxiv.org/abs/2403.05113. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_05113.Lemma36

/-!
# Main Enumeration of $|p| = 2N(p) + 1$ Maximum-Sort Set Partitions (Theorem 1.2)

This module proves **Theorem 1.2** (`theorem_1_2`, and
`theorem_1_2_finpartition`) from `introduction.tex` (lines 172–174) and `proofs.tex`
(lines 76–80), together with `decide`-verified enumeration and sharpness witnesses at $N = 3$
and $N = 4$.
-/

@[expose] public section

namespace Papers.arxiv_2403_05113

section Theorem12AndFinpartition

variable {A : Type*} [DecidableEq A]

/-- Predicate on `List A` specifying the words counted in **Theorem 1.2**:
$N(p) = N$, $|p| = 2N(p) + 1$, and $\phi_{aba}^{N(p)-1}(p)$ is not sorted. -/
def IsTheorem12Word (N : ℕ) (p : List A) : Prop :=
  numAlphabets p = N ∧
    p.length = 2 * numAlphabets p + 1 ∧
    ¬ IsSorted (phiAbaIter (numAlphabets p - 1) p)

theorem isTheorem12Word_map_injective {B : Type*} [DecidableEq B] {f : A → B}
    (hf : Function.Injective f) (N : ℕ) (p : List A) :
    IsTheorem12Word N (p.map f) ↔ IsTheorem12Word N p := by
  unfold IsTheorem12Word
  rw [numAlphabets_map_injective hf, List.length_map, phiAbaIter_map_injective hf,
    isSorted_map_injective hf]

theorem isTheorem12Word_of_wordEquiv {N : ℕ} {p q : List A} (h : WordEquiv p q) :
    IsTheorem12Word N p ↔ IsTheorem12Word N q := by
  rcases h with ⟨f, rfl⟩
  exact (isTheorem12Word_map_injective f.injective N p).symm

/-- Finite set of canonical RGWs counted in **Theorem 1.2**, assembled from **Lemma 3.6** ($m = 3$),
**Lemma 3.4**, and **Lemma 3.5**. -/
def theorem12RGWFinset (N : ℕ) : Finset (List ℕ) :=
  lemma36RGWFinset N 3 ∪ (lemma34RGWFinset N ∪ lemma35RGWFinset N)

theorem mem_theorem12RGWFinset_iff {N : ℕ} (hN : 3 ≤ N) (r : List ℕ) :
    r ∈ theorem12RGWFinset N ↔ IsRGW r ∧ IsTheorem12Word N r := by
  unfold theorem12RGWFinset
  simp only [Finset.mem_union]
  refine ⟨?_, ?_⟩
  · rintro (hr36 | (hr34 | hr35))
    · rw [mem_lemma36RGWFinset_iff hN (by omega)] at hr36
      rcases hr36 with ⟨hrgw, hnum, hunsort, _, hcard, hlen⟩
      exact ⟨hrgw, hnum, by omega, hunsort⟩
    · rw [mem_lemma34RGWFinset_iff hN] at hr34
      rcases hr34 with ⟨hrgw, hnum, hlen, hunsort, _⟩
      exact ⟨hrgw, hnum, hlen, hunsort⟩
    · rw [mem_lemma35RGWFinset_iff hN] at hr35
      rcases hr35 with ⟨hrgw, hnum, hlen, hunsort, _⟩
      exact ⟨hrgw, hnum, hlen, hunsort⟩
  · rintro ⟨hrgw, hnum, hlen, hunsort⟩
    have hr_pos : 0 < r.length := by omega
    obtain ⟨aStar, ⟨_, haStar_card, hother⟩, _⟩ := lemma_3_2 hlen hunsort
    by_cases hr0 : r[0]'hr_pos = aStar
    · left
      rw [mem_lemma36RGWFinset_iff hN (by omega)]
      have hcard3 : (indSingleton r (r[0]'hr_pos)).card = 3 := hr0 ▸ haStar_card
      exact ⟨hrgw, hnum, hunsort, hr_pos, hcard3, by omega⟩
    · right
      have hcard2 : (indSingleton r (r[0]'hr_pos)).card = 2 :=
        hother (r[0]'hr_pos) (List.getElem_mem hr_pos) hr0
      rw [hnum] at hlen hunsort
      exact Finset.mem_union.mp
        (mem_lemma34_or_lemma35_of_count_first_two hN hrgw hnum hlen hunsort hcard2)

private theorem choose_one (k : ℕ) : k.choose 1 = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change k.choose 0 + k.choose 1 = k + 1
    rw [Nat.choose_zero_right, ih, Nat.add_comm]

private theorem choose_two_mul_eq (N : ℕ) :
    (2 * N).choose 2 = (N + 1).choose 2 + 3 * N.choose 2 := by
  induction N with
  | zero => decide
  | succ n ih =>
    have h2n : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [h2n]
    have hc1 : ((2 * n + 1) + 1).choose 2 = (2 * n + 1).choose 1 + (2 * n + 1).choose 2 := rfl
    have hc2 : (2 * n + 1).choose 2 = (2 * n).choose 1 + (2 * n).choose 2 := rfl
    have hc3 : (n + 1 + 1).choose 2 = (n + 1).choose 1 + (n + 1).choose 2 := rfl
    rw [hc1, hc2, hc3, choose_one, choose_one, choose_one]
    have hc4 : (n + 1).choose 2 = n + n.choose 2 := by
      change n.choose 1 + n.choose 2 = n + n.choose 2
      rw [choose_one]
    omega

theorem card_theorem12RGWFinset {N : ℕ} (hN : 3 ≤ N) :
    (theorem12RGWFinset N).card = (N + 1).choose 2 + 2 * N.choose 2 := by
  unfold theorem12RGWFinset
  have hdisj36 : Disjoint (lemma36RGWFinset N 3) (lemma34RGWFinset N ∪ lemma35RGWFinset N) := by
    rw [Finset.disjoint_left]
    intro r hr36 hr2
    rw [mem_lemma36RGWFinset_iff hN (by omega)] at hr36
    rcases hr36 with ⟨_, _, _, hr_pos, hcard3, _⟩
    rcases Finset.mem_union.mp hr2 with hr34 | hr35
    · rw [mem_lemma34RGWFinset_iff hN] at hr34
      rcases hr34 with ⟨_, _, _, _, _, hcard2, _⟩
      omega
    · rw [mem_lemma35RGWFinset_iff hN] at hr35
      rcases hr35 with ⟨_, _, _, _, _, hcard2, _⟩
      omega
  rw [Finset.card_union_of_disjoint hdisj36,
    Finset.card_union_of_disjoint (disjoint_lemma34_lemma35 hN),
    card_lemma36RGWFinset hN (by omega), card_lemma34RGWFinset hN, card_lemma35RGWFinset hN]
  have h1 : 2 * N + 3 - 3 = 2 * N := by omega
  have h2 : N + 3 - 3 = N := by omega
  have h3 : 3 - 1 = 2 := rfl
  rw [h1, h2, h3]
  have hid := choose_two_mul_eq N
  omega

/-- **Theorem 1.2** (`introduction.tex`, lines 172–174, and `proofs.tex`,
lines 78–80):
For fixed $N \ge 3$ over an infinite alphabet `A`, the number of inequivalent set partitions `p`
with $N(p) = N$, $|p| = 2N(p) + 1$, and $\phi_{aba}^{N(p)-1}(p)$ unsorted is
$\binom{N+1}{2} + 2\binom{N}{2}$. -/
theorem theorem_1_2 [Infinite A] {N : ℕ} (hN : 3 ≤ N) :
    Nat.card { q : Quotient (wordEquivSetoid A) //
      OnWordClass (IsTheorem12Word (A := A) N) isTheorem12Word_of_wordEquiv q } =
        (N + 1).choose 2 + 2 * N.choose 2 := by
  rw [natCard_quotient_eq_finset_rgw (IsTheorem12Word (A := A) N) isTheorem12Word_of_wordEquiv
    (IsTheorem12Word (A := ℕ) N)
    (fun r ↦ isTheorem12Word_map_injective (Infinite.natEmbedding A).injective N r)
    (theorem12RGWFinset N) (mem_theorem12RGWFinset_iff hN)]
  exact card_theorem12RGWFinset hN

/-- Bridge lemma: under `rgwEquivFinpartition L`, the number of distinct letters `numAlphabets` of
the canonical RGW equals the number of blocks `P.parts.card` of the `Finpartition`. -/
theorem numAlphabets_rgwEquivFinpartition_symm {L : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin L))) :
    numAlphabets ((rgwEquivFinpartition L).symm P).1 = P.parts.card := by
  let w : List (Finset (Fin L)) := List.ofFn fun i : Fin L ↦ P.part i
  have hsymm : ((rgwEquivFinpartition L).symm P).1 = toRGW w := rfl
  rw [hsymm, numAlphabets_toRGW]
  rw [numAlphabets_def]
  have hfin : w.toFinset = P.parts := by
    ext t
    simp only [w, List.mem_toFinset, List.mem_ofFn]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, rfl⟩
      exact P.part_mem.mpr (Finset.mem_univ i)
    · intro ht
      obtain ⟨i, hi⟩ := P.nonempty_of_mem_parts ht
      exact ⟨i, P.part_eq_of_mem ht hi⟩
  rw [hfin]

/-- Predicate on Mathlib's `Finpartition (Finset.univ : Finset (Fin (2 * N + 1)))` expressing that
`P` has `N` blocks and its canonical RGW requires all `N` sorts through $\phi_{aba}$. -/
def IsMaxUnsortedFinpartition (N : ℕ)
    (P : Finpartition (Finset.univ : Finset (Fin (2 * N + 1)))) : Prop :=
  P.parts.card = N ∧
    ¬ IsSorted (phiAbaIter (N - 1) ((rgwEquivFinpartition (2 * N + 1)).symm P).1)

/-- `Finpartition` form of **Theorem 1.2**: for $N \ge 3$, the number of set partitions of
`Fin (2 * N + 1)` into `N` blocks requiring all `N` passes through the $aba$-avoiding stack is
$\binom{N+1}{2} + 2\binom{N}{2}$. -/
theorem theorem_1_2_finpartition {N : ℕ} (hN : 3 ≤ N) :
    Nat.card { P : Finpartition (Finset.univ : Finset (Fin (2 * N + 1))) //
      IsMaxUnsortedFinpartition N P } = (N + 1).choose 2 + 2 * N.choose 2 := by
  let L := 2 * N + 1
  let eSub :
      { P : Finpartition (Finset.univ : Finset (Fin L)) // IsMaxUnsortedFinpartition N P } ≃
        { r : List ℕ // r ∈ theorem12RGWFinset N } :=
    { toFun := fun ⟨P, hcard, hunsort⟩ ↦
        let rSub := (rgwEquivFinpartition L).symm P
        ⟨rSub.1, by
          rw [mem_theorem12RGWFinset_iff hN]
          have hnum : numAlphabets rSub.1 = N :=
            (numAlphabets_rgwEquivFinpartition_symm P).trans hcard
          exact ⟨rSub.2.1, hnum, hnum ▸ rSub.2.2, hnum ▸ hunsort⟩⟩
      invFun := fun ⟨r, hr⟩ ↦
        have hmem := (mem_theorem12RGWFinset_iff hN r).mp hr
        have hlen : r.length = L := by
          rcases hmem with ⟨_, hnum, hl, _⟩
          omega
        let P := rgwEquivFinpartition L ⟨r, hmem.1, hlen⟩
        ⟨P, by
          have hsymm : ((rgwEquivFinpartition L).symm P).1 = r := by
            simp [P]
          refine ⟨?_, ?_⟩
          · rw [← numAlphabets_rgwEquivFinpartition_symm P, hsymm]
            exact hmem.2.1
          · rw [hsymm, ← hmem.2.1]
            exact hmem.2.2.2⟩
      left_inv := fun ⟨P, _⟩ ↦ by
        ext1
        exact (rgwEquivFinpartition L).apply_symm_apply P
      right_inv := fun ⟨r, hr⟩ ↦ by
        ext1
        dsimp only
        have hmem := (mem_theorem12RGWFinset_iff hN r).mp hr
        have hlen : r.length = L := by
          rcases hmem with ⟨_, hnum, hl, _⟩
          omega
        exact congrArg Subtype.val ((rgwEquivFinpartition L).symm_apply_apply ⟨r, hmem.1, hlen⟩) }
  rw [Nat.card_congr eSub, Nat.card_eq_fintype_card, Fintype.card_coe]
  exact card_theorem12RGWFinset hN

/-- Concrete `decide`-verified witness for **Theorem 1.2** at $N = 3$ ($|p| = 7$):
there are $6$ canonical RGWs from **Lemma 3.6** ($m = 3$), $3$ from **Lemma 3.4**, and $3$ from
**Lemma 3.5**, giving $6 + 2 \cdot 3 = 12$ total maximum-sort partitions, each unsorted after $2$
passes and sorted after $3$ passes. -/
theorem theorem_1_2_witness_N3 :
    (lemma36RGWFinset 3 3).card = 6 ∧
      (lemma34RGWFinset 3).card = 3 ∧
      (lemma35RGWFinset 3).card = 3 ∧
      (theorem12RGWFinset 3).card = 12 ∧
      ∀ r ∈ theorem12RGWFinset 3,
        toRGW r = r ∧ numAlphabets r = 3 ∧ r.length = 7 ∧
          ¬ IsSorted (phiAbaIter 2 r) ∧ IsSorted (phiAbaIter 3 r) := by
  decide

/-- Concrete `decide`-verified witness for **Theorem 1.2** at $N = 4$ ($|p| = 9$):
there are $\binom{5}{2} + 2\binom{4}{2} = 10 + 12 = 22$ canonical RGWs requiring all $4$ passes. -/
theorem theorem_1_2_witness_N4 :
    (lemma36RGWFinset 4 3).card = 10 ∧
      (lemma34RGWFinset 4).card = 6 ∧
      (lemma35RGWFinset 4).card = 6 ∧
      (theorem12RGWFinset 4).card = 22 := by
  decide

end Theorem12AndFinpartition

end Papers.arxiv_2403_05113
