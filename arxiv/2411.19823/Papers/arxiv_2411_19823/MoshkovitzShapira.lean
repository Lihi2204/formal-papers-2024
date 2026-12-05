module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eion Mulrenin, Cosmin Pohoata, Dmitrii
   Zakharov, "Color avoidance for monotone paths", arXiv:2411.19823,
   https://arxiv.org/abs/2411.19823. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19823.Downsets
public import PaperLib.Analysis.SpecialFunctions.BinaryTower

import PaperLib.Combinatorics.OrderedGraph.MonotonePath
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Choose.Sum

/-!
# Erdős–Szekeres and Moshkovitz–Shapira Bounds for Monotone Tight Paths

This module establishes the classical monotone-path Ramsey results cited in arXiv:2411.19823:

1. **`1`-increasing lower bounds (`lt_MS_of_isSIncreasing`)**: top-down representative extraction
   across `k - 2` levels turns any `1`-increasing sequence of length `m` in
   `IterPowerset (Fin r → Fin n) (k - 2)` into an `r`-coloring of `Fin m` avoiding monochromatic
   tight monotone paths of length `n`, proving `m < MS k n r`.
2. **Erdős–Szekeres (1935)**: `MS 2 n 2 = n ^ 2 + 1` (for `1 ≤ n` and `3 ≤ n`, via
   `SimpleGraph.orderedRamseyNumber_pathGraph`) and `MS 3 n 2 = (2 * n).choose n + 1` (for
   `1 ≤ n` and `4 ≤ n`, via Seidenberg's injection and the `1`-increasing down-set order).
3. **`2`-uniform `R`-color bound (`MS_two_two_le`)**: `MS 2 2 R ≤ 2 ^ R + 1` for all `R : ℕ`.
4. **Moshkovitz–Shapira (2014) bounds**: upper tower bound
   `MS k n r ≤ Nat.iterExpTwo (k - 2) (2 * n ^ (r - 1))` for `3 ≤ k`, `2 ≤ r`, `2 ≤ n`, and lower
   tower bound `Real.iterExpTwo (k - 2) ((n : ℝ) ^ (r - 1) / (2 * Real.sqrt (r : ℝ))) ≤ MS k n r`
   for `n` large via discrete Chebyshev concentration and iterated middle-layer families.

## Main declarations

- `Papers.arxiv_2411_19823.lt_MS_of_isSIncreasing`
- `Papers.arxiv_2411_19823.erdos_szekeres_two_of_one_le`,
  `Papers.arxiv_2411_19823.erdos_szekeres_two`,
  `Papers.arxiv_2411_19823.erdos_szekeres_three_of_one_le`,
  `Papers.arxiv_2411_19823.erdos_szekeres_three`
- `Papers.arxiv_2411_19823.MS_two_two_le`
- `Papers.arxiv_2411_19823.moshkovitz_shapira_upper`,
  `Papers.arxiv_2411_19823.moshkovitz_shapira_lower`

## Source correspondence

- `pohoata_2025.tex`:
  - Lines 134–143: `erdos_szekeres_two_of_one_le`, `erdos_szekeres_two`,
    `erdos_szekeres_three_of_one_le`, `erdos_szekeres_three` (source line 135 writes an unused
    `r ≥ 2` while fixing `2` in $MS_2(n; 2)$).
  - Lines 150–158: `moshkovitz_shapira_upper`, `moshkovitz_shapira_lower`.
  - Lines 225–241 and lines 445–451 (`MS_two_two_le` for `k = 4` of
    `maink`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_19823

open Finset

/-! ### 1. Lower Bounds on `MS` from `1`-Increasing Sequences -/

section SIncreasingLower

private lemma castOrderIso_trans_orderEmbInit {a d m : ℕ} (h : a = d - 1) (hd : a + 1 = d)
    (w : Fin d ↪o Fin m) :
    (Fin.castOrderIso h).toOrderEmbedding.trans (orderEmbInit w) =
      orderEmbInit ((Fin.castOrderIso hd).toOrderEmbedding.trans w) := by
  ext j
  rw [RelEmbedding.trans_apply, orderEmbInit_apply, orderEmbInit_apply, RelEmbedding.trans_apply]
  rfl

private lemma castOrderIso_trans_orderEmbTail {a d m : ℕ} (h : a = d - 1) (hd : a + 1 = d)
    (w : Fin d ↪o Fin m) :
    (Fin.castOrderIso h).toOrderEmbedding.trans (orderEmbTail w) =
      orderEmbTail ((Fin.castOrderIso hd).toOrderEmbedding.trans w) := by
  ext j
  rw [RelEmbedding.trans_apply, orderEmbTail_apply, orderEmbTail_apply, RelEmbedding.trans_apply]
  rfl

private lemma extract_sLess_step {n r m s d : ℕ}
    (g : (Fin s ↪o Fin m) → IterPowerset (Fin r → Fin n) (d + 1))
    (hg : ∀ w : Fin (s + 1) ↪o Fin m,
      SLess n r 1 (d + 1) (g (orderEmbInit w)) (g (orderEmbTail w))) :
    ∃ g' : (Fin (s + 1) ↪o Fin m) → IterPowerset (Fin r → Fin n) d,
      ∀ w : Fin (s + 2) ↪o Fin m,
        SLess n r 1 d (g' (orderEmbInit w)) (g' (orderEmbTail w)) := by
  classical
  have hex : ∀ u : Fin (s + 1) ↪o Fin m,
      ∃ F' ∈ g (orderEmbTail u), ∀ F ∈ g (orderEmbInit u), SLess n r 1 d F F' :=
    fun u ↦ sLess_succ_iff.mp (hg u)
  let g' : (Fin (s + 1) ↪o Fin m) → IterPowerset (Fin r → Fin n) d :=
    fun u ↦ Classical.choose (hex u)
  refine ⟨g', fun w ↦ ?_⟩
  have hmem : g' (orderEmbInit w) ∈ g (orderEmbTail (orderEmbInit w)) :=
    (Classical.choose_spec (hex (orderEmbInit w))).1
  have hdom : ∀ F ∈ g (orderEmbInit (orderEmbTail w)),
      SLess n r 1 d F (g' (orderEmbTail w)) :=
    (Classical.choose_spec (hex (orderEmbTail w))).2
  have heq : orderEmbTail (orderEmbInit w) = orderEmbInit (orderEmbTail w) := by
    ext j; rw [orderEmbTail_apply, orderEmbInit_apply, orderEmbInit_apply, orderEmbTail_apply]
  rw [heq] at hmem
  exact hdom _ hmem

private lemma extract_sLess_down {n r m : ℕ} :
    ∀ (d s : ℕ) (g : (Fin s ↪o Fin m) → IterPowerset (Fin r → Fin n) d),
      (∀ w : Fin (s + 1) ↪o Fin m, SLess n r 1 d (g (orderEmbInit w)) (g (orderEmbTail w))) →
      ∃ g' : (Fin (s + d) ↪o Fin m) → (Fin r → Fin n),
        ∀ w : Fin (s + d + 1) ↪o Fin m,
          SLess n r 1 0 (g' (orderEmbInit w)) (g' (orderEmbTail w))
  | 0, s, g, hg => ⟨g, hg⟩
  | d + 1, s, g, hg => by
    obtain ⟨g₁, hg₁⟩ := extract_sLess_step g hg
    obtain ⟨g', hg'⟩ := extract_sLess_down d (s + 1) g₁ hg₁
    let g'' : (Fin (s + (d + 1)) ↪o Fin m) → (Fin r → Fin n) := fun u ↦
      g' ((Fin.castOrderIso (by omega : s + 1 + d = s + (d + 1))).toOrderEmbedding.trans u)
    refine ⟨g'', fun w ↦ ?_⟩
    dsimp only [g'']
    rw [castOrderIso_trans_orderEmbInit (by omega) (by omega) w,
      castOrderIso_trans_orderEmbTail (by omega) (by omega) w]
    exact hg' _

private def shiftOrderEmb {N l t : ℕ} (v : Fin N ↪o Fin t) (i : ℕ) (hl : i + l ≤ N) :
    Fin l ↪o Fin t :=
  OrderEmbedding.ofStrictMono (fun j ↦ v ⟨i + j.1, by omega⟩) fun a b hab ↦
    v.strictMono (Fin.mk_lt_mk.mpr (by have : a.1 < b.1 := hab; omega))

private lemma shiftOrderEmb_apply {N l t : ℕ} (v : Fin N ↪o Fin t) (i : ℕ) (hl : i + l ≤ N)
    (j : Fin l) : shiftOrderEmb v i hl j = v ⟨i + j.1, by omega⟩ := rfl

/-- Any `1`-increasing sequence of length `m` in `IterPowerset (Fin r → Fin n) (k - 2)` yields
`m < MS k n r` whenever `2 ≤ k`, `1 ≤ n`, and `1 ≤ r`. -/
theorem lt_MS_of_isSIncreasing {k n r m : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) (hr : 1 ≤ r)
    {f : Fin m → IterPowerset (Fin r → Fin n) (k - 2)} (hf : IsSIncreasing k n r 1 m f) :
    m < MS k n r := by
  classical
  rw [lt_MS_iff, isMonotonePathRamsey_iff, not_forall]
  by_cases hm : m < n + k - 1
  · refine ⟨fun _ ↦ ⟨0, hr⟩, ?_⟩
    rw [hasMonoTightPath_iff]; rintro ⟨v, _, _⟩
    have hcard := Fintype.card_le_of_injective v v.injective
    simp only [Fintype.card_fin] at hcard; omega
  · let g₀ : (Fin 1 ↪o Fin m) → IterPowerset (Fin r → Fin n) (k - 2) := fun u ↦ f (u 0)
    have hg₀ : ∀ w : Fin 2 ↪o Fin m,
        SLess n r 1 (k - 2) (g₀ (orderEmbInit w)) (g₀ (orderEmbTail w)) := fun w ↦ by
      have hlt : orderEmbInit w 0 < orderEmbTail w 0 := by
        rw [orderEmbInit_apply, orderEmbTail_apply]
        exact w.strictMono (Fin.mk_lt_mk.mpr (by omega))
      exact isSIncreasing_iff.mp hf _ _ hlt
    obtain ⟨g', hg'⟩ := extract_sLess_down (k - 2) 1 g₀ hg₀
    have hk_eq : 1 + (k - 2) = k - 1 := by omega
    have hk_eq2 : 1 + (k - 2) + 1 = k := by omega
    let g : (Fin (k - 1) ↪o Fin m) → (Fin r → Fin n) :=
      fun u ↦ g' ((Fin.castOrderIso hk_eq).toOrderEmbedding.trans u)
    have hg : ∀ w : Fin k ↪o Fin m, ∃ c : Fin r, g (orderEmbInit w) c < g (orderEmbTail w) c :=
      fun w ↦ by
        have hs := hg' ((Fin.castOrderIso hk_eq2).toOrderEmbedding.trans w)
        rw [sLess_zero_iff] at hs
        obtain ⟨c, hc⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hs)
        refine ⟨c, ?_⟩
        dsimp only [g]
        rw [castOrderIso_trans_orderEmbInit hk_eq hk_eq2 w,
          castOrderIso_trans_orderEmbTail hk_eq hk_eq2 w]
        exact (Finset.mem_filter.mp hc).2
    let Δ : {e : Finset (Fin m) // e.card = k} → Fin r :=
      fun e ↦ Classical.choose (hg (e.1.orderEmbOfFin e.2))
    refine ⟨Δ, ?_⟩
    rw [hasMonoTightPath_iff]; rintro ⟨v, c, hv⟩
    have hstep : ∀ i : Fin n,
        (g (shiftOrderEmb v i.1 (by omega)) c).1 <
          (g (shiftOrderEmb v (i.1 + 1) (by omega)) c).1 := fun i ↦ by
      let w := shiftOrderEmb v i.1 (by omega : i.1 + k ≤ n + k - 1)
      let e := (monotoneTightPathEdge k n v i).1.orderEmbOfFin (monotoneTightPathEdge k n v i).2
      have heq_emb : e = w := DFunLike.coe_injective (Finset.orderEmbOfFin_unique
        (monotoneTightPathEdge k n v i).2
        (fun j ↦ (mem_monotoneTightPathEdge_iff).mpr ⟨j, rfl⟩) w.strictMono).symm
      have hspec := Classical.choose_spec (hg e)
      rw [show Classical.choose (hg e) = c from hv i, heq_emb] at hspec
      have hinit : orderEmbInit w = shiftOrderEmb v i.1 (by omega) := by
        ext j; rw [orderEmbInit_apply]; rfl
      have htail : orderEmbTail w = shiftOrderEmb v (i.1 + 1) (by omega) := by
        ext j; rw [orderEmbTail_apply]
        exact congrArg (fun idx ↦ (v idx).1) (Fin.ext (by dsimp [w, shiftOrderEmb_apply]; omega))
      rwa [hinit, htail] at hspec
    have hle_ind : ∀ (i : ℕ) (hi : i ≤ n), i ≤ (g (shiftOrderEmb v i (by omega)) c).1 := by
      intro i
      induction i with
      | zero => intro _; exact Nat.zero_le _
      | succ i ih =>
        intro hi; have h1 := ih (by omega); have h2 := hstep ⟨i, by omega⟩
        dsimp only at h2; omega
    have hbot := hle_ind n le_rfl
    have hlt := (g (shiftOrderEmb v n (by omega)) c).2
    omega

private lemma isSIncreasing_powerset_sort {n r d : ℕ}
    (W : Finset (IterPowerset (Fin r → Fin n) d))
    (hW : ∀ a ∈ W, ∀ b ∈ W, a ≠ b → SLess n r 1 d a b) :
    ∃ f : Fin (2 ^ W.card) → IterPowerset (Fin r → Fin n) (d + 1),
      IsSIncreasing (d + 3) n r 1 (2 ^ W.card) f := by
  classical
  let e := Fintype.equivFin (IterPowerset (Fin r → Fin n) (d + 1))
  let key : IterPowerset (Fin r → Fin n) (d + 1) → ℕ ×ₗ ℕ := fun F ↦ toLex (F.card, (e F).1)
  have hkey_inj : Function.Injective key := fun A B h ↦
    e.injective (Fin.ext (congrArg (fun p : ℕ ×ₗ ℕ ↦ (ofLex p).2) h))
  let rel : IterPowerset (Fin r → Fin n) (d + 1) →
      IterPowerset (Fin r → Fin n) (d + 1) → Prop := fun A B ↦ key A ≤ key B
  have : IsTrans (IterPowerset (Fin r → Fin n) (d + 1)) rel := ⟨fun _ _ _ h1 h2 ↦ h1.trans h2⟩
  have : Std.Antisymm rel := ⟨fun _ _ h1 h2 ↦ hkey_inj (le_antisymm h1 h2)⟩
  have : Std.Total rel := ⟨fun _ _ ↦ le_total _ _⟩
  let L := W.powerset.sort rel
  have hlen : L.length = 2 ^ W.card := by simp only [L, Finset.length_sort, Finset.card_powerset]
  let f : Fin (2 ^ W.card) → IterPowerset (Fin r → Fin n) (d + 1) := fun i ↦ L[i.1]'(by omega)
  refine ⟨f, isSIncreasing_iff.mpr fun i j hij ↦ ?_⟩
  change SLess n r 1 (d + 1) (f i) (f j); rw [sLess_succ_iff]
  let A := L[i.1]'(by omega); let B := L[j.1]'(by omega)
  have hA_sub : A ⊆ W := Finset.mem_powerset.mp ((Finset.mem_sort rel).mp (List.getElem_mem ..))
  have hB_sub : B ⊆ W := Finset.mem_powerset.mp ((Finset.mem_sort rel).mp (List.getElem_mem ..))
  have hpair : rel A B := by
    have hp := Finset.pairwise_sort W.powerset rel; change List.Pairwise rel L at hp
    exact hp.rel_get_of_lt (a := ⟨i.1, by omega⟩) (b := ⟨j.1, by omega⟩) hij
  have hcard_le : A.card ≤ B.card := by
    rcases Prod.Lex.le_iff.mp hpair with h | ⟨h, _⟩ <;> exact h.le
  have hne : A ≠ B := by
    have hnd := Finset.sort_nodup W.powerset rel; change L.Nodup at hnd
    exact hnd.get_inj_iff.ne.mpr (Fin.ext_iff.ne.mpr (by dsimp; exact Fin.val_ne_of_ne hij.ne))
  have hnsub : ¬ (B ⊆ A) := fun hsub ↦ hne (Finset.eq_of_subset_of_card_le hsub hcard_le).symm
  obtain ⟨b, hbB, hbA⟩ := Finset.not_subset.mp hnsub
  refine ⟨b, hbB, fun a haA ↦ hW a (hA_sub haA) b (hB_sub hbB) fun hab ↦ hbA (hab ▸ haA)⟩

end SIncreasingLower

/-! ### 2. Erdős–Szekeres (1935), `MS 2 2 R`, and Moshkovitz–Shapira Upper Bound -/

section ErdosSzekeresAndUpper

private lemma monotoneTightPathEdge_two_eq {n N : ℕ} (v : Fin (n + 2 - 1) ↪o Fin N)
    (i : Fin n) :
    (monotoneTightPathEdge 2 n v i).1 = {v ⟨i.1, by omega⟩, v ⟨i.1 + 1, by omega⟩} := by
  ext x; simp only [mem_monotoneTightPathEdge_iff, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨j, hj⟩ ↦ by fin_cases j <;> simp [← hj], fun h ↦ ?_⟩
  rcases h with rfl | rfl
  · exact ⟨⟨0, by decide⟩, rfl⟩
  · exact ⟨⟨1, by decide⟩, rfl⟩

private lemma pair_min'_max'_of_lt {α : Type*} [LinearOrder α] {a b : α} (h : a < b) :
    ({a, b} : Finset α).min' (by simp) = a ∧ ({a, b} : Finset α).max' (by simp) = b := by
  refine ⟨le_antisymm (Finset.min'_le _ _ (by simp)) (Finset.le_min' _ _ _ fun x hx ↦ ?_),
    le_antisymm (Finset.max'_le _ _ _ fun x hx ↦ ?_) (Finset.le_max' _ _ (by simp))⟩
  · rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact le_rfl
    · exact (Finset.mem_singleton.mp hx').symm ▸ h.le
  · rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact h.le
    · exact (Finset.mem_singleton.mp hx').le

private lemma isMonotonePathRamsey_two_iff_isOrderedRamsey (n N : ℕ) :
    IsMonotonePathRamsey 2 n 2 N ↔
      (⊤ : SimpleGraph (Fin N)).IsOrderedRamsey (SimpleGraph.pathGraph (n + 1)) := by
  classical
  simp only [isMonotonePathRamsey_iff, hasMonoTightPath_iff, SimpleGraph.isOrderedRamsey_iff,
    SimpleGraph.isOrderedRamsey₂_top_iff_compl]
  constructor
  · intro h G
    let Δ : {e : Finset (Fin N) // e.card = 2} → Fin 2 := fun e ↦
      let hne : e.1.Nonempty := Finset.card_pos.mp (by omega)
      if G.Adj (e.1.min' hne) (e.1.max' hne) then 0 else 1
    obtain ⟨v, c, hv⟩ := h Δ
    have hv_edge : ∀ i : Fin n,
        Δ (monotoneTightPathEdge 2 n v i) =
          if G.Adj (v ⟨i.1, by omega⟩) (v ⟨i.1 + 1, by omega⟩) then 0 else 1 := fun i ↦ by
      have he := monotoneTightPathEdge_two_eq v i
      have hlt : (⟨i.1, by omega⟩ : Fin (n + 2 - 1)) < ⟨i.1 + 1, by omega⟩ :=
        Fin.mk_lt_mk.mpr (by omega)
      have hpair := pair_min'_max'_of_lt (v.strictMono hlt)
      simp only [Δ]; congr 1; simp only [he]; rw [hpair.1, hpair.2]
    have h1 : ∀ i : Fin n,
        (c = 0 → G.Adj (v ⟨i.1, by omega⟩) (v ⟨i.1 + 1, by omega⟩)) ∧
        (c = 1 → ¬ G.Adj (v ⟨i.1, by omega⟩) (v ⟨i.1 + 1, by omega⟩)) := fun i ↦ by
      have hi := hv i; rw [hv_edge] at hi
      split_ifs at hi with hadj
      · exact ⟨fun _ ↦ hadj, fun hc ↦ by simp [hc] at hi⟩
      · exact ⟨fun hc ↦ by simp [hc] at hi, fun _ ↦ hadj⟩
    have hstep : ∀ {a b : Fin (n + 1)}, (SimpleGraph.pathGraph (n + 1)).Adj a b →
        (c = 0 → G.Adj (v a) (v b)) ∧ (c = 1 → Gᶜ.Adj (v a) (v b)) := fun {a b} hab ↦ by
      rcases SimpleGraph.pathGraph_adj.mp hab with h | h
      · obtain ⟨ha, hna⟩ := h1 ⟨a.1, by have := b.2; omega⟩
        refine ⟨fun hc ↦ by simpa [Fin.ext_iff, h] using ha hc,
          fun hc ↦ ⟨v.injective.ne (Fin.ext_iff.ne.mpr (by omega)),
            fun hadj ↦ hna hc (by simpa [Fin.ext_iff, h] using hadj)⟩⟩
      · obtain ⟨hb, hnb⟩ := h1 ⟨b.1, by have := a.2; omega⟩
        refine ⟨fun hc ↦ (by simpa [Fin.ext_iff, h] using hb hc : G.Adj (v b) (v a)).symm,
          fun hc ↦ ⟨v.injective.ne (Fin.ext_iff.ne.mpr (by omega)),
            fun hadj ↦ hnb hc (by simpa [Fin.ext_iff, h] using hadj.symm)⟩⟩
    fin_cases c
    · refine Or.inl ⟨SimpleGraph.OrderedCopy.ofStrictMono v v.strictMono fun hab ↦ ?_⟩
      exact (hstep hab).1 rfl
    · refine Or.inr ⟨SimpleGraph.OrderedCopy.ofStrictMono v v.strictMono fun hab ↦ ?_⟩
      exact (hstep hab).2 rfl
  · intro h Δ
    let G : SimpleGraph (Fin N) :=
      SimpleGraph.mk (fun u v ↦ ∃ huv : u ≠ v, Δ ⟨{u, v}, Finset.card_pair huv⟩ = 0)
        ⟨fun {u v} ⟨huv, hc⟩ ↦
          ⟨huv.symm, by convert hc using 2; exact Subtype.ext (Finset.pair_comm _ _)⟩⟩
        ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩
    rcases h G with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
    · let v := OrderEmbedding.ofStrictMono f f.strictMono
      refine ⟨v, 0, fun i ↦ ?_⟩
      obtain ⟨_, hc⟩ := f.map_adj (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl) :
        (SimpleGraph.pathGraph (n + 1)).Adj ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩)
      exact (congrArg Δ (Subtype.ext (monotoneTightPathEdge_two_eq v i))).trans hc
    · let v := OrderEmbedding.ofStrictMono f f.strictMono
      refine ⟨v, 1, fun i ↦ ?_⟩
      have hadj : Gᶜ.Adj (f ⟨i.1, by omega⟩) (f ⟨i.1 + 1, by omega⟩) :=
        f.map_adj (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl))
      have hnot0 : Δ ⟨{f ⟨i.1, by omega⟩, f ⟨i.1 + 1, by omega⟩}, Finset.card_pair hadj.1⟩ ≠ 0 :=
        fun hc ↦ hadj.2 ⟨hadj.1, hc⟩
      let x := Δ ⟨{f ⟨i.1, by omega⟩, f ⟨i.1 + 1, by omega⟩}, Finset.card_pair hadj.1⟩
      have h1 : x = 1 := Fin.ext (by have := x.2; have := Fin.val_ne_of_ne hnot0; omega)
      exact (congrArg Δ (Subtype.ext (monotoneTightPathEdge_two_eq v i))).trans h1

/-- Erdős–Szekeres (1935) for `k = 2` and `1 ≤ n`: `MS 2 n 2 = n ^ 2 + 1`. -/
theorem erdos_szekeres_two_of_one_le {n : ℕ} (hn : 1 ≤ n) : MS 2 n 2 = n ^ 2 + 1 := by
  have hn1 : 1 ≤ n + 1 := Nat.le_trans hn (Nat.le_succ n)
  have hle : MS 2 n 2 ≤ n ^ 2 + 1 := by
    rw [MS_le_iff, isMonotonePathRamsey_two_iff_isOrderedRamsey,
      ← SimpleGraph.orderedRamseyNumber_le_iff, SimpleGraph.orderedRamseyNumber_pathGraph hn1]
    simp
  have hge : n ^ 2 + 1 ≤ MS 2 n 2 := by
    by_contra hlt; have h1 : MS 2 n 2 ≤ n ^ 2 := by omega
    rw [MS_le_iff, isMonotonePathRamsey_two_iff_isOrderedRamsey,
      ← SimpleGraph.orderedRamseyNumber_le_iff, SimpleGraph.orderedRamseyNumber_pathGraph hn1] at h1
    simp at h1
  exact le_antisymm hle hge

/-- Erdős–Szekeres (1935) for `k = 2`: `MS 2 n 2 = n ^ 2 + 1` for `3 ≤ n` (note source line 135
states an unused `r ≥ 2` while fixing `2` in `MS_2(n; 2)`). -/
theorem erdos_szekeres_two {n : ℕ} (hn : 3 ≤ n) : MS 2 n 2 = n ^ 2 + 1 :=
  erdos_szekeres_two_of_one_le (by omega)

/-- Erdős–Szekeres (1935) cups-caps theorem for `k = 3` and `1 ≤ n`:
`MS 3 n 2 = (2 * n).choose n + 1`. -/
theorem erdos_szekeres_three_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    MS 3 n 2 = (2 * n).choose n + 1 := by
  apply le_antisymm
  · rw [MS_le_iff, isMonotonePathRamsey_iff]
    intro Δ; by_contra havoid
    have hle := card_le_choose_of_not_hasMonoTightPath_three hn havoid
    omega
  · obtain ⟨f, hf⟩ := exists_isSIncreasing_downset_finTwo n
    exact lt_MS_of_isSIncreasing (by decide) hn (by decide) hf

/-- Erdős–Szekeres (1935) cups-caps theorem for `k = 3`:
`MS 3 n 2 = (2 * n).choose n + 1` for `4 ≤ n`. -/
theorem erdos_szekeres_three {n : ℕ} (hn : 4 ≤ n) : MS 3 n 2 = (2 * n).choose n + 1 :=
  erdos_szekeres_three_of_one_le (by omega)

/-- Two-edge `R`-color monotone path bound `MS 2 2 R ≤ 2 ^ R + 1` used for `k = 4` of
Theorem `\ref{maink}`. -/
theorem MS_two_two_le (R : ℕ) : MS 2 2 R ≤ 2 ^ R + 1 := by
  classical
  rw [MS_le_iff, isMonotonePathRamsey_iff]
  intro Δ; by_contra havoid
  let N := 2 ^ R + 1
  let Φ : Fin N → Finset (Fin R) := fun v ↦
    Finset.univ.filter fun c : Fin R ↦
      ∃ u : Fin N, ∃ huv : u < v, Δ ⟨{u, v}, Finset.card_pair huv.ne⟩ = c
  have hlt_card : Fintype.card (Finset (Fin R)) < Fintype.card (Fin N) := by simp [N]
  obtain ⟨a, b, hab, hEq⟩ := Fintype.exists_ne_map_eq_of_card_lt Φ hlt_card
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm hEq.symm (lt_of_le_of_ne (not_lt.mp hlt) hab.symm)
  let c : Fin R := Δ ⟨{a, b}, Finset.card_pair hlt.ne⟩
  have hca : c ∈ Φ a := hEq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, hlt, rfl⟩
  obtain ⟨w, hwa, hwc⟩ := (Finset.mem_filter.mp hca).2
  let vfun : Fin (2 + 2 - 1) → Fin N
    | ⟨0, _⟩ => w | ⟨1, _⟩ => a | ⟨2, _⟩ => b
  let v : Fin (2 + 2 - 1) ↪o Fin N :=
    OrderEmbedding.ofStrictMono vfun fun x y hxy ↦ by
      fin_cases x <;> fin_cases y
      all_goals first | exact absurd hxy (by decide) | exact hwa | exact hwa.trans hlt | exact hlt
  refine havoid (hasMonoTightPath_iff.mpr ⟨v, c, fun i ↦ ?_⟩)
  fin_cases i
  · exact (congrArg Δ (Subtype.ext (monotoneTightPathEdge_two_eq v 0))).trans hwc
  · exact congrArg Δ (Subtype.ext (monotoneTightPathEdge_two_eq v 1))

/-- Moshkovitz–Shapira (2014) upper bound: for `3 ≤ k`, `2 ≤ r`, and `2 ≤ n`,
`MS k n r ≤ Nat.iterExpTwo (k - 2) (2 * n ^ (r - 1))`. -/
theorem moshkovitz_shapira_upper {k n r : ℕ} (hk : 3 ≤ k) (hr : 2 ≤ r) (hn : 2 ≤ n) :
    MS k n r ≤ Nat.iterExpTwo (k - 2) (2 * n ^ (r - 1)) := by
  rw [MS_le_iff, isMonotonePathRamsey_iff]
  intro Δ; by_contra havoid
  have hlt := card_lt_iterExpTwo_of_not_hasMonoTightPath hk hr (by omega : 1 ≤ n) havoid
  omega

end ErdosSzekeresAndUpper

/-! ### 3. Moshkovitz–Shapira (2014) Lower Bound via Discrete Chebyshev and Middle Layers -/

section MoshkovitzShapiraLower

private def coordSum {r n : ℕ} (x : Fin r → Fin n) : ℕ := ∑ l : Fin r, (x l).1

private lemma sum_fin_val_real (n : ℕ) :
    ∑ i : Fin n, (i.1 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (k : ℝ))]
  suffices h : 2 * ∑ i ∈ Finset.range n, (i : ℝ) = (n : ℝ) * ((n : ℝ) - 1) by linarith
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

private lemma six_mul_sum_range_sq (n : ℕ) :
    6 * ∑ i ∈ Finset.range n, (i : ℝ) ^ 2 = ((n : ℝ) - 1) * (n : ℝ) * (2 * (n : ℝ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

private lemma sum_fin_val_sq_dev (n : ℕ) :
    ∑ i : Fin n, ((i.1 : ℝ) - ((n : ℝ) - 1) / 2) ^ 2 = (n : ℝ) * ((n : ℝ) ^ 2 - 1) / 12 := by
  have h1 := sum_fin_val_real n
  have h2 : ∑ i : Fin n, (i.1 : ℝ) ^ 2 = ((n : ℝ) - 1) * (n : ℝ) * (2 * (n : ℝ) - 1) / 6 := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (k : ℝ) ^ 2)]; linarith [six_mul_sum_range_sq n]
  calc ∑ i : Fin n, ((i.1 : ℝ) - ((n : ℝ) - 1) / 2) ^ 2
      = ∑ i : Fin n, ((i.1 : ℝ) ^ 2 - ((n : ℝ) - 1) * (i.1 : ℝ) +
          (((n : ℝ) - 1) / 2) ^ 2) := Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (∑ i : Fin n, (i.1 : ℝ) ^ 2) - ((n : ℝ) - 1) * (∑ i : Fin n, (i.1 : ℝ)) +
          (n : ℝ) * (((n : ℝ) - 1) / 2) ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
    _ = (n : ℝ) * ((n : ℝ) ^ 2 - 1) / 12 := by rw [h2, h1]; ring

private def piFinSuccEquiv (r n : ℕ) :
    (Fin (r + 1) → Fin n) ≃ Fin n × (Fin r → Fin n) where
  toFun x := (x 0, fun i ↦ x i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv x := by ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
  right_inv p := by rcases p with ⟨a, y⟩; exact Prod.ext rfl (by ext i; rfl)

private lemma sum_coordSum_sq_dev (r n : ℕ) :
    ∑ x : Fin r → Fin n, ((coordSum x : ℝ) - (r : ℝ) * (((n : ℝ) - 1) / 2)) ^ 2 =
      (n : ℝ) ^ r * ((r : ℝ) * ((n : ℝ) ^ 2 - 1) / 12) := by
  let μ₁ := ((n : ℝ) - 1) / 2
  induction r with
  | zero => simp [coordSum]
  | succ r ih =>
    have hEq := Fintype.sum_equiv (piFinSuccEquiv r n).symm
      (fun p : Fin n × (Fin r → Fin n) ↦
        ((coordSum (Fin.cons p.1 p.2) : ℝ) - ((r + 1 : ℕ) : ℝ) * μ₁) ^ 2)
      (fun x : Fin (r + 1) → Fin n ↦ ((coordSum x : ℝ) - ((r + 1 : ℕ) : ℝ) * μ₁) ^ 2)
      (fun _ ↦ rfl)
    rw [← hEq, Fintype.sum_prod_type]
    have hsplit : ∀ (a : Fin n) (y : Fin r → Fin n),
        ((coordSum (Fin.cons a y) : ℝ) - ((r + 1 : ℕ) : ℝ) * μ₁) ^ 2 =
          ((a.1 : ℝ) - μ₁) ^ 2 + 2 * ((a.1 : ℝ) - μ₁) * ((coordSum y : ℝ) - (r : ℝ) * μ₁) +
          ((coordSum y : ℝ) - (r : ℝ) * μ₁) ^ 2 := fun a y ↦ by
      have hcs : (coordSum (Fin.cons a y) : ℝ) = (a.1 : ℝ) + (coordSum y : ℝ) := by
        simp only [coordSum, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Nat.cast_add,
          Nat.cast_sum]
      rw [hcs]; push_cast; ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hsum0 : ∑ a : Fin n, ((a.1 : ℝ) - μ₁) = 0 := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, sum_fin_val_real, μ₁]; ring
    have hcross : (∑ a : Fin n, ∑ y : Fin r → Fin n,
        2 * ((a.1 : ℝ) - μ₁) * ((coordSum y : ℝ) - (r : ℝ) * μ₁)) = 0 := by
      calc ∑ a : Fin n, ∑ y : Fin r → Fin n,
            2 * ((a.1 : ℝ) - μ₁) * ((coordSum y : ℝ) - (r : ℝ) * μ₁)
          = ∑ a : Fin n, (2 * ((a.1 : ℝ) - μ₁)) *
              ∑ y : Fin r → Fin n, ((coordSum y : ℝ) - (r : ℝ) * μ₁) :=
            Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum ..).symm
        _ = (2 * ∑ a : Fin n, ((a.1 : ℝ) - μ₁)) *
              ∑ y : Fin r → Fin n, ((coordSum y : ℝ) - (r : ℝ) * μ₁) := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ = 0 := by rw [hsum0]; ring
    have hterm1 : (∑ a : Fin n, ∑ _ : Fin r → Fin n, ((a.1 : ℝ) - μ₁) ^ 2) =
        (n : ℝ) ^ r * ((n : ℝ) * ((n : ℝ) ^ 2 - 1) / 12) := by
      rw [Finset.sum_comm, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, sum_fin_val_sq_dev]
    have hterm3 : (∑ _ : Fin n, ∑ y : Fin r → Fin n, ((coordSum y : ℝ) - (r : ℝ) * μ₁) ^ 2) =
        (n : ℝ) * ((n : ℝ) ^ r * ((r : ℝ) * ((n : ℝ) ^ 2 - 1) / 12)) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ih]
    rw [hterm1, hcross, hterm3]; push_cast; ring

private lemma exists_const_sum_slice (r n : ℕ) (hr : 2 ≤ r) (hn : 15 ≤ n) :
    ∃ W₀ : Finset (Fin r → Fin n),
      (∀ x ∈ W₀, ∀ y ∈ W₀, x ≠ y → SLess n r 1 0 x y) ∧
      (5 / 8 : ℝ) * (n : ℝ) ^ (r - 1) / Real.sqrt (r : ℝ) ≤ (W₀.card : ℝ) := by
  have hr_pos : (0 : ℝ) < r := by positivity
  have hsqrt_pos : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr hr_pos
  have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt (r : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hr_pos.le]; norm_cast; omega
  let μ : ℝ := (r : ℝ) * (((n : ℝ) - 1) / 2)
  let h : ℝ := Real.sqrt (r : ℝ) * (n : ℝ) / 2
  have hh_pos : 0 < h := by positivity
  have hh_sq : h ^ 2 = (r : ℝ) * (n : ℝ) ^ 2 / 4 := by
    dsimp only [h]; rw [div_pow, mul_pow, Real.sq_sqrt hr_pos.le]; ring
  have hvar : ∑ x : Fin r → Fin n, ((coordSum x : ℝ) - μ) ^ 2 ≤ (n : ℝ) ^ r * (h ^ 2 / 3) := by
    rw [sum_coordSum_sq_dev]
    calc (n : ℝ) ^ r * ((r : ℝ) * ((n : ℝ) ^ 2 - 1) / 12)
        ≤ (n : ℝ) ^ r * ((r : ℝ) * (n : ℝ) ^ 2 / 12) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      _ = (n : ℝ) ^ r * (h ^ 2 / 3) := by rw [hh_sq]; ring
  let bad := (Finset.univ : Finset (Fin r → Fin n)).filter fun x ↦ h < |(coordSum x : ℝ) - μ|
  let good := (Finset.univ : Finset (Fin r → Fin n)).filter fun x ↦ |(coordSum x : ℝ) - μ| ≤ h
  have hbad_le : (bad.card : ℝ) * h ^ 2 ≤ ∑ x ∈ bad, ((coordSum x : ℝ) - μ) ^ 2 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun x hx ↦ ?_
    rw [← sq_abs ((coordSum x : ℝ) - μ)]
    exact (sq_lt_sq' (by linarith [abs_nonneg ((coordSum x : ℝ) - μ)])
      (Finset.mem_filter.mp hx).2).le
  have hbad_card : (bad.card : ℝ) ≤ (n : ℝ) ^ r / 3 := by
    have hbad_univ := Finset.sum_le_univ_sum_of_nonneg (s := bad)
      fun x : Fin r → Fin n ↦ sq_nonneg ((coordSum x : ℝ) - μ)
    have hmul : (bad.card : ℝ) * h ^ 2 ≤ ((n : ℝ) ^ r / 3) * h ^ 2 := by
      linarith [hbad_le.trans (hbad_univ.trans hvar)]
    exact le_of_mul_le_mul_right hmul (sq_pos_of_pos hh_pos)
  have hpart : bad.card + good.card = n ^ r := by
    have hdisj : Disjoint bad good := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_lt.mpr h2 h1
    have hunion : bad ∪ good = Finset.univ := by
      ext x; simp only [bad, good, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        lt_or_ge]
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  have hgood_card : (2 / 3 : ℝ) * (n : ℝ) ^ r ≤ (good.card : ℝ) := by
    have hcast : (bad.card : ℝ) + (good.card : ℝ) = (n : ℝ) ^ r := by exact_mod_cast hpart
    linarith
  let L : ℤ := ⌈μ - h⌉; let U : ℤ := ⌊μ + h⌋; let I : Finset ℤ := Finset.Icc L U
  have hmaps : ∀ x ∈ good, (coordSum x : ℤ) ∈ I := fun x hx ↦ by
    have habs := abs_sub_le_iff.mp (Finset.mem_filter.mp hx).2
    exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (by exact_mod_cast by linarith),
      Int.le_floor.mpr (by exact_mod_cast by linarith)⟩
  have hI_card : (I.card : ℝ) ≤ Real.sqrt (r : ℝ) * (n : ℝ) + 1 := by
    by_cases hLU : L ≤ U + 1
    · have hcr : (I.card : ℝ) = (U : ℝ) + 1 - (L : ℝ) := by
        have := congrArg (Int.cast (R := ℝ)) (Int.card_Icc_of_le L U hLU)
        push_cast at this; exact this
      rw [hcr]; have : 2 * h = Real.sqrt (r : ℝ) * (n : ℝ) := by dsimp only [h]; ring
      linarith [Int.floor_le (μ + h), Int.le_ceil (μ - h)]
    · have hzero : I.card = 0 := by simp [I, Int.card_Icc]; omega
      rw [hzero, Nat.cast_zero]; positivity
  have hgood_pos : 0 < good.card := by
    have hnr : (0 : ℝ) < (n : ℝ) ^ r := by positivity
    exact_mod_cast (show (0 : ℝ) < (good.card : ℝ) by linarith)
  obtain ⟨x_init, hx_init⟩ := Finset.card_pos.mp hgood_pos
  obtain ⟨y₀, _, hmax⟩ := Finset.exists_max_image I
    (fun y ↦ (good.filter fun x ↦ (coordSum x : ℤ) = y).card) ⟨_, hmaps x_init hx_init⟩
  have hfib_le : good.card ≤ I.card * (good.filter fun x ↦ (coordSum x : ℤ) = y₀).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun x ↦ (coordSum x : ℤ)) hmaps]
    exact (Finset.sum_le_sum fun y hy ↦ hmax y hy).trans_eq (by rw [Finset.sum_const, smul_eq_mul])
  have hfib_pos : 0 < (good.filter fun x ↦ (coordSum x : ℤ) = y₀).card := by
    by_contra h0; have : (good.filter fun x ↦ (coordSum x : ℤ) = y₀).card = 0 := by omega
    rw [this, mul_zero] at hfib_le; omega
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp hfib_pos
  have hx₀_eq : (coordSum x₀ : ℤ) = y₀ := (Finset.mem_filter.mp hx₀).2
  let M := coordSum x₀
  let W₀ := (Finset.univ : Finset (Fin r → Fin n)).filter fun x ↦ coordSum x = M
  refine ⟨W₀, fun x hx y hy hxy ↦ ?_, ?_⟩
  · rw [sLess_zero_iff]; by_contra hnone
    have hle_all : ∀ l : Fin r, (y l).1 ≤ (x l).1 := fun l ↦ by
      by_contra hlt
      exact hnone (Finset.card_pos.mpr
        ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hlt⟩⟩)
    have hsum_eq : ∑ l ∈ (Finset.univ : Finset (Fin r)), (y l).1 =
        ∑ l ∈ Finset.univ, (x l).1 :=
      (Finset.mem_filter.mp hy).2.trans (Finset.mem_filter.mp hx).2.symm
    have hcoord := (Finset.sum_eq_sum_iff_of_le (fun l _ ↦ hle_all l)).mp hsum_eq
    exact hxy (funext fun l ↦ Fin.ext (hcoord l (Finset.mem_univ l)).symm)
  · have hsub_W₀ : good.filter (fun x ↦ (coordSum x : ℤ) = y₀) ⊆ W₀ := fun x hx ↦ by
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ _, by exact_mod_cast hx.2.trans hx₀_eq.symm⟩
    have hW₀_den : (2 / 3 : ℝ) * (n : ℝ) ^ r ≤
        (Real.sqrt (r : ℝ) * (n : ℝ) + 1) * (W₀.card : ℝ) := by
      have h1 : (good.card : ℝ) ≤ (I.card : ℝ) *
          ((good.filter fun x ↦ (coordSum x : ℤ) = y₀).card : ℝ) := by exact_mod_cast hfib_le
      have h2 : ((good.filter fun x ↦ (coordSum x : ℤ) = y₀).card : ℝ) ≤ (W₀.card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub_W₀
      exact (hgood_card.trans (h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)))).trans
        (mul_le_mul_of_nonneg_right hI_card (Nat.cast_nonneg _))
    have hn15 : (15 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hfrac : (5 / 8 : ℝ) * (Real.sqrt (r : ℝ) * (n : ℝ) + 1) ≤
        (2 / 3 : ℝ) * ((n : ℝ) * Real.sqrt (r : ℝ)) := by nlinarith
    have hfinal : (5 / 8 : ℝ) * (n : ℝ) ^ (r - 1) * (Real.sqrt (r : ℝ) * (n : ℝ) + 1) ≤
        ((W₀.card : ℝ) * Real.sqrt (r : ℝ)) * (Real.sqrt (r : ℝ) * (n : ℝ) + 1) := by
      calc (5 / 8 : ℝ) * (n : ℝ) ^ (r - 1) * (Real.sqrt (r : ℝ) * (n : ℝ) + 1)
          = (n : ℝ) ^ (r - 1) * ((5 / 8 : ℝ) * (Real.sqrt (r : ℝ) * (n : ℝ) + 1)) := by ring
        _ ≤ (n : ℝ) ^ (r - 1) * ((2 / 3 : ℝ) * ((n : ℝ) * Real.sqrt (r : ℝ))) :=
            mul_le_mul_of_nonneg_left hfrac (by positivity)
        _ = (2 / 3 : ℝ) * (n : ℝ) ^ r * Real.sqrt (r : ℝ) := by
            rw [show (n : ℝ) ^ r = (n : ℝ) ^ (r - 1) * (n : ℝ) by
              rw [← pow_succ, Nat.sub_add_cancel (by omega)]]; ring
        _ ≤ ((Real.sqrt (r : ℝ) * (n : ℝ) + 1) * (W₀.card : ℝ)) * Real.sqrt (r : ℝ) :=
            mul_le_mul_of_nonneg_right hW₀_den hsqrt_pos.le
        _ = ((W₀.card : ℝ) * Real.sqrt (r : ℝ)) * (Real.sqrt (r : ℝ) * (n : ℝ) + 1) := by ring
    exact (div_le_iff₀ hsqrt_pos).mpr
      (le_of_mul_le_mul_right hfinal (by positivity : 0 < Real.sqrt (r : ℝ) * (n : ℝ) + 1))

private def midLayer {n r : ℕ} (W₀ : Finset (IterPowerset (Fin r → Fin n) 0)) :
    (m : ℕ) → Finset (IterPowerset (Fin r → Fin n) m)
  | 0 => W₀
  | m + 1 => (midLayer W₀ m).powersetCard ((midLayer W₀ m).card / 2)

private lemma midLayer_sLess {n r : ℕ} (W₀ : Finset (IterPowerset (Fin r → Fin n) 0))
    (hW₀ : ∀ x ∈ W₀, ∀ y ∈ W₀, x ≠ y → SLess n r 1 0 x y) :
    ∀ (m : ℕ), ∀ A ∈ midLayer W₀ m, ∀ B ∈ midLayer W₀ m, A ≠ B → SLess n r 1 m A B := by
  intro m
  induction m with
  | zero => exact hW₀
  | succ m ih =>
    intro A hA B hB hne
    rw [midLayer, Finset.mem_powersetCard] at hA hB; rw [sLess_succ_iff]
    have hnsub : ¬ (B ⊆ A) := fun hsub ↦
      hne (Finset.eq_of_subset_of_card_le hsub (by rw [hA.2, hB.2])).symm
    obtain ⟨b, hbB, hbA⟩ := Finset.not_subset.mp hnsub
    exact ⟨b, hbB, fun a haA ↦ ih a (hA.1 haA) b (hB.1 hbB) fun hab ↦ hbA (hab ▸ haA)⟩

private lemma two_pow_le_succ_mul_choose_middle (M : ℕ) :
    ((2 : ℝ) ^ M) ≤ ((M : ℝ) + 1) * (M.choose (M / 2) : ℝ) := by
  have hnat : 2 ^ M ≤ (M + 1) * M.choose (M / 2) := by
    rw [← Nat.sum_range_choose M]
    exact (Finset.sum_le_sum fun k _ ↦ Nat.choose_le_middle k M).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, smul_eq_mul])
  exact_mod_cast hnat

private lemma linear_le_two_pow {C B q₀ q : ℕ} (h0 : C * q₀ + B ≤ 2 ^ q₀)
    (hC : C ≤ 2 ^ q₀) (hq : q₀ ≤ q) : C * q + B ≤ 2 ^ q := by
  induction q, hq using Nat.le_induction with
  | base => exact h0
  | succ k hk ih =>
    have h2 : C ≤ 2 ^ k := hC.trans (Nat.pow_le_pow_right (by decide) hk)
    rw [pow_succ', mul_add, mul_one]; omega

private lemma five_le_iterExpTwo {m : ℕ} (hm : 1 ≤ m) {a : ℝ} (ha : 32 ≤ a) :
    5 ≤ Real.iterExpTwo m a := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [Real.iterExpTwo_one]
    exact le_trans (by norm_num) ((by norm_num : (32 : ℝ) ≤ (2 : ℝ) ^ (32 : ℝ)).trans
      (Real.rpow_le_rpow_of_exponent_le one_le_two ha))
  | succ _ _ ih =>
    rw [Real.iterExpTwo_succ]
    exact le_trans (by norm_num) ((by norm_num : (32 : ℝ) = (2 : ℝ) ^ (5 : ℝ)) ▸
      Real.rpow_le_rpow_of_exponent_le one_le_two ih)

private lemma two_mul_rpow_le_choose_middle (M : ℕ) (z : ℝ)
    (hlin : 2 * ((M : ℝ) + 1) ≤ (2 : ℝ) ^ ((M : ℝ) - z)) :
    2 * (2 : ℝ) ^ z ≤ (M.choose (M / 2) : ℝ) := by
  have hpow_ge : 2 * ((M : ℝ) + 1) * (2 : ℝ) ^ z ≤ (2 : ℝ) ^ (M : ℝ) := by
    calc 2 * ((M : ℝ) + 1) * (2 : ℝ) ^ z
        ≤ (2 : ℝ) ^ ((M : ℝ) - z) * (2 : ℝ) ^ z :=
          mul_le_mul_of_nonneg_right hlin (Real.rpow_pos_of_pos zero_lt_two z).le
      _ = (2 : ℝ) ^ (((M : ℝ) - z) + z) := (Real.rpow_add zero_lt_two ((M : ℝ) - z) z).symm
      _ = (2 : ℝ) ^ (M : ℝ) := by congr 1; ring
  have hmul : 2 * (2 : ℝ) ^ z * ((M : ℝ) + 1) ≤ (M.choose (M / 2) : ℝ) * ((M : ℝ) + 1) := by
    calc 2 * (2 : ℝ) ^ z * ((M : ℝ) + 1) = 2 * ((M : ℝ) + 1) * (2 : ℝ) ^ z := by ring
      _ ≤ ((M : ℝ) + 1) * (M.choose (M / 2) : ℝ) :=
          hpow_ge.trans ((Real.rpow_natCast 2 M).symm ▸ two_pow_le_succ_mul_choose_middle M)
      _ = (M.choose (M / 2) : ℝ) * ((M : ℝ) + 1) := by ring
  exact le_of_mul_le_mul_right hmul (by positivity)

private lemma pow_le_rpow_floor {C : ℕ} {d : ℝ} (hd : 0 ≤ d)
    (hnat : C * ⌊d⌋₊ + (C + 2) ≤ 2 ^ ⌊d⌋₊) : (C : ℝ) * d + 2 ≤ (2 : ℝ) ^ d := by
  have hcast : ((C * ⌊d⌋₊ + (C + 2) : ℕ) : ℝ) ≤ ((2 ^ ⌊d⌋₊ : ℕ) : ℝ) := by exact_mod_cast hnat
  calc (C : ℝ) * d + 2 ≤ (C : ℝ) * ((⌊d⌋₊ : ℝ) + 1) + 2 := by nlinarith [Nat.lt_floor_add_one d]
    _ = ((C * ⌊d⌋₊ + (C + 2) : ℕ) : ℝ) := by push_cast; ring
    _ ≤ ((2 ^ ⌊d⌋₊ : ℕ) : ℝ) := hcast
    _ = (2 : ℝ) ^ (⌊d⌋₊ : ℝ) := by push_cast; rw [← Real.rpow_natCast]
    _ ≤ (2 : ℝ) ^ d := Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.floor_le hd)

private lemma midLayer_card_ge_two_mul_iterExpTwo {n r : ℕ}
    (W₀ : Finset (IterPowerset (Fin r → Fin n) 0)) {a : ℝ} (ha : 32 ≤ a)
    (hW₀ : (5 / 4 : ℝ) * a ≤ (W₀.card : ℝ)) :
    ∀ (m : ℕ), 1 ≤ m → 2 * Real.iterExpTwo m a ≤ ((midLayer W₀ m).card : ℝ) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    set M₀ := W₀.card; set d : ℝ := (M₀ : ℝ) - a
    have hlin : 2 * ((M₀ : ℝ) + 1) ≤ (2 : ℝ) ^ d :=
      (show 2 * ((M₀ : ℝ) + 1) ≤ (10 : ℕ) * d + 2 by dsimp [d]; linarith).trans
        (pow_le_rpow_floor (by dsimp [d]; linarith)
          (linear_le_two_pow (q₀ := 8) (by decide) (by decide)
            (Nat.le_floor (by dsimp [d]; linarith))))
    rw [Real.iterExpTwo_one, show (midLayer W₀ 1).card = M₀.choose (M₀ / 2) by
      simp [midLayer, Finset.card_powersetCard, M₀]]
    exact two_mul_rpow_le_choose_middle M₀ a hlin
  | succ k hk ih =>
    set M := (midLayer W₀ k).card; set z := Real.iterExpTwo k a
    have hz_ge : 5 ≤ z := five_le_iterExpTwo hk ha
    set d : ℝ := (M : ℝ) - z
    have hlin : 2 * ((M : ℝ) + 1) ≤ (2 : ℝ) ^ d :=
      (show 2 * ((M : ℝ) + 1) ≤ (4 : ℕ) * d + 2 by dsimp [d]; linarith).trans
        (pow_le_rpow_floor (by dsimp [d]; linarith)
          (linear_le_two_pow (q₀ := 5) (by decide) (by decide)
            (Nat.le_floor (by dsimp [d]; linarith))))
    rw [Real.iterExpTwo_succ, show (midLayer W₀ (k + 1)).card = M.choose (M / 2) by
      simp [midLayer, Finset.card_powersetCard, M]]
    exact two_mul_rpow_le_choose_middle M z hlin

/-- Moshkovitz–Shapira (2014) lower bound: for `3 ≤ k` and `2 ≤ r`, there exists
`N₀` such that for all `n ≥ N₀`,
`Real.iterExpTwo (k - 2) ((n : ℝ) ^ (r - 1) / (2 * Real.sqrt (r : ℝ))) ≤ (MS k n r : ℝ)`. -/
theorem moshkovitz_shapira_lower {k r : ℕ} (hk : 3 ≤ k) (hr : 2 ≤ r) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      Real.iterExpTwo (k - 2) ((n : ℝ) ^ (r - 1) / (2 * Real.sqrt (r : ℝ))) ≤ (MS k n r : ℝ) := by
  refine ⟨64 * r, fun n hn ↦ ?_⟩
  have hsqrt_pos : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hsqrt_le : Real.sqrt (r : ℝ) ≤ (r : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]; exact_mod_cast show r ≤ r ^ 2 by nlinarith
  let a : ℝ := (n : ℝ) ^ (r - 1) / (2 * Real.sqrt (r : ℝ))
  have ha32 : 32 ≤ a := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hn_pow : (n : ℝ) ≤ (n : ℝ) ^ (r - 1) := by
      simpa using pow_le_pow_right₀ h1 (by omega : 1 ≤ r - 1)
    have hn_ge : 64 * (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [le_div_iff₀ (by positivity)]; nlinarith
  obtain ⟨W₀, hW₀_sless, hW₀_card⟩ := exists_const_sum_slice r n hr (by omega : 15 ≤ n)
  have hW₀_a : (5 / 4 : ℝ) * a ≤ (W₀.card : ℝ) :=
    (show (5 / 4 : ℝ) * a = (5 / 8 : ℝ) * (n : ℝ) ^ (r - 1) / Real.sqrt (r : ℝ) by
      dsimp only [a]; ring) ▸ hW₀_card
  have htop_card : Real.iterExpTwo (k - 3) a ≤ ((midLayer W₀ (k - 3)).card : ℝ) := by
    rcases eq_or_lt_of_le (show 3 ≤ k from hk) with rfl | hk4
    · simpa [midLayer] using le_trans (by linarith : a ≤ (5 / 4 : ℝ) * a) hW₀_a
    · linarith [midLayer_card_ge_two_mul_iterExpTwo W₀ ha32 hW₀_a (k - 3) (by omega),
        (Real.iterExpTwo_nonneg (by linarith) : 0 ≤ Real.iterExpTwo (k - 3) a)]
  have htower_le : Real.iterExpTwo (k - 2) a ≤ ((2 ^ (midLayer W₀ (k - 3)).card : ℕ) : ℝ) := by
    rw [show k - 2 = (k - 3) + 1 by omega, Real.iterExpTwo_succ]
    exact (Real.rpow_le_rpow_of_exponent_le one_le_two htop_card).trans_eq
      (by rw [Real.rpow_natCast]; norm_cast)
  obtain ⟨f, hf⟩ := isSIncreasing_powerset_sort (midLayer W₀ (k - 3))
    (midLayer_sLess W₀ hW₀_sless (k - 3))
  have hlt_MS : 2 ^ (midLayer W₀ (k - 3)).card < MS k n r := by
    rw [← show (k - 3) + 3 = k by omega]
    exact lt_MS_of_isSIncreasing (by omega) (by omega : 1 ≤ n) (by omega : 1 ≤ r) hf
  exact htower_le.trans (by exact_mod_cast hlt_MS.le)

end MoshkovitzShapiraLower

end Papers.arxiv_2411_19823
