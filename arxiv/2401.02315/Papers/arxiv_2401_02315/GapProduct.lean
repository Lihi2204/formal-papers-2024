module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xandru Mifsud, "Flip colouring of graphs II", arXiv:2401.02315, https://arxiv.org/abs/2401.02315.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Algebra.BigOperators.Fin
public import Papers.arxiv_2401_02315.GraphProducts
public import Papers.arxiv_2401_02315.PackingAndCayleyUnion

/-!
# Gap Product Construction for Unbounded Flip Prefixes

Formalizes the Section 4.2 `H ⊠ (F □ K)` product engine from `arXiv:2401.02315v3`
(Lemma 4.3 `GapsProp` and Theorem 1.4 `arbitraryGapsThm_h_1`), consisting of:
1. the hypercube-slice sum-free Cayley graph `K = gapCayleyGraph k q` over $(\mathbb{Z}_2)^d$,
2. the regular bipartite 1-factorized graph `H = gapBipartiteGraph k q t` built from
   `completeBipartiteGraph (Fin ρ) (Fin ρ)` via `finSigmaFinEquiv`, and
3. the combined strong-Cartesian product construction `exists_kFlipSeq_of_gap_base`.
All declarations live inside `namespace Papers.arxiv_2401_02315`.

## Main declarations

- **Hypercube-slice sum-free Cayley graph `K`**: `gapBasisIdx`, `GapCayleyVertex`,
  `gapCayleySet`, `neg_gapCayleySet`, `zero_notMem_gapCayleySet`, `isSumFree_gapCayleySet`,
  `ncard_gapCayleySet`, `gapCayleyGraph`, `ncard_neighborSet_gapCayleyGraph`,
  `gapCayleyLabeling`, `labelDegree_gapCayleyLabeling_lt`, `labelDegree_gapCayleyLabeling_ge`,
  `closedNbhdColorCount_gapCayleyLabeling_lt`, `closedNbhdColorCount_gapCayleyLabeling_ge`.
- **1-factorized regular bipartite graph `H`**: `gapBipartiteOrder`, `bipartiteBlockColor`,
  `ncard_fiber_bipartiteBlockColor`, `card_filter_bipartiteBlockColor`, `gapBipartiteGraph`,
  `gapBipartiteLabeling`, `gapBipartiteLabelingFinK`, `ncard_neighborSet_gapBipartiteGraph`,
  `labelDegree_gapBipartiteLabeling`, `labelDegree_gapBipartiteLabeling_finK_lt`,
  `labelDegree_gapBipartiteLabeling_finK_ge`, `closedNbhdColorCount_gapBipartiteLabeling_finK_lt`,
  `closedNbhdColorCount_gapBipartiteLabeling_finK_ge`.
- **Master `H ⊠ (F □ K)` gap theorem**: `exists_kFlipSeq_of_gap_base`.

## Source correspondence

Section 4.2 (`sections/section4.tex`) of `arXiv:2401.02315v3`:
- Sum-free Cayley graph `K` and regular bipartite graph `H` in the proof of
  Lemma 4.3 (`GapsProp`, `sections/section4.tex:48`): `gapCayleyGraph`, `gapCayleyLabeling`,
  `gapBipartiteGraph`, `gapBipartiteLabelingFinK`.
- Combined `H ⊠ (F □ K)` gap amplification for Lemma 4.3 (`GapsProp`,
  `sections/section4.tex:48`) and Theorem 1.4 (`arbitraryGapsThm_h_1`,
  `sections/section1.tex:68`): `exists_kFlipSeq_of_gap_base`.

-/

public section

namespace Papers.arxiv_2401_02315

open _root_.SimpleGraph
open scoped Pointwise

/-! ### 1. Hypercube-Slice Sum-Free Cayley Graph `K` -/

section GapCayley

/-- Coordinate index type for the hypercube-slice Cayley graph `K`: pairs `(j, s)` where
`j < k - q - 1` selects colour `q + j` and `s < k - q - 1 - j` indexes the `k - q - 1 - j`
generators of colour `q + j`. -/
@[nolint defsWithUnderscore]
abbrev gapBasisIdx (k q : ℕ) : Type :=
  Σ j : Fin (k - q - 1), Fin (k - q - 1 - j.1)

/-- Vertex type of the hypercube-slice Cayley graph `K`, formed by binary vectors on
`gapBasisIdx k q`. -/
@[nolint defsWithUnderscore]
abbrev GapCayleyVertex (k q : ℕ) : Type :=
  gapBasisIdx k q → ZMod 2

private lemma sum_fin_sub_val_eq (n : ℕ) :
    (∑ j : Fin n, (n - j.1)) = (n + 1).choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub]
    rw [ih, Nat.choose_succ_succ (n + 1) 1, Nat.choose_one_right, add_comm]

private lemma card_gapBasisIdx (k q : ℕ) :
    Fintype.card (gapBasisIdx k q) = (k - q).choose 2 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin, sum_fin_sub_val_eq]
  by_cases h : k - q ≤ 1
  · have h0 : k - q - 1 = 0 := by omega
    rw [h0]
    have hch : (k - q).choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [hch]
  · have h1 : k - q - 1 + 1 = k - q := by omega
    rw [h1]

private lemma gapCayley_neg_eq_self {k q : ℕ} (x : GapCayleyVertex k q) : -x = x := by
  ext i; exact (by decide +revert : ∀ a : ZMod 2, -a = a) (x i)

private lemma gapCayley_add_self {k q : ℕ} (x : GapCayleyVertex k q) : x + x = 0 := by
  ext i; exact (by decide +revert : ∀ a : ZMod 2, a + a = 0) (x i)

private lemma zmod_two_one_ne_zero : (1 : ZMod 2) ≠ 0 := by decide

private lemma pi_single_zmod_two_injective (k q : ℕ) :
    Function.Injective (fun i : gapBasisIdx k q ↦ (Pi.single i (1 : ZMod 2) :
      GapCayleyVertex k q)) := by
  intro i₁ i₂ h
  by_contra hne
  have hev := congrFun h i₁
  dsimp only at hev
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at hev
  exact zmod_two_one_ne_zero hev

/-- Connecting set `S` of the hypercube-slice Cayley graph `K`: all standard basis vectors
`Pi.single i 1` indexed by `i : gapBasisIdx k q`. -/
@[nolint defsWithUnderscore]
def gapCayleySet (k q : ℕ) : Set (GapCayleyVertex k q) :=
  Set.range (fun i : gapBasisIdx k q ↦ Pi.single i (1 : ZMod 2))

lemma gapCayleySet_def (k q : ℕ) :
    gapCayleySet k q = Set.range (fun i : gapBasisIdx k q ↦ Pi.single i (1 : ZMod 2)) := by
  rfl

@[simp, grind =]
lemma mem_gapCayleySet_iff (k q : ℕ) (x : GapCayleyVertex k q) :
    x ∈ gapCayleySet k q ↔ ∃ i : gapBasisIdx k q, Pi.single i (1 : ZMod 2) = x := by
  exact Iff.rfl

/-- The connecting set `gapCayleySet k q` is negation-closed. -/
theorem neg_gapCayleySet (k q : ℕ) : -gapCayleySet k q = gapCayleySet k q := by
  ext x; simp only [Set.mem_neg, gapCayley_neg_eq_self]

/-- Zero is not in `gapCayleySet k q`. -/
theorem zero_notMem_gapCayleySet (k q : ℕ) : (0 : GapCayleyVertex k q) ∉ gapCayleySet k q := by
  rintro ⟨i, hi⟩
  have hev := congrFun hi i
  dsimp only at hev
  rw [Pi.single_eq_same, Pi.zero_apply] at hev
  exact zmod_two_one_ne_zero hev

/-- The connecting set `gapCayleySet k q` is sum-free. -/
theorem isSumFree_gapCayleySet (k q : ℕ) : (gapCayleySet k q).IsSumFree := by
  intro a ha b hb hab
  rcases (mem_gapCayleySet_iff k q a).mp ha with ⟨i₁, rfl⟩
  rcases (mem_gapCayleySet_iff k q b).mp hb with ⟨i₂, rfl⟩
  rcases (mem_gapCayleySet_iff k q _).mp hab with ⟨i₃, hi₃⟩
  by_cases h12 : i₁ = i₂
  · subst h12; rw [gapCayley_add_self] at hi₃
    exact zero_notMem_gapCayleySet k q ⟨i₃, hi₃⟩
  · have hev₁ := congrFun hi₃ i₁
    rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne h12, add_zero] at hev₁
    have hi₁₃ : i₁ = i₃ := by
      by_contra hne; rw [Pi.single_eq_of_ne hne] at hev₁
      exact zmod_two_one_ne_zero hev₁.symm
    have hev₂ := congrFun hi₃ i₂
    rw [Pi.add_apply, Pi.single_eq_of_ne (Ne.symm h12), Pi.single_eq_same, zero_add] at hev₂
    have hi₂₃ : i₂ = i₃ := by
      by_contra hne; rw [Pi.single_eq_of_ne hne] at hev₂
      exact zmod_two_one_ne_zero hev₂.symm
    exact h12 (hi₁₃.trans hi₂₃.symm)

/-- The cardinality of `gapCayleySet k q` is `(k - q).choose 2`. -/
theorem ncard_gapCayleySet (k q : ℕ) : (gapCayleySet k q).ncard = (k - q).choose 2 := by
  rw [gapCayleySet_def, Set.ncard_range_of_injective (pi_single_zmod_two_injective k q),
    Nat.card_eq_fintype_card, card_gapBasisIdx]

/-- The hypercube-slice sum-free Cayley graph `K = addCayley (gapCayleySet k q)`. -/
@[nolint defsWithUnderscore]
def gapCayleyGraph (k q : ℕ) : SimpleGraph (GapCayleyVertex k q) :=
  addCayley (gapCayleySet k q)

lemma gapCayleyGraph_def (k q : ℕ) :
    gapCayleyGraph k q = addCayley (gapCayleySet k q) := by
  rfl

/-- Every vertex in `gapCayleyGraph k q` has total degree `(k - q).choose 2`. -/
theorem ncard_neighborSet_gapCayleyGraph (k q : ℕ) (w : GapCayleyVertex k q) :
    ((gapCayleyGraph k q).neighborSet w).ncard = (k - q).choose 2 := by
  rw [gapCayleyGraph_def,
    ncard_neighborSet_addCayley (zero_notMem_gapCayleySet k q) (neg_gapCayleySet k q),
    ncard_gapCayleySet]

private lemma gapCayleyGraph_adj_iff {k q : ℕ} {u v : GapCayleyVertex k q} :
    (gapCayleyGraph k q).Adj u v ↔
      u ≠ v ∧ ∃ i : gapBasisIdx k q, Pi.single i (1 : ZMod 2) = -u + v := by
  rw [gapCayleyGraph_def, addCayley_adj]
  have heq : -v + u = -u + v := by
    have hneg : -(-u + v) = -v + u := by rw [neg_add_rev, neg_neg]
    rw [← hneg, gapCayley_neg_eq_self]
  simp only [heq, or_self, mem_gapCayleySet_iff]

private noncomputable def gapCayleyColorRaw (k q : ℕ)
    (u v : GapCayleyVertex k q) (h : (gapCayleyGraph k q).Adj u v) : Fin k :=
  ⟨q + (Classical.choose (gapCayleyGraph_adj_iff.mp h).2).1.1,
    by have := (Classical.choose (gapCayleyGraph_adj_iff.mp h).2).1.2; omega⟩

private lemma gapCayleyColorRaw_symm (k q : ℕ)
    (u v : GapCayleyVertex k q) (h : (gapCayleyGraph k q).Adj u v) :
    gapCayleyColorRaw k q v u h.symm = gapCayleyColorRaw k q u v h := by
  dsimp only [gapCayleyColorRaw]
  have hs₁ := Classical.choose_spec (gapCayleyGraph_adj_iff.mp h).2
  have hs₂ := Classical.choose_spec (gapCayleyGraph_adj_iff.mp h.symm).2
  have heq : -v + u = -u + v := by
    have hneg : -(-u + v) = -v + u := by rw [neg_add_rev, neg_neg]
    rw [← hneg, gapCayley_neg_eq_self]
  have hid := pi_single_zmod_two_injective k q (hs₂.trans (heq.trans hs₁.symm))
  exact Fin.ext (congrArg (fun x ↦ q + x.1.1) hid)

/-- The `Fin k`-edge-colouring of `gapCayleyGraph k q`, assigning colour `q + j` to edges
generated by standard basis vectors of index `⟨j, s⟩`. -/
@[nolint defsWithUnderscore]
noncomputable def gapCayleyLabeling (k q : ℕ) : (gapCayleyGraph k q).EdgeLabeling (Fin k) :=
  EdgeLabeling.mk (gapCayleyColorRaw k q) (gapCayleyColorRaw_symm k q)

private lemma gapCayleyLabeling_get_eq_of_eq {k q : ℕ} {u v : GapCayleyVertex k q}
    (h : (gapCayleyGraph k q).Adj u v) (i : gapBasisIdx k q)
    (hi : Pi.single i (1 : ZMod 2) = -u + v) :
    (gapCayleyLabeling k q).get u v h = ⟨q + i.1.1, by have := i.1.2; omega⟩ := by
  rw [gapCayleyLabeling, EdgeLabeling.get_mk]
  dsimp only [gapCayleyColorRaw]
  have hid := pi_single_zmod_two_injective k q
    ((Classical.choose_spec (gapCayleyGraph_adj_iff.mp h).2).trans hi.symm)
  exact Fin.ext (congrArg (fun x ↦ q + x.1.1) hid)

private lemma labelDegree_gapCayleyLabeling_eq_zero_of_ne {k q : ℕ}
    (w : GapCayleyVertex k q) {c : Fin k} (hc : ∀ i : gapBasisIdx k q, q + i.1.1 ≠ c.1) :
    labelDegree (gapCayleyLabeling k q) c w = 0 := by
  have hempty : ((gapCayleyLabeling k q).labelGraph c).neighborSet w = ∅ := by
    ext v
    simp only [mem_neighborSet, EdgeLabeling.labelGraph_adj, ← EdgeLabeling.get_eq,
      Set.mem_empty_iff_false, iff_false]
    rintro ⟨hadj, hcol⟩
    obtain ⟨i, hi⟩ := (gapCayleyGraph_adj_iff.mp hadj).2
    rw [gapCayleyLabeling_get_eq_of_eq hadj i hi] at hcol
    exact hc i (congrArg Fin.val hcol)
  rw [labelDegree_def, hempty, Set.ncard_empty]

/-- In `gapCayleyLabeling k q`, every colour `c < q` has colour degree `0`. -/
theorem labelDegree_gapCayleyLabeling_lt (k q : ℕ) (w : GapCayleyVertex k q)
    {c : Fin k} (hc : c.1 < q) :
    labelDegree (gapCayleyLabeling k q) c w = 0 :=
  labelDegree_gapCayleyLabeling_eq_zero_of_ne w fun _ h ↦ by omega

/-- In `gapCayleyLabeling k q`, every colour `c` with `q ≤ c` has colour degree `k - 1 - c`. -/
theorem labelDegree_gapCayleyLabeling_ge (k q : ℕ) (w : GapCayleyVertex k q)
    {c : Fin k} (hc : q ≤ c.1) :
    labelDegree (gapCayleyLabeling k q) c w = k - 1 - c.1 := by
  by_cases htop : c.1 = k - 1
  · rw [labelDegree_gapCayleyLabeling_eq_zero_of_ne w fun i h ↦ by have := i.1.2; omega]
    omega
  · have hlt : c.1 - q < k - q - 1 := by omega
    let j₀ : Fin (k - q - 1) := ⟨c.1 - q, hlt⟩
    let f : Fin (k - q - 1 - j₀.1) → GapCayleyVertex k q :=
      fun s ↦ w + Pi.single ⟨j₀, s⟩ (1 : ZMod 2)
    have hfinj : Function.Injective f := fun s₁ s₂ hs ↦
      Fin.ext (congrArg (fun x : gapBasisIdx k q ↦ x.2.1)
        (pi_single_zmod_two_injective k q (add_right_injective w hs)))
    have hset : ((gapCayleyLabeling k q).labelGraph c).neighborSet w = Set.range f := by
      ext v
      simp only [mem_neighborSet, EdgeLabeling.labelGraph_adj, ← EdgeLabeling.get_eq,
        Set.mem_range]
      constructor
      · rintro ⟨hadj, hcol⟩
        obtain ⟨⟨j, s⟩, hi⟩ := (gapCayleyGraph_adj_iff.mp hadj).2
        rw [gapCayleyLabeling_get_eq_of_eq hadj ⟨j, s⟩ hi] at hcol
        have hj : j = j₀ := Fin.ext (by
          have hval := congrArg Fin.val hcol
          change q + j.1 = c.1 at hval
          dsimp only [j₀]
          omega)
        subst hj
        refine ⟨s, ?_⟩
        dsimp only [f]; rw [hi, add_neg_cancel_left]
      · rintro ⟨s, rfl⟩
        have hadj : (gapCayleyGraph k q).Adj w (f s) := by
          rw [gapCayleyGraph_adj_iff]
          refine ⟨fun heq ↦ zero_notMem_gapCayleySet k q ⟨⟨j₀, s⟩, ?_⟩, ⟨j₀, s⟩, ?_⟩
          · simpa [f] using heq.symm
          · dsimp only [f]; rw [neg_add_cancel_left]
        refine ⟨hadj, ?_⟩
        rw [gapCayleyLabeling_get_eq_of_eq hadj ⟨j₀, s⟩ (by simp [f])]
        exact Fin.ext (by dsimp only [j₀]; omega)
    rw [labelDegree_def, hset, Set.ncard_range_of_injective hfinj, Nat.card_fin]
    dsimp only [j₀]; omega

/-- In `gapCayleyLabeling k q`, every colour `c < q` has closed-neighbourhood colour count
`0`. -/
theorem closedNbhdColorCount_gapCayleyLabeling_lt (k q : ℕ) (w : GapCayleyVertex k q)
    {c : Fin k} (hc : c.1 < q) :
    closedNbhdColorCount (gapCayleyLabeling k q) w c = 0 := by
  have hsum : closedNbhdColorCount (gapCayleyLabeling k q) w c =
      labelDegree (gapCayleyLabeling k q) c w :=
    closedNbhdColorCount_eq_labelDegree_of_isSumFree (gapCayleyLabeling k q)
      (isSumFree_gapCayleySet k q) (neg_gapCayleySet k q) w c
  rw [hsum, labelDegree_gapCayleyLabeling_lt k q w hc]

/-- In `gapCayleyLabeling k q`, every colour `c` with `q ≤ c` has closed-neighbourhood colour
count `k - 1 - c`. -/
theorem closedNbhdColorCount_gapCayleyLabeling_ge (k q : ℕ) (w : GapCayleyVertex k q)
    {c : Fin k} (hc : q ≤ c.1) :
    closedNbhdColorCount (gapCayleyLabeling k q) w c = k - 1 - c.1 := by
  have hsum : closedNbhdColorCount (gapCayleyLabeling k q) w c =
      labelDegree (gapCayleyLabeling k q) c w :=
    closedNbhdColorCount_eq_labelDegree_of_isSumFree (gapCayleyLabeling k q)
      (isSumFree_gapCayleySet k q) (neg_gapCayleySet k q) w c
  rw [hsum, labelDegree_gapCayleyLabeling_ge k q w hc]

end GapCayley

/-! ### 2. Regular Bipartite 1-Factorized Graph `H` -/

section GapBipartite

/-- Order parameter `ρ = (k - q) * t + (k - q).choose 2` of each part of the regular complete
bipartite graph `H = K_{ρ, ρ}`. -/
@[nolint defsWithUnderscore]
abbrev gapBipartiteOrder (k q t : ℕ) : ℕ :=
  (k - q) * t + (k - q).choose 2

/-- Sum of shifted indices `t + j` over `j : Fin m`. -/
lemma sum_fin_add_val_eq (m t : ℕ) :
    (∑ j : Fin m, (t + j.1)) = m * t + m.choose 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hch : (m + 1).choose 2 = m + m.choose 2 := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.choose_succ_succ m 1, Nat.choose_one_right]
    rw [ih, hch, add_mul, one_mul]; omega

/-- Partition of `Fin (gapBipartiteOrder k q t)` into `k - q` blocks where block `j` has size
`t + j.1`. -/
@[nolint defsWithUnderscore]
def bipartiteBlockColor (k q t : ℕ) (z : Fin (gapBipartiteOrder k q t)) : Fin (k - q) :=
  ((finSigmaFinEquiv.trans (finCongr (sum_fin_add_val_eq (k - q) t))).symm z).1

lemma bipartiteBlockColor_def (k q t : ℕ) (z : Fin (gapBipartiteOrder k q t)) :
    bipartiteBlockColor k q t z =
      ((finSigmaFinEquiv.trans (finCongr (sum_fin_add_val_eq (k - q) t))).symm z).1 := by
  rfl

/-- Each colour class `j` of `bipartiteBlockColor k q t` has cardinality `t + j.1`. -/
theorem ncard_fiber_bipartiteBlockColor (k q t : ℕ) (j : Fin (k - q)) :
    {z : Fin (gapBipartiteOrder k q t) | bipartiteBlockColor k q t z = j}.ncard = t + j.1 := by
  let e : (j : Fin (k - q)) × Fin (t + j.1) ≃ Fin (gapBipartiteOrder k q t) :=
    finSigmaFinEquiv.trans (finCongr (sum_fin_add_val_eq (k - q) t))
  let f : Fin (t + j.1) → Fin (gapBipartiteOrder k q t) := fun s ↦ e ⟨j, s⟩
  have hfinj : Function.Injective f := fun s₁ s₂ hs ↦ by cases e.injective hs; rfl
  have hset : {z : Fin (gapBipartiteOrder k q t) | bipartiteBlockColor k q t z = j} =
      Set.range f := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_range, bipartiteBlockColor_def]
    constructor
    · intro hz
      change (e.symm z).1 = j at hz
      rcases hp : e.symm z with ⟨j', s'⟩
      rw [hp] at hz; dsimp only at hz; subst hz
      refine ⟨s', ?_⟩
      change e ⟨j', s'⟩ = z; rw [← hp, e.apply_symm_apply]
    · rintro ⟨s, rfl⟩
      change (e.symm (e ⟨j, s⟩)).1 = j; rw [e.symm_apply_apply]
  rw [hset, Set.ncard_range_of_injective hfinj, Nat.card_fin]

/-- Each colour class `j` of `bipartiteBlockColor k q t` as a filtered `Finset` has cardinality
`t + j.1`. -/
theorem card_filter_bipartiteBlockColor (k q t : ℕ) (j : Fin (k - q)) :
    (Finset.univ.filter fun z : Fin (gapBipartiteOrder k q t) ↦
      bipartiteBlockColor k q t z = j).card = t + j.1 := by
  rw [← Set.ncard_coe_finset]
  simpa only [Finset.coe_filter, Finset.mem_univ, true_and] using
    ncard_fiber_bipartiteBlockColor k q t j

/-- The `ρ`-regular complete bipartite graph `H = K_{ρ, ρ}` where
`ρ = gapBipartiteOrder k q t`. -/
@[nolint defsWithUnderscore]
def gapBipartiteGraph (k q t : ℕ) :
    SimpleGraph (Fin (gapBipartiteOrder k q t) ⊕ Fin (gapBipartiteOrder k q t)) :=
  completeBipartiteGraph (Fin (gapBipartiteOrder k q t)) (Fin (gapBipartiteOrder k q t))

lemma gapBipartiteGraph_def (k q t : ℕ) :
    gapBipartiteGraph k q t =
      completeBipartiteGraph (Fin (gapBipartiteOrder k q t)) (Fin (gapBipartiteOrder k q t)) := by
  rfl

private def gapBipartiteColorRaw (k q t : ℕ)
    (u v : Fin (gapBipartiteOrder k q t) ⊕ Fin (gapBipartiteOrder k q t))
    (h : (gapBipartiteGraph k q t).Adj u v) : Fin (k - q) :=
  match u, v, h with
  | Sum.inl x, Sum.inr y, _ => bipartiteBlockColor k q t (y - x)
  | Sum.inr y, Sum.inl x, _ => bipartiteBlockColor k q t (y - x)
  | Sum.inl _, Sum.inl _, h => False.elim (by simp [gapBipartiteGraph] at h)
  | Sum.inr _, Sum.inr _, h => False.elim (by simp [gapBipartiteGraph] at h)

private lemma gapBipartiteColorRaw_symm (k q t : ℕ)
    (u v : Fin (gapBipartiteOrder k q t) ⊕ Fin (gapBipartiteOrder k q t))
    (h : (gapBipartiteGraph k q t).Adj u v) :
    gapBipartiteColorRaw k q t v u h.symm = gapBipartiteColorRaw k q t u v h := by
  rcases u with x | y <;> rcases v with x' | y'
  · simp [gapBipartiteGraph] at h
  · rfl
  · rfl
  · simp [gapBipartiteGraph] at h

/-- 1-factorized `Fin (k - q)`-edge-colouring of `gapBipartiteGraph k q t`, colouring the edge
`{inl x, inr y}` by `bipartiteBlockColor k q t (y - x)`. -/
@[nolint defsWithUnderscore]
def gapBipartiteLabeling (k q t : ℕ) :
    (gapBipartiteGraph k q t).EdgeLabeling (Fin (k - q)) :=
  EdgeLabeling.mk (gapBipartiteColorRaw k q t) (gapBipartiteColorRaw_symm k q t)

@[simp]
lemma gapBipartiteLabeling_get_inl_inr (k q t : ℕ)
    (x y : Fin (gapBipartiteOrder k q t))
    (h : (gapBipartiteGraph k q t).Adj (Sum.inl x) (Sum.inr y)) :
    (gapBipartiteLabeling k q t).get (Sum.inl x) (Sum.inr y) h =
      bipartiteBlockColor k q t (y - x) := by
  rw [gapBipartiteLabeling, EdgeLabeling.get_mk]; rfl

@[simp]
lemma gapBipartiteLabeling_get_inr_inl (k q t : ℕ)
    (y x : Fin (gapBipartiteOrder k q t))
    (h : (gapBipartiteGraph k q t).Adj (Sum.inr y) (Sum.inl x)) :
    (gapBipartiteLabeling k q t).get (Sum.inr y) (Sum.inl x) h =
      bipartiteBlockColor k q t (y - x) := by
  rw [gapBipartiteLabeling, EdgeLabeling.get_mk]; rfl

private def gapBipartiteColorMap (k q : ℕ) : Fin (k - q) → Fin k :=
  fun j ↦ ⟨q + j.1, by have := j.2; omega⟩

private lemma gapBipartiteColorMap_injective (k q : ℕ) :
    Function.Injective (gapBipartiteColorMap k q) := fun _ _ h ↦
  Fin.ext (by have := congrArg Fin.val h; dsimp [gapBipartiteColorMap] at this; omega)

/-- Lifting of `gapBipartiteLabeling k q t` into `Fin k` sending colour `j` to `q + j`. -/
@[nolint defsWithUnderscore]
def gapBipartiteLabelingFinK (k q t : ℕ) :
    (gapBipartiteGraph k q t).EdgeLabeling (Fin k) :=
  (gapBipartiteLabeling k q t).compRight (gapBipartiteColorMap k q)

/-- Every vertex in `gapBipartiteGraph k q t` has total degree `gapBipartiteOrder k q t`. -/
theorem ncard_neighborSet_gapBipartiteGraph (k q t : ℕ)
    (u : Fin (gapBipartiteOrder k q t) ⊕ Fin (gapBipartiteOrder k q t)) :
    ((gapBipartiteGraph k q t).neighborSet u).ncard = gapBipartiteOrder k q t := by
  rcases u with x | y
  · have hset : (gapBipartiteGraph k q t).neighborSet (Sum.inl x) =
        Set.range (Sum.inr : Fin (gapBipartiteOrder k q t) →
          Fin (gapBipartiteOrder k q t) ⊕ Fin (gapBipartiteOrder k q t)) := by
      ext w; cases w <;> simp [gapBipartiteGraph]
    rw [hset, Set.ncard_range_of_injective Sum.inr_injective, Nat.card_fin]
  · have hset : (gapBipartiteGraph k q t).neighborSet (Sum.inr y) =
        Set.range (Sum.inl : Fin (gapBipartiteOrder k q t) →
          Fin (gapBipartiteOrder k q t) ⊕ Fin (gapBipartiteOrder k q t)) := by
      ext w; cases w <;> simp [gapBipartiteGraph]
    rw [hset, Set.ncard_range_of_injective Sum.inl_injective, Nat.card_fin]

/-- In `gapBipartiteLabeling k q t`, every vertex has colour-`j` degree `t + j.1`. -/
theorem labelDegree_gapBipartiteLabeling (k q t : ℕ) (j : Fin (k - q))
    (u : Fin (gapBipartiteOrder k q t) ⊕ Fin (gapBipartiteOrder k q t)) :
    labelDegree (gapBipartiteLabeling k q t) j u = t + j.1 := by
  let S : Set (Fin (gapBipartiteOrder k q t)) := {z | bipartiteBlockColor k q t z = j}
  rcases u with x | y
  · have : NeZero (gapBipartiteOrder k q t) := ⟨Nat.ne_of_gt x.pos⟩
    let f : Fin (gapBipartiteOrder k q t) →
        Fin (gapBipartiteOrder k q t) ⊕ Fin (gapBipartiteOrder k q t) :=
      fun z ↦ Sum.inr (x + z)
    have hfinj : Function.Injective f := fun _ _ h ↦ add_right_injective x (Sum.inr.inj h)
    have hset : ((gapBipartiteLabeling k q t).labelGraph j).neighborSet (Sum.inl x) = f '' S := by
      ext v
      simp only [mem_neighborSet, EdgeLabeling.labelGraph_adj, ← EdgeLabeling.get_eq,
        Set.mem_image, Set.mem_ofPred_eq, S, f]
      constructor
      · rintro ⟨hadj, hcol⟩
        cases v with
        | inl _ => simp [gapBipartiteGraph] at hadj
        | inr y =>
          rw [gapBipartiteLabeling_get_inl_inr] at hcol
          exact ⟨y - x, hcol, congrArg Sum.inr (add_sub_cancel x y)⟩
      · rintro ⟨z, hz, rfl⟩
        have hadj : (gapBipartiteGraph k q t).Adj (Sum.inl x) (Sum.inr (x + z)) := by
          simp [gapBipartiteGraph]
        refine ⟨hadj, ?_⟩
        rw [gapBipartiteLabeling_get_inl_inr, add_sub_cancel_left]; exact hz
    rw [labelDegree_def, hset, Set.ncard_image_of_injective S hfinj,
      ncard_fiber_bipartiteBlockColor]
  · have : NeZero (gapBipartiteOrder k q t) := ⟨Nat.ne_of_gt y.pos⟩
    let g : Fin (gapBipartiteOrder k q t) →
        Fin (gapBipartiteOrder k q t) ⊕ Fin (gapBipartiteOrder k q t) :=
      fun z ↦ Sum.inl (y - z)
    have hginj : Function.Injective g := fun _ _ h ↦ sub_right_injective (Sum.inl.inj h)
    have hset : ((gapBipartiteLabeling k q t).labelGraph j).neighborSet (Sum.inr y) = g '' S := by
      ext v
      simp only [mem_neighborSet, EdgeLabeling.labelGraph_adj, ← EdgeLabeling.get_eq,
        Set.mem_image, Set.mem_ofPred_eq, S, g]
      constructor
      · rintro ⟨hadj, hcol⟩
        cases v with
        | inl x =>
          rw [gapBipartiteLabeling_get_inr_inl] at hcol
          exact ⟨y - x, hcol, congrArg Sum.inl (sub_sub_cancel y x)⟩
        | inr _ => simp [gapBipartiteGraph] at hadj
      · rintro ⟨z, hz, rfl⟩
        have hadj : (gapBipartiteGraph k q t).Adj (Sum.inr y) (Sum.inl (y - z)) := by
          simp [gapBipartiteGraph]
        refine ⟨hadj, ?_⟩
        rw [gapBipartiteLabeling_get_inr_inl, sub_sub_cancel]; exact hz
    rw [labelDegree_def, hset, Set.ncard_image_of_injective S hginj,
      ncard_fiber_bipartiteBlockColor]

/-- In `gapBipartiteLabelingFinK k q t`, every colour `c < q` has colour degree `0`. -/
theorem labelDegree_gapBipartiteLabeling_finK_lt (k q t : ℕ)
    (u : Fin (gapBipartiteOrder k q t) ⊕ Fin (gapBipartiteOrder k q t))
    {c : Fin k} (hc : c.1 < q) :
    labelDegree (gapBipartiteLabelingFinK k q t) c u = 0 := by
  refine labelDegree_compRight_of_notMem_range (gapBipartiteLabeling k q t) ?_ u
  rintro ⟨j, hj⟩; have := congrArg Fin.val hj; dsimp [gapBipartiteColorMap] at this; omega

/-- In `gapBipartiteLabelingFinK k q t`, every colour `c` with `q ≤ c` has colour degree
`t + (c - q)`. -/
theorem labelDegree_gapBipartiteLabeling_finK_ge (k q t : ℕ)
    (u : Fin (gapBipartiteOrder k q t) ⊕ Fin (gapBipartiteOrder k q t))
    {c : Fin k} (hc : q ≤ c.1) :
    labelDegree (gapBipartiteLabelingFinK k q t) c u = t + (c.1 - q) := by
  let j : Fin (k - q) := ⟨c.1 - q, by omega⟩
  have hj : gapBipartiteColorMap k q j = c := Fin.ext (by simp [gapBipartiteColorMap, j]; omega)
  have h1 := labelDegree_compRight_injective (gapBipartiteLabeling k q t)
    (gapBipartiteColorMap_injective k q) j u
  rw [gapBipartiteLabelingFinK]; rw [hj] at h1
  rw [h1, labelDegree_gapBipartiteLabeling]

/-- In `gapBipartiteLabelingFinK k q t`, every colour `c < q` has closed-neighbourhood colour
count `0`. -/
theorem closedNbhdColorCount_gapBipartiteLabeling_finK_lt (k q t : ℕ)
    (u : Fin (gapBipartiteOrder k q t) ⊕ Fin (gapBipartiteOrder k q t))
    {c : Fin k} (hc : c.1 < q) :
    closedNbhdColorCount (gapBipartiteLabelingFinK k q t) u c = 0 := by
  have hopen : openNbhdColorCount (gapBipartiteLabelingFinK k q t) u c = 0 :=
    openNbhdColorCount_completeBipartiteGraph (gapBipartiteLabelingFinK k q t) u c
  rw [closedNbhdColorCount_eq_labelDegree_add_openNbhdColorCount,
    labelDegree_gapBipartiteLabeling_finK_lt k q t u hc, hopen]

/-- In `gapBipartiteLabelingFinK k q t`, every colour `c` with `q ≤ c` has closed-neighbourhood
colour count `t + (c - q)`. -/
theorem closedNbhdColorCount_gapBipartiteLabeling_finK_ge (k q t : ℕ)
    (u : Fin (gapBipartiteOrder k q t) ⊕ Fin (gapBipartiteOrder k q t))
    {c : Fin k} (hc : q ≤ c.1) :
    closedNbhdColorCount (gapBipartiteLabelingFinK k q t) u c = t + (c.1 - q) := by
  have hopen : openNbhdColorCount (gapBipartiteLabelingFinK k q t) u c = 0 :=
    openNbhdColorCount_completeBipartiteGraph (gapBipartiteLabelingFinK k q t) u c
  rw [closedNbhdColorCount_eq_labelDegree_add_openNbhdColorCount,
    labelDegree_gapBipartiteLabeling_finK_ge k q t u hc, hopen, add_zero]

end GapBipartite

/-! ### 3. Combined `H ⊠ (F □ K)` Gap Construction -/

section GapProduct

private lemma sum_fin_sub_one_val_eq (m : ℕ) :
    (∑ j : Fin m, (m - 1 - j.1)) = m.choose 2 := by
  cases m with
  | zero => simp
  | succ m =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, add_zero]
    exact sum_fin_sub_val_eq m

private lemma sum_fin_split_choose {k q : ℕ} (hqk : q ≤ k) (f : Fin k → ℕ) (g : Fin q → ℕ)
    (h1 : ∀ c : Fin k, (hc : c.1 < q) → f c = g ⟨c.1, hc⟩)
    (h2 : ∀ c : Fin k, q ≤ c.1 → f c = k - 1 - c.1) :
    (∑ c : Fin k, f c) = (∑ i : Fin q, g i) + (k - q).choose 2 := by
  let e : Fin q ⊕ Fin (k - q) ≃ Fin k :=
    finSumFinEquiv.trans (finCongr (by omega : q + (k - q) = k))
  rw [← Fintype.sum_equiv e (fun x ↦ f (e x)) f (fun _ ↦ rfl), Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hev : (e (Sum.inl i)).1 = i.1 := by simp [e]
    have hlt : (e (Sum.inl i)).1 < q := by omega
    rw [h1 _ hlt]
    exact congrArg g (Fin.ext hev)
  · have heq : (∑ j : Fin (k - q), f (e (Sum.inr j))) =
        ∑ j : Fin (k - q), (k - q - 1 - j.1) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hev : (e (Sum.inr j)).1 = q + j.1 := by simp [e]
      have hge : q ≤ (e (Sum.inr j)).1 := by omega
      rw [h2 _ hge, hev]
      omega
    rw [heq, sum_fin_sub_one_val_eq]

/-- Master `H ⊠ (F □ K)` gap amplification construction: given a regular `q`-flip base graph
`F` with constant closed-neighbourhood colour counts `D` satisfying
`1 + (∑ a_i + (k - q).choose 2) + 2 * (∑ D_i + (k - q).choose 2) <`
`(D_{q-1} - (k - q - 1)) * (k - q)`, for every `N : ℕ` there exists a `k`-flip sequence
extending `a` with `N < a'_{k-1}`. -/
theorem exists_kFlipSeq_of_gap_base {V_F : Type*} [Finite V_F] [Nonempty V_F]
    {F : SimpleGraph V_F} {k q : ℕ} (hq1 : 1 ≤ q) (hqk : q + 2 ≤ k)
    (C_F : F.EdgeLabeling (Fin q)) (a D : Fin q → ℕ)
    (hStrictMono : StrictMono a)
    (hPos : ∀ j, 0 < a j)
    (hDeg : ∀ j v, labelDegree C_F j v = a j)
    (hClosed : ∀ v j, closedNbhdColorCount C_F v j = D j)
    (hStrictAnti : StrictAnti D)
    (hGap : 1 + (∑ i, a i + (k - q).choose 2) + 2 * (∑ i, D i + (k - q).choose 2) <
      (D ⟨q - 1, by omega⟩ - (k - q - 1)) * (k - q))
    (N : ℕ) :
    ∃ a' : Fin k → ℕ, IsFlipSeq a' ∧
      (∀ j : Fin q, a' ⟨j.1, by omega⟩ = a j) ∧
      N < a' ⟨k - 1, by omega⟩ := by
  classical
  let ιF : Fin q → Fin k := Fin.castLE (by omega : q ≤ k)
  have hιF_inj : Function.Injective ιF := Fin.castLE_injective _
  let C_F_k : F.EdgeLabeling (Fin k) := C_F.compRight ιF
  have hnotMem : ∀ {c : Fin k}, q ≤ c.1 → c ∉ Set.range ιF := by
    rintro c hc ⟨j, hj⟩
    have := congrArg Fin.val hj; dsimp [ιF] at this; omega
  have hCF_deg_lt : ∀ (v : V_F) {c : Fin k} (hc : c.1 < q),
      labelDegree C_F_k c v = a ⟨c.1, hc⟩ := fun v c hc ↦ by
    have h1 := labelDegree_compRight_injective C_F hιF_inj ⟨c.1, hc⟩ v
    rw [show ιF ⟨c.1, hc⟩ = c from Fin.ext rfl, hDeg] at h1; exact h1
  have hCF_closed_lt : ∀ (v : V_F) {c : Fin k} (hc : c.1 < q),
      closedNbhdColorCount C_F_k v c = D ⟨c.1, hc⟩ := fun v c hc ↦ by
    have h1 := closedNbhdColorCount_compRight_injective C_F hιF_inj v ⟨c.1, hc⟩
    rw [show ιF ⟨c.1, hc⟩ = c from Fin.ext rfl, hClosed] at h1; exact h1
  let K := gapCayleyGraph k q
  let C_K : K.EdgeLabeling (Fin k) := gapCayleyLabeling k q
  let FK := F □ K
  let C_FK : FK.EdgeLabeling (Fin k) := boxProdLabeling C_F_k C_K
  have hFK_deg : ∀ (w : V_F × GapCayleyVertex k q) (c : Fin k),
      labelDegree C_FK c w = if h : c.1 < q then a ⟨c.1, h⟩ else k - 1 - c.1 := by
    rintro ⟨v, x⟩ c; rw [labelDegree_boxProdLabeling]
    split_ifs with h
    · rw [hCF_deg_lt v h, labelDegree_gapCayleyLabeling_lt k q x h, add_zero]
    · have hc : q ≤ c.1 := Nat.le_of_not_lt h
      rw [labelDegree_compRight_of_notMem_range C_F (hnotMem hc) v,
        labelDegree_gapCayleyLabeling_ge k q x hc, zero_add]
  have hFK_closed : ∀ (w : V_F × GapCayleyVertex k q) (c : Fin k),
      closedNbhdColorCount C_FK w c = if h : c.1 < q then D ⟨c.1, h⟩ else k - 1 - c.1 := by
    rintro ⟨v, x⟩ c; rw [closedNbhdColorCount_boxProdLabeling]
    split_ifs with h
    · rw [hCF_closed_lt v h, closedNbhdColorCount_gapCayleyLabeling_lt k q x h, add_zero]
    · have hc : q ≤ c.1 := Nat.le_of_not_lt h
      rw [closedNbhdColorCount_compRight_of_notMem_range C_F (hnotMem hc) v,
        closedNbhdColorCount_gapCayleyLabeling_ge k q x hc, zero_add]
  let μ : ℕ := ∑ i : Fin q, a i + (k - q).choose 2
  let S_D : ℕ := ∑ i : Fin q, D i + (k - q).choose 2
  have hμ_pos : 0 < μ := by
    have ha0 : 0 < a ⟨0, by omega⟩ := hPos ⟨0, by omega⟩
    have hle : a ⟨0, by omega⟩ ≤ ∑ i : Fin q, a i :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
    omega
  have hFK_sum_deg : ∀ w : V_F × GapCayleyVertex k q, (FK.neighborSet w).ncard = μ := fun w ↦ by
    rw [← sum_labelDegree_eq_degree C_FK w]
    exact sum_fin_split_choose (by omega) (fun c ↦ labelDegree C_FK c w) a
      (fun c hc ↦ by rw [hFK_deg w c, dite_eq_left hc])
      (fun c hc ↦ by rw [hFK_deg w c, dite_eq_right (Nat.not_lt_of_ge hc)])
  have hFK_sum_closed : ∀ w : V_F × GapCayleyVertex k q,
      (∑ c : Fin k, closedNbhdColorCount C_FK w c) = S_D := fun w ↦
    sum_fin_split_choose (by omega) (fun c ↦ closedNbhdColorCount C_FK w c) D
      (fun c hc ↦ by rw [hFK_closed w c, dite_eq_left hc])
      (fun c hc ↦ by rw [hFK_closed w c, dite_eq_right (Nat.not_lt_of_ge hc)])
  let M : ℕ := 1 + μ + 2 * S_D
  let t : ℕ := max M (N + 1)
  have hM_le_t : M ≤ t := le_max_left M (N + 1)
  have hN_lt_t : N < t := lt_of_lt_of_le (Nat.lt_succ_self N) (le_max_right M (N + 1))
  have ht_pos : 1 ≤ t := by omega
  let ρ : ℕ := gapBipartiteOrder k q t
  have hch_pos : 1 ≤ (k - q).choose 2 := Nat.choose_pos (by omega : 2 ≤ k - q)
  have hkq_mul_t : 2 * t ≤ (k - q) * t := Nat.mul_le_mul_right t (by omega)
  have hM_lt_ρ : M < ρ + 1 := by
    change M < (k - q) * t + (k - q).choose 2 + 1
    omega
  have hρ_pos : 0 < ρ := by omega
  let H := gapBipartiteGraph k q t
  let C_H : H.EdgeLabeling (Fin k) := gapBipartiteLabelingFinK k q t
  let G := H ⊠ FK
  let C_G : G.EdgeLabeling (Fin k) := strongProdLabeling C_H C_FK
  let a' : Fin k → ℕ :=
    fun c ↦ if h : c.1 < q then a ⟨c.1, h⟩ else (k - 1 - c.1) + (t + (c.1 - q)) * (1 + μ)
  have ha'_mono : StrictMono a' := by
    intro c₁ c₂ hlt
    have hc12 : c₁.1 < c₂.1 := hlt
    dsimp only [a']
    by_cases h2 : c₂.1 < q
    · have h1 : c₁.1 < q := by omega
      rw [dite_eq_left h1, dite_eq_left h2]
      exact hStrictMono hlt
    · by_cases h1 : c₁.1 < q
      · rw [dite_eq_left h1, dite_eq_right h2]
        have hle1 : a ⟨c₁.1, h1⟩ ≤ μ :=
          le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _))
            (Nat.le_add_right _ _)
        have hle2 : 1 + μ ≤ (t + (c₂.1 - q)) * (1 + μ) :=
          Nat.le_mul_of_pos_left (1 + μ) (by omega)
        omega
      · rw [dite_eq_right h1, dite_eq_right h2]
        have hle_diff : 1 ≤ c₂.1 - c₁.1 := by omega
        have hk1 : k - 1 - c₁.1 = (k - 1 - c₂.1) + (c₂.1 - c₁.1) := by omega
        have hmul : (t + (c₂.1 - q)) * (1 + μ) =
            (t + (c₁.1 - q)) * (1 + μ) + (c₂.1 - c₁.1) * (1 + μ) := by
          have hadd : t + (c₂.1 - q) = (t + (c₁.1 - q)) + (c₂.1 - c₁.1) := by omega
          rw [hadd, add_mul]
        rw [hk1, hmul]
        have hpos_mul : 1 ≤ (c₂.1 - c₁.1) * μ := Nat.mul_pos hle_diff hμ_pos
        nlinarith
  have ha'_pos : ∀ c, 0 < a' c := fun c ↦ by
    dsimp only [a']
    by_cases h : c.1 < q
    · rw [dite_eq_left h]; exact hPos _
    · rw [dite_eq_right h]
      have hle : 1 + μ ≤ (t + (c.1 - q)) * (1 + μ) :=
        Nat.le_mul_of_pos_left (1 + μ) (by omega)
      omega
  have hG_deg : ∀ c p, labelDegree C_G c p = a' c := by
    rintro c ⟨u, w⟩
    rw [labelDegree_strongProdLabeling, hFK_sum_deg w, hFK_deg w c]
    dsimp only [a']
    by_cases h : c.1 < q
    · rw [dite_eq_left h, dite_eq_left h, labelDegree_gapBipartiteLabeling_finK_lt k q t u h,
        zero_mul, add_zero]
    · have hc : q ≤ c.1 := Nat.le_of_not_lt h
      rw [dite_eq_right h, dite_eq_right h, labelDegree_gapBipartiteLabeling_finK_ge k q t u hc]
  have hG_closed_eq : ∀ u w (c : Fin k),
      closedNbhdColorCount C_G (u, w) c =
        if h : c.1 < q then D ⟨c.1, h⟩ * (ρ + 1)
        else (k - 1 - c.1) * (ρ + 1) + (t + (c.1 - q)) * M := by
    intro u w c
    rw [closedNbhdColorCount_strongProdLabeling, ncard_neighborSet_gapBipartiteGraph,
      hFK_sum_deg w, hFK_sum_closed w, hFK_closed w c]
    split_ifs with h
    · rw [closedNbhdColorCount_gapBipartiteLabeling_finK_lt k q t u h, zero_mul, add_zero]; ring
    · have hc : q ≤ c.1 := Nat.le_of_not_lt h
      rw [closedNbhdColorCount_gapBipartiteLabeling_finK_ge k q t u hc]
      dsimp only [M]; ring
  have hG_anti : ∀ p, StrictAnti (fun c ↦ closedNbhdColorCount C_G p c) := by
    rintro ⟨u, w⟩ c₁ c₂ hlt
    have hc12 : c₁.1 < c₂.1 := hlt
    dsimp only; rw [hG_closed_eq u w c₁, hG_closed_eq u w c₂]
    by_cases h2 : c₂.1 < q
    · have h1 : c₁.1 < q := by omega
      rw [dite_eq_left h1, dite_eq_left h2]
      exact Nat.mul_lt_mul_of_pos_right (hStrictAnti hlt) (by omega)
    · by_cases h1 : c₁.1 < q
      · rw [dite_eq_left h1, dite_eq_right h2]
        have hD_le : D ⟨q - 1, by omega⟩ ≤ D ⟨c₁.1, h1⟩ :=
          hStrictAnti.antitone (by change c₁.1 ≤ q - 1; omega)
        have hD_mul_le : D ⟨q - 1, by omega⟩ * (ρ + 1) ≤ D ⟨c₁.1, h1⟩ * (ρ + 1) :=
          Nat.mul_le_mul_right (ρ + 1) hD_le
        have hM_pos : 0 < M := by omega
        have hgap_pos : 0 < (D ⟨q - 1, by omega⟩ - (k - q - 1)) * (k - q) :=
          lt_trans hM_pos hGap
        have hkD : k - q - 1 < D ⟨q - 1, by omega⟩ := by
          by_contra hle
          have hsub0 : D ⟨q - 1, by omega⟩ - (k - q - 1) = 0 := Nat.sub_eq_zero_of_le (by omega)
          rw [hsub0, zero_mul] at hgap_pos
          exact Nat.lt_irrefl 0 hgap_pos
        have hd : k - q - 1 = (k - 1 - c₂.1) + (c₂.1 - q) := by omega
        have htail_le : (k - 1 - c₂.1) * (ρ + 1) + (t + (c₂.1 - q)) * M ≤
            (k - q - 1) * (ρ + 1) + t * M := by
          have hdm := Nat.mul_le_mul_left (c₂.1 - q) hM_lt_ρ.le
          rw [hd, add_mul, add_mul]; omega
        have htM_lt : t * M < (D ⟨q - 1, by omega⟩ - (k - q - 1)) * (ρ + 1) := by
          have h1' := Nat.mul_lt_mul_of_pos_left hGap ht_pos
          have h2' : t * ((D ⟨q - 1, by omega⟩ - (k - q - 1)) * (k - q)) =
              (D ⟨q - 1, by omega⟩ - (k - q - 1)) * ((k - q) * t) := by ring
          have h3' : (D ⟨q - 1, by omega⟩ - (k - q - 1)) * ((k - q) * t) ≤
              (D ⟨q - 1, by omega⟩ - (k - q - 1)) * (ρ + 1) := by
            refine Nat.mul_le_mul_left _ ?_
            change (k - q) * t ≤ (k - q) * t + (k - q).choose 2 + 1; omega
          exact lt_of_lt_of_le (h2' ▸ h1') h3'
        have hsum_eq :
            (k - q - 1) * (ρ + 1) + (D ⟨q - 1, by omega⟩ - (k - q - 1)) * (ρ + 1) =
              D ⟨q - 1, by omega⟩ * (ρ + 1) := by
          rw [← add_mul, Nat.add_sub_of_le hkD.le]
        omega
      · rw [dite_eq_right h1, dite_eq_right h2]
        have hle_d : 1 ≤ c₂.1 - c₁.1 := by omega
        have hk1 : (k - 1 - c₁.1) * (ρ + 1) =
            (k - 1 - c₂.1) * (ρ + 1) + (c₂.1 - c₁.1) * (ρ + 1) := by
          rw [show k - 1 - c₁.1 = (k - 1 - c₂.1) + (c₂.1 - c₁.1) by omega, add_mul]
        have hcq : (t + (c₂.1 - q)) * M = (t + (c₁.1 - q)) * M + (c₂.1 - c₁.1) * M := by
          rw [show t + (c₂.1 - q) = (t + (c₁.1 - q)) + (c₂.1 - c₁.1) by omega, add_mul]
        rw [hk1, hcq]
        have hlt_d := Nat.mul_lt_mul_of_pos_left hM_lt_ρ hle_d
        omega
  have hneG : Nonempty ((Fin ρ ⊕ Fin ρ) × (V_F × GapCayleyVertex k q)) :=
    ⟨(Sum.inl ⟨0, hρ_pos⟩, Classical.arbitrary V_F, 0)⟩
  have hFlipG : IsFlipGraph G a' :=
    (isFlipGraph_iff G a').mpr ⟨by omega, ha'_mono, ha'_pos, inferInstance, hneG,
      ⟨C_G, (isFlipColoring_iff C_G a').mpr ⟨hG_deg, hG_anti⟩⟩⟩
  refine ⟨a', IsFlipSeq.of_isFlipGraph hFlipG, ?_, ?_⟩
  · intro j; dsimp only [a']; rw [dite_eq_left j.2]
  · have hnot : ¬ (k - 1 < q) := by omega
    dsimp only [a']; rw [dite_eq_right hnot]
    have hle := Nat.le_mul_of_pos_right (t + (k - 1 - q)) (by omega : 0 < 1 + μ)
    omega

end GapProduct

end Papers.arxiv_2401_02315
