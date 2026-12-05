module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiamiao Zhao, Mei Lu, "Generalized Tur\'an
   problems for a matching and long cycles", arXiv:2412.18853, https://arxiv.org/abs/2412.18853.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_18853.Defs
public import Papers.arxiv_2412_18853.StarConstructions
public import Papers.arxiv_2412_18853.DuanMatchingBound
public import Papers.arxiv_2412_18853.SmallCases
public import Papers.arxiv_2412_18853.BlockStructure

import PaperLib.Combinatorics.ExtremalGraphTheory.LuoCliqueCircumference
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Even-Cycle Generalized Turán Theorems (Theorem 1.9, Claim 4.1, and Theorem 1.10)

Formalizes Section 4 of Xiamiao Zhao and Mei Lu, *Generalized Turán problems for a matching and
long cycles* (`arXiv:2412.18853`):
1. Empty index-set boundary lemmas (`T1_eq_empty_of_lt`, `T2_eq_empty_of_lt`).
2. Theorem 1.9 (`exists_genTuranNum_even_eq`) and its `s = k - 1` companion
   (`exists_genTuranNum_even_eq_of_s_eq_pred`).
3. Claim 4.1 (`claim_4_1_uniform_blocks`): uniform `(2k - 1)`-vertex non-main blocks for `r = 2`.
4. Theorem 1.10 (`exists_genTuranNum_even_two`): exact edge count and extremal star constructions
   `st1Graph` / `st2Graph` for all `k ≥ 2` and `s ≥ k - 1`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2412_18853

open SimpleGraph Finset

/-! ### Section 1: Empty Index-Set Boundary Lemmas -/

/-- The index set `T1 k s` is empty whenever `k ≥ 3` and `s < k`. -/
theorem T1_eq_empty_of_lt {k s : ℕ} (hk : 3 ≤ k) (hs : s < k) : T1 k s = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun ⟨_, _, _⟩ hp ↦ by
    have := (mem_T1_iff hk).mp hp; omega

/-- The index set `T2 k s` is empty whenever `k ≥ 3` and `s < k - 1`. -/
theorem T2_eq_empty_of_lt {k s : ℕ} (hk : 3 ≤ k) (hs : s < k - 1) : T2 k s = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun ⟨_, _, _⟩ hp ↦ by
    have := (mem_T2_iff hk).mp hp; omega

/-! ### Section 2: Lower-Bound Constructions and Counting Identities -/

private lemma card_coe_finset {V : Type*} (S : Finset V) [Fintype (S : Set V)] :
    Fintype.card (S : Set V) = S.card := Fintype.card_coe S

private lemma pascal_even_split {k r : ℕ} (hk : 2 ≤ k) (hr2 : 2 ≤ r) :
    k.choose r + (k - 1).choose (r - 1) + (k - 1).choose (r - 2) = (k + 1).choose r := by
  have h1 := Nat.choose_succ_succ k (r - 1)
  have h2 := Nat.choose_succ_succ (k - 1) (r - 2)
  simp only [Nat.succ_eq_add_one] at h1 h2
  rw [show r - 1 + 1 = r by omega] at h1
  rw [show k - 1 + 1 = k by omega, show r - 2 + 1 = r - 1 by omega] at h2
  omega

private lemma extremalCliqueCount_odd_int {m k r : ℕ} (hk : 2 ≤ k) (hr2 : 2 ≤ r) (hm : k + 1 ≤ m) :
    (extremalCliqueCount m (2 * k - 1) (k - 1) r : ℤ) =
      ((k + 1).choose r : ℤ) - ((k - 1).choose (r - 2) : ℤ) +
        ((m - (k + 1) : ℕ) : ℤ) * ((k - 1).choose (r - 1) : ℤ) := by
  rw [SimpleGraph.extremalCliqueCount_def, show 2 * k - 1 - (k - 1) = k by omega]
  have hpasz : (k.choose r : ℤ) + ((k - 1).choose (r - 1) : ℤ) + ((k - 1).choose (r - 2) : ℤ) =
      ((k + 1).choose r : ℤ) := by exact_mod_cast pascal_even_split hk hr2
  rw [show m - k = (m - (k + 1)) + 1 by omega, Nat.add_mul, one_mul]
  push_cast; linarith

private def evenBlockSizes (k x y z : ℕ) : Fin (x + y + 1) → ℕ :=
  fun i ↦ if i.1 < x then 2 * k - 1 else if i.1 < x + y then 2 * k - 2 else z

private lemma sum_evenBlockSizes (k x y z : ℕ) (f : ℕ → ℕ) :
    ∑ i : Fin (x + y + 1), f (evenBlockSizes k x y z i) =
      x * f (2 * k - 1) + y * f (2 * k - 2) + f z := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_add]
  have h1 : ∀ i : Fin x, evenBlockSizes k x y z (Fin.castAdd y i).castSucc = 2 * k - 1 := fun i ↦ by
    simp [evenBlockSizes, i.2]
  have h2 : ∀ i : Fin y, evenBlockSizes k x y z (Fin.natAdd x i).castSucc = 2 * k - 2 := fun i ↦ by
    have hlt : ¬ x + i.1 < x := by omega
    have hlt2 : x + i.1 < x + y := by omega
    simp [evenBlockSizes, hlt, hlt2]
  have h3 : evenBlockSizes k x y z (Fin.last (x + y)) = z := by
    have h1' : ¬ x + y < x := by omega
    simp [evenBlockSizes, h1']
  simp only [h1, h2, h3, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

private lemma lower_bound_starSplit {k r s a x y z n : ℕ} (hk : 3 ≤ k) (hr2 : 2 ≤ r)
    (ha1 : 2 * k - 1 ≤ a) (ha2 : a ≤ 2 * k) (hz1 : 1 ≤ z) (hz2 : z ≤ 2 * k - 1)
    (hm_le : (k - 1) * x + (k - 2) * y + (z - 1) / 2 + a / 2 ≤ s)
    (hn : k + 1 + x * (2 * k - 2) + y * (2 * k - 3) + (z - 1) ≤ n) :
    (extremalCliqueCount (n - (x * (2 * k - 2) + y * (2 * k - 3) + (z - 1))) a (k - 1) r +
      (x * (2 * k - 1).choose r + y * (2 * k - 2).choose r + z.choose r)) ≤
      genTuranNum n r (2 * k) s := by
  set extra := x * (2 * k - 2) + y * (2 * k - 3) + (z - 1)
  set m := n - extra
  have hb_bounds : ∀ i, 1 ≤ evenBlockSizes k x y z i ∧ evenBlockSizes k x y z i ≤ 2 * k - 1 :=
    fun i ↦ by dsimp only [evenBlockSizes]; split_ifs <;> omega
  have hcyc : (starSplitCliqueGraph m a (k - 1) (evenBlockSizes k x y z)).IsLongCycleFree (2 * k) :=
    isLongCycleFree_starSplitCliqueGraph (by omega) (by omega) ha2 hb_bounds
  have hmatch : (starSplitCliqueGraph m a (k - 1) (evenBlockSizes k x y z)).matchingNumber ≤ s := by
    have hle := matchingNumber_starSplitCliqueGraph_le (m := m) (a := a) (a₀ := k - 1)
      (b := evenBlockSizes k x y z) (by omega) (by omega) (by omega)
    have hsum := sum_evenBlockSizes k x y z (fun t ↦ (t - 1) / 2)
    rw [show (2 * k - 1 - 1) / 2 = k - 1 by omega,
      show (2 * k - 2 - 1) / 2 = k - 2 by omega] at hsum
    have hx : x * (k - 1) = (k - 1) * x := mul_comm _ _
    have hy : y * (k - 2) = (k - 2) * y := mul_comm _ _
    rw [hsum] at hle; omega
  have hcardV :
      Fintype.card (Fin m ⊕ (Σ i : Fin (x + y + 1), Fin (evenBlockSizes k x y z i - 1))) = n := by
    simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
    have hsum := sum_evenBlockSizes k x y z (· - 1)
    rw [show 2 * k - 1 - 1 = 2 * k - 2 by omega,
      show 2 * k - 2 - 1 = 2 * k - 3 by omega] at hsum
    rw [hsum]; omega
  have hle_gen := card_cliqueFinset_le_genTuranNum
    (starSplitCliqueGraph m a (k - 1) (evenBlockSizes k x y z)) (r := r)
    (isCycleMatchingFree_iff.mpr ⟨hcyc, hmatch⟩)
  rw [hcardV, card_cliqueFinset_starSplitCliqueGraph (by omega) (by omega) (by omega)
    (fun i ↦ (hb_bounds i).1) hr2, sum_evenBlockSizes k x y z (·.choose r)] at hle_gen
  exact hle_gen

private lemma lower_bound_T1 {k r s x y z n : ℕ} (hk : 3 ≤ k) (hr2 : 2 ≤ r)
    (hp : (x, y, z) ∈ T1 k s) (hn : k + 1 + x * (2 * k - 2) + y * (2 * k - 3) + (z - 1) ≤ n) :
    ((k - 1).choose (r - 1) : ℤ) * (n : ℤ) + gVal k r x y z ≤
      (genTuranNum n r (2 * k) s : ℤ) := by
  obtain ⟨hz1, hz2, hml⟩ := (mem_T1_iff hk).mp hp
  have hnat := lower_bound_starSplit (s := s) (a := 2 * k) hk hr2 (by omega) le_rfl hz1 hz2
    (by omega) hn
  rw [SimpleGraph.extremalCliqueCount_def, show 2 * k - (k - 1) = k + 1 by omega] at hnat
  set extra := x * (2 * k - 2) + y * (2 * k - 3) + (z - 1)
  have hm_eq : ((n - extra - (k + 1) : ℕ) : ℤ) =
      (n : ℤ) - ((k + 1 + extra : ℕ) : ℤ) := by omega
  have hz : (((k + 1).choose r + (n - extra - (k + 1)) * (k - 1).choose (r - 1) +
      (x * (2 * k - 1).choose r + y * (2 * k - 2).choose r + z.choose r) : ℕ) : ℤ) ≤
      (genTuranNum n r (2 * k) s : ℤ) := Int.ofNat_le.mpr hnat
  rw [gVal_def]; push_cast at hz ⊢; rw [hm_eq] at hz
  dsimp only [extra] at hz; push_cast at hz; linarith

private lemma lower_bound_T2 {k r s x y z n : ℕ} (hk : 3 ≤ k) (hr2 : 2 ≤ r)
    (hp : (x, y, z) ∈ T2 k s) (hn : k + 1 + x * (2 * k - 2) + y * (2 * k - 3) + (z - 1) ≤ n) :
    ((k - 1).choose (r - 1) : ℤ) * (n : ℤ) + (gVal k r x y z - ((k - 1).choose (r - 2) : ℤ)) ≤
      (genTuranNum n r (2 * k) s : ℤ) := by
  obtain ⟨hz1, hz2, hml⟩ := (mem_T2_iff hk).mp hp
  have hnat := lower_bound_starSplit (s := s) (a := 2 * k - 1) hk hr2 le_rfl (by omega) hz1 hz2
    (by omega) hn
  set extra := x * (2 * k - 2) + y * (2 * k - 3) + (z - 1)
  have hm_eq : ((n - extra - (k + 1) : ℕ) : ℤ) =
      (n : ℤ) - ((k + 1 + extra : ℕ) : ℤ) := by omega
  have hz : ((extremalCliqueCount (n - extra) (2 * k - 1) (k - 1) r +
      (x * (2 * k - 1).choose r + y * (2 * k - 2).choose r + z.choose r) : ℕ) : ℤ) ≤
      (genTuranNum n r (2 * k) s : ℤ) := Int.ofNat_le.mpr hnat
  rw [gVal_def]; push_cast at hz ⊢
  rw [extremalCliqueCount_odd_int (by omega) hr2 (by omega), hm_eq] at hz
  dsimp only [extra] at hz; push_cast at hz; linarith

/-! ### Section 3: Star-Block Counting Helpers -/

private lemma card_starBlockData_eq {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {s₁ : V} (d : StarBlockData G s₁) :
    Fintype.card V = (d.blocks ⟨0, d.h_pos⟩).card +
      ∑ i ∈ (Finset.univ : Finset (Fin d.h)).filter (fun i ↦ i.1 ≠ 0),
        ((d.blocks i).card - 1) := by
  let I₀ : Finset (Fin d.h) := Finset.univ.filter fun i ↦ i.1 ≠ 0
  have hdisj : (I₀ : Set (Fin d.h)).PairwiseDisjoint fun i ↦ (d.blocks i).erase s₁ :=
    fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun v hvi hvj ↦
      hij (d.eq_of_mem_of_ne (mem_erase.mp hvi).2 (mem_erase.mp hvj).2 (mem_erase.mp hvi).1)
  have hdisj0 : Disjoint (d.blocks ⟨0, d.h_pos⟩) (I₀.biUnion fun i ↦ (d.blocks i).erase s₁) :=
    Finset.disjoint_left.mpr fun v hv0 hvu ↦ by
      obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hvu
      exact (mem_filter.mp hi).2 (congrArg Fin.val
        (d.eq_of_mem_of_ne (mem_erase.mp hvi).2 hv0 (mem_erase.mp hvi).1))
  have huniv : (Finset.univ : Finset V) =
      d.blocks ⟨0, d.h_pos⟩ ∪ I₀.biUnion fun i ↦ (d.blocks i).erase s₁ := by
    ext v; simp only [I₀, mem_univ, mem_union, mem_biUnion, mem_filter, mem_erase, true_iff,
      true_and]
    by_cases hvs : v = s₁
    · exact Or.inl (hvs ▸ d.s₁_mem ⟨0, d.h_pos⟩)
    · obtain ⟨i, hvi⟩ := d.cover v
      by_cases hi0 : i.1 = 0
      · have hi_eq : i = ⟨0, d.h_pos⟩ := Fin.ext hi0
        exact Or.inl (hi_eq ▸ hvi)
      · exact Or.inr ⟨i, hi0, hvs, hvi⟩
  rw [← Finset.card_univ, huniv, card_union_of_disjoint hdisj0, card_biUnion hdisj]
  congr 1; exact sum_congr rfl fun i _ ↦ card_erase_of_mem (d.s₁_mem i)

private lemma clique_matchingNumber_eq {V : Type*} {G : SimpleGraph V} {S : Finset V}
    (hK : G.IsClique (S : Set V)) : (G.induce (S : Set V)).matchingNumber = S.card / 2 := by
  classical
  have hub : (G.induce (S : Set V)).matchingNumber ≤ S.card / 2 := by
    have h := matchingNumber_le_card_div_two (G.induce (S : Set V))
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset] at h; omega
  refine le_antisymm hub ((le_matchingNumber_iff.trans cliqueUnion_two_isContained_iff).mpr ?_)
  let e : Fin S.card ≃ (S : Set V) := (Fintype.equivFinOfCardEq (card_coe_finset S)).symm
  refine ⟨fun j ↦ e ⟨2 * j.1, by omega⟩, fun j ↦ e ⟨2 * j.1 + 1, by omega⟩,
    fun a b h ↦ Fin.ext (by have := congrArg Fin.val (e.injective h); dsimp at this; omega),
    fun a b h ↦ Fin.ext (by have := congrArg Fin.val (e.injective h); dsimp at this; omega),
    fun a b h ↦ by have := congrArg Fin.val (e.injective h); dsimp at this; omega,
    fun j ↦ hK (e _).2 (e _).2 fun h ↦ by
      have := congrArg Fin.val (e.injective (Subtype.ext h)); dsimp at this; omega⟩

private lemma card_cliqueFinsetOn_of_isClique {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} (hK : G.IsClique (S : Set V)) (r : ℕ) :
    (G.cliqueFinsetOn S r).card = S.card.choose r := by
  have heq : G.cliqueFinsetOn S r = S.powersetCard r := by
    ext T; rw [SimpleGraph.mem_cliqueFinsetOn_iff, mem_powersetCard]
    exact ⟨fun ⟨hs, _, hc⟩ ↦ ⟨hs, hc⟩, fun ⟨hs, hc⟩ ↦ ⟨hs, hK.subset (coe_subset.mpr hs), hc⟩⟩
  rw [heq, card_powersetCard]

private lemma sum_I0_split {α : Type*} {I₀ : Finset α} {k : ℕ} (hk : 2 ≤ k)
    (sz : α → ℕ) (hsz_le : ∀ i ∈ I₀, sz i ≤ 2 * k - 1)
    (hmed : (I₀.filter fun i ↦ sz i ≤ 2 * k - 3).card ≤ 1)
    (f : ℕ → ℕ) (hf1 : f 1 = 0) :
    let Ix := I₀.filter fun i ↦ sz i = 2 * k - 1
    let Iy := I₀.filter fun i ↦ sz i = 2 * k - 2
    let Iz := I₀.filter fun i ↦ sz i ≤ 2 * k - 3
    let z := if h : Iz.Nonempty then sz h.choose else 1
    ∑ i ∈ I₀, f (sz i) = Ix.card * f (2 * k - 1) + Iy.card * f (2 * k - 2) + f z := by
  classical
  intro Ix Iy Iz z
  have hxy : Disjoint Ix Iy := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    simp only [Ix, Iy, mem_filter] at h1 h2; omega
  have hxyz : Disjoint (Ix ∪ Iy) Iz := Finset.disjoint_left.mpr fun i h12 h3 ↦ by
    simp only [Ix, Iy, Iz, mem_union, mem_filter] at h12 h3
    rcases h12 with h1 | h2 <;> omega
  have hpart : I₀ = (Ix ∪ Iy) ∪ Iz := by
    ext i; simp only [Ix, Iy, Iz, mem_union, mem_filter]
    constructor
    · intro hi; have := hsz_le i hi
      by_cases h1 : sz i = 2 * k - 1
      · exact Or.inl (Or.inl ⟨hi, h1⟩)
      · by_cases h2 : sz i = 2 * k - 2
        · exact Or.inl (Or.inr ⟨hi, h2⟩)
        · exact Or.inr ⟨hi, by omega⟩
    · rintro ((⟨hi, _⟩ | ⟨hi, _⟩) | ⟨hi, _⟩) <;> exact hi
  rw [hpart, sum_union hxyz, sum_union hxy]
  have hx : ∑ i ∈ Ix, f (sz i) = Ix.card * f (2 * k - 1) := by
    rw [sum_congr rfl fun i hi ↦ by rw [(mem_filter.mp hi).2], sum_const, smul_eq_mul]
  have hy : ∑ i ∈ Iy, f (sz i) = Iy.card * f (2 * k - 2) := by
    rw [sum_congr rfl fun i hi ↦ by rw [(mem_filter.mp hi).2], sum_const, smul_eq_mul]
  have hz : ∑ i ∈ Iz, f (sz i) = f z := by
    dsimp only [z]; split_ifs with hne
    · have hsing : Iz = {hne.choose} :=
        Finset.eq_singleton_iff_unique_mem.mpr ⟨hne.choose_spec, fun j hj ↦
          Finset.card_le_one.mp hmed j hj hne.choose hne.choose_spec⟩
      rw [← Finset.sum_singleton (fun i ↦ f (sz i)) hne.choose]
      exact Finset.sum_congr hsing fun _ _ ↦ rfl
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, sum_empty, hf1]
  rw [hx, hy, hz]

/-! ### Section 4: Theorem 1.9 (`exists_genTuranNum_even_eq` and `s = k - 1`) -/

/-- **Theorem 1.9** (even-cycle case, `k ≥ 3`, `2 ≤ r ≤ k`, `s ≥ k`): for all sufficiently large
`n`, the generalized Turán number `ex(n, K_r, {C_{≥ 2k}, M_{s+1}})` equals
`((k - 1).choose (r - 1)) * n + max(sup_{T1} g, sup_{T2} g - (k - 1).choose (r - 2))`. -/
theorem exists_genTuranNum_even_eq {k r s : ℕ} (hk : 3 ≤ k) (hr2 : 2 ≤ r) (hr : r ≤ k)
    (hs : k ≤ s) :
    ∃ N : ℕ, ∀ n, N ≤ n →
      (genTuranNum n r (2 * k) s : ℤ) =
        ((k - 1).choose (r - 1) : ℤ) * (n : ℤ) +
          max ((T1 k s).sup' (T1_nonempty hk hs) fun p ↦ gVal k r p.1 p.2.1 p.2.2)
            (((T2 k s).sup' (T2_nonempty (by omega) (by omega)) fun p ↦ gVal k r p.1 p.2.1 p.2.2) -
              ((k - 1).choose (r - 2) : ℤ)) := by
  obtain ⟨N_luo, hN_luo⟩ :=
    SimpleGraph.exists_card_cliqueFinset_le_and_eq_iff_extremalSplitGraph_half
      (k := 2 * k) (r := r) (by omega) hr2 (by omega)
  obtain ⟨N_duan, hN_duan⟩ :=
    exists_card_cliqueFinset_le_of_matchingNumber_le (k := k) (r := r) (by omega) hr2 hr
  set M_B₁ := max (max N_luo N_duan) (k + 1)
  obtain ⟨N_red, hN_red⟩ :=
    exists_reduced_starExtremalGraph (a := 2 * k) (r := r) (s := s) (M_B₁ := M_B₁)
      (by omega) hr2 (by omega) (by omega)
  set S₁ : ℤ := (T1 k s).sup' (T1_nonempty hk hs) fun p ↦ gVal k r p.1 p.2.1 p.2.2
  set S₂ : ℤ := (T2 k s).sup' (T2_nonempty (by omega) (by omega)) fun p ↦ gVal k r p.1 p.2.1 p.2.2
  refine ⟨max N_red (4 * s * k + 3 * k + 2), fun n hn ↦ le_antisymm ?_ ?_⟩
  · obtain ⟨S, instS, data, _, hbounds, hmed⟩ := hN_red (V := Fin n) (by simpa using by omega)
    let I₀ : Finset (Fin data.d.h) := Finset.univ.filter fun i ↦ i.1 ≠ 0
    have hsz_le : ∀ i ∈ I₀, (data.d.blocks i).card ≤ 2 * k - 1 :=
      fun i hi ↦ (hbounds i (mem_filter.mp hi).2).2.1
    have hmed' : (I₀.filter fun i ↦ (data.d.blocks i).card ≤ 2 * k - 3).card ≤ 1 := by
      have hev : Even (2 * k) := ⟨k, by omega⟩
      have hfilt : I₀.filter (fun i ↦ (data.d.blocks i).card ≤ 2 * k - 3) =
          Finset.univ.filter fun i ↦
            i.1 ≠ 0 ∧ (data.d.blocks i).card ≤ 2 * k - 2 - (if Even (2 * k) then 1 else 0) := by
        ext i; simp only [I₀, hev, ↓reduceIte, mem_filter, mem_univ, true_and]; omega
      rw [hfilt]; exact hmed
    let Ix := I₀.filter fun i ↦ (data.d.blocks i).card = 2 * k - 1
    let Iy := I₀.filter fun i ↦ (data.d.blocks i).card = 2 * k - 2
    let Iz := I₀.filter fun i ↦ (data.d.blocks i).card ≤ 2 * k - 3
    let x := Ix.card
    let y := Iy.card
    let z := if h : Iz.Nonempty then (data.d.blocks h.choose).card else 1
    have hz1 : 1 ≤ z := by
      dsimp only [z]; split_ifs with hne
      · have := data.d.card_ge_two hne.choose; omega
      · exact le_rfl
    have hz2 : z ≤ 2 * k - 1 := by
      dsimp only [z]; split_ifs with hne
      · have := (mem_filter.mp hne.choose_spec).2; omega
      · omega
    have hcard_n : n = data.B₀.card + (x * (2 * k - 2) + y * (2 * k - 3) + (z - 1)) := by
      have hc := card_starBlockData_eq data.d
      rw [Fintype.card_fin] at hc
      have hsp := sum_I0_split (by omega) (fun i ↦ (data.d.blocks i).card) hsz_le hmed' (· - 1) rfl
      rw [show 2 * k - 1 - 1 = 2 * k - 2 by omega, show 2 * k - 2 - 1 = 2 * k - 3 by omega] at hsp
      calc n = (data.d.blocks ⟨0, data.d.h_pos⟩).card + ∑ i ∈ I₀, ((data.d.blocks i).card - 1) := hc
        _ = data.B₀.card + (x * (2 * k - 2) + y * (2 * k - 3) + (z - 1)) := by
          rw [← StarExtremalData.B₀_def, hsp]
    have hsum_clq : (S.cliqueFinset r).card =
        ((S.induce (data.B₀ : Set (Fin n))).cliqueFinset r).card +
          (x * (2 * k - 1).choose r + y * (2 * k - 2).choose r + z.choose r) := by
      rw [data.d.card_cliqueFinset_eq_sum hr2, ← add_sum_erase _ _ (mem_univ ⟨0, data.d.h_pos⟩),
        show Finset.univ.erase ⟨0, data.d.h_pos⟩ = I₀ by
          ext i; simp only [I₀, mem_erase, mem_filter, mem_univ, and_true, true_and, ne_eq,
            Fin.ext_iff],
        ← StarExtremalData.B₀_def, SimpleGraph.card_cliqueFinset_induce_eq_card_cliqueFinsetOn]
      congr 1
      rw [sum_congr rfl fun i hi ↦
        card_cliqueFinsetOn_of_isClique (hbounds i (mem_filter.mp hi).2).2.2.1 r]
      exact sum_I0_split (by omega) (fun i ↦ (data.d.blocks i).card) hsz_le hmed' (·.choose r)
        (Nat.choose_eq_zero_of_lt (by omega))
    have hsum_match : S.matchingNumber =
        (S.induce (data.B₀ : Set (Fin n))).matchingNumber +
          ((k - 1) * x + (k - 2) * y + (z - 1) / 2) := by
      rw [data.match_decomp, ← StarExtremalData.B₀_def]
      congr 1
      have hsub : ∑ i : {i : Fin data.d.h // i.1 ≠ 0},
            (S.induce ((data.d.blocks i.1).erase data.s₁ : Set (Fin n))).matchingNumber =
          ∑ i ∈ I₀, ((data.d.blocks i).card - 1) / 2 := by
        rw [← Finset.sum_coe_sort I₀ (fun i ↦ ((data.d.blocks i).card - 1) / 2)]
        refine Finset.sum_bij (fun i _ ↦ ⟨i.1, mem_filter.mpr ⟨mem_univ _, i.2⟩⟩)
          (fun _ _ ↦ mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
          (fun j _ ↦ ⟨⟨j.1, (mem_filter.mp j.2).2⟩, mem_univ _, Subtype.ext rfl⟩) fun i _ ↦ ?_
        rw [clique_matchingNumber_eq
          ((hbounds i.1 i.2).2.2.1.subset (coe_subset.mpr (erase_subset _ _))),
          card_erase_of_mem (data.d.s₁_mem i.1)]
      have hsp := sum_I0_split (by omega) (fun i ↦ (data.d.blocks i).card) hsz_le hmed'
        (fun t ↦ (t - 1) / 2) rfl
      rw [show (2 * k - 1 - 1) / 2 = k - 1 by omega,
        show (2 * k - 2 - 1) / 2 = k - 2 by omega] at hsp
      rw [hsub, hsp]; ring
    have hB₀_card : M_B₁ ≤ data.B₀.card := data.B₀_ge
    have hgen_eq : genTuranNum n r (2 * k) s = (S.cliqueFinset r).card := by
      have := (isExtremalGraph_iff.mp data.ext).2; rw [Fintype.card_fin] at this; exact this.symm
    have hS_cmf := (isExtremalGraph_iff.mp data.ext).1
    have hS_match : S.matchingNumber ≤ s := (isCycleMatchingFree_iff.mp hS_cmf).2
    have hB₀_sub : ((data.B₀.card - (k + 1) : ℕ) : ℤ) =
        (n : ℤ) - ((k + 1 + x * (2 * k - 2) + y * (2 * k - 3) + (z - 1) : ℕ) : ℤ) := by omega
    by_cases hB₀m : k ≤ (S.induce (data.B₀ : Set (Fin n))).matchingNumber
    · have hmem : (x, y, z) ∈ T1 k s := (mem_T1_iff hk).mpr ⟨hz1, hz2, by omega⟩
      have hluo := (hN_luo (S.induce (data.B₀ : Set (Fin n)))
        (by rw [card_coe_finset]; omega) data.B₀_2conn
        ((isCycleMatchingFree_iff.mp hS_cmf).1.induce _)).1
      rw [card_coe_finset, show (2 * k - 1) / 2 = k - 1 by omega,
        SimpleGraph.extremalCliqueCount_def, show 2 * k - (k - 1) = k + 1 by omega] at hluo
      have hle_max : gVal k r x y z ≤ max S₁ (S₂ - ((k - 1).choose (r - 2) : ℤ)) :=
        le_trans (Finset.le_sup' (f := fun p : ℕ × ℕ × ℕ ↦ gVal k r p.1 p.2.1 p.2.2) hmem)
          (le_max_left S₁ _)
      have hclq_z : (genTuranNum n r (2 * k) s : ℤ) ≤
          (((k + 1).choose r + (data.B₀.card - (k + 1)) * (k - 1).choose (r - 1) +
            (x * (2 * k - 1).choose r + y * (2 * k - 2).choose r + z.choose r) : ℕ) : ℤ) :=
        Int.ofNat_le.mpr (by omega)
      rw [gVal_def] at hle_max; push_cast at hclq_z ⊢; rw [hB₀_sub] at hclq_z; linarith
    · have hB₀m_ge : k - 1 ≤ (S.induce (data.B₀ : Set (Fin n))).matchingNumber := by
        have := data.B₀_match_ge; rw [show (2 * k - 1) / 2 = k - 1 by omega] at this; exact this
      have hmem : (x, y, z) ∈ T2 k s := (mem_T2_iff hk).mpr ⟨hz1, hz2, by omega⟩
      have hduan := (hN_duan (S.induce (data.B₀ : Set (Fin n)))
        (by rw [card_coe_finset]; omega) (by omega)).1
      rw [card_coe_finset] at hduan
      have hle_max : gVal k r x y z - ((k - 1).choose (r - 2) : ℤ) ≤
          max S₁ (S₂ - ((k - 1).choose (r - 2) : ℤ)) :=
        le_trans (sub_le_sub_right
          (Finset.le_sup' (f := fun p : ℕ × ℕ × ℕ ↦ gVal k r p.1 p.2.1 p.2.2) hmem) _)
          (le_max_right S₁ _)
      have hclq_z : (genTuranNum n r (2 * k) s : ℤ) ≤
          ((extremalCliqueCount data.B₀.card (2 * k - 1) (k - 1) r +
            (x * (2 * k - 1).choose r + y * (2 * k - 2).choose r + z.choose r) : ℕ) : ℤ) :=
        Int.ofNat_le.mpr (by omega)
      rw [gVal_def] at hle_max; push_cast at hclq_z ⊢
      rw [extremalCliqueCount_odd_int (by omega) hr2 (by omega), hB₀_sub] at hclq_z; linarith
  · have hbound : ∀ p : ℕ × ℕ × ℕ, p ∈ T2 k s →
        k + 1 + p.1 * (2 * k - 2) + p.2.1 * (2 * k - 3) + (p.2.2 - 1) ≤ n := fun ⟨x, y, z⟩ hp ↦ by
      dsimp only
      obtain ⟨_, hz2, hle⟩ := (mem_T2_iff hk).mp hp
      have hx : x ≤ s := le_trans (Nat.le_mul_of_pos_left x (by omega : 0 < k - 1)) (by omega)
      have hy : y ≤ s := le_trans (Nat.le_mul_of_pos_left y (by omega : 0 < k - 2)) (by omega)
      have h1 : x * (2 * k - 2) ≤ s * (2 * k) := Nat.mul_le_mul hx (by omega)
      have h2 : y * (2 * k - 3) ≤ s * (2 * k) := Nat.mul_le_mul hy (by omega)
      have h4 : s * (2 * k) + s * (2 * k) = 4 * s * k := by ring
      omega
    have h1 : S₁ ≤ (genTuranNum n r (2 * k) s : ℤ) - ((k - 1).choose (r - 1) : ℤ) * (n : ℤ) :=
      Finset.sup'_le _ _ fun ⟨x, y, z⟩ hp ↦ by
        obtain ⟨a1, a2, a3⟩ := (mem_T1_iff hk).mp hp
        have := lower_bound_T1 hk hr2 hp (hbound _ ((mem_T2_iff hk).mpr ⟨a1, a2, by omega⟩))
        linarith
    have h2 : S₂ - ((k - 1).choose (r - 2) : ℤ) ≤
        (genTuranNum n r (2 * k) s : ℤ) - ((k - 1).choose (r - 1) : ℤ) * (n : ℤ) := by
      have h2' : S₂ ≤ (genTuranNum n r (2 * k) s : ℤ) - ((k - 1).choose (r - 1) : ℤ) * (n : ℤ) +
            ((k - 1).choose (r - 2) : ℤ) :=
        Finset.sup'_le _ _ fun ⟨x, y, z⟩ hp ↦ by
          have := lower_bound_T2 hk hr2 hp (hbound _ hp); linarith
      linarith
    have := max_le h1 h2; linarith

/-- Boundary companion to Theorem 1.9 when `s = k - 1` (where `T1 k (k - 1) = ∅`):
for `k ≥ 3`, `2 ≤ r ≤ k`, and all sufficiently large `n`, `ex(n, K_r, {C_{≥ 2k}, M_k})`
equals `((k - 1).choose (r - 1)) * n + sup_{T2} g - (k - 1).choose (r - 2)`. -/
theorem exists_genTuranNum_even_eq_of_s_eq_pred {k r : ℕ} (hk : 3 ≤ k) (hr2 : 2 ≤ r)
    (hr : r ≤ k) :
    ∃ N : ℕ, ∀ n, N ≤ n →
      (genTuranNum n r (2 * k) (k - 1) : ℤ) =
        ((k - 1).choose (r - 1) : ℤ) * (n : ℤ) +
          (((T2 k (k - 1)).sup' (T2_nonempty (by omega) le_rfl) fun p ↦ gVal k r p.1 p.2.1 p.2.2) -
            ((k - 1).choose (r - 2) : ℤ)) := by
  obtain ⟨N_duan, hN_duan⟩ :=
    exists_card_cliqueFinset_le_of_matchingNumber_le (k := k) (r := r) (by omega) hr2 hr
  have hsup : (T2 k (k - 1)).sup' (T2_nonempty (by omega) le_rfl)
        (fun p ↦ gVal k r p.1 p.2.1 p.2.2) = gVal k r 0 0 1 := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun ⟨x, y, z⟩ hp ↦ ?_
      obtain ⟨hz1, _, hle⟩ := (mem_T2_iff hk).mp hp
      have hx0 : x = 0 := by
        by_contra hne; have := Nat.le_mul_of_pos_left x (by omega : 0 < k - 1); omega
      have hy0 : y = 0 := by
        by_contra hne; have := Nat.le_mul_of_pos_left y (by omega : 0 < k - 2); omega
      subst hx0; subst hy0
      rcases (show z = 1 ∨ z = 2 by omega) with rfl | rfl
      · exact le_rfl
      · rw [gVal_def, gVal_def]
        have hch : (2 : ℕ).choose r ≤ (k - 1).choose (r - 1) := by
          rcases eq_or_lt_of_le hr2 with rfl | hr3
          · simp; omega
          · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
        have h10 : (1 : ℕ).choose r = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have hchz : ((2 : ℕ).choose r : ℤ) ≤ ((k - 1).choose (r - 1) : ℤ) := Int.ofNat_le.mpr hch
        rw [h10]; push_cast; linarith
    · exact Finset.le_sup' (f := fun p : ℕ × ℕ × ℕ ↦ gVal k r p.1 p.2.1 p.2.2)
        ((mem_T2_iff hk).mpr ⟨le_rfl, by omega, by omega⟩)
  refine ⟨max N_duan (2 * k), fun n hn ↦ le_antisymm ?_ ?_⟩
  · obtain ⟨G, _, hExt⟩ := exists_isExtremalGraph n r (2 * k) (k - 1)
    have hcmf := (isExtremalGraph_iff.mp hExt).1
    have hclq := (isExtremalGraph_iff.mp hExt).2; rw [Fintype.card_fin] at hclq
    have hduan := (hN_duan G (by simpa using by omega) (isCycleMatchingFree_iff.mp hcmf).2).1
    rw [Fintype.card_fin] at hduan
    have hle : (genTuranNum n r (2 * k) (k - 1) : ℤ) ≤
        (extremalCliqueCount n (2 * k - 1) (k - 1) r : ℤ) :=
      Int.ofNat_le.mpr (hclq ▸ hduan)
    rw [extremalCliqueCount_odd_int (by omega) hr2 (by omega)] at hle
    rw [hsup, gVal_def, Nat.choose_eq_zero_of_lt (show 1 < r by omega)]
    rw [show ((n - (k + 1) : ℕ) : ℤ) = (n : ℤ) - ((k + 1 : ℕ) : ℤ) by omega] at hle
    push_cast at hle ⊢; linarith
  · rw [hsup]
    exact lower_bound_T2 hk hr2 ((mem_T2_iff hk).mpr ⟨le_rfl, by omega, by omega⟩) (by omega)

/-! ### Section 5: Claim 4.1 (Uniform `(2k - 1)`-Vertex Non-Main Blocks for `r = 2`) -/

/-- **Claim 4.1**: For `k ≥ 3`, `s ≥ k`, and sufficiently large `n`, there exists a star-extremal
graph `S ∈ Ex(n, K_2, {C_{≥ 2k}, M_{s+1}})` in which every vertex outside `B₀` has degree at least
`k` and every non-main block `B_i` (`i ≠ 0`) has cardinality `2 * k - 1`. -/
theorem claim_4_1_uniform_blocks {k s M_B₁ : ℕ} (hk : 3 ≤ k) (hs : k ≤ s) :
    ∃ N : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V],
      N ≤ Fintype.card V →
      ∃ (S : SimpleGraph V) (_ : DecidableRel S.Adj)
        (data : StarExtremalData S 2 (2 * k) s M_B₁),
        (∀ v : V, v ∉ data.B₀ → k ≤ S.degree v) ∧
        (∀ i : Fin data.d.h, i.1 ≠ 0 → (data.d.blocks i).card = 2 * k - 1) := by
  obtain ⟨N, hN⟩ := exists_starExtremalData (a := 2 * k) (r := 2) (s := s) (M_B₁ := M_B₁)
    (by omega) le_rfl (by omega) (by omega)
  refine ⟨N, fun {V} _ _ hn ↦ ?_⟩; classical
  let P (m : ℕ) : Prop :=
    ∃ (S : SimpleGraph V) (_ : DecidableRel S.Adj) (data : StarExtremalData S 2 (2 * k) s M_B₁),
      data.B₀.card = m
  obtain ⟨m₀, S₀, instS₀, data₀, hm₀⟩ : ∃ m : ℕ, P m := by
    obtain ⟨G₀, _, hExt₀⟩ := exists_isExtremalGraph (Fintype.card V) 2 (2 * k) s
    obtain ⟨S, instS, data, _⟩ := hN (G₀.comap (Fintype.equivFin V)) hn
      ((Iso.isExtremalGraph_iff (Iso.comap (Fintype.equivFin V) G₀)
        (r := 2) (a := 2 * k) (s := s)).mpr hExt₀)
    exact ⟨data.B₀.card, S, instS, data, rfl⟩
  let mMax := Nat.findGreatest P (Fintype.card V)
  obtain ⟨S, instS, data, hmMax⟩ : P mMax :=
    Nat.findGreatest_spec (P := P) (m := m₀) (hm₀ ▸ card_le_univ data₀.B₀)
      ⟨S₀, instS₀, data₀, hm₀⟩
  have hdeg : ∀ v : V, v ∉ data.B₀ →
      ((2 * k - 1) / 2).choose (2 - 1) < cliqueDeg S Finset.univ 2 v := fun v hvB₀ ↦ by
    by_contra hle; push Not at hle
    obtain ⟨S', instS', data', hB₀'⟩ :=
      switchVertex_to_hub_preserves_starExtremal data (by omega) le_rfl hvB₀ hle
    have hcard' : data'.B₀.card = mMax + 1 := by rw [hB₀', card_insert_of_notMem hvB₀, hmMax]
    have := Nat.le_findGreatest (P :=
      P) (hcard' ▸ card_le_univ data'.B₀) ⟨S', instS', data', hcard'⟩
    omega
  have hbounds := fun i hi ↦ card_block_bounds_of_starExtremal data (by omega) hdeg i hi
  refine ⟨S, instS, data, fun v hvB₀ ↦ ?_, fun i hi ↦ ?_⟩
  · have := hdeg v hvB₀
    rw [show (2 * k - 1) / 2 = k - 1 by omega, Nat.choose_one_right, cliqueDeg_two,
      Finset.inter_univ, ← SimpleGraph.degree] at this; omega
  · have hle := (hbounds i hi).2; by_contra hne
    have hgain : (data.d.blocks i).card.choose 2 ≤
        ((data.d.blocks i).card - 1) * ((2 * k - 1) / 2).choose (2 - 1) := by
      rw [show (2 * k - 1) / 2 = k - 1 by omega, Nat.choose_one_right]
      have h2ch : 2 * (data.d.blocks i).card.choose 2 =
          (data.d.blocks i).card * ((data.d.blocks i).card - 1) := by
        rw [Nat.choose_two_right]
        obtain ⟨t, ht⟩ := Nat.even_mul_pred_self (data.d.blocks i).card; omega
      have hmul := Nat.mul_le_mul_right ((data.d.blocks i).card - 1)
        (show (data.d.blocks i).card ≤ 2 * k - 2 by omega)
      have h2k : (2 * k - 2) * ((data.d.blocks i).card - 1) =
          2 * (((data.d.blocks i).card - 1) * (k - 1)) := by
        rw [show 2 * k - 2 = 2 * (k - 1) by omega]; ring
      omega
    obtain ⟨S', instS', data', hB₀'⟩ :=
      switchBlockToHub_preserves_starExtremal data (by omega) le_rfl hi hgain
    have hdisj : Disjoint data.B₀ ((data.d.blocks i).erase data.s₁) :=
      Finset.disjoint_left.mpr fun v hvB₀ hvT ↦
        hi (congrArg Fin.val
          (data.d.eq_of_mem_of_ne (mem_erase.mp hvT).2 hvB₀ (mem_erase.mp hvT).1))
    have hcard_er : 1 ≤ ((data.d.blocks i).erase data.s₁).card := by
      rw [card_erase_of_mem (data.d.s₁_mem i)]; have := data.d.card_ge_two i; omega
    have hcard' : mMax < data'.B₀.card := by
      rw [hB₀', card_union_of_disjoint hdisj, hmMax]; omega
    have := Nat.le_findGreatest (P := P) (card_le_univ data'.B₀) ⟨S', instS', data', rfl⟩
    omega

/-! ### Section 6: Theorem 1.10 (`exists_genTuranNum_even_two`) -/

private lemma isExtremalGraph_st1Graph_congr {n k q₁ q₂ r a s : ℕ} (hq : q₁ = q₂)
    (h : IsExtremalGraph (st1Graph n k q₁) r a s) :
    IsExtremalGraph (st1Graph n k q₂) r a s := hq ▸ h

/-- **Theorem 1.10**: For all `k ≥ 2` and `s ≥ k - 1`, letting `q := s / (k - 1)`,
`t := s % (k - 1)`, and `ε := if 1 ≤ t then 1 else 0`, for all sufficiently large `n`:
`ex(n, K_2, {C_{≥ 2k}, M_{s+1}}) = (k - 1) * n - k.choose 2 + (k - 1) * (q - 1) + ε`,
with `st1Graph n k q` extremal when `t = 0` and `st2Graph n k q` extremal when `1 ≤ t`. -/
theorem exists_genTuranNum_even_two {k s : ℕ} (hk : 2 ≤ k) (hs : k - 1 ≤ s) :
    let q := s / (k - 1)
    let t := s % (k - 1)
    let ε := if 1 ≤ t then 1 else 0
    ∃ N : ℕ, ∀ n, N ≤ n →
      genTuranNum n 2 (2 * k) s = (k - 1) * n - k.choose 2 + (k - 1) * (q - 1) + ε ∧
      (t = 0 → IsExtremalGraph (st1Graph n k q) 2 (2 * k) s) ∧
      (1 ≤ t → IsExtremalGraph (st2Graph n k q) 2 (2 * k) s) := by
  intro q t ε
  by_cases hk2 : k = 2
  · subst hk2
    have hq : q = s := by simp [q]
    have ht : t = 0 := by simp [t, Nat.mod_one]
    have hε : ε = 0 := by simp [ε, ht]
    refine ⟨2 * s + 2, fun n hn ↦ ?_⟩
    have hval := genTuranNum_four_two (s := s) (by omega) hn
    have hext := isExtremalGraph_st1Graph_two (s := s) (by omega) hn
    refine ⟨by rw [hq, hε, hval]; norm_num; omega,
      fun _ ↦ isExtremalGraph_st1Graph_congr hq.symm hext,
      fun h ↦ by omega⟩
  · have hk3 : 3 ≤ k := by omega
    by_cases hsk : s = k - 1
    · subst hsk
      have hq : q = 1 := Nat.div_self (by omega)
      have ht : t = 0 := Nat.mod_self (k - 1)
      have hε : ε = 0 := by simp [ε, ht]
      obtain ⟨N, hN⟩ := exists_genTuranNum_even_two_of_s_eq_pred hk
      refine ⟨N, fun n hn ↦ ?_⟩
      obtain ⟨hval, hext⟩ := hN n hn
      refine ⟨by rw [hq, hε, hval]; simp,
        fun _ ↦ isExtremalGraph_st1Graph_congr hq.symm hext,
        fun h ↦ by omega⟩
    · have hsk_ge : k ≤ s := by omega
      have hdiv : (k - 1) * q + t = s := Nat.div_add_mod s (k - 1)
      have hq1 : 1 ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      obtain ⟨N₀, hN₀⟩ := exists_genTuranNum_even_eq hk3 le_rfl (by omega) hsk_ge
      refine ⟨max N₀ ((q - 1) * (2 * k - 2) + 2 * k), fun n hn ↦ ?_⟩
      have heq_z := hN₀ n (le_trans (le_max_left _ _) hn)
      rw [Nat.choose_one_right, max_sup'_gVal_two_eq hk3 hsk_ge] at heq_z
      have hc2 : 2 * k.choose 2 = k * (k - 1) := by
        rw [Nat.choose_two_right]; obtain ⟨a, ha⟩ := Nat.even_mul_pred_self k; omega
      have hch_le : k.choose 2 ≤ (k - 1) * n := by
        have hmul : k * (k - 1) ≤ (k - 1) * n := by
          rw [mul_comm]; exact Nat.mul_le_mul_left (k - 1) (by omega)
        omega
      have hval : genTuranNum n 2 (2 * k) s =
          (k - 1) * n - k.choose 2 + (k - 1) * (q - 1) + ε := by
        change (genTuranNum n 2 (2 * k) s : ℤ) =
          ((k - 1 : ℕ) : ℤ) * (n : ℤ) +
            (-(k.choose 2 : ℤ) + ((k - 1 : ℕ) : ℤ) * ((q - 1 : ℕ) : ℤ) +
              if 1 ≤ t then 1 else 0) at heq_z
        have hεz : (ε : ℤ) = if 1 ≤ t then 1 else 0 := by dsimp only [ε]; split_ifs <;> rfl
        zify [hch_le]; linarith
      refine ⟨hval, fun ht0 ↦ ?_, fun ht1 ↦ ?_⟩
      · rw [isExtremalGraph_iff, isCycleMatchingFree_iff, card_stGraph_verts (by omega)]
        refine ⟨⟨isLongCycleFree_st1Graph hk, ?_⟩, ?_⟩
        · rw [matchingNumber_st1Graph hk hq1 (by omega)]
          have : q * (k - 1) = (k - 1) * q := mul_comm _ _; omega
        · have hst := card_cliqueFinset_st1Graph_two (n := n) (k := k) (q := q) hk (by omega)
          have hε0 : ε = 0 := by dsimp only [ε]; simp [ht0]
          zify [hch_le] at hval ⊢; linarith
      · rw [isExtremalGraph_iff, isCycleMatchingFree_iff, card_stGraph_verts (by omega)]
        refine ⟨⟨isLongCycleFree_st2Graph hk, ?_⟩, ?_⟩
        · rw [matchingNumber_st2Graph hk hq1 (by omega)]
          have : q * (k - 1) = (k - 1) * q := mul_comm _ _; omega
        · have hst := card_cliqueFinset_st2Graph_two (n := n) (k := k) (q := q) hk (by omega)
          have hε1 : ε = 1 := by dsimp only [ε]; simp [ht1]
          zify [hch_le] at hval ⊢; linarith

end Papers.arxiv_2412_18853
