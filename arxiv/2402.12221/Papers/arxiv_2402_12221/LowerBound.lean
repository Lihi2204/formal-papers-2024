module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark L. Lewis, "A lower bound on the size
   of maximal abelian subgroups", arXiv:2402.12221, https://arxiv.org/abs/2402.12221. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.Order.Bounds.Defs
public import Papers.arxiv_2402_12221.CentersOfCentralizers
public import Papers.arxiv_2402_12221.MaximalAbelian

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Max

/-!
# Lower Bounds on Maximal Abelian Subgroups in Finite p-Groups

This file formalizes Theorems `\label{threeia}` (Section 1 / proof in Section 3) and
`\label{main}` (Section 1) of Mark L. Lewis, "A lower bound on the size of maximal abelian
subgroups" (`arXiv:2402.12221`), together with existence of the extremal `p`-power invariants
and a joint non-vacuity witness on `DihedralGroup 4`.

## Main results

* `exists_isGreatest_centerCentralizer_and_centralizer_index`: in a finite nonabelian `p`-group
  with maximal abelian subgroup `A`, the local invariants `n, l, b, a ≥ 1` exist as greatest
  elements of their respective index sets.
* `exists_isGreatest_centerCentralizerSet_and_centralizer_index`: the corresponding global
  existence statement over `centerCentralizerSet G` and `G \ Z(G)`.
* `mul_le_of_local_bound` and `lower_bound_maximal_abelian_local` (Theorem `\label{threeia}`):
  for a maximal abelian subgroup `A` of a finite `p`-group `G`,
  `(n : ℝ) / ((b : ℝ) + (l : ℝ)) ≤ (a : ℝ)` using the `A`-local invariants.
* `lower_bound_maximal_abelian` (Theorem `\label{main}`): global lower bound deduced from
  `lower_bound_maximal_abelian_local`.
* `dihedralGroup_four_witness`: joint witness on `DihedralGroup 4` at `p = 2` with
  `n = 2`, `l = 1`, `b = 1`, `a = 1`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2402_12221

public section

/-! ### 1. Private Index, Telescoping, and Irredundant Chain Helpers -/

private theorem relIndex_eq_prime_pow {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) (H K : Subgroup G) : ∃ m : ℕ, H.relIndex K = p ^ m := by
  have hK : IsPGroup p ↥K := hG.to_subgroup K
  have hrel : (H.subgroupOf K).index = H.relIndex K := by
    rw [← Subgroup.relIndex_top_right (H.subgroupOf K), ← Subgroup.subgroupOf_self K,
      Subgroup.relIndex_subgroupOf le_rfl]
  rcases hK.index (H.subgroupOf K) with ⟨m, hm⟩
  exact ⟨m, hrel ▸ hm⟩

private theorem prime_le_relIndex_of_not_le {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    [Finite G] (hG : IsPGroup p G) {H K : Subgroup G} (hnot : ¬ K ≤ H) :
    p ≤ H.relIndex K := by
  rcases relIndex_eq_prime_pow hG H K with ⟨m, hm⟩
  have hne1 : H.relIndex K ≠ 1 := fun h1 ↦ hnot (Subgroup.relIndex_eq_one.mp h1)
  have hm0 : m ≠ 0 := by
    intro h0
    subst h0
    exact hne1 (by simpa using hm)
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp_le : p ^ 1 ≤ p ^ m := Nat.pow_le_pow_right hp_pos (Nat.pos_of_ne_zero hm0)
  simpa [hm] using hp_le

private theorem relIndex_sup_of_le_isMulCommutative {G : Type*} [Group G] {A H K : Subgroup G}
    (hA : IsMulCommutative ↥A) (hHA : H ≤ A) (hKA : K ≤ A) :
    H.relIndex (H ⊔ K) = H.relIndex K := by
  have hH_norm : (H.subgroupOf A).Normal := by
    refine ⟨fun n hn g ↦ ?_⟩
    have hc : g * n = n * g := hA.is_comm.comm g n
    simpa [hc] using hn
  have hsub : (H.subgroupOf A).relIndex (H.subgroupOf A ⊔ K.subgroupOf A) =
      (H.subgroupOf A).relIndex (K.subgroupOf A) := by
    rw [sup_comm]
    exact @Subgroup.relIndex_sup_right _ _ (K.subgroupOf A) (H.subgroupOf A) hH_norm
  rw [← Subgroup.relIndex_map_map_of_injective _ _ A.subtype_injective,
    ← Subgroup.relIndex_map_map_of_injective _ _ A.subtype_injective,
    Subgroup.map_sup, Subgroup.map_subgroupOf_eq_of_le hHA,
    Subgroup.map_subgroupOf_eq_of_le hKA] at hsub
  exact hsub

private noncomputable def chainSup {G : Type*} [Group G] (Q : Subgroup G) {t : ℕ}
    (g : Fin t → G) (k : ℕ) : Subgroup G :=
  Q ⊔ ⨆ j : Fin t, if j.1 < k then centerCentralizer G (g j) else ⊥

private theorem chainSup_zero {G : Type*} [Group G] (Q : Subgroup G) {t : ℕ} (g : Fin t → G) :
    chainSup Q g 0 = Q := by
  unfold chainSup
  simp

private theorem chainSup_self {G : Type*} [Group G] (Q : Subgroup G) {t : ℕ} (g : Fin t → G) :
    chainSup Q g t = Q ⊔ ⨆ j : Fin t, centerCentralizer G (g j) := by
  unfold chainSup
  congr 1
  refine iSup_congr fun j ↦ ?_
  simp [j.isLt]

private theorem chainSup_succ {G : Type*} [Group G] (Q : Subgroup G) {t : ℕ} (g : Fin t → G)
    (k : Fin t) :
    chainSup Q g (k.1 + 1) = chainSup Q g k.1 ⊔ centerCentralizer G (g k) := by
  unfold chainSup
  rw [sup_assoc]
  congr 1
  refine le_antisymm ?_ ?_
  · refine iSup_le fun j ↦ ?_
    split_ifs with hj
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · refine le_sup_of_le_left (le_iSup_of_le j ?_)
        simp [hlt]
      · have hjk : j = k := Fin.ext heq
        subst hjk
        exact le_sup_right
    · exact bot_le
  · refine sup_le ?_ (le_iSup_of_le k ?_)
    · refine iSup_le fun j ↦ ?_
      split_ifs with hj
      · refine le_iSup_of_le j ?_
        simp [Nat.lt_succ_of_lt hj]
      · exact bot_le
    · simp

private theorem chainSup_cons_succ {G : Type*} [Group G] (Q : Subgroup G) {t' : ℕ} (x : G)
    (g' : Fin t' → G) (m : ℕ) :
    chainSup Q (Fin.cons x g') (m + 1) = chainSup (Q ⊔ centerCentralizer G x) g' m := by
  unfold chainSup
  rw [sup_assoc]
  congr 1
  refine le_antisymm ?_ ?_
  · refine iSup_le (Fin.cases ?_ ?_)
    · simp
    · intro j
      split_ifs with hj
      · refine le_sup_of_le_right (le_iSup_of_le j ?_)
        simp [Nat.succ_lt_succ_iff.mp hj]
      · exact bot_le
  · refine sup_le ?_ ?_
    · refine le_iSup_of_le (0 : Fin (t' + 1)) ?_
      simp
    · refine iSup_le fun j ↦ ?_
      split_ifs with hj
      · refine le_iSup_of_le j.succ ?_
        simp [Nat.succ_lt_succ hj]
      · exact bot_le

private theorem le_chainSup {G : Type*} [Group G] (Q : Subgroup G) {t : ℕ} (g : Fin t → G)
    (k : ℕ) : Q ≤ chainSup Q g k :=
  le_sup_left

private theorem chainSup_mono {G : Type*} [Group G] (Q : Subgroup G) {t : ℕ} (g : Fin t → G)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) : chainSup Q g k₁ ≤ chainSup Q g k₂ := by
  unfold chainSup
  refine sup_le_sup_left (iSup_le fun j ↦ ?_) Q
  split_ifs with hj
  · refine le_iSup_of_le j ?_
    simp [lt_of_lt_of_le hj hk]
  · exact bot_le

private theorem chainSup_le_of_le {G : Type*} [Group G] {A Q : Subgroup G}
    (hA : Maximal (fun H : Subgroup G ↦ IsMulCommutative ↥H) A) (hQA : Q ≤ A) {t : ℕ}
    {g : Fin t → G} (hg : ∀ i, g i ∈ A) (k : ℕ) : chainSup Q g k ≤ A := by
  unfold chainSup
  refine sup_le hQA (iSup_le fun i ↦ ?_)
  split_ifs
  · exact centerCentralizer_le_of_maximal_abelian hA (hg i)
  · exact bot_le

private theorem relIndex_chainSup {G : Type*} [Group G] {Q : Subgroup G} {t : ℕ}
    (g : Fin t → G) (k : ℕ) (hk : k ≤ t) :
    Q.relIndex (chainSup Q g k) =
      ∏ j : Fin k, (chainSup Q g j.1).relIndex (chainSup Q g (j.1 + 1)) := by
  induction k with
  | zero =>
    rw [chainSup_zero, Subgroup.relIndex_self, Finset.prod_eq_one (fun j _ ↦ j.elim0)]
  | succ k ih =>
    have hk_le : k ≤ t := Nat.le_of_succ_le hk
    have h1 : Q ≤ chainSup Q g k := le_chainSup Q g k
    have h2 : chainSup Q g k ≤ chainSup Q g (k + 1) := chainSup_mono Q g (Nat.le_succ k)
    rw [← Subgroup.relIndex_mul_relIndex _ _ _ h1 h2, ih hk_le, Fin.prod_univ_castSucc]
    simp

private theorem exists_irredundant_chain_aux {G : Type*} [Group G] [Finite G] {A : Subgroup G}
    (hA : Maximal (fun H : Subgroup G ↦ IsMulCommutative ↥H) A) :
    ∀ (m : ℕ) (Q : Subgroup G), Q ≤ A → Q.relIndex A = m →
      ∃ (t : ℕ) (g : Fin t → G),
        (∀ i, g i ∈ A ∧ g i ∉ Q) ∧
        A = chainSup Q g t ∧
        ∀ k : Fin t, g k ∉ chainSup Q g k.1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro Q hQA hm
    by_cases hEq : Q = A
    · refine ⟨0, Fin.elim0, fun i ↦ i.elim0, ?_, fun k ↦ k.elim0⟩
      rw [chainSup_zero, hEq]
    · have hlt : Q < A := lt_of_le_of_ne hQA hEq
      obtain ⟨x, hxA, hxQ⟩ := IsConcreteLE.exists_of_lt hlt
      let Q' : Subgroup G := Q ⊔ centerCentralizer G x
      have hQQ' : Q ≤ Q' := le_sup_left
      have hxQ' : x ∈ Q' := Subgroup.mem_sup_right (self_mem_centerCentralizer x)
      have hQ_lt_Q' : Q < Q' := lt_of_le_of_ne hQQ' fun h ↦ hxQ (h ▸ hxQ')
      have hQ'A : Q' ≤ A := sup_le hQA (centerCentralizer_le_of_maximal_abelian hA hxA)
      have hrel_mul : Q.relIndex Q' * Q'.relIndex A = Q.relIndex A :=
        Subgroup.relIndex_mul_relIndex Q Q' A hQQ' hQ'A
      have hQ'A_pos : 0 < Q'.relIndex A := by
        have hdvd : Q'.relIndex A ∣ Nat.card ↥A := Subgroup.relIndex_dvd_card Q' A
        exact Nat.pos_of_ne_zero fun h0 ↦ Nat.card_pos.ne' (eq_zero_of_zero_dvd (h0 ▸ hdvd))
      have hQQ'_gt_one : 1 < Q.relIndex Q' := by
        have hdvd : Q.relIndex Q' ∣ Nat.card ↥Q' := Subgroup.relIndex_dvd_card Q Q'
        have hpos : 0 < Q.relIndex Q' :=
          Nat.pos_of_ne_zero fun h0 ↦ Nat.card_pos.ne' (eq_zero_of_zero_dvd (h0 ▸ hdvd))
        have hne1 : Q.relIndex Q' ≠ 1 := fun h1 ↦
          hQ_lt_Q'.not_ge (Subgroup.relIndex_eq_one.mp h1)
        exact Nat.lt_of_le_of_ne hpos hne1.symm
      have hm_lt : Q'.relIndex A < m := by
        rw [← hm, ← hrel_mul]
        simpa [one_mul] using Nat.mul_lt_mul_of_pos_right hQQ'_gt_one hQ'A_pos
      obtain ⟨t', g', hg'_mem, hA_eq, hg'_irred⟩ := ih (Q'.relIndex A) hm_lt Q' hQ'A rfl
      refine ⟨t' + 1, Fin.cons x g', ?_, ?_, ?_⟩
      · refine Fin.cases ⟨hxA, hxQ⟩ fun j ↦ ?_
        exact ⟨(hg'_mem j).1, fun hjQ ↦ (hg'_mem j).2 (hQQ' hjQ)⟩
      · rw [chainSup_cons_succ]
        exact hA_eq
      · refine Fin.cases ?_ ?_
        · rw [Fin.val_zero, chainSup_zero]
          exact hxQ
        · intro j
          change g' j ∉ chainSup Q (Fin.cons x g') (j.1 + 1)
          rw [chainSup_cons_succ]
          exact hg'_irred j

private theorem exists_irredundant_centerCentralizer_chain {G : Type*} [Group G] [Finite G]
    {A : Subgroup G} (hA : Maximal (fun H : Subgroup G ↦ IsMulCommutative ↥H) A)
    (hZA_lt : Subgroup.center G < A) :
    ∃ (t : ℕ) (g : Fin t → G),
      1 ≤ t ∧
      (∀ i, g i ∈ A ∧ g i ∉ Subgroup.center G) ∧
      A = (⨆ i, centerCentralizer G (g i)) ∧
      A = (⨅ i, Subgroup.centralizer ({g i} : Set G)) ∧
      ∀ k : Fin t, g k ∉ chainSup (Subgroup.center G) g k.1 := by
  obtain ⟨t, g, hg_mem, hA_eq, hg_irred⟩ :=
    exists_irredundant_chain_aux hA ((Subgroup.center G).relIndex A)
      (Subgroup.center G) hZA_lt.le rfl
  have ht_pos : 1 ≤ t := by
    by_contra! ht0
    have ht_zero : t = 0 := Nat.lt_one_iff.mp ht0
    subst ht_zero
    rw [chainSup_zero] at hA_eq
    exact hZA_lt.ne hA_eq.symm
  have hA_sup : A = ⨆ i, centerCentralizer G (g i) := by
    rw [hA_eq, chainSup_self]
    have hZ_le_sup : Subgroup.center G ≤ ⨆ i, centerCentralizer G (g i) :=
      (center_le_centerCentralizer (g ⟨0, ht_pos⟩)).trans
        (le_iSup (fun j ↦ centerCentralizer G (g j)) ⟨0, ht_pos⟩)
    exact sup_of_le_right hZ_le_sup
  have hcommA : IsMulCommutative ↥A := hA.1
  have hcomm_factors : ∀ i j : Fin t, i ≠ j →
      ∀ x ∈ centerCentralizer G (g i), ∀ y ∈ centerCentralizer G (g j), x * y = y * x := by
    intro i j _ x hx y hy
    have hxA : x ∈ A := centerCentralizer_le_of_maximal_abelian hA (hg_mem i).1 hx
    have hyA : y ∈ A := centerCentralizer_le_of_maximal_abelian hA (hg_mem j).1 hy
    exact setLike_mul_comm hxA hyA
  have hprod : (A : Set G) = orderedSetProd (fun i ↦ centerCentralizer G (g i)) := by
    rw [orderedSetProd_eq_iSup_of_pairwise_comm _ hcomm_factors, ← hA_sup]
  have hA_inf : A = ⨅ i, Subgroup.centralizer ({g i} : Set G) :=
    (maximal_abelian_iff_eq_iInf_of_eq_orderedSetProd hprod).mp hA
  exact ⟨t, g, ht_pos, hg_mem, hA_sup, hA_inf, hg_irred⟩

private theorem exists_mem_not_mem_center_of_maximal_abelian {G : Type*} [Group G]
    (hnc : ¬ IsMulCommutative G) {A : Subgroup G}
    (hA : Maximal (fun H : Subgroup G ↦ IsMulCommutative ↥H) A) :
    ∃ x ∈ A, x ∉ Subgroup.center G := by
  by_contra! hsubZ
  have hAZ : A = Subgroup.center G := le_antisymm hsubZ (center_le_of_maximal_abelian hA)
  have hZ_ne_top : Subgroup.center G ≠ ⊤ := fun htop ↦
    hnc (Subgroup.center_eq_top_iff.mp htop)
  obtain ⟨g, hgZ⟩ : ∃ g : G, g ∉ Subgroup.center G := by
    by_contra! hall
    exact hZ_ne_top ((Subgroup.eq_top_iff' (H := Subgroup.center G)).mpr hall)
  have hcommA : IsMulCommutative ↥A := hA.1
  have hg_cent : A ≤ Subgroup.centralizer ({g} : Set G) := fun x hx ↦
    Subgroup.center_le_centralizer {g} (hAZ ▸ hx)
  have hsup_comm : IsMulCommutative ↥(A ⊔ Subgroup.zpowers g) := by
    rw [← Subgroup.closure_eq A, Subgroup.zpowers_eq_closure, ← Subgroup.closure_union]
    refine Subgroup.isMulCommutative_closure ?_
    intro x hx y hy _
    rcases hx with hxA | rfl <;> rcases hy with hyA | rfl
    · exact setLike_mul_comm hxA hyA
    · exact Subgroup.mem_centralizer_singleton_iff.mp (hg_cent hxA)
    · exact (Subgroup.mem_centralizer_singleton_iff.mp (hg_cent hyA)).symm
    · rfl
  have hgA : g ∈ A := hA.2 hsup_comm le_sup_left
    (Subgroup.mem_sup_right (Subgroup.mem_zpowers g))
  exact hgZ (hAZ ▸ hgA)

private theorem exists_isGreatest_prime_pow_of_subset {p B : ℕ} {S : Set ℕ}
    (hne : S.Nonempty) (hbdd : ∀ k ∈ S, k ≤ B)
    (hpow : ∀ k ∈ S, ∃ m : ℕ, 1 ≤ m ∧ k = p ^ m) :
    ∃ m : ℕ, 1 ≤ m ∧ IsGreatest S (p ^ m) := by
  classical
  have hfin : S.Finite := (Set.finite_Iic B).subset fun k hk ↦ hbdd k hk
  let T : Finset ℕ := hfin.toFinset
  have hT_ne : T.Nonempty := by
    rcases hne with ⟨k, hk⟩
    exact ⟨k, hfin.mem_toFinset.mpr hk⟩
  let M : ℕ := T.max' hT_ne
  have hM_mem : M ∈ S := hfin.mem_toFinset.mp (T.max'_mem hT_ne)
  have hM_greatest : IsGreatest S M := by
    refine ⟨hM_mem, fun k hk ↦ T.le_max' k (hfin.mem_toFinset.mpr hk)⟩
  rcases hpow M hM_mem with ⟨m, hm1, hmEq⟩
  exact ⟨m, hm1, hmEq ▸ hM_greatest⟩

private theorem prime_pow_exponent_pos_of_hl {p : ℕ} {G : Type*} [Group G]
    {Z₀ : Subgroup G} {l : ℕ}
    (hmem : ∃ Z ∈ centerCentralizerSet G, p ^ l = Z₀.relIndex Z)
    (hZ₀ : Z₀ ≤ Subgroup.center G) : 1 ≤ l := by
  rcases hmem with ⟨Z, hZ, hlEq⟩
  rw [mem_centerCentralizerSet_iff] at hZ
  rcases hZ with ⟨g, hgZ, rfl⟩
  have hnot : ¬ centerCentralizer G g ≤ Z₀ := fun hle ↦
    hgZ (hZ₀ (hle (self_mem_centerCentralizer g)))
  have hne1 : Z₀.relIndex (centerCentralizer G g) ≠ 1 := fun h1 ↦
    hnot (Subgroup.relIndex_eq_one.mp h1)
  by_contra! hl0
  have hl_zero : l = 0 := Nat.lt_one_iff.mp hl0
  rw [hl_zero, pow_zero] at hlEq
  exact hne1 hlEq.symm

private theorem prime_pow_exponent_pos_of_hb {p : ℕ} {G : Type*} [Group G]
    {b : ℕ} (hmem : ∃ x : G, x ∉ Subgroup.center G ∧
      p ^ b = (Subgroup.centralizer ({x} : Set G)).index) : 1 ≤ b := by
  rcases hmem with ⟨x, hxZ, hbEq⟩
  have hne_top : Subgroup.centralizer ({x} : Set G) ≠ ⊤ := by
    intro htop
    apply hxZ
    rw [Subgroup.mem_center_iff]
    intro g
    have hg : g ∈ Subgroup.centralizer ({x} : Set G) := htop ▸ Subgroup.mem_top g
    exact Subgroup.mem_centralizer_singleton_iff.mp hg
  have hne1 : (Subgroup.centralizer ({x} : Set G)).index ≠ 1 := fun h1 ↦
    hne_top (Subgroup.index_eq_one.mp h1)
  by_contra! hb0
  have hb_zero : b = 0 := Nat.lt_one_iff.mp hb0
  rw [hb_zero, pow_zero] at hbEq
  exact hne1 hbEq.symm

/-! ### 2. Existence of the Extremal `p`-Power Invariants -/

/-- For a nonabelian finite `p`-group `G` and maximal abelian subgroup `A`, the local invariants
`n, l, b, a ≥ 1` exist as prime-power indices and greatest elements over
`centerCentralizerSetWithin G A` and `A \ Subgroup.center G`. -/
theorem exists_isGreatest_centerCentralizer_and_centralizer_index {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G) (hnc : ¬ IsMulCommutative G)
    {A : Subgroup G} (hA : Maximal (fun H : Subgroup G ↦ IsMulCommutative ↥H) A) :
    ∃ (n l b a : ℕ), 1 ≤ n ∧ 1 ≤ l ∧ 1 ≤ b ∧ 1 ≤ a ∧
      (Subgroup.center G).index = p ^ n ∧
      IsGreatest { k : ℕ | ∃ Z ∈ centerCentralizerSetWithin G A,
        k = (Subgroup.center G).relIndex Z } (p ^ l) ∧
      IsGreatest { k : ℕ | ∃ x ∈ A, x ∉ Subgroup.center G ∧
        k = (Subgroup.centralizer ({x} : Set G)).index } (p ^ b) ∧
      (Subgroup.center G).relIndex A = p ^ a := by
  obtain ⟨x₀, hx₀A, hx₀Z⟩ := exists_mem_not_mem_center_of_maximal_abelian hnc hA
  obtain ⟨n, hn⟩ := hG.index (Subgroup.center G)
  have hn_pos : 1 ≤ n := by
    have hne1 : (Subgroup.center G).index ≠ 1 := fun h1 ↦
      hnc (Subgroup.center_eq_top_iff.mp (Subgroup.index_eq_one.mp h1))
    by_contra! hn0
    rw [Nat.lt_one_iff.mp hn0, pow_zero] at hn
    exact hne1 hn
  obtain ⟨a, ha⟩ := relIndex_eq_prime_pow hG (Subgroup.center G) A
  have ha_pos : 1 ≤ a := by
    have hne1 : (Subgroup.center G).relIndex A ≠ 1 := fun h1 ↦
      hx₀Z (Subgroup.relIndex_eq_one.mp h1 hx₀A)
    by_contra! ha0
    rw [Nat.lt_one_iff.mp ha0, pow_zero] at ha
    exact hne1 ha
  let S₁ : Set ℕ := { k : ℕ | ∃ Z ∈ centerCentralizerSetWithin G A,
    k = (Subgroup.center G).relIndex Z }
  have hS₁_ne : S₁.Nonempty := by
    refine ⟨(Subgroup.center G).relIndex (centerCentralizer G x₀), ?_⟩
    refine ⟨centerCentralizer G x₀, ?_, rfl⟩
    rw [centerCentralizerSetWithin_eq_image hA]
    exact ⟨x₀, hx₀A, hx₀Z, rfl⟩
  have hS₁_bdd : ∀ k ∈ S₁, k ≤ Nat.card G := by
    rintro k ⟨Z, _, rfl⟩
    have hdvd : (Subgroup.center G).relIndex Z ∣ Nat.card G :=
      dvd_trans (Subgroup.relIndex_dvd_card (Subgroup.center G) Z)
        (Subgroup.card_subgroup_dvd_card Z)
    exact Nat.le_of_dvd Nat.card_pos hdvd
  have hS₁_pow : ∀ k ∈ S₁, ∃ m : ℕ, 1 ≤ m ∧ k = p ^ m := by
    rintro k ⟨Z, hZ, rfl⟩
    rcases relIndex_eq_prime_pow hG (Subgroup.center G) Z with ⟨m, hm⟩
    have hm1 : 1 ≤ m :=
      prime_pow_exponent_pos_of_hl
        ⟨Z, (mem_centerCentralizerSetWithin_iff.mp hZ).1, hm.symm⟩ le_rfl
    exact ⟨m, hm1, hm⟩
  obtain ⟨l, hl1, hl⟩ := exists_isGreatest_prime_pow_of_subset hS₁_ne hS₁_bdd hS₁_pow
  let S₂ : Set ℕ := { k : ℕ | ∃ x ∈ A, x ∉ Subgroup.center G ∧
    k = (Subgroup.centralizer ({x} : Set G)).index }
  have hS₂_ne : S₂.Nonempty :=
    ⟨(Subgroup.centralizer ({x₀} : Set G)).index, x₀, hx₀A, hx₀Z, rfl⟩
  have hS₂_bdd : ∀ k ∈ S₂, k ≤ Nat.card G := by
    rintro k ⟨x, _, _, rfl⟩
    exact Nat.le_of_dvd Nat.card_pos
      (Subgroup.index_dvd_card (Subgroup.centralizer ({x} : Set G)))
  have hS₂_pow : ∀ k ∈ S₂, ∃ m : ℕ, 1 ≤ m ∧ k = p ^ m := by
    rintro k ⟨x, _, hxZ, rfl⟩
    rcases hG.index (Subgroup.centralizer ({x} : Set G)) with ⟨m, hm⟩
    have hm1 : 1 ≤ m := prime_pow_exponent_pos_of_hb ⟨x, hxZ, hm.symm⟩
    exact ⟨m, hm1, hm⟩
  obtain ⟨b, hb1, hb⟩ := exists_isGreatest_prime_pow_of_subset hS₂_ne hS₂_bdd hS₂_pow
  exact ⟨n, l, b, a, hn_pos, hl1, hb1, ha_pos, hn, hl, hb, ha⟩

/-- Global counterpart of `exists_isGreatest_centerCentralizer_and_centralizer_index` over
`centerCentralizerSet G` and `G \ Subgroup.center G`. -/
theorem exists_isGreatest_centerCentralizerSet_and_centralizer_index {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G) (hnc : ¬ IsMulCommutative G)
    {A : Subgroup G} (hA : Maximal (fun H : Subgroup G ↦ IsMulCommutative ↥H) A) :
    ∃ (n l b a : ℕ), 1 ≤ n ∧ 1 ≤ l ∧ 1 ≤ b ∧ 1 ≤ a ∧
      (Subgroup.center G).index = p ^ n ∧
      IsGreatest { k : ℕ | ∃ Z ∈ centerCentralizerSet G,
        k = (Subgroup.center G).relIndex Z } (p ^ l) ∧
      IsGreatest { k : ℕ | ∃ x : G, x ∉ Subgroup.center G ∧
        k = (Subgroup.centralizer ({x} : Set G)).index } (p ^ b) ∧
      (Subgroup.center G).relIndex A = p ^ a := by
  obtain ⟨x₀, hx₀A, hx₀Z⟩ := exists_mem_not_mem_center_of_maximal_abelian hnc hA
  obtain ⟨n, hn⟩ := hG.index (Subgroup.center G)
  have hn_pos : 1 ≤ n := by
    have hne1 : (Subgroup.center G).index ≠ 1 := fun h1 ↦
      hnc (Subgroup.center_eq_top_iff.mp (Subgroup.index_eq_one.mp h1))
    by_contra! hn0
    rw [Nat.lt_one_iff.mp hn0, pow_zero] at hn
    exact hne1 hn
  obtain ⟨a, ha⟩ := relIndex_eq_prime_pow hG (Subgroup.center G) A
  have ha_pos : 1 ≤ a := by
    have hne1 : (Subgroup.center G).relIndex A ≠ 1 := fun h1 ↦
      hx₀Z (Subgroup.relIndex_eq_one.mp h1 hx₀A)
    by_contra! ha0
    rw [Nat.lt_one_iff.mp ha0, pow_zero] at ha
    exact hne1 ha
  let S₁ : Set ℕ := { k : ℕ | ∃ Z ∈ centerCentralizerSet G,
    k = (Subgroup.center G).relIndex Z }
  have hS₁_ne : S₁.Nonempty := by
    refine ⟨(Subgroup.center G).relIndex (centerCentralizer G x₀),
      centerCentralizer G x₀, ?_, rfl⟩
    exact mem_centerCentralizerSet_iff.mpr ⟨x₀, hx₀Z, rfl⟩
  have hS₁_bdd : ∀ k ∈ S₁, k ≤ Nat.card G := by
    rintro k ⟨Z, _, rfl⟩
    have hdvd : (Subgroup.center G).relIndex Z ∣ Nat.card G :=
      dvd_trans (Subgroup.relIndex_dvd_card (Subgroup.center G) Z)
        (Subgroup.card_subgroup_dvd_card Z)
    exact Nat.le_of_dvd Nat.card_pos hdvd
  have hS₁_pow : ∀ k ∈ S₁, ∃ m : ℕ, 1 ≤ m ∧ k = p ^ m := by
    rintro k ⟨Z, hZ, rfl⟩
    rcases relIndex_eq_prime_pow hG (Subgroup.center G) Z with ⟨m, hm⟩
    have hm1 : 1 ≤ m := prime_pow_exponent_pos_of_hl ⟨Z, hZ, hm.symm⟩ le_rfl
    exact ⟨m, hm1, hm⟩
  obtain ⟨l, hl1, hl⟩ := exists_isGreatest_prime_pow_of_subset hS₁_ne hS₁_bdd hS₁_pow
  let S₂ : Set ℕ := { k : ℕ | ∃ x : G, x ∉ Subgroup.center G ∧
    k = (Subgroup.centralizer ({x} : Set G)).index }
  have hS₂_ne : S₂.Nonempty := ⟨(Subgroup.centralizer ({x₀} : Set G)).index, x₀, hx₀Z, rfl⟩
  have hS₂_bdd : ∀ k ∈ S₂, k ≤ Nat.card G := by
    rintro k ⟨x, _, rfl⟩
    exact Nat.le_of_dvd Nat.card_pos
      (Subgroup.index_dvd_card (Subgroup.centralizer ({x} : Set G)))
  have hS₂_pow : ∀ k ∈ S₂, ∃ m : ℕ, 1 ≤ m ∧ k = p ^ m := by
    rintro k ⟨x, hxZ, rfl⟩
    rcases hG.index (Subgroup.centralizer ({x} : Set G)) with ⟨m, hm⟩
    have hm1 : 1 ≤ m := prime_pow_exponent_pos_of_hb ⟨x, hxZ, hm.symm⟩
    exact ⟨m, hm1, hm⟩
  obtain ⟨b, hb1, hb⟩ := exists_isGreatest_prime_pow_of_subset hS₂_ne hS₂_bdd hS₂_pow
  exact ⟨n, l, b, a, hn_pos, hl1, hb1, ha_pos, hn, hl, hb, ha⟩

/-! ### 3. Theorem `\label{threeia}` (Local Lower Bound) -/

/-- Integer-multiplication form of Theorem `\label{threeia}`: under the local extremal hypotheses
on `A`, `n ≤ (b + l) * a`. -/
theorem mul_le_of_local_bound {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) {A : Subgroup G}
    (hA : Maximal (fun H : Subgroup G ↦ IsMulCommutative ↥H) A) {n l b a : ℕ}
    (hn : (Subgroup.center G).index = p ^ n)
    (hl : IsGreatest { k : ℕ | ∃ Z ∈ centerCentralizerSetWithin G A,
      k = (Subgroup.center G).relIndex Z } (p ^ l))
    (hb : IsGreatest { k : ℕ | ∃ x ∈ A, x ∉ Subgroup.center G ∧
      k = (Subgroup.centralizer ({x} : Set G)).index } (p ^ b))
    (ha : (Subgroup.center G).relIndex A = p ^ a) :
    n ≤ (b + l) * a := by
  have hp_gt1 : 1 < p := (Fact.out : p.Prime).one_lt
  obtain ⟨x₀, hx₀A, hx₀Z, _⟩ := hb.1
  have hZA_lt : Subgroup.center G < A :=
    lt_of_le_of_ne (center_le_of_maximal_abelian hA) fun h ↦ hx₀Z (h ▸ hx₀A)
  obtain ⟨t, g, _, hg_mem, hA_sup, hA_inf, hg_irred⟩ :=
    exists_irredundant_centerCentralizer_chain hA hZA_lt
  have hA_idx : A.index ≤ p ^ (b * t) := by
    calc A.index
        = (⨅ i : Fin t, Subgroup.centralizer ({g i} : Set G)).index := by rw [hA_inf]
      _ ≤ ∏ i : Fin t, (Subgroup.centralizer ({g i} : Set G)).index := Subgroup.index_iInf_le _
      _ ≤ ∏ _ : Fin t, p ^ b := by
          refine Finset.prod_le_prod fun i _ ↦ ?_
          exact hb.2 ⟨g i, (hg_mem i).1, (hg_mem i).2, rfl⟩
      _ = (p ^ b) ^ t := by simp
      _ = p ^ (b * t) := (pow_mul p b t).symm
  have h_chain_step_le : ∀ k : Fin t,
      (chainSup (Subgroup.center G) g k.1).relIndex (chainSup (Subgroup.center G) g (k.1 + 1)) ≤
        p ^ l := by
    intro k
    have hPk_le : chainSup (Subgroup.center G) g k.1 ≤ A :=
      chainSup_le_of_le hA (center_le_of_maximal_abelian hA) (fun i ↦ (hg_mem i).1) k.1
    have hZk_le : centerCentralizer G (g k) ≤ A :=
      centerCentralizer_le_of_maximal_abelian hA (hg_mem k).1
    have hZ_le_Pk : Subgroup.center G ≤ chainSup (Subgroup.center G) g k.1 :=
      le_chainSup (Subgroup.center G) g k.1
    have h_rel_eq : (chainSup (Subgroup.center G) g k.1).relIndex
          (chainSup (Subgroup.center G) g (k.1 + 1)) =
        (chainSup (Subgroup.center G) g k.1).relIndex (centerCentralizer G (g k)) := by
      rw [chainSup_succ]
      exact relIndex_sup_of_le_isMulCommutative hA.1 hPk_le hZk_le
    have h_rel_le : (chainSup (Subgroup.center G) g k.1).relIndex (centerCentralizer G (g k)) ≤
        (Subgroup.center G).relIndex (centerCentralizer G (g k)) := by
      refine Subgroup.relIndex_le_of_le_left hZ_le_Pk ?_
      have hdvd : (Subgroup.center G).relIndex (centerCentralizer G (g k)) ∣
          Nat.card ↥(centerCentralizer G (g k)) :=
        Subgroup.relIndex_dvd_card (Subgroup.center G) (centerCentralizer G (g k))
      exact fun h0 ↦ Nat.card_pos.ne' (eq_zero_of_zero_dvd (h0 ▸ hdvd))
    have hZk_mem : centerCentralizer G (g k) ∈ centerCentralizerSetWithin G A := by
      rw [centerCentralizerSetWithin_eq_image hA]
      exact ⟨g k, (hg_mem k).1, (hg_mem k).2, rfl⟩
    exact h_rel_eq ▸ h_rel_le.trans (hl.2 ⟨centerCentralizer G (g k), hZk_mem, rfl⟩)
  have h_chain_step_ge : ∀ k : Fin t,
      p ≤ (chainSup (Subgroup.center G) g k.1).relIndex
        (chainSup (Subgroup.center G) g (k.1 + 1)) := by
    intro k
    refine prime_le_relIndex_of_not_le hG fun hle ↦ ?_
    have hgk_mem : g k ∈ chainSup (Subgroup.center G) g (k.1 + 1) := by
      rw [chainSup_succ]
      exact Subgroup.mem_sup_right (self_mem_centerCentralizer (g k))
    exact hg_irred k (hle hgk_mem)
  have hA_rel_eq : (Subgroup.center G).relIndex A =
      ∏ j : Fin t, (chainSup (Subgroup.center G) g j.1).relIndex
        (chainSup (Subgroup.center G) g (j.1 + 1)) := by
    have hA_chain : A = chainSup (Subgroup.center G) g t := by
      rw [chainSup_self, ← hA_sup]
      exact (sup_of_le_right (center_le_of_maximal_abelian hA)).symm
    exact hA_chain ▸ relIndex_chainSup g t le_rfl
  have hA_rel_le : (Subgroup.center G).relIndex A ≤ p ^ (l * t) := by
    calc (Subgroup.center G).relIndex A
        = ∏ j : Fin t, (chainSup (Subgroup.center G) g j.1).relIndex
            (chainSup (Subgroup.center G) g (j.1 + 1)) := hA_rel_eq
      _ ≤ ∏ _ : Fin t, p ^ l := Finset.prod_le_prod fun j _ ↦ h_chain_step_le j
      _ = (p ^ l) ^ t := by simp
      _ = p ^ (l * t) := (pow_mul p l t).symm
  have h_pow_n_le : p ^ n ≤ p ^ ((b + l) * t) := by
    calc p ^ n
        = (Subgroup.center G).index := hn.symm
      _ = (Subgroup.center G).relIndex A * A.index :=
          (Subgroup.relIndex_mul_index (center_le_of_maximal_abelian hA)).symm
      _ ≤ p ^ (l * t) * p ^ (b * t) := Nat.mul_le_mul hA_rel_le hA_idx
      _ = p ^ (l * t + b * t) := (pow_add p (l * t) (b * t)).symm
      _ = p ^ ((b + l) * t) := by rw [add_mul, add_comm (l * t) (b * t)]
  have hn_le_bt : n ≤ (b + l) * t := (Nat.pow_le_pow_iff_right hp_gt1).mp h_pow_n_le
  have h_pow_t_le : p ^ t ≤ p ^ a := by
    calc p ^ t
        = ∏ _ : Fin t, p := by simp
      _ ≤ ∏ j : Fin t, (chainSup (Subgroup.center G) g j.1).relIndex
            (chainSup (Subgroup.center G) g (j.1 + 1)) :=
          Finset.prod_le_prod fun j _ ↦ h_chain_step_ge j
      _ = (Subgroup.center G).relIndex A := hA_rel_eq.symm
      _ = p ^ a := ha
  have ht_le_a : t ≤ a := (Nat.pow_le_pow_iff_right hp_gt1).mp h_pow_t_le
  exact hn_le_bt.trans (Nat.mul_le_mul_left (b + l) ht_le_a)

/-- Theorem (`\label{threeia}`): for a maximal abelian subgroup `A` of a finite `p`-group `G`,
`|A : Z(G)| = p^a` satisfies `a ≥ n / (b + l)` in terms of the `A`-local invariants `p^l` and
`p^b`. -/
theorem lower_bound_maximal_abelian_local {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) {A : Subgroup G}
    (hA : Maximal (fun H : Subgroup G ↦ IsMulCommutative ↥H) A) {n l b a : ℕ}
    (hn : (Subgroup.center G).index = p ^ n)
    (hl : IsGreatest { k : ℕ | ∃ Z ∈ centerCentralizerSetWithin G A,
      k = (Subgroup.center G).relIndex Z } (p ^ l))
    (hb : IsGreatest { k : ℕ | ∃ x ∈ A, x ∉ Subgroup.center G ∧
      k = (Subgroup.centralizer ({x} : Set G)).index } (p ^ b))
    (ha : (Subgroup.center G).relIndex A = p ^ a) :
    (n : ℝ) / ((b : ℝ) + (l : ℝ)) ≤ (a : ℝ) := by
  have hl_pos : 1 ≤ l := by
    rcases hl.1 with ⟨Z, hZ, hlEq⟩
    exact prime_pow_exponent_pos_of_hl
      ⟨Z, (mem_centerCentralizerSetWithin_iff.mp hZ).1, hlEq⟩ le_rfl
  have hb_pos : 1 ≤ b := by
    rcases hb.1 with ⟨x, _, hxZ, hbEq⟩
    exact prime_pow_exponent_pos_of_hb ⟨x, hxZ, hbEq⟩
  have hbl_pos : (0 : ℝ) < (b : ℝ) + (l : ℝ) := by
    have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hb_pos)
    have hlR : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hl_pos)
    exact add_pos hbR hlR
  rw [div_le_iff₀ hbl_pos]
  have hnat : n ≤ a * (b + l) := by
    rw [mul_comm]
    exact mul_le_of_local_bound hG hA hn hl hb ha
  have hcast : (n : ℝ) ≤ ((a * (b + l) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
  simpa [Nat.cast_mul, Nat.cast_add] using hcast

/-! ### 4. Theorem `\label{main}` (Global Lower Bound) -/

/-- Theorem (`\label{main}`): for a maximal abelian subgroup `A` of a finite `p`-group `G`,
`|A : Z(G)| = p^a` satisfies `a ≥ n / (b + l)` in terms of the global invariants `p^l` and `p^b`,
deduced directly from Theorem `\label{threeia}`. -/
theorem lower_bound_maximal_abelian {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) {A : Subgroup G}
    (hA : Maximal (fun H : Subgroup G ↦ IsMulCommutative ↥H) A) {n l b a : ℕ}
    (hn : (Subgroup.center G).index = p ^ n)
    (hl : IsGreatest { k : ℕ | ∃ Z ∈ centerCentralizerSet G,
      k = (Subgroup.center G).relIndex Z } (p ^ l))
    (hb : IsGreatest { k : ℕ | ∃ x : G, x ∉ Subgroup.center G ∧
      k = (Subgroup.centralizer ({x} : Set G)).index } (p ^ b))
    (ha : (Subgroup.center G).relIndex A = p ^ a) :
    (n : ℝ) / ((b : ℝ) + (l : ℝ)) ≤ (a : ℝ) := by
  have hp_gt1 : 1 < p := (Fact.out : p.Prime).one_lt
  obtain ⟨x_glob, hx_glob, _⟩ := hb.1
  have hnc : ¬ IsMulCommutative G := fun hcomm ↦
    hx_glob (Subgroup.center_eq_top_iff.mpr hcomm ▸ Subgroup.mem_top x_glob)
  obtain ⟨n', l', b', a', _, hl'_pos, hb'_pos, _, hn', hl', hb', ha'⟩ :=
    exists_isGreatest_centerCentralizer_and_centralizer_index hG hnc hA
  have hn_eq : n' = n := (Nat.pow_right_injective hp_gt1) (hn'.symm.trans hn)
  have ha_eq : a' = a := (Nat.pow_right_injective hp_gt1) (ha'.symm.trans ha)
  subst hn_eq
  subst ha_eq
  have hl'_le_l : l' ≤ l := by
    rcases hl'.1 with ⟨Z, hZ, hZ_eq⟩
    have hZ_glob : p ^ l' ∈ { k : ℕ | ∃ Z ∈ centerCentralizerSet G,
        k = (Subgroup.center G).relIndex Z } :=
      ⟨Z, (mem_centerCentralizerSetWithin_iff.mp hZ).1, hZ_eq⟩
    exact (Nat.pow_le_pow_iff_right hp_gt1).mp (hl.2 hZ_glob)
  have hb'_le_b : b' ≤ b := by
    rcases hb'.1 with ⟨x, _, hxZ, hx_eq⟩
    have hx_glob' : p ^ b' ∈ { k : ℕ | ∃ x : G, x ∉ Subgroup.center G ∧
        k = (Subgroup.centralizer ({x} : Set G)).index } :=
      ⟨x, hxZ, hx_eq⟩
    exact (Nat.pow_le_pow_iff_right hp_gt1).mp (hb.2 hx_glob')
  have hmul : n' ≤ (b + l) * a' := by
    have hlocal := mul_le_of_local_bound hG hA hn' hl' hb' ha'
    exact hlocal.trans (Nat.mul_le_mul_right a' (Nat.add_le_add hb'_le_b hl'_le_l))
  have hl_pos : 1 ≤ l := Nat.le_trans hl'_pos hl'_le_l
  have hb_pos : 1 ≤ b := Nat.le_trans hb'_pos hb'_le_b
  have hbl_pos : (0 : ℝ) < (b : ℝ) + (l : ℝ) := by
    have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hb_pos)
    have hlR : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hl_pos)
    exact add_pos hbR hlR
  rw [div_le_iff₀ hbl_pos]
  have hnat : n' ≤ a' * (b + l) := by
    rw [mul_comm]
    exact hmul
  have hcast : (n' : ℝ) ≤ ((a' * (b + l) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
  simpa [Nat.cast_mul, Nat.cast_add] using hcast

/-! ### 5. Joint Non-Vacuity Witness on `DihedralGroup 4` -/

/-- Joint non-vacuity witness on `G = DihedralGroup 4` (`p = 2`) with maximal abelian subgroup
`A = Subgroup.zpowers (DihedralGroup.r 1)`, verifying all hypotheses of
`lower_bound_maximal_abelian` with `n = 2`, `l = 1`, `b = 1`, `a = 1`, and `2 / (1 + 1) ≤ 1`. -/
theorem dihedralGroup_four_witness :
    let G := DihedralGroup 4
    let A : Subgroup G := Subgroup.zpowers (DihedralGroup.r 1)
    IsPGroup 2 G ∧
      Maximal (fun H : Subgroup G ↦ IsMulCommutative ↥H) A ∧
      (Subgroup.center G).index = 2 ^ 2 ∧
      IsGreatest { k : ℕ | ∃ Z ∈ centerCentralizerSet G,
        k = (Subgroup.center G).relIndex Z } (2 ^ 1) ∧
      IsGreatest { k : ℕ | ∃ x : G, x ∉ Subgroup.center G ∧
        k = (Subgroup.centralizer ({x} : Set G)).index } (2 ^ 1) ∧
      (Subgroup.center G).relIndex A = 2 ^ 1 ∧
      ((2 : ℝ) / ((1 : ℝ) + (1 : ℝ)) ≤ (1 : ℝ)) := by
  intro G A
  have hcardG : Nat.card G = 8 := by
    dsimp [G]
    rw [DihedralGroup.nat_card]
  have hP : IsPGroup 2 G := IsPGroup.of_card (n := 3) (by simpa using hcardG)
  have hcardA : Nat.card ↥A = 4 := by
    dsimp [A]
    rw [Nat.card_zpowers, DihedralGroup.orderOf_r_one]
  have hA_idx : A.index = 2 := by
    have hmul := Subgroup.index_mul_card A
    rw [hcardA, hcardG] at hmul
    omega
  have hnc : ¬ IsMulCommutative G := DihedralGroup.not_commutative (by decide) (by decide)
  have hA_max : Maximal (fun H : Subgroup G ↦ IsMulCommutative ↥H) A := by
    refine ⟨inferInstance, fun H hH hAH ↦ ?_⟩
    have hdvd : H.index ∣ A.index := Subgroup.index_dvd_of_le hAH
    rw [hA_idx] at hdvd
    have hH_ne_top : H ≠ ⊤ := by
      intro htop
      apply hnc
      refine ⟨⟨fun a b ↦ ?_⟩⟩
      exact congrArg Subtype.val
        (hH.is_comm.comm ⟨a, htop ▸ Subgroup.mem_top a⟩ ⟨b, htop ▸ Subgroup.mem_top b⟩)
    have hH_idx_ne1 : H.index ≠ 1 := fun h1 ↦ hH_ne_top (Subgroup.index_eq_one.mp h1)
    have hH_idx : H.index = 2 := by
      rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
      · exact False.elim (hH_idx_ne1 h1)
      · exact h2
    have hrel : A.relIndex H * H.index = A.index := Subgroup.relIndex_mul_index hAH
    rw [hH_idx, hA_idx] at hrel
    have hrel1 : A.relIndex H = 1 := by omega
    exact Subgroup.relIndex_eq_one.mp hrel1
  have hZ_eq : Subgroup.center G = Subgroup.zpowers (DihedralGroup.r 2) := by
    simpa [G, show (4 / 2 : ℕ) = 2 by decide] using
      DihedralGroup.center_eq_closure_of_even_ne_two (n := 4) (by decide) (by decide)
  have hcardZ : Nat.card ↥(Subgroup.center G) = 2 := by
    rw [hZ_eq, Nat.card_zpowers, DihedralGroup.orderOf_r]
    decide
  have hZ_idx : (Subgroup.center G).index = 2 ^ 2 := by
    have hmul := Subgroup.index_mul_card (Subgroup.center G)
    rw [hcardZ, hcardG] at hmul
    omega
  have hZ_rel_A : (Subgroup.center G).relIndex A = 2 ^ 1 := by
    have hmul := Subgroup.relIndex_mul_index (center_le_of_maximal_abelian hA_max)
    rw [hA_idx, hZ_idx] at hmul
    omega
  have hr1_nc : DihedralGroup.r 1 ∉ Subgroup.center G := by
    intro hr1
    rw [Subgroup.mem_center_iff] at hr1
    have heq := hr1 (DihedralGroup.sr 0)
    rw [DihedralGroup.sr_mul_r, DihedralGroup.r_mul_sr] at heq
    have h01 : (0 + 1 : ZMod 4) = 0 - 1 := DihedralGroup.sr.inj heq
    revert h01
    decide
  have h_noncentral_cards : ∀ x : G, x ∉ Subgroup.center G →
      Nat.card ↥(centerCentralizer G x) = 4 ∧
        Nat.card ↥(Subgroup.centralizer ({x} : Set G)) = 4 := by
    intro x hxZ
    have hZ_lt_Zx : Subgroup.center G < centerCentralizer G x :=
      lt_of_le_of_ne (center_le_centerCentralizer x) fun h ↦
        hxZ (h ▸ self_mem_centerCentralizer x)
    have h_card_Z_lt : 2 < Nat.card ↥(centerCentralizer G x) := by
      have hmul := Subgroup.relIndex_mul_card (H := Subgroup.center G)
        (K := centerCentralizer G x)
      rw [inf_of_le_left hZ_lt_Zx.le, hcardZ] at hmul
      have hne1 : (Subgroup.center G).relIndex (centerCentralizer G x) ≠ 1 := fun h1 ↦
        hZ_lt_Zx.not_ge (Subgroup.relIndex_eq_one.mp h1)
      have hpos : 0 < (Subgroup.center G).relIndex (centerCentralizer G x) := by
        have hdvd : (Subgroup.center G).relIndex (centerCentralizer G x) ∣
            Nat.card ↥(centerCentralizer G x) :=
          Subgroup.relIndex_dvd_card (Subgroup.center G) (centerCentralizer G x)
        exact Nat.pos_of_ne_zero fun h0 ↦ Nat.card_pos.ne' (eq_zero_of_zero_dvd (h0 ▸ hdvd))
      omega
    have hZx_le_Cx : centerCentralizer G x ≤ Subgroup.centralizer ({x} : Set G) :=
      centerCentralizer_le_centralizer x
    have h_card_le : Nat.card ↥(centerCentralizer G x) ≤
        Nat.card ↥(Subgroup.centralizer ({x} : Set G)) :=
      Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hZx_le_Cx)
    have hCx_ne_top : Subgroup.centralizer ({x} : Set G) ≠ ⊤ := by
      intro htop
      apply hxZ
      rw [Subgroup.mem_center_iff]
      intro y
      have hy : y ∈ Subgroup.centralizer ({x} : Set G) := htop ▸ Subgroup.mem_top y
      exact Subgroup.mem_centralizer_singleton_iff.mp hy
    have hCx_idx_gt1 : 1 < (Subgroup.centralizer ({x} : Set G)).index := by
      have hne1 : (Subgroup.centralizer ({x} : Set G)).index ≠ 1 := fun h1 ↦
        hCx_ne_top (Subgroup.index_eq_one.mp h1)
      have hpos : 0 < (Subgroup.centralizer ({x} : Set G)).index := Subgroup.index_pos
      omega
    have h_card_Cx_lt : Nat.card ↥(Subgroup.centralizer ({x} : Set G)) < 8 := by
      have hmul := Subgroup.index_mul_card (Subgroup.centralizer ({x} : Set G))
      rw [hcardG] at hmul
      have hpos : 0 < Nat.card ↥(Subgroup.centralizer ({x} : Set G)) := Nat.card_pos
      calc Nat.card ↥(Subgroup.centralizer ({x} : Set G))
          = 1 * Nat.card ↥(Subgroup.centralizer ({x} : Set G)) := (one_mul _).symm
        _ < (Subgroup.centralizer ({x} : Set G)).index *
              Nat.card ↥(Subgroup.centralizer ({x} : Set G)) :=
            Nat.mul_lt_mul_of_pos_right hCx_idx_gt1 hpos
        _ = 8 := hmul
    have h_dvd_four : ∀ d : ℕ, 2 < d → d < 8 → d ∣ 8 → d = 4 := by
      intro d hd2 hd8 hdvd
      rcases hdvd with ⟨k, hk⟩
      have hk_ne0 : k ≠ 0 := by
        intro hk0
        rw [hk0, mul_zero] at hk
        omega
      have hk_ne1 : k ≠ 1 := by
        intro hk1
        rw [hk1, mul_one] at hk
        omega
      have hk_lt3 : k < 3 := by
        by_contra! hk3
        have hmul9 : 3 * 3 ≤ d * k := Nat.mul_le_mul hd2 hk3
        omega
      have hk_eq : k = 2 := by omega
      subst hk_eq
      omega
    have h_dvd1 : Nat.card ↥(centerCentralizer G x) ∣ 8 :=
      hcardG ▸ Subgroup.card_subgroup_dvd_card (centerCentralizer G x)
    have h_dvd2 : Nat.card ↥(Subgroup.centralizer ({x} : Set G)) ∣ 8 :=
      hcardG ▸ Subgroup.card_subgroup_dvd_card (Subgroup.centralizer ({x} : Set G))
    exact ⟨h_dvd_four _ h_card_Z_lt (lt_of_le_of_lt h_card_le h_card_Cx_lt) h_dvd1,
      h_dvd_four _ (lt_of_lt_of_le h_card_Z_lt h_card_le) h_card_Cx_lt h_dvd2⟩
  have hl_eq : IsGreatest { k : ℕ | ∃ Z ∈ centerCentralizerSet G,
      k = (Subgroup.center G).relIndex Z } (2 ^ 1) := by
    refine ⟨⟨centerCentralizer G (DihedralGroup.r 1),
      mem_centerCentralizerSet_iff.mpr ⟨DihedralGroup.r 1, hr1_nc, rfl⟩, ?_⟩, ?_⟩
    · have hmul := Subgroup.relIndex_mul_card (H := Subgroup.center G)
        (K := centerCentralizer G (DihedralGroup.r 1))
      rw [inf_of_le_left (center_le_centerCentralizer _), hcardZ,
        (h_noncentral_cards _ hr1_nc).1] at hmul
      omega
    · rintro k ⟨Z, hZ, rfl⟩
      rw [mem_centerCentralizerSet_iff] at hZ
      rcases hZ with ⟨x, hxZ, rfl⟩
      have hmul := Subgroup.relIndex_mul_card (H := Subgroup.center G)
        (K := centerCentralizer G x)
      rw [inf_of_le_left (center_le_centerCentralizer x), hcardZ,
        (h_noncentral_cards x hxZ).1] at hmul
      omega
  have hb_eq : IsGreatest { k : ℕ | ∃ x : G, x ∉ Subgroup.center G ∧
      k = (Subgroup.centralizer ({x} : Set G)).index } (2 ^ 1) := by
    refine ⟨⟨DihedralGroup.r 1, hr1_nc, ?_⟩, ?_⟩
    · have hmul := Subgroup.index_mul_card (Subgroup.centralizer ({DihedralGroup.r 1} : Set G))
      rw [hcardG, (h_noncentral_cards _ hr1_nc).2] at hmul
      omega
    · rintro k ⟨x, hxZ, rfl⟩
      have hmul := Subgroup.index_mul_card (Subgroup.centralizer ({x} : Set G))
      rw [hcardG, (h_noncentral_cards x hxZ).2] at hmul
      omega
  refine ⟨hP, hA_max, hZ_idx, hl_eq, hb_eq, hZ_rel_A, ?_⟩
  simpa using lower_bound_maximal_abelian hP hA_max hZ_idx hl_eq hb_eq hZ_rel_A

end

end Papers.arxiv_2402_12221
