module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maurice Genevieva Almeida, Tarkeshwar
   Singh, "Some Results on Local Distance Antimagic Chromatic Number of Graphs",
   arXiv:2410.19674, https://arxiv.org/abs/2410.19674. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.Combinatorics.Ramsey.FriendshipGraph
public import PaperLib.Combinatorics.SimpleGraph.LocalDistanceAntimagic
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import PaperLib.Combinatorics.SimpleGraph.AdditiveColoring
import PaperLib.Combinatorics.StructuralDecomposition.Cograph
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Papers.arxiv_2410_19674.Join
import Papers.arxiv_2410_19674.MatricesAndBipartiteLex
import Papers.arxiv_2410_19674.PathLex

/-!
# Complete, Join, Wheel, Friendship, and Fan Lexicographic Products (`arXiv:2410.19674`)

Formalization of the lexicographic-product theorems at the end of Section 4 (`work1.tex` lines
765–827) of Almeida and Singh, *"Some Results on Local Distance Antimagic Chromatic Number of
Graphs"* (`arXiv:2410.19674`):

- `fanGraph`: the fan graph `T_m = P_m + K_1` (`work1.tex:818`).
- `top_lexProd_le_mul_of_isRegular` and `top_lexProd_bot_eq` (`work1.tex:765-780`):
  `χ_{ld}(K_m[H]) ≤ m * χ_{ld}(H)` for `r`-regular `H` of order `n ≥ 2` and `m ≥ 1`, and
  `χ_{ld}(K_m[K_n^c]) = m`.
- `lexijointhm_of_isRegular`, `lexijointhm_of_reversed_ineq`, and `lexijointhm_of_card_eq_two`
  (`work1.tex:782-791`): regular, non-regular reversed-labeling, and order-`2` bounds
  corresponding to `\label{lexijointhm}` (whose unrestricted non-regular statement depends
  strictly on the refuted `\label{jointhm1}` at `work1.tex:789` and is omitted as
  `DOWNSTREAM_OF_REFUTED`; see `README.md#formalization-notes`).
- `lexijoinK1` (`work1.tex:792-801`): `χ_{ld}((G + K_1)[K_n^c]) = 3` for every nonempty
  `r`-regular bipartite graph `G` with `r ≥ 1` and `n ≥ 2` (unconditionally deriving the valid
  inequality from `2 * r ≤ |V(G)|`).
- `wheel_lexProd_bot_eq_three` and `friendship_lexProd_bot_eq_three` (`work1.tex:804-810`):
  `χ_{ld}(W_m[K_n^c]) = 3` for even `m ≥ 4`, `n ≥ 2`, and `χ_{ld}(F_m[K_n^c]) = 3` for
  `m ≥ 2`, `n ≥ 2`.
- `join_K1_lexProd_bot_ge_four` (`work1.tex:812-817`): `4 ≤ χ_{ld}((G + K_1)[K_n^c])`
  when `G` has vertices `x, y` with `N_G(x) ⊂ N_G(y)` (generalizing the bipartite statement).
- `four_le_localDistanceAntimagicChromaticNumber_fanGraph_lexProd_bot` and
  `localDistanceAntimagicChromaticNumber_fanGraph_lexProd_bot_le_five` (`work1.tex:819-827`):
  `4 ≤ χ_{ld}(T_m[K_n^c]) ≤ 5` unconditionally for all `m ≥ 4` and `n ≥ 2`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open scoped Finset

namespace Papers.arxiv_2410_19674

open SimpleGraph

/-- The **fan graph** `T_m = P_m + K_1` (`work1.tex:818`), formed by joining all vertices of
`pathGraph m` to a single central vertex `⊤ : SimpleGraph (Fin 1)`. -/
abbrev fanGraph (m : ℕ) : SimpleGraph (Fin m ⊕ Fin 1) :=
  (pathGraph m).join (⊤ : SimpleGraph (Fin 1))

/-! ### 1. Generic Bijection, Degree-Sum, and Isomorphism Helpers -/

private lemma bijOn_Icc_of_injective_aux {V : Type*} [Fintype V] {f : V → ℕ}
    (hbnd : ∀ v : V, 1 ≤ f v ∧ f v ≤ Fintype.card V) (hinj : Function.Injective f) :
    Set.BijOn f Set.univ (Set.Icc 1 (Fintype.card V)) := by
  refine ⟨fun v _ ↦ hbnd v, hinj.injOn, fun c hc ↦ ?_⟩
  have himg : Finset.univ.image f = Finset.Icc 1 (Fintype.card V) := by
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
    · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_Icc.mpr (hbnd v)
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Nat.card_Icc]
      omega
  have hmem : c ∈ Finset.univ.image f := himg ▸ Finset.mem_Icc.mpr hc
  obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hmem
  exact ⟨v, Set.mem_univ v, hv⟩

private lemma two_mul_sum_Icc_one (n : ℕ) :
    2 * ∑ i ∈ Finset.Icc 1 n, i = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le n)), mul_add, ih]
    ring

private lemma two_mul_sum_fin_succ (n : ℕ) :
    2 * ∑ i : Fin n, (i.val + 1) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [mul_add, ih]
    ring

private lemma two_mul_sum_top_desc (m r : ℕ) (hr : r ≤ m) :
    2 * ∑ i ∈ Finset.Icc (m + 1 - r) m, i + r * (r - 1) = 2 * r * m := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hr' : r ≤ m := Nat.le_of_succ_le hr
    have hlo : m + 1 - (r + 1) = m - r := by omega
    have hsplit : Finset.Icc (m - r) m = insert (m - r) (Finset.Icc (m + 1 - r) m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : m - r ∉ Finset.Icc (m + 1 - r) m := by
      simp only [Finset.mem_Icc]; omega
    rw [hlo, hsplit, Finset.sum_insert hnot, mul_add]
    have ih' := ih hr'
    have hmul : (r + 1) * (r + 1 - 1) = r * (r - 1) + 2 * r := by
      cases r with
      | zero => simp
      | succ r => simp only [Nat.add_sub_cancel]; ring
    rw [hmul]
    zify [hr, hr'] at ih' ⊢
    linarith

private lemma two_mul_neighborSum_le_of_isRegular {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {r : ℕ} (hreg : H.IsRegularOfDegree r)
    {g : W → ℕ} (hg_inj : Function.Injective g)
    (hg_le : ∀ y : W, g y ≤ Fintype.card W) (x : W) :
    2 * H.neighborSum g x + r * (r - 1) ≤ 2 * r * Fintype.card W := by
  let m := Fintype.card W
  have hr_le : r ≤ m := by
    rw [← hreg x, ← H.card_neighborFinset_eq_degree]
    exact Finset.card_le_univ _
  let S : Finset ℕ := (H.neighborFinset x).image g
  let T : Finset ℕ := Finset.Icc (m + 1 - r) m
  have hS_sum : ∑ a ∈ S, a = H.neighborSum g x := by
    rw [neighborSum_def, Finset.sum_image (fun _ _ _ _ h ↦ hg_inj h)]
  have hS_card : S.card = r := by
    rw [Finset.card_image_of_injective _ hg_inj, H.card_neighborFinset_eq_degree, hreg x]
  have hT_card : T.card = r := by
    change (Finset.Icc (m + 1 - r) m).card = r
    rw [Nat.card_Icc]
    omega
  have hcard_eq : (S \ T).card = (T \ S).card := by
    have h1 := Finset.card_sdiff_add_card_inter S T
    have h2 := Finset.card_sdiff_add_card_inter T S
    rw [Finset.inter_comm] at h2
    omega
  have hS_sub : ∑ a ∈ S \ T, a ≤ (S \ T).card * (m - r) := by
    calc ∑ a ∈ S \ T, a
        ≤ ∑ _ ∈ S \ T, (m - r) := Finset.sum_le_sum fun a ha ↦ by
          obtain ⟨haS, haT⟩ := Finset.mem_sdiff.mp ha
          obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp haS
          have hy : g y ≤ m := hg_le y
          simp only [T, Finset.mem_Icc, not_and, not_le] at haT
          by_cases hlo : m + 1 - r ≤ g y
          · exact absurd hy (not_le.mpr (haT hlo))
          · omega
      _ = (S \ T).card * (m - r) := by rw [Finset.sum_const, smul_eq_mul]
  have hT_sub : (T \ S).card * (m + 1 - r) ≤ ∑ a ∈ T \ S, a := by
    calc (T \ S).card * (m + 1 - r)
        = ∑ _ ∈ T \ S, (m + 1 - r) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ a ∈ T \ S, a := Finset.sum_le_sum fun a ha ↦
          (Finset.mem_Icc.mp (Finset.mem_sdiff.mp ha).1).1
  have hle_sum : ∑ a ∈ S, a ≤ ∑ a ∈ T, a := by
    have h1 : ∑ a ∈ S \ T, a + ∑ a ∈ S ∩ T, a = ∑ a ∈ S, a := by
      simpa [Finset.sdiff_inter_self_left] using
        Finset.sum_sdiff (f := fun a ↦ a) (Finset.inter_subset_left : S ∩ T ⊆ S)
    have h2 : ∑ a ∈ T \ S, a + ∑ a ∈ S ∩ T, a = ∑ a ∈ T, a := by
      simpa [Finset.sdiff_inter_self_right] using
        Finset.sum_sdiff (f := fun a ↦ a) (Finset.inter_subset_right : S ∩ T ⊆ T)
    have hmid : ∑ a ∈ S \ T, a ≤ ∑ a ∈ T \ S, a := by
      have hmul : (S \ T).card * (m - r) ≤ (T \ S).card * (m + 1 - r) := by
        rw [hcard_eq]
        exact Nat.mul_le_mul_left _ (by omega)
      exact hS_sub.trans (hmul.trans hT_sub)
    omega
  have hT_eq := two_mul_sum_top_desc m r hr_le
  change 2 * ∑ i ∈ T, i + r * (r - 1) = 2 * r * m at hT_eq
  change 2 * H.neighborSum g x + r * (r - 1) ≤ 2 * r * m
  rw [← hS_sum]
  omega

private lemma le_two_mul_neighborSum_of_isRegular {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {r : ℕ} (hreg : H.IsRegularOfDegree r)
    {f : W → ℕ} (hf_inj : Function.Injective f) (hf_pos : ∀ u : W, 1 ≤ f u) (v : W) :
    r * (r + 1) ≤ 2 * H.neighborSum f v := by
  let S : Finset ℕ := (H.neighborFinset v).image f
  let T : Finset ℕ := Finset.Icc 1 r
  have hS_sum : ∑ a ∈ S, a = H.neighborSum f v := by
    rw [neighborSum_def, Finset.sum_image (fun _ _ _ _ h ↦ hf_inj h)]
  have hS_card : r ≤ S.card := by
    rw [Finset.card_image_of_injective _ hf_inj, H.card_neighborFinset_eq_degree, hreg v]
  have hT_card : T.card = r := by
    change (Finset.Icc 1 r).card = r
    rw [Nat.card_Icc]
    omega
  have hcard_le : (T \ S).card ≤ (S \ T).card := by
    have h1 := Finset.card_sdiff_add_card_inter S T
    have h2 := Finset.card_sdiff_add_card_inter T S
    rw [Finset.inter_comm] at h2
    omega
  have hT_sub : ∑ a ∈ T \ S, a ≤ (T \ S).card * r := by
    calc ∑ a ∈ T \ S, a
        ≤ ∑ _ ∈ T \ S, r := Finset.sum_le_sum fun a ha ↦
          (Finset.mem_Icc.mp (Finset.mem_sdiff.mp ha).1).2
      _ = (T \ S).card * r := by rw [Finset.sum_const, smul_eq_mul]
  have hS_sub : (S \ T).card * (r + 1) ≤ ∑ a ∈ S \ T, a := by
    calc (S \ T).card * (r + 1)
        = ∑ _ ∈ S \ T, (r + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ a ∈ S \ T, a := Finset.sum_le_sum fun a ha ↦ by
          obtain ⟨haS, haT⟩ := Finset.mem_sdiff.mp ha
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp haS
          have hu : 1 ≤ f u := hf_pos u
          simp only [T, Finset.mem_Icc, not_and, not_le] at haT
          exact haT hu
  have hsum_le : ∑ a ∈ T, a ≤ ∑ a ∈ S, a := by
    have h1 : ∑ a ∈ S \ T, a + ∑ a ∈ S ∩ T, a = ∑ a ∈ S, a := by
      simpa [Finset.sdiff_inter_self_left] using
        Finset.sum_sdiff (f := fun a ↦ a) (Finset.inter_subset_left : S ∩ T ⊆ S)
    have h2 : ∑ a ∈ T \ S, a + ∑ a ∈ S ∩ T, a = ∑ a ∈ T, a := by
      simpa [Finset.sdiff_inter_self_right] using
        Finset.sum_sdiff (f := fun a ↦ a) (Finset.inter_subset_right : S ∩ T ⊆ T)
    have hmid : ∑ a ∈ T \ S, a ≤ ∑ a ∈ S \ T, a := by
      have hmul : (T \ S).card * r ≤ (S \ T).card * (r + 1) :=
        Nat.mul_le_mul hcard_le (by omega)
      exact hT_sub.trans (hmul.trans hS_sub)
    omega
  have hT_eq := two_mul_sum_Icc_one r
  change 2 * ∑ i ∈ T, i = r * (r + 1) at hT_eq
  rw [← hS_sum]
  omega

private def joinLexProdBotIso {V W U : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.join H).lexProd (⊥ : SimpleGraph U) ≃g
      (G.lexProd (⊥ : SimpleGraph U)).join (H.lexProd (⊥ : SimpleGraph U)) where
  toEquiv := Equiv.sumProdDistrib V W U
  map_rel_iff' := by
    rintro ⟨u₁ | w₁, z₁⟩ ⟨u₂ | w₂, z₂⟩ <;> simp

private def joinTopOneLexProdBotIso {V : Type*} (G : SimpleGraph V) (n : ℕ) :
    (G.join (⊤ : SimpleGraph (Fin 1))).lexProd (⊥ : SimpleGraph (Fin n)) ≃g
      (⊥ : SimpleGraph (Fin n)).join (G.lexProd (⊥ : SimpleGraph (Fin n))) :=
  (joinLexProdBotIso G (⊤ : SimpleGraph (Fin 1))).trans
    (Iso.joinComm.trans
      (Iso.joinCongr (lexProdUniqueLeftIso (⊤ : SimpleGraph (Fin 1)) (⊥ : SimpleGraph (Fin n)))
        Iso.refl))

private lemma degree_lexProd_bot {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n : ℕ}
    [DecidableRel (G.lexProd (⊥ : SimpleGraph (Fin n))).Adj] (u : V) (i : Fin n) :
    (G.lexProd (⊥ : SimpleGraph (Fin n))).degree (u, i) = G.degree u * n := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hN : (G.lexProd (⊥ : SimpleGraph (Fin n))).neighborFinset (u, i) =
      (G.neighborFinset u) ×ˢ (Finset.univ : Finset (Fin n)) := by
    ext ⟨v, j⟩
    simp [mem_neighborFinset]
  rw [hN, Finset.card_product, G.card_neighborFinset_eq_degree, Finset.card_univ,
    Fintype.card_fin]

private lemma isRegularOfDegree_lexProd_bot {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r n : ℕ} (hreg : G.IsRegularOfDegree r)
    [DecidableRel (G.lexProd (⊥ : SimpleGraph (Fin n))).Adj] :
    (G.lexProd (⊥ : SimpleGraph (Fin n))).IsRegularOfDegree (r * n) :=
  fun ⟨u, i⟩ ↦ by rw [degree_lexProd_bot, hreg u]

/-! ### 2. Lexicographic Product `K_m[H]` (`work1.tex:765-780`) -/

/-- **Complete-graph lexicographic upper bound** (`work1.tex:765-777`): for `m ≥ 1` and an
`r`-regular graph `H` of order `n ≥ 2`,
`χ_{ld}(K_m[H]) ≤ m * χ_{ld}(H)`. -/
theorem top_lexProd_le_mul_of_isRegular {W : Type*} [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] {m r : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ Fintype.card W)
    (hreg : H.IsRegularOfDegree r) :
    ((⊤ : SimpleGraph (Fin m)).lexProd H).localDistanceAntimagicChromaticNumber ≤
      (m : ℕ∞) * H.localDistanceAntimagicChromaticNumber := by
  classical
  by_cases hH : H.IsLocalDistanceAntimagic
  · obtain ⟨f, hf, hcard⟩ := hH.exists_labeling_ncard_eq
    let n : ℕ := Fintype.card W
    let g : Fin m × W → ℕ := fun p ↦ f p.2 + p.1.val * n
    have hbnd : ∀ p : Fin m × W, 1 ≤ g p ∧ g p ≤ Fintype.card (Fin m × W) := fun ⟨j, y⟩ ↦ by
      rw [Fintype.card_prod, Fintype.card_fin]
      have h1 := hf.one_le y
      have h2 := hf.le_card y
      have hj : j.val + 1 ≤ m := j.isLt
      have hmul : (j.val + 1) * n ≤ m * n := Nat.mul_le_mul_right n hj
      change f y ≤ n at h2
      dsimp [g]
      refine ⟨by omega, ?_⟩
      nlinarith
    have hinj : Function.Injective g := by
      rintro ⟨j₁, y₁⟩ ⟨j₂, y₂⟩ heq
      change f y₁ + j₁.val * n = f y₂ + j₂.val * n at heq
      have hj : j₁ = j₂ := Fin.ext (by
        rcases lt_trichotomy j₁.val j₂.val with hlt | hveq | hgt
        · have h1 := hf.le_card y₁
          have h2 := hf.one_le y₂
          have hm1 : (j₁.val + 1) * n ≤ j₂.val * n := Nat.mul_le_mul_right n hlt
          change f y₁ ≤ n at h1
          nlinarith
        · exact hveq
        · have h1 := hf.one_le y₁
          have h2 := hf.le_card y₂
          have hm1 : (j₂.val + 1) * n ≤ j₁.val * n := Nat.mul_le_mul_right n hgt
          change f y₂ ≤ n at h2
          nlinarith)
      subst hj
      exact congrArg (Prod.mk j₁) (hf.injective (Nat.add_right_cancel heq))
    have hbij : Set.BijOn g Set.univ (Set.Icc 1 (Fintype.card (Fin m × W))) :=
      bijOn_Icc_of_injective_aux hbnd hinj
    have hr_lt : r < n := by
      obtain ⟨y₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card W)
      have hsub : H.neighborFinset y₀ ⊆ Finset.univ.erase y₀ := fun w hw ↦
        Finset.mem_erase.mpr ⟨(H.ne_of_adj ((H.mem_neighborFinset y₀ w).mp hw)).symm,
          Finset.mem_univ w⟩
      have hle : r ≤ (Finset.univ.erase y₀).card := by
        rw [← hreg y₀, ← H.card_neighborFinset_eq_degree]
        exact Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ y₀), Finset.card_univ] at hle
      change r ≤ n - 1 at hle
      omega
    let C : ℕ := (m - 1) * (∑ w : W, f w) + (∑ u : Fin m, u.val) * n ^ 2
    have hw_eq : ∀ p : Fin m × W,
        ((⊤ : SimpleGraph (Fin m)).lexProd H).neighborSum g p + p.1.val * n * (n - r) =
          C + H.neighborSum f p.2 := fun ⟨j, y⟩ ↦ by
      rw [neighborSum_lexProd]
      have hfib : ∀ u : Fin m, ∑ w : W, g (u, w) = (∑ w : W, f w) + u.val * n ^ 2 := fun u ↦ by
        simp only [g, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
        change (∑ w : W, f w) + n * (u.val * n) = (∑ w : W, f w) + u.val * n ^ 2
        ring
      simp_rw [hfib]
      have hN_top : (⊤ : SimpleGraph (Fin m)).neighborFinset j = Finset.univ.erase j := by
        ext u
        simp [ne_comm]
      have hcard_top : ((⊤ : SimpleGraph (Fin m)).neighborFinset j).card = m - 1 := by
        rw [hN_top, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
          Fintype.card_fin]
      have hsum_top :
          (∑ u ∈ (⊤ : SimpleGraph (Fin m)).neighborFinset j,
            ((∑ w : W, f w) + u.val * n ^ 2)) + j.val * n ^ 2 = C := by
        rw [Finset.sum_add_distrib, Finset.sum_const, hcard_top, smul_eq_mul, ← Finset.sum_mul]
        have hadd := neighborSum_top_add_self (fun u : Fin m ↦ u.val) j
        rw [neighborSum_def] at hadd
        dsimp [C]
        nlinarith [hadd]
      have hH_sum : ∑ w ∈ H.neighborFinset y, g (j, w) =
          H.neighborSum f y + r * (j.val * n) := by
        dsimp [g]
        rw [Finset.sum_add_distrib, Finset.sum_const, H.card_neighborFinset_eq_degree, hreg y,
          smul_eq_mul, ← H.neighborSum_def]
      have hsplit : r * (j.val * n) + j.val * n * (n - r) = j.val * n ^ 2 := by
        zify [hr_lt.le]
        ring
      nlinarith [hsum_top, hH_sum, hsplit]
    have hdiff_ne : ∀ {j₁ j₂ : Fin m} {y₁ y₂ : W}, j₁.val < j₂.val →
        ((⊤ : SimpleGraph (Fin m)).lexProd H).neighborSum g (j₁, y₁) ≠
          ((⊤ : SimpleGraph (Fin m)).lexProd H).neighborSum g (j₂, y₂) := by
      intro j₁ j₂ y₁ y₂ hj heq
      have h1 : ((⊤ : SimpleGraph (Fin m)).lexProd H).neighborSum g (j₁, y₁) +
          j₁.val * n * (n - r) = C + H.neighborSum f y₁ := hw_eq (j₁, y₁)
      have h2 : ((⊤ : SimpleGraph (Fin m)).lexProd H).neighborSum g (j₂, y₂) +
          j₂.val * n * (n - r) = C + H.neighborSum f y₂ := hw_eq (j₂, y₂)
      have hup := two_mul_neighborSum_le_of_isRegular hreg hf.injective hf.le_card y₂
      have hlo := le_two_mul_neighborSum_of_isRegular hreg hf.injective hf.one_le y₁
      change 2 * H.neighborSum f y₂ + r * (r - 1) ≤ 2 * r * n at hup
      have hrr : r * (r - 1) + r * (r + 1) = 2 * r ^ 2 := by
        cases r with
        | zero => simp
        | succ r => simp only [Nat.add_sub_cancel]; ring
      have hdiff_w : H.neighborSum f y₂ + r ^ 2 ≤ H.neighborSum f y₁ + r * n := by
        nlinarith [hup, hlo, hrr]
      have hz_diff : (j₂.val : ℤ) * n * (n - r) - (j₁.val : ℤ) * n * (n - r) =
          ((j₂.val : ℤ) - j₁.val) * (n * (n - r)) := by ring
      have hmul_lt : (n : ℤ) * (n - r) ≤ ((j₂.val : ℤ) - j₁.val) * (n * (n - r)) := by
        have hdj : (1 : ℤ) ≤ (j₂.val : ℤ) - j₁.val := by omega
        have hnr_nn : (0 : ℤ) ≤ (n : ℤ) * (n - r) := by
          have : (0 : ℤ) ≤ (n : ℤ) - r := by omega
          positivity
        simpa [one_mul] using mul_le_mul_of_nonneg_right hdj hnr_nn
      have hcontra : (n : ℤ) * (n - r) + (r : ℤ) ^ 2 ≤ (r : ℤ) * n := by
        zify [hr_lt.le] at h1 h2
        zify at heq hdiff_w
        linarith
      have hnr_pos : (1 : ℤ) ≤ (n : ℤ) - r := by omega
      nlinarith
    have hproper : ((⊤ : SimpleGraph (Fin m)).lexProd H).IsProperNeighborSum g := by
      rintro ⟨j₁, y₁⟩ ⟨j₂, y₂⟩ hadj heq
      rcases lexProd_adj.mp hadj with hj_ne | ⟨rfl, hy_adj⟩
      · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne ((⊤ : SimpleGraph (Fin m)).ne_of_adj hj_ne)) with
          hlt | hgt
        · exact hdiff_ne hlt heq
        · exact hdiff_ne hgt heq.symm
      · dsimp only at hy_adj
        have h1 : ((⊤ : SimpleGraph (Fin m)).lexProd H).neighborSum g (j₁, y₁) +
            j₁.val * n * (n - r) = C + H.neighborSum f y₁ := hw_eq (j₁, y₁)
        have h2 : ((⊤ : SimpleGraph (Fin m)).lexProd H).neighborSum g (j₁, y₂) +
            j₁.val * n * (n - r) = C + H.neighborSum f y₂ := hw_eq (j₁, y₂)
        exact hf.neighborSum_ne hy_adj
          (Nat.add_left_cancel (by rw [← h1, ← h2, heq]))
    have hg_lda : ((⊤ : SimpleGraph (Fin m)).lexProd H).IsLocalDistanceAntimagicLabeling g :=
      isLocalDistanceAntimagicLabeling_iff.mpr ⟨hbij, hproper⟩
    let W_H : Finset ℕ := Finset.univ.image (H.neighborSum f)
    have hWH_card : W_H.card = (H.localDistanceWeightSet f).ncard := by
      have hset : (W_H : Set ℕ) = H.localDistanceWeightSet f := by
        ext c
        simp [W_H, mem_localDistanceWeightSet_iff]
      rw [← Set.ncard_coe_finset W_H, hset]
    let W_g : Finset ℕ :=
      Finset.univ.image (((⊤ : SimpleGraph (Fin m)).lexProd H).neighborSum g)
    have hWg_card : W_g.card =
        (((⊤ : SimpleGraph (Fin m)).lexProd H).localDistanceWeightSet g).ncard := by
      have hset : (W_g : Set ℕ) =
          ((⊤ : SimpleGraph (Fin m)).lexProd H).localDistanceWeightSet g := by
        ext c
        simp [W_g, mem_localDistanceWeightSet_iff]
      rw [← Set.ncard_coe_finset W_g, hset]
    have hWg_sub : W_g ⊆
        Finset.univ.biUnion (fun j : Fin m ↦
          W_H.image (fun w ↦ C + w - j.val * n * (n - r))) := by
      intro c hc
      obtain ⟨⟨j, y⟩, _, rfl⟩ := Finset.mem_image.mp hc
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_image.mpr
        ⟨H.neighborSum f y, Finset.mem_image.mpr ⟨y, Finset.mem_univ y, rfl⟩, ?_⟩⟩
      have hw := hw_eq (j, y)
      dsimp only at hw
      omega
    have hnc : (((⊤ : SimpleGraph (Fin m)).lexProd H).localDistanceWeightSet g).ncard ≤
        m * (H.localDistanceWeightSet f).ncard := by
      rw [← hWg_card, ← hWH_card]
      calc W_g.card
          ≤ (Finset.univ.biUnion (fun j : Fin m ↦
              W_H.image (fun w ↦ C + w - j.val * n * (n - r)))).card :=
            Finset.card_le_card hWg_sub
        _ ≤ ∑ j : Fin m, (W_H.image (fun w ↦ C + w - j.val * n * (n - r))).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _ : Fin m, W_H.card := Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
        _ = m * W_H.card := by simp
    calc ((⊤ : SimpleGraph (Fin m)).lexProd H).localDistanceAntimagicChromaticNumber
        ≤ ((((⊤ : SimpleGraph (Fin m)).lexProd H).localDistanceWeightSet g).ncard : ℕ∞) :=
          localDistanceAntimagicChromaticNumber_le_of_labeling hg_lda
      _ ≤ ((m * (H.localDistanceWeightSet f).ncard : ℕ) : ℕ∞) := Nat.cast_le.mpr hnc
      _ = (m : ℕ∞) * ((H.localDistanceWeightSet f).ncard : ℕ∞) := by push_cast; rfl
      _ = (m : ℕ∞) * H.localDistanceAntimagicChromaticNumber := by rw [hcard]
  · rw [(localDistanceAntimagicChromaticNumber_eq_top_iff H).mpr hH,
      ENat.mul_top (Nat.cast_ne_zero.mpr (by omega : m ≠ 0))]
    exact le_top

/-- **Complete graph lexicographic product with edgeless graph** (`work1.tex:778-780`):
for all `m ≥ 1` and `n ≥ 2`, `χ_{ld}(K_m[K_n^c]) = m`. -/
theorem top_lexProd_bot_eq {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) :
    ((⊤ : SimpleGraph (Fin m)).lexProd
      (⊥ : SimpleGraph (Fin n))).localDistanceAntimagicChromaticNumber = m := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have hup : ((⊤ : SimpleGraph (Fin m)).lexProd
      (⊥ : SimpleGraph (Fin n))).localDistanceAntimagicChromaticNumber ≤ m := by
    have hreg : (⊥ : SimpleGraph (Fin n)).IsRegularOfDegree 0 := fun _ ↦ by simp
    have h := top_lexProd_le_mul_of_isRegular hm (by simpa using hn) hreg
    rwa [localDistanceAntimagicChromaticNumber_bot_of_nonempty, mul_one] at h
  have hlo : (m : ℕ∞) ≤ ((⊤ : SimpleGraph (Fin m)).lexProd
      (⊥ : SimpleGraph (Fin n))).localDistanceAntimagicChromaticNumber := by
    calc (m : ℕ∞)
        = (⊤ : SimpleGraph (Fin m)).chromaticNumber := by
          rw [chromaticNumber_top]; simp
      _ = ((⊤ : SimpleGraph (Fin m)).lexProd (⊥ : SimpleGraph (Fin n))).chromaticNumber :=
          (chromaticNumber_lexProd_bot (⊤ : SimpleGraph (Fin m)) (Fin n)).symm
      _ ≤ ((⊤ : SimpleGraph (Fin m)).lexProd
            (⊥ : SimpleGraph (Fin n))).localDistanceAntimagicChromaticNumber :=
          chromaticNumber_le_localDistanceAntimagicChromaticNumber _
  exact le_antisymm hup hlo

/-! ### 3. Joins with `K_1`, Wheels, and Friendship Graphs (`work1.tex:782-810`) -/

/-- **Sharp join-`K_1` lexicographic bound for regular graphs** (regular counterpart of
`\label{lexijointhm}` at `work1.tex:782-791` with the corrected `1 * n * (m * n)` Eq `(0)`
bound; the unrestricted non-regular statement relies strictly on the refuted `\label{jointhm1}`
at `work1.tex:789` — see `jointhm1_refuted` and `README.md#formalization-notes` — and is omitted as
`DOWNSTREAM_OF_REFUTED`, while `lexijointhm_of_reversed_ineq` and `lexijointhm_of_card_eq_two`
handle non-regular `G` under the reversed-labeling separation condition and at order `2`):
for a nonempty `r`-regular graph `G` of order `m`, `n ≥ 1`, and
`2 * (r * n * (m * n + n)) < 2 * (n * (m * n)) + (m * n - n) * (m * n + n + 1) +`
`r * n * (r * n - 1)`,
`χ_{ld}((G + K_1)[K_n^c]) ≤ χ_{ld}(G[K_n^c]) + 1`. -/
theorem lexijointhm_of_isRegular {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r n : ℕ} (hn : 1 ≤ n) (hreg : G.IsRegularOfDegree r)
    (hineq : 2 * (r * n * (Fintype.card V * n + n)) <
      2 * (n * (Fintype.card V * n)) +
        (Fintype.card V * n - n) * (Fintype.card V * n + n + 1) + r * n * (r * n - 1)) :
    ((G.join (⊤ : SimpleGraph (Fin 1))).lexProd
      (⊥ : SimpleGraph (Fin n))).localDistanceAntimagicChromaticNumber ≤
      (G.lexProd (⊥ : SimpleGraph (Fin n))).localDistanceAntimagicChromaticNumber + 1 := by
  classical
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  rw [(joinTopOneLexProdBotIso G n).localDistanceAntimagicChromaticNumber_eq]
  have hm_pos : 1 ≤ Fintype.card V := Fintype.card_pos
  have hmn : Fintype.card (Fin n) ≤ Fintype.card (V × Fin n) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.le_mul_of_pos_left n hm_pos
  have hreg_prod : (G.lexProd (⊥ : SimpleGraph (Fin n))).IsRegularOfDegree (r * n) :=
    isRegularOfDegree_lexProd_bot hreg
  have hδ : ∀ i : Fin n, 0 ≤ (⊥ : SimpleGraph (Fin n)).degree i := fun _ ↦ Nat.zero_le _
  have hineq' : 2 * (r * n * (Fintype.card (V × Fin n) + Fintype.card (Fin n))) <
      2 * (Fintype.card (Fin n) * Fintype.card (V × Fin n)) +
        (Fintype.card (V × Fin n) - Fintype.card (Fin n)) *
          (Fintype.card (V × Fin n) + Fintype.card (Fin n) + 1) +
        r * n * (r * n - 1) + 0 * (0 + 1) := by
    simpa only [Fintype.card_prod, Fintype.card_fin, Nat.zero_mul, Nat.add_zero] using hineq
  have hjoin := jointhm1_of_isRegular hmn hreg_prod hδ hineq'
  rwa [localDistanceAntimagicChromaticNumber_bot_of_nonempty, add_comm] at hjoin

/-- **Non-regular reversed-labeling join-`K_1` lexicographic bound** (complementary to
`lexijointhm_of_isRegular`): without requiring regularity of `G`, if `G` has degree bounds
`δ ≤ G.degree v ≤ Δ` with `Δ ≤ Fintype.card V`, and either reversed-labeling separation
inequality holds for `G[K_n^c]` and `K_n^c`, then
`χ_{ld}((G + K_1)[K_n^c]) ≤ χ_{ld}(G[K_n^c]) + 1`. -/
theorem lexijointhm_of_reversed_ineq {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n Δ δ : ℕ} (hΔ_le : Δ ≤ Fintype.card V)
    (hΔ : ∀ v : V, G.degree v ≤ Δ) (hδ : ∀ v : V, δ ≤ G.degree v)
    (hineq : 2 * (Δ * n * (Fintype.card V * n)) + 2 * (Fintype.card V * n * n) <
        Δ * n * (Δ * n - 1) +
          (Fintype.card V * n - n) * (Fintype.card V * n + n + 1) ∨
      Fintype.card V * n * (Fintype.card V * n + 1) <
        2 * (Fintype.card V * n * n) + n * (n + 1) + δ * n * (δ * n + 1)) :
    ((G.join (⊤ : SimpleGraph (Fin 1))).lexProd
      (⊥ : SimpleGraph (Fin n))).localDistanceAntimagicChromaticNumber ≤
      (G.lexProd (⊥ : SimpleGraph (Fin n))).localDistanceAntimagicChromaticNumber + 1 := by
  classical
  rw [(joinTopOneLexProdBotIso G n).localDistanceAntimagicChromaticNumber_eq,
    Iso.joinComm.localDistanceAntimagicChromaticNumber_eq]
  have hm_pos : 1 ≤ Fintype.card V := Fintype.card_pos
  have hmn : n ≤ Fintype.card (V × Fin n) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.le_mul_of_pos_left n hm_pos
  have hΔ_prod : Δ * n ≤ Fintype.card (V × Fin n) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul_right n hΔ_le
  have hΔ' : ∀ p : V × Fin n,
      (G.lexProd (⊥ : SimpleGraph (Fin n))).degree p ≤ Δ * n := by
    rintro ⟨u, i⟩
    rw [degree_lexProd_bot]
    exact Nat.mul_le_mul_right n (hΔ u)
  have hδ' : ∀ p : V × Fin n,
      δ * n ≤ (G.lexProd (⊥ : SimpleGraph (Fin n))).degree p := by
    rintro ⟨u, i⟩
    rw [degree_lexProd_bot]
    exact Nat.mul_le_mul_right n (hδ u)
  have hineq' : 2 * (Δ * n * Fintype.card (V × Fin n)) +
        2 * (Fintype.card (V × Fin n) * n) <
      Δ * n * (Δ * n - 1) +
        (Fintype.card (V × Fin n) - n) * (Fintype.card (V × Fin n) + n + 1) ∨
      Fintype.card (V × Fin n) * (Fintype.card (V × Fin n) + 1) <
        2 * (Fintype.card (V × Fin n) * n) + n * (n + 1) + δ * n * (δ * n + 1) := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using hineq
  exact joinwithempty2_of_reversed_ineq hmn hΔ_prod hΔ' hδ' hineq'

/-- **Join-`K_1` lexicographic bound on order-`2` graphs**: for any graph `G` with
`Fintype.card V = 2` and any `2 ≤ n`, `(2n)(2n + 1) < 2(2n^2) + n(n + 1)` holds directly, so
`χ_{ld}((G + K_1)[K_n^c]) ≤ χ_{ld}(G[K_n^c]) + 1` via `lexijointhm_of_reversed_ineq`. -/
theorem lexijointhm_of_card_eq_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n : ℕ} (hm : Fintype.card V = 2) (hn : 2 ≤ n) :
    ((G.join (⊤ : SimpleGraph (Fin 1))).lexProd
      (⊥ : SimpleGraph (Fin n))).localDistanceAntimagicChromaticNumber ≤
      (G.lexProd (⊥ : SimpleGraph (Fin n))).localDistanceAntimagicChromaticNumber + 1 := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  refine lexijointhm_of_reversed_ineq (Δ := 2) (δ := 0) (by omega)
    (fun v ↦ by
      rw [← G.card_neighborFinset_eq_degree]
      exact (Finset.card_le_univ _).trans_eq hm)
    (fun _ ↦ Nat.zero_le _) ?_
  right
  rw [hm]
  nlinarith

/-- **Exact value for `r`-regular bipartite graphs joined with `K_1`** (`work1.tex:792-801`):
for every nonempty `r`-regular bipartite graph `G` with `r ≥ 1` and `n ≥ 2`,
`χ_{ld}((G + K_1)[K_n^c]) = 3` unconditionally (automatically deriving the valid `1 * n * (m * n)`
Eq `(0)` inequality from `2 * r ≤ Fintype.card V`). -/
theorem lexijoinK1 {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r n : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r)
    (hreg : G.IsRegularOfDegree r) (hcol : G.Colorable 2) :
    ((G.join (⊤ : SimpleGraph (Fin 1))).lexProd
      (⊥ : SimpleGraph (Fin n))).localDistanceAntimagicChromaticNumber = 3 := by
  classical
  obtain ⟨c⟩ := hcol
  let A : Finset V := Finset.univ.filter fun u ↦ c u = 0
  let B : Finset V := Finset.univ.filter fun v ↦ c v = 1
  have hdisj : Disjoint A B :=
    Finset.disjoint_left.mpr fun v hvA hvB ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, B] at hvA hvB
      omega
  have hunion : A ∪ B = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, A, B]
    omega
  have hbw : G.IsBipartiteWith (A : Set V) (B : Set V) :=
    { disjoint := Finset.disjoint_coe.mpr hdisj
      mem_of_adj := fun u v huv ↦ by
        have hc := c.valid huv
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, A, B]
        omega }
  have hsum_deg : ∑ u ∈ A, G.degree u = ∑ v ∈ B, G.degree v :=
    isBipartiteWith_sum_degrees_eq hbw
  have hA_sum : ∑ u ∈ A, G.degree u = A.card * r := by
    rw [Finset.sum_congr rfl fun u _ ↦ hreg.degree_eq u, Finset.sum_const, smul_eq_mul]
  have hB_sum : ∑ v ∈ B, G.degree v = B.card * r := by
    rw [Finset.sum_congr rfl fun v _ ↦ hreg.degree_eq v, Finset.sum_const, smul_eq_mul]
  have hcard_eq : A.card = B.card :=
    Nat.mul_right_cancel hr (hA_sum ▸ hB_sum ▸ hsum_deg)
  have hcardV : Fintype.card V = 2 * A.card := by
    have hu : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ] at hu
    omega
  have hA_ne : A.Nonempty := by
    rw [← Finset.card_pos]
    have := Fintype.card_pos (α := V)
    omega
  obtain ⟨u₀, hu₀⟩ := hA_ne
  have hr_le_B : r ≤ B.card := by
    have hsub : G.neighborFinset u₀ ⊆ B := fun v hv ↦
      hbw.mem_of_mem_adj hu₀ ((G.mem_neighborFinset u₀ v).mp hv)
    calc r = G.degree u₀ := (hreg u₀).symm
      _ = (G.neighborFinset u₀).card := G.card_neighborFinset_eq_degree u₀ |>.symm
      _ ≤ B.card := Finset.card_le_card hsub
  have h2r_le : 2 * r ≤ Fintype.card V := by omega
  have hm2 : 2 ≤ Fintype.card V := by omega
  have hrn1 : 1 ≤ r * n := Nat.mul_pos hr (by omega)
  have hn_le_mn : n ≤ Fintype.card V * n := Nat.le_mul_of_pos_left n (by omega)
  have hineq : 2 * (r * n * (Fintype.card V * n + n)) <
      2 * (n * (Fintype.card V * n)) +
        (Fintype.card V * n - n) * (Fintype.card V * n + n + 1) + r * n * (r * n - 1) := by
    zify [hn_le_mn, hrn1]
    have hz_m : (2 : ℤ) ≤ Fintype.card V := by exact_mod_cast hm2
    have hz_n : (2 : ℤ) ≤ n := by exact_mod_cast hn
    have hz_r : (1 : ℤ) ≤ r := by exact_mod_cast hr
    have hz_2r : 2 * (r : ℤ) ≤ Fintype.card V := by exact_mod_cast h2r_le
    have h0 : (0 : ℤ) ≤ (n : ℤ) * (Fintype.card V * n + n) := by positivity
    have h1 : (2 : ℤ) * (r * n * (Fintype.card V * n + n)) ≤
        Fintype.card V * n * (Fintype.card V * n + n) := by
      have hmul := mul_le_mul_of_nonneg_right hz_2r h0
      have hr1 : (2 : ℤ) * (r * n * (Fintype.card V * n + n)) =
          2 * (r : ℤ) * (n * (Fintype.card V * n + n)) := by ring
      have hr2 : (Fintype.card V : ℤ) * n * (Fintype.card V * n + n) =
          (Fintype.card V : ℤ) * (n * (Fintype.card V * n + n)) := by ring
      linarith
    have h2 : (0 : ℤ) ≤ (r : ℤ) * n * (r * n - 1) := by nlinarith
    have hn_pos : (0 : ℤ) < (n : ℤ) * (n + 1) := by nlinarith
    have h3 : (0 : ℤ) < ((Fintype.card V : ℤ) - 1) * (n * (n + 1)) := by nlinarith
    have hid : (Fintype.card V : ℤ) * n * (Fintype.card V * n + n) +
        ((Fintype.card V : ℤ) - 1) * (n * (n + 1)) =
        2 * (n * (Fintype.card V * n)) +
          (Fintype.card V * n - n) * (Fintype.card V * n + n + 1) := by ring
    linarith
  have hup : ((G.join (⊤ : SimpleGraph (Fin 1))).lexProd
      (⊥ : SimpleGraph (Fin n))).localDistanceAntimagicChromaticNumber ≤ 3 := by
    have h1 := lexijointhm_of_isRegular (by omega : 1 ≤ n) hreg hineq
    have h2 := bipartitelexi1 (G := G) hn hr hreg ⟨c⟩
    rw [h2] at h1
    exact h1
  have huv_ex : (G.neighborFinset u₀).Nonempty := by
    rw [← Finset.card_pos, G.card_neighborFinset_eq_degree, hreg u₀]
    exact hr
  obtain ⟨v₀, hv₀⟩ := huv_ex
  have hadj : G.Adj u₀ v₀ := (G.mem_neighborFinset u₀ v₀).mp hv₀
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have hlo : (3 : ℕ∞) ≤ ((G.join (⊤ : SimpleGraph (Fin 1))).lexProd
      (⊥ : SimpleGraph (Fin n))).localDistanceAntimagicChromaticNumber := by
    have hG2 : (2 : ℕ∞) ≤ G.chromaticNumber := two_le_chromaticNumber_of_adj hadj
    have hK1 : (⊤ : SimpleGraph (Fin 1)).chromaticNumber = 1 := by
      rw [chromaticNumber_top]; simp
    have hjoin : (3 : ℕ∞) ≤ (G.join (⊤ : SimpleGraph (Fin 1))).chromaticNumber := by
      rw [chromaticNumber_join, hK1]
      exact add_le_add hG2 (le_refl 1)
    calc (3 : ℕ∞)
        ≤ (G.join (⊤ : SimpleGraph (Fin 1))).chromaticNumber := hjoin
      _ = ((G.join (⊤ : SimpleGraph (Fin 1))).lexProd
            (⊥ : SimpleGraph (Fin n))).chromaticNumber :=
          (chromaticNumber_lexProd_bot _ (Fin n)).symm
      _ ≤ ((G.join (⊤ : SimpleGraph (Fin 1))).lexProd
            (⊥ : SimpleGraph (Fin n))).localDistanceAntimagicChromaticNumber :=
          chromaticNumber_le_localDistanceAntimagicChromaticNumber _
  exact le_antisymm hup hlo

private def wheelGraphIsoCycleJoinTop (m : ℕ) :
    wheelGraph m ≃g (cycleGraph m).join (⊤ : SimpleGraph (Fin 1)) where
  toFun
    | none => Sum.inr 0
    | some i => Sum.inl i
  invFun
    | Sum.inl i => some i
    | Sum.inr _ => none
  left_inv
    | none => rfl
    | some _ => rfl
  right_inv
    | Sum.inl _ => rfl
    | Sum.inr x => by rw [Subsingleton.elim x 0]
  map_rel_iff' := by
    rintro (i | i) (j | j)
    · simp
    · simp
    · simp
    · simp

/-- **Wheel graph lexicographic product** (`work1.tex:804-806`): for `n ≥ 2` and even `m ≥ 4`,
`χ_{ld}(W_m[K_n^c]) = 3`. -/
theorem wheel_lexProd_bot_eq_three {m n : ℕ} (hn : 2 ≤ n) (hm : 4 ≤ m) (hme : Even m) :
    ((wheelGraph m).lexProd (⊥ : SimpleGraph (Fin n))).localDistanceAntimagicChromaticNumber =
      3 := by
  have hIso := (wheelGraphIsoCycleJoinTop m).lexProdCongr
    (Iso.refl (G := (⊥ : SimpleGraph (Fin n))))
  rw [hIso.localDistanceAntimagicChromaticNumber_eq]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  have : Nonempty (Fin (k + 3)) := Fin.pos_iff_nonempty.mp (by omega)
  have hreg : (cycleGraph (k + 3)).IsRegularOfDegree 2 := fun _ ↦ cycleGraph_degree_three_le
  let c : (cycleGraph (k + 3)).Coloring (Fin 2) :=
    Coloring.mk (fun i ↦ ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩) fun {u v} huv ↦ by
      rw [cycleGraph_adj'] at huv
      intro heq
      have hmod : u.val % 2 = v.val % 2 := congrArg Fin.val heq
      have hu : u.val < k + 3 := u.isLt
      have hv : v.val < k + 3 := v.isLt
      obtain ⟨t, ht⟩ := hme
      rcases huv with h | h
      · rw [Fin.val_sub] at h
        by_cases hle : v.val ≤ u.val
        · have hsub : (k + 3 - v.val + u.val) = (u.val - v.val) + (k + 3) := by omega
          rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
          omega
        · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
      · rw [Fin.val_sub] at h
        by_cases hle : u.val ≤ v.val
        · have hsub : (k + 3 - u.val + v.val) = (v.val - u.val) + (k + 3) := by omega
          rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
          omega
        · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
  exact lexijoinK1 hn (by omega : 1 ≤ 2) hreg ⟨c⟩

private def disjointUnionK2 (m : ℕ) : SimpleGraph (Σ _ : Fin m, Fin 2) where
  Adj u v := u ≠ v ∧ u.1 = v.1
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private instance instDecidableRelDisjointUnionK2Adj (m : ℕ) :
    DecidableRel (disjointUnionK2 m).Adj :=
  fun u v ↦ inferInstanceAs <| Decidable (u ≠ v ∧ u.1 = v.1)

private def friendshipGraphIsoJoinTop (m : ℕ) :
    friendshipGraph m ≃g (disjointUnionK2 m).join (⊤ : SimpleGraph (Fin 1)) where
  toEquiv := Equiv.sumComm (Fin 1) (Σ _ : Fin m, Fin 2)
  map_rel_iff' := by
    rintro (u | u) (v | v)
    · simp [Subsingleton.elim u v]
    · simp
    · simp
    · rfl

/-- **Friendship graph lexicographic product** (`work1.tex:808-810`): for `n ≥ 2` and `m ≥ 2`,
`χ_{ld}(F_m[K_n^c]) = 3`. -/
theorem friendship_lexProd_bot_eq_three {m n : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    ((friendshipGraph m).lexProd
      (⊥ : SimpleGraph (Fin n))).localDistanceAntimagicChromaticNumber = 3 := by
  have hIso := (friendshipGraphIsoJoinTop m).lexProdCongr
    (Iso.refl (G := (⊥ : SimpleGraph (Fin n))))
  rw [hIso.localDistanceAntimagicChromaticNumber_eq]
  have : Nonempty (Σ _ : Fin m, Fin 2) := ⟨⟨⟨0, by omega⟩, 0⟩⟩
  have hreg : (disjointUnionK2 m).IsRegularOfDegree 1 := by
    rintro ⟨i, b⟩
    have hN : (disjointUnionK2 m).neighborFinset ⟨i, b⟩ = {⟨i, 1 - b⟩} := by
      ext ⟨j, c⟩
      rw [mem_neighborFinset, Finset.mem_singleton]
      constructor
      · rintro ⟨hne, hj⟩
        dsimp only at hj
        subst hj
        congr 1
        have hbc : c ≠ b := fun h ↦ hne (by subst h; rfl)
        fin_cases b <;> fin_cases c <;> first | exact absurd rfl hbc | rfl
      · intro heq
        obtain ⟨rfl, hbc⟩ := Sigma.mk.inj heq
        have hce : c = 1 - b := eq_of_heq hbc
        refine ⟨fun h ↦ ?_, rfl⟩
        have hbc' : b = c := eq_of_heq (Sigma.mk.inj h).2
        subst hbc'
        fin_cases b <;> exact absurd hce (by decide)
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hN, Finset.card_singleton]
  let c : (disjointUnionK2 m).Coloring (Fin 2) :=
    Coloring.mk (fun u ↦ u.2) fun {u v} huv heq ↦ by
      rcases huv with ⟨hne, hf⟩
      rcases u with ⟨i₁, b₁⟩
      rcases v with ⟨i₂, b₂⟩
      dsimp only at hf heq
      subst hf
      subst heq
      exact hne rfl
  exact lexijoinK1 hn (le_refl 1) hreg ⟨c⟩

/-! ### 4. Neighborhood-Inclusion Lower Bound and Fan Graphs (`work1.tex:812-827`) -/

private lemma four_le_ncard_weightSet_of_quad {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {f : V → ℕ} {a b c d : V}
    (hab : G.neighborSum f a ≠ G.neighborSum f b)
    (hac : G.neighborSum f a ≠ G.neighborSum f c)
    (had : G.neighborSum f a ≠ G.neighborSum f d)
    (hbc : G.neighborSum f b ≠ G.neighborSum f c)
    (hbd : G.neighborSum f b ≠ G.neighborSum f d)
    (hcd : G.neighborSum f c ≠ G.neighborSum f d) :
    4 ≤ (G.localDistanceWeightSet f).ncard := by
  have hfin : (G.localDistanceWeightSet f).Finite := by
    rw [localDistanceWeightSet_def]
    exact Set.finite_range _
  have hsub :
      ({G.neighborSum f a, G.neighborSum f b, G.neighborSum f c, G.neighborSum f d} : Set ℕ) ⊆
        G.localDistanceWeightSet f := by
    rintro y (rfl | rfl | rfl | rfl)
    · exact mem_localDistanceWeightSet_iff.mpr ⟨a, rfl⟩
    · exact mem_localDistanceWeightSet_iff.mpr ⟨b, rfl⟩
    · exact mem_localDistanceWeightSet_iff.mpr ⟨c, rfl⟩
    · exact mem_localDistanceWeightSet_iff.mpr ⟨d, rfl⟩
  have h3 :
      ({G.neighborSum f b, G.neighborSum f c, G.neighborSum f d} : Set ℕ).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hbc, hbd]) (Set.toFinite _), Set.ncard_pair hcd]
  have h4 :
      ({G.neighborSum f a, G.neighborSum f b, G.neighborSum f c, G.neighborSum f d} :
        Set ℕ).ncard = 4 := by
    rw [Set.ncard_insert_of_notMem (by simp [hab, hac, had]) (Set.toFinite _), h3]
  exact h4.symm.trans_le (Set.ncard_le_ncard hsub hfin)

/-- **Neighborhood-inclusion lower bound for joins with `K_1`** (`work1.tex:812-817`;
GENERALIZES: `work1.tex` assumes `G` is bipartite and `x, y` share a color class, which is
redundant since `G.neighborFinset x ⊂ G.neighborFinset y` already forces `¬ G.Adj x y` for
loopless `G`, and states `n > 1`, whereas `n ≥ 1` suffices): if
`G.neighborFinset x ⊂ G.neighborFinset y`, then `4 ≤ χ_{ld}((G + K_1)[K_n^c])` for all
`n ≥ 1`. -/
theorem join_K1_lexProd_bot_ge_four {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {x y : V}
    (hsub : G.neighborFinset x ⊂ G.neighborFinset y) {n : ℕ} (hn : 1 ≤ n) :
    4 ≤ ((G.join (⊤ : SimpleGraph (Fin 1))).lexProd
      (⊥ : SimpleGraph (Fin n))).localDistanceAntimagicChromaticNumber := by
  classical
  rw [le_localDistanceAntimagicChromaticNumber_iff]
  intro f hf
  let i₀ : Fin n := ⟨0, hn⟩
  let J := G.join (⊤ : SimpleGraph (Fin 1))
  let P := J.lexProd (⊥ : SimpleGraph (Fin n))
  have hpos_fib : ∀ v : V ⊕ Fin 1, 0 < ∑ i : Fin n, f (v, i) := fun v ↦
    Nat.lt_of_lt_of_le (hf.one_le (v, i₀))
      (Finset.single_le_sum (f := fun i ↦ f (v, i)) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i₀))
  have hJ_sub : J.neighborFinset (.inl x) ⊂ J.neighborFinset (.inl y) := by
    obtain ⟨u, huy, hux⟩ := Finset.exists_of_ssubset hsub
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun w hw ↦ ?_, fun heq ↦ hux ?_⟩
    · rcases w with v | k
      · rw [J.mem_neighborFinset, join_adj_inl] at hw ⊢
        exact (G.mem_neighborFinset y v).mp (hsub.subset ((G.mem_neighborFinset x v).mpr hw))
      · exact (J.mem_neighborFinset (.inl y) (.inr k)).mpr (join_adj_inl_inr y k)
    · have hmem : (Sum.inl u : V ⊕ Fin 1) ∈ J.neighborFinset (.inl y) :=
        (J.mem_neighborFinset (.inl y) (.inl u)).mpr
          (join_adj_inl.mpr ((G.mem_neighborFinset y u).mp huy))
      rw [← heq, J.mem_neighborFinset, join_adj_inl] at hmem
      exact (G.mem_neighborFinset x u).mpr hmem
  have hwxy : P.neighborSum f (.inl x, i₀) < P.neighborSum f (.inl y, i₀) := by
    rw [neighborSum_lexProd_bot, neighborSum_lexProd_bot]
    obtain ⟨w, hwy, hwx⟩ := Finset.exists_of_ssubset hJ_sub
    exact Finset.sum_lt_sum_of_subset hJ_sub.subset hwy hwx (hpos_fib w)
      (fun _ _ _ ↦ Nat.zero_le _)
  have hny : (G.neighborFinset y).Nonempty := by
    obtain ⟨u, huy, _⟩ := Finset.exists_of_ssubset hsub
    exact ⟨u, huy⟩
  by_cases hne : (G.neighborFinset x).Nonempty
  · obtain ⟨z, hz⟩ := hne
    have hxz : G.Adj x z := (G.mem_neighborFinset x z).mp hz
    have hyz : G.Adj y z := (G.mem_neighborFinset y z).mp (hsub.subset hz)
    have hwxz := hf.neighborSum_ne (u := (.inl x, i₀)) (v := (.inl z, i₀))
      (lexProd_bot_adj.mpr (join_adj_inl.mpr hxz))
    have hwyz := hf.neighborSum_ne (u := (.inl y, i₀)) (v := (.inl z, i₀))
      (lexProd_bot_adj.mpr (join_adj_inl.mpr hyz))
    have hwxv := hf.neighborSum_ne (u := (.inl x, i₀)) (v := (.inr 0, i₀))
      (lexProd_bot_adj.mpr (join_adj_inl_inr x 0))
    have hwyv := hf.neighborSum_ne (u := (.inl y, i₀)) (v := (.inr 0, i₀))
      (lexProd_bot_adj.mpr (join_adj_inl_inr y 0))
    have hwzv := hf.neighborSum_ne (u := (.inl z, i₀)) (v := (.inr 0, i₀))
      (lexProd_bot_adj.mpr (join_adj_inl_inr z 0))
    exact Nat.cast_le.mpr
      (four_le_ncard_weightSet_of_quad hwxy.ne hwxz hwxv hwyz hwyv hwzv)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    obtain ⟨z, hz⟩ := hny
    have hyz : G.Adj y z := (G.mem_neighborFinset y z).mp hz
    have hJ_sub_xz : J.neighborFinset (.inl x) ⊂ J.neighborFinset (.inl z) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun w hw ↦ ?_, fun heq ↦ ?_⟩
      · rcases w with v | k
        · rw [J.mem_neighborFinset, join_adj_inl] at hw
          have hv : v ∈ G.neighborFinset x := (G.mem_neighborFinset x v).mpr hw
          rw [hne] at hv
          exact absurd hv (Finset.notMem_empty v)
        · exact (J.mem_neighborFinset (.inl z) (.inr k)).mpr (join_adj_inl_inr z k)
      · have hmem : (Sum.inl y : V ⊕ Fin 1) ∈ J.neighborFinset (.inl z) :=
          (J.mem_neighborFinset (.inl z) (.inl y)).mpr (join_adj_inl.mpr hyz.symm)
        rw [← heq, J.mem_neighborFinset, join_adj_inl] at hmem
        have hyx : y ∈ G.neighborFinset x := (G.mem_neighborFinset x y).mpr hmem
        rw [hne] at hyx
        exact Finset.notMem_empty y hyx
    have hwxz_lt : P.neighborSum f (.inl x, i₀) < P.neighborSum f (.inl z, i₀) := by
      rw [neighborSum_lexProd_bot, neighborSum_lexProd_bot]
      obtain ⟨w, hwz, hwx⟩ := Finset.exists_of_ssubset hJ_sub_xz
      exact Finset.sum_lt_sum_of_subset hJ_sub_xz.subset hwz hwx (hpos_fib w)
        (fun _ _ _ ↦ Nat.zero_le _)
    have hwyz := hf.neighborSum_ne (u := (.inl y, i₀)) (v := (.inl z, i₀))
      (lexProd_bot_adj.mpr (join_adj_inl.mpr hyz))
    have hwxv := hf.neighborSum_ne (u := (.inl x, i₀)) (v := (.inr 0, i₀))
      (lexProd_bot_adj.mpr (join_adj_inl_inr x 0))
    have hwyv := hf.neighborSum_ne (u := (.inl y, i₀)) (v := (.inr 0, i₀))
      (lexProd_bot_adj.mpr (join_adj_inl_inr y 0))
    have hwzv := hf.neighborSum_ne (u := (.inl z, i₀)) (v := (.inr 0, i₀))
      (lexProd_bot_adj.mpr (join_adj_inl_inr z 0))
    exact Nat.cast_le.mpr
      (four_le_ncard_weightSet_of_quad hwxy.ne hwxz_lt.ne hwxv hwyz hwyv hwzv)

/-- **Fan graph lower bound** (`work1.tex:819-821`): for all `m ≥ 4` and `n ≥ 2`,
`4 ≤ χ_{ld}(T_m[K_n^c])`. -/
theorem four_le_localDistanceAntimagicChromaticNumber_fanGraph_lexProd_bot
    {m n : ℕ} (hm : 4 ≤ m) (hn : 2 ≤ n) :
    4 ≤ ((fanGraph m).lexProd
      (⊥ : SimpleGraph (Fin n))).localDistanceAntimagicChromaticNumber := by
  let x : Fin m := ⟨0, by omega⟩
  let y : Fin m := ⟨2, by omega⟩
  have hx : (pathGraph m).neighborFinset x = {⟨1, by omega⟩} := by
    ext v
    simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff, x]
    omega
  have hsub : (pathGraph m).neighborFinset x ⊂ (pathGraph m).neighborFinset y := by
    rw [hx, Finset.ssubset_iff_of_subset]
    · refine ⟨⟨3, by omega⟩, ((pathGraph m).mem_neighborFinset y ⟨3, by omega⟩).mpr ?_, ?_⟩
      · rw [pathGraph_adj]; left; rfl
      · simp only [Finset.mem_singleton, Fin.ext_iff]; omega
    · rw [Finset.singleton_subset_iff, (pathGraph m).mem_neighborFinset, pathGraph_adj]
      right; rfl
  exact join_K1_lexProd_bot_ge_four hsub (by omega)

/-- **Fan graph upper bound** (`work1.tex:822-827`): unconditionally for all `m ≥ 4` and
`n ≥ 2`, `χ_{ld}(T_m[K_n^c]) ≤ 5`, proved directly by combining the `≤ 4`-weight path labeling
from `pathGraph_lexProd_bot_labeling_weights` with `j ↦ m * n + j.val + 1` on `K_n^c`. -/
theorem localDistanceAntimagicChromaticNumber_fanGraph_lexProd_bot_le_five
    {m n : ℕ} (hm : 4 ≤ m) (hn : 2 ≤ n) :
    ((fanGraph m).lexProd (⊥ : SimpleGraph (Fin n))).localDistanceAntimagicChromaticNumber ≤
      5 := by
  let P := (pathGraph m).lexProd (⊥ : SimpleGraph (Fin n))
  let K := (⊥ : SimpleGraph (Fin n))
  let e : (fanGraph m).lexProd K ≃g P.join K :=
    (joinLexProdBotIso (pathGraph m) (⊤ : SimpleGraph (Fin 1))).trans
      (Iso.joinCongr Iso.refl (lexProdUniqueLeftIso (⊤ : SimpleGraph (Fin 1)) K))
  rw [e.localDistanceAntimagicChromaticNumber_eq]
  obtain ⟨f, hf_lda, hf_nc, hf_ne⟩ := pathGraph_lexProd_bot_labeling_weights hm hn
  let g : (Fin m × Fin n) ⊕ Fin n → ℕ := Sum.elim f fun j ↦ m * n + j.val + 1
  have hcard : Fintype.card ((Fin m × Fin n) ⊕ Fin n) = m * n + n := by
    simp
  have hbnd : ∀ z, 1 ≤ g z ∧ g z ≤ Fintype.card ((Fin m × Fin n) ⊕ Fin n) := fun z ↦ by
    rw [hcard]
    rcases z with p | j
    · have h1 := hf_lda.one_le p
      have h2 := hf_lda.le_card p
      simp only [Fintype.card_prod, Fintype.card_fin] at h2
      dsimp [g]; omega
    · have hj := j.isLt
      dsimp [g]; omega
  have hinj : Function.Injective g := by
    rintro (p₁ | j₁) (p₂ | j₂) heq
    · exact congrArg Sum.inl (hf_lda.injective heq)
    · have h2 := hf_lda.le_card p₁
      simp only [Fintype.card_prod, Fintype.card_fin] at h2
      dsimp [g] at heq; omega
    · have h2 := hf_lda.le_card p₂
      simp only [Fintype.card_prod, Fintype.card_fin] at h2
      dsimp [g] at heq; omega
    · exact congrArg Sum.inr (Fin.ext (by dsimp [g] at heq; omega))
  let S_K1 : ℕ := m * n ^ 2 + n * (n + 1) / 2
  let S_P : ℕ := m * n * (m * n + 1) / 2
  have hsK : ∑ j : Fin n, g (.inr j) = S_K1 := by
    have hsum : ∑ j : Fin n, (m * n + j.val + 1) =
        (∑ _ : Fin n, (m * n)) + ∑ j : Fin n, (j.val + 1) := by
      simp_rw [add_assoc]
      exact Finset.sum_add_distrib
    have h2 : 2 * ∑ j : Fin n, (j.val + 1) = n * (n + 1) := two_mul_sum_fin_succ n
    have hconst : ∑ _ : Fin n, (m * n) = m * n ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      ring
    dsimp [g, S_K1]
    omega
  have hsP : ∑ p : Fin m × Fin n, g (.inl p) = S_P := by
    have h2 := hf_lda.two_mul_sum_eq
    simp only [Fintype.card_prod, Fintype.card_fin] at h2
    dsimp [g, S_P]
    omega
  have hw_inl : ∀ p : Fin m × Fin n, (P.join K).neighborSum g (.inl p) = P.neighborSum f p + S_K1 :=
    fun p ↦ by
      rw [neighborSum_join_inl]
      change P.neighborSum f p + ∑ j : Fin n, g (.inr j) = P.neighborSum f p + S_K1
      rw [hsK]
  have hw_inr : ∀ j : Fin n, (P.join K).neighborSum g (.inr j) = S_P := fun j ↦ by
    rw [neighborSum_join_inr, neighborSum_bot, zero_add]
    exact hsP
  have hproper : (P.join K).IsProperNeighborSum g := by
    rintro (p₁ | j₁) (p₂ | j₂) hadj heq
    · rw [hw_inl p₁, hw_inl p₂] at heq
      exact hf_lda.neighborSum_ne (join_adj_inl.mp hadj) (Nat.add_right_cancel heq)
    · rw [hw_inl p₁, hw_inr j₂] at heq
      exact hf_ne p₁ heq
    · rw [hw_inr j₁, hw_inl p₂] at heq
      exact hf_ne p₂ heq.symm
    · exact absurd (join_adj_inr.mp hadj) (by dsimp [K]; simp)
  have hg_lda : (P.join K).IsLocalDistanceAntimagicLabeling g :=
    isLocalDistanceAntimagicLabeling_iff.mpr ⟨bijOn_Icc_of_injective_aux hbnd hinj, hproper⟩
  have hw_sub : (P.join K).localDistanceWeightSet g ⊆
      insert S_P (Set.image (fun w ↦ w + S_K1) (P.localDistanceWeightSet f)) := by
    rintro c hc
    obtain ⟨z, rfl⟩ := mem_localDistanceWeightSet_iff.mp hc
    rcases z with p | j
    · exact Set.mem_insert_of_mem _
        ⟨P.neighborSum f p, mem_localDistanceWeightSet_iff.mpr ⟨p, rfl⟩, (hw_inl p).symm⟩
    · rw [hw_inr j]
      exact Set.mem_insert _ _
  have hfin : (P.localDistanceWeightSet f).Finite := by
    rw [localDistanceWeightSet_def]
    exact Set.finite_range _
  have hnc : ((P.join K).localDistanceWeightSet g).ncard ≤ 5 := by
    have h1 := Set.ncard_le_ncard hw_sub ((hfin.image _).insert S_P)
    have h2 := Set.ncard_insert_le S_P
      (Set.image (fun w ↦ w + S_K1) (P.localDistanceWeightSet f))
    have h3 := Set.ncard_image_le (f := fun w ↦ w + S_K1) hfin
    change (P.localDistanceWeightSet f).ncard ≤ 4 at hf_nc
    omega
  exact (localDistanceAntimagicChromaticNumber_le_of_labeling hg_lda).trans
    (Nat.cast_le.mpr hnc)

end Papers.arxiv_2410_19674
