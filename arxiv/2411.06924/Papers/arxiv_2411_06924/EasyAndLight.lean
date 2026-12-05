module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kurt Mehlhorn, "Maximizing Nash Social
   Welfare in 2-Value Instances: A Simpler Proof for the Half-Integer Case", arXiv:2411.06924,
   https://arxiv.org/abs/2411.06924. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_06924.WalksAndOptimality
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Small-Bundle Easy Case and Light-Good Creation

This module formalizes the first half of Section 3 (`main.tex:957–974`) of Kurt Mehlhorn,
*"Maximizing Nash Social Welfare in 2-Value Instances: A Simpler Proof for the Half-Integer Case"*
(`arXiv:2411.06924`):

* **Lemma `easy case` (`main.tex:963`)**: any `{x, x + 1/2, x + 1}` allocation with either `A_0 = ∅`
  or `A_1 = ∅` is NSW optimal (`lemma_easy_case` and `lemma_easy_case_candidate`).
* **Lemma `create x+1 containing a light` (`main.tex:969`)**: if all bundles in `A_1` are
  heavy-only and `A` is suboptimal, there is an alternating path starting with an `A`-edge from
  `A_1` to `A_0` or `{j ∈ A_{1/2} | ⌊s⌋ < ldeg A j}` (`lemma_create_x_plus_one_light`,
  `lemma_create_x_plus_one_light_candidate`, and constructive augmentation
  `lemma_augment_from_heavy_only`).

## Main definitions

* `Papers.arxiv_2411_06924.HalfIntInstance.PermissibleHeavy`: the permissible heavy-count set
  `N_d` (`main.tex:972`) for a target doubled value `twoW`.
* `Papers.arxiv_2411_06924.HeavyAlloc.StepIn` and `HeavyAlloc.ReachableIn`: alternating `A`-edges
  and reachability confined to a subset `S ⊆ Fin n` of agents.

## Main results

* `Papers.arxiv_2411_06924.lemma_easy_case` and `lemma_easy_case_candidate`: Lemma `easy case`
  (`main.tex:963`).
* `Papers.arxiv_2411_06924.not_isNSWOptimal_iff_exists_candidate_halfCount_lt`: equivalence
  between NSW suboptimality of a small-bundle candidate and strict improvability of `halfCount`.
* `Papers.arxiv_2411_06924.lemma_create_x_plus_one_light`,
  `lemma_create_x_plus_one_light_candidate`, and `lemma_augment_from_heavy_only`: Lemma
  `create x+1 containing a light` (`main.tex:969`).
-/

namespace Papers.arxiv_2411_06924

public section

open Cslib.GameTheory.FairDivision.Indivisible

section EasyAndLight

variable {n m : ℕ} {I : HalfIntInstance n m}

/-! ### Permissible heavy counts `N_d` (`main.tex:972`) and restricted reachability -/

/-- The set `N_d` (`main.tex:972`) of permissible numbers of heavy goods `ℓ` in a bundle of
doubled value `twoW`: `ℓ * (2q + 1) ≤ twoW` and `ℓ ≡ twoW (mod 2)` (equivalently,
`∃ l : ℕ, ℓ * (2q + 1) + 2 * l = twoW`). -/
def HalfIntInstance.PermissibleHeavy (I : HalfIntInstance n m) (twoW ℓ : ℕ) : Prop :=
  ℓ * I.heavyDoubled ≤ twoW ∧ ℓ % 2 = twoW % 2

theorem HalfIntInstance.permissibleHeavy_iff_exists_light {twoW ℓ : ℕ} :
    I.PermissibleHeavy twoW ℓ ↔ ∃ l : ℕ, ℓ * I.heavyDoubled + 2 * l = twoW := by
  have hodd : I.heavyDoubled % 2 = 1 := I.heavyDoubled_mod_two
  have hpar : (ℓ * I.heavyDoubled) % 2 = ℓ % 2 := by
    rw [Nat.mul_mod, hodd, mul_one, Nat.mod_mod]
  constructor
  · rintro ⟨hle, hmod⟩
    exact ⟨(twoW - ℓ * I.heavyDoubled) / 2, by omega⟩
  · rintro ⟨l, hl⟩
    exact ⟨by omega, by omega⟩

theorem HalfIntInstance.permissibleHeavy_of_doubledVal {A : BundleAllocation n m} {v : Fin n}
    {twoW : ℕ} (h : I.doubledVal A v = twoW) : I.PermissibleHeavy twoW (I.hdeg A v) :=
  I.permissibleHeavy_iff_exists_light.2 ⟨I.ldeg A v, by
    have h1 : I.doubledVal A v = I.heavyDoubled * I.hdeg A v + 2 * I.ldeg A v := rfl
    rw [mul_comm]; omega⟩

theorem HalfIntInstance.permissibleHeavy_iff_maxHeavy {twoW ℓ : ℕ}
    (hach : I.IsAchievableDoubled twoW) :
    I.PermissibleHeavy twoW ℓ ↔
      ℓ ≤ I.maxHeavy twoW ∧ ℓ % 2 = (I.maxHeavy twoW) % 2 := by
  have hspec := I.maxHeavy_spec hach
  have hodd : I.heavyDoubled % 2 = 1 := I.heavyDoubled_mod_two
  have hpar_mul (r : ℕ) : (I.heavyDoubled * r) % 2 = r % 2 := by
    rw [Nat.mul_mod, hodd, one_mul, Nat.mod_mod]
  constructor
  · rintro ⟨hle, hpar⟩
    have hle' : I.heavyDoubled * ℓ ≤ twoW := by rw [mul_comm]; exact hle
    refine ⟨hspec.2.2.2 ℓ hle' (by have := hpar_mul ℓ; omega), hpar.trans hspec.2.2.1.symm⟩
  · rintro ⟨hle, hpar⟩
    refine ⟨?_, hpar.trans hspec.2.2.1⟩
    calc ℓ * I.heavyDoubled ≤ I.maxHeavy twoW * I.heavyDoubled := Nat.mul_le_mul_right _ hle
      _ = I.heavyDoubled * I.maxHeavy twoW := mul_comm _ _
      _ ≤ twoW := hspec.1

theorem HalfIntInstance.permissibleHeavy_mono_two {twoW ℓ : ℕ}
    (h : I.PermissibleHeavy twoW ℓ) : I.PermissibleHeavy (twoW + 2) ℓ := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨by omega, by omega⟩

/-- One directed heavy-good transfer step inside a subset `S ⊆ Fin n` of agents. -/
@[expose] def HeavyAlloc.StepIn (H : HeavyAlloc I) (S : Finset (Fin n)) (u v : Fin n) : Prop :=
  u ∈ S ∧ v ∈ S ∧ H.TransferEdge u v

/-- Reflexive-transitive closure of `HeavyAlloc.StepIn H S`: reachability along alternating
`H`-edges confined to `S`. -/
@[expose] def HeavyAlloc.ReachableIn (H : HeavyAlloc I) (S : Finset (Fin n)) :
    Fin n → Fin n → Prop :=
  Relation.ReflTransGen (H.StepIn S)


/-! ### Simple-path augmentation inside `S` -/

/-- Every `ReachableIn S i j` admits a vertex-simple path (`Nodup`) from `i` to `j` inside `S`,
and hence a direct heavy-good augmentation transferring one heavy good from `i` to `j` without
touching any good owned outside `S`. -/
private theorem exists_simple_path_of_reachableIn {H : HeavyAlloc I} {S : Finset (Fin n)}
    {i j : Fin n} (hreach : H.ReachableIn S i j) :
    ∃ L : List (Fin n),
      L.Nodup ∧ L ≠ [] ∧ L.head? = some i ∧ L.getLast? = some j ∧
      ∀ k (hk : k + 1 < L.length), H.StepIn S (L[k]'(by omega)) (L[k + 1]'hk) := by
  classical
  -- First extract any walk list `L`, then shorten it to minimal length (which is `Nodup`).
  have hex_walk : ∃ L : List (Fin n),
      L ≠ [] ∧ L.head? = some i ∧ L.getLast? = some j ∧
      ∀ k (hk : k + 1 < L.length), H.StepIn S (L[k]'(by omega)) (L[k + 1]'hk) := by
    induction hreach using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨[j], by simp, rfl, rfl, fun k hk => by simp at hk⟩
    | @head u w hstep _ ih =>
      obtain ⟨L, hne, hhead, hlast, hadj⟩ := ih
      refine ⟨u :: L, by simp, rfl, ?_, ?_⟩
      · cases L with
        | nil => exact absurd rfl hne
        | cons x xs => simpa using hlast
      · intro k hk
        cases k with
        | zero =>
          cases L with
          | nil => exact absurd rfl hne
          | cons x xs =>
            have hxw : x = w := Option.some.inj (by simpa using hhead)
            subst hxw; exact hstep
        | succ k' => exact hadj k' (by simpa using hk)
  obtain ⟨L0, hne0, hh0, hl0, ha0⟩ := hex_walk
  have hmin : ∀ len : ℕ, ∀ L : List (Fin n), L.length = len →
      L ≠ [] → L.head? = some i → L.getLast? = some j →
      (∀ k (hk : k + 1 < L.length), H.StepIn S (L[k]'(by omega)) (L[k + 1]'hk)) →
      ∃ L' : List (Fin n), L'.Nodup ∧ L' ≠ [] ∧ L'.head? = some i ∧ L'.getLast? = some j ∧
        ∀ k (hk : k + 1 < L'.length), H.StepIn S (L'[k]'(by omega)) (L'[k + 1]'hk) := by
    intro len
    induction len using Nat.strong_induction_on with
    | ind len ih =>
      intro L hlen hne hhead hlast hadj
      by_cases hnd : L.Nodup
      · exact ⟨L, hnd, hne, hhead, hlast, hadj⟩
      · -- `L` has a repeated index `p < q < L.length` with `L[p] = L[q]`; excise `(p..q]`.
        have hex_dup : ∃ p q : ℕ, ∃ hp : p < L.length, ∃ hq : q < L.length,
            p < q ∧ L[p]'hp = L[q]'hq := by
          by_contra hall
          push Not at hall
          apply hnd
          rw [List.nodup_iff_injective_getElem]
          intro a b hab
          rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
          · exact absurd hab (hall a.1 b.1 a.2 b.2 hlt)
          · exact Fin.ext heq
          · exact absurd hab.symm (hall b.1 a.1 b.2 a.2 hgt)
        obtain ⟨p, q, hp, hq, hpq, heq⟩ := hex_dup
        let L' := L.take (p + 1) ++ L.drop (q + 1)
        have hlen' : L'.length = p + 1 + (L.length - (q + 1)) := by
          simp [L', List.length_take, List.length_drop]; omega
        have hlt_len : L'.length < len := by omega
        have hne' : L' ≠ [] := by
          intro h; have := congrArg List.length h; rw [hlen'] at this; simp at this
        have htake_len : (L.take (p + 1)).length = p + 1 := by simp; omega
        have hhead' : L'.head? = some i := by
          rw [List.head?_eq_some_head hne', List.head_eq_getElem_zero]
          rw [List.head?_eq_some_head hne, List.head_eq_getElem_zero] at hhead
          have h0 : L'[0]'(List.length_pos_of_ne_nil hne') =
              L[0]'(List.length_pos_of_ne_nil hne) := by
            dsimp only [L']
            rw [List.getElem_append_left (by omega), List.getElem_take]
          rw [h0]; exact hhead
        have hlast' : L'.getLast? = some j := by
          rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
          rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast
          have hlst : L'[L'.length - 1]'(by omega) = L[L.length - 1]'(by omega) := by
            by_cases hqend : q + 1 = L.length
            · have hdrop : L.drop (q + 1) = [] := List.drop_eq_nil_of_le (by omega)
              dsimp only [L']
              simp only [hdrop, List.append_nil, List.getElem_take]
              have h1 : (L.take (p + 1)).length - 1 = p := by omega
              have h2 : L.length - 1 = q := by omega
              have he1 : L[(L.take (p + 1)).length - 1]'(by omega) = L[p]'hp := by congr 1
              have he2 : L[L.length - 1]'(by omega) = L[q]'hq := by congr 1
              rw [he1, he2]; exact heq
            · dsimp only [L']
              have hlen_app : (L.take (p + 1) ++ L.drop (q + 1)).length = L'.length := rfl
              rw [List.getElem_append_right (by rw [htake_len, hlen_app]; omega), List.getElem_drop]
              congr 1; rw [htake_len, hlen_app]; omega
          rw [hlst]; exact hlast
        have hadj' : ∀ k (hk : k + 1 < L'.length),
            H.StepIn S (L'[k]'(by omega)) (L'[k + 1]'hk) := by
          intro k hk
          by_cases hk1 : k + 1 < p + 1
          · have h1 : L'[k]'(by omega) = L[k]'(by omega) := by
              dsimp only [L']; rw [List.getElem_append_left (by omega), List.getElem_take]
            have h2 : L'[k + 1]'hk = L[k + 1]'(by omega) := by
              dsimp only [L']; rw [List.getElem_append_left (by omega), List.getElem_take]
            rw [h1, h2]; exact hadj k (by omega)
          · by_cases hk2 : k = p
            · have h1 : L'[k]'(by omega) = L[p]'hp := by
                dsimp only [L']; rw [List.getElem_append_left (by omega), List.getElem_take]
                congr 1
              have h2 : L'[k + 1]'hk = L[q + 1]'(by omega) := by
                dsimp only [L']; rw [List.getElem_append_right (by omega), List.getElem_drop]
                congr 1; omega
              rw [h1, h2, heq]; exact hadj q (by omega)
            · have hkgt : p + 1 ≤ k := by omega
              have h1 : L'[k]'(by omega) = L[q + 1 + (k - (p + 1))]'(by omega) := by
                dsimp only [L']; rw [List.getElem_append_right (by omega), List.getElem_drop]
                congr 1; omega
              have h2 : L'[k + 1]'hk = L[q + 1 + (k - (p + 1)) + 1]'(by omega) := by
                dsimp only [L']; rw [List.getElem_append_right (by omega), List.getElem_drop]
                congr 1; omega
              rw [h1, h2]; exact hadj (q + 1 + (k - (p + 1))) (by omega)
        exact ih L'.length hlt_len L' rfl hne' hhead' hlast' hadj'
  exact hmin L0.length L0 rfl hne0 hh0 hl0 ha0

/-- Clean simple-path heavy-good augmentation inside `S`: if `i ≠ j` and `H.ReachableIn S i j`,
then transferring one heavy good along a vertex-simple path produces `H'` decreasing `H.hdeg i`
by `1`, increasing `H.hdeg j` by `1`, preserving all other heavy degrees, and leaving every heavy
good owned outside `S` unchanged. -/
theorem HeavyAlloc.exists_augment_in {H : HeavyAlloc I} {S : Finset (Fin n)}
    {i j : Fin n} (hij : i ≠ j) (hreach : H.ReachableIn S i j) :
    ∃ H' : HeavyAlloc I,
      H'.hdeg i + 1 = H.hdeg i ∧
      H'.hdeg j = H.hdeg j + 1 ∧
      (∀ v : Fin n, v ≠ i → v ≠ j → H'.hdeg v = H.hdeg v) ∧
      (∀ g : { g : Fin m // I.IsHeavyGood g }, H.owner g ∉ S → H'.owner g = H.owner g) := by
  obtain ⟨L, hnd, hne, hhead, hlast, hadj⟩ := exists_simple_path_of_reachableIn hreach
  have hind : ∀ (L : List (Fin n)) (H : HeavyAlloc I) (i j : Fin n),
      i ≠ j → L.Nodup → L ≠ [] → L.head? = some i → L.getLast? = some j →
      (∀ k (hk : k + 1 < L.length), H.StepIn S (L[k]'(by omega)) (L[k + 1]'hk)) →
      ∃ H' : HeavyAlloc I,
        H'.hdeg i + 1 = H.hdeg i ∧
        H'.hdeg j = H.hdeg j + 1 ∧
        (∀ v : Fin n, v ≠ i → v ≠ j → H'.hdeg v = H.hdeg v) ∧
        (∀ g : { g : Fin m // I.IsHeavyGood g }, H.owner g ∉ S → H'.owner g = H.owner g) := by
    intro L
    induction L with
    | nil => intro _ _ _ _ _ hne; exact absurd rfl hne
    | cons u rest ih =>
      intro H i j hij hnd _ hhead hlast hadj
      have hui : u = i := Option.some.inj (by simpa using hhead)
      subst hui
      cases rest with
      | nil =>
        have : u = j := Option.some.inj (by simpa using hlast)
        exact absurd this hij
      | cons w tail =>
        have hstep : H.StepIn S u w := hadj 0 (by simp)
        obtain ⟨huS, hwS, g, hown, hhv⟩ := hstep
        have hu_not_mem : u ∉ w :: tail := (List.nodup_cons.1 hnd).1
        have huw : u ≠ w := fun heq => hu_not_mem (by simp [heq])
        let H₁ := H.reassign g w hhv
        have hre := H.hdeg_reassign_of_ne g w hhv (hown ▸ huw.symm)
        have h1_u : H₁.hdeg u + 1 = H.hdeg u := by
          have hpos : 0 < H.hdeg u :=
            Finset.card_pos.2 ⟨g, Finset.mem_filter.2 ⟨Finset.mem_univ _, hown⟩⟩
          have hu_eq := hre.1; rw [hown] at hu_eq; change H₁.hdeg u = H.hdeg u - 1 at hu_eq; omega
        have h1_w : H₁.hdeg w = H.hdeg w + 1 := hre.2.1
        have h1_oth (v : Fin n) (hvu : v ≠ u) (hvw : v ≠ w) : H₁.hdeg v = H.hdeg v :=
          hre.2.2 v (hown ▸ hvu) hvw
        have h1_keep (g' : { g : Fin m // I.IsHeavyGood g }) (hg' : H.owner g' ∉ S) :
            H₁.owner g' = H.owner g' := by
          have hne : g' ≠ g := fun heq => hg' (heq ▸ hown ▸ huS)
          simp [H₁, HeavyAlloc.reassign_owner, hne]
        rcases eq_or_ne w j with rfl | hwj
        · exact ⟨H₁, h1_u, h1_w, h1_oth, h1_keep⟩
        · -- Every step in `w :: tail` starts at an agent `x ∈ w :: tail`, so `x ≠ u`,
          -- hence its witnessed heavy good `g'` has `H.owner g' = x ≠ u`, so `g' ≠ g`,
          -- so `H₁.owner g' = x` still holds!
          have hadj1 : ∀ k (hk : k + 1 < (w :: tail).length),
              H₁.StepIn S ((w :: tail)[k]'(by omega)) ((w :: tail)[k + 1]'hk) := by
            intro k hk
            obtain ⟨hxS, hyS, g', hown', hhv'⟩ := hadj (k + 1) (by simpa using hk)
            have hx_mem : (w :: tail)[k]'(by omega) ∈ w :: tail := List.getElem_mem _
            have hx_ne_u : (w :: tail)[k]'(by omega) ≠ u := fun heq => hu_not_mem (heq ▸ hx_mem)
            have hg'ne : g' ≠ g := fun heq => hx_ne_u (hown'.symm.trans (heq ▸ hown))
            refine ⟨hxS, hyS, g', ?_, hhv'⟩
            simpa [H₁, HeavyAlloc.reassign_owner, hg'ne] using hown'
          have hlast1 : (w :: tail).getLast? = some j := by simpa using hlast
          obtain ⟨H₂, h2w, h2j, h2oth, h2keep⟩ :=
            ih H₁ w j hwj (List.nodup_cons.1 hnd).2 (by simp) rfl hlast1 hadj1
          refine ⟨H₂, ?_, ?_, ?_, ?_⟩
          · have := h2oth u huw hij; omega
          · have := h1_oth j hij.symm hwj.symm; omega
          · intro v hvu hvj
            by_cases hvw : v = w
            · subst hvw; omega
            · rw [h2oth v hvw hvj, h1_oth v hvu hvw]
          · intro g' hg'
            have h1g := h1_keep g' hg'
            rw [h2keep g' (by rw [h1g]; exact hg'), h1g]
  exact hind L H i j hij hnd hne hhead hlast hadj

/-! ### Lemma `easy case` (`main.tex:963`) -/

/-- **Lemma `easy case` (`main.tex:963`)**: any heavy-respecting allocation `A` whose bundle
values all lie in `{x, x + 1/2, x + 1}` (doubled values in `{twoX, twoX + 1, twoX + 2}`) with
either no bundles of value `x` or no bundles of value `x + 1` is globally NSW optimal. -/
theorem lemma_easy_case {A : BundleAllocation n m} {hn : 0 < n} {twoX : ℕ}
    (hA : I.IsHeavyRespecting A)
    (hrange : ∀ i : Fin n, twoX ≤ I.doubledVal A i ∧ I.doubledVal A i ≤ twoX + 2)
    (heasy : (∀ i : Fin n, I.doubledVal A i ≠ twoX) ∨
      (∀ i : Fin n, I.doubledVal A i ≠ twoX + 2)) :
    I.IsNSWOptimal A := by
  refine ⟨hA, fun O hO => ?_⟩
  refine (I.nsw_le_nsw_iff_doubledProd_le hn hO hA).2 ?_
  have hsum : ∑ i ∈ (Finset.univ : Finset (Fin n)), I.doubledVal O i =
      ∑ i ∈ Finset.univ, I.doubledVal A i := by
    rw [I.sum_doubledVal hO.1, I.sum_doubledVal hA.1]
  have hbal : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ j ∈ (Finset.univ : Finset (Fin n)),
      I.doubledVal A i ≤ I.doubledVal A j + 1 := by
    intro i _ j _
    have hi := hrange i; have hj := hrange j
    rcases heasy with hno0 | hno2
    · have := hno0 i; have := hno0 j; omega
    · have := hno2 i; have := hno2 j; omega
  exact prod_le_of_balanced_nat Finset.univ (I.doubledVal A) (I.doubledVal O) hsum.symm hbal

/-- Existence of a Phase 2 output `A*` for any lex-min `H` and greedy light extension `B`. -/
theorem exists_phase2Output {H : HeavyAlloc I} {B : BundleAllocation n m} {hn : 0 < n}
    (hH : H.IsLexMin) (hB : I.IsGreedyLightExt H B hn) :
    ∃ Astar : BundleAllocation n m, I.IsPhase2Output H B hn Astar := by
  classical
  -- `BundleAllocation n m` is finite (or more directly, `halfCount` and `lightTopCount` are
  -- bounded by `n`, so pick a maximizer over the nonempty finite range!).
  have hBcand : I.IsSmallBundleCandidate B hn B := by
    refine ⟨hB.1, fun _ _ => rfl, fun i hi => ?_⟩
    exact ⟨I.minDoubledVal_le B hn i, by
      have := I.mem_smallAgents.1 hi; omega⟩
  have hex_max_half : ∃ k ≤ n, (∃ C, I.IsSmallBundleCandidate B hn C ∧ I.halfCount B hn C = k) ∧
      ∀ C, I.IsSmallBundleCandidate B hn C → I.halfCount B hn C ≤ k := by
    let S := (Finset.range (n + 1)).filter fun k =>
      ∃ C, I.IsSmallBundleCandidate B hn C ∧ I.halfCount B hn C = k
    have hS_ne : S.Nonempty := ⟨I.halfCount B hn B, Finset.mem_filter.2
      ⟨Finset.mem_range.2 (by
        have hle : I.halfCount B hn B ≤ n := by
          calc I.halfCount B hn B ≤ (I.smallAgents B hn).card := Finset.card_filter_le _ _
            _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
            _ = n := Fintype.card_fin n
        omega), B, hBcand, rfl⟩⟩
    let k := S.max' hS_ne
    have hk_mem := Finset.max'_mem S hS_ne
    refine ⟨k, by have := Finset.mem_range.1 (Finset.mem_filter.1 hk_mem).1; omega,
      (Finset.mem_filter.1 hk_mem).2, fun C hC => ?_⟩
    have hC_mem : I.halfCount B hn C ∈ S := Finset.mem_filter.2
      ⟨Finset.mem_range.2 (by
        have hle : I.halfCount B hn C ≤ n := by
          calc I.halfCount B hn C ≤ (I.smallAgents B hn).card := Finset.card_filter_le _ _
            _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
            _ = n := Fintype.card_fin n
        omega), C, hC, rfl⟩
    exact Finset.le_max' S _ hC_mem
  obtain ⟨k, _, ⟨C0, hC0, hC0k⟩, hkmax⟩ := hex_max_half
  have hex_max_light : ∃ l ≤ n,
      (∃ C, I.IsSmallBundleCandidate B hn C ∧ I.halfCount B hn C = k ∧ I.lightTopCount B hn C = l) ∧
      ∀ C, I.IsSmallBundleCandidate B hn C → I.halfCount B hn C = k →
        I.lightTopCount B hn C ≤ l := by
    let S := (Finset.range (n + 1)).filter fun l =>
      ∃ C, I.IsSmallBundleCandidate B hn C ∧ I.halfCount B hn C = k ∧ I.lightTopCount B hn C = l
    have hS_ne : S.Nonempty := ⟨I.lightTopCount B hn C0, Finset.mem_filter.2
      ⟨Finset.mem_range.2 (by
        have hle : I.lightTopCount B hn C0 ≤ n := by
          calc I.lightTopCount B hn C0 ≤ (I.smallAgents B hn).card := Finset.card_filter_le _ _
            _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
            _ = n := Fintype.card_fin n
        omega), C0, hC0, hC0k, rfl⟩⟩
    let l := S.max' hS_ne
    have hl_mem := Finset.max'_mem S hS_ne
    refine ⟨l, by have := Finset.mem_range.1 (Finset.mem_filter.1 hl_mem).1; omega,
      (Finset.mem_filter.1 hl_mem).2, fun C hC hCk => ?_⟩
    have hC_mem : I.lightTopCount B hn C ∈ S := Finset.mem_filter.2
      ⟨Finset.mem_range.2 (by
        have hle : I.lightTopCount B hn C ≤ n := by
          calc I.lightTopCount B hn C ≤ (I.smallAgents B hn).card := Finset.card_filter_le _ _
            _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
            _ = n := Fintype.card_fin n
        omega), C, hC, hCk, rfl⟩
    exact Finset.le_max' S _ hC_mem
  obtain ⟨l, _, ⟨Astar, hAstar, hAstar_k, hAstar_l⟩, hlmax⟩ := hex_max_light
  exact ⟨Astar, hH, hB, hAstar, fun C hC => hAstar_k.symm ▸ hkmax C hC,
    fun C hC hCk => hAstar_l.symm ▸ hlmax C hC (hCk.trans hAstar_k)⟩

private theorem candidate_doubledProd_le_iff_halfCount_le {B C₁ C₂ : BundleAllocation n m}
    {hn : 0 < n} (hC₁ : I.IsSmallBundleCandidate B hn C₁)
    (hC₂ : I.IsSmallBundleCandidate B hn C₂) (htwoX : 0 < I.minDoubledVal B hn) :
    I.doubledProd C₁ ≤ I.doubledProd C₂ ↔ I.halfCount B hn C₁ ≤ I.halfCount B hn C₂ := by
  have hagreeL : ∀ v ∈ I.largeAgents B hn, C₁.bundle v = C₂.bundle v := fun v hv =>
    (hC₁.2.1 v hv).trans (hC₂.2.1 v hv).symm
  have hsum := sum_doubledVal_smallAgents_eq hC₁.1 hC₂.1 hagreeL
  have hprodL : ∏ v ∈ I.largeAgents B hn, I.doubledVal C₁ v =
      ∏ v ∈ I.largeAgents B hn, I.doubledVal C₂ v :=
    Finset.prod_congr rfl fun v hv => by
      simp only [HalfIntInstance.doubledVal_eq_mul_add, HalfIntInstance.hdeg_eq_card,
        HalfIntInstance.ldeg_eq_card,
        hagreeL v hv]
  have hposL : 0 < ∏ v ∈ I.largeAgents B hn, I.doubledVal C₂ v :=
    Finset.prod_pos fun v hv => by
      have hv_eq : I.doubledVal C₂ v = I.doubledVal B v := by
        simp only [HalfIntInstance.doubledVal_eq_mul_add, HalfIntInstance.hdeg_eq_card,
          HalfIntInstance.ldeg_eq_card,
          hC₂.2.1 v hv]
      have hvL := I.mem_largeAgents.1 hv
      omega
  have hsplit (X : BundleAllocation n m) :
      I.doubledProd X = (∏ v ∈ I.smallAgents B hn, I.doubledVal X v) *
        (∏ v ∈ I.largeAgents B hn, I.doubledVal X v) := by
    rw [HalfIntInstance.doubledProd_eq_prod, ← I.smallAgents_union_largeAgents B hn,
      Finset.prod_union (I.disjoint_smallAgents_largeAgents B hn)]
  rw [hsplit C₁, hsplit C₂, hprodL, Nat.mul_le_mul_right_iff hposL]
  exact doubledProd_le_iff_halfCount_le (I.smallAgents B hn) htwoX
    (I.doubledVal C₁) (I.doubledVal C₂) hC₁.2.2 hC₂.2.2 hsum

/-- Key bridge from Section 2 (`theorem_algorithm_optimal`): a small-bundle candidate `A` is
suboptimal if and only if some small-bundle candidate `O` has strictly more `x + 1/2` bundles. -/
theorem not_isNSWOptimal_iff_exists_candidate_halfCount_lt {H : HeavyAlloc I}
    {B A : BundleAllocation n m} {hn : 0 < n} (hH : H.IsLexMin) (hB : I.IsGreedyLightExt H B hn)
    (hA : I.IsSmallBundleCandidate B hn A) (htwoX : 0 < I.minDoubledVal B hn) :
    ¬ I.IsNSWOptimal A ↔
      ∃ O : BundleAllocation n m, I.IsSmallBundleCandidate B hn O ∧
        I.halfCount B hn A < I.halfCount B hn O := by
  constructor
  · intro hsub
    obtain ⟨Astar, hAstar⟩ := exists_phase2Output hH hB
    have hopt := theorem_algorithm_optimal hAstar
    by_cases hlt : I.halfCount B hn A < I.halfCount B hn Astar
    · exact ⟨Astar, hAstar.2.2.1, hlt⟩
    · exfalso; apply hsub
      have hle_half : I.halfCount B hn Astar ≤ I.halfCount B hn A := by omega
      have hprod_le : I.doubledProd Astar ≤ I.doubledProd A :=
        (candidate_doubledProd_le_iff_halfCount_le hAstar.2.2.1 hA htwoX).2 hle_half
      exact ⟨hA.1, fun X hX => le_trans (hopt.2 X hX)
        ((I.nsw_le_nsw_iff_doubledProd_le hn hAstar.2.2.1.1 hA.1).2 hprod_le)⟩
  · rintro ⟨O, hO, hlt⟩ hAopt
    have hprod_le : I.doubledProd O ≤ I.doubledProd A :=
      (I.nsw_le_nsw_iff_doubledProd_le hn hO.1 hA.1).1 (hAopt.2 O hO.1)
    have hhalf_le := (candidate_doubledProd_le_iff_halfCount_le hO hA htwoX).1 hprod_le
    omega

/-- **Lemma `easy case` on `N_s` (`main.tex:963`)**: for any small-bundle candidate `A`, if `N_s`
contains either no bundle of value `x` or no bundle of value `x + 1`, then `A` is globally NSW
optimal. -/
theorem lemma_easy_case_candidate {H : HeavyAlloc I} {B A : BundleAllocation n m} {hn : 0 < n}
    (hH : H.IsLexMin) (hB : I.IsGreedyLightExt H B hn)
    (hA : I.IsSmallBundleCandidate B hn A)
    (heasy : (∀ i ∈ I.smallAgents B hn, I.doubledVal A i ≠ I.minDoubledVal B hn) ∨
      (∀ i ∈ I.smallAgents B hn, I.doubledVal A i ≠ I.minDoubledVal B hn + 2)) :
    I.IsNSWOptimal A := by
  by_cases htwoX : I.minDoubledVal B hn = 0
  · exact isNSWOptimal_of_minDoubledVal_eq_zero hH hB hA.1 htwoX
  · by_contra hsub
    obtain ⟨O, hO, hlt⟩ :=
      (not_isNSWOptimal_iff_exists_candidate_halfCount_lt hH hB hA (by omega)).1 hsub
    -- On `smallAgents B hn`, `A` is balanced (values differ by `≤ 1`), so `prod O ≤ prod A`.
    have hsum : ∑ i ∈ I.smallAgents B hn, I.doubledVal O i =
        ∑ i ∈ I.smallAgents B hn, I.doubledVal A i :=
      sum_doubledVal_smallAgents_eq hO.1 hA.1 (fun i hi => (hO.2.1 i hi).trans (hA.2.1 i hi).symm)
    have hbal : ∀ i ∈ I.smallAgents B hn, ∀ j ∈ I.smallAgents B hn,
        I.doubledVal A i ≤ I.doubledVal A j + 1 := by
      intro i hi j hj
      have hiR := hA.2.2 i hi; have hjR := hA.2.2 j hj
      rcases heasy with hno0 | hno2
      · have := hno0 i hi; have := hno0 j hj; omega
      · have := hno2 i hi; have := hno2 j hj; omega
    have hprod_S : ∏ i ∈ I.smallAgents B hn, I.doubledVal O i ≤
        ∏ i ∈ I.smallAgents B hn, I.doubledVal A i :=
      prod_le_of_balanced_nat (I.smallAgents B hn) (I.doubledVal A) (I.doubledVal O) hsum.symm hbal
    have hprod_L : ∏ i ∈ I.largeAgents B hn, I.doubledVal O i =
        ∏ i ∈ I.largeAgents B hn, I.doubledVal A i :=
      Finset.prod_congr rfl fun i hi => by
        simp only [HalfIntInstance.doubledVal_eq_mul_add, HalfIntInstance.hdeg_eq_card,
          HalfIntInstance.ldeg_eq_card,
          hO.2.1 i hi, hA.2.1 i hi]
    have hprod_all : I.doubledProd O ≤ I.doubledProd A := by
      have hsplit (X : BundleAllocation n m) :
          I.doubledProd X = (∏ i ∈ I.smallAgents B hn, I.doubledVal X i) *
            (∏ i ∈ I.largeAgents B hn, I.doubledVal X i) := by
        rw [HalfIntInstance.doubledProd_eq_prod, ← I.smallAgents_union_largeAgents B hn,
          Finset.prod_union (I.disjoint_smallAgents_largeAgents B hn)]
      rw [hsplit O, hsplit A, hprod_L]
      exact Nat.mul_le_mul_right _ hprod_S
    have hhalf_le := (candidate_doubledProd_le_iff_halfCount_le hO hA (by omega)).1 hprod_all
    omega

/-! ### Lemma `create x+1 containing a light` (`main.tex:969`) -/

/-- Logarithmic secant-excess lemma: for any integer `a ≥ 1`, let `L(t)` be the affine function
agreeing with `Real.log` at `a` and `a + 1`, and `D(t) = L(t) - Real.log t`. Then:
1. `0 ≤ D(v)` for every positive integer `v : ℕ`;
2. `D(a) = 0` and `D(a + 1) = 0`;
3. For every `r ≥ 1` and `t ≥ a + 1 + r`, `(r : ℝ) * D(a + 2) ≤ D(t)`. -/
private theorem log_secant_excess (a : ℕ) (ha : 0 < a) :
    let α : ℝ := Real.log ((a : ℝ) + 1) - Real.log (a : ℝ)
    let L : ℝ → ℝ := fun t => Real.log (a : ℝ) + α * (t - (a : ℝ))
    let D : ℝ → ℝ := fun t => L t - Real.log t
    D (a : ℝ) = 0 ∧ D ((a : ℝ) + 1) = 0 ∧
    (∀ v : ℕ, 0 < v → 0 ≤ D (v : ℝ)) ∧
    (∀ r t : ℕ, 1 ≤ r → a + 1 + r ≤ t → (r : ℝ) * D ((a : ℝ) + 2) ≤ D (t : ℝ)) := by
  intro α L D
  have hconc : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) Real.log := _root_.strictConcaveOn_log_Ioi.concaveOn
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.2 ha
  have ha1_pos : (0 : ℝ) < (a : ℝ) + 1 := by linarith
  have ha2_pos : (0 : ℝ) < (a : ℝ) + 2 := by linarith
  have hDa : D (a : ℝ) = 0 := by simp [D, L]
  have hDa1 : D ((a : ℝ) + 1) = 0 := by simp [D, L, α]
  have hD_nonneg : ∀ v : ℕ, 0 < v → 0 ≤ D (v : ℝ) := by
    intro v hv
    have hv_pos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.2 hv
    rcases le_or_gt v a with hle | hgt
    · rcases eq_or_lt_of_le hle with rfl | hlt
      · rw [hDa]
      · have hden : (0 : ℝ) < (a : ℝ) + 1 - (v : ℝ) := by
          have : (v : ℝ) < (a : ℝ) := Nat.cast_lt.2 hlt; linarith
        let lam : ℝ := 1 / ((a : ℝ) + 1 - (v : ℝ))
        let mu : ℝ := ((a : ℝ) - (v : ℝ)) / ((a : ℝ) + 1 - (v : ℝ))
        have hlam : 0 ≤ lam := by positivity
        have hmu : 0 ≤ mu := by
          have : (v : ℝ) ≤ (a : ℝ) := Nat.cast_le.2 (le_of_lt hlt)
          exact div_nonneg (by linarith) (le_of_lt hden)
        have hsum : lam + mu = 1 := by
          dsimp only [lam, mu]; rw [← add_div]
          have : (1 : ℝ) + ((a : ℝ) - (v : ℝ)) = (a : ℝ) + 1 - (v : ℝ) := by ring
          rw [this]; exact div_self (ne_of_gt hden)
        have hcomb : lam * (v : ℝ) + mu * ((a : ℝ) + 1) = (a : ℝ) := by
          dsimp only [lam, mu]
          have hne : ((a : ℝ) + 1 - (v : ℝ)) ≠ 0 := ne_of_gt hden
          calc 1 / ((a : ℝ) + 1 - (v : ℝ)) * (v : ℝ) +
                ((a : ℝ) - (v : ℝ)) / ((a : ℝ) + 1 - (v : ℝ)) * ((a : ℝ) + 1)
              = ((v : ℝ) + ((a : ℝ) - (v : ℝ)) * ((a : ℝ) + 1)) / ((a : ℝ) + 1 - (v : ℝ)) := by
                ring
            _ = (a : ℝ) * ((a : ℝ) + 1 - (v : ℝ)) / ((a : ℝ) + 1 - (v : ℝ)) := by ring
            _ = (a : ℝ) := mul_div_cancel_right₀ _ hne
        have hlog := hconc.2 hv_pos ha1_pos hlam hmu hsum
        rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hcomb] at hlog
        have hLcomb : lam * L (v : ℝ) + mu * L ((a : ℝ) + 1) = L (a : ℝ) := by
          dsimp only [L]
          have h1 : lam * ((v : ℝ) - (a : ℝ)) + mu * ((a : ℝ) + 1 - (a : ℝ)) = 0 := by
            calc lam * ((v : ℝ) - (a : ℝ)) + mu * ((a : ℝ) + 1 - (a : ℝ))
                = (lam * (v : ℝ) + mu * ((a : ℝ) + 1)) - (lam + mu) * (a : ℝ) := by ring
              _ = (a : ℝ) - 1 * (a : ℝ) := by rw [hcomb, hsum]
              _ = 0 := by ring
          calc lam * (Real.log (a : ℝ) + α * ((v : ℝ) - (a : ℝ))) +
                mu * (Real.log (a : ℝ) + α * ((a : ℝ) + 1 - (a : ℝ)))
              = (lam + mu) * Real.log (a : ℝ) +
                α * (lam * ((v : ℝ) - (a : ℝ)) + mu * ((a : ℝ) + 1 - (a : ℝ))) := by ring
            _ = Real.log (a : ℝ) + α * ((a : ℝ) - (a : ℝ)) := by rw [hsum, h1]; ring
        have hDcomb : lam * D (v : ℝ) + mu * D ((a : ℝ) + 1) ≥ D (a : ℝ) := by
          dsimp only [D]; linarith
        rw [hDa, hDa1, mul_zero, add_zero] at hDcomb
        have hlam_pos : 0 < lam := div_pos zero_lt_one hden
        nlinarith
    · have hge : a + 1 ≤ v := by omega
      rcases eq_or_lt_of_le hge with rfl | hlt
      · push_cast; rw [hDa1]
      · have hden : (0 : ℝ) < (v : ℝ) - (a : ℝ) := by
          have : (a : ℝ) + 1 < (v : ℝ) := by exact_mod_cast hlt
          linarith
        let lam : ℝ := ((v : ℝ) - ((a : ℝ) + 1)) / ((v : ℝ) - (a : ℝ))
        let mu : ℝ := 1 / ((v : ℝ) - (a : ℝ))
        have hlam : 0 ≤ lam := by
          have : (a : ℝ) + 1 ≤ (v : ℝ) := by exact_mod_cast le_of_lt hlt
          exact div_nonneg (by linarith) (le_of_lt hden)
        have hmu : 0 ≤ mu := by positivity
        have hsum : lam + mu = 1 := by
          dsimp only [lam, mu]; rw [← add_div]
          have : (v : ℝ) - ((a : ℝ) + 1) + 1 = (v : ℝ) - (a : ℝ) := by ring
          rw [this]; exact div_self (ne_of_gt hden)
        have hcomb : lam * (a : ℝ) + mu * (v : ℝ) = (a : ℝ) + 1 := by
          dsimp only [lam, mu]
          have hne : ((v : ℝ) - (a : ℝ)) ≠ 0 := ne_of_gt hden
          calc ((v : ℝ) - ((a : ℝ) + 1)) / ((v : ℝ) - (a : ℝ)) * (a : ℝ) +
                1 / ((v : ℝ) - (a : ℝ)) * (v : ℝ)
              = (((v : ℝ) - ((a : ℝ) + 1)) * (a : ℝ) + (v : ℝ)) / ((v : ℝ) - (a : ℝ)) := by ring
            _ = ((a : ℝ) + 1) * ((v : ℝ) - (a : ℝ)) / ((v : ℝ) - (a : ℝ)) := by ring
            _ = (a : ℝ) + 1 := mul_div_cancel_right₀ _ hne
        have hlog := hconc.2 ha_pos hv_pos hlam hmu hsum
        rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hcomb] at hlog
        have hLcomb : lam * L (a : ℝ) + mu * L (v : ℝ) = L ((a : ℝ) + 1) := by
          dsimp only [L]
          have h1 : lam * ((a : ℝ) - (a : ℝ)) + mu * ((v : ℝ) - (a : ℝ)) = 1 := by
            dsimp only [mu]
            rw [sub_self, mul_zero, zero_add, one_div, inv_mul_cancel₀ (ne_of_gt hden)]
          calc lam * (Real.log (a : ℝ) + α * ((a : ℝ) - (a : ℝ))) +
                mu * (Real.log (a : ℝ) + α * ((v : ℝ) - (a : ℝ)))
              = (lam + mu) * Real.log (a : ℝ) +
                α * (lam * ((a : ℝ) - (a : ℝ)) + mu * ((v : ℝ) - (a : ℝ))) := by ring
            _ = Real.log (a : ℝ) + α * ((a : ℝ) + 1 - (a : ℝ)) := by rw [hsum, h1]; ring
        have hDcomb : lam * D (a : ℝ) + mu * D (v : ℝ) ≥ D ((a : ℝ) + 1) := by
          dsimp only [D]; linarith
        rw [hDa, hDa1, mul_zero, zero_add] at hDcomb
        have hmu_pos : 0 < mu := div_pos zero_lt_one hden
        nlinarith
  have hD_tail : ∀ r t : ℕ, 1 ≤ r → a + 1 + r ≤ t →
      (r : ℝ) * D ((a : ℝ) + 2) ≤ D (t : ℝ) := by
    intro r t hr ht
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.2 (by omega)
    have hden : (0 : ℝ) < (t : ℝ) - ((a : ℝ) + 1) := by
      have : (a : ℝ) + 1 + (r : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    let lam : ℝ := ((t : ℝ) - ((a : ℝ) + 2)) / ((t : ℝ) - ((a : ℝ) + 1))
    let mu : ℝ := 1 / ((t : ℝ) - ((a : ℝ) + 1))
    have hlam : 0 ≤ lam := by
      have : (a : ℝ) + 2 ≤ (t : ℝ) := by
        have h1 : a + 2 ≤ t := by omega
        exact_mod_cast h1
      exact div_nonneg (by linarith) (le_of_lt hden)
    have hmu : 0 ≤ mu := by positivity
    have hsum : lam + mu = 1 := by
      dsimp only [lam, mu]; rw [← add_div]
      have : (t : ℝ) - ((a : ℝ) + 2) + 1 = (t : ℝ) - ((a : ℝ) + 1) := by ring
      rw [this]; exact div_self (ne_of_gt hden)
    have hcomb : lam * ((a : ℝ) + 1) + mu * (t : ℝ) = (a : ℝ) + 2 := by
      dsimp only [lam, mu]
      have hne : ((t : ℝ) - ((a : ℝ) + 1)) ≠ 0 := ne_of_gt hden
      calc ((t : ℝ) - ((a : ℝ) + 2)) / ((t : ℝ) - ((a : ℝ) + 1)) * ((a : ℝ) + 1) +
            1 / ((t : ℝ) - ((a : ℝ) + 1)) * (t : ℝ)
          = (((t : ℝ) - ((a : ℝ) + 2)) * ((a : ℝ) + 1) + (t : ℝ)) /
            ((t : ℝ) - ((a : ℝ) + 1)) := by ring
        _ = ((a : ℝ) + 2) * ((t : ℝ) - ((a : ℝ) + 1)) / ((t : ℝ) - ((a : ℝ) + 1)) := by ring
        _ = (a : ℝ) + 2 := mul_div_cancel_right₀ _ hne
    have hlog := hconc.2 ha1_pos ht_pos hlam hmu hsum
    rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hcomb] at hlog
    have hLcomb : lam * L ((a : ℝ) + 1) + mu * L (t : ℝ) = L ((a : ℝ) + 2) := by
      dsimp only [L]
      have h1 : lam * ((a : ℝ) + 1 - (a : ℝ)) + mu * ((t : ℝ) - (a : ℝ)) = 2 := by
        calc lam * ((a : ℝ) + 1 - (a : ℝ)) + mu * ((t : ℝ) - (a : ℝ))
            = (lam * ((a : ℝ) + 1) + mu * (t : ℝ)) - (lam + mu) * (a : ℝ) := by ring
          _ = ((a : ℝ) + 2) - 1 * (a : ℝ) := by rw [hcomb, hsum]
          _ = 2 := by ring
      calc lam * (Real.log (a : ℝ) + α * ((a : ℝ) + 1 - (a : ℝ))) +
            mu * (Real.log (a : ℝ) + α * ((t : ℝ) - (a : ℝ)))
          = (lam + mu) * Real.log (a : ℝ) +
            α * (lam * ((a : ℝ) + 1 - (a : ℝ)) + mu * ((t : ℝ) - (a : ℝ))) := by ring
        _ = Real.log (a : ℝ) + α * ((a : ℝ) + 2 - (a : ℝ)) := by rw [hsum, h1]; ring
    have hDcomb : lam * D ((a : ℝ) + 1) + mu * D (t : ℝ) ≥ D ((a : ℝ) + 2) := by
      dsimp only [D]; linarith
    rw [hDa1, mul_zero, zero_add] at hDcomb
    have hDa2_nn : 0 ≤ D ((a : ℝ) + 2) := by
      have := hD_nonneg (a + 2) (by omega); push_cast at this; exact this
    have hmul : ((t : ℝ) - ((a : ℝ) + 1)) * D ((a : ℝ) + 2) ≤ D (t : ℝ) := by
      have := mul_le_mul_of_nonneg_left hDcomb (le_of_lt hden)
      have hcancel : ((t : ℝ) - ((a : ℝ) + 1)) * (mu * D (t : ℝ)) = D (t : ℝ) := by
        dsimp only [mu]
        rw [← mul_assoc, mul_one_div_cancel (ne_of_gt hden), one_mul]
      linarith
    have hr_le : (r : ℝ) ≤ (t : ℝ) - ((a : ℝ) + 1) := by
      have : (a : ℝ) + 1 + (r : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      linarith
    exact le_trans (mul_le_mul_of_nonneg_right hr_le hDa2_nn) hmul
  exact ⟨hDa, hDa1, hD_nonneg, hD_tail⟩

/-- Core optimality proof for Lemma `create x+1 containing a light` on a subset `S ⊆ Fin n`:
if `A` and `O` agree on `Sᶜ`, `A` has all values on `S` in `{twoX, twoX + 1, twoX + 2}`, all
`A_1`-bundles on `S` are heavy-only, and no `StepIn S`-path from `A_1` reaches
`{j ∈ S | dv A j = twoX ∨ (dv A j = twoX + 1 ∧ I.q < I.ldeg A j)}`, then
`∏ i ∈ S, dv O i ≤ ∏ i ∈ S, dv A i`. -/
private theorem prod_le_of_no_heavy_only_path {A O : BundleAllocation n m} {S : Finset (Fin n)}
    {twoX : ℕ} (hA : I.IsHeavyRespecting A) (hO : I.IsHeavyRespecting O) (htwoX : 0 < twoX)
    (hagree : ∀ v : Fin n, v ∉ S → A.bundle v = O.bundle v)
    (hrange : ∀ v ∈ S, twoX ≤ I.doubledVal A v ∧ I.doubledVal A v ≤ twoX + 2)
    (hho : ∀ v ∈ S, I.doubledVal A v = twoX + 2 → I.ldeg A v = 0)
    (hnopath : ∀ i ∈ S, I.doubledVal A i = twoX + 2 →
      ∀ j ∈ S, (HeavyAlloc.ofBundle A hA).ReachableIn S i j →
        I.doubledVal A j ≠ twoX ∧ ¬ (I.doubledVal A j = twoX + 1 ∧ I.q < I.ldeg A j)) :
    ∏ v ∈ S, I.doubledVal O v ≤ ∏ v ∈ S, I.doubledVal A v := by
  classical
  have hsum_S : ∑ v ∈ S, I.doubledVal O v = ∑ v ∈ S, I.doubledVal A v := by
    have htotA := I.sum_doubledVal hA.1
    have htotO := I.sum_doubledVal hO.1
    have hsplit (X : BundleAllocation n m) :
        ∑ v ∈ S, I.doubledVal X v + ∑ v ∈ Sᶜ, I.doubledVal X v = ∑ v : Fin n, I.doubledVal X v := by
      rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
    have hC : ∑ v ∈ Sᶜ, I.doubledVal O v = ∑ v ∈ Sᶜ, I.doubledVal A v :=
      Finset.sum_congr rfl fun v hv => by
        have hnot : v ∉ S := Finset.mem_compl.1 hv
        simp only [HalfIntInstance.doubledVal_eq_mul_add, HalfIntInstance.hdeg_eq_card,
          HalfIntInstance.ldeg_eq_card,
          hagree v hnot]
    have := hsplit A; have := hsplit O; omega
  let A1 := S.filter fun v => I.doubledVal A v = twoX + 2
  rcases A1.eq_empty_or_nonempty with hA1_empty | ⟨i₀, hi₀⟩
  · -- No `x + 1` bundles in `S`, so `A` is balanced on `S`!
    refine prod_le_of_balanced_nat S (I.doubledVal A)
      (I.doubledVal O) hsum_S.symm fun u hu v hv => ?_
    have huR := hrange u hu; have hvR := hrange v hv
    have hu2 : I.doubledVal A u ≠ twoX + 2 := fun h => by
      have : u ∈ A1 := Finset.mem_filter.2 ⟨hu, h⟩
      rw [hA1_empty] at this; exact Finset.notMem_empty _ this
    have hv2 : I.doubledVal A v ≠ twoX + 2 := fun h => by
      have : v ∈ A1 := Finset.mem_filter.2 ⟨hv, h⟩
      rw [hA1_empty] at this; exact Finset.notMem_empty _ this
    omega
  · -- If some `v ∈ S` has `doubledVal O v = 0`, product on `S` is `0`.
    by_cases hO_pos : ∀ v ∈ S, 0 < I.doubledVal O v
    · set HA := HeavyAlloc.ofBundle A hA
      set HO := HeavyAlloc.ofBundle O hO
      have hi₀S : i₀ ∈ S := (Finset.mem_filter.1 hi₀).1
      have hi₀_dv : I.doubledVal A i₀ = twoX + 2 := (Finset.mem_filter.1 hi₀).2
      have hi₀_ld0 : I.ldeg A i₀ = 0 := hho i₀ hi₀S hi₀_dv
      set k := I.hdeg A i₀
      have hk_mul : k * I.heavyDoubled = twoX + 2 := by
        have h1 : I.doubledVal A i₀ = I.heavyDoubled * I.hdeg A i₀ + 2 * I.ldeg A i₀ := rfl
        rw [hi₀_ld0, mul_zero, add_zero, mul_comm, hi₀_dv] at h1
        exact h1.symm
      have hk_pos : 1 ≤ k := by
        by_contra h0; have hk0 : k = 0 := by omega
        rw [hk0, zero_mul] at hk_mul; omega
      let U := S.filter fun u => ∃ i ∈ A1, HA.ReachableIn S i u
      have hA1_sub_U : A1 ⊆ U := fun i hi =>
        Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hi).1, i, hi, Relation.ReflTransGen.refl⟩
      -- Every `u ∈ U` has `hdeg A u = k` (if `u ∈ A1`) or `hdeg A u = k - 1` (if `u ∉ A1`).
      have hU_hdeg : ∀ u ∈ U,
          (u ∈ A1 → I.hdeg A u = k) ∧ (u ∉ A1 → I.hdeg A u = k - 1) := by
        intro u hu
        have huS : u ∈ S := (Finset.mem_filter.1 hu).1
        obtain ⟨i, hiA1, hreach⟩ := (Finset.mem_filter.1 hu).2
        have hhd_def : I.heavyDoubled = 2 * I.q + 1 := rfl
        have h1 : I.doubledVal A u = I.heavyDoubled * I.hdeg A u + 2 * I.ldeg A u := rfl
        constructor
        · intro hu1
          have hdv : I.doubledVal A u = twoX + 2 := (Finset.mem_filter.1 hu1).2
          have hld : I.ldeg A u = 0 := hho u huS hdv
          rw [hld, mul_zero, add_zero, hdv, ← hk_mul, mul_comm] at h1
          exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < I.heavyDoubled) h1.symm
        · intro hu_not1
          have hno := hnopath i (Finset.mem_filter.1 hiA1).1
            (Finset.mem_filter.1 hiA1).2 u huS hreach
          have huR := hrange u huS
          have hdv : I.doubledVal A u = twoX + 1 := by
            have : I.doubledVal A u ≠ twoX + 2 := fun h =>
              hu_not1 (Finset.mem_filter.2 ⟨huS, h⟩)
            omega
          have hld_le : I.ldeg A u ≤ I.q := by
            by_contra hgt; exact hno.2 ⟨hdv, by omega⟩
          -- `hdeg A u * (2q + 1) + 2 * ldeg A u = twoX + 1 = k * (2q + 1) - 1`.
          -- Since `2 * ldeg A u + 1 ≤ 2q + 1`, we get `hdeg A u = k - 1`!
          have hmul_le : I.hdeg A u * I.heavyDoubled ≤ (k - 1) * I.heavyDoubled := by
            by_contra hgt
            have hge : k ≤ I.hdeg A u := by
              have : ¬ I.hdeg A u ≤ k - 1 := fun h =>
                hgt (Nat.mul_le_mul_right _ h)
              omega
            have hmul := Nat.mul_le_mul_right I.heavyDoubled hge
            rw [mul_comm] at h1; omega
          have hmul_ge : (k - 1) * I.heavyDoubled ≤ I.hdeg A u * I.heavyDoubled := by
            have hkm1 : (k - 1) * I.heavyDoubled + I.heavyDoubled = k * I.heavyDoubled := by
              have : k = (k - 1) + 1 := by omega
              conv_rhs => rw [this, Nat.add_mul, one_mul]
            rw [mul_comm] at h1; omega
          have heq_mul : I.hdeg A u * I.heavyDoubled = (k - 1) * I.heavyDoubled :=
            le_antisymm hmul_le hmul_ge
          exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < I.heavyDoubled) heq_mul
      -- Every heavy good owned by `U` in `A` is STILL owned by `U` in `O`!
      have hU_closed : ∀ g : { g : Fin m // I.IsHeavyGood g }, HA.owner g ∈ U → HO.owner g ∈ U := by
        intro g hgU
        have hgS : HA.owner g ∈ S := (Finset.mem_filter.1 hgU).1
        -- First check `HO.owner g ∈ S`: if `HO.owner g ∉ S`, then `A` and `O` agree on `HO.owner
        -- g`,
        -- so `g ∈ O.bundle (HO.owner g) = A.bundle (HO.owner g)`, forcing `HA.owner g = HO.owner
        -- g`,
        -- contradicting `HA.owner g ∈ S`!
        have hHO_S : HO.owner g ∈ S := by
          by_contra hnotS
          have hgO : g.1 ∈ O.bundle (HO.owner g) :=
            (HeavyAlloc.ofBundle_owner_eq_iff hO g (HO.owner g)).1 rfl
          have hgA : g.1 ∈ A.bundle (HO.owner g) := (hagree (HO.owner g) hnotS).symm ▸ hgO
          have heq : HA.owner g = HO.owner g :=
            (HeavyAlloc.ofBundle_owner_eq_iff hA g (HO.owner g)).2 hgA
          exact hnotS (heq ▸ hgS)
        obtain ⟨i, hiA1, hreach⟩ := (Finset.mem_filter.1 hgU).2
        refine Finset.mem_filter.2 ⟨hHO_S, i, hiA1, ?_⟩
        exact Relation.ReflTransGen.tail hreach ⟨hgS, hHO_S, g, rfl, HO.heavy_mem g⟩
      -- Therefore `∑ u ∈ U, I.hdeg A u ≤ ∑ u ∈ U, I.hdeg O u`!
      have hsum_hdeg_U : ∑ u ∈ U, I.hdeg A u ≤ ∑ u ∈ U, I.hdeg O u := by
        have hcard (X : BundleAllocation n m) (hX : I.IsHeavyRespecting X) :
            ∑ u ∈ U, I.hdeg X u =
              (Finset.univ.filter fun g : { g : Fin m // I.IsHeavyGood g } =>
                (HeavyAlloc.ofBundle X hX).owner g ∈ U).card := by
          trans ∑ u ∈ U, (HeavyAlloc.ofBundle X hX).hdeg u
          · exact Finset.sum_congr rfl fun u _ => (HeavyAlloc.ofBundle_hdeg hX u).symm
          · simp only [HeavyAlloc.hdeg_eq_card, Finset.card_filter]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun g _ => ?_
            by_cases hmem : (HeavyAlloc.ofBundle X hX).owner g ∈ U
            · simp [hmem]
            · simp [hmem]
        rw [hcard A hA, hcard O hO]
        exact Finset.card_le_card fun g hg =>
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hU_closed g (Finset.mem_filter.1 hg).2⟩
      -- Compute `∑ u ∈ U, I.hdeg A u = U.card * (k - 1) + A1.card`.
      have hsum_A_U : ∑ u ∈ U, I.hdeg A u = U.card * (k - 1) + A1.card := by
        have h1 : ∑ u ∈ U, I.hdeg A u =
            ∑ u ∈ U, ((k - 1) + if u ∈ A1 then 1 else 0) :=
          Finset.sum_congr rfl fun u hu => by
            by_cases hu1 : u ∈ A1
            · simp only [hu1, ↓reduceIte]; have := (hU_hdeg u hu).1 hu1; omega
            · simp only [hu1, ↓reduceIte, add_zero]; exact (hU_hdeg u hu).2 hu1
        rw [h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
          ← Finset.card_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.2 hA1_sub_U]
      -- Define excess `r u := I.hdeg O u - (k - 1)` on `U`, and deduce `A1.card ≤ ∑ u ∈ U, r u`!
      let r : Fin n → ℕ := fun u => I.hdeg O u - (k - 1)
      have hsum_r : A1.card ≤ ∑ u ∈ U, r u := by
        have h1 : ∑ u ∈ U, I.hdeg O u ≤ ∑ u ∈ U, ((k - 1) + r u) :=
          Finset.sum_le_sum fun u _ => by dsimp only [r]; omega
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at h1
        omega
      -- Now apply `log_secant_excess twoX htwoX`!
      obtain ⟨hDa, hDa1, hD_nn, hD_tail⟩ := log_secant_excess twoX htwoX
      let α : ℝ := Real.log ((twoX : ℝ) + 1) - Real.log (twoX : ℝ)
      let L : ℝ → ℝ := fun t => Real.log (twoX : ℝ) + α * (t - (twoX : ℝ))
      let D : ℝ → ℝ := fun t => L t - Real.log t
      have hsum_L : ∑ v ∈ S, L (I.doubledVal O v : ℝ) = ∑ v ∈ S, L (I.doubledVal A v : ℝ) := by
        simp only [L, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
        have hcast : (∑ v ∈ S, (I.doubledVal O v : ℝ)) = ∑ v ∈ S, (I.doubledVal A v : ℝ) := by
          exact_mod_cast hsum_S
        rw [hcast]
      have hsum_DA : ∑ v ∈ S, D (I.doubledVal A v : ℝ) =
          (A1.card : ℝ) * D ((twoX : ℝ) + 2) := by
        have h1 : ∑ v ∈ S, D (I.doubledVal A v : ℝ) =
            ∑ v ∈ S, (if v ∈ A1 then D ((twoX : ℝ) + 2) else 0) :=
          Finset.sum_congr rfl fun v hv => by
            by_cases hv1 : v ∈ A1
            · have hdv : I.doubledVal A v = twoX + 2 := (Finset.mem_filter.1 hv1).2
              simp only [hv1, ↓reduceIte, hdv, Nat.cast_add, Nat.cast_ofNat]
            · have hvR := hrange v hv
              have hne2 : I.doubledVal A v ≠ twoX + 2 := fun h =>
                hv1 (Finset.mem_filter.2 ⟨hv, h⟩)
              simp only [hv1, ↓reduceIte]
              have : I.doubledVal A v = twoX ∨ I.doubledVal A v = twoX + 1 := by omega
              rcases this with h | h
              · rw [h]; exact hDa
              · rw [h, Nat.cast_add, Nat.cast_one]; exact hDa1
        rw [h1, Finset.sum_ite_mem, Finset.inter_eq_right.2 (Finset.filter_subset _ _),
          Finset.sum_const, nsmul_eq_mul]
      have hsum_DO_ge : (A1.card : ℝ) * D ((twoX : ℝ) + 2) ≤
          ∑ v ∈ S, D (I.doubledVal O v : ℝ) := by
        have hU_sub_S : U ⊆ S := Finset.filter_subset _ _
        have h1 : ∑ u ∈ U, D (I.doubledVal O u : ℝ) ≤ ∑ v ∈ S, D (I.doubledVal O v : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hU_sub_S fun v hv _ => hD_nn _ (hO_pos v hv)
        have h2 : ∑ u ∈ U, (r u : ℝ) * D ((twoX : ℝ) + 2) ≤
            ∑ u ∈ U, D (I.doubledVal O u : ℝ) := by
          refine Finset.sum_le_sum fun u hu => ?_
          by_cases hr0 : r u = 0
          · rw [hr0, Nat.cast_zero, zero_mul]; exact hD_nn _ (hO_pos u (hU_sub_S hu))
          · have hr1 : 1 ≤ r u := by omega
            have hdv_ge : twoX + 1 + r u ≤ I.doubledVal O u := by
              have hdv : I.heavyDoubled * I.hdeg O u ≤ I.doubledVal O u := by
                have : I.doubledVal O u = I.heavyDoubled * I.hdeg O u + 2 * I.ldeg O u := rfl
                omega
              have hhd : I.hdeg O u = k + (r u - 1) := by dsimp only [r] at *; omega
              have hhd_ge1 : 1 ≤ I.heavyDoubled := I.heavyDoubled_pos
              have hmul : I.heavyDoubled * I.hdeg O u =
                  k * I.heavyDoubled + (r u - 1) * I.heavyDoubled := by
                rw [hhd, mul_comm, Nat.add_mul]
              have htail : r u - 1 ≤ (r u - 1) * I.heavyDoubled :=
                Nat.le_mul_of_pos_right _ (by omega)
              omega
            exact hD_tail (r u) (I.doubledVal O u) hr1 hdv_ge
        have hDa2_nn : 0 ≤ D ((twoX : ℝ) + 2) := by
          have := hD_nn (twoX + 2) (by omega); push_cast at this; exact this
        have h3 : (A1.card : ℝ) * D ((twoX : ℝ) + 2) ≤
            (∑ u ∈ U, (r u : ℝ)) * D ((twoX : ℝ) + 2) := by
          refine mul_le_mul_of_nonneg_right ?_ hDa2_nn
          exact_mod_cast hsum_r
        rw [Finset.sum_mul] at h3
        exact le_trans h3 (le_trans h2 h1)
      -- Deduce `∑ log(O v) ≤ ∑ log(A v)` and exponentiate!
      have hsum_log : ∑ v ∈ S, Real.log (I.doubledVal O v : ℝ) ≤
          ∑ v ∈ S, Real.log (I.doubledVal A v : ℝ) := by
        have hO_eq : ∑ v ∈ S, D (I.doubledVal O v : ℝ) =
            (∑ v ∈ S, L (I.doubledVal O v : ℝ)) - ∑ v ∈ S, Real.log (I.doubledVal O v : ℝ) :=
          Finset.sum_sub_distrib _ _
        have hA_eq : ∑ v ∈ S, D (I.doubledVal A v : ℝ) =
            (∑ v ∈ S, L (I.doubledVal A v : ℝ)) - ∑ v ∈ S, Real.log (I.doubledVal A v : ℝ) :=
          Finset.sum_sub_distrib _ _
        linarith
      have hexp := Real.exp_le_exp.2 hsum_log
      rw [Real.exp_sum, Real.exp_sum] at hexp
      have hprod_real : (∏ v ∈ S, (I.doubledVal O v : ℝ)) ≤
          ∏ v ∈ S, (I.doubledVal A v : ℝ) := by
        have h1 : ∏ v ∈ S, Real.exp (Real.log (I.doubledVal O v : ℝ)) =
            ∏ v ∈ S, (I.doubledVal O v : ℝ) :=
          Finset.prod_congr rfl fun v hv => Real.exp_log (Nat.cast_pos.2 (hO_pos v hv))
        have h2 : ∏ v ∈ S, Real.exp (Real.log (I.doubledVal A v : ℝ)) =
            ∏ v ∈ S, (I.doubledVal A v : ℝ) :=
          Finset.prod_congr rfl fun v hv =>
            Real.exp_log (Nat.cast_pos.2 (by have := (hrange v hv).1; omega))
        rwa [h1, h2] at hexp
      exact_mod_cast hprod_real
    · push Not at hO_pos
      obtain ⟨v₀, hv₀S, hv₀0⟩ := hO_pos
      have h0 : ∏ v ∈ S, I.doubledVal O v = 0 :=
        Finset.prod_eq_zero hv₀S (by omega)
      rw [h0]; exact Nat.zero_le _

/-- **Lemma `create x+1 containing a light` (`main.tex:969`)**: for any heavy-respecting allocation
`A` whose bundle values all lie in `{x, x + 1/2, x + 1}` (`0 < twoX`) with all bundles in `A_1`
heavy-only, if `A` is suboptimal then there is an alternating path starting with an `A`-edge from
an agent in `A_1` and ending in either `A_0` or an agent in `A_{1/2}` owning more than `⌊s⌋`
(`I.q`) light goods. -/
theorem lemma_create_x_plus_one_light {A : BundleAllocation n m} {hn : 0 < n} {twoX : ℕ}
    (hA : I.IsHeavyRespecting A) (htwoX : 0 < twoX)
    (hrange : ∀ v : Fin n, twoX ≤ I.doubledVal A v ∧ I.doubledVal A v ≤ twoX + 2)
    (hho : ∀ v : Fin n, I.doubledVal A v = twoX + 2 → I.ldeg A v = 0)
    (hsub : ¬ I.IsNSWOptimal A) :
    ∃ i j : Fin n,
      I.doubledVal A i = twoX + 2 ∧
      (HeavyAlloc.ofBundle A hA).Reachable i j ∧
      (I.doubledVal A j = twoX ∨ (I.doubledVal A j = twoX + 1 ∧ I.q < I.ldeg A j)) := by
  by_contra hno
  push Not at hno
  apply hsub
  refine ⟨hA, fun O hO => (I.nsw_le_nsw_iff_doubledProd_le hn hO hA).2 ?_⟩
  have hprod := prod_le_of_no_heavy_only_path (S := Finset.univ) hA hO htwoX
    (fun v hv => absurd (Finset.mem_univ v) hv)
    (fun v _ => hrange v)
    (fun v _ => hho v)
    (fun i _ hi j _ hreach => by
      have hR : (HeavyAlloc.ofBundle A hA).Reachable i j := by
        clear * - hreach
        induction hreach with
        | refl => exact Relation.ReflTransGen.refl
        | @tail b c _ hstep ih => exact Relation.ReflTransGen.tail ih hstep.2.2
      have h := hno i j hi hR
      exact ⟨h.1, fun ⟨h1, h2⟩ => absurd h2 (not_lt.2 (h.2 h1))⟩)
  exact hprod

/-- **Lemma `create x+1 containing a light` on `N_s` (`main.tex:969`, `main.tex:1000`)**: for any
small-bundle candidate `A` with all bundles in `A_1` heavy-only, if `A` is suboptimal then there is
an alternating path inside `N_s` from `A_1` to `A_0` or `{j ∈ A_{1/2} | I.q < I.ldeg A j}`. -/
theorem lemma_create_x_plus_one_light_candidate {H : HeavyAlloc I} {B A : BundleAllocation n m}
    {hn : 0 < n} (hH : H.IsLexMin) (hB : I.IsGreedyLightExt H B hn)
    (hA : I.IsSmallBundleCandidate B hn A) (htwoX : 0 < I.minDoubledVal B hn)
    (hho : ∀ v ∈ I.smallAgents B hn,
      I.doubledVal A v = I.minDoubledVal B hn + 2 → I.ldeg A v = 0)
    (hsub : ¬ I.IsNSWOptimal A) :
    ∃ i ∈ I.smallAgents B hn, ∃ j ∈ I.smallAgents B hn,
      I.doubledVal A i = I.minDoubledVal B hn + 2 ∧
      (HeavyAlloc.ofBundle A hA.1).ReachableIn (I.smallAgents B hn) i j ∧
      (I.doubledVal A j = I.minDoubledVal B hn ∨
        (I.doubledVal A j = I.minDoubledVal B hn + 1 ∧ I.q < I.ldeg A j)) := by
  by_contra hno
  push Not at hno
  obtain ⟨O, hO, hlt⟩ :=
    (not_isNSWOptimal_iff_exists_candidate_halfCount_lt hH hB hA htwoX).1 hsub
  have hprod_S := prod_le_of_no_heavy_only_path (S := I.smallAgents B hn) hA.1 hO.1 htwoX
    (fun v hv => by
      have hvL : v ∈ I.largeAgents B hn := by
        rw [I.mem_largeAgents]; rw [I.mem_smallAgents] at hv; omega
      exact (hA.2.1 v hvL).trans (hO.2.1 v hvL).symm)
    hA.2.2 hho
    (fun i hi hi2 j hj hreach => by
      have h := hno i hi j hj hi2 hreach
      exact ⟨h.1, fun ⟨h1, h2⟩ => absurd h2 (not_lt.2 (h.2 h1))⟩)
  have hprod_L : ∏ v ∈ I.largeAgents B hn, I.doubledVal O v =
      ∏ v ∈ I.largeAgents B hn, I.doubledVal A v :=
    Finset.prod_congr rfl fun v hv => by
      simp only [HalfIntInstance.doubledVal_eq_mul_add, HalfIntInstance.hdeg_eq_card,
        HalfIntInstance.ldeg_eq_card,
        hO.2.1 v hv, hA.2.1 v hv]
  have hprod_all : I.doubledProd O ≤ I.doubledProd A := by
    have hsplit (X : BundleAllocation n m) :
        I.doubledProd X = (∏ v ∈ I.smallAgents B hn, I.doubledVal X v) *
          (∏ v ∈ I.largeAgents B hn, I.doubledVal X v) := by
      rw [HalfIntInstance.doubledProd_eq_prod, ← I.smallAgents_union_largeAgents B hn,
        Finset.prod_union (I.disjoint_smallAgents_largeAgents B hn)]
    rw [hsplit O, hsplit A, hprod_L]
    exact Nat.mul_le_mul_right _ hprod_S
  have hhalf_le := (candidate_doubledProd_le_iff_halfCount_le hO hA htwoX).1 hprod_all
  omega

/-- Constructive augmentation step of Lemma `create x+1 containing a light` (`main.tex:970`):
given a `ReachableIn`-path in `N_s` from a heavy-only `i ∈ A_1` to `j ∈ A_0` or
`j ∈ A_{1/2}` with `I.q < I.ldeg A j`, augmenting the path and moving `I.q` light goods from `j`
to `i` produces a small-bundle candidate `A'` that EITHER increases `halfCount` by `2` (if
`j ∈ A_0`) OR preserves `halfCount` and creates a light-containing `x + 1` bundle at `j`. -/
theorem lemma_augment_from_heavy_only {B A : BundleAllocation n m} {hn : 0 < n}
    (hA : I.IsSmallBundleCandidate B hn A)
    {i j : Fin n} (hiS : i ∈ I.smallAgents B hn) (hjS : j ∈ I.smallAgents B hn)
    (hi1 : I.doubledVal A i = I.minDoubledVal B hn + 2) (hi_ld0 : I.ldeg A i = 0)
    (hreach : (HeavyAlloc.ofBundle A hA.1).ReachableIn (I.smallAgents B hn) i j)
    (hj : I.doubledVal A j = I.minDoubledVal B hn ∨
      (I.doubledVal A j = I.minDoubledVal B hn + 1 ∧ I.q < I.ldeg A j)) :
    ∃ A' : BundleAllocation n m,
      I.IsSmallBundleCandidate B hn A' ∧
      ((I.doubledVal A j = I.minDoubledVal B hn ∧
          I.halfCount B hn A' = I.halfCount B hn A + 2) ∨
       (I.doubledVal A j = I.minDoubledVal B hn + 1 ∧
          I.halfCount B hn A' = I.halfCount B hn A ∧
          I.doubledVal A' j = I.minDoubledVal B hn + 2 ∧ 0 < I.ldeg A' j)) := by
  classical
  set twoX := I.minDoubledVal B hn
  set S := I.smallAgents B hn
  set HA := HeavyAlloc.ofBundle A hA.1
  have hij : i ≠ j := by intro h; subst h; rcases hj with h | ⟨h, _⟩ <;> omega
  obtain ⟨HA', hHA'i, hHA'j, hHA'oth, hHA'keep⟩ := HA.exists_augment_in hij hreach
  have hHA'i' : HA'.hdeg i + 1 = I.hdeg A i := by rwa [HeavyAlloc.ofBundle_hdeg hA.1] at hHA'i
  have hHA'j' : HA'.hdeg j = I.hdeg A j + 1 := by rwa [HeavyAlloc.ofBundle_hdeg hA.1] at hHA'j
  have hHA'oth' (v : Fin n) (hvi : v ≠ i) (hvj : v ≠ j) : HA'.hdeg v = I.hdeg A v := by
    have := hHA'oth v hvi hvj; rwa [HeavyAlloc.ofBundle_hdeg hA.1] at this
  have hhd_def : I.heavyDoubled = 2 * I.q + 1 := rfl
  have hagree_out : ∀ g : { g : Fin m // I.IsHeavyGood g },
      (HA.owner g ∈ S ↔ HA'.owner g ∈ S) ∧ (HA.owner g ∉ S → HA'.owner g = HA.owner g) := by
    intro g
    refine ⟨⟨fun hgS => ?_, fun hg'S => ?_⟩, hHA'keep g⟩
    · by_contra hnot
      -- Impossible since total heavies outside `S` is conserved, wait: prove directly via
      -- `hHA'keep` and cardinality or check `hHA'oth`!
      have hcard_eq : (Finset.univ.filter fun g : { g : Fin m // I.IsHeavyGood g } =>
          HA.owner g ∉ S).card =
          (Finset.univ.filter fun g : { g : Fin m // I.IsHeavyGood g } =>
          HA'.owner g ∉ S).card := by
        have hsum_out (K : HeavyAlloc I) :
            (Finset.univ.filter fun g : { g : Fin m // I.IsHeavyGood g } => K.owner g ∉ S).card =
              ∑ v ∈ Sᶜ, K.hdeg v := by
          simp only [HeavyAlloc.hdeg_eq_card, Finset.card_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun g' _ => ?_
          by_cases hm : K.owner g' ∈ S
          · simp [hm]
          · simp [hm]
        rw [hsum_out HA, hsum_out HA']
        refine Finset.sum_congr rfl fun v hv => ?_
        have hvnot : v ∉ S := Finset.mem_compl.1 hv
        have hvi : v ≠ i := fun h => hvnot (h ▸ hiS)
        have hvj : v ≠ j := fun h => hvnot (h ▸ hjS)
        exact (hHA'oth v hvi hvj).symm
      have hsub : Finset.univ.filter (fun g : { g : Fin m // I.IsHeavyGood g } => HA.owner g ∉ S) ⊆
          Finset.univ.filter (fun g : { g : Fin m // I.IsHeavyGood g } => HA'.owner g ∉ S) :=
        fun g' hg' => Finset.mem_filter.2 ⟨Finset.mem_univ _, by
          rw [hHA'keep g' (Finset.mem_filter.1 hg').2]; exact (Finset.mem_filter.1 hg').2⟩
      have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
      have hg_in : g ∈ Finset.univ.filter
          (fun g : { g : Fin m // I.IsHeavyGood g } => HA.owner g ∉ S) :=
        heq ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, hnot⟩
      exact (Finset.mem_filter.1 hg_in).2 hgS
    · by_contra hnot
      rw [hHA'keep g hnot] at hg'S
      exact hnot hg'S
  -- Show `I.q ≤ I.ldeg A j` in BOTH branches (`j ∈ A_0` or `j ∈ A_{1/2}` with `I.q < ldeg A j`).
  have hj_ld : I.q ≤ I.ldeg A j := by
    rcases hj with hj0 | ⟨_, hld⟩
    · -- Since `i ∈ A_1` is heavy-only (`hdeg A i * heavyDoubled = twoX + 2`), `j ∈ A_0` has
      -- `hdeg A j ≤ hdeg A i - 2` (same parity as `twoX + 2` and `< twoX + 2`), so
      -- `2 * ldeg A j ≥ 2 * (2q + 1) - 2 = 4q ≥ 2q`!
      have hi_dv : I.doubledVal A i = I.heavyDoubled * I.hdeg A i + 2 * I.ldeg A i := rfl
      have hj_dv : I.doubledVal A j = I.heavyDoubled * I.hdeg A j + 2 * I.ldeg A j := rfl
      have hlt : I.hdeg A j < I.hdeg A i := by
        by_contra hge
        have hmul := Nat.mul_le_mul_left I.heavyDoubled (show I.hdeg A i ≤ I.hdeg A j by omega)
        omega
      have hmul : I.heavyDoubled * (I.hdeg A j + 1) ≤ I.heavyDoubled * I.hdeg A i :=
        Nat.mul_le_mul_left _ (by omega)
      rw [mul_add, mul_one] at hmul; omega
    · omega
  -- Define target doubled values `t` on `S`:
  -- `i ↦ twoX + 1`, `j ↦ twoX + 1` (if `j ∈ A_0`) or `twoX + 2` (if `j ∈ A_{1/2}`), others
  -- unchanged.
  let t : Fin n → ℕ := fun v =>
    if v = i then twoX + 1
    else if v = j then (if I.doubledVal A j = twoX then twoX + 1 else twoX + 2)
    else I.doubledVal A v
  have ht_sum : ∑ v ∈ S, t v = ∑ v ∈ S, I.doubledVal A v := by
    have hj_in : j ∈ S.erase i := Finset.mem_erase.2 ⟨hij.symm, hjS⟩
    have hexp (f : Fin n → ℕ) : ∑ v ∈ S, f v = f i + f j + ∑ v ∈ (S.erase i).erase j, f v := by
      rw [← Finset.add_sum_erase S f hiS, ← Finset.add_sum_erase (S.erase i) f hj_in]; omega
    rw [hexp t, hexp (I.doubledVal A)]
    have hrest : ∑ v ∈ (S.erase i).erase j, t v = ∑ v ∈ (S.erase i).erase j, I.doubledVal A v :=
      Finset.sum_congr rfl fun v hv => by
        have hvj := (Finset.mem_erase.1 hv).1
        have hvi := (Finset.mem_erase.1 (Finset.mem_erase.1 hv).2).1
        simp [t, hvi, hvj]
    rw [hrest]; simp only [t, ↓reduceIte, hij.symm]
    rcases hj with hj0 | ⟨hj1, _⟩
    · simp only [hj0, ↓reduceIte]; omega
    · have hne : I.doubledVal A j ≠ twoX := by omega
      simp only [hne, ↓reduceIte]; omega
  have ht_feas : ∀ v ∈ S, I.heavyDoubled * HA'.hdeg v ≤ t v ∧
      (t v - I.heavyDoubled * HA'.hdeg v) % 2 = 0 := by
    intro v hv
    by_cases hvi : v = i
    · rw [hvi]
      have h1 : I.doubledVal A i = I.heavyDoubled * I.hdeg A i + 2 * I.ldeg A i := rfl
      have h2 : I.heavyDoubled * HA'.hdeg i + I.heavyDoubled = I.heavyDoubled * I.hdeg A i := by
        rw [← hHA'i', mul_add, mul_one]
      simp only [t, ↓reduceIte]; omega
    · by_cases hvj : v = j
      · rw [hvj]
        have h1 : I.doubledVal A j = I.heavyDoubled * I.hdeg A j + 2 * I.ldeg A j := rfl
        have h2 : I.heavyDoubled * HA'.hdeg j = I.heavyDoubled * I.hdeg A j + I.heavyDoubled := by
          rw [hHA'j', mul_add, mul_one]
        simp only [t, hij.symm, ↓reduceIte]
        rcases hj with hj0 | ⟨hj1, hld⟩
        · simp only [hj0, ↓reduceIte]; omega
        · have hne : I.doubledVal A j ≠ twoX := by omega
          simp only [hne, ↓reduceIte]; omega
      · simp only [t, hvi, hvj, ↓reduceIte, hHA'oth' v hvi hvj]
        have h1 : I.doubledVal A v = I.heavyDoubled * I.hdeg A v + 2 * I.ldeg A v := rfl
        omega
  obtain ⟨A', hA'hr, hA'out, _, hA'hd, hA'dv⟩ :=
    recombine_on_subset hA.1 HA' (fun g => (hagree_out g).2) (fun g => (hagree_out g).1.1)
      t ht_sum ht_feas
  have hA'cand : I.IsSmallBundleCandidate B hn A' := by
    refine ⟨hA'hr, fun v hvL => ?_, fun v hvS => ?_⟩
    · have hvnot : v ∉ S := by
        rw [I.mem_largeAgents] at hvL; rw [I.mem_smallAgents]; omega
      rw [hA'out v hvnot, hA.2.1 v hvL]
    · rw [hA'dv v hvS]
      by_cases hvi : v = i
      · simp only [t, hvi, ↓reduceIte]; omega
      · by_cases hvj : v = j
        · simp only [t, hvj, ↓reduceIte]; split_ifs <;> omega
        · simp only [t, hvi, hvj, ↓reduceIte]; exact hA.2.2 v hvS
  refine ⟨A', hA'cand, ?_⟩
  rcases hj with hj0 | ⟨hj1, hld⟩
  · refine Or.inl ⟨hj0, ?_⟩
    have hset : S.filter (fun v => I.doubledVal A' v = twoX + 1) =
        insert i (insert j (S.filter fun v => I.doubledVal A v = twoX + 1)) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hvS, hvd⟩
        rw [hA'dv v hvS] at hvd
        by_cases hvi : v = i
        · exact Or.inl hvi
        · by_cases hvj : v = j
          · exact Or.inr (Or.inl hvj)
          · simp only [t, hvi, hvj, ↓reduceIte] at hvd
            exact Or.inr (Or.inr ⟨hvS, hvd⟩)
      · rintro (hvi | hvj | ⟨hvS, hvd⟩)
        · rw [hvi]; exact ⟨hiS, by rw [hA'dv i hiS]; simp [t]⟩
        · rw [hvj]; exact ⟨hjS, by rw [hA'dv j hjS]; simp [t, hij.symm, hj0]⟩
        · have hvi : v ≠ i := by intro h; subst h; omega
          have hvj : v ≠ j := by intro h; subst h; omega
          exact ⟨hvS, by rw [hA'dv v hvS]; simp [t, hvi, hvj, hvd]⟩
    have hi_not : i ∉ insert j (S.filter fun v => I.doubledVal A v = twoX + 1) := by
      simp only [Finset.mem_insert, Finset.mem_filter]; omega
    have hj_not : j ∉ S.filter fun v => I.doubledVal A v = twoX + 1 := by
      simp only [Finset.mem_filter]; omega
    change (S.filter fun v => I.doubledVal A' v = twoX + 1).card =
      (S.filter fun v => I.doubledVal A v = twoX + 1).card + 2
    rw [hset, Finset.card_insert_of_notMem hi_not, Finset.card_insert_of_notMem hj_not]
  · refine Or.inr ⟨hj1, ?_, ?_, ?_⟩
    · have hset : S.filter (fun v => I.doubledVal A' v = twoX + 1) =
          insert i ((S.filter fun v => I.doubledVal A v = twoX + 1).erase j) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨hvS, hvd⟩
          rw [hA'dv v hvS] at hvd
          by_cases hvi : v = i
          · exact Or.inl hvi
          · by_cases hvj : v = j
            · rw [hvj] at hvd
              have hne : I.doubledVal A j ≠ twoX := by omega
              simp only [t, hij.symm, hne, ↓reduceIte] at hvd; omega
            · simp only [t, hvi, hvj, ↓reduceIte] at hvd
              exact Or.inr ⟨hvj, hvS, hvd⟩
        · rintro (hvi | ⟨hvj, hvS, hvd⟩)
          · rw [hvi]; exact ⟨hiS, by rw [hA'dv i hiS]; simp [t]⟩
          · have hvi : v ≠ i := by intro h; subst h; omega
            exact ⟨hvS, by rw [hA'dv v hvS]; simp [t, hvi, hvj, hvd]⟩
      have hi_not : i ∉ (S.filter fun v => I.doubledVal A v = twoX + 1).erase j := by
        simp only [Finset.mem_erase, Finset.mem_filter]; omega
      have hj_mem : j ∈ S.filter fun v => I.doubledVal A v = twoX + 1 :=
        Finset.mem_filter.2 ⟨hjS, hj1⟩
      change (S.filter fun v => I.doubledVal A' v = twoX + 1).card =
        (S.filter fun v => I.doubledVal A v = twoX + 1).card
      rw [hset, Finset.card_insert_of_notMem hi_not, Finset.card_erase_of_mem hj_mem]
      have : 0 < (S.filter fun v => I.doubledVal A v = twoX + 1).card :=
        Finset.card_pos.2 ⟨j, hj_mem⟩
      omega
    · rw [hA'dv j hjS]
      have hne : I.doubledVal A j ≠ twoX := by omega
      simp [t, hij.symm, hne]
    · have hdvj : I.doubledVal A' j = twoX + 2 := by
        rw [hA'dv j hjS]; have hne : I.doubledVal A j ≠ twoX := by omega
        simp [t, hij.symm, hne]
      have h1 : I.doubledVal A' j = I.heavyDoubled * I.hdeg A' j + 2 * I.ldeg A' j := rfl
      have h2 : I.doubledVal A j = I.heavyDoubled * I.hdeg A j + 2 * I.ldeg A j := rfl
      rw [hA'hd j, hHA'j', mul_add, mul_one] at h1
      omega


end EasyAndLight

end

end Papers.arxiv_2411_06924
