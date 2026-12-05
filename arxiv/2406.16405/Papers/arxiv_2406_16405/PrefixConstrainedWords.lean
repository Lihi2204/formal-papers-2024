/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathanaël Hassler, Vincent Vajnovszki,
   Dennis Wong, "Greedy Gray Codes for some Restricted Classes of Binary Words",
   arXiv:2406.16405, https://arxiv.org/abs/2406.16405, DOI:
   https://doi.org/10.4204/EPTCS.403.23. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
module

public import Papers.arxiv_2406_16405.RealPrefixConstrainedWords

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3.2: Suffix-Partitioned Greedy Gray Codes for $C_n(p,k)$

This module completes the formalization of Section 3.2 of Hassler, Vajnovszki, and Wong (*Greedy
Gray Codes for some Restricted Classes of Binary Words*, `arXiv:2406.16405`, EPTCS 403, 2024,
pp. 117–120), re-exporting `RealPrefixConstrainedWords` and establishing:

1. **Main Theorem of Section 3.2.2 ($p \in \mathbb{R}_+$)**:
   - `realGreedyProp`, `isSuffixPartitioned_greedyRealC`, `getLast_greedyRealC_eq_gammaC`,
     `getLast_greedyRealC_gammaC`, and generator recurrences for $p \in \mathbb{R}_+$.
   - **Theorem 3.11** (`card_genRealC`): For $p \in \mathbb{R}_+$, $1 \le k$, and
     $(p + 1)k \le n$, $|\textit{Gen}_p(n,k)| = n - k + 1 - \lceil p \rceil$.
2. **Main Results of Section 3.2.1 ($p \in \mathbb{N}$)**:
   - Definitions `greedyC`, `genC`, `blockZeroOne`, `alphaC`, `alphaCZero`.
   - **Lemma 3.7** (`getLast_greedyC_eq_gammaC`) and **Lemma 3.8** (`isSuffixPartitioned_greedyC`).
   - **Theorem 3.6**: Generator membership, suffix-partitioning, and terminal words for
     $\alpha_{n,k}^{i,j}$, $\alpha_{n,k}$, $\beta_{n,k}^j$, and $\gamma_{n,k}$ (plus
     `counterexample_theorem_3_6_part1_boundary`).
   - **Proposition 3.9** (`genC_eq_of_pos`, `genC_zero_eq`, `card_genC`).
-/

@[expose] public section

namespace Papers.arxiv_2406_16405

open Finset

/-! ## Inductive Step $k \ge 2$ and Theorem 3.11 for $p \in \mathbb{R}_+$ -/

private lemma realGreedyProp_of_lt {n k : ℕ} {p : ℝ} (hp : 0 ≤ p) (hk : 2 ≤ k)
    (hn : minPrefixLen p k < n)
    (ih_prev : ∀ m < n, ∀ k', 1 ≤ k' → minPrefixLen p k' ≤ m → RealGreedyProp p m k') :
    RealGreedyProp p n k := by
  have hk1 : 1 ≤ k := by omega
  have hmin : minPrefixLen p k ≤ n - 1 := by omega
  have hstep := minPrefixLen_eq_add_stepZeros hp hk1
  have hmin₁ : minPrefixLen p (k - 1) < n - 1 := by omega
  have hlt_n : k < n := lt_of_le_of_lt (le_minPrefixLen k) hn
  have hle_n : k ≤ n := Nat.le_of_lt hlt_n
  have hγ_mem := gammaC_mem_realPrefixConstrainedWords hp (Nat.le_of_lt hn)
  have hγ₀_mem := gammaC_mem_realPrefixConstrainedWords hp hmin
  have hγ₁_mem := gammaC_mem_realPrefixConstrainedWords hp (Nat.le_of_lt hmin₁)
  rcases ih_prev (n - 1) (by omega) k hk1 hmin with ⟨ih0_sp, ih0_last, ih0_glast, ih0_γ, _, _, _, _⟩
  rcases ih_prev (n - 1) (by omega) (k - 1) (by omega) (Nat.le_of_lt hmin₁) with
    ⟨ih1_sp, ih1_last, ih1_glast, ih1_γ, _, _, _, _⟩
  have h_true : ∀ u ∈ realPrefixConstrainedWords (n - 1) p (k - 1), u ≠ gammaC (n - 1) (k - 1) →
      greedyRealC n p k (u ++ [true]) = (greedyRealC (n - 1) p (k - 1) u).map (· ++ [true]) :=
    fun u hu hne =>
      greedyRealC_append_true_of_getLast_eq_gammaC hp hk (Nat.le_of_lt hn) hu (ih1_last u hu hne)
  have h_false : ∀ u ∈ realPrefixConstrainedWords (n - 1) p k,
      ∃ δ' ∈ genRealC (n - 1) p (k - 1), δ' ≠ gammaC (n - 1) (k - 1) ∧
        greedyRealC n p k (u ++ [false]) =
          (greedyRealC (n - 1) p k u).map (· ++ [false]) ++
            (greedyRealC (n - 1) p (k - 1) δ').map (· ++ [true]) := by
    intro u hu
    have hsplit : ∃ m₀ x r, minPrefixLen p (k - 1) ≤ m₀ ∧ m₀ + (r + 1) = n - 1 ∧
        x ∈ genRealC m₀ p (k - 1) ∧
        (greedyRealC (n - 1) p k u).getLast (greedyList_ne_nil hu) =
          x ++ [true] ++ List.replicate r false := by
      by_cases hne : u = gammaC (n - 1) k
      · subst hne; rw [ih0_glast hγ₀_mem]
        by_cases hcase : Odd k ∧ minPrefixLen p k < n - 1
        · rcases hcase with ⟨hodd, hlt1⟩; rw [gammaLastReal_odd_of_lt hodd hlt1]
          have h3 : k + 2 ≤ n := by have := le_minPrefixLen (p := p) k; omega
          refine ⟨n - 1 - 1 - 1, gammaC (n - 1 - 1 - 1) (k - 1), 1, by omega, by omega,
            (ih_prev (n - 1 - 1 - 1) (by omega) (k - 1) (by omega) (by omega)).2.2.2.1, ?_⟩
          simpa [List.append_assoc] using
            congrArg (· ++ [false]) (gammaC_eq_append_true (n := n - 1 - 1) hk1 (by omega))
        · have hgl_eq : gammaLastReal p (n - 1) k =
              gammaLastReal p (minPrefixLen p k - 1) (k - 1) ++ [true] ++
                List.replicate (n - 1 - minPrefixLen p k) false := by
            rcases eq_or_lt_of_le hmin with heq | hlt1
            · rw [gammaLastReal_eq_append_true hk heq.symm, ← heq, Nat.sub_self]; simp
            · exact gammaLastReal_even_eq hk1
                (Nat.not_odd_iff_even.mp (fun ho => hcase ⟨ho, hlt1⟩)) hmin
          refine ⟨minPrefixLen p k - 1, gammaLastReal p (minPrefixLen p k - 1) (k - 1),
            n - 1 - minPrefixLen p k, by omega, by omega,
            (ih_prev (minPrefixLen p k - 1) (by omega) (k - 1) (by omega) (by omega)).2.2.2.2.1,
            hgl_eq⟩
      · rw [ih0_last u hu hne]
        refine ⟨n - 1 - 1, gammaC (n - 1 - 1) (k - 1), 0, by omega, by omega,
          (ih_prev (n - 1 - 1) (by omega) (k - 1) (by omega) (by omega)).2.2.2.1, ?_⟩
        simpa using gammaC_eq_append_true (n := n - 1) hk1 (by omega)
    rcases hsplit with ⟨m₀, x, r, hm₀, hsum, hx_gen, hlast₁⟩
    set δ' := x ++ [false] ++ List.replicate r false
    have hδ'_rep : δ' = x ++ List.replicate (r + 1) false := by
      simp [δ', ← List.replicate_succ, List.append_assoc]
    have hδ'_gen : δ' ∈ genRealC (n - 1) p (k - 1) := by
      rw [hδ'_rep, ← hsum]
      exact append_replicate_false_mem_genRealC hm₀ hx_gen (r + 1)
        (fun m _ hm2 => ih_prev m (by omega) (k - 1) (by omega) (by omega))
    have hδ'_ne : δ' ≠ gammaC (n - 1) (k - 1) := by
      intro heq
      have hδ'_end : δ' = (x ++ List.replicate r false) ++ [false] := by
        rw [hδ'_rep, List.replicate_succ', ← List.append_assoc]
      have heq' : (x ++ List.replicate r false) ++ [false] =
          gammaC (n - 1 - 1) (k - 1 - 1) ++ [true] := by
        rw [← hδ'_end, heq, gammaC_eq_append_true (by omega) (by omega)]
      have h := List.append_inj_right' heq' rfl; simp at h
    have hδ'_mem := (mem_genRealC_iff.mp hδ'_gen).1
    exact ⟨δ', hδ'_gen, hδ'_ne, greedyRealC_append_false_of_last_split hp hk1 hn hu hlast₁ hδ'_mem
      (ih1_last δ' hδ'_mem hδ'_ne) (Or.inl hk)⟩
  have hD_gamma : ∃ (η : List Bool) (hη : η ∈ genRealC (n - 1) p k),
      greedyRealC n p k (gammaC n k) =
        (greedyRealC (n - 1) p (k - 1) (gammaC (n - 1) (k - 1))).map (· ++ [true]) ++
          (greedyRealC (n - 1) p k η).map (· ++ [false]) ∧
      (greedyRealC (n - 1) p k η).getLast
        (greedyList_ne_nil (mem_genRealC_iff.mp hη).1) ++ [false] = gammaLastReal p n k := by
    rcases Nat.even_or_odd k with heven | hodd
    · have hodd₁ : Odd (k - 1) := by rcases heven with ⟨m, rfl⟩; refine ⟨m - 1, by omega⟩
      refine ⟨gammaC (n - 1) k, ih0_γ, ?_, ?_⟩
      · have hη_eq : (gammaC (n - 1 - 1) (k - 1) ++ List.replicate 0 false) ++ [true] ++
            List.replicate 0 false = gammaC (n - 1) k := by
          simpa using (gammaC_eq_append_true (n := n - 1) hk1 (by omega)).symm
        have hlast₁ : (greedyRealC (n - 1) p (k - 1) (gammaC (n - 1) (k - 1))).getLast
            (greedyList_ne_nil hγ₁_mem) =
            (gammaC (n - 1 - 1) (k - 1) ++ List.replicate 0 false) ++ [false] ++
              List.replicate 0 false := by
          simp [ih1_glast hγ₁_mem, gammaLastReal_odd_of_lt hodd₁ hmin₁]
        have hres := greedyRealC_gammaC_of_bridge hp hk1 hn
          (Or.inr ⟨gammaC (n - 1 - 1 - 1) (k - 1 - 1),
            (gammaC_eq_append_true (by omega) (by omega)).symm⟩)
          (Or.inl rfl) (mem_genRealC_iff.mp ih1_γ).2 hlast₁ (hη_eq.symm ▸ ih0_γ)
        rwa [hη_eq] at hres
      · rw [ih0_glast hγ₀_mem, gammaLastReal_even_of_lt hk1 heven hn]
    · have heven₁ : Even (k - 1) := by rcases hodd with ⟨m, rfl⟩; exact ⟨m, by omega⟩
      set m₀ := minPrefixLen p k - 1
      set z₀ := gammaLastReal p (minPrefixLen p (k - 1) - 1) (k - 1 - 1)
      set z := z₀ ++ [true]; set a := stepZeros p k; set d := n - 1 - minPrefixLen p k
      have hgl_m₀ : gammaLastReal p m₀ (k - 1) = z ++ List.replicate a false := by
        rw [gammaLastReal_even_eq (by omega) heven₁ (by omega),
          show m₀ - minPrefixLen p (k - 1) = a by omega]
      have hgl_n1 : gammaLastReal p (n - 1) (k - 1) =
          (z ++ List.replicate a false) ++ [false] ++ List.replicate d false := by
        rw [gammaLastReal_even_eq (by omega) heven₁ (Nat.le_of_lt hmin₁)]
        have hrep : List.replicate (n - 1 - minPrefixLen p (k - 1)) false =
            List.replicate a false ++ [false] ++ List.replicate d false := by
          rw [← List.replicate_succ', ← List.replicate_add]
          exact congrArg (List.replicate · false) (by omega)
        rw [hrep]; simp [z, z₀, List.append_assoc]
      set η := (z ++ List.replicate a false) ++ [true] ++ List.replicate d false
      have hgl_m₀_gen : z ++ List.replicate a false ∈ genRealC m₀ p (k - 1) := by
        rw [← hgl_m₀]; exact (ih_prev m₀ (by omega) (k - 1) (by omega) (by omega)).2.2.2.2.1
      have hbase_gen : (z ++ List.replicate a false) ++ [true] ∈
          genRealC (minPrefixLen p k) p k := by
        have hprop := (ih_prev (minPrefixLen p k) (by omega) k hk1 le_rfl).2.2.2.2.2.2.1 rfl hk
        exact (hprop _ (mem_genRealC_iff.mp hgl_m₀_gen).1).mpr hgl_m₀_gen
      have hη_gen : η ∈ genRealC (n - 1) p k := by
        rw [show n - 1 = minPrefixLen p k + d by omega]
        exact append_replicate_false_mem_genRealC le_rfl hbase_gen d
          (fun m _ hm2 => ih_prev m (by omega) k hk1 (by omega))
      have hη_mem := (mem_genRealC_iff.mp hη_gen).1
      rcases mem_realPrefixConstrainedWords.mp (mem_genRealC_iff.mp hgl_m₀_gen).1 with
        ⟨hz_len, hz_wt, _⟩
      simp only [List.length_append, List.length_replicate, weight_append,
        weight_replicate_false, Nat.add_zero] at hz_len hz_wt
      refine ⟨η, hη_gen,
        greedyRealC_gammaC_of_bridge hp hk1 hn (Or.inr ⟨z₀, rfl⟩)
          (Or.inr ⟨by omega, hz_wt, rfl⟩) (mem_genRealC_iff.mp ih1_γ).2
          ((ih1_glast hγ₁_mem).trans hgl_n1) hη_gen, ?_⟩
      rw [gammaLastReal_odd_of_lt hodd hn]; congr 1
      by_cases hne : η = gammaC (n - 1) k
      · have heq1 : n - 1 = minPrefixLen p k := by
          by_contra hne1
          have hη_end : η =
              ((z ++ List.replicate a false) ++ [true] ++ List.replicate (d - 1) false) ++
                [false] := by
            dsimp only [η]
            conv_lhs => rw [show d = (d - 1) + 1 by omega, List.replicate_succ',
              ← List.append_assoc]
          have heq' : ((z ++ List.replicate a false) ++ [true] ++
              List.replicate (d - 1) false) ++ [false] =
              gammaC (n - 1 - 1) (k - 1) ++ [true] := by
            rw [← hη_end, hne, gammaC_eq_append_true hk1 (by omega)]
          have h := List.append_inj_right' heq' rfl; simp at h
        have hη_gl : η = gammaLastReal p (n - 1) k := by
          dsimp only [η]
          rw [show d = 0 by omega, List.replicate_zero, List.append_nil, ← hgl_m₀,
            show m₀ = n - 1 - 1 by omega, gammaLastReal_eq_append_true hk heq1]
        have h_congr : (greedyRealC (n - 1) p k η).getLast
            (greedyList_ne_nil (mem_genRealC_iff.mp hη_gen).1) =
            (greedyRealC (n - 1) p k (gammaC (n - 1) k)).getLast (greedyList_ne_nil hγ₀_mem) := by
          congr 1; rw [hne]
        rw [h_congr, ih0_glast hγ₀_mem, ← hη_gl, hne]
      · exact ih0_last η hη_mem hne
  rcases hD_gamma with ⟨η, hη_gen, hD_γ_eq, hD_γ_last⟩
  have hη_mem := (mem_genRealC_iff.mp hη_gen).1
  have hγ_gen : gammaC n k ∈ genRealC n p k := by
    rw [mem_genRealC_iff]; refine ⟨hγ_mem, fun w hw => ?_⟩; rw [hD_γ_eq]
    rcases eq_append_false_or_true_of_mem_realPrefixConstrainedWords hp hk1 hw with
      ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
    · exact List.mem_append_right _
        (List.mem_map.mpr ⟨u, (mem_genRealC_iff.mp hη_gen).2 u hu, rfl⟩)
    · exact List.mem_append_left _
        (List.mem_map.mpr ⟨u, (mem_genRealC_iff.mp ih1_γ).2 u hu, rfl⟩)
  have h_false_iff : ∀ u ∈ realPrefixConstrainedWords (n - 1) p k,
      u ++ [false] ∈ genRealC n p k ↔ u ∈ genRealC (n - 1) p k := by
    intro u hu; rcases h_false u hu with ⟨δ', hδ'_gen, _, hD_u⟩
    have hu_mem : u ++ [false] ∈ realPrefixConstrainedWords n p k :=
      (mem_realPrefixConstrainedWords_append_false_iff hp (by omega)
        (mem_realPrefixConstrainedWords.mp hu).1).mpr hu
    rw [mem_genRealC_iff, mem_genRealC_iff, hD_u]
    refine ⟨fun ⟨_, hall⟩ => ⟨hu, fun v hv => ?_⟩, fun ⟨_, hall⟩ => ⟨hu_mem, fun w hw => ?_⟩⟩
    · have hv_mem : v ++ [false] ∈ realPrefixConstrainedWords n p k :=
        (mem_realPrefixConstrainedWords_append_false_iff hp (by omega)
          (mem_realPrefixConstrainedWords.mp hv).1).mpr hv
      rcases List.mem_append.mp (hall _ hv_mem) with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨z, hz, heq⟩; exact (List.append_inj_left' heq rfl) ▸ hz
      · rcases List.mem_map.mp h2 with ⟨z, _, heq⟩
        have h := List.append_inj_right' heq rfl; simp at h
    · rcases eq_append_false_or_true_of_mem_realPrefixConstrainedWords hp hk1 hw with
        ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨v, hall v hv, rfl⟩)
      · exact List.mem_append_right _
          (List.mem_map.mpr ⟨v, (mem_genRealC_iff.mp hδ'_gen).2 v hv, rfl⟩)
  refine ⟨fun α hα => ?_, fun α hα hne => ?_, fun _ => ?_, hγ_gen, ?_,
    fun hk1' => by omega, fun heq => by omega, fun _ => ⟨h_false_iff, fun u hu hne => ?_⟩⟩
  · rcases eq_append_false_or_true_of_mem_realPrefixConstrainedWords hp hk1 hα with
      ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
    · rcases h_false u hu with ⟨δ', hδ'_gen, _, hD_u⟩; rw [hD_u]
      exact (ih0_sp u hu).map_append_of_ne (ih1_sp δ' (mem_genRealC_iff.mp hδ'_gen).1)
        Bool.false_ne_true
    · by_cases hne : u = gammaC (n - 1) (k - 1)
      · subst hne; rw [← gammaC_eq_append_true hk1 hle_n, hD_γ_eq]
        exact (ih1_sp _ hγ₁_mem).map_append_of_ne (ih0_sp η hη_mem) Bool.false_ne_true.symm
      · rw [h_true u hu hne]; exact (ih1_sp u hu).map_append_suffix [true]
  · rcases eq_append_false_or_true_of_mem_realPrefixConstrainedWords hp hk1 hα with
      ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
    · rcases h_false u hu with ⟨δ', hδ'_gen, hδ'_ne, hD_u⟩
      have hδ'_mem := (mem_genRealC_iff.mp hδ'_gen).1
      have hne_map : (greedyRealC (n - 1) p (k - 1) δ').map (· ++ [true]) ≠ [] := by
        simp [greedyRealC_def, greedyList_ne_nil hδ'_mem]
      simp only [hD_u, List.getLast_append_of_ne_nil _ hne_map, List.getLast_map,
        ih1_last δ' hδ'_mem hδ'_ne, ← gammaC_eq_append_true hk1 hle_n]
    · have hu_ne : u ≠ gammaC (n - 1) (k - 1) := by
        rintro rfl; exact hne (gammaC_eq_append_true hk1 hle_n).symm
      simp only [h_true u hu hu_ne, List.getLast_map, ih1_last u hu hu_ne,
        ← gammaC_eq_append_true hk1 hle_n]
  · have hne_map : (greedyRealC (n - 1) p k η).map (· ++ [false]) ≠ [] := by
      simp [greedyRealC_def, greedyList_ne_nil hη_mem]
    simp only [hD_γ_eq, List.getLast_append_of_ne_nil _ hne_map, List.getLast_map, hD_γ_last]
  · rcases Nat.even_or_odd k with heven | hodd
    · rw [gammaLastReal_even_of_lt hk1 heven hn]
      have hgl₀ := (ih_prev (n - 1) (by omega) k hk1 hmin).2.2.2.2.1
      exact (h_false_iff _ (mem_genRealC_iff.mp hgl₀).1).mpr hgl₀
    · rw [gammaLastReal_odd_of_lt hodd hn]; exact (h_false_iff _ hγ₀_mem).mpr ih0_γ
  · rw [mem_genRealC_iff, h_true u hu hne]; rintro ⟨_, hall⟩
    have h0_mem : gammaC (n - 1) k ++ [false] ∈ realPrefixConstrainedWords n p k :=
      (mem_realPrefixConstrainedWords_append_false_iff hp (by omega)
        (mem_realPrefixConstrainedWords.mp hγ₀_mem).1).mpr hγ₀_mem
    rcases List.mem_map.mp (hall _ h0_mem) with ⟨z, _, heq⟩
    have h := List.append_inj_right' heq rfl; simp at h

theorem realGreedyProp {n k : ℕ} {p : ℝ} (hp : 0 ≤ p) (hk : 1 ≤ k) (hn : minPrefixLen p k ≤ n) :
    RealGreedyProp p n k := by
  induction n using Nat.strongRecOn generalizing k with
  | ind n ih =>
    rcases eq_or_lt_of_le hn with heq | hlt
    · exact realGreedyProp_of_eq hp hk heq.symm (fun hk2 =>
        ih (n - 1) (by have := le_minPrefixLen (p := p) k; omega)
          (by omega) (by have := minPrefixLen_eq_add_stepZeros hp hk; omega))
    · rcases eq_or_lt_of_le hk with rfl | hk2
      · exact realGreedyProp_one_of_lt hp hlt
          (ih (n - 1) (by have := le_minPrefixLen (p := p) 1; omega) le_rfl (by omega))
      · exact realGreedyProp_of_lt hp hk2 hlt (fun m hm k' hk' hmin' => ih m hm hk' hmin')

theorem isSuffixPartitioned_greedyRealC {n k : ℕ} {p : ℝ} (hp : 0 ≤ p)
    {α : List Bool} (hα : α ∈ realPrefixConstrainedWords n p k) :
    IsSuffixPartitioned (greedyRealC n p k α) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [realPrefixConstrainedWords_zero_weight, mem_singleton] at hα
    subst hα; rw [greedyRealC_zero_weight]; exact isSuffixPartitioned_singleton _
  · exact (realGreedyProp hp hk
      (minPrefixLen_le_of_mem_realPrefixConstrainedWords hp hα)).1 α hα

theorem getLast_greedyRealC_eq_gammaC {n k : ℕ} {p : ℝ} (hp : 0 ≤ p)
    {α : List Bool} (hα : α ∈ realPrefixConstrainedWords n p k) (hne : α ≠ gammaC n k) :
    (greedyRealC n p k α).getLast (greedyList_ne_nil hα) = gammaC n k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [realPrefixConstrainedWords_zero_weight, mem_singleton] at hα
    exact False.elim (hne (by simp [hα, gammaC_def]))
  · exact (realGreedyProp hp hk
      (minPrefixLen_le_of_mem_realPrefixConstrainedWords hp hα)).2.1 α hα hne

theorem getLast_greedyRealC_gammaC {n k : ℕ} {p : ℝ} (hp : 0 ≤ p) (hk : 1 ≤ k)
    (hn : minPrefixLen p k ≤ n) :
    (greedyRealC n p k (gammaC n k)).getLast
      (greedyList_ne_nil (gammaC_mem_realPrefixConstrainedWords hp hn)) =
      gammaLastReal p n k :=
  (realGreedyProp hp hk hn).2.2.1 (gammaC_mem_realPrefixConstrainedWords hp hn)
theorem gammaC_mem_genRealC {n k : ℕ} {p : ℝ} (hp : 0 ≤ p) (hk : 1 ≤ k)
    (hn : minPrefixLen p k ≤ n) : gammaC n k ∈ genRealC n p k :=
  (realGreedyProp hp hk hn).2.2.2.1

theorem genRealC_one_of_eq {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (hn : n = minPrefixLen p 1) :
    genRealC n p 1 = {gammaC n 1} := by
  ext w; rw [mem_singleton]
  refine ⟨fun hw => ?_, fun h => h ▸ gammaC_mem_genRealC hp le_rfl (by omega)⟩
  have hw_mem := (mem_genRealC_iff.mp hw).1
  rcases eq_append_false_or_true_of_mem_realPrefixConstrainedWords hp le_rfl hw_mem with
    ⟨u, _, rfl⟩ | ⟨u, hu, rfl⟩
  · exact False.elim (notMem_realPrefixConstrainedWords_append_false_of_eq hp le_rfl hn u hw_mem)
  · rw [Nat.sub_self, realPrefixConstrainedWords_zero_weight, mem_singleton] at hu
    subst hu; simp [gammaC_def]

theorem genRealC_eq_map_true_of_eq {n k : ℕ} {p : ℝ} (hp : 0 ≤ p) (hk : 2 ≤ k)
    (hn : n = minPrefixLen p k) :
    genRealC n p k = (genRealC (n - 1) p (k - 1)).map (appendSuffixEmb [true]) := by
  have hk1 : 1 ≤ k := by omega
  have hiff := (realGreedyProp hp hk1 (by omega)).2.2.2.2.2.2.1 hn hk
  ext w; simp only [mem_map, appendSuffixEmb_apply]
  refine ⟨fun hw => ?_, fun ⟨u, hu, h⟩ => h ▸ (hiff u (mem_genRealC_iff.mp hu).1).mpr hu⟩
  have hw_mem := (mem_genRealC_iff.mp hw).1
  rcases eq_append_false_or_true_of_mem_realPrefixConstrainedWords hp hk1 hw_mem with
    ⟨u, _, rfl⟩ | ⟨u, hu, rfl⟩
  · exact False.elim (notMem_realPrefixConstrainedWords_append_false_of_eq hp hk1 hn u hw_mem)
  · exact ⟨u, (hiff u hu).mp hw, rfl⟩

theorem genRealC_eq_insert_map_false_of_lt {n k : ℕ} {p : ℝ} (hp : 0 ≤ p) (hk : 1 ≤ k)
    (hn : minPrefixLen p k < n) :
    genRealC n p k =
      insert (gammaC n k) ((genRealC (n - 1) p k).map (appendSuffixEmb [false])) := by
  have hle_n : k ≤ n := le_trans (le_minPrefixLen k) (Nat.le_of_lt hn)
  rcases (realGreedyProp hp hk (Nat.le_of_lt hn)).2.2.2.2.2.2.2 hn with ⟨h_false_iff, h_true_not⟩
  ext w; simp only [mem_insert, mem_map, appendSuffixEmb_apply]
  refine ⟨fun hw => ?_, ?_⟩
  · have hw_mem := (mem_genRealC_iff.mp hw).1
    rcases eq_append_false_or_true_of_mem_realPrefixConstrainedWords hp hk hw_mem with
      ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
    · exact Or.inr ⟨u, (h_false_iff u hu).mp hw, rfl⟩
    · by_cases hne : u = gammaC (n - 1) (k - 1)
      · subst hne; exact Or.inl (gammaC_eq_append_true hk hle_n).symm
      · exact False.elim (h_true_not u hu hne hw)
  · rintro (rfl | ⟨u, hu, rfl⟩)
    · exact gammaC_mem_genRealC hp hk (Nat.le_of_lt hn)
    · exact (h_false_iff u (mem_genRealC_iff.mp hu).1).mpr hu

/-- **Theorem 3.11**: For $p \in \mathbb{R}_+$, $1 \le k$, and $(p + 1)k \le n$,
$|\textit{Gen}_p(n,k)| = n - k + 1 - \lceil p \rceil$. -/
theorem card_genRealC {n k : ℕ} {p : ℝ} (hp : 0 ≤ p) (hk : 1 ≤ k)
    (hn : (p + 1) * (k : ℝ) ≤ (n : ℝ)) :
    (genRealC n p k).card = n - k + 1 - ⌈p⌉₊ := by
  have hmin : minPrefixLen p k ≤ n := (minPrefixLen_le_iff hp).mpr hn
  induction n using Nat.strongRecOn generalizing k with
  | ind n ih =>
    have hle_n : k ≤ n := le_trans (le_minPrefixLen k) hmin
    rcases eq_or_lt_of_le hmin with heq | hlt
    · rcases eq_or_lt_of_le hk with rfl | hk2
      · rw [genRealC_one_of_eq hp heq.symm, card_singleton]
        rw [minPrefixLen_def] at heq; simp at heq; omega
      · have hmin₁ : minPrefixLen p (k - 1) ≤ n - 1 := by
          have := minPrefixLen_eq_add_stepZeros hp hk; omega
        rw [genRealC_eq_map_true_of_eq hp hk2 heq.symm, card_map,
          ih (n - 1) (by omega) (by omega) ((minPrefixLen_le_iff hp).mp hmin₁) hmin₁]; omega
    · have hmin₀ : minPrefixLen p k ≤ n - 1 := by omega
      have hnot_mem : gammaC n k ∉ (genRealC (n - 1) p k).map (appendSuffixEmb [false]) := by
        simp only [mem_map, appendSuffixEmb_apply, not_exists, not_and]; intro u _ heq
        rw [gammaC_eq_append_true hk hle_n] at heq
        have h := List.append_inj_right' heq rfl; simp at h
      have hceil_le : ⌈p⌉₊ + k ≤ minPrefixLen p k := by
        have hmono := ceil_mul_mono hp hk; rw [minPrefixLen_def]; simpa using hmono
      rw [genRealC_eq_insert_map_false_of_lt hp hk hlt, card_insert_of_notMem hnot_mem, card_map,
        ih (n - 1) (by omega) hk ((minPrefixLen_le_iff hp).mp hmin₀) hmin₀]; omega

/-! ## Section 3.2.1: Definitions and Word Families for $p \in \mathbb{N}$ -/

/-- The list $\mathcal{D}_p(\alpha)$ obtained by applying the greedy algorithm for $C_n(p,k)$ to
$\alpha$. -/
def greedyC (n p k : ℕ) (α : List Bool) : List (List Bool) :=
  greedyList (prefixConstrainedWords n p k) α

instance instDecidableIsHomogeneousGrayCodeGreedyC (n p k : ℕ) (α : List Bool) :
    Decidable (IsHomogeneousGrayCode (prefixConstrainedWords n p k) (greedyC n p k α)) :=
  instDecidableIsHomogeneousGrayCodeGreedyList (prefixConstrainedWords n p k) α

/-- The set $\textit{Gen}_p(n,k)$ of words $\alpha \in C_n(p,k)$ for which $\mathcal{D}_p(\alpha)$
is a homogeneous Gray code for $C_n(p,k)$. -/
def genC (n p k : ℕ) : Finset (List Bool) :=
  (prefixConstrainedWords n p k).filter
    (fun α => IsHomogeneousGrayCode (prefixConstrainedWords n p k) (greedyC n p k α))

lemma mem_genC_iff {n p k : ℕ} {α : List Bool} :
    α ∈ genC n p k ↔ α ∈ prefixConstrainedWords n p k ∧
      ∀ w ∈ prefixConstrainedWords n p k, w ∈ greedyC n p k α := by
  rw [genC, mem_filter, greedyC, isHomogeneousGrayCode_greedyList_iff]

@[simp] lemma greedyRealC_natCast (n p k : ℕ) (α : List Bool) :
    greedyRealC n (p : ℝ) k α = greedyC n p k α := by simp [greedyRealC_def, greedyC]

@[simp] lemma genRealC_natCast (n p k : ℕ) :
    genRealC n (p : ℝ) k = genC n p k := by ext α; simp [mem_genRealC_iff, mem_genC_iff]

@[simp] lemma minPrefixLen_natCast (p k : ℕ) : minPrefixLen (p : ℝ) k = (p + 1) * k := by
  rw [minPrefixLen_def]
  have h : (p : ℝ) * (k : ℝ) = ((p * k : ℕ) : ℝ) := by push_cast; rfl
  rw [h, Nat.ceil_natCast]; ring

@[simp] lemma minPrefixLen_zero_left (k : ℕ) : minPrefixLen 0 k = k := by simp [minPrefixLen_def]

/-- The repeated block $(0^p 1)^m$. -/
def blockZeroOne (p m : ℕ) : List Bool :=
  (List.replicate m (List.replicate p false ++ [true])).flatten

/-- The word $\alpha_{n,k}^{i,j} = 0^{pj-i}1^{j-1}0^i 1 (0^p 1)^{k-j} 0^{n-(p+1)k}$. -/
def alphaC (n p k i j : ℕ) : List Bool :=
  List.replicate (p * j - i) false ++ List.replicate (j - 1) true ++
    List.replicate i false ++ [true] ++ blockZeroOne p (k - j) ++
    List.replicate (n - (p + 1) * k) false

/-- The word $\alpha_{n,k} = 1^k 0^{n-k}$ for $p = 0$. -/
def alphaCZero (n k : ℕ) : List Bool := List.replicate k true ++ List.replicate (n - k) false

@[simp] lemma betaC_zero (n k : ℕ) : betaC n k 0 = alphaCZero n k := by simp [betaC_def, alphaCZero]

lemma blockZeroOne_succ (p m : ℕ) :
    blockZeroOne p (m + 1) = blockZeroOne p m ++ (List.replicate p false ++ [true]) := by
  unfold blockZeroOne; rw [List.replicate_succ', List.flatten_concat]

lemma alphaC_eq_append_false {n p k i j : ℕ} (hn : (p + 1) * k < n) :
    alphaC n p k i j = alphaC (n - 1) p k i j ++ [false] := by
  unfold alphaC
  conv_lhs => rw [show n - (p + 1) * k = (n - 1 - (p + 1) * k) + 1 by omega, List.replicate_succ']
  simp [List.append_assoc]

lemma alphaC_eq_append_true_of_lt {n p k i j : ℕ} (hjk : j < k) (hn : n = (p + 1) * k) :
    alphaC n p k i j = alphaC (n - 1) p (k - 1) i j ++ [true] := by
  unfold alphaC
  have h1 : n - (p + 1) * k = 0 := by omega
  have h2 : n - 1 - (p + 1) * (k - 1) = p := by
    have : (p + 1) * k = (p + 1) * (k - 1) + (p + 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), Nat.mul_add, Nat.mul_one]
    omega
  rw [h1, h2, show k - j = (k - 1 - j) + 1 by omega, blockZeroOne_succ]; simp [List.append_assoc]

lemma alphaC_last_eq_betaC_append_true {n p k i : ℕ} (hk : 1 ≤ k) (hi : i ≤ p)
    (hn : n = (p + 1) * k) : alphaC n p k i k = betaC (n - 1) (k - 1) (p * k - i) ++ [true] := by
  unfold alphaC; rw [betaC_def]
  have h1 : n - (p + 1) * k = 0 := by omega
  have h2 : (n - 1) - (p * k - i) - (k - 1) = i := by
    have := Nat.mul_le_mul_left p hk; have := Nat.add_one_mul p k; omega
  simp [h1, h2, blockZeroOne, List.append_assoc]

lemma alphaC_zero_last_eq_gammaC {n p k : ℕ} (hk : 1 ≤ k) (hn : n = (p + 1) * k) :
    alphaC n p k 0 k = gammaC n k := by
  rw [alphaC_last_eq_betaC_append_true hk (Nat.zero_le p) hn]
  have h1 : p * k - 0 = (n - 1) - (k - 1) := by have := Nat.add_one_mul p k; omega
  have h2 : k ≤ n := by have := Nat.mul_le_mul_right k (by omega : 1 ≤ p + 1); omega
  rw [h1, betaC_sub_self, ← gammaC_eq_append_true hk h2]

lemma betaC_mem_prefixConstrainedWords {n p k i : ℕ} (hi1 : p * k ≤ i) (hi2 : i + k ≤ n) :
    betaC n k i ∈ prefixConstrainedWords n p k := by
  rw [← realPrefixConstrainedWords_natCast]
  apply betaC_mem_realPrefixConstrainedWords (Nat.cast_nonneg p) _ hi2
  have h : (p : ℝ) * (k : ℝ) = ((p * k : ℕ) : ℝ) := by push_cast; rfl
  rw [h, Nat.ceil_natCast]; exact hi1

lemma gammaC_mem_prefixConstrainedWords {n p k : ℕ} (hn : (p + 1) * k ≤ n) :
    gammaC n k ∈ prefixConstrainedWords n p k := by
  rw [← realPrefixConstrainedWords_natCast]
  exact gammaC_mem_realPrefixConstrainedWords (Nat.cast_nonneg p) (by simpa using hn)

lemma alphaCZero_mem_prefixConstrainedWords {n k : ℕ} (hn : k ≤ n) :
    alphaCZero n k ∈ prefixConstrainedWords n 0 k := by
  rw [← betaC_zero]; exact betaC_mem_prefixConstrainedWords (by omega) (by omega)

/-! ## Lemma 3.7, Lemma 3.8, Theorem 3.6, and Proposition 3.9 -/

/-- **Lemma 3.7**: For $n \ge (p + 1)k$ and $\alpha \in C_n(p,k)$ with $\alpha \ne \gamma_{n,k}$,
$\mathcal{D}_p(\alpha)$ ends with $\gamma_{n,k}$. -/
theorem getLast_greedyC_eq_gammaC {n p k : ℕ} (_hn : (p + 1) * k ≤ n) {α : List Bool}
    (hα : α ∈ prefixConstrainedWords n p k) (hne : α ≠ gammaC n k) :
    (greedyC n p k α).getLast (greedyList_ne_nil hα) = gammaC n k := by
  have hα' : α ∈ realPrefixConstrainedWords n (p : ℝ) k := by simpa using hα
  unfold greedyC; apply Option.some.inj
  rw [← List.getLast?_eq_some_getLast, ← realPrefixConstrainedWords_natCast (p := p),
    List.getLast?_eq_some_getLast (greedyList_ne_nil hα')]
  exact congrArg Option.some (getLast_greedyRealC_eq_gammaC (Nat.cast_nonneg p) hα' hne)

/-- **Lemma 3.8**: For $n \ge (p + 1)k$ and $\alpha \in C_n(p,k)$, $\mathcal{D}_p(\alpha)$ is
suffix-partitioned. -/
theorem isSuffixPartitioned_greedyC {n p k : ℕ} (_hn : (p + 1) * k ≤ n) {α : List Bool}
    (hα : α ∈ prefixConstrainedWords n p k) : IsSuffixPartitioned (greedyC n p k α) := by
  rw [← greedyRealC_natCast]
  exact isSuffixPartitioned_greedyRealC (Nat.cast_nonneg p) (by simpa using hα)

lemma genC_one_of_eq {n p : ℕ} (hn : n = p + 1) : genC n p 1 = {gammaC n 1} := by
  rw [← genRealC_natCast]; exact genRealC_one_of_eq (Nat.cast_nonneg p) (by simp [hn])

lemma genC_eq_map_true_of_eq {n p k : ℕ} (hk : 2 ≤ k) (hn : n = (p + 1) * k) :
    genC n p k = (genC (n - 1) p (k - 1)).map (appendSuffixEmb [true]) := by
  rw [← genRealC_natCast, ← genRealC_natCast]
  exact genRealC_eq_map_true_of_eq (Nat.cast_nonneg p) hk (by simp [hn])

lemma genC_eq_insert_map_false_of_lt {n p k : ℕ} (hk : 1 ≤ k) (hn : (p + 1) * k < n) :
    genC n p k = insert (gammaC n k) ((genC (n - 1) p k).map (appendSuffixEmb [false])) := by
  rw [← genRealC_natCast, ← genRealC_natCast]
  exact genRealC_eq_insert_map_false_of_lt (Nat.cast_nonneg p) hk (by simpa using hn)

lemma append_replicate_false_mem_genC {p k m₀ : ℕ} (hk : 1 ≤ k) (hm₀ : (p + 1) * k ≤ m₀)
    {x : List Bool} (hx : x ∈ genC m₀ p k) (s : ℕ) :
    x ++ List.replicate s false ∈ genC (m₀ + s) p k := by
  rw [← genRealC_natCast] at hx ⊢
  exact append_replicate_false_mem_genRealC (by simpa using hm₀) hx s
    (fun m _ _ => realGreedyProp (Nat.cast_nonneg p) hk (by simp; omega))

/-- **Theorem 3.6 (Part 3 — generator membership)**: For $1 \le k$ and $(p + 1)k \le n$,
$\gamma_{n,k} \in \textit{Gen}_p(n,k)$. -/
theorem gammaC_mem_genC {n p k : ℕ} (hk : 1 ≤ k) (hn : (p + 1) * k ≤ n) :
    gammaC n k ∈ genC n p k := by
  rw [← genRealC_natCast]; exact gammaC_mem_genRealC (Nat.cast_nonneg p) hk (by simpa using hn)

/-- **Theorem 3.6 (Part 2)**: For $1 \le k$, $p k \le j$, and $j + k \le n$,
$\beta_{n,k}^j \in \textit{Gen}_p(n,k)$, and for $j < n - k$, $\mathcal{D}_p(\beta_{n,k}^j)$ ends
with $\gamma_{n,k}$. -/
theorem betaC_mem_genC {n p k j : ℕ} (hk : 1 ≤ k) (hj1 : p * k ≤ j) (hj2 : j + k ≤ n) :
    betaC n k j ∈ genC n p k := by
  have hmin : (p + 1) * k ≤ j + k := by have := Nat.add_one_mul p k; omega
  have hrep := append_replicate_false_mem_genC hk hmin (gammaC_mem_genC hk hmin) (n - j - k)
  have hsum : (j + k) + (n - j - k) = n := by omega
  have hbeta : gammaC (j + k) k ++ List.replicate (n - j - k) false = betaC n k j := by
    rw [gammaC_def, betaC_def, show j + k - k = j by omega]
  rwa [hsum, hbeta] at hrep

theorem getLast_greedyC_betaC {n p k j : ℕ} (hk : 1 ≤ k) (hj1 : p * k ≤ j) (hj2 : j + k < n) :
    (greedyC n p k (betaC n k j)).getLast
      (greedyList_ne_nil (betaC_mem_prefixConstrainedWords hj1 (Nat.le_of_lt hj2))) =
      gammaC n k := by
  have hn : (p + 1) * k ≤ n := by have := Nat.add_one_mul p k; omega
  have hle_n : k ≤ n := by have := Nat.mul_le_mul_right k (by omega : 1 ≤ p + 1); omega
  refine getLast_greedyC_eq_gammaC hn
    (betaC_mem_prefixConstrainedWords hj1 (Nat.le_of_lt hj2)) (fun heq => ?_)
  rw [betaC_eq_append_false hj2, gammaC_eq_append_true hk hle_n] at heq
  have h := List.append_inj_right' heq rfl; simp at h

/-- **Theorem 3.6 (Part 1, $p = 0$)**: For $1 \le k \le n$, $\alpha_{n,k} \in \textit{Gen}_0(n,k)$,
and $\mathcal{D}_0(\alpha_{n,k})$ ends with $\gamma_{n,k}$. -/
theorem alphaCZero_mem_genC {n k : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) : alphaCZero n k ∈ genC n 0 k := by
  rw [← betaC_zero]; exact betaC_mem_genC hk (by omega) (by omega)

/-- **Theorem 3.6 (Part 1 for $p \ge 1$)**: For $1 \le j \le k$, $i \le p$, and $(p + 1)k \le n$,
$\alpha_{n,k}^{i,j} \in \textit{Gen}_p(n,k)$. -/
theorem alphaC_mem_genC {n p k i j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) (hi : i ≤ p)
    (hn : (p + 1) * k ≤ n) : alphaC n p k i j ∈ genC n p k := by
  have h_pad : ∀ m, 1 ≤ m → (p + 1) * m ≤ n →
      alphaC ((p + 1) * m) p m i j ∈ genC ((p + 1) * m) p m → alphaC n p m i j ∈ genC n p m := by
    intro m hm1 hm hbase
    have h1 : alphaC ((p + 1) * m) p m i j ++ List.replicate (n - (p + 1) * m) false =
        alphaC n p m i j := by unfold alphaC; simp [List.append_assoc]
    have h2 : (p + 1) * m + (n - (p + 1) * m) = n := by omega
    have h3 := append_replicate_false_mem_genC hm1 le_rfl hbase (n - (p + 1) * m)
    rwa [h1, h2] at h3
  apply h_pad k (le_trans hj1 hjk) hn; clear h_pad hn
  induction k, hjk using Nat.le_induction with
  | base =>
    rcases eq_or_lt_of_le hj1 with rfl | hj2
    · have h_eq1 : alphaC ((p + 1) * 1) p 1 i 1 = gammaC ((p + 1) * 1) 1 := by
        unfold alphaC blockZeroOne; rw [gammaC_def]; simp [Nat.sub_add_cancel hi]
      rw [h_eq1]; exact gammaC_mem_genC le_rfl le_rfl
    · rw [alphaC_last_eq_betaC_append_true hj1 hi rfl, genC_eq_map_true_of_eq hj2 rfl, mem_map]
      refine ⟨_, betaC_mem_genC (by omega) ?_ ?_, rfl⟩
      · have : p * j = p * (j - 1) + p := by
          conv_lhs => rw [← Nat.sub_add_cancel hj1, Nat.mul_add, Nat.mul_one]
        omega
      · have := Nat.le_mul_of_pos_right p hj1; have := Nat.add_one_mul p j; omega
  | succ m hjm ih =>
    have hm1 : 1 ≤ m := le_trans hj1 hjm
    have h_eq : alphaC ((p + 1) * (m + 1)) p (m + 1) i j =
        (alphaC ((p + 1) * m) p m i j ++ List.replicate p false) ++ [true] := by
      rw [alphaC_eq_append_true_of_lt (Nat.lt_succ_of_le hjm) rfl]; unfold alphaC
      have hsub : (p + 1) * (m + 1) - 1 - (p + 1) * m = p := by ring_nf; omega
      simp [hsub, List.append_assoc]
    rw [h_eq, genC_eq_map_true_of_eq (by omega) rfl, mem_map]; refine ⟨_, ?_, rfl⟩
    have hsum : (p + 1) * m + p = (p + 1) * (m + 1) - 1 := by ring_nf; omega
    rw [← hsum]; exact append_replicate_false_mem_genC hm1 le_rfl ih p

lemma alphaC_mem_prefixConstrainedWords {n p k i j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k)
    (hi : i ≤ p) (hn : (p + 1) * k ≤ n) : alphaC n p k i j ∈ prefixConstrainedWords n p k :=
  (mem_genC_iff.mp (alphaC_mem_genC hj1 hjk hi hn)).1

theorem getLast_greedyC_alphaC {n p k i j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) (hi : i ≤ p)
    (hn : (p + 1) * k ≤ n) (hne : alphaC n p k i j ≠ gammaC n k) :
    (greedyC n p k (alphaC n p k i j)).getLast
      (greedyList_ne_nil (alphaC_mem_prefixConstrainedWords hj1 hjk hi hn)) = gammaC n k :=
  getLast_greedyC_eq_gammaC hn (alphaC_mem_prefixConstrainedWords hj1 hjk hi hn) hne

/-- At the boundary $n = 4, p = 1, k = 2, i = 0, j = 2$, $\alpha_{4,2}^{0,2} = \gamma_{4,2} = 0011$,
so $\mathcal{D}_1(\alpha_{4,2}^{0,2})$ ends at $\alpha_{4,2}^{1,2} = 0101 \ne \gamma_{4,2}$. -/
theorem counterexample_theorem_3_6_part1_boundary :
    alphaC 4 1 2 0 2 = gammaC 4 2 ∧
    (greedyC 4 1 2 (alphaC 4 1 2 0 2)).getLast (greedyList_ne_nil (by decide)) =
      [false, true, false, true] ∧
    (greedyC 4 1 2 (alphaC 4 1 2 0 2)).getLast (greedyList_ne_nil (by decide)) ≠
      gammaC 4 2 := by decide

lemma getLast_greedyC_gammaC_eq_gammaLastReal {n p k : ℕ} (hk : 1 ≤ k) (hn : (p + 1) * k ≤ n) :
    (greedyC n p k (gammaC n k)).getLast
      (greedyList_ne_nil (gammaC_mem_prefixConstrainedWords hn)) = gammaLastReal (p : ℝ) n k := by
  have hγ' := gammaC_mem_realPrefixConstrainedWords (Nat.cast_nonneg p) (by simpa using hn)
  unfold greedyC; apply Option.some.inj
  rw [← List.getLast?_eq_some_getLast, ← realPrefixConstrainedWords_natCast (p := p),
    List.getLast?_eq_some_getLast (greedyList_ne_nil hγ')]
  exact congrArg Option.some (getLast_greedyRealC_gammaC (Nat.cast_nonneg p) hk (by simpa using hn))

/-- **Theorem 3.6 (Part 3(i))**: If $(n, k) = (p + 1, 1)$, the last word of
$\mathcal{D}_p(\gamma_{p+1, 1})$ is $0^p 1 = \gamma_{p+1, 1}$. -/
theorem getLast_greedyC_gammaC_one_of_eq (p : ℕ) :
    (greedyC (p + 1) p 1 (gammaC (p + 1) 1)).getLast
      (greedyList_ne_nil (gammaC_mem_prefixConstrainedWords (by omega))) = gammaC (p + 1) 1 := by
  rw [getLast_greedyC_gammaC_eq_gammaLastReal le_rfl (by omega), gammaLastReal_one_of_eq (by simp)]

/-- **Theorem 3.6 (Part 3(ii))**: If $k$ is odd and $(p + 1)k < n$, the last word of
$\mathcal{D}_p(\gamma_{n,k})$ is $\beta_{n,k}^{n-k-1} = 0^{n-k-1}1^k 0$. -/
theorem getLast_greedyC_gammaC_odd_of_lt {n p k : ℕ} (hodd : Odd k) (hn : (p + 1) * k < n) :
    (greedyC n p k (gammaC n k)).getLast
      (greedyList_ne_nil (gammaC_mem_prefixConstrainedWords (Nat.le_of_lt hn))) =
      betaC n k (n - 1 - k) := by
  have hk1 : 1 ≤ k := by rcases hodd with ⟨m, rfl⟩; omega
  have hle : k + 1 ≤ n := by have := Nat.mul_le_mul_right k (by omega : 1 ≤ p + 1); omega
  rw [getLast_greedyC_gammaC_eq_gammaLastReal hk1 (Nat.le_of_lt hn),
    gammaLastReal_odd_of_lt hodd (by simpa using hn), gammaC_append_false_eq_betaC hle]

/-- **Theorem 3.6 (Part 3(iv) for $p \ge 1$)**: If $p \ge 1$, $k \ge 1$ is even, and
$(p + 1)k \le n$, the last word of $\mathcal{D}_p(\gamma_{n,k})$ is
$\alpha_{n,k}^{1,k} = 0^{kp-1}1^{k-1}0 1 0^{n-(p+1)k}$. -/
theorem getLast_greedyC_gammaC_even_of_pos {n p k : ℕ} (hp : 1 ≤ p) (hk : 1 ≤ k)
    (heven : Even k) (hn : (p + 1) * k ≤ n) :
    (greedyC n p k (gammaC n k)).getLast
      (greedyList_ne_nil (gammaC_mem_prefixConstrainedWords hn)) = alphaC n p k 1 k := by
  have hk2 : 2 ≤ k := by rcases heven with ⟨m, rfl⟩; omega
  have hodd₁ : Odd (k - 1) := by rcases heven with ⟨m, rfl⟩; refine ⟨m - 1, by omega⟩
  have hmul : (p + 1) * k = (p + 1) * (k - 1) + p + 1 := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, Nat.mul_add, Nat.mul_one]
    omega
  have hlt₁ : minPrefixLen (p : ℝ) (k - 1) < minPrefixLen (p : ℝ) k - 1 := by simp; omega
  rw [getLast_greedyC_gammaC_eq_gammaLastReal hk hn,
    gammaLastReal_even_eq hk heven (by simpa using hn), gammaLastReal_odd_of_lt hodd₁ hlt₁]
  simp only [minPrefixLen_natCast]; unfold alphaC blockZeroOne; rw [gammaC_def]
  have hsub : (p + 1) * k - 1 - 1 - (k - 1) = p * k - 1 := by have := Nat.add_one_mul p k; omega
  rw [hsub]; simp [List.append_assoc]

/-- **Theorem 3.6 (Part 3(iii) for $p \ge 1$)**: If $p \ge 1$, $k \ge 3$ is odd, and
$n = (p + 1)k$, the last word of $\mathcal{D}_p(\gamma_{n,k})$ is
$\alpha_{n,k}^{1,k-1} = 0^{(k-1)p-1}1^{k-2}0 1 0^p 1$. -/
theorem getLast_greedyC_gammaC_odd_of_eq_of_pos {n p k : ℕ} (hp : 1 ≤ p) (hk : 3 ≤ k)
    (hodd : Odd k) (hn : n = (p + 1) * k) :
    (greedyC n p k (gammaC n k)).getLast
      (greedyList_ne_nil (gammaC_mem_prefixConstrainedWords (by omega))) =
      alphaC n p k 1 (k - 1) := by
  have heven₁ : Even (k - 1) := by rcases hodd with ⟨m, rfl⟩; exact ⟨m, by omega⟩
  have hmul : (p + 1) * (k - 1) ≤ n - 1 := by
    have : (p + 1) * k = (p + 1) * (k - 1) + (p + 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), Nat.mul_add, Nat.mul_one]
    omega
  rw [getLast_greedyC_gammaC_eq_gammaLastReal (by omega) (by omega),
    gammaLastReal_eq_append_true (by omega) (by simpa using hn),
    ← getLast_greedyC_gammaC_eq_gammaLastReal (by omega) hmul,
    getLast_greedyC_gammaC_even_of_pos hp (by omega) heven₁ hmul,
    ← alphaC_eq_append_true_of_lt (by omega) hn]

private lemma gammaLastReal_zero_diag : ∀ k : ℕ, 1 ≤ k →
    gammaLastReal (0 : ℝ) k k = List.replicate k true
  | 0, hk => by omega
  | 1, _ => by rw [gammaLastReal_one_of_eq (by simp)]; rfl
  | k + 2, _ => by
    rw [gammaLastReal_eq_append_true (by omega) (by simp), show k + 2 - 1 = k + 1 by omega,
      gammaLastReal_zero_diag (k + 1) (by omega), ← List.replicate_succ']

/-- **Theorem 3.6 (Part 3(iii) for $p = 0$)**: If $p = 0$ and $n = k \ge 1$, the last word of
$\mathcal{D}_0(\gamma_{k,k})$ is $\alpha_{k,k} = 1^k$. -/
theorem getLast_greedyC_zero_gammaC_of_eq {k : ℕ} (hk : 1 ≤ k) :
    (greedyC k 0 k (gammaC k k)).getLast
      (greedyList_ne_nil (gammaC_mem_prefixConstrainedWords (by omega))) = alphaCZero k k := by
  rw [getLast_greedyC_gammaC_eq_gammaLastReal hk (by omega),
    show ((0 : ℕ) : ℝ) = 0 by norm_num, gammaLastReal_zero_diag k hk]; simp [alphaCZero]

/-- **Theorem 3.6 (Part 1, terminal word for $p = 0$)**: For $1 \le k \le n$,
$\mathcal{D}_0(\alpha_{n,k})$ ends with $\gamma_{n,k}$. -/
theorem getLast_greedyC_alphaCZero {n k : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) :
    (greedyC n 0 k (alphaCZero n k)).getLast
      (greedyList_ne_nil (alphaCZero_mem_prefixConstrainedWords hn)) = gammaC n k := by
  rcases eq_or_lt_of_le hn with rfl | hlt
  · have hα : alphaCZero k k = gammaC k k := by simp [alphaCZero, gammaC_def]
    simpa [hα] using (getLast_greedyC_zero_gammaC_of_eq hk).trans hα
  · simpa using getLast_greedyC_betaC (p := 0) (j := 0) hk (by omega) (by omega)

/-- **Theorem 3.6 (Part 3(iv) for $p = 0$)**: If $p = 0$, $k \ge 1$ is even, and $k \le n$, the
last word of $\mathcal{D}_0(\gamma_{n,k})$ is $\alpha_{n,k} = 1^k 0^{n-k}$. -/
theorem getLast_greedyC_zero_gammaC_even {n k : ℕ} (hk : 1 ≤ k) (heven : Even k) (hn : k ≤ n) :
    (greedyC n 0 k (gammaC n k)).getLast
      (greedyList_ne_nil (gammaC_mem_prefixConstrainedWords (by simpa using hn))) =
      alphaCZero n k := by
  have hk2 : 2 ≤ k := by rcases heven with ⟨m, rfl⟩; omega
  rw [getLast_greedyC_gammaC_eq_gammaLastReal hk (by simpa using hn),
    show ((0 : ℕ) : ℝ) = 0 by norm_num, gammaLastReal_even_eq hk heven (by simpa using hn),
    minPrefixLen_zero_left, gammaLastReal_zero_diag (k - 1) (by omega),
    ← List.replicate_succ', Nat.sub_add_cancel hk]; rfl

/-- **Proposition 3.9 (Cardinality)**: For $1 \le k$ and $(p + 1)k \le n$,
$|\textit{Gen}_p(n,k)| = n - k + 1 - p$. -/
theorem card_genC {n p k : ℕ} (hk : 1 ≤ k) (hn : (p + 1) * k ≤ n) :
    (genC n p k).card = n - k + 1 - p := by
  rw [← genRealC_natCast]
  have hn_real : ((p : ℝ) + 1) * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  simpa using card_genRealC (Nat.cast_nonneg p) hk hn_real

/-- **Proposition 3.9 ($p = 0$)**: For $1 \le k \le n$,
$\textit{Gen}_0(n,k) = \{\beta_{n,k}^i \mid 0 \le i \le n - k\}$. -/
theorem genC_zero_eq {n k : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) :
    genC n 0 k = (Icc 0 (n - k)).image (betaC n k) := by
  induction n using Nat.strongRecOn generalizing k with
  | ind n ih =>
    ext w; simp only [mem_image, mem_Icc, Nat.zero_le, true_and]
    refine ⟨fun hw => ?_, fun ⟨i, hi, h⟩ => h ▸ betaC_mem_genC hk (by omega) (by omega)⟩
    rcases eq_or_lt_of_le hn with rfl | hlt
    · rcases eq_or_lt_of_le hk with rfl | hk2
      · rw [genC_one_of_eq rfl, mem_singleton] at hw
        exact ⟨0, Nat.zero_le _, by simp [hw, gammaC_def, betaC_def]⟩
      · rw [genC_eq_map_true_of_eq hk2 (by omega), mem_map] at hw; rcases hw with ⟨u, hu, rfl⟩
        rw [ih (k - 1) (by omega) (by omega) le_rfl, mem_image] at hu
        rcases hu with ⟨i, hi, rfl⟩; simp only [mem_Icc, Nat.sub_self, Nat.le_zero] at hi
        rcases hi with ⟨_, rfl⟩
        exact ⟨0, Nat.zero_le _, by
          simp [appendSuffixEmb_apply, betaC_def, ← List.replicate_succ', Nat.sub_add_cancel hk]⟩
    · rw [genC_eq_insert_map_false_of_lt hk (by omega), mem_insert, mem_map] at hw
      rcases hw with rfl | ⟨u, hu, rfl⟩
      · exact ⟨n - k, le_rfl, betaC_sub_self n k⟩
      · rw [ih (n - 1) (by omega) hk (by omega), mem_image] at hu
        rcases hu with ⟨i, hi, rfl⟩; simp only [mem_Icc] at hi
        have hi_lt : i + k < n := by omega
        exact ⟨i, by omega, by simpa [appendSuffixEmb_apply] using betaC_eq_append_false hi_lt⟩

/-- **Proposition 3.9 ($p \ge 1$)**: For $1 \le p$, $1 \le k$, and $(p + 1)k \le n$,
$\textit{Gen}_p(n,k) = \bigcup_{j=1}^k \{\alpha_{n,k}^{i,j} \mid 0 \le i < p\} \cup
\{\beta_{n,k}^i \mid pk + 1 \le i \le n - k\}$. -/
theorem genC_eq_of_pos {n p k : ℕ} (hp : 1 ≤ p) (hk : 1 ≤ k) (hn : (p + 1) * k ≤ n) :
    genC n p k = ((Ico 0 p ×ˢ Icc 1 k).image (fun ij => alphaC n p k ij.1 ij.2)) ∪
      ((Icc (p * k + 1) (n - k)).image (betaC n k)) := by
  induction n using Nat.strongRecOn generalizing k with
  | ind n ih =>
    ext w; simp only [mem_union, mem_image, mem_product, mem_Ico, mem_Icc, Nat.zero_le, true_and,
      Prod.exists]
    refine ⟨fun hw => ?_, fun h => ?_⟩
    · rcases eq_or_lt_of_le hn with heq | hlt
      · rcases eq_or_lt_of_le hk with rfl | hk2
        · rw [genC_one_of_eq (by omega), mem_singleton] at hw
          exact Or.inl ⟨0, 1, ⟨hp, le_rfl, le_rfl⟩,
            hw ▸ alphaC_zero_last_eq_gammaC le_rfl heq.symm⟩
        · rw [genC_eq_map_true_of_eq hk2 heq.symm, mem_map] at hw; rcases hw with ⟨u, hu, rfl⟩
          have hmul : (p + 1) * k = (p + 1) * (k - 1) + (p + 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hk, Nat.mul_add, Nat.mul_one]
          have hle_n : k ≤ n := by have := Nat.mul_le_mul_right k (by omega : 1 ≤ p + 1); omega
          rw [ih (n - 1) (by omega) (by omega) (by omega)] at hu
          simp only [mem_union, mem_image, mem_product, mem_Ico, mem_Icc, Nat.zero_le, true_and,
            Prod.exists] at hu
          rcases hu with ⟨i, j, ⟨hi, hj1, hjk⟩, rfl⟩ | ⟨m, ⟨hm1, hm2⟩, rfl⟩
          · have hjk_lt : j < k := by omega
            exact Or.inl ⟨i, j, ⟨hi, hj1, by omega⟩, by
              simpa [appendSuffixEmb_apply] using alphaC_eq_append_true_of_lt hjk_lt heq.symm⟩
          · have hpk : (n - 1) - (k - 1) = p * k := by have := Nat.add_one_mul p k; omega
            have hm_eq : p * k - (p * k - m) = m := by omega
            have hi_lt : p * k - m < p := by
              have : p * k = p * (k - 1) + p := by
                conv_lhs => rw [← Nat.sub_add_cancel hk, Nat.mul_add, Nat.mul_one]
              omega
            refine Or.inl ⟨p * k - m, k, ⟨hi_lt, hk, le_rfl⟩, ?_⟩
            have hlast := alphaC_last_eq_betaC_append_true hk (Nat.le_of_lt hi_lt) heq.symm
            simpa [appendSuffixEmb_apply, hm_eq] using hlast
      · rw [genC_eq_insert_map_false_of_lt hk hlt, mem_insert, mem_map] at hw
        rcases hw with rfl | ⟨u, hu, rfl⟩
        · refine Or.inr ⟨n - k, ⟨?_, le_rfl⟩, betaC_sub_self n k⟩
          have := Nat.add_one_mul p k; omega
        · have hle_n : k ≤ n := by have := Nat.mul_le_mul_right k (by omega : 1 ≤ p + 1); omega
          rw [ih (n - 1) (by omega) hk (by omega)] at hu
          simp only [mem_union, mem_image, mem_product, mem_Ico, mem_Icc, Nat.zero_le, true_and,
            Prod.exists] at hu
          rcases hu with ⟨i, j, ⟨hi, hj1, hjk⟩, rfl⟩ | ⟨i, ⟨hi1, hi2⟩, rfl⟩
          · exact Or.inl ⟨i, j, ⟨hi, hj1, hjk⟩, by
              simpa [appendSuffixEmb_apply] using alphaC_eq_append_false hlt⟩
          · have hi_lt : i + k < n := by omega
            exact Or.inr ⟨i, ⟨hi1, by omega⟩, by
              simpa [appendSuffixEmb_apply] using betaC_eq_append_false hi_lt⟩
    · rcases h with ⟨i, j, ⟨hi, hj1, hjk⟩, rfl⟩ | ⟨i, ⟨hi1, hi2⟩, rfl⟩
      · exact alphaC_mem_genC hj1 hjk (Nat.le_of_lt hi) hn
      · exact betaC_mem_genC hk (by omega) (by omega)

end Papers.arxiv_2406_16405
