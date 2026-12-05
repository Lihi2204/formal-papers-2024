module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxime Flin, Parth Mittal, "$(\Delta + 1)$
   Vertex Coloring in $O(n)$ Communication", arXiv:2404.19081, https://arxiv.org/abs/2404.19081.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_19081.Defs
import CslibFrontier.Foundations.Data.BitString.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2404_19081.Prelims

/-!
# Non-Deterministic Upper Bound for $(\Delta + 1)$-Coloring

This module formalizes Section 3 (`main.tex:776-859`) of Flin and Mittal (`arXiv:2404.19081`):
a lower bound on the number of proper $(\Delta + 1)$-colorings of any $n$-vertex graph of maximum
degree at most $\Delta$ (Lemma 3.2), the existence of a universal family of at most $2^{4n}$
colorings covering all such graphs, and the resulting $4n$-bit ($O(n)$) non-deterministic
communication protocol (Theorem 3.1).

## Main results

* `Papers.arxiv_2404_19081.lem_num_colorings`: Lemma 3.2 (`prop:num-colorings`,
  `main.tex:804-841`), proving `((Δ + 1) / e) ^ n ≤ card (G.Coloring (Fin (Δ + 1)))`.
* `Papers.arxiv_2404_19081.exists_universal_coloring_family`: existence of a family
  `𝒞` of at most `2 ^ (4 * n)` colorings containing a proper $(\Delta + 1)$-coloring for every
  $n$-vertex graph of maximum degree at most $\Delta$ (`main.tex:843-858`).
* `Papers.arxiv_2404_19081.thm_non_det`: Theorem 3.1 (`thm:non-det`, `main.tex:787-791`),
  a $4n$-bit non-deterministic communication protocol for $(\Delta + 1)$-coloring.
-/

public section

namespace Papers.arxiv_2404_19081

open Cslib Finset
open scoped BigOperators

/-! ### Lemma 3.2: Lower Bound on the Number of $(\Delta + 1)$-Colorings (`prop:num-colorings`) -/

/-- Proper partial colorings of the vertices appearing in the first `k` positions of `π`. -/
private def PartialColoring {n : ℕ} (G : SimpleGraph (Fin n)) (Δ : ℕ)
    (π : Equiv.Perm (Fin n)) (k : ℕ) : Type :=
  {f : {v : Fin n // (π v).1 < k} → Fin (Δ + 1) //
    ∀ u v : {v : Fin n // (π v).1 < k}, G.Adj u.1 v.1 → f u ≠ f v}

private noncomputable instance {n : ℕ} (G : SimpleGraph (Fin n)) (Δ : ℕ)
    (π : Equiv.Perm (Fin n)) (k : ℕ) : Fintype (PartialColoring G Δ π k) := by
  classical
  unfold PartialColoring
  infer_instance

private theorem card_partialColoring_ge_prod {n Δ : ℕ} (G : SimpleGraph (Fin n))
    (hdeg : ∀ v, vertexDegree G v ≤ Δ) (π : Equiv.Perm (Fin n)) :
    ∀ k (hk : k ≤ n),
      ∏ j : Fin k, (Δ + 1 - predDegree G π (π.symm ⟨j.1, j.2.trans_le hk⟩)) ≤
        Fintype.card (PartialColoring G Δ π k)
  | 0, _ => by
      have hne : Nonempty (PartialColoring G Δ π 0) :=
        ⟨⟨fun v => absurd v.2 (Nat.not_lt_zero _), fun u => absurd u.2 (Nat.not_lt_zero _)⟩⟩
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
      exact Nat.succ_le_of_lt (Fintype.card_pos (α := PartialColoring G Δ π 0))
  | k + 1, hk => by
      classical
      let vk : Fin n := π.symm ⟨k, hk⟩
      have hvk : (π vk).1 = k := by simp [vk]
      let avail (f : PartialColoring G Δ π k) : Finset (Fin (Δ + 1)) :=
        univ \ (((G.neighborFinset vk).filter fun u => π u < π vk).image fun u =>
          if hu : (π u).1 < k then f.1 ⟨u, hu⟩ else ⟨0, Nat.zero_lt_succ Δ⟩)
      have havail_card (f : PartialColoring G Δ π k) :
          Δ + 1 - predDegree G π vk ≤ (avail f).card := by
        dsimp only [avail]
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
          predDegree_eq_card_filter]
        exact Nat.sub_le_sub_left card_image_le _
      let extSet : Type := Σ f : PartialColoring G Δ π k, avail f
      let embed : extSet → PartialColoring G Δ π (k + 1) := fun ⟨f, ⟨c, hc⟩⟩ =>
        ⟨fun ⟨u, hu⟩ => if hlt : (π u).1 < k then f.1 ⟨u, hlt⟩ else c, by
          intro ⟨u, hu⟩ ⟨w, hw⟩ hadj
          by_cases hu' : (π u).1 < k <;> by_cases hw' : (π w).1 < k
          · simp only [hu', hw', ↓reduceDIte]
            exact f.2 ⟨u, hu'⟩ ⟨w, hw'⟩ hadj
          · simp only [hu', hw', ↓reduceDIte]
            have hw_eq : w = vk := π.injective (Fin.ext (by rw [hvk]; omega))
            subst hw_eq
            intro heq
            have hmem : c ∈ (((G.neighborFinset vk).filter fun u => π u < π vk).image fun u =>
                if hu : (π u).1 < k then f.1 ⟨u, hu⟩ else ⟨0, Nat.zero_lt_succ Δ⟩) := by
              refine mem_image.mpr ⟨u, mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
              · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj.symm
              · exact Fin.lt_def.mpr (by rw [hvk]; exact hu')
              · simp [hu', heq]
            exact (mem_sdiff.mp hc).2 hmem
          · simp only [hu', hw', ↓reduceDIte]
            have hu_eq : u = vk := π.injective (Fin.ext (by rw [hvk]; omega))
            subst hu_eq
            intro heq
            have hmem : c ∈ (((G.neighborFinset vk).filter fun w => π w < π vk).image fun w =>
                if hw : (π w).1 < k then f.1 ⟨w, hw⟩ else ⟨0, Nat.zero_lt_succ Δ⟩) := by
              refine mem_image.mpr ⟨w, mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
              · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj
              · exact Fin.lt_def.mpr (by rw [hvk]; exact hw')
              · simp [hw', heq]
            exact (mem_sdiff.mp hc).2 hmem
          · have hu_eq : u = vk := π.injective (Fin.ext (by rw [hvk]; omega))
            have hw_eq : w = vk := π.injective (Fin.ext (by rw [hvk]; omega))
            subst hu_eq; subst hw_eq
            exact absurd hadj (G.loopless.irrefl _)⟩
      have hinj : Function.Injective embed := by
        intro ⟨f₁, ⟨c₁, hc₁⟩⟩ ⟨f₂, ⟨c₂, hc₂⟩⟩ hEq
        have hfun := congrArg Subtype.val hEq
        have hf : f₁ = f₂ := by
          apply Subtype.ext
          funext ⟨u, hu⟩
          have := congrFun hfun ⟨u, hu.trans (Nat.lt_succ_self k)⟩
          simpa [embed, hu] using this
        subst hf
        have hc : c₁ = c₂ := by
          have hvk_lt : (π vk).1 < k + 1 := by rw [hvk]; exact Nat.lt_succ_self k
          have hvk_not : ¬ (π vk).1 < k := by rw [hvk]; exact Nat.lt_irrefl k
          have := congrFun hfun ⟨vk, hvk_lt⟩
          simpa [embed, hvk_not] using this
        subst hc
        rfl
      have hcard_le : Fintype.card extSet ≤ Fintype.card (PartialColoring G Δ π (k + 1)) :=
        Fintype.card_le_of_injective embed hinj
      have hcard_sigma : Fintype.card extSet =
          ∑ f : PartialColoring G Δ π k, (avail f).card := by
        simp [extSet, Fintype.card_sigma]
      have hprod_split :
          ∏ j : Fin (k + 1), (Δ + 1 - predDegree G π (π.symm ⟨j.1, j.2.trans_le hk⟩)) =
            (∏ j : Fin k,
              (Δ + 1 - predDegree G π (π.symm ⟨j.1, j.2.trans_le (Nat.le_of_succ_le hk)⟩))) *
              (Δ + 1 - predDegree G π vk) := by
        rw [Fin.prod_univ_castSucc]
        rfl
      have ih := card_partialColoring_ge_prod G hdeg π k (Nat.le_of_succ_le hk)
      calc ∏ j : Fin (k + 1), (Δ + 1 - predDegree G π (π.symm ⟨j.1, j.2.trans_le hk⟩))
          = (∏ j : Fin k,
              (Δ + 1 - predDegree G π (π.symm ⟨j.1, j.2.trans_le (Nat.le_of_succ_le hk)⟩))) *
              (Δ + 1 - predDegree G π vk) := hprod_split
        _ ≤ Fintype.card (PartialColoring G Δ π k) * (Δ + 1 - predDegree G π vk) :=
            Nat.mul_le_mul_right _ ih
        _ = ∑ _f : PartialColoring G Δ π k, (Δ + 1 - predDegree G π vk) := by
            rw [sum_const, card_univ, smul_eq_mul]
        _ ≤ ∑ f : PartialColoring G Δ π k, (avail f).card :=
            sum_le_sum fun f _ => havail_card f
        _ = Fintype.card extSet := hcard_sigma.symm
        _ ≤ Fintype.card (PartialColoring G Δ π (k + 1)) := hcard_le

private theorem prod_availSlack_le_card_colorings {n Δ : ℕ} (G : SimpleGraph (Fin n))
    (hdeg : ∀ v, vertexDegree G v ≤ Δ) (π : Equiv.Perm (Fin n)) :
    ∏ v : Fin n, (Δ + 1 - predDegree G π v) ≤ Fintype.card (G.Coloring (Fin (Δ + 1))) := by
  have hbase := card_partialColoring_ge_prod G hdeg π n le_rfl
  have hprod : ∏ j : Fin n, (Δ + 1 - predDegree G π (π.symm ⟨j.1, j.2⟩)) =
      ∏ v : Fin n, (Δ + 1 - predDegree G π v) :=
    Fintype.prod_equiv π.symm _ _ fun j => rfl
  have hequiv : PartialColoring G Δ π n ≃ G.Coloring (Fin (Δ + 1)) :=
    { toFun := fun f => SimpleGraph.Coloring.mk (fun v => f.1 ⟨v, (π v).2⟩)
        (fun h => f.2 ⟨_, (π _).2⟩ ⟨_, (π _).2⟩ h)
      invFun := fun C => ⟨fun v => C v.1, fun _ _ h => C.valid h⟩
      left_inv := fun f => by apply Subtype.ext; funext ⟨v, hv⟩; rfl
      right_inv := fun C => by ext v; rfl }
  rw [hprod, Fintype.card_congr hequiv] at hbase
  exact hbase

/-- **Lemma 3.2 (`prop:num-colorings`, `main.tex:804-841`)**: the number of proper
$(\Delta + 1)$-colorings of an $n$-vertex graph $G$ with maximum degree at most $\Delta$ is at
least $\left(\frac{\Delta + 1}{e}\right)^n$. -/
theorem lem_num_colorings {n Δ : ℕ} (G : SimpleGraph (Fin n))
    (hdeg : ∀ v, vertexDegree G v ≤ Δ) :
    (((Δ + 1 : ℕ) : ℝ) / Real.exp 1) ^ n ≤
      (Fintype.card (G.Coloring (Fin (Δ + 1))) : ℝ) := by
  have hcard_pos : (0 : ℝ) < Fintype.card (G.Coloring (Fin (Δ + 1))) := by
    have h1 := prod_availSlack_le_card_colorings G hdeg (Equiv.refl (Fin n))
    have hprod_pos : 0 < ∏ v : Fin n, (Δ + 1 - predDegree G (Equiv.refl (Fin n)) v) :=
      prod_pos fun v _ => by
        have := (predDegree_le_vertexDegree G (Equiv.refl (Fin n)) v).trans (hdeg v)
        omega
    exact Nat.cast_pos.mpr (lt_of_lt_of_le hprod_pos h1)
  have hperm_pos : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin n)) := by
    rw [Fintype.card_perm, Fintype.card_fin]
    exact Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hlog_perm (π : Equiv.Perm (Fin n)) :
      ∑ v : Fin n, Real.log ((Δ + 1 - predDegree G π v : ℕ) : ℝ) ≤
        Real.log (Fintype.card (G.Coloring (Fin (Δ + 1))) : ℝ) := by
    have hprod_le : (∏ v : Fin n, ((Δ + 1 - predDegree G π v : ℕ) : ℝ)) ≤
        (Fintype.card (G.Coloring (Fin (Δ + 1))) : ℝ) := by
      exact_mod_cast prod_availSlack_le_card_colorings G hdeg π
    have hpos_v (v : Fin n) : ((Δ + 1 - predDegree G π v : ℕ) : ℝ) ≠ 0 := by
      have := (predDegree_le_vertexDegree G π v).trans (hdeg v)
      exact Nat.cast_ne_zero.mpr (by omega)
    rw [← Real.log_prod (fun v _ => hpos_v v)]
    exact Real.log_le_log (prod_pos fun v _ => lt_of_le_of_ne (Nat.cast_nonneg _) (hpos_v v).symm)
      hprod_le
  have hlog_avg :
      ∑ v : Fin n, (1 / (vertexDegree G v + 1 : ℝ)) *
          ∑ i ∈ range (vertexDegree G v + 1), Real.log ((Δ + 1 - i : ℕ) : ℝ) ≤
        Real.log (Fintype.card (G.Coloring (Fin (Δ + 1))) : ℝ) := by
    calc ∑ v : Fin n, (1 / (vertexDegree G v + 1 : ℝ)) *
            ∑ i ∈ range (vertexDegree G v + 1), Real.log ((Δ + 1 - i : ℕ) : ℝ)
        = ∑ v : Fin n, (1 / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) *
            ∑ π : Equiv.Perm (Fin n), Real.log ((Δ + 1 - predDegree G π v : ℕ) : ℝ) := by
          refine sum_congr rfl fun v _ => (avg_predDegree_perm_eq G v _).symm
      _ = (1 / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) *
            ∑ π : Equiv.Perm (Fin n),
              ∑ v : Fin n, Real.log ((Δ + 1 - predDegree G π v : ℕ) : ℝ) := by
          rw [← mul_sum, sum_comm]
      _ ≤ (1 / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) *
            ∑ _π : Equiv.Perm (Fin n),
              Real.log (Fintype.card (G.Coloring (Fin (Δ + 1))) : ℝ) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun π _ => hlog_perm π) (by positivity)
      _ = Real.log (Fintype.card (G.Coloring (Fin (Δ + 1))) : ℝ) := by
          rw [sum_const, card_univ, nsmul_eq_mul]
          field_simp
  have hterm_ge (v : Fin n) :
      Real.log (((Δ + 1 : ℕ) : ℝ) / Real.exp 1) ≤
        (1 / (vertexDegree G v + 1 : ℝ)) *
          ∑ i ∈ range (vertexDegree G v + 1), Real.log ((Δ + 1 - i : ℕ) : ℝ) := by
    have hstep1 :
        (1 / ((Δ + 1 : ℕ) : ℝ)) *
            ∑ i ∈ range (Δ + 1), Real.log ((Δ + 1 - i : ℕ) : ℝ) ≤
          (1 / (vertexDegree G v + 1 : ℝ)) *
            ∑ i ∈ range (vertexDegree G v + 1), Real.log ((Δ + 1 - i : ℕ) : ℝ) := by
      have h := prop_avg_antitone_range (m := Δ + 1) (r := vertexDegree G v + 1)
        (Nat.succ_pos _) (Nat.succ_le_succ (hdeg v))
        (f := fun i => Real.log ((Δ + 1 - i : ℕ) : ℝ)) fun i j hij hjm =>
          Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (by omega))
      simpa only [Nat.cast_add, Nat.cast_one] using h
    have hprod_fact :
        ∑ i ∈ range (Δ + 1), Real.log ((Δ + 1 - i : ℕ) : ℝ) =
          Real.log (((Δ + 1).factorial : ℕ) : ℝ) := by
      rw [← Real.log_prod (fun i hi => Nat.cast_ne_zero.mpr (by
        have := mem_range.mp hi; omega))]
      congr 1
      have hnat : ∏ i ∈ range (Δ + 1), (Δ + 1 - i) = (Δ + 1).factorial := by
        have hcongr : ∏ i ∈ range (Δ + 1), (Δ + 1 - i) =
            ∏ i ∈ range (Δ + 1), (Δ + 1 - 1 - i + 1) :=
          prod_congr rfl fun i hi => by have := mem_range.mp hi; omega
        rw [hcongr, Finset.prod_range_reflect (fun k => k + 1) (Δ + 1),
          Finset.prod_range_add_one_eq_factorial]
      exact_mod_cast hnat
    have hstirl : ((Δ + 1 : ℕ) : ℝ) * Real.log (((Δ + 1 : ℕ) : ℝ) / Real.exp 1) ≤
        Real.log (((Δ + 1).factorial : ℕ) : ℝ) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) (factorial_ge_div_exp_pow (Δ + 1))
    have hdiv : Real.log (((Δ + 1 : ℕ) : ℝ) / Real.exp 1) ≤
        (1 / ((Δ + 1 : ℕ) : ℝ)) * Real.log (((Δ + 1).factorial : ℕ) : ℝ) := by
      have hpos : (0 : ℝ) < (Δ + 1 : ℕ) := by positivity
      rw [one_div, le_inv_mul_iff₀ hpos]
      linarith [hstirl]
    rw [hprod_fact] at hstep1
    linarith [hstep1, hdiv]
  have hlog_final : Real.log ((((Δ + 1 : ℕ) : ℝ) / Real.exp 1) ^ n) ≤
      Real.log (Fintype.card (G.Coloring (Fin (Δ + 1))) : ℝ) := by
    rw [Real.log_pow]
    calc (n : ℝ) * Real.log (((Δ + 1 : ℕ) : ℝ) / Real.exp 1)
        = ∑ _v : Fin n, Real.log (((Δ + 1 : ℕ) : ℝ) / Real.exp 1) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ v : Fin n, (1 / (vertexDegree G v + 1 : ℝ)) *
            ∑ i ∈ range (vertexDegree G v + 1), Real.log ((Δ + 1 - i : ℕ) : ℝ) :=
          sum_le_sum fun v _ => hterm_ge v
      _ ≤ Real.log (Fintype.card (G.Coloring (Fin (Δ + 1))) : ℝ) := hlog_avg
  exact (Real.log_le_log_iff (by positivity) hcard_pos).mp hlog_final

/-! ### Universal Coloring Family and Theorem 3.1 (`thm:non-det`) -/

private theorem sq_lt_four_pow {n : ℕ} (hn : 1 ≤ n) : n ^ 2 < 4 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : (k + 1) ^ 2 ≤ 4 * k ^ 2 := by nlinarith
    have h2 : 4 * k ^ 2 < 4 * 4 ^ k := Nat.mul_lt_mul_of_pos_left ih (by norm_num)
    calc (k + 1) ^ 2 ≤ 4 * k ^ 2 := h1
      _ < 4 * 4 ^ k := h2
      _ = 4 ^ (k + 1) := by rw [pow_succ']

private theorem card_simpleGraph_le (n : ℕ) :
    Nat.card (SimpleGraph (Fin n)) ≤ 2 ^ (n ^ 2) := by
  classical
  rw [Nat.card_eq_fintype_card]
  have hinj : Function.Injective (fun G : SimpleGraph (Fin n) =>
      fun p : Fin n × Fin n => decide (G.Adj p.1 p.2)) := by
    intro G₁ G₂ h
    ext u v
    have := congrFun h (u, v)
    simpa only [decide_eq_decide] using this
  calc Fintype.card (SimpleGraph (Fin n))
      ≤ Fintype.card (Fin n × Fin n → Bool) := Fintype.card_le_of_injective _ hinj
    _ = 2 ^ (n ^ 2) := by simp [pow_two]

/-- **Universal $(\Delta + 1)$-coloring family (`main.tex:843-858`)**: for all $n, \Delta$,
there exists a family $\mathcal{C}_{n, \Delta}$ of at most $2^{4n}$ colorings in
$\{0, \ldots, \Delta\}^n$ such that every $n$-vertex graph of maximum degree at most $\Delta$ has
a proper coloring in $\mathcal{C}_{n, \Delta}$. -/
theorem exists_universal_coloring_family (n Δ : ℕ) :
    ∃ C : Finset (Fin n → Fin (Δ + 1)), C.card ≤ 2 ^ (4 * n) ∧
      ∀ G : SimpleGraph (Fin n), (∀ v, vertexDegree G v ≤ Δ) →
        ∃ c ∈ C, IsProperColoring G c := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨{Fin.elim0}, by simp, fun G _ =>
      ⟨Fin.elim0, mem_singleton_self _, IsProperColoring.mk fun u => u.elim0⟩⟩
  set t : ℕ := ⌈Real.exp n * (n : ℝ) ^ 2⌉₊
  have ht_le : t ≤ 2 ^ (4 * n) := by
    have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hen : Real.exp n < (3 : ℝ) ^ n := by
      rw [show (n : ℝ) = (n : ℕ) * (1 : ℝ) by ring, Real.exp_nat_mul]
      exact pow_lt_pow_left₀ he3 (Real.exp_pos 1).le hn.ne'
    have hsq : ((n : ℝ) ^ 2) < (4 : ℝ) ^ n := by exact_mod_cast sq_lt_four_pow hn
    have hprod : Real.exp n * (n : ℝ) ^ 2 < (12 : ℝ) ^ n := by
      calc Real.exp n * (n : ℝ) ^ 2 < (3 : ℝ) ^ n * (4 : ℝ) ^ n :=
            mul_lt_mul hen hsq.le (by positivity) (by positivity)
        _ = (12 : ℝ) ^ n := by rw [← mul_pow]; norm_num
    have h12 : (12 : ℕ) ^ n ≤ 2 ^ (4 * n) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (by norm_num) n
    exact Nat.ceil_le.mpr (hprod.le.trans (by exact_mod_cast h12))
  let Col := Fin n → Fin (Δ + 1)
  let Ω := Fin t → Col
  let validG : Finset (SimpleGraph (Fin n)) := univ.filter fun G => ∀ v, vertexDegree G v ≤ Δ
  let bad (G : SimpleGraph (Fin n)) : Finset Ω :=
    univ.filter fun f => ∀ i : Fin t, ¬IsProperColoring G (f i)
  have hbad_bound (G : SimpleGraph (Fin n)) (hG : G ∈ validG) :
      ((bad G).card : ℝ) ≤ (Fintype.card Ω : ℝ) * Real.exp (-(n : ℝ) ^ 2) := by
    have hdeg : ∀ v, vertexDegree G v ≤ Δ := (mem_filter.mp hG).2
    let goodC : Finset Col := univ.filter (IsProperColoring G)
    let badC : Finset Col := univ.filter fun c => ¬IsProperColoring G c
    have hbad_card : (bad G).card = badC.card ^ t := by
      have heq : (bad G).card = Fintype.card (Fin t → badC) := by
        rw [← Fintype.card_coe]
        refine Fintype.card_congr
          { toFun := fun ⟨f, hf⟩ i => ⟨f i, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hf).2 i⟩⟩
            invFun := fun g => ⟨fun i => (g i).1, mem_filter.mpr ⟨mem_univ _, fun i =>
              (mem_filter.mp (g i).2).2⟩⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun _ => rfl }
      rw [heq, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
    have hgood_eq : goodC.card = Fintype.card (G.Coloring (Fin (Δ + 1))) := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun ⟨c, hc⟩ => SimpleGraph.Coloring.mk c fun h => (mem_filter.mp hc).2.adj h
          invFun := fun C =>
            ⟨C, mem_filter.mpr ⟨mem_univ _, SimpleGraph.Coloring.isProperColoring C⟩⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun C => by ext v; rfl }
    have hgood_ge : (((Δ + 1 : ℕ) : ℝ) / Real.exp 1) ^ n ≤ (goodC.card : ℝ) := by
      rw [hgood_eq]
      exact lem_num_colorings G hdeg
    have htot_col : (Fintype.card Col : ℝ) = ((Δ + 1 : ℕ) : ℝ) ^ n := by
      simp [Col]
    have hsplit_col : goodC.card + badC.card = Fintype.card Col := by
      have h1 : goodC ∪ badC = univ := by
        ext c; simp only [goodC, badC, mem_union, mem_filter, mem_univ, true_and, iff_true]; tauto
      have h2 : Disjoint goodC badC := by
        rw [disjoint_left]; intro c hc1 hc2
        exact (mem_filter.mp hc2).2 (mem_filter.mp hc1).2
      rw [← card_union_of_disjoint h2, h1, card_univ]
    have hbadC_le : (badC.card : ℝ) ≤ (Fintype.card Col : ℝ) * (1 - Real.exp (-(n : ℝ))) := by
      have hcast : (goodC.card : ℝ) + (badC.card : ℝ) = (Fintype.card Col : ℝ) := by
        exact_mod_cast hsplit_col
      have hrew : (((Δ + 1 : ℕ) : ℝ) / Real.exp 1) ^ n =
          (Fintype.card Col : ℝ) * Real.exp (-(n : ℝ)) := by
        rw [htot_col, div_pow, div_eq_mul_inv, ← Real.exp_nat_mul, mul_one, Real.exp_neg]
      rw [hrew] at hgood_ge
      linarith
    have h1sub_nn : (0 : ℝ) ≤ 1 - Real.exp (-(n : ℝ)) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg n)))
    have h1sub_exp : 1 - Real.exp (-(n : ℝ)) ≤ Real.exp (-Real.exp (-(n : ℝ))) := by
      linarith [Real.add_one_le_exp (-Real.exp (-(n : ℝ)))]
    have hΩ_card : (Fintype.card Ω : ℝ) = (Fintype.card Col : ℝ) ^ t := by
      simp [Ω]
    calc ((bad G).card : ℝ)
        = (badC.card : ℝ) ^ t := by exact_mod_cast hbad_card
      _ ≤ ((Fintype.card Col : ℝ) * (1 - Real.exp (-(n : ℝ)))) ^ t :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hbadC_le t
      _ = (Fintype.card Ω : ℝ) * (1 - Real.exp (-(n : ℝ))) ^ t := by rw [mul_pow, hΩ_card]
      _ ≤ (Fintype.card Ω : ℝ) * (Real.exp (-Real.exp (-(n : ℝ)))) ^ t :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1sub_nn h1sub_exp t) (by positivity)
      _ = (Fintype.card Ω : ℝ) * Real.exp (-(t : ℝ) * Real.exp (-(n : ℝ))) := by
          rw [← Real.exp_nat_mul]; congr 2; ring
      _ ≤ (Fintype.card Ω : ℝ) * Real.exp (-(n : ℝ) ^ 2) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          have ht_ge : Real.exp n * (n : ℝ) ^ 2 ≤ (t : ℝ) := Nat.le_ceil _
          have hmul : (n : ℝ) ^ 2 ≤ (t : ℝ) * Real.exp (-(n : ℝ)) := by
            have := mul_le_mul_of_nonneg_right ht_ge (Real.exp_pos (-(n : ℝ))).le
            rwa [mul_assoc, mul_comm ((n : ℝ) ^ 2), ← mul_assoc, ← Real.exp_add,
              add_neg_cancel, Real.exp_zero, one_mul] at this
          linarith
  have hunion_lt : ((validG.biUnion bad).card : ℝ) < (Fintype.card Ω : ℝ) := by
    have hΩ_pos : (0 : ℝ) < Fintype.card Ω := by
      have : Nonempty Ω := ⟨fun _ _ => ⟨0, Nat.zero_lt_succ Δ⟩⟩
      exact Nat.cast_pos.mpr Fintype.card_pos
    have hvalid_card : (validG.card : ℝ) ≤ (2 : ℝ) ^ (n ^ 2) := by
      have hle : validG.card ≤ Fintype.card (SimpleGraph (Fin n)) := card_le_univ validG
      have h2 := card_simpleGraph_le n
      rw [Nat.card_eq_fintype_card] at h2
      exact_mod_cast hle.trans h2
    have h2exp : (2 : ℝ) ^ (n ^ 2) * Real.exp (-(n : ℝ) ^ 2) < 1 := by
      have h2lt : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hn2 : 0 < n ^ 2 := pow_pos hn 2
      have hpow : (2 : ℝ) ^ (n ^ 2) < (Real.exp 1) ^ (n ^ 2) :=
        pow_lt_pow_left₀ h2lt zero_le_two hn2.ne'
      rw [← Real.exp_nat_mul, mul_one, Nat.cast_pow] at hpow
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
      exact hpow
    calc ((validG.biUnion bad).card : ℝ)
        ≤ ∑ G ∈ validG, ((bad G).card : ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ _G ∈ validG, (Fintype.card Ω : ℝ) * Real.exp (-(n : ℝ) ^ 2) :=
          sum_le_sum hbad_bound
      _ = (validG.card : ℝ) * ((Fintype.card Ω : ℝ) * Real.exp (-(n : ℝ) ^ 2)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ (n ^ 2) * ((Fintype.card Ω : ℝ) * Real.exp (-(n : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right hvalid_card (by positivity)
      _ = (Fintype.card Ω : ℝ) * ((2 : ℝ) ^ (n ^ 2) * Real.exp (-(n : ℝ) ^ 2)) := by ring
      _ < (Fintype.card Ω : ℝ) * 1 := mul_lt_mul_of_pos_left h2exp hΩ_pos
      _ = (Fintype.card Ω : ℝ) := mul_one _
  have hlt_nat : (validG.biUnion bad).card < Fintype.card Ω := by exact_mod_cast hunion_lt
  have hne_univ : validG.biUnion bad ≠ univ := fun h => by
    rw [h, card_univ] at hlt_nat
    exact lt_irrefl _ hlt_nat
  obtain ⟨f, hf⟩ : ∃ f : Ω, f ∉ validG.biUnion bad := by
    by_contra! hall
    exact hne_univ (eq_univ_iff_forall.mpr hall)
  refine ⟨univ.image f, ?_, fun G hdeg => ?_⟩
  · calc (univ.image f).card ≤ (univ : Finset (Fin t)).card := card_image_le
      _ = t := by simp
      _ ≤ 2 ^ (4 * n) := ht_le
  · have hnotbad : f ∉ bad G := fun hmem =>
      hf (mem_biUnion.mpr ⟨G, mem_filter.mpr ⟨mem_univ G, hdeg⟩, hmem⟩)
    have hex : ∃ i : Fin t, IsProperColoring G (f i) := by
      by_contra! hno
      exact hnotbad (mem_filter.mpr ⟨mem_univ f, hno⟩)
    obtain ⟨i, hi⟩ := hex
    exact ⟨f i, mem_image.mpr ⟨i, mem_univ i, rfl⟩, hi⟩

/-- **Theorem 3.1 (`thm:non-det`, `main.tex:787-791`)**: there exists a non-deterministic
communication protocol of cost `4 * n` bits (`O(n)`) solving $(\Delta + 1)$-coloring for all
$n$-vertex graphs of maximum degree at most $\Delta$ (even with overlapping edge sets). -/
theorem thm_non_det (n Δ : ℕ) :
    ∃ P : NondetProtocol (4 * n) (SimpleGraph (Fin n)) (SimpleGraph (Fin n))
      (Fin n → Fin (Δ + 1)),
      P.Solves (ValidGraphOverlap Δ) (ColoringRelOverlap n Δ) := by
  classical
  obtain ⟨C, hCcard, hCcov⟩ := exists_universal_coloring_family n Δ
  have hCne : C.Nonempty := by
    obtain ⟨c, hc, _⟩ := hCcov ⊥ fun v => by
      rw [vertexDegree_eq_degree, SimpleGraph.degree, SimpleGraph.neighborFinset_bot, card_empty]
      exact Nat.zero_le Δ
    exact ⟨c, hc⟩
  have hle : Fintype.card C ≤ Fintype.card (BitString (4 * n)) := by
    rw [Fintype.card_coe, BitString.card]
    exact hCcard
  obtain ⟨e⟩ : Nonempty (C ↪ BitString (4 * n)) := Function.Embedding.nonempty_of_card_le hle
  obtain ⟨c0, hc0⟩ := hCne
  have : Nonempty C := ⟨⟨c0, hc0⟩⟩
  let decode : BitString (4 * n) → (Fin n → Fin (Δ + 1)) :=
    fun w => (Function.invFun (fun c : C => e c) w).1
  have hdecode_eq (c : C) : decode (e c) = c.1 := by
    dsimp only [decode]
    rw [Function.leftInverse_invFun e.injective c]
  refine ⟨⟨decode,
    fun G_A w => decide (IsProperColoring G_A (decode w)),
    fun G_B w => decide (IsProperColoring G_B (decode w))⟩,
    NondetProtocol.Solves.mk ?_ ?_⟩
  · intro G_A G_B hvalid
    obtain ⟨c, hcC, hcprop⟩ := hCcov (G_A ⊔ G_B) fun v => hvalid.degree_le v
    refine ⟨e ⟨c, hcC⟩, ?_, ?_⟩
    · simp only [decide_eq_true_eq, hdecode_eq ⟨c, hcC⟩]
      exact hcprop.of_le le_sup_left
    · simp only [decide_eq_true_eq, hdecode_eq ⟨c, hcC⟩]
      exact hcprop.of_le le_sup_right
  · intro G_A G_B w _ hA hB
    refine ColoringRelOverlap.mk fun _ => ?_
    have hpropA : IsProperColoring G_A (decode w) := decide_eq_true_eq.mp hA
    have hpropB : IsProperColoring G_B (decode w) := decide_eq_true_eq.mp hB
    exact hpropA.sup hpropB

/-- Specialization of Theorem 3.1 to edge-partitioned inputs `ValidGraphPartition`. -/
theorem thm_non_det_partition (n Δ : ℕ) :
    ∃ P : NondetProtocol (4 * n) (SimpleGraph (Fin n)) (SimpleGraph (Fin n))
      (Fin n → Fin (Δ + 1)),
      P.Solves (ValidGraphPartition Δ) (ColoringRel n Δ) := by
  obtain ⟨P, hP⟩ := thm_non_det n Δ
  exact ⟨P, NondetProtocol.Solves.mk
    (fun _ _ h => hP.complete h.toOverlap)
    (fun _ _ _ h hA hB => (hP.sound h.toOverlap hA hB).toColoringRel)⟩

end Papers.arxiv_2404_19081
