module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihan Chen, Jialin He, Allan Lo, Cong Luo,
   Jie Ma, Yi Zhao, "Complete tripartite subgraphs of balanced tripartite graphs with large
   minimum degree", arXiv:2411.19773, https://arxiv.org/abs/2411.19773. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2411_19773.Defs

import Papers.arxiv_2411_19773.HeavyNeighborhoods
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Blow-Up $C_6$ Structure Lemma in Balanced Tripartite Graphs

Formalizes Appendix A's directed-path neighborhood claim and the $C_6$
blow-up structure lemma from Chen, He, Lo, Luo, Ma, and Zhao
for balanced tripartite graphs $G = G_3(n)$ with $\delta(G) \ge n$,
$\delta^+(G) \ge 2\varepsilon n$, and $T_G(uv) \le (\varepsilon / 30)^2 n$, in Lean with standard
axioms.

## Main declarations

- `exists_directedPath12`: length-12 directed path from a minimum-out-degree vertex and its chain.
- `c6PathNeighborhoods_claim`: properties (i)–(vii) for $A_0, \dots, A_{12}$.
- `exists_c6BlowupPartition`: quantitative $C_6$ blow-up partition for `⌈1 / (2 * ε)⌉₊ ≤ n`.
- `c6BlowupPartition_sdiff_le`: explicit set-difference degree bound form of (c).
- `eventually_c6BlowupPartition`: asymptotic wrapper matching the published lemma statement.
- `blowupStructure_nonvacuity`: 6-vertex $C_6$ witness at `n = 2`, `ε = 1 / 4` (`G.CliqueFree 3`).

## Source correspondence & formalization notes

Corresponds to `revised_mindegree_triangles.tex`: Section 2 and
Appendix A. Formalization notes: none (in
the prose proof of Claim (vii), $|A_i| / |A_{i+1}|$ refers to $|A_i| / |A_{i+5}|$ from the
preceding display; the formal proof proves $|A_i| / |A_{i+5}| < 7 / 6$ directly).
-/

public section

namespace Papers.arxiv_2411_19773

open SimpleGraph Finset

/-! ### 1. Parameter Bounds and Directed Path Neighborhood Chain -/

section DirectedPathNeighborhoods

private theorem zmod3_sub_one_eq (j₀ : ZMod 3) (k : ℕ) :
    j₀ + ((k + 2 : ℕ) : ZMod 3) = j₀ + (k : ZMod 3) - 1 := by
  push_cast; rw [← add_assoc, show (2 : ZMod 3) = -1 from by decide]; ring

private theorem zmod3_add_five_eq (j₀ : ZMod 3) (k : ℕ) :
    j₀ + ((k + 5 : ℕ) : ZMod 3) = j₀ + (k : ZMod 3) - 1 := by
  push_cast; rw [← add_assoc, show (5 : ZMod 3) = -1 from by decide]; ring

private theorem zmod3_add_five_add_one (j₀ : ZMod 3) (k : ℕ) :
    j₀ + ((k + 5 : ℕ) : ZMod 3) + 1 = j₀ + (k : ZMod 3) := by
  rw [zmod3_add_five_eq, sub_add_cancel]

private theorem mul_alpha_le_sqrt {k α n : ℝ} (c d : ℝ) (hk : 0 < k) (hα : 0 ≤ α) (hn : 0 ≤ n)
    (hsqrt : Real.sqrt α ≤ 1 / k) (hc : 0 ≤ c) (hcd : c ≤ k * d) :
    c * α * n ≤ d * Real.sqrt α * n := by
  have h1 : α ≤ (1 / k) * Real.sqrt α := by
    calc α = Real.sqrt α * Real.sqrt α := (Real.mul_self_sqrt hα).symm
      _ ≤ (1 / k) * Real.sqrt α := mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg α)
  have h2 : c * α ≤ (k * d) * ((1 / k) * Real.sqrt α) := mul_le_mul hcd h1 hα (hc.trans hcd)
  calc c * α * n ≤ (k * d) * ((1 / k) * Real.sqrt α) * n := mul_le_mul_of_nonneg_right h2 hn
    _ = d * Real.sqrt α * n := by field_simp

private theorem card_sdiff_union_add {V : Type*} [DecidableEq V] {Q X Y : Finset V}
    (hX : X ⊆ Q) (hY : Y ⊆ Q) : #(Q \ (X ∪ Y)) + #X + #Y = #Q + #(X ∩ Y) := by
  have := Finset.card_sdiff_add_card_eq_card (Finset.union_subset hX hY)
  have := Finset.card_union_add_card_inter X Y; omega

private theorem card_add_card_le_of_union_inter {V : Type*} [DecidableEq V]
    {X Y U I : Finset V} (hU : X ∪ Y ⊆ U) (hI : X ∩ Y ⊆ I) : #X + #Y ≤ #U + #I := by
  have := Finset.card_union_add_card_inter X Y
  have := Finset.card_le_card hU; have := Finset.card_le_card hI; omega

private theorem real_sub_degreeIn_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} {S : Finset V} {r : ℝ}
    (h : (#(S \ G.neighborFinset v) : ℝ) ≤ r) : (#S : ℝ) - r ≤ (degreeIn G v S : ℝ) := by
  have hcast : (#(S \ G.neighborFinset v) : ℝ) = (#S : ℝ) - (degreeIn G v S : ℝ) := by
    rw [card_sdiff_neighborFinset_eq_sub_degreeIn, Nat.cast_sub (degreeIn_le_card G v S)]
  linarith

private theorem minOutDegree_eq_div_bounds {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : ZMod 3 → Finset V} {n : ℕ} {ε : ℝ}
    (hε : 0 < ε) (hn : Nat.ceil (1 / (2 * ε)) ≤ n) (hP : IsBalancedTripartiteWith G P n)
    (hminOut : 2 * ε * (n : ℝ) ≤ (minOutDegree G P : ℝ)) :
    1 ≤ n ∧ 1 ≤ minOutDegree G P ∧ ε ≤ 1 / 2 ∧
      let β : ℝ := (minOutDegree G P : ℝ) / (n : ℝ); let α : ℝ := (ε / 30) ^ 2
      0 < α ∧ 2 * ε ≤ β ∧ β ≤ 1 ∧ Real.sqrt α = ε / 30 ∧
        Real.sqrt α ≤ 1 / 60 ∧ 30 * Real.sqrt α ≤ β ∧ (minOutDegree G P : ℝ) = β * (n : ℝ) := by
  have hn1 : 1 ≤ n := (Nat.one_le_ceil_iff.mpr (by positivity)).trans hn
  have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have h1_le_2εn : 1 ≤ 2 * ε * (n : ℝ) := by
    calc (1 : ℝ) = 2 * ε * (1 / (2 * ε)) := by field_simp
      _ ≤ 2 * ε * (n : ℝ) := by gcongr; exact Nat.ceil_le.mp hn
  have hminOut_pos : 1 ≤ minOutDegree G P := by exact_mod_cast h1_le_2εn.trans hminOut
  obtain ⟨v⟩ := hP.nonempty_verts hn1
  have hminOut_le_n : (minOutDegree G P : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (minOutDegree_le_outDegree G P v).trans
      (outDegree_le_of_isBalancedTripartiteWith hP v)
  have h2ε_le_1 : 2 * ε ≤ 1 :=
    le_of_mul_le_mul_right (by linarith : (2 * ε) * (n : ℝ) ≤ 1 * (n : ℝ)) hnr_pos
  have hsqrt : Real.sqrt ((ε / 30) ^ 2) = ε / 30 := Real.sqrt_sq (by positivity)
  exact ⟨hn1, hminOut_pos, by linarith, by positivity, (le_div_iff₀ hnr_pos).mpr hminOut,
    (div_le_one hnr_pos).mpr hminOut_le_n, hsqrt, by linarith,
    by rw [hsqrt, le_div_iff₀ hnr_pos]; linarith, (div_mul_cancel₀ _ hnr_pos.ne').symm⟩

private theorem inDegree_sub_le_inDegree_of_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : ZMod 3 → Finset V} {n : ℕ} {α : ℝ}
    (hP : IsBalancedTripartiteWith G P n) (hminDeg : n ≤ G.minDegree)
    (htri : ∀ ⦃u v : V⦄, G.Adj u v → (edgeTriangleCount G u v : ℝ) ≤ α * (n : ℝ))
    {j : ZMod 3} {v w : V} (hv : v ∈ P j) (hw : w ∈ outNeighbors G P v) :
    (inDegree G P v : ℝ) - α * (n : ℝ) ≤ (inDegree G P w : ℝ) := by
  have hmem := (mem_outNeighbors_of_mem hP.1 hv).mp hw
  have htri_nat := hP.add_sub_le_edgeTriangleCount_of_mem_add_one hv hmem.2 hmem.1
  have hdeg_w : n ≤ outDegree G P w + inDegree G P w := by
    rw [outDegree_add_inDegree_eq_degree hP.1 w]; exact hminDeg.trans (G.minDegree_le_degree w)
  have hreal : (inDegree G P v : ℝ) ≤ (inDegree G P w : ℝ) + (edgeTriangleCount G v w : ℝ) := by
    exact_mod_cast (by omega : inDegree G P v ≤ inDegree G P w + edgeTriangleCount G v w)
  linarith [htri hmem.1]

/-- Extracts a length-12 directed path `a 0, ..., a 12` starting at a vertex `a 0` of minimum
out-degree `minOutDegree G P` together with out-neighborhood sets `A 0 = {a 0}` and
`A (i + 1) = outNeighbors G P (a i)` satisfying `A i ⊆ P (j₀ + (i : ZMod 3))`. -/
theorem exists_directedPath12 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : ZMod 3 → Finset V} {n : ℕ}
    (hP : IsBalancedTripartiteWith G P n) (hn : 1 ≤ n) (hpos : 1 ≤ minOutDegree G P) :
    ∃ (j₀ : ZMod 3) (a : ℕ → V) (A : ℕ → Finset V),
      a 0 ∈ P j₀ ∧ outDegree G P (a 0) = minOutDegree G P ∧ A 0 = {a 0} ∧
      (∀ i ≤ 11, A (i + 1) = outNeighbors G P (a i) ∧ a (i + 1) ∈ A (i + 1)) ∧
      (∀ i ≤ 12, A i ⊆ P (j₀ + (i : ZMod 3))) := by
  have : Nonempty V := hP.nonempty_verts hn
  obtain ⟨v₀, hv₀_deg⟩ := exists_outDegree_eq_minOutDegree G P
  obtain ⟨j₀, hv₀_mem⟩ := hP.1.exists_mem v₀
  have hne_out : ∀ u : V, (outNeighbors G P u).Nonempty := fun u ↦
    Finset.card_pos.mp (hpos.trans (minOutDegree_le_outDegree G P u))
  let step : V → V := fun u ↦ Classical.choose (hne_out u)
  have hstep : ∀ u : V, step u ∈ outNeighbors G P u := fun u ↦ Classical.choose_spec (hne_out u)
  let a : ℕ → V := Nat.rec v₀ (fun _ prev ↦ step prev)
  let A : ℕ → Finset V := fun i ↦ match i with | 0 => {v₀} | k + 1 => outNeighbors G P (a k)
  have hchain : ∀ i : ℕ, A i ⊆ P (j₀ + (i : ZMod 3)) ∧ a i ∈ A i := fun i ↦ by
    induction i with
    | zero => exact ⟨fun x hx ↦ by rw [Finset.mem_singleton.mp hx]; simpa using hv₀_mem,
        Finset.mem_singleton_self v₀⟩
    | succ k ih => exact ⟨fun w hw ↦ by simpa [Nat.cast_succ, add_assoc] using
        ((mem_outNeighbors_of_mem hP.1 (ih.1 ih.2)).mp hw).2, hstep (a k)⟩
  exact ⟨j₀, a, A, hv₀_mem, hv₀_deg, rfl, fun i _ ↦ ⟨rfl, hstep (a i)⟩, fun i _ ↦ (hchain i).1⟩

/-- Neighborhood properties (i)–(vii) for the length-12 directed path out-neighborhood chain
`A 0, ..., A 12` (`\label{Claim:A_i}` in Appendix A). -/
theorem c6PathNeighborhoods_claim {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : ZMod 3 → Finset V} {n : ℕ} {α β : ℝ}
    (hP : IsBalancedTripartiteWith G P n) (hn : 1 ≤ n)
    (hα : 0 < α) (hβ₀ : 30 * Real.sqrt α ≤ β) (hβ₁ : β ≤ 1) (hminDeg : n ≤ G.minDegree)
    (hminOut : β * (n : ℝ) ≤ (minOutDegree G P : ℝ))
    (htri : ∀ ⦃u v : V⦄, G.Adj u v → (edgeTriangleCount G u v : ℝ) ≤ α * (n : ℝ))
    {j₀ : ZMod 3} {a : ℕ → V} {A : ℕ → Finset V}
    (ha₀ : a 0 ∈ P j₀) (ha₀_deg : (outDegree G P (a 0) : ℝ) = β * (n : ℝ))
    (hA₀ : A 0 = {a 0})
    (hA_step : ∀ i ≤ 11, A (i + 1) = outNeighbors G P (a i) ∧ a (i + 1) ∈ A (i + 1)) :
    (∀ i ≤ 12, A i ⊆ P (j₀ + (i : ZMod 3))) ∧
    (∀ i, 1 ≤ i → i ≤ 12 → β * (n : ℝ) ≤ (#(A i) : ℝ)) ∧
    (∀ i ≤ 12, ∀ v ∈ A i, (1 - β - (i : ℝ) * α) * (n : ℝ) ≤ (inDegree G P v : ℝ)) ∧
    ((∀ i ≤ 11, ∀ v ∈ A i,
        (#(A (i + 1)) : ℝ) - (i + 1 : ℝ) * α * (n : ℝ) ≤ (degreeIn G v (A (i + 1)) : ℝ) ∧
        (β - (i + 1 : ℝ) * α) * (n : ℝ) ≤ (degreeIn G v (A (i + 1)) : ℝ) ∧
        (outDegree G P v : ℝ) ≤ (β + (i : ℝ) * α) * (n : ℝ)) ∧
      (∀ i, 1 ≤ i → i ≤ 12 → (#(A i) : ℝ) ≤ (β + ((i - 1 : ℕ) : ℝ) * α) * (n : ℝ))) ∧
    (∀ i ≤ 10, ∀ v ∈ A i, (degreeIn G v (A (i + 2)) : ℝ) ≤ (i + 3 : ℝ) * α * (n : ℝ)) ∧
    (∀ i ≤ 9, (#(A i ∩ A (i + 3)) : ℝ) ≤ 5 * Real.sqrt α * (n : ℝ)) ∧
    (∀ i ≤ 10, ∀ v ∈ A i,
      (#(P (j₀ + (i : ZMod 3) - 1) \ (A (i + 2) ∪ inNeighbors G P v)) : ℝ) ≤
        (2 * (i : ℝ) + 3) * α * (n : ℝ)) ∧
    (∀ i, 1 ≤ i → i ≤ 6 →
      (#(A i) : ℝ) - 8 * Real.sqrt α * (n : ℝ) ≤ (#(A i ∩ A (i + 6)) : ℝ) ∧
      (β - 8 * Real.sqrt α) * (n : ℝ) ≤ (#(A i ∩ A (i + 6)) : ℝ)) := by
  have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  have hsqrt_sq : Real.sqrt α * Real.sqrt α = α := Real.mul_self_sqrt hα.le
  have hsqrt_le : Real.sqrt α ≤ 1 / 30 := by linarith
  have hα_30 : ∀ (c d : ℝ), 0 ≤ c → c ≤ 30 * d →
      c * α * (n : ℝ) ≤ d * Real.sqrt α * (n : ℝ) := fun c d hc hcd ↦
    mul_alpha_le_sqrt c d (by norm_num) hα.le hnr_pos.le hsqrt_le hc hcd
  have ha_mem : ∀ i ≤ 12, a i ∈ A i := fun i hi ↦ by
    cases i with
    | zero => rw [hA₀]; exact Finset.mem_singleton_self _
    | succ k => exact (hA_step k (by omega)).2
  have h0 : ∀ i ≤ 12, A i ⊆ P (j₀ + (i : ZMod 3)) := fun i hi ↦ by
    induction i with
    | zero => rw [hA₀]; exact fun x hx ↦ by rw [Finset.mem_singleton.mp hx]; simpa using ha₀
    | succ k ih =>
      have hak := ih (by omega) (ha_mem k (by omega))
      rw [(hA_step k (by omega)).1]
      exact fun w hw ↦ by
        simpa [Nat.cast_succ, add_assoc] using ((mem_outNeighbors_of_mem hP.1 hak).mp hw).2
  have h1 : ∀ i, 1 ≤ i → i ≤ 12 → β * (n : ℝ) ≤ (#(A i) : ℝ) := fun i hi1 hi12 ↦ by
    cases i with | zero => omega | succ k =>
      rw [(hA_step k (by omega)).1]
      exact hminOut.trans (Nat.cast_le.mpr (minOutDegree_le_outDegree G P (a k)))
  have h2 : ∀ i ≤ 12, ∀ v ∈ A i, (1 - β - (i : ℝ) * α) * (n : ℝ) ≤ (inDegree G P v : ℝ) := by
    intro i hi; induction i with
    | zero =>
      intro v hv; rw [hA₀, Finset.mem_singleton] at hv; subst hv
      have hdeg0 : (n : ℝ) ≤ (outDegree G P (a 0) : ℝ) + (inDegree G P (a 0) : ℝ) := by
        exact_mod_cast outDegree_add_inDegree_eq_degree hP.1 (a 0) ▸
          hminDeg.trans (G.minDegree_le_degree (a 0))
      simp only [Nat.cast_zero, zero_mul, sub_zero]; linarith
    | succ k ih =>
      intro v hv; have hak := h0 k (by omega) (ha_mem k (by omega))
      rw [(hA_step k (by omega)).1] at hv
      have := inDegree_sub_le_inDegree_of_adj hP hminDeg htri hak hv
      have := ih (by omega) (a k) (ha_mem k (by omega)); push_cast; linarith
  have h3_out : ∀ i ≤ 11, ∀ v ∈ A i, (outDegree G P v : ℝ) ≤ (β + (i : ℝ) * α) * (n : ℝ) := by
    intro i hi v hv; cases i with
    | zero => rw [hA₀, Finset.mem_singleton] at hv; subst hv; simp [ha₀_deg]
    | succ k =>
      have hak_A := ha_mem k (by omega); have hak := h0 k (by omega) hak_A
      rw [(hA_step k (by omega)).1] at hv
      have hmem := (mem_outNeighbors_of_mem hP.1 hak).mp hv
      let Q : Finset V := P (j₀ + (k : ZMod 3) - 1)
      have hv_Q : outNeighbors G P v ⊆ Q := by
        rw [outNeighbors_of_mem hP.1 hmem.2, add_assoc,
          show (1 : ZMod 3) + 1 = -1 from by decide, ← sub_eq_add_neg]
        exact Finset.inter_subset_right
      have hin_Q : inNeighbors G P (a k) ⊆ Q := by
        rw [inNeighbors_of_mem hP.1 hak]; exact Finset.inter_subset_right
      have hsub : outNeighbors G P v ⊆
          (inNeighbors G P (a k) ∩ outNeighbors G P v) ∪ (Q \ inNeighbors G P (a k)) :=
        fun u hu ↦ by
          by_cases hu_in : u ∈ inNeighbors G P (a k)
          exacts [Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hu_in, hu⟩),
            Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hv_Q hu, hu_in⟩)]
      have htri_eq :=
        (hP.1.edgeTriangleCount_eq_card_inNeighbors_inter_outNeighbors hak hmem.2 hmem.1).symm
      have hs := Finset.card_sdiff_add_card_eq_card hin_Q
      have hu : outDegree G P v + inDegree G P (a k) ≤ edgeTriangleCount G (a k) v + n := by
        rw [← inDegree_def, hP.2 _] at hs; rw [outDegree_def, ← htri_eq]
        have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _); omega
      have hreal : (outDegree G P v : ℝ) + (inDegree G P (a k) : ℝ) ≤
          (edgeTriangleCount G (a k) v : ℝ) + (n : ℝ) := by exact_mod_cast hu
      have := htri hmem.1; have := h2 k (by omega) (a k) hak_A; push_cast; linarith
  have h3_card :
      ∀ i, 1 ≤ i → i ≤ 12 → (#(A i) : ℝ) ≤ (β + ((i - 1 : ℕ) : ℝ) * α) * (n : ℝ) := by
    intro i hi1 hi12; cases i with | zero => omega | succ k =>
      rw [(hA_step k (by omega)).1, ← outDegree_def]
      simpa using h3_out k (by omega) (a k) (ha_mem k (by omega))
  have h3_deg : ∀ i ≤ 11, ∀ v ∈ A i,
      (#(A (i + 1)) : ℝ) - (i + 1 : ℝ) * α * (n : ℝ) ≤ (degreeIn G v (A (i + 1)) : ℝ) ∧
      (β - (i + 1 : ℝ) * α) * (n : ℝ) ≤ (degreeIn G v (A (i + 1)) : ℝ) := by
    intro i hi v hv
    have hlow : (#(A (i + 1)) : ℝ) - (i + 1 : ℝ) * α * (n : ℝ) ≤
        (degreeIn G v (A (i + 1)) : ℝ) := by
      cases i with
      | zero =>
        rw [hA₀, Finset.mem_singleton] at hv; subst hv; rw [(hA_step 0 (by omega)).1]
        have hdeg_eq : degreeIn G (a 0) (outNeighbors G P (a 0)) = #(outNeighbors G P (a 0)) := by
          rw [degreeIn_def, Finset.inter_eq_right.mpr
            (by rw [outNeighbors_of_mem hP.1 ha₀]; exact Finset.inter_subset_left)]
        rw [hdeg_eq]; simp only [Nat.cast_zero]; linarith [show 0 ≤ α * (n : ℝ) by positivity]
      | succ k =>
        have hak_A := ha_mem k (by omega); have hak := h0 k (by omega) hak_A
        rw [(hA_step k (by omega)).1] at hv
        have hmem := (mem_outNeighbors_of_mem hP.1 hak).mp hv
        have hak1_mem := ha_mem (k + 1) (by omega); rw [(hA_step k (by omega)).1] at hak1_mem
        have hmem1 := (mem_outNeighbors_of_mem hP.1 hak).mp hak1_mem
        let Q : Finset V := P (j₀ + ((k + 2 : ℕ) : ZMod 3))
        have hin_sub_Q : inNeighbors G P (a k) ⊆ Q := by
          rw [inNeighbors_of_mem hP.1 hak, ← zmod3_sub_one_eq]; exact Finset.inter_subset_right
        have hout_sub_Q : outNeighbors G P v ⊆ Q := by
          rw [outNeighbors_of_mem hP.1 hmem.2,
            show j₀ + (k : ZMod 3) + 1 + 1 = j₀ + ((k + 2 : ℕ) : ZMod 3) from by push_cast; ring]
          exact Finset.inter_subset_right
        have hsdiff_sub : A (k + 2) \ G.neighborFinset v ⊆
            (A (k + 2) ∩ inNeighbors G P (a k)) ∪
              (Q \ (inNeighbors G P (a k) ∪ outNeighbors G P v)) := fun u hu ↦ by
          rw [Finset.mem_sdiff] at hu
          by_cases hu_in : u ∈ inNeighbors G P (a k)
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hu.1, hu_in⟩)
          · refine Finset.mem_union_right _
              (Finset.mem_sdiff.mpr ⟨h0 (k + 2) (by omega) hu.1, fun hU ↦ ?_⟩)
            rcases Finset.mem_union.mp hU with h1' | h2'
            · exact hu_in h1'
            · rw [outNeighbors_of_mem hP.1 hmem.2] at h2'; exact hu.2 (Finset.mem_inter.mp h2').1
        have htri_ak1 :
            #(A (k + 2) ∩ inNeighbors G P (a k)) = edgeTriangleCount G (a k) (a (k + 1)) := by
          rw [Finset.inter_comm, (hA_step (k + 1) (by omega)).1]
          exact (hP.1.edgeTriangleCount_eq_card_inNeighbors_inter_outNeighbors hak hmem1.2
            hmem1.1).symm
        have htri_akv :=
          (hP.1.edgeTriangleCount_eq_card_inNeighbors_inter_outNeighbors hak hmem.2 hmem.1).symm
        have hQ_card := card_sdiff_union_add hin_sub_Q hout_sub_Q
        rw [hP.2, htri_akv, ← inDegree_def, ← outDegree_def] at hQ_card
        have hcard_sdiff := (Finset.card_le_card hsdiff_sub).trans (Finset.card_union_le _ _)
        rw [card_sdiff_neighborFinset_eq_sub_degreeIn, htri_ak1] at hcard_sdiff
        have hdeg_le := degreeIn_le_card G v (A (k + 2))
        have hreal : (#(A (k + 2)) : ℝ) + (inDegree G P (a k) : ℝ) + (outDegree G P v : ℝ) ≤
            (degreeIn G v (A (k + 2)) : ℝ) + (edgeTriangleCount G (a k) (a (k + 1)) : ℝ) +
              (n : ℝ) + (edgeTriangleCount G (a k) v : ℝ) := by exact_mod_cast (by omega :
            #(A (k + 2)) + inDegree G P (a k) + outDegree G P v ≤ degreeIn G v (A (k + 2)) +
              edgeTriangleCount G (a k) (a (k + 1)) + n + edgeTriangleCount G (a k) v)
        have := hminOut.trans (Nat.cast_le.mpr (minOutDegree_le_outDegree G P v))
        have := htri hmem1.1; have := htri hmem.1; have := h2 k (by omega) (a k) hak_A
        push_cast; linarith
    exact ⟨hlow, by linarith [h1 (i + 1) (by omega) (by omega)]⟩
  have h4 : ∀ i ≤ 10, ∀ v ∈ A i, (degreeIn G v (A (i + 2)) : ℝ) ≤ (i + 3 : ℝ) * α * (n : ℝ) := by
    intro i hi v hv; have hv_deg := (h3_deg i (by omega) v hv).2
    have hpos_deg : (0 : ℝ) < (degreeIn G v (A (i + 1)) : ℝ) := by
      have hα_lt := hα_30 (i + 1 : ℝ) 1 (by positivity)
        (by linarith [show (i : ℝ) ≤ 10 from by exact_mod_cast hi])
      have := mul_le_mul_of_nonneg_right hβ₀ hnr_pos.le; have := mul_pos hsqrt_pos hnr_pos
      linarith
    obtain ⟨w, hw⟩ := Finset.card_pos.mp
      (by rw [← degreeIn_def G v (A (i + 1))]; exact_mod_cast hpos_deg)
    rw [Finset.mem_inter, G.mem_neighborFinset] at hw
    have hvP := h0 i (by omega) hv
    have hwP : w ∈ P (j₀ + (i : ZMod 3) + 1) := by
      simpa [Nat.cast_succ, add_assoc] using h0 (i + 1) (by omega) hw.2
    have hsub_v : G.neighborFinset v ∩ A (i + 2) ⊆ inNeighbors G P v := fun z hz ↦ by
      rw [Finset.mem_inter, G.mem_neighborFinset] at hz
      rw [mem_inNeighbors_of_mem hP.1 hvP]
      exact ⟨hz.1, (zmod3_sub_one_eq j₀ i ▸ h0 (i + 2) (by omega)) hz.2⟩
    have hsub_w : G.neighborFinset w ∩ A (i + 2) ⊆ outNeighbors G P w := fun z hz ↦ by
      rw [Finset.mem_inter, G.mem_neighborFinset] at hz
      rw [mem_outNeighbors_of_mem hP.1 hwP]
      exact ⟨hz.1, by simpa [Nat.cast_succ, add_assoc] using h0 (i + 2) (by omega) hz.2⟩
    have hnat := card_add_card_le_of_union_inter
      (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
      (Finset.inter_subset_inter hsub_v hsub_w)
    rw [← degreeIn_def, ← degreeIn_def,
      ← hP.1.edgeTriangleCount_eq_card_inNeighbors_inter_outNeighbors hvP hwP hw.1] at hnat
    have hreal : (degreeIn G v (A (i + 2)) : ℝ) + (degreeIn G w (A (i + 2)) : ℝ) ≤
        (#(A (i + 2)) : ℝ) + (edgeTriangleCount G v w : ℝ) := by exact_mod_cast hnat
    have hw_deg := (h3_deg (i + 1) (by omega) w hw.2).1; have := htri hw.1
    push_cast at hw_deg ⊢; linarith
  have h5 : ∀ i ≤ 9, (#(A i ∩ A (i + 3)) : ℝ) ≤ 5 * Real.sqrt α * (n : ℝ) := by
    intro i hi
    have hdeg_B : ∀ v ∈ A (i + 2),
        (1 - Real.sqrt α) * (#(A (i + 3)) : ℝ) ≤ (degreeIn G v (A (i + 3)) : ℝ) := fun v hv ↦ by
      have hv_deg := (h3_deg (i + 2) (by omega) v hv).1
      have hA3_ge : 30 * Real.sqrt α * (n : ℝ) ≤ (#(A (i + 3)) : ℝ) := by
        have := h1 (i + 3) (by omega) (by omega)
        have := mul_le_mul_of_nonneg_right hβ₀ hnr_pos.le; linarith
      have hi3 : ((i + 2 : ℕ) + 1 : ℝ) ≤ 30 := by
        push_cast; exact_mod_cast (by omega : i + 3 ≤ 30)
      have h12 : ((i + 2 : ℕ) + 1 : ℝ) * α * (n : ℝ) ≤ 30 * α * (n : ℝ) := by gcongr
      have h30_le : 30 * α * (n : ℝ) ≤ Real.sqrt α * (#(A (i + 3)) : ℝ) := by
        calc 30 * α * (n : ℝ) = 30 * (Real.sqrt α * Real.sqrt α) * (n : ℝ) := by rw [hsqrt_sq]
          _ = Real.sqrt α * (30 * Real.sqrt α * (n : ℝ)) := by ring
          _ ≤ Real.sqrt α * (#(A (i + 3)) : ℝ) := by gcongr
      linarith
    obtain ⟨B', hB'_sub, hB'_card, -, hB'_deg⟩ :=
      exists_subset_degreeIn_ge_of_forall_degreeIn_ge G (A (i + 2)) (A (i + 3))
        hsqrt_pos.le (by linarith) hdeg_B
    have hdisj : Disjoint (A i) B' := Finset.disjoint_left.mpr fun w hwi hwB ↦ by
      have := h4 i (by omega) w hwi; have := hB'_deg w hwB
      have hA2_ge : 30 * Real.sqrt α * (n : ℝ) ≤ (#(A (i + 2)) : ℝ) := by
        have := h1 (i + 2) (by omega) (by omega)
        have := mul_le_mul_of_nonneg_right hβ₀ hnr_pos.le; linarith
      have := hα_30 (i + 3 : ℝ) (1 / 2) (by positivity)
        (by linarith [show (i : ℝ) ≤ 9 from by exact_mod_cast hi])
      have := mul_pos hsqrt_pos hnr_pos; linarith
    have hinter_sub : A i ∩ A (i + 3) ⊆ A (i + 3) \ B' := fun w hw ↦
      Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hw).2,
        Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hw).1⟩
    have hr_le : (#(A i ∩ A (i + 3)) : ℝ) + (#B' : ℝ) ≤ (#(A (i + 3)) : ℝ) := by
      have := Finset.card_sdiff_add_card_eq_card hB'_sub
      have := Finset.card_le_card hinter_sub
      exact_mod_cast (by omega : #(A i ∩ A (i + 3)) + #B' ≤ #(A (i + 3)))
    have hA3_le_n : (#(A (i + 3)) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Finset.card_le_card (h0 (i + 3) (by omega))).trans_eq (hP.2 _)
    have h5mul : 5 * Real.sqrt α * (#(A (i + 3)) : ℝ) ≤ 5 * Real.sqrt α * (n : ℝ) := by gcongr
    linarith
  have h6 : ∀ i ≤ 10, ∀ v ∈ A i,
      (#(P (j₀ + (i : ZMod 3) - 1) \ (A (i + 2) ∪ inNeighbors G P v)) : ℝ) ≤
        (2 * (i : ℝ) + 3) * α * (n : ℝ) := by
    intro i hi v hv; let Q := P (j₀ + (i : ZMod 3) - 1); have hvP := h0 i (by omega) hv
    have hA2_sub : A (i + 2) ⊆ Q := by
      dsimp only [Q]; rw [← zmod3_sub_one_eq]; exact h0 (i + 2) (by omega)
    have hin_sub : inNeighbors G P v ⊆ Q := by
      rw [inNeighbors_of_mem hP.1 hvP]; exact Finset.inter_subset_right
    have hinter_eq : #(A (i + 2) ∩ inNeighbors G P v) = degreeIn G v (A (i + 2)) := by
      rw [degreeIn_def]; congr 1; ext z
      rw [Finset.mem_inter, Finset.mem_inter, mem_inNeighbors_of_mem hP.1 hvP,
        G.mem_neighborFinset]
      exact ⟨fun ⟨hzA, hzv, _⟩ ↦ ⟨hzv, hzA⟩, fun ⟨hzv, hzA⟩ ↦ ⟨hzA, hzv, hA2_sub hzA⟩⟩
    have hreal : (#(Q \ (A (i + 2) ∪ inNeighbors G P v)) : ℝ) + (#(A (i + 2)) : ℝ) +
        (inDegree G P v : ℝ) = (n : ℝ) + (degreeIn G v (A (i + 2)) : ℝ) := by
      have := card_sdiff_union_add hA2_sub hin_sub
      rw [hP.2, hinter_eq, ← inDegree_def] at this; exact_mod_cast this
    linarith [h1 (i + 2) (by omega) (by omega), h2 i (by omega) v hv, h4 i hi v hv]
  have h7 : ∀ i, 1 ≤ i → i ≤ 6 →
      (#(A i) : ℝ) - 8 * Real.sqrt α * (n : ℝ) ≤ (#(A i ∩ A (i + 6)) : ℝ) ∧
      (β - 8 * Real.sqrt α) * (n : ℝ) ≤ (#(A i ∩ A (i + 6)) : ℝ) := by
    intro i hi1 hi6; have hi_r : (i : ℝ) ≤ 6 := by exact_mod_cast hi6
    have hdeg_in_A5 : ∀ v ∈ A i,
        (#(A (i + 5)) : ℝ) - 6 * Real.sqrt α * (n : ℝ) ≤ (degreeIn G v (A (i + 5)) : ℝ) := by
      intro v hv; have hvP := h0 i (by omega) hv
      have hA5_sub : A (i + 5) ⊆ P (j₀ + (i : ZMod 3) - 1) :=
        zmod3_add_five_eq j₀ i ▸ h0 (i + 5) (by omega)
      have hsdiff_sub : A (i + 5) \ G.neighborFinset v ⊆
          (A (i + 2) ∩ A (i + 5)) ∪
            (P (j₀ + (i : ZMod 3) - 1) \ (A (i + 2) ∪ inNeighbors G P v)) := fun u hu ↦ by
        rw [Finset.mem_sdiff, G.mem_neighborFinset] at hu
        by_cases hu2 : u ∈ A (i + 2)
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hu2, hu.1⟩)
        · refine Finset.mem_union_right _
            (Finset.mem_sdiff.mpr ⟨hA5_sub hu.1, fun hU ↦ ?_⟩)
          rcases Finset.mem_union.mp hU with h1' | h2'
          exacts [hu2 h1', hu.2 ((mem_inNeighbors_of_mem hP.1 hvP).mp h2').1]
      have hcard_sdiff : (#(A (i + 5) \ G.neighborFinset v) : ℝ) ≤
          (#(A (i + 2) ∩ A (i + 5)) : ℝ) +
            (#(P (j₀ + (i : ZMod 3) - 1) \ (A (i + 2) ∪ inNeighbors G P v)) : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsdiff_sub).trans (Finset.card_union_le _ _)
      have h5_i2 : (#(A (i + 2) ∩ A (i + 5)) : ℝ) ≤ 5 * Real.sqrt α * (n : ℝ) := by
        simpa [add_assoc] using h5 (i + 2) (by omega)
      have := h6 i (by omega) v hv
      have := hα_30 (2 * (i : ℝ) + 3) (1 / 2) (by positivity) (by linarith)
      exact real_sub_degreeIn_le (by linarith)
    have hA5_lb := h1 (i + 5) (by omega) (by omega)
    have hA5_ne : (A (i + 5)).Nonempty := Finset.card_pos.mp (by
      exact_mod_cast (by have := mul_le_mul_of_nonneg_right hβ₀ hnr_pos.le
                         have := mul_pos hsqrt_pos hnr_pos; linarith :
        0 < (#(A (i + 5)) : ℝ)))
    have hsum_lower : (#(A i) : ℝ) * ((#(A (i + 5)) : ℝ) - 6 * Real.sqrt α * (n : ℝ)) ≤
        ∑ w ∈ A (i + 5), (degreeIn G w (A i) : ℝ) := by
      have hsum_v := Finset.sum_le_sum hdeg_in_A5; rw [Finset.sum_const, nsmul_eq_mul] at hsum_v
      have hsymm : ∑ v ∈ A i, (degreeIn G v (A (i + 5)) : ℝ) =
          ∑ w ∈ A (i + 5), (degreeIn G w (A i) : ℝ) := by
        exact_mod_cast sum_degreeIn_eq_sum_degreeIn_symm G (A i) (A (i + 5))
      linarith
    have hex_w : ∃ w ∈ A (i + 5),
        (#(A i) : ℝ) - 7 * Real.sqrt α * (n : ℝ) ≤ (degreeIn G w (A i) : ℝ) := by
      by_contra hno; push Not at hno
      have hsum_lt := Finset.sum_lt_sum_of_nonempty hA5_ne hno
      rw [Finset.sum_const, nsmul_eq_mul] at hsum_lt
      have hAi_ub : (#(A i) : ℝ) ≤ (β + 5 * α) * (n : ℝ) := by
        have := h3_card i hi1 (by omega)
        have : ((i - 1 : ℕ) : ℝ) ≤ 5 := by exact_mod_cast (by omega : i - 1 ≤ 5)
        have : ((i - 1 : ℕ) : ℝ) * α * (n : ℝ) ≤ 5 * α * (n : ℝ) := by gcongr
        linarith
      have hα_30n : 30 * α * (n : ℝ) ≤ β * (n : ℝ) := by
        have := hα_30 30 1 (by positivity) (by norm_num)
        have := mul_le_mul_of_nonneg_right hβ₀ hnr_pos.le; linarith
      have hterm := mul_nonneg (mul_nonneg hsqrt_pos.le hnr_pos.le)
        (by linarith : 0 ≤ 7 * (#(A (i + 5)) : ℝ) - 6 * (#(A i) : ℝ))
      linarith
    obtain ⟨w, hw_A5, hw_deg⟩ := hex_w; have hwP := h0 (i + 5) (by omega) hw_A5
    have hsub_i : G.neighborFinset w ∩ A i ⊆ outNeighbors G P w := fun z hz ↦ by
      rw [Finset.mem_inter, G.mem_neighborFinset] at hz
      rw [mem_outNeighbors_of_mem hP.1 hwP, zmod3_add_five_add_one]
      exact ⟨hz.1, h0 i (by omega) hz.2⟩
    have hsub_i6 : G.neighborFinset w ∩ A (i + 6) ⊆ outNeighbors G P w := fun z hz ↦ by
      rw [Finset.mem_inter, G.mem_neighborFinset] at hz
      rw [mem_outNeighbors_of_mem hP.1 hwP, show j₀ + ((i + 5 : ℕ) : ZMod 3) + 1 =
        j₀ + ((i + 6 : ℕ) : ZMod 3) from by push_cast; ring]
      exact ⟨hz.1, h0 (i + 6) (by omega) hz.2⟩
    have hnat_inter := card_add_card_le_of_union_inter (Finset.union_subset hsub_i hsub_i6)
      (Finset.inter_subset_inter Finset.inter_subset_right Finset.inter_subset_right)
    rw [← degreeIn_def, ← degreeIn_def, ← outDegree_def] at hnat_inter
    have hreal_inter : (degreeIn G w (A i) : ℝ) + (degreeIn G w (A (i + 6)) : ℝ) ≤
        (outDegree G P w : ℝ) + (#(A i ∩ A (i + 6)) : ℝ) := by exact_mod_cast hnat_inter
    have hw_i6 := (h3_deg (i + 5) (by omega) w hw_A5).2
    have hw_out := h3_out (i + 5) (by omega) w hw_A5
    push_cast at hw_i6 hw_out
    have := hα_30 (2 * (i : ℝ) + 11) 1 (by positivity) (by linarith)
    exact ⟨by linarith, by linarith [h1 i hi1 (by omega)]⟩
  exact ⟨h0, h1, h2, ⟨fun i hi v hv ↦
    ⟨(h3_deg i hi v hv).1, (h3_deg i hi v hv).2, h3_out i hi v hv⟩, h3_card⟩, h4, h5, h6, h7⟩

end DirectedPathNeighborhoods

/-! ### 2. The $C_6$ Blow-Up Structure Lemma -/

section C6BlowupStructure

private def idx6 (k : ZMod 6) : ℕ := if k.val = 0 then 6 else k.val

private theorem idx6_ge_one (k : ZMod 6) : 1 ≤ idx6 k := by decide +revert
private theorem idx6_le_six (k : ZMod 6) : idx6 k ≤ 6 := by decide +revert
private theorem idx6_cast_zmod3 (k : ZMod 6) : (idx6 k : ZMod 3) = modThreeOfSix k := by
  decide +revert
private theorem modThreeOfSix_sub_natCast_val (k : ZMod 6) (j₀ : ZMod 3) :
    j₀ + modThreeOfSix (k - (j₀.val : ZMod 6)) = modThreeOfSix k := by decide +revert
private theorem idx6_add_three_cases (k : ZMod 6) :
    idx6 (k + 3) = idx6 k + 3 ∨ idx6 k = idx6 (k + 3) + 3 := by decide +revert
private theorem zmod6_eq_add_three_of_modThreeOfSix_eq {k₁ k₂ : ZMod 6} (hne : k₁ ≠ k₂)
    (hm : modThreeOfSix k₁ = modThreeOfSix k₂) : k₂ = k₁ + 3 := by decide +revert
private theorem zmod6_eq_val_or_val_add_three (i : ZMod 6) :
    i = ((modThreeOfSix i).val : ZMod 6) ∨ i = ((modThreeOfSix i).val : ZMod 6) + 3 := by
  decide +revert
private theorem zmod6_add_three_add_three (i : ZMod 6) : i + 3 + 3 = i := by decide +revert
private theorem idx6_add_one_cases (k : ZMod 6) :
    idx6 (k + 1) = idx6 k + 1 ∨ (idx6 k = 6 ∧ idx6 (k + 1) = 1) := by decide +revert
private theorem idx6_add_two_cases (k : ZMod 6) :
    idx6 (k + 2) = idx6 k + 2 ∨ (idx6 k = 5 ∧ idx6 (k + 2) = 1) ∨
      (idx6 k = 6 ∧ idx6 (k + 2) = 2) := by decide +revert
private theorem zmod6_cases_except_adj {i k : ZMod 6} (hm : k ≠ i - 1) (hp : k ≠ i + 1) :
    k = i ∨ k = i + 2 ∨ k = i + 3 ∨ k = i + 4 := by decide +revert
private theorem zmod3_cases_except_sub_one {i : ZMod 6} {j : ZMod 3}
    (hj : j ≠ modThreeOfSix (i - 1)) : j = modThreeOfSix i ∨ j = modThreeOfSix (i + 1) := by
  decide +revert

/-- Quantitative $C_6$ blow-up structure lemma: for any
`ε > 0` and `n ≥ Nat.ceil (1 / (2 * ε))`, every `n`-balanced tripartite graph `G` with
`G.minDegree ≥ n`, `minOutDegree G P ≥ 2 * ε * n`, and `edgeTriangleCount G u v ≤ (ε / 30)^2 * n`
on all edges admits a partition `W : ZMod 6 → Finset V`, `U : ZMod 3 → Finset V` satisfying
(a)–(d). -/
theorem exists_c6BlowupPartition {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : ZMod 3 → Finset V} {n : ℕ} {ε : ℝ}
    (hε : 0 < ε) (hn : Nat.ceil (1 / (2 * ε)) ≤ n)
    (hP : IsBalancedTripartiteWith G P n) (hminDeg : n ≤ G.minDegree)
    (hminOut : 2 * ε * (n : ℝ) ≤ (minOutDegree G P : ℝ))
    (htri : ∀ ⦃u v : V⦄, G.Adj u v → (edgeTriangleCount G u v : ℝ) ≤ (ε / 30) ^ 2 * (n : ℝ)) :
    ∃ (W : ZMod 6 → Finset V) (U : ZMod 3 → Finset V),
      (Set.univ : Set (ZMod 6)).PairwiseDisjoint W ∧
      (Set.univ : Set (ZMod 3)).PairwiseDisjoint U ∧
      (∀ (i : ZMod 6) (j : ZMod 3), Disjoint (W i) (U j)) ∧
      (Finset.univ.biUnion W) ∪ (Finset.univ.biUnion U) = Finset.univ ∧
      (∀ i : ZMod 6, W i ⊆ P (modThreeOfSix i) ∧ U (modThreeOfSix i) ⊆ P (modThreeOfSix i)) ∧
      (∀ i : ZMod 6,
        (minOutDegree G P : ℝ) - ε * (n : ℝ) ≤ (#(W i) : ℝ) ∧
        (#(W i) : ℝ) ≤ (minOutDegree G P : ℝ) + ε * (n : ℝ)) ∧
      (∀ (i : ZMod 6), ∀ w ∈ W i,
        ((#(W (i - 1)) : ℝ) - ε * (n : ℝ) ≤ (degreeIn G w (W (i - 1)) : ℝ)) ∧
        ((#(W (i + 1)) : ℝ) - ε * (n : ℝ) ≤ (degreeIn G w (W (i + 1)) : ℝ)) ∧
        ((#(U (modThreeOfSix (i - 1))) : ℝ) - ε * (n : ℝ) ≤
          (degreeIn G w (U (modThreeOfSix (i - 1))) : ℝ)) ∧
        (∀ k : ZMod 6, k ≠ i - 1 → k ≠ i + 1 → (degreeIn G w (W k) : ℝ) ≤ ε * (n : ℝ)) ∧
        (∀ j : ZMod 3, j ≠ modThreeOfSix (i - 1) → (degreeIn G w (U j) : ℝ) ≤ ε * (n : ℝ))) ∧
      (∀ (i : ZMod 6), ∀ w ∈ W i,
        (outDegree G P w : ℝ) ≤ (minOutDegree G P : ℝ) + ε * (n : ℝ) ∧
        (n : ℝ) - (minOutDegree G P : ℝ) - ε * (n : ℝ) ≤ (inDegree G P w : ℝ)) := by
  obtain ⟨hn1, hpos, _, hα, _, hβ₁, hsqrt_eq, hsqrt_le, hβ₀, hminOut_eq⟩ :=
    minOutDegree_eq_div_bounds hε hn hP hminOut
  set β : ℝ := (minOutDegree G P : ℝ) / (n : ℝ)
  set α : ℝ := (ε / 30) ^ 2
  have hε_eq : ε = 30 * Real.sqrt α := by rw [hsqrt_eq]; ring
  have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hsqrt_n_nonneg : 0 ≤ Real.sqrt α * (n : ℝ) := mul_nonneg (Real.sqrt_nonneg α) hnr_pos.le
  have hα_60 : ∀ (c d : ℝ), 0 ≤ c → c ≤ 60 * d →
      c * α * (n : ℝ) ≤ d * Real.sqrt α * (n : ℝ) := fun c d hc hcd ↦
    mul_alpha_le_sqrt c d (by norm_num) hα.le hnr_pos.le hsqrt_le hc hcd
  obtain ⟨j₀, a, A, ha₀, ha₀_deg, hA₀, hA_step, _⟩ := exists_directedPath12 hP hn1 hpos
  have ha₀_deg_r : (outDegree G P (a 0) : ℝ) = β * (n : ℝ) := by
    exact_mod_cast (ha₀_deg ▸ hminOut_eq)
  obtain ⟨h0, h1, h2, ⟨h3_all, h3_card⟩, h4, h5, _, h7⟩ :=
    c6PathNeighborhoods_claim hP hn1 hα hβ₀ hβ₁ hminDeg hminOut_eq.symm.le htri
      ha₀ ha₀_deg_r hA₀ hA_step
  let rawW : ZMod 6 → Finset V := fun k ↦ (A (idx6 k) ∩ A (idx6 k + 6)) \ A (idx6 k + 3)
  let W : ZMod 6 → Finset V := fun k ↦ rawW (k - (j₀.val : ZMod 6))
  let U : ZMod 3 → Finset V := fun j ↦ P j \ (W (j.val : ZMod 6) ∪ W ((j.val : ZMod 6) + 3))
  have hW_sub_A : ∀ k : ZMod 6, W k ⊆ A (idx6 (k - (j₀.val : ZMod 6))) :=
    fun _ ↦ Finset.sdiff_subset.trans Finset.inter_subset_left
  have hW_sub_P : ∀ k : ZMod 6, W k ⊆ P (modThreeOfSix k) := fun k ↦ by
    have hsub := (hW_sub_A k).trans (h0 (idx6 (k - (j₀.val : ZMod 6)))
      (by have := idx6_le_six (k - (j₀.val : ZMod 6)); omega))
    rwa [idx6_cast_zmod3, modThreeOfSix_sub_natCast_val] at hsub
  have hU_sub_P : ∀ j : ZMod 3, U j ⊆ P j := fun _ ↦ Finset.sdiff_subset
  have hW_disj_raw : ∀ m : ZMod 6, Disjoint (rawW m) (rawW (m + 3)) := fun m ↦ by
    rcases idx6_add_three_cases m with hm | hm
    · exact Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ (Finset.mem_sdiff.mp hv₁).2
        (hm ▸ (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv₂).1).1)
    · exact Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ (Finset.mem_sdiff.mp hv₂).2
        (hm ▸ (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv₁).1).1)
  have hW_pair : (Set.univ : Set (ZMod 6)).PairwiseDisjoint W := fun k₁ _ k₂ _ hne ↦ by
    by_cases hm : modThreeOfSix k₁ = modThreeOfSix k₂
    · rw [zmod6_eq_add_three_of_modThreeOfSix_eq hne hm]
      change Disjoint (rawW (k₁ - (j₀.val : ZMod 6))) (rawW (k₁ + 3 - (j₀.val : ZMod 6)))
      rw [show k₁ + 3 - (j₀.val : ZMod 6) = k₁ - (j₀.val : ZMod 6) + 3 by ring]
      exact hW_disj_raw (k₁ - (j₀.val : ZMod 6))
    · exact (hP.1.disjoint hm).mono (hW_sub_P k₁) (hW_sub_P k₂)
  have hU_pair : (Set.univ : Set (ZMod 3)).PairwiseDisjoint U :=
    fun j₁ _ j₂ _ hne ↦ (hP.1.disjoint hne).mono (hU_sub_P j₁) (hU_sub_P j₂)
  have hWU_disj : ∀ (i : ZMod 6) (j : ZMod 3), Disjoint (W i) (U j) := fun i j ↦ by
    by_cases hm : modThreeOfSix i = j
    · refine Finset.disjoint_left.mpr fun v hvi hvj ↦ (Finset.mem_sdiff.mp hvj).2 ?_
      rw [← hm]; rcases zmod6_eq_val_or_val_add_three i with hi | hi
      exacts [Finset.mem_union_left _ (hi ▸ hvi), Finset.mem_union_right _ (hi ▸ hvi)]
    · exact (hP.1.disjoint hm).mono (hW_sub_P i) (hU_sub_P j)
  have hunion : (Finset.univ.biUnion W) ∪ (Finset.univ.biUnion U) = Finset.univ := by
    ext v; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    obtain ⟨j, hj⟩ := hP.1.exists_mem v
    by_cases hv : v ∈ W (j.val : ZMod 6) ∪ W ((j.val : ZMod 6) + 3)
    · rcases Finset.mem_union.mp hv with hv1 | hv2
      exacts [Or.inl ⟨_, hv1⟩, Or.inl ⟨_, hv2⟩]
    · exact Or.inr ⟨j, Finset.mem_sdiff.mpr ⟨hj, hv⟩⟩
  have hP_decomp : ∀ r : ZMod 6,
      W r ∪ W (r + 3) ∪ U (modThreeOfSix r) = P (modThreeOfSix r) ∧
      Disjoint (W r) (W (r + 3)) ∧ Disjoint (W r ∪ W (r + 3)) (U (modThreeOfSix r)) := fun r ↦ by
    have hdisj_rr3 := hW_pair (Set.mem_univ r) (Set.mem_univ (r + 3)) (by decide +revert)
    have hdisj_U : Disjoint (W r ∪ W (r + 3)) (U (modThreeOfSix r)) :=
      Finset.disjoint_left.mpr fun v hv1 hv2 ↦ by
        rcases Finset.mem_union.mp hv1 with h | h
        exacts [Finset.disjoint_left.mp (hWU_disj r _) h hv2,
          Finset.disjoint_left.mp (hWU_disj (r + 3) _) h hv2]
    have hpair_eq : W r ∪ W (r + 3) =
        W ((modThreeOfSix r).val : ZMod 6) ∪ W (((modThreeOfSix r).val : ZMod 6) + 3) := by
      rcases zmod6_eq_val_or_val_add_three r with h | h
      · rw [← h]
      · nth_rw 2 [h]; rw [zmod6_add_three_add_three, Finset.union_comm, ← h]
    have hsub_union : W r ∪ W (r + 3) ⊆ P (modThreeOfSix r) :=
      Finset.union_subset (hW_sub_P r) (by simpa using hW_sub_P (r + 3))
    refine ⟨?_, hdisj_rr3, hdisj_U⟩
    change W r ∪ W (r + 3) ∪ (P (modThreeOfSix r) \ (W _ ∪ W _)) = P (modThreeOfSix r)
    rw [← hpair_eq, Finset.union_sdiff_of_subset hsub_union]
  have hP_card : ∀ r : ZMod 6, n = #(W r) + #(W (r + 3)) + #(U (modThreeOfSix r)) := fun r ↦ by
    obtain ⟨hPe, hd1, hd2⟩ := hP_decomp r
    rw [← hP.2 (modThreeOfSix r), ← hPe, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd1]
  have hP_deg : ∀ (r : ZMod 6) (w : V), degreeIn G w (P (modThreeOfSix r)) =
      degreeIn G w (W r) + degreeIn G w (W (r + 3)) +
        degreeIn G w (U (modThreeOfSix r)) := fun r w ↦ by
    obtain ⟨hPe, hd1, hd2⟩ := hP_decomp r
    rw [← hPe, degreeIn_union_disjoint G w hd2, degreeIn_union_disjoint G w hd1]
  have hW_lb_13 : ∀ k : ZMod 6, (β - 13 * Real.sqrt α) * (n : ℝ) ≤ (#(W k) : ℝ) := fun k ↦ by
    let m : ZMod 6 := k - (j₀.val : ZMod 6)
    have hsub : (A (idx6 m) ∩ A (idx6 m + 6)) \ (A (idx6 m) ∩ A (idx6 m + 3)) ⊆ W k :=
      fun v hv ↦ by
        rw [Finset.mem_sdiff] at hv
        exact Finset.mem_sdiff.mpr ⟨hv.1, fun h3 ↦ hv.2 (Finset.mem_inter.mpr
          ⟨(Finset.mem_inter.mp hv.1).1, h3⟩)⟩
    have hle_r : (#(A (idx6 m) ∩ A (idx6 m + 6)) : ℝ) ≤
        (#(W k) : ℝ) + (#(A (idx6 m) ∩ A (idx6 m + 3)) : ℝ) := by
      have := Finset.card_sdiff_add_card_inter
        (A (idx6 m) ∩ A (idx6 m + 6)) (A (idx6 m) ∩ A (idx6 m + 3))
      have := Finset.card_le_card (Finset.inter_subset_right :
        (A (idx6 m) ∩ A (idx6 m + 6)) ∩ (A (idx6 m) ∩ A (idx6 m + 3)) ⊆
          A (idx6 m) ∩ A (idx6 m + 3))
      have := Finset.card_le_card hsub; exact_mod_cast (by omega :
        #(A (idx6 m) ∩ A (idx6 m + 6)) ≤ #(W k) + #(A (idx6 m) ∩ A (idx6 m + 3)))
    linarith [(h7 (idx6 m) (idx6_ge_one m) (idx6_le_six m)).2,
      h5 (idx6 m) (by have := idx6_le_six m; omega)]
  have hb : ∀ i : ZMod 6,
      (minOutDegree G P : ℝ) - ε * (n : ℝ) ≤ (#(W i) : ℝ) ∧
      (#(W i) : ℝ) ≤ (minOutDegree G P : ℝ) + ε * (n : ℝ) := fun i ↦ by
    let m : ZMod 6 := i - (j₀.val : ZMod 6)
    have hm1 := idx6_ge_one m; have hm6 := idx6_le_six m
    have h3m := h3_card (idx6 m) hm1 (by omega)
    have hW_le_A : (#(W i) : ℝ) ≤ (#(A (idx6 m)) : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (hW_sub_A i))
    have h5_mul := hα_60 ((idx6 m - 1 : ℕ) : ℝ) 1 (by positivity)
      (by have : ((idx6 m - 1 : ℕ) : ℝ) ≤ 60 := by exact_mod_cast (by omega : idx6 m - 1 ≤ 60)
          linarith)
    rw [hminOut_eq, hε_eq]; exact ⟨by linarith [hW_lb_13 i], by linarith⟩
  have hW_succ_sub : ∀ i : ZMod 6,
      W (i + 1) ⊆ A (idx6 (i - (j₀.val : ZMod 6)) + 1) := fun i ↦ by
    let m : ZMod 6 := i - (j₀.val : ZMod 6)
    dsimp only [W, rawW]; rw [show i + 1 - (j₀.val : ZMod 6) = m + 1 by ring]
    rcases idx6_add_one_cases m with hm | ⟨hm6, hm1'⟩
    · rw [hm]; exact Finset.sdiff_subset.trans Finset.inter_subset_left
    · rw [hm6, hm1']; exact Finset.sdiff_subset.trans Finset.inter_subset_right
  have hW_succ2_sub : ∀ i : ZMod 6,
      W (i + 2) ⊆ A (idx6 (i - (j₀.val : ZMod 6)) + 2) := fun i ↦ by
    let m : ZMod 6 := i - (j₀.val : ZMod 6)
    dsimp only [W, rawW]; rw [show i + 2 - (j₀.val : ZMod 6) = m + 2 by ring]
    rcases idx6_add_two_cases m with hm | ⟨hm5, hm1'⟩ | ⟨hm6, hm2'⟩
    · rw [hm]; exact Finset.sdiff_subset.trans Finset.inter_subset_left
    · rw [hm5, hm1']; exact Finset.sdiff_subset.trans Finset.inter_subset_right
    · rw [hm6, hm2']; exact Finset.sdiff_subset.trans Finset.inter_subset_right
  have hcd_all : ∀ (i : ZMod 6), ∀ w ∈ W i,
      (((#(W (i - 1)) : ℝ) - ε * (n : ℝ) ≤ (degreeIn G w (W (i - 1)) : ℝ)) ∧
        ((#(W (i + 1)) : ℝ) - ε * (n : ℝ) ≤ (degreeIn G w (W (i + 1)) : ℝ)) ∧
        ((#(U (modThreeOfSix (i - 1))) : ℝ) - ε * (n : ℝ) ≤
          (degreeIn G w (U (modThreeOfSix (i - 1))) : ℝ)) ∧
        (∀ k : ZMod 6, k ≠ i - 1 → k ≠ i + 1 → (degreeIn G w (W k) : ℝ) ≤ ε * (n : ℝ)) ∧
        (∀ j : ZMod 3, j ≠ modThreeOfSix (i - 1) → (degreeIn G w (U j) : ℝ) ≤ ε * (n : ℝ))) ∧
      ((outDegree G P w : ℝ) ≤ (minOutDegree G P : ℝ) + ε * (n : ℝ) ∧
        (n : ℝ) - (minOutDegree G P : ℝ) - ε * (n : ℝ) ≤ (inDegree G P w : ℝ)) := by
    intro i w hw
    let m : ZMod 6 := i - (j₀.val : ZMod 6)
    have hm6 := idx6_le_six m; have hm6_r : (idx6 m : ℝ) ≤ 6 := by exact_mod_cast hm6
    have hwA := hW_sub_A i hw; have hwP := hW_sub_P i hw
    have hm6_α := hα_60 (idx6 m : ℝ) 1 (by positivity) (by linarith)
    have hm6_1α := hα_60 ((idx6 m : ℝ) + 1) 1 (by positivity) (by linarith)
    have hm9_α := hα_60 ((idx6 m : ℝ) + 3) 1 (by positivity) (by linarith)
    have hsucc_sub : (#(W (i + 1)) : ℝ) - ((idx6 m : ℝ) + 1) * α * (n : ℝ) ≤
        (degreeIn G w (W (i + 1)) : ℝ) :=
      sub_le_degreeIn_of_subset G w (hW_succ_sub i) (h3_all (idx6 m) (by omega) w hwA).1
    have hW_i1 : (#(W (i + 1)) : ℝ) - ε * (n : ℝ) ≤ (degreeIn G w (W (i + 1)) : ℝ) := by
      rw [hε_eq]; linarith
    have hout_r : (outDegree G P w : ℝ) = (degreeIn G w (W (i + 1)) : ℝ) +
        (degreeIn G w (W (i + 4)) : ℝ) + (degreeIn G w (U (modThreeOfSix (i + 1))) : ℝ) := by
      exact_mod_cast (by rw [outDegree_of_mem hP.1 hwP, ← modThreeOfSix_add_one i, hP_deg (i + 1) w,
        show i + 1 + 3 = i + 4 by ring])
    have hout_w := (h3_all (idx6 m) (by omega) w hwA).2.2
    have hWi4_U1 : (degreeIn G w (W (i + 4)) : ℝ) +
        (degreeIn G w (U (modThreeOfSix (i + 1))) : ℝ) ≤ ε * (n : ℝ) := by
      have := hW_lb_13 (i + 1); rw [hε_eq]; linarith
    have hWi4 : (degreeIn G w (W (i + 4)) : ℝ) ≤ ε * (n : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) (degreeIn G w (U (modThreeOfSix (i + 1))))]
    have hU1 : (degreeIn G w (U (modThreeOfSix (i + 1))) : ℝ) ≤ ε * (n : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) (degreeIn G w (W (i + 4)))]
    have hWi2 : (degreeIn G w (W (i + 2)) : ℝ) ≤ Real.sqrt α * (n : ℝ) := by
      have hmono : (degreeIn G w (W (i + 2)) : ℝ) ≤ (degreeIn G w (A (idx6 m + 2)) : ℝ) :=
        Nat.cast_le.mpr (degreeIn_mono_set G w (hW_succ2_sub i))
      have h4m := h4 (idx6 m) (by omega) w hwA; linarith
    have hWi2_ε : (degreeIn G w (W (i + 2)) : ℝ) ≤ ε * (n : ℝ) := by rw [hε_eq]; linarith
    have hin_r : (inDegree G P w : ℝ) = (degreeIn G w (W (i - 1)) : ℝ) +
        (degreeIn G w (W (i + 2)) : ℝ) + (degreeIn G w (U (modThreeOfSix (i - 1))) : ℝ) := by
      exact_mod_cast (by rw [inDegree_of_mem hP.1 hwP, ← modThreeOfSix_sub_one i, hP_deg (i - 1) w,
        show i - 1 + 3 = i + 2 by ring])
    have hcard_r : (n : ℝ) = (#(W (i - 1)) : ℝ) + (#(W (i + 2)) : ℝ) +
        (#(U (modThreeOfSix (i - 1))) : ℝ) := by
      exact_mod_cast (by rw [hP_card (i - 1), show i - 1 + 3 = i + 2 by ring])
    have hin_lb := h2 (idx6 m) (by omega) w hwA
    have hdefect_sum : ((#(W (i - 1)) : ℝ) - (degreeIn G w (W (i - 1)) : ℝ)) +
        ((#(U (modThreeOfSix (i - 1))) : ℝ) -
          (degreeIn G w (U (modThreeOfSix (i - 1))) : ℝ)) ≤ ε * (n : ℝ) := by
      have := hW_lb_13 (i + 2); rw [hε_eq]; linarith
    have hd_W1 : (degreeIn G w (W (i - 1)) : ℝ) ≤ (#(W (i - 1)) : ℝ) :=
      Nat.cast_le.mpr (degreeIn_le_card G w _)
    have hd_U1 : (degreeIn G w (U (modThreeOfSix (i - 1))) : ℝ) ≤
        (#(U (modThreeOfSix (i - 1))) : ℝ) := Nat.cast_le.mpr (degreeIn_le_card G w _)
    have hindep_zero : ∀ S : Finset V, S ⊆ P (modThreeOfSix i) →
        (degreeIn G w S : ℝ) ≤ ε * (n : ℝ) := fun S hS ↦ by
      have hzero : degreeIn G w S = 0 := by
        rw [degreeIn_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro u hu; rw [Finset.mem_inter, G.mem_neighborFinset] at hu
        exact hP.1.not_adj_of_mem hwP (hS hu.2) hu.1
      rw [hzero, Nat.cast_zero]; positivity
    refine ⟨⟨by linarith, hW_i1, by linarith, ?_, ?_⟩, ?_⟩
    · intro k hkm hkp
      rcases zmod6_cases_except_adj hkm hkp with rfl | rfl | rfl | rfl
      · exact hindep_zero (W k) (hW_sub_P k)
      · exact hWi2_ε
      · exact hindep_zero (W (i + 3)) (by simpa using hW_sub_P (i + 3))
      · exact hWi4
    · intro j hj
      rcases zmod3_cases_except_sub_one hj with rfl | rfl
      · exact hindep_zero (U (modThreeOfSix i)) (hU_sub_P _)
      · exact hU1
    · rw [hminOut_eq, hε_eq]; exact ⟨by linarith, by linarith⟩
  exact ⟨W, U, hW_pair, hU_pair, hWU_disj, hunion,
    fun i ↦ ⟨hW_sub_P i, hU_sub_P (modThreeOfSix i)⟩, hb,
    fun i w hw ↦ (hcd_all i w hw).1, fun i w hw ↦ (hcd_all i w hw).2⟩

/-- Set-difference formulation of `(c)` in `exists_c6BlowupPartition`: every part `S'` in the
partition `{W_1, ..., W_6, U_1, U_2, U_3}` distinct from `W (i - 1)`, `W (i + 1)`, and
`U (modThreeOfSix (i - 1))` receives at most `ε * n` edges from any `w ∈ W i` (even when some
`U j` are empty). -/
theorem c6BlowupPartition_sdiff_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {W : ZMod 6 → Finset V} {U : ZMod 3 → Finset V}
    {n : ℕ} {ε : ℝ} {i : ZMod 6} {w : V}
    (hW : ∀ k : ZMod 6, k ≠ i - 1 → k ≠ i + 1 → (degreeIn G w (W k) : ℝ) ≤ ε * (n : ℝ))
    (hU : ∀ j : ZMod 3, j ≠ modThreeOfSix (i - 1) → (degreeIn G w (U j) : ℝ) ≤ ε * (n : ℝ))
    {S' : Finset V} (hS' : S' ∈ Finset.univ.image W ∪ Finset.univ.image U)
    (hnot : S' ∉ ({W (i - 1), W (i + 1), U (modThreeOfSix (i - 1))} : Finset (Finset V))) :
    (degreeIn G w S' : ℝ) ≤ ε * (n : ℝ) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
  rcases Finset.mem_union.mp hS' with hSW | hSU
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hSW
    exact hW k (fun hk ↦ hnot.1 (congrArg W hk)) (fun hk ↦ hnot.2.1 (congrArg W hk))
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hSU
    exact hU j (fun hj ↦ hnot.2.2 (congrArg U hj))

/-- Asymptotic formulation of Lemma A.3. -/
theorem eventually_c6BlowupPartition.{u} {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ ⦃n : ℕ⦄, n₀ ≤ n →
      ∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
        {P : ZMod 3 → Finset V},
        IsBalancedTripartiteWith G P n → n ≤ G.minDegree →
        2 * ε * (n : ℝ) ≤ (minOutDegree G P : ℝ) →
        (∀ ⦃u v : V⦄, G.Adj u v → (edgeTriangleCount G u v : ℝ) ≤ (ε / 30) ^ 2 * (n : ℝ)) →
        completeEquipartiteGraph 3 2 ⊑ G ∨
          ∃ (W : ZMod 6 → Finset V) (U : ZMod 3 → Finset V),
            (Set.univ : Set (ZMod 6)).PairwiseDisjoint W ∧
            (Set.univ : Set (ZMod 3)).PairwiseDisjoint U ∧
            (∀ (i : ZMod 6) (j : ZMod 3), Disjoint (W i) (U j)) ∧
            (Finset.univ.biUnion W) ∪ (Finset.univ.biUnion U) = Finset.univ ∧
            (∀ i : ZMod 6,
              W i ⊆ P (modThreeOfSix i) ∧ U (modThreeOfSix i) ⊆ P (modThreeOfSix i)) ∧
            (∀ i : ZMod 6,
              (minOutDegree G P : ℝ) - ε * (n : ℝ) ≤ (#(W i) : ℝ) ∧
              (#(W i) : ℝ) ≤ (minOutDegree G P : ℝ) + ε * (n : ℝ)) ∧
            (∀ (i : ZMod 6), ∀ w ∈ W i,
              ((#(W (i - 1)) : ℝ) - ε * (n : ℝ) ≤ (degreeIn G w (W (i - 1)) : ℝ)) ∧
              ((#(W (i + 1)) : ℝ) - ε * (n : ℝ) ≤ (degreeIn G w (W (i + 1)) : ℝ)) ∧
              ((#(U (modThreeOfSix (i - 1))) : ℝ) - ε * (n : ℝ) ≤
                (degreeIn G w (U (modThreeOfSix (i - 1))) : ℝ)) ∧
              (∀ k : ZMod 6, k ≠ i - 1 → k ≠ i + 1 → (degreeIn G w (W k) : ℝ) ≤ ε * (n : ℝ)) ∧
              (∀ j : ZMod 3, j ≠ modThreeOfSix (i - 1) →
                (degreeIn G w (U j) : ℝ) ≤ ε * (n : ℝ))) ∧
            (∀ (i : ZMod 6), ∀ w ∈ W i,
              (outDegree G P w : ℝ) ≤ (minOutDegree G P : ℝ) + ε * (n : ℝ) ∧
              (n : ℝ) - (minOutDegree G P : ℝ) - ε * (n : ℝ) ≤ (inDegree G P w : ℝ)) :=
  ⟨Nat.ceil (1 / (2 * ε)), fun _ hn _ _ _ _ _ _ hP hminDeg hminOut htri ↦
    Or.inr (exists_c6BlowupPartition hε hn hP hminDeg hminOut htri)⟩

end C6BlowupStructure

/-! ### 3. Intended-Domain Non-Vacuity Witness -/

section NonVacuity

private def c6Idx (p : Fin 3 × Fin 2) : ZMod 6 :=
  (p.1.val : ZMod 6) + 3 * (p.2.val : ZMod 6)

private def c6Graph : SimpleGraph (Fin 3 × Fin 2) where
  Adj p q := c6Idx q = c6Idx p + 1 ∨ c6Idx p = c6Idx q + 1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun p h ↦ by revert p; decide⟩

private instance instDecidableC6GraphAdj : DecidableRel c6Graph.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (c6Idx _ = _ ∨ _))

/-- Intended-domain non-vacuity witness: the 6-vertex cycle `c6Graph` on `Fin 3 × Fin 2`
satisfies all hypotheses of `exists_c6BlowupPartition` jointly at `n = 2` and `ε = 1 / 4`
(`G.minDegree = 2`, `minOutDegree = 1`, `edgeTriangleCount = 0`) while `G.CliqueFree 3` and
`¬ (completeEquipartiteGraph 3 2 ⊑ G)`, and yields singleton parts `W k` (`#(W k) = 1`) and
empty remainders `U j = ∅`. -/
theorem blowupStructure_nonvacuity :
    ∃ (G : SimpleGraph (Fin 3 × Fin 2)) (_ : DecidableRel G.Adj)
      (W : ZMod 6 → Finset (Fin 3 × Fin 2)) (U : ZMod 3 → Finset (Fin 3 × Fin 2)),
      IsBalancedTripartiteWith G (equipartiteTripartition 2) 2 ∧
      G.minDegree = 2 ∧ minOutDegree G (equipartiteTripartition 2) = 1 ∧
      (∀ u v : Fin 3 × Fin 2, edgeTriangleCount G u v = 0) ∧
      G.CliqueFree 3 ∧ ¬ (completeEquipartiteGraph 3 2 ⊑ G) ∧
      (∀ i : ZMod 6, #(W i) = 1) ∧ (∀ j : ZMod 3, U j = ∅) := by
  let G := c6Graph; let P := equipartiteTripartition 2
  have hP : IsBalancedTripartiteWith G P 2 := le_completeEquipartiteGraph_three_iff.mp
    (fun p q hadj heq ↦ (by decide : ∀ a b : Fin 3 × Fin 2, G.Adj a b → a.1 ≠ b.1) p q hadj heq)
  have hreg : G.IsRegularOfDegree 2 := fun v ↦ by revert v; decide
  have hminDeg_eq : G.minDegree = 2 := hreg.minDegree_eq
  have hout_eq : ∀ v : Fin 3 × Fin 2, outDegree G P v = 1 := by decide
  have hminOut_eq : minOutDegree G P = 1 :=
    le_antisymm ((minOutDegree_le_outDegree G P (0, 0)).trans_eq (hout_eq (0, 0)))
      ((le_minOutDegree_iff G P).mpr fun v ↦ (hout_eq v).ge)
  have hn : Nat.ceil (1 / (2 * ((1 : ℝ) / 4))) ≤ 2 := Nat.ceil_le.mpr (by norm_num)
  have hminOut : 2 * ((1 : ℝ) / 4) * (2 : ℝ) ≤ (minOutDegree G P : ℝ) := by
    rw [hminOut_eq]; norm_num
  have hno_tri : ∀ a b c : Fin 3 × Fin 2, ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj a c) := by decide
  have hfree : G.CliqueFree 3 := fun s hs ↦ by
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs.2
    exact hno_tri a b c ⟨hs.1 (by simp) (by simp) hab,
      hs.1 (by simp) (by simp) hbc, hs.1 (by simp) (by simp) hac⟩
  have htri0 : ∀ u v : Fin 3 × Fin 2, edgeTriangleCount G u v = 0 := fun u v ↦ by
    have hcf : G.cliqueFinset 3 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      fun t ht ↦ hfree t (mem_cliqueFinset_iff.mp ht)
    simp [edgeTriangleCount_def, hcf]
  have htri : ∀ ⦃u v : Fin 3 × Fin 2⦄, G.Adj u v →
      (edgeTriangleCount G u v : ℝ) ≤ ((1 / 4 : ℝ) / 30) ^ 2 * (2 : ℝ) := fun u v _ ↦ by
    rw [htri0 u v, Nat.cast_zero]; positivity
  have hnot_K32 : ¬ (completeEquipartiteGraph 3 2 ⊑ G) := fun ⟨f⟩ ↦
    hno_tri (f (0, 0)) (f (1, 0)) (f (2, 0))
      ⟨f.toHom.map_adj (by decide), f.toHom.map_adj (by decide), f.toHom.map_adj (by decide)⟩
  obtain ⟨W, U, hWp, -, hWU, hunion, -, hb, -⟩ :=
    exists_c6BlowupPartition (by norm_num) hn hP hminDeg_eq.ge hminOut htri
  have hW_card : ∀ i : ZMod 6, #(W i) = 1 := fun i ↦ by
    obtain ⟨hlb, hub⟩ := hb i; rw [hminOut_eq] at hlb hub
    have h0 : 0 < #(W i) := by
      by_contra h; have h0' : #(W i) = 0 := by omega
      rw [h0', Nat.cast_zero] at hlb; linarith
    have h2 : #(W i) < 2 := by
      by_contra h; have : (2 : ℝ) ≤ (#(W i) : ℝ) := by exact_mod_cast (by omega : 2 ≤ #(W i))
      linarith
    omega
  have hU_empty : ∀ j : ZMod 3, U j = ∅ := fun j ↦ by
    rw [← Finset.card_eq_zero]
    have hW_tot : #(Finset.univ.biUnion W) = 6 := by
      rw [Finset.card_biUnion (fun i _ k _ hik ↦ hWp (Set.mem_univ i) (Set.mem_univ k) hik)]
      simp [hW_card]
    have hdisj_all : Disjoint (Finset.univ.biUnion W) (Finset.univ.biUnion U) :=
      Finset.disjoint_left.mpr fun v hvW hvU ↦ by
        obtain ⟨i, -, hvi⟩ := Finset.mem_biUnion.mp hvW
        obtain ⟨j', -, hvj⟩ := Finset.mem_biUnion.mp hvU
        exact Finset.disjoint_left.mp (hWU i j') hvi hvj
    have htot := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj_all, Finset.card_univ, hP.card_verts, hW_tot] at htot
    have := Finset.card_le_card (Finset.subset_biUnion_of_mem U (Finset.mem_univ j)); omega
  exact ⟨G, inferInstance, W, U, hP, hminDeg_eq, hminOut_eq, htri0, hfree, hnot_K32,
    hW_card, hU_empty⟩

end NonVacuity

end Papers.arxiv_2411_19773
