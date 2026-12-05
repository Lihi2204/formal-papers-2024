module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Böhm, Zachary Friggstad, Tobias
   Mömke, Joachim Spoerhase, "Approximating Traveling Salesman Problems Using a Bridge Lemma",
   arXiv:2405.12876, https://arxiv.org/abs/2405.12876. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2405_12876.NatPreflowDecomp

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Sequences

/-!
# Preflow-to-Branchings Decomposition (Theorem 4 / `thm:bj`)

Proves the real Bang-Jensen–Frank–Jackson (1995) decomposition theorem for real `r`-preflows into
convex combinations of `r`-branchings (Theorem 4 / `thm:bj`, `main.tex:179-182`) unconditionally
under standard Lean axioms via Farkas's lemma (rational preflow approximation),
`exists_nat_branching_decomposition_of_preflow`, and compactness of the standard simplex, together
with a 2-vertex counterexample demonstrating that the convex-combination conclusion (`∑ λ_i = 1`)
requires the connectivity upper bound `z_v ≤ 1` omitted from `main.tex:180-182`.

## Main results

- `exists_branching_decomposition_of_preflow`: **Theorem 4 (`thm:bj`)** — convex combination
  (`∑ λ_i = 1`) of `r`-branchings when `∀ v ≠ r, rootConnectivity D r x v ≤ 1`.
- `thm_bj_false_without_unit_connectivity_bound`: explicit 2-vertex counterexample showing that
  `∑ λ_i = 1` and `∑_{i : v ∈ V(B_i)} λ_i ≥ z_v` are incompatible when `z_v > 1`.
-/

public section

namespace Papers.arxiv_2405_12876

open scoped BigOperators Matrix
open Filter Topology

section RationalAndRealDecomposition

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem tendsto_finset_sum_real {α : Type*} (s : Finset α)
    {f : α → ℕ → ℝ} {a : α → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Rational `r`-preflow decomposition into a convex combination of `r`-branchings of `D` (for
rational `x : V × V → ℚ` with `∀ v ≠ r, rootConnectivity ≤ 1`). -/
private theorem bjfj_rat {D : Digraph V} {r : V} {x : V × V → ℚ}
    (ℬ : Finset (Digraph V)) (hℬ : ∀ B, B ∈ ℬ ↔ IsRootedBranching D r B)
    (hx_nonneg : ∀ p, 0 ≤ x p) (hx_supp : ∀ p, ¬ D.Adj p.1 p.2 → x p = 0)
    (hx_pref : ∀ v, v ≠ r → outDegSum D (fun p ↦ (x p : ℝ)) v ≤ inDegSum D (fun p ↦ (x p : ℝ)) v)
    (hx_bound : ∀ v, v ≠ r → rootConnectivity D r (fun p ↦ (x p : ℝ)) v ≤ 1) :
    ∃ lam : { B : Digraph V // B ∈ ℬ } → ℝ,
      (∀ B, 0 ≤ lam B) ∧ (∑ B, lam B = 1) ∧
      (∀ u v, (∑ B ∈ @Finset.filter _ (fun B : { B : Digraph V // B ∈ ℬ } ↦ B.1.Adj u v)
        (Classical.decPred _) Finset.univ, lam B) ≤ (x (u, v) : ℝ)) ∧
      (∀ v, rootConnectivity D r (fun p ↦ (x p : ℝ)) v ≤
        ∑ B with v ∈ branchingVerts r B.1, lam B) := by
  classical
  -- Clear denominators with `M := ∏ p : V × V, (x p).den ≥ 1`.
  let M : ℕ := ∏ p : V × V, (x p).den
  have hM_pos : 0 < M := Finset.prod_pos fun p _ ↦ (x p).pos
  have hM_real_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have hden_dvd : ∀ p : V × V, (x p).den ∣ M :=
    fun p ↦ Finset.dvd_prod_of_mem (fun q ↦ (x q).den) (Finset.mem_univ p)
  -- Define loopless integer capacities `cap p := (M * x p).num.toNat` (setting diagonal to `0`).
  let cap : V × V → ℕ := fun p ↦ if p.1 = p.2 then 0 else ((M : ℚ) * x p).num.toNat
  have hcap_cast : ∀ p : V × V, p.1 ≠ p.2 → (cap p : ℝ) = (M : ℝ) * (x p : ℝ) := by
    intro p hne
    have hq_eq : (M : ℚ) * x p = (((x p).num * (M / (x p).den : ℕ) : ℤ) : ℚ) := by
      have hmul : ((x p).den : ℚ) * (M / (x p).den : ℕ) = (M : ℚ) := by
        exact_mod_cast Nat.mul_div_cancel' (hden_dvd p)
      calc
        (M : ℚ) * x p = ((M / (x p).den : ℕ) : ℚ) * (x p * ((x p).den : ℚ)) := by
            rw [← hmul]; ring
        _ = ((M / (x p).den : ℕ) : ℚ) * ((x p).num : ℚ) := by rw [Rat.mul_den_eq_num]
        _ = (((x p).num * (M / (x p).den : ℕ) : ℤ) : ℚ) := by
            simp only [Int.cast_mul, Int.cast_natCast]; ring
    have hnn : 0 ≤ (x p).num := Rat.num_nonneg.2 (hx_nonneg p)
    have hcap_q : (cap p : ℚ) = (M : ℚ) * x p := by
      simp only [cap, hne, ↓reduceIte, hq_eq, Rat.num_intCast]
      have h0 : (0 : ℤ) ≤ (x p).num * (M / (x p).den : ℕ) := mul_nonneg hnn (Nat.cast_nonneg _)
      exact_mod_cast Int.toNat_of_nonneg h0
    exact_mod_cast hcap_q
  have hcap_le : ∀ u v, (cap (u, v) : ℝ) ≤ (M : ℝ) * (x (u, v) : ℝ) := by
    intro u v
    by_cases h : u = v
    · subst h; simp only [cap, ↓reduceIte, Nat.cast_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (by exact_mod_cast hx_nonneg _)
    · exact (hcap_cast (u, v) h).le
  have hcap_inCut : ∀ S : Finset V, (inCutNat cap S : ℝ) =
    (M : ℝ) * inCutSum D (fun p ↦ (x p : ℝ)) S := by
    intro S
    rw [inCutNat_eq, arcSumNat_eq, inCutSum_eq_sum]
    push_cast
    rw [Finset.mul_sum, Finset.sum_filter, Fintype.sum_prod_type]
    have hLHS : ∑ a ∈ Finset.univ \ S, ∑ b ∈ S, (cap (a, b) : ℝ) =
        ∑ a : V, ∑ b : V, if a ∉ S ∧ b ∈ S then (cap (a, b) : ℝ) else 0 := by
      have hf : (Finset.univ : Finset V).filter (fun a ↦ a ∉ S) = Finset.univ \ S := by
        ext a; simp
      calc
        ∑ a ∈ Finset.univ \ S, ∑ b ∈ S, (cap (a, b) : ℝ)
          = ∑ a ∈ (Finset.univ : Finset V).filter (fun a ↦ a ∉ S), ∑ b ∈ S, (cap (a, b) : ℝ) := by
              rw [hf]
        _ = ∑ a : V, if a ∉ S then ∑ b ∈ S, (cap (a, b) : ℝ) else 0 := Finset.sum_filter _ _
        _ = ∑ a : V, ∑ b : V, if a ∉ S ∧ b ∈ S then (cap (a, b) : ℝ) else 0 := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              by_cases ha : a ∉ S
              · simp [ha]
              · simp [ha]
    rw [hLHS]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs with h1 h2 h2
    · exact hcap_cast (a, b) (fun h : a = b ↦ h1.1 (h ▸ h1.2))
    · have hnotD : ¬ D.Adj a b := fun hD ↦ h2 ⟨hD, h1⟩
      rw [hcap_cast (a, b) (fun h : a = b ↦ h1.1 (h ▸ h1.2)), hx_supp (a, b) hnotD]; simp
    · exact (h1 h2.2).elim
    · simp
  have hcap_outCut : ∀ S : Finset V, (outCutNat cap S : ℝ) =
    (M : ℝ) * outCutSum D (fun p ↦ (x p : ℝ)) S := by
    intro S
    rw [outCutNat_eq, arcSumNat_eq, outCutSum_eq_sum]
    push_cast
    rw [Finset.mul_sum, Finset.sum_filter, Fintype.sum_prod_type]
    have hLHS : ∑ a ∈ S, ∑ b ∈ Finset.univ \ S, (cap (a, b) : ℝ) =
        ∑ a : V, ∑ b : V, if a ∈ S ∧ b ∉ S then (cap (a, b) : ℝ) else 0 := by
      have hf : (Finset.univ : Finset V).filter (fun a ↦ a ∈ S) = S := by ext a; simp
      calc
        ∑ a ∈ S, ∑ b ∈ Finset.univ \ S, (cap (a, b) : ℝ)
          = ∑ a ∈ (Finset.univ : Finset V).filter (fun a ↦ a ∈ S),
              ∑ b ∈ Finset.univ \ S, (cap (a, b) : ℝ) := by rw [hf]
        _ = ∑ a : V, if a ∈ S then ∑ b ∈ Finset.univ \ S, (cap (a, b) : ℝ) else 0 :=
              Finset.sum_filter _ _
        _ = ∑ a : V, ∑ b : V, if a ∈ S ∧ b ∉ S then (cap (a, b) : ℝ) else 0 := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              by_cases ha : a ∈ S
              · simp only [ha, true_and, ↓reduceIte, ← Finset.sum_filter]
                congr 1; ext b; simp
              · simp [ha]
    rw [hLHS]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs with h1 h2 h2
    · exact hcap_cast (a, b) (fun h : a = b ↦ h1.2 (h ▸ h1.1))
    · have hnotD : ¬ D.Adj a b := fun hD ↦ h2 ⟨hD, h1⟩
      rw [hcap_cast (a, b) (fun h : a = b ↦ h1.2 (h ▸ h1.1)), hx_supp (a, b) hnotD]; simp
    · exact (h1 h2.2).elim
    · simp
  have hp_nat : IsNatPreflow r cap := by
    refine ⟨fun v ↦ by simp [cap], fun v hvr ↦ ?_⟩
    have h1 : (outDegNat cap v : ℝ) ≤ (inDegNat cap v : ℝ) := by
      rw [outDegNat_eq, inDegNat_eq, hcap_outCut, hcap_inCut, ← outDegSum_eq, ← inDegSum_eq]
      exact mul_le_mul_of_nonneg_left (hx_pref v hvr) hM_real_pos.le
    exact_mod_cast h1
  have hK_nat : ∀ v, v ≠ r → connNat cap r v ≤ M := by
    intro v hvr
    have h1 : (connNat cap r v : ℝ) ≤ (M : ℝ) := by
      have hb := hx_bound v hvr
      obtain ⟨S, hvS, hrS, hSmin⟩ := exists_min_cut_rootConnectivity hvr (fun p ↦ (x p : ℝ))
      have hle := connNat_le_inCutNat cap hvS hrS
      have hleR : (connNat cap r v : ℝ) ≤ (inCutNat cap S : ℝ) := by exact_mod_cast hle
      rw [hcap_inCut, hSmin] at hleR
      nlinarith
    exact_mod_cast h1
  obtain ⟨B, hB_rb, hB_cap, hB_cov⟩ := exists_nat_branching_decomposition_of_preflow hp_nat hK_nat
  have hB_in : ∀ i : Fin M, B i ∈ ℬ := by
    intro i
    refine (hℬ (B i)).2 ?_
    refine ⟨fun u v huv ↦ ?_, (hB_rb i).isBranching, (hB_rb i).no_in_root, (hB_rb i).reachable_tail⟩
    have h1 : 1 ≤ cap (u, v) := (hB_rb i).le huv
    by_contra hnotD
    have hne : u ≠ v := fun h ↦ by subst h; simp [cap] at h1
    have h0 : (cap (u, v) : ℝ) = 0 := by rw [hcap_cast (u, v) hne, hx_supp (u, v) hnotD]; simp
    have h1R : (1 : ℝ) ≤ (cap (u, v) : ℝ) := by exact_mod_cast h1
    linarith
  let lam : { B : Digraph V // B ∈ ℬ } → ℝ :=
    fun X ↦ ((Finset.univ.filter fun i : Fin M ↦ B i = X.1).card : ℝ) / (M : ℝ)
  have hsum_lam_eq_one : ∑ X : { B : Digraph V // B ∈ ℬ }, lam X = 1 := by
    have hsum_card : ∑ X : { B : Digraph V // B ∈ ℬ },
        (Finset.univ.filter fun i : Fin M ↦ B i = X.1).card = M := by
      rw [← Finset.card_biUnion]
      · have heq : (Finset.univ.biUnion fun X : { B : Digraph V // B ∈ ℬ } ↦
            Finset.univ.filter fun i : Fin M ↦ B i = X.1) = Finset.univ := by
          ext i
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
            Subtype.exists]
          exact iff_of_true ⟨B i, hB_in i, rfl⟩ trivial
        rw [heq, Finset.card_fin]
      · intro X₁ _ X₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro i h1 h2
        exact hne (Subtype.ext ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2))
    simp only [lam, div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum]
    rw [hsum_card, mul_inv_cancel₀ hM_real_pos.ne']
  refine ⟨lam, fun X ↦ div_nonneg (Nat.cast_nonneg _) hM_real_pos.le, hsum_lam_eq_one, ?_, ?_⟩
  · intro u v
    have hsum_adj :
        ∑ X ∈ (Finset.univ : Finset { B : Digraph V // B ∈ ℬ }).filter (fun X ↦ X.1.Adj u v),
          (Finset.univ.filter fun i : Fin M ↦ B i = X.1).card =
        (Finset.univ.filter fun i : Fin M ↦ (B i).Adj u v).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext i
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Subtype.exists]
        constructor
        · rintro ⟨X, _, hX, rfl⟩; exact hX
        · intro hadj; exact ⟨B i, hB_in i, hadj, rfl⟩
      · intro X₁ _ X₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro i h1 h2
        exact hne (Subtype.ext ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2))
    simp only [lam, div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum]
    change ((∑ X ∈ (Finset.univ : Finset { B : Digraph V // B ∈ ℬ }).filter (fun X ↦ X.1.Adj u v),
      (Finset.univ.filter fun i : Fin M ↦ B i = X.1).card : ℕ) : ℝ) * (M : ℝ)⁻¹ ≤ (x (u, v) : ℝ)
    rw [hsum_adj, ← div_eq_mul_inv, div_le_iff₀ hM_real_pos]
    have h1 : ((Finset.univ.filter fun i : Fin M ↦ (B i).Adj u v).card : ℝ) ≤ (cap (u, v) : ℝ) := by
      exact_mod_cast hB_cap u v
    have h2 := hcap_le u v
    linarith
  · intro v
    by_cases hvr : v = r
    · subst v
      rw [rootConnectivity_self]
      have hall : (Finset.univ : Finset { B : Digraph V // B ∈ ℬ }).filter
          (fun X ↦ r ∈ branchingVerts r X.1) = Finset.univ := by
        ext X; simp [root_mem_branchingVerts]
      change (1 : ℝ) ≤ ∑ X ∈ (Finset.univ : Finset { B : Digraph V // B ∈ ℬ }).filter
        (fun X ↦ r ∈ branchingVerts r X.1), lam X
      rw [hall, hsum_lam_eq_one]
    · have hsum_cov : ∑ X ∈ (Finset.univ : Finset { B : Digraph V // B ∈ ℬ }).filter
          (fun X ↦ v ∈ branchingVerts r X.1),
          (Finset.univ.filter fun i : Fin M ↦ B i = X.1).card =
          (Finset.univ.filter fun i : Fin M ↦ v ∈ branchingVerts r (B i)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext i
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
            Subtype.exists]
          constructor
          · rintro ⟨X, _, hX, rfl⟩; exact hX
          · intro hmem; exact ⟨B i, hB_in i, hmem, rfl⟩
        · intro X₁ _ X₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro i h1 h2
          exact hne (Subtype.ext
            ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2))
      change rootConnectivity D r (fun p ↦ (x p : ℝ)) v ≤
        ∑ X ∈ (Finset.univ : Finset { B : Digraph V // B ∈ ℬ }).filter
          (fun X ↦ v ∈ branchingVerts r X.1), lam X
      simp only [lam, div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum]
      rw [hsum_cov, ← div_eq_mul_inv, le_div_iff₀ hM_real_pos]
      have hge1 : (connNat cap r v : ℝ) ≤
          ((Finset.univ.filter fun i : Fin M ↦ v ∈ branchingVerts r (B i)).card : ℝ) := by
        exact_mod_cast hB_cov v hvr
      obtain ⟨S, hvS, hrS, hSmin⟩ := exists_min_cut_connNat cap hvr
      have hle_rc : rootConnectivity D r (fun p ↦ (x p : ℝ)) v ≤ inCutSum D (fun p ↦ (x p : ℝ)) S :=
        rootConnectivity_le_inCutSum _ hvS hrS
      have hmul : rootConnectivity D r (fun p ↦ (x p : ℝ)) v * (M : ℝ) ≤ (connNat cap r v : ℝ) := by
        rw [← hSmin, hcap_inCut]
        nlinarith
      exact hmul.trans hge1

end RationalAndRealDecomposition

section RationalApprox

/-- Any rational-coefficient linear inequality system `A *ᵥ y ≤ b` admitting a real solution also
admits a rational solution (immediate 10-line corollary of Farkas's Lemma over `ℚ`). -/
private theorem exists_rat_mulVec_le_of_real {ι κ : Type*} [Finite ι] [Fintype κ]
    (A : Matrix ι κ ℚ) (b : ι → ℚ)
    (hx : ∃ x : κ → ℝ, (A.map (Rat.cast : ℚ → ℝ)) *ᵥ x ≤ fun i ↦ (b i : ℝ)) :
    ∃ q : κ → ℚ, A *ᵥ q ≤ b := by
  have : Fintype ι := Fintype.ofFinite ι
  by_contra hno
  obtain ⟨y, hy0, hyA, hyb⟩ := (Matrix.not_exists_mulVec_le_iff A b).1 hno
  obtain ⟨x, hAx⟩ := hx
  have h1 : (∑ i : ι, (y i : ℝ) * ((A.map (Rat.cast : ℚ → ℝ)) *ᵥ x) i) ≤
      ∑ i : ι, (y i : ℝ) * (b i : ℝ) :=
    Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (hAx i) (by exact_mod_cast hy0 i)
  have hLHS : (∑ i : ι, (y i : ℝ) * ((A.map (Rat.cast : ℚ → ℝ)) *ᵥ x) i) = 0 := by
    calc
      _ = ∑ i : ι, ∑ j : κ, (y i : ℝ) * ((A i j : ℝ) * x j) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [Matrix.mulVec, dotProduct, Finset.mul_sum]
      _ = ∑ j : κ, (∑ i : ι, (y i : ℝ) * (A i j : ℝ)) * x j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ j : κ, (0 : ℝ) * x j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hj : (y ᵥ* A) j = 0 := congrFun hyA j
          have hjR : ∑ i : ι, (y i : ℝ) * (A i j : ℝ) = 0 := by
            simpa [Matrix.vecMul, dotProduct] using congrArg (Rat.cast : ℚ → ℝ) hj
          rw [hjR]
      _ = 0 := by simp
  have hRHS : (∑ i : ι, (y i : ℝ) * (b i : ℝ)) < 0 := by
    simpa [dotProduct] using (Rat.cast_lt (K := ℝ)).2 hyb
  linarith

/-- Any real `r`-preflow `x` can be approximated within any `ε > 0` by a rational `r`-preflow. -/
private theorem exists_rat_preflow_approx {V : Type*} [Fintype V] {D : Digraph V} {r : V}
    {x : V × V → ℝ} (hpref : IsPreflow D r x) {ε : ℚ} (hε : 0 < ε) :
    ∃ q : V × V → ℚ,
      (∀ p, 0 ≤ q p) ∧ (∀ p, ¬ D.Adj p.1 p.2 → q p = 0) ∧
      (∀ v, v ≠ r → outDegSum D (fun p ↦ (q p : ℝ)) v ≤ inDegSum D (fun p ↦ (q p : ℝ)) v) ∧
      (∀ p, |(q p : ℝ) - x p| ≤ (ε : ℝ)) := by
  classical
  have hεR : (0 : ℝ) < (ε : ℝ) / 2 := by
    have : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
    linarith
  have hex_c : ∀ p : V × V, ∃ r₀ : ℚ, x p - (ε : ℝ) / 2 < (r₀ : ℝ) ∧ (r₀ : ℝ) < x p + (ε : ℝ) / 2 :=
    fun p ↦ exists_rat_btwn (by linarith)
  let c₀ : V × V → ℚ := fun p ↦ (hex_c p).choose
  let ι := (V × V) ⊕ (V × V) ⊕ (V × V) ⊕ (V × V) ⊕ V
  let A : Matrix ι (V × V) ℚ := fun row col ↦
    match row with
    | Sum.inl p => if col = p then -1 else 0
    | Sum.inr (Sum.inl p) => if ¬ D.Adj p.1 p.2 ∧ col = p then 1 else 0
    | Sum.inr (Sum.inr (Sum.inl p)) => if col = p then 1 else 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl p))) => if col = p then -1 else 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr v))) =>
      if v ≠ r ∧ D.Adj col.1 col.2 then
        (if col.1 = v ∧ col.2 ≠ v then 1 else 0) - (if col.1 ≠ v ∧ col.2 = v then 1 else 0)
      else 0
  let b : ι → ℚ := fun row ↦
    match row with
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr (Sum.inl p)) => c₀ p + ε / 2
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl p))) => -(c₀ p - ε / 2)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => 0
  have hmv : ∀ (f : V × V → ℝ) (row : ι),
      ((A.map (Rat.cast : ℚ → ℝ)) *ᵥ f) row = ∑ col : V × V, (A row col : ℝ) * f col := by
    intro f row
    simp [Matrix.mulVec, dotProduct]
  have hrow5 : ∀ (f : V × V → ℝ) (v : V), v ≠ r →
      ((A.map (Rat.cast : ℚ → ℝ)) *ᵥ f) (Sum.inr (Sum.inr (Sum.inr (Sum.inr v)))) =
        outDegSum D f v - inDegSum D f v := by
    intro f v hvr
    rw [hmv, outDegSum_eq, inDegSum_eq, outCutSum_eq_sum, inCutSum_eq_sum,
      Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp only [A]
    by_cases hD : D.Adj p.1 p.2
    · by_cases h1 : p.1 = v <;> by_cases h2 : p.2 = v <;> simp_all
    · simp [hvr, hD]
  have hreal : (A.map (Rat.cast : ℚ → ℝ)) *ᵥ x ≤ fun i ↦ (b i : ℝ) := by
    intro row
    rcases row with p | p | p | p | v
    · rw [hmv, Finset.sum_eq_single p]
      · simp [A, b]; linarith [hpref.nonneg p]
      · intro col _ hne; simp [A, hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [hmv]
      by_cases hD : D.Adj p.1 p.2
      · simp [A, b, hD]
      · rw [Finset.sum_eq_single p]
        · simp [A, b, hD, hpref.support p hD]
        · intro col _ hne; simp [A, hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [hmv, Finset.sum_eq_single p]
      · simp only [A, b, ↓reduceIte, Rat.cast_one, one_mul, Rat.cast_add, Rat.cast_div,
          Rat.cast_ofNat]
        linarith [(hex_c p).choose_spec.1]
      · intro col _ hne; simp [A, hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [hmv, Finset.sum_eq_single p]
      · simp only [A, b, ↓reduceIte, Rat.cast_neg, Rat.cast_one, neg_mul, one_mul, Rat.cast_sub,
          Rat.cast_div, Rat.cast_ofNat]
        linarith [(hex_c p).choose_spec.2]
      · intro col _ hne; simp [A, hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · by_cases hvr : v = r
      · subst hvr; rw [hmv]; simp [A, b]
      · rw [hrow5 x v hvr]
        simp only [b, Rat.cast_zero, sub_nonpos]
        exact hpref.excess v hvr
  obtain ⟨q, hAq⟩ := exists_rat_mulVec_le_of_real A b ⟨x, hreal⟩
  have hAqR : ∀ row, ((A.map (Rat.cast : ℚ → ℝ)) *ᵥ fun p ↦ (q p : ℝ)) row ≤ (b row : ℝ) := by
    intro row
    have h1 := (Rat.cast_le (K := ℝ)).2 (hAq row)
    simpa [Matrix.mulVec, dotProduct] using h1
  refine ⟨q, ?_, ?_, ?_, ?_⟩
  · intro p
    have h1 := hAq (Sum.inl p)
    simp only [Matrix.mulVec, dotProduct, A, b] at h1
    rw [Finset.sum_eq_single p] at h1
    · simp at h1; linarith
    · intro col _ hne; simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro p hnotD
    have h1 := hAq (Sum.inr (Sum.inl p))
    have h0 : 0 ≤ q p := by
      have h' := hAq (Sum.inl p)
      simp only [Matrix.mulVec, dotProduct, A, b] at h'
      rw [Finset.sum_eq_single p] at h'
      · simp at h'; linarith
      · intro col _ hne; simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp only [Matrix.mulVec, dotProduct, A, b] at h1
    rw [Finset.sum_eq_single p] at h1
    · simp [hnotD] at h1; linarith
    · intro col _ hne; simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro v hvr
    have h1 := hAqR (Sum.inr (Sum.inr (Sum.inr (Sum.inr v))))
    rw [hrow5 _ v hvr] at h1
    simp only [b, Rat.cast_zero, sub_nonpos] at h1
    exact h1
  · intro p
    have h1 := hAqR (Sum.inr (Sum.inr (Sum.inl p)))
    have h2 := hAqR (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))
    rw [hmv] at h1 h2
    rw [Finset.sum_eq_single p] at h1 h2
    · simp only [A, b, ↓reduceIte, Rat.cast_one, one_mul, Rat.cast_add, Rat.cast_div,
        Rat.cast_ofNat] at h1
      simp only [A, b, ↓reduceIte, Rat.cast_neg, Rat.cast_one, neg_mul, one_mul, Rat.cast_sub,
        Rat.cast_div, Rat.cast_ofNat] at h2
      have hc1 := (hex_c p).choose_spec.1
      have hc2 := (hex_c p).choose_spec.2
      rw [abs_le]
      constructor <;> linarith
    · intro col _ hne; simp [A, hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
    · intro col _ hne; simp [A, hne]
    · intro h; exact (h (Finset.mem_univ _)).elim

end RationalApprox

section MainRealDecomposition

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Theorem 4 (`thm:bj`, `main.tex:179-182`)**: For any finite digraph `D`, root `r : V`, and
real `r`-preflow `x` whose `r`-`v` connectivities satisfy `rootConnectivity D r x v ≤ 1` for all
`v ≠ r`, there exist `r`-branchings `B₁, ..., B_q` and convex weights `λ₁, ..., λ_q ≥ 0` summing
to `1` such that `∑_{i : a ∈ B_i} λ_i ≤ x a` for every arc `a` and
`∑_{i : v ∈ V(B_i)} λ_i ≥ rootConnectivity D r x v` for every vertex `v`. -/
theorem exists_branching_decomposition_of_preflow {D : Digraph V} {r : V} {x : V × V → ℝ}
    (hpref : IsPreflow D r x) (hbound : ∀ v, v ≠ r → rootConnectivity D r x v ≤ 1) :
    ∃ (q : ℕ) (B : Fin q → Digraph V) (lam : Fin q → ℝ),
      (∀ i, IsRootedBranching D r (B i)) ∧
      (∀ i, 0 ≤ lam i) ∧ (∑ i : Fin q, lam i = 1) ∧
      (∀ u v, (∑ i ∈ @Finset.filter _ (fun i ↦ (B i).Adj u v) (Classical.decPred _)
        (Finset.univ : Finset (Fin q)), lam i) ≤ x (u, v)) ∧
      (∀ v, rootConnectivity D r x v ≤
        ∑ i ∈ (Finset.univ : Finset (Fin q)).filter (fun i ↦ v ∈ branchingVerts r (B i)),
          lam i) := by
  classical
  let ℬ : Finset (Digraph V) := Finset.univ.filter fun B ↦ IsRootedBranching D r B
  let ι := { B : Digraph V // B ∈ ℬ }
  -- Approximate `x` by rational `r`-preflows `q_n` within `1 / (n + 1)`, scale to keep `z ≤ 1`!
  let N : ℕ := Fintype.card (V × V) + 1
  have hN_pos : (0 : ℚ) < (N : ℚ) := by positivity
  have hex_seq : ∀ n : ℕ, ∃ (qn : V × V → ℚ) (lamn : ι → ℝ),
      (∀ p, |(qn p : ℝ) - x p| ≤ (1 : ℝ) / ((n : ℝ) + 1)) ∧
      (∀ B, 0 ≤ lamn B) ∧ (∑ B : ι, lamn B = 1) ∧
      (∀ u v, (∑ B ∈ (Finset.univ : Finset ι).filter (fun B ↦ B.1.Adj u v), lamn B) ≤
        ((1 : ℚ) / (1 + (N : ℚ) / ((n : ℚ) + 1)) : ℝ) * (qn (u, v) : ℝ)) ∧
      (∀ v, v ≠ r →
        ((1 : ℚ) / (1 + (N : ℚ) / ((n : ℚ) + 1)) : ℝ) *
          (rootConnectivity D r x v - (N : ℝ) / ((n : ℝ) + 1)) ≤
        ∑ B ∈ (Finset.univ : Finset ι).filter (fun B ↦ v ∈ branchingVerts r B.1), lamn B) := by
    intro n
    let ε : ℚ := 1 / ((n : ℚ) + 1)
    have hε : 0 < ε := by positivity
    obtain ⟨qn, hqn_nn, hqn_supp, hqn_pref, hqn_approx⟩ := exists_rat_preflow_approx hpref hε
    let s : ℚ := 1 / (1 + (N : ℚ) * ε)
    have hs_pos : 0 < s := by positivity
    have hs_posR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
    let qn' : V × V → ℚ := fun p ↦ s * qn p
    -- Compare `inCutSum` of `qn` and `x`!
    have hcut_diff : ∀ S : Finset V,
        |inCutSum D (fun p ↦ (qn p : ℝ)) S - inCutSum D x S| ≤ (N : ℝ) * (ε : ℝ) := by
      intro S
      rw [inCutSum_eq_sum, inCutSum_eq_sum, ← Finset.sum_sub_distrib]
      have h1 := Finset.abs_sum_le_sum_abs
        (fun p : V × V ↦ (qn p : ℝ) - x p)
        ((Finset.univ : Finset (V × V)).filter (fun p ↦ D.Adj p.1 p.2 ∧ p.1 ∉ S ∧ p.2 ∈ S))
      have h2 : ∑ p ∈ (Finset.univ : Finset (V × V)).filter
          (fun p ↦ D.Adj p.1 p.2 ∧ p.1 ∉ S ∧ p.2 ∈ S), |(qn p : ℝ) - x p| ≤
          ∑ _p ∈ (Finset.univ : Finset (V × V)).filter
            (fun p ↦ D.Adj p.1 p.2 ∧ p.1 ∉ S ∧ p.2 ∈ S), (ε : ℝ) :=
        Finset.sum_le_sum fun p _ ↦ hqn_approx p
      have hcard : (((Finset.univ : Finset (V × V)).filter
          (fun p ↦ D.Adj p.1 p.2 ∧ p.1 ∉ S ∧ p.2 ∈ S)).card : ℝ) ≤ (N : ℝ) := by
        have hc : ((Finset.univ : Finset (V × V)).filter
            (fun p ↦ D.Adj p.1 p.2 ∧ p.1 ∉ S ∧ p.2 ∈ S)).card ≤ Fintype.card (V × V) := by
          simpa using Finset.card_filter_le (Finset.univ : Finset (V × V)) _
        exact_mod_cast (hc.trans (Nat.le_succ _))
      have h3 : (∑ _p ∈ (Finset.univ : Finset (V × V)).filter
          (fun p ↦ D.Adj p.1 p.2 ∧ p.1 ∉ S ∧ p.2 ∈ S), (ε : ℝ)) ≤ (N : ℝ) * (ε : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard (by exact_mod_cast hε.le)
      exact h1.trans (h2.trans h3)
    have hcut_scale : ∀ S : Finset V,
        inCutSum D (fun p ↦ (qn' p : ℝ)) S = (s : ℝ) * inCutSum D (fun p ↦ (qn p : ℝ)) S := by
      intro S
      rw [inCutSum_eq_sum, inCutSum_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ by simp [qn']
    have hqn'_pref : ∀ v, v ≠ r →
        outDegSum D (fun p ↦ (qn' p : ℝ)) v ≤ inDegSum D (fun p ↦ (qn' p : ℝ)) v := by
      intro v hvr
      rw [outDegSum_eq, inDegSum_eq, outCutSum_eq_sum, inCutSum_eq_sum]
      have hout : ∑ p ∈ (Finset.univ : Finset (V × V)).filter
          (fun p ↦ D.Adj p.1 p.2 ∧ p.1 ∈ ({v} : Finset V) ∧ p.2 ∉ ({v} : Finset V)), (qn' p : ℝ) =
          (s : ℝ) * outDegSum D (fun p ↦ (qn p : ℝ)) v := by
        rw [outDegSum_eq, outCutSum_eq_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ by simp [qn']
      have hin : ∑ p ∈ (Finset.univ : Finset (V × V)).filter
          (fun p ↦ D.Adj p.1 p.2 ∧ p.1 ∉ ({v} : Finset V) ∧ p.2 ∈ ({v} : Finset V)), (qn' p : ℝ) =
          (s : ℝ) * inDegSum D (fun p ↦ (qn p : ℝ)) v := by
        rw [inDegSum_eq, inCutSum_eq_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ by simp [qn']
      rw [hout, hin]
      exact mul_le_mul_of_nonneg_left (hqn_pref v hvr) hs_posR.le
    have hqn'_bound : ∀ v, v ≠ r → rootConnectivity D r (fun p ↦ (qn' p : ℝ)) v ≤ 1 := by
      intro v hvr
      obtain ⟨S, hvS, hrS, hSmin⟩ := exists_min_cut_rootConnectivity (D := D) hvr x
      have hle := rootConnectivity_le_inCutSum (D := D) (fun p ↦ (qn' p : ℝ)) hvS hrS
      rw [hcut_scale] at hle
      have hdiff := (abs_le.1 (hcut_diff S)).2
      have hcut_qn : inCutSum D (fun p ↦ (qn p : ℝ)) S ≤ 1 + (N : ℝ) * (ε : ℝ) := by
        linarith [hbound v hvr]
      have hs_mul : (s : ℝ) * (1 + (N : ℝ) * (ε : ℝ)) = 1 := by
        have hpos : (0 : ℝ) < 1 + (N : ℝ) * (ε : ℝ) := by positivity
        simp only [s, Rat.cast_div, Rat.cast_one, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast]
        field_simp [hpos.ne']
      calc
        rootConnectivity D r (fun p ↦ (qn' p : ℝ)) v
          ≤ (s : ℝ) * inCutSum D (fun p ↦ (qn p : ℝ)) S := hle
        _ ≤ (s : ℝ) * (1 + (N : ℝ) * (ε : ℝ)) := mul_le_mul_of_nonneg_left hcut_qn hs_posR.le
        _ = 1 := hs_mul
    obtain ⟨lamn, hlam_nn, hlam_sum, hlam_cap, hlam_cov⟩ := bjfj_rat ℬ (by simp [ℬ])
      (fun p ↦ mul_nonneg hs_pos.le (hqn_nn p))
      (fun p h ↦ by simp [hqn_supp p h])
      hqn'_pref hqn'_bound
    have hs_eq : (s : ℝ) = ((1 : ℚ) / (1 + (N : ℚ) / ((n : ℚ) + 1)) : ℝ) := by
      simp only [s, ε, mul_one_div, Rat.cast_div, Rat.cast_one, Rat.cast_add, Rat.cast_natCast]
    have hNε_eq : (N : ℝ) * (ε : ℝ) = (N : ℝ) / ((n : ℝ) + 1) := by
      simp only [ε, Rat.cast_div, Rat.cast_one, Rat.cast_add, Rat.cast_natCast, mul_one_div]
    refine ⟨qn, lamn, ?_, hlam_nn, hlam_sum, ?_, ?_⟩
    · intro p
      simpa [ε, Rat.cast_div, Rat.cast_one, Rat.cast_add, Rat.cast_natCast] using hqn_approx p
    · intro u v
      have h1 : (∑ B ∈ (Finset.univ : Finset ι).filter (fun B ↦ B.1.Adj u v), lamn B) ≤
          (s : ℝ) * (qn (u, v) : ℝ) := by
        have h0 := hlam_cap u v
        rw [Rat.cast_mul] at h0
        exact h0
      rwa [hs_eq] at h1
    · intro v hvr
      have hge : (s : ℝ) * (rootConnectivity D r x v - (N : ℝ) * (ε : ℝ)) ≤
          rootConnectivity D r (fun p ↦ (qn' p : ℝ)) v := by
        rw [le_rootConnectivity_iff hvr]
        intro S hvS hrS
        rw [hcut_scale]
        have h1 := rootConnectivity_le_inCutSum (D := D) x hvS hrS
        have h2 := (abs_le.1 (hcut_diff S)).1
        have h3 : rootConnectivity D r x v - (N : ℝ) * (ε : ℝ) ≤
            inCutSum D (fun p ↦ (qn p : ℝ)) S := by linarith
        exact mul_le_mul_of_nonneg_left h3 hs_posR.le
      have hres : (s : ℝ) * (rootConnectivity D r x v - (N : ℝ) * (ε : ℝ)) ≤
          ∑ B ∈ (Finset.univ : Finset ι).filter (fun B ↦ v ∈ branchingVerts r B.1), lamn B :=
        hge.trans (hlam_cov v)
      rwa [hs_eq, hNε_eq] at hres
  -- Extract a convergent subsequence in the compact hypercube `[0, 1]^ι`!
  let qSeq : ℕ → V × V → ℚ := fun n ↦ (hex_seq n).choose
  let lamSeq : ℕ → ι → ℝ := fun n ↦ (hex_seq n).choose_spec.choose
  have hlam_mem : ∀ n, lamSeq n ∈ Set.pi Set.univ (fun _ : ι ↦ Set.Icc (0 : ℝ) 1) := by
    intro n B _
    have hnn := (hex_seq n).choose_spec.choose_spec.2.1
    have hsum := (hex_seq n).choose_spec.choose_spec.2.2.1
    refine ⟨hnn B, ?_⟩
    have hle := Finset.single_le_sum (f := lamSeq n) (fun X _ ↦ hnn X) (Finset.mem_univ B)
    linarith
  have hcomp : IsCompact (Set.pi Set.univ (fun _ : ι ↦ Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨lamStar, hlamStar_box, φ, hφ_mono, hφ_tendsto⟩ := hcomp.tendsto_subseq hlam_mem
  have hlamStar_nn : ∀ B, 0 ≤ lamStar B := fun B ↦ (hlamStar_box B (Set.mem_univ B)).1
  have hlamStar_sum : ∑ B : ι, lamStar B = 1 := by
    have h1 : Tendsto (fun n ↦ ∑ B : ι, lamSeq (φ n) B) atTop (𝓝 (∑ B : ι, lamStar B)) :=
      tendsto_finset_sum_real _ fun B _ ↦ (tendsto_pi_nhds.1 hφ_tendsto) B
    have h2 : Tendsto (fun n ↦ ∑ B : ι, lamSeq (φ n) B) atTop (𝓝 (1 : ℝ)) := by
      have heq : (fun n ↦ ∑ B : ι, lamSeq (φ n) B) = fun _ ↦ (1 : ℝ) := by
        ext n; exact (hex_seq (φ n)).choose_spec.choose_spec.2.2.1
      rw [heq]; exact tendsto_const_nhds
    exact tendsto_nhds_unique h1 h2
  have hφ_atTop : Tendsto φ atTop atTop := hφ_mono.tendsto_atTop
  have hinv_zero : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((φ n : ℝ) + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact h1.comp hφ_atTop
  have hNinv_zero : Tendsto (fun n : ℕ ↦ (N : ℝ) / ((φ n : ℝ) + 1)) atTop (𝓝 0) := by
    have h := hinv_zero.const_mul (N : ℝ)
    have heq : (fun n : ℕ ↦ (N : ℝ) * ((1 : ℝ) / ((φ n : ℝ) + 1))) =
        fun n : ℕ ↦ (N : ℝ) / ((φ n : ℝ) + 1) := by ext n; ring
    rw [heq, mul_zero] at h
    exact h
  have hs_one : Tendsto (fun n : ℕ ↦ ((1 : ℚ) / (1 + (N : ℚ) / ((φ n : ℚ) +
    1)) : ℝ)) atTop (𝓝 1) := by
    have heq : (fun n : ℕ ↦ ((1 : ℚ) / (1 + (N : ℚ) / ((φ n : ℚ) + 1)) : ℝ)) =
        fun n : ℕ ↦ (1 : ℝ) / (1 + (N : ℝ) / ((φ n : ℝ) + 1)) := by
      ext n; push_cast; rfl
    rw [heq]
    have hden : Tendsto (fun n : ℕ ↦ 1 + (N : ℝ) / ((φ n : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add hNinv_zero
    rw [add_zero] at hden
    have hdiv := (tendsto_const_nhds (x := (1 : ℝ))).div hden one_ne_zero
    rw [div_one] at hdiv
    exact hdiv
  -- Package `lamStar` over `Fin (Fintype.card ι)`!
  let eι : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, fun i ↦ (eι i).1, fun i ↦ lamStar (eι i),
    fun i ↦ (Finset.mem_filter.1 (eι i).2).2,
    fun i ↦ hlamStar_nn (eι i),
    by rw [Fintype.sum_equiv eι _ lamStar (fun _ ↦ rfl)]; exact hlamStar_sum, ?_, ?_⟩
  · intro u v
    have hsum_eq : (∑ i ∈ (Finset.univ : Finset (Fin (Fintype.card ι))).filter
        (fun i ↦ (eι i).1.Adj u v), lamStar (eι i)) =
        ∑ B ∈ (Finset.univ : Finset ι).filter (fun B ↦ B.1.Adj u v), lamStar B := by
      refine Finset.sum_bij (fun i _ ↦ eι i)
        (fun i hi ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2⟩)
        (fun _ _ _ _ h ↦ eι.injective h)
        (fun B hB ↦ ⟨eι.symm B, Finset.mem_filter.2 ⟨Finset.mem_univ _,
          by simpa using (Finset.mem_filter.1 hB).2⟩, eι.apply_symm_apply B⟩)
        (fun _ _ ↦ rfl)
    rw [hsum_eq]
    have hLHS_t : Tendsto (fun n ↦ ∑ B ∈ (Finset.univ : Finset ι).filter (fun B ↦ B.1.Adj u v),
        lamSeq (φ n) B) atTop
        (𝓝 (∑ B ∈ (Finset.univ : Finset ι).filter (fun B ↦ B.1.Adj u v), lamStar B)) :=
      tendsto_finset_sum_real _ fun B _ ↦ (tendsto_pi_nhds.1 hφ_tendsto) B
    have hq_t : Tendsto (fun n ↦ (qSeq (φ n) (u, v) : ℝ)) atTop (𝓝 (x (u, v))) := by
      rw [Metric.tendsto_nhds]
      intro δ hδ
      have hev := (Metric.tendsto_nhds.1 hinv_zero) δ hδ
      refine hev.mono fun n hn ↦ ?_
      have h1 := (hex_seq (φ n)).choose_spec.choose_spec.1 (u, v)
      have hpos : (0 : ℝ) < (φ n : ℝ) + 1 := by positivity
      have h2 : (1 : ℝ) / ((φ n : ℝ) + 1) < δ := by
        simpa [Real.dist_eq, abs_of_pos hpos] using hn
      rw [Real.dist_eq]
      exact h1.trans_lt h2
    have hRHS_t : Tendsto (fun n ↦ ((1 : ℚ) / (1 + (N : ℚ) / ((φ n : ℚ) + 1)) : ℝ) *
        (qSeq (φ n) (u, v) : ℝ)) atTop (𝓝 (x (u, v))) := by
      simpa using hs_one.mul hq_t
    exact le_of_tendsto_of_tendsto hLHS_t hRHS_t
      (Eventually.of_forall fun n ↦ (hex_seq (φ n)).choose_spec.choose_spec.2.2.2.1 u v)
  · intro v
    have hsum_eq : (∑ i ∈ (Finset.univ : Finset (Fin (Fintype.card ι))).filter
        (fun i ↦ v ∈ branchingVerts r (eι i).1), lamStar (eι i)) =
        ∑ B ∈ (Finset.univ : Finset ι).filter (fun B ↦ v ∈ branchingVerts r B.1), lamStar B := by
      refine Finset.sum_bij (fun i _ ↦ eι i)
        (fun i hi ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2⟩)
        (fun _ _ _ _ h ↦ eι.injective h)
        (fun B hB ↦ ⟨eι.symm B, Finset.mem_filter.2 ⟨Finset.mem_univ _,
          by simpa using (Finset.mem_filter.1 hB).2⟩, eι.apply_symm_apply B⟩)
        (fun _ _ ↦ rfl)
    rw [hsum_eq]
    by_cases hvr : v = r
    · subst v
      rw [rootConnectivity_self]
      have hall : (Finset.univ : Finset ι).filter (fun B ↦ r ∈ branchingVerts r B.1) =
        Finset.univ := by
        ext B; simp [root_mem_branchingVerts]
      rw [hall, hlamStar_sum]
    · have hRHS_t : Tendsto (fun n ↦ ∑ B ∈ (Finset.univ : Finset ι).filter
          (fun B ↦ v ∈ branchingVerts r B.1), lamSeq (φ n) B) atTop
          (𝓝 (∑ B ∈ (Finset.univ : Finset ι).filter (fun B ↦ v ∈ branchingVerts r B.1),
            lamStar B)) :=
        tendsto_finset_sum_real _ fun B _ ↦ (tendsto_pi_nhds.1 hφ_tendsto) B
      have hLHS_t : Tendsto (fun n ↦ ((1 : ℚ) / (1 + (N : ℚ) / ((φ n : ℚ) + 1)) : ℝ) *
          (rootConnectivity D r x v - (N : ℝ) / ((φ n : ℝ) + 1))) atTop
          (𝓝 (rootConnectivity D r x v)) := by
        have hsub : Tendsto (fun n ↦ rootConnectivity D r x v - (N : ℝ) / ((φ n : ℝ) + 1)) atTop
            (𝓝 (rootConnectivity D r x v - 0)) := tendsto_const_nhds.sub hNinv_zero
        rw [sub_zero] at hsub
        simpa using hs_one.mul hsub
      exact le_of_tendsto_of_tendsto hLHS_t hRHS_t
        (Eventually.of_forall fun n ↦ (hex_seq (φ n)).choose_spec.choose_spec.2.2.2.2 v hvr)

/-- **Counterexample for literal Theorem 4 (`thm:bj`, `main.tex:180-182`) without `z_v ≤ 1`**:
On 2 vertices with arc `(0, 1)` of capacity `x (0, 1) = 2`, `x` is a valid `0`-preflow with
connectivity `z_1 = 2`, yet no convex combination of `0`-branchings (`∑ λ_i = 1`) can cover
vertex `1` with total weight `≥ 2`. -/
theorem thm_bj_false_without_unit_connectivity_bound :
    let D : Digraph (Fin 2) := bidirectedComplete (Fin 2)
    let r : Fin 2 := 0
    let x : Fin 2 × Fin 2 → ℝ := fun p ↦ if p = (0, 1) then 2 else 0
    IsPreflow D r x ∧ rootConnectivity D r x 1 = 2 ∧
      ¬ ∃ (q : ℕ) (B : Fin q → Digraph (Fin 2)) (lam : Fin q → ℝ),
        (∀ i, 0 ≤ lam i) ∧ (∑ i : Fin q, lam i = 1) ∧
        rootConnectivity D r x 1 ≤
          ∑ i ∈ (Finset.univ : Finset (Fin q)).filter
              (fun i ↦ (1 : Fin 2) ∈ branchingVerts r (B i)),
            lam i := by
  intro D r x
  classical
  have hpref : IsPreflow D r x := by
    refine ⟨fun p ↦ by dsimp [x]; split_ifs <;> norm_num,
      fun p hnot ↦ by
        dsimp [x]
        split_ifs with hp
        · subst hp; exact (hnot (by simp [D, bidirectedComplete_adj])).elim
        · rfl, ?_⟩
    intro v hvr
    have hv1 : v = 1 := by fin_cases v <;> [exact (hvr rfl).elim; rfl]
    subst hv1
    rw [outDegSum_eq, inDegSum_eq, outCutSum_eq_sum, inCutSum_eq_sum]
    have hout0 : ∑ p ∈ (Finset.univ : Finset (Fin 2 × Fin 2)).filter
        (fun p ↦ D.Adj p.1 p.2 ∧ p.1 ∈ ({1} : Finset (Fin 2)) ∧ p.2 ∉ ({1} : Finset (Fin 2))),
        x p = 0 := Finset.sum_eq_zero fun p hp ↦ by
      have h := (Finset.mem_filter.1 hp).2.2.1
      simp only [Finset.mem_singleton] at h
      have hne : p ≠ (0, 1) := fun heq ↦ by rw [heq] at h; exact absurd h (by decide)
      simp [x, hne]
    rw [hout0]
    exact Finset.sum_nonneg fun p _ ↦ by dsimp [x]; split_ifs <;> norm_num
  have hconn : rootConnectivity D r x 1 = 2 := by
    apply le_antisymm
    · have hle := rootConnectivity_le_inCutSum (D := D) (r := r) (v := (1 : Fin 2)) x
        (S := {1}) (Finset.mem_singleton_self 1) (by decide)
      have hcut : inCutSum D x {1} = 2 := by
        rw [inCutSum_eq_sum, Finset.sum_eq_single (0, 1)]
        · simp [x]
        · intro p _ hne; simp [x, hne]
        · intro hnot
          exact (hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _,
            by simp [D, bidirectedComplete_adj], by decide, Finset.mem_singleton_self 1⟩)).elim
      linarith
    · rw [le_rootConnectivity_iff (by decide)]
      intro S h1S h0S
      rw [inCutSum_eq_sum]
      have hmem : ((0 : Fin 2), (1 : Fin 2)) ∈ (Finset.univ : Finset (Fin 2 × Fin 2)).filter
          (fun p ↦ D.Adj p.1 p.2 ∧ p.1 ∉ S ∧ p.2 ∈ S) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [D, bidirectedComplete_adj], h0S, h1S⟩
      have hle := Finset.single_le_sum (f := x)
        (fun p _ ↦ by dsimp [x]; split_ifs <;> norm_num) hmem
      have hx01 : x (0, 1) = 2 := by simp [x]
      linarith
  refine ⟨hpref, hconn, ?_⟩
  rintro ⟨q, B, lam, hnn, hsum, hcov⟩
  rw [hconn] at hcov
  have hle : ∑ i ∈ (Finset.univ : Finset (Fin q)).filter
      (fun i ↦ (1 : Fin 2) ∈ branchingVerts r (B i)), lam i ≤ ∑ i : Fin q, lam i :=
    Finset.sum_le_univ_sum_of_nonneg hnn
  linarith

end MainRealDecomposition

end Papers.arxiv_2405_12876
