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

public import Papers.arxiv_2405_12876.MatchingShrink

import Papers.arxiv_2405_12876.MatchingPolytope
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Edmonds–Johnson (1973) $T$-Join Polyhedron Integrality

Proves Edmonds–Johnson (1973) $T$-join polyhedron integrality (invoked in Lemma 6 / `lem:parity`,
`main.tex:350`) unconditionally under standard Lean axioms via a parity-preserving cluster expansion
reducing to Edmonds's (1965) Perfect Matching Polytope Theorem (`exists_pm_cost_le`).

## Main results

- `exists_oJoin_cost_le`: for any nonnegative symmetric edge weights `c`, vertex subset `O ⊆ V`,
  and fractional vector `y ≥ 0` with `y(δ(U)) ≥ 1` for every `O`-odd cut `U`, there exists a
  loopless `O`-join `J` with
  `sym2SetCost (Sym2.lift ⟨c, hc_symm⟩) J ≤ sym2VecCost (Sym2.lift ⟨c, hc_symm⟩) y`.
-/

public section

namespace Papers.arxiv_2405_12876

open scoped BigOperators

section TJoinIntegrality

private noncomputable def clusterXPair {V : Type*} [DecidableEq V] (k : V → ℕ) (d : V → ℝ)
    (y : Sym2 V → ℝ) (a b : Σ v : V, Fin (k v)) : ℝ :=
  if a.1 = b.1 then
    if a = b then 0 else (1 - d a.1 / (k a.1 : ℝ)) / ((k a.1 : ℝ) - 1)
  else
    y s(a.1, b.1) / ((k a.1 : ℝ) * (k b.1 : ℝ))

private theorem clusterXPair_symm {V : Type*} [DecidableEq V] (k : V → ℕ) (d : V → ℝ)
    (y : Sym2 V → ℝ) (a b : Σ v : V, Fin (k v)) :
    clusterXPair k d y a b = clusterXPair k d y b a := by
  rcases a with ⟨u, i⟩; rcases b with ⟨v, j⟩
  dsimp only [clusterXPair]
  by_cases huv : u = v
  · subst huv
    by_cases hij : i = j
    · subst hij; rfl
    · have hne : (⟨u, i⟩ : Σ v : V, Fin (k v)) ≠ ⟨u, j⟩ := fun h ↦ hij (by injection h)
      simp [hne, Ne.symm hne]
  · simp only [huv, Ne.symm huv, ↓reduceIte, Sym2.eq_swap, mul_comm]

private def clusterCPair {V : Type*} [DecidableEq V] (k : V → ℕ) (c : V → V → ℝ)
    (a b : Σ v : V, Fin (k v)) : ℝ :=
  if a.1 = b.1 then 0 else c a.1 b.1

private theorem clusterCPair_symm {V : Type*} [DecidableEq V] (k : V → ℕ) {c : V → V → ℝ}
    (hc_symm : ∀ u v, c u v = c v u) (a b : Σ v : V, Fin (k v)) :
    clusterCPair k c a b = clusterCPair k c b a := by
  dsimp only [clusterCPair]
  split_ifs with h1 h2 h2
  · rfl
  · exact (h2 h1.symm).elim
  · exact (h1 h2.symm).elim
  · exact hc_symm a.1 b.1

private theorem cluster_cut_eq_pairs {V : Type*} [Fintype V] [DecidableEq V] (k : V → ℕ)
    (d : V → ℝ) (y : Sym2 V → ℝ) (S : Finset (Σ v : V, Fin (k v))) :
    ∑ e ∈ (Finset.univ : Finset { e : Sym2 (Σ v : V, Fin (k v)) // ¬ e.IsDiag }).filter
        (fun e ↦ sym2CrossesBool S e.1 = true),
      Sym2.lift ⟨clusterXPair k d y, clusterXPair_symm k d y⟩ e.1 =
      ∑ a ∈ S, ∑ b ∈ Finset.univ \ S, clusterXPair k d y a b := by
  classical
  let V' := Σ v : V, Fin (k v)
  let E' := { e : Sym2 V' // ¬ e.IsDiag }
  have hprod : (∑ a ∈ S, ∑ b ∈ Finset.univ \ S, clusterXPair k d y a b) =
      ∑ p ∈ S ×ˢ (Finset.univ \ S), clusterXPair k d y p.1 p.2 :=
    (Finset.sum_product' S (Finset.univ \ S) (clusterXPair k d y)).symm
  rw [hprod]
  refine (Finset.sum_bij (fun p hp ↦
      (⟨s(p.1, p.2), by
        have ha := (Finset.mem_product.1 hp).1
        have hb := (Finset.mem_sdiff.1 (Finset.mem_product.1 hp).2).2
        have hne : p.1 ≠ p.2 := fun h ↦ hb (h ▸ ha)
        simp [Sym2.mk_isDiag_iff, hne]⟩ : E')) ?_ ?_ ?_ ?_).symm
  · intro p hp
    have ha := (Finset.mem_product.1 hp).1
    have hb := (Finset.mem_sdiff.1 (Finset.mem_product.1 hp).2).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (sym2CrossesBool_eq_true_iff S p.1 p.2).2 (Or.inl ⟨ha, hb⟩)⟩
  · intro p₁ hp₁ p₂ hp₂ hEq
    have ha₁ := (Finset.mem_product.1 hp₁).1
    have hb₁ := (Finset.mem_sdiff.1 (Finset.mem_product.1 hp₁).2).2
    have ha₂ := (Finset.mem_product.1 hp₂).1
    have hsym : s(p₁.1, p₁.2) = s(p₂.1, p₂.2) := congrArg Subtype.val hEq
    rcases Sym2.eq_iff.1 hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exact (hb₁ (h2 ▸ ha₂)).elim
  · intro ⟨e, hnd⟩ he
    have hcr : sym2CrossesBool S e = true := (Finset.mem_filter.1 he).2
    obtain ⟨a, b, hab⟩ := sym2_exists_eq e
    subst hab
    rw [sym2CrossesBool_eq_true_iff] at hcr
    rcases hcr with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨(a, b), Finset.mem_product.2 ⟨ha, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hb⟩⟩, rfl⟩
    · exact ⟨(b, a), Finset.mem_product.2 ⟨hb, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, ha⟩⟩,
        Subtype.ext Sym2.eq_swap⟩
  · intro _ _; rfl

private theorem cluster_sum_decomp {V : Type*} [Fintype V] [DecidableEq V] (k : V → ℕ)
    (d : V → ℝ) (y : Sym2 V → ℝ) (S : Finset (Σ v : V, Fin (k v))) :
    let s : V → ℕ := fun v ↦
      (Finset.univ.filter fun i : Fin (k v) ↦ (⟨v, i⟩ : Σ v : V, Fin (k v)) ∈ S).card
    ∑ a ∈ S, ∑ b ∈ Finset.univ \ S, clusterXPair k d y a b =
      ∑ u : V, ∑ w : V,
        if u = w then
          (s u : ℝ) * ((k u : ℝ) - (s u : ℝ)) * ((1 - d u / (k u : ℝ)) / ((k u : ℝ) - 1))
        else
          (s u : ℝ) * ((k w : ℝ) - (s w : ℝ)) * (y s(u, w) / ((k u : ℝ) * (k w : ℝ))) := by
  classical
  let V' := Σ v : V, Fin (k v)
  intro s
  have h1 : ∑ a ∈ S, ∑ b ∈ Finset.univ \ S, clusterXPair k d y a b =
      ∑ a : V', ∑ b : V', if a ∈ S ∧ b ∉ S then clusterXPair k d y a b else 0 := by
    have hS_eq : (Finset.univ : Finset V').filter (fun a ↦ a ∈ S) = S := by ext a; simp
    rw [← hS_eq, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : a ∈ S
    · simp only [ha, ↓reduceIte]
      rw [← Finset.sum_filter]
      congr 1; ext b; simp [ha]
    · simp [ha]
  rw [h1, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hinner : ∀ i : Fin (k u),
      (∑ b : V', if (⟨u, i⟩ : V') ∈ S ∧ b ∉ S then clusterXPair k d y ⟨u, i⟩ b else 0) =
      ∑ w : V, ∑ j : Fin (k w),
        if (⟨u, i⟩ : V') ∈ S ∧ (⟨w, j⟩ : V') ∉ S then clusterXPair k d y ⟨u, i⟩ ⟨w, j⟩ else 0 :=
    fun i ↦ Fintype.sum_sigma _
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hcard_in : ((Finset.univ.filter fun i : Fin (k u) ↦ (⟨u, i⟩ : V') ∈ S).card : ℝ) =
      (s u : ℝ) := rfl
  have hcard_out : ((Finset.univ.filter fun j : Fin (k w) ↦ (⟨w, j⟩ : V') ∉ S).card : ℝ) =
      (k w : ℝ) - (s w : ℝ) := by
    have hpart : (Finset.univ.filter fun j : Fin (k w) ↦ (⟨w, j⟩ : V') ∈ S).card +
        (Finset.univ.filter fun j : Fin (k w) ↦ (⟨w, j⟩ : V') ∉ S).card = k w := by
      have hdisj : Disjoint (Finset.univ.filter fun j : Fin (k w) ↦ (⟨w, j⟩ : V') ∈ S)
          (Finset.univ.filter fun j : Fin (k w) ↦ (⟨w, j⟩ : V') ∉ S) :=
        Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ h2 h1
      have hunion : (Finset.univ.filter fun j : Fin (k w) ↦ (⟨w, j⟩ : V') ∈ S) ∪
          (Finset.univ.filter fun j : Fin (k w) ↦ (⟨w, j⟩ : V') ∉ S) = Finset.univ := by
        ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
    have hcast : (s w : ℝ) +
        ((Finset.univ.filter fun j : Fin (k w) ↦ (⟨w, j⟩ : V') ∉ S).card : ℝ) = (k w : ℝ) := by
      exact_mod_cast hpart
    linarith
  by_cases huw : u = w
  · subst huw
    simp only [↓reduceIte]
    have heq_ij : ∑ i : Fin (k u), ∑ j : Fin (k u),
          (if (⟨u, i⟩ : V') ∈ S ∧ (⟨u, j⟩ : V') ∉ S then clusterXPair k d y ⟨u, i⟩ ⟨u, j⟩ else 0) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (k u) ↦ (⟨u, i⟩ : V') ∈ S),
          ∑ j ∈ Finset.univ.filter (fun j : Fin (k u) ↦ (⟨u, j⟩ : V') ∉ S),
            (1 - d u / (k u : ℝ)) / ((k u : ℝ) - 1) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : (⟨u, i⟩ : V') ∈ S
      · simp only [hi, true_and, ↓reduceIte, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : (⟨u, j⟩ : V') ∉ S
        · have hij : (⟨u, i⟩ : V') ≠ ⟨u, j⟩ := fun h ↦ hj (h ▸ hi)
          simp [hj, clusterXPair, hij]
        · simp [hj]
      · simp [hi]
    rw [heq_ij]
    simp only [Finset.sum_const, nsmul_eq_mul, hcard_in, hcard_out]
    ring
  · simp only [huw, ↓reduceIte]
    have heq_ij : ∑ i : Fin (k u), ∑ j : Fin (k w),
          (if (⟨u, i⟩ : V') ∈ S ∧ (⟨w, j⟩ : V') ∉ S then clusterXPair k d y ⟨u, i⟩ ⟨w, j⟩ else 0) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (k u) ↦ (⟨u, i⟩ : V') ∈ S),
          ∑ j ∈ Finset.univ.filter (fun j : Fin (k w) ↦ (⟨w, j⟩ : V') ∉ S),
            y s(u, w) / ((k u : ℝ) * (k w : ℝ)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : (⟨u, i⟩ : V') ∈ S
      · simp only [hi, true_and, ↓reduceIte, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : (⟨w, j⟩ : V') ∉ S
        · simp [hj, clusterXPair, huw]
        · simp [hj]
      · simp [hi]
    rw [heq_ij]
    simp only [Finset.sum_const, nsmul_eq_mul, hcard_in, hcard_out]
    ring

private theorem cluster_odd_cut_ge_one {V : Type*} [Fintype V] [DecidableEq V]
    {O : Finset V} {y : Sym2 V → ℝ} (hy_nn : ∀ e, 0 ≤ y e)
    (hy_cut : ∀ U : Finset V, Odd (U ∩ O).card → 1 ≤ sym2CutSum U y)
    {d : V → ℝ} (hd_eq : ∀ v, d v = ∑ u ∈ Finset.univ.erase v, y s(v, u))
    {k : V → ℕ} (hk_ge4 : ∀ v, 4 ≤ k v) (hk_bound : ∀ v, 4 * d v ≤ (k v : ℝ))
    (hk_parity : ∀ v, k v % 2 = if v ∈ O then 1 else 0)
    (S : Finset (Σ v : V, Fin (k v))) (hS_odd : Odd S.card) :
    1 ≤ ∑ a ∈ S, ∑ b ∈ Finset.univ \ S, clusterXPair k d y a b := by
  classical
  let V' := Σ v : V, Fin (k v)
  have hk_pos : ∀ v, (0 : ℝ) < (k v : ℝ) := fun v ↦ by
    have hk0 : 0 < k v := by have := hk_ge4 v; omega
    exact_mod_cast hk0
  have hk_sub_pos : ∀ v, (0 : ℝ) < (k v : ℝ) - 1 := fun v ↦ by
    have h4 : (4 : ℝ) ≤ (k v : ℝ) := by exact_mod_cast hk_ge4 v
    linarith
  let s : V → ℕ := fun v ↦ (Finset.univ.filter fun i : Fin (k v) ↦ (⟨v, i⟩ : V') ∈ S).card
  have hs_le : ∀ v, s v ≤ k v := fun v ↦ by
    simpa using Finset.card_filter_le (Finset.univ : Finset (Fin (k v))) _
  rw [cluster_sum_decomp k d y S]
  let term : V → V → ℝ := fun u w ↦
    if u = w then
      (s u : ℝ) * ((k u : ℝ) - (s u : ℝ)) * ((1 - d u / (k u : ℝ)) / ((k u : ℝ) - 1))
    else
      (s u : ℝ) * ((k w : ℝ) - (s w : ℝ)) * (y s(u, w) / ((k u : ℝ) * (k w : ℝ)))
  change 1 ≤ ∑ u : V, ∑ w : V, term u w
  have hterm_nn : ∀ u w : V, 0 ≤ term u w := by
    intro u w
    have hsu : (s u : ℝ) ≤ (k u : ℝ) := by exact_mod_cast hs_le u
    have hsw : (s w : ℝ) ≤ (k w : ℝ) := by exact_mod_cast hs_le w
    dsimp only [term]
    split_ifs
    · refine mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) ?_
      refine div_nonneg ?_ (hk_sub_pos u).le
      have h4 := hk_bound u
      have hdiv : d u / (k u : ℝ) ≤ 1 / 4 := by rw [div_le_iff₀ (hk_pos u)]; linarith
      linarith
    · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith))
        (div_nonneg (hy_nn _) (mul_nonneg (hk_pos u).le (hk_pos w).le))
  have hdiag_ge : ∀ v : V, 1 ≤ s v → s v + 1 ≤ k v → (3 : ℝ) / 4 ≤ term v v := by
    intro v h1 h2
    dsimp only [term]; simp only [↓reduceIte]
    have h4 := hk_bound v
    have hdiv : d v / (k v : ℝ) ≤ 1 / 4 := by rw [div_le_iff₀ (hk_pos v)]; linarith
    have hfrac : (3 : ℝ) / 4 ≤ 1 - d v / (k v : ℝ) := by linarith
    have hsv1 : (1 : ℝ) ≤ (s v : ℝ) := by exact_mod_cast h1
    have hsv2 : (s v : ℝ) ≤ (k v : ℝ) - 1 := by
      have : (s v : ℝ) + 1 ≤ (k v : ℝ) := by exact_mod_cast h2
      linarith
    have hprod : (k v : ℝ) - 1 ≤ (s v : ℝ) * ((k v : ℝ) - (s v : ℝ)) := by nlinarith
    have hq : (1 : ℝ) ≤ (s v : ℝ) * ((k v : ℝ) - (s v : ℝ)) / ((k v : ℝ) - 1) := by
      rw [one_le_div (hk_sub_pos v)]; exact hprod
    calc
      (3 : ℝ) / 4 = 1 * ((3 : ℝ) / 4) := by ring
      _ ≤ ((s v : ℝ) * ((k v : ℝ) - (s v : ℝ)) / ((k v : ℝ) - 1)) * (1 - d v / (k v : ℝ)) :=
          mul_le_mul hq hfrac (by norm_num) (by linarith)
      _ = _ := by ring
  let splitSet : Finset V := Finset.univ.filter fun v ↦ 1 ≤ s v ∧ s v + 1 ≤ k v
  by_cases hsplit0 : splitSet = ∅
  · -- Subcase 4a: No cluster is split (`∀ v, s v = 0 ∨ s v = k v`).
    let U : Finset V := Finset.univ.filter fun v ↦ s v = k v
    have hs_dich : ∀ v : V, s v = 0 ∨ s v = k v := by
      intro v
      have hnot : v ∉ splitSet := by rw [hsplit0]; simp
      simp only [splitSet, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hnot
      have hle := hs_le v
      omega
    have hUO_odd : Odd (U ∩ O).card := by
      have hScard : S.card = ∑ v ∈ U, k v := by
        have h1 : S.card = ∑ v : V, s v := by
          have hEq : S = Finset.univ.biUnion (fun v : V ↦
              (Finset.univ.filter fun i : Fin (k v) ↦ (⟨v, i⟩ : V') ∈ S).map
                ⟨fun i ↦ ⟨v, i⟩, fun _ _ h ↦ by injection h⟩) := by
            ext ⟨v, i⟩
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
              Finset.mem_filter]
            constructor
            · intro h; exact ⟨v, i, h, rfl⟩
            · rintro ⟨v', i', hi', hEq⟩; cases hEq; exact hi'
          conv_lhs => rw [hEq]
          rw [Finset.card_biUnion]
          · refine Finset.sum_congr rfl fun v _ ↦ Finset.card_map _
          · intro v₁ _ v₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            obtain ⟨_, _, rfl⟩ := Finset.mem_map.1 hx1
            obtain ⟨_, _, hEq⟩ := Finset.mem_map.1 hx2
            exact hne (congrArg Sigma.fst hEq).symm
        rw [h1, ← Finset.sum_subset (Finset.subset_univ U)]
        · exact Finset.sum_congr rfl fun v hv ↦ (Finset.mem_filter.1 hv).2
        · intro v _ hvnot
          rcases hs_dich v with h0 | hk'
          · exact h0
          · exact (hvnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, hk'⟩)).elim
      have hmod : (∑ v ∈ U, k v) % 2 = (U ∩ O).card % 2 := by
        have h1 : (∑ v ∈ U, k v) % 2 = (∑ v ∈ U, (if v ∈ O then 1 else 0)) % 2 := by
          rw [Finset.sum_nat_mod, Finset.sum_nat_mod]
          congr 1
          exact Finset.sum_congr rfl fun v _ ↦ by rw [hk_parity v]; split_ifs <;> simp
        rw [h1]
        have h2 : ∑ v ∈ U, (if v ∈ O then (1 : ℕ) else 0) = (U ∩ O).card := by
          have hfilt : U.filter (· ∈ O) = U ∩ O := by ext v; simp
          rw [← Finset.sum_filter, hfilt, Finset.sum_const, smul_eq_mul, mul_one]
        rw [h2]
      rw [Nat.odd_iff, ← hmod, ← hScard]
      exact Nat.odd_iff.1 hS_odd
    have hsum_eq_cut : ∑ u : V, ∑ w : V, term u w = sym2CutSum U y := by
      have hpair_eq : ∑ u : V, ∑ w : V, term u w =
          ∑ u ∈ U, ∑ w ∈ Finset.univ \ U, y s(u, w) := by
        have hL : ∀ u w : V, term u w = if u ∈ U ∧ w ∉ U then y s(u, w) else 0 := by
          intro u w
          dsimp only [term]
          rcases hs_dich u with hu0 | huk <;> rcases hs_dich w with hw0 | hwk
          · have huU : u ∉ U := by
              simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
              have := hk_ge4 u; omega
            rw [hu0]; by_cases huw : u = w <;> simp [huw, huU]
          · have huU : u ∉ U := by
              simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
              have := hk_ge4 u; omega
            rw [hu0]; by_cases huw : u = w <;> simp [huw, huU]
          · have huU : u ∈ U := Finset.mem_filter.2 ⟨Finset.mem_univ _, huk⟩
            have hwU : w ∉ U := by
              simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
              have := hk_ge4 w; omega
            have hne : u ≠ w := fun h ↦ hwU (h ▸ huU)
            simp only [hne, ↓reduceIte, huU, hwU, not_false_eq_true, and_self, huk, hw0,
              Nat.cast_zero, sub_zero]
            have hku : (k u : ℝ) ≠ 0 := (hk_pos u).ne'
            have hkw : (k w : ℝ) ≠ 0 := (hk_pos w).ne'
            field_simp [hku, hkw]
          · have hwU : w ∈ U := Finset.mem_filter.2 ⟨Finset.mem_univ _, hwk⟩
            by_cases huw : u = w <;> simp [huk, hwk, huw, hwU]
        simp_rw [hL]
        have hf : (Finset.univ : Finset V).filter (fun u ↦ u ∈ U) = U := by ext u; simp
        rw [← hf, Finset.sum_filter]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        by_cases hu : u ∈ U
        · simp only [hu, ↓reduceIte]
          rw [← Finset.sum_filter]
          congr 1; ext w; simp [hu]
        · simp [hu]
      rw [hpair_eq]
      exact (sym2CutSum_eq_sum_prod U y).symm
    rw [hsum_eq_cut]
    exact hy_cut U hUO_odd
  · -- At least one cluster is split (`splitSet.Nonempty`).
    have hsplit_ne : splitSet.Nonempty := Finset.nonempty_iff_ne_empty.2 hsplit0
    by_cases h2split : 2 ≤ splitSet.card
    · -- Subcase 4b: Two distinct split clusters `u ≠ v` contribute `≥ 3/4 + 3/4 = 3/2 ≥ 1`.
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.1 (by omega : 1 < splitSet.card)
      have hu' := (Finset.mem_filter.1 hu).2
      have hv' := (Finset.mem_filter.1 hv).2
      have hle_u : (3 : ℝ) / 4 ≤ ∑ w : V, term u w :=
        (hdiag_ge u hu'.1 hu'.2).trans
          (Finset.single_le_sum (f := term u) (fun w _ ↦ hterm_nn u w) (Finset.mem_univ u))
      have hle_v : (3 : ℝ) / 4 ≤ ∑ w : V, term v w :=
        (hdiag_ge v hv'.1 hv'.2).trans
          (Finset.single_le_sum (f := term v) (fun w _ ↦ hterm_nn v w) (Finset.mem_univ v))
      have htot := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun x ↦ ∑ w : V, term x w) (Finset.subset_univ ({u, v} : Finset V))
        (fun x _ _ ↦ Finset.sum_nonneg fun w _ ↦ hterm_nn x w)
      rw [Finset.sum_pair huv] at htot
      linarith
    · -- Exactly one split cluster `v`.
      have hcard1 : splitSet.card = 1 := by
        have hpos : 1 ≤ splitSet.card := Finset.card_pos.2 hsplit_ne
        omega
      obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.1 hcard1
      have hv_mem : v ∈ splitSet := by rw [hv_eq]; simp
      have hv' := (Finset.mem_filter.1 hv_mem).2
      by_cases hmid : 2 ≤ s v ∧ s v + 2 ≤ k v
      · -- Subcase 4c: `2 ≤ s v ≤ k v - 2` → internal edges of `C_v` alone give `≥ 1`.
        have h4 := hk_bound v
        have hdiv : d v / (k v : ℝ) ≤ 1 / 4 := by rw [div_le_iff₀ (hk_pos v)]; linarith
        have hfrac : (3 : ℝ) / 4 ≤ 1 - d v / (k v : ℝ) := by linarith
        have hsv1 : (2 : ℝ) ≤ (s v : ℝ) := by exact_mod_cast hmid.1
        have hsv2 : (s v : ℝ) ≤ (k v : ℝ) - 2 := by
          have hcast : (s v : ℝ) + 2 ≤ (k v : ℝ) := by exact_mod_cast hmid.2
          linarith
        have hkv4 : (4 : ℝ) ≤ (k v : ℝ) := by exact_mod_cast hk_ge4 v
        have hprod : 2 * ((k v : ℝ) - 2) ≤ (s v : ℝ) * ((k v : ℝ) - (s v : ℝ)) := by nlinarith
        have hge1 : (1 : ℝ) ≤ term v v := by
          dsimp only [term]; simp only [↓reduceIte]
          have hnum : (k v : ℝ) - 1 ≤ (s v : ℝ) * ((k v : ℝ) - (s v : ℝ)) *
              (1 - d v / (k v : ℝ)) := by nlinarith
          have h1 : (1 : ℝ) ≤ ((s v : ℝ) * ((k v : ℝ) - (s v : ℝ)) *
              (1 - d v / (k v : ℝ))) / ((k v : ℝ) - 1) := by
            rw [one_le_div (hk_sub_pos v)]; exact hnum
          have hring : (s v : ℝ) * ((k v : ℝ) - (s v : ℝ)) *
              ((1 - d v / (k v : ℝ)) / ((k v : ℝ) - 1)) =
              ((s v : ℝ) * ((k v : ℝ) - (s v : ℝ)) * (1 - d v / (k v : ℝ))) / ((k v : ℝ) - 1) := by
            ring
          linarith
        have h1 := Finset.single_le_sum (f := term v) (fun w _ ↦ hterm_nn v w) (Finset.mem_univ v)
        have h2 := Finset.single_le_sum (f := fun u ↦ ∑ w : V, term u w)
          (fun u _ ↦ Finset.sum_nonneg fun w _ ↦ hterm_nn u w) (Finset.mem_univ v)
        linarith
      · -- Subcase 4d: `s v = 1 ∨ s v = k v - 1`, and every `u ≠ v` has `s u = 0 ∨ s u = k u`.
        have hs_other : ∀ u : V, u ≠ v → s u = 0 ∨ s u = k u := by
          intro u huv
          have hnot : u ∉ splitSet := by rw [hv_eq]; simp [huv]
          simp only [splitSet, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hnot
          have hle := hs_le u; omega
        have hsv_end : s v = 1 ∨ s v + 1 = k v := by omega
        let U : Finset V := (Finset.univ.erase v).filter fun u ↦ s u = k u
        let W : Finset V := (Finset.univ.erase v).filter fun u ↦ s u = 0
        have hUW_disj : Disjoint U W := by
          rw [Finset.disjoint_left]
          intro u hu hw
          have h1 := (Finset.mem_filter.1 hu).2
          have h2 := (Finset.mem_filter.1 hw).2
          have := hk_ge4 u; omega
        have hUW_union : U ∪ W = Finset.univ.erase v := by
          ext u; simp only [Finset.mem_union, U, W, Finset.mem_filter]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro h; rcases hs_other u (Finset.mem_erase.1 h).1 with h0 | hk'
            · exact Or.inr ⟨h, h0⟩
            · exact Or.inl ⟨h, hk'⟩
        have hd_split : d v = (∑ u ∈ U, y s(v, u)) + (∑ w ∈ W, y s(v, w)) := by
          rw [hd_eq v, ← hUW_union, Finset.sum_union hUW_disj]
        let A : ℝ := ∑ u ∈ U, y s(v, u)
        let B : ℝ := ∑ w ∈ W, y s(v, w)
        have hA_nn : 0 ≤ A := Finset.sum_nonneg fun u _ ↦ hy_nn _
        have hB_nn : 0 ≤ B := Finset.sum_nonneg fun w _ ↦ hy_nn _
        have hkeep_v : term v v + ((s v : ℝ) / (k v : ℝ)) * B ≤ ∑ w : V, term v w := by
          have hv_notW : v ∉ W := fun h ↦ (Finset.mem_erase.1 (Finset.mem_filter.1 h).1).1 rfl
          have h1 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (insert v W))
            (fun w _ _ ↦ hterm_nn v w)
          rw [Finset.sum_insert hv_notW] at h1
          have hW_eq : ∑ w ∈ W, term v w = ((s v : ℝ) / (k v : ℝ)) * B := by
            dsimp only [B, term]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun w hw ↦ ?_
            have hvw : v ≠ w := (Finset.mem_erase.1 (Finset.mem_filter.1 hw).1).1.symm
            have hsw0 : s w = 0 := (Finset.mem_filter.1 hw).2
            simp only [hvw, ↓reduceIte, hsw0, Nat.cast_zero, sub_zero]
            have hkw : (k w : ℝ) ≠ 0 := (hk_pos w).ne'
            have hkv : (k v : ℝ) ≠ 0 := (hk_pos v).ne'
            field_simp [hkw, hkv]
          linarith
        have hkeep_U : (((k v : ℝ) - (s v : ℝ)) / (k v : ℝ)) * A ≤
            ∑ u ∈ U, ∑ w : V, term u w := by
          have hU_eq : (((k v : ℝ) - (s v : ℝ)) / (k v : ℝ)) * A = ∑ u ∈ U, term u v := by
            dsimp only [A, term]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u hu ↦ ?_
            have huv : u ≠ v := (Finset.mem_erase.1 (Finset.mem_filter.1 hu).1).1
            have hsuk : s u = k u := (Finset.mem_filter.1 hu).2
            simp only [huv, ↓reduceIte, hsuk, Sym2.eq_swap]
            have hku : (k u : ℝ) ≠ 0 := (hk_pos u).ne'
            have hkv : (k v : ℝ) ≠ 0 := (hk_pos v).ne'
            field_simp [hku, hkv]
          rw [hU_eq]
          exact Finset.sum_le_sum fun u _ ↦
            Finset.single_le_sum (f := term u) (fun w _ ↦ hterm_nn u w) (Finset.mem_univ v)
        have hv_notU : v ∉ U := fun h ↦ (Finset.mem_erase.1 (Finset.mem_filter.1 h).1).1 rfl
        have htot := Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun u ↦ ∑ w : V, term u w) (Finset.subset_univ (insert v U))
          (fun u _ _ ↦ Finset.sum_nonneg fun w _ ↦ hterm_nn u w)
        rw [Finset.sum_insert hv_notU] at htot
        have hkv4 : (4 : ℝ) ≤ (k v : ℝ) := by exact_mod_cast hk_ge4 v
        have hkv_ne : (k v : ℝ) ≠ 0 := (hk_pos v).ne'
        have hkv1_ne : (k v : ℝ) - 1 ≠ 0 := (hk_sub_pos v).ne'
        rcases hsv_end with h1 | h2
        · have hident : term v v + ((s v : ℝ) / (k v : ℝ)) * B +
              (((k v : ℝ) - (s v : ℝ)) / (k v : ℝ)) * A =
              1 + (((k v : ℝ) - 2) / (k v : ℝ)) * A := by
            dsimp only [term]; simp only [↓reduceIte]
            rw [h1, hd_split]
            dsimp only [A, B]
            push_cast
            field_simp [hkv_ne, hkv1_ne]
            ring
          have htermA : 0 ≤ (((k v : ℝ) - 2) / (k v : ℝ)) * A :=
            mul_nonneg (div_nonneg (by linarith) (hk_pos v).le) hA_nn
          linarith
        · have hsv_r : (s v : ℝ) = (k v : ℝ) - 1 := by
            have hcast : (s v : ℝ) + 1 = (k v : ℝ) := by exact_mod_cast h2
            linarith
          have hident : term v v + ((s v : ℝ) / (k v : ℝ)) * B +
              (((k v : ℝ) - (s v : ℝ)) / (k v : ℝ)) * A =
              1 + (((k v : ℝ) - 2) / (k v : ℝ)) * B := by
            dsimp only [term]; simp only [↓reduceIte]
            rw [hsv_r, hd_split]
            dsimp only [A, B]
            field_simp [hkv_ne, hkv1_ne]
            ring
          have htermB : 0 ≤ (((k v : ℝ) - 2) / (k v : ℝ)) * B :=
            mul_nonneg (div_nonneg (by linarith) (hk_pos v).le) hB_nn
          linarith

private theorem cluster_cost_eq {V : Type*} [Fintype V] [DecidableEq V]
    {c : V → V → ℝ} (hc_symm : ∀ u v, c u v = c v u)
    (k : V → ℕ) (hk_pos : ∀ v, (0 : ℝ) < (k v : ℝ)) (d : V → ℝ) (y : Sym2 V → ℝ) :
    ∑ e : { e : Sym2 (Σ v : V, Fin (k v)) // ¬ e.IsDiag },
        Sym2.lift ⟨clusterCPair k c, clusterCPair_symm k hc_symm⟩ e.1 *
        Sym2.lift ⟨clusterXPair k d y, clusterXPair_symm k d y⟩ e.1 =
      sym2VecCost (Sym2.lift ⟨c, hc_symm⟩) y := by
  classical
  let V' := Σ v : V, Fin (k v)
  let E' := { e : Sym2 V' // ¬ e.IsDiag }
  let c' : E' → ℝ := fun e ↦ Sym2.lift ⟨clusterCPair k c, clusterCPair_symm k hc_symm⟩ e.1
  let x : E' → ℝ := fun e ↦ Sym2.lift ⟨clusterXPair k d y, clusterXPair_symm k d y⟩ e.1
  have hdouble_L : 2 * ∑ e : E', c' e * x e =
      ∑ a : V', ∑ b : V', clusterCPair k c a b * clusterXPair k d y a b := by
    have hsum_pair : ∑ a : V', ∑ b : V', clusterCPair k c a b * clusterXPair k d y a b =
        ∑ p ∈ (Finset.univ : Finset (V' × V')).filter (fun p ↦ p.1 ≠ p.2),
          clusterCPair k c p.1 p.2 * clusterXPair k d y p.1 p.2 := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases h : a = b
      · subst h; simp [clusterCPair]
      · simp [h]
    rw [hsum_pair]
    have hfib' : ∑ p ∈ (Finset.univ : Finset (V' × V')).filter (fun p ↦ p.1 ≠ p.2),
          clusterCPair k c p.1 p.2 * clusterXPair k d y p.1 p.2 =
        ∑ e : E', 2 * (c' e * x e) := by
      have hsub : ∑ e : E', 2 * (c' e * x e) =
          ∑ e ∈ (Finset.univ : Finset (Sym2 V')).filter (fun e ↦ ¬ e.IsDiag),
            2 * (Sym2.lift ⟨clusterCPair k c, clusterCPair_symm k hc_symm⟩ e *
              Sym2.lift ⟨clusterXPair k d y, clusterXPair_symm k d y⟩ e) := by
        refine Finset.sum_bij (fun e _ ↦ e.1)
          (fun e _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, e.2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun e he ↦ ⟨⟨e, (Finset.mem_filter.1 he).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hsub]
      rw [← Finset.sum_fiberwise_of_maps_to
        (t := (Finset.univ : Finset (Sym2 V')).filter (fun e ↦ ¬ e.IsDiag))
        (g := fun p : V' × V' ↦ s(p.1, p.2))]
      · refine Finset.sum_congr rfl fun e he ↦ ?_
        have hnd := (Finset.mem_filter.1 he).2
        obtain ⟨a, b, hab_eq⟩ := sym2_exists_eq e
        subst hab_eq
        have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hnd
        have hset : ((Finset.univ : Finset (V' × V')).filter (fun p ↦ p.1 ≠ p.2)).filter
            (fun p ↦ s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
          ext ⟨p₁, p₂⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
          constructor
          · rintro ⟨_, h⟩; exact h
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨hab, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨hab.symm, Or.inr ⟨rfl, rfl⟩⟩
        rw [hset, Finset.sum_pair (by intro h; exact hab (Prod.mk.inj h).1)]
        rw [Sym2.lift_mk, Sym2.lift_mk, clusterCPair_symm k hc_symm b a,
          clusterXPair_symm k d y b a]
        ring
      · intro p hp
        have hne : p.1 ≠ p.2 := (Finset.mem_filter.1 hp).2
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [Sym2.mk_isDiag_iff, hne]⟩
    rw [hfib', ← Finset.mul_sum]
  have hdouble_R : 2 * sym2VecCost (Sym2.lift ⟨c, hc_symm⟩) y = ∑ u : V, ∑ w : V,
      if u = w then 0 else c u w * y s(u, w) := by
    rw [two_mul_sym2VecCost_eq_sum]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases h : u = w <;> simp [h]
  have hsigma_eq : ∑ a : V', ∑ b : V', clusterCPair k c a b * clusterXPair k d y a b =
      ∑ u : V, ∑ w : V, if u = w then 0 else c u w * y s(u, w) := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hinner : ∀ i : Fin (k u),
        (∑ b : V', clusterCPair k c ⟨u, i⟩ b * clusterXPair k d y ⟨u, i⟩ b) =
        ∑ w : V, ∑ j : Fin (k w),
          clusterCPair k c ⟨u, i⟩ ⟨w, j⟩ * clusterXPair k d y ⟨u, i⟩ ⟨w, j⟩ :=
      fun i ↦ Fintype.sum_sigma _
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases huw : u = w
    · subst huw; simp [clusterCPair]
    · simp only [huw, ↓reduceIte, clusterCPair, clusterXPair, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul]
      have hku : (k u : ℝ) ≠ 0 := (hk_pos u).ne'
      have hkw : (k w : ℝ) ≠ 0 := (hk_pos w).ne'
      field_simp [hku, hkw]
  linarith

private theorem oJoin_of_cluster_pm {V : Type*} [Finite V] [DecidableEq V]
    {c : V → V → ℝ} (hc_nn : ∀ u v, 0 ≤ c u v) (hc_symm : ∀ u v, c u v = c v u)
    {O : Finset V} {k : V → ℕ} (hk_parity : ∀ v, k v % 2 = if v ∈ O then 1 else 0)
    {M' : Finset { e : Sym2 (Σ v : V, Fin (k v)) // ¬ e.IsDiag }}
    (hM'_pm : IsMultigraphPM Subtype.val M') :
    ∃ J : Finset (Sym2 V), IsOJoin O J ∧
      sym2SetCost (Sym2.lift ⟨c, hc_symm⟩) J ≤
        ∑ e ∈ M', Sym2.lift ⟨clusterCPair k c, clusterCPair_symm k hc_symm⟩ e.1 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let V' := Σ v : V, Fin (k v)
  let E' := { e : Sym2 V' // ¬ e.IsDiag }
  let c' : E' → ℝ := fun e ↦ Sym2.lift ⟨clusterCPair k c, clusterCPair_symm k hc_symm⟩ e.1
  let proj : E' → Sym2 V := fun e ↦ e.1.map Sigma.fst
  let J : Finset (Sym2 V) := (Finset.univ : Finset (Sym2 V)).filter fun s ↦
    ¬ s.IsDiag ∧ Odd (M'.filter fun e ↦ proj e = s).card
  have hJ_ojoin : IsOJoin O J := by
    refine ⟨fun s hs ↦ (Finset.mem_filter.1 hs).2.1, fun v ↦ ?_⟩
    let crossM : Finset E' := M'.filter fun e ↦ ¬ (proj e).IsDiag ∧ v ∈ proj e
    let intM : Finset E' := M'.filter fun e ↦ proj e = s(v, v)
    have hkv_eq : k v = 2 * intM.card + crossM.card := by
      have hsum1 : k v = ∑ i : Fin (k v), (M'.filter fun e ↦ (⟨v, i⟩ : V') ∈ e.1).card := by
        have h1 : ∀ i : Fin (k v), (M'.filter fun e ↦ (⟨v, i⟩ : V') ∈ e.1).card = 1 :=
          fun i ↦ hM'_pm ⟨v, i⟩
        simp [h1]
      rw [hsum1]
      have hswap : (∑ i : Fin (k v), (M'.filter fun e ↦ (⟨v, i⟩ : V') ∈ e.1).card) =
          ∑ e ∈ M', (Finset.univ.filter fun i : Fin (k v) ↦ (⟨v, i⟩ : V') ∈ e.1).card := by
        simp_rw [Finset.card_filter]
        exact Finset.sum_comm
      rw [hswap]
      have hterm : ∀ e ∈ M',
          (Finset.univ.filter fun i : Fin (k v) ↦ (⟨v, i⟩ : V') ∈ e.1).card =
            (if e ∈ intM then 2 else 0) + (if e ∈ crossM then 1 else 0) := by
        intro ⟨e, hnd⟩ heM
        obtain ⟨a, b, hab_eq⟩ := sym2_exists_eq e
        subst hab_eq
        have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hnd
        rcases a with ⟨u₁, i₁⟩; rcases b with ⟨u₂, i₂⟩
        by_cases h1 : u₁ = v <;> by_cases h2 : u₂ = v
        · subst u₁; subst u₂
          have hi : i₁ ≠ i₂ := fun h ↦ hab (by rw [h])
          have hfilt : (Finset.univ.filter fun i : Fin (k v) ↦
              (⟨v, i⟩ : V') ∈ s((⟨v, i₁⟩ : V'), ⟨v, i₂⟩)) = {i₁, i₂} := by
            ext i; simp [Sym2.mem_iff]
          have hinInt : (⟨s(⟨v, i₁⟩, ⟨v, i₂⟩), hnd⟩ : E') ∈ intM :=
            Finset.mem_filter.2 ⟨heM, by simp [proj]⟩
          have hnotCr : (⟨s(⟨v, i₁⟩, ⟨v, i₂⟩), hnd⟩ : E') ∉ crossM := by
            simp [crossM, proj]
          rw [hfilt, Finset.card_pair hi]
          split_ifs <;> rfl
        · subst u₁
          have hfilt : (Finset.univ.filter fun i : Fin (k v) ↦
              (⟨v, i⟩ : V') ∈ s((⟨v, i₁⟩ : V'), ⟨u₂, i₂⟩)) = {i₁} := by
            ext i; simp [Sym2.mem_iff, Ne.symm h2]
          have hnotInt : (⟨s(⟨v, i₁⟩, ⟨u₂, i₂⟩), hnd⟩ : E') ∉ intM := by
            simp [intM, proj, h2]
          have hinCr : (⟨s(⟨v, i₁⟩, ⟨u₂, i₂⟩), hnd⟩ : E') ∈ crossM :=
            Finset.mem_filter.2 ⟨heM, by simp [proj, Sym2.mk_isDiag_iff, Ne.symm h2],
              by simp [proj]⟩
          rw [hfilt, Finset.card_singleton]
          split_ifs <;> first | rfl | contradiction
        · subst u₂
          have hfilt : (Finset.univ.filter fun i : Fin (k v) ↦
              (⟨v, i⟩ : V') ∈ s((⟨u₁, i₁⟩ : V'), ⟨v, i₂⟩)) = {i₂} := by
            ext i; simp [Sym2.mem_iff, Ne.symm h1]
          have hnotInt : (⟨s(⟨u₁, i₁⟩, ⟨v, i₂⟩), hnd⟩ : E') ∉ intM := by
            simp [intM, proj, h1]
          have hinCr : (⟨s(⟨u₁, i₁⟩, ⟨v, i₂⟩), hnd⟩ : E') ∈ crossM :=
            Finset.mem_filter.2 ⟨heM, by simp [proj, Sym2.mk_isDiag_iff, h1],
              by simp [proj]⟩
          rw [hfilt, Finset.card_singleton]
          split_ifs <;> first | rfl | contradiction
        · have hfilt : (Finset.univ.filter fun i : Fin (k v) ↦
              (⟨v, i⟩ : V') ∈ s((⟨u₁, i₁⟩ : V'), ⟨u₂, i₂⟩)) = ∅ := by
            ext i; simp [Sym2.mem_iff, Ne.symm h1, Ne.symm h2]
          have hnotInt : (⟨s(⟨u₁, i₁⟩, ⟨u₂, i₂⟩), hnd⟩ : E') ∉ intM := by
            simp [intM, proj, h1]
          have hnotCr : (⟨s(⟨u₁, i₁⟩, ⟨u₂, i₂⟩), hnd⟩ : E') ∉ crossM := by
            intro h
            have hmem := (Finset.mem_filter.1 h).2.2
            simp only [proj, Sym2.map_mk, Sym2.mem_iff] at hmem
            rcases hmem with rfl | rfl <;> contradiction
          rw [hfilt, Finset.card_empty]
          split_ifs <;> first | rfl | contradiction
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      have h1 : ∑ e ∈ M', (if e ∈ intM then 2 else 0) = 2 * intM.card := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
        congr 2; ext e; simp [intM]
      have h2 : ∑ e ∈ M', (if e ∈ crossM then 1 else 0) = crossM.card := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        congr 1; ext e; simp [crossM]
      rw [h1, h2]
    have hcr_card : crossM.card =
        ∑ s ∈ (Finset.univ : Finset (Sym2 V)).filter (fun s ↦ ¬ s.IsDiag ∧ v ∈ s),
          (M'.filter fun e ↦ proj e = s).card := by
      have h1 := Finset.card_eq_sum_card_fiberwise
        (s := crossM) (t := (Finset.univ : Finset (Sym2 V)).filter (fun s ↦ ¬ s.IsDiag ∧ v ∈ s))
        (f := proj) (fun e he ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 he).2⟩)
      rw [h1]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      congr 1; ext e
      simp only [Finset.mem_filter, crossM]
      constructor
      · rintro ⟨⟨heM, _⟩, rfl⟩; exact ⟨heM, rfl⟩
      · rintro ⟨heM, rfl⟩; exact ⟨⟨heM, (Finset.mem_filter.1 hs).2⟩, rfl⟩
    have hmod_cr : crossM.card % 2 = (J.filter fun s ↦ v ∈ s).card % 2 := by
      rw [hcr_card, Finset.sum_nat_mod]
      have h2 : (J.filter fun s ↦ v ∈ s).card =
          ∑ s ∈ (Finset.univ : Finset (Sym2 V)).filter (fun s ↦ ¬ s.IsDiag ∧ v ∈ s),
            (M'.filter fun e ↦ proj e = s).card % 2 := by
        have hfilt : J.filter (fun s ↦ v ∈ s) =
            ((Finset.univ : Finset (Sym2 V)).filter (fun s ↦ ¬ s.IsDiag ∧ v ∈ s)).filter
              (fun s ↦ Odd (M'.filter fun e ↦ proj e = s).card) := by
          ext s; simp only [Finset.mem_filter, J, Finset.mem_univ, true_and]; tauto
        rw [hfilt, Finset.card_filter]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        by_cases hodd : Odd (M'.filter fun e ↦ proj e = s).card
        · simp [hodd, Nat.odd_iff.1 hodd]
        · have hev : (M'.filter fun e ↦ proj e = s).card % 2 = 0 :=
            Nat.even_iff.1 (Nat.not_odd_iff_even.1 hodd)
          simp [hodd, hev]
      rw [h2]
    rw [Nat.odd_iff, ← hmod_cr]
    have hk_mod : k v % 2 = crossM.card % 2 := by rw [hkv_eq]; omega
    rw [← hk_mod, hk_parity v]
    by_cases hvO : v ∈ O <;> simp [hvO]
  refine ⟨J, hJ_ojoin, ?_⟩
  change ∑ s ∈ J, Sym2.lift ⟨c, hc_symm⟩ s ≤ ∑ e ∈ M', c' e
  have hM'_split : ∑ e ∈ M', c' e =
      ∑ s : Sym2 V, ∑ e ∈ M'.filter (fun e ↦ proj e = s), c' e :=
    (Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := proj)
      (fun _ _ ↦ Finset.mem_univ _) c').symm
  rw [hM'_split]
  have hnn_c' : ∀ e : E', 0 ≤ c' e := by
    intro ⟨e, _⟩
    obtain ⟨a, b, hab⟩ := sym2_exists_eq e
    subst hab
    simp only [c', Sym2.lift_mk, clusterCPair]
    split_ifs
    · exact le_rfl
    · exact hc_nn _ _
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun s : Sym2 V ↦ ∑ e ∈ M'.filter (fun e ↦ proj e = s), c' e)
    (Finset.subset_univ J)
    (fun s _ _ ↦ Finset.sum_nonneg fun e _ ↦ hnn_c' e)
  refine (Finset.sum_le_sum fun s hs ↦ ?_).trans hsub
  obtain ⟨hnd, hodd⟩ := (Finset.mem_filter.1 hs).2
  have hpos : 0 < (M'.filter fun e ↦ proj e = s).card := by
    obtain ⟨k', hk'⟩ := hodd; omega
  obtain ⟨e₀, he₀⟩ := Finset.card_pos.1 hpos
  have hle := Finset.single_le_sum (f := c') (fun e _ ↦ hnn_c' e) he₀
  have hc_eq : c' e₀ = Sym2.lift ⟨c, hc_symm⟩ s := by
    have hpr : proj e₀ = s := (Finset.mem_filter.1 he₀).2
    rcases e₀ with ⟨e, _⟩
    obtain ⟨a, b, hab⟩ := sym2_exists_eq e
    subst hab
    dsimp only [proj] at hpr
    rw [Sym2.map_mk] at hpr
    subst hpr
    have hne : a.1 ≠ b.1 := by simpa [Sym2.mk_isDiag_iff] using hnd
    simp [c', clusterCPair, hne, Sym2.lift_mk]
  linarith

/-- **Edmonds–Johnson (1973) $T$-Join Polyhedron Integrality Theorem** (invoked in Lemma 6 /
`lem:parity`, `main.tex:350`): for any finite vertex set `V`, nonnegative symmetric edge weights
`c`, vertex subset `O ⊆ V`, and fractional vector `y : Sym2 V → ℝ` with `y ≥ 0` and
`sym2CutSum U y ≥ 1` for every `O`-odd cut `U`, there exists a loopless `O`-join `J` with
`sym2SetCost (Sym2.lift ⟨c, hc_symm⟩) J ≤ sym2VecCost (Sym2.lift ⟨c, hc_symm⟩) y`. -/
theorem exists_oJoin_cost_le {V : Type*} [Fintype V] [DecidableEq V]
    {c : V → V → ℝ} (hc_nn : ∀ u v, 0 ≤ c u v) (hc_symm : ∀ u v, c u v = c v u)
    {O : Finset V}
    {y : Sym2 V → ℝ} (hy_nn : ∀ e, 0 ≤ y e)
    (hy_cut : ∀ U : Finset V, Odd (U ∩ O).card → 1 ≤ sym2CutSum U y) :
    ∃ J : Finset (Sym2 V), IsOJoin O J ∧
      sym2SetCost (Sym2.lift ⟨c, hc_symm⟩) J ≤ sym2VecCost (Sym2.lift ⟨c, hc_symm⟩) y := by
  classical
  let d : V → ℝ := fun v ↦
    ∑ e ∈ (Finset.univ : Finset (Sym2 V)).filter (fun e ↦ ¬ e.IsDiag ∧ v ∈ e), y e
  have hd_eq : ∀ v, d v = ∑ u ∈ Finset.univ.erase v, y s(v, u) := by
    intro v
    refine Finset.sum_bij (fun e he ↦ Sym2.Mem.other (Finset.mem_filter.1 he).2.2) ?_ ?_ ?_ ?_
    · intro e he
      have hnd := (Finset.mem_filter.1 he).2.1
      have hv := (Finset.mem_filter.1 he).2.2
      refine Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩
      intro hEq
      have hspec := Sym2.other_spec hv
      rw [hEq] at hspec
      exact hnd (by rw [← hspec]; simp)
    · intro e₁ he₁ e₂ he₂ hEq
      have h1 := Sym2.other_spec (Finset.mem_filter.1 he₁).2.2
      have h2 := Sym2.other_spec (Finset.mem_filter.1 he₂).2.2
      rw [← h1, ← h2, hEq]
    · intro u hu
      have huv : u ≠ v := (Finset.mem_erase.1 hu).1
      have hnd : ¬ (s(v, u) : Sym2 V).IsDiag := by simp [Sym2.mk_isDiag_iff, huv.symm]
      refine ⟨s(v, u), Finset.mem_filter.2 ⟨Finset.mem_univ _, hnd, by simp⟩, ?_⟩
      have hsp := Sym2.other_spec (by simp : v ∈ s(v, u))
      rcases Sym2.eq_iff.1 hsp with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact (huv h.symm).elim
    · intro e he
      have hsp := Sym2.other_spec (Finset.mem_filter.1 he).2.2
      rw [hsp]
  let m₀ : V → ℕ := fun v ↦ Nat.ceil (4 * d v) + 4
  let k : V → ℕ := fun v ↦ 2 * m₀ v + if v ∈ O then 1 else 0
  have hk_ge4 : ∀ v, 4 ≤ k v := fun v ↦ by dsimp [k, m₀]; omega
  have hk_pos : ∀ v, (0 : ℝ) < (k v : ℝ) := fun v ↦ by
    have hk0 : 0 < k v := by have := hk_ge4 v; omega
    exact_mod_cast hk0
  have hk_sub_pos : ∀ v, (0 : ℝ) < (k v : ℝ) - 1 := fun v ↦ by
    have h4 : (4 : ℝ) ≤ (k v : ℝ) := by exact_mod_cast hk_ge4 v
    linarith
  have hk_bound : ∀ v, 4 * d v ≤ (k v : ℝ) := by
    intro v
    have h1 : 4 * d v ≤ (Nat.ceil (4 * d v) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil (4 * d v) ≤ k v := by dsimp [k, m₀]; omega
    exact h1.trans (by exact_mod_cast h2)
  have hk_parity : ∀ v, k v % 2 = if v ∈ O then 1 else 0 := fun v ↦ by
    dsimp [k]; split_ifs <;> omega
  let V' := Σ v : V, Fin (k v)
  let E' := { e : Sym2 V' // ¬ e.IsDiag }
  let x : E' → ℝ := fun e ↦ Sym2.lift ⟨clusterXPair k d y, clusterXPair_symm k d y⟩ e.1
  let c' : E' → ℝ := fun e ↦ Sym2.lift ⟨clusterCPair k c, clusterCPair_symm k hc_symm⟩ e.1
  have hx_nn : ∀ e : E', 0 ≤ x e := by
    intro ⟨e, _⟩
    obtain ⟨⟨u, i⟩, ⟨v, j⟩, hab⟩ := sym2_exists_eq e
    subst hab
    simp only [x, Sym2.lift_mk, clusterXPair]
    split_ifs with huv hij
    · exact le_rfl
    · refine div_nonneg ?_ (hk_sub_pos u).le
      have h4 := hk_bound u
      have hdiv : d u / (k u : ℝ) ≤ 1 / 4 := by rw [div_le_iff₀ (hk_pos u)]; linarith
      linarith
    · exact div_nonneg (hy_nn _) (mul_nonneg (hk_pos u).le (hk_pos v).le)
  have hx_deg : ∀ a : V',
      ∑ e ∈ (Finset.univ : Finset E').filter (fun e ↦ a ∈ e.1), x e = 1 := by
    intro ⟨v, i⟩
    have hbij : ∑ e ∈ (Finset.univ : Finset E').filter (fun e ↦ (⟨v, i⟩ : V') ∈ e.1), x e =
        ∑ b ∈ (Finset.univ : Finset V').erase ⟨v, i⟩, clusterXPair k d y ⟨v, i⟩ b := by
      refine Finset.sum_bij (fun e he ↦ Sym2.Mem.other (Finset.mem_filter.1 he).2) ?_ ?_ ?_ ?_
      · intro e he
        have hv : (⟨v, i⟩ : V') ∈ e.1 := (Finset.mem_filter.1 he).2
        refine Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩
        intro hEq
        have hsp := Sym2.other_spec hv
        rw [hEq] at hsp
        exact e.2 (by rw [← hsp]; simp)
      · intro e₁ he₁ e₂ he₂ hEq
        have h1 := Sym2.other_spec (show (⟨v, i⟩ : V') ∈ e₁.1 from (Finset.mem_filter.1 he₁).2)
        have h2 := Sym2.other_spec (show (⟨v, i⟩ : V') ∈ e₂.1 from (Finset.mem_filter.1 he₂).2)
        exact Subtype.ext (by rw [← h1, ← h2, hEq])
      · intro b hb
        have hne : b ≠ ⟨v, i⟩ := (Finset.mem_erase.1 hb).1
        have hnd : ¬ (s((⟨v, i⟩ : V'), b) : Sym2 V').IsDiag := by
          simp [Sym2.mk_isDiag_iff, hne.symm]
        refine ⟨⟨s(⟨v, i⟩, b), hnd⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp⟩, ?_⟩
        have hsp := Sym2.other_spec (by simp : (⟨v, i⟩ : V') ∈ s(⟨v, i⟩, b))
        rcases Sym2.eq_iff.1 hsp with ⟨_, h⟩ | ⟨h, _⟩
        · exact h
        · exact (hne h.symm).elim
      · intro e he
        have hsp := Sym2.other_spec (show (⟨v, i⟩ : V') ∈ e.1 from (Finset.mem_filter.1 he).2)
        dsimp only [x]
        conv_lhs => rw [← hsp]
        rfl
    rw [hbij]
    have hadd0 : ∑ b ∈ (Finset.univ : Finset V').erase ⟨v, i⟩, clusterXPair k d y ⟨v, i⟩ b =
        ∑ b : V', clusterXPair k d y ⟨v, i⟩ b := by
      have h0 : clusterXPair k d y ⟨v, i⟩ ⟨v, i⟩ = 0 := by simp [clusterXPair]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨v, i⟩), h0, zero_add]
    rw [hadd0, Fintype.sum_sigma, ← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
    have hsame : ∑ j : Fin (k v), clusterXPair k d y ⟨v, i⟩ ⟨v, j⟩ = 1 - d v / (k v : ℝ) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have h0 : clusterXPair k d y ⟨v, i⟩ ⟨v, i⟩ = 0 := by simp [clusterXPair]
      rw [h0, zero_add]
      have hconst : ∑ j ∈ (Finset.univ : Finset (Fin (k v))).erase i,
            clusterXPair k d y ⟨v, i⟩ ⟨v, j⟩ =
          ∑ _j ∈ (Finset.univ : Finset (Fin (k v))).erase i,
            (1 - d v / (k v : ℝ)) / ((k v : ℝ) - 1) :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hij : (⟨v, i⟩ : V') ≠ ⟨v, j⟩ := fun h ↦
            (Finset.mem_erase.1 hj).1 (by injection h with _ h'; exact h'.symm)
          simp [clusterXPair, hij]
      rw [hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_fin, nsmul_eq_mul]
      have hcast : ((k v - 1 : ℕ) : ℝ) = (k v : ℝ) - 1 := by
        rw [Nat.cast_sub (by have := hk_ge4 v; omega)]; simp
      rw [hcast, mul_div_cancel₀ _ (hk_sub_pos v).ne']
    have hother : ∑ u ∈ (Finset.univ : Finset V).erase v,
        ∑ j : Fin (k u), clusterXPair k d y ⟨v, i⟩ ⟨u, j⟩ = d v / (k v : ℝ) := by
      have hinner : ∀ u ∈ (Finset.univ : Finset V).erase v,
          ∑ j : Fin (k u), clusterXPair k d y ⟨v, i⟩ ⟨u, j⟩ = y s(v, u) / (k v : ℝ) := by
        intro u hu
        have huv : v ≠ u := (Finset.mem_erase.1 hu).1.symm
        have hconst : ∑ j : Fin (k u), clusterXPair k d y ⟨v, i⟩ ⟨u, j⟩ =
            ∑ _j : Fin (k u), y s(v, u) / ((k v : ℝ) * (k u : ℝ)) :=
          Finset.sum_congr rfl fun j _ ↦ by simp [clusterXPair, huv]
        rw [hconst, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        have hku : (k u : ℝ) ≠ 0 := (hk_pos u).ne'
        have hkv : (k v : ℝ) ≠ 0 := (hk_pos v).ne'
        field_simp [hku, hkv]
      rw [Finset.sum_congr rfl hinner]
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← hd_eq v]
    rw [hsame, hother]; ring
  have hx_odd : ∀ S : Finset V', Odd S.card →
      1 ≤ ∑ e ∈ (Finset.univ : Finset E').filter (fun e ↦ sym2CrossesBool S e.1 = true), x e :=
    fun S hS ↦ by
      rw [cluster_cut_eq_pairs k d y S]
      exact cluster_odd_cut_ge_one hy_nn hy_cut hd_eq hk_ge4 hk_bound hk_parity S hS
  obtain ⟨M', hM'_pm, hM'_cost⟩ := exists_pm_cost_le Subtype.property ⟨hx_nn, hx_deg, hx_odd⟩ c'
  obtain ⟨J, hJ_ojoin, hJ_le⟩ := oJoin_of_cluster_pm hc_nn hc_symm hk_parity hM'_pm
  have hcost_eq := cluster_cost_eq hc_symm k hk_pos d y
  exact ⟨J, hJ_ojoin, by linarith⟩

end TJoinIntegrality

end Papers.arxiv_2405_12876
