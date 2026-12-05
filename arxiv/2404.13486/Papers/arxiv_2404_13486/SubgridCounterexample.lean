module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaehyun Koo, "An Optimal MPC Algorithm for
   Subunit-Monge Matrix Multiplication, with Applications to LIS", arXiv:2404.13486,
   https://arxiv.org/abs/2404.13486, DOI: https://doi.org/10.1145/3626183.3659974. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_13486.SubgridGeometry

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Counterexample to the Literal Per-Point Subgrid Insertion Bound (`main.tex:629-631`)

This module proves a Case-1 disproof of the literal per-point claim at `main.tex:629-631` of
Jaehyun Koo, *An Optimal MPC Algorithm for Subunit-Monge Matrix Multiplication, with Applications
to LIS* (`arXiv:2404.13486`), which states that the procedure of `main.tex:627` adds each point
into at most `4` subgrid instances.

Even restricting strictly to subgrids that contain at least one interesting point, and under all
standing parameter constraints (`H = 3`, `G = H ^ 10 = 59049`, `B = 5 * G`, `n = H * B = 15 * G`,
so `G = H ^ 10`, `G ≤ n`, `H ∣ n`, and `G ∣ n`), a single demarcation line `q = 0` can traverse
row `r = 5 * G` horizontally across `5` distinct interesting subgrids `(5, 6), (5, 7), (5, 8),
(5, 9), (5, 10)`, causing point `5 * G` (of color `1 = q + 1`) to be added into at least `5 > 4`
interesting subgrid instances.

The sharp Case-1 repair showing that the **total** number of `(point, subgrid)` insertions remains
`≤ 4 * (H * B) + 2 * (H - 1) * (2 * M - 1) = O(n)` is proved in `SubgridGeometry.lean`
(`total_added_points_le`), and all downstream theorems of the paper hold unconditionally.

## Main results

- `unionPerm_eq_comp_of_mono`: when `σA` is strictly increasing on each color class `R_q`,
  `unionPerm hB σA σB r = σB (σA r)`.
- `counterexample_point_added_to_five_interesting_subgrids`: parametric family for every `G ≥ 6`
  showing point `5 * G` is added to `5` distinct interesting subgrids.
- `disproof_per_point_four_subgrids_standing_hyps`: instantiation at `H = 3`, `G = 3 ^ 10`,
  `B = 5 * G`, `n = 15 * G` satisfying all standing hypotheses of Section 3.
-/

public section

namespace Papers.arxiv_2404_13486

section MonoUnionPerm

variable {H B : ℕ}

/-- Helper constructing the restricted composition `PEquiv` for block `q`. -/
private def blockComp (σA σB : Equiv.Perm (Fin (H * B))) (q : Fin H) :
    Fin (H * B) ≃. Fin (H * B) where
  toFun r := if rowColor σA r = q then some (σB (σA r)) else none
  invFun c := if colColor σB c = q then some (σA.symm (σB.symm c)) else none
  inv r c := by
    by_cases hr : rowColor σA r = q
    · by_cases hc : colColor σB c = q
      · simp only [hr, hc, ↓reduceIte, Option.some.injEq]
        constructor
        · intro h
          rw [← h, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        · intro h
          rw [← h, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      · simp only [hr, hc, ↓reduceIte, reduceCtorEq, false_iff, Option.some.injEq]
        intro h
        apply hc
        rw [← h]
        apply Fin.ext
        rw [colColor_val, Equiv.symm_apply_apply, ← rowColor_val]
        exact congrArg Fin.val hr
    · by_cases hc : colColor σB c = q
      · simp only [hr, hc, ↓reduceIte, Option.some.injEq, reduceCtorEq, iff_false]
        intro h
        apply hr
        rw [← h]
        apply Fin.ext
        rw [rowColor_val, Equiv.apply_symm_apply, ← colColor_val]
        exact congrArg Fin.val hc
      · simp [hr, hc]

/-- When `σA` is strictly increasing on every block `R_q` (rows with `rowColor σA r = q`), the
sub-permutation `blockA q` is order-preserving onto `[q * B, (q + 1) * B)`, so
`blockC q = blockA q ⊡ blockB q` reduces directly to composition:
`unionPerm hB σA σB r = σB (σA r)`. -/
theorem unionPerm_eq_comp_of_mono (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    (hmono : ∀ r₁ r₂ : Fin (H * B), rowColor σA r₁ = rowColor σA r₂ → r₁ < r₂ → σA r₁ < σA r₂) :
    ∀ r : Fin (H * B), unionPerm hB σA σB r = σB (σA r) := by
  have hcomp : ∀ q : Fin H, blockC hB σA σB q = blockComp σA σB q := by
    intro q
    let Q := blockComp σA σB q
    have hD : distMatrix (Q.toMatrix : Matrix (Fin (H * B)) (Fin (H * B)) ℕ) =
        minPlusProd (distMatrix ((blockA hB σA q).toMatrix : Matrix (Fin (H * B)) (Fin B) ℕ))
          (distMatrix ((blockB hB σB q).toMatrix : Matrix (Fin B) (Fin (H * B)) ℕ)) := by
      ext i j
      rw [minPlusProd_eq_inf']
      have hQ : distMatrix (Q.toMatrix : Matrix (Fin (H * B)) (Fin (H * B)) ℕ) i j =
          (Finset.univ.filter fun r : Fin (H * B) ↦
            i.val ≤ r.val ∧ rowColor σA r = q ∧ (σB (σA r)).val < j.val).card := by
        rw [distMatrix_eq_sum]
        have h1 : ∀ r : Fin (H * B),
            (∑ c : Fin (H * B), if i.val ≤ r.val ∧ c.val < j.val then
              (Q.toMatrix : Matrix (Fin (H * B)) (Fin (H * B)) ℕ) r c else 0) =
            if i.val ≤ r.val ∧ rowColor σA r = q ∧ (σB (σA r)).val < j.val then 1 else 0 := by
          intro r
          have h2 : ∀ c : Fin (H * B),
              (if i.val ≤ r.val ∧ c.val < j.val then
                (Q.toMatrix : Matrix (Fin (H * B)) (Fin (H * B)) ℕ) r c else 0) =
              if c = σB (σA r) then
                (if i.val ≤ r.val ∧ rowColor σA r = q ∧ (σB (σA r)).val < j.val then 1 else 0)
              else 0 := by
            intro c
            simp only [PEquiv.toMatrix_apply, Option.mem_def, Q, blockComp]
            by_cases hc : c = σB (σA r)
            · subst hc
              by_cases h1 : i.val ≤ r.val <;> by_cases h2 : (σB (σA r)).val < j.val <;>
                by_cases h3 : rowColor σA r = q <;> simp [h1, h2, h3]
            · by_cases h3 : rowColor σA r = q
              · simp [hc, h3, Ne.symm hc]
              · simp [hc, h3]
          simp_rw [h2]
          rw [Finset.sum_ite_eq' Finset.univ (σB (σA r))]
          simp
        simp_rw [h1]
        rw [Finset.sum_boole]
        simp
      have hA : ∀ k : Fin (B + 1),
          distMatrix ((blockA hB σA q).toMatrix : Matrix (Fin (H * B)) (Fin B) ℕ) i k =
          (Finset.univ.filter fun r : Fin (H * B) ↦
            i.val ≤ r.val ∧ rowColor σA r = q ∧ (σA r).val % B < k.val).card := by
        intro k
        rw [distMatrix_eq_sum]
        have h1 : ∀ r : Fin (H * B),
            (∑ m : Fin B, if i.val ≤ r.val ∧ m.val < k.val then
              ((blockA hB σA q).toMatrix : Matrix (Fin (H * B)) (Fin B) ℕ) r m else 0) =
            if i.val ≤ r.val ∧ rowColor σA r = q ∧ (σA r).val % B < k.val then 1 else 0 := by
          intro r
          let m₀ : Fin B := ⟨(σA r).val % B, Nat.mod_lt _ hB⟩
          have h2 : ∀ m : Fin B,
              (if i.val ≤ r.val ∧ m.val < k.val then
                ((blockA hB σA q).toMatrix : Matrix (Fin (H * B)) (Fin B) ℕ) r m else 0) =
              if m = m₀ then
                (if i.val ≤ r.val ∧ rowColor σA r = q ∧ (σA r).val % B < k.val then 1 else 0)
              else 0 := by
            intro m
            simp only [PEquiv.toMatrix_apply, Option.mem_def, blockA_eq_some_iff]
            have hdm := Nat.div_add_mod (σA r).val B
            have hiff : (σA r).val = q.val * B + m.val ↔ rowColor σA r = q ∧ m = m₀ := by
              constructor
              · intro heq
                have hdiv : (σA r).val / B = q.val := by
                  rw [heq, mul_comm q.val B, Nat.mul_add_div hB, Nat.div_eq_of_lt m.isLt, add_zero]
                have hmod' : (σA r).val % B = m.val := by
                  rw [heq, mul_comm q.val B, Nat.mul_add_mod, Nat.mod_eq_of_lt m.isLt]
                exact ⟨Fin.ext (by rw [rowColor_val, hdiv]), Fin.ext hmod'.symm⟩
              · rintro ⟨hcol, rfl⟩
                have hdiv : (σA r).val / B = q.val := by rw [← rowColor_val, hcol]
                rw [hdiv, mul_comm] at hdm
                exact hdm.symm
            simp only [hiff]
            by_cases hm : m = m₀
            · subst hm
              by_cases h1 : i.val ≤ r.val <;> by_cases h2 : (σA r).val % B < k.val <;>
                by_cases h3 : rowColor σA r = q <;> simp [m₀, h1, h2, h3]
            · simp [hm]
          simp_rw [h2]
          rw [Finset.sum_ite_eq' Finset.univ m₀]
          simp
        simp_rw [h1]
        rw [Finset.sum_boole]
        simp
      have hB' : ∀ k : Fin (B + 1),
          distMatrix ((blockB hB σB q).toMatrix : Matrix (Fin B) (Fin (H * B)) ℕ) k j =
          (Finset.univ.filter fun r : Fin (H * B) ↦
            k.val ≤ (σA r).val % B ∧ rowColor σA r = q ∧ (σB (σA r)).val < j.val).card := by
        intro k
        rw [distMatrix_eq_sum]
        have h1 : ∀ m : Fin B,
            (∑ c : Fin (H * B), if k.val ≤ m.val ∧ c.val < j.val then
              ((blockB hB σB q).toMatrix : Matrix (Fin B) (Fin (H * B)) ℕ) m c else 0) =
            if k.val ≤ m.val ∧
              (σB ⟨q.val * B + m.val, by
                have := q.isLt; have := m.isLt; nlinarith⟩).val < j.val
            then 1 else 0 := by
          intro m
          let idx : Fin (H * B) := ⟨q.val * B + m.val, by
            have := q.isLt; have := m.isLt; nlinarith⟩
          have h2 : ∀ c : Fin (H * B),
              (if k.val ≤ m.val ∧ c.val < j.val then
                ((blockB hB σB q).toMatrix : Matrix (Fin B) (Fin (H * B)) ℕ) m c else 0) =
              if c = σB idx then
                (if k.val ≤ m.val ∧ (σB idx).val < j.val then 1 else 0)
              else 0 := by
            intro c
            simp only [PEquiv.toMatrix_apply, Option.mem_def, blockB_eq_some_iff]
            have hiff : (σB.symm c).val = q.val * B + m.val ↔ c = σB idx := by
              constructor
              · intro heq
                have hsym : σB.symm c = idx := Fin.ext heq
                rw [← hsym, Equiv.apply_symm_apply]
              · intro h; subst h; rw [Equiv.symm_apply_apply]
            simp only [hiff]
            by_cases hc : c = σB idx
            · subst hc
              by_cases h1 : k.val ≤ m.val <;> by_cases h2 : (σB idx).val < j.val <;> simp [h1, h2]
            · simp [hc]
          simp_rw [h2]
          rw [Finset.sum_ite_eq' Finset.univ (σB idx)]
          simp [idx]
        simp_rw [h1]
        rw [Finset.sum_boole]
        simp only [Nat.cast_id]
        refine Finset.card_bij
          (fun m _ ↦ σA.symm ⟨q.val * B + m.val, by
            have := q.isLt; have := m.isLt; nlinarith⟩) ?_ ?_ ?_
        · intro m hm
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
          have hAeq : (σA (σA.symm ⟨q.val * B + m.val, by
              have := q.isLt; have := m.isLt; nlinarith⟩)).val = q.val * B + m.val := by
            rw [Equiv.apply_symm_apply]
          have hmod : (σA (σA.symm ⟨q.val * B + m.val, by
              have := q.isLt; have := m.isLt; nlinarith⟩)).val % B = m.val := by
            rw [hAeq, mul_comm q.val B, Nat.mul_add_mod, Nat.mod_eq_of_lt m.isLt]
          have hdiv : (σA (σA.symm ⟨q.val * B + m.val, by
              have := q.isLt; have := m.isLt; nlinarith⟩)).val / B = q.val := by
            rw [hAeq, mul_comm q.val B, Nat.mul_add_div hB, Nat.div_eq_of_lt m.isLt, add_zero]
          refine ⟨by rw [hmod]; exact hm.1, Fin.ext (by rw [rowColor_val, hdiv]), ?_⟩
          simpa using hm.2
        · intro m₁ _ m₂ _ h
          have h1 := σA.symm.injective h
          have h2 := congrArg Fin.val h1
          dsimp only at h2
          exact Fin.ext (by omega)
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          let m : Fin B := ⟨(σA r).val % B, Nat.mod_lt _ hB⟩
          have hval : q.val * B + m.val = (σA r).val := by
            have hdiv : (σA r).val / B = q.val := by rw [← rowColor_val, hr.2.1]
            have hdm := Nat.div_add_mod (σA r).val B
            rw [hdiv, mul_comm] at hdm
            exact hdm
          have hidx : (⟨q.val * B + m.val, by
              have := q.isLt; have := m.isLt; nlinarith⟩ : Fin (H * B)) = σA r := Fin.ext hval
          refine ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.1, ?_⟩, ?_⟩
          · rw [hidx]; exact hr.2.2
          · rw [hidx, Equiv.symm_apply_apply]
      apply le_antisymm
      · refine Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ ?_
        rw [hQ, hA k, hB' k]
        have hsub :
            (Finset.univ.filter fun r : Fin (H * B) ↦
              i.val ≤ r.val ∧ rowColor σA r = q ∧ (σB (σA r)).val < j.val) ⊆
            (Finset.univ.filter fun r : Fin (H * B) ↦
              i.val ≤ r.val ∧ rowColor σA r = q ∧ (σA r).val % B < k.val) ∪
            (Finset.univ.filter fun r : Fin (H * B) ↦
              k.val ≤ (σA r).val % B ∧ rowColor σA r = q ∧ (σB (σA r)).val < j.val) := by
          intro r hr
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
          by_cases hlt : (σA r).val % B < k.val
          · exact Or.inl ⟨hr.1, hr.2.1, hlt⟩
          · exact Or.inr ⟨le_of_not_gt hlt, hr.2.1, hr.2.2⟩
        exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      · let R := Finset.univ.filter fun r : Fin (H * B) ↦ i.val ≤ r.val ∧ rowColor σA r = q
        by_cases hne : R.Nonempty
        · let r₀ := R.min' hne
          have hr₀_mem := Finset.mem_filter.mp (Finset.min'_mem R hne)
          let k₀ : Fin (B + 1) := ⟨(σA r₀).val % B, Nat.lt_succ_of_lt (Nat.mod_lt _ hB)⟩
          have hle := Finset.inf'_le (f := fun k : Fin (B + 1) ↦
            distMatrix ((blockA hB σA q).toMatrix : Matrix _ _ ℕ) i k +
            distMatrix ((blockB hB σB q).toMatrix : Matrix _ _ ℕ) k j) (Finset.mem_univ k₀)
          refine le_trans hle ?_
          rw [hA k₀, hB' k₀, hQ]
          have hmod_lt : ∀ r₁ r₂ : Fin (H * B), rowColor σA r₁ = q → rowColor σA r₂ = q →
              ((σA r₁).val % B < (σA r₂).val % B ↔ σA r₁ < σA r₂) := by
            intro r₁ r₂ h1 h2
            have hd1 : (σA r₁).val / B = q.val := by rw [← rowColor_val, h1]
            have hd2 : (σA r₂).val / B = q.val := by rw [← rowColor_val, h2]
            have hdm1 := Nat.div_add_mod (σA r₁).val B
            have hdm2 := Nat.div_add_mod (σA r₂).val B
            rw [hd1] at hdm1; rw [hd2] at hdm2
            change _ ↔ (σA r₁).val < (σA r₂).val
            omega
          have hA0 : (Finset.univ.filter fun r : Fin (H * B) ↦
              i.val ≤ r.val ∧ rowColor σA r = q ∧ (σA r).val % B < k₀.val) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro r _ ⟨hr1, hr2, hr3⟩
            have hrR : r ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr1, hr2⟩
            have hleR : r₀ ≤ r := Finset.min'_le R r hrR
            have hltσ : σA r < σA r₀ := (hmod_lt r r₀ hr2 hr₀_mem.2.2).mp hr3
            rcases eq_or_lt_of_le hleR with rfl | hltR
            · exact lt_irrefl _ hltσ
            · exact lt_asymm hltσ (hmono r₀ r (hr₀_mem.2.2.trans hr2.symm) hltR)
          have hBeq : (Finset.univ.filter fun r : Fin (H * B) ↦
              k₀.val ≤ (σA r).val % B ∧ rowColor σA r = q ∧ (σB (σA r)).val < j.val) =
              (Finset.univ.filter fun r : Fin (H * B) ↦
                i.val ≤ r.val ∧ rowColor σA r = q ∧ (σB (σA r)).val < j.val) := by
            ext r
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hk, hcol, hlt⟩
              refine ⟨?_, hcol, hlt⟩
              by_contra hlti
              push Not at hlti
              have hrlt : r < r₀ := by
                change r.val < r₀.val
                have := hr₀_mem.2.1
                omega
              have hltA := hmono r r₀ (hcol.trans hr₀_mem.2.2.symm) hrlt
              have hltm := (hmod_lt r r₀ hcol hr₀_mem.2.2).mpr hltA
              have : (σA r₀).val % B ≤ (σA r).val % B := hk
              omega
            · rintro ⟨hi, hcol, hlt⟩
              have hrR : r ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hcol⟩
              have hleR : r₀ ≤ r := Finset.min'_le R r hrR
              refine ⟨?_, hcol, hlt⟩
              rcases eq_or_lt_of_le hleR with rfl | hltR
              · exact le_rfl
              · exact le_of_lt ((hmod_lt r₀ r hr₀_mem.2.2 hcol).mpr
                  (hmono r₀ r (hr₀_mem.2.2.trans hcol.symm) hltR))
          rw [hA0, Finset.card_empty, zero_add, hBeq]
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          let k₀ : Fin (B + 1) := Fin.last B
          have hle := Finset.inf'_le (f := fun k : Fin (B + 1) ↦
            distMatrix ((blockA hB σA q).toMatrix : Matrix _ _ ℕ) i k +
            distMatrix ((blockB hB σB q).toMatrix : Matrix _ _ ℕ) k j) (Finset.mem_univ k₀)
          refine le_trans hle ?_
          rw [hA k₀, hB' k₀, hQ]
          have hA0 : (Finset.univ.filter fun r : Fin (H * B) ↦
              i.val ≤ r.val ∧ rowColor σA r = q ∧ (σA r).val % B < k₀.val) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro r _ ⟨hr1, hr2, _⟩
            have : r ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr1, hr2⟩
            rw [hne] at this
            exact Finset.notMem_empty r this
          have hB0 : (Finset.univ.filter fun r : Fin (H * B) ↦
              k₀.val ≤ (σA r).val % B ∧ rowColor σA r = q ∧ (σB (σA r)).val < j.val) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro r _ ⟨hr1, _, _⟩
            have hlt : (σA r).val % B < B := Nat.mod_lt _ hB
            have : B ≤ (σA r).val % B := hr1
            omega
          rw [hA0, hB0, Finset.card_empty, zero_add]
          exact Nat.zero_le _
    have huniq := existsUnique_subPerm_minPlusProd
      (isSubPermMatrix_pequiv_toMatrix (blockA hB σA q))
      (isSubPermMatrix_pequiv_toMatrix (blockB hB σB q))
    have hCeq : (blockC hB σA σB q).toMatrix = (Q.toMatrix : Matrix _ _ ℕ) := by
      have h1 : distMatrix ((blockC hB σA σB q).toMatrix : Matrix _ _ ℕ) =
          minPlusProd (distMatrix ((blockA hB σA q).toMatrix : Matrix _ _ ℕ))
            (distMatrix ((blockB hB σB q).toMatrix : Matrix _ _ ℕ)) := by
        rw [blockC_eq_boxdot]; exact distMatrix_boxdot (blockA hB σA q) (blockB hB σB q)
      exact huniq.unique ⟨isSubPermMatrix_pequiv_toMatrix _, h1⟩
        ⟨isSubPermMatrix_pequiv_toMatrix Q, hD⟩
    ext r c
    have h := congrFun (congrFun hCeq r) c
    simp only [PEquiv.toMatrix_apply, Option.mem_def] at h
    by_cases hmem : blockC hB σA σB q r = some c
    · simp only [hmem, ↓reduceIte] at h
      have hQ : Q r = some c := by by_contra hne; simp [hne] at h
      exact iff_of_true hmem hQ
    · simp only [hmem, ↓reduceIte] at h
      have hQ : Q r ≠ some c := by intro hmemQ; simp [hmemQ] at h
      exact iff_of_false hmem hQ
  intro r
  have h := hcomp (rowColor σA r)
  have h1 : blockC hB σA σB (rowColor σA r) r = blockComp σA σB (rowColor σA r) r := by rw [h]
  change blockC hB σA σB (rowColor σA r) r =
    (if rowColor σA r = rowColor σA r then some (σB (σA r)) else none) at h1
  simp only [↓reduceIte] at h1
  have h2 := (blockC_eq_some_iff hB σA σB (rowColor σA r) r (σB (σA r))).mp h1
  exact h2.2

end MonoUnionPerm

section CounterexampleFamily

/-- Auxiliary `σA` permutation for the counterexample family (`H = 3`, `B = 5 * G`, `n = 15 * G`):
block-swaps `[5G + 1, 6G)` with `[6G, 11G - 1)` while remaining strictly increasing on each color
class `R_0, R_1, R_2`. -/
def cexSigmaA (G : ℕ) : Equiv.Perm (Fin (3 * (5 * G))) where
  toFun r :=
    ⟨if r.val ≤ 5 * G then r.val
     else if r.val < 6 * G then r.val + 5 * G - 1
     else if r.val < 11 * G - 1 then r.val - G + 1
     else r.val, by have := r.isLt; split_ifs <;> omega⟩
  invFun m :=
    ⟨if m.val ≤ 5 * G then m.val
     else if m.val < 10 * G then m.val + G - 1
     else if m.val < 11 * G - 1 then m.val - 5 * G + 1
     else m.val, by have := m.isLt; split_ifs <;> omega⟩
  left_inv r := by
    apply Fin.ext; dsimp only; have := r.isLt
    by_cases h1 : r.val ≤ 5 * G
    · simp only [h1, ↓reduceIte]
    · by_cases h2 : r.val < 6 * G
      · have a1 : ¬ (r.val + 5 * G - 1 ≤ 5 * G) := by omega
        have a2 : ¬ (r.val + 5 * G - 1 < 10 * G) := by omega
        have a3 : r.val + 5 * G - 1 < 11 * G - 1 := by omega
        simp only [h1, h2, a1, a2, a3, ↓reduceIte]; omega
      · by_cases h3 : r.val < 11 * G - 1
        · have a1 : ¬ (r.val - G + 1 ≤ 5 * G) := by omega
          have a2 : r.val - G + 1 < 10 * G := by omega
          simp only [h1, h2, h3, a1, a2, ↓reduceIte]; omega
        · have a1 : ¬ (r.val < 10 * G) := by omega
          simp only [h1, h2, h3, a1, ↓reduceIte]
  right_inv m := by
    apply Fin.ext; dsimp only; have := m.isLt
    by_cases h1 : m.val ≤ 5 * G
    · simp only [h1, ↓reduceIte]
    · by_cases h2 : m.val < 10 * G
      · have a1 : ¬ (m.val + G - 1 ≤ 5 * G) := by omega
        have a2 : ¬ (m.val + G - 1 < 6 * G) := by omega
        have a3 : m.val + G - 1 < 11 * G - 1 := by omega
        simp only [h1, h2, a1, a2, a3, ↓reduceIte]; omega
      · by_cases h3 : m.val < 11 * G - 1
        · have a1 : ¬ (m.val - 5 * G + 1 ≤ 5 * G) := by omega
          have a2 : m.val - 5 * G + 1 < 6 * G := by omega
          simp only [h1, h2, h3, a1, a2, ↓reduceIte]; omega
        · have a1 : ¬ (m.val < 6 * G) := by omega
          simp only [h1, h2, h3, a1, ↓reduceIte]

/-- Base block-reordering permutation before applying the five disjoint swaps inside Block 2. -/
private def cexSigmaBBase (G : ℕ) (hG : 6 ≤ G) : Equiv.Perm (Fin (3 * (5 * G))) where
  toFun m :=
    ⟨if m.val = 0 then 5 * G - 1
     else if m.val < G then 5 * G + m.val
     else if m.val < 5 * G then 10 * G + m.val
     else if m.val = 5 * G then 5 * G
     else if m.val < 10 * G then m.val - (5 * G + 1)
     else m.val - 4 * G, by have := m.isLt; split_ifs <;> omega⟩
  invFun c :=
    ⟨if c.val < 5 * G - 1 then c.val + 5 * G + 1
     else if c.val = 5 * G - 1 then 0
     else if c.val = 5 * G then 5 * G
     else if c.val < 6 * G then c.val - 5 * G
     else if c.val < 11 * G then c.val + 4 * G
     else c.val - 10 * G, by have := c.isLt; split_ifs <;> omega⟩
  left_inv m := by
    apply Fin.ext; dsimp only; have := m.isLt
    by_cases h0 : m.val = 0
    · have a1 : ¬ (5 * G - 1 < 5 * G - 1) := by omega
      simp only [h0, a1, ↓reduceIte]
    · by_cases h1 : m.val < G
      · have a1 : ¬ (5 * G + m.val < 5 * G - 1) := by omega
        have a2 : 5 * G + m.val ≠ 5 * G - 1 := by omega
        have a3 : 5 * G + m.val ≠ 5 * G := by omega
        have a4 : 5 * G + m.val < 6 * G := by omega
        simp only [h0, h1, a1, a2, a3, a4, ↓reduceIte]; omega
      · by_cases h2 : m.val < 5 * G
        · have a1 : ¬ (10 * G + m.val < 5 * G - 1) := by omega
          have a2 : 10 * G + m.val ≠ 5 * G - 1 := by omega
          have a3 : 10 * G + m.val ≠ 5 * G := by omega
          have a4 : ¬ (10 * G + m.val < 6 * G) := by omega
          have a5 : ¬ (10 * G + m.val < 11 * G) := by omega
          simp only [h0, h1, h2, a1, a2, a3, a4, a5, ↓reduceIte]; omega
        · by_cases h3 : m.val = 5 * G
          · have h0' : ¬ (m.val = 0) := h0
            simp only [h0', h1, h2, ↓reduceIte]
            simp only [h3, ↓reduceIte]
            have a1 : ¬ (5 * G < 5 * G - 1) := by omega
            have a2 : 5 * G ≠ 5 * G - 1 := by omega
            simp only [a1, a2, ↓reduceIte]
          · by_cases h4 : m.val < 10 * G
            · have a1 : m.val - (5 * G + 1) < 5 * G - 1 := by omega
              simp only [h0, h1, h2, h3, h4, a1, ↓reduceIte]; omega
            · have a1 : ¬ (m.val - 4 * G < 5 * G - 1) := by omega
              have a2 : m.val - 4 * G ≠ 5 * G - 1 := by omega
              have a3 : m.val - 4 * G ≠ 5 * G := by omega
              have a4 : ¬ (m.val - 4 * G < 6 * G) := by omega
              have a5 : m.val - 4 * G < 11 * G := by omega
              simp only [h0, h1, h2, h3, h4, a1, a2, a3, a4, a5, ↓reduceIte]; omega
  right_inv c := by
    apply Fin.ext; dsimp only; have := c.isLt
    by_cases h0 : c.val < 5 * G - 1
    · have a0 : c.val + 5 * G + 1 ≠ 0 := by omega
      have a1 : ¬ (c.val + 5 * G + 1 < G) := by omega
      have a2 : ¬ (c.val + 5 * G + 1 < 5 * G) := by omega
      have a3 : c.val + 5 * G + 1 ≠ 5 * G := by omega
      have a4 : c.val + 5 * G + 1 < 10 * G := by omega
      simp only [h0, a0, a1, a2, a3, a4, ↓reduceIte]; omega
    · by_cases h1 : c.val = 5 * G - 1
      · simp only [h0, ↓reduceIte]
        simp only [h1, ↓reduceIte]
      · by_cases h2 : c.val = 5 * G
        · simp only [h0, h1, ↓reduceIte]
          simp only [h2, ↓reduceIte]
          have a0 : 5 * G ≠ 0 := by omega
          have a1 : ¬ (5 * G < G) := by omega
          have a2 : ¬ (5 * G < 5 * G) := by omega
          simp only [a0, a1, a2, ↓reduceIte]
        · by_cases h3 : c.val < 6 * G
          · have a0 : c.val - 5 * G ≠ 0 := by omega
            have a1 : c.val - 5 * G < G := by omega
            simp only [h0, h1, h2, h3, a0, a1, ↓reduceIte]; omega
          · by_cases h4 : c.val < 11 * G
            · have a0 : c.val + 4 * G ≠ 0 := by omega
              have a1 : ¬ (c.val + 4 * G < G) := by omega
              have a2 : ¬ (c.val + 4 * G < 5 * G) := by omega
              have a3 : c.val + 4 * G ≠ 5 * G := by omega
              have a4 : ¬ (c.val + 4 * G < 10 * G) := by omega
              simp only [h0, h1, h2, h3, h4, a0, a1, a2, a3, a4, ↓reduceIte]; omega
            · have a0 : c.val - 10 * G ≠ 0 := by omega
              have a1 : ¬ (c.val - 10 * G < G) := by omega
              have a2 : c.val - 10 * G < 5 * G := by omega
              simp only [h0, h1, h2, h3, h4, a0, a1, a2, ↓reduceIte]; omega

/-- Explicit involution on `Fin (3 * (5 * G))` performing the five disjoint swaps
`6G + t ↔ (10 - t) * G + 5` for `t ∈ {0, 1, 2, 3, 4}`. -/
private def cexSwapFn (G : ℕ) (x : ℕ) : ℕ :=
  if x = 6 * G then 10 * G + 5
  else if x = 10 * G + 5 then 6 * G
  else if x = 6 * G + 1 then 9 * G + 5
  else if x = 9 * G + 5 then 6 * G + 1
  else if x = 6 * G + 2 then 8 * G + 5
  else if x = 8 * G + 5 then 6 * G + 2
  else if x = 6 * G + 3 then 7 * G + 5
  else if x = 7 * G + 5 then 6 * G + 3
  else if x = 6 * G + 4 then 6 * G + 5
  else if x = 6 * G + 5 then 6 * G + 4
  else x

private lemma cexSwapFn_invol (G : ℕ) (hG : 6 ≤ G) (x : ℕ) :
    cexSwapFn G (cexSwapFn G x) = x := by
  unfold cexSwapFn
  by_cases h0 : x = 6 * G
  · subst h0; simp only [↓reduceIte]
    have : 10 * G + 5 ≠ 6 * G := by omega
    simp only [this, ↓reduceIte]
  · by_cases h1 : x = 10 * G + 5
    · subst h1; simp only [h0, ↓reduceIte]
    · by_cases h2 : x = 6 * G + 1
      · subst h2; simp only [h0, h1, ↓reduceIte]
        have a1 : 9 * G + 5 ≠ 6 * G := by omega
        have a2 : 9 * G + 5 ≠ 10 * G + 5 := by omega
        have a3 : 9 * G + 5 ≠ 6 * G + 1 := by omega
        simp only [a1, a2, a3, ↓reduceIte]
      · by_cases h3 : x = 9 * G + 5
        · subst h3; simp only [h0, h1, h2, ↓reduceIte]
          have a1 : 6 * G + 1 ≠ 6 * G := by omega
          have a2 : 6 * G + 1 ≠ 10 * G + 5 := by omega
          simp only [a1, a2, ↓reduceIte]
        · by_cases h4 : x = 6 * G + 2
          · subst h4; simp only [h0, h1, h2, h3, ↓reduceIte]
            have a1 : 8 * G + 5 ≠ 6 * G := by omega
            have a2 : 8 * G + 5 ≠ 10 * G + 5 := by omega
            have a3 : 8 * G + 5 ≠ 6 * G + 1 := by omega
            have a4 : 8 * G + 5 ≠ 9 * G + 5 := by omega
            have a5 : 8 * G + 5 ≠ 6 * G + 2 := by omega
            simp only [a1, a2, a3, a4, a5, ↓reduceIte]
          · by_cases h5 : x = 8 * G + 5
            · subst h5; simp only [h0, h1, h2, h3, h4, ↓reduceIte]
              have a1 : 6 * G + 2 ≠ 6 * G := by omega
              have a2 : 6 * G + 2 ≠ 10 * G + 5 := by omega
              have a3 : 6 * G + 2 ≠ 6 * G + 1 := by omega
              have a4 : 6 * G + 2 ≠ 9 * G + 5 := by omega
              simp only [a1, a2, a3, a4, ↓reduceIte]
            · by_cases h6 : x = 6 * G + 3
              · subst h6; simp only [h0, h1, h2, h3, h4, h5, ↓reduceIte]
                have a1 : 7 * G + 5 ≠ 6 * G := by omega
                have a2 : 7 * G + 5 ≠ 10 * G + 5 := by omega
                have a3 : 7 * G + 5 ≠ 6 * G + 1 := by omega
                have a4 : 7 * G + 5 ≠ 9 * G + 5 := by omega
                have a5 : 7 * G + 5 ≠ 6 * G + 2 := by omega
                have a6 : 7 * G + 5 ≠ 8 * G + 5 := by omega
                have a7 : 7 * G + 5 ≠ 6 * G + 3 := by omega
                simp only [a1, a2, a3, a4, a5, a6, a7, ↓reduceIte]
              · by_cases h7 : x = 7 * G + 5
                · subst h7; simp only [h0, h1, h2, h3, h4, h5, h6, ↓reduceIte]
                  have a1 : 6 * G + 3 ≠ 6 * G := by omega
                  have a2 : 6 * G + 3 ≠ 10 * G + 5 := by omega
                  have a3 : 6 * G + 3 ≠ 6 * G + 1 := by omega
                  have a4 : 6 * G + 3 ≠ 9 * G + 5 := by omega
                  have a5 : 6 * G + 3 ≠ 6 * G + 2 := by omega
                  have a6 : 6 * G + 3 ≠ 8 * G + 5 := by omega
                  simp only [a1, a2, a3, a4, a5, a6, ↓reduceIte]
                · by_cases h8 : x = 6 * G + 4
                  · subst h8; simp only [h0, h1, h2, h3, h4, h5, h6, h7, ↓reduceIte]
                    have a1 : 6 * G + 5 ≠ 6 * G := by omega
                    have a2 : 6 * G + 5 ≠ 10 * G + 5 := by omega
                    have a3 : 6 * G + 5 ≠ 6 * G + 1 := by omega
                    have a4 : 6 * G + 5 ≠ 9 * G + 5 := by omega
                    have a5 : 6 * G + 5 ≠ 6 * G + 2 := by omega
                    have a6 : 6 * G + 5 ≠ 8 * G + 5 := by omega
                    have a7 : 6 * G + 5 ≠ 6 * G + 3 := by omega
                    have a8 : 6 * G + 5 ≠ 7 * G + 5 := by omega
                    have a9 : 6 * G + 5 ≠ 6 * G + 4 := by omega
                    simp only [a1, a2, a3, a4, a5, a6, a7, a8, a9, ↓reduceIte]
                  · by_cases h9 : x = 6 * G + 5
                    · subst h9; simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, ↓reduceIte]
                      have a1 : 6 * G + 4 ≠ 6 * G := by omega
                      have a2 : 6 * G + 4 ≠ 10 * G + 5 := by omega
                      have a3 : 6 * G + 4 ≠ 6 * G + 1 := by omega
                      have a4 : 6 * G + 4 ≠ 9 * G + 5 := by omega
                      have a5 : 6 * G + 4 ≠ 6 * G + 2 := by omega
                      have a6 : 6 * G + 4 ≠ 8 * G + 5 := by omega
                      have a7 : 6 * G + 4 ≠ 6 * G + 3 := by omega
                      have a8 : 6 * G + 4 ≠ 7 * G + 5 := by omega
                      simp only [a1, a2, a3, a4, a5, a6, a7, a8, ↓reduceIte]
                    · simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, ↓reduceIte]

private lemma cexSwapFn_lt (G : ℕ) (hG : 6 ≤ G) {x : ℕ} (hx : x < 3 * (5 * G)) :
    cexSwapFn G x < 3 * (5 * G) := by
  unfold cexSwapFn; split_ifs <;> omega

/-- Five disjoint swaps inside `[6G, 11G)` packaged as an involution in `Equiv.Perm`. -/
private def cexSwaps (G : ℕ) (hG : 6 ≤ G) : Equiv.Perm (Fin (3 * (5 * G))) where
  toFun x := ⟨cexSwapFn G x.val, cexSwapFn_lt G hG x.isLt⟩
  invFun x := ⟨cexSwapFn G x.val, cexSwapFn_lt G hG x.isLt⟩
  left_inv x := Fin.ext (cexSwapFn_invol G hG x.val)
  right_inv x := Fin.ext (cexSwapFn_invol G hG x.val)

/-- Auxiliary `σB` permutation for the counterexample family (`H = 3`, `B = 5 * G`, `G ≥ 6`). -/
def cexSigmaB (G : ℕ) (hG : 6 ≤ G) : Equiv.Perm (Fin (3 * (5 * G))) :=
  (cexSigmaBBase G hG).trans (cexSwaps G hG)

private lemma cexSwaps_eq_self_of_lt (G : ℕ) (hG : 6 ≤ G) (x : Fin (3 * (5 * G)))
    (hx : x.val < 6 * G) : cexSwaps G hG x = x := by
  apply Fin.ext
  change cexSwapFn G x.val = x.val
  unfold cexSwapFn
  split_ifs <;> omega

private lemma cexSwaps_apply_five (G : ℕ) (hG : 6 ≤ G) (t : ℕ) (ht : t < 5) :
    (cexSwaps G hG ⟨6 * G + t, by omega⟩).val = (10 - t) * G + 5 := by
  change cexSwapFn G (6 * G + t) = (10 - t) * G + 5
  unfold cexSwapFn
  interval_cases t
  · have h0 : 6 * G + 0 = 6 * G := by omega
    simp only [h0, ↓reduceIte]
  · have a0 : 6 * G + 1 ≠ 6 * G := by omega
    have a1 : 6 * G + 1 ≠ 10 * G + 5 := by omega
    simp only [a0, a1, ↓reduceIte]
  · have a0 : 6 * G + 2 ≠ 6 * G := by omega
    have a1 : 6 * G + 2 ≠ 10 * G + 5 := by omega
    have a2 : 6 * G + 2 ≠ 6 * G + 1 := by omega
    have a3 : 6 * G + 2 ≠ 9 * G + 5 := by omega
    simp only [a0, a1, a2, a3, ↓reduceIte]
  · have a0 : 6 * G + 3 ≠ 6 * G := by omega
    have a1 : 6 * G + 3 ≠ 10 * G + 5 := by omega
    have a2 : 6 * G + 3 ≠ 6 * G + 1 := by omega
    have a3 : 6 * G + 3 ≠ 9 * G + 5 := by omega
    have a4 : 6 * G + 3 ≠ 6 * G + 2 := by omega
    have a5 : 6 * G + 3 ≠ 8 * G + 5 := by omega
    simp only [a0, a1, a2, a3, a4, a5, ↓reduceIte]
  · have a0 : 6 * G + 4 ≠ 6 * G := by omega
    have a1 : 6 * G + 4 ≠ 10 * G + 5 := by omega
    have a2 : 6 * G + 4 ≠ 6 * G + 1 := by omega
    have a3 : 6 * G + 4 ≠ 9 * G + 5 := by omega
    have a4 : 6 * G + 4 ≠ 6 * G + 2 := by omega
    have a5 : 6 * G + 4 ≠ 8 * G + 5 := by omega
    have a6 : 6 * G + 4 ≠ 6 * G + 3 := by omega
    have a7 : 6 * G + 4 ≠ 7 * G + 5 := by omega
    simp only [a0, a1, a2, a3, a4, a5, a6, a7, ↓reduceIte]

private lemma div_5G_eq {G x : ℕ} (hG : 0 < G) (hx : x < 15 * G) :
    x / (5 * G) = if x < 5 * G then 0 else if x < 10 * G then 1 else 2 := by
  have h5G : 0 < 5 * G := by omega
  by_cases h1 : x < 5 * G
  · simp only [h1, ↓reduceIte]; exact Nat.div_eq_of_lt h1
  · by_cases h2 : x < 10 * G
    · simp only [h1, h2, ↓reduceIte]
      have hdecomp : x = (5 * G) * 1 + (x - 5 * G) := by omega
      rw [hdecomp, Nat.mul_add_div h5G, Nat.div_eq_of_lt (by omega), add_zero]
    · simp only [h1, h2, ↓reduceIte]
      have hdecomp : x = (5 * G) * 2 + (x - 10 * G) := by omega
      rw [hdecomp, Nat.mul_add_div h5G, Nat.div_eq_of_lt (by omega), add_zero]

private lemma cex_rowColor_val (G : ℕ) (hG : 6 ≤ G) (r : Fin (3 * (5 * G))) :
    (rowColor (cexSigmaA G) r).val =
      if r.val < 5 * G then 0
      else if r.val = 5 * G ∨ (6 * G ≤ r.val ∧ r.val < 11 * G - 1) then 1
      else 2 := by
  rw [rowColor_val, div_5G_eq (by omega) (by have := (cexSigmaA G r).isLt; omega)]
  change (if (if r.val ≤ 5 * G then r.val
      else if r.val < 6 * G then r.val + 5 * G - 1
      else if r.val < 11 * G - 1 then r.val - G + 1
      else r.val) < 5 * G then 0
    else if (if r.val ≤ 5 * G then r.val
      else if r.val < 6 * G then r.val + 5 * G - 1
      else if r.val < 11 * G - 1 then r.val - G + 1
      else r.val) < 10 * G then 1 else 2) = _
  have hr := r.isLt
  by_cases h1 : r.val < 5 * G
  · have a1 : r.val ≤ 5 * G := by omega
    simp only [h1, a1, ↓reduceIte]
  · by_cases h2 : r.val = 5 * G
    · have a1 : r.val ≤ 5 * G := by omega
      have a2 : r.val < 10 * G := by omega
      have a3 : r.val = 5 * G ∨ (6 * G ≤ r.val ∧ r.val < 11 * G - 1) := Or.inl h2
      simp only [h1, a1, a2, a3, ↓reduceIte]
    · by_cases h3 : r.val < 6 * G
      · have a1 : ¬ (r.val ≤ 5 * G) := by omega
        have a2 : ¬ (r.val + 5 * G - 1 < 5 * G) := by omega
        have a3 : ¬ (r.val + 5 * G - 1 < 10 * G) := by omega
        have a4 : ¬ (r.val = 5 * G ∨ (6 * G ≤ r.val ∧ r.val < 11 * G - 1)) := by omega
        simp only [h1, h3, a1, a2, a3, a4, ↓reduceIte]
      · by_cases h4 : r.val < 11 * G - 1
        · have a1 : ¬ (r.val ≤ 5 * G) := by omega
          have a2 : ¬ (r.val - G + 1 < 5 * G) := by omega
          have a3 : r.val - G + 1 < 10 * G := by omega
          have a4 : r.val = 5 * G ∨ (6 * G ≤ r.val ∧ r.val < 11 * G - 1) := Or.inr ⟨by omega, h4⟩
          simp only [a4, ↓reduceIte]
          simp only [h1, h3, h4, a1, a2, a3, ↓reduceIte]
        · have a1 : ¬ (r.val ≤ 5 * G) := by omega
          have a2 : ¬ (r.val < 10 * G) := by omega
          have a3 : ¬ (r.val = 5 * G ∨ (6 * G ≤ r.val ∧ r.val < 11 * G - 1)) := by omega
          simp only [a3, ↓reduceIte]
          simp only [h1, h3, h4, a1, a2, ↓reduceIte]

private lemma cexSigmaA_mono (G : ℕ) (hG : 6 ≤ G) :
    ∀ r₁ r₂ : Fin (3 * (5 * G)),
      rowColor (cexSigmaA G) r₁ = rowColor (cexSigmaA G) r₂ → r₁ < r₂ →
      cexSigmaA G r₁ < cexSigmaA G r₂ := by
  intro r₁ r₂ hcol hlt
  have h1 := congrArg Fin.val hcol
  rw [cex_rowColor_val G hG r₁, cex_rowColor_val G hG r₂] at h1
  change (if r₁.val ≤ 5 * G then r₁.val
      else if r₁.val < 6 * G then r₁.val + 5 * G - 1
      else if r₁.val < 11 * G - 1 then r₁.val - G + 1 else r₁.val) <
    (if r₂.val ≤ 5 * G then r₂.val
      else if r₂.val < 6 * G then r₂.val + 5 * G - 1
      else if r₂.val < 11 * G - 1 then r₂.val - G + 1 else r₂.val)
  have hr1 : r₁.val < 3 * (5 * G) := r₁.isLt
  have hr2 : r₂.val < 3 * (5 * G) := r₂.isLt
  have hlt' : r₁.val < r₂.val := hlt
  split_ifs at h1 ⊢ <;> omega

private lemma cex_unionPerm_eq (G : ℕ) (hG : 6 ≤ G) (r : Fin (3 * (5 * G))) :
    unionPerm (show 0 < 5 * G by omega) (cexSigmaA G) (cexSigmaB G hG) r =
      cexSigmaB G hG (cexSigmaA G r) :=
  unionPerm_eq_comp_of_mono (show 0 < 5 * G by omega) (cexSigmaA G) (cexSigmaB G hG)
    (cexSigmaA_mono G hG) r

private lemma cex_unionPerm_color1_lt (G : ℕ) (hG : 6 ≤ G) (r : Fin (3 * (5 * G)))
    (hc : (rowColor (cexSigmaA G) r).val = 1) :
    (unionPerm (show 0 < 5 * G by omega) (cexSigmaA G) (cexSigmaB G hG) r).val < 6 * G := by
  rw [cex_unionPerm_eq G hG r]
  have hA_range : 5 * G ≤ (cexSigmaA G r).val ∧ (cexSigmaA G r).val < 10 * G := by
    rw [rowColor_val, div_5G_eq (by omega) (by have := (cexSigmaA G r).isLt; omega)] at hc
    split_ifs at hc <;> omega
  have hbase_lt : (cexSigmaBBase G hG (cexSigmaA G r)).val < 6 * G := by
    change (if (cexSigmaA G r).val = 0 then 5 * G - 1
      else if (cexSigmaA G r).val < G then 5 * G + (cexSigmaA G r).val
      else if (cexSigmaA G r).val < 5 * G then 10 * G + (cexSigmaA G r).val
      else if (cexSigmaA G r).val = 5 * G then 5 * G
      else if (cexSigmaA G r).val < 10 * G then (cexSigmaA G r).val - (5 * G + 1)
      else (cexSigmaA G r).val - 4 * G) < 6 * G
    split_ifs <;> omega
  simp only [cexSigmaB, Equiv.trans_apply]
  rw [cexSwaps_eq_self_of_lt G hG _ hbase_lt]
  exact hbase_lt

private lemma cex_unionPerm_five (G : ℕ) (hG : 6 ≤ G) (t : ℕ) (ht : t < 5) :
    (unionPerm (show 0 < 5 * G by omega) (cexSigmaA G) (cexSigmaB G hG)
      ⟨5 * G + 1 + t, by omega⟩).val = (10 - t) * G + 5 := by
  rw [cex_unionPerm_eq G hG]
  have hA : cexSigmaA G ⟨5 * G + 1 + t, by omega⟩ = ⟨10 * G + t, by omega⟩ := by
    apply Fin.ext; simp only [cexSigmaA, Equiv.coe_fn_mk]; split_ifs <;> omega
  have hB : cexSigmaBBase G hG ⟨10 * G + t, by omega⟩ = ⟨6 * G + t, by omega⟩ := by
    apply Fin.ext; simp only [cexSigmaBBase, Equiv.coe_fn_mk]; split_ifs <;> omega
  simp only [cexSigmaB, Equiv.trans_apply, hA, hB]
  exact cexSwaps_apply_five G hG t ht

private lemma cex_blockDist_eq_card (G : ℕ) (hG : 6 ≤ G) (q : Fin 3)
    (i j : Fin (3 * (5 * G) + 1)) :
    blockDist (show 0 < 5 * G by omega) (cexSigmaA G) (cexSigmaB G hG) q i j =
      (Finset.univ.filter fun r : Fin (3 * (5 * G)) ↦
        i.val ≤ r.val ∧ rowColor (cexSigmaA G) r = q ∧
        (unionPerm (show 0 < 5 * G by omega) (cexSigmaA G) (cexSigmaB G hG) r).val < j.val).card
    := by
  have hB : 0 < 5 * G := by omega
  rw [blockDist_eq_distMatrix, distMatrix_eq_sum]
  have h1 : ∀ r : Fin (3 * (5 * G)),
      (∑ c : Fin (3 * (5 * G)), if i.val ≤ r.val ∧ c.val < j.val then
        ((blockC hB (cexSigmaA G) (cexSigmaB G hG) q).toMatrix : Matrix _ _ ℕ) r c else 0) =
      if i.val ≤ r.val ∧ rowColor (cexSigmaA G) r = q ∧
        (unionPerm hB (cexSigmaA G) (cexSigmaB G hG) r).val < j.val then 1 else 0 := by
    intro r
    let c₀ := unionPerm hB (cexSigmaA G) (cexSigmaB G hG) r
    have h2 : ∀ c : Fin (3 * (5 * G)),
        (if i.val ≤ r.val ∧ c.val < j.val then
          ((blockC hB (cexSigmaA G) (cexSigmaB G hG) q).toMatrix : Matrix _ _ ℕ) r c else 0) =
        if c = c₀ then
          (if i.val ≤ r.val ∧ rowColor (cexSigmaA G) r = q ∧ c₀.val < j.val then 1 else 0)
        else 0 := by
      intro c
      simp only [PEquiv.toMatrix_apply, Option.mem_def, blockC_eq_some_iff]
      by_cases hc : c = c₀
      · subst hc
        by_cases h1 : i.val ≤ r.val <;> by_cases h2 : c₀.val < j.val <;>
          by_cases h3 : rowColor (cexSigmaA G) r = q <;> simp [h1, h2, h3, c₀]
      · simp [hc, c₀, Ne.symm hc]
    simp_rw [h2]
    rw [Finset.sum_ite_eq' Finset.univ c₀]
    simp only [Finset.mem_univ, ↓reduceIte]
    rfl
  simp_rw [h1]
  rw [Finset.sum_boole]
  simp

private lemma cex_blockDelta_01 (G : ℕ) (hG : 6 ≤ G)
    (i j : Fin (3 * (5 * G) + 1)) (hi1 : 5 * G ≤ i.val) (hi2 : i.val ≤ 6 * G)
    (hj1 : 6 * G ≤ j.val) :
    blockDelta (show 0 < 5 * G by omega) (cexSigmaA G) (cexSigmaB G hG) ⟨0, by decide⟩
      ⟨1, by decide⟩ i j = if i.val = 5 * G then 0 else 1 := by
  have hB : 0 < 5 * G := by omega
  have hlt : (⟨0, by decide⟩ : Fin 3) < ⟨1, by decide⟩ := by decide
  rw [blockDelta_explicit hB (cexSigmaA G) (cexSigmaB G hG) hlt i j]
  have hsum1 : (∑ x : Fin 3, if (⟨0, by decide⟩ : Fin 3) < x ∧ x ≤ ⟨1, by decide⟩ then
      (blockDist hB (cexSigmaA G) (cexSigmaB G hG) x 0 j : ℤ) else 0) =
      (blockDist hB (cexSigmaA G) (cexSigmaB G hG) ⟨1, by decide⟩ 0 j : ℤ) := by
    rw [Fin.sum_univ_three]; simp
  have hsum2 : (∑ x : Fin 3, if (⟨0, by decide⟩ : Fin 3) ≤ x ∧ x < ⟨1, by decide⟩ then
      (blockDist hB (cexSigmaA G) (cexSigmaB G hG) x i (Fin.last (3 * (5 * G))) : ℤ) else 0) =
      (blockDist hB (cexSigmaA G) (cexSigmaB G hG) ⟨0, by decide⟩ i
        (Fin.last (3 * (5 * G))) : ℤ) := by
    rw [Fin.sum_univ_three]; simp
  rw [hsum1, hsum2]
  have hD0_0 : ∀ k : Fin (3 * (5 * G) + 1),
      blockDist hB (cexSigmaA G) (cexSigmaB G hG) ⟨0, by decide⟩ i k = 0 := by
    intro k
    rw [cex_blockDist_eq_card G hG, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro r _ ⟨hr1, hr2, _⟩
    have := congrArg Fin.val hr2
    rw [cex_rowColor_val G hG] at this
    split_ifs at this; omega
  rw [hD0_0 j, hD0_0 (Fin.last (3 * (5 * G)))]
  have hD1_eq : ∀ k : Fin (3 * (5 * G) + 1), 6 * G ≤ k.val →
      blockDist hB (cexSigmaA G) (cexSigmaB G hG) ⟨1, by decide⟩ 0 k -
      blockDist hB (cexSigmaA G) (cexSigmaB G hG) ⟨1, by decide⟩ i k =
      if i.val = 5 * G then 0 else 1 := by
    intro k hk
    rw [cex_blockDist_eq_card G hG, cex_blockDist_eq_card G hG]
    let S0 := Finset.univ.filter fun r : Fin (3 * (5 * G)) ↦
      0 ≤ r.val ∧ rowColor (cexSigmaA G) r = ⟨1, by decide⟩ ∧
      (unionPerm hB (cexSigmaA G) (cexSigmaB G hG) r).val < k.val
    let Si := Finset.univ.filter fun r : Fin (3 * (5 * G)) ↦
      i.val ≤ r.val ∧ rowColor (cexSigmaA G) r = ⟨1, by decide⟩ ∧
      (unionPerm hB (cexSigmaA G) (cexSigmaB G hG) r).val < k.val
    have hsub : Si ⊆ S0 := by
      intro r hr
      simp only [S0, Si, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      exact ⟨Nat.zero_le _, hr.2⟩
    have hdiff : S0 \ Si = if i.val = 5 * G then ∅ else {⟨5 * G, by omega⟩} := by
      split_ifs with heq
      · rw [Finset.sdiff_eq_empty_iff_subset]
        intro r hr
        simp only [S0, Si, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        have hc := congrArg Fin.val hr.2.1
        rw [cex_rowColor_val G hG] at hc
        refine ⟨by split_ifs at hc <;> omega, hr.2⟩
      · ext r
        simp only [S0, Si, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        constructor
        · rintro ⟨⟨_, hcol, _⟩, hnot⟩
          have hc := congrArg Fin.val hcol
          rw [cex_rowColor_val G hG] at hc
          have hlti : r.val < i.val := by
            by_contra hge; exact hnot ⟨le_of_not_gt hge, hcol, by
              have := cex_unionPerm_color1_lt G hG r (congrArg Fin.val hcol); omega⟩
          apply Fin.ext
          change r.val = 5 * G
          change (if r.val < 5 * G then 0
            else if r.val = 5 * G ∨ (6 * G ≤ r.val ∧ r.val < 11 * G - 1) then 1 else 2) = 1 at hc
          split_ifs at hc <;> omega
        · intro hr
          subst hr
          have hcol : rowColor (cexSigmaA G) ⟨5 * G, by omega⟩ = ⟨1, by decide⟩ := by
            apply Fin.ext; rw [cex_rowColor_val G hG]
            change (if 5 * G < 5 * G then 0
              else if 5 * G = 5 * G ∨ (6 * G ≤ 5 * G ∧ 5 * G < 11 * G - 1) then 1 else 2) = 1
            split_ifs <;> omega
          have hlt := cex_unionPerm_color1_lt G hG ⟨5 * G, by omega⟩ (congrArg Fin.val hcol)
          refine ⟨⟨Nat.zero_le _, hcol, by omega⟩, ?_⟩
          rintro ⟨hge, _, _⟩
          have : i.val ≤ 5 * G := hge
          omega
    have hcard := Finset.card_sdiff_of_subset hsub
    rw [hdiff] at hcard
    change S0.card - Si.card = _
    have hle : Si.card ≤ S0.card := Finset.card_le_card hsub
    split_ifs at hcard ⊢
    · simp only [Finset.card_empty] at hcard; omega
    · simp only [Finset.card_singleton] at hcard; omega
  have h1 := hD1_eq j hj1
  have hle : blockDist hB (cexSigmaA G) (cexSigmaB G hG) ⟨1, by decide⟩ i j ≤
      blockDist hB (cexSigmaA G) (cexSigmaB G hG) ⟨1, by decide⟩ 0 j := by
    rw [cex_blockDist_eq_card G hG, cex_blockDist_eq_card G hG]
    refine Finset.card_le_card fun r hr ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact ⟨Nat.zero_le _, hr.2⟩
  split_ifs at h1 ⊢ <;> omega

private lemma cex_blockDelta_12 (G : ℕ) (hG : 6 ≤ G)
    (i j : Fin (3 * (5 * G) + 1)) (hj1 : 6 * G ≤ j.val) :
    blockDelta (show 0 < 5 * G by omega) (cexSigmaA G) (cexSigmaB G hG) ⟨1, by decide⟩
      ⟨2, by decide⟩ i j =
      ((Finset.univ.filter fun r : Fin (3 * (5 * G)) ↦
        r.val < i.val ∧ rowColor (cexSigmaA G) r = ⟨2, by decide⟩ ∧
        (unionPerm (show 0 < 5 * G by omega) (cexSigmaA G) (cexSigmaB G hG) r).val < j.val).card :
        ℤ) := by
  have hB : 0 < 5 * G := by omega
  have hlt : (⟨1, by decide⟩ : Fin 3) < ⟨2, by decide⟩ := by decide
  rw [blockDelta_explicit hB (cexSigmaA G) (cexSigmaB G hG) hlt i j]
  have hsum1 : (∑ x : Fin 3, if (⟨1, by decide⟩ : Fin 3) < x ∧ x ≤ ⟨2, by decide⟩ then
      (blockDist hB (cexSigmaA G) (cexSigmaB G hG) x 0 j : ℤ) else 0) =
      (blockDist hB (cexSigmaA G) (cexSigmaB G hG) ⟨2, by decide⟩ 0 j : ℤ) := by
    rw [Fin.sum_univ_three]; simp
  have hsum2 : (∑ x : Fin 3, if (⟨1, by decide⟩ : Fin 3) ≤ x ∧ x < ⟨2, by decide⟩ then
      (blockDist hB (cexSigmaA G) (cexSigmaB G hG) x i (Fin.last (3 * (5 * G))) : ℤ) else 0) =
      (blockDist hB (cexSigmaA G) (cexSigmaB G hG) ⟨1, by decide⟩ i
        (Fin.last (3 * (5 * G))) : ℤ) := by
    rw [Fin.sum_univ_three]; simp
  rw [hsum1, hsum2]
  have hD1eq : blockDist hB (cexSigmaA G) (cexSigmaB G hG) ⟨1, by decide⟩ i j =
      blockDist hB (cexSigmaA G) (cexSigmaB G hG) ⟨1, by decide⟩ i (Fin.last (3 * (5 * G))) := by
    rw [cex_blockDist_eq_card G hG, cex_blockDist_eq_card G hG]
    congr 1
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2, (unionPerm hB _ _ r).isLt⟩
    · rintro ⟨h1, h2, _⟩
      have hlt1 := cex_unionPerm_color1_lt G hG r (congrArg Fin.val h2)
      exact ⟨h1, h2, by omega⟩
  rw [hD1eq]
  have hD2_0 := cex_blockDist_eq_card G hG ⟨2, by decide⟩ 0 j
  have hD2_i := cex_blockDist_eq_card G hG ⟨2, by decide⟩ i j
  simp only [Fin.val_zero] at hD2_0
  let S0 := Finset.univ.filter fun r : Fin (3 * (5 * G)) ↦
    0 ≤ r.val ∧ rowColor (cexSigmaA G) r = ⟨2, by decide⟩ ∧
    (unionPerm hB (cexSigmaA G) (cexSigmaB G hG) r).val < j.val
  let Si := Finset.univ.filter fun r : Fin (3 * (5 * G)) ↦
    i.val ≤ r.val ∧ rowColor (cexSigmaA G) r = ⟨2, by decide⟩ ∧
    (unionPerm hB (cexSigmaA G) (cexSigmaB G hG) r).val < j.val
  have hsub : Si ⊆ S0 := by
    intro r hr
    simp only [S0, Si, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact ⟨Nat.zero_le _, hr.2⟩
  have hsdiff : S0 \ Si = Finset.univ.filter fun r : Fin (3 * (5 * G)) ↦
      r.val < i.val ∧ rowColor (cexSigmaA G) r = ⟨2, by decide⟩ ∧
      (unionPerm hB (cexSigmaA G) (cexSigmaB G hG) r).val < j.val := by
    ext r
    simp only [S0, Si, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨_, hc, hj⟩, hnot⟩
      exact ⟨by by_contra hge; exact hnot ⟨le_of_not_gt hge, hc, hj⟩, hc, hj⟩
    · rintro ⟨hlt, hc, hj⟩
      exact ⟨⟨Nat.zero_le _, hc, hj⟩, fun h ↦ not_le_of_gt hlt h.1⟩
  have hcard := Finset.card_sdiff_of_subset hsub
  rw [hsdiff] at hcard
  have hle : Si.card ≤ S0.card := Finset.card_le_card hsub
  have hS0 : blockDist hB (cexSigmaA G) (cexSigmaB G hG) ⟨2, by decide⟩ 0 j = S0.card := hD2_0
  have hSi : blockDist hB (cexSigmaA G) (cexSigmaB G hG) ⟨2, by decide⟩ i j = Si.card := hD2_i
  rw [hS0, hSi]
  omega

/-- **Parametric Case-1 Disproof of `main.tex:629-631`**:
for every `G ≥ 6`, taking `H = 3`, `B = 5 * G`, `n = 15 * G`, `σA = cexSigmaA G`, and
`σB = cexSigmaB G hG`, the single point `r₀ = 5 * G` is added by `PointAddedToSubgrid`
(`main.tex:627`) into **at least 5 distinct subgrids `(5, 6), (5, 7), (5, 8), (5, 9), (5, 10)`**,
and **every one of those 5 subgrids contains an interesting point** (`SubgridHasInteresting`). -/
theorem counterexample_point_added_to_five_interesting_subgrids (G : ℕ) (hG : 6 ≤ G) :
    ∀ J : ℕ, 6 ≤ J → J ≤ 10 →
      SubgridHasInteresting (by decide : 0 < 3) (by omega : 0 < 5 * G)
        (cexSigmaA G) (cexSigmaB G hG) G 5 J ∧
      PointAddedToSubgrid (by decide : 0 < 3) (by omega : 0 < 5 * G)
        (cexSigmaA G) (cexSigmaB G hG) G ⟨5 * G, by omega⟩ 5 J := by
  have hH : 0 < 3 := by decide
  have hB : 0 < 5 * G := by omega
  intro J hJ1 hJ2
  have hopt_5G : ∀ j : Fin (3 * (5 * G) + 1), 6 * G ≤ j.val →
      blockOpt hH hB (cexSigmaA G) (cexSigmaB G hG) ⟨5 * G, by omega⟩ j = ⟨0, by decide⟩ := by
    intro j hj
    rw [blockOpt_eq_iff]
    refine ⟨fun p hp ↦ absurd hp (by change ¬ p.val < 0; omega), fun r hr ↦ ?_⟩
    have h01 := cex_blockDelta_01 G hG ⟨5 * G, by omega⟩ j le_rfl (by simp; omega) hj
    have h12 := cex_blockDelta_12 G hG ⟨5 * G, by omega⟩ j hj
    have h12_0 : (Finset.univ.filter fun u : Fin (3 * (5 * G)) ↦
        u.val < 5 * G ∧ rowColor (cexSigmaA G) u = ⟨2, by decide⟩ ∧
        (unionPerm hB (cexSigmaA G) (cexSigmaB G hG) u).val < j.val) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro u _ ⟨hu1, hu2, _⟩
      have := congrArg Fin.val hu2
      rw [cex_rowColor_val G hG] at this
      split_ifs at this
    simp only [↓reduceIte] at h01
    rw [h12_0, Finset.card_empty, Nat.cast_zero] at h12
    rw [blockDelta_eq_sub] at h01 h12
    fin_cases r
    · exact absurd hr (lt_irrefl _)
    · dsimp only; omega
    · dsimp only; omega
  have hopt_gt0 : ∀ i j : Fin (3 * (5 * G) + 1),
      5 * G + 1 ≤ i.val → i.val ≤ 6 * G → 6 * G ≤ j.val →
      (⟨0, by decide⟩ : Fin 3) < blockOpt hH hB (cexSigmaA G) (cexSigmaB G hG) i j := by
    intro i j hi1 hi2 hj
    have h01 := cex_blockDelta_01 G hG i j (by omega) hi2 hj
    have hne : i.val ≠ 5 * G := by omega
    simp only [hne, ↓reduceIte] at h01
    rw [blockDelta_eq_sub] at h01
    by_contra hle
    have h0 : blockOpt hH hB (cexSigmaA G) (cexSigmaB G hG) i j = ⟨0, by decide⟩ := by
      apply Fin.ext
      change (blockOpt hH hB (cexSigmaA G) (cexSigmaB G hG) i j).val = 0
      have : ¬ (0 < (blockOpt hH hB (cexSigmaA G) (cexSigmaB G hG) i j).val) := hle
      omega
    have hmin := blockF_blockOpt_le hH hB (cexSigmaA G) (cexSigmaB G hG) i j ⟨1, by decide⟩
    rw [h0] at hmin
    omega
  constructor
  · let t := 10 - J
    have ht : t < 5 := by omega
    have hJt : 10 - t = J := by omega
    have hJlt : J * G + 5 < 3 * (5 * G) := by nlinarith
    let r_t : Fin (3 * (5 * G)) := ⟨5 * G + 1 + t, by omega⟩
    let c_t : Fin (3 * (5 * G)) := ⟨J * G + 5, hJlt⟩
    have hin : InSubgrid G 5 J r_t c_t := by
      rw [inSubgrid_iff]
      refine ⟨by simp [r_t]; omega, by simp [r_t]; omega, by simp [c_t], by simp [c_t]; nlinarith⟩
    have hcard_lt : ∀ (i j : Fin (3 * (5 * G) + 1)),
        5 * G + 1 ≤ i.val → i.val ≤ 5 * G + 1 + t → j.val ≤ J * G + 6 →
        (Finset.univ.filter fun u : Fin (3 * (5 * G)) ↦
          u.val < i.val ∧ rowColor (cexSigmaA G) u = ⟨2, by decide⟩ ∧
          (unionPerm hB (cexSigmaA G) (cexSigmaB G hG) u).val < j.val) = ∅ := by
      intro i j _ hi2 hj2
      rw [Finset.filter_eq_empty_iff]
      intro u _ ⟨hu1, hu2, hu3⟩
      have hc := congrArg Fin.val hu2
      rw [cex_rowColor_val G hG] at hc
      change (if u.val < 5 * G then 0
        else if u.val = 5 * G ∨ (6 * G ≤ u.val ∧ u.val < 11 * G - 1) then 1 else 2) = 2 at hc
      have hu_ge : 5 * G + 1 ≤ u.val := by split_ifs at hc <;> omega
      let s := u.val - (5 * G + 1)
      have hs : s < t := by omega
      have hu_eq_val : 5 * G + 1 + s = u.val := by dsimp only [s]; omega
      have hs_lt : 5 * G + 1 + s < 3 * (5 * G) := hu_eq_val ▸ u.isLt
      have huEq : u = ⟨5 * G + 1 + s, hs_lt⟩ := Fin.ext hu_eq_val.symm
      have hp : (unionPerm hB (cexSigmaA G) (cexSigmaB G hG) u).val = (10 - s) * G + 5 := by
        rw [huEq]; exact cex_unionPerm_five G hG s (lt_trans hs ht)
      have hgeJ : (J + 1) * G ≤ (10 - s) * G := Nat.mul_le_mul_right G (by omega)
      nlinarith
    have hopt_eq1 : ∀ (i j : Fin (3 * (5 * G) + 1)),
        5 * G + 1 ≤ i.val → i.val ≤ 6 * G → 6 * G ≤ j.val →
        blockDelta hB (cexSigmaA G) (cexSigmaB G hG) ⟨1, by decide⟩ ⟨2, by decide⟩ i j = 0 →
        blockOpt hH hB (cexSigmaA G) (cexSigmaB G hG) i j = ⟨1, by decide⟩ := by
      intro i j hi1 hi2 hj h12
      have h01 := cex_blockDelta_01 G hG i j (by omega) hi2 hj
      have hne : i.val ≠ 5 * G := by omega
      simp only [hne, ↓reduceIte] at h01
      rw [blockDelta_eq_sub] at h01 h12
      rw [blockOpt_eq_iff]
      refine ⟨fun p hp ↦ ?_, fun r hr ↦ ?_⟩
      · fin_cases p
        · dsimp only; omega
        · exact absurd hp (lt_irrefl _)
        · exact absurd hp (by decide)
      · fin_cases r
        · exact absurd hr (by decide)
        · exact absurd hr (lt_irrefl _)
        · dsimp only; omega
    have hopt_00 : blockOpt hH hB (cexSigmaA G) (cexSigmaB G hG) r_t.castSucc c_t.castSucc =
        ⟨1, by decide⟩ := by
      apply hopt_eq1 _ _ (by simp [r_t]) (by simp [r_t]; omega) (by simp [c_t]; nlinarith)
      rw [cex_blockDelta_12 G hG _ _ (by simp [c_t]; nlinarith)]
      rw [hcard_lt _ _ (by simp [r_t]) (by simp [r_t]) (by simp [c_t])]
      simp
    have hopt_01 : blockOpt hH hB (cexSigmaA G) (cexSigmaB G hG) r_t.castSucc c_t.succ =
        ⟨1, by decide⟩ := by
      apply hopt_eq1 _ _ (by simp [r_t]) (by simp [r_t]; omega) (by simp [c_t]; nlinarith)
      rw [cex_blockDelta_12 G hG _ _ (by simp [c_t]; nlinarith)]
      rw [hcard_lt _ _ (by simp [r_t]) (by simp [r_t]) (by simp [c_t])]
      simp
    have hopt_10 : blockOpt hH hB (cexSigmaA G) (cexSigmaB G hG) r_t.succ c_t.castSucc =
        ⟨1, by decide⟩ := by
      apply hopt_eq1 _ _ (by simp [r_t]; omega) (by simp [r_t]; omega) (by simp [c_t]; nlinarith)
      rw [cex_blockDelta_12 G hG _ _ (by simp [c_t]; nlinarith)]
      have hemp : (Finset.univ.filter fun u : Fin (3 * (5 * G)) ↦
          u.val < r_t.succ.val ∧ rowColor (cexSigmaA G) u = ⟨2, by decide⟩ ∧
          (unionPerm hB (cexSigmaA G) (cexSigmaB G hG) u).val < c_t.castSucc.val) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro u _ ⟨hu1, hu2, hu3⟩
        have hc := congrArg Fin.val hu2
        rw [cex_rowColor_val G hG] at hc
        change (if u.val < 5 * G then 0
          else if u.val = 5 * G ∨ (6 * G ≤ u.val ∧ u.val < 11 * G - 1) then 1 else 2) = 2 at hc
        have hu_ge : 5 * G + 1 ≤ u.val := by split_ifs at hc <;> omega
        let s := u.val - (5 * G + 1)
        have hs : s ≤ t := by simp [r_t] at hu1; omega
        have hu_eq_val : 5 * G + 1 + s = u.val := by dsimp only [s]; omega
        have hs_lt : 5 * G + 1 + s < 3 * (5 * G) := hu_eq_val ▸ u.isLt
        have huEq : u = ⟨5 * G + 1 + s, hs_lt⟩ := Fin.ext hu_eq_val.symm
        have hp : (unionPerm hB (cexSigmaA G) (cexSigmaB G hG) u).val = (10 - s) * G + 5 := by
          rw [huEq]; exact cex_unionPerm_five G hG s (lt_of_le_of_lt hs ht)
        have hgeJ : J * G ≤ (10 - s) * G := Nat.mul_le_mul_right G (by omega)
        simp only [c_t, Fin.val_castSucc] at hu3
        nlinarith
      rw [hemp]; simp
    have hopt_11 : blockOpt hH hB (cexSigmaA G) (cexSigmaB G hG) r_t.succ c_t.succ =
        ⟨2, by decide⟩ := by
      have h01 := cex_blockDelta_01 G hG r_t.succ c_t.succ (by simp [r_t]; omega)
        (by simp [r_t]; omega) (by simp [c_t]; nlinarith)
      have hne : r_t.succ.val ≠ 5 * G := by simp [r_t]; omega
      simp only [hne, ↓reduceIte] at h01
      have h12 := cex_blockDelta_12 G hG r_t.succ c_t.succ (by simp [c_t]; nlinarith)
      have hmem : r_t ∈ Finset.univ.filter fun u : Fin (3 * (5 * G)) ↦
          u.val < r_t.succ.val ∧ rowColor (cexSigmaA G) u = ⟨2, by decide⟩ ∧
          (unionPerm hB (cexSigmaA G) (cexSigmaB G hG) u).val < c_t.succ.val := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [r_t], ?_, ?_⟩
        · apply Fin.ext; rw [cex_rowColor_val G hG]; simp only [r_t]; split_ifs <;> omega
        · have hp := cex_unionPerm_five G hG t ht
          simp only [r_t, c_t, Fin.val_succ]
          rw [hp, hJt]; omega
      have hpos : 0 < (Finset.univ.filter fun u : Fin (3 * (5 * G)) ↦
          u.val < r_t.succ.val ∧ rowColor (cexSigmaA G) u = ⟨2, by decide⟩ ∧
          (unionPerm hB (cexSigmaA G) (cexSigmaB G hG) u).val < c_t.succ.val).card :=
        Finset.card_pos.mpr ⟨r_t, hmem⟩
      rw [blockDelta_eq_sub] at h01 h12
      rw [blockOpt_eq_iff]
      refine ⟨fun p hp ↦ ?_, fun r hr ↦ ?_⟩
      · fin_cases p
        · dsimp only; omega
        · dsimp only; omega
        · exact absurd hp (lt_irrefl _)
      · fin_cases r
        · exact absurd hr (by decide)
        · exact absurd hr (by decide)
        · exact absurd hr (lt_irrefl _)
    refine (subgridHasInteresting_iff hH hB (cexSigmaA G) (cexSigmaB G hG) G 5 J).mpr
      ⟨r_t, c_t, hin, ?_⟩
    rw [isInteresting_iff, hopt_00, hopt_01, hopt_10, hopt_11]
    exact ⟨rfl, rfl, by decide⟩
  · let r₀ : Fin (3 * (5 * G)) := ⟨5 * G, by omega⟩
    rw [pointAddedToSubgrid_iff]
    refine ⟨⟨0, by decide⟩, by simp, Or.inr (by rw [cex_rowColor_val G hG]; simp), Or.inl ?_⟩
    rw [rowPiercedInSubgrid_iff]
    have hc₀ : (subgridBound (3 * (5 * G)) G J).val = J * G := by
      rw [subgridBound_val]; exact min_eq_left (by nlinarith)
    have hc₁ : (subgridBound (3 * (5 * G)) G (J + 1)).val = (J + 1) * G := by
      rw [subgridBound_val]; exact min_eq_left (by nlinarith)
    refine ⟨by simp, by simp; omega, by nlinarith, ?_, ?_⟩
    · have hrEq : r₀.castSucc = ⟨5 * G, by omega⟩ := Fin.ext rfl
      rw [hrEq, hopt_5G _ (by nlinarith)]
    · exact hopt_gt0 r₀.succ (subgridBound (3 * (5 * G)) G (J + 1))
        (by simp [r₀]) (by simp [r₀]; omega) (by nlinarith)

/-- **Standing-Hypothesis Case-1 Disproof of `main.tex:629-631`**:
under **all** standing parameter hypotheses of Section 3 (`H = 3`, `G = H ^ 10 = 59049`,
`n = 15 * G`, `G ≤ n`, `H ∣ n`, `G ∣ n`), there exist permutations `σA, σB : Equiv.Perm (Fin n)`
and a point `r₀ : Fin n` such that `r₀` is added by the procedure of `main.tex:627` to **strictly
more than 4** distinct subgrids `(I, J)` that each contain an interesting point. -/
theorem disproof_per_point_four_subgrids_standing_hyps :
    ∃ (H B G M : ℕ) (hH : 0 < H) (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
      (r₀ : Fin (H * B)),
      G = H ^ 10 ∧ G ≤ H * B ∧ H ∣ H * B ∧ G ∣ H * B ∧ M * G = H * B ∧
      4 < (Finset.univ.filter fun p : Fin M × Fin M ↦
        SubgridHasInteresting hH hB σA σB G p.1.val p.2.val ∧
        PointAddedToSubgrid hH hB σA σB G r₀ p.1.val p.2.val).card := by
  let G := 3 ^ 10
  have hG : 6 ≤ G := by decide
  refine ⟨3, 5 * G, G, 15, by decide, by omega, cexSigmaA G, cexSigmaB G hG, ⟨5 * G, by omega⟩,
    rfl, by omega, ⟨5 * G, rfl⟩, ⟨15, by ring⟩, by ring, ?_⟩
  let S5 : Finset (Fin 15 × Fin 15) :=
    {(⟨5, by decide⟩, ⟨6, by decide⟩), (⟨5, by decide⟩, ⟨7, by decide⟩),
     (⟨5, by decide⟩, ⟨8, by decide⟩), (⟨5, by decide⟩, ⟨9, by decide⟩),
     (⟨5, by decide⟩, ⟨10, by decide⟩)}
  have hS5card : S5.card = 5 := by decide
  have hsub : S5 ⊆ Finset.univ.filter fun p : Fin 15 × Fin 15 ↦
      SubgridHasInteresting (by decide) (by omega) (cexSigmaA G) (cexSigmaB G hG) G
        p.1.val p.2.val ∧
      PointAddedToSubgrid (by decide) (by omega) (cexSigmaA G) (cexSigmaB G hG) G
        ⟨5 * G, by omega⟩ p.1.val p.2.val := by
    intro p hp
    have hmain := counterexample_point_added_to_five_interesting_subgrids G hG
    simp only [S5, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmain 6 (by omega) (by omega)⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmain 7 (by omega) (by omega)⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmain 8 (by omega) (by omega)⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmain 9 (by omega) (by omega)⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmain 10 (by omega) (by omega)⟩
  have hle := Finset.card_le_card hsub
  omega

end CounterexampleFamily

end Papers.arxiv_2404_13486
