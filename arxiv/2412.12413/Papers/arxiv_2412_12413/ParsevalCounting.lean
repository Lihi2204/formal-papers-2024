module

public import Papers.arxiv_2412_12413.ParsevalOrbits

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Tactic.Positivity
import PaperLib.Combinatorics.Enumerative.Twelvefold

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Senen-Cerda, "The suboptimality
   ratio of projective measurements restricted to low-rank subspaces", arXiv:2412.12413 (v1),
   https://arxiv.org/abs/2412.12413v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Aggregated Cycle-Factor Counting with Position Multiplicities

Formalization in Lean with standard axioms of balanced relative-position cycle realizations,
position-multiplicity bounds, and aggregated cycle-factor counting over permutations and position
assignments for non-diagonal Parseval cycle factors from Appendices A.1, A.2, A.4, and A.5 of
Albert Senen-Cerda, *"The suboptimality ratio of projective measurements restricted to low-rank
subspaces"*, `arXiv:2412.12413v1`.

## Main declarations

- `Papers.arxiv_2412_12413.isBalancedPos`,
  `Papers.arxiv_2412_12413.cycleFactorOfBalancedPos`: characterization and construction of
  balanced cycle factors from relative-position assignments `pos : Fin k → Fin r`.
- `Papers.arxiv_2412_12413.posMult`,
  `Papers.arxiv_2412_12413.posMult_eq_one_of_isDiagonal`,
  `Papers.arxiv_2412_12413.posMult_le_factorial`,
  `Papers.arxiv_2412_12413.posMult_pos_of_mem`: number of relative-position maps realizing a
  cycle factor $V \in B(\ell, \pi)$, uniqueness in the diagonal case, and $k!$ upper bound.
- `Papers.arxiv_2412_12413.mem_multSetOfDoubleOrbit_of_mem_allAppearingFactors`: frequency
  domination characterization of edge-multiplicity vectors for appearing cycle factors.
- `Papers.arxiv_2412_12413.sum_posMult_mult_eq_le`,
  `Papers.arxiv_2412_12413.sum_posMult_counting_cycles_higher`: exact aggregated upper bound
  eliminating redundant vertex-pair and factorial overcounting across permutations and
  position assignments for $n(V) > n(\ell)$.

## Source correspondence

- Source LaTeX (`arXiv:2412.12413v1`),
  `Suboptimality-projective-measurements-restricted-low-rank-subspaces.tex`:
  - Appendix A.1 (Eq. (110) at line 1794): `isBalancedPos`, `cycleFactorOfBalancedPos`,
    `posMult`, `posMult_eq_one_of_isDiagonal`.
  - Appendix A.2 and Appendix A.4 (lines 2158–2690, Lemma 16 at line 2603, Eq. (151) at
    line 2610): `mem_multSetOfDoubleOrbit_of_mem_allAppearingFactors`, `sum_posMult_mult_eq_le`,
    `sum_posMult_counting_cycles_higher`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators InnerProductSpace Nat

namespace Papers.arxiv_2412_12413

open scoped Papers.arxiv_2412_12413

/-! ### Balanced Position Realizations and Position Multiplicities -/

section BalancedPositions

/-- Balancedness predicate on relative-position assignments `pos : Fin k → Fin r` for fixed
block-index tuple $\ell$ and permutation $\pi \in S_{T r}$. -/
@[expose] def isBalancedPos {T r k : ℕ} (ℓ : ExpIndex T k)
    (π : Equiv.Perm (Fin (T * r))) (pos : Fin k → Fin r) : Prop :=
  ∀ x : Fin (T * r),
    ((Finset.univ.val.map fun j : Fin k ↦
        (permVertex π (ℓ j) (pos j), permVertex π (ℓ j) (pos (finNext j)))).filter
      (fun e ↦ e.1 = x)).card =
    ((Finset.univ.val.map fun j : Fin k ↦
        (permVertex π (ℓ j) (pos j), permVertex π (ℓ j) (pos (finNext j)))).filter
      (fun e ↦ e.2 = x)).card

instance instDecidablePredIsBalancedPos {T r k : ℕ} (ℓ : ExpIndex T k)
    (π : Equiv.Perm (Fin (T * r))) : DecidablePred (isBalancedPos ℓ π) :=
  fun pos ↦ inferInstanceAs (Decidable (∀ x : Fin (T * r),
    ((Finset.univ.val.map fun j : Fin k ↦
        (permVertex π (ℓ j) (pos j), permVertex π (ℓ j) (pos (finNext j)))).filter
      (fun e ↦ e.1 = x)).card =
    ((Finset.univ.val.map fun j : Fin k ↦
        (permVertex π (ℓ j) (pos j), permVertex π (ℓ j) (pos (finNext j)))).filter
      (fun e ↦ e.2 = x)).card))

theorem isBalancedPos_iff {T r k : ℕ} (ℓ : ExpIndex T k)
    (π : Equiv.Perm (Fin (T * r))) (pos : Fin k → Fin r) :
    isBalancedPos ℓ π pos ↔
      ∀ x : Fin (T * r),
        (Finset.univ.filter fun j : Fin k ↦ permVertex π (ℓ j) (pos j) = x).card =
          (Finset.univ.filter fun j : Fin k ↦
            permVertex π (ℓ j) (pos (finNext j)) = x).card := by
  refine forall_congr' fun x ↦ ?_
  simp only [Multiset.filter_map, Multiset.card_map]
  rfl

/-- Cycle factor constructed from a balanced relative-position assignment `pos`. -/
@[expose] def cycleFactorOfBalancedPos {T r k : ℕ} (ℓ : ExpIndex T k)
    (π : Equiv.Perm (Fin (T * r))) (pos : Fin k → Fin r)
    (hbal : isBalancedPos ℓ π pos) : CycleFactor (T * r) k where
  edges := Finset.univ.val.map fun j : Fin k ↦
    (permVertex π (ℓ j) (pos j), permVertex π (ℓ j) (pos (finNext j)))
  card_eq := by simp
  balanced := hbal

theorem cycleFactorOfBalancedPos_mem {T r k : ℕ} (ℓ : ExpIndex T k)
    (π : Equiv.Perm (Fin (T * r))) (pos : Fin k → Fin r)
    (hbal : isBalancedPos ℓ π pos) :
    cycleFactorOfBalancedPos ℓ π pos hbal ∈ appearingFactors T r k ℓ π :=
  (mem_appearingFactors_iff ℓ π _).mpr ⟨pos, rfl⟩

theorem cycleFactorOfBalancedPos_eval {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] {T r k : ℕ} (ℓ : ExpIndex T k)
    (π : Equiv.Perm (Fin (T * r))) (pos : Fin k → Fin r)
    (hbal : isBalancedPos ℓ π pos) (v : Fin (T * r) → S) :
    (cycleFactorOfBalancedPos ℓ π pos hbal).eval v =
      ∏ j : Fin k, ⟪v (permVertex π (ℓ j) (pos j)),
        v (permVertex π (ℓ j) (pos (finNext j)))⟫_ℂ := by
  rw [CycleFactor.eval_def]
  change ((Finset.univ.val.map fun j : Fin k ↦
      (permVertex π (ℓ j) (pos j), permVertex π (ℓ j) (pos (finNext j)))).map
      fun e ↦ ⟪v e.1, v e.2⟫_ℂ).prod = _
  rw [Multiset.map_map]
  rfl

theorem cycleFactorOfBalancedPos_mult {T r k : ℕ} (ℓ : ExpIndex T k)
    (π : Equiv.Perm (Fin (T * r))) (pos : Fin k → Fin r)
    (hbal : isBalancedPos ℓ π pos) (i : Fin (T * r)) :
    (cycleFactorOfBalancedPos ℓ π pos hbal).mult i =
      (Finset.univ.filter fun j : Fin k ↦ permVertex π (ℓ j) (pos j) = i).card := by
  rw [CycleFactor.mult_def, cycleFactorOfBalancedPos, Multiset.filter_map, Multiset.card_map]
  rfl

/-- Number of relative-position maps `pos : Fin k → Fin r` generating a given edge multiset
$V \in B(\ell, \pi)$ for block-index tuple $\ell$ and permutation $\pi$. -/
@[expose] def posMult {T r k : ℕ} (ℓ : ExpIndex T k) (π : Equiv.Perm (Fin (T * r)))
    (V : CycleFactor (T * r) k) : ℕ :=
  (Finset.univ.filter fun pos : Fin k → Fin r ↦
    (Finset.univ.val.map fun j : Fin k ↦
      (permVertex π (ℓ j) (pos j), permVertex π (ℓ j) (pos (finNext j)))) = V.edges).card

theorem posMult_def {T r k : ℕ} (ℓ : ExpIndex T k) (π : Equiv.Perm (Fin (T * r)))
    (V : CycleFactor (T * r) k) :
    posMult ℓ π V =
      (Finset.univ.filter fun pos : Fin k → Fin r ↦
        (Finset.univ.val.map fun j : Fin k ↦
          (permVertex π (ℓ j) (pos j), permVertex π (ℓ j) (pos (finNext j)))) =
          V.edges).card := rfl

theorem posMult_pos_of_mem {T r k : ℕ} {ℓ : ExpIndex T k}
    {π : Equiv.Perm (Fin (T * r))} {V : CycleFactor (T * r) k}
    (hV : V ∈ appearingFactors T r k ℓ π) : 0 < posMult ℓ π V := by
  obtain ⟨pos, hpos⟩ := (mem_appearingFactors_iff ℓ π V).mp hV
  exact Finset.card_pos.mpr ⟨pos, Finset.mem_filter.mpr ⟨Finset.mem_univ pos, hpos⟩⟩

private lemma iterate_finNext_val_counting {k : ℕ} (n : ℕ) (j : Fin k) :
    (finNext^[n] j).1 = (j.1 + n) % k := by
  induction n with
  | zero => simp [Nat.mod_eq_of_lt j.2]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change ((finNext^[n] j).1 + 1) % k = (j.1 + (n + 1)) % k
    rw [ih, Nat.mod_add_mod, Nat.add_assoc]

theorem posMult_eq_one_of_isDiagonal {T r k : ℕ} (hk : 1 ≤ k)
    {ℓ : ExpIndex T k} {π : Equiv.Perm (Fin (T * r))} {V : CycleFactor (T * r) k}
    (hV : V ∈ appearingFactors T r k ℓ π) (hdiag : V.isDiagonal) :
    posMult ℓ π V = 1 := by
  obtain ⟨pos₀, hpos₀⟩ := (mem_appearingFactors_iff ℓ π V).mp hV
  have hconst : ∀ (pos : Fin k → Fin r),
      (Finset.univ.val.map fun j : Fin k ↦
        (permVertex π (ℓ j) (pos j), permVertex π (ℓ j) (pos (finNext j)))) = V.edges →
      pos = pos₀ := fun pos hpos ↦ by
    have hstep : ∀ (p : Fin k → Fin r),
        (Finset.univ.val.map fun j : Fin k ↦
          (permVertex π (ℓ j) (p j), permVertex π (ℓ j) (p (finNext j)))) = V.edges →
        ∀ j : Fin k, p j = p ⟨0, hk⟩ := fun p hp ↦ by
      have hn : ∀ n : ℕ, p (finNext^[n] ⟨0, hk⟩) = p ⟨0, hk⟩ := fun n ↦ by
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [Function.iterate_succ_apply']
          set j := finNext^[n] ⟨0, hk⟩
          have hedge : (permVertex π (ℓ j) (p j), permVertex π (ℓ j) (p (finNext j))) ∈
              V.edges := by
            rw [← hp]
            exact Multiset.mem_map.mpr ⟨j, Finset.mem_val.mpr (Finset.mem_univ j), rfl⟩
          have heq : permVertex π (ℓ j) (p j) = permVertex π (ℓ j) (p (finNext j)) :=
            hdiag _ hedge
          exact (congrArg Prod.snd (@permVertex_injective T r π
            (ℓ j, p j) (ℓ j, p (finNext j)) heq)).symm.trans ih
      intro j
      have hj : finNext^[j.1] ⟨0, hk⟩ = j := by
        ext
        rw [iterate_finNext_val_counting j.1 ⟨0, hk⟩, zero_add, Nat.mod_eq_of_lt j.2]
      exact hj ▸ hn j.1
    have hp1 := hstep pos hpos
    have hp0 := hstep pos₀ hpos₀
    have h0_eq : pos ⟨0, hk⟩ = pos₀ ⟨0, hk⟩ := by
      have hm1 : (permVertex π (ℓ ⟨0, hk⟩) (pos ⟨0, hk⟩),
          permVertex π (ℓ ⟨0, hk⟩) (pos (finNext ⟨0, hk⟩))) ∈ V.edges := by
        rw [← hpos]
        exact Multiset.mem_map.mpr ⟨⟨0, hk⟩, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
      rw [← hpos₀] at hm1
      obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hm1
      have hfst : permVertex π (ℓ j) (pos₀ j) = permVertex π (ℓ ⟨0, hk⟩) (pos ⟨0, hk⟩) :=
        congrArg Prod.fst hj
      have hq : pos₀ j = pos ⟨0, hk⟩ :=
        congrArg Prod.snd (@permVertex_injective T r π (ℓ j, pos₀ j)
          (ℓ ⟨0, hk⟩, pos ⟨0, hk⟩) hfst)
      exact hq.symm.trans (hp0 j)
    funext j
    rw [hp1 j, h0_eq, ← hp0 j]
  have hfilt : (Finset.univ.filter fun pos : Fin k → Fin r ↦
      (Finset.univ.val.map fun j : Fin k ↦
        (permVertex π (ℓ j) (pos j), permVertex π (ℓ j) (pos (finNext j)))) = V.edges) =
      {pos₀} := by
    ext pos
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨hconst pos, fun h ↦ h ▸ hpos₀⟩
  rw [posMult, hfilt, Finset.card_singleton]

theorem posMult_le_factorial {T r k : ℕ} (ℓ : ExpIndex T k)
    (π : Equiv.Perm (Fin (T * r))) (V : CycleFactor (T * r) k) :
    posMult ℓ π V ≤ k ! := by
  classical
  set Spos := Finset.univ.filter fun pos : Fin k → Fin r ↦
    (Finset.univ.val.map fun j : Fin k ↦
      (permVertex π (ℓ j) (pos j), permVertex π (ℓ j) (pos (finNext j)))) = V.edges with hSpos_def
  by_cases hne : Spos.Nonempty
  · obtain ⟨pos₀, hpos₀_mem⟩ := hne
    have hpos₀ : (Finset.univ.val.map fun j : Fin k ↦
        (permVertex π (ℓ j) (pos₀ j), permVertex π (ℓ j) (pos₀ (finNext j)))) = V.edges :=
      (Finset.mem_filter.mp hpos₀_mem).2
    let edge₀ : Fin k → Fin (T * r) × Fin (T * r) := fun j ↦
      (permVertex π (ℓ j) (pos₀ j), permVertex π (ℓ j) (pos₀ (finNext j)))
    have hperm : ∀ pos ∈ Spos, ∃ σ : Equiv.Perm (Fin k),
        ∀ j : Fin k,
          (permVertex π (ℓ j) (pos j), permVertex π (ℓ j) (pos (finNext j))) = edge₀ (σ j) := by
      intro pos hpos_mem
      have hpos : (Finset.univ.val.map fun j : Fin k ↦
          (permVertex π (ℓ j) (pos j), permVertex π (ℓ j) (pos (finNext j)))) = V.edges :=
        (Finset.mem_filter.mp hpos_mem).2
      let edge₁ : Fin k → Fin (T * r) × Fin (T * r) := fun j ↦
        (permVertex π (ℓ j) (pos j), permVertex π (ℓ j) (pos (finNext j)))
      have hfib : ∀ e : Fin (T * r) × Fin (T * r),
          (Finset.univ.filter fun j : Fin k ↦ edge₁ j = e).card =
            (Finset.univ.filter fun j : Fin k ↦ edge₀ j = e).card := fun e ↦ by
        have h1 : (Finset.univ.filter fun j : Fin k ↦ edge₁ j = e).card =
            (Finset.univ.val.map edge₁).count e := by
          rw [Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map,
            ← Finset.card_val, Finset.filter_val]
          exact congrArg Multiset.card (Multiset.filter_congr fun j _ ↦ eq_comm)
        have h0 : (Finset.univ.filter fun j : Fin k ↦ edge₀ j = e).card =
            (Finset.univ.val.map edge₀).count e := by
          rw [Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map,
            ← Finset.card_val, Finset.filter_val]
          exact congrArg Multiset.card (Multiset.filter_congr fun j _ ↦ eq_comm)
        rw [h1, h0]
        change (Finset.univ.val.map edge₁).count e = (Finset.univ.val.map edge₀).count e
        rw [hpos, hpos₀]
      obtain ⟨σ, hσ⟩ := perm_of_fiber_card_eq edge₁ edge₀ hfib
      exact ⟨σ, fun j ↦ (hσ j).symm⟩
    let permMap : Spos → Equiv.Perm (Fin k) := fun p ↦ Classical.choose (hperm p.1 p.2)
    have hpermMap : ∀ (p : Spos) (j : Fin k),
        (permVertex π (ℓ j) (p.1 j), permVertex π (ℓ j) (p.1 (finNext j))) =
          edge₀ (permMap p j) := fun p ↦ Classical.choose_spec (hperm p.1 p.2)
    have hpermMap_inj : Function.Injective permMap := by
      intro p₁ p₂ heq
      refine Subtype.ext (funext fun j ↦ ?_)
      have hj1 := hpermMap p₁ j
      have hj2 := hpermMap p₂ j
      rw [heq] at hj1
      have hfst : permVertex π (ℓ j) (p₁.1 j) = permVertex π (ℓ j) (p₂.1 j) :=
        congrArg Prod.fst (hj1.trans hj2.symm)
      exact congrArg Prod.snd (@permVertex_injective T r π (ℓ j, p₁.1 j) (ℓ j, p₂.1 j) hfst)
    rw [posMult, ← hSpos_def, ← Fintype.card_coe Spos]
    exact (Fintype.card_le_of_injective permMap hpermMap_inj).trans_eq
      (by rw [Fintype.card_perm, Fintype.card_fin])
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [posMult, ← hSpos_def, hne, Finset.card_empty]
    exact Nat.zero_le _

end BalancedPositions

/-! ### Frequency Domination and Aggregated Cycle-Factor Counting -/

section AggregatedCycleCounting

private lemma finset_sort_map_equiv {α : Type*} (s : Finset α) (f : α → ℕ) :
    ∃ e : Fin s.card ≃ s,
      ∀ i : Fin s.card, f (e i).1 = ((s.val.map f).sort (· ≥ ·))[i.1]'(by simp) := by
  classical
  set L : List ℕ := (s.val.map f).sort (· ≥ ·)
  have hL_len : L.length = s.card := by simp [L]
  obtain ⟨l₀, hl₀⟩ := Quotient.exists_rep s.val
  have hl₀_nodup : l₀.Nodup := by
    have hs := s.nodup; rw [← hl₀] at hs; exact Multiset.coe_nodup.mp hs
  have hperm : List.Perm L (l₀.map f) := by
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq, ← hl₀]; rfl
  have hcomp : Relation.Comp (fun x1 x2 ↦ x1 = List.map f x2) List.Perm L l₀ :=
    (List.eq_map_comp_perm f).symm ▸ hperm
  obtain ⟨l₁, hl₁_map, hl₁_perm⟩ := hcomp
  have hl₁_nodup : l₁.Nodup := hl₁_perm.nodup_iff.mpr hl₀_nodup
  have hl₁_len : l₁.length = s.card := by rw [← List.length_map f, ← hl₁_map, hL_len]
  have hl₁_mem : ∀ x, x ∈ l₁ ↔ x ∈ s := fun x ↦ by
    rw [hl₁_perm.mem_iff, ← Finset.mem_val, ← hl₀]
    exact Multiset.mem_coe
  let g : Fin s.card → s := fun i ↦
    ⟨l₁[i.1]'(Nat.lt_of_lt_of_eq i.2 hl₁_len.symm), (hl₁_mem _).mp (List.getElem_mem _)⟩
  have hbij : Function.Bijective g := by
    refine (Fintype.bijective_iff_injective_and_card g).mpr ⟨fun i₁ i₂ h ↦ ?_, by simp⟩
    exact Fin.ext (hl₁_nodup.getElem_inj_iff.mp (congrArg Subtype.val h))
  refine ⟨Equiv.ofBijective g hbij, fun i ↦ ?_⟩
  change f l₁[i.1] = L[i.1]
  calc f l₁[i.1] = (l₁.map f)[i.1]'(by simp [hl₁_len]) := (List.getElem_map f).symm
    _ = L[i.1] := by simp only [hl₁_map]

private lemma exists_multFrequencySupportEquiv_counting {m k : ℕ} (κ : Fin m → ℕ)
    (hsum : ∑ i : Fin m, κ i = k) :
    ∃ e : { j : Fin k // 0 < (@multFrequency m k κ).val j } ≃ { i : Fin m // 0 < κ i },
      ∀ j, κ (e j).1 = (@multFrequency m k κ).val j.1 := by
  classical
  set S : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ 0 < κ i
  have hlist : ((Multiset.map κ S.val).sort (· ≥ ·)) = sortedPosList κ := by
    change ((Multiset.map κ (Finset.univ.filter fun i : Fin m ↦ 0 < κ i).val).sort (· ≥ ·)) =
      ((Finset.univ.val.map κ).filter (0 < ·)).sort (· ≥ ·)
    rw [Finset.filter_val, Multiset.filter_map]
    rfl
  have hcard : S.card = (sortedPosList κ).length := by
    rw [← hlist, Multiset.length_sort, Multiset.card_map, Finset.card_val]
  have hlen : S.card ≤ k := by
    calc S.card = ∑ _ ∈ S, 1 := by simp
      _ ≤ ∑ i ∈ S, κ i := Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.mp hi).2
      _ ≤ ∑ i : Fin m, κ i := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ = k := hsum
  obtain ⟨eS, heS⟩ := finset_sort_map_equiv S κ
  let eJ : { j : Fin k // 0 < (@multFrequency m k κ).val j } ≃ Fin S.card :=
    { toFun := fun ⟨j, hj⟩ ↦ ⟨j.1, by
        rw [multFrequency_apply_of_sum_eq hsum] at hj
        by_contra hnot
        rw [List.getD_eq_default _ _ (by omega)] at hj
        omega⟩
      invFun := fun ⟨i, hi⟩ ↦ ⟨⟨i, lt_of_lt_of_le hi hlen⟩, by
        rw [multFrequency_apply_of_sum_eq hsum, List.getD_eq_getElem _ _ (hcard ▸ hi)]
        have hmem : (sortedPosList κ)[i]'(hcard ▸ hi) ∈ sortedPosList κ := List.getElem_mem _
        have hmem' : (sortedPosList κ)[i]'(hcard ▸ hi) ∈
            ((Finset.univ.val.map κ).filter (0 < ·)).sort (· ≥ ·) := hmem
        rw [Multiset.mem_sort, Multiset.mem_filter] at hmem'
        exact hmem'.2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  refine ⟨(eJ.trans eS).trans (Equiv.subtypeEquivRight fun i ↦ by simp [S]), fun j ↦ ?_⟩
  change κ (eS (eJ j)).1 = (@multFrequency m k κ).val j.1
  rw [heS, multFrequency_apply_of_sum_eq hsum]
  have hlt : (eJ j).1 < (sortedPosList κ).length := hcard ▸ (eJ j).2
  change ((Multiset.map κ S.val).sort (· ≥ ·))[(eJ j).1] = (sortedPosList κ).getD (eJ j).1 0
  rw [List.getD_eq_getElem _ _ hlt]
  simp only [hlist]

/-- Any cycle factor $V \in B(\Gamma)$ has multiplicity vector `V.mult` in
`multSetOfDoubleOrbit T r k V.numDistinct Γ.toDoubleOrbit`. -/
theorem mem_multSetOfDoubleOrbit_of_mem_allAppearingFactors {T r k : ℕ} (hk : 1 ≤ k)
    {Γ : ExpFactorData T r k} {V : CycleFactor (T * r) k}
    (hV : V ∈ allAppearingFactors T r k Γ.index) :
    V.mult ∈ multSetOfDoubleOrbit T r k V.numDistinct Γ.toDoubleOrbit := by
  classical
  rw [mem_multSetOfDoubleOrbit_iff]
  refine ⟨mem_multSet_iff.mpr ⟨V.sum_mult, rfl⟩, ?_⟩
  obtain ⟨π, hVπ⟩ := (mem_allAppearingFactors_iff Γ.index V).mp hV
  obtain ⟨γ, hγ, rfl⟩ := (mem_appearingFactors_iff_validCycle Γ.index π V).mp hVπ
  have hcon := constraints_cycle π Γ hγ
  have hb_mem : ∀ x : Fin (T * r), x ∈ γ.toCycleFactor.support →
      permBlock π x ∈ Γ.support := fun x hx ↦ by
    obtain ⟨y, hy⟩ := (γ.toCycleFactor.mem_support_iff_exists_fst x).mp hx
    exact (hcon.1 (x, y) hy).2
  have hsum_block : ∀ t : Fin T,
      ∑ x ∈ γ.toCycleFactor.support.filter (fun x ↦ permBlock π x = t),
        γ.toCycleFactor.mult x = expIndexMult Γ.index t := fun t ↦ by
    have hmult_j : ∀ x : Fin (T * r), γ.toCycleFactor.mult x =
        (Finset.univ.filter fun j : Fin k ↦ permVertex π (Γ.index j) (γ.pos j) = x).card :=
      fun x ↦ by
        rw [CycleFactor.mult_def]
        change ((Finset.univ.val.map fun j : Fin k ↦
          (permVertex π (γ.block j) (γ.pos j),
            permVertex π (γ.block j) (γ.pos (finNext j)))).filter (·.1 = x)).card = _
        rw [Multiset.filter_map, Multiset.card_map, hγ]
        rfl
    simp_rw [hmult_j, Finset.card_filter]
    rw [Finset.sum_comm, expIndexMult_def, Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_supp : permVertex π (Γ.index j) (γ.pos j) ∈ γ.toCycleFactor.support := by
      rw [γ.toCycleFactor.mem_support_iff_exists_fst]
      refine ⟨permVertex π (Γ.index j) (γ.pos (finNext j)), ?_⟩
      rw [← hγ]
      exact Multiset.mem_map.mpr ⟨j, Finset.mem_val.mpr (Finset.mem_univ j), rfl⟩
    by_cases hj : Γ.index j = t
    · subst hj
      simp only [↓reduceIte]
      exact (Finset.sum_eq_single (permVertex π (Γ.index j) (γ.pos j))
        (fun x _ hne ↦ ite_eq_right hne.symm)
        (fun hnot ↦ False.elim (hnot (Finset.mem_filter.mpr
          ⟨hj_supp, permBlock_permVertex π (Γ.index j) (γ.pos j)⟩)))).trans
        (ite_eq_left rfl)
    · rw [ite_eq_right hj]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hbx := (Finset.mem_filter.mp hx).2
      have hne : permVertex π (Γ.index j) (γ.pos j) ≠ x := fun heq ↦ hj (by
        rw [← heq, permBlock_permVertex] at hbx; exact hbx)
      exact ite_eq_right hne
  obtain ⟨eV, heV⟩ :=
    exists_multFrequencySupportEquiv_counting γ.toCycleFactor.mult γ.toCycleFactor.sum_mult
  obtain ⟨eG, heG⟩ :=
    exists_multFrequencySupportEquiv_counting (expIndexMult Γ.index) (sum_expIndexMult Γ.index)
  let p : Fin k → Fin k := fun i ↦
    if hi : 0 < (multFrequency γ.toCycleFactor.mult).val i then
      let x := eV ⟨i, hi⟩
      let hxV : x.1 ∈ γ.toCycleFactor.support := (γ.toCycleFactor.mem_support_iff x.1).mpr x.2
      let t : Fin T := permBlock π x.1
      have htG : 0 < expIndexMult Γ.index t :=
        (mem_expIndexSupport_iff_pos_mult Γ.index t).mp (hb_mem x.1 hxV)
      (eG.symm ⟨t, htG⟩).1
    else ⟨0, hk⟩
  refine ⟨p, fun j ↦ ?_⟩
  rw [doubleOrbitFrequency_of_toDoubleOrbit (rfl : Γ.toDoubleOrbit = _)]
  set Spos := Finset.univ.filter fun i : Fin k ↦ 0 < (multFrequency γ.toCycleFactor.mult).val i
  have hsum_pos_only :
      ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ p i = j),
        (multFrequency γ.toCycleFactor.mult).val i =
      ∑ i ∈ Spos.filter (fun i ↦ p i = j),
        (multFrequency γ.toCycleFactor.mult).val i := by
    symm
    refine Finset.sum_subset (fun i hi ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩) fun i hi hnot ↦ ?_
    have hpj := (Finset.mem_filter.mp hi).2
    by_contra h0
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ i, Nat.pos_of_ne_zero h0⟩, hpj⟩)
  rw [hsum_pos_only]
  by_cases hj : 0 < (multFrequency (expIndexMult Γ.index)).val j
  · set t := eG ⟨j, hj⟩
    have ht_val : (multFrequency (expIndexMult Γ.index)).val j = expIndexMult Γ.index t.1 :=
      (heG ⟨j, hj⟩).symm
    rw [ht_val, ← hsum_block t.1]
    symm
    refine Finset.sum_bij
      (s := Spos.filter fun i ↦ p i = j)
      (t := γ.toCycleFactor.support.filter fun x ↦ permBlock π x = t.1)
      (fun i hi ↦ (eV ⟨i, (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2⟩).1)
      (fun i hi ↦ by
        have hi1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
        have hpj := (Finset.mem_filter.mp hi).2
        have hb_pos : 0 < expIndexMult Γ.index (permBlock π (eV ⟨i, hi1⟩).1) :=
          (mem_expIndexSupport_iff_pos_mult Γ.index _).mp
            (hb_mem _ ((γ.toCycleFactor.mem_support_iff _).mpr (eV ⟨i, hi1⟩).2))
        have hp_eq : p i = (eG.symm ⟨permBlock π (eV ⟨i, hi1⟩).1, hb_pos⟩).1 := dite_eq_left hi1
        rw [hpj] at hp_eq
        have hteq : (⟨permBlock π (eV ⟨i, hi1⟩).1, hb_pos⟩ :
            { t' : Fin T // 0 < expIndexMult Γ.index t' }) = t := by
          rw [← eG.apply_symm_apply ⟨permBlock π (eV ⟨i, hi1⟩).1, hb_pos⟩]
          congr 1; exact Subtype.ext hp_eq.symm
        have hmem_t : permBlock π (eV ⟨i, hi1⟩).1 = t.1 := congrArg Subtype.val hteq
        exact Finset.mem_filter.mpr
          ⟨(γ.toCycleFactor.mem_support_iff _).mpr (eV ⟨i, hi1⟩).2, hmem_t⟩)
      (fun i₁ _ i₂ _ heq ↦ congrArg Subtype.val (eV.injective (Subtype.ext heq)))
      (fun x hx ↦ by
        obtain ⟨hx_supp, hx_b⟩ := Finset.mem_filter.mp hx
        have hx_pos := (γ.toCycleFactor.mem_support_iff x).mp hx_supp
        let i := eV.symm ⟨x, hx_pos⟩
        have hp_i : p i.1 = j := by
          have hb_pos : 0 < expIndexMult Γ.index (permBlock π (eV ⟨i.1, i.2⟩).1) :=
            (mem_expIndexSupport_iff_pos_mult Γ.index _).mp
              (hb_mem _ ((γ.toCycleFactor.mem_support_iff _).mpr (eV ⟨i.1, i.2⟩).2))
          have hp_eq : p i.1 = (eG.symm ⟨permBlock π (eV ⟨i.1, i.2⟩).1, hb_pos⟩).1 :=
            dite_eq_left i.2
          have hxe : eV ⟨i.1, i.2⟩ = ⟨x, hx_pos⟩ := eV.apply_symm_apply _
          have hteq : (⟨permBlock π (eV ⟨i.1, i.2⟩).1, hb_pos⟩ :
              { t' : Fin T // 0 < expIndexMult Γ.index t' }) = t :=
            Subtype.ext (by simp [hxe, hx_b])
          rw [hp_eq, hteq, eG.symm_apply_apply]
        refine ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩,
          hp_i⟩, congrArg Subtype.val (eV.apply_symm_apply ⟨x, hx_pos⟩)⟩)
      (fun i hi ↦ (heV ⟨i, (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2⟩).symm)
  · have hj0 : (multFrequency (expIndexMult Γ.index)).val j = 0 := by omega
    rw [hj0]
    symm
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
    have hpj := (Finset.mem_filter.mp hi).2
    have hb_pos : 0 < expIndexMult Γ.index (permBlock π (eV ⟨i, hi1⟩).1) :=
      (mem_expIndexSupport_iff_pos_mult Γ.index _).mp
        (hb_mem _ ((γ.toCycleFactor.mem_support_iff _).mpr (eV ⟨i, hi1⟩).2))
    have hp_eq : p i = (eG.symm ⟨permBlock π (eV ⟨i, hi1⟩).1, hb_pos⟩).1 := dite_eq_left hi1
    rw [hpj] at hp_eq
    have hj_pos := (eG.symm ⟨permBlock π (eV ⟨i, hi1⟩).1, hb_pos⟩).2
    rw [← hp_eq] at hj_pos
    omega

private def resPermC {m : ℕ} (S : Finset (Fin m)) (π : Equiv.Perm (Fin m)) : S ↪ Fin m :=
  ⟨fun x ↦ π.symm x.1, fun _ _ h ↦ Subtype.ext (π.symm.injective h)⟩

private lemma resPermC_apply {m : ℕ} (S : Finset (Fin m)) (π : Equiv.Perm (Fin m)) (x : S) :
    resPermC S π x = π.symm x.1 := rfl

private noncomputable def extendEmbedPermC {m : ℕ} (S : Finset (Fin m)) (ι : S ↪ Fin m) :
    Equiv.Perm (Fin m) :=
  let complE := Fintype.equivOfCardEq
    (by rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_coe,
      Fintype.card_coe, Finset.card_image_of_injective _ ι.injective,
      Finset.card_univ, Fintype.card_coe] :
      Fintype.card { x : Fin m // x ∉ S } =
        Fintype.card { y : Fin m // y ∉ Finset.univ.image ι })
  let g : Fin m → Fin m := fun x ↦ if hx : x ∈ S then ι ⟨x, hx⟩ else (complE ⟨x, hx⟩).1
  have hbij : Function.Bijective g := by
    refine (Fintype.bijective_iff_injective_and_card g).mpr ⟨fun x₁ x₂ h ↦ ?_, rfl⟩
    change (if hx : x₁ ∈ S then ι ⟨x₁, hx⟩ else (complE ⟨x₁, hx⟩).1) =
      (if hx : x₂ ∈ S then ι ⟨x₂, hx⟩ else (complE ⟨x₂, hx⟩).1) at h
    by_cases hx₁ : x₁ ∈ S <;> by_cases hx₂ : x₂ ∈ S
    · rw [dite_eq_left hx₁, dite_eq_left hx₂] at h; exact congrArg Subtype.val (ι.injective h)
    · rw [dite_eq_left hx₁, dite_eq_right hx₂] at h
      exact absurd (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ (⟨x₁, hx₁⟩ : S)))
        (complE ⟨x₂, hx₂⟩).2
    · rw [dite_eq_right hx₁, dite_eq_left hx₂] at h
      exact absurd (h.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ (⟨x₂, hx₂⟩ : S)))
        (complE ⟨x₁, hx₁⟩).2
    · rw [dite_eq_right hx₁, dite_eq_right hx₂] at h
      exact congrArg Subtype.val (complE.injective (Subtype.ext h))
  (Equiv.ofBijective g hbij).symm

private lemma resPermC_extendEmbedPermC {m : ℕ} (S : Finset (Fin m)) (ι : S ↪ Fin m) :
    resPermC S (extendEmbedPermC S ι) = ι := by
  ext x
  simp [resPermC, extendEmbedPermC]

private lemma card_fiber_resPermC_le {m : ℕ} (S : Finset (Fin m)) (ι : S ↪ Fin m) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin m) ↦ resPermC S π = ι).card ≤ (m - S.card)! := by
  classical
  let π₀ := extendEmbedPermC S ι
  have hπ₀ : resPermC S π₀ = ι := resPermC_extendEmbedPermC S ι
  have hfix : ∀ π : Equiv.Perm (Fin m), resPermC S π = ι → ∀ x ∈ S, (π₀.symm.trans π) x = x := by
    intro π hπ x hx
    have e1 : π.symm x = ι ⟨x, hx⟩ := DFunLike.congr_fun hπ ⟨x, hx⟩
    have e0 : π₀.symm x = ι ⟨x, hx⟩ := DFunLike.congr_fun hπ₀ ⟨x, hx⟩
    rw [Equiv.trans_apply, e0, ← e1, Equiv.apply_symm_apply]
  have hfix' : ∀ π : Equiv.Perm (Fin m), resPermC S π = ι → ∀ x ∈ S, (π.symm.trans π₀) x = x := by
    intro π hπ x hx
    have e1 : π.symm x = ι ⟨x, hx⟩ := DFunLike.congr_fun hπ ⟨x, hx⟩
    have e0 : π₀.symm x = ι ⟨x, hx⟩ := DFunLike.congr_fun hπ₀ ⟨x, hx⟩
    rw [Equiv.trans_apply, e1, ← e0, Equiv.apply_symm_apply]
  let Φ : { π : Equiv.Perm (Fin m) // resPermC S π = ι } ≃
      Equiv.Perm { x : Fin m // x ∉ S } :=
    { toFun := fun ⟨π, hπ⟩ ↦
        { toFun := fun ⟨y, hy⟩ ↦ ⟨(π₀.symm.trans π) y, fun hmem ↦
            hy ((π₀.symm.trans π).injective (hfix π hπ _ hmem) ▸ hmem)⟩
          invFun := fun ⟨y, hy⟩ ↦ ⟨(π.symm.trans π₀) y, fun hmem ↦
            hy ((π.symm.trans π₀).injective (hfix' π hπ _ hmem) ▸ hmem)⟩
          left_inv := fun ⟨y, _⟩ ↦ Subtype.ext (by simp [Equiv.trans_apply])
          right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (by simp [Equiv.trans_apply]) }
      invFun := fun τ ↦
        let g : Fin m → Fin m := fun x ↦ if hx : x ∈ S then x else (τ ⟨x, hx⟩).1
        have hbij : Function.Bijective g := by
          refine (Fintype.bijective_iff_injective_and_card g).mpr ⟨fun x₁ x₂ h ↦ ?_, rfl⟩
          change (if hx : x₁ ∈ S then x₁ else (τ ⟨x₁, hx⟩).1) =
            (if hx : x₂ ∈ S then x₂ else (τ ⟨x₂, hx⟩).1) at h
          by_cases hx₁ : x₁ ∈ S <;> by_cases hx₂ : x₂ ∈ S
          · rw [dite_eq_left hx₁, dite_eq_left hx₂] at h; exact h
          · rw [dite_eq_left hx₁, dite_eq_right hx₂] at h
            exact absurd (h ▸ hx₁) (τ ⟨x₂, hx₂⟩).2
          · rw [dite_eq_right hx₁, dite_eq_left hx₂] at h
            exact absurd (h.symm ▸ hx₂) (τ ⟨x₁, hx₁⟩).2
          · rw [dite_eq_right hx₁, dite_eq_right hx₂] at h
            exact congrArg Subtype.val (τ.injective (Subtype.ext h))
        let σ := Equiv.ofBijective g hbij
        ⟨π₀.trans σ, by
          ext ⟨x, hx⟩
          have hs : σ.symm x = x :=
            (Equiv.symm_apply_eq σ).mpr
              ((Equiv.ofBijective_apply g hbij x).trans (dite_eq_left hx)).symm
          have h0 : π₀.symm x = ι ⟨x, hx⟩ := DFunLike.congr_fun hπ₀ ⟨x, hx⟩
          simp [resPermC, hs, h0]⟩
      left_inv := fun ⟨π, hπ⟩ ↦ by
        ext z
        simp only [Equiv.trans_apply, Equiv.ofBijective_apply]
        split_ifs with hz
        · have e1 : π.symm (π₀ z) = ι ⟨π₀ z, hz⟩ := DFunLike.congr_fun hπ ⟨π₀ z, hz⟩
          have e0 : π₀.symm (π₀ z) = ι ⟨π₀ z, hz⟩ := DFunLike.congr_fun hπ₀ ⟨π₀ z, hz⟩
          rw [Equiv.symm_apply_apply] at e0
          exact congrArg Fin.val ((Equiv.symm_apply_eq π).mp (e1.trans e0.symm))
        · simp
      right_inv := fun τ ↦ by
        refine Equiv.ext fun ⟨y, hy⟩ ↦ Subtype.ext ?_
        change (if hx : π₀ (π₀.symm y) ∈ S then π₀ (π₀.symm y) else
          (τ ⟨π₀ (π₀.symm y), hx⟩).1) = (τ ⟨y, hy⟩).1
        rw [Equiv.apply_symm_apply, dite_eq_right hy] }
  rw [← Fintype.card_subtype]
  refine le_of_eq ?_
  rw [Fintype.card_congr Φ, Fintype.card_perm, Fintype.card_subtype_compl,
    Fintype.card_fin, Fintype.card_coe]

private lemma card_surjective_fin_counting (d n : ℕ) :
    Fintype.card { f : Fin d → Fin n // Function.Surjective f } = n ! * Nat.stirlingSecond d n := by
  simpa using (Fintype.card_surjective (α := Fin d) (β := Fin n))

private lemma multinomial_le_of_le {α : Type*} (s : Finset α)
    (f g : α → ℕ) (hfg : ∀ a ∈ s, f a ≤ g a) :
    Nat.multinomial s f ≤ Nat.multinomial s g := by
  classical
  suffices h : ∀ (N : ℕ) (f : α → ℕ), (∀ a ∈ s, f a ≤ g a) →
      ∑ a ∈ s, (g a - f a) = N → Nat.multinomial s f ≤ Nat.multinomial s g from
    h (∑ a ∈ s, (g a - f a)) f hfg rfl
  intro N
  induction N with
  | zero =>
    intro f hfg hsum
    have heq : ∀ a ∈ s, f a = g a := fun a ha ↦ by
      have h0 : g a - f a = 0 := Finset.sum_eq_zero_iff.mp hsum a ha
      have := hfg a ha
      omega
    exact le_of_eq (Nat.multinomial_congr fun a ha ↦ heq a ha)
  | succ N ih =>
    intro f hfg hsum
    have hex : ∃ a₀ ∈ s, f a₀ < g a₀ := by
      by_contra hnot
      push Not at hnot
      have hz : ∑ a ∈ s, (g a - f a) = 0 := Finset.sum_eq_zero fun a ha ↦ by
        have := hnot a ha
        omega
      omega
    obtain ⟨a₀, ha₀, hlt⟩ := hex
    let f' : α → ℕ := fun a ↦ if a = a₀ then f a + 1 else f a
    have hstep : Nat.multinomial s f ≤ Nat.multinomial s f' := by
      let A := s.erase a₀
      have ha₀A : a₀ ∉ A := Finset.notMem_erase a₀ s
      have hsA : insert a₀ A = s := Finset.insert_erase ha₀
      have hcongrA : Nat.multinomial A f' = Nat.multinomial A f :=
        Nat.multinomial_congr fun a ha ↦ ite_eq_right (Finset.ne_of_mem_erase ha)
      have hsumA : ∑ a ∈ A, f' a = ∑ a ∈ A, f a :=
        Finset.sum_congr rfl fun a ha ↦ ite_eq_right (Finset.ne_of_mem_erase ha)
      rw [← hsA, Nat.multinomial_insert ha₀A, Nat.multinomial_insert ha₀A, hcongrA, hsumA]
      refine Nat.mul_le_mul_right _ ?_
      change Nat.choose (f a₀ + ∑ a ∈ A, f a) (f a₀) ≤
        Nat.choose ((if a₀ = a₀ then f a₀ + 1 else f a₀) + ∑ a ∈ A, f a)
          (if a₀ = a₀ then f a₀ + 1 else f a₀)
      simp only [↓reduceIte]
      rw [show (f a₀ + 1) + ∑ a ∈ A, f a = (f a₀ + ∑ a ∈ A, f a) + 1 by ring,
        Nat.choose_succ_succ]
      exact Nat.le_add_right _ _
    have hfg' : ∀ a ∈ s, f' a ≤ g a := fun a ha ↦ by
      dsimp only [f']
      split_ifs with h
      · subst h; exact hlt
      · exact hfg a ha
    have hsum' : ∑ a ∈ s, (g a - f' a) = N := by
      have hsplit : ∑ a ∈ s, (g a - f' a) + 1 = ∑ a ∈ s, (g a - f a) := by
        rw [← Finset.sum_erase_add s (fun a ↦ g a - f' a) ha₀,
          ← Finset.sum_erase_add s (fun a ↦ g a - f a) ha₀]
        have hA : ∑ a ∈ s.erase a₀, (g a - f' a) = ∑ a ∈ s.erase a₀, (g a - f a) :=
          Finset.sum_congr rfl fun a ha ↦ by simp [f', Finset.ne_of_mem_erase ha]
        have ha₀_eq : g a₀ - f' a₀ + 1 = g a₀ - f a₀ := by
          simp only [f', ↓reduceIte]
          omega
        omega
      omega
    exact hstep.trans (ih f' hfg' hsum')

private lemma pow_pred_le_multinomial_of_pos {α : Type*} (s : Finset α)
    {k_fn : α → ℕ} (hk_pos : ∀ t ∈ s, 1 ≤ k_fn t) (t₀ : α) (ht₀ : t₀ ∈ s) :
    (k_fn t₀) ^ (s.card - 1) ≤ Nat.multinomial s k_fn := by
  classical
  let f : α → ℕ := fun t ↦ if t = t₀ then k_fn t₀ else 1
  have hle : ∀ t ∈ s, f t ≤ k_fn t := fun t ht ↦ by
    dsimp only [f]
    split_ifs with h
    · subst h; exact le_rfl
    · exact hk_pos t ht
  have hmono := multinomial_le_of_le s f k_fn hle
  let A := s.erase t₀
  have hcardA : A.card = s.card - 1 := Finset.card_erase_of_mem ht₀
  have hsum_f : ∑ t ∈ s, f t = k_fn t₀ + (s.card - 1) := by
    rw [← Finset.add_sum_erase s f ht₀]
    have hfA : ∑ t ∈ A, f t = s.card - 1 := by
      have hconst : ∑ t ∈ A, f t = ∑ _t ∈ A, 1 :=
        Finset.sum_congr rfl fun t ht ↦ ite_eq_right (Finset.ne_of_mem_erase ht)
      rw [hconst, Finset.sum_const, smul_eq_mul, mul_one, hcardA]
    have hft₀ : f t₀ = k_fn t₀ := ite_eq_left rfl
    rw [hft₀, hfA]
  have hprod_f : ∏ t ∈ s, (f t)! = (k_fn t₀)! := by
    rw [← Finset.mul_prod_erase s (fun t ↦ (f t)!) ht₀]
    have hfA : ∏ t ∈ A, (f t)! = 1 := Finset.prod_eq_one fun t ht ↦ by
      change (if t = t₀ then k_fn t₀ else 1)! = 1
      rw [ite_eq_right (Finset.ne_of_mem_erase ht), Nat.factorial_one]
    have hft₀ : (f t₀)! = (k_fn t₀)! := by simp [f]
    rw [hft₀, hfA, mul_one]
  have hspec := Nat.multinomial_spec s f
  rw [hprod_f, hsum_f] at hspec
  have hfac_pow : (k_fn t₀)! * (k_fn t₀) ^ (s.card - 1) ≤ (k_fn t₀ + (s.card - 1))! := by
    clear hspec hmono hle hsum_f hprod_f
    induction s.card - 1 with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, ← Nat.add_assoc, Nat.factorial_succ]
      calc (k_fn t₀)! * (k_fn t₀) ^ n * k_fn t₀
          ≤ (k_fn t₀ + n)! * k_fn t₀ := Nat.mul_le_mul_right _ ih
        _ ≤ (k_fn t₀ + n)! * (k_fn t₀ + n + 1) := Nat.mul_le_mul_left _ (by omega)
        _ = (k_fn t₀ + n + 1) * (k_fn t₀ + n)! := mul_comm _ _
  rw [← hspec] at hfac_pow
  exact (Nat.mul_le_mul_left_iff (Nat.factorial_pos _)).mp hfac_pow |>.trans hmono

private lemma card_fun_sub_eq_multinomial {m k : ℕ} (κ : Fin m → ℕ)
    (hsum : ∑ i : Fin m, κ i = k) :
    let S₀ : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ 0 < κ i
    Fintype.card { y : Fin k → S₀ //
        ∀ s : S₀, (Finset.univ.filter fun j : Fin k ↦ y j = s).card = κ s.1 } =
      Nat.multinomial Finset.univ κ := by
  classical
  intro S₀
  have hcard : Fintype.card (Σ i : Fin m, Fin (κ i)) = k := by simp [hsum]
  let e₀ : Fin k ≃ Σ i : Fin m, Fin (κ i) := (Fintype.equivFinOfCardEq hcard).symm
  let u₀ : Fin k → Fin m := fun j ↦ (e₀ j).1
  have hu₀ : ∀ i : Fin m, (Finset.univ.filter fun j : Fin k ↦ u₀ j = i).card = κ i := fun i ↦ by
    rw [← Fintype.card_subtype]
    refine (Fintype.card_congr ?_).trans (Fintype.card_fin (κ i))
    exact
      { toFun := fun ⟨j, hj⟩ ↦ ⟨(e₀ j).2.1, (hj : (e₀ j).1 = i) ▸ (e₀ j).2.2⟩
        invFun := fun a ↦ ⟨e₀.symm ⟨i, a⟩, by simp [u₀]⟩
        left_inv := fun ⟨j, hj⟩ ↦ Subtype.ext (e₀.injective (by
          rw [e₀.apply_symm_apply]
          rcases hx : e₀ j with ⟨i', a⟩
          have hi' : i' = i := (congrArg Sigma.fst hx).symm.trans hj
          subst hi'
          have hval : (e₀ j).2.1 = a.1 :=
            congrArg (fun p : Σ y : Fin m, Fin (κ y) ↦ p.2.1) hx
          exact Sigma.ext rfl (heq_of_eq (Fin.ext hval))))
        right_inv := fun a ↦ Fin.ext (by
          have h : e₀ (e₀.symm ⟨i, a⟩) = ⟨i, a⟩ := e₀.apply_symm_apply ⟨i, a⟩
          exact congrArg (fun p : Σ i' : Fin m, Fin (κ i') ↦ p.2.1) h) }
  have hu₀_mult : expIndexMult u₀ = κ := funext fun i ↦ hu₀ i
  let B := { u : Fin k → Fin m //
    ∀ i : Fin m, (Finset.univ.filter fun j : Fin k ↦ u j = i).card = κ i }
  have hB_card : Fintype.card B = Nat.multinomial Finset.univ κ := by
    have eB : B ≃ MulAction.orbit (Equiv.Perm (Fin k)) u₀ :=
      { toFun := fun ⟨u, hu⟩ ↦ ⟨u, by
          rw [← MulAction.orbitRel_apply, ← Quotient.eq'', permOrbit_eq_iff_expIndexMult_eq]
          intro i
          exact (hu i).trans (congrFun hu₀_mult i).symm⟩
        invFun := fun ⟨u, hu⟩ ↦ ⟨u, fun i ↦ by
          have hq : (Quotient.mk'' u : PermOrbit m k) = Quotient.mk'' u₀ := Quotient.sound hu
          rw [permOrbit_eq_iff_expIndexMult_eq] at hq
          exact (hq i).trans (congrFun hu₀_mult i)⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [Fintype.card_congr eB, card_permOrbit_eq_multinomial u₀]
    change Nat.multinomial (expIndexSupport u₀) (expIndexMult u₀) = Nat.multinomial Finset.univ κ
    rw [hu₀_mult, Nat.multinomial, Nat.multinomial]
    congr 1
    · rw [Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
        rw [← hu₀_mult]; exact expIndexMult_eq_zero_of_notMem_support u₀ hi]
    · exact Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ by
        have hz : κ i = 0 := hu₀_mult ▸ expIndexMult_eq_zero_of_notMem_support u₀ hi
        rw [hz, Nat.factorial_zero]
  let eY : { y : Fin k → S₀ //
      ∀ s : S₀, (Finset.univ.filter fun j : Fin k ↦ y j = s).card = κ s.1 } ≃ B :=
    { toFun := fun ⟨y, hy⟩ ↦ ⟨fun j ↦ (y j).1, fun i ↦ by
        by_cases hi : 0 < κ i
        · have hiS : i ∈ S₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
          rw [← hy ⟨i, hiS⟩]
          congr 1; ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subtype.ext_iff]
        · have hz : κ i = 0 := by omega
          rw [hz, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro j hj
          have heq : (y j).1 = i := (Finset.mem_filter.mp hj).2
          have hj_pos : 0 < κ (y j).1 := (Finset.mem_filter.mp (y j).2).2
          rw [heq] at hj_pos
          omega⟩
      invFun := fun ⟨u, hu⟩ ↦ ⟨fun j ↦ ⟨u j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [← hu (u j)]
        exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩⟩⟩,
        fun s ↦ by
          rw [← hu s.1]
          congr 1; ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subtype.ext_iff]⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  exact (Fintype.card_congr eY).trans hB_card

/-- Aggregated permutation-and-position counting bound for fixed vertex multiplicities $\kappa$ with
$|\mathrm{supp}(\kappa)| = d > n(\ell)$:
$$\frac{1}{(T r)!} \sum_{\substack{V \in B(\ell) \\ V.\mathrm{mult} = \kappa}}
\sum_{\pi : V \in B(\ell, \pi)} \mathrm{posMult}(\ell, \pi, V) \le
W_{d, \Delta}(T) \binom{k}{\kappa}.$$ -/
theorem sum_posMult_mult_eq_le {T r k : ℕ} (hk : 1 ≤ k) (ℓ : ExpIndex T k)
    (κ : Fin (T * r) → ℕ) (hsum : ∑ i : Fin (T * r), κ i = k)
    (hld : expIndexCard ℓ < (Finset.univ.filter fun i : Fin (T * r) ↦ 0 < κ i).card) :
    (1 / (((T * r)!) : ℝ)) *
        ∑ V ∈ (allAppearingFactors T r k ℓ).filter (fun V ↦ V.mult = κ),
          ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (T * r)) ↦
            V ∈ appearingFactors T r k ℓ π),
            (posMult ℓ π V : ℝ) ≤
      higherCycleWeight T r (Finset.univ.filter fun i : Fin (T * r) ↦ 0 < κ i).card
        (Quotient.mk'' (Quotient.mk'' ℓ : PermOrbit T k)) *
        (Nat.multinomial Finset.univ κ : ℝ) := by
  classical
  let S₀ : Finset (Fin (T * r)) := Finset.univ.filter fun i : Fin (T * r) ↦ 0 < κ i
  let d : ℕ := S₀.card
  let l : ℕ := expIndexCard ℓ
  have hl_pos : 0 < l := expIndexCard_pos_of_pos hk ℓ
  have hTr_pos : 0 < T * r := by
    by_contra h0
    have hzero_Tr : T * r = 0 := by omega
    have hsum_zero : ∑ i : Fin (T * r), κ i = 0 := by
      have hempty : (Finset.univ : Finset (Fin (T * r))) = ∅ := by
        ext i; exact absurd i.2 (by omega)
      rw [hempty, Finset.sum_empty]
    omega
  have hr_pos : 0 < r := Nat.pos_of_mul_pos_left hTr_pos
  have hd_le_Tr : d ≤ T * r := (Finset.card_le_univ S₀).trans_eq (Fintype.card_fin (T * r))
  have hl_num : doubleOrbitNumDistinct
      (Quotient.mk'' (Quotient.mk'' ℓ : PermOrbit T k) : DoubleOrbit T k) = l := rfl
  let edgeOf : Equiv.Perm (Fin (T * r)) → (Fin k → Fin r) → Fin k → Fin (T * r) × Fin (T * r) :=
    fun π pos j ↦ (permVertex π (ℓ j) (pos j), permVertex π (ℓ j) (pos (finNext j)))
  let Pairs := { p : Equiv.Perm (Fin (T * r)) × (Fin k → Fin r) //
    isBalancedPos ℓ p.1 p.2 ∧
      (fun i : Fin (T * r) ↦
        (Finset.univ.filter fun j : Fin k ↦ permVertex p.1 (ℓ j) (p.2 j) = i).card) = κ }
  let PairTriple := { t :
      ((allAppearingFactors T r k ℓ).filter (fun V ↦ V.mult = κ)) ×
        Equiv.Perm (Fin (T * r)) × (Fin k → Fin r) //
    t.1.1 ∈ appearingFactors T r k ℓ t.2.1 ∧
      Finset.univ.val.map (edgeOf t.2.1 t.2.2) = t.1.1.edges }
  let PairSigma :=
    Σ (V : ((allAppearingFactors T r k ℓ).filter (fun V ↦ V.mult = κ))),
      Σ (π : Finset.univ.filter (fun π : Equiv.Perm (Fin (T * r)) ↦
          V.1 ∈ appearingFactors T r k ℓ π)),
        { pos : Fin k → Fin r // Finset.univ.val.map (edgeOf π.1 pos) = V.1.edges }
  let ePairs₁ : Pairs ≃ PairTriple :=
    { toFun := fun ⟨⟨π, pos⟩, hbal, hmult⟩ ↦
        let V := cycleFactorOfBalancedPos ℓ π pos hbal
        have hVπ : V ∈ appearingFactors T r k ℓ π := cycleFactorOfBalancedPos_mem ℓ π pos hbal
        have hV_all : V ∈ allAppearingFactors T r k ℓ :=
          (mem_allAppearingFactors_iff ℓ V).mpr ⟨π, hVπ⟩
        have hV_mult : V.mult = κ :=
          (funext (cycleFactorOfBalancedPos_mult ℓ π pos hbal)).trans hmult
        ⟨(⟨V, Finset.mem_filter.mpr ⟨hV_all, hV_mult⟩⟩, π, pos), hVπ, rfl⟩
      invFun := fun ⟨⟨⟨V, hV⟩, π, pos⟩, _, hpos⟩ ↦
        have hbal : isBalancedPos ℓ π pos := fun x ↦ by
          change ((Finset.univ.val.map (edgeOf π pos)).filter (·.1 = x)).card =
            ((Finset.univ.val.map (edgeOf π pos)).filter (·.2 = x)).card
          rw [hpos]
          exact V.balanced x
        have hmult :
            (fun i : Fin (T * r) ↦
              (Finset.univ.filter fun j : Fin k ↦ permVertex π (ℓ j) (pos j) = i).card) = κ := by
          ext i
          have h1 : (Finset.univ.filter fun j : Fin k ↦ permVertex π (ℓ j) (pos j) = i).card =
              V.mult i := by
            rw [CycleFactor.mult_def, ← hpos, Multiset.filter_map, Multiset.card_map]
            rfl
          rw [h1, (Finset.mem_filter.mp hV).2]
        ⟨⟨π, pos⟩, hbal, hmult⟩
      left_inv := fun ⟨⟨_, _⟩, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨⟨V, hV⟩, π, pos⟩, _, hpos⟩ ↦
        Subtype.ext (Prod.ext (Subtype.ext (CycleFactor.ext hpos)) rfl) }
  let ePairs₂ : PairTriple ≃ PairSigma :=
    { toFun := fun ⟨⟨V, π, pos⟩, hVπ, hpos⟩ ↦
        ⟨V, ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ π, hVπ⟩⟩, ⟨pos, hpos⟩⟩
      invFun := fun ⟨V, ⟨π, hVπ⟩, ⟨pos, hpos⟩⟩ ↦
        ⟨(V, π, pos), (Finset.mem_filter.mp hVπ).2, hpos⟩
      left_inv := fun ⟨⟨_, _, _⟩, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  have hPairs_card :
      Fintype.card Pairs =
        ∑ V ∈ (allAppearingFactors T r k ℓ).filter (fun V ↦ V.mult = κ),
          ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (T * r)) ↦
            V ∈ appearingFactors T r k ℓ π),
            posMult ℓ π V := by
    rw [Fintype.card_congr (ePairs₁.trans ePairs₂), Fintype.card_sigma,
      Finset.sum_coe_sort ((allAppearingFactors T r k ℓ).filter (fun V ↦ V.mult = κ))
        (fun V ↦ Fintype.card (Σ (π : Finset.univ.filter (fun π : Equiv.Perm (Fin (T * r)) ↦
          V ∈ appearingFactors T r k ℓ π)),
          { pos : Fin k → Fin r // Finset.univ.val.map (edgeOf π.1 pos) = V.edges }))]
    refine Finset.sum_congr rfl fun V _ ↦ ?_
    rw [Fintype.card_sigma, Finset.sum_coe_sort
      (Finset.univ.filter (fun π : Equiv.Perm (Fin (T * r)) ↦ V ∈ appearingFactors T r k ℓ π))
      (fun π ↦ Fintype.card
        { pos : Fin k → Fin r // Finset.univ.val.map (edgeOf π pos) = V.edges })]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [posMult, Fintype.card_subtype]
  let ValidEmbedX := { q : (S₀ ↪ Fin (T * r)) × (Fin k → S₀) //
    ∃ (π : Equiv.Perm (Fin (T * r))) (pos : Fin k → Fin r),
      isBalancedPos ℓ π pos ∧
      (fun i : Fin (T * r) ↦
        (Finset.univ.filter fun j : Fin k ↦ permVertex π (ℓ j) (pos j) = i).card) = κ ∧
      resPermC S₀ π = q.1 ∧
      ∀ j : Fin k, (q.2 j).1 = permVertex π (ℓ j) (pos j) }
  let toVX : Pairs → ValidEmbedX := fun ⟨⟨π, pos⟩, hbal, hmult⟩ ↦
    let x : Fin k → S₀ := fun j ↦ ⟨permVertex π (ℓ j) (pos j), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by
        rw [← congrFun hmult (permVertex π (ℓ j) (pos j))]
        exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩⟩⟩
    ⟨(resPermC S₀ π, x), π, pos, hbal, hmult, rfl, fun _ ↦ rfl⟩
  have hPairs_le_VX : Fintype.card Pairs ≤ Fintype.card ValidEmbedX * (T * r - d)! := by
    have hfib : Fintype.card Pairs =
        ∑ q : ValidEmbedX, (Finset.univ.filter fun p : Pairs ↦ toVX p = q).card := by
      rw [← Finset.card_univ (α := Pairs)]
      exact Finset.card_eq_sum_card_fiberwise (f := toVX) (s := Finset.univ)
        (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
    rw [hfib]
    have hle_q : ∀ q : ValidEmbedX,
        (Finset.univ.filter fun p : Pairs ↦ toVX p = q).card ≤ (T * r - d)! := fun q ↦ by
      have hinj_fib : Set.InjOn (fun p : Pairs ↦ p.1.1)
          (Finset.univ.filter fun p : Pairs ↦ toVX p = q) := by
        intro p₁ hp₁ p₂ hp₂ hπ
        dsimp only at hπ
        have hp₁' := congrArg Subtype.val ((Finset.mem_filter.mp hp₁).2)
        have hp₂' := congrArg Subtype.val ((Finset.mem_filter.mp hp₂).2)
        have hpos_eq : p₁.1.2 = p₂.1.2 := funext fun j ↦ by
          have h1 : permVertex p₁.1.1 (ℓ j) (p₁.1.2 j) = (q.1.2 j).1 :=
            congrArg Subtype.val (congrFun (congrArg Prod.snd hp₁') j)
          have h2 : permVertex p₂.1.1 (ℓ j) (p₂.1.2 j) = (q.1.2 j).1 :=
            congrArg Subtype.val (congrFun (congrArg Prod.snd hp₂') j)
          rw [hπ] at h1
          exact congrArg Prod.snd (@permVertex_injective T r p₂.1.1
            (ℓ j, p₁.1.2 j) (ℓ j, p₂.1.2 j) (h1.trans h2.symm))
        exact Subtype.ext (Prod.ext hπ hpos_eq)
      have hcard_img :
          (Finset.univ.filter fun p : Pairs ↦ toVX p = q).card =
            ((Finset.univ.filter fun p : Pairs ↦ toVX p = q).image
              fun p : Pairs ↦ p.1.1).card :=
        (Finset.card_image_of_injOn hinj_fib).symm
      have hsub_img :
          (Finset.univ.filter fun p : Pairs ↦ toVX p = q).image (fun p : Pairs ↦ p.1.1) ⊆
            Finset.univ.filter fun π : Equiv.Perm (Fin (T * r)) ↦ resPermC S₀ π = q.1.1 := by
        intro π hπ
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hπ
        have hp' := congrArg Subtype.val ((Finset.mem_filter.mp hp).2)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Prod.fst hp'⟩
      rw [hcard_img]
      exact (Finset.card_le_card hsub_img).trans (card_fiber_resPermC_le S₀ q.1.1)
    exact (Finset.sum_le_sum fun q _ ↦ hle_q q).trans_eq
      (by simp [d, Finset.sum_const, smul_eq_mul])
  let W_walk : SimpleGraph (expIndexSupport ℓ) :=
    { Adj := fun t₁ t₂ ↦ t₁ ≠ t₂ ∧ ∃ j : Fin k,
        (ℓ j = t₁.1 ∧ ℓ (finNext j) = t₂.1) ∨
        (ℓ j = t₂.1 ∧ ℓ (finNext j) = t₁.1)
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ h' ↦ h'.symm⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  have hW_conn : W_walk.Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    let mkG : Fin k → expIndexSupport ℓ := fun j ↦
      ⟨ℓ j, (mem_expIndexSupport_iff ℓ _).mpr ⟨j, rfl⟩⟩
    have hstep : ∀ (n : ℕ) (j : Fin k), W_walk.Reachable (mkG j) (mkG (finNext^[n] j)) := by
      intro n
      induction n with
      | zero => intro j; exact SimpleGraph.Reachable.refl _
      | succ n ih =>
        intro j
        rw [Function.iterate_succ_apply']
        refine (ih j).trans ?_
        by_cases heq : mkG (finNext^[n] j) = mkG (finNext (finNext^[n] j))
        · rw [heq]
        · exact SimpleGraph.Adj.reachable ⟨heq, ⟨finNext^[n] j, Or.inl ⟨rfl, rfl⟩⟩⟩
    refine ⟨mkG ⟨0, hk⟩, fun t₂ ↦ ?_⟩
    obtain ⟨j₂, hj₂⟩ := (mem_expIndexSupport_iff ℓ t₂.1).mp t₂.2
    have ht₂ : t₂ = mkG (finNext^[j₂.1] ⟨0, hk⟩) := Subtype.ext (by
      rw [← hj₂]
      congr 1
      ext
      rw [iterate_finNext_val_counting j₂.1 ⟨0, hk⟩, zero_add, Nat.mod_eq_of_lt j₂.2])
    exact ht₂ ▸ hstep j₂.1 ⟨0, hk⟩
  obtain ⟨T_walk, hTW, hTree⟩ := hW_conn.exists_isTree_le
  have hT_card : T_walk.edgeFinset.card = l - 1 := by
    have hc := hTree.card_edgeFinset
    rw [Fintype.card_coe] at hc
    change T_walk.edgeFinset.card + 1 = l at hc
    omega
  let eEquiv : Fin (l - 1) ≃ T_walk.edgeFinset :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hT_card])).symm
  have hj_ex : ∀ i : Fin (l - 1), ∃ j : Fin k,
      s((⟨ℓ j, (mem_expIndexSupport_iff ℓ _).mpr ⟨j, rfl⟩⟩ : expIndexSupport ℓ),
        ⟨ℓ (finNext j), (mem_expIndexSupport_iff ℓ _).mpr ⟨finNext j, rfl⟩⟩) =
        (eEquiv i).1 := fun i ↦ by
    rcases eEquiv i with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ t₁ t₂ =>
      rcases (hTW (SimpleGraph.mem_edgeFinset.mp he)).2 with ⟨j, ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩⟩
      · refine ⟨j, ?_⟩
        have h1 : (⟨ℓ j, (mem_expIndexSupport_iff ℓ _).mpr ⟨j, rfl⟩⟩ : expIndexSupport ℓ) = t₁ :=
          Subtype.ext hj1
        have h2 : (⟨ℓ (finNext j), (mem_expIndexSupport_iff ℓ _).mpr ⟨finNext j, rfl⟩⟩ :
            expIndexSupport ℓ) = t₂ := Subtype.ext hj2
        rw [h1, h2]
      · refine ⟨j, ?_⟩
        have h1 : (⟨ℓ j, (mem_expIndexSupport_iff ℓ _).mpr ⟨j, rfl⟩⟩ : expIndexSupport ℓ) = t₂ :=
          Subtype.ext hj1
        have h2 : (⟨ℓ (finNext j), (mem_expIndexSupport_iff ℓ _).mpr ⟨finNext j, rfl⟩⟩ :
            expIndexSupport ℓ) = t₁ := Subtype.ext hj2
        rw [h1, h2, Sym2.eq_swap]
  let j_step : Fin (l - 1) → Fin k := fun i ↦ Classical.choose (hj_ex i)
  have hj_step : ∀ i : Fin (l - 1),
      s((⟨ℓ (j_step i), (mem_expIndexSupport_iff ℓ _).mpr ⟨j_step i, rfl⟩⟩ : expIndexSupport ℓ),
        ⟨ℓ (finNext (j_step i)),
          (mem_expIndexSupport_iff ℓ _).mpr ⟨finNext (j_step i), rfl⟩⟩) =
        (eEquiv i).1 := fun i ↦ Classical.choose_spec (hj_ex i)
  let SurjB := { b : S₀ → expIndexSupport ℓ // Function.Surjective b }
  let X (b : SurjB) := { x : Fin k → S₀ //
    (∀ s : S₀, (Finset.univ.filter fun j : Fin k ↦ x j = s).card = κ s.1) ∧
    (∀ j : Fin k, (b.1 (x j)).1 = ℓ j) }
  let W (b : SurjB) := Π i : Fin (l - 1), { s : S₀ // (b.1 s).1 = ℓ (j_step i) }
  let QAssign (b : SurjB) (x : X b) (w : W b) :=
    { q_pos : S₀ → Fin r // ∀ i : Fin (l - 1), q_pos (w i).1 = q_pos (x.1 (finNext (j_step i))) }
  let recov : (Σ b : SurjB, Σ x : X b, Σ w : W b, QAssign b x w) →
      (S₀ → Fin (T * r)) × (Fin k → S₀) :=
    fun ⟨b, x, _, q_pos⟩ ↦ (fun s₀ ↦ cycleBlockEquiv T r ((b.1 s₀).1, q_pos.1 s₀), x.1)
  have hVX_le : Fintype.card ValidEmbedX ≤
      Fintype.card (Σ b : SurjB, Σ x : X b, Σ w : W b, QAssign b x w) := by
    have hchoice : ∀ q : ValidEmbedX,
        ∃ p : Σ b : SurjB, Σ x : X b, Σ w : W b, QAssign b x w,
          recov p = (⇑q.1.1, q.1.2) := by
      rintro ⟨⟨ι, x⟩, π, pos, hbal, hmult, hres, hx_eq⟩
      let V := cycleFactorOfBalancedPos ℓ π pos hbal
      have hV_mult : V.mult = κ :=
        (funext (cycleFactorOfBalancedPos_mult ℓ π pos hbal)).trans hmult
      have hb_mem : ∀ s : S₀, permBlock π s.1 ∈ expIndexSupport ℓ := fun s ↦ by
        have hs0 : 0 < κ s.1 := (Finset.mem_filter.mp s.2).2
        rw [← congrFun hmult s.1] at hs0
        obtain ⟨j, hj⟩ := Finset.card_pos.mp hs0
        have hj_eq : permVertex π (ℓ j) (pos j) = s.1 := (Finset.mem_filter.mp hj).2
        rw [← hj_eq, permBlock_permVertex]
        exact (mem_expIndexSupport_iff ℓ _).mpr ⟨j, rfl⟩
      let b : SurjB := ⟨fun s ↦ ⟨permBlock π s.1, hb_mem s⟩, fun ⟨t, ht⟩ ↦ by
        obtain ⟨j, hj⟩ := (mem_expIndexSupport_iff ℓ t).mp ht
        refine ⟨x j, Subtype.ext ?_⟩
        change permBlock π (x j).1 = t
        rw [hx_eq j, permBlock_permVertex, hj]⟩
      let x' : X b := ⟨x, fun s ↦ by
        rw [← congrFun hmult s.1]
        congr 1; ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subtype.ext_iff]
        simp_rw [show (x j).1 = permVertex π (ℓ j) (pos j) from hx_eq j],
        fun j ↦ by
          change permBlock π (x j).1 = ℓ j
          rw [hx_eq j, permBlock_permVertex]⟩
      have hu_mem : ∀ j : Fin k, permVertex π (ℓ j) (pos (finNext j)) ∈ S₀ := fun j ↦ by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [← hV_mult, ← CycleFactor.mem_support_iff, V.mem_support_iff_exists_snd]
        refine ⟨permVertex π (ℓ j) (pos j), ?_⟩
        exact Multiset.mem_map.mpr ⟨j, Finset.mem_val.mpr (Finset.mem_univ j), rfl⟩
      let w : W b := fun i ↦
        ⟨⟨permVertex π (ℓ (j_step i)) (pos (finNext (j_step i))), hu_mem (j_step i)⟩, by
          change permBlock π (permVertex π (ℓ (j_step i)) (pos (finNext (j_step i)))) =
            ℓ (j_step i)
          exact permBlock_permVertex π _ _⟩
      let q_pos : QAssign b x' w := ⟨fun s ↦ permPos π s.1, fun i ↦ by
        change permPos π (permVertex π (ℓ (j_step i)) (pos (finNext (j_step i)))) =
          permPos π (x (finNext (j_step i))).1
        rw [hx_eq (finNext (j_step i)), permPos_permVertex, permPos_permVertex]⟩
      refine ⟨⟨b, x', w, q_pos⟩, Prod.ext (funext fun s₀ ↦ ?_) rfl⟩
      change cycleBlockEquiv T r (permBlock π s₀.1, permPos π s₀.1) = ι s₀
      have hres' : resPermC S₀ π = ι := hres
      rw [← hres', resPermC_apply, permBlock_def, permPos_def, Prod.mk.eta,
        (cycleBlockEquiv T r).apply_symm_apply]
    choose Ψ hΨ using hchoice
    refine Fintype.card_le_of_injective Ψ fun q₁ q₂ heq ↦ ?_
    have hrec := congrArg recov heq
    rw [hΨ q₁, hΨ q₂] at hrec
    have hfst : (q₁.1.1 : S₀ → Fin (T * r)) = (q₂.1.1 : S₀ → Fin (T * r)) := congrArg Prod.fst hrec
    have hsnd : q₁.1.2 = q₂.1.2 :=
      congrArg (Prod.snd : (S₀ → Fin (T * r)) × (Fin k → S₀) → Fin k → S₀) hrec
    exact Subtype.ext (Prod.ext (DFunLike.coe_injective hfst) hsnd)
  have hB_card : Fintype.card SurjB = l ! * Nat.stirlingSecond d l := by
    obtain ⟨eS⟩ := Fintype.truncEquivFin S₀
    obtain ⟨eG⟩ := Fintype.truncEquivFin (expIndexSupport ℓ)
    let eS' : S₀ ≃ Fin d := eS.trans (Fin.castOrderIso (Fintype.card_coe S₀)).toEquiv
    let eG' : expIndexSupport ℓ ≃ Fin l :=
      eG.trans (Fin.castOrderIso (Fintype.card_coe (expIndexSupport ℓ))).toEquiv
    have eSurj : SurjB ≃ { f : Fin d → Fin l // Function.Surjective f } :=
      { toFun := fun ⟨b, hb⟩ ↦
          ⟨fun i ↦ eG' (b (eS'.symm i)), eG'.surjective.comp (hb.comp eS'.symm.surjective)⟩
        invFun := fun ⟨f, hf⟩ ↦
          ⟨fun s ↦ eG'.symm (f (eS' s)), eG'.symm.surjective.comp (hf.comp eS'.surjective)⟩
        left_inv := fun ⟨b, _⟩ ↦ by ext s; simp
        right_inv := fun ⟨f, _⟩ ↦ by ext i; simp }
    rw [Fintype.card_congr eSurj, card_surjective_fin_counting]
  have hQ_card : ∀ (b : SurjB) (x : X b) (w : W b),
      Fintype.card (QAssign b x w) ≤ r ^ (d - l + 1) := by
    intro b x w
    let E : Fin (l - 1) → S₀ × S₀ := fun i ↦ ((w i).1, x.1 (finNext (j_step i)))
    have hE_eq : ∀ i : Fin (l - 1), s(b.1 (E i).1, b.1 (E i).2) = (eEquiv i).1 := fun i ↦ by
      have h1 : b.1 (E i).1 = ⟨ℓ (j_step i), (mem_expIndexSupport_iff ℓ _).mpr ⟨j_step i, rfl⟩⟩ :=
        Subtype.ext (w i).2
      have h2 : b.1 (E i).2 =
          ⟨ℓ (finNext (j_step i)), (mem_expIndexSupport_iff ℓ _).mpr ⟨finNext (j_step i), rfl⟩⟩ :=
        Subtype.ext (x.2.2 (finNext (j_step i)))
      rw [h1, h2, hj_step i]
    have hne_pair : ∀ i : Fin (l - 1), (E i).1 ≠ (E i).2 := fun i heq ↦
      T_walk.ne_of_adj (SimpleGraph.mem_edgeFinset.mp ((hE_eq i).symm ▸ (eEquiv i).2))
        (congrArg b.1 heq)
    let H_E : SimpleGraph S₀ :=
      { Adj := fun u v ↦ u ≠ v ∧ ∃ i : Fin (l - 1), E i = (u, v) ∨ E i = (v, u)
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ h' ↦ h'.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
    have hH_acyclic : H_E.IsAcyclic := by
      rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
      intro u v ⟨_, i₀, hi₀⟩
      have he₀ : s(b.1 u, b.1 v) = (eEquiv i₀).1 := by
        rcases hi₀ with h | h <;> rw [← hE_eq i₀, h]; exact Sym2.eq_swap
      have hbridgeT : T_walk.IsBridge s(b.1 u, b.1 v) :=
        SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hTree.isAcyclic
          (SimpleGraph.mem_edgeFinset.mp (he₀ ▸ (eEquiv i₀).2))
      rw [SimpleGraph.isBridge_iff] at hbridgeT ⊢
      rintro ⟨walk⟩
      refine hbridgeT ⟨walk.map
        { toFun := b.1
          map_rel' := by
            intro a c hac
            rw [SimpleGraph.deleteEdges_adj] at hac ⊢
            obtain ⟨⟨_, i, hi⟩, hne_uv⟩ := hac
            have he_i : s(b.1 a, b.1 c) = (eEquiv i).1 := by
              rcases hi with h | h <;> rw [← hE_eq i, h]; exact Sym2.eq_swap
            refine ⟨SimpleGraph.mem_edgeFinset.mp (he_i ▸ (eEquiv i).2), fun heq_b ↦ ?_⟩
            obtain rfl : i = i₀ :=
              eEquiv.injective (Subtype.ext (he_i.symm.trans (heq_b.trans he₀)))
            have hsac : s(a, c) = s((E i).1, (E i).2) := by
              rcases hi with h | h <;> rw [h]; exact Sym2.eq_swap
            have hsuv : s(u, v) = s((E i).1, (E i).2) := by
              rcases hi₀ with h | h <;> rw [h]; exact Sym2.eq_swap
            exact hne_uv (hsac.trans hsuv.symm) }⟩
    have hH_edges : H_E.edgeSet.ncard = l - 1 := by
      have hsurjH : ∀ e : Sym2 S₀, e ∈ H_E.edgeSet →
          ∃ i : Fin (l - 1), s((E i).1, (E i).2) = e := fun e ↦
        Sym2.ind (fun a c ⟨_, i, hi⟩ ↦
          hi.elim (fun h ↦ ⟨i, by rw [h]⟩) (fun h ↦ ⟨i, by rw [h, Sym2.eq_swap]⟩)) e
      have hbijH : Function.Bijective
          (fun i : Fin (l - 1) ↦ (⟨s((E i).1, (E i).2),
            by rw [SimpleGraph.mem_edgeSet]; exact ⟨hne_pair i, i, Or.inl rfl⟩⟩ : H_E.edgeSet)) :=
        ⟨fun i₁ i₂ h ↦ by
          have hmap : s(b.1 (E i₁).1, b.1 (E i₁).2) = s(b.1 (E i₂).1, b.1 (E i₂).2) :=
            congrArg (Sym2.map b.1) (congrArg Subtype.val h)
          rw [hE_eq i₁, hE_eq i₂] at hmap
          exact eEquiv.injective (Subtype.ext hmap),
        fun ⟨e, he⟩ ↦ let ⟨i, hi⟩ := hsurjH e he; ⟨i, Subtype.ext hi⟩⟩
      rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective _ hbijH), Nat.card_fin]
    have hcomp_card : Nat.card H_E.ConnectedComponent = d - l + 1 := by
      have hncard : (l - 1) + Nat.card H_E.ConnectedComponent = d := by
        simpa [hH_edges, Nat.card_eq_fintype_card, Fintype.card_coe] using
          hH_acyclic.ncard_edgeSet_add_card_connectedComponent
      have hld' : l < d := hld
      exact (fun (a b c : ℕ) (ha : 0 < a) (hab : a < b) (h : a - 1 + c = b) ↦ by omega)
        l d (Nat.card H_E.ConnectedComponent) hl_pos hld' hncard
    let qLift : QAssign b x w → (H_E.ConnectedComponent → Fin r) := fun ⟨q, hq⟩ ↦
      SimpleGraph.ConnectedComponent.lift q fun {u v} p hp ↦ by
        clear hp
        induction p with
        | nil => rfl
        | cons hadj _ ih =>
          refine Eq.trans ?_ ih
          rcases hadj with ⟨_, i, h₁ | h₂⟩
          · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h₁; exact hq i
          · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h₂; exact (hq i).symm
    have hinjQ : Function.Injective qLift := fun _ _ h ↦ by
      ext s
      exact congrArg Fin.val (congrFun h (H_E.connectedComponentMk s))
    have instFin : Finite H_E.ConnectedComponent :=
      Finite.of_surjective H_E.connectedComponentMk fun c ↦ c.induction_on fun s ↦ ⟨s, rfl⟩
    let instF : Fintype H_E.ConnectedComponent := @Fintype.ofFinite _ instFin
    let instDec : DecidableEq H_E.ConnectedComponent := Classical.decEq _
    let instFun : Fintype (H_E.ConnectedComponent → Fin r) :=
      @Pi.instFintype _ _ _ instF fun _ ↦ inferInstance
    have hcard_fun : @Fintype.card (H_E.ConnectedComponent → Fin r) instFun = r ^ (d - l + 1) := by
      rw [@Fintype.card_fun H_E.ConnectedComponent (Fin r) instDec instF inferInstance,
        Fintype.card_fin, ← @Nat.card_eq_fintype_card _ instF, hcomp_card]
    exact (@Fintype.card_le_of_injective _ _ _ instFun qLift hinjQ).trans_eq hcard_fun
  have hXW_le : ∀ b : SurjB, Fintype.card (X b) * Fintype.card (W b) ≤
      Nat.multinomial Finset.univ κ := fun b ↦ by
    by_cases hne : Nonempty (X b)
    · obtain ⟨x₀⟩ := hne
      let Y := { y : Fin k → S₀ //
        ∀ s : S₀, (Finset.univ.filter fun j : Fin k ↦ y j = s).card = κ s.1 }
      let actFun : MulAction.orbit (Equiv.Perm (Fin k)) ℓ × X b → Y := fun ⟨⟨ℓ', hℓ'⟩, x⟩ ↦
        let g : Equiv.Perm (Fin k) := Classical.choose (MulAction.mem_orbit_iff.mp hℓ')
        ⟨fun j ↦ x.1 (g.symm j), fun s ↦ by
          rw [← x.2.1 s]
          exact Finset.card_nbij (fun j ↦ g.symm j)
            (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
            (fun _ _ _ _ h ↦ g.symm.injective h)
            fun j hj ↦ ⟨g j, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hj).2⟩, by simp⟩⟩
      have hact_inj : Function.Injective actFun := by
        rintro ⟨⟨ℓ₁, hℓ₁⟩, x₁⟩ ⟨⟨ℓ₂, hℓ₂⟩, x₂⟩ heq
        have hy := congrArg Subtype.val heq
        have hℓ_eq : ℓ₁ = ℓ₂ := funext fun j ↦ by
          have hb := congrArg (fun s : S₀ ↦ (b.1 s).1) (congrFun hy j)
          dsimp only [actFun] at hb
          rw [x₁.2.2, x₂.2.2] at hb
          have hg₁ : Classical.choose (MulAction.mem_orbit_iff.mp hℓ₁) • ℓ = ℓ₁ :=
            Classical.choose_spec (MulAction.mem_orbit_iff.mp hℓ₁)
          have hg₂ : Classical.choose (MulAction.mem_orbit_iff.mp hℓ₂) • ℓ = ℓ₂ :=
            Classical.choose_spec (MulAction.mem_orbit_iff.mp hℓ₂)
          have h1 : ℓ ((Classical.choose (MulAction.mem_orbit_iff.mp hℓ₁)).symm j) = ℓ₁ j :=
            congrFun hg₁ j
          have h2 : ℓ ((Classical.choose (MulAction.mem_orbit_iff.mp hℓ₂)).symm j) = ℓ₂ j :=
            congrFun hg₂ j
          exact h1.symm.trans (hb.trans h2)
        subst hℓ_eq
        have hx_eq : x₁ = x₂ := Subtype.ext (funext fun j ↦ by
          let g := Classical.choose (MulAction.mem_orbit_iff.mp hℓ₁)
          simpa [actFun, g] using congrFun hy (g j))
        subst hx_eq
        rfl
      have hX_le : expIndexMultinomial ℓ * Fintype.card (X b) ≤
          Nat.multinomial Finset.univ κ := by
        have hle := Fintype.card_le_of_injective actFun hact_inj
        rw [Fintype.card_prod, card_permOrbit_eq_multinomial ℓ,
          card_fun_sub_eq_multinomial κ hsum] at hle
        exact hle
      have hfib_le : ∀ t : expIndexSupport ℓ,
          (Finset.univ.filter fun s : S₀ ↦ b.1 s = t).card ≤ expIndexMult ℓ t.1 := fun t ↦ by
        have hexp_eq : expIndexMult ℓ t.1 =
            ∑ s ∈ Finset.univ.filter (fun s : S₀ ↦ b.1 s = t), κ s.1 := by
          rw [expIndexMult_def]
          have hpart : (Finset.univ.filter fun j : Fin k ↦ ℓ j = t.1) =
              (Finset.univ.filter fun s : S₀ ↦ b.1 s = t).biUnion
                fun s ↦ Finset.univ.filter fun j : Fin k ↦ x₀.1 j = s := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
            refine ⟨fun hj ↦ ⟨x₀.1 j, Subtype.ext ((x₀.2.2 j).trans hj), rfl⟩, ?_⟩
            rintro ⟨s, hs, rfl⟩
            exact (x₀.2.2 j).symm.trans (congrArg Subtype.val hs)
          change (Finset.univ.filter fun j : Fin k ↦ ℓ j = t.1).card = _
          rw [hpart, Finset.card_biUnion]
          · exact Finset.sum_congr rfl fun s _ ↦ x₀.2.1 s
          · intro s₁ _ s₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro j hj₁ hj₂
            exact hne ((Finset.mem_filter.mp hj₁).2.symm.trans (Finset.mem_filter.mp hj₂).2)
        rw [hexp_eq, Finset.card_eq_sum_ones]
        exact Finset.sum_le_sum fun s _ ↦ (Finset.mem_filter.mp s.2).2
      have hmax_ex : ∃ t₀ : expIndexSupport ℓ, ∀ t : expIndexSupport ℓ,
          expIndexMult ℓ t.1 ≤ expIndexMult ℓ t₀.1 := by
        obtain ⟨t₀, _, ht₀⟩ := Finset.exists_max_image (Finset.univ : Finset (expIndexSupport ℓ))
          (fun t : expIndexSupport ℓ ↦ expIndexMult ℓ t.1)
          (Finset.univ_nonempty_iff.mpr (by
            obtain ⟨t, ht⟩ := Finset.card_pos.mp hl_pos
            exact ⟨⟨t, ht⟩⟩))
        exact ⟨t₀, fun t ↦ ht₀ t (Finset.mem_univ t)⟩
      obtain ⟨t₀, ht₀⟩ := hmax_ex
      have hW_le : Fintype.card (W b) ≤ expIndexMultinomial ℓ := by
        have hW_prod : Fintype.card (W b) =
            ∏ i : Fin (l - 1),
              (Finset.univ.filter fun s : S₀ ↦ b.1 s =
                ⟨ℓ (j_step i), (mem_expIndexSupport_iff ℓ _).mpr ⟨j_step i, rfl⟩⟩).card := by
          rw [Fintype.card_pi]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [Fintype.card_subtype]
          congr 1; ext s
          simp [Subtype.ext_iff]
        have hprod_le : Fintype.card (W b) ≤ (expIndexMult ℓ t₀.1) ^ (l - 1) := by
          rw [hW_prod]
          refine (Finset.prod_le_prod fun i _ ↦
            (hfib_le ⟨ℓ (j_step i), (mem_expIndexSupport_iff ℓ _).mpr ⟨j_step i, rfl⟩⟩).trans
              (ht₀ ⟨ℓ (j_step i), _⟩)).trans_eq ?_
          simp [Finset.prod_const]
        have hpow_le := pow_pred_le_multinomial_of_pos (expIndexSupport ℓ)
          (fun t ht ↦ (mem_expIndexSupport_iff_pos_mult ℓ t).mp ht) t₀.1 t₀.2
        exact hprod_le.trans hpow_le
      calc Fintype.card (X b) * Fintype.card (W b)
          ≤ Fintype.card (X b) * expIndexMultinomial ℓ := Nat.mul_le_mul_left _ hW_le
        _ = expIndexMultinomial ℓ * Fintype.card (X b) := mul_comm _ _
        _ ≤ Nat.multinomial Finset.univ κ := hX_le
    · rw [not_nonempty_iff] at hne
      simp
  have hsigma_le :
      Fintype.card (Σ b : SurjB, Σ x : X b, Σ w : W b, QAssign b x w) ≤
        (l ! * Nat.stirlingSecond d l) * Nat.multinomial Finset.univ κ * r ^ (d - l + 1) := by
    rw [Fintype.card_sigma]
    have hinner : ∀ b : SurjB,
        Fintype.card (Σ x : X b, Σ w : W b, QAssign b x w) ≤
          Nat.multinomial Finset.univ κ * r ^ (d - l + 1) := fun b ↦ by
      rw [Fintype.card_sigma]
      have hterm : ∀ x : X b,
          Fintype.card (Σ w : W b, QAssign b x w) ≤ Fintype.card (W b) * r ^ (d - l + 1) :=
        fun x ↦ by
          rw [Fintype.card_sigma]
          exact (Finset.sum_le_sum fun w _ ↦ hQ_card b x w).trans_eq
            (by simp [Finset.sum_const, smul_eq_mul])
      calc ∑ x : X b, Fintype.card (Σ w : W b, QAssign b x w)
          ≤ ∑ _x : X b, Fintype.card (W b) * r ^ (d - l + 1) :=
            Finset.sum_le_sum fun x _ ↦ hterm x
        _ = (Fintype.card (X b) * Fintype.card (W b)) * r ^ (d - l + 1) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_assoc]
        _ ≤ Nat.multinomial Finset.univ κ * r ^ (d - l + 1) :=
            Nat.mul_le_mul_right _ (hXW_le b)
    exact (Finset.sum_le_sum fun b _ ↦ hinner b).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hB_card]; ring)
  have hnat_bound :
      (∑ V ∈ (allAppearingFactors T r k ℓ).filter (fun V ↦ V.mult = κ),
        ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (T * r)) ↦
          V ∈ appearingFactors T r k ℓ π),
          posMult ℓ π V) ≤
        (l ! * Nat.stirlingSecond d l) * r ^ (d - l + 1) * (T * r - d)! *
          Nat.multinomial Finset.univ κ := by
    rw [← hPairs_card]
    refine hPairs_le_VX.trans ((Nat.mul_le_mul_right _ (hVX_le.trans hsigma_le)).trans_eq ?_)
    ring
  have hreal_bound :
      ((∑ V ∈ (allAppearingFactors T r k ℓ).filter (fun V ↦ V.mult = κ),
        ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (T * r)) ↦
          V ∈ appearingFactors T r k ℓ π),
          posMult ℓ π V : ℕ) : ℝ) ≤
        ((l ! * Nat.stirlingSecond d l : ℕ) : ℝ) * (r : ℝ) ^ (d - l + 1) *
          ((T * r - d)! : ℝ) * (Nat.multinomial Finset.univ κ : ℝ) := by
    exact_mod_cast hnat_bound
  have hfac_Tr : ((T * r)! : ℝ) =
      (Nat.choose (T * r) d : ℝ) * (d ! : ℝ) * ((T * r - d)! : ℝ) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hd_le_Tr).symm
  have hchoose_pos : (0 : ℝ) < (Nat.choose (T * r) d : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hd_le_Tr)
  have hd_fac_pos : (0 : ℝ) < (d ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
  have hsub_pos : (0 : ℝ) < ((T * r - d)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hTr_fac_pos : (0 : ℝ) < (((T * r)!) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [higherCycleWeight_def, hl_num]
  push_cast at hreal_bound ⊢
  change (1 / (((T * r)!) : ℝ)) * _ ≤
    (l ! : ℝ) * (Nat.stirlingSecond d l : ℝ) * (r : ℝ) ^ (d - l + 1) /
      ((Nat.choose (T * r) d : ℝ) * ((d !) : ℝ)) * (Nat.multinomial Finset.univ κ : ℝ)
  calc (1 / (((T * r)!) : ℝ)) *
        ∑ V ∈ (allAppearingFactors T r k ℓ).filter (fun V ↦ V.mult = κ),
          ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (T * r)) ↦
            V ∈ appearingFactors T r k ℓ π),
            (posMult ℓ π V : ℝ)
      ≤ (1 / (((T * r)!) : ℝ)) *
          ((l ! : ℝ) * (Nat.stirlingSecond d l : ℝ) * (r : ℝ) ^ (d - l + 1) *
            ((T * r - d)! : ℝ) * (Nat.multinomial Finset.univ κ : ℝ)) :=
        mul_le_mul_of_nonneg_left hreal_bound (by positivity)
    _ = (l ! : ℝ) * (Nat.stirlingSecond d l : ℝ) * (r : ℝ) ^ (d - l + 1) /
          ((Nat.choose (T * r) d : ℝ) * ((d !) : ℝ)) *
          (Nat.multinomial Finset.univ κ : ℝ) := by
        rw [hfac_Tr]
        field_simp [hchoose_pos.ne', hd_fac_pos.ne', hsub_pos.ne']

/-- Aggregated position-multiplicity-weighted norm polynomial upper bound for cycle factors
$V \in B(\ell)$ with $n(V) > n(\ell) = l$:
$$\sum_{\substack{V \in B(\ell) \\ n(V) > l}}
\Bigl(\frac{1}{(T r)!} \sum_{\pi : V \in B(\ell, \pi)} \mathrm{posMult}(\ell, \pi, V)\Bigr)
\|V(v)\| \le
\sum_{d = l + 1}^{k} W_{d, \Delta}(T)
\sum_{\kappa \in \mathcal{M}(k, d)[\Delta]} \binom{k}{\kappa}
\prod_{i=1}^{T r} \|v_i\|^{2 \kappa_i}.$$ -/
theorem sum_posMult_counting_cycles_higher {T r k l : ℕ} (hk : 1 ≤ k)
    {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    {Δ : DoubleOrbit T k} {ℓ : ExpIndex T k}
    (hℓ : (Quotient.mk'' (Quotient.mk'' ℓ : PermOrbit T k) : DoubleOrbit T k) = Δ)
    (hl : expIndexCard ℓ = l) (v : Fin (T * r) → S) :
    ∑ V ∈ (allAppearingFactors T r k ℓ).filter (fun V ↦ l < V.numDistinct),
        ((1 / (((T * r)!) : ℝ)) *
          ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (T * r)) ↦
            V ∈ appearingFactors T r k ℓ π), (posMult ℓ π V : ℝ)) * ‖V.eval v‖ ≤
      ∑ d ∈ Finset.Icc (l + 1) k, higherCycleWeight T r d Δ *
        ∑ κ ∈ multSetOfDoubleOrbit T r k d Δ,
          (Nat.multinomial Finset.univ κ : ℝ) * ∏ i : Fin (T * r), ‖v i‖ ^ (2 * κ i) := by
  classical
  let Γ : ExpFactorData T r k := ⟨ℓ⟩
  have hΓ : Γ.toDoubleOrbit = Δ := by rw [ExpFactorData.toDoubleOrbit_def]; exact hℓ
  set S_gt := (allAppearingFactors T r k ℓ).filter (fun V ↦ l < V.numDistinct)
  have hsplit_d :
      ∑ V ∈ S_gt,
          ((1 / (((T * r)!) : ℝ)) *
            ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (T * r)) ↦
              V ∈ appearingFactors T r k ℓ π), (posMult ℓ π V : ℝ)) * ‖V.eval v‖ =
        ∑ d ∈ Finset.Icc (l + 1) k,
          ∑ V ∈ S_gt.filter (fun V ↦ V.numDistinct = d),
            ((1 / (((T * r)!) : ℝ)) *
              ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (T * r)) ↦
                V ∈ appearingFactors T r k ℓ π), (posMult ℓ π V : ℝ)) * ‖V.eval v‖ := by
    have hsub : S_gt ⊆ (Finset.Icc (l + 1) k).biUnion
        (fun d ↦ S_gt.filter fun V ↦ V.numDistinct = d) := by
      intro V hV
      obtain ⟨_, hlt⟩ := Finset.mem_filter.mp hV
      exact Finset.mem_biUnion.mpr ⟨V.numDistinct, Finset.mem_Icc.mpr ⟨hlt, V.numDistinct_le⟩,
        Finset.mem_filter.mpr ⟨hV, rfl⟩⟩
    have hsup : (Finset.Icc (l + 1) k).biUnion
        (fun d ↦ S_gt.filter fun V ↦ V.numDistinct = d) ⊆ S_gt := by
      intro V hV
      obtain ⟨_, _, hV'⟩ := Finset.mem_biUnion.mp hV
      exact (Finset.mem_filter.mp hV').1
    rw [← Finset.sum_biUnion]
    · exact Finset.sum_congr (Finset.Subset.antisymm hsub hsup) fun _ _ ↦ rfl
    · intro d₁ _ d₂ _ hne
      change Disjoint (S_gt.filter fun V ↦ V.numDistinct = d₁)
        (S_gt.filter fun V ↦ V.numDistinct = d₂)
      rw [Finset.disjoint_left]
      intro V h₁ h₂
      exact hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  rw [hsplit_d]
  refine Finset.sum_le_sum fun d hd ↦ ?_
  have hld : l < d := Nat.lt_of_succ_le (Finset.mem_Icc.mp hd).1
  have hV_norm : ∀ V ∈ S_gt.filter (fun V ↦ V.numDistinct = d),
      ((1 / (((T * r)!) : ℝ)) *
        ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (T * r)) ↦
          V ∈ appearingFactors T r k ℓ π), (posMult ℓ π V : ℝ)) * ‖V.eval v‖ ≤
      ((1 / (((T * r)!) : ℝ)) *
        ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (T * r)) ↦
          V ∈ appearingFactors T r k ℓ π), (posMult ℓ π V : ℝ)) *
        ∏ i : Fin (T * r), ‖v i‖ ^ (2 * V.mult i) := fun V _ ↦
    mul_le_mul_of_nonneg_left (V.norm_eval_le v) (by positivity)
  refine (Finset.sum_le_sum hV_norm).trans ?_
  have hfib_k :
      ∑ V ∈ S_gt.filter (fun V ↦ V.numDistinct = d),
          ((1 / (((T * r)!) : ℝ)) *
            ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (T * r)) ↦
              V ∈ appearingFactors T r k ℓ π), (posMult ℓ π V : ℝ)) *
            ∏ i : Fin (T * r), ‖v i‖ ^ (2 * V.mult i) ≤
        ∑ κ ∈ multSetOfDoubleOrbit T r k d Δ,
          ((1 / (((T * r)!) : ℝ)) *
            ∑ V ∈ (allAppearingFactors T r k ℓ).filter (fun V ↦ V.mult = κ),
              ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (T * r)) ↦
                V ∈ appearingFactors T r k ℓ π), (posMult ℓ π V : ℝ)) *
            ∏ i : Fin (T * r), ‖v i‖ ^ (2 * κ i) := by
    have hsub : S_gt.filter (fun V ↦ V.numDistinct = d) ⊆
        (multSetOfDoubleOrbit T r k d Δ).biUnion
          (fun κ ↦ (allAppearingFactors T r k ℓ).filter fun V ↦ V.mult = κ) := by
      intro V hV
      obtain ⟨hV_gt, rfl⟩ := Finset.mem_filter.mp hV
      obtain ⟨hV_app, _⟩ := Finset.mem_filter.mp hV_gt
      have hκ_mem := mem_multSetOfDoubleOrbit_of_mem_allAppearingFactors hk (Γ := Γ) hV_app
      rw [hΓ] at hκ_mem
      exact Finset.mem_biUnion.mpr ⟨V.mult, hκ_mem, Finset.mem_filter.mpr ⟨hV_app, rfl⟩⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans ?_
    rw [Finset.sum_biUnion]
    · refine Finset.sum_le_sum fun κ _ ↦ ?_
      have hconst : ∀ V ∈ (allAppearingFactors T r k ℓ).filter (fun V ↦ V.mult = κ),
          ((1 / (((T * r)!) : ℝ)) *
            ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (T * r)) ↦
              V ∈ appearingFactors T r k ℓ π), (posMult ℓ π V : ℝ)) *
            ∏ i : Fin (T * r), ‖v i‖ ^ (2 * V.mult i) =
          ((1 / (((T * r)!) : ℝ)) *
            ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (T * r)) ↦
              V ∈ appearingFactors T r k ℓ π), (posMult ℓ π V : ℝ)) *
            ∏ i : Fin (T * r), ‖v i‖ ^ (2 * κ i) := fun V hV ↦ by
        rw [(Finset.mem_filter.mp hV).2]
      rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul, ← Finset.mul_sum]
    · intro κ₁ _ κ₂ _ hne
      change Disjoint ((allAppearingFactors T r k ℓ).filter fun V ↦ V.mult = κ₁)
        ((allAppearingFactors T r k ℓ).filter fun V ↦ V.mult = κ₂)
      rw [Finset.disjoint_left]
      intro V h₁ h₂
      exact hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  refine hfib_k.trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun κ hκ ↦ ?_
  obtain ⟨hsum, hcard⟩ := mem_multSet_iff.mp (mem_multSetOfDoubleOrbit_iff.mp hκ).1
  have hpos := sum_posMult_mult_eq_le hk ℓ κ hsum (by rwa [hl, hcard])
  rw [hℓ, hcard] at hpos
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hpos (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _)

end AggregatedCycleCounting

end arxiv_2412_12413
end Papers
