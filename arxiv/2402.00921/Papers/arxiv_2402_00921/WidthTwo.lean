module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Chiarelli, Clément Dallard, Andreas
   Darmann, Stefan Lendl, Martin Milanič, Peter Muršič, Ulrich Pferschy, "Allocation of
   Indivisible Items with a Common Preference Graph: Minimizing Total Dissatisfaction",
   arXiv:2402.00921, https://arxiv.org/abs/2402.00921. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.MaxFlow.ChainCover
public import CslibFrontier.Algorithms.Lean.MaxFlow.Hungarian
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2402_00921.Preliminaries
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Minimum-Weight `k`-Matchings and Preference Graphs of Width at Most Two

Formalizes Appendix A (Lemma `matching-k-min-sum` and the proof of Theorem
`th:width-two-MINMAX-MINSUM`) of `arXiv:2402.00921`.

## Main definitions

* `Papers.arxiv_2402_00921.IsKMatching`, `IsMinWeightKMatching`: matchings of cardinality `k`
  and minimum-weight `k`-matchings in bipartite graphs.
* `Papers.arxiv_2402_00921.paddedKMatchingCost`, `minWeightKMatching`: constructive reduction
  of minimum-weight `k`-matching to the Hungarian assignment algorithm on a `(2n - k) × (2n - k)`
  padded instance (`Cslib.Algorithms.Lean.MaxFlow.hungarian`).
* `Papers.arxiv_2402_00921.widthTwoHatGraph`: the undirected bipartite graph `Ĝ` on `V ⊕ V`
  from Appendix A.
* `Papers.arxiv_2402_00921.widthTwoEdge`, `widthTwoWeight`, `widthTwoOptimalAllocation`:
  constructive optimal allocation for preference graphs of width at most `2` via Dilworth's
  2-chain partition (`Cslib.Algorithms.Lean.MaxFlow.minChainCover`) and `minWeightKMatching`.

## Main results

* `Papers.arxiv_2402_00921.isMinWeightKMatching_minWeightKMatching`,
  `exists_isMinWeightKMatching_real` (Lemma `matching-k-min-sum`): correctness of the padded
  Hungarian reduction for minimum-weight `k`-matchings (both `ℕ`-weighted constructive and
  `ℝ`-weighted existence forms).
* `Papers.arxiv_2402_00921.widthTwoHatGraph_isBipartite`: `Ĝ` is bipartite with independent
  parts `P ∪ Q'` and `Q ∪ P'` and has the perfect matching `{(v, v') | v ∈ V}`.
* `Papers.arxiv_2402_00921.widthTwoOptimalAllocation_isOptimal`,
  `optDissatisfaction_width_le_two_eq_minWeightKMatching` (Theorem `th:width-two-MINMAX-MINSUM`,
  combinatorial and algorithmic reduction): exact optimality of `widthTwoOptimalAllocation` for
  every DAG of width at most `2` and every finite agent set `K`.

## References

* N. Chiarelli, C. Dallard, A. Darmann, S. Lendl, M. Milanič, P. Muršič, U. Pferschy,
  *Allocation of Indivisible Items with a Common Preference Graph: Minimizing Total
  Dissatisfaction*, arXiv:2402.00921.
-/

public section

namespace Papers.arxiv_2402_00921

open Relation Cslib.Algorithms.Lean.MaxFlow

/-! ### Minimum-weight `k`-matchings (Lemma `matching-k-min-sum`) -/

section KMatching

variable {L R α : Type*}

/-- A matching of cardinality `k` in a bipartite graph `E : L × R → Bool`. -/
def IsKMatching (E : L × R → Bool) (k : ℕ) (M : Finset (L × R)) : Prop :=
  IsMatching E M ∧ M.card = k

theorem isKMatching_iff {E : L × R → Bool} {k : ℕ} {M : Finset (L × R)} :
    IsKMatching E k M ↔ IsMatching E M ∧ M.card = k := by rfl

/-- A matching of cardinality `k` of minimum total weight `matchingCost w M`. -/
def IsMinWeightKMatching [AddCommMonoid α] [LE α] (E : L × R → Bool) (w : L × R → α)
    (k : ℕ) (M : Finset (L × R)) : Prop :=
  IsKMatching E k M ∧ ∀ M', IsKMatching E k M' → matchingCost w M ≤ matchingCost w M'

theorem isMinWeightKMatching_iff [AddCommMonoid α] [LE α] {E : L × R → Bool} {w : L × R → α}
    {k : ℕ} {M : Finset (L × R)} :
    IsMinWeightKMatching E w k M ↔
      IsKMatching E k M ∧ ∀ M', IsKMatching E k M' → matchingCost w M ≤ matchingCost w M' := by
  rfl

theorem isMatching_subset {E : L × R → Bool} {M N : Finset (L × R)}
    (hM : IsMatching E M) (hNM : N ⊆ M) : IsMatching E N :=
  ⟨fun e he => hM.1 e (hNM he),
   fun u v₁ v₂ h1 h2 => hM.2.1 u v₁ v₂ (hNM h1) (hNM h2),
   fun u₁ u₂ v h1 h2 => hM.2.2 u₁ u₂ v (hNM h1) (hNM h2)⟩

theorem card_matchedLeft_eq [DecidableEq L] {E : L × R → Bool} {M : Finset (L × R)}
    (hM : IsMatching E M) : (matchedLeft M).card = M.card := by
  rw [matchedLeft, Finset.card_image_of_injOn]
  rintro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 (hu : u₁ = u₂)
  subst hu
  exact Prod.ext rfl (hM.2.1 u₁ v₁ v₂ h1 h2)

theorem card_matchedRight_eq [DecidableEq R] {E : L × R → Bool} {M : Finset (L × R)}
    (hM : IsMatching E M) : (matchedRight M).card = M.card := by
  rw [matchedRight, Finset.card_image_of_injOn]
  rintro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 (hv : v₁ = v₂)
  subst hv
  exact Prod.ext (hM.2.2 u₁ u₂ v₁ h1 h2) rfl

private theorem card_of_isPerfectMatching [DecidableEq L] [DecidableEq R] [Fintype L] [Fintype R]
    {E : L × R → Bool} {M : Finset (L × R)} (hM : IsPerfectMatching E M) :
    M.card = Fintype.card L := by
  rw [← card_matchedLeft_eq hM.1, hM.2.1, Finset.card_univ]

/-- Existence form of **Lemma `matching-k-min-sum`** for arbitrary nonnegative real weights on a
finite bipartite graph having a perfect matching. -/
theorem exists_isMinWeightKMatching_real [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (E : L × R → Bool) (w : L × R → ℝ) (k : ℕ)
    (hPM : ∃ M₀, IsPerfectMatching E M₀) (hk : k ≤ Fintype.card L) :
    ∃ M : Finset (L × R), IsMinWeightKMatching E w k M := by
  classical
  obtain ⟨M₀, hM₀⟩ := hPM
  have hcard₀ : k ≤ M₀.card := by rwa [card_of_isPerfectMatching hM₀]
  obtain ⟨M₁, hM₁sub, hM₁card⟩ := Finset.exists_subset_card_eq hcard₀
  let S : Finset (Finset (L × R)) := Finset.univ.filter fun M => IsKMatching E k M
  have hS : S.Nonempty := ⟨M₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    isMatching_subset hM₀.1 hM₁sub, hM₁card⟩⟩
  obtain ⟨M, hMmem, hMmin⟩ := Finset.exists_min_image S (matchingCost w) hS
  refine ⟨M, (Finset.mem_filter.mp hMmem).2, fun M' hM' => ?_⟩
  exact hMmin M' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM'⟩)

/-! #### Constructive padded Hungarian reduction on `Fin n × Fin n` -/

/-- Big-`M` penalty strictly exceeding the maximum possible weight of any matching of size `≤ n`. -/
def kMatchingBigM {n : ℕ} (w : Fin n × Fin n → ℕ) : ℕ :=
  1 + n * (Finset.univ.sup w + 1)

theorem matchingCost_lt_kMatchingBigM {n : ℕ} (w : Fin n × Fin n → ℕ)
    {M : Finset (Fin n × Fin n)} (hcard : M.card ≤ n) :
    matchingCost w M < kMatchingBigM w := by
  have hle : matchingCost w M ≤ M.card * Finset.univ.sup w := by
    rw [matchingCost]
    calc
      ∑ e ∈ M, w e ≤ ∑ _e ∈ M, Finset.univ.sup w :=
        Finset.sum_le_sum fun e _ => Finset.le_sup (Finset.mem_univ e)
      _ = M.card * Finset.univ.sup w := by simp
  unfold kMatchingBigM
  have h1 : M.card * Finset.univ.sup w ≤ n * Finset.univ.sup w := Nat.mul_le_mul_right _ hcard
  have h2 : n * Finset.univ.sup w ≤ n * (Finset.univ.sup w + 1) :=
    Nat.mul_le_mul_left n (Nat.le_succ _)
  omega

/-- Padded `(n + (n - k)) × (n + (n - k))` integer cost matrix reducing minimum-weight `k`-matching
in `(E, w)` to minimum-cost perfect matching:
* real-to-real `(u, v)`: `w (u, v)` if `E (u, v) = true`, else `kMatchingBigM w`;
* real-to-dummy and dummy-to-real: `0`;
* dummy-to-dummy: `kMatchingBigM w`. -/
def paddedKMatchingCost {n : ℕ} (E : Fin n × Fin n → Bool) (w : Fin n × Fin n → ℕ) (k : ℕ)
    (p : Fin (n + (n - k)) × Fin (n + (n - k))) : ℤ :=
  if hu : p.1.val < n then
    if hv : p.2.val < n then
      if E (⟨p.1.val, hu⟩, ⟨p.2.val, hv⟩) then
        (w (⟨p.1.val, hu⟩, ⟨p.2.val, hv⟩) : ℤ)
      else (kMatchingBigM w : ℤ)
    else 0
  else
    if p.2.val < n then 0 else (kMatchingBigM w : ℤ)

theorem paddedKMatchingCost_nonneg {n : ℕ} (E : Fin n × Fin n → Bool) (w : Fin n × Fin n → ℕ)
    (k : ℕ) (p : Fin (n + (n - k)) × Fin (n + (n - k))) :
    0 ≤ paddedKMatchingCost E w k p := by
  unfold paddedKMatchingCost
  split_ifs <;> positivity

/-- Constructive minimum-weight `k`-matching extracted from the Hungarian algorithm on
`paddedKMatchingCost E w k`. -/
def minWeightKMatching {n : ℕ} (E : Fin n × Fin n → Bool) (w : Fin n × Fin n → ℕ) (k : ℕ) :
    Finset (Fin n × Fin n) :=
  let P := (hungarian (paddedKMatchingCost E w k)).matching
  Finset.univ.filter fun p : Fin n × Fin n =>
    (Fin.castAdd (n - k) p.1, Fin.castAdd (n - k) p.2) ∈ P

private theorem exists_padded_extension {n : ℕ} (E : Fin n × Fin n → Bool)
    (w : Fin n × Fin n → ℕ) {k : ℕ} {M : Finset (Fin n × Fin n)}
    (hM : IsKMatching E k M) :
    ∃ P : Finset (Fin (n + (n - k)) × Fin (n + (n - k))),
      IsPerfectMatching (fun _ => true) P ∧
        matchingCost (paddedKMatchingCost E w k) P = ((matchingCost w M : ℕ) : ℤ) := by
  let m := n + (n - k)
  let UL : Finset (Fin n) := Finset.univ \ matchedLeft M
  let UR : Finset (Fin n) := Finset.univ \ matchedRight M
  have hULcard : UL.card = n - k := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      card_matchedLeft_eq hM.1, hM.2]
  have hURcard : UR.card = n - k := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      card_matchedRight_eq hM.1, hM.2]
  let eL : UL ≃ Fin (n - k) := UL.equivFinOfCardEq hULcard
  let eR : Fin (n - k) ≃ UR := (UR.equivFinOfCardEq hURcard).symm
  let toF : Fin m → Fin m := fun u =>
    if hu : u.val < n then
      let u' : Fin n := ⟨u.val, hu⟩
      if hmem : ∃ v, (u', v) ∈ M then
        Fin.castAdd (n - k) (Classical.choose hmem)
      else
        Fin.natAdd n (eL ⟨u', Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
          fun hm => hmem (mem_matchedLeft.mp hm)⟩⟩)
    else
      Fin.castAdd (n - k) (eR ⟨u.val - n, by omega⟩).val
  let invF : Fin m → Fin m := fun v =>
    if hv : v.val < n then
      let v' : Fin n := ⟨v.val, hv⟩
      if hmem : ∃ u, (u, v') ∈ M then
        Fin.castAdd (n - k) (Classical.choose hmem)
      else
        Fin.natAdd n (eR.symm ⟨v', Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
          fun hm => hmem (mem_matchedRight.mp hm)⟩⟩)
    else
      Fin.castAdd (n - k) (eL.symm ⟨v.val - n, by omega⟩).val
  let σ : Equiv.Perm (Fin m) :=
    { toFun := toF
      invFun := invF
      left_inv := by
        intro u
        by_cases hu : u.val < n
        · let u' : Fin n := ⟨u.val, hu⟩
          by_cases hmem : ∃ v, (u', v) ∈ M
          · set v' := Classical.choose hmem
            have hvspec : (u', v') ∈ M := Classical.choose_spec hmem
            have hvmem : ∃ u₁, (u₁, v') ∈ M := ⟨u', hvspec⟩
            have huspec := Classical.choose_spec hvmem
            have hu_eq : Classical.choose hvmem = u' := hM.1.2.2 _ u' v' huspec hvspec
            have h1 : toF u = Fin.castAdd (n - k) v' := by
              simp only [toF, hu, ↓reduceDIte]
              have hmem' : ∃ v, ((⟨u.val, hu⟩ : Fin n), v) ∈ M := hmem
              simp only [hmem', ↓reduceDIte, v', u']
            rw [h1]
            have hlt : (Fin.castAdd (n - k) v').val < n := v'.isLt
            simp only [invF, hlt, ↓reduceDIte]
            have hfeq : (⟨(Fin.castAdd (n - k) v').val, hlt⟩ : Fin n) = v' := Fin.ext rfl
            rw [hfeq]
            simp only [hvmem, ↓reduceDIte, hu_eq]
            exact Fin.ext rfl
          · set d := eL ⟨u', Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
              fun hm => hmem (mem_matchedLeft.mp hm)⟩⟩
            have h1 : toF u = Fin.natAdd n d := by
              simp only [toF, hu, ↓reduceDIte]
              have hne' : ¬ ∃ v, ((⟨u.val, hu⟩ : Fin n), v) ∈ M := hmem
              simp only [hne', ↓reduceDIte, d, u']
            rw [h1]
            have hge : ¬ (Fin.natAdd n d).val < n := by simp
            simp only [invF, hge, ↓reduceDIte]
            have hfeq : (⟨(Fin.natAdd n d).val - n, by omega⟩ : Fin (n - k)) = d :=
              Fin.ext (by simp)
            rw [hfeq]
            have hsym : (eL.symm d).val = u' := congrArg Subtype.val (eL.symm_apply_apply _)
            rw [hsym]
            exact Fin.ext rfl
        · set vr := eR ⟨u.val - n, by omega⟩
          have h1 : toF u = Fin.castAdd (n - k) vr.val := by
            simp only [toF, hu, ↓reduceDIte, vr]
          rw [h1]
          have hlt : (Fin.castAdd (n - k) vr.val).val < n := vr.val.isLt
          simp only [invF, hlt, ↓reduceDIte]
          have hfeq : (⟨(Fin.castAdd (n - k) vr.val).val, hlt⟩ : Fin n) = vr.val := Fin.ext rfl
          rw [hfeq]
          have hvnot : ¬ ∃ u₁, (u₁, vr.val) ∈ M := fun hex =>
            (Finset.mem_sdiff.mp vr.2).2 (mem_matchedRight.mpr hex)
          simp only [hvnot, ↓reduceDIte]
          have hsub : (⟨vr.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
              fun hm => hvnot (mem_matchedRight.mp hm)⟩⟩ : UR) = vr := Subtype.ext rfl
          rw [hsub]
          have hsym := eR.symm_apply_apply ⟨u.val - n, by omega⟩
          exact Fin.ext (by
            change n + (eR.symm vr).val = u.val
            rw [hsym]; dsimp; omega)
      right_inv := by
        intro v
        by_cases hv : v.val < n
        · let v' : Fin n := ⟨v.val, hv⟩
          by_cases hmem : ∃ u, (u, v') ∈ M
          · set u' := Classical.choose hmem
            have huspec : (u', v') ∈ M := Classical.choose_spec hmem
            have humem : ∃ v₁, (u', v₁) ∈ M := ⟨v', huspec⟩
            have hvspec := Classical.choose_spec humem
            have hv_eq : Classical.choose humem = v' := hM.1.2.1 u' _ v' hvspec huspec
            have h1 : invF v = Fin.castAdd (n - k) u' := by
              simp only [invF, hv, ↓reduceDIte]
              have hmem' : ∃ u, (u, (⟨v.val, hv⟩ : Fin n)) ∈ M := hmem
              simp only [hmem', ↓reduceDIte, u', v']
            rw [h1]
            have hlt : (Fin.castAdd (n - k) u').val < n := u'.isLt
            simp only [toF, hlt, ↓reduceDIte]
            have hfeq : (⟨(Fin.castAdd (n - k) u').val, hlt⟩ : Fin n) = u' := Fin.ext rfl
            rw [hfeq]
            simp only [humem, ↓reduceDIte, hv_eq]
            exact Fin.ext rfl
          · set d := eR.symm ⟨v', Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
              fun hm => hmem (mem_matchedRight.mp hm)⟩⟩
            have h1 : invF v = Fin.natAdd n d := by
              simp only [invF, hv, ↓reduceDIte]
              have hne' : ¬ ∃ u, (u, (⟨v.val, hv⟩ : Fin n)) ∈ M := hmem
              simp only [hne', ↓reduceDIte, d, v']
            rw [h1]
            have hge : ¬ (Fin.natAdd n d).val < n := by simp
            simp only [toF, hge, ↓reduceDIte]
            have hfeq : (⟨(Fin.natAdd n d).val - n, by omega⟩ : Fin (n - k)) = d :=
              Fin.ext (by simp)
            rw [hfeq]
            have hsym : (eR d).val = v' := congrArg Subtype.val (eR.apply_symm_apply _)
            rw [hsym]
            exact Fin.ext rfl
        · set ul := eL.symm ⟨v.val - n, by omega⟩
          have h1 : invF v = Fin.castAdd (n - k) ul.val := by
            simp only [invF, hv, ↓reduceDIte, ul]
          rw [h1]
          have hlt : (Fin.castAdd (n - k) ul.val).val < n := ul.val.isLt
          simp only [toF, hlt, ↓reduceDIte]
          have hfeq : (⟨(Fin.castAdd (n - k) ul.val).val, hlt⟩ : Fin n) = ul.val := Fin.ext rfl
          rw [hfeq]
          have hunot : ¬ ∃ v₁, (ul.val, v₁) ∈ M := fun hex =>
            (Finset.mem_sdiff.mp ul.2).2 (mem_matchedLeft.mpr hex)
          simp only [hunot, ↓reduceDIte]
          have hsub : (⟨ul.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
              fun hm => hunot (mem_matchedLeft.mp hm)⟩⟩ : UL) = ul := Subtype.ext rfl
          rw [hsub]
          have hsym := eL.apply_symm_apply ⟨v.val - n, by omega⟩
          exact Fin.ext (by
            change n + (eL ul).val = v.val
            rw [hsym]; dsimp; omega) }
  refine ⟨permMatching σ, isPerfectMatching_permMatching σ, ?_⟩
  rw [matchingCost_permMatching]
  have hsplit : (∑ u : Fin m, paddedKMatchingCost E w k (u, σ u)) =
      ∑ u : Fin n, paddedKMatchingCost E w k (Fin.castAdd (n - k) u, σ (Fin.castAdd (n - k) u)) +
      ∑ d : Fin (n - k), paddedKMatchingCost E w k (Fin.natAdd n d, σ (Fin.natAdd n d)) :=
    Fin.sum_univ_add _
  rw [hsplit]
  have hdummy : (∑ d : Fin (n - k),
      paddedKMatchingCost E w k (Fin.natAdd n d, σ (Fin.natAdd n d))) = 0 := by
    refine Finset.sum_eq_zero fun d _ => ?_
    have h1 : ¬ (Fin.natAdd n d).val < n := by simp
    have h2 : (σ (Fin.natAdd n d)).val < n := by
      change (toF (Fin.natAdd n d)).val < n
      dsimp only [toF]
      simp only [h1, ↓reduceDIte]
      exact (eR _).val.isLt
    simp only [paddedKMatchingCost, h1, ↓reduceDIte, h2, ↓reduceIte]
  rw [hdummy, add_zero]
  have hreal_zero : ∀ u : Fin n, u ∉ matchedLeft M →
      paddedKMatchingCost E w k (Fin.castAdd (n - k) u, σ (Fin.castAdd (n - k) u)) = 0 := by
    intro u hu
    have hnot : ¬ ∃ v, (u, v) ∈ M := fun hex => hu (mem_matchedLeft.mpr hex)
    have hσ : σ (Fin.castAdd (n - k) u) = Fin.natAdd n (eL ⟨u, Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ _, fun hm => hnot (mem_matchedLeft.mp hm)⟩⟩) := by
      change toF (Fin.castAdd (n - k) u) = _
      dsimp only [toF]
      have hlt : (Fin.castAdd (n - k) u).val < n := u.isLt
      simp only [hlt, ↓reduceDIte]
      have hfeq : (⟨(Fin.castAdd (n - k) u).val, hlt⟩ : Fin n) = u := Fin.ext rfl
      rw [hfeq]
      simp only [hnot, ↓reduceDIte]
    rw [hσ]
    simp [paddedKMatchingCost, u.isLt]
  rw [← Finset.sum_subset (Finset.subset_univ (matchedLeft M)) (fun u _ hu => hreal_zero u hu)]
  rw [matchingCost, Nat.cast_sum]
  symm
  refine Finset.sum_nbij (fun e => e.1) (fun e he => mem_matchedLeft.mpr ⟨e.2, he⟩) ?_ ?_ ?_
  · rintro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 (hu : u₁ = u₂)
    subst hu
    exact Prod.ext rfl (hM.1.2.1 u₁ v₁ v₂ h1 h2)
  · intro u hu
    obtain ⟨v, hv⟩ := mem_matchedLeft.mp (by simpa using hu)
    exact ⟨(u, v), hv, rfl⟩
  · rintro ⟨u, v⟩ he
    have hex : ∃ v', (u, v') ∈ M := ⟨v, he⟩
    have hv_eq : Classical.choose hex = v := hM.1.2.1 u _ v (Classical.choose_spec hex) he
    have hσ : σ (Fin.castAdd (n - k) u) = Fin.castAdd (n - k) v := by
      change toF (Fin.castAdd (n - k) u) = _
      dsimp only [toF]
      have hlt : (Fin.castAdd (n - k) u).val < n := u.isLt
      simp only [hlt, ↓reduceDIte]
      have hfeq : (⟨(Fin.castAdd (n - k) u).val, hlt⟩ : Fin n) = u := Fin.ext rfl
      rw [hfeq]
      simp only [hex, ↓reduceDIte, hv_eq]
    rw [hσ]
    have hE : E (u, v) = true := hM.1.1 (u, v) he
    simp [paddedKMatchingCost, u.isLt, v.isLt, hE]

/-- **Lemma `matching-k-min-sum` (constructive Hungarian reduction)**: given a balanced bipartite
graph `E : Fin n × Fin n → Bool` having a perfect matching, edge weights `w : Fin n × Fin n → ℕ`,
and `k ≤ n`, `minWeightKMatching E w k` is a minimum-weight `k`-matching of `E`. -/
theorem isMinWeightKMatching_minWeightKMatching {n : ℕ} (E : Fin n × Fin n → Bool)
    (w : Fin n × Fin n → ℕ) {k : ℕ} (hPM : ∃ M₀, IsPerfectMatching E M₀) (hk : k ≤ n) :
    IsMinWeightKMatching E w k (minWeightKMatching E w k) := by
  let P := (hungarian (paddedKMatchingCost E w k)).matching
  have hPmin : IsMinCostPerfectMatching (fun _ => true) (paddedKMatchingCost E w k) P :=
    (hungarian_correct (paddedKMatchingCost E w k)).1
  have hPperf : IsPerfectMatching (fun _ => true) P := hPmin.1
  obtain ⟨M₀, hM₀⟩ := hPM
  have hcard₀ : k ≤ M₀.card := by
    rw [card_of_isPerfectMatching hM₀, Fintype.card_fin]
    exact hk
  obtain ⟨M₁, hM₁sub, hM₁card⟩ := Finset.exists_subset_card_eq hcard₀
  have hM₁ : IsKMatching E k M₁ := ⟨isMatching_subset hM₀.1 hM₁sub, hM₁card⟩
  obtain ⟨P₁, hP₁perf, hP₁cost⟩ := exists_padded_extension E w hM₁
  have hPcost_lt : matchingCost (paddedKMatchingCost E w k) P < (kMatchingBigM w : ℤ) := by
    have hle := hPmin.2 P₁ hP₁perf
    rw [hP₁cost] at hle
    exact hle.trans_lt (Nat.cast_lt.mpr (matchingCost_lt_kMatchingBigM w (hM₁card.le.trans hk)))
  have hno_big : ∀ e ∈ P, paddedKMatchingCost E w k e < (kMatchingBigM w : ℤ) := by
    intro e he
    have hle : paddedKMatchingCost E w k e ≤ matchingCost (paddedKMatchingCost E w k) P := by
      rw [matchingCost]
      exact Finset.single_le_sum (fun x _ => paddedKMatchingCost_nonneg E w k x) he
    exact hle.trans_lt hPcost_lt
  have hno_dd : ∀ e ∈ P, e.1.val < n ∨ e.2.val < n := by
    intro e he
    by_contra h
    push Not at h
    have h1 : ¬ e.1.val < n := not_lt.mpr h.1
    have h2 : ¬ e.2.val < n := not_lt.mpr h.2
    have hval : paddedKMatchingCost E w k e = (kMatchingBigM w : ℤ) := by
      simp [paddedKMatchingCost, h1, h2]
    exact (lt_irrefl _ (hval ▸ hno_big e he))
  let M := minWeightKMatching E w k
  have hmemM : ∀ p : Fin n × Fin n, p ∈ M ↔
      (Fin.castAdd (n - k) p.1, Fin.castAdd (n - k) p.2) ∈ P := by
    intro p; simp [M, minWeightKMatching, P]
  have hMmatch : IsMatching E M := by
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      have he := (hmemM p).mp hp
      have hlt := hno_big _ he
      by_contra hE
      have hEf : E p = false := Bool.eq_false_iff.mpr hE
      have hval : paddedKMatchingCost E w k
          (Fin.castAdd (n - k) p.1, Fin.castAdd (n - k) p.2) = (kMatchingBigM w : ℤ) := by
        simp [paddedKMatchingCost, p.1.isLt, p.2.isLt, hEf]
      exact lt_irrefl _ (hval ▸ hlt)
    · intro u v₁ v₂ h1 h2
      have := hPperf.1.2.1 _ _ _ ((hmemM (u, v₁)).mp h1) ((hmemM (u, v₂)).mp h2)
      exact Fin.ext (by simpa using congrArg Fin.val this)
    · intro u₁ u₂ v h1 h2
      have := hPperf.1.2.2 _ _ _ ((hmemM (u₁, v)).mp h1) ((hmemM (u₂, v)).mp h2)
      exact Fin.ext (by simpa using congrArg Fin.val this)
  -- Partition `P` into real-real, real-dummy, dummy-real edges to compute `M.card` and cost
  let P_rr := P.filter fun e => e.1.val < n ∧ e.2.val < n
  let P_rd := P.filter fun e => e.1.val < n ∧ ¬ e.2.val < n
  let P_dr := P.filter fun e => ¬ e.1.val < n ∧ e.2.val < n
  have hP_card : P.card = n + (n - k) := by
    rw [card_of_isPerfectMatching hPperf, Fintype.card_fin]
  have hP_rr_card : P_rr.card = M.card := by
    symm
    refine Finset.card_nbij (fun p => (Fin.castAdd (n - k) p.1, Fin.castAdd (n - k) p.2))
      (fun p hp => Finset.mem_filter.mpr ⟨(hmemM p).mp hp, p.1.isLt, p.2.isLt⟩) ?_ ?_
    · intro p₁ _ p₂ _ heq
      have h1 := congrArg (fun x => x.1.val) heq
      have h2 := congrArg (fun x => x.2.val) heq
      exact Prod.ext (Fin.ext h1) (Fin.ext h2)
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨heP, h1, h2⟩
      exact ⟨(⟨e.1.val, h1⟩, ⟨e.2.val, h2⟩), (hmemM _).mpr (by simpa using heP), by ext <;> rfl⟩
  have hP_dr_card : P_dr.card = n - k := by
    have himg : P_dr.image Prod.fst =
        Finset.univ.filter fun u : Fin (n + (n - k)) => ¬ u.val < n := by
      ext u
      simp only [Finset.mem_image, P_dr, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨e, ⟨-, hu, -⟩, rfl⟩; exact hu
      · intro hu
        obtain ⟨v, hv⟩ := mem_matchedLeft.mp (hPperf.2.1.symm ▸ Finset.mem_univ u)
        exact ⟨(u, v), ⟨hv, hu, (hno_dd _ hv).resolve_left hu⟩, rfl⟩
    have hcard_img : (P_dr.image Prod.fst).card = P_dr.card :=
      Finset.card_image_of_injOn fun e₁ h1 e₂ h2 (heq : e₁.1 = e₂.1) =>
        Prod.ext heq (hPperf.1.2.1 e₁.1 e₁.2 e₂.2 (Finset.mem_filter.mp h1).1
          (heq ▸ (Finset.mem_filter.mp h2).1))
    rw [← hcard_img, himg]
    have hcard_dum : (Finset.univ : Finset (Fin (n - k))).card =
        (Finset.univ.filter fun u : Fin (n + (n - k)) => ¬ u.val < n).card := by
      refine Finset.card_nbij (Fin.natAdd n)
        (fun d _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
        (fun _ _ _ _ h => Fin.ext (by
          have hval := congrArg Fin.val h
          simp only [Fin.val_natAdd] at hval
          omega)) ?_
      intro u hu
      have hge : ¬ u.val < n := (Finset.mem_filter.mp hu).2
      exact ⟨⟨u.val - n, by omega⟩, Finset.mem_univ _, Fin.ext (by simp; omega)⟩
    rw [← hcard_dum, Finset.card_univ, Fintype.card_fin]
  have hP_rd_card : P_rd.card = n - k := by
    have himg : P_rd.image Prod.snd =
        Finset.univ.filter fun v : Fin (n + (n - k)) => ¬ v.val < n := by
      ext v
      simp only [Finset.mem_image, P_rd, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨e, ⟨-, -, hv⟩, rfl⟩; exact hv
      · intro hv
        obtain ⟨u, hu⟩ := mem_matchedRight.mp (hPperf.2.2.symm ▸ Finset.mem_univ v)
        exact ⟨(u, v), ⟨hu, (hno_dd _ hu).resolve_right hv, hv⟩, rfl⟩
    have hcard_img : (P_rd.image Prod.snd).card = P_rd.card :=
      Finset.card_image_of_injOn fun e₁ h1 e₂ h2 (heq : e₁.2 = e₂.2) =>
        Prod.ext (hPperf.1.2.2 e₁.1 e₂.1 e₁.2 (Finset.mem_filter.mp h1).1
          (heq ▸ (Finset.mem_filter.mp h2).1)) heq
    rw [← hcard_img, himg]
    have hcard_dum : (Finset.univ : Finset (Fin (n - k))).card =
        (Finset.univ.filter fun v : Fin (n + (n - k)) => ¬ v.val < n).card := by
      refine Finset.card_nbij (Fin.natAdd n)
        (fun d _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
        (fun _ _ _ _ h => Fin.ext (by
          have hval := congrArg Fin.val h
          simp only [Fin.val_natAdd] at hval
          omega)) ?_
      intro v hv
      have hge : ¬ v.val < n := (Finset.mem_filter.mp hv).2
      exact ⟨⟨v.val - n, by omega⟩, Finset.mem_univ _, Fin.ext (by simp; omega)⟩
    rw [← hcard_dum, Finset.card_univ, Fintype.card_fin]
  have hP_union : P = P_rr ∪ P_rd ∪ P_dr := by
    ext e
    simp only [Finset.mem_union, P_rr, P_rd, P_dr, Finset.mem_filter]
    constructor
    · intro he
      rcases hno_dd e he with h1 | h2
      · by_cases h2 : e.2.val < n
        · exact Or.inl (Or.inl ⟨he, h1, h2⟩)
        · exact Or.inl (Or.inr ⟨he, h1, h2⟩)
      · by_cases h1 : e.1.val < n
        · exact Or.inl (Or.inl ⟨he, h1, h2⟩)
        · exact Or.inr ⟨he, h1, h2⟩
    · rintro ((⟨he, _⟩ | ⟨he, _⟩) | ⟨he, _⟩) <;> exact he
  have hdisj1 : Disjoint P_rr P_rd := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.2 h1.2
  have hdisj2 : Disjoint (P_rr ∪ P_rd) P_dr := by
    rw [Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.1 h1.1,
           Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.1 h1.1⟩
  have hMcard : M.card = k := by
    have hsum : P.card = P_rr.card + P_rd.card + P_dr.card := by
      conv_lhs => rw [hP_union]
      rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1]
    omega
  have hcost_eq : matchingCost (paddedKMatchingCost E w k) P = ((matchingCost w M : ℕ) : ℤ) := by
    rw [matchingCost, hP_union, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
    have hzd1 : ∑ e ∈ P_rd, paddedKMatchingCost E w k e = 0 :=
      Finset.sum_eq_zero fun e he => by
        rcases Finset.mem_filter.mp he with ⟨-, h1, h2⟩
        simp [paddedKMatchingCost, h1, h2]
    have hzd2 : ∑ e ∈ P_dr, paddedKMatchingCost E w k e = 0 :=
      Finset.sum_eq_zero fun e he => by
        rcases Finset.mem_filter.mp he with ⟨-, h1, h2⟩
        simp [paddedKMatchingCost, h1, h2]
    rw [hzd1, hzd2, add_zero, add_zero, matchingCost, Nat.cast_sum]
    symm
    refine Finset.sum_nbij (fun p => (Fin.castAdd (n - k) p.1, Fin.castAdd (n - k) p.2))
      (fun p hp => Finset.mem_filter.mpr ⟨(hmemM p).mp hp, p.1.isLt, p.2.isLt⟩) ?_ ?_ ?_
    · intro p₁ _ p₂ _ heq
      exact Prod.ext (Fin.ext (congrArg (fun x => x.1.val) heq))
        (Fin.ext (congrArg (fun x => x.2.val) heq))
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨heP, h1, h2⟩
      exact ⟨(⟨e.1.val, h1⟩, ⟨e.2.val, h2⟩), (hmemM _).mpr (by simpa using heP), by ext <;> rfl⟩
    · intro p hp
      have hE : E p = true := hMmatch.1 p hp
      simp [paddedKMatchingCost, p.1.isLt, p.2.isLt, hE]
  refine ⟨⟨hMmatch, hMcard⟩, fun M' hM' => ?_⟩
  obtain ⟨P', hP'perf, hP'cost⟩ := exists_padded_extension E w hM'
  have hle : matchingCost (paddedKMatchingCost E w k) P ≤
      matchingCost (paddedKMatchingCost E w k) P' := hPmin.2 P' hP'perf
  rw [hcost_eq, hP'cost] at hle
  exact Nat.cast_le.mp hle

theorem kMatchingBigM_eq {n : ℕ} (w : Fin n × Fin n → ℕ) :
    kMatchingBigM w = 1 + n * (Finset.univ.sup w + 1) := by rfl

theorem paddedKMatchingCost_apply {n : ℕ} (E : Fin n × Fin n → Bool) (w : Fin n × Fin n → ℕ)
    (k : ℕ) (p : Fin (n + (n - k)) × Fin (n + (n - k))) :
    paddedKMatchingCost E w k p =
      if hu : p.1.val < n then
        if hv : p.2.val < n then
          if E (⟨p.1.val, hu⟩, ⟨p.2.val, hv⟩) then
            (w (⟨p.1.val, hu⟩, ⟨p.2.val, hv⟩) : ℤ)
          else (kMatchingBigM w : ℤ)
        else 0
      else if p.2.val < n then 0 else (kMatchingBigM w : ℤ) := by rfl

/-- The minimum perfect-matching cost of `paddedKMatchingCost E w k` returned by the Hungarian
algorithm equals the exact weight of `minWeightKMatching E w k`. -/
theorem matchingCost_hungarian_paddedKMatchingCost {n : ℕ} (E : Fin n × Fin n → Bool)
    (w : Fin n × Fin n → ℕ) {k : ℕ} (hPM : ∃ M₀, IsPerfectMatching E M₀) (hk : k ≤ n) :
    matchingCost (paddedKMatchingCost E w k)
        (hungarian (paddedKMatchingCost E w k)).matching =
      ((matchingCost w (minWeightKMatching E w k) : ℕ) : ℤ) := by
  let P := (hungarian (paddedKMatchingCost E w k)).matching
  let M := minWeightKMatching E w k
  have hM : IsMinWeightKMatching E w k M :=
    isMinWeightKMatching_minWeightKMatching E w hPM hk
  obtain ⟨P₁, hP₁perf, hP₁cost⟩ := exists_padded_extension E w hM.1
  have hle : matchingCost (paddedKMatchingCost E w k) P ≤ ((matchingCost w M : ℕ) : ℤ) := by
    have hmin := (hungarian_correct (paddedKMatchingCost E w k)).1.2 P₁ hP₁perf
    exact hP₁cost ▸ hmin
  let f : Fin n × Fin n → Fin (n + (n - k)) × Fin (n + (n - k)) :=
    fun p => (Fin.castAdd (n - k) p.1, Fin.castAdd (n - k) p.2)
  have hfinj : Function.Injective f := fun p₁ p₂ h => by
    have h1 := congrArg (fun x => x.1.val) h
    have h2 := congrArg (fun x => x.2.val) h
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  have hsub : M.image f ⊆ P := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨p, hp, rfl⟩
    exact (Finset.mem_filter.mp hp).2
  have hge : ((matchingCost w M : ℕ) : ℤ) ≤ matchingCost (paddedKMatchingCost E w k) P := by
    calc
      ((matchingCost w M : ℕ) : ℤ)
          = ∑ p ∈ M, (w p : ℤ) := by rw [matchingCost, Nat.cast_sum]
      _ = ∑ p ∈ M, paddedKMatchingCost E w k (f p) :=
          Finset.sum_congr rfl fun p hp => by
            have hE : E p = true := hM.1.1.1 p hp
            simp [f, paddedKMatchingCost, p.1.isLt, p.2.isLt, hE]
      _ = ∑ e ∈ M.image f, paddedKMatchingCost E w k e :=
          (Finset.sum_image fun _ _ _ _ h => hfinj h).symm
      _ ≤ ∑ e ∈ P, paddedKMatchingCost E w k e :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ =>
            paddedKMatchingCost_nonneg E w k e
      _ = matchingCost (paddedKMatchingCost E w k) P := rfl
  exact le_antisymm hle hge

end KMatching

/-! ### Preference graphs of width at most `2` (Theorem `th:width-two-MINMAX-MINSUM`) -/

section WidthTwo

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The undirected graph `Ĝ` on `V ⊕ V` (`V ∪ V'`) associated with a preference graph `G` in
Appendix A: edges are `{x, y}` (`Sum.inl x, Sum.inl y`) for 2-element antichains `{x, y}` of `G`,
and `{v, v'}` (`Sum.inl v, Sum.inr v`) for all `v ∈ V`. -/
def widthTwoHatGraph (G : Digraph V) : SimpleGraph (V ⊕ V) where
  Adj a b := match a, b with
    | .inl x, .inl y => x ≠ y ∧ ¬ ReflTransGen G.Adj x y ∧ ¬ ReflTransGen G.Adj y x
    | .inl v, .inr v' => v = v'
    | .inr v', .inl v => v' = v
    | .inr _, .inr _ => False
  symm := ⟨fun a b h => by
    cases a <;> cases b <;> simp only at h ⊢
    · exact ⟨h.1.symm, h.2.2, h.2.1⟩
    · exact h.symm
    · exact h.symm⟩
  loopless := ⟨fun a h => by
    cases a <;> simp only at h
    exact h.1 rfl⟩

omit [DecidableEq V] in
/-- Dilworth's theorem specialized to DAGs of width at most `2`: `V` admits a partition into at
most two chains `c : V → Fin 2`. -/
theorem exists_two_chain_partition {G : Digraph V} (hG : IsDAG G) (hw : width G ≤ 2) :
    ∃ c : V → Fin 2, ∀ i : Fin 2, IsChain G (Finset.univ.filter fun v => c v = i) := by
  let _ : PartialOrder V := hG.toPartialOrder
  have hA : ∀ A : Finset V, _root_.IsAntichain (· ≤ ·) (A : Set V) → A.card ≤ 2 := by
    intro A hA
    exact (width_le_iff.mp hw) A (isAntichain_iff.mpr fun u hu v hv huv => hA hu hv huv)
  obtain ⟨c, hc⟩ := exists_chain_coloring_iff.mpr hA
  refine ⟨c, fun i => isChain_iff.mpr fun u hu v hv huv => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
  exact hc i hu hv huv

omit [DecidableEq V] in
/-- Given a 2-chain partition `c : V → Fin 2` of `G`, the sets `P ∪ Q'` and `Q ∪ P'` are
independent sets partitioning `V ⊕ V`, proving that `widthTwoHatGraph G` is bipartite. -/
theorem widthTwoHatGraph_isBipartite {G : Digraph V} {c : V → Fin 2}
    (hc : ∀ i : Fin 2, IsChain G (Finset.univ.filter fun v => c v = i)) :
    let L : Set (V ⊕ V) := {x | match x with | .inl v => c v = 0 | .inr v => c v = 1}
    let R : Set (V ⊕ V) := {x | match x with | .inl v => c v = 1 | .inr v => c v = 0}
    L ∪ R = Set.univ ∧ Disjoint L R ∧
      (∀ a ∈ L, ∀ b ∈ L, ¬ (widthTwoHatGraph G).Adj a b) ∧
      (∀ a ∈ R, ∀ b ∈ R, ¬ (widthTwoHatGraph G).Adj a b) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext x
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    cases x with
    | inl v | inr v =>
      rcases Fin.eq_zero_or_eq_succ (c v) with h | ⟨j, h⟩
      · simp [h]
      · fin_cases j; simp [h]
  · rw [Set.disjoint_left]
    intro x hL hR
    cases x with
    | inl v | inr v =>
      simp only [Set.mem_ofPred_eq] at hL hR
      omega
  · intro a ha b hb hadj
    cases a with
    | inl u =>
      cases b with
      | inl v =>
        simp only [Set.mem_ofPred_eq] at ha hb
        have hu : u ∈ (Finset.univ.filter fun x => c x = 0 : Finset V) := by simp [ha]
        have hv : v ∈ (Finset.univ.filter fun x => c x = 0 : Finset V) := by simp [hb]
        rcases (isChain_iff.mp (hc 0)) u hu v hv hadj.1 with h | h
        · exact hadj.2.1 h
        · exact hadj.2.2 h
      | inr v =>
        simp only [Set.mem_ofPred_eq] at ha hb
        have heq : u = v := hadj
        subst heq; omega
    | inr u =>
      cases b with
      | inl v =>
        simp only [Set.mem_ofPred_eq] at ha hb
        have heq : u = v := hadj
        subst heq; omega
      | inr v => exact hadj
  · intro a ha b hb hadj
    cases a with
    | inl u =>
      cases b with
      | inl v =>
        simp only [Set.mem_ofPred_eq] at ha hb
        have hu : u ∈ (Finset.univ.filter fun x => c x = 1 : Finset V) := by simp [ha]
        have hv : v ∈ (Finset.univ.filter fun x => c x = 1 : Finset V) := by simp [hb]
        rcases (isChain_iff.mp (hc 1)) u hu v hv hadj.1 with h | h
        · exact hadj.2.1 h
        · exact hadj.2.2 h
      | inr v =>
        simp only [Set.mem_ofPred_eq] at ha hb
        have heq : u = v := hadj
        subst heq; omega
    | inr u =>
      cases b with
      | inl v =>
        simp only [Set.mem_ofPred_eq] at ha hb
        have heq : u = v := hadj
        subst heq; omega
      | inr v => exact hadj

/-- Oriented bipartite representation `E : V × V → Bool` of `widthTwoHatGraph G` relative to a
2-chain coloring `c : V → Fin 2`:
* diagonal `(v, v)` represents edge `{v, v'}` (singleton bundle `{v}`);
* off-diagonal `(u, v)` represents antichain edge `{u, v}` with `c u = 0` and `c v = 1`. -/
noncomputable def widthTwoEdge (G : Digraph V) (c : V → Fin 2) (p : V × V) : Bool := by
  classical
  exact decide (p.1 = p.2 ∨
    (c p.1 = 0 ∧ c p.2 = 1 ∧ ¬ ReflTransGen G.Adj p.1 p.2 ∧ ¬ ReflTransGen G.Adj p.2 p.1))

omit [Fintype V] in
theorem widthTwoEdge_eq_true_iff (G : Digraph V) (c : V → Fin 2) (p : V × V) :
    widthTwoEdge G c p = true ↔
      p.1 = p.2 ∨
        (c p.1 = 0 ∧ c p.2 = 1 ∧ ¬ ReflTransGen G.Adj p.1 p.2 ∧ ¬ ReflTransGen G.Adj p.2 p.1) := by
  classical simp [widthTwoEdge]

/-- Edge weight on `widthTwoEdge`: number of vertices NOT dominated by `{p.1, p.2}`. -/
noncomputable def widthTwoWeight (G : Digraph V) (p : V × V) : ℕ :=
  Fintype.card V - (succClosed G p.1 ∪ succClosed G p.2).card

theorem widthTwoWeight_eq (G : Digraph V) (p : V × V) :
    widthTwoWeight G p = Fintype.card V - (succClosed G p.1 ∪ succClosed G p.2).card := by rfl

theorem widthTwoWeight_eq_dissatisfaction {K : Type*} (G : Digraph V) (π : Allocation V K)
    {i : K} {u v : V} (hassign : π.assign i = {u, v}) :
    dissatisfaction G π i = widthTwoWeight G (u, v) := by
  rw [widthTwoWeight]
  have hsat := satisfaction_add_dissatisfaction G π i
  have hsat_eq : satisfaction G π i = (succClosed G u ∪ succClosed G v).card := by
    rw [satisfaction_eq_card_biUnion_succClosed, hassign]
    simp
  dsimp only
  omega

private theorem exists_perfectMatching_diag {α : Type*} [Fintype α] [DecidableEq α]
    (E : α × α → Bool) (hdiag : ∀ a : α, E (a, a) = true) :
    ∃ M₀ : Finset (α × α), IsPerfectMatching E M₀ := by
  refine ⟨Finset.univ.image fun v => (v, v), ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_image.mp he with ⟨v, -, rfl⟩
    exact hdiag v
  · intro u v₁ v₂ h1 h2
    rcases Finset.mem_image.mp h1 with ⟨a, -, ha⟩
    rcases Finset.mem_image.mp h2 with ⟨b, -, hb⟩
    have h1' : u = a ∧ v₁ = a := by simpa [Prod.ext_iff] using ha.symm
    have h2' : u = b ∧ v₂ = b := by simpa [Prod.ext_iff] using hb.symm
    rw [h1'.2, h2'.2, ← h1'.1, h2'.1]
  · intro u₁ u₂ v h1 h2
    rcases Finset.mem_image.mp h1 with ⟨a, -, ha⟩
    rcases Finset.mem_image.mp h2 with ⟨b, -, hb⟩
    have h1' : u₁ = a ∧ v = a := by simpa [Prod.ext_iff] using ha.symm
    have h2' : u₂ = b ∧ v = b := by simpa [Prod.ext_iff] using hb.symm
    rw [h1'.1, h2'.1, ← h1'.2, h2'.2]
  · ext u; simp [matchedLeft]
  · ext v; simp [matchedRight]

/-- The diagonal `{(v, v) | v ∈ V}` is always a perfect matching of `widthTwoEdge G c`. -/
theorem widthTwoEdge_exists_perfectMatching (G : Digraph V) (c : V → Fin 2) :
    ∃ M₀ : Finset (V × V), IsPerfectMatching (widthTwoEdge G c) M₀ :=
  exists_perfectMatching_diag _ fun v => (widthTwoEdge_eq_true_iff G c (v, v)).mpr (Or.inl rfl)

/-- Convert a `k`-matching `M` of `widthTwoEdge G c` (indexed by `e : K ≃ M`) into an allocation
assigning `{p.1, p.2}` to agent `i` when `e i = p`. -/
def allocationOfWidthTwoMatching {K : Type*} (G : Digraph V) (c : V → Fin 2)
    {M : Finset (V × V)} (hM : IsMatching (widthTwoEdge G c) M) (e : K ≃ M) :
    Allocation V K where
  assign i := {(e i).1.1, (e i).1.2}
  disjoint := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    have hne : (e i).1 ≠ (e j).1 := fun h => hij (e.injective (Subtype.ext h))
    have hiE := (widthTwoEdge_eq_true_iff G c (e i).1).mp (hM.1 _ (e i).2)
    have hjE := (widthTwoEdge_eq_true_iff G c (e j).1).mp (hM.1 _ (e j).2)
    have hcoord0 : ∀ p ∈ M, c x = 0 → x ∈ ({p.1, p.2} : Finset V) → x = p.1 := by
      intro p hp hx0 hxp
      rcases Finset.mem_insert.mp hxp with rfl | h2
      · rfl
      · have hxp2 : x = p.2 := Finset.mem_singleton.mp h2
        rcases (widthTwoEdge_eq_true_iff G c p).mp (hM.1 p hp) with hp12 | ⟨-, hc2, -⟩
        · exact hxp2.trans hp12.symm
        · rw [← hxp2, hx0] at hc2; exact absurd hc2 (by decide)
    have hcoord1 : ∀ p ∈ M, c x = 1 → x ∈ ({p.1, p.2} : Finset V) → x = p.2 := by
      intro p hp hx1 hxp
      rcases Finset.mem_insert.mp hxp with rfl | h2
      · rcases (widthTwoEdge_eq_true_iff G c p).mp (hM.1 p hp) with hp12 | ⟨hc1, -⟩
        · exact hp12
        · rw [hx1] at hc1; exact absurd hc1 (by decide)
      · exact Finset.mem_singleton.mp h2
    rcases Fin.eq_zero_or_eq_succ (c x) with hcx | ⟨j, hcx⟩
    · have h1 := hcoord0 (e i).1 (e i).2 hcx hxi
      have h2 := hcoord0 (e j).1 (e j).2 hcx hxj
      have heq1 : (e i).1.1 = (e j).1.1 := h1.symm.trans h2
      have heq2 : (e i).1.2 = (e j).1.2 :=
        hM.2.1 (e i).1.1 (e i).1.2 (e j).1.2 (e i).2 (heq1 ▸ (e j).2)
      exact hne (Prod.ext heq1 heq2)
    · fin_cases j
      have hcx1 : c x = 1 := hcx
      have h1 := hcoord1 (e i).1 (e i).2 hcx1 hxi
      have h2 := hcoord1 (e j).1 (e j).2 hcx1 hxj
      have heq2 : (e i).1.2 = (e j).1.2 := h1.symm.trans h2
      have heq1 : (e i).1.1 = (e j).1.1 :=
        hM.2.2 (e i).1.1 (e j).1.1 (e i).1.2 (e i).2 (heq2 ▸ (e j).2)
      exact hne (Prod.ext heq1 heq2)

theorem totalDissatisfaction_allocationOfWidthTwoMatching {K : Type*} [Fintype K]
    (G : Digraph V) (c : V → Fin 2) {M : Finset (V × V)}
    (hM : IsMatching (widthTwoEdge G c) M) (e : K ≃ M) :
    totalDissatisfaction G (allocationOfWidthTwoMatching G c hM e) =
      matchingCost (widthTwoWeight G) M := by
  rw [totalDissatisfaction_eq_sum, matchingCost]
  have h1 : ∑ i : K, dissatisfaction G (allocationOfWidthTwoMatching G c hM e) i =
      ∑ i : K, widthTwoWeight G (e i).1 :=
    Finset.sum_congr rfl fun i _ => widthTwoWeight_eq_dissatisfaction G _ rfl
  rw [h1]
  rw [Equiv.sum_comp e (fun x : M => widthTwoWeight G x.1)]
  exact Finset.sum_coe_sort M (widthTwoWeight G)

/-- Forward map from an allocation of nonempty antichains (in a width-`≤ 2` DAG with 2-chain
partition `c`) to a `|K|`-matching of `widthTwoEdge G c` with identical total cost. -/
theorem exists_kMatching_of_nonempty_antichains {K : Type*} [Fintype K] {G : Digraph V}
    {c : V → Fin 2}
    (hc : ∀ i : Fin 2, IsChain G (Finset.univ.filter fun v => c v = i))
    (hw : width G ≤ 2) (π : Allocation V K)
    (hanti : ∀ i : K, IsAntichain G (π.assign i))
    (hne : ∀ i : K, (π.assign i).Nonempty) :
    ∃ M : Finset (V × V), IsKMatching (widthTwoEdge G c) (Fintype.card K) M ∧
      matchingCost (widthTwoWeight G) M = totalDissatisfaction G π := by
  classical
  have hedge : ∀ i : K, ∃ p : V × V, widthTwoEdge G c p = true ∧ π.assign i = {p.1, p.2} := by
    intro i
    have hle2 : (π.assign i).card ≤ 2 := (width_le_iff.mp hw) _ (hanti i)
    have hpos : 1 ≤ (π.assign i).card := Finset.card_pos.mpr (hne i)
    have hcases : (π.assign i).card = 1 ∨ (π.assign i).card = 2 := by omega
    rcases hcases with h1 | h2
    · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h1
      refine ⟨(v, v), (widthTwoEdge_eq_true_iff G c (v, v)).mpr (Or.inl rfl), ?_⟩
      simp [hv]
    · obtain ⟨x, y, hxy, hpair⟩ := Finset.card_eq_two.mp h2
      have hx : x ∈ π.assign i := by simp [hpair]
      have hy : y ∈ π.assign i := by simp [hpair]
      have hnxy : ¬ ReflTransGen G.Adj x y := (isAntichain_iff.mp (hanti i)) x hx y hy hxy
      have hnyx : ¬ ReflTransGen G.Adj y x := (isAntichain_iff.mp (hanti i)) y hy x hx hxy.symm
      have hcne : c x ≠ c y := by
        intro heq
        have hxf : x ∈ Finset.univ.filter fun v => c v = c x := by simp
        have hyf : y ∈ Finset.univ.filter fun v => c v = c x := by simp [heq]
        rcases (isChain_iff.mp (hc (c x))) x hxf y hyf hxy with h | h
        · exact hnxy h
        · exact hnyx h
      rcases Fin.eq_zero_or_eq_succ (c x) with hcx | ⟨jx, hcx⟩
      · rcases Fin.eq_zero_or_eq_succ (c y) with hcy | ⟨jy, hcy⟩
        · exact absurd (hcx.trans hcy.symm) hcne
        · fin_cases jy
          exact ⟨(x, y), (widthTwoEdge_eq_true_iff G c (x, y)).mpr
            (Or.inr ⟨hcx, hcy, hnxy, hnyx⟩), hpair⟩
      · fin_cases jx
        rcases Fin.eq_zero_or_eq_succ (c y) with hcy | ⟨jy, hcy⟩
        · refine ⟨(y, x), (widthTwoEdge_eq_true_iff G c (y, x)).mpr
            (Or.inr ⟨hcy, hcx, hnyx, hnxy⟩), ?_⟩
          rw [hpair, Finset.pair_comm]
        · fin_cases jy
          exact absurd (hcx.trans hcy.symm) hcne
  choose f hfE hfass using hedge
  have hfinj : Function.Injective f := by
    intro i j hij
    by_contra hne_ij
    have hdisj := π.disjoint hne_ij
    have hx : (f i).1 ∈ π.assign i := by rw [hfass i]; simp
    have hxj : (f i).1 ∈ π.assign j := by rw [hfass j, ← hij]; simp
    exact Finset.disjoint_left.mp hdisj hx hxj
  let M : Finset (V × V) := Finset.univ.image f
  refine ⟨M, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨i, -, rfl⟩
    exact hfE i
  · intro u v₁ v₂ h1 h2
    rcases Finset.mem_image.mp h1 with ⟨i, -, hi⟩
    rcases Finset.mem_image.mp h2 with ⟨j, -, hj⟩
    have hij : i = j := by
      by_contra hne_ij
      have hu1 : u ∈ π.assign i := by rw [hfass i, hi]; simp
      have hu2 : u ∈ π.assign j := by rw [hfass j, hj]; simp
      exact Finset.disjoint_left.mp (π.disjoint hne_ij) hu1 hu2
    subst hij
    exact (Prod.mk.inj (hi.symm.trans hj)).2
  · intro u₁ u₂ v h1 h2
    rcases Finset.mem_image.mp h1 with ⟨i, -, hi⟩
    rcases Finset.mem_image.mp h2 with ⟨j, -, hj⟩
    have hij : i = j := by
      by_contra hne_ij
      have hv1 : v ∈ π.assign i := by rw [hfass i, hi]; simp
      have hv2 : v ∈ π.assign j := by rw [hfass j, hj]; simp
      exact Finset.disjoint_left.mp (π.disjoint hne_ij) hv1 hv2
    subst hij
    exact (Prod.mk.inj (hi.symm.trans hj)).1
  · rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ]
  · rw [matchingCost, Finset.sum_image (fun a _ b _ h => hfinj h), totalDissatisfaction_eq_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (widthTwoWeight_eq_dissatisfaction G π (hfass i)).symm

/-- Constructive 2-chain partition on `V` via Fulkerson/Hopcroft–Karp (`minChainCover`),
compressing the `≤ 2` distinct chain labels into `Fin 2`. -/
noncomputable def widthTwoChainColoring (G : Digraph V) (hG : IsDAG G) : V → Fin 2 := by
  classical
  let _ : PartialOrder V := hG.toPartialOrder
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let out := minChainCover e
  exact fun v =>
    if out.label e v = out.label e (e ⟨0, Fin.pos (e.symm v)⟩) then 0 else 1

omit [DecidableEq V] in
theorem widthTwoChainColoring_isChain {G : Digraph V} (hG : IsDAG G) (hw : width G ≤ 2) :
    ∀ i : Fin 2, IsChain G (Finset.univ.filter fun v => widthTwoChainColoring G hG v = i) := by
  classical
  let _ : PartialOrder V := hG.toPartialOrder
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let out := minChainCover e
  have hcorr := minChainCover_correct e
  have hnum_le : out.numChains ≤ 2 := by
    have hcard_ac : out.antichain.card ≤ 2 := by
      let A : Finset V := out.antichain.image e
      have hA_anti : IsAntichain G A := by
        rw [isAntichain_iff]
        intro u hu v hv huv
        rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
        rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
        exact hcorr.2.1 (Set.mem_image_of_mem e hi) (Set.mem_image_of_mem e hj) huv
      have hcardA : A.card = out.antichain.card :=
        Finset.card_image_of_injective _ e.injective
      rw [← hcardA]
      exact (width_le_iff.mp hw) A hA_anti
    have h1 : out.numChains = out.antichain.card := hcorr.2.2.1
    omega
  intro i
  rw [isChain_iff]
  intro u hu v hv huv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
  let c0 : Fin (Fintype.card V) := out.label e (e ⟨0, hpos⟩)
  have hdef : ∀ x : V, widthTwoChainColoring G hG x = if out.label e x = c0 then 0 else 1 := by
    intro x
    simp only [widthTwoChainColoring, out, e, c0]
  rw [hdef u] at hu
  rw [hdef v] at hv
  have hlab_eq : out.label e u = out.label e v := by
    fin_cases i
    · split_ifs at hu with h1
      · split_ifs at hv with h2
        · exact h1.trans h2.symm
        · exact absurd hv (by decide)
      · exact absurd hu (by decide)
    · split_ifs at hu with h1
      · exact absurd hu (by decide)
      · split_ifs at hv with h2
        · exact absurd hv (by decide)
        · -- Both labels are distinct from `c0` in a set of cardinality `≤ 2`, so they coincide!
          let S := Finset.univ.image (vget out.labels)
          have hc0S : c0 ∈ S := Finset.mem_image.mpr ⟨⟨0, hpos⟩, Finset.mem_univ _, by
            simp [c0, ChainCoverOutput.label]⟩
          have huS : out.label e u ∈ S := Finset.mem_image.mpr ⟨e.symm u, Finset.mem_univ _, rfl⟩
          have hvS : out.label e v ∈ S := Finset.mem_image.mpr ⟨e.symm v, Finset.mem_univ _, rfl⟩
          by_contra hne_uv
          have hsub : ({c0, out.label e u, out.label e v} : Finset (Fin (Fintype.card V))) ⊆ S := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          have h3 :
              ({c0, out.label e u, out.label e v} : Finset (Fin (Fintype.card V))).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [hne_uv]
            · simp [Ne.symm h1, Ne.symm h2]
          have hS2 : S.card ≤ 2 := hnum_le
          have := Finset.card_le_card hsub
          omega
  exact hcorr.1 (out.label e u) rfl hlab_eq.symm huv

/-- Constructive optimal allocation for any DAG `G` of width at most `2` and any finite agent set
`K`, combining `minChainCover`, `minWeightKMatching` (`hungarian`), and Lemma `th:kgreatern` for
`k ≥ |V|`. -/
noncomputable def widthTwoOptimalAllocation {K : Type*} [Fintype K] (G : Digraph V)
    (hG : IsDAG G) : Allocation V K := by
  classical
  by_cases hlt : Fintype.card K < Fintype.card V
  · let eV : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
    let c := widthTwoChainColoring G hG
    let Efin : Fin (Fintype.card V) × Fin (Fintype.card V) → Bool :=
      fun p => widthTwoEdge G c (eV p.1, eV p.2)
    let wfin : Fin (Fintype.card V) × Fin (Fintype.card V) → ℕ :=
      fun p => widthTwoWeight G (eV p.1, eV p.2)
    let Mfin := minWeightKMatching Efin wfin (Fintype.card K)
    let M : Finset (V × V) := Mfin.image fun p => (eV p.1, eV p.2)
    by_cases hM : IsKMatching (widthTwoEdge G c) (Fintype.card K) M
    · exact allocationOfWidthTwoMatching G c hM.1
        ((Fintype.equivFin K).trans (M.equivFinOfCardEq hM.2).symm)
    · exact Allocation.empty
  · exact Allocation.ofEmbedding (Function.Embedding.nonempty_of_card_le (not_lt.mp hlt)).some

/-- **Theorem `th:width-two-MINMAX-MINSUM` (exact optimality of `widthTwoOptimalAllocation`)**:
for any DAG `G` of width at most `2` and any finite agent set `K`, `widthTwoOptimalAllocation G hG`
is an optimal allocation minimizing total dissatisfaction. -/
theorem widthTwoOptimalAllocation_isOptimal {K : Type*} [Fintype K] (G : Digraph V)
    (hG : IsDAG G) (hw : width G ≤ 2) :
    IsOptimal G (widthTwoOptimalAllocation (K := K) G hG) := by
  classical
  unfold widthTwoOptimalAllocation
  by_cases hlt : Fintype.card K < Fintype.card V
  · simp only [hlt, ↓reduceDIte]
    let eV : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
    let c := widthTwoChainColoring G hG
    have hc := widthTwoChainColoring_isChain hG hw
    let Efin : Fin (Fintype.card V) × Fin (Fintype.card V) → Bool :=
      fun p => widthTwoEdge G c (eV p.1, eV p.2)
    let wfin : Fin (Fintype.card V) × Fin (Fintype.card V) → ℕ :=
      fun p => widthTwoWeight G (eV p.1, eV p.2)
    let Mfin := minWeightKMatching Efin wfin (Fintype.card K)
    have hPMfin : ∃ M₀, IsPerfectMatching Efin M₀ :=
      exists_perfectMatching_diag Efin fun i =>
        (widthTwoEdge_eq_true_iff G c (eV i, eV i)).mpr (Or.inl rfl)
    have hmin_fin : IsMinWeightKMatching Efin wfin (Fintype.card K) Mfin :=
      isMinWeightKMatching_minWeightKMatching Efin wfin hPMfin hlt.le
    let fE : Fin (Fintype.card V) × Fin (Fintype.card V) ≃ V × V := Equiv.prodCongr eV eV
    let M : Finset (V × V) := Mfin.image fE
    have hM : IsKMatching (widthTwoEdge G c) (Fintype.card K) M := by
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · intro p hp
        rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
        exact hmin_fin.1.1.1 q hq
      · intro u v₁ v₂ h1 h2
        rcases Finset.mem_image.mp h1 with ⟨⟨a₁, b₁⟩, hq1, he1⟩
        rcases Finset.mem_image.mp h2 with ⟨⟨a₂, b₂⟩, hq2, he2⟩
        have ha : a₁ = a₂ := eV.injective ((Prod.mk.inj he1).1.trans (Prod.mk.inj he2).1.symm)
        subst ha
        have hb : b₁ = b₂ := hmin_fin.1.1.2.1 a₁ b₁ b₂ hq1 hq2
        rw [← (Prod.mk.inj he1).2, ← (Prod.mk.inj he2).2, hb]
      · intro u₁ u₂ v h1 h2
        rcases Finset.mem_image.mp h1 with ⟨⟨a₁, b₁⟩, hq1, he1⟩
        rcases Finset.mem_image.mp h2 with ⟨⟨a₂, b₂⟩, hq2, he2⟩
        have hb : b₁ = b₂ := eV.injective ((Prod.mk.inj he1).2.trans (Prod.mk.inj he2).2.symm)
        subst hb
        have ha : a₁ = a₂ := hmin_fin.1.1.2.2 a₁ a₂ b₁ hq1 hq2
        rw [← (Prod.mk.inj he1).1, ← (Prod.mk.inj he2).1, ha]
      · rw [Finset.card_image_of_injective _ fE.injective, hmin_fin.1.2]
    have hM_cost : matchingCost (widthTwoWeight G) M = matchingCost wfin Mfin := by
      rw [matchingCost, matchingCost, Finset.sum_image (fun _ _ _ _ h => fE.injective h)]
      rfl
    have hM' : IsKMatching (widthTwoEdge G c) (Fintype.card K)
        (Mfin.image fun p => (eV p.1, eV p.2)) := hM
    split_ifs with hM_cond
    swap
    · exact absurd hM' hM_cond
    rw [isOptimal_iff]
    obtain ⟨π', hπ'_opt, hπ'_all⟩ :=
      exists_optimal_nonempty_antichains (K := K) G hG hlt
    obtain ⟨M', hM'match, hM'cost⟩ :=
      exists_kMatching_of_nonempty_antichains hc hw π'
        (fun i => (hπ'_all i).2) (fun i => (hπ'_all i).1)
    let M'fin : Finset (Fin (Fintype.card V) × Fin (Fintype.card V)) := M'.image fE.symm
    have hM'fin : IsKMatching Efin (Fintype.card K) M'fin := by
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · intro q hq
        rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
        simpa [Efin, fE] using hM'match.1.1 p hp
      · intro u v₁ v₂ h1 h2
        rcases Finset.mem_image.mp h1 with ⟨⟨a₁, b₁⟩, hp1, he1⟩
        rcases Finset.mem_image.mp h2 with ⟨⟨a₂, b₂⟩, hp2, he2⟩
        have ha : a₁ = a₂ := eV.symm.injective ((Prod.mk.inj he1).1.trans (Prod.mk.inj he2).1.symm)
        subst ha
        have hb : b₁ = b₂ := hM'match.1.2.1 a₁ b₁ b₂ hp1 hp2
        rw [← (Prod.mk.inj he1).2, ← (Prod.mk.inj he2).2, hb]
      · intro u₁ u₂ v h1 h2
        rcases Finset.mem_image.mp h1 with ⟨⟨a₁, b₁⟩, hp1, he1⟩
        rcases Finset.mem_image.mp h2 with ⟨⟨a₂, b₂⟩, hp2, he2⟩
        have hb : b₁ = b₂ := eV.symm.injective ((Prod.mk.inj he1).2.trans (Prod.mk.inj he2).2.symm)
        subst hb
        have ha : a₁ = a₂ := hM'match.1.2.2 a₁ a₂ b₁ hp1 hp2
        rw [← (Prod.mk.inj he1).1, ← (Prod.mk.inj he2).1, ha]
      · rw [Finset.card_image_of_injective _ fE.symm.injective, hM'match.2]
    have hM'fin_cost : matchingCost wfin M'fin = matchingCost (widthTwoWeight G) M' := by
      rw [matchingCost, matchingCost, Finset.sum_image (fun _ _ _ _ h => fE.symm.injective h)]
      refine Finset.sum_congr rfl fun p _ => ?_
      change widthTwoWeight G (eV (eV.symm p.1), eV (eV.symm p.2)) = widthTwoWeight G p
      simp [Equiv.apply_symm_apply]
    intro π
    calc
      totalDissatisfaction G (allocationOfWidthTwoMatching G c hM_cond.1
          ((Fintype.equivFin K).trans (Finset.equivFinOfCardEq hM_cond.2).symm))
          = matchingCost (widthTwoWeight G) M :=
            totalDissatisfaction_allocationOfWidthTwoMatching G c hM_cond.1 _
      _ = matchingCost wfin Mfin := hM_cost
      _ ≤ matchingCost wfin M'fin := hmin_fin.2 M'fin hM'fin
      _ = matchingCost (widthTwoWeight G) M' := hM'fin_cost
      _ = totalDissatisfaction G π' := hM'cost
      _ ≤ totalDissatisfaction G π := (isOptimal_iff.mp hπ'_opt) π
  · simp only [hlt, ↓reduceDIte]
    exact canonical_optimal_of_embedding G _

/-- Optimal dissatisfaction of a width-`≤ 2` DAG with `k < |V|` agents equals the minimum weight
of a `k`-matching in `widthTwoEdge G c`. -/
theorem optDissatisfaction_width_le_two_eq_minWeightKMatching {K : Type*} [Fintype K]
    (G : Digraph V) (hG : IsDAG G) (hw : width G ≤ 2) (hlt : Fintype.card K < Fintype.card V) :
    let eV : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
    let c := widthTwoChainColoring G hG
    let Efin : Fin (Fintype.card V) × Fin (Fintype.card V) → Bool :=
      fun p => widthTwoEdge G c (eV p.1, eV p.2)
    let wfin : Fin (Fintype.card V) × Fin (Fintype.card V) → ℕ :=
      fun p => widthTwoWeight G (eV p.1, eV p.2)
    optDissatisfaction K G = matchingCost wfin (minWeightKMatching Efin wfin (Fintype.card K)) := by
  classical
  dsimp only
  have hopt := widthTwoOptimalAllocation_isOptimal (K := K) G hG hw
  rw [← hopt.totalDissatisfaction_eq]
  unfold widthTwoOptimalAllocation
  simp only [hlt, ↓reduceDIte]
  let eV : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let c := widthTwoChainColoring G hG
  let Efin : Fin (Fintype.card V) × Fin (Fintype.card V) → Bool :=
    fun p => widthTwoEdge G c (eV p.1, eV p.2)
  let wfin : Fin (Fintype.card V) × Fin (Fintype.card V) → ℕ :=
    fun p => widthTwoWeight G (eV p.1, eV p.2)
  let Mfin := minWeightKMatching Efin wfin (Fintype.card K)
  have hPMfin : ∃ M₀, IsPerfectMatching Efin M₀ :=
    exists_perfectMatching_diag Efin fun i =>
      (widthTwoEdge_eq_true_iff G c (eV i, eV i)).mpr (Or.inl rfl)
  have hmin_fin := isMinWeightKMatching_minWeightKMatching Efin wfin hPMfin hlt.le
  let fE : Fin (Fintype.card V) × Fin (Fintype.card V) ≃ V × V := Equiv.prodCongr eV eV
  let M : Finset (V × V) := Mfin.image fE
  have hM : IsKMatching (widthTwoEdge G c) (Fintype.card K) M := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro p hp
      rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
      exact hmin_fin.1.1.1 q hq
    · intro u v₁ v₂ h1 h2
      rcases Finset.mem_image.mp h1 with ⟨⟨a₁, b₁⟩, hq1, he1⟩
      rcases Finset.mem_image.mp h2 with ⟨⟨a₂, b₂⟩, hq2, he2⟩
      have ha : a₁ = a₂ := eV.injective ((Prod.mk.inj he1).1.trans (Prod.mk.inj he2).1.symm)
      subst ha
      have hb : b₁ = b₂ := hmin_fin.1.1.2.1 a₁ b₁ b₂ hq1 hq2
      rw [← (Prod.mk.inj he1).2, ← (Prod.mk.inj he2).2, hb]
    · intro u₁ u₂ v h1 h2
      rcases Finset.mem_image.mp h1 with ⟨⟨a₁, b₁⟩, hq1, he1⟩
      rcases Finset.mem_image.mp h2 with ⟨⟨a₂, b₂⟩, hq2, he2⟩
      have hb : b₁ = b₂ := eV.injective ((Prod.mk.inj he1).2.trans (Prod.mk.inj he2).2.symm)
      subst hb
      have ha : a₁ = a₂ := hmin_fin.1.1.2.2 a₁ a₂ b₁ hq1 hq2
      rw [← (Prod.mk.inj he1).1, ← (Prod.mk.inj he2).1, ha]
    · rw [Finset.card_image_of_injective _ fE.injective, hmin_fin.1.2]
  have hM' : IsKMatching (widthTwoEdge G c) (Fintype.card K)
      (Mfin.image fun p => (eV p.1, eV p.2)) := hM
  split_ifs with hM_cond
  swap
  · exact absurd hM' hM_cond
  rw [totalDissatisfaction_allocationOfWidthTwoMatching, matchingCost, matchingCost]
  rw [Finset.sum_image (g := fun p : Fin (Fintype.card V) × Fin (Fintype.card V) =>
    (eV p.1, eV p.2)) (fun _ _ _ _ h => fE.injective h)]

end WidthTwo

/-! ### Non-degenerate width-2 witness -/

/-- A 4-vertex DAG consisting of two parallel 2-vertex chains `0 → 2`, `1 → 3` with a cross arc
`0 → 3` (width `2`, neither a chain nor a polytree). -/
def widthTwoWitnessGraph : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 0 ∧ v = 3)

theorem widthTwoWitnessGraph_isDAG : IsDAG widthTwoWitnessGraph := by
  rw [isDAG_iff]
  intro v hv
  have hlt : ∀ a b : Fin 4, TransGen widthTwoWitnessGraph.Adj a b → a.val < b.val := by
    intro a b h
    induction h with
    | single e => rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    | tail _ e ih => rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  exact Nat.lt_irrefl v.val (hlt v v hv)

theorem widthTwoWitnessGraph_width_and_optimal :
    width widthTwoWitnessGraph = 2 ∧
      IsOptimal widthTwoWitnessGraph
        (widthTwoOptimalAllocation (K := Fin 2) widthTwoWitnessGraph
          widthTwoWitnessGraph_isDAG) := by
  have hdag := widthTwoWitnessGraph_isDAG
  have hw_le : width widthTwoWitnessGraph ≤ 2 := by
    rw [width_le_iff]
    intro S hS
    have hc : ∀ i : Fin 2, _root_.IsChain (@LE.le (Fin 4) hdag.toPartialOrder.toLE)
        ((fun v : Fin 4 => if v = 0 ∨ v = 2 then (0 : Fin 2) else 1) ⁻¹' {i}) := by
      intro i a ha b hb hab
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at ha hb
      change ReflTransGen widthTwoWitnessGraph.Adj a b ∨
        ReflTransGen widthTwoWitnessGraph.Adj b a
      have h02 : ReflTransGen widthTwoWitnessGraph.Adj 0 2 :=
        ReflTransGen.single (Or.inl ⟨rfl, rfl⟩)
      have h13 : ReflTransGen widthTwoWitnessGraph.Adj 1 3 :=
        ReflTransGen.single (Or.inr (Or.inl ⟨rfl, rfl⟩))
      fin_cases i <;> fin_cases a <;> fin_cases b <;>
        first
        | exact Or.inl h02 | exact Or.inr h02 | exact Or.inl h13 | exact Or.inr h13
        | exact absurd ha (by decide) | exact absurd hb (by decide) | exact absurd hab (by decide)
    have hS' : _root_.IsAntichain (@LE.le (Fin 4) hdag.toPartialOrder.toLE) (S : Set (Fin 4)) :=
      fun u hu v hv huv => (isAntichain_iff.mp hS) u hu v hv huv
    exact (@exists_chain_coloring_iff (Fin 4) hdag.toPartialOrder _ 2).mp ⟨_, hc⟩ S hS'
  have hw_ge : 2 ≤ width widthTwoWitnessGraph := by
    have hanti : IsAntichain widthTwoWitnessGraph ({0, 1} : Finset (Fin 4)) := by
      rw [isAntichain_iff]
      intro u hu v hv huv hreach
      have hsrc : ∀ a b : Fin 4, ReflTransGen widthTwoWitnessGraph.Adj a b →
          b = 0 ∨ b = 1 → a = b := by
        intro a b h hb
        rcases reflTransGen_iff_eq_or_transGen.mp h with rfl | ht
        · rfl
        · cases ht with
          | single e => rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hb
          | tail _ e => rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      exact huv (hsrc u v hreach hv)
    simpa using card_le_width_of_isAntichain hanti
  exact ⟨le_antisymm hw_le hw_ge, widthTwoOptimalAllocation_isOptimal _ hdag hw_le⟩

end Papers.arxiv_2402_00921
