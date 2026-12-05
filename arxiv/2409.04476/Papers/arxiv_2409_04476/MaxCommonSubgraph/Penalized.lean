module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Fuidio, Eduardo Canale, Rafael
   Sotelo, "QUBO formulation for the Snake-in-the-box and Coil-in-the-box problems",
   arXiv:2409.04476, https://arxiv.org/abs/2409.04476v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_04476.MaxCommonSubgraph.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Induced Subgraph QUBO Correctness and Penalized MCIS Minimizer Theorems

Formalization in Lean 4 under standard Lean axioms of the zero-penalty characterizations and
penalized-MCIS minimizer theorems from Fuidio, Canale, and Sotelo, *"QUBO formulation for the
Snake-in-the-box and Coil-in-the-box problems"*, `arXiv:2409.04476v1`.

## Main declarations

- **Zero-penalty characterizations**:
  `haMcis_eq_zero_and_hbTerm_eq_zero_iff`, `hoTerm_eq_neg_card_domFinset`,
  `quboInduced_eq_zero_iff`, `exists_quboInduced_eq_zero_iff_nonempty_embedding`,
  `isoInd_penalties_eq`.
- **Unified penalized-MCIS structural minimizer theorems**:
  `penalized_mcis_lipschitz_minimizer`, `penalized_mcis_nonneg_minimizer`.

## Source correspondence

- Section III-A:
  `quboInduced_eq_zero_iff`, `exists_quboInduced_eq_zero_iff_nonempty_embedding`.
- Section III-B:
  `haMcis_eq_zero_and_hbTerm_eq_zero_iff`, `hoTerm_eq_neg_card_domFinset`, `isoInd_penalties_eq`,
  `penalized_mcis_lipschitz_minimizer`, `penalized_mcis_nonneg_minimizer`.
-/

public section

namespace Papers.arxiv_2409_04476

open PaperLib

section BinaryHelpers

variable {V₁ V₂ : Type*}

private lemma isBinaryMatrix_nonneg {x : V₁ → V₂ → ℝ}
    (hx : UnitCommitment.IsBinaryMatrix (Matrix.of x)) (u : V₁) (i : V₂) : 0 ≤ x u i :=
  (hx.isUnitBoxMatrix u i).1

private lemma isBinaryVec_row {x : V₁ → V₂ → ℝ}
    (hx : UnitCommitment.IsBinaryMatrix (Matrix.of x)) (u : V₁) :
    UnitCommitment.IsBinaryVec (x u) :=
  (UnitCommitment.isBinaryVec_iff (x u)).mpr ((UnitCommitment.isBinaryMatrix_iff _).mp hx u)

private lemma isBinaryVec_col {x : V₁ → V₂ → ℝ}
    (hx : UnitCommitment.IsBinaryMatrix (Matrix.of x)) (i : V₂) :
    UnitCommitment.IsBinaryVec (fun u ↦ x u i) :=
  (UnitCommitment.isBinaryVec_iff _).mpr fun u ↦ (UnitCommitment.isBinaryMatrix_iff _).mp hx u i

private lemma isBinaryVec_update_const {ι : Type*} [DecidableEq ι] {v : ι → ℝ}
    (hv : UnitCommitment.IsBinaryVec v) (a : ι) {c : ℝ} (hc : c = 0 ∨ c = 1) :
    UnitCommitment.IsBinaryVec (Function.update v a c) :=
  (UnitCommitment.isBinaryVec_iff _).mpr fun b ↦ by
    by_cases hba : b = a
    · subst hba; simpa using hc
    · simpa [Function.update_of_ne hba] using (UnitCommitment.isBinaryVec_iff v).mp hv b

private lemma isBinaryMatrix_update_zero [DecidableEq V₁] [DecidableEq V₂]
    {x : V₁ → V₂ → ℝ} (hx : UnitCommitment.IsBinaryMatrix (Matrix.of x)) (u : V₁) (i : V₂) :
    UnitCommitment.IsBinaryMatrix
      (Matrix.of (Function.update x u (Function.update (x u) i 0))) :=
  (UnitCommitment.isBinaryMatrix_iff _).mpr fun w k ↦ by
    rw [Matrix.of_apply]
    by_cases hwu : w = u
    · subst hwu
      by_cases hki : k = i
      · subst hki; simp
      · simpa [Function.update_self, Function.update_of_ne hki] using
          (UnitCommitment.isBinaryMatrix_iff _).mp hx w k
    · simpa [Function.update_of_ne hwu] using (UnitCommitment.isBinaryMatrix_iff _).mp hx w k

private lemma update_entry_self [DecidableEq V₁] [DecidableEq V₂]
    (x : V₁ → V₂ → ℝ) (u : V₁) (i : V₂) :
    Function.update x u (Function.update (x u) i 0) u i = 0 := by simp

private lemma update_entry_ne [DecidableEq V₁] [DecidableEq V₂]
    (x : V₁ → V₂ → ℝ) (u : V₁) (i : V₂) (w : V₁) (k : V₂) (h : w ≠ u ∨ k ≠ i) :
    Function.update x u (Function.update (x u) i 0) w k = x w k := by
  rcases h with hwu | hki
  · simp [hwu]
  · by_cases hw : w = u
    · subst hw; simp [hki]
    · simp [hw]

private lemma update_entry_le [DecidableEq V₁] [DecidableEq V₂]
    {x : V₁ → V₂ → ℝ} (hx : ∀ w k, 0 ≤ x w k) (u : V₁) (i : V₂) (w : V₁) (k : V₂) :
    Function.update x u (Function.update (x u) i 0) w k ≤ x w k := by
  by_cases h : w = u ∧ k = i
  · rcases h with ⟨rfl, rfl⟩; simp [hx w k]
  · rw [update_entry_ne x u i w k (not_and_or.mp h)]

end BinaryHelpers

section HoTerm

variable {V₁ V₂ : Type*} [Fintype V₁]

/-- When `p` indicates `domFinset x`, `hoTerm p = -(domFinset x).card`. -/
theorem hoTerm_eq_neg_card_domFinset {x : V₁ → V₂ → ℝ} {p : V₁ → ℝ}
    (hp : ∀ u, p u = @ite ℝ (u ∈ domFinset x) (Classical.propDecidable _) 1 0) :
    hoTerm p = -((domFinset x).card : ℝ) := by
  classical
  rw [hoTerm_def]
  have hsum : ∑ u : V₁, p u = ((domFinset x).card : ℝ) := by
    calc
      ∑ u : V₁, p u = ∑ u : V₁, if u ∈ domFinset x then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun u _ ↦ by rw [hp u]; split_ifs <;> rfl
      _ = ((domFinset x).card : ℝ) := by
        simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hsum]

end HoTerm

section PenalizedMcisStructure

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]

private lemma sum_binary_eq_zero_iff {ι : Type*} [Fintype ι] {v : ι → ℝ}
    (hv : UnitCommitment.IsBinaryVec v) :
    ∑ a : ι, v a = 0 ↔ ∀ a, v a = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦ hv.nonneg a)]
  simp

private lemma sum_binary_eq_one_iff {ι : Type*} [Fintype ι] {v : ι → ℝ}
    (hv : UnitCommitment.IsBinaryVec v) :
    ∑ a : ι, v a = 1 ↔ ∃! a, v a = 1 := by
  classical
  constructor
  · intro hsum
    have hne : ∃ a, v a = 1 := by
      by_contra hnone
      push Not at hnone
      have h0 : ∀ a, v a = 0 := fun a ↦
        ((UnitCommitment.isBinaryVec_iff v).mp hv a).resolve_right (hnone a)
      have : ∑ a : ι, v a = 0 := Finset.sum_eq_zero fun a _ ↦ h0 a
      linarith
    obtain ⟨a, ha⟩ := hne
    refine ⟨a, ha, fun b hb ↦ ?_⟩
    by_contra hba
    have hge : v b + v a ≤ ∑ c : ι, v c := by
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg
        (f := v) (s := ({b, a} : Finset ι)) (t := Finset.univ)
        (Finset.subset_univ _) (fun c _ _ ↦ hv.nonneg c)
      simpa [Finset.sum_pair hba] using hsub
    linarith
  · rintro ⟨a, ha, huniq⟩
    rw [← Finset.add_sum_erase Finset.univ v (Finset.mem_univ a), ha]
    have hrest : ∑ b ∈ Finset.univ.erase a, v b = 0 := Finset.sum_eq_zero fun b hb ↦ by
      have hne : b ≠ a := (Finset.mem_erase.mp hb).1
      exact ((UnitCommitment.isBinaryVec_iff v).mp hv b).resolve_right fun hb1 ↦
        hne (huniq b hb1)
    linarith

private lemma sum4_ite_nonneg (P : V₁ → V₁ → V₂ → V₂ → Prop) {x : V₁ → V₂ → ℝ}
    (hx : ∀ u i, 0 ≤ x u i) :
    0 ≤ ∑ u : V₁, ∑ v : V₁, ∑ i : V₂, ∑ j : V₂,
      @ite ℝ (P u v i j) (Classical.propDecidable _) (x u i * x v j) 0 := by
  refine Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  split_ifs
  · exact mul_nonneg (hx u i) (hx v j)
  · exact le_rfl

private lemma sum4_ite_eq_zero_iff (P : V₁ → V₁ → V₂ → V₂ → Prop) {x : V₁ → V₂ → ℝ}
    (hx : ∀ u i, 0 ≤ x u i) :
    (∑ u : V₁, ∑ v : V₁, ∑ i : V₂, ∑ j : V₂,
      @ite ℝ (P u v i j) (Classical.propDecidable _) (x u i * x v j) 0) = 0 ↔
      ∀ u v i j, P u v i j → x u i * x v j = 0 := by
  let f : V₁ × V₁ × V₂ × V₂ → ℝ := fun q ↦
    @ite ℝ (P q.1 q.2.1 q.2.2.1 q.2.2.2) (Classical.propDecidable _)
      (x q.1 q.2.2.1 * x q.2.1 q.2.2.2) 0
  have hf_nonneg : ∀ q : V₁ × V₁ × V₂ × V₂, 0 ≤ f q := fun q ↦ by
    dsimp only [f]
    split_ifs
    · exact mul_nonneg (hx q.1 q.2.2.1) (hx q.2.1 q.2.2.2)
    · exact le_rfl
  have hsum : (∑ u : V₁, ∑ v : V₁, ∑ i : V₂, ∑ j : V₂,
      @ite ℝ (P u v i j) (Classical.propDecidable _) (x u i * x v j) 0) =
      ∑ q : V₁ × V₁ × V₂ × V₂, f q := by
    simp only [f, Fintype.sum_prod_type]
  rw [hsum, Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ hf_nonneg q]
  simp only [Finset.mem_univ, forall_true_left]
  constructor
  · intro h u v i j hP
    have hq := h (u, v, i, j)
    dsimp only [f] at hq
    split_ifs at hq
    exact hq
  · intro h ⟨u, v, i, j⟩
    dsimp only [f]
    split_ifs with hP
    · exact h u v i j hP
    · rfl

private lemma hbTerm_eq_zero_iff_adj_iff (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    {x : V₁ → V₂ → ℝ} (hx : UnitCommitment.IsBinaryMatrix (Matrix.of x))
    (hfun : ∀ u i j, x u i = 1 → x u j = 1 → i = j)
    (hinj : ∀ u v i, x u i = 1 → x v i = 1 → u = v) :
    hbTerm G₁ G₂ x = 0 ↔
      ∀ u v i j, x u i = 1 → x v j = 1 → (G₁.Adj u v ↔ G₂.Adj i j) := by
  have h2iff : hbTerm G₁ G₂ x = 0 ↔ 2 * hbTerm G₁ G₂ x = 0 :=
    ⟨fun h ↦ by simp [h], fun h ↦ by linarith⟩
  rw [h2iff, hbTerm_mul_two_eq_ordered_sum, hbOrderedTerm_def,
    add_eq_zero_iff_of_nonneg (sum4_ite_nonneg _ (isBinaryMatrix_nonneg hx))
      (sum4_ite_nonneg _ (isBinaryMatrix_nonneg hx)),
    sum4_ite_eq_zero_iff _ (isBinaryMatrix_nonneg hx),
    sum4_ite_eq_zero_iff _ (isBinaryMatrix_nonneg hx)]
  constructor
  · rintro ⟨hA, hB⟩ u v i j hui hvj
    rcases eq_or_ne u v with rfl | huv
    · obtain rfl := hfun u i j hui hvj
      simp
    · have hij : i ≠ j := fun heq ↦ huv (hinj u v i hui (heq ▸ hvj))
      constructor
      · intro hadj
        by_contra hnot
        have hterm := hA u v i j ⟨hadj, hij, hnot⟩
        linarith [show x u i * x v j = 1 by simp [hui, hvj]]
      · intro hadj
        by_contra hnot
        have hterm := hB u v i j ⟨⟨huv, hnot⟩, hadj⟩
        linarith [show x u i * x v j = 1 by simp [hui, hvj]]
  · intro hadj
    constructor
    · intro u v i j ⟨h1, h2⟩
      rcases (UnitCommitment.isBinaryMatrix_iff (Matrix.of x)).mp hx u i with h0 | h1'
      · rw [Matrix.of_apply] at h0; simp [h0]
      · rcases (UnitCommitment.isBinaryMatrix_iff (Matrix.of x)).mp hx v j with h0' | h1''
        · rw [Matrix.of_apply] at h0'; simp [h0']
        · rw [Matrix.of_apply] at h1' h1''
          exact absurd ((hadj u v i j h1' h1'').mp h1) h2.2
    · intro u v i j ⟨h1, h2⟩
      rcases (UnitCommitment.isBinaryMatrix_iff (Matrix.of x)).mp hx u i with h0 | h1'
      · rw [Matrix.of_apply] at h0; simp [h0]
      · rcases (UnitCommitment.isBinaryMatrix_iff (Matrix.of x)).mp hx v j with h0' | h1''
        · rw [Matrix.of_apply] at h0'; simp [h0']
        · rw [Matrix.of_apply] at h1' h1''
          exact absurd ((hadj u v i j h1' h1'').mpr h2) h1.2

private lemma eq_ite_exists_eq_one_of_sum_eq {κ : Type*} [Fintype κ] {v : κ → ℝ}
    (hv : UnitCommitment.IsBinaryVec v) {a : ℝ} (ha : a = 0 ∨ a = 1)
    (hsum : ∑ j : κ, v j = a) :
    a = @ite ℝ (∃ j, v j = 1) (Classical.propDecidable _) 1 0 := by
  split_ifs with h
  · obtain ⟨j, hj⟩ := h
    rcases ha with rfl | rfl
    · exact absurd (hj ▸ (sum_binary_eq_zero_iff hv).mp hsum j) one_ne_zero
    · rfl
  · have hzero : ∀ j, v j = 0 := fun j ↦
      ((UnitCommitment.isBinaryVec_iff v).mp hv j).resolve_right fun h1 ↦ h ⟨j, h1⟩
    rw [← hsum, Finset.sum_eq_zero fun j _ ↦ hzero j]

/-- Characterization of simultaneous vanishing `haMcis x p s = 0 ∧ hbTerm G₁ G₂ x = 0` on binary
`(x, p, s)`: holds iff `IsInducedPartialIso G₁ G₂ x`, `p` indicates `domFinset x`, and `s`
indicates `ranFinset x`. -/
theorem haMcis_eq_zero_and_hbTerm_eq_zero_iff (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    {x : V₁ → V₂ → ℝ} {p : V₁ → ℝ} {s : V₂ → ℝ}
    (hx : UnitCommitment.IsBinaryMatrix (Matrix.of x)) (hp : UnitCommitment.IsBinaryVec p)
    (hs : UnitCommitment.IsBinaryVec s) :
    (haMcis x p s = 0 ∧ hbTerm G₁ G₂ x = 0) ↔
      IsInducedPartialIso G₁ G₂ x ∧
        (∀ u, p u = @ite ℝ (u ∈ domFinset x) (Classical.propDecidable _) 1 0) ∧
        (∀ i, s i = @ite ℝ (i ∈ ranFinset x) (Classical.propDecidable _) 1 0) := by
  classical
  have hha : haMcis x p s = 0 ↔
      (∀ u, ∑ i : V₂, x u i = p u) ∧ (∀ i, ∑ u : V₁, x u i = s i) := by
    rw [haMcis_def, add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _),
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
    simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff, sub_eq_zero]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun u ↦ (h1 u).symm, fun i ↦ (h2 i).symm⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun u ↦ (h1 u).symm, fun i ↦ (h2 i).symm⟩⟩
  constructor
  · rintro ⟨ha0, hb0⟩
    obtain ⟨hrow, hcol⟩ := hha.mp ha0
    have hfun : ∀ u i j, x u i = 1 → x u j = 1 → i = j := by
      intro u i j hi hj
      rcases (UnitCommitment.isBinaryVec_iff p).mp hp u with hp0 | hp1
      · have hzero : ∀ k, x u k = 0 :=
          (sum_binary_eq_zero_iff (isBinaryVec_row hx u)).mp (by rw [hrow u, hp0])
        exact absurd (hi ▸ hzero i) one_ne_zero
      · have huniq := (sum_binary_eq_one_iff (isBinaryVec_row hx u)).mp (by rw [hrow u, hp1])
        exact huniq.unique hi hj
    have hinj : ∀ u v i, x u i = 1 → x v i = 1 → u = v := by
      intro u v i hu hv
      rcases (UnitCommitment.isBinaryVec_iff s).mp hs i with hs0 | hs1
      · have hzero : ∀ w, x w i = 0 :=
          (sum_binary_eq_zero_iff (isBinaryVec_col hx i)).mp (by rw [hcol i, hs0])
        exact absurd (hu ▸ hzero u) one_ne_zero
      · have huniq := (sum_binary_eq_one_iff (isBinaryVec_col hx i)).mp (by rw [hcol i, hs1])
        exact huniq.unique hu hv
    have hadj := (hbTerm_eq_zero_iff_adj_iff G₁ G₂ hx hfun hinj).mp hb0
    refine ⟨(isInducedPartialIso_iff G₁ G₂ x).mpr ⟨hfun, hinj, hadj⟩, fun u ↦ ?_, fun i ↦ ?_⟩
    · have hpind := eq_ite_exists_eq_one_of_sum_eq (isBinaryVec_row hx u)
        ((UnitCommitment.isBinaryVec_iff p).mp hp u) (hrow u)
      by_cases h1 : ∃ j, x u j = 1 <;> by_cases h2 : u ∈ domFinset x
      · simp [hpind, h1, h2]
      · exact absurd (mem_domFinset.mpr h1) h2
      · exact absurd (mem_domFinset.mp h2) h1
      · simp [hpind, h1, h2]
    · have hsind := eq_ite_exists_eq_one_of_sum_eq (isBinaryVec_col hx i)
        ((UnitCommitment.isBinaryVec_iff s).mp hs i) (hcol i)
      by_cases h1 : ∃ w, x w i = 1 <;> by_cases h2 : i ∈ ranFinset x
      · simp [hsind, h1, h2]
      · exact absurd (mem_ranFinset.mpr h1) h2
      · exact absurd (mem_ranFinset.mp h2) h1
      · simp [hsind, h1, h2]
  · rintro ⟨hiso, hpind, hsind⟩
    obtain ⟨hfun, hinj, hadj⟩ := (isInducedPartialIso_iff G₁ G₂ x).mp hiso
    refine ⟨hha.mpr ⟨fun u ↦ ?_, fun i ↦ ?_⟩,
      (hbTerm_eq_zero_iff_adj_iff G₁ G₂ hx hfun hinj).mpr hadj⟩
    · rw [hpind u]
      split_ifs with hu
      · obtain ⟨i, hi⟩ := mem_domFinset.mp hu
        exact (sum_binary_eq_one_iff (isBinaryVec_row hx u)).mpr
          ⟨i, hi, fun j hj ↦ hfun u j i hj hi⟩
      · exact (sum_binary_eq_zero_iff (isBinaryVec_row hx u)).mpr fun i ↦
          ((UnitCommitment.isBinaryMatrix_iff (Matrix.of x)).mp hx u i).resolve_right
            fun h1 ↦ hu (mem_domFinset.mpr ⟨i, h1⟩)
    · rw [hsind i]
      split_ifs with hi
      · obtain ⟨u, hu⟩ := mem_ranFinset.mp hi
        exact (sum_binary_eq_one_iff (isBinaryVec_col hx i)).mpr
          ⟨u, hu, fun v hv ↦ hinj v u i hv hu⟩
      · exact (sum_binary_eq_zero_iff (isBinaryVec_col hx i)).mpr fun u ↦
          ((UnitCommitment.isBinaryMatrix_iff (Matrix.of x)).mp hx u i).resolve_right
            fun h1 ↦ hi (mem_ranFinset.mpr ⟨u, h1⟩)

/-- Characterization of `quboInduced G₁ G₂ x s = 0` on binary `(x, s)`: holds iff `x` encodes a
total induced graph embedding `G₁ ↪g G₂` and `s` indicates `ranFinset x`. -/
theorem quboInduced_eq_zero_iff (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    {x : V₁ → V₂ → ℝ} {s : V₂ → ℝ}
    (hx : UnitCommitment.IsBinaryMatrix (Matrix.of x)) (hs : UnitCommitment.IsBinaryVec s) :
    quboInduced G₁ G₂ x s = 0 ↔
      IsTotalInducedEmbedding G₁ G₂ x ∧
        ∀ i, s i = @ite ℝ (i ∈ ranFinset x) (Classical.propDecidable _) 1 0 := by
  classical
  rw [quboInduced_def, haInduced_eq_haMcis_one,
    add_eq_zero_iff_of_nonneg (haMcis_nonneg x 1 s) (hbTerm_nonneg G₁ G₂ hx),
    haMcis_eq_zero_and_hbTerm_eq_zero_iff G₁ G₂ hx UnitCommitment.isBinaryVec_one hs,
    isTotalInducedEmbedding_iff]
  constructor
  · rintro ⟨hiso, hp, hsind⟩
    refine ⟨⟨fun u ↦ ?_, hiso⟩, hsind⟩
    have hu1 : (1 : ℝ) = @ite ℝ (u ∈ domFinset x) (Classical.propDecidable _) 1 0 := hp u
    by_cases hmem : u ∈ domFinset x
    · exact mem_domFinset.mp hmem
    · simp [hmem] at hu1
  · rintro ⟨⟨htot, hiso⟩, hsind⟩
    refine ⟨hiso, fun u ↦ ?_, hsind⟩
    have hmem : u ∈ domFinset x := mem_domFinset.mpr (htot u)
    simp [hmem]

/-- Correctness of the Induced Sub-graph QUBO formulation: `quboInduced G₁ G₂ x s = 0` admits a
binary solution `(x, s)` if and only if `G₁` embeds as an induced subgraph of `G₂`. -/
theorem exists_quboInduced_eq_zero_iff_nonempty_embedding
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    (∃ x s, UnitCommitment.IsBinaryMatrix (Matrix.of x) ∧ UnitCommitment.IsBinaryVec s ∧
        quboInduced G₁ G₂ x s = 0) ↔
      Nonempty (G₁ ↪g G₂) := by
  classical
  constructor
  · rintro ⟨x, s, hx, hs, h0⟩
    obtain ⟨htot, _⟩ := (quboInduced_eq_zero_iff G₁ G₂ hx hs).mp h0
    exact ⟨totalEmbedding htot⟩
  · rintro ⟨f⟩
    let ψ := embeddingToInduceIso f
    refine ⟨isoIndX Set.univ (Set.range f) ψ, isoIndS (Set.range f),
      isBinaryMatrix_isoIndX _ _ ψ, isBinaryVec_isoIndS _, ?_⟩
    rw [quboInduced_eq_zero_iff G₁ G₂ (isBinaryMatrix_isoIndX _ _ ψ) (isBinaryVec_isoIndS _),
      isTotalInducedEmbedding_iff]
    refine ⟨⟨fun u ↦ ⟨f u, ?_⟩, isInducedPartialIso_isoIndX _ _ ψ⟩, fun i ↦ ?_⟩
    · rw [isoIndX_eq_one_iff]
      exact ⟨trivial, by simp [ψ]⟩
    · have hran : i ∈ ranFinset (isoIndX Set.univ (Set.range f) ψ) ↔ i ∈ Set.range f := by
        rw [mem_ranFinset, ← mem_ranSet (x := isoIndX Set.univ (Set.range f) ψ), ranSet_isoIndX]
      simp only [isoIndS_apply, hran]

/-- `isoIndX/P/S` for an induced-subgraph isomorphism `ψ : G₁.induce A ≃g G₂.induce B` achieves
`haMcis = 0`, `hbTerm = 0`, and `hoTerm = -A.ncard`. -/
theorem isoInd_penalties_eq (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (A : Set V₁) (B : Set V₂) (ψ : G₁.induce A ≃g G₂.induce B) :
    haMcis (isoIndX A B ψ) (isoIndP A) (isoIndS B) = 0 ∧
      hbTerm G₁ G₂ (isoIndX A B ψ) = 0 ∧
      hoTerm (isoIndP A) = -(A.ncard : ℝ) := by
  classical
  have hdom_mem : ∀ u, u ∈ domFinset (isoIndX A B ψ) ↔ u ∈ A := fun u ↦ by
    rw [mem_domFinset, ← mem_domSet (x := isoIndX A B ψ), domSet_isoIndX]
  have hran_mem : ∀ i, i ∈ ranFinset (isoIndX A B ψ) ↔ i ∈ B := fun i ↦ by
    rw [mem_ranFinset, ← mem_ranSet (x := isoIndX A B ψ), ranSet_isoIndX]
  have hzero :=
    (haMcis_eq_zero_and_hbTerm_eq_zero_iff G₁ G₂ (isBinaryMatrix_isoIndX A B ψ)
      (isBinaryVec_isoIndP A) (isBinaryVec_isoIndS B)).mpr
      ⟨isInducedPartialIso_isoIndX A B ψ,
        fun u ↦ by simp only [isoIndP_apply, hdom_mem u],
        fun i ↦ by simp only [isoIndS_apply, hran_mem i]⟩
  refine ⟨hzero.1, hzero.2, ?_⟩
  rw [hoTerm_eq_neg_card_domFinset (x := isoIndX A B ψ)
      fun u ↦ by simp only [isoIndP_apply, hdom_mem u],
    ← ncard_domSet_eq_card_domFinset, domSet_isoIndX]

private lemma hoTerm_update [DecidableEq V₁] (p : V₁ → ℝ) (u : V₁) (c : ℝ) :
    hoTerm (Function.update p u c) = hoTerm p + (p u - c) := by
  rw [hoTerm_def, hoTerm_def,
    ← Finset.add_sum_erase Finset.univ (Function.update p u c) (Finset.mem_univ u),
    ← Finset.add_sum_erase Finset.univ p (Finset.mem_univ u), Function.update_self]
  have hrest : ∑ w ∈ Finset.univ.erase u, Function.update p u c w =
      ∑ w ∈ Finset.univ.erase u, p w :=
    Finset.sum_congr rfl fun w hw ↦ Function.update_of_ne (Finset.mem_erase.mp hw).1 _ _
  rw [hrest]
  ring

private lemma sum_sq_update_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι → ℝ) (u : ι) (c : ℝ) :
    ∑ w : ι, (Function.update a u c w - b w) ^ 2 =
      (∑ w : ι, (a w - b w) ^ 2) + ((c - b u) ^ 2 - (a u - b u) ^ 2) := by
  rw [← Finset.add_sum_erase Finset.univ (fun w ↦ (Function.update a u c w - b w) ^ 2)
      (Finset.mem_univ u),
    ← Finset.add_sum_erase Finset.univ (fun w ↦ (a w - b w) ^ 2) (Finset.mem_univ u)]
  have hrest : ∑ w ∈ Finset.univ.erase u, (Function.update a u c w - b w) ^ 2 =
      ∑ w ∈ Finset.univ.erase u, (a w - b w) ^ 2 :=
    Finset.sum_congr rfl fun w hw ↦ by
      rw [Function.update_of_ne (Finset.mem_erase.mp hw).1]
  rw [hrest, Function.update_self]
  ring

private lemma sum_drop_row {ι κ : Type*} [Fintype κ]
    {a a' : ι → κ → ℝ} (u : ι) (j : κ)
    (hauj : a u j = 1) (ha'uj : a' u j = 0)
    (ha'ne : ∀ w k, (w ≠ u ∨ k ≠ j) → a' w k = a w k) (w : ι) :
    ∑ k : κ, a' w k =
      @ite ℝ (w = u) (Classical.propDecidable _) ((∑ k : κ, a w k) - 1) (∑ k : κ, a w k) := by
  classical
  split_ifs with hwu
  · subst hwu
    rw [← Finset.add_sum_erase Finset.univ (a' w) (Finset.mem_univ j),
      ← Finset.add_sum_erase Finset.univ (a w) (Finset.mem_univ j), ha'uj, hauj]
    have hrest : ∑ k ∈ Finset.univ.erase j, a' w k = ∑ k ∈ Finset.univ.erase j, a w k :=
      Finset.sum_congr rfl fun k hk ↦ ha'ne w k (Or.inr (Finset.mem_erase.mp hk).1)
    rw [hrest]; ring
  · exact Finset.sum_congr rfl fun k _ ↦ ha'ne w k (Or.inl hwu)

private lemma sum_sq_drop_self {ι κ : Type*} [Fintype ι] [Fintype κ]
    (v : ι → ℝ) {a a' : ι → κ → ℝ} (u : ι) (j : κ)
    (hvu : v u = 1) (hauj : a u j = 1) (ha'uj : a' u j = 0)
    (ha'ne : ∀ w k, (w ≠ u ∨ k ≠ j) → a' w k = a w k)
    (hge2 : 2 ≤ ∑ k : κ, a u k) :
    ∑ w : ι, (v w - ∑ k : κ, a' w k) ^ 2 ≤
      (∑ w : ι, (v w - ∑ k : κ, a w k) ^ 2) - 1 := by
  classical
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
    ← Finset.add_sum_erase Finset.univ (fun w ↦ (v w - ∑ k : κ, a w k) ^ 2)
      (Finset.mem_univ u)]
  have hrest : ∑ w ∈ Finset.univ.erase u, (v w - ∑ k : κ, a' w k) ^ 2 =
      ∑ w ∈ Finset.univ.erase u, (v w - ∑ k : κ, a w k) ^ 2 :=
    Finset.sum_congr rfl fun w hw ↦ by
      have hwu : w ≠ u := (Finset.mem_erase.mp hw).1
      rw [sum_drop_row u j hauj ha'uj ha'ne w]; simp [hwu]
  have hu' : ∑ k : κ, a' u k = (∑ k : κ, a u k) - 1 := by
    simpa using sum_drop_row u j hauj ha'uj ha'ne u
  rw [hrest, hu', hvu]
  nlinarith

private lemma sum_sq_drop_other {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {a a' : ι → κ → ℝ} {b : κ → ℝ} (ha0 : ∀ w k, 0 ≤ a w k)
    (hb : UnitCommitment.IsBinaryVec b) (u : ι) (j : κ)
    (hauj : a u j = 1) (ha'uj : a' u j = 0)
    (ha'ne : ∀ w k, (w ≠ u ∨ k ≠ j) → a' w k = a w k) :
    ∑ k : κ, (Function.update b j 0 k - ∑ w : ι, a' w k) ^ 2 ≤
      ∑ k : κ, (b k - ∑ w : ι, a w k) ^ 2 := by
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hcol := sum_drop_row (a := fun k w ↦ a w k) (a' := fun k w ↦ a' w k)
    j u hauj ha'uj (fun k w h ↦ ha'ne w k h.symm) k
  by_cases hkj : k = j
  · subst hkj
    have hge1 : 1 ≤ ∑ w : ι, a w k := by
      have hsingle := Finset.single_le_sum (fun w _ ↦ ha0 w k) (Finset.mem_univ u)
      linarith
    simp only [Function.update_self, hcol, ↓reduceIte]
    rcases (UnitCommitment.isBinaryVec_iff b).mp hb k with hb0 | hb1
    · rw [hb0]; nlinarith
    · rw [hb1]; linarith [show (0 - ((∑ w : ι, a w k) - 1)) ^ 2 = (1 - ∑ w : ι, a w k) ^ 2 by ring]
  · simp [hkj, hcol]

private lemma sum4_ite_le (P : V₁ → V₁ → V₂ → V₂ → Prop) {x' x : V₁ → V₂ → ℝ}
    (hx'0 : ∀ w k, 0 ≤ x' w k) (hle : ∀ w k, x' w k ≤ x w k) :
    (∑ w₁ : V₁, ∑ w₂ : V₁, ∑ k₁ : V₂, ∑ k₂ : V₂,
      @ite ℝ (P w₁ w₂ k₁ k₂) (Classical.propDecidable _) (x' w₁ k₁ * x' w₂ k₂) 0) ≤
    ∑ w₁ : V₁, ∑ w₂ : V₁, ∑ k₁ : V₂, ∑ k₂ : V₂,
      @ite ℝ (P w₁ w₂ k₁ k₂) (Classical.propDecidable _) (x w₁ k₁ * x w₂ k₂) 0 := by
  refine Finset.sum_le_sum fun w₁ _ ↦ Finset.sum_le_sum fun w₂ _ ↦
    Finset.sum_le_sum fun k₁ _ ↦ Finset.sum_le_sum fun k₂ _ ↦ ?_
  split_ifs
  · exact mul_le_mul (hle w₁ k₁) (hle w₂ k₂) (hx'0 w₂ k₂) (le_trans (hx'0 w₁ k₁) (hle w₁ k₁))
  · exact le_rfl

private lemma sum4_ite_drop_pair (P : V₁ → V₁ → V₂ → V₂ → Prop)
    {x' x : V₁ → V₂ → ℝ} (hx'0 : ∀ w k, 0 ≤ x' w k) (hle : ∀ w k, x' w k ≤ x w k)
    {u v : V₁} {i j : V₂} (huv : u ≠ v) (hP1 : P u v i j) (hP2 : P v u j i)
    (hui : x u i = 1) (hvj : x v j = 1) (hx'ui : x' u i = 0) :
    (∑ w₁ : V₁, ∑ w₂ : V₁, ∑ k₁ : V₂, ∑ k₂ : V₂,
      @ite ℝ (P w₁ w₂ k₁ k₂) (Classical.propDecidable _) (x' w₁ k₁ * x' w₂ k₂) 0) ≤
    (∑ w₁ : V₁, ∑ w₂ : V₁, ∑ k₁ : V₂, ∑ k₂ : V₂,
      @ite ℝ (P w₁ w₂ k₁ k₂) (Classical.propDecidable _) (x w₁ k₁ * x w₂ k₂) 0) - 2 := by
  classical
  let f : V₁ × V₁ × V₂ × V₂ → ℝ := fun q ↦
    @ite ℝ (P q.1 q.2.1 q.2.2.1 q.2.2.2) (Classical.propDecidable _)
      (x q.1 q.2.2.1 * x q.2.1 q.2.2.2) 0
  let f' : V₁ × V₁ × V₂ × V₂ → ℝ := fun q ↦
    @ite ℝ (P q.1 q.2.1 q.2.2.1 q.2.2.2) (Classical.propDecidable _)
      (x' q.1 q.2.2.1 * x' q.2.1 q.2.2.2) 0
  have hne : (u, v, i, j) ≠ (v, u, j, i) := fun h ↦ huv (congrArg Prod.fst h)
  have hle_sub :
      (∑ q ∈ ({(u, v, i, j), (v, u, j, i)} : Finset (V₁ × V₁ × V₂ × V₂)), (f q - f' q)) ≤
        ∑ q : V₁ × V₁ × V₂ × V₂, (f q - f' q) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun q _ _ ↦ by
      dsimp only [f, f']
      split_ifs
      · linarith [mul_le_mul (hle q.1 q.2.2.1) (hle q.2.1 q.2.2.2)
          (hx'0 q.2.1 q.2.2.2) (le_trans (hx'0 q.1 q.2.2.1) (hle q.1 q.2.2.1))]
      · norm_num
  rw [Finset.sum_pair hne, Finset.sum_sub_distrib] at hle_sub
  have hval1 : f (u, v, i, j) - f' (u, v, i, j) = 1 := by
    simp [f, f', hP1, hui, hvj, hx'ui]
  have hval2 : f (v, u, j, i) - f' (v, u, j, i) = 1 := by
    simp [f, f', hP2, hui, hvj, hx'ui]
  have hsum : (∑ w₁ : V₁, ∑ w₂ : V₁, ∑ k₁ : V₂, ∑ k₂ : V₂,
      @ite ℝ (P w₁ w₂ k₁ k₂) (Classical.propDecidable _) (x w₁ k₁ * x w₂ k₂) 0) =
      ∑ q : V₁ × V₁ × V₂ × V₂, f q := by simp only [f, Fintype.sum_prod_type]
  have hsum' : (∑ w₁ : V₁, ∑ w₂ : V₁, ∑ k₁ : V₂, ∑ k₂ : V₂,
      @ite ℝ (P w₁ w₂ k₁ k₂) (Classical.propDecidable _) (x' w₁ k₁ * x' w₂ k₂) 0) =
      ∑ q : V₁ × V₁ × V₂ × V₂, f' q := by simp only [f', Fintype.sum_prod_type]
  rw [hsum, hsum']
  linarith

private lemma hbTerm_update_zero_le_sub_one [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) {x : V₁ → V₂ → ℝ}
    (hx : UnitCommitment.IsBinaryMatrix (Matrix.of x)) {u v : V₁} {i j : V₂}
    (huv : u ≠ v) (hij : i ≠ j) (hui : x u i = 1) (hvj : x v j = 1)
    (hbad : ¬(G₁.Adj u v ↔ G₂.Adj i j)) :
    hbTerm G₁ G₂ (Function.update x u (Function.update (x u) i 0)) ≤ hbTerm G₁ G₂ x - 1 := by
  let x' := Function.update x u (Function.update (x u) i 0)
  have hx'0 : ∀ w k, 0 ≤ x' w k := isBinaryMatrix_nonneg (isBinaryMatrix_update_zero hx u i)
  have hx'ui : x' u i = 0 := update_entry_self x u i
  have hle : ∀ w k, x' w k ≤ x w k := update_entry_le (isBinaryMatrix_nonneg hx) u i
  have h2 : 2 * hbTerm G₁ G₂ x' ≤ 2 * hbTerm G₁ G₂ x - 2 := by
    rw [hbTerm_mul_two_eq_ordered_sum, hbTerm_mul_two_eq_ordered_sum,
      hbOrderedTerm_def, hbOrderedTerm_def]
    by_cases hadj1 : G₁.Adj u v
    · have hnadj2 : ¬G₂.Adj i j := fun h2 ↦ hbad ⟨fun _ ↦ h2, fun _ ↦ hadj1⟩
      have h1 := sum4_ite_drop_pair (fun w₁ w₂ k₁ k₂ ↦ G₁.Adj w₁ w₂ ∧ (G₂ᶜ).Adj k₁ k₂)
        hx'0 hle huv ⟨hadj1, hij, hnadj2⟩ ⟨hadj1.symm, hij.symm, fun h ↦ hnadj2 h.symm⟩
        hui hvj hx'ui
      have h2' := sum4_ite_le (fun w₁ w₂ k₁ k₂ ↦ (G₁ᶜ).Adj w₁ w₂ ∧ G₂.Adj k₁ k₂) hx'0 hle
      linarith
    · have hadj2 : G₂.Adj i j := by
        by_contra hn2
        exact hbad ⟨fun h1 ↦ absurd h1 hadj1, fun h2 ↦ absurd h2 hn2⟩
      have h1 := sum4_ite_le (fun w₁ w₂ k₁ k₂ ↦ G₁.Adj w₁ w₂ ∧ (G₂ᶜ).Adj k₁ k₂) hx'0 hle
      have h2' := sum4_ite_drop_pair (fun w₁ w₂ k₁ k₂ ↦ (G₁ᶜ).Adj w₁ w₂ ∧ G₂.Adj k₁ k₂)
        hx'0 hle huv ⟨⟨huv, hadj1⟩, hadj2⟩
        ⟨⟨huv.symm, fun h ↦ hadj1 h.symm⟩, hadj2.symm⟩ hui hvj hx'ui
      linarith
  linarith

/-- **Unified Lipschitz-Penalty Minimizer Theorem**: if `F : (V₁ → ℝ) → ℝ` changes by at most `L`
upon toggling any single coordinate of a binary vector `p`, and `0 ≤ L`, `0 < γ`, `γ + L < α`,
`γ + L < β`, then every binary minimizer `(x, p, s)` of `quboMcis G₁ G₂ α β γ x p s + F p`
satisfies `haMcis x p s = 0` and `hbTerm G₁ G₂ x = 0` (hence `IsInducedPartialIso G₁ G₂ x` and
`hoTerm p = -(domFinset x).card`). -/
theorem penalized_mcis_lipschitz_minimizer
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (F : (V₁ → ℝ) → ℝ)
    {α β γ L : ℝ} (hL : 0 ≤ L)
    (hF : ∀ p p' : V₁ → ℝ, UnitCommitment.IsBinaryVec p → UnitCommitment.IsBinaryVec p' →
      (∃ u, ∀ w, w ≠ u → p' w = p w) → F p' ≤ F p + L)
    (hγ : 0 < γ) (hα : γ + L < α) (hβ : γ + L < β)
    {x : V₁ → V₂ → ℝ} {p : V₁ → ℝ} {s : V₂ → ℝ}
    (hx : UnitCommitment.IsBinaryMatrix (Matrix.of x)) (hp : UnitCommitment.IsBinaryVec p)
    (hs : UnitCommitment.IsBinaryVec s)
    (hmin : ∀ x' p' s', UnitCommitment.IsBinaryMatrix (Matrix.of x') →
      UnitCommitment.IsBinaryVec p' → UnitCommitment.IsBinaryVec s' →
      quboMcis G₁ G₂ α β γ x p s + F p ≤ quboMcis G₁ G₂ α β γ x' p' s' + F p') :
    haMcis x p s = 0 ∧ hbTerm G₁ G₂ x = 0 := by
  classical
  have hαpos : 0 < α := by linarith
  have hβpos : 0 < β := by linarith
  have hfun : ∀ u i j, x u i = 1 → x u j = 1 → i = j := by
    intro u i j hi hj
    by_contra hij
    let S := ∑ k : V₂, x u k
    have hS2 : 2 ≤ S := by
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg (f := x u)
        (s := ({i, j} : Finset V₂)) (t := Finset.univ)
        (Finset.subset_univ _) (fun k _ _ ↦ isBinaryMatrix_nonneg hx u k)
      rw [Finset.sum_pair hij, hi, hj] at hsub
      norm_num at hsub
      exact hsub
    rcases (UnitCommitment.isBinaryVec_iff p).mp hp u with hp0 | hp1
    · let p' := Function.update p u 1
      have hp' : UnitCommitment.IsBinaryVec p' := isBinaryVec_update_const hp u (Or.inr rfl)
      have hha : haMcis x p' s ≤ haMcis x p s - 3 := by
        rw [haMcis_def, haMcis_def, sum_sq_update_left p (fun w ↦ ∑ k : V₂, x w k) u 1, hp0]
        change _ + ((1 - S) ^ 2 - (0 - S) ^ 2) + _ ≤ _
        linarith
      have hho : hoTerm p' = hoTerm p - 1 := by rw [hoTerm_update, hp0]; ring
      have hFp : F p' ≤ F p + L := hF p p' hp hp' ⟨u, fun w hw ↦ Function.update_of_ne hw _ _⟩
      have hle := hmin x p' s hx hp' hs
      rw [quboMcis_def, quboMcis_def, hho] at hle
      linarith [mul_le_mul_of_nonneg_left hha hαpos.le]
    · let x' := Function.update x u (Function.update (x u) j 0)
      let s' := Function.update s j 0
      have hx' : UnitCommitment.IsBinaryMatrix (Matrix.of x') := isBinaryMatrix_update_zero hx u j
      have hs' : UnitCommitment.IsBinaryVec s' := isBinaryVec_update_const hs j (Or.inl rfl)
      have hhb : hbTerm G₁ G₂ x' ≤ hbTerm G₁ G₂ x := hbTerm_mono G₁ G₂
        (isBinaryMatrix_nonneg hx') (update_entry_le (isBinaryMatrix_nonneg hx) u j)
      have hrows := sum_sq_drop_self p u j hp1 hj
        (update_entry_self x u j) (update_entry_ne x u j) hS2
      have hcols := sum_sq_drop_other (isBinaryMatrix_nonneg hx) hs u j hj
        (update_entry_self x u j) (update_entry_ne x u j)
      have hha : haMcis x' p s' ≤ haMcis x p s - 1 := by rw [haMcis_def, haMcis_def]; linarith
      have hle := hmin x' p s' hx' hp hs'
      rw [quboMcis_def, quboMcis_def] at hle
      linarith [mul_le_mul_of_nonneg_left hha hαpos.le, mul_le_mul_of_nonneg_left hhb hβpos.le]
  have hinj : ∀ u v i, x u i = 1 → x v i = 1 → u = v := by
    intro u v i hu hv
    by_contra huv
    let C := ∑ w : V₁, x w i
    have hC2 : 2 ≤ C := by
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg (f := fun w ↦ x w i)
        (s := ({u, v} : Finset V₁)) (t := Finset.univ)
        (Finset.subset_univ _) (fun w _ _ ↦ isBinaryMatrix_nonneg hx w i)
      rw [Finset.sum_pair huv, hu, hv] at hsub
      norm_num at hsub
      exact hsub
    rcases (UnitCommitment.isBinaryVec_iff s).mp hs i with hs0 | hs1
    · let s' := Function.update s i 1
      have hs' : UnitCommitment.IsBinaryVec s' := isBinaryVec_update_const hs i (Or.inr rfl)
      have hha : haMcis x p s' ≤ haMcis x p s - 3 := by
        rw [haMcis_def, haMcis_def, sum_sq_update_left s (fun k ↦ ∑ w : V₁, x w k) i 1, hs0]
        change _ + (_ + ((1 - C) ^ 2 - (0 - C) ^ 2)) ≤ _
        linarith
      have hle := hmin x p s' hx hp hs'
      rw [quboMcis_def, quboMcis_def] at hle
      linarith [mul_le_mul_of_nonneg_left hha hαpos.le]
    · let x' := Function.update x v (Function.update (x v) i 0)
      let p' := Function.update p v 0
      have hx' : UnitCommitment.IsBinaryMatrix (Matrix.of x') := isBinaryMatrix_update_zero hx v i
      have hp' : UnitCommitment.IsBinaryVec p' := isBinaryVec_update_const hp v (Or.inl rfl)
      have hhb : hbTerm G₁ G₂ x' ≤ hbTerm G₁ G₂ x := hbTerm_mono G₁ G₂
        (isBinaryMatrix_nonneg hx') (update_entry_le (isBinaryMatrix_nonneg hx) v i)
      have hcols := sum_sq_drop_self (a := fun k w ↦ x w k) (a' := fun k w ↦ x' w k)
        s i v hs1 hv (update_entry_self x v i)
        (fun k w h ↦ update_entry_ne x v i w k h.symm) hC2
      have hrows := sum_sq_drop_other (a := fun k w ↦ x w k) (a' := fun k w ↦ x' w k)
        (fun k w ↦ isBinaryMatrix_nonneg hx w k) hp i v hv (update_entry_self x v i)
        (fun k w h ↦ update_entry_ne x v i w k h.symm)
      have hha : haMcis x' p' s ≤ haMcis x p s - 1 := by rw [haMcis_def, haMcis_def]; linarith
      have hho : hoTerm p' ≤ hoTerm p + 1 := by rw [hoTerm_update]; linarith [hp.le_one v]
      have hFp : F p' ≤ F p + L := hF p p' hp hp' ⟨v, fun w hw ↦ Function.update_of_ne hw _ _⟩
      have hle := hmin x' p' s hx' hp' hs
      rw [quboMcis_def, quboMcis_def] at hle
      linarith [mul_le_mul_of_nonneg_left hha hαpos.le,
        mul_le_mul_of_nonneg_left hhb hβpos.le, mul_le_mul_of_nonneg_left hho hγ.le]
  have hrowsum : ∀ u, ∑ i : V₂, x u i = 0 ∨ ∑ i : V₂, x u i = 1 := fun u ↦ by
    by_cases hex : ∃ i, x u i = 1
    · obtain ⟨i, hi⟩ := hex
      exact Or.inr ((sum_binary_eq_one_iff (isBinaryVec_row hx u)).mpr
        ⟨i, hi, fun j hj ↦ hfun u j i hj hi⟩)
    · exact Or.inl ((sum_binary_eq_zero_iff (isBinaryVec_row hx u)).mpr fun i ↦
        ((UnitCommitment.isBinaryMatrix_iff (Matrix.of x)).mp hx u i).resolve_right fun h1 ↦
          hex ⟨i, h1⟩)
  have hcolsum : ∀ i, ∑ u : V₁, x u i = 0 ∨ ∑ u : V₁, x u i = 1 := fun i ↦ by
    by_cases hex : ∃ u, x u i = 1
    · obtain ⟨u, hu⟩ := hex
      exact Or.inr ((sum_binary_eq_one_iff (isBinaryVec_col hx i)).mpr
        ⟨u, hu, fun v hv ↦ hinj v u i hv hu⟩)
    · exact Or.inl ((sum_binary_eq_zero_iff (isBinaryVec_col hx i)).mpr fun u ↦
        ((UnitCommitment.isBinaryMatrix_iff (Matrix.of x)).mp hx u i).resolve_right fun h1 ↦
          hex ⟨u, h1⟩)
  have hp_eq : ∀ u, p u = ∑ i : V₂, x u i := by
    intro u
    by_contra hne
    let S := ∑ i : V₂, x u i
    let p' := Function.update p u S
    have hp' : UnitCommitment.IsBinaryVec p' := isBinaryVec_update_const hp u (hrowsum u)
    have hdiff : (p u - S) ^ 2 = 1 := by
      rcases (UnitCommitment.isBinaryVec_iff p).mp hp u with hp0 | hp1 <;>
        rcases hrowsum u with hS0 | hS1
      · exact absurd (hp0.trans hS0.symm) hne
      · have hS : S = 1 := hS1; change (p u - S) ^ 2 = 1; rw [hp0, hS]; norm_num
      · have hS : S = 0 := hS0; change (p u - S) ^ 2 = 1; rw [hp1, hS]; norm_num
      · exact absurd (hp1.trans hS1.symm) hne
    have hha : haMcis x p' s = haMcis x p s - 1 := by
      rw [haMcis_def, haMcis_def, sum_sq_update_left p (fun w ↦ ∑ i : V₂, x w i) u S]
      change _ + ((S - S) ^ 2 - (p u - S) ^ 2) + _ = _
      rw [hdiff]; ring
    have hho : hoTerm p' ≤ hoTerm p + 1 := by
      have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ isBinaryMatrix_nonneg hx u i
      rw [hoTerm_update]; linarith [hp.le_one u]
    have hFp : F p' ≤ F p + L := hF p p' hp hp' ⟨u, fun w hw ↦ Function.update_of_ne hw _ _⟩
    have hle := hmin x p' s hx hp' hs
    rw [quboMcis_def, quboMcis_def, hha] at hle
    linarith [mul_le_mul_of_nonneg_left hho hγ.le]
  have hs_eq : ∀ i, s i = ∑ u : V₁, x u i := by
    intro i
    by_contra hne
    let C := ∑ u : V₁, x u i
    let s' := Function.update s i C
    have hs' : UnitCommitment.IsBinaryVec s' := isBinaryVec_update_const hs i (hcolsum i)
    have hdiff : (s i - C) ^ 2 = 1 := by
      rcases (UnitCommitment.isBinaryVec_iff s).mp hs i with hs0 | hs1 <;>
        rcases hcolsum i with hC0 | hC1
      · exact absurd (hs0.trans hC0.symm) hne
      · have hC : C = 1 := hC1; change (s i - C) ^ 2 = 1; rw [hs0, hC]; norm_num
      · have hC : C = 0 := hC0; change (s i - C) ^ 2 = 1; rw [hs1, hC]; norm_num
      · exact absurd (hs1.trans hC1.symm) hne
    have hha : haMcis x p s' = haMcis x p s - 1 := by
      rw [haMcis_def, haMcis_def, sum_sq_update_left s (fun k ↦ ∑ u : V₁, x u k) i C]
      change _ + (_ + ((C - C) ^ 2 - (s i - C) ^ 2)) = _
      rw [hdiff]; ring
    have hle := hmin x p s' hx hp hs'
    rw [quboMcis_def, quboMcis_def, hha] at hle
    linarith
  have hha0 : haMcis x p s = 0 := by rw [haMcis_def]; simp [hp_eq, hs_eq]
  have hhb0 : hbTerm G₁ G₂ x = 0 := by
    by_contra hbne
    have hnot : ¬(∀ u v i j, x u i = 1 → x v j = 1 → (G₁.Adj u v ↔ G₂.Adj i j)) := fun hadj ↦
      hbne ((hbTerm_eq_zero_iff_adj_iff G₁ G₂ hx hfun hinj).mpr hadj)
    simp only [not_forall] at hnot
    obtain ⟨u, v, i, j, hui, hvj, hbad⟩ := hnot
    have huv : u ≠ v := by
      rintro rfl
      obtain rfl := hfun u i j hui hvj
      simp at hbad
    have hij : i ≠ j := fun h ↦ huv (hinj u v i hui (h ▸ hvj))
    let x' := Function.update x u (Function.update (x u) i 0)
    let p' := Function.update p u 0
    let s' := Function.update s i 0
    have hx' : UnitCommitment.IsBinaryMatrix (Matrix.of x') := isBinaryMatrix_update_zero hx u i
    have hp' : UnitCommitment.IsBinaryVec p' := isBinaryVec_update_const hp u (Or.inl rfl)
    have hs' : UnitCommitment.IsBinaryVec s' := isBinaryVec_update_const hs i (Or.inl rfl)
    have hpu1 : p u = 1 := by
      rw [hp_eq u]
      exact (sum_binary_eq_one_iff (isBinaryVec_row hx u)).mpr
        ⟨i, hui, fun k hk ↦ hfun u k i hk hui⟩
    have hsi1 : s i = 1 := by
      rw [hs_eq i]
      exact (sum_binary_eq_one_iff (isBinaryVec_col hx i)).mpr
        ⟨u, hui, fun w hw ↦ hinj w u i hw hui⟩
    have hha' : haMcis x' p' s' = 0 := by
      rw [haMcis_def]
      have hrows0 : ∑ w : V₁, (p' w - ∑ k : V₂, x' w k) ^ 2 = 0 :=
        Finset.sum_eq_zero fun w _ ↦ by
          have hrow : ∑ k : V₂, x' w k =
              if w = u then (∑ k : V₂, x w k) - 1 else ∑ k : V₂, x w k :=
            sum_drop_row u i hui (update_entry_self x u i) (update_entry_ne x u i) w
          by_cases hwu : w = u
          · subst hwu; simp [p', hrow, ← hp_eq w, hpu1]
          · simp [p', hwu, hrow, hp_eq w]
      have hcols0 : ∑ k : V₂, (s' k - ∑ w : V₁, x' w k) ^ 2 = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          have hcol : ∑ w : V₁, x' w k =
              if k = i then (∑ w : V₁, x w k) - 1 else ∑ w : V₁, x w k :=
            sum_drop_row (a := fun k w ↦ x w k) (a' := fun k w ↦ x' w k)
              i u hui (update_entry_self x u i) (fun k w h ↦ update_entry_ne x u i w k h.symm) k
          by_cases hki : k = i
          · subst hki; simp [s', hcol, ← hs_eq k, hsi1]
          · simp [s', hki, hcol, hs_eq k]
      rw [hrows0, hcols0, add_zero]
    have hhb' : hbTerm G₁ G₂ x' ≤ hbTerm G₁ G₂ x - 1 :=
      hbTerm_update_zero_le_sub_one G₁ G₂ hx huv hij hui hvj hbad
    have hho' : hoTerm p' = hoTerm p + 1 := by rw [hoTerm_update, hpu1]; ring
    have hFp : F p' ≤ F p + L := hF p p' hp hp' ⟨u, fun w hw ↦ Function.update_of_ne hw _ _⟩
    have hle := hmin x' p' s' hx' hp' hs'
    rw [quboMcis_def, quboMcis_def, hha0, hha', hho'] at hle
    linarith [mul_le_mul_of_nonneg_left hhb' hβpos.le]
  exact ⟨hha0, hhb0⟩

/-- **Unified Nonnegative-Penalty Minimizer Theorem**: if `F p ≥ 0` on all binary `p`, `0 < γ`,
`(Fintype.card V₁ : ℝ) * γ < α`, `(Fintype.card V₁ : ℝ) * γ < β`, and a binary triple `(x, p, s)`
achieves `quboMcis G₁ G₂ α β γ x p s + F p ≤ 0`, then `haMcis x p s = 0` and
`hbTerm G₁ G₂ x = 0`. -/
theorem penalized_mcis_nonneg_minimizer
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (F : (V₁ → ℝ) → ℝ)
    {α β γ : ℝ}
    (hF : ∀ p : V₁ → ℝ, UnitCommitment.IsBinaryVec p → 0 ≤ F p)
    (hγ : 0 < γ)
    (hα : (Fintype.card V₁ : ℝ) * γ < α) (hβ : (Fintype.card V₁ : ℝ) * γ < β)
    {x : V₁ → V₂ → ℝ} {p : V₁ → ℝ} {s : V₂ → ℝ}
    (hx : UnitCommitment.IsBinaryMatrix (Matrix.of x)) (hp : UnitCommitment.IsBinaryVec p)
    (hs : UnitCommitment.IsBinaryVec s)
    (hle0 : quboMcis G₁ G₂ α β γ x p s + F p ≤ 0) :
    haMcis x p s = 0 ∧ hbTerm G₁ G₂ x = 0 := by
  have hho_lb : -(Fintype.card V₁ : ℝ) ≤ hoTerm p := by
    rw [hoTerm_def]
    have hsum : ∑ u : V₁, p u ≤ (Fintype.card V₁ : ℝ) := by
      calc
        ∑ u : V₁, p u ≤ ∑ _u : V₁, (1 : ℝ) := Finset.sum_le_sum fun u _ ↦ hp.le_one u
        _ = (Fintype.card V₁ : ℝ) := by simp
    linarith
  have hγho : -(Fintype.card V₁ : ℝ) * γ ≤ γ * hoTerm p := by
    linarith [mul_le_mul_of_nonneg_left hho_lb hγ.le]
  have hFp : 0 ≤ F p := hF p hp
  have hcard : (0 : ℝ) ≤ Fintype.card V₁ := Nat.cast_nonneg _
  have hαpos : 0 ≤ α := by linarith [mul_nonneg hcard hγ.le]
  have hβpos : 0 ≤ β := by linarith [mul_nonneg hcard hγ.le]
  obtain ⟨ka, hka⟩ := exists_nat_haMcis hx hp hs
  obtain ⟨kb, hkb⟩ := exists_nat_hbTerm G₁ G₂ hx
  have hka0 : ka = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ (ka : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
    have hha1 : α ≤ α * haMcis x p s := by
      rw [hka]
      linarith [mul_le_mul_of_nonneg_left h1 hαpos]
    have hhb0 : 0 ≤ β * hbTerm G₁ G₂ x := mul_nonneg hβpos (hbTerm_nonneg G₁ G₂ hx)
    rw [quboMcis_def] at hle0
    linarith
  have hkb0 : kb = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ (kb : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
    have hhb1 : β ≤ β * hbTerm G₁ G₂ x := by
      rw [hkb]
      linarith [mul_le_mul_of_nonneg_left h1 hβpos]
    have hha0 : 0 ≤ α * haMcis x p s := mul_nonneg hαpos (haMcis_nonneg x p s)
    rw [quboMcis_def] at hle0
    linarith
  exact ⟨by rw [hka, hka0, Nat.cast_zero], by rw [hkb, hkb0, Nat.cast_zero]⟩

end PenalizedMcisStructure

end Papers.arxiv_2409_04476
