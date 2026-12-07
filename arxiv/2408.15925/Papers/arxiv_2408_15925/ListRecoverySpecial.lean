module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yeyuan Chen, Zihan Zhang, "Explicit Folded
   Reed-Solomon and Multiplicity Codes Achieve Relaxed Generalized Singleton Bounds",
   arXiv:2408.15925 (v3), https://arxiv.org/abs/2408.15925v3. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.FoldedReedSolomon
public import PaperLib.InformationTheory.Coding.ListRecovery
public import PaperLib.InformationTheory.Coding.ListRecoveryConjectures
public import Mathlib.Basic.Real.Basic

import Papers.arxiv_2408_15925.AffineHypergraph
import Papers.arxiv_2408_15925.FoldedRSListDecoding
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tight List-Recovery Conjecture (`(2, 3)` Case) and `thm:special` for Folded RS Codes

This module formalizes Section 3.2 (`conj:tight` `(2, 3)` case and `thm:special`) of Chen and
Zhang (`arXiv:2408.15925v3`):

1. `InformationTheory.TightListRecoveryConjecture` (`conj:tight`) is defined canonically in
   `PaperLib.InformationTheory.Coding.ListRecoveryConjectures`; `conj_tight_two_three` proves its
   `(ℓ, a, L) = (2, 2, 3)` specialization unconditionally from `thm_special_of_le_mul_card`.
2. `thm_special_of_le_mul_card` and `thm_special` (`thm:special`): for `s ≥ 3` and appropriate
   evaluation points, the folded Reed-Solomon code is `(1 / 2 - s * R / (s - 2), 2, 3)`
   list-recoverable, proved via table-agreement hypergraph double counting over 3-vertex subsets
   and `false_of_hypergraphWeight_ge_frs`.
3. `zmod_seven_frs_special_listRecoverable_witness`: a non-vacuity witness over `ZMod 7`.
-/

namespace Papers.arxiv_2408_15925

public section

open InformationTheory Polynomial

/-! ### Tightness for `(ℓ, L) = (2, 3)` (`thm:special`) -/

section SpecialCase

private lemma two_mul_weight_le_sum_erase {V : Type*} [DecidableEq V]
    {S e : Finset V} (hS : S.card = 4) (heS : e ⊆ S) :
    2 * (e.card - 1) ≤ ∑ x ∈ S, ((e.erase x).card - 1) := by
  have hsplit : ∑ x ∈ S, ((e.erase x).card - 1) =
      (∑ x ∈ e, ((e.erase x).card - 1)) + ∑ x ∈ S \ e, ((e.erase x).card - 1) := by
    rw [← Finset.sum_sdiff heS]
    ring
  have h1 : ∑ x ∈ e, ((e.erase x).card - 1) = e.card * (e.card - 2) := by
    have hpt : ∀ x ∈ e, (e.erase x).card - 1 = e.card - 2 := fun x hx ↦ by
      rw [Finset.card_erase_of_mem hx]
      omega
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul]
  have h2 : ∑ x ∈ S \ e, ((e.erase x).card - 1) = (4 - e.card) * (e.card - 1) := by
    have hpt : ∀ x ∈ S \ e, (e.erase x).card - 1 = e.card - 1 := fun x hx ↦ by
      rw [Finset.erase_eq_of_notMem (Finset.mem_sdiff.mp hx).2]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, Finset.card_sdiff_of_subset heS, hS,
      smul_eq_mul]
  rw [hsplit, h1, h2]
  have hle : e.card ≤ 4 := (Finset.card_le_card heS).trans_eq hS
  interval_cases e.card <;> decide

/-- **Theorem 1.8 / Theorem 3.5 (`thm:special`)**: For `s ≥ 3`, `1 ≤ k ≤ s * Fintype.card ι`,
multiplicative generator `γ` of `Fˣ`, and appropriate evaluation points `α : ι → F`, the folded
Reed-Solomon code is `(1 / 2 - s * R / (s - 2), 2, 3)`-list-recoverable. -/
theorem thm_special_of_le_mul_card {ι F : Type*}
    [Field F] [Finite F] [Fintype ι] [Nonempty ι] [DecidableEq F]
    {s k : ℕ} {γ : Fˣ} {α : ι → F}
    (hs : 3 ≤ s) (hk1 : 1 ≤ k) (hk : k ≤ s * Fintype.card ι)
    (hγ : Subgroup.zpowers γ = ⊤) (hα : IsAppropriateEvalPoints s (γ : F) α) :
    let R : ℝ := (k : ℝ) / ((s * Fintype.card ι : ℕ) : ℝ)
    IsListRecoverable (foldedReedSolomonCode s (γ : F) α k : Set (ι → Fin s → F))
      (1 / 2 - (s : ℝ) * R / ((s - 2 : ℕ) : ℝ)) 2 3 := by
  let _ := Fintype.ofFinite F
  dsimp only
  set n : ℕ := Fintype.card ι
  set R : ℝ := (k : ℝ) / ((s * n : ℕ) : ℝ)
  set ρ : ℝ := 1 / 2 - (s : ℝ) * R / ((s - 2 : ℕ) : ℝ)
  rw [isListRecoverable_iff_ncard]
  intro S hS
  by_contra hnot
  push Not at hnot
  have hfin : ((foldedReedSolomonCode s (γ : F) α k : Set (ι → Fin s → F)) ∩
      listRecoveryBall ρ S).Finite := Set.toFinite _
  have h4le : 4 ≤ hfin.toFinset.card := by
    rw [← Set.ncard_eq_toFinset_card _ hfin]
    omega
  obtain ⟨T, hThfin, hTcard⟩ := Finset.exists_subset_card_eq h4le
  have hTB : (T : Set (ι → Fin s → F)) ⊆
      (foldedReedSolomonCode s (γ : F) α k : Set (ι → Fin s → F)) ∩ listRecoveryBall ρ S :=
    fun _ hx ↦ hfin.mem_toFinset.mp (hThfin hx)
  let enc := foldedReedSolomonEncodingEquiv hα hk
  let V : Finset (Polynomial.degreeLT F k) :=
    T.attach.image fun x ↦ enc.symm ⟨x.1, (hTB x.2).1⟩
  have hV_inj : Function.Injective fun x : T ↦ enc.symm ⟨x.1, (hTB x.2).1⟩ := by
    intro x₁ x₂ h
    have heq : (⟨x₁.1, (hTB x₁.2).1⟩ : foldedReedSolomonCode s (γ : F) α k) =
        ⟨x₂.1, (hTB x₂.2).1⟩ := enc.symm.injective h
    exact Subtype.ext (congrArg (fun z : foldedReedSolomonCode s (γ : F) α k ↦ (z : ι → Fin s → F))
      heq)
  have hVcard : V.card = 4 := by
    dsimp only [V]
    rw [Finset.card_image_of_injective _ hV_inj, Finset.card_attach, hTcard]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs2_pos : (0 : ℝ) < ((s - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h_agr_v : ∀ v ∈ V, (n : ℝ) / 2 + (k : ℝ) / ((s - 2 : ℕ) : ℝ) ≤
      ((agreementFinset (frsEvalLinearMap s (γ : F) α k v) S).card : ℝ) := by
    intro v hv
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv
    have hxB := (hTB x.2).2
    rw [mem_listRecoveryBall] at hxB
    have hval : frsEvalLinearMap s (γ : F) α k (enc.symm ⟨x.1, (hTB x.2).1⟩) = x.1 :=
      frsEvalLinearMap_foldedReedSolomonEncodingEquiv_symm hα hk ⟨x.1, (hTB x.2).1⟩
    rw [hval]
    have hlhs : (1 - ρ) * (n : ℝ) = (n : ℝ) / 2 + (k : ℝ) / ((s - 2 : ℕ) : ℝ) := by
      dsimp only [ρ, R]
      rw [Nat.cast_mul]
      field_simp
      ring
    linarith
  let tableEdge (i : ι) (a : Fin s → F) : Finset (Polynomial.degreeLT F k) :=
    V.filter fun v ↦ frsEvalLinearMap s (γ : F) α k v i = a
  have htable_sub : ∀ i a, tableEdge i a ⊆ V := fun _ _ ↦ Finset.filter_subset _ _
  have hsum_agr :
      ∑ v ∈ V, (agreementFinset (frsEvalLinearMap s (γ : F) α k v) S).card =
        ∑ i : ι, ∑ a ∈ S i, (tableEdge i a).card := by
    have hpt : ∀ v ∈ V,
        (agreementFinset (frsEvalLinearMap s (γ : F) α k v) S).card =
          ∑ i : ι, ∑ a ∈ S i, if frsEvalLinearMap s (γ : F) α k v i = a then 1 else 0 := by
      intro v _
      rw [agreementFinset_def, Finset.card_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      classical
      rw [Finset.sum_ite_eq]
    rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp only [tableEdge]
    rw [Finset.card_filter]
  let W : ℕ := ∑ i : ι, ∑ a ∈ S i, hyperedgeWeight (tableEdge i a)
  have hW_add :
      ∑ i : ι, ∑ a ∈ S i, (tableEdge i a).card ≤ W + 2 * n := by
    calc
      ∑ i : ι, ∑ a ∈ S i, (tableEdge i a).card
          ≤ ∑ i : ι, ∑ a ∈ S i, (hyperedgeWeight (tableEdge i a) + 1) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun a _ ↦
              card_le_hyperedgeWeight_add_one _
      _ = W + ∑ i : ι, ∑ _a ∈ S i, (1 : ℕ) := by
          simp_rw [Finset.sum_add_distrib, W]
      _ = W + 2 * n := by
          congr 1
          have h2 : ∀ i : ι, (∑ _a ∈ S i, (1 : ℕ)) = 2 := fun i ↦ by
            simp [hS i]
          simp [h2, mul_comm, n]
  have hsum_lbR : 2 * (n : ℝ) + 4 * (k : ℝ) / ((s - 2 : ℕ) : ℝ) ≤
      ∑ v ∈ V, ((agreementFinset (frsEvalLinearMap s (γ : F) α k v) S).card : ℝ) := by
    calc
      2 * (n : ℝ) + 4 * (k : ℝ) / ((s - 2 : ℕ) : ℝ)
          = ∑ _v ∈ V, ((n : ℝ) / 2 + (k : ℝ) / ((s - 2 : ℕ) : ℝ)) := by
            rw [Finset.sum_const, hVcard, nsmul_eq_mul]
            ring
      _ ≤ ∑ v ∈ V, ((agreementFinset (frsEvalLinearMap s (γ : F) α k v) S).card : ℝ) :=
          Finset.sum_le_sum fun v hv ↦ h_agr_v v hv
  have hW_lb : 4 * (k : ℝ) / ((s - 2 : ℕ) : ℝ) ≤ (W : ℝ) := by
    have hcast :
        (∑ v ∈ V, ((agreementFinset (frsEvalLinearMap s (γ : F) α k v) S).card : ℝ)) ≤
          (W : ℝ) + 2 * (n : ℝ) := by
      have hnat : ∑ v ∈ V, (agreementFinset (frsEvalLinearMap s (γ : F) α k v) S).card ≤
          W + 2 * n := by
        rw [hsum_agr]
        exact hW_add
      exact_mod_cast hnat
    linarith
  have hdouble :
      2 * W ≤ ∑ x ∈ V, ∑ i : ι, ∑ a ∈ S i, hyperedgeWeight ((tableEdge i a).erase x) := by
    calc
      2 * W = ∑ i : ι, ∑ a ∈ S i, 2 * hyperedgeWeight (tableEdge i a) := by
          simp only [W, Finset.mul_sum]
      _ ≤ ∑ i : ι, ∑ a ∈ S i, ∑ x ∈ V, hyperedgeWeight ((tableEdge i a).erase x) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun a _ ↦ ?_
          simp only [hyperedgeWeight_def]
          exact two_mul_weight_le_sum_erase hVcard (htable_sub i a)
      _ = ∑ x ∈ V, ∑ i : ι, ∑ a ∈ S i, hyperedgeWeight ((tableEdge i a).erase x) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
  have hdoubleR : 8 * (k : ℝ) / ((s - 2 : ℕ) : ℝ) ≤
      ∑ x ∈ V, ∑ i : ι, ∑ a ∈ S i, (hyperedgeWeight ((tableEdge i a).erase x) : ℝ) := by
    have hcast : (2 * W : ℝ) ≤
        ∑ x ∈ V, ∑ i : ι, ∑ a ∈ S i, (hyperedgeWeight ((tableEdge i a).erase x) : ℝ) := by
      exact_mod_cast hdouble
    have hmul2 : 8 * (k : ℝ) / ((s - 2 : ℕ) : ℝ) =
        2 * (4 * (k : ℝ) / ((s - 2 : ℕ) : ℝ)) := by ring
    linarith
  have hex_x : ∃ x ∈ V, 2 * (k : ℝ) / ((s - 2 : ℕ) : ℝ) ≤
      ∑ i : ι, ∑ a ∈ S i, (hyperedgeWeight ((tableEdge i a).erase x) : ℝ) := by
    by_contra hnone
    push Not at hnone
    have hsum_lt :
        ∑ x ∈ V, ∑ i : ι, ∑ a ∈ S i, (hyperedgeWeight ((tableEdge i a).erase x) : ℝ) <
          ∑ _x ∈ V, (2 * (k : ℝ) / ((s - 2 : ℕ) : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega : 0 < V.card)) hnone
    have hrhs : ∑ _x ∈ V, (2 * (k : ℝ) / ((s - 2 : ℕ) : ℝ)) =
        8 * (k : ℝ) / ((s - 2 : ℕ) : ℝ) := by
      rw [Finset.sum_const, hVcard, nsmul_eq_mul]
      ring
    linarith
  obtain ⟨x₀, hx₀V, hx₀_wt⟩ := hex_x
  let V₃ : Finset (Polynomial.degreeLT F k) := V.erase x₀
  have hV₃_card : V₃.card = 3 := by
    rw [Finset.card_erase_of_mem hx₀V, hVcard]
  have ha_pair : ∀ i : ι, ∃ p : (Fin s → F) × (Fin s → F), p.1 ≠ p.2 ∧ S i = {p.1, p.2} := by
    intro i
    obtain ⟨a₁, a₂, hne, hSi⟩ := Finset.card_eq_two.mp (hS i)
    exact ⟨(a₁, a₂), hne, hSi⟩
  choose pair hp_ne hp_eq using ha_pair
  let y' : ι → Fin s → F := fun i ↦
    let a₁ := (pair i).1
    let a₂ := (pair i).2
    if ((tableEdge i a₁).erase x₀).card ≥ ((tableEdge i a₂).erase x₀).card then a₁ else a₂
  have hwt_match : ∀ i : ι,
      ∑ a ∈ S i, hyperedgeWeight ((tableEdge i a).erase x₀) =
        hyperedgeWeight (agreementEdge (frsEvalLinearMap s (γ : F) α k) y' V₃ i) := by
    intro i
    set a₁ := (pair i).1
    set a₂ := (pair i).2
    have hne : a₁ ≠ a₂ := hp_ne i
    have hSi : S i = {a₁, a₂} := hp_eq i
    rw [hSi, Finset.sum_pair hne]
    let e₁ : Finset (Polynomial.degreeLT F k) := (tableEdge i a₁).erase x₀
    let e₂ : Finset (Polynomial.degreeLT F k) := (tableEdge i a₂).erase x₀
    have he₁_sub : e₁ ⊆ V₃ := Finset.erase_subset_erase x₀ (htable_sub i a₁)
    have he₂_sub : e₂ ⊆ V₃ := Finset.erase_subset_erase x₀ (htable_sub i a₂)
    have hdisj : Disjoint e₁ e₂ := by
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      have hv1' := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv₁)).2
      have hv2' := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv₂)).2
      exact hne (hv1'.symm.trans hv2')
    have hsum_le3 : e₁.card + e₂.card ≤ 3 := by
      rw [← Finset.card_union_of_disjoint hdisj, ← hV₃_card]
      exact Finset.card_le_card (Finset.union_subset he₁_sub he₂_sub)
    have he_y'1 : e₁.card ≥ e₂.card →
        agreementEdge (frsEvalLinearMap s (γ : F) α k) y' V₃ i = e₁ := by
      intro hge
      ext v
      have hy' : y' i = a₁ := ite_eq_left_iff.mpr fun h ↦ absurd hge h
      simp only [mem_agreementEdge, Finset.mem_erase, tableEdge, Finset.mem_filter, hy', V₃, e₁]
      tauto
    have he_y'2 : ¬ e₁.card ≥ e₂.card →
        agreementEdge (frsEvalLinearMap s (γ : F) α k) y' V₃ i = e₂ := by
      intro hlt
      ext v
      have hy' : y' i = a₂ := ite_eq_right_iff.mpr fun h ↦ absurd h hlt
      simp only [mem_agreementEdge, Finset.mem_erase, tableEdge, Finset.mem_filter, hy', V₃, e₂]
      tauto
    by_cases hge : e₁.card ≥ e₂.card
    · have he₂_le1 : e₂.card ≤ 1 := by omega
      rw [he_y'1 hge, hyperedgeWeight_eq_zero_of_card_le_one he₂_le1, add_zero]
    · have he₁_le1 : e₁.card ≤ 1 := by omega
      rw [he_y'2 hge, hyperedgeWeight_eq_zero_of_card_le_one he₁_le1, zero_add]
  have hwt_V₃ :
      ((V₃.card - 1 : ℕ) : ℝ) * (k : ℝ) / ((s + 2 - V₃.card : ℕ) : ℝ) ≤
        (hypergraphWeight (agreementEdge (frsEvalLinearMap s (γ : F) α k) y' V₃) : ℝ) := by
    have hsum_eq :
        (hypergraphWeight (agreementEdge (frsEvalLinearMap s (γ : F) α k) y' V₃) : ℝ) =
          ∑ i : ι, ∑ a ∈ S i, (hyperedgeWeight ((tableEdge i a).erase x₀) : ℝ) := by
      rw [hypergraphWeight_def]
      push_cast
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact_mod_cast (hwt_match i).symm
    rw [hsum_eq, hV₃_card]
    have hsub2 : ((3 - 1 : ℕ) : ℝ) = 2 := by norm_num
    have hden_le : ((s - 2 : ℕ) : ℝ) ≤ ((s + 2 - 3 : ℕ) : ℝ) := by
      have hs2 : 2 ≤ s := le_trans (by decide) hs
      have hs_add : s - 2 + 3 ≤ s + 2 := by
        calc
          s - 2 + 3 = s - 2 + 2 + 1 := rfl
          _ = s + 1 := by rw [Nat.sub_add_cancel hs2]
          _ ≤ s + 2 := Nat.add_le_add_left (by decide) s
      exact_mod_cast Nat.le_sub_of_add_le hs_add
    have hfrac : 2 * (k : ℝ) / ((s + 2 - 3 : ℕ) : ℝ) ≤ 2 * (k : ℝ) / ((s - 2 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hs2_pos hden_le
    rw [hsub2]
    exact hfrac.trans hx₀_wt
  have hkF : k < Fintype.card F :=
    hk.trans_lt (hα.mul_card_lt_card (by omega : 2 ≤ s) (Units.ne_zero γ))
  exact false_of_hypergraphWeight_ge_frs (injective_pow_of_zpowers_eq_top hγ hkF) hα y'
    (by omega : 2 ≤ V₃.card) (by omega : V₃.card ≤ s + 1) hwt_V₃

/-- **Theorem 1.8 / Theorem 3.5 (`thm:special`)**: For `s ≥ 3`, `1 ≤ k ≤ Fintype.card ι`,
multiplicative generator `γ` of `Fˣ`, and appropriate evaluation points `α : ι → F`, the folded
Reed-Solomon code is `(1 / 2 - s * R / (s - 2), 2, 3)`-list-recoverable. -/
theorem thm_special {ι F : Type*}
    [Field F] [Finite F] [Fintype ι] [Nonempty ι] [DecidableEq F]
    {s k : ℕ} {γ : Fˣ} {α : ι → F}
    (hs : 3 ≤ s) (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι)
    (hγ : Subgroup.zpowers γ = ⊤) (hα : IsAppropriateEvalPoints s (γ : F) α) :
    let R : ℝ := (k : ℝ) / ((s * Fintype.card ι : ℕ) : ℝ)
    IsListRecoverable (foldedReedSolomonCode s (γ : F) α k : Set (ι → Fin s → F))
      (1 / 2 - (s : ℝ) * R / ((s - 2 : ℕ) : ℝ)) 2 3 :=
  thm_special_of_le_mul_card hs hk1 (hk.trans (Nat.le_mul_of_pos_left _ (by omega))) hγ hα

/-- Unconditional verification of `InformationTheory.TightListRecoveryConjecture` (`conj:tight`)
in the case `(ℓ, a, L) = (2, 2, 3)` directly from `thm_special_of_le_mul_card`. -/
theorem conj_tight_two_three.{u, v} {ε R : ℝ} (hε : 0 < ε)
    (hR : R ≤ ((2 : ℝ) - 1) / (2 : ℝ)) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {s : ℕ}, C ≤ s →
      ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ {ι : Type u} {F : Type v}
        [Field F] [Finite F] [Fintype ι] [DecidableEq F]
        {k : ℕ} {γ : Fˣ} {α : ι → F},
        N₀ ≤ Fintype.card ι → ((2 : ℝ)) ≤ ((k : ℝ) - 1) / (s : ℝ) →
        (k : ℝ) / ((s * Fintype.card ι : ℕ) : ℝ) = R →
        Subgroup.zpowers γ = ⊤ → IsAppropriateEvalPoints s (γ : F) α →
        let ρ : ℝ :=
          (((3 : ℝ) + 1 - (2 : ℝ)) / ((3 : ℝ) + 1)) * (1 - (2 : ℝ) * R / ((2 : ℝ) - 1))
        IsListRecoverable (foldedReedSolomonCode s (γ : F) α k : Set (ι → Fin s → F))
          (ρ - ε) 2 3 := by
  obtain ⟨C₀, hC₀⟩ := exists_nat_gt (1 / ε)
  refine ⟨C₀ + 3, by omega, fun {s} hs ↦ ⟨1, le_rfl, ?_⟩⟩
  intro ι F _ _ _ _ k γ α hn hka hrate hγ hα
  dsimp only
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨hk_ge, hk_lt, -⟩ :=
    tightListRecoveryConjecture_pos_rate_of_params (by omega : 1 ≤ s) hn (by omega : 2 ≤ 2)
      hR hka hrate
  have hsp :=
    thm_special_of_le_mul_card (by omega : 3 ≤ s) (by omega : 1 ≤ k) hk_lt.le hγ hα
  have hcast : ((s - 2 : ℕ) : ℝ) = (s : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have hs2_pos : (0 : ℝ) < (s : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 3 ≤ s)
    linarith
  have hC₀_le : (C₀ : ℝ) < (s : ℝ) - 2 := by
    have hlt : C₀ < s - 2 := by omega
    have hltR : (C₀ : ℝ) < ((s - 2 : ℕ) : ℝ) := by exact_mod_cast hlt
    linarith
  have hinv_lt : 1 / ((s : ℝ) - 2) < ε := by
    rw [div_lt_iff₀ hs2_pos]
    have h1 : 1 < (C₀ : ℝ) * ε := (div_lt_iff₀ hε).mp hC₀
    nlinarith
  have h2R_le : 2 * R ≤ 1 := by linarith
  have hterm_le : 2 * R / ((s : ℝ) - 2) ≤ 1 / ((s : ℝ) - 2) :=
    div_le_div_of_nonneg_right h2R_le hs2_pos.le
  have hrad_le :
      (((3 : ℝ) + 1 - (2 : ℝ)) / ((3 : ℝ) + 1)) * (1 - (2 : ℝ) * R / ((2 : ℝ) - 1)) - ε ≤
        1 / 2 - (s : ℝ) * ((k : ℝ) / ((s * Fintype.card ι : ℕ) : ℝ)) / ((s - 2 : ℕ) : ℝ) := by
    rw [hrate, hcast]
    have hdiff :
        (1 / 2 - (s : ℝ) * R / ((s : ℝ) - 2)) -
            ((((3 : ℝ) + 1 - (2 : ℝ)) / ((3 : ℝ) + 1)) * (1 - (2 : ℝ) * R / ((2 : ℝ) - 1)) - ε) =
          ε - 2 * R / ((s : ℝ) - 2) := by
      field_simp [hs2_pos.ne']
      ring
    linarith
  exact hsp.mono_radius hrad_le

end SpecialCase

/-! ### Concrete non-vacuity witness for `thm_special` over `ZMod 7` -/

section ConcreteWitness

local instance instFactPrimeSevenLR : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Non-vacuity witness for `thm_special`: over `ZMod 7` with `s = 3`, generator `γ = 3`,
evaluation points `![1, 6]` (`n = 2`), and dimension `k = 1` (`R = 1 / 6`), the folded
Reed-Solomon code is `(0, 2, 3)`-list-recoverable. -/
theorem zmod_seven_frs_special_listRecoverable_witness :
    IsListRecoverable
      (foldedReedSolomonCode 3 (3 : ZMod 7) (![1, 6] : Fin 2 → ZMod 7) 1 :
        Set (Fin 2 → Fin 3 → ZMod 7)) 0 2 3 := by
  let γ : (ZMod 7)ˣ := Units.mkOfMulEqOne 3 5 rfl
  have hγ : Subgroup.zpowers γ = ⊤ := by
    rw [Subgroup.eq_top_iff']
    intro u
    have hpow : u ∈ ({1, γ, γ ^ 2, γ ^ 3, γ ^ 4, γ ^ 5} : Finset (ZMod 7)ˣ) := by
      have h6 : (Finset.univ : Finset (ZMod 7)ˣ).card = 6 := by decide
      have hc : ({1, γ, γ ^ 2, γ ^ 3, γ ^ 4, γ ^ 5} : Finset (ZMod 7)ˣ).card = 6 := by decide
      exact Finset.eq_univ_of_card _ (hc.trans h6.symm) ▸ Finset.mem_univ u
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpow
    rcases hpow with rfl | rfl | rfl | rfl | rfl | rfl
    · exact one_mem _
    · exact Subgroup.mem_zpowers γ
    · exact pow_mem (Subgroup.mem_zpowers γ) 2
    · exact pow_mem (Subgroup.mem_zpowers γ) 3
    · exact pow_mem (Subgroup.mem_zpowers γ) 4
    · exact pow_mem (Subgroup.mem_zpowers γ) 5
  have hα : IsAppropriateEvalPoints 3 (γ : ZMod 7) (![1, 6] : Fin 2 → ZMod 7) := by
    rw [isAppropriateEvalPoints_iff]
    intro i₁ i₂ j₁ j₂ h
    revert h
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> decide
  have hsp := thm_special (s := 3) (k := 1) (γ := γ) (α := ![1, 6])
    (by omega) (by omega) (by decide) hγ hα
  have hγ3 : (γ : ZMod 7) = 3 := rfl
  have hrad :
      (1 : ℝ) / 2 - ((3 : ℕ) : ℝ) *
          (((1 : ℕ) : ℝ) / ((3 * Fintype.card (Fin 2) : ℕ) : ℝ)) /
          ((3 - 2 : ℕ) : ℝ) = 0 := by
    norm_num
  rw [← hγ3, ← hrad]
  exact hsp

end ConcreteWitness

end

end Papers.arxiv_2408_15925
