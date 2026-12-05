module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. S. Podkorytov, "Homotopy similarity of
   maps. Maps of the circle", arXiv:2406.02526, https://arxiv.org/abs/2406.02526. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_02526.FactorBases

import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Adapted Mal'cev Filtration and Basis of the Free Nilpotent Group

This module constructs the adapted Mal'cev filtration, basis, coordinate bijections $\beta^j$,
leading-part linear independence, and dual coordinate functionals of §7 of Part II of
S. S. Podkorytov, *Homotopy similarity of maps. Maps of the circle* (`arXiv:2406.02526`), under
standard Lean axioms.

## Main declarations

- `malcevRank`, `malcevWeight`, `malcevFiltration`, `malcevBasisElem`: refined normal cyclic
  filtration $\mathscr{N} = \mathscr{N}^0 \supseteq \cdots \supseteq \mathscr{N}^q = 1$, weights
  $1 \le s_0 \le \cdots \le s_{q-1} \le r$ starting with $n$ ones, and basis elements
  $b_j \in \mathscr{N}^j$ starting with $\bar{Z}_i$ (`malcevBasisElem_gen`).
- `malcevTailCoord`: bijective tail-coordinate map $\beta^j : \mathbb{Z}^{q-j} \to \mathscr{N}^j$.
- `linearIndependent_malcevBasis_leadingPart`, `exists_dual_functional_malcevBasis`:
  $\mathbb{Q}$-linear independence of the graded leading parts $\sigma^{(s_j)}(\bar{b}_j)$ and
  existence of dual coordinate functionals
  $\phi_j : \boldsymbol{A}_{s_j} \to_{\mathbb{Q}} \mathbb{Q}$.

## Source correspondence

- §7 of `sim-1.tex` (lines 1243–1306, 1384–1392).

## Formalization Notes

None.
-/

@[expose] public section

open Subgroup
open scoped commutatorElement

namespace Papers.arxiv_2406_02526

/-! ### 1. Adapted Mal'cev Filtration, Weights, and Basis Elements -/

section MalcevFiltration

/-- Total Mal'cev rank $q = \sum_{s=1}^r \dim(\mathscr{N}^{(s)}/\mathscr{N}^{(s+1)})$ of
$\mathscr{N} = \mathscr{F}/\gamma^{r+1}\mathscr{F}$. -/
noncomputable def malcevRank (n r : ℕ) : ℕ :=
  ∑ s ∈ Finset.Icc 1 r, factorBasisDim n r s

/-- Block starting offset $\sum_{1 \le t < s} \dim(\mathscr{N}^{(t)}/\mathscr{N}^{(t+1)})$. -/
noncomputable def malcevBlockOffset (n r s : ℕ) : ℕ :=
  ∑ t ∈ Finset.Ico 1 s, factorBasisDim n r t

private lemma malcevBlockOffset_one (n r : ℕ) : malcevBlockOffset n r 1 = 0 := by
  simp [malcevBlockOffset]

private lemma malcevBlockOffset_two (n r : ℕ) (hr1 : 1 ≤ r) :
    malcevBlockOffset n r 2 = n := by
  rw [malcevBlockOffset, show Finset.Ico 1 2 = {1} from rfl, Finset.sum_singleton,
    factorBasisDim_one n r hr1]

private lemma malcevBlockOffset_succ {n r s : ℕ} (hs1 : 1 ≤ s) :
    malcevBlockOffset n r (s + 1) = malcevBlockOffset n r s + factorBasisDim n r s := by
  rw [malcevBlockOffset, malcevBlockOffset, Finset.sum_Ico_succ_top hs1]

private lemma malcevBlockOffset_succ_rank (n r : ℕ) :
    malcevBlockOffset n r (r + 1) = malcevRank n r := by
  rw [malcevBlockOffset, malcevRank, Finset.Ico_add_one_right_eq_Icc]

private lemma malcevBlockOffset_mono (n r : ℕ) : Monotone (malcevBlockOffset n r) := by
  intro a b hab
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hab)
    (fun _ _ _ ↦ Nat.zero_le _)

private lemma malcevBlockOffset_le_rank {n r s : ℕ} (hs : s ≤ r + 1) :
    malcevBlockOffset n r s ≤ malcevRank n r := by
  rw [← malcevBlockOffset_succ_rank]; exact malcevBlockOffset_mono n r hs

/-- Every Mal'cev index $j < q$ lies in a unique block $1 \le s \le r$. -/
theorem exists_malcevBlock {n r : ℕ} (j : Fin (malcevRank n r)) :
    ∃ s ∈ Finset.Icc 1 r,
      malcevBlockOffset n r s ≤ j.val ∧ j.val < malcevBlockOffset n r (s + 1) := by
  have hj_lt : j.val < malcevBlockOffset n r (r + 1) := by
    rw [malcevBlockOffset_succ_rank]; exact j.isLt
  have hj_ge : malcevBlockOffset n r 1 ≤ j.val := by rw [malcevBlockOffset_one]; exact Nat.zero_le _
  let S := (Finset.Icc 1 r).filter fun s ↦ malcevBlockOffset n r s ≤ j.val
  have hS_ne : S.Nonempty := by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · rw [malcevBlockOffset, Finset.Ico_self, Finset.sum_empty] at hj_lt; omega
    · exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hr⟩, hj_ge⟩⟩
  let s := S.max' hS_ne
  have hs_mem := Finset.mem_filter.mp (Finset.max'_mem S hS_ne)
  refine ⟨s, hs_mem.1, hs_mem.2, ?_⟩
  by_contra hnot; push Not at hnot
  rcases eq_or_lt_of_le (Finset.mem_Icc.mp hs_mem.1).2 with hsr | hsr
  · have hnot' : malcevBlockOffset n r (r + 1) ≤ j.val := by
      have hsr' : s = r := hsr
      change malcevBlockOffset n r (s + 1) ≤ j.val at hnot
      rwa [hsr'] at hnot
    exact absurd hj_lt (not_lt_of_ge hnot')
  · have hs1_mem : s + 1 ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hs_mem.1).1; omega, hsr⟩, hnot⟩
    have hle := Finset.le_max' S (s + 1) hs1_mem
    omega

/-- Weight $s_j \in \{1, \dots, r\}$ of the $j$-th Mal'cev basis element ($0 \le j < q$). -/
noncomputable def malcevWeight (n r : ℕ) (j : Fin (malcevRank n r)) : ℕ :=
  Classical.choose (exists_malcevBlock j)

theorem malcevWeight_spec {n r : ℕ} (j : Fin (malcevRank n r)) :
    malcevWeight n r j ∈ Finset.Icc 1 r ∧
      malcevBlockOffset n r (malcevWeight n r j) ≤ j.val ∧
      j.val < malcevBlockOffset n r (malcevWeight n r j + 1) :=
  Classical.choose_spec (exists_malcevBlock j)

theorem malcevWeight_mem_Icc {n r : ℕ} (j : Fin (malcevRank n r)) :
    1 ≤ malcevWeight n r j ∧ malcevWeight n r j ≤ r :=
  Finset.mem_Icc.mp (malcevWeight_spec j).1

theorem malcevWeight_mono {n r : ℕ} : Monotone (malcevWeight n r) := by
  intro j₁ j₂ hj
  by_contra hlt; push Not at hlt
  have h1 := malcevWeight_spec j₁
  have h2 := malcevWeight_spec j₂
  have hoff := malcevBlockOffset_mono n r (by omega : malcevWeight n r j₂ + 1 ≤ malcevWeight n r j₁)
  omega

theorem malcevWeight_eq_iff {n r s : ℕ} (_ : s ∈ Finset.Icc 1 r)
    (j : Fin (malcevRank n r)) :
    malcevWeight n r j = s ↔
      malcevBlockOffset n r s ≤ j.val ∧ j.val < malcevBlockOffset n r (s + 1) := by
  refine ⟨fun heq ↦ heq ▸ (malcevWeight_spec j).2, fun ⟨hle, hlt⟩ ↦ ?_⟩
  have hspec := malcevWeight_spec j
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt_w | hgt_w
  · have := malcevBlockOffset_mono n r (by omega : malcevWeight n r j + 1 ≤ s); omega
  · have := malcevBlockOffset_mono n r (by omega : s + 1 ≤ malcevWeight n r j); omega

theorem malcevRank_ge_of_pos {n r : ℕ} (hr1 : 1 ≤ r) : n ≤ malcevRank n r := by
  have := malcevBlockOffset_le_rank (n := n) (r := r) (s := 2) (by omega)
  rwa [malcevBlockOffset_two n r hr1] at this

theorem malcevWeight_of_lt {n r : ℕ} (hr1 : 1 ≤ r) (i : Fin n) :
    malcevWeight n r ⟨i.val, lt_of_lt_of_le i.isLt (malcevRank_ge_of_pos hr1)⟩ = 1 :=
  (malcevWeight_eq_iff (Finset.mem_Icc.mpr ⟨le_rfl, hr1⟩) _).mpr
    ⟨by rw [malcevBlockOffset_one]; exact Nat.zero_le _,
      by rw [malcevBlockOffset_two n r hr1]; exact i.isLt⟩

/-- Adapted Mal'cev basis element $b_j \in \mathscr{N}^{(s_j)}$ for $j < q$. -/
noncomputable def malcevBasisElem (n r : ℕ) (j : Fin (malcevRank n r)) : FreeNilpotentGroup n r :=
  let s := malcevWeight n r j
  have hs := malcevWeight_mem_Icc j
  have hspec := malcevWeight_spec j
  have hlt : j.val - malcevBlockOffset n r s < factorBasisDim n r s := by
    have h2 := hspec.2.2
    rw [malcevBlockOffset_succ hs.1] at h2
    exact Nat.sub_lt_left_of_lt_add hspec.2.1 h2
  (factorBasisElem n r s hs.1 ⟨j.val - malcevBlockOffset n r s, hlt⟩).1

theorem malcevBasisElem_mem_lcs (n r : ℕ) (j : Fin (malcevRank n r)) :
    malcevBasisElem n r j ∈ freeNilpotentLCS n r (malcevWeight n r j) :=
  (factorBasisElem n r (malcevWeight n r j) (malcevWeight_mem_Icc j).1 _).2

theorem malcevBasisElem_gen {n r : ℕ} (hr1 : 1 ≤ r) (i : Fin n) :
    malcevBasisElem n r ⟨i.val, lt_of_lt_of_le i.isLt (malcevRank_ge_of_pos hr1)⟩ =
      freeNilpotentGen n r i := by
  let j : Fin (malcevRank n r) := ⟨i.val, lt_of_lt_of_le i.isLt (malcevRank_ge_of_pos hr1)⟩
  have hw : malcevWeight n r j = 1 := malcevWeight_of_lt hr1 i
  dsimp only [malcevBasisElem]
  have hidx : ∀ (s : ℕ) (hs1 : 1 ≤ s) (hs : s = 1)
      (hlt : j.val - malcevBlockOffset n r s < factorBasisDim n r s),
      (factorBasisElem n r s hs1 ⟨j.val - malcevBlockOffset n r s, hlt⟩).1 =
        freeNilpotentGen n r i := by
    rintro _ _ rfl hlt
    rw [← factorBasisElem_one_eq n r hr1 i]
    congr 2
  exact hidx (malcevWeight n r j) (malcevWeight_mem_Icc j).1 hw _

/-- The adapted normal Mal'cev filtration $\mathscr{N} = \mathscr{N}^0 \supseteq \cdots \supseteq
\mathscr{N}^q = 1$. -/
noncomputable def malcevFiltration (n r j : ℕ) : Subgroup (FreeNilpotentGroup n r) :=
  if hjr : j < malcevRank n r then
    let j₀ : Fin (malcevRank n r) := ⟨j, hjr⟩
    let s := malcevWeight n r j₀
    let rem : Set (FreeNilpotentGroup n r) :=
      {g | ∃ k : Fin (malcevRank n r), j ≤ k.val ∧ malcevWeight n r k = s ∧
        g = malcevBasisElem n r k}
    freeNilpotentLCS n r (s + 1) ⊔ Subgroup.closure rem
  else ⊥

theorem malcevFiltration_ge (n r : ℕ) {j : ℕ} (hj : malcevRank n r ≤ j) :
    malcevFiltration n r j = ⊥ := by
  rw [malcevFiltration, dite_eq_right_iff.mpr fun h ↦ (not_lt_of_ge hj h).elim]

private lemma malcevFiltration_eq_of_lt {n r j : ℕ} (hj : j < malcevRank n r) :
    malcevFiltration n r j =
      freeNilpotentLCS n r (malcevWeight n r ⟨j, hj⟩ + 1) ⊔
        Subgroup.closure {g | ∃ k : Fin (malcevRank n r),
          j ≤ k.val ∧ malcevWeight n r k = malcevWeight n r ⟨j, hj⟩ ∧
          g = malcevBasisElem n r k} := by
  rw [malcevFiltration, dite_eq_left hj]

theorem malcevFiltration_le_lcs {n r j : ℕ} (hjr : j < malcevRank n r) :
    malcevFiltration n r j ≤ freeNilpotentLCS n r (malcevWeight n r ⟨j, hjr⟩) := by
  rw [malcevFiltration_eq_of_lt hjr]
  refine sup_le (freeNilpotentLCS_antitone n r (Nat.le_succ _)) (Subgroup.closure_le _ |>.2 ?_)
  rintro g ⟨k, _, hwk, rfl⟩
  rw [← hwk]; exact malcevBasisElem_mem_lcs n r k

theorem malcevBasisElem_mem_malcevFiltration (n r : ℕ) (j : Fin (malcevRank n r)) :
    malcevBasisElem n r j ∈ malcevFiltration n r j.val := by
  rw [malcevFiltration_eq_of_lt j.isLt]
  exact Subgroup.mem_sup_right (Subgroup.subset_closure ⟨j, le_rfl, rfl, rfl⟩)

theorem malcevFiltration_antitone (n r : ℕ) : Antitone (malcevFiltration n r) := by
  refine antitone_nat_of_succ_le fun j ↦ ?_
  by_cases hj1 : j + 1 < malcevRank n r
  · have hj : j < malcevRank n r := Nat.lt_of_succ_lt hj1
    let j₀ : Fin (malcevRank n r) := ⟨j, hj⟩
    let j₁ : Fin (malcevRank n r) := ⟨j + 1, hj1⟩
    rcases eq_or_lt_of_le (malcevWeight_mono (Fin.mk_le_mk.mpr (Nat.le_succ j) : j₀ ≤ j₁)) with
        hweq | hwlt
    · rw [malcevFiltration_eq_of_lt hj1, malcevFiltration_eq_of_lt hj, ← hweq]
      refine sup_le le_sup_left (le_trans (Subgroup.closure_mono ?_) le_sup_right)
      rintro g ⟨k, hk, hwk, rfl⟩
      exact ⟨k, Nat.le_of_succ_le hk, hwk, rfl⟩
    · refine (malcevFiltration_le_lcs hj1).trans ?_
      have hle_succ : malcevWeight n r j₀ + 1 ≤ malcevWeight n r j₁ := hwlt
      refine (freeNilpotentLCS_antitone n r hle_succ).trans ?_
      rw [malcevFiltration_eq_of_lt hj]
      exact le_sup_left
  · rw [malcevFiltration_ge n r (not_lt.mp hj1)]
    exact bot_le

instance instNormalMalcevFiltration (n r j : ℕ) : (malcevFiltration n r j).Normal := by
  by_cases hj : j < malcevRank n r
  · refine ⟨fun x hx g ↦ ?_⟩
    let j₀ : Fin (malcevRank n r) := ⟨j, hj⟩
    let s := malcevWeight n r j₀
    have hx_lcs : x ∈ freeNilpotentLCS n r s := malcevFiltration_le_lcs hj hx
    have hcomm : ⁅g, x⁆ ∈ freeNilpotentLCS n r (s + 1) := by
      rw [freeNilpotentLCS_succ_of_pos n r (malcevWeight_mem_Icc j₀).1, Subgroup.commutator_comm]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top g) hx_lcs
    have hcomm_filt : ⁅g, x⁆ ∈ malcevFiltration n r j := by
      rw [malcevFiltration_eq_of_lt hj]
      exact Subgroup.mem_sup_left hcomm
    have hconj : g * x * g⁻¹ = ⁅g, x⁆ * x := by group
    rw [hconj]
    exact mul_mem hcomm_filt hx
  · rw [malcevFiltration_ge n r (not_lt.mp hj)]
    infer_instance

theorem malcevFiltration_zero (n r : ℕ) : malcevFiltration n r 0 = ⊤ := by
  by_cases hq : 0 < malcevRank n r
  · have hr1 : 1 ≤ r := by
      by_contra hr0; push Not at hr0
      have hr0' : r = 0 := by omega
      subst hr0'; simp [malcevRank] at hq
    have hn1 : 1 ≤ n := by
      by_contra hn0; push Not at hn0
      have hn0' : n = 0 := by omega
      subst hn0'
      have hbot : (⊤ : Subgroup (FreeNilpotentGroup 0 r)) = ⊥ := by
        rw [eq_bot_iff]; intro x _
        obtain ⟨w, rfl⟩ := freeNilpotentMk_surjective 0 r x
        refine FreeGroup.induction_on w (by simp) (fun i ↦ Fin.elim0 i)
          (fun i ↦ Fin.elim0 i) (fun a b ha hb ↦ by
            rw [map_mul, Subgroup.mem_bot.mp ha, Subgroup.mem_bot.mp hb, mul_one]; exact one_mem _)
      have hdim0 : ∀ s ∈ Finset.Icc 1 r, factorBasisDim 0 r s = 0 := fun s hs ↦ by
        have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
        let _ : Fact (1 ≤ s) := ⟨hs1⟩
        have hsub_grp : Subsingleton (FreeNilpotentGroup 0 r) :=
          subsingleton_iff.mpr fun a b ↦ by
            have ha := Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_top a)
            have hb := Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_top b)
            rw [ha, hb]
        have _ : Subsingleton (Additive (FreeNilpotentFactor 0 r s)) :=
          ⟨fun x y ↦ Additive.toMul.injective <| by
            obtain ⟨⟨a, ha⟩, rfl⟩ := QuotientGroup.mk_surjective (Additive.toMul x)
            obtain ⟨⟨b, hb⟩, rfl⟩ := QuotientGroup.mk_surjective (Additive.toMul y)
            have hab : a = b := Subsingleton.elim a b
            subst hab; rfl⟩
        rw [factorBasisDim_eq 0 r s hs1]
        exact Module.finrank_zero_of_subsingleton
      have hq0 : malcevRank 0 r = 0 := Finset.sum_eq_zero hdim0
      omega
    have hw0 : malcevWeight n r ⟨0, hq⟩ = 1 := malcevWeight_of_lt hr1 ⟨0, hn1⟩
    rw [eq_top_iff]; intro x _
    have hx_lcs : x ∈ freeNilpotentLCS n r 1 := by simp
    obtain ⟨c, hc⟩ :=
      (freeNilpotentLCS_factor_step_coord (n := n) (r := r) (s := 1) le_rfl x hx_lcs).exists
    let P := (List.ofFn fun i : Fin (factorBasisDim n r 1) ↦
      (factorBasisElem n r 1 le_rfl i).1 ^ c i).prod
    have hP_mem : P ∈ malcevFiltration n r 0 := by
      rw [malcevFiltration_eq_of_lt hq, hw0]
      refine Subgroup.mem_sup_right (Subgroup.list_prod_mem _ fun y hy ↦ ?_)
      rw [List.mem_ofFn] at hy; obtain ⟨i, rfl⟩ := hy
      refine zpow_mem (Subgroup.subset_closure ?_) _
      have hi_lt : malcevBlockOffset n r 1 + i.val < malcevBlockOffset n r 2 := by
        rw [malcevBlockOffset_succ le_rfl]; exact Nat.add_lt_add_left i.isLt _
      have hi_rank : i.val < malcevRank n r := by
        rw [malcevBlockOffset_one, zero_add] at hi_lt
        exact lt_of_lt_of_le hi_lt (malcevBlockOffset_le_rank (by omega))
      have hw_i : malcevWeight n r ⟨i.val, hi_rank⟩ = 1 :=
        (malcevWeight_eq_iff (Finset.mem_Icc.mpr ⟨le_rfl, hr1⟩) _).mpr
          ⟨by rw [malcevBlockOffset_one]; exact Nat.zero_le _,
            by simpa [malcevBlockOffset_one] using hi_lt⟩
      refine ⟨⟨i.val, hi_rank⟩, Nat.zero_le _, hw_i, ?_⟩
      dsimp only [malcevBasisElem]
      have hidx : ∀ (s : ℕ) (hs1 : 1 ≤ s) (hs : s = 1)
          (hlt : i.val - malcevBlockOffset n r s < factorBasisDim n r s),
          (factorBasisElem n r s hs1 ⟨i.val - malcevBlockOffset n r s, hlt⟩).1 =
            (factorBasisElem n r 1 le_rfl i).1 := by
        rintro _ _ rfl hlt; congr 2
      exact (hidx (malcevWeight n r ⟨i.val, hi_rank⟩) (malcevWeight_mem_Icc _).1 hw_i _).symm
    have hrem : P⁻¹ * x ∈ malcevFiltration n r 0 := by
      rw [malcevFiltration_eq_of_lt hq, hw0]; exact Subgroup.mem_sup_left hc
    simpa [mul_assoc] using mul_mem hP_mem hrem
  · have hq0 : malcevRank n r = 0 := by omega
    rw [malcevFiltration_ge n r (by omega), eq_top_iff]
    intro x _
    have hbot : (⊤ : Subgroup (FreeNilpotentGroup n r)) = ⊥ := by
      rcases eq_or_ne r 0 with rfl | hr0
      · rw [eq_bot_iff]; intro y _
        have hbot0 : (⊤ : Subgroup (FreeNilpotentGroup n 0)).lowerCentralSeries 0 = ⊥ :=
          lowerCentralSeries_freeNilpotentGroup_eq_bot n 0
        have hy_top : y ∈ (⊤ : Subgroup (FreeNilpotentGroup n 0)) := Subgroup.mem_top y
        have h0 : (⊤ : Subgroup (FreeNilpotentGroup n 0)) = ⊥ := by
          simpa using hbot0
        rw [h0] at hy_top
        exact hy_top
      · have hr1 : 1 ≤ r := by omega
        have hn0 : n = 0 := by have := malcevRank_ge_of_pos (n := n) hr1; omega
        subst hn0
        rw [eq_bot_iff]; intro y _
        obtain ⟨w, rfl⟩ := freeNilpotentMk_surjective 0 r y
        refine FreeGroup.induction_on w (by simp) (fun i ↦ Fin.elim0 i)
          (fun i ↦ Fin.elim0 i) (fun a b ha hb ↦ by
            rw [map_mul, Subgroup.mem_bot.mp ha, Subgroup.mem_bot.mp hb, mul_one]; exact one_mem _)
    rw [← hbot]; exact Subgroup.mem_top x

private lemma freeNilpotentLCS_eq_of_blocks_zero {n r s u : ℕ} (hs1 : 1 ≤ s) (hsu : s ≤ u)
    (hu : u ≤ r + 1) (hzero : ∀ t, s ≤ t → t < u → factorBasisDim n r t = 0) :
    freeNilpotentLCS n r s = freeNilpotentLCS n r u := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hsu
  clear hsu
  induction d generalizing s with
  | zero => simp
  | succ d ih =>
    have hnext : freeNilpotentLCS n r (s + 1) = freeNilpotentLCS n r (s + (d + 1)) := by
      have hrec := @ih (s + 1) (by omega) (by omega) fun t ht1 ht2 ↦
        hzero t (by omega) (by omega)
      rwa [Nat.add_right_comm] at hrec
    rw [← hnext]
    refine le_antisymm ?_ (freeNilpotentLCS_antitone n r (Nat.le_succ s))
    intro x hx
    let _ : Fact (1 ≤ s) := ⟨hs1⟩
    have hdim0 : factorBasisDim n r s = 0 := hzero s le_rfl (by omega)
    let _ : Module.Finite ℤ (Additive (FreeNilpotentFactor n r s)) :=
      fg_additive_freeNilpotentFactor n r s
    let _ : Module.IsTorsionFree ℤ (Additive (FreeNilpotentFactor n r s)) :=
      isAddTorsionFree_additive_freeNilpotentFactor n r s hs1
    have hrank0 : Module.finrank ℤ (Additive (FreeNilpotentFactor n r s)) = 0 := by
      rwa [factorBasisDim_eq n r s hs1] at hdim0
    have hsub : Subsingleton (Additive (FreeNilpotentFactor n r s)) := by
      let B := Module.finBasis ℤ (Additive (FreeNilpotentFactor n r s))
      have hcard : Fintype.card (Fin (Module.finrank ℤ (Additive (FreeNilpotentFactor n r s)))) =
          0 := by simpa using hrank0
      have _ : IsEmpty (Fin (Module.finrank ℤ (Additive (FreeNilpotentFactor n r s)))) :=
        Fintype.card_eq_zero_iff.mp hcard
      exact ⟨fun a b ↦ by
        rw [← B.sum_repr a, ← B.sum_repr b, Finset.univ_eq_empty, Finset.sum_empty,
          Finset.sum_empty]⟩
    have hq1 : (QuotientGroup.mk ⟨x, hx⟩ : FreeNilpotentFactor n r s) = 1 :=
      Additive.ofMul.injective (Subsingleton.elim _ _)
    have hmem : ⟨x, hx⟩ ∈ (freeNilpotentLCS n r (s + 1)).subgroupOf (freeNilpotentLCS n r s) :=
      (QuotientGroup.eq_one_iff _).mp hq1
    exact Subgroup.mem_subgroupOf.mp hmem

private lemma freeNilpotentLCS_eq_bot_of_blocks_zero {n r s : ℕ} (hs1 : 1 ≤ s)
    (hzero : ∀ t ∈ Finset.Icc s r, factorBasisDim n r t = 0) :
    freeNilpotentLCS n r s = ⊥ := by
  rcases le_or_gt s (r + 1) with hle | _
  · rw [freeNilpotentLCS_eq_of_blocks_zero hs1 hle le_rfl fun t ht1 ht2 ↦
        hzero t (Finset.mem_Icc.mpr ⟨ht1, by omega⟩)]
    exact freeNilpotentLCS_eq_bot_of_gt n r (Nat.lt_succ_self r)
  · exact freeNilpotentLCS_eq_bot_of_gt n r (by omega)

private lemma freeNilpotentLCS_le_malcevFiltration_of_ge {n r s : ℕ} (hs1 : 1 ≤ s)
    (j : ℕ) (hj : j ≤ malcevBlockOffset n r s) :
    freeNilpotentLCS n r s ≤ malcevFiltration n r j := by
  by_cases hjr : j < malcevRank n r
  · let j₀ : Fin (malcevRank n r) := ⟨j, hjr⟩
    let w := malcevWeight n r j₀
    have hw_mem := malcevWeight_mem_Icc j₀
    have hw_spec := malcevWeight_spec j₀
    rcases lt_or_ge w s with hlt_ws | hw_ge
    · refine (freeNilpotentLCS_antitone n r (by omega : w + 1 ≤ s)).trans ?_
      rw [malcevFiltration_eq_of_lt hjr]
      exact le_sup_left
    · have hzero_between : ∀ t, s ≤ t → t < w → factorBasisDim n r t = 0 := by
        intro t hst htw
        have ht1 : 1 ≤ t := by omega
        have h1 : malcevBlockOffset n r t + factorBasisDim n r t = malcevBlockOffset n r (t + 1) :=
          (malcevBlockOffset_succ ht1).symm
        have h2 := malcevBlockOffset_mono n r hst
        have h3 := malcevBlockOffset_mono n r (by omega : t + 1 ≤ w)
        have h4 : malcevBlockOffset n r w ≤ j := hw_spec.2.1
        omega
      have heq_lcs : freeNilpotentLCS n r s = freeNilpotentLCS n r w :=
        freeNilpotentLCS_eq_of_blocks_zero hs1 hw_ge (by omega) hzero_between
      have hj_eq : j = malcevBlockOffset n r w := by
        have h1 : malcevBlockOffset n r w ≤ j := hw_spec.2.1
        have h2 := malcevBlockOffset_mono n r hw_ge
        omega
      rw [heq_lcs]
      intro h hh
      obtain ⟨c, hc⟩ :=
        (freeNilpotentLCS_factor_step_coord (n := n) (r := r) (s := w) hw_mem.1 h hh).exists
      let P : FreeNilpotentGroup n r := (List.ofFn fun i : Fin (factorBasisDim n r w) ↦
        (factorBasisElem n r w hw_mem.1 i).1 ^ c i).prod
      have hP_mem : P ∈ malcevFiltration n r j := by
        rw [malcevFiltration_eq_of_lt hjr]
        refine Subgroup.mem_sup_right (Subgroup.list_prod_mem _ fun y hy ↦ ?_)
        rw [List.mem_ofFn] at hy; obtain ⟨i, rfl⟩ := hy
        refine zpow_mem (Subgroup.subset_closure ?_) _
        have hi_lt : malcevBlockOffset n r w + i.val < malcevBlockOffset n r (w + 1) := by
          rw [malcevBlockOffset_succ hw_mem.1]; exact Nat.add_lt_add_left i.isLt _
        have hi_rank : malcevBlockOffset n r w + i.val < malcevRank n r :=
          lt_of_lt_of_le hi_lt (malcevBlockOffset_le_rank (by omega))
        let k : Fin (malcevRank n r) := ⟨malcevBlockOffset n r w + i.val, hi_rank⟩
        have hwk : malcevWeight n r k = w :=
          (malcevWeight_eq_iff (Finset.mem_Icc.mpr hw_mem) k).mpr ⟨Nat.le_add_right _ _, hi_lt⟩
        refine ⟨k, by rw [hj_eq]; exact Nat.le_add_right _ _, hwk, ?_⟩
        dsimp only [malcevBasisElem]
        have hidx : ∀ (s' : ℕ) (hs1' : 1 ≤ s') (hs' : s' = w)
            (hlt' : k.val - malcevBlockOffset n r s' < factorBasisDim n r s'),
            (factorBasisElem n r s' hs1' ⟨k.val - malcevBlockOffset n r s', hlt'⟩).1 =
              (factorBasisElem n r w hw_mem.1 i).1 := by
          rintro _ _ rfl hlt'; congr 2; exact Fin.ext (by simp [k])
        exact (hidx (malcevWeight n r k) (malcevWeight_mem_Icc k).1 hwk _).symm
      have hrem_mem : P⁻¹ * h ∈ malcevFiltration n r j := by
        rw [malcevFiltration_eq_of_lt hjr]; exact Subgroup.mem_sup_left hc
      simpa [mul_assoc] using mul_mem hP_mem hrem_mem
  · have hge : malcevRank n r ≤ j := not_lt.mp hjr
    rcases le_or_gt s (r + 1) with hs_le | _
    · have hzero : ∀ t ∈ Finset.Icc s r, factorBasisDim n r t = 0 := fun t ht ↦ by
        have ht_mem := Finset.mem_Icc.mp ht
        have h1 : malcevBlockOffset n r t + factorBasisDim n r t =
            malcevBlockOffset n r (t + 1) := (malcevBlockOffset_succ (by omega)).symm
        have h2 : malcevBlockOffset n r (t + 1) ≤ malcevRank n r :=
          malcevBlockOffset_le_rank (n := n) (r := r) (s := t + 1) (by omega)
        have h3 : malcevBlockOffset n r s ≤ malcevBlockOffset n r t :=
          malcevBlockOffset_mono n r ht_mem.1
        have h4 : malcevBlockOffset n r s = malcevRank n r :=
          le_antisymm (malcevBlockOffset_le_rank hs_le) (le_trans (hj.trans' hge) (le_refl _))
        omega
      rw [freeNilpotentLCS_eq_bot_of_blocks_zero hs1 hzero]
      exact bot_le
    · rw [freeNilpotentLCS_eq_bot_of_gt n r (by omega)]; exact bot_le

theorem malcevFiltration_succ_step_coord {n r : ℕ} (j : Fin (malcevRank n r))
    {h : FreeNilpotentGroup n r} (hh : h ∈ malcevFiltration n r j.val) :
    ∃! z : ℤ, (malcevBasisElem n r j ^ z)⁻¹ * h ∈ malcevFiltration n r (j.val + 1) := by
  let s := malcevWeight n r j
  have hs := malcevWeight_mem_Icc j
  have hspec := malcevWeight_spec j
  have hh_lcs : h ∈ freeNilpotentLCS n r s := malcevFiltration_le_lcs j.isLt hh
  let _ : Fact (1 ≤ s) := ⟨hs.1⟩
  let B := factorBasisObj n r s hs.1
  let q : FreeNilpotentFactor n r s := QuotientGroup.mk ⟨h, hh_lcs⟩
  let offset := malcevBlockOffset n r s
  let idx₀ : Fin (factorBasisDim n r s) :=
    ⟨j.val - offset, by
      have h2 := hspec.2.2; rw [malcevBlockOffset_succ hs.1] at h2
      exact Nat.sub_lt_left_of_lt_add hspec.2.1 h2⟩
  let z₀ : ℤ := B.repr (Additive.ofMul q) idx₀
  have hmem_span_of_ge : ∀ (a : ℕ) (_ : j.val ≤ a) (ha_lt : a < malcevRank n r)
      (hw_a : malcevWeight n r ⟨a, ha_lt⟩ = s) {y : FreeNilpotentGroup n r}
      (hy_lcs : y ∈ freeNilpotentLCS n r s), y ∈ malcevFiltration n r a →
        Additive.ofMul (QuotientGroup.mk ⟨y, hy_lcs⟩ : FreeNilpotentFactor n r s) ∈
          Submodule.span ℤ (Set.range fun k : {k : Fin (factorBasisDim n r s) //
            a - offset ≤ k.val} ↦ B k.1) := by
    intro a _ ha_lt hw_a y hy_lcs hy
    let spanT := Submodule.span ℤ (Set.range fun k : {k : Fin (factorBasisDim n r s) //
      a - offset ≤ k.val} ↦ B k.1)
    have hy' : y ∈ freeNilpotentLCS n r (s + 1) ⊔
        Subgroup.closure {g | ∃ k : Fin (malcevRank n r),
          a ≤ k.val ∧ malcevWeight n r k = s ∧ g = malcevBasisElem n r k} := by
      have hfilt := malcevFiltration_eq_of_lt ha_lt
      rw [hw_a] at hfilt
      exact hfilt ▸ hy
    rw [Subgroup.mem_sup_of_normal_left] at hy'
    rcases hy' with ⟨u, hu, v, hv, rfl⟩
    have hcl_sub : Subgroup.closure {g | ∃ k : Fin (malcevRank n r),
        a ≤ k.val ∧ malcevWeight n r k = s ∧ g = malcevBasisElem n r k} ≤
        freeNilpotentLCS n r s := Subgroup.closure_le _ |>.2 fun _ ⟨k, _, hwk, hkeq⟩ ↦ by
      rw [hkeq, ← hwk]; exact malcevBasisElem_mem_lcs n r k
    have hv_lcs : v ∈ freeNilpotentLCS n r s := hcl_sub hv
    have hprod_mem : Additive.ofMul (QuotientGroup.mk ⟨u * v, hy_lcs⟩ :
        FreeNilpotentFactor n r s) =
        Additive.ofMul (QuotientGroup.mk ⟨v, hv_lcs⟩ : FreeNilpotentFactor n r s) := by
      apply Additive.toMul.injective
      rw [toMul_ofMul, toMul_ofMul, QuotientGroup.eq]
      change (⟨u * v, hy_lcs⟩ : ↥(freeNilpotentLCS n r s))⁻¹ * ⟨v, hv_lcs⟩ ∈
        (freeNilpotentLCS n r (s + 1)).subgroupOf (freeNilpotentLCS n r s)
      rw [Subgroup.mem_subgroupOf]
      change (u * v)⁻¹ * v ∈ freeNilpotentLCS n r (s + 1)
      have huv : (u * v)⁻¹ * v = v⁻¹ * u⁻¹ * v := by group
      rw [huv]
      simpa using (instNormalFreeNilpotentLCS n r (s + 1)).conj_mem u⁻¹ (inv_mem hu) v⁻¹
    rw [hprod_mem]
    refine Subgroup.closure_induction (p := fun w hw ↦
        Additive.ofMul (QuotientGroup.mk ⟨w, hcl_sub hw⟩ : FreeNilpotentFactor n r s) ∈ spanT)
      ?_ ?_ ?_ ?_ hv
    · rintro g ⟨k, hjk, hwk, rfl⟩
      have hk_spec := (malcevWeight_eq_iff (Finset.mem_Icc.mpr hs) k).mp hwk
      let k' : Fin (factorBasisDim n r s) :=
        ⟨k.val - offset, by
          have h2 := hk_spec.2; rw [malcevBlockOffset_succ hs.1] at h2
          exact Nat.sub_lt_left_of_lt_add hk_spec.1 h2⟩
      have hk'_ge : a - offset ≤ k'.val := by dsimp [k']; omega
      have helem : (⟨malcevBasisElem n r k, hcl_sub (Subgroup.subset_closure ⟨k, hjk, hwk, rfl⟩)⟩ :
          ↥(freeNilpotentLCS n r s)) = factorBasisElem n r s hs.1 k' := by
        apply Subtype.ext
        dsimp only [malcevBasisElem]
        have hidx : ∀ (s' : ℕ) (hs1' : 1 ≤ s') (hs' : s' = s)
            (hlt' : k.val - malcevBlockOffset n r s' < factorBasisDim n r s'),
            (factorBasisElem n r s' hs1' ⟨k.val - malcevBlockOffset n r s', hlt'⟩).1 =
              (factorBasisElem n r s hs.1 k').1 := by
          rintro _ _ rfl hlt'; congr 2
        exact hidx (malcevWeight n r k) (malcevWeight_mem_Icc k).1 hwk _
      have hmk_eq : Additive.ofMul (QuotientGroup.mk
          (⟨malcevBasisElem n r k, hcl_sub (Subgroup.subset_closure ⟨k, hjk, hwk, rfl⟩)⟩ :
            ↥(freeNilpotentLCS n r s))) = B k' := by
        rw [helem]; exact factorBasisElem_mk n r s hs.1 k'
      rw [hmk_eq]
      exact Submodule.subset_span ⟨⟨k', hk'_ge⟩, rfl⟩
    · change Additive.ofMul (QuotientGroup.mk (1 : ↥(freeNilpotentLCS n r s))) ∈ spanT
      rw [QuotientGroup.mk_one]; exact Submodule.zero_mem _
    · intro x y hx hy ihx ihy
      have hadd : Additive.ofMul (QuotientGroup.mk
          (⟨x * y, mul_mem (hcl_sub hx) (hcl_sub hy)⟩ : ↥(freeNilpotentLCS n r s))) =
          Additive.ofMul (QuotientGroup.mk
            (⟨x, hcl_sub hx⟩ : ↥(freeNilpotentLCS n r s)) : FreeNilpotentFactor n r s) +
            Additive.ofMul (QuotientGroup.mk
              (⟨y, hcl_sub hy⟩ : ↥(freeNilpotentLCS n r s)) : FreeNilpotentFactor n r s) := by
        apply Additive.toMul.injective
        rw [toMul_add, toMul_ofMul, toMul_ofMul, toMul_ofMul, ← QuotientGroup.mk_mul]; rfl
      rw [hadd]; exact add_mem ihx ihy
    · intro x hx ihx
      have hneg : Additive.ofMul (QuotientGroup.mk
          (⟨x⁻¹, inv_mem (hcl_sub hx)⟩ : ↥(freeNilpotentLCS n r s))) =
          -Additive.ofMul (QuotientGroup.mk
            (⟨x, hcl_sub hx⟩ : ↥(freeNilpotentLCS n r s)) : FreeNilpotentFactor n r s) := by
        apply Additive.toMul.injective
        rw [toMul_neg, toMul_ofMul, toMul_ofMul, ← QuotientGroup.mk_inv]; rfl
      rw [hneg]; exact neg_mem ihx
  have hcoord_zero_of_span {c : ℕ} (x : Additive (FreeNilpotentFactor n r s))
      (hx : x ∈ Submodule.span ℤ (Set.range fun k : {k : Fin (factorBasisDim n r s) //
        c ≤ k.val} ↦ B k.1))
      {k : Fin (factorBasisDim n r s)} (hk : k.val < c) : B.repr x k = 0 := by
    change x ∈ LinearMap.ker ((Finsupp.lapply k).comp B.repr.toLinearMap)
    refine (Submodule.span_le.mpr ?_) hx
    rintro _ ⟨m, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply,
      LinearEquiv.coe_coe, Module.Basis.repr_self, Finsupp.lapply_apply, Finsupp.single_apply]
    have hne : m.1 ≠ k := fun heq ↦ by have := m.2; omega
    exact ite_eq_right_iff.mpr fun h ↦ (hne h).elim
  have hb_eq_factor : malcevBasisElem n r j = (factorBasisElem n r s hs.1 idx₀).1 := by
    dsimp only [malcevBasisElem]
  have hb_mk : Additive.ofMul (QuotientGroup.mk ⟨malcevBasisElem n r j,
        malcevBasisElem_mem_lcs n r j⟩ : FreeNilpotentFactor n r s) = B idx₀ := by
    have heq : (⟨malcevBasisElem n r j, malcevBasisElem_mem_lcs n r j⟩ :
        ↥(freeNilpotentLCS n r s)) = factorBasisElem n r s hs.1 idx₀ :=
      Subtype.ext hb_eq_factor
    rw [heq]; exact factorBasisElem_mk n r s hs.1 idx₀
  have hmem_succ_of_repr (z : ℤ) (hz : z = z₀) :
      (malcevBasisElem n r j ^ z)⁻¹ * h ∈ malcevFiltration n r (j.val + 1) := by
    subst hz
    let rem_y := (malcevBasisElem n r j ^ z₀)⁻¹ * h
    have hrem_mem_j : rem_y ∈ malcevFiltration n r j.val :=
      mul_mem (inv_mem (zpow_mem (malcevBasisElem_mem_malcevFiltration n r j) _)) hh
    have hrem_lcs : rem_y ∈ freeNilpotentLCS n r s := malcevFiltration_le_lcs j.isLt hrem_mem_j
    have hrem_span := hmem_span_of_ge j.val le_rfl j.isLt rfl hrem_lcs hrem_mem_j
    let q_rem : FreeNilpotentFactor n r s := QuotientGroup.mk ⟨rem_y, hrem_lcs⟩
    have hq_rem : Additive.ofMul q_rem = Additive.ofMul q - z₀ • B idx₀ := by
      apply Additive.toMul.injective
      rw [← hb_mk, toMul_sub, toMul_zsmul, toMul_ofMul, toMul_ofMul, toMul_ofMul]
      change q_rem = q / (QuotientGroup.mk
        ⟨malcevBasisElem n r j, malcevBasisElem_mem_lcs n r j⟩ :
        FreeNilpotentFactor n r s) ^ z₀
      rw [div_eq_mul_inv, ← QuotientGroup.mk_zpow, ← QuotientGroup.mk_inv,
        ← QuotientGroup.mk_mul, QuotientGroup.eq, Subgroup.mem_subgroupOf]
      change rem_y⁻¹ * (h * (malcevBasisElem n r j ^ z₀)⁻¹) ∈ freeNilpotentLCS n r (s + 1)
      have hcomm_eq : rem_y⁻¹ * (h * (malcevBasisElem n r j ^ z₀)⁻¹) =
          ⁅h⁻¹, malcevBasisElem n r j ^ z₀⁆ := by
        dsimp [rem_y]; rw [commutatorElement_def]; group
      rw [hcomm_eq, freeNilpotentLCS_succ_of_pos n r hs.1]
      exact Subgroup.commutator_mem_commutator (inv_mem hh_lcs) (Subgroup.mem_top _)
    have hrepr_rem : ∀ k : Fin (factorBasisDim n r s), k.val ≤ idx₀.val →
        B.repr (Additive.ofMul q_rem) k = 0 := by
      intro k hk
      rcases lt_or_eq_of_le hk with hlt | heq
      · exact hcoord_zero_of_span _ hrem_span hlt
      · have hk_eq : k = idx₀ := Fin.ext heq
        subst hk_eq
        rw [hq_rem, map_sub, map_zsmul, Finsupp.sub_apply, Finsupp.smul_apply,
          Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one, sub_self]
    let P_rem : ↥(freeNilpotentLCS n r s) :=
      (List.ofFn fun k : Fin (factorBasisDim n r s) ↦
        if idx₀.val < k.val then factorBasisElem n r s hs.1 k ^ (B.repr (Additive.ofMul q_rem) k)
        else 1).prod
    have hP_rem_mem : P_rem.1 ∈ malcevFiltration n r (j.val + 1) := by
      have hsub : ∀ k : Fin (factorBasisDim n r s),
          (if idx₀.val < k.val then
            (factorBasisElem n r s hs.1 k ^ (B.repr (Additive.ofMul q_rem) k)).1
          else 1) ∈ malcevFiltration n r (j.val + 1) := fun k ↦ by
        split_ifs with hk_gt
        · have hj1_lt : j.val + 1 < malcevRank n r := by
            have hk_lt := k.isLt
            have hle_rk : malcevBlockOffset n r s + factorBasisDim n r s ≤ malcevRank n r := by
              rw [← malcevBlockOffset_succ hs.1]
              exact malcevBlockOffset_le_rank (by omega)
            have h1 : offset ≤ j.val := hspec.2.1
            have hk_idx : idx₀.val = j.val - offset := rfl
            omega
          have hk_lt_add : offset + k.val < malcevBlockOffset n r (s + 1) := by
            rw [malcevBlockOffset_succ hs.1]; exact Nat.add_lt_add_left k.isLt _
          have hk_rank : offset + k.val < malcevRank n r :=
            lt_of_lt_of_le hk_lt_add (malcevBlockOffset_le_rank (by omega))
          let m : Fin (malcevRank n r) := ⟨offset + k.val, hk_rank⟩
          have hwm : malcevWeight n r m = s :=
            (malcevWeight_eq_iff (Finset.mem_Icc.mpr hs) m).mpr ⟨Nat.le_add_right _ _, hk_lt_add⟩
          have hjm : j.val + 1 ≤ m.val := by
            have h1 : offset ≤ j.val := hspec.2.1
            have hk_idx : idx₀.val = j.val - offset := rfl
            change j.val + 1 ≤ offset + k.val
            omega
          have hw_j1 : malcevWeight n r ⟨j.val + 1, hj1_lt⟩ = s :=
            le_antisymm (hwm ▸ malcevWeight_mono (by exact hjm : ⟨j.val + 1, hj1_lt⟩ ≤ m))
              (malcevWeight_mono (Fin.mk_le_mk.mpr (Nat.le_succ j.val) : j ≤ ⟨j.val + 1, hj1_lt⟩))
          have hm_eq : (factorBasisElem n r s hs.1 k).1 = malcevBasisElem n r m := by
            dsimp only [malcevBasisElem]
            have hidx : ∀ (s' : ℕ) (hs1' : 1 ≤ s') (hs' : s' = s)
                (hlt' : m.val - malcevBlockOffset n r s' < factorBasisDim n r s'),
                (factorBasisElem n r s' hs1' ⟨m.val - malcevBlockOffset n r s', hlt'⟩).1 =
                  (factorBasisElem n r s hs.1 k).1 := by
              rintro _ _ rfl hlt'; congr 2; exact Fin.ext (by simp [m, offset])
            exact (hidx (malcevWeight n r m) (malcevWeight_mem_Icc m).1 hwm _).symm
          rw [Subgroup.coe_zpow, hm_eq]
          refine zpow_mem ?_ _
          rw [malcevFiltration_eq_of_lt hj1_lt, hw_j1]
          exact Subgroup.mem_sup_right (Subgroup.subset_closure ⟨m, hjm, hwm, rfl⟩)
        · exact one_mem _
      have hP_coe : P_rem.1 = (List.ofFn fun k : Fin (factorBasisDim n r s) ↦
          if idx₀.val < k.val then
            (factorBasisElem n r s hs.1 k ^ (B.repr (Additive.ofMul q_rem) k)).1
          else 1).prod := by
        change (freeNilpotentLCS n r s).subtype P_rem = _
        dsimp only [P_rem]
        rw [map_list_prod, List.map_ofFn]
        have hfn : ((freeNilpotentLCS n r s).subtype ∘ fun k : Fin (factorBasisDim n r s) ↦
              if idx₀.val < k.val then
                factorBasisElem n r s hs.1 k ^ (B.repr (Additive.ofMul q_rem) k)
              else 1) =
            fun k : Fin (factorBasisDim n r s) ↦
              if idx₀.val < k.val then
                (factorBasisElem n r s hs.1 k ^ (B.repr (Additive.ofMul q_rem) k)).1
              else 1 := by
          ext k; simp only [Function.comp_apply]; split_ifs <;> rfl
        rw [hfn]
      rw [hP_coe]
      refine Subgroup.list_prod_mem _ fun x hx ↦ ?_
      rw [List.mem_ofFn] at hx; obtain ⟨k, rfl⟩ := hx; exact hsub k
    have hP_q : QuotientGroup.mk P_rem = q_rem := by
      apply Additive.ofMul.injective
      have hmap : (QuotientGroup.mk P_rem : FreeNilpotentFactor n r s) =
          (List.map (QuotientGroup.mk' _) (List.ofFn fun k : Fin (factorBasisDim n r s) ↦
            if idx₀.val < k.val then
              factorBasisElem n r s hs.1 k ^ B.repr (Additive.ofMul q_rem) k else 1)).prod := by
        rw [← map_list_prod (QuotientGroup.mk' _)]; rfl
      have hfun : ((QuotientGroup.mk' ((freeNilpotentLCS n r (s + 1)).subgroupOf
            (freeNilpotentLCS n r s))) ∘
          fun k : Fin (factorBasisDim n r s) ↦
            if idx₀.val < k.val then
              factorBasisElem n r s hs.1 k ^ B.repr (Additive.ofMul q_rem) k else 1) =
          fun k : Fin (factorBasisDim n r s) ↦
            Additive.toMul (B.repr (Additive.ofMul q_rem) k • B k) := by
        ext k
        change QuotientGroup.mk (if idx₀.val < k.val then
            factorBasisElem n r s hs.1 k ^ B.repr (Additive.ofMul q_rem) k else 1) =
          Additive.toMul (B.repr (Additive.ofMul q_rem) k • B k)
        split_ifs with hgt
        · rw [QuotientGroup.mk_zpow, ← factorBasisElem_mk n r s hs.1 k, toMul_zsmul]; rfl
        · rw [QuotientGroup.mk_one, hrepr_rem k (not_lt.mp hgt), zero_smul]; rfl
      change Additive.ofMul (QuotientGroup.mk P_rem : FreeNilpotentFactor n r s) = _
      rw [hmap, List.map_ofFn, hfun, Fin.prod_ofFn, ← toMul_sum, B.sum_repr]
      rfl
    have hdiff_lcs : P_rem.1⁻¹ * rem_y ∈ freeNilpotentLCS n r (s + 1) := by
      have hsub : P_rem⁻¹ * ⟨rem_y, hrem_lcs⟩ ∈
          (freeNilpotentLCS n r (s + 1)).subgroupOf (freeNilpotentLCS n r s) := by
        rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hP_q]
        exact inv_mul_cancel q_rem
      exact Subgroup.mem_subgroupOf.mp hsub
    have hdiff_mem : P_rem.1⁻¹ * rem_y ∈ malcevFiltration n r (j.val + 1) :=
      freeNilpotentLCS_le_malcevFiltration_of_ge (by omega : 1 ≤ s + 1) (j.val + 1) hspec.2.2
        hdiff_lcs
    simpa [rem_y, mul_assoc] using mul_mem hP_rem_mem hdiff_mem
  refine ⟨z₀, hmem_succ_of_repr z₀ rfl, fun z hz ↦ ?_⟩
  have hz_mem_j1 : (malcevBasisElem n r j ^ z)⁻¹ * h ∈ malcevFiltration n r (j.val + 1) := hz
  have hz₀_mem_j1 : (malcevBasisElem n r j ^ z₀)⁻¹ * h ∈ malcevFiltration n r (j.val + 1) :=
    hmem_succ_of_repr z₀ rfl
  have hpow_mem_j1 : malcevBasisElem n r j ^ (z - z₀) ∈ malcevFiltration n r (j.val + 1) := by
    have heq : malcevBasisElem n r j ^ (z - z₀) =
        (((malcevBasisElem n r j ^ z)⁻¹ * h) * ((malcevBasisElem n r j ^ z₀)⁻¹ * h)⁻¹)⁻¹ := by
      have hmul : ((malcevBasisElem n r j ^ z)⁻¹ * h) *
          ((malcevBasisElem n r j ^ z₀)⁻¹ * h)⁻¹ =
          (malcevBasisElem n r j ^ z)⁻¹ * malcevBasisElem n r j ^ z₀ := by
        rw [mul_inv_rev, inv_inv, ← mul_assoc, mul_assoc _ h h⁻¹, mul_inv_cancel, mul_one]
      rw [hmul, mul_inv_rev, inv_inv, ← zpow_neg, ← zpow_add]
      congr 1; omega
    rw [heq]
    exact inv_mem (mul_mem hz_mem_j1 (inv_mem hz₀_mem_j1))
  have hpow_lcs : malcevBasisElem n r j ^ (z - z₀) ∈ freeNilpotentLCS n r s :=
    zpow_mem (malcevBasisElem_mem_lcs n r j) _
  have hcoord0 : B.repr (Additive.ofMul (QuotientGroup.mk
      ⟨malcevBasisElem n r j ^ (z - z₀), hpow_lcs⟩ : FreeNilpotentFactor n r s)) idx₀ = 0 := by
    by_cases hj1_lt : j.val + 1 < malcevRank n r
    · let j₁ : Fin (malcevRank n r) := ⟨j.val + 1, hj1_lt⟩
      rcases eq_or_lt_of_le (malcevWeight_mono (Fin.mk_le_mk.mpr (Nat.le_succ j.val) : j ≤ j₁))
          with hweq | hwlt
      · have hspan := hmem_span_of_ge (j.val + 1) (Nat.le_succ j.val) hj1_lt hweq.symm
          hpow_lcs hpow_mem_j1
        have hlt_off : idx₀.val < j.val + 1 - offset := by
          have h1 := hspec.2.1; change offset ≤ j.val at h1; dsimp [idx₀]; omega
        exact hcoord_zero_of_span _ hspan hlt_off
      · have hle_lcs : malcevFiltration n r (j.val + 1) ≤ freeNilpotentLCS n r (s + 1) :=
          (malcevFiltration_le_lcs hj1_lt).trans (freeNilpotentLCS_antitone n r hwlt)
        have hq1 : (QuotientGroup.mk ⟨malcevBasisElem n r j ^ (z - z₀), hpow_lcs⟩ :
            FreeNilpotentFactor n r s) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr (hle_lcs hpow_mem_j1)
        rw [hq1, ofMul_one, map_zero, Finsupp.zero_apply]
    · rw [malcevFiltration_ge n r (not_lt.mp hj1_lt), Subgroup.mem_bot] at hpow_mem_j1
      have hq1 : (QuotientGroup.mk ⟨malcevBasisElem n r j ^ (z - z₀), hpow_lcs⟩ :
          FreeNilpotentFactor n r s) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (by
          change malcevBasisElem n r j ^ (z - z₀) ∈ freeNilpotentLCS n r (s + 1)
          rw [hpow_mem_j1]; exact one_mem _)
      rw [hq1, ofMul_one, map_zero, Finsupp.zero_apply]
  have hrepr_z : B.repr (Additive.ofMul (QuotientGroup.mk
      ⟨malcevBasisElem n r j ^ (z - z₀), hpow_lcs⟩ : FreeNilpotentFactor n r s)) idx₀ = z - z₀ := by
    have hq_pow : (QuotientGroup.mk (⟨malcevBasisElem n r j ^ (z - z₀), hpow_lcs⟩ :
        ↥(freeNilpotentLCS n r s)) : FreeNilpotentFactor n r s) =
        QuotientGroup.mk ⟨malcevBasisElem n r j, malcevBasisElem_mem_lcs n r j⟩ ^ (z - z₀) := by
      rw [← QuotientGroup.mk_zpow]; rfl
    rw [hq_pow, ofMul_zpow, hb_mk, map_zsmul, Finsupp.smul_apply, Module.Basis.repr_self,
      Finsupp.single_eq_same, smul_eq_mul, mul_one]
  omega

end MalcevFiltration

/-! ### 2. Tail-Coordinate Bijections $\beta^j$ and Full Bijection $\beta$ -/

section MalcevCoords

/-- Tail-coordinate map $\beta^j : (\mathrm{Fin}\,(q - j) \to \mathbb{Z}) \to \mathscr{N}^j$
sending $(x_0, \dots, x_{q-j-1}) \mapsto b_j^{x_0} \cdots b_{q-1}^{x_{q-j-1}}$. -/
noncomputable def malcevTailCoord (n r j : ℕ) (x : Fin (malcevRank n r - j) → ℤ) :
    FreeNilpotentGroup n r :=
  (List.ofFn fun i : Fin (malcevRank n r - j) ↦
    malcevBasisElem n r ⟨j + i.val, by omega⟩ ^ x i).prod

theorem malcevTailCoord_mem (n r j : ℕ) (x : Fin (malcevRank n r - j) → ℤ) :
    malcevTailCoord n r j x ∈ malcevFiltration n r j := by
  rw [malcevTailCoord]
  refine Subgroup.list_prod_mem _ fun y hy ↦ ?_
  rw [List.mem_ofFn] at hy; obtain ⟨i, rfl⟩ := hy
  exact zpow_mem (malcevFiltration_antitone n r (Nat.le_add_right j i.val)
    (malcevBasisElem_mem_malcevFiltration n r ⟨j + i.val, by omega⟩)) _

theorem malcevTailCoord_eq_mul_succ {n r j : ℕ} (hj : j < malcevRank n r)
    (x : Fin (malcevRank n r - j) → ℤ) :
    malcevTailCoord n r j x =
      malcevBasisElem n r ⟨j, hj⟩ ^ x ⟨0, Nat.sub_pos_of_lt hj⟩ *
        malcevTailCoord n r (j + 1) (fun i ↦ x ⟨i.val + 1, by omega⟩) := by
  have hsub : malcevRank n r - j = (malcevRank n r - (j + 1)) + 1 := by omega
  let f : Fin (malcevRank n r - j) → FreeNilpotentGroup n r :=
    fun i ↦ malcevBasisElem n r ⟨j + i.val, by omega⟩ ^ x i
  change (List.ofFn f).prod = f ⟨0, Nat.sub_pos_of_lt hj⟩ *
    (List.ofFn fun i : Fin (malcevRank n r - (j + 1)) ↦
      malcevBasisElem n r ⟨(j + 1) + i.val, by omega⟩ ^ x ⟨i.val + 1, by omega⟩).prod
  have hcongr : ∀ (d : ℕ) (hd : malcevRank n r - j = d + 1)
      (g : Fin (d + 1) → FreeNilpotentGroup n r)
      (hfg : ∀ i : Fin (d + 1), g i = f (Fin.cast hd.symm i)),
      (List.ofFn f).prod = g 0 * (List.ofFn fun i : Fin d ↦ g i.succ).prod := by
    intro d hd g hfg
    have hlist : List.ofFn f = List.ofFn g := by
      have hcast : ∀ (a : ℕ) (ha : malcevRank n r - j = a)
          (g' : Fin a → FreeNilpotentGroup n r)
          (hf' : ∀ i : Fin a, g' i = f (Fin.cast ha.symm i)),
          List.ofFn f = List.ofFn g' := by
        rintro _ rfl g' hf'; exact congrArg List.ofFn (funext fun i ↦ (hf' i).symm)
      exact hcast (d + 1) hd g hfg
    rw [hlist, List.ofFn_succ]; simp
  rw [hcongr (malcevRank n r - (j + 1)) hsub
      (fun i ↦ f (Fin.cast hsub.symm i)) (fun _ ↦ rfl)]
  refine congrArg₂ (· * ·) ?_ ?_
  · rfl
  · refine congrArg List.prod (congrArg List.ofFn (funext fun i ↦ ?_))
    dsimp [f, Fin.cast]
    congr 2; ext1; dsimp; omega

theorem malcevTailCoord_bijective (n r j : ℕ) :
    Function.Bijective (fun x : Fin (malcevRank n r - j) → ℤ ↦
      (⟨malcevTailCoord n r j x, malcevTailCoord_mem n r j x⟩ : ↥(malcevFiltration n r j))) := by
  suffices hrec : ∀ d j : ℕ, malcevRank n r - j = d →
      Function.Bijective (fun x : Fin (malcevRank n r - j) → ℤ ↦
        (⟨malcevTailCoord n r j x, malcevTailCoord_mem n r j x⟩ :
          ↥(malcevFiltration n r j))) from
    hrec (malcevRank n r - j) j rfl
  intro d
  induction d with
  | zero =>
    intro j hj
    have hge : malcevRank n r ≤ j := by omega
    have hbot : malcevFiltration n r j = ⊥ := malcevFiltration_ge n r hge
    have _ : Subsingleton ↥(malcevFiltration n r j) :=
      ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext <| by
        have ha' : a = 1 := Subgroup.mem_bot.mp (hbot ▸ ha)
        have hb' : b = 1 := Subgroup.mem_bot.mp (hbot ▸ hb)
        exact ha'.trans hb'.symm⟩
    have _ : Subsingleton (Fin (malcevRank n r - j) → ℤ) := by
      have hcast : ∀ m : ℕ, m = 0 → Subsingleton (Fin m → ℤ) := by
        rintro _ rfl; exact ⟨fun _ _ ↦ funext fun i ↦ Fin.elim0 i⟩
      exact hcast _ hj
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨fun _ ↦ 0, Subsingleton.elim _ _⟩⟩
  | succ d ih =>
    intro j hj
    have hj_lt : j < malcevRank n r := by omega
    have ihj := ih (j + 1) (by omega)
    constructor
    · intro x y hxy
      have hxy_val : malcevTailCoord n r j x = malcevTailCoord n r j y := congrArg Subtype.val hxy
      rw [malcevTailCoord_eq_mul_succ hj_lt x, malcevTailCoord_eq_mul_succ hj_lt y] at hxy_val
      obtain ⟨z₀, _, hz₀_uniq⟩ :=
        malcevFiltration_succ_step_coord ⟨j, hj_lt⟩ (malcevTailCoord_mem n r j x)
      let i0 : Fin (malcevRank n r - j) := ⟨0, Nat.sub_pos_of_lt hj_lt⟩
      have hx_rem : (malcevBasisElem n r ⟨j, hj_lt⟩ ^ x i0)⁻¹ * malcevTailCoord n r j x ∈
          malcevFiltration n r (j + 1) := by
        have hmul := malcevTailCoord_eq_mul_succ hj_lt x
        have heq_lhs : (malcevBasisElem n r ⟨j, hj_lt⟩ ^ x i0)⁻¹ * malcevTailCoord n r j x =
            malcevTailCoord n r (j + 1) (fun i ↦ x ⟨i.val + 1, by omega⟩) := by
          rw [hmul, inv_mul_cancel_left]
        rw [heq_lhs]
        exact malcevTailCoord_mem n r (j + 1) _
      have hy_rem : (malcevBasisElem n r ⟨j, hj_lt⟩ ^ y i0)⁻¹ * malcevTailCoord n r j x ∈
          malcevFiltration n r (j + 1) := by
        have hmul := malcevTailCoord_eq_mul_succ hj_lt y
        have heq_lhs : (malcevBasisElem n r ⟨j, hj_lt⟩ ^ y i0)⁻¹ * malcevTailCoord n r j x =
            malcevTailCoord n r (j + 1) (fun i ↦ y ⟨i.val + 1, by omega⟩) := by
          have hxy' : malcevTailCoord n r j x = malcevTailCoord n r j y :=
            congrArg Subtype.val hxy
          rw [hxy', hmul, inv_mul_cancel_left]
        rw [heq_lhs]
        exact malcevTailCoord_mem n r (j + 1) _
      have hx0 : x i0 = y i0 := (hz₀_uniq (x i0) hx_rem).trans (hz₀_uniq (y i0) hy_rem).symm
      have htail_eq :
          (⟨malcevTailCoord n r (j + 1) (fun i ↦ x ⟨i.val + 1, by omega⟩),
            malcevTailCoord_mem n r (j + 1) _⟩ : ↥(malcevFiltration n r (j + 1))) =
          ⟨malcevTailCoord n r (j + 1) (fun i ↦ y ⟨i.val + 1, by omega⟩),
            malcevTailCoord_mem n r (j + 1) _⟩ := by
        apply Subtype.ext
        rw [hx0] at hxy_val
        exact mul_left_cancel hxy_val
      have htail := ihj.1 htail_eq
      ext i
      rcases eq_or_ne i.val 0 with hi0 | hi_ne
      · have hieq : i = i0 := Fin.ext hi0
        rw [hieq]; exact hx0
      · have hi_lt : i.val - 1 < malcevRank n r - (j + 1) := by omega
        have hti := congrFun htail ⟨i.val - 1, hi_lt⟩
        have hieq : (⟨(⟨i.val - 1, hi_lt⟩ : Fin (malcevRank n r - (j + 1))).val + 1,
            by omega⟩ : Fin (malcevRank n r - j)) = i := Fin.ext (by dsimp; omega)
        rw [← hieq]; exact hti
    · rintro ⟨h, hh⟩
      obtain ⟨z₀, hz₀, _⟩ := malcevFiltration_succ_step_coord ⟨j, hj_lt⟩ hh
      obtain ⟨x_tail, hx_tail⟩ := ihj.2 ⟨(malcevBasisElem n r ⟨j, hj_lt⟩ ^ z₀)⁻¹ * h, hz₀⟩
      let x : Fin (malcevRank n r - j) → ℤ := fun i ↦
        if hi : i.val = 0 then z₀ else x_tail ⟨i.val - 1, by omega⟩
      refine ⟨x, Subtype.ext ?_⟩
      change malcevTailCoord n r j x = h
      rw [malcevTailCoord_eq_mul_succ hj_lt x]
      have hx0 : x ⟨0, Nat.sub_pos_of_lt hj_lt⟩ = z₀ := by simp [x]
      have hxtail_fn : (fun i : Fin (malcevRank n r - (j + 1)) ↦ x ⟨i.val + 1, by omega⟩) =
          x_tail := by
        ext i; simp [x]
      have htail_val : malcevTailCoord n r (j + 1) x_tail =
          (malcevBasisElem n r ⟨j, hj_lt⟩ ^ z₀)⁻¹ * h := congrArg Subtype.val hx_tail
      rw [hx0, hxtail_fn, htail_val]
      simp

/-- Full Mal'cev coordinate bijection $\beta = \beta^0 : \mathbb{Z}^q \to \mathscr{N}$. -/
noncomputable def malcevCoord (n r : ℕ) (x : Fin (malcevRank n r) → ℤ) :
    FreeNilpotentGroup n r :=
  malcevTailCoord n r 0 (x ∘ Fin.cast (Nat.sub_zero _))

theorem malcevCoord_bijective (n r : ℕ) : Function.Bijective (malcevCoord n r) := by
  have hbij := malcevTailCoord_bijective n r 0
  have htop : malcevFiltration n r 0 = ⊤ := malcevFiltration_zero n r
  let eFin : Fin (malcevRank n r) ≃ Fin (malcevRank n r - 0) :=
    finCongr (Nat.sub_zero _).symm
  let eTop : ↥(malcevFiltration n r 0) ≃ FreeNilpotentGroup n r :=
    { toFun := Subtype.val
      invFun := fun g ↦ ⟨g, htop ▸ Subgroup.mem_top g⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcomp : malcevCoord n r = eTop ∘ (fun x : Fin (malcevRank n r - 0) → ℤ ↦
      (⟨malcevTailCoord n r 0 x, malcevTailCoord_mem n r 0 x⟩ :
        ↥(malcevFiltration n r 0))) ∘ (fun x ↦ x ∘ eFin.symm) := rfl
  rw [hcomp]
  refine eTop.bijective.comp (hbij.comp ?_)
  exact (Equiv.arrowCongr eFin (Equiv.refl ℤ)).symm.bijective

end MalcevCoords

/-! ### 3. Linear Independence of $\sigma^{(s_j)}(\bar{b}_j)$ and Dual Functionals $\phi_j$ -/

section LeadingPartsAndDuals

/-- Graded leading part $\sigma^{(s_j)}(\bar{b}_j) \in \boldsymbol{A}_{s_j}$ of the $j$-th Mal'cev
basis element. -/
noncomputable def malcevBasisLeadingPart (n r : ℕ) (j : Fin (malcevRank n r)) :
    freeAlgHomogeneous n (malcevWeight n r j) :=
  let s := malcevWeight n r j
  have hs := malcevWeight_mem_Icc j
  Multiplicative.toAdd (magnusGradedHom n r s hs.1 hs.2
    (QuotientGroup.mk ⟨malcevBasisElem n r j, malcevBasisElem_mem_lcs n r j⟩))

theorem malcevBasisLeadingPart_def (n r : ℕ) (j : Fin (malcevRank n r)) :
    malcevBasisLeadingPart n r j =
      Multiplicative.toAdd (magnusGradedHom n r (malcevWeight n r j)
        (malcevWeight_mem_Icc j).1 (malcevWeight_mem_Icc j).2
        (QuotientGroup.mk ⟨malcevBasisElem n r j, malcevBasisElem_mem_lcs n r j⟩)) := rfl

theorem malcevBasisLeadingPart_mem {n r s : ℕ} (j : Fin (malcevRank n r))
    (hj : malcevWeight n r j = s) :
    (malcevBasisLeadingPart n r j).1 ∈ freeAlgHomogeneous n s := by
  have hmem := (malcevBasisLeadingPart n r j).2
  cases hj; exact hmem

/-- For each degree $s \in \{1, \dots, r\}$, the Mal'cev leading parts
$\sigma^{(s)}(\bar{b}_j)$ with $s_j = s$ are $\mathbb{Q}$-linearly independent in
$\boldsymbol{A}_s$. -/
theorem linearIndependent_malcevBasis_leadingPart (n r s : ℕ) (hs1 : 1 ≤ s) (hsr : s ≤ r) :
    LinearIndependent ℚ
      (fun j : {j : Fin (malcevRank n r) // malcevWeight n r j = s} ↦
        (⟨(malcevBasisLeadingPart n r j.1).1,
          malcevBasisLeadingPart_mem j.1 j.2⟩ :
          freeAlgHomogeneous n s)) := by
  let _ : Fact (1 ≤ s) := ⟨hs1⟩
  let B := factorBasisObj n r s hs1
  let e : Fin (factorBasisDim n r s) ≃ {j : Fin (malcevRank n r) // malcevWeight n r j = s} :=
    { toFun := fun k ↦
        let jval := malcevBlockOffset n r s + k.val
        have hj_lt : jval < malcevBlockOffset n r (s + 1) := by
          rw [malcevBlockOffset_succ hs1]; exact Nat.add_lt_add_left k.isLt _
        have hj_rank : jval < malcevRank n r :=
          lt_of_lt_of_le hj_lt (malcevBlockOffset_le_rank (by omega))
        ⟨⟨jval, hj_rank⟩, (malcevWeight_eq_iff (Finset.mem_Icc.mpr ⟨hs1, hsr⟩) _).mpr
          ⟨Nat.le_add_right _ _, hj_lt⟩⟩
      invFun := fun j ↦
        have hsp := (malcevWeight_eq_iff (Finset.mem_Icc.mpr ⟨hs1, hsr⟩) j.1).mp j.2
        ⟨j.1.val - malcevBlockOffset n r s, by
          have h2 := hsp.2; rw [malcevBlockOffset_succ hs1] at h2
          exact Nat.sub_lt_left_of_lt_add hsp.1 h2⟩
      left_inv := fun k ↦ by ext; simp
      right_inv := fun j ↦ by
        ext
        have hsp := (malcevWeight_eq_iff (Finset.mem_Icc.mpr ⟨hs1, hsr⟩) j.1).mp j.2
        dsimp; omega }
  rw [← linearIndependent_equiv e]
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hnot; push Not at hnot
  let den : ℕ := ∏ k : Fin (factorBasisDim n r s), (c k).den
  have hden_pos : 0 < den := Finset.prod_pos fun k _ ↦ (c k).pos
  have hden_ne : (den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden_pos.ne'
  let m : Fin (factorBasisDim n r s) → ℤ := fun k ↦
    (c k).num * (∏ l ∈ Finset.univ.erase k, ((c l).den : ℤ))
  have hm_cast (k : Fin (factorBasisDim n r s)) : (m k : ℚ) = (den : ℚ) * c k := by
    have hprod : (den : ℚ) = ((c k).den : ℚ) * ∏ l ∈ Finset.univ.erase k, ((c l).den : ℚ) := by
      dsimp [den]
      have hmul := Finset.mul_prod_erase Finset.univ (fun l ↦ ((c l).den : ℚ)) (Finset.mem_univ k)
      exact_mod_cast hmul.symm
    rw [hprod, mul_comm ((c k).den : ℚ), mul_assoc, Rat.den_mul_eq_num]
    dsimp [m]; push_cast; ring
  have hm_sum : ∑ k : Fin (factorBasisDim n r s), (m k : ℚ) •
      (⟨(malcevBasisLeadingPart n r (e k).1).1,
        malcevBasisLeadingPart_mem (e k).1 (e k).2⟩ :
        freeAlgHomogeneous n s) = 0 := by
    have hmul := congrArg ((den : ℚ) • ·) hc
    rw [smul_zero, Finset.smul_sum] at hmul
    refine Eq.trans ?_ hmul
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul, hm_cast k]; rfl
  let P : FreeNilpotentFactor n r s :=
    (List.ofFn fun k : Fin (factorBasisDim n r s) ↦
      QuotientGroup.mk (factorBasisElem n r s hs1 k) ^ m k).prod
  have hσ_elem (k : Fin (factorBasisDim n r s)) :
      Multiplicative.toAdd (magnusGradedHom n r s hs1 hsr
        (QuotientGroup.mk (factorBasisElem n r s hs1 k))) =
      ⟨(malcevBasisLeadingPart n r (e k).1).1,
        malcevBasisLeadingPart_mem (e k).1 (e k).2⟩ := by
    ext1
    have helem : malcevBasisElem n r (e k).1 = (factorBasisElem n r s hs1 k).1 := by
      dsimp only [malcevBasisElem]
      have hidx : ∀ (s' : ℕ) (hs1' : 1 ≤ s') (hs' : s' = s)
          (hlt' : (e k).1.val - malcevBlockOffset n r s' < factorBasisDim n r s'),
          (factorBasisElem n r s' hs1' ⟨(e k).1.val - malcevBlockOffset n r s', hlt'⟩).1 =
            (factorBasisElem n r s hs1 k).1 := by
        rintro _ _ rfl hlt'; congr 2; ext1; dsimp; simp [e]
      exact hidx (malcevWeight n r (e k).1) (malcevWeight_mem_Icc (e k).1).1 (e k).2 _
    dsimp only [malcevBasisLeadingPart]
    have hmk_eq : ∀ (s' : ℕ) (hs1' : 1 ≤ s') (hsr' : s' ≤ r) (hs' : s' = s)
        (g₁ : ↥(freeNilpotentLCS n r s')) (g₂ : ↥(freeNilpotentLCS n r s)),
        g₁.1 = g₂.1 →
        (Multiplicative.toAdd (magnusGradedHom n r s' hs1' hsr' (QuotientGroup.mk g₁))).1 =
          (Multiplicative.toAdd (magnusGradedHom n r s hs1 hsr (QuotientGroup.mk g₂))).1 := by
      rintro _ _ _ rfl g₁ g₂ hg
      congr 3; exact congrArg QuotientGroup.mk (Subtype.ext hg)
    exact (hmk_eq (malcevWeight n r (e k).1) (malcevWeight_mem_Icc (e k).1).1
      (malcevWeight_mem_Icc (e k).1).2 (e k).2
      ⟨malcevBasisElem n r (e k).1, malcevBasisElem_mem_lcs n r (e k).1⟩
      (factorBasisElem n r s hs1 k) helem).symm
  have hσP : Multiplicative.toAdd (magnusGradedHom n r s hs1 hsr P) = 0 := by
    rw [← hm_sum]
    have hmap : (magnusGradedHom n r s hs1 hsr P) =
        (List.map (magnusGradedHom n r s hs1 hsr) (List.ofFn fun k : Fin (factorBasisDim n r s) ↦
          QuotientGroup.mk (factorBasisElem n r s hs1 k) ^ m k)).prod := by
      dsimp only [P]; rw [map_list_prod]
    rw [hmap, List.map_ofFn]
    have hfun : (List.ofFn (magnusGradedHom n r s hs1 hsr ∘ fun k : Fin (factorBasisDim n r s) ↦
          QuotientGroup.mk (factorBasisElem n r s hs1 k) ^ m k)) =
        List.ofFn fun k : Fin (factorBasisDim n r s) ↦ Multiplicative.ofAdd ((m k : ℚ) •
          (⟨(malcevBasisLeadingPart n r (e k).1).1,
            malcevBasisLeadingPart_mem (e k).1 (e k).2⟩ : freeAlgHomogeneous n s)) := by
      congr 1; ext k
      rw [Function.comp_apply, map_zpow]
      apply Multiplicative.toAdd.injective
      rw [toAdd_ofAdd, toAdd_zpow, ← Int.cast_smul_eq_zsmul ℚ (m k), hσ_elem]
    rw [hfun, Fin.prod_ofFn, ← ofAdd_sum, toAdd_ofAdd]
  have hP1 : P = 1 := magnusGradedHom_injective n r s hs1 hsr
    (Multiplicative.toAdd.injective (by simp [hσP]))
  have haddP : Additive.ofMul P = 0 := by rw [hP1, ofMul_one]
  have hsum_B : ∑ k : Fin (factorBasisDim n r s), m k • B k = 0 := by
    rw [← haddP]
    dsimp only [P]
    have hfun : (fun k : Fin (factorBasisDim n r s) ↦
        QuotientGroup.mk (factorBasisElem n r s hs1 k) ^ m k) =
        fun k : Fin (factorBasisDim n r s) ↦ Additive.toMul (m k • B k) := by
      ext k
      rw [← factorBasisElem_mk n r s hs1 k, toMul_zsmul]
      rfl
    rw [hfun, Fin.prod_ofFn, ← toMul_sum]
    rfl
  have hm0 := Fintype.linearIndependent_iff.mp B.linearIndependent m hsum_B
  obtain ⟨k, hk_ne⟩ := hnot
  have hmk0 : (m k : ℚ) = 0 := by exact_mod_cast hm0 k
  rw [hm_cast k, mul_eq_zero] at hmk0
  exact hk_ne (hmk0.resolve_left hden_ne)

/-- Existence of dual coordinate functionals
$\phi_j : \boldsymbol{A}_{s_j} \to_{\mathbb{Q}} \mathbb{Q}$ satisfying
$\phi_j(\sigma^{(s_j)}(\bar{b}_k)) = \delta_{jk}$ for all $k$ with $s_k = s_j$. -/
theorem exists_dual_functional_malcevBasis (n r : ℕ) (j : Fin (malcevRank n r)) :
    ∃ φ : freeAlgHomogeneous n (malcevWeight n r j) →ₗ[ℚ] ℚ,
      ∀ k : Fin (malcevRank n r), ∀ hwk : malcevWeight n r k = malcevWeight n r j,
        φ ⟨(malcevBasisLeadingPart n r k).1, malcevBasisLeadingPart_mem k hwk⟩ =
          if k = j then 1 else 0 := by
  let s := malcevWeight n r j
  have hs := malcevWeight_mem_Icc j
  let ι := {k : Fin (malcevRank n r) // malcevWeight n r k = s}
  let v : ι → freeAlgHomogeneous n s := fun k ↦
    ⟨(malcevBasisLeadingPart n r k.1).1, malcevBasisLeadingPart_mem k.1 k.2⟩
  have hv : LinearIndependent ℚ v := linearIndependent_malcevBasis_leadingPart n r s hs.1 hs.2
  let j₀ : ι := ⟨j, rfl⟩
  let S := Submodule.span ℚ (Set.range v)
  let f₀ : S →ₗ[ℚ] ℚ :=
    (Finsupp.lapply j₀).comp (Module.Basis.span hv).repr.toLinearMap
  obtain ⟨φ, hφ_ext⟩ := f₀.exists_extend
  refine ⟨φ, fun k hwk ↦ ?_⟩
  let k₀ : ι := ⟨k, hwk⟩
  have hvk : v k₀ ∈ S := Submodule.subset_span ⟨k₀, rfl⟩
  have hev := congrFun (congrArg DFunLike.coe hφ_ext) ⟨v k₀, hvk⟩
  change φ (v k₀) = f₀ ⟨v k₀, hvk⟩ at hev
  rw [hev]
  have hspan_apply : (⟨v k₀, hvk⟩ : S) = (Module.Basis.span hv) k₀ :=
    Subtype.ext (congrArg Subtype.val (Module.Basis.span_apply hv k₀).symm)
  rw [hspan_apply]
  simp only [f₀, LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.repr_self,
    Finsupp.lapply_apply, Finsupp.single_apply]
  split_ifs with heq hkj hkj
  · rfl
  · exact (hkj (congrArg Subtype.val heq)).elim
  · exact (heq (Subtype.ext hkj)).elim
  · rfl

end LeadingPartsAndDuals

end Papers.arxiv_2406_02526
