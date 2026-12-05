module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Pan, Hao Chen, Hongwei Liu, Shengwei
   Liu, "Optimal Few-GHW Linear Codes and Their Subcode Support Weight Distributions",
   arXiv:2408.10005 (v1), https://arxiv.org/abs/2408.10005. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_10005/README.md.
-/

public import Papers.arxiv_2408_10005.ModifiedSolomonStiffler

import PaperLib.InformationTheory.Coding.GriesmerSums
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Generalized Hamming Weights of Modified Solomon–Stiffler Codes (Theorem 4.2(c))

This module formalizes Theorem 4.2(c) (`\label{xxd4}`(c)) and the minimum Hamming distance
formula for modified Solomon–Stiffler codes from Section 4 of Xu Pan, Hao Chen, Hongwei Liu, and
Shengwei Liu, *"Optimal Few-GHW Linear Codes and Their Subcode Support Weight Distributions"*
(`arXiv:2408.10005v1`):

1. **Paired-diagonal disjoint-support subspace witnesses**: constructs witness subspaces
   $W \le \mathbb{F}_q^k$ of dimension $k - r$ realizing the Grassmann lower bounds across all
   three regimes $1 \le r < u_2$, $u_2 \le r < u_3$, and $u_3 \le r \le k$ (repairing the proof
   witness $V_r^\perp = \mathrm{span}\{\mathbf{e}_1, \mathbf{e}_{r+2}, \dots, \mathbf{e}_k\}$ in
   `arXiv:2408.10005v1`, which satisfies $U_3 \subseteq V_r^\perp$ whenever
   $u_2 + u_3 \le k + 1$).
2. **Theorem 4.2(c) and minimum Hamming distance**: proves the three-regime formula for
   $d_r(C)$ ($1 \le r \le k$) and $d(C) = q^{k - 1} - q^{u_2 - 1} - q^{u_3 - 1}$.

## Main declarations

* `Papers.arxiv_2408_10005.generalizedHammingWeight_modifiedSolomonStifflerCode`:
  Theorem 4.2(c) (`\label{xxd4}`(c)).
* `Papers.arxiv_2408_10005.hammingMinDist_modifiedSolomonStifflerCode`: minimum Hamming
  distance $d(C) = q^{k - 1} - q^{u_2 - 1} - q^{u_3 - 1}$.

## Source correspondence

* `main.tex` (`arXiv:2408.10005v1`), Section 4,
  Theorem `\label{xxd4}`(c).

## Formalization notes

* In the proof of Theorem 4.2(c) (`\label{xxd4}`(c)) for $1 \le r < u_2$, the witness subspace
  $V_r^\perp = \mathrm{span}\{\mathbf{e}_1, \mathbf{e}_{r+2}, \dots, \mathbf{e}_k\}$ satisfies
  $U_3 \subseteq V_r^\perp$ (since $r + 2 \le u_2 + 1 \le k - u_3 + 2$) and thus
  $\dim(U_3 \sqcap V_r^\perp) = u_3 \neq u_3 - r$; we replace it with a paired-diagonal witness
  achieving $\dim(U_2 \sqcap W) = u_2 - r$ and $\dim(U_3 \sqcap W) = u_3 - r$.
-/

@[expose] public section

open Finset Function Matrix InformationTheory TauCeti

namespace Papers.arxiv_2408_10005

/-! ### Generalized Hamming weights and minimum distance (Theorem 4.2(c)) -/

section GeneralizedHammingWeights

private lemma linearIndependent_row_modifiedSolomonStifflerGen
    (F : Type*) [Field F] [Finite F] {u₂ u₃ k : ℕ}
    (hu₂1 : 1 < u₂) (hu₂₃ : u₂ < u₃) (hu₃k : u₃ < k) (hsum : u₂ + u₃ ≤ k + 1) :
    LinearIndependent F (modifiedSolomonStifflerGen F u₂ u₃ k).row := by
  have hinj := injective_vecMulLinear_modifiedSolomonStifflerGen F hu₂1 hu₂₃ hu₃k hsum
  refine Fintype.linearIndependent_iff.mpr fun a ha i ↦ ?_
  have hvec : (modifiedSolomonStifflerGen F u₂ u₃ k).vecMulLinear a = 0 := by
    ext j
    rw [Matrix.vecMulLinear_apply, Matrix.vecMul_eq_sum]
    exact congrFun ha j
  exact congrFun (hinj (hvec.trans (map_zero _).symm)) i

private noncomputable def singleVec (F : Type*) [Field F] (k i : ℕ) : Fin k → F :=
  if hi : i < k then Pi.single ⟨i, hi⟩ (1 : F) else 0

private def singleSupp (k i : ℕ) : Finset (Fin k) :=
  if hi : i < k then {⟨i, hi⟩} else ∅

private noncomputable def pairVec (F : Type*) [Field F] (k i j : ℕ) : Fin k → F :=
  singleVec F k i + singleVec F k j

private def pairSupp (k i j : ℕ) : Finset (Fin k) :=
  singleSupp k i ∪ singleSupp k j

private lemma singleVec_ne_zero_iff {F : Type*} [Field F] {k i : ℕ} (hi : i < k) (idx : Fin k) :
    singleVec F k i idx ≠ 0 ↔ idx ∈ singleSupp k i := by
  simp [singleVec, singleSupp, hi, Pi.single_apply, eq_comm]

private lemma pairVec_ne_zero_iff {F : Type*} [Field F] {k i j : ℕ}
    (hij : i < j) (hj : j < k) (idx : Fin k) :
    pairVec F k i j idx ≠ 0 ↔ idx ∈ pairSupp k i j := by
  have hi : i < k := hij.trans hj
  have hij_ne : i ≠ j := by omega
  simp only [pairVec, pairSupp, Pi.add_apply, singleVec, singleSupp, hi, hj, ↓reduceDIte,
    Finset.mem_union, Finset.mem_singleton, Pi.single_apply, Fin.ext_iff]
  by_cases h1 : idx.1 = i <;> by_cases h2 : idx.1 = j
  · omega
  · simp [h1, hij_ne]
  · simp [h2, hij_ne.symm]
  · simp [h1, h2]

private lemma singleSupp_nonempty {k i : ℕ} (hi : i < k) : (singleSupp k i).Nonempty := by
  simp [singleSupp, hi]

private lemma pairSupp_nonempty {k i j : ℕ} (hij : i < j) (hj : j < k) :
    (pairSupp k i j).Nonempty := by
  simp [pairSupp, singleSupp, hij.trans hj]

private lemma mem_singleSupp_iff {k i : ℕ} (hi : i < k) (idx : Fin k) :
    idx ∈ singleSupp k i ↔ idx.1 = i := by
  simp [singleSupp, hi, Fin.ext_iff]

private lemma mem_pairSupp_iff {k i j : ℕ} (hij : i < j) (hj : j < k) (idx : Fin k) :
    idx ∈ pairSupp k i j ↔ idx.1 = i ∨ idx.1 = j := by
  simp [pairSupp, singleSupp, hij.trans hj, hj, Fin.ext_iff]

private lemma pairwise_disjoint_of_mem {m k : ℕ} (supp : Fin m → Finset (Fin k))
    (P : Fin m → Fin k → Prop)
    (hmem : ∀ a idx, idx ∈ supp a ↔ P a idx)
    (huniq : ∀ a b idx, P a idx → P b idx → a.1 = b.1) :
    Pairwise fun a b ↦ Disjoint (supp a) (supp b) := by
  intro a b hab
  refine Finset.disjoint_left.mpr fun idx ha hb ↦ ?_
  rw [hmem] at ha hb
  exact hab (Fin.ext (huniq a b idx ha hb))

private lemma filter_subset_eq_empty {m k : ℕ} (supp : Fin m → Finset (Fin k))
    (Q : Fin k → Prop) [DecidablePred Q] (hne : ∀ a, (supp a).Nonempty)
    (hnot : ∀ a idx, idx ∈ supp a → ¬ Q idx) :
    (Finset.univ.filter fun a : Fin m ↦ supp a ⊆ Finset.univ.filter Q) = ∅ := by
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  intro h
  obtain ⟨idx, hidx⟩ := hne a
  exact hnot a idx hidx (Finset.mem_filter.mp (h hidx)).2

private lemma witness_lt_u₂_aux (F : Type*) [Field F] {u₂ u₃ k r m d₃ b₁ b₂ b₃ c₃ : ℕ}
    (hu₂1 : 1 < u₂) (hu₂₃ : u₂ < u₃) (hu₃k : u₃ < k) (hsum : u₂ + u₃ ≤ k + 1)
    (hr1 : 1 ≤ r) (hru₂ : r < u₂)
    (hm : m + r = k) (hd₃ : d₃ + r = u₃) (hb₁ : b₁ + r = u₂) (hb₂ : b₂ + u₃ + r = k + 1)
    (hb₃ : b₃ + 2 * r = k) (hc₃ : c₃ + u₃ = k + 1) :
    ∃ W : Submodule F (Fin k → F),
      Module.finrank F W = m ∧
      Module.finrank F ↥(mssSubspace1 F k ⊓ W) = 1 ∧
      Module.finrank F ↥(mssSubspace2 F u₂ k ⊓ W) = b₁ ∧
      Module.finrank F ↥(mssSubspace3 F u₃ k ⊓ W) = d₃ := by
  let v : Fin m → (Fin k → F) := fun a ↦
    if a.1 = 0 then singleVec F k 0
    else if a.1 < b₁ then singleVec F k a.1
    else if a.1 < b₂ then singleVec F k (a.1 + r)
    else if a.1 < b₃ then singleVec F k (a.1 + 2 * r)
    else pairVec F k (a.1 - b₃ + b₁) (a.1 - b₃ + c₃)
  let supp : Fin m → Finset (Fin k) := fun a ↦
    if a.1 = 0 then singleSupp k 0
    else if a.1 < b₁ then singleSupp k a.1
    else if a.1 < b₂ then singleSupp k (a.1 + r)
    else if a.1 < b₃ then singleSupp k (a.1 + 2 * r)
    else pairSupp k (a.1 - b₃ + b₁) (a.1 - b₃ + c₃)
  have hmem_iff : ∀ (a : Fin m) (idx : Fin k), idx ∈ supp a ↔
      (a.1 = 0 ∧ idx.1 = 0) ∨
      (a.1 ≠ 0 ∧ a.1 < b₁ ∧ idx.1 = a.1) ∨
      (b₁ ≤ a.1 ∧ a.1 < b₂ ∧ idx.1 = a.1 + r) ∨
      (b₂ ≤ a.1 ∧ a.1 < b₃ ∧ idx.1 = a.1 + 2 * r) ∨
      (b₃ ≤ a.1 ∧ (idx.1 + b₃ = a.1 + b₁ ∨ idx.1 + b₃ = a.1 + c₃)) := by
    intro a idx
    have ha := a.2
    dsimp only [supp]
    split_ifs with h0 h1 h2 h3
    · rw [mem_singleSupp_iff (by omega)]; omega
    · rw [mem_singleSupp_iff (by omega)]; omega
    · rw [mem_singleSupp_iff (by omega)]; omega
    · rw [mem_singleSupp_iff (by omega)]; omega
    · rw [mem_pairSupp_iff (by omega) (by omega)]; omega
  have hsupp : ∀ a idx, v a idx ≠ 0 ↔ idx ∈ supp a := by
    intro a idx
    have ha := a.2
    dsimp only [v, supp]
    split_ifs with h0 h1 h2 h3
    · exact singleVec_ne_zero_iff (by omega) idx
    · exact singleVec_ne_zero_iff (by omega) idx
    · exact singleVec_ne_zero_iff (by omega) idx
    · exact singleVec_ne_zero_iff (by omega) idx
    · exact pairVec_ne_zero_iff (by omega) (by omega) idx
  have hne : ∀ a, (supp a).Nonempty := by
    intro a
    have ha := a.2
    dsimp only [supp]
    split_ifs with h0 h1 h2 h3
    · exact singleSupp_nonempty (by omega)
    · exact singleSupp_nonempty (by omega)
    · exact singleSupp_nonempty (by omega)
    · exact singleSupp_nonempty (by omega)
    · exact pairSupp_nonempty (by omega) (by omega)
  have hdisj : Pairwise fun a b ↦ Disjoint (supp a) (supp b) :=
    pairwise_disjoint_of_mem supp _ hmem_iff fun a b idx ha hb ↦ by omega
  obtain ⟨_, hdimW, hinter⟩ := finrank_inter_disjointSupportSpan v supp hsupp hne hdisj
  refine ⟨Submodule.span F (Set.range v), hdimW, ?_, ?_, ?_⟩ <;> clear hdimW
  · rw [mssSubspace1_def, hinter]
    have hfilt : (Finset.univ.filter fun a : Fin m ↦
        supp a ⊆ Finset.univ.filter fun i : Fin k ↦ i.1 = 0) = {⟨0, by omega⟩} := by
      ext a
      have ha := a.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      constructor
      · intro h
        obtain ⟨idx, hidx⟩ := hne a
        have h0 := (Finset.mem_filter.mp (h hidx)).2
        rw [hmem_iff] at hidx
        omega
      · intro ha0 idx hidx
        rw [hmem_iff] at hidx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    rw [hfilt, Finset.card_singleton]
  · rw [mssSubspace2_def, hinter]
    have hfilt : (Finset.univ.filter fun a : Fin m ↦
        supp a ⊆ Finset.univ.filter fun i : Fin k ↦ i.1 < u₂) =
        Finset.univ.filter fun a : Fin m ↦ a.1 < b₁ := by
      ext a
      have ha := a.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        by_cases hpair : b₃ ≤ a.1
        · have hlt := (Finset.mem_filter.mp (h ((hmem_iff a ⟨a.1 - b₃ + c₃, by omega⟩).mpr
            (Or.inr (Or.inr (Or.inr (Or.inr ⟨hpair, Or.inr (by dsimp only; omega)⟩))))))).2
          dsimp only at hlt
          omega
        · obtain ⟨idx, hidx⟩ := hne a
          have hlt := (Finset.mem_filter.mp (h hidx)).2
          rw [hmem_iff] at hidx
          omega
      · intro ha_lt idx hidx
        rw [hmem_iff] at hidx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    rw [hfilt, card_filter_lt_fin (by omega)]
  · rw [mssSubspace3_def, show k + 1 - u₃ = c₃ by omega, hinter]
    have hfilt : (Finset.univ.filter fun a : Fin m ↦
        supp a ⊆ Finset.univ.filter fun i : Fin k ↦ i.1 = 0 ∨ c₃ ≤ i.1) =
        Finset.univ.filter fun a : Fin m ↦ a.1 = 0 ∨ (b₂ ≤ a.1 ∧ a.1 < b₃) := by
      ext a
      have ha := a.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        by_cases hpair : b₃ ≤ a.1
        · have hsub := (Finset.mem_filter.mp (h ((hmem_iff a ⟨a.1 - b₃ + b₁, by omega⟩).mpr
            (Or.inr (Or.inr (Or.inr (Or.inr ⟨hpair, Or.inl (by dsimp only; omega)⟩))))))).2
          dsimp only at hsub
          omega
        · obtain ⟨idx, hidx⟩ := hne a
          have hsub := (Finset.mem_filter.mp (h hidx)).2
          rw [hmem_iff] at hidx
          omega
      · intro ha_mem idx hidx
        rw [hmem_iff] at hidx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    rw [hfilt, ← Fintype.card_coe]
    refine (Fintype.card_congr ?_).trans (Fintype.card_fin d₃)
    exact
      { toFun := fun a ↦ ⟨if a.1.1 = 0 then 0 else a.1.1 - b₂ + 1, by
          have ha := (Finset.mem_filter.mp a.2).2
          split_ifs <;> omega⟩
        invFun := fun j ↦ ⟨⟨if j.1 = 0 then 0 else b₂ + (j.1 - 1), by
          have hj := j.2
          split_ifs <;> omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hj := j.2
            dsimp only
            split_ifs <;> omega⟩⟩
        left_inv := fun a ↦ by
          have ha := (Finset.mem_filter.mp a.2).2
          refine Subtype.ext (Fin.ext ?_)
          dsimp only
          rcases ha with h0 | ⟨hb₂a, hab₃⟩
          · simp [h0]
          · have hne0 : a.1.1 ≠ 0 := by omega
            have hne1 : a.1.1 - b₂ + 1 ≠ 0 := by omega
            simp only [hne0, ↓reduceIte, hne1, Nat.add_sub_cancel]
            omega
        right_inv := fun j ↦ by
          have hj := j.2
          refine Fin.ext ?_
          dsimp only
          by_cases hj0 : j.1 = 0
          · simp [hj0]
          · have hne0 : b₂ + (j.1 - 1) ≠ 0 := by omega
            simp only [hj0, ↓reduceIte, hne0]
            omega }

private lemma witness_subspace_lt_u₂ (F : Type*) [Field F] {u₂ u₃ k r : ℕ}
    (hu₂1 : 1 < u₂) (hu₂₃ : u₂ < u₃) (hu₃k : u₃ < k) (hsum : u₂ + u₃ ≤ k + 1)
    (hr1 : 1 ≤ r) (hru₂ : r < u₂) :
    ∃ W : Submodule F (Fin k → F),
      Module.finrank F W = k - r ∧
      Module.finrank F ↥(mssSubspace1 F k ⊓ W) = 1 ∧
      Module.finrank F ↥(mssSubspace2 F u₂ k ⊓ W) = u₂ - r ∧
      Module.finrank F ↥(mssSubspace3 F u₃ k ⊓ W) = u₃ - r :=
  witness_lt_u₂_aux F hu₂1 hu₂₃ hu₃k hsum hr1 hru₂ (by omega : k - r + r = k)
    (by omega : u₃ - r + r = u₃) (by omega : u₂ - r + r = u₂)
    (by omega : k + 1 - u₃ - r + u₃ + r = k + 1)
    (by omega : k - 2 * r + 2 * r = k) (by omega : k + 1 - u₃ + u₃ = k + 1)

private lemma witness_u₂_le_lt_u₃_aux (F : Type*) [Field F] {u₂ u₃ k r m d₃ b₁ b₂ c₃ c₄ : ℕ}
    (hu₂1 : 1 < u₂) (hu₂r : u₂ ≤ r) (hru₃ : r < u₃)
    (hm : m + r = k) (hd₃ : d₃ + r = u₃) (hb₁ : b₁ + u₂ + u₃ = k + 1)
    (hb₂ : b₂ + u₂ + r = k + 1) (hc₃ : c₃ + u₃ = k + 1) (hc₄ : c₄ + u₃ = k + r) :
    ∃ W : Submodule F (Fin k → F),
      Module.finrank F W = m ∧
      Module.finrank F ↥(mssSubspace1 F k ⊓ W) = 0 ∧
      Module.finrank F ↥(mssSubspace2 F u₂ k ⊓ W) = 0 ∧
      Module.finrank F ↥(mssSubspace3 F u₃ k ⊓ W) = d₃ := by
  let v : Fin m → (Fin k → F) := fun a ↦
    if a.1 < b₁ then singleVec F k (u₂ + a.1)
    else if a.1 < b₂ then singleVec F k (a.1 - b₁ + c₄)
    else pairVec F k (1 + (a.1 - b₂)) (c₃ + (a.1 - b₂))
  let supp : Fin m → Finset (Fin k) := fun a ↦
    if a.1 < b₁ then singleSupp k (u₂ + a.1)
    else if a.1 < b₂ then singleSupp k (a.1 - b₁ + c₄)
    else pairSupp k (1 + (a.1 - b₂)) (c₃ + (a.1 - b₂))
  have hmem_iff : ∀ (a : Fin m) (idx : Fin k), idx ∈ supp a ↔
      (a.1 < b₁ ∧ idx.1 = u₂ + a.1) ∨
      (b₁ ≤ a.1 ∧ a.1 < b₂ ∧ idx.1 + b₁ = a.1 + c₄) ∨
      (b₂ ≤ a.1 ∧ (idx.1 + b₂ = 1 + a.1 ∨ idx.1 + b₂ = c₃ + a.1)) := by
    intro a idx
    have ha := a.2
    dsimp only [supp]
    split_ifs with h1 h2
    · rw [mem_singleSupp_iff (by omega)]; omega
    · rw [mem_singleSupp_iff (by omega)]; omega
    · rw [mem_pairSupp_iff (by omega) (by omega)]; omega
  have hsupp : ∀ a idx, v a idx ≠ 0 ↔ idx ∈ supp a := by
    intro a idx
    have ha := a.2
    dsimp only [v, supp]
    split_ifs with h1 h2
    · exact singleVec_ne_zero_iff (by omega) idx
    · exact singleVec_ne_zero_iff (by omega) idx
    · exact pairVec_ne_zero_iff (by omega) (by omega) idx
  have hne : ∀ a, (supp a).Nonempty := by
    intro a
    have ha := a.2
    dsimp only [supp]
    split_ifs with h1 h2
    · exact singleSupp_nonempty (by omega)
    · exact singleSupp_nonempty (by omega)
    · exact pairSupp_nonempty (by omega) (by omega)
  have hdisj : Pairwise fun a b ↦ Disjoint (supp a) (supp b) :=
    pairwise_disjoint_of_mem supp _ hmem_iff fun a b idx ha hb ↦ by omega
  obtain ⟨_, hdimW, hinter⟩ := finrank_inter_disjointSupportSpan v supp hsupp hne hdisj
  refine ⟨Submodule.span F (Set.range v), hdimW, ?_, ?_, ?_⟩ <;> clear hdimW
  · rw [mssSubspace1_def, hinter,
      filter_subset_eq_empty supp (fun i : Fin k ↦ i.1 = 0) hne fun a idx hidx ↦ by
        rw [hmem_iff] at hidx; omega,
      Finset.card_empty]
  · rw [mssSubspace2_def, hinter]
    have hfilt : (Finset.univ.filter fun a : Fin m ↦
        supp a ⊆ Finset.univ.filter fun i : Fin k ↦ i.1 < u₂) = ∅ := by
      ext a
      have ha := a.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro h
      by_cases hpair : b₂ ≤ a.1
      · have hlt := (Finset.mem_filter.mp (h ((hmem_iff a ⟨c₃ + (a.1 - b₂), by omega⟩).mpr
          (Or.inr (Or.inr ⟨hpair, Or.inr (by dsimp only; omega)⟩))))).2
        dsimp only at hlt
        omega
      · obtain ⟨idx, hidx⟩ := hne a
        have hlt := (Finset.mem_filter.mp (h hidx)).2
        rw [hmem_iff] at hidx
        omega
    rw [hfilt, Finset.card_empty]
  · rw [mssSubspace3_def, show k + 1 - u₃ = c₃ by omega, hinter]
    have hfilt : (Finset.univ.filter fun a : Fin m ↦
        supp a ⊆ Finset.univ.filter fun i : Fin k ↦ i.1 = 0 ∨ c₃ ≤ i.1) =
        Finset.univ.filter fun a : Fin m ↦ b₁ ≤ a.1 ∧ a.1 < b₂ := by
      ext a
      have ha := a.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        by_cases hpair : b₂ ≤ a.1
        · have hsub := (Finset.mem_filter.mp (h ((hmem_iff a ⟨1 + (a.1 - b₂), by omega⟩).mpr
            (Or.inr (Or.inr ⟨hpair, Or.inl (by dsimp only; omega)⟩))))).2
          dsimp only at hsub
          omega
        · obtain ⟨idx, hidx⟩ := hne a
          have hsub := (Finset.mem_filter.mp (h hidx)).2
          rw [hmem_iff] at hidx
          omega
      · intro ha_mem idx hidx
        rw [hmem_iff] at hidx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    rw [hfilt, ← Fintype.card_coe]
    refine (Fintype.card_congr ?_).trans (Fintype.card_fin d₃)
    exact
      { toFun := fun a ↦ ⟨a.1.1 - b₁, by have ha := (Finset.mem_filter.mp a.2).2; omega⟩
        invFun := fun j ↦ ⟨⟨b₁ + j.1, by have hj := j.2; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨by dsimp only; omega, by dsimp only; have hj := j.2; omega⟩⟩⟩
        left_inv := fun a ↦ by
          have ha := (Finset.mem_filter.mp a.2).2
          exact Subtype.ext (Fin.ext (by dsimp only; omega))
        right_inv := fun j ↦ Fin.ext (by dsimp only; omega) }

private lemma witness_subspace_u₂_le_lt_u₃ (F : Type*) [Field F] {u₂ u₃ k r : ℕ}
    (hu₂1 : 1 < u₂) (_hu₂₃ : u₂ < u₃) (hu₃k : u₃ < k) (hsum : u₂ + u₃ ≤ k + 1)
    (hu₂r : u₂ ≤ r) (hru₃ : r < u₃) :
    ∃ W : Submodule F (Fin k → F),
      Module.finrank F W = k - r ∧
      Module.finrank F ↥(mssSubspace1 F k ⊓ W) = 0 ∧
      Module.finrank F ↥(mssSubspace2 F u₂ k ⊓ W) = 0 ∧
      Module.finrank F ↥(mssSubspace3 F u₃ k ⊓ W) = u₃ - r :=
  witness_u₂_le_lt_u₃_aux F hu₂1 hu₂r hru₃ (by omega : k - r + r = k)
    (by omega : u₃ - r + r = u₃)
    (by omega : k + 1 - u₂ - u₃ + u₂ + u₃ = k + 1)
    (by omega : k + 1 - u₂ - r + u₂ + r = k + 1)
    (by omega : k + 1 - u₃ + u₃ = k + 1)
    (by omega : k + r - u₃ + u₃ = k + r)

private lemma witness_u₃_le_aux (F : Type*) [Field F] {u₂ u₃ k r m b₁ c₃ : ℕ}
    (hu₂1 : 1 < u₂) (hu₂₃ : u₂ < u₃) (hu₃r : u₃ ≤ r)
    (hm : m + r = k) (hb₁ : b₁ + u₂ + u₃ = k + 1) (hc₃ : c₃ + u₃ = k + 1) :
    ∃ W : Submodule F (Fin k → F),
      Module.finrank F W = m ∧
      Module.finrank F ↥(mssSubspace1 F k ⊓ W) = 0 ∧
      Module.finrank F ↥(mssSubspace2 F u₂ k ⊓ W) = 0 ∧
      Module.finrank F ↥(mssSubspace3 F u₃ k ⊓ W) = 0 := by
  let v : Fin m → (Fin k → F) := fun a ↦
    if a.1 < b₁ then singleVec F k (u₂ + a.1)
    else pairVec F k (1 + (a.1 - b₁)) (c₃ + (a.1 - b₁))
  let supp : Fin m → Finset (Fin k) := fun a ↦
    if a.1 < b₁ then singleSupp k (u₂ + a.1)
    else pairSupp k (1 + (a.1 - b₁)) (c₃ + (a.1 - b₁))
  have hmem_iff : ∀ (a : Fin m) (idx : Fin k), idx ∈ supp a ↔
      (a.1 < b₁ ∧ idx.1 = u₂ + a.1) ∨
      (b₁ ≤ a.1 ∧ (idx.1 + b₁ = 1 + a.1 ∨ idx.1 + b₁ = c₃ + a.1)) := by
    intro a idx
    have ha := a.2
    dsimp only [supp]
    split_ifs with h1
    · rw [mem_singleSupp_iff (by omega)]; omega
    · rw [mem_pairSupp_iff (by omega) (by omega)]; omega
  have hsupp : ∀ a idx, v a idx ≠ 0 ↔ idx ∈ supp a := by
    intro a idx
    have ha := a.2
    dsimp only [v, supp]
    split_ifs with h1
    · exact singleVec_ne_zero_iff (by omega) idx
    · exact pairVec_ne_zero_iff (by omega) (by omega) idx
  have hne : ∀ a, (supp a).Nonempty := by
    intro a
    have ha := a.2
    dsimp only [supp]
    split_ifs with h1
    · exact singleSupp_nonempty (by omega)
    · exact pairSupp_nonempty (by omega) (by omega)
  have hdisj : Pairwise fun a b ↦ Disjoint (supp a) (supp b) :=
    pairwise_disjoint_of_mem supp _ hmem_iff fun a b idx ha hb ↦ by omega
  obtain ⟨_, hdimW, hinter⟩ := finrank_inter_disjointSupportSpan v supp hsupp hne hdisj
  refine ⟨Submodule.span F (Set.range v), hdimW, ?_, ?_, ?_⟩ <;> clear hdimW
  · rw [mssSubspace1_def, hinter,
      filter_subset_eq_empty supp (fun i : Fin k ↦ i.1 = 0) hne fun a idx hidx ↦ by
        rw [hmem_iff] at hidx; omega,
      Finset.card_empty]
  · rw [mssSubspace2_def, hinter]
    have hfilt : (Finset.univ.filter fun a : Fin m ↦
        supp a ⊆ Finset.univ.filter fun i : Fin k ↦ i.1 < u₂) = ∅ := by
      ext a
      have ha := a.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro h
      by_cases hpair : b₁ ≤ a.1
      · have hlt := (Finset.mem_filter.mp (h ((hmem_iff a ⟨c₃ + (a.1 - b₁), by omega⟩).mpr
          (Or.inr ⟨hpair, Or.inr (by dsimp only; omega)⟩)))).2
        dsimp only at hlt
        omega
      · obtain ⟨idx, hidx⟩ := hne a
        have hlt := (Finset.mem_filter.mp (h hidx)).2
        rw [hmem_iff] at hidx
        omega
    rw [hfilt, Finset.card_empty]
  · rw [mssSubspace3_def, show k + 1 - u₃ = c₃ by omega, hinter]
    have hfilt : (Finset.univ.filter fun a : Fin m ↦
        supp a ⊆ Finset.univ.filter fun i : Fin k ↦ i.1 = 0 ∨ c₃ ≤ i.1) = ∅ := by
      ext a
      have ha := a.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro h
      by_cases hpair : b₁ ≤ a.1
      · have hsub := (Finset.mem_filter.mp (h ((hmem_iff a ⟨1 + (a.1 - b₁), by omega⟩).mpr
          (Or.inr ⟨hpair, Or.inl (by dsimp only; omega)⟩)))).2
        dsimp only at hsub
        omega
      · obtain ⟨idx, hidx⟩ := hne a
        have hsub := (Finset.mem_filter.mp (h hidx)).2
        rw [hmem_iff] at hidx
        omega
    rw [hfilt, Finset.card_empty]

private lemma witness_subspace_u₃_le (F : Type*) [Field F] {u₂ u₃ k r : ℕ}
    (hu₂1 : 1 < u₂) (hu₂₃ : u₂ < u₃) (hu₃k : u₃ < k) (hsum : u₂ + u₃ ≤ k + 1)
    (hu₃r : u₃ ≤ r) (hrk : r ≤ k) :
    ∃ W : Submodule F (Fin k → F),
      Module.finrank F W = k - r ∧
      Module.finrank F ↥(mssSubspace1 F k ⊓ W) = 0 ∧
      Module.finrank F ↥(mssSubspace2 F u₂ k ⊓ W) = 0 ∧
      Module.finrank F ↥(mssSubspace3 F u₃ k ⊓ W) = 0 :=
  witness_u₃_le_aux F hu₂1 hu₂₃ hu₃r (by omega : k - r + r = k)
    (by omega : k + 1 - u₂ - u₃ + u₂ + u₃ = k + 1)
    (by omega : k + 1 - u₃ + u₃ = k + 1)

private lemma finrank_inter_subspace_ge {F : Type*} [Field F] {k r : ℕ}
    (U W : Submodule F (Fin k → F)) (hW : Module.finrank F W = k - r) :
    Module.finrank F U - r ≤ Module.finrank F ↥(U ⊓ W) := by
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq U W
  have hle : Module.finrank F ↥(U ⊔ W) ≤ k := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_mono (le_top : U ⊔ W ≤ ⊤)
  omega

private lemma pow_sub_pow_div_sub_one_eq_mul_sum {q a b : ℕ} (hq : 2 ≤ q) (hab : a ≤ b) :
    (q ^ b - q ^ a) / (q - 1) = q ^ a * ∑ i ∈ Finset.range (b - a), q ^ i := by
  have hpow : q ^ b - q ^ a = q ^ a * (q ^ (b - a) - 1) := by
    have hadd : q ^ b = q ^ a * q ^ (b - a) := by
      rw [← pow_add, Nat.add_sub_cancel' hab]
    rw [hadd, Nat.mul_sub_left_distrib, mul_one]
  rw [hpow, ← InformationTheory.sub_one_mul_sum_range_pow q (b - a)]
  have hcomm : q ^ a * ((q - 1) * ∑ i ∈ Finset.range (b - a), q ^ i) =
      (q - 1) * (q ^ a * ∑ i ∈ Finset.range (b - a), q ^ i) := by
    ring
  rw [hcomm, Nat.mul_div_cancel_left _ (by omega)]

private lemma mul_sub_one_pow_sub_pow {q a b : ℕ} (hq : 2 ≤ q) (hab : a ≤ b) :
    (q - 1) * ((q ^ b - q ^ a) / (q - 1)) = q ^ b - q ^ a := by
  have h1 : 1 ≤ q ^ a := Nat.one_le_pow _ _ (by omega)
  have h2 : q ^ a ≤ q ^ b := Nat.pow_le_pow_right (by omega) hab
  have hb : (q - 1) * ((q ^ b - 1) / (q - 1)) = q ^ b - 1 := by
    rw [pow_sub_one_div_sub_one_eq_sum_range hq, InformationTheory.sub_one_mul_sum_range_pow]
  have ha : (q - 1) * ((q ^ a - 1) / (q - 1)) = q ^ a - 1 := by
    rw [pow_sub_one_div_sub_one_eq_sum_range hq, InformationTheory.sub_one_mul_sum_range_pow]
  rw [pow_sub_pow_div_sub_one_eq_sub hq hab, Nat.mul_sub_left_distrib, hb, ha]
  omega

private lemma ghw_mss_regime1 {q u₂ u₃ k r : ℕ} (hq : 2 ≤ q)
    (_hu₂1 : 1 < u₂) (hu₂₃ : u₂ < u₃) (hu₃k : u₃ < k) (hr1 : 1 ≤ r) (hru₂ : r < u₂) :
    ((q ^ k - 1) / (q - 1) - (q ^ u₂ - 1) / (q - 1) - (q ^ u₃ - 1) / (q - 1) + 1) -
      ((q ^ (k - r) - 1) / (q - 1) + 1 - (q ^ (u₂ - r) - 1) / (q - 1) -
        (q ^ (u₃ - r) - 1) / (q - 1)) =
      (q ^ k - q ^ (k - r) - (q ^ u₂ - q ^ (u₂ - r)) - (q ^ u₃ - q ^ (u₃ - r))) / (q - 1) := by
  have hk_sub := pow_sub_pow_div_sub_one_eq_sub hq (by omega : k - r ≤ k)
  have hu₂_sub := pow_sub_pow_div_sub_one_eq_sub hq (by omega : u₂ - r ≤ u₂)
  have hu₃_sub := pow_sub_pow_div_sub_one_eq_sub hq (by omega : u₃ - r ≤ u₃)
  have hmk := pow_sub_pow_div_sub_one_eq_mul_sum hq (by omega : k - r ≤ k)
  have hmu₂ := pow_sub_pow_div_sub_one_eq_mul_sum hq (by omega : u₂ - r ≤ u₂)
  have hmu₃ := pow_sub_pow_div_sub_one_eq_mul_sum hq (by omega : u₃ - r ≤ u₃)
  rw [show k - (k - r) = r by omega] at hmk
  rw [show u₂ - (u₂ - r) = r by omega] at hmu₂
  rw [show u₃ - (u₃ - r) = r by omega] at hmu₃
  have hlt := pow_sub_add_pow_sub_lt hq (by omega : 1 ≤ u₂ - r + 1)
    (by omega : u₂ - r + 1 < u₃ - r + 1) (by omega : u₃ - r + 1 < k - r + 1)
  simp only [Nat.add_sub_cancel] at hlt
  have hdiv_le : (q ^ u₂ - q ^ (u₂ - r)) / (q - 1) + (q ^ u₃ - q ^ (u₃ - r)) / (q - 1) ≤
      (q ^ k - q ^ (k - r)) / (q - 1) := by
    rw [hmk, hmu₂, hmu₃, ← Nat.add_mul]
    exact Nat.mul_le_mul_right _ hlt.le
  have hk_div := mul_sub_one_pow_sub_pow hq (by omega : k - r ≤ k)
  have hu₂_div := mul_sub_one_pow_sub_pow hq (by omega : u₂ - r ≤ u₂)
  have hu₃_div := mul_sub_one_pow_sub_pow hq (by omega : u₃ - r ≤ u₃)
  have hpow_le : (q ^ u₂ - q ^ (u₂ - r)) + (q ^ u₃ - q ^ (u₃ - r)) ≤ q ^ k - q ^ (k - r) := by
    have hmul_le := Nat.mul_le_mul_left (q - 1) hdiv_le
    rw [Nat.mul_add, hu₂_div, hu₃_div, hk_div] at hmul_le
    exact hmul_le
  have hdiv_sub : (q ^ k - q ^ (k - r) - (q ^ u₂ - q ^ (u₂ - r)) - (q ^ u₃ - q ^ (u₃ - r))) /
      (q - 1) = (q ^ k - q ^ (k - r)) / (q - 1) - (q ^ u₂ - q ^ (u₂ - r)) / (q - 1) -
      (q ^ u₃ - q ^ (u₃ - r)) / (q - 1) := by
    refine (Nat.eq_div_of_mul_eq_right (by omega) ?_).symm
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, hk_div, hu₂_div, hu₃_div]
  rw [hk_sub, hu₂_sub, hu₃_sub] at hdiv_le
  rw [hdiv_sub, hk_sub, hu₂_sub, hu₃_sub]
  set A := (q ^ k - 1) / (q - 1)
  set B := (q ^ u₂ - 1) / (q - 1)
  set C := (q ^ u₃ - 1) / (q - 1)
  set A' := (q ^ (k - r) - 1) / (q - 1)
  set B' := (q ^ (u₂ - r) - 1) / (q - 1)
  set C' := (q ^ (u₃ - r) - 1) / (q - 1)
  have h1 : B + C ≤ A := pow_div_add_pow_div_le hq (by omega) hu₃k
  have h2 : B' + C' ≤ A' := pow_div_add_pow_div_le hq (by omega) (by omega)
  have h3 : A' ≤ A := pow_sub_one_div_sub_one_mono hq (by omega)
  have h4 : B' ≤ B := pow_sub_one_div_sub_one_mono hq (by omega)
  have h5 : C' ≤ C := pow_sub_one_div_sub_one_mono hq (by omega)
  have h1a : B ≤ A := le_trans (Nat.le_add_right B C) h1
  have h1b : C ≤ A - B := Nat.le_sub_of_add_le' h1
  have h2a : B' ≤ A' + 1 := le_trans (Nat.le_add_right B' C') (Nat.le_succ_of_le h2)
  have h2b : C' ≤ A' + 1 - B' := Nat.le_sub_of_add_le' (Nat.le_succ_of_le h2)
  have hdiv_le' : C - C' ≤ (A - A') - (B - B') := Nat.le_sub_of_add_le' hdiv_le
  have hsub_AB : B - B' ≤ A - A' := le_trans (Nat.le_add_right _ _) hdiv_le
  have hsub_le : A' + 1 - B' - C' ≤ A - B - C + 1 := by
    have ha : A' - B' - C' ≤ A - B - C := by
      zify [h1a, h1b, le_trans (Nat.le_add_right B' C') h2, Nat.le_sub_of_add_le' h2]
      zify [h3, h4, h5] at hdiv_le
      linarith
    have hb : A' + 1 - B' - C' = (A' - B' - C') + 1 := by
      zify [h2a, h2b, le_trans (Nat.le_add_right B' C') h2, Nat.le_sub_of_add_le' h2]
      ring
    omega
  zify [h1a, h1b, h2a, h2b, hsub_le, hdiv_le', hsub_AB, h3, h4, h5]
  ring

private lemma ghw_mss_regime23 {q u₂ u₃ k r b : ℕ} (hq : 2 ≤ q)
    (hu₂1 : 1 < u₂) (hu₂₃ : u₂ < u₃) (hu₃k : u₃ < k) (hu₂r : u₂ ≤ r) (hrk : r ≤ k)
    (hb : b ≤ u₃) (hbk : b ≤ k - r) :
    ((q ^ k - 1) / (q - 1) - (q ^ u₂ - 1) / (q - 1) - (q ^ u₃ - 1) / (q - 1) + 1) -
      ((q ^ (k - r) - 1) / (q - 1) - (q ^ b - 1) / (q - 1)) =
      (q ^ k - q ^ (k - r) - (q ^ u₂ - 1) - (q ^ u₃ - q ^ b)) / (q - 1) + 1 := by
  have hr2 : 2 ≤ r := by omega
  have hk_sub := pow_sub_pow_div_sub_one_eq_sub hq (by omega : k - r ≤ k)
  have hu₃_sub := pow_sub_pow_div_sub_one_eq_sub hq hb
  have hk_div := mul_sub_one_pow_sub_pow hq (by omega : k - r ≤ k)
  have hu₂_div : (q - 1) * ((q ^ u₂ - 1) / (q - 1)) = q ^ u₂ - 1 := by
    rw [pow_sub_one_div_sub_one_eq_sum_range hq, InformationTheory.sub_one_mul_sum_range_pow]
  have hu₃_div := mul_sub_one_pow_sub_pow hq hb
  have pf1 : 1 ≤ q ^ u₂ := Nat.one_le_pow _ _ (by omega)
  have pf2 : q ^ b ≤ q ^ u₃ := Nat.pow_le_pow_right (by omega) hb
  have pf3 : q ^ (k - r) ≤ q ^ k := Nat.pow_le_pow_right (by omega) (by omega)
  have pf4 : 1 ≤ q ^ b := Nat.one_le_pow _ _ (by omega)
  have hpow_le : (q ^ u₂ - 1) + (q ^ u₃ - q ^ b) ≤ q ^ k - q ^ (k - r) := by
    have pa : q ^ u₂ ≤ q ^ (k - 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have pb : q ^ u₃ ≤ q ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have pc : q ^ (k - r) ≤ q ^ (k - 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have pd : 2 * q ^ (k - 2) ≤ q ^ (k - 1) := by
      calc 2 * q ^ (k - 2) ≤ q * q ^ (k - 2) := Nat.mul_le_mul_right _ hq
        _ = q ^ (k - 1) := by rw [← pow_succ', show k - 2 + 1 = k - 1 by omega]
    have pe : 2 * q ^ (k - 1) ≤ q ^ k := by
      calc 2 * q ^ (k - 1) ≤ q * q ^ (k - 1) := Nat.mul_le_mul_right _ hq
        _ = q ^ k := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    zify [pf1, pf2, pf3, pf4] at pa pb pc pd pe ⊢
    linarith
  have hdiv_le : (q ^ u₂ - 1) / (q - 1) + (q ^ u₃ - q ^ b) / (q - 1) ≤
      (q ^ k - q ^ (k - r)) / (q - 1) := by
    refine Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < q - 1)
    rw [Nat.mul_add, hu₂_div, hu₃_div, hk_div]
    exact hpow_le
  have hdiv_sub : (q ^ k - q ^ (k - r) - (q ^ u₂ - 1) - (q ^ u₃ - q ^ b)) / (q - 1) =
      (q ^ k - q ^ (k - r)) / (q - 1) - (q ^ u₂ - 1) / (q - 1) - (q ^ u₃ - q ^ b) / (q - 1) := by
    refine (Nat.eq_div_of_mul_eq_right (by omega) ?_).symm
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, hk_div, hu₂_div, hu₃_div]
  rw [hk_sub, hu₃_sub] at hdiv_le
  rw [hdiv_sub, hk_sub, hu₃_sub]
  set A := (q ^ k - 1) / (q - 1)
  set B := (q ^ u₂ - 1) / (q - 1)
  set C := (q ^ u₃ - 1) / (q - 1)
  set A' := (q ^ (k - r) - 1) / (q - 1)
  set B' := (q ^ b - 1) / (q - 1)
  have h1 : B + C ≤ A := pow_div_add_pow_div_le hq (by omega) hu₃k
  have h2 : B' ≤ A' := pow_sub_one_div_sub_one_mono hq hbk
  have h3 : A' ≤ A := pow_sub_one_div_sub_one_mono hq (by omega)
  have h4 : B' ≤ C := pow_sub_one_div_sub_one_mono hq hb
  have h1a : B ≤ A := le_trans (Nat.le_add_right B C) h1
  have h1b : C ≤ A - B := Nat.le_sub_of_add_le' h1
  have hdiv_le' : C - B' ≤ (A - A') - B := Nat.le_sub_of_add_le' hdiv_le
  have hsub_AB : B ≤ A - A' := le_trans (Nat.le_add_right _ _) hdiv_le
  have hsub_le : A' - B' ≤ A - B - C + 1 := by
    zify [h1a, h1b, h2, h3, h4] at hdiv_le ⊢
    linarith
  zify [h1a, h1b, h2, h3, h4, hsub_le, hdiv_le', hsub_AB]
  ring

/-- Generalized Hamming weights $d_r(C)$ ($1 \le r \le k$) of the modified Solomon–Stiffler
code. -/
theorem generalizedHammingWeight_modifiedSolomonStifflerCode (F : Type*) [Field F] [Fintype F]
    {u₂ u₃ k r : ℕ} (hu₂1 : 1 < u₂) (hu₂₃ : u₂ < u₃) (hu₃k : u₃ < k) (hsum : u₂ + u₃ ≤ k + 1)
    (hr1 : 1 ≤ r) (hrk : r ≤ k) :
    generalizedHammingWeight (modifiedSolomonStifflerCode F u₂ u₃ k) r =
      if r < u₂ then
        (Fintype.card F ^ k - Fintype.card F ^ (k - r) -
          (Fintype.card F ^ u₂ - Fintype.card F ^ (u₂ - r)) -
          (Fintype.card F ^ u₃ - Fintype.card F ^ (u₃ - r))) / (Fintype.card F - 1)
      else if r < u₃ then
        (Fintype.card F ^ k - Fintype.card F ^ (k - r) -
          (Fintype.card F ^ u₂ - 1) -
          (Fintype.card F ^ u₃ - Fintype.card F ^ (u₃ - r))) / (Fintype.card F - 1) + 1
      else
        (Fintype.card F ^ k - Fintype.card F ^ (k - r) -
          (Fintype.card F ^ u₂ - 1) -
          (Fintype.card F ^ u₃ - 1)) / (Fintype.card F - 1) + 1 := by
  let _ : Finite F := Fintype.finite ‹Fintype F›
  let G := modifiedSolomonStifflerGen F u₂ u₃ k
  let C := modifiedSolomonStifflerCode F u₂ u₃ k
  have hG : C.IsGeneratorMatrix G := Matrix.isGeneratorMatrix_generatedBy G
  have hli : LinearIndependent F G.row :=
    linearIndependent_row_modifiedSolomonStifflerGen F hu₂1 hu₂₃ hu₃k hsum
  have hdimC : Module.finrank F C = k :=
    finrank_modifiedSolomonStifflerCode F hu₂1 hu₂₃ hu₃k hsum
  have hrC : r ≤ Module.finrank F C := by rw [hdimC]; exact hrk
  have hcard := card_modifiedSolomonStifflerIdx F (by omega) (by omega) (by omega) hu₃k hsum
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hcol : ∀ W : Submodule F (Fin k → F), Module.finrank F W = k - r →
      colMemSubspaceCount G W =
        (q ^ (k - r) - 1) / (q - 1) +
          (q ^ Module.finrank F ↥(mssSubspace1 F k ⊓ W) - 1) / (q - 1) -
          (q ^ Module.finrank F ↥(mssSubspace2 F u₂ k ⊓ W) - 1) / (q - 1) -
          (q ^ Module.finrank F ↥(mssSubspace3 F u₃ k ⊓ W) - 1) / (q - 1) := by
    intro W hW
    rw [colMemSubspaceCount_modifiedSolomonStifflerGen (by omega) hu₃k.le hsum W, hW]
  have hv₁_le : ∀ W : Submodule F (Fin k → F),
      (q ^ Module.finrank F ↥(mssSubspace1 F k ⊓ W) - 1) / (q - 1) ≤ 1 := by
    intro W
    have hv₁ : Module.finrank F ↥(mssSubspace1 F k ⊓ W) ≤ 1 :=
      (Submodule.finrank_mono inf_le_left).trans (finrank_mssSubspace1 F (by omega : 1 ≤ k)).le
    calc (q ^ Module.finrank F ↥(mssSubspace1 F k ⊓ W) - 1) / (q - 1)
        ≤ (q ^ 1 - 1) / (q - 1) := pow_sub_one_div_sub_one_mono hq hv₁
      _ = 1 := by rw [pow_one]; exact Nat.div_self (by omega)
  have hv₁₂_le : ∀ W : Submodule F (Fin k → F),
      (q ^ Module.finrank F ↥(mssSubspace1 F k ⊓ W) - 1) / (q - 1) ≤
        (q ^ Module.finrank F ↥(mssSubspace2 F u₂ k ⊓ W) - 1) / (q - 1) := by
    intro W
    refine pow_sub_one_div_sub_one_mono hq (Submodule.finrank_mono (inf_le_inf_right W ?_))
    rw [← mssSubspace2_inf_mssSubspace3 F (by omega : 1 ≤ u₂) hu₃k.le hsum]
    exact inf_le_left
  have hv₂_ge : ∀ W : Submodule F (Fin k → F), Module.finrank F W = k - r →
      (q ^ (u₂ - r) - 1) / (q - 1) ≤
        (q ^ Module.finrank F ↥(mssSubspace2 F u₂ k ⊓ W) - 1) / (q - 1) := by
    intro W hW
    refine pow_sub_one_div_sub_one_mono hq ?_
    have hge := finrank_inter_subspace_ge (mssSubspace2 F u₂ k) W hW
    rwa [finrank_mssSubspace2 F (by omega : u₂ ≤ k)] at hge
  have hv₃_ge : ∀ W : Submodule F (Fin k → F), Module.finrank F W = k - r →
      (q ^ (u₃ - r) - 1) / (q - 1) ≤
        (q ^ Module.finrank F ↥(mssSubspace3 F u₃ k ⊓ W) - 1) / (q - 1) := by
    intro W hW
    refine pow_sub_one_div_sub_one_mono hq ?_
    have hge := finrank_inter_subspace_ge (mssSubspace3 F u₃ k) W hW
    rwa [finrank_mssSubspace3 F (by omega : 1 ≤ u₃) hu₃k.le] at hge
  split_ifs with hru₂ hru₃
  · let m := (q ^ (k - r) - 1) / (q - 1) + 1 -
      (q ^ (u₂ - r) - 1) / (q - 1) - (q ^ (u₃ - r) - 1) / (q - 1)
    have hmax : ∀ W : Submodule F (Fin k → F),
        Module.finrank F W = Fintype.card (Fin k) - r → colMemSubspaceCount G W ≤ m := by
      intro W hW
      rw [Fintype.card_fin] at hW
      rw [hcol W hW]
      have h1 := hv₁_le W
      have h2 := hv₂_ge W hW
      have h3 := hv₃_ge W hW
      omega
    have hwit : ∃ W : Submodule F (Fin k → F),
        Module.finrank F W = Fintype.card (Fin k) - r ∧ colMemSubspaceCount G W = m := by
      obtain ⟨W, hW, hw1, hw2, hw3⟩ :=
        witness_subspace_lt_u₂ F hu₂1 hu₂₃ hu₃k hsum hr1 hru₂
      refine ⟨W, by rw [Fintype.card_fin, hW], ?_⟩
      rw [hcol W hW, hw1, hw2, hw3, pow_one, Nat.div_self (by omega)]
    rw [generalizedHammingWeight_eq_of_colMemSubspaceCount_witness hG hli hrC hmax hwit, hcard]
    exact ghw_mss_regime1 hq hu₂1 hu₂₃ hu₃k hr1 hru₂
  · have hu₂r : u₂ ≤ r := by omega
    let m := (q ^ (k - r) - 1) / (q - 1) - (q ^ (u₃ - r) - 1) / (q - 1)
    have hmax : ∀ W : Submodule F (Fin k → F),
        Module.finrank F W = Fintype.card (Fin k) - r → colMemSubspaceCount G W ≤ m := by
      intro W hW
      rw [Fintype.card_fin] at hW
      rw [hcol W hW]
      calc (q ^ (k - r) - 1) / (q - 1) +
            (q ^ Module.finrank F ↥(mssSubspace1 F k ⊓ W) - 1) / (q - 1) -
            (q ^ Module.finrank F ↥(mssSubspace2 F u₂ k ⊓ W) - 1) / (q - 1) -
            (q ^ Module.finrank F ↥(mssSubspace3 F u₃ k ⊓ W) - 1) / (q - 1)
          ≤ (q ^ (k - r) - 1) / (q - 1) +
              (q ^ Module.finrank F ↥(mssSubspace2 F u₂ k ⊓ W) - 1) / (q - 1) -
              (q ^ Module.finrank F ↥(mssSubspace2 F u₂ k ⊓ W) - 1) / (q - 1) -
              (q ^ Module.finrank F ↥(mssSubspace3 F u₃ k ⊓ W) - 1) / (q - 1) :=
            Nat.sub_le_sub_right (Nat.sub_le_sub_right (Nat.add_le_add_left (hv₁₂_le W) _) _) _
        _ = (q ^ (k - r) - 1) / (q - 1) -
              (q ^ Module.finrank F ↥(mssSubspace3 F u₃ k ⊓ W) - 1) / (q - 1) := by
            rw [Nat.add_sub_cancel]
        _ ≤ m := Nat.sub_le_sub_left (hv₃_ge W hW) _
    have hwit : ∃ W : Submodule F (Fin k → F),
        Module.finrank F W = Fintype.card (Fin k) - r ∧ colMemSubspaceCount G W = m := by
      obtain ⟨W, hW, hw1, hw2, hw3⟩ :=
        witness_subspace_u₂_le_lt_u₃ F hu₂1 hu₂₃ hu₃k hsum hu₂r hru₃
      refine ⟨W, by rw [Fintype.card_fin, hW], ?_⟩
      rw [hcol W hW, hw1, hw2, hw3]
      simp [m]
    rw [generalizedHammingWeight_eq_of_colMemSubspaceCount_witness hG hli hrC hmax hwit, hcard]
    exact ghw_mss_regime23 hq hu₂1 hu₂₃ hu₃k hu₂r hrk (by omega : u₃ - r ≤ u₃) (by omega)
  · have hu₃r : u₃ ≤ r := by omega
    let m := (q ^ (k - r) - 1) / (q - 1)
    have hmax : ∀ W : Submodule F (Fin k → F),
        Module.finrank F W = Fintype.card (Fin k) - r → colMemSubspaceCount G W ≤ m := by
      intro W hW
      rw [Fintype.card_fin] at hW
      rw [hcol W hW]
      calc (q ^ (k - r) - 1) / (q - 1) +
            (q ^ Module.finrank F ↥(mssSubspace1 F k ⊓ W) - 1) / (q - 1) -
            (q ^ Module.finrank F ↥(mssSubspace2 F u₂ k ⊓ W) - 1) / (q - 1) -
            (q ^ Module.finrank F ↥(mssSubspace3 F u₃ k ⊓ W) - 1) / (q - 1)
          ≤ (q ^ (k - r) - 1) / (q - 1) +
              (q ^ Module.finrank F ↥(mssSubspace1 F k ⊓ W) - 1) / (q - 1) -
              (q ^ Module.finrank F ↥(mssSubspace2 F u₂ k ⊓ W) - 1) / (q - 1) := Nat.sub_le _ _
        _ ≤ (q ^ (k - r) - 1) / (q - 1) +
              (q ^ Module.finrank F ↥(mssSubspace2 F u₂ k ⊓ W) - 1) / (q - 1) -
              (q ^ Module.finrank F ↥(mssSubspace2 F u₂ k ⊓ W) - 1) / (q - 1) :=
            Nat.sub_le_sub_right (Nat.add_le_add_left (hv₁₂_le W) _) _
        _ = m := Nat.add_sub_cancel _ _
    have hwit : ∃ W : Submodule F (Fin k → F),
        Module.finrank F W = Fintype.card (Fin k) - r ∧ colMemSubspaceCount G W = m := by
      obtain ⟨W, hW, hw1, hw2, hw3⟩ :=
        witness_subspace_u₃_le F hu₂1 hu₂₃ hu₃k hsum hu₃r hrk
      refine ⟨W, by rw [Fintype.card_fin, hW], ?_⟩
      rw [hcol W hW, hw1, hw2, hw3]
      simp [m]
    rw [generalizedHammingWeight_eq_of_colMemSubspaceCount_witness hG hli hrC hmax hwit, hcard]
    have hres := ghw_mss_regime23 hq hu₂1 hu₂₃ hu₃k (by omega : u₂ ≤ r) hrk
      (by omega : 0 ≤ u₃) (by omega)
    simpa using hres

/-- Minimum Hamming distance of the modified Solomon–Stiffler code:
$$d(C) = q^{k - 1} - q^{u_2 - 1} - q^{u_3 - 1}.$$ -/
theorem hammingMinDist_modifiedSolomonStifflerCode (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] {u₂ u₃ k : ℕ} (hu₂1 : 1 < u₂) (hu₂₃ : u₂ < u₃) (hu₃k : u₃ < k)
    (hsum : u₂ + u₃ ≤ k + 1) :
    (modifiedSolomonStifflerCode F u₂ u₃ k :
        Set (ModifiedSolomonStifflerIdx F u₂ u₃ k → F)).hammingMinDist =
      Fintype.card F ^ (k - 1) - Fintype.card F ^ (u₂ - 1) - Fintype.card F ^ (u₃ - 1) := by
  let _ : Finite F := Fintype.finite ‹Fintype F›
  have hne : modifiedSolomonStifflerCode F u₂ u₃ k ≠ ⊥ := by
    intro hbot
    have hdim := finrank_modifiedSolomonStifflerCode F hu₂1 hu₂₃ hu₃k hsum
    rw [hbot, finrank_bot] at hdim
    omega
  rw [← generalizedHammingWeight_one_eq_hammingMinDist hne,
    generalizedHammingWeight_modifiedSolomonStifflerCode F hu₂1 hu₂₃ hu₃k hsum
      (by omega : 1 ≤ 1) (by omega : 1 ≤ k)]
  simp only [hu₂1, ↓reduceIte]
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hk : q ^ k - q ^ (k - 1) = (q - 1) * q ^ (k - 1) := by
    have hsucc : q ^ k = q * q ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [hsucc, Nat.mul_sub_right_distrib, one_mul]
  have hu₂ : q ^ u₂ - q ^ (u₂ - 1) = (q - 1) * q ^ (u₂ - 1) := by
    have hsucc : q ^ u₂ = q * q ^ (u₂ - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [hsucc, Nat.mul_sub_right_distrib, one_mul]
  have hu₃ : q ^ u₃ - q ^ (u₃ - 1) = (q - 1) * q ^ (u₃ - 1) := by
    have hsucc : q ^ u₃ = q * q ^ (u₃ - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [hsucc, Nat.mul_sub_right_distrib, one_mul]
  have hlt := pow_sub_add_pow_sub_lt hq (by omega : 1 ≤ u₂) hu₂₃ hu₃k
  rw [hk, hu₂, hu₃, ← Nat.mul_sub_left_distrib, ← Nat.mul_sub_left_distrib]
  exact Nat.mul_div_cancel_left _ (by omega)

end GeneralizedHammingWeights

end Papers.arxiv_2408_10005
