module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaqi Leng, Joseph Li, Yuxiang Peng, Xiaodi
   Wu, "Expanding Hardware-Efficiently Manipulable Hilbert Space via Hamiltonian Embedding",
   arXiv:2401.08550 (v1), https://arxiv.org/abs/2401.08550, DOI:
   https://doi.org/10.22331/q-2025-09-11-1857. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08550.Applications.LatticeWalk

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Binary Trees, Glued Trees, and Layer-Superposition Compression

Formalizes `IsIonQModelOp` membership for one-hot embeddings, perfect binary trees
`perfectBinaryTree h` (`A_tree`, `tab:btree_resource`, `h=3, r=6` gate count `168`), concrete
14-vertex glued trees `gluedTrees14` (`fig:fig_2`A, `tab:glued_trees_gate_counts`: `160` vs
`120`), the `gluedTrees14Literal` indexing erratum (`appendix.tex:1084-1096`), general
2-regular glued trees `gluedTrees h adjW`, and the Childs et al. `(2h + 2)`-dimensional
layer-superposition subspace (`appendix.tex:1138-1150`).
-/

public section

namespace Papers.arxiv_2401_08550

open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

/-! ### 1. IonQ Model Membership for One-Hot Hamiltonians -/

theorem isIonQModelOp_oneHotPenFreeH {n : ℕ} (A : TargetOp (Fin n)) :
    IsIonQModelOp (oneHotPenFreeH A) := by
  rw [oneHotPenFreeH_def, show ((2 : ℂ)⁻¹) = ((2⁻¹ : ℝ) : ℂ) by norm_num]
  refine isIonQModelOp_add (isIonQModelOp_sum _ _ fun j _ ↦
    isIonQModelOp_smul _ (isIonQModelOp_numberOpAt j)) (isIonQModelOp_smul _
      (isIonQModelOp_sum _ _ fun j _ ↦ isIonQModelOp_sum _ _ fun k _ ↦ ?_))
  split_ifs with hjk
  · have hkj : k ≠ j := (Fin.ne_of_lt hjk).symm
    exact isIonQModelOp_add (isIonQModelOp_smul _ (isIonQModelOp_add
      (isIonQModelOp_pauliXAt_mul hkj) (isIonQModelOp_pauliYAt_mul hkj)))
      (isIonQModelOp_smul _ (isIonQModelOp_sub
        (isIonQModelOp_pauliXAt_mul_pauliYAt hkj) (isIonQModelOp_pauliYAt_mul_pauliXAt hkj)))
  · exact isIonQModelOp_zero

theorem isIonQModelOp_oneHotQ_sumZ {n : ℕ} (g : ℝ) {A : TargetOp (Fin n)}
    (hreal : ∀ j k : Fin n, (A j k).im = 0) :
    IsIonQModelOp ((g : ℂ) • oneHotHpenSumZ n + oneHotQ A) := by
  refine isIonQModelOp_add (isIonQModelOp_smul g (by
    rw [oneHotHpenSumZ_def]; exact isIonQModelOp_sum _ _ fun j _ ↦ isIonQModelOp_pauliZAt j)) ?_
  rw [oneHotQ_def]; refine isIonQModelOp_add (isIonQModelOp_sum _ _ fun j _ ↦
    isIonQModelOp_smul _ (isIonQModelOp_numberOpAt j)) (isIonQModelOp_sum _ _ fun j _ ↦
      isIonQModelOp_sum _ _ fun k _ ↦ ?_)
  split_ifs with hjk
  · simpa [hreal j k] using isIonQModelOp_smul (A j k).re
      (isIonQModelOp_pauliXAt_mul (Fin.ne_of_lt hjk).symm)
  · exact isIonQModelOp_zero

private lemma upper_adj_sum {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {A : TargetOp (Fin n)} (hA : ∀ j k, j < k → A j k = if G.Adj j k then 1 else 0)
    (f g : Fin n → Fin n → QubitOp n) :
    (∑ j : Fin n, ∑ k : Fin n,
      if j < k then ((A j k).re : ℂ) • f j k + ((A j k).im : ℂ) • g j k else 0) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ G.Adj p.1 p.2),
        f p.1 p.2 := by
  have hprod : (∑ j : Fin n, ∑ k : Fin n,
      if j < k then ((A j k).re : ℂ) • f j k + ((A j k).im : ℂ) • g j k else 0) =
      ∑ p : Fin n × Fin n, if p.1 < p.2 then ((A p.1 p.2).re : ℂ) • f p.1 p.2 +
        ((A p.1 p.2).im : ℂ) • g p.1 p.2 else 0 := (Fintype.sum_prod_type' _).symm
  rw [hprod, Finset.sum_filter]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hlt : p.1 < p.2
  · rw [hA p.1 p.2 hlt]; by_cases hadj : G.Adj p.1 p.2 <;> simp [hlt, hadj]
  · simp [hlt]

theorem twoLocalPauliCount_oneHot_sumZ_adj {n : ℕ} (g : ℝ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    twoLocalPauliCount ((g : ℂ) • oneHotHpenSumZ n + oneHotQ (G.adjMatrix ℂ)) =
      G.edgeFinset.card := by
  let S := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ G.Adj p.1 p.2
  rw [oneHotQ_def, ← add_assoc, upper_adj_sum G (fun j k _ ↦ by
      simp [SimpleGraph.adjMatrix_apply]),
    show (∑ p ∈ S, pauliXAt p.2 * pauliXAt p.1) = ∑ p ∈ S, (1 : ℂ) • (pauliXAt p.2 * pauliXAt p.1)
      from Finset.sum_congr rfl fun _ _ ↦ (one_smul _ _).symm,
    twoLocalPauliCount_XX _ _ (hasMaxPauliWeight_add (hasMaxPauliWeight_smul g
      (hasMaxPauliWeight_oneHotHpenSumZ n)) (hasMaxPauliWeight_sum _ _ fun j _ ↦
        hasMaxPauliWeight_smul _ (hasMaxPauliWeight_numberOpAt j))) _
      (fun p hp ↦ ⟨(Finset.mem_filter.mp hp).2.1, one_ne_zero⟩),
    card_upperOffdiag_adj_eq_edgeFinset]

theorem oneHotHpenGround_eq_oneLocal_add_ZZ (n : ℕ) :
    ∃ W : QubitOp n, HasMaxPauliWeight 1 W ∧
      oneHotHpenGround n = W +
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
          ((2⁻¹ : ℝ) : ℂ) • (pauliZAt p.2 * pauliZAt p.1) := by
  let N : QubitOp n := ∑ j : Fin n, numberOpAt j
  let Wjk : Fin n → Fin n → QubitOp n := fun j k ↦ ((4⁻¹ : ℝ) : ℂ) • (1 - pauliZAt j - pauliZAt k)
  let S := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)
  let W : QubitOp n := (N + ∑ j : Fin n, ∑ k : Fin n, if j ≠ k then Wjk j k else 0) -
    ((2 : ℝ) : ℂ) • N + 1
  have hN1 : HasMaxPauliWeight 1 N :=
    hasMaxPauliWeight_sum _ _ fun j _ ↦ hasMaxPauliWeight_numberOpAt j
  refine ⟨W, hasMaxPauliWeight_add (hasMaxPauliWeight_sub (hasMaxPauliWeight_add hN1
    (hasMaxPauliWeight_sum _ _ fun j _ ↦ hasMaxPauliWeight_sum _ _ fun k _ ↦ by
      split_ifs <;> [exact hasMaxPauliWeight_smul _ (hasMaxPauliWeight_sub
        (hasMaxPauliWeight_sub (hasMaxPauliWeight_one 1) (hasMaxPauliWeight_pauliZAt j))
        (hasMaxPauliWeight_pauliZAt k)); exact hasMaxPauliWeight_zero 1]))
    (hasMaxPauliWeight_smul 2 hN1)) (hasMaxPauliWeight_one 1), ?_⟩
  have hsplit : ∀ j k : Fin n, numberOpAt j * numberOpAt k =
      ((if j = k then numberOpAt j else 0) + (if j ≠ k then Wjk j k else 0)) +
        (if j < k then ((4⁻¹ : ℝ) : ℂ) • (pauliZAt k * pauliZAt j) else 0) +
        (if k < j then ((4⁻¹ : ℝ) : ℂ) • (pauliZAt j * pauliZAt k) else 0) := fun j k ↦ by
    have hmul : numberOpAt j * numberOpAt k =
        Wjk j k + ((4⁻¹ : ℝ) : ℂ) • (pauliZAt j * pauliZAt k) := by
      rw [numberOpAt_def, numberOpAt_def, smul_mul_smul_comm,
        show ((2 : ℂ)⁻¹) * ((2 : ℂ)⁻¹) = ((4⁻¹ : ℝ) : ℂ) by norm_num, ← smul_add]
      dsimp [Wjk]; congr 1; noncomm_ring
    have hZc : pauliZAt j * pauliZAt k = pauliZAt k * pauliZAt j := by
      rw [pauliZAt_mul_eq_pauliHermOp, pauliZAt_mul_eq_pauliHermOp, add_comm]
    rcases lt_trichotomy j k with h | rfl | h
    · have hne : j ≠ k := h.ne; have hkj : ¬ k < j := Fin.not_lt.mpr h.le
      simp [hne, h, hkj, hmul, hZc]
    · simp
    · have hne : j ≠ k := h.ne'; have hjk : ¬ j < k := Fin.not_lt.mpr h.le
      simp [hne, h, hjk, hmul]
  have hNN : N * N = (N + ∑ j : Fin n, ∑ k : Fin n, if j ≠ k then Wjk j k else 0) +
      ∑ p ∈ S, ((2⁻¹ : ℝ) : ℂ) • (pauliZAt p.2 * pauliZAt p.1) := by
    rw [show N * N = ∑ j : Fin n, ∑ k : Fin n, numberOpAt j * numberOpAt k by
      simp only [N, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_comm]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hd : (∑ j : Fin n, ∑ k : Fin n, if j = k then numberOpAt j else 0) = N := by
      simp only [N]; exact Finset.sum_congr rfl fun j _ ↦ by
        rw [Finset.sum_eq_single j (fun _ _ h ↦ by simp [h.symm])
          (fun hm ↦ absurd (Finset.mem_univ _) hm)]; simp
    have hs1 : (∑ j : Fin n, ∑ k : Fin n,
          if j < k then ((4⁻¹ : ℝ) : ℂ) • (pauliZAt k * pauliZAt j) else 0) =
        ∑ p ∈ S, ((4⁻¹ : ℝ) : ℂ) • (pauliZAt p.2 * pauliZAt p.1) := by
      rw [← Fintype.sum_prod_type', Finset.sum_filter]
    have hs2 : (∑ j : Fin n, ∑ k : Fin n,
          if k < j then ((4⁻¹ : ℝ) : ℂ) • (pauliZAt j * pauliZAt k) else 0) =
        ∑ p ∈ S, ((4⁻¹ : ℝ) : ℂ) • (pauliZAt p.2 * pauliZAt p.1) := by
      rw [Finset.sum_comm, ← Fintype.sum_prod_type', Finset.sum_filter]
    have hsumS : (∑ p ∈ S, ((4⁻¹ : ℝ) : ℂ) • (pauliZAt p.2 * pauliZAt p.1)) +
        (∑ p ∈ S, ((4⁻¹ : ℝ) : ℂ) • (pauliZAt p.2 * pauliZAt p.1)) =
        ∑ p ∈ S, ((2⁻¹ : ℝ) : ℂ) • (pauliZAt p.2 * pauliZAt p.1) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [← add_smul]; norm_num
    rw [hd, hs1, hs2, add_assoc, hsumS]
  have hsq : oneHotHpenGround n = N * N - ((2 : ℝ) : ℂ) • N + 1 := by
    rw [oneHotHpenGround_def]
    change (N - 1) ^ 2 = N * N - ((2 : ℝ) : ℂ) • N + 1
    rw [sq, sub_mul, mul_sub, mul_sub, one_mul, mul_one]
    ext σ τ
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_ofNat]
    ring
  rw [hsq, hNN]; dsimp [W]; abel

theorem twoLocalPauliCount_oneHot_graphNegLaplacian {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {g : ℝ} (hg : g ≠ 0) :
    twoLocalPauliCount ((g : ℂ) • oneHotHpenGround n + oneHotQ (graphNegLaplacian G)) =
      n * (n - 1) / 2 + G.edgeFinset.card := by
  obtain ⟨W₁, hW₁, hGeq⟩ := oneHotHpenGround_eq_oneLocal_add_ZZ n
  let S₁ := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)
  let S₂ := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ G.Adj p.1 p.2)
  let W₂ : QubitOp n := ∑ j : Fin n, ((graphNegLaplacian G j j).re : ℂ) • numberOpAt j
  have hW₂ : HasMaxPauliWeight 1 W₂ :=
    hasMaxPauliWeight_sum _ _ fun j _ ↦ hasMaxPauliWeight_smul _ (hasMaxPauliWeight_numberOpAt j)
  have hs₁ : (g : ℂ) • (∑ p ∈ S₁, ((2⁻¹ : ℝ) : ℂ) • (pauliZAt p.2 * pauliZAt p.1)) =
      ∑ p ∈ S₁, ((g : ℂ) * ((2⁻¹ : ℝ) : ℂ)) •
        Matrix.pauliHermOp (kindAB 0 p).1 (kindAB 0 p).2 := by
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [kindAB_zero, pairVec_def, pauliZAt_mul_eq_pauliHermOp, smul_smul, add_comm]
  have hq : oneHotQ (graphNegLaplacian G) = W₂ +
      ∑ p ∈ S₂, (1 : ℂ) • Matrix.pauliHermOp (kindAB 1 p).1 (kindAB 1 p).2 := by
    rw [oneHotQ_def, upper_adj_sum G (fun j k hjk ↦ by
        simp [graphNegLaplacian_apply, Fin.ne_of_lt hjk])]
    congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [kindAB_one, pairVec_def, pauliXAt_mul_eq_pauliHermOp, add_comm, one_smul]
  have h1 : (g : ℂ) • oneHotHpenGround n + oneHotQ (graphNegLaplacian G) =
      ((g : ℂ) • W₁ + W₂) +
        ((∑ p ∈ S₁, ((g : ℂ) * ((2⁻¹ : ℝ) : ℂ)) •
            Matrix.pauliHermOp (kindAB 0 p).1 (kindAB 0 p).2) +
          (∑ p ∈ S₂, (1 : ℂ) • Matrix.pauliHermOp (kindAB 1 p).1 (kindAB 1 p).2)) := by
    rw [hGeq, smul_add, hs₁, hq, add_add_add_comm]
  rw [h1, twoLocalPauliCount_add_weight_one
      (hasMaxPauliWeight_add (hasMaxPauliWeight_smul g hW₁) hW₂),
    twoLocalPauliCount_kind_add (by decide : (0 : Fin 3) ≠ 1) S₁ S₂ _ _
      (fun p hp ↦ ⟨(Finset.mem_filter.mp hp).2,
        mul_ne_zero (Complex.ofReal_ne_zero.mpr hg) (by norm_num)⟩)
      (fun p hp ↦ ⟨(Finset.mem_filter.mp hp).2.1, one_ne_zero⟩),
    card_pair_lt, card_upperOffdiag_adj_eq_edgeFinset]

theorem twoLocalPauliCount_oneHotPenFree_graphNegLaplacian {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    twoLocalPauliCount (oneHotPenFreeH (graphNegLaplacian G)) = 2 * G.edgeFinset.card := by
  let S := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ G.Adj p.1 p.2)
  let W : QubitOp n := ∑ j : Fin n, ((graphNegLaplacian G j j).re : ℂ) • numberOpAt j
  have hW : HasMaxPauliWeight 1 W :=
    hasMaxPauliWeight_sum _ _ fun j _ ↦ hasMaxPauliWeight_smul _ (hasMaxPauliWeight_numberOpAt j)
  have heq : oneHotPenFreeH (graphNegLaplacian G) = W +
      ((∑ p ∈ S, ((2⁻¹ : ℝ) : ℂ) • Matrix.pauliHermOp (kindAB 1 p).1 (kindAB 1 p).2) +
       (∑ p ∈ S, ((2⁻¹ : ℝ) : ℂ) • Matrix.pauliHermOp (kindAB 2 p).1 (kindAB 2 p).2)) := by
    rw [oneHotPenFreeH_def, upper_adj_sum G (fun j k hjk ↦ by
        simp [graphNegLaplacian_apply, Fin.ne_of_lt hjk]),
      Finset.sum_add_distrib, smul_add, Finset.smul_sum, Finset.smul_sum]
    congr 1; simp only [show ((2 : ℂ)⁻¹) = ((2⁻¹ : ℝ) : ℂ) by norm_num]
    congr 1 <;> refine Finset.sum_congr rfl fun p hp ↦ ?_
    · rw [kindAB_one, pairVec_def, pauliXAt_mul_eq_pauliHermOp, add_comm]
    · rw [kindAB_two, pairVec_def, pauliYAt_mul_eq_pauliHermOp
        (Fin.ne_of_lt (Finset.mem_filter.mp hp).2.1).symm, add_comm]
  rw [heq, twoLocalPauliCount_add_weight_one hW,
    twoLocalPauliCount_kind_add (by decide : (1 : Fin 3) ≠ 2) S S _ _
      (fun p hp ↦ ⟨(Finset.mem_filter.mp hp).2.1, by norm_num⟩)
      (fun p hp ↦ ⟨(Finset.mem_filter.mp hp).2.1, by norm_num⟩),
    card_upperOffdiag_adj_eq_edgeFinset, two_mul]

/-! ### 2. Perfect Binary Trees (`append:binary-glued`) -/

/-- Number of vertices `2 ^ (h + 1) - 1` in a perfect binary tree of height `h`. -/
@[expose] def treeSize (h : ℕ) : ℕ := 2 ^ (h + 1) - 1

lemma treeSize_pos (h : ℕ) : 0 < treeSize h := by
  have : 2 ≤ 2 ^ (h + 1) := Nat.le_self_pow (by omega) 2; rw [treeSize]; omega

/-- Perfect binary tree of height `h` on `Fin (2 ^ (h + 1) - 1)` with root `0` and children
`2 * i + 1, 2 * i + 2`. -/
@[expose] def perfectBinaryTree (h : ℕ) : SimpleGraph (Fin (treeSize h)) where
  Adj i j := j.1 = 2 * i.1 + 1 ∨ j.1 = 2 * i.1 + 2 ∨ i.1 = 2 * j.1 + 1 ∨ i.1 = 2 * j.1 + 2
  symm := ⟨fun _ _ h ↦ by rcases h with h | h | h | h <;> simp [h]⟩
  loopless := ⟨fun i h ↦ by rcases h with h | h | h | h <;> omega⟩

/-- Decidable adjacency instance for `perfectBinaryTree h`. -/
scoped instance instDecidableRelPerfectBinaryTreeAdj (h : ℕ) :
    DecidableRel (perfectBinaryTree h).Adj := fun i j ↦ by
  unfold perfectBinaryTree; dsimp only; infer_instance

/-- Explicit `7 × 7` adjacency matrix `A_tree` of `perfectBinaryTree 2`
(`appendix.tex:1046-1055`). -/
@[expose] def treeAdjMat2Nat : Matrix (Fin 7) (Fin 7) ℕ :=
  !![0, 1, 1, 0, 0, 0, 0; 1, 0, 0, 1, 1, 0, 0; 1, 0, 0, 0, 0, 1, 1;
     0, 1, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0]

theorem perfectBinaryTree_two_adjMatrix :
    (perfectBinaryTree 2).adjMatrix ℂ = treeAdjMat2Nat.map (Nat.cast : ℕ → ℂ) := by
  have hnat : ∀ i j : Fin (treeSize 2),
      (if (perfectBinaryTree 2).Adj i j then (1 : ℕ) else 0) =
        treeAdjMat2Nat ⟨i.1, i.2⟩ ⟨j.1, j.2⟩ := by decide
  ext i j
  rw [SimpleGraph.adjMatrix_apply]
  change (if (perfectBinaryTree 2).Adj i j then (1 : ℂ) else 0) =
    ((treeAdjMat2Nat ⟨i.1, i.2⟩ ⟨j.1, j.2⟩ : ℕ) : ℂ)
  rw [← hnat i j]
  split_ifs <;> simp

theorem perfectBinaryTree_edgeFinset_card (h : ℕ) :
    (perfectBinaryTree h).edgeFinset.card = 2 ^ (h + 1) - 2 := by
  classical
  have hlt := treeSize_pos h
  have hcard : (Finset.univ.filter fun v : Fin (treeSize h) ↦ 0 < v.1).card = 2 ^ (h + 1) - 2 := by
    rw [show (Finset.univ.filter fun v : Fin (treeSize h) ↦ 0 < v.1) =
        Finset.univ.erase ⟨0, hlt⟩ by ext v; simp [Fin.ext_iff, Nat.pos_iff_ne_zero],
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, treeSize]; omega
  rw [← hcard]; symm; refine Finset.card_bij (fun v _ ↦ s(⟨(v.1 - 1) / 2, by omega⟩, v))
    (fun v hv ↦ SimpleGraph.mem_edgeFinset.mpr <| by
      have := (Finset.mem_filter.mp hv).2
      change v.1 = 2 * ((v.1 - 1) / 2) + 1 ∨ v.1 = 2 * ((v.1 - 1) / 2) + 2 ∨ _; omega)
    (fun v₁ hv₁ v₂ hv₂ heq ↦ by
      have hv1 := (Finset.mem_filter.mp hv₁).2
      have hv2 := (Finset.mem_filter.mp hv₂).2
      rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, h2⟩
      · exact h2
      · exfalso; have := congrArg Fin.val h1; have := congrArg Fin.val h2; dsimp at *; omega)
    (fun e he ↦ ?_)
  have aux : ∀ x y : Fin (treeSize h), y.1 = 2 * x.1 + 1 ∨ y.1 = 2 * x.1 + 2 →
      ∃ v ∈ Finset.univ.filter (fun v : Fin (treeSize h) ↦ 0 < v.1),
        s(⟨(v.1 - 1) / 2, by omega⟩, v) = s(x, y) := fun x y hxy ↦
    ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, by
      congr 1; exact Fin.ext (by dsimp; omega)⟩
  induction e using Sym2.ind with | _ a b =>
  rcases SimpleGraph.mem_edgeFinset.mp he with h | h | h | h
  · obtain ⟨v, hv, heq⟩ := aux a b (Or.inl h); exact ⟨v, hv, heq⟩
  · obtain ⟨v, hv, heq⟩ := aux a b (Or.inr h); exact ⟨v, hv, heq⟩
  · rw [Sym2.eq_swap]; obtain ⟨v, hv, heq⟩ := aux b a (Or.inl h); exact ⟨v, hv, heq⟩
  · rw [Sym2.eq_swap]; obtain ⟨v, hv, heq⟩ := aux b a (Or.inr h); exact ⟨v, hv, heq⟩

/-- Penalty one-hot and penalty-free one-hot embeddings of `perfectBinaryTree h`
(`tab:btree_resource` and `appendix.tex:1109`). -/
theorem perfectBinaryTree_oneHot (h : ℕ) {g : ℝ} (hg : g ≠ 0) :
    let n := treeSize h; let G := perfectBinaryTree h; let A := G.adjMatrix ℂ
    let L := graphNegLaplacian G
    twoLocalPauliCount ((g : ℂ) • oneHotHpenSumZ n + oneHotQ A) = 2 ^ (h + 1) - 2 ∧
    twoLocalPauliCount ((g : ℂ) • oneHotHpenGround n + oneHotQ L) =
      n * (n - 1) / 2 + (2 ^ (h + 1) - 2) ∧
    IsIonQModelOp ((g : ℂ) • oneHotHpenSumZ n + oneHotQ A) ∧
    ∃ g₀ C₁ C₂ : ℝ, 0 < g₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ g' : ℝ, g₀ ≤ g' →
      ∃ η ε U, η ≤ C₁ / g' ∧ ε ≤ C₂ * ‖(1 - oneHotIsometry n * (oneHotIsometry n)ᴴ) * oneHotQ L *
        (oneHotIsometry n * (oneHotIsometry n)ᴴ)‖ / g' ∧
        IsEmbeddingWith n η ε ((g' : ℂ) • oneHotHpenGround n + oneHotQ L) L
          (oneHotIsometry n) U := by
  intro n G A L; obtain ⟨hHpen, hPH, hgap⟩ := oneHotHpenGround_data n
  exact ⟨by rw [twoLocalPauliCount_oneHot_sumZ_adj, perfectBinaryTree_edgeFinset_card],
    by rw [twoLocalPauliCount_oneHot_graphNegLaplacian _ hg, perfectBinaryTree_edgeFinset_card],
    isIonQModelOp_oneHotQ_sumZ g (fun _ _ ↦ by
      simp [A, SimpleGraph.adjMatrix_apply]; split_ifs <;> simp),
    _, _, _, perturbative_embedding_asymptotic_with (isIsometry_oneHotIsometry n)
      (isHermitian_oneHotQ L) hHpen hPH (oneHotQ_compress_eq (isHermitian_graphNegLaplacian _))
      (by norm_num) hgap⟩

theorem perfectBinaryTree_oneHotPenFree (h : ℕ) :
    let n := treeSize h; let L := graphNegLaplacian (perfectBinaryTree h)
    IsEmbeddingWith n 0 0 (oneHotPenFreeH L) L (oneHotIsometry n) 1 ∧
    IsIonQModelOp (oneHotPenFreeH L) ∧
    twoLocalPauliCount (oneHotPenFreeH L) = 2 ^ (h + 2) - 4 := by
  intro n L
  refine ⟨oneHotPenFreeH_isEmbeddingWith (isHermitian_graphNegLaplacian _),
    isIonQModelOp_oneHotPenFreeH L, ?_⟩
  rw [twoLocalPauliCount_oneHotPenFree_graphNegLaplacian, perfectBinaryTree_edgeFinset_card]
  have hpow : 2 ^ (h + 2) = 2 * 2 ^ (h + 1) := pow_succ' 2 (h + 1)
  have hge : 2 ≤ 2 ^ (h + 1) := Nat.le_self_pow (by omega) 2
  omega

/-- `h = 3`, `r = 6` Trotter gate count `6 * 28 = 168` (`appendix.tex:1109`). -/
theorem perfectBinaryTree_three_r6_gates :
    6 * twoLocalPauliCount (oneHotPenFreeH (graphNegLaplacian (perfectBinaryTree 3))) = 168 := by
  rw [(perfectBinaryTree_oneHotPenFree 3).2.2]; norm_num

/-! ### 3. Glued Trees (`gluedTrees`, `gluedTrees14`, and Layer Superposition) -/

/-- Bipartite gluing relation on `Fin n × Fin n` with uniform degree `2` on both sides. -/
@[expose] def IsTwoRegularBipartite {n : ℕ} (adjW : Fin n → Fin n → Prop) [DecidableRel adjW] :
    Prop :=
  (∀ a : Fin n, (Finset.univ.filter fun b ↦ adjW a b).card = 2) ∧
  (∀ b : Fin n, (Finset.univ.filter fun a ↦ adjW a b).card = 2)

/-- General glued binary trees of height `h` (`2 * (2^(h+1) - 1)` vertices), gluing left leaves
`2^h - 1 .. n - 1` to right leaves `n .. n + 2^h - 1` via `adjW` with reversed right tree. -/
@[expose] def gluedTrees (h : ℕ) (adjW : Fin (2 ^ h) → Fin (2 ^ h) → Prop) :
    SimpleGraph (Fin (2 * treeSize h)) where
  Adj u v :=
    let n := treeSize h; let m := 2 ^ h - 1
    (∃ hu : u.1 < n, ∃ hv : v.1 < n, (perfectBinaryTree h).Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩) ∨
    (∃ hu : n ≤ u.1, ∃ hv : n ≤ v.1,
      (perfectBinaryTree h).Adj ⟨2 * n - 1 - u.1, by omega⟩ ⟨2 * n - 1 - v.1, by omega⟩) ∨
    (∃ hu : m ≤ u.1 ∧ u.1 < n, ∃ hv : n ≤ v.1 ∧ v.1 < n + 2 ^ h,
      adjW ⟨u.1 - m, by simp only [n, m, treeSize] at *; omega⟩ ⟨v.1 - n, by omega⟩) ∨
    (∃ hv : m ≤ v.1 ∧ v.1 < n, ∃ hu : n ≤ u.1 ∧ u.1 < n + 2 ^ h,
      adjW ⟨v.1 - m, by simp only [n, m, treeSize] at *; omega⟩ ⟨u.1 - n, by omega⟩)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hu, hv, h⟩ | ⟨hu, hv, h⟩ | ⟨hu, hv, h⟩ | ⟨hv, hu, h⟩
    · exact Or.inl ⟨hv, hu, h.symm⟩
    · exact Or.inr (Or.inl ⟨hv, hu, h.symm⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨hu, hv, h⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨hv, hu, h⟩))⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩
    · exact (perfectBinaryTree _).loopless.irrefl _ h
    · exact (perfectBinaryTree _).loopless.irrefl _ h
    all_goals omega⟩

/-- Decidable adjacency instance for `gluedTrees h adjW`. -/
scoped instance instDecidableRelGluedTreesAdj (h : ℕ) (adjW : Fin (2 ^ h) → Fin (2 ^ h) → Prop)
    [DecidableRel adjW] : DecidableRel (gluedTrees h adjW).Adj := fun u v ↦ by
  unfold gluedTrees; dsimp only; infer_instance

/-- Concrete `W` gluing (`fig:fig_2`A, `appendix.tex:1093`) on `Fin 4 × Fin 4`. -/
@[expose] def gluing14 (a b : Fin 4) : Prop :=
  (a.1 = 0 ∧ (b.1 = 0 ∨ b.1 = 1)) ∨ (a.1 = 1 ∧ (b.1 = 0 ∨ b.1 = 2)) ∨
  (a.1 = 2 ∧ (b.1 = 1 ∨ b.1 = 3)) ∨ (a.1 = 3 ∧ (b.1 = 2 ∨ b.1 = 3))

/-- Decidable relation instance for `gluing14`. -/
scoped instance instDecidableRelGluing14 : DecidableRel gluing14 := fun a b ↦ by
  unfold gluing14; infer_instance

theorem isTwoRegularBipartite_gluing14 : IsTwoRegularBipartite gluing14 := by
  constructor <;> decide

/-- 14-vertex glued binary trees graph matching `fig:fig_2`A and `fig:append_1`B. -/
@[expose] def gluedTrees14 : SimpleGraph (Fin 14) := gluedTrees 2 gluing14

/-- Decidable adjacency instance for `gluedTrees14`. -/
scoped instance instDecidableRelGluedTrees14Adj : DecidableRel gluedTrees14.Adj := fun u v ↦
  instDecidableRelGluedTreesAdj 2 gluing14 u v

/-- Literal un-reversed block matrix `[[A_tree, W], [W^T, A_tree]]` (`appendix.tex:1084-1096`). -/
@[expose] def gluedTrees14Literal : SimpleGraph (Fin 14) where
  Adj u v :=
    let treeAdj (x y : ℕ) : Prop :=
      y = 2 * x + 1 ∨ y = 2 * x + 2 ∨ x = 2 * y + 1 ∨ x = 2 * y + 2
    let glue (a b : ℕ) : Prop :=
      (a = 0 ∧ (b = 0 ∨ b = 1)) ∨ (a = 1 ∧ (b = 0 ∨ b = 2)) ∨
      (a = 2 ∧ (b = 1 ∨ b = 3)) ∨ (a = 3 ∧ (b = 2 ∨ b = 3))
    (u.1 < 7 ∧ v.1 < 7 ∧ treeAdj u.1 v.1) ∨
    (7 ≤ u.1 ∧ 7 ≤ v.1 ∧ treeAdj (u.1 - 7) (v.1 - 7)) ∨
    (3 ≤ u.1 ∧ u.1 < 7 ∧ 7 ≤ v.1 ∧ v.1 < 11 ∧ glue (u.1 - 3) (v.1 - 7)) ∨
    (3 ≤ v.1 ∧ v.1 < 7 ∧ 7 ≤ u.1 ∧ u.1 < 11 ∧ glue (v.1 - 3) (u.1 - 7))
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hu, hv, ht⟩ | ⟨hu, hv, ht⟩ | ⟨hu1, hu2, hv1, hv2, hg⟩ |
        ⟨hv1, hv2, hu1, hu2, hg⟩
    · exact Or.inl ⟨hv, hu, by rcases ht with h | h | h | h <;> simp [h]⟩
    · exact Or.inr (Or.inl ⟨hv, hu, by rcases ht with h | h | h | h <;> simp [h]⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨hu1, hu2, hv1, hv2, hg⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨hv1, hv2, hu1, hu2, hg⟩))⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨_, _, ht⟩ | ⟨_, _, ht⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩
    · rcases ht with h | h | h | h <;> omega
    · rcases ht with h | h | h | h <;> omega
    all_goals omega⟩

/-- Decidable adjacency instance for `gluedTrees14Literal`. -/
scoped instance instDecidableRelGluedTrees14LiteralAdj : DecidableRel gluedTrees14Literal.Adj :=
  fun u v ↦ by unfold gluedTrees14Literal; dsimp only; infer_instance

/-- Erratum witness (`appendix.tex:1084-1096`): literal `[[A_tree, W], [W^T, A_tree]]` attaches
`W` to the right root (`deg 7 = 4, deg 13 = 1`), whereas `fig:fig_2`A reverses the right tree. -/
theorem gluedTrees14Literal_erratum :
    gluedTrees14Literal.degree 7 = 4 ∧ gluedTrees14Literal.degree 13 = 1 ∧
    gluedTrees14.degree 7 = 3 ∧ gluedTrees14.degree 13 = 2 := by
  have hlit7 : gluedTrees14Literal.neighborFinset 7 = {3, 4, 8, 9} := by
    ext v; rw [SimpleGraph.mem_neighborFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, gluedTrees14Literal]
    omega
  have hlit13 : gluedTrees14Literal.neighborFinset 13 = {9} := by
    ext v; rw [SimpleGraph.mem_neighborFinset]
    simp only [Finset.mem_singleton, Fin.ext_iff, gluedTrees14Literal]
    omega
  have h14_7 : gluedTrees14.neighborFinset 7 = {3, 4, 11} := by
    ext v; rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_insert,
      Finset.mem_singleton]
    have hts : treeSize 2 = 7 := rfl
    constructor
    · intro h
      rcases h with ⟨hu, _⟩ | ⟨_, _, ht⟩ | ⟨⟨_, hu⟩, _⟩ | ⟨⟨hv1, hv2⟩, _, hg⟩
      · change 7 < treeSize 2 at hu; omega
      · rcases ht with h | h | h | h
        · change 13 - v.1 = 2 * (13 - 7) + 1 at h; exfalso; omega
        · change 13 - v.1 = 2 * (13 - 7) + 2 at h; exfalso; omega
        · change 13 - 7 = 2 * (13 - v.1) + 1 at h; exfalso; omega
        · change 13 - 7 = 2 * (13 - v.1) + 2 at h
          exact Or.inr (Or.inr (Fin.ext (by change v.1 = 11; omega)))
      · change 7 < treeSize 2 at hu; omega
      · rcases hg with ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
        · change v.1 - 3 = 0 at ha; exact Or.inl (Fin.ext (by change v.1 = 3; omega))
        · change v.1 - 3 = 1 at ha; exact Or.inr (Or.inl (Fin.ext (by change v.1 = 4; omega)))
        · rcases hb with hb | hb <;> [change 7 - 7 = 1 at hb; change 7 - 7 = 3 at hb] <;>
            exfalso <;> omega
        · rcases hb with hb | hb <;> [change 7 - 7 = 2 at hb; change 7 - 7 = 3 at hb] <;>
            exfalso <;> omega
    · rintro (rfl | rfl | rfl) <;> decide
  have h14_13 : gluedTrees14.neighborFinset 13 = {11, 12} := by
    ext v; rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    have hts : treeSize 2 = 7 := rfl
    constructor
    · intro h
      rcases h with ⟨hu, _⟩ | ⟨_, _, ht⟩ | ⟨⟨_, hu⟩, _⟩ | ⟨_, ⟨_, hu⟩, _⟩
      · change 13 < treeSize 2 at hu; omega
      · rcases ht with h | h | h | h
        · change 13 - v.1 = 2 * (13 - 13) + 1 at h
          exact Or.inr (Fin.ext (by change v.1 = 12; omega))
        · change 13 - v.1 = 2 * (13 - 13) + 2 at h
          exact Or.inl (Fin.ext (by change v.1 = 11; omega))
        · change 13 - 13 = 2 * (13 - v.1) + 1 at h; exfalso; omega
        · change 13 - 13 = 2 * (13 - v.1) + 2 at h; exfalso; omega
      · change 13 < treeSize 2 at hu; omega
      · change 13 < treeSize 2 + 4 at hu; omega
    · rintro (rfl | rfl) <;> decide
  simp only [SimpleGraph.degree, hlit7, hlit13, h14_7, h14_13]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- Canonical 2-regular cyclic bipartite gluing on `Fin (2 ^ h) × Fin (2 ^ h)` for `h ≥ 1`. -/
@[expose] def canonicalGluing (h : ℕ) (a b : Fin (2 ^ h)) : Prop :=
  b.1 = a.1 ∨ b.1 = (a.1 + 1) % 2 ^ h

/-- Decidable relation instance for `canonicalGluing h`. -/
scoped instance instDecidableRelCanonicalGluing (h : ℕ) : DecidableRel (canonicalGluing h) :=
  fun a b ↦ inferInstanceAs (Decidable (b.1 = a.1 ∨ b.1 = (a.1 + 1) % 2 ^ h))

private lemma mod_succ_eq_iff {n a b : ℕ} (ha : a < n) (hb : b < n) :
    b = (a + 1) % n ↔ a = (b + (n - 1)) % n := by
  rcases lt_or_eq_of_le (show a + 1 ≤ n by omega) with ha1 | ha1 <;>
    rcases eq_or_ne b 0 with rfl | hb0
  · simp [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt (by omega : n - 1 < n)]; omega
  · rw [Nat.mod_eq_of_lt ha1, show b + (n - 1) = n + (b - 1) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]; omega
  · rw [ha1, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [ha1, Nat.mod_self, show b + (n - 1) = n + (b - 1) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]; omega

theorem isTwoRegularBipartite_canonicalGluing {h : ℕ} (hh : 1 ≤ h) :
    IsTwoRegularBipartite (canonicalGluing h) := by
  have h2 : 2 ≤ 2 ^ h := Nat.le_self_pow (by omega) 2
  refine ⟨fun a ↦ ?_, fun b ↦ ?_⟩
  · let b' : Fin (2 ^ h) := ⟨(a.1 + 1) % 2 ^ h, Nat.mod_lt _ (by omega)⟩
    have hne : a ≠ b' := fun eq ↦ by
      have hv := congrArg Fin.val eq; dsimp [b'] at hv
      by_cases ha : a.1 + 1 < 2 ^ h
      · rw [Nat.mod_eq_of_lt ha] at hv; omega
      · have ha' : a.1 + 1 = 2 ^ h := by omega
        rw [ha', Nat.mod_self] at hv; omega
    rw [show (Finset.univ.filter fun b : Fin (2 ^ h) ↦ canonicalGluing h a b) = {a, b'} by
      ext b; rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
        canonicalGluing, b', Fin.ext_iff], Finset.card_pair hne]
  · let a' : Fin (2 ^ h) := ⟨(b.1 + (2 ^ h - 1)) % 2 ^ h, Nat.mod_lt _ (by omega)⟩
    have hne : b ≠ a' := fun eq ↦ by
      have hv := congrArg Fin.val eq; dsimp [a'] at hv
      rcases eq_or_ne b.1 0 with hb | hb
      · rw [hb, zero_add, Nat.mod_eq_of_lt (by omega)] at hv; omega
      · rw [show b.1 + (2 ^ h - 1) = 2 ^ h + (b.1 - 1) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega)] at hv; omega
    have hmem : ∀ a : Fin (2 ^ h), canonicalGluing h a b ↔ a = b ∨ a = a' := fun a ↦ by
      simp only [canonicalGluing, a', Fin.ext_iff]
      rw [eq_comm (a := b.1) (b := a.1), mod_succ_eq_iff a.2 b.2]
    rw [show (Finset.univ.filter fun a : Fin (2 ^ h) ↦ canonicalGluing h a b) = {b, a'} by
      ext a; rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, hmem],
      Finset.card_pair hne]

/-- Tree depth `min j (2h + 1 - j)` of column `j : Fin (2 * h + 2)`. -/
@[expose] def layerDepth (h : ℕ) (j : Fin (2 * h + 2)) : ℕ :=
  if j.1 ≤ h then j.1 else 2 * h + 1 - j.1

/-- Set of vertices in layer `j : Fin (2 * h + 2)` of `gluedTrees h adjW`. -/
@[expose] def layerFinset (h : ℕ) (j : Fin (2 * h + 2)) : Finset (Fin (2 * treeSize h)) :=
  let n := treeSize h; let d := layerDepth h j
  Finset.univ.filter fun v ↦
    if j.1 ≤ h then 2 ^ d - 1 ≤ v.1 ∧ v.1 < 2 ^ (d + 1) - 1
    else n ≤ v.1 ∧ 2 ^ d - 1 ≤ 2 * n - 1 - v.1 ∧ 2 * n - 1 - v.1 < 2 ^ (d + 1) - 1

private def flipIdx (h : ℕ) (v : Fin (2 * treeSize h)) : Fin (2 * treeSize h) :=
  ⟨2 * treeSize h - 1 - v.1, by omega⟩

private lemma flipIdx_flipIdx (h : ℕ) (v : Fin (2 * treeSize h)) :
    flipIdx h (flipIdx h v) = v := Fin.ext (by dsimp [flipIdx]; omega)

private lemma mem_layerFinset_flip {h : ℕ} {j : Fin (2 * h + 2)} (hj : h < j.1)
    {v : Fin (2 * treeSize h)} :
    v ∈ layerFinset h j ↔ flipIdx h v ∈ layerFinset h ⟨2 * h + 1 - j.1, by omega⟩ := by
  simp only [layerFinset, layerDepth, flipIdx, show ¬ j.1 ≤ h by omega,
    show 2 * h + 1 - j.1 ≤ h by omega, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
  have hv := v.2
  have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : 2 * h + 1 - j.1 + 1 ≤ h + 1)
  exact ⟨fun h1 ↦ h1.2, fun h1 ↦ ⟨by simp [treeSize] at *; omega, h1⟩⟩

private lemma pow_interval_exists_unique {h x : ℕ} (hx : x < 2 ^ (h + 1) - 1) :
    ∃! d : ℕ, d ≤ h ∧ 2 ^ d - 1 ≤ x ∧ x < 2 ^ (d + 1) - 1 := by
  induction h with
  | zero =>
    have hx0 : x = 0 := by simp only [Nat.zero_add, pow_one] at hx; omega
    subst hx0; exact ⟨0, ⟨le_rfl, by simp⟩, fun d ⟨hd, _⟩ ↦ by omega⟩
  | succ h ih =>
    by_cases hlt : x < 2 ^ (h + 1) - 1
    · obtain ⟨d, ⟨hd, h1, h2⟩, huniq⟩ := ih hlt
      refine ⟨d, ⟨by omega, h1, h2⟩, fun d' ⟨hd', h1', h2'⟩ ↦ ?_⟩
      by_cases hd'' : d' = h + 1
      · subst hd''; omega
      · exact huniq d' ⟨by omega, h1', h2'⟩
    · refine ⟨h + 1, ⟨le_rfl, by omega, hx⟩, fun d ⟨hd, h1, h2⟩ ↦ by_contra fun hne ↦ ?_⟩
      have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : d + 1 ≤ h + 1); omega

private lemma pow_interval_succ {a b x y : ℕ}
    (ha : 2 ^ a - 1 ≤ x ∧ x < 2 ^ (a + 1) - 1) (hb : 2 ^ b - 1 ≤ y ∧ y < 2 ^ (b + 1) - 1)
    (hxy : y = 2 * x + 1 ∨ y = 2 * x + 2) : b = a + 1 := by
  have : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [pow_succ']
  have : 2 ^ (a + 2) = 2 * 2 ^ (a + 1) := by rw [pow_succ']
  by_contra hne; rcases lt_or_gt_of_ne hne with h | h
  · have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : b + 1 ≤ a + 1); omega
  · have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : a + 2 ≤ b); omega

lemma layerFinset_card (h : ℕ) (j : Fin (2 * h + 2)) :
    (layerFinset h j).card = 2 ^ layerDepth h j := by
  let n := treeSize h
  have hleft : ∀ k : Fin (2 * h + 2), k.1 ≤ h → (layerFinset h k).card = 2 ^ layerDepth h k := by
    intro k hk; let d := layerDepth h k
    have hdk : d ≤ h := by simp [d, layerDepth, hk]
    have h2d := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : d + 1 ≤ h + 1)
    have : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ']
    have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    let f : Fin (2 ^ d) → Fin (2 * n) := fun m ↦ ⟨2 ^ d - 1 + m.1, by simp [n, treeSize]; omega⟩
    rw [show layerFinset h k = Finset.univ.image f by
        ext v; rw [layerFinset, Finset.mem_filter]
        simp only [hk, ↓reduceIte, Finset.mem_univ,
          true_and, Finset.mem_image, Fin.ext_iff, f]
        change (2 ^ d - 1 ≤ v.1 ∧ v.1 < 2 ^ (d + 1) - 1) ↔
          ∃ m : Fin (2 ^ d), 2 ^ d - 1 + m.1 = v.1
        exact ⟨fun hv ↦ ⟨⟨v.1 - (2 ^ d - 1), by omega⟩, by dsimp; omega⟩,
          fun ⟨m, hm⟩ ↦ by rw [← hm]; have := m.2; omega⟩,
      Finset.card_image_of_injective _ (fun _ _ e ↦ Fin.ext (by
        have := congrArg Fin.val e; dsimp [f] at this; omega)), Finset.card_fin]
  by_cases hj : j.1 ≤ h
  · exact hleft j hj
  · have hj_lt := j.isLt
    let j' : Fin (2 * h + 2) := ⟨2 * h + 1 - j.1, by omega⟩
    have hj' : j'.1 ≤ h := by dsimp [j']; omega
    rw [Finset.card_bij (fun v _ ↦ flipIdx h v) (fun _ hv ↦ (mem_layerFinset_flip (by omega)).mp hv)
        (fun _ _ _ _ e ↦ by simpa [flipIdx_flipIdx] using congrArg (flipIdx h) e)
        (fun w hw ↦ ⟨flipIdx h w, (mem_layerFinset_flip (by omega)).mpr
          (by simpa [flipIdx_flipIdx] using hw), flipIdx_flipIdx h w⟩),
      hleft j' hj', show layerDepth h j' = layerDepth h j by
        simp only [layerDepth, j', hj, hj', ↓reduceIte]]

lemma layerFinset_exists_unique (h : ℕ) (v : Fin (2 * treeSize h)) :
    ∃! j : Fin (2 * h + 2), v ∈ layerFinset h j := by
  let n := treeSize h
  by_cases hv : v.1 < n
  · obtain ⟨d, ⟨hd, h1, h2⟩, huniq⟩ := pow_interval_exists_unique (h := h) (x := v.1) hv
    refine ⟨⟨d, by omega⟩, by
      simp only [layerFinset, layerDepth, hd, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact ⟨h1, h2⟩, fun j hj ↦ ?_⟩
    simp only [layerFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    split_ifs at hj with hjh
    · simp only [layerDepth, hjh, ↓reduceIte] at hj; exact Fin.ext (huniq j.1 ⟨hjh, hj⟩)
    · exfalso; simp only [n] at hv; exact absurd hj.1 (not_le.mpr hv)
  · have hrv : 2 * n - 1 - v.1 < 2 ^ (h + 1) - 1 := by simp [n, treeSize] at *; omega
    obtain ⟨d, ⟨hd, h1, h2⟩, huniq⟩ := pow_interval_exists_unique (h := h) hrv
    refine ⟨⟨2 * h + 1 - d, by omega⟩, ?_, fun j hj ↦ ?_⟩
    · simp only [layerFinset, layerDepth, show ¬ (2 * h + 1 - d ≤ h) by omega,
        show 2 * h + 1 - (2 * h + 1 - d) = d by omega, ↓reduceIte, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨not_lt.mp hv, h1, h2⟩
    · simp only [layerFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      split_ifs at hj with hjh
      · simp only [layerDepth, hjh, ↓reduceIte] at hj
        have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : j.1 + 1 ≤ h + 1)
        simp only [n, treeSize] at hv; omega
      simp only [layerDepth, hjh, ↓reduceIte] at hj
      have hj_lt := j.isLt
      have := huniq (2 * h + 1 - j.1) ⟨by omega, hj.2.1, hj.2.2⟩
      exact Fin.ext (by dsimp; omega)

/-- Childs et al. column-superposition state `|col j⟩` (`appendix.tex:1138-1150`). -/
def layerState (h : ℕ) (j : Fin (2 * h + 2)) (v : Fin (2 * treeSize h)) : ℂ :=
  if v ∈ layerFinset h j then (1 / Real.sqrt (2 ^ layerDepth h j) : ℂ) else 0

/-- Column isometry `V_layer` whose `j`-th column is `|col j⟩`. -/
def layerIsometry (h : ℕ) : Matrix (Fin (2 * treeSize h)) (Fin (2 * h + 2)) ℂ :=
  Matrix.of fun v j ↦ layerState h j v

theorem layerIsometry_isIsometry (h : ℕ) : IsIsometry (layerIsometry h) := by
  rw [isIsometry_def]; ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, layerIsometry, Matrix.of_apply, layerState]
    rw [(Finset.sum_congr rfl fun v _ ↦ by
        split_ifs <;> simp [sq] : (∑ v : Fin (2 * treeSize h), _) =
        ∑ v : Fin (2 * treeSize h),
          if v ∈ layerFinset h i then ((Real.sqrt (2 ^ layerDepth h i) : ℂ)⁻¹) ^ 2 else 0),
      Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, layerFinset_card]
    have hpos : (0 : ℝ) ≤ (2 ^ layerDepth h i : ℕ) := Nat.cast_nonneg _
    have hne : ((2 ^ layerDepth h i : ℕ) : ℝ) ≠ 0 := by positivity
    norm_cast; rw [inv_pow, Real.sq_sqrt hpos, mul_inv_cancel₀ hne]
  · simp only [hij, ↓reduceIte]; refine Finset.sum_eq_zero fun v _ ↦ ?_
    simp only [layerIsometry, Matrix.of_apply, layerState]
    by_cases hvi : v ∈ layerFinset h i
    · simp [hvi, show v ∉ layerFinset h j from fun hm ↦
        hij ((layerFinset_exists_unique h v).unique hvi hm)]
    · simp [hvi]

/-- `(2h + 2) × (2h + 2)` reduced tridiagonal Hamiltonian on the layer-superposition subspace
(`appendix.tex:1145-1150`): `2` on the `(h, h+1)` gluing coupling, `√2` on adjacent tree layers. -/
def layerReducedHam (h : ℕ) : TargetOp (Fin (2 * h + 2)) :=
  Matrix.of fun i j ↦
    if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then
      if (i.1 = h ∧ j.1 = h + 1) ∨ (i.1 = h + 1 ∧ j.1 = h) then 2 else (Real.sqrt 2 : ℂ)
    else 0

theorem isHermitian_layerReducedHam (h : ℕ) : (layerReducedHam h).IsHermitian := by
  ext i j; simp only [Matrix.conjTranspose_apply, layerReducedHam, Matrix.of_apply]
  by_cases h1 : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
  · have h1' : j.1 + 1 = i.1 ∨ i.1 + 1 = j.1 := h1.symm
    simp only [h1, h1', ↓reduceIte]
    by_cases h2 : (i.1 = h ∧ j.1 = h + 1) ∨ (i.1 = h + 1 ∧ j.1 = h)
    · have h2' : (j.1 = h ∧ i.1 = h + 1) ∨ (j.1 = h + 1 ∧ i.1 = h) := by tauto
      simp [h2, h2']
    · have h2' : ¬ ((j.1 = h ∧ i.1 = h + 1) ∨ (j.1 = h + 1 ∧ i.1 = h)) := by tauto
      simp [h2, h2']
  · have h1' : ¬ (j.1 + 1 = i.1 ∨ i.1 + 1 = j.1) := by tauto
    simp [h1, h1']

private lemma mem_layerFinset_bounds {h : ℕ} {k : Fin (2 * h + 2)} {v : Fin (2 * treeSize h)}
    (hv : v ∈ layerFinset h k) : (k.1 ≤ h → v.1 < treeSize h) ∧ (h < k.1 → treeSize h ≤ v.1) := by
  rw [layerFinset, Finset.mem_filter] at hv; rcases hv with ⟨_, hv⟩; dsimp only [layerDepth] at hv
  split_ifs at hv with hk
  · have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : k.1 + 1 ≤ h + 1)
    exact ⟨fun _ ↦ by simp [treeSize]; omega, fun hb ↦ absurd hk (by omega)⟩
  · exact ⟨fun hb ↦ absurd hb hk, fun _ ↦ hv.1⟩

private lemma mem_layerFinset_h {h : ℕ} {u : Fin (2 * treeSize h)} :
    u ∈ layerFinset h ⟨h, by omega⟩ ↔ 2 ^ h - 1 ≤ u.1 ∧ u.1 < treeSize h := by
  rw [layerFinset, Finset.mem_filter]
  have htr : treeSize h = 2 ^ (h + 1) - 1 := rfl
  simp only [layerDepth, le_refl, ↓reduceIte, Finset.mem_univ, true_and, htr]

private lemma mem_layerFinset_h_succ {h : ℕ} {v : Fin (2 * treeSize h)} :
    v ∈ layerFinset h ⟨h + 1, by omega⟩ ↔ treeSize h ≤ v.1 ∧ v.1 < treeSize h + 2 ^ h := by
  simp only [layerFinset, layerDepth, show ¬ h + 1 ≤ h by omega, ↓reduceIte,
    Finset.mem_filter, Finset.mem_univ, true_and, show 2 * h + 1 - (h + 1) = h by omega]
  have := v.2; have : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [pow_succ']
  constructor <;> intro h1 <;> simp [treeSize] at * <;> omega

private lemma filter_adj_left_child_card {h : ℕ} {adjW : Fin (2 ^ h) → Fin (2 ^ h) → Prop}
    [DecidableRel adjW] {i : Fin (2 * h + 2)} (hi : i.1 < h) {u : Fin (2 * treeSize h)}
    (hu : u ∈ layerFinset h i) :
    ((layerFinset h ⟨i.1 + 1, by omega⟩).filter (fun v ↦ (gluedTrees h adjW).Adj u v)).card =
      2 := by
  have hun := (mem_layerFinset_bounds hu).1 hi.le
  have : 2 ^ (i.1 + 2) = 2 * 2 ^ (i.1 + 1) := by rw [pow_succ']
  have : 2 ^ (i.1 + 1) = 2 * 2 ^ i.1 := by rw [pow_succ']
  have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : i.1 + 2 ≤ h + 1)
  have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : i.1 + 1 ≤ h)
  simp only [layerFinset, layerDepth, hi.le, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
    true_and] at hu
  let c₁ : Fin (2 * treeSize h) := ⟨2 * u.1 + 1, by simp [treeSize]; omega⟩
  let c₂ : Fin (2 * treeSize h) := ⟨2 * u.1 + 2, by simp [treeSize]; omega⟩
  rw [show (layerFinset h ⟨i.1 + 1, by omega⟩).filter (fun v ↦ (gluedTrees h adjW).Adj u v) =
      {c₁, c₂} by
    ext v; rw [Finset.mem_filter, layerFinset, Finset.mem_filter]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, c₁, c₂,
      layerDepth, show i.1 + 1 ≤ h by omega, ↓reduceIte, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨_, _, ht⟩ | ⟨hu1, _, _⟩ | ⟨hu1, hv1, _⟩ | ⟨_, hu1, _⟩⟩
      · rcases ht with h1 | h1 | h1 | h1 <;> dsimp at h1
        · exact Or.inl h1
        · exact Or.inr h1
        · omega
        · omega
      · omega
      · simp [treeSize] at *; omega
      · omega
    · rintro (hv | hv)
      · have hveq : v = c₁ := Fin.ext hv; subst hveq
        refine ⟨⟨by omega, by omega⟩, Or.inl ⟨hun, by simp [treeSize]; omega, Or.inl rfl⟩⟩
      · have hveq : v = c₂ := Fin.ext hv; subst hveq
        refine ⟨⟨by omega, by omega⟩,
          Or.inl ⟨hun, by simp [treeSize]; omega, Or.inr (Or.inl rfl)⟩⟩,
    Finset.card_pair (by simp [Fin.ext_iff, c₁, c₂])]

private lemma filter_adj_left_parent_card {h : ℕ} {adjW : Fin (2 ^ h) → Fin (2 ^ h) → Prop}
    [DecidableRel adjW] {i : Fin (2 * h + 2)} (h0 : 0 < i.1) (hi : i.1 ≤ h)
    {u : Fin (2 * treeSize h)} (hu : u ∈ layerFinset h i) :
    ((layerFinset h ⟨i.1 - 1, by omega⟩).filter (fun v ↦ (gluedTrees h adjW).Adj u v)).card =
      1 := by
  have hun := (mem_layerFinset_bounds hu).1 hi
  have : 2 ^ i.1 = 2 * 2 ^ (i.1 - 1) := by rw [← pow_succ', Nat.sub_add_cancel h0]
  have : 2 ^ (i.1 + 1) = 2 * 2 ^ i.1 := by rw [pow_succ']
  have : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [pow_succ']
  have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : i.1 ≤ h + 1)
  have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : i.1 ≤ h)
  let p : Fin (2 * treeSize h) := ⟨(u.1 - 1) / 2, by omega⟩
  rw [show (layerFinset h ⟨i.1 - 1, by omega⟩).filter (fun v ↦ (gluedTrees h adjW).Adj u v) =
      {p} by
    ext v; rw [Finset.mem_filter, layerFinset, Finset.mem_filter]
    simp only [Finset.mem_singleton, Fin.ext_iff, p,
      layerDepth, show i.1 - 1 ≤ h by omega, ↓reduceIte, Finset.mem_univ, true_and,
      show i.1 - 1 + 1 = i.1 by omega]
    simp only [layerFinset, layerDepth, hi, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
      true_and] at hu
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨_, _, ht⟩ | ⟨hu1, _, _⟩ | ⟨_, hv1, _⟩ | ⟨_, hu1, _⟩⟩
      · rcases ht with h1 | h1 | h1 | h1 <;> dsimp at h1 <;> omega
      · omega
      · simp [treeSize] at *; omega
      · omega
    · rintro hv; have hveq : v = p := Fin.ext hv; subst hveq
      refine ⟨⟨by omega, by omega⟩, Or.inl ⟨hun, by simp [treeSize]; omega, ?_⟩⟩
      dsimp [perfectBinaryTree]; omega,
    Finset.card_singleton]

private lemma gluedTrees_flip_filter_card {h : ℕ} {adjW : Fin (2 ^ h) → Fin (2 ^ h) → Prop}
    [DecidableRel adjW] {i j : Fin (2 * h + 2)} (hi : h < i.1) (hj : h < j.1)
    {u : Fin (2 * treeSize h)} (hu : u ∈ layerFinset h i) :
    ((layerFinset h j).filter (fun v ↦ (gluedTrees h adjW).Adj u v)).card =
      ((layerFinset h ⟨2 * h + 1 - j.1, by omega⟩).filter
        (fun w ↦ (gluedTrees h adjW).Adj (flipIdx h u) w)).card := by
  have hi_lt := i.isLt; have hj_lt := j.isLt
  have hun := (mem_layerFinset_bounds hu).2 hi
  have hui := (mem_layerFinset_bounds ((mem_layerFinset_flip hi).mp hu)).1 (by dsimp; omega)
  refine Finset.card_bij (fun v _ ↦ flipIdx h v) (fun v hv ↦ ?_)
    (fun _ _ _ _ e ↦ by simpa [flipIdx_flipIdx] using congrArg (flipIdx h) e) (fun w hw ↦ ?_)
  · rcases Finset.mem_filter.mp hv with ⟨hv, hadj⟩
    have hvn := (mem_layerFinset_bounds hv).2 hj
    refine Finset.mem_filter.mpr ⟨(mem_layerFinset_flip hj).mp hv, Or.inl ⟨by omega,
      (mem_layerFinset_bounds ((mem_layerFinset_flip hj).mp hv)).1 (by dsimp; omega), ?_⟩⟩
    rcases hadj with ⟨h1, _⟩ | ⟨_, _, h1⟩ | ⟨_, h1, _⟩ | ⟨h1, _⟩
    · exact absurd h1 (by omega)
    · exact h1
    all_goals omega
  · rcases Finset.mem_filter.mp hw with ⟨hw, hadj⟩
    have hwn := (mem_layerFinset_bounds hw).1 (by dsimp; omega)
    refine ⟨flipIdx h w, Finset.mem_filter.mpr
      ⟨(mem_layerFinset_flip hj).mpr (by simpa [flipIdx_flipIdx] using hw),
        Or.inr (Or.inl ⟨hun, by simp [flipIdx]; omega, ?_⟩)⟩, flipIdx_flipIdx h w⟩
    rcases hadj with ⟨_, _, ht⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩
    · simpa [flipIdx, show 2 * treeSize h - 1 - (2 * treeSize h - 1 - w.1) = w.1 by omega] using ht
    all_goals omega

private lemma layerFinset_middle_left {h : ℕ} {i : Fin (2 * h + 2)} {u : Fin (2 * treeSize h)}
    (hi : i.1 ≤ h) (hu : u ∈ layerFinset h i) (hu' : 2 ^ h - 1 ≤ u.1) : i.1 = h := by
  simp only [layerFinset, layerDepth, hi, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
    true_and] at hu
  by_contra; have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : i.1 + 1 ≤ h); omega

private lemma layerFinset_middle_right {h : ℕ} {i : Fin (2 * h + 2)} {u : Fin (2 * treeSize h)}
    (hi : h < i.1) (hu : u ∈ layerFinset h i) (hu' : u.1 < treeSize h + 2 ^ h) : i.1 = h + 1 := by
  simp only [layerFinset, layerDepth, show ¬ i.1 ≤ h by omega, ↓reduceIte, Finset.mem_filter,
    Finset.mem_univ, true_and] at hu
  by_contra; have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : 2 * h + 1 - i.1 + 1 ≤ h)
  simp [treeSize] at *; omega

private lemma filter_adj_card {h : ℕ} {adjW : Fin (2 ^ h) → Fin (2 ^ h) → Prop}
    [DecidableRel adjW] (hW : IsTwoRegularBipartite adjW)
    {i j : Fin (2 * h + 2)} {u : Fin (2 * treeSize h)} (hu : u ∈ layerFinset h i) :
    ((layerFinset h j).filter (fun v ↦ (gluedTrees h adjW).Adj u v)).card =
      if j.1 = i.1 + 1 then if i.1 ≤ h then 2 else 1
      else if i.1 = j.1 + 1 then if h < i.1 then 2 else 1 else 0 := by
  let n := treeSize h; have hun := mem_layerFinset_bounds hu
  have hi_lt := i.isLt; have hj_lt := j.isLt
  have hadj_layers : ∀ v ∈ layerFinset h j, (gluedTrees h adjW).Adj u v →
      j.1 = i.1 + 1 ∨ i.1 = j.1 + 1 := fun v hv hadj ↦ by
    have hvn := mem_layerFinset_bounds hv
    have ht : ∀ {a b : ℕ} {x y : Fin (treeSize h)},
        2 ^ a - 1 ≤ x.1 ∧ x.1 < 2 ^ (a + 1) - 1 → 2 ^ b - 1 ≤ y.1 ∧ y.1 < 2 ^ (b + 1) - 1 →
        (perfectBinaryTree h).Adj x y → b = a + 1 ∨ a = b + 1 := fun hx hy h1 ↦ by
      rcases h1 with h1 | h1 | h1 | h1
      · exact Or.inl (pow_interval_succ hx hy (Or.inl h1))
      · exact Or.inl (pow_interval_succ hx hy (Or.inr h1))
      · exact Or.inr (pow_interval_succ hy hx (Or.inl h1))
      · exact Or.inr (pow_interval_succ hy hx (Or.inr h1))
    rcases hadj with ⟨hu1, hv1, h1⟩ | ⟨hu1, hv1, h1⟩ | ⟨hu1, hv1, _⟩ | ⟨hv1, hu1, _⟩
    · have hi : i.1 ≤ h := not_lt.mp fun hb ↦ by have := hun.2 hb; omega
      have hj : j.1 ≤ h := not_lt.mp fun hb ↦ by have := hvn.2 hb; omega
      simp only [layerFinset, layerDepth, hi, hj, ↓reduceIte, Finset.mem_filter,
        Finset.mem_univ, true_and] at hu hv
      exact ht hu hv h1
    · have hi : h < i.1 := not_le.mp fun hb ↦ by have := hun.1 hb; omega
      have hj : h < j.1 := not_le.mp fun hb ↦ by have := hvn.1 hb; omega
      simp only [layerFinset, layerDepth, show ¬ i.1 ≤ h by omega, show ¬ j.1 ≤ h by omega,
        ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      have := ht hu.2 hv.2 h1; omega
    · have := layerFinset_middle_left (not_lt.mp fun hb ↦ by have := hun.2 hb; omega) hu hu1.1
      have := layerFinset_middle_right (not_le.mp fun hb ↦ by have := hvn.1 hb; omega) hv hv1.2
      left; omega
    · have := layerFinset_middle_right (not_le.mp fun hb ↦ by have := hun.1 hb; omega) hu hu1.2
      have := layerFinset_middle_left (not_lt.mp fun hb ↦ by have := hvn.2 hb; omega) hv hv1.1
      right; omega
  split_ifs with hnext hih hprev hih'
  · rw [show j = ⟨i.1 + 1, by omega⟩ from Fin.ext hnext]
    by_cases hlt : i.1 < h
    · exact filter_adj_left_child_card hlt hu
    · have heqi : i = ⟨h, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heqi] at hu
      have hu' := mem_layerFinset_h.mp hu
      let a : Fin (2 ^ h) := ⟨u.1 - (2 ^ h - 1), by simp [treeSize] at hu'; omega⟩
      rw [show (⟨i.1 + 1, by omega⟩ : Fin (2 * h + 2)) = ⟨h + 1, by omega⟩ from
        Fin.ext (by dsimp; omega)]
      trans (Finset.univ.filter fun b ↦ adjW a b).card
      · have h2h : 2 ^ (h + 1) = 2 * 2 ^ h := pow_succ' 2 h
        refine Finset.card_bij (fun v hv ↦ ⟨v.1 - n, by
            have := mem_layerFinset_h_succ.mp (Finset.mem_filter.mp hv).1; omega⟩)
          (fun v hv ↦ by
            rcases Finset.mem_filter.mp hv with ⟨hvm, ha⟩; have := mem_layerFinset_h_succ.mp hvm
            rcases ha with ⟨_, hv1, _⟩ | ⟨hu1, _, _⟩ | ⟨_, _, hw⟩ | ⟨hv1, _, _⟩
            · omega
            · omega
            · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              convert hw
            · omega)
          (fun _ hv₁ _ hv₂ e ↦ Fin.ext (by
            have := mem_layerFinset_h_succ.mp (Finset.mem_filter.mp hv₁).1
            have := mem_layerFinset_h_succ.mp (Finset.mem_filter.mp hv₂).1
            have := congrArg Fin.val e; dsimp at this; omega))
          (fun b hb ↦ ⟨⟨n + b.1, by have := b.2; simp [n, treeSize]; omega⟩,
            Finset.mem_filter.mpr ⟨mem_layerFinset_h_succ.mpr ⟨by dsimp [n]; omega, by
              have := b.2; dsimp [n]; omega⟩, Or.inr (Or.inr (Or.inl ⟨hu', ⟨by dsimp [n]; omega, by
              have := b.2; dsimp [n]; omega⟩,
              by convert (Finset.mem_filter.mp hb).2; dsimp [n]; omega⟩))⟩,
            by simp⟩)
      · exact hW.1 a
  · rw [show j = ⟨i.1 + 1, by omega⟩ from Fin.ext hnext,
      gluedTrees_flip_filter_card (by omega) (by dsimp; omega) hu,
      show (⟨2 * h + 1 - (⟨i.1 + 1, by omega⟩ : Fin (2 * h + 2)).1, by dsimp; omega⟩ :
        Fin (2 * h + 2)) = ⟨(⟨2 * h + 1 - i.1, by omega⟩ : Fin (2 * h + 2)).1 - 1, by
          dsimp; omega⟩ from Fin.ext (by dsimp; omega),
      filter_adj_left_parent_card (by dsimp; omega) (by dsimp; omega)
        ((mem_layerFinset_flip (by omega)).mp hu)]
  · by_cases hgt : h + 1 < j.1 + 1
    · have hj_gt : h < j.1 := by omega
      rw [gluedTrees_flip_filter_card hih' hj_gt hu,
        show (⟨2 * h + 1 - j.1, by omega⟩ : Fin (2 * h + 2)) =
          ⟨(⟨2 * h + 1 - i.1, by omega⟩ : Fin (2 * h + 2)).1 + 1, by dsimp; omega⟩ from
          Fin.ext (by dsimp; omega),
        filter_adj_left_child_card (by dsimp; omega) ((mem_layerFinset_flip hih').mp hu)]
    · have heqi' : i = ⟨h + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have heqj : j = ⟨h, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heqi'] at hu; rw [heqj]
      have hu' := mem_layerFinset_h_succ.mp hu; let b : Fin (2 ^ h) := ⟨u.1 - n, by omega⟩
      trans (Finset.univ.filter fun a ↦ adjW a b).card
      · have h2h : 2 ^ (h + 1) = 2 * 2 ^ h := pow_succ' 2 h
        refine Finset.card_bij (fun v hv ↦ ⟨v.1 - (2 ^ h - 1), by
            have := mem_layerFinset_h.mp (Finset.mem_filter.mp hv).1
            simp [treeSize] at this; omega⟩)
          (fun v hv ↦ by
            rcases Finset.mem_filter.mp hv with ⟨hvm, ha⟩; have := mem_layerFinset_h.mp hvm
            rcases ha with ⟨_, hv1, _⟩ | ⟨hu1, _, _⟩ | ⟨_, hv1, _⟩ | ⟨_, _, hw⟩
            · omega
            · omega
            · omega
            · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              convert hw)
          (fun _ hv₁ _ hv₂ e ↦ Fin.ext (by
            have := mem_layerFinset_h.mp (Finset.mem_filter.mp hv₁).1
            have := mem_layerFinset_h.mp (Finset.mem_filter.mp hv₂).1
            have := congrArg Fin.val e; dsimp at this; omega))
          (fun a ha ↦ ⟨⟨2 ^ h - 1 + a.1, by have := a.2; simp [treeSize]; omega⟩,
            Finset.mem_filter.mpr ⟨mem_layerFinset_h.mpr ⟨Nat.le_add_right _ _, by
              change 2 ^ h - 1 + a.1 < 2 ^ (h + 1) - 1; have := a.2; omega⟩,
              Or.inr (Or.inr (Or.inr ⟨⟨Nat.le_add_right _ _, by
                change 2 ^ h - 1 + a.1 < 2 ^ (h + 1) - 1; have := a.2; omega⟩, hu', by
                convert (Finset.mem_filter.mp ha).2
                exact Nat.add_sub_cancel_left _ _⟩))⟩,
            by ext; exact Nat.add_sub_cancel_left _ _⟩)
      · exact hW.2 b
  · have hi0 : 0 < i.1 := by omega
    have hile : i.1 ≤ h := Nat.not_lt.mp hih'
    rw [show j = ⟨i.1 - 1, by omega⟩ from Fin.ext (by dsimp; omega)]
    exact filter_adj_left_parent_card hi0 hile hu
  · exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun v hv hadj ↦ by
      rcases hadj_layers v hv hadj with h1 | h1 <;> contradiction)

theorem gluedTrees_edgeFinset_card (h : ℕ) {adjW : Fin (2 ^ h) → Fin (2 ^ h) → Prop}
    [DecidableRel adjW] (hW : IsTwoRegularBipartite adjW) :
    (gluedTrees h adjW).edgeFinset.card = 3 * 2 ^ (h + 1) - 4 := by
  classical
  have hcard2 := hW.1 ⟨0, pow_pos (by norm_num) h⟩
  have hle := (Finset.card_filter_le Finset.univ fun b ↦
    adjW ⟨0, pow_pos (by norm_num) h⟩ b).trans_eq (Finset.card_fin (2 ^ h))
  have h2pow : 2 ≤ 2 ^ h := by omega
  have hh : 1 ≤ h := by by_contra hb; simp [show h = 0 by omega] at h2pow
  have hpart : (Finset.univ : Finset (Fin (2 * treeSize h))) =
      Finset.univ.biUnion (layerFinset h) := by
    ext v; simpa using (layerFinset_exists_unique h v).exists
  have hdisj :
      (↑(Finset.univ : Finset (Fin (2 * h + 2))) : Set (Fin (2 * h + 2))).PairwiseDisjoint
        (layerFinset h) :=
    fun _ _ _ _ hj ↦ Finset.disjoint_left.mpr fun v h1 h2 ↦
      hj ((layerFinset_exists_unique h v).unique h1 h2)
  have hdeg : ∀ i : Fin (2 * h + 2), ∀ u ∈ layerFinset h i,
      (gluedTrees h adjW).degree u = if i.1 = 0 ∨ i.1 = 2 * h + 1 then 2 else 3 := by
    intro i u hu
    have hnb : (gluedTrees h adjW).neighborFinset u =
        Finset.univ.biUnion (fun j ↦ (layerFinset h j).filter fun v ↦
          (gluedTrees h adjW).Adj u v) := by
      ext v; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_biUnion, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨fun hv ↦ let ⟨j, hj, _⟩ := layerFinset_exists_unique h v; ⟨j, hj, hv⟩,
        fun ⟨_, _, hv⟩ ↦ hv⟩
    rw [SimpleGraph.degree, hnb, Finset.card_biUnion (fun _ _ _ _ hj ↦
      (hdisj (Finset.mem_coe.mpr (Finset.mem_univ _))
        (Finset.mem_coe.mpr (Finset.mem_univ _)) hj).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    simp_rw [filter_adj_card hW hu]
    by_cases h0 : i.1 = 0
    · rw [Finset.sum_eq_single ⟨1, by omega⟩ (fun _ _ hj ↦ by
        simp [Fin.ext_iff] at hj; split_ifs <;> omega) (fun hm ↦ absurd (Finset.mem_univ _) hm)]
      simp [h0]
    · by_cases hlast : i.1 = 2 * h + 1
      · rw [Finset.sum_eq_single ⟨2 * h, by omega⟩ (fun _ _ hj ↦ by
          simp [Fin.ext_iff] at hj; split_ifs <;> omega) (fun hm ↦ absurd (Finset.mem_univ _) hm)]
        simp only [hlast, or_true, ↓reduceIte]; split_ifs <;> omega
      · rw [Finset.sum_eq_add ⟨i.1 + 1, by omega⟩ ⟨i.1 - 1, by omega⟩ (by simp [Fin.ext_iff]; omega)
          (fun _ _ hj ↦ by simp [Fin.ext_iff] at hj; split_ifs <;> omega)
          (fun hm ↦ absurd (Finset.mem_univ _) hm) (fun hm ↦ absurd (Finset.mem_univ _) hm)]
        simp only [show ¬ (i.1 = 0 ∨ i.1 = 2 * h + 1) by omega, ↓reduceIte]; split_ifs <;> omega
  have hsum_deg : ∑ u : Fin (2 * treeSize h), (gluedTrees h adjW).degree u =
      ∑ i : Fin (2 * h + 2),
        (layerFinset h i).card * (if i.1 = 0 ∨ i.1 = 2 * h + 1 then 2 else 3) := by
    have hbi := Finset.sum_biUnion (s := (Finset.univ : Finset (Fin (2 * h + 2))))
      (t := layerFinset h) (f := fun u ↦ (gluedTrees h adjW).degree u)
      (fun a ha b hb hab ↦ hdisj ha hb hab)
    rw [← hpart] at hbi
    rw [hbi]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_congr rfl fun u hu ↦ hdeg i u hu, Finset.sum_const, smul_eq_mul]
  have hadd : (∑ i : Fin (2 * h + 2), (layerFinset h i).card *
      (if i.1 = 0 ∨ i.1 = 2 * h + 1 then 2 else 3)) + 2 = 3 * (2 * treeSize h) := by
    have hnot : ¬ (2 * h + 1 ≤ h) := by omega
    have h0l : (layerFinset h 0).card = 1 ∧
        (layerFinset h ⟨2 * h + 1, by omega⟩).card = 1 := by
      simp [layerFinset_card, layerDepth, hnot]
    have htot : ∑ i : Fin (2 * h + 2), (layerFinset h i).card = 2 * treeSize h := by
      rw [← Finset.card_biUnion hdisj, ← hpart, Finset.card_fin]
    have hbd_sum : (∑ i : Fin (2 * h + 2),
        if i = 0 ∨ i = ⟨2 * h + 1, by omega⟩ then (layerFinset h i).card else 0) = 2 := by
      rw [Finset.sum_eq_add 0 ⟨2 * h + 1, by omega⟩
        (by simp [Fin.ext_iff])
        (fun _ _ hi ↦ by
          split_ifs with hc
          · exact absurd hc (not_or.mpr hi)
          · rfl)
        (fun hm ↦ absurd (Finset.mem_univ _) hm) (fun hm ↦ absurd (Finset.mem_univ _) hm)]
      rw [h0l.1, h0l.2]
      simp
    have hsplit : (∑ i : Fin (2 * h + 2), 3 * (layerFinset h i).card) =
        (∑ i : Fin (2 * h + 2),
          (layerFinset h i).card * (if i.1 = 0 ∨ i.1 = 2 * h + 1 then 2 else 3)) +
        ∑ i : Fin (2 * h + 2),
          if i = 0 ∨ i = ⟨2 * h + 1, by omega⟩ then (layerFinset h i).card else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Fin.ext_iff, Fin.val_zero]; split_ifs <;> ring
    calc (∑ i : Fin (2 * h + 2), (layerFinset h i).card *
          (if i.1 = 0 ∨ i.1 = 2 * h + 1 then 2 else 3)) + 2
        = ∑ i : Fin (2 * h + 2), 3 * (layerFinset h i).card := by rw [hsplit, hbd_sum]
      _ = 3 * ∑ i : Fin (2 * h + 2), (layerFinset h i).card := (Finset.mul_sum ..).symm
      _ = 3 * (2 * treeSize h) := by rw [htot]
  have h2e := SimpleGraph.sum_degrees_eq_twice_card_edges (gluedTrees h adjW)
  have : 2 ≤ 2 ^ (h + 1) := Nat.le_self_pow (by omega) 2
  have heq : 3 * (2 * treeSize h) = 3 * (2 * (2 ^ (h + 1) - 1)) := rfl
  rw [← hsum_deg, h2e, heq] at hadd
  omega

theorem gluedTrees14_edgeFinset_card : gluedTrees14.edgeFinset.card = 20 := by
  change (gluedTrees 2 gluing14).edgeFinset.card = 20
  convert gluedTrees_edgeFinset_card 2 isTwoRegularBipartite_gluing14

/-- Embedding and gate counts for `gluedTrees14` (`appendix.tex:1098`, `tab:glued_trees_gate_counts`
gives `4 * 40 = 160` 2-local ops at `r = 4` vs `120` at `appendix.tex:1114`). -/
theorem gluedTrees14_embeddings (g : ℝ) :
    let A := gluedTrees14.adjMatrix ℂ; let L := graphNegLaplacian gluedTrees14
    IsEmbeddingWith 14 0 0 (oneHotPenFreeH A) A (oneHotIsometry 14) 1 ∧
    IsEmbeddingWith 14 0 0 (oneHotPenFreeH L) L (oneHotIsometry 14) 1 ∧
    IsIonQModelOp (oneHotPenFreeH L) ∧
    twoLocalPauliCount ((g : ℂ) • oneHotHpenSumZ 14 + oneHotQ A) = 20 ∧
    twoLocalPauliCount (oneHotPenFreeH L) = 40 ∧
    4 * twoLocalPauliCount (oneHotPenFreeH L) = 160 := by
  intro A L
  have h20 : twoLocalPauliCount ((g : ℂ) • oneHotHpenSumZ 14 + oneHotQ A) = 20 := by
    trans gluedTrees14.edgeFinset.card
    · convert twoLocalPauliCount_oneHot_sumZ_adj g gluedTrees14
    · exact gluedTrees14_edgeFinset_card
  have h40 : twoLocalPauliCount (oneHotPenFreeH L) = 40 := by
    dsimp [L]; rw [twoLocalPauliCount_oneHotPenFree_graphNegLaplacian, gluedTrees14_edgeFinset_card]
  exact ⟨oneHotPenFreeH_isEmbeddingWith (gluedTrees14.isHermitian_adjMatrix ℂ),
    oneHotPenFreeH_isEmbeddingWith (isHermitian_graphNegLaplacian gluedTrees14),
    isIonQModelOp_oneHotPenFreeH L, h20, h40, by rw [h40]⟩

private lemma div_sqrt_two_pow_succ (d : ℕ) :
    (2 : ℂ) * (1 / Real.sqrt (2 ^ (d + 1)) : ℂ) =
      (1 / Real.sqrt (2 ^ d) : ℂ) * (Real.sqrt 2 : ℂ) ∧
    (1 : ℂ) * (1 / Real.sqrt (2 ^ d) : ℂ) =
      (1 / Real.sqrt (2 ^ (d + 1)) : ℂ) * (Real.sqrt 2 : ℂ) := by
  have hpos : (0 : ℝ) < 2 ^ d := by positivity
  have h1 : (2 : ℝ) * (1 / Real.sqrt (2 ^ (d + 1))) = 1 / Real.sqrt (2 ^ d) * Real.sqrt 2 := by
    rw [pow_succ, Real.sqrt_mul hpos.le]; field_simp; rw [Real.sq_sqrt (by norm_num)]
  have h2 : (1 : ℝ) * (1 / Real.sqrt (2 ^ d)) = 1 / Real.sqrt (2 ^ (d + 1)) * Real.sqrt 2 := by
    rw [pow_succ, Real.sqrt_mul hpos.le]; field_simp
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

theorem gluedTrees_adjMatrix_mul_layerIsometry (h : ℕ)
    {adjW : Fin (2 ^ h) → Fin (2 ^ h) → Prop} [DecidableRel adjW]
    (hW : IsTwoRegularBipartite adjW) :
    (gluedTrees h adjW).adjMatrix ℂ * layerIsometry h =
      layerIsometry h * layerReducedHam h := by
  ext u j; obtain ⟨i, hui, _⟩ := layerFinset_exists_unique h u
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hL : (∑ v : Fin (2 * treeSize h),
      (gluedTrees h adjW).adjMatrix ℂ u v * layerIsometry h v j) =
      (((layerFinset h j).filter (fun v ↦ (gluedTrees h adjW).Adj u v)).card : ℂ) *
        (1 / Real.sqrt (2 ^ layerDepth h j) : ℂ) := by
    have hterm : ∀ v : Fin (2 * treeSize h),
        (gluedTrees h adjW).adjMatrix ℂ u v * layerIsometry h v j =
        if v ∈ (layerFinset h j).filter (fun v ↦ (gluedTrees h adjW).Adj u v) then
          (1 / Real.sqrt (2 ^ layerDepth h j) : ℂ) else 0 := fun v ↦ by
      simp only [SimpleGraph.adjMatrix_apply, layerIsometry, Matrix.of_apply, layerState,
        Finset.mem_filter]
      by_cases hv : v ∈ layerFinset h j <;> by_cases ha : (gluedTrees h adjW).Adj u v <;>
        simp [hv, ha]
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have hR : (∑ k : Fin (2 * h + 2), layerIsometry h u k * layerReducedHam h k j) =
      (1 / Real.sqrt (2 ^ layerDepth h i) : ℂ) * layerReducedHam h i j := by
    rw [Finset.sum_eq_single i (fun k _ hk ↦ by
      simp [layerIsometry, layerState, show u ∉ layerFinset h k from fun hm ↦
        hk ((layerFinset_exists_unique h u).unique hm hui)])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    simp [layerIsometry, layerState, hui]
  have hi_lt := i.isLt; have hj_lt := j.isLt
  rw [hL, hR, filter_adj_card hW hui]
  by_cases hnext : j.1 = i.1 + 1
  · have h1 : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := Or.inl hnext.symm
    have h2 : (i.1 = h ∧ j.1 = h + 1) ∨ (i.1 = h + 1 ∧ j.1 = h) ↔ i.1 = h := by omega
    have hred : layerReducedHam h i j = if i.1 = h then 2 else (Real.sqrt 2 : ℂ) := by
      simp only [layerReducedHam, Matrix.of_apply, h1, ↓reduceIte, h2]
    rw [hred]; simp only [hnext, ↓reduceIte]
    by_cases hi_eq : i.1 = h
    · have hdi : layerDepth h i = h := by dsimp [layerDepth]; simp [hi_eq]
      have hdj : layerDepth h j = h := by dsimp [layerDepth]; split_ifs <;> omega
      simp [hi_eq, hdi, hdj, mul_comm]
    · by_cases hih : i.1 ≤ h
      · have hdj : layerDepth h j = layerDepth h i + 1 := by dsimp [layerDepth]; split_ifs <;> omega
        simp only [hi_eq, hih, ↓reduceIte, Nat.cast_ofNat, hdj]
        exact (div_sqrt_two_pow_succ (layerDepth h i)).1
      · have hdi : layerDepth h i = layerDepth h j + 1 := by dsimp [layerDepth]; split_ifs <;> omega
        simp only [hi_eq, hih, ↓reduceIte, Nat.cast_one, hdi]
        exact (div_sqrt_two_pow_succ (layerDepth h j)).2
  · by_cases hprev : i.1 = j.1 + 1
    · have h1 : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := Or.inr hprev.symm
      have h2 : (i.1 = h ∧ j.1 = h + 1) ∨ (i.1 = h + 1 ∧ j.1 = h) ↔ i.1 = h + 1 := by omega
      have hred : layerReducedHam h i j = if i.1 = h + 1 then 2 else (Real.sqrt 2 : ℂ) := by
        simp only [layerReducedHam, Matrix.of_apply, h1, ↓reduceIte, h2]
      have hne : j.1 ≠ j.1 + 1 + 1 := by omega
      have hif : (if j.1 = i.1 + 1 then if i.1 ≤ h then 2 else 1
          else if i.1 = j.1 + 1 then if h < i.1 then 2 else 1 else 0) =
          if h < i.1 then 2 else 1 := by simp [hne, hprev]
      rw [hred, hif]
      by_cases hi_eq : i.1 = h + 1
      · have hdi : layerDepth h i = h := by dsimp [layerDepth]; split_ifs <;> omega
        have hdj : layerDepth h j = h := by dsimp [layerDepth]; split_ifs <;> omega
        simp only [hi_eq, Nat.lt_succ_self, ↓reduceIte, Nat.cast_ofNat, hdi, hdj, mul_comm]
      · by_cases hih : h < i.1
        · have hdj : layerDepth h j = layerDepth h i + 1 := by
            dsimp [layerDepth]; split_ifs <;> omega
          simp only [hi_eq, hih, ↓reduceIte, Nat.cast_ofNat, hdj]
          exact (div_sqrt_two_pow_succ (layerDepth h i)).1
        · have hdi : layerDepth h i = layerDepth h j + 1 := by
            dsimp [layerDepth]; split_ifs <;> omega
          simp only [hi_eq, hih, ↓reduceIte, Nat.cast_one, hdi]
          exact (div_sqrt_two_pow_succ (layerDepth h j)).2
    · simp only [layerReducedHam, Matrix.of_apply, hnext, hprev, ↓reduceIte,
        show ¬ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) by omega, Nat.cast_zero, zero_mul, mul_zero]

/-- Exact action `A_h |col j⟩`, `(2h + 2)`-dimensional invariant subspace `IsBlockDiag`, and exact
compressed quantum walk `Vᴴ exp(-i t A_h) V = exp(-i t H_red)` (`appendix.tex:1138-1150`). -/
theorem gluedTrees_layer_compression (h : ℕ) {adjW : Fin (2 ^ h) → Fin (2 ^ h) → Prop}
    [DecidableRel adjW] (hW : IsTwoRegularBipartite adjW) (t : ℝ) :
    let A := (gluedTrees h adjW).adjMatrix ℂ
    let V := layerIsometry h; let Hred := layerReducedHam h
    IsIsometry V ∧ IsBlockDiag (V * Vᴴ) A ∧ Vᴴ * A * V = Hred ∧
    Module.finrank ℂ (LinearMap.range (Matrix.toEuclideanLin (𝕜 := ℂ) V)) = 2 * h + 2 ∧
    (∀ j : Fin (2 * h + 2), A *ᵥ layerState h j =
      fun u ↦ ∑ i : Fin (2 * h + 2), Hred i j * layerState h i u) ∧
    Vᴴ * NormedSpace.exp ((-Complex.I * (t : ℂ)) • A) * V =
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • Hred) := by
  intro A V Hred
  have hV := layerIsometry_isIsometry h
  have hmul : A * V = V * Hred := gluedTrees_adjMatrix_mul_layerIsometry h hW
  have hcomm : (V * Vᴴ) * A = A * (V * Vᴴ) := by
    calc (V * Vᴴ) * A = V * (Aᴴ * V)ᴴ := by rw [Matrix.mul_assoc]; simp [Matrix.conjTranspose_mul]
      _ = V * (A * V)ᴴ := by rw [((gluedTrees h adjW).isHermitian_adjMatrix ℂ).eq]
      _ = V * (V * Hred)ᴴ := by rw [hmul]
      _ = V * Hred * Vᴴ := by
        rw [Matrix.conjTranspose_mul, (isHermitian_layerReducedHam h).eq, Matrix.mul_assoc]
      _ = A * (V * Vᴴ) := by rw [← hmul, Matrix.mul_assoc]
  have hbd : IsBlockDiag (V * Vᴴ) A := by
    rw [isBlockDiag_def]; refine ⟨?_, ?_⟩
    · have h1 : (V * Vᴴ) * A * (1 - V * Vᴴ) =
          A * (V * Vᴴ) - A * ((V * Vᴴ) * (V * Vᴴ)) := by
        rw [hcomm, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
      rw [h1, isometry_proj_mul_self hV, sub_self]
    · have h1 : (1 - V * Vᴴ) * A * (V * Vᴴ) =
          A * (V * Vᴴ) - (V * Vᴴ) * (A * (V * Vᴴ)) := by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, Matrix.mul_assoc (V * Vᴴ) A (V * Vᴴ)]
      rw [h1, ← Matrix.mul_assoc (V * Vᴴ) A (V * Vᴴ), hcomm,
        Matrix.mul_assoc A (V * Vᴴ) (V * Vᴴ), isometry_proj_mul_self hV, sub_self]
  have hcomp : Vᴴ * A * V = Hred := by
    rw [Matrix.mul_assoc, hmul, ← Matrix.mul_assoc, hV.eq, one_mul]
  have hinj : Function.Injective (Matrix.toEuclideanLin (𝕜 := ℂ) V) := fun x y hxy ↦ by
    have h1 := congrArg (Vᴴ *ᵥ ·) (congrArg WithLp.ofLp hxy)
    change Vᴴ *ᵥ (V *ᵥ x.ofLp) = Vᴴ *ᵥ (V *ᵥ y.ofLp) at h1
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hV.eq, Matrix.one_mulVec,
      Matrix.one_mulVec] at h1
    exact WithLp.ofLp_injective 2 h1
  have hact : ∀ j : Fin (2 * h + 2), A *ᵥ layerState h j =
      fun u ↦ ∑ i : Fin (2 * h + 2), Hred i j * layerState h i u := fun j ↦ funext fun u ↦ by
    have he := congr_fun₂ hmul u j
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, V, layerIsometry, Matrix.of_apply]
      at he ⊢
    rw [he]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hexp : Vᴴ * NormedSpace.exp ((-Complex.I * (t : ℂ)) • A) * V =
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • Hred) := by
    have hsmul : IsBlockDiag (V * Vᴴ) ((-Complex.I * (t : ℂ)) • A) := by
      rw [isBlockDiag_def] at hbd ⊢
      exact ⟨by simp [hbd.1], by simp [hbd.2]⟩
    rw [isometry_conjTranspose_mul_exp_mul hV hsmul, Matrix.mul_smul, Matrix.smul_mul, hcomp]
  exact ⟨hV, hbd, hcomp, by rw [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace_fin],
    hact, hexp⟩

end

end Papers.arxiv_2401_08550
