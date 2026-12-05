/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuzhen Qin, Fabio Pasqualetti, Danielle S.
   Bassett, Marcel van Gerven, "Vibrational Control of Complex Networks", arXiv:2408.08263v2,
   https://arxiv.org/abs/2408.08263v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08263.ClusterDesign

/-!
# Single-Edge Removable Cluster Designs (Section VI.B, Corollary 4(i))

Explicit vibrational removal cluster designs (`exists_removal_cluster_direct`,
`exists_removal_cluster_path`, `exists_removal_cluster_twoCycle_S2`,
`exists_removal_cluster_twoCycle_S3`) realizing Corollary 4(i)(a)–(c) of *Vibrational Control of
Complex Networks* (`arXiv:2408.08263v2`) without creating new edges.

## Main declarations

* `exists_removal_cluster_direct` (`Coro:removable(i)(a)`).
* `exists_removal_cluster_path` (`Coro:removable(i)(b)`).
* `exists_removal_cluster_twoCycle_S2`, `exists_removal_cluster_twoCycle_S3`
  (`Coro:removable(i)(c)`).

## Source correspondence

- `main.tex:703–709` (Section VI.B, Corollary 4 part `(i)`).
-/

@[expose] public section

open Filter Set Topology
open scoped Matrix

namespace Papers.arxiv_2408_08263

section SingleEdgeRemoval

variable {n : ℕ}

private lemma single_add_single_eq_zero_of_notMem_rev {i₁ j₁ i₂ j₂ a b : Fin n}
    {c₁ c₂ : ℝ} (hab : (b, a) ∉ ({(j₁, i₁), (j₂, i₂)} : Set (Fin n × Fin n))) :
    (Matrix.single i₁ j₁ c₁ + Matrix.single i₂ j₂ c₂) a b = 0 := by
  have h1 : a ≠ i₁ ∨ b ≠ j₁ := not_and_or.mp fun h ↦ hab (Or.inl (Prod.ext h.2 h.1))
  have h2 : a ≠ i₂ ∨ b ≠ j₂ := not_and_or.mp fun h ↦ hab (Or.inr (Prod.ext h.2 h.1))
  have hs1 : Matrix.single i₁ j₁ c₁ a b = 0 := by
    rcases h1 with h | h <;> simp [Matrix.single, h.symm]
  have hs2 : Matrix.single i₂ j₂ c₂ a b = 0 := by
    rcases h2 with h | h <;> simp [Matrix.single, h.symm]
  simp [hs1, hs2]

private lemma pair_driver_cluster_design_props {A : Matrix (Fin n) (Fin n) ℝ}
    {j₁ i₁ j₂ i₂ : Fin n} {c₁ c₂ : ℝ} {base : ℕ}
    (h1 : (networkDigraph A).Adj j₁ i₁) (h2 : (networkDigraph A).Adj j₂ i₂)
    (h12 : j₁ ≠ i₂) (h21 : j₂ ≠ i₁) :
    (∀ a b, (b, a) ∈ ({(j₁, i₁), (j₂, i₂)} : Set (Fin n × Fin n)) →
      (networkDigraph A).Adj b a ∧ A a b ≠ 0) ∧
    (∀ a b, (b, a) ∉ ({(j₁, i₁), (j₂, i₂)} : Set (Fin n × Fin n)) →
      (Matrix.single i₁ j₁ c₁ + Matrix.single i₂ j₂ c₂) a b = 0) ∧
    (∀ a b : Fin n, ∃ k : ℕ, base ≤ k ∧ k < base + n * n + 1 ∧
      (Matrix.of fun _ _ : Fin n ↦ (base : ℝ)) a b = (k : ℝ)) ∧
    (∀ e₁ ∈ ({(j₁, i₁), (j₂, i₂)} : Set (Fin n × Fin n)),
      ∀ e₂ ∈ ({(j₁, i₁), (j₂, i₂)} : Set (Fin n × Fin n)), e₁.1 ≠ e₂.2) := by
  refine ⟨?_, fun _ _ hab ↦ single_add_single_eq_zero_of_notMem_rev hab,
    fun _ _ ↦ ⟨base, le_rfl, by omega, rfl⟩, ?_⟩
  · intro a b hab
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hab
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h1, h1.2⟩
    · exact ⟨h2, h2.2⟩
  · rintro e₁ (rfl | rfl) e₂ (rfl | rfl)
    · exact h1.1
    · exact h12
    · exact h21
    · exact h2.1

private lemma sub_two_mul_sq_div_ne_zero (x y C : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :
    let D : ℝ := 2 * x ^ 2 / |y|
    let t : ℝ := Real.sqrt (D / (|C| + 1))
    0 < t ∧ C - 2 * x ^ 2 / (y * t ^ 2) ≠ 0 := by
  intro D t
  have hD_pos : 0 < D := div_pos (mul_pos two_pos (sq_pos_of_ne_zero hx)) (abs_pos.mpr hy)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hD_pos (by positivity))
  have ht_sq : t ^ 2 = D / (|C| + 1) := Real.sq_sqrt (div_nonneg hD_pos.le (by positivity))
  refine ⟨ht_pos, fun hzero ↦ ?_⟩
  have hval : |2 * x ^ 2 / (y * t ^ 2)| = |C| + 1 := by
    rw [abs_div, abs_mul, abs_mul, abs_two, abs_of_nonneg (sq_nonneg x),
      abs_of_nonneg (sq_nonneg t), ht_sq]
    dsimp [D]
    field_simp [abs_ne_zero.mpr hy, hx]
  have heq : C = 2 * x ^ 2 / (y * t ^ 2) := sub_eq_zero.mp hzero
  have habs := congrArg abs heq
  linarith

/-- Direct single-edge removal cluster design (`Coro:removable(i)(a)`). -/
theorem exists_removal_cluster_direct {A : Matrix (Fin n) (Fin n) ℝ} {j i : Fin n}
    (hdir : (j, i) ∈ directlyRemovableEdges A) (base : ℕ) (hbase : 0 < base) :
    ∃ (u freq Abar : Matrix (Fin n) (Fin n) ℝ),
      (∀ a b, (b, a) ∈ ({(j, i)} : Set (Fin n × Fin n)) →
        (networkDigraph A).Adj b a ∧ A a b ≠ 0) ∧
      (∀ a b, (b, a) ∉ ({(j, i)} : Set (Fin n × Fin n)) → u a b = 0) ∧
      (∀ a b, ∃ k : ℕ, base ≤ k ∧ k < base + n * n + 1 ∧ freq a b = (k : ℝ)) ∧
      (∀ e₁ ∈ ({(j, i)} : Set (Fin n × Fin n)),
        ∀ e₂ ∈ ({(j, i)} : Set (Fin n × Fin n)), e₁.1 ≠ e₂.2) ∧
      (∀ a b, Abar a b ≠ A a b →
        a ∈ edgeVertices ({(j, i)} : Set (Fin n × Fin n)) ∧
          b ∈ edgeVertices ({(j, i)} : Set (Fin n × Fin n))) ∧
      (∀ a b, Abar a b = clusterAveragedMatrix A u freq {(j, i)} a b) ∧
      (∀ x y, (networkDigraph Abar).Adj x y ↔
        (networkDigraph A).Adj x y ∧ (x, y) ∉ ({(j, i)} : Set (Fin n × Fin n))) ∧
      (∀ k, Abar k k = A k k) := by
  classical
  have hji : (networkDigraph A).Adj j i := hdir.1.1
  let Δ : Matrix (Fin n) (Fin n) ℝ := (-A i j) • Matrix.single i j (1 : ℝ)
  have hc : IsClusterRealizable A Δ {(j, i)} := by
    refine isClusterRealizable_single_direct hji.1 (by simp [Δ, hji.2]) ?_ ?_ ?_
    · intro a b hab; rcases hab with h | h <;> simp [Δ, Matrix.single, Ne.symm h]
    · exact mem_unidirectionalEdges.mpr ⟨hji, hdir.1.2.2⟩
    · have huni : (j, i) ∈ unidirectionalEdges A := mem_unidirectionalEdges.mpr ⟨hji, hdir.1.2.2⟩
      rw [unidirectionalMatrix_apply_eq_sign huni]
      simp [Δ, Real.sign_neg, hdir.2]
  obtain ⟨u, freq, hAs, hUs, hfb, hno2, _, hsum⟩ :=
    exists_sinusoidal_design_of_isClusterRealizable hc base hbase
  refine ⟨u, freq, A + Δ, hAs, hUs, hfb, hno2, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    have hΔnz : Δ a b ≠ 0 := by simpa [Matrix.add_apply] using hab
    simp only [Δ, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      ne_eq, ite_eq_right_iff, not_forall] at hΔnz
    rcases hΔnz with ⟨⟨rfl, rfl⟩, _⟩
    exact ⟨⟨j, Or.inl rfl⟩, ⟨i, Or.inr rfl⟩⟩
  · intro a b; rw [Matrix.add_apply, hsum a b]
  · intro x y
    by_cases hxy : (x, y) = (j, i)
    · rcases Prod.ext_iff.mp hxy with ⟨rfl, rfl⟩
      simp [networkDigraph_adj, Δ]
    · have hne : y ≠ i ∨ x ≠ j := not_and_or.mp fun h ↦ hxy (Prod.ext h.2 h.1)
      have hΔ0 : Δ y x = 0 := by rcases hne with h | h <;> simp [Δ, Matrix.single, Ne.symm h]
      simp [networkDigraph_adj, hΔ0, hxy]
  · intro k
    have hne : k ≠ i ∨ k ≠ j := by by_contra h; push Not at h; exact hji.1 (h.2.symm.trans h.1)
    have hΔ0 : Δ k k = 0 := by rcases hne with h | h <;> simp [Δ, Matrix.single, Ne.symm h]
    simp [hΔ0]

private lemma exists_removal_cluster_path_formula {A : Matrix (Fin n) (Fin n) ℝ}
    {j p q i : Fin n} (hAji0 : A j i = 0) (ht : IsTrailThree A j p q i)
    (hpi : p ≠ i) (hqj : q ≠ j) {β t : ℝ} (hβne : β ≠ 0) (ht_ne : t ≠ 0)
    (a b : Fin n) :
    let u_pj : ℝ := β * t
    let u_iq : ℝ := β * (2 * A i j / (A q p * t))
    let u : Matrix (Fin n) (Fin n) ℝ := Matrix.single p j u_pj + Matrix.single i q u_iq
    let freq : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ ↦ β
    clusterAveragedMatrix A u freq {(j, p), (q, i)} a b =
      if a = i ∧ b = j then 0
      else if a = p ∧ b = j then A p j - (1 / 2 : ℝ) * (t ^ 2 * A j p)
      else if a = i ∧ b = q then A i q - (1 / 2 : ℝ) * ((2 * A i j / (A q p * t)) ^ 2 * A q i)
      else A a b := by
  classical
  intro u_pj u_iq u freq
  have haqp : A q p ≠ 0 := ht.2.1.2
  have hUpj : u p j = u_pj := by simp [u, Matrix.single, hpi.symm, u_pj]
  have hUiq : u i q = u_iq := by simp [u, Matrix.single, hpi, u_iq]
  have hterm : ∀ c d : Fin n,
      (@ite ℝ ((c, a) ∈ ({(j, p), (q, i)} : Set (Fin n × Fin n)) ∧
          (b, d) ∈ ({(j, p), (q, i)} : Set (Fin n × Fin n)) ∧ freq a c = freq d b)
        (Classical.propDecidable _) ((u a c / freq a c) * A c d * (u d b / freq d b)) 0) =
      if (a = i ∧ c = q) ∧ (d = p ∧ b = j) then 2 * A i j
      else if (a = p ∧ c = j) ∧ (d = p ∧ b = j) then t ^ 2 * A j p
      else if (a = i ∧ c = q) ∧ (d = i ∧ b = q) then (2 * A i j / (A q p * t)) ^ 2 * A q i
      else 0 := by
    intro c d
    by_cases hmem : (c, a) ∈ ({(j, p), (q, i)} : Set (Fin n × Fin n)) ∧
        (b, d) ∈ ({(j, p), (q, i)} : Set (Fin n × Fin n))
    · rcases hmem with ⟨h1, h2⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h1 h2
      rcases h1 with ⟨hc, ha⟩ | ⟨hc, ha⟩ <;> rcases h2 with ⟨hb, hd⟩ | ⟨hb, hd⟩
      · rw [hc, ha, hb, hd]
        conv_rhs => simp [hpi]
        split_ifs with hcond
        · simp only [freq, Matrix.of_apply, hUpj, u_pj]
          field_simp [hβne]
        · exact (hcond ⟨Or.inl rfl, Or.inl rfl, rfl⟩).elim
      · rw [hc, ha, hb, hd]
        simp [hAji0, hpi, hpi.symm]
      · rw [hc, ha, hb, hd]
        conv_rhs => simp
        split_ifs with hcond
        · simp only [freq, Matrix.of_apply, hUpj, hUiq, u_pj, u_iq]
          field_simp [hβne, haqp, ht_ne]
        · exact (hcond ⟨Or.inr rfl, Or.inl rfl, rfl⟩).elim
      · rw [hc, ha, hb, hd]
        conv_rhs => simp [hpi.symm]
        split_ifs with hcond
        · simp only [freq, Matrix.of_apply, hUiq, u_iq]
          field_simp [hβne]
        · exact (hcond ⟨Or.inr rfl, Or.inr rfl, rfl⟩).elim
    · have hnot1 : ¬ ((a = i ∧ c = q) ∧ (d = p ∧ b = j)) := by
        rintro ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩; exact hmem ⟨Or.inr rfl, Or.inl rfl⟩
      have hnot2 : ¬ ((a = p ∧ c = j) ∧ (d = p ∧ b = j)) := by
        rintro ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩; exact hmem ⟨Or.inl rfl, Or.inl rfl⟩
      have hnot3 : ¬ ((a = i ∧ c = q) ∧ (d = i ∧ b = q)) := by
        rintro ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩; exact hmem ⟨Or.inr rfl, Or.inr rfl⟩
      have hnot_m : ¬ ((c, a) ∈ ({(j, p), (q, i)} : Set (Fin n × Fin n)) ∧
          (b, d) ∈ ({(j, p), (q, i)} : Set (Fin n × Fin n)) ∧ freq a c = freq d b) :=
        fun h ↦ hmem ⟨h.1, h.2.1⟩
      simp only [hnot_m, hnot1, hnot2, hnot3, ↓reduceIte]
  rw [clusterAveragedMatrix_apply]
  simp_rw [hterm]
  by_cases haij : a = i ∧ b = j
  · rw [haij.1, haij.2]
    rw [Finset.sum_eq_single q (fun c _ hcq ↦ Finset.sum_eq_zero fun d _ ↦ by
      simp [hcq, hpi.symm]) (by simp)]
    rw [Finset.sum_eq_single p (fun d _ hdp ↦ by simp [hdp, hpi.symm, hqj.symm]) (by simp)]
    simp
  · by_cases hapj : a = p ∧ b = j
    · rw [hapj.1, hapj.2]
      rw [Finset.sum_eq_single j (fun c _ hcj ↦ Finset.sum_eq_zero fun d _ ↦ by
        simp [hpi, hcj]) (by simp)]
      rw [Finset.sum_eq_single p (fun d _ hdp ↦ by simp [hpi, hdp]) (by simp)]
      simp [hpi]
    · by_cases haiq : a = i ∧ b = q
      · rw [haiq.1, haiq.2]
        rw [Finset.sum_eq_single q (fun c _ hcq ↦ Finset.sum_eq_zero fun d _ ↦ by
          simp [hcq, hpi.symm]) (by simp)]
        rw [Finset.sum_eq_single i (fun d _ hdi ↦ by simp [hdi, hpi.symm, hqj]) (by simp)]
        simp [hpi.symm, hqj]
      · have hsum0 : (∑ c : Fin n, ∑ d : Fin n,
            if (a = i ∧ c = q) ∧ (d = p ∧ b = j) then 2 * A i j
            else if (a = p ∧ c = j) ∧ (d = p ∧ b = j) then t ^ 2 * A j p
            else if (a = i ∧ c = q) ∧ (d = i ∧ b = q) then (2 * A i j / (A q p * t)) ^ 2 * A q i
            else 0) = 0 :=
          Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun d _ ↦ by
            split_ifs with h1 h2 h3
            · exact False.elim (haij ⟨h1.1.1, h1.2.2⟩)
            · exact False.elim (hapj ⟨h2.1.1, h2.2.2⟩)
            · exact False.elim (haiq ⟨h3.1.1, h3.2.2⟩)
            · rfl
        simp only [haij, hapj, haiq, hsum0, mul_zero, sub_zero, ↓reduceIte]

/-- Path-enabled single-edge removal cluster design (`Coro:removable(i)(b)`). -/
theorem exists_removal_cluster_path {A : Matrix (Fin n) (Fin n) ℝ} {j p q i : Fin n}
    (hji : (networkDigraph A).Adj j i) (hnot_uni : (j, i) ∉ unidirectionalEdges A)
    (hpath : IsPathThree A j p q i) (base : ℕ) (hbase : 0 < base) :
    ∃ (u freq Abar : Matrix (Fin n) (Fin n) ℝ),
      (∀ a b, (b, a) ∈ ({(j, p), (q, i)} : Set (Fin n × Fin n)) →
        (networkDigraph A).Adj b a ∧ A a b ≠ 0) ∧
      (∀ a b, (b, a) ∉ ({(j, p), (q, i)} : Set (Fin n × Fin n)) → u a b = 0) ∧
      (∀ a b, ∃ k : ℕ, base ≤ k ∧ k < base + n * n + 1 ∧ freq a b = (k : ℝ)) ∧
      (∀ e₁ ∈ ({(j, p), (q, i)} : Set (Fin n × Fin n)),
        ∀ e₂ ∈ ({(j, p), (q, i)} : Set (Fin n × Fin n)), e₁.1 ≠ e₂.2) ∧
      (∀ a b, Abar a b ≠ A a b →
        a ∈ edgeVertices ({(j, p), (q, i)} : Set (Fin n × Fin n)) ∧
          b ∈ edgeVertices ({(j, p), (q, i)} : Set (Fin n × Fin n))) ∧
      (∀ a b, Abar a b = clusterAveragedMatrix A u freq {(j, p), (q, i)} a b) ∧
      (∀ x y, (networkDigraph Abar).Adj x y ↔
        (networkDigraph A).Adj x y ∧ (x, y) ∉ ({(j, i)} : Set (Fin n × Fin n))) ∧
      (∀ k, Abar k k = A k k) := by
  classical
  obtain ⟨ht, _, hpi, hqj⟩ := hpath
  have hAji0 : A j i = 0 := by
    by_contra hnz; exact hnot_uni (mem_unidirectionalEdges.mpr ⟨hji, hnz⟩)
  let β : ℝ := base
  have hβ_pos : 0 < β := Nat.cast_pos.mpr hbase
  have hβne : β ≠ 0 := hβ_pos.ne'
  have haqp : A q p ≠ 0 := ht.2.1.2
  let M₁ : ℝ := if A j p = 0 then 1 else |A p j| / (2 * |A j p|)
  let M₂ : ℝ := if A q i = 0 then 1
    else |A i j| / (|A q p| * Real.sqrt (|A i q| / |A q i| + 1))
  let t : ℝ := min 1 (min (Real.sqrt M₁ / 2) M₂)
  have hM₁_pos : 0 < M₁ := by
    dsimp [M₁]; split_ifs with h
    · exact one_pos
    · exact div_pos (abs_pos.mpr ht.1.2) (mul_pos two_pos (abs_pos.mpr h))
  have hM₂_pos : 0 < M₂ := by
    dsimp [M₂]; split_ifs with h
    · exact one_pos
    · exact div_pos (abs_pos.mpr hji.2)
        (mul_pos (abs_pos.mpr haqp) (Real.sqrt_pos.mpr (by positivity)))
  have ht_pos : 0 < t :=
    lt_min one_pos (lt_min (div_pos (Real.sqrt_pos.mpr hM₁_pos) two_pos) hM₂_pos)
  let u_pj : ℝ := β * t
  let u_iq : ℝ := β * (2 * A i j / (A q p * t))
  let u : Matrix (Fin n) (Fin n) ℝ := Matrix.single p j u_pj + Matrix.single i q u_iq
  let freq : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ ↦ β
  let Abar : Matrix (Fin n) (Fin n) ℝ := clusterAveragedMatrix A u freq {(j, p), (q, i)}
  have hAbar_eq (a b : Fin n) :
      Abar a b =
        if a = i ∧ b = j then 0
        else if a = p ∧ b = j then A p j - (1 / 2 : ℝ) * (t ^ 2 * A j p)
        else if a = i ∧ b = q then A i q - (1 / 2 : ℝ) * ((2 * A i j / (A q p * t)) ^ 2 * A q i)
        else A a b :=
    exists_removal_cluster_path_formula hAji0 ht hpi hqj hβne ht_pos.ne' a b
  have hApj_nz : Abar p j ≠ 0 := by
    rw [hAbar_eq p j]
    simp only [hpi, false_and, and_self, ↓reduceIte]
    by_cases hAjp0 : A j p = 0
    · simp [hAjp0, ht.1.2]
    · have ht_le : t ≤ Real.sqrt M₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have ht_sq : t ^ 2 ≤ M₁ / 4 := by
        have h1 : t ^ 2 ≤ (Real.sqrt M₁ / 2) ^ 2 := sq_le_sq' (by linarith [ht_pos]) ht_le
        rwa [div_pow, Real.sq_sqrt hM₁_pos.le, show (2 : ℝ) ^ 2 = 4 by norm_num] at h1
      have hM₁_eq : M₁ = |A p j| / (2 * |A j p|) := by simp [M₁, hAjp0]
      have hhalf : (1 / 2 : ℝ) * (t ^ 2 * |A j p|) < |A p j| := by
        calc (1 / 2 : ℝ) * (t ^ 2 * |A j p|)
            ≤ (1 / 2 : ℝ) * ((|A p j| / (2 * |A j p|) / 4) * |A j p|) := by
              gcongr; rwa [hM₁_eq] at ht_sq
          _ = |A p j| / 16 := by field_simp [abs_ne_zero.mpr hAjp0]; ring
          _ < |A p j| := by linarith [abs_pos.mpr ht.1.2]
      intro hzero
      have heq : A p j = (1 / 2 : ℝ) * (t ^ 2 * A j p) := sub_eq_zero.mp hzero
      have habs : |A p j| = (1 / 2 : ℝ) * (t ^ 2 * |A j p|) := by
        rw [heq, abs_mul, abs_mul, abs_of_pos (by norm_num), abs_of_nonneg (sq_nonneg t)]
      linarith
  have hAiq_nz : Abar i q ≠ 0 := by
    rw [hAbar_eq i q]
    simp only [hqj, hpi.symm, and_false, ↓reduceIte, and_self]
    by_cases hAqi0 : A q i = 0
    · simp [hAqi0, ht.2.2.1.2]
    · have ht_le : t ≤ M₂ := (min_le_right _ _).trans (min_le_right _ _)
      have hM₂_eq : M₂ = |A i j| / (|A q p| * Real.sqrt (|A i q| / |A q i| + 1)) := by
        simp [M₂, hAqi0]
      have hs_pos : 0 < Real.sqrt (|A i q| / |A q i| + 1) := Real.sqrt_pos.mpr (by positivity)
      have hbound : 2 * Real.sqrt (|A i q| / |A q i| + 1) ≤ |2 * A i j / (A q p * t)| := by
        have h1 : t * (|A q p| * Real.sqrt (|A i q| / |A q i| + 1)) ≤ |A i j| := by
          rwa [hM₂_eq, le_div_iff₀ (mul_pos (abs_pos.mpr haqp) hs_pos)] at ht_le
        rw [abs_div, abs_mul, abs_mul, abs_of_pos ht_pos, abs_two,
          le_div_iff₀ (mul_pos (abs_pos.mpr haqp) ht_pos)]
        linarith
      have hsq : 4 * (|A i q| / |A q i| + 1) ≤ (2 * A i j / (A q p * t)) ^ 2 := by
        have := sq_le_sq' (by linarith [hs_pos]) hbound
        rw [sq_abs] at this
        calc 4 * (|A i q| / |A q i| + 1)
            = (2 * Real.sqrt (|A i q| / |A q i| + 1)) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
          _ ≤ (2 * A i j / (A q p * t)) ^ 2 := this
      have hbig : |A i q| < (1 / 2 : ℝ) * ((2 * A i j / (A q p * t)) ^ 2 * |A q i|) := by
        have h1 : 2 * (|A i q| + |A q i|) ≤ (2 * A i j / (A q p * t)) ^ 2 * |A q i| := by
          calc 2 * (|A i q| + |A q i|)
              ≤ 4 * (|A i q| + |A q i|) := by linarith [abs_nonneg (A i q), abs_nonneg (A q i)]
            _ = (4 * (|A i q| / |A q i| + 1)) * |A q i| := by
                field_simp [abs_ne_zero.mpr hAqi0]
            _ ≤ (2 * A i j / (A q p * t)) ^ 2 * |A q i| :=
                mul_le_mul_of_nonneg_right hsq (abs_nonneg _)
        linarith [abs_pos.mpr hAqi0]
      intro hzero
      have heq : A i q = (1 / 2 : ℝ) * ((2 * A i j / (A q p * t)) ^ 2 * A q i) :=
        sub_eq_zero.mp hzero
      have habs : |A i q| = (1 / 2 : ℝ) * ((2 * A i j / (A q p * t)) ^ 2 * |A q i|) := by
        rw [heq, abs_mul, abs_mul, abs_of_pos (by norm_num), abs_of_nonneg (sq_nonneg _)]
      linarith
  obtain ⟨hAs, hUs, hfb, hno2⟩ :=
    pair_driver_cluster_design_props (c₁ := u_pj) (c₂ := u_iq) (base := base)
      ht.1 ht.2.2.1 hji.1 ht.2.1.1.symm
  refine ⟨u, freq, Abar, hAs, hUs, hfb, hno2, ?_, fun _ _ ↦ rfl, ?_, ?_⟩
  · intro a b hab
    rw [hAbar_eq a b] at hab
    by_cases haij : a = i ∧ b = j
    · rw [haij.1, haij.2]; exact ⟨⟨q, Or.inl (Or.inr rfl)⟩, ⟨p, Or.inr (Or.inl rfl)⟩⟩
    · by_cases hapj : a = p ∧ b = j
      · rw [hapj.1, hapj.2]; exact ⟨⟨j, Or.inl (Or.inl rfl)⟩, ⟨p, Or.inr (Or.inl rfl)⟩⟩
      · by_cases haiq : a = i ∧ b = q
        · rw [haiq.1, haiq.2]; exact ⟨⟨q, Or.inl (Or.inr rfl)⟩, ⟨i, Or.inr (Or.inr rfl)⟩⟩
        · simp only [haij, hapj, haiq, ↓reduceIte] at hab; exact False.elim (hab rfl)
  · intro x y
    by_cases hxy : x = j ∧ y = i
    · rw [hxy.1, hxy.2, networkDigraph_adj, hAbar_eq i j]; simp
    · by_cases hxpy : x = j ∧ y = p
      · rw [hxpy.1, hxpy.2]
        have hne_pair : (j, p) ≠ (j, i) := fun h ↦ hpi (congrArg Prod.snd h)
        simp [networkDigraph_adj, hApj_nz, ht.1.1, ht.1.2, hne_pair]
      · by_cases hqxy : x = q ∧ y = i
        · rw [hqxy.1, hqxy.2]
          have hne_pair : (q, i) ≠ (j, i) := fun h ↦ hqj (congrArg Prod.fst h)
          simp [networkDigraph_adj, hAiq_nz, ht.2.2.1.1, ht.2.2.1.2, hne_pair]
        · have h1 : ¬ (y = i ∧ x = j) := fun h ↦ hxy ⟨h.2, h.1⟩
          have h2 : ¬ (y = p ∧ x = j) := fun h ↦ hxpy ⟨h.2, h.1⟩
          have h3 : ¬ (y = i ∧ x = q) := fun h ↦ hqxy ⟨h.2, h.1⟩
          have h4 : (x, y) ≠ (j, i) := fun h ↦ hxy ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
          rw [networkDigraph_adj, networkDigraph_adj, hAbar_eq y x]
          simp [h1, h2, h3, h4]
  · intro k
    have h1 : ¬ (k = i ∧ k = j) := fun h ↦ hji.1 (h.2.symm.trans h.1)
    have h2 : ¬ (k = p ∧ k = j) := fun h ↦ ht.1.1 (h.2.symm.trans h.1)
    have h3 : ¬ (k = i ∧ k = q) := fun h ↦ ht.2.2.1.1 (h.2.symm.trans h.1)
    rw [hAbar_eq k k]
    simp [h1, h2, h3]

private lemma exists_removal_cluster_twoCycle_S2_formula {A : Matrix (Fin n) (Fin n) ℝ}
    {j q i : Fin n} (haqi : A q i ≠ 0) (hqj : q ≠ j) {β t : ℝ} (hβne : β ≠ 0) (ht_ne : t ≠ 0)
    (a b : Fin n) :
    let u_ij : ℝ := β * t
    let u_iq : ℝ := β * ((2 * A i j - t ^ 2 * A j i) / (A q i * t))
    let u : Matrix (Fin n) (Fin n) ℝ := Matrix.single i j u_ij + Matrix.single i q u_iq
    let freq : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ ↦ β
    let C : ℝ := A i q + A j i * A i j / A q i
    clusterAveragedMatrix A u freq {(j, i), (q, i)} a b =
      if a = i ∧ b = j then 0
      else if a = i ∧ b = q then C - (2 * A i j ^ 2) / (A q i * t ^ 2)
      else A a b := by
  classical
  intro u_ij u_iq u freq C
  have hterm : ∀ c d : Fin n,
      (@ite ℝ ((c, a) ∈ ({(j, i), (q, i)} : Set (Fin n × Fin n)) ∧
          (b, d) ∈ ({(j, i), (q, i)} : Set (Fin n × Fin n)) ∧ freq a c = freq d b)
        (Classical.propDecidable _) ((u a c / freq a c) * A c d * (u d b / freq d b)) 0) =
      if a = i ∧ (c = j ∨ c = q) ∧ d = i ∧ (b = j ∨ b = q) then
        (u i c / β) * A c i * (u i b / β) else 0 := by
    intro c d
    by_cases hmem : (c, a) ∈ ({(j, i), (q, i)} : Set (Fin n × Fin n)) ∧
        (b, d) ∈ ({(j, i), (q, i)} : Set (Fin n × Fin n))
    · rcases hmem with ⟨h1, h2⟩
      have ha_eq : a = i := by rcases h1 with h | h <;> exact congrArg Prod.snd h
      have hd_eq : d = i := by rcases h2 with h | h <;> exact congrArg Prod.snd h
      have hc_or : c = j ∨ c = q := by
        rcases h1 with h | h
        · exact Or.inl (congrArg Prod.fst h)
        · exact Or.inr (congrArg Prod.fst h)
      have hb_or : b = j ∨ b = q := by
        rcases h2 with h | h
        · exact Or.inl (congrArg Prod.fst h)
        · exact Or.inr (congrArg Prod.fst h)
      rw [ha_eq, hd_eq]
      have hcond1 : (c, i) ∈ ({(j, i), (q, i)} : Set (Fin n × Fin n)) ∧
          (b, i) ∈ ({(j, i), (q, i)} : Set (Fin n × Fin n)) ∧ freq i c = freq i b :=
        ⟨ha_eq ▸ h1, hd_eq ▸ h2, rfl⟩
      have h_rhs : (if i = i ∧ (c = j ∨ c = q) ∧ i = i ∧ (b = j ∨ b = q) then
          (u i c / β) * A c i * (u i b / β) else 0) = (u i c / β) * A c i * (u i b / β) := by
        simp [hc_or, hb_or]
      rw [h_rhs]
      split_ifs
      simp [freq]
    · have hnot : ¬ (a = i ∧ (c = j ∨ c = q) ∧ d = i ∧ (b = j ∨ b = q)) := by
        rintro ⟨rfl, hc_or, rfl, hb_or⟩
        exact hmem ⟨by rcases hc_or with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl],
          by rcases hb_or with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]⟩
      have hnot_m : ¬ ((c, a) ∈ ({(j, i), (q, i)} : Set (Fin n × Fin n)) ∧
          (b, d) ∈ ({(j, i), (q, i)} : Set (Fin n × Fin n)) ∧ freq a c = freq d b) :=
        fun h ↦ hmem ⟨h.1, h.2.1⟩
      simp only [hnot_m, hnot, ↓reduceIte]
  have hUij : u i j / β = t := by
    simp [u, Matrix.single, hqj, u_ij]
    field_simp [hβne]
  have hUiq : u i q / β = (2 * A i j - t ^ 2 * A j i) / (A q i * t) := by
    simp [u, Matrix.single, hqj.symm, u_iq]
    field_simp [hβne]
  rw [clusterAveragedMatrix_apply]
  simp_rw [hterm]
  by_cases haij : a = i ∧ b = j
  · rw [haij.1, haij.2]
    have hsum : (∑ c : Fin n, ∑ d : Fin n,
        if i = i ∧ (c = j ∨ c = q) ∧ d = i ∧ (j = j ∨ j = q) then
          (u i c / β) * A c i * (u i j / β) else 0) = 2 * A i j := by
      have hinner : ∀ c : Fin n,
          (∑ d : Fin n, if i = i ∧ (c = j ∨ c = q) ∧ d = i ∧ (j = j ∨ j = q) then
            (u i c / β) * A c i * (u i j / β) else 0) =
          if c = j ∨ c = q then (u i c / β) * A c i * t else 0 := fun c ↦ by
        rw [Finset.sum_eq_single i (fun d _ hdi ↦ by simp [hdi]) (by simp)]
        by_cases hcjq : c = j ∨ c = q <;> simp [hcjq, hUij]
      rw [Finset.sum_congr rfl fun c _ ↦ hinner c]
      rw [← Finset.sum_filter,
        show Finset.univ.filter (fun c : Fin n ↦ c = j ∨ c = q) = {j, q} from by
          ext c; simp [Finset.mem_insert, Finset.mem_singleton],
        Finset.sum_pair hqj.symm, hUij, hUiq]
      field_simp [haqi, ht_ne]; ring
    rw [hsum]
    simp
  · by_cases haiq : a = i ∧ b = q
    · rw [haiq.1, haiq.2]
      have hsum : (∑ c : Fin n, ∑ d : Fin n,
          if i = i ∧ (c = j ∨ c = q) ∧ d = i ∧ (q = j ∨ q = q) then
            (u i c / β) * A c i * (u i q / β) else 0) =
          2 * (2 * A i j ^ 2 / (A q i * t ^ 2) - A j i * A i j / A q i) := by
        have hinner : ∀ c : Fin n,
            (∑ d : Fin n, if i = i ∧ (c = j ∨ c = q) ∧ d = i ∧ (q = j ∨ q = q) then
              (u i c / β) * A c i * (u i q / β) else 0) =
            if c = j ∨ c = q then (u i c / β) * A c i * (u i q / β) else 0 := fun c ↦ by
          rw [Finset.sum_eq_single i (fun d _ hdi ↦ by simp [hdi]) (by simp)]
          by_cases hcjq : c = j ∨ c = q <;> simp [hcjq]
        rw [Finset.sum_congr rfl fun c _ ↦ hinner c]
        rw [← Finset.sum_filter,
          show Finset.univ.filter (fun c : Fin n ↦ c = j ∨ c = q) = {j, q} from by
            ext c; simp [Finset.mem_insert, Finset.mem_singleton],
          Finset.sum_pair hqj.symm, hUij, hUiq]
        field_simp [haqi, ht_ne]; ring
      rw [hsum]
      simp only [hqj, and_false, ↓reduceIte, and_self, C]; ring
    · have hsum0 : (∑ c : Fin n, ∑ d : Fin n,
          if a = i ∧ (c = j ∨ c = q) ∧ d = i ∧ (b = j ∨ b = q) then
            (u i c / β) * A c i * (u i b / β) else 0) = 0 :=
        Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun d _ ↦ by
          split_ifs with h
          · rcases h.2.2.2 with rfl | rfl
            · exact False.elim (haij ⟨h.1, rfl⟩)
            · exact False.elim (haiq ⟨h.1, rfl⟩)
          · rfl
      simp only [haij, haiq, hsum0, mul_zero, sub_zero, ↓reduceIte]

/-- 2-cycle-enabled single-edge removal cluster design, Situation `(S2)`
(`Coro:removable(i)(c)`). -/
theorem exists_removal_cluster_twoCycle_S2 {A : Matrix (Fin n) (Fin n) ℝ}
    {j q i : Fin n} (hji : (networkDigraph A).Adj j i) (ht : IsTrailThree A j i q i)
    (base : ℕ) (hbase : 0 < base) :
    ∃ (u freq Abar : Matrix (Fin n) (Fin n) ℝ),
      (∀ a b, (b, a) ∈ ({(j, i), (q, i)} : Set (Fin n × Fin n)) →
        (networkDigraph A).Adj b a ∧ A a b ≠ 0) ∧
      (∀ a b, (b, a) ∉ ({(j, i), (q, i)} : Set (Fin n × Fin n)) → u a b = 0) ∧
      (∀ a b, ∃ k : ℕ, base ≤ k ∧ k < base + n * n + 1 ∧ freq a b = (k : ℝ)) ∧
      (∀ e₁ ∈ ({(j, i), (q, i)} : Set (Fin n × Fin n)),
        ∀ e₂ ∈ ({(j, i), (q, i)} : Set (Fin n × Fin n)), e₁.1 ≠ e₂.2) ∧
      (∀ a b, Abar a b ≠ A a b →
        a ∈ edgeVertices ({(j, i), (q, i)} : Set (Fin n × Fin n)) ∧
          b ∈ edgeVertices ({(j, i), (q, i)} : Set (Fin n × Fin n))) ∧
      (∀ a b, Abar a b = clusterAveragedMatrix A u freq {(j, i), (q, i)} a b) ∧
      (∀ x y, (networkDigraph Abar).Adj x y ↔
        (networkDigraph A).Adj x y ∧ (x, y) ∉ ({(j, i)} : Set (Fin n × Fin n))) ∧
      (∀ k, Abar k k = A k k) := by
  classical
  let β : ℝ := base
  have hβne : β ≠ 0 := (Nat.cast_pos.mpr hbase).ne'
  have hqj : q ≠ j := fun h ↦ ht.2.2.2.2.2 (Prod.ext h.symm rfl)
  have haqi : A q i ≠ 0 := ht.2.1.2
  let C : ℝ := A i q + A j i * A i j / A q i
  let D : ℝ := 2 * A i j ^ 2 / |A q i|
  let t : ℝ := Real.sqrt (D / (|C| + 1))
  obtain ⟨ht_pos, hC_ne⟩ := sub_two_mul_sq_div_ne_zero (A i j) (A q i) C hji.2 haqi
  let u_ij : ℝ := β * t
  let u_iq : ℝ := β * ((2 * A i j - t ^ 2 * A j i) / (A q i * t))
  let u : Matrix (Fin n) (Fin n) ℝ := Matrix.single i j u_ij + Matrix.single i q u_iq
  let freq : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ ↦ β
  let Abar : Matrix (Fin n) (Fin n) ℝ := clusterAveragedMatrix A u freq {(j, i), (q, i)}
  have hAbar_eq (a b : Fin n) :
      Abar a b =
        if a = i ∧ b = j then 0
        else if a = i ∧ b = q then C - (2 * A i j ^ 2) / (A q i * t ^ 2)
        else A a b :=
    exists_removal_cluster_twoCycle_S2_formula haqi hqj hβne ht_pos.ne' a b
  have hAiq_nz : Abar i q ≠ 0 := by
    rw [hAbar_eq i q]
    simp only [hqj, and_false, ↓reduceIte, and_self]
    dsimp only [t, D]
    exact hC_ne
  obtain ⟨hAs, hUs, hfb, hno2⟩ :=
    pair_driver_cluster_design_props (c₁ := u_ij) (c₂ := u_iq) (base := base)
      hji ht.2.2.1 hji.1 ht.2.2.1.1
  refine ⟨u, freq, Abar, hAs, hUs, hfb, hno2, ?_, fun _ _ ↦ rfl, ?_, ?_⟩
  · intro a b hab
    rw [hAbar_eq a b] at hab
    by_cases haij : a = i ∧ b = j
    · rw [haij.1, haij.2]; exact ⟨⟨j, Or.inl (Or.inl rfl)⟩, ⟨i, Or.inr (Or.inl rfl)⟩⟩
    · by_cases haiq : a = i ∧ b = q
      · rw [haiq.1, haiq.2]; exact ⟨⟨q, Or.inl (Or.inr rfl)⟩, ⟨i, Or.inr (Or.inr rfl)⟩⟩
      · simp only [haij, haiq, ↓reduceIte] at hab; exact False.elim (hab rfl)
  · intro x y
    by_cases hxy : x = j ∧ y = i
    · rw [hxy.1, hxy.2, networkDigraph_adj, hAbar_eq i j]; simp
    · by_cases hqxy : x = q ∧ y = i
      · rw [hqxy.1, hqxy.2]
        have hne_pair : (q, i) ≠ (j, i) := fun h ↦ hqj (congrArg Prod.fst h)
        simp [networkDigraph_adj, hAiq_nz, ht.2.2.1.1, ht.2.2.1.2, hne_pair]
      · have h1 : ¬ (y = i ∧ x = j) := fun h ↦ hxy ⟨h.2, h.1⟩
        have h2 : ¬ (y = i ∧ x = q) := fun h ↦ hqxy ⟨h.2, h.1⟩
        have h3 : (x, y) ≠ (j, i) := fun h ↦ hxy ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
        rw [networkDigraph_adj, networkDigraph_adj, hAbar_eq y x]
        simp [h1, h2, h3]
  · intro k
    have h1 : ¬ (k = i ∧ k = j) := fun h ↦ hji.1 (h.2.symm.trans h.1)
    have h2 : ¬ (k = i ∧ k = q) := fun h ↦ ht.2.2.1.1 (h.2.symm.trans h.1)
    rw [hAbar_eq k k]
    simp [h1, h2]

private lemma exists_removal_cluster_twoCycle_S3_formula {A : Matrix (Fin n) (Fin n) ℝ}
    {j p i : Fin n} (hajp : A j p ≠ 0) (hpi : p ≠ i) {β t : ℝ} (hβne : β ≠ 0) (ht_ne : t ≠ 0)
    (a b : Fin n) :
    let u_ij : ℝ := β * t
    let u_pj : ℝ := β * ((2 * A i j - t ^ 2 * A j i) / (A j p * t))
    let u : Matrix (Fin n) (Fin n) ℝ := Matrix.single i j u_ij + Matrix.single p j u_pj
    let freq : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ ↦ β
    let C : ℝ := A p j + A j i * A i j / A j p
    clusterAveragedMatrix A u freq {(j, i), (j, p)} a b =
      if a = i ∧ b = j then 0
      else if a = p ∧ b = j then C - (2 * A i j ^ 2) / (A j p * t ^ 2)
      else A a b := by
  classical
  intro u_ij u_pj u freq C
  have hterm : ∀ c d : Fin n,
      (@ite ℝ ((c, a) ∈ ({(j, i), (j, p)} : Set (Fin n × Fin n)) ∧
          (b, d) ∈ ({(j, i), (j, p)} : Set (Fin n × Fin n)) ∧ freq a c = freq d b)
        (Classical.propDecidable _) ((u a c / freq a c) * A c d * (u d b / freq d b)) 0) =
      if (a = i ∨ a = p) ∧ c = j ∧ (d = i ∨ d = p) ∧ b = j then
        (u a j / β) * A j d * (u d j / β) else 0 := by
    intro c d
    by_cases hmem : (c, a) ∈ ({(j, i), (j, p)} : Set (Fin n × Fin n)) ∧
        (b, d) ∈ ({(j, i), (j, p)} : Set (Fin n × Fin n))
    · rcases hmem with ⟨h1, h2⟩
      have hc_eq : c = j := by rcases h1 with h | h <;> exact congrArg Prod.fst h
      have hb_eq : b = j := by rcases h2 with h | h <;> exact congrArg Prod.fst h
      have ha_or : a = i ∨ a = p := by
        rcases h1 with h | h
        · exact Or.inl (congrArg Prod.snd h)
        · exact Or.inr (congrArg Prod.snd h)
      have hd_or : d = i ∨ d = p := by
        rcases h2 with h | h
        · exact Or.inl (congrArg Prod.snd h)
        · exact Or.inr (congrArg Prod.snd h)
      rw [hc_eq, hb_eq]
      have hcond1 : (j, a) ∈ ({(j, i), (j, p)} : Set (Fin n × Fin n)) ∧
          (j, d) ∈ ({(j, i), (j, p)} : Set (Fin n × Fin n)) ∧ freq a j = freq d j :=
        ⟨hc_eq ▸ h1, hb_eq ▸ h2, rfl⟩
      have h_rhs : (if (a = i ∨ a = p) ∧ j = j ∧ (d = i ∨ d = p) ∧ j = j then
          (u a j / β) * A j d * (u d j / β) else 0) = (u a j / β) * A j d * (u d j / β) := by
        simp [ha_or, hd_or]
      rw [h_rhs]
      split_ifs
      simp [freq]
    · have hnot : ¬ ((a = i ∨ a = p) ∧ c = j ∧ (d = i ∨ d = p) ∧ b = j) := by
        rintro ⟨ha_or, rfl, hd_or, rfl⟩
        exact hmem ⟨by rcases ha_or with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl],
          by rcases hd_or with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]⟩
      have hnot_m : ¬ ((c, a) ∈ ({(j, i), (j, p)} : Set (Fin n × Fin n)) ∧
          (b, d) ∈ ({(j, i), (j, p)} : Set (Fin n × Fin n)) ∧ freq a c = freq d b) :=
        fun h ↦ hmem ⟨h.1, h.2.1⟩
      simp only [hnot_m, hnot, ↓reduceIte]
  have hUij : u i j / β = t := by
    simp [u, Matrix.single, hpi, u_ij]
    field_simp [hβne]
  have hUpj : u p j / β = (2 * A i j - t ^ 2 * A j i) / (A j p * t) := by
    simp [u, Matrix.single, hpi.symm, u_pj]
    field_simp [hβne]
  rw [clusterAveragedMatrix_apply]
  simp_rw [hterm]
  by_cases haij : a = i ∧ b = j
  · rw [haij.1, haij.2]
    have hsum : (∑ c : Fin n, ∑ d : Fin n,
        if (i = i ∨ i = p) ∧ c = j ∧ (d = i ∨ d = p) ∧ j = j then
          (u i j / β) * A j d * (u d j / β) else 0) = 2 * A i j := by
      rw [Finset.sum_eq_single j (fun c _ hcj ↦ Finset.sum_eq_zero fun d _ ↦ by
        simp [hcj]) (by simp)]
      have hterm_d : ∀ d : Fin n,
          (if (i = i ∨ i = p) ∧ j = j ∧ (d = i ∨ d = p) ∧ j = j then
            (u i j / β) * A j d * (u d j / β) else 0) =
          if d = i ∨ d = p then t * A j d * (u d j / β) else 0 := fun d ↦ by
        by_cases hdip : d = i ∨ d = p
        · simp [hdip, hUij]
        · simp [hdip]
      rw [Finset.sum_congr rfl fun d _ ↦ hterm_d d]
      rw [← Finset.sum_filter,
        show Finset.univ.filter (fun d : Fin n ↦ d = i ∨ d = p) = {i, p} from by
          ext d; simp [Finset.mem_insert, Finset.mem_singleton],
        Finset.sum_pair hpi.symm, hUij, hUpj]
      field_simp [hajp, ht_ne]; ring
    rw [hsum]
    simp
  · by_cases hapj : a = p ∧ b = j
    · rw [hapj.1, hapj.2]
      have hsum : (∑ c : Fin n, ∑ d : Fin n,
          if (p = i ∨ p = p) ∧ c = j ∧ (d = i ∨ d = p) ∧ j = j then
            (u p j / β) * A j d * (u d j / β) else 0) =
          2 * (2 * A i j ^ 2 / (A j p * t ^ 2) - A j i * A i j / A j p) := by
        rw [Finset.sum_eq_single j (fun c _ hcj ↦ Finset.sum_eq_zero fun d _ ↦ by
          simp [hcj]) (by simp)]
        have hterm_d : ∀ d : Fin n,
            (if (p = i ∨ p = p) ∧ j = j ∧ (d = i ∨ d = p) ∧ j = j then
              (u p j / β) * A j d * (u d j / β) else 0) =
            if d = i ∨ d = p then (u p j / β) * A j d * (u d j / β) else 0 := fun d ↦ by
          by_cases hdip : d = i ∨ d = p <;> simp [hdip]
        rw [Finset.sum_congr rfl fun d _ ↦ hterm_d d]
        rw [← Finset.sum_filter,
          show Finset.univ.filter (fun d : Fin n ↦ d = i ∨ d = p) = {i, p} from by
            ext d; simp [Finset.mem_insert, Finset.mem_singleton],
          Finset.sum_pair hpi.symm, hUij, hUpj]
        field_simp [hajp, ht_ne]; ring
      rw [hsum]
      simp only [hpi, false_and, ↓reduceIte, and_self, C]; ring
    · have hsum0 : (∑ c : Fin n, ∑ d : Fin n,
          if (a = i ∨ a = p) ∧ c = j ∧ (d = i ∨ d = p) ∧ b = j then
            (u a j / β) * A j d * (u d j / β) else 0) = 0 :=
        Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun d _ ↦ by
          split_ifs with h
          · rcases h.1 with rfl | rfl
            · exact False.elim (haij ⟨rfl, h.2.2.2⟩)
            · exact False.elim (hapj ⟨rfl, h.2.2.2⟩)
          · rfl
      simp only [haij, hapj, hsum0, mul_zero, sub_zero, ↓reduceIte]

/-- 2-cycle-enabled single-edge removal cluster design, Situation `(S3)`
(`Coro:removable(i)(c)`). -/
theorem exists_removal_cluster_twoCycle_S3 {A : Matrix (Fin n) (Fin n) ℝ}
    {j p i : Fin n} (hji : (networkDigraph A).Adj j i) (ht : IsTrailThree A j p j i)
    (base : ℕ) (hbase : 0 < base) :
    ∃ (u freq Abar : Matrix (Fin n) (Fin n) ℝ),
      (∀ a b, (b, a) ∈ ({(j, i), (j, p)} : Set (Fin n × Fin n)) →
        (networkDigraph A).Adj b a ∧ A a b ≠ 0) ∧
      (∀ a b, (b, a) ∉ ({(j, i), (j, p)} : Set (Fin n × Fin n)) → u a b = 0) ∧
      (∀ a b, ∃ k : ℕ, base ≤ k ∧ k < base + n * n + 1 ∧ freq a b = (k : ℝ)) ∧
      (∀ e₁ ∈ ({(j, i), (j, p)} : Set (Fin n × Fin n)),
        ∀ e₂ ∈ ({(j, i), (j, p)} : Set (Fin n × Fin n)), e₁.1 ≠ e₂.2) ∧
      (∀ a b, Abar a b ≠ A a b →
        a ∈ edgeVertices ({(j, i), (j, p)} : Set (Fin n × Fin n)) ∧
          b ∈ edgeVertices ({(j, i), (j, p)} : Set (Fin n × Fin n))) ∧
      (∀ a b, Abar a b = clusterAveragedMatrix A u freq {(j, i), (j, p)} a b) ∧
      (∀ x y, (networkDigraph Abar).Adj x y ↔
        (networkDigraph A).Adj x y ∧ (x, y) ∉ ({(j, i)} : Set (Fin n × Fin n))) ∧
      (∀ k, Abar k k = A k k) := by
  classical
  let β : ℝ := base
  have hβne : β ≠ 0 := (Nat.cast_pos.mpr hbase).ne'
  have hpi : p ≠ i := fun h ↦ ht.2.2.2.2.2 (Prod.ext rfl h)
  have hajp : A j p ≠ 0 := ht.2.1.2
  let C : ℝ := A p j + A j i * A i j / A j p
  let D : ℝ := 2 * A i j ^ 2 / |A j p|
  let t : ℝ := Real.sqrt (D / (|C| + 1))
  obtain ⟨ht_pos, hC_ne⟩ := sub_two_mul_sq_div_ne_zero (A i j) (A j p) C hji.2 hajp
  let u_ij : ℝ := β * t
  let u_pj : ℝ := β * ((2 * A i j - t ^ 2 * A j i) / (A j p * t))
  let u : Matrix (Fin n) (Fin n) ℝ := Matrix.single i j u_ij + Matrix.single p j u_pj
  let freq : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ ↦ β
  let Abar : Matrix (Fin n) (Fin n) ℝ := clusterAveragedMatrix A u freq {(j, i), (j, p)}
  have hAbar_eq (a b : Fin n) :
      Abar a b =
        if a = i ∧ b = j then 0
        else if a = p ∧ b = j then C - (2 * A i j ^ 2) / (A j p * t ^ 2)
        else A a b :=
    exists_removal_cluster_twoCycle_S3_formula hajp hpi hβne ht_pos.ne' a b
  have hApj_nz : Abar p j ≠ 0 := by
    rw [hAbar_eq p j]
    simp only [hpi, false_and, ↓reduceIte, and_self]
    dsimp only [t, D]
    exact hC_ne
  obtain ⟨hAs, hUs, hfb, hno2⟩ :=
    pair_driver_cluster_design_props (c₁ := u_ij) (c₂ := u_pj) (base := base)
      hji ht.1 ht.1.1 hji.1
  refine ⟨u, freq, Abar, hAs, hUs, hfb, hno2, ?_, fun _ _ ↦ rfl, ?_, ?_⟩
  · intro a b hab
    rw [hAbar_eq a b] at hab
    by_cases haij : a = i ∧ b = j
    · rw [haij.1, haij.2]; exact ⟨⟨j, Or.inl (Or.inl rfl)⟩, ⟨i, Or.inr (Or.inl rfl)⟩⟩
    · by_cases hapj : a = p ∧ b = j
      · rw [hapj.1, hapj.2]; exact ⟨⟨j, Or.inl (Or.inr rfl)⟩, ⟨p, Or.inr (Or.inr rfl)⟩⟩
      · simp only [haij, hapj, ↓reduceIte] at hab; exact False.elim (hab rfl)
  · intro x y
    by_cases hxy : x = j ∧ y = i
    · rw [hxy.1, hxy.2, networkDigraph_adj, hAbar_eq i j]; simp
    · by_cases hxpy : x = j ∧ y = p
      · rw [hxpy.1, hxpy.2]
        have hne_pair : (j, p) ≠ (j, i) := fun h ↦ hpi (congrArg Prod.snd h)
        simp [networkDigraph_adj, hApj_nz, ht.1.1, ht.1.2, hne_pair]
      · have h1 : ¬ (y = i ∧ x = j) := fun h ↦ hxy ⟨h.2, h.1⟩
        have h2 : ¬ (y = p ∧ x = j) := fun h ↦ hxpy ⟨h.2, h.1⟩
        have h3 : (x, y) ≠ (j, i) := fun h ↦ hxy ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
        rw [networkDigraph_adj, networkDigraph_adj, hAbar_eq y x]
        simp [h1, h2, h3]
  · intro k
    have h1 : ¬ (k = i ∧ k = j) := fun h ↦ hji.1 (h.2.symm.trans h.1)
    have h2 : ¬ (k = p ∧ k = j) := fun h ↦ ht.1.1 (h.2.symm.trans h.1)
    rw [hAbar_eq k k]
    simp [h1, h2]

end SingleEdgeRemoval

end Papers.arxiv_2408_08263
