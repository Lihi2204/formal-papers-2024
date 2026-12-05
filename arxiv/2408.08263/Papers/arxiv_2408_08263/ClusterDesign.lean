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

public import Papers.arxiv_2408_08263.MultipleEdges

/-!
# Cluster Realizability and Sinusoidal Cluster Design (Section VI.A)

Cluster-level perturbation realizability (`IsClusterRealizable`) and explicit sinusoidal control
designs (`clusterAveragedMatrix`, `exists_sinusoidal_design_of_isClusterRealizable`) for
*Vibrational Control of Complex Networks* (`arXiv:2408.08263v2`).

## Main declarations

* `IsClusterRealizable`, `isClusterRealizable_def`, `isClusterRealizable_single_direct`,
  `isClusterRealizable_multi_direct`, `isClusterRealizable_multi_joint`.
* `clusterAveragedMatrix`, `clusterAveragedMatrix_def`, `clusterAveragedMatrix_apply`.
* `exists_sinusoidal_design_of_isClusterRealizable`.

## Source correspondence

- `main.tex:626–652` and `main.tex:968–992` (Section VI.A, Appendix D).
-/

@[expose] public section

open Filter Set Topology
open scoped Matrix

namespace Papers.arxiv_2408_08263

section ClusterDesign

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

/-- A perturbation cluster `(Δ, drv)` is **cluster-realizable** if it is a single-edge
direct/joint modification, a trail-bounded directly modifiable cluster, or a homogeneous
single-2-cycle jointly modifiable cluster supported on existing edges. -/
def IsClusterRealizable (A Δ : Matrix (Fin n) (Fin n) ℝ) (drv : Set (Fin n × Fin n)) : Prop :=
  (∃ j i : Fin n, j ≠ i ∧ Δ i j ≠ 0 ∧ (∀ a b, (a ≠ i ∨ b ≠ j) → Δ a b = 0) ∧
    (((j, i) ∈ unidirectionalEdges A ∧ Real.sign (Δ i j) = unidirectionalMatrix A i j ∧
        drv = {(j, i)}) ∨
      ((j, i) ∈ bidirectionalEdges A ∧ ¬ (networkDigraph A).Adj i j ∧
        ∃ p q : Fin n, IsTrailThree A j p q i ∧ (j, p) ∉ unidirectionalEdges A ∧
          (q, i) ∉ unidirectionalEdges A ∧ drv = {(j, p), (q, i)}))) ∨
  (SignGraphSubset Δ (unidirectionalMatrix A) ∧
    LongestTrailLeOne (networkDigraph Δ).arcSet ∧ drv = (networkDigraph Δ).arcSet) ∨
  ((∀ i, Δ i i = 0) ∧ (networkDigraph Δ).arcSet ⊆ (networkDigraph A).arcSet ∧
    ∃ j₀ i₀ : Fin n, HasTwoCycle A j₀ i₀ ∧ (networkDigraph Δ).Adj j₀ i₀ ∧
      Real.sign (Δ i₀ j₀) = unidirectionalMatrix A i₀ j₀ ∧
      (∀ j i, (networkDigraph Δ).Adj j i → (j, i) ≠ (j₀, i₀) → ¬ HasTwoCycle A j i) ∧
      ((∀ j i, (networkDigraph Δ).Adj j i → i = i₀) ∨
        (∀ j i, (networkDigraph Δ).Adj j i → j = j₀)) ∧
      drv = (networkDigraph Δ).arcSet)

theorem isClusterRealizable_def (A Δ : Matrix (Fin n) (Fin n) ℝ) (drv : Set (Fin n × Fin n)) :
    IsClusterRealizable A Δ drv =
      ((∃ j i : Fin n, j ≠ i ∧ Δ i j ≠ 0 ∧ (∀ a b, (a ≠ i ∨ b ≠ j) → Δ a b = 0) ∧
        (((j, i) ∈ unidirectionalEdges A ∧ Real.sign (Δ i j) = unidirectionalMatrix A i j ∧
            drv = {(j, i)}) ∨
          ((j, i) ∈ bidirectionalEdges A ∧ ¬ (networkDigraph A).Adj i j ∧
            ∃ p q : Fin n, IsTrailThree A j p q i ∧ (j, p) ∉ unidirectionalEdges A ∧
              (q, i) ∉ unidirectionalEdges A ∧ drv = {(j, p), (q, i)}))) ∨
      (SignGraphSubset Δ (unidirectionalMatrix A) ∧
        LongestTrailLeOne (networkDigraph Δ).arcSet ∧ drv = (networkDigraph Δ).arcSet) ∨
      ((∀ i, Δ i i = 0) ∧ (networkDigraph Δ).arcSet ⊆ (networkDigraph A).arcSet ∧
        ∃ j₀ i₀ : Fin n, HasTwoCycle A j₀ i₀ ∧ (networkDigraph Δ).Adj j₀ i₀ ∧
          Real.sign (Δ i₀ j₀) = unidirectionalMatrix A i₀ j₀ ∧
          (∀ j i, (networkDigraph Δ).Adj j i → (j, i) ≠ (j₀, i₀) → ¬ HasTwoCycle A j i) ∧
          ((∀ j i, (networkDigraph Δ).Adj j i → i = i₀) ∨
            (∀ j i, (networkDigraph Δ).Adj j i → j = j₀)) ∧
          drv = (networkDigraph Δ).arcSet)) := rfl

theorem isClusterRealizable_single_direct {A Δ : Matrix (Fin n) (Fin n) ℝ} {j i : Fin n}
    (hne : j ≠ i) (hΔ_nz : Δ i j ≠ 0) (hΔ_other : ∀ a b, (a ≠ i ∨ b ≠ j) → Δ a b = 0)
    (huni : (j, i) ∈ unidirectionalEdges A)
    (hsgn : Real.sign (Δ i j) = unidirectionalMatrix A i j) :
    IsClusterRealizable A Δ {(j, i)} :=
  Or.inl ⟨j, i, hne, hΔ_nz, hΔ_other, Or.inl ⟨huni, hsgn, rfl⟩⟩

theorem isClusterRealizable_multi_direct {A Δ : Matrix (Fin n) (Fin n) ℝ}
    {drv : Set (Fin n × Fin n)}
    (hsub : SignGraphSubset Δ (unidirectionalMatrix A))
    (htrail : LongestTrailLeOne (networkDigraph Δ).arcSet)
    (hdrv : drv = (networkDigraph Δ).arcSet) :
    IsClusterRealizable A Δ drv :=
  Or.inr (Or.inl ⟨hsub, htrail, hdrv⟩)

theorem isClusterRealizable_multi_joint {A Δ : Matrix (Fin n) (Fin n) ℝ}
    {drv : Set (Fin n × Fin n)} {j₀ i₀ : Fin n}
    (hdiag : ∀ i, Δ i i = 0) (hsupp : (networkDigraph Δ).arcSet ⊆ (networkDigraph A).arcSet)
    (h2cyc : HasTwoCycle A j₀ i₀) (hmem0 : (networkDigraph Δ).Adj j₀ i₀)
    (hsgn : Real.sign (Δ i₀ j₀) = unidirectionalMatrix A i₀ j₀)
    (huniq : ∀ j i, (networkDigraph Δ).Adj j i → (j, i) ≠ (j₀, i₀) → ¬ HasTwoCycle A j i)
    (hhom : (∀ j i, (networkDigraph Δ).Adj j i → i = i₀) ∨
      (∀ j i, (networkDigraph Δ).Adj j i → j = j₀))
    (hdrv : drv = (networkDigraph Δ).arcSet) :
    IsClusterRealizable A Δ drv :=
  Or.inr (Or.inr ⟨hdiag, hsupp, j₀, i₀, h2cyc, hmem0, hsgn, huniq, hhom, hdrv⟩)

/-- Explicit averaged matrix induced by cluster driver set `drv` with amplitudes `u` and
frequencies `freq` when `drv` contains no two-step directed path. -/
noncomputable def clusterAveragedMatrix (A u freq : Matrix (Fin n) (Fin n) ℝ)
    (drv : Set (Fin n × Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b ↦ A a b - (1 / 2 : ℝ) * ∑ c : Fin n, ∑ d : Fin n,
    @ite ℝ ((c, a) ∈ drv ∧ (b, d) ∈ drv ∧ freq a c = freq d b)
      (Classical.propDecidable _) ((u a c / freq a c) * A c d * (u d b / freq d b)) 0

theorem clusterAveragedMatrix_def (A u freq : Matrix (Fin n) (Fin n) ℝ)
    (drv : Set (Fin n × Fin n)) :
    clusterAveragedMatrix A u freq drv =
      Matrix.of fun a b ↦ A a b - (1 / 2 : ℝ) * ∑ c : Fin n, ∑ d : Fin n,
        @ite ℝ ((c, a) ∈ drv ∧ (b, d) ∈ drv ∧ freq a c = freq d b)
          (Classical.propDecidable _) ((u a c / freq a c) * A c d * (u d b / freq d b)) 0 := rfl

theorem clusterAveragedMatrix_apply (A u freq : Matrix (Fin n) (Fin n) ℝ)
    (drv : Set (Fin n × Fin n)) (a b : Fin n) :
    clusterAveragedMatrix A u freq drv a b =
      A a b - (1 / 2 : ℝ) * ∑ c : Fin n, ∑ d : Fin n,
        @ite ℝ ((c, a) ∈ drv ∧ (b, d) ∈ drv ∧ freq a c = freq d b)
          (Classical.propDecidable _) ((u a c / freq a c) * A c d * (u d b / freq d b)) 0 := rfl

private lemma exists_sinusoidal_design_single_direct {A Δ : Matrix (Fin n) (Fin n) ℝ}
    {j i : Fin n} (hne : j ≠ i) (hΔ_nz : Δ i j ≠ 0)
    (hΔ_other : ∀ a b, (a ≠ i ∨ b ≠ j) → Δ a b = 0)
    (huni : (j, i) ∈ unidirectionalEdges A)
    (hsgn : Real.sign (Δ i j) = unidirectionalMatrix A i j)
    (base : ℕ) (hbase : 0 < base) :
    ∃ (u freq : Matrix (Fin n) (Fin n) ℝ),
      (∀ a b, (b, a) ∈ ({(j, i)} : Set (Fin n × Fin n)) → (networkDigraph A).Adj b a ∧ A a b ≠ 0) ∧
      (∀ a b, (b, a) ∉ ({(j, i)} : Set (Fin n × Fin n)) → u a b = 0) ∧
      (∀ a b, ∃ k : ℕ, base ≤ k ∧ k < base + n * n + 1 ∧ freq a b = (k : ℝ)) ∧
      (∀ e₁ ∈ ({(j, i)} : Set (Fin n × Fin n)),
        ∀ e₂ ∈ ({(j, i)} : Set (Fin n × Fin n)), e₁.1 ≠ e₂.2) ∧
      (∀ a b, Δ a b ≠ 0 →
        a ∈ edgeVertices ({(j, i)} : Set (Fin n × Fin n)) ∧
          b ∈ edgeVertices ({(j, i)} : Set (Fin n × Fin n))) ∧
      (∀ a b, clusterAveragedMatrix A u freq {(j, i)} a b = A a b + Δ a b) := by
  classical
  have huni_mem := mem_unidirectionalEdges.mp huni
  have hAji_nz : A j i ≠ 0 := huni_mem.2
  have hAij_nz : A i j ≠ 0 := huni_mem.1.2
  have hneg_div : 0 ≤ -2 * Δ i j / A j i := by
    rw [unidirectionalMatrix_apply_eq_sign huni] at hsgn
    have hpos_mul : 0 < Δ i j * (-A j i) :=
      (sign_eq_iff_mul_pos hΔ_nz (neg_ne_zero.mpr hAji_nz)).mp
        (by rw [hsgn, Real.sign_neg])
    rcases lt_or_gt_of_ne hAji_nz with hAneg | hApos
    · exact (div_pos_of_neg_of_neg (by nlinarith) hAneg).le
    · exact (div_pos (by nlinarith) hApos).le
  let β : ℝ := base
  let u0 : ℝ := β * Real.sqrt (-2 * Δ i j / A j i)
  let u : Matrix (Fin n) (Fin n) ℝ := Matrix.single i j u0
  let freq : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ ↦ β
  refine ⟨u, freq, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro a b heq
    rw [Set.mem_singleton_iff] at heq
    have hb : b = j := congrArg Prod.fst heq
    have ha : a = i := congrArg Prod.snd heq
    rw [hb, ha]; exact ⟨huni_mem.1, hAij_nz⟩
  · intro a b hab
    have hne_pair : a ≠ i ∨ b ≠ j := not_and_or.mp fun h ↦ hab (Prod.ext h.2 h.1)
    rcases hne_pair with h | h <;> simp [u, Matrix.single, h.symm]
  · intro _ _
    exact ⟨base, le_rfl, by omega, rfl⟩
  · rintro e₁ he₁ e₂ he₂
    rw [Set.mem_singleton_iff] at he₁ he₂
    rw [he₁, he₂]; exact hne
  · intro a b hab
    have hai : a = i ∧ b = j := by
      by_contra hnot; exact hab (hΔ_other a b (not_and_or.mp hnot))
    rw [hai.1, hai.2]
    exact ⟨⟨j, Or.inl rfl⟩, ⟨i, Or.inr rfl⟩⟩
  · intro a b
    rw [clusterAveragedMatrix_apply]
    have hterm : ∀ c d : Fin n,
        (@ite ℝ ((c, a) ∈ ({(j, i)} : Set (Fin n × Fin n)) ∧
            (b, d) ∈ ({(j, i)} : Set (Fin n × Fin n)) ∧ freq a c = freq d b)
          (Classical.propDecidable _) ((u a c / freq a c) * A c d * (u d b / freq d b)) 0) =
        if (a = i ∧ c = j) ∧ (d = i ∧ b = j) then -2 * Δ i j else 0 := by
      intro c d
      split_ifs with h1 h2 h2
      · have hai : a = i := h2.1.1
        have hcj : c = j := h2.1.2
        have hdi : d = i := h2.2.1
        have hbj : b = j := h2.2.2
        rw [hai, hcj, hdi, hbj]
        have hβne : β ≠ 0 := by dsimp [β]; exact_mod_cast hbase.ne'
        have hur : u i j / freq i j = Real.sqrt (-2 * Δ i j / A j i) := by
          simp only [u, freq, Matrix.single_apply_same, Matrix.of_apply, u0]
          field_simp [hβne]
        rw [hur]
        have hsq : Real.sqrt (-2 * Δ i j / A j i) ^ 2 = -2 * Δ i j / A j i := Real.sq_sqrt hneg_div
        calc Real.sqrt (-2 * Δ i j / A j i) * A j i * Real.sqrt (-2 * Δ i j / A j i)
            = Real.sqrt (-2 * Δ i j / A j i) ^ 2 * A j i := by ring
          _ = (-2 * Δ i j / A j i) * A j i := by rw [hsq]
          _ = -2 * Δ i j := by field_simp [hAji_nz]
      · exfalso
        exact h2 ⟨⟨congrArg Prod.snd h1.1, congrArg Prod.fst h1.1⟩,
          ⟨congrArg Prod.snd h1.2.1, congrArg Prod.fst h1.2.1⟩⟩
      · exfalso
        exact h1 ⟨Prod.ext h2.1.2 h2.1.1, Prod.ext h2.2.2 h2.2.1, rfl⟩
      · rfl
    simp_rw [hterm]
    by_cases hab : a = i ∧ b = j
    · rw [hab.1, hab.2]
      rw [Finset.sum_eq_single j (fun c _ hcj ↦ Finset.sum_eq_zero fun d _ ↦ by simp [hcj])
        (by simp)]
      rw [Finset.sum_eq_single i (fun d _ hdi ↦ by simp [hdi]) (by simp)]
      simp
    · have hsum0 : (∑ c : Fin n, ∑ d : Fin n,
          if (a = i ∧ c = j) ∧ (d = i ∧ b = j) then -2 * Δ i j else 0) = 0 :=
        Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun d _ ↦ by
          split_ifs with h
          · exact False.elim (hab ⟨h.1.1, h.2.2⟩)
          · rfl
      rw [hsum0, mul_zero, sub_zero, hΔ_other a b (not_and_or.mp hab), add_zero]

private lemma exists_sinusoidal_design_single_joint {A Δ : Matrix (Fin n) (Fin n) ℝ}
    {j i p q : Fin n} (hne : j ≠ i) (hΔ_other : ∀ a b, (a ≠ i ∨ b ≠ j) → Δ a b = 0)
    (hnot_opp : ¬ (networkDigraph A).Adj i j) (ht : IsTrailThree A j p q i)
    (hjp_not : (j, p) ∉ unidirectionalEdges A) (hqi_not : (q, i) ∉ unidirectionalEdges A)
    (base : ℕ) (hbase : 0 < base) :
    ∃ (u freq : Matrix (Fin n) (Fin n) ℝ),
      (∀ a b, (b, a) ∈ ({(j, p), (q, i)} : Set (Fin n × Fin n)) →
        (networkDigraph A).Adj b a ∧ A a b ≠ 0) ∧
      (∀ a b, (b, a) ∉ ({(j, p), (q, i)} : Set (Fin n × Fin n)) → u a b = 0) ∧
      (∀ a b, ∃ k : ℕ, base ≤ k ∧ k < base + n * n + 1 ∧ freq a b = (k : ℝ)) ∧
      (∀ e₁ ∈ ({(j, p), (q, i)} : Set (Fin n × Fin n)),
        ∀ e₂ ∈ ({(j, p), (q, i)} : Set (Fin n × Fin n)), e₁.1 ≠ e₂.2) ∧
      (∀ a b, Δ a b ≠ 0 →
        a ∈ edgeVertices ({(j, p), (q, i)} : Set (Fin n × Fin n)) ∧
          b ∈ edgeVertices ({(j, p), (q, i)} : Set (Fin n × Fin n))) ∧
      (∀ a b, clusterAveragedMatrix A u freq {(j, p), (q, i)} a b = A a b + Δ a b) := by
  classical
  have hAji0 : A j i = 0 := by by_contra hnz; exact hnot_opp ⟨hne.symm, hnz⟩
  have hAjp0 : A j p = 0 := by
    by_contra hnz; exact hjp_not (mem_unidirectionalEdges.mpr ⟨ht.1, hnz⟩)
  have hAqi0 : A q i = 0 := by
    by_contra hnz; exact hqi_not (mem_unidirectionalEdges.mpr ⟨ht.2.2.1, hnz⟩)
  let β : ℝ := base
  let u_pj : ℝ := β
  let u_iq : ℝ := β * (-2 * Δ i j / A q p)
  let u : Matrix (Fin n) (Fin n) ℝ := Matrix.single p j u_pj + Matrix.single i q u_iq
  let freq : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ ↦ β
  have hpj_ne_iq : (p, j) ≠ (i, q) := fun heq ↦
    ht.2.2.2.2.2 (Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq))
  refine ⟨u, freq, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hab
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨ht.1, ht.1.2⟩
    · exact ⟨ht.2.2.1, ht.2.2.1.2⟩
  · exact fun _ _ hab ↦ single_add_single_eq_zero_of_notMem_rev hab
  · intro _ _; exact ⟨base, le_rfl, by omega, rfl⟩
  · rintro e₁ (rfl | rfl) e₂ (rfl | rfl)
    · exact ht.1.1
    · exact hne
    · exact ht.2.1.1.symm
    · exact ht.2.2.1.1
  · intro a b hab
    have hai : a = i ∧ b = j := by
      by_contra hnot; exact hab (hΔ_other a b (not_and_or.mp hnot))
    rw [hai.1, hai.2]
    exact ⟨⟨q, Or.inl (Or.inr rfl)⟩, ⟨p, Or.inr (Or.inl rfl)⟩⟩
  · intro a b
    rw [clusterAveragedMatrix_apply]
    have hUpj : u p j = u_pj := by
      have hnot : ¬ (p = i ∧ j = q) := fun h ↦ hpj_ne_iq (Prod.ext h.1 h.2)
      rcases not_and_or.mp hnot with h | h <;> simp [u, Matrix.single, Ne.symm h]
    have hUiq : u i q = u_iq := by
      have hnot : ¬ (i = p ∧ q = j) := fun h ↦ hpj_ne_iq (Prod.ext h.1 h.2).symm
      rcases not_and_or.mp hnot with h | h <;> simp [u, Matrix.single, Ne.symm h]
    have hβne : β ≠ 0 := by dsimp [β]; exact_mod_cast hbase.ne'
    have haqp : A q p ≠ 0 := ht.2.1.2
    have hterm : ∀ c d : Fin n,
        (@ite ℝ ((c, a) ∈ ({(j, p), (q, i)} : Set (Fin n × Fin n)) ∧
            (b, d) ∈ ({(j, p), (q, i)} : Set (Fin n × Fin n)) ∧ freq a c = freq d b)
          (Classical.propDecidable _) ((u a c / freq a c) * A c d * (u d b / freq d b)) 0) =
        if (a = i ∧ c = q) ∧ (d = p ∧ b = j) then -2 * Δ i j else 0 := by
      intro c d
      by_cases hnot : (a = i ∧ c = q) ∧ (d = p ∧ b = j)
      · rcases hnot with ⟨⟨hai, hcq⟩, ⟨hdp, hbj⟩⟩
        rw [hai, hcq, hdp, hbj]
        have hmem : (q, i) ∈ ({(j, p), (q, i)} : Set (Fin n × Fin n)) ∧
            (j, p) ∈ ({(j, p), (q, i)} : Set (Fin n × Fin n)) ∧ freq i q = freq p j :=
          ⟨Or.inr rfl, Or.inl rfl, rfl⟩
        have h_rhs : (if (i = i ∧ q = q) ∧ (p = p ∧ j = j) then -2 * Δ i j else 0) =
            -2 * Δ i j := by simp
        rw [h_rhs]
        split_ifs
        simp only [freq, Matrix.of_apply, hUpj, hUiq, u_pj, u_iq]
        field_simp [hβne, haqp]
      · have h_rhs : (if (a = i ∧ c = q) ∧ (d = p ∧ b = j) then -2 * Δ i j else 0) = 0 := by
          simp [hnot]
        rw [h_rhs]
        split_ifs with hmem
        · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
          rcases hmem.1 with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rcases hmem.2.1 with ⟨r3, r4⟩ | ⟨r3, r4⟩
          · simp [r1, r4, hAjp0]
          · simp [r1, r4, hAji0]
          · exfalso; exact hnot ⟨⟨r2, r1⟩, ⟨r4, r3⟩⟩
          · simp [r1, r4, hAqi0]
        · rfl
    simp_rw [hterm]
    by_cases hab : a = i ∧ b = j
    · rw [hab.1, hab.2]
      rw [Finset.sum_eq_single q (fun c _ hcq ↦ Finset.sum_eq_zero fun d _ ↦ by simp [hcq])
        (by simp)]
      rw [Finset.sum_eq_single p (fun d _ hdp ↦ by simp [hdp]) (by simp)]
      simp
    · have hsum0 : (∑ c : Fin n, ∑ d : Fin n,
          if (a = i ∧ c = q) ∧ (d = p ∧ b = j) then -2 * Δ i j else 0) = 0 :=
        Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun d _ ↦ by
          split_ifs with h
          · exact False.elim (hab ⟨h.1.1, h.2.2⟩)
          · rfl
      rw [hsum0, mul_zero, sub_zero, hΔ_other a b (not_and_or.mp hab), add_zero]

private lemma exists_sinusoidal_design_multi_direct {A Δ : Matrix (Fin n) (Fin n) ℝ}
    (hsub : SignGraphSubset Δ (unidirectionalMatrix A))
    (htrail : LongestTrailLeOne (networkDigraph Δ).arcSet) (base : ℕ) (hbase : 0 < base) :
    ∃ (u freq : Matrix (Fin n) (Fin n) ℝ),
      (∀ a b, (b, a) ∈ (networkDigraph Δ).arcSet → (networkDigraph A).Adj b a ∧ A a b ≠ 0) ∧
      (∀ a b, (b, a) ∉ (networkDigraph Δ).arcSet → u a b = 0) ∧
      (∀ a b, ∃ k : ℕ, base ≤ k ∧ k < base + n * n + 1 ∧ freq a b = (k : ℝ)) ∧
      (∀ e₁ ∈ (networkDigraph Δ).arcSet, ∀ e₂ ∈ (networkDigraph Δ).arcSet, e₁.1 ≠ e₂.2) ∧
      (∀ a b, Δ a b ≠ 0 →
        a ∈ edgeVertices (networkDigraph Δ).arcSet ∧
          b ∈ edgeVertices (networkDigraph Δ).arcSet) ∧
      (∀ a b, clusterAveragedMatrix A u freq (networkDigraph Δ).arcSet a b = A a b + Δ a b) := by
  classical
  have hdiag : ∀ i, Δ i i = 0 := hsub.diag_eq_zero_of_unidirectional
  have hfreq_bnd : ∀ a b : Fin n,
      ∃ k : ℕ, base ≤ k ∧ k < base + n * n + 1 ∧ ((base + a.1 * n + b.1 : ℕ) : ℝ) = (k : ℝ) := by
    intro a b
    have hlt1 : a.1 * n + b.1 < n * n := by
      have ha : a.1 + 1 ≤ n := a.isLt
      have hb : b.1 < n := b.isLt
      calc a.1 * n + b.1 < a.1 * n + n := Nat.add_lt_add_left hb _
        _ = (a.1 + 1) * n := by ring
        _ ≤ n * n := Nat.mul_le_mul_right n ha
    exact ⟨base + a.1 * n + b.1, by omega, by omega, rfl⟩
  have hmem : ∀ a b, (b, a) ∈ (networkDigraph Δ).arcSet ↔ Δ a b ≠ 0 := fun a b ↦
    ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq : b = a ↦ h (by rw [heq, hdiag a]), h⟩⟩
  have huni_edge : ∀ a b, Δ a b ≠ 0 → (b, a) ∈ unidirectionalEdges A := by
    intro a b hab
    have hnz : unidirectionalMatrix A a b ≠ 0 := (hsub a b hab).1
    rw [unidirectionalMatrix_apply] at hnz
    by_cases h1 : (b, a) ∈ directlyIncreasableEdges A
    · exact Or.inl h1
    · by_cases h2 : (b, a) ∈ directlyDecreasableEdges A
      · exact Or.inr h2
      · simp [h1, h2] at hnz
  have hneg_div_nn : ∀ a b, Δ a b ≠ 0 → 0 ≤ -2 * Δ a b / A b a := by
    intro a b hab
    have hs := (hsub a b hab).2
    have huni_mem := mem_unidirectionalEdges.mp (huni_edge a b hab)
    rw [unidirectionalMatrix_apply_eq_sign (huni_edge a b hab)] at hs
    have hAba : A b a ≠ 0 := huni_mem.2
    rcases lt_or_gt_of_ne hAba with hAneg | hApos
    · rw [Real.sign_of_neg hAneg] at hs
      have hpos : 0 < Δ a b := by
        by_contra hle; push Not at hle
        rcases lt_or_eq_of_le hle with hlt | heq
        · rw [Real.sign_of_neg hlt] at hs; simp at hs; norm_num at hs
        · exact hab heq
      exact (div_pos_of_neg_of_neg (by nlinarith) hAneg).le
    · rw [Real.sign_of_pos hApos] at hs
      have hneg : Δ a b < 0 := by
        by_contra hge; push Not at hge
        rcases lt_or_eq_of_le hge with hlt | heq
        · rw [Real.sign_of_pos hlt] at hs; simp [Real.sign_neg] at hs; norm_num at hs
        · exact hab heq.symm
      exact (div_pos (by nlinarith) hApos).le
  let freq : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b ↦ (base + a.1 * n + b.1 : ℕ)
  let u : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b ↦
    if Δ a b ≠ 0 then freq a b * Real.sqrt (-2 * Δ a b / A b a) else 0
  have hfreq_inj : ∀ a₁ b₁ a₂ b₂, freq a₁ b₁ = freq a₂ b₂ → (a₁, b₁) = (a₂, b₂) := by
    intro a₁ b₁ a₂ b₂ heq
    simp only [freq, Matrix.of_apply, Nat.cast_inj] at heq
    have hid : a₁.1 * n + b₁.1 = a₂.1 * n + b₂.1 := by omega
    have ha_eq : a₁.1 = a₂.1 := by
      rcases lt_trichotomy a₁.1 a₂.1 with hlt | he | hgt
      · exfalso; have : (a₁.1 + 1) * n ≤ a₂.1 * n := Nat.mul_le_mul_right n hlt
        nlinarith [b₁.isLt, b₂.isLt]
      · exact he
      · exfalso; have : (a₂.1 + 1) * n ≤ a₁.1 * n := Nat.mul_le_mul_right n hgt
        nlinarith [b₁.isLt, b₂.isLt]
    have hb_eq : b₁.1 = b₂.1 := by nlinarith [ha_eq]
    exact Prod.ext (Fin.ext ha_eq) (Fin.ext hb_eq)
  refine ⟨u, freq, ?_, ?_, hfreq_bnd, ?_, ?_, ?_⟩
  · intro a b hab
    have huni_mem := mem_unidirectionalEdges.mp (huni_edge a b ((hmem a b).mp hab))
    exact ⟨huni_mem.1, huni_mem.1.2⟩
  · intro a b hab; simp [u, (hmem a b).not.mp hab]
  · intro e₁ he₁ e₂ he₂ heq
    exact htrail ⟨e₂.1, e₁.1, e₁.2, heq ▸ he₂, he₁⟩
  · intro a b hab; exact ⟨⟨b, Or.inl ((hmem a b).mpr hab)⟩, ⟨a, Or.inr ((hmem a b).mpr hab)⟩⟩
  · intro a b
    rw [clusterAveragedMatrix_apply]
    have hterm : ∀ c d : Fin n,
        (@ite ℝ ((c, a) ∈ (networkDigraph Δ).arcSet ∧
            (b, d) ∈ (networkDigraph Δ).arcSet ∧ freq a c = freq d b)
          (Classical.propDecidable _) ((u a c / freq a c) * A c d * (u d b / freq d b)) 0) =
        if Δ a b ≠ 0 ∧ c = b ∧ d = a then -2 * Δ a b else 0 := by
      intro c d
      by_cases h2 : Δ a b ≠ 0 ∧ c = b ∧ d = a
      · rcases h2 with ⟨hnz, hcb, hda⟩
        rw [hcb, hda]
        have hcond : (b, a) ∈ (networkDigraph Δ).arcSet ∧
            (b, a) ∈ (networkDigraph Δ).arcSet ∧ freq a b = freq a b :=
          ⟨(hmem a b).mpr hnz, (hmem a b).mpr hnz, rfl⟩
        have h_rhs : (if Δ a b ≠ 0 ∧ b = b ∧ a = a then -2 * Δ a b else 0) = -2 * Δ a b := by
          simp [hnz]
        rw [h_rhs]
        split_ifs
        have hfreq_ne : freq a b ≠ 0 := by
          dsimp [freq]; exact_mod_cast (by omega : base + a.1 * n + b.1 ≠ 0)
        have hu_eq : u a b / freq a b = Real.sqrt (-2 * Δ a b / A b a) := by
          simp only [u, Matrix.of_apply, hnz, ne_eq, not_false_eq_true, ↓reduceIte]
          field_simp [hfreq_ne]
        have hAba : A b a ≠ 0 := (mem_unidirectionalEdges.mp (huni_edge a b hnz)).2
        rw [hu_eq]
        have hsq : Real.sqrt (-2 * Δ a b / A b a) ^ 2 = -2 * Δ a b / A b a :=
          Real.sq_sqrt (hneg_div_nn a b hnz)
        calc Real.sqrt (-2 * Δ a b / A b a) * A b a * Real.sqrt (-2 * Δ a b / A b a)
            = Real.sqrt (-2 * Δ a b / A b a) ^ 2 * A b a := by ring
          _ = (-2 * Δ a b / A b a) * A b a := by rw [hsq]
          _ = -2 * Δ a b := by field_simp [hAba]
      · have h_rhs : (if Δ a b ≠ 0 ∧ c = b ∧ d = a then -2 * Δ a b else 0) = 0 := by
          simp [h2]
        rw [h_rhs]
        split_ifs with hcond
        · exfalso
          have heq := hfreq_inj a c d b hcond.2.2
          have had : a = d := congrArg Prod.fst heq
          have hcb : c = b := congrArg Prod.snd heq
          exact h2 ⟨(hmem a b).mp (hcb ▸ had ▸ hcond.1), hcb, had.symm⟩
        · rfl
    simp_rw [hterm]
    by_cases hnz : Δ a b ≠ 0
    · rw [Finset.sum_eq_single b (fun c _ hcb ↦ Finset.sum_eq_zero fun d _ ↦ by simp [hcb])
        (by simp)]
      rw [Finset.sum_eq_single a (fun d _ hda ↦ by simp [hda]) (by simp)]
      simp [hnz]
    · have h0 : Δ a b = 0 := not_not.mp hnz
      have hsum0 : (∑ c : Fin n, ∑ d : Fin n,
          if Δ a b ≠ 0 ∧ c = b ∧ d = a then -2 * Δ a b else 0) = 0 :=
        Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun d _ ↦ by simp [hnz]
      rw [hsum0, mul_zero, sub_zero, h0, add_zero]

private lemma multi_joint_ratio_facts {A Δ : Matrix (Fin n) (Fin n) ℝ} {j₀ i₀ : Fin n}
    (h2cyc : HasTwoCycle A j₀ i₀) (hmem0 : (networkDigraph Δ).Adj j₀ i₀)
    (hsgn : Real.sign (Δ i₀ j₀) = unidirectionalMatrix A i₀ j₀) :
    0 < -2 * Δ i₀ j₀ / A j₀ i₀ ∧ 0 < -2 * A j₀ i₀ / Δ i₀ j₀ ∧
      Real.sqrt (-2 * Δ i₀ j₀ / A j₀ i₀) * Real.sqrt (-2 * A j₀ i₀ / Δ i₀ j₀) = 2 := by
  have hA_j₀i₀ : A j₀ i₀ ≠ 0 := h2cyc.2.2
  have hΔ_i₀j₀ : Δ i₀ j₀ ≠ 0 := hmem0.2
  have huni0 : (j₀, i₀) ∈ unidirectionalEdges A := mem_unidirectionalEdges.mpr ⟨h2cyc.1, hA_j₀i₀⟩
  have hneg_ratio : 0 < -2 * Δ i₀ j₀ / A j₀ i₀ := by
    have hs := hsgn
    rw [unidirectionalMatrix_apply_eq_sign huni0] at hs
    have hpos_mul : 0 < Δ i₀ j₀ * (-A j₀ i₀) :=
      (sign_eq_iff_mul_pos hΔ_i₀j₀ (neg_ne_zero.mpr hA_j₀i₀)).mp
        (by rw [hs, Real.sign_neg])
    rcases lt_or_gt_of_ne hA_j₀i₀ with hAneg | hApos
    · exact div_pos_of_neg_of_neg (by nlinarith) hAneg
    · exact div_pos (by nlinarith) hApos
  have hneg_inv_ratio : 0 < -2 * A j₀ i₀ / Δ i₀ j₀ := by
    have hs := hsgn
    rw [unidirectionalMatrix_apply_eq_sign huni0] at hs
    have hpos_mul : 0 < (-A j₀ i₀) * Δ i₀ j₀ :=
      (sign_eq_iff_mul_pos (neg_ne_zero.mpr hA_j₀i₀) hΔ_i₀j₀).mp
        (by rw [hs, Real.sign_neg])
    rcases lt_or_gt_of_ne hΔ_i₀j₀ with hΔneg | hΔpos
    · exact div_pos_of_neg_of_neg (by nlinarith) hΔneg
    · exact div_pos (by nlinarith) hΔpos
  have hprod_sqrt :
      Real.sqrt (-2 * Δ i₀ j₀ / A j₀ i₀) * Real.sqrt (-2 * A j₀ i₀ / Δ i₀ j₀) = 2 := by
    rw [← Real.sqrt_mul hneg_ratio.le]
    have hmul : (-2 * Δ i₀ j₀ / A j₀ i₀) * (-2 * A j₀ i₀ / Δ i₀ j₀) = 4 := by
      field_simp [hA_j₀i₀, hΔ_i₀j₀]; ring
    rw [hmul, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact ⟨hneg_ratio, hneg_inv_ratio, hprod_sqrt⟩

private lemma exists_sinusoidal_design_multi_joint_in {A Δ : Matrix (Fin n) (Fin n) ℝ}
    {j₀ i₀ : Fin n} (hdiag : ∀ i, Δ i i = 0)
    (hsupp : (networkDigraph Δ).arcSet ⊆ (networkDigraph A).arcSet)
    (h2cyc : HasTwoCycle A j₀ i₀) (hmem0 : (networkDigraph Δ).Adj j₀ i₀)
    (hsgn : Real.sign (Δ i₀ j₀) = unidirectionalMatrix A i₀ j₀)
    (huniq : ∀ j i, (networkDigraph Δ).Adj j i → (j, i) ≠ (j₀, i₀) → ¬ HasTwoCycle A j i)
    (h_in : ∀ j i, (networkDigraph Δ).Adj j i → i = i₀) (base : ℕ) (hbase : 0 < base) :
    ∃ (u freq : Matrix (Fin n) (Fin n) ℝ),
      (∀ a b, (b, a) ∈ (networkDigraph Δ).arcSet → (networkDigraph A).Adj b a ∧ A a b ≠ 0) ∧
      (∀ a b, (b, a) ∉ (networkDigraph Δ).arcSet → u a b = 0) ∧
      (∀ a b, ∃ k : ℕ, base ≤ k ∧ k < base + n * n + 1 ∧ freq a b = (k : ℝ)) ∧
      (∀ e₁ ∈ (networkDigraph Δ).arcSet, ∀ e₂ ∈ (networkDigraph Δ).arcSet, e₁.1 ≠ e₂.2) ∧
      (∀ a b, Δ a b ≠ 0 →
        a ∈ edgeVertices (networkDigraph Δ).arcSet ∧
          b ∈ edgeVertices (networkDigraph Δ).arcSet) ∧
      (∀ a b, clusterAveragedMatrix A u freq (networkDigraph Δ).arcSet a b = A a b + Δ a b) := by
  classical
  have hmem : ∀ a b, (b, a) ∈ (networkDigraph Δ).arcSet ↔ Δ a b ≠ 0 := fun a b ↦
    ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq : b = a ↦ h (by rw [heq, hdiag a]), h⟩⟩
  have hA_j₀i₀ : A j₀ i₀ ≠ 0 := h2cyc.2.2
  have hΔ_i₀j₀ : Δ i₀ j₀ ≠ 0 := hmem0.2
  obtain ⟨hneg_ratio, _, hprod_sqrt⟩ := multi_joint_ratio_facts h2cyc hmem0 hsgn
  let β : ℝ := base
  let freq : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ ↦ β
  let u : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b ↦
    if (a, b) = (i₀, j₀) then β * Real.sqrt (-2 * Δ i₀ j₀ / A j₀ i₀)
    else if Δ a b ≠ 0 then β * (-(Δ a b / A j₀ i₀) * Real.sqrt (-2 * A j₀ i₀ / Δ i₀ j₀))
    else 0
  have hβne : β ≠ 0 := by dsimp [β]; exact_mod_cast hbase.ne'
  refine ⟨u, freq, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab; have hA := hsupp hab; exact ⟨hA, hA.2⟩
  · intro a b hab
    have hΔ0 : Δ a b = 0 := not_not.mp ((hmem a b).not.mp hab)
    have hne : (a, b) ≠ (i₀, j₀) := fun heq ↦ by
      rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩
      exact hΔ_i₀j₀ hΔ0
    simp only [u, Matrix.of_apply, hne, ↓reduceIte, hΔ0, ne_eq, not_true_eq_false]
  · intro _ _; exact ⟨base, le_rfl, by omega, rfl⟩
  · intro e₁ he₁ e₂ he₂ heq
    exact he₁.1 (by rw [h_in e₁.1 e₁.2 he₁, ← h_in e₂.1 e₂.2 he₂, heq])
  · intro a b hab; exact ⟨⟨b, Or.inl ((hmem a b).mpr hab)⟩, ⟨a, Or.inr ((hmem a b).mpr hab)⟩⟩
  · intro a b
    rw [clusterAveragedMatrix_apply]
    by_cases hab : (b, a) ∈ (networkDigraph Δ).arcSet
    · have ha_eq : a = i₀ := h_in b a hab
      rw [ha_eq] at hab ⊢
      have hAc0 : ∀ c, (c, i₀) ∈ (networkDigraph Δ).arcSet → c ≠ j₀ → A c i₀ = 0 := by
        intro c hc hcj
        by_contra hnz
        exact huniq c i₀ hc (fun heq ↦ hcj (congrArg Prod.fst heq))
          ⟨hsupp hc, ⟨hc.1.symm, hnz⟩⟩
      have hterm : ∀ c d : Fin n,
          (@ite ℝ ((c, i₀) ∈ (networkDigraph Δ).arcSet ∧
              (b, d) ∈ (networkDigraph Δ).arcSet ∧ freq i₀ c = freq d b)
            (Classical.propDecidable _) ((u i₀ c / freq i₀ c) * A c d * (u d b / freq d b)) 0) =
          if c = j₀ ∧ d = i₀ then -2 * Δ i₀ b else 0 := by
        intro c d
        by_cases hcond : (c, i₀) ∈ (networkDigraph Δ).arcSet ∧
            (b, d) ∈ (networkDigraph Δ).arcSet
        · have hd_eq : d = i₀ := h_in b d hcond.2
          rw [hd_eq] at hcond ⊢
          by_cases hcj : c = j₀
          · rw [hcj] at hcond ⊢
            simp only [hcond.1, hcond.2, and_self, ↓reduceIte, freq, Matrix.of_apply]
            have hu0 : u i₀ j₀ / β = Real.sqrt (-2 * Δ i₀ j₀ / A j₀ i₀) := by
              simp only [u, Matrix.of_apply, ↓reduceIte]
              field_simp [hβne]
            by_cases hbj : b = j₀
            · rw [hbj, hu0]
              have hsq : Real.sqrt (-2 * Δ i₀ j₀ / A j₀ i₀) ^ 2 = -2 * Δ i₀ j₀ / A j₀ i₀ :=
                Real.sq_sqrt hneg_ratio.le
              calc Real.sqrt (-2 * Δ i₀ j₀ / A j₀ i₀) * A j₀ i₀ *
                    Real.sqrt (-2 * Δ i₀ j₀ / A j₀ i₀)
                  = Real.sqrt (-2 * Δ i₀ j₀ / A j₀ i₀) ^ 2 * A j₀ i₀ := by ring
                _ = (-2 * Δ i₀ j₀ / A j₀ i₀) * A j₀ i₀ := by rw [hsq]
                _ = -2 * Δ i₀ j₀ := by field_simp [hA_j₀i₀]
            · have hne_pair : (i₀, b) ≠ (i₀, j₀) := fun heq ↦ hbj (congrArg Prod.snd heq)
              have hu_b : u i₀ b / β =
                  -(Δ i₀ b / A j₀ i₀) * Real.sqrt (-2 * A j₀ i₀ / Δ i₀ j₀) := by
                simp only [u, Matrix.of_apply, hne_pair, hab.2, ne_eq, not_false_eq_true,
                  ↓reduceIte]
                field_simp [hβne]
              rw [hu0, hu_b]
              calc Real.sqrt (-2 * Δ i₀ j₀ / A j₀ i₀) * A j₀ i₀ *
                    (-(Δ i₀ b / A j₀ i₀) * Real.sqrt (-2 * A j₀ i₀ / Δ i₀ j₀))
                  = -(Δ i₀ b / A j₀ i₀) * A j₀ i₀ *
                      (Real.sqrt (-2 * Δ i₀ j₀ / A j₀ i₀) *
                        Real.sqrt (-2 * A j₀ i₀ / Δ i₀ j₀)) := by ring
                _ = -(Δ i₀ b / A j₀ i₀) * A j₀ i₀ * 2 := by rw [hprod_sqrt]
                _ = -2 * Δ i₀ b := by field_simp [hA_j₀i₀]
          · have hA0 := hAc0 c hcond.1 hcj
            simp only [hA0, mul_zero, zero_mul, ite_self, hcj, false_and, ↓reduceIte]
        · have hnot : ¬ (c = j₀ ∧ d = i₀) := by
            rintro ⟨rfl, rfl⟩; exact hcond ⟨hmem0, hab⟩
          have hnot1 : ¬ ((c, i₀) ∈ (networkDigraph Δ).arcSet ∧
              (b, d) ∈ (networkDigraph Δ).arcSet ∧ freq i₀ c = freq d b) :=
            fun h ↦ hcond ⟨h.1, h.2.1⟩
          simp only [hnot1, hnot, ↓reduceIte]
      simp_rw [hterm]
      rw [Finset.sum_eq_single j₀ (fun c _ hcj ↦ Finset.sum_eq_zero fun d _ ↦ by simp [hcj])
        (by simp)]
      rw [Finset.sum_eq_single i₀ (fun d _ hdi ↦ by simp [hdi]) (by simp)]
      simp
    · have hΔ0 : Δ a b = 0 := not_not.mp ((hmem a b).not.mp hab)
      have hsum0 : (∑ c : Fin n, ∑ d : Fin n,
          @ite ℝ ((c, a) ∈ (networkDigraph Δ).arcSet ∧
              (b, d) ∈ (networkDigraph Δ).arcSet ∧ freq a c = freq d b)
            (Classical.propDecidable _) ((u a c / freq a c) * A c d * (u d b / freq d b)) 0) = 0 :=
        Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun d _ ↦ by
          split_ifs with h
          · exfalso; exact hab (by rw [h_in c a h.1, ← h_in b d h.2.1]; exact h.2.1)
          · rfl
      rw [hsum0, mul_zero, sub_zero, hΔ0, add_zero]

private lemma exists_sinusoidal_design_multi_joint_out {A Δ : Matrix (Fin n) (Fin n) ℝ}
    {j₀ i₀ : Fin n} (hdiag : ∀ i, Δ i i = 0)
    (hsupp : (networkDigraph Δ).arcSet ⊆ (networkDigraph A).arcSet)
    (h2cyc : HasTwoCycle A j₀ i₀) (hmem0 : (networkDigraph Δ).Adj j₀ i₀)
    (hsgn : Real.sign (Δ i₀ j₀) = unidirectionalMatrix A i₀ j₀)
    (huniq : ∀ j i, (networkDigraph Δ).Adj j i → (j, i) ≠ (j₀, i₀) → ¬ HasTwoCycle A j i)
    (h_out : ∀ j i, (networkDigraph Δ).Adj j i → j = j₀) (base : ℕ) (hbase : 0 < base) :
    ∃ (u freq : Matrix (Fin n) (Fin n) ℝ),
      (∀ a b, (b, a) ∈ (networkDigraph Δ).arcSet → (networkDigraph A).Adj b a ∧ A a b ≠ 0) ∧
      (∀ a b, (b, a) ∉ (networkDigraph Δ).arcSet → u a b = 0) ∧
      (∀ a b, ∃ k : ℕ, base ≤ k ∧ k < base + n * n + 1 ∧ freq a b = (k : ℝ)) ∧
      (∀ e₁ ∈ (networkDigraph Δ).arcSet, ∀ e₂ ∈ (networkDigraph Δ).arcSet, e₁.1 ≠ e₂.2) ∧
      (∀ a b, Δ a b ≠ 0 →
        a ∈ edgeVertices (networkDigraph Δ).arcSet ∧
          b ∈ edgeVertices (networkDigraph Δ).arcSet) ∧
      (∀ a b, clusterAveragedMatrix A u freq (networkDigraph Δ).arcSet a b = A a b + Δ a b) := by
  classical
  have hmem : ∀ a b, (b, a) ∈ (networkDigraph Δ).arcSet ↔ Δ a b ≠ 0 := fun a b ↦
    ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq : b = a ↦ h (by rw [heq, hdiag a]), h⟩⟩
  have hA_j₀i₀ : A j₀ i₀ ≠ 0 := h2cyc.2.2
  have hΔ_i₀j₀ : Δ i₀ j₀ ≠ 0 := hmem0.2
  obtain ⟨hneg_ratio, _, hprod_sqrt⟩ := multi_joint_ratio_facts h2cyc hmem0 hsgn
  let β : ℝ := base
  let freq : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ ↦ β
  let u : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b ↦
    if (a, b) = (i₀, j₀) then β * Real.sqrt (-2 * Δ i₀ j₀ / A j₀ i₀)
    else if Δ a b ≠ 0 then β * (-(Δ a b / A j₀ i₀) * Real.sqrt (-2 * A j₀ i₀ / Δ i₀ j₀))
    else 0
  have hβne : β ≠ 0 := by dsimp [β]; exact_mod_cast hbase.ne'
  refine ⟨u, freq, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab; have hA := hsupp hab; exact ⟨hA, hA.2⟩
  · intro a b hab
    have hΔ0 : Δ a b = 0 := not_not.mp ((hmem a b).not.mp hab)
    have hne : (a, b) ≠ (i₀, j₀) := fun heq ↦ by
      rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩
      exact hΔ_i₀j₀ hΔ0
    simp only [u, Matrix.of_apply, hne, ↓reduceIte, hΔ0, ne_eq, not_true_eq_false]
  · intro _ _; exact ⟨base, le_rfl, by omega, rfl⟩
  · intro e₁ he₁ e₂ he₂ heq
    exact he₂.1 (by rw [h_out e₂.1 e₂.2 he₂, ← h_out e₁.1 e₁.2 he₁, heq])
  · intro a b hab; exact ⟨⟨b, Or.inl ((hmem a b).mpr hab)⟩, ⟨a, Or.inr ((hmem a b).mpr hab)⟩⟩
  · intro a b
    rw [clusterAveragedMatrix_apply]
    by_cases hab : (b, a) ∈ (networkDigraph Δ).arcSet
    · have hb_eq : b = j₀ := h_out b a hab
      rw [hb_eq] at hab ⊢
      have hAd0 : ∀ d, (j₀, d) ∈ (networkDigraph Δ).arcSet → d ≠ i₀ → A j₀ d = 0 := by
        intro d hd hdi
        by_contra hnz
        exact huniq j₀ d hd (fun heq ↦ hdi (congrArg Prod.snd heq))
          ⟨hsupp hd, ⟨hd.1.symm, hnz⟩⟩
      have hterm : ∀ c d : Fin n,
          (@ite ℝ ((c, a) ∈ (networkDigraph Δ).arcSet ∧
              (j₀, d) ∈ (networkDigraph Δ).arcSet ∧ freq a c = freq d j₀)
            (Classical.propDecidable _) ((u a c / freq a c) * A c d * (u d j₀ / freq d j₀)) 0) =
          if c = j₀ ∧ d = i₀ then -2 * Δ a j₀ else 0 := by
        intro c d
        by_cases hcond : (c, a) ∈ (networkDigraph Δ).arcSet ∧
            (j₀, d) ∈ (networkDigraph Δ).arcSet
        · have hc_eq : c = j₀ := h_out c a hcond.1
          rw [hc_eq] at hcond ⊢
          by_cases hdi : d = i₀
          · rw [hdi] at hcond ⊢
            simp only [hcond.1, hcond.2, and_self, ↓reduceIte, freq, Matrix.of_apply]
            have hu0 : u i₀ j₀ / β = Real.sqrt (-2 * Δ i₀ j₀ / A j₀ i₀) := by
              simp only [u, Matrix.of_apply, ↓reduceIte]
              field_simp [hβne]
            by_cases hai : a = i₀
            · rw [hai, hu0]
              have hsq : Real.sqrt (-2 * Δ i₀ j₀ / A j₀ i₀) ^ 2 = -2 * Δ i₀ j₀ / A j₀ i₀ :=
                Real.sq_sqrt hneg_ratio.le
              calc Real.sqrt (-2 * Δ i₀ j₀ / A j₀ i₀) * A j₀ i₀ *
                    Real.sqrt (-2 * Δ i₀ j₀ / A j₀ i₀)
                  = Real.sqrt (-2 * Δ i₀ j₀ / A j₀ i₀) ^ 2 * A j₀ i₀ := by ring
                _ = (-2 * Δ i₀ j₀ / A j₀ i₀) * A j₀ i₀ := by rw [hsq]
                _ = -2 * Δ i₀ j₀ := by field_simp [hA_j₀i₀]
            · have hne_pair : (a, j₀) ≠ (i₀, j₀) := fun heq ↦ hai (congrArg Prod.fst heq)
              have hu_a : u a j₀ / β =
                  -(Δ a j₀ / A j₀ i₀) * Real.sqrt (-2 * A j₀ i₀ / Δ i₀ j₀) := by
                simp only [u, Matrix.of_apply, hne_pair, hab.2, ne_eq, not_false_eq_true,
                  ↓reduceIte]
                field_simp [hβne]
              rw [hu_a, hu0]
              calc (-(Δ a j₀ / A j₀ i₀) * Real.sqrt (-2 * A j₀ i₀ / Δ i₀ j₀)) * A j₀ i₀ *
                    Real.sqrt (-2 * Δ i₀ j₀ / A j₀ i₀)
                  = -(Δ a j₀ / A j₀ i₀) * A j₀ i₀ *
                      (Real.sqrt (-2 * Δ i₀ j₀ / A j₀ i₀) *
                        Real.sqrt (-2 * A j₀ i₀ / Δ i₀ j₀)) := by ring
                _ = -(Δ a j₀ / A j₀ i₀) * A j₀ i₀ * 2 := by rw [hprod_sqrt]
                _ = -2 * Δ a j₀ := by field_simp [hA_j₀i₀]
          · have hA0 := hAd0 d hcond.2 hdi
            simp only [hA0, mul_zero, zero_mul, ite_self, hdi, and_false, ↓reduceIte]
        · have hnot : ¬ (c = j₀ ∧ d = i₀) := by
            rintro ⟨rfl, rfl⟩; exact hcond ⟨hab, hmem0⟩
          have hnot1 : ¬ ((c, a) ∈ (networkDigraph Δ).arcSet ∧
              (j₀, d) ∈ (networkDigraph Δ).arcSet ∧ freq a c = freq d j₀) :=
            fun h ↦ hcond ⟨h.1, h.2.1⟩
          simp only [hnot1, hnot, ↓reduceIte]
      simp_rw [hterm]
      rw [Finset.sum_eq_single j₀ (fun c _ hcj ↦ Finset.sum_eq_zero fun d _ ↦ by simp [hcj])
        (by simp)]
      rw [Finset.sum_eq_single i₀ (fun d _ hdi ↦ by simp [hdi]) (by simp)]
      simp
    · have hΔ0 : Δ a b = 0 := not_not.mp ((hmem a b).not.mp hab)
      have hsum0 : (∑ c : Fin n, ∑ d : Fin n,
          @ite ℝ ((c, a) ∈ (networkDigraph Δ).arcSet ∧
              (b, d) ∈ (networkDigraph Δ).arcSet ∧ freq a c = freq d b)
            (Classical.propDecidable _) ((u a c / freq a c) * A c d * (u d b / freq d b)) 0) = 0 :=
        Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun d _ ↦ by
          split_ifs with h
          · exfalso; exact hab (by rw [h_out b d h.2.1, ← h_out c a h.1]; exact h.1)
          · rfl
      rw [hsum0, mul_zero, sub_zero, hΔ0, add_zero]

/-- Any cluster-realizable perturbation `(Δ, drv)` admits an explicit sinusoidal design `(u, freq)`
supported on `drv` with integer frequencies in `[base, base + n^2 + 1)` and no two-step driver
chain, realizing `clusterAveragedMatrix A u freq drv = A + Δ`. -/
theorem exists_sinusoidal_design_of_isClusterRealizable {A Δ : Matrix (Fin n) (Fin n) ℝ}
    {drv : Set (Fin n × Fin n)} (hc : IsClusterRealizable A Δ drv)
    (base : ℕ) (hbase : 0 < base) :
    ∃ (u freq : Matrix (Fin n) (Fin n) ℝ),
      (∀ a b, (b, a) ∈ drv → (networkDigraph A).Adj b a ∧ A a b ≠ 0) ∧
      (∀ a b, (b, a) ∉ drv → u a b = 0) ∧
      (∀ a b, ∃ k : ℕ, base ≤ k ∧ k < base + n * n + 1 ∧ freq a b = (k : ℝ)) ∧
      (∀ e₁ ∈ drv, ∀ e₂ ∈ drv, e₁.1 ≠ e₂.2) ∧
      (∀ a b, Δ a b ≠ 0 → a ∈ edgeVertices drv ∧ b ∈ edgeVertices drv) ∧
      (∀ a b, clusterAveragedMatrix A u freq drv a b = A a b + Δ a b) := by
  rcases hc with ⟨j, i, hne, hΔ_nz, hΔ_other, ⟨huni, hsgn, rfl⟩ |
        ⟨_, hnot_opp, p, q, ht, hjp_not, hqi_not, rfl⟩⟩ |
      ⟨hsub, htrail, rfl⟩ |
      ⟨hdiag, hsupp, j₀, i₀, h2cyc, hmem0, hsgn, huniq, h_in | h_out, rfl⟩
  · exact exists_sinusoidal_design_single_direct hne hΔ_nz hΔ_other huni hsgn base hbase
  · exact exists_sinusoidal_design_single_joint hne hΔ_other hnot_opp ht hjp_not hqi_not base hbase
  · exact exists_sinusoidal_design_multi_direct hsub htrail base hbase
  · exact exists_sinusoidal_design_multi_joint_in hdiag hsupp h2cyc hmem0 hsgn huniq h_in base hbase
  · exact exists_sinusoidal_design_multi_joint_out hdiag hsupp h2cyc hmem0 hsgn huniq
      h_out base hbase

end ClusterDesign

end Papers.arxiv_2408_08263
