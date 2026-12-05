module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Wu, "Solution to an open problem on
   Laplacian ratio", arXiv:2402.15669, https://arxiv.org/abs/2402.15669. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15669.DeletionAndMatchings
public import Papers.arxiv_2402_15669.TreePositivity

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Matching Sum Expansion of Tree Laplacian Ratios and Broom Graph Closed Form

Formalizes Lemma 2.6 (Brualdi–Goldwasser's expansion `π(T) = ∑_{k=0}^{⌊n/2⌋} π_k(T)` for trees)
and Lemma 2.11 (the recurrence and closed form of `per Q_k`, `per L(B(n, k))`, and `π(B(n, k))`)
from T. Wu, X. Dong, H.-J. Lai, and X. Zeng, *Solution to an open problem on Laplacian ratio*
(`arXiv:2402.15669v1`, CC BY 4.0).

## Main declarations

* `IsTree.laplacianRatio_eq_sum_laplacianRatioK`: Lemma 2.6 (`π(T) = ∑_{k ≤ ⌊n/2⌋} π_k(T)`).
* `permanent_qMatrix_zero`, `permanent_qMatrix_one`, `permanent_qMatrix_succ_succ`,
  `permanent_qMatrix_real`: recurrence and Binet-type formula for `per Q_k` (Lemma 2.11).
* `permanent_lapMatrix_broomGraph`, `laplacianRatio_broomGraph`: exact permanent and Laplacian
  ratio of the broom graph `B(n, k)` (Lemma 2.11).
* `broomGraph_succ_iso_pathGraph`, `laplacianRatio_pathGraph`, `laplacianRatio_starGraph`:
  exact Laplacian ratios of paths and stars.

## Source correspondence

* Section 2 (`lines 275-280`): `IsTree.laplacianRatio_eq_sum_laplacianRatioK` (Lemma 2.6).
* Section 2 (`lines 670-675`): `permanent_qMatrix_*`, `permanent_lapMatrix_broomGraph`,
  `laplacianRatio_broomGraph` (Lemma 2.11).

## Formalization Notes

* Lemma 2.11 (`line 671`) defines `Q_k` from `L(P_{n+1})` rather than `L(P_{k+1})`; formalized
  using `qMatrix R k = ((pathGraph (k + 1)).lapMatrix R).submatrix Fin.succ Fin.succ`.
-/

@[expose] public section

namespace Papers.arxiv_2402_15669

open SimpleGraph Matrix Finset Equiv

/-! ### 1. Matching Sum Expansion of Tree Laplacian Ratios (Lemma 2.6) -/

section TreeMatchingSum

variable {V : Type*} [Fintype V]

/-- For any matching `μ` of a finite graph `G`, `2 * μ.card ≤ Fintype.card V` and
`degreeProd G` equals `matchingDegreeProd G μ` times the product of uncovered degrees. -/
private lemma degreeProd_eq_matchingDegreeProd_mul {G : SimpleGraph V} [DecidableRel G.Adj]
    {μ : Finset (Sym2 V)} [DecidablePred (· ∉ ⋃ e ∈ μ, (e : Set V))]
    (hμ : G.IsMatchingSet (μ : Set (Sym2 V))) :
    2 * μ.card ≤ Fintype.card V ∧
      degreeProd G = matchingDegreeProd G μ *
        ∏ x : {x : V // x ∉ ⋃ e ∈ μ, (e : Set V)}, G.degree x.1 := by
  classical
  let cov : Finset V := Finset.univ.filter fun x : V ↦ x ∈ ⋃ e ∈ μ, (e : Set V)
  have hadj_out : ∀ e : μ, G.Adj e.1.out.1 e.1.out.2 := by
    intro e
    have heG : e.1 ∈ G.edgeSet := hμ.1 (Finset.mem_coe.mpr e.2)
    have hq : s(e.1.out.1, e.1.out.2) = e.1 := Quot.out_eq e.1
    rwa [← hq, SimpleGraph.mem_edgeSet] at heG
  have hmem_left : ∀ e : Sym2 V, (Quot.out e).1 ∈ (e : Set V) := fun e ↦ by
    have hq : s((Quot.out e).1, (Quot.out e).2) = e := Quot.out_eq e
    have h1 : (Quot.out e).1 ∈ s((Quot.out e).1, (Quot.out e).2) := Sym2.mem_mk_left _ _
    rwa [hq] at h1
  have hmem_right : ∀ e : Sym2 V, (Quot.out e).2 ∈ (e : Set V) := fun e ↦ by
    have hq : s((Quot.out e).1, (Quot.out e).2) = e := Quot.out_eq e
    have h1 : (Quot.out e).2 ∈ s((Quot.out e).1, (Quot.out e).2) := Sym2.mem_mk_right _ _
    rwa [hq] at h1
  let f : (e : μ) × Fin 2 → cov := fun p ↦
    if p.2 = 0 then
      ⟨p.1.1.out.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Set.mem_iUnion₂.mpr ⟨p.1.1, p.1.2, hmem_left p.1.1⟩⟩⟩
    else
      ⟨p.1.1.out.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Set.mem_iUnion₂.mpr ⟨p.1.1, p.1.2, hmem_right p.1.1⟩⟩⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨e₁, i₁⟩ ⟨e₂, i₂⟩ heq
    have hmem₁ : (f ⟨e₁, i₁⟩).1 ∈ (e₁.1 : Set V) := by
      fin_cases i₁ <;> dsimp [f]
      · exact hmem_left e₁.1
      · exact hmem_right e₁.1
    have hmem₂ : (f ⟨e₂, i₂⟩).1 ∈ (e₂.1 : Set V) := by
      fin_cases i₂ <;> dsimp [f]
      · exact hmem_left e₂.1
      · exact hmem_right e₂.1
    have he_eq : e₁ = e₂ := by
      by_contra hne
      have hne' : (e₁ : Sym2 V) ≠ (e₂ : Sym2 V) := fun h ↦ hne (Subtype.ext h)
      exact Set.disjoint_left.mp (hμ.2 e₁.2 e₂.2 hne') hmem₁ ((congrArg Subtype.val heq) ▸ hmem₂)
    subst he_eq
    have hi_eq : i₁ = i₂ := by
      fin_cases i₁ <;> fin_cases i₂
      · rfl
      · exfalso
        have h1 : e₁.1.out.1 = e₁.1.out.2 := congrArg Subtype.val heq
        exact G.ne_of_adj (hadj_out e₁) h1
      · exfalso
        have h1 : e₁.1.out.2 = e₁.1.out.1 := congrArg Subtype.val heq
        exact G.ne_of_adj (hadj_out e₁) h1.symm
      · rfl
    subst hi_eq
    rfl
  have hf_surj : Function.Surjective f := by
    intro ⟨x, hx⟩
    obtain ⟨e, he, hxe⟩ := Set.mem_iUnion₂.mp (Finset.mem_filter.mp hx).2
    have hq : s(e.out.1, e.out.2) = e := Quot.out_eq e
    have hxe' : x ∈ s(e.out.1, e.out.2) := by rwa [hq]
    rcases Sym2.mem_iff.mp hxe' with rfl | rfl
    · exact ⟨⟨⟨e, he⟩, 0⟩, rfl⟩
    · exact ⟨⟨⟨e, he⟩, 1⟩, rfl⟩
  let eCov : (e : μ) × Fin 2 ≃ cov := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  refine ⟨?_, ?_⟩
  · have hcard : Fintype.card ((e : μ) × Fin 2) = Fintype.card cov := Fintype.card_congr eCov
    simp only [Fintype.card_sigma, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, smul_eq_mul, Fintype.card_coe] at hcard
    have hle : cov.card ≤ Fintype.card V := Finset.card_le_univ cov
    omega
  · have hcov_prod : (∏ x ∈ cov, G.degree x) = matchingDegreeProd G μ := by
      rw [← Finset.prod_coe_sort cov, ← Fintype.prod_equiv eCov _ _ (fun _ ↦ rfl),
        Fintype.prod_sigma, matchingDegreeProd_def, ← Finset.prod_coe_sort μ]
      refine Finset.prod_congr rfl fun e _ ↦ ?_
      rw [Fin.prod_univ_two]
      have h0 : (eCov ⟨e, 0⟩).1 = e.1.out.1 := rfl
      have h1 : (eCov ⟨e, 1⟩).1 = e.1.out.2 := rfl
      rw [h0, h1]
      have hq : s(e.1.out.1, e.1.out.2) = e.1 := Quot.out_eq e.1
      conv_rhs => rw [← hq]
      rw [Sym2.lift_mk]
    rw [degreeProd_def, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun x : V ↦ x ∈ ⋃ e ∈ μ, (e : Set V)) (fun x ↦ G.degree x),
      show (Finset.univ.filter fun x : V ↦ x ∈ ⋃ e ∈ μ, (e : Set V)) = cov from rfl, hcov_prod]
    congr 1
    rw [← Finset.prod_coe_sort]
    exact Finset.prod_bij (fun x _ ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
      (fun y _ ↦ ⟨⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩⟩,
        Finset.mem_univ _, Subtype.ext rfl⟩)
      (fun _ _ ↦ rfl)

/-- Lemma 2.6 (`line 278`): for any nontrivial tree `T` on `n` vertices,
`π(T) = ∑_{k=0}^{⌊n/2⌋} π_k(T)`. -/
theorem IsTree.laplacianRatio_eq_sum_laplacianRatioK [Nontrivial V]
    {T : SimpleGraph V} (hT : T.IsTree) :
    laplacianRatio T = ∑ k ∈ Finset.Iic (Fintype.card V / 2), laplacianRatioK T k := by
  classical
  rw [laplacianRatio_def, ← lapMinorPerm_empty (R := ℝ) T,
    IsAcyclic.lapMinorPerm_eq_sum_matchings hT.isAcyclic (R := ℝ) ∅]
  have hfilt_empty : (T.matchingFinsets.filter fun μ ↦
      Disjoint (⋃ (e : Sym2 V) (_ : e ∈ μ), (e : Set V)) (∅ : Set V)) = T.matchingFinsets := by
    ext μ; simp
  rw [hfilt_empty]
  have hpd_pos : (0 : ℝ) < (degreeProd T : ℝ) :=
    Nat.cast_pos.mpr (degreeProd_pos_of_isTree hT)
  have hpd_ne : (degreeProd T : ℝ) ≠ 0 := ne_of_gt hpd_pos
  have hterm : ∀ μ ∈ T.matchingFinsets,
      (∏ x : {x : V // x ∉ ⋃ e ∈ μ, (e : Set V)}, (T.degree x.1 : ℝ)) =
        (degreeProd T : ℝ) * ((1 : ℝ) / (matchingDegreeProd T μ : ℝ)) := by
    intro μ hμ
    have hmatch : T.IsMatchingSet (μ : Set (Sym2 V)) := by rwa [mem_matchingFinsets] at hμ
    obtain ⟨_, hprod⟩ := degreeProd_eq_matchingDegreeProd_mul hmatch
    have hm_pos : (0 : ℝ) < (matchingDegreeProd T μ : ℝ) :=
      Nat.cast_pos.mpr (matchingDegreeProd_pos hmatch)
    have hprodR : (degreeProd T : ℝ) = (matchingDegreeProd T μ : ℝ) *
        ∏ x : {x : V // x ∉ ⋃ e ∈ μ, (e : Set V)}, (T.degree x.1 : ℝ) := by
      exact_mod_cast hprod
    rw [hprodR]
    field_simp [ne_of_gt hm_pos]
  have hsum_eq :
      (∑ μ ∈ T.matchingFinsets,
        ∏ x : {x : V // x ∉ (∅ : Set V) ∪ ⋃ e ∈ μ, (e : Set V)}, (T.degree x.1 : ℝ)) =
      ∑ μ ∈ T.matchingFinsets,
        (degreeProd T : ℝ) * ((1 : ℝ) / (matchingDegreeProd T μ : ℝ)) := by
    refine Finset.sum_congr rfl fun μ hμ ↦ ?_
    let eqv : {x : V // x ∉ (∅ : Set V) ∪ ⋃ e ∈ μ, (e : Set V)} ≃
        {x : V // x ∉ ⋃ e ∈ μ, (e : Set V)} := Equiv.subtypeEquivRight fun x ↦ by simp
    exact (Fintype.prod_equiv eqv _ _ fun _ ↦ rfl).trans (hterm μ hμ)
  have hdiv :
      (∑ μ ∈ T.matchingFinsets,
        ∏ x : {x : V // x ∉ (∅ : Set V) ∪ ⋃ e ∈ μ, (e : Set V)}, (T.degree x.1 : ℝ)) /
        (degreeProd T : ℝ) =
      ∑ μ ∈ T.matchingFinsets, (1 : ℝ) / (matchingDegreeProd T μ : ℝ) := by
    rw [congrArg (· / (degreeProd T : ℝ)) hsum_eq, ← Finset.mul_sum, mul_div_cancel_left₀ _ hpd_ne]
  convert hdiv.trans ?_
  have hmaps : ∀ μ ∈ T.matchingFinsets, μ.card ∈ Finset.Iic (Fintype.card V / 2) := by
    intro μ hμ
    rw [Finset.mem_Iic]
    have hmatch : T.IsMatchingSet (μ : Set (Sym2 V)) := by rwa [mem_matchingFinsets] at hμ
    have h1 := (degreeProd_eq_matchingDegreeProd_mul hmatch).1
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [laplacianRatioK_def]

end TreeMatchingSum

/-! ### 2. Closed Form for `Q_k` and Broom Graph `B(n, k)` (Lemma 2.11) -/

section BroomClosedForm

/-- `per Q_k = lapMinorPerm R (pathGraph (k + 1)) {0}`. -/
lemma permanent_qMatrix_eq_lapMinorPerm (R : Type*) [CommRing R] (k : ℕ) :
    (qMatrix R k).permanent = lapMinorPerm R (pathGraph (k + 1)) {0} := by
  classical
  rw [qMatrix_def, lapMinorPerm_eq_permanent, Matrix.permanent, Matrix.permanent]
  let e : Fin k ≃ {x : Fin (k + 1) // x ∉ ({0} : Set (Fin (k + 1)))} :=
    { toFun := fun i ↦ ⟨i.succ, Fin.succ_ne_zero i⟩
      invFun := fun x ↦ Fin.pred x.1 (fun h ↦ x.2 (Set.mem_singleton_iff.mpr h))
      left_inv := fun i ↦ Fin.pred_succ i
      right_inv := fun x ↦ Subtype.ext
        (Fin.succ_pred x.1 (fun h ↦ x.2 (Set.mem_singleton_iff.mpr h))) }
  refine Fintype.sum_equiv (Equiv.permCongr e) _ _ fun σ ↦ ?_
  refine Fintype.prod_equiv e _ _ fun i ↦ ?_
  rw [lapMinor_apply]
  simp [Equiv.permCongr_apply, e]

@[simp]
theorem permanent_qMatrix_zero (R : Type*) [CommRing R] :
    (qMatrix R 0).permanent = 1 := by
  rw [permanent_qMatrix_eq_lapMinorPerm]
  have hu : ({0} : Set (Fin 1)) = Set.univ := by
    ext x; fin_cases x; simp
  rw [hu, lapMinorPerm_univ]

theorem permanent_qMatrix_one (R : Type*) [CommRing R] :
    (qMatrix R 1).permanent = 1 := by
  classical
  rw [qMatrix_def, Matrix.permanent]
  have huniv : (Finset.univ : Finset (Perm (Fin 1))) = {1} := by
    ext σ; simp [Subsingleton.elim σ 1]
  rw [huniv, Finset.sum_singleton, Fin.prod_univ_one]
  have hdeg : (pathGraph 2).degree (1 : Fin 2) = 1 := by
    have hset : (pathGraph 2).neighborFinset (1 : Fin 2) = {0} := by
      ext x; fin_cases x <;> simp [mem_neighborFinset, pathGraph_adj]
    rw [← card_neighborFinset_eq_degree, hset, Finset.card_singleton]
  simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix, hdeg]

private lemma lapMinorPerm_pathGraph_shift (R : Type*) [CommRing R] {N : ℕ} (hN : 1 ≤ N)
    (S : Set (Fin (N + 1))) (h0 : (0 : Fin (N + 1)) ∈ S)
    (h1 : (⟨1, by omega⟩ : Fin (N + 1)) ∈ S) :
    lapMinorPerm R (pathGraph (N + 1)) S =
      lapMinorPerm R (pathGraph N) {y : Fin N | y.succ ∈ S} := by
  classical
  rw [lapMinorPerm_eq_permanent, lapMinorPerm_eq_permanent, Matrix.permanent, Matrix.permanent]
  let e : {x : Fin (N + 1) // x ∉ S} ≃ {y : Fin N // y ∉ {y : Fin N | y.succ ∈ S}} :=
    { toFun := fun x ↦ ⟨Fin.pred x.1 (fun h ↦ x.2 (h ▸ h0)), by
        change (Fin.pred x.1 _).succ ∉ S
        rw [Fin.succ_pred]
        exact x.2⟩
      invFun := fun y ↦ ⟨y.1.succ, y.2⟩
      left_inv := fun x ↦ Subtype.ext (Fin.succ_pred x.1 (fun h ↦ x.2 (h ▸ h0)))
      right_inv := fun y ↦ Subtype.ext (Fin.pred_succ y.1 (h := Fin.succ_ne_zero y.1)) }
  refine Fintype.sum_equiv (Equiv.permCongr e) _ _ fun σ ↦ ?_
  refine Fintype.prod_equiv e _ _ fun x ↦ ?_
  rw [lapMinor_apply, lapMinor_apply]
  have hy_ne0 : ((e x).1).1 ≠ 0 := fun h ↦ by
    have hsucc : ((e x).1).succ = x.1 := Fin.succ_pred x.1 (fun h0' ↦ x.2 (h0' ▸ h0))
    have hx1 : x.1 = ⟨1, by omega⟩ := Fin.ext (by rw [← hsucc, Fin.val_succ, h])
    exact x.2 (hx1 ▸ h1)
  have hdeg_eq : (pathGraph (N + 1)).degree x.1 = (pathGraph N).degree (e x).1 := by
    have hsucc_eq : ((e x).1).succ = x.1 := Fin.succ_pred x.1 (fun h0' ↦ x.2 (h0' ▸ h0))
    rw [← hsucc_eq]
    have hnbh : (pathGraph (N + 1)).neighborFinset ((e x).1).succ =
        ((pathGraph N).neighborFinset (e x).1).map ⟨Fin.succ, Fin.succ_injective _⟩ := by
      ext z
      refine Fin.cases ?_ ?_ z
      · simp [mem_neighborFinset, pathGraph_adj, hy_ne0, Fin.ext_iff]
      · intro w
        simp [mem_neighborFinset, pathGraph_adj]
    rw [← card_neighborFinset_eq_degree, hnbh, Finset.card_map, card_neighborFinset_eq_degree]
  simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, SimpleGraph.lapMatrix,
    SimpleGraph.degMatrix, SimpleGraph.adjMatrix, Matrix.sub_apply, Matrix.diagonal_apply,
    Matrix.of_apply]
  by_cases hσ : σ x = x
  · rw [hσ, hdeg_eq]
    simp
  · have hne : (σ x).1 ≠ x.1 := fun h ↦ hσ (Subtype.ext h)
    have hne' : (e (σ x)).1 ≠ (e x).1 := fun h ↦
      hne (congrArg Subtype.val (e.injective (Subtype.ext h)))
    have hadj_iff : (pathGraph (N + 1)).Adj (σ x).1 x.1 ↔
        (pathGraph N).Adj (e (σ x)).1 (e x).1 := by
      have hs1 : ((e (σ x)).1).succ = (σ x).1 :=
        Fin.succ_pred (σ x).1 (fun h0' ↦ (σ x).2 (h0' ▸ h0))
      have hs2 : ((e x).1).succ = x.1 := Fin.succ_pred x.1 (fun h0' ↦ x.2 (h0' ▸ h0))
      rw [← hs1, ← hs2]
      simp [pathGraph_adj]
    simp [hne, hne', hadj_iff]

/-- Three-term recurrence `per Q_{k+2} = 2 * per Q_{k+1} + per Q_k`. -/
theorem permanent_qMatrix_succ_succ (R : Type*) [CommRing R] (k : ℕ) :
    (qMatrix R (k + 2)).permanent =
      2 * (qMatrix R (k + 1)).permanent + (qMatrix R k).permanent := by
  classical
  rw [permanent_qMatrix_eq_lapMinorPerm, permanent_qMatrix_eq_lapMinorPerm,
    permanent_qMatrix_eq_lapMinorPerm]
  let P := pathGraph (k + 3)
  have hP_acyc : P.IsAcyclic := (isTree_pathGraph.mpr (by omega : k + 3 ≠ 0)).isAcyclic
  let v1 : Fin (k + 3) := ⟨1, by omega⟩
  let v2 : Fin (k + 3) := ⟨2, by omega⟩
  have hv1_not : v1 ∉ ({0} : Set (Fin (k + 3))) := by simp [v1]
  rw [IsAcyclic.lapMinorPerm_eq_degree_mul_add_sum hP_acyc (R := R) {0} hv1_not]
  have hdeg_v1 : P.degree v1 = 2 := by
    have hset : P.neighborFinset v1 = {0, v2} := by
      ext x
      simp only [mem_neighborFinset, P, pathGraph_adj, Finset.mem_insert, Finset.mem_singleton,
        Fin.ext_iff, Fin.val_zero, v1, v2]
      omega
    rw [← card_neighborFinset_eq_degree, hset, Finset.card_pair (by simp [v2, Fin.ext_iff])]
  have hnbh_v1 : (P.neighborFinset v1).filter (fun u ↦ u ∉ ({0} : Set (Fin (k + 3)))) = {v2} := by
    ext x
    simp only [Finset.mem_filter, mem_neighborFinset, P, pathGraph_adj, Set.mem_singleton_iff,
      Finset.mem_singleton, Fin.ext_iff, Fin.val_zero, v1, v2]
    omega
  have hsum_v1 :
      (∑ u ∈ P.neighborFinset v1 with u ∉ ({0} : Set (Fin (k + 3))),
        lapMinorPerm R P {u, v1, 0}) = lapMinorPerm R P {v2, v1, 0} := by
    rw [hnbh_v1, Finset.sum_singleton]
  have hstep1 : lapMinorPerm R P {v1, 0} = lapMinorPerm R (pathGraph (k + 2)) {0} := by
    rw [lapMinorPerm_pathGraph_shift R (by omega : 1 ≤ k + 2) {v1, 0}
      (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (Set.mem_insert _ _)]
    congr 1
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff,
      Fin.val_succ, Fin.val_zero, v1]
    omega
  have hstep2 : lapMinorPerm R P {v2, v1, 0} = lapMinorPerm R (pathGraph (k + 1)) {0} := by
    rw [lapMinorPerm_pathGraph_shift R (by omega : 1 ≤ k + 2) {v2, v1, 0}
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      (Set.mem_insert_of_mem _ (Set.mem_insert _ _))]
    have hset1 : {y : Fin (k + 2) | y.succ ∈ ({v2, v1, 0} : Set (Fin (k + 3)))} =
        {⟨1, by omega⟩, 0} := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff,
        Fin.val_succ, Fin.val_zero, v1, v2]
      omega
    rw [hset1, lapMinorPerm_pathGraph_shift R (by omega : 1 ≤ k + 1) _
      (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (Set.mem_insert _ _)]
    congr 1
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff,
      Fin.val_succ, Fin.val_zero]
    omega
  rw [hdeg_v1, Nat.cast_ofNat]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact congrArg (2 * ·) hstep1
  · convert hsum_v1.trans hstep2

/-- Closed form `per Q_k = (1/2) (1 + √2)^k + (1/2) (1 - √2)^k` over `ℝ` (Lemma 2.11). -/
theorem permanent_qMatrix_real (k : ℕ) :
    (qMatrix ℝ k).permanent =
      (1 / 2 : ℝ) * (1 + Real.sqrt 2) ^ k + (1 / 2 : ℝ) * (1 - Real.sqrt 2) ^ k := by
  induction k using Nat.twoStepInduction with
  | zero => norm_num
  | one => rw [permanent_qMatrix_one]; ring
  | more k ih1 ih2 =>
    rw [permanent_qMatrix_succ_succ, ih1, ih2]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h1 : (1 + Real.sqrt 2) ^ (k + 2) =
        (2 * (1 + Real.sqrt 2) + 1) * (1 + Real.sqrt 2) ^ k := by
      calc (1 + Real.sqrt 2) ^ (k + 2)
          = (1 + 2 * Real.sqrt 2 + Real.sqrt 2 ^ 2) * (1 + Real.sqrt 2) ^ k := by ring
        _ = (2 * (1 + Real.sqrt 2) + 1) * (1 + Real.sqrt 2) ^ k := by rw [hsq]; ring
    have h2 : (1 - Real.sqrt 2) ^ (k + 2) =
        (2 * (1 - Real.sqrt 2) + 1) * (1 - Real.sqrt 2) ^ k := by
      calc (1 - Real.sqrt 2) ^ (k + 2)
          = (1 - 2 * Real.sqrt 2 + Real.sqrt 2 ^ 2) * (1 - Real.sqrt 2) ^ k := by ring
        _ = (2 * (1 - Real.sqrt 2) + 1) * (1 - Real.sqrt 2) ^ k := by rw [hsq]; ring
    rw [h1, h2]
    ring

/-- Laplacian permanent of the path `P_k` for `2 ≤ k`:
`per L(P_k) = per Q_{k-1} + per Q_{k-2}`. -/
theorem permanent_lapMatrix_pathGraph (R : Type*) [CommRing R] {k : ℕ} (hk : 2 ≤ k) :
    ((pathGraph k).lapMatrix R).permanent =
      (qMatrix R (k - 1)).permanent + (qMatrix R (k - 2)).permanent := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
  have hacyc : (pathGraph (m + 2)).IsAcyclic :=
    (isTree_pathGraph.mpr (by omega : m + 2 ≠ 0)).isAcyclic
  rw [IsAcyclic.permanent_lapMatrix_eq_degree_mul_add_sum hacyc (R := R) (0 : Fin (m + 2))]
  have hdeg0 : (pathGraph (m + 2)).degree (0 : Fin (m + 2)) = 1 := by
    have hset : (pathGraph (m + 2)).neighborFinset (0 : Fin (m + 2)) = {⟨1, by omega⟩} := by
      ext x
      simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff,
        Fin.val_zero]
      omega
    rw [← card_neighborFinset_eq_degree, hset, Finset.card_singleton]
  have hnbh0 : (pathGraph (m + 2)).neighborFinset (0 : Fin (m + 2)) = {⟨1, by omega⟩} := by
    ext x
    simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff, Fin.val_zero]
    omega
  rw [hdeg0, Nat.cast_one, one_mul, hnbh0, Finset.sum_singleton]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [← permanent_qMatrix_eq_lapMinorPerm]
  · rw [permanent_qMatrix_eq_lapMinorPerm,
      lapMinorPerm_pathGraph_shift R (by omega : 1 ≤ m + 1) _
        (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (Set.mem_insert _ _)]
    congr 1
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff,
      Fin.val_succ, Fin.val_zero]
    omega

/-- Lemma 2.11 (`line 672`): for `2 ≤ k` and `k ≤ n`,
`per L(B(n, k)) = (2n - 2k + 1) * per Q_{k-1} + per Q_{k-2}`. -/
theorem permanent_lapMatrix_broomGraph (R : Type*) [CommRing R] {n k : ℕ}
    (hk : 2 ≤ k) (hkn : k ≤ n) :
    ((broomGraph n k).lapMatrix R).permanent =
      (2 * (n : R) - 2 * k + 1) * (qMatrix R (k - 1)).permanent +
      (qMatrix R (k - 2)).permanent := by
  classical
  have hk0 : 0 < k := by omega
  have he : broomGraph n k ≃g attachLeaves (pathGraph k) ⟨0, hk0⟩ (n - k) :=
    { toEquiv := Equiv.refl _
      map_rel_iff' := by rw [broomGraph_eq_attachLeaves hk0]; exact Iff.rfl }
  rw [Iso.permanent_lapMatrix_eq R he,
    permanent_lapMatrix_attachLeaves, permanent_lapMatrix_pathGraph R hk]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have hminor : lapMinorPerm R (pathGraph (m + 2)) {⟨0, hk0⟩} = (qMatrix R (m + 1)).permanent := by
    rw [permanent_qMatrix_eq_lapMinorPerm]; rfl
  rw [hminor]
  have hsub : (((n - (m + 2) : ℕ) : R)) = (n : R) - ((m + 2 : ℕ) : R) := Nat.cast_sub hkn
  rw [hsub, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
  ring

/-- Exact closed-form Laplacian ratio of the broom graph `B(n, k)` for `2 ≤ k ≤ n`:
`π(B(n, k)) = thm1LowerBound n k`. -/
theorem laplacianRatio_broomGraph {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    laplacianRatio (broomGraph n k) = thm1LowerBound n k := by
  rw [laplacianRatio_def, permanent_lapMatrix_broomGraph ℝ hk hkn,
    degreeProd_broomGraph hk, permanent_qMatrix_real, permanent_qMatrix_real, thm1LowerBound_def]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
  have hknR : ((m + 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
  push_cast at hknR ⊢
  have hsubN : (((n - (m + 2) : ℕ) : ℝ)) = (n : ℝ) - ((m : ℝ) + 2) := by
    rw [Nat.cast_sub hkn]; push_cast; ring
  rw [hsubN]
  have hnk_ne : (n : ℝ) - ((m : ℝ) + 2) + 1 ≠ 0 := by linarith
  have hpow_pos : ((1 + Real.sqrt 2) / 2) ^ m =
      (1 + Real.sqrt 2) ^ m / (2 : ℝ) ^ m := div_pow _ _ _
  have hpow_neg : ((1 - Real.sqrt 2) / 2) ^ m =
      (1 - Real.sqrt 2) ^ m / (2 : ℝ) ^ m := div_pow _ _ _
  rw [hpow_pos, hpow_neg]
  have h2m : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  field_simp [h2m, hnk_ne]
  rw [pow_succ', pow_succ']
  ring

/-- `B(k + 1, k)` is isomorphic to the path graph `P_{k + 1}`. -/
def broomGraph_succ_iso_pathGraph (k : ℕ) :
    broomGraph (k + 1) k ≃g pathGraph (k + 1) where
  toFun
    | .inl i => i.succ
    | .inr _ => 0
  invFun j := if hj : j = 0 then .inr ⟨0, by omega⟩ else .inl (Fin.pred j hj)
  left_inv x := by
    rcases x with i | l
    · simp
    · exact congrArg Sum.inr (Fin.ext (by have := l.2; omega))
  right_inv j := by
    by_cases hj : j = 0
    · subst hj; simp
    · simp [hj]
  map_rel_iff' := by
    rintro (i | l₁) (j | l₂)
    · simp only [Equiv.coe_fn_mk,
        broomGraph_adj_inl_inl, pathGraph_adj, Fin.val_succ]
      omega
    · simp only [Equiv.coe_fn_mk,
        broomGraph_adj_inl_inr, pathGraph_adj, Fin.val_succ, Fin.val_zero]
      omega
    · simp only [Equiv.coe_fn_mk,
        broomGraph_adj_inr_inl, pathGraph_adj, Fin.val_zero, Fin.val_succ]
      omega
    · simp

/-- Exact Laplacian ratio of `P_{k + 1}` for `2 ≤ k`: `π(P_{k + 1}) = thm1LowerBound (k + 1) k`. -/
theorem laplacianRatio_pathGraph {k : ℕ} (hk : 2 ≤ k) :
    laplacianRatio (pathGraph (k + 1)) = thm1LowerBound (k + 1) k := by
  rw [← Iso.laplacianRatio_eq (broomGraph_succ_iso_pathGraph k),
    laplacianRatio_broomGraph hk (by omega)]

/-- Every star `S_{m + 1}` (`2 ≤ m`) has Laplacian ratio `2 = π(P_3)`. -/
theorem laplacianRatio_starGraph {m : ℕ} (hm : 2 ≤ m) :
    laplacianRatio (starGraph (Sum.inl () : Unit ⊕ Fin m)) = 2 := by
  have he : starGraph (Sum.inl () : Unit ⊕ Fin m) ≃g broomGraph (m + 1) 2 :=
    { toFun
        | .inl _ => .inl 0
        | .inr i => if hi : i.1 = 0 then .inl 1 else .inr ⟨i.1 - 1, by omega⟩
      invFun
        | .inl i => if i = 0 then .inl () else .inr ⟨0, by omega⟩
        | .inr l => .inr ⟨l.1 + 1, by omega⟩
      left_inv x := by
        rcases x with u | i
        · simp
        · by_cases hi : i.1 = 0
          · simp [hi, Fin.ext_iff]
          · simp [hi, Fin.ext_iff]; omega
      right_inv y := by
        rcases y with i | l
        · fin_cases i <;> simp
        · simp
      map_rel_iff' := by
        rintro (u | i) (v | j)
        · simp
        · by_cases hj : j.1 = 0 <;> simp [hj, pathGraph_adj]
        · by_cases hi : i.1 = 0 <;> simp [hi, pathGraph_adj]
        · by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0 <;> simp [hi, hj] }
  rw [Iso.laplacianRatio_eq he, laplacianRatio_broomGraph (by omega) (by omega),
    thm1LowerBound_def]
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  push_cast
  have hm_ne : ((m : ℝ) + 1 - 2 + 1) ≠ 0 := by linarith
  field_simp [hm_ne]
  ring

end BroomClosedForm

end Papers.arxiv_2402_15669
