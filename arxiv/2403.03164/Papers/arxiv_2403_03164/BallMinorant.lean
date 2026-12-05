module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Valette, Guillaume Valette, "A remark
   on $\mathscr{C}^\infty$ definable equivalence", arXiv:2403.03164,
   https://arxiv.org/abs/2403.03164, DOI: https://doi.org/10.4064/ap230321-10-8. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.PositiveMinorant

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pi

/-!
# Definable Ball Minorants and Uniform Derivative Bounds

Provides radially nonincreasing positive definable minorants over closed balls and uniform
definable modulus bounds for `C^1` definable maps on open definable neighborhoods, factoring
shared analytic estimates for the retraction diffeomorphism theorem and definable deformation
corollary of Anna Valette and Guillaume Valette, *A remark on $\mathscr{C}^\infty$ definable
equivalence* (`arXiv:2403.03164`).

## Main declarations

- `Papers.arxiv_2403_03164.exists_posDefinableContOn_univ_lt_on_closedBall`: given a closed
  definable set `M` and a definable locally bounded-away-from-zero function `f` on `M`, produces
  a radially nonincreasing `δ ∈ 𝒟⁺(ℝ^n)` with `δ < 1` and `δ x < f y` whenever `y ∈ M` and
  `‖y - x‖ ≤ C`.
- `Papers.arxiv_2403_03164.exists_definableEuclideanFun_fderiv_bound`: produces a nonnegative
  continuous `D`-definable upper bound `F` on `U` for `‖fderiv ℝ r x‖` of any `C^1` definable map
  `r : U → ℝ^n`.
- `Papers.arxiv_2403_03164.exists_fderiv_uniform_minorant`: given `K ⊆ U` closed definable, a
  `C^1` definable map `r : U → ℝ^n`, and `η ∈ 𝒟⁺(K)`, produces `δ ∈ 𝒟⁺(ℝ^n)` with `δ < 1`
  controlling both `δ z * (‖fderiv ℝ r x‖ + 1) < η x` and `‖fderiv ℝ r y - fderiv ℝ r x‖ < η x`
  whenever `x ∈ K`, `‖x - z‖ ≤ C`, `y ∈ U`, and `‖y - x‖ < δ z`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2403.03164`):

- Section 2, Theorem `\ref{iso}` proof (lines 187–197) and Corollary 2.3 proof (lines 251–258):
  `exists_posDefinableContOn_univ_lt_on_closedBall`, `exists_definableEuclideanFun_fderiv_bound`,
  `exists_fderiv_uniform_minorant`.

## Formalization Notes

None.
-/

public section

open Set Filter Topology
open scoped ContDiff

namespace Papers.arxiv_2403_03164

/-! ### Radially Nonincreasing Definable Ball Minorant -/

/-- Given a closed `D`-definable set `M ⊆ ℝ^n`, a `D`-definable function `f` on `M`
locally bounded away from `0` on `M`, and `C : ℝ`, there exists a radially nonincreasing
`δ ∈ 𝒟⁺(ℝ^n)` with `δ < 1` such that `δ x < f y` whenever `y ∈ M` and `‖y - x‖ ≤ C`. -/
theorem exists_posDefinableContOn_univ_lt_on_closedBall {D : Real.OMinimalStructure} {n : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hM_closed : IsClosed M) (hM_def : D.IsDefinableEuclidean M)
    (hf_def : D.IsDefinableEuclideanFun M f)
    (hf_loc : ∀ y ∈ M, ∃ r > 0, ∃ c > 0, ∀ z ∈ M, ‖z - y‖ < r → c ≤ f z)
    (C : ℝ) :
    ∃ δ : EuclideanSpace ℝ (Fin n) → ℝ,
      D.IsPosDefinableContOn Set.univ δ ∧
      (∀ x, δ x < 1) ∧
      (∀ x y, ‖x‖ ≤ ‖y‖ → δ y ≤ δ x) ∧
      (∀ x, ∀ y ∈ M, ‖y - x‖ ≤ C → δ x < f y) := by
  classical
  let L : ℝ → Set (EuclideanSpace ℝ (Fin n)) := fun R ↦ {y ∈ M | ‖y‖ ≤ R + C}
  let m : ℝ → ℝ := fun R ↦ if (L R).Nonempty then min 1 (sInf (f '' L R)) else 1
  have hL_comp : ∀ R : ℝ, IsCompact (L R) := fun R ↦ by
    have hEq : L R = M ∩ Metric.closedBall 0 (R + C) := by
      ext y; simp [L, Metric.mem_closedBall, dist_zero_right]
    exact hEq ▸ (isCompact_closedBall 0 (R + C)).inter_left hM_closed
  have hL_bdd : ∀ R : ℝ, BddBelow (f '' L R) ∧ (∀ hne : (L R).Nonempty, 0 < sInf (f '' L R)) := by
    intro R
    have hcov : ∀ y ∈ L R, ∃ r > 0, ∃ c > 0, ∀ z ∈ M, ‖z - y‖ < r → c ≤ f z :=
      fun y hy ↦ hf_loc y hy.1
    choose r hrpos c hcpos hc using hcov
    let cover : L R → Set (EuclideanSpace ℝ (Fin n)) := fun y ↦ Metric.ball y.1 (r y.1 y.2)
    have hopen : ∀ y : L R, IsOpen (cover y) := fun _ ↦ Metric.isOpen_ball
    have hsub : L R ⊆ ⋃ y : L R, cover y := fun y hy ↦
      Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hrpos y hy)⟩
    obtain ⟨t, ht⟩ := (hL_comp R).elim_finite_subcover cover hopen hsub
    by_cases hne : (L R).Nonempty
    · have ht_ne : t.Nonempty := by
        obtain ⟨y₀, hy₀⟩ := hne
        obtain ⟨y₁, hy₁t, -⟩ := Set.mem_iUnion₂.mp (ht hy₀)
        exact ⟨y₁, hy₁t⟩
      let cmin : ℝ := t.inf' ht_ne fun y ↦ c y.1 y.2
      have hcmin_pos : 0 < cmin := (Finset.lt_inf'_iff ht_ne).mpr fun y _ ↦ hcpos y.1 y.2
      have hlb : ∀ w ∈ f '' L R, cmin ≤ w := by
        rintro _ ⟨z, hzL, rfl⟩
        obtain ⟨y₁, hy₁t, hzy₁⟩ := Set.mem_iUnion₂.mp (ht hzL)
        have h1 := Finset.inf'_le (fun y : L R ↦ c y.1 y.2) hy₁t
        have h2 := hc y₁.1 y₁.2 z hzL.1
          (by simpa [cover, Metric.mem_ball, dist_eq_norm] using hzy₁)
        exact h1.trans h2
      exact ⟨⟨cmin, hlb⟩, fun _ ↦ hcmin_pos.trans_le (le_csInf (hne.image f) hlb)⟩
    · refine ⟨⟨0, ?_⟩, fun h ↦ absurd h hne⟩
      rintro _ ⟨z, hz, _⟩
      exact absurd ⟨z, hz⟩ hne
  have hm_pos : ∀ R ≥ (0 : ℝ), 0 < m R := fun R _ ↦ by
    dsimp only [m]
    split_ifs with hne
    · exact lt_min zero_lt_one ((hL_bdd R).2 hne)
    · exact zero_lt_one
  have hm_anti : AntitoneOn m (Set.Ici 0) := fun R₁ _ R₂ _ hle ↦ by
    dsimp only [m]
    by_cases h2 : (L R₂).Nonempty <;> by_cases h1 : (L R₁).Nonempty <;>
      simp only [h1, h2, ↓reduceIte]
    · apply min_le_min le_rfl
      exact csInf_le_csInf (hL_bdd R₂).1 (h1.image f)
        (Set.image_mono fun y hy ↦ ⟨hy.1, hy.2.trans (by linarith)⟩)
    · exact min_le_left _ _
    · exfalso
      obtain ⟨y, hy⟩ := h1
      exact h2 ⟨y, hy.1, hy.2.trans (by linarith)⟩
    · exact le_rfl
  have hm_def : D.IsDefinableFun {t : Fin 1 → ℝ | 0 ≤ t 0} (fun t ↦ m (t 0)) := by
    let U₀ : Set (Fin 1 → ℝ) := {t | 0 ≤ t 0}
    have hU₀ : D.IsDefinable U₀ := Real.OMinimalStructure.IsDefinable.const_le_coord D 0 (0 : Fin 1)
    let U1n : Set (Fin (1 + n) → ℝ) :=
      {z | 0 ≤ Real.OMinimalStructure.splitLeft z 0 ∧
        WithLp.toLp 2 (Real.OMinimalStructure.splitRight z) ∈ M ∧
        ‖WithLp.toLp 2 (Real.OMinimalStructure.splitRight z)‖ ≤
          Real.OMinimalStructure.splitLeft z 0 + C}
    have hU1n : D.IsDefinable U1n := by
      have h0 := hU₀.preimage_splitLeft (n := n)
      have hM_pre := (Real.OMinimalStructure.isDefinableEuclidean_iff.mp hM_def).preimage_splitRight
        (p := 1)
      have hu := Real.OMinimalStructure.IsDefinableEuclidean.univ D (1 + n)
      have hnorm : D.IsDefinableEuclideanFun Set.univ
          (fun w : EuclideanSpace ℝ (Fin (1 + n)) ↦
            ‖WithLp.toLp 2 (Real.OMinimalStructure.splitRight w.ofLp)‖) :=
        (Real.OMinimalStructure.IsDefinableEuclideanMap.of_coord hu fun i ↦
          Real.OMinimalStructure.IsDefinableEuclideanFun.coord hu (Fin.natAdd 1 i)).norm
      have hrhs : D.IsDefinableEuclideanFun Set.univ
          (fun w : EuclideanSpace ℝ (Fin (1 + n)) ↦
            Real.OMinimalStructure.splitLeft w.ofLp 0 + C) :=
        (Real.OMinimalStructure.IsDefinableEuclideanFun.coord hu (Fin.castAdd n (0 : Fin 1))).add
          (Real.OMinimalStructure.IsDefinableEuclideanFun.const hu C)
      have hle := Real.OMinimalStructure.isDefinableEuclidean_iff.mp
        (Real.OMinimalStructure.IsDefinableEuclidean.le_fun hnorm hrhs)
      refine (h0.inter (hM_pre.inter hle)).of_eq (Set.ext fun z ↦ ?_)
      simp [U1n, U₀, mem_ofPred_eq]
    let U_ne : Set (Fin 1 → ℝ) := {t | 0 ≤ t 0 ∧ (L (t 0)).Nonempty}
    have hU_ne : D.IsDefinable U_ne := by
      refine hU1n.exists_append.of_eq (Set.ext fun t ↦ ?_)
      simp only [U_ne, U1n, mem_ofPred_eq, Real.OMinimalStructure.splitLeft_append,
        Real.OMinimalStructure.splitRight_append, Set.Nonempty, L]
      refine ⟨fun ⟨y, ht0, hyM, hyn⟩ ↦ ⟨ht0, ⟨WithLp.toLp 2 y, hyM, hyn⟩⟩,
        fun ⟨ht0, y, hyM, hyn⟩ ↦ ⟨y.ofLp, ht0, hyM, by simpa using hyn⟩⟩
    have hU_ne_sub : U_ne ⊆ U₀ := fun _ ht ↦ ht.1
    have hu11E := Real.OMinimalStructure.IsDefinableEuclidean.univ D (1 + 1 + n)
    let p_tx : EuclideanSpace ℝ (Fin (1 + 1 + n)) → EuclideanSpace ℝ (Fin (1 + n)) :=
      fun w ↦ WithLp.toLp 2 (Fin.append
        (Real.OMinimalStructure.splitLeft (Real.OMinimalStructure.splitLeft w.ofLp))
        (Real.OMinimalStructure.splitRight w.ofLp))
    have hp_tx : D.IsDefinableEuclideanMap Set.univ p_tx :=
      Real.OMinimalStructure.IsDefinableEuclideanMap.of_coord hu11E fun k ↦
        Fin.addCases
          (fun i ↦ (Real.OMinimalStructure.IsDefinableEuclideanFun.coord hu11E
            (Fin.castAdd n (Fin.castAdd 1 i))).congr fun w _ ↦ by
            change w.ofLp (Fin.castAdd n (Fin.castAdd 1 i)) = (p_tx w).ofLp (Fin.castAdd n i)
            dsimp only [p_tx]
            rw [WithLp.ofLp_toLp, Fin.append_left]
            rfl)
          (fun j ↦ (Real.OMinimalStructure.IsDefinableEuclideanFun.coord hu11E
            (Fin.natAdd (1 + 1) j)).congr fun w _ ↦ by
            change w.ofLp (Fin.natAdd (1 + 1) j) = (p_tx w).ofLp (Fin.natAdd 1 j)
            dsimp only [p_tx]
            rw [WithLp.ofLp_toLp, Fin.append_right]
            rfl) k
    have hU1nE : D.IsDefinableEuclidean
        {z : EuclideanSpace ℝ (Fin (1 + n)) | z.ofLp ∈ U1n} :=
      Real.OMinimalStructure.isDefinableEuclidean_iff.mpr (by simpa using hU1n)
    have hU1n_pre : D.IsDefinable {w : Fin (1 + 1 + n) → ℝ |
        Fin.append (Real.OMinimalStructure.splitLeft (Real.OMinimalStructure.splitLeft w))
          (Real.OMinimalStructure.splitRight w) ∈ U1n} := by
      refine (Real.OMinimalStructure.isDefinableEuclidean_iff.mp
        (hU1nE.preimage hp_tx)).of_eq (Set.ext fun w ↦ ?_)
      simp [p_tx, mem_ofPred_eq]
    have hf_graph := Real.OMinimalStructure.isDefinableEuclideanFun_iff.mp hf_def
    have hf_pre : D.IsDefinable {w : Fin (1 + 1 + n) → ℝ |
        WithLp.toLp 2 (Real.OMinimalStructure.splitRight w) ∈ M ∧
        Real.OMinimalStructure.splitRight (Real.OMinimalStructure.splitLeft w) 0 =
          f (WithLp.toLp 2 (Real.OMinimalStructure.splitRight w))} := by
      let map_xv : (Fin (1 + 1 + n) → ℝ) → (Fin (n + 1) → ℝ) := fun w ↦
        Fin.snoc (Real.OMinimalStructure.splitRight w)
          (Real.OMinimalStructure.splitRight (Real.OMinimalStructure.splitLeft w) 0)
      have hu := Real.OMinimalStructure.IsDefinable.univ D (1 + 1 + n)
      have hmap : D.IsDefinableMap Set.univ map_xv := ⟨hu, fun k ↦ Fin.lastCases
        ((Real.OMinimalStructure.IsDefinableFun.proj hu (Fin.castAdd n (Fin.natAdd 1 0))).congr
          fun _ _ ↦ by
            dsimp only [map_xv]
            rw [Fin.snoc_last]
            rfl)
        (fun i ↦ (Real.OMinimalStructure.IsDefinableFun.proj hu (Fin.natAdd (1 + 1) i)).congr
          fun _ _ ↦ by
            dsimp only [map_xv]
            rw [Fin.snoc_castSucc]
            rfl) k⟩
      refine (hf_graph.preimage_map hmap).of_eq (Set.ext fun w ↦ ?_)
      simp [map_xv, mem_ofPred_eq]
    have hG : D.IsDefinable {u : Fin (1 + 1) → ℝ |
        ∃ y : EuclideanSpace ℝ (Fin n),
          0 ≤ Real.OMinimalStructure.splitLeft u 0 ∧ y ∈ L (Real.OMinimalStructure.splitLeft u 0) ∧
          u 1 = f y} := by
      refine (hU1n_pre.inter hf_pre).exists_append.of_eq (Set.ext fun u ↦ ?_)
      simp only [mem_ofPred_eq, mem_inter_iff, Real.OMinimalStructure.splitLeft_append,
        Real.OMinimalStructure.splitRight_append, U1n, L]
      refine ⟨fun ⟨y, ⟨ht0, hyM, hyn⟩, _, hfv⟩ ↦ ⟨WithLp.toLp 2 y, ht0, ⟨hyM, hyn⟩, ?_⟩,
        fun ⟨y, ht0, ⟨hyM, hyn⟩, hfv⟩ ↦ ⟨y.ofLp, ⟨ht0, by simpa using hyM, by simpa using hyn⟩,
          by simpa using hyM, ?_⟩⟩
      · exact hfv
      · exact hfv
    let G' : Set (Fin (1 + 1) → ℝ) := {u |
      ∃ y : EuclideanSpace ℝ (Fin n),
        0 ≤ Fin.init u 0 ∧ y ∈ L (Fin.init u 0) ∧ u (Fin.last 1) = f y}
    have hG' : D.IsDefinable G' := by
      refine hG.of_eq (Set.ext fun u ↦ ?_)
      have h0 : Real.OMinimalStructure.splitLeft u 0 = Fin.init u 0 := rfl
      have h1 : u 1 = u (Fin.last 1) := rfl
      simp only [G', mem_ofPred_eq, h0, h1]
    have hfib : ∀ t ∈ U_ne, {v : ℝ | Fin.snoc t v ∈ G'} = f '' L (t 0) := by
      intro t ht
      ext v
      simp only [G', mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last, Set.mem_image]
      exact ⟨fun ⟨y, _, hyL, hvy⟩ ↦ ⟨y, hyL, hvy.symm⟩,
        fun ⟨y, hyL, hfy⟩ ↦ ⟨y, ht.1, hyL, hfy.symm⟩⟩
    have hsInf_def : D.IsDefinableFun U_ne (fun t ↦ sInf (f '' L (t 0))) :=
      (Real.OMinimalStructure.IsDefinableFun.sInf_snoc hU_ne hG'
        (fun t ht ↦ by rw [hfib t ht]; exact ht.2.image f)
        (fun t ht ↦ by rw [hfib t ht]; exact (hL_bdd (t 0)).1)).congr
        fun t ht ↦ by
          change sInf {v : ℝ | Fin.snoc t v ∈ G'} = sInf (f '' L (t 0))
          rw [hfib t ht]
    have hmin_def := (Real.OMinimalStructure.IsDefinableFun.const hU_ne 1).inf hsInf_def
    have hU_union : U_ne ∪ (U₀ \ U_ne) = U₀ := Set.union_sdiff_cancel hU_ne_sub
    change D.IsDefinableFun U₀ (fun t ↦ m (t 0))
    rw [← hU_union]
    exact Real.OMinimalStructure.IsDefinableFun.glue hmin_def
      (Real.OMinimalStructure.IsDefinableFun.const (hU₀.sdiff hU_ne) 1)
      (fun t ht ↦ by simp only [m, ht.2, ↓reduceIte])
      (fun t ht ↦ by
        have hnot : ¬ (L (t 0)).Nonempty := fun hne ↦ ht.1.2 ⟨ht.1.1, hne⟩
        simp only [m, hnot, ↓reduceIte])
  obtain ⟨δ, hδ, hδ_lt, hδ_anti⟩ :=
    Real.OMinimalStructure.exists_posDefinableContOn_univ_lt_of_antitoneOn (n := n)
      hm_def hm_pos hm_anti
  refine ⟨δ, hδ, fun x ↦ (hδ_lt x).trans_le ?_, hδ_anti, fun x y hyM hdist ↦ ?_⟩
  · dsimp only [m]; split_ifs <;> simp
  · have hy_norm : ‖y‖ ≤ ‖x‖ + C := by
      have htri : ‖y‖ ≤ ‖x‖ + ‖y - x‖ := by
        simpa only [add_sub_cancel] using norm_add_le x (y - x)
      linarith
    have hyL : y ∈ L ‖x‖ := ⟨hyM, hy_norm⟩
    have hne : (L ‖x‖).Nonempty := ⟨y, hyL⟩
    have hm_le : m ‖x‖ ≤ f y := by
      dsimp only [m]
      simp only [hne, ↓reduceIte]
      exact (min_le_right _ _).trans (csInf_le (hL_bdd ‖x‖).1 ⟨y, hyL, rfl⟩)
    exact (hδ_lt x).trans_le hm_le

/-! ### Coordinate Partial Derivatives and Frobenius Operator-Norm Bounds -/

private noncomputable def coordBasis {n : ℕ} (j : Fin n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single j (1 : ℝ)

private lemma vec_eq_sum_coordBasis {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    v = ∑ j : Fin n, v j • coordBasis j := by
  ext i
  simp [coordBasis, Finset.sum_apply, Pi.single_apply]

private lemma opNorm_sq_le_sum_sq {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    ‖L‖ ^ 2 ≤ ∑ i : Fin n, ∑ j : Fin n, (L (coordBasis j) i) ^ 2 := by
  let S : ℝ := ∑ i : Fin n, ∑ j : Fin n, (L (coordBasis j) i) ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hbound : ∀ v : EuclideanSpace ℝ (Fin n), ‖L v‖ ≤ Real.sqrt S * ‖v‖ := by
    intro v
    have hLv : L v = ∑ j : Fin n, v j • L (coordBasis j) := by
      conv_lhs => rw [vec_eq_sum_coordBasis v]
      simp only [map_sum, map_smul]
    have hnorm_sq : ‖L v‖ ^ 2 ≤ S * ‖v‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      calc
        ∑ i : Fin n, (L v i) ^ 2
            = ∑ i : Fin n, (∑ j : Fin n, v j * L (coordBasis j) i) ^ 2 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [hLv]
              simp [Finset.sum_apply, smul_eq_mul]
        _ ≤ ∑ i : Fin n, (∑ j : Fin n, (v j) ^ 2) * (∑ j : Fin n, (L (coordBasis j) i) ^ 2) :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
        _ = (∑ j : Fin n, (v j) ^ 2) * S := (Finset.mul_sum _ _ _).symm
        _ = S * ‖v‖ ^ 2 := by rw [mul_comm, ← EuclideanSpace.real_norm_sq_eq]
    have hsq : ‖L v‖ ^ 2 ≤ (Real.sqrt S * ‖v‖) ^ 2 := by
      rwa [mul_pow, Real.sq_sqrt hS_nn]
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  have hL_le : ‖L‖ ≤ Real.sqrt S :=
    ContinuousLinearMap.opNorm_le_bound L (Real.sqrt_nonneg S) hbound
  have hL_sq : ‖L‖ ^ 2 ≤ (Real.sqrt S) ^ 2 := pow_le_pow_left₀ (norm_nonneg L) hL_le 2
  rwa [Real.sq_sqrt hS_nn] at hL_sq

private lemma isDefinableEuclideanFun_sum_fin {D : Real.OMinimalStructure} {n k : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : D.IsDefinableEuclidean A)
    {F : Fin k → EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : ∀ i : Fin k, D.IsDefinableEuclideanFun A (F i)) :
    D.IsDefinableEuclideanFun A (fun x ↦ ∑ i : Fin k, F i x) :=
  Real.OMinimalStructure.isDefinableEuclideanFun_iff.mpr <|
    Real.OMinimalStructure.IsDefinableFun.sum_fin
      (Real.OMinimalStructure.isDefinableEuclidean_iff.mp hA)
      fun i ↦ Real.OMinimalStructure.isDefinableEuclideanFun_iff.mp (hF i)

private noncomputable def rPartialEntry {n : ℕ}
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  fun x ↦ Real.OMinimalStructure.partialDeriv j
    (fun w : Fin n → ℝ ↦ r (WithLp.toLp 2 w) i) x.ofLp

private lemma rPartialEntry_eq_fderiv {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hr : ContDiffOn ℝ 1 r U)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (i j : Fin n) :
    rPartialEntry r i j x = fderiv ℝ r x (coordBasis j) i := by
  have hr_diff : DifferentiableAt ℝ r x :=
    (hr.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  let eLp := (EuclideanSpace.equiv (Fin n) ℝ).symm
  have hupd : HasDerivAt (Function.update x.ofLp j) (Pi.single j (1 : ℝ)) (x.ofLp j) :=
    hasDerivAt_update x.ofLp j (x.ofLp j)
  have heLp_single : eLp (Pi.single j (1 : ℝ)) = coordBasis j := by
    dsimp only [eLp, coordBasis]
    exact PiLp.toLp_single (p := 2) (β := fun _ : Fin n ↦ ℝ) j (1 : ℝ)
  have hcurve : HasDerivAt (fun t : ℝ ↦ WithLp.toLp 2 (Function.update x.ofLp j t))
      (coordBasis j) (x.ofLp j) := by
    rw [← heLp_single]
    exact eLp.hasFDerivAt.comp_hasDerivAt (x.ofLp j) hupd
  have hr_at : HasFDerivAt r (fderiv ℝ r x)
      (WithLp.toLp 2 (Function.update x.ofLp j (x.ofLp j))) := by
    simpa only [Function.update_eq_self, WithLp.toLp_ofLp] using hr_diff.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ ↦ r (WithLp.toLp 2 (Function.update x.ofLp j t)))
      (fderiv ℝ r x (coordBasis j)) (x.ofLp j) :=
    hr_at.comp_hasDerivAt (x.ofLp j) hcurve
  have hcoord : HasDerivAt (fun t : ℝ ↦ r (WithLp.toLp 2 (Function.update x.ofLp j t)) i)
      (fderiv ℝ r x (coordBasis j) i) (x.ofLp j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt (x.ofLp j) hcomp
  exact hcoord.deriv

private lemma isDefinableEuclideanFun_rPartialEntry {D : Real.OMinimalStructure} {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U)
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hr_def : D.IsDefinableEuclideanMap U r) (hr_cd : ContDiffOn ℝ 1 r U) (i j : Fin n) :
    D.IsDefinableEuclideanFun U (rPartialEntry r i j) := by
  let V : Set (Fin n → ℝ) := {w | WithLp.toLp 2 w ∈ U}
  have hV_open : IsOpen V :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.isOpen_preimage U hU_open
  have hf_def : D.IsDefinableFun V (fun w : Fin n → ℝ ↦ r (WithLp.toLp 2 w) i) :=
    Real.OMinimalStructure.isDefinableEuclideanFun_iff.mp
      ((Real.OMinimalStructure.isDefinableEuclideanMap_iff_coord.mp hr_def).2 i)
  have hpd := hf_def.partialDeriv hV_open j
  have hdom : {w ∈ V | DifferentiableAt ℝ
      (fun t : ℝ ↦ r (WithLp.toLp 2 (Function.update w j t)) i) (w j)} = V := by
    ext w
    refine ⟨fun hw ↦ hw.1, fun hwV ↦ ⟨hwV, ?_⟩⟩
    have hr_diff : DifferentiableAt ℝ r (WithLp.toLp 2 w) :=
      (hr_cd.contDiffAt (hU_open.mem_nhds hwV)).differentiableAt one_ne_zero
    let eLp := (EuclideanSpace.equiv (Fin n) ℝ).symm
    have hupd := hasDerivAt_update w j (w j)
    have heLp_single : eLp (Pi.single j (1 : ℝ)) = coordBasis j := by
      dsimp only [eLp, coordBasis]
      exact PiLp.toLp_single (p := 2) (β := fun _ : Fin n ↦ ℝ) j (1 : ℝ)
    have hcurve : HasDerivAt (fun t : ℝ ↦ WithLp.toLp 2 (Function.update w j t))
        (coordBasis j) (w j) := by
      rw [← heLp_single]
      exact eLp.hasFDerivAt.comp_hasDerivAt (w j) hupd
    have hr_at : HasFDerivAt r (fderiv ℝ r (WithLp.toLp 2 w))
        (WithLp.toLp 2 (Function.update w j (w j))) := by
      simpa only [Function.update_eq_self] using hr_diff.hasFDerivAt
    have hcoord : HasDerivAt (fun t : ℝ ↦ r (WithLp.toLp 2 (Function.update w j t)) i)
        (fderiv ℝ r (WithLp.toLp 2 w) (coordBasis j) i) (w j) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt (w j)
        (hr_at.comp_hasDerivAt (w j) hcurve)
    exact hcoord.differentiableAt
  rw [hdom] at hpd
  exact Real.OMinimalStructure.isDefinableEuclideanFun_iff.mpr
    (hpd.congr fun w _ ↦ rfl)

/-- For any `C^1` `D`-definable map `r : U → ℝ^n` on an open `D`-definable set `U`, there is a
continuous `D`-definable function `F : U → ℝ` with `1 ≤ F x` and `‖fderiv ℝ r x‖ ≤ F x` for
all `x ∈ U`. -/
theorem exists_definableEuclideanFun_fderiv_bound {D : Real.OMinimalStructure} {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U)
    (hU_def : D.IsDefinableEuclidean U)
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hr_def : D.IsDefinableEuclideanMap U r) (hr_cd : ContDiffOn ℝ 1 r U) :
    ∃ F : EuclideanSpace ℝ (Fin n) → ℝ,
      D.IsDefinableEuclideanFun U F ∧ ContinuousOn F U ∧
      ∀ x ∈ U, 1 ≤ F x ∧ ‖fderiv ℝ r x‖ ≤ F x := by
  let F : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ (∑ i : Fin n, ∑ j : Fin n, (rPartialEntry r i j x) ^ 2) + 1
  have hFrob_def : D.IsDefinableEuclideanFun U F :=
    (isDefinableEuclideanFun_sum_fin hU_def fun i ↦
      isDefinableEuclideanFun_sum_fin hU_def fun j ↦
        (isDefinableEuclideanFun_rPartialEntry hU_open hr_def hr_cd i j).mul
          (isDefinableEuclideanFun_rPartialEntry hU_open hr_def hr_cd i j) |>.congr
          fun _ _ ↦ (sq _).symm).add
      (Real.OMinimalStructure.IsDefinableEuclideanFun.const hU_def 1)
  have hFrob_cont : ContinuousOn F U := by
    refine ContinuousOn.add (continuousOn_finsetSum _ fun i _ ↦
      continuousOn_finsetSum _ fun j _ ↦ ContinuousOn.pow ?_ 2) continuousOn_const
    intro x hx
    have hcd : ContinuousAt (fun z ↦ fderiv ℝ r z (coordBasis j) i) x :=
      ((EuclideanSpace.proj i).continuous.continuousAt).comp
        ((((hr_cd.contDiffAt (hU_open.mem_nhds hx)).continuousAt_fderiv one_ne_zero).clm_apply
          continuousAt_const))
    exact hcd.continuousWithinAt.congr_of_eventuallyEq
      (Eventually.mono (nhdsWithin_le_nhds (hU_open.mem_nhds hx))
        fun z hz ↦ rPartialEntry_eq_fderiv hU_open hr_cd hz i j)
      (rPartialEntry_eq_fderiv hU_open hr_cd hx i j)
  refine ⟨F, hFrob_def, hFrob_cont, fun x hxU ↦ ?_⟩
  have hsum_nn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (rPartialEntry r i j x) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq : ‖fderiv ℝ r x‖ ^ 2 ≤ ∑ i : Fin n, ∑ j : Fin n, (rPartialEntry r i j x) ^ 2 := by
    refine (opNorm_sq_le_sum_sq (fderiv ℝ r x)).trans_eq
      (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [rPartialEntry_eq_fderiv hU_open hr_cd hxU i j]
  have hnorm_le : ‖fderiv ℝ r x‖ ≤ F x := by
    by_cases h1 : ‖fderiv ℝ r x‖ ≤ 1
    · linarith
    · have hlt : 1 < ‖fderiv ℝ r x‖ := lt_of_not_ge h1
      have hsq_le : ‖fderiv ℝ r x‖ ≤ ‖fderiv ℝ r x‖ ^ 2 := by nlinarith
      linarith
  exact ⟨by linarith, hnorm_le⟩

/-- Given a closed `D`-definable set `K ⊆ U` in an open `D`-definable set `U ⊆ ℝ^n`, a `C^1`
`D`-definable map `r : U → ℝ^n`, a positive continuous `D`-definable function `η ∈ 𝒟⁺(K)`, and
a radius `C : ℝ`, there exists `δ ∈ 𝒟⁺(ℝ^n)` with `δ < 1` such that whenever `x ∈ K`,
`‖x - z‖ ≤ C`, and `y ∈ U`, `‖y - x‖ < δ z`, both `δ z * (‖fderiv ℝ r x‖ + 1) < η x` and
`‖fderiv ℝ r y - fderiv ℝ r x‖ < η x` hold. -/
theorem exists_fderiv_uniform_minorant {D : Real.OMinimalStructure} {n : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U)
    (hU_def : D.IsDefinableEuclidean U) (hK_closed : IsClosed K)
    (hK_def : D.IsDefinableEuclidean K) (hKU : K ⊆ U)
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hr_def : D.IsDefinableEuclideanMap U r) (hr_cd : ContDiffOn ℝ 1 r U)
    {η : EuclideanSpace ℝ (Fin n) → ℝ} (hη : D.IsPosDefinableContOn K η) (C : ℝ) :
    ∃ δ : EuclideanSpace ℝ (Fin n) → ℝ,
      D.IsPosDefinableContOn Set.univ δ ∧
      (∀ x, δ x < 1) ∧
      ∀ z, ∀ x ∈ K, ‖x - z‖ ≤ C →
        δ z * (‖fderiv ℝ r x‖ + 1) < η x ∧
        ∀ y ∈ U, ‖y - x‖ < δ z → ‖fderiv ℝ r y - fderiv ℝ r x‖ < η x := by
  classical
  let FrobSq : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ ∑ i : Fin n, ∑ j : Fin n, (rPartialEntry r i j x) ^ 2
  have hFrob_def : D.IsDefinableEuclideanFun U FrobSq :=
    isDefinableEuclideanFun_sum_fin hU_def fun i ↦
      isDefinableEuclideanFun_sum_fin hU_def fun j ↦
        (isDefinableEuclideanFun_rPartialEntry hU_open hr_def hr_cd i j).mul
          (isDefinableEuclideanFun_rPartialEntry hU_open hr_def hr_cd i j) |>.congr
          fun _ _ ↦ (sq _).symm
  have hFrob_cont : ContinuousOn FrobSq U := by
    refine continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦ ?_
    refine ContinuousOn.pow ?_ 2
    intro x hx
    have hcd : ContinuousAt (fun z ↦ fderiv ℝ r z (coordBasis j) i) x :=
      ((EuclideanSpace.proj i).continuous.continuousAt).comp
        ((((hr_cd.contDiffAt (hU_open.mem_nhds hx)).continuousAt_fderiv one_ne_zero).clm_apply
          continuousAt_const))
    exact hcd.continuousWithinAt.congr_of_eventuallyEq
      (Eventually.mono (nhdsWithin_le_nhds (hU_open.mem_nhds hx))
        fun z hz ↦ rPartialEntry_eq_fderiv hU_open hr_cd hz i j)
      (rPartialEntry_eq_fderiv hU_open hr_cd hx i j)
  let DiffFrobSq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x y ↦ ∑ i : Fin n, ∑ j : Fin n, (rPartialEntry r i j y - rPartialEntry r i j x) ^ 2
  have hUU : D.IsDefinableEuclidean {p : EuclideanSpace ℝ (Fin (n + n)) |
      WithLp.toLp 2 (Real.OMinimalStructure.splitLeft p.ofLp) ∈ U ∧
      WithLp.toLp 2 (Real.OMinimalStructure.splitRight p.ofLp) ∈ U} := by
    rw [Real.OMinimalStructure.isDefinableEuclidean_iff]
    exact (Real.OMinimalStructure.isDefinableEuclidean_iff.mp hU_def).preimage_splitLeft.inter
      (Real.OMinimalStructure.isDefinableEuclidean_iff.mp hU_def).preimage_splitRight
  have hpL : D.IsDefinableEuclideanMap
      {p : EuclideanSpace ℝ (Fin (n + n)) |
        WithLp.toLp 2 (Real.OMinimalStructure.splitLeft p.ofLp) ∈ U ∧
        WithLp.toLp 2 (Real.OMinimalStructure.splitRight p.ofLp) ∈ U}
      (fun p ↦ WithLp.toLp 2 (Real.OMinimalStructure.splitLeft p.ofLp)) :=
    Real.OMinimalStructure.IsDefinableEuclideanMap.of_coord hUU fun i ↦
      (Real.OMinimalStructure.IsDefinableEuclideanFun.coord hUU (Fin.castAdd n i)).congr
        fun _ _ ↦ rfl
  have hpR : D.IsDefinableEuclideanMap
      {p : EuclideanSpace ℝ (Fin (n + n)) |
        WithLp.toLp 2 (Real.OMinimalStructure.splitLeft p.ofLp) ∈ U ∧
        WithLp.toLp 2 (Real.OMinimalStructure.splitRight p.ofLp) ∈ U}
      (fun p ↦ WithLp.toLp 2 (Real.OMinimalStructure.splitRight p.ofLp)) :=
    Real.OMinimalStructure.IsDefinableEuclideanMap.of_coord hUU fun i ↦
      (Real.OMinimalStructure.IsDefinableEuclideanFun.coord hUU (Fin.natAdd n i)).congr
        fun _ _ ↦ rfl
  have hDiff_def : D.IsDefinableEuclideanFun
      {p : EuclideanSpace ℝ (Fin (n + n)) |
        WithLp.toLp 2 (Real.OMinimalStructure.splitLeft p.ofLp) ∈ U ∧
        WithLp.toLp 2 (Real.OMinimalStructure.splitRight p.ofLp) ∈ U}
      (fun p ↦ DiffFrobSq (WithLp.toLp 2 (Real.OMinimalStructure.splitLeft p.ofLp))
        (WithLp.toLp 2 (Real.OMinimalStructure.splitRight p.ofLp))) :=
    isDefinableEuclideanFun_sum_fin hUU fun i ↦
      isDefinableEuclideanFun_sum_fin hUU fun j ↦ by
        have hEntry := isDefinableEuclideanFun_rPartialEntry hU_open hr_def hr_cd i j
        have h1 := hEntry.comp hpR fun _ hp ↦ hp.2
        have h2 := hEntry.comp hpL fun _ hp ↦ hp.1
        exact ((h1.sub h2).mul (h1.sub h2)).congr fun _ _ ↦ (sq _).symm
  let G : Set (Fin (n + 1) → ℝ) := {u |
    WithLp.toLp 2 (Fin.init u) ∈ K ∧ 1 ≤ u (Fin.last n) ∧
      ∀ y : EuclideanSpace ℝ (Fin n), y ∈ U →
        u (Fin.last n) * ‖y - WithLp.toLp 2 (Fin.init u)‖ < 1 →
        DiffFrobSq (WithLp.toLp 2 (Fin.init u)) y < (η (WithLp.toLp 2 (Fin.init u))) ^ 2}
  have hG_def : D.IsDefinable G := by
    let hu3 := Real.OMinimalStructure.IsDefinableEuclidean.univ D ((n + 1) + n)
    let xMap : EuclideanSpace ℝ (Fin ((n + 1) + n)) → EuclideanSpace ℝ (Fin n) :=
      fun w ↦ WithLp.toLp 2 (Fin.init (Real.OMinimalStructure.splitLeft w.ofLp))
    let yMap : EuclideanSpace ℝ (Fin ((n + 1) + n)) → EuclideanSpace ℝ (Fin n) :=
      fun w ↦ WithLp.toLp 2 (Real.OMinimalStructure.splitRight w.ofLp)
    let sMap : EuclideanSpace ℝ (Fin ((n + 1) + n)) → ℝ :=
      fun w ↦ w (Fin.castAdd n (Fin.last n))
    have hxMap : D.IsDefinableEuclideanMap Set.univ xMap :=
      Real.OMinimalStructure.IsDefinableEuclideanMap.of_coord hu3 fun i ↦
        (Real.OMinimalStructure.IsDefinableEuclideanFun.coord hu3
          (Fin.castAdd n i.castSucc)).congr fun _ _ ↦ rfl
    have hyMap : D.IsDefinableEuclideanMap Set.univ yMap :=
      Real.OMinimalStructure.IsDefinableEuclideanMap.of_coord hu3 fun i ↦
        (Real.OMinimalStructure.IsDefinableEuclideanFun.coord hu3 (Fin.natAdd (n + 1) i)).congr
          fun _ _ ↦ rfl
    have hsMap : D.IsDefinableEuclideanFun Set.univ sMap :=
      Real.OMinimalStructure.IsDefinableEuclideanFun.coord hu3 (Fin.castAdd n (Fin.last n))
    have hxy_dom : D.IsDefinableEuclidean {w : EuclideanSpace ℝ (Fin ((n + 1) + n)) |
        xMap w ∈ K ∧ yMap w ∈ U} := by
      have h1 := (Real.OMinimalStructure.isDefinableEuclidean_iff.mp
        (Real.OMinimalStructure.IsDefinableEuclidean.preimage hxMap hK_def)).inter
        (Real.OMinimalStructure.isDefinableEuclidean_iff.mp
          (Real.OMinimalStructure.IsDefinableEuclidean.preimage hyMap hU_def))
      exact Real.OMinimalStructure.isDefinableEuclidean_iff.mpr <|
        h1.of_eq (Set.ext fun w ↦ by simp)
    have hcond1 : D.IsDefinableEuclidean {w : EuclideanSpace ℝ (Fin ((n + 1) + n)) |
        xMap w ∈ K ∧ yMap w ∈ U ∧ sMap w * ‖yMap w - xMap w‖ < 1} := by
      have h1 := (Real.OMinimalStructure.isDefinableEuclidean_iff.mp hxy_dom).inter
        (Real.OMinimalStructure.isDefinableEuclidean_iff.mp
          (Real.OMinimalStructure.IsDefinableEuclidean.lt_fun
            (hsMap.mul (hyMap.sub hxMap).norm)
            (Real.OMinimalStructure.IsDefinableEuclideanFun.const hu3 1)))
      exact Real.OMinimalStructure.isDefinableEuclidean_iff.mpr <|
        h1.of_eq (Set.ext fun w ↦ by simp [and_assoc])
    let pairMap : EuclideanSpace ℝ (Fin ((n + 1) + n)) → EuclideanSpace ℝ (Fin (n + n)) :=
      fun w ↦ WithLp.toLp 2 (Fin.append (xMap w).ofLp (yMap w).ofLp)
    have hpair : D.IsDefinableEuclideanMap Set.univ pairMap :=
      Real.OMinimalStructure.IsDefinableEuclideanMap.of_coord hu3 fun k ↦
        Fin.addCases
          (fun i ↦ (Real.OMinimalStructure.IsDefinableEuclideanFun.coord hu3
            (Fin.castAdd n i.castSucc)).congr fun w _ ↦ by
            change w.ofLp (Fin.castAdd n i.castSucc) = (pairMap w).ofLp (Fin.castAdd n i)
            dsimp only [pairMap, xMap]
            rw [WithLp.ofLp_toLp, Fin.append_left]
            rfl)
          (fun j ↦ (Real.OMinimalStructure.IsDefinableEuclideanFun.coord hu3
            (Fin.natAdd (n + 1) j)).congr fun w _ ↦ by
            dsimp only [pairMap, yMap]
            rw [WithLp.ofLp_toLp, Fin.append_right]
            rfl) k
    have hpair_maps : Set.MapsTo pairMap
        {w : EuclideanSpace ℝ (Fin ((n + 1) + n)) |
          xMap w ∈ K ∧ yMap w ∈ U ∧ sMap w * ‖yMap w - xMap w‖ < 1}
        {p : EuclideanSpace ℝ (Fin (n + n)) |
          WithLp.toLp 2 (Real.OMinimalStructure.splitLeft p.ofLp) ∈ U ∧
          WithLp.toLp 2 (Real.OMinimalStructure.splitRight p.ofLp) ∈ U} := fun w hw ↦ by
      simp [pairMap, Real.OMinimalStructure.splitLeft_append,
        Real.OMinimalStructure.splitRight_append, hKU hw.1, hw.2.1]
    have hDiff_w : D.IsDefinableEuclideanFun
        {w : EuclideanSpace ℝ (Fin ((n + 1) + n)) |
          xMap w ∈ K ∧ yMap w ∈ U ∧ sMap w * ‖yMap w - xMap w‖ < 1}
        (fun w ↦ DiffFrobSq (xMap w) (yMap w)) :=
      (hDiff_def.comp (hpair.mono hcond1 (Set.subset_univ _)) hpair_maps).congr fun w _ ↦ by
        simp [pairMap, Real.OMinimalStructure.splitLeft_append,
          Real.OMinimalStructure.splitRight_append]
    have hη_w : D.IsDefinableEuclideanFun
        {w : EuclideanSpace ℝ (Fin ((n + 1) + n)) |
          xMap w ∈ K ∧ yMap w ∈ U ∧ sMap w * ‖yMap w - xMap w‖ < 1}
        (fun w ↦ (η (xMap w)) ^ 2) := by
      have hηx := hη.isDefinableEuclideanFun.comp (hxMap.mono hcond1 (Set.subset_univ _))
        fun _ hw ↦ hw.1
      exact (hηx.mul hηx).congr fun _ _ ↦ (sq _).symm
    have hlt_w := Real.OMinimalStructure.IsDefinableEuclidean.lt_fun hDiff_w hη_w
    have hbody : D.IsDefinable {w : Fin ((n + 1) + n) → ℝ |
        (WithLp.toLp 2 (Fin.init (Real.OMinimalStructure.splitLeft w)) ∈ K ∧
          WithLp.toLp 2 (Real.OMinimalStructure.splitRight w) ∈ U ∧
          w (Fin.castAdd n (Fin.last n)) *
            ‖WithLp.toLp 2 (Real.OMinimalStructure.splitRight w) -
              WithLp.toLp 2 (Fin.init (Real.OMinimalStructure.splitLeft w))‖ < 1) →
          DiffFrobSq (WithLp.toLp 2 (Fin.init (Real.OMinimalStructure.splitLeft w)))
            (WithLp.toLp 2 (Real.OMinimalStructure.splitRight w)) <
              (η (WithLp.toLp 2 (Fin.init (Real.OMinimalStructure.splitLeft w)))) ^ 2} := by
      refine ((Real.OMinimalStructure.isDefinableEuclidean_iff.mp hcond1).compl.union
        (Real.OMinimalStructure.isDefinableEuclidean_iff.mp hlt_w)).of_eq (Set.ext fun w ↦ ?_)
      simp only [mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff, xMap, yMap, sMap]
      tauto
    have hforall := hbody.forall_append
    have hK_init : D.IsDefinable {u : Fin (n + 1) → ℝ | WithLp.toLp 2 (Fin.init u) ∈ K} :=
      (Real.OMinimalStructure.isDefinableEuclidean_iff.mp hK_def).preimage_coord Fin.castSucc
    have hs1 : D.IsDefinable {u : Fin (n + 1) → ℝ | 1 ≤ u (Fin.last n)} :=
      Real.OMinimalStructure.IsDefinable.const_le_coord D 1 (Fin.last n)
    refine (hK_init.inter (hs1.inter hforall)).of_eq (Set.ext fun u ↦ ?_)
    simp only [G, mem_inter_iff, mem_ofPred_eq, Real.OMinimalStructure.splitLeft_append,
      Real.OMinimalStructure.splitRight_append, Fin.append_left]
    refine and_congr_right fun huK ↦ and_congr_right fun _ ↦ ?_
    refine ⟨fun h y hyU hlt ↦ ?_, fun h y hy ↦ h (WithLp.toLp 2 y) hy.2.1 hy.2.2⟩
    simpa only [WithLp.toLp_ofLp] using h y.ofLp ⟨huK, by simpa using hyU, by simpa using hlt⟩
  have hfib_loc : ∀ x₀ ∈ K, ∃ r₀ > 0, ∃ M₀ ≥ (1 : ℝ),
      ∀ x ∈ K, ‖x - x₀‖ < r₀ →
        (∃ s : ℝ, Fin.snoc x.ofLp s ∈ G) ∧
        BddBelow {s : ℝ | Fin.snoc x.ofLp s ∈ G} ∧
        (∀ s, Fin.snoc x.ofLp s ∈ G → 1 ≤ s) ∧
        Fin.snoc x.ofLp M₀ ∈ G := by
    intro x₀ hx₀K
    have hη_at : ContinuousWithinAt η K x₀ := hη.continuousOn x₀ hx₀K
    obtain ⟨ρη, hρη_pos, hρη⟩ :=
      Metric.continuousWithinAt_iff.mp hη_at (η x₀ / 2) (half_pos (hη.pos hx₀K))
    have hη_lower : ∀ x ∈ K, ‖x - x₀‖ < ρη → η x₀ / 2 < η x := fun x hxK hxx₀ ↦ by
      have hd : dist x x₀ < ρη := by rwa [dist_eq_norm]
      have hdist := hρη hxK hd
      rw [Real.dist_eq, abs_lt] at hdist
      linarith
    by_cases hn0 : n = 0
    · subst hn0
      refine ⟨ρη, hρη_pos, 1, le_rfl, fun x hxK hxx₀ ↦ ?_⟩
      have hM₀_mem : Fin.snoc x.ofLp (1 : ℝ) ∈ G := by
        simp only [G, mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last, WithLp.toLp_ofLp]
        refine ⟨hxK, le_rfl, fun y _ _ ↦ ?_⟩
        have hdiff0 : DiffFrobSq x y = 0 := by simp [DiffFrobSq]
        rw [hdiff0]
        exact sq_pos_of_pos (hη.pos hxK)
      exact ⟨⟨1, hM₀_mem⟩, ⟨1, fun s hs ↦ by simpa only [Fin.snoc_last] using hs.2.1⟩,
        fun s hs ↦ by simpa only [Fin.snoc_last] using hs.2.1, hM₀_mem⟩
    have : NeZero n := ⟨hn0⟩
    have hcont_fd : ContinuousAt (fderiv ℝ r) x₀ :=
      (hr_cd.contDiffAt (hU_open.mem_nhds (hKU hx₀K))).continuousAt_fderiv one_ne_zero
    have hcont_entry : ∀ i j : Fin n, ContinuousAt (rPartialEntry r i j) x₀ := fun i j ↦ by
      have h1 : ContinuousAt (fun z ↦ fderiv ℝ r z (coordBasis j) i) x₀ :=
        ((EuclideanSpace.proj i).continuous.continuousAt).comp
          (hcont_fd.clm_apply continuousAt_const)
      exact h1.congr (Eventually.mono (hU_open.mem_nhds (hKU hx₀K))
        fun z hz ↦ (rPartialEntry_eq_fderiv hU_open hr_cd hz i j).symm)
    let η₀ : ℝ := (η x₀ / 2) / ((n : ℝ) + 1)
    have hη₀_pos : 0 < η₀ := div_pos (half_pos (hη.pos hx₀K)) (by positivity)
    have hδij : ∀ i j : Fin n, ∃ ρ > 0,
        ∀ z, ‖z - x₀‖ < ρ → |rPartialEntry r i j z - rPartialEntry r i j x₀| < η₀ / 2 :=
      fun i j ↦ by
        obtain ⟨ρ, hρ_pos, hρ⟩ :=
          Metric.continuousAt_iff.mp (hcont_entry i j) (η₀ / 2) (half_pos hη₀_pos)
        exact ⟨ρ, hρ_pos, fun z hz ↦ by
          simpa only [Real.dist_eq, Real.norm_eq_abs, dist_eq_norm] using
            hρ (by simpa [dist_eq_norm] using hz)⟩
    choose ρij hρij_pos hρij using hδij
    let ρmin : ℝ := (Finset.univ : Finset (Fin n × Fin n)).inf' Finset.univ_nonempty
      fun p ↦ ρij p.1 p.2
    have hρmin_pos : 0 < ρmin :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun p _ ↦ hρij_pos p.1 p.2
    let r₀ : ℝ := min (min (ρη / 2) (1 / 2)) (ρmin / 2)
    have hr₀_pos : 0 < r₀ := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
    let M₀ : ℝ := max 1 (1 / r₀)
    refine ⟨r₀, hr₀_pos, M₀, le_max_left 1 (1 / r₀), fun x hxK hxx₀ ↦ ?_⟩
    have hxρη : ‖x - x₀‖ < ρη :=
      hxx₀.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (by linarith)))
    have hηx_gt : η x₀ / 2 < η x := hη_lower x hxK hxρη
    have hM₀_mem : Fin.snoc x.ofLp M₀ ∈ G := by
      simp only [G, mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last, WithLp.toLp_ofLp]
      refine ⟨hxK, le_max_left 1 (1 / r₀), fun y _ hmul ↦ ?_⟩
      have hyx : ‖y - x‖ < r₀ := by
        have h1 : 1 / r₀ ≤ M₀ := le_max_right 1 (1 / r₀)
        have hlt1 : (1 / r₀) * ‖y - x‖ < 1 :=
          (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans_lt hmul
        rwa [one_div_mul_eq_div, div_lt_one hr₀_pos] at hlt1
      have h2r₀ : 2 * r₀ ≤ ρmin := by linarith [min_le_right (min (ρη / 2) (1 / 2)) (ρmin / 2)]
      have hxρ : ∀ i j : Fin n, ‖x - x₀‖ < ρij i j := fun i j ↦ by
        have hle := Finset.inf'_le (fun p : Fin n × Fin n ↦ ρij p.1 p.2) (Finset.mem_univ (i, j))
        linarith [hr₀_pos, h2r₀, hle, hxx₀]
      have hyρ : ∀ i j : Fin n, ‖y - x₀‖ < ρij i j := fun i j ↦ by
        have htri : ‖y - x₀‖ ≤ ‖y - x‖ + ‖x - x₀‖ := by
          simpa only [sub_add_sub_cancel] using norm_add_le (y - x) (x - x₀)
        have hlt2 : ‖y - x₀‖ < 2 * r₀ := by linarith
        exact hlt2.trans_le (h2r₀.trans (Finset.inf'_le (fun p : Fin n × Fin n ↦ ρij p.1 p.2)
          (Finset.mem_univ (i, j))))
      have hdiff_ij : ∀ i j : Fin n, |rPartialEntry r i j y - rPartialEntry r i j x| < η₀ :=
        fun i j ↦ by
          have htri : |rPartialEntry r i j y - rPartialEntry r i j x| ≤
              |rPartialEntry r i j y - rPartialEntry r i j x₀| +
              |rPartialEntry r i j x - rPartialEntry r i j x₀| := by
            have := abs_sub_le (rPartialEntry r i j y) (rPartialEntry r i j x₀)
              (rPartialEntry r i j x)
            rwa [abs_sub_comm (rPartialEntry r i j x₀) (rPartialEntry r i j x)] at this
          linarith [hρij i j y (hyρ i j), hρij i j x (hxρ i j)]
      have hsq_ij : ∀ i j : Fin n, (rPartialEntry r i j y - rPartialEntry r i j x) ^ 2 < η₀ ^ 2 :=
        fun i j ↦ by
          have ha : |rPartialEntry r i j y - rPartialEntry r i j x| ^ 2 < η₀ ^ 2 :=
            pow_lt_pow_left₀ (hdiff_ij i j) (abs_nonneg _) (by decide)
          rwa [sq_abs] at ha
      have hsum_lt : DiffFrobSq x y < ∑ _i : Fin n, ∑ _j : Fin n, η₀ ^ 2 :=
        Finset.sum_lt_sum (fun i _ ↦ (Finset.sum_le_sum fun j _ ↦ (hsq_ij i j).le))
          ⟨0, Finset.mem_univ 0, Finset.sum_lt_sum (fun j _ ↦ (hsq_ij 0 j).le)
            ⟨0, Finset.mem_univ 0, hsq_ij 0 0⟩⟩
      have hconst : (∑ _i : Fin n, ∑ _j : Fin n, η₀ ^ 2) < (η x₀ / 2) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have hpos1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hlt1 : (n : ℝ) * η₀ < η x₀ / 2 := by
          dsimp only [η₀]
          rw [mul_div_assoc', div_lt_iff₀ hpos1]
          nlinarith [half_pos (hη.pos hx₀K)]
        have hsq_lt : ((n : ℝ) * η₀) ^ 2 < (η x₀ / 2) ^ 2 :=
          pow_lt_pow_left₀ hlt1 (by positivity) (by decide)
        nlinarith [sq_nonneg ((n : ℝ) * η₀)]
      have hsq_η : (η x₀ / 2) ^ 2 < (η x) ^ 2 :=
        pow_lt_pow_left₀ hηx_gt (half_pos (hη.pos hx₀K)).le (by decide)
      exact hsum_lt.trans (hconst.trans hsq_η)
    exact ⟨⟨M₀, hM₀_mem⟩, ⟨1, fun s hs ↦ by simpa only [Fin.snoc_last] using hs.2.1⟩,
      fun s hs ↦ by simpa only [Fin.snoc_last] using hs.2.1, hM₀_mem⟩
  let μFun : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ sInf {s : ℝ | Fin.snoc x.ofLp s ∈ G}
  have hμ_def : D.IsDefinableEuclideanFun K μFun := by
    rw [Real.OMinimalStructure.isDefinableEuclideanFun_iff]
    refine (Real.OMinimalStructure.IsDefinableFun.sInf_snoc
      (Real.OMinimalStructure.isDefinableEuclidean_iff.mp hK_def) hG_def ?_ ?_).congr
      fun _ _ ↦ rfl
    · intro x hx
      obtain ⟨r₀, hr₀, _, _, h⟩ := hfib_loc (WithLp.toLp 2 x) hx
      obtain ⟨⟨s, hs⟩, _, _, _⟩ := h (WithLp.toLp 2 x) hx (by simpa using hr₀)
      exact ⟨s, by simpa using hs⟩
    · intro x hx
      obtain ⟨r₀, hr₀, _, _, h⟩ := hfib_loc (WithLp.toLp 2 x) hx
      obtain ⟨_, hbdd, _, _⟩ := h (WithLp.toLp 2 x) hx (by simpa using hr₀)
      exact hbdd
  let f_ctrl : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ min (η x / (FrobSq x + 2)) ((μFun x + 1)⁻¹)
  have hf_ctrl_def : D.IsDefinableEuclideanFun K f_ctrl :=
    (hη.isDefinableEuclideanFun.div
      ((hFrob_def.mono hK_def hKU).add
        (Real.OMinimalStructure.IsDefinableEuclideanFun.const hK_def 2))
      fun x _ ↦ by
        have hnn : 0 ≤ FrobSq x :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        positivity).min
      ((hμ_def.add (Real.OMinimalStructure.IsDefinableEuclideanFun.const hK_def 1)).inv
        fun x hx ↦ by
          obtain ⟨r₀, hr₀, _, _, h⟩ := hfib_loc x hx
          obtain ⟨hne, _, h1, _⟩ := h x hx (by simpa using hr₀)
          have hge1 : 1 ≤ μFun x := le_csInf hne h1
          linarith)
  have hf_ctrl_loc : ∀ x₀ ∈ K, ∃ r₀ > 0, ∃ c > 0, ∀ z ∈ K, ‖z - x₀‖ < r₀ → c ≤ f_ctrl z := by
    intro x₀ hx₀
    obtain ⟨r₁, hr₁_pos, M₀, hM₀_ge1, hloc1⟩ := hfib_loc x₀ hx₀
    have hcont_at : ContinuousAt FrobSq x₀ :=
      (hFrob_cont x₀ (hKU hx₀)).continuousAt (hU_open.mem_nhds (hKU hx₀))
    obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.continuousAt_iff.mp hcont_at 1 zero_lt_one
    obtain ⟨r₃, hr₃_pos, hr₃⟩ :=
      Metric.continuousWithinAt_iff.mp (hη.continuousOn x₀ hx₀) (η x₀ / 2) (half_pos (hη.pos hx₀))
    let r₀ := min (min r₁ r₂) r₃
    let c := min ((η x₀ / 2) / (FrobSq x₀ + 3)) ((M₀ + 1)⁻¹)
    have hc_pos : 0 < c := by
      have hFnn : 0 ≤ FrobSq x₀ :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hη_pos := hη.pos hx₀
      exact lt_min (by positivity) (by positivity)
    refine ⟨r₀, lt_min (lt_min hr₁_pos hr₂_pos) hr₃_pos, c, hc_pos, fun z hzK hzx₀ ↦ ?_⟩
    have hzr₁ : ‖z - x₀‖ < r₁ := hzx₀.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hzr₂ : dist z x₀ < r₂ := by
      rw [dist_eq_norm]
      exact hzx₀.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hzr₃ : dist z x₀ < r₃ := by
      rw [dist_eq_norm]
      exact hzx₀.trans_le (min_le_right _ _)
    have hF_le : FrobSq z ≤ FrobSq x₀ + 1 := by
      have hdist := hr₂ hzr₂
      rw [Real.dist_eq, abs_lt] at hdist
      linarith
    have hη_ge : η x₀ / 2 ≤ η z := by
      have hdist := hr₃ hzK hzr₃
      rw [Real.dist_eq, abs_lt] at hdist
      linarith
    have hFnn : 0 ≤ FrobSq z :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h1 : (η x₀ / 2) / (FrobSq x₀ + 3) ≤ η z / (FrobSq z + 2) :=
      div_le_div₀ (by linarith [hη.pos hx₀]) hη_ge (by positivity) (by linarith)
    obtain ⟨_, hbdd, _, hM₀z⟩ := hloc1 z hzK hzr₁
    have hμ_le : μFun z ≤ M₀ := csInf_le hbdd hM₀z
    have hμ1_pos : 0 < μFun z + 1 := by
      have hge1 : 1 ≤ μFun z := le_csInf ⟨M₀, hM₀z⟩ fun s hs ↦ by
        simpa only [Fin.snoc_last] using hs.2.1
      linarith
    have h2 : (M₀ + 1)⁻¹ ≤ (μFun z + 1)⁻¹ :=
      inv_anti₀ hμ1_pos (by linarith)
    exact min_le_min h1 h2
  obtain ⟨δ, hδ, hδ_lt1, _, hδ_lt⟩ := exists_posDefinableContOn_univ_lt_on_closedBall
    hK_closed hK_def hf_ctrl_def hf_ctrl_loc C
  refine ⟨δ, hδ, hδ_lt1, fun z x hxK hxz ↦ ⟨?_, fun y hyU hyx ↦ ?_⟩⟩
  · have hlt := hδ_lt z x hxK hxz
    have h1 : δ z < η x / (FrobSq x + 2) := hlt.trans_le (min_le_left _ _)
    have hsq : ‖fderiv ℝ r x‖ ^ 2 ≤ FrobSq x := by
      have hle := opNorm_sq_le_sum_sq (fderiv ℝ r x)
      refine hle.trans_eq (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [rPartialEntry_eq_fderiv hU_open hr_cd (hKU hxK) i j]
    have hFnn : 0 ≤ FrobSq x :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hnorm_le : ‖fderiv ℝ r x‖ ≤ FrobSq x + 1 := by
      by_cases h1le : ‖fderiv ℝ r x‖ ≤ 1
      · linarith
      · have hgt : 1 < ‖fderiv ℝ r x‖ := lt_of_not_ge h1le
        have hle2 : ‖fderiv ℝ r x‖ ≤ ‖fderiv ℝ r x‖ ^ 2 := by nlinarith
        linarith
    have hpos : 0 < FrobSq x + 2 := by positivity
    calc
      δ z * (‖fderiv ℝ r x‖ + 1)
          ≤ δ z * (FrobSq x + 2) :=
            mul_le_mul_of_nonneg_left (by linarith) (hδ.nonneg (Set.mem_univ z))
      _ < (η x / (FrobSq x + 2)) * (FrobSq x + 2) :=
            mul_lt_mul_of_pos_right h1 hpos
      _ = η x := by field_simp [hpos.ne']
  · have hlt := hδ_lt z x hxK hxz
    have h2 : δ z < (μFun x + 1)⁻¹ := hlt.trans_le (min_le_right _ _)
    obtain ⟨r₀, hr₀, _, _, h⟩ := hfib_loc x hxK
    obtain ⟨hne, hbdd, _, _⟩ := h x hxK (by simpa using hr₀)
    have hμ_lt : sInf {s : ℝ | Fin.snoc x.ofLp s ∈ G} < μFun x + 1 := by
      change μFun x < μFun x + 1; linarith
    obtain ⟨s, hsG, hs_lt⟩ := (csInf_lt_iff hbdd hne).mp hμ_lt
    have hs_pos : 0 < s :=
      lt_of_lt_of_le zero_lt_one (by simpa only [Fin.snoc_last] using hsG.2.1)
    have hmul_lt : s * ‖y - x‖ < 1 := by
      have hnorm_lt : ‖y - x‖ < (μFun x + 1)⁻¹ := hyx.trans h2
      have hge1 : 1 ≤ μFun x :=
        le_csInf hne fun s' hs' ↦ by simpa only [Fin.snoc_last] using hs'.2.1
      calc
        s * ‖y - x‖ < (μFun x + 1) * (μFun x + 1)⁻¹ := by
          by_cases hy0 : ‖y - x‖ = 0
          · rw [hy0, mul_zero]; positivity
          · exact mul_lt_mul'' hs_lt hnorm_lt hs_pos.le (norm_nonneg _)
        _ = 1 := mul_inv_cancel₀ (by linarith)
    have hDiff_lt : DiffFrobSq x y < (η x) ^ 2 := by
      simp only [G, mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last, WithLp.toLp_ofLp] at hsG
      exact hsG.2.2 y hyU hmul_lt
    have hsq : ‖fderiv ℝ r y - fderiv ℝ r x‖ ^ 2 ≤ DiffFrobSq x y := by
      have hle := opNorm_sq_le_sum_sq (fderiv ℝ r y - fderiv ℝ r x)
      refine hle.trans_eq (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
      simp only [sub_apply, PiLp.sub_apply]
      rw [rPartialEntry_eq_fderiv hU_open hr_cd hyU i j,
        rPartialEntry_eq_fderiv hU_open hr_cd (hKU hxK) i j]
    have hsq_lt : ‖fderiv ℝ r y - fderiv ℝ r x‖ ^ 2 < (η x) ^ 2 := hsq.trans_lt hDiff_lt
    have hηx_nn : 0 ≤ η x := hη.nonneg hxK
    nlinarith [norm_nonneg (fderiv ℝ r y - fderiv ℝ r x)]

end Papers.arxiv_2403_03164
