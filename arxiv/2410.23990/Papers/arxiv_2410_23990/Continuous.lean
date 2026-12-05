module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Stefan Kuhlmann, Timm Oertel, and Robert Weismantel, "Sparse Approximation in Lattices and
Semigroups", arXiv:2410.23990, https://arxiv.org/abs/2410.23990v3 (Mathematical Programming,
DOI: 10.1007/s10107-026-02340-6). Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Order.Filter.Defs
public import Papers.arxiv_2410_23990.Defs

import PaperLib.AlgebraicGeometry.Real.ConicCaratheodory
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact

/-!
# Continuous Setting and Unboundedness for $k < m$

Formalizes the Section 1 continuous-setting and sparsity-threshold remarks of Kuhlmann, Oertel,
and Weismantel, *Sparse Approximation in Lattices and Semigroups* (`arXiv:2410.23990`):

1. When $k \ge m$, $\mathrm{app}_{\R^n, k, \Vert\cdot\Vert}(A) = 0$ (for full row rank $A$) via
   an invertible $m \times m$ submatrix, and
   $\mathrm{app}_{\R_{\ge 0}^n, k, \Vert\cdot\Vert}(A) = 0$ via Carathéodory's theorem.
2. When $k < m$ and $A \in \Z^{m \times n}$ has full row rank, for every norm on $\R^m$ and every
   domain $X \in \{\R^n, \R_{\ge 0}^n, \Z^n, \Z_{\ge 0}^n\}$, there exists a ray
   $t \mapsto t b_0 \in A \cdot X$ along which $\mathrm{appAt}$ diverges linearly to $+\infty$,
   so the approximation error set is unbounded above.

## Main declarations

* `nonnegRealSet`: the nonnegative real orthant $\R_{\ge 0}^n$.
* `app_realMatrix_eq_zero_of_le`, `app_real_eq_zero_of_le`: $\mathrm{app}_{\R^n, k, N}(A) = 0$
  for $k \ge m$.
* `app_nonnegRealMatrix_eq_zero_of_le`, `app_nonnegReal_eq_zero_of_le`:
  $\mathrm{app}_{\R_{\ge 0}^n, k, N}(A) = 0$ for $k \ge m$.
* `tendsto_appAt_realMatrix_of_lt`, `not_bddAbove_app_realMatrix_of_lt`,
  `tendsto_appAt_nonnegRealMatrix_of_lt`, `not_bddAbove_app_nonnegRealMatrix_of_lt`,
  `tendsto_appAt_real_of_lt`, `not_bddAbove_app_real_of_lt`,
  `tendsto_appAt_nonnegReal_of_lt`, `not_bddAbove_app_nonnegReal_of_lt`,
  `tendsto_appAt_intLattice_of_lt`, `not_bddAbove_app_intLattice_of_lt`,
  `tendsto_appAt_intSemigroup_of_lt`, `not_bddAbove_app_intSemigroup_of_lt`:
  unboundedness and divergence to $+\infty$ for $k < m$.
* `continuous_section1_witness`: unconditional joint-hypothesis witness for Section 1.

## Source correspondence

Section 1 (`Introduction`, lines 98–106) of
`sparse_approximation2.tex`.

## Formalization Notes

None.
-/

public section

open Matrix Set Filter
open scoped Polynomial

namespace Papers.arxiv_2410_23990

/-! ### 1. Nonnegative real orthant and exactness for $k \ge m$ -/

section ContinuousExact

/-- The nonnegative orthant `ℝ_{\ge 0}^n ⊆ ℝ^n`. -/
@[expose] def nonnegRealSet (n : ℕ) : Set (Fin n → ℝ) := {x | ∀ i, 0 ≤ x i}

lemma nonnegRealSet_def (n : ℕ) : nonnegRealSet n = {x | ∀ i, 0 ≤ x i} := Eq.refl _

@[simp] lemma mem_nonnegRealSet {n : ℕ} {x : Fin n → ℝ} :
    x ∈ nonnegRealSet n ↔ ∀ i, 0 ≤ x i := Iff.rfl

lemma zero_mem_nonnegRealSet (n : ℕ) : (0 : Fin n → ℝ) ∈ nonnegRealSet n := fun _ ↦ le_rfl

private lemma mulVec_extend_real {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (s : Fin r ↪ Fin n) (x : Fin r → ℝ) :
    A *ᵥ Function.extend s x (0 : Fin n → ℝ) = A.submatrix id s *ᵥ x := by
  classical
  ext i; simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
  rw [← Finset.sum_subset (s₁ := Finset.univ.image s) (Finset.subset_univ _)]
  · rw [Finset.sum_image (fun a _ b _ h ↦ s.injective h)]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [s.injective.extend_apply]
  · intro j _ hj
    have hnot : ¬ ∃ l : Fin r, s l = j := fun ⟨l, hl⟩ ↦
      hj (hl ▸ Finset.mem_image_of_mem s (Finset.mem_univ l))
    rw [Function.extend_apply' x (0 : Fin n → ℝ) j hnot, Pi.zero_apply, mul_zero]

private lemma mulVec_eq_sum_col {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    A *ᵥ x = ∑ j : Fin n, x j • A.col j := by
  ext i; simp [Matrix.mulVec, dotProduct, mul_comm]

/-- For a real matrix `A ∈ ℝ^{m × n}` of full row rank and `k ≥ m`,
`app_{ℝ^n, k, N}(A) = 0` for every nonnegative functional `N` with `N 0 = 0`. -/
theorem app_realMatrix_eq_zero_of_le {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : A.rank = m) (hmk : m ≤ k) (N : (Fin m → ℝ) → ℝ)
    (hN_nonneg : ∀ v, 0 ≤ N v) (hN0 : N 0 = 0) :
    app Set.univ k N A = 0 := by
  have hspan : Submodule.span ℝ (Set.range A.col) = ⊤ := by
    rw [← Matrix.range_mulVecLin, LinearMap.range_eq_top, Matrix.coe_mulVecLin,
      Matrix.mulVec_surjective_iff_rank_eq_card, Fintype.card_fin]
    exact hA
  obtain ⟨κ, f, hf_inj, hsp, hli⟩ := exists_linearIndependent' ℝ A.col
  have hsp_top : Submodule.span ℝ (Set.range (A.col ∘ f)) = ⊤ := by rwa [hsp]
  have hfin_κ : Fintype κ := Fintype.ofInjective f hf_inj
  have hcard : Fintype.card κ = m := by
    let b : Module.Basis κ ℝ (Fin m → ℝ) := Module.Basis.mk hli hsp_top.ge
    have hfin := Module.finrank_eq_card_basis b
    rw [Module.finrank_fin_fun] at hfin; exact hfin.symm
  let e : Fin m ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  let s : Fin m ↪ Fin n := ⟨f ∘ e, hf_inj.comp e.injective⟩
  have hu : IsUnit (A.submatrix id s) :=
    Matrix.linearIndependent_col_iff_isUnit.mp (hli.comp e e.injective)
  have hdet : IsUnit (A.submatrix id s).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hat_zero : ∀ b : Fin m → ℝ, appAt Set.univ k N A b = 0 := fun b ↦ by
    let u : Fin m → ℝ := (A.submatrix id s)⁻¹ *ᵥ b
    let x : Fin n → ℝ := Function.extend s u (0 : Fin n → ℝ)
    have hAx : A *ᵥ x = b := by
      rw [mulVec_extend_real, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
        Matrix.one_mulVec]
    have hsupp : supportCard x ≤ k := (supportCard_extend_le s u).trans hmk
    have hbdd : BddBelow {r : ℝ | ∃ y ∈ (Set.univ : Set (Fin n → ℝ)),
        supportCard y ≤ k ∧ r = N (A *ᵥ y - b)} := ⟨0, fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ hN_nonneg _⟩
    have hle0 : appAt Set.univ k N A b ≤ 0 := by
      rw [appAt_def]
      refine (csInf_le hbdd ⟨x, Set.mem_univ x, hsupp, rfl⟩).trans ?_
      rw [hAx, sub_self, hN0]
    have hge0 : 0 ≤ appAt Set.univ k N A b := by
      rw [appAt_def]
      exact Real.sInf_nonneg (by rintro _ ⟨_, _, _, rfl⟩; exact hN_nonneg _)
    exact le_antisymm hle0 hge0
  rw [app_def]
  refine le_antisymm ?_ (Real.sSup_nonneg (by rintro _ ⟨b, _, rfl⟩; rw [hat_zero b]))
  refine csSup_le ⟨appAt Set.univ k N A 0,
      ⟨0, ⟨0, Set.mem_univ 0, mulVec_zero _⟩, rfl⟩⟩ ?_
  rintro _ ⟨b, _, rfl⟩; exact (hat_zero b).le

/-- Continuous exactness for integer full-row-rank matrices over `ℝ^n` when `k ≥ m`. -/
theorem app_real_eq_zero_of_le {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (hA : HasFullRowRank A) (hmk : m ≤ k) (N : (Fin m → ℝ) → ℝ)
    (hN_nonneg : ∀ v, 0 ≤ N v) (hN0 : N 0 = 0) :
    app Set.univ k N (intMatCast A) = 0 :=
  app_realMatrix_eq_zero_of_le (intMatCast A) hA hmk N hN_nonneg hN0

/-- By Carathéodory's theorem, for any real matrix `A ∈ ℝ^{m × n}` and `k ≥ m`,
`app_{ℝ_{\ge 0}^n, k, N}(A) = 0` for every nonnegative functional `N` with `N 0 = 0`. -/
theorem app_nonnegRealMatrix_eq_zero_of_le {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hmk : m ≤ k) (N : (Fin m → ℝ) → ℝ) (hN_nonneg : ∀ v, 0 ≤ N v) (hN0 : N 0 = 0) :
    app (nonnegRealSet n) k N A = 0 := by
  have hat_zero : ∀ b ∈ (fun x ↦ A *ᵥ x) '' nonnegRealSet n,
      appAt (nonnegRealSet n) k N A b = 0 := by
    rintro b ⟨y, hy, rfl⟩
    have hb_cone : A *ᵥ y ∈ PointedCone.hull ℝ (Set.range A.col) := by
      rw [mulVec_eq_sum_col]
      exact Submodule.sum_mem _ fun j _ ↦
        PointedCone.smul_mem _ (hy j) (PointedCone.subset_hull ⟨j, rfl⟩)
    obtain ⟨r, hr_le, c, v, hc_pos, hv_mem, hv_li, hsum⟩ :=
      PointedCone.exists_linearIndependent_pos_sum_of_mem_hull hb_cone
    have hr_m : r ≤ m := hr_le.trans_eq (Module.finrank_fin_fun ℝ)
    choose j hj using hv_mem
    let s : Fin r ↪ Fin n := ⟨j, fun a₁ a₂ h ↦ hv_li.injective (by rw [← hj a₁, ← hj a₂, h])⟩
    let x : Fin n → ℝ := Function.extend s c (0 : Fin n → ℝ)
    have hx_mem : x ∈ nonnegRealSet n := fun i ↦ by
      classical
      by_cases hi : ∃ a : Fin r, s a = i
      · obtain ⟨a, rfl⟩ := hi
        change Function.extend s c (0 : Fin n → ℝ) (s a) ≥ 0
        rw [s.injective.extend_apply]; exact (hc_pos a).le
      · change Function.extend s c (0 : Fin n → ℝ) i ≥ 0
        rw [Function.extend_apply' c (0 : Fin n → ℝ) i hi, Pi.zero_apply]
    have hx_supp : supportCard x ≤ k := (supportCard_extend_le s c).trans (hr_m.trans hmk)
    have hAx : A *ᵥ x = A *ᵥ y := by
      rw [mulVec_extend_real, mulVec_eq_sum_col]
      calc ∑ a : Fin r, c a • (A.submatrix id s).col a
          = ∑ a : Fin r, c a • v a :=
            Finset.sum_congr rfl fun a _ ↦ congrArg (c a • ·) (by
              ext i; exact congr_fun (hj a) i)
        _ = A *ᵥ y := hsum
    have hbdd : BddBelow {r : ℝ | ∃ z ∈ nonnegRealSet n,
        supportCard z ≤ k ∧ r = N (A *ᵥ z - A *ᵥ y)} :=
      ⟨0, fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ hN_nonneg _⟩
    have hle0 : appAt (nonnegRealSet n) k N A (A *ᵥ y) ≤ 0 := by
      rw [appAt_def]
      refine (csInf_le hbdd ⟨x, hx_mem, hx_supp, rfl⟩).trans ?_
      rw [hAx, sub_self, hN0]
    have hge0 : 0 ≤ appAt (nonnegRealSet n) k N A (A *ᵥ y) := by
      rw [appAt_def]
      exact Real.sInf_nonneg (by rintro _ ⟨_, _, _, rfl⟩; exact hN_nonneg _)
    exact le_antisymm hle0 hge0
  rw [app_def]
  refine le_antisymm ?_ (Real.sSup_nonneg (by rintro _ ⟨b, hb, rfl⟩; rw [hat_zero b hb]))
  refine csSup_le ⟨appAt (nonnegRealSet n) k N A 0,
      ⟨0, ⟨0, zero_mem_nonnegRealSet n, mulVec_zero _⟩, rfl⟩⟩ ?_
  rintro _ ⟨b, hb, rfl⟩; exact (hat_zero b hb).le

/-- Continuous exactness for integer matrices over `ℝ_{\ge 0}^n` when `k ≥ m`. -/
theorem app_nonnegReal_eq_zero_of_le {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (hmk : m ≤ k) (N : (Fin m → ℝ) → ℝ) (hN_nonneg : ∀ v, 0 ≤ N v) (hN0 : N 0 = 0) :
    app (nonnegRealSet n) k N (intMatCast A) = 0 :=
  app_nonnegRealMatrix_eq_zero_of_le (intMatCast A) hmk N hN_nonneg hN0

end ContinuousExact

/-! ### 2. Unboundedness and divergence to $+\infty$ for $k < m$ -/

section SubspaceDivergence

private lemma exists_pos_mul_norm_le_of_norm_axioms {m : ℕ} (hm : 0 < m)
    (N : (Fin m → ℝ) → ℝ) (hN_pos : ∀ v, v ≠ 0 → 0 < N v)
    (hN_smul : ∀ (c : ℝ) v, N (c • v) = |c| * N v)
    (hN_tri : ∀ u v, N (u + v) ≤ N u + N v) :
    ∃ c > 0, ∀ v : Fin m → ℝ, c * ‖v‖ ≤ N v := by
  let C : ℝ := ∑ i : Fin m, N (Pi.single i (1 : ℝ))
  have hN0 : N 0 = 0 := by simpa using hN_smul 0 0
  have hsum_tri : ∀ (s : Finset (Fin m)) (g : Fin m → Fin m → ℝ),
      N (∑ i ∈ s, g i) ≤ ∑ i ∈ s, N (g i) := by
    classical
    intro s g
    induction s using Finset.induction with
    | empty => simp [hN0]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (hN_tri _ _).trans (add_le_add le_rfl ih)
  have hN_upper : ∀ v : Fin m → ℝ, N v ≤ C * ‖v‖ := fun v ↦ by
    have hv_eq : v = ∑ i : Fin m, v i • Pi.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    calc N v = N (∑ i : Fin m, v i • Pi.single i (1 : ℝ)) := congrArg N hv_eq
      _ ≤ ∑ i : Fin m, N (v i • Pi.single i (1 : ℝ)) := hsum_tri _ _
      _ = ∑ i : Fin m, |v i| * N (Pi.single i (1 : ℝ)) :=
          Finset.sum_congr rfl fun i _ ↦ hN_smul (v i) _
      _ ≤ ∑ i : Fin m, ‖v‖ * N (Pi.single i (1 : ℝ)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hi : |v i| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v i
          have hnn : 0 ≤ N (Pi.single i (1 : ℝ)) := (hN_pos _ (by
            intro h0; have := congr_fun h0 i; simp at this)).le
          exact mul_le_mul_of_nonneg_right hi hnn
      _ = C * ‖v‖ := by rw [← Finset.mul_sum, mul_comm]
  have hN_cont : Continuous N := by
    rw [Metric.continuous_iff]
    intro u ε hε
    refine ⟨ε / (C + 1), div_pos hε (by
      have hC_nn : 0 ≤ C := Finset.sum_nonneg fun i _ ↦
        (hN_pos _ (fun h0 ↦ by have := congr_fun h0 i; simp at this)).le
      linarith), fun v hv ↦ ?_⟩
    have hC_nn : 0 ≤ C := Finset.sum_nonneg fun i _ ↦
      (hN_pos _ (fun h0 ↦ by have := congr_fun h0 i; simp at this)).le
    have h1 : N v - N u ≤ C * ‖v - u‖ := by
      have := hN_tri u (v - u)
      rw [add_sub_cancel] at this
      linarith [hN_upper (v - u)]
    have h2 : N u - N v ≤ C * ‖v - u‖ := by
      have htri := hN_tri v (u - v)
      rw [add_sub_cancel] at htri
      have hu := hN_upper (u - v)
      rw [norm_sub_rev] at hu
      linarith
    rw [Real.dist_eq, abs_lt]
    rw [dist_eq_norm] at hv
    have hC_lt : C * ‖v - u‖ < ε := by
      have hle : C * ‖v - u‖ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hv.le hC_nn
      have hlt : C * (ε / (C + 1)) < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
        nlinarith
      exact hle.trans_lt hlt
    constructor <;> linarith
  have hs_ne : (Metric.sphere (0 : Fin m → ℝ) 1).Nonempty :=
    ⟨Pi.single ⟨0, hm⟩ (1 : ℝ), by simp [Pi.norm_single]⟩
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ :=
    (isCompact_sphere (0 : Fin m → ℝ) 1).exists_isMinOn hs_ne hN_cont.continuousOn
  have hu₀_norm : ‖u₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu₀_mem
  have hu₀_ne : u₀ ≠ 0 := fun h ↦ by simp [h] at hu₀_norm
  have hc_pos : 0 < N u₀ := hN_pos u₀ hu₀_ne
  refine ⟨N u₀, hc_pos, fun v ↦ ?_⟩
  by_cases hv : v = 0
  · subst hv; rw [norm_zero, mul_zero, hN0]
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u : Fin m → ℝ := (‖v‖⁻¹ : ℝ) • v
    have hu_mem : u ∈ Metric.sphere (0 : Fin m → ℝ) 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ hv_pos.ne']
    have hmin : N u₀ ≤ N u := hu₀_min hu_mem
    have hNu : N u = ‖v‖⁻¹ * N v := by
      dsimp only [u]; rw [hN_smul, abs_inv, abs_of_pos hv_pos]
    rw [hNu] at hmin
    calc N u₀ * ‖v‖ ≤ (‖v‖⁻¹ * N v) * ‖v‖ := mul_le_mul_of_nonneg_right hmin hv_pos.le
      _ = N v := by rw [mul_right_comm, inv_mul_cancel₀ hv_pos.ne', one_mul]

private lemma exists_submatrix_det_ne_zero_of_rank_eq {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : A.rank = m) :
    ∃ s₀ : Fin m ↪ Fin n, (A.submatrix id s₀).det ≠ 0 := by
  have hspan : Submodule.span ℝ (Set.range A.col) = ⊤ := by
    rw [← Matrix.range_mulVecLin, LinearMap.range_eq_top, Matrix.coe_mulVecLin,
      Matrix.mulVec_surjective_iff_rank_eq_card, Fintype.card_fin]
    exact hA
  obtain ⟨κ, f, hf_inj, hsp, hli⟩ := exists_linearIndependent' ℝ A.col
  have hsp_top : Submodule.span ℝ (Set.range (A.col ∘ f)) = ⊤ := by rwa [hsp]
  have hfin_κ : Fintype κ := Fintype.ofInjective f hf_inj
  have hcard : Fintype.card κ = m := by
    let b : Module.Basis κ ℝ (Fin m → ℝ) := Module.Basis.mk hli hsp_top.ge
    have hfin := Module.finrank_eq_card_basis b
    rw [Module.finrank_fin_fun] at hfin; exact hfin.symm
  let e : Fin m ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  let s₀ : Fin m ↪ Fin n := ⟨f ∘ e, hf_inj.comp e.injective⟩
  have hu : IsUnit (A.submatrix id s₀) :=
    Matrix.linearIndependent_col_iff_isUnit.mp (hli.comp e e.injective)
  exact ⟨s₀, ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero⟩

private lemma exists_ray_lower_bound_of_lt {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : A.rank = m) (hk : k < m) (N : (Fin m → ℝ) → ℝ)
    (hN_pos : ∀ v, v ≠ 0 → 0 < N v) (hN_smul : ∀ (c : ℝ) v, N (c • v) = |c| * N v)
    (hN_tri : ∀ u v, N (u + v) ≤ N u + N v) :
    ∃ (y₀ : Fin n → ℕ) (c : ℝ), 0 < c ∧
      ∀ (t : ℕ) (x : Fin n → ℝ), supportCard x ≤ k →
        (t : ℝ) * c ≤ N (A *ᵥ x - (t : ℝ) • (A *ᵥ natVecCast y₀)) := by
  classical
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le k) hk
  obtain ⟨cN, hcN_pos, hcN_le⟩ :=
    exists_pos_mul_norm_le_of_norm_axioms hm N hN_pos hN_smul hN_tri
  obtain ⟨s₀, hs₀_det⟩ := exists_submatrix_det_ne_zero_of_rank_eq A hA
  let B : Matrix (Fin m) (Fin m) ℝ := A.submatrix id s₀
  have hspan_s₀ : Submodule.span ℝ (Set.range fun i : Fin m ↦ A.col (s₀ i)) = ⊤ := by
    rw [← top_le_iff]; intro v _
    have hB_unit : IsUnit B.det := isUnit_iff_ne_zero.mpr hs₀_det
    let w : Fin m → ℝ := B⁻¹ *ᵥ v
    have hBw : B *ᵥ w = v := by
      dsimp only [w]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hB_unit, Matrix.one_mulVec]
    have hsum : v = ∑ i : Fin m, w i • A.col (s₀ i) := by
      rw [← hBw]; ext r; simp [B, Matrix.mulVec, dotProduct, mul_comm]
    rw [hsum]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let S : Finset (Finset (Fin n)) := Finset.univ.filter fun I : Finset (Fin n) ↦ I.card ≤ k
  let W : Finset (Fin n) → Submodule ℝ (Fin m → ℝ) :=
    fun I ↦ Submodule.span ℝ (Set.range fun j : I ↦ A.col j.1)
  have hW_lt : ∀ I ∈ S, W I < ⊤ := fun I hI ↦ by
    have hI_card : I.card ≤ k := (Finset.mem_filter.mp hI).2
    have hfin_lt : Module.finrank ℝ (W I) < Module.finrank ℝ (Fin m → ℝ) := by
      have h1 : Module.finrank ℝ (W I) ≤
          (Set.range fun j : I ↦ A.col j.1).toFinset.card :=
        finrank_span_le_card _
      have h2 : (Set.range fun j : I ↦ A.col j.1).toFinset.card ≤ Fintype.card I := by
        simpa [Set.toFinset_range] using
          (Finset.card_image_le (s := (Finset.univ : Finset I)) (f := fun j : I ↦ A.col j.1))
      have h3 : Fintype.card I = I.card := Fintype.card_coe I
      rw [Module.finrank_fin_fun]; omega
    exact lt_of_le_of_ne le_top fun htop ↦ by
      rw [htop, finrank_top] at hfin_lt; exact lt_irrefl _ hfin_lt
  have hex_ker : ∀ I : S, ∃ f : (Fin m → ℝ) →ₗ[ℝ] ℝ, f ≠ 0 ∧ W I.1 ≤ LinearMap.ker f :=
    fun I ↦ Submodule.exists_le_ker_of_lt_top (W I.1) (hW_lt I.1 I.2)
  choose f hf_ne hf_ker using hex_ker
  let P : S → ℝ[X] :=
    fun I ↦ ∑ i : Fin m, Polynomial.C (f I (A.col (s₀ i))) * Polynomial.X ^ i.val
  have hP_ne : ∀ I : S, P I ≠ 0 := fun I ↦ by
    have hex_i : ∃ i₀ : Fin m, f I (A.col (s₀ i₀)) ≠ 0 := by
      by_contra hno; push Not at hno
      apply hf_ne I
      apply LinearMap.ext; intro v
      have hv : v ∈ Submodule.span ℝ (Set.range fun i : Fin m ↦ A.col (s₀ i)) :=
        hspan_s₀ ▸ Submodule.mem_top
      refine Submodule.span_induction (p := fun x _ ↦ f I x = 0) ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨i, rfl⟩; exact hno i
      · simp
      · intro x y _ _ hx hy; simp [hx, hy]
      · intro a x _ hx; simp [hx]
    obtain ⟨i₀, hi₀⟩ := hex_i
    intro hP0
    have hcoeff : (P I).coeff i₀.val = f I (A.col (s₀ i₀)) := by
      dsimp only [P]
      rw [← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply]
      rw [Finset.sum_eq_single i₀]
      · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
      · intro i _ hne
        rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (Fin.val_ne_of_ne hne).symm]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    rw [hP0, Polynomial.coeff_zero] at hcoeff
    exact hi₀ hcoeff.symm
  let bad : Set ℝ := ⋃ I : S, ((P I).roots.toFinset : Set ℝ)
  have hbad_fin : bad.Finite := Set.finite_iUnion fun I ↦ Finset.finite_toSet _
  have hnat_bad : {T : ℕ | (T : ℝ) ∈ bad}.Finite :=
    hbad_fin.preimage (Nat.cast_injective.injOn)
  have hex_T : ∃ T : ℕ, (T : ℝ) ∉ bad :=
    ((Set.infinite_univ : (Set.univ : Set ℕ).Infinite).sdiff hnat_bad).nonempty.imp
      fun _ h ↦ h.2
  obtain ⟨T, hT_not⟩ := hex_T
  let y₀ : Fin n → ℕ := ∑ i : Fin m, Pi.single (s₀ i) (T ^ i.val)
  let b₀ : Fin m → ℝ := A *ᵥ natVecCast y₀
  have hb₀_eq : b₀ = ∑ i : Fin m, (T : ℝ) ^ i.val • A.col (s₀ i) := by
    dsimp only [b₀]
    rw [mulVec_eq_sum_col]
    ext r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, natVecCast_apply, y₀,
      Pi.single_apply, Nat.cast_sum]
    have hsum1 : ∑ j : Fin n,
        (∑ i : Fin m, ((if j = s₀ i then T ^ i.val else 0 : ℕ) : ℝ)) * A.col j r =
        ∑ j : Fin n, ∑ i : Fin m,
          ((if j = s₀ i then T ^ i.val else 0 : ℕ) : ℝ) * A.col j r :=
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_mul _ _ _
    rw [hsum1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single (s₀ i)]
    · simp
    · intro j _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ (s₀ i)) h
  have hb₀_notMem : ∀ I ∈ S, b₀ ∉ W I := fun I hI hb_mem ↦ by
    have hf0 : f ⟨I, hI⟩ b₀ = 0 := LinearMap.mem_ker.mp (hf_ker ⟨I, hI⟩ hb_mem)
    have heval : (P ⟨I, hI⟩).eval (T : ℝ) = f ⟨I, hI⟩ b₀ := by
      dsimp only [P]
      rw [← Polynomial.coe_evalRingHom, map_sum, hb₀_eq, map_sum]
      simp only [Polynomial.coe_evalRingHom]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        map_smul, smul_eq_mul]
      rw [mul_comm]
    have hroot : (T : ℝ) ∈ (P ⟨I, hI⟩).roots :=
      (Polynomial.mem_roots (hP_ne ⟨I, hI⟩)).mpr (heval.trans hf0)
    exact hT_not (Set.mem_iUnion.mpr ⟨⟨I, hI⟩, Multiset.mem_toFinset.mpr hroot⟩)
  let U : Set (Fin m → ℝ) := ⋃ I ∈ S, (W I : Set (Fin m → ℝ))
  have hU_closed : IsClosed U :=
    isClosed_biUnion_finset fun I _ ↦ (W I).isClosed_of_finiteDimensional
  have hb₀_not_U : b₀ ∉ U := fun hb_U ↦ by
    rcases Set.mem_iUnion₂.mp hb_U with ⟨I, hI, hb_mem⟩
    exact hb₀_notMem I hI hb_mem
  have hb₀_not_closure : b₀ ∉ closure U := by rwa [hU_closed.closure_eq]
  rw [Metric.mem_closure_iff] at hb₀_not_closure
  push Not at hb₀_not_closure
  obtain ⟨δ, hδ_pos, hδ_le⟩ := hb₀_not_closure
  refine ⟨y₀, cN * δ, mul_pos hcN_pos hδ_pos, fun t x hx_supp ↦ ?_⟩
  by_cases ht0 : t = 0
  · subst ht0; simp only [Nat.cast_zero, zero_mul, zero_smul, sub_zero]
    by_cases hAx0 : A *ᵥ x = 0
    · rw [hAx0]; simpa using (hN_smul 0 0).ge
    · exact (hN_pos _ hAx0).le
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ht0
  let I : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ x j ≠ 0
  have hI_S : I ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rwa [supportCard_def] at hx_supp⟩
  have hAx_W : A *ᵥ x ∈ W I := by
    rw [mulVec_eq_sum_col, ← Finset.sum_subset (s₁ := I) (Finset.subset_univ _)]
    · refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
    · intro j _ hj
      have hj0 : x j = 0 := by
        by_contra hne; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
      rw [hj0, zero_smul]
  let w : Fin m → ℝ := (t : ℝ)⁻¹ • (A *ᵥ x)
  have hw_U : w ∈ U := Set.mem_iUnion₂.mpr ⟨I, hI_S, (W I).smul_mem _ hAx_W⟩
  have hdist : δ ≤ ‖w - b₀‖ := by
    simpa [dist_eq_norm, norm_sub_rev] using hδ_le w hw_U
  have hNw : cN * δ ≤ N (w - b₀) :=
    (mul_le_mul_of_nonneg_left hdist hcN_pos.le).trans (hcN_le (w - b₀))
  have hrew : A *ᵥ x - (t : ℝ) • b₀ = (t : ℝ) • (w - b₀) := by
    dsimp only [w]; rw [smul_sub, smul_inv_smul₀ ht_pos.ne']
  rw [show A *ᵥ natVecCast y₀ = b₀ from rfl, hrew, hN_smul, abs_of_pos ht_pos]
  calc (t : ℝ) * (cN * δ) ≤ (t : ℝ) * N (w - b₀) := mul_le_mul_of_nonneg_left hNw ht_pos.le

private lemma divergence_of_ray_in_domain {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : A.rank = m) (hk : k < m) (N : (Fin m → ℝ) → ℝ)
    (hN_pos : ∀ v, v ≠ 0 → 0 < N v) (hN_smul : ∀ (c : ℝ) v, N (c • v) = |c| * N v)
    (hN_tri : ∀ u v, N (u + v) ≤ N u + N v) (X : Set (Fin n → ℝ)) (h0 : (0 : Fin n → ℝ) ∈ X)
    (hray : ∀ (y₀ : Fin n → ℕ) (t : ℕ), natVecCast (fun j ↦ t * y₀ j) ∈ X) :
    ∃ (b₀ : Fin m → ℝ) (c : ℝ), 0 < c ∧
      (∃ y₀ : Fin n → ℕ, b₀ = A *ᵥ natVecCast y₀) ∧
      b₀ ∈ (fun x ↦ A *ᵥ x) '' nonnegRealSet n ∧
      (∀ t : ℕ, (t : ℝ) • b₀ ∈ (fun x ↦ A *ᵥ x) '' X) ∧
      (∀ t : ℕ, (t : ℝ) * c ≤ appAt X k N A ((t : ℝ) • b₀)) ∧
      Filter.Tendsto (fun t : ℕ ↦ appAt X k N A ((t : ℝ) • b₀))
        Filter.atTop Filter.atTop ∧
      ¬ BddAbove {r : ℝ | ∃ b ∈ (fun x ↦ A *ᵥ x) '' X, r = appAt X k N A b} := by
  obtain ⟨y₀, c, hc_pos, hlow⟩ :=
    exists_ray_lower_bound_of_lt A hA hk N hN_pos hN_smul hN_tri
  let b₀ : Fin m → ℝ := A *ᵥ natVecCast y₀
  have hmem_ray : ∀ t : ℕ, (t : ℝ) • b₀ ∈ (fun x ↦ A *ᵥ x) '' X := fun t ↦ by
    refine ⟨natVecCast (fun j ↦ t * y₀ j), hray y₀ t, ?_⟩
    have hvec : natVecCast (fun j ↦ t * y₀ j) = (t : ℝ) • natVecCast y₀ := by
      ext j; simp [natVecCast_apply, Nat.cast_mul]
    dsimp only
    rw [hvec, Matrix.mulVec_smul]
  have happ_ge : ∀ t : ℕ, (t : ℝ) * c ≤ appAt X k N A ((t : ℝ) • b₀) := fun t ↦ by
    have hN0 : N 0 = 0 := by simpa using hN_smul 0 0
    have hN_nn : ∀ v, 0 ≤ N v := fun v ↦ by
      by_cases hv : v = 0
      · rw [hv, hN0]
      · exact (hN_pos v hv).le
    rw [appAt_def]
    refine le_csInf ⟨N (A *ᵥ 0 - (t : ℝ) • b₀),
        ⟨0, h0, by simp, rfl⟩⟩ ?_
    rintro r ⟨x, _, hx_supp, rfl⟩
    exact hlow t x hx_supp
  have htend : Filter.Tendsto (fun t : ℕ ↦ appAt X k N A ((t : ℝ) • b₀))
      Filter.atTop Filter.atTop := by
    have htend_lin : Filter.Tendsto (fun t : ℕ ↦ (t : ℝ) * c) Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_mul_const' hc_pos tendsto_natCast_atTop_atTop
    exact Filter.tendsto_atTop_mono happ_ge htend_lin
  have hnbdd : ¬ BddAbove {r : ℝ | ∃ b ∈ (fun x ↦ A *ᵥ x) '' X,
      r = appAt X k N A b} := by
    rintro ⟨M, hM⟩
    rw [Filter.tendsto_atTop] at htend
    obtain ⟨t, ht⟩ := (htend (M + 1)).exists
    have hle : appAt X k N A ((t : ℝ) • b₀) ≤ M :=
      hM ⟨(t : ℝ) • b₀, hmem_ray t, rfl⟩
    linarith
  exact ⟨b₀, c, hc_pos, ⟨y₀, rfl⟩,
    ⟨natVecCast y₀, fun j ↦ Nat.cast_nonneg (y₀ j), rfl⟩,
    hmem_ray, happ_ge, htend, hnbdd⟩

/-- For `k < m`, real full row rank `A`, and any norm `N` on `ℝ^m`, `appAt ℝ^n k N A` diverges
to `+∞` along a ray in `A · ℝ_{\ge 0}^n ⊆ A · ℝ^n` and the error set is unbounded above. -/
theorem tendsto_appAt_realMatrix_of_lt {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : A.rank = m) (hk : k < m) (N : (Fin m → ℝ) → ℝ)
    (hN_pos : ∀ v, v ≠ 0 → 0 < N v) (hN_smul : ∀ (c : ℝ) v, N (c • v) = |c| * N v)
    (hN_tri : ∀ u v, N (u + v) ≤ N u + N v) :
    ∃ b₀ ∈ (fun x ↦ A *ᵥ x) '' nonnegRealSet n,
      Filter.Tendsto (fun t : ℕ ↦ appAt Set.univ k N A ((t : ℝ) • b₀))
        Filter.atTop Filter.atTop ∧
      ¬ BddAbove {r : ℝ | ∃ b ∈ (fun x ↦ A *ᵥ x) '' Set.univ,
        r = appAt Set.univ k N A b} := by
  obtain ⟨b₀, _, _, _, hb₀, _, _, htend, hnbdd⟩ := divergence_of_ray_in_domain A hA hk N hN_pos
    hN_smul hN_tri Set.univ (Set.mem_univ 0) (fun _ _ ↦ Set.mem_univ _)
  exact ⟨b₀, hb₀, htend, hnbdd⟩

/-- Unboundedness over `ℝ^n` for real matrices when `k < m`. -/
theorem not_bddAbove_app_realMatrix_of_lt {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : A.rank = m) (hk : k < m) (N : (Fin m → ℝ) → ℝ)
    (hN_pos : ∀ v, v ≠ 0 → 0 < N v) (hN_smul : ∀ (c : ℝ) v, N (c • v) = |c| * N v)
    (hN_tri : ∀ u v, N (u + v) ≤ N u + N v) :
    ¬ BddAbove {r : ℝ | ∃ b ∈ (fun x ↦ A *ᵥ x) '' Set.univ,
      r = appAt Set.univ k N A b} :=
  (tendsto_appAt_realMatrix_of_lt A hA hk N hN_pos hN_smul hN_tri).choose_spec.2.2

/-- For `k < m`, real full row rank `A`, and any norm `N` on `ℝ^m`, `appAt ℝ_{\ge 0}^n k N A`
diverges to `+∞` along a ray in `A · ℝ_{\ge 0}^n` and is unbounded above. -/
theorem tendsto_appAt_nonnegRealMatrix_of_lt {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : A.rank = m) (hk : k < m) (N : (Fin m → ℝ) → ℝ)
    (hN_pos : ∀ v, v ≠ 0 → 0 < N v) (hN_smul : ∀ (c : ℝ) v, N (c • v) = |c| * N v)
    (hN_tri : ∀ u v, N (u + v) ≤ N u + N v) :
    ∃ b₀ ∈ (fun x ↦ A *ᵥ x) '' nonnegRealSet n,
      Filter.Tendsto (fun t : ℕ ↦ appAt (nonnegRealSet n) k N A ((t : ℝ) • b₀))
        Filter.atTop Filter.atTop ∧
      ¬ BddAbove {r : ℝ | ∃ b ∈ (fun x ↦ A *ᵥ x) '' nonnegRealSet n,
        r = appAt (nonnegRealSet n) k N A b} := by
  obtain ⟨b₀, _, _, _, hb₀, _, _, htend, hnbdd⟩ := divergence_of_ray_in_domain A hA hk N hN_pos
    hN_smul hN_tri (nonnegRealSet n) (zero_mem_nonnegRealSet n)
    (fun y₀ t j ↦ Nat.cast_nonneg (t * y₀ j))
  exact ⟨b₀, hb₀, htend, hnbdd⟩

/-- Unboundedness over `ℝ_{\ge 0}^n` for real matrices when `k < m`. -/
theorem not_bddAbove_app_nonnegRealMatrix_of_lt {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : A.rank = m) (hk : k < m) (N : (Fin m → ℝ) → ℝ)
    (hN_pos : ∀ v, v ≠ 0 → 0 < N v) (hN_smul : ∀ (c : ℝ) v, N (c • v) = |c| * N v)
    (hN_tri : ∀ u v, N (u + v) ≤ N u + N v) :
    ¬ BddAbove {r : ℝ | ∃ b ∈ (fun x ↦ A *ᵥ x) '' nonnegRealSet n,
      r = appAt (nonnegRealSet n) k N A b} :=
  (tendsto_appAt_nonnegRealMatrix_of_lt A hA hk N hN_pos hN_smul hN_tri).choose_spec.2.2

/-- For `k < m`, full row rank `A`, and any norm `N` on `ℝ^m`, `appAt ℝ^n k N A` diverges
to `+∞` along a ray in `A · ℝ^n` and the error set is unbounded above. -/
theorem tendsto_appAt_real_of_lt {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (hA : HasFullRowRank A) (hk : k < m) (N : (Fin m → ℝ) → ℝ)
    (hN_pos : ∀ v, v ≠ 0 → 0 < N v) (hN_smul : ∀ (c : ℝ) v, N (c • v) = |c| * N v)
    (hN_tri : ∀ u v, N (u + v) ≤ N u + N v) :
    ∃ b₀ ∈ intSemigroup A,
      Filter.Tendsto (fun t : ℕ ↦ appAt Set.univ k N (intMatCast A) ((t : ℝ) • b₀))
        Filter.atTop Filter.atTop ∧
      ¬ BddAbove {r : ℝ | ∃ b ∈ (fun x ↦ intMatCast A *ᵥ x) '' Set.univ,
        r = appAt Set.univ k N (intMatCast A) b} := by
  obtain ⟨_, _, _, ⟨y₀, rfl⟩, _, _, _, htend, hnbdd⟩ :=
    divergence_of_ray_in_domain (intMatCast A) hA hk N hN_pos
      hN_smul hN_tri Set.univ (Set.mem_univ 0) (fun _ _ ↦ Set.mem_univ _)
  exact ⟨intMatCast A *ᵥ natVecCast y₀, ⟨y₀, rfl⟩, htend, hnbdd⟩

/-- Unboundedness over `ℝ^n` when `k < m`. -/
theorem not_bddAbove_app_real_of_lt {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (hA : HasFullRowRank A) (hk : k < m) (N : (Fin m → ℝ) → ℝ)
    (hN_pos : ∀ v, v ≠ 0 → 0 < N v) (hN_smul : ∀ (c : ℝ) v, N (c • v) = |c| * N v)
    (hN_tri : ∀ u v, N (u + v) ≤ N u + N v) :
    ¬ BddAbove {r : ℝ | ∃ b ∈ (fun x ↦ intMatCast A *ᵥ x) '' Set.univ,
      r = appAt Set.univ k N (intMatCast A) b} :=
  (tendsto_appAt_real_of_lt A hA hk N hN_pos hN_smul hN_tri).choose_spec.2.2

/-- For `k < m`, full row rank `A`, and any norm `N` on `ℝ^m`, `appAt ℝ_{\ge 0}^n k N A`
diverges to `+∞` along a ray in `A · ℝ_{\ge 0}^n` and is unbounded above. -/
theorem tendsto_appAt_nonnegReal_of_lt {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (hA : HasFullRowRank A) (hk : k < m) (N : (Fin m → ℝ) → ℝ)
    (hN_pos : ∀ v, v ≠ 0 → 0 < N v) (hN_smul : ∀ (c : ℝ) v, N (c • v) = |c| * N v)
    (hN_tri : ∀ u v, N (u + v) ≤ N u + N v) :
    ∃ b₀ ∈ intSemigroup A,
      Filter.Tendsto (fun t : ℕ ↦ appAt (nonnegRealSet n) k N (intMatCast A) ((t : ℝ) • b₀))
        Filter.atTop Filter.atTop ∧
      ¬ BddAbove {r : ℝ | ∃ b ∈ (fun x ↦ intMatCast A *ᵥ x) '' nonnegRealSet n,
        r = appAt (nonnegRealSet n) k N (intMatCast A) b} := by
  obtain ⟨_, _, _, ⟨y₀, rfl⟩, _, _, _, htend, hnbdd⟩ :=
    divergence_of_ray_in_domain (intMatCast A) hA hk N hN_pos
      hN_smul hN_tri (nonnegRealSet n) (zero_mem_nonnegRealSet n)
      (fun y₀ t j ↦ Nat.cast_nonneg (t * y₀ j))
  exact ⟨intMatCast A *ᵥ natVecCast y₀, ⟨y₀, rfl⟩, htend, hnbdd⟩

/-- Unboundedness over `ℝ_{\ge 0}^n` when `k < m`. -/
theorem not_bddAbove_app_nonnegReal_of_lt {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (hA : HasFullRowRank A) (hk : k < m) (N : (Fin m → ℝ) → ℝ)
    (hN_pos : ∀ v, v ≠ 0 → 0 < N v) (hN_smul : ∀ (c : ℝ) v, N (c • v) = |c| * N v)
    (hN_tri : ∀ u v, N (u + v) ≤ N u + N v) :
    ¬ BddAbove {r : ℝ | ∃ b ∈ (fun x ↦ intMatCast A *ᵥ x) '' nonnegRealSet n,
      r = appAt (nonnegRealSet n) k N (intMatCast A) b} :=
  (tendsto_appAt_nonnegReal_of_lt A hA hk N hN_pos hN_smul hN_tri).choose_spec.2.2

/-- For `k < m`, full row rank `A`, and any norm `N` on `ℝ^m`, `appAt ℤ^n k N A` diverges to
`+∞` along a ray in `A · ℤ^n` and is unbounded above. -/
theorem tendsto_appAt_intLattice_of_lt {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (hA : HasFullRowRank A) (hk : k < m) (N : (Fin m → ℝ) → ℝ)
    (hN_pos : ∀ v, v ≠ 0 → 0 < N v) (hN_smul : ∀ (c : ℝ) v, N (c • v) = |c| * N v)
    (hN_tri : ∀ u v, N (u + v) ≤ N u + N v) :
    ∃ b₀ ∈ intSemigroup A,
      Filter.Tendsto
        (fun t : ℕ ↦ appAt (Set.range intVecCast) k N (intMatCast A) ((t : ℝ) • b₀))
        Filter.atTop Filter.atTop ∧
      ¬ BddAbove {r : ℝ | ∃ b ∈ (fun x ↦ intMatCast A *ᵥ x) '' Set.range intVecCast,
        r = appAt (Set.range intVecCast) k N (intMatCast A) b} := by
  obtain ⟨_, _, _, ⟨y₀, rfl⟩, _, _, _, htend, hnbdd⟩ :=
    divergence_of_ray_in_domain (intMatCast A) hA hk N hN_pos
      hN_smul hN_tri (Set.range intVecCast) ⟨0, intVecCast_zero⟩
      (fun y₀ t ↦ ⟨fun j ↦ ((t * y₀ j : ℕ) : ℤ), by ext j; simp⟩)
  exact ⟨intMatCast A *ᵥ natVecCast y₀, ⟨y₀, rfl⟩, htend, hnbdd⟩

/-- Unboundedness over `ℤ^n` when `k < m`. -/
theorem not_bddAbove_app_intLattice_of_lt {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (hA : HasFullRowRank A) (hk : k < m) (N : (Fin m → ℝ) → ℝ)
    (hN_pos : ∀ v, v ≠ 0 → 0 < N v) (hN_smul : ∀ (c : ℝ) v, N (c • v) = |c| * N v)
    (hN_tri : ∀ u v, N (u + v) ≤ N u + N v) :
    ¬ BddAbove {r : ℝ | ∃ b ∈ (fun x ↦ intMatCast A *ᵥ x) '' Set.range intVecCast,
      r = appAt (Set.range intVecCast) k N (intMatCast A) b} :=
  (tendsto_appAt_intLattice_of_lt A hA hk N hN_pos hN_smul hN_tri).choose_spec.2.2

/-- For `k < m`, full row rank `A`, and any norm `N` on `ℝ^m`, `appAt ℤ_{\ge 0}^n k N A`
diverges to `+∞` along a ray in `A · ℤ_{\ge 0}^n` and is unbounded above. -/
theorem tendsto_appAt_intSemigroup_of_lt {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (hA : HasFullRowRank A) (hk : k < m) (N : (Fin m → ℝ) → ℝ)
    (hN_pos : ∀ v, v ≠ 0 → 0 < N v) (hN_smul : ∀ (c : ℝ) v, N (c • v) = |c| * N v)
    (hN_tri : ∀ u v, N (u + v) ≤ N u + N v) :
    ∃ b₀ ∈ intSemigroup A,
      Filter.Tendsto
        (fun t : ℕ ↦ appAt (Set.range natVecCast) k N (intMatCast A) ((t : ℝ) • b₀))
        Filter.atTop Filter.atTop ∧
      ¬ BddAbove {r : ℝ | ∃ b ∈ (fun x ↦ intMatCast A *ᵥ x) '' Set.range natVecCast,
        r = appAt (Set.range natVecCast) k N (intMatCast A) b} := by
  obtain ⟨_, _, _, ⟨y₀, rfl⟩, _, _, _, htend, hnbdd⟩ :=
    divergence_of_ray_in_domain (intMatCast A) hA hk N hN_pos
      hN_smul hN_tri (Set.range natVecCast) ⟨0, natVecCast_zero⟩
      (fun y₀ t ↦ ⟨fun j ↦ t * y₀ j, rfl⟩)
  exact ⟨intMatCast A *ᵥ natVecCast y₀, ⟨y₀, rfl⟩, htend, hnbdd⟩

/-- Unboundedness over `ℤ_{\ge 0}^n` when `k < m`. -/
theorem not_bddAbove_app_intSemigroup_of_lt {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (hA : HasFullRowRank A) (hk : k < m) (N : (Fin m → ℝ) → ℝ)
    (hN_pos : ∀ v, v ≠ 0 → 0 < N v) (hN_smul : ∀ (c : ℝ) v, N (c • v) = |c| * N v)
    (hN_tri : ∀ u v, N (u + v) ≤ N u + N v) :
    ¬ BddAbove {r : ℝ | ∃ b ∈ (fun x ↦ intMatCast A *ᵥ x) '' Set.range natVecCast,
      r = appAt (Set.range natVecCast) k N (intMatCast A) b} :=
  (tendsto_appAt_intSemigroup_of_lt A hA hk N hN_pos hN_smul hN_tri).choose_spec.2.2

/-- Unconditional non-degenerate witness showing that the Section 1 hypotheses (`HasFullRowRank A`,
norm axioms for `linfNorm`, `m ≤ k` for `k = 2`, and `k < m` for `k = 1`) are jointly satisfiable
for `m = 2`, `n = 3`, and `A = ![![1, 0, 1], ![0, 1, 1]]`. -/
theorem continuous_section1_witness :
    let A : Matrix (Fin 2) (Fin 3) ℤ := Matrix.of ![![1, 0, 1], ![0, 1, 1]]
    let N : (Fin 2 → ℝ) → ℝ := linfNorm
    HasFullRowRank A ∧ (∀ v, 0 ≤ N v) ∧ N 0 = 0 ∧ (∀ v, v ≠ 0 → 0 < N v) ∧
      (∀ (c : ℝ) v, N (c • v) = |c| * N v) ∧ (∀ u v, N (u + v) ≤ N u + N v) ∧
      (2 : ℕ) ≤ 2 ∧ (1 : ℕ) < 2 := by
  dsimp only
  refine ⟨?_, linfNorm_nonneg, linfNorm_zero, ?_, linfNorm_smul, linfNorm_add_le, le_rfl,
    Nat.one_lt_two⟩
  · rw [hasFullRowRank_iff_exists_det_ne_zero]
    refine ⟨Fin.castAddEmb 1, ?_⟩
    decide
  · intro v hv
    exact lt_of_le_of_ne (linfNorm_nonneg v) (Ne.symm (mt linfNorm_eq_zero_iff.mp hv))

end SubspaceDivergence

end Papers.arxiv_2410_23990

end
