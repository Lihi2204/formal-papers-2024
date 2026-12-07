module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clotilde Djuikem, Julien Arino,
   "Transmission of multiple pathogens across species", arXiv:2405.20264 (v2),
   https://arxiv.org/abs/2405.20264, DOI: https://doi.org/10.1007/s11538-025-01469-3.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20264.DFEJacobian
public import PaperLib.LinearAlgebra.Matrix.MMatrixInverse
public import PaperLib.Analysis.ODE.LocalStability
public import PaperLib.Analysis.ODE.PlanarEquilibrium

import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.Analysis.ODE.SpectralInstability
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local Asymptotic Stability and Instability of the DFE (Lemma 1)

This module formalizes Lemma 1 (`lem:las-multi-species`, `main.tex:316-318`) for:

  Clotilde Djuikem & Julien Arino, "Transmission of multiple pathogens across species",
  `arXiv:2405.20264v2`, DOI `10.1007/s11538-025-01469-3`.

Specifically, we prove:
1. `WMatrix p - GMatrix p` is a nonsingular M-matrix and `GMatrix p - WMatrix p` and
   `dfeJacobian p` are Hurwitz stable when `R0 p < 1`.
2. `dfeState p` is locally asymptotically stable when `R0 p < 1`.
3. `dfeState p` is not Lyapunov stable when `1 < R0 p`.
4. Combined statement `lemma1_las_multi_species`.

All declarations live in `namespace Papers.arxiv_2405_20264` under standard Lean axioms.
-/

noncomputable section

namespace Papers.arxiv_2405_20264

open scoped Matrix

public section

/-! ### 1. M-Matrix and Hurwitz Stability for `R0 p < 1` -/

section SubcriticalLocal

/-- When `R0 p < 1`, `W - G` is a nonsingular M-matrix. -/
theorem WMatrix_sub_GMatrix_isNonsingularMMatrix_of_R0_lt_one {σ ν : Type*}
    [Fintype σ] [Fintype ν] [DecidableEq σ] [DecidableEq ν]
    (p : ModelParams σ ν) (hR0 : R0 p < 1) :
    (WMatrix p - GMatrix p).IsNonsingularMMatrix := by
  by_cases hne : Nonempty (InfIdx σ ν)
  · have : Nonempty (InfIdx σ ν) := hne
    let α : ℝ :=
      1 + Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (WMatrix p - GMatrix p) i i)
    have hdiag_le : ∀ i : InfIdx σ ν, (WMatrix p - GMatrix p) i i ≤ α := fun i ↦ by
      have := Finset.le_sup' (fun j ↦ (WMatrix p - GMatrix p) j j) (Finset.mem_univ i)
      linarith
    have hα_pos : 0 < α := by
      obtain ⟨i₀⟩ := hne
      have hi₀ : 0 < (WMatrix p - GMatrix p) i₀ i₀ := by
        rcases i₀ with ⟨q, v⟩ | ⟨q, v⟩
        · simp only [Matrix.sub_apply, WMatrix_inl_inl, W11Matrix_apply, ↓reduceIte,
            GMatrix_inl_inl, sub_zero]
          linarith [p.hε q v, p.hd q]
        · simp only [Matrix.sub_apply, WMatrix_inr_inr, W22Matrix_apply, ↓reduceIte,
            GMatrix_inr_inr, sub_zero]
          linarith [p.hγ q v, p.hd q]
      linarith [hdiag_le i₀]
    let N : Matrix (InfIdx σ ν) (InfIdx σ ν) ℝ :=
      α • (1 : Matrix _ _ ℝ) - (WMatrix p - GMatrix p)
    have hN_nn : N.IsEntrywiseNonneg := by
      rw [Matrix.isEntrywiseNonneg_iff]
      intro i j
      by_cases hij : i = j
      · subst hij
        simp only [N, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
          mul_one]
        have hdi := hdiag_le i
        rw [Matrix.sub_apply] at hdi
        linarith
      · simp only [N, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul,
          mul_zero, zero_sub, neg_sub]
        rcases i with a | a <;> rcases j with b | b
        · have hab : a ≠ b := fun h ↦ hij (congrArg Sum.inl h)
          simp [hab]
        · simp only [GMatrix_inl_inr, G12Matrix_apply, WMatrix_inl_inr, sub_zero]
          split_ifs
          · exact mul_nonneg (S0_pos p a.1).le (p.hβ a.1 b.1 a.2)
          · exact le_rfl
        · simp only [GMatrix_inr_inl, WMatrix_inr_inl, W21Matrix_apply, sub_neg_eq_add, zero_add]
          split_ifs
          · exact (p.hε a.1 a.2).le
          · exact le_rfl
        · have hab : a ≠ b := fun h ↦ hij (congrArg Sum.inr h)
          simp [hab]
    have hNw : ∀ i, (N *ᵥ posRightWeight p) i < α * posRightWeight p i := fun i ↦ by
      have hcoord : (N *ᵥ posRightWeight p) i =
          α * posRightWeight p i - ((WMatrix p - GMatrix p) *ᵥ posRightWeight p) i := by
        simp [N, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      rw [hcoord]
      have hneg := G_sub_W_mulVec_posRightWeight_neg p hR0 i
      have hflip : ((WMatrix p - GMatrix p) *ᵥ posRightWeight p) i =
          -((GMatrix p - WMatrix p) *ᵥ posRightWeight p) i := by
        rw [← neg_sub (GMatrix p) (WMatrix p), Matrix.neg_mulVec]; rfl
      linarith
    have hρ : Matrix.perronRoot N < α :=
      Matrix.perronRoot_lt_of_exists_pos_mulVec_lt hN_nn hα_pos (posRightWeight_pos p hR0) hNw
    exact ⟨α, N, hα_pos.le, hN_nn, hρ, by simp [N]⟩
  · have h_empty : IsEmpty (InfIdx σ ν) := not_nonempty_iff.mp hne
    refine ⟨1, 0, zero_le_one, Matrix.isEntrywiseNonneg_zero, ?_, ?_⟩
    · exact Matrix.perronRoot_lt_of_exists_pos_mulVec_lt Matrix.isEntrywiseNonneg_zero zero_lt_one
        (w := fun _ ↦ 1) (fun i ↦ False.elim (h_empty.false i))
        (fun i ↦ False.elim (h_empty.false i))
    · ext i; exact False.elim (h_empty.false i)

/-- When `R0 p < 1`, the infected-block Jacobian `G - W` is Hurwitz stable. -/
theorem GMatrix_sub_WMatrix_isHurwitzStable_of_R0_lt_one {σ ν : Type*}
    [Fintype σ] [Fintype ν] [DecidableEq σ] [DecidableEq ν]
    (p : ModelParams σ ν) (hR0 : R0 p < 1) :
    (GMatrix p - WMatrix p).IsHurwitzStable := by
  refine Matrix.isHurwitzStable_of_weighted_add_offDiagRowSum_neg (posRightWeight_pos p hR0) ?_
  intro i
  have hMetzler : ∀ j ∈ Finset.univ.erase i,
      |(GMatrix p - WMatrix p) i j| = (GMatrix p - WMatrix p) i j := fun j hj ↦ by
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    refine abs_of_nonneg ?_
    rcases i with a | a <;> rcases j with b | b
    · have hab : a ≠ b := fun h ↦ hij (congrArg Sum.inl h)
      simp only [Matrix.sub_apply, GMatrix_inl_inl, WMatrix_inl_inl, W11Matrix_apply, hab,
        ↓reduceIte, sub_self, le_rfl]
    · simp only [Matrix.sub_apply, GMatrix_inl_inr, G12Matrix_apply, WMatrix_inl_inr, sub_zero]
      split_ifs
      · exact mul_nonneg (S0_pos p a.1).le (p.hβ a.1 b.1 a.2)
      · exact le_rfl
    · simp only [Matrix.sub_apply, GMatrix_inr_inl, WMatrix_inr_inl, W21Matrix_apply, zero_sub,
        neg_neg]
      split_ifs
      · exact (p.hε a.1 a.2).le
      · exact le_rfl
    · have hab : a ≠ b := fun h ↦ hij (congrArg Sum.inr h)
      simp only [Matrix.sub_apply, GMatrix_inr_inr, WMatrix_inr_inr, W22Matrix_apply, hab,
        ↓reduceIte, sub_self, le_rfl]
  calc (GMatrix p - WMatrix p) i i * posRightWeight p i +
        ∑ j ∈ Finset.univ.erase i, |(GMatrix p - WMatrix p) i j| * posRightWeight p j
      = (GMatrix p - WMatrix p) i i * posRightWeight p i +
          ∑ j ∈ Finset.univ.erase i, (GMatrix p - WMatrix p) i j * posRightWeight p j := by
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ by rw [hMetzler j hj]
    _ = ∑ j : InfIdx σ ν, (GMatrix p - WMatrix p) i j * posRightWeight p j := by
        rw [add_comm, Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    _ = ((GMatrix p - WMatrix p) *ᵥ posRightWeight p) i := rfl
    _ < 0 := G_sub_W_mulVec_posRightWeight_neg p hR0 i

/-- When `R0 p < 1`, the full DFE Jacobian `dfeJacobian p` is Hurwitz stable. -/
theorem dfeJacobian_isHurwitzStable_of_R0_lt_one {σ ν : Type*}
    [Fintype σ] [Fintype ν] [DecidableEq σ] [DecidableEq ν]
    (p : ModelParams σ ν) (hR0 : R0 p < 1) :
    (dfeJacobian p).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro z v hv hmv
  let vInf : InfIdx σ ν → ℂ :=
    Sum.elim (fun qv ↦ v (CompIdx.L qv.1 qv.2)) (fun qv ↦ v (CompIdx.I qv.1 qv.2))
  by_cases hvInf : vInf = 0
  · have hvL : ∀ q v₀, v (CompIdx.L q v₀) = 0 := fun q v₀ ↦ congrFun hvInf (Sum.inl (q, v₀))
    have hvI : ∀ q v₀, v (CompIdx.I q v₀) = 0 := fun q v₀ ↦ congrFun hvInf (Sum.inr (q, v₀))
    have hex : ∃ q : σ, v (CompIdx.S q) ≠ 0 ∨ v (CompIdx.R q) ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv (funext fun c ↦ match c with
        | CompIdx.S q => (hall q).1
        | CompIdx.L q v₀ => hvL q v₀
        | CompIdx.I q v₀ => hvI q v₀
        | CompIdx.R q => (hall q).2)
    obtain ⟨q, hqS | hqR⟩ := hex
    · have hcoord := congrFun hmv (CompIdx.S q)
      have hLHS : (((dfeJacobian p).map (algebraMap ℝ ℂ)) *ᵥ v) (CompIdx.S q) =
          ((-p.d q : ℝ) : ℂ) * v (CompIdx.S q) := by
        change (∑ c : CompIdx σ ν, ((dfeJacobian p (CompIdx.S q) c : ℝ) : ℂ) * v c) = _
        rw [sum_compIdx]
        simp only [dfeJacobian_S_S, dfeJacobian_S_L, dfeJacobian_S_I, dfeJacobian_S_R, hvL, hvI,
          mul_zero, Finset.sum_const_zero, add_zero, Complex.ofReal_zero, zero_mul]
        rw [Finset.sum_eq_single q]
        · simp
        · intro r _ hqr; simp [Ne.symm hqr]
        · intro hq; exact absurd (Finset.mem_univ q) hq
      rw [hLHS] at hcoord
      have hz : z = ((-p.d q : ℝ) : ℂ) := mul_right_cancel₀ hqS (by simpa using hcoord.symm)
      rw [hz, Complex.ofReal_re]
      linarith [p.hd q]
    · have hcoord := congrFun hmv (CompIdx.R q)
      have hLHS : (((dfeJacobian p).map (algebraMap ℝ ℂ)) *ᵥ v) (CompIdx.R q) =
          ((-p.d q : ℝ) : ℂ) * v (CompIdx.R q) := by
        change (∑ c : CompIdx σ ν, ((dfeJacobian p (CompIdx.R q) c : ℝ) : ℂ) * v c) = _
        rw [sum_compIdx]
        simp only [dfeJacobian_R_S, dfeJacobian_R_L, dfeJacobian_R_I, dfeJacobian_R_R, hvI,
          mul_zero, Finset.sum_const_zero, zero_add, Complex.ofReal_zero, zero_mul]
        rw [Finset.sum_eq_single q]
        · simp only [↓reduceIte, Complex.ofReal_neg]
        · intro r _ hqr; simp [Ne.symm hqr]
        · intro hq; exact absurd (Finset.mem_univ q) hq
      rw [hLHS] at hcoord
      have hz : z = ((-p.d q : ℝ) : ℂ) := mul_right_cancel₀ hqR (by simpa using hcoord.symm)
      rw [hz, Complex.ofReal_re]
      linarith [p.hd q]
  · have hGW := GMatrix_sub_WMatrix_isHurwitzStable_of_R0_lt_one p hR0
    rw [Matrix.isHurwitzStable_iff_forall_eigenvector] at hGW
    refine hGW z vInf hvInf ?_
    ext i
    rcases i with ⟨q, v₀⟩ | ⟨q, v₀⟩
    · have hcoord := congrFun hmv (CompIdx.L q v₀)
      change (∑ c : CompIdx σ ν, ((dfeJacobian p (CompIdx.L q v₀) c : ℝ) : ℂ) * v c) =
          (z • vInf) (Sum.inl (q, v₀)) at hcoord
      rw [← hcoord]
      change (∑ j : InfIdx σ ν,
          (((GMatrix p - WMatrix p) (Sum.inl (q, v₀)) j : ℝ) : ℂ) * vInf j) = _
      rw [sum_compIdx, sum_infIdx]
      simp only [dfeJacobian_L_S, dfeJacobian_L_R, Complex.ofReal_zero, zero_mul,
        Finset.sum_const_zero, zero_add, add_zero]
      congr 1
      · refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
        simp only [Matrix.sub_apply, GMatrix_inl_inl, WMatrix_inl_inl, W11Matrix_apply,
          dfeJacobian_L_L, vInf, Sum.elim_inl, Prod.mk.injEq, zero_sub]
        split_ifs <;> simp
      · refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
        simp only [Matrix.sub_apply, GMatrix_inl_inr, G12Matrix_apply, WMatrix_inl_inr,
          dfeJacobian_L_I, vInf, Sum.elim_inr, sub_zero]
    · have hcoord := congrFun hmv (CompIdx.I q v₀)
      change (∑ c : CompIdx σ ν, ((dfeJacobian p (CompIdx.I q v₀) c : ℝ) : ℂ) * v c) =
          (z • vInf) (Sum.inr (q, v₀)) at hcoord
      rw [← hcoord]
      change (∑ j : InfIdx σ ν,
          (((GMatrix p - WMatrix p) (Sum.inr (q, v₀)) j : ℝ) : ℂ) * vInf j) = _
      rw [sum_compIdx, sum_infIdx]
      simp only [dfeJacobian_I_S, dfeJacobian_I_R, Complex.ofReal_zero, zero_mul,
        Finset.sum_const_zero, zero_add, add_zero]
      congr 1
      · refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
        simp only [Matrix.sub_apply, GMatrix_inr_inl, WMatrix_inr_inl, W21Matrix_apply,
          dfeJacobian_I_L, vInf, Sum.elim_inl, zero_sub, neg_neg]
      · refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
        simp only [Matrix.sub_apply, GMatrix_inr_inr, WMatrix_inr_inr, W22Matrix_apply,
          dfeJacobian_I_I, vInf, Sum.elim_inr, Prod.mk.injEq, zero_sub]
        split_ifs <;> simp

private lemma lt_barrier_Icc_of_hasDerivWithinAt_nonpos {V V' : ℝ → ℝ} {T B : ℝ}
    (hV : ContinuousOn V (Set.Icc 0 T))
    (hVd : ∀ s ∈ Set.Ico 0 T, HasDerivWithinAt V (V' s) (Set.Ici s) s)
    (hV0 : V 0 < B) (hdec : ∀ s ∈ Set.Ico 0 T, V s ≤ B → V' s ≤ 0) :
    ∀ t ∈ Set.Icc 0 T, V t < B := fun t ht ↦ by
  by_contra hnot
  let S : Set ℝ := {s ∈ Set.Icc 0 t | B ≤ V s}
  have hsub : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
  have hS_closed : IsClosed S :=
    (hV.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hmem : sInf S ∈ S :=
    hS_closed.csInf_mem ⟨t, ⟨ht.1, le_rfl⟩, not_lt.mp hnot⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
  have hlt : 0 < sInf S := lt_of_le_of_ne hmem.1.1 (fun h ↦ by linarith [h ▸ hmem.2])
  have hneg : ∀ s ∈ Set.Ico 0 (sInf S), V s < B := fun s hs ↦ by
    by_contra hge
    exact (not_le_of_gt hs.2)
      (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, not_lt.mp hge⟩)
  have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
    (hV.mono (fun _ hs ↦ ⟨hs.1, hs.2.trans (hmem.1.2.trans ht.2)⟩))
    (fun s hs ↦ hVd s ⟨hs.1, hs.2.trans_le (hmem.1.2.trans ht.2)⟩)
    (fun s hs ↦ by
      simpa using hdec s ⟨hs.1, hs.2.trans_le (hmem.1.2.trans ht.2)⟩ (hneg s hs).le)
    ⟨hlt.le, le_rfl⟩
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hle
  linarith [hmem.2]

private lemma isLyapunovStable_of_hasFDerivAt_isHurwitzStable_inner {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {f : H → H} {x₀ : H} {B : H →L[ℝ] H}
    (hf0 : f x₀ = 0) (hfderiv : HasFDerivAt f B x₀) (hB : B.IsHurwitzStable) :
    ODE.IsLyapunovStable f x₀ := by
  refine ⟨hf0, fun ε hε ↦ ?_⟩
  let c₁ : ℝ := 1 / (2 * (‖B‖ + 1))
  have hc₁ : 0 < c₁ := by positivity
  have hlow : ∀ u : H, c₁ * ‖u‖ ^ 2 ≤ B.lyapunovQuadratic u := hB.le_lyapunovQuadratic
  obtain ⟨c₂, hc₂, hub⟩ := hB.exists_abs_lyapunovBilinForm_le
  have hup : ∀ u : H, B.lyapunovQuadratic u ≤ c₂ * ‖u‖ ^ 2 := fun u ↦ by
    calc B.lyapunovQuadratic u ≤ |B.lyapunovBilinForm u u| := le_abs_self _
      _ ≤ c₂ * ‖u‖ * ‖u‖ := hub u u
      _ = c₂ * ‖u‖ ^ 2 := by ring
  obtain ⟨ρ₁, hρ₁, hrem⟩ := Metric.eventually_nhds_iff.mp
    (Asymptotics.isLittleO_iff.mp hfderiv.isLittleO (by positivity : (0 : ℝ) < 1 / (4 * c₂)))
  let ρ : ℝ := min ε ρ₁
  have hρ : 0 < ρ := lt_min hε hρ₁
  let Bbar : ℝ := c₁ * (ρ / 2) ^ 2
  have hBbar : 0 < Bbar := by positivity
  let δ : ℝ := Real.sqrt (Bbar / c₂)
  have hδ : 0 < δ := Real.sqrt_pos.mpr (div_pos hBbar hc₂)
  refine ⟨δ, hδ, fun T _ x hx hx0 t ht ↦ ?_⟩
  let V : ℝ → ℝ := fun s ↦ B.lyapunovQuadratic (x s - x₀)
  let V' : ℝ → ℝ := fun s ↦ 2 * B.lyapunovBilinForm (x s - x₀) (f (x s))
  have hV_cont : ContinuousOn V (Set.Icc 0 T) :=
    hB.continuous_lyapunovQuadratic.comp_continuousOn (hx.continuousOn.sub continuousOn_const)
  have hV_deriv : ∀ s ∈ Set.Ico 0 T, HasDerivWithinAt V (V' s) (Set.Ici s) s := fun s hs ↦
    hB.hasDerivWithinAt_lyapunovQuadratic_comp ((hx.hasDerivWithinAt_Ici hs).sub_const x₀)
  have hV0_lt : V 0 < Bbar := by
    have hsq : ‖x 0 - x₀‖ ^ 2 < Bbar / c₂ := by
      have := pow_lt_pow_left₀ hx0 (norm_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt (div_pos hBbar hc₂).le] at this
    calc V 0 ≤ c₂ * ‖x 0 - x₀‖ ^ 2 := hup _
      _ < c₂ * (Bbar / c₂) := mul_lt_mul_of_pos_left hsq hc₂
      _ = Bbar := mul_div_cancel₀ Bbar hc₂.ne'
  have hbelow_norm : ∀ u : H, B.lyapunovQuadratic u ≤ Bbar → ‖u‖ ≤ ρ / 2 := fun u hu ↦
    le_of_sq_le_sq (le_of_mul_le_mul_left ((hlow u).trans hu) hc₁) (by positivity)
  have hV_dec : ∀ s ∈ Set.Ico 0 T, V s ≤ Bbar → V' s ≤ 0 := fun s _ hVs ↦ by
    set u : H := x s - x₀
    have hu_lt : dist (x s) x₀ < ρ₁ := by
      rw [dist_eq_norm]
      exact (hbelow_norm u hVs).trans_lt ((half_lt_self hρ).trans_le (min_le_right ε ρ₁))
    have hrem_s : ‖f (x s) - B u‖ ≤ (1 / (4 * c₂)) * ‖u‖ := by
      simpa only [hf0, sub_zero, u] using hrem hu_lt
    set w : H := f (x s) - B u
    have hV's : V' s = -(‖u‖ ^ 2) + 2 * B.lyapunovBilinForm u w := by
      dsimp only [V']
      rw [show f (x s) = B u + w by simp [w], hB.lyapunovBilinForm_add_right, mul_add,
        hB.two_mul_lyapunovBilinForm_apply]
    have hpert : 2 * B.lyapunovBilinForm u w ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
      have h1 : B.lyapunovBilinForm u w ≤ c₂ * ‖u‖ * ‖w‖ := (le_abs_self _).trans (hub u w)
      have h2 : c₂ * ‖u‖ * ‖w‖ ≤ c₂ * ‖u‖ * ((1 / (4 * c₂)) * ‖u‖) :=
        mul_le_mul_of_nonneg_left hrem_s (by positivity)
      have h3 : c₂ * ‖u‖ * ((1 / (4 * c₂)) * ‖u‖) = (1 / 4 : ℝ) * ‖u‖ ^ 2 := by
        field_simp [hc₂.ne']
      linarith
    have hsq_nn : 0 ≤ ‖u‖ ^ 2 := sq_nonneg _
    linarith
  have hVt := lt_barrier_Icc_of_hasDerivWithinAt_nonpos hV_cont hV_deriv hV0_lt hV_dec t ht
  exact (hbelow_norm (x t - x₀) hVt.le).trans_lt ((half_lt_self hρ).trans_le (min_le_left ε ρ₁))

private lemma isLocallyAsymptoticallyStable_of_hasFDerivAt_matrix_isHurwitzStable
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → (ι → ℝ)} {x₀ : ι → ℝ} {J : Matrix ι ι ℝ}
    (hf0 : f x₀ = 0)
    (hfderiv : HasFDerivAt f (LinearMap.toContinuousLinearMap J.mulVecLin) x₀)
    (hJ : J.IsHurwitzStable) :
    ODE.IsLocallyAsymptoticallyStable f x₀ := by
  have hA : (LinearMap.toContinuousLinearMap J.mulVecLin : (ι → ℝ) →L[ℝ] (ι → ℝ)).IsHurwitzStable :=
    (Matrix.isHurwitzStable_toContinuousLinearMap_mulVecLin_iff J).mpr hJ
  have hlyap : ODE.IsLyapunovStable f x₀ := by
    rcases subsingleton_or_nontrivial (ι → ℝ) with hsub | hnt
    · refine ⟨hf0, fun ε hε ↦ ⟨1, one_pos, fun _ _ x _ _ t _ ↦ ?_⟩⟩
      simpa [Subsingleton.elim (x t - x₀) 0] using hε
    · let H := EuclideanSpace ℝ (Fin (Module.finrank ℝ (ι → ℝ)))
      let e : (ι → ℝ) ≃L[ℝ] H := ((Module.finBasis ℝ (ι → ℝ)).equivFun.trans
        (WithLp.linearEquiv 2 ℝ (Fin (Module.finrank ℝ (ι → ℝ)) → ℝ)).symm).toContinuousLinearEquiv
      let B : H →L[ℝ] H := (e : (ι → ℝ) →L[ℝ] H).comp
        ((LinearMap.toContinuousLinearMap J.mulVecLin).comp (e.symm : H →L[ℝ] (ι → ℝ)))
      have hB : B.IsHurwitzStable := (ContinuousLinearMap.isHurwitzStable_conj_iff e _).mpr hA
      let g : H → H := fun y ↦ e (f (e.symm y))
      let y₀ : H := e x₀
      have hg0 : g y₀ = 0 := by simp [g, y₀, hf0]
      have hgderiv : HasFDerivAt g B y₀ := by
        have hf' : HasFDerivAt f (LinearMap.toContinuousLinearMap J.mulVecLin) (e.symm y₀) := by
          simpa [y₀] using hfderiv
        exact (e : (ι → ℝ) →L[ℝ] H).hasFDerivAt.comp y₀
          (hf'.comp y₀ (e.symm : H →L[ℝ] (ι → ℝ)).hasFDerivAt)
      have hlyapH := isLyapunovStable_of_hasFDerivAt_isHurwitzStable_inner hg0 hgderiv hB
      have hC₁ : 0 < ‖(e : (ι → ℝ) →L[ℝ] H)‖ := norm_pos_iff.mpr fun h ↦ by
        obtain ⟨v, hv⟩ := exists_ne (0 : ι → ℝ)
        have hev : e v = 0 := by simpa using DFunLike.congr_fun h v
        exact hv (e.injective (hev.trans (map_zero e).symm))
      have hC₂ : 0 < ‖(e.symm : H →L[ℝ] (ι → ℝ))‖ := norm_pos_iff.mpr fun h ↦ by
        obtain ⟨v, hv⟩ := exists_ne (0 : ι → ℝ)
        exact hv (by simpa using DFunLike.congr_fun h (e v))
      refine ⟨hf0, fun ε hε ↦ ?_⟩
      obtain ⟨δH, hδH, hstabH⟩ := hlyapH.2 (ε / ‖(e.symm : H →L[ℝ] (ι → ℝ))‖) (div_pos hε hC₂)
      refine ⟨δH / ‖(e : (ι → ℝ) →L[ℝ] H)‖, div_pos hδH hC₁, fun T hT x hx hx0 t ht ↦ ?_⟩
      let y : ℝ → H := fun s ↦ e (x s)
      have hy : ODE.IsLocalForwardODESol g Set.univ (y 0) T y :=
        ⟨hT, rfl, fun _ _ ↦ Set.mem_univ _, fun s hs ↦ by
          simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe, y, g,
            ContinuousLinearEquiv.symm_apply_apply] using
            (e : (ι → ℝ) →L[ℝ] H).hasFDerivAt.comp_hasDerivWithinAt s (hx.hasDerivWithinAt hs)⟩
      have hy0 : ‖y 0 - y₀‖ < δH := by
        calc ‖y 0 - y₀‖ = ‖(e : (ι → ℝ) →L[ℝ] H) (x 0 - x₀)‖ := by simp [y, y₀]
          _ ≤ ‖(e : (ι → ℝ) →L[ℝ] H)‖ * ‖x 0 - x₀‖ := ContinuousLinearMap.le_opNorm _ _
          _ < ‖(e : (ι → ℝ) →L[ℝ] H)‖ * (δH / ‖(e : (ι → ℝ) →L[ℝ] H)‖) :=
              mul_lt_mul_of_pos_left hx0 hC₁
          _ = δH := mul_div_cancel₀ δH hC₁.ne'
      have hyt := hstabH T hT y hy hy0 t ht
      calc ‖x t - x₀‖ = ‖(e.symm : H →L[ℝ] (ι → ℝ)) (y t - y₀)‖ := by simp [y, y₀]
        _ ≤ ‖(e.symm : H →L[ℝ] (ι → ℝ))‖ * ‖y t - y₀‖ := ContinuousLinearMap.le_opNorm _ _
        _ < ‖(e.symm : H →L[ℝ] (ι → ℝ))‖ * (ε / ‖(e.symm : H →L[ℝ] (ι → ℝ))‖) :=
            mul_lt_mul_of_pos_left hyt hC₂
        _ = ε := mul_div_cancel₀ ε hC₂.ne'
  refine ⟨hlyap, ?_⟩
  obtain ⟨δ, hδ, K, _, α, hα, hdec⟩ :=
    ODE.exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable one_pos hf0 hfderiv hJ
  refine ⟨δ, hδ.1, fun x hx hx0 ↦ ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ᶠ t : ℝ in Filter.atTop, ‖x t - x₀‖ ≤ K * Real.exp (-α * t) * ‖x 0 - x₀‖ := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    exact (hdec x (fun s hs ↦ (hx.2.2 s hs).continuousWithinAt) hx.2.2 hx0 t ht).2
  have hlim : Filter.Tendsto (fun t : ℝ ↦ K * Real.exp (-α * t) * ‖x 0 - x₀‖)
      Filter.atTop (nhds 0) := by
    have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp
        ((Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα)))
    simpa using (hexp.const_mul K).mul_const ‖x 0 - x₀‖
  exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hlim

/-- When `R0 p < 1`, `dfeState p` is locally asymptotically stable for `slirVecField p`. -/
theorem dfe_isLocallyAsymptoticallyStable_of_R0_lt_one {σ ν : Type*}
    [Fintype σ] [Fintype ν] [DecidableEq σ] [DecidableEq ν]
    (p : ModelParams σ ν) (hR0 : R0 p < 1) :
    ODE.IsLocallyAsymptoticallyStable (slirVecField p) (dfeState p) :=
  isLocallyAsymptoticallyStable_of_hasFDerivAt_matrix_isHurwitzStable
    (slirVecField_dfeState p) (hasFDerivAt_slirVecField_dfe p)
    (dfeJacobian_isHurwitzStable_of_R0_lt_one p hR0)

end SubcriticalLocal

/-! ### 2. Supercritical Instability and Lemma 1 -/

section SupercriticalLocal

private lemma exists_pos_eigenvector_G_sub_W_of_one_lt_R0 {σ ν : Type*}
    [Fintype σ] [Fintype ν] [DecidableEq σ] [DecidableEq ν]
    (p : ModelParams σ ν) (hR0 : 1 < R0 p) :
    ∃ (lam : ℝ) (z : InfIdx σ ν → ℝ), 0 < lam ∧ z ≠ 0 ∧
      (GMatrix p - WMatrix p) *ᵥ z = lam • z := by
  have hneInf : Nonempty (InfIdx σ ν) := by
    by_contra hempty
    have h_empty : IsEmpty (InfIdx σ ν) := not_nonempty_iff.mp hempty
    have hlt : R0 p < 1 := by
      rw [R0_def]
      exact Matrix.perronRoot_lt_of_exists_pos_mulVec_lt
        (GMatrix_mul_WInvMatrix_isEntrywiseNonneg p) zero_lt_one
        (w := fun _ ↦ 1) (fun i ↦ False.elim (h_empty.false i))
        (fun i ↦ False.elim (h_empty.false i))
    linarith
  obtain ⟨⟨q₀, v_any⟩ | ⟨q₀, v_any⟩⟩ := hneInf <;>
    have : Nonempty σ := ⟨q₀⟩ <;>
    have : Nonempty ν := ⟨v_any⟩
  all_goals
    rw [R0_eq_sup_R0v] at hR0
    obtain ⟨v₀, -, hv₀⟩ := (Finset.lt_sup'_iff Finset.univ_nonempty).mp hR0
    rw [R0v_def] at hv₀
    obtain ⟨ρ, hρ0, hspec, u, hu0, hune, hBu⟩ :=
      Matrix.exists_mulVec_eq_smul_of_nonneg (BvMatrix_nonneg p v₀)
    have hρ_eq : Matrix.perronRoot (BvMatrix p v₀) = ρ := by
      rw [Matrix.perronRoot_def, hspec, ENNReal.toReal_ofReal hρ0]
    rw [hρ_eq] at hv₀
    let κ : ℝ := (1 + ρ) / (2 * ρ)
    have hκ_pos : 0 < κ := by positivity
    let y : InfIdx σ ν → ℝ
      | Sum.inl (q, v) => if v = v₀ then κ * ρ * u q / (p.ε q v₀ + p.d q) else 0
      | Sum.inr (q, v) =>
          if v = v₀ then p.ε q v₀ * u q / ((p.ε q v₀ + p.d q) * (p.γ q v₀ + p.d q)) else 0
    have hy0 : 0 ≤ y := by
      rintro (⟨q, v⟩ | ⟨q, v⟩) <;> dsimp [y] <;> split_ifs
      · exact div_nonneg (mul_nonneg (mul_nonneg hκ_pos.le hρ0) (hu0 q))
          (add_pos (p.hε q v₀) (p.hd q)).le
      · exact le_rfl
      · exact div_nonneg (mul_nonneg (p.hε q v₀).le (hu0 q))
          (mul_pos (add_pos (p.hε q v₀) (p.hd q)) (add_pos (p.hγ q v₀) (p.hd q))).le
      · exact le_rfl
    have hyne : y ≠ 0 := by
      obtain ⟨q₁, hq₁⟩ := Function.ne_iff.mp hune
      intro hy
      have hval := congrFun hy (Sum.inr (q₁, v₀))
      dsimp [y] at hval
      simp only [↓reduceIte] at hval
      have hfac : p.ε q₁ v₀ / ((p.ε q₁ v₀ + p.d q₁) * (p.γ q₁ v₀ + p.d q₁)) ≠ 0 :=
        (div_pos (p.hε q₁ v₀)
          (mul_pos (add_pos (p.hε q₁ v₀) (p.hd q₁)) (add_pos (p.hγ q₁ v₀) (p.hd q₁)))).ne'
      have hmul : p.ε q₁ v₀ / ((p.ε q₁ v₀ + p.d q₁) * (p.γ q₁ v₀ + p.d q₁)) * u q₁ = 0 := by
        simpa [mul_div_assoc, mul_comm, mul_left_comm] using hval
      exact hq₁ ((mul_eq_zero.mp hmul).resolve_left hfac)
    let dmin : ℝ := Finset.univ.inf' Finset.univ_nonempty
      (fun q : σ ↦ min (p.ε q v₀ + p.d q) (p.γ q v₀ + p.d q))
    have hdmin_pos : 0 < dmin := by
      rw [Finset.lt_inf'_iff]
      intro q _
      exact lt_min (add_pos (p.hε q v₀) (p.hd q)) (add_pos (p.hγ q v₀) (p.hd q))
    let t : ℝ := ((ρ - 1) / (ρ + 1)) * dmin
    have ht_pos : 0 < t := mul_pos (div_pos (by linarith) (by linarith)) hdmin_pos
    have hGWy : t • y ≤ (GMatrix p - WMatrix p) *ᵥ y := by
      rintro (⟨q, v⟩ | ⟨q, v⟩)
      · simp only [Pi.smul_apply, smul_eq_mul]
        rw [Matrix.sub_mulVec, Pi.sub_apply]
        simp only [Matrix.mulVec, dotProduct]
        rw [sum_infIdx, sum_infIdx]
        simp only [GMatrix_inl_inl, zero_mul, Finset.sum_const_zero, zero_add, GMatrix_inl_inr,
          G12Matrix_apply, WMatrix_inl_inl, W11Matrix_apply, Prod.mk.injEq, WMatrix_inl_inr,
          add_zero]
        by_cases hvv₀ : v = v₀
        · subst hvv₀
          have hG : (∑ r : σ, ∑ w : ν, (if v = w then S0 p q * p.β q r v else 0) *
              y (Sum.inr (r, w))) = (BvMatrix p v *ᵥ u) q := by
            simp only [Matrix.mulVec, dotProduct, BvMatrix_apply]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.sum_eq_single v]
            · simp only [↓reduceIte, y]; ring
            · intro w _ hvw; simp [Ne.symm hvw]
            · intro hv; exact absurd (Finset.mem_univ v) hv
          have hW : (∑ r : σ, ∑ w : ν, (if q = r ∧ v = w then p.ε q v + p.d q else 0) *
              y (Sum.inl (r, w))) = κ * ρ * u q := by
            rw [Finset.sum_eq_single q]
            · rw [Finset.sum_eq_single v]
              · simp only [and_self, ↓reduceIte, y]
                have hε : p.ε q v + p.d q ≠ 0 := (add_pos (p.hε q v) (p.hd q)).ne'
                field_simp [hε]
              · intro w _ hvw; simp [Ne.symm hvw]
              · intro hv; exact absurd (Finset.mem_univ v) hv
            · intro r _ hqr; refine Finset.sum_eq_zero fun w _ ↦ by simp [Ne.symm hqr]
            · intro hq; exact absurd (Finset.mem_univ q) hq
          have hBuq : (BvMatrix p v *ᵥ u) q = ρ * u q := congrFun hBu q
          rw [hG, hW, hBuq]
          dsimp [y]
          simp only [↓reduceIte]
          have hd_le : dmin ≤ p.ε q v + p.d q :=
            (Finset.inf'_le (fun r : σ ↦ min (p.ε r v + p.d r) (p.γ r v + p.d r))
              (Finset.mem_univ q)).trans (min_le_left _ _)
          have hε_pos : 0 < p.ε q v + p.d q := add_pos (p.hε q v) (p.hd q)
          have hbound : t * (κ * ρ * u q / (p.ε q v + p.d q)) ≤ (1 - κ) * ρ * u q := by
            have hcoef : ((ρ - 1) / (ρ + 1)) * κ = 1 - κ := by
              dsimp [κ]; field_simp [(by linarith : ρ + 1 ≠ 0), (by linarith : ρ ≠ 0)]; ring
            have hdiv : dmin / (p.ε q v + p.d q) ≤ 1 := (div_le_one hε_pos).mpr hd_le
            calc t * (κ * ρ * u q / (p.ε q v + p.d q))
                = (((ρ - 1) / (ρ + 1)) * κ) * (ρ * u q) *
                    (dmin / (p.ε q v + p.d q)) := by ring
              _ = (1 - κ) * ρ * u q * (dmin / (p.ε q v + p.d q)) := by rw [hcoef, ← mul_assoc]
              _ ≤ (1 - κ) * ρ * u q * 1 := by
                  gcongr
                  have h1κ_pos : 0 ≤ 1 - κ := by
                    dsimp [κ]
                    rw [sub_nonneg, div_le_one (by positivity)]
                    linarith
                  exact mul_nonneg (mul_nonneg h1κ_pos hρ0) (hu0 q)
              _ = (1 - κ) * ρ * u q := mul_one _
          linarith
        · have hG : (∑ r : σ, ∑ w : ν, (if v = w then S0 p q * p.β q r v else 0) *
              y (Sum.inr (r, w))) = 0 :=
            Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun w _ ↦ by
              split_ifs with h
              · subst h; simp [y, hvv₀]
              · simp
          have hW : (∑ r : σ, ∑ w : ν, (if q = r ∧ v = w then p.ε q v + p.d q else 0) *
              y (Sum.inl (r, w))) = 0 :=
            Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun w _ ↦ by
              split_ifs with h
              · simp [y, ← h.2, hvv₀]
              · simp
          rw [hG, hW]
          simp [y, hvv₀]
      · simp only [Pi.smul_apply, smul_eq_mul]
        rw [Matrix.sub_mulVec, Pi.sub_apply]
        simp only [Matrix.mulVec, dotProduct]
        rw [sum_infIdx, sum_infIdx]
        simp only [GMatrix_inr_inl, zero_mul, Finset.sum_const_zero, GMatrix_inr_inr, add_zero,
          WMatrix_inr_inl, W21Matrix_apply, Prod.mk.injEq, neg_mul, WMatrix_inr_inr,
          W22Matrix_apply, zero_sub]
        by_cases hvv₀ : v = v₀
        · subst hvv₀
          have hL : (∑ r : σ, ∑ w : ν, -((if q = r ∧ v = w then p.ε q v else 0) *
              y (Sum.inl (r, w)))) = -(p.ε q v * (κ * ρ * u q / (p.ε q v + p.d q))) := by
            rw [Finset.sum_eq_single q]
            · rw [Finset.sum_eq_single v]
              · simp [y]
              · intro w _ hvw; simp [Ne.symm hvw]
              · intro hv; exact absurd (Finset.mem_univ v) hv
            · intro r _ hqr; refine Finset.sum_eq_zero fun w _ ↦ by simp [Ne.symm hqr]
            · intro hq; exact absurd (Finset.mem_univ q) hq
          have hI : (∑ r : σ, ∑ w : ν, (if q = r ∧ v = w then p.γ q v + p.d q else 0) *
              y (Sum.inr (r, w))) = p.ε q v * u q / (p.ε q v + p.d q) := by
            rw [Finset.sum_eq_single q]
            · rw [Finset.sum_eq_single v]
              · simp only [and_self, ↓reduceIte, y]
                have hγ : p.γ q v + p.d q ≠ 0 := (add_pos (p.hγ q v) (p.hd q)).ne'
                field_simp [hγ]
              · intro w _ hvw; simp [Ne.symm hvw]
              · intro hv; exact absurd (Finset.mem_univ v) hv
            · intro r _ hqr; refine Finset.sum_eq_zero fun w _ ↦ by simp [Ne.symm hqr]
            · intro hq; exact absurd (Finset.mem_univ q) hq
          rw [hL, hI]
          dsimp [y]
          simp only [↓reduceIte]
          have hd_le : dmin ≤ p.γ q v + p.d q :=
            (Finset.inf'_le (fun r : σ ↦ min (p.ε r v + p.d r) (p.γ r v + p.d r))
              (Finset.mem_univ q)).trans (min_le_right _ _)
          have hγ_pos : 0 < p.γ q v + p.d q := add_pos (p.hγ q v) (p.hd q)
          have hε_pos : 0 < p.ε q v + p.d q := add_pos (p.hε q v) (p.hd q)
          have hκρ : κ * ρ - 1 = (ρ - 1) / 2 := by
            dsimp [κ]; field_simp [(by linarith : ρ ≠ 0)]; ring
          have hfrac : (ρ - 1) / (ρ + 1) ≤ κ * ρ - 1 := by
            rw [hκρ]
            exact div_le_div_of_nonneg_left (by linarith) two_pos (by linarith)
          have hrhs : -(-(p.ε q v * (κ * ρ * u q / (p.ε q v + p.d q))) +
              p.ε q v * u q / (p.ε q v + p.d q)) =
              (κ * ρ - 1) * (p.ε q v * u q / (p.ε q v + p.d q)) := by ring
          rw [hrhs]
          calc t * (p.ε q v * u q / ((p.ε q v + p.d q) * (p.γ q v + p.d q)))
              = ((ρ - 1) / (ρ + 1)) * (dmin / (p.γ q v + p.d q)) *
                  (p.ε q v * u q / (p.ε q v + p.d q)) := by
                  dsimp only [t]
                  field_simp [(by linarith : ρ + 1 ≠ 0), hε_pos.ne', hγ_pos.ne']
            _ ≤ (κ * ρ - 1) * 1 * (p.ε q v * u q / (p.ε q v + p.d q)) := by
                have hdiv : dmin / (p.γ q v + p.d q) ≤ 1 := (div_le_one hγ_pos).mpr hd_le
                have h1 : 0 ≤ κ * ρ - 1 := by linarith
                have h2 : 0 ≤ dmin / (p.γ q v + p.d q) := div_nonneg hdmin_pos.le hγ_pos.le
                have hu_fac : 0 ≤ p.ε q v * u q / (p.ε q v + p.d q) :=
                  div_nonneg (mul_nonneg (p.hε q v).le (hu0 q)) hε_pos.le
                gcongr
            _ = (κ * ρ - 1) * (p.ε q v * u q / (p.ε q v + p.d q)) := by ring
        · have hL : (∑ r : σ, ∑ w : ν, -((if q = r ∧ v = w then p.ε q v else 0) *
              y (Sum.inl (r, w)))) = 0 :=
            Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun w _ ↦ by
              split_ifs with h
              · simp [y, ← h.2, hvv₀]
              · simp
          have hI : (∑ r : σ, ∑ w : ν, (if q = r ∧ v = w then p.γ q v + p.d q else 0) *
              y (Sum.inr (r, w))) = 0 :=
            Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun w _ ↦ by
              split_ifs with h
              · simp [y, ← h.2, hvv₀]
              · simp
          rw [hL, hI]
          simp [y, hvv₀]
    let α : ℝ := Finset.univ.sup' Finset.univ_nonempty
      (fun qv : σ × ν ↦ max (p.ε qv.1 qv.2 + p.d qv.1) (p.γ qv.1 qv.2 + p.d qv.1))
    let A : Matrix (InfIdx σ ν) (InfIdx σ ν) ℝ := (GMatrix p - WMatrix p) + α • 1
    have hA_nn : ∀ i j, 0 ≤ A i j := by
      rintro (⟨q, v⟩ | ⟨q, v⟩) (⟨r, w⟩ | ⟨r, w⟩)
      · dsimp [A]
        by_cases hqr : (q, v) = (r, w)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hqr
          have hle : p.ε q v + p.d q ≤ α :=
            (le_max_left _ _).trans (Finset.le_sup'
              (fun qv : σ × ν ↦ max (p.ε qv.1 qv.2 + p.d qv.1) (p.γ qv.1 qv.2 + p.d qv.1))
              (Finset.mem_univ (q, v)))
          simp only [GMatrix_inl_inl, WMatrix_inl_inl, W11Matrix_apply, ↓reduceIte, zero_sub,
            Matrix.one_apply_eq, mul_one]
          linarith
        · have hne : (Sum.inl (q, v) : InfIdx σ ν) ≠ Sum.inl (r, w) :=
            fun h ↦ hqr (Sum.inl.inj h)
          simp only [GMatrix_inl_inl, WMatrix_inl_inl, W11Matrix_apply, hqr, ↓reduceIte,
            sub_self, Matrix.one_apply_ne hne, mul_zero, add_zero, le_rfl]
      · simp only [A, Matrix.add_apply, Matrix.sub_apply, GMatrix_inl_inr, G12Matrix_apply,
          WMatrix_inl_inr, sub_zero, Matrix.smul_apply, Matrix.one_apply_ne Sum.inl_ne_inr,
          smul_zero, add_zero]
        split_ifs
        · exact mul_nonneg (S0_pos p q).le (p.hβ q r v)
        · exact le_rfl
      · simp only [A, Matrix.add_apply, Matrix.sub_apply, GMatrix_inr_inl, WMatrix_inr_inl,
          W21Matrix_apply, zero_sub, neg_neg, Matrix.smul_apply, Matrix.one_apply_ne Sum.inr_ne_inl,
          smul_zero, add_zero]
        split_ifs
        · exact (p.hε q v).le
        · exact le_rfl
      · dsimp [A]
        by_cases hqr : (q, v) = (r, w)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hqr
          have hle : p.γ q v + p.d q ≤ α :=
            (le_max_right _ _).trans (Finset.le_sup'
              (fun qv : σ × ν ↦ max (p.ε qv.1 qv.2 + p.d qv.1) (p.γ qv.1 qv.2 + p.d qv.1))
              (Finset.mem_univ (q, v)))
          simp only [GMatrix_inr_inr, WMatrix_inr_inr, W22Matrix_apply, ↓reduceIte, zero_sub,
            Matrix.one_apply_eq, mul_one]
          linarith
        · have hne : (Sum.inr (q, v) : InfIdx σ ν) ≠ Sum.inr (r, w) :=
            fun h ↦ hqr (Sum.inr.inj h)
          simp only [GMatrix_inr_inr, WMatrix_inr_inr, W22Matrix_apply, hqr, ↓reduceIte,
            sub_self, Matrix.one_apply_ne hne, mul_zero, add_zero, le_rfl]
    have hAy : (α + t) • y ≤ A *ᵥ y := fun i ↦ by
      have hcoord : (A *ᵥ y) i = ((GMatrix p - WMatrix p) *ᵥ y) i + α * y i := by
        simp only [A, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
      rw [hcoord]
      have hi := hGWy i
      simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
      linarith
    have hrad := Matrix.ofReal_le_spectralRadius_of_smul_le_mulVec hA_nn hy0 hyne hAy
    obtain ⟨r, hr0, hspecA, z, _, hzne, hAz⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hA_nn
    rw [hspecA] at hrad
    have hα_nonneg : 0 ≤ α := by
      have hle : p.ε q₀ v₀ + p.d q₀ ≤ α :=
        (le_max_left _ _).trans (Finset.le_sup'
          (fun qv : σ × ν ↦ max (p.ε qv.1 qv.2 + p.d qv.1) (p.γ qv.1 qv.2 + p.d qv.1))
          (Finset.mem_univ (q₀, v₀)))
      linarith [p.hε q₀ v₀, p.hd q₀]
    have hle_r : α + t ≤ r := (ENNReal.ofReal_le_ofReal_iff hr0).mp hrad
    refine ⟨r - α, z, by linarith, hzne, ?_⟩
    have hGWz : (GMatrix p - WMatrix p) *ᵥ z = A *ᵥ z - α • z := by
      simp [A, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [hGWz, hAz, sub_smul]

/-- When `1 < R0 p`, `dfeState p` is not Lyapunov stable for `slirVecField p`. -/
theorem dfe_not_isLyapunovStable_of_one_lt_R0 {σ ν : Type*}
    [Fintype σ] [Fintype ν] [DecidableEq σ] [DecidableEq ν]
    (p : ModelParams σ ν) (hR0 : 1 < R0 p) :
    ¬ ODE.IsLyapunovStable (slirVecField p) (dfeState p) := by
  obtain ⟨lam, z, hlam, hzne, hGWz⟩ := exists_pos_eigenvector_G_sub_W_of_one_lt_R0 p hR0
  let v : CompIdx σ ν → ℝ
    | CompIdx.S q =>
        -(∑ r : σ, ∑ w : ν, S0 p q * p.β q r w * z (Sum.inr (r, w))) / (lam + p.d q)
    | CompIdx.L q w => z (Sum.inl (q, w))
    | CompIdx.I q w => z (Sum.inr (q, w))
    | CompIdx.R q => (∑ w : ν, p.γ q w * z (Sum.inr (q, w))) / (lam + p.d q)
  have hvne : v ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hzne
    intro hv0
    rcases i with ⟨q, w⟩ | ⟨q, w⟩
    · exact hi (congrFun hv0 (CompIdx.L q w))
    · exact hi (congrFun hv0 (CompIdx.I q w))
  have hJv : dfeJacobian p *ᵥ v = lam • v := by
    ext c
    cases c with
    | S q =>
        have hden : lam + p.d q ≠ 0 := (add_pos hlam (p.hd q)).ne'
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
        rw [sum_compIdx]
        simp only [dfeJacobian_S_S, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte, dfeJacobian_S_L, Finset.sum_const_zero, dfeJacobian_S_I, dfeJacobian_S_R,
          add_zero]
        dsimp [v]
        have hsum : (∑ r : σ, ∑ w : ν, -(S0 p q * p.β q r w) * z (Sum.inr (r, w))) =
            -(∑ r : σ, ∑ w : ν, S0 p q * p.β q r w * z (Sum.inr (r, w))) := by
          simp only [neg_mul, Finset.sum_neg_distrib]
        rw [hsum]
        field_simp [hden]
        ring
    | L q w =>
        have hcoord := congrFun hGWz (Sum.inl (q, w))
        change ((GMatrix p - WMatrix p) *ᵥ z) (Sum.inl (q, w)) = (lam • v) (CompIdx.L q w)
          at hcoord
        rw [← hcoord]
        simp only [Matrix.mulVec, dotProduct]
        rw [sum_compIdx, sum_infIdx]
        simp only [dfeJacobian_L_S, zero_mul, Finset.sum_const_zero, zero_add, dfeJacobian_L_R,
          add_zero]
        congr 1
        · refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun w' _ ↦ ?_
          simp only [dfeJacobian_L_L, Matrix.sub_apply, GMatrix_inl_inl, WMatrix_inl_inl,
            W11Matrix_apply, Prod.mk.injEq, zero_sub, v]
          split_ifs <;> simp
        · refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun w' _ ↦ ?_
          simp only [dfeJacobian_L_I, Matrix.sub_apply, GMatrix_inl_inr, G12Matrix_apply,
            WMatrix_inl_inr, sub_zero, v]
    | I q w =>
        have hcoord := congrFun hGWz (Sum.inr (q, w))
        change ((GMatrix p - WMatrix p) *ᵥ z) (Sum.inr (q, w)) = (lam • v) (CompIdx.I q w)
          at hcoord
        rw [← hcoord]
        simp only [Matrix.mulVec, dotProduct]
        rw [sum_compIdx, sum_infIdx]
        simp only [dfeJacobian_I_S, zero_mul, Finset.sum_const_zero, zero_add, dfeJacobian_I_R,
          add_zero]
        congr 1
        · refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun w' _ ↦ ?_
          simp only [dfeJacobian_I_L, Matrix.sub_apply, GMatrix_inr_inl, WMatrix_inr_inl,
            W21Matrix_apply, zero_sub, neg_neg, v]
        · refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun w' _ ↦ ?_
          simp only [dfeJacobian_I_I, Matrix.sub_apply, GMatrix_inr_inr, WMatrix_inr_inr,
            W22Matrix_apply, Prod.mk.injEq, zero_sub, v]
          split_ifs <;> simp
    | R q =>
        have hden : lam + p.d q ≠ 0 := (add_pos hlam (p.hd q)).ne'
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
        rw [sum_compIdx]
        simp only [dfeJacobian_R_S, zero_mul, Finset.sum_const_zero, zero_add, dfeJacobian_R_L,
          dfeJacobian_R_I, ite_mul, dfeJacobian_R_R, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte]
        have hI : (∑ r : σ, ∑ w : ν, if q = r then p.γ q w * z (Sum.inr (r, w)) else 0) =
            ∑ w : ν, p.γ q w * z (Sum.inr (q, w)) := by
          rw [Finset.sum_eq_single q]
          · simp
          · intro r _ hqr; refine Finset.sum_eq_zero fun w _ ↦ by simp [Ne.symm hqr]
          · intro hq; exact absurd (Finset.mem_univ q) hq
        dsimp [v]
        rw [hI]
        field_simp [hden]
        ring
  exact ODE.not_isLyapunovStable_of_contDiffAt_matrix_mulVec_pos
    (slirVecField_dfeState p) (contDiff_slirVecField p).contDiffAt
    (hasFDerivAt_slirVecField_dfe p) ⟨lam, v, hlam, hvne, hJv⟩

/-- **Lemma 1 (`lem:las-multi-species`)**: `dfeState p` is locally asymptotically stable if
`R0 p < 1` and not Lyapunov stable (hence unstable) if `1 < R0 p`. -/
theorem lemma1_las_multi_species {σ ν : Type*}
    [Fintype σ] [Fintype ν] [DecidableEq σ] [DecidableEq ν] (p : ModelParams σ ν) :
    (R0 p < 1 → ODE.IsLocallyAsymptoticallyStable (slirVecField p) (dfeState p)) ∧
      (1 < R0 p → ¬ ODE.IsLyapunovStable (slirVecField p) (dfeState p)) :=
  ⟨dfe_isLocallyAsymptoticallyStable_of_R0_lt_one p,
    dfe_not_isLyapunovStable_of_one_lt_R0 p⟩

end SupercriticalLocal

end

end Papers.arxiv_2405_20264
