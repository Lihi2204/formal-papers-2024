module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florent Renac, "Maximum principle
   preserving time implicit DGSEM for nonlinear scalar conservation laws", arXiv:2406.14317,
   https://arxiv.org/abs/2406.14317. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_14317.SparseSpaceTimeAlgebra

/-!
# Sparse Low-Order Space-Time Implicit DGSEM: Direct `ν = 0` Uniqueness (Theorem 4.2)

Direct `ν = 0` M-matrix uniqueness (`unique_sparseSpaceTimeDGSEMSolution_mem_Icc`) for
`[m_bd, M_bd]`-valued solutions to the sparse low-order space-time implicit DGSEM
(`arXiv:2406.14317`, Remark `rk:sparse_low_order`, L1006–1009).
-/

public section

namespace Papers.arxiv_2406_14317

open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace Topology
open NumericalAnalysis.SummationByParts NumericalAnalysis.DiscontinuousGalerkin
open NumericalAnalysis.FiniteVolume

/-! ### 4. Direct `ν = 0` M-Matrix Uniqueness for Sparse Low-Order Space-Time DGSEM -/

section SparseUniqueness

private lemma spSkewFluxX_monotoneOn {K : Type*} {p : ℕ} (mesh : SparseDGSEMMesh K p)
    {f : ℝ → SpVec2} {ϑ : ℝ → ℝ} {m_bd M_bd Lf : ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    (hf : IsFluxLipschitzOn f m_bd M_bd Lf) {d : K → ℝ} {κ : K}
    (hd : 4 * Lf * entropyRatioBound ϑ m_bd M_bd * sparseMaxOffDiagDiffRatio p ≤ d κ)
    (i k j : Fin (p + 1)) {b : ℝ} (hb : b ∈ Set.Icc m_bd M_bd) :
    MonotoneOn (fun a ↦ sparseSkewFluxX mesh (ecFlux ϑ f) d κ i k j a b) (Set.Icc m_bd M_bd) := by
  have hLf := (isFluxLipschitzOn_iff f m_bd M_bd Lf).mp hf |>.1
  rw [show (fun a ↦ sparseSkewFluxX mesh (ecFlux ϑ f) d κ i k j a b) = fun a ↦
      (sparseStiffness p i k - sparseStiffness p k i) * ecFlux ϑ f a b (mesh.nXi κ i k j) +
      ((1 / 2 : ℝ) * d κ * ‖mesh.nXi κ i k j‖) * gllRefWeights p i * gllRefWeights p k *
        (a - b) from by ext a; rw [sparseSkewFluxX_def]; ring]
  exact monotoneOn_sparseSkew_add_visc mesh.hp (fun a b' ↦ ecFlux ϑ f a b' (mesh.nXi κ i k j))
    (mul_nonneg (mul_nonneg hLf (entropyRatioBound_nonneg hϑ m_bd M_bd)) (norm_nonneg _))
    (by nlinarith [norm_nonneg (mesh.nXi κ i k j)]) i k b fun _ ha₁ _ ha₂ ↦
      abs_ecFlux_sub_left_le hϑ hf ha₁ ha₂ hb _

private lemma spSkewFluxY_monotoneOn {K : Type*} {p : ℕ} (mesh : SparseDGSEMMesh K p)
    {f : ℝ → SpVec2} {ϑ : ℝ → ℝ} {m_bd M_bd Lf : ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    (hf : IsFluxLipschitzOn f m_bd M_bd Lf) {d : K → ℝ} {κ : K}
    (hd : 4 * Lf * entropyRatioBound ϑ m_bd M_bd * sparseMaxOffDiagDiffRatio p ≤ d κ)
    (i j k : Fin (p + 1)) {b : ℝ} (hb : b ∈ Set.Icc m_bd M_bd) :
    MonotoneOn (fun a ↦ sparseSkewFluxY mesh (ecFlux ϑ f) d κ i j k a b) (Set.Icc m_bd M_bd) := by
  have hLf := (isFluxLipschitzOn_iff f m_bd M_bd Lf).mp hf |>.1
  rw [show (fun a ↦ sparseSkewFluxY mesh (ecFlux ϑ f) d κ i j k a b) = fun a ↦
      (sparseStiffness p j k - sparseStiffness p k j) * ecFlux ϑ f a b (mesh.nEta κ i j k) +
      ((1 / 2 : ℝ) * d κ * ‖mesh.nEta κ i j k‖) * gllRefWeights p j * gllRefWeights p k *
        (a - b) from by ext a; rw [sparseSkewFluxY_def]; ring]
  exact monotoneOn_sparseSkew_add_visc mesh.hp (fun a b' ↦ ecFlux ϑ f a b' (mesh.nEta κ i j k))
    (mul_nonneg (mul_nonneg hLf (entropyRatioBound_nonneg hϑ m_bd M_bd)) (norm_nonneg _))
    (by nlinarith [norm_nonneg (mesh.nEta κ i j k)]) j k b fun _ ha₁ _ ha₂ ↦
      abs_ecFlux_sub_left_le hϑ hf ha₁ ha₂ hb _

private lemma spSpatial_cell_sign_residual_ge {K : Type*} {p : ℕ} (mesh : SparseDGSEMMesh K p)
    {f : ℝ → SpVec2} {hIf : ℝ → ℝ → SpVec2 → ℝ} {ϑ : ℝ → ℝ} {m_bd M_bd Lf : ℝ}
    (hϑ : IsStrictConvexEntropy ϑ) (hf : IsFluxLipschitzOn f m_bd M_bd Lf) (d : K → ℝ)
    (u w : SpDGField K p) (κ : K) (hu : ∀ i j, u κ i j ∈ Set.Icc m_bd M_bd)
    (hw : ∀ i j, w κ i j ∈ Set.Icc m_bd M_bd)
    (hd : 4 * Lf * entropyRatioBound ϑ m_bd M_bd * sparseMaxOffDiagDiffRatio p ≤ d κ)
    (s : Fin (p + 1) → Fin (p + 1) → ℝ) (hs_abs : ∀ i j, |s i j| ≤ 1)
    (hs_pos : ∀ i j, w κ i j < u κ i j → s i j = 1)
    (hs_neg : ∀ i j, u κ i j < w κ i j → s i j = -1) :
    ∑ e : EdgeSide, ∑ k : Fin (p + 1), gllRefWeights p k * mesh.faceJac κ e k *
        s (edgeNode p e k).1 (edgeNode p e k).2 *
        (hIf (u κ (edgeNode p e k).1 (edgeNode p e k).2) (sparseOuterTrace mesh u κ e k)
            (mesh.faceNormal κ e k) -
          hIf (w κ (edgeNode p e k).1 (edgeNode p e k).2) (sparseOuterTrace mesh w κ e k)
            (mesh.faceNormal κ e k)) ≤
      ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), s i j *
        ((sparseDgsemResidual mesh f (ecFlux ϑ f) hIf u κ i j +
            sparseDgsemGraphViscosity mesh d u κ i j) -
          (sparseDgsemResidual mesh f (ecFlux ϑ f) hIf w κ i j +
            sparseDgsemGraphViscosity mesh d w κ i j)) := by
  let faceTerm (i j : Fin (p + 1)) (e : EdgeSide) (k : Fin (p + 1)) : ℝ :=
    gllRefWeights p k * mesh.faceJac κ e k *
      (hIf (u κ i j) (sparseOuterTrace mesh u κ e k) (mesh.faceNormal κ e k) -
        hIf (w κ i j) (sparseOuterTrace mesh w κ e k) (mesh.faceNormal κ e k))
  have hsplit : ∀ i j : Fin (p + 1),
      (sparseDgsemResidual mesh f (ecFlux ϑ f) hIf u κ i j +
          sparseDgsemGraphViscosity mesh d u κ i j) -
        (sparseDgsemResidual mesh f (ecFlux ϑ f) hIf w κ i j +
          sparseDgsemGraphViscosity mesh d w κ i j) =
      gllRefWeights p j * ∑ k,
          (sparseSkewFluxX mesh (ecFlux ϑ f) d κ i k j (u κ i j) (u κ k j) -
            sparseSkewFluxX mesh (ecFlux ϑ f) d κ i k j (w κ i j) (w κ k j)) +
        gllRefWeights p i * ∑ k,
          (sparseSkewFluxY mesh (ecFlux ϑ f) d κ i j k (u κ i j) (u κ i k) -
            sparseSkewFluxY mesh (ecFlux ϑ f) d κ i j k (w κ i j) (w κ i k)) +
        ∑ e, ∑ k, if (i, j) = edgeNode p e k then faceTerm i j e k else 0 := fun i j ↦ by
    rw [sparseDgsemResidual_add_graphViscosity_eq_skew mesh f (ecFlux ϑ f) hIf d u κ i j
        (fun _ _ _ ↦ ecFlux_self hϑ f _ _),
      sparseDgsemResidual_add_graphViscosity_eq_skew mesh f (ecFlux ϑ f) hIf d w κ i j
        (fun _ _ _ ↦ ecFlux_self hϑ f _ _), show ∀ a₁ b₁ c₁ a₂ b₂ c₂ : ℝ,
        (a₁ + b₁ + c₁) - (a₂ + b₂ + c₂) = (a₁ - a₂) + (b₁ - b₂) + (c₁ - c₂) from
          fun _ _ _ _ _ _ ↦ by ring]
    simp_rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      dsimp only [faceTerm]; split_ifs <;> ring
  simp_rw [hsplit, mul_add, Finset.sum_add_distrib]
  have hX_nn : 0 ≤ ∑ i, ∑ j, s i j * (gllRefWeights p j * ∑ k,
      (sparseSkewFluxX mesh (ecFlux ϑ f) d κ i k j (u κ i j) (u κ k j) -
        sparseSkewFluxX mesh (ecFlux ϑ f) d κ i k j (w κ i j) (w κ k j))) := by
    rw [Finset.sum_comm]; refine Finset.sum_nonneg fun j _ ↦ (mul_nonneg
      (gllRefWeights_pos mesh.hp j).le (sum_sign_mul_skew_nonneg (fun _ _ ↦ (1 : ℝ))
      (fun _ _ ↦ zero_le_one) (fun _ _ ↦ rfl) _
      (fun i k a b ↦ by rw [sparseSkewFluxX_skew mesh d κ i k j a b (ecFlux_symm ϑ f _ _ _),
        neg_neg]) (fun i k _ hb ↦ spSkewFluxX_monotoneOn mesh hϑ hf hd i k j hb)
      (fun i ↦ u κ i j) (fun i ↦ w κ i j) (fun i ↦ hu i j) (fun i ↦ hw i j) (fun i ↦ s i j)
      (fun i ↦ hs_abs i j) (fun i ↦ hs_pos i j) (fun i ↦ hs_neg i j))).trans_eq <| by
      simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
  have hY_nn : 0 ≤ ∑ i, ∑ j, s i j * (gllRefWeights p i * ∑ k,
      (sparseSkewFluxY mesh (ecFlux ϑ f) d κ i j k (u κ i j) (u κ i k) -
        sparseSkewFluxY mesh (ecFlux ϑ f) d κ i j k (w κ i j) (w κ i k))) :=
    Finset.sum_nonneg fun i _ ↦ (mul_nonneg (gllRefWeights_pos mesh.hp i).le
      (sum_sign_mul_skew_nonneg (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one) (fun _ _ ↦ rfl) _
      (fun j k a b ↦ by rw [sparseSkewFluxY_skew mesh d κ i j k a b (ecFlux_symm ϑ f _ _ _),
        neg_neg]) (fun j k _ hb ↦ spSkewFluxY_monotoneOn mesh hϑ hf hd i j k hb)
      (fun j ↦ u κ i j) (fun j ↦ w κ i j) (fun j ↦ hu i j) (fun j ↦ hw i j) (fun j ↦ s i j)
      (fun j ↦ hs_abs i j) (fun j ↦ hs_pos i j) (fun j ↦ hs_neg i j))).trans_eq <| by
      simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
  have hSurf_eq : ∑ i, ∑ j, s i j * ∑ e : EdgeSide, ∑ k : Fin (p + 1),
      (if (i, j) = edgeNode p e k then faceTerm i j e k else 0) =
      ∑ e : EdgeSide, ∑ k : Fin (p + 1), gllRefWeights p k * mesh.faceJac κ e k *
        s (edgeNode p e k).1 (edgeNode p e k).2 *
        (hIf (u κ (edgeNode p e k).1 (edgeNode p e k).2) (sparseOuterTrace mesh u κ e k)
            (mesh.faceNormal κ e k) -
          hIf (w κ (edgeNode p e k).1 (edgeNode p e k).2) (sparseOuterTrace mesh w κ e k)
            (mesh.faceNormal κ e k)) := by
    rw [← sum_ij_edgeSide_ite_eq p]; simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    split_ifs with h
    · rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩; dsimp only [faceTerm]; ring
    · rw [mul_zero]
  linarith

private lemma spOpp_interface_sign_bound {a₁ a₂ b₁ b₂ φ₁ φ₂ s₁ s₂ L₁ L₂ : ℝ}
    {f : ℝ → SpVec2} {m_bd M_bd : ℝ} {hIf : ℝ → ℝ → SpVec2 → ℝ}
    (hMono : IsMonotoneInterfaceFlux f m_bd M_bd L₁ L₂ hIf) {n : SpVec2} (hn : ‖n‖ = 1)
    (ha₁ : a₁ ∈ Set.Icc m_bd M_bd) (ha₂ : a₂ ∈ Set.Icc m_bd M_bd)
    (hb₁ : b₁ ∈ Set.Icc m_bd M_bd) (hb₂ : b₂ ∈ Set.Icc m_bd M_bd) (hφ₁ : 0 ≤ φ₁) (hφ₂ : 0 ≤ φ₂)
    (hs₁_abs : |s₁| ≤ 1) (hs₁_pos : a₂ < a₁ → s₁ = 1) (hs₁_neg : a₁ < a₂ → s₁ = -1)
    (hs₂_abs : |s₂| ≤ 1) (hs₂_pos : b₂ < b₁ → s₂ = 1) (hs₂_neg : b₁ < b₂ → s₂ = -1) :
    -|φ₁ - φ₂| * (L₁ * |a₁ - a₂| + L₂ * |b₁ - b₂|) ≤
      φ₁ * s₁ * (hIf a₁ b₁ n - hIf a₂ b₂ n) - φ₂ * s₂ * (hIf a₁ b₁ n - hIf a₂ b₂ n) := by
  have hS := hMono.toScalar hn; let F := hIf a₁ b₁ n - hIf a₂ b₂ n
  let F₁ := hIf a₁ b₁ n - hIf a₂ b₁ n; let F₂ := hIf a₂ b₁ n - hIf a₂ b₂ n
  let F₃ := hIf a₁ b₁ n - hIf a₁ b₂ n; let F₄ := hIf a₁ b₂ n - hIf a₂ b₂ n
  have hF₁₂ : F = F₁ + F₂ := by dsimp only [F, F₁, F₂]; ring
  have hF₃₄ : F = F₃ + F₄ := by dsimp only [F, F₃, F₄]; ring
  have hA : ∀ v ∈ Set.Icc m_bd M_bd, s₁ * (hIf a₁ v n - hIf a₂ v n) =
      |hIf a₁ v n - hIf a₂ v n| := fun v hv ↦ by
    rcases lt_trichotomy a₁ a₂ with h | rfl | h
    · rw [hs₁_neg h, neg_one_mul, neg_sub, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (hS.mono_left ha₁ ha₂ hv h.le))]
    · simp
    · rw [hs₁_pos h, one_mul, abs_of_nonneg (sub_nonneg.mpr (hS.mono_left ha₂ ha₁ hv h.le))]
  have hB : ∀ u ∈ Set.Icc m_bd M_bd, -s₂ * (hIf u b₁ n - hIf u b₂ n) =
      |hIf u b₁ n - hIf u b₂ n| := fun u hu ↦ by
    rcases lt_trichotomy b₁ b₂ with h | rfl | h
    · rw [hs₂_neg h, neg_neg, one_mul,
        abs_of_nonneg (sub_nonneg.mpr (hS.anti_right hu hb₁ hb₂ h.le))]
    · simp
    · rw [hs₂_pos h, neg_mul, one_mul, neg_sub, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (hS.anti_right hu hb₂ hb₁ h.le))]
  have neg_abs {s z : ℝ} (hs : |s| ≤ 1) : -|z| ≤ s * z := by
    have h1 : -(s * z) ≤ |s * z| := neg_le_abs _; rw [abs_mul] at h1
    linarith [(mul_le_mul_of_nonneg_right hs (abs_nonneg z)).trans_eq (one_mul _)]
  have hs₁_ge : (|F₁| + |F₄|) - (|F₂| + |F₃|) ≤ 2 * (s₁ * F) := by
    linarith [neg_abs (z := F₂) hs₁_abs, neg_abs (z := F₃) hs₁_abs,
      show s₁ * F = |F₁| + s₁ * F₂ by rw [hF₁₂, mul_add, hA b₁ hb₁],
      show s₁ * F = s₁ * F₃ + |F₄| by rw [hF₃₄, mul_add, hA b₂ hb₂]]
  have hs₂_ge : (|F₂| + |F₃|) - (|F₁| + |F₄|) ≤ 2 * (-s₂ * F) := by
    linarith [neg_abs (z := F₁) (by rwa [abs_neg]), neg_abs (z := F₄) (by rwa [abs_neg]),
      show -s₂ * F = -s₂ * F₁ + |F₂| by rw [hF₁₂, mul_add, hB a₂ ha₂],
      show -s₂ * F = |F₃| + -s₂ * F₄ by rw [hF₃₄, mul_add, hB a₁ ha₁]]
  have hcomb : (φ₁ - φ₂) * ((|F₁| + |F₄|) - (|F₂| + |F₃|)) ≤ 2 * (φ₁ * s₁ * F - φ₂ * s₂ * F) := by
    linarith [mul_le_mul_of_nonneg_left hs₁_ge hφ₁, mul_le_mul_of_nonneg_left hs₂_ge hφ₂]
  have hsum_abs : |(|F₁| + |F₄|) - (|F₂| + |F₃|)| ≤ 2 * (L₁ * |a₁ - a₂| + L₂ * |b₁ - b₂|) := by
    rw [abs_le]; constructor <;> linarith [hS.lip_left ha₁ ha₂ hb₁, hS.lip_left ha₁ ha₂ hb₂,
      hS.lip_right ha₂ hb₁ hb₂, hS.lip_right ha₁ hb₁ hb₂, abs_nonneg F₁, abs_nonneg F₂,
      abs_nonneg F₃, abs_nonneg F₄]
  have hmul := mul_le_mul_of_nonneg_left hsum_abs (abs_nonneg (φ₁ - φ₂))
  have hneg : -(|φ₁ - φ₂| * |(|F₁| + |F₄|) - (|F₂| + |F₃|)|) ≤
      (φ₁ - φ₂) * ((|F₁| + |F₄|) - (|F₂| + |F₃|)) := by rw [← abs_mul]; exact neg_abs_le _
  dsimp only [F] at hcomb; linarith

private lemma spSummable_edge_bound {K : Type*} {p : ℕ} (mesh : SparseDGSEMMesh K p) {γ : ℝ}
    (hγ : 0 < γ) {C : ℝ} (hC : 0 ≤ C) (g : K → EdgeSide → Fin (p + 1) → ℝ) (hg : ∀ κ e k,
      |g κ e k| ≤ C * sparseCellExpWeight mesh γ κ * gllRefWeights p k * mesh.faceJac κ e k) :
    Summable (fun κ : K ↦ ∑ e : EdgeSide, ∑ k : Fin (p + 1), |g κ e k|) := by
  have hconst : 0 ≤ C * (mesh.h / mesh.β) / (mesh.β * mesh.h ^ 2) := by
    positivity [mesh.h_pos, mesh.β_pos]
  refine Summable.of_nonneg_of_le
    (fun κ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (fun κ ↦ ?_) ((summable_sparseCellMeasure_mul_sparseCellExpWeight mesh hγ).mul_left
      (C * (mesh.h / mesh.β) / (mesh.β * mesh.h ^ 2)))
  have hface_sum : ∑ e : EdgeSide, ∑ k : Fin (p + 1), gllRefWeights p k * mesh.faceJac κ e k ≤
      mesh.h / mesh.β := by
    have he : ∀ e : EdgeSide, ∑ k : Fin (p + 1), gllRefWeights p k * mesh.faceJac κ e k ≤
        mesh.h / (4 * mesh.β) := fun e ↦ (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
      (mesh.faceJac_upper κ e k) (gllRefWeights_pos mesh.hp k).le).trans_eq <| by
      rw [← Finset.sum_mul, sum_gllRefWeights mesh.hp]; ring
    have h4 : (∑ _ : EdgeSide, (mesh.h / (4 * mesh.β))) = mesh.h / mesh.β := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_congr edgeSideEquivFin,
        Fintype.card_fin, nsmul_eq_mul]; field_simp [mesh.β_pos.ne']; ring
    exact (Finset.sum_le_sum fun e _ ↦ he e).trans_eq h4
  have hφ_nn := (sparseCellExpWeight_pos mesh hγ κ).le
  have hκ_pos : 0 < mesh.β * mesh.h ^ 2 := mul_pos mesh.β_pos (sq_pos_of_pos mesh.h_pos)
  calc ∑ e, ∑ k, |g κ e k| ≤ C * sparseCellExpWeight mesh γ κ *
        ∑ e, ∑ k, gllRefWeights p k * mesh.faceJac κ e k := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_le_sum fun _ _ ↦
          Finset.sum_le_sum fun _ _ ↦ (hg _ _ _).trans_eq (by ring)
    _ ≤ C * (mesh.h / mesh.β) * sparseCellExpWeight mesh γ κ := by
        linarith [mul_le_mul_of_nonneg_left hface_sum (mul_nonneg hC hφ_nn)]
    _ = (C * (mesh.h / mesh.β) / (mesh.β * mesh.h ^ 2)) *
          ((mesh.β * mesh.h ^ 2) * sparseCellExpWeight mesh γ κ) := by field_simp [hκ_pos.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (sparseCellMeasure_ge mesh κ) hφ_nn) hconst

private lemma spSummable_edge_opp_bound {K : Type*} {p : ℕ} (mesh : SparseDGSEMMesh K p) {γ C : ℝ}
    (hγ : 0 < γ) (hC : 0 ≤ C) (g : K → EdgeSide → Fin (p + 1) → ℝ) (hg : ∀ κ e k, |g κ e k| ≤
      C * sparseCellExpWeight mesh γ κ * gllRefWeights p k * mesh.faceJac κ e k) :
    Summable (fun κ : K ↦ ∑ e : EdgeSide, ∑ k : Fin (p + 1),
      |g (mesh.opp (κ, e, k)).1 (mesh.opp (κ, e, k)).2.1 (mesh.opp (κ, e, k)).2.2|) := by
  have hrexp : 0 ≤ Real.exp (3 * γ * mesh.h) - Real.exp (-γ * mesh.h) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith [mesh.h_pos]))
  refine spSummable_edge_bound mesh hγ
    (mul_nonneg hC (add_nonneg zero_le_one hrexp)) _ fun κ e k ↦ ?_
  have hopp := hg (mesh.opp (κ, e, k)).1 (mesh.opp (κ, e, k)).2.1 (mesh.opp (κ, e, k)).2.2
  rw [mesh.opp_weight, mesh.opp_faceJac] at hopp
  have hφ : sparseCellExpWeight mesh γ (mesh.opp (κ, e, k)).1 ≤
      (1 + (Real.exp (3 * γ * mesh.h) - Real.exp (-γ * mesh.h))) *
        sparseCellExpWeight mesh γ κ := by
    linarith [(le_abs_self _).trans ((abs_sub_comm _ _).trans_le
      (abs_sparseCellExpWeight_sub_opp_le mesh hγ κ e k))]
  exact hopp.trans <| (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hφ hC) (gllRefWeights_pos mesh.hp k).le)
    (mesh.faceJac_pos κ e k).le).trans_eq (by ring)

private lemma spSpatial_slice_weighted_bound {K : Type*} {p : ℕ} (mesh : SparseDGSEMMesh K p)
    {f : ℝ → SpVec2} (hIf : ℝ → ℝ → SpVec2 → ℝ) {ϑ : ℝ → ℝ} {m_bd M_bd Lf L₁ L₂ γ : ℝ}
    (hmM : m_bd < M_bd) (hγ : 0 < γ) (hϑ : IsStrictConvexEntropy ϑ)
    (hf : IsFluxLipschitzOn f m_bd M_bd Lf) (hMono : IsMonotoneInterfaceFlux f m_bd M_bd L₁ L₂ hIf)
    (d : K → ℝ)
    (hd : ∀ κ, 4 * Lf * entropyRatioBound ϑ m_bd M_bd * sparseMaxOffDiagDiffRatio p ≤ d κ)
    (u w : SpDGField K p) (hu : ∀ κ i j, u κ i j ∈ Set.Icc m_bd M_bd)
    (hw : ∀ κ i j, w κ i j ∈ Set.Icc m_bd M_bd) (s : K → Fin (p + 1) → Fin (p + 1) → ℝ)
    (hs_abs : ∀ κ i j, |s κ i j| ≤ 1) (hs_pos : ∀ κ i j, w κ i j < u κ i j → s κ i j = 1)
    (hs_neg : ∀ κ i j, u κ i j < w κ i j → s κ i j = -1)
    (hφs_sum : Summable fun κ : K ↦ ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
      sparseCellExpWeight mesh γ κ * s κ i j *
        ((sparseDgsemResidual mesh f (ecFlux ϑ f) hIf u κ i j +
            sparseDgsemGraphViscosity mesh d u κ i j) -
          (sparseDgsemResidual mesh f (ecFlux ϑ f) hIf w κ i j +
            sparseDgsemGraphViscosity mesh d w κ i j)))
    (hD_sum : Summable fun κ : K ↦ ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
      sparseCellExpWeight mesh γ κ * |u κ i j - w κ i j|) :
    -((1 / 2 : ℝ) * (L₁ + L₂) * (Real.exp (3 * γ * mesh.h) - Real.exp (-γ * mesh.h)) *
        (mesh.h / mesh.β) * ∑' κ : K, ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
          sparseCellExpWeight mesh γ κ * |u κ i j - w κ i j|) ≤
      ∑' κ : K, ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
        sparseCellExpWeight mesh γ κ * s κ i j *
          ((sparseDgsemResidual mesh f (ecFlux ϑ f) hIf u κ i j +
              sparseDgsemGraphViscosity mesh d u κ i j) -
            (sparseDgsemResidual mesh f (ecFlux ϑ f) hIf w κ i j +
              sparseDgsemGraphViscosity mesh d w κ i j)) := by
  obtain ⟨hL₁, hL₂, _, hIf_opp, _⟩ := (isMonotoneInterfaceFlux_iff f m_bd M_bd L₁ L₂ hIf).mp hMono
  let φ : K → ℝ := sparseCellExpWeight mesh γ; let en := edgeNode p
  let rexp : ℝ := Real.exp (3 * γ * mesh.h) - Real.exp (-γ * mesh.h)
  have hφ_pos : ∀ κ, 0 < φ κ := fun κ ↦ sparseCellExpWeight_pos mesh hγ κ
  have hrexp : 0 ≤ rexp := sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith [mesh.h_pos]))
  have hbd : ∀ κ i j, |u κ i j - w κ i j| ≤ M_bd - m_bd := fun κ i j ↦ abs_le.mpr
    ⟨by linarith [(hu κ i j).1, (hw κ i j).2], by linarith [(hu κ i j).2, (hw κ i j).1]⟩
  have hOT : ∀ z, (∀ κ i j, z κ i j ∈ Set.Icc m_bd M_bd) → ∀ κ e k,
      sparseOuterTrace mesh z κ e k ∈ Set.Icc m_bd M_bd :=
    fun z hz κ e k ↦ sparseOuterTrace_mem_Icc mesh hz κ e k
  let edgeG : K → EdgeSide → Fin (p + 1) → ℝ := fun κ e k ↦
    φ κ * gllRefWeights p k * mesh.faceJac κ e k * s κ (en e k).1 (en e k).2 *
      (hIf (u κ (en e k).1 (en e k).2) (sparseOuterTrace mesh u κ e k) (mesh.faceNormal κ e k) -
        hIf (w κ (en e k).1 (en e k).2) (sparseOuterTrace mesh w κ e k) (mesh.faceNormal κ e k))
  let errTerm : K → EdgeSide → Fin (p + 1) → ℝ := fun κ e k ↦
    gllRefWeights p k * mesh.faceJac κ e k * |φ κ - φ (mesh.opp (κ, e, k)).1| *
      |u κ (en e k).1 (en e k).2 - w κ (en e k).1 (en e k).2|
  let oppFn (g : K → EdgeSide → Fin (p + 1) → ℝ) : K → EdgeSide → Fin (p + 1) → ℝ :=
    fun κ e k ↦ g (mesh.opp (κ, e, k)).1 (mesh.opp (κ, e, k)).2.1 (mesh.opp (κ, e, k)).2.2
  have hedge_bd : ∀ κ e k, |edgeG κ e k| ≤
      ((L₁ + L₂) * (M_bd - m_bd)) * φ κ * gllRefWeights p k * mesh.faceJac κ e k := fun κ e k ↦ by
    have hS := hMono.toScalar (mesh.faceNormal_norm κ e k); let i := (en e k).1; let j := (en e k).2
    have hif_bd : |hIf (u κ i j) (sparseOuterTrace mesh u κ e k) (mesh.faceNormal κ e k) -
        hIf (w κ i j) (sparseOuterTrace mesh w κ e k) (mesh.faceNormal κ e k)| ≤
        (L₁ + L₂) * (M_bd - m_bd) := by
      have hou : |sparseOuterTrace mesh u κ e k - sparseOuterTrace mesh w κ e k| ≤ M_bd - m_bd := by
        simp_rw [sparseOuterTrace_def]; exact hbd _ _ _
      nlinarith [hS.lip_left (hu κ i j) (hw κ i j) (hOT u hu κ e k),
        hS.lip_right (hw κ i j) (hOT u hu κ e k) (hOT w hw κ e k),
        abs_sub_le (hIf (u κ i j) (sparseOuterTrace mesh u κ e k) (mesh.faceNormal κ e k))
          (hIf (w κ i j) (sparseOuterTrace mesh u κ e k) (mesh.faceNormal κ e k))
          (hIf (w κ i j) (sparseOuterTrace mesh w κ e k) (mesh.faceNormal κ e k)), hbd κ i j]
    have hwJ := mul_nonneg (mul_nonneg (hφ_pos κ).le (gllRefWeights_pos mesh.hp k).le)
      (mesh.faceJac_pos κ e k).le
    dsimp only [edgeG]; rw [mul_assoc, abs_mul, abs_of_nonneg hwJ, abs_mul]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul (hs_abs κ i j) hif_bd (abs_nonneg _) zero_le_one)
      hwJ).trans_eq (by ring)
  have sum_abs_sum : ∀ g : K → EdgeSide → Fin (p + 1) → ℝ,
      Summable (fun κ ↦ ∑ e, ∑ k, |g κ e k|) → Summable (fun κ ↦ ∑ e, ∑ k, g κ e k) :=
    fun _ hg ↦ Summable.of_abs <| Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
        Finset.abs_sum_le_sum_abs _ _)) hg
  have hC1 : 0 ≤ (L₁ + L₂) * (M_bd - m_bd) :=
    mul_nonneg (add_nonneg hL₁ hL₂) (sub_nonneg.mpr hmM.le)
  have hedge_sum := spSummable_edge_bound mesh hγ hC1 edgeG hedge_bd
  have hG_sum := sum_abs_sum edgeG hedge_sum
  have hG_opp_sum := sum_abs_sum (oppFn edgeG)
    (spSummable_edge_opp_bound mesh hγ hC1 edgeG hedge_bd)
  have herr_nn : ∀ κ e k, 0 ≤ errTerm κ e k := fun κ e k ↦ mul_nonneg (mul_nonneg (mul_nonneg
    (gllRefWeights_pos mesh.hp k).le (mesh.faceJac_pos κ e k).le) (abs_nonneg _)) (abs_nonneg _)
  have herr_bd : ∀ κ e k, |errTerm κ e k| ≤
      (rexp * (M_bd - m_bd)) * φ κ * gllRefWeights p k * mesh.faceJac κ e k := fun κ e k ↦ by
    rw [abs_of_nonneg (herr_nn κ e k)]
    have hwJ := mul_nonneg (gllRefWeights_pos mesh.hp k).le (mesh.faceJac_pos κ e k).le
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (abs_sparseCellExpWeight_sub_opp_le mesh hγ κ e k)
      hwJ) (hbd κ _ _) (abs_nonneg _) (mul_nonneg hwJ (mul_nonneg hrexp (hφ_pos κ).le))).trans_eq
      (by ring)
  have hC2 : 0 ≤ rexp * (M_bd - m_bd) := mul_nonneg hrexp (sub_nonneg.mpr hmM.le)
  have herr_sum := sum_abs_sum errTerm (spSummable_edge_bound mesh hγ hC2 errTerm herr_bd)
  have herr_opp_sum := sum_abs_sum (oppFn errTerm)
    (spSummable_edge_opp_bound mesh hγ hC2 errTerm herr_bd)
  have htsum_edge_le : ∑' κ : K, ∑ e, ∑ k, edgeG κ e k ≤ ∑' κ : K, ∑ i, ∑ j, φ κ * s κ i j *
      ((sparseDgsemResidual mesh f (ecFlux ϑ f) hIf u κ i j +
          sparseDgsemGraphViscosity mesh d u κ i j) -
        (sparseDgsemResidual mesh f (ecFlux ϑ f) hIf w κ i j +
          sparseDgsemGraphViscosity mesh d w κ i j)) :=
    hG_sum.tsum_le_tsum (fun κ ↦ by
      have hmul := mul_le_mul_of_nonneg_left (spSpatial_cell_sign_residual_ge mesh (hIf := hIf)
        hϑ hf d u w κ (hu κ) (hw κ) (hd κ) (s κ) (hs_abs κ) (hs_pos κ) (hs_neg κ)) (hφ_pos κ).le
      simp_rw [Finset.mul_sum] at hmul
      exact (hmul.trans_eq' (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        dsimp only [edgeG]; ring)).trans_eq (Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring)) hφs_sum
  have hpair_ge : ∀ κ e k, -(L₁ * errTerm κ e k + L₂ * oppFn errTerm κ e k) ≤
      edgeG κ e k + oppFn edgeG κ e k := fun κ e k ↦ by
    let t := mesh.opp (κ, e, k); let κ' := t.1; let e' := t.2.1; let k' := t.2.2
    have hinv : mesh.opp (κ', e', k') = (κ, e, k) := mesh.opp_involutive (κ, e, k)
    let a₁ := u κ (en e k).1 (en e k).2; let a₂ := w κ (en e k).1 (en e k).2
    let b₁ := sparseOuterTrace mesh u κ e k; let b₂ := sparseOuterTrace mesh w κ e k
    have hopp : ∀ a b, a ∈ Set.Icc m_bd M_bd → b ∈ Set.Icc m_bd M_bd →
        hIf b a (-mesh.faceNormal κ e k) = -hIf a b (mesh.faceNormal κ e k) := fun a b ha hb ↦ by
      simpa [neg_neg] using hIf_opp b hb a ha (-mesh.faceNormal κ e k)
        (by rw [norm_neg, mesh.faceNormal_norm κ e k])
    have hb1_eq : u κ' (en e' k').1 (en e' k').2 = b₁ := by
      dsimp only [b₁]; rw [sparseOuterTrace_def]
    have hb2_eq : w κ' (en e' k').1 (en e' k').2 = b₂ := by
      dsimp only [b₂]; rw [sparseOuterTrace_def]
    have hmul := mul_le_mul_of_nonneg_left (spOpp_interface_sign_bound hMono
      (mesh.faceNormal_norm κ e k) (hu κ _ _) (hw κ _ _) (hOT u hu κ e k) (hOT w hw κ e k)
      (hφ_pos κ).le (hφ_pos κ').le (hs_abs κ (en e k).1 (en e k).2)
      (fun h ↦ hs_pos κ (en e k).1 (en e k).2 h) (fun h ↦ hs_neg κ (en e k).1 (en e k).2 h)
      (hs_abs κ' (en e' k').1 (en e' k').2)
      (fun h ↦ hs_pos κ' (en e' k').1 (en e' k').2 (by rw [hb1_eq, hb2_eq]; exact h))
      (fun h ↦ hs_neg κ' (en e' k').1 (en e' k').2 (by rw [hb1_eq, hb2_eq]; exact h)))
      (mul_nonneg (gllRefWeights_pos mesh.hp k).le (mesh.faceJac_pos κ e k).le)
    rw [add_comm (edgeG κ e k), show oppFn edgeG κ e k + edgeG κ e k = gllRefWeights p k *
        mesh.faceJac κ e k * (φ κ * s κ (en e k).1 (en e k).2 * (hIf a₁ b₁
          (mesh.faceNormal κ e k) - hIf a₂ b₂ (mesh.faceNormal κ e k)) - φ κ' *
          s κ' (en e' k').1 (en e' k').2 * (hIf a₁ b₁ (mesh.faceNormal κ e k) -
            hIf a₂ b₂ (mesh.faceNormal κ e k))) by
      change edgeG κ' e' k' + edgeG κ e k = _; dsimp only [edgeG]
      rw [mesh.opp_weight, mesh.opp_faceJac, mesh.opp_faceNormal,
        show sparseOuterTrace mesh u κ' e' k' = a₁ by rw [sparseOuterTrace_def, hinv],
        show sparseOuterTrace mesh w κ' e' k' = a₂ by rw [sparseOuterTrace_def, hinv], hb1_eq,
        hb2_eq, hopp a₁ b₁ (hu κ _ _) (hOT u hu κ e k), hopp a₂ b₂ (hw κ _ _) (hOT w hw κ e k)]
      dsimp only [a₁, a₂]; ring, ← show gllRefWeights p k * mesh.faceJac κ e k *
        (-|φ κ - φ κ'| * (L₁ * |a₁ - a₂| + L₂ * |b₁ - b₂|)) =
        -(L₁ * errTerm κ e k + L₂ * oppFn errTerm κ e k) by
      change _ = -(L₁ * errTerm κ e k + L₂ * errTerm κ' e' k'); dsimp only [errTerm]
      rw [mesh.opp_weight, mesh.opp_faceJac, congrArg Prod.fst hinv,
        abs_sub_comm (φ κ') (φ κ), hb1_eq, hb2_eq]; dsimp only [a₁, a₂, κ', t]; ring]
    exact hmul
  have hLHS_κ : ∀ κ, ∑ e, ∑ k, -(L₁ * errTerm κ e k + L₂ * oppFn errTerm κ e k) =
      -(L₁ * ∑ e, ∑ k, errTerm κ e k + L₂ * ∑ e, ∑ k, oppFn errTerm κ e k) := fun _ ↦ by
    simp_rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hRHS_κ : ∀ κ, ∑ e, ∑ k, (edgeG κ e k + oppFn edgeG κ e k) =
      (∑ e, ∑ k, edgeG κ e k) + ∑ e, ∑ k, oppFn edgeG κ e k :=
    fun _ ↦ by simp_rw [Finset.sum_add_distrib]
  have htsum_ineq := (((herr_sum.mul_left L₁).add (herr_opp_sum.mul_left L₂)).neg.congr
      fun κ ↦ (hLHS_κ κ).symm).tsum_le_tsum
    (fun κ ↦ Finset.sum_le_sum fun e _ ↦ Finset.sum_le_sum fun k _ ↦ hpair_ge κ e k)
    ((hG_sum.add hG_opp_sum).congr fun κ ↦ (hRHS_κ κ).symm)
  have hLHS_eq : ∑' κ : K, ∑ e, ∑ k, -(L₁ * errTerm κ e k + L₂ * oppFn errTerm κ e k) =
      -(L₁ + L₂) * ∑' κ : K, ∑ e, ∑ k, errTerm κ e k := by
    rw [tsum_congr hLHS_κ, tsum_neg, (herr_sum.mul_left L₁).tsum_add (herr_opp_sum.mul_left L₂),
      tsum_mul_left, tsum_mul_left, ← tsum_sparse_opp_face_swap mesh errTerm herr_nn herr_sum]
    ring
  have hRHS_eq : ∑' κ : K, ∑ e, ∑ k, (edgeG κ e k + oppFn edgeG κ e k) =
      2 * ∑' κ : K, ∑ e, ∑ k, edgeG κ e k := by
    rw [tsum_congr hRHS_κ, hG_sum.tsum_add hG_opp_sum,
      ← tsum_sparse_opp_face_swap_of_abs mesh edgeG hedge_sum]; ring
  have herr_cell_le : ∀ κ : K, ∑ e, ∑ k, errTerm κ e k ≤
      rexp * (mesh.h / mesh.β) * ∑ i, ∑ j, φ κ * |u κ i j - w κ i j| := fun κ ↦ by
    have h1 : ∑ e, ∑ k, errTerm κ e k ≤ rexp * φ κ * ∑ e, ∑ k, gllRefWeights p k *
        mesh.faceJac κ e k * |u κ (en e k).1 (en e k).2 - w κ (en e k).1 (en e k).2| := by
      simp_rw [Finset.mul_sum]; refine Finset.sum_le_sum fun e _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
      have hwJ := mul_nonneg (gllRefWeights_pos mesh.hp k).le (mesh.faceJac_pos κ e k).le
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (abs_sparseCellExpWeight_sub_opp_le mesh hγ κ e k) hwJ) (abs_nonneg _)).trans_eq (by ring)
    have h2 : ∑ e, ∑ k, gllRefWeights p k * mesh.faceJac κ e k *
          |u κ (en e k).1 (en e k).2 - w κ (en e k).1 (en e k).2| ≤
        (mesh.h / mesh.β) * ∑ i, ∑ j, |u κ i j - w κ i j| := by
      rw [← sum_ij_edgeSide_ite_eq p]; simp_rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      have hid : ∑ e, ∑ k, (if (i, j) = en e k then gllRefWeights p k * mesh.faceJac κ e k *
            |u κ (en e k).1 (en e k).2 - w κ (en e k).1 (en e k).2| else 0) =
          (∑ e, ∑ k, if (i, j) = en e k then gllRefWeights p k * mesh.faceJac κ e k else 0) *
            |u κ i j - w κ i j| := by
        simp_rw [Finset.sum_mul, ite_mul, zero_mul]
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
        split_ifs with h
        · rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩; rfl
        · rfl
      rw [hid]
      exact mul_le_mul_of_nonneg_right (sparseEdge_faceJac_sum_le mesh κ i j) (abs_nonneg _)
    refine (h1.trans (mul_le_mul_of_nonneg_left h2
      (mul_nonneg hrexp (hφ_pos κ).le))).trans_eq <| by
      simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
  have herr_tsum_le := herr_sum.tsum_le_tsum herr_cell_le
    (hD_sum.mul_left (rexp * (mesh.h / mesh.β))); rw [tsum_mul_left] at herr_tsum_le
  linarith [htsum_ineq, hLHS_eq, hRHS_eq, htsum_edge_le,
    mul_le_mul_of_nonneg_left herr_tsum_le
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (add_nonneg hL₁ hL₂))]

/-- **Theorem 4.2 (Sparse Low-Order Direct `ν = 0` Uniqueness, `rk:sparse_low_order`,
`th:exist_uniq_sol_stDGSEM_GV`)**: any two `[m_bd, M_bd]`-valued solutions `U, W` of the sparse
low-order space-time DGSEM with `0 < dt` and admissible graph viscosities `d, dn` coincide. -/
theorem unique_sparseSpaceTimeDGSEMSolution_mem_Icc {K : Type*} {p q : ℕ}
    (mesh : SparseDGSEMMesh K p) (hq : 1 ≤ q) {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    {hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {ϑ : ℝ → ℝ}
    {m_bd M_bd Lf L₁ L₂ dt dn : ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    (hf : IsFluxLipschitzOn f m_bd M_bd Lf)
    (hMono : IsMonotoneInterfaceFlux f m_bd M_bd L₁ L₂ hIf) (hdt : 0 < dt) (d : K → ℝ)
    (hd : ∀ κ, 4 * Lf * entropyRatioBound ϑ m_bd M_bd * sparseMaxOffDiagDiffRatio p ≤ d κ)
    (hdn : 2 * entropyRatioBound ϑ m_bd M_bd * sparseMaxOffDiagDiffRatio q ≤ dn)
    (UPrev : K → Fin (p + 1) → Fin (p + 1) → ℝ)
    (U W : K → Fin (p + 1) → Fin (p + 1) → Fin (q + 1) → ℝ)
    (hU_mem : ∀ κ i j r, U κ i j r ∈ Set.Icc m_bd M_bd)
    (hW_mem : ∀ κ i j r, W κ i j r ∈ Set.Icc m_bd M_bd)
    (hU_sol : IsSparseSpaceTimeDGSEMSolution mesh q f (ecFlux ϑ f) hIf (ecTimeFlux ϑ)
      dt dn d UPrev U)
    (hW_sol : IsSparseSpaceTimeDGSEMSolution mesh q f (ecFlux ϑ f) hIf (ecTimeFlux ϑ)
      dt dn d UPrev W) :
    U = W := by
  by_cases hmM : m_bd < M_bd
  · obtain ⟨ψ, c₀, hc₀_pos, hψ_mem, hcoerc⟩ := sparse_temporal_mmatrix_coercivity hq hϑ hmM hdn
    obtain ⟨hL₁, hL₂, _, _, _⟩ := (isMonotoneInterfaceFlux_iff f m_bd M_bd L₁ L₂ hIf).mp hMono
    let ωPMin : ℝ := Finset.univ.inf' Finset.univ_nonempty (gllRefWeights p)
    have hωPMin_pos : 0 < ωPMin :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ gllRefWeights_pos mesh.hp i
    let cVol : ℝ := ωPMin ^ 2 * (mesh.β / 4) * mesh.h ^ 2
    have hcVol_pos : 0 < cVol := by positivity [mesh.β_pos, mesh.h_pos]
    have hcVol_le : ∀ κ i j, cVol ≤ gllRefWeights p i * gllRefWeights p j * mesh.jac κ i j :=
      fun κ i j ↦ by
        have hsq : ωPMin ^ 2 ≤ gllRefWeights p i * gllRefWeights p j := by
          rw [sq]; exact mul_le_mul (Finset.inf'_le _ (Finset.mem_univ i))
            (Finset.inf'_le _ (Finset.mem_univ j)) hωPMin_pos.le (gllRefWeights_pos mesh.hp i).le
        exact (mul_le_mul hsq (mesh.jac_lower κ i j) (by positivity [mesh.β_pos, mesh.h_pos])
          (mul_nonneg (gllRefWeights_pos mesh.hp i).le
            (gllRefWeights_pos mesh.hp j).le)).trans_eq' (by ring)
    let Csp : ℝ := dt * (L₁ + L₂) * (mesh.h / mesh.β)
    let θFn : ℝ → ℝ := fun γ ↦ Csp * (Real.exp (3 * γ * mesh.h) - Real.exp (-γ * mesh.h))
    obtain ⟨γ₀, hγ₀_pos, hγ₀⟩ := Metric.mem_nhds_iff.mp <|
      ((by fun_prop : Continuous θFn).continuousAt (x := 0)).preimage_mem_nhds
        (Iio_mem_nhds <| by
          simp only [θFn, mul_zero, zero_mul, neg_zero, Real.exp_zero, sub_self]
          exact mul_pos hcVol_pos hc₀_pos)
    let γ : ℝ := γ₀ / 2; have hγ_pos : 0 < γ := half_pos hγ₀_pos
    let cGap : ℝ := cVol * c₀ - θFn γ
    have hcGap_pos : 0 < cGap := sub_pos.mpr <| hγ₀ <| by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hγ_pos]; dsimp only [γ]; linarith
    let s : K → Fin (p + 1) → Fin (p + 1) → Fin (q + 1) → ℝ := fun κ i j r ↦
      if W κ i j r < U κ i j r then (1 : ℝ) else if U κ i j r < W κ i j r then -1 else 0
    have hs_abs : ∀ κ i j r, |s κ i j r| ≤ 1 := fun _ _ _ _ ↦ by
      dsimp only [s]; split_ifs <;> norm_num
    have hs_pos : ∀ κ i j r, W κ i j r < U κ i j r → s κ i j r = 1 := fun _ _ _ _ h ↦ by
      dsimp only [s]; simp [h]
    have hs_neg : ∀ κ i j r, U κ i j r < W κ i j r → s κ i j r = -1 := fun _ _ _ _ h ↦ by
      dsimp only [s]; simp [not_lt.mpr h.le, h]
    let φ : K → ℝ := sparseCellExpWeight mesh γ
    have hφ_pos : ∀ κ, 0 < φ κ := fun κ ↦ sparseCellExpWeight_pos mesh hγ_pos κ
    have hsum_w := summable_sparseCellMeasure_mul_sparseCellExpWeight mesh hγ_pos
    have hφ_summable : Summable φ := by
      have hκ := mul_pos mesh.β_pos (sq_pos_of_pos mesh.h_pos)
      exact Summable.of_nonneg_of_le (fun κ ↦ (hφ_pos κ).le) (fun κ ↦ (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (sparseCellMeasure_ge mesh κ) (hφ_pos κ).le)
        (inv_nonneg.mpr hκ.le)).trans_eq' (by rw [← mul_assoc, inv_mul_cancel₀ hκ.ne', one_mul]))
        (hsum_w.mul_left (mesh.β * mesh.h ^ 2)⁻¹)
    let Rsp Z κ i j :=
      sparseDgsemResidual mesh f (ecFlux ϑ f) hIf Z κ i j + sparseDgsemGraphViscosity mesh d Z κ i j
    let sl (Z : SpSTField K p q) r : SpDGField K p := fun κ i j ↦ Z κ i j r
    let Tterm κ r := ∑ i, ∑ j, gllRefWeights p i * gllRefWeights p j * mesh.jac κ i j * φ κ *
      ψ r * s κ i j r * (sparseSpaceTimeTimeOp q (ecTimeFlux ϑ) dn (UPrev κ i j) (U κ i j) r -
        sparseSpaceTimeTimeOp q (ecTimeFlux ϑ) dn (UPrev κ i j) (W κ i j) r)
    let Sterm κ r := ∑ i, ∑ j, (gllRefWeights q r * dt / 2) * φ κ * ψ r * s κ i j r *
      (Rsp (sl U r) κ i j - Rsp (sl W r) κ i j)
    let Dterm κ r := ∑ i, ∑ j, φ κ * |U κ i j r - W κ i j r|
    rw [isSparseSpaceTimeDGSEMSolution_iff] at hU_sol hW_sol
    have hTS_zero : ∀ κ r, Tterm κ r + Sterm κ r = 0 := fun κ r ↦ by
      dsimp only [Tterm, Sterm, Rsp, sl]; simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
        linear_combination φ κ * ψ r * s κ i j r * (hU_sol κ i j r - hW_sol κ i j r)
    have hdn_nn : 0 ≤ dn := (mul_nonneg (mul_nonneg two_pos.le
      (entropyRatioBound_nonneg hϑ m_bd M_bd)) (sparseMaxOffDiagDiffRatio_nonneg q)).trans hdn
    have hT_summable : ∀ r : Fin (q + 1), Summable (fun κ : K ↦ Tterm κ r) := fun r ↦ by
      let Qq := sparseStiffness q; let Lu := entropyRatioBound ϑ m_bd M_bd; let ωq :=
        gllRefWeights q
      let B_T : ℝ := (M_bd - m_bd) + ∑ m : Fin (q + 1),
        ((2 * |Qq r m| * Lu + dn * ωq r * ωq m) + (2 * |Qq m r| * Lu + dn * ωq m * ωq r)) *
          (M_bd - m_bd)
      refine Summable.of_abs <| Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun κ ↦ ?_)
        (hsum_w.mul_left (2 * B_T))
      have hT_le : |Tterm κ r| ≤ ∑ i, ∑ j,
          (2 * B_T) * (gllRefWeights p i * gllRefWeights p j * mesh.jac κ i j * φ κ) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
        set w := gllRefWeights p i * gllRefWeights p j * mesh.jac κ i j * φ κ
        have hw : 0 ≤ w := mul_nonneg (mul_nonneg (mul_nonneg (gllRefWeights_pos mesh.hp i).le
          (gllRefWeights_pos mesh.hp j).le) ((by positivity [mesh.β_pos, mesh.h_pos] :
            0 ≤ mesh.β / 4 * mesh.h ^ 2).trans (mesh.jac_lower κ i j))) (hφ_pos κ).le
        have hprod := mul_le_mul (mul_le_mul (abs_le.mpr ⟨by linarith [(hψ_mem r).1],
          (hψ_mem r).2⟩) (hs_abs κ i j r) (abs_nonneg _) zero_le_two)
          (abs_sparseSpaceTimeTimeOp_sub_le hq hϑ hmM.le hdn_nn (UPrev κ i j) (hU_mem κ i j)
            (hW_mem κ i j) r) (abs_nonneg _) (by norm_num)
        rw [mul_assoc w, mul_assoc w, abs_mul, abs_of_nonneg hw, abs_mul, abs_mul]
        exact (mul_le_mul_of_nonneg_left hprod hw).trans_eq (by dsimp only [w]; ring)
      refine hT_le.trans_eq ?_
      rw [sparseCellMeasure_def, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_mul, Finset.mul_sum]
    have hS_summable : ∀ r, Summable (fun κ : K ↦ Sterm κ r) :=
      fun r ↦ (hT_summable r).neg.congr fun κ ↦ by linarith [hTS_zero κ r]
    have hD_summable : ∀ r, Summable (fun κ : K ↦ Dterm κ r) := fun r ↦ Summable.of_nonneg_of_le
      (fun κ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (hφ_pos κ).le (abs_nonneg _))
      (fun κ ↦ (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (show |U κ i j r - W κ i j r| ≤ M_bd - m_bd from
          abs_le.mpr ⟨by linarith [(hU_mem κ i j r).1, (hW_mem κ i j r).2],
            by linarith [(hU_mem κ i j r).2, (hW_mem κ i j r).1]⟩)
          (hφ_pos κ).le).trans_eq <| by simp [nsmul_eq_mul]; ring)
      (hφ_summable.mul_left (((p + 1 : ℝ) ^ 2) * (M_bd - m_bd)))
    have hT_sum_ge : cVol * c₀ * ∑' κ : K, ∑ r : Fin (q + 1), Dterm κ r ≤
        ∑' κ : K, ∑ r : Fin (q + 1), Tterm κ r := by
      have hκ_le : ∀ κ : K, cVol * c₀ * ∑ r, Dterm κ r ≤ ∑ r, Tterm κ r := fun κ ↦ by
        dsimp only [Dterm, Tterm]
        rw [← sp_sum_swap_3 (fun i j r ↦ φ κ * |U κ i j r - W κ i j r|),
          ← sp_sum_swap_3 (fun i j r ↦ gllRefWeights p i * gllRefWeights p j * mesh.jac κ i j *
            φ κ * ψ r * s κ i j r *
              (sparseSpaceTimeTimeOp q (ecTimeFlux ϑ) dn (UPrev κ i j) (U κ i j) r -
                sparseSpaceTimeTimeOp q (ecTimeFlux ϑ) dn (UPrev κ i j) (W κ i j) r)),
          Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_; rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have h1 : cVol * c₀ * ∑ r, φ κ * |U κ i j r - W κ i j r| ≤ φ κ * (gllRefWeights p i *
            gllRefWeights p j * mesh.jac κ i j) * (c₀ * ∑ r, |U κ i j r - W κ i j r|) := by
          rw [← Finset.mul_sum]
          exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hcVol_le κ i j)
            (hφ_pos κ).le) (mul_nonneg hc₀_pos.le
              (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))).trans_eq' (by ring)
        refine (h1.trans (mul_le_mul_of_nonneg_left (hcoerc (UPrev κ i j) (U κ i j) (W κ i j)
          (hU_mem κ i j) (hW_mem κ i j)) (mul_nonneg (hφ_pos κ).le
          (hcVol_pos.le.trans (hcVol_le κ i j))))).trans_eq ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [s]; ring
      rw [← tsum_mul_left]
      exact ((summable_sum fun r _ ↦ hD_summable r).mul_left (cVol * c₀)).tsum_le_tsum hκ_le
        (summable_sum fun r _ ↦ hT_summable r)
    have hS_sum_ge : ∀ r : Fin (q + 1), -(θFn γ * ∑' κ : K, Dterm κ r) ≤ ∑' κ : K, Sterm κ r :=
      fun r ↦ by
        let c_r : ℝ := (gllRefWeights q r * dt / 2) * ψ r
        have hψ_pos : 0 < ψ r := by linarith [(hψ_mem r).1]
        have hc_r_pos : 0 < c_r :=
          mul_pos (div_pos (mul_pos (gllRefWeights_pos hq r) hdt) two_pos) hψ_pos
        have hc_r_le : c_r ≤ 2 * dt := (mul_le_mul (by nlinarith [gllRefWeights_le_two hq r])
          (hψ_mem r).2 hψ_pos.le hdt.le).trans_eq (by ring)
        let φsR : K → ℝ := fun κ ↦ c_r⁻¹ * Sterm κ r
        have hφsR_eq : ∀ κ, φsR κ = ∑ i, ∑ j,
            φ κ * s κ i j r * (Rsp (sl U r) κ i j - Rsp (sl W r) κ i j) := fun κ ↦ by
          dsimp only [φsR, Sterm]; simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [← mul_assoc, show c_r⁻¹ * ((gllRefWeights q r * dt / 2) * φ κ * ψ r * s κ _ _ r) =
            (c_r⁻¹ * c_r) * (φ κ * s κ _ _ r) by dsimp only [c_r]; ring,
            inv_mul_cancel₀ hc_r_pos.ne', one_mul]
        have hslice := spSpatial_slice_weighted_bound mesh hIf hmM hγ_pos hϑ hf hMono d hd
          (sl U r) (sl W r) (fun κ i j ↦ hU_mem κ i j r) (fun κ i j ↦ hW_mem κ i j r)
          (fun κ i j ↦ s κ i j r) (fun κ i j ↦ hs_abs κ i j r) (fun κ i j h ↦ hs_pos κ i j r h)
          (fun κ i j h ↦ hs_neg κ i j r h) (((hS_summable r).mul_left c_r⁻¹).congr hφsR_eq)
          (hD_summable r)
        have hS_eq : ∑' κ : K, Sterm κ r = c_r * ∑' κ : K, φsR κ := by
          rw [← tsum_mul_left]
          exact tsum_congr fun κ ↦ by dsimp only [φsR]; rw [mul_inv_cancel_left₀ hc_r_pos.ne']
        let coeff := (1 / 2 : ℝ) * (L₁ + L₂) * (Real.exp (3 * γ * mesh.h) -
          Real.exp (-γ * mesh.h)) * (mesh.h / mesh.β) * ∑' κ : K, Dterm κ r
        have hcoeff_nn : 0 ≤ coeff := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
          (add_nonneg hL₁ hL₂)) (sub_nonneg.mpr (Real.exp_le_exp.mpr
            (by nlinarith [mesh.h_pos])))) (div_pos mesh.h_pos mesh.β_pos).le)
          (tsum_nonneg fun κ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            mul_nonneg (hφ_pos κ).le (abs_nonneg _))
        have hθ_eq : 2 * dt * coeff = θFn γ * ∑' κ : K, Dterm κ r := by
          dsimp only [coeff, θFn, Csp]; ring
        linarith [mul_le_mul_of_nonneg_right hc_r_le hcoeff_nn,
          (mul_le_mul_of_nonneg_left (show -coeff ≤ ∑' κ : K, φsR κ from
            hslice.trans_eq (tsum_congr hφsR_eq).symm) hc_r_pos.le).trans_eq'
            (mul_neg c_r coeff), hS_eq, hθ_eq]
    have htotal_zero : ∑' κ : K, ∑ r, Tterm κ r + ∑ r, ∑' κ : K, Sterm κ r = 0 := by
      rw [← Summable.tsum_finsetSum (fun r _ ↦ hS_summable r),
        ← (summable_sum fun r _ ↦ hT_summable r).tsum_add (summable_sum fun r _ ↦ hS_summable r)]
      simp_rw [show ∀ κ : K, ∑ r, Tterm κ r + ∑ r, Sterm κ r = 0 from fun κ ↦ by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun r _ ↦ hTS_zero κ r, tsum_zero]
    have hS_total_ge : -(θFn γ * ∑' κ : K, ∑ r, Dterm κ r) ≤ ∑ r, ∑' κ : K, Sterm κ r := by
      have hsum_r := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) ↦ hS_sum_ge r
      rwa [Finset.sum_neg_distrib, ← Finset.mul_sum,
        ← Summable.tsum_finsetSum (fun r _ ↦ hD_summable r)] at hsum_r
    have hD_κ_nn : ∀ κ : K, 0 ≤ ∑ r, Dterm κ r := fun κ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (hφ_pos κ).le (abs_nonneg _)
    have hD_tsum_le : ∑' κ : K, ∑ r, Dterm κ r ≤ 0 := by
      have : cGap * ∑' κ : K, ∑ r, Dterm κ r ≤ 0 := by
        dsimp only [cGap]; linarith [hT_sum_ge, hS_total_ge, htotal_zero]
      nlinarith [hcGap_pos]
    ext κ i j r
    have hnn3 : ∀ r' i' j', 0 ≤ φ κ * |U κ i' j' r' - W κ i' j' r'| :=
      fun _ _ _ ↦ mul_nonneg (hφ_pos κ).le (abs_nonneg _)
    have hκ0 : ∑ r', Dterm κ r' = 0 := le_antisymm (((summable_sum fun r' _ ↦
      hD_summable r').le_tsum κ fun κ' _ ↦ hD_κ_nn κ').trans hD_tsum_le) (hD_κ_nn κ)
    dsimp only [Dterm] at hκ0
    have hle : φ κ * |U κ i j r - W κ i j r| ≤ 0 :=
      (Finset.single_le_sum (fun j' _ ↦ hnn3 r i j') (Finset.mem_univ j)).trans <|
      (Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ hnn3 r i' j')
        (Finset.mem_univ i)).trans <|
      (Finset.single_le_sum (fun r' _ ↦ Finset.sum_nonneg fun i' _ ↦
        Finset.sum_nonneg fun j' _ ↦ hnn3 r' i' j') (Finset.mem_univ r)).trans_eq hκ0
    exact sub_eq_zero.mp (abs_eq_zero.mp ((mul_eq_zero.mp
      (le_antisymm hle (hnn3 r i j))).resolve_left (hφ_pos κ).ne'))
  · ext κ i j r; have hM := not_lt.mp hmM
    linarith [(hU_mem κ i j r).1, (hU_mem κ i j r).2, (hW_mem κ i j r).1, (hW_mem κ i j r).2]

end SparseUniqueness

end Papers.arxiv_2406_14317
