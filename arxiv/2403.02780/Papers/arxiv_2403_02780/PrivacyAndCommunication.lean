module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keiyu Nosaka, Yamato Suetake, Yuichi
   Takano, Akiko Yoshise, "Data Collaboration Analysis with Orthonormal Basis Selection and
   Alignment", arXiv:2403.02780 (v1), https://arxiv.org/abs/2403.02780, DOI:
   https://doi.org/10.1016/j.compeleceng.2026.111192. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02780.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Privacy Guarantees and Communication Overhead for Data Collaboration

Formalizes semi-honest privacy guarantees, collusion pseudoinverse recovery, and communication
overhead from `arXiv:2403.02780v1` (`main.tex:396-650`), reusing `Papers.arxiv_2403_02780.Defs`
under standard Lean axioms.

## Main declarations (`main.tex:396-650`)

- Semi-honest user privacy (`main.tex:396-420`, `theorem: privacy-semi-honest-users`):
  `userObservation`, `userGaugeTransform_preserves`,
  `privacy_semi_honest_users_indistinguishable`, `exists_nonzero_ker_mul_basis_eq_zero`,
  `privacy_semi_honest_users_kernel_of_lt`.
- Semi-honest analyst privacy (`main.tex:422-432`, `theorem: privacy-semi-honest-analyst`):
  `analystObservation`, `analystObservation_gauge_isUnit`, `dc_concordance_gauge_isUnit`,
  `analystObservation_gauge_orthogonal`, `assumptions_concordance_gauge_orthogonal`,
  `privacy_semi_honest_analyst_indistinguishable`,
  `privacy_semi_honest_analyst_anchor_indistinguishable`,
  `privacy_semi_honest_analyst_kernel_of_lt`.
- Collusion recovery (`main.tex:465-466`): `collusion_secretBasis_recovery`,
  `DCAssumption.collusion_secretBasis_recovery`, `collusion_privateData_still_ambiguous`.
- Communication (`main.tex:473-650`, `subsec:communication`, `eq:dc-uplink`–`eq:time-model`):
  `dcUplinkBytes`, `dcDownlinkBytes`, `anchorOneCopyBytes`, `anchorTrafficBytes`,
  `dcTotalBytes`, `flTotalBytes`, `breakEvenRounds`, `dcTransferTime`, `flTransferTime`,
  `dcTotalBytes_eq_avg`, `dcTotalBytes_eq_flTotalBytes_at_breakEven`,
  `dcTotalBytes_le_flTotalBytes_iff`, `dcTotalBytes_le_flTotalBytes_of_ceil`,
  `dcTotalBytes_scale_q`, `flTotalBytes_scale_q`, `breakEvenRounds_unicast`,
  `breakEvenRounds_scale_p`, `healthcare_communication_example`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_02780

open scoped ComplexOrder Matrix

/-! ### 1. Matrix gauge and kernel helpers -/

section MatrixPrivacyHelpers

private lemma neg_one_mem_orthogonalGroup (m : ℕ) :
    (-1 : Matrix (Fin m) (Fin m) ℝ) ∈ Matrix.orthogonalGroup (Fin m) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_neg, Matrix.transpose_one,
    neg_mul_neg, mul_one]

private lemma matrix_mul_neg_one_ne {r m : ℕ} {M : Matrix (Fin r) (Fin m) ℝ} (hM : M ≠ 0) :
    M * (-1 : Matrix (Fin m) (Fin m) ℝ) ≠ M := by
  intro h; apply hM; ext i j
  have hij : -(M i j) = M i j := by
    simpa only [Matrix.mul_neg, Matrix.mul_one, Matrix.neg_apply] using congrFun (congrFun h i) j
  simp only [Matrix.zero_apply]; linarith

private lemma add_ne_self_of_ne_zero {r m : ℕ} (M Δ : Matrix (Fin r) (Fin m) ℝ) (hΔ : Δ ≠ 0) :
    M + Δ ≠ M := fun h ↦ hΔ (add_left_cancel (by simpa only [add_zero] using h))

private lemma isUnit_nonsing_inv {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : IsUnit M) :
    IsUnit M⁻¹ := by
  have hd : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  exact ⟨⟨M⁻¹, M, Matrix.nonsing_inv_mul M hd, Matrix.mul_nonsing_inv M hd⟩, rfl⟩

private lemma rank_isUnit_mul {m ℓ : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : IsUnit M)
    (F : Matrix (Fin m) (Fin ℓ) ℝ) : (M * F).rank = F.rank := by
  refine le_antisymm (Matrix.rank_mul_le_right M F) ?_
  have hd : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  calc F.rank = ((M⁻¹ * M) * F).rank := by rw [Matrix.nonsing_inv_mul M hd, Matrix.one_mul]
    _ = (M⁻¹ * (M * F)).rank := by rw [Matrix.mul_assoc]
    _ ≤ (M * F).rank := Matrix.rank_mul_le_right _ _

/-- Right-multiplying `X` by `Q` and left-multiplying `F` by `Qᵀ` (`Q ∈ O(m)`) preserves
`intermediateRep X F`. -/
theorem intermediateRep_mul_orthogonal {k m ℓ : ℕ} (X : Matrix (Fin k) (Fin m) ℝ)
    (F : Matrix (Fin m) (Fin ℓ) ℝ) {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ) :
    intermediateRep (X * Q) (Qᵀ * F) = intermediateRep X F := by
  rw [intermediateRep_def, intermediateRep_def, Matrix.mul_assoc, ← Matrix.mul_assoc Q Qᵀ F,
    (Matrix.mem_orthogonalGroup_iff _ _).mp hQ, Matrix.one_mul]

/-- Right-multiplying `A` by `Q` and left-multiplying `F` by `Qᵀ` (`Q ∈ O(m)`) preserves
`anchorRep A F`. -/
theorem anchorRep_mul_orthogonal {a m ℓ : ℕ} (A : Matrix (Fin a) (Fin m) ℝ)
    (F : Matrix (Fin m) (Fin ℓ) ℝ) {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ) :
    anchorRep (A * Q) (Qᵀ * F) = anchorRep A F := by
  rw [anchorRep_def, anchorRep_def, Matrix.mul_assoc, ← Matrix.mul_assoc Q Qᵀ F,
    (Matrix.mem_orthogonalGroup_iff _ _).mp hQ, Matrix.one_mul]

/-- Left-multiplying an orthonormal-column basis `F` by `Qᵀ` (`Q ∈ O(m)`) preserves
orthonormality. -/
theorem isOrthonormalCols_orthogonal_mul {m ℓ : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    {F : Matrix (Fin m) (Fin ℓ) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (hF : F.IsOrthonormalCols) : (Qᵀ * F).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff] at hF ⊢
  calc (Qᵀ * F)ᵀ * (Qᵀ * F) = Fᵀ * (Q * Qᵀ) * F := by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, Matrix.mul_assoc,
          ← Matrix.mul_assoc Q Qᵀ F]
    _ = Fᵀ * F := by rw [(Matrix.mem_orthogonalGroup_iff _ _).mp hQ, Matrix.mul_one]
    _ = 1 := hF

/-- Left-multiplying `F` by `Qᵀ` (`Q ∈ O(m)`) preserves its rank. -/
theorem rank_orthogonal_mul {m ℓ : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (F : Matrix (Fin m) (Fin ℓ) ℝ) (hQ : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ) :
    (Qᵀ * F).rank = F.rank := by
  have hQt : Qᵀ ∈ Matrix.orthogonalGroup (Fin m) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
    exact (Matrix.mem_orthogonalGroup_iff' _ _).mp hQ
  exact rank_isUnit_mul (isUnit_of_mem_orthogonalGroup hQt) F

/-- Whenever `ℓ < m` and `1 ≤ r`, any basis `F : Matrix (Fin m) (Fin ℓ) ℝ` admits a nonzero
perturbation `Δ : Matrix (Fin r) (Fin m) ℝ` in its left kernel (`Δ * F = 0`). -/
theorem exists_nonzero_ker_mul_basis_eq_zero {r m ℓ : ℕ} (hr : 1 ≤ r) (hℓm : ℓ < m)
    (F : Matrix (Fin m) (Fin ℓ) ℝ) : ∃ Δ : Matrix (Fin r) (Fin m) ℝ, Δ ≠ 0 ∧ Δ * F = 0 := by
  let T : (Fin m → ℝ) →ₗ[ℝ] (Fin ℓ → ℝ) := Fᵀ.mulVecLin
  have hdim : Module.finrank ℝ ↥(LinearMap.range T) + Module.finrank ℝ ↥(LinearMap.ker T) = m := by
    simpa only [Module.finrank_fin_fun] using LinearMap.finrank_range_add_finrank_ker T
  have hrange : Module.finrank ℝ ↥(LinearMap.range T) ≤ ℓ := by
    simpa only [Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.range T)
  have hkerPos : 0 < Module.finrank ℝ ↥(LinearMap.ker T) := by omega
  have hkerNeBot : LinearMap.ker T ≠ ⊥ := fun hb ↦ by
    rw [hb, Submodule.finrank_eq_zero.mpr rfl] at hkerPos; exact Nat.lt_irrefl 0 hkerPos
  obtain ⟨v, hvMem, hvNe⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hkerNeBot
  let Δ : Matrix (Fin r) (Fin m) ℝ := Matrix.of fun _ k ↦ v k
  refine ⟨Δ, ?_, ?_⟩
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp hvNe; exact fun hz ↦ hk (congrFun (congrFun hz ⟨0, hr⟩) k)
  · ext a b; simp only [Δ, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
    have hdot : (Fᵀ *ᵥ v) b = 0 := congrFun (LinearMap.mem_ker.mp hvMem) b
    simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm] using hdot

end MatrixPrivacyHelpers

/-! ### 2. Semi-honest user privacy (`theorem: privacy-semi-honest-users`) -/

section SemiHonestUsers

variable {c a m ℓ p : ℕ} {n : Fin c → ℕ}
  (X : (k : Fin c) → Matrix (Fin (n k)) (Fin m) ℝ)
  (L : (k : Fin c) → Matrix (Fin (n k)) (Fin p) ℝ) (A : Matrix (Fin a) (Fin m) ℝ)
  (F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ) (G : Fin c → Matrix (Fin ℓ) (Fin ℓ) ℝ)
  (train : Matrix (Σ k : Fin c, Fin (n k)) (Fin ℓ) ℝ →
    Matrix (Σ k : Fin c, Fin (n k)) (Fin p) ℝ → ((Fin ℓ → ℝ) → (Fin p → ℝ)))

/-- Semi-honest observation of user `i` (`main.tex:401-402`, `main.tex:417`, `alg: DCframework`):
`(X_i, L_i, A, G_i, h)` where `h` is trained on `dcAlignedConcat X F G` and stacked labels. -/
def userObservation (i : Fin c) :
    Matrix (Fin (n i)) (Fin m) ℝ × Matrix (Fin (n i)) (Fin p) ℝ ×
      Matrix (Fin a) (Fin m) ℝ × Matrix (Fin ℓ) (Fin ℓ) ℝ × ((Fin ℓ → ℝ) → (Fin p → ℝ)) :=
  (X i, L i, A, G i, train (dcAlignedConcat X F G) (stackUserMatrices L))

theorem userObservation_def (i : Fin c) : userObservation X L A F G train i =
    (X i, L i, A, G i, train (dcAlignedConcat X F G) (stackUserMatrices L)) := by rfl

/-- Gauge transformation on user `j ≠ i` via `Q ∈ O(m)` (`X_j ↦ X_j Q`, `F_j ↦ Qᵀ F_j`, fixing
`k ≠ j`, `L`, `A`, `G`) preserves all intermediate/aligned representations, `dcAlignedConcat`,
`userObservation` at `i`, column orthonormality, and basis ranks. -/
theorem userGaugeTransform_preserves {i j : Fin c} (hij : i ≠ j) {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ) :
    let X' := Function.update X j (X j * Q)
    let F' := Function.update F j (Qᵀ * F j)
    (∀ k : Fin c, intermediateRep (X' k) (F' k) = intermediateRep (X k) (F k)) ∧
    (∀ k : Fin c, alignedData (intermediateRep (X' k) (F' k)) (G k) =
      alignedData (intermediateRep (X k) (F k)) (G k)) ∧
    dcAlignedConcat X' F' G = dcAlignedConcat X F G ∧
    userObservation X' L A F' G train i = userObservation X L A F G train i ∧
    ((F j).IsOrthonormalCols → (F' j).IsOrthonormalCols) ∧ (F' j).rank = (F j).rank := by
  intro X' F'
  have hIR : ∀ k : Fin c, intermediateRep (X' k) (F' k) = intermediateRep (X k) (F k) := fun k ↦ by
    by_cases hk : k = j
    · subst hk; simpa only [X', F', Function.update_self] using
        intermediateRep_mul_orthogonal (X k) (F k) hQ
    · simp only [X', F', Function.update_of_ne hk]
  have hAlign : ∀ k : Fin c, alignedData (intermediateRep (X' k) (F' k)) (G k) =
      alignedData (intermediateRep (X k) (F k)) (G k) := fun k ↦ by rw [hIR k]
  have hConcat : dcAlignedConcat X' F' G = dcAlignedConcat X F G := by
    rw [dcAlignedConcat_def, dcAlignedConcat_def]; congr 1; funext k; exact hAlign k
  have hView : userObservation X' L A F' G train i = userObservation X L A F G train i := by
    rw [userObservation_def, userObservation_def, hConcat]; dsimp only [X']
    rw [Function.update_of_ne hij]
  exact ⟨hIR, hAlign, hConcat, hView,
    fun hFj ↦ by
      simpa only [F', Function.update_self] using isOrthonormalCols_orthogonal_mul hQ hFj,
    by simpa only [F', Function.update_self] using rank_orthogonal_mul (F j) hQ⟩

/-- **Privacy against semi-honest users** (`theorem: privacy-semi-honest-users`,
`main.tex:410-420`): for `i ≠ j` and `X j ≠ 0`, gauge ambiguity yields `(X', F')` with
`X' j ≠ X j`, identical other users, preserved orthonormality and ranks, identical
`dcAlignedConcat`, and identical `userObservation` at `i`. -/
theorem privacy_semi_honest_users_indistinguishable {i j : Fin c} (hij : i ≠ j)
    (hXj : X j ≠ 0) :
    ∃ (X' : (k : Fin c) → Matrix (Fin (n k)) (Fin m) ℝ) (F' : Fin c → Matrix (Fin m) (Fin ℓ) ℝ),
      X' j ≠ X j ∧ (∀ k : Fin c, k ≠ j → X' k = X k ∧ F' k = F k) ∧
      ((∀ k : Fin c, (F k).IsOrthonormalCols) → ∀ k : Fin c, (F' k).IsOrthonormalCols) ∧
      (∀ k : Fin c, (F' k).rank = (F k).rank) ∧
      (∀ k : Fin c, intermediateRep (X' k) (F' k) = intermediateRep (X k) (F k)) ∧
      dcAlignedConcat X' F' G = dcAlignedConcat X F G ∧
      userObservation X' L A F' G train i = userObservation X L A F G train i := by
  let Q : Matrix (Fin m) (Fin m) ℝ := -1
  have hQ : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ := neg_one_mem_orthogonalGroup m
  let X' := Function.update X j (X j * Q); let F' := Function.update F j (Qᵀ * F j)
  obtain ⟨hIR, _, hConcat, hView, hOrthoJ, hRankJ⟩ :=
    userGaugeTransform_preserves X L A F G train hij hQ
  refine ⟨X', F', by simpa only [X', Function.update_self] using matrix_mul_neg_one_ne hXj,
    fun k hk ↦ ⟨Function.update_of_ne hk _ X, Function.update_of_ne hk _ F⟩, ?_, ?_,
    hIR, hConcat, hView⟩
  · intro hF k; by_cases hk : k = j
    · subst hk; exact hOrthoJ (hF k)
    · simpa only [F', Function.update_of_ne hk] using hF k
  · intro k; by_cases hk : k = j
    · subst hk; exact hRankJ
    · simp only [F', Function.update_of_ne hk]

/-- Kernel ambiguity for semi-honest user privacy (`theorem: privacy-semi-honest-users`,
`main.tex:410-420`) when `ℓ < m` and `1 ≤ n j`: perturbing `X j` by `Δ * F j = 0` gives
`X' j ≠ X j` while fixing `F, G, A, L` (hence `anchorRep`, `DCAssumption`, `ODCAssumption`,
concordance) and preserving `intermediateRep`, `alignedData`, `dcAlignedConcat`, and
`userObservation` at `i ≠ j`. -/
theorem privacy_semi_honest_users_kernel_of_lt {i j : Fin c} (hij : i ≠ j) (hnj : 1 ≤ n j)
    (hℓm : ℓ < m) :
    ∃ X' : (k : Fin c) → Matrix (Fin (n k)) (Fin m) ℝ,
      X' j ≠ X j ∧ (∀ k : Fin c, k ≠ j → X' k = X k) ∧
      (∀ k : Fin c, intermediateRep (X' k) (F k) = intermediateRep (X k) (F k)) ∧
      (∀ k : Fin c, alignedData (intermediateRep (X' k) (F k)) (G k) =
        alignedData (intermediateRep (X k) (F k)) (G k)) ∧
      dcAlignedConcat X' F G = dcAlignedConcat X F G ∧
      userObservation X' L A F G train i = userObservation X L A F G train i := by
  obtain ⟨Δ, hΔne, hΔmul⟩ := exists_nonzero_ker_mul_basis_eq_zero hnj hℓm (F j)
  let X' := Function.update X j (X j + Δ)
  have hIR : ∀ k : Fin c, intermediateRep (X' k) (F k) = intermediateRep (X k) (F k) := fun k ↦ by
    by_cases hk : k = j
    · subst hk; rw [intermediateRep_def, intermediateRep_def]
      simp only [X', Function.update_self, Matrix.add_mul, hΔmul, add_zero]
    · simp only [X', Function.update_of_ne hk]
  have hAlign : ∀ k : Fin c, alignedData (intermediateRep (X' k) (F k)) (G k) =
      alignedData (intermediateRep (X k) (F k)) (G k) := fun k ↦ by rw [hIR k]
  have hConcat : dcAlignedConcat X' F G = dcAlignedConcat X F G := by
    rw [dcAlignedConcat_def, dcAlignedConcat_def]; congr 1; funext k; exact hAlign k
  have hView : userObservation X' L A F G train i = userObservation X L A F G train i := by
    rw [userObservation_def, userObservation_def, hConcat]; dsimp only [X']
    rw [Function.update_of_ne hij]
  exact ⟨X', by simpa only [X', Function.update_self] using add_ne_self_of_ne_zero (X j) Δ hΔne,
    fun k hk ↦ Function.update_of_ne hk _ X, hIR, hAlign, hConcat, hView⟩

end SemiHonestUsers

/-! ### 3. Semi-honest analyst privacy (`theorem: privacy-semi-honest-analyst`) -/

section SemiHonestAnalyst

private lemma left_mul_concordance_iff {c m ℓ : ℕ}
    {M L : Matrix (Fin m) (Fin m) ℝ} (hML : M * L = 1)
    (F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ) (G : Fin c → Matrix (Fin ℓ) (Fin ℓ) ℝ) :
    (IsWeaklyConcordant (fun k ↦ L * F k) G ↔ IsWeaklyConcordant F G) ∧
    (IsOrthogonallyConcordant (fun k ↦ L * F k) G ↔ IsOrthogonallyConcordant F G) := by
  have hEq : ∀ i j : Fin c, (L * F i) * G i = (L * F j) * G j ↔ F i * G i = F j * G j :=
    fun i j ↦ ⟨fun h ↦ by
      simpa only [← Matrix.mul_assoc, hML, Matrix.one_mul] using congrArg (fun Z ↦ M * Z) h,
      fun h ↦ by rw [Matrix.mul_assoc, h, Matrix.mul_assoc]⟩
  rw [isWeaklyConcordant_def, isWeaklyConcordant_def, isOrthogonallyConcordant_def,
    isOrthogonallyConcordant_def]
  exact ⟨and_congr Iff.rfl (forall₂_congr hEq), and_congr Iff.rfl (forall₂_congr hEq)⟩

private lemma left_mul_sameSpan_iff {c m ℓ : ℕ} [NeZero c]
    {M L : Matrix (Fin m) (Fin m) ℝ} (hML : M * L = 1) (F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ) :
    (∀ i : Fin c, ∃ E : Matrix (Fin ℓ) (Fin ℓ) ℝ, IsUnit E ∧ F i = F 0 * E) ↔
      (∀ i : Fin c, ∃ E : Matrix (Fin ℓ) (Fin ℓ) ℝ, IsUnit E ∧ L * F i = (L * F 0) * E) :=
  forall_congr' fun _ ↦ exists_congr fun _ ↦ and_congr Iff.rfl
    ⟨fun hFi ↦ by rw [hFi, Matrix.mul_assoc], fun hFi' ↦ by
      simpa only [← Matrix.mul_assoc, hML, Matrix.one_mul] using congrArg (fun Z ↦ M * Z) hFi'⟩

private lemma left_mul_dcAssumption_iff {c a m ℓ : ℕ} [NeZero c]
    {M L : Matrix (Fin m) (Fin m) ℝ} (hML : M * L = 1) (hMu : IsUnit M) (hLu : IsUnit L)
    (A : Matrix (Fin a) (Fin m) ℝ) (F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ) :
    DCAssumption A F ↔ DCAssumption (A * M) (fun k ↦ L * F k) := by
  have hSpan := left_mul_sameSpan_iff hML F
  exact ⟨fun h ↦ ⟨by rw [rank_mul_isUnit A hMu, h.anchor_fullRank], hSpan.mp h.sameSpan,
      by rw [rank_isUnit_mul hLu (F 0), h.basis_fullRank]⟩,
    fun h ↦ ⟨by have hr := h.anchor_fullRank; rwa [rank_mul_isUnit A hMu] at hr,
      hSpan.mpr h.sameSpan, by have hr := h.basis_fullRank; rwa [rank_isUnit_mul hLu (F 0)] at hr⟩⟩

section AnalystViews

variable {c a m ℓ p : ℕ} {n : Fin c → ℕ}
  (X : (k : Fin c) → Matrix (Fin (n k)) (Fin m) ℝ)
  (L : (k : Fin c) → Matrix (Fin (n k)) (Fin p) ℝ) (A : Matrix (Fin a) (Fin m) ℝ)
  (F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ)

/-- Semi-honest analyst observation (`main.tex:402`, `main.tex:429-432`):
`(fun k ↦ intermediateRep (X k) (F k), L, fun k ↦ anchorRep A (F k))`. -/
def analystObservation :
    ((k : Fin c) → Matrix (Fin (n k)) (Fin ℓ) ℝ) ×
      ((k : Fin c) → Matrix (Fin (n k)) (Fin p) ℝ) × (Fin c → Matrix (Fin a) (Fin ℓ) ℝ) :=
  (fun k ↦ intermediateRep (X k) (F k), L, fun k ↦ anchorRep A (F k))

theorem analystObservation_def : analystObservation X L A F =
    (fun k ↦ intermediateRep (X k) (F k), L, fun k ↦ anchorRep A (F k)) := by rfl

/-- Global `GL(m)` gauge invariance of `analystObservation` (`X' k := X k * M`, `A' := A * M`,
`F' k := M⁻¹ * F k`). -/
theorem analystObservation_gauge_isUnit {M : Matrix (Fin m) (Fin m) ℝ} (hM : IsUnit M) :
    analystObservation (fun k ↦ X k * M) L (A * M) (fun k ↦ M⁻¹ * F k) =
      analystObservation X L A F := by
  have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM)
  rw [analystObservation_def, analystObservation_def]; congr 1
  · funext k; rw [intermediateRep_def, intermediateRep_def, Matrix.mul_assoc,
      ← Matrix.mul_assoc M M⁻¹ (F k), hMM, Matrix.one_mul]
  · congr 1; funext k; rw [anchorRep_def, anchorRep_def, Matrix.mul_assoc,
      ← Matrix.mul_assoc M M⁻¹ (F k), hMM, Matrix.one_mul]

/-- Global `O(m)` gauge invariance of `analystObservation` (`X' k := X k * M`, `A' := A * M`,
`F' k := Mᵀ * F k`). -/
theorem analystObservation_gauge_orthogonal {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M ∈ Matrix.orthogonalGroup (Fin m) ℝ) :
    analystObservation (fun k ↦ X k * M) L (A * M) (fun k ↦ Mᵀ * F k) =
      analystObservation X L A F := by
  rw [analystObservation_def, analystObservation_def]; congr 1
  · funext k; exact intermediateRep_mul_orthogonal (X k) (F k) hM
  · congr 1; funext k; exact anchorRep_mul_orthogonal A (F k) hM

/-- Kernel ambiguity against a semi-honest analyst when `ℓ < m` and `1 ≤ n j`
(`theorem: privacy-semi-honest-analyst`, `main.tex:422-432`). -/
theorem privacy_semi_honest_analyst_kernel_of_lt (j : Fin c) (hnj : 1 ≤ n j) (hℓm : ℓ < m) :
    ∃ X' : (k : Fin c) → Matrix (Fin (n k)) (Fin m) ℝ,
      X' j ≠ X j ∧ (∀ k : Fin c, k ≠ j → X' k = X k) ∧
      analystObservation X' L A F = analystObservation X L A F := by
  obtain ⟨Δ, hΔne, hΔmul⟩ := exists_nonzero_ker_mul_basis_eq_zero hnj hℓm (F j)
  let X' := Function.update X j (X j + Δ)
  refine ⟨X', by simpa only [X', Function.update_self] using add_ne_self_of_ne_zero (X j) Δ hΔne,
    fun k hk ↦ Function.update_of_ne hk _ X, ?_⟩
  rw [analystObservation_def, analystObservation_def]; congr 1; funext k
  by_cases hk : k = j
  · subst hk; rw [intermediateRep_def, intermediateRep_def]
    simp only [X', Function.update_self, Matrix.add_mul, hΔmul, add_zero]
  · simp only [X', Function.update_of_ne hk]

end AnalystViews

/-- Global `GL(m)` gauge transformation preserves `DCAssumption` (with identical transition
matrices `E_k`), weak concordance, and orthogonal concordance. -/
theorem dc_concordance_gauge_isUnit {c a m ℓ : ℕ} [NeZero c]
    (A : Matrix (Fin a) (Fin m) ℝ) (F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ)
    (G : Fin c → Matrix (Fin ℓ) (Fin ℓ) ℝ) {M : Matrix (Fin m) (Fin m) ℝ} (hM : IsUnit M) :
    (DCAssumption A F ↔ DCAssumption (A * M) (fun k ↦ M⁻¹ * F k)) ∧
    (IsWeaklyConcordant (fun k ↦ M⁻¹ * F k) G ↔ IsWeaklyConcordant F G) ∧
    (IsOrthogonallyConcordant (fun k ↦ M⁻¹ * F k) G ↔ IsOrthogonallyConcordant F G) := by
  have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM)
  exact ⟨left_mul_dcAssumption_iff hMM hM (isUnit_nonsing_inv hM) A F,
    left_mul_concordance_iff hMM F G⟩

/-- Global `O(m)` gauge invariance preserves `DCAssumption`, `ODCAssumption`, weak concordance,
and orthogonal concordance (with identical transition matrices `E_k`). -/
theorem assumptions_concordance_gauge_orthogonal {c a m ℓ : ℕ} [NeZero c]
    (A : Matrix (Fin a) (Fin m) ℝ) (F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ)
    (G : Fin c → Matrix (Fin ℓ) (Fin ℓ) ℝ) {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M ∈ Matrix.orthogonalGroup (Fin m) ℝ) :
    (DCAssumption A F ↔ DCAssumption (A * M) (fun k ↦ Mᵀ * F k)) ∧
    (ODCAssumption A F ↔ ODCAssumption (A * M) (fun k ↦ Mᵀ * F k)) ∧
    (IsWeaklyConcordant (fun k ↦ Mᵀ * F k) G ↔ IsWeaklyConcordant F G) ∧
    (IsOrthogonallyConcordant (fun k ↦ Mᵀ * F k) G ↔ IsOrthogonallyConcordant F G) := by
  have hMMt : M * Mᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hM
  have hMu : IsUnit M := isUnit_of_mem_orthogonalGroup hM
  have hMt : Mᵀ ∈ Matrix.orthogonalGroup (Fin m) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
    exact (Matrix.mem_orthogonalGroup_iff' _ _).mp hM
  have hSpan := left_mul_sameSpan_iff hMMt F
  have hOrtho : (∀ i : Fin c, (F i).IsOrthonormalCols) ↔
      ∀ i : Fin c, (Mᵀ * F i).IsOrthonormalCols :=
    forall_congr' fun i ↦ ⟨fun hi ↦ isOrthonormalCols_orthogonal_mul hM hi, fun hi ↦ by
      simpa only [Matrix.transpose_transpose, ← Matrix.mul_assoc, hMMt, Matrix.one_mul] using
        isOrthonormalCols_orthogonal_mul hMt hi⟩
  have hODC : ODCAssumption A F ↔ ODCAssumption (A * M) (fun k ↦ Mᵀ * F k) :=
    ⟨fun h ↦ ⟨by rw [rank_mul_isUnit A hMu, h.anchor_fullRank], hSpan.mp h.sameSpan,
        hOrtho.mp h.orthonormalCols⟩,
      fun h ↦ ⟨by have hr := h.anchor_fullRank; rwa [rank_mul_isUnit A hMu] at hr,
        hSpan.mpr h.sameSpan, hOrtho.mpr h.orthonormalCols⟩⟩
  exact ⟨left_mul_dcAssumption_iff hMMt hMu (isUnit_of_mem_orthogonalGroup hMt) A F,
    hODC, left_mul_concordance_iff hMMt F G⟩

section AnalystIndistinguishability

variable {c a m ℓ p : ℕ} [NeZero c] {n : Fin c → ℕ}
  (X : (k : Fin c) → Matrix (Fin (n k)) (Fin m) ℝ)
  (L : (k : Fin c) → Matrix (Fin (n k)) (Fin p) ℝ) (A : Matrix (Fin a) (Fin m) ℝ)
  (F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ) (G : Fin c → Matrix (Fin ℓ) (Fin ℓ) ℝ)

/-- **Privacy against a semi-honest analyst** (`theorem: privacy-semi-honest-analyst`,
`main.tex:422-432`): whenever `X j ≠ 0`, `M = -1 ∈ O(m)` yields `(X', A', F')` with `X' j ≠ X j`,
identical `analystObservation`, and preserved `DC` / `ODC` assumptions and concordance. -/
theorem privacy_semi_honest_analyst_indistinguishable (j : Fin c) (hXj : X j ≠ 0) :
    ∃ (X' : (k : Fin c) → Matrix (Fin (n k)) (Fin m) ℝ)
      (A' : Matrix (Fin a) (Fin m) ℝ) (F' : Fin c → Matrix (Fin m) (Fin ℓ) ℝ),
      X' j ≠ X j ∧ analystObservation X' L A' F' = analystObservation X L A F ∧
      (DCAssumption A F ↔ DCAssumption A' F') ∧
      (ODCAssumption A F ↔ ODCAssumption A' F') ∧
      (IsWeaklyConcordant F' G ↔ IsWeaklyConcordant F G) ∧
      (IsOrthogonallyConcordant F' G ↔ IsOrthogonallyConcordant F G) :=
  ⟨fun k ↦ X k * (-1), A * (-1), fun k ↦ (-1 : Matrix (Fin m) (Fin m) ℝ)ᵀ * F k,
    matrix_mul_neg_one_ne hXj,
    analystObservation_gauge_orthogonal X L A F (neg_one_mem_orthogonalGroup m),
    assumptions_concordance_gauge_orthogonal A F G (neg_one_mem_orthogonalGroup m)⟩

/-- Anchor indistinguishability under a semi-honest analyst (`A ≠ 0` gives `A' ≠ A`). -/
theorem privacy_semi_honest_analyst_anchor_indistinguishable (hA : A ≠ 0) :
    ∃ (X' : (k : Fin c) → Matrix (Fin (n k)) (Fin m) ℝ)
      (A' : Matrix (Fin a) (Fin m) ℝ) (F' : Fin c → Matrix (Fin m) (Fin ℓ) ℝ),
      A' ≠ A ∧ analystObservation X' L A' F' = analystObservation X L A F ∧
      (DCAssumption A F ↔ DCAssumption A' F') ∧
      (ODCAssumption A F ↔ ODCAssumption A' F') ∧
      (IsWeaklyConcordant F' G ↔ IsWeaklyConcordant F G) ∧
      (IsOrthogonallyConcordant F' G ↔ IsOrthogonallyConcordant F G) :=
  ⟨fun k ↦ X k * (-1), A * (-1), fun k ↦ (-1 : Matrix (Fin m) (Fin m) ℝ)ᵀ * F k,
    matrix_mul_neg_one_ne hA,
    analystObservation_gauge_orthogonal X L A F (neg_one_mem_orthogonalGroup m),
    assumptions_concordance_gauge_orthogonal A F G (neg_one_mem_orthogonalGroup m)⟩

end AnalystIndistinguishability

end SemiHonestAnalyst

/-! ### 4. Collusion pseudoinverse recovery (`main.tex:466`) -/

section Collusion

/-- Collusion secret-basis recovery (`main.tex:466`): whenever `A.rank = m`,
`A.pinv * anchorRep A F_j = F_j`. -/
theorem collusion_secretBasis_recovery {a m ℓ : ℕ} {A : Matrix (Fin a) (Fin m) ℝ}
    (hA : A.rank = m) (F_j : Matrix (Fin m) (Fin ℓ) ℝ) : A.pinv * anchorRep A F_j = F_j := by
  rw [anchorRep_def, ← Matrix.mul_assoc, pinv_mul_self_of_rank_eq hA, Matrix.one_mul]

/-- Under `DCAssumption`, `A.pinv * anchorRep A (F j) = F j` for every `j` (`main.tex:466`). -/
theorem DCAssumption.collusion_secretBasis_recovery {c a m ℓ : ℕ} [NeZero c]
    {A : Matrix (Fin a) (Fin m) ℝ} {F : Fin c → Matrix (Fin m) (Fin ℓ) ℝ}
    (hDC : DCAssumption A F) (j : Fin c) : A.pinv * anchorRep A (F j) = F j :=
  Papers.arxiv_2403_02780.collusion_secretBasis_recovery hDC.anchor_fullRank (F j)

/-- Even after recovering `F_j` under collusion (`main.tex:466`), when `ℓ < m` and `1 ≤ n_j`,
`X_j` remains non-unique given `intermediateRep X_j F_j`. -/
theorem collusion_privateData_still_ambiguous {n_j m ℓ : ℕ} (hnj : 1 ≤ n_j) (hℓm : ℓ < m)
    (X_j : Matrix (Fin n_j) (Fin m) ℝ) (F_j : Matrix (Fin m) (Fin ℓ) ℝ) :
    ∃ X'_j : Matrix (Fin n_j) (Fin m) ℝ,
      X'_j ≠ X_j ∧ intermediateRep X'_j F_j = intermediateRep X_j F_j := by
  obtain ⟨Δ, hΔne, hΔmul⟩ := exists_nonzero_ker_mul_basis_eq_zero hnj hℓm F_j
  exact ⟨X_j + Δ, add_ne_self_of_ne_zero X_j Δ hΔne,
    by rw [intermediateRep_def, intermediateRep_def, Matrix.add_mul, hΔmul, add_zero]⟩

end Collusion

/-! ### 5. Communication overhead (`subsec:communication`, `main.tex:473-650`) -/

section Communication

/-- Per-user DC uplink payload in bytes (`eq:dc-uplink`, `main.tex:488`). -/
noncomputable def dcUplinkBytes (n_i a ℓ : ℕ) (q : ℝ) : ℝ := ((n_i : ℝ) + a) * ℓ * q / 8

theorem dcUplinkBytes_def (n_i a ℓ : ℕ) (q : ℝ) :
    dcUplinkBytes n_i a ℓ q = ((n_i : ℝ) + (a : ℝ)) * (ℓ : ℝ) * q / 8 := by rfl

/-- Per-user DC downlink payload in bytes (`eq:dc-downlink`, `main.tex:494`). -/
noncomputable def dcDownlinkBytes (ℓ N : ℕ) (q : ℝ) : ℝ := ((ℓ : ℝ) ^ 2 + N) * q / 8

theorem dcDownlinkBytes_def (ℓ N : ℕ) (q : ℝ) :
    dcDownlinkBytes ℓ N q = ((ℓ : ℝ) ^ 2 + (N : ℝ)) * q / 8 := by rfl

/-- Byte size of one raw anchor matrix copy (`eq:anchor-onecopy`, `main.tex:501`). -/
noncomputable def anchorOneCopyBytes (a m : ℕ) (q : ℝ) : ℝ := (a : ℝ) * m * q / 8

theorem anchorOneCopyBytes_def (a m : ℕ) (q : ℝ) :
    anchorOneCopyBytes a m q = (a : ℝ) * (m : ℝ) * q / 8 := by rfl

/-- Aggregate anchor distribution traffic in bytes (`eq:anchor`, `main.tex:506`). -/
noncomputable def anchorTrafficBytes (γ : ℝ) (a m : ℕ) (q : ℝ) : ℝ :=
  γ * anchorOneCopyBytes a m q

theorem anchorTrafficBytes_def (γ : ℝ) (a m : ℕ) (q : ℝ) :
    anchorTrafficBytes γ a m q = γ * anchorOneCopyBytes a m q := by rfl

/-- Aggregate DC communication traffic in bytes (`eq:dc-total`, `main.tex:518`). -/
noncomputable def dcTotalBytes {c : ℕ} (n : Fin c → ℕ) (a m ℓ N : ℕ) (γ q : ℝ) : ℝ :=
  (∑ i : Fin c, (dcUplinkBytes (n i) a ℓ q + dcDownlinkBytes ℓ N q)) +
    anchorTrafficBytes γ a m q

theorem dcTotalBytes_def {c : ℕ} (n : Fin c → ℕ) (a m ℓ N : ℕ) (γ q : ℝ) :
    dcTotalBytes n a m ℓ N γ q =
      (∑ i : Fin c, (dcUplinkBytes (n i) a ℓ q + dcDownlinkBytes ℓ N q)) +
        anchorTrafficBytes γ a m q := by rfl

/-- Cumulative FL communication traffic over `R` rounds (`eq:fl-total`, `main.tex:528`). -/
noncomputable def flTotalBytes (R p : ℝ) (c N : ℕ) (q : ℝ) : ℝ :=
  2 * R * p * (c : ℝ) * ((N : ℝ) * q / 8)

theorem flTotalBytes_def (R p : ℝ) (c N : ℕ) (q : ℝ) :
    flTotalBytes R p c N q = 2 * R * p * (c : ℝ) * ((N : ℝ) * q / 8) := by rfl

/-- Break-even number of FL rounds `R*` (`eq:Rstar`, `main.tex:535-539`). -/
noncomputable def breakEvenRounds {c : ℕ} (n : Fin c → ℕ) (a m ℓ N : ℕ) (p γ : ℝ) : ℝ :=
  ((∑ i : Fin c, (n i : ℝ)) / (c : ℝ) + (a : ℝ)) * (ℓ : ℝ) / (2 * p * (N : ℝ)) +
    ((ℓ : ℝ) ^ 2 + (N : ℝ)) / (2 * p * (N : ℝ)) +
    γ * (a : ℝ) * (m : ℝ) / (2 * p * (c : ℝ) * (N : ℝ))

theorem breakEvenRounds_def {c : ℕ} (n : Fin c → ℕ) (a m ℓ N : ℕ) (p γ : ℝ) :
    breakEvenRounds n a m ℓ N p γ =
      ((∑ i : Fin c, (n i : ℝ)) / (c : ℝ) + (a : ℝ)) * (ℓ : ℝ) / (2 * p * (N : ℝ)) +
        ((ℓ : ℝ) ^ 2 + (N : ℝ)) / (2 * p * (N : ℝ)) +
        γ * (a : ℝ) * (m : ℝ) / (2 * p * (c : ℝ) * (N : ℝ)) := by rfl

/-- End-to-end DC transfer time estimate (`eq:time-model`, `main.tex:614`). -/
noncomputable def dcTransferTime {c : ℕ} (n : Fin c → ℕ) (a m ℓ N : ℕ) (γ q β τ : ℝ) : ℝ :=
  8 * dcTotalBytes n a m ℓ N γ q / β + 3 * τ

theorem dcTransferTime_def {c : ℕ} (n : Fin c → ℕ) (a m ℓ N : ℕ) (γ q β τ : ℝ) :
    dcTransferTime n a m ℓ N γ q β τ = 8 * dcTotalBytes n a m ℓ N γ q / β + 3 * τ := by rfl

/-- End-to-end FL transfer time estimate (`eq:time-model`, `main.tex:616`). -/
noncomputable def flTransferTime (R p : ℝ) (c N : ℕ) (q β τ : ℝ) : ℝ :=
  8 * flTotalBytes R p c N q / β + 2 * R * τ

theorem flTransferTime_def (R p : ℝ) (c N : ℕ) (q β τ : ℝ) :
    flTransferTime R p c N q β τ = 8 * flTotalBytes R p c N q / β + 2 * R * τ := by rfl

private lemma dcTotalBytes_eq_q_mul {c : ℕ} (n : Fin c → ℕ) (a m ℓ N : ℕ) (γ q : ℝ) :
    dcTotalBytes n a m ℓ N γ q =
      q * ((∑ i : Fin c, (((n i : ℝ) + (a : ℝ)) * (ℓ : ℝ) / 8 +
        ((ℓ : ℝ) ^ 2 + (N : ℝ)) / 8)) + γ * ((a : ℝ) * (m : ℝ) / 8)) := by
  rw [dcTotalBytes_def, anchorTrafficBytes_def, anchorOneCopyBytes_def]
  simp only [dcUplinkBytes_def, dcDownlinkBytes_def]
  have hterm : ∀ i : Fin c, ((n i : ℝ) + (a : ℝ)) * (ℓ : ℝ) * q / 8 +
      ((ℓ : ℝ) ^ 2 + (N : ℝ)) * q / 8 =
      q * (((n i : ℝ) + (a : ℝ)) * (ℓ : ℝ) / 8 + ((ℓ : ℝ) ^ 2 + (N : ℝ)) / 8) := fun _ ↦ by ring
  simp_rw [hterm, ← Finset.mul_sum]; ring

private lemma flTotalBytes_eq_mul_round (R p : ℝ) (c N : ℕ) (q : ℝ) :
    flTotalBytes R p c N q = R * (2 * p * (c : ℝ) * ((N : ℝ) * q / 8)) := by
  rw [flTotalBytes_def]; ring

/-- Closed form of `dcTotalBytes` via mean sample count `nBar = (∑ i, n i) / c`
(`eq:dc-total`, `main.tex:519`), for `0 < c`. -/
theorem dcTotalBytes_eq_avg {c : ℕ} (hc : 0 < c) (n : Fin c → ℕ) (a m ℓ N : ℕ) (γ q : ℝ) :
    dcTotalBytes n a m ℓ N γ q =
      (q / 8) * ((c : ℝ) * (((∑ i : Fin c, (n i : ℝ)) / (c : ℝ) + (a : ℝ)) * (ℓ : ℝ) +
        ((ℓ : ℝ) ^ 2 + (N : ℝ))) + γ * (a : ℝ) * (m : ℝ)) := by
  have hc0 : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  rw [dcTotalBytes_def, anchorTrafficBytes_def, anchorOneCopyBytes_def]
  simp only [dcUplinkBytes_def, dcDownlinkBytes_def]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hlin : ∀ i : Fin c, (((n i : ℝ) + (a : ℝ)) * (ℓ : ℝ) * q / 8) =
      (n i : ℝ) * ((ℓ : ℝ) * q / 8) + (a : ℝ) * ((ℓ : ℝ) * q / 8) := fun _ ↦ by ring
  simp_rw [hlin, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul]; field_simp

/-- At `R = breakEvenRounds`, DC and FL incur identical traffic (`main.tex:533-539`), for
`0 < p`, `0 < N`, `0 < c`. -/
theorem dcTotalBytes_eq_flTotalBytes_at_breakEven {c : ℕ} (hc : 0 < c) (n : Fin c → ℕ)
    (a m ℓ N : ℕ) (hN : 0 < N) {p : ℝ} (hp : 0 < p) (γ q : ℝ) :
    dcTotalBytes n a m ℓ N γ q = flTotalBytes (breakEvenRounds n a m ℓ N p γ) p c N q := by
  have hc0 : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hp0 : p ≠ 0 := hp.ne'
  rw [dcTotalBytes_eq_avg hc, flTotalBytes_def, breakEvenRounds_def]; field_simp

/-- `dcTotalBytes ≤ flTotalBytes R` iff `breakEvenRounds ≤ R`, under `0 < q`, `0 < p`,
`0 < N`, `0 < c` (`main.tex:541`). -/
theorem dcTotalBytes_le_flTotalBytes_iff {c : ℕ} (hc : 0 < c) (n : Fin c → ℕ)
    (a m ℓ N : ℕ) (hN : 0 < N) {R p γ q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    dcTotalBytes n a m ℓ N γ q ≤ flTotalBytes R p c N q ↔
      breakEvenRounds n a m ℓ N p γ ≤ R := by
  rw [dcTotalBytes_eq_flTotalBytes_at_breakEven hc n a m ℓ N hN hp γ q,
    flTotalBytes_eq_mul_round, flTotalBytes_eq_mul_round]
  exact mul_le_mul_iff_left₀ (by positivity)

/-- DC is at least as communication-efficient as `R` rounds of FL whenever `⌈R*⌉ ≤ R`
(`main.tex:541`), for `0 ≤ q`, `0 < p`, `0 < N`, `0 < c`. -/
theorem dcTotalBytes_le_flTotalBytes_of_ceil {c : ℕ} (hc : 0 < c) (n : Fin c → ℕ)
    (a m ℓ N : ℕ) (hN : 0 < N) {R p γ q : ℝ} (hp : 0 < p) (hq : 0 ≤ q)
    (hR : (Nat.ceil (breakEvenRounds n a m ℓ N p γ) : ℝ) ≤ R) :
    dcTotalBytes n a m ℓ N γ q ≤ flTotalBytes R p c N q := by
  rw [dcTotalBytes_eq_flTotalBytes_at_breakEven hc n a m ℓ N hN hp γ q,
    flTotalBytes_eq_mul_round, flTotalBytes_eq_mul_round]
  exact mul_le_mul_of_nonneg_right ((Nat.le_ceil _).trans hR) (by positivity)

/-- Natural-number round threshold form of `dcTotalBytes_le_flTotalBytes_of_ceil`
(`main.tex:541`). -/
theorem dcTotalBytes_le_flTotalBytes_of_nat_ceil {c : ℕ} (hc : 0 < c) (n : Fin c → ℕ)
    (a m ℓ N R : ℕ) (hN : 0 < N) {p γ q : ℝ} (hp : 0 < p) (hq : 0 ≤ q)
    (hR : Nat.ceil (breakEvenRounds n a m ℓ N p γ) ≤ R) :
    dcTotalBytes n a m ℓ N γ q ≤ flTotalBytes (R : ℝ) p c N q :=
  dcTotalBytes_le_flTotalBytes_of_ceil hc n a m ℓ N hN hp hq (by exact_mod_cast hR)

/-- Bit-width scaling `B^{DC}(q) = (q / q₀) * B^{DC}(q₀)` (`main.tex:545`). -/
theorem dcTotalBytes_scale_q {c : ℕ} (n : Fin c → ℕ) (a m ℓ N : ℕ) (γ q : ℝ) {q₀ : ℝ}
    (hq₀ : q₀ ≠ 0) : dcTotalBytes n a m ℓ N γ q = (q / q₀) * dcTotalBytes n a m ℓ N γ q₀ := by
  let S : ℝ := (∑ i : Fin c, (((n i : ℝ) + (a : ℝ)) * (ℓ : ℝ) / 8 +
    ((ℓ : ℝ) ^ 2 + (N : ℝ)) / 8)) + γ * ((a : ℝ) * (m : ℝ) / 8)
  have h1 : dcTotalBytes n a m ℓ N γ q = q * S := dcTotalBytes_eq_q_mul n a m ℓ N γ q
  have h2 : dcTotalBytes n a m ℓ N γ q₀ = q₀ * S := dcTotalBytes_eq_q_mul n a m ℓ N γ q₀
  rw [h1, h2]; field_simp

/-- Bit-width scaling `B^{FL}(q) = (q / q₀) * B^{FL}(q₀)` (`main.tex:547`). -/
theorem flTotalBytes_scale_q (R p : ℝ) (c N : ℕ) (q : ℝ) {q₀ : ℝ} (hq₀ : q₀ ≠ 0) :
    flTotalBytes R p c N q = (q / q₀) * flTotalBytes R p c N q₀ := by
  rw [flTotalBytes_def, flTotalBytes_def]; field_simp

/-- Unicast anchor distribution (`γ = c`, `0 < c`) cancels `c` in `breakEvenRounds`
(`main.tex:541`). -/
theorem breakEvenRounds_unicast {c : ℕ} (hc : 0 < c) (n : Fin c → ℕ) (a m ℓ N : ℕ) (p : ℝ) :
    breakEvenRounds n a m ℓ N p (c : ℝ) =
      ((∑ i : Fin c, (n i : ℝ)) / (c : ℝ) + (a : ℝ)) * (ℓ : ℝ) / (2 * p * (N : ℝ)) +
        ((ℓ : ℝ) ^ 2 + (N : ℝ)) / (2 * p * (N : ℝ)) + (a : ℝ) * (m : ℝ) / (2 * p * (N : ℝ)) := by
  have hc0 : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'; rw [breakEvenRounds_def]
  have hanc : (c : ℝ) * (a : ℝ) * (m : ℝ) / (2 * p * (c : ℝ) * (N : ℝ)) =
      (a : ℝ) * (m : ℝ) / (2 * p * (N : ℝ)) := by
    by_cases hp : p = 0
    · simp [hp]
    · by_cases hN : (N : ℝ) = 0 <;> [simp [hN]; field_simp]
  rw [hanc]

/-- When all `c > 0` users hold `n₀` samples and `γ = c`, `breakEvenRounds` is independent of
`c`. -/
theorem breakEvenRounds_unicast_const {c : ℕ} (hc : 0 < c) (n₀ a m ℓ N : ℕ) (p : ℝ) :
    breakEvenRounds (fun _ : Fin c ↦ n₀) a m ℓ N p (c : ℝ) =
      (((n₀ : ℝ) + (a : ℝ)) * (ℓ : ℝ) + ((ℓ : ℝ) ^ 2 + (N : ℝ)) +
        (a : ℝ) * (m : ℝ)) / (2 * p * (N : ℝ)) := by
  have hc0 : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  rw [breakEvenRounds_unicast hc, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hc0]; ring

/-- Inverse proportionality `R*(p) = (1 / p) * R*(1)` (`main.tex:543`). -/
theorem breakEvenRounds_scale_p {c : ℕ} (n : Fin c → ℕ) (a m ℓ N : ℕ) (p γ : ℝ) :
    breakEvenRounds n a m ℓ N p γ = (1 / p) * breakEvenRounds n a m ℓ N 1 γ := by
  rw [breakEvenRounds_def, breakEvenRounds_def]; by_cases hp : p = 0 <;> [simp [hp]; field_simp]

/-- `breakEvenRounds` decreases monotonically with model size `N` (`main.tex:543`). -/
theorem breakEvenRounds_antitone_N {c : ℕ} (n : Fin c → ℕ) (a m ℓ N₁ N₂ : ℕ)
    (hN₁ : 0 < N₁) (hN : N₁ ≤ N₂) {p γ : ℝ} (hp : 0 < p) (hγ : 0 ≤ γ) :
    breakEvenRounds n a m ℓ N₂ p γ ≤ breakEvenRounds n a m ℓ N₁ p γ := by
  have hN₁R : (0 : ℝ) < (N₁ : ℝ) := Nat.cast_pos.mpr hN₁
  have hN₂R : (0 : ℝ) < (N₂ : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hN₁ hN)
  have hNR : (N₁ : ℝ) ≤ (N₂ : ℝ) := Nat.cast_le.mpr hN
  rw [breakEvenRounds_def, breakEvenRounds_def]
  have hmid : ((ℓ : ℝ) ^ 2 + (N₂ : ℝ)) / (2 * p * (N₂ : ℝ)) ≤
      ((ℓ : ℝ) ^ 2 + (N₁ : ℝ)) / (2 * p * (N₁ : ℝ)) := by
    have hsplit : ∀ k : ℕ, (k : ℝ) ≠ 0 → ((ℓ : ℝ) ^ 2 + (k : ℝ)) / (2 * p * (k : ℝ)) =
        (ℓ : ℝ) ^ 2 / (2 * p * (k : ℝ)) + 1 / (2 * p) := fun _ _ ↦ by field_simp
    rw [hsplit N₂ hN₂R.ne', hsplit N₁ hN₁R.ne']; gcongr
  have hlast : γ * (a : ℝ) * (m : ℝ) / (2 * p * (c : ℝ) * (N₂ : ℝ)) ≤
      γ * (a : ℝ) * (m : ℝ) / (2 * p * (c : ℝ) * (N₁ : ℝ)) := by
    by_cases hc : c = 0
    · simp [hc]
    · have hcpos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc); gcongr
  gcongr

/-- Transfer-time comparison (`eq:time-model`, `main.tex:613-618`). -/
theorem dcTransferTime_le_flTransferTime {c : ℕ} (n : Fin c → ℕ) (a m ℓ N : ℕ)
    {R p γ q β τ : ℝ} (hB : dcTotalBytes n a m ℓ N γ q ≤ flTotalBytes R p c N q)
    (hR : (3 : ℝ) / 2 ≤ R) (hβ : 0 < β) (hτ : 0 ≤ τ) :
    dcTransferTime n a m ℓ N γ q β τ ≤ flTransferTime R p c N q β τ := by
  rw [dcTransferTime_def, flTransferTime_def]
  have h1 : 8 * dcTotalBytes n a m ℓ N γ q / β ≤ 8 * flTotalBytes R p c N q / β := by gcongr
  have h2 : 3 * τ ≤ 2 * R * τ := by nlinarith
  linarith

/-- Healthcare benchmark (`main.tex:638-649`): verifies `B^{DC} ≈ 10.4 GB`,
`B^{FL}(R = 1, p = 1) = 20 GB`, and `5.1 < R* < 5.3` at `p = 0.1`. -/
theorem healthcare_communication_example :
    let n : Fin 100 → ℕ := fun _ ↦ 1000
    dcTotalBytes n 1000 784 100 25000000 100 32 = 10397600000 ∧
    10390000000 < dcTotalBytes n 1000 784 100 25000000 100 32 ∧
    dcTotalBytes n 1000 784 100 25000000 100 32 < 10400000000 ∧
    flTotalBytes 1 1 100 25000000 32 = 20000000000 ∧
    breakEvenRounds n 1000 784 100 25000000 (1 / 10) 100 = 51988 / 10000 ∧
    (51 / 10 : ℝ) < breakEvenRounds n 1000 784 100 25000000 (1 / 10) 100 ∧
    breakEvenRounds n 1000 784 100 25000000 (1 / 10) 100 < 53 / 10 ∧
    Nat.ceil (breakEvenRounds n 1000 784 100 25000000 (1 / 10) 100) = 6 := by
  intro n
  have hDC : dcTotalBytes n 1000 784 100 25000000 100 32 = 10397600000 := by
    rw [dcTotalBytes_eq_avg (by decide : 0 < 100)]; dsimp only [n]
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; norm_num
  have hFL : flTotalBytes 1 1 100 25000000 32 = 20000000000 := by rw [flTotalBytes_def]; norm_num
  have hRstar : breakEvenRounds n 1000 784 100 25000000 (1 / 10) 100 = 51988 / 10000 := by
    dsimp only [n]; rw [show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num,
      breakEvenRounds_unicast_const (by decide : 0 < 100)]; norm_num
  have hCeil : Nat.ceil (breakEvenRounds n 1000 784 100 25000000 (1 / 10) 100) = 6 := by
    rw [hRstar, Nat.ceil_eq_iff (by norm_num : 6 ≠ 0)]; norm_num
  refine ⟨hDC, ?_, ?_, hFL, hRstar, ?_, ?_, hCeil⟩ <;> norm_num [hDC, hRstar]

end Communication

end Papers.arxiv_2403_02780
