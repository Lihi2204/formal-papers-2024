module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingxuan Zhang, "Spectral localization
   estimates for abstract linear Schr\"odinger equations", arXiv:2409.10873,
   https://arxiv.org/abs/2409.10873. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_10873.RecursiveMonotonicity

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Main Spectral Localization Theorems and Many-Body Estimate

This module derives the end-to-end abstract spectral localization theorems (`thmMain` and its
free, commuting, reflected, and shifted specializations), the Schrödinger-picture norm localization
estimates (`locEst_half_order`, `locEst_of_double_order`), reference-operator invariance lemmas,
and the abstract positivity-preserving many-body monotonicity estimate
(`manyBodyMonoEst_of_commutators`) for Jingxuan Zhang, *"Spectral localization estimates for
abstract linear Schrödinger equations"*, `arXiv:2409.10873v1`, in Lean with standard axioms.

## Main declarations

* **Reference-operator reflection and shift invariance (Remark 2.3):**
  `resolvent_inv_neg_ref`, `resolvent_inv_shiftOp`, `hasBoundedFormCommutator_neg_ref`,
  `hasBoundedFormCommutator_shiftOp`, `isIteratedCommutatorSeq_neg_ref`,
  `isIteratedCommutatorSeq_shiftOp`, `hasBoundedCommutatorCLM_neg_ref`,
  `hasBoundedCommutatorCLM_shiftOp`.
* **End-to-end spectral localization (`Theorem 2.1` & Remarks 2.2–2.3):**
  `thmMain`, `thmMain_free`, `thmMain_commuting`, `thmMain_neg`, `thmMain_shift`.
* **Schrödinger-picture localization estimates (`(locEst)`, Remark 2.1):**
  `locEst_half_order`, `locEst_of_double_order`.
* **Many-body second quantization (`(MEMB)`):**
  `manyBodyMonoEst_of_commutators`.

## Source correspondence

* Section 1, Eq. `(locEst)` (`MVENonLoc7.tex`, lines 458–461).
* Section 2.1, Theorem 2.1 (`thmMain`, Eq. `(eLCgen)`, lines 566–573) and Remarks 2.1–2.3
  (lines 576–597).
* Section 2.4, Eq. `(MEMB)` (lines 862–875).
-/

public section

noncomputable section

namespace Papers.arxiv_2409_10873

open Complex Filter Function MeasureTheory Set Topology TauCeti
open scoped InnerProductSpace LinearPMap ContDiff BigOperators Interval

/-! ### 1. Resolvent-Invariance and Reference-Transformation Stability -/

section MainHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma re_inner_le_of_le {A B : H →L[ℂ] H} (hAB : A ≤ B) (x : H) :
    (⟪x, A x⟫_ℂ).re ≤ (⟪x, B x⟫_ℂ).re := by
  have hpos := (ContinuousLinearMap.le_def.mp hAB).re_inner_nonneg_right x
  rw [sub_apply, inner_sub_right, RCLike.re_to_complex, Complex.sub_re] at hpos
  linarith

private lemma resolvent_neg_eq {φ : H →ₗ.[ℂ] H} (hφ : IsSelfAdjoint φ) {z : ℂ} (hz : z.im ≠ 0) :
    (-φ).resolvent z = -φ.resolvent (-z) := by
  have hzm : (-z).im ≠ 0 := by simpa using hz
  have hmem := hφ.mem_resolventSet_of_im_ne_zero (z := -z) hzm
  refine LinearPMap.resolvent_eq_of_isResolventAt ⟨fun y ↦ ?_, fun y ↦ ?_, fun x ↦ ?_⟩
  · change -φ.resolvent (-z) y ∈ φ.domain
    exact φ.domain.neg_mem (LinearPMap.resolvent_mem_domain hmem y)
  · set w := φ.resolvent (-z) y
    have hw : w ∈ φ.domain := LinearPMap.resolvent_mem_domain hmem y
    have hsol := φ.smul_sub_apply_resolvent hmem y
    change z • (-w) - (-φ) ⟨-w, φ.domain.neg_mem hw⟩ = y
    have hphi : (-φ) ⟨-w, φ.domain.neg_mem hw⟩ = φ ⟨w, hw⟩ := by
      rw [LinearPMap.neg_apply]
      change -(φ (-⟨w, hw⟩)) = φ ⟨w, hw⟩
      rw [φ.map_neg, neg_neg]
    rw [hphi, smul_neg, ← neg_smul]; exact hsol
  · set x' : φ.domain := ⟨(x : H), x.2⟩
    have harg : z • (x : H) - (-φ) x = -((-z) • (x' : H) - φ x') := by
      change z • (x' : H) - (-φ x') = -((-z) • (x' : H) - φ x')
      rw [sub_neg_eq_add, neg_smul]; module
    change -(φ.resolvent (-z)) (z • (x : H) - (-φ) x) = (x : H)
    rw [harg, ContinuousLinearMap.map_neg, neg_neg]
    exact φ.resolvent_smul_sub_apply hmem x'

private lemma resolvent_shiftOp_eq {φ : H →ₗ.[ℂ] H} (hφ : IsSelfAdjoint φ) (b : ℝ)
    {z : ℂ} (hz : z.im ≠ 0) :
    (shiftOp φ b).resolvent z = φ.resolvent (z + (b : ℂ)) := by
  have hzb : (z + (b : ℂ)).im ≠ 0 := by simpa using hz
  have hmem := hφ.mem_resolventSet_of_im_ne_zero (z := z + (b : ℂ)) hzb
  refine LinearPMap.resolvent_eq_of_isResolventAt ⟨fun y ↦ ?_, fun y ↦ ?_, fun x ↦ ?_⟩
  · change φ.resolvent (z + (b : ℂ)) y ∈ φ.domain
    exact LinearPMap.resolvent_mem_domain hmem y
  · set u : φ.domain := ⟨φ.resolvent (z + (b : ℂ)) y, LinearPMap.resolvent_mem_domain hmem y⟩
    have hsol := φ.smul_sub_apply_resolvent hmem y
    change z • (u : H) - shiftOp φ b u = y
    rw [shiftOp_apply, add_smul] at *
    linear_combination (norm := module) hsol
  · let x' : φ.domain := ⟨(x : H), x.2⟩
    have harg : z • (x : H) - shiftOp φ b x = (z + (b : ℂ)) • (x' : H) - φ x' := by
      change z • (x' : H) - shiftOp φ b x' = _
      rw [shiftOp_apply, add_smul]; module
    rw [harg]; exact φ.resolvent_smul_sub_apply hmem x'

/-- Resolvent-domain invariance is preserved under negating the reference operator `φ ↦ -φ`. -/
theorem resolvent_inv_neg_ref {H₀ φ : H →ₗ.[ℂ] H} (hφ : IsSelfAdjoint φ)
    (hinv : ∀ z : ℂ, z.im ≠ 0 → ∀ x ∈ H₀.domain, φ.resolvent z x ∈ H₀.domain) :
    ∀ z : ℂ, z.im ≠ 0 → ∀ x ∈ H₀.domain, (-φ).resolvent z x ∈ H₀.domain := fun z hz x hx ↦ by
  rw [resolvent_neg_eq hφ hz, neg_apply]
  exact H₀.domain.neg_mem (hinv (-z) (by simpa using hz) x hx)

/-- Resolvent-domain invariance is preserved under shifting the reference operator `φ ↦ φ - b`. -/
theorem resolvent_inv_shiftOp {H₀ φ : H →ₗ.[ℂ] H} (hφ : IsSelfAdjoint φ)
    (hinv : ∀ z : ℂ, z.im ≠ 0 → ∀ x ∈ H₀.domain, φ.resolvent z x ∈ H₀.domain) (b : ℝ) :
    ∀ z : ℂ, z.im ≠ 0 → ∀ x ∈ H₀.domain, (shiftOp φ b).resolvent z x ∈ H₀.domain :=
  fun z hz x hx ↦ by
    rw [resolvent_shiftOp_eq hφ b hz]
    exact hinv (z + (b : ℂ)) (by simpa using hz) x hx

omit [CompleteSpace H] in
/-- Form commutator `[H₀, -φ] = -[H₀, φ]` when negating the reference operator. -/
theorem hasBoundedFormCommutator_neg_ref {φ H₀ : H →ₗ.[ℂ] H} {B₁ : H →L[ℂ] H}
    (hHB : LinearPMap.HasBoundedFormCommutator φ H₀ B₁) :
    LinearPMap.HasBoundedFormCommutator (-φ) H₀ (-B₁) := by
  intro u v huA huφ hvA hvφ
  change ⟪H₀ ⟨u, huA⟩, -(φ ⟨v, hvφ⟩)⟫_ℂ - ⟪-(φ ⟨u, huφ⟩), H₀ ⟨v, hvA⟩⟫_ℂ =
    ⟪u, (-B₁) v⟫_ℂ
  simp only [inner_neg_left, inner_neg_right, neg_apply]
  have h := hHB u v huA huφ hvA hvφ
  linear_combination -h

omit [CompleteSpace H] in
private lemma shiftOp_apply_dom (φ : H →ₗ.[ℂ] H) (b : ℝ) (x : (shiftOp φ b).domain) :
    shiftOp φ b x = -(b : ℂ) • (x : H) + φ ⟨(x : H), x.2⟩ := rfl

omit [CompleteSpace H] in
/-- Form commutator `[H₀, φ - b] = [H₀, φ]` for formally symmetric `H₀`. -/
theorem hasBoundedFormCommutator_shiftOp {φ H₀ : H →ₗ.[ℂ] H}
    (hH₀_sym : H₀.IsFormalAdjoint H₀) {B₁ : H →L[ℂ] H}
    (hHB : LinearPMap.HasBoundedFormCommutator φ H₀ B₁) (b : ℝ) :
    LinearPMap.HasBoundedFormCommutator (shiftOp φ b) H₀ B₁ := by
  intro u v huA huφ hvA hvφ
  simp only [shiftOp_apply_dom, inner_add_right, inner_add_left, inner_smul_right, inner_smul_left,
    neg_smul, inner_neg_right, inner_neg_left, Complex.conj_ofReal]
  have hadj : ⟪H₀ ⟨u, huA⟩, v⟫_ℂ = ⟪u, H₀ ⟨v, hvA⟩⟫_ℂ := hH₀_sym ⟨u, huA⟩ ⟨v, hvA⟩
  have h := hHB u v huA huφ hvA hvφ
  linear_combination -(b : ℂ) * hadj + h

omit [CompleteSpace H] in
/-- Iterated commutators scale by `(-1)^k` under negating the reference operator `φ ↦ -φ`. -/
theorem isIteratedCommutatorSeq_neg_ref {φ : H →ₗ.[ℂ] H} {B : ℕ → H →L[ℂ] H} {n : ℕ}
    (hB : LinearPMap.IsIteratedCommutatorSeq φ B n) :
    LinearPMap.IsIteratedCommutatorSeq (-φ) (fun k ↦ (-1 : ℂ) ^ k • B k) n := by
  intro k hk1 hkn u v
  change ⟪(u : H), ((-1 : ℂ) ^ k • B k) (-(φ ⟨v.1, v.2⟩))⟫_ℂ -
      ⟪-(φ ⟨u.1, u.2⟩), ((-1 : ℂ) ^ k • B k) (v : H)⟫_ℂ =
    ⟪(u : H), ((-1 : ℂ) ^ (k + 1) • B (k + 1)) (v : H)⟫_ℂ
  simp only [ContinuousLinearMap.map_neg, inner_neg_right, inner_neg_left, _root_.smul_apply,
    inner_smul_right]
  have h := hB k hk1 hkn ⟨u.1, u.2⟩ ⟨v.1, v.2⟩
  rw [pow_succ']
  linear_combination -((-1 : ℂ) ^ k) * h

omit [CompleteSpace H] in
/-- Iterated commutators are invariant under shifting the reference operator `φ ↦ φ - b`. -/
theorem isIteratedCommutatorSeq_shiftOp {φ : H →ₗ.[ℂ] H} {B : ℕ → H →L[ℂ] H} {n : ℕ}
    (hB : LinearPMap.IsIteratedCommutatorSeq φ B n) (b : ℝ) :
    LinearPMap.IsIteratedCommutatorSeq (shiftOp φ b) B n := by
  intro k hk1 hkn u v
  simp only [shiftOp_apply_dom, map_add, map_smul, map_neg, inner_add_right, inner_smul_right,
    inner_add_left, inner_smul_left, Complex.conj_ofReal]
  have h := hB k hk1 hkn ⟨u.1, u.2⟩ ⟨v.1, v.2⟩
  linear_combination h

omit [CompleteSpace H] in
/-- Boundedness and sign of `[V, -φ] = -[V, φ]` under negating the reference operator. -/
theorem hasBoundedCommutatorCLM_neg_ref {φ : H →ₗ.[ℂ] H} {V BV : H →L[ℂ] H}
    (hBV : LinearPMap.HasBoundedCommutatorCLM φ V BV) :
    LinearPMap.HasBoundedCommutatorCLM (-φ) V (-BV) := by
  intro u v
  change ⟪(u : H), V (-(φ ⟨v.1, v.2⟩))⟫_ℂ - ⟪-(φ ⟨u.1, u.2⟩), V (v : H)⟫_ℂ =
    ⟪(u : H), (-BV) (v : H)⟫_ℂ
  simp only [ContinuousLinearMap.map_neg, inner_neg_right, inner_neg_left, neg_apply]
  have h := hBV ⟨u.1, u.2⟩ ⟨v.1, v.2⟩
  linear_combination -h

omit [CompleteSpace H] in
/-- Boundedness of `[V, φ - b] = [V, φ]` under shifting the reference operator. -/
theorem hasBoundedCommutatorCLM_shiftOp {φ : H →ₗ.[ℂ] H} {V BV : H →L[ℂ] H}
    (hBV : LinearPMap.HasBoundedCommutatorCLM φ V BV) (b : ℝ) :
    LinearPMap.HasBoundedCommutatorCLM (shiftOp φ b) V BV := by
  intro u v
  simp only [shiftOp_apply_dom, map_add, map_smul, map_neg, inner_add_right, inner_smul_right,
    inner_add_left, inner_smul_left, Complex.conj_ofReal]
  have h := hBV ⟨u.1, u.2⟩ ⟨v.1, v.2⟩
  linear_combination h

end MainHelpers

/-! ### 2. Main Spectral Localization Theorems and Remarks 2.1–2.3 -/

section MainSpectralLocalization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Theorem 2.1 (`thmMain`, Eq. `(eLCgen)`):** for a self-adjoint Hamiltonian `H₀`, self-adjoint
reference operator `φ` preserving `H₀.domain` under its nonreal resolvents, strongly continuous
locally norm-bounded self-adjoint potential `V(t)` obeying `(C1)` (`∫ ‖[φ, V(t)]‖ ≤ C_V`), and
iterated bounded commutators obeying `(C2)` up to order `n + 1` (`‖ad^p_φ(H₀)‖ ≤ κ_p` with
`‖B 1‖ ≤ κ`), for every speed `c > κ` there exists `C > 0` such that for all `t ≠ 0`,
`α_t(P_{c|t|}) ≤ P_0 + C |t|⁻¹ (P_0 + C_V) + C |t|⁻ⁿ`. -/
theorem thmMain {H₀ φ : H →ₗ.[ℂ] H} (hH₀ : IsSelfAdjoint H₀) (hφ : IsSelfAdjoint φ)
    (hinv : ∀ z : ℂ, z.im ≠ 0 → ∀ x ∈ H₀.domain, φ.resolvent z x ∈ H₀.domain)
    {V BV : ℝ → H →L[ℂ] H} (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M)
    (hV_sa : ∀ τ, _root_.IsSelfAdjoint (V τ))
    (hBV : ∀ τ, LinearPMap.HasBoundedCommutatorCLM φ (V τ) (BV τ))
    {G : ℝ → ℝ} (hBV_norm : ∀ r, ‖BV r‖ ≤ G r) (hG_int : Integrable G volume)
    {C_V : ℝ} (hCV : 0 ≤ C_V) (hG_le : ∫ r : ℝ, G r ≤ C_V)
    {B : ℕ → H →L[ℂ] H} {n : ℕ} (hn1 : 1 ≤ n)
    (hHB : LinearPMap.HasBoundedFormCommutator φ H₀ (B 1))
    (hB : LinearPMap.IsIteratedCommutatorSeq φ B n)
    {κ c : ℝ} (hκ : ‖B 1‖ ≤ κ) (hc : κ < c) :
    ∃ C > 0, ∀ t : ℝ, t ≠ 0 →
      LinearPMap.heisenbergEvol
          (LinearPMap.interactionTimeDepPropagator H₀ hH₀ V hVs hVb) t 0
          (spectralUpperProj φ hφ (c * |t|)) ≤
        spectralUpperProj φ hφ 0 +
          ((C * |t|⁻¹ : ℝ) : ℂ) •
            (spectralUpperProj φ hφ 0 + (C_V : ℂ) • (1 : H →L[ℂ] H)) +
          ((C * (|t|⁻¹) ^ n : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
  have hG_nn : ∀ r, 0 ≤ G r := fun r ↦ (norm_nonneg (BV r)).trans (hBV_norm r)
  have hme := thmME_interaction H₀ hH₀ hVs hVb hV_sa hn1 hCV hG_nn hG_int hG_le
    (fun c' _ ↦ isDifferentialRME_of_commutators hH₀ hφ hinv hVs hVb hV_sa hBV hBV_norm
      hn1 hHB hB hκ)
    (fun c' _ ↦ isDifferentialRME_neg_of_commutators hH₀ hφ hinv hVs hVb hV_sa hBV hBV_norm
      hn1 hHB hB hκ)
  exact thmAP hCV hme hc

/-- Free specialization of `thmMain` (`V ≡ 0`, `C_V = 0`) for the Stone unitary group
`t ↦ freePropagator H₀ hH₀ t`. -/
theorem thmMain_free {H₀ φ : H →ₗ.[ℂ] H} (hH₀ : IsSelfAdjoint H₀) (hφ : IsSelfAdjoint φ)
    (hinv : ∀ z : ℂ, z.im ≠ 0 → ∀ x ∈ H₀.domain, φ.resolvent z x ∈ H₀.domain)
    {B : ℕ → H →L[ℂ] H} {n : ℕ} (hn1 : 1 ≤ n)
    (hHB : LinearPMap.HasBoundedFormCommutator φ H₀ (B 1))
    (hB : LinearPMap.IsIteratedCommutatorSeq φ B n)
    {κ c : ℝ} (hκ : ‖B 1‖ ≤ κ) (hc : κ < c) :
    ∃ C > 0, ∀ t : ℝ, t ≠ 0 →
      LinearPMap.heisenbergEvol
          (fun τ σ ↦ LinearPMap.freePropagator H₀ hH₀ (τ - σ)) t 0
          (spectralUpperProj φ hφ (c * |t|)) ≤
        spectralUpperProj φ hφ 0 +
          ((C * |t|⁻¹ : ℝ) : ℂ) • spectralUpperProj φ hφ 0 +
          ((C * (|t|⁻¹) ^ n : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
  let hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ ((0 : ℝ → H →L[ℂ] H) τ) z) :=
    fun _ ↦ continuous_const
  let hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖(0 : ℝ → H →L[ℂ] H) τ‖ ≤ M :=
    fun _ _ ↦ ⟨0, fun _ _ ↦ by simp⟩
  have hBV0 : ∀ τ, LinearPMap.HasBoundedCommutatorCLM φ ((0 : ℝ → H →L[ℂ] H) τ) 0 :=
    fun _ u v ↦ by simp
  obtain ⟨C, hC, hbd⟩ := thmMain hH₀ hφ hinv (V := 0) (BV := 0) hVs hVb
    (fun _ ↦ _root_.IsSelfAdjoint.zero _) hBV0 (G := fun _ ↦ (0 : ℝ)) (fun _ ↦ by simp)
    (integrable_zero _ _ _) le_rfl (by simp) hn1 hHB hB hκ hc
  refine ⟨C, hC, fun t ht ↦ ?_⟩
  have heq : LinearPMap.heisenbergEvol
        (fun τ σ ↦ LinearPMap.freePropagator H₀ hH₀ (τ - σ)) t 0
        (spectralUpperProj φ hφ (c * |t|)) =
      LinearPMap.heisenbergEvol
        (LinearPMap.interactionTimeDepPropagator H₀ hH₀ (0 : ℝ → H →L[ℂ] H) hVs hVb) t 0
        (spectralUpperProj φ hφ (c * |t|)) := by
    simp only [LinearPMap.heisenbergEvol_def, LinearPMap.interactionTimeDepPropagator_zero]
  rw [heq]
  simpa using hbd t ht

/-- **Remark 2.2 (Commuting autonomous part):** when `[H₀, φ] = 0` on `H₀.domain ∩ φ.domain`,
we have `κ = 0` and `(eLCgen)` holds for every positive speed `c > 0` and every order `n ≥ 1`. -/
theorem thmMain_commuting {H₀ φ : H →ₗ.[ℂ] H} (hH₀ : IsSelfAdjoint H₀) (hφ : IsSelfAdjoint φ)
    (hinv : ∀ z : ℂ, z.im ≠ 0 → ∀ x ∈ H₀.domain, φ.resolvent z x ∈ H₀.domain)
    {V BV : ℝ → H →L[ℂ] H} (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M)
    (hV_sa : ∀ τ, _root_.IsSelfAdjoint (V τ))
    (hBV : ∀ τ, LinearPMap.HasBoundedCommutatorCLM φ (V τ) (BV τ))
    {G : ℝ → ℝ} (hBV_norm : ∀ r, ‖BV r‖ ≤ G r) (hG_int : Integrable G volume)
    {C_V : ℝ} (hCV : 0 ≤ C_V) (hG_le : ∫ r : ℝ, G r ≤ C_V)
    {n : ℕ} (hn1 : 1 ≤ n)
    (hHB : LinearPMap.HasBoundedFormCommutator φ H₀ 0)
    {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∀ t : ℝ, t ≠ 0 →
      LinearPMap.heisenbergEvol
          (LinearPMap.interactionTimeDepPropagator H₀ hH₀ V hVs hVb) t 0
          (spectralUpperProj φ hφ (c * |t|)) ≤
        spectralUpperProj φ hφ 0 +
          ((C * |t|⁻¹ : ℝ) : ℂ) •
            (spectralUpperProj φ hφ 0 + (C_V : ℂ) • (1 : H →L[ℂ] H)) +
          ((C * (|t|⁻¹) ^ n : ℝ) : ℂ) • (1 : H →L[ℂ] H) :=
  thmMain hH₀ hφ hinv hVs hVb hV_sa hBV hBV_norm hG_int hCV hG_le hn1 hHB
    (fun _ _ _ u v ↦ by simp) (B := 0) (κ := 0) (by simp) hc

/-- **Remark 2.3 (Negative half-line spectral localization, Eq. `(eLCgen-)`):** replacing `φ` by
`-φ` yields `α_t(P_{-c|t|}^-) ≤ P_0^- + C |t|⁻¹ (P_0^- + C_V) + C |t|⁻ⁿ`. (Line 589 of
`MVENonLoc7.tex` prints `P_0` inside `C(P_0 + C_V)|t|⁻¹` in `(eLCgen-)` rather than the reflected
projection `P_0^-`.) -/
theorem thmMain_neg {H₀ φ : H →ₗ.[ℂ] H} (hH₀ : IsSelfAdjoint H₀) (hφ : IsSelfAdjoint φ)
    (hinv : ∀ z : ℂ, z.im ≠ 0 → ∀ x ∈ H₀.domain, φ.resolvent z x ∈ H₀.domain)
    {V BV : ℝ → H →L[ℂ] H} (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M)
    (hV_sa : ∀ τ, _root_.IsSelfAdjoint (V τ))
    (hBV : ∀ τ, LinearPMap.HasBoundedCommutatorCLM φ (V τ) (BV τ))
    {G : ℝ → ℝ} (hBV_norm : ∀ r, ‖BV r‖ ≤ G r) (hG_int : Integrable G volume)
    {C_V : ℝ} (hCV : 0 ≤ C_V) (hG_le : ∫ r : ℝ, G r ≤ C_V)
    {B : ℕ → H →L[ℂ] H} {n : ℕ} (hn1 : 1 ≤ n)
    (hHB : LinearPMap.HasBoundedFormCommutator φ H₀ (B 1))
    (hB : LinearPMap.IsIteratedCommutatorSeq φ B n)
    {κ c : ℝ} (hκ : ‖B 1‖ ≤ κ) (hc : κ < c) :
    ∃ C > 0, ∀ t : ℝ, t ≠ 0 →
      LinearPMap.heisenbergEvol
          (LinearPMap.interactionTimeDepPropagator H₀ hH₀ V hVs hVb) t 0
          (spectralLowerProj φ hφ (-(c * |t|))) ≤
        spectralLowerProj φ hφ 0 +
          ((C * |t|⁻¹ : ℝ) : ℂ) •
            (spectralLowerProj φ hφ 0 + (C_V : ℂ) • (1 : H →L[ℂ] H)) +
          ((C * (|t|⁻¹) ^ n : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
  have hHB' : LinearPMap.HasBoundedFormCommutator (-φ) H₀ ((-1 : ℂ) ^ 1 • B 1) := by
    simpa using hasBoundedFormCommutator_neg_ref hHB
  obtain ⟨C, hC, hbd⟩ := thmMain hH₀ (isSelfAdjoint_neg hφ) (resolvent_inv_neg_ref hφ hinv)
    hVs hVb hV_sa (fun τ ↦ hasBoundedCommutatorCLM_neg_ref (hBV τ))
    (fun r ↦ by simpa using hBV_norm r) hG_int hCV hG_le hn1 hHB'
    (isIteratedCommutatorSeq_neg_ref hB) (by simpa [norm_smul] using hκ) hc
  refine ⟨C, hC, fun t ht ↦ ?_⟩
  have h := hbd t ht
  have ht_eq : c * |t| = -(-(c * |t|)) := (neg_neg _).symm
  rw [ht_eq, ← spectralLowerProj_eq_neg_spectralUpperProj φ hφ (-(c * |t|))] at h
  have h0 : spectralUpperProj (-φ) (isSelfAdjoint_neg hφ) 0 = spectralLowerProj φ hφ 0 := by
    simpa using (spectralLowerProj_eq_neg_spectralUpperProj φ hφ 0).symm
  rwa [h0] at h

/-- **Remark 2.3 (Shifted reference operator, Eq. `(eLCgenb)`):** shifting `φ ↦ φ - b` yields
`α_t(P_{b + c|t|}) ≤ P_b + C |t|⁻¹ (P_b + C_V) + C |t|⁻ⁿ` for every `b : ℝ`. -/
theorem thmMain_shift {H₀ φ : H →ₗ.[ℂ] H} (hH₀ : IsSelfAdjoint H₀) (hφ : IsSelfAdjoint φ)
    (hinv : ∀ z : ℂ, z.im ≠ 0 → ∀ x ∈ H₀.domain, φ.resolvent z x ∈ H₀.domain)
    {V BV : ℝ → H →L[ℂ] H} (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M)
    (hV_sa : ∀ τ, _root_.IsSelfAdjoint (V τ))
    (hBV : ∀ τ, LinearPMap.HasBoundedCommutatorCLM φ (V τ) (BV τ))
    {G : ℝ → ℝ} (hBV_norm : ∀ r, ‖BV r‖ ≤ G r) (hG_int : Integrable G volume)
    {C_V : ℝ} (hCV : 0 ≤ C_V) (hG_le : ∫ r : ℝ, G r ≤ C_V)
    {B : ℕ → H →L[ℂ] H} {n : ℕ} (hn1 : 1 ≤ n)
    (hHB : LinearPMap.HasBoundedFormCommutator φ H₀ (B 1))
    (hB : LinearPMap.IsIteratedCommutatorSeq φ B n)
    {κ c : ℝ} (hκ : ‖B 1‖ ≤ κ) (hc : κ < c) (b : ℝ) :
    ∃ C > 0, ∀ t : ℝ, t ≠ 0 →
      LinearPMap.heisenbergEvol
          (LinearPMap.interactionTimeDepPropagator H₀ hH₀ V hVs hVb) t 0
          (spectralUpperProj φ hφ (b + c * |t|)) ≤
        spectralUpperProj φ hφ b +
          ((C * |t|⁻¹ : ℝ) : ℂ) •
            (spectralUpperProj φ hφ b + (C_V : ℂ) • (1 : H →L[ℂ] H)) +
          ((C * (|t|⁻¹) ^ n : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
  obtain ⟨C, hC, hbd⟩ := thmMain hH₀ (isSelfAdjoint_shiftOp hφ b)
    (resolvent_inv_shiftOp hφ hinv b) hVs hVb hV_sa
    (fun τ ↦ hasBoundedCommutatorCLM_shiftOp (hBV τ) b) hBV_norm hG_int hCV hG_le hn1
    (hasBoundedFormCommutator_shiftOp hH₀.isFormalAdjoint hHB b)
    (isIteratedCommutatorSeq_shiftOp hB b) hκ hc
  refine ⟨C, hC, fun t ht ↦ ?_⟩
  have h := hbd t ht
  rw [spectralUpperProj_shiftOp, spectralUpperProj_shiftOp, add_zero] at h
  exact h

/-- **Schrödinger-picture localization (half-order, Remark 2.1):** under `(C2)` up to order
`n + 1` and commuting potential `[V(t), φ] = 0` (`C_V = 0`), every solution
`ψ_t = U(t, 0) ψ_0` satisfies `‖P_{c|t|} ψ_t‖ ≤ C (‖P_0 ψ_0‖ + |t|^{-n/2} ‖ψ_0‖)` for all
`t ≠ 0`. -/
theorem locEst_half_order {H₀ φ : H →ₗ.[ℂ] H} (hH₀ : IsSelfAdjoint H₀) (hφ : IsSelfAdjoint φ)
    (hinv : ∀ z : ℂ, z.im ≠ 0 → ∀ x ∈ H₀.domain, φ.resolvent z x ∈ H₀.domain)
    {V : ℝ → H →L[ℂ] H} (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M)
    (hV_sa : ∀ τ, _root_.IsSelfAdjoint (V τ))
    (hBV : ∀ τ, LinearPMap.HasBoundedCommutatorCLM φ (V τ) 0)
    {B : ℕ → H →L[ℂ] H} {n : ℕ} (hn1 : 1 ≤ n)
    (hHB : LinearPMap.HasBoundedFormCommutator φ H₀ (B 1))
    (hB : LinearPMap.IsIteratedCommutatorSeq φ B n)
    {κ c : ℝ} (hκ : ‖B 1‖ ≤ κ) (hc : κ < c) :
    ∃ C > 0, ∀ t : ℝ, t ≠ 0 → ∀ ψ₀ : H,
      ‖spectralUpperProj φ hφ (c * |t|)
          (LinearPMap.interactionTimeDepPropagator H₀ hH₀ V hVs hVb t 0 ψ₀)‖ ≤
        C * (‖spectralUpperProj φ hφ 0 ψ₀‖ + (|t|⁻¹ : ℝ) ^ ((n : ℝ) / 2) * ‖ψ₀‖) := by
  obtain ⟨C₁, hC₁, hbd⟩ := thmMain hH₀ hφ hinv (BV := 0) hVs hVb hV_sa hBV
    (G := fun _ ↦ (0 : ℝ)) (fun _ ↦ by simp) (integrable_zero _ _ _) le_rfl (by simp)
    hn1 hHB hB hκ hc
  set C : ℝ := max (Real.sqrt (1 + C₁)) (max (Real.sqrt C₁) 1)
  have hC_ge1 : 1 ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨C, lt_of_lt_of_le zero_lt_one hC_ge1, fun t ht ψ₀ ↦ ?_⟩
  set U := LinearPMap.interactionTimeDepPropagator H₀ hH₀ V hVs hVb
  have ht_pos : 0 < |t| := abs_pos.mpr ht
  rcases le_or_gt 1 |t| with ht1 | ht1
  · have hre := re_inner_le_of_le (hbd t ht) ψ₀
    simp only [Complex.ofReal_zero, zero_smul, add_zero, add_apply, inner_add_right,
      Complex.add_re, smul_apply, inner_smul_right, one_apply_eq_self, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, LinearPMap.heisenbergEvol_apply,
      ContinuousLinearMap.adjoint_inner_right] at hre
    rw [← norm_sq_spectralUpperProj_apply φ hφ 0 ψ₀,
      ← norm_sq_spectralUpperProj_apply φ hφ (c * |t|) (U t 0 ψ₀),
      ← RCLike.re_to_complex, inner_self_eq_norm_sq] at hre
    have hinv_le1 : |t|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht1
    have hsq_le : ‖spectralUpperProj φ hφ (c * |t|) (U t 0 ψ₀)‖ ^ 2 ≤
        (Real.sqrt (1 + C₁) * ‖spectralUpperProj φ hφ 0 ψ₀‖ +
          Real.sqrt C₁ * (|t|⁻¹) ^ ((n : ℝ) / 2) * ‖ψ₀‖) ^ 2 := by
      have h1 : (1 + C₁ * |t|⁻¹) * ‖spectralUpperProj φ hφ 0 ψ₀‖ ^ 2 ≤
          (1 + C₁) * ‖spectralUpperProj φ hφ 0 ψ₀‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith [mul_le_of_le_one_right hC₁.le hinv_le1])
          (sq_nonneg _)
      have hrpow_sq : ((|t|⁻¹ : ℝ) ^ ((n : ℝ) / 2)) ^ 2 = (|t|⁻¹) ^ n := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr ht_pos.le),
          show ((n : ℝ) / 2) * ((2 : ℕ) : ℝ) = (n : ℝ) by push_cast; ring,
          Real.rpow_natCast]
      have h2 : C₁ * (|t|⁻¹) ^ n * ‖ψ₀‖ ^ 2 =
          (Real.sqrt C₁ * (|t|⁻¹) ^ ((n : ℝ) / 2) * ‖ψ₀‖) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hC₁.le, hrpow_sq]
      have h1sq : (1 + C₁) * ‖spectralUpperProj φ hφ 0 ψ₀‖ ^ 2 =
          (Real.sqrt (1 + C₁) * ‖spectralUpperProj φ hφ 0 ψ₀‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by linarith)]
      have hcross : 0 ≤ 2 * (Real.sqrt (1 + C₁) * ‖spectralUpperProj φ hφ 0 ψ₀‖) *
          (Real.sqrt C₁ * (|t|⁻¹) ^ ((n : ℝ) / 2) * ‖ψ₀‖) := by positivity
      linarith [show (Real.sqrt (1 + C₁) * ‖spectralUpperProj φ hφ 0 ψ₀‖ +
          Real.sqrt C₁ * (|t|⁻¹) ^ ((n : ℝ) / 2) * ‖ψ₀‖) ^ 2 =
          (Real.sqrt (1 + C₁) * ‖spectralUpperProj φ hφ 0 ψ₀‖) ^ 2 +
            (Real.sqrt C₁ * (|t|⁻¹) ^ ((n : ℝ) / 2) * ‖ψ₀‖) ^ 2 +
            2 * (Real.sqrt (1 + C₁) * ‖spectralUpperProj φ hφ 0 ψ₀‖) *
              (Real.sqrt C₁ * (|t|⁻¹) ^ ((n : ℝ) / 2) * ‖ψ₀‖) by ring]
    have hnorm := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_le
    have hC1 : Real.sqrt (1 + C₁) ≤ C := le_max_left _ _
    have hC2 : Real.sqrt C₁ ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
    calc ‖spectralUpperProj φ hφ (c * |t|) (U t 0 ψ₀)‖
        ≤ Real.sqrt (1 + C₁) * ‖spectralUpperProj φ hφ 0 ψ₀‖ +
            Real.sqrt C₁ * ((|t|⁻¹) ^ ((n : ℝ) / 2) * ‖ψ₀‖) := by
          rw [← mul_assoc (Real.sqrt C₁)]; exact hnorm
      _ ≤ C * ‖spectralUpperProj φ hφ 0 ψ₀‖ +
            C * ((|t|⁻¹) ^ ((n : ℝ) / 2) * ‖ψ₀‖) := by
          gcongr
      _ = C * (‖spectralUpperProj φ hφ 0 ψ₀‖ + (|t|⁻¹) ^ ((n : ℝ) / 2) * ‖ψ₀‖) := by ring
  · have hinv_ge1 : 1 ≤ |t|⁻¹ := (one_le_inv₀ ht_pos).mpr ht1.le
    have hrpow_ge1 : 1 ≤ (|t|⁻¹ : ℝ) ^ ((n : ℝ) / 2) :=
      Real.one_le_rpow hinv_ge1 (by positivity)
    calc ‖spectralUpperProj φ hφ (c * |t|) (U t 0 ψ₀)‖
        ≤ ‖spectralUpperProj φ hφ (c * |t|)‖ * ‖U t 0 ψ₀‖ :=
          (spectralUpperProj φ hφ (c * |t|)).le_opNorm _
      _ ≤ 1 * ‖U t 0 ψ₀‖ :=
          mul_le_mul_of_nonneg_right (norm_spectralUpperProj_le_one φ hφ (c * |t|)) (norm_nonneg _)
      _ = ‖ψ₀‖ := by
          rw [one_mul, LinearPMap.norm_interactionTimeDepPropagator_apply H₀ hH₀ hVs hVb hV_sa]
      _ ≤ (|t|⁻¹ : ℝ) ^ ((n : ℝ) / 2) * ‖ψ₀‖ :=
          le_mul_of_one_le_left (norm_nonneg _) hrpow_ge1
      _ ≤ C * (‖spectralUpperProj φ hφ 0 ψ₀‖ + (|t|⁻¹ : ℝ) ^ ((n : ℝ) / 2) * ‖ψ₀‖) := by
          nlinarith [norm_nonneg (spectralUpperProj φ hφ 0 ψ₀),
            mul_nonneg (Real.rpow_nonneg (inv_nonneg.mpr ht_pos.le) ((n : ℝ) / 2))
              (norm_nonneg ψ₀)]

/-- **Equation `(locEst)`:** under `(C2)` up to order `2n + 1` and commuting potential
`[V(t), φ] = 0`, `‖P_{c|t|} ψ_t‖ ≤ C (‖P_0 ψ_0‖ + |t|⁻ⁿ ‖ψ_0‖)` for all `t ≠ 0`. -/
theorem locEst_of_double_order {H₀ φ : H →ₗ.[ℂ] H} (hH₀ : IsSelfAdjoint H₀) (hφ : IsSelfAdjoint φ)
    (hinv : ∀ z : ℂ, z.im ≠ 0 → ∀ x ∈ H₀.domain, φ.resolvent z x ∈ H₀.domain)
    {V : ℝ → H →L[ℂ] H} (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M)
    (hV_sa : ∀ τ, _root_.IsSelfAdjoint (V τ))
    (hBV : ∀ τ, LinearPMap.HasBoundedCommutatorCLM φ (V τ) 0)
    {B : ℕ → H →L[ℂ] H} {n : ℕ} (hn1 : 1 ≤ n)
    (hHB : LinearPMap.HasBoundedFormCommutator φ H₀ (B 1))
    (hB : LinearPMap.IsIteratedCommutatorSeq φ B (2 * n))
    {κ c : ℝ} (hκ : ‖B 1‖ ≤ κ) (hc : κ < c) :
    ∃ C > 0, ∀ t : ℝ, t ≠ 0 → ∀ ψ₀ : H,
      ‖spectralUpperProj φ hφ (c * |t|)
          (LinearPMap.interactionTimeDepPropagator H₀ hH₀ V hVs hVb t 0 ψ₀)‖ ≤
        C * (‖spectralUpperProj φ hφ 0 ψ₀‖ + (|t|⁻¹) ^ n * ‖ψ₀‖) := by
  obtain ⟨C, hC, hbd⟩ := locEst_half_order hH₀ hφ hinv hVs hVb hV_sa hBV
    (by omega : 1 ≤ 2 * n) hHB hB hκ hc
  refine ⟨C, hC, fun t ht ψ₀ ↦ (hbd t ht ψ₀).trans_eq ?_⟩
  have hexp : ((2 * n : ℕ) : ℝ) / 2 = (n : ℝ) := by push_cast; ring
  rw [hexp, Real.rpow_natCast]

end MainSpectralLocalization

/-! ### 3. Abstract Second-Quantized Many-Body Monotonicity Estimate -/

section ManyBody

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- **Section 2.4, Eq. `(MEMB)`:** abstract many-body ASTLO monotonicity estimate derived from
`thmME_interaction` and `(C1)`–`(C2)` for any `ℝ`-linear, positivity-preserving second quantization
map `dΓ : (H →L[ℂ] H) →ₗ[ℝ] (F →L[ℂ] F)` intertwining the one-body and many-body Heisenberg
evolutions. -/
theorem manyBodyMonoEst_of_commutators {H₀ φ : H →ₗ.[ℂ] H} (hH₀ : IsSelfAdjoint H₀)
    (hφ : IsSelfAdjoint φ)
    (hinv : ∀ z : ℂ, z.im ≠ 0 → ∀ x ∈ H₀.domain, φ.resolvent z x ∈ H₀.domain)
    {V BV : ℝ → H →L[ℂ] H} (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M)
    (hV_sa : ∀ τ, _root_.IsSelfAdjoint (V τ))
    (hBV : ∀ τ, LinearPMap.HasBoundedCommutatorCLM φ (V τ) (BV τ))
    {G : ℝ → ℝ} (hBV_norm : ∀ r, ‖BV r‖ ≤ G r) (hG_int : Integrable G volume)
    {C_V : ℝ} (hCV : 0 ≤ C_V) (hG_le : ∫ r : ℝ, G r ≤ C_V)
    {B : ℕ → H →L[ℂ] H} {n : ℕ} (hn1 : 1 ≤ n)
    (hHB : LinearPMap.HasBoundedFormCommutator φ H₀ (B 1))
    (hB : LinearPMap.IsIteratedCommutatorSeq φ B n)
    {κ : ℝ} (hκ : ‖B 1‖ ≤ κ)
    (dΓ : (H →L[ℂ] H) →ₗ[ℝ] (F →L[ℂ] F))
    (hdΓ_mono : ∀ {A₁ A₂ : H →L[ℂ] H}, A₁ ≤ A₂ → dΓ A₁ ≤ dΓ A₂)
    (αHat : ℝ → (F →L[ℂ] F) → (F →L[ℂ] F))
    (hdΓ_evol : ∀ (t : ℝ) (A : H →L[ℂ] H),
      dΓ (LinearPMap.heisenbergEvol
        (LinearPMap.interactionTimeDepPropagator H₀ hH₀ V hVs hVb) t 0 A) = αHat t (dΓ A))
    {c : ℝ} (hc : κ < c) {χ : ℝ → ℝ} (hχ : IsAstloCutoff (c - κ) χ) :
    ∃ C > 0, ∃ (ξ : ℝ → ℝ) (hξ : IsAstloCutoff (c - κ) ξ), ∀ s > 0, ∀ t : ℝ,
      αHat t (dΓ (astlo φ hφ c s t χ hχ.measurable hχ.exists_abs_le)) ≤
        dΓ (scaledOp φ hφ s 0 χ hχ.measurable hχ.exists_abs_le) +
          ((C * s⁻¹ : ℝ) : ℂ) •
            (dΓ (scaledOp φ hφ s 0 ξ hξ.measurable hξ.exists_abs_le) +
              ((|t| * (s⁻¹) ^ n + C_V : ℝ) : ℂ) • dΓ (1 : H →L[ℂ] H)) := by
  have hG_nn : ∀ r, 0 ≤ G r := fun r ↦ (norm_nonneg (BV r)).trans (hBV_norm r)
  have hme := thmME_interaction H₀ hH₀ hVs hVb hV_sa hn1 hCV hG_nn hG_int hG_le
    (fun c' _ ↦ isDifferentialRME_of_commutators hH₀ hφ hinv hVs hVb hV_sa hBV hBV_norm
      hn1 hHB hB hκ)
    (fun c' _ ↦ isDifferentialRME_neg_of_commutators hH₀ hφ hinv hVs hVb hV_sa hBV hBV_norm
      hn1 hHB hB hκ)
  exact manyBodyMonoEst hme dΓ hdΓ_mono αHat hdΓ_evol hc hχ

end ManyBody

end Papers.arxiv_2409_10873

end
