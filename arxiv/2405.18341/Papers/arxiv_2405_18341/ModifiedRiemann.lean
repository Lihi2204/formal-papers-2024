module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Cruz-Uribe, Jacob Glidewell, "The
   Ross-Darboux-Stieltjes Integral", arXiv:2405.18341, https://arxiv.org/abs/2405.18341.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: David Cruz-Uribe, OFS and Jacob Glidewell,
"The Ross-Darboux-Stieltjes Integral", arXiv:2405.18341 (v1), https://arxiv.org/abs/2405.18341.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2405_18341/README.md.
-/

public import Papers.arxiv_2405_18341.StepAndRDS

import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Modified Riemann-Stieltjes and Ross-Pollard-Stieltjes Integrals

This module formalizes the mesh-based modified Riemann-Stieltjes (`mRS`) integral, the separating
counterexample `H_1 ∈ RDS_{H_1}[-1, 1] \ mRS_{H_1}[-1, 1]`, and the refinement-based
Ross-Pollard-Stieltjes (`RPS`) integral, following Section 9 of David Cruz-Uribe, OFS and Jacob
Glidewell, *The Ross-Darboux-Stieltjes Integral* (`arXiv:2405.18341v1`), proved under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2405_18341.HasMRSIntegral`, `Papers.arxiv_2405_18341.MRSIntegrableOn`,
  `Papers.arxiv_2405_18341.mrsIntegral`,
  `Papers.arxiv_2405_18341.not_mrsIntegrableOn_heavisideFun_one`,
  `Papers.arxiv_2405_18341.rdsIntegrableOn_and_not_mrsIntegrableOn_heavisideFun_one`: modified
  Riemann-Stieltjes integral and `H_1` separation example.
* `Papers.arxiv_2405_18341.HasRPSIntegral`, `Papers.arxiv_2405_18341.RPSIntegrableOn`,
  `Papers.arxiv_2405_18341.rpsIntegral`: Ross-Pollard-Stieltjes integral.

## Source correspondence

* Section 9, Definition 9.7: `HasMRSIntegral`, `MRSIntegrableOn`,
  `mrsIntegral`.
* Section 9, Example 9.8: `not_mrsIntegrableOn_heavisideFun_one`,
  `rdsIntegrableOn_and_not_mrsIntegrableOn_heavisideFun_one`.
* Section 9, Definition 9.10: `HasRPSIntegral`, `RPSIntegrableOn`,
  `rpsIntegral`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2405_18341

open Filter Set
open scoped Topology

/-! ### Private partition and boundedness helpers -/

private lemma exists_uniform_mesh_lt {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ) :
    ∃ P : IntervalPartition a b, P.mesh < δ := by
  obtain ⟨N, hN_gt⟩ := exists_nat_gt ((b - a) / δ)
  have hN : 0 < N := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, Nat.cast_zero] at hN_gt; exact (div_pos (sub_pos.mpr hab) hδ).not_gt hN_gt
  refine ⟨IntervalPartition.uniform hab N hN, ?_⟩; rw [IntervalPartition.mesh_uniform]
  exact (div_lt_iff₀ (Nat.cast_pos.mpr hN)).mpr (((div_lt_iff₀ hδ).mp hN_gt).trans_eq (mul_comm ..))

private lemma boundedVariationOn_of_monotoneOn_Icc {a b : ℝ} {α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) : BoundedVariationOn α (Set.Icc a b) := by
  rcases le_or_gt a b with hab | hba
  · refine hα.boundedVariationOn (C := max |α a| |α b|) fun x hx ↦ abs_le.mpr
      ⟨((neg_le_neg (le_max_left |α a| |α b|)).trans (neg_abs_le (α a))).trans
          (hα (Set.left_mem_Icc.mpr hab) hx hx.1),
        (hα hx (Set.right_mem_Icc.mpr hab) hx.2).trans ((le_abs_self _).trans (le_max_right _ _))⟩
  · exact BoundedVariationOn.of_subsingleton (Set.subsingleton_Icc_of_ge hba.le)

private lemma exists_pos_abs_bound {a b : ℝ} {f : ℝ → ℝ}
    (hf : Bornology.IsBounded (f '' Set.Icc a b)) : ∃ M > 0, ∀ x ∈ Set.Icc a b, |f x| ≤ M := by
  obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hf
  exact ⟨max C 1, by positivity, fun x hx ↦ by
    simpa [Real.dist_eq] using (Metric.mem_closedBall.mp (hC ⟨x, hx, rfl⟩)).trans (le_max_left C 1)⟩

private lemma eq_of_abs_sub_lt_half {A₁ A₂ S : ℝ}
    (h₁ : |S - A₁| < |A₁ - A₂| / 2) (h₂ : |S - A₂| < |A₁ - A₂| / 2) : False := by
  have htri : |A₁ - A₂| ≤ |S - A₁| + |S - A₂| := by
    calc |A₁ - A₂| = |(A₁ - S) + (S - A₂)| := by ring_nf
      _ ≤ |A₁ - S| + |S - A₂| := abs_add_le _ _
      _ = |S - A₁| + |S - A₂| := by rw [abs_sub_comm]
  linarith

/-! ### Modified Riemann-Stieltjes integral -/

section ModifiedRiemannStieltjes

variable {a b : ℝ}

/-- `f` has modified Riemann-Stieltjes integral `A` with respect to `α` on `[a, b]`. -/
def HasMRSIntegral (f α : ℝ → ℝ) (a b A : ℝ) : Prop :=
  a < b ∧ Bornology.IsBounded (f '' Set.Icc a b) ∧ BoundedVariationOn α (Set.Icc a b) ∧
    ∀ ε > 0, ∃ δ > 0, ∀ P : IntervalPartition a b, P.mesh < δ →
      ∀ r ∈ riemannStepSet P f, |rdsStepIntegral a b r α - A| < ε

theorem hasMRSIntegral_def (f α : ℝ → ℝ) (a b A : ℝ) :
    HasMRSIntegral f α a b A =
      (a < b ∧ Bornology.IsBounded (f '' Set.Icc a b) ∧ BoundedVariationOn α (Set.Icc a b) ∧
        ∀ ε > 0, ∃ δ > 0, ∀ P : IntervalPartition a b, P.mesh < δ →
          ∀ r ∈ riemannStepSet P f, |rdsStepIntegral a b r α - A| < ε) := rfl

/-- Uniqueness of the modified Riemann-Stieltjes integral value. -/
theorem HasMRSIntegral.unique {f α : ℝ → ℝ} {A₁ A₂ : ℝ}
    (h₁ : HasMRSIntegral f α a b A₁) (h₂ : HasMRSIntegral f α a b A₂) : A₁ = A₂ := by
  by_contra hne
  have hε : 0 < |A₁ - A₂| / 2 := half_pos (abs_sub_pos.mpr hne)
  obtain ⟨δ₁, hδ₁, H₁⟩ := h₁.2.2.2 _ hε; obtain ⟨δ₂, hδ₂, H₂⟩ := h₂.2.2.2 _ hε
  obtain ⟨P, hP⟩ := exists_uniform_mesh_lt h₁.1 (lt_min hδ₁ hδ₂)
  obtain ⟨r, hr⟩ := riemannStepSet_nonempty P f
  exact eq_of_abs_sub_lt_half (H₁ P (hP.trans_le (min_le_left _ _)) r hr)
    (H₂ P (hP.trans_le (min_le_right _ _)) r hr)

/-- Modified Riemann-Stieltjes integrability of `f` with respect to `α` on `[a, b]`. -/
def MRSIntegrableOn (f α : ℝ → ℝ) (a b : ℝ) : Prop := ∃ A : ℝ, HasMRSIntegral f α a b A

theorem mrsIntegrableOn_def (f α : ℝ → ℝ) (a b : ℝ) :
    MRSIntegrableOn f α a b = ∃ A : ℝ, HasMRSIntegral f α a b A := rfl

/-- Modified Riemann-Stieltjes integral `(mRS) ∫_a^b f dα`, equal to `0` when not integrable. -/
def mrsIntegral (a b : ℝ) (f α : ℝ → ℝ) : ℝ :=
  dite (h := Classical.propDecidable _) (MRSIntegrableOn f α a b) (fun h ↦ h.choose) (fun _ ↦ 0)

theorem mrsIntegral_def (a b : ℝ) (f α : ℝ → ℝ) :
    mrsIntegral a b f α = dite (h := Classical.propDecidable _) (MRSIntegrableOn f α a b)
      (fun h ↦ h.choose) (fun _ ↦ 0) := rfl

/-- Any `HasMRSIntegral` witness establishes `MRSIntegrableOn`. -/
theorem HasMRSIntegral.mrsIntegrableOn {f α : ℝ → ℝ} {A : ℝ} (h : HasMRSIntegral f α a b A) :
    MRSIntegrableOn f α a b := ⟨A, h⟩

/-- When `f` is modified Riemann-Stieltjes integrable, `mrsIntegral` satisfies `HasMRSIntegral`. -/
theorem MRSIntegrableOn.hasMRSIntegral {f α : ℝ → ℝ} (h : MRSIntegrableOn f α a b) :
    HasMRSIntegral f α a b (mrsIntegral a b f α) := by
  classical simp only [mrsIntegral_def, h, ↓reduceDIte]; exact h.choose_spec

/-- Evaluation of `mrsIntegral` from a `HasMRSIntegral` witness. -/
theorem HasMRSIntegral.mrsIntegral_eq {f α : ℝ → ℝ} {A : ℝ} (h : HasMRSIntegral f α a b A) :
    mrsIntegral a b f α = A := h.mrsIntegrableOn.hasMRSIntegral.unique h

/-- When `f` is not modified Riemann-Stieltjes integrable on `[a, b]`, `mrsIntegral` is `0`. -/
theorem mrsIntegral_of_not_mrsIntegrableOn {f α : ℝ → ℝ} (h : ¬ MRSIntegrableOn f α a b) :
    mrsIntegral a b f α = 0 := by classical simp [mrsIntegral_def, h]

/-- On `[-1, 1]`, `heavisideFun 1` is not modified Riemann-Stieltjes integrable with respect to
itself. -/
theorem not_mrsIntegrableOn_heavisideFun_one :
    ¬ MRSIntegrableOn (heavisideFun 1) (heavisideFun 1) (-1) 1 := by
  rintro ⟨A, _, _, _, hMRS⟩
  obtain ⟨δ, hδ, hP⟩ := hMRS (1 / 2) (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
  let K : ℕ := 2 * N + 1
  have hK_pos : 0 < K := by omega
  have hab : (-1 : ℝ) < 1 := by norm_num
  let P := IntervalPartition.uniform hab K hK_pos
  have hK_real_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  have hmesh : P.mesh < δ := by
    dsimp only [P]; rw [IntervalPartition.mesh_uniform, div_lt_iff₀ hK_real_pos]
    have h1 : 2 < δ * (N : ℝ) := by linarith [(div_lt_iff₀ hδ).mp hN]
    have h2 : (N : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show N ≤ K by omega)
    nlinarith
  have h0_notMem : (0 : ℝ) ∉ P.pointSet := by
    dsimp only [P]; rw [IntervalPartition.mem_pointSet]; rintro ⟨i, hi⟩
    let i' : Fin (K + 1) := i
    have hi' : -1 + (1 - -1) / (K : ℝ) * (i'.val : ℝ) = 0 :=
      (IntervalPartition.uniform_pts hab K hK_pos i').symm.trans hi
    have hmul : -(K : ℝ) + 2 * (i'.val : ℝ) = 0 := by
      have hne : (K : ℝ) ≠ 0 := hK_real_pos.ne'
      have := congrArg (· * (K : ℝ)) hi'; simp only [zero_mul] at this
      have hsimp : (-1 + (1 - -1) / (K : ℝ) * (i'.val : ℝ)) * (K : ℝ) =
          -(K : ℝ) + 2 * (i'.val : ℝ) := by field_simp [hne]; ring
      linarith
    have heq_real : ((2 * i'.val : ℕ) : ℝ) = (K : ℝ) := by push_cast; linarith
    have heq_nat : 2 * i'.val = 2 * N + 1 := Nat.cast_inj.mp heq_real
    omega
  obtain ⟨j₀, hj₀, -⟩ :=
    P.existsUnique_mem_openCell_of_notMem_pointSet ⟨by norm_num, by norm_num⟩ h0_notMem
  let tags₁ : Fin P.n → ℝ := fun j ↦ if j = j₀ then P.pts j₀.succ else P.cellMid j
  let tags₂ : Fin P.n → ℝ := fun j ↦ if j = j₀ then P.pts j₀.castSucc else P.cellMid j
  have htags₁ : ∀ j, tags₁ j ∈ P.closedCell j := fun j ↦ by
    dsimp only [tags₁]; split_ifs with hj
    · subst hj; exact ⟨(P.pts_castSucc_lt_succ j).le, le_rfl⟩
    · exact P.openCell_subset_closedCell j (P.cellMid_mem_openCell j)
  have htags₂ : ∀ j, tags₂ j ∈ P.closedCell j := fun j ↦ by
    dsimp only [tags₂]; split_ifs with hj
    · subst hj; exact ⟨le_rfl, (P.pts_castSucc_lt_succ j).le⟩
    · exact P.openCell_subset_closedCell j (P.cellMid_mem_openCell j)
  let r₁ := P.riemannStep (heavisideFun 1) tags₁
  let r₂ := P.riemannStep (heavisideFun 1) tags₂
  have hr₁ : r₁ ∈ riemannStepSet P (heavisideFun 1) := P.riemannStep_mem_riemannStepSet _ htags₁
  have hr₂ : r₂ ∈ riemannStepSet P (heavisideFun 1) := P.riemannStep_mem_riemannStepSet _ htags₂
  have hsub : (fun x ↦ heavisideFun 1 (x - 0)) = heavisideFun 1 := by ext x; simp
  have hint₁ : rdsStepIntegral (-1) 1 r₁ (heavisideFun 1) = 1 := by
    rw [← hsub, rdsStepIntegral_heavisideFun_sub_of_mem_Ioo hr₁.1 ⟨by norm_num, by norm_num⟩]
    dsimp only [r₁]; rw [P.riemannStep_of_mem_openCell _ _ hj₀]
    simpa [tags₁] using heavisideFun_of_pos hj₀.2
  have hint₂ : rdsStepIntegral (-1) 1 r₂ (heavisideFun 1) = 0 := by
    rw [← hsub, rdsStepIntegral_heavisideFun_sub_of_mem_Ioo hr₂.1 ⟨by norm_num, by norm_num⟩]
    dsimp only [r₂]; rw [P.riemannStep_of_mem_openCell _ _ hj₀]
    simpa [tags₂] using heavisideFun_of_neg hj₀.1
  have hb₁ := hP P hmesh r₁ hr₁
  have hb₂ := hP P hmesh r₂ hr₂
  rw [hint₁] at hb₁; rw [hint₂] at hb₂
  rw [abs_lt] at hb₁ hb₂
  linarith

/-- On `[-1, 1]`, `heavisideFun 1` is Ross-Darboux-Stieltjes integrable with respect to itself
while failing to be modified Riemann-Stieltjes integrable with respect to itself. -/
theorem rdsIntegrableOn_and_not_mrsIntegrableOn_heavisideFun_one :
    RDSIntegrableOn (heavisideFun 1) (heavisideFun 1) (-1) 1 ∧
      ¬ MRSIntegrableOn (heavisideFun 1) (heavisideFun 1) (-1) 1 :=
  ⟨(isStepFun_heavisideFun (by norm_num) 1).rdsIntegrableOn
      (by simpa using boundedVariationOn_heavisideFun_sub 1 0 (-1) 1),
    not_mrsIntegrableOn_heavisideFun_one⟩

end ModifiedRiemannStieltjes

/-! ### Ross-Pollard-Stieltjes integral -/

section RossPollardStieltjes

variable {a b : ℝ}

/-- `f` has Ross-Pollard-Stieltjes integral `A` with respect to `α` on `[a, b]`. -/
def HasRPSIntegral (f α : ℝ → ℝ) (a b A : ℝ) : Prop :=
  a < b ∧ Bornology.IsBounded (f '' Set.Icc a b) ∧ BoundedVariationOn α (Set.Icc a b) ∧
    ∀ ε > 0, ∃ P₀ : IntervalPartition a b, ∀ Q : IntervalPartition a b, Q.IsRefinement P₀ →
      ∀ r ∈ riemannStepSet Q f, |rdsStepIntegral a b r α - A| < ε

theorem hasRPSIntegral_def (f α : ℝ → ℝ) (a b A : ℝ) :
    HasRPSIntegral f α a b A =
      (a < b ∧ Bornology.IsBounded (f '' Set.Icc a b) ∧ BoundedVariationOn α (Set.Icc a b) ∧
        ∀ ε > 0, ∃ P₀ : IntervalPartition a b, ∀ Q : IntervalPartition a b, Q.IsRefinement P₀ →
          ∀ r ∈ riemannStepSet Q f, |rdsStepIntegral a b r α - A| < ε) := rfl

/-- Uniqueness of the Ross-Pollard-Stieltjes integral value. -/
theorem HasRPSIntegral.unique {f α : ℝ → ℝ} {A₁ A₂ : ℝ}
    (h₁ : HasRPSIntegral f α a b A₁) (h₂ : HasRPSIntegral f α a b A₂) : A₁ = A₂ := by
  by_contra hne
  have hε : 0 < |A₁ - A₂| / 2 := half_pos (abs_sub_pos.mpr hne)
  obtain ⟨P₁, H₁⟩ := h₁.2.2.2 _ hε; obtain ⟨P₂, H₂⟩ := h₂.2.2.2 _ hε
  let Q := P₁.commonRefinement P₂
  have hcomm := P₁.isCommonRefinement_commonRefinement P₂
  obtain ⟨r, hr⟩ := riemannStepSet_nonempty Q f
  exact eq_of_abs_sub_lt_half (H₁ Q hcomm.1 r hr) (H₂ Q hcomm.2 r hr)

/-- Ross-Pollard-Stieltjes integrability of `f` with respect to `α` on `[a, b]`. -/
def RPSIntegrableOn (f α : ℝ → ℝ) (a b : ℝ) : Prop := ∃ A : ℝ, HasRPSIntegral f α a b A

theorem rpsIntegrableOn_def (f α : ℝ → ℝ) (a b : ℝ) :
    RPSIntegrableOn f α a b = ∃ A : ℝ, HasRPSIntegral f α a b A := rfl

/-- Ross-Pollard-Stieltjes integral `(RPS) ∫_a^b f dα`, equal to `0` when not integrable. -/
def rpsIntegral (a b : ℝ) (f α : ℝ → ℝ) : ℝ :=
  dite (h := Classical.propDecidable _) (RPSIntegrableOn f α a b) (fun h ↦ h.choose) (fun _ ↦ 0)

theorem rpsIntegral_def (a b : ℝ) (f α : ℝ → ℝ) :
    rpsIntegral a b f α = dite (h := Classical.propDecidable _) (RPSIntegrableOn f α a b)
      (fun h ↦ h.choose) (fun _ ↦ 0) := rfl

/-- Any `HasRPSIntegral` witness establishes `RPSIntegrableOn`. -/
theorem HasRPSIntegral.rpsIntegrableOn {f α : ℝ → ℝ} {A : ℝ} (h : HasRPSIntegral f α a b A) :
    RPSIntegrableOn f α a b := ⟨A, h⟩

/-- When `f` is Ross-Pollard-Stieltjes integrable, `rpsIntegral` satisfies `HasRPSIntegral`. -/
theorem RPSIntegrableOn.hasRPSIntegral {f α : ℝ → ℝ} (h : RPSIntegrableOn f α a b) :
    HasRPSIntegral f α a b (rpsIntegral a b f α) := by
  classical simp only [rpsIntegral_def, h, ↓reduceDIte]; exact h.choose_spec

/-- Evaluation of `rpsIntegral` from a `HasRPSIntegral` witness. -/
theorem HasRPSIntegral.rpsIntegral_eq {f α : ℝ → ℝ} {A : ℝ} (h : HasRPSIntegral f α a b A) :
    rpsIntegral a b f α = A := h.rpsIntegrableOn.hasRPSIntegral.unique h

/-- When `f` is not Ross-Pollard-Stieltjes integrable on `[a, b]`, `rpsIntegral` is `0`. -/
theorem rpsIntegral_of_not_rpsIntegrableOn {f α : ℝ → ℝ} (h : ¬ RPSIntegrableOn f α a b) :
    rpsIntegral a b f α = 0 := by classical simp [rpsIntegral_def, h]

end RossPollardStieltjes

end Papers.arxiv_2405_18341
