module

public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2404_17577.DecayBounds
public import Papers.arxiv_2404_17577.FiniteRangeLRB
public import Papers.arxiv_2404_17577.LocalAlgebra
public import Papers.arxiv_2404_17577.Setup
public import Papers.arxiv_2404_17577.SpinSystem

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric B. Roon, Robert Sims, "On
   Quasi-Locality and Decay of Correlations for Long-Range Models of Open Quantum Spin Systems",
   arXiv:2404.17577, https://arxiv.org/abs/2404.17577, DOI:
   https://doi.org/10.1088/1751-8121/ad8609. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

/-!
# Long-Range and Power-Law Lieb–Robinson Bounds (`arxiv-2404.17577`)

Remaining Section 2.2 Lieb–Robinson bounds and dynamics comparison estimates:
- `cor_frLRB_frub_literal_counterexample`, `cor_frLRB_frub`, `cor_frLRB_frub_one_add`, and
  `cor_frLRB_strong_LRB` (`cor:frLRB`, `(453)` and `(459)`): finite-range `F`-norm bound
  (with Case-1 erratum disproof of literal `(453)` and sharp repair) and strong spatial decay.
- `thm_dyn_diff` and `thm_dyn_diff_inflationFinset` (`thm:dyn_diff`, `(525)`): difference
  estimate between the full finite-volume dynamics `T_t^Λ` and its finite-range approximation
  `T_t^{Λ, R}`.
- `thm_gen_LRB` (`thm:gen_LRB`, `(590)-(591)`): general long-range Lieb–Robinson bound.
- `tailDecay_powerLaw_le_exact`, `card_localInflation_le_of_isNuRegular`,
  `thm_poly_dec_lrb_explicit`, and `thm_poly_dec_lrb` (`thm:poly_dec_lrb`, `(635)-(639)`):
  power-law Lieb–Robinson bound on `ν`-regular metric spaces.

## Source correspondence

Cites `RoonSims_26.04.2024.tex` (`arXiv:2404.17577`):
- `\label{cor:frLRB}`, `(453)`, `(459)`: `cor_frLRB_frub_literal_counterexample`,
  `cor_frLRB_frub`, `cor_frLRB_frub_one_add`, `cor_frLRB_strong_LRB`.
- `\label{thm:dyn_diff}`, `(525)`: `thm_dyn_diff`, `thm_dyn_diff_inflationFinset`.
- `\label{thm:gen_LRB}`, `(590)-(591)`: `thm_gen_LRB`.
- `\label{thm:poly_dec_lrb}`, `(635)-(639)`: `thm_poly_dec_lrb_explicit`, `thm_poly_dec_lrb`.

## Formalization Notes

- In `cor:frLRB` (`(453)`, `(466)-(467)`), counting subsets `Z ⊆ b_x(R₀)` containing both `x`
  and `y` gives `2^(|b_x(R₀)| - 1)` when `x = y` (rather than `2^(|b_x(R₀)| - 2)`), and
  `ν`-regularity bounds `|b_x(R₀)| ≤ κ (⌊R₀⌋ + 1)^ν` (rather than `κ R₀^ν` for non-integer
  `R₀ > 0`). `cor_frLRB_frub_literal_counterexample` refutes literal `(453)` on a genuine
  `1`-regular spin system; `cor_frLRB_frub` proves the sharp repair, and `cor_frLRB_strong_LRB`
  proves `(459)` verbatim.
- In `thm:poly_dec_lrb`, proof display `(696)` carries the extra factor `κ` inside the second
  summand of `C` (which was omitted when copying `(696)` to `(639)`). `thm_poly_dec_lrb_explicit`
  proves `(635)` with the explicit constant from `(696)`, and `thm_poly_dec_lrb` establishes
  the existential statement `(635)`.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder MatrixOrder
open Filter MeasureTheory
open scoped Topology

namespace Papers.arxiv_2404_17577

/-! ### 1. `cor:frLRB`: Finite-range `F`-norm bound (erratum, repair) and strong LRB (`(459)`) -/

section FiniteRangeCorollary

private abbrev unitSpin : Unit → Type := fun _ ↦ Fin 2

private def unitDiagH : LocalAlg unitSpin ({()} : Finset Unit) :=
  CStarMatrix.ofMatrix <| Matrix.of fun σ τ ↦
    if σ = τ ∧ σ ⟨(), Finset.mem_singleton_self ()⟩ = 0 then (1 : ℂ) else 0

private lemma isSelfAdjoint_unitDiagH : IsSelfAdjoint unitDiagH := by
  change star unitDiagH = unitDiagH
  ext σ τ
  simp only [CStarMatrix.star_apply, unitDiagH, CStarMatrix.ofMatrix_apply, Matrix.of_apply]
  split_ifs with h1 h2 h3
  · simp
  · exact absurd ⟨h1.1.symm, h1.1 ▸ h1.2⟩ h2
  · exact absurd ⟨h3.1.symm, h3.1 ▸ h3.2⟩ h1
  · simp

private lemma heisenbergLindblad_unitDiagH_ne_zero :
    heisenbergLindblad (S := unitSpin) unitDiagH (Fin.elim0 : Fin 0 → _) ≠ 0 := by
  intro hzero
  let σ₀ : Config unitSpin ({()} : Finset Unit) := fun _ ↦ 0
  let σ₁ : Config unitSpin ({()} : Finset Unit) := fun _ ↦ 1
  let A : LocalAlg unitSpin ({()} : Finset Unit) :=
    CStarMatrix.ofMatrix <| Matrix.of fun σ τ ↦ if σ = σ₀ ∧ τ = σ₁ then (1 : ℂ) else 0
  have h01 : σ₀ ≠ σ₁ := by
    intro heq
    have := congrFun heq ⟨(), Finset.mem_singleton_self ()⟩
    simp [σ₀, σ₁] at this
  have hval := congrArg (fun M : LocalAlg unitSpin ({()} : Finset Unit) ↦ M σ₀ σ₁)
    (congrArg (fun Φ : CompletelyBoundedMap ℂ _ _ ↦ Φ A) hzero)
  rw [heisenbergLindblad_apply, CompletelyBoundedMap.zero_apply] at hval
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, CStarMatrix.smul_apply,
    CStarMatrix.sub_apply, CStarMatrix.mul_apply, CStarMatrix.zero_apply, smul_eq_mul] at hval
  have hHA : (∑ ρ : Config unitSpin ({()} : Finset Unit), unitDiagH σ₀ ρ * A ρ σ₁) = 1 := by
    rw [Finset.sum_eq_single σ₀]
    · simp [unitDiagH, A, σ₀, CStarMatrix.ofMatrix_apply, Matrix.of_apply]
    · intro ρ _ hρ
      simp [unitDiagH, CStarMatrix.ofMatrix_apply, Matrix.of_apply, Ne.symm hρ]
    · intro hmem
      exact absurd (Finset.mem_univ σ₀) hmem
  have hAH : (∑ ρ : Config unitSpin ({()} : Finset Unit), A σ₀ ρ * unitDiagH ρ σ₁) = 0 := by
    refine Finset.sum_eq_zero fun ρ _ ↦ ?_
    by_cases hρ : ρ = σ₁
    · subst hρ
      simp [unitDiagH, σ₁, CStarMatrix.ofMatrix_apply, Matrix.of_apply]
    · simp [A, CStarMatrix.ofMatrix_apply, Matrix.of_apply, hρ]
  rw [hHA, hAH] at hval
  simp at hval

private def unitCounterexampleInteraction : DissipativeInteraction unitSpin where
  L Z :=
    if h : Z = {()} then
      h ▸ heisenbergLindblad (S := unitSpin) unitDiagH (Fin.elim0 : Fin 0 → _)
    else
      0
  isLindblad Z := by
    by_cases h : Z = {()}
    · subst h
      refine ⟨unitDiagH, 0, Fin.elim0, isSelfAdjoint_unitDiagH, ?_⟩
      simp
    · refine ⟨0, 0, Fin.elim0, IsSelfAdjoint.zero _, ?_⟩
      simp only [h, ↓reduceDIte]
      refine CompletelyBoundedMap.ext fun A ↦ ?_
      simp [heisenbergLindblad_apply]

private lemma unit_finset_eq_empty_or_singleton (Z : Finset Unit) :
    Z = ∅ ∨ Z = {()} := by
  by_cases h : () ∈ Z
  · right
    ext x
    rcases x with ⟨⟩
    simp [h]
  · left
    ext x
    rcases x with ⟨⟩
    simp [h]

/-- Case-1 erratum counterexample to literal `(453)` in Corollary `cor:frLRB`: on the `1`-regular
metric space `Unit` with `κ = 1`, `ν = 1`, `R₀ = 1`, `F ≡ 1`, and a nonzero single-site
dissipative interaction `ℒ` on `ℂ²`, every hypothesis of `cor:frLRB` holds, yet
`‖ℒ‖_∞ * 2^(κ * R₀^ν - 2) / F(R₀) < ‖ℒ‖_F`. -/
theorem cor_frLRB_frub_literal_counterexample :
    ∃ (ℒ : DissipativeInteraction (fun _ : Unit ↦ Fin 2)) (F : ℝ → ℝ),
      IsNuRegular Unit 1 1 ∧
      IsFFunction (Γ := Unit) F ∧
      IsUniformlyBounded ℒ ∧
      IsFiniteRange ℒ 1 ∧
      0 < (1 : ℝ) ∧
      HasFiniteFNorm ℒ F ∧
      infNormInteraction ℒ * (2 : ℝ) ^ ((1 : ℝ) * (1 : ℝ) ^ (1 : ℝ) - 2) / F 1 <
        fNormInteraction ℒ F := by
  let ℒ : DissipativeInteraction unitSpin := unitCounterexampleInteraction
  let F : ℝ → ℝ := fun _ ↦ 1
  have hreg : IsNuRegular Unit 1 1 :=
    { kappa_pos := zero_lt_one
      nu_pos := zero_lt_one
      finite_ball := fun _ _ ↦ Set.toFinite _
      card_ball_le := fun x n ↦ by
        have hcard : ((Set.toFinite (Metric.closedBall x (n + 1 : ℝ))).toFinset.card : ℝ) ≤ 1 := by
          exact_mod_cast
            (Finset.card_le_univ (Set.toFinite (Metric.closedBall x (n + 1 : ℝ))).toFinset).trans
              (by simp)
        have h1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
        simpa [Real.rpow_one] using hcard.trans h1 }
  have hF : IsFFunction (Γ := Unit) F :=
    { pos := fun _ _ ↦ zero_lt_one
      antitone := fun _ _ _ _ _ ↦ le_rfl
      summable_dist := fun _ ↦ hasSum_fintype _ |>.summable
      bddAbove_sum := ⟨1, by rintro _ ⟨x, rfl⟩; simp [F]⟩
      conv_cond := ⟨1, zero_lt_one, fun _ _ ↦ by simp [F]⟩ }
  let c : ℝ := ‖ℒ.L {()}‖
  have hc_pos : 0 < c := by
    have hne : ℒ.L {()} ≠ 0 := by
      simpa [ℒ, unitCounterexampleInteraction] using heisenbergLindblad_unitDiagH_ne_zero
    exact norm_pos_iff.mpr hne
  have hL_le : ∀ Z : Finset Unit, ‖ℒ.L Z‖ ≤ c := fun Z ↦ by
    rcases unit_finset_eq_empty_or_singleton Z with rfl | rfl
    · rw [ℒ.L_empty, norm_zero]
      exact hc_pos.le
    · exact le_rfl
  have hbdd : IsUniformlyBounded ℒ :=
    (isUniformlyBounded_iff ℒ).mpr ⟨c, by rintro _ ⟨Z, rfl⟩; exact hL_le Z⟩
  have hinf : infNormInteraction ℒ = c := by
    rw [infNormInteraction_def]
    refine le_antisymm ?_ ?_
    · exact ciSup_le hL_le
    · exact le_ciSup ((isUniformlyBounded_iff ℒ).mp hbdd) {()}
  have hfr : IsFiniteRange ℒ 1 := (isFiniteRange_iff ℒ 1).mpr fun Z hZ ↦ by
    exfalso
    have hdiam : setDiam Z = 0 := by
      rw [setDiam_def]
      split_ifs with hne
      · refine le_antisymm ?_ ?_
        · refine Finset.sup'_le _ _ fun p _ ↦ ?_
          rcases p with ⟨⟨⟩, ⟨⟩⟩
          simp
        · obtain ⟨p, hp⟩ := hne
          have := Finset.le_sup' (fun q : Unit × Unit ↦ dist q.1 q.2) hp
          exact dist_nonneg.trans this
      · rfl
    linarith
  have htsum_eq : ∀ x y : Unit,
      (∑' Z : Finset Unit, if x ∈ Z ∧ y ∈ Z then ‖ℒ.L Z‖ else 0) = c := fun x y ↦ by
    rcases x with ⟨⟩
    rcases y with ⟨⟩
    rw [tsum_fintype]
    rw [Finset.sum_eq_single ({()} : Finset Unit)]
    · simp [c]
    · intro Z _ hZ
      rcases unit_finset_eq_empty_or_singleton Z with rfl | rfl
      · simp
      · exact absurd rfl hZ
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hfin : HasFiniteFNorm ℒ F :=
    { summable_pair := fun _ _ ↦ hasSum_fintype _ |>.summable
      bdd := ⟨c, hc_pos.le, fun x y ↦ by rw [htsum_eq x y]; simp [F]⟩ }
  have hfNorm : fNormInteraction ℒ F = c := by
    refine le_antisymm ?_ ?_
    · exact fNormInteraction_le_of_admissible hc_pos.le fun x y ↦ by rw [htsum_eq x y]; simp [F]
    · have hle := tsum_pair_le_fNormInteraction hF hfin () ()
      rw [htsum_eq () ()] at hle
      simpa [F] using hle
  refine ⟨ℒ, F, hreg, hF, hbdd, hfr, zero_lt_one, hfin, ?_⟩
  rw [hinf, hfNorm]
  have hpow : (2 : ℝ) ^ ((1 : ℝ) * (1 : ℝ) ^ (1 : ℝ) - 2) = (2 : ℝ)⁻¹ := by
    have hexp : (1 : ℝ) * (1 : ℝ) ^ (1 : ℝ) - 2 = -1 := by norm_num
    rw [hexp, Real.rpow_neg_one]
  rw [hpow]
  dsimp [F]
  linarith

private lemma card_powerset_filter_mem {Γ : Type*} [DecidableEq Γ] (B : Finset Γ) {x : Γ}
    (hx : x ∈ B) :
    (B.powerset.filter fun Z ↦ x ∈ Z).card = 2 ^ (B.card - 1) := by
  have hbij : (B.powerset.filter fun Z ↦ x ∈ Z).card = (B.erase x).powerset.card := by
    refine Finset.card_bij (fun Z _ ↦ Z.erase x) ?_ ?_ ?_
    · intro Z hZ
      rw [Finset.mem_filter, Finset.mem_powerset] at hZ
      rw [Finset.mem_powerset]
      exact Finset.erase_subset_erase x hZ.1
    · intro Z₁ hZ₁ Z₂ hZ₂ heq
      rw [Finset.mem_filter] at hZ₁ hZ₂
      rw [← Finset.insert_erase hZ₁.2, ← Finset.insert_erase hZ₂.2, heq]
    · intro W hW
      rw [Finset.mem_powerset] at hW
      refine ⟨insert x W, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.insert_subset_iff.mpr ⟨hx, hW.trans (Finset.erase_subset x B)⟩,
          Finset.mem_insert_self x W⟩
      · exact Finset.erase_insert fun hxW ↦ (Finset.notMem_erase x B) (hW hxW)
  rw [hbij, Finset.card_powerset, Finset.card_erase_of_mem hx]

/-- Sharp repair of `(453)` in Corollary `cor:frLRB`: for a uniformly bounded, finite-range
dissipative interaction `ℒ` with range `R₀ > 0` on a `ν`-regular metric space `(Γ, d)` and any
`F`-function `F`, `ℒ` has finite `F`-norm bounded by
`‖ℒ‖_∞ * 2^(κ (⌊R₀⌋ + 1)^ν - 1) / F(R₀)`. -/
theorem cor_frLRB_frub {Γ : Type*} [MetricSpace Γ] [Countable Γ] [DecidableEq Γ]
    {S : Γ → Type*} [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]
    {κ ν R₀ : ℝ} (hreg : IsNuRegular Γ κ ν)
    {F : ℝ → ℝ} (hF : IsFFunction (Γ := Γ) F)
    {ℒ : DissipativeInteraction S} (hbdd : IsUniformlyBounded ℒ)
    (hfr : IsFiniteRange ℒ R₀) (hR₀ : 0 < R₀) :
    HasFiniteFNorm ℒ F ∧
      fNormInteraction ℒ F ≤
        infNormInteraction ℒ * (2 : ℝ) ^ (κ * ((Nat.floor R₀ : ℝ) + 1) ^ ν - 1) / F R₀ := by
  let M : ℝ :=
    infNormInteraction ℒ * (2 : ℝ) ^ (κ * ((Nat.floor R₀ : ℝ) + 1) ^ ν - 1) / F R₀
  have hFR₀ : 0 < F R₀ := hF.pos hR₀.le
  have hM0 : 0 ≤ M := div_nonneg (mul_nonneg (infNormInteraction_nonneg ℒ) (by positivity)) hFR₀.le
  have hpair : ∀ x y : Γ,
      Summable (fun Z : Finset Γ ↦ if x ∈ Z ∧ y ∈ Z then ‖ℒ.L Z‖ else 0) ∧
      (∑' Z : Finset Γ, if x ∈ Z ∧ y ∈ Z then ‖ℒ.L Z‖ else 0) ≤ M * F (dist x y) := by
    intro x y
    by_cases hxy : R₀ < dist x y
    · have hzero : (fun Z : Finset Γ ↦ if x ∈ Z ∧ y ∈ Z then ‖ℒ.L Z‖ else 0) = fun _ ↦ 0 := by
        ext Z
        split_ifs with hmem
        · have hdiam : R₀ < setDiam Z := hxy.trans_le (dist_le_setDiam hmem.1 hmem.2)
          rw [(isFiniteRange_iff ℒ R₀).mp hfr Z hdiam, norm_zero]
        · rfl
      rw [hzero]
      exact ⟨summable_zero, by rw [tsum_zero]; exact mul_nonneg hM0 (hF.pos dist_nonneg).le⟩
    · push Not at hxy
      let B : Finset Γ := (hreg.finite_closedBall x R₀).toFinset
      have hxB : x ∈ B := by
        simp [B, Metric.mem_closedBall, hR₀.le]
      let Sx : Finset (Finset Γ) := B.powerset.filter fun Z ↦ x ∈ Z
      have hsupp : ∀ Z : Finset Γ, Z ∉ Sx →
          (if x ∈ Z ∧ y ∈ Z then ‖ℒ.L Z‖ else 0) = 0 := by
        intro Z hZ
        split_ifs with hmem
        · have hnotSub : ¬ Z ⊆ B := by
            intro hsub
            exact hZ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hmem.1⟩)
          obtain ⟨z, hzZ, hzB⟩ := Finset.not_subset.mp hnotSub
          have hdist : R₀ < dist x z := by
            rw [dist_comm]
            simpa [B, Metric.mem_closedBall] using hzB
          have hdiam : R₀ < setDiam Z := hdist.trans_le (dist_le_setDiam hmem.1 hzZ)
          rw [(isFiniteRange_iff ℒ R₀).mp hfr Z hdiam, norm_zero]
        · rfl
      have hsumm : Summable fun Z : Finset Γ ↦ if x ∈ Z ∧ y ∈ Z then ‖ℒ.L Z‖ else 0 :=
        summable_of_ne_finset_zero hsupp
      have htsum_eq : (∑' Z : Finset Γ, if x ∈ Z ∧ y ∈ Z then ‖ℒ.L Z‖ else 0) =
          ∑ Z ∈ Sx, if x ∈ Z ∧ y ∈ Z then ‖ℒ.L Z‖ else 0 :=
        tsum_eq_sum hsupp
      have hB_sub : B ⊆ (hreg.finite_ball x (Nat.floor R₀)).toFinset := by
        intro z hz
        simp only [B, Set.Finite.mem_toFinset, Metric.mem_closedBall] at hz ⊢
        have hlt : R₀ < (Nat.floor R₀ : ℝ) + 1 := Nat.lt_floor_add_one R₀
        linarith
      have hB_card : (B.card : ℝ) ≤ κ * ((Nat.floor R₀ : ℝ) + 1) ^ ν :=
        (Nat.cast_le.mpr (Finset.card_le_card hB_sub)).trans (hreg.card_ball_le x (Nat.floor R₀))
      have hB_pos : 1 ≤ B.card := Finset.one_le_card.mpr ⟨x, hxB⟩
      have hpow_le : ((2 ^ (B.card - 1) : ℕ) : ℝ) ≤
          (2 : ℝ) ^ (κ * ((Nat.floor R₀ : ℝ) + 1) ^ ν - 1) := by
        have hcast : ((2 ^ (B.card - 1) : ℕ) : ℝ) = (2 : ℝ) ^ ((B.card : ℝ) - 1) := by
          rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Nat.cast_sub hB_pos, Nat.cast_one]
        rw [hcast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hF_le : F R₀ ≤ F (dist x y) :=
        hF.antitone (Set.mem_Ici.mpr dist_nonneg) (Set.mem_Ici.mpr hR₀.le) hxy
      have hsum_le : (∑ Z ∈ Sx, if x ∈ Z ∧ y ∈ Z then ‖ℒ.L Z‖ else 0) ≤ M * F (dist x y) := by
        calc ∑ Z ∈ Sx, (if x ∈ Z ∧ y ∈ Z then ‖ℒ.L Z‖ else 0)
            ≤ ∑ _Z ∈ Sx, infNormInteraction ℒ := Finset.sum_le_sum fun Z _ ↦ by
                split_ifs
                · exact norm_L_le_infNormInteraction hbdd Z
                · exact infNormInteraction_nonneg ℒ
          _ = (Sx.card : ℝ) * infNormInteraction ℒ := by simp
          _ = ((2 ^ (B.card - 1) : ℕ) : ℝ) * infNormInteraction ℒ := by
                rw [card_powerset_filter_mem B hxB]
          _ ≤ (2 : ℝ) ^ (κ * ((Nat.floor R₀ : ℝ) + 1) ^ ν - 1) * infNormInteraction ℒ :=
                mul_le_mul_of_nonneg_right hpow_le (infNormInteraction_nonneg ℒ)
          _ = M * F R₀ := by
                dsimp [M]
                field_simp [hFR₀.ne']
          _ ≤ M * F (dist x y) := mul_le_mul_of_nonneg_left hF_le hM0
      exact ⟨hsumm, htsum_eq.le.trans hsum_le⟩
  have hfin : HasFiniteFNorm ℒ F :=
    { summable_pair := fun x y ↦ (hpair x y).1
      bdd := ⟨M, hM0, fun x y ↦ (hpair x y).2⟩ }
  exact ⟨hfin, fNormInteraction_le_of_admissible hM0 fun x y ↦ (hpair x y).2⟩

/-- Corollary of `cor_frLRB_frub` replacing `(⌊R₀⌋ + 1)^ν` by `(1 + R₀)^ν`. -/
theorem cor_frLRB_frub_one_add {Γ : Type*} [MetricSpace Γ] [Countable Γ] [DecidableEq Γ]
    {S : Γ → Type*} [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]
    {κ ν R₀ : ℝ} (hreg : IsNuRegular Γ κ ν)
    {F : ℝ → ℝ} (hF : IsFFunction (Γ := Γ) F)
    {ℒ : DissipativeInteraction S} (hbdd : IsUniformlyBounded ℒ)
    (hfr : IsFiniteRange ℒ R₀) (hR₀ : 0 < R₀) :
    HasFiniteFNorm ℒ F ∧
      fNormInteraction ℒ F ≤
        infNormInteraction ℒ * (2 : ℝ) ^ (κ * (1 + R₀) ^ ν - 1) / F R₀ := by
  obtain ⟨hfin, hle⟩ := cor_frLRB_frub hreg hF hbdd hfr hR₀
  refine ⟨hfin, hle.trans ?_⟩
  have hfl : (Nat.floor R₀ : ℝ) + 1 ≤ 1 + R₀ := by linarith [Nat.floor_le hR₀.le]
  have hrpow : ((Nat.floor R₀ : ℝ) + 1) ^ ν ≤ (1 + R₀) ^ ν :=
    Real.rpow_le_rpow (by positivity) hfl hreg.nu_pos.le
  have h2 : (2 : ℝ) ^ (κ * ((Nat.floor R₀ : ℝ) + 1) ^ ν - 1) ≤
      (2 : ℝ) ^ (κ * (1 + R₀) ^ ν - 1) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith [mul_le_mul_of_nonneg_left hrpow hreg.kappa_pos.le])
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h2 (infNormInteraction_nonneg ℒ)) (hF.pos hR₀.le).le

/-- Strong spatial decay Lieb–Robinson bound `(459)` in Corollary `cor:frLRB`: for a uniformly
bounded, finite-range dissipative interaction `ℒ` with range `R₀ > 0` on a `ν`-regular metric
space `(Γ, d)` and any `F`-function `F`, disjoint `X, Y ⊆ Λ`, `A ∈ LocalAlg S X`, `K ∈ CB_0(Y)`,
and `t ≥ 0`, setting `m = ⌈d(X, Y) / R₀⌉₊` and `v = ‖ℒ‖_F C_F`,
`‖(K ⊗ id)(T_t^Λ(A))‖ ≤ (‖K‖_{cb} ‖A‖ |X| ‖F‖ / C_F) (e v t)^m exp(-m log m + v t)`. -/
theorem cor_frLRB_strong_LRB {Γ : Type*} [MetricSpace Γ] [Countable Γ] [DecidableEq Γ]
    {S : Γ → Type*} [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]
    {κ ν R₀ : ℝ} (hreg : IsNuRegular Γ κ ν)
    {F : ℝ → ℝ} (hF : IsFFunction (Γ := Γ) F)
    {ℒ : DissipativeInteraction S} (hbdd : IsUniformlyBounded ℒ)
    (hfr : IsFiniteRange ℒ R₀) (hR₀ : 0 < R₀)
    {X Y Λ : Finset Γ} (hdisj : Disjoint X Y) (hX : X ⊆ Λ) (hY : Y ⊆ Λ)
    (A : LocalAlg S X) (K : CompletelyBoundedMap ℂ (LocalAlg S Y) (LocalAlg S Y))
    (hK : IsCBZero K) {t : ℝ} (ht : 0 ≤ t) :
    let m : ℕ := Nat.ceil (setDist X Y / R₀)
    let v : ℝ := fNormInteraction ℒ F * convConst (Γ := Γ) F
    ‖extendMap hY K (qdsSemigroup ℒ Λ t (localInclusion hX A))‖ ≤
      (‖K‖ * ‖A‖ * (X.card : ℝ) * fNorm (Γ := Γ) F / convConst (Γ := Γ) F) *
        (Real.exp 1 * v * t) ^ m * Real.exp (-(m : ℝ) * Real.log m + v * t) := by
  intro m v
  by_cases hXne : X.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hXne; subst hXne
    rw [qdsSemigroup_def, extendMap_qdsSubSemigroup_empty_left ℒ Λ _ t hX hY A K hK, norm_zero]
    simp
  obtain ⟨x₀, _⟩ := hXne
  have : Nonempty Γ := ⟨x₀⟩
  have hCF_pos : 0 < convConst (Γ := Γ) F := convConst_pos hF
  have hv0 : 0 ≤ v := mul_nonneg (fNormInteraction_nonneg ℒ F) hCF_pos.le
  by_cases hYne : Y.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hYne; subst hYne
    rw [extendMap_empty_right hY K hK, norm_zero]
    have hF0 : 0 ≤ fNorm (Γ := Γ) F := fNorm_nonneg hF
    positivity
  have hfin : HasFiniteFNorm ℒ F := (cor_frLRB_frub hreg hF hbdd hfr hR₀).1
  rw [← qdsApproxSemigroup_eq_qdsSemigroup_of_isFiniteRange hfr le_rfl Λ t]
  have happ := thm_appLRB hF hfin hdisj hX hY A K hK ht hR₀
  have hsum : ∑ x ∈ X, ∑ y ∈ Y, F (dist x y) ≤ (X.card : ℝ) * fNorm (Γ := Γ) F := by
    calc ∑ x ∈ X, ∑ y ∈ Y, F (dist x y)
        ≤ ∑ _x ∈ X, fNorm (Γ := Γ) F := Finset.sum_le_sum fun x _ ↦
            ((hF.summable_dist x).sum_le_tsum Y fun _ _ ↦ (hF.pos dist_nonneg).le).trans
              (tsum_dist_le_fNorm hF x)
      _ = (X.card : ℝ) * fNorm (Γ := Γ) F := by simp
  have htail_eq : expTail (v * t) (setDist X Y / R₀) = expTail (v * t) (m : ℝ) := by
    rw [expTail_eq_exp_sub_sum, expTail_eq_exp_sub_sum, Nat.ceil_natCast]
  have hstrong : expTail (v * t) (setDist X Y / R₀) ≤
      (Real.exp 1 * v * t) ^ m * Real.exp (-(m : ℝ) * Real.log m + v * t) := by
    rw [htail_eq]
    simpa [mul_assoc] using expTail_le_strong (mul_nonneg hv0 ht) m
  have hfac_nn : 0 ≤ ‖K‖ * ‖A‖ / convConst (Γ := Γ) F :=
    div_nonneg (mul_nonneg (norm_nonneg K) (norm_nonneg A)) hCF_pos.le
  have hsum_nn : 0 ≤ ∑ x ∈ X, ∑ y ∈ Y, F (dist x y) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ (hF.pos dist_nonneg).le
  calc ‖extendMap hY K (qdsApproxSemigroup ℒ Λ R₀ t (localInclusion hX A))‖
      ≤ ‖K‖ * ‖A‖ / convConst (Γ := Γ) F * expTail (v * t) (setDist X Y / R₀) *
          ∑ x ∈ X, ∑ y ∈ Y, F (dist x y) := happ
    _ ≤ ‖K‖ * ‖A‖ / convConst (Γ := Γ) F *
          ((Real.exp 1 * v * t) ^ m * Real.exp (-(m : ℝ) * Real.log m + v * t)) *
          ((X.card : ℝ) * fNorm (Γ := Γ) F) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hstrong hfac_nn) hsum hsum_nn ?_
        exact mul_nonneg hfac_nn (mul_nonneg (pow_nonneg (by positivity) m) (Real.exp_pos _).le)
    _ = (‖K‖ * ‖A‖ * (X.card : ℝ) * fNorm (Γ := Γ) F / convConst (Γ := Γ) F) *
          (Real.exp 1 * v * t) ^ m * Real.exp (-(m : ℝ) * Real.log m + v * t) := by ring

end FiniteRangeCorollary

/-! ### 2. `thm:dyn_diff`: Dynamics difference estimate (`(525)`) -/

section DynamicsDifference

private lemma norm_localInclusion_le {Γ : Type*} [DecidableEq Γ] {S : Γ → Type*}
    [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)] {X Λ : Finset Γ} (h : X ⊆ Λ)
    (A : LocalAlg S X) :
    ‖localInclusion h A‖ ≤ ‖A‖ :=
  NonUnitalStarAlgHom.norm_apply_le (localInclusion h).toNonUnitalStarAlgHom A

private lemma L_eq_zero_of_fNormInteraction_eq_zero {Γ : Type*} [MetricSpace Γ] [Countable Γ]
    [DecidableEq Γ] {S : Γ → Type*} [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]
    {F : ℝ → ℝ} (hF : IsFFunction (Γ := Γ) F) {ℒ : DissipativeInteraction S}
    (hfin : HasFiniteFNorm ℒ F) (hzero : fNormInteraction ℒ F = 0) (Z : Finset Γ) :
    ℒ.L Z = 0 := by
  by_cases hZ : Z.Nonempty
  · obtain ⟨x, hx⟩ := hZ
    have hle : ‖ℒ.L Z‖ ≤ fNormInteraction ℒ F * F (dist x x) := by
      simpa using sum_pair_le_fNormInteraction hF hfin x x {Z} (by simp [hx])
    rw [hzero, zero_mul] at hle
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hZ]
    exact ℒ.L_empty

private lemma sum_diam_gt_containing_le {Γ : Type*} [MetricSpace Γ] [Countable Γ] [DecidableEq Γ]
    {S : Γ → Type*} [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]
    {F : ℝ → ℝ} (hF : IsFFunction (Γ := Γ) F) {ℒ : DissipativeInteraction S}
    (hfin : HasFiniteFNorm ℒ F) (Λ : Finset Γ) {R : ℝ} (hR : 0 ≤ R) (x : Γ) :
    ∑ Z ∈ Λ.powerset.filter (fun Z ↦ R < setDiam Z ∧ x ∈ Z), ‖ℒ.L Z‖ ≤
      fNormInteraction ℒ F * tailDecay (Γ := Γ) F (R / 2) := by
  let sGx : Finset (Finset Γ) := Λ.powerset.filter fun Z ↦ R < setDiam Z ∧ x ∈ Z
  let Yfar : Finset Γ := Λ.filter fun y ↦ R / 2 < dist x y
  have h1 : ∑ Z ∈ sGx, ‖ℒ.L Z‖ ≤
      ∑ y ∈ Yfar, ∑ Z ∈ Λ.powerset.filter (fun Z ↦ x ∈ Z ∧ y ∈ Z), ‖ℒ.L Z‖ := by
    have hswap :
        (∑ y ∈ Yfar, ∑ Z ∈ Λ.powerset.filter (fun Z ↦ x ∈ Z ∧ y ∈ Z), ‖ℒ.L Z‖) =
          ∑ Z ∈ Λ.powerset, ((Yfar.filter fun y ↦ x ∈ Z ∧ y ∈ Z).card : ℝ) * ‖ℒ.L Z‖ := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun Z _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hswap]
    have hsub : sGx ⊆ Λ.powerset := Finset.filter_subset _ _
    calc ∑ Z ∈ sGx, ‖ℒ.L Z‖
        ≤ ∑ Z ∈ sGx, ((Yfar.filter fun y ↦ x ∈ Z ∧ y ∈ Z).card : ℝ) * ‖ℒ.L Z‖ := by
          refine Finset.sum_le_sum fun Z hZ ↦ ?_
          rcases Finset.mem_filter.mp hZ with ⟨hZpow, hdiam, hxZ⟩
          have hZΛ : Z ⊆ Λ := Finset.mem_powerset.mp hZpow
          obtain ⟨y, hyZ, hydist⟩ := exists_dist_gt_half_of_lt_setDiam hR hdiam x
          have hyMem : y ∈ Yfar.filter fun y ↦ x ∈ Z ∧ y ∈ Z :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hZΛ hyZ, hydist⟩, hxZ, hyZ⟩
          have hcard : (1 : ℝ) ≤ ((Yfar.filter fun y ↦ x ∈ Z ∧ y ∈ Z).card : ℝ) :=
            by exact_mod_cast Finset.one_le_card.mpr ⟨y, hyMem⟩
          simpa using mul_le_mul_of_nonneg_right hcard (norm_nonneg (ℒ.L Z))
      _ ≤ ∑ Z ∈ Λ.powerset, ((Yfar.filter fun y ↦ x ∈ Z ∧ y ∈ Z).card : ℝ) * ‖ℒ.L Z‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  calc ∑ Z ∈ sGx, ‖ℒ.L Z‖
      ≤ ∑ y ∈ Yfar, ∑ Z ∈ Λ.powerset.filter (fun Z ↦ x ∈ Z ∧ y ∈ Z), ‖ℒ.L Z‖ := h1
    _ ≤ ∑ y ∈ Yfar, fNormInteraction ℒ F * F (dist x y) := Finset.sum_le_sum fun y _ ↦
          sum_pair_le_fNormInteraction hF hfin x y _ fun _ hZ ↦ (Finset.mem_filter.mp hZ).2
    _ = fNormInteraction ℒ F * ∑ y ∈ Yfar, F (dist x y) := by rw [Finset.mul_sum]
    _ ≤ fNormInteraction ℒ F * tailDecay (Γ := Γ) F (R / 2) :=
          mul_le_mul_of_nonneg_left (sum_filter_gt_le_tailDecay hF Λ x (R / 2))
            (fNormInteraction_nonneg ℒ F)

private lemma continuous_expTail_mul (v k : ℝ) : Continuous fun s : ℝ ↦ expTail (v * s) k := by
  have hpoly : ∀ r : ℕ, Continuous
      fun s : ℝ ↦ ∑ n ∈ Finset.range r, (v * s) ^ n / (n.factorial : ℝ) := fun r ↦ by
    induction r with
    | zero => simp [continuous_const]
    | succ r ih =>
      simp only [Finset.sum_range_succ]
      exact ih.add (((continuous_const.mul continuous_id).pow _).div_const _)
  have heq : (fun s : ℝ ↦ expTail (v * s) k) = fun s ↦
      Real.exp (v * s) - ∑ n ∈ Finset.range (Nat.ceil k), (v * s) ^ n / (n.factorial : ℝ) :=
    funext fun s ↦ expTail_eq_exp_sub_sum (v * s) k
  rw [heq]
  exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub (hpoly _)

/-- Dynamics difference bound (`thm:dyn_diff`, `(525)`): for a dissipative interaction `ℒ` with
finite `F`-norm on `(Γ, d)`, `X ⊆ Λ`, `A ∈ LocalAlg S X`, `t ≥ 0`, `r ≥ 0`, and `R > 0`,
bounds `‖T_t^Λ(A) - T_t^{Λ, R}(A)‖` in terms of `G(R/2)`, `|X(r)_Λ|`, and
`E_{vt}(1 + r/R) / (v C_F)`. -/
theorem thm_dyn_diff {Γ : Type*} [MetricSpace Γ] [Countable Γ] [DecidableEq Γ]
    {S : Γ → Type*} [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]
    {F : ℝ → ℝ} (hF : IsFFunction (Γ := Γ) F)
    {ℒ : DissipativeInteraction S} (hfin : HasFiniteFNorm ℒ F)
    {X Λ : Finset Γ} (hX : X ⊆ Λ) (A : LocalAlg S X)
    {t r R : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) (hR : 0 < R) :
    let v : ℝ := fNormInteraction ℒ F * convConst (Γ := Γ) F
    let Xr : Finset Γ := localInflation Λ X r
    ‖qdsSemigroup ℒ Λ t (localInclusion hX A) -
        qdsApproxSemigroup ℒ Λ R t (localInclusion hX A)‖ ≤
      ‖A‖ * fNormInteraction ℒ F * tailDecay (Γ := Γ) F (R / 2) *
        (t * (Xr.card : ℝ) +
          expTail (v * t) (1 + r / R) / (v * convConst (Γ := Γ) F) *
            ∑ x ∈ X, ∑ y ∈ Λ \ Xr, F (dist x y)) := by
  intro v Xr
  rcases eq_or_lt_of_le (fNormInteraction_nonneg ℒ F) with hL0 | hLpos
  · have hLall : ∀ Z : Finset Γ, ℒ.L Z = 0 :=
      L_eq_zero_of_fNormInteraction_eq_zero hF hfin hL0.symm
    have hsub0 : ∀ s : Finset (Finset Γ), subGen ℒ Λ s = 0 := fun s ↦ by
      rw [subGen_def]
      refine Finset.sum_eq_zero fun Z _ ↦ ?_
      split_ifs <;> simp [hLall Z]
    have hTeq : qdsSemigroup ℒ Λ t = qdsApproxSemigroup ℒ Λ R t := by
      rw [qdsSemigroup_def, qdsApproxSemigroup_def, qdsSubSemigroup_def, qdsSubSemigroup_def,
        hsub0, hsub0]
    rw [hTeq, sub_self, norm_zero, ← hL0]
    simp
  by_cases hXne : X.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hXne; subst hXne
    rw [qdsSemigroup_def, qdsApproxSemigroup_def,
      qdsSubSemigroup_localInclusion_empty, qdsSubSemigroup_localInclusion_empty,
      sub_self, norm_zero]
    simp only [Finset.sum_empty, mul_zero, add_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg A) hLpos.le) (tailDecay_nonneg hF _))
      (mul_nonneg ht (Nat.cast_nonneg _))
  obtain ⟨x₀, hx₀⟩ := hXne
  have hXne' : X.Nonempty := ⟨x₀, hx₀⟩
  have : Nonempty Γ := ⟨x₀⟩
  have hCF_pos : 0 < convConst (Γ := Γ) F := convConst_pos hF
  have hv_pos : 0 < v := mul_pos hLpos hCF_pos
  let s₁ : Finset (Finset Γ) := Λ.powerset
  let s₂ : Finset (Finset Γ) := Λ.powerset.filter fun Z ↦ setDiam Z ≤ R
  let sGt : Finset (Finset Γ) := Λ.powerset.filter fun Z ↦ R < setDiam Z
  have hs₂_sub : s₂ ⊆ s₁ := Finset.filter_subset _ _
  have hsdiff : s₁ \ s₂ = sGt := by
    ext Z
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_powerset, s₁, s₂, sGt]
    constructor
    · rintro ⟨hZ, hnot⟩
      exact ⟨hZ, lt_of_not_ge fun hle ↦ hnot ⟨hZ, hle⟩⟩
    · rintro ⟨hZ, hlt⟩
      exact ⟨hZ, fun h ↦ not_le_of_gt hlt h.2⟩
  let M₁ : ℝ := ‖A‖ * fNormInteraction ℒ F * tailDecay (Γ := Γ) F (R / 2) * (Xr.card : ℝ)
  let M₂ : ℝ := ‖A‖ * fNormInteraction ℒ F * tailDecay (Γ := Γ) F (R / 2) /
    convConst (Γ := Γ) F * ∑ x ∈ X, ∑ y ∈ Λ \ Xr, F (dist x y)
  let g : ℝ → ℝ := fun u ↦ M₁ + M₂ * expTail (v * u) (r / R)
  have hnear_sum :
      ∑ Z ∈ sGt.filter (fun Z ↦ ¬ Disjoint Z Xr), ‖ℒ.L Z‖ ≤
        fNormInteraction ℒ F * tailDecay (Γ := Γ) F (R / 2) * (Xr.card : ℝ) := by
    let sNear := sGt.filter fun Z ↦ ¬ Disjoint Z Xr
    have hswap :
        (∑ x ∈ Xr, ∑ Z ∈ Λ.powerset.filter (fun Z ↦ R < setDiam Z ∧ x ∈ Z), ‖ℒ.L Z‖) =
          ∑ Z ∈ sGt, ((Xr.filter fun x ↦ x ∈ Z).card : ℝ) * ‖ℒ.L Z‖ := by
      have hfil : ∀ x ∈ Xr,
          (Λ.powerset.filter fun Z ↦ R < setDiam Z ∧ x ∈ Z) = sGt.filter fun Z ↦ x ∈ Z := by
        intro x _
        ext Z
        simp [sGt, and_assoc]
      rw [Finset.sum_congr rfl fun x hx ↦ by rw [hfil x hx]]
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun Z _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have h1 : ∑ Z ∈ sNear, ‖ℒ.L Z‖ ≤
        ∑ x ∈ Xr, ∑ Z ∈ Λ.powerset.filter (fun Z ↦ R < setDiam Z ∧ x ∈ Z), ‖ℒ.L Z‖ := by
      rw [hswap]
      calc ∑ Z ∈ sNear, ‖ℒ.L Z‖
          ≤ ∑ Z ∈ sNear, ((Xr.filter fun x ↦ x ∈ Z).card : ℝ) * ‖ℒ.L Z‖ := by
            refine Finset.sum_le_sum fun Z hZ ↦ ?_
            have hnotdisj : ¬ Disjoint Z Xr := (Finset.mem_filter.mp hZ).2
            rw [Finset.not_disjoint_iff] at hnotdisj
            obtain ⟨x, hxZ, hxXr⟩ := hnotdisj
            have hcard : (1 : ℝ) ≤ ((Xr.filter fun x ↦ x ∈ Z).card : ℝ) := by
              exact_mod_cast Finset.one_le_card.mpr ⟨x, Finset.mem_filter.mpr ⟨hxXr, hxZ⟩⟩
            simpa using mul_le_mul_of_nonneg_right hcard (norm_nonneg (ℒ.L Z))
        _ ≤ ∑ Z ∈ sGt, ((Xr.filter fun x ↦ x ∈ Z).card : ℝ) * ‖ℒ.L Z‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by
              positivity
    calc ∑ Z ∈ sNear, ‖ℒ.L Z‖
        ≤ ∑ x ∈ Xr, ∑ Z ∈ Λ.powerset.filter (fun Z ↦ R < setDiam Z ∧ x ∈ Z), ‖ℒ.L Z‖ := h1
      _ ≤ ∑ _x ∈ Xr, (fNormInteraction ℒ F * tailDecay (Γ := Γ) F (R / 2)) :=
            Finset.sum_le_sum fun x _ ↦ sum_diam_gt_containing_le hF hfin Λ hR.le x
      _ = fNormInteraction ℒ F * tailDecay (Γ := Γ) F (R / 2) * (Xr.card : ℝ) := by
            simp [mul_comm]
  have hfar_sum :
      ∑ Z ∈ sGt.filter (fun Z ↦ Disjoint Z Xr), ‖ℒ.L Z‖ * ∑ x ∈ X, ∑ z ∈ Z, F (dist x z) ≤
        fNormInteraction ℒ F * tailDecay (Γ := Γ) F (R / 2) *
          ∑ x ∈ X, ∑ z ∈ Λ \ Xr, F (dist x z) := by
    let sFar := sGt.filter fun Z ↦ Disjoint Z Xr
    have hrearr :
        (∑ Z ∈ sFar, ‖ℒ.L Z‖ * ∑ x ∈ X, ∑ z ∈ Z, F (dist x z)) =
          ∑ x ∈ X, ∑ Z ∈ sFar, ∑ z ∈ Z, ‖ℒ.L Z‖ * F (dist x z) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [hrearr, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    have hswap :
        (∑ Z ∈ sFar, ∑ z ∈ Z, ‖ℒ.L Z‖ * F (dist x z)) =
          ∑ z ∈ Λ \ Xr, F (dist x z) * ∑ Z ∈ sFar.filter (fun Z ↦ z ∈ Z), ‖ℒ.L Z‖ := by
      have hsub_sdiff : ∀ Z ∈ sFar, Z ⊆ Λ \ Xr := fun Z hZ ↦ by
        rcases Finset.mem_filter.mp hZ with ⟨hZgt, hdisj⟩
        have hZΛ : Z ⊆ Λ := Finset.mem_powerset.mp (Finset.mem_filter.mp hZgt).1
        exact Finset.subset_sdiff.mpr ⟨hZΛ, hdisj⟩
      have h1 : (∑ Z ∈ sFar, ∑ z ∈ Z, ‖ℒ.L Z‖ * F (dist x z)) =
          ∑ Z ∈ sFar, ∑ z ∈ Λ \ Xr, if z ∈ Z then ‖ℒ.L Z‖ * F (dist x z) else 0 := by
        refine Finset.sum_congr rfl fun Z hZ ↦ ?_
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr (hsub_sdiff Z hZ)]
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_filter (s := sFar) (p := fun Z ↦ z ∈ Z)]
      refine Finset.sum_congr rfl fun Z _ ↦ ?_
      split_ifs <;> ring
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ ↦ ?_
    have hsub_fil : sFar.filter (fun Z ↦ z ∈ Z) ⊆
        Λ.powerset.filter fun Z ↦ R < setDiam Z ∧ z ∈ Z := by
      intro Z hZ
      rcases Finset.mem_filter.mp hZ with ⟨hZfar, hzZ⟩
      rcases Finset.mem_filter.mp (Finset.mem_filter.mp hZfar).1 with ⟨hZpow, hdiam⟩
      exact Finset.mem_filter.mpr ⟨hZpow, hdiam, hzZ⟩
    have hZle : ∑ Z ∈ sFar.filter (fun Z ↦ z ∈ Z), ‖ℒ.L Z‖ ≤
        fNormInteraction ℒ F * tailDecay (Γ := Γ) F (R / 2) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub_fil fun _ _ _ ↦ norm_nonneg _).trans
        (sum_diam_gt_containing_le hF hfin Λ hR.le z)
    calc F (dist x z) * ∑ Z ∈ sFar.filter (fun Z ↦ z ∈ Z), ‖ℒ.L Z‖
        ≤ F (dist x z) * (fNormInteraction ℒ F * tailDecay (Γ := Γ) F (R / 2)) :=
          mul_le_mul_of_nonneg_left hZle (hF.pos dist_nonneg).le
      _ = fNormInteraction ℒ F * tailDecay (Γ := Γ) F (R / 2) * F (dist x z) := by ring
  have hpointwise : ∀ u ∈ Set.Ioc (0 : ℝ) t,
      ‖qdsSubSemigroup ℒ Λ s₁ (t - u)
          ((subGen ℒ Λ s₁ - subGen ℒ Λ s₂) (qdsSubSemigroup ℒ Λ s₂ u (localInclusion hX A)))‖ ≤
        g u := by
    intro u hu
    have hu0 : 0 ≤ u := hu.1.le
    have htu : 0 ≤ t - u := sub_nonneg.mpr hu.2
    have h1 :
        ‖qdsSubSemigroup ℒ Λ s₁ (t - u)
            ((subGen ℒ Λ s₁ - subGen ℒ Λ s₂) (qdsSubSemigroup ℒ Λ s₂ u (localInclusion hX A)))‖ ≤
          ∑ Z ∈ sGt, if h : Z ⊆ Λ then
            ‖extendMap h (ℒ.L Z) (qdsApproxSemigroup ℒ Λ R u (localInclusion hX A))‖ else 0 := by
      refine (norm_qdsSubSemigroup_apply_le ℒ Λ s₁ htu _).trans ?_
      simpa only [hsdiff, qdsApproxSemigroup_def] using
        norm_subGen_diff_apply_le ℒ hs₂_sub (qdsSubSemigroup ℒ Λ s₂ u (localInclusion hX A))
    rw [← Finset.sum_filter_add_sum_filter_not sGt (fun Z ↦ Disjoint Z Xr)] at h1
    have hnear_u :
        (∑ Z ∈ sGt.filter (fun Z ↦ ¬ Disjoint Z Xr), if h : Z ⊆ Λ then
            ‖extendMap h (ℒ.L Z) (qdsApproxSemigroup ℒ Λ R u (localInclusion hX A))‖ else 0) ≤
          M₁ := by
      calc (∑ Z ∈ sGt.filter (fun Z ↦ ¬ Disjoint Z Xr), if h : Z ⊆ Λ then
              ‖extendMap h (ℒ.L Z) (qdsApproxSemigroup ℒ Λ R u (localInclusion hX A))‖ else 0)
          ≤ ∑ Z ∈ sGt.filter (fun Z ↦ ¬ Disjoint Z Xr), ‖A‖ * ‖ℒ.L Z‖ := by
            refine Finset.sum_le_sum fun Z _ ↦ ?_
            split_ifs with hZ
            · calc ‖extendMap hZ (ℒ.L Z) (qdsApproxSemigroup ℒ Λ R u (localInclusion hX A))‖
                  ≤ ‖ℒ.L Z‖ * ‖qdsApproxSemigroup ℒ Λ R u (localInclusion hX A)‖ :=
                      norm_extendMap_apply_le hZ (ℒ.L Z) _
                _ ≤ ‖ℒ.L Z‖ * ‖localInclusion hX A‖ :=
                      mul_le_mul_of_nonneg_left (norm_qdsApproxSemigroup_apply_le ℒ Λ R hu0 _)
                        (norm_nonneg _)
                _ ≤ ‖ℒ.L Z‖ * ‖A‖ :=
                      mul_le_mul_of_nonneg_left (norm_localInclusion_le hX A) (norm_nonneg _)
                _ = ‖A‖ * ‖ℒ.L Z‖ := mul_comm _ _
            · positivity
        _ = ‖A‖ * ∑ Z ∈ sGt.filter (fun Z ↦ ¬ Disjoint Z Xr), ‖ℒ.L Z‖ := by rw [Finset.mul_sum]
        _ ≤ ‖A‖ * (fNormInteraction ℒ F * tailDecay (Γ := Γ) F (R / 2) * (Xr.card : ℝ)) :=
              mul_le_mul_of_nonneg_left hnear_sum (norm_nonneg A)
        _ = M₁ := by dsimp [M₁]; ring
    have hfar_u :
        (∑ Z ∈ sGt.filter (fun Z ↦ Disjoint Z Xr), if h : Z ⊆ Λ then
            ‖extendMap h (ℒ.L Z) (qdsApproxSemigroup ℒ Λ R u (localInclusion hX A))‖ else 0) ≤
          M₂ * expTail (v * u) (r / R) := by
      calc (∑ Z ∈ sGt.filter (fun Z ↦ Disjoint Z Xr), if h : Z ⊆ Λ then
              ‖extendMap h (ℒ.L Z) (qdsApproxSemigroup ℒ Λ R u (localInclusion hX A))‖ else 0)
          ≤ ∑ Z ∈ sGt.filter (fun Z ↦ Disjoint Z Xr),
              (‖A‖ / convConst (Γ := Γ) F * expTail (v * u) (r / R)) *
                (‖ℒ.L Z‖ * ∑ x ∈ X, ∑ z ∈ Z, F (dist x z)) := by
            refine Finset.sum_le_sum fun Z hZ ↦ ?_
            rcases Finset.mem_filter.mp hZ with ⟨hZgt, hdisjZ⟩
            rcases Finset.mem_filter.mp hZgt with ⟨hZpow, hdiam⟩
            have hZΛ : Z ⊆ Λ := Finset.mem_powerset.mp hZpow
            simp only [hZΛ, ↓reduceDIte]
            have hdisjXZ : Disjoint X Z :=
              (hdisjZ.mono_right (subset_localInflation hX hr)).symm
            have hZne : Z.Nonempty := by
              by_contra hZe
              rw [Finset.not_nonempty_iff_eq_empty.mp hZe] at hdiam
              simp [setDiam_def] at hdiam
              linarith
            have hr_lt : r < setDist X Z :=
              r_lt_setDist_of_disjoint_localInflation hZΛ hZne hXne' hdisjZ
            have htail : expTail (v * u) (setDist X Z / R) ≤ expTail (v * u) (r / R) :=
              expTail_antitone_right (mul_nonneg hv_pos.le hu0)
                (div_le_div_of_nonneg_right hr_lt.le hR.le)
            have happ := thm_appLRB hF hfin hdisjXZ hX hZΛ A (ℒ.L Z) (ℒ.isCBZero Z) hu0 hR
            have hsum_nn : 0 ≤ ∑ x ∈ X, ∑ z ∈ Z, F (dist x z) :=
              Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ (hF.pos dist_nonneg).le
            calc ‖extendMap hZΛ (ℒ.L Z) (qdsApproxSemigroup ℒ Λ R u (localInclusion hX A))‖
                ≤ ‖ℒ.L Z‖ * ‖A‖ / convConst (Γ := Γ) F *
                    expTail (v * u) (setDist X Z / R) *
                    ∑ x ∈ X, ∑ z ∈ Z, F (dist x z) := happ
              _ ≤ ‖ℒ.L Z‖ * ‖A‖ / convConst (Γ := Γ) F *
                    expTail (v * u) (r / R) *
                    ∑ x ∈ X, ∑ z ∈ Z, F (dist x z) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left htail
                      (div_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg A)) hCF_pos.le))
                    hsum_nn
              _ = (‖A‖ / convConst (Γ := Γ) F * expTail (v * u) (r / R)) *
                    (‖ℒ.L Z‖ * ∑ x ∈ X, ∑ z ∈ Z, F (dist x z)) := by ring
        _ = (‖A‖ / convConst (Γ := Γ) F * expTail (v * u) (r / R)) *
              ∑ Z ∈ sGt.filter (fun Z ↦ Disjoint Z Xr),
                ‖ℒ.L Z‖ * ∑ x ∈ X, ∑ z ∈ Z, F (dist x z) := by rw [← Finset.mul_sum]
        _ ≤ (‖A‖ / convConst (Γ := Γ) F * expTail (v * u) (r / R)) *
              (fNormInteraction ℒ F * tailDecay (Γ := Γ) F (R / 2) *
                ∑ x ∈ X, ∑ z ∈ Λ \ Xr, F (dist x z)) :=
            mul_le_mul_of_nonneg_left hfar_sum
              (mul_nonneg (div_nonneg (norm_nonneg A) hCF_pos.le)
                (expTail_nonneg (mul_nonneg hv_pos.le hu0) _))
        _ = M₂ * expTail (v * u) (r / R) := by dsimp [M₂]; ring
    exact h1.trans (by linarith)
  have hg_cont : Continuous g :=
    continuous_const.add (continuous_const.mul (continuous_expTail_mul v (r / R)))
  have hg_int : IntervalIntegrable g volume 0 t := hg_cont.intervalIntegrable 0 t
  have hint_eq : (∫ u in (0 : ℝ)..t, g u) =
      ‖A‖ * fNormInteraction ℒ F * tailDecay (Γ := Γ) F (R / 2) *
        (t * (Xr.card : ℝ) +
          expTail (v * t) (1 + r / R) / (v * convConst (Γ := Γ) F) *
            ∑ x ∈ X, ∑ y ∈ Λ \ Xr, F (dist x y)) := by
    have h1 : IntervalIntegrable (fun _ : ℝ ↦ M₁) volume 0 t :=
      continuous_const.intervalIntegrable 0 t
    have h2 : IntervalIntegrable (fun u : ℝ ↦ M₂ * expTail (v * u) (r / R)) volume 0 t :=
      (continuous_const.mul (continuous_expTail_mul v (r / R))).intervalIntegrable 0 t
    dsimp [g]
    rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, intervalIntegral.integral_const_mul,
      integral_expTail_eq hv_pos (div_nonneg hr hR.le), add_comm (r / R) 1]
    dsimp [M₁, M₂]
    field_simp [hv_pos.ne', hCF_pos.ne']
  rw [qdsSemigroup_def, qdsApproxSemigroup_def,
    qdsSubSemigroup_sub_eq_integral ℒ Λ s₁ s₂ t (localInclusion hX A)]
  calc ‖∫ u in (0 : ℝ)..t,
          qdsSubSemigroup ℒ Λ s₁ (t - u)
            ((subGen ℒ Λ s₁ - subGen ℒ Λ s₂)
              (qdsSubSemigroup ℒ Λ s₂ u (localInclusion hX A)))‖
      ≤ ∫ u in (0 : ℝ)..t, g u :=
        intervalIntegral.norm_integral_le_of_norm_le ht
          (Filter.Eventually.of_forall hpointwise) hg_int
    _ = ‖A‖ * fNormInteraction ℒ F * tailDecay (Γ := Γ) F (R / 2) *
          (t * (Xr.card : ℝ) +
            expTail (v * t) (1 + r / R) / (v * convConst (Γ := Γ) F) *
              ∑ x ∈ X, ∑ y ∈ Λ \ Xr, F (dist x y)) := hint_eq

/-- Variant of `thm_dyn_diff` stated with the global `r`-inflation `inflationFinset hF X r`. -/
theorem thm_dyn_diff_inflationFinset {Γ : Type*} [MetricSpace Γ] [Countable Γ] [DecidableEq Γ]
    {S : Γ → Type*} [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]
    {F : ℝ → ℝ} (hF : IsFFunction (Γ := Γ) F)
    {ℒ : DissipativeInteraction S} (hfin : HasFiniteFNorm ℒ F)
    {X Λ : Finset Γ} (hX : X ⊆ Λ) (A : LocalAlg S X)
    {t r R : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) (hR : 0 < R) :
    let v : ℝ := fNormInteraction ℒ F * convConst (Γ := Γ) F
    let Xr : Finset Γ := inflationFinset hF X r
    ‖qdsSemigroup ℒ Λ t (localInclusion hX A) -
        qdsApproxSemigroup ℒ Λ R t (localInclusion hX A)‖ ≤
      ‖A‖ * fNormInteraction ℒ F * tailDecay (Γ := Γ) F (R / 2) *
        (t * (Xr.card : ℝ) +
          expTail (v * t) (1 + r / R) / (v * convConst (Γ := Γ) F) *
            ∑ x ∈ X, ∑ y ∈ Λ \ Xr, F (dist x y)) := by
  intro v Xr
  have hcard : ((localInflation Λ X r).card : ℝ) ≤ (Xr.card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card (localInflation_subset_inflationFinset hF Λ X r))
  have hsdiff : Λ \ localInflation Λ X r = Λ \ Xr := by
    ext y
    simp only [Finset.mem_sdiff, mem_localInflation, mem_inflationFinset, Xr]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun hex ↦ h2 ⟨h1, hex⟩⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, fun ⟨_, hex⟩ ↦ h2 hex⟩⟩
  refine (thm_dyn_diff hF hfin hX A ht hr hR).trans ?_
  rw [hsdiff]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hcard ht) le_rfl)
    (mul_nonneg (mul_nonneg (norm_nonneg A) (fNormInteraction_nonneg ℒ F)) (tailDecay_nonneg hF _))

end DynamicsDifference

/-! ### 3. `thm:gen_LRB`: General long-range Lieb–Robinson bound (`(590)-(591)`) -/

section GeneralLRB

/-- General long-range Lieb–Robinson bound (`thm:gen_LRB`, `(590)-(591)`): for a dissipative
interaction `ℒ` with finite `F`-norm on `(Γ, d)`, disjoint `X, Y ⊆ Λ`, `A ∈ LocalAlg S X`,
`K ∈ CB_0(Y)`, `t ≥ 0`, `r ≥ 0`, and `R > 0`, the full dynamics `T_t^Λ` is bounded by the
finite-range approximation `T_t^{Λ, R}` plus the dynamics-difference remainder from
`thm_dyn_diff` multiplied by `‖K‖_{cb}`. -/
theorem thm_gen_LRB {Γ : Type*} [MetricSpace Γ] [Countable Γ] [DecidableEq Γ]
    {S : Γ → Type*} [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]
    {F : ℝ → ℝ} (hF : IsFFunction (Γ := Γ) F)
    {ℒ : DissipativeInteraction S} (hfin : HasFiniteFNorm ℒ F)
    {X Y Λ : Finset Γ} (_hdisj : Disjoint X Y) (hX : X ⊆ Λ) (hY : Y ⊆ Λ)
    (A : LocalAlg S X) (K : CompletelyBoundedMap ℂ (LocalAlg S Y) (LocalAlg S Y))
    (_hK : IsCBZero K) {t r R : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) (hR : 0 < R) :
    let v : ℝ := fNormInteraction ℒ F * convConst (Γ := Γ) F
    let Xr : Finset Γ := localInflation Λ X r
    ‖extendMap hY K (qdsSemigroup ℒ Λ t (localInclusion hX A))‖ ≤
      ‖extendMap hY K (qdsApproxSemigroup ℒ Λ R t (localInclusion hX A))‖ +
      ‖K‖ * ‖A‖ * fNormInteraction ℒ F * tailDecay (Γ := Γ) F (R / 2) *
        (t * (Xr.card : ℝ) +
          expTail (v * t) (1 + r / R) / (v * convConst (Γ := Γ) F) *
            ∑ x ∈ X, ∑ y ∈ Λ \ Xr, F (dist x y)) := by
  intro v Xr
  have hsplit : qdsSemigroup ℒ Λ t (localInclusion hX A) =
      qdsApproxSemigroup ℒ Λ R t (localInclusion hX A) +
        (qdsSemigroup ℒ Λ t (localInclusion hX A) -
          qdsApproxSemigroup ℒ Λ R t (localInclusion hX A)) := by abel
  calc ‖extendMap hY K (qdsSemigroup ℒ Λ t (localInclusion hX A))‖
      = ‖extendMap hY K (qdsApproxSemigroup ℒ Λ R t (localInclusion hX A)) +
          extendMap hY K (qdsSemigroup ℒ Λ t (localInclusion hX A) -
            qdsApproxSemigroup ℒ Λ R t (localInclusion hX A))‖ := by
          rw [← map_add, ← hsplit]
    _ ≤ ‖extendMap hY K (qdsApproxSemigroup ℒ Λ R t (localInclusion hX A))‖ +
          ‖extendMap hY K (qdsSemigroup ℒ Λ t (localInclusion hX A) -
            qdsApproxSemigroup ℒ Λ R t (localInclusion hX A))‖ := norm_add_le _ _
    _ ≤ ‖extendMap hY K (qdsApproxSemigroup ℒ Λ R t (localInclusion hX A))‖ +
          ‖K‖ * ‖qdsSemigroup ℒ Λ t (localInclusion hX A) -
            qdsApproxSemigroup ℒ Λ R t (localInclusion hX A)‖ :=
        add_le_add le_rfl (norm_extendMap_apply_le hY K _)
    _ ≤ ‖extendMap hY K (qdsApproxSemigroup ℒ Λ R t (localInclusion hX A))‖ +
          ‖K‖ * (‖A‖ * fNormInteraction ℒ F * tailDecay (Γ := Γ) F (R / 2) *
            (t * (Xr.card : ℝ) +
              expTail (v * t) (1 + r / R) / (v * convConst (Γ := Γ) F) *
                ∑ x ∈ X, ∑ y ∈ Λ \ Xr, F (dist x y))) :=
        add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (thm_dyn_diff hF hfin hX A ht hr hR) (norm_nonneg K))
    _ = ‖extendMap hY K (qdsApproxSemigroup ℒ Λ R t (localInclusion hX A))‖ +
          ‖K‖ * ‖A‖ * fNormInteraction ℒ F * tailDecay (Γ := Γ) F (R / 2) *
            (t * (Xr.card : ℝ) +
              expTail (v * t) (1 + r / R) / (v * convConst (Γ := Γ) F) *
                ∑ x ∈ X, ∑ y ∈ Λ \ Xr, F (dist x y)) := by ring

end GeneralLRB

/-! ### 4. `thm:poly_dec_lrb`: Power-law Lieb–Robinson bound (`(635)-(639)`) -/

section PowerLawLRB

/-- Sharp tail decay bound for `powerLawF α` without flooring `r`:
`tailDecay (powerLawF α) r ≤ κ * C_ε / (1 + r)^α_ε` for all `r ≥ 0`. -/
lemma tailDecay_powerLaw_le_exact {Γ : Type*} [MetricSpace Γ] [Countable Γ]
    {κ ν α ε : ℝ} (hreg : IsNuRegular Γ κ ν)
    (hε0 : 0 < ε) (hε1 : ε < α - 2 * ν - 1) {r : ℝ} (hr : 0 ≤ r) :
    let αε : ℝ := α - ν - 1 - ε
    tailDecay (Γ := Γ) (powerLawF α) r ≤ κ * cEpsilon ε / (1 + r) ^ αε := by
  intro αε
  rcases isEmpty_or_nonempty Γ with hempty | hne
  · have hzero : tailDecay (Γ := Γ) (powerLawF α) r = 0 := by
      rw [tailDecay_def]
      simp
    rw [hzero]
    exact div_nonneg (mul_nonneg hreg.kappa_pos.le (cEpsilon_pos hε0).le)
      (Real.rpow_nonneg (by linarith) _)
  have hF : IsFFunction (Γ := Γ) (powerLawF α) :=
    isFFunction_powerLaw_of_isNuRegular hreg (by linarith [hreg.nu_pos, hε0, hε1])
  rw [tailDecay_def]
  refine @ciSup_le _ _ _ hne _ _ fun x ↦ ?_
  refine (summable_tail hF x r).tsum_le_of_sum_le fun S ↦ ?_
  rw [← Finset.sum_filter]
  refine sum_powerLaw_le_of_dist_ge hreg hε0 hε1 hr ?_ ?_
  · intro hx
    have hlt := (Finset.mem_filter.mp hx).2
    simp only [dist_self] at hlt
    linarith
  · intro y hy
    exact (Finset.mem_filter.mp hy).2.le

/-- Cardinality bound for the `r`-inflation inside `Λ` on a `ν`-regular metric space:
`|X(r)_Λ| ≤ |X| * κ * (1 + r)^ν` for all `r ≥ 0`. -/
lemma card_localInflation_le_of_isNuRegular {Γ : Type*} [MetricSpace Γ]
    {κ ν : ℝ} (hreg : IsNuRegular Γ κ ν) (Λ X : Finset Γ) {r : ℝ} (hr : 0 ≤ r) :
    ((localInflation Λ X r).card : ℝ) ≤ (X.card : ℝ) * κ * (1 + r) ^ ν := by
  classical
  have hsub : localInflation Λ X r ⊆ X.biUnion fun x ↦ (hreg.finite_closedBall x r).toFinset := by
    intro y hy
    rcases mem_localInflation.mp hy with ⟨_, x, hxX, hxy⟩
    exact Finset.mem_biUnion.mpr ⟨x, hxX,
      (Set.Finite.mem_toFinset _).mpr (Metric.mem_closedBall.mpr hxy)⟩
  have hcard : (localInflation Λ X r).card ≤
      ∑ x ∈ X, (hreg.finite_closedBall x r).toFinset.card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc ((localInflation Λ X r).card : ℝ)
      ≤ ∑ x ∈ X, ((hreg.finite_closedBall x r).toFinset.card : ℝ) := by
          exact_mod_cast hcard
    _ ≤ ∑ _x ∈ X, (κ * (1 + r) ^ ν) :=
          Finset.sum_le_sum fun x _ ↦ hreg.card_closedBall_le x hr
    _ = (X.card : ℝ) * κ * (1 + r) ^ ν := by simp [mul_assoc]

/-- Power-law Lieb–Robinson bound (`thm:poly_dec_lrb`, `(635)` with the explicit constant from
proof display `(696)`): on a `ν`-regular metric space `(Γ, d)`, for `F(r) = (1 + r)^(-α)` with
`α > 2ν + 1`, `0 < ε < α - 2ν - 1`, `α_ε = α - ν - 1 - ε`, `0 < δ < 1` with
`(1 - δ) α_ε > ν`, and `‖ℒ‖_F < ∞`, whenever `d(X, Y) ≥ 1` and `0 ≤ e v t ≤ d(X, Y)^δ`,
`‖(K ⊗ id)(T_t^Λ(A))‖ ≤ C ‖K‖_{cb} ‖A‖ |X| t / (1 + d(X, Y))^((1 - δ) α_ε - ν)`. -/
theorem thm_poly_dec_lrb_explicit {Γ : Type*} [MetricSpace Γ] [Countable Γ] [DecidableEq Γ]
    {S : Γ → Type*} [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]
    {κ ν α ε δ : ℝ} (hreg : IsNuRegular Γ κ ν)
    (_hα : 2 * ν + 1 < α) (hε0 : 0 < ε) (hε1 : ε < α - 2 * ν - 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (_hδα : ν < (1 - δ) * (α - ν - 1 - ε))
    {ℒ : DissipativeInteraction S} (hfin : HasFiniteFNorm ℒ (powerLawF α))
    {X Y Λ : Finset Γ} (hdisj : Disjoint X Y) (hX : X ⊆ Λ) (hY : Y ⊆ Λ)
    (A : LocalAlg S X) (K : CompletelyBoundedMap ℂ (LocalAlg S Y) (LocalAlg S Y))
    (hK : IsCBZero K) {t : ℝ} (hd : 1 ≤ setDist X Y) (ht0 : 0 ≤ t)
    (ht : Real.exp 1 *
        (fNormInteraction ℒ (powerLawF α) * convConst (Γ := Γ) (powerLawF α)) * t ≤
      setDist X Y ^ δ) :
    let F : ℝ → ℝ := powerLawF α
    let αε : ℝ := α - ν - 1 - ε
    let CF : ℝ := convConst (Γ := Γ) F
    let C : ℝ := κ * cEpsilon ε * fNormInteraction ℒ F *
      (Real.exp 1 + κ * 2 ^ (2 * αε) * 2 ^ (1 - δ) * ((cEpsilon ε + CF) / CF))
    ‖extendMap hY K (qdsSemigroup ℒ Λ t (localInclusion hX A))‖ ≤
      C * ‖K‖ * ‖A‖ * (X.card : ℝ) * (t / (1 + setDist X Y) ^ ((1 - δ) * αε - ν)) := by
  intro F αε CF C
  by_cases hXne : X.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hXne; subst hXne
    rw [qdsSemigroup_def, extendMap_qdsSubSemigroup_empty_left ℒ Λ _ t hX hY A K hK, norm_zero]
    simp
  obtain ⟨x₀, hx₀⟩ := hXne
  have : Nonempty Γ := ⟨x₀⟩
  have hF : IsFFunction (Γ := Γ) F :=
    isFFunction_powerLaw_of_isNuRegular hreg (by linarith [hreg.nu_pos, hε0, hε1])
  have hCF_pos : 0 < CF := convConst_pos hF
  have hcε_pos : 0 < cEpsilon ε := cEpsilon_pos hε0
  have hC_nn : 0 ≤ C := by
    dsimp [C]
    have hL0 : 0 ≤ fNormInteraction ℒ F := fNormInteraction_nonneg ℒ F
    have hκ0 : 0 ≤ κ := hreg.kappa_pos.le
    positivity
  by_cases hYne : Y.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hYne; subst hYne
    rw [extendMap_empty_right hY K hK, norm_zero]
    have hden : 0 < (1 + setDist X ∅) ^ ((1 - δ) * αε - ν) :=
      Real.rpow_pos_of_pos (by linarith [setDist_nonneg X ∅]) _
    positivity
  rcases eq_or_lt_of_le (fNormInteraction_nonneg ℒ F) with hL0 | hLpos
  · have hnvz := thm_NVZ_LRB hF hfin hdisj hX hY A K hK ht0
    rw [← hL0, zero_mul, zero_mul, Real.exp_zero, sub_self, mul_zero, zero_mul] at hnvz
    have hden : 0 < (1 + setDist X Y) ^ ((1 - δ) * αε - ν) :=
      Real.rpow_pos_of_pos (by linarith) _
    exact hnvz.trans (by positivity)
  let d : ℝ := setDist X Y
  let v : ℝ := fNormInteraction ℒ F * CF
  let R : ℝ := d ^ (1 - δ)
  let r : ℝ := d
  let Xr : Finset Γ := localInflation Λ X r
  let M : ℝ := ‖K‖ * ‖A‖ * (X.card : ℝ) * fNormInteraction ℒ F * κ * cEpsilon ε
  have hd_pos : 0 < d := by linarith
  have h1d_pos : 0 < 1 + d := by linarith
  have h1d_ge1 : 1 ≤ 1 + d := by linarith
  have hαε_pos : 0 < αε := by dsimp [αε]; linarith [hreg.nu_pos, hε1]
  have h1δ_pos : 0 < 1 - δ := by linarith
  have hv_pos : 0 < v := mul_pos hLpos hCF_pos
  have hR_pos : 0 < R := Real.rpow_pos_of_pos hd_pos (1 - δ)
  have hr_nn : 0 ≤ r := hd_pos.le
  have hM_nn : 0 ≤ M := by
    dsimp [M]
    have hκ0 : 0 ≤ κ := hreg.kappa_pos.le
    positivity
  have hdR_eq : d / R = d ^ δ := by
    calc d / R
        = d ^ (1 : ℝ) / d ^ (1 - δ) := by dsimp [R]; rw [Real.rpow_one]
      _ = d ^ (1 - (1 - δ)) := (Real.rpow_sub hd_pos 1 (1 - δ)).symm
      _ = d ^ δ := by congr 1; ring
  have hexp_le_one : Real.exp (-d / R) * Real.exp (Real.exp 1 * v * t) ≤ 1 := by
    rw [← Real.exp_add, neg_div, hdR_eq]
    exact Real.exp_le_one_iff.mpr (by linarith [ht])
  have hG_bound : tailDecay (Γ := Γ) F (R / 2) ≤
      κ * cEpsilon ε * 2 ^ (2 * αε) * 2 ^ (1 - δ) / (1 + d) ^ ((1 - δ) * αε) := by
    have hG1 := tailDecay_powerLaw_le_exact hreg hε0 hε1 (by linarith : 0 ≤ R / 2)
    have h1R : 1 + R ≤ 2 * (1 + R / 2) := by linarith
    have hpow1 : (1 + R) ^ αε ≤ 2 ^ (2 * αε) * (1 + R / 2) ^ αε := by
      calc (1 + R) ^ αε
          ≤ (2 * (1 + R / 2)) ^ αε := Real.rpow_le_rpow (by linarith) h1R hαε_pos.le
        _ = 2 ^ αε * (1 + R / 2) ^ αε := Real.mul_rpow zero_le_two (by linarith)
        _ ≤ 2 ^ (2 * αε) * (1 + R / 2) ^ αε :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
              (Real.rpow_nonneg (by linarith) _)
    have hpow2 : (1 + d) ^ ((1 - δ) * αε) ≤ (1 + R) ^ αε := by
      rw [Real.rpow_mul h1d_pos.le]
      exact Real.rpow_le_rpow (Real.rpow_nonneg h1d_pos.le _)
        (one_add_rpow_le_one_add_rpow hd_pos.le (by linarith)) hαε_pos.le
    have h2δ : (1 : ℝ) ≤ 2 ^ (1 - δ) := Real.one_le_rpow (by norm_num) h1δ_pos.le
    have hden_le : (1 + d) ^ ((1 - δ) * αε) ≤
        2 ^ (2 * αε) * 2 ^ (1 - δ) * (1 + R / 2) ^ αε := by
      calc (1 + d) ^ ((1 - δ) * αε)
          ≤ (1 + R) ^ αε := hpow2
        _ ≤ 2 ^ (2 * αε) * (1 + R / 2) ^ αε := hpow1
        _ ≤ 2 ^ (2 * αε) * 2 ^ (1 - δ) * (1 + R / 2) ^ αε := by
            have hnn : 0 ≤ 2 ^ (2 * αε) * (1 + R / 2) ^ αε := by positivity
            calc 2 ^ (2 * αε) * (1 + R / 2) ^ αε
                = 2 ^ (2 * αε) * 1 * (1 + R / 2) ^ αε := by ring
              _ ≤ 2 ^ (2 * αε) * 2 ^ (1 - δ) * (1 + R / 2) ^ αε := by
                  gcongr
    have hfrac : 1 / (1 + R / 2) ^ αε ≤
        2 ^ (2 * αε) * 2 ^ (1 - δ) / (1 + d) ^ ((1 - δ) * αε) := by
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _)
        (Real.rpow_pos_of_pos h1d_pos _)]
      linarith
    calc tailDecay (Γ := Γ) F (R / 2)
        ≤ κ * cEpsilon ε / (1 + R / 2) ^ αε := hG1
      _ = κ * cEpsilon ε * (1 / (1 + R / 2) ^ αε) := by ring
      _ ≤ κ * cEpsilon ε * (2 ^ (2 * αε) * 2 ^ (1 - δ) / (1 + d) ^ ((1 - δ) * αε)) :=
          mul_le_mul_of_nonneg_left hfrac (mul_nonneg hreg.kappa_pos.le hcε_pos.le)
      _ = κ * cEpsilon ε * 2 ^ (2 * αε) * 2 ^ (1 - δ) / (1 + d) ^ ((1 - δ) * αε) := by ring
  have hterm1 : ‖extendMap hY K (qdsApproxSemigroup ℒ Λ R t (localInclusion hX A))‖ ≤
      M * Real.exp 1 * (t / (1 + d) ^ ((1 - δ) * αε - ν)) := by
    have happ := thm_appLRB hF hfin hdisj hX hY A K hK ht0 hR_pos
    have hE : expTail (v * t) (d / R) ≤ v * t * Real.exp 1 := by
      calc expTail (v * t) (d / R)
          ≤ v * Real.exp (-d / R) * t * Real.exp (Real.exp 1 * v * t + 1) :=
            expTail_le_mul_exp_add_one hd_pos hv_pos.le ht0 hR_pos
        _ = v * t * Real.exp 1 * (Real.exp (-d / R) * Real.exp (Real.exp 1 * v * t)) := by
            rw [Real.exp_add]; ring
        _ ≤ v * t * Real.exp 1 * 1 :=
            mul_le_mul_of_nonneg_left hexp_le_one (by positivity)
        _ = v * t * Real.exp 1 := mul_one _
    have hsum := sum_sum_powerLaw_le hreg hε0 hε1 hdisj
    have hpow_cmp : (1 + d) ^ ((1 - δ) * αε - ν) ≤ (1 + d) ^ αε := by
      refine Real.rpow_le_rpow_of_exponent_le h1d_ge1 ?_
      have : 0 ≤ δ * αε := mul_nonneg hδ0.le hαε_pos.le
      linarith [hreg.nu_pos]
    have hfrac_cmp : t / (1 + d) ^ αε ≤ t / (1 + d) ^ ((1 - δ) * αε - ν) :=
      div_le_div_of_nonneg_left ht0 (Real.rpow_pos_of_pos h1d_pos _) hpow_cmp
    have hsum_nn : 0 ≤ ∑ x ∈ X, ∑ y ∈ Y, F (dist x y) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ (hF.pos dist_nonneg).le
    have hfac_nn : 0 ≤ ‖K‖ * ‖A‖ / CF :=
      div_nonneg (mul_nonneg (norm_nonneg K) (norm_nonneg A)) hCF_pos.le
    calc ‖extendMap hY K (qdsApproxSemigroup ℒ Λ R t (localInclusion hX A))‖
        ≤ ‖K‖ * ‖A‖ / CF * expTail (v * t) (d / R) * ∑ x ∈ X, ∑ y ∈ Y, F (dist x y) := happ
      _ ≤ ‖K‖ * ‖A‖ / CF * (v * t * Real.exp 1) *
            (κ * cEpsilon ε * (X.card : ℝ) / (1 + d) ^ αε) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hE hfac_nn) hsum hsum_nn ?_
          exact mul_nonneg hfac_nn (by positivity)
      _ = M * Real.exp 1 * (t / (1 + d) ^ αε) := by
          dsimp [M, v]
          field_simp [hCF_pos.ne']
      _ ≤ M * Real.exp 1 * (t / (1 + d) ^ ((1 - δ) * αε - ν)) :=
          mul_le_mul_of_nonneg_left hfrac_cmp (mul_nonneg hM_nn (Real.exp_pos 1).le)
  have hterm2 : ‖K‖ * ‖A‖ * fNormInteraction ℒ F * tailDecay (Γ := Γ) F (R / 2) *
        (t * (Xr.card : ℝ)) ≤
      M * (κ * 2 ^ (2 * αε) * 2 ^ (1 - δ)) * (t / (1 + d) ^ ((1 - δ) * αε - ν)) := by
    have hcard : (Xr.card : ℝ) ≤ (X.card : ℝ) * κ * (1 + d) ^ ν :=
      card_localInflation_le_of_isNuRegular hreg Λ X hr_nn
    have hpow_add : (1 + d) ^ ((1 - δ) * αε - ν) * (1 + d) ^ ν = (1 + d) ^ ((1 - δ) * αε) := by
      rw [← Real.rpow_add h1d_pos]
      congr 1; ring
    calc ‖K‖ * ‖A‖ * fNormInteraction ℒ F * tailDecay (Γ := Γ) F (R / 2) * (t * (Xr.card : ℝ))
        ≤ ‖K‖ * ‖A‖ * fNormInteraction ℒ F *
            (κ * cEpsilon ε * 2 ^ (2 * αε) * 2 ^ (1 - δ) / (1 + d) ^ ((1 - δ) * αε)) *
            (t * ((X.card : ℝ) * κ * (1 + d) ^ ν)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hG_bound
            (mul_nonneg (mul_nonneg (norm_nonneg K) (norm_nonneg A)) hLpos.le))
            (mul_le_mul_of_nonneg_left hcard ht0) (mul_nonneg ht0 (Nat.cast_nonneg _)) ?_
          have hκ0 : 0 ≤ κ := hreg.kappa_pos.le
          positivity
      _ = M * (κ * 2 ^ (2 * αε) * 2 ^ (1 - δ)) * (t / (1 + d) ^ ((1 - δ) * αε - ν)) := by
          dsimp [M]
          rw [← hpow_add]
          have h1 : (1 + d) ^ ((1 - δ) * αε - ν) ≠ 0 := (Real.rpow_pos_of_pos h1d_pos _).ne'
          have h2 : (1 + d) ^ ν ≠ 0 := (Real.rpow_pos_of_pos h1d_pos _).ne'
          field_simp [h1, h2]
  have hterm3 : ‖K‖ * ‖A‖ * fNormInteraction ℒ F * tailDecay (Γ := Γ) F (R / 2) *
        (expTail (v * t) (1 + r / R) / (v * CF) * ∑ x ∈ X, ∑ y ∈ Λ \ Xr, F (dist x y)) ≤
      M * (κ * 2 ^ (2 * αε) * 2 ^ (1 - δ) * (cEpsilon ε / CF)) *
        (t / (1 + d) ^ ((1 - δ) * αε - ν)) := by
    have hE2 : expTail (v * t) (1 + r / R) / (v * CF) ≤ t / CF := by
      have hE1 : expTail (v * t) (1 + r / R) ≤ v * t := by
        calc expTail (v * t) (1 + r / R)
            ≤ Real.exp (-r / R) * v * t * Real.exp (Real.exp 1 * v * t) :=
              expTail_one_add_le hr_nn hv_pos.le ht0 hR_pos
          _ = v * t * (Real.exp (-d / R) * Real.exp (Real.exp 1 * v * t)) := by
              dsimp [r]; ring
          _ ≤ v * t * 1 := mul_le_mul_of_nonneg_left hexp_le_one (mul_nonneg hv_pos.le ht0)
          _ = v * t := mul_one _
      calc expTail (v * t) (1 + r / R) / (v * CF)
          ≤ (v * t) / (v * CF) :=
            div_le_div_of_nonneg_right hE1 (mul_nonneg hv_pos.le hCF_pos.le)
        _ = t / CF := by field_simp [hv_pos.ne', hCF_pos.ne']
    have hsum_far : ∑ x ∈ X, ∑ y ∈ Λ \ Xr, F (dist x y) ≤
        κ * cEpsilon ε * (X.card : ℝ) / (1 + d) ^ αε := by
      have h1 : ∀ x ∈ X, ∑ y ∈ Λ \ Xr, F (dist x y) ≤ κ * cEpsilon ε / (1 + d) ^ αε := by
        intro x hx
        refine sum_powerLaw_le_of_dist_ge hreg hε0 hε1 hr_nn ?_ ?_
        · intro hxMem
          exact (Finset.mem_sdiff.mp hxMem).2 (subset_localInflation hX hr_nn hx)
        · intro y hy
          rcases Finset.mem_sdiff.mp hy with ⟨hyΛ, hyNot⟩
          by_contra hlt
          push Not at hlt
          exact hyNot (mem_localInflation.mpr ⟨hyΛ, x, hx, by rw [dist_comm]; exact hlt.le⟩)
      calc ∑ x ∈ X, ∑ y ∈ Λ \ Xr, F (dist x y)
          ≤ ∑ _x ∈ X, (κ * cEpsilon ε / (1 + d) ^ αε) := Finset.sum_le_sum h1
        _ = κ * cEpsilon ε * (X.card : ℝ) / (1 + d) ^ αε := by simp; ring
    have hpow_cmp : (1 + d) ^ ((1 - δ) * αε - ν) ≤ (1 + d) ^ ((1 - δ) * αε) * (1 + d) ^ αε := by
      have h1 : (1 + d) ^ ((1 - δ) * αε - ν) ≤ (1 + d) ^ ((1 - δ) * αε) :=
        Real.rpow_le_rpow_of_exponent_le h1d_ge1 (by linarith [hreg.nu_pos])
      have h2 : (1 : ℝ) ≤ (1 + d) ^ αε := Real.one_le_rpow h1d_ge1 hαε_pos.le
      calc (1 + d) ^ ((1 - δ) * αε - ν)
          ≤ (1 + d) ^ ((1 - δ) * αε) := h1
        _ = (1 + d) ^ ((1 - δ) * αε) * 1 := (mul_one _).symm
        _ ≤ (1 + d) ^ ((1 - δ) * αε) * (1 + d) ^ αε :=
            mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg h1d_pos.le _)
    have hfrac_cmp : t / ((1 + d) ^ ((1 - δ) * αε) * (1 + d) ^ αε) ≤
        t / (1 + d) ^ ((1 - δ) * αε - ν) :=
      div_le_div_of_nonneg_left ht0 (Real.rpow_pos_of_pos h1d_pos _) hpow_cmp
    have hsum_nn : 0 ≤ ∑ x ∈ X, ∑ y ∈ Λ \ Xr, F (dist x y) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ (hF.pos dist_nonneg).le
    have hprod_nn : 0 ≤ expTail (v * t) (1 + r / R) / (v * CF) *
        ∑ x ∈ X, ∑ y ∈ Λ \ Xr, F (dist x y) :=
      mul_nonneg (div_nonneg (expTail_nonneg (mul_nonneg hv_pos.le ht0) _)
        (mul_nonneg hv_pos.le hCF_pos.le)) hsum_nn
    have hκ0 : 0 ≤ κ := hreg.kappa_pos.le
    calc ‖K‖ * ‖A‖ * fNormInteraction ℒ F * tailDecay (Γ := Γ) F (R / 2) *
            (expTail (v * t) (1 + r / R) / (v * CF) * ∑ x ∈ X, ∑ y ∈ Λ \ Xr, F (dist x y))
        ≤ ‖K‖ * ‖A‖ * fNormInteraction ℒ F *
            (κ * cEpsilon ε * 2 ^ (2 * αε) * 2 ^ (1 - δ) / (1 + d) ^ ((1 - δ) * αε)) *
            ((t / CF) * (κ * cEpsilon ε * (X.card : ℝ) / (1 + d) ^ αε)) := by
          refine mul_le_mul
            (mul_le_mul_of_nonneg_left hG_bound
              (mul_nonneg (mul_nonneg (norm_nonneg K) (norm_nonneg A)) hLpos.le))
            (mul_le_mul hE2 hsum_far hsum_nn (div_nonneg ht0 hCF_pos.le))
            hprod_nn (by positivity)
      _ = M * (κ * 2 ^ (2 * αε) * 2 ^ (1 - δ) * (cEpsilon ε / CF)) *
            (t / ((1 + d) ^ ((1 - δ) * αε) * (1 + d) ^ αε)) := by
          dsimp [M]; ring
      _ ≤ M * (κ * 2 ^ (2 * αε) * 2 ^ (1 - δ) * (cEpsilon ε / CF)) *
            (t / (1 + d) ^ ((1 - δ) * αε - ν)) :=
          mul_le_mul_of_nonneg_left hfrac_cmp (by positivity)
  have hgen := thm_gen_LRB hF hfin hdisj hX hY A K hK ht0 hr_nn hR_pos
  calc ‖extendMap hY K (qdsSemigroup ℒ Λ t (localInclusion hX A))‖
      ≤ ‖extendMap hY K (qdsApproxSemigroup ℒ Λ R t (localInclusion hX A))‖ +
          ‖K‖ * ‖A‖ * fNormInteraction ℒ F * tailDecay (Γ := Γ) F (R / 2) *
            (t * (Xr.card : ℝ)) +
          ‖K‖ * ‖A‖ * fNormInteraction ℒ F * tailDecay (Γ := Γ) F (R / 2) *
            (expTail (v * t) (1 + r / R) / (v * CF) *
              ∑ x ∈ X, ∑ y ∈ Λ \ Xr, F (dist x y)) := by
        simpa only [mul_add, add_assoc] using hgen
    _ ≤ M * Real.exp 1 * (t / (1 + d) ^ ((1 - δ) * αε - ν)) +
          M * (κ * 2 ^ (2 * αε) * 2 ^ (1 - δ)) * (t / (1 + d) ^ ((1 - δ) * αε - ν)) +
          M * (κ * 2 ^ (2 * αε) * 2 ^ (1 - δ) * (cEpsilon ε / CF)) *
            (t / (1 + d) ^ ((1 - δ) * αε - ν)) :=
        add_le_add (add_le_add hterm1 hterm2) hterm3
    _ = C * ‖K‖ * ‖A‖ * (X.card : ℝ) * (t / (1 + d) ^ ((1 - δ) * αε - ν)) := by
        dsimp [C, M]
        field_simp [hCF_pos.ne']
        ring

/-- Power-law Lieb–Robinson bound (`thm:poly_dec_lrb`, `(633)-(636)`): existence of a positive
constant `C > 0` yielding polynomial spatial decay `(1 + d(X, Y))^(-((1 - δ) α_ε - ν))` for
all disjoint `X, Y ⊆ Λ`, `A ∈ LocalAlg S X`, `K ∈ CB_0(Y)` whenever `d(X, Y) ≥ 1` and
`0 ≤ e v t ≤ d(X, Y)^δ`. -/
theorem thm_poly_dec_lrb {Γ : Type*} [MetricSpace Γ] [Countable Γ] [DecidableEq Γ]
    {S : Γ → Type*} [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]
    {κ ν α ε δ : ℝ} (hreg : IsNuRegular Γ κ ν)
    (hα : 2 * ν + 1 < α) (hε0 : 0 < ε) (hε1 : ε < α - 2 * ν - 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hδα : ν < (1 - δ) * (α - ν - 1 - ε))
    {ℒ : DissipativeInteraction S} (hfin : HasFiniteFNorm ℒ (powerLawF α)) :
    let F : ℝ → ℝ := powerLawF α
    let αε : ℝ := α - ν - 1 - ε
    ∃ C : ℝ, 0 < C ∧
      ∀ {X Y Λ : Finset Γ} (_hdisj : Disjoint X Y) (hX : X ⊆ Λ) (hY : Y ⊆ Λ)
        (A : LocalAlg S X) (K : CompletelyBoundedMap ℂ (LocalAlg S Y) (LocalAlg S Y))
        (_hK : IsCBZero K) {t : ℝ},
        1 ≤ setDist X Y → 0 ≤ t →
        Real.exp 1 * (fNormInteraction ℒ F * convConst (Γ := Γ) F) * t ≤ setDist X Y ^ δ →
        ‖extendMap hY K (qdsSemigroup ℒ Λ t (localInclusion hX A))‖ ≤
          C * ‖K‖ * ‖A‖ * (X.card : ℝ) * (t / (1 + setDist X Y) ^ ((1 - δ) * αε - ν)) := by
  intro F αε
  rcases isEmpty_or_nonempty Γ with hempty | hne
  · refine ⟨1, zero_lt_one, fun {X Y Λ} _ hX hY A K hK {t} _ _ _ ↦ ?_⟩
    have hXe : X = ∅ := Finset.eq_empty_of_isEmpty X
    subst hXe
    rw [qdsSemigroup_def, extendMap_qdsSubSemigroup_empty_left ℒ Λ _ t hX hY A K hK, norm_zero]
    simp
  have hF : IsFFunction (Γ := Γ) F :=
    isFFunction_powerLaw_of_isNuRegular hreg (by linarith [hreg.nu_pos, hα])
  have hCF_pos : 0 < convConst (Γ := Γ) F := convConst_pos hF
  have hcε_pos : 0 < cEpsilon ε := cEpsilon_pos hε0
  rcases eq_or_lt_of_le (fNormInteraction_nonneg ℒ F) with hL0 | hLpos
  · refine ⟨1, zero_lt_one, fun {X Y Λ} hdisj hX hY A K hK {t} hd ht0 _ ↦ ?_⟩
    have hnvz := thm_NVZ_LRB hF hfin hdisj hX hY A K hK ht0
    rw [← hL0, zero_mul, zero_mul, Real.exp_zero, sub_self, mul_zero, zero_mul] at hnvz
    have hden : 0 < (1 + setDist X Y) ^ ((1 - δ) * αε - ν) :=
      Real.rpow_pos_of_pos (by linarith) _
    exact hnvz.trans (by positivity)
  let CF : ℝ := convConst (Γ := Γ) F
  let C : ℝ := κ * cEpsilon ε * fNormInteraction ℒ F *
    (Real.exp 1 + κ * 2 ^ (2 * αε) * 2 ^ (1 - δ) * ((cEpsilon ε + CF) / CF))
  have hC_pos : 0 < C := by
    dsimp [C]
    have hκ : 0 < κ := hreg.kappa_pos
    positivity
  exact ⟨C, hC_pos, fun {X Y Λ} hdisj hX hY A K hK {t} hd ht0 ht ↦
    thm_poly_dec_lrb_explicit hreg hα hε0 hε1 hδ0 hδ1 hδα hfin hdisj hX hY A K hK hd ht0 ht⟩

end PowerLawLRB

end Papers.arxiv_2404_17577
