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

public import Papers.arxiv_2409_10873.CommutatorEstimate
public import Papers.arxiv_2409_10873.MonotonicityEstimate

/-!
# Differential Recursive Monotonicity Estimates (`thm:RME` and `THMRME`)

This module derives the forward-time (`r > 0`) free and perturbed differential recursive
monotonicity inequalities `IsDifferentialRMEFree` (`thm:RME`, Eq. `(rme)`) and `IsDifferentialRME`
(`THMRME`, Eq. `(RMEproto)`), as well as their time-reversed counterparts for `(-H₀, -V(-·))`, from
the Heisenberg derivative identity (`LinearPMap.hasDerivAt_inner_heisenbergEvol`), the potential
commutator estimate (`norm_commutator_astlo_le`, Lemma 5.5), and the symmetrized commutator bound
(`astlo_commutator_le`, Lemma 3.2), for Jingxuan Zhang, *"Spectral localization estimates for
abstract linear Schrödinger equations"*, `arXiv:2409.10873v1`, in Lean with standard axioms.

## Main declarations

* `hasBoundedFormCommutator_neg`, `isIteratedCommutatorSeq_neg`: sign-reversal stability of bounded
  form commutators `[H₀, φ]` and iterated commutator sequences under `H₀ ↦ -H₀`, `B ↦ -B`.
* `isDifferentialRMEFree_of_sym_commutators`, `isDifferentialRMEFree_of_commutators`: forward-time
  (`r > 0`) free differential RME (`thm:RME`, Eq. `(rme)`) under symmetric-velocity and
  operator-norm bounds.
* `isDifferentialRME_of_sym_commutators`, `isDifferentialRME_of_commutators`: forward-time
  (`r > 0`) perturbed differential RME (`THMRME`, Eq. `(RMEproto)`) under symmetric-velocity and
  operator-norm bounds.
* `isDifferentialRMEFree_neg_of_commutators`, `isDifferentialRME_neg_of_commutators`: backward-time
  differential RMEs obtained via time reversal `(-H₀, -V(-·))`.

## Source correspondence

* Section 2.3.2, Theorem 2.2 (`THMRME`, Eq. `(RMEproto)`, `MVENonLoc7.tex`, lines 724–741).
* Section 3.1, Theorem 3.1 (`thm:RME`, Eq. `(rme)`, `MVENonLoc7.tex`, lines 939–950, 1207–1221).

## Formalization notes

* Theorem 2.2 (`THMRME`, lines 735–739) and Theorem 3.1 (`thm:RME`, lines 942–947) are stated for
  all `t ∈ ℝ`; however `∂_t A_s(t, χ)` reverses sign for `t < 0` and fails to exist at `t = 0`.
  Here the forward-time inequalities hold on `r > 0`, and negative times are handled via time
  reversal (`isDifferentialRME_neg_of_commutators` / `isDifferentialRMEFree_neg_of_commutators`);
  see `ErrataWitnessesRME.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_10873

open Complex Filter Function MeasureTheory Set Topology TauCeti
open scoped InnerProductSpace LinearPMap ContDiff BigOperators Interval

section DifferentialRME

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma heisenbergEvol_add_aux (U : ℝ → ℝ → H →L[ℂ] H) (t s : ℝ) (A B : H →L[ℂ] H) :
    LinearPMap.heisenbergEvol U t s (A + B) =
      LinearPMap.heisenbergEvol U t s A + LinearPMap.heisenbergEvol U t s B := by
  ext z; simp [LinearPMap.heisenbergEvol_apply]

omit [CompleteSpace H] in
private lemma re_inner_le_of_clm_le {A B : H →L[ℂ] H} (hAB : A ≤ B) (x : H) :
    (⟪x, A x⟫_ℂ).re ≤ (⟪x, B x⟫_ℂ).re := by
  have hpos := (ContinuousLinearMap.le_def.mp hAB).re_inner_nonneg_right x
  rw [sub_apply, inner_sub_right, RCLike.re_to_complex, Complex.sub_re] at hpos
  linarith

private lemma re_heisenbergEvol_one_le {U : ℝ → ℝ → H →L[ℂ] H} {r : ℝ} (hU : ‖U r 0‖ ≤ 1)
    (x : H) :
    (⟪x, LinearPMap.heisenbergEvol U r 0 (1 : H →L[ℂ] H) x⟫_ℂ).re ≤ ‖x‖ ^ 2 := by
  have hle := LinearPMap.heisenbergEvol_le_smul_one hU zero_le_one
    (by simp : (1 : H →L[ℂ] H) ≤ ((1 : ℝ) : ℂ) • (1 : H →L[ℂ] H))
  have hre := re_inner_le_of_clm_le hle x
  have hx : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by rw [← RCLike.re_to_complex, inner_self_eq_norm_sq]
  rw [_root_.smul_apply, one_apply_eq_self, inner_smul_right, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, one_mul, hx] at hre
  exact hre

private lemma re_heisenbergEvol_astlo_deriv_bounds_rm (U : ℝ → ℝ → H →L[ℂ] H)
    (hU : ∀ r, ‖U r 0‖ ≤ 1) (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) (c s r : ℝ)
    {δ : ℝ} {η : ℝ → ℝ} (hη : IsAstloCutoff δ η) {M : ℝ} (hM : ∀ y, |deriv η y| ≤ M) (x : H) :
    0 ≤ (⟪x, LinearPMap.heisenbergEvol U r 0
        (astlo φ hφ c s r (deriv η)
          (hη.contDiff.continuous_deriv (by simp)).measurable hη.exists_abs_deriv_le) x⟫_ℂ).re ∧
      (⟪x, LinearPMap.heisenbergEvol U r 0
        (astlo φ hφ c s r (deriv η)
          (hη.contDiff.continuous_deriv (by simp)).measurable hη.exists_abs_deriv_le) x⟫_ℂ).re ≤
        max M 0 * ‖x‖ ^ 2 := by
  refine ⟨(ContinuousLinearMap.nonneg_iff_isPositive.mp
      (LinearPMap.heisenbergEvol_nonneg U r 0
        (astlo_nonneg φ hφ c s r _ _ hη.deriv_nonneg))).re_inner_nonneg_right x, ?_⟩
  have hle := LinearPMap.heisenbergEvol_le_smul_one (hU r) (le_max_right M 0)
    (astlo_le_smul_one φ hφ c s r (hη.contDiff.continuous_deriv (by simp)).measurable
      hη.exists_abs_deriv_le fun y ↦ ((le_abs_self _).trans (hM y)).trans (le_max_left M 0))
  have hre := re_inner_le_of_clm_le hle x
  have hx : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by rw [← RCLike.re_to_complex, inner_self_eq_norm_sq]
  rw [_root_.smul_apply, one_apply_eq_self, inner_smul_right, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, hx] at hre
  exact hre

private lemma exists_isAstloCutoff_deriv_ge_sum {δ : ℝ} (φ : H →ₗ.[ℂ] H)
    (hφ : IsSelfAdjoint φ) (S : Finset ℕ) (ξ : ℕ → ℝ → ℝ) (hξ : ∀ k, IsAstloCutoff δ (ξ k)) :
    ∃ (η : ℝ → ℝ) (hη : IsAstloCutoff δ η), ∀ s α : ℝ,
      ∑ k ∈ S, scaledOp φ hφ s α (deriv (ξ k))
        ((hξ k).contDiff.continuous_deriv (by simp)).measurable (hξ k).exists_abs_deriv_le ≤
        scaledOp φ hφ s α (deriv η)
          (hη.contDiff.continuous_deriv (by simp)).measurable hη.exists_abs_deriv_le := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨0, isAstloCutoff_zero δ, fun s α ↦ by
      rw [Finset.sum_empty]; exact scaledOp_nonneg φ hφ s α _ _ (isAstloCutoff_zero δ).deriv_nonneg⟩
  | @insert a S ha ih =>
    obtain ⟨η₀, hη₀, hle₀⟩ := ih
    obtain ⟨η, hη, -, hdle⟩ := exists_isAstloCutoff_ge_linear_comb (hξ a) hη₀ 1
    refine ⟨η, hη, fun s α ↦ ?_⟩
    obtain ⟨M₁, hM₁⟩ := (hξ a).exists_abs_deriv_le
    obtain ⟨M₂, hM₂⟩ := hη₀.exists_abs_deriv_le
    have h12b : ∃ M, ∀ y, |(deriv (ξ a) + deriv η₀) y| ≤ M :=
      ⟨M₁ + M₂, fun y ↦ (abs_add_le _ _).trans (add_le_add (hM₁ y) (hM₂ y))⟩
    rw [Finset.sum_insert ha]
    refine (add_le_add le_rfl (hle₀ s α)).trans ?_
    rw [← scaledOp_add φ hφ s α ((hξ a).contDiff.continuous_deriv (by simp)).measurable
      (hξ a).exists_abs_deriv_le (hη₀.contDiff.continuous_deriv (by simp)).measurable
      hη₀.exists_abs_deriv_le h12b]
    exact scaledOp_mono φ hφ s α _ h12b _ _ fun y ↦ by simpa [Pi.add_apply] using hdle y

private lemma re_sum_heisenbergEvol_le_rm (U : ℝ → ℝ → H →L[ℂ] H) (r : ℝ) (S : Finset ℕ)
    (F : ℕ → H →L[ℂ] H) {B : H →L[ℂ] H} (hle : ∑ k ∈ S, F k ≤ B) (x : H) :
    ∑ k ∈ S, (⟪x, LinearPMap.heisenbergEvol U r 0 (F k) x⟫_ℂ).re ≤
      (⟪x, LinearPMap.heisenbergEvol U r 0 B x⟫_ℂ).re := by
  have hmap : ∑ k ∈ S, (⟪x, LinearPMap.heisenbergEvol U r 0 (F k) x⟫_ℂ).re =
      (⟪x, LinearPMap.heisenbergEvol U r 0 (∑ k ∈ S, F k) x⟫_ℂ).re := by
    clear hle; classical
    induction S using Finset.induction_on with
    | empty => simp [LinearPMap.heisenbergEvol_apply]
    | @insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ih,
        heisenbergEvol_add_aux, add_apply, inner_add_right, Complex.add_re]
  rw [hmap]
  exact re_inner_le_of_clm_le (LinearPMap.heisenbergEvol_mono U r 0 hle) x

private lemma hasDerivAt_re_heisenbergEvol_astlo_of_pos {H₀ φ : H →ₗ.[ℂ] H}
    (hH₀ : IsSelfAdjoint H₀) (hφ : IsSelfAdjoint φ)
    (hinv : ∀ z : ℂ, z.im ≠ 0 → ∀ x ∈ H₀.domain, φ.resolvent z x ∈ H₀.domain)
    {V : ℝ → H →L[ℂ] H} (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M)
    (hV_sa : ∀ τ, _root_.IsSelfAdjoint (V τ))
    {B : ℕ → H →L[ℂ] H} {n : ℕ}
    (hHB : LinearPMap.HasBoundedFormCommutator φ H₀ (B 1))
    (hB : LinearPMap.IsIteratedCommutatorSeq φ B n)
    (c : ℝ) {s : ℝ} (hs : 0 < s) {r : ℝ} (hr : 0 < r)
    {δ : ℝ} {χ : ℝ → ℝ} (hχ : IsAstloCutoff δ χ) (x : H) :
    let U := LinearPMap.interactionTimeDepPropagator H₀ hH₀ V hVs hVb
    let A := astlo φ hφ c s r χ hχ.measurable hχ.exists_abs_le
    let dA := (-c * s⁻¹ : ℂ) • astlo φ hφ c s r (deriv χ)
      (hχ.contDiff.continuous_deriv (by simp)).measurable hχ.exists_abs_deriv_le
    let commH₀ := LinearPMap.hsExpansionRightOp φ hφ B s (c * |r|) n (le_rfl : n + 1 ≤ n + 1)
      LinearPMap.stdHelfferSjostrandCutoff (hχ.isWeightedHelfferSjostrandSymbol (n + 1))
    HasDerivAt (fun τ : ℝ ↦ (⟪x, LinearPMap.heisenbergEvol U τ 0
        (astlo φ hφ c s τ χ hχ.measurable hχ.exists_abs_le) x⟫_ℂ).re)
      (⟪x, LinearPMap.heisenbergEvol U r 0
        (dA + (I : ℂ) • (commH₀ + (V r ∘L A - A ∘L V r))) x⟫_ℂ).re r := by
  let χ_hs : ℝ → ℝ := LinearPMap.stdHelfferSjostrandCutoff
  have hχ_hs : LinearPMap.IsHelfferSjostrandCutoff χ_hs :=
    LinearPMap.isHelfferSjostrandCutoff_stdHelfferSjostrandCutoff
  have hχ_sym : LinearPMap.IsWeightedHelfferSjostrandSymbol (n + 1) 1 χ :=
    hχ.isWeightedHelfferSjostrandSymbol (n + 1)
  let A_lin : ℝ → H →L[ℂ] H :=
    fun τ ↦ scaledOp φ hφ s (c * τ) χ hχ.measurable hχ.exists_abs_le
  let dA_lin : ℝ → H →L[ℂ] H := fun τ ↦ (-c * s⁻¹ : ℂ) • scaledOp φ hφ s (c * τ) (deriv χ)
    (hχ.contDiff.continuous_deriv (by simp)).measurable hχ.exists_abs_deriv_le
  let commH₀_lin : ℝ → H →L[ℂ] H := fun τ ↦
    LinearPMap.hsExpansionRightOp φ hφ B s (c * τ) n le_rfl χ_hs hχ_sym
  have hA : ∀ τ, HasDerivAt A_lin (dA_lin τ) τ := fun τ ↦
    hasDerivAt_scaledOp_linear φ hφ c s τ (hχ.contDiff.of_le (by simp))
      hχ.exists_abs_le hχ.exists_abs_deriv_le (hχ.exists_abs_iteratedDeriv_le (by norm_num))
  have hdA_cont : Continuous dA_lin := by
    have hd_c1 : ContDiff ℝ 1 (deriv χ) := (contDiff_succ_iff_deriv.mp
      (hχ.contDiff.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp))).2.2
    have hd'_bdd : ∃ L, ∀ y, |deriv (deriv χ) y| ≤ L := by
      obtain ⟨L, hL⟩ := hχ.exists_abs_iteratedDeriv_le (k := 2) (by norm_num)
      exact ⟨L, fun y ↦ by simpa [iteratedDeriv_succ] using hL y⟩
    exact (continuous_const : Continuous (fun _ : ℝ ↦ (-c * s⁻¹ : ℂ))).smul
      (continuous_scaledOp φ hφ s (continuous_const.mul continuous_id)
        hd_c1 hχ.exists_abs_deriv_le hd'_bdd)
  have hcomm_cont : Continuous commH₀_lin :=
    continuous_hsExpansionRightOp_affineRescale φ hφ B hs (continuous_const.mul continuous_id)
      le_rfl hχ_sym hχ_hs
  have hcomm : ∀ τ (u v : H₀.domain),
      ⟪H₀ u, A_lin τ (v : H)⟫_ℂ - ⟪(A_lin τ).adjoint (u : H), H₀ v⟫_ℂ =
        ⟪(u : H), commH₀_lin τ (v : H)⟫_ℂ := fun τ u v ↦ by
    obtain ⟨M₀, hM₀⟩ := hχ.exists_abs_le
    exact inner_commutator_scaledOp_eq_hsExpansionRightOp hH₀.isFormalAdjoint hφ hinv hHB hB
      le_rfl hs (c * τ) hχ_sym (le_max_right M₀ 0)
      (fun y ↦ (hM₀ y).trans (le_max_left M₀ 0)) hχ_hs u v
  have hinner := LinearPMap.hasDerivAt_inner_heisenbergEvol hH₀ hVs hVb hV_sa hA hdA_cont
    hcomm_cont hcomm r 0 x x
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt r hinner
  refine (hre.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioi_mem_nhds hr] with τ hτ
    dsimp only [Function.comp_def, Complex.reCLM_apply, A_lin]
    rw [astlo_eq_scaledOp, abs_of_pos hτ]
  · dsimp only [Complex.reCLM_apply, ContinuousLinearMap.comp_apply, A_lin, dA_lin, commH₀_lin]
    simp only [astlo_eq_scaledOp, abs_of_pos hr]; rfl

omit [CompleteSpace H] in
/-- Negating both `H₀` and `B 1` preserves `LinearPMap.HasBoundedFormCommutator φ`. -/
theorem hasBoundedFormCommutator_neg {φ H₀ : H →ₗ.[ℂ] H} {B₁ : H →L[ℂ] H}
    (hHB : LinearPMap.HasBoundedFormCommutator φ H₀ B₁) :
    LinearPMap.HasBoundedFormCommutator φ (-H₀) (-B₁) := by
  intro u v huA huφ hvA hvφ
  simp only [LinearPMap.neg_apply, inner_neg_left, inner_neg_right, neg_apply]
  have h := hHB u v huA huφ hvA hvφ
  linear_combination -h

omit [CompleteSpace H] in
/-- Negating an iterated commutator sequence preserves `LinearPMap.IsIteratedCommutatorSeq φ`. -/
theorem isIteratedCommutatorSeq_neg {φ : H →ₗ.[ℂ] H} {B : ℕ → H →L[ℂ] H} {n : ℕ}
    (hB : LinearPMap.IsIteratedCommutatorSeq φ B n) :
    LinearPMap.IsIteratedCommutatorSeq φ (fun k ↦ -B k) n := fun k hk1 hkn u v ↦ by
  simp only [neg_apply, inner_neg_right]
  have h := hB k hk1 hkn u v
  linear_combination -h

/-- **Theorem 3.1 (`thm:RME`, Eq. `(rme)`, symmetric-velocity form):** forward-time (`r > 0`) free
differential recursive monotonicity estimate assuming only `Re(i B 1) ≤ κ • 1` (for any `κ c : ℝ`;
nontrivial when `κ < c`). -/
theorem isDifferentialRMEFree_of_sym_commutators {H₀ φ : H →ₗ.[ℂ] H} (hH₀ : IsSelfAdjoint H₀)
    (hφ : IsSelfAdjoint φ)
    (hinv : ∀ z : ℂ, z.im ≠ 0 → ∀ x ∈ H₀.domain, φ.resolvent z x ∈ H₀.domain)
    {B : ℕ → H →L[ℂ] H} {n : ℕ} (hn1 : 1 ≤ n)
    (hHB : LinearPMap.HasBoundedFormCommutator φ H₀ (B 1))
    (hB : LinearPMap.IsIteratedCommutatorSeq φ B n)
    {κ c : ℝ}
    (hκ : (((2 : ℝ)⁻¹ : ℝ) : ℂ) • ((I : ℂ) • B 1 + ((I : ℂ) • B 1).adjoint) ≤
      (κ : ℂ) • (1 : H →L[ℂ] H)) :
    IsDifferentialRMEFree (fun t s ↦ LinearPMap.freePropagator H₀ hH₀ (t - s)) φ hφ n κ c := by
  intro χ hχ
  obtain ⟨C, hC, ξ, hξ, hcomm_bd⟩ := astlo_commutator_le_of_sym hH₀ hφ hinv hn1 hHB hB hκ hχ
  refine ⟨C, hC, ξ, hξ, fun s hs r hr x ↦ ?_⟩
  let hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ ((0 : ℝ → H →L[ℂ] H) τ) z) :=
    fun _ ↦ continuous_const
  let hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖(0 : ℝ → H →L[ℂ] H) τ‖ ≤ M :=
    fun _ _ ↦ ⟨0, fun _ _ ↦ by simp⟩
  let U0 := LinearPMap.interactionTimeDepPropagator H₀ hH₀ (0 : ℝ → H →L[ℂ] H) hVs hVb
  have hU0_eq (τ σ : ℝ) : U0 τ σ = LinearPMap.freePropagator H₀ hH₀ (τ - σ) :=
    LinearPMap.interactionTimeDepPropagator_zero H₀ hH₀ τ σ
  have hderiv := hasDerivAt_re_heisenbergEvol_astlo_of_pos hH₀ hφ hinv
    (V := (0 : ℝ → H →L[ℂ] H)) hVs hVb (fun _ ↦ _root_.IsSelfAdjoint.zero _) hHB hB c hs hr hχ x
  set dA := (-c * s⁻¹ : ℂ) • astlo φ hφ c s r (deriv χ)
    (hχ.contDiff.continuous_deriv (by simp)).measurable hχ.exists_abs_deriv_le
  set comm := (I : ℂ) • LinearPMap.hsExpansionRightOp φ hφ B s (c * |r|) n le_rfl
    LinearPMap.stdHelfferSjostrandCutoff (hχ.isWeightedHelfferSjostrandSymbol (n + 1))
  set d₀ : ℝ := (⟪x, LinearPMap.heisenbergEvol U0 r 0 (dA + comm) x⟫_ℂ).re
  have hderiv_free : HasDerivAt (fun τ : ℝ ↦ (⟪x, LinearPMap.heisenbergEvol
      (fun t s ↦ LinearPMap.freePropagator H₀ hH₀ (t - s)) τ 0
      (astlo φ hφ c s τ χ hχ.measurable hχ.exists_abs_le) x⟫_ℂ).re) d₀ r := by
    refine (hderiv.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_)).congr_deriv ?_
    · dsimp only
      have hev : LinearPMap.heisenbergEvol U0 τ 0
          (astlo φ hφ c s τ χ hχ.measurable hχ.exists_abs_le) =
          LinearPMap.heisenbergEvol (fun t s ↦ LinearPMap.freePropagator H₀ hH₀ (t - s)) τ 0
            (astlo φ hφ c s τ χ hχ.measurable hχ.exists_abs_le) := by
        simp_rw [LinearPMap.heisenbergEvol_def, hU0_eq]
      exact congrArg (fun T : H →L[ℂ] H ↦ (⟪x, T x⟫_ℂ).re) hev.symm
    · dsimp only [d₀, comm]
      have hV0 : ((0 : ℝ → H →L[ℂ] H) r) ∘L astlo φ hφ c s r χ hχ.measurable hχ.exists_abs_le -
          astlo φ hφ c s r χ hχ.measurable hχ.exists_abs_le ∘L (0 : ℝ → H →L[ℂ] H) r = 0 := by
        ext z; simp
      rw [hV0, add_zero]
  refine ⟨d₀, hderiv_free, ?_⟩
  have hsplit : d₀ = (⟪x, LinearPMap.heisenbergEvol U0 r 0 dA x⟫_ℂ).re +
      (⟪x, LinearPMap.heisenbergEvol U0 r 0 comm x⟫_ℂ).re := by
    dsimp only [d₀]
    rw [heisenbergEvol_add_aux, add_apply, inner_add_right, Complex.add_re]
  have hdA_val : (⟪x, LinearPMap.heisenbergEvol U0 r 0 dA x⟫_ℂ).re =
      (-c * s⁻¹) * (⟪x, LinearPMap.heisenbergEvol U0 r 0 (astlo φ hφ c s r (deriv χ)
        (hχ.contDiff.continuous_deriv (by simp)).measurable hχ.exists_abs_deriv_le) x⟫_ℂ).re := by
    have hsm : LinearPMap.heisenbergEvol U0 r 0 dA = (-c * s⁻¹ : ℂ) • LinearPMap.heisenbergEvol
        U0 r 0 (astlo φ hφ c s r (deriv χ) (hχ.contDiff.continuous_deriv (by simp)).measurable
          hχ.exists_abs_deriv_le) := by
      ext z; simp [dA, LinearPMap.heisenbergEvol_apply]
    rw [hsm, _root_.smul_apply, inner_smul_right,
      show (-c * s⁻¹ : ℂ) = ((-c * s⁻¹ : ℝ) : ℂ) by push_cast; ring, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hU0_norm (τ : ℝ) : ‖U0 τ 0‖ ≤ 1 := by
    rw [hU0_eq]; exact LinearPMap.norm_freePropagator_le_one H₀ hH₀ _
  have hcomm_re := re_inner_le_of_clm_le
    (LinearPMap.heisenbergEvol_mono U0 r 0 (hcomm_bd c hs r)) x
  rw [heisenbergEvol_add_aux, heisenbergEvol_add_aux, add_apply, add_apply, inner_add_right,
    inner_add_right, Complex.add_re, Complex.add_re] at hcomm_re
  have hev_smul (a : ℝ) (T : H →L[ℂ] H) :
      (⟪x, LinearPMap.heisenbergEvol U0 r 0 ((a : ℂ) • T) x⟫_ℂ).re =
        a * (⟪x, LinearPMap.heisenbergEvol U0 r 0 T x⟫_ℂ).re := by
    have hsm : LinearPMap.heisenbergEvol U0 r 0 ((a : ℂ) • T) =
        (a : ℂ) • LinearPMap.heisenbergEvol U0 r 0 T := by
      ext z; simp [LinearPMap.heisenbergEvol_apply]
    rw [hsm, _root_.smul_apply, inner_smul_right, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  have hev_sum : (⟪x, LinearPMap.heisenbergEvol U0 r 0 (∑ k ∈ Finset.Icc 2 n,
        (((s⁻¹ : ℝ) ^ k : ℝ) : ℂ) • astlo φ hφ c s r (deriv (ξ k))
          ((hξ k).contDiff.continuous_deriv (by simp)).measurable (hξ k).exists_abs_deriv_le)
        x⟫_ℂ).re =
      ∑ k ∈ Finset.Icc 2 n, (s⁻¹) ^ k * (⟪x, LinearPMap.heisenbergEvol U0 r 0
        (astlo φ hφ c s r (deriv (ξ k)) ((hξ k).contDiff.continuous_deriv (by simp)).measurable
          (hξ k).exists_abs_deriv_le) x⟫_ℂ).re := by
    have hsum_ev : LinearPMap.heisenbergEvol U0 r 0 (∑ k ∈ Finset.Icc 2 n,
          (((s⁻¹ : ℝ) ^ k : ℝ) : ℂ) • astlo φ hφ c s r (deriv (ξ k))
            ((hξ k).contDiff.continuous_deriv (by simp)).measurable (hξ k).exists_abs_deriv_le) =
        ∑ k ∈ Finset.Icc 2 n, (((s⁻¹ : ℝ) ^ k : ℝ) : ℂ) • LinearPMap.heisenbergEvol U0 r 0
          (astlo φ hφ c s r (deriv (ξ k)) ((hξ k).contDiff.continuous_deriv (by simp)).measurable
            (hξ k).exists_abs_deriv_le) := by
      ext z; simp [LinearPMap.heisenbergEvol_apply, map_sum]
    rw [hsum_ev, sum_apply, inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [_root_.smul_apply, inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  rw [hev_smul, hev_smul, hev_sum] at hcomm_re
  have h1_le := mul_le_mul_of_nonneg_left (re_heisenbergEvol_one_le (hU0_norm r) x)
    (mul_nonneg hC.le (pow_nonneg (inv_nonneg.mpr hs.le) (n + 1)))
  have hev_rew (A : H →L[ℂ] H) :
      LinearPMap.heisenbergEvol U0 r 0 A = LinearPMap.heisenbergEvol
        (fun t s ↦ LinearPMap.freePropagator H₀ hH₀ (t - s)) r 0 A := by
    simp_rw [LinearPMap.heisenbergEvol_def, hU0_eq]
  simp only [hev_rew] at hsplit hdA_val hcomm_re h1_le
  set Eχ' : ℝ := (⟪x, LinearPMap.heisenbergEvol
    (fun t s ↦ LinearPMap.freePropagator H₀ hH₀ (t - s)) r 0 (astlo φ hφ c s r (deriv χ)
      (hχ.contDiff.continuous_deriv (by simp)).measurable hχ.exists_abs_deriv_le) x⟫_ℂ).re
  have hlead : (-c * s⁻¹) * Eχ' + (κ * s⁻¹) * Eχ' = -(c - κ) * s⁻¹ * Eχ' := by ring
  linarith

/-- **Theorem 3.1 (`thm:RME`, Eq. `(rme)`):** forward-time (`r > 0`) free differential recursive
monotonicity estimate for the free propagator `t s ↦ freePropagator H₀ hH₀ (t - s)`. -/
theorem isDifferentialRMEFree_of_commutators {H₀ φ : H →ₗ.[ℂ] H} (hH₀ : IsSelfAdjoint H₀)
    (hφ : IsSelfAdjoint φ)
    (hinv : ∀ z : ℂ, z.im ≠ 0 → ∀ x ∈ H₀.domain, φ.resolvent z x ∈ H₀.domain)
    {B : ℕ → H →L[ℂ] H} {n : ℕ} (hn1 : 1 ≤ n)
    (hHB : LinearPMap.HasBoundedFormCommutator φ H₀ (B 1))
    (hB : LinearPMap.IsIteratedCommutatorSeq φ B n)
    {κ c : ℝ} (hκ : ‖B 1‖ ≤ κ) :
    IsDifferentialRMEFree (fun t s ↦ LinearPMap.freePropagator H₀ hH₀ (t - s)) φ hφ n κ c :=
  isDifferentialRMEFree_of_sym_commutators hH₀ hφ hinv hn1 hHB hB
    (half_add_adjoint_le_smul_one (by simpa [norm_smul] using hκ))

/-- **Theorem 2.2 (`THMRME`, Eq. `(RMEproto)`, symmetric-velocity form):** forward-time (`r > 0`)
perturbed differential recursive monotonicity estimate assuming only `Re(i B 1) ≤ κ • 1` (for any
`κ c : ℝ`; nontrivial when `κ < c`). -/
theorem isDifferentialRME_of_sym_commutators {H₀ φ : H →ₗ.[ℂ] H} (hH₀ : IsSelfAdjoint H₀)
    (hφ : IsSelfAdjoint φ)
    (hinv : ∀ z : ℂ, z.im ≠ 0 → ∀ x ∈ H₀.domain, φ.resolvent z x ∈ H₀.domain)
    {V BV : ℝ → H →L[ℂ] H} (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M)
    (hV_sa : ∀ τ, _root_.IsSelfAdjoint (V τ))
    (hBV : ∀ τ, LinearPMap.HasBoundedCommutatorCLM φ (V τ) (BV τ))
    {G : ℝ → ℝ} (hBV_norm : ∀ r, ‖BV r‖ ≤ G r)
    {B : ℕ → H →L[ℂ] H} {n : ℕ} (hn1 : 1 ≤ n)
    (hHB : LinearPMap.HasBoundedFormCommutator φ H₀ (B 1))
    (hB : LinearPMap.IsIteratedCommutatorSeq φ B n)
    {κ c : ℝ}
    (hκ : (((2 : ℝ)⁻¹ : ℝ) : ℂ) • ((I : ℂ) • B 1 + ((I : ℂ) • B 1).adjoint) ≤
      (κ : ℂ) • (1 : H →L[ℂ] H)) :
    IsDifferentialRME (LinearPMap.interactionTimeDepPropagator H₀ hH₀ V hVs hVb)
      φ hφ n κ c G := by
  intro χ hχ
  obtain ⟨C_H, hC_H, ξ_seq, hξ_seq, hcomm_bd⟩ :=
    astlo_commutator_le_of_sym hH₀ hφ hinv hn1 hHB hB hκ hχ
  obtain ⟨C_V, hC_V, hV_bd⟩ := norm_commutator_astlo_le hχ
  obtain ⟨ξ_tot, hξ_tot, hsum_op⟩ := exists_isAstloCutoff_deriv_ge_sum φ hφ (Finset.Icc 2 n) ξ_seq
    hξ_seq
  choose M hM using fun k ↦ (hξ_seq k).exists_abs_deriv_le
  set M_sum : ℝ := ∑ k ∈ Finset.Icc 2 n, max (M k) 0
  have hM_sum_nn : 0 ≤ M_sum := Finset.sum_nonneg fun k _ ↦ le_max_right _ _
  set C : ℝ := max (C_H + M_sum + 1) C_V
  have hC_ge_one : 1 ≤ C := le_trans (by linarith) (le_max_left _ _)
  refine ⟨C, lt_of_lt_of_le zero_lt_one hC_ge_one, ξ_tot, hξ_tot, fun s hs r hr x ↦ ?_⟩
  set U := LinearPMap.interactionTimeDepPropagator H₀ hH₀ V hVs hVb
  have hU_norm (τ : ℝ) : ‖U τ 0‖ ≤ 1 :=
    LinearPMap.norm_interactionTimeDepPropagator_le_one H₀ hH₀ hVs hVb hV_sa τ 0
  have hderiv := hasDerivAt_re_heisenbergEvol_astlo_of_pos hH₀ hφ hinv hVs hVb hV_sa hHB hB c hs hr
    hχ x
  refine ⟨_, hderiv, ?_⟩
  set A := astlo φ hφ c s r χ hχ.measurable hχ.exists_abs_le
  set dA := (-c * s⁻¹ : ℂ) • astlo φ hφ c s r (deriv χ)
    (hχ.contDiff.continuous_deriv (by simp)).measurable hχ.exists_abs_deriv_le
  set commH₀ := (I : ℂ) • LinearPMap.hsExpansionRightOp φ hφ B s (c * |r|) n le_rfl
    LinearPMap.stdHelfferSjostrandCutoff (hχ.isWeightedHelfferSjostrandSymbol (n + 1))
  set commV := (I : ℂ) • (V r ∘L A - A ∘L V r)
  have hsplit : (⟪x, LinearPMap.heisenbergEvol U r 0 (dA + (I : ℂ) •
      (LinearPMap.hsExpansionRightOp φ hφ B s (c * |r|) n le_rfl
        LinearPMap.stdHelfferSjostrandCutoff (hχ.isWeightedHelfferSjostrandSymbol (n + 1)) +
        (V r ∘L A - A ∘L V r))) x⟫_ℂ).re =
      (⟪x, LinearPMap.heisenbergEvol U r 0 dA x⟫_ℂ).re +
      (⟪x, LinearPMap.heisenbergEvol U r 0 commH₀ x⟫_ℂ).re +
      (⟪x, LinearPMap.heisenbergEvol U r 0 commV x⟫_ℂ).re := by
    rw [smul_add, ← add_assoc, heisenbergEvol_add_aux, heisenbergEvol_add_aux, add_apply,
      add_apply, inner_add_right, inner_add_right, Complex.add_re, Complex.add_re]
  have hdA_val : (⟪x, LinearPMap.heisenbergEvol U r 0 dA x⟫_ℂ).re =
      (-c * s⁻¹) * (⟪x, LinearPMap.heisenbergEvol U r 0 (astlo φ hφ c s r (deriv χ)
        (hχ.contDiff.continuous_deriv (by simp)).measurable hχ.exists_abs_deriv_le) x⟫_ℂ).re := by
    have hsm : LinearPMap.heisenbergEvol U r 0 dA = (-c * s⁻¹ : ℂ) • LinearPMap.heisenbergEvol
        U r 0 (astlo φ hφ c s r (deriv χ) (hχ.contDiff.continuous_deriv (by simp)).measurable
          hχ.exists_abs_deriv_le) := by
      ext z; simp [dA, LinearPMap.heisenbergEvol_apply]
    rw [hsm, _root_.smul_apply, inner_smul_right,
      show (-c * s⁻¹ : ℂ) = ((-c * s⁻¹ : ℝ) : ℂ) by push_cast; ring, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hcomm_re := re_inner_le_of_clm_le
    (LinearPMap.heisenbergEvol_mono U r 0 (hcomm_bd c hs r)) x
  rw [heisenbergEvol_add_aux, heisenbergEvol_add_aux, add_apply, add_apply, inner_add_right,
    inner_add_right, Complex.add_re, Complex.add_re] at hcomm_re
  have hev_smul (a : ℝ) (T : H →L[ℂ] H) :
      (⟪x, LinearPMap.heisenbergEvol U r 0 ((a : ℂ) • T) x⟫_ℂ).re =
        a * (⟪x, LinearPMap.heisenbergEvol U r 0 T x⟫_ℂ).re := by
    have hsm : LinearPMap.heisenbergEvol U r 0 ((a : ℂ) • T) =
        (a : ℂ) • LinearPMap.heisenbergEvol U r 0 T := by
      ext z; simp [LinearPMap.heisenbergEvol_apply]
    rw [hsm, _root_.smul_apply, inner_smul_right, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  have hev_sum : (⟪x, LinearPMap.heisenbergEvol U r 0 (∑ k ∈ Finset.Icc 2 n,
        (((s⁻¹ : ℝ) ^ k : ℝ) : ℂ) • astlo φ hφ c s r (deriv (ξ_seq k))
          ((hξ_seq k).contDiff.continuous_deriv (by simp)).measurable
          (hξ_seq k).exists_abs_deriv_le) x⟫_ℂ).re =
      ∑ k ∈ Finset.Icc 2 n, (s⁻¹) ^ k * (⟪x, LinearPMap.heisenbergEvol U r 0
        (astlo φ hφ c s r (deriv (ξ_seq k))
          ((hξ_seq k).contDiff.continuous_deriv (by simp)).measurable
          (hξ_seq k).exists_abs_deriv_le) x⟫_ℂ).re := by
    have hsum_ev : LinearPMap.heisenbergEvol U r 0 (∑ k ∈ Finset.Icc 2 n,
          (((s⁻¹ : ℝ) ^ k : ℝ) : ℂ) • astlo φ hφ c s r (deriv (ξ_seq k))
            ((hξ_seq k).contDiff.continuous_deriv (by simp)).measurable
            (hξ_seq k).exists_abs_deriv_le) =
        ∑ k ∈ Finset.Icc 2 n, (((s⁻¹ : ℝ) ^ k : ℝ) : ℂ) • LinearPMap.heisenbergEvol U r 0
          (astlo φ hφ c s r (deriv (ξ_seq k))
            ((hξ_seq k).contDiff.continuous_deriv (by simp)).measurable
            (hξ_seq k).exists_abs_deriv_le) := by
      ext z; simp [LinearPMap.heisenbergEvol_apply, map_sum]
    rw [hsum_ev, sum_apply, inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [_root_.smul_apply, inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  rw [hev_smul, hev_smul, hev_sum] at hcomm_re
  have h1_le := mul_le_mul_of_nonneg_left (re_heisenbergEvol_one_le (hU_norm r) x)
    (mul_nonneg hC_H.le (pow_nonneg (inv_nonneg.mpr hs.le) (n + 1)))
  have htot_nn := (re_heisenbergEvol_astlo_deriv_bounds_rm U hU_norm φ hφ c s r hξ_tot
    (Classical.choose_spec hξ_tot.exists_abs_deriv_le) x).1
  have hsum_le : (∑ k ∈ Finset.Icc 2 n, (s⁻¹) ^ k * (⟪x, LinearPMap.heisenbergEvol U r 0
        (astlo φ hφ c s r (deriv (ξ_seq k))
          ((hξ_seq k).contDiff.continuous_deriv (by simp)).measurable
          (hξ_seq k).exists_abs_deriv_le) x⟫_ℂ).re) ≤
      (s⁻¹) ^ 2 * (⟪x, LinearPMap.heisenbergEvol U r 0
        (astlo φ hφ c s r (deriv ξ_tot) (hξ_tot.contDiff.continuous_deriv (by simp)).measurable
          hξ_tot.exists_abs_deriv_le) x⟫_ℂ).re +
        M_sum * (s⁻¹) ^ (n + 1) * ‖x‖ ^ 2 := by
    rcases le_or_gt 1 s with hs1 | hs1
    · have hsinv_le : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs1
      have hk_le : (∑ k ∈ Finset.Icc 2 n, (s⁻¹) ^ k * (⟪x, LinearPMap.heisenbergEvol U r 0
            (astlo φ hφ c s r (deriv (ξ_seq k))
              ((hξ_seq k).contDiff.continuous_deriv (by simp)).measurable
              (hξ_seq k).exists_abs_deriv_le) x⟫_ℂ).re) ≤
          (s⁻¹) ^ 2 * ∑ k ∈ Finset.Icc 2 n, (⟪x, LinearPMap.heisenbergEvol U r 0
            (astlo φ hφ c s r (deriv (ξ_seq k))
              ((hξ_seq k).contDiff.continuous_deriv (by simp)).measurable
              (hξ_seq k).exists_abs_deriv_le) x⟫_ℂ).re := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
        have hnn := (re_heisenbergEvol_astlo_deriv_bounds_rm U hU_norm φ hφ c s r
          (hξ_seq k) (hM k) x).1
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one (inv_nonneg.mpr hs.le) hsinv_le (Finset.mem_Icc.mp hk).1) hnn
      have hdom := re_sum_heisenbergEvol_le_rm U r (Finset.Icc 2 n)
        (fun k ↦ astlo φ hφ c s r (deriv (ξ_seq k))
          ((hξ_seq k).contDiff.continuous_deriv (by simp)).measurable
          (hξ_seq k).exists_abs_deriv_le)
        (B := astlo φ hφ c s r (deriv ξ_tot)
          (hξ_tot.contDiff.continuous_deriv (by simp)).measurable hξ_tot.exists_abs_deriv_le)
        (by simpa only [astlo_eq_scaledOp] using hsum_op s (c * |r|)) x
      have hmul := hk_le.trans (mul_le_mul_of_nonneg_left hdom (sq_nonneg _))
      linarith [show 0 ≤ M_sum * (s⁻¹) ^ (n + 1) * ‖x‖ ^ 2 by positivity]
    · have h1_le_sinv : 1 ≤ s⁻¹ := (one_le_inv₀ hs).mpr hs1.le
      have hk_le : (∑ k ∈ Finset.Icc 2 n, (s⁻¹) ^ k * (⟪x, LinearPMap.heisenbergEvol U r 0
            (astlo φ hφ c s r (deriv (ξ_seq k))
              ((hξ_seq k).contDiff.continuous_deriv (by simp)).measurable
              (hξ_seq k).exists_abs_deriv_le) x⟫_ℂ).re) ≤
          M_sum * (s⁻¹) ^ (n + 1) * ‖x‖ ^ 2 := by
        dsimp only [M_sum]; rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hkn : k ≤ n + 1 := (Finset.mem_Icc.mp hk).2.trans (Nat.le_succ n)
        have hbnd := (re_heisenbergEvol_astlo_deriv_bounds_rm U hU_norm φ hφ c s r
          (hξ_seq k) (hM k) x).2
        calc (s⁻¹) ^ k * (⟪x, LinearPMap.heisenbergEvol U r 0 _ x⟫_ℂ).re
            ≤ (s⁻¹) ^ k * (max (M k) 0 * ‖x‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hbnd (by positivity)
          _ ≤ (s⁻¹) ^ (n + 1) * (max (M k) 0 * ‖x‖ ^ 2) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1_le_sinv hkn) (by positivity)
          _ = max (M k) 0 * (s⁻¹) ^ (n + 1) * ‖x‖ ^ 2 := by ring
      linarith [mul_nonneg (sq_nonneg s⁻¹) htot_nn]
  have hcommV_le : (⟪x, LinearPMap.heisenbergEvol U r 0 commV x⟫_ℂ).re ≤
      C_V * s⁻¹ * G r * ‖x‖ ^ 2 := by
    have hnorm : ‖commV‖ ≤ C_V * s⁻¹ * G r := by
      dsimp only [commV]
      rw [norm_smul, Complex.norm_I, one_mul]
      exact (hV_bd hφ (hBV r) c hs r).trans
        (mul_le_mul_of_nonneg_left (hBV_norm r) (mul_nonneg hC_V.le (inv_nonneg.mpr hs.le)))
    calc (⟪x, LinearPMap.heisenbergEvol U r 0 commV x⟫_ℂ).re
        ≤ ‖⟪x, LinearPMap.heisenbergEvol U r 0 commV x⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖x‖ * ‖LinearPMap.heisenbergEvol U r 0 commV x‖ := norm_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖commV‖ * ‖x‖) := mul_le_mul_of_nonneg_left
          (LinearPMap.norm_heisenbergEvol_apply_le_of_norm_le_one (hU_norm r) commV x)
          (norm_nonneg x)
      _ = ‖commV‖ * ‖x‖ ^ 2 := by ring
      _ ≤ C_V * s⁻¹ * G r * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hnorm (sq_nonneg _)
  have hterm2 : (s⁻¹) ^ 2 * (⟪x, LinearPMap.heisenbergEvol U r 0 (astlo φ hφ c s r (deriv ξ_tot)
        (hξ_tot.contDiff.continuous_deriv (by simp)).measurable hξ_tot.exists_abs_deriv_le)
        x⟫_ℂ).re ≤
      C * (s⁻¹) ^ 2 * (⟪x, LinearPMap.heisenbergEvol U r 0 (astlo φ hφ c s r (deriv ξ_tot)
        (hξ_tot.contDiff.continuous_deriv (by simp)).measurable hξ_tot.exists_abs_deriv_le)
        x⟫_ℂ).re := by
    have hextra := mul_nonneg (sub_nonneg.mpr hC_ge_one) (mul_nonneg (sq_nonneg s⁻¹) htot_nn)
    linarith
  have hGr_nn : 0 ≤ G r := (norm_nonneg (BV r)).trans (hBV_norm r)
  have hrem_tot : (C_H + M_sum) * (s⁻¹) ^ (n + 1) * ‖x‖ ^ 2 + C_V * s⁻¹ * G r * ‖x‖ ^ 2 ≤
      C * s⁻¹ * ((s⁻¹) ^ n + G r) * ‖x‖ ^ 2 := by
    have h1 : C_H + M_sum ≤ C := le_trans (by linarith) (le_max_left _ _)
    have h2 : C_V ≤ C := le_max_right _ _
    have hpow : C * s⁻¹ * ((s⁻¹) ^ n + G r) * ‖x‖ ^ 2 =
        C * (s⁻¹) ^ (n + 1) * ‖x‖ ^ 2 + C * s⁻¹ * G r * ‖x‖ ^ 2 := by
      rw [pow_succ']; ring
    rw [hpow]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity)) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr hs.le)) hGr_nn)
        (sq_nonneg _))
  set Eχ' : ℝ := (⟪x, LinearPMap.heisenbergEvol U r 0 (astlo φ hφ c s r (deriv χ)
    (hχ.contDiff.continuous_deriv (by simp)).measurable hχ.exists_abs_deriv_le) x⟫_ℂ).re
  have hlead : (-c * s⁻¹) * Eχ' + (κ * s⁻¹) * Eχ' = -(c - κ) * s⁻¹ * Eχ' := by ring
  rw [hsplit, hdA_val]
  linarith

/-- **Theorem 2.2 (`THMRME`, Eq. `(RMEproto)`):** forward-time (`r > 0`) perturbed differential
recursive monotonicity estimate for `interactionTimeDepPropagator H₀ hH₀ V hVs hVb`. -/
theorem isDifferentialRME_of_commutators {H₀ φ : H →ₗ.[ℂ] H} (hH₀ : IsSelfAdjoint H₀)
    (hφ : IsSelfAdjoint φ)
    (hinv : ∀ z : ℂ, z.im ≠ 0 → ∀ x ∈ H₀.domain, φ.resolvent z x ∈ H₀.domain)
    {V BV : ℝ → H →L[ℂ] H} (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M)
    (hV_sa : ∀ τ, _root_.IsSelfAdjoint (V τ))
    (hBV : ∀ τ, LinearPMap.HasBoundedCommutatorCLM φ (V τ) (BV τ))
    {G : ℝ → ℝ} (hBV_norm : ∀ r, ‖BV r‖ ≤ G r)
    {B : ℕ → H →L[ℂ] H} {n : ℕ} (hn1 : 1 ≤ n)
    (hHB : LinearPMap.HasBoundedFormCommutator φ H₀ (B 1))
    (hB : LinearPMap.IsIteratedCommutatorSeq φ B n)
    {κ c : ℝ} (hκ : ‖B 1‖ ≤ κ) :
    IsDifferentialRME (LinearPMap.interactionTimeDepPropagator H₀ hH₀ V hVs hVb)
      φ hφ n κ c G :=
  isDifferentialRME_of_sym_commutators hH₀ hφ hinv hVs hVb hV_sa hBV hBV_norm hn1 hHB hB
    (half_add_adjoint_le_smul_one (by simpa [norm_smul] using hκ))

/-- Time-reversed free differential recursive monotonicity estimate for
`t s ↦ freePropagator (-H₀) (isSelfAdjoint_neg hH₀) (t - s)`. -/
theorem isDifferentialRMEFree_neg_of_commutators {H₀ φ : H →ₗ.[ℂ] H} (hH₀ : IsSelfAdjoint H₀)
    (hφ : IsSelfAdjoint φ)
    (hinv : ∀ z : ℂ, z.im ≠ 0 → ∀ x ∈ H₀.domain, φ.resolvent z x ∈ H₀.domain)
    {B : ℕ → H →L[ℂ] H} {n : ℕ} (hn1 : 1 ≤ n)
    (hHB : LinearPMap.HasBoundedFormCommutator φ H₀ (B 1))
    (hB : LinearPMap.IsIteratedCommutatorSeq φ B n)
    {κ c : ℝ} (hκ : ‖B 1‖ ≤ κ) :
    IsDifferentialRMEFree
      (fun t s ↦ LinearPMap.freePropagator (-H₀) (isSelfAdjoint_neg hH₀) (t - s)) φ hφ n κ c :=
  isDifferentialRMEFree_of_commutators (isSelfAdjoint_neg hH₀) hφ hinv hn1
    (hasBoundedFormCommutator_neg hHB) (isIteratedCommutatorSeq_neg hB) (by simpa using hκ)

/-- Time-reversed perturbed differential recursive monotonicity estimate for `(-H₀, -V(-·))`
with reversed perturbation rate `r ↦ G (-r)`. -/
theorem isDifferentialRME_neg_of_commutators {H₀ φ : H →ₗ.[ℂ] H} (hH₀ : IsSelfAdjoint H₀)
    (hφ : IsSelfAdjoint φ)
    (hinv : ∀ z : ℂ, z.im ≠ 0 → ∀ x ∈ H₀.domain, φ.resolvent z x ∈ H₀.domain)
    {V BV : ℝ → H →L[ℂ] H} (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M)
    (hV_sa : ∀ τ, _root_.IsSelfAdjoint (V τ))
    (hBV : ∀ τ, LinearPMap.HasBoundedCommutatorCLM φ (V τ) (BV τ))
    {G : ℝ → ℝ} (hBV_norm : ∀ r, ‖BV r‖ ≤ G r)
    {B : ℕ → H →L[ℂ] H} {n : ℕ} (hn1 : 1 ≤ n)
    (hHB : LinearPMap.HasBoundedFormCommutator φ H₀ (B 1))
    (hB : LinearPMap.IsIteratedCommutatorSeq φ B n)
    {κ c : ℝ} (hκ : ‖B 1‖ ≤ κ) :
    IsDifferentialRME (LinearPMap.interactionTimeDepPropagator (-H₀) (isSelfAdjoint_neg hH₀)
      (fun r ↦ -V (-r)) (stronglyContinuous_timeRev hVs) (locallyNormBounded_timeRev hVb))
      φ hφ n κ c (fun r ↦ G (-r)) :=
  isDifferentialRME_of_commutators (isSelfAdjoint_neg hH₀) hφ hinv
    (stronglyContinuous_timeRev hVs) (locallyNormBounded_timeRev hVb) (isSelfAdjoint_timeRev hV_sa)
    (hasBoundedCommutatorCLM_timeRev hBV) (fun r ↦ by simpa using hBV_norm (-r)) hn1
    (hasBoundedFormCommutator_neg hHB) (isIteratedCommutatorSeq_neg hB) (by simpa using hκ)

end DifferentialRME

end Papers.arxiv_2409_10873

end
