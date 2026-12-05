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

public import PaperLib.Analysis.UnboundedOperator.HelfferSjostrand.Commutator
public import Papers.arxiv_2409_10873.Defs
public import Papers.arxiv_2409_10873.CommutatorContinuity

import Mathlib.Analysis.Calculus.Deriv.Support

/-!
# Symmetrized Multiple-Commutator ASTLO Estimates

This module proves Lemma 3.2 (`lem5.1`, Eq. `(4.4)`) — the Loewner-order upper bound on the
symmetrized `n`-th order commutator expansion `i [H₀, A_s(t, χ)]` — for Jingxuan Zhang,
*"Spectral localization estimates for abstract linear Schrödinger equations"*, `arXiv:2409.10873v1`,
in Lean with standard axioms.

## Main declarations

* `scaledOp_commutator_le_of_sym`, `scaledOp_commutator_le`: time-independent symmetrized
  commutator expansion bounds for `scaledOp φ hφ s α χ` under symmetric-velocity upper bounds and
  operator-norm bounds.
* `astlo_commutator_le_of_sym`, `astlo_commutator_le`: specializations to `astlo φ hφ c s t χ`
  (`lem5.1`, Eq. `(4.4)`).

## Source correspondence

* Symmetrized commutator bound `i [H₀, A_s(t, χ)]`: Section 3.1, Lemma 3.2 (`lem5.1`, Eq. `(4.4)`,
  `MVENonLoc7.tex`, lines 992–1205).
-/

public section

noncomputable section

namespace Papers.arxiv_2409_10873

open Complex Filter Function MeasureTheory Set Topology TauCeti
open scoped InnerProductSpace LinearPMap ContDiff BigOperators Interval

/-! ### 1. Loewner Order, Commutator Scaling, and Cutoff Support Helpers -/

section EstimateHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma isSelfAdjoint_real_smul_clm {A : H →L[ℂ] H} (hA : _root_.IsSelfAdjoint A) (r : ℝ) :
    _root_.IsSelfAdjoint ((r : ℂ) • A) := by
  change star ((r : ℂ) • A) = (r : ℂ) • A
  rw [star_smul, RCLike.star_def, Complex.conj_ofReal, hA.star_eq]

private lemma adjoint_of_isSelfAdjoint {A : H →L[ℂ] H} (hA : _root_.IsSelfAdjoint A) :
    A.adjoint = A :=
  ContinuousLinearMap.isSelfAdjoint_iff'.mp hA

private lemma adjoint_add_clm (A B : H →L[ℂ] H) :
    (A + B).adjoint = A.adjoint + B.adjoint :=
  map_add (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := H)) A B

private lemma adjoint_sub_clm (A B : H →L[ℂ] H) :
    (A - B).adjoint = A.adjoint - B.adjoint :=
  map_sub (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := H)) A B

private lemma adjoint_neg_clm (A : H →L[ℂ] H) :
    (-A).adjoint = -A.adjoint :=
  map_neg (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := H)) A

private lemma adjoint_smul_clm (c : ℂ) (A : H →L[ℂ] H) :
    (c • A).adjoint = (starRingEnd ℂ c) • A.adjoint :=
  map_smulₛₗ (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := H)) c A

private lemma adjoint_sum_clm {ι : Type*} (S : Finset ι) (f : ι → H →L[ℂ] H) :
    (∑ i ∈ S, f i).adjoint = ∑ i ∈ S, (f i).adjoint :=
  map_sum (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := H)) f S

omit [CompleteSpace H] in
private lemma comp_sum_clm {ι : Type*} (S : Finset ι) (A : H →L[ℂ] H) (f : ι → H →L[ℂ] H) :
    A.comp (∑ i ∈ S, f i) = ∑ i ∈ S, A.comp (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, ContinuousLinearMap.comp_add, ih, Finset.sum_insert ha]

omit [CompleteSpace H] in
private lemma sum_comp_clm {ι : Type*} (S : Finset ι) (f : ι → H →L[ℂ] H) (A : H →L[ℂ] H) :
    (∑ i ∈ S, f i).comp A = ∑ i ∈ S, (f i).comp A := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, ContinuousLinearMap.add_comp, ih, Finset.sum_insert ha]

private lemma selfAdjoint_le_smul_one_of_norm_le {T : H →L[ℂ] H} (hT : _root_.IsSelfAdjoint T)
    {C : ℝ} (hC : ‖T‖ ≤ C) : T ≤ (C : ℂ) • (1 : H →L[ℂ] H) := by
  rw [ContinuousLinearMap.le_def]
  have hsa : _root_.IsSelfAdjoint ((C : ℂ) • (1 : H →L[ℂ] H) - T) :=
    (isSelfAdjoint_real_smul_clm (_root_.IsSelfAdjoint.one (H →L[ℂ] H)) C).sub hT
  have hsym : ∀ x : H, ⟪((C : ℂ) • (1 : H →L[ℂ] H) - T) x, x⟫_ℂ =
      ⟪x, ((C : ℂ) • (1 : H →L[ℂ] H) - T) x⟫_ℂ := fun x ↦ hsa.isSymmetric x x
  refine ⟨hsa.isSymmetric, fun x ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, hsym x, _root_.sub_apply, _root_.smul_apply,
    one_apply_eq_self, inner_sub_right, inner_smul_right, RCLike.re_to_complex,
    Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    ← RCLike.re_to_complex, inner_self_eq_norm_sq]
  have hre : (⟪x, T x⟫_ℂ).re ≤ C * ‖x‖ ^ 2 := by
    calc (⟪x, T x⟫_ℂ).re ≤ ‖⟪x, T x⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖x‖ * ‖T x‖ := norm_inner_le_norm x (T x)
      _ ≤ ‖x‖ * (‖T‖ * ‖x‖) := mul_le_mul_of_nonneg_left (T.le_opNorm x) (norm_nonneg x)
      _ ≤ ‖x‖ * (C * ‖x‖) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hC (norm_nonneg x)) (norm_nonneg x)
      _ = C * ‖x‖ ^ 2 := by ring
  linarith

private lemma isSelfAdjoint_half_add_adjoint (T : H →L[ℂ] H) :
    _root_.IsSelfAdjoint ((((2 : ℝ)⁻¹ : ℝ) : ℂ) • (T + T.adjoint)) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', adjoint_smul_clm, adjoint_add_clm,
    ContinuousLinearMap.adjoint_adjoint, Complex.conj_ofReal, add_comm T.adjoint T]

private lemma norm_half_add_adjoint_le (T : H →L[ℂ] H) :
    ‖((((2 : ℝ)⁻¹ : ℝ) : ℂ) • (T + T.adjoint))‖ ≤ ‖T‖ := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hadj : ‖T.adjoint‖ = ‖T‖ := LinearIsometryEquiv.norm_map _ T
  calc (2 : ℝ)⁻¹ * ‖T + T.adjoint‖
      ≤ (2 : ℝ)⁻¹ * (‖T‖ + ‖T.adjoint‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le T T.adjoint) (by positivity)
    _ = ‖T‖ := by rw [hadj]; ring

/-- If `‖T‖ ≤ C`, then the symmetrized part `((2 : ℝ)⁻¹ : ℝ) • (T + T†)` is bounded above by
`C • 1` in the Loewner order. -/
theorem half_add_adjoint_le_smul_one {T : H →L[ℂ] H} {C : ℝ} (hC : ‖T‖ ≤ C) :
    ((((2 : ℝ)⁻¹ : ℝ) : ℂ) • (T + T.adjoint)) ≤ (C : ℂ) • (1 : H →L[ℂ] H) :=
  selfAdjoint_le_smul_one_of_norm_le (isSelfAdjoint_half_add_adjoint T)
    ((norm_half_add_adjoint_le T).trans hC)

private lemma sym_conj_le_smul_self_sq_of_le {A S : H →L[ℂ] H} (hA : _root_.IsSelfAdjoint A)
    {κ : ℝ} (hS_le : S ≤ (κ : ℂ) • (1 : H →L[ℂ] H)) :
    A ∘L S ∘L A ≤ (κ : ℂ) • (A ∘L A) := by
  rw [ContinuousLinearMap.le_def]
  have hpos : (0 : H →L[ℂ] H) ≤ A.adjoint ∘L ((κ : ℂ) • (1 : H →L[ℂ] H) - S) ∘L A :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr
      ((ContinuousLinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr hS_le)).adjoint_conj A)
  have heq : A.adjoint ∘L ((κ : ℂ) • (1 : H →L[ℂ] H) - S) ∘L A =
      (κ : ℂ) • (A ∘L A) - A ∘L S ∘L A := by
    rw [adjoint_of_isSelfAdjoint hA]
    ext x; simp [ContinuousLinearMap.comp_apply]
  rw [← heq]
  exact ContinuousLinearMap.nonneg_iff_isPositive.mp hpos

private lemma adjoint_comp_sym_le {P B Q : H →L[ℂ] H} :
    P.adjoint.comp (B.comp Q) + (B.comp Q).adjoint.comp P ≤
      P.adjoint.comp P + ((‖B‖ ^ 2 : ℝ) : ℂ) • (Q.adjoint.comp Q) := by
  refine (adjoint_comp_add_comp_adjoint_le P (B.comp Q)).trans (add_le_add le_rfl ?_)
  rw [ContinuousLinearMap.le_def]
  have h1 : _root_.IsSelfAdjoint (Q.adjoint.comp Q) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff', ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint]
  have h2 : _root_.IsSelfAdjoint ((B.comp Q).adjoint.comp (B.comp Q)) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff', ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint]
  have hsa : _root_.IsSelfAdjoint
      (((‖B‖ ^ 2 : ℝ) : ℂ) • (Q.adjoint.comp Q) - (B.comp Q).adjoint.comp (B.comp Q)) :=
    (isSelfAdjoint_real_smul_clm h1 (‖B‖ ^ 2)).sub h2
  have hsym : ∀ x : H, ⟪(((‖B‖ ^ 2 : ℝ) : ℂ) • (Q.adjoint.comp Q) -
        (B.comp Q).adjoint.comp (B.comp Q)) x, x⟫_ℂ =
      ⟪x, (((‖B‖ ^ 2 : ℝ) : ℂ) • (Q.adjoint.comp Q) -
        (B.comp Q).adjoint.comp (B.comp Q)) x⟫_ℂ := fun x ↦ hsa.isSymmetric x x
  refine ⟨hsa.isSymmetric, fun x ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, hsym x, _root_.sub_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, inner_sub_right,
    inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.comp_apply,
    RCLike.re_to_complex, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, ← RCLike.re_to_complex, inner_self_eq_norm_sq,
    ← RCLike.re_to_complex, inner_self_eq_norm_sq, sub_nonneg, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm (Q x)) 2

omit [CompleteSpace H] in
private lemma isIteratedCommutatorSeq_ComplexI_smul {φ : H →ₗ.[ℂ] H} {B : ℕ → H →L[ℂ] H} {n : ℕ}
    (hB : LinearPMap.IsIteratedCommutatorSeq φ B n) :
    LinearPMap.IsIteratedCommutatorSeq φ (fun k ↦ (I : ℂ) • B k) n := by
  intro k hk1 hkn u v
  simp only [_root_.smul_apply, inner_smul_right, ← mul_sub]
  rw [hB k hk1 hkn u v]

private lemma hsCommutatorRemRight_ComplexI_smul (ψ : H →ₗ.[ℂ] H) (B₀ : H →L[ℂ] H)
    (f χ_hs : ℝ → ℝ) (q n : ℕ) :
    LinearPMap.hsCommutatorRemRight ψ ((I : ℂ) • B₀) f χ_hs q n =
      (I : ℂ) • LinearPMap.hsCommutatorRemRight ψ B₀ f χ_hs q n := by
  rw [LinearPMap.hsCommutatorRemRight_def, LinearPMap.hsCommutatorRemRight_def]
  have heq : (fun z : ℂ ↦ LinearPMap.dbarAlmostAnalyticExt f χ_hs q z.re z.im •
        (((ψ.resolvent z) ^ (n + 1)) ∘L ((I : ℂ) • B₀) ∘L ψ.resolvent z)) =
      fun z : ℂ ↦ (I : ℂ) • (LinearPMap.dbarAlmostAnalyticExt f χ_hs q z.re z.im •
        (((ψ.resolvent z) ^ (n + 1)) ∘L B₀ ∘L ψ.resolvent z)) := funext fun z ↦ by
    rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_comm]
  rw [heq, integral_smul, smul_comm]

private lemma hsExpansionRightOp_ComplexI_smul (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ)
    (B : ℕ → H →L[ℂ] H) (s α : ℝ) {ν n : ℕ} (hn : n + 1 ≤ ν) {f χ_hs : ℝ → ℝ}
    (hf : LinearPMap.IsWeightedHelfferSjostrandSymbol ν 1 f) :
    (I : ℂ) • LinearPMap.hsExpansionRightOp φ hφ B s α n hn χ_hs hf =
      LinearPMap.hsExpansionRightOp φ hφ (fun k ↦ (I : ℂ) • B k) s α n hn χ_hs hf := by
  rw [LinearPMap.hsExpansionRightOp_def, LinearPMap.hsExpansionRightOp_def, smul_add,
    Finset.smul_sum, hsCommutatorRemRight_ComplexI_smul, smul_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ContinuousLinearMap.comp_smul, smul_comm]

private lemma smooth_open_one_on_compact_in_Ioo {δ : ℝ} {K : Set ℝ}
    (hK : IsCompact K) (hK_sub : K ⊆ Set.Ioo 0 δ) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ x, 0 ≤ θ x ∧ θ x ≤ 1) ∧
      HasCompactSupport θ ∧ tsupport θ ⊆ Set.Ioo 0 δ ∧
      (∀ x ∈ K, θ x = 1) ∧
      (∀ (l : ℕ) {f : ℝ → ℝ}, tsupport f ⊆ K → 1 ≤ l → ∀ x, f x * iteratedDeriv l θ x = 0) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · refine ⟨0, contDiff_const, fun _ ↦ ⟨le_rfl, zero_le_one⟩, HasCompactSupport.zero,
      by simp, fun _ hx ↦ False.elim hx, ?_⟩
    intro l f hf hl x
    have hf0 : f x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ False.elim (hf hm)
    simp [hf0]
  · set a : ℝ := sInf K; set b : ℝ := sSup K
    have ha_mem : a ∈ Set.Ioo 0 δ := hK_sub (hK.sInf_mem hKne)
    have hb_mem : b ∈ Set.Ioo 0 δ := hK_sub (hK.sSup_mem hKne)
    set a' : ℝ := a / 2; set b' : ℝ := (b + δ) / 2
    have ha' : 0 < a' := by dsimp only [a']; linarith [ha_mem.1]
    have ha'_lt : a' < a := by dsimp only [a']; linarith [ha_mem.1]
    have hb'_lt : b' < δ := by dsimp only [b']; linarith [hb_mem.2]
    have hlt_b' : b < b' := by dsimp only [b']; linarith [hb_mem.2]
    have hIcc_sub : Set.Icc a' b' ⊆ Set.Ioo 0 δ := fun x hx ↦
      ⟨ha'.trans_le hx.1, hx.2.trans_lt hb'_lt⟩
    obtain ⟨θ, hθ_cd, hθ_bd, hθ_cpt, hθ_supp, hθ_one⟩ :=
      exists_smooth_one_on_compact_in_Ioo isCompact_Icc hIcc_sub
    have hK_Ioo : K ⊆ Set.Ioo a' b' := fun x hx ↦
      ⟨ha'_lt.trans_le (csInf_le hK.bddBelow hx),
        (le_csSup hK.bddAbove hx).trans_lt hlt_b'⟩
    have hθ_deriv_zero : ∀ (l : ℕ), 1 ≤ l → ∀ x ∈ Set.Ioo a' b', iteratedDeriv l θ x = 0 := by
      intro l hl x hx
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hl
      have hcongr_m : ∀ k, ∀ y ∈ Set.Ioo a' b',
          iteratedDeriv k (deriv θ) y = iteratedDeriv k (0 : ℝ → ℝ) y := by
        intro k
        induction k with
        | zero =>
          intro y hy
          have hy_ev : θ =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) :=
            Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hy) fun z hz ↦
              hθ_one z (Set.Ioo_subset_Icc_self hz)
          simpa using
            (hy_ev.deriv.trans (Eventually.of_forall fun _ ↦ deriv_const _ _)).self_of_nhds
        | succ k ih =>
          intro y hy
          have hev_k : iteratedDeriv k (deriv θ) =ᶠ[𝓝 y] iteratedDeriv k (0 : ℝ → ℝ) :=
            Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hy) fun z hz ↦ ih z hz
          rw [iteratedDeriv_succ, iteratedDeriv_succ, hev_k.deriv_eq]
      rw [iteratedDeriv_succ', hcongr_m m x hx]
      simp [iteratedDeriv_const_zero]
    refine ⟨θ, hθ_cd, hθ_bd, hθ_cpt, hθ_supp,
      fun x hx ↦ hθ_one x (Set.Ioo_subset_Icc_self (hK_Ioo hx)), fun l f hf hl x ↦ ?_⟩
    by_cases hx : x ∈ tsupport f
    · rw [hθ_deriv_zero l hl x (hK_Ioo (hf hx)), mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]

private lemma scaledOp_comp_eq_zero_of_pointwise {φ : H →ₗ.[ℂ] H} (hφ : IsSelfAdjoint φ)
    (s α : ℝ) {f g : ℝ → ℝ} (hf_m : Measurable f) (hf_b : ∃ M, ∀ x, |f x| ≤ M)
    (hg_m : Measurable g) (hg_b : ∃ M, ∀ x, |g x| ≤ M)
    (hprod : ∀ x, f x * g x = 0) :
    (scaledOp φ hφ s α f hf_m hf_b).comp (scaledOp φ hφ s α g hg_m hg_b) = 0 := by
  have h0b : ∃ M, ∀ x, |(f * g) x| ≤ M := ⟨0, fun x ↦ by simp [Pi.mul_apply, hprod x]⟩
  rw [← scaledOp_mul φ hφ s α hf_m hf_b hg_m hg_b h0b]
  have hfg : f * g = 0 := funext hprod
  simp [hfg]

private lemma scaledOp_comp_eq_of_pointwise {φ : H →ₗ.[ℂ] H} (hφ : IsSelfAdjoint φ)
    (s α : ℝ) {f g : ℝ → ℝ} (hf_m : Measurable f) (hf_b : ∃ M, ∀ x, |f x| ≤ M)
    (hg_m : Measurable g) (hg_b : ∃ M, ∀ x, |g x| ≤ M)
    (hprod : ∀ x, f x * g x = f x) :
    (scaledOp φ hφ s α f hf_m hf_b).comp (scaledOp φ hφ s α g hg_m hg_b) =
      scaledOp φ hφ s α f hf_m hf_b := by
  rw [← scaledOp_mul φ hφ s α hf_m hf_b hg_m hg_b (let ⟨M, hM⟩ := hf_b; ⟨M, fun x ↦ by
    rw [Pi.mul_apply, hprod x]; exact hM x⟩)]
  congr 1; exact funext hprod

private lemma tsupport_sq_subset {f : ℝ → ℝ} :
    tsupport (fun x ↦ (f x) ^ 2) ⊆ tsupport f :=
  closure_mono fun x hx ↦ by simpa [Function.mem_support, sq_eq_zero_iff] using hx

private lemma tsupport_iteratedDeriv_subset_of_tsupport {f : ℝ → ℝ} {s : Set ℝ}
    (hsupp : tsupport f ⊆ s) (l : ℕ) : tsupport (iteratedDeriv l f) ⊆ s := by
  refine Set.Subset.trans ?_ hsupp
  clear hsupp
  induction l with
  | zero => simp
  | succ l ih => rw [iteratedDeriv_succ]; exact Set.Subset.trans _root_.tsupport_deriv_subset ih

private lemma hasCompactSupport_iteratedDeriv_of_tsupport {f : ℝ → ℝ} {a b : ℝ}
    (hsupp : tsupport f ⊆ Set.Ioo a b) (l : ℕ) : HasCompactSupport (iteratedDeriv l f) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
    ((tsupport_iteratedDeriv_subset_of_tsupport hsupp l).trans Set.Ioo_subset_Icc_self)

private lemma isAstloCutoff_deriv_ge_finset {δ : ℝ} (n : ℕ)
    (F : ℕ → ℝ → ℝ) (hF_cont : ∀ k, Continuous (F k))
    (hF_supp : ∀ k ∈ Finset.Icc 2 n, tsupport (F k) ⊆ Set.Ioo 0 δ) :
    ∃ (ξ : ℕ → ℝ → ℝ), (∀ k, IsAstloCutoff δ (ξ k)) ∧
      ∀ k ∈ Finset.Icc 2 n, ∀ x, F k x ≤ deriv (ξ k) x := by
  classical
  have hex : ∀ k : ℕ, ∃ ξk : ℝ → ℝ, IsAstloCutoff δ ξk ∧
      (k ∈ Finset.Icc 2 n → ∀ x, F k x ≤ deriv ξk x) := fun k ↦ by
    by_cases hk : k ∈ Finset.Icc 2 n
    · obtain ⟨ξk, hξk, hle⟩ := exists_isAstloCutoff_deriv_ge (hF_cont k) (hF_supp k hk)
      exact ⟨ξk, hξk, fun _ ↦ hle⟩
    · have hd : deriv (0 : ℝ → ℝ) = 0 := funext fun _ ↦ deriv_const _ (0 : ℝ)
      have hsq : (fun x : ℝ ↦ Real.sqrt (deriv (0 : ℝ → ℝ) x)) = 0 := by ext x; simp [hd]
      refine ⟨0, ⟨contDiff_const, fun _ ↦ le_rfl, by simp, fun _ ↦ by simp [hd],
        by rw [hsq]; exact contDiff_const, by rw [hsq]; exact HasCompactSupport.zero,
        by rw [hd]; simp⟩, fun h ↦ absurd h hk⟩
  choose ξ hξ hle using hex
  exact ⟨ξ, hξ, hle⟩

omit [CompleteSpace H] in
private lemma finset_sum_le_finset_sum {ι : Type*} (S : Finset ι) (f g : ι → H →L[ℂ] H)
    (h : ∀ i ∈ S, f i ≤ g i) : ∑ i ∈ S, f i ≤ ∑ i ∈ S, g i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact add_le_add (h a (Finset.mem_insert_self a S))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma scaledOp_sq_eq_comp_self (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) (s α : ℝ)
    (f : ℝ → ℝ) (hf_m : Measurable f) {M : ℝ} (hfM : ∀ x, |f x| ≤ M) :
    let hsq_m : Measurable (fun x ↦ (f x) ^ 2) := hf_m.pow_const 2
    let hsq_b : ∃ M', ∀ x, |(f x) ^ 2| ≤ M' := ⟨M ^ 2, fun x ↦ by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hfM x) 2⟩
    scaledOp φ hφ s α f hf_m ⟨M, hfM⟩ ∘L scaledOp φ hφ s α f hf_m ⟨M, hfM⟩ =
      scaledOp φ hφ s α (fun x ↦ (f x) ^ 2) hsq_m hsq_b := by
  refine (scaledOp_mul φ hφ s α hf_m ⟨M, hfM⟩ hf_m ⟨M, hfM⟩ ?_).symm.trans ?_
  · exact ⟨M ^ 2, fun x ↦ by
      rw [Pi.mul_apply, ← sq, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hfM x) 2⟩
  · congr 1; ext x; simp [sq]

end EstimateHelpers

/-! ### 2. Symmetrized Multiple-Commutator Bounds (`lem5.1`) -/

section CommutatorBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma scaledOp_commutator_step_one (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ)
    {B : ℕ → H →L[ℂ] H} {ν n : ℕ} (hn1 : 1 ≤ n) (hν : n + 1 ≤ ν)
    (hB : LinearPMap.IsIteratedCommutatorSeq φ B n)
    {κ δ : ℝ}
    (hκ : (((2 : ℝ)⁻¹ : ℝ) : ℂ) • ((I : ℂ) • B 1 + ((I : ℂ) • B 1).adjoint) ≤
      (κ : ℂ) • (1 : H →L[ℂ] H))
    {χ : ℝ → ℝ} (hχ : IsAstloCutoff δ χ)
    {Mdχ : ℝ} (hdχM : ∀ x, |deriv χ x| ≤ Mdχ)
    {u : ℝ → ℝ} (hu_cd : ContDiff ℝ ∞ u) (hsu : ∀ x, u x ^ 2 = deriv χ x)
    (hu_sym : LinearPMap.IsWeightedHelfferSjostrandSymbol ν 1 u)
    {Mu_d : ℕ → ℝ} (hMu_d_nn : ∀ l, 0 ≤ Mu_d l) (hMu_d : ∀ l x, |iteratedDeriv l u x| ≤ Mu_d l)
    {χ_hs : ℝ → ℝ} (hχ_hs : LinearPMap.IsHelfferSjostrandCutoff χ_hs)
    {Crem_u : ℝ}
    (hRem_u_bd : ∀ (ψ : H →ₗ.[ℂ] H), IsSelfAdjoint ψ → ∀ (B₀ : H →L[ℂ] H),
      ‖LinearPMap.hsCommutatorRemLeft ψ B₀ u χ_hs (ν + 1) (n - 1)‖ ≤
        Crem_u * ‖B₀‖ * LinearPMap.hsWeightedNorm ν n u)
    {s : ℝ} (hs : 0 < s) (α : ℝ) :
    let Aχ' := scaledOp φ hφ s α (deriv χ)
      (hχ.contDiff.continuous_deriv (by simp)).measurable hχ.exists_abs_deriv_le
    let C_op : ℕ → H →L[ℂ] H := fun k ↦ (I : ℂ) • B k
    let sum1 := (((s⁻¹ : ℝ) ^ 1 / (Nat.factorial 1 : ℝ) : ℝ) : ℂ) • (Aχ' ∘L C_op 1)
    let RemConst_u := Crem_u * ‖B (n + 1)‖ * LinearPMap.hsWeightedNorm ν n u
    let C_u_rem := (2 : ℝ)⁻¹ * (Mdχ + RemConst_u ^ 2)
    ((((2 : ℝ)⁻¹ : ℝ) : ℂ) • (sum1 + sum1.adjoint)) ≤
      ((κ * s⁻¹ : ℝ) : ℂ) • Aχ' +
        (∑ l ∈ Finset.Icc 1 (n - 1),
          (((2 : ℝ)⁻¹ * (s⁻¹) ^ (l + 1) / (Nat.factorial l : ℝ) : ℝ) : ℂ) •
            (Aχ' + ((‖B (1 + l)‖ ^ 2 : ℝ) : ℂ) •
              scaledOp φ hφ s α (fun x ↦ (iteratedDeriv l u x) ^ 2)
                ((hu_cd.continuous_iteratedDeriv l (by simp)).pow 2).measurable
                ⟨(Mu_d l) ^ 2, fun x ↦ by
                  rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
                  exact pow_le_pow_left₀ (abs_nonneg _) (hMu_d l x) 2⟩)) +
        ((C_u_rem * (s⁻¹) ^ (n + 1) : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
  intro Aχ' C_op sum1 RemConst_u C_u_rem
  have hC_seq : LinearPMap.IsIteratedCommutatorSeq φ C_op n :=
    isIteratedCommutatorSeq_ComplexI_smul hB
  have hC_norm (k : ℕ) : ‖C_op k‖ = ‖B k‖ := by
    dsimp only [C_op]; rw [norm_smul, Complex.norm_I, one_mul]
  let Au : H →L[ℂ] H := scaledOp φ hφ s α u hu_cd.continuous.measurable ⟨Mu_d 0, hMu_d 0⟩
  have hAu_sa : _root_.IsSelfAdjoint Au := isSelfAdjoint_scaledOp φ hφ s α u _ _
  have hAu_adj : Au.adjoint = Au := scaledOp_adjoint φ hφ s α u _ _
  have hAu_sq : Au.comp Au = Aχ' := by
    have hprod_eq : u * u = deriv χ := funext fun x ↦ by rw [Pi.mul_apply, ← sq, hsu x]
    have h1 := (scaledOp_mul φ hφ s α hu_cd.continuous.measurable ⟨Mu_d 0, hMu_d 0⟩
      hu_cd.continuous.measurable ⟨Mu_d 0, hMu_d 0⟩
      ⟨Mdχ, fun x ↦ by rw [Pi.mul_apply, ← sq, hsu x]; exact hdχM x⟩).symm
    exact h1.trans (by congr 1)
  have hI_rew : ((((2 : ℝ)⁻¹ : ℝ) : ℂ) • (sum1 + sum1.adjoint)) =
      ((s⁻¹ : ℝ) : ℂ) • (Au ∘L ((((2 : ℝ)⁻¹ : ℝ) : ℂ) • (C_op 1 + (C_op 1).adjoint)) ∘L Au) +
      (((2 : ℝ)⁻¹ * s⁻¹ : ℝ) : ℂ) •
        (Au ∘L (-(C_op 1 ∘L Au - Au ∘L C_op 1)) +
          (-(C_op 1 ∘L Au - Au ∘L C_op 1)).adjoint ∘L Au) := by
    dsimp only [sum1]
    rw [pow_one, Nat.factorial_one, Nat.cast_one, div_one, ← hAu_sq,
      adjoint_smul_clm, Complex.conj_ofReal, ContinuousLinearMap.adjoint_comp,
      ← ContinuousLinearMap.comp_assoc, ContinuousLinearMap.adjoint_comp, hAu_adj,
      ← smul_add, smul_smul, ← Complex.ofReal_mul]
    have halg : (Au ∘L Au) ∘L C_op 1 + (C_op 1).adjoint ∘L (Au ∘L Au) =
        Au ∘L (C_op 1 + (C_op 1).adjoint) ∘L Au +
          (Au ∘L (-(C_op 1 ∘L Au - Au ∘L C_op 1)) +
            (-(C_op 1 ∘L Au - Au ∘L C_op 1)).adjoint ∘L Au) := by
      rw [adjoint_neg_clm, adjoint_sub_clm, ContinuousLinearMap.adjoint_comp,
        ContinuousLinearMap.adjoint_comp, hAu_adj]
      ext x; simp [ContinuousLinearMap.comp_apply]; abel
    simp only [ContinuousLinearMap.comp_assoc] at halg ⊢
    rw [halg, smul_add,
      ContinuousLinearMap.smul_comp ((((2 : ℝ)⁻¹ : ℝ) : ℂ)) (C_op 1 + (C_op 1).adjoint) Au,
      ContinuousLinearMap.comp_smul Au ((((2 : ℝ)⁻¹ : ℝ) : ℂ)) ((C_op 1 + (C_op 1).adjoint) ∘L Au),
      smul_smul, ← Complex.ofReal_mul, mul_comm s⁻¹ (2 : ℝ)⁻¹]
  have hI_main_le : ((s⁻¹ : ℝ) : ℂ) •
      (Au ∘L ((((2 : ℝ)⁻¹ : ℝ) : ℂ) • (C_op 1 + (C_op 1).adjoint)) ∘L Au) ≤
      ((κ * s⁻¹ : ℝ) : ℂ) • Aχ' := by
    have hconj := sym_conj_le_smul_self_sq_of_le hAu_sa hκ
    rw [hAu_sq] at hconj
    refine (smul_le_smul_of_nonneg_left hconj (inv_nonneg.mpr hs.le)).trans_eq ?_
    rw [smul_smul, ← Complex.ofReal_mul, mul_comm s⁻¹ κ]
  have hC1_comm : LinearPMap.HasBoundedCommutatorCLM φ (C_op 1) ((fun l ↦ C_op (1 + l)) 1) := by
    simpa using hC_seq 1 le_rfl hn1
  have hC1_exp := LinearPMap.commutator_scaledSpectralOp_expansion_left hφ hC1_comm
    (hC_seq.shift le_rfl) (by omega : (n - 1) + 1 ≤ ν) hs α hu_sym (hMu_d_nn 0) (hMu_d 0) hχ_hs
  have hAu_eq_spec : Au = LinearPMap.scaledSpectralOp φ hφ s α
      (TauCeti.BoundedBorelFunction.ofFunction (fun r ↦ (u r : ℂ))
        (Complex.continuous_ofReal.measurable.comp hu_sym.contDiff.continuous.measurable)
        ⟨Mu_d 0, hMu_d_nn 0, fun r ↦ by simpa [Complex.norm_real] using hMu_d 0 r⟩) :=
    scaledOp_eq_scaledSpectralOp φ hφ s α hu_sym (hMu_d_nn 0) (hMu_d 0)
  dsimp only at hC1_exp
  rw [← hAu_eq_spec] at hC1_exp
  let Ru_rem := LinearPMap.hsCommutatorRemLeft (LinearPMap.affineRescale φ hφ s α)
    ((fun l ↦ C_op (1 + l)) (n - 1 + 1)) u χ_hs (ν + 1) (n - 1)
  have hRu_rem_norm : ‖Ru_rem‖ ≤ RemConst_u := by
    have h1 := hRem_u_bd (LinearPMap.affineRescale φ hφ s α)
      (LinearPMap.isSelfAdjoint_affineRescale φ hφ s α) ((fun l ↦ C_op (1 + l)) (n - 1 + 1))
    have hidx : 1 + (n - 1 + 1) = n + 1 := by omega
    dsimp only [Ru_rem] at h1 ⊢
    simp only [hidx] at h1 ⊢
    rwa [hC_norm (n + 1)] at h1
  let Au_d (l : ℕ) : H →L[ℂ] H := scaledOp φ hφ s α (iteratedDeriv l u)
    (hu_cd.continuous_iteratedDeriv l (by simp)).measurable ⟨Mu_d l, hMu_d l⟩
  have hDu_split : -(C_op 1 ∘L Au - Au ∘L C_op 1) =
      (∑ l ∈ Finset.Icc 1 (n - 1),
        (((s⁻¹ : ℝ) ^ l / (Nat.factorial l : ℝ) : ℝ) : ℂ) •
          ((((-(-1 : ℂ) ^ (l - 1)) • C_op (1 + l))) ∘L Au_d l)) +
      (((s⁻¹ : ℝ) ^ n : ℝ) : ℂ) • ((-(-1 : ℂ) ^ (n - 1)) • Ru_rem) := by
    rw [hC1_exp, LinearPMap.hsExpansionLeftOp_def, neg_add, ← Finset.sum_neg_distrib]
    congr 1
    · rw [← Finset.sum_attach (Finset.Icc 1 (n - 1)) (fun l ↦
        (((s⁻¹ : ℝ) ^ l / (Nat.factorial l : ℝ) : ℝ) : ℂ) •
          ((((-(-1 : ℂ) ^ (l - 1)) • C_op (1 + l))) ∘L Au_d l))]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hl1 := (Finset.mem_Icc.mp l.2).1
      have hln := (Finset.mem_Icc.mp l.2).2
      have hAu_dl : LinearPMap.scaledSpectralOp φ hφ s α
          (LinearPMap.boundedBorelIteratedDeriv (hu_sym.mono_order hl1) (by omega)) =
          Au_d l.1 :=
        (scaledOp_iteratedDeriv_eq_scaledSpectralOp φ hφ s α hl1 (by omega) hu_sym _ _).symm
      rw [hAu_dl,
        ContinuousLinearMap.smul_comp ((-(-1 : ℂ) ^ (l.1 - 1))) (C_op (1 + l.1)) (Au_d l.1),
        smul_smul, ← neg_smul]
      congr 1; push_cast; ring
    · dsimp only [Ru_rem]
      rw [Nat.sub_add_cancel hn1, smul_smul, ← neg_smul]
      congr 1; push_cast; ring
  have hDu_sym_eq : (((2 : ℝ)⁻¹ * s⁻¹ : ℝ) : ℂ) •
      (Au ∘L (-(C_op 1 ∘L Au - Au ∘L C_op 1)) +
        (-(C_op 1 ∘L Au - Au ∘L C_op 1)).adjoint ∘L Au) =
      (∑ l ∈ Finset.Icc 1 (n - 1),
        (((2 : ℝ)⁻¹ * (s⁻¹) ^ (l + 1) / (Nat.factorial l : ℝ) : ℝ) : ℂ) •
          (Au.adjoint ∘L (((-(-1 : ℂ) ^ (l - 1)) • C_op (1 + l)) ∘L Au_d l) +
            ((((-(-1 : ℂ) ^ (l - 1)) • C_op (1 + l)) ∘L Au_d l)).adjoint ∘L Au)) +
      (((2 : ℝ)⁻¹ * (s⁻¹) ^ (n + 1) : ℝ) : ℂ) •
        (Au.adjoint ∘L ((-(-1 : ℂ) ^ (n - 1)) • Ru_rem) +
          ((-(-1 : ℂ) ^ (n - 1)) • Ru_rem).adjoint ∘L Au) := by
    have hcomb_sc {a b c : ℝ} (hab : a * b = c) (X : H →L[ℂ] H) :
        (a : ℂ) • (Au ∘L ((b : ℂ) • X) + ((b : ℂ) • X).adjoint ∘L Au) =
          (c : ℂ) • (Au ∘L X + X.adjoint ∘L Au) := by
      rw [ContinuousLinearMap.comp_smul, adjoint_smul_clm, Complex.conj_ofReal,
        ContinuousLinearMap.smul_comp, ← smul_add, smul_smul, ← Complex.ofReal_mul, hab]
    rw [hDu_split, ContinuousLinearMap.comp_add, adjoint_add_clm, ContinuousLinearMap.add_comp,
      comp_sum_clm, adjoint_sum_clm, sum_comp_clm, add_add_add_comm, ← Finset.sum_add_distrib,
      smul_add, Finset.smul_sum, hAu_adj]
    congr 1
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      exact hcomb_sc (by rw [pow_succ']; ring) _
    · exact hcomb_sc (by rw [pow_succ']; ring) _
  have hI_rest_sum_le : (∑ l ∈ Finset.Icc 1 (n - 1),
      (((2 : ℝ)⁻¹ * (s⁻¹) ^ (l + 1) / (Nat.factorial l : ℝ) : ℝ) : ℂ) •
        (Au.adjoint ∘L (((-(-1 : ℂ) ^ (l - 1)) • C_op (1 + l)) ∘L Au_d l) +
          ((((-(-1 : ℂ) ^ (l - 1)) • C_op (1 + l)) ∘L Au_d l)).adjoint ∘L Au)) ≤
      ∑ l ∈ Finset.Icc 1 (n - 1),
        (((2 : ℝ)⁻¹ * (s⁻¹) ^ (l + 1) / (Nat.factorial l : ℝ) : ℝ) : ℂ) •
          (Aχ' + ((‖B (1 + l)‖ ^ 2 : ℝ) : ℂ) •
            scaledOp φ hφ s α (fun x ↦ (iteratedDeriv l u x) ^ 2)
              ((hu_cd.continuous_iteratedDeriv l (by simp)).pow 2).measurable
              ⟨(Mu_d l) ^ 2, fun x ↦ by
                rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) (hMu_d l x) 2⟩) := by
    refine finset_sum_le_finset_sum _ _ _ fun l _ ↦ ?_
    refine smul_le_smul_of_nonneg_left (adjoint_comp_sym_le.trans_eq ?_) (by positivity)
    have hnormB : ‖(-(-1 : ℂ) ^ (l - 1)) • C_op (1 + l)‖ = ‖B (1 + l)‖ := by
      rw [norm_smul, norm_neg, norm_pow, norm_neg, norm_one, one_pow, one_mul, hC_norm]
    have hP2 : Au.adjoint ∘L Au = Aχ' := by rw [hAu_adj]; exact hAu_sq
    have hQ2 : (Au_d l).adjoint ∘L Au_d l =
        scaledOp φ hφ s α (fun x ↦ (iteratedDeriv l u x) ^ 2)
          ((hu_cd.continuous_iteratedDeriv l (by simp)).pow 2).measurable
          ⟨(Mu_d l) ^ 2, fun x ↦ by
            rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hMu_d l x) 2⟩ := by
      rw [scaledOp_adjoint]
      exact scaledOp_sq_eq_comp_self φ hφ s α (iteratedDeriv l u) _ (hMu_d l)
    rw [hnormB, hP2, hQ2]
  have hI_rem_le : (((2 : ℝ)⁻¹ * (s⁻¹) ^ (n + 1) : ℝ) : ℂ) •
      (Au.adjoint ∘L ((-(-1 : ℂ) ^ (n - 1)) • Ru_rem) +
        ((-(-1 : ℂ) ^ (n - 1)) • Ru_rem).adjoint ∘L Au) ≤
      ((C_u_rem * (s⁻¹) ^ (n + 1) : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
    have h1 : Au.adjoint ∘L ((-(-1 : ℂ) ^ (n - 1)) • Ru_rem) +
        ((-(-1 : ℂ) ^ (n - 1)) • Ru_rem).adjoint ∘L Au ≤
        Au.adjoint ∘L Au + ((-(-1 : ℂ) ^ (n - 1)) • Ru_rem).adjoint ∘L
          ((-(-1 : ℂ) ^ (n - 1)) • Ru_rem) := adjoint_comp_add_comp_adjoint_le _ _
    have hP2 : Au.adjoint ∘L Au ≤ (Mdχ : ℂ) • (1 : H →L[ℂ] H) := by
      rw [hAu_adj, hAu_sq]
      exact scaledOp_le_smul_one φ hφ s α _ _ fun x ↦ (le_abs_self _).trans (hdχM x)
    have hQ_norm : ‖((-(-1 : ℂ) ^ (n - 1)) • Ru_rem).adjoint ∘L
        ((-(-1 : ℂ) ^ (n - 1)) • Ru_rem)‖ ≤ RemConst_u ^ 2 := by
      have hnr : ‖(-(-1 : ℂ) ^ (n - 1)) • Ru_rem‖ ≤ RemConst_u := by
        rwa [norm_smul, norm_neg, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      rw [LinearIsometryEquiv.norm_map, ← sq]
      exact pow_le_pow_left₀ (norm_nonneg _) hnr 2
    have hQ2 : ((-(-1 : ℂ) ^ (n - 1)) • Ru_rem).adjoint ∘L
        ((-(-1 : ℂ) ^ (n - 1)) • Ru_rem) ≤ ((RemConst_u ^ 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H) :=
      selfAdjoint_le_smul_one_of_norm_le (by
        rw [ContinuousLinearMap.isSelfAdjoint_iff', ContinuousLinearMap.adjoint_comp,
          ContinuousLinearMap.adjoint_adjoint]) hQ_norm
    refine (smul_le_smul_of_nonneg_left (h1.trans (add_le_add hP2 hQ2)) (by positivity)).trans_eq ?_
    rw [← add_smul, ← Complex.ofReal_add, smul_smul, ← Complex.ofReal_mul]
    congr 1; congr 1; dsimp only [C_u_rem]; ring
  rw [hI_rew, hDu_sym_eq]
  have hcomb := add_le_add hI_main_le (add_le_add hI_rest_sum_le hI_rem_le)
  exact hcomb.trans_eq (by abel)

private lemma scaledOp_commutator_step_two (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ)
    {B : ℕ → H →L[ℂ] H} {ν n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) (hν : n + 1 ≤ ν)
    (hB : LinearPMap.IsIteratedCommutatorSeq φ B n)
    {δ : ℝ} {χ : ℝ → ℝ} (hχ : IsAstloCutoff δ χ) {Mχ_k : ℝ} (hMχ_k_nn : 0 ≤ Mχ_k)
    (hMχ_k : ∀ x, |iteratedDeriv k χ x| ≤ Mχ_k)
    {θk : ℝ → ℝ} (hθ_cd : ContDiff ℝ ∞ θk) (hθ_bd : ∀ x, 0 ≤ θk x ∧ θk x ≤ 1)
    (hθ_one : ∀ x ∈ tsupport (iteratedDeriv k χ), θk x = 1)
    (hθ_orth : ∀ l : ℕ, 1 ≤ l → ∀ x, iteratedDeriv k χ x * iteratedDeriv l θk x = 0)
    (hθ_sym : LinearPMap.IsWeightedHelfferSjostrandSymbol ν 1 θk)
    {χ_hs : ℝ → ℝ} (hχ_hs : LinearPMap.IsHelfferSjostrandCutoff χ_hs)
    {Crem_k : ℝ} (hRem_k_bd : ∀ (ψ : H →ₗ.[ℂ] H), IsSelfAdjoint ψ → ∀ (B₀ : H →L[ℂ] H),
      ‖LinearPMap.hsCommutatorRemRight ψ B₀ θk χ_hs (ν + 1) (n - k)‖ ≤ Crem_k * ‖B₀‖)
    {s : ℝ} (hs : 0 < s) (α : ℝ) :
    let Aχ_k := scaledOp φ hφ s α (iteratedDeriv k χ)
      (hχ.contDiff.continuous_iteratedDeriv k (by simp)).measurable ⟨Mχ_k, hMχ_k⟩
    let C_op : ℕ → H →L[ℂ] H := fun j ↦ (I : ℂ) • B j
    let sumTerm := (((s⁻¹ : ℝ) ^ k / (Nat.factorial k : ℝ) : ℝ) : ℂ) • (Aχ_k ∘L C_op k)
    ((((2 : ℝ)⁻¹ : ℝ) : ℂ) • (sumTerm + sumTerm.adjoint)) ≤
      (((2 : ℝ)⁻¹ * (s⁻¹) ^ k / (Nat.factorial k : ℝ) : ℝ) : ℂ) •
        (scaledOp φ hφ s α (fun x ↦ (iteratedDeriv k χ x) ^ 2)
          ((hχ.contDiff.continuous_iteratedDeriv k (by simp)).pow 2).measurable
          ⟨Mχ_k ^ 2, fun x ↦ by
            rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hMχ_k x) 2⟩ +
          ((‖B k‖ ^ 2 : ℝ) : ℂ) • scaledOp φ hφ s α (fun x ↦ (θk x) ^ 2)
            (hθ_cd.continuous.pow 2).measurable
            ⟨1, fun x ↦ by
              rw [abs_of_nonneg (sq_nonneg _)]
              exact pow_le_one₀ (hθ_bd x).1 (hθ_bd x).2⟩) +
        (((Mχ_k * (Crem_k * ‖B (n + 1)‖) / (Nat.factorial k : ℝ)) *
          (s⁻¹) ^ (n + 1) : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
  intro Aχ_k C_op sumTerm
  have hk1 : 1 ≤ k := by omega
  have hC_seq : LinearPMap.IsIteratedCommutatorSeq φ C_op n :=
    isIteratedCommutatorSeq_ComplexI_smul hB
  have hC_norm (j : ℕ) : ‖C_op j‖ = ‖B j‖ := by
    dsimp only [C_op]; rw [norm_smul, Complex.norm_I, one_mul]
  have hθ_b : ∃ M, ∀ x, |θk x| ≤ M :=
    ⟨1, fun x ↦ by rw [abs_of_nonneg (hθ_bd x).1]; exact (hθ_bd x).2⟩
  let Aθ : H →L[ℂ] H := scaledOp φ hφ s α θk hθ_cd.continuous.measurable hθ_b
  have hAχ_adj : Aχ_k.adjoint = Aχ_k := scaledOp_adjoint φ hφ s α (iteratedDeriv k χ) _ _
  have hAθ_adj : Aθ.adjoint = Aθ := scaledOp_adjoint φ hφ s α θk _ _
  have hcomp_one : Aχ_k ∘L Aθ = Aχ_k := by
    refine scaledOp_comp_eq_of_pointwise hφ s α _ _ _ _ fun x ↦ ?_
    by_cases hx : x ∈ tsupport (iteratedDeriv k χ)
    · rw [hθ_one x hx, mul_one]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  have hCk_comm : LinearPMap.HasBoundedCommutatorCLM φ (C_op k) ((fun l ↦ C_op (k + l)) 1) := by
    simpa using hC_seq k hk1 hkn
  have hθ_eq_spec : Aθ = LinearPMap.scaledSpectralOp φ hφ s α
      (TauCeti.BoundedBorelFunction.ofFunction (fun r ↦ (θk r : ℂ))
        (Complex.continuous_ofReal.measurable.comp hθ_sym.contDiff.continuous.measurable)
        ⟨1, zero_le_one, fun r ↦ by
          simpa [Complex.norm_real, abs_of_nonneg (hθ_bd r).1] using (hθ_bd r).2⟩) :=
    scaledOp_eq_scaledSpectralOp φ hφ s α hθ_sym zero_le_one
      fun r ↦ by rw [abs_of_nonneg (hθ_bd r).1]; exact (hθ_bd r).2
  have hCk_exp := LinearPMap.commutator_scaledSpectralOp_expansion_right hφ hCk_comm
    (hC_seq.shift hk1) (by omega : (n - k) + 1 ≤ ν) hs α hθ_sym zero_le_one
    (fun r ↦ by rw [abs_of_nonneg (hθ_bd r).1]; exact (hθ_bd r).2) hχ_hs
  dsimp only at hCk_exp
  rw [← hθ_eq_spec] at hCk_exp
  let Rk_rem := LinearPMap.hsCommutatorRemRight (LinearPMap.affineRescale φ hφ s α)
    ((fun l ↦ C_op (k + l)) (n - k + 1)) θk χ_hs (ν + 1) (n - k)
  have hRk_rem_norm : ‖Rk_rem‖ ≤ Crem_k * ‖B (n + 1)‖ := by
    have hidx : k + (n - k + 1) = n + 1 := by omega
    have h1 := hRem_k_bd (LinearPMap.affineRescale φ hφ s α)
      (LinearPMap.isSelfAdjoint_affineRescale φ hφ s α) ((fun l ↦ C_op (k + l)) (n - k + 1))
    simpa only [Rk_rem, hidx, hC_norm] using h1
  have hAck_cancel : Aχ_k ∘L (C_op k ∘L Aθ - Aθ ∘L C_op k) =
      (((s⁻¹ : ℝ) ^ (n - k + 1) : ℝ) : ℂ) • (Aχ_k ∘L Rk_rem) := by
    rw [hCk_exp, LinearPMap.hsExpansionRightOp_def, ContinuousLinearMap.comp_add,
      ContinuousLinearMap.comp_smul, comp_sum_clm]
    have hsum0 : ∑ l ∈ (Finset.Icc 1 (n - k)).attach,
        Aχ_k ∘L ((((s⁻¹ : ℝ) ^ l.1 / (Nat.factorial l.1 : ℝ) : ℝ) : ℂ) •
          (LinearPMap.scaledSpectralOp φ hφ s α (LinearPMap.boundedBorelIteratedDeriv
            (hθ_sym.mono_order (Finset.mem_Icc.mp l.2).1)
            (by have := (Finset.mem_Icc.mp l.2).2; omega)) ∘L C_op (k + l.1))) = 0 := by
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      have hl1 := (Finset.mem_Icc.mp l.2).1
      have hln := (Finset.mem_Icc.mp l.2).2
      obtain ⟨Mθl, -, hMθl⟩ :=
        (hθ_sym.mono_order hl1).exists_bound_iteratedDeriv (by omega : l.1 ≤ ν + 1)
      have hθl_eq : LinearPMap.scaledSpectralOp φ hφ s α (LinearPMap.boundedBorelIteratedDeriv
          (hθ_sym.mono_order hl1) (by omega)) =
          scaledOp φ hφ s α (iteratedDeriv l.1 θk)
            ((hθ_cd.continuous_iteratedDeriv l.1 (by simp)).measurable) ⟨Mθl, hMθl⟩ :=
        (scaledOp_iteratedDeriv_eq_scaledSpectralOp φ hφ s α hl1 (by omega) hθ_sym _ _).symm
      rw [hθl_eq, ContinuousLinearMap.comp_smul, ← ContinuousLinearMap.comp_assoc,
        scaledOp_comp_eq_zero_of_pointwise hφ s α _ _ _ _ (hθ_orth l.1 hl1),
        ContinuousLinearMap.zero_comp, smul_zero]
    rw [hsum0, zero_add]
  have hAC_eq : Aχ_k ∘L C_op k =
      Aχ_k ∘L (C_op k ∘L Aθ) + (((s⁻¹ : ℝ) ^ (n - k + 1) : ℝ) : ℂ) • (-(Aχ_k ∘L Rk_rem)) := by
    have h1 : Aχ_k ∘L C_op k = (Aχ_k ∘L Aθ) ∘L C_op k := by rw [hcomp_one]
    have h2 : Aχ_k ∘L (C_op k ∘L Aθ) - (Aχ_k ∘L Aθ) ∘L C_op k =
        Aχ_k ∘L (C_op k ∘L Aθ - Aθ ∘L C_op k) := by
      rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_assoc]
    have h3 : (Aχ_k ∘L Aθ) ∘L C_op k =
        Aχ_k ∘L (C_op k ∘L Aθ) - Aχ_k ∘L (C_op k ∘L Aθ - Aθ ∘L C_op k) := by
      rw [← h2]; abel
    rw [h1, h3, hAck_cancel, sub_eq_add_neg, ← smul_neg]
  have hsplit : ((((2 : ℝ)⁻¹ : ℝ) : ℂ) • (sumTerm + sumTerm.adjoint)) =
      (((2 : ℝ)⁻¹ * (s⁻¹) ^ k / (Nat.factorial k : ℝ) : ℝ) : ℂ) •
        (Aχ_k.adjoint ∘L (C_op k ∘L Aθ) + (C_op k ∘L Aθ).adjoint ∘L Aχ_k) +
      (((s⁻¹) ^ (n + 1) / (Nat.factorial k : ℝ) : ℝ) : ℂ) •
        ((((2 : ℝ)⁻¹ : ℝ) : ℂ) • ((-(Aχ_k ∘L Rk_rem)) + (-(Aχ_k ∘L Rk_rem)).adjoint)) := by
    have hsum_eq : sumTerm =
        (((s⁻¹ : ℝ) ^ k / (Nat.factorial k : ℝ) : ℝ) : ℂ) • (Aχ_k ∘L (C_op k ∘L Aθ)) +
        (((s⁻¹ : ℝ) ^ (n + 1) / (Nat.factorial k : ℝ) : ℝ) : ℂ) • (-(Aχ_k ∘L Rk_rem)) := by
      have hk_mul : (s⁻¹ : ℝ) ^ k / (Nat.factorial k : ℝ) * (s⁻¹ : ℝ) ^ (n - k + 1) =
          (s⁻¹ : ℝ) ^ (n + 1) / (Nat.factorial k : ℝ) := by
        rw [div_mul_eq_mul_div, ← pow_add, show k + (n - k + 1) = n + 1 by omega]
      dsimp only [sumTerm]
      rw [hAC_eq, smul_add, smul_smul, ← Complex.ofReal_mul, hk_mul]
    have hadj1 : ((((s⁻¹ : ℝ) ^ k / (Nat.factorial k : ℝ) : ℝ) : ℂ) •
          (Aχ_k ∘L C_op k ∘L Aθ)).adjoint =
        (((s⁻¹ : ℝ) ^ k / (Nat.factorial k : ℝ) : ℝ) : ℂ) • ((C_op k ∘L Aθ).adjoint ∘L Aχ_k) := by
      rw [adjoint_smul_clm, Complex.conj_ofReal, ContinuousLinearMap.adjoint_comp, hAχ_adj]
    have hadj2 : ((((s⁻¹ : ℝ) ^ (n + 1) / (Nat.factorial k : ℝ) : ℝ) : ℂ) •
          (-(Aχ_k ∘L Rk_rem))).adjoint =
        (((s⁻¹ : ℝ) ^ (n + 1) / (Nat.factorial k : ℝ) : ℝ) : ℂ) • (-(Aχ_k ∘L Rk_rem)).adjoint := by
      rw [adjoint_smul_clm, Complex.conj_ofReal]
    rw [hsum_eq, adjoint_add_clm, hadj1, hadj2, hAχ_adj]
    have hcoeff1 : (((2 : ℝ)⁻¹ : ℝ) : ℂ) * (((s⁻¹ : ℝ) ^ k / (Nat.factorial k : ℝ) : ℝ) : ℂ) =
        (((2 : ℝ)⁻¹ * (s⁻¹) ^ k / (Nat.factorial k : ℝ) : ℝ) : ℂ) := by push_cast; ring
    have hrearr : (((s⁻¹ : ℝ) ^ k / (Nat.factorial k : ℝ) : ℝ) : ℂ) • (Aχ_k ∘L C_op k ∘L Aθ) +
          (((s⁻¹ : ℝ) ^ (n + 1) / (Nat.factorial k : ℝ) : ℝ) : ℂ) • (-(Aχ_k ∘L Rk_rem)) +
          ((((s⁻¹ : ℝ) ^ k / (Nat.factorial k : ℝ) : ℝ) : ℂ) • ((C_op k ∘L Aθ).adjoint ∘L Aχ_k) +
          (((s⁻¹ : ℝ) ^ (n + 1) / (Nat.factorial k : ℝ) : ℝ) : ℂ) • (-(Aχ_k ∘L Rk_rem)).adjoint) =
        (((s⁻¹ : ℝ) ^ k / (Nat.factorial k : ℝ) : ℝ) : ℂ) •
          (Aχ_k ∘L (C_op k ∘L Aθ) + (C_op k ∘L Aθ).adjoint ∘L Aχ_k) +
        (((s⁻¹ : ℝ) ^ (n + 1) / (Nat.factorial k : ℝ) : ℝ) : ℂ) •
          (-(Aχ_k ∘L Rk_rem) + (-(Aχ_k ∘L Rk_rem)).adjoint) := by
      rw [smul_add, smul_add]; abel
    rw [hrearr, smul_add, smul_smul, hcoeff1, smul_smul, smul_smul, mul_comm (((2 : ℝ)⁻¹ : ℝ) : ℂ)]
  have hmain_le : (((2 : ℝ)⁻¹ * (s⁻¹) ^ k / (Nat.factorial k : ℝ) : ℝ) : ℂ) •
      (Aχ_k.adjoint ∘L (C_op k ∘L Aθ) + (C_op k ∘L Aθ).adjoint ∘L Aχ_k) ≤
      (((2 : ℝ)⁻¹ * (s⁻¹) ^ k / (Nat.factorial k : ℝ) : ℝ) : ℂ) •
        (scaledOp φ hφ s α (fun x ↦ (iteratedDeriv k χ x) ^ 2)
          ((hχ.contDiff.continuous_iteratedDeriv k (by simp)).pow 2).measurable
          ⟨Mχ_k ^ 2, fun x ↦ by
            rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hMχ_k x) 2⟩ +
          ((‖B k‖ ^ 2 : ℝ) : ℂ) • scaledOp φ hφ s α (fun x ↦ (θk x) ^ 2)
            (hθ_cd.continuous.pow 2).measurable
            ⟨1, fun x ↦ by
              rw [abs_of_nonneg (sq_nonneg _)]
              exact pow_le_one₀ (hθ_bd x).1 (hθ_bd x).2⟩) := by
    refine smul_le_smul_of_nonneg_left (adjoint_comp_sym_le.trans_eq ?_) (by positivity)
    have hP2 : Aχ_k.adjoint ∘L Aχ_k =
        scaledOp φ hφ s α (fun x ↦ (iteratedDeriv k χ x) ^ 2)
          ((hχ.contDiff.continuous_iteratedDeriv k (by simp)).pow 2).measurable
          ⟨Mχ_k ^ 2, fun x ↦ by
            rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hMχ_k x) 2⟩ := by
      rw [hAχ_adj]
      exact scaledOp_sq_eq_comp_self φ hφ s α (iteratedDeriv k χ) _ hMχ_k
    have hQ2 : Aθ.adjoint ∘L Aθ =
        scaledOp φ hφ s α (fun x ↦ (θk x) ^ 2) (hθ_cd.continuous.pow 2).measurable
          ⟨1, fun x ↦ by
            rw [abs_of_nonneg (sq_nonneg _)]
            exact pow_le_one₀ (hθ_bd x).1 (hθ_bd x).2⟩ := by
      rw [hAθ_adj]
      exact scaledOp_sq_eq_comp_self φ hφ s α θk _
        (fun x ↦ by rw [abs_of_nonneg (hθ_bd x).1]; exact (hθ_bd x).2)
    rw [hC_norm k, hP2, hQ2]
  have hrem_norm : ‖-(Aχ_k ∘L Rk_rem)‖ ≤ Mχ_k * (Crem_k * ‖B (n + 1)‖) := by
    rw [norm_neg]
    refine (ContinuousLinearMap.opNorm_comp_le Aχ_k Rk_rem).trans ?_
    have hAχ_norm : ‖Aχ_k‖ ≤ Mχ_k := norm_scaledOp_le φ hφ s α _ _ hMχ_k_nn hMχ_k
    exact mul_le_mul hAχ_norm hRk_rem_norm (norm_nonneg _) hMχ_k_nn
  have hrem_le : (((s⁻¹) ^ (n + 1) / (Nat.factorial k : ℝ) : ℝ) : ℂ) •
        ((((2 : ℝ)⁻¹ : ℝ) : ℂ) • ((-(Aχ_k ∘L Rk_rem)) + (-(Aχ_k ∘L Rk_rem)).adjoint)) ≤
      (((Mχ_k * (Crem_k * ‖B (n + 1)‖) / (Nat.factorial k : ℝ)) *
        (s⁻¹) ^ (n + 1) : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
    refine (smul_le_smul_of_nonneg_left (half_add_adjoint_le_smul_one hrem_norm)
      (by positivity)).trans_eq ?_
    rw [smul_smul, ← Complex.ofReal_mul]
    congr 1; congr 1; ring
  rw [hsplit]
  exact add_le_add hmain_le hrem_le

/-- **Lemma 3.2 (`lem5.1`, Eq. `(4.4)`, symmetric-velocity time-independent form):** for `n ≥ 1`
and `χ ∈ IsAstloCutoff δ`, assuming only the Loewner upper bound `Re(i B 1) ≤ κ • 1` (for any
`κ : ℝ`, possibly negative), the symmetrized `n`-th order commutator expansion operator
`(I : ℂ) • hsExpansionRightOp φ hφ B s α n ...` is bounded in the Loewner order by
`κ s⁻¹ A_s(χ') + ∑_{k=2}^n s⁻ᵏ A_s(ξ_k') + C s⁻⁽ⁿ⁺¹⁾` uniformly in `s > 0` and `α : ℝ`. -/
theorem scaledOp_commutator_le_of_sym {H₀ φ : H →ₗ.[ℂ] H} (hH₀ : IsSelfAdjoint H₀)
    (hφ : IsSelfAdjoint φ)
    (hinv : ∀ z : ℂ, z.im ≠ 0 → ∀ x ∈ H₀.domain, φ.resolvent z x ∈ H₀.domain)
    {B : ℕ → H →L[ℂ] H} {n : ℕ} (hn1 : 1 ≤ n)
    (hHB : LinearPMap.HasBoundedFormCommutator φ H₀ (B 1))
    (hB : LinearPMap.IsIteratedCommutatorSeq φ B n)
    {κ δ : ℝ}
    (hκ : (((2 : ℝ)⁻¹ : ℝ) : ℂ) • ((I : ℂ) • B 1 + ((I : ℂ) • B 1).adjoint) ≤
      (κ : ℂ) • (1 : H →L[ℂ] H))
    {χ : ℝ → ℝ} (hχ : IsAstloCutoff δ χ) :
    ∃ (C : ℝ), 0 < C ∧ ∃ (ξ : ℕ → ℝ → ℝ) (hξ : ∀ k, IsAstloCutoff δ (ξ k)),
      ∀ {s : ℝ}, 0 < s → ∀ α : ℝ,
        (I : ℂ) • LinearPMap.hsExpansionRightOp φ hφ B s α n (by omega : n + 1 ≤ n + 1)
            LinearPMap.stdHelfferSjostrandCutoff (hχ.isWeightedHelfferSjostrandSymbol (n + 1)) ≤
          ((κ * s⁻¹ : ℝ) : ℂ) • scaledOp φ hφ s α (deriv χ)
              (hχ.contDiff.continuous_deriv (by simp)).measurable hχ.exists_abs_deriv_le +
            (∑ k ∈ Finset.Icc 2 n, (((s⁻¹) ^ k : ℝ) : ℂ) •
              scaledOp φ hφ s α (deriv (ξ k))
                ((hξ k).contDiff.continuous_deriv (by simp)).measurable
                (hξ k).exists_abs_deriv_le) +
            ((C * (s⁻¹) ^ (n + 1) : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
  let ν : ℕ := n + 1
  have hν : n + 1 ≤ ν := le_rfl
  let χ_hs : ℝ → ℝ := LinearPMap.stdHelfferSjostrandCutoff
  have hχ_hs : LinearPMap.IsHelfferSjostrandCutoff χ_hs :=
    LinearPMap.isHelfferSjostrandCutoff_stdHelfferSjostrandCutoff
  let hχ_sym := hχ.isWeightedHelfferSjostrandSymbol ν
  obtain ⟨Mχ₀, hMχ₀⟩ := hχ.exists_abs_le
  let Mχ : ℝ := max Mχ₀ 0
  have hMχ : 0 ≤ Mχ := le_max_right _ _
  have hχM (r : ℝ) : |χ r| ≤ Mχ := (hMχ₀ r).trans (le_max_left _ _)
  obtain ⟨Mdχ₀, hMdχ₀⟩ := hχ.exists_abs_deriv_le
  let Mdχ : ℝ := max Mdχ₀ 0
  have hMdχ : 0 ≤ Mdχ := le_max_right _ _
  have hdχM (r : ℝ) : |deriv χ r| ≤ Mdχ := (hMdχ₀ r).trans (le_max_left _ _)
  let u : ℝ → ℝ := fun x ↦ Real.sqrt (deriv χ x)
  have hu_cd : ContDiff ℝ ∞ u := hχ.contDiff_sqrt_deriv
  have hu_cpt : HasCompactSupport u := hχ.hasCompactSupport_sqrt_deriv
  have hu_supp : tsupport u ⊆ Set.Ioo 0 δ := hχ.tsupport_sqrt_deriv_subset
  have hu_sym : LinearPMap.IsWeightedHelfferSjostrandSymbol ν 1 u :=
    LinearPMap.ContDiff.isWeightedHelfferSjostrandSymbol_of_hasCompactSupport
      (hu_cd.of_le (by simp)) hu_cpt 1
  have hu_deriv_bdd : ∀ l : ℕ, ∃ M, 0 ≤ M ∧ ∀ x, |iteratedDeriv l u x| ≤ M := fun l ↦ by
    have hc : HasCompactSupport (iteratedDeriv l u) :=
      hasCompactSupport_iteratedDeriv_of_tsupport hu_supp l
    obtain ⟨M, hM⟩ :=
      (hu_cd.continuous_iteratedDeriv l (by simp)).bounded_above_of_compact_support hc
    exact ⟨max M 0, le_max_right _ _, fun x ↦ by
      have hx : |iteratedDeriv l u x| ≤ M := by simpa [Real.norm_eq_abs] using hM x
      exact hx.trans (le_max_left _ _)⟩
  choose Mu_d hMu_d_nn hMu_d using hu_deriv_bdd
  have hθ_ex : ∀ k ∈ Finset.Icc 2 n, ∃ θk : ℝ → ℝ, ContDiff ℝ ∞ θk ∧
      (∀ x, 0 ≤ θk x ∧ θk x ≤ 1) ∧ HasCompactSupport θk ∧ tsupport θk ⊆ Set.Ioo 0 δ ∧
      (∀ x ∈ tsupport (iteratedDeriv k χ), θk x = 1) ∧
      (∀ l : ℕ, 1 ≤ l → ∀ x, iteratedDeriv k χ x * iteratedDeriv l θk x = 0) := by
    intro k hk
    have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
    obtain ⟨θk, hcd, hbd, hcpt, hsupp, hone, hzero⟩ := smooth_open_one_on_compact_in_Ioo
      (hχ.hasCompactSupport_iteratedDeriv hk1) (hχ.tsupport_iteratedDeriv_subset hk1)
    exact ⟨θk, hcd, hbd, hcpt, hsupp, hone, fun l hl x ↦ hzero l Subset.rfl hl x⟩
  classical
  let θ : ℕ → ℝ → ℝ := fun k ↦ if hk : k ∈ Finset.Icc 2 n then (hθ_ex k hk).choose else 0
  have hθ_cd (k : ℕ) : ContDiff ℝ ∞ (θ k) := by
    dsimp only [θ]; split_ifs with hk
    · exact (hθ_ex k hk).choose_spec.1
    · exact contDiff_const
  have hθ_bd (k : ℕ) (x : ℝ) : 0 ≤ θ k x ∧ θ k x ≤ 1 := by
    dsimp only [θ]; split_ifs with hk
    · exact (hθ_ex k hk).choose_spec.2.1 x
    · exact ⟨le_rfl, zero_le_one⟩
  have hθ_cpt (k : ℕ) : HasCompactSupport (θ k) := by
    dsimp only [θ]; split_ifs with hk
    · exact (hθ_ex k hk).choose_spec.2.2.1
    · exact HasCompactSupport.zero
  have hθ_supp (k : ℕ) : tsupport (θ k) ⊆ Set.Ioo 0 δ := by
    dsimp only [θ]; split_ifs with hk
    · exact (hθ_ex k hk).choose_spec.2.2.2.1
    · simp
  have hθ_one (k : ℕ) (hk : k ∈ Finset.Icc 2 n) (x : ℝ) (hx : x ∈ tsupport (iteratedDeriv k χ)) :
      θ k x = 1 := by
    dsimp only [θ]; rw [dite_eq_left hk]; exact (hθ_ex k hk).choose_spec.2.2.2.2.1 x hx
  have hθ_orth (k : ℕ) (hk : k ∈ Finset.Icc 2 n) (l : ℕ) (hl : 1 ≤ l) (x : ℝ) :
      iteratedDeriv k χ x * iteratedDeriv l (θ k) x = 0 := by
    dsimp only [θ]; rw [dite_eq_left hk]; exact (hθ_ex k hk).choose_spec.2.2.2.2.2 l hl x
  have hθ_sym (k : ℕ) : LinearPMap.IsWeightedHelfferSjostrandSymbol ν 1 (θ k) :=
    LinearPMap.ContDiff.isWeightedHelfferSjostrandSymbol_of_hasCompactSupport
      ((hθ_cd k).of_le (by simp)) (hθ_cpt k) 1
  obtain ⟨Crem_np1, hCrem_np1_nn, hRem_np1_bd⟩ :=
    LinearPMap.exists_norm_hsCommutatorRem_le (ν := ν) (n := n) le_rfl hχ_hs
  obtain ⟨Crem_u, hCrem_u_nn, hRem_u_bd⟩ :=
    LinearPMap.exists_norm_hsCommutatorRem_le (ν := ν) (n := n - 1) (by omega) hχ_hs
  have hRem_k_ex : ∀ k : ℕ, ∃ Ck : ℝ, 0 ≤ Ck ∧
      ∀ (hk : k ∈ Finset.Icc 2 n) (ψ : H →ₗ.[ℂ] H), IsSelfAdjoint ψ → ∀ (B₀ : H →L[ℂ] H),
        ‖LinearPMap.hsCommutatorRemRight ψ B₀ (θ k) χ_hs (ν + 1) (n - k)‖ ≤ Ck * ‖B₀‖ := by
    intro k
    by_cases hk : k ∈ Finset.Icc 2 n
    · have hk_le : n - k + 1 ≤ ν := by have := (Finset.mem_Icc.mp hk).1; omega
      obtain ⟨C₀, hC₀, hbd⟩ := LinearPMap.exists_norm_hsCommutatorRem_le (ν := ν) (n := n - k)
        hk_le hχ_hs
      refine ⟨C₀ * LinearPMap.hsWeightedNorm ν (n - k + 1) (θ k),
        mul_nonneg hC₀ (LinearPMap.hsWeightedNorm_nonneg _ _ _), fun _ ψ hψ B₀ ↦ ?_⟩
      have h1 := hbd hψ B₀ ((hθ_sym k).mono_order (Nat.succ_pos _))
      have hle : ‖LinearPMap.hsCommutatorRemRight ψ B₀ (θ k) χ_hs (ν + 1) (n - k)‖ ≤
          C₀ * ‖B₀‖ * LinearPMap.hsWeightedNorm ν (n - k + 1) (θ k) := by
        linarith [norm_nonneg (LinearPMap.hsCommutatorRemLeft ψ B₀ (θ k) χ_hs (ν + 1) (n - k))]
      exact hle.trans_eq (by ring)
    · exact ⟨0, le_rfl, fun h ↦ absurd h hk⟩
  choose Crem_k hCrem_k_nn hRem_k_bd using hRem_k_ex
  have hMχ_k_ex : ∀ k : ℕ, ∃ Mk : ℝ, 0 ≤ Mk ∧ ∀ x, |iteratedDeriv k χ x| ≤ Mk := fun k ↦ by
    rcases eq_or_ne k 0 with rfl | hk0
    · exact ⟨Mχ, hMχ, fun x ↦ by simpa using hχM x⟩
    · obtain ⟨M, hM⟩ := hχ.exists_abs_iteratedDeriv_le (Nat.one_le_iff_ne_zero.mpr hk0)
      exact ⟨max M 0, le_max_right _ _, fun x ↦ (hM x).trans (le_max_left _ _)⟩
  choose Mχ_k hMχ_k_nn hMχ_k using hMχ_k_ex
  let F : ℕ → ℝ → ℝ := fun k x ↦
    (if 2 ≤ k ∧ k ≤ n then
      (2 : ℝ)⁻¹ / (Nat.factorial (k - 1) : ℝ) *
        (deriv χ x + ‖B k‖ ^ 2 * (iteratedDeriv (k - 1) u x) ^ 2) +
      (2 : ℝ)⁻¹ / (Nat.factorial k : ℝ) *
        ((iteratedDeriv k χ x) ^ 2 + ‖B k‖ ^ 2 * (θ k x) ^ 2)
    else 0)
  have hF_cont (k : ℕ) : Continuous (F k) := by
    dsimp only [F]; split_ifs
    · exact (continuous_const.mul ((hχ.contDiff.continuous_deriv (by simp)).add
        (continuous_const.mul ((hu_cd.continuous_iteratedDeriv (k - 1) (by simp)).pow 2)))).add
        (continuous_const.mul (((hχ.contDiff.continuous_iteratedDeriv k (by simp)).pow 2).add
          (continuous_const.mul ((hθ_cd k).continuous.pow 2))))
    · exact continuous_const
  have hF_supp : ∀ k ∈ Finset.Icc 2 n, tsupport (F k) ⊆ Set.Ioo 0 δ := fun k hk ↦ by
    obtain ⟨hk2, hkn⟩ := Finset.mem_Icc.mp hk
    have hk1 : 1 ≤ k := by omega
    have hFeq : F k = fun x ↦
        ((2 : ℝ)⁻¹ / (Nat.factorial (k - 1) : ℝ) * deriv χ x +
          (2 : ℝ)⁻¹ / (Nat.factorial (k - 1) : ℝ) * ‖B k‖ ^ 2 *
            (iteratedDeriv (k - 1) u x) ^ 2) +
        ((2 : ℝ)⁻¹ / (Nat.factorial k : ℝ) * (iteratedDeriv k χ x) ^ 2 +
          (2 : ℝ)⁻¹ / (Nat.factorial k : ℝ) * ‖B k‖ ^ 2 * (θ k x) ^ 2) := funext fun x ↦ by
      dsimp only [F]; simp only [hk2, hkn, and_self, ↓reduceIte]; ring
    rw [hFeq]
    refine (tsupport_add _ _).trans (Set.union_subset
      ((tsupport_add _ _).trans (Set.union_subset
        (tsupport_mul_subset_right.trans hχ.tsupport_deriv_subset)
        (tsupport_mul_subset_right.trans (tsupport_sq_subset.trans
          (tsupport_iteratedDeriv_subset_of_tsupport hu_supp (k - 1))))))
      ((tsupport_add _ _).trans (Set.union_subset
        (tsupport_mul_subset_right.trans (tsupport_sq_subset.trans
          (hχ.tsupport_iteratedDeriv_subset hk1)))
        (tsupport_mul_subset_right.trans (tsupport_sq_subset.trans (hθ_supp k))))))
  obtain ⟨ξ, hξ, hF_le⟩ := isAstloCutoff_deriv_ge_finset n F hF_cont hF_supp
  let RemConst_u : ℝ := Crem_u * ‖B (n + 1)‖ * LinearPMap.hsWeightedNorm ν n u
  let C_u_rem : ℝ := (2 : ℝ)⁻¹ * (Mdχ + RemConst_u ^ 2)
  let C_II_rem : ℝ :=
    ∑ k ∈ Finset.Icc 2 n, Mχ_k k * (Crem_k k * ‖B (n + 1)‖) / (Nat.factorial k : ℝ)
  let C_III_rem : ℝ := Crem_np1 * ‖B (n + 1)‖ * LinearPMap.hsWeightedNorm ν (n + 1) χ
  let C : ℝ := C_u_rem + C_II_rem + C_III_rem + 1
  have hC_pos : 0 < C := by
    have hnn1 : 0 ≤ C_u_rem := mul_nonneg (by positivity) (add_nonneg hMdχ (sq_nonneg _))
    have hnn2 : 0 ≤ C_II_rem := Finset.sum_nonneg fun k _ ↦
      div_nonneg (mul_nonneg (hMχ_k_nn k) (mul_nonneg (hCrem_k_nn k) (norm_nonneg _)))
        (by positivity)
    have hnn3 : 0 ≤ C_III_rem := mul_nonneg (mul_nonneg hCrem_np1_nn (norm_nonneg _))
      (LinearPMap.hsWeightedNorm_nonneg _ _ _)
    linarith
  refine ⟨C, hC_pos, ξ, hξ, fun {s} hs α ↦ ?_⟩
  let C_op : ℕ → H →L[ℂ] H := fun k ↦ (I : ℂ) • B k
  let T : H →L[ℂ] H := (I : ℂ) • LinearPMap.hsExpansionRightOp φ hφ B s α n hν χ_hs hχ_sym
  have hT_eq : T = LinearPMap.hsExpansionRightOp φ hφ C_op s α n hν χ_hs hχ_sym :=
    hsExpansionRightOp_ComplexI_smul φ hφ B s α hν hχ_sym
  have hT_sa : _root_.IsSelfAdjoint T :=
    isSelfAdjoint_I_smul_hsExpansionRightOp_of_dense hH₀ hφ hinv hHB hB hν hs α hχ_sym hMχ hχM
      hχ_hs
  have hT_half : T = ((((2 : ℝ)⁻¹ : ℝ) : ℂ) • (T + T.adjoint)) := by
    rw [adjoint_of_isSelfAdjoint hT_sa, ← two_smul ℂ T, smul_smul]; norm_num
  let Aχ_k (k : ℕ) : H →L[ℂ] H := scaledOp φ hφ s α (iteratedDeriv k χ)
    (hχ.contDiff.continuous_iteratedDeriv k (by simp)).measurable ⟨Mχ_k k, hMχ_k k⟩
  let sumTerm (k : ℕ) : H →L[ℂ] H :=
    (((s⁻¹ : ℝ) ^ k / (Nat.factorial k : ℝ) : ℝ) : ℂ) • (Aχ_k k ∘L C_op k)
  let Rnp1 := LinearPMap.hsCommutatorRemRight (LinearPMap.affineRescale φ hφ s α)
    (C_op (n + 1)) χ χ_hs (ν + 1) n
  have hA1_eq : Aχ_k 1 = scaledOp φ hφ s α (deriv χ)
      (hχ.contDiff.continuous_deriv (by simp)).measurable hχ.exists_abs_deriv_le := by
    simp only [Aχ_k, iteratedDeriv_one]
  have hT_split : T = sumTerm 1 + (∑ k ∈ Finset.Icc 2 n, sumTerm k) +
      (((s⁻¹ : ℝ) ^ (n + 1) : ℝ) : ℂ) • Rnp1 := by
    rw [hT_eq, LinearPMap.hsExpansionRightOp_def]
    have hsum_rew : (∑ k ∈ (Finset.Icc 1 n).attach,
        ((((s⁻¹ : ℝ) ^ k.1 / (Nat.factorial k.1 : ℝ) : ℝ) : ℂ) •
          (LinearPMap.scaledSpectralOp φ hφ s α (LinearPMap.boundedBorelIteratedDeriv
            (hχ_sym.mono_order (Finset.mem_Icc.mp k.2).1)
            (by have := (Finset.mem_Icc.mp k.2).2; omega)) ∘L C_op k.1))) =
        ∑ k ∈ Finset.Icc 1 n, sumTerm k := by
      rw [← Finset.sum_attach (Finset.Icc 1 n) sumTerm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk1 := (Finset.mem_Icc.mp k.2).1
      have hkn := (Finset.mem_Icc.mp k.2).2
      dsimp only [sumTerm]
      rw [(scaledOp_iteratedDeriv_eq_scaledSpectralOp φ hφ s α hk1 (by omega) hχ_sym _ _).symm]
    have hIcc_split : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsum_rew, hIcc_split, Finset.sum_insert (by simp)]
  have hT_half_split : T = ((((2 : ℝ)⁻¹ : ℝ) : ℂ) • (sumTerm 1 + (sumTerm 1).adjoint)) +
      (∑ k ∈ Finset.Icc 2 n, ((((2 : ℝ)⁻¹ : ℝ) : ℂ) • (sumTerm k + (sumTerm k).adjoint))) +
      ((((2 : ℝ)⁻¹ : ℝ) : ℂ) • ((((s⁻¹ : ℝ) ^ (n + 1) : ℝ) : ℂ) • Rnp1 +
        ((((s⁻¹ : ℝ) ^ (n + 1) : ℝ) : ℂ) • Rnp1).adjoint)) := by
    conv_lhs => rw [hT_half, hT_split]
    rw [adjoint_add_clm, adjoint_add_clm, adjoint_sum_clm]
    simp only [smul_add, Finset.sum_add_distrib, Finset.smul_sum]
    abel
  have hRem_u_clean : ∀ (ψ : H →ₗ.[ℂ] H), IsSelfAdjoint ψ → ∀ (B₀ : H →L[ℂ] H),
      ‖LinearPMap.hsCommutatorRemLeft ψ B₀ u χ_hs (ν + 1) (n - 1)‖ ≤
        Crem_u * ‖B₀‖ * LinearPMap.hsWeightedNorm ν n u := fun ψ hψ B₀ ↦ by
    have h1 := hRem_u_bd hψ B₀ ((hu_sym.mono_order (Nat.succ_pos _)))
    rw [Nat.sub_add_cancel hn1] at h1
    linarith [norm_nonneg (LinearPMap.hsCommutatorRemRight ψ B₀ u χ_hs (ν + 1) (n - 1))]
  have hI_le : ((((2 : ℝ)⁻¹ : ℝ) : ℂ) • (sumTerm 1 + (sumTerm 1).adjoint)) ≤
      ((κ * s⁻¹ : ℝ) : ℂ) • Aχ_k 1 +
        (∑ l ∈ Finset.Icc 1 (n - 1),
          (((2 : ℝ)⁻¹ * (s⁻¹) ^ (l + 1) / (Nat.factorial l : ℝ) : ℝ) : ℂ) •
            (Aχ_k 1 + ((‖B (1 + l)‖ ^ 2 : ℝ) : ℂ) •
              scaledOp φ hφ s α (fun x ↦ (iteratedDeriv l u x) ^ 2)
                ((hu_cd.continuous_iteratedDeriv l (by simp)).pow 2).measurable
                ⟨(Mu_d l) ^ 2, fun x ↦ by
                  rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
                  exact pow_le_pow_left₀ (abs_nonneg _) (hMu_d l x) 2⟩)) +
        ((C_u_rem * (s⁻¹) ^ (n + 1) : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
    have hstep1 := scaledOp_commutator_step_one φ hφ hn1 hν hB hκ hχ hdχM hu_cd
      hχ.sq_sqrt_deriv hu_sym hMu_d_nn hMu_d hχ_hs hRem_u_clean hs α
    simpa only [← hA1_eq] using hstep1
  have hII_le : (∑ k ∈ Finset.Icc 2 n,
        ((((2 : ℝ)⁻¹ : ℝ) : ℂ) • (sumTerm k + (sumTerm k).adjoint))) ≤
      (∑ k ∈ Finset.Icc 2 n,
        (((2 : ℝ)⁻¹ * (s⁻¹) ^ k / (Nat.factorial k : ℝ) : ℝ) : ℂ) •
          (scaledOp φ hφ s α (fun x ↦ (iteratedDeriv k χ x) ^ 2)
            ((hχ.contDiff.continuous_iteratedDeriv k (by simp)).pow 2).measurable
            ⟨(Mχ_k k) ^ 2, fun x ↦ by
              rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hMχ_k k x) 2⟩ +
            ((‖B k‖ ^ 2 : ℝ) : ℂ) • scaledOp φ hφ s α (fun x ↦ (θ k x) ^ 2)
              ((hθ_cd k).continuous.pow 2).measurable
              ⟨1, fun x ↦ by
                rw [abs_of_nonneg (sq_nonneg _)]
                exact pow_le_one₀ (hθ_bd k x).1 (hθ_bd k x).2⟩)) +
        ((C_II_rem * (s⁻¹) ^ (n + 1) : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
    have hpt : ∀ k ∈ Finset.Icc 2 n, ((((2 : ℝ)⁻¹ : ℝ) : ℂ) • (sumTerm k + (sumTerm k).adjoint)) ≤
        (((2 : ℝ)⁻¹ * (s⁻¹) ^ k / (Nat.factorial k : ℝ) : ℝ) : ℂ) •
          (scaledOp φ hφ s α (fun x ↦ (iteratedDeriv k χ x) ^ 2)
            ((hχ.contDiff.continuous_iteratedDeriv k (by simp)).pow 2).measurable
            ⟨(Mχ_k k) ^ 2, fun x ↦ by
              rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hMχ_k k x) 2⟩ +
            ((‖B k‖ ^ 2 : ℝ) : ℂ) • scaledOp φ hφ s α (fun x ↦ (θ k x) ^ 2)
              ((hθ_cd k).continuous.pow 2).measurable
              ⟨1, fun x ↦ by
                rw [abs_of_nonneg (sq_nonneg _)]
                exact pow_le_one₀ (hθ_bd k x).1 (hθ_bd k x).2⟩) +
          (((Mχ_k k * (Crem_k k * ‖B (n + 1)‖) / (Nat.factorial k : ℝ)) *
            (s⁻¹) ^ (n + 1) : ℝ) : ℂ) • (1 : H →L[ℂ] H) := fun k hk ↦
      scaledOp_commutator_step_two φ hφ (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2 hν hB
        hχ (hMχ_k_nn k) (hMχ_k k) (hθ_cd k) (hθ_bd k) (hθ_one k hk) (hθ_orth k hk) (hθ_sym k)
        hχ_hs (hRem_k_bd k hk) hs α
    refine (finset_sum_le_finset_sum _ _ _ hpt).trans_eq ?_
    rw [Finset.sum_add_distrib]; congr 1
    simp only [← Finset.sum_smul, ← Complex.ofReal_sum, ← Finset.sum_mul]
    dsimp only [C_II_rem]
  have hIII_le : ((((2 : ℝ)⁻¹ : ℝ) : ℂ) • ((((s⁻¹ : ℝ) ^ (n + 1) : ℝ) : ℂ) • Rnp1 +
        ((((s⁻¹ : ℝ) ^ (n + 1) : ℝ) : ℂ) • Rnp1).adjoint)) ≤
      ((C_III_rem * (s⁻¹) ^ (n + 1) : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
    have hRnp1_norm : ‖Rnp1‖ ≤ C_III_rem := by
      have h1 := hRem_np1_bd (LinearPMap.isSelfAdjoint_affineRescale φ hφ s α) (C_op (n + 1))
        (hχ_sym.mono_order (Nat.succ_pos _))
      have hcn : ‖C_op (n + 1)‖ = ‖B (n + 1)‖ := by
        dsimp only [C_op]; rw [norm_smul, Complex.norm_I, one_mul]
      dsimp only [Rnp1, C_III_rem]
      rw [hcn] at h1
      linarith [norm_nonneg (LinearPMap.hsCommutatorRemLeft (LinearPMap.affineRescale φ hφ s α)
        (C_op (n + 1)) χ χ_hs (ν + 1) n)]
    have heq : ((((2 : ℝ)⁻¹ : ℝ) : ℂ) • ((((s⁻¹ : ℝ) ^ (n + 1) : ℝ) : ℂ) • Rnp1 +
          ((((s⁻¹ : ℝ) ^ (n + 1) : ℝ) : ℂ) • Rnp1).adjoint)) =
        (((s⁻¹ : ℝ) ^ (n + 1) : ℝ) : ℂ) •
          ((((2 : ℝ)⁻¹ : ℝ) : ℂ) • (Rnp1 + Rnp1.adjoint)) := by
      rw [adjoint_smul_clm, Complex.conj_ofReal, ← smul_add, smul_smul, smul_smul, mul_comm]
    rw [heq]
    refine (smul_le_smul_of_nonneg_left (half_add_adjoint_le_smul_one hRnp1_norm)
      (by positivity)).trans_eq ?_
    rw [smul_smul, ← Complex.ofReal_mul, mul_comm C_III_rem]
  have hI_reindex : (∑ l ∈ Finset.Icc 1 (n - 1),
      (((2 : ℝ)⁻¹ * (s⁻¹) ^ (l + 1) / (Nat.factorial l : ℝ) : ℝ) : ℂ) •
        (Aχ_k 1 + ((‖B (1 + l)‖ ^ 2 : ℝ) : ℂ) •
          scaledOp φ hφ s α (fun x ↦ (iteratedDeriv l u x) ^ 2)
            ((hu_cd.continuous_iteratedDeriv l (by simp)).pow 2).measurable
            ⟨(Mu_d l) ^ 2, fun x ↦ by
              rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hMu_d l x) 2⟩)) =
      ∑ k ∈ Finset.Icc 2 n,
        (((2 : ℝ)⁻¹ * (s⁻¹) ^ k / (Nat.factorial (k - 1) : ℝ) : ℝ) : ℂ) •
          (Aχ_k 1 + ((‖B k‖ ^ 2 : ℝ) : ℂ) •
            scaledOp φ hφ s α (fun x ↦ (iteratedDeriv (k - 1) u x) ^ 2)
              ((hu_cd.continuous_iteratedDeriv (k - 1) (by simp)).pow 2).measurable
              ⟨(Mu_d (k - 1)) ^ 2, fun x ↦ by
                rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) (hMu_d (k - 1) x) 2⟩) := by
    refine Finset.sum_nbij' (fun l ↦ l + 1) (fun k ↦ k - 1) ?_ ?_ ?_ ?_ ?_
    · intro l hl; simp only [Finset.mem_Icc] at hl ⊢; omega
    · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
    · intro l _; omega
    · intro k hk; simp only [Finset.mem_Icc] at hk; omega
    · intro l _
      have heq1 : l + 1 - 1 = l := by omega
      have heq2 : 1 + l = l + 1 := by omega
      simp_rw [heq1, heq2]
  have hsum_F_le : (∑ k ∈ Finset.Icc 2 n,
        (((2 : ℝ)⁻¹ * (s⁻¹) ^ k / (Nat.factorial (k - 1) : ℝ) : ℝ) : ℂ) •
          (Aχ_k 1 + ((‖B k‖ ^ 2 : ℝ) : ℂ) •
            scaledOp φ hφ s α (fun x ↦ (iteratedDeriv (k - 1) u x) ^ 2)
              ((hu_cd.continuous_iteratedDeriv (k - 1) (by simp)).pow 2).measurable
              ⟨(Mu_d (k - 1)) ^ 2, fun x ↦ by
                rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) (hMu_d (k - 1) x) 2⟩)) +
      (∑ k ∈ Finset.Icc 2 n,
        (((2 : ℝ)⁻¹ * (s⁻¹) ^ k / (Nat.factorial k : ℝ) : ℝ) : ℂ) •
          (scaledOp φ hφ s α (fun x ↦ (iteratedDeriv k χ x) ^ 2)
            ((hχ.contDiff.continuous_iteratedDeriv k (by simp)).pow 2).measurable
            ⟨(Mχ_k k) ^ 2, fun x ↦ by
              rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hMχ_k k x) 2⟩ +
            ((‖B k‖ ^ 2 : ℝ) : ℂ) • scaledOp φ hφ s α (fun x ↦ (θ k x) ^ 2)
              ((hθ_cd k).continuous.pow 2).measurable
              ⟨1, fun x ↦ by
                rw [abs_of_nonneg (sq_nonneg _)]
                exact pow_le_one₀ (hθ_bd k x).1 (hθ_bd k x).2⟩)) ≤
      ∑ k ∈ Finset.Icc 2 n, (((s⁻¹) ^ k : ℝ) : ℂ) •
        scaledOp φ hφ s α (deriv (ξ k))
          ((hξ k).contDiff.continuous_deriv (by simp)).measurable (hξ k).exists_abs_deriv_le := by
    rw [← Finset.sum_add_distrib]
    refine finset_sum_le_finset_sum _ _ _ fun k hk ↦ ?_
    obtain ⟨hk2, hkn⟩ := Finset.mem_Icc.mp hk
    let g1 := fun x ↦ (2 : ℝ)⁻¹ / (Nat.factorial (k - 1) : ℝ) *
      (deriv χ x + ‖B k‖ ^ 2 * (iteratedDeriv (k - 1) u x) ^ 2)
    let g2 := fun x ↦ (2 : ℝ)⁻¹ / (Nat.factorial k : ℝ) *
      ((iteratedDeriv k χ x) ^ 2 + ‖B k‖ ^ 2 * (θ k x) ^ 2)
    have hg1_m : Measurable g1 :=
      (continuous_const.mul ((hχ.contDiff.continuous_deriv (by simp)).add
        (continuous_const.mul ((hu_cd.continuous_iteratedDeriv (k - 1) (by simp)).pow 2))))
      |>.measurable
    have hg2_m : Measurable g2 := (continuous_const.mul
      (((hχ.contDiff.continuous_iteratedDeriv k (by simp)).pow 2).add
        (continuous_const.mul ((hθ_cd k).continuous.pow 2)))).measurable
    have hg1_b : ∃ M, ∀ x, |g1 x| ≤ M := by
      refine ⟨(2 : ℝ)⁻¹ / (Nat.factorial (k - 1) : ℝ) * (Mdχ + ‖B k‖ ^ 2 * (Mu_d (k - 1)) ^ 2),
        fun x ↦ ?_⟩
      dsimp only [g1]; rw [abs_mul, abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add (hdχM x) ?_))
        (by positivity)
      rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left
        (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hMu_d (k - 1) x) 2)
        (sq_nonneg _)
    have hg2_b : ∃ M, ∀ x, |g2 x| ≤ M := by
      refine ⟨(2 : ℝ)⁻¹ / (Nat.factorial k : ℝ) * ((Mχ_k k) ^ 2 + ‖B k‖ ^ 2 * 1), fun x ↦ ?_⟩
      dsimp only [g2]; rw [abs_mul, abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (by positivity)
      · rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hMχ_k k x) 2
      · rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_left (pow_le_one₀ (hθ_bd k x).1 (hθ_bd k x).2) (sq_nonneg _)
    have hg12_b : ∃ M, ∀ x, |(g1 + g2) x| ≤ M :=
      let ⟨M1, h1⟩ := hg1_b; let ⟨M2, h2⟩ := hg2_b
      ⟨M1 + M2, fun x ↦ (abs_add_le _ _).trans (add_le_add (h1 x) (h2 x))⟩
    have hterm1 : (((2 : ℝ)⁻¹ * (s⁻¹) ^ k / (Nat.factorial (k - 1) : ℝ) : ℝ) : ℂ) •
        (Aχ_k 1 + ((‖B k‖ ^ 2 : ℝ) : ℂ) •
          scaledOp φ hφ s α (fun x ↦ (iteratedDeriv (k - 1) u x) ^ 2)
            ((hu_cd.continuous_iteratedDeriv (k - 1) (by simp)).pow 2).measurable
            ⟨(Mu_d (k - 1)) ^ 2, fun x ↦ by
              rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hMu_d (k - 1) x) 2⟩) =
        (((s⁻¹) ^ k : ℝ) : ℂ) • scaledOp φ hφ s α g1 hg1_m hg1_b := by
      have hsc_m : Measurable (fun x ↦ ‖B k‖ ^ 2 * (iteratedDeriv (k - 1) u x) ^ 2) :=
        measurable_const.mul ((hu_cd.continuous_iteratedDeriv (k - 1) (by simp)).pow 2).measurable
      let Msc : ℝ := ‖B k‖ ^ 2 * (Mu_d (k - 1)) ^ 2
      have hMsc (x : ℝ) : |‖B k‖ ^ 2 * (iteratedDeriv (k - 1) u x) ^ 2| ≤ Msc := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_left
          (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hMu_d (k - 1) x) 2)
          (sq_nonneg _)
      have hsc_b : ∃ M, ∀ x, |‖B k‖ ^ 2 * (iteratedDeriv (k - 1) u x) ^ 2| ≤ M := ⟨Msc, hMsc⟩
      have hadd_b : ∃ M, ∀ x, |(deriv χ + fun x ↦ ‖B k‖ ^ 2 * (iteratedDeriv (k - 1) u x) ^ 2) x| ≤
          M :=
        ⟨Mdχ + Msc, fun x ↦ (abs_add_le _ _).trans (add_le_add (hdχM x) (hMsc x))⟩
      have hsc_eq : (2 : ℝ)⁻¹ * (s⁻¹) ^ k / (Nat.factorial (k - 1) : ℝ) =
          (s⁻¹) ^ k * ((2 : ℝ)⁻¹ / (Nat.factorial (k - 1) : ℝ)) := by ring
      rw [hA1_eq, ← scaledOp_const_mul φ hφ s α (‖B k‖ ^ 2) _ _ hsc_b,
        ← scaledOp_add φ hφ s α _ _ hsc_m hsc_b hadd_b,
        hsc_eq, Complex.ofReal_mul, ← smul_smul,
        ← scaledOp_const_mul φ hφ s α ((2 : ℝ)⁻¹ / (Nat.factorial (k - 1) : ℝ))
          _ hadd_b (by simpa [g1, Pi.add_apply] using hg1_b)]
      rfl
    have hterm2 : (((2 : ℝ)⁻¹ * (s⁻¹) ^ k / (Nat.factorial k : ℝ) : ℝ) : ℂ) •
        (scaledOp φ hφ s α (fun x ↦ (iteratedDeriv k χ x) ^ 2)
          ((hχ.contDiff.continuous_iteratedDeriv k (by simp)).pow 2).measurable
          ⟨(Mχ_k k) ^ 2, fun x ↦ by
            rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hMχ_k k x) 2⟩ +
          ((‖B k‖ ^ 2 : ℝ) : ℂ) • scaledOp φ hφ s α (fun x ↦ (θ k x) ^ 2)
            ((hθ_cd k).continuous.pow 2).measurable
            ⟨1, fun x ↦ by
              rw [abs_of_nonneg (sq_nonneg _)]
              exact pow_le_one₀ (hθ_bd k x).1 (hθ_bd k x).2⟩) =
        (((s⁻¹) ^ k : ℝ) : ℂ) • scaledOp φ hφ s α g2 hg2_m hg2_b := by
      have hsc_m : Measurable (fun x ↦ ‖B k‖ ^ 2 * (θ k x) ^ 2) :=
        measurable_const.mul ((hθ_cd k).continuous.pow 2).measurable
      let Msc : ℝ := ‖B k‖ ^ 2 * 1
      have hMsc (x : ℝ) : |‖B k‖ ^ 2 * (θ k x) ^ 2| ≤ Msc := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_left (pow_le_one₀ (hθ_bd k x).1 (hθ_bd k x).2) (sq_nonneg _)
      have hsc_b : ∃ M, ∀ x, |‖B k‖ ^ 2 * (θ k x) ^ 2| ≤ M := ⟨Msc, hMsc⟩
      have hadd_b : ∃ M, ∀ x, |((fun x ↦ (iteratedDeriv k χ x) ^ 2) +
          fun x ↦ ‖B k‖ ^ 2 * (θ k x) ^ 2) x| ≤ M :=
        ⟨(Mχ_k k) ^ 2 + Msc, fun x ↦ (abs_add_le _ _).trans (add_le_add
          (by dsimp only [Pi.add_apply]
              rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (iteratedDeriv k χ x)]
              exact pow_le_pow_left₀ (abs_nonneg _) (hMχ_k k x) 2)
          (hMsc x))⟩
      have hsc_eq : (2 : ℝ)⁻¹ * (s⁻¹) ^ k / (Nat.factorial k : ℝ) =
          (s⁻¹) ^ k * ((2 : ℝ)⁻¹ / (Nat.factorial k : ℝ)) := by ring
      rw [← scaledOp_const_mul φ hφ s α (‖B k‖ ^ 2) _ _ hsc_b,
        ← scaledOp_add φ hφ s α _ _ hsc_m hsc_b hadd_b,
        hsc_eq, Complex.ofReal_mul, ← smul_smul,
        ← scaledOp_const_mul φ hφ s α ((2 : ℝ)⁻¹ / (Nat.factorial k : ℝ))
          _ hadd_b (by simpa [g2, Pi.add_apply] using hg2_b)]
      rfl
    rw [hterm1, hterm2, ← smul_add, ← scaledOp_add φ hφ s α hg1_m hg1_b hg2_m hg2_b hg12_b]
    refine smul_le_smul_of_nonneg_left (scaledOp_mono φ hφ s α _ hg12_b _ _ fun x ↦ ?_)
      (by positivity)
    have hF_val : (g1 + g2) x = F k x := by
      dsimp only [Pi.add_apply, g1, g2, F]; simp only [hk2, hkn, and_self, ↓reduceIte]
    rw [hF_val]; exact hF_le k hk x
  have hrem_tot : ((C_u_rem * (s⁻¹) ^ (n + 1) : ℝ) : ℂ) • (1 : H →L[ℂ] H) +
      ((C_II_rem * (s⁻¹) ^ (n + 1) : ℝ) : ℂ) • (1 : H →L[ℂ] H) +
      ((C_III_rem * (s⁻¹) ^ (n + 1) : ℝ) : ℂ) • (1 : H →L[ℂ] H) ≤
      ((C * (s⁻¹) ^ (n + 1) : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
    rw [← add_smul, ← add_smul, ← Complex.ofReal_add, ← Complex.ofReal_add]
    have hone_nn : (0 : H →L[ℂ] H) ≤ 1 :=
      ContinuousLinearMap.nonneg_iff_isPositive.mpr ContinuousLinearMap.isPositive_one
    have hcoeff : C_u_rem * (s⁻¹) ^ (n + 1) + C_II_rem * (s⁻¹) ^ (n + 1) +
        C_III_rem * (s⁻¹) ^ (n + 1) ≤ C * (s⁻¹) ^ (n + 1) := by
      have h1 : C_u_rem + C_II_rem + C_III_rem ≤ C := by dsimp only [C]; linarith
      linarith [mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (s⁻¹) ^ (n + 1))]
    have hd := smul_le_smul_of_nonneg_left hone_nn (sub_nonneg.mpr hcoeff)
    rwa [smul_zero, Complex.ofReal_sub, sub_smul, sub_nonneg] at hd
  have hT_bound : T ≤ ((κ * s⁻¹ : ℝ) : ℂ) • Aχ_k 1 +
      ((∑ k ∈ Finset.Icc 2 n, (((s⁻¹) ^ k : ℝ) : ℂ) •
        scaledOp φ hφ s α (deriv (ξ k))
          ((hξ k).contDiff.continuous_deriv (by simp)).measurable (hξ k).exists_abs_deriv_le) +
      ((C * (s⁻¹) ^ (n + 1) : ℝ) : ℂ) • (1 : H →L[ℂ] H)) := by
    calc T = ((((2 : ℝ)⁻¹ : ℝ) : ℂ) • (sumTerm 1 + (sumTerm 1).adjoint)) +
          (∑ k ∈ Finset.Icc 2 n, ((((2 : ℝ)⁻¹ : ℝ) : ℂ) • (sumTerm k + (sumTerm k).adjoint))) +
          ((((2 : ℝ)⁻¹ : ℝ) : ℂ) • ((((s⁻¹ : ℝ) ^ (n + 1) : ℝ) : ℂ) • Rnp1 +
            ((((s⁻¹ : ℝ) ^ (n + 1) : ℝ) : ℂ) • Rnp1).adjoint)) := hT_half_split
      _ ≤ (((κ * s⁻¹ : ℝ) : ℂ) • Aχ_k 1 +
            (∑ l ∈ Finset.Icc 1 (n - 1),
              (((2 : ℝ)⁻¹ * (s⁻¹) ^ (l + 1) / (Nat.factorial l : ℝ) : ℝ) : ℂ) •
                (Aχ_k 1 + ((‖B (1 + l)‖ ^ 2 : ℝ) : ℂ) •
                  scaledOp φ hφ s α (fun x ↦ (iteratedDeriv l u x) ^ 2) _ _)) +
            ((C_u_rem * (s⁻¹) ^ (n + 1) : ℝ) : ℂ) • (1 : H →L[ℂ] H)) +
          ((∑ k ∈ Finset.Icc 2 n,
            (((2 : ℝ)⁻¹ * (s⁻¹) ^ k / (Nat.factorial k : ℝ) : ℝ) : ℂ) •
              (scaledOp φ hφ s α (fun x ↦ (iteratedDeriv k χ x) ^ 2) _ _ +
                ((‖B k‖ ^ 2 : ℝ) : ℂ) • scaledOp φ hφ s α (fun x ↦ (θ k x) ^ 2) _ _)) +
            ((C_II_rem * (s⁻¹) ^ (n + 1) : ℝ) : ℂ) • (1 : H →L[ℂ] H)) +
          ((C_III_rem * (s⁻¹) ^ (n + 1) : ℝ) : ℂ) • (1 : H →L[ℂ] H) :=
          add_le_add (add_le_add hI_le hII_le) hIII_le
      _ = ((κ * s⁻¹ : ℝ) : ℂ) • Aχ_k 1 +
            ((∑ k ∈ Finset.Icc 2 n,
              (((2 : ℝ)⁻¹ * (s⁻¹) ^ k / (Nat.factorial (k - 1) : ℝ) : ℝ) : ℂ) •
                (Aχ_k 1 + ((‖B k‖ ^ 2 : ℝ) : ℂ) •
                  scaledOp φ hφ s α (fun x ↦ (iteratedDeriv (k - 1) u x) ^ 2) _ _)) +
            (∑ k ∈ Finset.Icc 2 n,
              (((2 : ℝ)⁻¹ * (s⁻¹) ^ k / (Nat.factorial k : ℝ) : ℝ) : ℂ) •
                (scaledOp φ hφ s α (fun x ↦ (iteratedDeriv k χ x) ^ 2) _ _ +
                  ((‖B k‖ ^ 2 : ℝ) : ℂ) • scaledOp φ hφ s α (fun x ↦ (θ k x) ^ 2) _ _))) +
            (((C_u_rem * (s⁻¹) ^ (n + 1) : ℝ) : ℂ) • (1 : H →L[ℂ] H) +
              ((C_II_rem * (s⁻¹) ^ (n + 1) : ℝ) : ℂ) • (1 : H →L[ℂ] H) +
              ((C_III_rem * (s⁻¹) ^ (n + 1) : ℝ) : ℂ) • (1 : H →L[ℂ] H)) := by
          rw [hI_reindex]; abel
      _ ≤ ((κ * s⁻¹ : ℝ) : ℂ) • Aχ_k 1 +
            (∑ k ∈ Finset.Icc 2 n, (((s⁻¹) ^ k : ℝ) : ℂ) •
              scaledOp φ hφ s α (deriv (ξ k))
                ((hξ k).contDiff.continuous_deriv (by simp)).measurable
                (hξ k).exists_abs_deriv_le) +
            ((C * (s⁻¹) ^ (n + 1) : ℝ) : ℂ) • (1 : H →L[ℂ] H) :=
          add_le_add (add_le_add le_rfl hsum_F_le) hrem_tot
      _ = _ := by abel
  refine hT_bound.trans_eq ?_
  rw [hA1_eq, add_assoc]

/-- **Lemma 3.2 (`lem5.1`, Eq. `(4.4)`, time-independent form):** for `n ≥ 1` and
`χ ∈ IsAstloCutoff δ`, the symmetrized `n`-th order commutator expansion operator
`(I : ℂ) • hsExpansionRightOp φ hφ B s α n ...` is bounded in the Loewner order by
`‖B 1‖ s⁻¹ A_s(χ') + ∑_{k=2}^n s⁻ᵏ A_s(ξ_k') + C s⁻⁽ⁿ⁺¹⁾` uniformly in `s > 0` and `α : ℝ`. -/
theorem scaledOp_commutator_le {H₀ φ : H →ₗ.[ℂ] H} (hH₀ : IsSelfAdjoint H₀) (hφ : IsSelfAdjoint φ)
    (hinv : ∀ z : ℂ, z.im ≠ 0 → ∀ x ∈ H₀.domain, φ.resolvent z x ∈ H₀.domain)
    {B : ℕ → H →L[ℂ] H} {n : ℕ} (hn1 : 1 ≤ n)
    (hHB : LinearPMap.HasBoundedFormCommutator φ H₀ (B 1))
    (hB : LinearPMap.IsIteratedCommutatorSeq φ B n)
    {κ δ : ℝ} (hκ : ‖B 1‖ ≤ κ) {χ : ℝ → ℝ} (hχ : IsAstloCutoff δ χ) :
    ∃ (C : ℝ), 0 < C ∧ ∃ (ξ : ℕ → ℝ → ℝ) (hξ : ∀ k, IsAstloCutoff δ (ξ k)),
      ∀ {s : ℝ}, 0 < s → ∀ α : ℝ,
        (I : ℂ) • LinearPMap.hsExpansionRightOp φ hφ B s α n (by omega : n + 1 ≤ n + 1)
            LinearPMap.stdHelfferSjostrandCutoff (hχ.isWeightedHelfferSjostrandSymbol (n + 1)) ≤
          ((κ * s⁻¹ : ℝ) : ℂ) • scaledOp φ hφ s α (deriv χ)
              (hχ.contDiff.continuous_deriv (by simp)).measurable hχ.exists_abs_deriv_le +
            (∑ k ∈ Finset.Icc 2 n, (((s⁻¹) ^ k : ℝ) : ℂ) •
              scaledOp φ hφ s α (deriv (ξ k))
                ((hξ k).contDiff.continuous_deriv (by simp)).measurable
                (hξ k).exists_abs_deriv_le) +
            ((C * (s⁻¹) ^ (n + 1) : ℝ) : ℂ) • (1 : H →L[ℂ] H) :=
  scaledOp_commutator_le_of_sym hH₀ hφ hinv hn1 hHB hB
    (half_add_adjoint_le_smul_one (by simpa [norm_smul] using hκ)) hχ

/-- **Lemma 3.2 (`lem5.1`, Eq. `(4.4)`, symmetric-velocity ASTLO form):** specialization of
`scaledOp_commutator_le_of_sym` at `α = c * |t|`. -/
theorem astlo_commutator_le_of_sym {H₀ φ : H →ₗ.[ℂ] H} (hH₀ : IsSelfAdjoint H₀)
    (hφ : IsSelfAdjoint φ)
    (hinv : ∀ z : ℂ, z.im ≠ 0 → ∀ x ∈ H₀.domain, φ.resolvent z x ∈ H₀.domain)
    {B : ℕ → H →L[ℂ] H} {n : ℕ} (hn1 : 1 ≤ n)
    (hHB : LinearPMap.HasBoundedFormCommutator φ H₀ (B 1))
    (hB : LinearPMap.IsIteratedCommutatorSeq φ B n)
    {κ δ : ℝ}
    (hκ : (((2 : ℝ)⁻¹ : ℝ) : ℂ) • ((I : ℂ) • B 1 + ((I : ℂ) • B 1).adjoint) ≤
      (κ : ℂ) • (1 : H →L[ℂ] H))
    {χ : ℝ → ℝ} (hχ : IsAstloCutoff δ χ) :
    ∃ (C : ℝ), 0 < C ∧ ∃ (ξ : ℕ → ℝ → ℝ) (hξ : ∀ k, IsAstloCutoff δ (ξ k)),
      ∀ (c : ℝ) {s : ℝ}, 0 < s → ∀ t : ℝ,
        (I : ℂ) • LinearPMap.hsExpansionRightOp φ hφ B s (c * |t|) n (by omega : n + 1 ≤ n + 1)
            LinearPMap.stdHelfferSjostrandCutoff (hχ.isWeightedHelfferSjostrandSymbol (n + 1)) ≤
          ((κ * s⁻¹ : ℝ) : ℂ) • astlo φ hφ c s t (deriv χ)
              (hχ.contDiff.continuous_deriv (by simp)).measurable hχ.exists_abs_deriv_le +
            (∑ k ∈ Finset.Icc 2 n, (((s⁻¹) ^ k : ℝ) : ℂ) •
              astlo φ hφ c s t (deriv (ξ k))
                ((hξ k).contDiff.continuous_deriv (by simp)).measurable
                (hξ k).exists_abs_deriv_le) +
            ((C * (s⁻¹) ^ (n + 1) : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
  obtain ⟨C, hC, ξ, hξ, hbd⟩ := scaledOp_commutator_le_of_sym hH₀ hφ hinv hn1 hHB hB hκ hχ
  exact ⟨C, hC, ξ, hξ, fun c s hs t ↦ hbd hs (c * |t|)⟩

/-- **Lemma 3.2 (`lem5.1`, Eq. `(4.4)`, ASTLO form):** time-dependent specialization of
`scaledOp_commutator_le` at `α = c * |t|`. -/
theorem astlo_commutator_le {H₀ φ : H →ₗ.[ℂ] H} (hH₀ : IsSelfAdjoint H₀) (hφ : IsSelfAdjoint φ)
    (hinv : ∀ z : ℂ, z.im ≠ 0 → ∀ x ∈ H₀.domain, φ.resolvent z x ∈ H₀.domain)
    {B : ℕ → H →L[ℂ] H} {n : ℕ} (hn1 : 1 ≤ n)
    (hHB : LinearPMap.HasBoundedFormCommutator φ H₀ (B 1))
    (hB : LinearPMap.IsIteratedCommutatorSeq φ B n)
    {κ δ : ℝ} (hκ : ‖B 1‖ ≤ κ) {χ : ℝ → ℝ} (hχ : IsAstloCutoff δ χ) :
    ∃ (C : ℝ), 0 < C ∧ ∃ (ξ : ℕ → ℝ → ℝ) (hξ : ∀ k, IsAstloCutoff δ (ξ k)),
      ∀ (c : ℝ) {s : ℝ}, 0 < s → ∀ t : ℝ,
        (I : ℂ) • LinearPMap.hsExpansionRightOp φ hφ B s (c * |t|) n (by omega : n + 1 ≤ n + 1)
            LinearPMap.stdHelfferSjostrandCutoff (hχ.isWeightedHelfferSjostrandSymbol (n + 1)) ≤
          ((κ * s⁻¹ : ℝ) : ℂ) • astlo φ hφ c s t (deriv χ)
              (hχ.contDiff.continuous_deriv (by simp)).measurable hχ.exists_abs_deriv_le +
            (∑ k ∈ Finset.Icc 2 n, (((s⁻¹) ^ k : ℝ) : ℂ) •
              astlo φ hφ c s t (deriv (ξ k))
                ((hξ k).contDiff.continuous_deriv (by simp)).measurable
                (hξ k).exists_abs_deriv_le) +
            ((C * (s⁻¹) ^ (n + 1) : ℝ) : ℂ) • (1 : H →L[ℂ] H) :=
  astlo_commutator_le_of_sym hH₀ hφ hinv hn1 hHB hB
    (half_add_adjoint_le_smul_one (by simpa [norm_smul] using hκ)) hχ

end CommutatorBounds

end Papers.arxiv_2409_10873

end
