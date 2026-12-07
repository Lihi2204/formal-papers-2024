module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott McCullough, Georgios Tsikalas, "The
   complete Pick property for pairs of kernels and Shimorin's factorization", arXiv:2405.16319,
   https://arxiv.org/abs/2405.16319v3, DOI: https://doi.org/10.1112/jlms.70325. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16319.Characterization.BergmanLike

import Papers.arxiv_2405_16319.Bergman.MaxDisc
import Papers.arxiv_2405_16319.NecessaryConditions

import PaperLib.Analysis.SeveralComplexVariables.HurwitzZeroFree
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Calculus.FDeriv.Pi.Basic
import TauCeti.Analysis.Complex.PowerSeries.Polydisc
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Maximal Balanced Domains for General Holomorphic Bergman-Like Pairs

This module formalizes the multivariate maximal balanced domain results for general (not
necessarily diagonal) holomorphic complete Pick pairs `(k, ℓ)` when `k` is a product or ball
Bergman-like kernel, from McCullough and Tsikalas, *"The complete Pick property for pairs of
kernels and Shimorin's factorization"* (`arXiv:2405.16319v3`), proved under standard Lean axioms:

* `diagConvDomain_masterCertCoeff_prodBergmanCoeff_eq_univ` and
  `diagConvDomain_masterCertCoeff_ballBergmanCoeff_eq_univ`: for both `prodBergmanCoeff p` and
  `ballBergmanCoeff α`, the diagonal convergence domain of `masterCertCoeff` is `Set.univ`.
* `subset_diagUnitDomain_of_isCompletePickPair_prodBergman_holomorphic` and
  `subset_diagUnitDomain_of_isCompletePickPair_ballBergman_holomorphic`: if `Ω` is an open
  connected balanced domain contained in `𝔻^g` (resp. `𝔹_g`) and `ℓ` is a nonzero holomorphic
  kernel on `Ω` such that `(prodBergmanKernel p, ℓ)` (resp. `(ballBergmanKernel g α, ℓ)`) is a
  complete Pick pair on `Ω`, then `Ω ⊆ diagUnitDomain (masterCertCoeff ...)`.
* `not_closure_diagUnitDomain_subset_of_isCompletePickPair_prodBergman_holomorphic` and
  `not_closure_diagUnitDomain_subset_of_isCompletePickPair_ballBergman_holomorphic`: without
  assuming balancedness (`g ≥ 1`), an open connected domain `Ω ⊆ 𝔻^g` (resp. `𝔹_g`) supporting
  such a holomorphic complete Pick pair cannot contain `closure (diagUnitDomain ...)`.

## Source correspondence

Cites `The_complete_Pick_property_for_pairs_of_kernels_and_`
`Shimorins_factorization.tex`:
* Remark 8.12 (verygen) (lines 2828–2832) and Question 10.4 (q45) (lines 3088–3093):
  `diagConvDomain_masterCertCoeff_prodBergmanCoeff_eq_univ`,
  `diagConvDomain_masterCertCoeff_ballBergmanCoeff_eq_univ`,
  `subset_diagUnitDomain_of_isCompletePickPair_prodBergman_holomorphic`,
  `subset_diagUnitDomain_of_isCompletePickPair_ballBergman_holomorphic`,
  `not_closure_diagUnitDomain_subset_of_isCompletePickPair_prodBergman_holomorphic`,
  `not_closure_diagUnitDomain_subset_of_isCompletePickPair_ballBergman_holomorphic`.

## Formalization Notes

* In Remark 8.12 (verygen) (line 2830), the text writes `\Omega_\vartheta` (the convergence
  domain of the master certificate `\vartheta`) where the intended Reinhardt domain is the
  sub-unit domain `\Omega_\vartheta^1 = diagUnitDomain (masterCertCoeff bc)`. Indeed, for both
  `prodBergmanKernel p` and `ballBergmanKernel g α`, `\vartheta` is a linear polynomial so
  `Complex.diagConvDomain (masterCertCoeff bc) = Set.univ` (proved below), while the sharp
  maximal domain inclusion `Ω ⊆ diagUnitDomain (masterCertCoeff bc)` holds for every nonzero
  holomorphic kernel `ℓ` on an open connected balanced domain `Ω`, and without balancedness
  (`g ≥ 1`) `Ω` cannot contain `closure (diagUnitDomain (masterCertCoeff bc))`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_16319

open Complex Filter Matrix Metric RKHS Set Topology
open scoped ComplexConjugate ComplexOrder InnerProductSpace MatrixOrder

section MaximalBalancedDomains

variable {g : ℕ}

private lemma one_sub_weighted_sum_ne_zero_local {q : Fin g → ℝ} (hq : ∀ i, 0 ≤ q i)
    {z w : Fin g → ℂ} (hz : ∑ i : Fin g, q i * ‖z i‖ ^ 2 < 1)
    (hw : ∑ i : Fin g, q i * ‖w i‖ ^ 2 < 1) :
    1 - ∑ i : Fin g, (q i : ℂ) * (z i * starRingEnd ℂ (w i)) ≠ 0 := by
  have hnorm : ‖∑ i : Fin g, (q i : ℂ) * (z i * starRingEnd ℂ (w i))‖ < 1 := by
    calc ‖∑ i : Fin g, (q i : ℂ) * (z i * starRingEnd ℂ (w i))‖
        ≤ ∑ i : Fin g, ‖(q i : ℂ) * (z i * starRingEnd ℂ (w i))‖ := norm_sum_le _ _
      _ = ∑ i : Fin g, q i * (‖z i‖ * ‖w i‖) := Finset.sum_congr rfl fun i _ ↦ by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hq i), RCLike.norm_conj]
      _ ≤ ∑ i : Fin g, (q i * ‖z i‖ ^ 2 + q i * ‖w i‖ ^ 2) / 2 := Finset.sum_le_sum fun i _ ↦ by
          nlinarith [hq i, sq_nonneg (‖z i‖ - ‖w i‖)]
      _ = ((∑ i : Fin g, q i * ‖z i‖ ^ 2) + ∑ i : Fin g, q i * ‖w i‖ ^ 2) / 2 := by
          rw [← Finset.sum_div, Finset.sum_add_distrib]
      _ < 1 := by linarith
  exact sub_ne_zero.mpr fun h ↦ lt_irrefl (1 : ℝ) (by rwa [← h, norm_one] at hnorm)

private lemma diagConvDomain_eq_univ_of_linear_support {c : (Fin g → ℕ) → ℝ}
    (hc0 : c 0 = 0) (hc2 : ∀ a, 2 ≤ multiLen a → c a = 0) :
    Complex.diagConvDomain c = Set.univ := by
  classical
  let S : Finset (Fin g → ℕ) := Finset.univ.image (fun i : Fin g ↦ Pi.single i (1 : ℕ))
  have hzero (a : Fin g → ℕ) (ha : a ∉ S) : c a = 0 := by
    rcases eq_or_ne (multiLen a) 0 with h0 | hne0
    · rw [multiLen_eq_zero_iff.mp h0, hc0]
    · rcases eq_or_ne (multiLen a) 1 with h1 | hne1
      · have hne : a ≠ 0 := by rintro rfl; simp at h1
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hne; rw [Pi.zero_apply] at hi
        have hai : a i = 1 := by have := apply_le_multiLen a i; omega
        have heq : a = Pi.single i 1 := funext fun j ↦ by
          by_cases hij : j = i
          · subst hij; simp [hai]
          · simp only [Pi.single_eq_of_ne hij]; by_contra hj
            have h2 : 2 ≤ multiLen a := by
              rw [multiLen_def]
              calc 2 ≤ a i + a j := by omega
                _ = ∑ k ∈ ({i, j} : Finset (Fin g)), a k := (Finset.sum_pair (Ne.symm hij)).symm
                _ ≤ ∑ k : Fin g, a k :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
                    Nat.zero_le _
            omega
        exact (ha (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq.symm⟩)).elim
      · exact hc2 a (by omega)
  ext x
  simp only [Set.mem_univ, iff_true, Complex.diagConvDomain_eq_setOf_exists_ball_summable]
  refine ⟨1, one_pos, fun y _ ↦ summable_of_ne_finset_zero (s := S) fun a ha ↦ ?_⟩
  rw [hzero a ha, abs_zero, zero_mul]

/-- The diagonal convergence domain of the master certificate of `prodBergmanCoeff p` is all of
`Fin g → ℂ` (showing why Remark 8.12 (verygen) refers to the sub-unit domain
`diagUnitDomain (masterCertCoeff (prodBergmanCoeff p))` rather than `Complex.diagConvDomain`). -/
theorem diagConvDomain_masterCertCoeff_prodBergmanCoeff_eq_univ {p : Fin g → ℕ}
    (hp : ∀ i, 1 ≤ p i) :
    Complex.diagConvDomain (masterCertCoeff (prodBergmanCoeff p)) = Set.univ :=
  diagConvDomain_eq_univ_of_linear_support (masterCertCoeff_zero _)
    fun _ ha ↦ masterCertCoeff_prodBergmanCoeff_of_two_le hp ha

/-- The diagonal convergence domain of the master certificate of `ballBergmanCoeff α` is all of
`Fin g → ℂ`. -/
theorem diagConvDomain_masterCertCoeff_ballBergmanCoeff_eq_univ {α : ℕ} (hα : 1 ≤ α) :
    Complex.diagConvDomain (masterCertCoeff (ballBergmanCoeff (g := g) α)) = Set.univ :=
  diagConvDomain_eq_univ_of_linear_support (masterCertCoeff_zero _)
    fun _ ha ↦ masterCertCoeff_ballBergmanCoeff_of_two_le hα ha

private lemma posSemidef_of_tendsto_local {X α : Type*} {l : Filter α} [l.NeBot]
    {K : α → X → X → ℂ} {L : X → X → ℂ} (hK : ∀ᶠ a in l, Matrix.PosSemidef (K a))
    (hlim : ∀ z w : X, Tendsto (fun a ↦ K a z w) l (𝓝 (L z w))) :
    Matrix.PosSemidef L := by
  refine TauCeti.posSemidef_iff_finite_sum.{_, _, 0}.mpr ⟨fun z w ↦ ?_, fun {ι} _ v c ↦ ?_⟩
  · have hev : ∀ᶠ a in l, star (K a z w) = K a w z :=
      hK.mono fun a ha ↦ by simpa using ha.isHermitian.apply w z
    exact tendsto_nhds_unique (((hlim z w).star).congr' hev) (hlim w z)
  · classical
    have ht1 (i j : ι) : Tendsto (fun a ↦ star (c i) * K a (v i) (v j) * c j) l
        (𝓝 (star (c i) * L (v i) (v j) * c j)) :=
      (tendsto_const_nhds.mul (hlim (v i) (v j))).mul tendsto_const_nhds
    have hsum_lim : Tendsto (fun a ↦ ∑ i : ι, ∑ j : ι, star (c i) * K a (v i) (v j) * c j) l
        (𝓝 (∑ i : ι, ∑ j : ι, star (c i) * L (v i) (v j) * c j)) := by
      have ht2 (S : Finset (ι × ι)) :
          Tendsto (fun a ↦ ∑ p ∈ S, star (c p.1) * K a (v p.1) (v p.2) * c p.2) l
            (𝓝 (∑ p ∈ S, star (c p.1) * L (v p.1) (v p.2) * c p.2)) := by
        induction S using Finset.induction_on with
        | empty => simp
        | @insert p S hp ih => simp only [Finset.sum_insert hp]; exact (ht1 p.1 p.2).add ih
      simpa only [Fintype.sum_prod_type] using ht2 Finset.univ
    have hev_nn : ∀ᶠ a in l, 0 ≤ ∑ i : ι, ∑ j : ι, star (c i) * K a (v i) (v j) * c j :=
      hK.mono fun a ha ↦ by
        have hq := (ha.submatrix v).dotProduct_mulVec_nonneg c
        have heq : star c ⬝ᵥ (Matrix.of (K a)).submatrix v v *ᵥ c =
            ∑ i : ι, ∑ j : ι, star (c i) * K a (v i) (v j) * c j := by
          simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Matrix.of_apply,
            Pi.star_apply, Finset.mul_sum, mul_assoc]
        exact heq ▸ hq
    exact RCLike.nonneg_iff.mpr
      ⟨ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hsum_lim)
        (hev_nn.mono fun _ h ↦ (RCLike.nonneg_iff.mp h).1),
       tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp hsum_lim)
        (tendsto_const_nhds.congr' (hev_nn.mono fun _ h ↦ (RCLike.nonneg_iff.mp h).2.symm))⟩

private lemma posSemidef_of_iteratedLimitRight_local {X : Type*} {n : ℕ}
    {K : (Fin n → ℝ) → X → X → ℂ} {L : X → X → ℂ} {r : ℝ} (hr : 0 < r)
    (hpsd : ∀ u : Fin n → ℝ, (∀ i, u i ∈ Set.Ioo 0 r) → Matrix.PosSemidef (K u))
    (hlim : ∀ z w : X, IteratedLimitRight n (fun u ↦ K u z w) (L z w)) :
    Matrix.PosSemidef L := by
  have hfin : ∀ {α : Type} [Fintype α] (v : α → X),
      (Matrix.of fun i j : α ↦ L (v i) (v j)).PosSemidef := by
    intro α _ v
    have haux : ∀ (m : ℕ) (M : (Fin m → ℝ) → Matrix α α ℂ) (N : Matrix α α ℂ),
        (∀ u : Fin m → ℝ, (∀ i, u i ∈ Set.Ioo 0 r) → (M u).PosSemidef) →
        (∀ i j : α, IteratedLimitRight m (fun u ↦ M u i j) (N i j)) → N.PosSemidef := by
      intro m; induction m with
      | zero =>
        intro M N hM hN
        have heq : M Fin.elim0 = N := by ext i j; exact (iteratedLimitRight_zero _ _).mp (hN i j)
        exact heq ▸ hM Fin.elim0 fun i ↦ Fin.elim0 i
      | succ m ih =>
        intro M N hM hN
        choose G hG_lim hG_tendsto using fun i j ↦ (iteratedLimitRight_succ _ _ _).mp (hN i j)
        have hall : ∀ᶠ t in 𝓝[>] (0 : ℝ),
            ∀ p : α × α, IteratedLimitRight m (fun u ↦ M (Fin.snoc u t) p.1 p.2) (G p.1 p.2 t) :=
          eventually_all.mpr fun p ↦ hG_lim p.1 p.2
        have hG_psd : ∀ᶠ t in 𝓝[>] (0 : ℝ), (Matrix.of fun i j : α ↦ G i j t).PosSemidef := by
          filter_upwards [Ioo_mem_nhdsGT hr, hall] with t ht hall'
          refine ih (fun u ↦ M (Fin.snoc u t)) _ (fun u hu ↦ hM (Fin.snoc u t) fun a ↦ ?_)
            (fun i j ↦ hall' (i, j))
          cases a using Fin.lastCases with
          | last => simpa using ht
          | cast i => simpa using hu i
        exact posSemidef_of_tendsto_local hG_psd hG_tendsto
    exact haux n (fun u ↦ Matrix.of fun i j ↦ K u (v i) (v j)) _
      (fun u hu ↦ (hpsd u hu).submatrix v) (fun i j ↦ hlim (v i) (v j))
  refine TauCeti.posSemidef_iff_finite_sum.{_, _, 0}.mpr ⟨fun z w ↦ ?_, fun {ι} _ v c ↦ ?_⟩
  · simpa [Matrix.conjTranspose_apply] using (hfin (![z, w] : Fin 2 → X)).isHermitian.apply 1 0
  · have hq := (hfin v).dotProduct_mulVec_nonneg c
    have heq : star c ⬝ᵥ (Matrix.of fun i j : ι ↦ L (v i) (v j)) *ᵥ c =
        ∑ i : ι, ∑ j : ι, star (c i) * L (v i) (v j) * c j := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, Finset.mul_sum,
        mul_assoc]
    exact heq ▸ hq

private lemma iteratedLimitRight_const_local (n : ℕ) (c : ℂ) :
    IteratedLimitRight n (fun _ : Fin n → ℝ ↦ c) c := by
  induction n with
  | zero => exact (iteratedLimitRight_zero _ _).mpr rfl
  | succ _ ih =>
    exact (iteratedLimitRight_succ _ _ _).mpr
      ⟨fun _ ↦ c, Filter.Eventually.of_forall fun _ ↦ ih, tendsto_const_nhds⟩

private lemma isCompletePickPair_comp_local {X Y : Type*} {k ℓ : X → X → ℂ}
    (hcp : IsCompletePickPair k ℓ) (ι : Y → X) :
    IsCompletePickPair (fun a b ↦ k (ι a) (ι b)) (fun a b ↦ ℓ (ι a) (ι b)) := by
  rcases isCompletePickPair_iff.mp hcp with ⟨hk, hℓ, hint⟩
  refine isCompletePickPair_iff.mpr ⟨hk.submatrix ι, hℓ.submatrix ι, fun n N z W hP ↦ ?_⟩
  have hP' : (pickMatrix k ℓ (ι ∘ z) W).PosSemidef := by
    convert hP using 1; ext ⟨i, a⟩ ⟨j, b⟩; simp [pickMatrix_apply]
  obtain ⟨Φ, hΦ_psd, hΦ_int⟩ := hint n N (ι ∘ z) W hP'
  refine ⟨Φ ∘ ι, ?_, fun i ↦ hΦ_int i⟩
  have heq : matrixMultiplierDefect (fun a b ↦ k (ι a) (ι b)) (fun a b ↦ ℓ (ι a) (ι b)) (Φ ∘ ι) =
      (matrixMultiplierDefect k ℓ Φ).submatrix (Prod.map ι id) (Prod.map ι id) := by
    ext ⟨a, i⟩ ⟨b, j⟩; simp [matrixMultiplierDefect_apply]
  exact heq ▸ hΦ_psd.submatrix _

private lemma isCompletePickPair_iterSchurKernel_local {r : ℝ} {k ℓ : ℂ → ℂ → ℂ}
    (hk_diag : ∀ z ∈ ball (0 : ℂ) r, k z z ≠ 0)
    (hcp : IsCompletePickPair (fun z w : ball (0 : ℂ) r ↦ k z.1 w.1)
      (fun z w : ball (0 : ℂ) r ↦ ℓ z.1 w.1))
    {n : ℕ} {u : Fin n → ℝ} (hu : ∀ i : Fin n, (u i : ℂ) ∈ ball (0 : ℂ) r) :
    IsCompletePickPair (fun z w : ball (0 : ℂ) r ↦ k z.1 w.1)
      (fun z w : ball (0 : ℂ) r ↦ iterSchurKernel ℓ (finRealToSeq u) n z.1 w.1) := by
  induction n with
  | zero => simpa only [iterSchurKernel_zero] using hcp
  | succ n ih =>
    let u' : Fin n → ℝ := u ∘ Fin.castSucc
    have hcongr : iterSchurKernel ℓ (finRealToSeq u) n = iterSchurKernel ℓ (finRealToSeq u') n :=
      iterSchurKernel_congr_seq fun m hm ↦ by
        simp [finRealToSeq_def, hm, Nat.lt_succ_of_lt hm, u', Fin.castSucc_mk]
    have hcp_n : IsCompletePickPair (fun z w : ball (0 : ℂ) r ↦ k z.1 w.1)
        (fun z w : ball (0 : ℂ) r ↦ iterSchurKernel ℓ (finRealToSeq u) n z.1 w.1) := by
      simpa only [hcongr] using ih (u := u') (fun i ↦ hu i.castSucc)
    have hun_mem : finRealToSeq u n ∈ ball (0 : ℂ) r := by
      simp only [finRealToSeq_def, Nat.lt_succ_self, ↓reduceDIte]; exact hu (Fin.last n)
    have hstep := isCompletePickPair_schurKernel_any hcp_n (fun z ↦ hk_diag z.1 z.2)
      ⟨finRealToSeq u n, hun_mem⟩
    have heq : schurKernel (fun z w : ball (0 : ℂ) r ↦ iterSchurKernel ℓ (finRealToSeq u) n z.1 w.1)
        ⟨finRealToSeq u n, hun_mem⟩ =
        fun z w : ball (0 : ℂ) r ↦ iterSchurKernel ℓ (finRealToSeq u) (n + 1) z.1 w.1 := by
      ext z w; simp [schurKernel_apply, iterSchurKernel_succ]
    exact heq ▸ hstep

private lemma posSemidef_and_div_of_iteratedLimitRight_local {r : ℝ} (hr : 0 < r)
    {k ℓ K : ℂ → ℂ → ℂ} (hk_ne : ∀ z ∈ ball (0 : ℂ) r, ∀ w ∈ ball (0 : ℂ) r, k z w ≠ 0)
    (hcp : IsCompletePickPair (fun z w : ball (0 : ℂ) r ↦ k z.1 w.1)
      (fun z w : ball (0 : ℂ) r ↦ ℓ z.1 w.1)) {n : ℕ}
    (hil : ∀ z ∈ ball (0 : ℂ) r, ∀ w ∈ ball (0 : ℂ) r,
      IteratedLimitRight n (fun u : Fin n → ℝ ↦ iterSchurKernel ℓ (finRealToSeq u) n z w)
        (K z w)) :
    Matrix.PosSemidef (fun z w : ball (0 : ℂ) r ↦ K z.1 w.1) ∧
      Matrix.PosSemidef (fun z w : ball (0 : ℂ) r ↦ K z.1 w.1 / k z.1 w.1) := by
  have hu_ball {u : Fin n → ℝ} (hu : ∀ i, u i ∈ Set.Ioo 0 r) (i : Fin n) :
      (u i : ℂ) ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (hu i).1.le]; exact (hu i).2
  refine ⟨posSemidef_of_iteratedLimitRight_local (n := n)
      (K := fun u (z w : ball (0 : ℂ) r) ↦ iterSchurKernel ℓ (finRealToSeq u) n z.1 w.1) hr
      (fun u hu ↦ (isCompletePickPair_iterSchurKernel_local (fun z hz ↦ hk_ne z hz z hz) hcp
        (hu_ball hu)).posSemidef_right) (fun z w ↦ hil z.1 z.2 w.1 w.2),
    posSemidef_of_iteratedLimitRight_local (n := n)
      (K := fun u (z w : ball (0 : ℂ) r) ↦
        iterSchurKernel ℓ (finRealToSeq u) n z.1 w.1 / k z.1 w.1) hr
      (fun u hu ↦ ?_) (fun z w ↦ ?_)⟩
  · have hcp_u := isCompletePickPair_iterSchurKernel_local (fun z hz ↦ hk_ne z hz z hz) hcp
      (hu_ball hu)
    obtain ⟨g, hg_psd, hg_eq⟩ :=
      exists_posSemidef_mul_of_isCompletePickPair hcp_u (fun z ↦ hk_ne z.1 z.2 z.1 z.2)
    have hdiv : (fun z w : ball (0 : ℂ) r ↦
        iterSchurKernel ℓ (finRealToSeq u) n z.1 w.1 / k z.1 w.1) = g := by
      ext z w; rw [hg_eq z w, mul_div_cancel_left₀ _ (hk_ne z.1 z.2 w.1 w.2)]
    exact hdiv ▸ hg_psd
  · exact iteratedLimitRight_div (hil z.1 z.2 w.1 w.2) (iteratedLimitRight_const_local n _)
      (hk_ne z.1 z.2 w.1 w.2)

private lemma hasSum_shift_doubleSeries_local {r : ℝ} {K : ℂ → ℂ → ℂ} {C : ℕ → ℕ → ℂ}
    (hsum : ∀ z ∈ ball (0 : ℂ) r, ∀ w ∈ ball (0 : ℂ) r,
      HasSum (fun p : ℕ × ℕ ↦ C p.1 p.2 * z ^ p.1 * starRingEnd ℂ (w ^ p.2)) (K z w))
    (d : ℕ) {z w : ℂ} (hz : z ∈ ball (0 : ℂ) r) (hw : w ∈ ball (0 : ℂ) r) :
    HasSum (fun p : ℕ × ℕ ↦
      (if d ≤ p.1 ∧ d ≤ p.2 then C (p.1 - d) (p.2 - d) else 0) * z ^ p.1 * starRingEnd ℂ (w ^ p.2))
      (z ^ d * starRingEnd ℂ (w ^ d) * K z w) := by
  have hm := (hsum z hz w hw).mul_left (z ^ d * starRingEnd ℂ (w ^ d))
  have hemb : Function.Injective (fun p : ℕ × ℕ ↦ (p.1 + d, p.2 + d)) := fun a b h ↦
    Prod.ext (by have := (Prod.mk.inj h).1; omega) (by have := (Prod.mk.inj h).2; omega)
  rw [← hasSum_subtype_iff_of_support_subset
    (s := Set.range (fun p : ℕ × ℕ ↦ (p.1 + d, p.2 + d))) (fun p hp ↦ by
      by_contra hnot; apply hp
      have hlt : ¬ (d ≤ p.1 ∧ d ≤ p.2) := by
        rintro ⟨h1, h2⟩; exact hnot ⟨(p.1 - d, p.2 - d), by ext <;> dsimp <;> omega⟩
      simp [hlt])]
  let e := Equiv.ofInjective (fun p : ℕ × ℕ ↦ (p.1 + d, p.2 + d)) hemb
  rw [← e.hasSum_iff]
  refine hm.congr_fun fun ⟨a, b⟩ ↦ ?_
  have he : (e (a, b)).1 = (a + d, b + d) := rfl
  change (if d ≤ (e (a, b)).1.1 ∧ d ≤ (e (a, b)).1.2 then
      C ((e (a, b)).1.1 - d) ((e (a, b)).1.2 - d) else 0) *
      z ^ (e (a, b)).1.1 * starRingEnd ℂ (w ^ (e (a, b)).1.2) =
    z ^ d * starRingEnd ℂ (w ^ d) * (C a b * z ^ a * starRingEnd ℂ (w ^ b))
  have hd_le : d ≤ a + d ∧ d ≤ b + d := ⟨by omega, by omega⟩
  rw [he]; simp only [hd_le, and_self, ↓reduceIte, Nat.add_sub_cancel, pow_add, map_mul]; ring

private lemma slope_mul_re_le_coeffSchurStep_of_polyRecip {r C_slope : ℝ} (hr : 0 < r)
    {k₁ K : ℂ → ℂ → ℂ} {A : ℕ → ℕ → ℂ} {k D : ℕ} {P : ℕ → ℂ}
    (hD : 1 ≤ D) (hP0 : P 0 = 1) (hP1 : P 1 = -(C_slope : ℂ))
    (hk_inv : ∀ z ∈ ball (0 : ℂ) r, ∀ w ∈ ball (0 : ℂ) r,
      (k₁ z w)⁻¹ = ∑ d ∈ Finset.range (D + 1), P d * (z * starRingEnd ℂ w) ^ d)
    (hvan : ∀ i j, i < k ∨ j < k → A i j = 0) (hre_pos : 0 < (A k k).re)
    (hK_psd : Matrix.PosSemidef (fun z w : ball (0 : ℂ) r ↦ K z.1 w.1))
    (hdiv_psd : Matrix.PosSemidef (fun z w : ball (0 : ℂ) r ↦ K z.1 w.1 / k₁ z.1 w.1))
    (hsum : ∀ z ∈ ball (0 : ℂ) r, ∀ w ∈ ball (0 : ℂ) r,
      HasSum (fun p : ℕ × ℕ ↦ A p.1 p.2 * z ^ p.1 * starRingEnd ℂ (w ^ p.2)) (K z w)) :
    C_slope * (A k k).re ≤ (coeffSchurStep A k (k + 1) (k + 1)).re ∧
      ∀ n : ℕ, (coeffSchurStep A k n n).re ≤ (A n n).re := by
  have hA_herm (i j : ℕ) : starRingEnd ℂ (A j i) = A i j := by
    have hM := posSemidef_coeff_of_hasSum hr hK_psd hsum (max i j + 1)
    simpa [RCLike.star_def] using hM.isHermitian.apply ⟨i, by omega⟩ ⟨j, by omega⟩
  have hAkk_im : (A k k).im = 0 := by
    have hM := posSemidef_coeff_of_hasSum hr hK_psd hsum (k + 1)
    exact (RCLike.nonneg_iff.mp (hM.diag_nonneg (i := ⟨k, by omega⟩))).2
  have hstep_re (n : ℕ) : (coeffSchurStep A k n n).re = (A n n).re - ‖A k n‖ ^ 2 / (A k k).re := by
    have hnum : A n k * A k n = ((‖A k n‖ ^ 2 : ℝ) : ℂ) := by
      rw [← hA_herm n k, Complex.conj_mul', Complex.ofReal_pow]
    have hden : A k k = ((A k k).re : ℂ) := Complex.ext (by simp) hAkk_im
    conv_lhs => rw [coeffSchurStep_def, Complex.sub_re, hnum, hden, ← Complex.ofReal_div,
      Complex.ofReal_re]
  refine ⟨?_, fun n ↦ ?_⟩
  · let B : ℕ → ℕ → ℂ := fun i j ↦
      ∑ d ∈ Finset.range (D + 1), P d * (if d ≤ i ∧ d ≤ j then A (i - d) (j - d) else 0)
    have hB_hasSum (z : ℂ) (hz : z ∈ ball (0 : ℂ) r) (w : ℂ) (hw : w ∈ ball (0 : ℂ) r) :
        HasSum (fun p : ℕ × ℕ ↦ B p.1 p.2 * z ^ p.1 * starRingEnd ℂ (w ^ p.2))
          (K z w / k₁ z w) := by
      have hterm (d : ℕ) : HasSum (fun p : ℕ × ℕ ↦
          (P d * (if d ≤ p.1 ∧ d ≤ p.2 then A (p.1 - d) (p.2 - d) else 0)) *
            z ^ p.1 * starRingEnd ℂ (w ^ p.2))
          (P d * (z ^ d * starRingEnd ℂ (w ^ d) * K z w)) :=
        ((hasSum_shift_doubleSeries_local hsum d hz hw).mul_left (P d)).congr_fun fun p ↦ by ring
      have htot := hasSum_sum (s := Finset.range (D + 1)) fun d _ ↦ hterm d
      have hrhs : ∑ d ∈ Finset.range (D + 1), P d * (z ^ d * starRingEnd ℂ (w ^ d) * K z w) =
          K z w / k₁ z w := by
        rw [div_eq_mul_inv, hk_inv z hz w hw, mul_comm, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [mul_pow, map_pow]; ring
      rw [hrhs] at htot
      exact htot.congr_fun fun p ↦ by
        dsimp only [B]; rw [Finset.sum_mul, Finset.sum_mul]
    have hB_psd := posSemidef_coeff_of_hasSum hr hdiv_psd hB_hasSum (k + 2)
    have hcs := hB_psd.normSq_le ⟨k, by omega⟩ ⟨k + 1, by omega⟩
    simp only [Matrix.of_apply, RCLike.normSq_eq_def', RCLike.re_to_complex] at hcs
    have hBkk : B k k = A k k := by
      dsimp only [B]; rw [Finset.sum_eq_single 0]
      · simp [hP0]
      · intro d _ hd0
        split_ifs with hle
        · rw [hvan (k - d) (k - d) (Or.inl (by omega)), mul_zero]
        · rw [mul_zero]
      · intro h0; exact (h0 (Finset.mem_range.mpr (Nat.succ_pos D))).elim
    have hBkk1 : B k (k + 1) = A k (k + 1) := by
      dsimp only [B]; rw [Finset.sum_eq_single 0]
      · simp [hP0]
      · intro d _ hd0
        split_ifs with hle
        · rw [hvan (k - d) (k + 1 - d) (Or.inl (by omega)), mul_zero]
        · rw [mul_zero]
      · intro h0; exact (h0 (Finset.mem_range.mpr (Nat.succ_pos D))).elim
    have hBk1k1 : B (k + 1) (k + 1) = A (k + 1) (k + 1) - (C_slope : ℂ) * A k k := by
      dsimp only [B]
      have hsub : ∑ d ∈ Finset.range (D + 1),
            P d * (if d ≤ k + 1 ∧ d ≤ k + 1 then A (k + 1 - d) (k + 1 - d) else 0) =
          ∑ d ∈ Finset.range 2,
            P d * (if d ≤ k + 1 ∧ d ≤ k + 1 then A (k + 1 - d) (k + 1 - d) else 0) := by
        symm
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun d _ hd ↦ ?_
        have hd2 : 2 ≤ d := by simp only [Finset.mem_range] at hd; omega
        split_ifs with hle
        · rw [hvan (k + 1 - d) (k + 1 - d) (Or.inl (by omega)), mul_zero]
        · rw [mul_zero]
      rw [hsub, Finset.sum_range_succ, Finset.sum_range_one]
      simp [hP0, hP1, sub_eq_add_neg]
    rw [hBkk, hBkk1, hBk1k1, show (A (k + 1) (k + 1) - (C_slope : ℂ) * A k k).re =
      (A (k + 1) (k + 1)).re - C_slope * (A k k).re by simp] at hcs
    rw [hstep_re (k + 1)]
    have hdiv_le : ‖A k (k + 1)‖ ^ 2 / (A k k).re ≤
        (A (k + 1) (k + 1)).re - C_slope * (A k k).re := (div_le_iff₀ hre_pos).mpr (by linarith)
    linarith
  · rw [hstep_re n]; linarith [div_nonneg (sq_nonneg ‖A k n‖) hre_pos.le]

private lemma not_isCompletePickPair_of_polyRecip_gt_one {R C_slope : ℝ} (hR : 1 < R)
    (hC : 1 < C_slope) {k₁ ℓ₁ : ℂ → ℂ → ℂ} {D : ℕ} {P : ℕ → ℂ}
    (hD : 1 ≤ D) (hP0 : P 0 = 1) (hP1 : P 1 = -(C_slope : ℂ))
    (hk_ne : ∀ z ∈ ball (0 : ℂ) R, ∀ w ∈ ball (0 : ℂ) R, k₁ z w ≠ 0)
    (hk_inv : ∀ z ∈ ball (0 : ℂ) R, ∀ w ∈ ball (0 : ℂ) R,
      (k₁ z w)⁻¹ = ∑ d ∈ Finset.range (D + 1), P d * (z * starRingEnd ℂ w) ^ d)
    (hdiff : DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ ℓ₁ p.1 (starRingEnd ℂ p.2))
      (ball (0 : ℂ) R ×ˢ ball (0 : ℂ) R))
    (hℓ_ne : ∃ z ∈ ball (0 : ℂ) R, ∃ w ∈ ball (0 : ℂ) R, ℓ₁ z w ≠ 0)
    (hcp : IsCompletePickPair (fun z w : ball (0 : ℂ) R ↦ k₁ z.1 w.1)
      (fun z w : ball (0 : ℂ) R ↦ ℓ₁ z.1 w.1)) : False := by
  let r' : ℝ := (1 + R) / 2
  have hr0 : 0 < R := by linarith
  have hr'_gt : 1 < r' := by dsimp [r']; linarith
  have hr'_lt : r' < R := by dsimp [r']; linarith
  have hr'_pos : 0 < r' := by linarith
  let f : (Fin 2 → ℂ) → ℂ := fun p ↦ ℓ₁ (p 0) (starRingEnd ℂ (p 1))
  have hf_diff : DifferentiableOn ℂ f (ball (0 : Fin 2 → ℂ) R) :=
    hdiff.comp ((differentiable_apply 0).prodMk (differentiable_apply 1)).differentiableOn
      fun p hp ↦ ⟨mem_ball_zero_iff.mpr ((pi_norm_lt_iff hr0).mp (mem_ball_zero_iff.mp hp) 0),
        mem_ball_zero_iff.mpr ((pi_norm_lt_iff hr0).mp (mem_ball_zero_iff.mp hp) 1)⟩
  have hcb_sub : (univ.pi fun _ : Fin 2 ↦ closedBall (0 : ℂ) r') ⊆ ball (0 : Fin 2 → ℂ) R :=
    fun p hp ↦ mem_ball_zero_iff.mpr <| (pi_norm_lt_iff hr0).mpr fun i ↦
      (mem_closedBall_zero_iff.mp (hp i trivial)).trans_lt hr'_lt
  have hf_cont : ContinuousOn f (univ.pi fun _ : Fin 2 ↦ closedBall (0 : ℂ) r') :=
    (hf_diff.mono hcb_sub).continuousOn
  have hd : ∀ z ∈ univ.pi (fun _ : Fin 2 ↦ closedBall (0 : ℂ) r'), ∀ i : Fin 2,
      z i ∈ ball (0 : ℂ) r' → DifferentiableAt ℂ (fun x ↦ f (Function.update z i x)) (z i) :=
    fun z hz i _ ↦ (hf_diff.differentiableAt (isOpen_ball.mem_nhds (hcb_sub hz))).comp_update i
  have hex_coeff : ∃ C : (Fin 2 → ℕ) → ℂ, ∀ w : Fin 2 → ℂ, (∀ i, ‖w i‖ < r') →
      HasSum (fun α : Fin 2 → ℕ ↦ (∏ i : Fin 2, w i ^ α i) • C α) (f w) :=
    ⟨_, fun w hw ↦ by simpa only [zero_add] using
      hf_cont.hasSum_torusIntegral_cauchyCoeff (c := 0) (R := fun _ ↦ r') hd hw⟩
  obtain ⟨C₀, hC₀⟩ := hex_coeff
  let ℓc : ℕ → ℕ → ℂ := fun i j ↦ C₀ ![i, j]
  have hℓ_hasSum (z : ℂ) (hz : z ∈ ball (0 : ℂ) r') (w : ℂ) (hw : w ∈ ball (0 : ℂ) r') :
      HasSum (fun p : ℕ × ℕ ↦ ℓc p.1 p.2 * z ^ p.1 * starRingEnd ℂ (w ^ p.2)) (ℓ₁ z w) := by
    have hw_vec : ∀ i : Fin 2, ‖(![z, starRingEnd ℂ w] : Fin 2 → ℂ) i‖ < r' :=
      Fin.forall_fin_two.mpr ⟨mem_ball_zero_iff.mp hz,
        by simpa [RCLike.norm_conj] using mem_ball_zero_iff.mp hw⟩
    have hf_eq : f ![z, starRingEnd ℂ w] = ℓ₁ z w := by simp [f]
    have hsum2 := (finTwoArrowEquiv ℕ).symm.hasSum_iff.mpr
      (hf_eq ▸ hC₀ ![z, starRingEnd ℂ w] hw_vec)
    refine hsum2.congr_fun fun ⟨a, b⟩ ↦ ?_
    simp only [Function.comp_apply, finTwoArrowEquiv_symm_apply, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, ℓc, map_pow]; ring
  let ι : ball (0 : ℂ) r' → ball (0 : ℂ) R :=
    fun z ↦ ⟨z.1, mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp z.2).trans hr'_lt)⟩
  have hcp' : IsCompletePickPair (fun z w : ball (0 : ℂ) r' ↦ k₁ z.1 w.1)
      (fun z w : ball (0 : ℂ) r' ↦ ℓ₁ z.1 w.1) := isCompletePickPair_comp_local hcp ι
  have hℓc_diag_nn (k : ℕ) : 0 ≤ (ℓc k k).re := by
    have hM := posSemidef_coeff_of_hasSum hr'_pos hcp'.posSemidef_right hℓ_hasSum (k + 1)
    exact (RCLike.nonneg_iff.mp (hM.diag_nonneg (i := ⟨k, by omega⟩))).1
  have hℓc_cs (i j : ℕ) : ‖ℓc i j‖ ^ 2 ≤ (ℓc i i).re * (ℓc j j).re := by
    have hM := posSemidef_coeff_of_hasSum hr'_pos hcp'.posSemidef_right hℓ_hasSum (max i j + 1)
    simpa [Matrix.of_apply, RCLike.normSq_eq_def', RCLike.re_to_complex] using
      hM.normSq_le ⟨i, by omega⟩ ⟨j, by omega⟩
  have hex_pos : ∃ k : ℕ, 0 < (ℓc k k).re := by
    by_contra hno; push Not at hno
    have hdiag0 (k : ℕ) : (ℓc k k).re = 0 := le_antisymm (hno k) (hℓc_diag_nn k)
    have hℓc0 (i j : ℕ) : ℓc i j = 0 := norm_eq_zero.mp <| sq_eq_zero_iff.mp <|
      le_antisymm ((hℓc_cs i j).trans (by rw [hdiag0, zero_mul])) (sq_nonneg _)
    have hℓ_zero (z w : ℂ) (hz : z ∈ ball (0 : ℂ) r') (hw : w ∈ ball (0 : ℂ) r') :
        ℓ₁ z w = 0 := by
      have h1 := hℓ_hasSum z hz w hw; simp only [hℓc0, zero_mul] at h1
      exact h1.unique hasSum_zero
    have hev : f =ᶠ[𝓝 (0 : Fin 2 → ℂ)] fun _ ↦ (0 : ℂ) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr'_pos)] with p hp
      have hp0 : p 0 ∈ ball (0 : ℂ) r' :=
        mem_ball_zero_iff.mpr ((pi_norm_lt_iff hr'_pos).mp (mem_ball_zero_iff.mp hp) 0)
      have hp1 : starRingEnd ℂ (p 1) ∈ ball (0 : ℂ) r' := by
        rw [mem_ball_zero_iff, RCLike.norm_conj]
        exact (pi_norm_lt_iff hr'_pos).mp (mem_ball_zero_iff.mp hp) 1
      exact hℓ_zero (p 0) (starRingEnd ℂ (p 1)) hp0 hp1
    have hall := Complex.forall_eq_of_eventuallyEq_nhds_of_differentiableOn isOpen_ball
      (convex_ball (0 : Fin 2 → ℂ) R).isPreconnected hf_diff (mem_ball_self hr0) hev
    obtain ⟨z₀, hz₀, w₀, hw₀, hne₀⟩ := hℓ_ne
    have hp₀ : (![z₀, starRingEnd ℂ w₀] : Fin 2 → ℂ) ∈ ball (0 : Fin 2 → ℂ) R :=
      mem_ball_zero_iff.mpr <| (pi_norm_lt_iff hr0).mpr <|
        Fin.forall_fin_two.mpr ⟨mem_ball_zero_iff.mp hz₀,
          by simpa [RCLike.norm_conj] using mem_ball_zero_iff.mp hw₀⟩
    exact hne₀ (by simpa [f] using hall ![z₀, starRingEnd ℂ w₀] hp₀)
  classical
  let k₀ : ℕ := Nat.find hex_pos
  have hk₀_pos : 0 < (ℓc k₀ k₀).re := Nat.find_spec hex_pos
  have hvan0 (i j : ℕ) (hij : i < k₀ ∨ j < k₀) : ℓc i j = 0 := by
    have hprod0 : (ℓc i i).re * (ℓc j j).re = 0 := by
      rcases hij with hi | hj
      · rw [le_antisymm (not_lt.mp (Nat.find_min hex_pos hi)) (hℓc_diag_nn i), zero_mul]
      · rw [le_antisymm (not_lt.mp (Nat.find_min hex_pos hj)) (hℓc_diag_nn j), mul_zero]
    exact norm_eq_zero.mp <| sq_eq_zero_iff.mp <|
      le_antisymm ((hℓc_cs i j).trans hprod0.le) (sq_nonneg _)
  let L : ℕ → ℕ → ℕ → ℂ := Nat.rec ℓc fun m C ↦ coeffSchurStep C (k₀ + m)
  let Km : ℕ → ℂ → ℂ → ℂ := fun m z w ↦
    ∑' p : ℕ × ℕ, L m p.1 p.2 * z ^ p.1 * starRingEnd ℂ (w ^ p.2)
  have hind : ∀ m : ℕ,
      (∀ i j, i < k₀ + m ∨ j < k₀ + m → L m i j = 0) ∧
      (∀ z ∈ ball (0 : ℂ) r', ∀ w ∈ ball (0 : ℂ) r',
        HasSum (fun p : ℕ × ℕ ↦ L m p.1 p.2 * z ^ p.1 * starRingEnd ℂ (w ^ p.2)) (Km m z w)) ∧
      (∀ z ∈ ball (0 : ℂ) r', ∀ w ∈ ball (0 : ℂ) r',
        IteratedLimitRight m (fun u : Fin m → ℝ ↦ iterSchurKernel ℓ₁ (finRealToSeq u) m z w)
          (Km m z w)) ∧
      C_slope ^ m * (ℓc k₀ k₀).re ≤ (L m (k₀ + m) (k₀ + m)).re ∧
      (∀ n : ℕ, (L m n n).re ≤ (ℓc n n).re) := by
    intro m; induction m with
    | zero =>
      refine ⟨fun i j hij ↦ hvan0 i j (by omega),
        fun z hz w hw ↦ (hℓ_hasSum z hz w hw).summable.hasSum,
        fun z hz w hw ↦ (iteratedLimitRight_zero _ _).mpr
          (by simpa [iterSchurKernel_zero, Km, L] using (hℓ_hasSum z hz w hw).tsum_eq.symm),
        by simp [L], fun _ ↦ le_rfl⟩
    | succ m ih =>
      rcases ih with ⟨hvan_m, hsum_m, hil_m, hlow_m, hdiag_m⟩
      have hC_pos : 0 < C_slope := by linarith
      have hpiv_pos : 0 < (L m (k₀ + m) (k₀ + m)).re :=
        lt_of_lt_of_le (mul_pos (pow_pos hC_pos m) hk₀_pos) hlow_m
      have hpiv_ne : L m (k₀ + m) (k₀ + m) ≠ 0 := fun h0 ↦ by simp [h0] at hpiv_pos
      obtain ⟨hKm_psd, hdiv_psd⟩ := posSemidef_and_div_of_iteratedLimitRight_local hr'_pos
        (fun z hz w hw ↦ hk_ne z (ball_subset_ball hr'_lt.le hz) w (ball_subset_ball hr'_lt.le hw))
        hcp' hil_m
      obtain ⟨hgrow, hmono⟩ := slope_mul_re_le_coeffSchurStep_of_polyRecip hr'_pos hD hP0 hP1
        (fun z hz w hw ↦ hk_inv z (ball_subset_ball hr'_lt.le hz) w (ball_subset_ball hr'_lt.le hw))
        hvan_m hpiv_pos hKm_psd hdiv_psd hsum_m
      refine ⟨fun i j hij ↦ coeffSchurStep_eq_zero_of_lt hvan_m hpiv_ne (by omega),
        fun z hz w hw ↦
          (hasSum_and_tendsto_schurKernel_of_vanishing_lt hr'_pos hvan_m hpiv_ne hsum_m
            hz hw).1.hasSum,
        fun z hz w hw ↦
          iteratedLimitRight_succ_of_vanishing_lt hr'_pos hvan_m hpiv_ne hsum_m hil_m hz hw,
        ?_, fun n ↦ (hmono n).trans (hdiag_m n)⟩
      change C_slope ^ (m + 1) * (ℓc k₀ k₀).re ≤
        (coeffSchurStep (L m) (k₀ + m) (k₀ + (m + 1)) (k₀ + (m + 1))).re
      rw [show k₀ + (m + 1) = k₀ + m + 1 by omega, pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left hlow_m hC_pos.le).trans hgrow
  have h1_mem : (1 : ℂ) ∈ ball (0 : ℂ) r' := by
    rw [mem_ball_zero_iff, norm_one]; exact hr'_gt
  have hsum_diag := ((hℓ_hasSum 1 h1_mem 1 h1_mem).summable).comp_injective
    (i := fun m : ℕ ↦ (k₀ + m, k₀ + m)) fun a b h ↦ by have := (Prod.mk.inj h).1; omega
  have hlim_zero : Tendsto (fun m : ℕ ↦ ‖ℓc (k₀ + m) (k₀ + m)‖) atTop (𝓝 0) := by
    have hnorm := hsum_diag.tendsto_cofinite_zero.norm
    rw [Nat.cofinite_eq_atTop, norm_zero] at hnorm
    exact hnorm.congr fun m ↦ by simp
  have hlower (m : ℕ) : (ℓc k₀ k₀).re ≤ ‖ℓc (k₀ + m) (k₀ + m)‖ := by
    have h1 : (1 : ℝ) ≤ C_slope ^ m := one_le_pow₀ hC.le
    calc (ℓc k₀ k₀).re
        = 1 * (ℓc k₀ k₀).re := (one_mul _).symm
      _ ≤ C_slope ^ m * (ℓc k₀ k₀).re := mul_le_mul_of_nonneg_right h1 hk₀_pos.le
      _ ≤ (ℓc (k₀ + m) (k₀ + m)).re := (hind m).2.2.2.1.trans ((hind m).2.2.2.2 (k₀ + m))
      _ ≤ ‖ℓc (k₀ + m) (k₀ + m)‖ := Complex.re_le_norm _
  have hle0 := ge_of_tendsto hlim_zero (Filter.Eventually.of_forall hlower)
  linarith

private lemma poly_one_sub_C_X_pow_coeff (c : ℂ) (n : ℕ) :
    ((1 - Polynomial.C c * Polynomial.X) ^ n).coeff 0 = 1 ∧
      ((1 - Polynomial.C c * Polynomial.X) ^ n).coeff 1 = -(n : ℂ) * c := by
  induction n with
  | zero => simp [Polynomial.coeff_one]
  | succ n ih =>
    rw [pow_succ, Polynomial.mul_coeff_zero, Polynomial.coeff_mul,
      show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide,
      Finset.sum_pair (by decide)]
    simp [Polynomial.coeff_one, ih.1, ih.2]; ring

private lemma poly_prod_coeff_zero_one {ι : Type*} (s : Finset ι) (Q : ι → Polynomial ℂ)
    (a : ι → ℂ) (h0 : ∀ i ∈ s, (Q i).coeff 0 = 1) (h1 : ∀ i ∈ s, (Q i).coeff 1 = a i) :
    (∏ i ∈ s, Q i).coeff 0 = 1 ∧ (∏ i ∈ s, Q i).coeff 1 = ∑ i ∈ s, a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    obtain ⟨hs0, hs1⟩ := ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))
    have hj0 := h0 j (Finset.mem_insert_self j s)
    have hj1 := h1 j (Finset.mem_insert_self j s)
    rw [Polynomial.mul_coeff_zero, Polynomial.coeff_mul,
      show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide,
      Finset.sum_pair (by decide)]
    simp [hs0, hs1, hj0, hj1, add_comm]

private lemma exists_mem_open_diag_ne_zero {Ω W : Set (Fin g → ℂ)}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω)
    {ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} (hℓ : Complex.IsHolomorphicKernelOn Ω ℓ)
    (hℓ_ne : ∃ z ∈ Ω, ∃ w ∈ Ω, ℓ z w ≠ 0)
    (hW_open : IsOpen W) (hW_sub : W ⊆ Ω) (hW_ne : W.Nonempty) :
    ∃ z ∈ W, ℓ z z ≠ 0 := by
  obtain ⟨z₂, hz₂, w₂, hw₂, hℓz₂w₂⟩ := hℓ_ne
  have hℓz₂ : ℓ z₂ z₂ ≠ 0 := fun h0 ↦
    hℓz₂w₂ (posSemidef_eq_zero_of_diag_eq_zero hℓ.posSemidef (x := ⟨z₂, hz₂⟩) h0 ⟨w₂, hw₂⟩).1
  by_contra hno; push Not at hno
  obtain ⟨x₀, hx₀⟩ := hW_ne
  have hev : (fun y ↦ ℓ y z₂) =ᶠ[𝓝 x₀] fun _ ↦ (0 : ℂ) := by
    filter_upwards [hW_open.mem_nhds hx₀] with y hy
    exact (posSemidef_eq_zero_of_diag_eq_zero hℓ.posSemidef (x := ⟨y, hW_sub hy⟩) (hno y hy)
      ⟨z₂, hz₂⟩).1
  exact hℓz₂ (Complex.forall_eq_of_eventuallyEq_nhds_of_differentiableOn
    hΩ_open hΩ_conn (hℓ.differentiableOn_left hz₂) (hW_sub hx₀) hev z₂ hz₂)

private lemma exists_gt_one_smul_mem {Ω : Set (Fin g → ℂ)} (hΩ_open : IsOpen Ω)
    (hΩ_bal : ∀ z ∈ Ω, ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → ζ • z ∈ Ω) {z : Fin g → ℂ} (hz : z ∈ Ω) :
    ∃ R : ℝ, 1 < R ∧ ∀ ζ ∈ ball (0 : ℂ) R, ζ • z ∈ Ω := by
  have hcont : Continuous (fun t : ℝ ↦ (t : ℂ) • z) :=
    (Complex.continuous_ofReal).smul continuous_const
  have hmem : (1 : ℝ) ∈ (fun t : ℝ ↦ (t : ℂ) • z) ⁻¹' Ω := by simpa using hz
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hΩ_open.preimage hcont) 1 hmem
  let R : ℝ := 1 + ε / 2
  have hR_gt : 1 < R := by dsimp [R]; linarith
  have hR_mem : (R : ℂ) • z ∈ Ω := hball (by
    rw [Metric.mem_ball, Real.dist_eq]; dsimp [R]
    rw [show 1 + ε / 2 - 1 = ε / 2 by ring, abs_of_pos (half_pos hε)]; linarith)
  refine ⟨R, hR_gt, fun ζ hζ ↦ ?_⟩
  have hR_pos : 0 < R := by linarith
  have hdiv_le : ‖ζ / (R : ℂ)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR_pos.le, div_le_one hR_pos]
    exact (mem_ball_zero_iff.mp hζ).le
  have hsmul := hΩ_bal ((R : ℂ) • z) hR_mem (ζ / (R : ℂ)) hdiv_le
  rwa [smul_smul, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hR_pos.ne')] at hsmul

private lemma differentiableOn_slice_of_isHolomorphicKernelOn {Ω : Set (Fin g → ℂ)}
    {ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} (hℓ : Complex.IsHolomorphicKernelOn Ω ℓ)
    {z : Fin g → ℂ} {R : ℝ} (hslice : ∀ ζ ∈ ball (0 : ℂ) R, ζ • z ∈ Ω) :
    DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ ℓ (p.1 • z) ((starRingEnd ℂ p.2) • z))
      (ball (0 : ℂ) R ×ˢ ball (0 : ℂ) R) := by
  let φ : ℂ × ℂ → (Fin g → ℂ) × (Fin g → ℂ) := fun p ↦ (p.1 • z, p.2 • star z)
  have hφ_diff : Differentiable ℂ φ :=
    (differentiable_fst.smul_const z).prodMk (differentiable_snd.smul_const (star z))
  have hmaps : Set.MapsTo φ (ball (0 : ℂ) R ×ˢ ball (0 : ℂ) R) (Ω ×ˢ (star '' Ω)) := fun p hp ↦
    ⟨hslice p.1 hp.1, ⟨(star p.2) • z,
      hslice (star p.2) (by simpa [mem_ball_zero_iff, norm_star] using hp.2),
      by rw [star_smul, star_star]⟩⟩
  have hℓ_diff := ((Complex.isHolomorphicKernelOn_def _ _).mp hℓ).2
  exact (hℓ_diff.comp hφ_diff.differentiableOn hmaps).congr fun p _ ↦ by
    simp [φ, star_smul]

/-- Maximal balanced domain theorem for general (not necessarily diagonal) holomorphic complete
Pick pairs `(prodBergmanKernel p, ℓ)` on any open connected balanced domain `Ω ⊆ 𝔻^g`:
`Ω` must be contained in `diagUnitDomain (masterCertCoeff (prodBergmanCoeff p))`. -/
theorem subset_diagUnitDomain_of_isCompletePickPair_prodBergman_holomorphic {p : Fin g → ℕ}
    (hp : ∀ i, 1 ≤ p i) {Ω : Set (Fin g → ℂ)} (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω)
    (hΩ_bal : ∀ z ∈ Ω, ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → ζ • z ∈ Ω)
    (hΩ_sub : Ω ⊆ {z : Fin g → ℂ | ∀ i, ‖z i‖ < 1})
    {ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} (hℓ : Complex.IsHolomorphicKernelOn Ω ℓ)
    (hℓ_ne : ∃ z ∈ Ω, ∃ w ∈ Ω, ℓ z w ≠ 0)
    (hcp : IsCompletePickPair (fun z w : Ω ↦ prodBergmanKernel p z.1 w.1)
      (fun z w : Ω ↦ ℓ z.1 w.1)) :
    Ω ⊆ diagUnitDomain (masterCertCoeff (prodBergmanCoeff p)) := by
  rw [diagUnitDomain_masterCertCoeff_prodBergmanCoeff hp]
  intro z₀ hz₀
  change ∑ i : Fin g, (p i : ℝ) * ‖z₀ i‖ ^ 2 < 1
  by_contra hge; push Not at hge
  obtain ⟨R₀, hR₀_gt, hR₀_slice⟩ := exists_gt_one_smul_mem hΩ_open hΩ_bal hz₀
  let t : ℝ := (1 + R₀) / 2
  have ht_gt : 1 < t := by dsimp [t]; linarith
  have ht_lt : t < R₀ := by dsimp [t]; linarith
  have hz₁_mem : (t : ℂ) • z₀ ∈ Ω := hR₀_slice (t : ℂ) (by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; exact ht_lt)
  let W : Set (Fin g → ℂ) := Ω ∩ {z : Fin g → ℂ | 1 < ∑ i : Fin g, (p i : ℝ) * ‖z i‖ ^ 2}
  have hW_open : IsOpen W := hΩ_open.inter <|
    isOpen_Ioi.preimage (show Continuous fun z : Fin g → ℂ ↦
      ∑ i : Fin g, (p i : ℝ) * ‖z i‖ ^ 2 by fun_prop)
  have hz₁_W : (t : ℂ) • z₀ ∈ W := by
    refine ⟨hz₁_mem, ?_⟩
    change 1 < ∑ i : Fin g, (p i : ℝ) * ‖((t : ℂ) • z₀) i‖ ^ 2
    have heq : ∑ i : Fin g, (p i : ℝ) * ‖((t : ℂ) • z₀) i‖ ^ 2 =
        t ^ 2 * ∑ i : Fin g, (p i : ℝ) * ‖z₀ i‖ ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by linarith), mul_pow]; ring
    rw [heq]; nlinarith
  obtain ⟨z, ⟨hzΩ, hC_gt⟩, hℓz_ne⟩ := exists_mem_open_diag_ne_zero hΩ_open hΩ_conn hℓ hℓ_ne
    hW_open Set.inter_subset_left ⟨(t : ℂ) • z₀, hz₁_W⟩
  obtain ⟨R, hR_gt, hslice⟩ := exists_gt_one_smul_mem hΩ_open hΩ_bal hzΩ
  let C_slope : ℝ := ∑ i : Fin g, (p i : ℝ) * ‖z i‖ ^ 2
  let Q : Polynomial ℂ :=
    ∏ i : Fin g, (1 - Polynomial.C ((‖z i‖ ^ 2 : ℝ) : ℂ) * Polynomial.X) ^ p i
  have hQ01 : Q.coeff 0 = 1 ∧ Q.coeff 1 = -(C_slope : ℂ) := by
    have hprod := poly_prod_coeff_zero_one Finset.univ
      (fun i : Fin g ↦ (1 - Polynomial.C ((‖z i‖ ^ 2 : ℝ) : ℂ) * Polynomial.X) ^ p i)
      (fun i : Fin g ↦ -(p i : ℂ) * ((‖z i‖ ^ 2 : ℝ) : ℂ))
      (fun i _ ↦ (poly_one_sub_C_X_pow_coeff _ (p i)).1)
      (fun i _ ↦ (poly_one_sub_C_X_pow_coeff _ (p i)).2)
    refine ⟨hprod.1, hprod.2.trans ?_⟩
    dsimp only [C_slope]; push_cast; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  let D : ℕ := max Q.natDegree 1
  have hD : 1 ≤ D := le_max_right _ _
  have hQ_eval (x : ℂ) : Polynomial.eval x Q = ∑ d ∈ Finset.range (D + 1), Q.coeff d * x ^ d := by
    rw [Polynomial.eval_eq_sum_range]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_left _ _))) ?_
    intro d _ hd
    have hgt : Q.natDegree < d := by simp only [Finset.mem_range] at hd; omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
  have hk₁_ne (u : ℂ) (hu : u ∈ ball (0 : ℂ) R) (v : ℂ) (hv : v ∈ ball (0 : ℂ) R) :
      prodBergmanKernel p (u • z) (v • z) ≠ 0 := by
    rw [prodBergmanKernel_def]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ inv_ne_zero (pow_ne_zero (p i) ?_)
    have hu1 : ‖(u • z) i‖ < 1 := hΩ_sub (hslice u hu) i
    have hv1 : ‖(v • z) i‖ < 1 := hΩ_sub (hslice v hv) i
    refine sub_ne_zero.mpr fun h0 ↦ ?_
    have hn : ‖(u • z) i * starRingEnd ℂ ((v • z) i)‖ = 1 := by
      rw [show (u • z) i * starRingEnd ℂ ((v • z) i) = 1 from h0.symm, norm_one]
    rw [norm_mul, RCLike.norm_conj] at hn
    nlinarith [norm_nonneg ((u • z) i), norm_nonneg ((v • z) i)]
  have hk₁_inv (u : ℂ) (_hu : u ∈ ball (0 : ℂ) R) (v : ℂ) (_hv : v ∈ ball (0 : ℂ) R) :
      (prodBergmanKernel p (u • z) (v • z))⁻¹ =
        ∑ d ∈ Finset.range (D + 1), Q.coeff d * (u * starRingEnd ℂ v) ^ d := by
    rw [← hQ_eval, prodBergmanKernel_def, ← Finset.prod_inv_distrib]
    simp only [inv_inv, Q, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    congr 2
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul]
    have hz_sq : z i * starRingEnd ℂ (z i) = ((‖z i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    linear_combination (u * starRingEnd ℂ v) * hz_sq
  have h1_mem : (1 : ℂ) ∈ ball (0 : ℂ) R := by rw [mem_ball_zero_iff, norm_one]; exact hR_gt
  have hℓ1_ne : ∃ u ∈ ball (0 : ℂ) R, ∃ v ∈ ball (0 : ℂ) R, ℓ (u • z) (v • z) ≠ 0 :=
    ⟨1, h1_mem, 1, h1_mem, by simpa using hℓz_ne⟩
  exact not_isCompletePickPair_of_polyRecip_gt_one hR_gt hC_gt hD hQ01.1 hQ01.2 hk₁_ne hk₁_inv
    (differentiableOn_slice_of_isHolomorphicKernelOn hℓ hslice) hℓ1_ne
    (isCompletePickPair_comp_local hcp fun ζ : ball (0 : ℂ) R ↦ ⟨ζ.1 • z, hslice ζ.1 ζ.2⟩)

/-- Maximal balanced domain theorem for general (not necessarily diagonal) holomorphic complete
Pick pairs `(ballBergmanKernel g α, ℓ)` on any open connected balanced domain `Ω ⊆ 𝔹_g`:
`Ω` must be contained in `diagUnitDomain (masterCertCoeff (ballBergmanCoeff α))`. -/
theorem subset_diagUnitDomain_of_isCompletePickPair_ballBergman_holomorphic {α : ℕ} (hα : 1 ≤ α)
    {Ω : Set (Fin g → ℂ)} (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω)
    (hΩ_bal : ∀ z ∈ Ω, ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → ζ • z ∈ Ω)
    (hΩ_sub : Ω ⊆ {z : Fin g → ℂ | ∑ i : Fin g, ‖z i‖ ^ 2 < 1})
    {ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} (hℓ : Complex.IsHolomorphicKernelOn Ω ℓ)
    (hℓ_ne : ∃ z ∈ Ω, ∃ w ∈ Ω, ℓ z w ≠ 0)
    (hcp : IsCompletePickPair (fun z w : Ω ↦ ballBergmanKernel g α z.1 w.1)
      (fun z w : Ω ↦ ℓ z.1 w.1)) :
    Ω ⊆ diagUnitDomain (masterCertCoeff (ballBergmanCoeff (g := g) α)) := by
  rw [diagUnitDomain_masterCertCoeff_ballBergmanCoeff hα]
  intro z₀ hz₀
  change ∑ i : Fin g, ‖z₀ i‖ ^ 2 < (α : ℝ)⁻¹
  have hα_pos : (0 : ℝ) < α := Nat.cast_pos.mpr hα
  by_contra hge; push Not at hge
  have hge1 : 1 ≤ (α : ℝ) * ∑ i : Fin g, ‖z₀ i‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hge hα_pos.le
    rwa [mul_inv_cancel₀ hα_pos.ne'] at this
  obtain ⟨R₀, hR₀_gt, hR₀_slice⟩ := exists_gt_one_smul_mem hΩ_open hΩ_bal hz₀
  let t : ℝ := (1 + R₀) / 2
  have ht_gt : 1 < t := by dsimp [t]; linarith
  have ht_lt : t < R₀ := by dsimp [t]; linarith
  have hz₁_mem : (t : ℂ) • z₀ ∈ Ω := hR₀_slice (t : ℂ) (by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; exact ht_lt)
  let W : Set (Fin g → ℂ) := Ω ∩ {z : Fin g → ℂ | 1 < (α : ℝ) * ∑ i : Fin g, ‖z i‖ ^ 2}
  have hW_open : IsOpen W := hΩ_open.inter <|
    isOpen_Ioi.preimage (show Continuous fun z : Fin g → ℂ ↦
      (α : ℝ) * ∑ i : Fin g, ‖z i‖ ^ 2 by fun_prop)
  have hz₁_W : (t : ℂ) • z₀ ∈ W := by
    refine ⟨hz₁_mem, ?_⟩
    change 1 < (α : ℝ) * ∑ i : Fin g, ‖((t : ℂ) • z₀) i‖ ^ 2
    have hsum : ∑ i : Fin g, ‖((t : ℂ) • z₀) i‖ ^ 2 = t ^ 2 * ∑ i : Fin g, ‖z₀ i‖ ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by linarith), mul_pow]
    rw [hsum]; nlinarith
  obtain ⟨z, ⟨hzΩ, hC_gt⟩, hℓz_ne⟩ := exists_mem_open_diag_ne_zero hΩ_open hΩ_conn hℓ hℓ_ne
    hW_open Set.inter_subset_left ⟨(t : ℂ) • z₀, hz₁_W⟩
  obtain ⟨R, hR_gt, hslice⟩ := exists_gt_one_smul_mem hΩ_open hΩ_bal hzΩ
  let S_z : ℝ := ∑ i : Fin g, ‖z i‖ ^ 2
  let C_slope : ℝ := (α : ℝ) * S_z
  let Q : Polynomial ℂ := (1 - Polynomial.C (S_z : ℂ) * Polynomial.X) ^ α
  have hQ01 : Q.coeff 0 = 1 ∧ Q.coeff 1 = -(C_slope : ℂ) := by
    obtain ⟨h0, h1⟩ := poly_one_sub_C_X_pow_coeff (S_z : ℂ) α
    refine ⟨h0, h1.trans ?_⟩
    dsimp only [C_slope]; push_cast; ring
  let D : ℕ := max Q.natDegree 1
  have hD : 1 ≤ D := le_max_right _ _
  have hQ_eval (x : ℂ) : Polynomial.eval x Q = ∑ d ∈ Finset.range (D + 1), Q.coeff d * x ^ d := by
    rw [Polynomial.eval_eq_sum_range]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_left _ _))) ?_
    intro d _ hd
    have hgt : Q.natDegree < d := by simp only [Finset.mem_range] at hd; omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
  have hk₁_ne (u : ℂ) (hu : u ∈ ball (0 : ℂ) R) (v : ℂ) (hv : v ∈ ball (0 : ℂ) R) :
      ballBergmanKernel g α (u • z) (v • z) ≠ 0 := by
    rw [ballBergmanKernel_def]
    refine inv_ne_zero (pow_ne_zero α ?_)
    have hu1 : ∑ i : Fin g, ‖(u • z) i‖ ^ 2 < 1 := hΩ_sub (hslice u hu)
    have hv1 : ∑ i : Fin g, ‖(v • z) i‖ ^ 2 < 1 := hΩ_sub (hslice v hv)
    simpa only [Complex.ofReal_one, one_mul] using
      one_sub_weighted_sum_ne_zero_local (q := fun _ : Fin g ↦ (1 : ℝ))
        (fun _ ↦ zero_le_one) (by simpa only [one_mul] using hu1)
        (by simpa only [one_mul] using hv1)
  have hk₁_inv (u : ℂ) (_hu : u ∈ ball (0 : ℂ) R) (v : ℂ) (_hv : v ∈ ball (0 : ℂ) R) :
      (ballBergmanKernel g α (u • z) (v • z))⁻¹ =
        ∑ d ∈ Finset.range (D + 1), Q.coeff d * (u * starRingEnd ℂ v) ^ d := by
    rw [← hQ_eval, ballBergmanKernel_def, inv_inv]
    simp only [Q, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    congr 2
    dsimp only [S_z]; push_cast; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul]
    have hz_sq : z i * starRingEnd ℂ (z i) = ((‖z i‖ : ℂ) ^ 2) := by
      have h := Complex.mul_conj (z i)
      rw [Complex.normSq_eq_norm_sq] at h
      simpa only [Complex.ofReal_pow] using h
    linear_combination (u * starRingEnd ℂ v) * hz_sq
  have h1_mem : (1 : ℂ) ∈ ball (0 : ℂ) R := by rw [mem_ball_zero_iff, norm_one]; exact hR_gt
  have hℓ1_ne : ∃ u ∈ ball (0 : ℂ) R, ∃ v ∈ ball (0 : ℂ) R, ℓ (u • z) (v • z) ≠ 0 :=
    ⟨1, h1_mem, 1, h1_mem, by simpa using hℓz_ne⟩
  exact not_isCompletePickPair_of_polyRecip_gt_one hR_gt hC_gt hD hQ01.1 hQ01.2 hk₁_ne hk₁_inv
    (differentiableOn_slice_of_isHolomorphicKernelOn hℓ hslice) hℓ1_ne
    (isCompletePickPair_comp_local hcp fun ζ : ball (0 : ℂ) R ↦ ⟨ζ.1 • z, hslice ζ.1 ζ.2⟩)

private lemma weighted_sum_sq_le_one_subset_closure {q : Fin g → ℝ} (hq : ∀ i, 0 ≤ q i) :
    {z : Fin g → ℂ | ∑ i : Fin g, q i * ‖z i‖ ^ 2 ≤ 1} ⊆
      closure {z : Fin g → ℂ | ∑ i : Fin g, q i * ‖z i‖ ^ 2 < 1} := by
  intro z hz
  change ∑ i : Fin g, q i * ‖z i‖ ^ 2 ≤ 1 at hz
  refine mem_closure_of_tendsto (f := fun t : ℝ ↦ (t : ℂ) • z)
    (b := 𝓝[<] (1 : ℝ)) ?_ ?_
  · exact ((Complex.continuous_ofReal.smul continuous_const).continuousWithinAt.tendsto).trans
      (by simp)
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    have hsum : ∑ i : Fin g, q i * ‖((t : ℂ) • z) i‖ ^ 2 =
        t ^ 2 * ∑ i : Fin g, q i * ‖z i‖ ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ht.1.le, mul_pow]; ring
    rw [hsum]
    have ht2 : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
    have hfz : 0 ≤ ∑ i : Fin g, q i * ‖z i‖ ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hq i) (sq_nonneg _)
    nlinarith

private lemma exists_weighted_sum_sq_ball_subset {q : Fin g → ℝ} (hq : ∀ i, 2 ≤ q i)
    {Ω : Set (Fin g → ℂ)} (hΩ_open : IsOpen Ω)
    (hK_sub : {z : Fin g → ℂ | ∑ i : Fin g, q i * ‖z i‖ ^ 2 ≤ 1} ⊆ Ω) :
    ∃ R : ℝ, 1 < R ∧ R < 2 ∧
      {z : Fin g → ℂ | ∑ i : Fin g, q i * ‖z i‖ ^ 2 < R} ⊆ Ω := by
  let f : (Fin g → ℂ) → ℝ := fun z ↦ ∑ i : Fin g, q i * ‖z i‖ ^ 2
  have hf_cont : Continuous f := by fun_prop
  let K₂ : Set (Fin g → ℂ) := {z : Fin g → ℂ | f z ≤ 2}
  have hK₂_sub : K₂ ⊆ closedBall (0 : Fin g → ℂ) (Real.sqrt 2) := fun z hz ↦ by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg 2)]
    intro i
    refine Real.le_sqrt_of_sq_le ?_
    have hi_le : ‖z i‖ ^ 2 ≤ f z := by
      have hsingle : q i * ‖z i‖ ^ 2 ≤ f z :=
        Finset.single_le_sum (f := fun j ↦ q j * ‖z j‖ ^ 2)
          (fun j _ ↦ mul_nonneg (by linarith [hq j]) (sq_nonneg _)) (Finset.mem_univ i)
      nlinarith [hq i, sq_nonneg ‖z i‖]
    exact hi_le.trans hz
  have hK₂_comp : IsCompact K₂ :=
    (isCompact_closedBall (0 : Fin g → ℂ) (Real.sqrt 2)).of_isClosed_subset
      (isClosed_le hf_cont continuous_const) hK₂_sub
  let S : Set (Fin g → ℂ) := K₂ ∩ Ωᶜ
  have hS_comp : IsCompact S := hK₂_comp.inter_right hΩ_open.isClosed_compl
  by_cases hS : S.Nonempty
  · obtain ⟨z_min, hz_min, hmin⟩ := hS_comp.exists_isMinOn hS hf_cont.continuousOn
    have hm_gt : 1 < f z_min := by
      by_contra hle; push Not at hle
      exact hz_min.2 (hK_sub hle)
    refine ⟨min (3 / 2) ((1 + f z_min) / 2), lt_min (by norm_num) (by linarith),
      (min_le_left _ _).trans_lt (by norm_num), fun z hz ↦ ?_⟩
    change f z < min (3 / 2) ((1 + f z_min) / 2) at hz
    by_contra hzΩ
    have hzK₂ : z ∈ K₂ := (le_of_lt (hz.trans_le ((min_le_left _ _).trans (by norm_num))))
    have hzS : z ∈ S := ⟨hzK₂, hzΩ⟩
    have hle : f z_min ≤ f z := hmin hzS
    have hlt : f z < f z_min := hz.trans_le ((min_le_right _ _).trans (by linarith))
    linarith
  · refine ⟨3 / 2, by norm_num, by norm_num, fun z hz ↦ ?_⟩
    change f z < 3 / 2 at hz
    by_contra hzΩ
    exact hS ⟨z, hz.le.trans (by norm_num), hzΩ⟩

private lemma isPreconnected_weighted_sum_sq_lt {q : Fin g → ℝ} (hq : ∀ i, 0 ≤ q i) (R : ℝ) :
    IsPreconnected {z : Fin g → ℂ | ∑ i : Fin g, q i * ‖z i‖ ^ 2 < R} := by
  refine Convex.isPreconnected ?_
  intro x hx y hy a b ha hb hab
  change ∑ i : Fin g, q i * ‖(a • x + b • y) i‖ ^ 2 < R
  change ∑ i : Fin g, q i * ‖x i‖ ^ 2 < R at hx
  change ∑ i : Fin g, q i * ‖y i‖ ^ 2 < R at hy
  have hterm (i : Fin g) :
      ‖(a • x + b • y) i‖ ^ 2 ≤ a * ‖x i‖ ^ 2 + b * ‖y i‖ ^ 2 := by
    have htri : ‖(a • x + b • y) i‖ ≤ a * ‖x i‖ + b * ‖y i‖ := by
      simpa [Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] using
        norm_add_le ((a : ℝ) • x i) ((b : ℝ) • y i)
    have hsq : (a * ‖x i‖ + b * ‖y i‖) ^ 2 ≤ a * ‖x i‖ ^ 2 + b * ‖y i‖ ^ 2 := by
      have hb_eq : b = 1 - a := by linarith
      subst hb_eq
      have hdiff : 0 ≤ a * (1 - a) * (‖x i‖ - ‖y i‖) ^ 2 :=
        mul_nonneg (mul_nonneg ha (by linarith)) (sq_nonneg _)
      linarith
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq
  calc ∑ i : Fin g, q i * ‖(a • x + b • y) i‖ ^ 2
      ≤ ∑ i : Fin g, (a * (q i * ‖x i‖ ^ 2) + b * (q i * ‖y i‖ ^ 2)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have := mul_le_mul_of_nonneg_left (hterm i) (hq i)
        linarith
    _ = a * ∑ i : Fin g, q i * ‖x i‖ ^ 2 + b * ∑ i : Fin g, q i * ‖y i‖ ^ 2 := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ < a * R + b * R := by
        by_cases ha0 : a = 0
        · subst ha0; have hb1 : b = 1 := by linarith
          subst hb1; simpa using hy
        · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
          linarith [mul_lt_mul_of_pos_left hx ha_pos, mul_le_mul_of_nonneg_left hy.le hb]
    _ = R := by rw [← add_mul, hab, one_mul]

/-- Unbalanced maximal domain theorem for general (not necessarily diagonal) holomorphic complete
Pick pairs `(prodBergmanKernel p, ℓ)` on any open connected domain `Ω ⊆ 𝔻^g` (`g ≥ 1`): `Ω`
cannot contain the closure of `diagUnitDomain (masterCertCoeff (prodBergmanCoeff p))`. -/
theorem not_closure_diagUnitDomain_subset_of_isCompletePickPair_prodBergman_holomorphic
    [NeZero g] {p : Fin g → ℕ} (hp : ∀ i, 1 ≤ p i)
    {Ω : Set (Fin g → ℂ)} (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω)
    (hΩ_sub : Ω ⊆ {z : Fin g → ℂ | ∀ i, ‖z i‖ < 1})
    {ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} (hℓ : Complex.IsHolomorphicKernelOn Ω ℓ)
    (hℓ_ne : ∃ z ∈ Ω, ∃ w ∈ Ω, ℓ z w ≠ 0)
    (hcp : IsCompletePickPair (fun z w : Ω ↦ prodBergmanKernel p z.1 w.1)
      (fun z w : Ω ↦ ℓ z.1 w.1)) :
    ¬ (closure (diagUnitDomain (masterCertCoeff (prodBergmanCoeff p))) ⊆ Ω) := by
  intro hsub
  rw [diagUnitDomain_masterCertCoeff_prodBergmanCoeff hp] at hsub
  have hK_sub : {z : Fin g → ℂ | ∑ i : Fin g, (p i : ℝ) * ‖z i‖ ^ 2 ≤ 1} ⊆ Ω :=
    (weighted_sum_sq_le_one_subset_closure fun i ↦ Nat.cast_nonneg (p i)).trans hsub
  by_cases h2 : ∀ i, 2 ≤ p i
  · obtain ⟨R, hR1, hR2, hB_subΩ⟩ :=
      exists_weighted_sum_sq_ball_subset (q := fun i ↦ (p i : ℝ))
        (fun i ↦ by exact_mod_cast h2 i) hΩ_open hK_sub
    let B : Set (Fin g → ℂ) := {z : Fin g → ℂ | ∑ i : Fin g, (p i : ℝ) * ‖z i‖ ^ 2 < R}
    have hB_open : IsOpen B := isOpen_lt (by fun_prop) continuous_const
    have hB_conn : IsPreconnected B :=
      isPreconnected_weighted_sum_sq_lt (fun i ↦ Nat.cast_nonneg (p i)) R
    have hB_bal : ∀ z ∈ B, ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → ζ • z ∈ B := fun z hz ζ hζ ↦ by
      change ∑ i : Fin g, (p i : ℝ) * ‖z i‖ ^ 2 < R at hz
      change ∑ i : Fin g, (p i : ℝ) * ‖(ζ • z) i‖ ^ 2 < R
      have heq : ∑ i : Fin g, (p i : ℝ) * ‖(ζ • z) i‖ ^ 2 =
          ‖ζ‖ ^ 2 * ∑ i : Fin g, (p i : ℝ) * ‖z i‖ ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]; ring
      rw [heq]
      have hfz : 0 ≤ ∑ i : Fin g, (p i : ℝ) * ‖z i‖ ^ 2 :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
      have hζ2 : ‖ζ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ζ]
      have hprod := mul_le_mul_of_nonneg_right hζ2 hfz
      linarith
    have hB_subD : B ⊆ {z : Fin g → ℂ | ∀ i, ‖z i‖ < 1} := fun z hz i ↦ by
      have hsingle : (2 : ℝ) * ‖z i‖ ^ 2 ≤ ∑ j : Fin g, (p j : ℝ) * ‖z j‖ ^ 2 := by
        have h1 : (p i : ℝ) * ‖z i‖ ^ 2 ≤ ∑ j : Fin g, (p j : ℝ) * ‖z j‖ ^ 2 :=
          Finset.single_le_sum (f := fun j ↦ (p j : ℝ) * ‖z j‖ ^ 2)
            (fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (Finset.mem_univ i)
        have hpi : (2 : ℝ) ≤ p i := by exact_mod_cast h2 i
        nlinarith [sq_nonneg ‖z i‖]
      have hsq : ‖z i‖ ^ 2 < 1 := by linarith [show ∑ j : Fin g, (p j : ℝ) * ‖z j‖ ^ 2 < R from hz]
      nlinarith [norm_nonneg (z i)]
    have h0B : (0 : Fin g → ℂ) ∈ B := by
      change ∑ i : Fin g, (p i : ℝ) * ‖(0 : Fin g → ℂ) i‖ ^ 2 < R
      simpa using zero_lt_one.trans hR1
    obtain ⟨z_ne, hz_neB, hℓz_ne⟩ := exists_mem_open_diag_ne_zero hΩ_open hΩ_conn hℓ hℓ_ne
      hB_open hB_subΩ ⟨0, h0B⟩
    have hB_subU := subset_diagUnitDomain_of_isCompletePickPair_prodBergman_holomorphic hp
      hB_open hB_conn hB_bal hB_subD (hℓ.mono hB_subΩ) ⟨z_ne, hz_neB, z_ne, hz_neB, hℓz_ne⟩
      (isCompletePickPair_comp_local hcp fun z : B ↦ ⟨z.1, hB_subΩ z.2⟩)
    rw [diagUnitDomain_masterCertCoeff_prodBergmanCoeff hp] at hB_subU
    let i₀ : Fin g := ⟨0, NeZero.pos g⟩
    let c : ℝ := Real.sqrt (((1 + R) / 2) / (p i₀ : ℝ))
    let z₁ : Fin g → ℂ := Pi.single i₀ (c : ℂ)
    have hpi_pos : (0 : ℝ) < p i₀ := by exact_mod_cast hp i₀
    have hc_sq : c ^ 2 = ((1 + R) / 2) / (p i₀ : ℝ) :=
      Real.sq_sqrt (div_nonneg (by linarith) hpi_pos.le)
    have hz₁_sum : ∑ i : Fin g, (p i : ℝ) * ‖z₁ i‖ ^ 2 = (1 + R) / 2 := by
      have hsum : ∑ i : Fin g, (p i : ℝ) * ‖z₁ i‖ ^ 2 = (p i₀ : ℝ) * c ^ 2 := by
        rw [Finset.sum_eq_single i₀]
        · simp [z₁, Complex.norm_real]
        · intro j _ hj; simp [z₁, Pi.single_eq_of_ne hj]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      rw [hsum, hc_sq, mul_div_cancel₀ _ hpi_pos.ne']
    have hz₁_B : z₁ ∈ B := by change ∑ i : Fin g, (p i : ℝ) * ‖z₁ i‖ ^ 2 < R; linarith
    have hz₁_U : ∑ i : Fin g, (p i : ℝ) * ‖z₁ i‖ ^ 2 < 1 := hB_subU hz₁_B
    linarith
  · push Not at h2
    obtain ⟨i₀, hi₀⟩ := h2
    have hpi : p i₀ = 1 := by have := hp i₀; omega
    let z₀ : Fin g → ℂ := Pi.single i₀ (1 : ℂ)
    have hz₀_K : z₀ ∈ {z : Fin g → ℂ | ∑ i : Fin g, (p i : ℝ) * ‖z i‖ ^ 2 ≤ 1} := by
      change ∑ i : Fin g, (p i : ℝ) * ‖z₀ i‖ ^ 2 ≤ 1
      rw [Finset.sum_eq_single i₀]
      · simp [z₀, hpi]
      · intro j _ hj; simp [z₀, Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    have h1 := hΩ_sub (hK_sub hz₀_K) i₀
    simp [z₀] at h1

/-- Unbalanced maximal domain theorem for general (not necessarily diagonal) holomorphic complete
Pick pairs `(ballBergmanKernel g α, ℓ)` on any open connected domain `Ω ⊆ 𝔹_g` (`g ≥ 1`): `Ω`
cannot contain the closure of `diagUnitDomain (masterCertCoeff (ballBergmanCoeff α))`. -/
theorem not_closure_diagUnitDomain_subset_of_isCompletePickPair_ballBergman_holomorphic
    [NeZero g] {α : ℕ} (hα : 1 ≤ α)
    {Ω : Set (Fin g → ℂ)} (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω)
    (hΩ_sub : Ω ⊆ {z : Fin g → ℂ | ∑ i : Fin g, ‖z i‖ ^ 2 < 1})
    {ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} (hℓ : Complex.IsHolomorphicKernelOn Ω ℓ)
    (hℓ_ne : ∃ z ∈ Ω, ∃ w ∈ Ω, ℓ z w ≠ 0)
    (hcp : IsCompletePickPair (fun z w : Ω ↦ ballBergmanKernel g α z.1 w.1)
      (fun z w : Ω ↦ ℓ z.1 w.1)) :
    ¬ (closure (diagUnitDomain (masterCertCoeff (ballBergmanCoeff (g := g) α))) ⊆ Ω) := by
  intro hsub
  rw [diagUnitDomain_masterCertCoeff_ballBergmanCoeff hα] at hsub
  have hα_pos : (0 : ℝ) < α := Nat.cast_pos.mpr hα
  have hU_eq : {z : Fin g → ℂ | ∑ i : Fin g, ‖z i‖ ^ 2 < (α : ℝ)⁻¹} =
      {z : Fin g → ℂ | ∑ i : Fin g, (α : ℝ) * ‖z i‖ ^ 2 < 1} := by
    ext z; simp only [Set.mem_ofPred_eq, ← Finset.mul_sum]
    exact ⟨fun h ↦ by nlinarith [mul_inv_cancel₀ hα_pos.ne'],
      fun h ↦ by
        have := mul_lt_mul_of_pos_left h (inv_pos.mpr hα_pos)
        rwa [inv_mul_cancel_left₀ hα_pos.ne', mul_one] at this⟩
  rw [hU_eq] at hsub
  have hK_sub : {z : Fin g → ℂ | ∑ i : Fin g, (α : ℝ) * ‖z i‖ ^ 2 ≤ 1} ⊆ Ω :=
    (weighted_sum_sq_le_one_subset_closure fun _ ↦ hα_pos.le).trans hsub
  by_cases h2 : 2 ≤ α
  · obtain ⟨R, hR1, hR2, hB_subΩ⟩ :=
      exists_weighted_sum_sq_ball_subset (q := fun _ : Fin g ↦ (α : ℝ))
        (fun _ ↦ by exact_mod_cast h2) hΩ_open hK_sub
    let B : Set (Fin g → ℂ) := {z : Fin g → ℂ | ∑ i : Fin g, (α : ℝ) * ‖z i‖ ^ 2 < R}
    have hB_open : IsOpen B := isOpen_lt (by fun_prop) continuous_const
    have hB_conn : IsPreconnected B := isPreconnected_weighted_sum_sq_lt (fun _ ↦ hα_pos.le) R
    have hB_bal : ∀ z ∈ B, ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → ζ • z ∈ B := fun z hz ζ hζ ↦ by
      change ∑ i : Fin g, (α : ℝ) * ‖z i‖ ^ 2 < R at hz
      change ∑ i : Fin g, (α : ℝ) * ‖(ζ • z) i‖ ^ 2 < R
      have heq : ∑ i : Fin g, (α : ℝ) * ‖(ζ • z) i‖ ^ 2 =
          ‖ζ‖ ^ 2 * ∑ i : Fin g, (α : ℝ) * ‖z i‖ ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]; ring
      rw [heq]
      have hfz : 0 ≤ ∑ i : Fin g, (α : ℝ) * ‖z i‖ ^ 2 :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg hα_pos.le (sq_nonneg _)
      have hζ2 : ‖ζ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ζ]
      have hprod := mul_le_mul_of_nonneg_right hζ2 hfz
      linarith
    have hB_subD : B ⊆ {z : Fin g → ℂ | ∑ i : Fin g, ‖z i‖ ^ 2 < 1} := fun z hz ↦ by
      change ∑ i : Fin g, (α : ℝ) * ‖z i‖ ^ 2 < R at hz
      change ∑ i : Fin g, ‖z i‖ ^ 2 < 1
      have hlt : (α : ℝ) * ∑ i : Fin g, ‖z i‖ ^ 2 < R := by
        simpa [Finset.mul_sum] using hz
      have hα2 : (2 : ℝ) ≤ α := by exact_mod_cast h2
      nlinarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg ‖z i‖]
    have h0B : (0 : Fin g → ℂ) ∈ B := by
      change ∑ i : Fin g, (α : ℝ) * ‖(0 : Fin g → ℂ) i‖ ^ 2 < R
      simpa using zero_lt_one.trans hR1
    obtain ⟨z_ne, hz_neB, hℓz_ne⟩ := exists_mem_open_diag_ne_zero hΩ_open hΩ_conn hℓ hℓ_ne
      hB_open hB_subΩ ⟨0, h0B⟩
    have hB_subU := subset_diagUnitDomain_of_isCompletePickPair_ballBergman_holomorphic hα
      hB_open hB_conn hB_bal hB_subD (hℓ.mono hB_subΩ) ⟨z_ne, hz_neB, z_ne, hz_neB, hℓz_ne⟩
      (isCompletePickPair_comp_local hcp fun z : B ↦ ⟨z.1, hB_subΩ z.2⟩)
    rw [diagUnitDomain_masterCertCoeff_ballBergmanCoeff hα] at hB_subU
    let i₀ : Fin g := ⟨0, NeZero.pos g⟩
    let c : ℝ := Real.sqrt (((1 + R) / 2) / (α : ℝ))
    let z₁ : Fin g → ℂ := Pi.single i₀ (c : ℂ)
    have hc_sq : c ^ 2 = ((1 + R) / 2) / (α : ℝ) :=
      Real.sq_sqrt (div_nonneg (by linarith) hα_pos.le)
    have hz₁_sum : ∑ i : Fin g, (α : ℝ) * ‖z₁ i‖ ^ 2 = (1 + R) / 2 := by
      have hsum : ∑ i : Fin g, (α : ℝ) * ‖z₁ i‖ ^ 2 = (α : ℝ) * c ^ 2 := by
        rw [Finset.sum_eq_single i₀]
        · simp [z₁, Complex.norm_real]
        · intro j _ hj; simp [z₁, Pi.single_eq_of_ne hj]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      rw [hsum, hc_sq, mul_div_cancel₀ _ hα_pos.ne']
    have hz₁_B : z₁ ∈ B := by change ∑ i : Fin g, (α : ℝ) * ‖z₁ i‖ ^ 2 < R; linarith
    have hz₁_U : ∑ i : Fin g, ‖z₁ i‖ ^ 2 < (α : ℝ)⁻¹ := hB_subU hz₁_B
    have hz₁_lt : (α : ℝ) * ∑ i : Fin g, ‖z₁ i‖ ^ 2 < 1 := by
      have := mul_lt_mul_of_pos_left hz₁_U hα_pos
      rwa [mul_inv_cancel₀ hα_pos.ne'] at this
    rw [Finset.mul_sum] at hz₁_lt
    linarith
  · have hα1 : α = 1 := by omega
    let i₀ : Fin g := ⟨0, NeZero.pos g⟩
    let z₀ : Fin g → ℂ := Pi.single i₀ (1 : ℂ)
    have hz₀_K : z₀ ∈ {z : Fin g → ℂ | ∑ i : Fin g, (α : ℝ) * ‖z i‖ ^ 2 ≤ 1} := by
      change ∑ i : Fin g, (α : ℝ) * ‖z₀ i‖ ^ 2 ≤ 1
      rw [Finset.sum_eq_single i₀]
      · simp [z₀, hα1]
      · intro j _ hj; simp [z₀, Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    have h1 := hΩ_sub (hK_sub hz₀_K)
    have hsum1 : ∑ i : Fin g, ‖z₀ i‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single i₀]
      · simp [z₀]
      · intro j _ hj; simp [z₀, Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    change ∑ i : Fin g, ‖z₀ i‖ ^ 2 < 1 at h1
    linarith

end MaximalBalancedDomains

end Papers.arxiv_2405_16319
