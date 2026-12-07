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

public import Papers.arxiv_2405_16319.Bergman.MaxDiscPrelim

import Papers.arxiv_2405_16319.NecessaryConditions

import PaperLib.Analysis.SeveralComplexVariables.HurwitzZeroFree
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.Calculus.FDeriv.Pi.Basic
import TauCeti.Analysis.Complex.PowerSeries.Polydisc
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Maximal Disc for Complete Pick Pairs with the Bergman Kernel

This module proves that `1 / √2` is the sharp maximal radius `r ∈ (0, 1]` on which the Bergman
kernel `bergmanKernel` can form a complete Pick pair `(bergmanKernel, ℓ)` on `ball (0 : ℂ) r` with
any nonzero holomorphic kernel `ℓ`:

* Quotient positivity for iterated right-hand Schur-complement limits of complete Pick pairs, and in
  particular for `iterCoeffKernel ℓc n / k`.
* One-step diagonal Schur-pivot doubling `2 * (C k k).re ≤ (coeffSchurStep C k (k + 1) (k + 1)).re`
  whenever `K / bergmanKernel` is positive semidefinite and `C` vanishes below `k`, specializing to
  `2 * (iterCoeffSchur ℓc (n - 1) (n - 1) (n - 1)).re ≤ (iterCoeffSchur ℓc n n n).re`.
* Both the regular-kernel bound `radius_le_inv_sqrt_two_of_isCompletePickPair_bergman_of_regular`
  and the unconditional holomorphic-kernel theorem
  `radius_le_inv_sqrt_two_of_isCompletePickPair_bergman` (via bivariate Cauchy expansion, first
  nonzero diagonal Taylor index `k₀`, and `k₀`-shifted Schur induction without regularity).

## Source correspondence

Cites `The_complete_Pick_property_for_pairs_of_kernels_and_`
`Shimorins_factorization.tex`: Lemma 8.9 (lemma2), and Theorem 8.7 (t:max:disc).
-/

public section
noncomputable section

namespace Papers.arxiv_2405_16319

open Complex Filter Matrix Metric RKHS Set Topology
open scoped ComplexConjugate ComplexOrder InnerProductSpace MatrixOrder

/-! ### 1. Iterated Schur Positivity Limits and Quotient Positivity -/

private lemma posSemidef_of_tendsto {X α : Type*} {l : Filter α} [l.NeBot]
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

private lemma posSemidef_of_iteratedLimitRight {X : Type*} {n : ℕ}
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
        exact posSemidef_of_tendsto hG_psd hG_tendsto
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

private lemma iteratedLimitRight_const (n : ℕ) (c : ℂ) :
    IteratedLimitRight n (fun _ : Fin n → ℝ ↦ c) c := by
  induction n with
  | zero => exact (iteratedLimitRight_zero _ _).mpr rfl
  | succ _ ih =>
    exact (iteratedLimitRight_succ _ _ _).mpr
      ⟨fun _ ↦ c, Eventually.of_forall fun _ ↦ ih, tendsto_const_nhds⟩

private lemma isCompletePickPair_comp {X Y : Type*} {k ℓ : X → X → ℂ}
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

private lemma isCompletePickPair_iterSchurKernel_any {r : ℝ} {k ℓ : ℂ → ℂ → ℂ}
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

private lemma posSemidef_and_div_of_iteratedLimitRight {r : ℝ} (hr : 0 < r)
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
  refine ⟨posSemidef_of_iteratedLimitRight (n := n)
      (K := fun u (z w : ball (0 : ℂ) r) ↦ iterSchurKernel ℓ (finRealToSeq u) n z.1 w.1) hr
      (fun u hu ↦ (isCompletePickPair_iterSchurKernel_any (fun z hz ↦ hk_ne z hz z hz) hcp
        (hu_ball hu)).posSemidef_right) (fun z w ↦ hil z.1 z.2 w.1 w.2),
    posSemidef_of_iteratedLimitRight (n := n)
      (K := fun u (z w : ball (0 : ℂ) r) ↦
        iterSchurKernel ℓ (finRealToSeq u) n z.1 w.1 / k z.1 w.1) hr
      (fun u hu ↦ ?_) (fun z w ↦ ?_)⟩
  · have hcp_u := isCompletePickPair_iterSchurKernel_any (fun z hz ↦ hk_ne z hz z hz) hcp
      (hu_ball hu)
    obtain ⟨g, hg_psd, hg_eq⟩ :=
      exists_posSemidef_mul_of_isCompletePickPair hcp_u (fun z ↦ hk_ne z.1 z.2 z.1 z.2)
    have hdiv : (fun z w : ball (0 : ℂ) r ↦
        iterSchurKernel ℓ (finRealToSeq u) n z.1 w.1 / k z.1 w.1) = g := by
      ext z w; rw [hg_eq z w, mul_div_cancel_left₀ _ (hk_ne z.1 z.2 w.1 w.2)]
    exact hdiv ▸ hg_psd
  · exact iteratedLimitRight_div (hil z.1 z.2 w.1 w.2) (iteratedLimitRight_const n _)
      (hk_ne z.1 z.2 w.1 w.2)

/-- If `ℓ` is a regular holomorphic kernel on `ball (0 : ℂ) r` with coefficient matrix `ℓc`, `k`
never vanishes on `ball (0 : ℂ) r × ball (0 : ℂ) r`, and `(k, ℓ)` is a complete Pick pair on
`ball (0 : ℂ) r`, then `(z, w) ↦ iterCoeffKernel ℓc n z w / k z w` is positive semidefinite on
`ball (0 : ℂ) r` for every `n : ℕ`. -/
theorem posSemidef_iterCoeffKernel_div_of_isCompletePickPair {r : ℝ} {k ℓ : ℂ → ℂ → ℂ}
    {ℓc : ℕ → ℕ → ℂ} (hℓ : IsRegularHolomorphicKernelOn r ℓ ℓc)
    (hk_ne : ∀ z ∈ ball (0 : ℂ) r, ∀ w ∈ ball (0 : ℂ) r, k z w ≠ 0)
    (hcp : IsCompletePickPair (fun z w : ball (0 : ℂ) r ↦ k z.1 w.1)
      (fun z w : ball (0 : ℂ) r ↦ ℓ z.1 w.1)) (n : ℕ) :
    Matrix.PosSemidef (fun z w : ball (0 : ℂ) r ↦ iterCoeffKernel ℓc n z.1 w.1 / k z.1 w.1) :=
  (posSemidef_and_div_of_iteratedLimitRight hℓ.radius_pos hk_ne hcp
    (tendsto_iterSchurKernel_iterCoeffKernel hℓ n)).2

/-! ### 2. One-Step Bergman Pivot Doubling and the Regular-Kernel Case -/

private lemma hasSum_shift_doubleSeries {r : ℝ} {K : ℂ → ℂ → ℂ} {C : ℕ → ℕ → ℂ}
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

private lemma two_mul_re_le_coeffSchurStep_of_posSemidef_div_bergman {r : ℝ} (hr : 0 < r)
    {K : ℂ → ℂ → ℂ} {C : ℕ → ℕ → ℂ} {k : ℕ} (hvan : ∀ i j, i < k ∨ j < k → C i j = 0)
    (hre_pos : 0 < (C k k).re)
    (hK_psd : Matrix.PosSemidef (fun z w : ball (0 : ℂ) r ↦ K z.1 w.1))
    (hdiv_psd : Matrix.PosSemidef (fun z w : ball (0 : ℂ) r ↦ K z.1 w.1 / bergmanKernel z.1 w.1))
    (hsum : ∀ z ∈ ball (0 : ℂ) r, ∀ w ∈ ball (0 : ℂ) r,
      HasSum (fun p : ℕ × ℕ ↦ C p.1 p.2 * z ^ p.1 * starRingEnd ℂ (w ^ p.2)) (K z w)) :
    2 * (C k k).re ≤ (coeffSchurStep C k (k + 1) (k + 1)).re ∧
      ∀ n : ℕ, (coeffSchurStep C k n n).re ≤ (C n n).re := by
  have hC_herm (i j : ℕ) : starRingEnd ℂ (C j i) = C i j := by
    have hM := posSemidef_coeff_of_hasSum hr hK_psd hsum (max i j + 1)
    simpa [RCLike.star_def] using hM.isHermitian.apply ⟨i, by omega⟩ ⟨j, by omega⟩
  have hCkk_im : (C k k).im = 0 := by
    have hM := posSemidef_coeff_of_hasSum hr hK_psd hsum (k + 1)
    exact (RCLike.nonneg_iff.mp (hM.diag_nonneg (i := ⟨k, by omega⟩))).2
  have hstep_re (n : ℕ) : (coeffSchurStep C k n n).re =
      (C n n).re - ‖C k n‖ ^ 2 / (C k k).re := by
    have hnum : C n k * C k n = ((‖C k n‖ ^ 2 : ℝ) : ℂ) := by
      rw [← hC_herm n k, Complex.conj_mul', Complex.ofReal_pow]
    have hden : C k k = ((C k k).re : ℂ) := Complex.ext (by simp) hCkk_im
    conv_lhs => rw [coeffSchurStep_def, Complex.sub_re, hnum, hden, ← Complex.ofReal_div,
      Complex.ofReal_re]
  refine ⟨?_, fun n ↦ ?_⟩
  · let B : ℕ → ℕ → ℂ := fun i j ↦
      C i j - 2 * (if 1 ≤ i ∧ 1 ≤ j then C (i - 1) (j - 1) else 0) +
        (if 2 ≤ i ∧ 2 ≤ j then C (i - 2) (j - 2) else 0)
    have hB_hasSum (z : ℂ) (hz : z ∈ ball (0 : ℂ) r) (w : ℂ) (hw : w ∈ ball (0 : ℂ) r) :
        HasSum (fun p : ℕ × ℕ ↦ B p.1 p.2 * z ^ p.1 * starRingEnd ℂ (w ^ p.2))
          (K z w / bergmanKernel z w) := by
      have h0 := hsum z hz w hw
      have h1 := hasSum_shift_doubleSeries hsum 1 hz hw
      have h2 := hasSum_shift_doubleSeries hsum 2 hz hw
      have hzw : K z w / bergmanKernel z w =
          K z w - 2 * (z ^ 1 * starRingEnd ℂ (w ^ 1) * K z w) +
            (z ^ 2 * starRingEnd ℂ (w ^ 2) * K z w) := by
        simp only [bergmanKernel_apply, div_inv_eq_mul, pow_one, map_pow]; ring
      rw [hzw]; exact ((h0.sub (h1.mul_left 2)).add h2).congr_fun fun p ↦ by dsimp only [B]; ring
    have hB_psd := posSemidef_coeff_of_hasSum hr hdiv_psd hB_hasSum (k + 2)
    have hcs := hB_psd.normSq_le ⟨k, by omega⟩ ⟨k + 1, by omega⟩
    simp only [Matrix.of_apply, RCLike.normSq_eq_def', RCLike.re_to_complex] at hcs
    have hBkk : B k k = C k k := by
      dsimp only [B]; split_ifs with h1 h2 h2
      · simp [hvan (k - 1) (k - 1) (Or.inl (by omega)), hvan (k - 2) (k - 2) (Or.inl (by omega))]
      · simp [hvan (k - 1) (k - 1) (Or.inl (by omega))]
      · simp [hvan (k - 2) (k - 2) (Or.inl (by omega))]
      · simp
    have hBkk1 : B k (k + 1) = C k (k + 1) := by
      dsimp only [B]; split_ifs with h1 h2 h2
      · simp [hvan (k - 1) k (Or.inl (by omega)), hvan (k - 2) (k - 1) (Or.inl (by omega))]
      · simp [hvan (k - 1) k (Or.inl (by omega))]
      · simp [hvan (k - 2) (k - 1) (Or.inl (by omega))]
      · simp
    have hBk1k1 : B (k + 1) (k + 1) = C (k + 1) (k + 1) - 2 * C k k := by
      dsimp only [B]; have h1 : 1 ≤ k + 1 ∧ 1 ≤ k + 1 := ⟨by omega, by omega⟩
      simp only [h1, and_self, ↓reduceIte, Nat.add_sub_cancel]
      split_ifs with h2
      · simp [hvan (k - 1) (k - 1) (Or.inl (by omega))]
      · simp
    rw [hBkk, hBkk1, hBk1k1, show (C (k + 1) (k + 1) - 2 * C k k).re =
      (C (k + 1) (k + 1)).re - 2 * (C k k).re by simp] at hcs
    rw [hstep_re (k + 1)]
    have hdiv_le : ‖C k (k + 1)‖ ^ 2 / (C k k).re ≤
        (C (k + 1) (k + 1)).re - 2 * (C k k).re := (div_le_iff₀ hre_pos).mpr (by linarith)
    linarith
  · rw [hstep_re n]; linarith [div_nonneg (sq_nonneg ‖C k n‖) hre_pos.le]

/-- If `r ≤ 1`, `ℓ` is a regular holomorphic kernel on `ball (0 : ℂ) r` with coefficient matrix
`ℓc`, and `(bergmanKernel, ℓ)` is a complete Pick pair on `ball (0 : ℂ) r`, then
`2 * (iterCoeffSchur ℓc (n - 1) (n - 1) (n - 1)).re ≤ (iterCoeffSchur ℓc n n n).re` for all `n ≥ 1`.
-/
theorem two_mul_iterCoeffSchur_le_of_isCompletePickPair_bergman {r : ℝ} (hr1 : r ≤ 1)
    {ℓ : ℂ → ℂ → ℂ} {ℓc : ℕ → ℕ → ℂ} (hℓ : IsRegularHolomorphicKernelOn r ℓ ℓc)
    (hcp : IsCompletePickPair (fun z w : ball (0 : ℂ) r ↦ bergmanKernel z.1 w.1)
      (fun z w : ball (0 : ℂ) r ↦ ℓ z.1 w.1)) {n : ℕ} (hn : 1 ≤ n) :
    2 * (iterCoeffSchur ℓc (n - 1) (n - 1) (n - 1)).re ≤ (iterCoeffSchur ℓc n n n).re := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  let C : ℕ → ℕ → ℂ := fun i j ↦ if m ≤ i ∧ m ≤ j then iterCoeffSchur ℓc m i j else 0
  have hvan (i j : ℕ) (hij : i < m ∨ j < m) : C i j = 0 := by
    have : ¬ (m ≤ i ∧ m ≤ j) := by omega
    simp [C, this]
  have hsum_C : ∀ z ∈ ball (0 : ℂ) r, ∀ w ∈ ball (0 : ℂ) r,
      HasSum (fun p : ℕ × ℕ ↦ C p.1 p.2 * z ^ p.1 * starRingEnd ℂ (w ^ p.2))
        (iterCoeffKernel ℓc m z w) := fun u hu v hv ↦
    (hasSum_iterCoeffKernel hℓ m hu hv).congr_fun fun p ↦ by dsimp only [C]; split_ifs <;> simp
  obtain ⟨hK_psd, hdiv_psd⟩ := posSemidef_and_div_of_iteratedLimitRight hℓ.radius_pos
    (fun _ hz _ hw ↦ bergmanKernel_ne_zero hr1 hz hw) hcp
    (tendsto_iterSchurKernel_iterCoeffKernel hℓ m)
  have hre_pos : 0 < (C m m).re := by simpa [C] using (hℓ.iterCoeffSchur_pivot_pos m).1
  have hstep := (two_mul_re_le_coeffSchurStep_of_posSemidef_div_bergman hℓ.radius_pos hvan hre_pos
    hK_psd hdiv_psd hsum_C).1
  have h0 : m ≤ m + 1 := by omega
  simpa [C, coeffSchurStep_def, h0, iterCoeffSchur_succ] using hstep

private lemma geom_growth_contradiction {r : ℝ} {ℓc : ℕ → ℕ → ℂ} {k₀ : ℕ}
    (hgt : 1 / Real.sqrt 2 < r) (hk₀_pos : 0 < (ℓc k₀ k₀).re)
    (hsum : ∀ z ∈ ball (0 : ℂ) r, ∀ w ∈ ball (0 : ℂ) r,
      Summable fun p : ℕ × ℕ ↦ ℓc p.1 p.2 * z ^ p.1 * starRingEnd ℂ (w ^ p.2))
    (hgrowth : ∀ m : ℕ, 2 ^ m * (ℓc k₀ k₀).re ≤ (ℓc (k₀ + m) (k₀ + m)).re) : False := by
  have hρ_pos : 0 < 1 / Real.sqrt 2 := by positivity
  have hρ_mem : ((1 / Real.sqrt 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]; exact hgt
  have hsum_diag := (hsum _ hρ_mem _ hρ_mem).comp_injective
    (i := fun m : ℕ ↦ (k₀ + m, k₀ + m)) fun a b h ↦ by have := (Prod.mk.inj h).1; omega
  have hlim_zero : Tendsto (fun m : ℕ ↦
      ‖ℓc (k₀ + m) (k₀ + m)‖ * (2 : ℝ)⁻¹ ^ (k₀ + m)) atTop (𝓝 0) := by
    have hnorm := hsum_diag.tendsto_cofinite_zero.norm
    rw [Nat.cofinite_eq_atTop, norm_zero] at hnorm
    refine hnorm.congr fun m ↦ ?_
    rw [Function.comp_apply, norm_mul, norm_mul, map_pow, Complex.conj_ofReal, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hρ_pos.le, mul_assoc, ← mul_pow,
      show (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (2 : ℝ)⁻¹ by
        rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt zero_le_two, one_div]]
  have hlower (m : ℕ) : (ℓc k₀ k₀).re * (2 : ℝ)⁻¹ ^ k₀ ≤
      ‖ℓc (k₀ + m) (k₀ + m)‖ * (2 : ℝ)⁻¹ ^ (k₀ + m) := by
    have hpow : (2 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ (k₀ + m) = (2 : ℝ)⁻¹ ^ k₀ := by
      rw [pow_add, mul_left_comm, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, mul_one]
    calc (ℓc k₀ k₀).re * (2 : ℝ)⁻¹ ^ k₀
        = (2 : ℝ) ^ m * (ℓc k₀ k₀).re * (2 : ℝ)⁻¹ ^ (k₀ + m) := by rw [← hpow]; ring
      _ ≤ ‖ℓc (k₀ + m) (k₀ + m)‖ * (2 : ℝ)⁻¹ ^ (k₀ + m) :=
          mul_le_mul_of_nonneg_right ((hgrowth m).trans (Complex.re_le_norm _)) (by positivity)
  have hle0 := ge_of_tendsto hlim_zero (Eventually.of_forall hlower)
  nlinarith [pow_pos (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹) k₀]

/-- If `r ≤ 1`, `ℓ` is a regular holomorphic kernel on `Metric.ball (0 : ℂ) r`, and
`(bergmanKernel, ℓ)` is a complete Pick pair on `Metric.ball (0 : ℂ) r`, then
`r ≤ 1 / Real.sqrt 2`. -/
theorem radius_le_inv_sqrt_two_of_isCompletePickPair_bergman_of_regular {r : ℝ} (hr1 : r ≤ 1)
    {ℓ : ℂ → ℂ → ℂ} {ℓc : ℕ → ℕ → ℂ} (hℓ : IsRegularHolomorphicKernelOn r ℓ ℓc)
    (hcp : IsCompletePickPair (fun z w : ball (0 : ℂ) r ↦ bergmanKernel z.1 w.1)
      (fun z w : ball (0 : ℂ) r ↦ ℓ z.1 w.1)) :
    r ≤ 1 / Real.sqrt 2 := by
  by_contra hgt; push Not at hgt
  have hpd := fun N ↦ hℓ.coeff_posDef N
  have hgeom : ∀ m : ℕ, 2 ^ m * (ℓc 0 0).re ≤ (ℓc (0 + m) (0 + m)).re := fun m ↦ by
    rw [zero_add]
    have h1 : 2 ^ m * (ℓc 0 0).re ≤ (iterCoeffSchur ℓc m m m).re := by
      induction m with
      | zero => simp
      | succ m ih =>
        have hstep := two_mul_iterCoeffSchur_le_of_isCompletePickPair_bergman hr1 hℓ hcp
          (n := m + 1) (Nat.succ_pos m)
        simp only [Nat.add_sub_cancel] at hstep; rw [pow_succ']; linarith
    exact h1.trans (re_iterCoeffSchur_diag_le_zero hpd m m)
  have h0_pos : 0 < (ℓc 0 0).re := by simpa using (hℓ.iterCoeffSchur_pivot_pos 0).1
  exact geom_growth_contradiction hgt h0_pos (fun _ hz _ hw ↦ (hℓ.hasSum hz hw).summable) hgeom

/-! ### 3. Unconditional Maximal Disc Theorem for Holomorphic Kernels -/

/-- If `0 < r ≤ 1`, `ℓ : ℂ → ℂ → ℂ` is sesqui-holomorphic on `ball (0 : ℂ) r × ball (0 : ℂ) r` and
not identically zero, and `(bergmanKernel, ℓ)` is a complete Pick pair on `ball (0 : ℂ) r`, then
`r ≤ 1 / Real.sqrt 2`. -/
theorem radius_le_inv_sqrt_two_of_isCompletePickPair_bergman_of_differentiableOn {r : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) {ℓ : ℂ → ℂ → ℂ}
    (hdiff : DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ ℓ p.1 (starRingEnd ℂ p.2))
      (ball (0 : ℂ) r ×ˢ ball (0 : ℂ) r))
    (hℓ_ne : ∃ z ∈ ball (0 : ℂ) r, ∃ w ∈ ball (0 : ℂ) r, ℓ z w ≠ 0)
    (hcp : IsCompletePickPair (fun z w : ball (0 : ℂ) r ↦ bergmanKernel z.1 w.1)
      (fun z w : ball (0 : ℂ) r ↦ ℓ z.1 w.1)) :
    r ≤ 1 / Real.sqrt 2 := by
  by_contra hgt; push Not at hgt
  let r' : ℝ := (1 / Real.sqrt 2 + r) / 2
  have hsqrt_pos : 0 < 1 / Real.sqrt 2 := by positivity
  have hr'_gt : 1 / Real.sqrt 2 < r' := by dsimp [r']; linarith
  have hr'_lt : r' < r := by dsimp [r']; linarith
  have hr'_pos : 0 < r' := hsqrt_pos.trans hr'_gt
  have hr'1 : r' ≤ 1 := hr'_lt.le.trans hr1
  let f : (Fin 2 → ℂ) → ℂ := fun p ↦ ℓ (p 0) (starRingEnd ℂ (p 1))
  have hf_diff : DifferentiableOn ℂ f (ball (0 : Fin 2 → ℂ) r) :=
    hdiff.comp ((differentiable_apply 0).prodMk (differentiable_apply 1)).differentiableOn
      fun p hp ↦ ⟨mem_ball_zero_iff.mpr ((pi_norm_lt_iff hr0).mp (mem_ball_zero_iff.mp hp) 0),
        mem_ball_zero_iff.mpr ((pi_norm_lt_iff hr0).mp (mem_ball_zero_iff.mp hp) 1)⟩
  have hcb_sub : (univ.pi fun _ : Fin 2 ↦ closedBall (0 : ℂ) r') ⊆ ball (0 : Fin 2 → ℂ) r :=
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
      HasSum (fun p : ℕ × ℕ ↦ ℓc p.1 p.2 * z ^ p.1 * starRingEnd ℂ (w ^ p.2)) (ℓ z w) := by
    have hw_vec : ∀ i : Fin 2, ‖(![z, starRingEnd ℂ w] : Fin 2 → ℂ) i‖ < r' :=
      Fin.forall_fin_two.mpr ⟨mem_ball_zero_iff.mp hz,
        by simpa [RCLike.norm_conj] using mem_ball_zero_iff.mp hw⟩
    have hf_eq : f ![z, starRingEnd ℂ w] = ℓ z w := by simp [f]
    have hsum2 := (finTwoArrowEquiv ℕ).symm.hasSum_iff.mpr
      (hf_eq ▸ hC₀ ![z, starRingEnd ℂ w] hw_vec)
    refine hsum2.congr_fun fun ⟨a, b⟩ ↦ ?_
    simp only [Function.comp_apply, finTwoArrowEquiv_symm_apply, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, ℓc, map_pow]; ring
  let ι : ball (0 : ℂ) r' → ball (0 : ℂ) r :=
    fun z ↦ ⟨z.1, mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp z.2).trans hr'_lt)⟩
  have hcp' : IsCompletePickPair (fun z w : ball (0 : ℂ) r' ↦ bergmanKernel z.1 w.1)
      (fun z w : ball (0 : ℂ) r' ↦ ℓ z.1 w.1) := isCompletePickPair_comp hcp ι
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
    have hℓ_zero (z w : ℂ) (hz : z ∈ ball (0 : ℂ) r') (hw : w ∈ ball (0 : ℂ) r') : ℓ z w = 0 := by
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
      (convex_ball (0 : Fin 2 → ℂ) r).isPreconnected hf_diff (mem_ball_self hr0) hev
    obtain ⟨z₀, hz₀, w₀, hw₀, hne₀⟩ := hℓ_ne
    have hp₀ : (![z₀, starRingEnd ℂ w₀] : Fin 2 → ℂ) ∈ ball (0 : Fin 2 → ℂ) r :=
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
        IteratedLimitRight m (fun u : Fin m → ℝ ↦ iterSchurKernel ℓ (finRealToSeq u) m z w)
          (Km m z w)) ∧
      2 ^ m * (ℓc k₀ k₀).re ≤ (L m (k₀ + m) (k₀ + m)).re ∧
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
      have hpiv_pos : 0 < (L m (k₀ + m) (k₀ + m)).re :=
        lt_of_lt_of_le (mul_pos (by positivity) hk₀_pos) hlow_m
      have hpiv_ne : L m (k₀ + m) (k₀ + m) ≠ 0 := fun h0 ↦ by simp [h0] at hpiv_pos
      obtain ⟨hKm_psd, hdiv_psd⟩ := posSemidef_and_div_of_iteratedLimitRight hr'_pos
        (fun _ hz _ hw ↦ bergmanKernel_ne_zero hr'1 hz hw) hcp' hil_m
      obtain ⟨hdoub, hmono⟩ := two_mul_re_le_coeffSchurStep_of_posSemidef_div_bergman hr'_pos
        hvan_m hpiv_pos hKm_psd hdiv_psd hsum_m
      refine ⟨fun i j hij ↦ coeffSchurStep_eq_zero_of_lt hvan_m hpiv_ne (by omega),
        fun z hz w hw ↦
          (hasSum_and_tendsto_schurKernel_of_vanishing_lt hr'_pos hvan_m hpiv_ne hsum_m
            hz hw).1.hasSum,
        fun z hz w hw ↦
          iteratedLimitRight_succ_of_vanishing_lt hr'_pos hvan_m hpiv_ne hsum_m hil_m hz hw,
        ?_, fun n ↦ (hmono n).trans (hdiag_m n)⟩
      change 2 ^ (m + 1) * (ℓc k₀ k₀).re ≤
        (coeffSchurStep (L m) (k₀ + m) (k₀ + (m + 1)) (k₀ + (m + 1))).re
      rw [show k₀ + (m + 1) = k₀ + m + 1 by omega, pow_succ']
      linarith
  exact geom_growth_contradiction hr'_gt hk₀_pos
    (fun z hz w hw ↦ (hℓ_hasSum z hz w hw).summable)
    (fun m ↦ (hind m).2.2.2.1.trans ((hind m).2.2.2.2 (k₀ + m)))

/-- Unconditional maximal disc theorem for the Bergman kernel: if `0 < r ≤ 1`, `ℓ : ℂ → ℂ → ℂ`
defines a holomorphic kernel on `Metric.ball (0 : Fin 1 → ℂ) r` that is not identically zero on
`Metric.ball (0 : ℂ) r`, and `(bergmanKernel, ℓ)` is a complete Pick pair on
`Metric.ball (0 : ℂ) r`, then `r ≤ 1 / Real.sqrt 2`. -/
theorem radius_le_inv_sqrt_two_of_isCompletePickPair_bergman {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    {ℓ : ℂ → ℂ → ℂ}
    (hℓ : Complex.IsHolomorphicKernelOn (ball (0 : Fin 1 → ℂ) r) (fun z w ↦ ℓ (z 0) (w 0)))
    (hℓ_ne : ∃ z ∈ ball (0 : ℂ) r, ∃ w ∈ ball (0 : ℂ) r, ℓ z w ≠ 0)
    (hcp : IsCompletePickPair (fun z w : ball (0 : ℂ) r ↦ bergmanKernel z.1 w.1)
      (fun z w : ball (0 : ℂ) r ↦ ℓ z.1 w.1)) :
    r ≤ 1 / Real.sqrt 2 := by
  let φ : ℂ × ℂ → (Fin 1 → ℂ) × (Fin 1 → ℂ) := fun p ↦ (fun _ ↦ p.1, fun _ ↦ p.2)
  have hφ_diff : Differentiable ℂ φ :=
    (differentiable_pi.mpr fun _ ↦ differentiable_fst).prodMk
      (differentiable_pi.mpr fun _ ↦ differentiable_snd)
  have hmaps : Set.MapsTo φ (ball (0 : ℂ) r ×ˢ ball (0 : ℂ) r)
      (ball (0 : Fin 1 → ℂ) r ×ˢ (star '' ball (0 : Fin 1 → ℂ) r)) := fun p hp ↦
    ⟨mem_ball_zero_iff.mpr <| (pi_norm_lt_iff hr0).mpr fun _ ↦ mem_ball_zero_iff.mp hp.1,
      ⟨fun _ ↦ star p.2, mem_ball_zero_iff.mpr <| (pi_norm_lt_iff hr0).mpr fun _ ↦ by
        simpa [norm_star] using mem_ball_zero_iff.mp hp.2, star_star _⟩⟩
  have hℓ_diff := ((Complex.isHolomorphicKernelOn_def _ _).mp hℓ).2
  have hdiff : DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ ℓ p.1 (starRingEnd ℂ p.2))
      (ball (0 : ℂ) r ×ˢ ball (0 : ℂ) r) :=
    (hℓ_diff.comp hφ_diff.differentiableOn hmaps).congr fun p _ ↦ by simp [φ]
  exact radius_le_inv_sqrt_two_of_isCompletePickPair_bergman_of_differentiableOn hr0 hr1 hdiff
    hℓ_ne hcp

end Papers.arxiv_2405_16319
