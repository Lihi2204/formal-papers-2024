module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bart Jacobs, "Drawing with Distance",
   arXiv:2405.18182, https://arxiv.org/abs/2405.18182, DOI:
   https://doi.org/10.46298/lmcs-21(2:11)2025. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18182.Defs
public import Mathlib.InformationTheory.KullbackLeibler.Basic

import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multinomial and Hypergeometric Drawing Isometries and Kullback–Leibler Scaling

This module formalizes Sections 7 and 8 and Proposition 12.1 of Bart Jacobs, *Drawing with
Distance* (`arXiv:2405.18182`), proving closed-form mass formulas, frequentist-learning moments and
retractions, Kantorovich shortness and isometry theorems for multinomial and hypergeometric draw
channels, and linear draw-size scaling of Kullback–Leibler divergence under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2405_18182.multinomial`: multinomial draw channel `(ω.piFinLp K).map (acc K)`,
  closed-form formula `multinomial_apply`, moments (`flrnMulnomProp_count_expect`,
  `flrnMulnomProp_flrn_expect`, `flrnMulnomProp_bind_flrn`, `flrnMulnomProp_count_mul_ne`,
  `flrnMulnomProp_count_falling`, `flrnMulnomProp_flrn_sq_expect`), shortness
  `lipschitzWith_multinomial`, and isometry `mulnomIsomThm`.
- `Papers.arxiv_2405_18182.projDelete`, `Papers.arxiv_2405_18182.drawDelete`: coordinate
  projection-deletion and multiset draw-deletion channels, intertwining `probProjDrawLem_acc` and
  `probProjDrawLem_acc_kleisli`, retraction `probProjDrawLem_flrn`, `K / (K + 1)`-Lipschitz bound
  `probProjDrawLem_projDelete_lipschitz`, shortness `probProjDrawLem_drawDelete_short`, isometry
  `probProjDrawLem_drawDelete_isometry`, and characterization `isometry_drawDelete_iff`.
- `Papers.arxiv_2405_18182.KantorovichSym.cast`, `Papers.arxiv_2405_18182.drawDeleteIter`,
  `Papers.arxiv_2405_18182.hypergeometric`: iterated draw-deletion and hypergeometric channel for
  `K ≤ L`, Kleisli recursion `hypergeometric_succ_right`, closed-form multivariate binomial formula
  `hypergeometric_apply`, shortness `lipschitzWith_hypergeometric`, isometry `hypgeomIsomThm`, and
  boundary characterization `isometry_hypergeometric_iff`.
- `Papers.arxiv_2405_18182.finiteProbKLDiv`, `Papers.arxiv_2405_18182.klDivMultinomialProp`,
  `Papers.arxiv_2405_18182.klDiv_toMeasure_multinomial`: Kullback–Leibler divergence on
  `OptimalTransport.FiniteProbMeasure`, agreement with `InformationTheory.klDiv` on
  `PMF.toMeasure`, finite-sum evaluation, and
  $D_{\mathrm{KL}}(\mathrm{multinomial}[K](\omega), \mathrm{multinomial}[K](\omega')) =
  K \cdot D_{\mathrm{KL}}(\omega, \omega')$.

## Source correspondence

Source file: `draw-isometries-journal.tex` (`arXiv:2405.18182`):
- `\label{MulnomSec}`, `\eqref{MulnomEqn}` (L3177–3288): `multinomial`, `multinomial_apply`,
  `multinomial_apply_of_supp_subset`, `mem_supp_multinomial_iff`, `supp_multinomial`.
- Proposition 7.2 (`\label{FlrnMulnomProp}`, L3441–3612): `flrnMulnomProp_count_expect`,
  `flrnMulnomProp_flrn_expect`, `flrnMulnomProp_bind_flrn`, `flrnMulnomProp_count_mul_ne`,
  `flrnMulnomProp_count_falling`, `flrnMulnomProp_flrn_sq_expect`.
- Theorem 7.3 (`\label{MulnomIsomThm}`, L3616–3679): `lipschitzWith_multinomial`, `mulnomIsomThm`,
  `dist_multinomial`.
- `\label{HypgeomSec}`, Lemma 8.1 (`\label{ProbProjDrawLem}`, L3689–3839): `projDelete`,
  `drawDelete`, `drawDelete_apply`, `drawDelete_cons_apply`, `expect_drawDelete_flrn`,
  `probProjDrawLem_acc`, `probProjDrawLem_acc_kleisli`, `probProjDrawLem_flrn`,
  `probProjDrawLem_projDelete_lipschitz`, `probProjDrawLem_projDelete_short`,
  `probProjDrawLem_drawDelete_short`, `probProjDrawLem_drawDelete_isometry`.
- `\eqref{HypgeomEqn}` & Theorem 8.2 (`\label{HypgeomIsomThm}`, L3857–3889): `KantorovichSym.cast`,
  `drawDeleteIter`, `hypergeometric`, `hypergeometric_refl`, `hypergeometric_succ_right`,
  `hypergeometric_apply`, `lipschitzWith_hypergeometric`, `bind_flrn_hypergeometric`,
  `hypgeomIsomThm`, `dist_hypergeometric`.
- Proposition 12.1 (`\label{KLdivMultinomialProp}`, L5166–5225): `finiteProbKLDiv`,
  `finiteProbKLDiv_eq_klDiv`, `finiteProbKLDiv_eq_ite`, `sum_multinomial_mul_log_div`,
  `klDivMultinomialProp`, `klDiv_toMeasure_multinomial`.

## Formalization Notes

In Section 8 (`draw-isometries-journal.tex`, Lemma 8.1(4)
`\label{ProbProjDrawLemDraw}` at L3728–3729 and Theorem 8.2 `\label{HypgeomIsomThm}` at
L3873–3879), the statements quantify over arbitrary $K \in \mathbb{N}$ (and $L \ge K$) without
explicitly excluding $K = 0$, whereas their proofs apply $\mathrm{flrn} : \mathcal{M}[K](X) \to
\mathcal{D}(X)$, which requires $K > 0$. Shortness ($1$-Lipschitz continuity) holds for all
$0 \le K \le L$, while at $K = 0$ (and $L \ge 1$) the codomain $\mathcal{M}[0](X)$ is a singleton,
so `drawDelete` and `hypergeometric` fail to be isometric on any metric space $X$ with at least two
points (`not_isometry_drawDelete_zero_nat`, `not_isometry_hypergeometric_zero_one_nat`). On a
metric space $X$, `drawDelete` is an isometry iff $0 < K \lor \mathrm{Subsingleton}\,X$
(`isometry_drawDelete_iff`), and `hypergeometric` is an isometry iff
$0 < K \lor L = 0 \lor \mathrm{Subsingleton}\,X$ (`isometry_hypergeometric_iff`).
-/

namespace Papers.arxiv_2405_18182

public section

open OptimalTransport
open scoped BigOperators NNReal ENNReal

/-! ### Section 7: Multinomial drawing channel, moments, and isometry -/

/-- Multinomial drawing channel $\mathrm{multinomial}[K](\omega) = \mathcal{D}(\mathrm{acc})
(\omega^{\otimes K})$ drawing $K$ independent samples with replacement from $\omega$. -/
noncomputable def multinomial (K : ℕ) {X : Type*} (ω : FiniteProbMeasure X) :
    FiniteProbMeasure (KantorovichSym K X) :=
  (ω.piFinLp K).map (acc K)

lemma multinomial_def (K : ℕ) {X : Type*} (ω : FiniteProbMeasure X) :
    multinomial K ω = (ω.piFinLp K).map (acc K) := by rfl

private lemma piFinLp_apply_of_acc_eq {K : ℕ} {X : Type*} (ω : FiniteProbMeasure X)
    {φ : KantorovichSym K X} {u : PiLp 1 (fun _ : Fin K ↦ X)} (hu : acc K u = φ) :
    (ω.piFinLp K).toFun u = ∏ x ∈ φ.supp, ω.toFun x ^ φ.count x := by
  classical
  subst hu
  rw [FiniteProbMeasure.piFinLp_apply, supp_acc,
    ← Finset.prod_fiberwise_of_maps_to (g := fun i : Fin K ↦ u i)
      (fun i _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i)) (fun i ↦ ω.toFun (u i))]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  rw [count_acc, ← Finset.prod_const]
  exact Finset.prod_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.1 hi).2]

/-- Pointwise multinomial mass formula in terms of `coefm` and support powers. -/
theorem multinomial_apply (K : ℕ) {X : Type*} (ω : FiniteProbMeasure X) (φ : KantorovichSym K X) :
    (multinomial K ω).toFun φ = (φ.coefm : ℝ) * ∏ x ∈ φ.supp, ω.toFun x ^ φ.count x := by
  classical
  rw [multinomial_def, FiniteProbMeasure.map_apply, Finset.sum_subset
    (fun u hu ↦ (supp_arr φ u).2 (Finset.mem_filter.1 hu).2)
    (fun u hu hnot ↦ ((ω.piFinLp K).notMem_support_iff u).1 fun hmem ↦
      hnot (Finset.mem_filter.2 ⟨hmem, (supp_arr φ u).1 hu⟩)),
    Finset.sum_congr rfl fun u hu ↦ piFinLp_apply_of_acc_eq ω ((supp_arr φ u).1 hu),
    Finset.sum_const, card_supp_arr, nsmul_eq_mul]

/-- Multinomial mass formula with product over any finite superset
$s \supseteq \mathrm{supp}(\varphi)$. -/
theorem multinomial_apply_of_supp_subset (K : ℕ) {X : Type*} (ω : FiniteProbMeasure X)
    (φ : KantorovichSym K X) {s : Finset X} (hs : φ.supp ⊆ s) :
    (multinomial K ω).toFun φ = (φ.coefm : ℝ) * ∏ x ∈ s, ω.toFun x ^ φ.count x := by
  rw [multinomial_apply]; congr 1
  exact Finset.prod_subset hs fun x _ hx ↦ by rw [(φ.notMem_supp_iff x).1 hx, pow_zero]

/-- Support characterization: $\varphi \in \mathrm{supp}(\mathrm{multinomial}[K](\omega))$ iff
$\mathrm{supp}(\varphi) \subseteq \mathrm{supp}(\omega)$. -/
theorem mem_supp_multinomial_iff {K : ℕ} {X : Type*} (ω : FiniteProbMeasure X)
    (φ : KantorovichSym K X) :
    φ ∈ (multinomial K ω).support ↔ φ.supp ⊆ ω.support := by
  rw [FiniteProbMeasure.mem_support_iff, multinomial_apply, mul_ne_zero_iff,
    and_iff_right (Nat.cast_ne_zero.2 φ.coefm_pos.ne'), Finset.prod_ne_zero_iff]
  exact ⟨fun h x hx ↦ (ω.mem_support_iff x).2 fun h0 ↦
      h x hx (by rw [h0, zero_pow ((φ.mem_supp_iff x).1 hx).ne']),
    fun h x hx ↦ pow_ne_zero _ ((ω.mem_support_iff x).1 (h hx))⟩

/-- Over a decidable type, `(multinomial K ω).support = KantorovichSym.finsetSym K ω.support`. -/
@[simp] theorem supp_multinomial (K : ℕ) {X : Type*} [DecidableEq X] (ω : FiniteProbMeasure X) :
    (multinomial K ω).support = KantorovichSym.finsetSym K ω.support := by
  ext φ; rw [mem_supp_multinomial_iff, KantorovichSym.mem_finsetSym_iff]

private lemma expect_finset_sum {ι α : Type*} (μ : FiniteProbMeasure α) (s : Finset ι)
    (f : ι → α → ℝ) :
    μ.integral (fun a ↦ ∑ i ∈ s, f i a) = ∑ i ∈ s, μ.integral (f i) := by
  simp_rw [FiniteProbMeasure.integral_eq_sum_support, Finset.mul_sum]
  rw [Finset.sum_comm]

private lemma expect_prod_piFinLp {K : ℕ} {X : Type*} (ω : FiniteProbMeasure X)
    (G : Fin K → X → ℝ) :
    (ω.piFinLp K).integral (fun u ↦ ∏ k : Fin K, G k (u k)) = ∏ k : Fin K, ω.integral (G k) := by
  have hsub : (FiniteProbMeasure.piFin (fun _ : Fin K ↦ ω)).support ⊆
      Fintype.piFinset (fun _ : Fin K ↦ ω.support) := fun f hf ↦ by
    have hp : ∏ k : Fin K, ω.toFun (f k) ≠ 0 := by
      simpa [FiniteProbMeasure.piFin_apply] using (FiniteProbMeasure.mem_support_iff _ f).1 hf
    exact Fintype.mem_piFinset.2 fun k ↦
      (ω.mem_support_iff (f k)).2 (Finset.prod_ne_zero_iff.1 hp k (Finset.mem_univ k))
  rw [FiniteProbMeasure.piFinLp_def, FiniteProbMeasure.integral_map,
    FiniteProbMeasure.integral_eq_sum_of_support_subset _ hsub]
  simp only [Function.comp_apply, FiniteProbMeasure.piFin_apply,
    FiniteProbMeasure.integral_eq_sum_support, ← Finset.prod_mul_distrib]
  exact (Finset.prod_univ_sum (t := fun _ : Fin K ↦ ω.support)
    (f := fun k x ↦ ω.toFun x * G k x)).symm

private lemma expect_eval_piFinLp {K : ℕ} {X : Type*} (ω : FiniteProbMeasure X) (i : Fin K)
    (g : X → ℝ) :
    (ω.piFinLp K).integral (fun u ↦ g (u i)) = ω.integral g := by
  have h := expect_prod_piFinLp ω (fun k x ↦ if k = i then g x else 1)
  have hlhs : (fun u : PiLp 1 (fun _ : Fin K ↦ X) ↦
      ∏ k : Fin K, (if k = i then g (u k) else 1)) = fun u ↦ g (u i) := by ext u; simp
  have hrhs : (∏ k : Fin K, ω.integral (fun x ↦ if k = i then g x else 1)) = ω.integral g := by
    rw [Finset.prod_eq_single i (fun k _ hki ↦ by simp [hki])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp
  rw [hlhs, hrhs] at h; exact h

private lemma expect_mul_eval_piFinLp_of_ne {K : ℕ} {X : Type*} (ω : FiniteProbMeasure X)
    {i j : Fin K} (hij : i ≠ j) (g₁ g₂ : X → ℝ) :
    (ω.piFinLp K).integral (fun u ↦ g₁ (u i) * g₂ (u j)) = ω.integral g₁ * ω.integral g₂ := by
  have h := expect_prod_piFinLp ω (fun k x ↦ if k = i then g₁ x else if k = j then g₂ x else 1)
  have hpair : ∀ F : Fin K → ℝ, (∀ k, k ≠ i → k ≠ j → F k = 1) → ∏ k : Fin K, F k = F i * F j :=
    fun F hF ↦ by
      rw [← Finset.mul_prod_erase Finset.univ F (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) F
          (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩),
        Finset.prod_eq_one fun k hk ↦ hF k (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
          (Finset.mem_erase.1 hk).1, mul_one]
  have hlhs : (fun u : PiLp 1 (fun _ : Fin K ↦ X) ↦
      ∏ k : Fin K, (if k = i then g₁ (u k) else if k = j then g₂ (u k) else 1)) =
      fun u ↦ g₁ (u i) * g₂ (u j) := by
    ext u; rw [hpair _ fun k hki hkj ↦ by simp [hki, hkj]]; simp [hij.symm]
  have hrhs : (∏ k : Fin K,
      ω.integral (fun x ↦ if k = i then g₁ x else if k = j then g₂ x else 1)) =
      ω.integral g₁ * ω.integral g₂ := by
    rw [hpair _ fun k hki hkj ↦ by simp [hki, hkj]]; simp [hij.symm]
  rw [hlhs, hrhs] at h; exact h

private lemma expect_offDiag_piFinLp {K : ℕ} {X : Type*} (ω : FiniteProbMeasure X)
    (g₁ g₂ : X → ℝ) :
    (ω.piFinLp K).integral (fun u ↦ ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, g₁ (u i) * g₂ (u j)) =
      (K : ℝ) * ((K : ℝ) - 1) * ω.integral g₁ * ω.integral g₂ := by
  rcases eq_or_ne K 0 with rfl | hK
  · simp
  · simp_rw [expect_finset_sum]
    have hinner : ∀ i : Fin K, (∑ j ∈ Finset.univ.erase i,
        (ω.piFinLp K).integral fun u ↦ g₁ (u i) * g₂ (u j)) =
        ((K : ℝ) - 1) * (ω.integral g₁ * ω.integral g₂) := fun i ↦ by
      rw [Finset.sum_congr rfl fun j hj ↦
          expect_mul_eval_piFinLp_of_ne ω (Finset.ne_of_mem_erase hj).symm g₁ g₂,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (Nat.pos_of_ne_zero hK), Nat.cast_one]
    simp_rw [hinner]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma expect_indicator_eq {X : Type*} [DecidableEq X] (ω : FiniteProbMeasure X) (y : X) :
    ω.integral (fun x ↦ if x = y then (1 : ℝ) else 0) = ω.toFun y := by
  rw [FiniteProbMeasure.integral_eq_sum_support]
  by_cases hy : y ∈ ω.support
  · rw [Finset.sum_eq_single y (fun x _ hxy ↦ by simp [hxy]) (fun h ↦ absurd hy h)]; simp
  · rw [Finset.sum_eq_zero fun x hx ↦ by simp [show x ≠ y from fun h ↦ hy (h ▸ hx)],
      (ω.notMem_support_iff y).1 hy]

private lemma cast_count_acc_eq_sum {K : ℕ} {X : Type*} [DecidableEq X]
    (u : PiLp 1 (fun _ : Fin K ↦ X)) (y : X) :
    ((acc K u).count y : ℝ) = ∑ i : Fin K, if u i = y then (1 : ℝ) else 0 := by
  rw [count_acc, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp

/-- Expected multiplicity of $y$ under `multinomial K ω` equals $K \cdot \omega(y)$. -/
theorem flrnMulnomProp_count_expect (K : ℕ) {X : Type*} (ω : FiniteProbMeasure X) (y : X) :
    (multinomial K ω).integral (fun φ ↦ (φ.count y : ℝ)) = (K : ℝ) * ω.toFun y := by
  classical
  rw [multinomial_def, FiniteProbMeasure.integral_map]; dsimp only [Function.comp_def]
  simp_rw [cast_count_acc_eq_sum, expect_finset_sum]
  have h1 : ∀ i : Fin K,
      (ω.piFinLp K).integral (fun u ↦ if u i = y then (1 : ℝ) else 0) = ω.toFun y :=
    fun i ↦ (expect_eval_piFinLp ω i _).trans (expect_indicator_eq ω y)
  simp_rw [h1]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- For $K > 0$, the expected frequentist frequency
$\mathbb{E}_{\mathrm{multinomial}[K](\omega)}[\mathrm{flrn}(-)(y)]$ equals $\omega(y)$. -/
theorem flrnMulnomProp_flrn_expect (K : ℕ) [NeZero K] {X : Type*} (ω : FiniteProbMeasure X)
    (y : X) :
    (multinomial K ω).integral (fun φ ↦ (flrn φ).toFun y) = ω.toFun y := by
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne K)
  have hfun : (fun φ : KantorovichSym K X ↦ (flrn φ).toFun y) =
      fun φ ↦ (K : ℝ)⁻¹ * (φ.count y : ℝ) := by
    ext φ; rw [flrn_apply, div_eq_inv_mul]
  rw [hfun, FiniteProbMeasure.integral_smul, flrnMulnomProp_count_expect, inv_mul_cancel_left₀ hK]

/-- For $K > 0$, pushing `multinomial K ω` through `flrn` recovers $\omega$. -/
@[simp] theorem flrnMulnomProp_bind_flrn {K : ℕ} [NeZero K] {X : Type*} (ω : FiniteProbMeasure X) :
    (multinomial K ω).bind flrn = ω := by
  ext y
  rw [FiniteProbMeasure.bind_apply, ← FiniteProbMeasure.integral_eq_sum_support,
    flrnMulnomProp_flrn_expect]

/-- For $y \ne z$, the joint multiplicity moment under `multinomial K ω` equals $K (K - 1) \omega(y)
\omega(z)$. -/
theorem flrnMulnomProp_count_mul_ne (K : ℕ) {X : Type*} (ω : FiniteProbMeasure X) {y z : X}
    (hyz : y ≠ z) :
    (multinomial K ω).integral (fun φ ↦ (φ.count y : ℝ) * (φ.count z : ℝ)) =
      (K : ℝ) * ((K : ℝ) - 1) * ω.toFun y * ω.toFun z := by
  classical
  rw [multinomial_def, FiniteProbMeasure.integral_map]; dsimp only [Function.comp_def]
  have hexp : ∀ u : PiLp 1 (fun _ : Fin K ↦ X),
      ((acc K u).count y : ℝ) * ((acc K u).count z : ℝ) = ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i,
        (if u i = y then (1 : ℝ) else 0) * (if u j = z then (1 : ℝ) else 0) := fun u ↦ by
    rw [cast_count_acc_eq_sum, cast_count_acc_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    by_cases hui : u i = y
    · rw [ite_eq_left hui, ite_eq_right (fun h ↦ hyz (hui.symm.trans h)), mul_zero, zero_add]
    · rw [ite_eq_right hui, zero_mul, zero_add]
  simp_rw [hexp]
  rw [expect_offDiag_piFinLp ω (fun x ↦ if x = y then (1 : ℝ) else 0)
    (fun x ↦ if x = z then (1 : ℝ) else 0), expect_indicator_eq, expect_indicator_eq]

/-- The second falling-factorial multiplicity moment under `multinomial K ω` equals $K (K - 1)
\omega(y)^2$. -/
theorem flrnMulnomProp_count_falling (K : ℕ) {X : Type*} (ω : FiniteProbMeasure X) (y : X) :
    (multinomial K ω).integral (fun φ ↦ (φ.count y : ℝ) * ((φ.count y : ℝ) - 1)) =
      (K : ℝ) * ((K : ℝ) - 1) * (ω.toFun y) ^ 2 := by
  classical
  rw [multinomial_def, FiniteProbMeasure.integral_map]; dsimp only [Function.comp_def]
  have hexp : ∀ u : PiLp 1 (fun _ : Fin K ↦ X),
      ((acc K u).count y : ℝ) * (((acc K u).count y : ℝ) - 1) =
        ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i,
          (if u i = y then (1 : ℝ) else 0) * (if u j = y then (1 : ℝ) else 0) := fun u ↦ by
    rw [cast_count_acc_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    by_cases hui : u i = y
    · rw [ite_eq_left hui, one_mul, add_sub_cancel_left]
      exact Finset.sum_congr rfl fun _ _ ↦ (one_mul _).symm
    · rw [ite_eq_right hui, zero_mul]; exact (Finset.sum_eq_zero fun _ _ ↦ zero_mul _).symm
  simp_rw [hexp]
  rw [expect_offDiag_piFinLp ω (fun x ↦ if x = y then (1 : ℝ) else 0)
    (fun x ↦ if x = y then (1 : ℝ) else 0), expect_indicator_eq]; ring

/-- For $K > 0$, the second moment of `(flrn φ).toFun y` under `multinomial K ω` equals
$((K - 1)\omega(y)^2 + \omega(y)) / K$. -/
theorem flrnMulnomProp_flrn_sq_expect (K : ℕ) [NeZero K] {X : Type*} (ω : FiniteProbMeasure X)
    (y : X) :
    (multinomial K ω).integral (fun φ ↦ ((flrn φ).toFun y) ^ 2) =
      (((K : ℝ) - 1) * (ω.toFun y) ^ 2 + ω.toFun y) / (K : ℝ) := by
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne K)
  have hfun : (fun φ : KantorovichSym K X ↦ ((flrn φ).toFun y) ^ 2) = fun φ ↦
      ((K : ℝ) ^ 2)⁻¹ * ((φ.count y : ℝ) * ((φ.count y : ℝ) - 1) + (φ.count y : ℝ)) := by
    ext φ; rw [flrn_apply]; field_simp; ring
  rw [hfun, FiniteProbMeasure.integral_smul, FiniteProbMeasure.integral_add,
    flrnMulnomProp_count_falling, flrnMulnomProp_count_expect]; field_simp

/-- `multinomial K` is $1$-Lipschitz (short) for every $K \in \mathbb{N}$. -/
theorem lipschitzWith_multinomial (K : ℕ) (X : Type*) [MetricSpace X] :
    LipschitzWith 1 (multinomial K (X := X)) := by
  rcases eq_or_ne K 0 with rfl | hK
  · exact ((FiniteProbMeasure.lipschitzWith_map (lipschitzWith_one_acc 0 X)).comp
      (FiniteProbMeasure.lipschitzWith_piFinLp 0)).weaken (by simp)
  · have : NeZero K := ⟨hK⟩
    have hcomp := (FiniteProbMeasure.lipschitzWith_map (lipschitzWith_acc K X)).comp
      (FiniteProbMeasure.lipschitzWith_piFinLp K)
    rwa [one_div_mul_cancel (Nat.cast_ne_zero.2 hK)] at hcomp

/-- For $K > 0$, the multinomial channel `multinomial K` is an isometry. -/
theorem mulnomIsomThm (K : ℕ) [NeZero K] (X : Type*) [MetricSpace X] :
    Isometry (multinomial K (X := X)) :=
  Isometry.of_dist_eq fun ω ω' ↦ le_antisymm
    (by simpa using (lipschitzWith_multinomial K X).dist_le_mul ω ω')
    (dist_le_of_bind_flrn_eq_self (flrnMulnomProp_bind_flrn ω) (flrnMulnomProp_bind_flrn ω'))

/-- Exact Kantorovich distance preservation for `multinomial K` ($K > 0$). -/
theorem dist_multinomial (K : ℕ) [NeZero K] {X : Type*} [MetricSpace X]
    (ω ω' : FiniteProbMeasure X) :
    dist (multinomial K ω) (multinomial K ω') = dist ω ω' :=
  (mulnomIsomThm K X).dist_eq ω ω'

/-! ### Section 8: Projection-deletion, draw-deletion, and hypergeometric isometry -/

/-- Probabilistic coordinate projection-deletion channel $\mathrm{projDelete} : X^{K+1} \to
\mathcal{D}(X^K)$ deleting a uniformly chosen coordinate $i \in \mathrm{Fin}\,(K + 1)$. -/
noncomputable def projDelete {K : ℕ} {X : Type*}
    (u : PiLp 1 (fun _ : Fin (K + 1) ↦ X)) : FiniteProbMeasure (PiLp 1 (fun _ : Fin K ↦ X)) :=
  (FiniteProbMeasure.uniformOfFinset (Finset.univ : Finset (Fin (K + 1))) Finset.univ_nonempty).map
    (fun i ↦ WithLp.toLp 1 (Fin.removeNth i (fun j ↦ u j)))

lemma projDelete_def {K : ℕ} {X : Type*} (u : PiLp 1 (fun _ : Fin (K + 1) ↦ X)) :
    projDelete u =
      (FiniteProbMeasure.uniformOfFinset (Finset.univ : Finset (Fin (K + 1)))
        Finset.univ_nonempty).map
        (fun i ↦ WithLp.toLp 1 (Fin.removeNth i (fun j ↦ u j))) := by rfl

/-- Probabilistic multiset draw-deletion channel $\mathrm{drawDelete}(\psi) =
\sum_{x \in \mathrm{supp}(\psi)} \frac{\psi(x)}{K + 1} |\psi - 1|x\rangle\rangle$. -/
noncomputable def drawDelete {K : ℕ} {X : Type*}
    (ψ : KantorovichSym (K + 1) X) : FiniteProbMeasure (KantorovichSym K X) :=
  FiniteProbMeasure.finsetConvexComb ψ.supp.attach
    (fun x ↦ (ψ.count x.1 : ℝ) / ((K + 1 : ℕ) : ℝ))
    (fun x ↦ FiniteProbMeasure.dirac (ψ.erase x.1 x.2))
    (fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (by rw [← Finset.sum_div, Finset.sum_attach ψ.supp (fun x ↦ (ψ.count x : ℝ)), ← Nat.cast_sum,
          ψ.sum_count_supp, div_self (Nat.cast_ne_zero.2 (Nat.succ_ne_zero K))])

/-- Pointwise evaluation of `drawDelete ψ` at $\varphi : \mathrm{KantorovichSym}\,K\,X$. -/
theorem drawDelete_apply {K : ℕ} {X : Type*} [DecidableEq X] (ψ : KantorovichSym (K + 1) X)
    (φ : KantorovichSym K X) :
    (drawDelete ψ).toFun φ = ∑ x ∈ ψ.supp.attach with ψ.erase x.1 x.2 = φ,
      (ψ.count x.1 : ℝ) / ((K + 1 : ℕ) : ℝ) := by
  rw [drawDelete, FiniteProbMeasure.finsetConvexComb_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [FiniteProbMeasure.dirac_apply]; split_ifs <;> ring

private lemma cons_inj_left {K : ℕ} {X : Type*} {a b : X} {φ : KantorovichSym K X}
    (h : KantorovichSym.cons a φ = KantorovichSym.cons b φ) : a = b := by
  classical
  have hc := congrArg (fun ψ ↦ ψ.count a) h
  simp only [KantorovichSym.count_cons, ↓reduceIte] at hc
  by_contra hab; simp [hab] at hc

/-- Evaluating `drawDelete (cons x φ)` at $\varphi$ picks out the unique deleted element $x$. -/
theorem drawDelete_cons_apply {K : ℕ} {X : Type*} (x : X) (φ : KantorovichSym K X) :
    (drawDelete (KantorovichSym.cons x φ)).toFun φ =
      ((KantorovichSym.cons x φ).count x : ℝ) / ((K + 1 : ℕ) : ℝ) := by
  classical
  let ψ := KantorovichSym.cons x φ
  let x₀ : {y // y ∈ ψ.supp} := ⟨x, KantorovichSym.mem_supp_cons_self x φ⟩
  rw [drawDelete_apply, Finset.sum_filter,
    Finset.sum_eq_single x₀ (fun y _ hyx₀ ↦ ?_) (fun hnot ↦ absurd (Finset.mem_attach _ x₀) hnot)]
  · exact ite_eq_left (KantorovichSym.erase_cons x φ)
  · refine ite_eq_right fun hy ↦ hyx₀ (Subtype.ext (cons_inj_left (φ := φ) ?_))
    calc KantorovichSym.cons y.1 φ = KantorovichSym.cons y.1 (ψ.erase y.1 y.2) := by rw [hy]
      _ = ψ := KantorovichSym.cons_erase ψ y.1 y.2

/-- Expectation under `drawDelete ψ` sums weighted values over single-element erasures. -/
theorem expect_drawDelete {K : ℕ} {X : Type*} (ψ : KantorovichSym (K + 1) X)
    (f : KantorovichSym K X → ℝ) :
    (drawDelete ψ).integral f =
      ∑ x ∈ ψ.supp.attach, ((ψ.count x.1 : ℝ) / ((K + 1 : ℕ) : ℝ)) * f (ψ.erase x.1 x.2) := by
  rw [drawDelete, FiniteProbMeasure.integral_finsetConvexComb]
  simp only [FiniteProbMeasure.integral_dirac]

/-- Frequentist-weight form of `expect_drawDelete`: weights equal `(flrn ψ).toFun x.1`. -/
theorem expect_drawDelete_flrn {K : ℕ} {X : Type*} (ψ : KantorovichSym (K + 1) X)
    (f : KantorovichSym K X → ℝ) :
    (drawDelete ψ).integral f =
      ∑ x ∈ ψ.supp.attach, (flrn ψ).toFun x.1 * f (ψ.erase x.1 x.2) := by
  rw [expect_drawDelete]; exact Finset.sum_congr rfl fun x _ ↦ by rw [flrn_apply]

private lemma acc_removeNth_eq_erase {K : ℕ} {X : Type*}
    (u : PiLp 1 (fun _ : Fin (K + 1) ↦ X)) (i : Fin (K + 1)) (hi : u i ∈ (acc (K + 1) u).supp) :
    acc K (WithLp.toLp 1 (Fin.removeNth i (fun j ↦ u j))) = (acc (K + 1) u).erase (u i) hi := by
  classical
  apply KantorovichSym.ext_count; intro y
  rw [KantorovichSym.count_erase, count_acc, count_acc, Finset.card_filter, Finset.card_filter,
    Fin.sum_univ_succAbove (fun j ↦ if u j = y then 1 else 0) i]
  change (∑ k : Fin K, if u (i.succAbove k) = y then 1 else 0) = _
  by_cases hy : y = u i
  · subst hy; simp
  · simp [hy, Ne.symm hy]

/-- Accumulating after `projDelete` equals `drawDelete` after accumulation. -/
theorem probProjDrawLem_acc {K : ℕ} {X : Type*} (u : PiLp 1 (fun _ : Fin (K + 1) ↦ X)) :
    (projDelete u).map (acc K) = drawDelete (acc (K + 1) u) := by
  classical
  ext φ
  rw [projDelete_def, FiniteProbMeasure.map_comp, FiniteProbMeasure.map_apply,
    FiniteProbMeasure.support_uniformOfFinset, drawDelete_apply]
  let g : Fin (K + 1) → {x // x ∈ (acc (K + 1) u).supp} := fun i ↦
    ⟨u i, by rw [supp_acc]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  have hterm : ∀ i : Fin (K + 1), (acc K ∘ fun i ↦ WithLp.toLp 1 (Fin.removeNth i (fun j ↦ u j))) i
      = (acc (K + 1) u).erase (g i).1 (g i).2 := fun i ↦ acc_removeNth_eq_erase u i (g i).2
  simp_rw [hterm, FiniteProbMeasure.uniformOfFinset_apply_of_mem Finset.univ_nonempty
    (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := (acc (K + 1) u).supp.attach)
      (g := g) (fun i _ ↦ Finset.mem_attach _ (g i))]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : (acc (K + 1) u).erase x.1 x.2 = φ
  · have hcongr : (∑ i ∈ Finset.univ.filter (fun i ↦ g i = x),
        if (acc (K + 1) u).erase (g i).1 (g i).2 = φ then (((K + 1 : ℕ) : ℝ))⁻¹ else 0) =
        ∑ _i ∈ Finset.univ.filter (fun i ↦ u i = x.1), (((K + 1 : ℕ) : ℝ))⁻¹ :=
      Finset.sum_congr (by ext i; simp [g, Subtype.ext_iff]) fun i hi ↦ by
        rw [show g i = x from Subtype.ext (Finset.mem_filter.1 hi).2, ite_eq_left hx]
    rw [ite_eq_left hx, hcongr, Finset.sum_const, count_acc, nsmul_eq_mul, div_eq_mul_inv]
  · rw [ite_eq_right hx]
    exact Finset.sum_eq_zero fun i hi ↦ by rw [(Finset.mem_filter.1 hi).2, ite_eq_right hx]

/-- Kleisli-composition commutation between `projDelete` and `drawDelete` along `acc`. -/
theorem probProjDrawLem_acc_kleisli (K : ℕ) (X : Type*) :
    FiniteProbMeasure.kleisliComp (projDelete (K := K) (X := X))
      (FiniteProbMeasure.detChannel (acc K)) =
      FiniteProbMeasure.kleisliComp (FiniteProbMeasure.detChannel (acc (K + 1))) drawDelete := by
  ext1 u
  rw [FiniteProbMeasure.kleisliComp_apply, FiniteProbMeasure.kleisliComp_apply,
    FiniteProbMeasure.detChannel_apply, FiniteProbMeasure.dirac_bind, ← probProjDrawLem_acc,
    FiniteProbMeasure.bind_eq_flatten_map, FiniteProbMeasure.detChannel_def,
    show (fun x ↦ FiniteProbMeasure.dirac (acc K x)) = FiniteProbMeasure.dirac ∘ acc K from rfl,
    ← FiniteProbMeasure.map_comp, FiniteProbMeasure.flatten_map_dirac]

/-- Factorization of `drawDelete` as `arr` followed by `projDelete` and `acc K`. -/
theorem drawDelete_eq_map_acc_bind_projDelete_arr {K : ℕ} {X : Type*}
    (ψ : KantorovichSym (K + 1) X) : drawDelete ψ = ((arr ψ).bind projDelete).map (acc K) := by
  rw [FiniteProbMeasure.map_bind]; simp_rw [probProjDrawLem_acc]
  rw [← Function.comp_def drawDelete (acc (K + 1)), ← FiniteProbMeasure.bind_map, map_acc_arr,
    FiniteProbMeasure.dirac_bind]

/-- For $K > 0$, pushing `drawDelete ψ` through `flrn` recovers `flrn ψ`. -/
@[simp] theorem probProjDrawLem_flrn {K : ℕ} [NeZero K] {X : Type*}
    (ψ : KantorovichSym (K + 1) X) : (drawDelete ψ).bind flrn = flrn ψ := by
  classical
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne K)
  have hK1 : ((K + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero K)
  ext y
  rw [FiniteProbMeasure.bind_apply, ← FiniteProbMeasure.integral_eq_sum_support, expect_drawDelete,
    flrn_apply]
  have hterm : ∀ x : {x // x ∈ ψ.supp},
      ((ψ.count x.1 : ℝ) / ((K + 1 : ℕ) : ℝ)) * (flrn (ψ.erase x.1 x.2)).toFun y =
        ((ψ.count x.1 : ℝ) * (ψ.count y : ℝ) -
          if y = x.1 then (ψ.count x.1 : ℝ) else 0) / (((K + 1 : ℕ) : ℝ) * (K : ℝ)) := fun x ↦ by
    rw [flrn_apply, KantorovichSym.count_erase, div_mul_div_comm]; congr 1
    by_cases hyx : y = x.1
    · rw [hyx, ite_eq_left rfl, ite_eq_left rfl, Nat.cast_sub ((ψ.mem_supp_iff x.1).1 x.2),
        Nat.cast_one]; ring
    · simp [hyx]
  simp_rw [hterm, ← Finset.sum_div]
  rw [Finset.sum_attach ψ.supp (fun x ↦
    ((ψ.count x : ℝ) * (ψ.count y : ℝ) - if y = x then (ψ.count x : ℝ) else 0)),
    Finset.sum_sub_distrib, ← Finset.sum_mul, ← Nat.cast_sum, ψ.sum_count_supp]
  have hite : (∑ x ∈ ψ.supp, if y = x then (ψ.count x : ℝ) else 0) = (ψ.count y : ℝ) := by
    by_cases hy : y ∈ ψ.supp
    · rw [Finset.sum_eq_single y (fun x _ hxy ↦ by simp [hxy.symm]) (fun h ↦ absurd hy h)]; simp
    · rw [Finset.sum_eq_zero fun x hx ↦ by simp [show y ≠ x from fun h ↦ hy (h ▸ hx)],
        (ψ.notMem_supp_iff y).1 hy]; simp
  rw [hite]; push_cast; field_simp; ring

/-- Probabilistic projection-delete `projDelete` is $\frac{K}{K + 1}$-Lipschitz. -/
theorem probProjDrawLem_projDelete_lipschitz (K : ℕ) (X : Type*) [MetricSpace X] :
    LipschitzWith ((K : ℝ≥0) / ((K + 1 : ℕ) : ℝ≥0)) (projDelete (K := K) (X := X)) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  let U := FiniteProbMeasure.uniformOfFinset (Finset.univ : Finset (Fin (K + 1)))
    Finset.univ_nonempty
  let f : PiLp 1 (fun _ : Fin (K + 1) ↦ X) → Fin (K + 1) → PiLp 1 (fun _ : Fin K ↦ X) :=
    fun w i ↦ WithLp.toLp 1 (Fin.removeNth i (fun j ↦ w j))
  have hπ : U.map (fun i ↦ (f u i, f v i)) ∈ (projDelete u).couplings (projDelete v) :=
    FiniteProbMeasure.mem_couplings_iff.2
      ⟨by rw [FiniteProbMeasure.map_comp]; rfl, by rw [FiniteProbMeasure.map_comp]; rfl⟩
  have hu : dist u v = ∑ j : Fin (K + 1), dist (u j) (v j) := by
    rw [PiLp.dist_eq_sum (by simp)]; simp
  have hrem : ∀ i : Fin (K + 1), dist (f u i) (f v i) = dist u v - dist (u i) (v i) := fun i ↦ by
    have hf : dist (f u i) (f v i) = ∑ k : Fin K, dist (u (i.succAbove k)) (v (i.succAbove k)) := by
      rw [PiLp.dist_eq_sum (by simp)]; simp [f, Fin.removeNth]
    rw [hu, hf, Fin.sum_univ_succAbove (fun j ↦ dist (u j) (v j)) i]; ring
  calc dist (projDelete u) (projDelete v)
      ≤ (U.map (fun i ↦ (f u i, f v i))).integral (fun p ↦ dist p.1 p.2) :=
        FiniteProbMeasure.dist_le_of_mem_couplings hπ
    _ = (∑ i : Fin (K + 1), (dist u v - dist (u i) (v i))) / ((K + 1 : ℕ) : ℝ) := by
        rw [FiniteProbMeasure.integral_map, FiniteProbMeasure.integral_uniformOfFinset,
          Finset.card_univ, Fintype.card_fin]
        dsimp only [Function.comp_def]; simp_rw [hrem]
    _ = (((K : ℝ≥0) / ((K + 1 : ℕ) : ℝ≥0) : ℝ≥0) : ℝ) * dist u v := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← hu]
        push_cast; field_simp; ring

/-- Probabilistic projection-delete `projDelete` is $1$-Lipschitz (short). -/
theorem probProjDrawLem_projDelete_short (K : ℕ) (X : Type*) [MetricSpace X] :
    LipschitzWith 1 (projDelete (K := K) (X := X)) :=
  (probProjDrawLem_projDelete_lipschitz K X).weaken
    (div_le_one_of_le₀ (by exact_mod_cast Nat.le_succ K) NNReal.zero_le_coe)

private lemma finiteProbMeasure_subsingleton {α : Type*} [Subsingleton α] :
    Subsingleton (FiniteProbMeasure α) :=
  ⟨fun μ ν ↦ by
    obtain ⟨a₀⟩ := μ.nonempty
    have hall : ∀ η : FiniteProbMeasure α, ∀ a : α, η.toFun a = 1 := fun η a ↦ by
      obtain rfl := Subsingleton.elim a₀ a
      simpa using η.sum_eq_one_of_support_subset fun b _ ↦
        Finset.mem_singleton.2 (Subsingleton.elim b a₀)
    ext a; rw [hall μ a, hall ν a]⟩

/-- Probabilistic draw-delete `drawDelete` is $1$-Lipschitz (short) for all $K \in \mathbb{N}$. -/
theorem probProjDrawLem_drawDelete_short (K : ℕ) (X : Type*) [MetricSpace X] :
    LipschitzWith 1 (drawDelete (K := K) (X := X)) := by
  refine LipschitzWith.mk_one fun ψ ψ' ↦ ?_
  rcases eq_or_ne K 0 with rfl | hK
  · have := finiteProbMeasure_subsingleton (α := KantorovichSym 0 X)
    rw [Subsingleton.elim (drawDelete ψ) (drawDelete ψ'), dist_self]; exact dist_nonneg
  · have : NeZero K := ⟨hK⟩
    have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 (Nat.pos_of_ne_zero hK)
    have hK1 : ((K + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero K)
    rw [drawDelete_eq_map_acc_bind_projDelete_arr ψ, drawDelete_eq_map_acc_bind_projDelete_arr ψ']
    calc dist (((arr ψ).bind projDelete).map (acc K)) (((arr ψ').bind projDelete).map (acc K))
        ≤ ((1 / (K : ℝ≥0) : ℝ≥0) : ℝ) * dist ((arr ψ).bind projDelete) ((arr ψ').bind projDelete) :=
          (FiniteProbMeasure.lipschitzWith_map (lipschitzWith_acc K X)).dist_le_mul _ _
      _ ≤ ((1 / (K : ℝ≥0) : ℝ≥0) : ℝ) *
            ((((K : ℝ≥0) / ((K + 1 : ℕ) : ℝ≥0) : ℝ≥0) : ℝ) * dist (arr ψ) (arr ψ')) :=
          mul_le_mul_of_nonneg_left ((FiniteProbMeasure.lipschitzWith_bind
            (probProjDrawLem_projDelete_lipschitz K X)).dist_le_mul _ _) (by positivity)
      _ = dist ψ ψ' := by rw [dist_arr]; push_cast; field_simp

/-- For $K > 0$, probabilistic draw-delete `drawDelete` is an isometry. -/
theorem probProjDrawLem_drawDelete_isometry (K : ℕ) [NeZero K] (X : Type*) [MetricSpace X] :
    Isometry (drawDelete (K := K) (X := X)) :=
  Isometry.of_dist_eq fun ψ ψ' ↦ le_antisymm
    (by simpa using (probProjDrawLem_drawDelete_short K X).dist_le_mul ψ ψ')
    (dist_le_of_bind_flrn_eq_flrn (probProjDrawLem_flrn ψ) (probProjDrawLem_flrn ψ'))

/-- Exact Kantorovich distance preservation for `drawDelete` ($K > 0$). -/
theorem dist_drawDelete {K : ℕ} [NeZero K] {X : Type*} [MetricSpace X]
    (ψ ψ' : KantorovichSym (K + 1) X) : dist (drawDelete ψ) (drawDelete ψ') = dist ψ ψ' :=
  (probProjDrawLem_drawDelete_isometry K X).dist_eq ψ ψ'

/-- On a metric space $X$, `drawDelete` is an isometry if and only if $0 < K$ or $X$ is a
subsingleton. -/
theorem isometry_drawDelete_iff {K : ℕ} {X : Type*} [MetricSpace X] :
    Isometry (drawDelete (K := K) (X := X)) ↔ 0 < K ∨ Subsingleton X := by
  refine ⟨fun hisom ↦ ?_, ?_⟩
  · by_cases hK : 0 < K
    · exact Or.inl hK
    · obtain rfl : K = 0 := Nat.eq_zero_of_not_pos hK
      refine Or.inr ⟨fun x y ↦ ?_⟩
      have := finiteProbMeasure_subsingleton (α := KantorovichSym 0 X)
      have hflrn := congrArg flrn (hisom.injective
        (Subsingleton.elim (drawDelete (KantorovichSym.replicate 1 x))
          (drawDelete (KantorovichSym.replicate 1 y))))
      rw [flrn_replicate, flrn_replicate] at hflrn
      exact FiniteProbMeasure.dirac_injective hflrn
  · rintro (hK | hsub)
    · have : NeZero K := ⟨hK.ne'⟩; exact probProjDrawLem_drawDelete_isometry K X
    · exact Isometry.of_dist_eq fun ψ ψ' ↦ by rw [Subsingleton.elim ψ ψ', dist_self, dist_self]

/-- Genuine metric-space counterexample at $K = 0$ on $X = \mathbb{N}$. -/
theorem not_isometry_drawDelete_zero_nat : ¬ Isometry (drawDelete (K := 0) (X := ℕ)) := by
  rw [isometry_drawDelete_iff]
  rintro (h0 | hsub)
  · exact Nat.lt_irrefl 0 h0
  · exact zero_ne_one (hsub.elim 0 1)

namespace KantorovichSym

/-- Size-index transport of `KantorovichSym K X` along $K = L$. -/
def cast {K L : ℕ} (h : K = L) {X : Type*} (φ : KantorovichSym K X) : KantorovichSym L X := h ▸ φ

@[simp] theorem cast_rfl {K : ℕ} {X : Type*} (φ : KantorovichSym K X) : φ.cast rfl = φ := by rfl

@[simp] theorem cast_cast {K L M : ℕ} (h₁ : K = L) (h₂ : L = M) {X : Type*}
    (φ : KantorovichSym K X) : (φ.cast h₁).cast h₂ = φ.cast (h₁.trans h₂) := by subst h₁ h₂; rfl

@[simp] theorem count_cast {K L : ℕ} (h : K = L) {X : Type*} (φ : KantorovichSym K X) (x : X) :
    (φ.cast h).count x = φ.count x := by subst h; rfl

@[simp] theorem supp_cast {K L : ℕ} (h : K = L) {X : Type*} (φ : KantorovichSym K X) :
    (φ.cast h).supp = φ.supp := by subst h; rfl

/-- `KantorovichSym.cast` is an isometry. -/
theorem isometry_cast {K L : ℕ} (h : K = L) {X : Type*} [PseudoMetricSpace X] :
    Isometry (KantorovichSym.cast h (X := X)) := by subst h; exact isometry_id

end KantorovichSym

/-- Frequentist learning `flrn` is invariant under `KantorovichSym.cast`. -/
@[simp] theorem flrn_cast {K L : ℕ} [NeZero K] [NeZero L] (h : K = L) {X : Type*}
    (φ : KantorovichSym K X) : flrn (φ.cast h) = flrn φ := by subst h; rfl

/-- $n$-fold Kleisli iteration of `drawDelete` from size $K + n$ down to size $K$. -/
noncomputable def drawDeleteIter : ∀ (n K : ℕ) {X : Type*},
    KantorovichSym (K + n) X → FiniteProbMeasure (KantorovichSym K X)
  | 0, _, _, υ => FiniteProbMeasure.dirac υ
  | n + 1, K, _, υ => (drawDelete υ).bind (drawDeleteIter n K)

@[simp] theorem drawDeleteIter_zero (K : ℕ) {X : Type*} (υ : KantorovichSym K X) :
    drawDeleteIter 0 K υ = FiniteProbMeasure.dirac υ := by rfl

@[simp] theorem drawDeleteIter_succ (n K : ℕ) {X : Type*} (υ : KantorovichSym (K + n + 1) X) :
    drawDeleteIter (n + 1) K υ = (drawDelete υ).bind (drawDeleteIter n K) := by rfl

/-- Hypergeometric drawing channel $\mathrm{hypergeometric}[K] : \mathcal{M}[L](X) \to
\mathcal{D}(\mathcal{M}[K](X))$ for $K \le L$. -/
noncomputable def hypergeometric {K L : ℕ} (hKL : K ≤ L) {X : Type*}
    (υ : KantorovichSym L X) : FiniteProbMeasure (KantorovichSym K X) :=
  drawDeleteIter (L - K) K (υ.cast (Nat.add_sub_of_le hKL).symm)

lemma hypergeometric_def {K L : ℕ} (hKL : K ≤ L) {X : Type*} (υ : KantorovichSym L X) :
    hypergeometric hKL υ = drawDeleteIter (L - K) K (υ.cast (Nat.add_sub_of_le hKL).symm) := by rfl

private lemma drawDeleteIter_cast {n₁ n₂ K L : ℕ} (hn : n₁ = n₂)
    (h₁ : L = K + n₁) (h₂ : L = K + n₂) {X : Type*} (υ : KantorovichSym L X) :
    drawDeleteIter n₁ K (υ.cast h₁) = drawDeleteIter n₂ K (υ.cast h₂) := by subst hn; rfl

private lemma drawDelete_cast {L M : ℕ} (h : L = M) {X : Type*} (υ : KantorovichSym (L + 1) X) :
    drawDelete (υ.cast (congrArg Nat.succ h)) = (drawDelete υ).map (KantorovichSym.cast h) := by
  subst h
  rw [KantorovichSym.cast_rfl, show KantorovichSym.cast (rfl : L = L) (X := X) = id from
    funext KantorovichSym.cast_rfl, FiniteProbMeasure.map_id]

/-- At $L = K$, `hypergeometric` is the Dirac channel `FiniteProbMeasure.dirac`. -/
@[simp] theorem hypergeometric_refl {K : ℕ} {X : Type*} (υ : KantorovichSym K X) :
    hypergeometric (Nat.le_refl K) υ = FiniteProbMeasure.dirac υ := by
  rw [hypergeometric_def, drawDeleteIter_cast (Nat.sub_self K) _ rfl, KantorovichSym.cast_rfl,
    drawDeleteIter_zero]

/-- One-step Kleisli recursion `(drawDelete υ).bind (hypergeometric hKL) =
hypergeometric (Nat.le_succ_of_le hKL) υ`. -/
theorem hypergeometric_succ_right {K L : ℕ} (hKL : K ≤ L) {X : Type*}
    (υ : KantorovichSym (L + 1) X) :
    (drawDelete υ).bind (hypergeometric hKL) = hypergeometric (Nat.le_succ_of_le hKL) υ := by
  rw [hypergeometric_def, drawDeleteIter_cast (Nat.succ_sub hKL) _
      (congrArg Nat.succ (Nat.add_sub_of_le hKL).symm),
    drawDeleteIter_succ, drawDelete_cast, FiniteProbMeasure.bind_map]; rfl

private lemma nat_mul_pred_choose {a b : ℕ} (ha : 1 ≤ a) :
    a * (a - 1).choose b = (a - b) * a.choose b := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ha
  simpa [Nat.add_sub_cancel, mul_comm] using Nat.choose_mul_succ_eq m b

private lemma drawDeleteIter_apply :
    ∀ (n K : ℕ) {X : Type*} (υ : KantorovichSym (K + n) X) (φ : KantorovichSym K X)
      [Decidable (∀ x, φ.count x ≤ υ.count x)],
      (drawDeleteIter n K υ).toFun φ = if (∀ x, φ.count x ≤ υ.count x) then
          ((∏ x ∈ υ.supp, (υ.count x).choose (φ.count x) : ℕ) : ℝ) / ((K + n).choose K : ℝ)
        else 0
  | 0, K, _, υ, φ, _ => by
    classical
    rw [drawDeleteIter_zero, FiniteProbMeasure.dirac_apply,
      show (K + 0).choose K = 1 from Nat.choose_self K, Nat.cast_one, div_one]
    have hiff : (∀ x, φ.count x ≤ υ.count x) ↔ υ = φ := by
      refine ⟨fun h ↦ (KantorovichSym.ext_count fun x ↦ ?_).symm, fun h x ↦ by rw [h]⟩
      have hsub : φ.supp ⊆ υ.supp := fun z hz ↦
        (υ.mem_supp_iff z).2 (lt_of_lt_of_le ((φ.mem_supp_iff z).1 hz) (h z))
      have hsum := (φ.sum_count_of_supp_subset hsub).trans υ.sum_count_supp.symm
      by_cases hx : x ∈ υ.supp
      · exact (Finset.sum_eq_sum_iff_of_le fun z _ ↦ h z).1 hsum x hx
      · have h0 := (υ.notMem_supp_iff x).1 hx; have := h x; omega
    by_cases heq : υ = φ
    · subst heq; rw [ite_eq_left rfl, ite_eq_left (fun _ ↦ le_rfl)]; simp [Nat.choose_self]
    · rw [ite_eq_right heq, ite_eq_right (mt hiff.1 heq)]
  | n + 1, K, _, υ, φ, _ => by
    classical
    rw [drawDeleteIter_succ, FiniteProbMeasure.bind_apply,
      ← FiniteProbMeasure.integral_eq_sum_support, expect_drawDelete]
    by_cases hφυ : ∀ x, φ.count x ≤ υ.count x
    · rw [ite_eq_left hφυ]
      let P : ℕ := ∏ z ∈ υ.supp, (υ.count z).choose (φ.count z)
      have hterm : ∀ x : {x // x ∈ υ.supp},
          ((υ.count x.1 : ℝ) / ((K + n + 1 : ℕ) : ℝ)) *
            (drawDeleteIter n K (υ.erase x.1 x.2)).toFun φ =
            (((υ.count x.1 - φ.count x.1 : ℕ) * P : ℕ) : ℝ) /
              (((K + n + 1 : ℕ) : ℝ) * ((K + n).choose K : ℝ)) := fun x ↦ by
        rw [drawDeleteIter_apply n K (υ.erase x.1 x.2) φ]
        let ψ := υ.erase x.1 x.2
        have hx1 : 1 ≤ υ.count x.1 := (υ.mem_supp_iff x.1).1 x.2
        by_cases hlt : φ.count x.1 < υ.count x.1
        · have hψ : ∀ z, φ.count z ≤ ψ.count z := fun z ↦ by
            rw [KantorovichSym.count_erase]
            by_cases hzx : z = x.1
            · subst hzx; simp; omega
            · simp [hzx, hφυ z]
          have hsupp : ψ.supp ⊆ υ.supp := fun z hz ↦ by
            have hzpos := (ψ.mem_supp_iff z).1 hz; rw [KantorovichSym.count_erase] at hzpos
            exact (υ.mem_supp_iff z).2 (by omega)
          have hprod_ext : ∏ z ∈ ψ.supp, (ψ.count z).choose (φ.count z) =
              ∏ z ∈ υ.supp, (ψ.count z).choose (φ.count z) :=
            Finset.prod_subset hsupp fun z _ hz ↦ by
              have h0 := (ψ.notMem_supp_iff z).1 hz
              have hφ0 : φ.count z = 0 := Nat.eq_zero_of_le_zero (h0 ▸ hψ z)
              rw [h0, hφ0]; rfl
          have herase : ∏ z ∈ υ.supp.erase x.1, (ψ.count z).choose (φ.count z) =
              ∏ z ∈ υ.supp.erase x.1, (υ.count z).choose (φ.count z) :=
            Finset.prod_congr rfl fun z hz ↦ by
              simp [ψ, KantorovichSym.count_erase, Finset.ne_of_mem_erase hz]
          have hprod_eq : υ.count x.1 * ∏ z ∈ υ.supp, (ψ.count z).choose (φ.count z) =
              (υ.count x.1 - φ.count x.1) * P := by
            rw [← Finset.mul_prod_erase υ.supp _ x.2, ← mul_assoc, herase,
              show ψ.count x.1 = υ.count x.1 - 1 by simp [ψ], nat_mul_pred_choose hx1, mul_assoc,
              Finset.mul_prod_erase υ.supp (fun z ↦ (υ.count z).choose (φ.count z)) x.2]
          rw [ite_eq_left hψ, hprod_ext, div_mul_div_comm, ← Nat.cast_mul, hprod_eq]
        · have hnot : ¬ ∀ z, φ.count z ≤ ψ.count z := fun h ↦ by
            have hx := h x.1; simp [ψ] at hx; omega
          rw [ite_eq_right hnot, mul_zero, show υ.count x.1 - φ.count x.1 = 0 by
            have := hφυ x.1; omega, zero_mul, Nat.cast_zero, zero_div]
      simp_rw [hterm, ← Finset.sum_div]
      rw [Finset.sum_attach υ.supp (fun x ↦ (((υ.count x - φ.count x) * P : ℕ) : ℝ)),
        ← Nat.cast_sum, ← Finset.sum_mul]
      have hsub_supp : φ.supp ⊆ υ.supp := fun z hz ↦
        (υ.mem_supp_iff z).2 (lt_of_lt_of_le ((φ.mem_supp_iff z).1 hz) (hφυ z))
      have hsum_diff : ∑ x ∈ υ.supp, (υ.count x - φ.count x) = n + 1 := by
        have hadd : ∑ x ∈ υ.supp, (υ.count x - φ.count x) + ∑ x ∈ υ.supp, φ.count x =
            ∑ x ∈ υ.supp, υ.count x := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun x _ ↦ Nat.sub_add_cancel (hφυ x)
        rw [φ.sum_count_of_supp_subset hsub_supp, υ.sum_count_supp] at hadd; omega
      have hden : (K + n + 1) * (K + n).choose K = (n + 1) * (K + n + 1).choose K := by
        rw [show n + 1 = K + n + 1 - K by omega]; exact nat_mul_pred_choose (by omega)
      rw [hsum_diff, ← Nat.cast_mul (K + n + 1), hden, Nat.cast_mul, Nat.cast_mul,
        mul_div_mul_left _ _ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero n))]; rfl
    · rw [ite_eq_right hφυ]; refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hnot : ¬ ∀ z, φ.count z ≤ (υ.erase x.1 x.2).count z := fun h ↦
        hφυ fun z ↦ (h z).trans (by rw [KantorovichSym.count_erase]; omega)
      rw [drawDeleteIter_apply n K (υ.erase x.1 x.2) φ, ite_eq_right hnot, mul_zero]

/-- Closed-form multivariate hypergeometric probability formula. -/
theorem hypergeometric_apply {K L : ℕ} (hKL : K ≤ L) {X : Type*}
    (υ : KantorovichSym L X) (φ : KantorovichSym K X) [Decidable (∀ x, φ.count x ≤ υ.count x)] :
    (hypergeometric hKL υ).toFun φ = if (∀ x, φ.count x ≤ υ.count x) then
        ((∏ x ∈ υ.supp, (υ.count x).choose (φ.count x) : ℕ) : ℝ) / (L.choose K : ℝ)
      else 0 := by
  classical
  rw [hypergeometric_def, drawDeleteIter_apply, KantorovichSym.supp_cast]
  by_cases h : ∀ x, φ.count x ≤ υ.count x
  · have h' : ∀ x, φ.count x ≤ (υ.cast (Nat.add_sub_of_le hKL).symm).count x := by simpa using h
    rw [ite_eq_left h', ite_eq_left h]; simp_rw [KantorovichSym.count_cast]
    rw [Nat.add_sub_of_le hKL]
  · have h' : ¬ ∀ x, φ.count x ≤ (υ.cast (Nat.add_sub_of_le hKL).symm).count x := by simpa using h
    rw [ite_eq_right h', ite_eq_right h]

/-- Multivariate hypergeometric probability when $\varphi \le \upsilon$ pointwise. -/
theorem hypergeometric_apply_of_le {K L : ℕ} (hKL : K ≤ L) {X : Type*}
    {υ : KantorovichSym L X} {φ : KantorovichSym K X} (h : ∀ x, φ.count x ≤ υ.count x) :
    (hypergeometric hKL υ).toFun φ =
      ((∏ x ∈ υ.supp, (υ.count x).choose (φ.count x) : ℕ) : ℝ) / (L.choose K : ℝ) := by
  classical rw [hypergeometric_apply, ite_eq_left h]

/-- Hypergeometric probability vanishes when $\varphi \not\le \upsilon$. -/
theorem hypergeometric_apply_of_not_le {K L : ℕ} (hKL : K ≤ L) {X : Type*}
    {υ : KantorovichSym L X} {φ : KantorovichSym K X} (h : ¬ ∀ x, φ.count x ≤ υ.count x) :
    (hypergeometric hKL υ).toFun φ = 0 := by
  classical rw [hypergeometric_apply, ite_eq_right h]

/-- Hypergeometric formula with binomial product over any finite superset $s \supseteq
\mathrm{supp}(\upsilon)$. -/
theorem hypergeometric_apply_of_supp_subset {K L : ℕ} (hKL : K ≤ L) {X : Type*}
    (υ : KantorovichSym L X) (φ : KantorovichSym K X) {s : Finset X} (hs : υ.supp ⊆ s)
    [Decidable (∀ x, φ.count x ≤ υ.count x)] :
    (hypergeometric hKL υ).toFun φ = if (∀ x, φ.count x ≤ υ.count x) then
        ((∏ x ∈ s, (υ.count x).choose (φ.count x) : ℕ) : ℝ) / (L.choose K : ℝ)
      else 0 := by
  rw [hypergeometric_apply]; split_ifs with h
  · congr 2; exact Finset.prod_subset hs fun x _ hx ↦ by
      have h0 := (υ.notMem_supp_iff x).1 hx
      have hφ0 : φ.count x = 0 := Nat.eq_zero_of_le_zero (h0 ▸ h x)
      rw [h0, hφ0]; rfl
  · rfl

private lemma lipschitzWith_drawDeleteIter (n K : ℕ) (X : Type*) [MetricSpace X] :
    LipschitzWith 1 (drawDeleteIter n K (X := X)) := by
  induction n with
  | zero =>
    rw [show drawDeleteIter 0 K (X := X) = FiniteProbMeasure.dirac from
      funext (drawDeleteIter_zero K)]
    exact FiniteProbMeasure.isometry_dirac.lipschitzWith
  | succ n ih =>
    rw [show drawDeleteIter (n + 1) K (X := X) =
      (fun μ ↦ μ.bind (drawDeleteIter n K)) ∘ drawDelete from funext (drawDeleteIter_succ n K)]
    simpa using (FiniteProbMeasure.lipschitzWith_bind ih).comp
      (probProjDrawLem_drawDelete_short (K + n) X)

/-- `hypergeometric hKL` is $1$-Lipschitz (short) for all $0 \le K \le L$. -/
theorem lipschitzWith_hypergeometric {K L : ℕ} (hKL : K ≤ L) (X : Type*) [MetricSpace X] :
    LipschitzWith 1 (hypergeometric hKL (X := X)) := by
  rw [show hypergeometric hKL (X := X) =
    drawDeleteIter (L - K) K ∘ KantorovichSym.cast (Nat.add_sub_of_le hKL).symm from
    funext (hypergeometric_def hKL)]
  simpa using (lipschitzWith_drawDeleteIter (L - K) K X).comp
    (KantorovichSym.isometry_cast (Nat.add_sub_of_le hKL).symm).lipschitzWith

private lemma bind_flrn_drawDeleteIter :
    ∀ (n K : ℕ) [NeZero K] [NeZero (K + n)] {X : Type*} (υ : KantorovichSym (K + n) X),
      (drawDeleteIter n K υ).bind flrn = flrn υ
  | 0, _, _, _, _, _ => by simp
  | n + 1, K, _, _, _, υ => by
    have : NeZero (K + n) := ⟨by have := NeZero.pos K; omega⟩
    rw [drawDeleteIter_succ, FiniteProbMeasure.bind_assoc]; simp_rw [bind_flrn_drawDeleteIter n K]
    exact probProjDrawLem_flrn υ

/-- Frequentist retraction `(hypergeometric hKL υ).bind flrn = flrn υ` for $0 < K \le L$. -/
@[simp] theorem bind_flrn_hypergeometric {K L : ℕ} [NeZero K] [NeZero L] (hKL : K ≤ L) {X : Type*}
    (υ : KantorovichSym L X) : (hypergeometric hKL υ).bind flrn = flrn υ := by
  have : NeZero (K + (L - K)) := ⟨by have := NeZero.pos K; omega⟩
  rw [hypergeometric_def, bind_flrn_drawDeleteIter, flrn_cast]

/-- For $0 < K \le L$, `hypergeometric hKL` is an isometry. -/
theorem hypgeomIsomThm {K L : ℕ} [NeZero K] (hKL : K ≤ L) (X : Type*) [MetricSpace X] :
    Isometry (hypergeometric hKL (X := X)) := by
  have : NeZero L := ⟨by have := NeZero.pos K; omega⟩
  exact Isometry.of_dist_eq fun υ υ' ↦ le_antisymm
    (by simpa using (lipschitzWith_hypergeometric hKL X).dist_le_mul υ υ')
    (dist_le_of_bind_flrn_eq_flrn
      (bind_flrn_hypergeometric hKL υ) (bind_flrn_hypergeometric hKL υ'))

/-- Exact Kantorovich distance preservation for `hypergeometric hKL` ($0 < K \le L$). -/
theorem dist_hypergeometric {K L : ℕ} [NeZero K] (hKL : K ≤ L) {X : Type*} [MetricSpace X]
    (υ υ' : KantorovichSym L X) : dist (hypergeometric hKL υ) (hypergeometric hKL υ') = dist υ υ' :=
  (hypgeomIsomThm hKL X).dist_eq υ υ'

/-- On a metric space $X$ with $K \le L$, `hypergeometric hKL` is an isometry if and only if $0 <
K$, $L = 0$, or $X$ is a subsingleton. -/
theorem isometry_hypergeometric_iff {K L : ℕ} (hKL : K ≤ L) {X : Type*} [MetricSpace X] :
    Isometry (hypergeometric hKL (X := X)) ↔ 0 < K ∨ L = 0 ∨ Subsingleton X := by
  refine ⟨fun hisom ↦ ?_, ?_⟩
  · by_cases hK : 0 < K
    · exact Or.inl hK
    · obtain rfl : K = 0 := Nat.eq_zero_of_not_pos hK
      by_cases hL : L = 0
      · exact Or.inr (Or.inl hL)
      · have : NeZero L := ⟨hL⟩
        refine Or.inr (Or.inr ⟨fun x y ↦ ?_⟩)
        have := finiteProbMeasure_subsingleton (α := KantorovichSym 0 X)
        have hflrn := congrArg flrn (hisom.injective
          (Subsingleton.elim (hypergeometric hKL (KantorovichSym.replicate L x))
            (hypergeometric hKL (KantorovichSym.replicate L y))))
        rw [flrn_replicate, flrn_replicate] at hflrn
        exact FiniteProbMeasure.dirac_injective hflrn
  · rintro (hK | rfl | hsub)
    · have : NeZero K := ⟨hK.ne'⟩; exact hypgeomIsomThm hKL X
    · obtain rfl : K = 0 := Nat.eq_zero_of_le_zero hKL
      exact Isometry.of_dist_eq fun υ υ' ↦ by rw [Subsingleton.elim υ υ', dist_self, dist_self]
    · exact Isometry.of_dist_eq fun υ υ' ↦ by rw [Subsingleton.elim υ υ', dist_self, dist_self]

/-- Genuine metric-space counterexample at $K = 0, L = 1$ on $X = \mathbb{N}$. -/
theorem not_isometry_hypergeometric_zero_one_nat :
    ¬ Isometry (hypergeometric (Nat.zero_le 1) (X := ℕ)) := by
  rw [isometry_hypergeometric_iff]
  rintro (h0 | h1 | hsub)
  · exact Nat.lt_irrefl 0 h0
  · exact Nat.one_ne_zero h1
  · exact zero_ne_one (hsub.elim 0 1)

/-! ### Section 12: Kullback–Leibler divergence of multinomial distributions -/

/-- Kullback–Leibler divergence $D_{\mathrm{KL}}(\omega, \omega') \in [0, \infty]$ on
`FiniteProbMeasure X`, defined via `InformationTheory.klDiv` on the discrete measurable space
`⊤`. -/
noncomputable def finiteProbKLDiv {X : Type*} (ω ω' : FiniteProbMeasure X) : ℝ≥0∞ :=
  @InformationTheory.klDiv X ⊤ (@PMF.toMeasure X ⊤ ω.toPMF) (@PMF.toMeasure X ⊤ ω'.toPMF)

lemma finiteProbKLDiv_def {X : Type*} (ω ω' : FiniteProbMeasure X) :
    finiteProbKLDiv ω ω' =
      @InformationTheory.klDiv X ⊤ (@PMF.toMeasure X ⊤ ω.toPMF) (@PMF.toMeasure X ⊤ ω'.toPMF) := by
  rfl

private lemma lintegral_toMeasure_toPMF {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (ω : FiniteProbMeasure X) (f : X → ℝ≥0∞) :
    ∫⁻ x, f x ∂ω.toPMF.toMeasure = ∑ x ∈ ω.support, ENNReal.ofReal (ω.toFun x) * f x := by
  have hsupp : ω.toPMF.support = (ω.support : Set X) := by
    ext x
    rw [PMF.mem_support_iff, FiniteProbMeasure.toPMF_apply, Finset.mem_coe, ω.mem_support_iff]
    exact ⟨fun h h0 ↦ h (by simp [h0]),
      fun h ↦ (ENNReal.ofReal_pos.2 (ω.pos_of_mem_support ((ω.mem_support_iff x).2 h))).ne'⟩
  rw [← ω.toPMF.restrict_toMeasure_support, hsupp, MeasureTheory.lintegral_finset]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [ω.toPMF.toMeasure_apply_singleton x (measurableSet_singleton x),
      FiniteProbMeasure.toPMF_apply, mul_comm]

private lemma absolutelyContinuous_toMeasure_iff {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (ω ω' : FiniteProbMeasure X) :
    ω.toPMF.toMeasure.AbsolutelyContinuous ω'.toPMF.toMeasure ↔ ω.support ⊆ ω'.support := by
  refine ⟨fun hac x hx ↦ ?_, fun hsub s hs ↦ ?_⟩
  · by_contra hx'
    have hμ0 : ω.toPMF.toMeasure {x} = 0 := hac (by
      rw [ω'.toPMF.toMeasure_apply_singleton x (measurableSet_singleton x),
        FiniteProbMeasure.toPMF_apply, (ω'.notMem_support_iff x).1 hx', ENNReal.ofReal_zero])
    rw [ω.toPMF.toMeasure_apply_singleton x (measurableSet_singleton x),
      FiniteProbMeasure.toPMF_apply, ENNReal.ofReal_eq_zero] at hμ0
    linarith [ω.pos_of_mem_support hx]
  · have hdisj : s ⊆ (↑ω.support : Set X)ᶜ := fun x hxs hxω ↦ by
      have hle : ω'.toPMF.toMeasure {x} ≤ ω'.toPMF.toMeasure s :=
        MeasureTheory.measure_mono (Set.singleton_subset_iff.2 hxs)
      rw [hs, nonpos_iff_eq_zero, ω'.toPMF.toMeasure_apply_singleton x (measurableSet_singleton x),
        FiniteProbMeasure.toPMF_apply, ENNReal.ofReal_eq_zero] at hle
      linarith [ω'.pos_of_mem_support (hsub hxω)]
    refine MeasureTheory.measure_mono_null hdisj ?_
    rw [ω.toPMF.toMeasure_apply ω.support.measurableSet.compl, tsum_eq_zero_iff]; intro x
    by_cases hx : x ∈ (↑ω.support : Set X)ᶜ
    · rw [Set.indicator_of_mem hx, FiniteProbMeasure.toPMF_apply, (ω.notMem_support_iff x).1 hx,
        ENNReal.ofReal_zero]
    · simp [hx]

private lemma sum_mul_log_div_eq_sum_klFun {X : Type*} {ω ω' : FiniteProbMeasure X}
    (hsub : ω.support ⊆ ω'.support) :
    ∑ x ∈ ω.support, ω.toFun x * Real.log (ω.toFun x / ω'.toFun x) =
      ∑ x ∈ ω'.support, ω'.toFun x * InformationTheory.klFun (ω.toFun x / ω'.toFun x) := by
  have h1 := Finset.sum_subset hsub (f := fun x ↦ ω.toFun x * Real.log (ω.toFun x / ω'.toFun x))
    fun x _ hx ↦ by rw [(ω.notMem_support_iff x).1 hx, zero_mul]
  have h2 : ∑ x ∈ ω'.support, ω'.toFun x * InformationTheory.klFun (ω.toFun x / ω'.toFun x) =
      ∑ x ∈ ω'.support, (ω.toFun x * Real.log (ω.toFun x / ω'.toFun x) + ω'.toFun x - ω.toFun x) :=
    Finset.sum_congr rfl fun x hx ↦ by
      have hx' : ω'.toFun x ≠ 0 := (ω'.mem_support_iff x).1 hx
      rw [InformationTheory.klFun_apply]; field_simp
  rw [h2, Finset.sum_sub_distrib, Finset.sum_add_distrib, ω'.sum_support_eq_one,
    ω.sum_eq_one_of_support_subset hsub, h1]; ring

/-- Gibbs' inequality on finite supports. -/
theorem sum_mul_log_div_nonneg {X : Type*} {ω ω' : FiniteProbMeasure X}
    (hsub : ω.support ⊆ ω'.support) :
    0 ≤ ∑ x ∈ ω.support, ω.toFun x * Real.log (ω.toFun x / ω'.toFun x) := by
  rw [sum_mul_log_div_eq_sum_klFun hsub]
  exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (ω'.nonneg x)
    (InformationTheory.klFun_nonneg (div_nonneg (ω.nonneg x) (ω'.nonneg x)))

private lemma klDiv_toMeasure_toPMF_eq_ite {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (ω ω' : FiniteProbMeasure X)
    [Decidable (ω.support ⊆ ω'.support)] :
    InformationTheory.klDiv ω.toPMF.toMeasure ω'.toPMF.toMeasure =
      if ω.support ⊆ ω'.support then
        ENNReal.ofReal (∑ x ∈ ω.support, ω.toFun x * Real.log (ω.toFun x / ω'.toFun x))
      else ⊤ := by
  classical
  let μ := ω.toPMF.toMeasure; let ν := ω'.toPMF.toMeasure
  rw [InformationTheory.klDiv_eq_lintegral_klFun]
  by_cases hsub : ω.support ⊆ ω'.support
  · have hac : μ.AbsolutelyContinuous ν := (absolutelyContinuous_toMeasure_iff ω ω').2 hsub
    rw [ite_eq_left hac, ite_eq_left hsub, lintegral_toMeasure_toPMF]
    have hrn : ∀ x ∈ ω'.support, (μ.rnDeriv ν x).toReal = ω.toFun x / ω'.toFun x := fun x hx ↦ by
      have hwd : ν.withDensity (μ.rnDeriv ν) {x} = μ {x} := by
        rw [MeasureTheory.Measure.withDensity_rnDeriv_eq μ ν hac]
      rw [MeasureTheory.withDensity_apply _ (measurableSet_singleton x),
        MeasureTheory.lintegral_singleton,
        ω'.toPMF.toMeasure_apply_singleton x (measurableSet_singleton x),
        ω.toPMF.toMeasure_apply_singleton x (measurableSet_singleton x),
        FiniteProbMeasure.toPMF_apply, FiniteProbMeasure.toPMF_apply] at hwd
      have hx_pos : 0 < ω'.toFun x := ω'.pos_of_mem_support hx
      have hreal := congrArg ENNReal.toReal hwd
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (ω'.nonneg x),
        ENNReal.toReal_ofReal (ω.nonneg x)] at hreal
      exact (eq_div_iff hx_pos.ne').2 hreal
    rw [show (∑ x ∈ ω'.support, ENNReal.ofReal (ω'.toFun x) *
          ENNReal.ofReal (InformationTheory.klFun (μ.rnDeriv ν x).toReal)) =
        ENNReal.ofReal (∑ x ∈ ω'.support,
          ω'.toFun x * InformationTheory.klFun (ω.toFun x / ω'.toFun x)) by
      rw [ENNReal.ofReal_sum_of_nonneg fun x _ ↦ mul_nonneg (ω'.nonneg x)
        (InformationTheory.klFun_nonneg (div_nonneg (ω.nonneg x) (ω'.nonneg x)))]
      exact Finset.sum_congr rfl fun x hx ↦ by
        rw [hrn x hx, ENNReal.ofReal_mul (ω'.nonneg x)],
      ← sum_mul_log_div_eq_sum_klFun hsub]
  · rw [ite_eq_right (mt (absolutelyContinuous_toMeasure_iff ω ω').1 hsub), ite_eq_right hsub]

/-- Explicit finite-sum formula for `finiteProbKLDiv ω ω'`. -/
theorem finiteProbKLDiv_eq_ite {X : Type*} (ω ω' : FiniteProbMeasure X)
    [Decidable (ω.support ⊆ ω'.support)] :
    finiteProbKLDiv ω ω' =
      if ω.support ⊆ ω'.support then
        ENNReal.ofReal (∑ x ∈ ω.support, ω.toFun x * Real.log (ω.toFun x / ω'.toFun x))
      else ⊤ :=
  @klDiv_toMeasure_toPMF_eq_ite X ⊤ (@MeasurableSingletonClass.mk X ⊤ fun _ ↦ trivial) ω ω' _

/-- Finite-sum formula for `finiteProbKLDiv ω ω'` when $\mathrm{supp}(\omega) \subseteq
\mathrm{supp}(\omega')$. -/
theorem finiteProbKLDiv_eq_of_supp_subset {X : Type*} {ω ω' : FiniteProbMeasure X}
    (hsub : ω.support ⊆ ω'.support) :
    finiteProbKLDiv ω ω' =
      ENNReal.ofReal (∑ x ∈ ω.support, ω.toFun x * Real.log (ω.toFun x / ω'.toFun x)) := by
  classical rw [finiteProbKLDiv_eq_ite, ite_eq_left hsub]

/-- `finiteProbKLDiv ω ω'` equals `⊤` when $\mathrm{supp}(\omega) \not\subseteq
\mathrm{supp}(\omega')$. -/
theorem finiteProbKLDiv_eq_top_of_not_supp_subset {X : Type*} {ω ω' : FiniteProbMeasure X}
    (hsub : ¬ ω.support ⊆ ω'.support) : finiteProbKLDiv ω ω' = ⊤ := by
  classical rw [finiteProbKLDiv_eq_ite, ite_eq_right hsub]

/-- On any measurable space with measurable singletons, `finiteProbKLDiv ω ω'` agrees with
`InformationTheory.klDiv ω.toPMF.toMeasure ω'.toPMF.toMeasure`. -/
theorem finiteProbKLDiv_eq_klDiv {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (ω ω' : FiniteProbMeasure X) :
    finiteProbKLDiv ω ω' = InformationTheory.klDiv ω.toPMF.toMeasure ω'.toPMF.toMeasure := by
  classical rw [finiteProbKLDiv_eq_ite, klDiv_toMeasure_toPMF_eq_ite]

private lemma supp_multinomial_subset_iff {K : ℕ} [NeZero K] {X : Type*}
    (ω ω' : FiniteProbMeasure X) :
    (multinomial K ω).support ⊆ (multinomial K ω').support ↔ ω.support ⊆ ω'.support := by
  refine ⟨fun h x hx ↦ ?_, fun h φ hφ ↦
    (mem_supp_multinomial_iff ω' φ).2 (((mem_supp_multinomial_iff ω φ).1 hφ).trans h)⟩
  have hmem : KantorovichSym.replicate K x ∈ (multinomial K ω).support := by
    rw [mem_supp_multinomial_iff, KantorovichSym.supp_replicate]
    exact Finset.singleton_subset_iff.2 hx
  have hmem' := (mem_supp_multinomial_iff ω' _).1 (h hmem)
  rwa [KantorovichSym.supp_replicate, Finset.singleton_subset_iff] at hmem'

/-- Explicit real-valued finite-sum scaling of KL divergence across `multinomial K` when
$\mathrm{supp}(\omega) \subseteq \mathrm{supp}(\omega')$. -/
theorem sum_multinomial_mul_log_div (K : ℕ) {X : Type*} {ω ω' : FiniteProbMeasure X}
    (hsub : ω.support ⊆ ω'.support) :
    ∑ φ ∈ (multinomial K ω).support,
        (multinomial K ω).toFun φ *
          Real.log ((multinomial K ω).toFun φ / (multinomial K ω').toFun φ) =
      (K : ℝ) * ∑ x ∈ ω.support, ω.toFun x * Real.log (ω.toFun x / ω'.toFun x) := by
  have hlog : ∀ φ ∈ (multinomial K ω).support,
      Real.log ((multinomial K ω).toFun φ / (multinomial K ω').toFun φ) =
        ∑ x ∈ ω.support, (φ.count x : ℝ) * Real.log (ω.toFun x / ω'.toFun x) := fun φ hφ ↦ by
    have hφω : φ.supp ⊆ ω.support := (mem_supp_multinomial_iff ω φ).1 hφ
    have hdiv : (multinomial K ω).toFun φ / (multinomial K ω').toFun φ =
        ∏ x ∈ φ.supp, (ω.toFun x / ω'.toFun x) ^ φ.count x := by
      rw [multinomial_apply, multinomial_apply,
        mul_div_mul_left _ _ (Nat.cast_ne_zero.2 φ.coefm_pos.ne'), ← Finset.prod_div_distrib]
      exact Finset.prod_congr rfl fun x _ ↦ (div_pow (ω.toFun x) (ω'.toFun x) (φ.count x)).symm
    rw [hdiv, Real.log_prod fun x hx ↦ pow_ne_zero _ (div_ne_zero
        ((ω.mem_support_iff x).1 (hφω hx)) ((ω'.mem_support_iff x).1 (hsub (hφω hx)))),
      show ∑ x ∈ φ.supp, Real.log ((ω.toFun x / ω'.toFun x) ^ φ.count x) =
        ∑ x ∈ φ.supp, (φ.count x : ℝ) * Real.log (ω.toFun x / ω'.toFun x) from
        Finset.sum_congr rfl fun x _ ↦ Real.log_pow _ _]
    exact Finset.sum_subset hφω fun x _ hx ↦ by
      rw [(φ.notMem_supp_iff x).1 hx, Nat.cast_zero, zero_mul]
  have hcongr : ∑ φ ∈ (multinomial K ω).support,
        (multinomial K ω).toFun φ *
          Real.log ((multinomial K ω).toFun φ / (multinomial K ω').toFun φ) =
      ∑ φ ∈ (multinomial K ω).support,
        ∑ x ∈ ω.support,
          ((multinomial K ω).toFun φ * (φ.count x : ℝ)) * Real.log (ω.toFun x / ω'.toFun x) :=
    Finset.sum_congr rfl fun φ hφ ↦ by
      rw [hlog φ hφ, Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ (mul_assoc _ _ _).symm
  rw [hcongr, Finset.sum_comm, show (∑ x ∈ ω.support, ∑ φ ∈ (multinomial K ω).support,
        ((multinomial K ω).toFun φ * (φ.count x : ℝ)) * Real.log (ω.toFun x / ω'.toFun x)) =
      ∑ x ∈ ω.support, (K : ℝ) * (ω.toFun x * Real.log (ω.toFun x / ω'.toFun x)) from
      Finset.sum_congr rfl fun x _ ↦ by
        rw [← Finset.sum_mul, ← FiniteProbMeasure.integral_eq_sum_support,
          flrnMulnomProp_count_expect, mul_assoc],
    ← Finset.mul_sum]

/-- Kullback–Leibler divergence scales linearly with draw size $K$ across `multinomial K` for all $K
\in \mathbb{N}$ and $\omega, \omega' \in \mathcal{D}(X)$. -/
theorem klDivMultinomialProp (K : ℕ) {X : Type*} (ω ω' : FiniteProbMeasure X) :
    finiteProbKLDiv (multinomial K ω) (multinomial K ω') = (K : ℝ≥0∞) * finiteProbKLDiv ω ω' := by
  rcases eq_or_ne K 0 with rfl | hK
  · have := finiteProbMeasure_subsingleton (α := KantorovichSym 0 X)
    rw [Nat.cast_zero, zero_mul, Subsingleton.elim (multinomial 0 ω) (multinomial 0 ω'),
      finiteProbKLDiv_def]
    exact @InformationTheory.klDiv_self (KantorovichSym 0 X) ⊤
      (@PMF.toMeasure _ ⊤ (multinomial 0 ω').toPMF) inferInstance
  · have : NeZero K := ⟨hK⟩
    by_cases hsub : ω.support ⊆ ω'.support
    · rw [finiteProbKLDiv_eq_of_supp_subset ((supp_multinomial_subset_iff ω ω').2 hsub),
        finiteProbKLDiv_eq_of_supp_subset hsub, sum_multinomial_mul_log_div K hsub,
        ENNReal.ofReal_mul (Nat.cast_nonneg K), ENNReal.ofReal_natCast]
    · rw [finiteProbKLDiv_eq_top_of_not_supp_subset (mt (supp_multinomial_subset_iff ω ω').1 hsub),
        finiteProbKLDiv_eq_top_of_not_supp_subset hsub, ENNReal.mul_top (Nat.cast_ne_zero.2 hK)]

/-- Measure-level linear scaling of Mathlib's `InformationTheory.klDiv` across `multinomial K` on
measurable spaces with measurable singletons. -/
theorem klDiv_toMeasure_multinomial (K : ℕ) {X : Type*}
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace (KantorovichSym K X)] [MeasurableSingletonClass (KantorovichSym K X)]
    (ω ω' : FiniteProbMeasure X) :
    InformationTheory.klDiv (multinomial K ω).toPMF.toMeasure
        (multinomial K ω').toPMF.toMeasure =
      (K : ℝ≥0∞) * InformationTheory.klDiv ω.toPMF.toMeasure ω'.toPMF.toMeasure := by
  rw [← finiteProbKLDiv_eq_klDiv, ← finiteProbKLDiv_eq_klDiv, klDivMultinomialProp]

end

end Papers.arxiv_2405_18182
