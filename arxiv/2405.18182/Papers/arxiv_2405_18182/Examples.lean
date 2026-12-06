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

public import Papers.arxiv_2405_18182.KantorovichAndMzip
public import Papers.arxiv_2405_18182.MultinomialAndHypergeometric
public import Papers.arxiv_2405_18182.PolyaIsometry

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Worked Examples of Kantorovich Distances and Draw Isometries

This module formalizes all seven concrete worked examples in Bart Jacobs, *Drawing with Distance*
(`arXiv:2405.18182`): the introductory three-color hypergeometric urn calculation, primal/dual
Kantorovich witnesses on `{0, ..., 7}`, fractional vs. non-fractional optimal couplings, multiset
Kantorovich couplings and sequence alignments, non-recovery of the multiset Kantorovich metric via
expected `mzip` coupling cost, Kantorovich-over-Kantorovich multinomial drawing isometry, and Pólya
drawing isometry witnessed by an optimal short factor, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2405_18182.RGBColor`, `Papers.arxiv_2405_18182.introUrn₁`,
  `Papers.arxiv_2405_18182.introUrn₂`, `Papers.arxiv_2405_18182.dist_introUrn`,
  `Papers.arxiv_2405_18182.hypergeometric_introUrn₁_eval`,
  `Papers.arxiv_2405_18182.hypergeometric_introUrn₂_eval`,
  `Papers.arxiv_2405_18182.dist_hypergeometric_introUrn`: discrete three-color space, size-10
  urns, exact size-2 hypergeometric draw distributions, and distance preservation $1 / 2 = 1 / 2$.
- `Papers.arxiv_2405_18182.Fin8Nat`, `Papers.arxiv_2405_18182.ex42Omega`,
  `Papers.arxiv_2405_18182.ex42Omega'`, `Papers.arxiv_2405_18182.ex42Coupling`,
  `Papers.arxiv_2405_18182.ex42ObsP`, `Papers.arxiv_2405_18182.ex42ObsP'`,
  `Papers.arxiv_2405_18182.ex42FactorQ`, `Papers.arxiv_2405_18182.dist_ex42Omega`: matching
  primal coupling, dual observation pair, and short factor attaining distance $15 / 4$.
- `Papers.arxiv_2405_18182.ex46Omega`, `Papers.arxiv_2405_18182.ex46Omega'`,
  `Papers.arxiv_2405_18182.ex46Tau`, `Papers.arxiv_2405_18182.ex46Sigma`,
  `Papers.arxiv_2405_18182.ex46Sigma_notMem_range_flrn_four`: $4$-fractional marginals with both
  a $4$-fractional optimal coupling $\tau$ and an $8$-fractional (non-$4$-fractional) optimal
  coupling $\sigma$.
- `Papers.arxiv_2405_18182.ex62Phi`, `Papers.arxiv_2405_18182.ex62Phi'`,
  `Papers.arxiv_2405_18182.ex62Tau`, `Papers.arxiv_2405_18182.ex62U`,
  `Papers.arxiv_2405_18182.ex62V`, `Papers.arxiv_2405_18182.dist_ex62Phi`: multiset coupling,
  multinomial fiber counts $4$ and $12$, sequence alignment, zip-accumulation recovery, and
  multiset Kantorovich distance $1 / 2$.
- `Papers.arxiv_2405_18182.mzip_apply`, `Papers.arxiv_2405_18182.ex65Phi`,
  `Papers.arxiv_2405_18182.ex65Phi'`, `Papers.arxiv_2405_18182.mzip_ex65_eval`,
  `Papers.arxiv_2405_18182.expect_mzip_ex65_flrn_dist_ne_dist`: closed-form `mzip` weight formula
  and demonstration that expected `mzip` coupling cost ($1$, unnormalized $5$) strictly exceeds the
  Kantorovich distance ($3 / 5$, unnormalized $3$).
- `Papers.arxiv_2405_18182.ex71Omega`, `Papers.arxiv_2405_18182.ex71Omega'`,
  `Papers.arxiv_2405_18182.ex71Tau`, `Papers.arxiv_2405_18182.dist_multinomial_ex71Omega`:
  size-3 multinomial distributions, pairwise multiset distances, explicit $7$-term optimal coupling,
  and Kantorovich-over-Kantorovich distance $1 / 2$.
- `Papers.arxiv_2405_18182.ex94Urn₁`, `Papers.arxiv_2405_18182.ex94Urn₂`,
  `Papers.arxiv_2405_18182.ex94FactorP`, `Papers.arxiv_2405_18182.dist_polya_ex94Urn`: size-2
  Pólya draw distributions from size-4 urns on $\{0, 10, 50\} \subseteq \mathbb{N}$ and optimal
  short-factor certificate attaining distance $15$.

## Source correspondence

Source file: `draw-isometries-journal.tex` (`arXiv:2405.18182`):
- `\label{IntroSec}`, `\eqref{DrawsIntroEx}` (L422–528): `RGBColor`,
  `card_kantorovichSym_two_rgbColor`, `univ_kantorovichSym_two_rgbColor`, `introUrn₁`, `introUrn₂`,
  `dist_introUrn`, `hypergeometric_introUrn₁_eval`, `hypergeometric_introUrn₁_eq_zero_of_ne`,
  `hypergeometric_introUrn₂_eval`, `dist_hypergeometric_introUrn`,
  `dist_hypergeometric_introUrn_eq_dist`.
- `\label{DstMetricEx}` (L1306–1427): `Fin8Nat`, `ex42Omega`, `ex42Omega'`, `ex42Coupling`,
  `ex42ObsP`, `ex42ObsP'`, `ex42FactorQ`, `ex42Indicator_sum`, `ex42Coupling_mem_couplings`,
  `ex42Coupling_expect_dist`, `ex42Obs_le_dist`, `ex42Obs_expect_add`,
  `ex42FactorQ_nonneg_and_isShort`, `ex42FactorQ_expect_sub`, `ex42FactorQ_abs_expect_sub`,
  `dist_ex42Omega`.
- `\label{CouplingFractionalEx}` (L2051–2100): `ex46Omega`, `ex46Omega'`, `ex46Tau`, `ex46Sigma`,
  `ex46Omega_mem_range_flrn`, `ex46Omega'_mem_range_flrn`, `dist_ex46Omega`,
  `ex46Tau_mem_couplings`, `ex46Tau_mem_range_flrn`, `ex46Tau_expect_dist`,
  `ex46Sigma_mem_couplings`, `ex46Sigma_expect_dist`, `ex46Sigma_mem_range_flrn_eight`,
  `ex46Sigma_notMem_range_flrn_four`.
- `\label{MltMetricEx}` (L2544–2608): `ex62Phi`, `ex62Phi'`, `ex62Tau`, `ex62U`, `ex62V`,
  `ex62Phi_coefm`, `ex62Phi'_coefm`, `dcplPair_ex62Tau`, `expect_flrn_ex62Tau`, `acc_ex62U`,
  `acc_ex62V`, `acc_zipProd_ex62UV`, `dist_ex62UV_div_four`, `dist_ex62Phi`.
- `\label{MzipEx}`, `\eqref{MzipDistAttempt}` (L3087–3174): `mzip_apply`, `ex65Phi`, `ex65Phi'`,
  `ex65Tau₁`, `ex65Tau₂`, `ex65Tau₃`, `ex65Tau₄`, `mzip_ex65_eval`, `mzip_ex65_eq_zero_of_ne`,
  `dist_ex65Phi`, `dist_ex65Phi_ne_three`, `expect_mzip_ex65_flrn_dist`,
  `expect_mzip_ex65_flrn_dist_ne_dist`, `ex65UnnormCost`, `ex65UnnormCost_eval`,
  `expect_mzip_ex65_unnormCost`, `five_mul_dist_ex65Phi`,
  `expect_mzip_ex65_unnormCost_ne_five_mul_dist`.
- `\label{MultinomialIsometryEx}`, `\eqref{MultinomialIsometryExDst}` (L3289–3425): `ex71Omega`,
  `ex71Omega'`, `dist_ex71Omega`, `ex71Phi₁`–`ex71Phi₁₀`, `multinomial_ex71Omega_eval`,
  `multinomial_ex71Omega'_eval`, `dist_ex71Phi_pairs`, `ex71Tau`, `ex71Tau_mem_couplings`,
  `ex71Tau_expect_dist`, `dist_multinomial_ex71Omega`, `dist_multinomial_ex71Omega_eq_dist`.
- `\label{PolyaIsomEx}` (L4316–4424): `ex94Urn₁`, `ex94Urn₂`, `dist_ex94Urn`, `ex94DrawZeroZero`,
  `ex94DrawZeroTen`, `ex94DrawTenTen`, `ex94DrawZeroFifty`, `ex94DrawTenFifty`,
  `ex94DrawFiftyFifty`, `polya_ex94Urn₁_eval`, `polya_ex94Urn₂_eval`, `ex94FactorP`,
  `ex94FactorP_eq_sum`, `ex94FactorP_nonneg_and_isShort`, `ex94FactorP_eval`,
  `expect_polya_ex94Urn₁_factorP`, `expect_polya_ex94Urn₂_factorP`,
  `abs_expect_sub_polya_ex94Urn`, `dist_polya_ex94Urn`, `dist_polya_ex94Urn_eq_dist`.

## Formalization Notes

In Example 6.5 (`\label{MzipEx}`, `draw-isometries-journal.tex`
L3113 & L3132–3142), for $\varphi = 3|1\rangle + 2|3\rangle$ and
$\varphi' = 1|1\rangle + 3|2\rangle + 1|3\rangle$ of size $K = 5$ on $\{1, 2, 3\} \subseteq
\mathbb{N}$, the text omits the normalization factor $1 / K = 1 / 5$ from Definition 6.1: under
the normalized multiset metric, $d(\varphi, \varphi') = 3 / 5$
(`dist_ex65Phi`, `dist_ex65Phi_ne_three`) and the expected normalized distance under `mzip` is $1$
(`expect_mzip_ex65_flrn_dist`), whereas the text prints the unnormalized multiset sums
$5 \cdot (3 / 5) = 3$ and $5 \cdot 1 = 5$ (`five_mul_dist_ex65Phi`,
`expect_mzip_ex65_unnormCost`). Both normalizations confirm the example's qualitative conclusion
that the `mzip` composite fails to recover the Kantorovich distance ($1 \ne 3 / 5$ and $5 \ne 3$).
-/

namespace Papers.arxiv_2405_18182

public section

open OptimalTransport
open scoped BigOperators NNReal

/-! ### Internal evaluation helpers and closed-form `mzip` formula -/

private lemma finsetConvexComb_pure_apply {n : ℕ} {X : Type*} [DecidableEq X]
    (w : Fin n → ℝ) (pts : Fin n → X)
    (hw0 : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ w i) (hw1 : ∑ i : Fin n, w i = 1) (x : X) :
    (FiniteProbMeasure.finsetConvexComb Finset.univ w
        (fun i ↦ FiniteProbMeasure.dirac (pts i)) hw0 hw1).toFun x =
      ∑ i : Fin n, if pts i = x then w i else 0 := by
  rw [FiniteProbMeasure.finsetConvexComb_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [FiniteProbMeasure.dirac_apply]; split_ifs <;> ring

private lemma apply_eq_expect_ite {X : Type*} [DecidableEq X] (η : FiniteProbMeasure X) (x : X) :
    η.toFun x = η.integral (fun z ↦ if z = x then (1 : ℝ) else 0) := by
  rw [FiniteProbMeasure.integral_eq_sum_support]
  by_cases hx : x ∈ η.support
  · rw [Finset.sum_eq_single x (fun z _ hzx ↦ by simp [hzx]) (fun h ↦ absurd hx h)]; simp
  · rw [Finset.sum_eq_zero fun z hz ↦ by simp [show z ≠ x from fun h ↦ hx (h ▸ hz)],
      (η.notMem_support_iff x).1 hx]

private lemma finsetConvexComb_pure_expect {n : ℕ} {X : Type*}
    (w : Fin n → ℝ) (pts : Fin n → X)
    (hw0 : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ w i) (hw1 : ∑ i : Fin n, w i = 1)
    (f : X → ℝ) :
    (FiniteProbMeasure.finsetConvexComb Finset.univ w
        (fun i ↦ FiniteProbMeasure.dirac (pts i)) hw0 hw1).integral f =
      ∑ i : Fin n, w i * f (pts i) := by
  rw [FiniteProbMeasure.integral_finsetConvexComb]
  simp

private lemma finsetConvexComb_pure_map {n : ℕ} {X Y : Type*}
    (w : Fin n → ℝ) (pts : Fin n → X)
    (hw0 : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ w i) (hw1 : ∑ i : Fin n, w i = 1)
    (g : X → Y) :
    (FiniteProbMeasure.finsetConvexComb Finset.univ w
        (fun i ↦ FiniteProbMeasure.dirac (pts i)) hw0 hw1).map g =
      FiniteProbMeasure.finsetConvexComb Finset.univ w
        (fun i ↦ FiniteProbMeasure.dirac (g (pts i))) hw0 hw1 := by
  classical
  ext y
  rw [apply_eq_expect_ite, FiniteProbMeasure.integral_map, finsetConvexComb_pure_expect,
    apply_eq_expect_ite, finsetConvexComb_pure_expect]
  rfl

private lemma finsetConvexComb_pure_eq_of_fibers {m n : ℕ} {X : Type*}
    (w₁ : Fin m → ℝ) (pts₁ : Fin m → X)
    (hw₁0 : ∀ i ∈ (Finset.univ : Finset (Fin m)), 0 ≤ w₁ i) (hw₁1 : ∑ i : Fin m, w₁ i = 1)
    (w₂ : Fin n → ℝ) (pts₂ : Fin n → X)
    (hw₂0 : ∀ j ∈ (Finset.univ : Finset (Fin n)), 0 ≤ w₂ j) (hw₂1 : ∑ j : Fin n, w₂ j = 1)
    (idx : Fin m → Fin n) (hpts : ∀ i, pts₁ i = pts₂ (idx i))
    (hw : ∀ j : Fin n, (∑ i : Fin m, if idx i = j then w₁ i else 0) = w₂ j) :
    FiniteProbMeasure.finsetConvexComb Finset.univ w₁
        (fun i ↦ FiniteProbMeasure.dirac (pts₁ i)) hw₁0 hw₁1 =
      FiniteProbMeasure.finsetConvexComb Finset.univ w₂
        (fun j ↦ FiniteProbMeasure.dirac (pts₂ j)) hw₂0 hw₂1 := by
  classical
  ext x
  rw [finsetConvexComb_pure_apply, finsetConvexComb_pure_apply]
  simp_rw [hpts]
  rw [← Finset.sum_fiberwise_of_maps_to (g := idx) (fun i _ ↦ Finset.mem_univ (idx i))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hx : pts₂ j = x
  · rw [ite_eq_left_iff.2 fun h ↦ absurd hx h, ← hw j]
    exact (Finset.sum_congr rfl fun i hi ↦ by
      rw [(Finset.mem_filter.1 hi).2, ite_eq_left_iff.2 fun h ↦ absurd hx h]).trans
      (Finset.sum_filter _ _)
  · rw [ite_eq_right_iff.2 fun h ↦ absurd h hx]
    exact Finset.sum_eq_zero fun i hi ↦ by
      rw [(Finset.mem_filter.1 hi).2, ite_eq_right_iff.2 fun h ↦ absurd h hx]

private lemma injective_of_map_eq {α β γ : Type*} {f : α → β} (g : β → γ) {h : α → γ}
    (heq : ∀ a, g (f a) = h a) (hh : Function.Injective h) : Function.Injective f :=
  fun a₁ a₂ hab ↦ hh ((heq a₁).symm.trans ((congrArg g hab).trans (heq a₂)))

private lemma count_acc_toLp {K : ℕ} {X : Type*} [DecidableEq X] (u : Fin K → X) (x : X) :
    (acc K (WithLp.toLp 1 u)).count x = ∑ i : Fin K, if u i = x then 1 else 0 := by
  rw [count_acc, Finset.card_filter]

private lemma apply_eq_zero_of_injective_of_sum_eq_one {n : ℕ} {X : Type*}
    (η : FiniteProbMeasure X) (pts : Fin n → X) (hinj : Function.Injective pts)
    (hsum : ∑ i : Fin n, η.toFun (pts i) = 1) {z : X} (hz : ∀ i, z ≠ pts i) : η.toFun z = 0 := by
  classical
  let S : Finset X := Finset.univ.image pts
  have hzS : z ∉ S := by rw [Finset.mem_image]; rintro ⟨i, _, rfl⟩; exact hz i rfl
  have hsumS : ∑ x ∈ S, η.toFun x = 1 := by
    rw [Finset.sum_image fun i _ j _ hij ↦ hinj hij]; exact hsum
  let U : Finset X := insert z (S ∪ η.support)
  have hU1 : ∑ x ∈ U, η.toFun x = 1 :=
    η.sum_eq_one_of_support_subset (Finset.subset_union_right.trans (Finset.subset_insert z _))
  have hle : η.toFun z + ∑ x ∈ S, η.toFun x ≤ ∑ x ∈ U, η.toFun x := by
    rw [← Finset.sum_insert hzS]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.insert_subset_insert z Finset.subset_union_left) fun x _ _ ↦ η.nonneg x
  linarith [η.nonneg z]

private lemma eq_finsetConvexComb_of_injective_of_sum_eq_one {n : ℕ} {X : Type*}
    (η : FiniteProbMeasure X) (w : Fin n → ℝ) (pts : Fin n → X) (hinj : Function.Injective pts)
    (hw0 : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ w i) (hw1 : ∑ i : Fin n, w i = 1)
    (heval : ∀ i, η.toFun (pts i) = w i) :
    η = FiniteProbMeasure.finsetConvexComb Finset.univ w
      (fun i ↦ FiniteProbMeasure.dirac (pts i)) hw0 hw1 := by
  classical
  have hsum : ∑ i : Fin n, η.toFun (pts i) = 1 := by simp_rw [heval]; exact hw1
  ext x
  rw [finsetConvexComb_pure_apply]
  by_cases hx : ∃ i, x = pts i
  · obtain ⟨i₀, rfl⟩ := hx
    rw [heval i₀, Finset.sum_eq_single i₀
      (fun j _ hj ↦ ite_eq_right_iff.2 fun h ↦ absurd (hinj h) hj)
      (fun h ↦ absurd (Finset.mem_univ i₀) h)]
    simp
  · push Not at hx
    rw [apply_eq_zero_of_injective_of_sum_eq_one η pts hinj hsum hx,
      Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.2 fun h ↦ absurd h.symm (hx i)]

private lemma expect_of_injective_of_sum_eq_one {n : ℕ} {X : Type*}
    (η : FiniteProbMeasure X) (w : Fin n → ℝ) (pts : Fin n → X) (hinj : Function.Injective pts)
    (hw1 : ∑ i : Fin n, w i = 1) (heval : ∀ i, η.toFun (pts i) = w i) (f : X → ℝ) :
    η.integral f = ∑ i : Fin n, w i * f (pts i) := by
  have hw0 : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ w i :=
    fun i _ ↦ heval i ▸ η.nonneg (pts i)
  rw [eq_finsetConvexComb_of_injective_of_sum_eq_one η w pts hinj hw0 hw1 heval,
    finsetConvexComb_pure_expect]

private lemma lipschitzWith_one_natCast : LipschitzWith 1 (fun n : ℕ ↦ (n : ℝ)) :=
  LipschitzWith.mk_one fun a b ↦ by simp [Real.dist_eq, Nat.dist_eq]

private lemma lipschitzWith_one_dist_right {X : Type*} [PseudoMetricSpace X] (c : X) :
    LipschitzWith 1 (fun x : X ↦ dist x c) :=
  LipschitzWith.mk_one fun x y ↦ by simpa [Real.dist_eq] using abs_dist_sub_le x y c

private lemma le_dist_sym_of_lipschitz {K : ℕ} [NeZero K] {X : Type*} [MetricSpace X]
    (φ ψ : KantorovichSym K X) {q : X → ℝ} (hq : LipschitzWith 1 q) :
    |(flrn φ).integral q - (flrn ψ).integral q| ≤ dist φ ψ := by
  rw [← dist_flrn]
  exact FiniteProbMeasure.abs_integral_sub_le_dist (flrn φ) (flrn ψ) hq

private lemma dist_sym_eq_of_aligned_and_lipschitz {K : ℕ} [NeZero K] {X : Type*}
    [MetricSpace X] [DecidableEq X] {φ ψ : KantorovichSym K X}
    (u v : Fin K → X) {q : X → ℝ} (hq : LipschitzWith 1 q) {d : ℝ}
    (hu : ∀ x, (∑ i : Fin K, if u i = x then 1 else 0) = φ.count x)
    (hv : ∀ x, (∑ i : Fin K, if v i = x then 1 else 0) = ψ.count x)
    (hub : (∑ i : Fin K, dist (u i) (v i)) / (K : ℝ) = d)
    (hlb : |((∑ i : Fin K, q (u i)) / (K : ℝ)) - ((∑ i : Fin K, q (v i)) / (K : ℝ))| = d) :
    dist φ ψ = d := by
  have hu' : acc K (WithLp.toLp 1 u) = φ :=
    KantorovichSym.ext_count fun x ↦ (count_acc_toLp u x).trans (hu x)
  have hv' : acc K (WithLp.toLp 1 v) = ψ :=
    KantorovichSym.ext_count fun x ↦ (count_acc_toLp v x).trans (hv x)
  refine le_antisymm ((dist_le_of_acc_eq hu' hv').trans_eq ?_) ?_
  · rw [productMetricEqn_piLp]; exact hub
  · have h := le_dist_sym_of_lipschitz φ ψ hq
    rwa [← hu', ← hv', expect_flrn_acc, expect_flrn_acc, hu', hv', hlb] at h

/-- Closed-form mass formula for the multiset-zip channel: `(mzip φ ψ).toFun τ` equals
`τ.coefm / (φ.coefm * ψ.coefm)` when `dcplPair τ = (φ, ψ)`, and `0` otherwise. -/
theorem mzip_apply {K : ℕ} {X Y : Type*} (φ : KantorovichSym K X) (ψ : KantorovichSym K Y)
    (τ : KantorovichSym K (X × Y)) [Decidable (dcplPair τ = (φ, ψ))] :
    (mzip φ ψ).toFun τ = if dcplPair τ = (φ, ψ) then
        (τ.coefm : ℝ) / ((φ.coefm : ℝ) * (ψ.coefm : ℝ)) else 0 := by
  classical
  split_ifs with hτ
  · let e : PiLp 1 (fun _ : Fin K ↦ X) × PiLp 1 (fun _ : Fin K ↦ Y) ≃
        PiLp 1 (fun _ : Fin K ↦ X × Y) :=
      { toFun := fun q ↦ zipProd q.1 q.2
        invFun := fun z ↦
          (WithLp.toLp 1 (fun i ↦ (z i).1), WithLp.toLp 1 (fun i ↦ (z i).2))
        left_inv := fun ⟨u, v⟩ ↦ Prod.ext (by ext i; simp) (by ext i; simp)
        right_inv := fun z ↦ by ext i <;> simp }
    let μ := ((arr φ).prod (arr ψ)).map e
    have hμ_eval : ∀ z ∈ (arr τ).support,
        μ.toFun z = 1 / ((φ.coefm : ℝ) * (ψ.coefm : ℝ)) := fun z hz ↦ by
      have hz_acc : acc K z = τ := (supp_arr τ z).1 hz
      have hpair : (acc K (e.symm z).1, acc K (e.symm z).2) = (φ, ψ) := by
        rw [← decouple_acc_zip, show zipProd (e.symm z).1 (e.symm z).2 = z from
          e.apply_symm_apply z, hz_acc, hτ]
      rw [show μ.toFun z = ((arr φ).prod (arr ψ)).toFun (e.symm z) by
          have h1 := ((arr φ).prod (arr ψ)).map_apply_of_injective e.injective (e.symm z)
          rwa [e.apply_symm_apply] at h1,
        FiniteProbMeasure.prod_apply, arr_apply_of_acc_eq (Prod.mk.inj hpair).1,
        arr_apply_of_acc_eq (Prod.mk.inj hpair).2, one_div_mul_one_div]
    have hfilt : μ.support.filter (fun z ↦ acc K z = τ) = (arr τ).support := by
      ext z; rw [Finset.mem_filter]
      refine ⟨fun ⟨_, hacc⟩ ↦ (supp_arr τ z).2 hacc, fun hz ↦ ⟨?_, (supp_arr τ z).1 hz⟩⟩
      rw [FiniteProbMeasure.mem_support_iff, hμ_eval z hz]
      exact one_div_ne_zero (mul_ne_zero
        (Nat.cast_ne_zero.2 φ.coefm_pos.ne') (Nat.cast_ne_zero.2 ψ.coefm_pos.ne'))
    rw [mzip_def]
    change (μ.map (acc K)).toFun τ = _
    rw [FiniteProbMeasure.map_apply, hfilt, Finset.sum_congr rfl hμ_eval, Finset.sum_const,
      card_supp_arr, nsmul_eq_mul, mul_one_div]
  · exact ((mzip φ ψ).notMem_support_iff τ).1 (mt mem_supp_mzip_iff.1 hτ)

/-! ### Section 1: Introductory three-color hypergeometric urn example -/

/-- Three-element set $C = \{R, G, B\}$ of ball colors for the introductory urn model. -/
inductive RGBColor : Type
  /-- Red ball color. -/
  | R : RGBColor
  /-- Green ball color. -/
  | G : RGBColor
  /-- Blue ball color. -/
  | B : RGBColor
  deriving DecidableEq

/-- Explicit three-element `Fintype` structure on `RGBColor`. -/
instance instFintypeRGBColor : Fintype RGBColor where
  elems := {.R, .G, .B}
  complete c := by cases c <;> simp

/-- Discrete $\{0, 1\}$-metric space structure on `RGBColor`. -/
instance instMetricSpaceRGBColor : MetricSpace RGBColor where
  dist c₁ c₂ := if c₁ = c₂ then 0 else 1
  dist_self c := by simp
  dist_comm c₁ c₂ := by cases c₁ <;> cases c₂ <;> rfl
  dist_triangle c₁ c₂ c₃ := by cases c₁ <;> cases c₂ <;> cases c₃ <;> norm_num
  eq_of_dist_eq_zero {c₁ c₂} h := by
    change (if c₁ = c₂ then (0 : ℝ) else 1) = 0 at h
    split_ifs at h with heq
    · exact heq
    · norm_num at h

@[simp]
theorem dist_rgbColor (c₁ c₂ : RGBColor) : dist c₁ c₂ = if c₁ = c₂ then 0 else 1 := by rfl

/-- There are exactly $6$ multisets (draws) of size $2$ over `RGBColor`. -/
theorem card_kantorovichSym_two_rgbColor : Fintype.card (KantorovichSym 2 RGBColor) = 6 := by
  rw [KantorovichSym.card_eq_choose]
  have hcard : Fintype.card RGBColor = 3 := by decide
  rw [hcard]; decide

/-- Size-2 draw $2|R\rangle$ over `RGBColor`. -/
def introDrawRR : KantorovichSym 2 RGBColor := KantorovichSym.replicate 2 .R
/-- Size-2 draw $1|R\rangle + 1|G\rangle$ over `RGBColor`. -/
def introDrawRG : KantorovichSym 2 RGBColor :=
  (KantorovichSym.replicate 1 .R).add (KantorovichSym.replicate 1 .G)
/-- Size-2 draw $2|G\rangle$ over `RGBColor`. -/
def introDrawGG : KantorovichSym 2 RGBColor := KantorovichSym.replicate 2 .G
/-- Size-2 draw $1|R\rangle + 1|B\rangle$ over `RGBColor`. -/
def introDrawRB : KantorovichSym 2 RGBColor :=
  (KantorovichSym.replicate 1 .R).add (KantorovichSym.replicate 1 .B)
/-- Size-2 draw $2|B\rangle$ over `RGBColor`. -/
def introDrawBB : KantorovichSym 2 RGBColor := KantorovichSym.replicate 2 .B
/-- Size-2 draw $1|G\rangle + 1|B\rangle$ over `RGBColor`. -/
def introDrawGB : KantorovichSym 2 RGBColor :=
  (KantorovichSym.replicate 1 .G).add (KantorovichSym.replicate 1 .B)

/-- Complete enumeration of the six multisets of size $2$ over `RGBColor`. -/
theorem univ_kantorovichSym_two_rgbColor :
    (Finset.univ : Finset (KantorovichSym 2 RGBColor)) =
      {introDrawRR, introDrawRG, introDrawGG, introDrawRB, introDrawBB, introDrawGB} := by
  let pts : Fin 6 → KantorovichSym 2 RGBColor :=
    ![introDrawRR, introDrawRG, introDrawGG, introDrawRB, introDrawBB, introDrawGB]
  have hinj : Function.Injective pts :=
    injective_of_map_eq (fun φ ↦ (φ.count .R, φ.count .G))
      (h := ![(2, 0), (1, 1), (0, 2), (1, 0), (0, 0), (0, 1)])
      (fun i ↦ by fin_cases i <;> simp [pts, introDrawRR, introDrawRG, introDrawGG, introDrawRB,
        introDrawBB, introDrawGB]) (by decide)
  have himg : Finset.univ.image pts =
      {introDrawRR, introDrawRG, introDrawGG, introDrawRB, introDrawBB, introDrawGB} := by
    ext φ; simp [pts, Fin.exists_fin_succ, eq_comm]
  rw [← himg]; symm
  refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
  rw [Finset.card_univ, card_kantorovichSym_two_rgbColor,
    Finset.card_image_of_injective _ hinj, Finset.card_fin]

/-- First introductory urn $\upsilon_1 = 8|G\rangle + 2|B\rangle$ of size $10$. -/
def introUrn₁ : KantorovichSym 10 RGBColor :=
  (KantorovichSym.replicate 8 .G).add (KantorovichSym.replicate 2 .B)

/-- Second introductory urn $\upsilon_2 = 5|R\rangle + 4|G\rangle + 1|B\rangle$ of size $10$. -/
def introUrn₂ : KantorovichSym 10 RGBColor :=
  (KantorovichSym.replicate 5 .R).add
    ((KantorovichSym.replicate 4 .G).add (KantorovichSym.replicate 1 .B))

/-- The Kantorovich distance between $\upsilon_1$ and $\upsilon_2$ on discrete `RGBColor` is
$1 / 2$. -/
theorem dist_introUrn : dist introUrn₁ introUrn₂ = 1 / 2 :=
  dist_sym_eq_of_aligned_and_lipschitz
    ![.G, .G, .G, .G, .G, .G, .G, .G, .B, .B] ![.G, .G, .G, .G, .R, .R, .R, .R, .R, .B]
    (q := fun c : RGBColor ↦ if c = .R then (1 : ℝ) else 0)
    (LipschitzWith.mk_one fun c₁ c₂ ↦ by cases c₁ <;> cases c₂ <;> simp [Real.dist_eq])
    (fun c ↦ by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; cases c <;> simp [introUrn₁])
    (fun c ↦ by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; cases c <;> simp [introUrn₂])
    (by simp [Fin.sum_univ_succ]; norm_num)
    (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; simp; norm_num)

/-- Hypergeometric probabilities of all six size-2 draws from $\upsilon_1 = 8|G\rangle +
2|B\rangle$: $28 / 45$, $16 / 45$, $1 / 45$ on $2|G\rangle$, $1|G\rangle + 1|B\rangle$,
$2|B\rangle$, and $0$ on the three red-bearing draws. -/
theorem hypergeometric_introUrn₁_eval :
    (hypergeometric (by decide : 2 ≤ 10) introUrn₁).toFun introDrawGG = 28 / 45 ∧
    (hypergeometric (by decide : 2 ≤ 10) introUrn₁).toFun introDrawGB = 16 / 45 ∧
    (hypergeometric (by decide : 2 ≤ 10) introUrn₁).toFun introDrawBB = 1 / 45 ∧
    (hypergeometric (by decide : 2 ≤ 10) introUrn₁).toFun introDrawRR = 0 ∧
    (hypergeometric (by decide : 2 ≤ 10) introUrn₁).toFun introDrawRG = 0 ∧
    (hypergeometric (by decide : 2 ≤ 10) introUrn₁).toFun introDrawRB = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hypergeometric_apply_of_le _ (fun c ↦ by cases c <;> simp [introDrawGG, introUrn₁])]
    simp [introUrn₁, introDrawGG, Nat.choose]
  · rw [hypergeometric_apply_of_le _ (fun c ↦ by cases c <;> simp [introDrawGB, introUrn₁])]
    simp [introUrn₁, introDrawGB, Nat.choose]
  · rw [hypergeometric_apply_of_le _ (fun c ↦ by cases c <;> simp [introDrawBB, introUrn₁])]
    simp [introUrn₁, introDrawBB, Nat.choose]
  · exact hypergeometric_apply_of_not_le _ fun h ↦ by
      have := h .R; simp [introDrawRR, introUrn₁] at this
  · exact hypergeometric_apply_of_not_le _ fun h ↦ by
      have := h .R; simp [introDrawRG, introUrn₁] at this
  · exact hypergeometric_apply_of_not_le _ fun h ↦ by
      have := h .R; simp [introDrawRB, introUrn₁] at this

/-- Hypergeometric probability of any draw outside $\{2|G\rangle, 1|G\rangle + 1|B\rangle,
2|B\rangle\}$ from $\upsilon_1$ is $0$. -/
theorem hypergeometric_introUrn₁_eq_zero_of_ne {φ : KantorovichSym 2 RGBColor}
    (hgg : φ ≠ introDrawGG) (hgb : φ ≠ introDrawGB) (hbb : φ ≠ introDrawBB) :
    (hypergeometric (by decide : 2 ≤ 10) introUrn₁).toFun φ = 0 := by
  let pts : Fin 3 → KantorovichSym 2 RGBColor := ![introDrawGG, introDrawGB, introDrawBB]
  have hinj : Function.Injective pts :=
    injective_of_map_eq (fun ψ ↦ ψ.count .G) (h := ![2, 1, 0])
      (fun i ↦ by fin_cases i <;> simp [pts, introDrawGG, introDrawGB, introDrawBB]) (by decide)
  refine apply_eq_zero_of_injective_of_sum_eq_one _ pts hinj ?_ fun i ↦ by
    fin_cases i <;> assumption
  rw [Fin.sum_univ_three]
  simp only [pts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    hypergeometric_introUrn₁_eval.1, hypergeometric_introUrn₁_eval.2.1,
    hypergeometric_introUrn₁_eval.2.2.1]
  norm_num

/-- Hypergeometric probabilities of all six size-2 draws from $\upsilon_2 = 5|R\rangle +
4|G\rangle + 1|B\rangle$: $2 / 9$, $4 / 9$, $2 / 15$, $1 / 9$, $4 / 45$, and $0$. -/
theorem hypergeometric_introUrn₂_eval :
    (hypergeometric (by decide : 2 ≤ 10) introUrn₂).toFun introDrawRR = 2 / 9 ∧
    (hypergeometric (by decide : 2 ≤ 10) introUrn₂).toFun introDrawRG = 4 / 9 ∧
    (hypergeometric (by decide : 2 ≤ 10) introUrn₂).toFun introDrawGG = 2 / 15 ∧
    (hypergeometric (by decide : 2 ≤ 10) introUrn₂).toFun introDrawRB = 1 / 9 ∧
    (hypergeometric (by decide : 2 ≤ 10) introUrn₂).toFun introDrawGB = 4 / 45 ∧
    (hypergeometric (by decide : 2 ≤ 10) introUrn₂).toFun introDrawBB = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hypergeometric_apply_of_le _ (fun c ↦ by cases c <;> simp [introDrawRR, introUrn₂])]
    simp [introUrn₂, introDrawRR, Nat.choose]; norm_num
  · rw [hypergeometric_apply_of_le _ (fun c ↦ by cases c <;> simp [introDrawRG, introUrn₂])]
    simp [introUrn₂, introDrawRG, Nat.choose]; norm_num
  · rw [hypergeometric_apply_of_le _ (fun c ↦ by cases c <;> simp [introDrawGG, introUrn₂])]
    simp [introUrn₂, introDrawGG, Nat.choose]; norm_num
  · rw [hypergeometric_apply_of_le _ (fun c ↦ by cases c <;> simp [introDrawRB, introUrn₂])]
    simp [introUrn₂, introDrawRB, Nat.choose]; norm_num
  · rw [hypergeometric_apply_of_le _ (fun c ↦ by cases c <;> simp [introDrawGB, introUrn₂])]
    simp [introUrn₂, introDrawGB, Nat.choose]
  · exact hypergeometric_apply_of_not_le _ fun h ↦ by
      have := h .B; simp [introDrawBB, introUrn₂] at this

/-- The Kantorovich distance between the two size-2 hypergeometric draw distributions from
$\upsilon_1$ and $\upsilon_2$ equals $1 / 2$. -/
theorem dist_hypergeometric_introUrn :
    dist (hypergeometric (by decide : 2 ≤ 10) introUrn₁)
      (hypergeometric (by decide : 2 ≤ 10) introUrn₂) = 1 / 2 := by
  rw [dist_hypergeometric, dist_introUrn]

/-- Equality of Kantorovich distances $d(\mathrm{hypergeometric}[2](\upsilon_1),
\mathrm{hypergeometric}[2](\upsilon_2)) = d(\upsilon_1, \upsilon_2)$. -/
theorem dist_hypergeometric_introUrn_eq_dist :
    dist (hypergeometric (by decide : 2 ≤ 10) introUrn₁)
      (hypergeometric (by decide : 2 ≤ 10) introUrn₂) = dist introUrn₁ introUrn₂ :=
  dist_hypergeometric (by decide : 2 ≤ 10) introUrn₁ introUrn₂

/-! ### Section 4, first example: Kantorovich primal and dual witnesses on `{0, ..., 7}` -/

/-- Eight-element metric subspace $X = \{0, 1, \ldots, 7\} \subseteq \mathbb{N}$ with inherited
distance $|n - m|$. -/
abbrev Fin8Nat : Type := {n : ℕ // n ≤ 7}

/-- Distance on `Fin8Nat` equals the absolute difference $|(x.1 : \mathbb{R}) - y.1|$. -/
theorem dist_fin8Nat (x y : Fin8Nat) : dist x y = |(x.1 : ℝ) - (y.1 : ℝ)| :=
  Nat.dist_eq x.1 y.1

/-- First distribution $\omega = \frac{1}{2}|0\rangle + \frac{1}{2}|4\rangle$ on `Fin8Nat`. -/
noncomputable def ex42Omega : FiniteProbMeasure Fin8Nat :=
  FiniteProbMeasure.finsetConvexComb Finset.univ ![1 / 2, 1 / 2]
    (fun i ↦ FiniteProbMeasure.dirac (![(⟨0, by omega⟩ : Fin8Nat), ⟨4, by omega⟩] i))
    (by intro i _; fin_cases i <;> norm_num) (by simp [Fin.sum_univ_two]; norm_num)

/-- Second distribution $\omega' = \frac{1}{8}|2\rangle + \frac{1}{8}|3\rangle +
\frac{1}{8}|6\rangle + \frac{5}{8}|7\rangle$ on `Fin8Nat`. -/
noncomputable def ex42Omega' : FiniteProbMeasure Fin8Nat :=
  FiniteProbMeasure.finsetConvexComb Finset.univ ![1 / 8, 1 / 8, 1 / 8, 5 / 8]
    (fun i ↦ FiniteProbMeasure.dirac
      (![(⟨2, by omega⟩ : Fin8Nat), ⟨3, by omega⟩, ⟨6, by omega⟩, ⟨7, by omega⟩] i))
    (by intro i _; fin_cases i <;> norm_num) (by simp [Fin.sum_univ_four]; norm_num)

/-- Optimal coupling $\tau = \frac{1}{8}|0, 2\rangle + \frac{1}{8}|0, 3\rangle +
\frac{1}{8}|0, 6\rangle + \frac{1}{8}|0, 7\rangle + \frac{1}{2}|4, 7\rangle$ on
`Fin8Nat × Fin8Nat`. -/
noncomputable def ex42Coupling : FiniteProbMeasure (Fin8Nat × Fin8Nat) :=
  FiniteProbMeasure.finsetConvexComb Finset.univ ![1 / 8, 1 / 8, 1 / 8, 1 / 8, 1 / 2]
    (fun i ↦ FiniteProbMeasure.dirac
      (![((⟨0, by omega⟩ : Fin8Nat), (⟨2, by omega⟩ : Fin8Nat)),
         (⟨0, by omega⟩, ⟨3, by omega⟩), (⟨0, by omega⟩, ⟨6, by omega⟩),
         (⟨0, by omega⟩, ⟨7, by omega⟩), (⟨4, by omega⟩, ⟨7, by omega⟩)] i))
    (by intro i _; fin_cases i <;> norm_num) (by simp [Fin.sum_univ_five]; norm_num)

/-- First optimal Kantorovich observation $p(i) = -\sum_{k=1}^7 k \cdot \mathbf{1}_k(i) = -i$. -/
def ex42ObsP (i : Fin8Nat) : ℝ := -(i.1 : ℝ)
/-- Second optimal Kantorovich observation $p'(j) = \sum_{k=1}^7 k \cdot \mathbf{1}_k(j) = j$. -/
def ex42ObsP' (j : Fin8Nat) : ℝ := (j.1 : ℝ)
/-- Optimal nonnegative short factor $q(i) = \sum_{k=0}^6 (7 - k) \cdot \mathbf{1}_k(i) = 7 - i$. -/
def ex42FactorQ (i : Fin8Nat) : ℝ := 7 - (i.1 : ℝ)

/-- Weighted point-predicate expansions of `ex42ObsP`, `ex42ObsP'`, and `ex42FactorQ`. -/
theorem ex42Indicator_sum (i : Fin8Nat) :
    ex42ObsP i = ∑ k ∈ Finset.Icc (1 : ℕ) 7, -(k : ℝ) * (if i.1 = k then 1 else 0) ∧
    ex42ObsP' i = ∑ k ∈ Finset.Icc (1 : ℕ) 7, (k : ℝ) * (if i.1 = k then 1 else 0) ∧
    ex42FactorQ i = ∑ k ∈ Finset.range 7, ((7 - k : ℕ) : ℝ) * (if i.1 = k then 1 else 0) := by
  have h1 : Finset.Icc (1 : ℕ) 7 = {1, 2, 3, 4, 5, 6, 7} := by decide
  have h2 : Finset.range 7 = {0, 1, 2, 3, 4, 5, 6} := by decide
  rcases i with ⟨n, hn⟩; rw [h1, h2]
  refine ⟨by interval_cases n <;> simp [ex42ObsP], by interval_cases n <;> simp [ex42ObsP'],
    by interval_cases n <;> simp [ex42FactorQ] <;> norm_num⟩

/-- `ex42Coupling` is a valid coupling of `ex42Omega` and `ex42Omega'`. -/
theorem ex42Coupling_mem_couplings : ex42Coupling ∈ ex42Omega.couplings ex42Omega' := by
  rw [FiniteProbMeasure.mem_couplings_iff, ex42Coupling, finsetConvexComb_pure_map,
    finsetConvexComb_pure_map, ex42Omega, ex42Omega']
  exact ⟨finsetConvexComb_pure_eq_of_fibers _ _ _ _ _ _ _ _ ![0, 0, 0, 0, 1]
      (fun i ↦ by fin_cases i <;> rfl)
      (fun j ↦ by fin_cases j <;> simp [Fin.sum_univ_five]; norm_num),
    finsetConvexComb_pure_eq_of_fibers _ _ _ _ _ _ _ _ ![0, 1, 2, 3, 3]
      (fun i ↦ by fin_cases i <;> rfl)
      (fun j ↦ by fin_cases j <;> simp [Fin.sum_univ_five]; norm_num)⟩

/-- Expected distance under `ex42Coupling` equals $15 / 4$. -/
theorem ex42Coupling_expect_dist : ex42Coupling.integral (fun r ↦ dist r.1 r.2) = 15 / 4 := by
  rw [ex42Coupling, finsetConvexComb_pure_expect, Fin.sum_univ_five]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, dist_fin8Nat]; norm_num

/-- Dual feasibility $p(i) + p'(j) \le d_X(i, j)$ for all $i, j \in \mathrm{Fin8Nat}$. -/
theorem ex42Obs_le_dist (i j : Fin8Nat) : ex42ObsP i + ex42ObsP' j ≤ dist i j := by
  rw [ex42ObsP, ex42ObsP', dist_fin8Nat, abs_sub_comm]
  exact (by ring : -(i.1 : ℝ) + (j.1 : ℝ) = (j.1 : ℝ) - (i.1 : ℝ)).trans_le (le_abs_self _)

/-- Dual objective value $(\omega \models p) + (\omega' \models p') = 15 / 4$. -/
theorem ex42Obs_expect_add :
    ex42Omega.integral ex42ObsP + ex42Omega'.integral ex42ObsP' = 15 / 4 := by
  rw [ex42Omega, finsetConvexComb_pure_expect, Fin.sum_univ_two,
    ex42Omega', finsetConvexComb_pure_expect, Fin.sum_univ_four]
  simp [ex42ObsP, ex42ObsP']; norm_num

/-- `ex42FactorQ` is pointwise nonnegative and short on `Fin8Nat`. -/
theorem ex42FactorQ_nonneg_and_isShort :
    (∀ i : Fin8Nat, 0 ≤ ex42FactorQ i) ∧ IsShort ex42FactorQ := by
  refine ⟨fun ⟨n, hn⟩ ↦ by simp only [ex42FactorQ]; exact sub_nonneg.2 (by exact_mod_cast hn), ?_⟩
  rw [isShort_def]; intro i j; rw [Real.dist_eq, ex42FactorQ, ex42FactorQ, dist_fin8Nat]
  exact le_of_eq (by rw [show (7 - (i.1 : ℝ)) - (7 - (j.1 : ℝ)) = (j.1 : ℝ) - (i.1 : ℝ) by ring,
    abs_sub_comm])

/-- Signed short-factor difference $(\omega \models q) - (\omega' \models q) = 15 / 4$. -/
theorem ex42FactorQ_expect_sub :
    ex42Omega.integral ex42FactorQ - ex42Omega'.integral ex42FactorQ = 15 / 4 := by
  rw [ex42Omega, finsetConvexComb_pure_expect, Fin.sum_univ_two,
    ex42Omega', finsetConvexComb_pure_expect, Fin.sum_univ_four]
  simp [ex42FactorQ]; norm_num

/-- Absolute short-factor difference $|(\omega \models q) - (\omega' \models q)| = 15 / 4$. -/
theorem ex42FactorQ_abs_expect_sub :
    |ex42Omega.integral ex42FactorQ - ex42Omega'.integral ex42FactorQ| = 15 / 4 := by
  rw [ex42FactorQ_expect_sub]; norm_num

/-- The Kantorovich distance between `ex42Omega` and `ex42Omega'` is $15 / 4$. -/
theorem dist_ex42Omega : dist ex42Omega ex42Omega' = 15 / 4 :=
  le_antisymm
    ((FiniteProbMeasure.dist_le_of_mem_couplings ex42Coupling_mem_couplings).trans_eq
      ex42Coupling_expect_dist)
    (ex42Obs_expect_add.symm.trans_le
      (FiniteProbMeasure.integral_add_integral_le_dist _ _ _ _ ex42Obs_le_dist))

/-! ### Section 4, second example: Fractional versus non-fractional optimal couplings -/

/-- Distribution $\omega = \frac{3}{4}|1\rangle + \frac{1}{4}|2\rangle$ on $\mathbb{N}$. -/
noncomputable def ex46Omega : FiniteProbMeasure ℕ :=
  FiniteProbMeasure.finsetConvexComb Finset.univ ![3 / 4, 1 / 4]
    (fun i ↦ FiniteProbMeasure.dirac (![1, 2] i))
    (by intro i _; fin_cases i <;> norm_num) (by simp [Fin.sum_univ_two]; norm_num)

/-- Distribution $\omega' = \frac{1}{2}|1\rangle + \frac{1}{4}|2\rangle + \frac{1}{4}|3\rangle$ on
$\mathbb{N}$. -/
noncomputable def ex46Omega' : FiniteProbMeasure ℕ :=
  FiniteProbMeasure.finsetConvexComb Finset.univ ![1 / 2, 1 / 4, 1 / 4]
    (fun i ↦ FiniteProbMeasure.dirac (![1, 2, 3] i))
    (by intro i _; fin_cases i <;> norm_num) (by simp [Fin.sum_univ_three]; norm_num)

/-- Optimal $4$-fractional coupling $\tau = \frac{1}{2}|1, 1\rangle + \frac{1}{4}|1, 2\rangle +
\frac{1}{4}|2, 3\rangle$ on $\mathbb{N} \times \mathbb{N}$. -/
noncomputable def ex46Tau : FiniteProbMeasure (ℕ × ℕ) :=
  FiniteProbMeasure.finsetConvexComb Finset.univ ![1 / 2, 1 / 4, 1 / 4]
    (fun i ↦ FiniteProbMeasure.dirac (![(1, 1), (1, 2), (2, 3)] i))
    (by intro i _; fin_cases i <;> norm_num) (by simp [Fin.sum_univ_three]; norm_num)

/-- Optimal $8$-fractional coupling $\sigma = \frac{1}{2}|1, 1\rangle + \frac{1}{8}|1, 2\rangle +
\frac{1}{8}|1, 3\rangle + \frac{1}{8}|2, 2\rangle + \frac{1}{8}|2, 3\rangle$ on
$\mathbb{N} \times \mathbb{N}$. -/
noncomputable def ex46Sigma : FiniteProbMeasure (ℕ × ℕ) :=
  FiniteProbMeasure.finsetConvexComb Finset.univ ![1 / 2, 1 / 8, 1 / 8, 1 / 8, 1 / 8]
    (fun i ↦ FiniteProbMeasure.dirac (![(1, 1), (1, 2), (1, 3), (2, 2), (2, 3)] i))
    (by intro i _; fin_cases i <;> norm_num) (by simp [Fin.sum_univ_five]; norm_num)

/-- `ex46Omega` belongs to $\mathcal{D}[4](\mathbb{N}) = \mathrm{range}(\mathrm{flrn}_{K=4})$. -/
theorem ex46Omega_mem_range_flrn : ex46Omega ∈ Set.range (flrn (K := 4) (X := ℕ)) := by
  refine ⟨(KantorovichSym.replicate 3 1).add (KantorovichSym.replicate 1 2), ?_⟩
  ext x; rw [flrn_apply, ex46Omega, finsetConvexComb_pure_apply, Fin.sum_univ_two]
  by_cases h1 : x = 1
  · subst h1; simp
  · by_cases h2 : x = 2
    · subst h2; simp
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

/-- `ex46Omega'` belongs to $\mathcal{D}[4](\mathbb{N}) = \mathrm{range}(\mathrm{flrn}_{K=4})$. -/
theorem ex46Omega'_mem_range_flrn : ex46Omega' ∈ Set.range (flrn (K := 4) (X := ℕ)) := by
  refine ⟨(KantorovichSym.replicate 2 1).add
    ((KantorovichSym.replicate 1 2).add (KantorovichSym.replicate 1 3)), ?_⟩
  ext x; rw [flrn_apply, ex46Omega', finsetConvexComb_pure_apply, Fin.sum_univ_three]
  by_cases h1 : x = 1
  · subst h1; simp; norm_num
  · by_cases h2 : x = 2
    · subst h2; simp
    · by_cases h3 : x = 3
      · subst h3; simp
      · simp [h1, h2, h3, Ne.symm h1, Ne.symm h2, Ne.symm h3]

/-- `ex46Tau` is a valid coupling of `ex46Omega` and `ex46Omega'`. -/
theorem ex46Tau_mem_couplings : ex46Tau ∈ ex46Omega.couplings ex46Omega' := by
  rw [FiniteProbMeasure.mem_couplings_iff, ex46Tau, finsetConvexComb_pure_map,
    finsetConvexComb_pure_map, ex46Omega, ex46Omega']
  exact ⟨finsetConvexComb_pure_eq_of_fibers _ _ _ _ _ _ _ _ ![0, 0, 1]
      (fun i ↦ by fin_cases i <;> rfl)
      (fun j ↦ by fin_cases j <;> simp [Fin.sum_univ_three]; norm_num),
    finsetConvexComb_pure_eq_of_fibers _ _ _ _ _ _ _ _ ![0, 1, 2]
      (fun i ↦ by fin_cases i <;> rfl)
      (fun j ↦ by fin_cases j <;> simp [Fin.sum_univ_three])⟩

/-- `ex46Tau` belongs to $\mathcal{D}[4](\mathbb{N} \times \mathbb{N})$. -/
theorem ex46Tau_mem_range_flrn : ex46Tau ∈ Set.range (flrn (K := 4) (X := ℕ × ℕ)) := by
  refine ⟨(KantorovichSym.replicate 2 (1, 1)).add
    ((KantorovichSym.replicate 1 (1, 2)).add (KantorovichSym.replicate 1 (2, 3))), ?_⟩
  ext p; rw [flrn_apply, ex46Tau, finsetConvexComb_pure_apply, Fin.sum_univ_three]
  by_cases hp1 : p = (1, 1)
  · subst hp1; simp; norm_num
  · by_cases hp2 : p = (1, 2)
    · subst hp2; simp
    · by_cases hp3 : p = (2, 3)
      · subst hp3; simp
      · simp [hp1, hp2, hp3, Ne.symm hp1, Ne.symm hp2, Ne.symm hp3]

/-- Expected distance under `ex46Tau` equals $1 / 2$. -/
theorem ex46Tau_expect_dist : ex46Tau.integral (fun r ↦ dist r.1 r.2) = 1 / 2 := by
  rw [ex46Tau, finsetConvexComb_pure_expect, Fin.sum_univ_three]
  simp [Nat.dist_eq]; norm_num

/-- The Kantorovich distance between `ex46Omega` and `ex46Omega'` is $1 / 2$. -/
theorem dist_ex46Omega : dist ex46Omega ex46Omega' = 1 / 2 := by
  refine le_antisymm
    ((FiniteProbMeasure.dist_le_of_mem_couplings ex46Tau_mem_couplings).trans_eq
      ex46Tau_expect_dist) ?_
  have hle := FiniteProbMeasure.abs_integral_sub_le_dist ex46Omega ex46Omega'
    lipschitzWith_one_natCast
  have h₁ : ex46Omega.integral (fun n : ℕ ↦ (n : ℝ)) = 5 / 4 := by
    rw [ex46Omega, finsetConvexComb_pure_expect, Fin.sum_univ_two]; simp; norm_num
  have h₂ : ex46Omega'.integral (fun n : ℕ ↦ (n : ℝ)) = 7 / 4 := by
    rw [ex46Omega', finsetConvexComb_pure_expect, Fin.sum_univ_three]; simp; norm_num
  rw [h₁, h₂] at hle; norm_num at hle; exact hle

/-- `ex46Sigma` is a valid coupling of `ex46Omega` and `ex46Omega'`. -/
theorem ex46Sigma_mem_couplings : ex46Sigma ∈ ex46Omega.couplings ex46Omega' := by
  rw [FiniteProbMeasure.mem_couplings_iff, ex46Sigma, finsetConvexComb_pure_map,
    finsetConvexComb_pure_map, ex46Omega, ex46Omega']
  exact ⟨finsetConvexComb_pure_eq_of_fibers _ _ _ _ _ _ _ _ ![0, 0, 0, 1, 1]
      (fun i ↦ by fin_cases i <;> rfl)
      (fun j ↦ by fin_cases j <;> simp [Fin.sum_univ_five] <;> norm_num),
    finsetConvexComb_pure_eq_of_fibers _ _ _ _ _ _ _ _ ![0, 1, 2, 1, 2]
      (fun i ↦ by fin_cases i <;> rfl)
      (fun j ↦ by fin_cases j <;> simp [Fin.sum_univ_five] <;> norm_num)⟩

/-- Expected distance under `ex46Sigma` also equals $1 / 2$. -/
theorem ex46Sigma_expect_dist : ex46Sigma.integral (fun r ↦ dist r.1 r.2) = 1 / 2 := by
  rw [ex46Sigma, finsetConvexComb_pure_expect, Fin.sum_univ_five]
  simp [Nat.dist_eq]; norm_num

/-- `ex46Sigma` belongs to $\mathcal{D}[8](\mathbb{N} \times \mathbb{N})$. -/
theorem ex46Sigma_mem_range_flrn_eight :
    ex46Sigma ∈ Set.range (flrn (K := 8) (X := ℕ × ℕ)) := by
  refine ⟨(KantorovichSym.replicate 4 (1, 1)).add
    ((KantorovichSym.replicate 1 (1, 2)).add
      ((KantorovichSym.replicate 1 (1, 3)).add
        ((KantorovichSym.replicate 1 (2, 2)).add (KantorovichSym.replicate 1 (2, 3))))), ?_⟩
  ext p; rw [flrn_apply, ex46Sigma, finsetConvexComb_pure_apply, Fin.sum_univ_five]
  by_cases hp1 : p = (1, 1)
  · subst hp1; simp; norm_num
  · by_cases hp2 : p = (1, 2)
    · subst hp2; simp
    · by_cases hp3 : p = (1, 3)
      · subst hp3; simp
      · by_cases hp4 : p = (2, 2)
        · subst hp4; simp
        · by_cases hp5 : p = (2, 3)
          · subst hp5; simp
          · simp [hp1, hp2, hp3, hp4, hp5,
              Ne.symm hp1, Ne.symm hp2, Ne.symm hp3, Ne.symm hp4, Ne.symm hp5]

/-- `ex46Sigma` does not belong to $\mathcal{D}[4](\mathbb{N} \times \mathbb{N})$. -/
theorem ex46Sigma_notMem_range_flrn_four :
    ex46Sigma ∉ Set.range (flrn (K := 4) (X := ℕ × ℕ)) := by
  rintro ⟨ψ, hψ⟩
  have heval : (flrn ψ).toFun (1, 2) = ex46Sigma.toFun (1, 2) := by rw [hψ]
  rw [flrn_apply, ex46Sigma, finsetConvexComb_pure_apply, Fin.sum_univ_five] at heval
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Prod.mk.injEq] at heval
  have hnat : ((2 * ψ.count (1, 2) : ℕ) : ℝ) = (1 : ℕ) := by push_cast; norm_num at heval; linarith
  exact absurd (Nat.cast_injective hnat) (by omega)

/-! ### Section 6, first example: Multiset Kantorovich metric and sequence alignment -/

/-- Size-4 multiset $\varphi = 3|1\rangle + 1|2\rangle$ on $\mathbb{N}$. -/
def ex62Phi : KantorovichSym 4 ℕ :=
  (KantorovichSym.replicate 3 1).add (KantorovichSym.replicate 1 2)
/-- Size-4 multiset $\varphi' = 2|1\rangle + 1|2\rangle + 1|3\rangle$ on $\mathbb{N}$. -/
def ex62Phi' : KantorovichSym 4 ℕ :=
  (KantorovichSym.replicate 2 1).add
    ((KantorovichSym.replicate 1 2).add (KantorovichSym.replicate 1 3))
/-- Optimal size-4 multiset coupling $\tau = 2|1, 1\rangle + 1|1, 2\rangle + 1|2, 3\rangle$. -/
def ex62Tau : KantorovichSym 4 (ℕ × ℕ) :=
  (KantorovichSym.replicate 2 (1, 1)).add
    ((KantorovichSym.replicate 1 (1, 2)).add (KantorovichSym.replicate 1 (2, 3)))
/-- Aligned sequence $u = (1, 1, 1, 2)$ accumulating to `ex62Phi`. -/
def ex62U : Fin 4 → ℕ := ![1, 1, 1, 2]
/-- Aligned sequence $v = (1, 1, 2, 3)$ accumulating to `ex62Phi'`. -/
def ex62V : Fin 4 → ℕ := ![1, 1, 2, 3]

/-- Multinomial fiber count $(\varphi) = 4! / (3! \cdot 1!) = 4$ for `ex62Phi`. -/
theorem ex62Phi_coefm : ex62Phi.coefm = 4 := by
  rw [KantorovichSym.coefm_def]; simp [ex62Phi, Nat.factorial]

/-- Multinomial fiber count $(\varphi') = 4! / (2! \cdot 1! \cdot 1!) = 12$ for `ex62Phi'`. -/
theorem ex62Phi'_coefm : ex62Phi'.coefm = 12 := by
  rw [KantorovichSym.coefm_def]; simp [ex62Phi', Nat.factorial]

/-- `ex62Tau` decouples to `(ex62Phi, ex62Phi')`. -/
theorem dcplPair_ex62Tau : dcplPair ex62Tau = (ex62Phi, ex62Phi') := by
  rw [dcplPair_def]
  exact Prod.ext
    (KantorovichSym.ext_count fun x ↦ by simp [ex62Tau, ex62Phi]; split_ifs <;> simp_all)
    (KantorovichSym.ext_count fun x ↦ by simp [ex62Tau, ex62Phi'])

/-- Expected pairwise distance under `flrn ex62Tau` equals $1 / 2$. -/
theorem expect_flrn_ex62Tau : (flrn ex62Tau).integral (fun r ↦ dist r.1 r.2) = 1 / 2 := by
  rw [FiniteProbMeasure.integral_eq_sum_support, supp_flrn]
  simp [ex62Tau, Nat.dist_eq]; norm_num

/-- Accumulating `ex62U` yields `ex62Phi`. -/
theorem acc_ex62U : acc 4 (WithLp.toLp 1 ex62U) = ex62Phi :=
  KantorovichSym.ext_count fun x ↦ by
    rw [count_acc_toLp, Fin.sum_univ_four]; simp [ex62U, ex62Phi, eq_comm]; split_ifs <;> simp_all

/-- Accumulating `ex62V` yields `ex62Phi'`. -/
theorem acc_ex62V : acc 4 (WithLp.toLp 1 ex62V) = ex62Phi' :=
  KantorovichSym.ext_count fun x ↦ by
    rw [count_acc_toLp, Fin.sum_univ_four]; simp [ex62V, ex62Phi', eq_comm]; split_ifs <;> simp_all

/-- Zipping `ex62U` and `ex62V` and accumulating recovers `ex62Tau`. -/
theorem acc_zipProd_ex62UV :
    acc 4 (zipProd (WithLp.toLp 1 ex62U) (WithLp.toLp 1 ex62V)) = ex62Tau :=
  KantorovichSym.ext_count fun p ↦ by
    rw [count_acc, Finset.card_filter, Fin.sum_univ_four]
    simp [ex62U, ex62V, ex62Tau, eq_comm]; split_ifs <;> simp_all

/-- Normalized $\ell^1$-sequence distance $\frac{1}{4} d_{\mathbb{N}^4}(u, v) = 1 / 2$. -/
theorem dist_ex62UV_div_four :
    dist (WithLp.toLp 1 ex62U) (WithLp.toLp 1 ex62V) / 4 = 1 / 2 := by
  rw [productMetricEqn_piLp, Fin.sum_univ_four]; simp [ex62U, ex62V, Nat.dist_eq]; norm_num

/-- The multiset Kantorovich distance between `ex62Phi` and `ex62Phi'` is $1 / 2$. -/
theorem dist_ex62Phi : dist ex62Phi ex62Phi' = 1 / 2 :=
  dist_sym_eq_of_aligned_and_lipschitz ex62U ex62V lipschitzWith_one_natCast
    (fun x ↦ by rw [Fin.sum_univ_four]; simp [ex62U, ex62Phi, eq_comm]; split_ifs <;> simp_all)
    (fun x ↦ by rw [Fin.sum_univ_four]; simp [ex62V, ex62Phi', eq_comm]; split_ifs <;> simp_all)
    (by simp [Fin.sum_univ_four, ex62U, ex62V, Nat.dist_eq]; norm_num)
    (by simp [Fin.sum_univ_four, ex62U, ex62V]; norm_num)

/-! ### Section 6, second example: `mzip` expected cost versus Kantorovich distance -/

/-- Size-5 multiset $\varphi = 3|1\rangle + 2|3\rangle$ on $\mathbb{N}$. -/
def ex65Phi : KantorovichSym 5 ℕ :=
  (KantorovichSym.replicate 3 1).add (KantorovichSym.replicate 2 3)
/-- Size-5 multiset $\varphi' = 1|1\rangle + 3|2\rangle + 1|3\rangle$ on $\mathbb{N}$. -/
def ex65Phi' : KantorovichSym 5 ℕ :=
  (KantorovichSym.replicate 1 1).add
    ((KantorovichSym.replicate 3 2).add (KantorovichSym.replicate 1 3))
/-- First coupling multiset $2|1, 2\rangle + 1|1, 3\rangle + 1|3, 1\rangle + 1|3, 2\rangle$. -/
def ex65Tau₁ : KantorovichSym 5 (ℕ × ℕ) :=
  (KantorovichSym.replicate 2 (1, 2)).add ((KantorovichSym.replicate 1 (1, 3)).add
    ((KantorovichSym.replicate 1 (3, 1)).add (KantorovichSym.replicate 1 (3, 2))))
/-- Second coupling multiset $1|1, 1\rangle + 1|1, 2\rangle + 1|1, 3\rangle + 2|3, 2\rangle$. -/
def ex65Tau₂ : KantorovichSym 5 (ℕ × ℕ) :=
  (KantorovichSym.replicate 1 (1, 1)).add ((KantorovichSym.replicate 1 (1, 2)).add
    ((KantorovichSym.replicate 1 (1, 3)).add (KantorovichSym.replicate 2 (3, 2))))
/-- Third coupling multiset $3|1, 2\rangle + 1|3, 1\rangle + 1|3, 3\rangle$. -/
def ex65Tau₃ : KantorovichSym 5 (ℕ × ℕ) :=
  (KantorovichSym.replicate 3 (1, 2)).add
    ((KantorovichSym.replicate 1 (3, 1)).add (KantorovichSym.replicate 1 (3, 3)))
/-- Fourth coupling multiset $1|1, 1\rangle + 2|1, 2\rangle + 1|3, 2\rangle + 1|3, 3\rangle$. -/
def ex65Tau₄ : KantorovichSym 5 (ℕ × ℕ) :=
  (KantorovichSym.replicate 1 (1, 1)).add ((KantorovichSym.replicate 2 (1, 2)).add
    ((KantorovichSym.replicate 1 (3, 2)).add (KantorovichSym.replicate 1 (3, 3))))

private lemma injective_ex65Tau :
    Function.Injective (![ex65Tau₁, ex65Tau₂, ex65Tau₃, ex65Tau₄] :
      Fin 4 → KantorovichSym 5 (ℕ × ℕ)) :=
  injective_of_map_eq (fun τ ↦ (τ.count (1, 1), τ.count (1, 2)))
    (h := ![(0, 2), (1, 1), (0, 3), (1, 2)])
    (fun i ↦ by fin_cases i <;> simp [ex65Tau₁, ex65Tau₂, ex65Tau₃, ex65Tau₄]) (by decide)

/-- `mzip ex65Phi ex65Phi'` assigns probabilities $3 / 10$, $3 / 10$, $1 / 10$, and $3 / 10$ to
`ex65Tau₁`, `ex65Tau₂`, `ex65Tau₃`, and `ex65Tau₄`. -/
theorem mzip_ex65_eval :
    (mzip ex65Phi ex65Phi').toFun ex65Tau₁ = 3 / 10 ∧
    (mzip ex65Phi ex65Phi').toFun ex65Tau₂ = 3 / 10 ∧
    (mzip ex65Phi ex65Phi').toFun ex65Tau₃ = 1 / 10 ∧
    (mzip ex65Phi ex65Phi').toFun ex65Tau₄ = 3 / 10 := by
  have hcφ : ex65Phi.coefm = 10 := by
    rw [KantorovichSym.coefm_def]; simp [ex65Phi, Nat.factorial]
  have hcφ' : ex65Phi'.coefm = 20 := by
    rw [KantorovichSym.coefm_def]; simp [ex65Phi', Nat.factorial]
  have hm : ∀ (τ : KantorovichSym 5 (ℕ × ℕ)) (c : ℕ) (w : ℝ),
      dcplPair τ = (ex65Phi, ex65Phi') → τ.coefm = c →
      (c : ℝ) / (10 * 20) = w → (mzip ex65Phi ex65Phi').toFun τ = w := fun τ c w hd hc hw ↦ by
    rw [mzip_apply, ite_eq_left_iff.2 fun h ↦ absurd hd h, hc, hcφ, hcφ']
    push_cast; exact hw
  refine ⟨hm ex65Tau₁ 60 _ ?_ ?_ (by norm_num), hm ex65Tau₂ 60 _ ?_ ?_ (by norm_num),
    hm ex65Tau₃ 20 _ ?_ ?_ (by norm_num), hm ex65Tau₄ 60 _ ?_ ?_ (by norm_num)⟩
  · rw [dcplPair_def]; exact Prod.ext
      (KantorovichSym.ext_count fun x ↦ by simp [ex65Tau₁, ex65Phi]; split_ifs <;> simp_all)
      (KantorovichSym.ext_count fun x ↦ by simp [ex65Tau₁, ex65Phi']; split_ifs <;> simp_all)
  · rw [KantorovichSym.coefm_def]; simp [ex65Tau₁, Nat.factorial]
  · rw [dcplPair_def]; exact Prod.ext
      (KantorovichSym.ext_count fun x ↦ by simp [ex65Tau₂, ex65Phi]; split_ifs <;> simp_all)
      (KantorovichSym.ext_count fun x ↦ by simp [ex65Tau₂, ex65Phi']; split_ifs <;> simp_all)
  · rw [KantorovichSym.coefm_def]; simp [ex65Tau₂, Nat.factorial]
  · rw [dcplPair_def]; exact Prod.ext
      (KantorovichSym.ext_count fun x ↦ by simp [ex65Tau₃, ex65Phi]; split_ifs <;> simp_all)
      (KantorovichSym.ext_count fun x ↦ by simp [ex65Tau₃, ex65Phi']; split_ifs <;> simp_all)
  · rw [KantorovichSym.coefm_def]; simp [ex65Tau₃, Nat.factorial]
  · rw [dcplPair_def]; exact Prod.ext
      (KantorovichSym.ext_count fun x ↦ by simp [ex65Tau₄, ex65Phi]; split_ifs <;> simp_all)
      (KantorovichSym.ext_count fun x ↦ by simp [ex65Tau₄, ex65Phi']; split_ifs <;> simp_all)
  · rw [KantorovichSym.coefm_def]; simp [ex65Tau₄, Nat.factorial]

/-- Every multiset outside `{ex65Tau₁, ex65Tau₂, ex65Tau₃, ex65Tau₄}` receives mass $0$ under
`mzip ex65Phi ex65Phi'`. -/
theorem mzip_ex65_eq_zero_of_ne {τ : KantorovichSym 5 (ℕ × ℕ)}
    (h₁ : τ ≠ ex65Tau₁) (h₂ : τ ≠ ex65Tau₂) (h₃ : τ ≠ ex65Tau₃) (h₄ : τ ≠ ex65Tau₄) :
    (mzip ex65Phi ex65Phi').toFun τ = 0 := by
  refine apply_eq_zero_of_injective_of_sum_eq_one _ _ injective_ex65Tau ?_
    fun i ↦ by fin_cases i <;> assumption
  rw [Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    mzip_ex65_eval.1, mzip_ex65_eval.2.1, mzip_ex65_eval.2.2.1, mzip_ex65_eval.2.2.2]
  norm_num

/-- Normalized multiset Kantorovich distance $d(\varphi, \varphi') = 3 / 5$ for `ex65Phi` and
`ex65Phi'`. -/
theorem dist_ex65Phi : dist ex65Phi ex65Phi' = 3 / 5 :=
  dist_sym_eq_of_aligned_and_lipschitz ![1, 1, 1, 3, 3] ![1, 2, 2, 2, 3]
    (lipschitzWith_one_dist_right 2)
    (fun x ↦ by rw [Fin.sum_univ_five]; simp [ex65Phi, eq_comm]; split_ifs <;> simp_all)
    (fun x ↦ by rw [Fin.sum_univ_five]; simp [ex65Phi', eq_comm]; split_ifs <;> simp_all)
    (by simp [Fin.sum_univ_five, Nat.dist_eq]; norm_num)
    (by simp [Fin.sum_univ_five, Nat.dist_eq]; norm_num)

/-- Under the $1 / K$ normalized multiset Kantorovich metric ($K = 5$), $d(\varphi, \varphi') \ne
3$. -/
theorem dist_ex65Phi_ne_three : dist ex65Phi ex65Phi' ≠ 3 := by rw [dist_ex65Phi]; norm_num

/-- Expected normalized coupling cost under `mzip ex65Phi ex65Phi'` equals $1$. -/
theorem expect_mzip_ex65_flrn_dist :
    (mzip ex65Phi ex65Phi').integral (fun τ ↦ (flrn τ).integral (fun p ↦ dist p.1 p.2)) = 1 := by
  let pts : Fin 4 → KantorovichSym 5 (ℕ × ℕ) := ![ex65Tau₁, ex65Tau₂, ex65Tau₃, ex65Tau₄]
  let w : Fin 4 → ℝ := ![3 / 10, 3 / 10, 1 / 10, 3 / 10]
  rw [expect_of_injective_of_sum_eq_one (mzip ex65Phi ex65Phi') w pts injective_ex65Tau
    (by simp [w, Fin.sum_univ_four]; norm_num)
    (fun i ↦ by
      fin_cases i
      · exact mzip_ex65_eval.1
      · exact mzip_ex65_eval.2.1
      · exact mzip_ex65_eval.2.2.1
      · exact mzip_ex65_eval.2.2.2), Fin.sum_univ_four]
  have hc₁ : (flrn ex65Tau₁).integral (fun p ↦ dist p.1 p.2) = 7 / 5 := by
    rw [FiniteProbMeasure.integral_eq_sum_support, supp_flrn]
    simp [ex65Tau₁, Nat.dist_eq]; norm_num
  have hc₂ : (flrn ex65Tau₂).integral (fun p ↦ dist p.1 p.2) = 1 := by
    rw [FiniteProbMeasure.integral_eq_sum_support, supp_flrn]
    simp [ex65Tau₂, Nat.dist_eq]; norm_num
  have hc₃ : (flrn ex65Tau₃).integral (fun p ↦ dist p.1 p.2) = 1 := by
    rw [FiniteProbMeasure.integral_eq_sum_support, supp_flrn]
    simp [ex65Tau₃, Nat.dist_eq]; norm_num
  have hc₄ : (flrn ex65Tau₄).integral (fun p ↦ dist p.1 p.2) = 3 / 5 := by
    rw [FiniteProbMeasure.integral_eq_sum_support, supp_flrn]
    simp [ex65Tau₄, Nat.dist_eq]; norm_num
  simp only [w, pts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    hc₁, hc₂, hc₃, hc₄]; norm_num

/-- Expected normalized coupling cost under `mzip` strictly differs from `dist ex65Phi ex65Phi'`. -/
theorem expect_mzip_ex65_flrn_dist_ne_dist :
    (mzip ex65Phi ex65Phi').integral (fun τ ↦ (flrn τ).integral (fun p ↦ dist p.1 p.2)) ≠
      dist ex65Phi ex65Phi' := by
  rw [expect_mzip_ex65_flrn_dist, dist_ex65Phi]; norm_num

/-- Unnormalized multiset coupling sum $\sum_{p \in \mathrm{supp}(\tau)} \tau(p) \cdot
d_{\mathbb{N}}(p_1, p_2)$ on `KantorovichSym 5 (ℕ × ℕ)`. -/
noncomputable def ex65UnnormCost (τ : KantorovichSym 5 (ℕ × ℕ)) : ℝ :=
  ∑ p ∈ τ.supp, (τ.count p : ℝ) * dist p.1 p.2

/-- Unnormalized coupling sums of `ex65Tau₁`, `ex65Tau₂`, `ex65Tau₃`, and `ex65Tau₄` are
$7, 5, 5, 3$. -/
theorem ex65UnnormCost_eval :
    ex65UnnormCost ex65Tau₁ = 7 ∧ ex65UnnormCost ex65Tau₂ = 5 ∧
    ex65UnnormCost ex65Tau₃ = 5 ∧ ex65UnnormCost ex65Tau₄ = 3 :=
  ⟨by rw [ex65UnnormCost]; simp [ex65Tau₁, Nat.dist_eq]; norm_num,
   by rw [ex65UnnormCost]; simp [ex65Tau₂, Nat.dist_eq]; norm_num,
   by rw [ex65UnnormCost]; simp [ex65Tau₃, Nat.dist_eq]; norm_num,
   by rw [ex65UnnormCost]; simp [ex65Tau₄, Nat.dist_eq]; norm_num⟩

/-- Expected unnormalized coupling sum under `mzip ex65Phi ex65Phi'` equals $5$. -/
theorem expect_mzip_ex65_unnormCost : (mzip ex65Phi ex65Phi').integral ex65UnnormCost = 5 := by
  let pts : Fin 4 → KantorovichSym 5 (ℕ × ℕ) := ![ex65Tau₁, ex65Tau₂, ex65Tau₃, ex65Tau₄]
  let w : Fin 4 → ℝ := ![3 / 10, 3 / 10, 1 / 10, 3 / 10]
  rw [expect_of_injective_of_sum_eq_one (mzip ex65Phi ex65Phi') w pts injective_ex65Tau
    (by simp [w, Fin.sum_univ_four]; norm_num)
    (fun i ↦ by
      fin_cases i
      · exact mzip_ex65_eval.1
      · exact mzip_ex65_eval.2.1
      · exact mzip_ex65_eval.2.2.1
      · exact mzip_ex65_eval.2.2.2), Fin.sum_univ_four]
  simp only [w, pts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    ex65UnnormCost_eval.1, ex65UnnormCost_eval.2.1, ex65UnnormCost_eval.2.2.1,
    ex65UnnormCost_eval.2.2.2]; norm_num

/-- Unnormalized minimal coupling sum $5 \cdot d(\varphi, \varphi') = 3$. -/
theorem five_mul_dist_ex65Phi : 5 * dist ex65Phi ex65Phi' = 3 := by rw [dist_ex65Phi]; norm_num

/-- Expected unnormalized `mzip` sum ($5$) differs from $5 \cdot d(\varphi, \varphi') = 3$. -/
theorem expect_mzip_ex65_unnormCost_ne_five_mul_dist :
    (mzip ex65Phi ex65Phi').integral ex65UnnormCost ≠ 5 * dist ex65Phi ex65Phi' := by
  rw [expect_mzip_ex65_unnormCost, five_mul_dist_ex65Phi]; norm_num

/-! ### Section 7: Kantorovich-over-Kantorovich multinomial isometry example -/

/-- Distribution $\omega = \frac{1}{3}|0\rangle + \frac{2}{3}|2\rangle$ on $\mathbb{N}$. -/
noncomputable def ex71Omega : FiniteProbMeasure ℕ :=
  FiniteProbMeasure.finsetConvexComb Finset.univ ![1 / 3, 2 / 3]
    (fun i ↦ FiniteProbMeasure.dirac (![0, 2] i))
    (by intro i _; fin_cases i <;> norm_num) (by simp [Fin.sum_univ_two]; norm_num)

/-- Distribution $\omega' = \frac{1}{2}|1\rangle + \frac{1}{2}|2\rangle$ on $\mathbb{N}$. -/
noncomputable def ex71Omega' : FiniteProbMeasure ℕ :=
  FiniteProbMeasure.finsetConvexComb Finset.univ ![1 / 2, 1 / 2]
    (fun i ↦ FiniteProbMeasure.dirac (![1, 2] i))
    (by intro i _; fin_cases i <;> norm_num) (by simp [Fin.sum_univ_two]; norm_num)

/-- The Kantorovich distance between `ex71Omega` and `ex71Omega'` is $1 / 2$. -/
theorem dist_ex71Omega : dist ex71Omega ex71Omega' = 1 / 2 := by
  refine le_antisymm ?_ ?_
  · let π : FiniteProbMeasure (ℕ × ℕ) :=
      FiniteProbMeasure.finsetConvexComb Finset.univ ![1 / 3, 1 / 6, 1 / 2]
        (fun i ↦ FiniteProbMeasure.dirac (![(0, 1), (2, 1), (2, 2)] i))
        (by intro i _; fin_cases i <;> norm_num) (by simp [Fin.sum_univ_three]; norm_num)
    have hπ : π ∈ ex71Omega.couplings ex71Omega' := by
      rw [FiniteProbMeasure.mem_couplings_iff, finsetConvexComb_pure_map,
        finsetConvexComb_pure_map, ex71Omega, ex71Omega']
      exact ⟨finsetConvexComb_pure_eq_of_fibers _ _ _ _ _ _ _ _ ![0, 1, 1]
          (fun i ↦ by fin_cases i <;> rfl)
          (fun j ↦ by fin_cases j <;> simp [Fin.sum_univ_three]; norm_num),
        finsetConvexComb_pure_eq_of_fibers _ _ _ _ _ _ _ _ ![0, 0, 1]
          (fun i ↦ by fin_cases i <;> rfl)
          (fun j ↦ by fin_cases j <;> simp [Fin.sum_univ_three]; norm_num)⟩
    refine (FiniteProbMeasure.dist_le_of_mem_couplings hπ).trans_eq ?_
    rw [finsetConvexComb_pure_expect, Fin.sum_univ_three]; simp [Nat.dist_eq]; norm_num
  · have hle := FiniteProbMeasure.abs_integral_sub_le_dist ex71Omega ex71Omega'
      (lipschitzWith_one_dist_right 1)
    have h₁ : ex71Omega.integral (fun x : ℕ ↦ dist x 1) = 1 := by
      rw [ex71Omega, finsetConvexComb_pure_expect, Fin.sum_univ_two]; simp [Nat.dist_eq]; norm_num
    have h₂ : ex71Omega'.integral (fun x : ℕ ↦ dist x 1) = 1 / 2 := by
      rw [ex71Omega', finsetConvexComb_pure_expect, Fin.sum_univ_two]; simp [Nat.dist_eq]; norm_num
    rw [h₁, h₂] at hle; norm_num at hle; exact hle

/-- Size-3 multiset $\varphi_1 = 3|0\rangle$. -/
def ex71Phi₁ : KantorovichSym 3 ℕ := KantorovichSym.replicate 3 0
/-- Size-3 multiset $\varphi_2 = 2|0\rangle + 1|1\rangle$. -/
def ex71Phi₂ : KantorovichSym 3 ℕ :=
  (KantorovichSym.replicate 2 0).add (KantorovichSym.replicate 1 1)
/-- Size-3 multiset $\varphi_3 = 1|0\rangle + 2|1\rangle$. -/
def ex71Phi₃ : KantorovichSym 3 ℕ :=
  (KantorovichSym.replicate 1 0).add (KantorovichSym.replicate 2 1)
/-- Size-3 multiset $\varphi_4 = 3|1\rangle$. -/
def ex71Phi₄ : KantorovichSym 3 ℕ := KantorovichSym.replicate 3 1
/-- Size-3 multiset $\varphi_5 = 2|0\rangle + 1|2\rangle$. -/
def ex71Phi₅ : KantorovichSym 3 ℕ :=
  (KantorovichSym.replicate 2 0).add (KantorovichSym.replicate 1 2)
/-- Size-3 multiset $\varphi_6 = 1|0\rangle + 1|1\rangle + 1|2\rangle$. -/
def ex71Phi₆ : KantorovichSym 3 ℕ :=
  (KantorovichSym.replicate 1 0).add
    ((KantorovichSym.replicate 1 1).add (KantorovichSym.replicate 1 2))
/-- Size-3 multiset $\varphi_7 = 2|1\rangle + 1|2\rangle$. -/
def ex71Phi₇ : KantorovichSym 3 ℕ :=
  (KantorovichSym.replicate 2 1).add (KantorovichSym.replicate 1 2)
/-- Size-3 multiset $\varphi_8 = 1|0\rangle + 2|2\rangle$. -/
def ex71Phi₈ : KantorovichSym 3 ℕ :=
  (KantorovichSym.replicate 1 0).add (KantorovichSym.replicate 2 2)
/-- Size-3 multiset $\varphi_9 = 1|1\rangle + 2|2\rangle$. -/
def ex71Phi₉ : KantorovichSym 3 ℕ :=
  (KantorovichSym.replicate 1 1).add (KantorovichSym.replicate 2 2)
/-- Size-3 multiset $\varphi_{10} = 3|2\rangle$. -/
def ex71Phi₁₀ : KantorovichSym 3 ℕ := KantorovichSym.replicate 3 2

/-- Multinomial draw weights of `multinomial 3 ex71Omega`: $1 / 27$, $2 / 9$, $4 / 9$, $8 / 27$ on
$\varphi_1, \varphi_5, \varphi_8, \varphi_{10}$. -/
theorem multinomial_ex71Omega_eval :
    (multinomial 3 ex71Omega).toFun ex71Phi₁ = 1 / 27 ∧
    (multinomial 3 ex71Omega).toFun ex71Phi₅ = 2 / 9 ∧
    (multinomial 3 ex71Omega).toFun ex71Phi₈ = 4 / 9 ∧
    (multinomial 3 ex71Omega).toFun ex71Phi₁₀ = 8 / 27 :=
  ⟨by rw [multinomial_apply, KantorovichSym.coefm_def, ex71Omega]
      simp [ex71Phi₁, Fin.sum_univ_two, Nat.factorial]; norm_num,
   by rw [multinomial_apply, KantorovichSym.coefm_def, ex71Omega]
      simp [ex71Phi₅, Fin.sum_univ_two, Nat.factorial]; norm_num,
   by rw [multinomial_apply, KantorovichSym.coefm_def, ex71Omega]
      simp [ex71Phi₈, Fin.sum_univ_two, Nat.factorial]; norm_num,
   by rw [multinomial_apply, KantorovichSym.coefm_def, ex71Omega]
      simp [ex71Phi₁₀, Fin.sum_univ_two, Nat.factorial]; norm_num⟩

/-- Multinomial draw weights of `multinomial 3 ex71Omega'`: $1 / 8$, $3 / 8$, $3 / 8$, $1 / 8$ on
$\varphi_4, \varphi_7, \varphi_9, \varphi_{10}$. -/
theorem multinomial_ex71Omega'_eval :
    (multinomial 3 ex71Omega').toFun ex71Phi₄ = 1 / 8 ∧
    (multinomial 3 ex71Omega').toFun ex71Phi₇ = 3 / 8 ∧
    (multinomial 3 ex71Omega').toFun ex71Phi₉ = 3 / 8 ∧
    (multinomial 3 ex71Omega').toFun ex71Phi₁₀ = 1 / 8 :=
  ⟨by rw [multinomial_apply, KantorovichSym.coefm_def, ex71Omega']
      simp [ex71Phi₄, Fin.sum_univ_two, Nat.factorial]; norm_num,
   by rw [multinomial_apply, KantorovichSym.coefm_def, ex71Omega']
      simp [ex71Phi₇, Fin.sum_univ_two, Nat.factorial]; norm_num,
   by rw [multinomial_apply, KantorovichSym.coefm_def, ex71Omega']
      simp [ex71Phi₉, Fin.sum_univ_two, Nat.factorial]; norm_num,
   by rw [multinomial_apply, KantorovichSym.coefm_def, ex71Omega']
      simp [ex71Phi₁₀, Fin.sum_univ_two, Nat.factorial]; norm_num⟩

/-- The seven pairwise multiset distances $1, 1, 0, 2 / 3, 2 / 3, 1 / 3, 2 / 3$ appearing in the
support of `ex71Tau`. -/
theorem dist_ex71Phi_pairs :
    dist ex71Phi₁ ex71Phi₄ = 1 ∧
    dist ex71Phi₅ ex71Phi₄ = 1 ∧
    dist ex71Phi₁₀ ex71Phi₁₀ = 0 ∧
    dist ex71Phi₅ ex71Phi₇ = 2 / 3 ∧
    dist ex71Phi₈ ex71Phi₇ = 2 / 3 ∧
    dist ex71Phi₈ ex71Phi₉ = 1 / 3 ∧
    dist ex71Phi₁₀ ex71Phi₇ = 2 / 3 :=
  ⟨dist_sym_eq_of_aligned_and_lipschitz ![0, 0, 0] ![1, 1, 1] lipschitzWith_one_natCast
      (fun x ↦ by rw [Fin.sum_univ_three]; simp [ex71Phi₁, eq_comm]; split_ifs <;> simp_all)
      (fun x ↦ by rw [Fin.sum_univ_three]; simp [ex71Phi₄, eq_comm]; split_ifs <;> simp_all)
      (by simp [Fin.sum_univ_three, Nat.dist_eq]; norm_num)
      (by simp [Fin.sum_univ_three]; norm_num),
   dist_sym_eq_of_aligned_and_lipschitz ![0, 0, 2] ![1, 1, 1] (lipschitzWith_one_dist_right 1)
      (fun x ↦ by rw [Fin.sum_univ_three]; simp [ex71Phi₅, eq_comm]; split_ifs <;> simp_all)
      (fun x ↦ by rw [Fin.sum_univ_three]; simp [ex71Phi₄, eq_comm]; split_ifs <;> simp_all)
      (by simp [Fin.sum_univ_three, Nat.dist_eq]; norm_num)
      (by simp [Fin.sum_univ_three, Nat.dist_eq]; norm_num),
   dist_self _,
   dist_sym_eq_of_aligned_and_lipschitz ![0, 0, 2] ![1, 1, 2] lipschitzWith_one_natCast
      (fun x ↦ by rw [Fin.sum_univ_three]; simp [ex71Phi₅, eq_comm]; split_ifs <;> simp_all)
      (fun x ↦ by rw [Fin.sum_univ_three]; simp [ex71Phi₇, eq_comm]; split_ifs <;> simp_all)
      (by simp [Fin.sum_univ_three, Nat.dist_eq]; norm_num)
      (by simp [Fin.sum_univ_three]; norm_num),
   dist_sym_eq_of_aligned_and_lipschitz ![0, 2, 2] ![1, 1, 2] (lipschitzWith_one_dist_right 1)
      (fun x ↦ by rw [Fin.sum_univ_three]; simp [ex71Phi₈, eq_comm]; split_ifs <;> simp_all)
      (fun x ↦ by rw [Fin.sum_univ_three]; simp [ex71Phi₇, eq_comm]; split_ifs <;> simp_all)
      (by simp [Fin.sum_univ_three, Nat.dist_eq]; norm_num)
      (by simp [Fin.sum_univ_three, Nat.dist_eq]; norm_num),
   dist_sym_eq_of_aligned_and_lipschitz ![0, 2, 2] ![1, 2, 2] lipschitzWith_one_natCast
      (fun x ↦ by rw [Fin.sum_univ_three]; simp [ex71Phi₈, eq_comm]; split_ifs <;> simp_all)
      (fun x ↦ by rw [Fin.sum_univ_three]; simp [ex71Phi₉, eq_comm]; split_ifs <;> simp_all)
      (by simp [Fin.sum_univ_three, Nat.dist_eq])
      (by simp [Fin.sum_univ_three]; norm_num),
   dist_sym_eq_of_aligned_and_lipschitz ![2, 2, 2] ![1, 1, 2] lipschitzWith_one_natCast
      (fun x ↦ by rw [Fin.sum_univ_three]; simp [ex71Phi₁₀, eq_comm]; split_ifs <;> simp_all)
      (fun x ↦ by rw [Fin.sum_univ_three]; simp [ex71Phi₇, eq_comm]; split_ifs <;> simp_all)
      (by simp [Fin.sum_univ_three, Nat.dist_eq]; norm_num)
      (by simp [Fin.sum_univ_three]; norm_num)⟩

/-- Explicit $7$-term optimal coupling $\tau$ between `multinomial 3 ex71Omega` and
`multinomial 3 ex71Omega'`. -/
noncomputable def ex71Tau : FiniteProbMeasure (KantorovichSym 3 ℕ × KantorovichSym 3 ℕ) :=
  FiniteProbMeasure.finsetConvexComb Finset.univ
    ![1 / 27, 19 / 216, 1 / 8, 29 / 216, 5 / 72, 3 / 8, 37 / 216]
    (fun i ↦ FiniteProbMeasure.dirac
      (![(ex71Phi₁, ex71Phi₄), (ex71Phi₅, ex71Phi₄), (ex71Phi₁₀, ex71Phi₁₀),
         (ex71Phi₅, ex71Phi₇), (ex71Phi₈, ex71Phi₇), (ex71Phi₈, ex71Phi₉),
         (ex71Phi₁₀, ex71Phi₇)] i))
    (by intro i _; fin_cases i <;> norm_num) (by simp [Fin.sum_univ_succ]; norm_num)

/-- `ex71Tau` is a valid coupling of `multinomial 3 ex71Omega` and `multinomial 3 ex71Omega'`. -/
theorem ex71Tau_mem_couplings :
    ex71Tau ∈ (multinomial 3 ex71Omega).couplings (multinomial 3 ex71Omega') := by
  have hinj₁ : Function.Injective
      (![ex71Phi₁, ex71Phi₅, ex71Phi₈, ex71Phi₁₀] : Fin 4 → KantorovichSym 3 ℕ) :=
    injective_of_map_eq (fun φ ↦ φ.count 0) (h := ![3, 2, 1, 0])
      (fun i ↦ by fin_cases i <;> simp [ex71Phi₁, ex71Phi₅, ex71Phi₈, ex71Phi₁₀]) (by decide)
  have hinj₂ : Function.Injective
      (![ex71Phi₄, ex71Phi₇, ex71Phi₉, ex71Phi₁₀] : Fin 4 → KantorovichSym 3 ℕ) :=
    injective_of_map_eq (fun φ ↦ φ.count 1) (h := ![3, 2, 1, 0])
      (fun i ↦ by fin_cases i <;> simp [ex71Phi₄, ex71Phi₇, ex71Phi₉, ex71Phi₁₀]) (by decide)
  have hm₁ : multinomial 3 ex71Omega =
      FiniteProbMeasure.finsetConvexComb Finset.univ ![1 / 27, 2 / 9, 4 / 9, 8 / 27]
        (fun i ↦ FiniteProbMeasure.dirac (![ex71Phi₁, ex71Phi₅, ex71Phi₈, ex71Phi₁₀] i))
        (by intro i _; fin_cases i <;> norm_num) (by simp [Fin.sum_univ_four]; norm_num) :=
    eq_finsetConvexComb_of_injective_of_sum_eq_one _ _ _ hinj₁ _ _ fun i ↦ by
      fin_cases i
      · exact multinomial_ex71Omega_eval.1
      · exact multinomial_ex71Omega_eval.2.1
      · exact multinomial_ex71Omega_eval.2.2.1
      · exact multinomial_ex71Omega_eval.2.2.2
  have hm₂ : multinomial 3 ex71Omega' =
      FiniteProbMeasure.finsetConvexComb Finset.univ ![1 / 8, 3 / 8, 3 / 8, 1 / 8]
        (fun i ↦ FiniteProbMeasure.dirac (![ex71Phi₄, ex71Phi₇, ex71Phi₉, ex71Phi₁₀] i))
        (by intro i _; fin_cases i <;> norm_num) (by simp [Fin.sum_univ_four]; norm_num) :=
    eq_finsetConvexComb_of_injective_of_sum_eq_one _ _ _ hinj₂ _ _ fun i ↦ by
      fin_cases i
      · exact multinomial_ex71Omega'_eval.1
      · exact multinomial_ex71Omega'_eval.2.1
      · exact multinomial_ex71Omega'_eval.2.2.1
      · exact multinomial_ex71Omega'_eval.2.2.2
  rw [FiniteProbMeasure.mem_couplings_iff, hm₁, hm₂, ex71Tau, finsetConvexComb_pure_map,
    finsetConvexComb_pure_map]
  exact ⟨finsetConvexComb_pure_eq_of_fibers _ _ _ _ _ _ _ _ ![0, 1, 3, 1, 2, 2, 3]
      (fun i ↦ by fin_cases i <;> rfl)
      (fun j ↦ by fin_cases j <;> simp [Fin.sum_univ_succ] <;> norm_num),
    finsetConvexComb_pure_eq_of_fibers _ _ _ _ _ _ _ _ ![0, 0, 3, 1, 1, 2, 1]
      (fun i ↦ by fin_cases i <;> rfl)
      (fun j ↦ by fin_cases j <;> simp [Fin.sum_univ_succ] <;> norm_num)⟩

/-- Expected multiset Kantorovich distance under `ex71Tau` equals $1 / 2$. -/
theorem ex71Tau_expect_dist : ex71Tau.integral (fun r ↦ dist r.1 r.2) = 1 / 2 := by
  rcases dist_ex71Phi_pairs with ⟨h₁, h₂, _, h₄, h₅, h₆, h₇⟩
  rw [ex71Tau, finsetConvexComb_pure_expect]
  simp [Fin.sum_univ_succ, h₁, h₂, h₄, h₅, h₆, h₇]; norm_num

/-- The Kantorovich distance between `multinomial 3 ex71Omega` and `multinomial 3 ex71Omega'`
is $1 / 2$. -/
theorem dist_multinomial_ex71Omega :
    dist (multinomial 3 ex71Omega) (multinomial 3 ex71Omega') = 1 / 2 := by
  rw [dist_multinomial, dist_ex71Omega]

/-- Equality of Kantorovich distances $d(\mathrm{multinomial}[3](\omega),
\mathrm{multinomial}[3](\omega')) = d(\omega, \omega')$. -/
theorem dist_multinomial_ex71Omega_eq_dist :
    dist (multinomial 3 ex71Omega) (multinomial 3 ex71Omega') = dist ex71Omega ex71Omega' :=
  dist_multinomial 3 ex71Omega ex71Omega'

/-! ### Section 9: Pólya drawing isometry example via an optimal short factor -/

/-- First urn $\upsilon_1 = 3|0\rangle + 1|10\rangle$ of size $4$ on $\mathbb{N}$. -/
def ex94Urn₁ : KantorovichSym 4 ℕ :=
  (KantorovichSym.replicate 3 0).add (KantorovichSym.replicate 1 10)
/-- Second urn $\upsilon_2 = 1|0\rangle + 2|10\rangle + 1|50\rangle$ of size $4$ on $\mathbb{N}$. -/
def ex94Urn₂ : KantorovichSym 4 ℕ :=
  (KantorovichSym.replicate 1 0).add
    ((KantorovichSym.replicate 2 10).add (KantorovichSym.replicate 1 50))

/-- The Kantorovich distance between `ex94Urn₁` and `ex94Urn₂` is $15$. -/
theorem dist_ex94Urn : dist ex94Urn₁ ex94Urn₂ = 15 :=
  dist_sym_eq_of_aligned_and_lipschitz ![0, 0, 0, 10] ![0, 10, 10, 50] lipschitzWith_one_natCast
    (fun x ↦ by rw [Fin.sum_univ_four]; simp [ex94Urn₁, eq_comm]; split_ifs <;> simp_all)
    (fun x ↦ by rw [Fin.sum_univ_four]; simp [ex94Urn₂, eq_comm]; split_ifs <;> simp_all)
    (by simp [Fin.sum_univ_four, Nat.dist_eq]; norm_num)
    (by simp [Fin.sum_univ_four]; norm_num)

/-- Size-2 draw $2|0\rangle$ on $\mathbb{N}$. -/
def ex94DrawZeroZero : KantorovichSym 2 ℕ := KantorovichSym.replicate 2 0
/-- Size-2 draw $1|0\rangle + 1|10\rangle$ on $\mathbb{N}$. -/
def ex94DrawZeroTen : KantorovichSym 2 ℕ :=
  (KantorovichSym.replicate 1 0).add (KantorovichSym.replicate 1 10)
/-- Size-2 draw $2|10\rangle$ on $\mathbb{N}$. -/
def ex94DrawTenTen : KantorovichSym 2 ℕ := KantorovichSym.replicate 2 10
/-- Size-2 draw $1|0\rangle + 1|50\rangle$ on $\mathbb{N}$. -/
def ex94DrawZeroFifty : KantorovichSym 2 ℕ :=
  (KantorovichSym.replicate 1 0).add (KantorovichSym.replicate 1 50)
/-- Size-2 draw $1|10\rangle + 1|50\rangle$ on $\mathbb{N}$. -/
def ex94DrawTenFifty : KantorovichSym 2 ℕ :=
  (KantorovichSym.replicate 1 10).add (KantorovichSym.replicate 1 50)
/-- Size-2 draw $2|50\rangle$ on $\mathbb{N}$. -/
def ex94DrawFiftyFifty : KantorovichSym 2 ℕ := KantorovichSym.replicate 2 50

/-- Pólya draw probabilities of `polya 2 ex94Urn₁`: $3 / 5$, $3 / 10$, and $1 / 10$ on
$2|0\rangle$, $1|0\rangle + 1|10\rangle$, and $2|10\rangle$. -/
theorem polya_ex94Urn₁_eval :
    (polya 2 ex94Urn₁).toFun ex94DrawZeroZero = 3 / 5 ∧
    (polya 2 ex94Urn₁).toFun ex94DrawZeroTen = 3 / 10 ∧
    (polya 2 ex94Urn₁).toFun ex94DrawTenTen = 1 / 10 :=
  ⟨by rw [polya_apply_of_supp_subset fun x hx ↦ by simp [ex94DrawZeroZero, ex94Urn₁] at hx ⊢; tauto]
      simp [ex94Urn₁, ex94DrawZeroZero, Nat.multichoose_eq, Nat.choose]; norm_num,
   by rw [polya_apply_of_supp_subset fun x hx ↦ by simp [ex94DrawZeroTen, ex94Urn₁] at hx ⊢; tauto]
      simp [ex94Urn₁, ex94DrawZeroTen, Nat.multichoose_eq, Nat.choose],
   by rw [polya_apply_of_supp_subset fun x hx ↦ by simp [ex94DrawTenTen, ex94Urn₁] at hx ⊢; tauto]
      simp [ex94Urn₁, ex94DrawTenTen, Nat.multichoose_eq, Nat.choose]⟩

/-- Pólya draw probabilities of `polya 2 ex94Urn₂`: $1 / 10$, $1 / 5$, $3 / 10$, $1 / 10$,
$1 / 5$, and $1 / 10$ on the six size-2 draws over $\{0, 10, 50\}$. -/
theorem polya_ex94Urn₂_eval :
    (polya 2 ex94Urn₂).toFun ex94DrawZeroZero = 1 / 10 ∧
    (polya 2 ex94Urn₂).toFun ex94DrawZeroTen = 1 / 5 ∧
    (polya 2 ex94Urn₂).toFun ex94DrawTenTen = 3 / 10 ∧
    (polya 2 ex94Urn₂).toFun ex94DrawZeroFifty = 1 / 10 ∧
    (polya 2 ex94Urn₂).toFun ex94DrawTenFifty = 1 / 5 ∧
    (polya 2 ex94Urn₂).toFun ex94DrawFiftyFifty = 1 / 10 :=
  ⟨by rw [polya_apply_of_supp_subset fun x hx ↦ by simp [ex94DrawZeroZero, ex94Urn₂] at hx ⊢; tauto]
      simp [ex94Urn₂, ex94DrawZeroZero, Nat.multichoose_eq, Nat.choose],
   by rw [polya_apply_of_supp_subset fun x hx ↦ by simp [ex94DrawZeroTen, ex94Urn₂] at hx ⊢; tauto]
      simp [ex94Urn₂, ex94DrawZeroTen, Nat.multichoose_eq, Nat.choose]; norm_num,
   by rw [polya_apply_of_supp_subset fun x hx ↦ by simp [ex94DrawTenTen, ex94Urn₂] at hx ⊢; tauto]
      simp [ex94Urn₂, ex94DrawTenTen, Nat.multichoose_eq, Nat.choose],
   by rw [polya_apply_of_supp_subset fun x hx ↦ by
        simp [ex94DrawZeroFifty, ex94Urn₂] at hx ⊢; tauto]
      simp [ex94Urn₂, ex94DrawZeroFifty, Nat.multichoose_eq, Nat.choose],
   by rw [polya_apply_of_supp_subset fun x hx ↦ by
        simp [ex94DrawTenFifty, ex94Urn₂] at hx ⊢; tauto]
      simp [ex94Urn₂, ex94DrawTenFifty, Nat.multichoose_eq, Nat.choose]; norm_num,
   by rw [polya_apply_of_supp_subset fun x hx ↦ by
        simp [ex94DrawFiftyFifty, ex94Urn₂] at hx ⊢; tauto]
      simp [ex94Urn₂, ex94DrawFiftyFifty, Nat.multichoose_eq, Nat.choose]⟩

/-- Optimal short factor $p : \mathcal{M}[2](\mathbb{N}) \to \mathbb{R}$ given by
$p(\varphi) = \mathbb{E}_{\mathrm{flrn}(\varphi)}[x \mapsto x] = \sum_x \varphi(x) \cdot x / 2$. -/
noncomputable def ex94FactorP (φ : KantorovichSym 2 ℕ) : ℝ :=
  (flrn φ).integral (fun x : ℕ ↦ (x : ℝ))

/-- Sum-over-support representation $p(\varphi) = \sum_{x \in \mathrm{supp}(\varphi)}
\varphi(x) \cdot (x / 2)$ of `ex94FactorP`. -/
theorem ex94FactorP_eq_sum (φ : KantorovichSym 2 ℕ) :
    ex94FactorP φ = ∑ x ∈ φ.supp, (φ.count x : ℝ) * ((x : ℝ) / 2) := by
  rw [ex94FactorP, FiniteProbMeasure.integral_eq_sum_support, supp_flrn]
  refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [flrn_apply]; ring

/-- `ex94FactorP` is pointwise nonnegative and short on `KantorovichSym 2 ℕ`. -/
theorem ex94FactorP_nonneg_and_isShort :
    (∀ φ : KantorovichSym 2 ℕ, 0 ≤ ex94FactorP φ) ∧ IsShort ex94FactorP := by
  refine ⟨fun φ ↦ FiniteProbMeasure.integral_nonneg fun x _ ↦ Nat.cast_nonneg x, ?_⟩
  rw [isShort_iff_lipschitzWith_one]
  change LipschitzWith 1
    ((fun μ : FiniteProbMeasure ℕ ↦ μ.integral fun x : ℕ ↦ (x : ℝ)) ∘ flrn)
  simpa using
    (FiniteProbMeasure.lipschitzWith_integral lipschitzWith_one_natCast).comp
      (lipschitzWith_flrn 2 ℕ)

/-- Evaluations $0, 5, 10, 25, 30, 50$ of `ex94FactorP` on the six size-2 draws over
$\{0, 10, 50\}$. -/
theorem ex94FactorP_eval :
    ex94FactorP ex94DrawZeroZero = 0 ∧ ex94FactorP ex94DrawZeroTen = 5 ∧
    ex94FactorP ex94DrawTenTen = 10 ∧ ex94FactorP ex94DrawZeroFifty = 25 ∧
    ex94FactorP ex94DrawTenFifty = 30 ∧ ex94FactorP ex94DrawFiftyFifty = 50 :=
  ⟨by rw [ex94FactorP_eq_sum]; simp [ex94DrawZeroZero],
   by rw [ex94FactorP_eq_sum]; simp [ex94DrawZeroTen]; norm_num,
   by rw [ex94FactorP_eq_sum]; simp [ex94DrawTenTen]; norm_num,
   by rw [ex94FactorP_eq_sum]; simp [ex94DrawZeroFifty]; norm_num,
   by rw [ex94FactorP_eq_sum]; simp [ex94DrawTenFifty]; norm_num,
   by rw [ex94FactorP_eq_sum]; simp [ex94DrawFiftyFifty]; norm_num⟩

/-- Expected value $(\mathrm{polya}[2](\upsilon_1) \models p) = 5 / 2$. -/
theorem expect_polya_ex94Urn₁_factorP : (polya 2 ex94Urn₁).integral ex94FactorP = 5 / 2 := by
  rcases polya_ex94Urn₁_eval with ⟨hp₁, hp₂, hp₃⟩
  rcases ex94FactorP_eval with ⟨hf₁, hf₂, hf₃, _, _, _⟩
  let pts : Fin 3 → KantorovichSym 2 ℕ := ![ex94DrawZeroZero, ex94DrawZeroTen, ex94DrawTenTen]
  let w : Fin 3 → ℝ := ![3 / 5, 3 / 10, 1 / 10]
  have hinj : Function.Injective pts :=
    injective_of_map_eq (fun φ ↦ φ.count 0) (h := ![2, 1, 0])
      (fun i ↦ by fin_cases i <;> simp [pts, ex94DrawZeroZero, ex94DrawZeroTen, ex94DrawTenTen])
      (by decide)
  rw [expect_of_injective_of_sum_eq_one (polya 2 ex94Urn₁) w pts hinj
    (by simp [w, Fin.sum_univ_three]; norm_num)
    (fun i ↦ by fin_cases i <;> assumption), Fin.sum_univ_three]
  simp only [w, pts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hf₁, hf₂, hf₃]
  norm_num

/-- Expected value $(\mathrm{polya}[2](\upsilon_2) \models p) = 35 / 2$. -/
theorem expect_polya_ex94Urn₂_factorP : (polya 2 ex94Urn₂).integral ex94FactorP = 35 / 2 := by
  rcases polya_ex94Urn₂_eval with ⟨hp₁, hp₂, hp₃, hp₄, hp₅, hp₆⟩
  rcases ex94FactorP_eval with ⟨hf₁, hf₂, hf₃, hf₄, hf₅, hf₆⟩
  let pts : Fin 6 → KantorovichSym 2 ℕ :=
    ![ex94DrawZeroZero, ex94DrawZeroTen, ex94DrawTenTen,
      ex94DrawZeroFifty, ex94DrawTenFifty, ex94DrawFiftyFifty]
  let w : Fin 6 → ℝ := ![1 / 10, 1 / 5, 3 / 10, 1 / 10, 1 / 5, 1 / 10]
  have hinj : Function.Injective pts :=
    injective_of_map_eq (fun φ ↦ (φ.count 0, φ.count 10))
      (h := ![(2, 0), (1, 1), (0, 2), (1, 0), (0, 1), (0, 0)])
      (fun i ↦ by fin_cases i <;> simp [pts, ex94DrawZeroZero, ex94DrawZeroTen, ex94DrawTenTen,
        ex94DrawZeroFifty, ex94DrawTenFifty, ex94DrawFiftyFifty]) (by decide)
  rw [expect_of_injective_of_sum_eq_one (polya 2 ex94Urn₂) w pts hinj
    (by simp [w, Fin.sum_univ_six]; norm_num)
    (fun i ↦ by fin_cases i <;> assumption), Fin.sum_univ_six]
  simp only [w, pts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    hf₁, hf₂, hf₃, hf₄, hf₅, hf₆]; norm_num

/-- Absolute short-factor difference $|(\mathrm{polya}[2](\upsilon_1) \models p) -
(\mathrm{polya}[2](\upsilon_2) \models p)| = 15$. -/
theorem abs_expect_sub_polya_ex94Urn :
    |(polya 2 ex94Urn₁).integral ex94FactorP - (polya 2 ex94Urn₂).integral ex94FactorP| = 15 := by
  rw [expect_polya_ex94Urn₁_factorP, expect_polya_ex94Urn₂_factorP]; norm_num

/-- The Kantorovich distance between `polya 2 ex94Urn₁` and `polya 2 ex94Urn₂` is $15$. -/
theorem dist_polya_ex94Urn : dist (polya 2 ex94Urn₁) (polya 2 ex94Urn₂) = 15 := by
  rw [dist_polya, dist_ex94Urn]

/-- Equality of Kantorovich distances $d(\mathrm{polya}[2](\upsilon_1),
\mathrm{polya}[2](\upsilon_2)) = d(\upsilon_1, \upsilon_2)$. -/
theorem dist_polya_ex94Urn_eq_dist :
    dist (polya 2 ex94Urn₁) (polya 2 ex94Urn₂) = dist ex94Urn₁ ex94Urn₂ :=
  dist_polya ex94Urn₁ ex94Urn₂

end

end Papers.arxiv_2405_18182
