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

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Kantorovich Distance, Total Variation, and Multiset-Zip Isometry

This module formalizes metric preliminaries for short (non-expansive), Lipschitz, and isometric
maps on $\ell^1$-product spaces, Farkas' lemma and the three equivalent primal/dual formulations
of the Kantorovich metric on finitely supported probability distributions with attainment,
functorial, monadic, convex, tensorization, and fractional-marginal properties of the Kantorovich
metric, total variation comparisons, the multiset-zip channel (`mzip` and `mzipLp`) with its
shortness and isometry properties, and shortness of the parallel multinomial law (`pml`), proved
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2405_18182.IsShort`, `Papers.arxiv_2405_18182.isShort_iff_lipschitzWith_one`,
  `Papers.arxiv_2405_18182.diagWithLp`, `Papers.arxiv_2405_18182.productMetricEqn`,
  `Papers.arxiv_2405_18182.productMetricEqn_piLp`, `Papers.arxiv_2405_18182.zipLem`,
  `Papers.arxiv_2405_18182.concatLem`: short maps, $\ell^1$-product metrics, diagonal
  non-shortness, and zip/concatenation isometric bijections.
- `Papers.arxiv_2405_18182.farkasLem_eq`, `Papers.arxiv_2405_18182.farkasLem_le_pos`,
  `Papers.arxiv_2405_18182.dstMetricEqn`,
  `Papers.arxiv_2405_18182.exists_optimal_coupling_dist`,
  `Papers.arxiv_2405_18182.exists_optimal_obs_dist`,
  `Papers.arxiv_2405_18182.exists_optimal_shortFactor_dist`: Farkas' lemma, strong Kantorovich
  and Kantorovich--Rubinstein duality, and primal/dual attainment on `FiniteProbMeasure X`.
- `Papers.arxiv_2405_18182.dstMetricLem_map`, `Papers.arxiv_2405_18182.dstMetricLem_isometry`,
  `Papers.arxiv_2405_18182.dstMetricLem_expect`,
  `Papers.arxiv_2405_18182.dstMetricLem_flatten`, `Papers.arxiv_2405_18182.dstMetricLem_bind`,
  `Papers.arxiv_2405_18182.dstMetricLem_kleisliComp`,
  `Papers.arxiv_2405_18182.dstMetricLem_convex`, `Papers.arxiv_2405_18182.dstMetricLem_perm`,
  `Papers.arxiv_2405_18182.dstMetricTensorProp_two`,
  `Papers.arxiv_2405_18182.dstMetricTensorProp_iid`,
  `Papers.arxiv_2405_18182.fractionalDstFact`: functorial, monadic, convex, tensor, i.i.d., and
  fractional-coupling properties of the Kantorovich distance.
- `Papers.arxiv_2405_18182.tvdGtSet`, `Papers.arxiv_2405_18182.tvdLtSet`,
  `Papers.arxiv_2405_18182.tvdUpSum`, `Papers.arxiv_2405_18182.tvdDownSum`,
  `Papers.arxiv_2405_18182.tvdLem`, `Papers.arxiv_2405_18182.tvdDiscreteProp`,
  `Papers.arxiv_2405_18182.kantorovichTotalVariationProp`: excess-mass characterization, discrete
  Kantorovich realization, and support-diameter bound for total variation distance.
- `Papers.arxiv_2405_18182.mzip`, `Papers.arxiv_2405_18182.mzipLp`,
  `Papers.arxiv_2405_18182.map_eval_arr`, `Papers.arxiv_2405_18182.bind_flrn_mzip`,
  `Papers.arxiv_2405_18182.bind_flrn_mzipLp`, `Papers.arxiv_2405_18182.mzipProp_short`,
  `Papers.arxiv_2405_18182.mzipProp_isometry`, `Papers.arxiv_2405_18182.piFinLpDist`,
  `Papers.arxiv_2405_18182.pml`, `Papers.arxiv_2405_18182.isShort_pml`: multiset-zip channel,
  frequentist-learning tensor identity, multiset-zip isometry, and parallel multinomial law.

## Source correspondence

Source file: `draw-isometries-journal.tex` (`arXiv:2405.18182`):
- `\label{DistanceSec}`, `\label{MetricMapDef}` (L927–988): `IsShort`, `isShort_def`,
  `isShort_iff_lipschitzWith_one`, `Isometry.isShort`, `isometry_injective`, `lipschitzWith_comp`.
- `\label{MetLipProdLem}`, `\eqref{ProductMetricEqn}` (L991–1019): `productMetricEqn`,
  `productMetricEqn_piLp`, `isShort_fst_withLp`, `isShort_snd_withLp`, `metLipProdLem_tuple`,
  `diagWithLp`, `dist_diagWithLp`, `lipschitzWith_two_diagWithLp`, `not_isShort_diagWithLp`,
  `metLipProdLem_prodMap`, `isShort_prodMap_withLp`.
- `\label{ProductMetricRem}` (L1128–1170): `max_le_add_of_nonneg`, `add_le_two_mul_max`,
  `isShort_ofLp_prod`, `lipschitzWith_two_toLp_prod`, `isShort_add_real_withLp`,
  `not_isShort_add_real_prod`.
- `\label{ZipLem}` (L1175–1184): `zipLem`, `concatLem`.
- `\label{DstApp}`, `\label{FarkasLem}` (L5281–5987): `farkasLem_eq`,
  `farkasLem_le_pos`, `dstMetricEqn` (`\eqref{DstMetricMongeEqn}`).
- `\label{KantorovichDstSec}`, `\label{DstMetricDef}` (`\eqref{DstMetricEqn}`, L1244–1276):
  `dstMetricEqn_couplings`, `dstMetricEqn_obs`, `dstMetricEqn_shortFactor`, `dstMetricEqn`,
  `exists_optimal_coupling_dist`, `exists_optimal_obs_dist`, `exists_optimal_shortFactor_dist`.
- `\label{DstMetricLem}` (L1434–1506): `dstMetricLem_map` and `dstMetricLem_map_isShort`,
  `dstMetricLem_isometry`,
  `dstMetricLem_expect`, `dstMetricLem_pure_dist` and
  `dstMetricLem_pure_isometry`, `dstMetricLem_flatten`, `dstMetricLem_bind`,
  `dstMetricLem_kleisliComp`, `dstMetricLem_convex`, `dstMetricLem_perm`.
- `\label{DstMetricTensorProp}` (L1828–1841) & `\label{FractionalDstFact}` (L2033–2038):
  `dstMetricTensorProp_two`, `dist_prodWithLp`,
  `dstMetricTensorProp_iid`, `fractionalDstFact`.
- `\label{TvdSec}`,
  `\label{KantorovichTotalVariationProp}` (L2105–2473): `tvdEqn` (`\eqref{TvdEqn}`), `tvdGtSet`,
  `tvdLtSet`, `tvdUpSum`, `tvdDownSum`, `tvdUpSum_nonneg`, `tvdDownSum_nonneg`, `tvdLem`,
  `tvdOptimalCoupling_expect_discrete` (`\eqref{OptimalCouplingEqn}`), `tvdDiscreteProp`
  (`\eqref{TvdDiscreteEqn}`), `tvdDiscreteProp_of_discrete`, `kantorovichTotalVariationProp`
  (`\eqref{KantorovichTotalVariationIneq}`), `dist_le_of_forall_dist_le_mul_tvDist`.
- `\eqref{MzipDiag}`, and `pml` (L2972–3085): `mzip`, `mem_supp_mzip_iff`,
  `supp_mzip_subset_couplings`, `mzipLp`, `mzipLp_eq_map_mzip`, `map_eval_arr`, `bind_flrn_mzip`,
  `bind_flrn_mzip_eq_flrn_prod`, `bind_flrn_mzipLp`, `mzipProp_short`,
  `mzipProp_isometry`, `piFinLpDist`, `isometry_piFinLpDist`,
  `isShort_piFinLpDist`, `pml`, `isShort_pml`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2405_18182

public section

open OptimalTransport
open scoped BigOperators NNReal Matrix

/-! ### Metric preliminaries and $\ell^1$-product spaces -/

/-- A map $f : X \to Y$ between pseudometric spaces is short (non-expansive) if
$d_Y(f(x), f(x')) \le d_X(x, x')$ for all $x, x' \in X$. -/
def IsShort {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] (f : X → Y) : Prop :=
  ∀ x x', dist (f x) (f x') ≤ dist x x'

lemma isShort_def {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] (f : X → Y) :
    IsShort f = ∀ x x', dist (f x) (f x') ≤ dist x x' := by rfl

/-- A map between pseudometric spaces is short if and only if it is $1$-Lipschitz. -/
@[simp, grind =]
theorem isShort_iff_lipschitzWith_one {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} : IsShort f ↔ LipschitzWith 1 f :=
  ⟨fun hf ↦ LipschitzWith.mk_one hf, fun hf x x' ↦ by simpa using hf.dist_le_mul x x'⟩

/-- Every isometry between pseudometric spaces is short. -/
theorem Isometry.isShort {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} (hf : Isometry f) : IsShort f := fun x x' ↦ (hf.dist_eq x x').le

/-- Every isometry from a metric space into a pseudometric space is injective. -/
theorem isometry_injective {X Y : Type*} [MetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} (hf : Isometry f) : Function.Injective f := hf.injective

/-- If $f : X \to Y$ is $M$-Lipschitz and $g : Y \to Z$ is $L$-Lipschitz, then $g \circ f$ is
$(L \cdot M)$-Lipschitz. -/
theorem lipschitzWith_comp {X Y Z : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    {L M : ℝ≥0} {g : Y → Z} {f : X → Y} (hg : LipschitzWith L g) (hf : LipschitzWith M f) :
    LipschitzWith (L * M) (g ∘ f) := hg.comp hf

/-- Distance on the $\ell^1$-product `WithLp 1 (X₁ × X₂)` is the sum of component distances. -/
theorem productMetricEqn {X₁ X₂ : Type*} [PseudoMetricSpace X₁] [PseudoMetricSpace X₂]
    (p q : WithLp 1 (X₁ × X₂)) : dist p q = dist p.fst q.fst + dist p.snd q.snd := by
  rw [WithLp.prod_dist_eq_add (by simp)]; simp

/-- Distance on the $K$-ary $\ell^1$-product `PiLp 1 (fun i : Fin K ↦ X i)` is the finite sum of
coordinate distances. -/
theorem productMetricEqn_piLp {K : ℕ} {X : Fin K → Type*} [∀ i, PseudoMetricSpace (X i)]
    (u v : PiLp 1 (fun i : Fin K ↦ X i)) : dist u v = ∑ i : Fin K, dist (u i) (v i) := by
  rw [PiLp.dist_eq_sum (by simp)]; simp

/-- The first projection `WithLp.fst` on `WithLp 1 (X₁ × X₂)` is short. -/
theorem isShort_fst_withLp {X₁ X₂ : Type*} [PseudoMetricSpace X₁] [PseudoMetricSpace X₂] :
    IsShort (WithLp.fst : WithLp 1 (X₁ × X₂) → X₁) :=
  isShort_iff_lipschitzWith_one.2 OptimalTransport.lipschitzWith_fst_withLp

/-- The second projection `WithLp.snd` on `WithLp 1 (X₁ × X₂)` is short. -/
theorem isShort_snd_withLp {X₁ X₂ : Type*} [PseudoMetricSpace X₁] [PseudoMetricSpace X₂] :
    IsShort (WithLp.snd : WithLp 1 (X₁ × X₂) → X₂) :=
  isShort_iff_lipschitzWith_one.2 OptimalTransport.lipschitzWith_snd_withLp

/-- Tupling an $M_1$-Lipschitz map $f_1 : Z \to X_1$ and an $M_2$-Lipschitz map $f_2 : Z \to X_2$
into `WithLp 1 (X₁ × X₂)` is $(M_1 + M_2)$-Lipschitz. -/
theorem metLipProdLem_tuple {Z X₁ X₂ : Type*}
    [PseudoMetricSpace Z] [PseudoMetricSpace X₁] [PseudoMetricSpace X₂]
    {M₁ M₂ : ℝ≥0} {f₁ : Z → X₁} {f₂ : Z → X₂} (hf₁ : LipschitzWith M₁ f₁)
    (hf₂ : LipschitzWith M₂ f₂) : LipschitzWith (M₁ + M₂) (fun z ↦ WithLp.toLp 1 (f₁ z, f₂ z)) :=
  OptimalTransport.lipschitzWith_prod_mk_withLp hf₁ hf₂

/-- Diagonal map $x \mapsto (x, x)$ into the $\ell^1$-product `WithLp 1 (X × X)`. -/
def diagWithLp {X : Type*} (x : X) : WithLp 1 (X × X) := WithLp.toLp 1 (x, x)

lemma diagWithLp_def {X : Type*} (x : X) : diagWithLp x = WithLp.toLp 1 (x, x) := by rfl
@[simp, grind =] lemma diagWithLp_fst {X : Type*} (x : X) : (diagWithLp x).fst = x := by rfl
@[simp, grind =] lemma diagWithLp_snd {X : Type*} (x : X) : (diagWithLp x).snd = x := by rfl

/-- The diagonal map into `WithLp 1 (X × X)` doubles all pairwise distances. -/
theorem dist_diagWithLp {X : Type*} [PseudoMetricSpace X] (x x' : X) :
    dist (diagWithLp x) (diagWithLp x') = 2 * dist x x' := by
  rw [productMetricEqn, diagWithLp_fst, diagWithLp_fst, diagWithLp_snd, diagWithLp_snd, two_mul]

/-- The diagonal map `diagWithLp` into `WithLp 1 (X × X)` is $2$-Lipschitz. -/
theorem lipschitzWith_two_diagWithLp {X : Type*} [PseudoMetricSpace X] :
    LipschitzWith 2 (diagWithLp (X := X)) :=
  LipschitzWith.of_dist_le_mul fun x x' ↦ by rw [dist_diagWithLp]; simp

/-- Over any nontrivial metric space $X$, `diagWithLp` into `WithLp 1 (X × X)` is not short. -/
theorem not_isShort_diagWithLp {X : Type*} [MetricSpace X] [Nontrivial X] :
    ¬ IsShort (diagWithLp (X := X)) := by
  intro hshort
  obtain ⟨x, x', hne⟩ := exists_pair_ne X
  linarith [dist_pos.2 hne, (dist_diagWithLp x x').symm.trans_le (hshort x x')]

/-- If $f_1 : X_1 \to Y_1$ is $M_1$-Lipschitz and $f_2 : X_2 \to Y_2$ is $M_2$-Lipschitz, then
their $\ell^1$-product map $(x_1, x_2) \mapsto (f_1(x_1), f_2(x_2))$ is
$\max(M_1, M_2)$-Lipschitz. -/
theorem metLipProdLem_prodMap {X₁ X₂ Y₁ Y₂ : Type*} [PseudoMetricSpace X₁] [PseudoMetricSpace X₂]
    [PseudoMetricSpace Y₁] [PseudoMetricSpace Y₂] {M₁ M₂ : ℝ≥0} {f₁ : X₁ → Y₁} {f₂ : X₂ → Y₂}
    (hf₁ : LipschitzWith M₁ f₁) (hf₂ : LipschitzWith M₂ f₂) :
    LipschitzWith (max M₁ M₂)
      (fun p : WithLp 1 (X₁ × X₂) ↦ WithLp.toLp 1 (f₁ p.fst, f₂ p.snd)) :=
  OptimalTransport.lipschitzWith_prodMap_withLp hf₁ hf₂

/-- If $f_1 : X_1 \to Y_1$ and $f_2 : X_2 \to Y_2$ are short, then their $\ell^1$-product map is
short. -/
theorem isShort_prodMap_withLp {X₁ X₂ Y₁ Y₂ : Type*} [PseudoMetricSpace X₁] [PseudoMetricSpace X₂]
    [PseudoMetricSpace Y₁] [PseudoMetricSpace Y₂] {f₁ : X₁ → Y₁} {f₂ : X₂ → Y₂}
    (hf₁ : IsShort f₁) (hf₂ : IsShort f₂) :
    IsShort (fun p : WithLp 1 (X₁ × X₂) ↦ WithLp.toLp 1 (f₁ p.fst, f₂ p.snd)) := by
  rw [isShort_iff_lipschitzWith_one] at hf₁ hf₂ ⊢
  simpa using metLipProdLem_prodMap hf₁ hf₂

/-- For nonnegative real numbers $r, s \ge 0$, $\max(r, s) \le r + s$. -/
theorem max_le_add_of_nonneg {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) : max r s ≤ r + s :=
  max_le (le_add_of_nonneg_right hs) (le_add_of_nonneg_left hr)

/-- For real numbers $r, s \in \mathbb{R}$, $r + s \le 2 \cdot \max(r, s)$. -/
theorem add_le_two_mul_max (r s : ℝ) : r + s ≤ 2 * max r s := by
  linarith [le_max_left r s, le_max_right r s]

/-- Identity map from the $\ell^1$-product `WithLp 1 (X₁ × X₂)` to `X₁ × X₂` is short. -/
theorem isShort_ofLp_prod {X₁ X₂ : Type*} [PseudoMetricSpace X₁] [PseudoMetricSpace X₂] :
    IsShort (WithLp.ofLp : WithLp 1 (X₁ × X₂) → X₁ × X₂) := fun p q ↦ by
  rw [Prod.dist_eq, productMetricEqn]
  exact max_le_add_of_nonneg dist_nonneg dist_nonneg

/-- Identity map from `X₁ × X₂` to `WithLp 1 (X₁ × X₂)` is $2$-Lipschitz. -/
theorem lipschitzWith_two_toLp_prod {X₁ X₂ : Type*} [PseudoMetricSpace X₁] [PseudoMetricSpace X₂] :
    LipschitzWith 2 (WithLp.toLp 1 : X₁ × X₂ → WithLp 1 (X₁ × X₂)) :=
  LipschitzWith.of_dist_le_mul fun p q ↦ by
    rw [productMetricEqn, Prod.dist_eq]
    simpa using add_le_two_mul_max (dist p.1 q.1) (dist p.2 q.2)

/-- Real addition $(r, s) \mapsto r + s$ on `WithLp 1 (ℝ × ℝ)` is short. -/
theorem isShort_add_real_withLp : IsShort (fun p : WithLp 1 (ℝ × ℝ) ↦ p.fst + p.snd) :=
  isShort_iff_lipschitzWith_one.2 OptimalTransport.lipschitzWith_add_withLp

/-- Real addition $(r, s) \mapsto r + s$ is not short with respect to the $\max$ metric on
`ℝ × ℝ`. -/
theorem not_isShort_add_real_prod : ¬ IsShort (fun p : ℝ × ℝ ↦ p.1 + p.2) := fun hshort ↦ by
  have h := hshort (1, 1) (0, 0)
  simp [Prod.dist_eq] at h
  norm_num at h

/-- Coordinate zipping `zipPiLpEquiv X Y K` is both a bijection and an isometry. -/
theorem zipLem (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y] (K : ℕ) :
    Function.Bijective (zipPiLpEquiv X Y K) ∧ Isometry (zipPiLpEquiv X Y K) :=
  ⟨(zipPiLpEquiv X Y K).bijective, (zipPiLpEquiv X Y K).isometry⟩

/-- Tuple concatenation `appendPiLpEquiv X K L` is both a bijection and an isometry. -/
theorem concatLem (X : Type*) [PseudoMetricSpace X] (K L : ℕ) :
    Function.Bijective (appendPiLpEquiv X K L) ∧ Isometry (appendPiLpEquiv X K L) :=
  ⟨(appendPiLpEquiv X K L).bijective, (appendPiLpEquiv X K L).isometry⟩

/-! ### Farkas' lemma, Kantorovich duality, functoriality, and fractional couplings -/

/-- Equality form of Farkas' lemma: $A v = b$ ($v \ge 0$) is solvable if and only if there is no
$u \in \mathbb{R}^m$ with $A^{\mathsf{T}} u \ge 0$ and $u \cdot b < 0$. -/
theorem farkasLem_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    (∃ v : Fin n → ℝ, (∀ j, 0 ≤ v j) ∧ A *ᵥ v = b) ↔
      ¬ ∃ u : Fin m → ℝ, (∀ j, 0 ≤ (Aᵀ *ᵥ u) j) ∧ u ⬝ᵥ b < 0 :=
  OptimalTransport.farkas_eq A b

/-- Inequality form of Farkas' lemma: $A v \le b$ ($v \ge 0$) is solvable if and only if there is
no $u \ge 0$ in $\mathbb{R}^m$ with $A^{\mathsf{T}} u \ge 0$ and $u \cdot b < 0$. -/
theorem farkasLem_le_pos {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    (∃ v : Fin n → ℝ, (∀ j, 0 ≤ v j) ∧ A *ᵥ v ≤ b) ↔
      ¬ ∃ u : Fin m → ℝ, (∀ i, 0 ≤ u i) ∧ (∀ j, 0 ≤ (Aᵀ *ᵥ u) j) ∧ u ⬝ᵥ b < 0 :=
  OptimalTransport.farkas_le A b

/-- Primal coupling-infimum characterization of `dist ω ω'` on `FiniteProbMeasure X`. -/
theorem dstMetricEqn_couplings {X : Type*} [MetricSpace X] (ω ω' : FiniteProbMeasure X) :
    dist ω ω' = sInf { r : ℝ | ∃ τ ∈ ω.couplings ω', τ.integral (fun p ↦ dist p.1 p.2) = r } := by
  rw [FiniteProbMeasure.dist_eq_sInf_couplings]; rfl

/-- Dual Kantorovich--Monge potential-pair supremum characterization of `dist ω ω'`. -/
theorem dstMetricEqn_obs {X : Type*} [MetricSpace X] (ω ω' : FiniteProbMeasure X) :
    dist ω ω' = sSup { r : ℝ | ∃ p p' : X → ℝ, (∀ x y, p x + p' y ≤ dist x y) ∧
      ω.integral p + ω'.integral p' = r } :=
  FiniteProbMeasure.dist_eq_sSup_obs ω ω'

/-- Kantorovich--Rubinstein short-factor supremum characterization of `dist ω ω'` over nonnegative
short maps $q : X \to \mathbb{R}$. -/
theorem dstMetricEqn_shortFactor {X : Type*} [MetricSpace X] (ω ω' : FiniteProbMeasure X) :
    dist ω ω' = sSup { r : ℝ | ∃ q : X → ℝ, IsShort q ∧ (∀ x, 0 ≤ q x) ∧
      |ω.integral q - ω'.integral q| = r } := by
  rw [FiniteProbMeasure.dist_eq_sSup_short_factor]
  congr 1; ext r; simp only [Set.mem_ofPred_eq, isShort_iff_lipschitzWith_one]
  exact exists_congr fun q ↦ ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3⟩⟩

/-- Equivalence of all three primal and dual formulations of `dist ω ω'` on `FiniteProbMeasure X`.
-/
theorem dstMetricEqn {X : Type*} [MetricSpace X] (ω ω' : FiniteProbMeasure X) :
    dist ω ω' =
      sInf { r : ℝ | ∃ τ ∈ ω.couplings ω', τ.integral (fun p ↦ dist p.1 p.2) = r } ∧
    dist ω ω' =
      sSup { r : ℝ | ∃ p p' : X → ℝ, (∀ x y, p x + p' y ≤ dist x y) ∧
        ω.integral p + ω'.integral p' = r } ∧
    dist ω ω' =
      sSup { r : ℝ | ∃ q : X → ℝ, IsShort q ∧ (∀ x, 0 ≤ q x) ∧
        |ω.integral q - ω'.integral q| = r } :=
  ⟨dstMetricEqn_couplings ω ω', dstMetricEqn_obs ω ω', dstMetricEqn_shortFactor ω ω'⟩

/-- Attainment of `dist ω ω'` by an optimal coupling $\tau \in \Pi(\omega, \omega')$. -/
theorem exists_optimal_coupling_dist {X : Type*} [MetricSpace X] (ω ω' : FiniteProbMeasure X) :
    ∃ τ ∈ ω.couplings ω', τ.integral (fun p ↦ dist p.1 p.2) = dist ω ω' :=
  FiniteProbMeasure.exists_optimal_coupling ω ω'

/-- Attainment of `dist ω ω'` by optimal observations $p, p' : X \to \mathbb{R}$ with
$p(x) + p'(y) \le d_X(x, y)$. -/
theorem exists_optimal_obs_dist {X : Type*} [MetricSpace X] (ω ω' : FiniteProbMeasure X) :
    ∃ p p' : X → ℝ, (∀ x y, p x + p' y ≤ dist x y) ∧ ω.integral p + ω'.integral p' = dist ω ω' :=
  FiniteProbMeasure.exists_optimal_obs ω ω'

/-- Attainment of `dist ω ω'` by an optimal nonnegative short factor $q : X \to \mathbb{R}$. -/
theorem exists_optimal_shortFactor_dist {X : Type*} [MetricSpace X] (ω ω' : FiniteProbMeasure X) :
    ∃ q : X → ℝ, IsShort q ∧ (∀ x, 0 ≤ q x) ∧ |ω.integral q - ω'.integral q| = dist ω ω' := by
  obtain ⟨q, hq0, hqlip, hqeq⟩ := FiniteProbMeasure.exists_optimal_short_factor ω ω'
  exact ⟨q, isShort_iff_lipschitzWith_one.2 hqlip, hq0, hqeq⟩

/-- Pushforward `fun ω ↦ ω.map f` along an $M$-Lipschitz map $f : X \to Y$ is $M$-Lipschitz. -/
theorem dstMetricLem_map {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {M : ℝ≥0} {f : X → Y} (hf : LipschitzWith M f) :
    LipschitzWith M (fun ω : FiniteProbMeasure X ↦ ω.map f) :=
  FiniteProbMeasure.lipschitzWith_map hf

/-- Pushforward `fun ω ↦ ω.map f` along a short map $f : X \to Y$ is short. -/
theorem dstMetricLem_map_isShort {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {f : X → Y} (hf : IsShort f) : IsShort (fun ω : FiniteProbMeasure X ↦ ω.map f) := by
  rw [isShort_iff_lipschitzWith_one] at hf ⊢; exact FiniteProbMeasure.lipschitzWith_map hf

/-- Pushforward `fun ω ↦ ω.map f` along an isometry $f : X \to Y$ is an isometry. -/
theorem dstMetricLem_isometry {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {f : X → Y} (hf : Isometry f) : Isometry (fun ω : FiniteProbMeasure X ↦ ω.map f) :=
  FiniteProbMeasure.isometry_map hf

/-- Expectation $\omega \mapsto \mathbb{E}_\omega[q]$ against an $M$-Lipschitz function
$q : X \to \mathbb{R}$ is $M$-Lipschitz on `FiniteProbMeasure X`. -/
theorem dstMetricLem_expect {X : Type*} [MetricSpace X] {M : ℝ≥0} {q : X → ℝ}
    (hq : LipschitzWith M q) : LipschitzWith M (fun ω : FiniteProbMeasure X ↦ ω.integral q) :=
  FiniteProbMeasure.lipschitzWith_integral hq

/-- Kantorovich distance from `FiniteProbMeasure.dirac x` to $\omega$ equals
$\mathbb{E}_\omega[d_X(x, -)]$. -/
theorem dstMetricLem_pure_dist {X : Type*} [MetricSpace X] (x : X) (ω : FiniteProbMeasure X) :
    dist (FiniteProbMeasure.dirac x) ω = ω.integral (fun x' ↦ dist x x') :=
  FiniteProbMeasure.dist_dirac_left x ω

/-- The Dirac unit `FiniteProbMeasure.dirac : X → FiniteProbMeasure X` is an isometry. -/
theorem dstMetricLem_pure_isometry (X : Type*) [MetricSpace X] :
    Isometry (FiniteProbMeasure.dirac (X := X)) := FiniteProbMeasure.isometry_dirac

/-- Monadic multiplication `FiniteProbMeasure.flatten` is short. -/
theorem dstMetricLem_flatten (X : Type*) [MetricSpace X] :
    IsShort (FiniteProbMeasure.flatten (X := X)) :=
  isShort_iff_lipschitzWith_one.2 FiniteProbMeasure.lipschitzWith_flatten

/-- Kleisli extension `fun ω ↦ ω.bind c` of an $M$-Lipschitz channel
$c : X \to \mathrm{FiniteProbMeasure}\,Y$ is $M$-Lipschitz. -/
theorem dstMetricLem_bind {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {M : ℝ≥0} {c : X → FiniteProbMeasure Y} (hc : LipschitzWith M c) :
    LipschitzWith M (fun ω : FiniteProbMeasure X ↦ ω.bind c) :=
  FiniteProbMeasure.lipschitzWith_bind hc

/-- Kleisli composition `FiniteProbMeasure.kleisliComp c d` of an $M$-Lipschitz channel
$c : X \to \mathrm{FiniteProbMeasure}\,Y$ and an $L$-Lipschitz channel
$d : Y \to \mathrm{FiniteProbMeasure}\,Z$ is $(M \cdot L)$-Lipschitz. -/
theorem dstMetricLem_kleisliComp {X Y Z : Type*} [MetricSpace X] [MetricSpace Y]
    [MetricSpace Z] {M L : ℝ≥0} {c : X → FiniteProbMeasure Y} {d : Y → FiniteProbMeasure Z}
    (hc : LipschitzWith M c) (hd : LipschitzWith L d) :
    LipschitzWith (M * L) (FiniteProbMeasure.kleisliComp c d) :=
  mul_comm L M ▸ FiniteProbMeasure.lipschitzWith_kleisliComp hd hc

/-- Convexity of the Kantorovich distance under finite convex combinations
`FiniteProbMeasure.finsetConvexComb`. -/
theorem dstMetricLem_convex {X ι : Type*} [MetricSpace X]
    (s : Finset ι) (r : ι → ℝ) (ω ω' : ι → FiniteProbMeasure X)
    (hr0 : ∀ i ∈ s, 0 ≤ r i) (hr1 : ∑ i ∈ s, r i = 1) :
    dist (FiniteProbMeasure.finsetConvexComb s r ω hr0 hr1)
        (FiniteProbMeasure.finsetConvexComb s r ω' hr0 hr1) ≤
      ∑ i ∈ s, r i * dist (ω i) (ω' i) :=
  FiniteProbMeasure.dist_finsetConvexComb_le s r ω ω' hr0 hr1

/-- The uniform coordinate-permutation channel `FiniteProbMeasure.permChannel X K` is short. -/
theorem dstMetricLem_perm (X : Type*) [MetricSpace X] (K : ℕ) :
    IsShort (FiniteProbMeasure.permChannel X K) :=
  isShort_iff_lipschitzWith_one.2 (FiniteProbMeasure.lipschitzWith_permChannel X K)

/-- The binary product-distribution map $(\omega, \rho) \mapsto \omega.\mathrm{prodWithLp}\,\rho$ is
an isometry from `WithLp 1 (FiniteProbMeasure X × FiniteProbMeasure Y)` to
`FiniteProbMeasure (WithLp 1 (X × Y))`. -/
theorem dstMetricTensorProp_two (X Y : Type*) [MetricSpace X] [MetricSpace Y] :
    Isometry
      (fun p : WithLp 1 (FiniteProbMeasure X × FiniteProbMeasure Y) ↦ p.fst.prodWithLp p.snd) :=
  FiniteProbMeasure.isometry_prodWithLp X Y

/-- Additivity of the Kantorovich distance across independent $\ell^1$-product distributions:
$d(\omega \otimes \rho, \omega' \otimes \rho') = d(\omega, \omega') + d(\rho, \rho')$. -/
theorem dist_prodWithLp {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (ω ω' : FiniteProbMeasure X) (ρ ρ' : FiniteProbMeasure Y) :
    dist (ω.prodWithLp ρ) (ω'.prodWithLp ρ') = dist ω ω' + dist ρ ρ' :=
  FiniteProbMeasure.dist_prodWithLp ω ω' ρ ρ'

/-- The $K$-fold i.i.d. product map `FiniteProbMeasure.piFinLp K` is $K$-Lipschitz and scales
Kantorovich distances by $K$: $d(\omega^{\otimes K}, \rho^{\otimes K}) = K \cdot d(\omega, \rho)$.
-/
theorem dstMetricTensorProp_iid (X : Type*) [MetricSpace X] (K : ℕ) :
    LipschitzWith K (FiniteProbMeasure.piFinLp (X := X) K) ∧
      ∀ ω ρ : FiniteProbMeasure X, dist (ω.piFinLp K) (ρ.piFinLp K) = (K : ℝ) * dist ω ρ :=
  ⟨FiniteProbMeasure.lipschitzWith_piFinLp K, FiniteProbMeasure.dist_piFinLp K⟩

/-- For positive $K$ and $K$-fractional distributions
$\omega, \omega' \in \mathrm{range}(\mathrm{flrn})$, there exists a size-$K$ multiset
$\tau \in \mathcal{M}[K](X \times X)$ whose frequentist learning $\mathrm{flrn}(\tau)$ is an
optimal coupling attaining $d(\omega, \omega')$. -/
theorem fractionalDstFact {K : ℕ} [NeZero K] {X : Type*} [MetricSpace X]
    {ω ω' : FiniteProbMeasure X}
    (hω : ω ∈ Set.range (flrn (K := K) (X := X)))
    (hω' : ω' ∈ Set.range (flrn (K := K) (X := X))) :
    ∃ τ : KantorovichSym K (X × X),
      flrn τ ∈ ω.couplings ω' ∧ (flrn τ).integral (fun p ↦ dist p.1 p.2) = dist ω ω' := by
  obtain ⟨π, hπ_cpl, hπ_frac, hπ_cost⟩ := FiniteProbMeasure.exists_optimal_fractional_coupling
    ((isFractional_iff_mem_range_flrn ω).2 hω) ((isFractional_iff_mem_range_flrn ω').2 hω')
  obtain ⟨τ, rfl⟩ := (isFractional_iff_mem_range_flrn π).1 hπ_frac
  exact ⟨τ, hπ_cpl, hπ_cost⟩

/-! ### Total variation distance versus Kantorovich distance -/

/-- Half-$\ell^1$ sum formula for total variation distance on `FiniteProbMeasure X`. -/
theorem tvdEqn {X : Type*} [DecidableEq X] (ω ω' : FiniteProbMeasure X) :
    ω.tvDist ω' = (∑ x ∈ ω.support ∪ ω'.support, |ω.toFun x - ω'.toFun x|) / 2 :=
  FiniteProbMeasure.tvDist_eq_sum ω ω'

/-- Finite set $X_{>} = \{x \in X \mid \omega(x) > \omega'(x)\}$ where $\omega$ exceeds $\omega'$.
-/
noncomputable def tvdGtSet {X : Type*} (ω ω' : FiniteProbMeasure X) : Finset X :=
  @Finset.filter X (fun x ↦ ω'.toFun x < ω.toFun x) (Classical.decPred _) ω.support

/-- Finite set $X_{<} = \{x \in X \mid \omega(x) < \omega'(x)\}$ where $\omega'$ exceeds $\omega$.
-/
noncomputable def tvdLtSet {X : Type*} (ω ω' : FiniteProbMeasure X) : Finset X :=
  @Finset.filter X (fun x ↦ ω.toFun x < ω'.toFun x) (Classical.decPred _) ω'.support

@[simp, grind =]
theorem mem_tvdGtSet_iff {X : Type*} {ω ω' : FiniteProbMeasure X} {x : X} :
    x ∈ tvdGtSet ω ω' ↔ ω'.toFun x < ω.toFun x := by
  rw [tvdGtSet, @Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨(ω.mem_support_iff x).2 (lt_of_le_of_lt (ω'.nonneg x) h).ne', h⟩⟩

@[simp, grind =]
theorem mem_tvdLtSet_iff {X : Type*} {ω ω' : FiniteProbMeasure X} {x : X} :
    x ∈ tvdLtSet ω ω' ↔ ω.toFun x < ω'.toFun x := by
  rw [tvdLtSet, @Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨(ω'.mem_support_iff x).2 (lt_of_le_of_lt (ω.nonneg x) h).ne', h⟩⟩

/-- Positive excess mass $X^{\uparrow} = \sum_{x \in X_{>}} (\omega(x) - \omega'(x))$. -/
noncomputable def tvdUpSum {X : Type*} (ω ω' : FiniteProbMeasure X) : ℝ :=
  ∑ x ∈ tvdGtSet ω ω', (ω.toFun x - ω'.toFun x)

lemma tvdUpSum_def {X : Type*} (ω ω' : FiniteProbMeasure X) :
    tvdUpSum ω ω' = ∑ x ∈ tvdGtSet ω ω', (ω.toFun x - ω'.toFun x) := by rfl

/-- Negative excess mass $X_{\downarrow} = \sum_{x \in X_{<}} (\omega'(x) - \omega(x))$. -/
noncomputable def tvdDownSum {X : Type*} (ω ω' : FiniteProbMeasure X) : ℝ :=
  ∑ x ∈ tvdLtSet ω ω', (ω'.toFun x - ω.toFun x)

lemma tvdDownSum_def {X : Type*} (ω ω' : FiniteProbMeasure X) :
    tvdDownSum ω ω' = ∑ x ∈ tvdLtSet ω ω', (ω'.toFun x - ω.toFun x) := by rfl

/-- Nonnegativity $0 \le X^{\uparrow}$ of the positive excess-mass sum. -/
theorem tvdUpSum_nonneg {X : Type*} (ω ω' : FiniteProbMeasure X) : 0 ≤ tvdUpSum ω ω' :=
  Finset.sum_nonneg fun _ hx ↦ sub_nonneg.2 (mem_tvdGtSet_iff.1 hx).le

/-- Nonnegativity $0 \le X_{\downarrow}$ of the negative excess-mass sum. -/
theorem tvdDownSum_nonneg {X : Type*} (ω ω' : FiniteProbMeasure X) : 0 ≤ tvdDownSum ω ω' :=
  Finset.sum_nonneg fun _ hx ↦ sub_nonneg.2 (mem_tvdLtSet_iff.1 hx).le

/-- Positive excess mass $X^{\uparrow}$ equals $\mathrm{tvd}(\omega, \omega')$. -/
theorem tvdUpSum_eq_tvDist {X : Type*} (ω ω' : FiniteProbMeasure X) :
    tvdUpSum ω ω' = ω.tvDist ω' := by
  rw [FiniteProbMeasure.tvDist_eq_sum_pos_diff, tvdUpSum_def]
  have hsub : tvdGtSet ω ω' ⊆ ω.support := fun x hx ↦
    (ω.mem_support_iff x).2 (lt_of_le_of_lt (ω'.nonneg x) (mem_tvdGtSet_iff.1 hx)).ne'
  rw [← Finset.sum_subset hsub (fun x _ hx ↦
    max_eq_right (sub_nonpos.2 (not_lt.1 (hx ∘ mem_tvdGtSet_iff.2))))]
  exact Finset.sum_congr rfl fun x hx ↦
    (max_eq_left (sub_nonneg.2 (mem_tvdGtSet_iff.1 hx).le)).symm

/-- Negative excess mass $X_{\downarrow}$ equals $\mathrm{tvd}(\omega, \omega')$. -/
theorem tvdDownSum_eq_tvDist {X : Type*} (ω ω' : FiniteProbMeasure X) :
    tvdDownSum ω ω' = ω.tvDist ω' := by
  have hset : tvdLtSet ω ω' = tvdGtSet ω' ω := by ext x; simp
  rw [tvdDownSum_def, hset, ← tvdUpSum_def, tvdUpSum_eq_tvDist, FiniteProbMeasure.tvDist_comm]

/-- Excess-mass characterization: $X^{\uparrow} = X_{\downarrow} = \mathrm{tvd}(\omega, \omega')$.
-/
theorem tvdLem {X : Type*} (ω ω' : FiniteProbMeasure X) :
    tvdUpSum ω ω' = tvdDownSum ω ω' ∧ tvdDownSum ω ω' = ω.tvDist ω' :=
  ⟨(tvdUpSum_eq_tvDist ω ω').trans (tvdDownSum_eq_tvDist ω ω').symm, tvdDownSum_eq_tvDist ω ω'⟩

/-- The explicit coupling `FiniteProbMeasure.tvdOptimalCoupling ω ω'` attains expected discrete
$\{0, 1\}$ distance equal to `ω.tvDist ω'`. -/
theorem tvdOptimalCoupling_expect_discrete {X : Type*} (ω ω' : FiniteProbMeasure X) :
    (ω.tvdOptimalCoupling ω').integral
      (fun p ↦ dist (BMetric.DiscreteMetric.toDiscrete p.1)
        (BMetric.DiscreteMetric.toDiscrete p.2)) = ω.tvDist ω' := by
  classical
  let ρ := ω.tvdOptimalCoupling ω'
  have hsub : ρ.support ⊆ ω.support ×ˢ ω'.support :=
    FiniteProbMeasure.support_subset_prod_of_mem_couplings
      (FiniteProbMeasure.tvdOptimalCoupling_mem_couplings ω ω')
  have hfn : (fun p : X × X ↦
        dist (BMetric.DiscreteMetric.toDiscrete p.1) (BMetric.DiscreteMetric.toDiscrete p.2)) =
      fun p : X × X ↦ (1 : ℝ) - if p.1 = p.2 then 1 else 0 := by
    ext p
    rw [BMetric.dist_discreteMetric, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      BMetric.discreteDist_eq_ite]
    split_ifs <;> norm_num
  rw [hfn, FiniteProbMeasure.integral_sub, FiniteProbMeasure.integral_const,
    FiniteProbMeasure.integral_eq_sum_of_support_subset ρ hsub,
    FiniteProbMeasure.tvDist_eq_one_sub_sum_min]
  congr 1; rw [Finset.sum_product]
  have hrow : ∀ x ∈ ω.support,
      ∑ y ∈ ω'.support, ρ.toFun (x, y) * (if x = y then (1 : ℝ) else 0) =
      if x ∈ ω'.support then min (ω.toFun x) (ω'.toFun x) else 0 := fun x _ ↦ by
    have hite : ∑ y ∈ ω'.support, ρ.toFun (x, y) * (if x = y then (1 : ℝ) else 0) =
        ∑ y ∈ ω'.support, if y = x then ρ.toFun (x, x) else 0 :=
      Finset.sum_congr rfl fun y _ ↦ by by_cases hxy : x = y <;> simp [hxy, eq_comm]
    rw [hite, Finset.sum_ite_eq']
    split_ifs with hx'
    · rw [FiniteProbMeasure.tvdOptimalCoupling_apply]
      have hzero : max (ω.toFun x - ω'.toFun x) 0 * max (ω'.toFun x - ω.toFun x) 0 = 0 := by
        rcases le_total (ω.toFun x) (ω'.toFun x) with h | h
        · rw [max_eq_right (sub_nonpos.2 h), zero_mul]
        · rw [max_eq_right (sub_nonpos.2 h), mul_zero]
      simp [hzero]
    · rfl
  rw [Finset.sum_congr rfl hrow, ← Finset.sum_filter, Finset.filter_mem_eq_inter]

/-- Total variation distance on any type $X$ equals both the coupling infimum for the discrete
$\{0, 1\}$-metric and the Kantorovich distance of pushforwards into `BMetric.DiscreteMetric X`. -/
theorem tvdDiscreteProp {X : Type*} (ω ω' : FiniteProbMeasure X) :
    ω.tvDist ω' = sInf { r : ℝ | ∃ τ ∈ ω.couplings ω',
      τ.integral (fun p ↦ dist (BMetric.DiscreteMetric.toDiscrete p.1)
        (BMetric.DiscreteMetric.toDiscrete p.2)) = r } ∧
    ω.tvDist ω' =
      dist (ω.map BMetric.DiscreteMetric.toDiscrete)
        (ω'.map BMetric.DiscreteMetric.toDiscrete) := by
  let ι : X → BMetric.DiscreteMetric X := BMetric.DiscreteMetric.toDiscrete
  refine ⟨le_antisymm ?_ ?_, FiniteProbMeasure.tvDist_eq_dist_discreteMetric ω ω'⟩
  · refine le_csInf ⟨_, ω.tvdOptimalCoupling ω',
      FiniteProbMeasure.tvdOptimalCoupling_mem_couplings ω ω', rfl⟩ fun r ⟨τ, hτ, hr⟩ ↦ ?_
    subst hr; rw [FiniteProbMeasure.tvDist_eq_dist_discreteMetric]
    refine (FiniteProbMeasure.dist_le_of_mem_couplings
      (FiniteProbMeasure.map_prod_mem_couplings hτ ι ι)).trans_eq ?_
    rw [FiniteProbMeasure.integral_map]; rfl
  · have hle : sInf { r : ℝ | ∃ τ ∈ ω.couplings ω',
        τ.integral (fun p ↦ dist (ι p.1) (ι p.2)) = r } ≤
        (ω.tvdOptimalCoupling ω').integral (fun p ↦ dist (ι p.1) (ι p.2)) :=
      csInf_le ⟨0, by rintro r ⟨τ, _, rfl⟩; exact τ.integral_nonneg fun _ _ ↦ dist_nonneg⟩
        ⟨ω.tvdOptimalCoupling ω', FiniteProbMeasure.tvdOptimalCoupling_mem_couplings ω ω', rfl⟩
    exact hle.trans_eq (tvdOptimalCoupling_expect_discrete ω ω')

/-- On any metric space carrying the discrete $\{0, 1\}$-metric, total variation distance coincides
with the Kantorovich distance. -/
theorem tvdDiscreteProp_of_discrete {X : Type*} [MetricSpace X] [DecidableEq X]
    (hdisc : ∀ x y : X, dist x y = if x = y then 0 else 1) (ω ω' : FiniteProbMeasure X) :
    ω.tvDist ω' = dist ω ω' :=
  FiniteProbMeasure.tvDist_eq_dist_of_discrete_metric hdisc ω ω'

/-- Support-diameter upper bound $d(\omega, \omega') \le D \cdot \mathrm{tvd}(\omega, \omega')$ with
$D = \max_{x \in \mathrm{supp}(\omega),\, x' \in \mathrm{supp}(\omega')} d_X(x, x')$. -/
theorem kantorovichTotalVariationProp {X : Type*} [MetricSpace X] (ω ω' : FiniteProbMeasure X) :
    dist ω ω' ≤ (ω.supportMaxDist ω') * ω.tvDist ω' :=
  FiniteProbMeasure.dist_le_supportMaxDist_mul_tvDist ω ω'

/-- Upper bound $d(\omega, \omega') \le D \cdot \mathrm{tvd}(\omega, \omega')$ whenever
$d_X(x, y) \le D$ for all $x \in \mathrm{supp}(\omega)$ and $y \in \mathrm{supp}(\omega')$. -/
theorem dist_le_of_forall_dist_le_mul_tvDist {X : Type*} [MetricSpace X]
    (ω ω' : FiniteProbMeasure X) (D : ℝ) (hD : ∀ x ∈ ω.support, ∀ y ∈ ω'.support, dist x y ≤ D) :
    dist ω ω' ≤ D * ω.tvDist ω' :=
  FiniteProbMeasure.dist_le_of_forall_dist_le_mul_tvDist ω ω' D hD

/-! ### Multiset-zip `mzip`, isometry theorem, and parallel multinomial law `pml` -/

private lemma finiteProb_map_eq_bind_dirac {A B : Type*} (μ : FiniteProbMeasure A) (f : A → B) :
    μ.map f = μ.bind (fun a ↦ FiniteProbMeasure.dirac (f a)) := by
  rw [FiniteProbMeasure.bind_eq_flatten_map]
  have hfn : (fun a ↦ FiniteProbMeasure.dirac (f a)) = FiniteProbMeasure.dirac ∘ f := rfl
  rw [hfn, ← FiniteProbMeasure.map_comp, FiniteProbMeasure.flatten_map_dirac]

private lemma finiteProb_bind_comm {A B C : Type*} (μ : FiniteProbMeasure A)
    (ν : FiniteProbMeasure B) (k : A → B → FiniteProbMeasure C) :
    μ.bind (fun a ↦ ν.bind (fun b ↦ k a b)) = ν.bind (fun b ↦ μ.bind (fun a ↦ k a b)) := by
  ext c; simp only [FiniteProbMeasure.bind_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

/-- Multiset-zip channel mapping $\varphi \in \mathcal{M}[K](X)$ and $\psi \in \mathcal{M}[K](Y)$
to the distribution over multiset couplings obtained by arranging, zipping, and accumulating. -/
noncomputable def mzip {K : ℕ} {X Y : Type*}
    (φ : KantorovichSym K X) (ψ : KantorovichSym K Y) :
    FiniteProbMeasure (KantorovichSym K (X × Y)) :=
  (((arr φ).prod (arr ψ)).map (fun q ↦ zipProd q.1 q.2)).map (acc K)

lemma mzip_def {K : ℕ} {X Y : Type*} (φ : KantorovichSym K X) (ψ : KantorovichSym K Y) :
    mzip φ ψ = (((arr φ).prod (arr ψ)).map (fun q ↦ zipProd q.1 q.2)).map (acc K) := by rfl

/-- Support characterization of `mzip φ ψ` as the exact fiber `dcplPair ⁻¹' {(φ, ψ)}`. -/
theorem mem_supp_mzip_iff {K : ℕ} {X Y : Type*}
    {φ : KantorovichSym K X} {ψ : KantorovichSym K Y} {τ : KantorovichSym K (X × Y)} :
    τ ∈ (mzip φ ψ).support ↔ dcplPair τ = (φ, ψ) := by
  classical
  rw [mzip_def, FiniteProbMeasure.map_comp, FiniteProbMeasure.support_map,
    FiniteProbMeasure.support_prod, Finset.mem_image]
  constructor
  · rintro ⟨⟨u, v⟩, huv, rfl⟩
    rw [Finset.mem_product, supp_arr, supp_arr] at huv
    simp [Function.comp_apply, decouple_acc_zip, huv.1, huv.2]
  · intro hτ
    obtain ⟨u, v, hu, hv, rfl⟩ := (decouple_preimage_eq φ ψ).subset hτ
    exact ⟨(u, v), Finset.mem_product.2 ⟨(supp_arr φ u).2 hu, (supp_arr ψ v).2 hv⟩, rfl⟩

/-- Every multiset in the support of `mzip φ ψ` decouples to `(φ, ψ)`. -/
theorem supp_mzip_subset_couplings {K : ℕ} {X Y : Type*}
    (φ : KantorovichSym K X) (ψ : KantorovichSym K Y) :
    ∀ τ ∈ (mzip φ ψ).support, dcplPair τ = (φ, ψ) := fun _ hτ ↦ mem_supp_mzip_iff.1 hτ

/-- Multiset-zip channel on $\ell^1$-product spaces, mapping `WithLp 1 (KantorovichSym K X ×
KantorovichSym K Y)` into `FiniteProbMeasure (KantorovichSym K (WithLp 1 (X × Y)))`. -/
noncomputable def mzipLp {K : ℕ} {X Y : Type*}
    (p : WithLp 1 (KantorovichSym K X × KantorovichSym K Y)) :
    FiniteProbMeasure (KantorovichSym K (WithLp 1 (X × Y))) :=
  (((arr p.fst).prodWithLp (arr p.snd)).map
    (fun q ↦ WithLp.toLp 1 (fun i ↦ WithLp.toLp 1 (q.fst i, q.snd i)))).map (acc K)

lemma mzipLp_def {K : ℕ} {X Y : Type*} (p : WithLp 1 (KantorovichSym K X × KantorovichSym K Y)) :
    mzipLp p = (((arr p.fst).prodWithLp (arr p.snd)).map
      (fun q ↦ WithLp.toLp 1 (fun i ↦ WithLp.toLp 1 (q.fst i, q.snd i)))).map (acc K) := by rfl

/-- `mzipLp p` equals the pushforward of `mzip p.fst p.snd` along
`KantorovichSym.map (WithLp.toLp 1)`. -/
theorem mzipLp_eq_map_mzip {K : ℕ} {X Y : Type*}
    (p : WithLp 1 (KantorovichSym K X × KantorovichSym K Y)) :
    mzipLp p = (mzip p.fst p.snd).map (KantorovichSym.map (WithLp.toLp 1)) := by
  rw [mzipLp_def, FiniteProbMeasure.prodWithLp_def, mzip_def, FiniteProbMeasure.map_comp,
    FiniteProbMeasure.map_comp, FiniteProbMeasure.map_comp, FiniteProbMeasure.map_comp]
  congr 1; refine funext fun ⟨u, v⟩ ↦ ?_; simp [Function.comp_apply, zipProd_apply]

private lemma map_eval_permChannel_congr {K : ℕ} {X : Type*}
    (u₀ : PiLp 1 (fun _ : Fin K ↦ X)) (i j : Fin K) :
    (FiniteProbMeasure.permChannel X K u₀).map (fun u ↦ u i) =
      (FiniteProbMeasure.permChannel X K u₀).map (fun u ↦ u j) := by
  let U := FiniteProbMeasure.uniformOfFinset (Finset.univ : Finset (Equiv.Perm (Fin K)))
    Finset.univ_nonempty
  let e : Equiv.Perm (Fin K) ≃ Equiv.Perm (Fin K) := Equiv.mulRight (Equiv.swap i j)
  have hUe : U.map e = U := by
    ext σ; have h1 := U.map_apply_of_injective e.injective (e.symm σ)
    rw [e.apply_symm_apply] at h1
    rw [h1, FiniteProbMeasure.uniformOfFinset_apply_of_mem Finset.univ_nonempty (Finset.mem_univ _),
      FiniteProbMeasure.uniformOfFinset_apply_of_mem Finset.univ_nonempty (Finset.mem_univ _)]
  rw [FiniteProbMeasure.permChannel_def, FiniteProbMeasure.map_comp, FiniteProbMeasure.map_comp]
  change U.map (fun σ ↦ u₀ (σ i)) = U.map (fun σ ↦ u₀ (σ j))
  conv_rhs => rw [← hUe, FiniteProbMeasure.map_comp]
  congr 1; ext σ; simp [e]

/-- Projecting the uniform arrangement distribution `arr φ` ($K > 0$) onto any coordinate
$i \in \mathrm{Fin}\,K$ yields the frequentist learning distribution `flrn φ`. -/
theorem map_eval_arr {K : ℕ} [NeZero K] {X : Type*} (φ : KantorovichSym K X) (i : Fin K) :
    (arr φ).map (fun u ↦ u i) = flrn φ := by
  classical
  have hcongr : ∀ j : Fin K, (arr φ).map (fun u ↦ u j) = (arr φ).map (fun u ↦ u i) := fun j ↦ by
    obtain ⟨u₀, rfl⟩ := acc_surjective K X φ; rw [arr_acc]
    exact map_eval_permChannel_congr u₀ j i
  ext (x : X)
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne K)
  have hsum_lhs : ∑ j : Fin K, ((arr φ).map (fun u ↦ u j)).toFun x =
      (K : ℝ) * ((arr φ).map (fun u ↦ u i)).toFun x := by simp_rw [hcongr]; simp
  have hsum_rhs : ∑ j : Fin K, ((arr φ).map (fun u ↦ u j)).toFun x = (φ.count x : ℝ) := by
    simp_rw [FiniteProbMeasure.map_apply, Finset.sum_filter]; rw [Finset.sum_comm]
    have hinner : ∀ u ∈ (arr φ).support,
        (∑ j : Fin K, if u j = x then (arr φ).toFun u else 0) =
          (arr φ).toFun u * (φ.count x : ℝ) := fun u hu ↦ by
      have hc : (Finset.univ.filter (fun j : Fin K ↦ u j = x)).card = φ.count x := by
        rw [← (supp_arr φ u).1 hu, count_acc]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hc, mul_comm]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, (arr φ).sum_support_eq_one, one_mul]
  rw [flrn_apply, eq_div_iff hK, mul_comm, ← hsum_lhs, hsum_rhs]

/-- Kleisli extension of frequentist learning `flrn` along `mzip φ ψ` ($K > 0$) equals the
independent product `(flrn φ).prod (flrn ψ)`. -/
theorem bind_flrn_mzip {K : ℕ} [NeZero K] {X Y : Type*}
    (φ : KantorovichSym K X) (ψ : KantorovichSym K Y) :
    (mzip φ ψ).bind flrn = (flrn φ).prod (flrn ψ) := by
  let V := FiniteProbMeasure.uniformOfFinset (Finset.univ : Finset (Fin K)) Finset.univ_nonempty
  rw [mzip_def, FiniteProbMeasure.bind_map, FiniteProbMeasure.bind_map]
  have hfn : ((flrn ∘ acc K) ∘ fun q : PiLp 1 (fun _ : Fin K ↦ X) × PiLp 1 (fun _ : Fin K ↦ Y) ↦
      zipProd q.1 q.2) = fun q ↦ V.bind (fun i ↦ FiniteProbMeasure.dirac (q.1 i, q.2 i)) := by
    ext q p; change (flrn (acc K (zipProd q.1 q.2))).toFun p = _
    rw [flrn_acc_eq_empiricalOfFn, FiniteProbMeasure.empiricalOfFn_def,
      ← finiteProb_map_eq_bind_dirac]
    simp only [zipProd_apply]; rfl
  rw [hfn, finiteProb_bind_comm]
  have hstep : ∀ i : Fin K,
      ((arr φ).prod (arr ψ)).bind (fun q ↦ FiniteProbMeasure.dirac (q.1 i, q.2 i)) =
        (flrn φ).prod (flrn ψ) := fun i ↦ by
    rw [← finiteProb_map_eq_bind_dirac]
    change ((arr φ).prod (arr ψ)).map (Prod.map (fun u ↦ u i) (fun v ↦ v i)) = _
    rw [FiniteProbMeasure.map_prod_map, map_eval_arr φ i, map_eval_arr ψ i]
  simp_rw [hstep]; ext p
  rw [FiniteProbMeasure.bind_apply, ← Finset.sum_mul, V.sum_support_eq_one, one_mul]

/-- Kleisli extension of `flrn` along `mzip φ ψ` ($K > 0$) equals `flrn (φ.prod ψ)`. -/
theorem bind_flrn_mzip_eq_flrn_prod {K : ℕ} [NeZero K] {X Y : Type*}
    (φ : KantorovichSym K X) (ψ : KantorovichSym K Y) :
    (mzip φ ψ).bind flrn = flrn (φ.prod ψ) := by rw [bind_flrn_mzip, flrn_prod]

/-- Kleisli extension of frequentist learning `flrn` along `mzipLp p` ($K > 0$) equals the
$\ell^1$-product `(flrn p.fst).prodWithLp (flrn p.snd)`. -/
theorem bind_flrn_mzipLp {K : ℕ} [NeZero K] {X Y : Type*}
    (p : WithLp 1 (KantorovichSym K X × KantorovichSym K Y)) :
    (mzipLp p).bind flrn = (flrn p.fst).prodWithLp (flrn p.snd) := by
  rw [mzipLp_eq_map_mzip, FiniteProbMeasure.bind_map]
  have hfn : flrn ∘ KantorovichSym.map (K := K) (WithLp.toLp 1 : X × Y → WithLp 1 (X × Y)) =
      fun τ ↦ (flrn τ).map (WithLp.toLp 1) := funext fun τ ↦ flrn_map (WithLp.toLp 1) τ
  rw [hfn, ← FiniteProbMeasure.map_bind, bind_flrn_mzip, FiniteProbMeasure.prodWithLp_def]

/-- The multiset-zip channel `mzipLp` on $\ell^1$-products is $1$-Lipschitz for all $K$. -/
theorem lipschitzWith_one_mzipLp {K : ℕ} {X Y : Type*} [MetricSpace X] [MetricSpace Y] :
    LipschitzWith 1 (mzipLp (K := K) (X := X) (Y := Y)) := by
  by_cases hK : K = 0
  · subst hK; refine LipschitzWith.mk_one fun p q ↦ ?_
    obtain rfl : p = q := by
      rw [WithLp.ext_iff]; exact Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    simp
  · have : NeZero K := ⟨hK⟩
    have hf₁ : LipschitzWith K
        (fun p : WithLp 1 (KantorovichSym K X × KantorovichSym K Y) ↦
          WithLp.toLp 1 (arr p.fst, arr p.snd)) := by
      simpa using metLipProdLem_prodMap (lipschitzWith_arr K X) (lipschitzWith_arr K Y)
    have hf₂ : LipschitzWith 1
        (fun r : WithLp 1 (FiniteProbMeasure (PiLp 1 (fun _ : Fin K ↦ X)) ×
          FiniteProbMeasure (PiLp 1 (fun _ : Fin K ↦ Y))) ↦ r.fst.prodWithLp r.snd) :=
      (FiniteProbMeasure.isometry_prodWithLp _ _).lipschitzWith
    have hf₃ : LipschitzWith 1
        (fun μ : FiniteProbMeasure (WithLp 1 (PiLp 1 (fun _ : Fin K ↦ X) ×
          PiLp 1 (fun _ : Fin K ↦ Y))) ↦ μ.map (zipPiLpEquiv X Y K)) :=
      FiniteProbMeasure.lipschitzWith_map (zipPiLpEquiv X Y K).isometry.lipschitzWith
    have hf₄ : LipschitzWith (1 / (K : ℝ≥0))
        (fun μ : FiniteProbMeasure (PiLp 1 (fun _ : Fin K ↦ WithLp 1 (X × Y))) ↦
          μ.map (acc K (X := WithLp 1 (X × Y)))) :=
      FiniteProbMeasure.lipschitzWith_map (lipschitzWith_acc K (WithLp 1 (X × Y)))
    have hcomp := hf₄.comp (hf₃.comp (hf₂.comp hf₁))
    rw [one_mul, one_mul, one_div, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hK),
      zipPiLpEquiv_def] at hcomp
    exact hcomp

/-- The multiset-zip channel `mzipLp` on $\ell^1$-products is short for every $K \in \mathbb{N}$. -/
theorem mzipProp_short {K : ℕ} {X Y : Type*} [MetricSpace X] [MetricSpace Y] :
    IsShort (mzipLp (K := K) (X := X) (Y := Y)) :=
  isShort_iff_lipschitzWith_one.2 lipschitzWith_one_mzipLp

/-- The multiset-zip channel `mzipLp` is an isometry from
`WithLp 1 (KantorovichSym K X × KantorovichSym K Y)` to
`FiniteProbMeasure (KantorovichSym K (WithLp 1 (X × Y)))` for every $K \in \mathbb{N}$. -/
theorem mzipProp_isometry {K : ℕ} {X Y : Type*} [MetricSpace X] [MetricSpace Y] :
    Isometry (mzipLp (K := K) (X := X) (Y := Y)) := by
  refine Isometry.of_dist_eq fun p q ↦ le_antisymm (mzipProp_short p q) ?_
  by_cases hK : K = 0
  · subst hK
    obtain rfl : p = q := by
      rw [WithLp.ext_iff]; exact Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    simp
  · have : NeZero K := ⟨hK⟩
    calc dist p q = dist p.fst q.fst + dist p.snd q.snd := productMetricEqn p q
      _ = dist (flrn p.fst) (flrn q.fst) + dist (flrn p.snd) (flrn q.snd) := by
            rw [dist_flrn, dist_flrn]
      _ = dist ((flrn p.fst).prodWithLp (flrn p.snd))
            ((flrn q.fst).prodWithLp (flrn q.snd)) := (dist_prodWithLp _ _ _ _).symm
      _ ≤ dist (mzipLp p) (mzipLp q) :=
            dist_le_of_bind_flrn_eq_self (bind_flrn_mzipLp p) (bind_flrn_mzipLp q)

/-- $K$-ary $\ell^1$-product tensor $\bigotimes : \mathcal{D}(X)^K \to \mathcal{D}(X^K)$ mapping a
tuple of distributions $u$ to their independent product on `PiLp 1 (fun _ : Fin K ↦ X)`. -/
noncomputable def piFinLpDist {K : ℕ} {X : Type*}
    (u : PiLp 1 (fun _ : Fin K ↦ FiniteProbMeasure X)) :
    FiniteProbMeasure (PiLp 1 (fun _ : Fin K ↦ X)) :=
  (FiniteProbMeasure.piFin (fun i ↦ u i)).map (WithLp.toLp 1)

lemma piFinLpDist_def {K : ℕ} {X : Type*} (u : PiLp 1 (fun _ : Fin K ↦ FiniteProbMeasure X)) :
    piFinLpDist u = (FiniteProbMeasure.piFin (fun i ↦ u i)).map (WithLp.toLp 1) := by rfl

@[simp, grind =]
lemma piFinLpDist_apply {K : ℕ} {X : Type*}
    (u : PiLp 1 (fun _ : Fin K ↦ FiniteProbMeasure X)) (x : PiLp 1 (fun _ : Fin K ↦ X)) :
    (piFinLpDist u).toFun x = ∏ i : Fin K, (u i).toFun (x i) := by
  rw [piFinLpDist_def,
    FiniteProbMeasure.map_apply_of_injective (FiniteProbMeasure.piFin (fun i ↦ u i))
      (WithLp.toLp_injective 1) x.ofLp,
    FiniteProbMeasure.piFin_apply]

private lemma map_appendPiLpEquiv_piFinLpDist {K L : ℕ} {X : Type*} [MetricSpace X]
    (u : PiLp 1 (fun _ : Fin K ↦ FiniteProbMeasure X))
    (v : PiLp 1 (fun _ : Fin L ↦ FiniteProbMeasure X)) :
    ((piFinLpDist u).prodWithLp (piFinLpDist v)).map (appendPiLpEquiv X K L) =
      piFinLpDist (appendPiLpEquiv (FiniteProbMeasure X) K L (WithLp.toLp 1 (u, v))) := by
  ext z; obtain ⟨p, rfl⟩ := (appendPiLpEquiv X K L).surjective z
  rw [FiniteProbMeasure.map_apply_of_injective _ (appendPiLpEquiv X K L).injective,
    FiniteProbMeasure.prodWithLp_apply, piFinLpDist_apply, piFinLpDist_apply, piFinLpDist_apply]
  simpa using
    (Fin.prod_univ_add (fun k ↦ (Fin.append u v k).toFun (Fin.append p.fst p.snd k))).symm

private lemma piFinLpDist_one_eq_piFinLp {X : Type*}
    (w : PiLp 1 (fun _ : Fin 1 ↦ FiniteProbMeasure X)) :
    piFinLpDist w = (w 0).piFinLp 1 := by
  ext z
  rw [piFinLpDist_apply, FiniteProbMeasure.piFinLp_apply, Fin.prod_univ_one, Fin.prod_univ_one]

/-- The $K$-ary $\ell^1$-product tensor `piFinLpDist` is an isometry for every $K \in \mathbb{N}$.
-/
theorem isometry_piFinLpDist {K : ℕ} {X : Type*} [MetricSpace X] :
    Isometry (piFinLpDist (K := K) (X := X)) := by
  induction K with
  | zero =>
    refine Isometry.of_dist_eq fun u v ↦ ?_
    obtain rfl : u = v := by ext i; exact i.elim0
    simp
  | succ K ih =>
    refine Isometry.of_dist_eq fun u v ↦ ?_
    let pu := (appendPiLpEquiv (FiniteProbMeasure X) K 1).symm u
    let pv := (appendPiLpEquiv (FiniteProbMeasure X) K 1).symm v
    have hu : u = appendPiLpEquiv (FiniteProbMeasure X) K 1 (WithLp.toLp 1 (pu.fst, pu.snd)) :=
      ((appendPiLpEquiv (FiniteProbMeasure X) K 1).apply_symm_apply u).symm
    have hv : v = appendPiLpEquiv (FiniteProbMeasure X) K 1 (WithLp.toLp 1 (pv.fst, pv.snd)) :=
      ((appendPiLpEquiv (FiniteProbMeasure X) K 1).apply_symm_apply v).symm
    have hmap : dist (piFinLpDist u) (piFinLpDist v) =
        dist ((piFinLpDist pu.fst).prodWithLp (piFinLpDist pu.snd))
          ((piFinLpDist pv.fst).prodWithLp (piFinLpDist pv.snd)) := by
      conv_lhs =>
        rw [hu, hv, ← map_appendPiLpEquiv_piFinLpDist, ← map_appendPiLpEquiv_piFinLpDist]
      exact (FiniteProbMeasure.isometry_map (appendPiLpEquiv X K 1).isometry).dist_eq _ _
    have hone : dist (piFinLpDist pu.snd) (piFinLpDist pv.snd) = dist pu.snd pv.snd := by
      rw [piFinLpDist_one_eq_piFinLp, piFinLpDist_one_eq_piFinLp, FiniteProbMeasure.dist_piFinLp,
        Nat.cast_one, one_mul, productMetricEqn_piLp, Fin.sum_univ_one]
    rw [hmap, dist_prodWithLp, ih.dist_eq, hone, ← productMetricEqn]
    exact (appendPiLpEquiv (FiniteProbMeasure X) K 1).symm.isometry.dist_eq u v

/-- The $K$-ary $\ell^1$-product tensor `piFinLpDist` is short for every $K \in \mathbb{N}$. -/
theorem isShort_piFinLpDist {K : ℕ} {X : Type*} [MetricSpace X] :
    IsShort (piFinLpDist (K := K) (X := X)) := Isometry.isShort isometry_piFinLpDist

/-- Parallel multinomial distributive law $\mathrm{pml} : \mathcal{M}[K](\mathcal{D}(X)) \to
\mathcal{D}(\mathcal{M}[K](X))$ defined by arranging $\Phi$, taking the $K$-ary product tensor, and
accumulating. -/
noncomputable def pml {K : ℕ} {X : Type*} (Φ : KantorovichSym K (FiniteProbMeasure X)) :
    FiniteProbMeasure (KantorovichSym K X) :=
  ((arr Φ).bind piFinLpDist).map (acc K)

lemma pml_def {K : ℕ} {X : Type*} (Φ : KantorovichSym K (FiniteProbMeasure X)) :
    pml Φ = ((arr Φ).bind piFinLpDist).map (acc K) := by rfl

/-- The parallel multinomial distributive law `pml` is $1$-Lipschitz for every $K \in \mathbb{N}$.
-/
theorem lipschitzWith_one_pml {K : ℕ} {X : Type*} [MetricSpace X] :
    LipschitzWith 1 (pml (K := K) (X := X)) := by
  by_cases hK : K = 0
  · subst hK; refine LipschitzWith.mk_one fun Φ Ψ ↦ ?_
    obtain rfl : Φ = Ψ := Subsingleton.elim Φ Ψ; simp
  · have : NeZero K := ⟨hK⟩
    have hf₁ : LipschitzWith K (arr (K := K) (X := FiniteProbMeasure X)) :=
      lipschitzWith_arr K (FiniteProbMeasure X)
    have hf₂ : LipschitzWith 1
        (fun M : FiniteProbMeasure (PiLp 1 (fun _ : Fin K ↦ FiniteProbMeasure X)) ↦
          M.bind piFinLpDist) :=
      FiniteProbMeasure.lipschitzWith_bind (isShort_iff_lipschitzWith_one.1 isShort_piFinLpDist)
    have hf₃ : LipschitzWith (1 / (K : ℝ≥0))
        (fun μ : FiniteProbMeasure (PiLp 1 (fun _ : Fin K ↦ X)) ↦ μ.map (acc K (X := X))) :=
      FiniteProbMeasure.lipschitzWith_map (lipschitzWith_acc K X)
    have hcomp := hf₃.comp (hf₂.comp hf₁)
    rwa [one_mul, one_div, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hK)] at hcomp

/-- The parallel multinomial distributive law `pml` is short for every $K \in \mathbb{N}$. -/
theorem isShort_pml {K : ℕ} {X : Type*} [MetricSpace X] : IsShort (pml (K := K) (X := X)) :=
  isShort_iff_lipschitzWith_one.2 lipschitzWith_one_pml

end

end Papers.arxiv_2405_18182
