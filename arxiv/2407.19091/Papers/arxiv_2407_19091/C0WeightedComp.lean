module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nilson C. Bernardes, Fernanda M.
   Vasconcellos, "Li-Yorke Chaotic Weighted Composition Operators", arXiv:2407.19091,
   https://arxiv.org/abs/2407.19091. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.LinearDynamics.Chaos.LiYorke
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Topology.Maps.Proper.Basic
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.UrysohnsLemma

/-!
# Li-Yorke Chaotic Weighted Composition Operators on $C_0(X)$

This module formalizes weighted composition operators on $C_0(X)$ spaces and their
characterization of Li-Yorke chaos from Bernardes and Vasconcellos, "Li-Yorke Chaotic Weighted
Composition Operators" (`arXiv:2407.19091`), using only standard Lean axioms.

## Main declarations

- `Papers.arxiv_2407_19091.subsetSupNormENNReal`, `Papers.arxiv_2407_19091.subsetSupNorm`:
  supremum norm of a function over a subset $B \subseteq X$ ($0$ on $\varnothing$).
- `Papers.arxiv_2407_19091.wIter`: iterated weight products $w^{(n)}$ along $f$.
- `Papers.arxiv_2407_19091.isContinuousMul_c0_iff`: multiplication by continuous $w$ preserves
  $C_0(X, \mathbb{K})$ iff $w$ is bounded.
- `Papers.arxiv_2407_19091.Condition1`, `Papers.arxiv_2407_19091.weightedComp_c0_iff`,
  `Papers.arxiv_2407_19091.weightedCompC0Op`, `Papers.arxiv_2407_19091.compC0Op`:
  boundedness characterization and operator definitions for $C_{w,f}$ and $C_f$ on $C_0(X)$.
- `Papers.arxiv_2407_19091.mainLYCX`, `Papers.arxiv_2407_19091.mainLYCX_ennreal`,
  `Papers.arxiv_2407_19091.mainLYCX_iff_liminf_closure`: characterizations of Li-Yorke chaos for
  $C_{w,f}$ on $C_0(X, \mathbb{K})$.
- `Papers.arxiv_2407_19091.not_isLiYorkeChaotic_compC0Op`: unweighted composition operators on
  $C_0(X, \mathbb{K})$ are never Li-Yorke chaotic.
- `Papers.arxiv_2407_19091.exists_liYorkeChaotic_weightedCompC0Op`,
  `Papers.arxiv_2407_19091.exists_not_liYorkeChaotic_weightedCompC0Op`: non-vacuity witnesses.

## Source correspondence

Corresponds to Section `\ref{Section2}` of `main.tex`:
- Multiplier characterization (`\eqref{wf1}`): `isContinuousMul_c0_iff`.
- Boundedness condition (`\eqref{Condition1}`) and $C_{w,f}$, $C_f$: `Condition1`,
  `weightedComp_c0_iff`, `weightedCompC0Op`, `compC0Op`, `c0_weight_properties`.
- Main characterization (`\ref{MainLYCX}`), unweighted corollary, and liminf-closure remark:
  `mainLYCX`, `mainLYCX_ennreal`, `not_isLiYorkeChaotic_compC0Op`, `mainLYCX_iff_liminf_closure`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_19091

open Dynamics Filter Set Topology
open scoped ENNReal ZeroAtInfty

section SubsetSupNorm

variable {X E : Type*} [SeminormedAddCommGroup E]

/-- Extended nonnegative supremum norm $\sup_{x \in B} \|\varphi(x)\|$ on $B \subseteq X$,
evaluating to $0$ when $B = \varnothing$ and $\top$ when unbounded on $B$. -/
noncomputable def subsetSupNormENNReal (φ : X → E) (B : Set X) : ℝ≥0∞ :=
  ⨆ x ∈ B, (‖φ x‖₊ : ℝ≥0∞)

/-- Definitional equality for `subsetSupNormENNReal`. -/
theorem subsetSupNormENNReal_def (φ : X → E) (B : Set X) :
    subsetSupNormENNReal φ B = ⨆ x ∈ B, (‖φ x‖₊ : ℝ≥0∞) := by unfold subsetSupNormENNReal; rfl

@[simp] theorem subsetSupNormENNReal_empty (φ : X → E) :
    subsetSupNormENNReal φ ∅ = 0 := by simp [subsetSupNormENNReal]

@[simp] theorem subsetSupNormENNReal_zero (B : Set X) :
    subsetSupNormENNReal (0 : X → E) B = 0 := by simp [subsetSupNormENNReal]

/-- Each pointwise norm on $B$ is bounded by `subsetSupNormENNReal`. -/
theorem coe_nnnorm_le_subsetSupNormENNReal {φ : X → E} {B : Set X} {x : X} (hx : x ∈ B) :
    (‖φ x‖₊ : ℝ≥0∞) ≤ subsetSupNormENNReal φ B := by
  unfold subsetSupNormENNReal; exact le_iSup₂ (f := fun x (_ : x ∈ B) ↦ (‖φ x‖₊ : ℝ≥0∞)) x hx

/-- Upper bound characterization for `subsetSupNormENNReal`. -/
theorem subsetSupNormENNReal_le_iff {φ : X → E} {B : Set X} {c : ℝ≥0∞} :
    subsetSupNormENNReal φ B ≤ c ↔ ∀ x ∈ B, (‖φ x‖₊ : ℝ≥0∞) ≤ c := by
  unfold subsetSupNormENNReal; exact iSup₂_le_iff

/-- Monotonicity of `subsetSupNormENNReal` with respect to set inclusion. -/
theorem subsetSupNormENNReal_mono {B₁ B₂ : Set X} (h : B₁ ⊆ B₂) (φ : X → E) :
    subsetSupNormENNReal φ B₁ ≤ subsetSupNormENNReal φ B₂ :=
  subsetSupNormENNReal_le_iff.mpr fun _ hx ↦ coe_nnnorm_le_subsetSupNormENNReal (h hx)

/-- Homogeneity of `subsetSupNormENNReal` under scalar multiplication. -/
theorem subsetSupNormENNReal_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E]
    [NormSMulClass 𝕜 E] (c : 𝕜) (φ : X → E) (B : Set X) :
    subsetSupNormENNReal (fun x ↦ c • φ x) B = (‖c‖₊ : ℝ≥0∞) * subsetSupNormENNReal φ B := by
  simp only [subsetSupNormENNReal, nnNorm_smul, ENNReal.coe_mul, ENNReal.mul_iSup]

/-- Submultiplicativity of `subsetSupNormENNReal` for pointwise products. -/
theorem subsetSupNormENNReal_mul_le {𝕜 : Type*} [NormedRing 𝕜] (φ ψ : X → 𝕜) (B : Set X) :
    subsetSupNormENNReal (fun x ↦ φ x * ψ x) B ≤
      subsetSupNormENNReal φ B * subsetSupNormENNReal ψ B :=
  subsetSupNormENNReal_le_iff.mpr fun _ hx ↦
    (by exact_mod_cast nnNorm_mul_le (φ _) (ψ _) :
      (‖φ _ * ψ _‖₊ : ℝ≥0∞) ≤ (‖φ _‖₊ : ℝ≥0∞) * (‖ψ _‖₊ : ℝ≥0∞)).trans
      (mul_le_mul' (coe_nnnorm_le_subsetSupNormENNReal hx) (coe_nnnorm_le_subsetSupNormENNReal hx))

/-- If $\|\varphi\|$ is bounded above on $B$, then `subsetSupNormENNReal φ B < ⊤`. -/
theorem subsetSupNormENNReal_lt_top_of_bddAbove {φ : X → E} {B : Set X}
    (hB : BddAbove ((fun x ↦ ‖φ x‖) '' B)) : subsetSupNormENNReal φ B < ⊤ := by
  obtain ⟨C, hC⟩ := hB
  refine (subsetSupNormENNReal_le_iff.mpr fun x hx ↦ ?_).trans_lt (ENNReal.ofReal_lt_top (r := C))
  rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (hC ⟨x, hx, rfl⟩)

/-- `subsetSupNormENNReal φ B` is finite iff $\|\varphi\|$ is bounded above on $B$. -/
theorem subsetSupNormENNReal_lt_top_iff {φ : X → E} {B : Set X} :
    subsetSupNormENNReal φ B < ⊤ ↔ BddAbove ((fun x ↦ ‖φ x‖) '' B) := by
  refine ⟨fun h ↦ ⟨(subsetSupNormENNReal φ B).toReal, ?_⟩, subsetSupNormENNReal_lt_top_of_bddAbove⟩
  rintro _ ⟨x, hx, rfl⟩; dsimp only; rw [← coe_nnNorm (φ x), ← ENNReal.coe_toReal]
  exact ENNReal.toReal_mono h.ne (coe_nnnorm_le_subsetSupNormENNReal hx)

/-- Real-valued supremum norm $\|\varphi\|_B := \sup_{x \in B} \|\varphi(x)\|$ on $B \subseteq X$,
evaluating to $0$ on $\varnothing$. -/
noncomputable def subsetSupNorm (φ : X → E) (B : Set X) : ℝ :=
  (subsetSupNormENNReal φ B).toReal

/-- Definitional equality for `subsetSupNorm`. -/
theorem subsetSupNorm_def (φ : X → E) (B : Set X) :
    subsetSupNorm φ B = (subsetSupNormENNReal φ B).toReal := by unfold subsetSupNorm; rfl

@[simp] theorem subsetSupNorm_empty (φ : X → E) : subsetSupNorm φ ∅ = 0 := by simp [subsetSupNorm]

@[simp] theorem subsetSupNorm_zero (B : Set X) :
    subsetSupNorm (0 : X → E) B = 0 := by simp [subsetSupNorm]

/-- The subset supremum norm is always nonnegative. -/
theorem subsetSupNorm_nonneg (φ : X → E) (B : Set X) :
    0 ≤ subsetSupNorm φ B := by unfold subsetSupNorm; exact ENNReal.toReal_nonneg

/-- Pointwise bound by `subsetSupNorm` when `subsetSupNormENNReal` is finite. -/
theorem le_subsetSupNorm {φ : X → E} {B : Set X} (hbdd : subsetSupNormENNReal φ B < ⊤)
    {x : X} (hx : x ∈ B) : ‖φ x‖ ≤ subsetSupNorm φ B := by
  rw [subsetSupNorm_def, ← coe_nnNorm (φ x), ← ENNReal.coe_toReal]
  exact ENNReal.toReal_mono hbdd.ne (coe_nnnorm_le_subsetSupNormENNReal hx)

/-- Pointwise bound by `subsetSupNorm` under an explicit `BddAbove` hypothesis. -/
theorem le_subsetSupNorm_of_bddAbove {φ : X → E} {B : Set X}
    (hbdd : BddAbove ((fun x ↦ ‖φ x‖) '' B)) {x : X} (hx : x ∈ B) : ‖φ x‖ ≤ subsetSupNorm φ B :=
  le_subsetSupNorm (subsetSupNormENNReal_lt_top_of_bddAbove hbdd) hx

/-- Upper bound for `subsetSupNorm` from a uniform nonnegative pointwise bound on $B$. -/
theorem subsetSupNorm_le {φ : X → E} {B : Set X} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x ∈ B, ‖φ x‖ ≤ C) : subsetSupNorm φ B ≤ C := by
  rw [subsetSupNorm_def, ← ENNReal.toReal_ofReal hC]
  refine ENNReal.toReal_mono ENNReal.ofReal_ne_top (subsetSupNormENNReal_le_iff.mpr fun x hx ↦ ?_)
  rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (h x hx)

/-- Monotonicity of `subsetSupNorm` when the larger set has finite supremum norm. -/
theorem subsetSupNorm_mono {φ : X → E} {B₁ B₂ : Set X} (h : B₁ ⊆ B₂)
    (hbdd : subsetSupNormENNReal φ B₂ < ⊤) : subsetSupNorm φ B₁ ≤ subsetSupNorm φ B₂ := by
  rw [subsetSupNorm_def, subsetSupNorm_def]
  exact ENNReal.toReal_mono hbdd.ne (subsetSupNormENNReal_mono h φ)

/-- Homogeneity of `subsetSupNorm` under scalar multiplication. -/
theorem subsetSupNorm_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E]
    [NormSMulClass 𝕜 E] (c : 𝕜) (φ : X → E) (B : Set X) :
    subsetSupNorm (fun x ↦ c • φ x) B = ‖c‖ * subsetSupNorm φ B := by
  rw [subsetSupNorm_def, subsetSupNormENNReal_smul, ENNReal.toReal_mul]; rfl

/-- Submultiplicativity of `subsetSupNorm` when both factors are bounded on $B$. -/
theorem subsetSupNorm_mul_le {𝕜 : Type*} [NormedRing 𝕜] {φ ψ : X → 𝕜} {B : Set X}
    (hφ : subsetSupNormENNReal φ B < ⊤) (hψ : subsetSupNormENNReal ψ B < ⊤) :
    subsetSupNorm (fun x ↦ φ x * ψ x) B ≤ subsetSupNorm φ B * subsetSupNorm ψ B := by
  rw [subsetSupNorm_def, subsetSupNorm_def, subsetSupNorm_def, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hφ.ne hψ.ne) (subsetSupNormENNReal_mul_le φ ψ B)

/-- For $\varphi \in C_0(X, E)$, `subsetSupNormENNReal φ B` is bounded by $\|\varphi\|$. -/
theorem subsetSupNormENNReal_c0_le [TopologicalSpace X] (φ : C₀(X, E)) (B : Set X) :
    subsetSupNormENNReal (φ : X → E) B ≤ (‖φ‖₊ : ℝ≥0∞) :=
  subsetSupNormENNReal_le_iff.mpr fun x _ ↦
    ENNReal.coe_le_coe.mpr (ZeroAtInftyContinuousMap.norm_coe_le_norm φ x)

/-- For $\varphi \in C_0(X, E)$, `subsetSupNormENNReal φ B` is always finite. -/
theorem subsetSupNormENNReal_c0_lt_top [TopologicalSpace X] (φ : C₀(X, E)) (B : Set X) :
    subsetSupNormENNReal (φ : X → E) B < ⊤ :=
  (subsetSupNormENNReal_c0_le φ B).trans_lt ENNReal.coe_lt_top

/-- For $\varphi \in C_0(X, E)$, `subsetSupNorm φ B` is bounded by $\|\varphi\|$. -/
theorem subsetSupNorm_c0_le [TopologicalSpace X] (φ : C₀(X, E)) (B : Set X) :
    subsetSupNorm (φ : X → E) B ≤ ‖φ‖ :=
  subsetSupNorm_le (norm_nonneg φ) fun x _ ↦ ZeroAtInftyContinuousMap.norm_coe_le_norm φ x

end SubsetSupNorm

section WeightIteration

variable {X M : Type*} [CommMonoid M]

/-- Iterated weight product $w^{(n)}(x) = \prod_{k=0}^{n-1} w(f^k(x))$ along $f$. -/
def wIter (w : X → M) (f : X → X) (n : ℕ) (x : X) : M := ∏ k ∈ Finset.range n, w (f^[k] x)

/-- Definitional equality for `wIter`. -/
theorem wIter_def (w : X → M) (f : X → X) (n : ℕ) (x : X) :
    wIter w f n x = ∏ k ∈ Finset.range n, w (f^[k] x) := by unfold wIter; rfl

@[simp] theorem wIter_zero (w : X → M) (f : X → X) (x : X) : wIter w f 0 x = 1 := by simp [wIter]

@[simp] theorem wIter_one (w : X → M) (f : X → X) (x : X) : wIter w f 1 x = w x := by simp [wIter]

/-- Successor recurrence for `wIter`: $w^{(n+1)}(x) = w^{(n)}(x) \cdot w(f^n(x))$. -/
theorem wIter_succ (w : X → M) (f : X → X) (n : ℕ) (x : X) :
    wIter w f (n + 1) x = wIter w f n x * w (f^[n] x) := by simp [wIter, Finset.prod_range_succ]

/-- Shifted successor recurrence for `wIter`: $w^{(n+1)}(x) = w(x) \cdot w^{(n)}(f(x))$. -/
theorem wIter_succ' (w : X → M) (f : X → X) (n : ℕ) (x : X) :
    wIter w f (n + 1) x = w x * wIter w f n (f x) := by
  simp only [wIter, Finset.prod_range_succ', Function.iterate_zero, id_eq,
    Function.iterate_succ_apply, mul_comm]

/-- Cocycle identity for `wIter`: $w^{(m+n)}(x) = w^{(m)}(x) \cdot w^{(n)}(f^m(x))$. -/
theorem wIter_add (w : X → M) (f : X → X) (m n : ℕ) (x : X) :
    wIter w f (m + n) x = wIter w f m x * wIter w f n (f^[m] x) := by
  simp only [wIter, Finset.prod_range_add]
  congr 1; refine Finset.prod_congr rfl fun k _ ↦ ?_; rw [add_comm m k, Function.iterate_add_apply]

@[simp] theorem wIter_const_one (f : X → X) (n : ℕ) (x : X) :
    wIter (fun _ : X ↦ (1 : M)) f n x = 1 := by simp [wIter]

/-- Continuity of `wIter w f n` when $w$ and $f$ are continuous. -/
theorem continuous_wIter [TopologicalSpace X] [TopologicalSpace M] [ContinuousMul M]
    {w : X → M} (hw : Continuous w) {f : X → X} (hf : Continuous f) (n : ℕ) :
    Continuous (wIter w f n) := by
  induction n with
  | zero => rw [show wIter w f 0 = fun _ ↦ 1 from funext (wIter_zero w f)]; exact continuous_const
  | succ n ih =>
    unfold wIter at ih ⊢; simp only [Finset.prod_range_succ]; exact ih.mul (hw.comp (hf.iterate n))

/-- If $\|w(x)\| \le C$ everywhere with $C \ge 0$, then $\|w^{(n)}(x)\| \le C^n$. -/
theorem norm_wIter_le_pow {𝕜 : Type*} [NormedCommRing 𝕜] [NormOneClass 𝕜]
    {w : X → 𝕜} {C : ℝ} (hC : 0 ≤ C) (hwC : ∀ x : X, ‖w x‖ ≤ C) (f : X → X) (n : ℕ) (x : X) :
    ‖wIter w f n x‖ ≤ C ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [wIter_succ, pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul ih (hwC _) (norm_nonneg _) (pow_nonneg hC n))

/-- Global boundedness of $w$ implies global boundedness of `wIter w f n`. -/
theorem bddAbove_range_norm_wIter {𝕜 : Type*} [NormedCommRing 𝕜] [NormOneClass 𝕜]
    {w : X → 𝕜} (hwb : BddAbove (Set.range fun x : X ↦ ‖w x‖)) (f : X → X) (n : ℕ) :
    BddAbove (Set.range fun x : X ↦ ‖wIter w f n x‖) :=
  let ⟨C, hC⟩ := hwb
  ⟨(max C 0) ^ n, Set.forall_mem_range.mpr fun x ↦
    norm_wIter_le_pow (le_max_right C 0) (fun y ↦ (hC ⟨y, rfl⟩).trans (le_max_left C 0)) f n x⟩

/-- If $w$ is bounded on $X$, then `subsetSupNormENNReal (wIter w f n) B` is finite for any $B$. -/
theorem subsetSupNormENNReal_wIter_lt_top {𝕜 : Type*} [NormedCommRing 𝕜] [NormOneClass 𝕜]
    {w : X → 𝕜} (hwb : BddAbove (Set.range fun x : X ↦ ‖w x‖)) (f : X → X) (n : ℕ) (B : Set X) :
    subsetSupNormENNReal (wIter w f n) B < ⊤ :=
  subsetSupNormENNReal_lt_top_of_bddAbove
    ((bddAbove_range_norm_wIter hwb f n).mono (Set.image_subset_range _ _))

end WeightIteration

/-- Condition ensuring that $(\varphi \circ f) \cdot w$ vanishes at infinity for every
$\varphi \in C_0(X, \mathbb{K})$: for every $\varepsilon > 0$ and compact $K \subseteq X$, the
intersection $f^{-1}(K) \cap \{x \in X : \|w(x)\| \ge \varepsilon\}$ is compact. -/
def Condition1 {X E : Type*} [TopologicalSpace X] [Norm E] (w : X → E) (f : X → X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ K : Set X, IsCompact K → IsCompact (f ⁻¹' K ∩ {x : X | ε ≤ ‖w x‖})

/-- Definitional equality for `Condition1`. -/
theorem condition1_def {X E : Type*} [TopologicalSpace X] [Norm E] (w : X → E) (f : X → X) :
    Condition1 w f =
      (∀ ε : ℝ, 0 < ε → ∀ K : Set X, IsCompact K → IsCompact (f ⁻¹' K ∩ {x : X | ε ≤ ‖w x‖})) := by
  unfold Condition1; rfl

/-- Equivalence characterizing `Condition1`. -/
theorem condition1_iff {X E : Type*} [TopologicalSpace X] [Norm E] (w : X → E) (f : X → X) :
    Condition1 w f ↔
      ∀ ε : ℝ, 0 < ε → ∀ K : Set X, IsCompact K → IsCompact (f ⁻¹' K ∩ {x : X | ε ≤ ‖w x‖}) := by
  unfold Condition1; rfl

section C0Operators

variable {𝕜 X : Type*} [RCLike 𝕜] [TopologicalSpace X]

private lemma isCompact_norm_ge_of_c0 (ψ : C₀(X, 𝕜)) {ε : ℝ} (hε : 0 < ε) :
    IsCompact {x : X | ε ≤ ‖ψ x‖} := by
  obtain ⟨K, hK, hKsub⟩ := Filter.mem_cocompact.mp (ψ.zero_at_infty' (Metric.ball_mem_nhds 0 hε))
  exact hK.of_isClosed_subset (isClosed_le continuous_const ψ.continuous.norm) fun x hx ↦
    by_contra fun hxK ↦
      not_le_of_gt (by simpa [Metric.mem_ball, dist_zero_right] using hKsub hxK) hx

private noncomputable def c0OfRealCompactSupport (g : C(X, ℝ)) (hg : HasCompactSupport g) :
    C₀(X, 𝕜) where
  toFun x := (g x : 𝕜)
  continuous_toFun := RCLike.continuous_ofReal.comp g.continuous
  zero_at_infty' := (hg.comp_left RCLike.ofReal_zero).is_zero_at_infty

private lemma tsupport_c0OfRealCompactSupport (g : C(X, ℝ)) (hg : HasCompactSupport g) :
    tsupport (c0OfRealCompactSupport (𝕜 := 𝕜) g hg : X → 𝕜) = tsupport (g : X → ℝ) := by
  unfold tsupport; congr 1; ext x; simp [c0OfRealCompactSupport]

private lemma norm_c0OfRealCompactSupport_le_one (g : C(X, ℝ)) (hg : HasCompactSupport g)
    (hg01 : ∀ x : X, g x ∈ Set.Icc (0 : ℝ) 1) :
    ‖c0OfRealCompactSupport (𝕜 := 𝕜) g hg‖ ≤ 1 := by
  refine (ZeroAtInftyContinuousMap.norm_le zero_le_one).mpr fun x ↦ ?_
  have hx := hg01 x
  simp [c0OfRealCompactSupport, abs_of_nonneg hx.1, hx.2]

private lemma exists_c0_one_of_isCompact [LocallyCompactSpace X] [T2Space X] {K : Set X}
    (hK : IsCompact K) : ∃ φ : C₀(X, 𝕜), (∀ x ∈ K, φ x = 1) ∧ ‖φ‖ ≤ 1 := by
  obtain ⟨g, hgK, _, hgsupp, hg01⟩ :=
    exists_continuous_one_zero_of_isCompact hK isClosed_empty (disjoint_empty _)
  refine ⟨c0OfRealCompactSupport g hgsupp, fun x hx ↦ ?_,
    norm_c0OfRealCompactSupport_le_one g hgsupp hg01⟩
  simpa [c0OfRealCompactSupport] using congrArg (RCLike.ofReal (K := 𝕜)) (hgK hx)

private lemma exists_c0_tsupport_one_of_isOpen_isClosed [T2Space X] {U K : Set X} (hU : IsOpen U)
    (hUc : IsCompact (closure U)) (hKc : IsClosed K) (hKU : K ⊆ U) :
    ∃ φ : C₀(X, 𝕜), tsupport (φ : X → 𝕜) ⊆ U ∧ (∀ x ∈ K, φ x = 1) ∧ ‖φ‖ ≤ 1 := by
  obtain ⟨g, hgsupp, hg1, hg01⟩ := exists_tsupport_one_of_isOpen_isClosed hU hUc hKc hKU
  have hg_cs : HasCompactSupport g :=
    hUc.of_isClosed_subset isClosed_closure (hgsupp.trans subset_closure)
  refine ⟨c0OfRealCompactSupport g hg_cs, ?_, fun x hx ↦ ?_,
    norm_c0OfRealCompactSupport_le_one g hg_cs hg01⟩
  · rw [tsupport_c0OfRealCompactSupport]; exact hgsupp
  · simpa [c0OfRealCompactSupport] using congrArg (RCLike.ofReal (K := 𝕜)) (hg1 hx)

/-- Pointwise multiplication by a continuous weight $w : X \to \mathbb{K}$ maps
$C_0(X, \mathbb{K})$ into itself if and only if $w$ is bounded on $X$. -/
theorem isContinuousMul_c0_iff [LocallyCompactSpace X] [T2Space X] (w : X → 𝕜) (hw : Continuous w) :
    (∀ φ : C₀(X, 𝕜), ∃ ψ : C₀(X, 𝕜), ∀ x : X, ψ x = φ x * w x) ↔
      BddAbove (Set.range fun x : X ↦ ‖w x‖) := by
  constructor
  · intro h
    let M : C₀(X, 𝕜) →ₗ[𝕜] C₀(X, 𝕜) :=
      { toFun := fun φ ↦ (h φ).choose
        map_add' := fun φ₁ φ₂ ↦ by
          ext x; rw [(h (φ₁ + φ₂)).choose_spec x, FunLike.coe_add, FunLike.coe_add, Pi.add_apply,
            Pi.add_apply, (h φ₁).choose_spec x, (h φ₂).choose_spec x, add_mul]
        map_smul' := fun c φ ↦ by
          ext x; simp only [RingHom.id_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
          rw [(h (c • φ)).choose_spec x, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
            (h φ).choose_spec x, mul_assoc] }
    have hcont : Continuous M := LinearMap.continuous_of_seq_closed_graph M fun u φ ψ hu hMu ↦ by
      ext x
      have hev_u : Tendsto (fun n ↦ u n x) atTop (𝓝 (φ x)) := by
        simpa only [Function.comp_def, ZeroAtInftyContinuousMap.evalCLM_apply] using
          ((ZeroAtInftyContinuousMap.evalCLM 𝕜 x).continuous.tendsto φ).comp hu
      have hev_Mu : Tendsto (fun n ↦ M (u n) x) atTop (𝓝 (ψ x)) := by
        simpa only [Function.comp_def, ZeroAtInftyContinuousMap.evalCLM_apply] using
          ((ZeroAtInftyContinuousMap.evalCLM 𝕜 x).continuous.tendsto ψ).comp hMu
      rw [show (fun n ↦ M (u n) x) = (fun n ↦ u n x * w x) from
        funext fun n ↦ (h (u n)).choose_spec x] at hev_Mu
      simpa only [M, LinearMap.coe_mk, AddHom.coe_mk, (h φ).choose_spec x] using
        tendsto_nhds_unique hev_Mu (hev_u.mul tendsto_const_nhds)
    let T : C₀(X, 𝕜) →L[𝕜] C₀(X, 𝕜) := ⟨M, hcont⟩
    refine ⟨‖T‖, Set.forall_mem_range.mpr fun x ↦ ?_⟩
    obtain ⟨φ, hφ1, hφnorm⟩ := exists_c0_one_of_isCompact (𝕜 := 𝕜) (isCompact_singleton (x := x))
    have hTx : (T φ) x = w x := by
      change (h φ).choose x = w x
      rw [(h φ).choose_spec x, hφ1 x (Set.mem_singleton x), one_mul]
    exact hTx ▸ (ZeroAtInftyContinuousMap.norm_coe_le_norm (T φ) x).trans
      ((T.le_opNorm φ).trans (mul_le_of_le_one_right (norm_nonneg T) hφnorm))
  · rintro ⟨C, hC⟩ φ
    let K : ℝ := max C 1
    have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
    have hwK : ∀ x : X, ‖w x‖ ≤ K := fun x ↦ (hC ⟨x, rfl⟩).trans (le_max_left C 1)
    refine ⟨⟨⟨fun x ↦ φ x * w x, φ.continuous.mul hw⟩, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩,
      fun _ ↦ rfl⟩
    refine ((Metric.tendsto_nhds.mp φ.zero_at_infty') (ε / K) (div_pos hε hKpos)).mono fun x hx ↦ ?_
    rw [dist_zero_right] at hx; rw [dist_zero_right, norm_mul]
    exact (mul_le_mul_of_nonneg_left (hwK x) (norm_nonneg _)).trans_lt
      ((mul_lt_mul_of_pos_right hx hKpos).trans_eq (div_mul_cancel₀ ε hKpos.ne'))

private lemma tendsto_cocompact_weightedComp (w : X → 𝕜)
    (hwb : BddAbove (Set.range fun x : X ↦ ‖w x‖)) (f : X → X) (hc : Condition1 w f)
    (φ : C₀(X, 𝕜)) : Tendsto (fun x : X ↦ φ (f x) * w x) (cocompact X) (𝓝 0) := by
  obtain ⟨C₀, hC₀⟩ := hwb
  let C : ℝ := max C₀ 1
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right C₀ 1)
  have hwC : ∀ x : X, ‖w x‖ ≤ C := fun x ↦ (hC₀ ⟨x, rfl⟩).trans (le_max_left C₀ 1)
  rw [Metric.tendsto_nhds]; intro ε hε
  let M : ℝ := ‖φ‖ + 1
  have hMpos : 0 < M := add_pos_of_nonneg_of_pos (norm_nonneg φ) zero_lt_one
  have hK₁ := hc (ε / M) (div_pos hε hMpos) {y : X | ε / C ≤ ‖φ y‖}
    (isCompact_norm_ge_of_c0 φ (div_pos hε hCpos))
  refine Filter.mem_of_superset hK₁.compl_mem_cocompact fun x hx ↦ ?_
  rw [Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, not_and_or] at hx
  rw [Set.mem_ofPred_eq, dist_zero_right, norm_mul]
  rcases hx with hfx | hwx
  · exact (mul_le_mul_of_nonneg_left (hwC x) (norm_nonneg _)).trans_lt
      ((mul_lt_mul_of_pos_right (lt_of_not_ge hfx) hCpos).trans_eq (div_mul_cancel₀ ε hCpos.ne'))
  · have hφle : ‖φ (f x)‖ ≤ M :=
      (ZeroAtInftyContinuousMap.norm_coe_le_norm φ (f x)).trans (le_add_of_nonneg_right zero_le_one)
    exact (mul_le_mul_of_nonneg_right hφle (norm_nonneg _)).trans_lt
      ((mul_lt_mul_of_pos_left (lt_of_not_ge hwx) hMpos).trans_eq (mul_div_cancel₀ ε hMpos.ne'))

/-- For continuous bounded $w : X \to \mathbb{K}$ and continuous $f : X \to X$ on a locally compact
Hausdorff space $X$, the weighted composition map $\varphi \mapsto (\varphi \circ f) \cdot w$
preserves $C_0(X, \mathbb{K})$ if and only if `Condition1 w f` holds. -/
theorem weightedComp_c0_iff [LocallyCompactSpace X] [T2Space X] (w : X → 𝕜) (hw : Continuous w)
    (hwb : BddAbove (Set.range fun x : X ↦ ‖w x‖)) (f : X → X) (hf : Continuous f) :
    (∀ φ : C₀(X, 𝕜), ∃ ψ : C₀(X, 𝕜), ∀ x : X, ψ x = φ (f x) * w x) ↔ Condition1 w f := by
  constructor
  · intro h ε hε K hK
    obtain ⟨φ, hφ1, _⟩ := exists_c0_one_of_isCompact (𝕜 := 𝕜) hK
    obtain ⟨ψ, hψ⟩ := h φ
    have hclosed : IsClosed (f ⁻¹' K ∩ {x : X | ε ≤ ‖w x‖}) :=
      (hK.isClosed.preimage hf).inter (isClosed_le continuous_const hw.norm)
    refine (isCompact_norm_ge_of_c0 ψ hε).of_isClosed_subset hclosed fun x hx ↦ ?_
    change ε ≤ ‖ψ x‖; rw [hψ x, hφ1 (f x) hx.1, one_mul]; exact hx.2
  · intro hc φ
    exact ⟨⟨⟨fun x ↦ φ (f x) * w x, (φ.continuous.comp hf).mul hw⟩,
      tendsto_cocompact_weightedComp w hwb f hc φ⟩, fun _ ↦ rfl⟩

/-- The weighted composition operator $C_{w,f} : C_0(X, \mathbb{K}) \to_L C_0(X, \mathbb{K})$
given by $C_{w,f}(\varphi) = (\varphi \circ f) \cdot w$. -/
noncomputable def weightedCompC0Op (w : X → 𝕜) (hw : Continuous w)
    (hwb : BddAbove (Set.range fun x : X ↦ ‖w x‖)) (f : X → X) (hf : Continuous f)
    (hc : Condition1 w f) : C₀(X, 𝕜) →L[𝕜] C₀(X, 𝕜) :=
  let L : C₀(X, 𝕜) →ₗ[𝕜] C₀(X, 𝕜) :=
    { toFun := fun φ ↦
        ⟨⟨fun x ↦ φ (f x) * w x, (φ.continuous.comp hf).mul hw⟩,
          tendsto_cocompact_weightedComp w hwb f hc φ⟩
      map_add' := fun φ₁ φ₂ ↦ by ext x; simp [add_mul]
      map_smul' := fun c φ ↦ by ext x; simp [mul_assoc] }
  { L with
    cont := by
      obtain ⟨C₀, hC₀⟩ := hwb
      refine AddMonoidHomClass.continuous_of_bound L (max C₀ 0) fun φ ↦
        (ZeroAtInftyContinuousMap.norm_le (mul_nonneg (le_max_right C₀ 0) (norm_nonneg φ))).mpr
          fun x ↦ ?_
      exact (norm_mul (φ (f x)) (w x)).trans_le <| (mul_le_mul
        (ZeroAtInftyContinuousMap.norm_coe_le_norm φ (f x))
        ((hC₀ ⟨x, rfl⟩).trans (le_max_left C₀ 0)) (norm_nonneg _) (norm_nonneg _)).trans_eq
        (mul_comm _ _) }

/-- Pointwise action of `weightedCompC0Op`: $C_{w,f}(\varphi)(x) = \varphi(f(x)) \cdot w(x)$. -/
@[simp] theorem weightedCompC0Op_apply (w : X → 𝕜) (hw : Continuous w)
    (hwb : BddAbove (Set.range fun x : X ↦ ‖w x‖)) (f : X → X) (hf : Continuous f)
    (hc : Condition1 w f) (φ : C₀(X, 𝕜)) (x : X) :
    weightedCompC0Op w hw hwb f hf hc φ x = φ (f x) * w x := by unfold weightedCompC0Op; rfl

/-- Iterates of `weightedCompC0Op`: $(C_{w,f}^n \varphi)(x) = w^{(n)}(x) \cdot \varphi(f^n(x))$. -/
theorem weightedCompC0Op_pow_apply (w : X → 𝕜) (hw : Continuous w)
    (hwb : BddAbove (Set.range fun x : X ↦ ‖w x‖)) (f : X → X) (hf : Continuous f)
    (hc : Condition1 w f) (n : ℕ) (φ : C₀(X, 𝕜)) (x : X) :
    ((weightedCompC0Op w hw hwb f hf hc ^ n) φ) x = wIter w f n x * φ (f^[n] x) := by
  induction n generalizing φ x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp, ih, weightedCompC0Op_apply,
      Function.iterate_succ_apply', wIter_succ]; ring

/-- Unweighted `Condition1` for constant weight $1$ holds iff preimages of compact sets are
compact. -/
theorem condition1_const_one_iff (f : X → X) :
    Condition1 (fun _ : X ↦ (1 : 𝕜)) f ↔ ∀ K : Set X, IsCompact K → IsCompact (f ⁻¹' K) := by
  refine ⟨fun hc K hK ↦ by simpa using hc 1 zero_lt_one K hK, fun h ε _ K hK ↦ ?_⟩
  by_cases hle : ε ≤ 1
  · rw [show f ⁻¹' K ∩ {x : X | ε ≤ ‖(1 : 𝕜)‖} = f ⁻¹' K from by ext; simp [hle]]; exact h K hK
  · rw [show f ⁻¹' K ∩ {x : X | ε ≤ ‖(1 : 𝕜)‖} = ∅ from by ext; simp [hle]]; exact isCompact_empty

/-- A map $f : X \to X$ on a locally compact Hausdorff space is proper iff it is continuous and
satisfies `Condition1` for the constant weight $1$. -/
theorem isProperMap_iff_continuous_and_condition1_const_one [LocallyCompactSpace X] [T2Space X]
    (f : X → X) : IsProperMap f ↔ Continuous f ∧ Condition1 (fun _ : X ↦ (1 : 𝕜)) f := by
  rw [isProperMap_iff_isCompact_preimage, condition1_const_one_iff (𝕜 := 𝕜)]

private lemma bddAbove_range_norm_const {X E : Type*} [Norm E] (c : E) :
    BddAbove (Set.range fun _ : X ↦ ‖c‖) := ⟨‖c‖, by rintro _ ⟨_, rfl⟩; rfl⟩

/-- The unweighted composition operator $C_f(\varphi) = \varphi \circ f$ on $C_0(X, \mathbb{K})$. -/
noncomputable def compC0Op (f : X → X) (hf : Continuous f)
    (hc : ∀ K : Set X, IsCompact K → IsCompact (f ⁻¹' K)) : C₀(X, 𝕜) →L[𝕜] C₀(X, 𝕜) :=
  weightedCompC0Op (fun _ : X ↦ (1 : 𝕜)) continuous_const (bddAbove_range_norm_const (1 : 𝕜)) f hf
    ((condition1_const_one_iff (𝕜 := 𝕜) f).mpr hc)

/-- Relation between `compC0Op` and `weightedCompC0Op` with constant weight $1$. -/
theorem compC0Op_eq_weightedCompC0Op (f : X → X) (hf : Continuous f)
    (hc : ∀ K : Set X, IsCompact K → IsCompact (f ⁻¹' K))
    (hwb : BddAbove (Set.range fun _ : X ↦ ‖(1 : 𝕜)‖))
    (hc' : Condition1 (fun _ : X ↦ (1 : 𝕜)) f) :
    compC0Op (𝕜 := 𝕜) f hf hc =
      weightedCompC0Op (fun _ : X ↦ (1 : 𝕜)) continuous_const hwb f hf hc' := by
  unfold compC0Op; rfl

@[simp] theorem compC0Op_apply (f : X → X) (hf : Continuous f)
    (hc : ∀ K : Set X, IsCompact K → IsCompact (f ⁻¹' K)) (φ : C₀(X, 𝕜)) (x : X) :
    compC0Op (𝕜 := 𝕜) f hf hc φ x = φ (f x) := by unfold compC0Op; simp

/-- Any $w \in C_0(X, \mathbb{K})$ satisfies `Condition1 w f` for every continuous $f : X \to X$. -/
theorem condition1_of_c0 [T2Space X] (w : C₀(X, 𝕜)) {f : X → X} (hf : Continuous f) :
    Condition1 (w : X → 𝕜) f := fun _ hε _ hK ↦
  (isCompact_norm_ge_of_c0 w hε).of_isClosed_subset
    ((hK.isClosed.preimage hf).inter (isClosed_le continuous_const w.continuous.norm))
    Set.inter_subset_right

/-- Every $w \in C_0(X, \mathbb{K})$ is continuous, bounded, and yields a bounded operator
$C_{w,f}$ for every continuous map $f : X \to X$. -/
theorem c0_weight_properties [T2Space X] (w : C₀(X, 𝕜)) :
    Continuous (w : X → 𝕜) ∧ BddAbove (Set.range fun x : X ↦ ‖w x‖) ∧
      ∀ f : X → X, Continuous f → Condition1 (w : X → 𝕜) f :=
  ⟨w.continuous, ⟨‖w‖, by rintro _ ⟨x, rfl⟩; exact w.norm_coe_le_norm x⟩,
    fun _ hf ↦ condition1_of_c0 w hf⟩

end C0Operators

section MainCharacterization

variable {𝕜 X : Type*} [RCLike 𝕜] [TopologicalSpace X] [T2Space X]

omit [T2Space X] in
private lemma norm_c0_pow_apply_le_of_tsupport_subset (w : X → 𝕜) (hw : Continuous w)
    (hwb : BddAbove (Set.range fun x : X ↦ ‖w x‖)) (f : X → X) (hf : Continuous f)
    (hc : Condition1 w f) {B : Set X} {φ : C₀(X, 𝕜)} (hsupp : tsupport (φ : X → 𝕜) ⊆ B)
    (m : ℕ) :
    ‖(weightedCompC0Op w hw hwb f hf hc ^ m) φ‖ ≤
      subsetSupNorm (wIter w f m) (f^[m] ⁻¹' B) * ‖φ‖ := by
  have hfin := subsetSupNormENNReal_wIter_lt_top hwb f m (f^[m] ⁻¹' B)
  refine (ZeroAtInftyContinuousMap.norm_le
    (mul_nonneg (subsetSupNorm_nonneg _ _) (norm_nonneg _))).mpr fun x ↦ ?_
  rw [weightedCompC0Op_pow_apply, norm_mul]
  by_cases hx : f^[m] x ∈ B
  · exact mul_le_mul (le_subsetSupNorm hfin hx)
      (ZeroAtInftyContinuousMap.norm_coe_le_norm φ _) (norm_nonneg _) (subsetSupNorm_nonneg _ _)
  · rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (hsupp hm)), norm_zero, mul_zero]
    exact mul_nonneg (subsetSupNorm_nonneg _ _) (norm_nonneg _)

omit [TopologicalSpace X] [T2Space X] in
private lemma tendsto_subsetSupNormENNReal_of_tendsto {w : X → 𝕜}
    (hwb : BddAbove (Set.range fun x : X ↦ ‖w x‖)) (f : X → X) {n : ℕ → ℕ} {B : Set X}
    (h : Tendsto (fun j ↦ subsetSupNorm (wIter w f (n j)) (f^[n j] ⁻¹' B)) atTop (nhds 0)) :
    Tendsto (fun j ↦ subsetSupNormENNReal (wIter w f (n j)) (f^[n j] ⁻¹' B)) atTop (nhds 0) := by
  have hof : Tendsto (fun j ↦ ENNReal.ofReal
      (subsetSupNorm (wIter w f (n j)) (f^[n j] ⁻¹' B))) atTop (nhds 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h
  exact hof.congr fun j ↦
    ENNReal.ofReal_toReal (subsetSupNormENNReal_wIter_lt_top hwb f (n j) _).ne

omit [T2Space X] in
private lemma irregular_implies_conditions (w : X → 𝕜) (hw : Continuous w)
    (hwb : BddAbove (Set.range fun x : X ↦ ‖w x‖)) (f : X → X) (hf : Continuous f)
    (hc : Condition1 w f)
    (hLY : IsLiYorkeChaotic (weightedCompC0Op w hw hwb f hf hc)) :
    ∃ B : ℕ → Set X,
      (∀ i : ℕ, IsOpen (B i) ∧ IsCompact (closure (B i))) ∧
      (∀ i : ℕ, closure (B i) ⊆ B (i + 1)) ∧
      (∃ n : ℕ → ℕ, StrictMono n ∧ (∀ j : ℕ, 1 ≤ n j) ∧
        ∀ i : ℕ, Tendsto (fun j : ℕ ↦ subsetSupNorm (wIter w f (n j)) (f^[n j] ⁻¹' B i))
          atTop (nhds 0)) ∧
      ¬ BddAbove (Set.range fun p : ℕ × ℕ ↦
        subsetSupNorm (wIter w f (p.2 + 1)) (f^[p.2 + 1] ⁻¹' B p.1)) := by
  let T := weightedCompC0Op w hw hwb f hf hc
  have := uncountable_of_rcLike 𝕜
  have : IsFrechetSpace 𝕜 C₀(X, 𝕜) := IsFrechetSpace.of_normed
  obtain ⟨ψ, hψ⟩ := (isLiYorkeChaotic_iff_exists_isIrregularVector T).mp hLY
  obtain ⟨⟨m, hm_mono, hm_lim⟩, hψ_unb⟩ := (isIrregularVector_iff_norm T ψ).mp hψ
  let B : ℕ → Set X := fun i ↦ {x : X | (i + 1 : ℝ)⁻¹ < ‖ψ x‖}
  have hsub : ∀ i : ℕ, closure (B i) ⊆ {x : X | (i + 1 : ℝ)⁻¹ ≤ ‖ψ x‖} := fun i ↦
    closure_minimal (fun _ (hx : (i + 1 : ℝ)⁻¹ < ‖ψ _‖) ↦ Set.mem_ofPred_eq.mpr hx.le)
      (isClosed_le continuous_const ψ.continuous.norm)
  refine ⟨B, fun i ↦ ⟨isOpen_lt continuous_const ψ.continuous.norm,
    (isCompact_norm_ge_of_c0 ψ (by positivity)).of_isClosed_subset isClosed_closure (hsub i)⟩,
    fun i x hx ↦ ?_,
    ⟨fun j ↦ m (j + 1), hm_mono.comp (strictMono_nat_of_lt_succ fun _ ↦ Nat.lt_succ_self _),
      fun j ↦ (Nat.succ_le_succ (Nat.zero_le j)).trans (hm_mono.id_le (j + 1)), fun i ↦ ?_⟩, ?_⟩
  · have hi1 : (0 : ℝ) < (i + 1 : ℝ) := by positivity
    exact (inv_strictAnti₀ hi1 (by push_cast; linarith)).trans_le (hsub i hx)
  · have hbound : ∀ j : ℕ, subsetSupNorm (wIter w f (m (j + 1))) (f^[m (j + 1)] ⁻¹' B i) ≤
        (i + 1 : ℝ) * ‖(T ^ m (j + 1)) ψ‖ := fun j ↦ by
      refine subsetSupNorm_le (mul_nonneg (by positivity) (norm_nonneg _)) fun x hx ↦ ?_
      have hi_pos : (0 : ℝ) < i + 1 := by positivity
      have h1 : (i + 1 : ℝ)⁻¹ * ‖wIter w f (m (j + 1)) x‖ ≤ ‖((T ^ m (j + 1)) ψ) x‖ := by
        rw [weightedCompC0Op_pow_apply, norm_mul, mul_comm ‖wIter _ _ _ _‖]
        exact mul_le_mul_of_nonneg_right (le_of_lt hx) (norm_nonneg _)
      exact (mul_le_mul_of_nonneg_left (h1.trans (ZeroAtInftyContinuousMap.norm_coe_le_norm _ x))
        hi_pos.le).trans_eq' (by rw [← mul_assoc, mul_inv_cancel₀ hi_pos.ne', one_mul])
    exact squeeze_zero (fun _ ↦ subsetSupNorm_nonneg _ _) hbound (by
      simpa only [Function.comp_def, norm_zero, mul_zero] using
        ((hm_lim.comp (tendsto_add_atTop_nat 1)).norm).const_mul (i + 1 : ℝ))
  · rintro ⟨β, hβ⟩
    have hβ_nonneg : 0 ≤ β :=
      (subsetSupNorm_nonneg (wIter w f 1) (f^[1] ⁻¹' B 0)).trans (hβ ⟨(0, 0), rfl⟩)
    refine hψ_unb ⟨max ‖ψ‖ (β * ‖ψ‖), ?_⟩
    rintro _ ⟨k, rfl⟩
    cases k with
    | zero => simp
    | succ m =>
      refine le_trans ((ZeroAtInftyContinuousMap.norm_le
        (mul_nonneg hβ_nonneg (norm_nonneg ψ))).mpr fun x ↦ ?_) (le_max_right _ _)
      rw [weightedCompC0Op_pow_apply, norm_mul]
      by_cases hfx : ψ (f^[m + 1] x) = 0
      · rw [hfx, norm_zero, mul_zero]; exact mul_nonneg hβ_nonneg (norm_nonneg ψ)
      · obtain ⟨i, hi⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hfx)
        have hxi : x ∈ f^[m + 1] ⁻¹' B i := by simpa [B, one_div] using hi
        exact mul_le_mul ((le_subsetSupNorm (subsetSupNormENNReal_wIter_lt_top hwb f (m + 1) _)
            hxi).trans (hβ ⟨(i, m), rfl⟩))
          (ZeroAtInftyContinuousMap.norm_coe_le_norm ψ _) (norm_nonneg _) hβ_nonneg

/-- $C_{w,f}$ is Li-Yorke chaotic on $C_0(X, \mathbb{K})$ if and only if there exists a sequence of
relatively compact open sets $(B_i)$ satisfying conditions (A) and (B). -/
theorem mainLYCX (w : X → 𝕜) (hw : Continuous w)
    (hwb : BddAbove (Set.range fun x : X ↦ ‖w x‖)) (f : X → X) (hf : Continuous f)
    (hc : Condition1 w f) :
    IsLiYorkeChaotic (weightedCompC0Op w hw hwb f hf hc) ↔
      ∃ B : ℕ → Set X,
        (∀ i : ℕ, IsOpen (B i) ∧ IsCompact (closure (B i))) ∧
        (∃ n : ℕ → ℕ, StrictMono n ∧ (∀ j : ℕ, 1 ≤ n j) ∧
          ∀ i : ℕ, Tendsto (fun j : ℕ ↦ subsetSupNorm (wIter w f (n j)) (f^[n j] ⁻¹' B i))
            atTop (nhds 0)) ∧
        ¬ BddAbove (Set.range fun p : ℕ × ℕ ↦
          subsetSupNorm (wIter w f (p.2 + 1)) (f^[p.2 + 1] ⁻¹' B p.1)) := by
  constructor
  · intro hLY
    obtain ⟨B, hB, _, hn, hBunb⟩ := irregular_implies_conditions w hw hwb f hf hc hLY
    exact ⟨B, hB, hn, hBunb⟩
  · rintro ⟨B, hB, ⟨n, hn_mono, _, hA⟩, hBunb⟩
    let T := weightedCompC0Op w hw hwb f hf hc
    let Y₀ : Submodule 𝕜 C₀(X, 𝕜) :=
      Submodule.span 𝕜 (⋃ i : ℕ, {φ : C₀(X, 𝕜) | tsupport (φ : X → 𝕜) ⊆ B i})
    let Y : Submodule 𝕜 C₀(X, 𝕜) := Y₀.topologicalClosure
    have : IsFrechetSpace 𝕜 C₀(X, 𝕜) := IsFrechetSpace.of_normed
    have : BaireSpace Y :=
      (IsFrechetSpace.submodule_of_isClosed Y₀.isClosed_topologicalClosure).baireSpace
    let F : ℕ → Y → C₀(X, 𝕜) := fun k y ↦ (T ^ k) (y : C₀(X, 𝕜))
    have hF_cont : ∀ k : ℕ, Continuous (F k) := fun k ↦
      (T ^ k).continuous.comp continuous_subtype_val
    have hY₀_null : ∀ φ ∈ Y₀, Tendsto (fun j : ℕ ↦ (T ^ n j) φ) atTop (nhds 0) := fun φ hφ ↦ by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hφ
      · rintro φ hφ_mem
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hφ_mem
        rw [tendsto_zero_iff_norm_tendsto_zero]
        exact squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun j ↦ norm_c0_pow_apply_le_of_tsupport_subset w hw hwb f hf hc hi (n j))
          (by simpa only [zero_mul] using (hA i).mul_const ‖φ‖)
      · simpa only [map_zero] using tendsto_const_nhds
      · intro _ _ _ _ h₁ h₂; simpa only [map_add, add_zero] using h₁.add h₂
      · intro c _ _ hφ; simpa only [map_smul, smul_zero] using hφ.const_smul c
    have hres_null : {y : Y | ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun k : ℕ ↦ F (φ k) y) atTop (nhds 0)} ∈ residual Y := by
      refine residual_setOf_tendsto_subseq_zero hF_cont
        (dense_iff_inter_open.mpr fun V hVo ⟨y, hy⟩ ↦ ?_)
      obtain ⟨W, hWo, rfl⟩ := isOpen_induced_iff.mp hVo
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hWo (y : C₀(X, 𝕜)) hy
      obtain ⟨z, hzY₀, hzd⟩ :=
        Metric.mem_closure_iff.mp (y.2 : (y : C₀(X, 𝕜)) ∈ closure (Y₀ : Set C₀(X, 𝕜))) δ hδ
      exact ⟨⟨z, Y₀.le_topologicalClosure hzY₀⟩,
        hball (by simpa [Metric.mem_ball, dist_comm] using hzd), n, hn_mono, hY₀_null z hzY₀⟩
    have hunb_Y : ∀ C : ℝ, ∃ m : ℕ, ∃ φ : C₀(X, 𝕜), φ ∈ Y ∧ ‖φ‖ ≤ 1 ∧ C < ‖(T ^ m) φ‖ := by
      intro C
      obtain ⟨_, ⟨⟨i, k⟩, rfl⟩, hgt⟩ := not_bddAbove_iff.mp hBunb (max C 0 + 1)
      let m : ℕ := k + 1
      have hex : ∃ a ∈ f^[m] ⁻¹' B i, max C 0 < ‖wIter w f m a‖ := by
        by_contra! hle; linarith [subsetSupNorm_le (le_max_right C 0) hle]
      obtain ⟨a, ha, hwa⟩ := hex
      obtain ⟨φ, hφ_supp, hφ1, hφ_norm⟩ := exists_c0_tsupport_one_of_isOpen_isClosed (𝕜 := 𝕜)
        (hB i).1 (hB i).2 isClosed_singleton (Set.singleton_subset_iff.mpr ha)
      have hnorm : ‖wIter w f m a‖ = ‖((T ^ m) φ) a‖ := by
        rw [weightedCompC0Op_pow_apply, hφ1 (f^[m] a) (Set.mem_singleton _), mul_one]
      exact ⟨m, φ, Y₀.le_topologicalClosure (Submodule.subset_span
        (Set.mem_iUnion.mpr ⟨i, hφ_supp⟩)), hφ_norm, (le_max_left C 0).trans_lt
        (hwa.trans_le (hnorm ▸ ZeroAtInftyContinuousMap.norm_coe_le_norm _ a))⟩
    have hres_unb : {y : Y | ¬ BddAbove (Set.range fun m : ℕ ↦ ‖F m y‖)} ∈ residual Y := by
      have hEq : {y : Y | ¬ BddAbove (Set.range fun m : ℕ ↦ ‖F m y‖)} =
          ⋂ M : ℕ, ⋃ m : ℕ, {y : Y | (M : ℝ) < ‖F m y‖} := by
        ext y; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, bddAbove_def,
          Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff, not_exists, not_forall,
          not_le]
        exact ⟨fun h M ↦ h M, fun h r ↦ let ⟨M, hM⟩ := exists_nat_ge r
          let ⟨m, hm⟩ := h M; ⟨m, hM.trans_lt hm⟩⟩
      refine hEq ▸ countable_iInter_mem.mpr fun M ↦ residual_of_dense_open
        (isOpen_iUnion fun m ↦ isOpen_lt continuous_const (hF_cont m).norm)
        (dense_iff_inter_open.mpr fun V hVo ⟨y₀, hy₀V⟩ ↦ ?_)
      obtain ⟨W, hWo, rfl⟩ := isOpen_induced_iff.mp hVo
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hWo (y₀ : C₀(X, 𝕜)) hy₀V
      by_cases hy₀U : y₀ ∈ ⋃ m : ℕ, {y : Y | (M : ℝ) < ‖F m y‖}
      · exact ⟨y₀, hy₀V, hy₀U⟩
      · have hle : ∀ m : ℕ, ‖F m y₀‖ ≤ (M : ℝ) := fun m ↦
          not_lt.mp fun hgt ↦ hy₀U (Set.mem_iUnion.mpr ⟨m, hgt⟩)
        obtain ⟨c, hc0, hcδ⟩ := NormedField.exists_norm_lt 𝕜 hδ
        obtain ⟨m, φ, hφY, hφ1, hφC⟩ := hunb_Y ((2 * (M : ℝ) + 1) / ‖c‖)
        let y₁ : Y := ⟨(y₀ : C₀(X, 𝕜)) + c • φ, Y.add_mem y₀.2 (Y.smul_mem c hφY)⟩
        refine ⟨y₁, hball (by simpa [y₁, Metric.mem_ball, dist_self_add_left, norm_smul] using
            (mul_le_of_le_one_right (norm_nonneg c) hφ1).trans_lt hcδ),
          Set.mem_iUnion.mpr ⟨m, Set.mem_ofPred_eq.mpr (lt_of_not_ge fun hy₁_le ↦ ?_)⟩⟩
        have hcm_le : ‖(T ^ m) (c • φ)‖ ≤ 2 * (M : ℝ) := by
          rw [show (T ^ m) (c • φ) = F m y₁ - F m y₀ by
            simp [F, y₁, map_add, add_sub_cancel_left]]
          exact (norm_sub_le _ _).trans (by linarith [hy₁_le, hle m])
        rw [map_smul, norm_smul] at hcm_le
        linarith [(le_div_iff₀' hc0).mpr hcm_le,
          div_lt_div_of_pos_right (by linarith : 2 * (M : ℝ) < 2 * (M : ℝ) + 1) hc0]
    obtain ⟨y, hy_null, hy_unb⟩ :=
      (dense_of_mem_residual (Filter.inter_mem hres_null hres_unb)).nonempty
    have := uncountable_of_rcLike 𝕜
    exact ((isIrregularVector_iff_norm T (y : C₀(X, 𝕜))).mpr ⟨hy_null, hy_unb⟩).isLiYorkeChaotic

/-- Extended-nonnegative formulation of `mainLYCX`, expressing condition (A) and condition (B)
directly via `subsetSupNormENNReal` (converging to $0$ and supremum equal to $\top$). -/
theorem mainLYCX_ennreal (w : X → 𝕜) (hw : Continuous w)
    (hwb : BddAbove (Set.range fun x : X ↦ ‖w x‖)) (f : X → X) (hf : Continuous f)
    (hc : Condition1 w f) :
    IsLiYorkeChaotic (weightedCompC0Op w hw hwb f hf hc) ↔
      ∃ B : ℕ → Set X,
        (∀ i : ℕ, IsOpen (B i) ∧ IsCompact (closure (B i))) ∧
        (∃ n : ℕ → ℕ, StrictMono n ∧ (∀ j : ℕ, 1 ≤ n j) ∧
          ∀ i : ℕ, Tendsto
            (fun j : ℕ ↦ subsetSupNormENNReal (wIter w f (n j)) (f^[n j] ⁻¹' B i))
            atTop (nhds 0)) ∧
        (⨆ p : ℕ × ℕ,
          subsetSupNormENNReal (wIter w f (p.2 + 1)) (f^[p.2 + 1] ⁻¹' B p.1)) = ⊤ := by
  rw [mainLYCX]
  refine exists_congr fun B ↦ and_congr_right fun _ ↦ and_congr ?_ ?_
  · refine exists_congr fun n ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      forall_congr' fun i ↦ ⟨tendsto_subsetSupNormENNReal_of_tendsto hwb f, fun h ↦ by
        simpa only [Function.comp_def, subsetSupNorm_def, ENNReal.toReal_zero] using
          (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h⟩
  · constructor
    · intro h; by_contra hne
      refine h ⟨(⨆ p : ℕ × ℕ,
        subsetSupNormENNReal (wIter w f (p.2 + 1)) (f^[p.2 + 1] ⁻¹' B p.1)).toReal, ?_⟩
      rintro _ ⟨p, rfl⟩
      exact ENNReal.toReal_mono hne (le_iSup (fun q : ℕ × ℕ ↦
        subsetSupNormENNReal (wIter w f (q.2 + 1)) (f^[q.2 + 1] ⁻¹' B q.1)) p)
    · rintro htop ⟨C, hC⟩
      refine not_le_of_gt (ENNReal.ofReal_lt_top (r := C)) (htop ▸ iSup_le fun p ↦ ?_)
      rw [← ENNReal.ofReal_toReal (subsetSupNormENNReal_wIter_lt_top hwb f (p.2 + 1) _).ne]
      exact ENNReal.ofReal_le_ofReal (hC ⟨p, rfl⟩)

/-- An unweighted composition operator $C_f$ on $C_0(X, \mathbb{K})$ is never Li-Yorke chaotic. -/
theorem not_isLiYorkeChaotic_compC0Op (f : X → X) (hf : Continuous f)
    (hc : ∀ K : Set X, IsCompact K → IsCompact (f ⁻¹' K)) :
    ¬ IsLiYorkeChaotic (compC0Op (𝕜 := 𝕜) f hf hc) := by
  unfold compC0Op; rw [mainLYCX]
  rintro ⟨_, _, _, hBunb⟩
  exact hBunb ⟨1, by rintro _ ⟨_, rfl⟩; exact subsetSupNorm_le zero_le_one fun _ _ ↦ by simp⟩

/-- When $(B_i)$ additionally satisfies $\overline{B_i} \subseteq B_{i+1}$, condition (A) in
`mainLYCX` can be weakened to $\liminf_{n \to \infty} \|w^{(n)}\|_{f^{-n}(B_i)} = 0$ for all $i$. -/
theorem mainLYCX_iff_liminf_closure (w : X → 𝕜) (hw : Continuous w)
    (hwb : BddAbove (Set.range fun x : X ↦ ‖w x‖)) (f : X → X) (hf : Continuous f)
    (hc : Condition1 w f) :
    IsLiYorkeChaotic (weightedCompC0Op w hw hwb f hf hc) ↔
      ∃ B : ℕ → Set X,
        (∀ i : ℕ, IsOpen (B i) ∧ IsCompact (closure (B i))) ∧
        (∀ i : ℕ, Filter.liminf
          (fun n : ℕ ↦ subsetSupNormENNReal (wIter w f (n + 1)) (f^[n + 1] ⁻¹' B i))
          atTop = 0) ∧
        ¬ BddAbove (Set.range fun p : ℕ × ℕ ↦
          subsetSupNorm (wIter w f (p.2 + 1)) (f^[p.2 + 1] ⁻¹' B p.1)) ∧
        ∀ i : ℕ, closure (B i) ⊆ B (i + 1) := by
  let T := weightedCompC0Op w hw hwb f hf hc
  constructor
  · intro hLY
    obtain ⟨B, hB, hC, ⟨n, hn_mono, hn_pos, hA⟩, hBunb⟩ :=
      irregular_implies_conditions w hw hwb f hf hc hLY
    refine ⟨B, hB, fun i ↦ le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
      bot_le, hBunb, hC⟩
    rw [zero_add]; refine Filter.liminf_le_of_frequently_le ?_
    obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp ((tendsto_subsetSupNormENNReal_of_tendsto hwb f
      (hA i)).eventually (Iio_mem_nhds (ENNReal.coe_pos.mpr hε)))
    refine Filter.frequently_atTop.mpr fun N ↦ ⟨n (max J N + 1) - 1, ?_, ?_⟩
    · have : N + 1 ≤ n (max J N + 1) :=
        (Nat.succ_le_succ (le_max_right J N)).trans (hn_mono.id_le _)
      omega
    · rw [Nat.sub_add_cancel (hn_pos _)]
      exact (hJ _ (Nat.le_succ_of_le (le_max_left J N))).le
  · rintro ⟨B, hB, hA', hBunb, hC⟩
    let a : ℕ → ℕ → ℝ≥0∞ :=
      fun i n ↦ subsetSupNormENNReal (wIter w f (n + 1)) (f^[n + 1] ⁻¹' B i)
    by_cases hpos : ∃ j : ℕ, 0 < Filter.limsup (a j) atTop
    · obtain ⟨j, hjpos⟩ := hpos
      obtain ⟨ψ, hψ_supp, hψ1, hψ_norm⟩ := exists_c0_tsupport_one_of_isOpen_isClosed (𝕜 := 𝕜)
        (hB (j + 1)).1 (hB (j + 1)).2 isClosed_closure (hC j)
      have hupper : ∀ n : ℕ, (‖(T ^ (n + 1)) ψ‖₊ : ℝ≥0∞) ≤ a (j + 1) n := fun n ↦ by
        dsimp only [a]
        rw [← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_toReal (subsetSupNormENNReal_wIter_lt_top hwb f (n + 1) _).ne]
        exact ENNReal.ofReal_le_ofReal
          ((norm_c0_pow_apply_le_of_tsupport_subset w hw hwb f hf hc hψ_supp (n + 1)).trans
            (mul_le_of_le_one_right (subsetSupNorm_nonneg _ _) hψ_norm))
      have hlower : ∀ n : ℕ, a j n ≤ (‖(T ^ (n + 1)) ψ‖₊ : ℝ≥0∞) := fun n ↦
        subsetSupNormENNReal_le_iff.mpr fun x hx ↦ ENNReal.coe_le_coe.mpr <|
          (by rw [weightedCompC0Op_pow_apply, hψ1 (f^[n + 1] x) (subset_closure hx), mul_one] :
            ‖wIter w f (n + 1) x‖ = ‖((T ^ (n + 1)) ψ) x‖).trans_le
            (ZeroAtInftyContinuousMap.norm_coe_le_norm _ x)
      have hsemi : IsSemiIrregularVector T ψ := by
        refine ⟨(mem_nullOrbitSet_iff_frequently T ψ).mpr fun V hV ↦ ?_, fun hlim ↦ ?_⟩
        · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
          have hlt : Filter.liminf (a (j + 1)) atTop < ENNReal.ofReal ε := by
            rw [hA' (j + 1)]; exact ENNReal.ofReal_pos.mpr hε
          rw [Filter.frequently_atTop]; intro N
          obtain ⟨n, hnN, hnlt⟩ :=
            Filter.frequently_atTop.mp (Filter.frequently_lt_of_liminf_lt (h := hlt)) N
          refine ⟨n + 1, by omega, hball ?_⟩
          rw [Metric.mem_ball, dist_zero_right]
          refine (ENNReal.ofReal_lt_ofReal_iff hε).mp ?_
          rw [← coe_nnNorm ((T ^ (n + 1)) ψ), ENNReal.ofReal_coe_nnreal]
          exact (hupper n).trans_lt hnlt
        · have hnorm_lim : Tendsto (fun n : ℕ ↦ ‖(T ^ (n + 1)) ψ‖) atTop (nhds 0) := by
            simpa using (hlim.comp (tendsto_add_atTop_nat 1)).norm
          have hof : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ‖(T ^ (n + 1)) ψ‖) atTop (nhds 0) := by
            simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hnorm_lim
          have ha_lim := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
            (hof.congr fun _ ↦ ENNReal.ofReal_coe_nnreal) (fun _ ↦ bot_le) hlower
          rw [ha_lim.limsup_eq] at hjpos; exact lt_irrefl 0 hjpos
      have := uncountable_of_rcLike 𝕜
      exact hsemi.isLiYorkeChaotic
    · push Not at hpos
      have hall0 : ∀ i : ℕ, Tendsto (a i) atTop (nhds 0) := fun i ↦
        ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦
          (Filter.eventually_lt_of_limsup_lt ((hpos i).trans_lt hε)).mono fun _ h ↦ h.le
      refine (mainLYCX w hw hwb f hf hc).mpr ⟨B, hB, ⟨fun j ↦ j + 1,
        strictMono_nat_of_lt_succ fun _ ↦ Nat.lt_succ_self _,
        fun j ↦ Nat.succ_le_succ (Nat.zero_le j), fun i ↦ ?_⟩, hBunb⟩
      simpa only [a, Function.comp_def, subsetSupNorm_def, ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hall0 i)

end MainCharacterization

section NonVacuity

private lemma nat_succ_iterate (t k : ℕ) : ((· + 1) : ℕ → ℕ)^[t] k = k + t := by
  induction t generalizing k with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply, ih]; omega

/-- Positive non-vacuity witness: on $C_0(\mathbb{N}, \mathbb{R})$, the weighted backward shift
$(f(n) = n + 1, w(n) = 2)$ defines a Li-Yorke chaotic weighted composition operator. -/
theorem exists_liYorkeChaotic_weightedCompC0Op :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : LocallyCompactSpace X) (_ : T2Space X)
      (_ : Infinite X) (w : X → ℝ) (hw : Continuous w)
      (hwb : BddAbove (Set.range fun x : X ↦ ‖w x‖)) (f : X → X) (hf : Continuous f)
      (hc : Condition1 w f), IsLiYorkeChaotic (weightedCompC0Op w hw hwb f hf hc) := by
  let w : ℕ → ℝ := fun _ ↦ 2
  let f : ℕ → ℕ := fun k ↦ k + 1
  have hwb : BddAbove (Set.range fun k : ℕ ↦ ‖w k‖) := bddAbove_range_norm_const (2 : ℝ)
  have hc : Condition1 w f := fun _ _ K hK ↦
    ((hK.finite_of_discrete.preimage Nat.succ_injective.injOn).subset
      Set.inter_subset_left).isCompact
  refine ⟨ℕ, inferInstance, inferInstance, inferInstance, inferInstance,
    w, continuous_const, hwb, f, continuous_of_discreteTopology, hc, (mainLYCX ..).mpr ?_⟩
  refine ⟨fun i ↦ ({i} : Set ℕ), fun i ↦ ⟨isOpen_discrete _,
    by simpa only [(isClosed_discrete ({i} : Set ℕ)).closure_eq] using isCompact_singleton⟩,
    ⟨fun j ↦ j + 1, strictMono_nat_of_lt_succ fun _ ↦ Nat.lt_succ_self _,
      fun j ↦ Nat.succ_le_succ (Nat.zero_le j), fun i ↦
        tendsto_atTop_of_eventually_const (i₀ := i + 1) fun j hj ↦ ?_⟩, ?_⟩
  · rw [show f^[j + 1] ⁻¹' ({i} : Set ℕ) = ∅ by
      ext k; dsimp only [f]; rw [Set.mem_preimage, nat_succ_iterate]; simp; omega,
      subsetSupNorm_empty]
  · rintro ⟨C, hC⟩
    obtain ⟨m, hm⟩ := exists_nat_gt C
    have hpow_ge : (m : ℝ) < (2 : ℝ) ^ (m + 1) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := m)).trans
        (Nat.pow_lt_pow_right one_lt_two m.lt_succ_self)
    have h0mem : (0 : ℕ) ∈ f^[m + 1] ⁻¹' ({m + 1} : Set ℕ) := by
      dsimp only [f]; rw [Set.mem_preimage, nat_succ_iterate]; simp
    have hle := (le_subsetSupNorm (subsetSupNormENNReal_wIter_lt_top hwb f (m + 1) _) h0mem).trans
      (hC ⟨(m + 1, m), rfl⟩)
    rw [show ‖wIter w f (m + 1) 0‖ = (2 : ℝ) ^ (m + 1) by simp [wIter, w]] at hle
    linarith

/-- Negative non-vacuity witness: on $C_0(\mathbb{N}, \mathbb{R})$, the unweighted shift
$(f(n) = n + 1, w(n) = 1)$ is not Li-Yorke chaotic. -/
theorem exists_not_liYorkeChaotic_weightedCompC0Op :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : LocallyCompactSpace X) (_ : T2Space X)
      (_ : Infinite X) (w : X → ℝ) (hw : Continuous w)
      (hwb : BddAbove (Set.range fun x : X ↦ ‖w x‖)) (f : X → X) (hf : Continuous f)
      (hc : Condition1 w f), ¬ IsLiYorkeChaotic (weightedCompC0Op w hw hwb f hf hc) := by
  let f : ℕ → ℕ := fun k ↦ k + 1
  have hc_pre : ∀ K : Set ℕ, IsCompact K → IsCompact (f ⁻¹' K) := fun K hK ↦
    (hK.finite_of_discrete.preimage Nat.succ_injective.injOn).isCompact
  have hc : Condition1 (fun _ : ℕ ↦ (1 : ℝ)) f := (condition1_const_one_iff (𝕜 := ℝ) f).mpr hc_pre
  refine ⟨ℕ, inferInstance, inferInstance, inferInstance, inferInstance,
    fun _ ↦ 1, continuous_const, bddAbove_range_norm_const (1 : ℝ), f,
    continuous_of_discreteTopology, hc, ?_⟩
  rw [← compC0Op_eq_weightedCompC0Op f continuous_of_discreteTopology hc_pre
    (bddAbove_range_norm_const (1 : ℝ)) hc]
  exact not_isLiYorkeChaotic_compC0Op f continuous_of_discreteTopology hc_pre

end NonVacuity

end Papers.arxiv_2407_19091
