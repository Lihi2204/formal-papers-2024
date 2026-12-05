module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karol Bołbotowski, Guy Bouchitté,
   "Kantorovich-Rubinstein duality theory for the Hessian", arXiv:2412.00516 (v3),
   https://arxiv.org/abs/2412.00516. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Independence.InfiniteConvolution.ThreeSeries
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Papers.arxiv_2412_00516.GoffmanSerrin

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Weighted Spaces, First-Order Loads, Double Divergence, and Global Integration by Parts

Weighted continuous function spaces, finite-moment vector and signed measures, duality brackets,
first-order distributional loads, double divergence, and global integration by parts on
$\mathbb{R}^d$ for *Kantorovich-Rubinstein duality theory for the Hessian* (`arXiv:2412.00516v3`)
by Karol Bołbotowski and Guy Bouchitté, proved under standard Lean axioms.

## Source correspondence (`grillage_arxivV3.tex`)

* Notations (lines 639–647, 694–698): `hessianMatrix`, `HasDiv2`.
* Subsection 2.1, Eqs. (2.1)–(2.2) (lines 718–750): `MemXp`, `xpNorm`, `MemXpZero`,
  `memXpZero_iff_exists_zeroAtInfty`, `MemSignedMeasureP`, `MemVectorMeasureP`,
  `tendsto_pairSigned_zero_of_bddAbove_xpNorm`, `tendsto_pairVector_zero_of_bddAbove_xpNorm`,
  `FirstOrderLoad`, `FirstOrderLoad.IsAdmissible`, `FirstOrderLoad.IsBalanced`.
* Appendix B, Lemma B.1 `\label{lemma:byparts}` (lines 1932–1986):
  `hasDiv2_apply_of_contDiff_two`, `integration_by_parts_Rd`.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff Convolution ENNReal Matrix Matrix.Norms.Frobenius NNReal
  RealInnerProductSpace ZeroAtInfty

namespace Papers.arxiv_2412_00516

/-! ### 1. Weighted Continuous Spaces and Finite-Moment Measures -/

section WeightedSpacesAndLoads

/-- Membership in the weighted continuous space $X_p(\mathbb{R}^d; F)$: $u$ is continuous and
$\|u(x)\| \le C (1 + \|x\|^p)$ globally. -/
def MemXp {d : ℕ} {F : Type*} [NormedAddCommGroup F] (p : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → F) : Prop :=
  Continuous u ∧ ∃ C : ℝ, ∀ x, ‖u x‖ ≤ C * (1 + ‖x‖ ^ p)
/-- Definitional unfolding of `MemXp`. -/
lemma memXp_def {d : ℕ} {F : Type*} [NormedAddCommGroup F] (p : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → F) :
    MemXp p u = (Continuous u ∧ ∃ C : ℝ, ∀ x, ‖u x‖ ≤ C * (1 + ‖x‖ ^ p)) := by rfl
/-- Logical characterization of `MemXp`. -/
@[simp, grind =] lemma memXp_iff {d : ℕ} {F : Type*} [NormedAddCommGroup F] {p : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → F} :
    MemXp p u ↔ Continuous u ∧ ∃ C : ℝ, ∀ x, ‖u x‖ ≤ C * (1 + ‖x‖ ^ p) := by rfl

/-- Weighted supremum norm $\|u\|_{X_p} = \sup_x \|u(x)\| / (1 + \|x\|^p)$. -/
noncomputable def xpNorm {d : ℕ} {F : Type*} [NormedAddCommGroup F] (p : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → F) : ℝ :=
  sSup (Set.range fun x : EuclideanSpace ℝ (Fin d) ↦ ‖u x‖ / (1 + ‖x‖ ^ p))
/-- Definitional unfolding of `xpNorm`. -/
lemma xpNorm_def {d : ℕ} {F : Type*} [NormedAddCommGroup F] (p : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → F) :
    xpNorm p u = sSup (Set.range fun x : EuclideanSpace ℝ (Fin d) ↦ ‖u x‖ / (1 + ‖x‖ ^ p)) := by rfl

/-- Membership in the vanishing-at-infinity weighted space $X_{p,0}(\mathbb{R}^d; F)$. -/
def MemXpZero {d : ℕ} {F : Type*} [NormedAddCommGroup F] (p : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → F) : Prop :=
  Continuous u ∧ Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖u x‖ / (1 + ‖x‖ ^ p))
    (cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 0)
/-- Definitional unfolding of `MemXpZero`. -/
lemma memXpZero_def {d : ℕ} {F : Type*} [NormedAddCommGroup F] (p : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → F) :
    MemXpZero p u = (Continuous u ∧
      Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖u x‖ / (1 + ‖x‖ ^ p))
        (cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 0)) := by rfl
/-- Logical characterization of `MemXpZero`. -/
@[simp, grind =] lemma memXpZero_iff {d : ℕ} {F : Type*} [NormedAddCommGroup F] {p : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → F} :
    MemXpZero p u ↔ Continuous u ∧
      Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖u x‖ / (1 + ‖x‖ ^ p))
        (cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 0) := by rfl

private lemma one_add_norm_rpow_pos {d : ℕ} (p : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 < 1 + ‖x‖ ^ p := by linarith [Real.rpow_nonneg (norm_nonneg x) p]

private lemma continuous_apply_of_continuous {d : ℕ} {α : Type*} [TopologicalSpace α]
    {V : α → EuclideanSpace ℝ (Fin d)} (hV : Continuous V) (i : Fin d) :
    Continuous (fun x ↦ V x i) :=
  (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin d ↦ ℝ) i).continuous.comp hV

/-- Nonnegativity of `xpNorm`. -/
lemma xpNorm_nonneg {d : ℕ} {F : Type*} [NormedAddCommGroup F] (p : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → F) : 0 ≤ xpNorm p u := by
  rw [xpNorm_def]
  by_cases hbdd : BddAbove (Set.range fun x : EuclideanSpace ℝ (Fin d) ↦ ‖u x‖ / (1 + ‖x‖ ^ p))
  · exact (div_nonneg (norm_nonneg (u 0)) (one_add_norm_rpow_pos p 0).le).trans
      (le_csSup hbdd ⟨0, rfl⟩)
  · rw [Real.sSup_of_not_bddAbove hbdd]

/-- Boundedness above of the weighted difference-quotient range for functions in `MemXp`. -/
lemma MemXp.bddAbove_range {d : ℕ} {F : Type*} [NormedAddCommGroup F] {p : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → F} (hu : MemXp p u) :
    BddAbove (Set.range fun x : EuclideanSpace ℝ (Fin d) ↦ ‖u x‖ / (1 + ‖x‖ ^ p)) := by
  obtain ⟨_, C, hC⟩ := hu
  exact ⟨C, by rintro _ ⟨x, rfl⟩; exact (div_le_iff₀ (one_add_norm_rpow_pos p x)).mpr (hC x)⟩

/-- Pointwise growth bound $\|u(x)\| \le \|u\|_{X_p} (1 + \|x\|^p)$ for $u \in X_p$. -/
lemma MemXp.norm_le_xpNorm {d : ℕ} {F : Type*} [NormedAddCommGroup F] {p : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → F} (hu : MemXp p u) (x : EuclideanSpace ℝ (Fin d)) :
    ‖u x‖ ≤ xpNorm p u * (1 + ‖x‖ ^ p) :=
  (div_le_iff₀ (one_add_norm_rpow_pos p x)).mp
    (xpNorm_def p u ▸ le_csSup hu.bddAbove_range ⟨x, rfl⟩)

/-- Upper bound criterion for `xpNorm p u`. -/
lemma xpNorm_le_of_forall_le {d : ℕ} {F : Type*} [NormedAddCommGroup F] {p : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → F} {C : ℝ} (_hC0 : 0 ≤ C)
    (hC : ∀ x, ‖u x‖ ≤ C * (1 + ‖x‖ ^ p)) : xpNorm p u ≤ C := by
  rw [xpNorm_def]
  exact csSup_le ⟨_, ⟨0, rfl⟩⟩ fun _ ⟨x, hx⟩ ↦
    hx ▸ (div_le_iff₀ (one_add_norm_rpow_pos p x)).mpr (hC x)

/-- Inclusion $X_{p,0}(\mathbb{R}^d; F) \subseteq X_p(\mathbb{R}^d; F)$ for $p \ge 0$. -/
theorem MemXpZero.memXp {d : ℕ} {F : Type*} [NormedAddCommGroup F] {p : ℝ} (hp : 0 ≤ p)
    {u : EuclideanSpace ℝ (Fin d) → F} (hu : MemXpZero p u) : MemXp p u := by
  refine ⟨hu.1, ?_⟩
  obtain ⟨K, hK, hKc⟩ := Filter.mem_cocompact.mp (hu.2.eventually (ball_mem_nhds (0 : ℝ) one_pos))
  have hcont_q : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖u x‖ / (1 + ‖x‖ ^ p)) :=
    hu.1.norm.div (continuous_const.add (continuous_norm.rpow_const fun _ ↦ Or.inr hp))
      fun x ↦ (one_add_norm_rpow_pos p x).ne'
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont_q.continuousOn
  refine ⟨max M 1, fun x ↦ (div_le_iff₀ (one_add_norm_rpow_pos p x)).mp ?_⟩
  by_cases hxK : x ∈ K
  · exact (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hM x hxK).trans (le_max_left _ _))
  · have hb : dist (‖u x‖ / (1 + ‖x‖ ^ p)) 0 < 1 := hKc hxK
    rw [Real.dist_0_eq_abs,
      abs_of_nonneg (div_nonneg (norm_nonneg _) (one_add_norm_rpow_pos p x).le)] at hb
    exact hb.le.trans (le_max_right _ _)

/-- Factorization $X_{p,0}(\mathbb{R}^d; F) = (1 + \|\cdot\|^p)\, C_0(\mathbb{R}^d; F)$ for
$p \ge 0$. -/
theorem memXpZero_iff_exists_zeroAtInfty {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {p : ℝ} (hp : 0 ≤ p) {u : EuclideanSpace ℝ (Fin d) → F} :
    MemXpZero p u ↔ ∃ g : C₀(EuclideanSpace ℝ (Fin d), F), ∀ x, u x = (1 + ‖x‖ ^ p) • g x := by
  have hw_cont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖x‖ ^ p) :=
    continuous_const.add (continuous_norm.rpow_const fun _ ↦ Or.inr hp)
  constructor
  · rintro ⟨hu_cont, hu_zero⟩
    let g₀ : EuclideanSpace ℝ (Fin d) → F := fun x ↦ (1 + ‖x‖ ^ p)⁻¹ • u x
    have hg₀_cont : Continuous g₀ :=
      (hw_cont.inv₀ fun x ↦ (one_add_norm_rpow_pos p x).ne').smul hu_cont
    have hg₀_zero : Tendsto g₀ (cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr <| hu_zero.congr fun x ↦ by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (one_add_norm_rpow_pos p x).le),
          div_eq_inv_mul]
    refine ⟨⟨⟨g₀, hg₀_cont⟩, hg₀_zero⟩, fun x ↦ ?_⟩
    change u x = (1 + ‖x‖ ^ p) • ((1 + ‖x‖ ^ p)⁻¹ • u x)
    rw [smul_smul, mul_inv_cancel₀ (one_add_norm_rpow_pos p x).ne', one_smul]
  · rintro ⟨g, hg⟩
    rw [funext hg, memXpZero_iff]
    refine ⟨hw_cont.smul g.continuous,
      (tendsto_zero_iff_norm_tendsto_zero.mp (zero_at_infty g)).congr fun x ↦ ?_⟩
    rw [norm_smul, Real.norm_of_nonneg (one_add_norm_rpow_pos p x).le,
      mul_div_cancel_left₀ _ (one_add_norm_rpow_pos p x).ne']

/-- The $i$-th coordinate signed measure of a vector measure valued in $\mathbb{R}^d$. -/
noncomputable def vectorEntry {d : ℕ}
    (F : VectorMeasure (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) (i : Fin d) :
    SignedMeasure (EuclideanSpace ℝ (Fin d)) :=
  VectorMeasure.mapRangeL (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin d ↦ ℝ) i) F
/-- Definitional unfolding of `vectorEntry`. -/
lemma vectorEntry_def {d : ℕ}
    (F : VectorMeasure (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) (i : Fin d) :
    vectorEntry F i =
      VectorMeasure.mapRangeL (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin d ↦ ℝ) i) F := by rfl
/-- Evaluation of `vectorEntry F i` on a Borel set. -/
@[simp, grind =] lemma vectorEntry_apply {d : ℕ}
    (F : VectorMeasure (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) (i : Fin d)
    (s : Set (EuclideanSpace ℝ (Fin d))) : vectorEntry F i s = F s i := by rfl
/-- `vectorEntry` of the zero vector measure is zero. -/
@[simp] lemma vectorEntry_zero {d : ℕ} (i : Fin d) :
    vectorEntry (0 : VectorMeasure (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) i = 0 :=
  by ext s; simp
/-- Additivity of `vectorEntry`. -/
@[simp] lemma vectorEntry_add {d : ℕ}
    (F₁ F₂ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) (i : Fin d) :
    vectorEntry (F₁ + F₂) i = vectorEntry F₁ i + vectorEntry F₂ i := by ext s; simp
/-- Subtraction compatibility of `vectorEntry`. -/
@[simp] lemma vectorEntry_sub {d : ℕ}
    (F₁ F₂ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) (i : Fin d) :
    vectorEntry (F₁ - F₂) i = vectorEntry F₁ i - vectorEntry F₂ i := by ext s; simp
/-- Negation compatibility of `vectorEntry`. -/
@[simp] lemma vectorEntry_neg {d : ℕ}
    (F : VectorMeasure (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) (i : Fin d) :
    vectorEntry (-F) i = -vectorEntry F i := by ext s; simp
/-- Scalar multiplication compatibility of `vectorEntry`. -/
@[simp] lemma vectorEntry_smul {d : ℕ} (c : ℝ)
    (F : VectorMeasure (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) (i : Fin d) :
    vectorEntry (c • F) i = c • vectorEntry F i := by ext s; simp

/-- Extensionality of $\mathbb{R}^d$-valued vector measures via `vectorEntry`. -/
theorem ext_vectorEntry {d : ℕ}
    {F₁ F₂ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (h : ∀ i : Fin d, vectorEntry F₁ i = vectorEntry F₂ i) : F₁ = F₂ := by
  ext s _ i; exact congrFun (congrArg DFunLike.coe (h i)) s

/-- Finite $p$-moment predicate $\mathcal{M}_p(\mathbb{R}^d)$ for signed Borel measures. -/
def MemSignedMeasureP {d : ℕ} (p : ℝ) (f₀ : SignedMeasure (EuclideanSpace ℝ (Fin d))) : Prop :=
  Integrable (fun x ↦ 1 + ‖x‖ ^ p) f₀.totalVariation
/-- Definitional unfolding of `MemSignedMeasureP`. -/
lemma memSignedMeasureP_def {d : ℕ} (p : ℝ) (f₀ : SignedMeasure (EuclideanSpace ℝ (Fin d))) :
    MemSignedMeasureP p f₀ = Integrable (fun x ↦ 1 + ‖x‖ ^ p) f₀.totalVariation := by rfl
/-- Logical characterization of `MemSignedMeasureP`. -/
@[simp, grind =] lemma memSignedMeasureP_iff {d : ℕ} {p : ℝ}
    {f₀ : SignedMeasure (EuclideanSpace ℝ (Fin d))} :
    MemSignedMeasureP p f₀ ↔ Integrable (fun x ↦ 1 + ‖x‖ ^ p) f₀.totalVariation := by rfl

/-- Finite $p$-moment predicate $\mathcal{M}_p(\mathbb{R}^d; \mathbb{R}^d)$ for vector Borel
measures. -/
def MemVectorMeasureP {d : ℕ} (p : ℝ)
    (F : VectorMeasure (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ i : Fin d, Integrable (fun x ↦ 1 + ‖x‖ ^ p) (vectorEntry F i).totalVariation
/-- Definitional unfolding of `MemVectorMeasureP`. -/
lemma memVectorMeasureP_def {d : ℕ} (p : ℝ)
    (F : VectorMeasure (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) :
    MemVectorMeasureP p F =
      ∀ i : Fin d, Integrable (fun x ↦ 1 + ‖x‖ ^ p) (vectorEntry F i).totalVariation := by rfl
/-- Logical characterization of `MemVectorMeasureP`. -/
@[simp, grind =] lemma memVectorMeasureP_iff {d : ℕ} {p : ℝ}
    {F : VectorMeasure (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))} :
    MemVectorMeasureP p F ↔
      ∀ i : Fin d, Integrable (fun x ↦ 1 + ‖x‖ ^ p) (vectorEntry F i).totalVariation := by rfl

/-- Every signed Borel measure belongs to `MemSignedMeasureP 0`. -/
lemma memSignedMeasureP_zero_exp {d : ℕ} (f₀ : SignedMeasure (EuclideanSpace ℝ (Fin d))) :
    MemSignedMeasureP 0 f₀ := by rw [memSignedMeasureP_iff]; simp

/-- Monotonicity $\mathcal{M}_q(\mathbb{R}^d) \subseteq \mathcal{M}_p(\mathbb{R}^d)$ for
$0 \le p \le q$. -/
theorem MemSignedMeasureP.mono {d : ℕ} {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q)
    {f₀ : SignedMeasure (EuclideanSpace ℝ (Fin d))} (h : MemSignedMeasureP q f₀) :
    MemSignedMeasureP p f₀ := by
  rw [memSignedMeasureP_iff] at h ⊢
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖x‖ ^ p) :=
    continuous_const.add (continuous_norm.rpow_const fun _ ↦ Or.inr hp)
  refine (h.const_mul 2).mono' hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (one_add_norm_rpow_pos p x).le]
  by_cases hx1 : ‖x‖ ≤ 1
  · linarith [Real.rpow_le_one (norm_nonneg x) hx1 hp, Real.rpow_nonneg (norm_nonneg x) q]
  · push Not at hx1
    linarith [Real.rpow_le_rpow_of_exponent_le hx1.le hpq, Real.rpow_nonneg (norm_nonneg x) q]

/-- Every $u \in X_p(\mathbb{R}^d; F)$ is integrable with respect to `f₀.totalVariation` for
$f_0 \in \mathcal{M}_p(\mathbb{R}^d)$. -/
lemma MemXp.integrable_totalVariation {d : ℕ} {F : Type*} [NormedAddCommGroup F] {p : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → F} (hu : MemXp p u)
    {f₀ : SignedMeasure (EuclideanSpace ℝ (Fin d))} (hf₀ : MemSignedMeasureP p f₀) :
    Integrable u f₀.totalVariation :=
  (hf₀.const_mul (xpNorm p u)).mono' hu.1.aestronglyMeasurable
    (ae_of_all _ fun x ↦ hu.norm_le_xpNorm x)

/-! ### 2. Duality Brackets and Dominated Convergence -/

private lemma posPart_le_totalVariation {α : Type*} [MeasurableSpace α] (s : SignedMeasure α) :
    s.toJordanDecomposition.posPart ≤ s.totalVariation := by
  rw [SignedMeasure.totalVariation]; exact Measure.le_add_right le_rfl

private lemma negPart_le_totalVariation {α : Type*} [MeasurableSpace α] (s : SignedMeasure α) :
    s.toJordanDecomposition.negPart ≤ s.totalVariation := by
  rw [SignedMeasure.totalVariation]; exact Measure.le_add_left le_rfl

/-- Scalar duality pairing $\langle u, f_0 \rangle = \int u\,\mathrm{d}f_{0,+} -
\int u\,\mathrm{d}f_{0,-}$. -/
noncomputable def pairSigned {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (f₀ : SignedMeasure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ∫ x, u x ∂f₀.toJordanDecomposition.posPart - ∫ x, u x ∂f₀.toJordanDecomposition.negPart
/-- Definitional unfolding of `pairSigned`. -/
lemma pairSigned_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (f₀ : SignedMeasure (EuclideanSpace ℝ (Fin d))) :
    pairSigned u f₀ = ∫ x, u x ∂f₀.toJordanDecomposition.posPart -
      ∫ x, u x ∂f₀.toJordanDecomposition.negPart := by rfl

/-- Vector duality pairing $\langle V, F \rangle = \sum_{i=1}^d \langle V_i, F_i \rangle$. -/
noncomputable def pairVector {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (F : VectorMeasure (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ∑ i : Fin d, pairSigned (fun x ↦ V x i) (vectorEntry F i)
/-- Definitional unfolding of `pairVector`. -/
lemma pairVector_def {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (F : VectorMeasure (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) :
    pairVector V F = ∑ i : Fin d, pairSigned (fun x ↦ V x i) (vectorEntry F i) := by rfl

/-- Matrix duality pairing $\langle \zeta, \sigma \rangle =
\sum_{i,j=1}^d \langle \zeta_{ij}, \sigma_{ij} \rangle$. -/
noncomputable def pairMatrix {d : ℕ} (ζ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (σ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ)) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, pairSigned (fun x ↦ ζ x i j) (σ.matrixEntry i j)
/-- Definitional unfolding of `pairMatrix`. -/
lemma pairMatrix_def {d : ℕ} (ζ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (σ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ)) :
    pairMatrix ζ σ =
      ∑ i : Fin d, ∑ j : Fin d, pairSigned (fun x ↦ ζ x i j) (σ.matrixEntry i j) := by rfl

/-- Agreement of `pairSigned u f₀` with the vector-measure scalar integral when `u` is integrable
with respect to `f₀.totalVariation`. -/
theorem pairSigned_eq_vectorMeasure_integral {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {f₀ : SignedMeasure (EuclideanSpace ℝ (Fin d))} (hu : Integrable u f₀.totalVariation) :
    pairSigned u f₀ = ∫ᵛ x, u x ∂[ContinuousLinearMap.mul ℝ ℝ; f₀] := by
  have hu' : f₀.Integrable u := by
    rwa [VectorMeasure.Integrable, ← SignedMeasure.totalVariation_eq_variation]
  exact (VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart f₀ hu').symm

/-- Pairing the zero function against any signed measure yields `0`. -/
@[simp] lemma pairSigned_zero_left {d : ℕ} (f₀ : SignedMeasure (EuclideanSpace ℝ (Fin d))) :
    pairSigned (fun _ ↦ 0) f₀ = 0 := by simp [pairSigned_def]
/-- Pairing any function against the zero signed measure yields `0`. -/
@[simp] lemma pairSigned_zero_right {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    pairSigned u (0 : SignedMeasure (EuclideanSpace ℝ (Fin d))) = 0 := by
  rw [pairSigned_def, SignedMeasure.toJordanDecomposition_zero]; simp
/-- Pairing a constant function against a signed measure `f₀`. -/
lemma pairSigned_const {d : ℕ} (c : ℝ) (f₀ : SignedMeasure (EuclideanSpace ℝ (Fin d))) :
    pairSigned (fun _ ↦ c) f₀ = c * f₀ Set.univ := by
  rw [pairSigned_eq_vectorMeasure_integral (integrable_const c), VectorMeasure.integral_const,
    ContinuousLinearMap.mul_apply']

/-- Additivity of `pairSigned` in its left argument. -/
lemma pairSigned_add_left {d : ℕ} {u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {f₀ : SignedMeasure (EuclideanSpace ℝ (Fin d))}
    (h₁ : Integrable u₁ f₀.totalVariation) (h₂ : Integrable u₂ f₀.totalVariation) :
    pairSigned (fun x ↦ u₁ x + u₂ x) f₀ = pairSigned u₁ f₀ + pairSigned u₂ f₀ := by
  have hp := posPart_le_totalVariation f₀
  have hn := negPart_le_totalVariation f₀
  rw [pairSigned_def, pairSigned_def, pairSigned_def,
    integral_add (h₁.mono_measure hp) (h₂.mono_measure hp),
    integral_add (h₁.mono_measure hn) (h₂.mono_measure hn)]
  ring
/-- Subtraction linearity of `pairSigned` in its left argument. -/
lemma pairSigned_sub_left {d : ℕ} {u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {f₀ : SignedMeasure (EuclideanSpace ℝ (Fin d))}
    (h₁ : Integrable u₁ f₀.totalVariation) (h₂ : Integrable u₂ f₀.totalVariation) :
    pairSigned (fun x ↦ u₁ x - u₂ x) f₀ = pairSigned u₁ f₀ - pairSigned u₂ f₀ := by
  have hp := posPart_le_totalVariation f₀
  have hn := negPart_le_totalVariation f₀
  rw [pairSigned_def, pairSigned_def, pairSigned_def,
    integral_sub (h₁.mono_measure hp) (h₂.mono_measure hp),
    integral_sub (h₁.mono_measure hn) (h₂.mono_measure hn)]
  ring
/-- Scalar homogeneity of `pairSigned` in its left argument. -/
lemma pairSigned_smul_left {d : ℕ} (c : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (f₀ : SignedMeasure (EuclideanSpace ℝ (Fin d))) :
    pairSigned (fun x ↦ c * u x) f₀ = c * pairSigned u f₀ := by
  rw [pairSigned_def, pairSigned_def, integral_const_mul, integral_const_mul, mul_sub]

/-- Total-variation bound `|pairSigned u f₀| ≤ ∫ |u| d|f₀|`. -/
lemma abs_pairSigned_le_integral_abs {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {f₀ : SignedMeasure (EuclideanSpace ℝ (Fin d))} (hu : Integrable u f₀.totalVariation) :
    |pairSigned u f₀| ≤ ∫ x, |u x| ∂f₀.totalVariation := by
  rw [pairSigned_eq_vectorMeasure_integral hu, ← Real.norm_eq_abs]
  have hle := VectorMeasure.norm_integral_le_integral_norm (B := ContinuousLinearMap.mul ℝ ℝ)
    (μ := f₀) (f := u)
  have hmul : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ by
      rw [one_mul]; exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun _ ↦
        by simp [norm_mul]
  rw [← SignedMeasure.totalVariation_eq_variation] at hle
  calc ‖∫ᵛ x, u x ∂[ContinuousLinearMap.mul ℝ ℝ; f₀]‖ ≤ 1 * ∫ x, ‖u x‖ ∂f₀.totalVariation :=
        hle.trans (mul_le_mul_of_nonneg_right hmul (integral_nonneg fun _ ↦ norm_nonneg _))
    _ = ∫ x, |u x| ∂f₀.totalVariation := by simp_rw [one_mul, Real.norm_eq_abs]

/-- Evaluation of `pairSigned` against `μ.toSignedMeasure` for a finite Borel measure `μ`. -/
lemma pairSigned_toSignedMeasure {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] (hu : Integrable u μ) :
    pairSigned u μ.toSignedMeasure = ∫ x, u x ∂μ := by
  have htv : μ.toSignedMeasure.totalVariation = μ := by
    rw [SignedMeasure.totalVariation_eq_variation, Measure.variation_toSignedMeasure]
  have hint : Integrable u μ.toSignedMeasure.totalVariation := by rwa [htv]
  rw [pairSigned_eq_vectorMeasure_integral hint, VectorMeasure.integral_mul_toSignedMeasure]

/-- Evaluation of `pairSigned` against a difference `ν.toSignedMeasure - μ.toSignedMeasure`. -/
lemma pairSigned_toSignedMeasure_sub {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : Integrable u μ) (hν : Integrable u ν) :
    pairSigned u (ν.toSignedMeasure - μ.toSignedMeasure) = ∫ x, u x ∂ν - ∫ x, u x ∂μ := by
  have hint : (ν.toSignedMeasure - μ.toSignedMeasure).Integrable u :=
    VectorMeasure.Integrable.sub_vectorMeasure
      (by rwa [VectorMeasure.Integrable, Measure.variation_toSignedMeasure])
      (by rwa [VectorMeasure.Integrable, Measure.variation_toSignedMeasure])
  have htv : Integrable u (ν.toSignedMeasure - μ.toSignedMeasure).totalVariation := by
    rwa [SignedMeasure.totalVariation_eq_variation]
  rw [pairSigned_eq_vectorMeasure_integral htv,
    VectorMeasure.integral_mul_toSignedMeasure_sub hν hμ]

/-- Evaluation of `pairSigned` against `θ.withDensityᵥ g`. -/
lemma pairSigned_withDensityᵥ {d : ℕ} {u g : EuclideanSpace ℝ (Fin d) → ℝ}
    {θ : Measure (EuclideanSpace ℝ (Fin d))} (hg : Integrable g θ)
    (hu : Integrable u (SignedMeasure.totalVariation (θ.withDensityᵥ g))) :
    pairSigned u (θ.withDensityᵥ g) = ∫ x, u x * g x ∂θ := by
  have hu' : (θ.withDensityᵥ g).Integrable u := by
    rwa [VectorMeasure.Integrable, ← SignedMeasure.totalVariation_eq_variation]
  rw [pairSigned_eq_vectorMeasure_integral hu,
    VectorMeasure.integral_withDensityᵥ (ContinuousLinearMap.mul ℝ ℝ) hg hu']
  rfl

/-- Integral representation of `pairMatrix ζ σ` against any dominating finite measure $\theta$. -/
theorem pairMatrix_eq_integral_matrixInner {d : ℕ}
    {ζ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {σ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ)}
    (hσ : IsSymmMatrixMeasure σ) {θ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure θ]
    (hdom : ∀ i j : Fin d, σ.matrixEntry i j ≪ᵥ θ.toENNRealVectorMeasure)
    (hζ_int : ∀ i j : Fin d, Integrable (fun x ↦ ζ x i j) (σ.matrixEntry i j).totalVariation)
    (hζ_mul : ∀ i j : Fin d, Integrable (fun x ↦ ζ x i j * matrixRNDeriv σ θ x i j) θ) :
    pairMatrix ζ σ = ∫ x, matrixInner (ζ x) (matrixRNDeriv σ θ x) ∂θ := by
  rw [pairMatrix_def]
  have hentry : ∀ i j : Fin d, pairSigned (fun x ↦ ζ x i j) (σ.matrixEntry i j) =
      ∫ x, ζ x i j * matrixRNDeriv σ θ x i j ∂θ := fun i j ↦ by
    have hrec : σ.matrixEntry i j = θ.withDensityᵥ ((σ.matrixEntry i j).rnDeriv θ) :=
      (SignedMeasure.withDensityᵥ_rnDeriv_eq _ θ (hdom i j)).symm
    have htv := hζ_int i j; rw [hrec] at htv ⊢
    rw [pairSigned_withDensityᵥ (SignedMeasure.integrable_rnDeriv _ θ) htv]
    exact integral_congr_ae (ae_of_all θ fun x ↦ by
      dsimp only; rw [← hσ.matrixRNDeriv_apply_eq_rnDeriv θ x i j])
  simp_rw [hentry, ← integral_finsetSum Finset.univ fun j _ ↦ hζ_mul _ j]
  rw [← integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hζ_mul i j]
  refine integral_congr_ae (ae_of_all θ fun x ↦ ?_)
  simp only [matrixInner_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply]
  rw [Finset.sum_comm]

/-- **Dominated convergence criterion in $X_p$**: if $(v_n)$ is uniformly bounded in $X_p$ and
converges pointwise to $0$, then $\langle v_n, f_0 \rangle \to 0$ for every $f_0 \in \mathcal{M}_p$.
-/
theorem tendsto_pairSigned_zero_of_bddAbove_xpNorm {d : ℕ} {p : ℝ}
    {v : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hv_xp : ∀ n, MemXp p (v n))
    (hbdd : BddAbove (Set.range fun n ↦ xpNorm p (v n)))
    (hlim : ∀ x, Tendsto (fun n ↦ v n x) atTop (𝓝 0))
    {f₀ : SignedMeasure (EuclideanSpace ℝ (Fin d))} (hf₀ : MemSignedMeasureP p f₀) :
    Tendsto (fun n ↦ pairSigned (v n) f₀) atTop (𝓝 0) := by
  let M : ℝ := sSup (Set.range fun n ↦ xpNorm p (v n))
  have hbound : ∀ n x, ‖v n x‖ ≤ M * (1 + ‖x‖ ^ p) := fun n x ↦ ((hv_xp n).norm_le_xpNorm x).trans
      (mul_le_mul_of_nonneg_right (le_csSup hbdd ⟨n, rfl⟩) (one_add_norm_rpow_pos p x).le)
  have hInt_bd : Integrable (fun x ↦ M * (1 + ‖x‖ ^ p)) f₀.variation :=
    SignedMeasure.totalVariation_eq_variation f₀ ▸ hf₀.const_mul M
  have heq : (fun n ↦ pairSigned (v n) f₀) =
      fun n ↦ ∫ᵛ x, v n x ∂[ContinuousLinearMap.mul ℝ ℝ; f₀] :=
    funext fun n ↦ pairSigned_eq_vectorMeasure_integral ((hv_xp n).integrable_totalVariation hf₀)
  rw [heq]
  simpa using VectorMeasure.tendsto_integral_of_dominated_convergence (f := fun _ ↦ (0 : ℝ))
    (fun x ↦ M * (1 + ‖x‖ ^ p)) (fun n ↦ (hv_xp n).1.aestronglyMeasurable) hInt_bd
    (fun n ↦ ae_of_all _ fun x ↦ hbound n x) (ae_of_all _ hlim)

/-- Vector-valued dominated convergence criterion in $X_p(\mathbb{R}^d; \mathbb{R}^d)$ paired
against $F \in \mathcal{M}_p(\mathbb{R}^d; \mathbb{R}^d)$. -/
theorem tendsto_pairVector_zero_of_bddAbove_xpNorm {d : ℕ} {p : ℝ}
    {V : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hV_xp : ∀ n, MemXp p (V n)) (hbdd : BddAbove (Set.range fun n ↦ xpNorm p (V n)))
    (hlim : ∀ x, Tendsto (fun n ↦ V n x) atTop (𝓝 0))
    {F : VectorMeasure (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hF : MemVectorMeasureP p F) :
    Tendsto (fun n ↦ pairVector (V n) F) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := hbdd
  simp_rw [pairVector_def]
  rw [← Finset.sum_const_zero (s := (Finset.univ : Finset (Fin d)))]
  exact tendsto_finsetSum Finset.univ fun i _ ↦ by
    have hxp_i : ∀ n, MemXp p (fun x ↦ V n x i) := fun n ↦
      ⟨continuous_apply_of_continuous (hV_xp n).1 i, xpNorm p (V n), fun x ↦
        (PiLp.norm_apply_le (V n x) i).trans ((hV_xp n).norm_le_xpNorm x)⟩
    have hbdd_i : BddAbove (Set.range fun n ↦ xpNorm p (fun x ↦ V n x i)) := ⟨max M 0, by
      rintro _ ⟨n, rfl⟩
      exact xpNorm_le_of_forall_le (le_max_right _ _) fun x ↦
        ((PiLp.norm_apply_le (V n x) i).trans ((hV_xp n).norm_le_xpNorm x)).trans
          (mul_le_mul_of_nonneg_right ((hM ⟨n, rfl⟩).trans (le_max_left _ _))
            (one_add_norm_rpow_pos p x).le)⟩
    have hlim_i : ∀ x, Tendsto (fun n ↦ V n x i) atTop (𝓝 0) := fun x ↦ by
      simpa [Function.comp_def] using
        (((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin d ↦ ℝ) i).continuous.tendsto 0).comp (hlim x))
    exact tendsto_pairSigned_zero_of_bddAbove_xpNorm hxp_i hbdd_i hlim_i (hF i)

/-! ### 3. First-Order Loads, Classical Hessian, and Double Divergence -/

/-- First-order distributional load $f = f_0 - \mathrm{div}\,F$ on $\mathbb{R}^d$. -/
@[ext] structure FirstOrderLoad (d : ℕ) where
  /-- Zero-order signed Borel measure component $f_0$. -/
  f₀ : SignedMeasure (EuclideanSpace ℝ (Fin d))
  /-- First-order vector Borel measure component $F$ (entering via $-\mathrm{div}\,F$). -/
  F : VectorMeasure (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))

/-- Pure zero-order load $f = \nu - \mu$ induced by two finite Borel measures $\mu, \nu$. -/
noncomputable def FirstOrderLoad.ofMeasure {d : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    FirstOrderLoad d := ⟨ν.toSignedMeasure - μ.toSignedMeasure, 0⟩
/-- Definitional unfolding of `FirstOrderLoad.ofMeasure`. -/
lemma FirstOrderLoad.ofMeasure_def {d : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    FirstOrderLoad.ofMeasure μ ν = ⟨ν.toSignedMeasure - μ.toSignedMeasure, 0⟩ := by rfl
/-- Zero-order component of `FirstOrderLoad.ofMeasure`. -/
@[simp, grind =] lemma FirstOrderLoad.ofMeasure_f₀ {d : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (FirstOrderLoad.ofMeasure μ ν).f₀ = ν.toSignedMeasure - μ.toSignedMeasure := by rfl
/-- First-order vector component of `FirstOrderLoad.ofMeasure`. -/
@[simp, grind =] lemma FirstOrderLoad.ofMeasure_F {d : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (FirstOrderLoad.ofMeasure μ ν).F = 0 := by rfl

/-- Moment admissibility $(f_0, F) \in \mathcal{M}_2(\mathbb{R}^d) \times
\mathcal{M}_1(\mathbb{R}^d; \mathbb{R}^d)$. -/
def FirstOrderLoad.IsAdmissible {d : ℕ} (f : FirstOrderLoad d) : Prop :=
  MemSignedMeasureP 2 f.f₀ ∧ MemVectorMeasureP 1 f.F
/-- Definitional unfolding of `FirstOrderLoad.IsAdmissible`. -/
lemma FirstOrderLoad.isAdmissible_def {d : ℕ} (f : FirstOrderLoad d) :
    f.IsAdmissible = (MemSignedMeasureP 2 f.f₀ ∧ MemVectorMeasureP 1 f.F) := by rfl
/-- Logical characterization of `FirstOrderLoad.IsAdmissible`. -/
@[simp, grind =] lemma FirstOrderLoad.isAdmissible_iff {d : ℕ} {f : FirstOrderLoad d} :
    f.IsAdmissible ↔ MemSignedMeasureP 2 f.f₀ ∧ MemVectorMeasureP 1 f.F := by rfl

/-- Global force and moment balance $\int f_0 = 0$ and $\int x\,f_0 + \int F = 0$. -/
def FirstOrderLoad.IsBalanced {d : ℕ} (f : FirstOrderLoad d) : Prop := f.f₀ Set.univ = 0 ∧
    ∀ i : Fin d, pairSigned (fun x ↦ x i) f.f₀ + vectorEntry f.F i Set.univ = 0
/-- Definitional unfolding of `FirstOrderLoad.IsBalanced`. -/
lemma FirstOrderLoad.isBalanced_def {d : ℕ} (f : FirstOrderLoad d) :
    f.IsBalanced = (f.f₀ Set.univ = 0 ∧
      ∀ i : Fin d, pairSigned (fun x ↦ x i) f.f₀ + vectorEntry f.F i Set.univ = 0) := by rfl
/-- Logical characterization of `FirstOrderLoad.IsBalanced`. -/
@[simp, grind =] lemma FirstOrderLoad.isBalanced_iff {d : ℕ} {f : FirstOrderLoad d} :
    f.IsBalanced ↔ f.f₀ Set.univ = 0 ∧
      ∀ i : Fin d, pairSigned (fun x ↦ x i) f.f₀ + vectorEntry f.F i Set.univ = 0 := by rfl

/-- Evaluation $\langle u, f \rangle = \langle u, f_0 \rangle + \langle \nabla u, F \rangle$ of a
first-order distributional load against a potential $u$. -/
noncomputable def FirstOrderLoad.eval {d : ℕ} (f : FirstOrderLoad d)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  pairSigned u f.f₀ + pairVector (gradient u) f.F
/-- Definitional unfolding of `FirstOrderLoad.eval`. -/
lemma FirstOrderLoad.eval_def {d : ℕ} (f : FirstOrderLoad d) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    f.eval u = pairSigned u f.f₀ + pairVector (gradient u) f.F := by rfl
/-- Pointwise evaluation of `FirstOrderLoad.eval`. -/
@[simp, grind =] lemma FirstOrderLoad.eval_apply {d : ℕ} (f : FirstOrderLoad d)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    f.eval u = pairSigned u f.f₀ + pairVector (gradient u) f.F := by rfl

/-- Evaluation of `FirstOrderLoad.ofMeasure μ ν` against an integrable potential `u`. -/
theorem FirstOrderLoad.eval_ofMeasure {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hμ : Integrable u μ) (hν : Integrable u ν) :
    (FirstOrderLoad.ofMeasure μ ν).eval u = ∫ x, u x ∂ν - ∫ x, u x ∂μ := by
  simp [FirstOrderLoad.eval_apply, pairVector_def, pairSigned_toSignedMeasure_sub hμ hν]

/-- `FirstOrderLoad.ofMeasure μ ν` is admissible whenever `μ` and `ν` have finite second moments. -/
theorem FirstOrderLoad.isAdmissible_ofMeasure {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 μ)
    (hν : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 ν) :
    (FirstOrderLoad.ofMeasure μ ν).IsAdmissible := by
  refine ⟨?_, fun _ ↦ by simp [SignedMeasure.totalVariation_zero]⟩
  rw [memSignedMeasureP_iff, FirstOrderLoad.ofMeasure_f₀]
  have hle : (ν.toSignedMeasure - μ.toSignedMeasure).totalVariation ≤ ν + μ := by
    rw [SignedMeasure.totalVariation_eq_variation, sub_eq_add_neg]
    refine VectorMeasure.variation_add_le.trans ?_
    rw [VectorMeasure.variation_neg, Measure.variation_toSignedMeasure,
      Measure.variation_toSignedMeasure]
  have hq : ∀ {η : Measure (EuclideanSpace ℝ (Fin d))}, [IsFiniteMeasure η] →
      MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 η →
        Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖x‖ ^ (2 : ℝ)) η := fun hη ↦ by
    simpa [Real.rpow_two] using (integrable_const (1 : ℝ)).add (hη.integrable_norm_pow two_ne_zero)
  exact ((hq hν).add_measure (hq hμ)).mono_measure hle

/-- For probability measures `μ, ν` with finite second moments, `FirstOrderLoad.ofMeasure μ ν` is
balanced iff `measureMean μ = measureMean ν`. -/
theorem FirstOrderLoad.isBalanced_ofMeasure_iff {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 μ)
    (hν : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 ν) :
    (FirstOrderLoad.ofMeasure μ ν).IsBalanced ↔ measureMean μ = measureMean ν := by
  rw [FirstOrderLoad.isBalanced_iff]
  have hmass : (FirstOrderLoad.ofMeasure μ ν).f₀ Set.univ = 0 := by
    simp [FirstOrderLoad.ofMeasure_f₀, Measure.toSignedMeasure_apply_measurable MeasurableSet.univ,
      measureReal_def]
  have hμ1 : Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) μ :=
    hμ.integrable one_le_two
  have hν1 : Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ν :=
    hν.integrable one_le_two
  have hcoord : ∀ (η : Measure (EuclideanSpace ℝ (Fin d))) (i : Fin d),
      Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) η →
      ∫ x, x i ∂η = (measureMean η) i := fun η i hη ↦ by
    simpa [measureMean_def] using
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin d ↦ ℝ) i).integral_comp_comm hη
  have hiμ : ∀ i : Fin d, Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) μ := fun i ↦
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin d ↦ ℝ) i).integrable_comp hμ1
  have hiν : ∀ i : Fin d, Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ν := fun i ↦
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin d ↦ ℝ) i).integrable_comp hν1
  refine ⟨fun ⟨_, hb⟩ ↦ ?_, fun hmean ↦ ⟨hmass, fun i ↦ ?_⟩⟩
  · ext i
    have hbi := hb i
    rw [FirstOrderLoad.ofMeasure_f₀, FirstOrderLoad.ofMeasure_F, vectorEntry_zero, zero_apply,
      add_zero, pairSigned_toSignedMeasure_sub (hiμ i) (hiν i), hcoord μ i hμ1, hcoord ν i hν1]
      at hbi
    linarith
  · rw [FirstOrderLoad.ofMeasure_f₀, FirstOrderLoad.ofMeasure_F, vectorEntry_zero, zero_apply,
      add_zero, pairSigned_toSignedMeasure_sub (hiμ i) (hiν i), hcoord μ i hμ1, hcoord ν i hν1,
      hmean, sub_self]

private lemma gradient_affine_eq {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradient (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪a, y⟫ + b) x = a :=
  HasGradientAt.gradient <| by
    rw [hasGradientAt_iff_hasFDerivAt]
    simpa using ((toDual ℝ (EuclideanSpace ℝ (Fin d)) a).hasFDerivAt (x := x)).add_const b

/-- Balance of $f$ is equivalent to orthogonality $\langle u, f \rangle = 0$ against all affine
functions $u(x) = \langle a, x \rangle + b$. -/
theorem FirstOrderLoad.isBalanced_iff_forall_affine {d : ℕ} {f : FirstOrderLoad d}
    (hf₀ : MemSignedMeasureP 1 f.f₀) :
    f.IsBalanced ↔ ∀ (a : EuclideanSpace ℝ (Fin d)) (b : ℝ), f.eval (fun x ↦ ⟪a, x⟫ + b) = 0 := by
  have hxi_int : ∀ i : Fin d, Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i)
      f.f₀.totalVariation := fun i ↦
    MemXp.integrable_totalVariation ⟨continuous_apply_of_continuous continuous_id i, 1, fun x ↦ by
      rw [one_mul, Real.rpow_one]
      exact (PiLp.norm_apply_le x i).trans (by linarith [norm_nonneg x])⟩ hf₀
  have hinner_eq : ∀ a : EuclideanSpace ℝ (Fin d), pairSigned (fun x ↦ ⟪a, x⟫) f.f₀ =
        ∑ i : Fin d, a i * pairSigned (fun x ↦ x i) f.f₀ := fun a ↦ by
    have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪a, x⟫) = fun x ↦ ∑ i : Fin d, a i * x i := by
      funext x; simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    have hp := posPart_le_totalVariation f.f₀
    have hn := negPart_le_totalVariation f.f₀
    rw [heq, pairSigned_def,
      integral_finsetSum Finset.univ fun i _ ↦ ((hxi_int i).const_mul (a i)).mono_measure hp,
      integral_finsetSum Finset.univ fun i _ ↦ ((hxi_int i).const_mul (a i)).mono_measure hn,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← pairSigned_def (fun x ↦ a i * x i) f.f₀, pairSigned_smul_left]
  have haff_eval : ∀ (a : EuclideanSpace ℝ (Fin d)) (b : ℝ), f.eval (fun x ↦ ⟪a, x⟫ + b) =
        b * f.f₀ Set.univ +
          ∑ i : Fin d, a i * (pairSigned (fun x ↦ x i) f.f₀ + vectorEntry f.F i Set.univ) :=
    fun a b ↦ by
      have ha_int : Integrable (fun x ↦ ⟪a, x⟫) f.f₀.totalVariation := by
        have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪a, x⟫) =
            fun x ↦ ∑ i : Fin d, a i * x i := by
          funext x; simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
        rw [heq]; exact integrable_finsetSum Finset.univ fun i _ ↦ (hxi_int i).const_mul (a i)
      rw [FirstOrderLoad.eval_apply, pairSigned_add_left ha_int (integrable_const b),
        pairSigned_const, hinner_eq, pairVector_def]
      simp_rw [gradient_affine_eq a b, pairSigned_const]
      have hsum : (∑ i : Fin d, a i * pairSigned (fun x ↦ x i) f.f₀) +
          (∑ i : Fin d, a i * vectorEntry f.F i Set.univ) =
          ∑ i : Fin d, a i * (pairSigned (fun x ↦ x i) f.f₀ + vectorEntry f.F i Set.univ) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ (mul_add _ _ _).symm
      linarith
  rw [FirstOrderLoad.isBalanced_iff]
  refine ⟨fun ⟨hb0, hbi⟩ a b ↦ by rw [haff_eval, hb0]; simp_rw [hbi]; simp,
    fun hall ↦ ⟨?_, fun i ↦ ?_⟩⟩
  · have h0 := hall 0 1; rw [haff_eval] at h0; simpa using h0
  · have hi := hall (EuclideanSpace.single i 1) 0
    rw [haff_eval, zero_mul, zero_add, Finset.sum_eq_single i] at hi
    · simpa using hi
    · intro j _ hji; simp [hji]
    · intro h; exact absurd (Finset.mem_univ i) h

/-- Adding an affine function leaves `f.eval` unchanged when `f` is admissible and balanced. -/
theorem FirstOrderLoad.eval_add_affine {d : ℕ} {f : FirstOrderLoad d}
    (hadm : f.IsAdmissible) (hbal : f.IsBalanced)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_diff : Differentiable ℝ u)
    (hu_xp : MemXp 2 u) (hgrad_xp : MemXp 1 (gradient u)) (a : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    f.eval (fun x ↦ u x + (⟪a, x⟫ + b)) = f.eval u := by
  have hf1 : MemSignedMeasureP 1 f.f₀ := hadm.1.mono zero_le_one one_le_two
  have haff_xp : MemXp 2 (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪a, x⟫ + b) :=
    ⟨by fun_prop, ‖a‖ + |b|, fun x ↦ by
      have h1 := (abs_add_le (⟪a, x⟫) b).trans (add_le_add (abs_real_inner_le_norm a x) le_rfl)
      rw [Real.norm_eq_abs, Real.rpow_two]
      nlinarith [sq_nonneg (‖x‖ - 1), norm_nonneg x, norm_nonneg a, abs_nonneg b, sq_nonneg ‖x‖]⟩
  have hgrad_add : ∀ x, gradient (fun y ↦ u y + (⟪a, y⟫ + b)) x = gradient u x + a := fun x ↦
    HasGradientAt.gradient <| by
      rw [hasGradientAt_iff_hasFDerivAt, map_add, toDual_gradient]
      have ha : HasFDerivAt (fun y ↦ ⟪a, y⟫ + b) (toDual ℝ (EuclideanSpace ℝ (Fin d)) a) x := by
        simpa using ((toDual ℝ (EuclideanSpace ℝ (Fin d)) a).hasFDerivAt (x := x)).add_const b
      exact (hu_diff x).hasFDerivAt.add ha
  rw [FirstOrderLoad.eval_apply, pairSigned_add_left (hu_xp.integrable_totalVariation hadm.1)
      (haff_xp.integrable_totalVariation hadm.1)]
  have hpv : pairVector (gradient fun y ↦ u y + (⟪a, y⟫ + b)) f.F =
      pairVector (gradient u) f.F + pairVector (gradient fun y ↦ ⟪a, y⟫ + b) f.F := by
    rw [pairVector_def, pairVector_def, pairVector_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [hgrad_add, gradient_affine_eq]
    have hgi_xp : MemXp 1 (fun x ↦ gradient u x i) :=
      ⟨continuous_apply_of_continuous hgrad_xp.1 i, xpNorm 1 (gradient u),
        fun x ↦ (PiLp.norm_apply_le _ i).trans (hgrad_xp.norm_le_xpNorm x)⟩
    exact pairSigned_add_left (hgi_xp.integrable_totalVariation (hadm.2 i)) (integrable_const (a i))
  rw [hpv, show pairSigned u f.f₀ + pairSigned (fun x ↦ ⟪a, x⟫ + b) f.f₀ +
      (pairVector (gradient u) f.F + pairVector (gradient fun y ↦ ⟪a, y⟫ + b) f.F) =
      f.eval u + f.eval (fun x ↦ ⟪a, x⟫ + b) by
        rw [FirstOrderLoad.eval_apply, FirstOrderLoad.eval_apply]; ring,
    (f.isBalanced_iff_forall_affine hf1).mp hbal a b, add_zero]

/-- Continuity of `gradient φ` for $C^1$ functions $\varphi$. -/
lemma continuous_gradient_of_contDiff {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ 1 φ) : Continuous (gradient φ) := by
  have heq : gradient φ = (toDual ℝ (EuclideanSpace ℝ (Fin d))).symm ∘ fderiv ℝ φ :=
    funext fun _ ↦ (toDual ℝ _).symm_apply_eq.mpr toDual_gradient.symm
  rw [heq]; exact (toDual ℝ _).symm.continuous.comp (hφ.continuous_fderiv one_ne_zero)

/-- Classical Hessian matrix $(\nabla^2 \varphi(x))_{ij} = \partial_j \partial_i \varphi(x)$ in the
standard orthonormal basis of $\mathbb{R}^d$. -/
noncomputable def hessianMatrix {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    fderiv ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single i 1)) x (EuclideanSpace.single j 1)
/-- Definitional unfolding of `hessianMatrix`. -/
lemma hessianMatrix_def {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : hessianMatrix φ x = Matrix.of fun i j ↦
      fderiv ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single j 1) := by rfl
/-- Entrywise evaluation of `hessianMatrix`. -/
@[simp, grind =] lemma hessianMatrix_apply {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) : hessianMatrix φ x i j =
      fderiv ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single j 1) := by rfl

/-- Expression of `hessianMatrix φ x i j` via `fderiv ℝ (fderiv ℝ φ) x`. -/
lemma hessianMatrix_apply_eq_sndFDeriv {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : DifferentiableAt ℝ (fderiv ℝ φ) x) (i j : Fin d) :
    hessianMatrix φ x i j =
      fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) := by
  let ev : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)
  have hfd : HasFDerivAt (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single i 1))
      (ev.comp (fderiv ℝ (fderiv ℝ φ) x)) x := ev.hasFDerivAt.comp x hx.hasFDerivAt
  rw [hessianMatrix_apply, hfd.fderiv]; rfl

/-- Continuity of each entry of `hessianMatrix φ` for $C^2$ functions $\varphi$. -/
lemma continuous_hessianMatrix_apply {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ 2 φ) (i j : Fin d) : Continuous (fun x ↦ hessianMatrix φ x i j) := by
  have hd1 : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
  have heq : (fun x ↦ hessianMatrix φ x i j) =
      fun x ↦ fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) :=
    funext fun x ↦ hessianMatrix_apply_eq_sndFDeriv (hd1.differentiable one_ne_zero x) i j
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp
    ((ContinuousLinearMap.apply ℝ (_ →L[ℝ] ℝ) (EuclideanSpace.single j 1)).continuous.comp
      (hd1.continuous_fderiv one_ne_zero))

/-- Symmetry of `hessianMatrix φ x` whenever `φ` is differentiable everywhere and `fderiv ℝ φ` is
differentiable at `x`. -/
theorem isSymm_hessianMatrix_of_differentiableAt {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : Differentiable ℝ φ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : DifferentiableAt ℝ (fderiv ℝ φ) x) : (hessianMatrix φ x).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, hessianMatrix_apply_eq_sndFDeriv hx,
    hessianMatrix_apply_eq_sndFDeriv hx]
  exact second_derivative_symmetric (fun y ↦ (hφ y).hasFDerivAt) hx.hasFDerivAt _ _

/-- Symmetry of `hessianMatrix φ x` for $C^2$ functions $\varphi$. -/
theorem isSymm_hessianMatrix {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ 2 φ) (x : EuclideanSpace ℝ (Fin d)) : (hessianMatrix φ x).IsSymm :=
  isSymm_hessianMatrix_of_differentiableAt (hφ.differentiable (by norm_num))
    ((hφ.contDiffAt.fderiv_right (by norm_num)).differentiableAt one_ne_zero)

private lemma fderiv_apply_single_eq_gradient {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    fderiv ℝ g y (EuclideanSpace.single i 1) = gradient g y i := by
  rw [← inner_gradient_left, EuclideanSpace.inner_single_right]; simp

/-- Whenever `gradient u` is differentiable at `x`, the linear operator of `hessianMatrix u x`
equals `fderiv ℝ (gradient u) x`. -/
theorem toEuclideanCLM_hessianMatrix_eq_fderiv_gradient {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : DifferentiableAt ℝ (gradient u) x) :
    Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (hessianMatrix u x) = fderiv ℝ (gradient u) x := by
  ext v i
  change (WithLp.ofLp (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (hessianMatrix u x) v)) i = _
  rw [Matrix.ofLp_toEuclideanCLM]
  simp only [Matrix.mulVec, dotProduct]
  have hev : ∀ j : Fin d, hessianMatrix u x i j =
      (fderiv ℝ (gradient u) x (EuclideanSpace.single j 1)) i := fun j ↦ by
    rw [hessianMatrix_apply]; simp_rw [fderiv_apply_single_eq_gradient u _ i]
    let pr := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin d ↦ ℝ) i
    have hfd : HasFDerivAt (fun y ↦ gradient u y i) (pr.comp (fderiv ℝ (gradient u) x)) x :=
      pr.hasFDerivAt.comp x hx.hasFDerivAt
    rw [hfd.fderiv]; rfl
  simp_rw [hev]
  have hv_eq : v = ∑ j : Fin d, v j • EuclideanSpace.single j 1 := by
    ext k; simp [Pi.single_apply]
  conv_rhs => rw [hv_eq, map_sum]
  simp only [WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Double distributional divergence $\mathrm{div}^2 \sigma = f$ in $\mathcal{D}'(\mathbb{R}^d)$. -/
def HasDiv2 {d : ℕ} (σ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ))
    (f : FirstOrderLoad d) : Prop :=
  IsSymmMatrixMeasure σ ∧ ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      pairMatrix (hessianMatrix φ) σ = f.eval φ
/-- Definitional unfolding of `HasDiv2`. -/
lemma hasDiv2_def {d : ℕ} (σ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ))
    (f : FirstOrderLoad d) : HasDiv2 σ f = (IsSymmMatrixMeasure σ ∧
      ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        pairMatrix (hessianMatrix φ) σ = f.eval φ) := by rfl
/-- Logical characterization of `HasDiv2`. -/
@[simp, grind =] lemma hasDiv2_iff {d : ℕ}
    {σ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ)}
    {f : FirstOrderLoad d} : HasDiv2 σ f ↔ IsSymmMatrixMeasure σ ∧
      ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        pairMatrix (hessianMatrix φ) σ = f.eval φ := by rfl

/-! ### 4. Global Integration by Parts on $\mathbb{R}^d$ -/

private lemma abs_apply_single_le_opNorm₂ {d : ℕ}
    (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (i j : Fin d) :
    |T (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)| ≤ ‖T‖ := by
  let ei : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  let ej : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j 1
  rw [← Real.norm_eq_abs]
  calc ‖(T ej) ei‖ ≤ ‖T ej‖ * ‖ei‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖T‖ * ‖ej‖ * ‖ei‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = ‖T‖ := by simp [ei, ej]

private lemma norm_bump_conv_le {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    {g : EuclideanSpace ℝ (Fin d) → F} (hg : Continuous g)
    {B : ℝ} (hB : ∀ y, ‖g y‖ ≤ B) (x : EuclideanSpace ℝ (Fin d)) :
    ‖(ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x‖ ≤ B := by
  rw [convolution_def]
  have hc : Continuous (fun t ↦ ρ.normed volume t • g (x - t)) :=
    ρ.continuous_normed.smul (hg.comp (continuous_const.sub continuous_id))
  have hint1 : Integrable (fun t ↦ ρ.normed volume t • g (x - t)) volume :=
    hc.integrable_of_hasCompactSupport ρ.hasCompactSupport_normed.smul_right
  have hint2 : Integrable (fun t ↦ ρ.normed volume t * B) volume :=
    (ρ.continuous_normed.integrable_of_hasCompactSupport ρ.hasCompactSupport_normed).mul_const B
  calc ‖∫ t, (ContinuousLinearMap.lsmul ℝ ℝ (ρ.normed volume t)) (g (x - t)) ∂volume‖
      ≤ ∫ t, ‖ρ.normed volume t • g (x - t)‖ ∂volume := norm_integral_le_integral_norm _
    _ ≤ ∫ t, ρ.normed volume t * B ∂volume := integral_mono hint1.norm hint2 fun t ↦ by
          dsimp only; rw [norm_smul, Real.norm_of_nonneg (ρ.nonneg_normed t)]
          exact mul_le_mul_of_nonneg_left (hB (x - t)) (ρ.nonneg_normed t)
    _ = B := by rw [integral_mul_const, ρ.integral_normed, one_mul]

private lemma tendsto_pairSigned_of_bdd {d : ℕ} {p : ℝ}
    {g : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {g₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ∀ n, Continuous (g n)) (hg₀ : Continuous g₀)
    {C : ℝ} (hC : 0 ≤ C) (hbd : ∀ n x, |g n x| ≤ C * (1 + ‖x‖ ^ p))
    (hlim : ∀ x, Tendsto (fun n ↦ g n x) atTop (𝓝 (g₀ x)))
    {s : SignedMeasure (EuclideanSpace ℝ (Fin d))} (hs : MemSignedMeasureP p s) :
    Tendsto (fun n ↦ pairSigned (g n) s) atTop (𝓝 (pairSigned g₀ s)) := by
  have hg₀_bd : ∀ x, |g₀ x| ≤ C * (1 + ‖x‖ ^ p) := fun x ↦
    le_of_tendsto (continuous_abs.continuousAt.tendsto.comp (hlim x))
      (Eventually.of_forall fun n ↦ hbd n x)
  have hg_xp : ∀ n, MemXp p (g n) := fun n ↦
    ⟨hg n, C, fun x ↦ (Real.norm_eq_abs _).trans_le (hbd n x)⟩
  have hg₀_xp : MemXp p g₀ := ⟨hg₀, C, fun x ↦ (Real.norm_eq_abs _).trans_le (hg₀_bd x)⟩
  have hd_bd : ∀ n x, ‖g n x - g₀ x‖ ≤ (2 * C) * (1 + ‖x‖ ^ p) := fun n x ↦ by
    rw [Real.norm_eq_abs]
    calc |g n x - g₀ x| ≤ |g n x| + |g₀ x| := abs_sub _ _
      _ ≤ C * (1 + ‖x‖ ^ p) + C * (1 + ‖x‖ ^ p) := add_le_add (hbd n x) (hg₀_bd x)
      _ = (2 * C) * (1 + ‖x‖ ^ p) := by ring
  have hd_xp : ∀ n, MemXp p (fun x ↦ g n x - g₀ x) := fun n ↦ ⟨(hg n).sub hg₀, 2 * C, hd_bd n⟩
  have hd_bdd : BddAbove (Set.range fun n ↦ xpNorm p (fun x ↦ g n x - g₀ x)) :=
    ⟨2 * C, by rintro _ ⟨n, rfl⟩; exact xpNorm_le_of_forall_le (by positivity) (hd_bd n)⟩
  have hd_lim : ∀ x, Tendsto (fun n ↦ g n x - g₀ x) atTop (𝓝 0) := fun x ↦ by
    simpa using (hlim x).sub_const (g₀ x)
  have ht0 := tendsto_pairSigned_zero_of_bddAbove_xpNorm hd_xp hd_bdd hd_lim hs
  have heq : ∀ n, pairSigned (g n) s = pairSigned (fun x ↦ g n x - g₀ x) s + pairSigned g₀ s :=
    fun n ↦ by
      rw [pairSigned_sub_left ((hg_xp n).integrable_totalVariation hs)
        (hg₀_xp.integrable_totalVariation hs), sub_add_cancel]
  simp_rw [heq]; simpa using ht0.add_const (pairSigned g₀ s)

private lemma exists_nonneg_bound {E F : Type*} [TopologicalSpace E] [SeminormedAddCommGroup F]
    {g : E → F} (hcs : HasCompactSupport g) (hc : Continuous g) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖g x‖ ≤ B := by
  obtain ⟨B', hB'⟩ := hcs.exists_bound_of_continuous hc
  exact ⟨max B' 0, le_max_right _ _, fun x ↦ (hB' x).trans (le_max_left _ _)⟩

/-- Extension of `HasDiv2 σ f` from $C_c^\infty(\mathbb{R}^d)$ to compactly supported $C^2$
test functions $\varphi \in C_c^2(\mathbb{R}^d)$ via smooth bump convolution. -/
theorem hasDiv2_apply_of_contDiff_two {d : ℕ}
    {σ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ)}
    {f : FirstOrderLoad d} (hdiv : HasDiv2 σ f)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_c2 : ContDiff ℝ 2 φ)
    (hφ_cs : HasCompactSupport φ) : pairMatrix (hessianMatrix φ) σ = f.eval φ := by
  let E := EuclideanSpace ℝ (Fin d)
  have hφ_c1 : ContDiff ℝ 1 φ := hφ_c2.of_le one_le_two
  have hd1_c1 : ContDiff ℝ 1 (fderiv ℝ φ) := hφ_c2.fderiv_right (by norm_num)
  have hd1_cs : HasCompactSupport (fderiv ℝ φ) := hφ_cs.fderiv ℝ
  have hd2_cont : Continuous (fderiv ℝ (fderiv ℝ φ)) := hd1_c1.continuous_fderiv one_ne_zero
  obtain ⟨B₀, hB₀_nn, hB₀⟩ := exists_nonneg_bound hφ_cs hφ_c2.continuous
  obtain ⟨B₁, hB₁_nn, hB₁⟩ := exists_nonneg_bound hd1_cs hd1_c1.continuous
  obtain ⟨B₂, hB₂_nn, hB₂⟩ := exists_nonneg_bound (hd1_cs.fderiv ℝ) hd2_cont
  let r : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hr : ∀ n, 0 < r n := fun n ↦ by dsimp [r]; positivity
  let ρ : ℕ → ContDiffBump (0 : E) := fun n ↦ ⟨r n / 2, r n, half_pos (hr n), half_lt_self (hr n)⟩
  let ψ : ℕ → E → ℝ := fun n ↦ (ρ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ
  have hr_lim : Tendsto (fun n ↦ (ρ n).rOut) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hψ_smooth : ∀ n, ContDiff ℝ ∞ (ψ n) := fun n ↦
    contDiff_infty.mpr fun m ↦ (ρ n).hasCompactSupport_normed.contDiff_convolution_left _
      ((ρ n).contDiff_normed (n := m)) hφ_c2.continuous.locallyIntegrable
  have hψ_c2 : ∀ n, ContDiff ℝ 2 (ψ n) := fun n ↦ (hψ_smooth n).of_le (by simp)
  have hψ_eq : ∀ n, pairMatrix (hessianMatrix (ψ n)) σ = f.eval (ψ n) := fun n ↦
    hdiv.2 (ψ n) (hψ_smooth n) ((ρ n).hasCompactSupport_normed.convolution _ hφ_cs)
  have hd1_ψ : ∀ n,
      fderiv ℝ (ψ n) = (ρ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fderiv ℝ φ :=
    fun n ↦ by
      ext1 x; rw [(hφ_cs.hasFDerivAt_convolution_right _
        (ρ n).continuous_normed.locallyIntegrable hφ_c1 x).fderiv, convolution_def, convolution_def]
      exact congrArg _ (funext fun _ ↦ ContinuousLinearMap.ext fun _ ↦
        by simp [ContinuousLinearMap.precompR_apply])
  have hd2_ψ : ∀ n, fderiv ℝ (fderiv ℝ (ψ n)) =
      (ρ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fderiv ℝ (fderiv ℝ φ) :=
    fun n ↦ by
      rw [hd1_ψ n]; ext1 x; rw [(hd1_cs.hasFDerivAt_convolution_right _
        (ρ n).continuous_normed.locallyIntegrable hd1_c1 x).fderiv, convolution_def,
        convolution_def]
      exact congrArg _ (funext fun _ ↦ ContinuousLinearMap.ext fun _ ↦
        by simp [ContinuousLinearMap.precompR_apply])
  have ht_f0 : Tendsto (fun n ↦ pairSigned (ψ n) f.f₀) atTop (𝓝 (pairSigned φ f.f₀)) :=
    tendsto_pairSigned_of_bdd (fun n ↦ (hψ_c2 n).continuous) hφ_c2.continuous hB₀_nn (fun n x ↦ by
        rw [Real.rpow_zero]; have h := norm_bump_conv_le (ρ n) hφ_c2.continuous hB₀ x
        rw [Real.norm_eq_abs] at h; linarith)
      (fun x ↦ ContDiffBump.convolution_tendsto_right_of_continuous hr_lim hφ_c2.continuous x)
      (memSignedMeasureP_zero_exp _)
  have ht_F : Tendsto (fun n ↦ pairVector (gradient (ψ n)) f.F) atTop
      (𝓝 (pairVector (gradient φ) f.F)) := by
    simp_rw [pairVector_def]; refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
    let pr := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin d ↦ ℝ) i
    refine tendsto_pairSigned_of_bdd (fun n ↦ continuous_apply_of_continuous
        (continuous_gradient_of_contDiff ((hψ_c2 n).of_le one_le_two)) i)
      (continuous_apply_of_continuous (continuous_gradient_of_contDiff hφ_c1) i) hB₁_nn
      (fun n x ↦ ?_) (fun x ↦ ?_) (memSignedMeasureP_zero_exp _)
    · rw [Real.rpow_zero, ← Real.norm_eq_abs]
      have hn : ‖gradient (ψ n) x‖ = ‖fderiv ℝ (ψ n) x‖ := by
        rw [← toDual_gradient, LinearIsometryEquiv.norm_map]
      have h := (PiLp.norm_apply_le (gradient (ψ n) x) i).trans
        (hn.trans_le (hd1_ψ n ▸ norm_bump_conv_le (ρ n) hd1_c1.continuous hB₁ x))
      linarith
    · have heq : ∀ g : E → ℝ, gradient g x i = pr ((toDual ℝ E).symm (fderiv ℝ g x)) := fun g ↦ by
        rw [← (toDual ℝ E).symm_apply_eq.mpr toDual_gradient.symm]; rfl
      simp_rw [heq, hd1_ψ]
      exact (pr.continuous.comp (toDual ℝ E).symm.continuous).continuousAt.tendsto.comp
        (ContDiffBump.convolution_tendsto_right_of_continuous (μ := (volume : Measure E))
          hr_lim hd1_c1.continuous x)
  have ht_σ : Tendsto (fun n ↦ pairMatrix (hessianMatrix (ψ n)) σ) atTop
      (𝓝 (pairMatrix (hessianMatrix φ) σ)) := by
    simp_rw [pairMatrix_def]
    refine tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_finsetSum Finset.univ fun j _ ↦ ?_
    refine tendsto_pairSigned_of_bdd (fun n ↦ continuous_hessianMatrix_apply (hψ_c2 n) i j)
      (continuous_hessianMatrix_apply hφ_c2 i j) hB₂_nn
      (fun n x ↦ ?_) (fun x ↦ ?_) (memSignedMeasureP_zero_exp _)
    · rw [Real.rpow_zero, hessianMatrix_apply_eq_sndFDeriv
        (((hψ_c2 n).fderiv_right (by norm_num)).differentiable one_ne_zero x)]
      have h := (abs_apply_single_le_opNorm₂ _ i j).trans
        (hd2_ψ n ▸ norm_bump_conv_le (ρ n) hd2_cont hB₂ x)
      linarith
    · have hn : ∀ n, hessianMatrix (ψ n) x i j = fderiv ℝ (fderiv ℝ (ψ n)) x
          (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) := fun n ↦
        hessianMatrix_apply_eq_sndFDeriv
          (((hψ_c2 n).fderiv_right (by norm_num)).differentiable one_ne_zero x) i j
      simp_rw [hn, hessianMatrix_apply_eq_sndFDeriv (hd1_c1.differentiable one_ne_zero x), hd2_ψ]
      exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp
        (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ)
          (EuclideanSpace.single j 1)).continuous).continuousAt.tendsto.comp
        (ContDiffBump.convolution_tendsto_right_of_continuous (μ := (volume : Measure E))
          hr_lim hd2_cont x)
  exact tendsto_nhds_unique ht_σ ((ht_f0.add ht_F).congr fun n ↦ (hψ_eq n).symm)

private lemma hessianMatrix_add_affine {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : Differentiable ℝ u) (a : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    hessianMatrix (fun y ↦ u y + (⟪a, y⟫ + b)) x = hessianMatrix u x := by
  ext i j; rw [hessianMatrix_apply, hessianMatrix_apply]
  have h1 : (fun y ↦ fderiv ℝ (fun z ↦ u z + (⟪a, z⟫ + b)) y (EuclideanSpace.single i 1)) =
      fun y ↦ fderiv ℝ u y (EuclideanSpace.single i 1) + a i := funext fun y ↦ by
    have ha : HasFDerivAt (fun z ↦ ⟪a, z⟫ + b) (toDual ℝ (EuclideanSpace ℝ (Fin d)) a) y := by
      simpa using ((toDual ℝ (EuclideanSpace ℝ (Fin d)) a).hasFDerivAt (x := y)).add_const b
    have hfd : HasFDerivAt (fun z ↦ u z + (⟪a, z⟫ + b))
        (fderiv ℝ u y + toDual ℝ (EuclideanSpace ℝ (Fin d)) a) y := (hu y).hasFDerivAt.add ha
    rw [hfd.fderiv]; simp [EuclideanSpace.inner_single_right]
  rw [h1, fderiv_add_const]

private lemma hessianMatrix_mul_of_contDiff_two {d : ℕ}
    {η w : EuclideanSpace ℝ (Fin d) → ℝ} (hη : ContDiff ℝ 2 η) (hw : ContDiff ℝ 2 w)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    hessianMatrix (fun y ↦ η y * w y) x i j =
      η x * hessianMatrix w x i j + gradient η x i * gradient w x j +
        gradient w x i * gradient η x j + w x * hessianMatrix η x i j := by
  have hη_d : Differentiable ℝ η := hη.differentiable (by norm_num)
  have hw_d : Differentiable ℝ w := hw.differentiable (by norm_num)
  have hfirst : ∀ y, fderiv ℝ (fun z ↦ η z * w z) y (EuclideanSpace.single i 1) =
      η y * fderiv ℝ w y (EuclideanSpace.single i 1) +
        w y * fderiv ℝ η y (EuclideanSpace.single i 1) := fun y ↦ by
    have hfd : HasFDerivAt (fun z ↦ η z * w z) (η y • fderiv ℝ w y + w y • fderiv ℝ η y) y :=
      (hη_d y).hasFDerivAt.mul (hw_d y).hasFDerivAt
    rw [hfd.fderiv]; simp
  let evi : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)
  have hd_ηi : DifferentiableAt ℝ (fun y ↦ fderiv ℝ η y (EuclideanSpace.single i 1)) x :=
    evi.differentiableAt.comp x ((hη.fderiv_right (by norm_num)).differentiable one_ne_zero x)
  have hd_wi : DifferentiableAt ℝ (fun y ↦ fderiv ℝ w y (EuclideanSpace.single i 1)) x :=
    evi.differentiableAt.comp x ((hw.fderiv_right (by norm_num)).differentiable one_ne_zero x)
  rw [hessianMatrix_apply, funext hfirst]
  have hfd2 : HasFDerivAt
      (fun y ↦ η y * fderiv ℝ w y (EuclideanSpace.single i 1) +
        w y * fderiv ℝ η y (EuclideanSpace.single i 1))
      ((η x • fderiv ℝ (fun y ↦ fderiv ℝ w y (EuclideanSpace.single i 1)) x +
          fderiv ℝ w x (EuclideanSpace.single i 1) • fderiv ℝ η x) +
        (w x • fderiv ℝ (fun y ↦ fderiv ℝ η y (EuclideanSpace.single i 1)) x +
          fderiv ℝ η x (EuclideanSpace.single i 1) • fderiv ℝ w x)) x :=
    ((hη_d x).hasFDerivAt.mul hd_wi.hasFDerivAt).add ((hw_d x).hasFDerivAt.mul hd_ηi.hasFDerivAt)
  rw [hfd2.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [← hessianMatrix_apply w x i j, ← hessianMatrix_apply η x i j,
    fderiv_apply_single_eq_gradient, fderiv_apply_single_eq_gradient,
    fderiv_apply_single_eq_gradient, fderiv_apply_single_eq_gradient]
  ring

/-- **Global integration by parts on $\mathbb{R}^d$**: if $f = f_0 - \mathrm{div}\,F$ is an
admissible balanced first-order load and $\mathrm{div}^2 \sigma = f$ in
$\mathcal{D}'(\mathbb{R}^d)$, then $\langle \nabla^2 u, \sigma \rangle = \langle u, f \rangle$
for every $u \in C^2(\mathbb{R}^d)$ with Lipschitz gradient. -/
theorem integration_by_parts_Rd {d : ℕ} {f : FirstOrderLoad d}
    (hadm : f.IsAdmissible) (hbal : f.IsBalanced)
    {σ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ)} (hdiv : HasDiv2 σ f)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_c2 : ContDiff ℝ 2 u)
    {L : ℝ≥0} (hu_lip : LipschitzWith L (gradient u)) :
    pairMatrix (hessianMatrix u) σ = f.eval u := by
  let E := EuclideanSpace ℝ (Fin d)
  have hu_diff : Differentiable ℝ u := hu_c2.differentiable (by norm_num)
  let w : E → ℝ := fun x ↦ u x + (⟪-gradient u 0, x⟫ + -u 0)
  have hw_c2 : ContDiff ℝ 2 w :=
    hu_c2.add (((toDual ℝ E (-gradient u 0)).contDiff).add contDiff_const)
  have hw_diff : Differentiable ℝ w := hw_c2.differentiable (by norm_num)
  have hw_zero : w 0 = 0 := by simp [w]
  have hgrad_w : ∀ x, gradient w x = gradient u x - gradient u 0 := fun x ↦ by
    refine (HasGradientAt.gradient ?_).trans (sub_eq_add_neg _ _).symm
    rw [hasGradientAt_iff_hasFDerivAt, map_add, toDual_gradient]
    have ha : HasFDerivAt (fun y ↦ ⟪-gradient u 0, y⟫ + -u 0) (toDual ℝ E (-gradient u 0)) x := by
      simpa using ((toDual ℝ E (-gradient u 0)).hasFDerivAt (x := x)).add_const (-u 0)
    exact (hu_diff x).hasFDerivAt.add ha
  have hgrad_w_zero : gradient w 0 = 0 := by rw [hgrad_w, sub_self]
  have hw_lip : LipschitzWith L (gradient w) := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [hgrad_w, hgrad_w, dist_sub_right]; exact hu_lip.dist_le_mul x y
  have hgrad_w_norm : ∀ x, ‖gradient w x‖ ≤ (L : ℝ) * ‖x‖ := fun x ↦ by
    simpa [hgrad_w_zero, dist_eq_norm] using hw_lip.dist_le_mul x 0
  have hw_norm : ∀ x, |w x| ≤ (L : ℝ) * ‖x‖ ^ 2 := fun x ↦ by
    have hmvt : ‖w x - w 0‖ ≤ ((L : ℝ) * ‖x‖) * ‖x - 0‖ := by
      refine Convex.norm_image_sub_le_of_norm_fderiv_le (fun y _ ↦ hw_diff y) (fun y hy ↦ ?_)
        (convex_segment 0 x) (left_mem_segment ℝ 0 x) (right_mem_segment ℝ 0 x)
      obtain ⟨a, b, _, hb, hab, rfl⟩ := hy
      have hy_le : ‖a • (0 : E) + b • x‖ ≤ ‖x‖ := by
        rw [smul_zero, zero_add, norm_smul, Real.norm_of_nonneg hb]
        exact mul_le_of_le_one_left (norm_nonneg x) (by linarith)
      have hfn : ‖fderiv ℝ w (a • (0 : E) + b • x)‖ = ‖gradient w (a • (0 : E) + b • x)‖ := by
        rw [← toDual_gradient, LinearIsometryEquiv.norm_map]
      exact hfn.trans_le ((hgrad_w_norm _).trans
        (mul_le_mul_of_nonneg_left hy_le (NNReal.coe_nonneg L)))
    simpa [hw_zero, Real.norm_eq_abs, sq, mul_assoc] using hmvt
  have hgrad_u_xp : MemXp 1 (gradient u) :=
    ⟨hu_lip.continuous, max (L : ℝ) ‖gradient u 0‖, fun x ↦ by
      have h1 := norm_le_insert' (gradient u x) (gradient u 0)
      have h2 : ‖gradient u x - gradient u 0‖ ≤ (L : ℝ) * ‖x‖ := by
        simpa [dist_eq_norm] using hu_lip.dist_le_mul x 0
      rw [Real.rpow_one]
      nlinarith [le_max_left (L : ℝ) ‖gradient u 0‖, le_max_right (L : ℝ) ‖gradient u 0‖,
        norm_nonneg x]⟩
  have hu_xp : MemXp 2 u := ⟨hu_c2.continuous, (L : ℝ) + ‖gradient u 0‖ + |u 0|, fun x ↦ by
      have hux : u x = w x + ⟪gradient u 0, x⟫ + u 0 := by simp [w]; ring
      have h1 : |u x| ≤ |w x| + ‖gradient u 0‖ * ‖x‖ + |u 0| := by
        rw [hux]; exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
          (add_le_add le_rfl (abs_real_inner_le_norm _ _))) le_rfl)
      rw [Real.norm_eq_abs, Real.rpow_two]
      nlinarith [hw_norm x, sq_nonneg (‖x‖ - 1), norm_nonneg (gradient u 0), abs_nonneg (u 0),
        sq_nonneg ‖x‖, NNReal.coe_nonneg L]⟩
  rw [← funext fun x ↦ hessianMatrix_add_affine hu_diff (-gradient u 0) (-u 0) x,
    ← FirstOrderLoad.eval_add_affine hadm hbal hu_diff hu_xp hgrad_u_xp (-gradient u 0) (-u 0)]
  have hhess_w_le : ∀ x (i j : Fin d), |hessianMatrix w x i j| ≤ L := fun x i j ↦ by
    have hx : DifferentiableAt ℝ (gradient w) x := by
      have hg : gradient w = (toDual ℝ E).symm ∘ fderiv ℝ w :=
        funext fun _ ↦ (toDual ℝ E).symm_apply_eq.mpr toDual_gradient.symm
      rw [hg]; exact (toDual ℝ E).symm.differentiable.differentiableAt.comp x
        ((hw_c2.fderiv_right (by norm_num)).differentiable one_ne_zero x)
    have hop := norm_fderiv_le_of_lipschitz ℝ hw_lip (x₀ := x)
    rw [← toEuclideanCLM_hessianMatrix_eq_fderiv_gradient hx] at hop
    let ej : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j 1
    have hentry : hessianMatrix w x i j =
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (hessianMatrix w x) ej) i := by
      simp [ej, Matrix.mulVec, dotProduct]
    rw [hentry, ← Real.norm_eq_abs]
    calc ‖(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (hessianMatrix w x) ej) i‖
        ≤ ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (hessianMatrix w x) ej‖ :=
          PiLp.norm_apply_le _ i
      _ ≤ ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (hessianMatrix w x)‖ * ‖ej‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (L : ℝ) * 1 := by
          rw [EuclideanSpace.orthonormal_single.1 j]
          exact mul_le_mul_of_nonneg_right hop zero_le_one
      _ = L := mul_one _
  let χ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  have hχ_d1 : ContDiff ℝ 1 (fderiv ℝ χ) := (χ.contDiff (n := 2)).fderiv_right (by norm_num)
  obtain ⟨M₁, hM₁_nn, hM₁⟩ := exists_nonneg_bound (χ.hasCompactSupport.fderiv ℝ) hχ_d1.continuous
  obtain ⟨M₂, hM₂_nn, hM₂⟩ := exists_nonneg_bound ((χ.hasCompactSupport.fderiv ℝ).fderiv ℝ)
    (hχ_d1.continuous_fderiv one_ne_zero)
  let R : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  have hR_pos : ∀ k, 0 < R k := fun k ↦ by dsimp [R]; positivity
  let S : ℕ → (E →L[ℝ] E) := fun k ↦ (R k)⁻¹ • ContinuousLinearMap.id ℝ E
  let η : ℕ → E → ℝ := fun k x ↦ χ (S k x)
  have hη_c2 : ∀ k, ContDiff ℝ 2 (η k) := fun k ↦ (χ.contDiff (n := 2)).comp (S k).contDiff
  have hη_out_eq : ∀ k y, 2 * R k < ‖y‖ → η k y = 0 := fun k y hy ↦ by
    dsimp [η]
    refine Function.notMem_support.mp ?_
    rw [χ.support_eq, mem_ball_zero_iff]
    simp only [S, χ, smul_apply, ContinuousLinearMap.id_apply]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hR_pos k).le)]; push Not
    exact (le_inv_mul_iff₀ (hR_pos k)).mpr (by linarith)
  have hη_cs : ∀ k, HasCompactSupport (η k) := fun k ↦
    HasCompactSupport.intro (isCompact_closedBall (0 : E) (2 * R k)) fun x hx ↦
      hη_out_eq k x (by simpa [mem_closedBall_zero_iff] using hx)
  have hη_zero_out : ∀ k x, 2 * R k < ‖x‖ →
      gradient (η k) x = 0 ∧ hessianMatrix (η k) x = 0 := fun k x hx ↦ by
    have hev : η k =ᶠ[𝓝 x] 0 :=
      Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hx)
        (hη_out_eq k)
    have hfd0 : fderiv ℝ (η k) =ᶠ[𝓝 x] 0 := hev.fderiv.trans (by simp)
    refine ⟨by simp [gradient, hfd0.eq_of_nhds], ?_⟩
    ext i j
    have hfd_i : (fun y ↦ fderiv ℝ (η k) y (EuclideanSpace.single i 1)) =ᶠ[𝓝 x] 0 :=
      hfd0.mono fun y hy ↦ by simp [hy]
    rw [hessianMatrix_apply, hfd_i.fderiv.eq_of_nhds]; simp
  have hgrad_η_le : ∀ k x, ‖gradient (η k) x‖ ≤ M₁ * (R k)⁻¹ := fun k x ↦ by
    have hfd : HasFDerivAt (η k) ((fderiv ℝ χ (S k x)).comp (S k)) x :=
      (((χ.contDiff (n := 1)).differentiable one_ne_zero) (S k x)).hasFDerivAt.comp x
        (S k).hasFDerivAt
    have hgn : ‖gradient (η k) x‖ = ‖fderiv ℝ (η k) x‖ := by
      rw [← toDual_gradient, LinearIsometryEquiv.norm_map]
    rw [hgn, hfd.fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hM₁ _) ?_ (norm_nonneg _)
      hM₁_nn)
    dsimp [S]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hR_pos k).le)]
    exact mul_le_of_le_one_right (inv_nonneg.mpr (hR_pos k).le) ContinuousLinearMap.norm_id_le
  have hhess_η_le : ∀ k x (i j : Fin d), |hessianMatrix (η k) x i j| ≤ M₂ * (R k)⁻¹ ^ 2 :=
    fun k x i j ↦ by
      let ei : E := EuclideanSpace.single i 1; let ej : E := EuclideanSpace.single j 1
      have hfd1 : ∀ y, fderiv ℝ (η k) y ei = (R k)⁻¹ * fderiv ℝ χ (S k y) ei := fun y ↦ by
        have hfd : HasFDerivAt (η k) ((fderiv ℝ χ (S k y)).comp (S k)) y :=
          (((χ.contDiff (n := 1)).differentiable one_ne_zero) (S k y)).hasFDerivAt.comp y
            (S k).hasFDerivAt
        rw [hfd.fderiv]; simp [S]
      rw [hessianMatrix_apply, funext hfd1]
      let evi : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ei
      have hfd2 : HasFDerivAt (fun y ↦ (R k)⁻¹ * fderiv ℝ χ (S k y) ei)
          ((R k)⁻¹ • (evi.comp ((fderiv ℝ (fderiv ℝ χ) (S k x)).comp (S k)))) x :=
        (evi.hasFDerivAt.comp x (((hχ_d1.differentiable one_ne_zero) (S k x)).hasFDerivAt.comp x
          (S k).hasFDerivAt)).const_mul (R k)⁻¹
      rw [hfd2.fderiv]
      simp only [smul_apply, ContinuousLinearMap.comp_apply, evi, S, smul_eq_mul, map_smul]
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (hR_pos k))]
      have h1 := (abs_apply_single_le_opNorm₂ (fderiv ℝ (fderiv ℝ χ) ((R k)⁻¹ • x)) i j).trans
        (hM₂ _)
      calc (R k)⁻¹ * ((R k)⁻¹ * |fderiv ℝ (fderiv ℝ χ) ((R k)⁻¹ • x) ej ei|)
          = |fderiv ℝ (fderiv ℝ χ) ((R k)⁻¹ • x) ej ei| * (R k)⁻¹ ^ 2 := by ring
        _ ≤ M₂ * (R k)⁻¹ ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  let wk : ℕ → E → ℝ := fun k x ↦ η k x * w x
  have hwk_c2 : ∀ k, ContDiff ℝ 2 (wk k) := fun k ↦ (hη_c2 k).mul hw_c2
  have hwk_ibp : ∀ k, pairMatrix (hessianMatrix (wk k)) σ = f.eval (wk k) := fun k ↦
    hasDiv2_apply_of_contDiff_two hdiv (hwk_c2 k) (hη_cs k).mul_right
  have hwk_ev : ∀ x, ∀ᶠ k in atTop, wk k =ᶠ[𝓝 x] w := fun x ↦ by
    filter_upwards [Filter.eventually_gt_atTop ⌈‖x‖⌉₊] with k hk
    have hxR : ‖x‖ < R k :=
      (Nat.le_ceil ‖x‖).trans_lt (by dsimp [R]; exact_mod_cast Nat.lt_succ_of_lt hk)
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hxR] with y hy
    have h1 : η k y = 1 := χ.one_of_mem_closedBall <| by
      rw [mem_closedBall_zero_iff]
      simp only [S, χ, smul_apply, ContinuousLinearMap.id_apply]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hR_pos k).le)]
      exact (inv_mul_le_iff₀ (hR_pos k)).mpr (by linarith)
    simp [wk, h1]
  have hgrad_wk_eq : ∀ k x,
      gradient (wk k) x = η k x • gradient w x + w x • gradient (η k) x := fun k x ↦
    HasGradientAt.gradient <| by
      rw [hasGradientAt_iff_hasFDerivAt]
      have h1 : HasFDerivAt (η k) (toDual ℝ E (gradient (η k) x)) x := by
        rw [toDual_gradient]; exact ((hη_c2 k).differentiable (by norm_num) x).hasFDerivAt
      have h2 : HasFDerivAt w (toDual ℝ E (gradient w x)) x := by
        rw [toDual_gradient]; exact (hw_diff x).hasFDerivAt
      convert h1.mul h2 using 1; ext v
      simp only [map_add, map_smul, add_apply, smul_apply, toDual_apply_apply, smul_eq_mul]
  let C₁ : ℝ := (L : ℝ) + 2 * (L : ℝ) * M₁
  have hgrad_wk_bd : ∀ k x, ‖gradient (wk k) x‖ ≤ C₁ * (1 + ‖x‖ ^ (1 : ℝ)) := fun k x ↦ by
    rw [hgrad_wk_eq, Real.rpow_one]
    have h1 : ‖η k x • gradient w x‖ ≤ (L : ℝ) * ‖x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (χ.nonneg : 0 ≤ η k x)]
      exact (mul_le_mul χ.le_one (hgrad_w_norm x) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have h2 : ‖w x • gradient (η k) x‖ ≤ 2 * (L : ℝ) * M₁ * ‖x‖ := by
      by_cases hout : 2 * R k < ‖x‖
      · rw [(hη_zero_out k x hout).1, smul_zero, norm_zero]; positivity
      · push Not at hout; rw [norm_smul, Real.norm_eq_abs]
        have hw2 : |w x| ≤ (L : ℝ) * ‖x‖ * (2 * R k) := (hw_norm x).trans <| by
          rw [sq, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hout (norm_nonneg x)) (NNReal.coe_nonneg L)
        calc |w x| * ‖gradient (η k) x‖ ≤ ((L : ℝ) * ‖x‖ * (2 * R k)) * (M₁ * (R k)⁻¹) :=
              mul_le_mul hw2 (hgrad_η_le k x) (norm_nonneg _) (by positivity)
          _ = 2 * (L : ℝ) * M₁ * ‖x‖ := by field_simp [(hR_pos k).ne']
    exact (norm_add_le _ _).trans (by
      dsimp [C₁]
      linarith [h1, h2, NNReal.coe_nonneg L, mul_nonneg (NNReal.coe_nonneg L) hM₁_nn])
  let C₂ : ℝ := (L : ℝ) + 4 * (L : ℝ) * M₁ + 4 * (L : ℝ) * M₂
  have hhess_wk_bd : ∀ k x (i j : Fin d),
      |hessianMatrix (wk k) x i j| ≤ C₂ * (1 + ‖x‖ ^ (0 : ℝ)) := fun k x i j ↦ by
    change |hessianMatrix (fun y ↦ η k y * w y) x i j| ≤ _
    rw [hessianMatrix_mul_of_contDiff_two (hη_c2 k) hw_c2 x i j, Real.rpow_zero]
    have h1 : |η k x * hessianMatrix w x i j| ≤ L := by
      rw [abs_mul, abs_of_nonneg (χ.nonneg : 0 ≤ η k x)]
      exact (mul_le_mul χ.le_one (hhess_w_le x i j) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    by_cases hout : 2 * R k < ‖x‖
    · obtain ⟨hg0, hh0⟩ := hη_zero_out k x hout
      simp only [hg0, hh0, PiLp.zero_apply, Matrix.zero_apply, zero_mul, mul_zero, add_zero]
      dsimp [C₂]; linarith [h1, NNReal.coe_nonneg L, mul_nonneg (NNReal.coe_nonneg L) hM₁_nn,
        mul_nonneg (NNReal.coe_nonneg L) hM₂_nn]
    · push Not at hout
      have hg_cross : ∀ m n : Fin d, |gradient (η k) x m * gradient w x n| ≤ 2 * (L : ℝ) * M₁ :=
        fun m n ↦ by
          rw [abs_mul]
          calc |gradient (η k) x m| * |gradient w x n| ≤ (M₁ * (R k)⁻¹) * ((L : ℝ) * (2 * R k)) :=
                mul_le_mul ((PiLp.norm_apply_le _ m).trans (hgrad_η_le k x))
                  (((PiLp.norm_apply_le _ n).trans (hgrad_w_norm x)).trans
                    (mul_le_mul_of_nonneg_left hout (NNReal.coe_nonneg L)))
                  (abs_nonneg _) (mul_nonneg hM₁_nn (inv_nonneg.mpr (hR_pos k).le))
            _ = 2 * (L : ℝ) * M₁ := by field_simp [(hR_pos k).ne']
      have hh_term : |w x * hessianMatrix (η k) x i j| ≤ 4 * (L : ℝ) * M₂ := by
        rw [abs_mul]
        have hw4 : |w x| ≤ 4 * (L : ℝ) * (R k) ^ 2 := (hw_norm x).trans <| by
          have hsq : ‖x‖ ^ 2 ≤ (2 * R k) ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hout 2
          nlinarith [NNReal.coe_nonneg L]
        calc |w x| * |hessianMatrix (η k) x i j| ≤ (4 * (L : ℝ) * (R k) ^ 2) * (M₂ * (R k)⁻¹ ^ 2) :=
              mul_le_mul hw4 (hhess_η_le k x i j) (abs_nonneg _) (by positivity)
          _ = 4 * (L : ℝ) * M₂ := by field_simp [(hR_pos k).ne']
      have h4 : ∀ a b c r : ℝ, |a + b + c + r| ≤ |a| + |b| + |c| + |r| := fun a b c r ↦
        (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
          (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
      have hgc2 : |gradient w x i * gradient (η k) x j| ≤ 2 * (L : ℝ) * M₁ :=
        mul_comm (gradient w x i) _ ▸ hg_cross j i
      dsimp [C₂]; linarith [h4 (η k x * hessianMatrix w x i j) (gradient (η k) x i * gradient w x j)
        (gradient w x i * gradient (η k) x j) (w x * hessianMatrix (η k) x i j), h1, hg_cross i j,
        hgc2, hh_term, NNReal.coe_nonneg L, mul_nonneg (NNReal.coe_nonneg L) hM₁_nn,
        mul_nonneg (NNReal.coe_nonneg L) hM₂_nn]
  have ht_f0 : Tendsto (fun k ↦ pairSigned (wk k) f.f₀) atTop (𝓝 (pairSigned w f.f₀)) :=
    tendsto_pairSigned_of_bdd (fun k ↦ (hwk_c2 k).continuous) hw_c2.continuous (NNReal.coe_nonneg L)
      (fun k x ↦ by
        dsimp [wk]; rw [abs_mul, abs_of_nonneg (χ.nonneg : 0 ≤ η k x), Real.rpow_two]
        calc η k x * |w x| ≤ 1 * ((L : ℝ) * ‖x‖ ^ 2) :=
              mul_le_mul χ.le_one (hw_norm x) (abs_nonneg _) zero_le_one
          _ ≤ (L : ℝ) * (1 + ‖x‖ ^ 2) := by nlinarith [NNReal.coe_nonneg L])
      (fun x ↦ tendsto_const_nhds.congr' ((hwk_ev x).mono fun _ hk ↦ hk.eq_of_nhds.symm))
      hadm.1
  have ht_F : Tendsto (fun k ↦ pairVector (gradient (wk k)) f.F) atTop
      (𝓝 (pairVector (gradient w) f.F)) := by
    simp_rw [pairVector_def]; refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
    refine tendsto_pairSigned_of_bdd (fun k ↦ continuous_apply_of_continuous
        (continuous_gradient_of_contDiff ((hwk_c2 k).of_le one_le_two)) i)
      (continuous_apply_of_continuous hw_lip.continuous i) (by dsimp [C₁]; positivity)
      (fun k x ↦ (PiLp.norm_apply_le (gradient (wk k) x) i).trans (hgrad_wk_bd k x))
      (fun x ↦ tendsto_const_nhds.congr' ((hwk_ev x).mono fun k hk ↦ by
        have hg : gradient (wk k) x = gradient w x := by
          apply (toDual ℝ E).injective
          rw [toDual_gradient, toDual_gradient, hk.fderiv.eq_of_nhds]
        dsimp only; rw [hg]))
      (hadm.2 i)
  have ht_σ : Tendsto (fun k ↦ pairMatrix (hessianMatrix (wk k)) σ) atTop
      (𝓝 (pairMatrix (hessianMatrix w) σ)) := by
    simp_rw [pairMatrix_def]
    refine tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_finsetSum Finset.univ fun j _ ↦ ?_
    refine tendsto_pairSigned_of_bdd (fun k ↦ continuous_hessianMatrix_apply (hwk_c2 k) i j)
      (continuous_hessianMatrix_apply hw_c2 i j) (by dsimp [C₂]; positivity)
      (fun k x ↦ hhess_wk_bd k x i j)
      (fun x ↦ tendsto_const_nhds.congr' ((hwk_ev x).mono fun k hk ↦ by
        have hi : (fun y ↦ fderiv ℝ (wk k) y (EuclideanSpace.single i 1)) =ᶠ[𝓝 x]
            fun y ↦ fderiv ℝ w y (EuclideanSpace.single i 1) :=
          hk.fderiv.mono fun _ hy ↦ by dsimp only; rw [hy]
        dsimp only; rw [hessianMatrix_apply, hessianMatrix_apply, hi.fderiv.eq_of_nhds]))
      (memSignedMeasureP_zero_exp _)
  exact tendsto_nhds_unique ht_σ ((ht_f0.add ht_F).congr fun k ↦ (hwk_ibp k).symm)

end WeightedSpacesAndLoads

end Papers.arxiv_2412_00516
