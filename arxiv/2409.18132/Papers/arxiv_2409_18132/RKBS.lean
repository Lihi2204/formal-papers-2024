module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seungcheol Shin, Myungjoo Kang,
   "Decomposition of one-layer neural networks via the infinite sum of reproducing kernel Banach
   spaces", arXiv:2409.18132, https://arxiv.org/abs/2409.18132. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.Lp.Dual
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Reproducing Kernel Banach Spaces, Feature-Space Characterization, and Infinite `ℓ^p`-Sums

This module formalizes under standard Lean axioms the foundational reproducing kernel Banach space
(RKBS) theory, the Combettes–Salzo / Bartolucci–De Vito–Rosasco–Vigogna feature-space
characterization theorem, and the infinite `ℓ^p`-sum construction of RKBSs from `arXiv:2409.18132`
(§3.1, §3.2, and §3.5):

1. **Evaluation functionals, `RKBS` carrier, product topology, and Closed Graph norm equivalence**:
   evaluation functionals `evalLinear`, initial-topology transitivity
   `induced_evalLinear_eq_instTopologicalSpace`, the diamond-free `RKBS` and `RKBS.Elem` Banach
   carrier, continuous evaluations `RKBS.evalCLM`, product-subspace continuity
   `RKBS.continuous_toProductSubspace`, Closed Graph norm equivalence `RKBS.equivOfSubmoduleEq` and
   `RKBS.exists_pos_norm_equiv_of_toSubmodule_eq`, identity isometric equivalence `RKBS.Identical`
   (`RKBS.identical_iff_eq`, `RKBS.isoOfEq`), and Banach transport (`RKBS.ofSubmoduleEquiv`,
   `RKBS.ofSubmoduleEquivIso`, `RKBS.ofLinearIsometry`).
2. **RKBS triples and the Characterization Theorem**: `RKBSTriple`, `RKBSTriple.ofFeatureMap`,
   closedness of `LinearMap.ker T.rkbsMap` (`RKBSTriple.ker_rkbsMap_eq_iInter`,
   `RKBSTriple.isClosed_ker_rkbsMap`), quotient Banach transport `RKBSTriple.toRKBS`, quotient
   isometry `RKBSTriple.quotientEquiv`, contractive surjection `RKBSTriple.applyCLM`, exact
   fiber-infimum norm formulas (`RKBSTriple.norm_eq_sInf`, `RKBSTriple.norm_rpow_eq_sInf`),
   evaluation bounds (`RKBSTriple.abs_apply_le`, `RKBSTriple.norm_evalCLM_le`,
   `RKBSTriple.norm_evalCLM_eq`), canonical self-triple `RKBS.canonicalTriple`, and the full
   subspace and `RKBS X` characterization theorems.
3. **Infinite `ℓ^p`-sums of RKBSs and feature-map summability**: `sumFeatureMap`, `sumRKBSTriple`,
   `sumRKBS`, `sumRKBSOne`, product-topology net convergence (`hasSum_pi_iff_forall_hasSum`,
   `summable_eval_of_mem_lp`, `hasSum_coeFn_of_mem_lp`), subspace and norm characterizations,
   feature-map `Memℓp` sufficiency (`memℓp_evalCLM_of_memℓp_featureMap`, `sumRKBSOfTriples`), and
   an infinite-dimensional `ℓ^2(ℕ)` tent-wavelet RKBS sum on `ℝ` (`tentSumRKBS`).

## Main declarations

- `Papers.arxiv_2409_18132.evalLinear`,
  `Papers.arxiv_2409_18132.induced_evalLinear_eq_instTopologicalSpace`
- `Papers.arxiv_2409_18132.RKBS`, `Papers.arxiv_2409_18132.RKBS.Elem`,
  `Papers.arxiv_2409_18132.RKBS.ext_iff`, `Papers.arxiv_2409_18132.RKBS.evalCLM`,
  `Papers.arxiv_2409_18132.RKBS.toProductSubspace`,
  `Papers.arxiv_2409_18132.RKBS.continuous_toProductSubspace`,
  `Papers.arxiv_2409_18132.RKBS.equivOfSubmoduleEq`,
  `Papers.arxiv_2409_18132.RKBS.exists_pos_norm_equiv_of_toSubmodule_eq`,
  `Papers.arxiv_2409_18132.RKBS.Identical`, `Papers.arxiv_2409_18132.RKBS.identical_iff_eq`,
  `Papers.arxiv_2409_18132.RKBS.isoOfEq`, `Papers.arxiv_2409_18132.RKBS.ofSubmoduleEquiv`,
  `Papers.arxiv_2409_18132.RKBS.ofLinearIsometry`
- `Papers.arxiv_2409_18132.RKBSTriple`, `Papers.arxiv_2409_18132.RKBSTriple.ofFeatureMap`,
  `Papers.arxiv_2409_18132.RKBSTriple.ker_rkbsMap_eq_iInter`,
  `Papers.arxiv_2409_18132.RKBSTriple.isClosed_ker_rkbsMap`,
  `Papers.arxiv_2409_18132.RKBSTriple.toRKBS`,
  `Papers.arxiv_2409_18132.RKBSTriple.quotientEquiv`,
  `Papers.arxiv_2409_18132.RKBSTriple.applyCLM`,
  `Papers.arxiv_2409_18132.RKBSTriple.norm_eq_sInf`,
  `Papers.arxiv_2409_18132.RKBSTriple.norm_rpow_eq_sInf`,
  `Papers.arxiv_2409_18132.RKBSTriple.abs_apply_le`,
  `Papers.arxiv_2409_18132.RKBSTriple.norm_evalCLM_le`,
  `Papers.arxiv_2409_18132.RKBS.canonicalTriple`,
  `Papers.arxiv_2409_18132.RKBS.canonicalTriple_toRKBS`,
  `Papers.arxiv_2409_18132.RKBS.exists_rkbs_toSubmodule_eq_iff`,
  `Papers.arxiv_2409_18132.RKBS.exists_rkbs_with_sInf_norm_iff`,
  `Papers.arxiv_2409_18132.RKBS.exists_featureMap_toRKBS_eq`
- `Papers.arxiv_2409_18132.sumFeatureMap`, `Papers.arxiv_2409_18132.sumRKBSTriple`,
  `Papers.arxiv_2409_18132.sumRKBS`, `Papers.arxiv_2409_18132.sumRKBSOne`,
  `Papers.arxiv_2409_18132.hasSum_pi_iff_forall_hasSum`,
  `Papers.arxiv_2409_18132.summable_eval_of_mem_lp`,
  `Papers.arxiv_2409_18132.hasSum_coeFn_of_mem_lp`,
  `Papers.arxiv_2409_18132.mem_sumRKBS_toSubmodule_iff_hasSum`,
  `Papers.arxiv_2409_18132.mem_sumRKBS_toSubmodule_iff_tsum`,
  `Papers.arxiv_2409_18132.norm_sumRKBS_eq_sInf_hasSum`,
  `Papers.arxiv_2409_18132.memℓp_evalCLM_of_memℓp_featureMap`,
  `Papers.arxiv_2409_18132.sumRKBSOfTriples`, `Papers.arxiv_2409_18132.tentSumRKBS`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2409.18132`):
- §2 (line 116): `RKBS.Identical`, `RKBS.identical_iff_eq`, `RKBS.isoOfEq`.
- §3.1, `\label{def. RKBS}` (lines 205–229): `evalLinear`,
  `induced_evalLinear_eq_instTopologicalSpace`, `RKBS`, `RKBS.evalCLM`, `RKBS.toProductSubspace`,
  `RKBS.continuous_toProductSubspace`, `RKBS.equivOfSubmoduleEq`,
  `RKBS.exists_pos_norm_equiv_of_toSubmodule_eq`.
- §3.2,
  `\label{eq. evaluation functional is bounded}` (lines 230–273): `RKBS.ofSubmoduleEquiv`,
  `RKBSTriple`, `RKBSTriple.ofFeatureMap`, `RKBSTriple.ker_rkbsMap_eq_iInter`,
  `RKBSTriple.isClosed_ker_rkbsMap`, `RKBSTriple.toRKBS`, `RKBSTriple.quotientEquiv`,
  `RKBSTriple.applyCLM`, `RKBSTriple.norm_eq_sInf`, `RKBSTriple.norm_rpow_eq_sInf`,
  `RKBSTriple.abs_apply_le`, `RKBSTriple.norm_evalCLM_le`, `RKBS.canonicalTriple`,
  `RKBS.canonicalTriple_toRKBS`, `RKBS.exists_rkbs_toSubmodule_eq_iff`,
  `RKBS.exists_rkbs_with_sInf_norm_iff`, `RKBS.exists_featureMap_toRKBS_eq`.
- §3.5,
  `\label{remark. inf sum condition relate feature map}` (lines 355–388): `sumFeatureMap`,
  `sumRKBSTriple`, `sumRKBS`, `sumRKBSOne`, `hasSum_pi_iff_forall_hasSum`,
  `summable_eval_of_mem_lp`, `hasSum_coeFn_of_mem_lp`, `mem_sumRKBS_toSubmodule_iff_hasSum`,
  `mem_sumRKBS_toSubmodule_iff_tsum`, `norm_sumRKBS_eq_sInf_hasSum`,
  `memℓp_evalCLM_of_memℓp_featureMap`, `sumRKBSOfTriples`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2409_18132

universe u v w

/-! ### 1. Evaluation Functionals, `RKBS` Carrier, and Closed Graph Norm Equivalence -/

section EvalLinear

variable {X : Type u}

/-- Pointwise evaluation functional $ev_x : V \to \mathbb{R}$ on a linear subspace
$V \le \mathbb{R}^X$, sending $f \in V$ to $f(x)$. -/
def evalLinear (V : Submodule ℝ (X → ℝ)) (x : X) : V →ₗ[ℝ] ℝ :=
  (LinearMap.proj x).comp V.subtype

theorem evalLinear_def (V : Submodule ℝ (X → ℝ)) (x : X) :
    evalLinear V x = (LinearMap.proj x).comp V.subtype := by rfl

@[simp, grind =]
theorem evalLinear_apply (V : Submodule ℝ (X → ℝ)) (x : X) (f : V) :
    evalLinear V x f = (f : X → ℝ) x := by rfl

/-- By transitivity of initial topologies, the subspace topology on $V \le \mathbb{R}^X$ inherited
from the product topology on $\mathbb{R}^X$ coincides with the initial topology induced by the
family of evaluation functionals $\{ev_x\}_{x \in X}$. -/
theorem induced_evalLinear_eq_instTopologicalSpace (V : Submodule ℝ (X → ℝ)) :
    (⨅ x : X, TopologicalSpace.induced (evalLinear V x) inferInstance) =
      (inferInstance : TopologicalSpace V) := by
  change (⨅ x : X, TopologicalSpace.induced ((fun f : X → ℝ ↦ f x) ∘ Subtype.val) inferInstance) =
    TopologicalSpace.induced Subtype.val Pi.topologicalSpace
  simp only [Pi.topologicalSpace, induced_iInf, induced_compose]

end EvalLinear

/-- A **reproducing kernel Banach space (RKBS)** on a set `X` is a linear subspace `toSubmodule` of
`X → ℝ` equipped with a norm `normOf` under which `toSubmodule` is complete and every pointwise
evaluation functional `f ↦ f x` (`x : X`) is bounded. -/
structure RKBS (X : Type u) where
  /-- Underlying linear subspace of real-valued functions `X → ℝ`. -/
  toSubmodule : Submodule ℝ (X → ℝ)
  /-- Norm functional on `toSubmodule`. -/
  normOf : toSubmodule → ℝ
  /-- Nonnegativity of the RKBS norm. -/
  normOf_nonneg : ∀ f : toSubmodule, 0 ≤ normOf f
  /-- Definiteness of the RKBS norm. -/
  normOf_eq_zero_iff : ∀ f : toSubmodule, normOf f = 0 ↔ f = 0
  /-- Absolute homogeneity of the RKBS norm under real scalar multiplication. -/
  normOf_smul : ∀ (c : ℝ) (f : toSubmodule), normOf (c • f) = |c| * normOf f
  /-- Triangle inequality for the RKBS norm. -/
  normOf_add_le : ∀ f g : toSubmodule, normOf (f + g) ≤ normOf f + normOf g
  /-- Sequential Cauchy completeness of `toSubmodule` under `normOf`. -/
  complete : ∀ u : ℕ → toSubmodule,
    (∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, normOf (u m - u n) < ε) →
      ∃ f : toSubmodule, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, normOf (u n - f) < ε
  /-- Pointwise evaluation boundedness: for each `x : X`, `|f x| ≤ C * normOf f`. -/
  eval_bounded : ∀ x : X, ∃ C ≥ 0, ∀ f : toSubmodule, |(f : X → ℝ) x| ≤ C * normOf f

namespace RKBS

section Carrier

variable {X : Type u}

/-- Dedicated element type of `B : RKBS X`, carrying the underlying function `X → ℝ` and its
membership proof in `B.toSubmodule` without inheriting the subspace product topology of
`↥B.toSubmodule`. -/
structure Elem (B : RKBS X) where
  /-- Underlying real-valued function on `X`. -/
  toFun : X → ℝ
  /-- Membership of `toFun` in `B.toSubmodule`. -/
  mem_toSubmodule : toFun ∈ B.toSubmodule

/-- Coercion of `B : RKBS X` to its dedicated Banach-space carrier `B.Elem`. -/
instance instCoeSort : CoeSort (RKBS X) (Type u) := ⟨Elem⟩

/-- Elements of `B : RKBS X` coerce to functions `X → ℝ`. -/
instance instFunLike (B : RKBS X) : FunLike B X ℝ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp] theorem toFun_eq_coe (B : RKBS X) (f : B) : f.toFun = (f : X → ℝ) := by rfl

@[simp, grind =]
theorem coe_mk (B : RKBS X) (f : X → ℝ) (hf : f ∈ B.toSubmodule) :
    ((⟨f, hf⟩ : B) : X → ℝ) = f := by rfl

@[simp, grind =]
theorem mk_apply (B : RKBS X) (f : X → ℝ) (hf : f ∈ B.toSubmodule) (x : X) :
    (⟨f, hf⟩ : B) x = f x := by rfl

/-- Every element `f : B` belongs as a function `X → ℝ` to `B.toSubmodule`. -/
@[simp]
theorem mem_toSubmodule (B : RKBS X) (f : B) : (f : X → ℝ) ∈ B.toSubmodule := f.mem_toSubmodule

theorem coe_injective (B : RKBS X) : Function.Injective ((↑) : B → (X → ℝ)) :=
  DFunLike.coe_injective

theorem coe_inj {B : RKBS X} {f g : B} : (f : X → ℝ) = (g : X → ℝ) ↔ f = g := DFunLike.coe_fn_eq

@[ext]
theorem coe_ext {B : RKBS X} {f g : B} (h : ∀ x : X, f x = g x) : f = g := DFunLike.ext f g h

private theorem normOf_zero (B : RKBS X) : B.normOf 0 = 0 := (B.normOf_eq_zero_iff 0).2 rfl

private theorem normOf_neg (B : RKBS X) (f : B.toSubmodule) : B.normOf (-f) = B.normOf f := by
  have h : (-f : B.toSubmodule) = (-1 : ℝ) • f := by simp
  rw [h, B.normOf_smul, abs_neg, abs_one, one_mul]

/-- Normed additive commutative group structure on `B : RKBS X` induced by `B.normOf`. -/
instance instNormedAddCommGroup (B : RKBS X) : NormedAddCommGroup B where
  zero := ⟨0, B.toSubmodule.zero_mem⟩
  add f g := ⟨⇑f + ⇑g, B.toSubmodule.add_mem f.mem_toSubmodule g.mem_toSubmodule⟩
  neg f := ⟨-⇑f, B.toSubmodule.neg_mem f.mem_toSubmodule⟩
  sub f g := ⟨⇑f - ⇑g, B.toSubmodule.sub_mem f.mem_toSubmodule g.mem_toSubmodule⟩
  nsmul n f := ⟨n • ⇑f, nsmul_mem f.mem_toSubmodule n⟩
  zsmul z f := ⟨z • ⇑f, zsmul_mem f.mem_toSubmodule z⟩
  add_assoc _ _ _ := by ext x; exact add_assoc _ _ _
  zero_add _ := by ext x; exact zero_add _
  add_zero _ := by ext x; exact add_zero _
  nsmul_zero _ := by ext x; exact zero_nsmul _
  nsmul_succ _ _ := by ext x; exact succ_nsmul _ _
  zsmul_zero' _ := by ext x; exact zero_zsmul _
  zsmul_succ' n f := by
    ext x
    change (Int.ofNat n.succ • (f : X → ℝ)) x = (Int.ofNat n • (f : X → ℝ) + (f : X → ℝ)) x
    rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Nat.cast_succ, add_zsmul, one_zsmul]
  zsmul_neg' n f := by
    ext x
    change (Int.negSucc n • (f : X → ℝ)) x = (-(Int.ofNat n.succ • (f : X → ℝ))) x
    rw [negSucc_zsmul]; rfl
  neg_add_cancel _ := by ext x; exact neg_add_cancel _
  add_comm _ _ := by ext x; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext x; exact sub_eq_add_neg _ _
  norm f := B.normOf ⟨⇑f, f.mem_toSubmodule⟩
  dist f g := B.normOf (-⟨⇑f, f.mem_toSubmodule⟩ + ⟨⇑g, g.mem_toSubmodule⟩)
  dist_self f := by
    change B.normOf (-⟨⇑f, f.mem_toSubmodule⟩ + ⟨⇑f, f.mem_toSubmodule⟩) = 0
    rw [neg_add_cancel, normOf_zero]
  dist_comm f g := by
    change B.normOf (-⟨⇑f, f.mem_toSubmodule⟩ + ⟨⇑g, g.mem_toSubmodule⟩) =
      B.normOf (-⟨⇑g, g.mem_toSubmodule⟩ + ⟨⇑f, f.mem_toSubmodule⟩)
    rw [← normOf_neg B (-⟨⇑g, g.mem_toSubmodule⟩ + ⟨⇑f, f.mem_toSubmodule⟩)]
    congr 1; abel
  dist_triangle f g h := by
    change B.normOf (-⟨⇑f, f.mem_toSubmodule⟩ + ⟨⇑h, h.mem_toSubmodule⟩) ≤
      B.normOf (-⟨⇑f, f.mem_toSubmodule⟩ + ⟨⇑g, g.mem_toSubmodule⟩) +
        B.normOf (-⟨⇑g, g.mem_toSubmodule⟩ + ⟨⇑h, h.mem_toSubmodule⟩)
    have hsum : (-⟨⇑f, f.mem_toSubmodule⟩ + ⟨⇑h, h.mem_toSubmodule⟩ : B.toSubmodule) =
        (-⟨⇑f, f.mem_toSubmodule⟩ + ⟨⇑g, g.mem_toSubmodule⟩) +
          (-⟨⇑g, g.mem_toSubmodule⟩ + ⟨⇑h, h.mem_toSubmodule⟩) := by abel
    rw [hsum]
    exact B.normOf_add_le _ _
  dist_eq _ _ := by rfl
  eq_of_dist_eq_zero {f g} h := by
    have h0 := (B.normOf_eq_zero_iff (-⟨⇑f, f.mem_toSubmodule⟩ + ⟨⇑g, g.mem_toSubmodule⟩)).1 h
    ext x
    have hx : -f x + g x = 0 := congrFun (congrArg Subtype.val h0) x
    linarith

/-- Real normed vector space structure on `B : RKBS X`. -/
instance instNormedSpace (B : RKBS X) : NormedSpace ℝ B where
  smul c f := ⟨c • ⇑f, B.toSubmodule.smul_mem c f.mem_toSubmodule⟩
  one_smul _ := by ext x; exact one_smul ℝ _
  mul_smul a b _ := by ext x; exact mul_smul a b _
  smul_zero a := by ext x; exact smul_zero a
  smul_add a _ _ := by ext x; exact smul_add a _ _
  add_smul a b _ := by ext x; exact add_smul a b _
  zero_smul _ := by ext x; exact zero_smul ℝ _
  norm_smul_le c f := by
    change B.normOf (c • ⟨⇑f, f.mem_toSubmodule⟩) ≤ ‖c‖ * B.normOf ⟨⇑f, f.mem_toSubmodule⟩
    rw [B.normOf_smul, Real.norm_eq_abs]

@[simp, grind =] theorem coe_zero (B : RKBS X) : ((0 : B) : X → ℝ) = 0 := by rfl
@[simp, grind =] theorem zero_apply (B : RKBS X) (x : X) : (0 : B) x = 0 := by rfl
@[simp, grind =] theorem coe_add (B : RKBS X) (f g : B) : (↑(f + g) : X → ℝ) = ⇑f + ⇑g := by rfl
@[simp, grind =] theorem add_apply (B : RKBS X) (f g : B) (x : X) : (f + g) x = f x + g x := by rfl
@[simp, grind =] theorem coe_neg (B : RKBS X) (f : B) : (↑(-f) : X → ℝ) = -⇑f := by rfl
@[simp, grind =] theorem neg_apply (B : RKBS X) (f : B) (x : X) : (-f) x = -f x := by rfl
@[simp, grind =] theorem coe_sub (B : RKBS X) (f g : B) : (↑(f - g) : X → ℝ) = ⇑f - ⇑g := by rfl
@[simp, grind =] theorem sub_apply (B : RKBS X) (f g : B) (x : X) : (f - g) x = f x - g x := by rfl
@[simp, grind =]
theorem coe_smul (B : RKBS X) (c : ℝ) (f : B) : (↑(c • f) : X → ℝ) = c • ⇑f := by rfl
@[simp, grind =]
theorem smul_apply (B : RKBS X) (c : ℝ) (f : B) (x : X) : (c • f) x = c * f x := by rfl

@[simp]
theorem coe_sum {ι : Type*} (B : RKBS X) (s : Finset ι) (f : ι → B) :
    (↑(∑ i ∈ s, f i) : X → ℝ) = ∑ i ∈ s, (f i : X → ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih => rw [Finset.sum_insert hi, coe_add, ih, Finset.sum_insert hi]

@[simp]
theorem sum_apply {ι : Type*} (B : RKBS X) (s : Finset ι) (f : ι → B) (x : X) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih => rw [Finset.sum_insert hi, add_apply, ih, Finset.sum_insert hi]

theorem norm_def (B : RKBS X) (f : B) : ‖f‖ = B.normOf ⟨⇑f, f.mem_toSubmodule⟩ := by rfl

@[simp, grind =]
theorem norm_mk (B : RKBS X) (f : X → ℝ) (hf : f ∈ B.toSubmodule) :
    ‖(⟨f, hf⟩ : B)‖ = B.normOf ⟨f, hf⟩ := by rfl

/-- Completeness of `B : RKBS X` as a Banach space. -/
instance instCompleteSpace (B : RKBS X) : CompleteSpace B := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  rw [Metric.cauchySeq_iff] at hu
  let u' : ℕ → B.toSubmodule := fun n ↦ ⟨⇑(u n), (u n).mem_toSubmodule⟩
  obtain ⟨f, hf⟩ := B.complete u' fun ε hε ↦ by
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hdist : dist (u m) (u n) = B.normOf (u' m - u' n) := by rw [dist_eq_norm]; rfl
    exact hdist ▸ hN m hm n hn
  refine ⟨⟨f.1, f.2⟩, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hf ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  have hdist : dist (u n) ⟨f.1, f.2⟩ = B.normOf (u' n - f) := by rw [dist_eq_norm]; rfl
  exact hdist ▸ hN n hn

/-- Two RKBS structures on `X` are equal when they have the same underlying functions and assign
equal norms to every shared function (also generating `RKBS.ext_iff`). -/
@[ext]
theorem ext {B₁ B₂ : RKBS X}
    (hsub : ∀ f : X → ℝ, f ∈ B₁.toSubmodule ↔ f ∈ B₂.toSubmodule)
    (hnorm : ∀ (f : X → ℝ) (h₁ : f ∈ B₁.toSubmodule) (h₂ : f ∈ B₂.toSubmodule),
      ‖(⟨f, h₁⟩ : B₁)‖ = ‖(⟨f, h₂⟩ : B₂)‖) : B₁ = B₂ := by
  have hS : B₁.toSubmodule = B₂.toSubmodule := Submodule.ext hsub
  cases B₁ with
  | mk S₁ N₁ hnn₁ hz₁ hsm₁ hadd₁ hcmp₁ hev₁ =>
    cases B₂ with
    | mk S₂ N₂ hnn₂ hz₂ hsm₂ hadd₂ hcmp₂ hev₂ =>
      dsimp at hS hnorm
      subst hS
      have hN : N₁ = N₂ := funext fun ⟨f, hf⟩ ↦ hnorm f hf hf
      subst hN
      rfl

/-- Extensionality of `RKBS X` given equality of `toSubmodule`. -/
theorem ext_of_toSubmodule_eq {B₁ B₂ : RKBS X} (hsub : B₁.toSubmodule = B₂.toSubmodule)
    (hnorm : ∀ (f : X → ℝ) (h₁ : f ∈ B₁.toSubmodule) (h₂ : f ∈ B₂.toSubmodule),
      ‖(⟨f, h₁⟩ : B₁)‖ = ‖(⟨f, h₂⟩ : B₂)‖) : B₁ = B₂ :=
  ext (fun f ↦ by rw [hsub]) hnorm

end Carrier

/-! ### 2. Continuous Pointwise Evaluations, Product-Subspace Topology, and Closed Graph -/

section EvaluationAndClosedGraph

variable {X : Type u}

/-- Continuous evaluation functional $ev_x \in \mathcal{B}^*$ at `x : X` on `B : RKBS X`. -/
def evalCLM (B : RKBS X) (x : X) : StrongDual ℝ B :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (B.eval_bounded x).choose
    (by
      intro f
      change |f x| ≤ (B.eval_bounded x).choose * B.normOf ⟨⇑f, f.mem_toSubmodule⟩
      exact (B.eval_bounded x).choose_spec.2 ⟨⇑f, f.mem_toSubmodule⟩)

@[simp, grind =]
theorem evalCLM_apply (B : RKBS X) (x : X) (f : B) : B.evalCLM x f = f x := by rfl

/-- Pointwise evaluation at any `x : X` is continuous on `B : RKBS X`. -/
theorem continuous_eval (B : RKBS X) (x : X) : Continuous (fun f : B ↦ f x) :=
  (B.evalCLM x).continuous

/-- For every `f : B` and `x : X`, `|f x| ≤ ‖B.evalCLM x‖ * ‖f‖`. -/
theorem abs_apply_le_norm_evalCLM_mul (B : RKBS X) (f : B) (x : X) :
    |f x| ≤ ‖B.evalCLM x‖ * ‖f‖ := by
  simpa only [Real.norm_eq_abs, evalCLM_apply] using (B.evalCLM x).le_opNorm f

/-- Canonical linear bijection from `B : RKBS X` onto `B.toSubmodule`. -/
def toProductSubspaceEquiv (B : RKBS X) : B ≃ₗ[ℝ] B.toSubmodule where
  toFun f := ⟨⇑f, f.mem_toSubmodule⟩
  invFun g := ⟨g.1, g.2⟩
  left_inv _ := by rfl
  right_inv _ := by rfl
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl

/-- Canonical linear map from `B : RKBS X` to `B.toSubmodule` (equipped with the subspace product
topology inherited from `X → ℝ`). -/
def toProductSubspace (B : RKBS X) : B →ₗ[ℝ] B.toSubmodule :=
  B.toProductSubspaceEquiv.toLinearMap

theorem toProductSubspace_def (B : RKBS X) :
    B.toProductSubspace = B.toProductSubspaceEquiv.toLinearMap := by rfl

@[simp, grind =]
theorem coe_toProductSubspace (B : RKBS X) (f : B) :
    (B.toProductSubspace f : X → ℝ) = (f : X → ℝ) := by rfl

@[grind =]
theorem evalLinear_toProductSubspace (B : RKBS X) (x : X) (f : B) :
    evalLinear B.toSubmodule x (B.toProductSubspace f) = B.evalCLM x f := by rfl

/-- The norm topology of `B : RKBS X` makes the identity map into the product-subspace topology
`(B.toSubmodule, {ev_x})` continuous. -/
theorem continuous_toProductSubspace (B : RKBS X) : Continuous B.toProductSubspace :=
  Continuous.subtype_mk (continuous_pi fun x ↦ B.continuous_eval x) fun f ↦ f.mem_toSubmodule

/-- The norm topology on `B : RKBS X` is finer than the initial topology induced from the
product-subspace topology on `B.toSubmodule`. -/
theorem le_induced_toProductSubspace (B : RKBS X) :
    (inferInstance : TopologicalSpace B) ≤
      TopologicalSpace.induced B.toProductSubspace inferInstance :=
  B.continuous_toProductSubspace.le_induced

/-- Linear equivalence `B₁ ≃ₗ[ℝ] B₂` acting as the identity on `X → ℝ` whenever
`B₁.toSubmodule = B₂.toSubmodule`. -/
def linearEquivOfSubmoduleEq (B₁ B₂ : RKBS X) (h : B₁.toSubmodule = B₂.toSubmodule) :
    B₁ ≃ₗ[ℝ] B₂ where
  toFun f := ⟨⇑f, h ▸ f.mem_toSubmodule⟩
  invFun g := ⟨⇑g, h.symm ▸ g.mem_toSubmodule⟩
  left_inv _ := by rfl
  right_inv _ := by rfl
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl

@[simp, grind =]
theorem coe_linearEquivOfSubmoduleEq (B₁ B₂ : RKBS X) (h : B₁.toSubmodule = B₂.toSubmodule)
    (f : B₁) : (B₁.linearEquivOfSubmoduleEq B₂ h f : X → ℝ) = (f : X → ℝ) := by rfl

private theorem continuous_linearEquivOfSubmoduleEq (B₁ B₂ : RKBS X)
    (h : B₁.toSubmodule = B₂.toSubmodule) :
    Continuous (B₁.linearEquivOfSubmoduleEq B₂ h) := by
  refine LinearMap.continuous_of_seq_closed_graph
    (B₁.linearEquivOfSubmoduleEq B₂ h).toLinearMap fun u f₁ f₂ hu₁ hu₂ ↦ ?_
  ext x
  exact tendsto_nhds_unique
    (((B₂.evalCLM x).continuous.tendsto f₂).comp hu₂)
    (((B₁.evalCLM x).continuous.tendsto f₁).comp hu₁)

/-- **Closed Graph norm-equivalence isomorphism on RKBSs**: two RKBS structures `B₁` and `B₂` with
the same underlying function subspace `B₁.toSubmodule = B₂.toSubmodule` are topologically
isomorphic as Banach spaces via the identity map on functions. -/
def equivOfSubmoduleEq (B₁ B₂ : RKBS X) (h : B₁.toSubmodule = B₂.toSubmodule) : B₁ ≃L[ℝ] B₂ where
  toLinearEquiv := B₁.linearEquivOfSubmoduleEq B₂ h
  continuous_toFun := by exact continuous_linearEquivOfSubmoduleEq B₁ B₂ h
  continuous_invFun := by exact continuous_linearEquivOfSubmoduleEq B₂ B₁ h.symm

@[simp, grind =]
theorem coe_equivOfSubmoduleEq (B₁ B₂ : RKBS X) (h : B₁.toSubmodule = B₂.toSubmodule) (f : B₁) :
    (B₁.equivOfSubmoduleEq B₂ h f : X → ℝ) = (f : X → ℝ) := by rfl

@[simp, grind =]
theorem equivOfSubmoduleEq_apply (B₁ B₂ : RKBS X) (h : B₁.toSubmodule = B₂.toSubmodule)
    (f : B₁) (x : X) : B₁.equivOfSubmoduleEq B₂ h f x = f x := by rfl

@[simp]
theorem equivOfSubmoduleEq_symm (B₁ B₂ : RKBS X) (h : B₁.toSubmodule = B₂.toSubmodule) :
    (B₁.equivOfSubmoduleEq B₂ h).symm = B₂.equivOfSubmoduleEq B₁ h.symm := by rfl

/-- **Uniqueness of RKBS norm up to equivalence**: any two RKBS structures `B₁` and `B₂` on the
same linear subspace of `X → ℝ` have equivalent norms with strictly positive two-sided constants. -/
theorem exists_pos_norm_equiv_of_toSubmodule_eq {B₁ B₂ : RKBS X}
    (h : B₁.toSubmodule = B₂.toSubmodule) :
    ∃ c₁ > 0, ∃ c₂ > 0,
      ∀ (f : X → ℝ) (h₁ : f ∈ B₁.toSubmodule) (h₂ : f ∈ B₂.toSubmodule),
        c₁ * ‖(⟨f, h₁⟩ : B₁)‖ ≤ ‖(⟨f, h₂⟩ : B₂)‖ ∧
          ‖(⟨f, h₂⟩ : B₂)‖ ≤ c₂ * ‖(⟨f, h₁⟩ : B₁)‖ := by
  let e : B₁ ≃L[ℝ] B₂ := B₁.equivOfSubmoduleEq B₂ h
  let M₁ : ℝ := max ‖(e.symm : B₂ →L[ℝ] B₁)‖ 1
  let c₂ : ℝ := max ‖(e : B₁ →L[ℝ] B₂)‖ 1
  have hM₁ : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hc₂ : 0 < c₂ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨M₁⁻¹, inv_pos.2 hM₁, c₂, hc₂, fun f h₁ h₂ ↦ ?_⟩
  let f₁ : B₁ := ⟨f, h₁⟩
  let f₂ : B₂ := ⟨f, h₂⟩
  have hef₁ : e f₁ = f₂ := by ext x; rfl
  have hef₂ : e.symm f₂ = f₁ := by ext x; rfl
  refine ⟨(inv_mul_le_iff₀ hM₁).2 ?_, ?_⟩
  · calc ‖f₁‖ = ‖(e.symm : B₂ →L[ℝ] B₁) f₂‖ := by rw [← hef₂]; rfl
      _ ≤ ‖(e.symm : B₂ →L[ℝ] B₁)‖ * ‖f₂‖ := (e.symm : B₂ →L[ℝ] B₁).le_opNorm f₂
      _ ≤ M₁ * ‖f₂‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg f₂)
  · calc ‖f₂‖ = ‖(e : B₁ →L[ℝ] B₂) f₁‖ := by rw [← hef₁]; rfl
      _ ≤ ‖(e : B₁ →L[ℝ] B₂)‖ * ‖f₁‖ := (e : B₁ →L[ℝ] B₂).le_opNorm f₁
      _ ≤ c₂ * ‖f₁‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg f₁)

/-- Identity relation $\mathcal{B}_1 \underset{\mathcal{B}}{\equiv} \mathcal{B}_2$ between two
RKBSs on `X`: they have the same underlying function subspace and the identity map on functions is
a linear isometric isomorphism. -/
def Identical (B₁ B₂ : RKBS X) : Prop :=
  B₁.toSubmodule = B₂.toSubmodule ∧
    ∃ e : B₁ ≃ₗᵢ[ℝ] B₂, ∀ f : B₁, (e f : X → ℝ) = (f : X → ℝ)

theorem identical_def (B₁ B₂ : RKBS X) :
    B₁.Identical B₂ ↔ B₁.toSubmodule = B₂.toSubmodule ∧
      ∃ e : B₁ ≃ₗᵢ[ℝ] B₂, ∀ f : B₁, (e f : X → ℝ) = (f : X → ℝ) := by rfl

/-- Canonical linear isometric isomorphism `B₁ ≃ₗᵢ[ℝ] B₂` acting as the identity on `X → ℝ`
induced by equality `B₁ = B₂`. -/
def isoOfEq {B₁ B₂ : RKBS X} (h : B₁ = B₂) : B₁ ≃ₗᵢ[ℝ] B₂ :=
  { B₁.linearEquivOfSubmoduleEq B₂ (congrArg toSubmodule h) with
    norm_map' := fun f ↦ by subst h; rfl }

@[simp, grind =]
theorem coe_isoOfEq {B₁ B₂ : RKBS X} (h : B₁ = B₂) (f : B₁) :
    (B₁.isoOfEq h f : X → ℝ) = (f : X → ℝ) := by rfl

@[simp, grind =]
theorem isoOfEq_apply {B₁ B₂ : RKBS X} (h : B₁ = B₂) (f : B₁) (x : X) :
    B₁.isoOfEq h f x = f x := by rfl

@[simp]
theorem isoOfEq_symm {B₁ B₂ : RKBS X} (h : B₁ = B₂) :
    (B₁.isoOfEq h).symm = B₂.isoOfEq h.symm := by rfl

@[simp]
theorem isoOfEq_refl (B : RKBS X) : B.isoOfEq rfl = LinearIsometryEquiv.refl ℝ B := by rfl

/-- Two RKBSs satisfy $\mathcal{B}_1 \underset{\mathcal{B}}{\equiv} \mathcal{B}_2$ if and only if
they are equal in `RKBS X`. -/
@[simp, grind =]
theorem identical_iff_eq {B₁ B₂ : RKBS X} : B₁.Identical B₂ ↔ B₁ = B₂ := by
  refine ⟨fun ⟨hsub, e, he⟩ ↦ ext_of_toSubmodule_eq hsub fun f h₁ h₂ ↦ ?_, ?_⟩
  · have hef : e ⟨f, h₁⟩ = ⟨f, h₂⟩ := coe_injective B₂ (he ⟨f, h₁⟩)
    exact (e.norm_map ⟨f, h₁⟩).symm.trans (congrArg norm hef)
  · rintro rfl
    exact ⟨rfl, LinearIsometryEquiv.refl ℝ B₁, fun _ ↦ rfl⟩

theorem Identical.refl (B : RKBS X) : B.Identical B := identical_iff_eq.2 rfl

theorem Identical.symm {B₁ B₂ : RKBS X} (h : B₁.Identical B₂) : B₂.Identical B₁ :=
  identical_iff_eq.2 (identical_iff_eq.1 h).symm

theorem Identical.trans {B₁ B₂ B₃ : RKBS X} (h₁₂ : B₁.Identical B₂) (h₂₃ : B₂.Identical B₃) :
    B₁.Identical B₃ :=
  identical_iff_eq.2 ((identical_iff_eq.1 h₁₂).trans (identical_iff_eq.1 h₂₃))

end EvaluationAndClosedGraph

/-! ### 3. Transport of Banach Structure to Function Subspaces -/

section TransportOfStructure

variable {X : Type u} {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Transport of Banach structure onto a function subspace**: given a Banach space `E`, a linear
subspace `V : Submodule ℝ (X → ℝ)`, and a linear isomorphism `e : E ≃ₗ[ℝ] V` under which every
pointwise evaluation is bounded on `E`, equipping `V` with `f ↦ ‖e.symm f‖` produces an `RKBS X`. -/
def ofSubmoduleEquiv (V : Submodule ℝ (X → ℝ)) (e : E ≃ₗ[ℝ] V)
    (hev : ∀ x : X, ∃ C ≥ 0, ∀ v : E, |(e v : X → ℝ) x| ≤ C * ‖v‖) : RKBS X where
  toSubmodule := V
  normOf f := ‖e.symm f‖
  normOf_nonneg _ := by exact norm_nonneg _
  normOf_eq_zero_iff f := by rw [norm_eq_zero, LinearEquiv.map_eq_zero_iff]
  normOf_smul c f := by rw [map_smul, norm_smul, Real.norm_eq_abs]
  normOf_add_le f g := by rw [map_add]; exact norm_add_le _ _
  complete u hu := by
    have hcau : CauchySeq (fun n ↦ e.symm (u n)) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := hu ε hε
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [dist_eq_norm, ← map_sub]
      exact hN m hm n hn
    obtain ⟨v₀, hv₀⟩ := cauchySeq_tendsto_of_complete hcau
    refine ⟨e v₀, fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hv₀ ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have heq : e.symm (u n - e v₀) = e.symm (u n) - v₀ := by
      rw [map_sub, LinearEquiv.symm_apply_apply]
    rw [heq, ← dist_eq_norm]
    exact hN n hn
  eval_bounded x := by
    obtain ⟨C, hC₀, hC⟩ := hev x
    exact ⟨C, hC₀, fun f ↦ by simpa only [LinearEquiv.apply_symm_apply] using hC (e.symm f)⟩

@[simp]
theorem ofSubmoduleEquiv_toSubmodule (V : Submodule ℝ (X → ℝ)) (e : E ≃ₗ[ℝ] V)
    (hev : ∀ x : X, ∃ C ≥ 0, ∀ v : E, |(e v : X → ℝ) x| ≤ C * ‖v‖) :
    (ofSubmoduleEquiv V e hev).toSubmodule = V := by rfl

@[simp, grind =]
theorem norm_ofSubmoduleEquiv_mk (V : Submodule ℝ (X → ℝ)) (e : E ≃ₗ[ℝ] V)
    (hev : ∀ x : X, ∃ C ≥ 0, ∀ v : E, |(e v : X → ℝ) x| ≤ C * ‖v‖)
    (f : X → ℝ) (hf : f ∈ V) :
    ‖(⟨f, hf⟩ : ofSubmoduleEquiv V e hev)‖ = ‖e.symm ⟨f, hf⟩‖ := by rfl

/-- Under `RKBS.ofSubmoduleEquiv`, `e : E ≃ₗ[ℝ] V` becomes a linear isometric isomorphism
`E ≃ₗᵢ[ℝ] ofSubmoduleEquiv V e hev`. -/
def ofSubmoduleEquivIso (V : Submodule ℝ (X → ℝ)) (e : E ≃ₗ[ℝ] V)
    (hev : ∀ x : X, ∃ C ≥ 0, ∀ v : E, |(e v : X → ℝ) x| ≤ C * ‖v‖) :
    E ≃ₗᵢ[ℝ] ofSubmoduleEquiv V e hev where
  toFun v := ⟨(e v : X → ℝ), (e v).2⟩
  invFun f := e.symm ⟨⇑f, f.mem_toSubmodule⟩
  left_inv v := by exact e.symm_apply_apply v
  right_inv f := by
    ext x
    exact congrFun (congrArg Subtype.val (e.apply_symm_apply ⟨⇑f, f.mem_toSubmodule⟩)) x
  map_add' u v := by ext x; exact congrFun (congrArg Subtype.val (e.map_add u v)) x
  map_smul' c v := by ext x; exact congrFun (congrArg Subtype.val (e.map_smul c v)) x
  norm_map' v := by change ‖e.symm (e v)‖ = ‖v‖; rw [e.symm_apply_apply]

@[simp, grind =]
theorem coe_ofSubmoduleEquivIso (V : Submodule ℝ (X → ℝ)) (e : E ≃ₗ[ℝ] V)
    (hev : ∀ x : X, ∃ C ≥ 0, ∀ v : E, |(e v : X → ℝ) x| ≤ C * ‖v‖) (v : E) :
    (ofSubmoduleEquivIso V e hev v : X → ℝ) = (e v : X → ℝ) := by rfl

/-- Sub-RKBS transported along a linear isometry `ι : E →ₗᵢ[ℝ] B'` from a Banach space `E`. -/
def ofLinearIsometry {B' : RKBS X} (ι : E →ₗᵢ[ℝ] B') : RKBS X :=
  ofSubmoduleEquiv
    (LinearMap.range ((B'.toSubmodule.subtype).comp (B'.toProductSubspace.comp ι.toLinearMap)))
    (LinearEquiv.ofInjective
      ((B'.toSubmodule.subtype).comp (B'.toProductSubspace.comp ι.toLinearMap))
      (by intro u v huv; exact ι.injective (B'.coe_injective huv)))
    (by
      intro x
      refine ⟨‖B'.evalCLM x‖, norm_nonneg _, fun v ↦ ?_⟩
      change |(ι v) x| ≤ ‖B'.evalCLM x‖ * ‖v‖
      rw [← ι.norm_map v]
      exact B'.abs_apply_le_norm_evalCLM_mul (ι v) x)

@[simp]
theorem mem_ofLinearIsometry_toSubmodule_iff {B' : RKBS X} (ι : E →ₗᵢ[ℝ] B') (f : X → ℝ) :
    f ∈ (ofLinearIsometry ι).toSubmodule ↔ ∃ v : E, (ι v : X → ℝ) = f := by rfl

end TransportOfStructure

end RKBS

/-! ### 4. Feature-Space Triples (`RKBSTriple`) and the RKBS Characterization Theorem -/

/-- An **RKBS triple** $(\Psi, \psi, A)$ on `X` consists of a real Banach feature space `Ψ`, a
feature map `featureMap : X → StrongDual ℝ Ψ` ($\psi$), and an associated linear RKBS map
`rkbsMap : Ψ →ₗ[ℝ] (X → ℝ)` ($A$) satisfying $(A\mu)(x) = \langle \psi(x), \mu \rangle$. -/
structure RKBSTriple (X : Type u) (Ψ : Type v)
    [NormedAddCommGroup Ψ] [NormedSpace ℝ Ψ] [CompleteSpace Ψ] where
  /-- Feature map $\psi : X \to \Psi^*$. -/
  featureMap : X → StrongDual ℝ Ψ
  /-- Linear RKBS map $A : \Psi \to \mathbb{R}^X$. -/
  rkbsMap : Ψ →ₗ[ℝ] (X → ℝ)
  /-- Defining pairing identity $(A\mu)(x) = \langle \psi(x), \mu \rangle$. -/
  rkbsMap_apply : ∀ (μ : Ψ) (x : X), rkbsMap μ x = featureMap x μ

attribute [simp, grind =] RKBSTriple.rkbsMap_apply

namespace RKBSTriple

section TripleAPI

variable {X : Type u} {Ψ : Type v} [NormedAddCommGroup Ψ] [NormedSpace ℝ Ψ] [CompleteSpace Ψ]

@[ext]
theorem ext {T₁ T₂ : RKBSTriple X Ψ} (h : ∀ x : X, T₁.featureMap x = T₂.featureMap x) :
    T₁ = T₂ := by
  have hf : T₁.featureMap = T₂.featureMap := funext h
  have hr : T₁.rkbsMap = T₂.rkbsMap := by
    ext μ x
    rw [T₁.rkbsMap_apply, T₂.rkbsMap_apply, h x]
  cases T₁; cases T₂; congr

/-- Canonical `RKBSTriple X Ψ` induced from a feature map `ψ : X → StrongDual ℝ Ψ`. -/
def ofFeatureMap (ψ : X → StrongDual ℝ Ψ) : RKBSTriple X Ψ where
  featureMap := ψ
  rkbsMap :=
    { toFun := fun μ x ↦ ψ x μ
      map_add' := fun μ ν ↦ by funext x; exact map_add (ψ x) μ ν
      map_smul' := fun c μ ↦ by funext x; exact map_smul (ψ x) c μ }
  rkbsMap_apply _ _ := by rfl

@[simp, grind =]
theorem ofFeatureMap_featureMap (ψ : X → StrongDual ℝ Ψ) : (ofFeatureMap ψ).featureMap = ψ := by
  rfl

@[grind =]
theorem ofFeatureMap_rkbsMap_apply (ψ : X → StrongDual ℝ Ψ) (μ : Ψ) (x : X) :
    (ofFeatureMap ψ).rkbsMap μ x = ψ x μ := by rfl

@[simp]
theorem ofFeatureMap_featureMap_eq (T : RKBSTriple X Ψ) : ofFeatureMap T.featureMap = T := by
  ext x; rfl

/-- Membership in `LinearMap.ker T.rkbsMap` is simultaneous vanishing under all `T.featureMap x`. -/
theorem mem_ker_rkbsMap_iff (T : RKBSTriple X Ψ) (ν : Ψ) :
    ν ∈ LinearMap.ker T.rkbsMap ↔ ∀ x : X, T.featureMap x ν = 0 := by
  rw [LinearMap.mem_ker, funext_iff]
  simp only [Pi.zero_apply, T.rkbsMap_apply]

/-- The kernel of `T.rkbsMap` equals the submodule intersection $\bigcap_{x \in X} \ker \psi(x)$. -/
theorem ker_rkbsMap_eq_iInter (T : RKBSTriple X Ψ) :
    LinearMap.ker T.rkbsMap = ⨅ x : X, LinearMap.ker (T.featureMap x).toLinearMap := by
  ext ν
  rw [T.mem_ker_rkbsMap_iff, Submodule.mem_iInf]
  rfl

/-- Set-level intersection formula $\ker A = \bigcap_{x \in X} \ker \psi(x)$ in $\Psi$. -/
theorem coe_ker_rkbsMap_eq_iInter (T : RKBSTriple X Ψ) :
    (LinearMap.ker T.rkbsMap : Set Ψ) = ⋂ x : X, ((T.featureMap x).ker : Set Ψ) := by
  ext ν
  rw [SetLike.mem_coe, T.mem_ker_rkbsMap_iff, mem_iInter]
  rfl

/-- Since each `T.featureMap x` is continuous, `LinearMap.ker T.rkbsMap` is a closed subspace of
`Ψ`, making the quotient `Ψ ⧸ LinearMap.ker T.rkbsMap` a Banach space. -/
instance isClosed_ker_rkbsMap (T : RKBSTriple X Ψ) :
    IsClosed (LinearMap.ker T.rkbsMap : Set Ψ) := by
  rw [T.coe_ker_rkbsMap_eq_iInter]
  exact isClosed_iInter fun x ↦ (T.featureMap x).isClosed_ker

private theorem ker_rkbsMap_le_ker_featureMap (T : RKBSTriple X Ψ) (x : X) :
    LinearMap.ker T.rkbsMap ≤ (T.featureMap x).ker := fun ν hν ↦
  (T.mem_ker_rkbsMap_iff ν).1 hν x

private theorem abs_quotKerEquivRange_apply_le (T : RKBSTriple X Ψ)
    (q : Ψ ⧸ LinearMap.ker T.rkbsMap) (x : X) :
    |(T.rkbsMap.quotKerEquivRange q : X → ℝ) x| ≤ ‖T.featureMap x‖ * ‖q‖ := by
  let φ : StrongDual ℝ (Ψ ⧸ LinearMap.ker T.rkbsMap) :=
    (LinearMap.ker T.rkbsMap).liftQL (T.featureMap x) (ker_rkbsMap_le_ker_featureMap T x)
  have hval : (T.rkbsMap.quotKerEquivRange q : X → ℝ) x = φ q := by
    obtain ⟨ν, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact T.rkbsMap_apply ν x
  rw [hval, ← Real.norm_eq_abs]
  exact (φ.le_opNorm q).trans
    (mul_le_mul_of_nonneg_right
      ((LinearMap.ker T.rkbsMap).norm_liftQL_le (T.featureMap x)
        (ker_rkbsMap_le_ker_featureMap T x))
      (norm_nonneg q))

/-- **RKBS induced by an `RKBSTriple`**: transporting the quotient Banach structure on
`Ψ ⧸ LinearMap.ker T.rkbsMap` along $\hat{A} : \Psi / \ker A \cong \mathrm{im}(A)$ equips
`LinearMap.range T.rkbsMap` with an `RKBS X` structure. -/
def toRKBS (T : RKBSTriple X Ψ) : RKBS X :=
  RKBS.ofSubmoduleEquiv (LinearMap.range T.rkbsMap) T.rkbsMap.quotKerEquivRange
    (by exact fun x ↦ ⟨‖T.featureMap x‖, norm_nonneg _,
      fun q ↦ abs_quotKerEquivRange_apply_le T q x⟩)

@[simp, grind =]
theorem toRKBS_toSubmodule (T : RKBSTriple X Ψ) :
    T.toRKBS.toSubmodule = LinearMap.range T.rkbsMap := by rfl

theorem mem_toRKBS_toSubmodule_iff (T : RKBSTriple X Ψ) (f : X → ℝ) :
    f ∈ T.toRKBS.toSubmodule ↔ ∃ ν : Ψ, T.rkbsMap ν = f := LinearMap.mem_range

/-- Canonical quotient linear isometric isomorphism
$\hat{A} : \Psi / \ker A \simeq_{\ell i} \mathcal{B}$ between the quotient feature space and
`T.toRKBS`. -/
def quotientEquiv (T : RKBSTriple X Ψ) :
    (Ψ ⧸ LinearMap.ker T.rkbsMap) ≃ₗᵢ[ℝ] T.toRKBS :=
  RKBS.ofSubmoduleEquivIso (LinearMap.range T.rkbsMap) T.rkbsMap.quotKerEquivRange
    (by exact fun x ↦ ⟨‖T.featureMap x‖, norm_nonneg _,
      fun q ↦ abs_quotKerEquivRange_apply_le T q x⟩)

@[simp, grind =]
theorem coe_quotientEquiv_mk (T : RKBSTriple X Ψ) (ν : Ψ) :
    (T.quotientEquiv (Submodule.Quotient.mk ν) : X → ℝ) = T.rkbsMap ν := by rfl

@[simp, grind =]
theorem quotientEquiv_mk_apply (T : RKBSTriple X Ψ) (ν : Ψ) (x : X) :
    T.quotientEquiv (Submodule.Quotient.mk ν) x = T.featureMap x ν := T.rkbsMap_apply ν x

/-- Continuous linear RKBS realization operator `T.applyCLM : Ψ →L[ℝ] T.toRKBS` factoring
`T.rkbsMap` as $\hat{A} \circ \pi : \Psi \to \Psi / \ker A \to \mathcal{B}$. -/
def applyCLM (T : RKBSTriple X Ψ) : Ψ →L[ℝ] T.toRKBS :=
  T.quotientEquiv.toLinearIsometry.toContinuousLinearMap.comp (LinearMap.ker T.rkbsMap).mkQL

theorem applyCLM_def (T : RKBSTriple X Ψ) :
    T.applyCLM =
      T.quotientEquiv.toLinearIsometry.toContinuousLinearMap.comp
        (LinearMap.ker T.rkbsMap).mkQL := by rfl

@[simp, grind =]
theorem coe_applyCLM (T : RKBSTriple X Ψ) (ν : Ψ) : (T.applyCLM ν : X → ℝ) = T.rkbsMap ν := by rfl

@[simp, grind =]
theorem applyCLM_apply (T : RKBSTriple X Ψ) (ν : Ψ) (x : X) :
    T.applyCLM ν x = T.featureMap x ν := T.rkbsMap_apply ν x

theorem quotientEquiv_mk (T : RKBSTriple X Ψ) (ν : Ψ) :
    T.quotientEquiv (Submodule.Quotient.mk ν) = T.applyCLM ν := by rfl

@[simp]
theorem quotientEquiv_symm_applyCLM (T : RKBSTriple X Ψ) (ν : Ψ) :
    T.quotientEquiv.symm (T.applyCLM ν) = Submodule.Quotient.mk ν :=
  T.quotientEquiv.symm_apply_apply (Submodule.Quotient.mk ν)

/-- `T.applyCLM` is surjective onto `T.toRKBS`. -/
theorem surjective_applyCLM (T : RKBSTriple X Ψ) : Function.Surjective T.applyCLM :=
  T.quotientEquiv.surjective.comp (Submodule.Quotient.mk_surjective _)

/-- `T.applyCLM` is norm-contractive: `‖T.applyCLM ν‖ ≤ ‖ν‖` for all `ν : Ψ`. -/
theorem norm_applyCLM_apply_le (T : RKBSTriple X Ψ) (ν : Ψ) : ‖T.applyCLM ν‖ ≤ ‖ν‖ := by
  rw [← T.quotientEquiv_mk, T.quotientEquiv.norm_map]
  exact Submodule.Quotient.norm_mk_le _ ν

/-- Operator-norm bound `‖T.applyCLM‖ ≤ 1`. -/
theorem norm_applyCLM_le (T : RKBSTriple X Ψ) : ‖T.applyCLM‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ν ↦ by
    simpa only [one_mul] using T.norm_applyCLM_apply_le ν

@[simp]
theorem ker_applyCLM (T : RKBSTriple X Ψ) : T.applyCLM.ker = LinearMap.ker T.rkbsMap := by
  ext ν
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ← RKBS.coe_inj, coe_applyCLM,
    RKBS.coe_zero]

/-- Approximate norm-lifting for `T.rkbsMap`: for every `f : T.toRKBS` and `ε > 0`, there exists a
feature representative `ν : Ψ` with `T.rkbsMap ν = f` and `‖ν‖ < ‖f‖ + ε`. -/
theorem exists_rkbsMap_eq_and_norm_lt (T : RKBSTriple X Ψ) (f : T.toRKBS) {ε : ℝ} (hε : 0 < ε) :
    ∃ ν : Ψ, T.rkbsMap ν = (f : X → ℝ) ∧ ‖ν‖ < ‖f‖ + ε := by
  let q : Ψ ⧸ LinearMap.ker T.rkbsMap := T.quotientEquiv.symm f
  obtain ⟨ν, hν_mk, hν_lt⟩ := Submodule.Quotient.norm_mk_lt q hε
  refine ⟨ν, ?_, by simpa only [q, LinearIsometryEquiv.norm_map] using hν_lt⟩
  have hq : T.quotientEquiv (Submodule.Quotient.mk ν) = f := by
    rw [hν_mk, T.quotientEquiv.apply_symm_apply]
  exact (T.coe_quotientEquiv_mk ν).symm.trans (congrArg DFunLike.coe hq)

/-- **Fiber-infimum norm formula**: for every `f : T.toRKBS`,
$\lVert f \rVert_{\mathcal{B}} = \inf_{\nu \in A^{-1}(f)} \lVert \nu \rVert_{\Psi}$. -/
theorem norm_eq_sInf (T : RKBSTriple X Ψ) (f : T.toRKBS) :
    ‖f‖ = sInf (norm '' (T.rkbsMap ⁻¹' {(f : X → ℝ)})) := by
  symm
  obtain ⟨ν₀, hν₀⟩ := T.surjective_applyCLM f
  have hν₀_mem : ν₀ ∈ T.rkbsMap ⁻¹' {(f : X → ℝ)} := by
    rw [Set.mem_preimage, Set.mem_singleton_iff, ← T.coe_applyCLM, hν₀]
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt ⟨‖ν₀‖, ν₀, hν₀_mem, rfl⟩ ?_ ?_
  · rintro _ ⟨ν, hν, rfl⟩
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hν
    have happ : T.applyCLM ν = f := RKBS.coe_injective _ ((T.coe_applyCLM ν).trans hν)
    exact happ ▸ T.norm_applyCLM_apply_le ν
  · intro r hr
    obtain ⟨ν, hν_eq, hν_lt⟩ := T.exists_rkbsMap_eq_and_norm_lt f (sub_pos.2 hr)
    exact ⟨‖ν‖, ⟨ν, hν_eq, rfl⟩, by linarith⟩

/-- Fiber-infimum norm formula over `T.applyCLM ⁻¹' {f}`. -/
theorem norm_eq_sInf_applyCLM (T : RKBSTriple X Ψ) (f : T.toRKBS) :
    ‖f‖ = sInf (norm '' (T.applyCLM ⁻¹' {f})) := by
  have hpre : T.applyCLM ⁻¹' {f} = T.rkbsMap ⁻¹' {(f : X → ℝ)} := by
    ext ν
    simp only [Set.mem_preimage, Set.mem_singleton_iff, ← RKBS.coe_inj, coe_applyCLM]
  rw [hpre, T.norm_eq_sInf]

/-- **`p`-th power fiber-infimum norm formula** (`p > 0`):
$\lVert f \rVert_{\mathcal{B}}^p = \inf_{\nu \in A^{-1}(f)} \lVert \nu \rVert_{\Psi}^p$. -/
theorem norm_rpow_eq_sInf (T : RKBSTriple X Ψ) {p : ℝ} (hp : 0 < p) (f : T.toRKBS) :
    ‖f‖ ^ p = sInf ((fun ν : Ψ ↦ ‖ν‖ ^ p) '' (T.rkbsMap ⁻¹' {(f : X → ℝ)})) := by
  symm
  obtain ⟨ν₀, hν₀⟩ := T.surjective_applyCLM f
  have hν₀_mem : ν₀ ∈ T.rkbsMap ⁻¹' {(f : X → ℝ)} := by
    rw [Set.mem_preimage, Set.mem_singleton_iff, ← T.coe_applyCLM, hν₀]
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt ⟨‖ν₀‖ ^ p, ν₀, hν₀_mem, rfl⟩ ?_ ?_
  · rintro _ ⟨ν, hν, rfl⟩
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hν
    have happ : T.applyCLM ν = f := RKBS.coe_injective _ ((T.coe_applyCLM ν).trans hν)
    exact Real.rpow_le_rpow (norm_nonneg f) (happ ▸ T.norm_applyCLM_apply_le ν) hp.le
  · intro r hr
    have hr_pos : 0 < r := (Real.rpow_nonneg (norm_nonneg f) p).trans_lt hr
    let t : ℝ := r ^ (1 / p)
    have ht_pos : 0 < t := Real.rpow_pos_of_pos hr_pos _
    have ht_pow : t ^ p = r := by
      dsimp [t]; rw [← Real.rpow_mul hr_pos.le, one_div_mul_cancel hp.ne', Real.rpow_one]
    have hf_lt_t : ‖f‖ < t :=
      (Real.rpow_lt_rpow_iff (norm_nonneg f) ht_pos.le hp).1 (ht_pow.symm ▸ hr)
    obtain ⟨ν, hν_eq, hν_lt⟩ := T.exists_rkbsMap_eq_and_norm_lt f (sub_pos.2 hf_lt_t)
    exact ⟨‖ν‖ ^ p, ⟨ν, hν_eq, rfl⟩,
      (Real.rpow_lt_rpow (norm_nonneg ν) (by linarith) hp).trans_eq ht_pow⟩

/-- Pointwise evaluation bound $|f(x)| \le \lVert \psi(x) \rVert_{\Psi^*} \lVert f \rVert$ on
`T.toRKBS`. -/
theorem abs_apply_le (T : RKBSTriple X Ψ) (f : T.toRKBS) (x : X) :
    |f x| ≤ ‖T.featureMap x‖ * ‖f‖ := by
  let q : Ψ ⧸ LinearMap.ker T.rkbsMap := T.quotientEquiv.symm f
  calc |f x| = |(T.quotientEquiv q) x| := by rw [T.quotientEquiv.apply_symm_apply]
    _ ≤ ‖T.featureMap x‖ * ‖q‖ := abs_quotKerEquivRange_apply_le T q x
    _ = ‖T.featureMap x‖ * ‖f‖ := by rw [T.quotientEquiv.symm.norm_map f]

/-- Operator-norm bound $\lVert ev_x \rVert_{\mathcal{B}^*} \le \lVert \psi(x) \rVert_{\Psi^*}$ on
`T.toRKBS`. -/
theorem norm_evalCLM_le (T : RKBSTriple X Ψ) (x : X) :
    ‖T.toRKBS.evalCLM x‖ ≤ ‖T.featureMap x‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ by
    simpa only [Real.norm_eq_abs, RKBS.evalCLM_apply] using T.abs_apply_le f x

/-- Exact operator-norm identity $\lVert ev_x \rVert_{\mathcal{B}^*} = \lVert \psi(x) \rVert$. -/
theorem norm_evalCLM_eq (T : RKBSTriple X Ψ) (x : X) :
    ‖T.toRKBS.evalCLM x‖ = ‖T.featureMap x‖ := by
  refine le_antisymm (T.norm_evalCLM_le x)
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun ν ↦ ?_)
  calc ‖T.featureMap x ν‖ = |(T.toRKBS.evalCLM x) (T.applyCLM ν)| := by
        rw [Real.norm_eq_abs, RKBS.evalCLM_apply, T.applyCLM_apply]
    _ ≤ ‖T.toRKBS.evalCLM x‖ * ‖T.applyCLM ν‖ := by
        simpa only [Real.norm_eq_abs] using (T.toRKBS.evalCLM x).le_opNorm (T.applyCLM ν)
    _ ≤ ‖T.toRKBS.evalCLM x‖ * ‖ν‖ :=
        mul_le_mul_of_nonneg_left (T.norm_applyCLM_apply_le ν) (norm_nonneg _)

end TripleAPI

end RKBSTriple

namespace RKBS

section Characterization

variable {X : Type u}

/-- **Canonical self-triple of an RKBS**: every `B : RKBS X` arises from the feature space `Ψ := B`
with feature map `x ↦ B.evalCLM x` and identity RKBS map `f ↦ (f : X → ℝ)`. -/
def canonicalTriple (B : RKBS X) : RKBSTriple X B :=
  RKBSTriple.ofFeatureMap B.evalCLM

@[simp, grind =]
theorem canonicalTriple_featureMap (B : RKBS X) : B.canonicalTriple.featureMap = B.evalCLM := by
  rfl

@[simp, grind =]
theorem coe_canonicalTriple_rkbsMap (B : RKBS X) (f : B) :
    B.canonicalTriple.rkbsMap f = (f : X → ℝ) := by rfl

@[grind =]
theorem canonicalTriple_rkbsMap_apply (B : RKBS X) (f : B) (x : X) :
    B.canonicalTriple.rkbsMap f x = f x := by rfl

@[simp]
theorem ker_canonicalTriple_rkbsMap (B : RKBS X) :
    LinearMap.ker B.canonicalTriple.rkbsMap = ⊥ := by
  ext f
  rw [LinearMap.mem_ker, Submodule.mem_bot, coe_canonicalTriple_rkbsMap, ← coe_zero B, coe_inj]

/-- Recovering `B` from its canonical self-triple `B.canonicalTriple` reproduces `B` identically
in both function subspace and norm. -/
@[simp, grind =]
theorem canonicalTriple_toRKBS (B : RKBS X) : B.canonicalTriple.toRKBS = B := by
  ext f h₁ h₂
  · simp only [RKBSTriple.toRKBS_toSubmodule, LinearMap.mem_range, coe_canonicalTriple_rkbsMap]
    exact ⟨fun ⟨g, hg⟩ ↦ hg ▸ g.mem_toSubmodule, fun hf ↦ ⟨⟨f, hf⟩, rfl⟩⟩
  · rw [B.canonicalTriple.norm_eq_sInf ⟨f, h₁⟩]
    have hpre : B.canonicalTriple.rkbsMap ⁻¹' {f} = {(⟨f, h₂⟩ : B)} := by
      ext g
      simp only [Set.mem_preimage, Set.mem_singleton_iff, coe_canonicalTriple_rkbsMap]
      exact ⟨fun hg ↦ coe_injective B hg, fun hg ↦ by rw [hg]; rfl⟩
    rw [coe_mk, hpre, Set.image_singleton, csInf_singleton]

/-- **Characterization of RKBSs (`RKBS` form)**: every `B : RKBS X` equals
`(RKBSTriple.ofFeatureMap ψ).toRKBS` for some Banach space `Ψ` and `ψ : X → StrongDual ℝ Ψ`. -/
theorem exists_featureMap_toRKBS_eq (B : RKBS X) :
    ∃ (Ψ : Type u) (_ : NormedAddCommGroup Ψ) (_ : NormedSpace ℝ Ψ) (_ : CompleteSpace Ψ)
      (ψ : X → StrongDual ℝ Ψ), B = (RKBSTriple.ofFeatureMap ψ).toRKBS :=
  ⟨B, inferInstance, inferInstance, inferInstance, B.evalCLM, B.canonicalTriple_toRKBS.symm⟩

/-- **Characterization of RKBSs (linear-subspace form)**: `V : Submodule ℝ (X → ℝ)` underlies an
`RKBS X` if and only if `V` is the range of the RKBS map of a feature map `ψ : X → StrongDual ℝ Ψ`
on a real Banach space `Ψ`. -/
theorem exists_rkbs_toSubmodule_eq_iff (V : Submodule ℝ (X → ℝ)) :
    (∃ B : RKBS X, B.toSubmodule = V) ↔
      ∃ (Ψ : Type u) (_ : NormedAddCommGroup Ψ) (_ : NormedSpace ℝ Ψ) (_ : CompleteSpace Ψ)
        (ψ : X → StrongDual ℝ Ψ),
        V = LinearMap.range (RKBSTriple.ofFeatureMap ψ).rkbsMap := by
  refine ⟨?_, ?_⟩
  · rintro ⟨B, rfl⟩
    refine ⟨B, inferInstance, inferInstance, inferInstance, B.evalCLM, ?_⟩
    rw [← RKBSTriple.toRKBS_toSubmodule]
    exact congrArg toSubmodule B.canonicalTriple_toRKBS.symm
  · rintro ⟨Ψ, _, _, _, ψ, rfl⟩
    exact ⟨(RKBSTriple.ofFeatureMap ψ).toRKBS, rfl⟩

/-- **Characterization of RKBSs (explicit fiber-infimum norm form)**: every `B : RKBS X` admits a
Banach feature space `Ψ` and `ψ : X → StrongDual ℝ Ψ` realizing both `B.toSubmodule` and the
fiber-infimum norm `‖f‖ = sInf (norm '' (A ⁻¹' {f}))`. -/
theorem exists_rkbs_with_sInf_norm_iff (B : RKBS X) :
    ∃ (Ψ : Type u) (_ : NormedAddCommGroup Ψ) (_ : NormedSpace ℝ Ψ) (_ : CompleteSpace Ψ)
      (ψ : X → StrongDual ℝ Ψ),
      B.toSubmodule = LinearMap.range (RKBSTriple.ofFeatureMap ψ).rkbsMap ∧
        ∀ f : B, ‖f‖ =
          sInf (norm '' ((RKBSTriple.ofFeatureMap ψ).rkbsMap ⁻¹' {(f : X → ℝ)})) := by
  obtain ⟨Ψ, _, _, _, ψ, hB⟩ := B.exists_featureMap_toRKBS_eq
  refine ⟨Ψ, inferInstance, inferInstance, inferInstance, ψ, ?_, fun f ↦ ?_⟩
  · rw [hB, RKBSTriple.toRKBS_toSubmodule]
  · let e := B.isoOfEq hB
    calc ‖f‖ = ‖e f‖ := (e.norm_map f).symm
      _ = sInf (norm '' ((RKBSTriple.ofFeatureMap ψ).rkbsMap ⁻¹' {(e f : X → ℝ)})) :=
          (RKBSTriple.ofFeatureMap ψ).norm_eq_sInf (e f)
      _ = sInf (norm '' ((RKBSTriple.ofFeatureMap ψ).rkbsMap ⁻¹' {(f : X → ℝ)})) := by
          rw [coe_isoOfEq]

end Characterization

end RKBS

/-! ### 5. Infinite `ℓ^p`-Sums of Reproducing Kernel Banach Spaces -/

section InfiniteSum

variable {X : Type u} {ι : Type v}

/-- Convergence of an indexed family in the product topology on `X → ℝ` is equivalent to pointwise
convergence at every `x : X`. -/
theorem hasSum_pi_iff_forall_hasSum {f : ι → X → ℝ} {s : X → ℝ} :
    HasSum f s ↔ ∀ x : X, HasSum (fun i ↦ f i x) (s x) :=
  Pi.hasSum

section SumConstruction

variable (B : ι → RKBS X) (p q : ℝ≥0∞)
  [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]

/-- **Feature map $\mathbf{s}$ for the infinite `ℓ^p`-sum of RKBSs** (`1 ≤ p < ∞`): transports the
`ℓ^q`-family of evaluation functionals `i ↦ (B i).evalCLM x` to a continuous linear functional on
`lp (fun i ↦ B i) p` via `lp.dualSpaceEquiv`. -/
def sumFeatureMap (hp : p ≠ ∞) (hev : ∀ x : X, Memℓp (fun i ↦ (B i).evalCLM x) q) (x : X) :
    StrongDual ℝ (lp (fun i ↦ B i) p) :=
  let : q.HolderConjugate p := ENNReal.HolderConjugate.symm (p := p) (q := q)
  lp.dualSpaceEquiv ℝ (fun i ↦ B i) q p hp ⟨fun i ↦ (B i).evalCLM x, hev x⟩

/-- **RKBS triple $(\bigoplus_{i \in I}^p \mathcal{B}_i, \mathbf{s}, \mathcal{S})$** for the
infinite `ℓ^p`-sum of a family of RKBSs `B : ι → RKBS X`. -/
def sumRKBSTriple (hp : p ≠ ∞) (hev : ∀ x : X, Memℓp (fun i ↦ (B i).evalCLM x) q) :
    RKBSTriple X (lp (fun i ↦ B i) p) :=
  RKBSTriple.ofFeatureMap (sumFeatureMap B p q hp hev)

/-- **Infinite `ℓ^p`-sum $\sum_{i \in I}^p \mathcal{B}_i$ of reproducing kernel Banach spaces**
(`1 ≤ p < ∞`). -/
def sumRKBS (hp : p ≠ ∞) (hev : ∀ x : X, Memℓp (fun i ↦ (B i).evalCLM x) q) : RKBS X :=
  (sumRKBSTriple B p q hp hev).toRKBS

@[simp, grind =]
theorem sumFeatureMap_apply (hp : p ≠ ∞) (hev : ∀ x : X, Memℓp (fun i ↦ (B i).evalCLM x) q)
    (x : X) (g : lp (fun i ↦ B i) p) :
    sumFeatureMap B p q hp hev x g = ∑' i, (g i : X → ℝ) x := by
  let : q.HolderConjugate p := ENNReal.HolderConjugate.symm (p := p) (q := q)
  rw [sumFeatureMap, lp.dualSpaceEquiv_apply]
  rfl

@[simp]
theorem sumRKBSTriple_featureMap (hp : p ≠ ∞)
    (hev : ∀ x : X, Memℓp (fun i ↦ (B i).evalCLM x) q) :
    (sumRKBSTriple B p q hp hev).featureMap = sumFeatureMap B p q hp hev := by rfl

@[grind =]
theorem sumRKBSTriple_rkbsMap_apply (hp : p ≠ ∞)
    (hev : ∀ x : X, Memℓp (fun i ↦ (B i).evalCLM x) q)
    (g : lp (fun i ↦ B i) p) (x : X) :
    (sumRKBSTriple B p q hp hev).rkbsMap g x = ∑' i, (g i : X → ℝ) x := by
  rw [sumRKBSTriple, RKBSTriple.ofFeatureMap_rkbsMap_apply, sumFeatureMap_apply]

@[simp]
theorem sumRKBS_toSubmodule (hp : p ≠ ∞) (hev : ∀ x : X, Memℓp (fun i ↦ (B i).evalCLM x) q) :
    (sumRKBS B p q hp hev).toSubmodule =
      LinearMap.range (sumRKBSTriple B p q hp hev).rkbsMap := by rfl

/-- On a single-coordinate vector `lp.single p i f`, the sum RKBS map $\mathcal{S}$ evaluates to
`(f : X → ℝ)`. -/
@[simp]
theorem sumRKBSTriple_rkbsMap_single [DecidableEq ι] (hp : p ≠ ∞)
    (hev : ∀ x : X, Memℓp (fun i ↦ (B i).evalCLM x) q) (i : ι) (f : B i) :
    (sumRKBSTriple B p q hp hev).rkbsMap (lp.single p i f) = (f : X → ℝ) := by
  let : q.HolderConjugate p := ENNReal.HolderConjugate.symm (p := p) (q := q)
  ext x
  rw [sumRKBSTriple, RKBSTriple.ofFeatureMap_rkbsMap_apply, sumFeatureMap,
    lp.dualSpaceEquiv_apply_single]
  rfl

/-- Unconditional pointwise summability `HasSum (fun i ↦ g i x) (S g x)` for every
`g : lp (fun i ↦ B i) p` and `x : X`. -/
theorem hasSum_eval_of_mem_lp (hp : p ≠ ∞) (hev : ∀ x : X, Memℓp (fun i ↦ (B i).evalCLM x) q)
    (g : lp (fun i ↦ B i) p) (x : X) :
    HasSum (fun i ↦ (g i : X → ℝ) x) ((sumRKBSTriple B p q hp hev).rkbsMap g x) := by
  classical
  let : q.HolderConjugate p := ENNReal.HolderConjugate.symm (p := p) (q := q)
  have h := lp.hasSum_apply_single hp (sumFeatureMap B p q hp hev x) g
  have hterm : (fun i ↦ sumFeatureMap B p q hp hev x (lp.single p i (g i))) =
      fun i ↦ (g i : X → ℝ) x := by
    funext i
    rw [sumFeatureMap, lp.dualSpaceEquiv_apply_single]
    rfl
  rwa [hterm] at h

/-- Pointwise summability `Summable (fun i ↦ g i x)` for every `g : lp (fun i ↦ B i) p`. -/
theorem summable_eval_of_mem_lp (hp : p ≠ ∞) (hev : ∀ x : X, Memℓp (fun i ↦ (B i).evalCLM x) q)
    (g : lp (fun i ↦ B i) p) (x : X) :
    Summable (fun i ↦ (g i : X → ℝ) x) :=
  (hasSum_eval_of_mem_lp B p q hp hev g x).summable

/-- Net convergence $_{{\mathbb{R}^X}}\sum_{i \in I} g_i = \mathcal{S}(g)$ in the product topology
on `X → ℝ` for every `g : lp (fun i ↦ B i) p`. -/
theorem hasSum_coeFn_of_mem_lp (hp : p ≠ ∞) (hev : ∀ x : X, Memℓp (fun i ↦ (B i).evalCLM x) q)
    (g : lp (fun i ↦ B i) p) :
    HasSum (fun i ↦ (g i : X → ℝ)) ((sumRKBSTriple B p q hp hev).rkbsMap g) :=
  hasSum_pi_iff_forall_hasSum.2 (hasSum_eval_of_mem_lp B p q hp hev g)

/-- For `g : lp (fun i ↦ B i) p` and `f : X → ℝ`, `HasSum (fun i ↦ (g i : X → ℝ)) f` in `X → ℝ`
holds if and only if `(sumRKBSTriple B p q hp hev).rkbsMap g = f`. -/
theorem hasSum_coeFn_iff_rkbsMap_eq (hp : p ≠ ∞)
    (hev : ∀ x : X, Memℓp (fun i ↦ (B i).evalCLM x) q)
    (g : lp (fun i ↦ B i) p) (f : X → ℝ) :
    HasSum (fun i ↦ (g i : X → ℝ)) f ↔ (sumRKBSTriple B p q hp hev).rkbsMap g = f :=
  ⟨fun hf ↦ (hasSum_coeFn_of_mem_lp B p q hp hev g).unique hf,
    fun h ↦ h ▸ hasSum_coeFn_of_mem_lp B p q hp hev g⟩

/-- **Infinite sum of RKBSs (product-topology `HasSum` characterization)**: `f : X → ℝ` belongs to
`(sumRKBS B p q hp hev).toSubmodule` if and only if `f` is the product-topology sum of some
`g : lp (fun i ↦ B i) p`. -/
theorem mem_sumRKBS_toSubmodule_iff_hasSum (hp : p ≠ ∞)
    (hev : ∀ x : X, Memℓp (fun i ↦ (B i).evalCLM x) q) (f : X → ℝ) :
    f ∈ (sumRKBS B p q hp hev).toSubmodule ↔
      ∃ g : lp (fun i ↦ B i) p, HasSum (fun i ↦ (g i : X → ℝ)) f := by
  rw [sumRKBS_toSubmodule, LinearMap.mem_range]
  exact exists_congr fun g ↦ (hasSum_coeFn_iff_rkbsMap_eq B p q hp hev g f).symm

/-- **Infinite sum of RKBSs (pointwise `tsum` characterization)**: `f : X → ℝ` belongs to
`(sumRKBS B p q hp hev).toSubmodule` if and only if `∃ g : lp (fun i ↦ B i) p, ∀ x,
f x = ∑' i, g i x`. -/
theorem mem_sumRKBS_toSubmodule_iff_tsum (hp : p ≠ ∞)
    (hev : ∀ x : X, Memℓp (fun i ↦ (B i).evalCLM x) q) (f : X → ℝ) :
    f ∈ (sumRKBS B p q hp hev).toSubmodule ↔
      ∃ g : lp (fun i ↦ B i) p, ∀ x : X, f x = ∑' i, (g i : X → ℝ) x := by
  rw [sumRKBS_toSubmodule, LinearMap.mem_range]
  refine exists_congr fun g ↦ ?_
  rw [funext_iff]
  refine forall_congr' fun x ↦ ?_
  rw [sumRKBSTriple_rkbsMap_apply]
  exact eq_comm

/-- **Norm formula on $\sum_{i \in I}^p \mathcal{B}_i$**:
$\lVert f \rVert_{\sum^p \mathcal{B}_i} = \inf \{ \lVert g \rVert_{\bigoplus^p \mathcal{B}_i} \mid
\mathrm{HasSum}\; g\; f \}$. -/
theorem norm_sumRKBS_eq_sInf_hasSum (hp : p ≠ ∞)
    (hev : ∀ x : X, Memℓp (fun i ↦ (B i).evalCLM x) q) (f : sumRKBS B p q hp hev) :
    ‖f‖ = sInf (norm '' {g : lp (fun i ↦ B i) p | HasSum (fun i ↦ (g i : X → ℝ)) (f : X → ℝ)}) := by
  have h1 : ‖f‖ = sInf (norm '' ((sumRKBSTriple B p q hp hev).rkbsMap ⁻¹' {(f : X → ℝ)})) :=
    (sumRKBSTriple B p q hp hev).norm_eq_sInf f
  have hset : (sumRKBSTriple B p q hp hev).rkbsMap ⁻¹' {(f : X → ℝ)} =
      {g : lp (fun i ↦ B i) p | HasSum (fun i ↦ (g i : X → ℝ)) (f : X → ℝ)} := by
    ext g
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      hasSum_coeFn_iff_rkbsMap_eq B p q hp hev g (f : X → ℝ)]
  rw [h1, hset]

/-- Pointwise `tsum` form of the norm formula on $\sum_{i \in I}^p \mathcal{B}_i$. -/
theorem norm_sumRKBS_eq_sInf_tsum (hp : p ≠ ∞)
    (hev : ∀ x : X, Memℓp (fun i ↦ (B i).evalCLM x) q) (f : sumRKBS B p q hp hev) :
    ‖f‖ = sInf (norm '' {g : lp (fun i ↦ B i) p | ∀ x : X, f x = ∑' i, (g i : X → ℝ) x}) := by
  have h1 : ‖f‖ = sInf (norm '' ((sumRKBSTriple B p q hp hev).rkbsMap ⁻¹' {(f : X → ℝ)})) :=
    (sumRKBSTriple B p q hp hev).norm_eq_sInf f
  have hset : (sumRKBSTriple B p q hp hev).rkbsMap ⁻¹' {(f : X → ℝ)} =
      {g : lp (fun i ↦ B i) p | ∀ x : X, f x = ∑' i, (g i : X → ℝ) x} := by
    ext g
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, funext_iff,
      sumRKBSTriple_rkbsMap_apply, eq_comm]
  rw [h1, hset]

/-- **`p`-th power norm formula on $\sum_{i \in I}^p \mathcal{B}_i$** (`1 ≤ p < ∞`):
$\lVert f \rVert_{\sum^p \mathcal{B}_i}^p = \inf \{ \lVert g \rVert_{\bigoplus^p \mathcal{B}_i}^p
\mid \mathrm{HasSum}\; g\; f \}$. -/
theorem norm_rpow_sumRKBS_eq_sInf_hasSum (hp : p ≠ ∞)
    (hev : ∀ x : X, Memℓp (fun i ↦ (B i).evalCLM x) q) (f : sumRKBS B p q hp hev) :
    ‖f‖ ^ p.toReal =
      sInf ((fun g : lp (fun i ↦ B i) p ↦ ‖g‖ ^ p.toReal) ''
        {g : lp (fun i ↦ B i) p | HasSum (fun i ↦ (g i : X → ℝ)) (f : X → ℝ)}) := by
  have hp₀ : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  have h1 : ‖f‖ ^ p.toReal =
      sInf ((fun g : lp (fun i ↦ B i) p ↦ ‖g‖ ^ p.toReal) ''
        ((sumRKBSTriple B p q hp hev).rkbsMap ⁻¹' {(f : X → ℝ)})) :=
    (sumRKBSTriple B p q hp hev).norm_rpow_eq_sInf hp₀ f
  have hset : (sumRKBSTriple B p q hp hev).rkbsMap ⁻¹' {(f : X → ℝ)} =
      {g : lp (fun i ↦ B i) p | HasSum (fun i ↦ (g i : X → ℝ)) (f : X → ℝ)} := by
    ext g
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      hasSum_coeFn_iff_rkbsMap_eq B p q hp hev g (f : X → ℝ)]
  rw [h1, hset]

/-- Every summand `(B i).toSubmodule` embeds into `(sumRKBS B p q hp hev).toSubmodule`. -/
theorem mem_sumRKBS_of_mem (hp : p ≠ ∞) (hev : ∀ x : X, Memℓp (fun i ↦ (B i).evalCLM x) q)
    (i : ι) {f : X → ℝ} (hf : f ∈ (B i).toSubmodule) :
    f ∈ (sumRKBS B p q hp hev).toSubmodule := by
  classical
  exact ⟨lp.single p i ⟨f, hf⟩, sumRKBSTriple_rkbsMap_single B p q hp hev i ⟨f, hf⟩⟩

/-- Contractive norm bound for the canonical inclusion of `B i` into `sumRKBS B p q hp hev`. -/
theorem norm_sumRKBS_mk_le_of_mem (hp : p ≠ ∞)
    (hev : ∀ x : X, Memℓp (fun i ↦ (B i).evalCLM x) q) (i : ι) (f : B i) :
    ‖(⟨(f : X → ℝ), mem_sumRKBS_of_mem B p q hp hev i f.mem_toSubmodule⟩ :
        sumRKBS B p q hp hev)‖ ≤ ‖f‖ := by
  classical
  let g : lp (fun j ↦ B j) p := lp.single p i f
  have hg : (sumRKBSTriple B p q hp hev).applyCLM g =
      ⟨(f : X → ℝ), mem_sumRKBS_of_mem B p q hp hev i f.mem_toSubmodule⟩ :=
    RKBS.coe_injective _ (sumRKBSTriple_rkbsMap_single B p q hp hev i f)
  calc ‖(⟨(f : X → ℝ), mem_sumRKBS_of_mem B p q hp hev i f.mem_toSubmodule⟩ :
          sumRKBS B p q hp hev)‖
      = ‖(sumRKBSTriple B p q hp hev).applyCLM g‖ := congrArg norm hg.symm
    _ ≤ ‖g‖ := (sumRKBSTriple B p q hp hev).norm_applyCLM_apply_le g
    _ = ‖f‖ := lp.norm_single (E := fun j ↦ B j) (zero_lt_one.trans_le (Fact.out : 1 ≤ p)) i f

end SumConstruction

section OneSumAndFeatureMapBound

/-- Feature map for the `ℓ^1`-sum $\sum_{i \in I} \mathcal{B}_i$ (`p = 1, q = ∞`). -/
def sumFeatureMapOne (B : ι → RKBS X)
    (hev : ∀ x : X, Memℓp (fun i ↦ (B i).evalCLM x) ∞) :
    X → StrongDual ℝ (lp (fun i ↦ B i) 1) :=
  sumFeatureMap B 1 ∞ ENNReal.one_ne_top hev

/-- RKBS triple $(\bigoplus_{i \in I}^1 \mathcal{B}_i, \mathbf{s}, \mathcal{S})$ for the `ℓ^1`-sum
$\sum_{i \in I} \mathcal{B}_i$. -/
def sumRKBSTripleOne (B : ι → RKBS X)
    (hev : ∀ x : X, Memℓp (fun i ↦ (B i).evalCLM x) ∞) :
    RKBSTriple X (lp (fun i ↦ B i) 1) :=
  sumRKBSTriple B 1 ∞ ENNReal.one_ne_top hev

/-- **`ℓ^1`-sum $\sum_{i \in I} \mathcal{B}_i$ of reproducing kernel Banach spaces** (`p = 1,
q = ∞`). -/
def sumRKBSOne (B : ι → RKBS X)
    (hev : ∀ x : X, Memℓp (fun i ↦ (B i).evalCLM x) ∞) : RKBS X :=
  sumRKBS B 1 ∞ ENNReal.one_ne_top hev

theorem sumRKBSOne_def (B : ι → RKBS X)
    (hev : ∀ x : X, Memℓp (fun i ↦ (B i).evalCLM x) ∞) :
    sumRKBSOne B hev = sumRKBS B 1 ∞ ENNReal.one_ne_top hev := by rfl

/-- **Feature-map `Memℓp` sufficiency**: for any family of RKBS triples
`T : ∀ i, RKBSTriple X (Ψ i)` and any exponent `q : ℝ≥0∞`, `(ψ_i(x))_{i ∈ I} ∈ ⨁^q Ψ_i^*` implies
`(ev_x^i)_{i ∈ I} ∈ ⨁^q B_i^*`. -/
theorem memℓp_evalCLM_of_memℓp_featureMap {Ψ : ι → Type w}
    [∀ i, NormedAddCommGroup (Ψ i)] [∀ i, NormedSpace ℝ (Ψ i)] [∀ i, CompleteSpace (Ψ i)]
    (T : ∀ i, RKBSTriple X (Ψ i)) {q : ℝ≥0∞}
    (hψ : ∀ x : X, Memℓp (fun i ↦ (T i).featureMap x) q) (x : X) :
    Memℓp (fun i ↦ (T i).toRKBS.evalCLM x) q :=
  (hψ x).mono' fun i ↦ (T i).norm_evalCLM_le x

/-- Exact `Memℓp` equivalence between `(ev_x^i)` and `(ψ_i(x))` for a family of RKBS triples. -/
@[simp]
theorem memℓp_evalCLM_iff_memℓp_featureMap {Ψ : ι → Type w}
    [∀ i, NormedAddCommGroup (Ψ i)] [∀ i, NormedSpace ℝ (Ψ i)] [∀ i, CompleteSpace (Ψ i)]
    (T : ∀ i, RKBSTriple X (Ψ i)) {q : ℝ≥0∞} (x : X) :
    Memℓp (fun i ↦ (T i).toRKBS.evalCLM x) q ↔ Memℓp (fun i ↦ (T i).featureMap x) q :=
  ⟨fun h ↦ h.mono' fun i ↦ ((T i).norm_evalCLM_eq x).ge,
    fun h ↦ h.mono' fun i ↦ (T i).norm_evalCLM_le x⟩

/-- RKBS triple $(\bigoplus_{i \in I}^p \mathcal{B}_i, \mathbf{s}, \mathcal{S})$ constructed
directly from a family of RKBS triples satisfying `∀ x, Memℓp (fun i ↦ (T i).featureMap x) q`. -/
def sumRKBSTripleOfTriples {Ψ : ι → Type w}
    [∀ i, NormedAddCommGroup (Ψ i)] [∀ i, NormedSpace ℝ (Ψ i)] [∀ i, CompleteSpace (Ψ i)]
    (T : ∀ i, RKBSTriple X (Ψ i)) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞)
    (hψ : ∀ x : X, Memℓp (fun i ↦ (T i).featureMap x) q) :
    RKBSTriple X (lp (fun i ↦ (T i).toRKBS) p) :=
  sumRKBSTriple (fun i ↦ (T i).toRKBS) p q hp (memℓp_evalCLM_of_memℓp_featureMap T hψ)

/-- Infinite `ℓ^p`-sum $\sum_{i \in I}^p \mathcal{B}_i$ constructed directly from a family of RKBS
triples satisfying `∀ x, Memℓp (fun i ↦ (T i).featureMap x) q`. -/
def sumRKBSOfTriples {Ψ : ι → Type w}
    [∀ i, NormedAddCommGroup (Ψ i)] [∀ i, NormedSpace ℝ (Ψ i)] [∀ i, CompleteSpace (Ψ i)]
    (T : ∀ i, RKBSTriple X (Ψ i)) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞)
    (hψ : ∀ x : X, Memℓp (fun i ↦ (T i).featureMap x) q) : RKBS X :=
  sumRKBS (fun i ↦ (T i).toRKBS) p q hp (memℓp_evalCLM_of_memℓp_featureMap T hψ)

end OneSumAndFeatureMapBound

end InfiniteSum

/-! ### 6. Non-Degenerate Infinite `ℓ^2(ℕ)` Tent-Wavelet RKBS Sum on `ℝ` -/

section BenchmarkWitness

/-- Dyadically damped piecewise-linear tent wavelet on `[n, n + 1] ⊂ ℝ` (`n : ℕ`), taking peak
value `2⁻ⁿ` at `n + 1 / 2` and vanishing at `m + 1 / 2` for all `m ≠ n`. -/
def tentMode (n : ℕ) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) ^ n * max 0 (1 - |2 * (x - (n : ℝ)) - 1|)

private theorem abs_tentMode_le (n : ℕ) (x : ℝ) : |tentMode n x| ≤ (1 / 2 : ℝ) ^ n := by
  have hmax_nn : 0 ≤ max 0 (1 - |2 * (x - (n : ℝ)) - 1|) := le_max_left _ _
  have hmax_le : max 0 (1 - |2 * (x - (n : ℝ)) - 1|) ≤ 1 :=
    max_le zero_le_one (sub_le_self 1 (abs_nonneg _))
  have hpow_nn : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
  rw [tentMode, abs_of_nonneg (mul_nonneg hpow_nn hmax_nn)]
  exact mul_le_of_le_one_right hpow_nn hmax_le

private theorem tentMode_apply_midpoint (n m : ℕ) :
    tentMode n ((m : ℝ) + 1 / 2) = if n = m then (1 / 2 : ℝ) ^ n else 0 := by
  rcases eq_or_ne n m with rfl | hnm
  · rw [ite_eq_left rfl, tentMode]
    have h0 : 2 * (((n : ℝ) + 1 / 2) - (n : ℝ)) - 1 = 0 := by ring
    rw [h0, abs_zero, sub_zero, max_eq_right zero_le_one, mul_one]
  · rw [ite_eq_right hnm, tentMode]
    have hdiff : (1 : ℝ) ≤ |(m : ℝ) - (n : ℝ)| := by
      have hne : (m : ℤ) ≠ (n : ℤ) := fun h ↦ hnm (Int.ofNat.inj h.symm)
      have habs_int : (1 : ℤ) ≤ |(m : ℤ) - (n : ℤ)| :=
        Int.add_one_le_iff.2 (abs_pos.2 (sub_ne_zero.2 hne))
      exact_mod_cast habs_int
    have halg : 2 * (((m : ℝ) + 1 / 2) - (n : ℝ)) - 1 = 2 * ((m : ℝ) - (n : ℝ)) := by ring
    have hge : 2 ≤ |2 * (((m : ℝ) + 1 / 2) - (n : ℝ)) - 1| := by
      rw [halg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    have hle0 : 1 - |2 * (((m : ℝ) + 1 / 2) - (n : ℝ)) - 1| ≤ 0 := by linarith
    rw [max_eq_left hle0, mul_zero]

/-- 1-dimensional RKBS triple on `ℝ` generated by the `n`-th tent wavelet `tentMode n`. -/
def tentRKBSTriple (n : ℕ) : RKBSTriple ℝ ℝ :=
  RKBSTriple.ofFeatureMap fun x ↦ tentMode n x • ContinuousLinearMap.id ℝ ℝ

/-- 1-dimensional RKBS on `ℝ` spanned by `tentMode n`. -/
def tentRKBS (n : ℕ) : RKBS ℝ := (tentRKBSTriple n).toRKBS

/-- Square-summability `(ψ_n(x))_{n ∈ ℕ} ∈ ℓ^2(ℕ)` of the tent feature maps at every `x : ℝ`. -/
theorem memℓp_tentRKBSTriple_featureMap (x : ℝ) :
    Memℓp (fun n : ℕ ↦ (tentRKBSTriple n).featureMap x) 2 := by
  have hgeom : Summable (fun n : ℕ ↦ ((1 / 4 : ℝ) ^ n)) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine memℓp_gen (hgeom.of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ ?_)
  have hnorm : ‖(tentRKBSTriple n).featureMap x‖ ≤ (1 / 2 : ℝ) ^ n := by
    change ‖tentMode n x • ContinuousLinearMap.id ℝ ℝ‖ ≤ (1 / 2 : ℝ) ^ n
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le).trans
      (abs_tentMode_le n x)
  calc ‖(tentRKBSTriple n).featureMap x‖ ^ (2 : ℝ≥0∞).toReal
      = ‖(tentRKBSTriple n).featureMap x‖ ^ (2 : ℝ) := by norm_num
    _ ≤ ((1 / 2 : ℝ) ^ n) ^ (2 : ℝ) :=
        Real.rpow_le_rpow (norm_nonneg _) hnorm (by norm_num)
    _ = (1 / 4 : ℝ) ^ n := by rw [Real.rpow_two, sq, ← mul_pow]; norm_num

/-- Non-degenerate infinite `ℓ^2(ℕ)`-sum RKBS $\sum_{n \in \mathbb{N}}^2 \mathcal{B}_n$ of tent
wavelets on `ℝ`. -/
def tentSumRKBS : RKBS ℝ :=
  sumRKBSOfTriples tentRKBSTriple 2 2 ENNReal.ofNat_ne_top memℓp_tentRKBSTriple_featureMap

/-- The sum RKBS map $\mathcal{S}$ of the tent-wavelet family is injective (`ker = ⊥`), witnessing
zero kernel collapse on an infinite index set. -/
theorem ker_sumRKBSTriple_tentRKBS_eq_bot :
    LinearMap.ker
      (sumRKBSTripleOfTriples tentRKBSTriple 2 2 ENNReal.ofNat_ne_top
        memℓp_tentRKBSTriple_featureMap).rkbsMap = ⊥ := by
  ext g
  rw [Submodule.mem_bot]
  refine ⟨fun hg ↦ lp.ext (funext fun m ↦ ?_), ?_⟩
  · obtain ⟨c, hc⟩ := (tentRKBSTriple m).surjective_applyCLM (g m)
    have hzero : (sumRKBSTripleOfTriples tentRKBSTriple 2 2 ENNReal.ofNat_ne_top
        memℓp_tentRKBSTriple_featureMap).rkbsMap g ((m : ℝ) + 1 / 2) = 0 :=
      congrFun hg ((m : ℝ) + 1 / 2)
    rw [sumRKBSTripleOfTriples, sumRKBSTriple_rkbsMap_apply] at hzero
    have hterm : (fun n : ℕ ↦ (g n : ℝ → ℝ) ((m : ℝ) + 1 / 2)) =
        fun n : ℕ ↦ if n = m then c * (1 / 2 : ℝ) ^ m else 0 := by
      funext n
      rcases eq_or_ne n m with rfl | hnm
      · rw [ite_eq_left rfl, ← hc]
        change (tentMode n ((n : ℝ) + 1 / 2) • ContinuousLinearMap.id ℝ ℝ) c =
          c * (1 / 2 : ℝ) ^ n
        rw [tentMode_apply_midpoint, ite_eq_left rfl, smul_apply,
          ContinuousLinearMap.id_apply, smul_eq_mul, mul_comm]
      · obtain ⟨cn, hcn⟩ := (tentRKBSTriple n).surjective_applyCLM (g n)
        rw [ite_eq_right hnm, ← hcn]
        change (tentMode n ((m : ℝ) + 1 / 2) • ContinuousLinearMap.id ℝ ℝ) cn = 0
        rw [tentMode_apply_midpoint, ite_eq_right hnm, zero_smul, zero_apply]
    rw [hterm, tsum_ite_eq] at hzero
    have hc0 : c = 0 := (mul_eq_zero.1 hzero).resolve_right (by positivity)
    rw [← hc, hc0, map_zero]
    rfl
  · rintro rfl
    exact Submodule.zero_mem _

/-- Every individual tent wavelet `tentMode n` belongs to `tentSumRKBS` and is nonzero on `ℝ`. -/
theorem tentMode_mem_tentSumRKBS_and_ne_zero (n : ℕ) :
    tentMode n ∈ tentSumRKBS.toSubmodule ∧ tentMode n ≠ 0 := by
  have hmem_n : tentMode n ∈ (tentRKBS n).toSubmodule := by
    refine ⟨1, ?_⟩
    ext x
    change (tentMode n x • ContinuousLinearMap.id ℝ ℝ) 1 = tentMode n x
    simp
  refine ⟨mem_sumRKBS_of_mem (fun k ↦ tentRKBS k) 2 2 ENNReal.ofNat_ne_top
    (memℓp_evalCLM_of_memℓp_featureMap tentRKBSTriple memℓp_tentRKBSTriple_featureMap) n hmem_n,
    fun h0 ↦ ?_⟩
  have hval := congrFun h0 ((n : ℝ) + 1 / 2)
  rw [tentMode_apply_midpoint, ite_eq_left rfl] at hval
  exact (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ n).ne' hval

end BenchmarkWitness

end Papers.arxiv_2409_18132

end
