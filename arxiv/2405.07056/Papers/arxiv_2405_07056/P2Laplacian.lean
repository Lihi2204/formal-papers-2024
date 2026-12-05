module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piero Deidda, Nicola Segala, Mario Putti,
   "Graph \({p}\)-Laplacian Eigenpairs as Saddle Points of a Family of Spectral Energy
   Functions", arXiv:2405.07056, https://arxiv.org/abs/2405.07056, DOI:
   https://doi.org/10.1137/24m1664769. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07056.FirstEigenpair
public import Mathlib.Data.EReal.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
/-!
# Weighted $[p,2]$-Laplacian Eigenproblem, First Eigenpair, and $C^1$ Sensitivity
Formalizes Section 4 and Appendix of Deidda–Segala–Putti (`arXiv:2405.07056`, `Main.tex`): `[p,2]`
Rayleigh quotient, `\eqref{eq:p2-L-dirichlet}`, Theorem `\label{p2_first_eigen_charact}`, Section
4.3 constrained `[p,2]` equivalence, and Lemma `\label{lemma_1st_p2_eigen_gradient}`.
## Formalization Notes
None.
-/
public section
open SimpleGraph Filter Topology
namespace Papers.arxiv_2405_07056
local notation "nodeProj " B:arg u:arg =>
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : InternalNode B ↦ ℝ) u
/-! ### 1. Weighted $[p,2]$-Rayleigh Quotient, Eigenpair Equation, and Critical Points -/
section P2RayleighAndEigenpairs
variable {V : Type*}
private lemma abs_sq_rpow_half {c q : ℝ} : (c ^ 2) ^ (q / 2) = |c| ^ q := by
  rw [← sq_abs, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg c)]; congr 1; ring
private lemma signedPow_strictMono {p : ℝ} (hp : 1 < p) :
    StrictMono (WeightedGraph.signedPow (p - 1)) := by
  have hβ := sub_pos.mpr hp; intro x y hxy
  have hn {z : ℝ} (hz : z < 0) : WeightedGraph.signedPow (p - 1) z = -((-z) ^ (p - 1)) := by
    rw [← neg_neg z, WeightedGraph.signedPow_neg,
      WeightedGraph.signedPow_of_nonneg hβ (neg_pos.mpr hz).le, neg_neg]
  rcases le_or_gt 0 x with hx | hx
  · rw [WeightedGraph.signedPow_of_nonneg hβ hx,
      WeightedGraph.signedPow_of_nonneg hβ (hx.trans hxy.le)]; exact Real.rpow_lt_rpow hx hxy hβ
  · rcases le_or_gt 0 y with hy | hy
    · rw [hn hx, WeightedGraph.signedPow_of_nonneg hβ hy]
      linarith [Real.rpow_pos_of_pos (neg_pos.mpr hx) (p - 1), Real.rpow_nonneg hy (p - 1)]
    · rw [hn hx, hn hy, neg_lt_neg_iff]; exact Real.rpow_lt_rpow (by linarith) (neg_lt_neg hxy) hβ
private lemma exists_pos_of_nonneg_ne_zero {B : Set V} {ν : InternalNode B → ℝ}
    (hν : IsNonnegNodeWeight B ν) (hν_ne : ν ≠ 0) : ∃ u₀ : InternalNode B, 0 < ν u₀ := by
  by_contra! h
  exact hν_ne (funext fun u ↦ le_antisymm (h u) ((isNonnegNodeWeight_iff B ν).mp hν u))
private lemma walk_prop {G : SimpleGraph V} {B : Set V} (P : InternalNode B → Prop)
    (hs : ∀ {u v}, (G.induce Bᶜ).Adj u v → P u → P v) {a b} (w : (G.induce Bᶜ).Walk a b)
    (ha : P a) : P b := by
  induction w with | nil => exact ha | cons hadj _ ih => exact ih (hs hadj ha)
private lemma eq_of_pLaplacian_le_of_eq [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {B : Set V} {ω : V → V → ℝ} (hω : G.IsPosEdgeWeight ω) {p : ℝ} (hp : 1 < p)
    {h g : InternalNode B → ℝ} (hle : ∀ u, h u ≤ g u) {u v : InternalNode B}
    (huv : (G.induce Bᶜ).Adj u v) (hlap : pLaplacian G B ω p h u ≤ pLaplacian G B ω p g u)
    (hu : h u = g u) : h v = g v := by
  let term (k : InternalNode B → ℝ) (w : V) : ℝ := if G.Adj u.1 w then
    ω u.1 w * WeightedGraph.signedPow (p - 1) (ω u.1 w * (extendZero B k u.1 - extendZero B k w))
    else 0
  have ht (w : V) : term g w ≤ term h w := by
    dsimp only [term]; split_ifs with hadj
    · refine mul_le_mul_of_nonneg_left ((signedPow_strictMono hp).monotone
        (mul_le_mul_of_nonneg_left ?_ (hω.nonneg hadj))) (hω.nonneg hadj)
      have hfw : extendZero B h w ≤ extendZero B g w := by
        by_cases hw : w ∈ B <;> [simp [hw]; simpa [extendZero_apply_notMem _ hw] using hle ⟨w, hw⟩]
      rw [extendZero_apply_coe, extendZero_apply_coe, hu]; linarith
    · exact le_rfl
  have hv := (Finset.sum_eq_sum_iff_of_le fun w _ ↦ ht w).mp
    (le_antisymm (Finset.sum_le_sum fun w _ ↦ ht w) (by simpa only [pLaplacian_def] using hlap))
    v.1 (Finset.mem_univ _)
  have hadj : G.Adj u.1 v.1 := huv; simp only [term, hadj, ite_true, extendZero_apply_coe] at hv
  linarith [mul_left_cancel₀ (hω.pos hadj).ne'
    ((signedPow_strictMono hp).injective (mul_left_cancel₀ (hω.pos hadj).ne' hv))]
/-- Fréchet derivative of `weightedNodeNormSq B ν` on `InternalNode B → ℝ`. -/
theorem hasFDerivAt_weightedNodeNormSq [Fintype V] (B : Set V) [Fintype (InternalNode B)]
    (ν f : InternalNode B → ℝ) : HasFDerivAt (weightedNodeNormSq B ν)
      (∑ u : InternalNode B, (2 * ν u * f u) • nodeProj B u) f := by
  rw [show weightedNodeNormSq B ν = fun g ↦ ∑ u, ν u * ((nodeProj B u) g) ^ 2 by
    ext g; rw [weightedNodeNormSq_eq_sum]; rfl]
  refine (HasFDerivAt.fun_sum fun u _ ↦ ((hasDerivAt_pow 2 (f u)).comp_hasFDerivAt f
    (nodeProj B u).hasFDerivAt).const_mul (ν u)).congr_fderiv ?_
  ext h; simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
section ExplicitGraph
variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set V) (ω : V → V → ℝ) (p : ℝ)
/-- Weighted $[p,2]$-Rayleigh quotient `‖∇ f‖_p^p / ‖f‖_{2,ν}^p` (`Main.tex:870-888`). -/
noncomputable def p2Rayleigh (ν f : InternalNode B → ℝ) : ℝ :=
  gradLpNormPow G B ω p f / (weightedNodeNormSq B ν f) ^ (p / 2)
lemma p2Rayleigh_def (ν f : InternalNode B → ℝ) :
    p2Rayleigh G B ω p ν f = gradLpNormPow G B ω p f / (weightedNodeNormSq B ν f) ^ (p / 2) := by
  rfl
lemma p2Rayleigh_nonneg {ν : InternalNode B → ℝ} (hν : IsNonnegNodeWeight B ν)
    (f : InternalNode B → ℝ) : 0 ≤ p2Rayleigh G B ω p ν f :=
  div_nonneg (gradLpNormPow_nonneg G B ω p f) (Real.rpow_nonneg (weightedNodeNormSq_nonneg hν f) _)
@[simp] lemma p2Rayleigh_neg (ν f : InternalNode B → ℝ) :
    p2Rayleigh G B ω p ν (-f) = p2Rayleigh G B ω p ν f := by simp [p2Rayleigh_def]
lemma p2Rayleigh_smul {ν : InternalNode B → ℝ} (hν : IsNonnegNodeWeight B ν) {c : ℝ} (hc : c ≠ 0)
    (f : InternalNode B → ℝ) : p2Rayleigh G B ω p ν (c • f) = p2Rayleigh G B ω p ν f := by
  rw [p2Rayleigh_def, p2Rayleigh_def, gradLpNormPow_smul, weightedNodeNormSq_smul,
    Real.mul_rpow (sq_nonneg c) (weightedNodeNormSq_nonneg hν f), abs_sq_rpow_half,
    mul_div_mul_left _ _ (Real.rpow_pos_of_pos (abs_pos.mpr hc) p).ne']
/-- Extended-real $[p,2]$-Rayleigh quotient (`Main.tex:868, 1871-1873`). -/
noncomputable def p2RayleighEReal (ν f : InternalNode B → ℝ) : EReal := by
  classical exact if weightedNodeNormSq B ν f = 0 then
    (if gradLpNormPow G B ω p f = 0 then 0 else ⊤) else (p2Rayleigh G B ω p ν f : EReal)
lemma p2RayleighEReal_def (ν f : InternalNode B → ℝ) : p2RayleighEReal G B ω p ν f = by
    classical exact if weightedNodeNormSq B ν f = 0 then
      (if gradLpNormPow G B ω p f = 0 then 0 else ⊤) else (p2Rayleigh G B ω p ν f : EReal) := by rfl
lemma p2RayleighEReal_eq_coe {ν f : InternalNode B → ℝ} (hf : weightedNodeNormSq B ν f ≠ 0) :
    p2RayleighEReal G B ω p ν f = (p2Rayleigh G B ω p ν f : EReal) := by
  classical simp [p2RayleighEReal_def, hf]
/-- Weighted $[p,2]$-Laplacian eigenpair predicate (`\eqref{eq:p2-L-dirichlet}`, `Main.tex:892`). -/
def IsP2LaplacianEigenpair (ν : InternalNode B → ℝ) (lam : ℝ) (f : InternalNode B → ℝ) : Prop :=
  0 < weightedNodeNormSq B ν f ∧ ∀ u : InternalNode B,
    pLaplacian G B ω p f u = lam * ν u * (weightedNodeNormSq B ν f) ^ ((p - 2) / 2) * f u
lemma isP2LaplacianEigenpair_def (ν : InternalNode B → ℝ) (lam : ℝ) (f : InternalNode B → ℝ) :
    IsP2LaplacianEigenpair G B ω p ν lam f = (0 < weightedNodeNormSq B ν f ∧ ∀ u,
      pLaplacian G B ω p f u = lam * ν u * (weightedNodeNormSq B ν f) ^ ((p - 2) / 2) * f u) := by
  rfl
@[simp, grind =] lemma isP2LaplacianEigenpair_iff (ν : InternalNode B → ℝ) (lam : ℝ)
    (f : InternalNode B → ℝ) : IsP2LaplacianEigenpair G B ω p ν lam f ↔
      0 < weightedNodeNormSq B ν f ∧ ∀ u,
        pLaplacian G B ω p f u = lam * ν u * (weightedNodeNormSq B ν f) ^ ((p - 2) / 2) * f u := by
  rfl
end ExplicitGraph
section RayleighCalculus
variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set V)
lemma p2Rayleigh_abs_le {ω : V → V → ℝ} (hω : G.IsPosEdgeWeight ω) {p : ℝ} (hp : 0 ≤ p)
    {ν : InternalNode B → ℝ} (hν : IsNonnegNodeWeight B ν) (f : InternalNode B → ℝ) :
    p2Rayleigh G B ω p ν (fun u ↦ |f u|) ≤ p2Rayleigh G B ω p ν f := by
  rw [p2Rayleigh_def, p2Rayleigh_def, weightedNodeNormSq_abs]
  exact div_le_div_of_nonneg_right (gradLpNormPow_abs_le G B hω hp f)
    (Real.rpow_nonneg (weightedNodeNormSq_nonneg hν f) _)
/-- Explicit Fréchet derivative of `p2Rayleigh G B ω p ν` at any `f` with `0 < ‖f‖_{2,ν}^2`. -/
theorem hasFDerivAt_p2Rayleigh [Fintype (InternalNode B)] {ω : V → V → ℝ}
    (hω : ∀ x y, ω x y = ω y x) {p : ℝ} (hp : 1 < p) (ν : InternalNode B → ℝ)
    {f : InternalNode B → ℝ} (hf : 0 < weightedNodeNormSq B ν f) :
    HasFDerivAt (p2Rayleigh G B ω p ν)
      (∑ u : InternalNode B, (p * (weightedNodeNormSq B ν f) ^ (-(p / 2)) *
        (pLaplacian G B ω p f u -
          p2Rayleigh G B ω p ν f * ν u * (weightedNodeNormSq B ν f) ^ ((p - 2) / 2) * f u)) •
        nodeProj B u) f := by
  let S := weightedNodeNormSq B ν
  have ho : ∀ᶠ g in 𝓝 f, 0 < S g := (isOpen_lt continuous_const (continuous_iff_continuousAt.mpr
    fun g ↦ (hasFDerivAt_weightedNodeNormSq B ν g).continuousAt)).mem_nhds hf
  refine (((hasFDerivAt_gradLpNormPow G B hω hp f).fun_mul
    ((Real.hasDerivAt_rpow_const (p := -(p / 2)) (Or.inl hf.ne')).comp_hasFDerivAt f
      (hasFDerivAt_weightedNodeNormSq B ν f))).congr_of_eventuallyEq (ho.mono fun g hg ↦ by
        simp [p2Rayleigh_def, div_eq_mul_inv, S, Real.rpow_neg hg.le])).congr_fderiv ?_
  ext h; simp only [add_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Function.comp_apply, p2Rayleigh_def]
  rw [show S f ^ (-(p / 2) - 1) = S f ^ (-(p / 2)) * (S f)⁻¹ by
      rw [sub_eq_add_neg, Real.rpow_add hf, Real.rpow_neg_one],
    show S f ^ ((p - 2) / 2) = S f ^ (p / 2) * (S f)⁻¹ by
      rw [show (p - 2) / 2 = p / 2 + (-1) by ring, Real.rpow_add hf, Real.rpow_neg_one]]
  simp only [Finset.mul_sum]; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_; have hne := (Real.rpow_pos_of_pos hf (p / 2)).ne'
  dsimp only [S] at hne ⊢; rw [Real.rpow_neg hf.le]; field_simp [hne]; ring
/-- Critical points of `p2Rayleigh` on `{f | 0 < ‖f‖_{2,ν}^2}` match $[p,2]$-eigenpairs. -/
theorem p2Rayleigh_critical_iff_isP2LaplacianEigenpair {ω : V → V → ℝ} (hω : ∀ x y, ω x y = ω y x)
    {p : ℝ} (hp : 1 < p) (ν : InternalNode B → ℝ) {f : InternalNode B → ℝ}
    (hf : 0 < weightedNodeNormSq B ν f) :
    HasFDerivAt (p2Rayleigh G B ω p ν) (0 : (InternalNode B → ℝ) →L[ℝ] ℝ) f ↔
      IsP2LaplacianEigenpair G B ω p ν (p2Rayleigh G B ω p ν f) f := by
  classical
  refine ⟨fun h0 ↦ ⟨hf, fun u ↦ ?_⟩, fun heig ↦ ?_⟩
  · have hv := congrArg (fun L : (InternalNode B → ℝ) →L[ℝ] ℝ ↦ L (Pi.single u 1))
      ((hasFDerivAt_p2Rayleigh G B hω hp ν hf).unique h0)
    simp only [smul_apply, zero_apply, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_eq_zero, (zero_lt_one.trans hp).ne',
      (Real.rpow_pos_of_pos hf _).ne', or_self, false_or] at hv; exact sub_eq_zero.mp hv
  · refine (hasFDerivAt_p2Rayleigh G B hω hp ν hf).congr_fderiv ?_; ext h
    simp only [smul_apply, zero_apply, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    exact Finset.sum_eq_zero fun u _ ↦ by rw [heig.2 u]; ring
end RayleighCalculus
section ImplicitGraph
variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {B : Set V}
  {ω : V → V → ℝ} {p : ℝ} {ν : InternalNode B → ℝ} {lam : ℝ} {f : InternalNode B → ℝ}
/-- Joint kernel triviality (`Main.tex:1871-1873`): `‖∇ f‖_p^p = 0 ∧ ‖f‖_{2,ν}^2 = 0 ↔ f = 0`. -/
theorem gradLpNormPow_and_weightedNodeNormSq_eq_zero_iff (hω : G.IsPosEdgeWeight ω)
    (hconn : IsDirichletConnected G B) (hν : IsNonnegNodeWeight B ν) (hν_ne : ν ≠ 0) (hp : 0 < p) :
    gradLpNormPow G B ω p f = 0 ∧ weightedNodeNormSq B ν f = 0 ↔ f = 0 := by
  classical
  refine ⟨fun ⟨hg, hn⟩ ↦ ?_,
    fun h0 ↦ h0 ▸ ⟨gradLpNormPow_zero G B ω hp.ne', weightedNodeNormSq_zero B ν⟩⟩
  obtain ⟨u₀, hu₀⟩ := exists_pos_of_nonneg_ne_zero hν hν_ne
  rw [weightedNodeNormSq_eq_sum, Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
    mul_nonneg ((isNonnegNodeWeight_iff B ν).mp hν u) (sq_nonneg _)] at hn
  rw [gradLpNormPow_def, Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦
    Real.rpow_nonneg (edgeGradAbs_nonneg G B ω f e) p] at hg
  ext u; obtain ⟨w⟩ := hconn.reachable u₀ u
  refine walk_prop (fun z ↦ f z = 0) (fun {x y} hxy hx ↦ ?_) w
    (sq_eq_zero_iff.mp ((mul_eq_zero.mp (hn u₀ (Finset.mem_univ u₀))).resolve_left hu₀.ne'))
  have hadj : G.Adj x.1 y.1 := hxy
  have hm := hg ⟨s(x.1, y.1), G.mem_edgeSet.mpr hadj⟩ (Finset.mem_univ _)
  rw [Real.rpow_eq_zero (edgeGradAbs_nonneg G B ω f _) hp.ne', edgeGradAbs_mk_of_pos G B hω f hadj,
    mul_eq_zero, abs_eq_zero, extendZero_apply_coe, extendZero_apply_coe] at hm
  linarith [hm.resolve_left (hω.pos hadj).ne']
lemma IsP2LaplacianEigenpair.pos_weightedNodeNormSq
    (hf : IsP2LaplacianEigenpair G B ω p ν lam f) : 0 < weightedNodeNormSq B ν f := hf.1
lemma IsP2LaplacianEigenpair.eq (hf : IsP2LaplacianEigenpair G B ω p ν lam f) (u : InternalNode B) :
    pLaplacian G B ω p f u = lam * ν u * (weightedNodeNormSq B ν f) ^ ((p - 2) / 2) * f u := hf.2 u
lemma IsP2LaplacianEigenpair.ne_zero (hf : IsP2LaplacianEigenpair G B ω p ν lam f) : f ≠ 0 :=
  fun h0 ↦ by have := hf.pos_weightedNodeNormSq; rw [h0, weightedNodeNormSq_zero] at this; linarith
lemma IsP2LaplacianEigenpair.smul (hf : IsP2LaplacianEigenpair G B ω p ν lam f) {c : ℝ}
    (hc : c ≠ 0) : IsP2LaplacianEigenpair G B ω p ν lam (c • f) := by
  have hS := hf.pos_weightedNodeNormSq
  refine ⟨by rw [weightedNodeNormSq_smul]; exact mul_pos (sq_pos_of_ne_zero hc) hS, fun u ↦ ?_⟩
  rw [pLaplacian_smul, hf.eq u, weightedNodeNormSq_smul, Real.mul_rpow (sq_nonneg c) hS.le,
    abs_sq_rpow_half, Pi.smul_apply, smul_eq_mul, WeightedGraph.signedPow_def]; ring_nf
lemma IsP2LaplacianEigenpair.neg (hf : IsP2LaplacianEigenpair G B ω p ν lam f) :
    IsP2LaplacianEigenpair G B ω p ν lam (-f) := by simpa using hf.smul (c := -1) (by norm_num)
/-- Automatic nondegeneracy (`0 < ‖f‖_{2,ν}^2`) for `f ≠ 0` solving `\eqref{eq:p2-L-dirichlet}`. -/
theorem IsP2LaplacianEigenpair.of_ne_zero (hω : G.IsPosEdgeWeight ω)
    (hconn : IsDirichletConnected G B) (hp : 2 < p) (hν : IsNonnegNodeWeight B ν) (hν_ne : ν ≠ 0)
    (hf_ne : f ≠ 0) (heq : ∀ u : InternalNode B,
      pLaplacian G B ω p f u = lam * ν u * (weightedNodeNormSq B ν f) ^ ((p - 2) / 2) * f u) :
    IsP2LaplacianEigenpair G B ω p ν lam f := by
  classical
  refine ⟨lt_of_le_of_ne (weightedNodeNormSq_nonneg hν f) fun hS0 ↦ hf_ne
    ((gradLpNormPow_and_weightedNodeNormSq_eq_zero_iff (p := p) hω hconn hν hν_ne (by linarith)).mp
      ⟨?_, hS0.symm⟩), heq⟩
  rw [← dotProduct_pLaplacian_eq_gradLpNormPow G B hω.symm (by linarith) f,
    show pLaplacian G B ω p f = 0 by
      ext u; rw [heq u, ← hS0, Real.zero_rpow (by linarith), Pi.zero_apply]; ring, dotProduct_zero]
/-- Every $[p,2]$-Laplacian eigenpair `(lam, f)` satisfies `p2Rayleigh G B ω p ν f = lam`. -/
theorem IsP2LaplacianEigenpair.p2Rayleigh_eq (hω : ∀ x y, ω x y = ω y x) (hp : 0 < p)
    (hf : IsP2LaplacianEigenpair G B ω p ν lam f) : p2Rayleigh G B ω p ν f = lam := by
  classical
  have hS := hf.pos_weightedNodeNormSq
  rw [p2Rayleigh_def, ← dotProduct_pLaplacian_eq_gradLpNormPow G B hω hp f,
    show f ⬝ᵥ pLaplacian G B ω p f = ∑ u, lam * (weightedNodeNormSq B ν f) ^ ((p - 2) / 2) *
      (ν u * f u ^ 2) from Finset.sum_congr rfl fun u _ ↦ by rw [hf.eq u]; ring,
    ← Finset.mul_sum, ← weightedNodeNormSq_eq_sum, mul_assoc, ← Real.rpow_add_one hS.ne',
    show (p - 2) / 2 + 1 = p / 2 by ring, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hS _).ne']
/-- Every $[p,2]$-Laplacian eigenvalue is nonnegative for symmetric `ω`, `0 < p`, `ν ≥ 0`. -/
theorem IsP2LaplacianEigenpair.eigenvalue_nonneg (hω : ∀ x y, ω x y = ω y x) (hp : 0 < p)
    (hν : IsNonnegNodeWeight B ν) (hf : IsP2LaplacianEigenpair G B ω p ν lam f) : 0 ≤ lam :=
  hf.p2Rayleigh_eq hω hp ▸ p2Rayleigh_nonneg G B ω p hν f
end ImplicitGraph
end P2RayleighAndEigenpairs
/-! ### 2. Characterization of the First $[p,2]$-Laplacian Eigenpair -/
section FirstP2Eigenpair
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set V)
private lemma continuous_weightedNodeNormSq_uncurry :
    Continuous (fun q : (InternalNode B → ℝ) × (InternalNode B → ℝ) ↦
      weightedNodeNormSq B q.1 q.2) := by classical simp_rw [weightedNodeNormSq_eq_sum]; fun_prop
private noncomputable def walkWeightBound {G : SimpleGraph V} {B : Set V} (ω : V → V → ℝ)
    (p R : ℝ) : {a b : InternalNode B} → (G.induce Bᶜ).Walk a b → ℝ
  | _, _, .nil => 0
  | x, _, .cons (v := y) _ rest => R ^ (1 / p) / ω x.1 y.1 + walkWeightBound ω p R rest
/-- Two-norm and Jensen discrete gradient inequality (`Main.tex:1910-1960`). -/
theorem p2_hypotenuse_gradLpNormPow_le (ω : V → V → ℝ) {p : ℝ} (hp : 2 ≤ p)
    (f₁ f₂ : InternalNode B → ℝ) :
    gradLpNormPow G B ω p (fun u ↦ Real.sqrt ((f₁ u) ^ 2 + (f₂ u) ^ 2)) ≤
      (2 : ℝ) ^ ((p - 2) / 2) * (gradLpNormPow G B ω p f₁ + gradLpNormPow G B ω p f₂) := by
  let g (u : InternalNode B) : ℝ := Real.sqrt ((f₁ u) ^ 2 + (f₂ u) ^ 2)
  have hext (v : V) : extendZero B g v =
      Real.sqrt ((extendZero B f₁ v) ^ 2 + (extendZero B f₂ v) ^ 2) := by
    by_cases hv : v ∈ B <;> simp [g, hv]
  have hjen (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      (u + v) ^ (p / 2) ≤ (2 : ℝ) ^ ((p - 2) / 2) * (u ^ (p / 2) + v ^ (p / 2)) := by
    have hc := (convexOn_rpow (by linarith : 1 ≤ p / 2)).2 hu hv (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num); simp only [smul_eq_mul] at hc
    rw [show (1 / 2 : ℝ) * u + 1 / 2 * v = (u + v) / 2 by ring, Real.div_rpow (add_nonneg hu hv)
      (by norm_num), div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)] at hc
    exact hc.trans_eq (by rw [show (2 : ℝ) ^ (p / 2) = (2 : ℝ) ^ ((p - 2) / 2) * 2 by
      rw [← Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]; ring_nf]; ring)
  rw [gradLpNormPow_def, gradLpNormPow_def, gradLpNormPow_def, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun ⟨s, _⟩ _ ↦ ?_; induction s using Sym2.ind with | _ x y =>
    simp only [edgeGradAbs_def, Sym2.lift_mk, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    rw [← mul_add, mul_left_comm]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h2 := hjen _ _ (sq_nonneg (extendZero B f₁ y - extendZero B f₁ x))
      (sq_nonneg (extendZero B f₂ y - extendZero B f₂ x))
    rw [abs_sq_rpow_half, abs_sq_rpow_half] at h2; refine le_trans ?_ h2; rw [hext y, hext x]
    have htri : |Real.sqrt (extendZero B f₁ y ^ 2 + extendZero B f₂ y ^ 2) -
        Real.sqrt (extendZero B f₁ x ^ 2 + extendZero B f₂ x ^ 2)| ≤
        Real.sqrt ((extendZero B f₁ y - extendZero B f₁ x) ^ 2 +
          (extendZero B f₂ y - extendZero B f₂ x) ^ 2) := by
      simpa [EuclideanSpace.norm_eq, Fin.sum_univ_two] using abs_norm_sub_norm_le
        (WithLp.toLp 2 ![extendZero B f₁ y, extendZero B f₂ y])
        (WithLp.toLp 2 ![extendZero B f₁ x, extendZero B f₂ x])
    exact (Real.rpow_le_rpow (abs_nonneg _) htri (by linarith)).trans_eq
      (by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), one_div_mul_eq_div])
/-- Canonical first $[p,2]$-Laplacian eigenvalue `λ_{[p,2,ν],1}`. -/
noncomputable def firstP2Eigenvalue (ω : V → V → ℝ) (p : ℝ) (ν : InternalNode B → ℝ) : ℝ :=
  sInf (p2Rayleigh G B ω p ν '' {g : InternalNode B → ℝ | 0 < weightedNodeNormSq B ν g})
lemma firstP2Eigenvalue_def (ω : V → V → ℝ) (p : ℝ) (ν : InternalNode B → ℝ) :
    firstP2Eigenvalue G B ω p ν =
      sInf (p2Rayleigh G B ω p ν '' {g : InternalNode B → ℝ | 0 < weightedNodeNormSq B ν g}) := by
  rfl
section Connected
variable {ω : V → V → ℝ} (hω : G.IsPosEdgeWeight ω) (hconn : IsDirichletConnected G B)
include hω hconn
private lemma exists_walk_ball_bound [Fintype (InternalNode B)] {p R : ℝ} (hp : 0 < p) (hR : 0 ≤ R)
    (u₀ : InternalNode B) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ M : ℝ, 0 < M ∧ ∀ {ν g : InternalNode B → ℝ}, IsNonnegNodeWeight B ν → c₀ ≤ ν u₀ →
      weightedNodeNormSq B ν g = 1 → gradLpNormPow G B ω p g ≤ R →
      g ∈ Metric.closedBall (0 : InternalNode B → ℝ) M := by
  have hwb_nn {a b} (w : (G.induce Bᶜ).Walk a b) : 0 ≤ walkWeightBound ω p R w := by
    induction w with
    | nil => exact le_rfl
    | cons h _ ih => exact add_nonneg (div_nonneg (Real.rpow_nonneg hR _) (hω.nonneg h)) ih
  let wu (u : InternalNode B) := (hconn.reachable u₀ u).some
  let M : ℝ := 1 + Real.sqrt c₀⁻¹ + ∑ u : InternalNode B, walkWeightBound ω p R (wu u)
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (by
    have := Finset.sum_nonneg (s := (Finset.univ : Finset (InternalNode B))) fun u _ ↦ hwb_nn (wu u)
    linarith [Real.sqrt_nonneg c₀⁻¹])
  refine ⟨M, hM, fun {ν g} hν hνu0 hgn hgg ↦ ?_⟩
  have hwb_le {a b} (w : (G.induce Bᶜ).Walk a b) : |g a - g b| ≤ walkWeightBound ω p R w := by
    induction w with
    | nil => simp [walkWeightBound]
    | @cons x y _ hadj _ ih =>
        have hG : G.Adj x.1 y.1 := hadj
        have ht := (Finset.single_le_sum (fun e _ ↦ Real.rpow_nonneg
          (edgeGradAbs_nonneg G B ω g e) p) (Finset.mem_univ ⟨s(x.1, y.1), G.mem_edgeSet.mpr hG⟩)
          ).trans (gradLpNormPow_def G B ω p g ▸ hgg)
        rw [edgeGradAbs_mk_of_pos G B hω g hG, extendZero_apply_coe, extendZero_apply_coe] at ht
        have hp' := Real.rpow_le_rpow (Real.rpow_nonneg
          (mul_nonneg (hω.nonneg hG) (abs_nonneg _)) p) ht (one_div_nonneg.mpr hp.le)
        rw [← Real.rpow_mul (mul_nonneg (hω.nonneg hG) (abs_nonneg _)), mul_one_div_cancel hp.ne',
          Real.rpow_one] at hp'
        exact (abs_sub_le _ _ _).trans (add_le_add ((le_div_iff₀' (hω.pos hG)).mpr hp') ih)
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hM.le]; intro u
  have hgu0 : |g u₀| ≤ Real.sqrt c₀⁻¹ := by
    rw [← Real.sqrt_sq_eq_abs]; refine Real.sqrt_le_sqrt ?_; rw [← one_div, le_div_iff₀' hc₀, ← hgn,
      weightedNodeNormSq_eq_sum]
    exact (mul_le_mul_of_nonneg_right hνu0 (sq_nonneg _)).trans (Finset.single_le_sum (fun v _ ↦
      mul_nonneg ((isNonnegNodeWeight_iff B ν).mp hν v) (sq_nonneg _)) (Finset.mem_univ u₀))
  have := Finset.single_le_sum (fun v _ ↦ hwb_nn (wu v)) (Finset.mem_univ u)
  rw [Real.norm_eq_abs]; linarith [hwb_le (wu u),
    show |g u| ≤ |g u₀| + |g u₀ - g u| by simpa using abs_sub (g u₀) (g u₀ - g u)]
private lemma pos_p2Eigenpair_of_global_min {p : ℝ} (hp : 1 < p) {ν f : InternalNode B → ℝ}
    (hf_pos : 0 < weightedNodeNormSq B ν f) (hf_nn : ∀ u, 0 ≤ f u)
    (hf_min : ∀ g : InternalNode B → ℝ, 0 < weightedNodeNormSq B ν g →
      p2Rayleigh G B ω p ν f ≤ p2Rayleigh G B ω p ν g) :
    IsP2LaplacianEigenpair G B ω p ν (p2Rayleigh G B ω p ν f) f ∧ ∀ u, 0 < f u := by
  classical
  have hfd := hasFDerivAt_p2Rayleigh G B hω.symm hp ν hf_pos
  have heig := (p2Rayleigh_critical_iff_isP2LaplacianEigenpair G B hω.symm hp ν hf_pos).mp
    ((IsLocalMin.hasFDerivAt_eq_zero (Filter.Eventually.mono ((isOpen_lt continuous_const
      ((continuous_weightedNodeNormSq_uncurry B).comp
        (continuous_const.prodMk continuous_id))).mem_nhds hf_pos) hf_min) hfd) ▸ hfd)
  refine ⟨heig, ?_⟩; by_contra! hnot; obtain ⟨u₀, hu₀⟩ := hnot
  apply heig.ne_zero; ext u; obtain ⟨w⟩ := hconn.reachable u₀ u
  exact (walk_prop (fun z ↦ (0 : InternalNode B → ℝ) z = f z) (fun {a b} hab ha ↦
    eq_of_pLaplacian_le_of_eq hω hp (h := 0) hf_nn hab (by
      have h0 : pLaplacian G B ω p 0 a = 0 := by simp [pLaplacian_def, WeightedGraph.signedPow_zero]
      rw [h0, heig.eq a, ← ha]; simp) ha) w (le_antisymm hu₀ (hf_nn u₀)).symm).symm
/-- Existence of a unit-`‖·‖_{2,ν}` first $[p,2]$-Laplacian eigenpair (`Main.tex:908-910`). -/
theorem exists_first_p2LaplacianEigenpair {p : ℝ} (hp : 1 < p) {ν : InternalNode B → ℝ}
    (hν : IsNonnegNodeWeight B ν) (hν_ne : ν ≠ 0) :
    ∃ (lam₁ : ℝ) (f₁ : InternalNode B → ℝ),
      IsP2LaplacianEigenpair G B ω p ν lam₁ f₁ ∧ (∀ u : InternalNode B, 0 < f₁ u) ∧
      weightedNodeNormSq B ν f₁ = 1 ∧
      (∀ g : InternalNode B → ℝ, 0 < weightedNodeNormSq B ν g → lam₁ ≤ p2Rayleigh G B ω p ν g) ∧
      p2Rayleigh G B ω p ν f₁ = lam₁ := by
  classical
  have hp0 := zero_lt_one.trans hp; obtain ⟨u₀, hu₀⟩ := exists_pos_of_nonneg_ne_zero hν hν_ne
  have hunit (g : InternalNode B → ℝ) (hg : 0 < weightedNodeNormSq B ν g) :
      weightedNodeNormSq B ν (((weightedNodeNormSq B ν g) ^ (-(1 / 2 : ℝ))) • g) = 1 := by
    rw [weightedNodeNormSq_smul, ← Real.rpow_two, ← Real.rpow_mul hg.le,
      show -(1 / 2 : ℝ) * 2 = -1 by ring, Real.rpow_neg_one, inv_mul_cancel₀ hg.ne']
  let g₀ : InternalNode B → ℝ := ((weightedNodeNormSq B ν 1) ^ (-(1 / 2 : ℝ))) • 1
  have hg₀_norm : weightedNodeNormSq B ν g₀ = 1 := hunit 1 (by
    rw [weightedNodeNormSq_eq_sum]; exact lt_of_lt_of_le (by simpa using hu₀)
      (Finset.single_le_sum (fun u _ ↦ mul_nonneg ((isNonnegNodeWeight_iff B ν).mp hν u)
        (sq_nonneg _)) (Finset.mem_univ u₀)))
  let R₀ : ℝ := p2Rayleigh G B ω p ν g₀
  obtain ⟨M, _, hM⟩ := exists_walk_ball_bound G B hω hconn hp0
    (p2Rayleigh_nonneg G B ω p hν g₀) u₀ hu₀
  have hgc : Continuous (gradLpNormPow G B ω p) := continuous_iff_continuousAt.mpr fun g ↦
    (hasFDerivAt_gradLpNormPow G B hω.symm hp g).continuousAt
  obtain ⟨f₀, hf₀_mem, hf₀_min⟩ := ((isCompact_closedBall (0 : InternalNode B → ℝ) M
    ).of_isClosed_subset ((isClosed_singleton.preimage ((continuous_weightedNodeNormSq_uncurry B
      ).comp (continuous_const.prodMk continuous_id))).inter (isClosed_Iic.preimage hgc))
      (fun _ ⟨hgn, hgg⟩ ↦ hM hν le_rfl hgn hgg)).exists_isMinOn
    ⟨g₀, hg₀_norm, by simp [p2Rayleigh_def, hg₀_norm]⟩ hgc.continuousOn
  let f₁ (u : InternalNode B) : ℝ := |f₀ u|
  have hf₁_norm : weightedNodeNormSq B ν f₁ = 1 := (weightedNodeNormSq_abs B ν f₀).trans hf₀_mem.1
  have hf₁_min (g : InternalNode B → ℝ) (hgn : 0 < weightedNodeNormSq B ν g) :
      p2Rayleigh G B ω p ν f₁ ≤ p2Rayleigh G B ω p ν g := by
    let c : ℝ := (weightedNodeNormSq B ν g) ^ (-(1 / 2 : ℝ))
    rw [← p2Rayleigh_smul G B ω p hν (Real.rpow_pos_of_pos hgn _).ne' g, p2Rayleigh_def,
      p2Rayleigh_def, hf₁_norm, hunit g hgn, Real.one_rpow, div_one, div_one]
    exact (gradLpNormPow_abs_le G B hω hp0.le f₀).trans (if hle : gradLpNormPow G B ω p (c • g) ≤ R₀
      then hf₀_min ⟨hunit g hgn, hle⟩ else hf₀_mem.2.trans (not_le.mp hle).le)
  obtain ⟨hf₁_eig, hf₁_pos⟩ := pos_p2Eigenpair_of_global_min G B hω hconn (p := p) hp
    (by linarith) (fun u ↦ abs_nonneg (f₀ u)) hf₁_min
  exact ⟨p2Rayleigh G B ω p ν f₁, f₁, hf₁_eig, hf₁_pos, hf₁_norm, hf₁_min, rfl⟩
/-- Uniqueness of strictly positive $[p,2]$-Laplacian eigenpairs for `2 ≤ p` (`Main.tex:908`). -/
theorem eq_and_exists_pos_smul_of_pos_isP2LaplacianEigenpair {p : ℝ} (hp : 2 ≤ p)
    {ν : InternalNode B → ℝ} (hν : IsNonnegNodeWeight B ν) {lam₁ lam₂ : ℝ}
    {f₁ f₂ : InternalNode B → ℝ} (hf₁ : IsP2LaplacianEigenpair G B ω p ν lam₁ f₁)
    (hf₁_pos : ∀ u : InternalNode B, 0 < f₁ u) (hf₂ : IsP2LaplacianEigenpair G B ω p ν lam₂ f₂)
    (hf₂_pos : ∀ u : InternalNode B, 0 < f₂ u) : lam₂ = lam₁ ∧ ∃ c : ℝ, 0 < c ∧ f₂ = c • f₁ := by
  classical
  have hp0 : 0 < p := by linarith
  suffices hle : ∀ {l₁ l₂ : ℝ} {g₁ g₂ : InternalNode B → ℝ},
      IsP2LaplacianEigenpair G B ω p ν l₁ g₁ → (∀ u, 0 < g₁ u) →
      IsP2LaplacianEigenpair G B ω p ν l₂ g₂ → (∀ u, 0 < g₂ u) →
      l₁ ≤ l₂ → ∃ c : ℝ, 0 < c ∧ g₂ = c • g₁ by
    rcases le_total lam₁ lam₂ with h12 | h21
    · obtain ⟨c, hc, rfl⟩ := hle hf₁ hf₁_pos hf₂ hf₂_pos h12
      exact ⟨by rw [← hf₂.p2Rayleigh_eq hω.symm hp0, p2Rayleigh_smul G B ω p hν hc.ne',
        hf₁.p2Rayleigh_eq hω.symm hp0], c, hc, rfl⟩
    · obtain ⟨c, hc, rfl⟩ := hle hf₂ hf₂_pos hf₁ hf₁_pos h21
      refine ⟨by rw [← hf₁.p2Rayleigh_eq hω.symm hp0, p2Rayleigh_smul G B ω p hν hc.ne',
        hf₂.p2Rayleigh_eq hω.symm hp0], c⁻¹, inv_pos.mpr hc, ?_⟩; ext u; simp [hc.ne']
  intro l₁ l₂ g₁ g₂ hg₁ hg₁_pos hg₂ hg₂_pos hl12
  obtain ⟨u_min, _, hu_min⟩ := Finset.exists_min_image Finset.univ (fun u ↦ g₂ u / g₁ u)
    (let ⟨u₀⟩ := hconn.nonempty; ⟨u₀, Finset.mem_univ u₀⟩)
  let t : ℝ := g₂ u_min / g₁ u_min; have ht_pos : 0 < t := div_pos (hg₂_pos u_min) (hg₁_pos u_min)
  let h : InternalNode B → ℝ := t • g₁; have hh_pos (u) : 0 < h u := mul_pos ht_pos (hg₁_pos u)
  have hh_le (u) : h u ≤ g₂ u := (le_div_iff₀ (hg₁_pos u)).mp (hu_min u (Finset.mem_univ u))
  have hν_nn : ∀ u, 0 ≤ ν u := (isNonnegNodeWeight_iff B ν).mp hν
  have hS_le : weightedNodeNormSq B ν h ≤ weightedNodeNormSq B ν g₂ := by
    rw [weightedNodeNormSq_eq_sum, weightedNodeNormSq_eq_sum]
    exact Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (sq_le_sq.mpr
      (by rw [abs_of_pos (hh_pos u), abs_of_pos (hg₂_pos u)]; exact hh_le u)) (hν_nn u)
  have hlap_le (u) : pLaplacian G B ω p h u ≤ pLaplacian G B ω p g₂ u := by
    rw [(hg₁.smul ht_pos.ne').eq u, hg₂.eq u]
    have h1 := weightedNodeNormSq_nonneg hν h; have h2 := weightedNodeNormSq_nonneg hν g₂
    have := (hg₁.eigenvalue_nonneg hω.symm hp0 hν).trans hl12; have := hν_nn u
    have := (hh_pos u).le; have : (t • g₁) u ≤ g₂ u := hh_le u
    have : weightedNodeNormSq B ν (t • g₁) ^ ((p - 2) / 2) ≤
      weightedNodeNormSq B ν g₂ ^ ((p - 2) / 2) := Real.rpow_le_rpow h1 hS_le (by linarith)
    gcongr
  refine ⟨t, ht_pos, funext fun u ↦ ?_⟩; obtain ⟨w⟩ := hconn.reachable u_min u
  exact (walk_prop (fun z ↦ h z = g₂ z)
    (fun hab ha ↦ eq_of_pLaplacian_le_of_eq hω (by linarith) hh_le hab (hlap_le _) ha) w
    (div_mul_cancel₀ _ (hg₁_pos u_min).ne')).symm
/-- Simplicity of the first $[p,2]$-Laplacian eigenvalue for `2 ≤ p` (`Main.tex:908-910`). -/
theorem exists_ne_zero_smul_of_isP2LaplacianEigenpair_eq {p : ℝ} (hp : 2 ≤ p)
    {ν : InternalNode B → ℝ} (hν : IsNonnegNodeWeight B ν) {lam₁ : ℝ} {f₁ g : InternalNode B → ℝ}
    (hf₁ : IsP2LaplacianEigenpair G B ω p ν lam₁ f₁) (hf₁_pos : ∀ u : InternalNode B, 0 < f₁ u)
    (hf₁_min : ∀ h : InternalNode B → ℝ, 0 < weightedNodeNormSq B ν h →
      lam₁ ≤ p2Rayleigh G B ω p ν h)
    (hg : IsP2LaplacianEigenpair G B ω p ν lam₁ g) : ∃ c : ℝ, c ≠ 0 ∧ g = c • f₁ := by
  classical
  have hp0 : 0 < p := by linarith
  let ag (u : InternalNode B) : ℝ := |g u|
  have hag_p : 0 < weightedNodeNormSq B ν ag :=
    (weightedNodeNormSq_abs B ν g).symm ▸ hg.pos_weightedNodeNormSq
  have hag_r : p2Rayleigh G B ω p ν ag = lam₁ := le_antisymm
    ((p2Rayleigh_abs_le G B hω hp0.le hν g).trans_eq (hg.p2Rayleigh_eq hω.symm hp0))
    (hf₁_min ag hag_p)
  obtain ⟨_, hag_pos⟩ := pos_p2Eigenpair_of_global_min G B hω hconn (p := p) (by linarith)
    hag_p (fun u ↦ abs_nonneg (g u)) (fun h hh ↦ hag_r.symm ▸ hf₁_min h hh)
  have hgrad : gradLpNormPow G B ω p ag = gradLpNormPow G B ω p g := by
    have hr := hag_r.trans (hg.p2Rayleigh_eq hω.symm hp0).symm
    rw [p2Rayleigh_def, p2Rayleigh_def, weightedNodeNormSq_abs B ν g] at hr
    exact (div_left_inj₀ (Real.rpow_pos_of_pos hg.pos_weightedNodeNormSq _).ne').mp hr
  have hsign_adj {x y : InternalNode B} (hxy : (G.induce Bᶜ).Adj x y) : 0 < g x → 0 < g y := by
    have hadj : G.Adj x.1 y.1 := hxy; rw [gradLpNormPow_def, gradLpNormPow_def] at hgrad
    have he := (Finset.sum_eq_sum_iff_of_le fun e _ ↦ Real.rpow_le_rpow
      (edgeGradAbs_nonneg G B ω ag e) (edgeGradAbs_abs_le G B hω g e) hp0.le).mp
      hgrad ⟨s(x.1, y.1), G.mem_edgeSet.mpr hadj⟩ (Finset.mem_univ _)
    rw [edgeGradAbs_mk_of_pos G B hω ag hadj, edgeGradAbs_mk_of_pos G B hω g hadj] at he
    simp only [extendZero_apply_coe] at he
    have hsq := congrArg (· ^ 2) (mul_left_cancel₀ (hω.pos hadj).ne' ((Real.rpow_left_inj
      (mul_nonneg (hω.nonneg hadj) (abs_nonneg _))
      (mul_nonneg (hω.nonneg hadj) (abs_nonneg _)) hp0.ne').mp he))
    rw [sq_abs, sq_abs, sub_sq, sub_sq, sq_abs, sq_abs, mul_assoc 2, mul_assoc 2, ← abs_mul] at hsq
    have hpr : 0 ≤ g x * g y := (show |g x * g y| = g x * g y by linarith) ▸ abs_nonneg _
    exact fun hx ↦ lt_of_le_of_ne (nonneg_of_mul_nonneg_right hpr hx) (abs_pos.mp (hag_pos y)).symm
  have hsign (a b : InternalNode B) : 0 < g a → 0 < g b :=
    let ⟨w⟩ := hconn.reachable a b; walk_prop (fun z ↦ 0 < g z) hsign_adj w
  obtain ⟨u₀⟩ := hconn.nonempty; rcases lt_or_gt_of_ne (abs_pos.mp (hag_pos u₀)) with hneg | hpos
  · obtain ⟨_, c, hc, hne⟩ := eq_and_exists_pos_smul_of_pos_isP2LaplacianEigenpair G B hω hconn hp
      hν hf₁ hf₁_pos hg.neg fun u ↦ neg_pos.mpr <| by_contra fun hge ↦
        hneg.not_gt (hsign u u₀ (lt_of_le_of_ne (not_lt.mp hge) (abs_pos.mp (hag_pos u)).symm))
    exact ⟨-c, neg_ne_zero.mpr hc.ne', by rw [neg_smul, ← hne, neg_neg]⟩
  · obtain ⟨_, c, hc, hpe⟩ := eq_and_exists_pos_smul_of_pos_isP2LaplacianEigenpair G B hω hconn hp
      hν hf₁ hf₁_pos hg (hsign u₀ · hpos); exact ⟨c, hc.ne', hpe⟩
end Connected
/-- Canonical unit-`‖·‖_{2,ν}` strictly positive first $[p,2]$-Laplacian eigenfunction. -/
noncomputable def firstP2Eigenfunction (ω : V → V → ℝ) (p : ℝ) (ν : InternalNode B → ℝ) :
    InternalNode B → ℝ := by
  classical exact if h : G.IsPosEdgeWeight ω ∧ IsDirichletConnected G B ∧ 2 ≤ p ∧
      IsNonnegNodeWeight B ν ∧ ν ≠ 0 then
    (exists_first_p2LaplacianEigenpair G B h.1 h.2.1 (by linarith [h.2.2.1]) h.2.2.2.1
      h.2.2.2.2).choose_spec.choose else 0
section CanonicalSpec
variable {ω : V → V → ℝ} (hω : G.IsPosEdgeWeight ω) (hconn : IsDirichletConnected G B)
  {p : ℝ} (hp : 2 ≤ p)
include hω hconn hp
/-- Specification of `(firstP2Eigenvalue, firstP2Eigenfunction)` for `2 ≤ p`. -/
theorem firstP2Eigenpair_spec {ν : InternalNode B → ℝ} (hν : IsNonnegNodeWeight B ν)
    (hν_ne : ν ≠ 0) : IsP2LaplacianEigenpair G B ω p ν (firstP2Eigenvalue G B ω p ν)
      (firstP2Eigenfunction G B ω p ν) ∧
    (∀ u : InternalNode B, 0 < firstP2Eigenfunction G B ω p ν u) ∧
    weightedNodeNormSq B ν (firstP2Eigenfunction G B ω p ν) = 1 ∧
    (∀ g : InternalNode B → ℝ, 0 < weightedNodeNormSq B ν g →
      firstP2Eigenvalue G B ω p ν ≤ p2Rayleigh G B ω p ν g) ∧
    p2Rayleigh G B ω p ν (firstP2Eigenfunction G B ω p ν) = firstP2Eigenvalue G B ω p ν := by
  classical
  have hex := exists_first_p2LaplacianEigenpair G B hω hconn (by linarith) hν hν_ne
  obtain ⟨hf_eig, hf_pos, hf_norm, hf_min, hf_rayl⟩ := hex.choose_spec.choose_spec
  have hmem : 0 < weightedNodeNormSq B ν hex.choose_spec.choose := by linarith
  have hval : firstP2Eigenvalue G B ω p ν = hex.choose := le_antisymm
    (csInf_le ⟨0, by rintro _ ⟨g, _, rfl⟩; exact p2Rayleigh_nonneg G B ω p hν g⟩ ⟨_, hmem, hf_rayl⟩)
    (le_csInf ⟨_, ⟨_, hmem, rfl⟩⟩ (by rintro _ ⟨g, hg, rfl⟩; exact hf_min g hg))
  rw [hval, show firstP2Eigenfunction G B ω p ν = hex.choose_spec.choose from
    dite_eq_left_of_eq_true (eq_true ⟨hω, hconn, hp, hν, hν_ne⟩)]
  exact ⟨hf_eig, hf_pos, hf_norm, hf_min, hf_rayl⟩
private lemma gradLpNormPow_firstP2Eigenfunction {ν : InternalNode B → ℝ}
    (hν : IsNonnegNodeWeight B ν) (hν_ne : ν ≠ 0) :
    gradLpNormPow G B ω p (firstP2Eigenfunction G B ω p ν) = firstP2Eigenvalue G B ω p ν := by
  obtain ⟨_, _, hn, _, hr⟩ := firstP2Eigenpair_spec G B hω hconn hp hν hν_ne
  simpa [p2Rayleigh_def, hn] using hr
/-- Strict positivity of `firstP2Eigenvalue G B ω p ν` with a boundary edge (`Main.tex:906`). -/
theorem firstP2Eigenvalue_pos (hbd : HasBoundaryEdge G B) {ν : InternalNode B → ℝ}
    (hν : IsNonnegNodeWeight B ν) (hν_ne : ν ≠ 0) : 0 < firstP2Eigenvalue G B ω p ν := by
  obtain ⟨hf_eig, _, _, _, _⟩ := firstP2Eigenpair_spec G B hω hconn hp hν hν_ne
  exact lt_of_le_of_ne (hf_eig.eigenvalue_nonneg hω.symm (by linarith) hν) fun h0 ↦
    hf_eig.ne_zero ((gradLpNormPow_eq_zero_iff hω hconn hbd (by linarith)).mp
      ((gradLpNormPow_firstP2Eigenfunction G B hω hconn hp hν hν_ne).trans h0.symm))
/-- Uniqueness of the unit-`‖·‖_{2,ν}` strictly positive first $[p,2]$-eigenfunction. -/
theorem firstP2Eigenfunction_unique_of_pos_norm {ν : InternalNode B → ℝ}
    (hν : IsNonnegNodeWeight B ν) (hν_ne : ν ≠ 0) {lam : ℝ} {f : InternalNode B → ℝ}
    (hf : IsP2LaplacianEigenpair G B ω p ν lam f) (hf_pos : ∀ u : InternalNode B, 0 < f u)
    (hf_norm : weightedNodeNormSq B ν f = 1) :
    lam = firstP2Eigenvalue G B ω p ν ∧ f = firstP2Eigenfunction G B ω p ν := by
  obtain ⟨hf₁, hf₁_pos, hf₁_norm, _, _⟩ := firstP2Eigenpair_spec G B hω hconn hp hν hν_ne
  obtain ⟨hlam, c, hc_pos, hfc⟩ := eq_and_exists_pos_smul_of_pos_isP2LaplacianEigenpair
    G B hω hconn hp hν hf₁ hf₁_pos hf hf_pos
  have hc2 : c ^ 2 = 1 := by
    simpa [weightedNodeNormSq_smul, hf₁_norm, hf_norm] using
      (congrArg (weightedNodeNormSq B ν) hfc).symm
  exact ⟨hlam, by rw [hfc, show c = 1 by nlinarith [sq_nonneg (c - 1)], one_smul]⟩
/-- **Theorem `\label{p2_first_eigen_charact}`** (`Main.tex:908-910`). -/
theorem p2_first_eigen_charact {ν : InternalNode B → ℝ} (hν : IsNonnegNodeWeight B ν)
    (hν_ne : ν ≠ 0) :
    0 ≤ firstP2Eigenvalue G B ω p ν ∧ (HasBoundaryEdge G B → 0 < firstP2Eigenvalue G B ω p ν) ∧
    (∀ u : InternalNode B, 0 < firstP2Eigenfunction G B ω p ν u) ∧
    (∀ g : InternalNode B → ℝ,
      IsP2LaplacianEigenpair G B ω p ν (firstP2Eigenvalue G B ω p ν) g →
      ∃ c : ℝ, c ≠ 0 ∧ g = c • firstP2Eigenfunction G B ω p ν) ∧
    (∀ (lam₂ : ℝ) (f₂ : InternalNode B → ℝ),
      IsP2LaplacianEigenpair G B ω p ν lam₂ f₂ → (∀ u : InternalNode B, 0 < f₂ u) →
      lam₂ = firstP2Eigenvalue G B ω p ν ∧
      ∃ c : ℝ, 0 < c ∧ f₂ = c • firstP2Eigenfunction G B ω p ν) := by
  obtain ⟨hf₁, hf₁_pos, _, hf₁_min, _⟩ := firstP2Eigenpair_spec G B hω hconn hp hν hν_ne
  exact ⟨hf₁.eigenvalue_nonneg hω.symm (by linarith) hν,
    fun hbd ↦ firstP2Eigenvalue_pos G B hω hconn hp hbd hν hν_ne, hf₁_pos,
    fun _ ↦ exists_ne_zero_smul_of_isP2LaplacianEigenpair_eq G B hω hconn hp hν hf₁ hf₁_pos hf₁_min,
    fun _ _ ↦ eq_and_exists_pos_smul_of_pos_isP2LaplacianEigenpair G B hω hconn hp hν hf₁ hf₁_pos⟩
end CanonicalSpec
end FirstP2Eigenpair
/-! ### 3. Constrained $[p,2]$-Laplacian Reformulation of $p$-Laplacian Eigenpairs -/
section ConstrainedP2Equivalence
variable {V : Type*}
/-- **Section 4.3 Equivalence** (`Main.tex:1221-1230`). -/
theorem isPLaplacianEigenpair_iff_constrained_p2Laplacian [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (B : Set V) (ω : V → V → ℝ) {p : ℝ} (hp : 2 ≤ p)
    (lam : ℝ) (f : InternalNode B → ℝ) :
    IsPLaplacianEigenpair G B ω p lam f ↔ ∃ ν : InternalNode B → ℝ, IsNonnegNodeWeight B ν ∧
      ν ≠ 0 ∧ IsP2LaplacianEigenpair G B ω p ν lam f ∧ ∀ u : InternalNode B,
        ν u = |f u| ^ (p - 2) / (weightedNodeNormSq B ν f) ^ ((p - 2) / 2) := by
  classical
  have hp0 : 0 < p := by linarith
  refine ⟨fun hf ↦ ?_, fun ⟨ν, _, _, hf2, hν_eq⟩ ↦ ?_⟩
  · have hfp : 0 < nodeLpNormPow B p f := (nodeLpNormPow_pos_iff hp0).mpr hf.ne_zero
    let C := (nodeLpNormPow B p f) ^ ((p - 2) / p); have hC : 0 < C := Real.rpow_pos_of_pos hfp _
    let ν (u) : ℝ := |f u| ^ (p - 2) / C
    have hν_ne : ν ≠ 0 := fun h0 ↦ let ⟨u₀, hu₀⟩ := Function.ne_iff.mp hf.ne_zero
      (div_pos (Real.rpow_pos_of_pos (abs_pos.mpr hu₀) _) hC).ne' (congrFun h0 u₀)
    have hS : weightedNodeNormSq B ν f = (nodeLpNormPow B p f) ^ (2 / p) := by
      rw [weightedNodeNormSq_eq_sum, show (∑ u, ν u * f u ^ 2) = nodeLpNormPow B p f / C by
          rw [nodeLpNormPow_eq_sum, Finset.sum_div]; refine Finset.sum_congr rfl fun u _ ↦ ?_
          have h1 := Real.rpow_add' (abs_nonneg (f u)) (y := p - 2) (z := 2) (by linarith)
          dsimp only [ν]; rw [div_mul_eq_mul_div, ← sq_abs, ← Real.rpow_two, ← h1]; congr 2; ring,
        div_eq_mul_inv, ← Real.rpow_neg hfp.le]
      nth_rw 1 [← Real.rpow_one (nodeLpNormPow B p f)]
      rw [← Real.rpow_add hfp]; congr 1; field_simp [hp0.ne']; ring
    have hSp : (weightedNodeNormSq B ν f) ^ ((p - 2) / 2) = C := by
      rw [hS, ← Real.rpow_mul hfp.le]; congr 1; field_simp [hp0.ne']
    refine ⟨ν, (isNonnegNodeWeight_iff B ν).mpr fun _ ↦
      div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hC.le, hν_ne,
      ⟨hS ▸ Real.rpow_pos_of_pos hfp _, fun u ↦ ?_⟩, fun _ ↦ by rw [hSp]⟩
    rw [hf.eq u, hSp, WeightedGraph.signedPow_def, mul_assoc lam, div_mul_cancel₀ _ hC.ne',
      ← mul_assoc, show p - 1 - 1 = p - 2 by ring]
  · refine (isPLaplacianEigenpair_iff G B ω p lam f).mpr ⟨hf2.ne_zero, fun u ↦ ?_⟩
    rw [hf2.eq u, hν_eq u, WeightedGraph.signedPow_def, mul_assoc lam,
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos hf2.pos_weightedNodeNormSq _).ne', ← mul_assoc,
      show p - 1 - 1 = p - 2 by ring]
end ConstrainedP2Equivalence
/-! ### 4. $C^1$ Differentiability and Gradient of the First $[p,2]$-Eigenvalue -/
section FirstP2EigenvalueGradient
variable {V : Type*}
/-- Nonzero nonnegative node weights `ℳ⁺(V \ B) \ {0}` (`Main.tex:1269`). -/
def validNodeWeights (B : Set V) : Set (InternalNode B → ℝ) :=
  {ν : InternalNode B → ℝ | IsNonnegNodeWeight B ν ∧ ν ≠ 0}
lemma validNodeWeights_def (B : Set V) :
    validNodeWeights B = {ν : InternalNode B → ℝ | IsNonnegNodeWeight B ν ∧ ν ≠ 0} := by rfl
@[simp, grind =] lemma validNodeWeights_iff (B : Set V) (ν : InternalNode B → ℝ) :
    ν ∈ validNodeWeights B ↔ IsNonnegNodeWeight B ν ∧ ν ≠ 0 := by rfl
section WithGraph
variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set V)
/-- Gradient linear functional `∂_ν λ_{[p,2,ν],1}`. -/
noncomputable def firstP2EigenvalueGrad (ω : V → V → ℝ) (p : ℝ) (ν : InternalNode B → ℝ) :
    (InternalNode B → ℝ) →L[ℝ] ℝ := by
  classical exact ∑ u : InternalNode B,
    (-(p / 2) * (firstP2Eigenvalue G B ω p ν /
      weightedNodeNormSq B ν (firstP2Eigenfunction G B ω p ν)) *
      |firstP2Eigenfunction G B ω p ν u| ^ 2) • nodeProj B u
/-- On `validNodeWeights B`, `‖f₁‖_{2,ν}^2 = 1`, simplifying `firstP2EigenvalueGrad`. -/
theorem firstP2EigenvalueGrad_eq_normalized {ω : V → V → ℝ} (hω : G.IsPosEdgeWeight ω)
    (hconn : IsDirichletConnected G B) {p : ℝ} (hp : 2 ≤ p) {ν : InternalNode B → ℝ}
    (hν : ν ∈ validNodeWeights B) : firstP2EigenvalueGrad G B ω p ν = by
      classical exact ∑ u : InternalNode B,
        (-(p / 2) * firstP2Eigenvalue G B ω p ν * |firstP2Eigenfunction G B ω p ν u| ^ 2) •
          nodeProj B u := by
  classical simp only [firstP2EigenvalueGrad,
    (firstP2Eigenpair_spec G B hω hconn hp hν.1 hν.2).2.2.1, div_one]
section Regularity
variable {ω : V → V → ℝ} (hω : G.IsPosEdgeWeight ω) (hconn : IsDirichletConnected G B)
  {p : ℝ} (hp : 2 ≤ p)
include hω hconn hp
/-- Continuity of `ν ↦ firstP2Eigenfunction G B ω p ν` on `validNodeWeights B` (`Main.tex:2003`). -/
theorem continuousOn_firstP2Eigenfunction :
    ContinuousOn (firstP2Eigenfunction G B ω p) (validNodeWeights B) := by
  classical
  intro ν₀ hν₀; refine Filter.tendsto_of_subseq_tendsto fun ν_seq hν_lim ↦ ?_
  obtain ⟨hν_tend, hmem⟩ := tendsto_nhdsWithin_iff.mp hν_lim
  let f₀ := firstP2Eigenfunction G B ω p ν₀; let lam₀ := firstP2Eigenvalue G B ω p ν₀
  obtain ⟨hf₀_eig, _, hf₀_norm, hf₀_min, _⟩ := firstP2Eigenpair_spec G B hω hconn hp hν₀.1 hν₀.2
  obtain ⟨u₀, hu₀⟩ := exists_pos_of_nonneg_ne_zero hν₀.1 hν₀.2
  have hS0 : Tendsto (fun k ↦ weightedNodeNormSq B (ν_seq k) f₀) atTop (𝓝 1) :=
    hf₀_norm ▸ ((continuous_weightedNodeNormSq_uncurry B).tendsto (ν₀, f₀)).comp
      (hν_tend.prodMk_nhds tendsto_const_nhds)
  have hS0_ev : ∀ᶠ k in atTop, 1 / 2 ≤ weightedNodeNormSq B (ν_seq k) f₀ :=
    hS0.eventually (Ici_mem_nhds (by norm_num))
  have hrayl_lim : Tendsto (fun k ↦ p2Rayleigh G B ω p (ν_seq k) f₀) atTop (𝓝 lam₀) := by
    have h1 : Tendsto (fun k ↦ p2Rayleigh G B ω p (ν_seq k) f₀) atTop
        (𝓝 (gradLpNormPow G B ω p f₀ / (1 : ℝ) ^ (p / 2))) :=
      tendsto_const_nhds.div (hS0.rpow_const (Or.inl one_ne_zero)) (by simp)
    simpa [f₀, lam₀, gradLpNormPow_firstP2Eigenfunction G B hω hconn hp hν₀.1 hν₀.2] using h1
  obtain ⟨M_b, _, hMb⟩ := exists_walk_ball_bound G B hω hconn (p := p) (by linarith) (R := lam₀ + 1)
    (by linarith [hf₀_eig.eigenvalue_nonneg hω.symm (by linarith) hν₀.1]) u₀ (half_pos hu₀)
  have hbdd : ∀ᶠ k in atTop, firstP2Eigenfunction G B ω p (ν_seq k) ∈ Metric.closedBall 0 M_b := by
    filter_upwards [hmem, (((continuous_apply u₀).tendsto ν₀).comp hν_tend).eventually
      (Ici_mem_nhds (half_lt_self hu₀)), hS0_ev,
      hrayl_lim.eventually (Iic_mem_nhds (lt_add_one lam₀))] with k hk hku0 hkS0 hkR
    obtain ⟨_, _, hf_n, hf_m, _⟩ := firstP2Eigenpair_spec G B hω hconn hp hk.1 hk.2
    exact hMb hk.1 hku0 hf_n ((gradLpNormPow_firstP2Eigenfunction G B hω hconn hp hk.1 hk.2
      ).trans_le ((hf_m f₀ (by linarith)).trans hkR))
  obtain ⟨f_star, _, τ, hτ, hf_sub⟩ := (isCompact_closedBall (0 : InternalNode B → ℝ) M_b
    ).tendsto_subseq' hbdd.frequently
  have hmem_τ : ∀ᶠ k in atTop, ν_seq (τ k) ∈ validNodeWeights B := hmem.filter_mono hτ.tendsto_atTop
  have hf_star_norm : weightedNodeNormSq B ν₀ f_star = 1 :=
    tendsto_nhds_unique (((continuous_weightedNodeNormSq_uncurry B).tendsto (ν₀, f_star)).comp
      ((hν_tend.comp hτ.tendsto_atTop).prodMk_nhds hf_sub))
      (tendsto_const_nhds.congr' (hmem_τ.mono fun k hk ↦
        ((firstP2Eigenpair_spec G B hω hconn hp hk.1 hk.2).2.2.1).symm))
  have hf_star_grad : gradLpNormPow G B ω p f_star ≤ lam₀ :=
    le_of_tendsto_of_tendsto (((hasFDerivAt_gradLpNormPow G B hω.symm (by linarith) f_star
      ).continuousAt.tendsto).comp hf_sub) (hrayl_lim.comp hτ.tendsto_atTop) <| by
      filter_upwards [hmem_τ, hS0_ev.filter_mono hτ.tendsto_atTop] with k hk hkS0
      change gradLpNormPow G B ω p (firstP2Eigenfunction G B ω p (ν_seq (τ k))) ≤ _
      rw [gradLpNormPow_firstP2Eigenfunction G B hω hconn hp hk.1 hk.2]
      exact (firstP2Eigenpair_spec G B hω hconn hp hk.1 hk.2).2.2.2.1 f₀
        (lt_of_lt_of_le (by norm_num) hkS0)
  obtain ⟨hf_se, hf_sp⟩ := pos_p2Eigenpair_of_global_min G B hω hconn (p := p) (by linarith)
    (by linarith) (fun u ↦ ge_of_tendsto (((continuous_apply u).tendsto f_star).comp hf_sub)
      (hmem_τ.mono fun k hk ↦ ((firstP2Eigenpair_spec G B hω hconn hp hk.1 hk.2).2.1 u).le))
    fun g hg ↦ (show p2Rayleigh G B ω p ν₀ f_star ≤ lam₀ by
      simpa [p2Rayleigh_def, hf_star_norm] using hf_star_grad).trans (hf₀_min g hg)
  exact ⟨τ, by rwa [(firstP2Eigenfunction_unique_of_pos_norm G B hω hconn hp hν₀.1 hν₀.2
    hf_se hf_sp hf_star_norm).2] at hf_sub⟩
/-- Continuity of `ν ↦ firstP2Eigenvalue G B ω p ν` on `validNodeWeights B` (`Main.tex:1269`). -/
theorem continuousOn_firstP2Eigenvalue :
    ContinuousOn (firstP2Eigenvalue G B ω p) (validNodeWeights B) := by
  classical
  intro ν₀ hν₀; exact (ContinuousAt.comp_continuousWithinAt
    (hasFDerivAt_gradLpNormPow G B hω.symm (p := p) (by linarith) _).continuousAt
    (continuousOn_firstP2Eigenfunction G B hω hconn hp ν₀ hν₀)).congr
    (fun _ hν ↦ (gradLpNormPow_firstP2Eigenfunction G B hω hconn hp hν.1 hν.2).symm)
    (gradLpNormPow_firstP2Eigenfunction G B hω hconn hp hν₀.1 hν₀.2).symm
/-- **Lemma `\label{lemma_1st_p2_eigen_gradient}` ($C^1$ regularity)**: continuity of `∂_ν λ₁`. -/
theorem continuousOn_firstP2Eigenvalue_fderiv :
    ContinuousOn (firstP2EigenvalueGrad G B ω p) (validNodeWeights B) := by
  classical
  have := continuousOn_firstP2Eigenvalue G B hω hconn hp
  have := continuousOn_firstP2Eigenfunction G B hω hconn hp
  exact (show ContinuousOn (fun ν ↦ ∑ u : InternalNode B,
      (-(p / 2) * firstP2Eigenvalue G B ω p ν * |firstP2Eigenfunction G B ω p ν u| ^ 2) •
        nodeProj B u) (validNodeWeights B) by fun_prop).congr fun ν hν ↦
    firstP2EigenvalueGrad_eq_normalized G B hω hconn hp hν
/-- **Lemma `\label{lemma_1st_p2_eigen_gradient}` (Fréchet derivative on `ℳ⁺(V \ B) \ {0}`)**. -/
theorem hasFDerivWithinAt_firstP2Eigenvalue {ν₀ : InternalNode B → ℝ}
    (hν₀ : ν₀ ∈ validNodeWeights B) :
    HasFDerivWithinAt (firstP2Eigenvalue G B ω p) (firstP2EigenvalueGrad G B ω p ν₀)
      (validNodeWeights B) ν₀ := by
  classical
  rw [hasFDerivWithinAt_iff_isLittleO]; let l := 𝓝[validNodeWeights B] ν₀
  let lam := firstP2Eigenvalue G B ω p; let fn := firstP2Eigenfunction G B ω p
  let L := firstP2EigenvalueGrad G B ω p
  obtain ⟨_, _, hf₀_n, hf₀_min, hf₀_rayl⟩ := firstP2Eigenpair_spec G B hω hconn hp hν₀.1 hν₀.2
  let S (ν) : (InternalNode B → ℝ) →L[ℝ] ℝ := ∑ u : InternalNode B, (fn ν u ^ 2) • nodeProj B u
  have hS_ap (ν ν') : S ν ν' = weightedNodeNormSq B ν' (fn ν) := by
    simp [S, weightedNodeNormSq_eq_sum, mul_comm]
  have hL_eq {ν} (hν : ν ∈ validNodeWeights B) : L ν = (-(p / 2) * lam ν) • S ν := by
    rw [show L ν = _ from firstP2EigenvalueGrad_eq_normalized G B hω hconn hp hν]; ext h
    simp only [S, smul_apply, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, Finset.mul_sum, sq_abs, lam, fn]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hS0_ev : ∀ᶠ ν in 𝓝 ν₀, 0 < weightedNodeNormSq B ν (fn ν₀) :=
    (isOpen_lt continuous_const ((continuous_weightedNodeNormSq_uncurry B).comp
      (continuous_id.prodMk continuous_const))).mem_nhds
      (show 0 < weightedNodeNormSq B ν₀ (fn ν₀) by linarith [hf₀_n])
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (-(p / 2))) (-(p / 2) * (1 : ℝ) ^ (-(p / 2) - 1)) 1 :=
    Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)
  have hUb : (fun ν ↦ p2Rayleigh G B ω p ν (fn ν₀) - lam ν₀ - L ν₀ (ν - ν₀)) =o[l] (· - ν₀) := by
    have hd : HasFDerivAt (fun ν ↦ p2Rayleigh G B ω p ν (fn ν₀)) (L ν₀) ν₀ :=
      ((((show HasDerivAt _ _ (S ν₀ ν₀) by rwa [hS_ap, hf₀_n]).comp_hasFDerivAt ν₀
          (S ν₀).hasFDerivAt).const_mul (gradLpNormPow G B ω p (fn ν₀))).congr_of_eventuallyEq
        (hS0_ev.mono fun ν hSp ↦ by
          simp [p2Rayleigh_def, hS_ap, div_eq_mul_inv, Real.rpow_neg hSp.le])).congr_fderiv
        (by rw [hL_eq hν₀, gradLpNormPow_firstP2Eigenfunction G B hω hconn hp hν₀.1 hν₀.2]
            ext h; simp [Real.one_rpow]; ring)
    simpa only [show p2Rayleigh G B ω p ν₀ (fn ν₀) = lam ν₀ from hf₀_rayl] using
      (hasFDerivAt_iff_isLittleO.mp hd).mono nhdsWithin_le_nhds
  let s_of (ν) : ℝ := weightedNodeNormSq B ν₀ (fn ν)
  have hs_tend : Tendsto s_of l (𝓝 1) := hf₀_n ▸
    ((continuous_weightedNodeNormSq_uncurry B).tendsto (ν₀, fn ν₀)).comp
      (tendsto_const_nhds.prodMk_nhds (continuousOn_firstP2Eigenfunction G B hω hconn hp ν₀ hν₀))
  have h1s : ∀ᶠ ν in l, 1 - s_of ν = S ν (ν - ν₀) :=
    Filter.Eventually.mono self_mem_nhdsWithin fun ν hν ↦ by
      rw [map_sub, hS_ap, hS_ap, (firstP2Eigenpair_spec G B hω hconn hp hν.1 hν.2).2.2.1]
  have hs_O : (fun ν ↦ s_of ν - 1) =O[l] (· - ν₀) := by
    have := continuousOn_firstP2Eigenfunction G B hω hconn hp
    have hS_c : Tendsto S l (𝓝 (S ν₀)) := (show ContinuousOn (fun ν ↦ ∑ u : InternalNode B,
      (firstP2Eigenfunction G B ω p ν u ^ 2) • nodeProj B u) (validNodeWeights B) by
        fun_prop) ν₀ hν₀
    exact Asymptotics.isBigO_iff.mpr ⟨‖S ν₀‖ + 1,
      (h1s.and (Metric.tendsto_nhds.mp hS_c 1 zero_lt_one)).mono fun ν ⟨heq, hν⟩ ↦ by
        rw [← neg_sub, norm_neg, heq]; exact ((S ν).le_opNorm (ν - ν₀)).trans
          (mul_le_mul_of_nonneg_right (by linarith [norm_sub_norm_le (S ν) (S ν₀),
            (dist_eq_norm (S ν) (S ν₀) ▸ hν).le]) (norm_nonneg _))⟩
  have hLb1 : (fun ν ↦ lam ν * (1 - s_of ν ^ (-(p / 2)) - -(p / 2) * (1 - s_of ν))) =o[l]
      (· - ν₀) := by
    have ho : (fun ν ↦ 1 - s_of ν ^ (-(p / 2)) - -(p / 2) * (1 - s_of ν)) =o[l] (· - ν₀) :=
      (((hasDerivAt_iff_isLittleO.mp hpow).comp_tendsto hs_tend).trans_isBigO hs_O).neg_left.congr'
        (Eventually.of_forall fun _ ↦ by simp [Function.comp_apply, smul_eq_mul]; ring) .rfl
    simpa using ((continuousOn_firstP2Eigenvalue G B hω hconn hp ν₀ hν₀).isBigO_one ℝ
      ).mul_isLittleO (Asymptotics.isLittleO_norm_right.mpr ho)
  have hLb2 : (fun ν ↦ L ν (ν - ν₀) - L ν₀ (ν - ν₀)) =o[l] (· - ν₀) :=
    Asymptotics.isLittleO_iff.mpr fun ε hε ↦ (Metric.tendsto_nhds.mp
      (continuousOn_firstP2Eigenvalue_fderiv G B hω hconn hp ν₀ hν₀) ε hε).mono fun ν h ↦ by
      simpa using ((L ν - L ν₀).le_opNorm (ν - ν₀)).trans
        (mul_le_mul_of_nonneg_right (dist_eq_norm (L ν) (L ν₀) ▸ h.le) (norm_nonneg _))
  have hLb : (fun ν ↦ lam ν * (1 - s_of ν ^ (-(p / 2))) - L ν₀ (ν - ν₀)) =o[l] (· - ν₀) :=
    (hLb1.add hLb2).congr' (by
      filter_upwards [self_mem_nhdsWithin, h1s] with ν hν heq
      change lam ν * (1 - s_of ν ^ (-(p / 2)) - -(p / 2) * (1 - s_of ν)) +
        (L ν (ν - ν₀) - L ν₀ (ν - ν₀)) = _
      rw [hL_eq hν, smul_apply, smul_eq_mul, ← heq]; ring) .rfl
  rw [Asymptotics.isLittleO_iff] at hLb hUb ⊢; intro ε hε
  filter_upwards [self_mem_nhdsWithin, hS0_ev.filter_mono nhdsWithin_le_nhds,
    hs_tend.eventually (Ioi_mem_nhds zero_lt_one), hLb hε, hUb hε] with ν hν hS0p hsp hlo hhi
  have hub_i := (firstP2Eigenpair_spec G B hω hconn hp hν.1 hν.2).2.2.2.1 (fn ν₀) hS0p
  have hr0 : p2Rayleigh G B ω p ν₀ (fn ν) = lam ν * s_of ν ^ (-(p / 2)) := by
    rw [p2Rayleigh_def, gradLpNormPow_firstP2Eigenfunction G B hω hconn hp hν.1 hν.2,
      div_eq_mul_inv, ← Real.rpow_neg hsp.le]
  rw [Real.norm_eq_abs, abs_le] at hlo hhi ⊢; exact ⟨by linarith [hf₀_min (fn ν) hsp], by linarith⟩
/-- **Lemma `\label{lemma_1st_p2_eigen_gradient}` (Interior Fréchet differentiability)**. -/
theorem hasFDerivAt_firstP2Eigenvalue_of_pos {ν₀ : InternalNode B → ℝ}
    (hν₀ : IsPosNodeWeight B ν₀) :
    HasFDerivAt (firstP2Eigenvalue G B ω p) (firstP2EigenvalueGrad G B ω p ν₀) ν₀ := by
  classical
  have hsub : {ν : InternalNode B → ℝ | IsPosNodeWeight B ν} ⊆ validNodeWeights B := fun ν hν ↦
    ⟨(isNonnegNodeWeight_iff B ν).mpr fun u ↦ ((isPosNodeWeight_iff B ν).mp hν u).le, fun h0 ↦
      let ⟨u₀⟩ := hconn.nonempty; ((isPosNodeWeight_iff B ν).mp hν u₀).ne' (congrFun h0 u₀)⟩
  have hopen : IsOpen {ν : InternalNode B → ℝ | IsPosNodeWeight B ν} :=
    (show {ν | IsPosNodeWeight B ν} = (Set.univ : Set (InternalNode B)).pi fun _ ↦ Set.Ioi 0 by
      ext ν; simp [isPosNodeWeight_iff]) ▸ isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioi
  exact ((hasFDerivWithinAt_firstP2Eigenvalue G B hω hconn hp (hsub hν₀)).mono hsub).hasFDerivAt
    (hopen.mem_nhds hν₀)
end Regularity
end WithGraph
end FirstP2EigenvalueGradient
end Papers.arxiv_2405_07056
