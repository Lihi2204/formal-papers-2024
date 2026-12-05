module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anqi Dong, Xin Mao, Can Chen,
   "Controllability and Observability of Temporal Hypergraphs", arXiv:2408.12085 (v1),
   https://arxiv.org/abs/2408.12085. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_12085.Observability

import PaperLib.Optimization.Control.Controllability.TimeVarying
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Observability Criteria for Temporal Hypergraphs: All-Order Recursion, Rank Sufficiency,
  Refutations & Greedy Sensor Selection

This module completes the formalization of Section IV of *Controllability and Observability of
Temporal Hypergraphs* by Anqi Dong, Xin Mao, and Can Chen (`arXiv:2408.12085v1`) in Lean with
standard Lean axioms.

It proves $C^\infty$ joint smoothness of the temporal hypergraph drift and all-order extended
output Lie derivatives $\tilde{\mathcal{L}}_{\mathbf{f}}^i(\mathbf{L}(t)\mathbf{x})$, establishes
the all-order trajectory chain rule and indistinguishability jet equality, proves the all-order
covector recursion $\mathbf{N}_{i+1}(\mathbf{x}, t) = \tilde{\mathcal{L}}_{\mathbf{f}}
\mathbf{N}_i(\mathbf{x}, t) + \mathbf{N}_i(\mathbf{x}, t) D_{\mathbf{x}}\mathbf{f}(\mathbf{x},
t)$ via Schwarz symmetry of mixed $(x, t)$ second derivatives, derives repaired local and global
weak observability rank sufficiency criteria (Proposition 4, Corollary 5, Corollary 6), proves the
exact Kalman rank equivalence in the time-invariant linear case, defines the homogeneous literal
observability matrix `homoPaperObservabilityMatrix`, refutes both necessity (Proposition 4,
Corollary 5, Corollary 6, and repaired `lieObservabilityMatrix`) and sufficiency of the literal
recurrence (Proposition 4 and Corollary 5) via explicit linear time-varying counterexamples,
exhibits a non-degenerate $3$-node, $3$-uniform nonlinear observable witness with $q = 2 < 3 = n$
sensors, and formalizes greedy sensor node selection for Section IV (lines 432–434).
-/

public section

open scoped ContDiff Finset Matrix Matrix.Norms.Operator Topology

namespace Papers.arxiv_2408_12085

/-! ### Section 1: Joint Smoothness, Trajectory Jet Equality, and All-Order Covector Recursion -/

/-- If every active order tensor `A j` (`j ∈ [2, k]`) has $C^\infty$ entries in time `t`, then the
uncurried temporal hypergraph drift `(x, t) ↦ temporalHypergraphDrift A k x t` is jointly
$C^\infty$. -/
theorem contDiff_temporalHypergraphDrift_uncurry {n : ℕ}
    {A : (j : ℕ) → ℝ → CubicTensor j n ℝ} {k : ℕ}
    (hA : ∀ j ∈ Finset.Icc 2 k, ∀ idx, ContDiff ℝ ∞ (fun t ↦ A j t idx)) :
    ContDiff ℝ ∞ (Function.uncurry (temporalHypergraphDrift A k)) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  simp only [Function.uncurry_def, temporalHypergraphDrift_apply]
  refine ContDiff.sum fun j hj ↦ ?_
  have hj0 : 0 < j := Nat.lt_of_lt_of_le Nat.zero_lt_two (Finset.mem_Icc.mp hj).1
  have heq : (fun p : (Fin n → ℝ) × ℝ ↦ (A j p.2).vecContract p.1 i) = fun p ↦
      ∑ idx : Fin j → Fin n, if idx ⟨0, hj0⟩ = i then
        A j p.2 idx * ∏ l ∈ Finset.univ.erase ⟨0, hj0⟩, p.1 (idx l) else 0 :=
    funext fun p ↦ CubicTensor.vecContract_apply_of_pos hj0 (A j p.2) p.1 i
  rw [heq]
  refine ContDiff.sum fun idx _ ↦ ?_
  split_ifs
  · refine ((hA j hj idx).comp contDiff_snd).mul ?_
    have hprod_eq : (fun p : (Fin n → ℝ) × ℝ ↦ ∏ l ∈ Finset.univ.erase ⟨0, hj0⟩, p.1 (idx l)) =
        ∏ l ∈ Finset.univ.erase ⟨0, hj0⟩, fun p : (Fin n → ℝ) × ℝ ↦ p.1 (idx l) :=
      funext fun p ↦ (Finset.prod_apply p (Finset.univ.erase ⟨0, hj0⟩)
        (fun l (q : (Fin n → ℝ) × ℝ) ↦ q.1 (idx l))).symm
    rw [hprod_eq]
    refine Finset.prod_induction (fun l ↦ fun p : (Fin n → ℝ) × ℝ ↦ p.1 (idx l))
      (fun f : (Fin n → ℝ) × ℝ → ℝ ↦ ContDiff ℝ ∞ f)
      (fun _ _ ha hb ↦ ha.mul hb) contDiff_const fun l _ ↦ ?_
    exact contDiff_pi.mp contDiff_fst (idx l)
  · exact contDiff_const

private lemma contDiff_obsOutputLieDeriv_coord {n q : ℕ}
    {A : (j : ℕ) → ℝ → CubicTensor j n ℝ} {L : ℝ → Matrix (Fin q) (Fin n) ℝ} {k : ℕ}
    (hA : ∀ j ∈ Finset.Icc 2 k, ∀ idx, ContDiff ℝ ∞ (fun t ↦ A j t idx))
    (hL : ∀ r c, ContDiff ℝ ∞ (fun t ↦ L t r c)) (i : ℕ) (r : Fin q) :
    ContDiff ℝ ∞ (fun p : (Fin n → ℝ) × ℝ ↦ obsOutputLieDeriv A L k i p.1 p.2 r) := by
  induction i generalizing r with
  | zero =>
    change ContDiff ℝ ∞ (fun p : (Fin n → ℝ) × ℝ ↦ ∑ c : Fin n, L p.2 r c * p.1 c)
    exact ContDiff.sum fun c _ ↦
      ((hL r c).comp contDiff_snd).mul (contDiff_pi.mp contDiff_fst c)
  | succ i ih =>
    let g : (Fin n → ℝ) × ℝ → ℝ := fun p ↦ obsOutputLieDeriv A L k i p.1 p.2 r
    have hg : ContDiff ℝ ∞ g := ih r
    have hdiff_g : Differentiable ℝ g := hg.differentiable (by simp)
    have hdir : ∀ p : (Fin n → ℝ) × ℝ,
        obsOutputLieDeriv A L k (i + 1) p.1 p.2 r =
          fderiv ℝ g p (temporalHypergraphDrift A k p.1 p.2, (1 : ℝ)) := by
      intro p
      have hGp : HasFDerivAt g (fderiv ℝ g p) p := (hdiff_g p).hasFDerivAt
      have ht : HasDerivAt (fun s : ℝ ↦ g (p.1, s))
          (fderiv ℝ g p ((0 : Fin n → ℝ), (1 : ℝ))) p.2 :=
        hGp.comp_hasDerivAt (f := fun s : ℝ ↦ (p.1, s)) p.2
          ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
      have hGp' : HasFDerivAt g (fderiv ℝ g p) ((fun y : Fin n → ℝ ↦ (y, p.2)) p.1) := hGp
      have hy : HasFDerivAt (g ∘ fun y : Fin n → ℝ ↦ (y, p.2))
          ((fderiv ℝ g p).comp ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).prod 0)) p.1 :=
        HasFDerivAt.comp p.1 hGp'
          ((hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1))
      rw [obsOutputLieDeriv_succ, extVecLieDeriv_apply]
      have hsplit : deriv (fun s ↦ obsOutputLieDeriv A L k i p.1 s r) p.2 +
          fderiv ℝ (fun y ↦ obsOutputLieDeriv A L k i y p.2 r) p.1
            (temporalHypergraphDrift A k p.1 p.2) =
          deriv (fun s ↦ g (p.1, s)) p.2 +
            fderiv ℝ (g ∘ fun y : Fin n → ℝ ↦ (y, p.2)) p.1
              (temporalHypergraphDrift A k p.1 p.2) := rfl
      rw [hsplit, ht.deriv, hy.fderiv, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
        zero_apply, add_comm, ← (fderiv ℝ g p).map_add]
      congr 1; ext <;> simp
    have heq : (fun p : (Fin n → ℝ) × ℝ ↦ obsOutputLieDeriv A L k (i + 1) p.1 p.2 r) =
        fun p ↦ fderiv ℝ g p (temporalHypergraphDrift A k p.1 p.2, (1 : ℝ)) :=
      funext hdir
    rw [heq]
    have hfd_cd : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by decide)
    exact hfd_cd.clm_apply
      ((contDiff_temporalHypergraphDrift_uncurry hA).prodMk contDiff_const)

/-- If `A` and `L` have $C^\infty$ entries in time `t`, then for every order `i : ℕ`, the
uncurried $i$-th extended output Lie derivative `(x, t) ↦ obsOutputLieDeriv A L k i x t` is
jointly $C^\infty$. -/
theorem contDiff_obsOutputLieDeriv {n q : ℕ}
    {A : (j : ℕ) → ℝ → CubicTensor j n ℝ} {L : ℝ → Matrix (Fin q) (Fin n) ℝ} {k : ℕ}
    (hA : ∀ j ∈ Finset.Icc 2 k, ∀ idx, ContDiff ℝ ∞ (fun t ↦ A j t idx))
    (hL : ∀ r c, ContDiff ℝ ∞ (fun t ↦ L t r c)) (i : ℕ) :
    ContDiff ℝ ∞ (Function.uncurry (obsOutputLieDeriv A L k i)) :=
  contDiff_pi.mpr fun r ↦ contDiff_obsOutputLieDeriv_coord hA hL i r

/-- **All-order trajectory chain rule**: along any output trajectory `x` on `[t₀, t₁]`, the time
derivative of `s ↦ obsOutputLieDeriv A L k i (x s) s` at `t ∈ [t₀, t₁]` equals
`obsOutputLieDeriv A L k (i + 1) (x t) t`. -/
theorem IsOutputTrajectoryOn.hasDerivAt_obsOutputLieDeriv {n q : ℕ}
    {A : (j : ℕ) → ℝ → CubicTensor j n ℝ} {L : ℝ → Matrix (Fin q) (Fin n) ℝ} {k : ℕ}
    (hA : ∀ j ∈ Finset.Icc 2 k, ∀ idx, ContDiff ℝ ∞ (fun t ↦ A j t idx))
    (hL : ∀ r c, ContDiff ℝ ∞ (fun t ↦ L t r c))
    {x : ℝ → (Fin n → ℝ)} {t₀ t₁ t : ℝ}
    (hx : IsOutputTrajectoryOn A k x t₀ t₁) (ht : t ∈ Set.Icc t₀ t₁) (i : ℕ) :
    HasDerivAt (fun s ↦ obsOutputLieDeriv A L k i (x s) s)
      (obsOutputLieDeriv A L k (i + 1) (x t) t) t := by
  rw [obsOutputLieDeriv_succ]
  refine hasDerivAt_comp_extVecLieDeriv (hx.2 t ht) fun r ↦ ?_
  exact ((contDiff_obsOutputLieDeriv_coord hA hL i r).differentiable (by simp)) (x t, t)

/-- If initial states `x₀, x₁` produce indistinguishable outputs over `[t₀, t₁]` for a smooth
system `(A, L, k)`, then all extended output Lie derivatives agree at `(x₀, t₀)` and `(x₁, t₀)`. -/
theorem AreOutputsIndistinguishableOn.obsOutputLieDeriv_eq {n q : ℕ}
    {A : (j : ℕ) → ℝ → CubicTensor j n ℝ} {L : ℝ → Matrix (Fin q) (Fin n) ℝ} {k : ℕ}
    (hA : ∀ j ∈ Finset.Icc 2 k, ∀ idx, ContDiff ℝ ∞ (fun t ↦ A j t idx))
    (hL : ∀ r c, ContDiff ℝ ∞ (fun t ↦ L t r c))
    {x₀ x₁ : Fin n → ℝ} {t₀ t₁ : ℝ}
    (hind : AreOutputsIndistinguishableOn A L k x₀ x₁ t₀ t₁) (i : ℕ) :
    obsOutputLieDeriv A L k i x₀ t₀ = obsOutputLieDeriv A L k i x₁ t₀ := by
  rcases hind with ⟨xa, xb, hxa, hxb, h0, h1, hout⟩
  have hall : ∀ m : ℕ, ∀ t ∈ Set.Icc t₀ t₁,
      obsOutputLieDeriv A L k m (xa t) t = obsOutputLieDeriv A L k m (xb t) t := by
    intro m
    induction m with
    | zero => intro t ht; exact hout t ht
    | succ m ih =>
      intro t ht
      have hda := (hxa.hasDerivAt_obsOutputLieDeriv hA hL ht m).hasDerivWithinAt
        (s := Set.Icc t₀ t₁)
      have hdb := (hxb.hasDerivAt_obsOutputLieDeriv hA hL ht m).hasDerivWithinAt
        (s := Set.Icc t₀ t₁)
      have hda' := hda.congr (fun s hs ↦ (ih s hs).symm) (ih t ht).symm
      exact (uniqueDiffOn_Icc hxa.1 t ht).eq_deriv _ hda' hdb
  simpa [h0, h1] using hall i t₀ ⟨le_rfl, hxa.1.le⟩

/-- Indistinguishable initial states `x₀, x₁` on `[t₀, t₁]` have identical output jet vectors
`obsOutputJet A L k x₀ t₀ = obsOutputJet A L k x₁ t₀`. -/
theorem AreOutputsIndistinguishableOn.obsOutputJet_eq {n q : ℕ}
    {A : (j : ℕ) → ℝ → CubicTensor j n ℝ} {L : ℝ → Matrix (Fin q) (Fin n) ℝ} {k : ℕ}
    (hA : ∀ j ∈ Finset.Icc 2 k, ∀ idx, ContDiff ℝ ∞ (fun t ↦ A j t idx))
    (hL : ∀ r c, ContDiff ℝ ∞ (fun t ↦ L t r c))
    {x₀ x₁ : Fin n → ℝ} {t₀ t₁ : ℝ}
    (hind : AreOutputsIndistinguishableOn A L k x₀ x₁ t₀ t₁) :
    obsOutputJet A L k x₀ t₀ = obsOutputJet A L k x₁ t₀ :=
  funext fun p ↦ congrFun (hind.obsOutputLieDeriv_eq hA hL p.1.val) p.2

/-- **All-order covector Lie-derivative recursion**: for a symmetric smooth temporal tensor family
`A` and smooth output matrix `L`, every observability block satisfies
`lieObsBlock A L k (i + 1) x t = covectorObsStep A k (lieObsBlock A L k i) x t`. -/
theorem IsSymmetricTemporalFamily.lieObsBlock_succ_eq_covectorObsStep {n q : ℕ}
    {A : (j : ℕ) → ℝ → CubicTensor j n ℝ} {k : ℕ} (hA_symm : IsSymmetricTemporalFamily A k)
    (hA : ∀ j ∈ Finset.Icc 2 k, ∀ idx, ContDiff ℝ ∞ (fun t ↦ A j t idx))
    {L : ℝ → Matrix (Fin q) (Fin n) ℝ}
    (hL : ∀ r c, ContDiff ℝ ∞ (fun t ↦ L t r c))
    (i : ℕ) (x : Fin n → ℝ) (t : ℝ) :
    lieObsBlock A L k (i + 1) x t = covectorObsStep A k (lieObsBlock A L k i) x t := by
  ext r c
  rw [lieObsBlock_apply, covectorObsStep_apply, paperObsStep_apply]
  let g : (Fin n → ℝ) × ℝ → ℝ := fun p ↦ obsOutputLieDeriv A L k i p.1 p.2 r
  let v : Fin n → ℝ := Pi.single c 1
  let f : (Fin n → ℝ) → (Fin n → ℝ) := fun y ↦ temporalHypergraphDrift A k y t
  let h : (Fin n → ℝ) → ℝ := fun y ↦ g (y, t)
  have hg : ContDiff ℝ ∞ g := contDiff_obsOutputLieDeriv_coord hA hL i r
  have hfd_g : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by decide)
  have hdg : Differentiable ℝ (fderiv ℝ g) := hfd_g.differentiable (by simp)
  have hsymm_xt : IsSymmSndFDerivAt ℝ g (x, t) := hg.contDiffAt.isSymmSndFDerivAt (by simp)
  have hh_cd : ContDiff ℝ ∞ h := hg.comp (contDiff_id.prodMk contDiff_const)
  have hh_c2 : ContDiff ℝ 2 h := hh_cd.of_le (by decide)
  have hfd_h : ContDiff ℝ ∞ (fderiv ℝ h) := hh_cd.fderiv_right (by decide)
  have hdh : Differentiable ℝ (fderiv ℝ h) := hfd_h.differentiable (by simp)
  have hdt_eq : ∀ y : Fin n → ℝ,
      deriv (fun s ↦ g (y, s)) t = fderiv ℝ g (y, t) ((0 : Fin n → ℝ), (1 : ℝ)) := by
    intro y
    have hG : HasFDerivAt g (fderiv ℝ g (y, t)) (y, t) :=
      ((hg.differentiable (by simp)) (y, t)).hasFDerivAt
    have hdt : HasDerivAt (fun s ↦ g (y, s))
        (fderiv ℝ g (y, t) ((0 : Fin n → ℝ), (1 : ℝ))) t :=
      hG.comp_hasDerivAt (f := fun s : ℝ ↦ (y, s)) t
        ((hasDerivAt_const t y).prodMk (hasDerivAt_id t))
    exact hdt.deriv
  have hdx_eq : ∀ (y : Fin n → ℝ) (s : ℝ),
      fderiv ℝ (fun z ↦ g (z, s)) y v = fderiv ℝ g (y, s) (v, (0 : ℝ)) := by
    intro y s
    have hG : HasFDerivAt g (fderiv ℝ g (y, s)) ((fun z : Fin n → ℝ ↦ (z, s)) y) :=
      ((hg.differentiable (by simp)) (y, s)).hasFDerivAt
    have hdx : HasFDerivAt (g ∘ fun z : Fin n → ℝ ↦ (z, s))
        ((fderiv ℝ g (y, s)).comp ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).prod 0)) y :=
      HasFDerivAt.comp y hG ((hasFDerivAt_id y).prodMk (hasFDerivAt_const s y))
    change fderiv ℝ (g ∘ fun z : Fin n → ℝ ↦ (z, s)) y v = _
    rw [hdx.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, zero_apply]
  have hrow_eq : (fun y ↦ obsOutputLieDeriv A L k (i + 1) y t r) =
      (fun y ↦ deriv (fun s ↦ g (y, s)) t) + scalarLieDeriv f h := by
    funext y
    rw [obsOutputLieDeriv_succ, extVecLieDeriv_apply, Pi.add_apply, scalarLieDeriv_eq_fderiv]
  have h1 : HasFDerivAt (fun y ↦ deriv (fun s ↦ g (y, s)) t)
      (((ContinuousLinearMap.apply ℝ ℝ ((0 : Fin n → ℝ), (1 : ℝ))).comp
        (fderiv ℝ (fderiv ℝ g) (x, t))).comp
        ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).prod 0)) x := by
    have hFd : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) (x, t))
        ((fun y : Fin n → ℝ ↦ (y, t)) x) :=
      (hdg (x, t)).hasFDerivAt
    have hcomp := ((ContinuousLinearMap.apply ℝ ℝ ((0 : Fin n → ℝ), (1 : ℝ))).hasFDerivAt).comp x
      (HasFDerivAt.comp x hFd ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)))
    have hfeq : (⇑(ContinuousLinearMap.apply ℝ ℝ ((0 : Fin n → ℝ), (1 : ℝ))) ∘
        fderiv ℝ g ∘ fun y : Fin n → ℝ ↦ (id y, t)) =
        fun y ↦ deriv (fun s ↦ g (y, s)) t :=
      funext fun y ↦ (hdt_eq y).symm
    rwa [hfeq] at hcomp
  have h2 : DifferentiableAt ℝ (scalarLieDeriv f h) x := by
    have hsc : scalarLieDeriv f h = fun y ↦ fderiv ℝ h y (f y) := rfl
    rw [hsc]
    exact (hdh x).clm_apply ((differentiable_temporalHypergraphDrift A k t) x)
  rw [hrow_eq, fderiv_add h1.differentiableAt h2, add_apply, h1.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, zero_apply]
  rw [← covectorLieDeriv_fderiv_eq_fderiv_scalarLieDeriv
    ((differentiable_temporalHypergraphDrift A k t) x) hh_c2.contDiffAt,
    covectorLieDeriv_apply, hsymm_xt (v, (0 : ℝ)) ((0 : Fin n → ℝ), (1 : ℝ))]
  have h3 : HasDerivAt (fun s ↦ lieObsBlock A L k i x s r c)
      (fderiv ℝ (fderiv ℝ g) (x, t) ((0 : Fin n → ℝ), (1 : ℝ)) (v, (0 : ℝ))) t := by
    have hFd : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) (x, t)) (x, t) :=
      (hdg (x, t)).hasFDerivAt
    have hcurve : HasDerivAt (fun s : ℝ ↦ (x, s)) ((0 : Fin n → ℝ), (1 : ℝ)) t :=
      ((hasFDerivAt_const x t).prodMk (hasFDerivAt_id t)).hasDerivAt
    have hcomp := ((ContinuousLinearMap.apply ℝ ℝ (v, (0 : ℝ))).hasFDerivAt).comp_hasDerivAt
      (f := fun s : ℝ ↦ fderiv ℝ g (x, s)) t
      (hFd.comp_hasDerivAt (f := fun s : ℝ ↦ (x, s)) t hcurve)
    have hfeq : (⇑(ContinuousLinearMap.apply ℝ ℝ (v, (0 : ℝ))) ∘
        fun s : ℝ ↦ fderiv ℝ g (x, s)) =
        fun s ↦ lieObsBlock A L k i x s r c :=
      funext fun s ↦ (hdx_eq x s).symm
    simpa [hfeq] using hcomp
  have h4 : HasFDerivAt (fun y ↦ lieObsBlock A L k i y t r c)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ h) x)) x := by
    have hcomp := ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt).comp x (hdh x).hasFDerivAt
    have hfeq : ((ContinuousLinearMap.apply ℝ ℝ v) ∘ fderiv ℝ h) =
        fun y ↦ lieObsBlock A L k i y t r c := rfl
    rwa [hfeq] at hcomp
  rw [h3.deriv, h4.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  have h5 : fderiv ℝ h x (fderiv ℝ f x v) =
      (lieObsBlock A L k i x t * temporalDriftJacobian A k x t) r c := by
    rw [hA_symm.fderiv_temporalHypergraphDrift_apply x v t,
      ← stateJacobianMatrix_mulVec_apply (obsOutputLieDeriv A L k i) x _ t r,
      ← lieObsBlock_def, Matrix.mulVec_mulVec]
    simp [v, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [h5]; ring

/-! ### Section 2: Local Injectivity and Nonlinear / Homogeneous Rank Criteria -/

private lemma exists_injOn_of_hasStrictFDerivAt_injective_aux
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : E → G} {x₀ : E} {F' : E →L[ℝ] G}
    (hF : HasStrictFDerivAt F F' x₀) (hinj : Function.Injective F') :
    ∃ U ∈ nhds x₀, Set.InjOn F U := by
  have hker : LinearMap.ker F'.toLinearMap = ⊥ := LinearMap.ker_eq_bot.mpr hinj
  obtain ⟨K, hKpos, hK⟩ := LinearMap.exists_antilipschitzWith F'.toLinearMap hker
  have hK_real : (0 : ℝ) < K := NNReal.coe_pos.mpr hKpos
  let ε : ℝ := (2 * (K : ℝ))⁻¹
  have hε : 0 < ε := inv_pos.mpr (mul_pos two_pos hK_real)
  have hlo : ∀ᶠ p : E × E in nhds (x₀, x₀),
      ‖F p.1 - F p.2 - F' (p.1 - p.2)‖ ≤ ε * ‖p.1 - p.2‖ :=
    hF.isLittleO.def hε
  rw [nhds_prod_eq] at hlo
  obtain ⟨U₁, hU₁, U₂, hU₂, hU₁₂⟩ := Filter.eventually_prod_iff.mp hlo
  refine ⟨Set.ofPred U₁ ∩ Set.ofPred U₂, Filter.inter_mem hU₁ hU₂, fun x hx y hy hFxy ↦ ?_⟩
  have herr : ‖F x - F y - F' (x - y)‖ ≤ ε * ‖x - y‖ := hU₁₂ hx.1 hy.2
  have hF'xy : ‖F' (x - y)‖ ≤ ε * ‖x - y‖ := by
    have heq : F' (x - y) = -(F x - F y - F' (x - y)) := by simp [hFxy]
    rw [heq, norm_neg]; exact herr
  have hdist : ‖x - y‖ ≤ (K : ℝ) * ‖F' (x - y)‖ := by
    have hd := hK.le_mul_dist x y
    rwa [dist_eq_norm, dist_eq_norm, ← map_sub] at hd
  have hle : ‖x - y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
    calc
      ‖x - y‖ ≤ (K : ℝ) * ‖F' (x - y)‖ := hdist
      _ ≤ (K : ℝ) * (ε * ‖x - y‖) := mul_le_mul_of_nonneg_left hF'xy hK_real.le
      _ = (1 / 2 : ℝ) * ‖x - y‖ := by
        dsimp [ε]; field_simp [hK_real.ne']
  have hnorm0 : ‖x - y‖ = 0 := le_antisymm (by linarith [norm_nonneg (x - y)]) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- Inverse-function local injectivity for maps `F : (Fin n → ℝ) → (ι → ℝ)` with injective strict
Fréchet derivative `F'` at `x₀`: `F` is injective on some neighborhood `U ∈ nhds x₀`. -/
theorem exists_injOn_of_hasStrictFDerivAt_injective {n : ℕ} {ι : Type*} [Finite ι]
    {F : (Fin n → ℝ) → (ι → ℝ)} {x₀ : Fin n → ℝ}
    {F' : (Fin n → ℝ) →L[ℝ] (ι → ℝ)}
    (hF : HasStrictFDerivAt F F' x₀) (hinj : Function.Injective F') :
    ∃ U ∈ nhds x₀, Set.InjOn F U := by
  let _ := Fintype.ofFinite ι
  exact exists_injOn_of_hasStrictFDerivAt_injective_aux hF hinj

/-- **Repaired Proposition 4 (Local Weak Observability Sufficiency)**: if `A` and `L` are smooth
($C^\infty$) in time and `(lieObservabilityMatrix A L k x₀ t₀).rank = n`, then `(A, L, k)` is
locally weakly observable at `(x₀, t₀)`. -/
theorem isLocallyWeaklyObservableAt_of_rank_lieObservabilityMatrix {n q : ℕ}
    {A : (j : ℕ) → ℝ → CubicTensor j n ℝ} {L : ℝ → Matrix (Fin q) (Fin n) ℝ} {k : ℕ}
    (hA : ∀ j ∈ Finset.Icc 2 k, ∀ idx, ContDiff ℝ ∞ (fun t ↦ A j t idx))
    (hL : ∀ r c, ContDiff ℝ ∞ (fun t ↦ L t r c))
    (x₀ : Fin n → ℝ) (t₀ : ℝ)
    (hrank : (lieObservabilityMatrix A L k x₀ t₀).rank = n) :
    IsLocallyWeaklyObservableAt A L k x₀ t₀ := by
  let F : (Fin n → ℝ) → (Fin n × Fin q → ℝ) := fun y ↦ obsOutputJet A L k y t₀
  have hF_cd : ContDiff ℝ ∞ F := contDiff_pi.mpr fun p ↦
    (contDiff_obsOutputLieDeriv_coord hA hL p.1.val p.2).comp (contDiff_id.prodMk contDiff_const)
  have hF_strict : HasStrictFDerivAt F (fderiv ℝ F x₀) x₀ :=
    hF_cd.hasStrictFDerivAt (by simp)
  have hdiff_coord : ∀ (i : Fin n) (r : Fin q),
      DifferentiableAt ℝ (fun y ↦ obsOutputLieDeriv A L k i.val y t₀ r) x₀ := fun i r ↦
    ((contDiff_obsOutputLieDeriv_coord hA hL i.val r).comp
      (contDiff_id.prodMk contDiff_const)).differentiable (by simp) x₀
  have hmul_inj : Function.Injective (lieObservabilityMatrix A L k x₀ t₀).mulVec := by
    have hiff := Matrix.rank_eq_card_iff_mulVec_injective (lieObservabilityMatrix A L k x₀ t₀)
    rw [Fintype.card_fin] at hiff
    exact hiff.mp hrank
  have hf'_inj : Function.Injective (fderiv ℝ F x₀) := by
    intro v w hvw
    apply hmul_inj
    rw [← fderiv_obsOutputJet_apply A L k hdiff_coord v,
      ← fderiv_obsOutputJet_apply A L k hdiff_coord w]
    exact hvw
  obtain ⟨U, hU, hinj⟩ := exists_injOn_of_hasStrictFDerivAt_injective hF_strict hf'_inj
  refine ⟨U, hU, fun x₁ hx₁ t₁ _ hind ↦ ?_⟩
  exact hinj (mem_of_mem_nhds hU) hx₁ (hind.obsOutputJet_eq hA hL)

/-- **Repaired Proposition 4 (Global Weak Observability Sufficiency)**: if `A` and `L` are smooth
($C^\infty$) in time and `(lieObservabilityMatrix A L k x₀ t₀).rank = n` for all `x₀` and `t₀ > 0`,
then `(A, L, k)` is weakly observable. -/
theorem isWeaklyObservable_of_rank_lieObservabilityMatrix {n q : ℕ}
    {A : (j : ℕ) → ℝ → CubicTensor j n ℝ} {L : ℝ → Matrix (Fin q) (Fin n) ℝ} {k : ℕ}
    (hA : ∀ j ∈ Finset.Icc 2 k, ∀ idx, ContDiff ℝ ∞ (fun t ↦ A j t idx))
    (hL : ∀ r c, ContDiff ℝ ∞ (fun t ↦ L t r c))
    (hrank : ∀ (x₀ : Fin n → ℝ), ∀ t₀ > 0, (lieObservabilityMatrix A L k x₀ t₀).rank = n) :
    IsWeaklyObservable A L k :=
  fun x₀ t₀ ht₀ ↦
    isLocallyWeaklyObservableAt_of_rank_lieObservabilityMatrix hA hL x₀ t₀ (hrank x₀ t₀ ht₀)

private lemma contDiff_of_homogeneous {n k : ℕ}
    {A : (j : ℕ) → ℝ → CubicTensor j n ℝ}
    (hA_hom : ∀ j ∈ Finset.Icc 2 k, j ≠ k → ∀ t, A j t = 0)
    (hA_k : ∀ idx, ContDiff ℝ ∞ (fun t ↦ A k t idx)) :
    ∀ j ∈ Finset.Icc 2 k, ∀ idx, ContDiff ℝ ∞ (fun t ↦ A j t idx) := by
  intro j hj idx
  by_cases hjk : j = k
  · subst hjk; exact hA_k idx
  · have hzero : (fun t ↦ A j t idx) = fun _ ↦ 0 :=
      funext fun t ↦ by rw [hA_hom j hj hjk t]; rfl
    rw [hzero]; exact contDiff_const

/-- **Repaired Corollary 5 (Homogeneous Local Weak Observability Sufficiency)**: for a smooth
$k$-uniform temporal hypergraph (`2 ≤ k`, `A j t = 0` for `j ≠ k`), full rank `n` of
`homoLieObservabilityMatrix (A k) L x₀ t₀` implies local weak observability at `(x₀, t₀)`. -/
theorem isLocallyWeaklyObservableAt_of_rank_homoLieObservabilityMatrix {n q k : ℕ}
    {A : (j : ℕ) → ℝ → CubicTensor j n ℝ} {L : ℝ → Matrix (Fin q) (Fin n) ℝ}
    (hk : 2 ≤ k) (hA_hom : ∀ j ∈ Finset.Icc 2 k, j ≠ k → ∀ t, A j t = 0)
    (hA_k : ∀ idx, ContDiff ℝ ∞ (fun t ↦ A k t idx))
    (hL : ∀ r c, ContDiff ℝ ∞ (fun t ↦ L t r c))
    (x₀ : Fin n → ℝ) (t₀ : ℝ)
    (hrank : (homoLieObservabilityMatrix (A k) L x₀ t₀).rank = n) :
    IsLocallyWeaklyObservableAt A L k x₀ t₀ := by
  rw [← lieObservabilityMatrix_eq_homoLieObservabilityMatrix A L hk hA_hom x₀ t₀] at hrank
  exact isLocallyWeaklyObservableAt_of_rank_lieObservabilityMatrix
    (contDiff_of_homogeneous hA_hom hA_k) hL x₀ t₀ hrank

/-- **Repaired Corollary 5 (Homogeneous Global Weak Observability Sufficiency)**: for a smooth
$k$-uniform temporal hypergraph (`2 ≤ k`), full rank `n` of `homoLieObservabilityMatrix` for
all `x₀` and `t₀ > 0` implies weak observability. -/
theorem isWeaklyObservable_of_rank_homoLieObservabilityMatrix {n q k : ℕ}
    {A : (j : ℕ) → ℝ → CubicTensor j n ℝ} {L : ℝ → Matrix (Fin q) (Fin n) ℝ}
    (hk : 2 ≤ k) (hA_hom : ∀ j ∈ Finset.Icc 2 k, j ≠ k → ∀ t, A j t = 0)
    (hA_k : ∀ idx, ContDiff ℝ ∞ (fun t ↦ A k t idx))
    (hL : ∀ r c, ContDiff ℝ ∞ (fun t ↦ L t r c))
    (hrank : ∀ (x₀ : Fin n → ℝ), ∀ t₀ > 0, (homoLieObservabilityMatrix (A k) L x₀ t₀).rank = n) :
    IsWeaklyObservable A L k :=
  fun x₀ t₀ ht₀ ↦ isLocallyWeaklyObservableAt_of_rank_homoLieObservabilityMatrix
    hk hA_hom hA_k hL x₀ t₀ (hrank x₀ t₀ ht₀)

/-! ### Section 3: Linear Systems (`k = 2`), Constant Equivalence, Counterexamples & Witness -/

/-- **Repaired Corollary 6 (Time-Varying Linear Local Weak Observability Sufficiency)**: for $k = 2$
with smooth `A 2` and `L`, if `(linearObservabilityMatrix (A 2) L t₀).rank = n`, then `(A, L, 2)` is
locally weakly observable at `(x₀, t₀)` (with global separation neighborhood `U = Set.univ`). -/
theorem isLocallyWeaklyObservableAt_of_rank_linearObservabilityMatrix {n q : ℕ}
    {A : (j : ℕ) → ℝ → CubicTensor j n ℝ} {L : ℝ → Matrix (Fin q) (Fin n) ℝ}
    (hA₂ : ∀ idx, ContDiff ℝ ∞ (fun t ↦ A 2 t idx))
    (hL : ∀ r c, ContDiff ℝ ∞ (fun t ↦ L t r c))
    (x₀ : Fin n → ℝ) (t₀ : ℝ)
    (hrank : (linearObservabilityMatrix (A 2) L t₀).rank = n) :
    IsLocallyWeaklyObservableAt A L 2 x₀ t₀ := by
  have hA : ∀ j ∈ Finset.Icc 2 2, ∀ idx, ContDiff ℝ ∞ (fun t ↦ A j t idx) := by
    intro j hj idx
    have hj2 : j = 2 := le_antisymm (Finset.mem_Icc.mp hj).2 (Finset.mem_Icc.mp hj).1
    subst hj2; exact hA₂ idx
  have hinj : Function.Injective (linearObservabilityMatrix (A 2) L t₀).mulVec := by
    have hiff := Matrix.rank_eq_card_iff_mulVec_injective (linearObservabilityMatrix (A 2) L t₀)
    rw [Fintype.card_fin] at hiff
    exact hiff.mp hrank
  refine ⟨Set.univ, Filter.univ_mem, fun x₁ _ t₁ _ hind ↦ hinj (funext fun p ↦ ?_)⟩
  have hjet := congrFun (hind.obsOutputJet_eq hA hL) p
  simp only [obsOutputJet_apply, obsOutputLieDeriv_two_eq_linearObsBlock_mulVec A L hA₂ hL] at hjet
  exact hjet

/-- **Repaired Corollary 6 (Time-Varying Linear Global Weak Observability Sufficiency)**: for
$k = 2$ with smooth `A 2` and `L`, full rank `n` of `linearObservabilityMatrix (A 2) L t₀` for all
`t₀ > 0` implies weak observability. -/
theorem isWeaklyObservable_of_rank_linearObservabilityMatrix {n q : ℕ}
    {A : (j : ℕ) → ℝ → CubicTensor j n ℝ} {L : ℝ → Matrix (Fin q) (Fin n) ℝ}
    (hA₂ : ∀ idx, ContDiff ℝ ∞ (fun t ↦ A 2 t idx))
    (hL : ∀ r c, ContDiff ℝ ∞ (fun t ↦ L t r c))
    (hrank : ∀ t₀ > 0, (linearObservabilityMatrix (A 2) L t₀).rank = n) :
    IsWeaklyObservable A L 2 :=
  fun x₀ t₀ ht₀ ↦
    isLocallyWeaklyObservableAt_of_rank_linearObservabilityMatrix hA₂ hL x₀ t₀ (hrank t₀ ht₀)

private lemma mulVec_exp_smul_eq_zero_of_unobservable {n q : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} {L₀ : Matrix (Fin q) (Fin n) ℝ} {v : Fin n → ℝ}
    (hv : ∀ i : ℕ, (L₀ * M ^ i) *ᵥ v = 0) (s : ℝ) :
    L₀ *ᵥ (NormedSpace.exp (s • M) *ᵥ v) = 0 := by
  let Φ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (Fin q → ℝ) :=
    { toFun := fun B ↦ L₀ *ᵥ (B *ᵥ v)
      map_add' := fun B₁ B₂ ↦ by rw [Matrix.add_mulVec, Matrix.mulVec_add]
      map_smul' := fun c B ↦ by rw [Matrix.smul_mulVec, Matrix.mulVec_smul, RingHom.id_apply] }
  let Φc : Matrix (Fin n) (Fin n) ℝ →L[ℝ] (Fin q → ℝ) := Φ.toContinuousLinearMap
  have hsum : Summable fun i : ℕ ↦ (NormedSpace.expSeries ℝ (Matrix (Fin n) (Fin n) ℝ) i)
      fun _ ↦ s • M := NormedSpace.expSeries_summable (𝕂 := ℝ) (s • M)
  have hexp : NormedSpace.exp (s • M) =
      ∑' i : ℕ, (NormedSpace.expSeries ℝ (Matrix (Fin n) (Fin n) ℝ) i) fun _ ↦ s • M := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
    exact tsum_congr fun i ↦ (NormedSpace.expSeries_apply_eq (s • M) i).symm
  change Φc (NormedSpace.exp (s • M)) = 0
  rw [hexp]
  refine (Φc.map_tsum hsum).trans ?_
  have hterm : ∀ i : ℕ,
      Φc ((NormedSpace.expSeries ℝ (Matrix (Fin n) (Fin n) ℝ) i) fun _ ↦ s • M) = 0 := by
    intro i
    rw [NormedSpace.expSeries_apply_eq]
    change L₀ *ᵥ (((i.factorial : ℝ)⁻¹ • (s • M) ^ i) *ᵥ v) = 0
    rw [smul_pow, smul_smul, Matrix.smul_mulVec, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, hv i, smul_zero]
  simp only [hterm, tsum_zero]

/-- **Time-Invariant Linear Exact Equivalence**: for a time-invariant linear system (`A 2 t = A₂₀`
and constant `L₀`), `IsWeaklyObservable A (fun _ ↦ L₀) 2` holds if and only if the Kalman
observability matrix `linearObservabilityMatrix (fun _ ↦ A₂₀) (fun _ ↦ L₀) 0` has full rank `n`. -/
theorem isWeaklyObservable_const_two_iff_rank {n q : ℕ}
    {A : (j : ℕ) → ℝ → CubicTensor j n ℝ} {A₂₀ : CubicTensor 2 n ℝ}
    (hA₂ : ∀ t, A 2 t = A₂₀) (L₀ : Matrix (Fin q) (Fin n) ℝ) :
    IsWeaklyObservable A (fun _ ↦ L₀) 2 ↔
      (linearObservabilityMatrix (fun _ ↦ A₂₀) (fun _ ↦ L₀) 0).rank = n := by
  constructor
  · intro hobs
    by_contra hne
    let M : Matrix (Fin n) (Fin n) ℝ := A₂₀.toMatrix
    rw [linearObservabilityMatrix_const_rank_eq_iff_isObservable,
      Matrix.isObservable_iff_forall_eq_zero] at hne
    push Not at hne
    obtain ⟨v, hv, hv_ne⟩ := hne
    obtain ⟨U, hU, hU_inj⟩ := hobs 0 1 zero_lt_one
    have htend : Filter.Tendsto (fun ε : ℝ ↦ ε • v) (nhds 0) (nhds 0) := by
      have hcont : Continuous (fun ε : ℝ ↦ ε • v) := continuous_id.smul continuous_const
      simpa using hcont.tendsto (0 : ℝ)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp (htend hU)
    let ε : ℝ := δ / 2
    have hε_pos : 0 < ε := half_pos hδ_pos
    have hx₁_mem : ε • v ∈ U := hδ (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hε_pos]
      exact half_lt_self hδ_pos)
    let xb : ℝ → (Fin n → ℝ) := fun t ↦ Matrix.stateTransitionMatrix (fun _ ↦ M) t 1 *ᵥ (ε • v)
    have hxb_traj : IsOutputTrajectoryOn A 2 xb 1 2 := by
      refine ⟨by norm_num, fun t _ ↦ ?_⟩
      have hΦ := Matrix.hasDerivAt_stateTransitionMatrix_left
        (A := fun _ : ℝ ↦ M) continuous_const t 1
      let mulL : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (Fin n → ℝ) :=
        { toFun := fun B ↦ B *ᵥ (ε • v)
          map_add' := fun B₁ B₂ ↦ Matrix.add_mulVec B₁ B₂ (ε • v)
          map_smul' := fun c B ↦ Matrix.smul_mulVec c B (ε • v) }
      have hder : HasDerivAt xb
          ((M * Matrix.stateTransitionMatrix (fun _ ↦ M) t 1) *ᵥ (ε • v)) t :=
        mulL.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hΦ
      have hrhs : (M * Matrix.stateTransitionMatrix (fun _ ↦ M) t 1) *ᵥ (ε • v) =
          temporalHypergraphDrift A 2 (xb t) t := by
        rw [temporalHypergraphDrift_two, hA₂ t, Matrix.mulVec_mulVec]
      rwa [hrhs] at hder
    have hxb_init : xb 1 = ε • v := by
      dsimp [xb]
      rw [Matrix.stateTransitionMatrix_self (A := fun _ : ℝ ↦ M) continuous_const 1,
        Matrix.one_mulVec]
    have hind : AreOutputsIndistinguishableOn A (fun _ ↦ L₀) 2 0 (ε • v) 1 2 := by
      refine ⟨fun _ ↦ 0, xb, isOutputTrajectoryOn_zero A 2 (by norm_num), hxb_traj, rfl, hxb_init,
        fun t _ ↦ ?_⟩
      rw [temporalOutput_zero, temporalOutput_def]
      dsimp [xb]
      rw [Matrix.stateTransitionMatrix_const M t 1, Matrix.mulVec_smul, Matrix.mulVec_smul,
        mulVec_exp_smul_eq_zero_of_unobservable hv (t - 1), smul_zero]
    have hzero : (0 : Fin n → ℝ) = ε • v := hU_inj (ε • v) hx₁_mem 2 one_lt_two hind
    rcases smul_eq_zero.mp hzero.symm with hε0 | hv0
    · exact hε_pos.ne' hε0
    · exact hv_ne hv0
  · intro hrank
    have hA₂_eq : A 2 = fun _ ↦ A₂₀ := funext hA₂
    refine isWeaklyObservable_of_rank_linearObservabilityMatrix
      (fun idx ↦ by rw [hA₂_eq]; exact contDiff_const) (fun _ _ ↦ contDiff_const) fun t₀ _ ↦ ?_
    rw [hA₂_eq]
    have heq : linearObservabilityMatrix (fun _ ↦ A₂₀) (fun _ ↦ L₀) t₀ =
        linearObservabilityMatrix (fun _ ↦ A₂₀) (fun _ ↦ L₀) 0 := by
      ext p c; simp [linearObservabilityMatrix_apply, linearObsBlock_const]
    rwa [heq]

/-- Zero temporal hypergraph family on `n = 2` nodes for the isolated rank-drop linear
time-varying counterexample (`k = 2`). -/
@[expose] def errataObsLinearA (j : ℕ) (_ : ℝ) : CubicTensor j 2 ℝ := 0
lemma errataObsLinearA_def (j : ℕ) (t : ℝ) : errataObsLinearA j t = 0 := rfl
@[simp, grind =] theorem errataObsLinearA_apply (j : ℕ) (t : ℝ) (idx : Fin j → Fin 2) :
    errataObsLinearA j t idx = 0 := rfl

/-- Time-varying scalar-multiple sensor matrix $\mathbf{L}(t) = (t - 1)^2 \mathbf{I}_2$ vanishing
to second order at $t = 1$ and invertible for all $t \neq 1$. -/
@[expose] def errataObsLinearL (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (t - 1) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)
lemma errataObsLinearL_def (t : ℝ) :
    errataObsLinearL t = (t - 1) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl
@[simp, grind =] theorem errataObsLinearL_apply (t : ℝ) (r c : Fin 2) :
    errataObsLinearL t r c = if r = c then (t - 1) ^ 2 else 0 := by
  simp [errataObsLinearL, Matrix.one_apply]

/-- `errataObsLinearA` is a symmetric temporal tensor family up to order $k = 2$. -/
theorem isSymmetricTemporalFamily_errataObsLinearA :
    IsSymmetricTemporalFamily errataObsLinearA 2 :=
  fun _ _ _ ↦ CubicTensor.isSymmetric_zero

/-- At $t = 1$, both `linearObsBlock` blocks (`i = 0` and `i = 1`) vanish, so
`linearObservabilityMatrix (errataObsLinearA 2) errataObsLinearL 1 = 0`. -/
theorem linearObservabilityMatrix_errataObsLinear_at_one :
    linearObservabilityMatrix (errataObsLinearA 2) errataObsLinearL 1 = 0 := by
  have h0 : linearObsBlock (errataObsLinearA 2) errataObsLinearL 0 1 = 0 := by
    ext r c; simp [linearObsBlock_zero, errataObsLinearL_apply]
  have hderiv : ∀ r c, deriv (fun s ↦ errataObsLinearL s r c) 1 = 0 := by
    intro r c; simp only [errataObsLinearL_apply]
    split_ifs
    · have hd : HasDerivAt (fun s : ℝ ↦ (s - 1) ^ 2) ((2 : ℝ) * (1 - 1) ^ 1 * (1 - 0)) 1 :=
        ((hasDerivAt_id (1 : ℝ)).sub (hasDerivAt_const (1 : ℝ) (1 : ℝ))).pow 2
      simp [hd.deriv]
    · exact deriv_const (1 : ℝ) (0 : ℝ)
  ext ⟨i, r⟩ c
  fin_cases i
  · exact congrFun (congrFun h0 r) c
  · have hblk1 : linearObsBlock (errataObsLinearA 2) errataObsLinearL 1 1 r c = 0 := by
      rw [linearObsBlock_succ, h0, Matrix.zero_mul, zero_add, Matrix.of_apply]
      exact hderiv r c
    exact hblk1

/-- At $t = 1$, the linear observability matrix of `(errataObsLinearA, errataObsLinearL)` has
rank $0 < 2$. -/
theorem rank_linearObservabilityMatrix_errataObsLinear_at_one :
    (linearObservabilityMatrix (errataObsLinearA 2) errataObsLinearL 1).rank = 0 := by
  rw [linearObservabilityMatrix_errataObsLinear_at_one, Matrix.rank_zero]

/-- Despite the rank drop to $0$ at $t = 1$, `(errataObsLinearA, errataObsLinearL, 2)` is globally
weakly observable: trajectories are constant on `[t₀, t₁]`, and every non-degenerate interval
`[t₀, t₁]` contains a time $t_* \neq 1$ where $\mathbf{L}(t_*) = (t_* - 1)^2 \mathbf{I}_2$ is
invertible. -/
theorem isWeaklyObservable_errataObsLinear :
    IsWeaklyObservable errataObsLinearA errataObsLinearL 2 := by
  intro x₀ t₀ _
  refine ⟨Set.univ, Filter.univ_mem, fun x₁ _ t₁ _ hind ↦ ?_⟩
  rcases hind with ⟨xa, xb, hxa, hxb, h0, h1, hout⟩
  have hconst : ∀ x : ℝ → (Fin 2 → ℝ), IsOutputTrajectoryOn errataObsLinearA 2 x t₀ t₁ →
      ∀ t ∈ Set.Icc t₀ t₁, x t = x t₀ := by
    intro x hx t ht
    have hdiff : DifferentiableOn ℝ x (Set.Icc t₀ t₁) :=
      fun s hs ↦ (hx.2 s hs).differentiableAt.differentiableWithinAt
    have hf'0 : ∀ s ∈ Set.Icc t₀ t₁, fderivWithin ℝ x (Set.Icc t₀ t₁) s = 0 := by
      intro s hs
      have hds := (hx.2 s hs).hasDerivWithinAt (s := Set.Icc t₀ t₁)
      have hdrift : temporalHypergraphDrift errataObsLinearA 2 (x s) s = 0 := by
        ext i; simp [temporalHypergraphDrift_apply, errataObsLinearA_def]
      rw [hdrift] at hds
      simpa using hds.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hx.1 s hs)
    exact (convex_Icc t₀ t₁).is_const_of_fderivWithin_eq_zero hdiff hf'0 ht
      ⟨le_rfl, hx.1.le⟩
  let tstar : ℝ := if t₀ = 1 then t₁ else t₀
  have htstar_mem : tstar ∈ Set.Icc t₀ t₁ := by
    dsimp [tstar]; split_ifs
    · exact ⟨hxa.1.le, le_rfl⟩
    · exact ⟨le_rfl, hxa.1.le⟩
  have htstar_ne : tstar ≠ 1 := by
    dsimp [tstar]; split_ifs with h
    · linarith [hxa.1]
    · exact h
  have hout_star := hout tstar htstar_mem
  rw [hconst xa hxa tstar htstar_mem, h0, hconst xb hxb tstar htstar_mem, h1] at hout_star
  have hsq_ne : (tstar - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr htstar_ne)
  funext i
  have hi := congrFun hout_star i
  simp only [temporalOutput_apply, errataObsLinearL_def, Matrix.smul_mulVec,
    Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul] at hi
  exact mul_left_cancel₀ hsq_ne hi

/-- **Formal Case-2 Refutation of Proposition 4 & Corollary 5 (Literal Matrix Necessity)**:
under all standing hypotheses (`2 ≤ k`, `IsSymmetricTemporalFamily A k`, and $C^\infty$ smoothness
of `A` and `L`), weak observability of `(A, L, k)` does NOT imply that the paper's literal
observability matrix `paperObservabilityMatrix A L k x t` has full rank `n`, witnessed by
`(errataObsA, errataObsL)` where `IsWeaklyObservable` holds while `paperObservabilityMatrix` has
rank $1 < 2$. -/
theorem refute_prop4_cor5_paperObservabilityMatrix_necessity :
    ¬ (∀ {n q : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
        (L : ℝ → Matrix (Fin q) (Fin n) ℝ) (k : ℕ),
        2 ≤ k →
        IsSymmetricTemporalFamily A k →
        (∀ j ∈ Finset.Icc 2 k, ∀ idx, ContDiff ℝ ∞ (fun t ↦ A j t idx)) →
        (∀ r c, ContDiff ℝ ∞ (fun t ↦ L t r c)) →
        IsWeaklyObservable A L k →
        ∀ (x : Fin n → ℝ) (t : ℝ), 0 < t →
          (paperObservabilityMatrix A L k x t).rank = n) := by
  intro hall
  have hrank := hall errataObsA errataObsL 2 le_rfl isSymmetricTemporalFamily_errataObsA
    (fun _ _ _ ↦ contDiff_const) (fun _ _ ↦ contDiff_const)
    isWeaklyObservable_errataObs 0 1 zero_lt_one
  rw [paperObservabilityMatrix_errataObs_rank] at hrank
  omega

/-- **Formal Case-2 Refutation of Corollary 6 (and Proposition 4 / Corollary 5) Necessity in the
Time-Varying Case**: under all standing hypotheses (`IsSymmetricTemporalFamily A 2` and $C^\infty$
smoothness of `A 2` and `L`), weak observability of `(A, L, 2)` does NOT imply that
`linearObservabilityMatrix (A 2) L t` (or `lieObservabilityMatrix A L 2 x t`) has full rank `n`
at every `t > 0`, witnessed by `(errataObsLinearA, errataObsLinearL)` where
`IsWeaklyObservable` holds while the rank drops to $0 < 2$ at $t = 1$. -/
theorem refute_cor6_necessity :
    ¬ (∀ {n q : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
        (L : ℝ → Matrix (Fin q) (Fin n) ℝ),
        IsSymmetricTemporalFamily A 2 →
        (∀ idx, ContDiff ℝ ∞ (fun t ↦ A 2 t idx)) →
        (∀ r c, ContDiff ℝ ∞ (fun t ↦ L t r c)) →
        IsWeaklyObservable A L 2 →
        ∀ t > 0, (linearObservabilityMatrix (A 2) L t).rank = n) := by
  intro hall
  have hL_cd : ∀ r c, ContDiff ℝ ∞ (fun t ↦ errataObsLinearL t r c) := by
    intro r c; simp only [errataObsLinearL_apply]
    split_ifs
    · exact (contDiff_id.sub contDiff_const).pow 2
    · exact contDiff_const
  have hrank := hall errataObsLinearA errataObsLinearL isSymmetricTemporalFamily_errataObsLinearA
    (fun _ ↦ contDiff_const) hL_cd isWeaklyObservable_errataObsLinear 1 zero_lt_one
  rw [rank_linearObservabilityMatrix_errataObsLinear_at_one] at hrank
  omega

/-- **Formal Case-2 Refutation of Repaired `lieObservabilityMatrix` Necessity**:
under all standing hypotheses (`2 ≤ k`, `IsSymmetricTemporalFamily A k`, and $C^\infty$ smoothness
of `A` and `L`), weak observability of `(A, L, k)` does NOT imply that the repaired Lie-derivative
observability matrix `lieObservabilityMatrix A L k x t` has full rank `n` at every `x` and
`t > 0`, witnessed by `(errataObsLinearA, errataObsLinearL)` where `IsWeaklyObservable` holds
while the rank drops to $0 < 2$ at $t = 1$. -/
theorem refute_lieObservabilityMatrix_necessity :
    ¬ (∀ {n q : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
        (L : ℝ → Matrix (Fin q) (Fin n) ℝ) (k : ℕ),
        2 ≤ k →
        IsSymmetricTemporalFamily A k →
        (∀ j ∈ Finset.Icc 2 k, ∀ idx, ContDiff ℝ ∞ (fun t ↦ A j t idx)) →
        (∀ r c, ContDiff ℝ ∞ (fun t ↦ L t r c)) →
        IsWeaklyObservable A L k →
        ∀ (x : Fin n → ℝ) (t : ℝ), 0 < t →
          (lieObservabilityMatrix A L k x t).rank = n) := by
  intro hall
  have hL_cd : ∀ r c, ContDiff ℝ ∞ (fun t ↦ errataObsLinearL t r c) := by
    intro r c; simp only [errataObsLinearL_apply]
    split_ifs
    · exact (contDiff_id.sub contDiff_const).pow 2
    · exact contDiff_const
  have hrank := hall errataObsLinearA errataObsLinearL 2 le_rfl
    isSymmetricTemporalFamily_errataObsLinearA (fun _ _ _ ↦ contDiff_const) hL_cd
    isWeaklyObservable_errataObsLinear 0 1 zero_lt_one
  rw [lieObservabilityMatrix_two_eq_linearObservabilityMatrix errataObsLinearA errataObsLinearL
      (fun _ ↦ contDiff_const) hL_cd,
    rank_linearObservabilityMatrix_errataObsLinear_at_one] at hrank
  omega

/-- Order-$3$ temporal hypergraph family on $n = 3$ nodes with a single $3$-hyperedge
$e = \{0, 1, 2\}$ weighted by $t$ (`A 3 t = t • edgeWeightedTensor {Finset.univ} 1`, `A j t = 0`
for `j ≠ 3`). -/
@[expose] def obsWitnessA (j : ℕ) (t : ℝ) : CubicTensor j 3 ℝ :=
  if h : j = 3 then
    h ▸ ((t • edgeWeightedTensor ({Finset.univ} : Finset (Finset (Fin 3))) 1) : CubicTensor 3 3 ℝ)
  else 0
lemma obsWitnessA_def (j : ℕ) (t : ℝ) :
    obsWitnessA j t = if h : j = 3 then
      h ▸ ((t • edgeWeightedTensor ({Finset.univ} : Finset (Finset (Fin 3))) 1) :
        CubicTensor 3 3 ℝ)
    else 0 := rfl
@[simp, grind =] theorem obsWitnessA_three (t : ℝ) :
    obsWitnessA 3 t =
      (t • edgeWeightedTensor ({Finset.univ} : Finset (Finset (Fin 3))) 1 : CubicTensor 3 3 ℝ) :=
  rfl
@[simp, grind =] theorem obsWitnessA_of_ne {j : ℕ} (hj : j ≠ 3) (t : ℝ) :
    obsWitnessA j t = 0 :=
  dite_eq_right_iff.mpr fun h ↦ absurd h hj

/-- Two-node sensor matrix $\mathbf{L} = \begin{pmatrix} 1 & 0 & 0 \\ 0 & 1 & 0 \end{pmatrix}$
($q = 2 < 3 = n$) observing nodes $0$ and $1$. -/
@[expose] def obsWitnessL (_ : ℝ) : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, 0], ![0, 1, 0]]
lemma obsWitnessL_def (t : ℝ) : obsWitnessL t = Matrix.of ![![1, 0, 0], ![0, 1, 0]] := rfl
@[simp, grind =] theorem obsWitnessL_apply (t : ℝ) (r : Fin 2) (c : Fin 3) :
    obsWitnessL t r c = (![![(1 : ℝ), 0, 0], ![0, 1, 0]]) r c := rfl

/-- The $3$-node, $3$-uniform temporal hypergraph family `obsWitnessA` is symmetric up to
order $k = 3$. -/
theorem isSymmetricTemporalFamily_obsWitnessA : IsSymmetricTemporalFamily obsWitnessA 3 := by
  intro j _ t
  by_cases hj3 : j = 3
  · subst hj3
    rw [obsWitnessA_three]
    exact CubicTensor.isSymmetric_smul t (isSymmetric_edgeWeightedTensor _ _)
  · rw [obsWitnessA_of_ne hj3]
    exact CubicTensor.isSymmetric_zero

/-- The instantaneous output matrix `obsWitnessL 1` has rank strictly less than $n = 3$
($q = 2 < 3$). -/
theorem rank_obsWitnessL_lt : (obsWitnessL 1).rank < 3 := by
  calc
    (obsWitnessL 1).rank ≤ Fintype.card (Fin 2) := (obsWitnessL 1).rank_le_card_height
    _ = 2 := Fintype.card_fin 2
    _ < 3 := by omega

private lemma obsWitness_tensor_entry (i j k : Fin 3) :
    (edgeWeightedTensor ({Finset.univ} : Finset (Finset (Fin 3))) 1 : CubicTensor 3 3 ℝ) ![i, j,
      k] =
      if i ≠ j ∧ i ≠ k ∧ j ≠ k then 1 else 0 := by
  rw [edgeWeightedTensor_apply]
  have hiff : (#(Finset.univ.image ![i, j, k]) = 3 ∧
      Finset.univ.image ![i, j, k] ∈ ({Finset.univ} : Finset (Finset (Fin 3)))) ↔
      (i ≠ j ∧ i ≠ k ∧ j ≠ k) := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
  by_cases h : i ≠ j ∧ i ≠ k ∧ j ≠ k
  · rw [ite_eq_left_iff.mpr fun h' ↦ absurd (hiff.mpr h) h',
      ite_eq_left_iff.mpr fun h' ↦ absurd h h']
  · rw [ite_eq_right_iff.mpr fun h' ↦ absurd (hiff.mp h') h,
      ite_eq_right_iff.mpr fun h' ↦ absurd h' h]

private lemma obsWitness_matContract_row0 (c : Fin 3) :
    (edgeWeightedTensor ({Finset.univ} : Finset (Finset (Fin 3))) 1 : CubicTensor 3 3 ℝ).matContract
      ![1, 1, 1] 0 c = if c = 0 then 0 else 1 := by
  rw [matContract_three_apply, Fin.sum_univ_three]
  fin_cases c <;> simp only [obsWitness_tensor_entry] <;> norm_num

/-- At state $\mathbf{x}_0 = (1, 1, 1)^\top$ and time $t_0 = 1$, the nonlinear Lie-derivative
observability matrix `lieObservabilityMatrix obsWitnessA obsWitnessL 3 ![1, 1, 1] 1` has full
rank $3$. -/
theorem rank_lieObservabilityMatrix_obsWitness_eq_three :
    (lieObservabilityMatrix obsWitnessA obsWitnessL 3 ![1, 1, 1] 1).rank = 3 := by
  let M := lieObservabilityMatrix obsWitnessA obsWitnessL 3 ![1, 1, 1] 1
  have hiff := Matrix.rank_eq_card_iff_mulVec_injective M
  rw [Fintype.card_fin] at hiff
  rw [hiff]
  intro v w hvw
  have hblk0 : lieObsBlock obsWitnessA obsWitnessL 3 0 ![1, 1, 1] 1 = obsWitnessL 1 :=
    lieObsBlock_zero _ _ _ _ _
  have hblk1 : lieObsBlock obsWitnessA obsWitnessL 3 1 ![1, 1, 1] 1 =
      obsWitnessL 1 *
        (((3 : ℝ) - 1) •
          (edgeWeightedTensor ({Finset.univ} : Finset (Finset (Fin 3))) 1 :
            CubicTensor 3 3 ℝ).matContract ![1, 1, 1]) := by
    rw [isSymmetricTemporalFamily_obsWitnessA.lieObsBlock_one (L := obsWitnessL)
      (fun _ _ ↦ differentiableAt_const _) ![1, 1, 1],
      temporalDriftJacobian_eq_single_of_homogeneous obsWitnessA (by decide) 1
        (fun j _ hne ↦ obsWitnessA_of_ne hne 1),
      obsWitnessA_three, one_smul]
    have hzero : (Matrix.of fun r c ↦ deriv (fun s ↦ obsWitnessL s r c) 1) = 0 := by
      ext r c; simp [obsWitnessL_apply]
    rw [hzero, add_zero]
    norm_num
  have hL0 : ∀ u : Fin 3 → ℝ, (obsWitnessL 1 *ᵥ u) 0 = u 0 := fun u ↦ by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, obsWitnessL_apply]
    norm_num
  have hL1 : ∀ u : Fin 3 → ℝ, (obsWitnessL 1 *ᵥ u) 1 = u 1 := fun u ↦ by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, obsWitnessL_apply]
    norm_num
  have h00 : v 0 = w 0 := by
    have h := congrFun hvw (0, 0)
    simp only [M, Matrix.mulVec, dotProduct, lieObservabilityMatrix_apply, Fin.val_zero, hblk0] at h
    change (obsWitnessL 1 *ᵥ v) 0 = (obsWitnessL 1 *ᵥ w) 0 at h
    rwa [hL0, hL0] at h
  have h01 : v 1 = w 1 := by
    have h := congrFun hvw (0, 1)
    simp only [M, Matrix.mulVec, dotProduct, lieObservabilityMatrix_apply, Fin.val_zero, hblk0] at h
    change (obsWitnessL 1 *ᵥ v) 1 = (obsWitnessL 1 *ᵥ w) 1 at h
    rwa [hL1, hL1] at h
  have h10 : 2 * v 1 + 2 * v 2 = 2 * w 1 + 2 * w 2 := by
    have h := congrFun hvw (1, 0)
    simp only [M, Matrix.mulVec, dotProduct, lieObservabilityMatrix_apply, Fin.val_one, hblk1] at h
    change ((obsWitnessL 1 * (((3 : ℝ) - 1) •
      (edgeWeightedTensor ({Finset.univ} : Finset (Finset (Fin 3))) 1 :
        CubicTensor 3 3 ℝ).matContract ![1, 1, 1])) *ᵥ v) 0 =
      ((obsWitnessL 1 * (((3 : ℝ) - 1) •
      (edgeWeightedTensor ({Finset.univ} : Finset (Finset (Fin 3))) 1 :
        CubicTensor 3 3 ℝ).matContract ![1, 1, 1])) *ᵥ w) 0 at h
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hL0, hL0] at h
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.smul_apply, smul_eq_mul,
      obsWitness_matContract_row0] at h
    norm_num at h
    exact h
  have hv2 : v 2 = w 2 := by linarith
  funext i
  fin_cases i
  · exact h00
  · exact h01
  · exact hv2

private lemma contDiff_obsWitnessA (j : ℕ) (idx : Fin j → Fin 3) :
    ContDiff ℝ ∞ (fun t ↦ obsWitnessA j t idx) := by
  by_cases hj3 : j = 3
  · subst hj3
    have hval : (fun t ↦ obsWitnessA 3 t idx) = fun t ↦ t * obsWitnessA 3 1 idx := by
      funext t
      simp only [obsWitnessA_three, Pi.smul_apply, smul_eq_mul, one_mul]
    rw [hval]
    exact contDiff_id.mul contDiff_const
  · have hval : (fun t ↦ obsWitnessA j t idx) = fun _ ↦ 0 :=
      funext fun t ↦ by rw [obsWitnessA_of_ne hj3 t]; rfl
    rw [hval]
    exact contDiff_const

/-- **Non-Degenerate Nonlinear (`k = 3`) Local Weak Observability Witness**: the $3$-node,
$3$-uniform temporal hypergraph `(obsWitnessA, obsWitnessL, 3)` with only $q = 2 < 3 = n$ sensor
nodes is locally weakly observable at $\mathbf{x}_0 = (1, 1, 1)^\top$ and $t_0 = 1$. -/
theorem isLocallyWeaklyObservableAt_obsWitness :
    IsLocallyWeaklyObservableAt obsWitnessA obsWitnessL 3 ![1, 1, 1] 1 :=
  isLocallyWeaklyObservableAt_of_rank_lieObservabilityMatrix
    (A := obsWitnessA) (L := obsWitnessL) (k := 3)
    (fun j _ idx ↦ contDiff_obsWitnessA j idx)
    (fun _ _ ↦ contDiff_const) ![1, 1, 1] 1 rank_lieObservabilityMatrix_obsWitness_eq_three

/-! ### Section 4: Homogeneous Literal Matrix and Proposition 4 / Corollary 5 Sufficiency
  Refutations -/

/-- Single recursion step of the homogeneous ($k$-uniform) literal observability matrix
recurrence (Corollary 5):
$\frac{\partial \mathbf{N}}{\partial \mathbf{x}}\mathscr{A}_k(t)\mathbf{x}^{k-1} +
\frac{\partial \mathbf{N}}{\partial t}$. -/
@[expose] noncomputable def homoPaperObsStep {n q k : ℕ} (A_k : ℝ → CubicTensor k n ℝ)
    (N : (Fin n → ℝ) → ℝ → Matrix (Fin q) (Fin n) ℝ) (x : Fin n → ℝ) (t : ℝ) :
    Matrix (Fin q) (Fin n) ℝ :=
  Matrix.of fun r c ↦
    fderiv ℝ (fun y ↦ N y t r c) x ((A_k t).vecContract x) + deriv (fun s ↦ N x s r c) t

lemma homoPaperObsStep_def {n q k : ℕ} (A_k : ℝ → CubicTensor k n ℝ)
    (N : (Fin n → ℝ) → ℝ → Matrix (Fin q) (Fin n) ℝ) (x : Fin n → ℝ) (t : ℝ) :
    homoPaperObsStep A_k N x t = Matrix.of fun r c ↦
      fderiv ℝ (fun y ↦ N y t r c) x ((A_k t).vecContract x) +
        deriv (fun s ↦ N x s r c) t := rfl

@[simp, grind =] theorem homoPaperObsStep_apply {n q k : ℕ} (A_k : ℝ → CubicTensor k n ℝ)
    (N : (Fin n → ℝ) → ℝ → Matrix (Fin q) (Fin n) ℝ) (x : Fin n → ℝ) (t : ℝ)
    (r : Fin q) (c : Fin n) :
    homoPaperObsStep A_k N x t r c =
      fderiv ℝ (fun y ↦ N y t r c) x ((A_k t).vecContract x) +
        deriv (fun s ↦ N x s r c) t := rfl

/-- Iterated blocks $\mathbf{N}_i^{\mathrm{lit,homo}}(\mathbf{x}, t)$ generated by the
homogeneous ($k$-uniform) literal displayed recurrence in Corollary 5. -/
@[expose] noncomputable def homoPaperObsBlock {n q k : ℕ} (A_k : ℝ → CubicTensor k n ℝ)
    (L : ℝ → Matrix (Fin q) (Fin n) ℝ) : ℕ → (Fin n → ℝ) → ℝ → Matrix (Fin q) (Fin n) ℝ
  | 0, x, t => stateJacobianMatrix (temporalOutput L) x t
  | i + 1, x, t => homoPaperObsStep A_k (homoPaperObsBlock A_k L i) x t

@[simp, grind =] theorem homoPaperObsBlock_zero {n q k : ℕ} (A_k : ℝ → CubicTensor k n ℝ)
    (L : ℝ → Matrix (Fin q) (Fin n) ℝ) (x : Fin n → ℝ) (t : ℝ) :
    homoPaperObsBlock A_k L 0 x t = L t :=
  stateJacobianMatrix_temporalOutput L x t

@[simp, grind =] theorem homoPaperObsBlock_succ {n q k : ℕ} (A_k : ℝ → CubicTensor k n ℝ)
    (L : ℝ → Matrix (Fin q) (Fin n) ℝ) (i : ℕ) (x : Fin n → ℝ) (t : ℝ) :
    homoPaperObsBlock A_k L (i + 1) x t =
      homoPaperObsStep A_k (homoPaperObsBlock A_k L i) x t := rfl

/-- Stacked $nq \times n$ homogeneous ($k$-uniform) literal observability matrix built from
`homoPaperObsBlock`. -/
@[expose] noncomputable def homoPaperObservabilityMatrix {n q k : ℕ} (A_k : ℝ → CubicTensor k n ℝ)
    (L : ℝ → Matrix (Fin q) (Fin n) ℝ) (x : Fin n → ℝ) (t : ℝ) :
    Matrix (Fin n × Fin q) (Fin n) ℝ :=
  Matrix.of fun p c ↦ homoPaperObsBlock A_k L p.1.val x t p.2 c

lemma homoPaperObservabilityMatrix_def {n q k : ℕ} (A_k : ℝ → CubicTensor k n ℝ)
    (L : ℝ → Matrix (Fin q) (Fin n) ℝ) (x : Fin n → ℝ) (t : ℝ) :
    homoPaperObservabilityMatrix A_k L x t =
      Matrix.of fun p c ↦ homoPaperObsBlock A_k L p.1.val x t p.2 c := rfl

@[simp, grind =] theorem homoPaperObservabilityMatrix_apply {n q k : ℕ}
    (A_k : ℝ → CubicTensor k n ℝ) (L : ℝ → Matrix (Fin q) (Fin n) ℝ)
    (x : Fin n → ℝ) (t : ℝ) (p : Fin n × Fin q) (c : Fin n) :
    homoPaperObservabilityMatrix A_k L x t p c =
      homoPaperObsBlock A_k L p.1.val x t p.2 c := rfl

/-- When `A j t = 0` for all `j ∈ [2, k]` with `j ≠ k` (`2 ≤ k`), `paperObsBlock A L k i` reduces
to `homoPaperObsBlock (A k) L i`. -/
theorem paperObsBlock_eq_homoPaperObsBlock {n q : ℕ}
    (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (L : ℝ → Matrix (Fin q) (Fin n) ℝ)
    {k : ℕ} (hk : 2 ≤ k) (hA : ∀ j ∈ Finset.Icc 2 k, j ≠ k → ∀ t, A j t = 0)
    (i : ℕ) :
    paperObsBlock A L k i = homoPaperObsBlock (A k) L i := by
  induction i with
  | zero =>
    funext x t
    rw [paperObsBlock_zero, homoPaperObsBlock_zero]
  | succ i ih =>
    funext x t
    rw [paperObsBlock_succ, homoPaperObsBlock_succ, ih]
    ext r c
    rw [paperObsStep_apply, homoPaperObsStep_apply,
      temporalHypergraphDrift_eq_single_of_homogeneous A hk t (fun j hj hne ↦ hA j hj hne t)]

/-- **Homogeneous literal observability matrix reduction**: when `A j t = 0` for all `j ∈ [2, k]`
with `j ≠ k` (`2 ≤ k`), `paperObservabilityMatrix A L k` reduces to
`homoPaperObservabilityMatrix (A k) L`. -/
theorem paperObservabilityMatrix_eq_homoPaperObservabilityMatrix {n q : ℕ}
    (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (L : ℝ → Matrix (Fin q) (Fin n) ℝ)
    {k : ℕ} (hk : 2 ≤ k) (hA : ∀ j ∈ Finset.Icc 2 k, j ≠ k → ∀ t, A j t = 0)
    (x : Fin n → ℝ) (t : ℝ) :
    paperObservabilityMatrix A L k x t = homoPaperObservabilityMatrix (A k) L x t := by
  ext p c
  rw [paperObservabilityMatrix_apply, homoPaperObservabilityMatrix_apply,
    paperObsBlock_eq_homoPaperObsBlock A L hk hA p.1.val]

/-- Time-varying symmetric adjacency tensor of order $2$ on $n = 2$ nodes for the sufficiency
refutation of Proposition 4 and Corollary 5, with matrix
$\mathscr{A}_2(t) = \begin{pmatrix} t & -1 \\ -1 & 0 \end{pmatrix}$. -/
@[expose] def errataObsSuffA₂ (t : ℝ) : CubicTensor 2 2 ℝ :=
  CubicTensor.ofMatrix (Matrix.of ![![t, -1], ![-1, 0]])

lemma errataObsSuffA₂_def (t : ℝ) :
    errataObsSuffA₂ t = CubicTensor.ofMatrix (Matrix.of ![![t, -1], ![-1, 0]]) := rfl

@[simp, grind =] theorem errataObsSuffA₂_toMatrix (t : ℝ) :
    (errataObsSuffA₂ t).toMatrix = Matrix.of ![![t, -1], ![-1, 0]] :=
  CubicTensor.toMatrix_ofMatrix _

/-- Multi-order temporal hypergraph family on $n = 2$ nodes with `errataObsSuffA 2 t =
errataObsSuffA₂ t` and `0` for `j ≠ 2`. -/
@[expose] def errataObsSuffA (j : ℕ) (t : ℝ) : CubicTensor j 2 ℝ :=
  if h : j = 2 then h ▸ errataObsSuffA₂ t else 0

lemma errataObsSuffA_def (j : ℕ) (t : ℝ) :
    errataObsSuffA j t = if h : j = 2 then h ▸ errataObsSuffA₂ t else 0 := rfl

@[simp, grind =] theorem errataObsSuffA_two (t : ℝ) :
    errataObsSuffA 2 t = errataObsSuffA₂ t := rfl

@[simp, grind =] theorem errataObsSuffA_of_ne {j : ℕ} (hj : j ≠ 2) (t : ℝ) :
    errataObsSuffA j t = 0 :=
  dite_eq_right_iff.mpr fun h ↦ absurd h hj

/-- Time-varying single-sensor output matrix $\mathbf{L}(t) = \begin{pmatrix} 1 & t \end{pmatrix}$
on $n = 2$ nodes with $q = 1$ sensor. -/
@[expose] def errataObsSuffL (t : ℝ) : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, t]]

lemma errataObsSuffL_def (t : ℝ) : errataObsSuffL t = Matrix.of ![![1, t]] := rfl

@[simp, grind =] theorem errataObsSuffL_apply (t : ℝ) (r : Fin 1) (c : Fin 2) :
    errataObsSuffL t r c = (![![(1 : ℝ), t]]) r c := rfl

/-- The counterexample tensor family `errataObsSuffA` is symmetric up to order $k = 2$. -/
theorem isSymmetricTemporalFamily_errataObsSuffA :
    IsSymmetricTemporalFamily errataObsSuffA 2 := by
  intro j hj t
  have hj2 : j = 2 := le_antisymm (Finset.mem_Icc.mp hj).2 (Finset.mem_Icc.mp hj).1
  subst hj2
  rw [errataObsSuffA_two, errataObsSuffA₂_def, CubicTensor.isSymmetric_ofMatrix_iff]
  ext i k
  fin_cases i <;> fin_cases k <;> rfl

/-- For every state `x` and time `t`, the literal observability matrix
`paperObservabilityMatrix errataObsSuffA errataObsSuffL 2 x t` has full rank $2$ (with blocks
$\mathbf{N}_0^{\mathrm{lit}} = \begin{pmatrix} 1 & t \end{pmatrix}$ and
$\mathbf{N}_1^{\mathrm{lit}} = \begin{pmatrix} 0 & 1 \end{pmatrix}$). -/
theorem rank_paperObservabilityMatrix_errataObsSuff_eq_two (x : Fin 2 → ℝ) (t : ℝ) :
    (paperObservabilityMatrix errataObsSuffA errataObsSuffL 2 x t).rank = 2 := by
  let M := paperObservabilityMatrix errataObsSuffA errataObsSuffL 2 x t
  have hiff := Matrix.rank_eq_card_iff_mulVec_injective M
  rw [Fintype.card_fin] at hiff
  rw [hiff]
  intro v w hvw
  have hblk0 : paperObsBlock errataObsSuffA errataObsSuffL 2 0 x t = errataObsSuffL t :=
    paperObsBlock_zero _ _ _ _ _
  have hblk1 : paperObsBlock errataObsSuffA errataObsSuffL 2 1 x t = Matrix.of ![![0, 1]] := by
    rw [paperObsBlock_one]
    ext r c
    fin_cases r; fin_cases c
    · change deriv (fun _ : ℝ ↦ (1 : ℝ)) t = 0
      exact deriv_const t (1 : ℝ)
    · change deriv (fun s : ℝ ↦ s) t = 1
      exact (hasDerivAt_id t).deriv
  have h0 := congrFun hvw (0, 0)
  have h1 := congrFun hvw (1, 0)
  simp only [M, Matrix.mulVec, dotProduct, paperObservabilityMatrix_apply, Fin.val_zero,
    Fin.val_one, hblk0, hblk1, errataObsSuffL_apply, Matrix.of_apply, Fin.sum_univ_two] at h0 h1
  norm_num at h0 h1
  have hv1 : v 1 = w 1 := h1
  rw [hv1] at h0
  have hv0 : v 0 = w 0 := by linarith
  funext i; fin_cases i <;> assumption

/-- For every state `x` and time `t`, the homogeneous literal observability matrix
`homoPaperObservabilityMatrix (errataObsSuffA 2) errataObsSuffL x t` also has full rank $2$. -/
theorem rank_homoPaperObservabilityMatrix_errataObsSuff_eq_two (x : Fin 2 → ℝ) (t : ℝ) :
    (homoPaperObservabilityMatrix (errataObsSuffA 2) errataObsSuffL x t).rank = 2 := by
  have heq := paperObservabilityMatrix_eq_homoPaperObservabilityMatrix errataObsSuffA errataObsSuffL
    (k := 2) le_rfl
    (fun j hj hne _ ↦ by
      rw [Finset.Icc_self, Finset.mem_singleton] at hj
      exact absurd hj hne)
    x t
  rw [← heq]
  exact rank_paperObservabilityMatrix_errataObsSuff_eq_two x t

/-- Despite the literal observability matrix having full rank $2$ everywhere,
`(errataObsSuffA, errataObsSuffL, 2)` is NOT locally weakly observable at `(0, t₀)` for any `t₀`:
for every $\varepsilon > 0$, the nonzero trajectory
$\mathbf{x}(t) = (-t \varepsilon e^{(t^2 - t_0^2)/2},\, \varepsilon e^{(t^2 - t_0^2)/2})^\top$
produces identically zero output $\mathbf{L}(t)\mathbf{x}(t) = 0$. -/
theorem not_isLocallyWeaklyObservableAt_errataObsSuff (t₀ : ℝ) :
    ¬ IsLocallyWeaklyObservableAt errataObsSuffA errataObsSuffL 2 0 t₀ := by
  rintro ⟨U, hU, hobs⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
  have hden : (0 : ℝ) < 2 * (|t₀| + 1) := by positivity
  let ε : ℝ := δ / (2 * (|t₀| + 1))
  have hε : 0 < ε := div_pos hδ hden
  let xb : ℝ → (Fin 2 → ℝ) := fun t ↦
    ![-(t * ε * Real.exp ((t ^ 2 - t₀ ^ 2) / 2)), ε * Real.exp ((t ^ 2 - t₀ ^ 2) / 2)]
  have hxb_t0 : xb t₀ = ![-(t₀ * ε), ε] := by simp [xb]
  have hxb_mem : xb t₀ ∈ U := by
    refine hball ?_
    rw [Metric.mem_ball, dist_pi_lt_iff hδ]
    intro i; fin_cases i
    · rw [hxb_t0]
      change dist (-(t₀ * ε)) 0 < δ
      rw [dist_zero_right, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos hε]
      dsimp [ε]
      rw [mul_div_assoc', div_lt_iff₀ hden]
      nlinarith [abs_nonneg t₀]
    · rw [hxb_t0]
      change dist ε 0 < δ
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hε]
      dsimp [ε]
      rw [div_lt_iff₀ hden]
      nlinarith [abs_nonneg t₀]
  have hE (t : ℝ) : HasDerivAt (fun s ↦ Real.exp ((s ^ 2 - t₀ ^ 2) / 2))
      (t * Real.exp ((t ^ 2 - t₀ ^ 2) / 2)) t := by
    have hp := (((hasDerivAt_pow 2 t).sub (hasDerivAt_const t (t₀ ^ 2))).div_const 2).exp
    convert hp using 1
    simp only [Pi.sub_apply]
    ring
  have hxb_traj : IsOutputTrajectoryOn errataObsSuffA 2 xb t₀ (t₀ + 1) := by
    refine ⟨by linarith, fun t _ ↦ hasDerivAt_pi.mpr fun i ↦ ?_⟩
    fin_cases i
    · change HasDerivAt (fun s ↦ -(s * ε * Real.exp ((s ^ 2 - t₀ ^ 2) / 2)))
        (temporalHypergraphDrift errataObsSuffA 2 (xb t) t 0) t
      have hderiv := (((hasDerivAt_id' t).mul_const ε).mul (hE t)).neg
      convert hderiv using 1
      rw [temporalHypergraphDrift_two, errataObsSuffA_two, errataObsSuffA₂_toMatrix]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, xb]
      ring
    · change HasDerivAt (fun s ↦ ε * Real.exp ((s ^ 2 - t₀ ^ 2) / 2))
        (temporalHypergraphDrift errataObsSuffA 2 (xb t) t 1) t
      have hderiv := (hE t).const_mul ε
      convert hderiv using 1
      rw [temporalHypergraphDrift_two, errataObsSuffA_two, errataObsSuffA₂_toMatrix]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, xb]
      ring
  have hind : AreOutputsIndistinguishableOn errataObsSuffA errataObsSuffL 2 0 (xb t₀)
      t₀ (t₀ + 1) := by
    refine ⟨fun _ ↦ 0, xb, isOutputTrajectoryOn_zero errataObsSuffA 2 (by linarith),
      hxb_traj, rfl, rfl, fun t _ ↦ ?_⟩
    rw [temporalOutput_zero]
    funext r; fin_cases r
    simp only [temporalOutput_apply, errataObsSuffL_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, xb]
    norm_num; ring
  have hzero : (0 : Fin 2 → ℝ) = xb t₀ :=
    hobs (xb t₀) hxb_mem (t₀ + 1) (by linarith) hind
  have h1 := congrFun hzero 1
  rw [hxb_t0] at h1
  change (0 : ℝ) = ε at h1
  exact hε.ne' h1.symm

private lemma contDiff_errataObsSuffA₂ (idx : Fin 2 → Fin 2) :
    ContDiff ℝ ∞ (fun t ↦ errataObsSuffA₂ t idx) := by
  simp_rw [errataObsSuffA₂_def, CubicTensor.ofMatrix_apply, Matrix.of_apply]
  generalize hi0 : idx 0 = i0; generalize hi1 : idx 1 = i1
  fin_cases i0 <;> fin_cases i1
  · exact contDiff_id
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const

private lemma contDiff_errataObsSuffL (r : Fin 1) (c : Fin 2) :
    ContDiff ℝ ∞ (fun t ↦ errataObsSuffL t r c) := by
  simp only [errataObsSuffL_apply]
  fin_cases r; fin_cases c
  · exact contDiff_const
  · exact contDiff_id

/-- **Formal Case-2 Refutation of Proposition 4 Sufficiency (Literal Observability Matrix)**:
under all standing hypotheses (`2 ≤ k`, `IsSymmetricTemporalFamily A k`, and $C^\infty$ smoothness
of `A` and `L`), full rank of `paperObservabilityMatrix A L k x₀ t₀` at `t₀ > 0` does NOT imply
local weak observability at `(x₀, t₀)` (`manuscript.tex:371-381`), witnessed by
`(errataObsSuffA, errataObsSuffL, 2)` at `(0, 1)`. -/
theorem refute_prop4_paperObservabilityMatrix_sufficiency :
    ¬ (∀ {n q : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
        (L : ℝ → Matrix (Fin q) (Fin n) ℝ) (k : ℕ),
        2 ≤ k → IsSymmetricTemporalFamily A k →
        (∀ j ∈ Finset.Icc 2 k, ∀ idx, ContDiff ℝ ∞ (fun t ↦ A j t idx)) →
        (∀ r c, ContDiff ℝ ∞ (fun t ↦ L t r c)) →
        ∀ (x₀ : Fin n → ℝ) (t₀ : ℝ), 0 < t₀ →
          (paperObservabilityMatrix A L k x₀ t₀).rank = n →
          IsLocallyWeaklyObservableAt A L k x₀ t₀) := by
  intro hall
  have hA_cd : ∀ j ∈ Finset.Icc 2 2, ∀ idx, ContDiff ℝ ∞ (fun t ↦ errataObsSuffA j t idx) := by
    intro j hj idx
    rw [Finset.Icc_self, Finset.mem_singleton] at hj
    subst hj
    exact contDiff_errataObsSuffA₂ idx
  exact not_isLocallyWeaklyObservableAt_errataObsSuff 1
    (hall errataObsSuffA errataObsSuffL 2 le_rfl isSymmetricTemporalFamily_errataObsSuffA
      hA_cd contDiff_errataObsSuffL 0 1 zero_lt_one
      (rank_paperObservabilityMatrix_errataObsSuff_eq_two 0 1))

/-- **Formal Case-2 Refutation of Corollary 5 Sufficiency (Homogeneous Literal Observability
Matrix)**: under all standing hypotheses (`2 ≤ k`, `(∀ t, (A_k t).IsSymmetric)`, and $C^\infty$
smoothness of `A_k` and `L`), full rank of `homoPaperObservabilityMatrix A_k L x₀ t₀` at `t₀ > 0`
does NOT imply local weak observability at `(x₀, t₀)` (`manuscript.tex:411-418`), witnessed by
`(errataObsSuffA 2, errataObsSuffL)` at `(0, 1)`. -/
theorem refute_cor5_homoPaperObservabilityMatrix_sufficiency :
    ¬ (∀ {n q k : ℕ} (A_k : ℝ → CubicTensor k n ℝ)
        (L : ℝ → Matrix (Fin q) (Fin n) ℝ),
        2 ≤ k → (∀ t, (A_k t).IsSymmetric) →
        (∀ idx, ContDiff ℝ ∞ (fun t ↦ A_k t idx)) →
        (∀ r c, ContDiff ℝ ∞ (fun t ↦ L t r c)) →
        ∀ (x₀ : Fin n → ℝ) (t₀ : ℝ), 0 < t₀ →
          (homoPaperObservabilityMatrix A_k L x₀ t₀).rank = n →
          IsLocallyWeaklyObservableAt
            (fun j t ↦ if h : j = k then h ▸ A_k t else 0) L k x₀ t₀) := by
  intro hall
  let A_rec : (j : ℕ) → ℝ → CubicTensor j 2 ℝ :=
    fun j t ↦ if h : j = 2 then h ▸ errataObsSuffA 2 t else 0
  have hA_eq : A_rec = errataObsSuffA := by
    funext j t
    dsimp only [A_rec]
    by_cases hj : j = 2
    · subst hj; rfl
    · simp [hj]
  have hobs : IsLocallyWeaklyObservableAt A_rec errataObsSuffL 2 0 1 :=
    hall (n := 2) (q := 1) (k := 2) (errataObsSuffA 2) errataObsSuffL le_rfl
      (fun t ↦ isSymmetricTemporalFamily_errataObsSuffA 2 (by simp) t)
      contDiff_errataObsSuffA₂ contDiff_errataObsSuffL 0 1 zero_lt_one
      (rank_homoPaperObservabilityMatrix_errataObsSuff_eq_two 0 1)
  rw [hA_eq] at hobs
  exact not_isLocallyWeaklyObservableAt_errataObsSuff 1 hobs

/-! ### Section 5: Greedy Sensor Node Selection (Section IV) -/

/-- One step of greedy sensor-node selection maximizing `sensorDeltaRank` among unselected
nodes `Finset.univ \ S` when `sensorObservabilityRank A k S x t < n`. -/
@[expose] noncomputable def greedySensorNextNode {n : ℕ}
    (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ)
    (S : Finset (Fin n)) (x : Fin n → ℝ) (t : ℝ) : Option (Fin n) :=
  if sensorObservabilityRank A k S x t < n then
    if h : (Finset.univ \ S).Nonempty then
      Option.some (Classical.choose
        (Finset.exists_max_image (Finset.univ \ S) (fun v ↦ sensorDeltaRank A k S v x t) h))
    else Option.none
  else Option.none

lemma greedySensorNextNode_def {n : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ)
    (S : Finset (Fin n)) (x : Fin n → ℝ) (t : ℝ) :
    greedySensorNextNode A k S x t =
      if sensorObservabilityRank A k S x t < n then
        if h : (Finset.univ \ S).Nonempty then
          Option.some (Classical.choose
            (Finset.exists_max_image (Finset.univ \ S) (fun v ↦ sensorDeltaRank A k S v x t) h))
        else Option.none
      else Option.none := rfl

/-- Whenever `greedySensorNextNode A k S x t = some v`, `v ∉ S` maximizes `sensorDeltaRank`. -/
theorem greedySensorNextNode_maximizes {n : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ)
    (S : Finset (Fin n)) (x : Fin n → ℝ) (t : ℝ) {v : Fin n}
    (hv : greedySensorNextNode A k S x t = Option.some v) :
    v ∉ S ∧ ∀ w ∈ Finset.univ \ S,
      sensorDeltaRank A k S w x t ≤ sensorDeltaRank A k S v x t := by
  rw [greedySensorNextNode_def] at hv
  split_ifs at hv with hlt hne
  injection hv with hv'
  have hspec := Classical.choose_spec
    (Finset.exists_max_image (Finset.univ \ S) (fun w ↦ sensorDeltaRank A k S w x t) hne)
  rw [hv'] at hspec
  exact ⟨(Finset.mem_sdiff.mp hspec.1).2, hspec.2⟩

/-- Single greedy sensor-node update step `S ↦ S ∪ {v*}`. -/
@[expose] noncomputable def greedySensorStep {n : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ)
    (S : Finset (Fin n)) (x : Fin n → ℝ) (t : ℝ) : Finset (Fin n) :=
  match greedySensorNextNode A k S x t with
  | Option.some v => insert v S
  | Option.none => S

lemma greedySensorStep_def {n : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ)
    (S : Finset (Fin n)) (x : Fin n → ℝ) (t : ℝ) :
    greedySensorStep A k S x t =
      match greedySensorNextNode A k S x t with
      | Option.some v => insert v S
      | Option.none => S := rfl

/-- Iterated greedy sensor-node selection starting from `S = ∅`. -/
@[expose] noncomputable def greedySensorSelection {n : ℕ}
    (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ)
    (x : Fin n → ℝ) (t : ℝ) : ℕ → Finset (Fin n)
  | 0 => ∅
  | steps + 1 => greedySensorStep A k (greedySensorSelection A k x t steps) x t

@[simp, grind =] theorem greedySensorSelection_zero {n : ℕ}
    (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ) (x : Fin n → ℝ) (t : ℝ) :
    greedySensorSelection A k x t 0 = ∅ := rfl

@[simp, grind =] theorem greedySensorSelection_succ {n : ℕ}
    (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ) (x : Fin n → ℝ) (t : ℝ) (steps : ℕ) :
    greedySensorSelection A k x t (steps + 1) =
      greedySensorStep A k (greedySensorSelection A k x t steps) x t := rfl

/-- Each greedy sensor update step is monotone: `S ⊆ greedySensorStep A k S x t`. -/
theorem subset_greedySensorStep {n : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ)
    (S : Finset (Fin n)) (x : Fin n → ℝ) (t : ℝ) : S ⊆ greedySensorStep A k S x t := by
  rw [greedySensorStep_def]
  cases greedySensorNextNode A k S x t with
  | none => exact Finset.Subset.refl S
  | some v => exact Finset.subset_insert v S

/-- Each greedy sensor update step adds at most one node. -/
theorem card_greedySensorStep_le {n : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ)
    (S : Finset (Fin n)) (x : Fin n → ℝ) (t : ℝ) :
    (greedySensorStep A k S x t).card ≤ S.card + 1 := by
  rw [greedySensorStep_def]
  cases greedySensorNextNode A k S x t with
  | none => exact Nat.le_succ S.card
  | some v => exact Finset.card_insert_le v S

/-- The greedy sensor-node sequence `steps ↦ greedySensorSelection A k x t steps` is monotone. -/
theorem greedySensorSelection_mono {n : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ)
    (x : Fin n → ℝ) (t : ℝ) : Monotone (greedySensorSelection A k x t) :=
  monotone_nat_of_le_succ fun steps ↦
    subset_greedySensorStep A k (greedySensorSelection A k x t steps) x t

/-- After `steps` greedy iterations from `∅`, at most `steps` sensor nodes have been selected. -/
theorem card_greedySensorSelection_le {n : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ)
    (x : Fin n → ℝ) (t : ℝ) (steps : ℕ) :
    (greedySensorSelection A k x t steps).card ≤ steps := by
  induction steps with
  | zero => simp
  | succ steps ih =>
    exact (card_greedySensorStep_le A k _ x t).trans (Nat.add_le_add_right ih 1)

private lemma greedySensorSelection_card_eq_or_fullRank {n : ℕ}
    (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ) (x : Fin n → ℝ) (t : ℝ) :
    ∀ steps : ℕ, steps ≤ n →
      (greedySensorSelection A k x t steps).card = steps ∨
        IsFullRankSensorSet A k (greedySensorSelection A k x t steps) x t
  | 0, _ => Or.inl rfl
  | steps + 1, hle => by
    rcases greedySensorSelection_card_eq_or_fullRank A k x t steps (Nat.le_of_succ_le hle) with
      hcard | hfull
    · by_cases hr : sensorObservabilityRank A k (greedySensorSelection A k x t steps) x t < n
      · have hne : (Finset.univ \ greedySensorSelection A k x t steps).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          have huniv : greedySensorSelection A k x t steps = Finset.univ :=
            Finset.eq_univ_of_forall fun v ↦
              by_contra fun hv ↦ absurd (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩)
                (hemp ▸ Finset.notMem_empty v)
          have hcard_univ : (greedySensorSelection A k x t steps).card = n := by
            rw [huniv, Finset.card_univ, Fintype.card_fin]
          omega
        set v := Classical.choose
          (Finset.exists_max_image (Finset.univ \ greedySensorSelection A k x t steps)
            (fun w ↦ sensorDeltaRank A k (greedySensorSelection A k x t steps) w x t) hne)
        have hv_mem : v ∈ Finset.univ \ greedySensorSelection A k x t steps :=
          (Classical.choose_spec
            (Finset.exists_max_image (Finset.univ \ greedySensorSelection A k x t steps)
              (fun w ↦ sensorDeltaRank A k (greedySensorSelection A k x t steps) w x t) hne)).1
        have hnext : greedySensorNextNode A k (greedySensorSelection A k x t steps) x t =
            Option.some v := by
          simp only [greedySensorNextNode_def, hr, ↓reduceIte, hne, ↓reduceDIte, v]
        left
        rw [greedySensorSelection_succ, greedySensorStep_def, hnext,
          Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hv_mem).2, hcard]
      · have hfull' : IsFullRankSensorSet A k (greedySensorSelection A k x t steps) x t :=
          le_antisymm (sensorObservabilityRank_le_n A k _ x t) (Nat.not_lt.mp hr)
        have hnext : greedySensorNextNode A k (greedySensorSelection A k x t steps) x t =
            Option.none := by
          simp only [greedySensorNextNode_def, hr, ↓reduceIte]
        right
        rw [greedySensorSelection_succ, greedySensorStep_def, hnext]
        exact hfull'
    · have hnext : greedySensorNextNode A k (greedySensorSelection A k x t steps) x t =
          Option.none := by
        have hr : ¬ sensorObservabilityRank A k (greedySensorSelection A k x t steps) x t < n := by
          rw [hfull]; exact Nat.lt_irrefl n
        simp only [greedySensorNextNode_def, hr, ↓reduceIte]
      right
      rw [greedySensorSelection_succ, greedySensorStep_def, hnext]
      exact hfull

/-- **Termination of Greedy Sensor Node Selection** (Section IV, lines 432–434): after `n`
greedy iterations starting from `∅`, `greedySensorSelection A k x t n` achieves full
observability rank `n`. -/
theorem isFullRankSensorSet_greedySensorSelection {n : ℕ}
    (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ) (x : Fin n → ℝ) (t : ℝ) :
    IsFullRankSensorSet A k (greedySensorSelection A k x t n) x t := by
  rcases greedySensorSelection_card_eq_or_fullRank A k x t n le_rfl with hcard | hfull
  · have huniv : greedySensorSelection A k x t n = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa using hcard)
    rw [huniv]
    exact isFullRankSensorSet_univ A k x t
  · exact hfull

end Papers.arxiv_2408_12085
