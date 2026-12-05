module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg Hartl, Conrad Gstöttner, Bernd Kolar,
   Markus Schöberl, "On the Exact Linearization of Minimally Underactuated Configuration Flat
   Lagrangian Systems in Generalized State Representation", arXiv:2402.05023,
   https://arxiv.org/abs/2402.05023, DOI: https://doi.org/10.1016/j.ifacol.2024.10.176. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05023.ClassicalLagrangian
public import Papers.arxiv_2402_05023.JetChainRules

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Time-Reversal Symmetry and Order-1 Equilibrium Vanishing

This module derives the time-reversal symmetry of `MechanicalLagrangian.accelField` and proves
that for every minimally underactuated configuration flat classical Lagrangian control system
(`ConfigFlatClassicalLC p`), the equilibrium configuration parameterization satisfies
`∂_{y^j_{[1]}} F^i_q|_{y_s} = 0` (`arXiv:2402.05023`, Section 3, `main.tex:174`, Appendix A of
`[HartlExactLinearizationMinimally2023a]`), directly under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2402_05023.MechanicalLagrangian.coriolisVec_neg_vel`
* `Papers.arxiv_2402_05023.MechanicalLagrangian.accelField_neg_vel`
* `Papers.arxiv_2402_05023.partial_y1_Fq_eqJet`

## Source correspondence

Corresponds to `main.tex`, Section 3 (line 174 and `\label{lem_2}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_05023

open Filter Set Topology
open scoped ContDiff Matrix

section TimeReversal

/-- Quadratic dependence of `L.coriolisVec q v` on velocity `v` yields time-reversal invariance
`C(q, -v) (-v) = C(q, v) v`. -/
theorem MechanicalLagrangian.coriolisVec_neg_vel {p m : ℕ} (L : MechanicalLagrangian p m)
    (q v : Fin p → ℝ) :
    L.coriolisVec q (-v) = L.coriolisVec q v := by
  ext i
  simp only [MechanicalLagrangian.coriolisVec_apply, Pi.neg_apply, mul_neg, neg_mul, neg_neg]

/-- Time-reversal invariance of the classical acceleration vector field:
`accelField q (-v) u = accelField q v u`. -/
theorem MechanicalLagrangian.accelField_neg_vel {p m : ℕ} (L : MechanicalLagrangian p m)
    (q v : Fin p → ℝ) (u : Fin m → ℝ) :
    L.accelField q (-v) u = L.accelField q v u := by
  rw [MechanicalLagrangian.accelField_def, MechanicalLagrangian.accelField_def,
    L.coriolisVec_neg_vel]

private lemma mechStatePair_lt {p : ℕ} (q v : Fin p → ℝ) {idx : Fin (2 * p)} (h : idx.1 < p) :
    mechStatePair q v idx = q ⟨idx.1, h⟩ := dite_eq_left h

private lemma mechStatePair_ge {p : ℕ} (q v : Fin p → ℝ) {idx : Fin (2 * p)} (h : ¬ idx.1 < p) :
    mechStatePair q v idx = v ⟨idx.1 - p, by omega⟩ := dite_eq_right h

private lemma hasDerivAt_pi_bounds {p : ℕ} {f : ℝ → Fin p → ℝ} {f' : Fin p → ℝ} {t : ℝ}
    (hf : ∀ i : Fin p, HasDerivAt (fun s ↦ f s i) (f' i) t) : HasDerivAt f f' t := by
  have hfd : HasFDerivAt f
      (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.toSpanSingleton ℝ (f' i)) t :=
    hasFDerivAt_pi.mpr fun i ↦ hasDerivAt_iff_hasFDerivAt.mp (hf i)
  exact hfd.hasDerivAt.congr_deriv (by ext i; simp)

private lemma hasDerivAt_comp_proj_bounds {p : ℕ} {f : ℝ → Fin p → ℝ} {f' : Fin p → ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) (i : Fin p) : HasDerivAt (fun s ↦ f s i) (f' i) t :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt
    t hf

private lemma jetEval_shift_hasDerivAt_on {m : ℕ} (B : MultiIndex m) (y : ℝ → Fin m → ℝ)
    {I : Set ℝ} (hI : IsOpen I) {t : ℝ} (ht : t ∈ I)
    (hy : ∀ j, ContDiffOn ℝ ∞ (fun s ↦ y s j) I) :
    HasDerivAt (jetEval 0 B y)
      (fun idx : JetIdx 0 B ↦ jetEval 0 (B + MultiIndex.const m 1) y t
        ⟨idx.1, ⟨idx.2.1 + 1, by have := idx.2.2.1; omega,
          by have := idx.2.2.2; simp only [Pi.add_apply, MultiIndex.const_apply]; omega⟩⟩) t := by
  rw [hasDerivAt_pi]
  rintro ⟨j, ⟨α, h0, hB⟩⟩
  have hfn : (fun x ↦ jetEval 0 B y x ⟨j, ⟨α, h0, hB⟩⟩) =
      fun x ↦ iteratedDeriv α (fun s ↦ y s j) x :=
    funext fun x ↦ jetEval_apply 0 B y x j α h0 hB
  rw [hfn, jetEval_def]
  dsimp only
  rw [iteratedDeriv_succ]
  have hcd : ContDiffOn ℝ ((α + 1 : ℕ) : ℕ∞ω) (fun s ↦ y s j) I :=
    (hy j).of_le (WithTop.coe_le_coe.mpr le_top)
  have hdiff_w : DifferentiableOn ℝ (iteratedDerivWithin α (fun s ↦ y s j) I) I :=
    hcd.differentiableOn_iteratedDerivWithin (by exact_mod_cast Nat.lt_succ_self α) hI.uniqueDiffOn
  have hev : iteratedDerivWithin α (fun s ↦ y s j) I =ᶠ[𝓝 t]
      iteratedDeriv α (fun s ↦ y s j) := by
    filter_upwards [hI.mem_nhds ht] with s hs
    exact iteratedDerivWithin_eq_iteratedDeriv hI.uniqueDiffOn
      (((hy j).contDiffAt (hI.mem_nhds hs)).of_le (by exact_mod_cast le_top)) hs
  exact (((hdiff_w t ht).differentiableAt (hI.mem_nhds ht)).congr_of_eventuallyEq
    hev.symm).hasDerivAt

private lemma hasDerivAt_comp_jetEval_on {m : ℕ} {ι : Type*} [Finite ι] {B : MultiIndex m}
    {F : JetSpace 0 B → (ι → ℝ)} {y : ℝ → Fin m → ℝ} {I : Set ℝ} (hI : IsOpen I) {t : ℝ}
    (ht : t ∈ I) (hy : ∀ j, ContDiffOn ℝ ∞ (fun s ↦ y s j) I)
    (hF : DifferentiableAt ℝ F (jetEval 0 B y t)) :
    HasDerivAt (fun s ↦ F (jetEval 0 B y s))
      (jetTotalDeriv F (jetEval 0 (B + MultiIndex.const m 1) y t)) t := by
  cases nonempty_fintype ι
  have hcomp := hF.hasFDerivAt.comp_hasDerivAt t (jetEval_shift_hasDerivAt_on B y hI ht hy)
  have hder : fderiv ℝ F (jetEval 0 B y t)
      (fun idx : JetIdx 0 B ↦ jetEval 0 (B + MultiIndex.const m 1) y t
        ⟨idx.1, ⟨idx.2.1 + 1, by have := idx.2.2.1; omega,
          by have := idx.2.2.2; simp only [Pi.add_apply, MultiIndex.const_apply]; omega⟩⟩) =
      jetTotalDeriv F (jetEval 0 (B + MultiIndex.const m 1) y t) := by
    rw [jetTotalDeriv_def, jetRestrict_jetEval, AdjointSensitivity.coordJacobian_mulVec hF]
  rw [hder] at hcomp
  exact hcomp

private lemma iteratedDeriv_comp_jetEval_on {m : ℕ} {ι : Type*} [Fintype ι] {B : MultiIndex m}
    {F : JetSpace 0 B → (ι → ℝ)} {U : Set (JetSpace 0 B)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ F U) {y : ℝ → Fin m → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hy : ∀ j, ContDiff ℝ ∞ (fun s ↦ y s j))
    (hmem : ∀ s ∈ I, jetEval 0 B y s ∈ U) :
    ∀ (k : ℕ) (s : ℝ), s ∈ I →
      iteratedDeriv k (fun s' ↦ F (jetEval 0 B y s')) s =
        jetIterTotalDeriv k F (jetEval 0 (B + MultiIndex.const m (k : ℤ)) y s) := by
  intro k
  induction k with
  | zero =>
    intro s _
    rw [iteratedDeriv_zero]
    rfl
  | succ k ih =>
    intro s hs
    have hev : iteratedDeriv k (fun s' ↦ F (jetEval 0 B y s')) =ᶠ[𝓝 s]
        fun s' ↦ jetIterTotalDeriv k F (jetEval 0 (B + MultiIndex.const m (k : ℤ)) y s') := by
      filter_upwards [hI.mem_nhds hs] with s' hs'
      exact ih s' hs'
    have hF_cd : ContDiffAt ℝ ∞ F
        (jetRestrict le_rfl (MultiIndex.le_add_const B (Int.natCast_nonneg k))
          (jetEval 0 (B + MultiIndex.const m (k : ℤ)) y s)) := by
      rw [jetRestrict_jetEval]
      exact hF.contDiffAt (hU.mem_nhds (hmem s hs))
    have hdiff : DifferentiableAt ℝ (jetIterTotalDeriv k F)
        (jetEval 0 (B + MultiIndex.const m (k : ℤ)) y s) :=
      (contDiffAt_jetIterTotalDeriv k hF_cd).differentiableAt (by decide)
    have hderiv := (hasDerivAt_comp_jetEval_on hI hs
      (fun j ↦ (hy j).contDiffOn) hdiff).deriv
    rw [iteratedDeriv_succ, hev.deriv_eq, hderiv, jetIterTotalDeriv_succ, jetRestrict_jetEval]

private lemma hasDerivAt_comp_isSolution_on {n m : ℕ} {ι : Type*} [Finite ι]
    (sys : GeneralizedDynamics n m) {l : ℕ} (hl : sys.B ≤ MultiIndex.const m (l : ℤ))
    {g : (Fin n → ℝ) → JetSpace 0 (MultiIndex.const m (l : ℤ)) → (ι → ℝ)}
    {I : Set ℝ} (hI : IsOpen I) {x : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ} {t : ℝ}
    (hsol : sys.IsSolution I x u) (ht : t ∈ I) (hu : ∀ j, ContDiffOn ℝ ∞ (fun s ↦ u s j) I)
    (hg : DifferentiableAt ℝ (Function.uncurry g)
      (x t, jetEval 0 (MultiIndex.const m (l : ℤ)) u t)) :
    HasDerivAt (fun s ↦ g (x s) (jetEval 0 (MultiIndex.const m (l : ℤ)) u s))
      (sysLieDeriv sys hl g (x t) (jetEval 0 (MultiIndex.const m ((l + 1 : ℕ) : ℤ)) u t)) t := by
  cases nonempty_fintype ι
  have hcomp := hg.hasFDerivAt.comp_hasDerivAt t
    ((hsol t ht).2.prodMk (jetEval_shift_hasDerivAt_on (MultiIndex.const m (l : ℤ)) u hI ht hu))
  have hder : fderiv ℝ (Function.uncurry g) (x t, jetEval 0 (MultiIndex.const m (l : ℤ)) u t)
      (sys.rhs (x t) (jetEval 0 sys.B u t),
        fun idx : JetIdx 0 (MultiIndex.const m (l : ℤ)) ↦
          jetEval 0 (MultiIndex.const m (l : ℤ) + MultiIndex.const m 1) u t
            ⟨idx.1, ⟨idx.2.1 + 1, by have := idx.2.2.1; omega,
              by have h := idx.2.2.2; simp only [MultiIndex.const_apply] at h
                 simp only [Pi.add_apply, MultiIndex.const_apply]; omega⟩⟩) =
      sysLieDeriv sys hl g (x t) (jetEval 0 (MultiIndex.const m ((l + 1 : ℕ) : ℤ)) u t) := by
    rw [AdjointSensitivity.fderiv_uncurry_vec hg, sysLieDeriv_def, jetRestrict_jetEval,
      jetRestrict_jetEval, AdjointSensitivity.partialJacU_def, jetTotalDeriv_def,
      jetRestrict_jetEval]
    congr 1
  rw [hder] at hcomp
  exact hcomp

private lemma sysIterDeriv_comp_isSolution_on {n m : ℕ} (sys : GeneralizedDynamics n m)
    {l₀ : ℕ} (hl₀ : sys.B ≤ MultiIndex.const m (l₀ : ℤ))
    {φ : (Fin n → ℝ) → JetSpace 0 (MultiIndex.const m (l₀ : ℤ)) → (Fin m → ℝ)}
    {Dφ : Set ((Fin n → ℝ) × JetSpace 0 (MultiIndex.const m (l₀ : ℤ)))}
    (hDφ : IsOpen Dφ) (hφ : ContDiffOn ℝ ∞ (Function.uncurry φ) Dφ)
    {I : Set ℝ} (hI : IsOpen I) {x : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ} {y : ℝ → Fin m → ℝ}
    (hsol : sys.IsSolution I x u) (hu : ∀ j, ContDiffOn ℝ ∞ (fun s ↦ u s j) I)
    (hmemφ : ∀ s ∈ I, (x s, jetEval 0 (MultiIndex.const m (l₀ : ℤ)) u s) ∈ Dφ)
    (hbase : ∀ s ∈ I, φ (x s) (jetEval 0 (MultiIndex.const m (l₀ : ℤ)) u s) = y s) :
    ∀ (k : ℕ) (s : ℝ), s ∈ I → ∀ j : Fin m,
      sysIterDeriv sys hl₀ k φ (x s) (jetEval 0 (MultiIndex.const m ((l₀ + k : ℕ) : ℤ)) u s) j =
        iteratedDeriv k (fun s' ↦ y s' j) s := by
  intro k
  induction k with
  | zero =>
    intro s hs j
    rw [iteratedDeriv_zero]
    exact congr_fun (hbase s hs) j
  | succ k ih =>
    intro s hs j
    have hev : (fun s' ↦ sysIterDeriv sys hl₀ k φ (x s')
          (jetEval 0 (MultiIndex.const m ((l₀ + k : ℕ) : ℤ)) u s') j) =ᶠ[𝓝 s]
        iteratedDeriv k (fun s' ↦ y s' j) := by
      filter_upwards [hI.mem_nhds hs] with s' hs'
      exact ih s' hs' j
    have hcd_k : ContDiffAt ℝ ∞ (Function.uncurry (sysIterDeriv sys hl₀ k φ))
        (x s, jetEval 0 (MultiIndex.const m ((l₀ + k : ℕ) : ℤ)) u s) := by
      refine contDiffAt_sysIterDeriv sys hl₀ k ?_ ?_
      · rw [jetRestrict_jetEval]
        exact (hsol s hs).1
      · rw [jetRestrict_jetEval]
        exact hφ.contDiffAt (hDφ.mem_nhds (hmemφ s hs))
    have hderiv := (hasDerivAt_comp_proj_bounds (hasDerivAt_comp_isSolution_on sys
      (hl₀.trans (MultiIndex.const_nat_le (Nat.le_add_right l₀ k)))
      hI hsol hs hu (hcd_k.differentiableAt (by decide))) j).deriv
    rw [iteratedDeriv_succ, ← hev.deriv_eq, hderiv]
    rfl

private noncomputable def negOddJet {m : ℕ} (M : MultiIndex m) :
    JetSpace 0 M →L[ℝ] JetSpace 0 M where
  toFun Z idx := if Even idx.2.1 then Z idx else -Z idx
  map_add' _ _ := by
    ext idx
    dsimp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' c _ := by
    ext idx
    dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring
  cont := continuous_pi fun idx ↦ by
    split_ifs
    · exact continuous_apply _
    · exact (continuous_apply _).neg

private lemma negOddJet_eqJet {m : ℕ} (M : MultiIndex m) (ys : Fin m → ℝ) :
    negOddJet M (eqJet 0 M ys) = eqJet 0 M ys := by
  ext ⟨r, ⟨α, h0, hM⟩⟩
  dsimp only [negOddJet, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
  rw [eqJet_apply (hαA := h0) (hαB := hM)]
  by_cases hα0 : α = 0
  · subst hα0; simp
  · split_ifs <;> simp

private lemma iteratedDeriv_comp_neg_smooth (k : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (s : ℝ) :
    iteratedDeriv k (fun s' ↦ f (-s')) s = (-1 : ℝ) ^ k * iteratedDeriv k f (-s) := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv k (fun s' ↦ f (-s')) =
        fun s' ↦ (-1 : ℝ) ^ k * iteratedDeriv k f (-s') from funext (ih (s := ·))]
    have hlt : ((k : ℕ∞) : ℕ∞ω) < ∞ := WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k)
    have hcd : DifferentiableAt ℝ (iteratedDeriv k f) (-s) :=
      hf.differentiable_iteratedDeriv k hlt (-s)
    have hd : HasDerivAt (fun s' ↦ (-1 : ℝ) ^ k * iteratedDeriv k f (-s'))
        ((-1 : ℝ) ^ (k + 1) * iteratedDeriv (k + 1) f (-s)) s := by
      have h1 := ((hcd.hasDerivAt).comp s (hasDerivAt_neg s)).const_mul ((-1 : ℝ) ^ k)
      refine h1.congr_deriv ?_
      rw [iteratedDeriv_succ, pow_succ]
      ring
    exact hd.deriv

private lemma iteratedDeriv_pi_apply_on {m : ℕ} (k : ℕ) {f : ℝ → Fin m → ℝ}
    {I : Set ℝ} (hI : IsOpen I) (hf : ContDiffOn ℝ ∞ f I) (r : Fin m) {s : ℝ} (hs : s ∈ I) :
    iteratedDeriv k f s r = iteratedDeriv k (fun s' ↦ f s' r) s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    have hev : (fun s' ↦ iteratedDeriv k f s' r) =ᶠ[𝓝 s] iteratedDeriv k (fun s' ↦ f s' r) := by
      filter_upwards [hI.mem_nhds hs] with s' hs'
      exact ih hs'
    have hcd : ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞ω) f I :=
      hf.of_le (WithTop.coe_le_coe.mpr le_top)
    have hdiff_w : DifferentiableOn ℝ (iteratedDerivWithin k f I) I :=
      hcd.differentiableOn_iteratedDerivWithin (by exact_mod_cast Nat.lt_succ_self k)
        hI.uniqueDiffOn
    have hev_f : iteratedDerivWithin k f I =ᶠ[𝓝 s] iteratedDeriv k f := by
      filter_upwards [hI.mem_nhds hs] with s' hs'
      exact iteratedDerivWithin_eq_iteratedDeriv hI.uniqueDiffOn
        ((hf.contDiffAt (hI.mem_nhds hs')).of_le (by exact_mod_cast le_top)) hs'
    have hdiff_at : DifferentiableAt ℝ (iteratedDeriv k f) s :=
      ((hdiff_w s hs).differentiableAt (hI.mem_nhds hs)).congr_of_eventuallyEq hev_f.symm
    have hproj := hasDerivAt_comp_proj_bounds hdiff_at.hasDerivAt r
    rw [iteratedDeriv_succ, iteratedDeriv_succ, ← hev.deriv_eq, hproj.deriv]

private lemma jetEval_comp_neg {m : ℕ} (M : MultiIndex m) (w : ℝ → Fin m → ℝ)
    (hw : ∀ r, ContDiff ℝ ∞ (fun s ↦ w s r)) (s : ℝ) :
    jetEval 0 M w (-s) = negOddJet M (jetEval 0 M (fun s' ↦ w (-s')) s) := by
  ext ⟨r, ⟨α, h0, hM⟩⟩
  dsimp only [negOddJet, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
  rw [jetEval_def, jetEval_def]
  dsimp only
  rw [iteratedDeriv_comp_neg_smooth α (hw r) s]
  by_cases hev : Even α
  · rw [ite_eq_left hev, hev.neg_one_pow, one_mul]
  · rw [ite_eq_right hev, (Nat.not_even_iff_odd.mp hev).neg_one_pow]
    ring

private lemma jetEval_affineCurve {m : ℕ} (M : MultiIndex m) (ys : Fin m → ℝ) (j : Fin m)
    (t s : ℝ) :
    jetEval 0 M (fun s' ↦ ys + (t * s') • Pi.single j 1) s =
      fun idx ↦
        if idx.2.1 = 0 then ys idx.1 + (t * s) * (if idx.1 = j then 1 else 0)
        else if idx.2.1 = 1 then t * (if idx.1 = j then 1 else 0)
        else 0 := by
  ext ⟨r, ⟨α, h0, hM⟩⟩
  rw [jetEval_apply (hαA := h0) (hαB := hM)]
  have hfn : (fun s' ↦ (ys + (t * s') • (Pi.single j (1 : ℝ) : Fin m → ℝ)) r) =
      fun s' ↦ ys r + (t * (if r = j then 1 else 0)) * s' := by
    ext s'
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split_ifs with h <;> simp [h]
  rw [hfn]
  match α with
  | 0 => simp [iteratedDeriv_zero]
  | 1 =>
    rw [iteratedDeriv_one]
    have hd : HasDerivAt (fun s' ↦ ys r + t * (if r = j then (1 : ℝ) else 0) * s')
        (t * (if r = j then (1 : ℝ) else 0)) s := by
      have h1 := ((hasDerivAt_id s).const_mul (t * (if r = j then (1 : ℝ) else 0))).const_add (ys r)
      refine h1.congr_deriv ?_
      ring
    rw [hd.deriv]
    simp
  | k + 2 =>
    simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
      Nat.add_eq_one_iff]
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have hd1 : (deriv fun s' ↦ ys r + t * (if r = j then (1 : ℝ) else 0) * s') =
        fun _ ↦ t * (if r = j then (1 : ℝ) else 0) := by
      ext s'
      have hd : HasDerivAt (fun x ↦ ys r + t * (if r = j then (1 : ℝ) else 0) * x)
          (t * (if r = j then (1 : ℝ) else 0)) s' := by
        have h1 := ((hasDerivAt_id s').const_mul (t * (if r = j then (1 : ℝ) else 0))).const_add
          (ys r)
        refine h1.congr_deriv ?_
        ring
      exact hd.deriv
    rw [hd1, deriv_const']
    cases k <;> simp

private lemma continuous_jetEval_affineCurve {m : ℕ} (M : MultiIndex m) (ys : Fin m → ℝ)
    (j : Fin m) :
    Continuous (fun p : ℝ × ℝ ↦
      jetEval 0 M (fun s' ↦ ys + (p.1 * s') • Pi.single j 1) p.2) := by
  refine continuous_pi fun idx ↦ ?_
  have hfn : (fun p : ℝ × ℝ ↦ jetEval 0 M (fun s' ↦ ys + (p.1 * s') • Pi.single j 1) p.2 idx) =
      fun p : ℝ × ℝ ↦
        if idx.2.1 = 0 then ys idx.1 + (p.1 * p.2) * (if idx.1 = j then 1 else 0)
        else if idx.2.1 = 1 then p.1 * (if idx.1 = j then 1 else 0)
        else 0 := by
    ext ⟨t, s⟩
    rw [jetEval_affineCurve]
  rw [hfn]
  split_ifs <;> fun_prop

private lemma contDiff_jetEval_affineCurve {m : ℕ} (M : MultiIndex m) (ys : Fin m → ℝ)
    (j : Fin m) (t : ℝ) :
    ContDiff ℝ ∞ (fun s ↦ jetEval 0 M (fun s' ↦ ys + (t * s') • Pi.single j 1) s) := by
  refine contDiff_pi.mpr fun idx ↦ ?_
  have hfn : (fun s : ℝ ↦ jetEval 0 M (fun s' ↦ ys + (t * s') • Pi.single j 1) s idx) =
      fun s : ℝ ↦
        if idx.2.1 = 0 then ys idx.1 + (t * s) * (if idx.1 = j then 1 else 0)
        else if idx.2.1 = 1 then t * (if idx.1 = j then 1 else 0)
        else 0 := funext fun s ↦ congr_fun (jetEval_affineCurve M ys j t s) idx
  rw [hfn]
  split_ifs <;> fun_prop

/-- Equilibrium vanishing of first-order output derivative partials of `F_q` (`main.tex:174`,
Appendix A): `∂_{y^j_{[1]}} F^i_q|_{y_s} = 0` for every `i : Fin p` and `j : Fin (p - 1)` with
`3 ≤ C.R j`, proved directly from time-reversal symmetry of `MechanicalLagrangian.accelField` and
classical left-inverse flatness `C.left_inv_state`. -/
theorem partial_y1_Fq_eqJet {p : ℕ} (C : ConfigFlatClassicalLC p) (i : Fin p)
    (j : Fin (p - 1)) (h3 : 3 ≤ C.R j) :
    AdjointSensitivity.coordJacobian C.Fq
      (eqJet 0 (C.R - MultiIndex.const (p - 1) 2) C.ys) i
      ⟨j, ⟨1, Nat.cast_nonneg _, by simp only [Pi.sub_apply, MultiIndex.const_apply]; omega⟩⟩ =
    0 := by
  let Yqs := eqJet 0 (C.R - MultiIndex.const (p - 1) 2) C.ys
  let Yvs := eqJet 0 (C.R - MultiIndex.const (p - 1) 1) C.ys
  let Yus := eqJet 0 C.R C.ys
  let qs := C.Fq Yqs
  let us := C.Fu Yus
  let K_R := MultiIndex.natBound (C.R - MultiIndex.const (p - 1) 2)
  let hR_KR : ∀ r, (C.R - MultiIndex.const (p - 1) 2) r ≤ ((K_R - 0 : ℕ) : ℤ) := fun r ↦ by
    have h := MultiIndex.le_const_natBound (C.R - MultiIndex.const (p - 1) 2) r
    simp only [MultiIndex.const_apply, Nat.sub_zero] at h ⊢; exact h
  let idx₁ : JetIdx 0 (C.R - MultiIndex.const (p - 1) 2) :=
    ⟨j, ⟨1, Nat.cast_nonneg _, by simp only [Pi.sub_apply, MultiIndex.const_apply]; omega⟩⟩
  let y : ℝ → ℝ → Fin (p - 1) → ℝ := fun t s ↦ C.ys + (t * s) • Pi.single j (1 : ℝ)
  have hy_cd : ∀ t, ContDiff ℝ ∞ (y t) := fun t ↦ by
    refine contDiff_pi.mpr fun r ↦ ?_
    have hfn : (fun s : ℝ ↦ y t s r) =
        fun s ↦ C.ys r + (t * s) * ((Pi.single j (1 : ℝ) : Fin (p - 1) → ℝ) r) :=
      funext fun s ↦ by dsimp only [y]; rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hfn]
    fun_prop
  have hjet0 : ∀ (M : MultiIndex (p - 1)) (t : ℝ),
      jetEval 0 M (y t) 0 = fun idx : JetIdx 0 M ↦
        if idx.2.1 = 0 then C.ys idx.1
        else if idx.2.1 = 1 ∧ idx.1 = j then t else 0 := by
    intro M t
    ext idx
    rw [jetEval_affineCurve]
    by_cases h0 : idx.2.1 = 0
    · simp [h0]
    · by_cases h1 : idx.2.1 = 1
      · by_cases hj : idx.1 = j <;> simp [h1, hj]
      · simp [h0, h1]
  have hjet0_add : ∀ t : ℝ, jetEval 0 (C.R - MultiIndex.const (p - 1) 2) (y t) 0 =
      Yqs + t • Pi.single idx₁ (1 : ℝ) := by
    intro t
    ext ⟨r, ⟨α, h0, hα⟩⟩
    rw [hjet0]
    dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hYqs : Yqs ⟨r, ⟨α, h0, hα⟩⟩ = if α = 0 then C.ys r else 0 :=
      eqJet_apply 0 (C.R - MultiIndex.const (p - 1) 2) C.ys r α h0 hα
    rw [hYqs]
    by_cases hα0 : α = 0
    · subst hα0
      have hne : (⟨r, ⟨0, h0, hα⟩⟩ : JetIdx 0 (C.R - MultiIndex.const (p - 1) 2)) ≠ idx₁ :=
        fun h ↦ by have h01 : (0 : ℕ) = 1 := congrArg (fun z ↦ z.2.1) h; omega
      rw [ite_eq_left rfl, ite_eq_left rfl, Pi.single_eq_of_ne hne, mul_zero, add_zero]
    · by_cases hα1 : α = 1
      · subst hα1
        rw [ite_eq_right hα0, ite_eq_right hα0, zero_add]
        by_cases hrj : r = j
        · subst hrj
          have heq : (⟨r, ⟨1, h0, hα⟩⟩ : JetIdx 0 (C.R - MultiIndex.const (p - 1) 2)) = idx₁ :=
            rfl
          rw [ite_eq_left ⟨rfl, rfl⟩, heq, Pi.single_eq_same, mul_one]
        · have hne : (⟨r, ⟨1, h0, hα⟩⟩ : JetIdx 0 (C.R - MultiIndex.const (p - 1) 2)) ≠ idx₁ :=
            fun h ↦ hrj (congrArg Sigma.fst h)
          rw [ite_eq_right (fun h ↦ hrj h.2), Pi.single_eq_of_ne hne, mul_zero]
      · have hne : (⟨r, ⟨α, h0, hα⟩⟩ : JetIdx 0 (C.R - MultiIndex.const (p - 1) 2)) ≠ idx₁ :=
          fun h ↦ hα1 (congrArg (fun z ↦ z.2.1) h)
        rw [ite_eq_right hα0, ite_eq_right hα0, ite_eq_right (fun h ↦ hα1 h.1),
          Pi.single_eq_of_ne hne, mul_zero, add_zero]
  have hjet0_sub : ∀ t : ℝ, jetEval 0 (C.R - MultiIndex.const (p - 1) 2) (y (-t)) 0 =
      Yqs - t • Pi.single idx₁ (1 : ℝ) := fun t ↦ by
    calc jetEval 0 (C.R - MultiIndex.const (p - 1) 2) (y (-t)) 0
        = Yqs + (-t) • Pi.single idx₁ (1 : ℝ) := hjet0_add (-t)
      _ = Yqs + -(t • Pi.single idx₁ (1 : ℝ)) := by rw [neg_smul]
      _ = Yqs - t • Pi.single idx₁ (1 : ℝ) := (sub_eq_add_neg Yqs (t • Pi.single idx₁ (1 : ℝ))).symm
  have hjet0_at0 : ∀ M : MultiIndex (p - 1), jetEval 0 M (y 0) 0 = eqJet 0 M C.ys := by
    intro M
    ext ⟨r, ⟨α, h0, hM⟩⟩
    rw [hjet0, eqJet_apply (hαA := h0) (hαB := hM)]
    by_cases hα0 : α = 0 <;> simp [hα0]
  have hmem_nhds0 : (fun p : ℝ × ℝ ↦ jetEval 0 C.R (y p.1) p.2) ⁻¹' C.domFu ∈
      𝓝 ((0 : ℝ), (0 : ℝ)) := by
    refine ((continuous_jetEval_affineCurve C.R C.ys j).continuousAt).preimage_mem_nhds ?_
    refine C.isOpen_domFu.mem_nhds ?_
    change jetEval 0 C.R (y 0) 0 ∈ C.domFu
    rw [hjet0_at0]
    exact C.eqJet_mem_domFu
  rw [nhds_prod_eq] at hmem_nhds0
  obtain ⟨s₁, hs₁, s₂, hs₂, hprod⟩ := mem_prod_iff.mp hmem_nhds0
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.mem_nhds_iff.mp hs₁
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.mem_nhds_iff.mp hs₂
  let δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hdom_ball : ∀ t ∈ Metric.ball (0 : ℝ) δ, ∀ s ∈ Metric.ball (0 : ℝ) δ,
      jetEval 0 C.R (y t) s ∈ C.domFu := fun t ht s hs ↦ by
    have ht1 : t ∈ Metric.ball (0 : ℝ) δ₁ :=
      Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp ht) (min_le_left _ _))
    have hs2 : s ∈ Metric.ball (0 : ℝ) δ₂ :=
      Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hs) (min_le_right _ _))
    exact hprod (Set.mk_mem_prod (hball₁ ht1) (hball₂ hs2))
  have hR2_le_R1 : C.R - MultiIndex.const (p - 1) 2 ≤ C.R - MultiIndex.const (p - 1) 1 :=
    C.R_sub_two_le_R_sub_one
  have hR1_le_R : C.R - MultiIndex.const (p - 1) 1 ≤ C.R := fun r ↦ by
    simp only [Pi.sub_apply, MultiIndex.const_apply]; omega
  have heq_main : ∀ᶠ t in 𝓝 (0 : ℝ),
      C.Fq (Yqs - t • Pi.single idx₁ (1 : ℝ)) = C.Fq (Yqs + t • Pi.single idx₁ (1 : ℝ)) := by
    let qt : ℝ → ℝ → Fin p → ℝ := fun t s ↦
      C.Fq (jetEval 0 (C.R - MultiIndex.const (p - 1) 2) (y t) s)
    let vt : ℝ → ℝ → Fin p → ℝ := fun t s ↦
      C.Fv (jetEval 0 (C.R - MultiIndex.const (p - 1) 1) (y t) s)
    let ut : ℝ → ℝ → Fin (p - 1) → ℝ := fun t s ↦
      C.Fu (jetEval 0 C.R (y t) s)
    have hq_cont : ContinuousAt (fun t ↦ qt t 0) 0 := by
      have hqt0 : (fun t ↦ qt t 0) = fun t ↦ C.Fq (Yqs + t • Pi.single idx₁ (1 : ℝ)) :=
        funext fun t ↦ by dsimp only [qt]; rw [hjet0_add]
      rw [hqt0]
      have hcont_arg : ContinuousAt (fun t : ℝ ↦ Yqs + t • Pi.single idx₁ (1 : ℝ)) 0 := by
        fun_prop
      have hFq_cont : ContinuousAt C.Fq ((fun t : ℝ ↦ Yqs + t • Pi.single idx₁ (1 : ℝ)) 0) := by
        dsimp only
        rw [zero_smul, add_zero]
        exact (C.smooth_Fq.continuousOn.continuousWithinAt C.eqJet_mem_domFq).continuousAt
          (C.isOpen_domFq.mem_nhds C.eqJet_mem_domFq)
      exact ContinuousAt.comp (g := C.Fq)
        (f := fun t : ℝ ↦ Yqs + t • Pi.single idx₁ (1 : ℝ)) hFq_cont hcont_arg
    have hv_cont : ContinuousAt (fun t ↦ - vt t 0) 0 := by
      let idx₁_v : JetIdx 0 (C.R - MultiIndex.const (p - 1) 1) :=
        ⟨j, ⟨1, Nat.cast_nonneg _, C.one_le_R_sub_one j⟩⟩
      have hjetv : ∀ t, jetEval 0 (C.R - MultiIndex.const (p - 1) 1) (y t) 0 =
          Yvs + t • Pi.single idx₁_v (1 : ℝ) := by
        intro t
        ext ⟨r, ⟨α, h0, hα⟩⟩
        rw [hjet0]
        dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hYvs : Yvs ⟨r, ⟨α, h0, hα⟩⟩ = if α = 0 then C.ys r else 0 :=
          eqJet_apply 0 (C.R - MultiIndex.const (p - 1) 1) C.ys r α h0 hα
        rw [hYvs]
        by_cases hα0 : α = 0
        · subst hα0
          have hne : (⟨r, ⟨0, h0, hα⟩⟩ : JetIdx 0 (C.R - MultiIndex.const (p - 1) 1)) ≠ idx₁_v :=
            fun h ↦ by have h01 : (0 : ℕ) = 1 := congrArg (fun z ↦ z.2.1) h; omega
          rw [ite_eq_left rfl, ite_eq_left rfl, Pi.single_eq_of_ne hne, mul_zero, add_zero]
        · by_cases hα1 : α = 1
          · subst hα1
            rw [ite_eq_right hα0, ite_eq_right hα0, zero_add]
            by_cases hrj : r = j
            · subst hrj
              have heq : (⟨r, ⟨1, h0, hα⟩⟩ :
                  JetIdx 0 (C.R - MultiIndex.const (p - 1) 1)) = idx₁_v := rfl
              rw [ite_eq_left ⟨rfl, rfl⟩, heq, Pi.single_eq_same, mul_one]
            · have hne : (⟨r, ⟨1, h0, hα⟩⟩ :
                  JetIdx 0 (C.R - MultiIndex.const (p - 1) 1)) ≠ idx₁_v :=
                fun h ↦ hrj (congrArg Sigma.fst h)
              rw [ite_eq_right (fun h ↦ hrj h.2), Pi.single_eq_of_ne hne, mul_zero]
          · have hne : (⟨r, ⟨α, h0, hα⟩⟩ :
                JetIdx 0 (C.R - MultiIndex.const (p - 1) 1)) ≠ idx₁_v :=
              fun h ↦ hα1 (congrArg (fun z ↦ z.2.1) h)
            rw [ite_eq_right hα0, ite_eq_right hα0, ite_eq_right (fun h ↦ hα1 h.1),
              Pi.single_eq_of_ne hne, mul_zero, add_zero]
      have hvt0 : (fun t ↦ - vt t 0) = fun t ↦ - C.Fv (Yvs + t • Pi.single idx₁_v (1 : ℝ)) :=
        funext fun t ↦ by dsimp only [vt]; rw [hjetv]
      rw [hvt0]
      have hcont_arg : ContinuousAt (fun t : ℝ ↦ Yvs + t • Pi.single idx₁_v (1 : ℝ)) 0 := by
        fun_prop
      have hFv_cont : ContinuousAt C.Fv ((fun t : ℝ ↦ Yvs + t • Pi.single idx₁_v (1 : ℝ)) 0) := by
        dsimp only
        rw [zero_smul, add_zero]
        exact (C.smooth_Fv.continuousOn.continuousWithinAt C.eqJet_mem_domFv).continuousAt
          (C.isOpen_domFv.mem_nhds C.eqJet_mem_domFv)
      exact (ContinuousAt.comp (g := C.Fv)
        (f := fun t : ℝ ↦ Yvs + t • Pi.single idx₁_v (1 : ℝ)) hFv_cont hcont_arg).neg
    have hvt_at0 : - vt 0 0 = 0 := by
      dsimp only [vt]
      rw [hjet0_at0]
      have hev := C.Fv_eq_deriv Yvs C.eqJet_mem_domFv
      rw [jetRestrict_eqJet, jetTotalDeriv_eqJet] at hev
      rw [hev, neg_zero]
    have hqt_at0 : qt 0 0 = qs := by
      dsimp only [qt]; rw [hjet0_at0]
    let F_rev : JetSpace 0 C.R → (Fin (p - 1) → ℝ) := C.Fu ∘ negOddJet C.R
    have hF_rev_cd : ContDiffOn ℝ ∞ F_rev ((negOddJet C.R) ⁻¹' C.domFu) :=
      C.smooth_Fu.comp (negOddJet C.R).contDiff.contDiffOn fun _ h ↦ h
    have hF_rev_open : IsOpen ((negOddJet C.R) ⁻¹' C.domFu) :=
      C.isOpen_domFu.preimage (negOddJet C.R).continuous
    have hu_jet_tend : Tendsto
        (fun t ↦ jetEval 0 (MultiIndex.const (p - 1) (K_R : ℤ)) (fun s ↦ ut t (-s)) 0)
        (𝓝 (0 : ℝ)) (𝓝 (eqJet 0 (MultiIndex.const (p - 1) (K_R : ℤ)) us)) := by
      rw [tendsto_pi_nhds]
      intro ⟨r, ⟨γ, h0, hγ⟩⟩
      let idx_Fu : JetIdx 0 (C.R + MultiIndex.const (p - 1) (γ : ℤ)) :=
        ⟨j, ⟨1, Nat.cast_nonneg _, by
          have := C.two_le_R j
          simp only [Pi.add_apply, MultiIndex.const_apply]
          omega⟩⟩
      have hiter_lim : Tendsto
          (fun t ↦ jetIterTotalDeriv γ F_rev
            (eqJet 0 (C.R + MultiIndex.const (p - 1) (γ : ℤ)) C.ys +
              (-t) • Pi.single idx_Fu (1 : ℝ)) r)
          (𝓝 (0 : ℝ)) (𝓝 (eqJet 0 (MultiIndex.const (p - 1) (K_R : ℤ)) us ⟨r, ⟨γ, h0, hγ⟩⟩)) := by
        have hF_cd : ContDiffAt ℝ ∞ F_rev
            (jetRestrict le_rfl (MultiIndex.le_add_const C.R (Int.natCast_nonneg γ))
              (eqJet 0 (C.R + MultiIndex.const (p - 1) (γ : ℤ)) C.ys)) := by
          rw [jetRestrict_eqJet]
          exact hF_rev_cd.contDiffAt (hF_rev_open.mem_nhds (by
            change negOddJet C.R Yus ∈ C.domFu
            rw [negOddJet_eqJet]
            exact C.eqJet_mem_domFu))
        have hcont_iter : ContinuousAt (fun Z ↦ jetIterTotalDeriv γ F_rev Z r)
            ((fun t : ℝ ↦ eqJet 0 (C.R + MultiIndex.const (p - 1) (γ : ℤ)) C.ys +
              (-t) • Pi.single idx_Fu (1 : ℝ)) 0) := by
          dsimp only
          rw [neg_zero, zero_smul, add_zero]
          exact ((contDiff_apply ℝ (fun _ : Fin (p - 1) ↦ ℝ) r).contDiffAt.comp _
            (contDiffAt_jetIterTotalDeriv γ hF_cd)).continuousAt
        have hcont_arg : ContinuousAt
            (fun t : ℝ ↦ eqJet 0 (C.R + MultiIndex.const (p - 1) (γ : ℤ)) C.ys +
              (-t) • Pi.single idx_Fu (1 : ℝ)) 0 := by
          fun_prop
        have htend := (ContinuousAt.comp (g := fun Z ↦ jetIterTotalDeriv γ F_rev Z r)
          (f := fun t : ℝ ↦ eqJet 0 (C.R + MultiIndex.const (p - 1) (γ : ℤ)) C.ys +
            (-t) • Pi.single idx_Fu (1 : ℝ)) hcont_iter hcont_arg).tendsto
        have hval : jetIterTotalDeriv γ F_rev
            ((fun t : ℝ ↦ eqJet 0 (C.R + MultiIndex.const (p - 1) (γ : ℤ)) C.ys +
              (-t) • Pi.single idx_Fu (1 : ℝ)) 0) r =
            eqJet 0 (MultiIndex.const (p - 1) (K_R : ℤ)) us ⟨r, ⟨γ, h0, hγ⟩⟩ := by
          dsimp only
          rw [neg_zero, zero_smul, add_zero, eqJet_apply (hαA := h0) (hαB := hγ)]
          cases γ with
          | zero =>
            rw [ite_eq_left rfl, jetIterTotalDeriv_zero]
            change C.Fu (negOddJet C.R Yus) r = us r
            rw [negOddJet_eqJet]
          | succ m =>
            rw [jetIterTotalDeriv_eqJet_succ, Pi.zero_apply, ite_eq_right (Nat.succ_ne_zero m)]
        dsimp only [Function.comp_def] at htend
        rw [hval] at htend
        exact htend
      refine hiter_lim.congr' ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
      have hfu_eq : (fun s' ↦ ut t (-s')) = fun s' ↦ F_rev (jetEval 0 C.R (y (-t)) s') := by
        ext s'
        dsimp only [ut, F_rev, Function.comp_apply]
        have hy_neg : (fun s'' ↦ y t (-s'')) = y (-t) := by
          ext s'' a
          simp only [y, Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul, mul_neg]
        rw [jetEval_comp_neg C.R (y t) (fun r ↦ contDiff_pi.mp (hy_cd t) r) s', hy_neg]
      have hmem_F : ∀ s' ∈ Metric.ball (0 : ℝ) δ,
          jetEval 0 C.R (y (-t)) s' ∈ (negOddJet C.R) ⁻¹' C.domFu := by
        intro s' hs'
        change negOddJet C.R (jetEval 0 C.R (y (-t)) s') ∈ C.domFu
        have hneg_s' : -s' ∈ Metric.ball (0 : ℝ) δ := by
          simpa [Metric.mem_ball, Real.dist_eq, abs_neg] using hs'
        have hy_neg : (fun s'' ↦ y t (-s'')) = y (-t) := by
          ext s'' a
          simp only [y, Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul, mul_neg]
        have hcomp := jetEval_comp_neg C.R (y t) (fun r ↦ contDiff_pi.mp (hy_cd t) r) s'
        rw [hy_neg] at hcomp
        rw [← hcomp]
        exact hdom_ball t ht (-s') hneg_s'
      have h0ball : (0 : ℝ) ∈ Metric.ball (0 : ℝ) δ := Metric.mem_ball_self hδ
      have hiter := congr_fun (iteratedDeriv_comp_jetEval_on hF_rev_open hF_rev_cd
        Metric.isOpen_ball (fun r ↦ contDiff_pi.mp (hy_cd (-t)) r) hmem_F γ 0 h0ball) r
      have hcomp_cd : ContDiffOn ℝ ∞ (fun s' ↦ F_rev (jetEval 0 C.R (y (-t)) s'))
          (Metric.ball (0 : ℝ) δ) :=
        hF_rev_cd.comp (contDiff_jetEval_affineCurve C.R C.ys j (-t)).contDiffOn hmem_F
      have hpi_iter := iteratedDeriv_pi_apply_on γ Metric.isOpen_ball hcomp_cd r h0ball
      have hjet_Fu : jetEval 0 (C.R + MultiIndex.const (p - 1) (γ : ℤ)) (y (-t)) 0 =
          eqJet 0 (C.R + MultiIndex.const (p - 1) (γ : ℤ)) C.ys +
            (-t) • Pi.single idx_Fu (1 : ℝ) := by
        ext ⟨r', ⟨α, h0', hα'⟩⟩
        rw [hjet0]
        dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hY_eq : eqJet 0 (C.R + MultiIndex.const (p - 1) (γ : ℤ)) C.ys ⟨r', ⟨α, h0', hα'⟩⟩ =
            if α = 0 then C.ys r' else 0 :=
          eqJet_apply 0 (C.R + MultiIndex.const (p - 1) (γ : ℤ)) C.ys r' α h0' hα'
        rw [hY_eq]
        by_cases hα0 : α = 0
        · subst hα0
          have hne : (⟨r', ⟨0, h0', hα'⟩⟩ :
              JetIdx 0 (C.R + MultiIndex.const (p - 1) (γ : ℤ))) ≠ idx_Fu :=
            fun h ↦ by have h01 : (0 : ℕ) = 1 := congrArg (fun z ↦ z.2.1) h; omega
          rw [ite_eq_left rfl, ite_eq_left rfl, Pi.single_eq_of_ne hne, mul_zero, add_zero]
        · by_cases hα1 : α = 1
          · subst hα1
            rw [ite_eq_right hα0, ite_eq_right hα0, zero_add]
            by_cases hrj : r' = j
            · subst hrj
              have heq : (⟨r', ⟨1, h0', hα'⟩⟩ :
                  JetIdx 0 (C.R + MultiIndex.const (p - 1) (γ : ℤ))) = idx_Fu := rfl
              rw [ite_eq_left ⟨rfl, rfl⟩, heq, Pi.single_eq_same, mul_one]
            · have hne : (⟨r', ⟨1, h0', hα'⟩⟩ :
                  JetIdx 0 (C.R + MultiIndex.const (p - 1) (γ : ℤ))) ≠ idx_Fu :=
                fun h ↦ hrj (congrArg Sigma.fst h)
              rw [ite_eq_right (fun h ↦ hrj h.2), Pi.single_eq_of_ne hne, mul_zero]
          · have hne : (⟨r', ⟨α, h0', hα'⟩⟩ :
                JetIdx 0 (C.R + MultiIndex.const (p - 1) (γ : ℤ))) ≠ idx_Fu :=
              fun h ↦ hα1 (congrArg (fun z ↦ z.2.1) h)
            rw [ite_eq_right hα0, ite_eq_right hα0, ite_eq_right (fun h ↦ hα1 h.1),
              Pi.single_eq_of_ne hne, mul_zero, add_zero]
      rw [jetEval_apply (hαA := h0) (hαB := hγ)]
      have hfu_r : (fun s ↦ ut t (-s) r) = fun s' ↦ F_rev (jetEval 0 C.R (y (-t)) s') r :=
        funext fun s' ↦ congr_fun (congr_fun hfu_eq s') r
      rw [hfu_r, ← hpi_iter, hiter, hjet_Fu]
    have hZ_tend : Tendsto
        (fun t ↦ (mechStatePair (qt t 0) (-vt t 0),
          jetEval 0 (MultiIndex.const (p - 1) (K_R : ℤ)) (fun s ↦ ut t (-s)) 0))
        (𝓝 (0 : ℝ)) (𝓝 (mechStatePair qs 0, eqJet 0 (MultiIndex.const (p - 1) (K_R : ℤ)) us)) := by
      have hstate_cont : ContinuousAt (fun t ↦ mechStatePair (qt t 0) (-vt t 0)) 0 := by
        refine continuousAt_pi.mpr fun idx ↦ ?_
        by_cases hidx : idx.1 < p
        · have hfn : (fun t ↦ mechStatePair (qt t 0) (-vt t 0) idx) =
              fun t ↦ qt t 0 ⟨idx.1, hidx⟩ := funext fun t ↦ mechStatePair_lt _ _ hidx
          rw [hfn]
          exact (continuousAt_pi.mp hq_cont) ⟨idx.1, hidx⟩
        · have hfn : (fun t ↦ mechStatePair (qt t 0) (-vt t 0) idx) =
              fun t ↦ (-vt t 0) ⟨idx.1 - p, by omega⟩ :=
            funext fun t ↦ mechStatePair_ge _ _ hidx
          rw [hfn]
          exact (continuousAt_pi.mp hv_cont) ⟨idx.1 - p, by omega⟩
      have hstate_tend : Tendsto (fun t ↦ mechStatePair (qt t 0) (-vt t 0)) (𝓝 (0 : ℝ))
          (𝓝 (mechStatePair qs 0)) := by
        simpa [hqt_at0, hvt_at0] using hstate_cont.tendsto
      exact hstate_tend.prodMk_nhds hu_jet_tend
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ, hZ_tend.eventually C.left_inv_state]
      with t ht hleft
    have hball_mem : ∀ s ∈ Metric.ball (0 : ℝ) δ,
        jetEval 0 C.R (y t) (-s) ∈ C.domFu := fun s hs ↦
      hdom_ball t ht (-s) (by simpa [Metric.mem_ball, Real.dist_eq, abs_neg] using hs)
    have hdom_Fv_neg : ∀ s ∈ Metric.ball (0 : ℝ) δ,
        jetEval 0 (C.R - MultiIndex.const (p - 1) 1) (y t) (-s) ∈ C.domFv := fun s hs ↦ by
      rw [← jetRestrict_jetEval le_rfl hR1_le_R]
      exact C.restrict_domFu_subset_domFv _ (hball_mem s hs)
    have hdom_Fq_neg : ∀ s ∈ Metric.ball (0 : ℝ) δ,
        jetEval 0 (C.R - MultiIndex.const (p - 1) 2) (y t) (-s) ∈ C.domFq := fun s hs ↦ by
      rw [← jetRestrict_jetEval le_rfl hR2_le_R1]
      exact C.restrict_domFv_subset_domFq _ (hdom_Fv_neg s hs)
    have hu_rev_cd : ∀ r, ContDiffOn ℝ ∞ (fun s ↦ ut t (-s) r) (Metric.ball (0 : ℝ) δ) := by
      have hjet_cd : ContDiff ℝ ∞ (fun s ↦ jetEval 0 C.R (y t) (-s)) :=
        (contDiff_jetEval_affineCurve C.R C.ys j t).comp contDiff_neg
      have hut_cd : ContDiffOn ℝ ∞ (fun s ↦ ut t (-s)) (Metric.ball (0 : ℝ) δ) :=
        C.smooth_Fu.comp hjet_cd.contDiffOn hball_mem
      exact fun r ↦ contDiffOn_pi.mp hut_cd r
    have hqt_deriv : ∀ s ∈ Metric.ball (0 : ℝ) δ,
        HasDerivAt (qt t) (vt t s) s := fun s hs ↦ by
      have hmem_s : jetEval 0 (C.R - MultiIndex.const (p - 1) 2) (y t) s ∈ C.domFq := by
        rw [← jetRestrict_jetEval le_rfl hR2_le_R1, ← jetRestrict_jetEval le_rfl hR1_le_R]
        exact C.restrict_domFv_subset_domFq _ (C.restrict_domFu_subset_domFv _
          (hdom_ball t ht s hs))
      have hmem_v : jetEval 0 (C.R - MultiIndex.const (p - 1) 1) (y t) s ∈ C.domFv := by
        rw [← jetRestrict_jetEval le_rfl hR1_le_R]
        exact C.restrict_domFu_subset_domFv _ (hdom_ball t ht s hs)
      have hFq_diff : DifferentiableAt ℝ C.Fq
          (jetEval 0 (C.R - MultiIndex.const (p - 1) 2) (y t) s) :=
        (C.smooth_Fq.differentiableOn (by simp) _ hmem_s).differentiableAt
          (C.isOpen_domFq.mem_nhds hmem_s)
      have hd := hasDerivAt_comp_jetEval (fun r ↦ contDiff_pi.mp (hy_cd t) r) hFq_diff
      have hvt_eq : jetTotalDeriv C.Fq
          (jetEval 0 ((C.R - MultiIndex.const (p - 1) 2) + MultiIndex.const (p - 1) 1) (y t) s) =
          vt t s := by
        have hfv := C.Fv_eq_deriv _ hmem_v
        rw [jetRestrict_jetEval] at hfv
        exact hfv.symm
      simpa only [qt, hvt_eq] using hd
    have hvt_deriv : ∀ s ∈ Metric.ball (0 : ℝ) δ,
        HasDerivAt (vt t) (C.mech.accelField (qt t s) (vt t s) (ut t s)) s := fun s hs ↦ by
      have hmem_v : jetEval 0 (C.R - MultiIndex.const (p - 1) 1) (y t) s ∈ C.domFv := by
        rw [← jetRestrict_jetEval le_rfl hR1_le_R]
        exact C.restrict_domFu_subset_domFv _ (hdom_ball t ht s hs)
      have hFv_diff : DifferentiableAt ℝ C.Fv
          (jetEval 0 (C.R - MultiIndex.const (p - 1) 1) (y t) s) :=
        (C.smooth_Fv.differentiableOn (by simp) _ hmem_v).differentiableAt
          (C.isOpen_domFv.mem_nhds hmem_v)
      have hd := hasDerivAt_comp_jetEval (fun r ↦ contDiff_pi.mp (hy_cd t) r) hFv_diff
      have hacc := C.accel_eq_Fu _ (hdom_ball t ht s hs)
      rw [jetRestrict_jetEval, jetRestrict_jetEval, jetRestrict_jetEval] at hacc
      simpa only [vt, qt, ut, hacc] using hd
    let q_rev : ℝ → Fin p → ℝ := fun s ↦ qt t (-s)
    let u_rev : ℝ → Fin (p - 1) → ℝ := fun s ↦ ut t (-s)
    have hq_rev_deriv : ∀ s ∈ Metric.ball (0 : ℝ) δ,
        HasDerivAt q_rev (-vt t (-s)) s := fun s hs ↦ by
      have hneg_s : -s ∈ Metric.ball (0 : ℝ) δ := by
        simpa [Metric.mem_ball, Real.dist_eq, abs_neg] using hs
      exact ((hqt_deriv (-s) hneg_s).scomp s (hasDerivAt_neg s)).congr_deriv (by rw [neg_one_smul])
    have hderiv_q_rev : ∀ s ∈ Metric.ball (0 : ℝ) δ, deriv q_rev s = -vt t (-s) :=
      fun s hs ↦ (hq_rev_deriv s hs).deriv
    have hsol_rev : C.mech.toGeneralizedDynamics.IsSolution (Metric.ball (0 : ℝ) δ)
        (fun s ↦ mechStatePair (q_rev s) (deriv q_rev s)) u_rev := by
      intro s hs
      have hneg_s : -s ∈ Metric.ball (0 : ℝ) δ := by
        simpa [Metric.mem_ball, Real.dist_eq, abs_neg] using hs
      have hmem_q : q_rev s ∈ C.mech.domain :=
        C.mem_domain_Fq _ (hdom_Fq_neg s hs)
      refine ⟨?_, ?_⟩
      · simp only [MechanicalLagrangian.toGeneralizedDynamics_domain, Set.mem_ofPred_eq,
          mechQPart_mechStatePair]
        exact hmem_q
      · have hq_d : HasDerivAt q_rev (deriv q_rev s) s := by
          rw [hderiv_q_rev s hs]; exact hq_rev_deriv s hs
        have hnegv_d : HasDerivAt (fun s' ↦ -vt t (-s'))
            (C.mech.accelField (q_rev s) (deriv q_rev s) (u_rev s)) s := by
          have hcomp := ((hvt_deriv (-s) hneg_s).scomp s (hasDerivAt_neg s)).neg
          refine hcomp.congr_deriv ?_
          rw [neg_one_smul, neg_neg, hderiv_q_rev s hs, C.mech.accelField_neg_vel]
        have hdq_d : HasDerivAt (deriv q_rev)
            (C.mech.accelField (q_rev s) (deriv q_rev s) (u_rev s)) s := by
          have hev_dq : deriv q_rev =ᶠ[𝓝 s] fun s' ↦ -vt t (-s') := by
            filter_upwards [Metric.isOpen_ball.mem_nhds hs] with s' hs'
            exact hderiv_q_rev s' hs'
          exact hnegv_d.congr_of_eventuallyEq hev_dq
        have hdyn := C.mech.toGeneralizedDynamics_rhs (mechStatePair (q_rev s) (deriv q_rev s))
          (jetEval 0 C.mech.toGeneralizedDynamics.B u_rev s)
        rw [hasDerivAt_pi]
        intro idx
        have hdyn_idx := congrArg (fun z ↦ z idx) hdyn
        rw [mechQPart_mechStatePair, mechVPart_mechStatePair] at hdyn_idx
        have hu_eq : (fun j : Fin (p - 1) ↦
            jetEval 0 C.mech.toGeneralizedDynamics.B u_rev s ⟨j, ⟨0, le_rfl, le_rfl⟩⟩) =
            u_rev s := by
          ext r
          have hB : C.mech.toGeneralizedDynamics.B r = 0 :=
            congr_fun C.mech.toGeneralizedDynamics_B r
          rw [jetEval_apply (hαA := le_rfl) (hαB := by simp [hB]), iteratedDeriv_zero]
        have hdyn_u := hdyn_idx.trans (congrArg (fun u' ↦
          mechStatePair (deriv q_rev s)
            (C.mech.accelField (q_rev s) (deriv q_rev s) u') idx) hu_eq)
        rw [hdyn_u]
        by_cases hidx : idx.1 < p
        · have hfn : (fun s' ↦ mechStatePair (q_rev s') (deriv q_rev s') idx) =
              fun s' ↦ q_rev s' ⟨idx.1, hidx⟩ := funext fun s' ↦ mechStatePair_lt _ _ hidx
          rw [hfn, mechStatePair_lt _ _ hidx]
          exact hasDerivAt_comp_proj_bounds hq_d ⟨idx.1, hidx⟩
        · have hfn : (fun s' ↦ mechStatePair (q_rev s') (deriv q_rev s') idx) =
              fun s' ↦ deriv q_rev s' ⟨idx.1 - p, by omega⟩ :=
            funext fun s' ↦ mechStatePair_ge _ _ hidx
          rw [hfn, mechStatePair_ge _ _ hidx]
          exact hasDerivAt_comp_proj_bounds hdq_d ⟨idx.1 - p, by omega⟩
    let φ : (Fin (2 * p) → ℝ) → JetSpace 0 (MultiIndex.const (p - 1) (0 : ℤ)) →
        (Fin (p - 1) → ℝ) := fun x _ ↦ C.flatOutput (mechQPart x)
    let Dφ : Set ((Fin (2 * p) → ℝ) × JetSpace 0 (MultiIndex.const (p - 1) (0 : ℤ))) :=
      {pXU | mechQPart pXU.1 ∈ C.mech.domain}
    have hDφ_open : IsOpen Dφ := C.mech.isOpen_domain.preimage
      ((continuous_pi fun r : Fin p ↦
        continuous_apply (i := (⟨r.1, by omega⟩ : Fin (2 * p)))).comp continuous_fst)
    have hφ_cd : ContDiffOn ℝ ∞ (Function.uncurry φ) Dφ := by
      have hq_cd : ContDiff ℝ ∞ (fun pXU : (Fin (2 * p) → ℝ) ×
          JetSpace 0 (MultiIndex.const (p - 1) (0 : ℤ)) ↦ mechQPart pXU.1) :=
        contDiff_pi.mpr fun r ↦
          (contDiff_apply ℝ (fun _ : Fin (2 * p) ↦ ℝ) ⟨r.1, by omega⟩).comp contDiff_fst
      exact C.smooth_flatOutput.comp hq_cd.contDiffOn fun _ h ↦ h
    have hmemφ : ∀ s ∈ Metric.ball (0 : ℝ) δ,
        (mechStatePair (q_rev s) (deriv q_rev s),
          jetEval 0 (MultiIndex.const (p - 1) (0 : ℤ)) u_rev s) ∈ Dφ := fun s hs ↦ by
      change mechQPart (mechStatePair (q_rev s) (deriv q_rev s)) ∈ C.mech.domain
      rw [mechQPart_mechStatePair]
      exact C.mem_domain_Fq _ (hdom_Fq_neg s hs)
    have hbase : ∀ s ∈ Metric.ball (0 : ℝ) δ,
        φ (mechStatePair (q_rev s) (deriv q_rev s))
          (jetEval 0 (MultiIndex.const (p - 1) (0 : ℤ)) u_rev s) = y (-t) s := fun s hs ↦ by
      dsimp only [φ]
      rw [mechQPart_mechStatePair]
      ext r
      rw [C.flatOutput_Fq _ (hdom_Fq_neg s hs)]
      change y t (-s) r = y (-t) s r
      simp only [y, Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul, mul_neg]
    have hl0 : C.mech.toGeneralizedDynamics.B ≤ MultiIndex.const (p - 1) (0 : ℤ) := by
      rw [MechanicalLagrangian.toGeneralizedDynamics_B]; rfl
    have hiter_rev := sysIterDeriv_comp_isSolution_on C.mech.toGeneralizedDynamics hl0
      hDφ_open hφ_cd Metric.isOpen_ball hsol_rev hu_rev_cd hmemφ hbase
    have h0ball : (0 : ℝ) ∈ Metric.ball (0 : ℝ) δ := Metric.mem_ball_self hδ
    have hq0_eq : q_rev 0 = qt t 0 := by simp [q_rev]
    have hdq0_eq : deriv q_rev 0 = -vt t 0 := by rw [hderiv_q_rev 0 h0ball, neg_zero]
    have hsys_eq : ∀ (hML : ∀ r, (C.R - MultiIndex.const (p - 1) 2) r ≤ ((K_R - 0 : ℕ) : ℤ)),
        sysOutputJet C.mech.toGeneralizedDynamics hl0 φ
          (C.R - MultiIndex.const (p - 1) 2) hML (Nat.zero_le K_R)
          (mechStatePair (qt t 0) (-vt t 0))
          (jetEval 0 (MultiIndex.const (p - 1) (K_R : ℤ)) u_rev 0) =
        jetEval 0 (C.R - MultiIndex.const (p - 1) 2) (y (-t)) 0 := by
      intro hML
      ext ⟨r, ⟨α, h0, hα⟩⟩
      rw [sysOutputJet_def]
      have hle : (0 : ℕ) + α ≤ K_R := by
        have h1 := hR_KR r
        simp only [Nat.sub_zero] at h1
        omega
      dsimp only
      rw [jetRestrict_jetEval le_rfl (MultiIndex.const_nat_le hle), ← hq0_eq, ← hdq0_eq]
      exact hiter_rev α 0 h0ball r
    have hleft' : C.Fq (jetEval 0 (C.R - MultiIndex.const (p - 1) 2) (y (-t)) 0) = qt t 0 := by
      have h1 : C.Fq (sysOutputJet C.mech.toGeneralizedDynamics hl0 φ
          (C.R - MultiIndex.const (p - 1) 2) hR_KR (Nat.zero_le K_R)
          (mechStatePair (qt t 0) (-vt t 0))
          (jetEval 0 (MultiIndex.const (p - 1) (K_R : ℤ)) u_rev 0)) =
        mechQPart (mechStatePair (qt t 0) (-vt t 0)) := hleft
      rw [hsys_eq hR_KR, mechQPart_mechStatePair] at h1
      exact h1
    rw [← hjet0_sub t, hleft', ← hjet0_add t]
  let g : ℝ → ℝ := fun t ↦ C.Fq (Yqs + t • Pi.single idx₁ (1 : ℝ)) i
  have hg_even : (fun t ↦ g (-t)) =ᶠ[𝓝 (0 : ℝ)] g := by
    filter_upwards [heq_main] with t ht
    change C.Fq (Yqs + (-t) • Pi.single idx₁ (1 : ℝ)) i =
      C.Fq (Yqs + t • Pi.single idx₁ (1 : ℝ)) i
    rw [neg_smul, ← sub_eq_add_neg, ht]
  have hFq_diff : DifferentiableAt ℝ (fun Z ↦ C.Fq Z i) Yqs :=
    ((contDiffOn_pi.mp C.smooth_Fq i).differentiableOn (by simp) Yqs
      C.eqJet_mem_domFq).differentiableAt (C.isOpen_domFq.mem_nhds C.eqJet_mem_domFq)
  have hline : HasDerivAt (fun t : ℝ ↦ Yqs + t • Pi.single idx₁ (1 : ℝ))
      (Pi.single idx₁ (1 : ℝ)) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (Pi.single idx₁ (1 : ℝ)) |>.const_add Yqs
  have hFq_at0 : DifferentiableAt ℝ (fun Z ↦ C.Fq Z i)
      ((fun t : ℝ ↦ Yqs + t • Pi.single idx₁ (1 : ℝ)) 0) := by
    dsimp only
    rwa [zero_smul, add_zero]
  have hg_deriv : HasDerivAt g (AdjointSensitivity.coordJacobian C.Fq Yqs i idx₁) 0 := by
    have hcomp : HasDerivAt ((fun Z ↦ C.Fq Z i) ∘ fun t : ℝ ↦ Yqs + t • Pi.single idx₁ (1 : ℝ))
        ((fderiv ℝ (fun Z ↦ C.Fq Z i) ((fun t : ℝ ↦ Yqs + t • Pi.single idx₁ (1 : ℝ)) 0))
          (Pi.single idx₁ (1 : ℝ))) 0 :=
      hFq_at0.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
    exact hcomp.congr_deriv (by
      dsimp only
      rw [zero_smul, add_zero, AdjointSensitivity.coordJacobian_apply])
  have hg_neg_deriv : HasDerivAt (fun t ↦ g (-t))
      (-AdjointSensitivity.coordJacobian C.Fq Yqs i idx₁) 0 := by
    have h0 : HasDerivAt g (AdjointSensitivity.coordJacobian C.Fq Yqs i idx₁) (-0) := by
      rw [neg_zero]
      exact hg_deriv
    exact (h0.scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))).congr_deriv (by rw [neg_smul, one_smul])
  have heq_d : -AdjointSensitivity.coordJacobian C.Fq Yqs i idx₁ =
      AdjointSensitivity.coordJacobian C.Fq Yqs i idx₁ := by
    rw [← hg_neg_deriv.deriv, hg_even.deriv_eq, hg_deriv.deriv]
  linarith

end TimeReversal

end Papers.arxiv_2402_05023
