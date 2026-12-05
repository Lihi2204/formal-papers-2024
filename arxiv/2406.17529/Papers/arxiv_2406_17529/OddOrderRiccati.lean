module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pranab Sarkar, Pratik Majhi, Madan Mohan
   Panja, Benoy Talukdar, "Inverse variational problem for equations in the Riccati chain",
   arXiv:2406.17529 (v1), https://arxiv.org/abs/2406.17529v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.FormalAdjoint
public import PaperLib.Analysis.Variational.JetEulerLagrange
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2406_17529.EvenOrderSelfAdjoint
public import Papers.arxiv_2406_17529.RiccatiChain

import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Odd-Order Riccati Chain Lagrangians, Repaired Self-Adjoint Theorems, and Erratum Witnesses

Formalizes Section 4 and the Appendix of `arXiv:2406.17529v1` under standard Lean axioms: Hojman
and Cole–Hopf pullback Lagrangians, repaired Euler–Lagrange identities under self-adjointness and
integrating-factor compatibility, erratum counterexamples, and non-vacuity witnesses.

## Main declarations
* `evenOrderLinearLagrangian`, `oddOrderRiccatiPotentialLagrangian`,
  `eulerLagrangeOrder_oddOrderRiccatiPotentialLagrangian`: Hojman linear Lagrangian and exponential
  Cole–Hopf pullback in `W = ∫ ω`.
* `riccati3S1`, `riccati3S2`, `riccati3S1_add_riccati3S2`,
  `eulerLagrangeOrder_four_evenOrderLinearLagrangian_selfAdjoint`,
  `oddOrderRiccatiPotentialLagrangian_two_unit_eq`: fourth-order divergence and `S₁ + S₂` checks.
* `oddOrderRiccatiPotentialLagrangian_unit_eq`,
  `eulerLagrangeOrder_evenOrderLinearLagrangian_repaired`,
  `eulerLagrangeOrder_oddOrderRiccati_repaired`,
  `eulerLagrangeOrder_riccati3_multiplier_repaired`, `eulerLagrangeOrder_riccati3_unit_repaired`:
  repaired `2n`-th order and `n = 2` variational equivalences under self-adjointness.
* `erratum_appendix_oddRiccati_counterexample`, `erratum_sec4_riccati3_counterexample`,
  `frozenRiccati3Lagrangian`, `no_oddOrder_frozen_lagrangian_alpha0`: erratum counterexamples.
* `witness_riccati3_repaired_selfAdjoint`, `witness_riccati3_multiplier_repaired`: witnesses.

## Source correspondence (`apstemplate.tex`, `arXiv:2406.17529v1`)
* `\label{psbtrhdrafteq20}`–`25`: `eulerLagrangeOrder_four_evenOrderLinearLagrangian_selfAdjoint`.
* `\label{psbtrhdrafteq26}`–`29`: `riccati3S1`, `riccati3S2`,
  `oddOrderRiccatiPotentialLagrangian_two_unit_eq`,
  `eulerLagrangeOrder_riccati3_multiplier_repaired`, `eulerLagrangeOrder_riccati3_unit_repaired`,
  `frozenRiccati3Lagrangian`.
* `\label{psbtrhdraftappendixeq1}`–`8`: `oddOrderRiccatiPotentialLagrangian_unit_eq`,
  `eulerLagrangeOrder_evenOrderLinearLagrangian_repaired`,
  `eulerLagrangeOrder_oddOrderRiccati_repaired`.

## Formalization Notes
* Section 4 `\label{psbtrhdrafteq26}`–`29` and Appendix `\label{psbtrhdraftappendixeq7}`–`8`:
  setting `r₀ = 1` and `r_j = α_{2n - j}` without self-adjointness causes `eulerLagrangeOrder (2n)`
  to vanish on `y = exp` (`W = id`) for `y^(2n) + y^(2n-1) - y = 0` (`n ≥ 2`), while freezing
  `e^{2 ∫ ω}` as a multiplier in `ω` drops `α₀`.
-/

@[expose] public section

namespace Papers.arxiv_2406_17529

open Filter Set Topology

/-! ### Private Smoothness and Reindexing Helpers -/

private lemma contDiffAt_iteratedDeriv_le {N k : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ N f x) (hk : k ≤ N) : ContDiffAt ℝ (N - k : ℕ) (iteratedDeriv k f) x := by
  induction k generalizing N f with
  | zero => simpa using hf
  | succ k ih =>
    rw [iteratedDeriv_succ', show (N - (k + 1) : ℕ) = (N - 1) - k by omega]
    exact ih (hf.derivWithin (by norm_cast; omega)) (by omega)

private lemma coe_withTop_enat_sub (a b : ℕ) :
    ((a : WithTop ℕ∞) - (b : WithTop ℕ∞)) = ((a - b : ℕ) : WithTop ℕ∞) := by
  rw [← WithTop.coe_natCast, ← WithTop.coe_natCast, ← WithTop.coe_sub, ← ENat.natCast_sub,
    WithTop.coe_natCast]

private lemma withTop_four_sub (i : Fin 5) :
    ((4 : WithTop ℕ∞) - (i.1 : ℕ)) = ((4 - i.1 : ℕ) : WithTop ℕ∞) := coe_withTop_enat_sub 4 i.1

private lemma exp_mul_self_eq (w : ℝ) : Real.exp w * Real.exp w = Real.exp (2 * w) := by
  rw [← Real.exp_add]; ring_nf

private lemma iteratedDeriv_exp_eq (k : ℕ) (x : ℝ) : iteratedDeriv k Real.exp x = Real.exp x := by
  simpa using congrFun (iteratedDeriv_exp_const_mul k 1) x

private lemma contDiffAt_evenRevCoeff_of_contDiffOn {n : ℕ} {r : Fin (2 * n + 1) → ℝ → ℝ}
    {S : Set ℝ} (hs : IsOpen S) (hr : ∀ i : Fin (2 * n + 1), ContDiffOn ℝ (2 * n - i.1) (r i) S)
    (k : Fin (2 * n + 1)) {x : ℝ} (hx : x ∈ S) :
    ContDiffAt ℝ (k.1 : ℕ) (evenRevCoeff n r k) x := by
  have hk := (hr ⟨2 * n - k.1, by omega⟩).contDiffAt (hs.mem_nhds hx)
  dsimp only at hk
  rw [show (2 : WithTop ℕ∞) * n = ((2 * n : ℕ) : WithTop ℕ∞) from by norm_cast,
    coe_withTop_enat_sub, show 2 * n - (2 * n - k.1) = k.1 by omega] at hk
  rwa [evenRevCoeff_def]

private lemma snoc_unit_rev_four (α : Fin 4 → ℝ → ℝ) (i : Fin 5) (t : ℝ) :
    (Fin.snoc α (fun _ ↦ 1) : Fin 5 → ℝ → ℝ) ⟨4 - i.1, by omega⟩ t =
      ![fun _ ↦ 1, α 3, α 2, α 1, α 0] i t := by
  fin_cases i
  · change (Fin.snoc α (fun _ ↦ 1) : Fin 5 → ℝ → ℝ) (Fin.last 4) t = 1; rw [Fin.snoc_last]
  · exact congrFun (Fin.snoc_castSucc (α := fun _ ↦ ℝ → ℝ) (fun _ ↦ 1) α (3 : Fin 4)) t
  · exact congrFun (Fin.snoc_castSucc (α := fun _ ↦ ℝ → ℝ) (fun _ ↦ 1) α (2 : Fin 4)) t
  · exact congrFun (Fin.snoc_castSucc (α := fun _ ↦ ℝ → ℝ) (fun _ ↦ 1) α (1 : Fin 4)) t
  · exact congrFun (Fin.snoc_castSucc (α := fun _ ↦ ℝ → ℝ) (fun _ ↦ 1) α (0 : Fin 4)) t

private lemma evenRevCoeff_mul_snoc_one (n : ℕ) (r₀ : ℝ → ℝ) (α : Fin (2 * n) → ℝ → ℝ) :
    evenRevCoeff n (fun i t ↦ r₀ t * (Fin.snoc α (fun _ ↦ 1) : Fin (2 * n + 1) → ℝ → ℝ)
        ⟨2 * n - i.1, by omega⟩ t) =
      fun k t ↦ r₀ t * (Fin.snoc α (fun _ ↦ 1) : Fin (2 * n + 1) → ℝ → ℝ) k t := by
  ext k t; rw [evenRevCoeff_apply]
  rw [show (⟨2 * n - (2 * n - k.1), by omega⟩ : Fin (2 * n + 1)) = k from
    Fin.ext (by dsimp; omega)]

private lemma nthOrderLinearOp_snoc_one_reindex {n : ℕ} (hn : 1 ≤ n)
    (α : Fin (2 * n) → ℝ → ℝ) (y : ℝ → ℝ) (x : ℝ) :
    ODE.nthOrderLinearOp (2 * n) (Fin.snoc α (fun _ ↦ 1)) y x =
      ODE.nthOrderLinearOp (2 * n - 1 + 1)
        (Fin.snoc (fun j : Fin (2 * n - 1 + 1) ↦ α ⟨j.1, by omega⟩) (fun _ ↦ 1)) y x := by
  rw [ODE.nthOrderLinearOp_apply, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.val_castSucc, Fin.snoc_last, Fin.val_last, one_mul]
  rw [nthOrderLinearOp_snoc_one,
    show iteratedDeriv (2 * n - 1 + 1) y x = iteratedDeriv (2 * n) y x by congr 1; omega,
    add_comm]
  congr 1; symm
  exact Finset.sum_bij (fun j _ ↦ ⟨j.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun j _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ ↦ rfl)

private lemma nthOrderLinearOp_snoc_one_exp {n : ℕ} (hn : 1 ≤ n) (α : Fin (2 * n) → ℝ → ℝ)
    (a : ℝ) {W : ℝ → ℝ} {x : ℝ} (hW : ContDiffAt ℝ (2 * n) W x) :
    ODE.nthOrderLinearOp (2 * n) (Fin.snoc α (fun _ ↦ 1)) (fun t ↦ a * Real.exp (W t)) x =
      a * Real.exp (W x) *
        riccatiChainExpr (2 * n - 1) (fun j ↦ α ⟨j.1, by omega⟩) (deriv W) x := by
  rw [show (fun t ↦ a * Real.exp (W t)) = a • (fun t ↦ 1 * Real.exp (W t)) from
    funext fun t ↦ by simp [smul_eq_mul], ODE.nthOrderLinearOp_smul,
    nthOrderLinearOp_snoc_one_reindex hn α]
  have hric := riccatiChainExpr_deriv_exp_eq (fun j : Fin (2 * n - 1 + 1) ↦ α ⟨j.1, by omega⟩)
    one_ne_zero (by rwa [show (2 * n - 1 + 1 : ℕ) = 2 * n by omega])
  rw [show ODE.nthOrderLinearOp (2 * n - 1 + 1)
        (Fin.snoc (fun j : Fin (2 * n - 1 + 1) ↦ α ⟨j.1, by omega⟩) (fun _ ↦ 1))
        (fun t ↦ 1 * Real.exp (W t)) x = (1 * Real.exp (W x)) *
        riccatiChainExpr (2 * n - 1) (fun j ↦ α ⟨j.1, by omega⟩) (deriv W) x by
      rw [hric]; field_simp [(by positivity : (1 : ℝ) * Real.exp (W x) ≠ 0)]]; ring

private lemma deriv_sub_iteratedDeriv_two_eq {f g : ℝ → ℝ} {S : Set ℝ} (hs : IsOpen S)
    (hf : ContDiffOn ℝ 4 f S) (hg : ContDiffOn ℝ 2 g S) {t : ℝ} (ht : t ∈ S) :
    deriv (fun s ↦ g s - iteratedDeriv 2 f s) t = -iteratedDeriv 3 f t + deriv g t := by
  rw [deriv_fun_sub ((hg.contDiffAt (hs.mem_nhds ht)).differentiableAt (by norm_num))
    ((contDiffAt_iteratedDeriv_le (hf.contDiffAt (hs.mem_nhds ht))
      (by decide : 2 ≤ 4)).differentiableAt (by norm_num)), ← iteratedDeriv_succ]; ring

/-! ### 1. Even-Order and Odd-Order Riccati Lagrangians -/

/-- Hojman linear-operator Lagrangian for the reverse-indexed `2n`-th order linear operator. -/
noncomputable def evenOrderLinearLagrangian (n : ℕ) (r : Fin (2 * n + 1) → ℝ → ℝ) :
    ℝ → (Fin (2 * n + 1) → ℝ) → ℝ :=
  CalculusOfVariations.linearOpLagrangian (2 * n) (evenRevCoeff n r)
theorem evenOrderLinearLagrangian_def (n : ℕ) (r : Fin (2 * n + 1) → ℝ → ℝ) :
    evenOrderLinearLagrangian n r =
      CalculusOfVariations.linearOpLagrangian (2 * n) (evenRevCoeff n r) := rfl
@[simp, grind =] theorem evenOrderLinearLagrangian_apply (n : ℕ) (r : Fin (2 * n + 1) → ℝ → ℝ)
    (x : ℝ) (v : Fin (2 * n + 1) → ℝ) : evenOrderLinearLagrangian n r x v =
      CalculusOfVariations.linearOpLagrangian (2 * n) (evenRevCoeff n r) x v := rfl

/-- Evaluation of `evenOrderLinearLagrangian n r` along `jetVec (2 * n) y x`. -/
theorem evenOrderLinearLagrangian_jetVec (n : ℕ) (r : Fin (2 * n + 1) → ℝ → ℝ)
    (y : ℝ → ℝ) (x : ℝ) : evenOrderLinearLagrangian n r x
      (CalculusOfVariations.jetVec (2 * n) y x) = y x * evenOrderLinearOp n r y x := by
  rw [evenOrderLinearLagrangian_apply, CalculusOfVariations.linearOpLagrangian_apply,
    evenOrderLinearOp_eq_nthOrderLinearOp, ODE.nthOrderLinearOp_apply]
  simp [CalculusOfVariations.jetVec_apply]

/-- Potential Lagrangian in `W` (`y = a * exp W`) pulling back `evenOrderLinearLagrangian n r`. -/
noncomputable def oddOrderRiccatiPotentialLagrangian (n : ℕ) (r : Fin (2 * n + 1) → ℝ → ℝ)
    (a : ℝ) : ℝ → (Fin (2 * n + 1) → ℝ) → ℝ :=
  CalculusOfVariations.pullbackJetLagrangian (2 * n) (fun u ↦ a * Real.exp u)
    (evenOrderLinearLagrangian n r)
theorem oddOrderRiccatiPotentialLagrangian_def (n : ℕ) (r : Fin (2 * n + 1) → ℝ → ℝ) (a : ℝ) :
    oddOrderRiccatiPotentialLagrangian n r a = CalculusOfVariations.pullbackJetLagrangian
      (2 * n) (fun u ↦ a * Real.exp u) (evenOrderLinearLagrangian n r) := rfl
@[simp, grind =] theorem oddOrderRiccatiPotentialLagrangian_apply (n : ℕ)
    (r : Fin (2 * n + 1) → ℝ → ℝ) (a : ℝ) (x : ℝ) (v : Fin (2 * n + 1) → ℝ) :
    oddOrderRiccatiPotentialLagrangian n r a x v = CalculusOfVariations.pullbackJetLagrangian
      (2 * n) (fun u ↦ a * Real.exp u) (evenOrderLinearLagrangian n r) x v := rfl

/-- Evaluation of `oddOrderRiccatiPotentialLagrangian n r a` along `jetVec (2 * n) W x`. -/
theorem oddOrderRiccatiPotentialLagrangian_jetVec {n : ℕ} (r : Fin (2 * n + 1) → ℝ → ℝ)
    (a : ℝ) {W : ℝ → ℝ} {x : ℝ} (hW : ContDiffAt ℝ (2 * n) W x) :
    oddOrderRiccatiPotentialLagrangian n r a x (CalculusOfVariations.jetVec (2 * n) W x) =
      (a * Real.exp (W x)) * evenOrderLinearOp n r (fun t ↦ a * Real.exp (W t)) x := by
  rw [oddOrderRiccatiPotentialLagrangian_apply, CalculusOfVariations.pullbackJetLagrangian_apply,
    show (fun k : Fin (2 * n + 1) ↦ CalculusOfVariations.chainJet (fun u ↦ a * Real.exp u) k.1
        (fun j : Fin (k.1 + 1) ↦ CalculusOfVariations.jetVec (2 * n) W x ⟨j.1, by omega⟩)) =
      CalculusOfVariations.jetVec (2 * n) (fun t ↦ a * Real.exp (W t)) x from by
      ext k; simp only [CalculusOfVariations.jetVec_apply]
      exact CalculusOfVariations.chainJet_eq_iteratedDeriv (contDiff_const.mul Real.contDiff_exp)
        (hW.of_le (by exact_mod_cast Nat.le_of_lt_succ k.isLt)),
    evenOrderLinearLagrangian_jetVec]

/-- Covariance bridge: `eulerLagrangeOrder (2 * n)` of `oddOrderRiccatiPotentialLagrangian n r a`
at `W` equals `a * exp(W x)` times `eulerLagrangeOrder (2 * n)` at `a * exp ∘ W`. -/
theorem eulerLagrangeOrder_oddOrderRiccatiPotentialLagrangian {n : ℕ}
    {r : Fin (2 * n + 1) → ℝ → ℝ} {S : Set ℝ} (hs : IsOpen S)
    (hr : ∀ i : Fin (2 * n + 1), ContDiffOn ℝ (2 * n - i.1) (r i) S)
    (a : ℝ) {W : ℝ → ℝ} {x : ℝ} (hx : x ∈ S) (hW : ContDiffAt ℝ (2 * n) W x) :
    CalculusOfVariations.eulerLagrangeOrder (2 * n)
        (oddOrderRiccatiPotentialLagrangian n r a) W x =
      a * Real.exp (W x) * CalculusOfVariations.eulerLagrangeOrder (2 * n)
        (evenOrderLinearLagrangian n r) (fun t ↦ a * Real.exp (W t)) x := by
  let φ : ℝ → ℝ := fun u ↦ a * Real.exp u
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := contDiff_const.mul Real.contDiff_exp
  have hy : ContDiffAt ℝ (2 * n) (φ ∘ W) x :=
    ((contDiff_const.mul Real.contDiff_exp : ContDiff ℝ (2 * n : ℕ) φ).contDiffAt).comp x hW
  have hcomp := CalculusOfVariations.eulerLagrangeOrder_comp_dependent
    (L := evenOrderLinearLagrangian n r) hφ hW (Eventually.of_forall fun t ↦ by
      rw [evenOrderLinearLagrangian_def]
      exact (differentiableAt_apply (0 : Fin (2 * n + 1)) _).mul (DifferentiableAt.fun_sum
        fun k _ ↦ (differentiableAt_const _).mul (differentiableAt_apply k _))) fun k ↦ by
    have hc (j : Fin (2 * n + 1)) := (contDiffAt_evenRevCoeff_of_contDiffOn hs hr j hx).of_le
      (by simp : (0 : WithTop ℕ∞) ≤ j.1)
    by_cases hk : k = 0
    · subst hk
      rw [show (fun t ↦ CalculusOfVariations.jetPartial (2 * n) (evenOrderLinearLagrangian n r)
            0 t (CalculusOfVariations.jetVec (2 * n) (φ ∘ W) t)) = fun t ↦
          evenRevCoeff n r 0 t * (φ ∘ W) t + ∑ j : Fin (2 * n + 1),
            evenRevCoeff n r j t * iteratedDeriv (j : ℕ) (φ ∘ W) t from funext fun t ↦ by
        rw [evenOrderLinearLagrangian_def,
          CalculusOfVariations.jetPartial_linearOpLagrangian_zero]
        simp [CalculusOfVariations.jetVec_apply]]
      exact ((hc 0).mul (hy.of_le (by simp))).add (ContDiffAt.sum fun j _ ↦
        (hc j).mul ((contDiffAt_iteratedDeriv_le hy (by omega : (j : ℕ) ≤ 2 * n)).of_le
          (by simp)))
    · rw [show (fun t ↦ CalculusOfVariations.jetPartial (2 * n) (evenOrderLinearLagrangian n r)
            k t (CalculusOfVariations.jetVec (2 * n) (φ ∘ W) t)) = fun t ↦
          evenRevCoeff n r k t * (φ ∘ W) t from funext fun t ↦ by
        rw [evenOrderLinearLagrangian_def, CalculusOfVariations.jetPartial_linearOpLagrangian_ne
          _ hk]; simp [CalculusOfVariations.jetVec_apply]]
      exact (contDiffAt_evenRevCoeff_of_contDiffOn hs hr k hx).mul
        (hy.of_le (by exact_mod_cast Nat.le_of_lt_succ k.isLt))
  rwa [← oddOrderRiccatiPotentialLagrangian_def,
    ((Real.hasDerivAt_exp (W x)).const_mul a).deriv] at hcomp

/-! ### 2. Fourth-Order Self-Adjoint Lagrangian & Repaired Riccati-3 -/

/-- Under fourth-order self-adjointness on an open set `S`, `eulerLagrangeOrder 4` of
`evenOrderLinearLagrangian 2 r` reproduces `2 * ((r_0 y'')'' + ((r_2 - r_0'') y')' + r_4 y)`. -/
theorem eulerLagrangeOrder_four_evenOrderLinearLagrangian_selfAdjoint {r : Fin 5 → ℝ → ℝ}
    {S : Set ℝ} (hs : IsOpen S) (hr : ∀ i : Fin 5, ContDiffOn ℝ (4 - i.1) (r i) S)
    (h1 : ∀ t ∈ S, r 1 t = 2 * deriv (r 0) t)
    (h3 : ∀ t ∈ S, r 3 t = deriv (fun s ↦ r 2 s - iteratedDeriv 2 (r 0) s) t)
    {y : ℝ → ℝ} {x : ℝ} (hx : x ∈ S) (hy : ContDiffAt ℝ 4 y x) :
    CalculusOfVariations.eulerLagrangeOrder 4 (evenOrderLinearLagrangian 2 r) y x =
      2 * evenOrderLinearOp 2 r y x ∧
    2 * evenOrderLinearOp 2 r y x = 2 * (iteratedDeriv 2 (fun s ↦ r 0 s * iteratedDeriv 2 y s) x +
      deriv (fun s ↦ (r 2 s - iteratedDeriv 2 (r 0) s) * deriv y s) x + r 4 x * y x) := by
  have hsa : ODE.IsSelfAdjointLinearOpOn 4 (evenRevCoeff 2 r) S :=
    (evenOrder_selfAdjoint_two_iff hs hr).mpr fun t ht ↦
      ⟨h1 t ht, by rw [h3 t ht]; exact deriv_sub_iteratedDeriv_two_eq hs (hr 0) (hr 2) ht⟩
  have hr₀ : ContDiffAt ℝ 3 (r 0) x :=
    ((hr 0).contDiffAt (hs.mem_nhds hx)).of_le (by rw [withTop_four_sub]; norm_num)
  have hr₂ : ContDiffAt ℝ 1 (r 2) x :=
    ((hr 2).contDiffAt (hs.mem_nhds hx)).of_le (by rw [withTop_four_sub]; norm_num)
  exact ⟨by rw [evenOrderLinearLagrangian_def,
      CalculusOfVariations.eulerLagrangeOrder_linearOpLagrangian_of_isSelfAdjoint hsa hx hy,
      evenOrderLinearOp_eq_nthOrderLinearOp],
    by rw [evenOrderLinearOp_two_eq_divergence hr₀ hr₂ hy (h1 x hx) (h3 x hx)]⟩

/-- First polynomial-derivative summand `S₁(x)` of the third-order Riccati expression. -/
noncomputable def riccati3S1 (α : Fin 4 → ℝ → ℝ) (ω : ℝ → ℝ) (x : ℝ) : ℝ :=
  iteratedDeriv 3 ω x + 4 * ω x * iteratedDeriv 2 ω x + α 3 x * iteratedDeriv 2 ω x +
    3 * deriv ω x ^ 2 + 6 * ω x ^ 2 * deriv ω x + 3 * α 3 x * ω x * deriv ω x
theorem riccati3S1_def (α : Fin 4 → ℝ → ℝ) (ω : ℝ → ℝ) :
    riccati3S1 α ω = fun x ↦ iteratedDeriv 3 ω x + 4 * ω x * iteratedDeriv 2 ω x +
      α 3 x * iteratedDeriv 2 ω x + 3 * deriv ω x ^ 2 + 6 * ω x ^ 2 * deriv ω x +
      3 * α 3 x * ω x * deriv ω x := rfl
@[simp, grind =] theorem riccati3S1_apply (α : Fin 4 → ℝ → ℝ) (ω : ℝ → ℝ) (x : ℝ) :
    riccati3S1 α ω x = iteratedDeriv 3 ω x + 4 * ω x * iteratedDeriv 2 ω x +
      α 3 x * iteratedDeriv 2 ω x + 3 * deriv ω x ^ 2 + 6 * ω x ^ 2 * deriv ω x +
      3 * α 3 x * ω x * deriv ω x := rfl

/-- Second summand `S₂(x)` containing `α₂ ω'` and lower-order terms of Riccati-3. -/
noncomputable def riccati3S2 (α : Fin 4 → ℝ → ℝ) (ω : ℝ → ℝ) (x : ℝ) : ℝ :=
  α 2 x * deriv ω x + ω x ^ 4 + α 3 x * ω x ^ 3 + α 2 x * ω x ^ 2 + α 1 x * ω x + α 0 x
theorem riccati3S2_def (α : Fin 4 → ℝ → ℝ) (ω : ℝ → ℝ) :
    riccati3S2 α ω = fun x ↦ α 2 x * deriv ω x + ω x ^ 4 + α 3 x * ω x ^ 3 +
      α 2 x * ω x ^ 2 + α 1 x * ω x + α 0 x := rfl
@[simp, grind =] theorem riccati3S2_apply (α : Fin 4 → ℝ → ℝ) (ω : ℝ → ℝ) (x : ℝ) :
    riccati3S2 α ω x = α 2 x * deriv ω x + ω x ^ 4 + α 3 x * ω x ^ 3 +
      α 2 x * ω x ^ 2 + α 1 x * ω x + α 0 x := rfl

/-- Algebraic identity `riccati3S1 α ω x + riccati3S2 α ω x = riccatiChainExpr 3 α ω x`. -/
theorem riccati3S1_add_riccati3S2 (α : Fin 4 → ℝ → ℝ) {ω : ℝ → ℝ} {x : ℝ}
    (hω : ContDiffAt ℝ 3 ω x) :
    riccati3S1 α ω x + riccati3S2 α ω x = riccatiChainExpr 3 α ω x := by
  rw [riccatiChainExpr_three α hω, riccati3S1_apply, riccati3S2_apply]; ring

/-! ### 3. General `2n`-th Order and `(2n - 1)`-th Order Riccati Chain Lagrangians -/

/-- Bridge identifying `evenOrderLinearOp n r` (for `r_i = r₀ α_{2n - i}`) with
`r₀ x * ODE.nthOrderLinearOp (2 * n) (Fin.snoc α 1) y x`. -/
theorem evenOrderLinearOp_mul_snoc_one (n : ℕ) (r₀ : ℝ → ℝ) (α : Fin (2 * n) → ℝ → ℝ)
    (y : ℝ → ℝ) (x : ℝ) :
    evenOrderLinearOp n (fun i t ↦ r₀ t * (Fin.snoc α (fun _ ↦ 1) : Fin (2 * n + 1) → ℝ → ℝ)
        ⟨2 * n - i.1, by omega⟩ t) y x =
      r₀ x * ODE.nthOrderLinearOp (2 * n) (Fin.snoc α (fun _ ↦ 1)) y x := by
  rw [evenOrderLinearOp_eq_nthOrderLinearOp, evenRevCoeff_mul_snoc_one,
    ODE.nthOrderLinearOp_apply, ODE.nthOrderLinearOp_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Explicit evaluation of `oddOrderRiccatiPotentialLagrangian n r a` along `W` (`C^{2n}` at `x`)
for unit leading coefficient (`evenRevCoeff n r = Fin.snoc α 1`, `1 ≤ n`). -/
theorem oddOrderRiccatiPotentialLagrangian_unit_eq {n : ℕ} (hn : 1 ≤ n)
    {r : Fin (2 * n + 1) → ℝ → ℝ} (α : Fin (2 * n) → ℝ → ℝ)
    (hr : evenRevCoeff n r = Fin.snoc α (fun _ ↦ 1)) (a : ℝ) {W : ℝ → ℝ} {x : ℝ}
    (hW : ContDiffAt ℝ (2 * n) W x) :
    oddOrderRiccatiPotentialLagrangian n r a x (CalculusOfVariations.jetVec (2 * n) W x) =
      a ^ 2 * Real.exp (2 * W x) *
        riccatiChainExpr (2 * n - 1) (fun j ↦ α ⟨j.1, by omega⟩) (deriv W) x := by
  rw [oddOrderRiccatiPotentialLagrangian_jetVec r a hW, evenOrderLinearOp_eq_nthOrderLinearOp, hr,
    nthOrderLinearOp_snoc_one_exp hn α a hW, ← exp_mul_self_eq (W x)]; ring

/-- Fourth-order potential-Lagrangian evaluation for `n = 2` and `r = ![1, α_3, α_2, α_1, α_0]`. -/
theorem oddOrderRiccatiPotentialLagrangian_two_unit_eq (α : Fin 4 → ℝ → ℝ) (a : ℝ)
    {W : ℝ → ℝ} {x : ℝ} (hW : ContDiffAt ℝ 4 W x) :
    let r : Fin 5 → ℝ → ℝ := ![fun _ ↦ 1, α 3, α 2, α 1, α 0]
    oddOrderRiccatiPotentialLagrangian 2 r a x (CalculusOfVariations.jetVec 4 W x) =
      a ^ 2 * Real.exp (2 * W x) * (riccati3S1 α (deriv W) x + riccati3S2 α (deriv W) x) ∧
    oddOrderRiccatiPotentialLagrangian 2 r a x (CalculusOfVariations.jetVec 4 W x) =
      a ^ 2 * Real.exp (2 * W x) * riccatiChainExpr 3 α (deriv W) x := by
  intro r
  have hr : evenRevCoeff 2 r = Fin.snoc α (fun _ ↦ 1) := by
    ext k t; rw [evenRevCoeff_apply]
    simpa [r] using (snoc_unit_rev_four α ⟨4 - k.1, by omega⟩ t).symm.trans
      (congrFun (congrArg (Fin.snoc α (fun _ ↦ 1) : Fin 5 → ℝ → ℝ)
        (Fin.ext (by dsimp; omega))) t)
  have hunit := oddOrderRiccatiPotentialLagrangian_unit_eq (n := 2) (by decide) α hr a hW
  have h3 := riccati3S1_add_riccati3S2 α (by simpa using hW.derivWithin (m := 3) (by norm_num))
  change _ = a ^ 2 * Real.exp (2 * W x) * riccatiChainExpr 3 α (deriv W) x at hunit
  exact ⟨hunit.trans (by rw [h3]), hunit⟩

/-- Repaired linear `2n`-th order Euler–Lagrange identity: under formal self-adjointness on open
`S`, `eulerLagrangeOrder (2 * n)` of `evenOrderLinearLagrangian n r` equals
`2 * r₀ x * nthOrderLinearOp (2 * n) (Fin.snoc α 1) y x`. -/
theorem eulerLagrangeOrder_evenOrderLinearLagrangian_repaired {n : ℕ}
    {r : Fin (2 * n + 1) → ℝ → ℝ} (r₀ : ℝ → ℝ) (α : Fin (2 * n) → ℝ → ℝ) {S : Set ℝ}
    (hs : IsOpen S) (hr_eq : ∀ i : Fin (2 * n + 1), ∀ t ∈ S, r i t = r₀ t *
      (Fin.snoc α (fun _ ↦ 1) : Fin (2 * n + 1) → ℝ → ℝ) ⟨2 * n - i.1, by omega⟩ t)
    (hr_reg : ∀ i : Fin (2 * n + 1), ContDiffOn ℝ (2 * n - i.1) (r i) S)
    (hodd : ∀ k : Fin n, ∀ t ∈ S, r ⟨2 * k.1 + 1, by omega⟩ t = oddCoeffClosedForm n k.1 r t)
    {y : ℝ → ℝ} {x : ℝ} (hx : x ∈ S) (hy : ContDiffAt ℝ (2 * n) y x) :
    CalculusOfVariations.eulerLagrangeOrder (2 * n) (evenOrderLinearLagrangian n r) y x =
      2 * r₀ x * ODE.nthOrderLinearOp (2 * n) (Fin.snoc α (fun _ ↦ 1)) y x := by
  have hsa : ODE.IsSelfAdjointLinearOpOn (2 * n) (evenRevCoeff n r) S :=
    (evenOrder_isSelfAdjointOn_iff_oddClosedForm hs hr_reg).mpr hodd
  rw [evenOrderLinearLagrangian_def,
    CalculusOfVariations.eulerLagrangeOrder_linearOpLagrangian_of_isSelfAdjoint hsa hx hy,
    ← evenOrderLinearOp_eq_nthOrderLinearOp,
    show evenOrderLinearOp n r y x = evenOrderLinearOp n (fun i t ↦ r₀ t *
        (Fin.snoc α (fun _ ↦ 1) : Fin (2 * n + 1) → ℝ → ℝ) ⟨2 * n - i.1, by omega⟩ t) y x from
      by simp only [evenOrderLinearOp_apply]
         exact Finset.sum_congr rfl fun i _ ↦ by rw [hr_eq i x hx],
    evenOrderLinearOp_mul_snoc_one]; ring

/-- Repaired `(2n - 1)`-th order Riccati Euler–Lagrange identity: for `1 ≤ n`, under formal
self-adjointness on open `S`, `eulerLagrangeOrder (2 * n)` of
`oddOrderRiccatiPotentialLagrangian n r a` equals
`2 * a^2 * r₀ x * exp(2 * W x) * riccatiChainExpr (2 * n - 1) α (deriv W) x`. -/
theorem eulerLagrangeOrder_oddOrderRiccati_repaired {n : ℕ} (hn : 1 ≤ n)
    {r : Fin (2 * n + 1) → ℝ → ℝ} (r₀ : ℝ → ℝ) (α : Fin (2 * n) → ℝ → ℝ) {S : Set ℝ}
    (hs : IsOpen S) (hr_eq : ∀ i : Fin (2 * n + 1), ∀ t ∈ S, r i t = r₀ t *
      (Fin.snoc α (fun _ ↦ 1) : Fin (2 * n + 1) → ℝ → ℝ) ⟨2 * n - i.1, by omega⟩ t)
    (hr_reg : ∀ i : Fin (2 * n + 1), ContDiffOn ℝ (2 * n - i.1) (r i) S)
    (hodd : ∀ k : Fin n, ∀ t ∈ S, r ⟨2 * k.1 + 1, by omega⟩ t = oddCoeffClosedForm n k.1 r t)
    (a : ℝ) {W : ℝ → ℝ} {x : ℝ} (hx : x ∈ S) (hW : ContDiffAt ℝ (2 * n) W x) :
    CalculusOfVariations.eulerLagrangeOrder (2 * n)
        (oddOrderRiccatiPotentialLagrangian n r a) W x =
      2 * a ^ 2 * r₀ x * Real.exp (2 * W x) *
        riccatiChainExpr (2 * n - 1) (fun j ↦ α ⟨j.1, by omega⟩) (deriv W) x := by
  have hy : ContDiffAt ℝ (2 * n) (fun t ↦ a * Real.exp (W t)) x :=
    ((contDiff_const.mul Real.contDiff_exp :
      ContDiff ℝ (2 * n : ℕ) (fun u ↦ a * Real.exp u)).contDiffAt).comp x hW
  rw [eulerLagrangeOrder_oddOrderRiccatiPotentialLagrangian hs hr_reg a hx hW,
    eulerLagrangeOrder_evenOrderLinearLagrangian_repaired r₀ α hs hr_eq hr_reg hodd hx hy,
    nthOrderLinearOp_snoc_one_exp hn α a hW, ← exp_mul_self_eq (W x)]; ring

/-- Variational equivalence for repaired odd-order Riccati equations (`a ≠ 0`, `r₀ x ≠ 0`). -/
theorem eulerLagrangeOrder_oddOrderRiccati_repaired_iff {n : ℕ} (hn : 1 ≤ n)
    {r : Fin (2 * n + 1) → ℝ → ℝ} (r₀ : ℝ → ℝ) (α : Fin (2 * n) → ℝ → ℝ) {S : Set ℝ}
    (hs : IsOpen S) (hr_eq : ∀ i : Fin (2 * n + 1), ∀ t ∈ S, r i t = r₀ t *
      (Fin.snoc α (fun _ ↦ 1) : Fin (2 * n + 1) → ℝ → ℝ) ⟨2 * n - i.1, by omega⟩ t)
    (hr_reg : ∀ i : Fin (2 * n + 1), ContDiffOn ℝ (2 * n - i.1) (r i) S)
    (hodd : ∀ k : Fin n, ∀ t ∈ S, r ⟨2 * k.1 + 1, by omega⟩ t = oddCoeffClosedForm n k.1 r t)
    {a : ℝ} (ha : a ≠ 0) {W : ℝ → ℝ} {x : ℝ} (hx : x ∈ S) (hr₀x : r₀ x ≠ 0)
    (hW : ContDiffAt ℝ (2 * n) W x) :
    CalculusOfVariations.eulerLagrangeOrder (2 * n)
        (oddOrderRiccatiPotentialLagrangian n r a) W x = 0 ↔
      riccatiChainExpr (2 * n - 1) (fun j ↦ α ⟨j.1, by omega⟩) (deriv W) x = 0 := by
  rw [eulerLagrangeOrder_oddOrderRiccati_repaired hn r₀ α hs hr_eq hr_reg hodd a hx hW,
    mul_eq_zero]
  have hne : 2 * a ^ 2 * r₀ x * Real.exp (2 * W x) ≠ 0 := mul_ne_zero (mul_ne_zero
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 ha)) hr₀x) (Real.exp_ne_zero _)
  simp [hne]

/-- Repaired third-order Riccati variational theorem with general multiplier `r₀ ∈ C^4`: when
`r₀ α_3 = 2 r₀'` and `r₀ α_1 = (r₀ α_2 - r₀'')'` on open `S`, `eulerLagrangeOrder 4` reproduces
Riccati-3. -/
theorem eulerLagrangeOrder_riccati3_multiplier_repaired (r₀ : ℝ → ℝ) (α : Fin 4 → ℝ → ℝ)
    {S : Set ℝ} (hs : IsOpen S) (hr₀ : ContDiffOn ℝ 4 r₀ S)
    (hα₂ : ContDiffOn ℝ 2 (α 2) S) (hα₀ : ContinuousOn (α 0) S)
    (h1 : ∀ t ∈ S, r₀ t * α 3 t = 2 * deriv r₀ t)
    (h3 : ∀ t ∈ S, r₀ t * α 1 t = deriv (fun s ↦ r₀ s * α 2 s - iteratedDeriv 2 r₀ s) t)
    (a : ℝ) {W : ℝ → ℝ} {x : ℝ} (hx : x ∈ S) (hW : ContDiffAt ℝ 4 W x) :
    let r : Fin 5 → ℝ → ℝ := fun i t ↦ r₀ t * ![fun _ ↦ 1, α 3, α 2, α 1, α 0] i t
    CalculusOfVariations.eulerLagrangeOrder 4
        (oddOrderRiccatiPotentialLagrangian 2 r a) W x =
      2 * a ^ 2 * r₀ x * Real.exp (2 * W x) * riccatiChainExpr 3 α (deriv W) x := by
  intro r
  have hC2_q : ContDiffOn ℝ (1 + 1 : ℕ) (fun s ↦ r₀ s * α 2 s - iteratedDeriv 2 r₀ s) S :=
    ((hr₀.of_le (by norm_num)).mul hα₂).sub (hs.contDiffOn_iff.mpr fun t ht ↦
      contDiffAt_iteratedDeriv_le (hr₀.contDiffAt (hs.mem_nhds ht)) (by decide : 2 ≤ 4))
  have hr_reg : ∀ i : Fin 5, ContDiffOn ℝ (4 - i.1) (r i) S := fun i ↦ by
    fin_cases i
    · simpa [r] using hr₀
    · exact (contDiffOn_const.mul ((contDiffOn_succ_iff_deriv_of_isOpen (n := 3) hs).mp
        hr₀).2.2 |>.congr (fun t ht ↦ h1 t ht)).of_le (by rw [withTop_four_sub]; norm_num)
    · exact ((hr₀.of_le (by norm_num)).mul hα₂).of_le (by rw [withTop_four_sub]; norm_num)
    · exact (((contDiffOn_succ_iff_deriv_of_isOpen (n := 1) hs).mp hC2_q).2.2.congr
        (fun t ht ↦ h3 t ht)).of_le (by rw [withTop_four_sub]; norm_num)
    · exact (contDiffOn_zero.mpr (hr₀.continuousOn.mul hα₀)).of_le
        (by rw [withTop_four_sub]; norm_num)
  have hodd : ∀ k : Fin 2, ∀ t ∈ S, r ⟨2 * k.1 + 1, by omega⟩ t = oddCoeffClosedForm 2 k.1 r t :=
    fun k t ht ↦ (evenOrder_isSelfAdjointOn_iff_oddClosedForm hs hr_reg).mp
      ((evenOrder_selfAdjoint_two_iff hs hr_reg).mpr fun s hs' ↦
        ⟨by simpa [r] using h1 s hs', by
          simpa [r] using (h3 s hs').trans
            (deriv_sub_iteratedDeriv_two_eq hs hr₀ ((hr₀.of_le (by norm_num)).mul hα₂) hs')⟩)
      k t ht
  exact eulerLagrangeOrder_oddOrderRiccati_repaired (n := 2) (by decide) r₀ α hs
    (fun i t _ ↦ by dsimp only [r]; rw [snoc_unit_rev_four]) hr_reg hodd a hx hW

/-- Repaired third-order Riccati variational theorem with unit leading coefficient: `α_3 = 0`
and `α_1 = α_2'` on open `S`. -/
theorem eulerLagrangeOrder_riccati3_unit_repaired (α : Fin 4 → ℝ → ℝ) {S : Set ℝ}
    (hs : IsOpen S) (hα₂ : ContDiffOn ℝ 2 (α 2) S) (hα₀ : ContinuousOn (α 0) S)
    (hα₃ : ∀ t ∈ S, α 3 t = 0) (hα₁ : ∀ t ∈ S, α 1 t = deriv (α 2) t)
    (a : ℝ) {W : ℝ → ℝ} {x : ℝ} (hx : x ∈ S) (hW : ContDiffAt ℝ 4 W x) :
    let r : Fin 5 → ℝ → ℝ := ![fun _ ↦ 1, α 3, α 2, α 1, α 0]
    CalculusOfVariations.eulerLagrangeOrder 4
        (oddOrderRiccatiPotentialLagrangian 2 r a) W x =
      2 * a ^ 2 * Real.exp (2 * W x) * riccatiChainExpr 3 α (deriv W) x := by
  intro r
  have hmul := eulerLagrangeOrder_riccati3_multiplier_repaired (fun _ ↦ 1) α hs contDiffOn_const
    hα₂ hα₀ (fun t ht ↦ by simp [hα₃ t ht, deriv_const'])
    (fun t ht ↦ by simp [iteratedDeriv_const, hα₁ t ht]) a hx hW
  dsimp only at hmul
  rw [show (fun i t ↦ (1 : ℝ) * ![fun _ ↦ 1, α 3, α 2, α 1, α 0] i t) = r from
    funext₂ fun _ _ ↦ one_mul _] at hmul; simpa using hmul

/-! ### 4. Counterexamples Without Self-Adjointness and Non-Detection of `α₀` -/

/-- General `n ≥ 2` counterexample on `y^{(2n)} + y^{(2n-1)} - y = 0`: without self-adjointness,
`eulerLagrangeOrder (2 * n)` vanishes on `y = exp` (`W = id`) for both the linear and potential
Lagrangians while the ODE and Riccati RHS are nonzero. -/
theorem erratum_appendix_oddRiccati_counterexample {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    let α : Fin (2 * n) → ℝ → ℝ := fun j _ ↦
      if j.1 = 0 then -1 else if j.1 = 2 * n - 1 then 1 else 0
    let r : Fin (2 * n + 1) → ℝ → ℝ := fun i t ↦
      (Fin.snoc α (fun _ ↦ 1) : Fin (2 * n + 1) → ℝ → ℝ) ⟨2 * n - i.1, by omega⟩ t
    CalculusOfVariations.eulerLagrangeOrder (2 * n)
      (evenOrderLinearLagrangian n r) Real.exp x = 0 ∧
    evenOrderLinearOp n r Real.exp x = Real.exp x ∧ evenOrderLinearOp n r Real.exp x ≠ 0 ∧
    CalculusOfVariations.eulerLagrangeOrder (2 * n)
      (oddOrderRiccatiPotentialLagrangian n r 1) id x = 0 ∧
    riccatiChainExpr (2 * n - 1) (fun j ↦ α ⟨j.1, by omega⟩) (deriv id) x = 1 ∧
    riccatiChainExpr (2 * n - 1) (fun j ↦ α ⟨j.1, by omega⟩) (deriv id) x ≠ 0 := by
  intro α r
  have hsum_α (f : Fin (2 * n) → ℝ) :
      (∑ j : Fin (2 * n), α j x * f j) = -f ⟨0, by omega⟩ + f ⟨2 * n - 1, by omega⟩ := by
    let j0 : Fin (2 * n) := ⟨0, by omega⟩; let j1 : Fin (2 * n) := ⟨2 * n - 1, by omega⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0), ← Finset.add_sum_erase _ _
      (Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp [j0, j1]; omega), Finset.mem_univ j1⟩),
      Finset.sum_eq_zero fun j hj ↦ by
        simp [α, show j.1 ≠ 0 from fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
            (Fin.ext h),
          show j.1 ≠ 2 * n - 1 from fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)]]
    have hv1 : (j1 : ℕ) ≠ 0 := by dsimp [j1]; omega
    simp [α, j0, j1, hv1]
  have hr_rev : evenRevCoeff n r = Fin.snoc α (fun _ ↦ 1) := by
    ext k t; rw [evenRevCoeff_apply]; dsimp only [r]
    rw [show (⟨2 * n - (2 * n - k.1), by omega⟩ : Fin (2 * n + 1)) = k from
      Fin.ext (by dsimp; omega)]
  have hlin : evenOrderLinearOp n r Real.exp x = Real.exp x := by
    rw [evenOrderLinearOp_eq_nthOrderLinearOp, hr_rev, ODE.nthOrderLinearOp_apply,
      Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.val_castSucc, Fin.snoc_last, Fin.val_last, one_mul,
      iteratedDeriv_exp_eq]
    rw [hsum_α (fun _ ↦ Real.exp x)]; ring
  have hadj : ODE.nthOrderFormalAdjoint (2 * n) (evenRevCoeff n r) Real.exp x = -Real.exp x := by
    rw [hr_rev, ODE.nthOrderFormalAdjoint_apply, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.val_castSucc, Fin.snoc_last, Fin.val_last]
    simp_rw [fun k : Fin (2 * n) ↦ show (-1 : ℝ) ^ (k : ℕ) *
        iteratedDeriv (k : ℕ) (fun s ↦ α k s * Real.exp s) x =
        α k x * ((-1 : ℝ) ^ (k : ℕ) * Real.exp x) by
      rw [show (fun s ↦ α k s * Real.exp s) = fun s ↦ α k x * Real.exp s from rfl,
        iteratedDeriv_const_mul_field, iteratedDeriv_exp_eq]; ring,
      hsum_α (fun k ↦ (-1 : ℝ) ^ (k : ℕ) * Real.exp x),
      show (fun s ↦ (1 : ℝ) * Real.exp s) = Real.exp from funext fun _ ↦ one_mul _]
    rw [pow_zero, one_mul, Odd.neg_one_pow ⟨n - 1, by omega⟩,
      show (-1 : ℝ) ^ (2 * n) = 1 from by rw [pow_mul]; norm_num, iteratedDeriv_exp_eq]; ring
  have hEL_lin : CalculusOfVariations.eulerLagrangeOrder (2 * n)
      (evenOrderLinearLagrangian n r) Real.exp x = 0 := by
    rw [evenOrderLinearLagrangian_def, CalculusOfVariations.eulerLagrangeOrder_linearOpLagrangian,
      ← evenOrderLinearOp_eq_nthOrderLinearOp, hlin, hadj]; ring
  have hr_reg : ∀ i : Fin (2 * n + 1), ContDiffOn ℝ (2 * n - i.1) (r i) Set.univ := fun i ↦ by
    rw [show r i = fun _ ↦ r i 0 from funext fun _ ↦ by
      dsimp only [r]
      by_cases hk : 2 * n - i.1 = 2 * n
      · rw [show (⟨2 * n - i.1, by omega⟩ : Fin (2 * n + 1)) = Fin.last (2 * n) from Fin.ext hk,
          Fin.snoc_last]
      · rw [show (⟨2 * n - i.1, by omega⟩ : Fin (2 * n + 1)) =
            (⟨2 * n - i.1, by omega⟩ : Fin (2 * n)).castSucc from rfl, Fin.snoc_castSucc]]
    exact contDiffOn_const
  have hEL_pot : CalculusOfVariations.eulerLagrangeOrder (2 * n)
      (oddOrderRiccatiPotentialLagrangian n r 1) id x = 0 := by
    rw [eulerLagrangeOrder_oddOrderRiccatiPotentialLagrangian isOpen_univ hr_reg 1
      (Set.mem_univ x) contDiff_id.contDiffAt, show (fun t : ℝ ↦ (1 : ℝ) * Real.exp (id t)) =
      Real.exp from funext fun _ ↦ by simp, hEL_lin, mul_zero]
  have hric : riccatiChainExpr (2 * n - 1) (fun j ↦ α ⟨j.1, by omega⟩) (deriv id) x = 1 := by
    rw [show deriv (id : ℝ → ℝ) = fun _ ↦ 1 from funext fun _ ↦ by simp, riccatiChainExpr_const,
      show ∑ j : Fin (2 * n - 1 + 1), α ⟨j.1, by omega⟩ x * (1 : ℝ) ^ (j : ℕ) =
        ∑ j : Fin (2 * n), α j x * (1 : ℝ) from Finset.sum_bij (fun j _ ↦ ⟨j.1, by omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ ↦ by simp),
      hsum_α (fun _ ↦ 1)]; norm_num
  exact ⟨hEL_lin, hlin, by rw [hlin]; exact Real.exp_ne_zero x, hEL_pot, hric,
    by rw [hric]; exact one_ne_zero⟩

/-- Fourth-order counterexample on `y'''' + y''' - y = 0`: without self-adjointness,
`eulerLagrangeOrder 4` vanishes on `y = exp` (`W = id`) while the ODE and Riccati RHS are `≠ 0`. -/
theorem erratum_sec4_riccati3_counterexample (x : ℝ) :
    let α : Fin 4 → ℝ → ℝ := ![fun _ ↦ -1, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1]
    let r : Fin 5 → ℝ → ℝ := ![fun _ ↦ 1, α 3, α 2, α 1, α 0]
    CalculusOfVariations.eulerLagrangeOrder 4 (evenOrderLinearLagrangian 2 r) Real.exp x = 0 ∧
    evenOrderLinearOp 2 r Real.exp x = Real.exp x ∧
    evenOrderLinearOp 2 r Real.exp x ≠ 0 ∧ 2 * evenOrderLinearOp 2 r Real.exp x ≠ 0 ∧
    CalculusOfVariations.eulerLagrangeOrder 4
      (oddOrderRiccatiPotentialLagrangian 2 r 1) id x = 0 ∧
    riccatiChainExpr 3 α (deriv id) x = 1 ∧ riccatiChainExpr 3 α (deriv id) x ≠ 0 := by
  intro α r
  have happ := erratum_appendix_oddRiccati_counterexample (n := 2) (by decide) x
  dsimp only at happ
  rw [show (fun j : Fin 4 ↦ fun _ : ℝ ↦
      if j.1 = 0 then (-1 : ℝ) else if j.1 = 3 then 1 else 0) = α from by
      ext j _; fin_cases j <;> simp [α],
    show (fun i : Fin 5 ↦ fun t : ℝ ↦ (Fin.snoc α (fun _ ↦ 1) : Fin 5 → ℝ → ℝ)
      ⟨4 - i.1, by omega⟩ t) = r from funext₂ fun i t ↦ snoc_unit_rev_four α i t] at happ
  exact ⟨happ.1, happ.2.1, happ.2.2.1, mul_ne_zero (by norm_num) happ.2.2.1,
    happ.2.2.2.1, happ.2.2.2.2.1, happ.2.2.2.2.2⟩

/-- Third-order local Lagrangian freezing the multiplier `μ₀(x)` directly in `(ω, ω', ω'', ω''')`
coordinates rather than using the Cole–Hopf potential `W`. -/
noncomputable def frozenRiccati3Lagrangian (μ₀ : ℝ → ℝ) (α : Fin 4 → ℝ → ℝ)
    (x : ℝ) (v : Fin 4 → ℝ) : ℝ :=
  μ₀ x * (v 3 + 4 * v 0 * v 2 + α 3 x * v 2 + 3 * v 1 ^ 2 + 6 * v 0 ^ 2 * v 1 +
    3 * α 3 x * v 0 * v 1 + α 2 x * v 1 + v 0 ^ 4 + α 3 x * v 0 ^ 3 + α 2 x * v 0 ^ 2 +
    α 1 x * v 0 + α 0 x)
theorem frozenRiccati3Lagrangian_def (μ₀ : ℝ → ℝ) (α : Fin 4 → ℝ → ℝ) :
    frozenRiccati3Lagrangian μ₀ α = fun x v ↦ μ₀ x * (v 3 + 4 * v 0 * v 2 + α 3 x * v 2 +
      3 * v 1 ^ 2 + 6 * v 0 ^ 2 * v 1 + 3 * α 3 x * v 0 * v 1 + α 2 x * v 1 + v 0 ^ 4 +
      α 3 x * v 0 ^ 3 + α 2 x * v 0 ^ 2 + α 1 x * v 0 + α 0 x) := rfl
@[simp, grind =] theorem frozenRiccati3Lagrangian_apply (μ₀ : ℝ → ℝ) (α : Fin 4 → ℝ → ℝ)
    (x : ℝ) (v : Fin 4 → ℝ) :
    frozenRiccati3Lagrangian μ₀ α x v = μ₀ x * (v 3 + 4 * v 0 * v 2 + α 3 x * v 2 +
      3 * v 1 ^ 2 + 6 * v 0 ^ 2 * v 1 + 3 * α 3 x * v 0 * v 1 + α 2 x * v 1 + v 0 ^ 4 +
      α 3 x * v 0 ^ 3 + α 2 x * v 0 ^ 2 + α 1 x * v 0 + α 0 x) := rfl

/-- Evaluation of `frozenRiccati3Lagrangian μ₀ α` along `jetVec 3 ω x`. -/
theorem frozenRiccati3Lagrangian_jetVec (μ₀ : ℝ → ℝ) (α : Fin 4 → ℝ → ℝ) {ω : ℝ → ℝ} {x : ℝ}
    (hω : ContDiffAt ℝ 3 ω x) :
    frozenRiccati3Lagrangian μ₀ α x (CalculusOfVariations.jetVec 3 ω x) =
      μ₀ x * riccatiChainExpr 3 α ω x := by
  rw [frozenRiccati3Lagrangian_apply, riccatiChainExpr_three α hω]
  simp only [CalculusOfVariations.jetVec_apply, Fin.val_zero, iteratedDeriv_zero, Fin.val_one,
    iteratedDeriv_one, Fin.val_two, show (3 : Fin 4).1 = 3 from rfl]
  congr 1; ring

/-- Non-detection of `α₀`: `eulerLagrangeOrder 3 (frozenRiccati3Lagrangian μ₀ α)` ignores
`α 0`. -/
theorem no_oddOrder_frozen_lagrangian_alpha0 :
    (∀ (μ₀ : ℝ → ℝ) (α : Fin 4 → ℝ → ℝ) (ω : ℝ → ℝ) (x : ℝ),
      CalculusOfVariations.eulerLagrangeOrder 3 (frozenRiccati3Lagrangian μ₀ α) ω x =
        CalculusOfVariations.eulerLagrangeOrder 3
          (frozenRiccati3Lagrangian μ₀ (Function.update α 0 0)) ω x) ∧
    (let α : Fin 4 → ℝ → ℝ := ![fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0]
    ∀ x : ℝ, CalculusOfVariations.eulerLagrangeOrder 3
        (frozenRiccati3Lagrangian (fun _ ↦ 1) α) 0 x = 0 ∧
      riccatiChainExpr 3 α 0 x = 1 ∧ riccatiChainExpr 3 α 0 x ≠ 0) := by
  have hinv (μ₀ : ℝ → ℝ) (α : Fin 4 → ℝ → ℝ) (ω : ℝ → ℝ) (x : ℝ) :
      CalculusOfVariations.eulerLagrangeOrder 3 (frozenRiccati3Lagrangian μ₀ α) ω x =
        CalculusOfVariations.eulerLagrangeOrder 3
          (frozenRiccati3Lagrangian μ₀ (Function.update α 0 0)) ω x := by
    rw [CalculusOfVariations.eulerLagrangeOrder_apply,
      CalculusOfVariations.eulerLagrangeOrder_apply]
    refine Finset.sum_congr rfl fun i _ ↦
      congrArg (fun f ↦ (-1 : ℝ) ^ i.1 * iteratedDeriv i.1 f x) (funext fun t ↦ ?_)
    rw [CalculusOfVariations.jetPartial_apply, CalculusOfVariations.jetPartial_apply,
      show (fun s ↦ frozenRiccati3Lagrangian μ₀ α t
          (Function.update (CalculusOfVariations.jetVec 3 ω t) i s)) =
        fun s ↦ frozenRiccati3Lagrangian μ₀ (Function.update α 0 0) t
          (Function.update (CalculusOfVariations.jetVec 3 ω t) i s) + μ₀ t * α 0 t from
      funext fun s ↦ by simp only [frozenRiccati3Lagrangian_apply,
        Function.update_of_ne (by decide : (3 : Fin 4) ≠ 0),
        Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0),
        Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0),
        Function.update_self, Pi.zero_apply]; ring, deriv_add_const]
  refine ⟨hinv, ?_⟩; intro α x
  have hEL0 : CalculusOfVariations.eulerLagrangeOrder 3
      (frozenRiccati3Lagrangian (fun _ ↦ 1) (Function.update α 0 0)) 0 x = 0 := by
    rw [CalculusOfVariations.eulerLagrangeOrder_apply]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [show (fun t ↦ CalculusOfVariations.jetPartial 3
          (frozenRiccati3Lagrangian (fun _ ↦ 1) (Function.update α 0 0)) i t
          (CalculusOfVariations.jetVec 3 0 t)) = fun _ ↦ if i = 3 then (1 : ℝ) else 0 from
      funext fun t ↦ by
        rw [CalculusOfVariations.jetPartial_apply, CalculusOfVariations.jetVec_zero_fun]
        have hd (j : Fin 4) (g : ℝ → ℝ) (hg : ∀ s, frozenRiccati3Lagrangian (fun _ ↦ 1)
            (Function.update α 0 0) t (Function.update (0 : Fin 4 → ℝ) j s) = g s)
            (h0 : deriv g 0 = if j = 3 then 1 else 0) : deriv (fun s ↦ frozenRiccati3Lagrangian
            (fun _ ↦ 1) (Function.update α 0 0) t (Function.update (0 : Fin 4 → ℝ) j s))
            ((0 : Fin 4 → ℝ) j) = if j = 3 then 1 else 0 := by
          rw [funext hg, Pi.zero_apply]; exact h0
        fin_cases i <;> [exact hd 0 (· ^ 4) (fun s ↦ by simp [α]) (by simp);
          exact hd 1 (fun s ↦ 3 * s ^ 2) (fun s ↦ by simp [α]) (by simp);
          exact hd 2 (fun _ ↦ 0) (fun s ↦ by simp [α]) (by simp);
          exact hd 3 id (fun s ↦ by simp [α]) (by simp)]]
    fin_cases i <;> simp [iteratedDeriv_const]
  have hric : riccatiChainExpr 3 α 0 x = 1 := by
    change riccatiChainExpr 3 α (fun _ ↦ 0) x = 1
    rw [riccatiChainExpr_const, Fin.sum_univ_four]; simp [α]
  exact ⟨(hinv (fun _ ↦ 1) α 0 x).trans hEL0, hric, by rw [hric]; exact one_ne_zero⟩

/-! ### 5. Non-Vacuity Witnesses for Repaired Theorems -/

/-- Non-vacuity witnesses for the unit-leading-coefficient third-order Riccati theorem:
positive witness (`α = ![1, 1, id, 0]`, `W(x) = x^2`) and trigonometric zero witness
(`W(x) = log(cos x)`). -/
theorem witness_riccati3_repaired_selfAdjoint :
    (let α₁ : Fin 4 → ℝ → ℝ := ![fun _ ↦ 1, fun _ ↦ 1, id, fun _ ↦ 0]
    let r₁ : Fin 5 → ℝ → ℝ := ![fun _ ↦ 1, α₁ 3, α₁ 2, α₁ 1, α₁ 0]
    let W₁ : ℝ → ℝ := fun x ↦ x ^ 2
    ∀ x : ℝ, CalculusOfVariations.eulerLagrangeOrder 4
        (oddOrderRiccatiPotentialLagrangian 2 r₁ 1) W₁ x =
      2 * Real.exp (2 * W₁ x) * riccatiChainExpr 3 α₁ (deriv W₁) x ∧
      CalculusOfVariations.eulerLagrangeOrder 4
        (oddOrderRiccatiPotentialLagrangian 2 r₁ 1) W₁ x ≠ 0) ∧
    (let α₂ : Fin 4 → ℝ → ℝ := ![fun _ ↦ 4, fun _ ↦ 0, fun _ ↦ 5, fun _ ↦ 0]
    let r₂ : Fin 5 → ℝ → ℝ := ![fun _ ↦ 1, α₂ 3, α₂ 2, α₂ 1, α₂ 0]
    let U : Set ℝ := Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)
    let W₂ : ℝ → ℝ := fun x ↦ Real.log (Real.cos x)
    ∀ a : ℝ, ∀ x ∈ U, CalculusOfVariations.eulerLagrangeOrder 4
        (oddOrderRiccatiPotentialLagrangian 2 r₂ a) W₂ x = 0 ∧
      riccatiChainExpr 3 α₂ (deriv W₂) x = 0) := by
  refine ⟨?_, ?_⟩
  · intro α₁ r₁ W₁ x
    have hrep : CalculusOfVariations.eulerLagrangeOrder 4
          (oddOrderRiccatiPotentialLagrangian 2 r₁ 1) W₁ x =
        2 * (1 : ℝ) ^ 2 * Real.exp (2 * W₁ x) * riccatiChainExpr 3 α₁ (deriv W₁) x :=
      eulerLagrangeOrder_riccati3_unit_repaired α₁ isOpen_univ contDiffOn_id continuousOn_const
        (fun _ _ ↦ rfl) (fun t _ ↦ by simp [α₁]) 1 (Set.mem_univ x) (contDiff_id.pow 2).contDiffAt
    rw [one_pow, mul_one] at hrep
    have hdW₁ : deriv W₁ = fun t ↦ 2 * t :=
      funext fun t ↦ by simp [W₁, (hasDerivAt_pow 2 t).deriv]
    have h1d : deriv (fun t : ℝ ↦ 2 * t) = fun _ ↦ 2 := funext fun _ ↦ by simp
    have hpos : 0 < riccatiChainExpr 3 α₁ (deriv W₁) x := by
      rw [riccatiChainExpr_three α₁
          (by rw [hdW₁]; exact (contDiff_const.mul contDiff_id).contDiffAt),
        show iteratedDeriv 2 (deriv W₁) x = 0 by
          rw [hdW₁, iteratedDeriv_succ, iteratedDeriv_one, h1d, deriv_const'],
        show iteratedDeriv 3 (deriv W₁) x = 0 by
          rw [hdW₁, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, h1d,
            deriv_const' 2, deriv_const'], hdW₁, h1d]
      simp only [α₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, id_eq]
      nlinarith [sq_nonneg (4 * x ^ 2 + x / 2), sq_nonneg (2 * x + 1)]
    exact ⟨hrep, by rw [hrep]; exact mul_ne_zero (mul_ne_zero (by norm_num)
      (Real.exp_ne_zero _)) hpos.ne'⟩
  · intro α₂ r₂ U W₂ a x hx
    have hcos_pos : ∀ t ∈ U, 0 < Real.cos t := fun t ht ↦ Real.cos_pos_of_mem_Ioo ht
    have hrep := eulerLagrangeOrder_riccati3_unit_repaired α₂ isOpen_Ioo contDiffOn_const
      continuousOn_const (fun _ _ ↦ rfl) (fun t _ ↦ by simp [α₂]) a hx
      ((Real.contDiff_cos : ContDiff ℝ 4 Real.cos).contDiffAt.log (hcos_pos x hx).ne')
    have hric : riccatiChainExpr 3 α₂ (deriv W₂) x = 0 := by
      rw [riccatiChainExpr_congr_nhds α₂ (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx)
        (fun t ht ↦ by
          dsimp only; rw [((Real.hasDerivAt_cos t).log (hcos_pos t ht).ne').deriv,
            Real.tan_eq_sin_div_cos, neg_div] : Set.EqOn (deriv W₂) (fun t ↦ -Real.tan t) U))]
      exact witness_neg_tan_order_one_and_three.2.2.1.2 x hx
    dsimp only at hrep; rw [hric, mul_zero] at hrep; exact ⟨hrep, hric⟩

/-- Non-vacuity witness for the general multiplier theorem (`r₀ = exp`, `α_3 = 2 ≠ 0`). -/
theorem witness_riccati3_multiplier_repaired (x : ℝ) :
    let α : Fin 4 → ℝ → ℝ := ![fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 2]
    let r : Fin 5 → ℝ → ℝ := fun i t ↦ Real.exp t * ![fun _ ↦ 1, α 3, α 2, α 1, α 0] i t
    CalculusOfVariations.eulerLagrangeOrder 4
        (oddOrderRiccatiPotentialLagrangian 2 r 1) (fun t ↦ -t) x = 0 ∧
    CalculusOfVariations.eulerLagrangeOrder 4
        (oddOrderRiccatiPotentialLagrangian 2 r 1) id x = 8 * Real.exp (3 * x) ∧
    CalculusOfVariations.eulerLagrangeOrder 4
        (oddOrderRiccatiPotentialLagrangian 2 r 1) id x ≠ 0 := by
  intro α r
  have hm {W : ℝ → ℝ} (hW : ContDiffAt ℝ 4 W x) :=
    eulerLagrangeOrder_riccati3_multiplier_repaired Real.exp α isOpen_univ
      Real.contDiff_exp.contDiffOn contDiffOn_const continuousOn_const
      (fun t _ ↦ by simp [α]; ring)
      (fun t _ ↦ by simp [α, funext (iteratedDeriv_exp_eq 2)]) 1 (Set.mem_univ x) hW
  have hm_neg := hm (W := fun t : ℝ ↦ -t) ((contDiff_id.neg : ContDiff ℝ 4 _).contDiffAt)
  have hm_pos := hm contDiff_id.contDiffAt; dsimp only at hm_neg hm_pos
  rw [show riccatiChainExpr 3 α (deriv (fun t : ℝ ↦ -t)) x = 0 by
      rw [show deriv (fun t : ℝ ↦ -t) = fun _ ↦ -1 from funext fun _ ↦ by simp,
        riccatiChainExpr_const, Fin.sum_univ_four]; simp [α]; norm_num, mul_zero] at hm_neg
  rw [show riccatiChainExpr 3 α (deriv id) x = 4 by
      rw [show deriv (id : ℝ → ℝ) = fun _ ↦ 1 from funext fun _ ↦ by simp,
        riccatiChainExpr_const, Fin.sum_univ_four]; simp [α]; norm_num,
    show 2 * (1 : ℝ) ^ 2 * Real.exp x * Real.exp (2 * id x) * 4 = 8 * Real.exp (3 * x) by
      rw [show 3 * x = x + 2 * x by ring, Real.exp_add, id_eq]; ring] at hm_pos
  exact ⟨hm_neg, hm_pos, by rw [hm_pos]; exact mul_ne_zero (by norm_num) (Real.exp_ne_zero _)⟩

end Papers.arxiv_2406_17529

end
