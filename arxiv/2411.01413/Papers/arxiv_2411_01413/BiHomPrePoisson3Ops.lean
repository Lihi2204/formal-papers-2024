module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Othmen Ncib and Sergei Silvestrov, "Kupershmidt operators on 3-BiHom-Poisson color algebras and
3-BiHom-pre-Poisson color algebras structures", arXiv:2411.01413 (v1),
https://arxiv.org/abs/2411.01413v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2411_01413.BiHomPoisson3Operators
public import Papers.arxiv_2411_01413.BiHomPreLie3Ops
public import Papers.arxiv_2411_01413.BiHomPrePoisson3Defs

import Mathlib.Tactic.Abel

/-!
# Kupershmidt and Rota–Baxter Induced Noncommutative 3-BiHom-Pre-Poisson Color Algebras

Formalization of the Kupershmidt-induced noncommutative `3`-BiHom-pre-Poisson color algebra
`NoncommBiHomPrePoisson3ColorAlg.ofKupershmidt` (`main.tex` lines 1207–1249), its sub-adjacent
identification and morphism property, and the repaired weight-zero Rota–Baxter corollary
`NoncommBiHomPrePoisson3ColorAlg.ofRotaBaxter` (`main.tex` lines 1250–1252) from Section 4 of
Othmen Ncib and Sergei Silvestrov (`arXiv:2411.01413v1`). See
`Papers.arxiv_2411_01413.BiHomPrePoisson3Witnesses` for non-degenerate `(ℤ × ℤ)`-graded
witnesses over `skewExpIntProd 2` and any characteristic-zero field `K`.

## Main declarations

- `Papers.arxiv_2411_01413.NoncommBiHomPrePoisson3ColorAlg.ofKupershmidt`
  (`_brace`, `_prec`, `_succ`, `_alpha`, `_beta`, `_subAdjacent_bracket`, `_hom`).
- `Papers.arxiv_2411_01413.NoncommBiHomPrePoisson3ColorAlg.ofRotaBaxter`
  (`_brace`, `_prec`, `_succ`, `_alpha`, `_beta`, `_eq_ofKupershmidt_regular`,
  `_subAdjacent_mul`, `_subAdjacent_bracket`, `_subAdjacent_eq`, `_hom`).

## Source correspondence

- `main.tex` (`arXiv:2411.01413v1`, Section 4, lines 1207–1252):
  - Kupershmidt Theorem (lines 1207–1249):
    `NoncommBiHomPrePoisson3ColorAlg.ofKupershmidt`.
  - Rota–Baxter Corollary (lines 1250–1252):
    `NoncommBiHomPrePoisson3ColorAlg.ofRotaBaxter`.

## Formalization notes

- In Theorem (lines 1207–1249), bijectivity of `α_V` and `β_V` is implicitly required by the
  Kupershmidt `3`-BiHom-Lie condition and `ofPreLie3`/`subAdjacent`, and the statement builds on
  the repaired compatibility identity `\eqref{cond-3-BiH-pre-Poiss-color1}` (note that intermediate
  proof line 1225 derives `ε(a + b, c)` before line 1228 swaps to `ε(c, a + b)`; lines 1228–1229
  also omit `_V` in `\alpha^2\beta_V^{-1}` and line 1235 omits a minus sign before
  `\epsilon(x+y,z)`).
- In Corollary (lines 1250–1252), the source states `(g, {·,·,·}_R, ≺_R, ≻_R, ε, α, β)` referencing
  the swapped dendriform operations `x ≺_R y = μ(R x, y)` and `x ≻_R y = μ(x, R y)` of Corollary
  `\label{ind-RB-BiH-dend-color}` (`main.tex` lines 1111–1114) and omits regularity of `P`
  (multiplicativity and bijectivity of `α, β`). With `x ≺_R y = μ(x, R y)` and
  `x ≻_R y = μ(R x, y)` and regularity of `P`, the Rota–Baxter corollary follows directly from the
  regular representation `P.regularRep` and `ofKupershmidt`.
-/

@[expose] public section

open scoped DirectSum
open ColorAlgebra

namespace Papers.arxiv_2411_01413

private lemma eps_swap_inv_ppo {R Γ : Type*} [CommRing R] [AddCommGroup Γ]
    (ε : CommutationFactor Γ R) (x y : Γ) : ε x y = (ε y x)⁻¹ :=
  (ε.inv_eq_swap y x).symm

private lemma units_inv_cancel_left_ppo {R : Type*} [CommRing R] (u : Rˣ) (x : R) :
    (u : R) * ((u⁻¹ : Rˣ) * x) = x := by
  rw [← mul_assoc, Units.mul_inv, one_mul]

/-! ### 1. Kupershmidt-induced 3-BiHom-pre-Poisson color algebra (lines 1207–1249) -/

section KupershmidtAndRotaBaxter

variable {R Γ g V : Type*} [CommRing R] [AddCommGroup Γ] [DecidableEq Γ]
  [AddCommGroup g] [Module R g] [AddCommGroup V] [Module R V]
  {𝒢 : Γ → Submodule R g} {𝒱 : Γ → Submodule R V}
  [DirectSum.Decomposition 𝒱] {ε : CommutationFactor Γ R}

/-- Theorem (`main.tex` lines 1207–1249): a Kupershmidt operator `T : V →ₗ[R] g` on a
noncommutative `3`-BiHom-Poisson color algebra `P` with respect to a representation `M` (with
bijective `α_V, β_V`) induces a noncommutative `3`-BiHom-pre-Poisson color algebra
`(V, {·,·,·}_V, ≺_V, ≻_V, ε, α_V, β_V)`. -/
noncomputable def NoncommBiHomPrePoisson3ColorAlg.ofKupershmidt
    (P : NoncommBiHomPoisson3ColorAlg 𝒢 ε) (M : NoncommBiHomPoisson3Rep P 𝒱)
    (hαV : Function.Bijective M.toLie3Rep.alphaV) (hβV : Function.Bijective M.toLie3Rep.betaV)
    (T : V →ₗ[R] g) (hT : IsNoncommBiHomPoisson3Kupershmidt P M hαV hβV T) :
    NoncommBiHomPrePoisson3ColorAlg 𝒱 ε :=
  { toPreLie3 := BiHomPreLie3ColorAlg.ofKupershmidt P.toBiHomLie3 M.toLie3Rep hαV hβV T
      hT.toLie3Kupershmidt
    toDendriform := BiHomDendriformColorAlg.ofKupershmidt P.toBiHomAssoc M.toBimodule T
      hT.toAssocKupershmidt
    alpha_eq := M.alphaV_eq.symm
    beta_eq := M.betaV_eq.symm
    compat_prec := fun a b c d x y z t hx hy hz ht ↦ by
      have hαT : ∀ s, P.alpha (T s) = T (M.toLie3Rep.alphaV s) :=
        fun s ↦ LinearMap.congr_fun hT.toLie3Kupershmidt.comm_alpha s
      have hβT : ∀ s, P.beta (T s) = T (M.toLie3Rep.betaV s) :=
        fun s ↦ LinearMap.congr_fun hT.toLie3Kupershmidt.comm_beta s
      have hαV_eq : ∀ s, M.toBimodule.alphaV s = M.toLie3Rep.alphaV s :=
        fun s ↦ (LinearMap.congr_fun M.alphaV_eq s).symm
      have hβV_eq : ∀ s, M.toBimodule.betaV s = M.toLie3Rep.betaV s :=
        fun s ↦ (LinearMap.congr_fun M.betaV_eq s).symm
      have hαV_even : ∀ ⦃q : Γ⦄ ⦃v : V⦄, v ∈ 𝒱 q → M.toLie3Rep.alphaV v ∈ 𝒱 q :=
        M.toLie3Rep.alphaV_even
      have hβV_even : ∀ ⦃q : Γ⦄ ⦃v : V⦄, v ∈ 𝒱 q → M.toLie3Rep.betaV v ∈ 𝒱 q :=
        M.toLie3Rep.betaV_even
      have hcomm_L : ∀ s, M.toLie3Rep.alphaV (M.toLie3Rep.betaV s) =
          M.toLie3Rep.betaV (M.toLie3Rep.alphaV s) :=
        fun s ↦ LinearMap.congr_fun M.toLie3Rep.comm s
      have hTx := hT.toLie3Kupershmidt.even hx
      have hTy := hT.toLie3Kupershmidt.even hy
      have hTt := hT.toLie3Kupershmidt.even ht
      have hTαt := hT.toLie3Kupershmidt.even (hαV_even ht)
      have hprec_zt_mem :
          kupershmidtPrec M.toBimodule T z (M.toLie3Rep.alphaV t) ∈ 𝒱 (c + d) := by
        rw [kupershmidtPrec_of_mem M.toBimodule T hz (hαV_even ht), Units.smul_def]
        exact Submodule.smul_mem _ _
          (by rw [add_comm c d]; exact M.toBimodule.r_even hTαt hz)
      have hbr_xyz_mem :
          kupershmidtPreLieBrace M.toLie3Rep T (M.toLie3Rep.betaV (M.toLie3Rep.betaV x))
            (M.toLie3Rep.betaV (M.toLie3Rep.betaV y)) z ∈ 𝒱 (a + b + c) := by
        rw [kupershmidtPreLieBrace_apply]
        exact M.toLie3Rep.rho_even (hT.toLie3Kupershmidt.even (hβV_even (hβV_even hx)))
          (hT.toLie3Kupershmidt.even (hβV_even (hβV_even hy))) hz
      have hbr_xyt_mem :
          kupershmidtPreLieBrace M.toLie3Rep T (M.toLie3Rep.alphaV (M.toLie3Rep.betaV x))
            (M.toLie3Rep.alphaV (M.toLie3Rep.betaV y)) (M.toLie3Rep.alphaV t) ∈ 𝒱 (a + b + d) := by
        rw [kupershmidtPreLieBrace_apply]
        exact M.toLie3Rep.rho_even (hT.toLie3Kupershmidt.even (hαV_even (hβV_even hx)))
          (hT.toLie3Kupershmidt.even (hαV_even (hβV_even hy))) (hαV_even ht)
      have hbr_xty_mem :
          kupershmidtPreLieBrace M.toLie3Rep T (M.toLie3Rep.alphaV (M.toLie3Rep.betaV x))
            (M.toLie3Rep.betaV t) (M.toLie3Rep.alphaV (M.toLie3Rep.alphaV y)) ∈ 𝒱 (a + d + b) := by
        rw [kupershmidtPreLieBrace_apply]
        exact M.toLie3Rep.rho_even (hT.toLie3Kupershmidt.even (hαV_even (hβV_even hx)))
          (hT.toLie3Kupershmidt.even (hβV_even ht)) (hαV_even (hαV_even hy))
      have hbr_ytx_mem :
          kupershmidtPreLieBrace M.toLie3Rep T (M.toLie3Rep.alphaV (M.toLie3Rep.betaV y))
            (M.toLie3Rep.betaV t) (M.toLie3Rep.alphaV (M.toLie3Rep.alphaV x)) ∈ 𝒱 (b + d + a) := by
        rw [kupershmidtPreLieBrace_apply]
        exact M.toLie3Rep.rho_even (hT.toLie3Kupershmidt.even (hαV_even (hβV_even hy)))
          (hT.toLie3Kupershmidt.even (hβV_even ht)) (hαV_even (hαV_even hx))
      have hrhs_mem :
          kupershmidtPreLieBrace M.toLie3Rep T (M.toLie3Rep.alphaV (M.toLie3Rep.betaV x))
              (M.toLie3Rep.alphaV (M.toLie3Rep.betaV y)) (M.toLie3Rep.alphaV t) -
            ε b d • kupershmidtPreLieBrace M.toLie3Rep T (M.toLie3Rep.alphaV (M.toLie3Rep.betaV x))
              (M.toLie3Rep.betaV t) (M.toLie3Rep.alphaV (M.toLie3Rep.alphaV y)) +
            ε a (b + d) •
              kupershmidtPreLieBrace M.toLie3Rep T (M.toLie3Rep.alphaV (M.toLie3Rep.betaV y))
                (M.toLie3Rep.betaV t) (M.toLie3Rep.alphaV (M.toLie3Rep.alphaV x)) ∈
            𝒱 (a + b + d) := by
        refine Submodule.add_mem _ (Submodule.sub_mem _ hbr_xyt_mem ?_) ?_
        · rw [Units.smul_def]
          exact Submodule.smul_mem _ _ (by rw [add_right_comm a b d]; exact hbr_xty_mem)
        · rw [Units.smul_def]
          exact Submodule.smul_mem _ _ (by rw [add_assoc, add_comm a (b + d)]; exact hbr_ytx_mem)
      dsimp only [BiHomPreLie3ColorAlg.ofKupershmidt_brace,
        BiHomPreLie3ColorAlg.ofKupershmidt_alpha, BiHomPreLie3ColorAlg.ofKupershmidt_beta]
      change kupershmidtPreLieBrace M.toLie3Rep T
            (M.toLie3Rep.alphaV (M.toLie3Rep.betaV (M.toLie3Rep.betaV x)))
            (M.toLie3Rep.alphaV (M.toLie3Rep.betaV (M.toLie3Rep.betaV y)))
            (kupershmidtPrec M.toBimodule T z (M.toLie3Rep.alphaV t)) -
          kupershmidtPrec M.toBimodule T
            (kupershmidtPreLieBrace M.toLie3Rep T (M.toLie3Rep.betaV (M.toLie3Rep.betaV x))
              (M.toLie3Rep.betaV (M.toLie3Rep.betaV y)) z)
            (M.toLie3Rep.alphaV (M.toLie3Rep.betaV t)) =
        ε (a + b) c • kupershmidtPrec M.toBimodule T (M.toLie3Rep.betaV z)
          (kupershmidtPreLieBrace M.toLie3Rep T (M.toLie3Rep.alphaV (M.toLie3Rep.betaV x))
              (M.toLie3Rep.alphaV (M.toLie3Rep.betaV y)) (M.toLie3Rep.alphaV t) -
            ε b d • kupershmidtPreLieBrace M.toLie3Rep T (M.toLie3Rep.alphaV (M.toLie3Rep.betaV x))
              (M.toLie3Rep.betaV t) (M.toLie3Rep.alphaV (M.toLie3Rep.alphaV y)) +
            ε a (b + d) •
              kupershmidtPreLieBrace M.toLie3Rep T (M.toLie3Rep.alphaV (M.toLie3Rep.betaV y))
                (M.toLie3Rep.betaV t) (M.toLie3Rep.alphaV (M.toLie3Rep.alphaV x)))
      rw [kupershmidtPrec_of_mem M.toBimodule T hz (hαV_even ht),
        kupershmidtPrec_of_mem M.toBimodule T hbr_xyz_mem (hαV_even (hβV_even ht)),
        kupershmidtPrec_of_mem M.toBimodule T (hβV_even hz) hrhs_mem]
      simp only [kupershmidtPreLieBrace_apply, LinearMap.map_smul_of_tower]
      have hrhs_T :
          T (M.toLie3Rep.rho (T (M.toLie3Rep.alphaV (M.toLie3Rep.betaV x)))
                (T (M.toLie3Rep.alphaV (M.toLie3Rep.betaV y))) (M.toLie3Rep.alphaV t) -
              ε b d • M.toLie3Rep.rho (T (M.toLie3Rep.alphaV (M.toLie3Rep.betaV x)))
                (T (M.toLie3Rep.betaV t)) (M.toLie3Rep.alphaV (M.toLie3Rep.alphaV y)) +
              ε a (b + d) • M.toLie3Rep.rho (T (M.toLie3Rep.alphaV (M.toLie3Rep.betaV y)))
                (T (M.toLie3Rep.betaV t)) (M.toLie3Rep.alphaV (M.toLie3Rep.alphaV x))) =
            P.bracket (P.alpha (P.beta (T x))) (P.alpha (P.beta (T y))) (P.alpha (T t)) := by
        have hk := hT.toLie3Kupershmidt.kupershmidt
          (hαV_even (hβV_even hx)) (hαV_even (hβV_even hy)) (hαV_even ht)
        have hcomm_αβ :
            (LinearEquiv.ofBijective M.toLie3Rep.alphaV hαV).symm
              (M.toLie3Rep.betaV (M.toLie3Rep.alphaV t)) = M.toLie3Rep.betaV t := by
          rw [← hcomm_L t]
          exact (LinearEquiv.ofBijective M.toLie3Rep.alphaV hαV).symm_apply_apply _
        have hcomm_L2 :
            (LinearEquiv.ofBijective M.toLie3Rep.betaV hβV).symm
              (M.toLie3Rep.alphaV (M.toLie3Rep.betaV y)) = M.toLie3Rep.alphaV y := by
          rw [hcomm_L y]
          exact (LinearEquiv.ofBijective M.toLie3Rep.betaV hβV).symm_apply_apply _
        have hcomm_L3 :
            (LinearEquiv.ofBijective M.toLie3Rep.betaV hβV).symm
              (M.toLie3Rep.alphaV (M.toLie3Rep.betaV x)) = M.toLie3Rep.alphaV x := by
          rw [hcomm_L x]
          exact (LinearEquiv.ofBijective M.toLie3Rep.betaV hβV).symm_apply_apply _
        rw [hcomm_αβ, hcomm_L2, hcomm_L3] at hk
        simpa only [NoncommBiHomPoisson3ColorAlg.toBiHomLie3_bracket, ← hαT, ← hβT] using hk.symm
      have hstep :
          M.toLie3Rep.rho (P.alpha (P.beta (P.beta (T x)))) (P.alpha (P.beta (P.beta (T y))))
              (M.toBimodule.r (P.alpha (T t)) z) =
            ε (a + b) d • M.toBimodule.r (P.beta (P.alpha (T t)))
                (M.toLie3Rep.rho (P.beta (P.beta (T x))) (P.beta (P.beta (T y))) z) +
              M.toBimodule.r
                (P.bracket (P.alpha (P.beta (T x))) (P.alpha (P.beta (T y))) (P.alpha (T t)))
                (M.toLie3Rep.betaV z) := by
        have h := LinearMap.congr_fun (M.rho_r (P.beta_even hTx) (P.beta_even hTy) hTαt) z
        simpa only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, hβV_eq,
          ← hαT] using h
      rw [hrhs_T]
      simp only [← hαT, ← hβT]
      rw [hstep, P.alpha_beta_comm (T t)]
      simp only [smul_add, smul_smul, ε.map_add_left, ε.map_add_right,
        eps_swap_inv_ppo ε c a, eps_swap_inv_ppo ε c b, Units.smul_def, Units.val_mul]
      simp only [mul_assoc, mul_left_comm, mul_comm, units_inv_cancel_left_ppo]
      abel
    compat_succ := fun a b c d x y z t hx hy hz ht ↦ by
      have hαT : ∀ s, P.alpha (T s) = T (M.toLie3Rep.alphaV s) :=
        fun s ↦ LinearMap.congr_fun hT.toLie3Kupershmidt.comm_alpha s
      have hβT : ∀ s, P.beta (T s) = T (M.toLie3Rep.betaV s) :=
        fun s ↦ LinearMap.congr_fun hT.toLie3Kupershmidt.comm_beta s
      have hβV_eq : ∀ s, M.toBimodule.betaV s = M.toLie3Rep.betaV s :=
        fun s ↦ (LinearMap.congr_fun M.betaV_eq s).symm
      have hαV_even : ∀ ⦃q : Γ⦄ ⦃v : V⦄, v ∈ 𝒱 q → M.toLie3Rep.alphaV v ∈ 𝒱 q :=
        M.toLie3Rep.alphaV_even
      have hβV_even : ∀ ⦃q : Γ⦄ ⦃v : V⦄, v ∈ 𝒱 q → M.toLie3Rep.betaV v ∈ 𝒱 q :=
        M.toLie3Rep.betaV_even
      have hcomm_L : ∀ s, M.toLie3Rep.alphaV (M.toLie3Rep.betaV s) =
          M.toLie3Rep.betaV (M.toLie3Rep.alphaV s) :=
        fun s ↦ LinearMap.congr_fun M.toLie3Rep.comm s
      have hTx := hT.toLie3Kupershmidt.even hx
      have hTy := hT.toLie3Kupershmidt.even hy
      have hTz := hT.toLie3Kupershmidt.even hz
      dsimp only [BiHomPreLie3ColorAlg.ofKupershmidt_brace,
        BiHomPreLie3ColorAlg.ofKupershmidt_alpha, BiHomPreLie3ColorAlg.ofKupershmidt_beta]
      change kupershmidtPreLieBrace M.toLie3Rep T
            (M.toLie3Rep.alphaV (M.toLie3Rep.betaV x))
            (M.toLie3Rep.alphaV (M.toLie3Rep.alphaV (M.toLie3Rep.betaV y)))
            (kupershmidtSucc M.toBimodule T (M.toLie3Rep.alphaV z) t) -
          ε (a + b) c • kupershmidtSucc M.toBimodule T (M.toLie3Rep.alphaV (M.toLie3Rep.betaV z))
            (kupershmidtPreLieBrace M.toLie3Rep T (M.toLie3Rep.alphaV x)
              (M.toLie3Rep.alphaV (M.toLie3Rep.alphaV y)) t) =
        kupershmidtSucc M.toBimodule T
          (kupershmidtPreLieBrace M.toLie3Rep T (M.toLie3Rep.betaV x)
              (M.toLie3Rep.alphaV (M.toLie3Rep.betaV y)) (M.toLie3Rep.alphaV z) -
            ε b c • kupershmidtPreLieBrace M.toLie3Rep T (M.toLie3Rep.betaV x)
              (M.toLie3Rep.betaV z) (M.toLie3Rep.alphaV (M.toLie3Rep.alphaV y)) +
            ε a (b + c) • kupershmidtPreLieBrace M.toLie3Rep T
              (M.toLie3Rep.alphaV (M.toLie3Rep.betaV y)) (M.toLie3Rep.betaV z)
              (M.toLie3Rep.alphaV x))
          (M.toLie3Rep.betaV t)
      simp only [kupershmidtPreLieBrace_apply, kupershmidtSucc_apply]
      have hlhs := LinearMap.congr_fun
        (M.rho_l hTx (P.alpha_even hTy) (P.alpha_even hTz)) t
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, hβV_eq] at hlhs
      have hk := hT.toLie3Kupershmidt.kupershmidt
        (hβV_even hx) (hαV_even (hβV_even hy)) (hαV_even hz)
      have hk_a :
          (LinearEquiv.ofBijective M.toLie3Rep.alphaV hαV).symm
            (M.toLie3Rep.betaV (M.toLie3Rep.alphaV z)) = M.toLie3Rep.betaV z := by
        rw [← hcomm_L z]
        exact (LinearEquiv.ofBijective M.toLie3Rep.alphaV hαV).symm_apply_apply _
      have hk_b :
          (LinearEquiv.ofBijective M.toLie3Rep.betaV hβV).symm
            (M.toLie3Rep.alphaV (M.toLie3Rep.betaV y)) = M.toLie3Rep.alphaV y := by
        rw [hcomm_L y]
        exact (LinearEquiv.ofBijective M.toLie3Rep.betaV hβV).symm_apply_apply _
      have hk_c :
          (LinearEquiv.ofBijective M.toLie3Rep.betaV hβV).symm (M.toLie3Rep.betaV x) = x :=
        (LinearEquiv.ofBijective M.toLie3Rep.betaV hβV).symm_apply_apply _
      rw [hk_a, hk_b, hk_c] at hk
      simp only [NoncommBiHomPoisson3ColorAlg.toBiHomLie3_bracket, ← hαT, ← hβT,
        P.alpha_beta_comm (T y)] at hk
      simp only [← hαT, ← hβT, P.alpha_beta_comm (T y), P.alpha_beta_comm (T z)]
      rw [hlhs, add_sub_cancel_right, hk]
    compat_mid := fun a b c d x y z t hx hy hz ht ↦ by
      have hαT : ∀ s, P.alpha (T s) = T (M.toLie3Rep.alphaV s) :=
        fun s ↦ LinearMap.congr_fun hT.toLie3Kupershmidt.comm_alpha s
      have hβT : ∀ s, P.beta (T s) = T (M.toLie3Rep.betaV s) :=
        fun s ↦ LinearMap.congr_fun hT.toLie3Kupershmidt.comm_beta s
      have hαV_eq : ∀ s, M.toBimodule.alphaV s = M.toLie3Rep.alphaV s :=
        fun s ↦ (LinearMap.congr_fun M.alphaV_eq s).symm
      have hβV_eq : ∀ s, M.toBimodule.betaV s = M.toLie3Rep.betaV s :=
        fun s ↦ (LinearMap.congr_fun M.betaV_eq s).symm
      have hαV_even : ∀ ⦃q : Γ⦄ ⦃v : V⦄, v ∈ 𝒱 q → M.toLie3Rep.alphaV v ∈ 𝒱 q :=
        M.toLie3Rep.alphaV_even
      have hβV_even : ∀ ⦃q : Γ⦄ ⦃v : V⦄, v ∈ 𝒱 q → M.toLie3Rep.betaV v ∈ 𝒱 q :=
        M.toLie3Rep.betaV_even
      have hTx := hT.toLie3Kupershmidt.even hx
      have hTy := hT.toLie3Kupershmidt.even hy
      have hTz := hT.toLie3Kupershmidt.even hz
      have hbr_mem :
          M.toLie3Rep.rho (P.beta (T x)) (P.beta (T y))
            (M.toLie3Rep.alphaV (M.toLie3Rep.betaV t)) ∈ 𝒱 (a + b + d) :=
        M.toLie3Rep.rho_even (P.beta_even hTx) (P.beta_even hTy) (hαV_even (hβV_even ht))
      dsimp only [BiHomPreLie3ColorAlg.ofKupershmidt_brace,
        BiHomPreLie3ColorAlg.ofKupershmidt_alpha, BiHomPreLie3ColorAlg.ofKupershmidt_beta]
      change kupershmidtPreLieBrace M.toLie3Rep T (M.toLie3Rep.alphaV (M.toLie3Rep.betaV x))
            (M.toLie3Rep.betaV (kupershmidtPrec M.toBimodule T y z))
            (M.toLie3Rep.alphaV (M.toLie3Rep.alphaV (M.toLie3Rep.betaV t))) +
          kupershmidtPreLieBrace M.toLie3Rep T (M.toLie3Rep.alphaV (M.toLie3Rep.betaV x))
            (M.toLie3Rep.betaV (kupershmidtSucc M.toBimodule T y z))
            (M.toLie3Rep.alphaV (M.toLie3Rep.alphaV (M.toLie3Rep.betaV t))) =
        ε a b • kupershmidtSucc M.toBimodule T (M.toLie3Rep.alphaV (M.toLie3Rep.betaV y))
            (kupershmidtPreLieBrace M.toLie3Rep T (M.toLie3Rep.alphaV x) (M.toLie3Rep.betaV z)
              (M.toLie3Rep.alphaV (M.toLie3Rep.alphaV t))) +
          ε c d • kupershmidtPrec M.toBimodule T
            (kupershmidtPreLieBrace M.toLie3Rep T (M.toLie3Rep.betaV x) (M.toLie3Rep.betaV y)
              (M.toLie3Rep.alphaV (M.toLie3Rep.betaV t)))
            (M.toLie3Rep.alphaV (M.toLie3Rep.betaV z))
      have hprec_β : M.toLie3Rep.betaV (kupershmidtPrec M.toBimodule T y z) =
          kupershmidtPrec M.toBimodule T (M.toLie3Rep.betaV y) (M.toLie3Rep.betaV z) := by
        simp only [← hβV_eq]
        rw [kupershmidtPrec_of_mem M.toBimodule T hy hz,
          kupershmidtPrec_of_mem M.toBimodule T (M.toBimodule.betaV_even hy)
            (M.toBimodule.betaV_even hz),
          LinearMap.map_smul_of_tower, M.toBimodule.betaV_r (hT.toAssocKupershmidt.even hz) hy,
          hT.toAssocKupershmidt.map_betaV z]
      have hsucc_β : M.toLie3Rep.betaV (kupershmidtSucc M.toBimodule T y z) =
          kupershmidtSucc M.toBimodule T (M.toLie3Rep.betaV y) (M.toLie3Rep.betaV z) := by
        simp only [← hβV_eq, kupershmidtSucc_apply,
          M.toBimodule.betaV_l (hT.toAssocKupershmidt.even hy) hz,
          hT.toAssocKupershmidt.map_betaV y]
      have hT_mul_β :
          T (kupershmidtPrec M.toBimodule T (M.toLie3Rep.betaV y) (M.toLie3Rep.betaV z) +
              kupershmidtSucc M.toBimodule T (M.toLie3Rep.betaV y) (M.toLie3Rep.betaV z)) =
            P.mul (P.beta (T y)) (P.beta (T z)) := by
        rw [kupershmidtPrec_of_mem M.toBimodule T (hβV_even hy) (hβV_even hz),
          kupershmidtSucc_apply, add_comm,
          ← hT.toAssocKupershmidt.mul_map (hβV_even hy) (hβV_even hz),
          NoncommBiHomPoisson3ColorAlg.toBiHomAssoc_mul, ← hβT y, ← hβT z]
      simp only [kupershmidtPreLieBrace_apply]
      have hlhs_add :
          M.toLie3Rep.rho (T (M.toLie3Rep.alphaV (M.toLie3Rep.betaV x)))
              (T (kupershmidtPrec M.toBimodule T (M.toLie3Rep.betaV y) (M.toLie3Rep.betaV z)))
              (M.toLie3Rep.alphaV (M.toLie3Rep.alphaV (M.toLie3Rep.betaV t))) +
            M.toLie3Rep.rho (T (M.toLie3Rep.alphaV (M.toLie3Rep.betaV x)))
              (T (kupershmidtSucc M.toBimodule T (M.toLie3Rep.betaV y) (M.toLie3Rep.betaV z)))
              (M.toLie3Rep.alphaV (M.toLie3Rep.alphaV (M.toLie3Rep.betaV t))) =
            M.toLie3Rep.rho (T (M.toLie3Rep.alphaV (M.toLie3Rep.betaV x)))
              (P.mul (P.beta (T y)) (P.beta (T z)))
              (M.toLie3Rep.alphaV (M.toLie3Rep.alphaV (M.toLie3Rep.betaV t))) := by
        rw [← hT_mul_β, map_add, map_add, LinearMap.add_apply]
      rw [hprec_β, hsucc_β, hlhs_add]
      have hrho := LinearMap.congr_fun (M.rho_mul hTx hTy hTz) t
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
        hαV_eq, hβV_eq] at hrho
      simp only [← hαT, ← hβT]
      rw [hrho, kupershmidtSucc_apply,
        kupershmidtPrec_of_mem M.toBimodule T hbr_mem (hαV_even (hβV_even hz))]
      simp only [← hαT, ← hβT, smul_smul, ε.map_add_left,
        eps_swap_inv_ppo ε c d, Units.smul_def, Units.val_mul]
      simp only [mul_assoc, mul_comm, Units.mul_inv, one_mul]
      abel }

@[simp]
theorem NoncommBiHomPrePoisson3ColorAlg.ofKupershmidt_brace
    (P : NoncommBiHomPoisson3ColorAlg 𝒢 ε) (M : NoncommBiHomPoisson3Rep P 𝒱)
    (hαV : Function.Bijective M.toLie3Rep.alphaV) (hβV : Function.Bijective M.toLie3Rep.betaV)
    (T : V →ₗ[R] g) (hT : IsNoncommBiHomPoisson3Kupershmidt P M hαV hβV T) :
    (NoncommBiHomPrePoisson3ColorAlg.ofKupershmidt P M hαV hβV T hT).toPreLie3.brace =
      kupershmidtPreLieBrace M.toLie3Rep T := rfl

@[simp]
theorem NoncommBiHomPrePoisson3ColorAlg.ofKupershmidt_prec
    (P : NoncommBiHomPoisson3ColorAlg 𝒢 ε) (M : NoncommBiHomPoisson3Rep P 𝒱)
    (hαV : Function.Bijective M.toLie3Rep.alphaV) (hβV : Function.Bijective M.toLie3Rep.betaV)
    (T : V →ₗ[R] g) (hT : IsNoncommBiHomPoisson3Kupershmidt P M hαV hβV T) :
    (NoncommBiHomPrePoisson3ColorAlg.ofKupershmidt P M hαV hβV T hT).toDendriform.prec =
      kupershmidtPrec M.toBimodule T := rfl

@[simp]
theorem NoncommBiHomPrePoisson3ColorAlg.ofKupershmidt_succ
    (P : NoncommBiHomPoisson3ColorAlg 𝒢 ε) (M : NoncommBiHomPoisson3Rep P 𝒱)
    (hαV : Function.Bijective M.toLie3Rep.alphaV) (hβV : Function.Bijective M.toLie3Rep.betaV)
    (T : V →ₗ[R] g) (hT : IsNoncommBiHomPoisson3Kupershmidt P M hαV hβV T) :
    (NoncommBiHomPrePoisson3ColorAlg.ofKupershmidt P M hαV hβV T hT).toDendriform.succ =
      kupershmidtSucc M.toBimodule T := rfl

@[simp]
theorem NoncommBiHomPrePoisson3ColorAlg.ofKupershmidt_alpha
    (P : NoncommBiHomPoisson3ColorAlg 𝒢 ε) (M : NoncommBiHomPoisson3Rep P 𝒱)
    (hαV : Function.Bijective M.toLie3Rep.alphaV) (hβV : Function.Bijective M.toLie3Rep.betaV)
    (T : V →ₗ[R] g) (hT : IsNoncommBiHomPoisson3Kupershmidt P M hαV hβV T) :
    (NoncommBiHomPrePoisson3ColorAlg.ofKupershmidt P M hαV hβV T hT).toPreLie3.alpha =
      M.toLie3Rep.alphaV := rfl

@[simp]
theorem NoncommBiHomPrePoisson3ColorAlg.ofKupershmidt_beta
    (P : NoncommBiHomPoisson3ColorAlg 𝒢 ε) (M : NoncommBiHomPoisson3Rep P 𝒱)
    (hαV : Function.Bijective M.toLie3Rep.alphaV) (hβV : Function.Bijective M.toLie3Rep.betaV)
    (T : V →ₗ[R] g) (hT : IsNoncommBiHomPoisson3Kupershmidt P M hαV hβV T) :
    (NoncommBiHomPrePoisson3ColorAlg.ofKupershmidt P M hαV hβV T hT).toPreLie3.beta =
      M.toLie3Rep.betaV := rfl

/-- The sub-adjacent noncommutative `3`-BiHom-Poisson color algebra of `ofKupershmidt` has the
Kupershmidt-induced bracket on homogeneous elements. -/
theorem NoncommBiHomPrePoisson3ColorAlg.ofKupershmidt_subAdjacent_bracket
    (P : NoncommBiHomPoisson3ColorAlg 𝒢 ε) (M : NoncommBiHomPoisson3Rep P 𝒱)
    (hαV : Function.Bijective M.toLie3Rep.alphaV) (hβV : Function.Bijective M.toLie3Rep.betaV)
    (T : V →ₗ[R] g) (hT : IsNoncommBiHomPoisson3Kupershmidt P M hαV hβV T)
    {a b c : Γ} {u v w : V} (hu : u ∈ 𝒱 a) (hv : v ∈ 𝒱 b) (hw : w ∈ 𝒱 c) :
    (NoncommBiHomPrePoisson3ColorAlg.ofKupershmidt P M hαV hβV T hT).subAdjacent.bracket u v w =
      kupershmidtBracket M.toLie3Rep hαV hβV T u v w :=
  BiHomPreLie3ColorAlg.ofKupershmidt_subAdjacent_eq P.toBiHomLie3 M.toLie3Rep hαV hβV T
    hT.toLie3Kupershmidt hu hv hw

/-- `T` is a morphism of noncommutative `3`-BiHom-Poisson color algebras from
`(NoncommBiHomPrePoisson3ColorAlg.ofKupershmidt P M hαV hβV T hT).subAdjacent` to `P`. -/
theorem NoncommBiHomPrePoisson3ColorAlg.ofKupershmidt_hom
    (P : NoncommBiHomPoisson3ColorAlg 𝒢 ε) (M : NoncommBiHomPoisson3Rep P 𝒱)
    (hαV : Function.Bijective M.toLie3Rep.alphaV) (hβV : Function.Bijective M.toLie3Rep.betaV)
    (T : V →ₗ[R] g) (hT : IsNoncommBiHomPoisson3Kupershmidt P M hαV hβV T) :
    IsNoncommBiHomPoisson3ColorHom
      (NoncommBiHomPrePoisson3ColorAlg.ofKupershmidt P M hαV hβV T hT).subAdjacent P T := by
  have hD := BiHomDendriformColorAlg.ofKupershmidt_hom P.toBiHomAssoc M.toBimodule T
    hT.toAssocKupershmidt
  have hL := BiHomPreLie3ColorAlg.ofKupershmidt_hom P.toBiHomLie3 M.toLie3Rep hαV hβV T
    hT.toLie3Kupershmidt
  exact
    { toAssocHom := ⟨hD.even, hD.2.1, hD.2.2.1, fun a b x y hx hy ↦ hD.map_mul hx hy⟩
      toLie3Hom := ⟨hL.even, hD.2.1.symm, hD.2.2.1.symm,
        fun a b c u v w hu hv hw ↦ hL.map_bracket hu hv hw⟩ }

/-! ### 2. Rota–Baxter-induced 3-BiHom-pre-Poisson color algebra (`main.tex` lines 1250–1252) -/

section RotaBaxter

variable [DirectSum.Decomposition 𝒢]

/-- Repaired Corollary (`main.tex` lines 1250–1252): a weight-zero Rota–Baxter operator `Rop` on
a regular noncommutative `3`-BiHom-Poisson color algebra `P` induces a noncommutative
`3`-BiHom-pre-Poisson color algebra `(g, {·,·,·}_R, ≺_R, ≻_R, ε, α, β)` with
`{x, y, z}_R = [R x, R y, z]`, `x ≺_R y = μ(x, R y)`, and `x ≻_R y = μ(R x, y)`. -/
noncomputable def NoncommBiHomPrePoisson3ColorAlg.ofRotaBaxter
    (P : NoncommBiHomPoisson3ColorAlg 𝒢 ε) (hreg : P.IsRegular)
    (Rop : g →ₗ[R] g) (hR : IsNoncommBiHomPoisson3RotaBaxter P Rop) :
    NoncommBiHomPrePoisson3ColorAlg 𝒢 ε :=
  have hK := (isNoncommBiHomPoisson3RotaBaxter_iff_kupershmidt_regular P hreg Rop).mp hR
  let hK_alg := NoncommBiHomPrePoisson3ColorAlg.ofKupershmidt P (P.regularRep hreg)
    hreg.2.1 hreg.2.2 Rop hK
  have heqD : BiHomDendriformColorAlg.ofRotaBaxter P.toBiHomAssoc hreg.1.1 Rop
      hR.toAssocRotaBaxter = hK_alg.toDendriform :=
    BiHomDendriformColorAlg.ofRotaBaxter_eq_ofKupershmidt_regular P.toBiHomAssoc hreg.1.1 Rop
      hR.toAssocRotaBaxter
  { toPreLie3 := BiHomPreLie3ColorAlg.ofRotaBaxter P.toBiHomLie3
      ⟨hreg.1.2, hreg.2.1, hreg.2.2⟩ Rop hR.toLie3RotaBaxter
    toDendriform := BiHomDendriformColorAlg.ofRotaBaxter P.toBiHomAssoc hreg.1.1 Rop
      hR.toAssocRotaBaxter
    alpha_eq := rfl
    beta_eq := rfl
    compat_prec := fun _ _ _ _ _ _ _ _ hx hy hz ht ↦ by
      rw [heqD]; exact hK_alg.compat_prec hx hy hz ht
    compat_succ := fun _ _ _ _ _ _ _ _ hx hy hz ht ↦ by
      rw [heqD]; exact hK_alg.compat_succ hx hy hz ht
    compat_mid := fun _ _ _ _ _ _ _ _ hx hy hz ht ↦ by
      rw [heqD]; exact hK_alg.compat_mid hx hy hz ht }

@[simp]
theorem NoncommBiHomPrePoisson3ColorAlg.ofRotaBaxter_brace
    (P : NoncommBiHomPoisson3ColorAlg 𝒢 ε) (hreg : P.IsRegular)
    (Rop : g →ₗ[R] g) (hR : IsNoncommBiHomPoisson3RotaBaxter P Rop) :
    (NoncommBiHomPrePoisson3ColorAlg.ofRotaBaxter P hreg Rop hR).toPreLie3.brace =
      rotaBaxterPreLieBrace P.toBiHomLie3 Rop := rfl

@[simp]
theorem NoncommBiHomPrePoisson3ColorAlg.ofRotaBaxter_prec
    (P : NoncommBiHomPoisson3ColorAlg 𝒢 ε) (hreg : P.IsRegular)
    (Rop : g →ₗ[R] g) (hR : IsNoncommBiHomPoisson3RotaBaxter P Rop) :
    (NoncommBiHomPrePoisson3ColorAlg.ofRotaBaxter P hreg Rop hR).toDendriform.prec =
      rbPrec P.toBiHomAssoc Rop := rfl

@[simp]
theorem NoncommBiHomPrePoisson3ColorAlg.ofRotaBaxter_succ
    (P : NoncommBiHomPoisson3ColorAlg 𝒢 ε) (hreg : P.IsRegular)
    (Rop : g →ₗ[R] g) (hR : IsNoncommBiHomPoisson3RotaBaxter P Rop) :
    (NoncommBiHomPrePoisson3ColorAlg.ofRotaBaxter P hreg Rop hR).toDendriform.succ =
      rbSucc P.toBiHomAssoc Rop := rfl

@[simp]
theorem NoncommBiHomPrePoisson3ColorAlg.ofRotaBaxter_alpha
    (P : NoncommBiHomPoisson3ColorAlg 𝒢 ε) (hreg : P.IsRegular)
    (Rop : g →ₗ[R] g) (hR : IsNoncommBiHomPoisson3RotaBaxter P Rop) :
    (NoncommBiHomPrePoisson3ColorAlg.ofRotaBaxter P hreg Rop hR).toPreLie3.alpha = P.alpha := rfl

@[simp]
theorem NoncommBiHomPrePoisson3ColorAlg.ofRotaBaxter_beta
    (P : NoncommBiHomPoisson3ColorAlg 𝒢 ε) (hreg : P.IsRegular)
    (Rop : g →ₗ[R] g) (hR : IsNoncommBiHomPoisson3RotaBaxter P Rop) :
    (NoncommBiHomPrePoisson3ColorAlg.ofRotaBaxter P hreg Rop hR).toPreLie3.beta = P.beta := rfl

/-- `ofRotaBaxter` agrees with `ofKupershmidt` specialized to `P.regularRep hreg`. -/
theorem NoncommBiHomPrePoisson3ColorAlg.ofRotaBaxter_eq_ofKupershmidt_regular
    (P : NoncommBiHomPoisson3ColorAlg 𝒢 ε) (hreg : P.IsRegular)
    (Rop : g →ₗ[R] g) (hR : IsNoncommBiHomPoisson3RotaBaxter P Rop) :
    NoncommBiHomPrePoisson3ColorAlg.ofRotaBaxter P hreg Rop hR =
      NoncommBiHomPrePoisson3ColorAlg.ofKupershmidt P (P.regularRep hreg) hreg.2.1 hreg.2.2 Rop
        ((isNoncommBiHomPoisson3RotaBaxter_iff_kupershmidt_regular P hreg Rop).mp hR) := by
  apply NoncommBiHomPrePoisson3ColorAlg.ext
  · exact BiHomPreLie3ColorAlg.ofRotaBaxter_eq_ofKupershmidt_ad P.toBiHomLie3
      ⟨hreg.1.2, hreg.2.1, hreg.2.2⟩ Rop hR.toLie3RotaBaxter
  · exact BiHomDendriformColorAlg.ofRotaBaxter_eq_ofKupershmidt_regular P.toBiHomAssoc hreg.1.1 Rop
      hR.toAssocRotaBaxter

/-- The sub-adjacent multiplication of `ofRotaBaxter` coincides with `rbMul P.toBiHomAssoc Rop`. -/
theorem NoncommBiHomPrePoisson3ColorAlg.ofRotaBaxter_subAdjacent_mul
    (P : NoncommBiHomPoisson3ColorAlg 𝒢 ε) (hreg : P.IsRegular)
    (Rop : g →ₗ[R] g) (hR : IsNoncommBiHomPoisson3RotaBaxter P Rop) :
    (NoncommBiHomPrePoisson3ColorAlg.ofRotaBaxter P hreg Rop hR).subAdjacent.mul =
      rbMul P.toBiHomAssoc Rop := by
  change rbPrec P.toBiHomAssoc Rop + rbSucc P.toBiHomAssoc Rop = rbMul P.toBiHomAssoc Rop
  ext x y
  simp [rbPrec_apply, rbSucc_apply, rbMul_apply, add_comm]

/-- On homogeneous elements, the sub-adjacent ternary bracket of `ofRotaBaxter` coincides with
`rotaBaxterBracket P.toBiHomLie3 Rop`. -/
theorem NoncommBiHomPrePoisson3ColorAlg.ofRotaBaxter_subAdjacent_bracket
    (P : NoncommBiHomPoisson3ColorAlg 𝒢 ε) (hreg : P.IsRegular)
    (Rop : g →ₗ[R] g) (hR : IsNoncommBiHomPoisson3RotaBaxter P Rop)
    {a b c : Γ} {x y z : g} (hx : x ∈ 𝒢 a) (hy : y ∈ 𝒢 b) (hz : z ∈ 𝒢 c) :
    (NoncommBiHomPrePoisson3ColorAlg.ofRotaBaxter P hreg Rop hR).subAdjacent.bracket x y z =
      rotaBaxterBracket P.toBiHomLie3 Rop x y z :=
  BiHomPreLie3ColorAlg.ofRotaBaxter_subAdjacent_eq P.toBiHomLie3
    ⟨hreg.1.2, hreg.2.1, hreg.2.2⟩ Rop hR.toLie3RotaBaxter hx hy hz

/-- The sub-adjacent noncommutative `3`-BiHom-Poisson color algebra of `ofRotaBaxter` coincides
with `NoncommBiHomPoisson3ColorAlg.ofRotaBaxter`. -/
theorem NoncommBiHomPrePoisson3ColorAlg.ofRotaBaxter_subAdjacent_eq
    (P : NoncommBiHomPoisson3ColorAlg 𝒢 ε) (hreg : P.IsRegular)
    (Rop : g →ₗ[R] g) (hR : IsNoncommBiHomPoisson3RotaBaxter P Rop) :
    (NoncommBiHomPrePoisson3ColorAlg.ofRotaBaxter P hreg Rop hR).subAdjacent =
      NoncommBiHomPoisson3ColorAlg.ofRotaBaxter P Rop hR := by
  apply NoncommBiHomPoisson3ColorAlg.ext
  · exact NoncommBiHomPrePoisson3ColorAlg.ofRotaBaxter_subAdjacent_mul P hreg Rop hR
  · rw [homogeneous_trilinearMap_ext 𝒢 𝒢 𝒢]
    intro a b c x y z hx hy hz
    exact NoncommBiHomPrePoisson3ColorAlg.ofRotaBaxter_subAdjacent_bracket P hreg Rop hR hx hy hz
  · rfl
  · rfl

/-- `Rop` is a morphism of noncommutative `3`-BiHom-Poisson color algebras from
`(NoncommBiHomPrePoisson3ColorAlg.ofRotaBaxter P hreg Rop hR).subAdjacent` to `P`. -/
theorem NoncommBiHomPrePoisson3ColorAlg.ofRotaBaxter_hom
    (P : NoncommBiHomPoisson3ColorAlg 𝒢 ε) (hreg : P.IsRegular)
    (Rop : g →ₗ[R] g) (hR : IsNoncommBiHomPoisson3RotaBaxter P Rop) :
    IsNoncommBiHomPoisson3ColorHom
      (NoncommBiHomPrePoisson3ColorAlg.ofRotaBaxter P hreg Rop hR).subAdjacent P Rop := by
  rw [NoncommBiHomPrePoisson3ColorAlg.ofRotaBaxter_subAdjacent_eq P hreg Rop hR]
  exact NoncommBiHomPoisson3ColorAlg.ofRotaBaxter_hom P Rop hR

end RotaBaxter

end KupershmidtAndRotaBaxter

end Papers.arxiv_2411_01413
