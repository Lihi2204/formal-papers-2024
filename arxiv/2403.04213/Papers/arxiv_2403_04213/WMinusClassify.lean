module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunguang Xia, Tianyu Ma, Xiao Dong,
   Mingjing Zhang, "Representations of non-finitely graded Lie algebras related to Virasoro
   algebra", arXiv:2403.04213 (v1), https://arxiv.org/abs/2403.04213, DOI:
   https://doi.org/10.1515/forum-2023-0320. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04213.VirClassification
public import Papers.arxiv_2403_04213.WMinusModule
public import Papers.arxiv_2403_04213.WMinusClaims1
public import Papers.arxiv_2403_04213.WMinusClaims2
import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Classification and Simplicity of Rank-One $\mathcal{W}(-1)$-Modules

Formalization of Lemma 4.3, Theorem 4.1, Theorem 4.4, and Theorem 4.5 from Section 4 of
Chunguang Xia, Tianyu Ma, Xiao Dong, and Mingjing Zhang, *Representations of non-finitely graded
Lie algebras related to Virasoro algebra* (`arXiv:2403.04213v1`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2403.04213».lemma_wMinus_action_on_1`: explicit formula
  $L_{i,m} \cdot 1 = \lambda^i \beta^m (t - i\alpha - m\alpha\beta)$ (`\label{w-1-action-on-1}`).
- `Papers.«arxiv-2403.04213».thm_2`: classification of free $\mathcal{U}(\mathfrak{h})$-modules
  of rank one over $\mathcal{W}(-1)$ (`\label{thm-2}`).
- `Papers.«arxiv-2403.04213».thm_wMinus_simplicity`: simplicity iff $\alpha \ne 0$, unique
  proper submodule `OmegaWMinus.tSubmodule` ($t\,\Omega_{\mathcal{W}(-1)}(\lambda, 0, \beta) \cong
  \Omega_{\mathcal{W}(-1)}(\lambda, 1, \beta)$), and one-dimensional trivial quotient
  (`\label{w-1-simplicity}`).
- `Papers.«arxiv-2403.04213».thm_42`: isomorphism criterion
  $\Omega_{\mathcal{W}(-1)}(\lambda_1, \alpha_1, \beta_1) \cong
  \Omega_{\mathcal{W}(-1)}(\lambda_2, \alpha_2, \beta_2)$ iff
  $(\lambda_1, \alpha_1, \beta_1) = (\lambda_2, \alpha_2, \beta_2)$ (`\label{thm-42}`).
- `Papers.«arxiv-2403.04213».omegaWMinus_witness`: concrete non-degenerate joint-hypothesis witness.

## Source correspondence

- `main.tex`: Sections 4.2–4.3 (`L670–L868`, `L896–L950`),
  `\label{thm-2}`, `\label{w-1-action-on-1}`, `\label{w-1-simplicity}`, `\label{thm-42}`.
-/

public section

namespace Papers.arxiv_2403_04213

open Module

/-! ### `lemma_wMinus_action_on_1`: Action of $L_{i,m}$ on $1$ -/

/-- Action formula for $L_{i,m}$ on $1$: there exists $\beta \in \mathbb{C}$ such that
$L_{i,m} \cdot 1 = \lambda^i \beta^m (t - i\alpha - m\alpha\beta)$ for all $i \in \mathbb{Z}$
and $m \in \mathbb{N}$. -/
theorem lemma_wMinus_action_on_1
    (M : Type*) [AddCommGroup M] [Module ℂ M]
    [LieRingModule WMinus M] [LieModule ℂ WMinus M]
    (φ : M ≃ₗ[ℂ] Polynomial ℂ) (lam α : ℂ) (hlam : lam ≠ 0)
    (hVir : ∀ (i : ℤ) (k : ℕ),
      φ ⁅WAlg.gen .minus i 0, φ.symm (Polynomial.X ^ k)⁆ =
        Polynomial.C (lam ^ i) * (Polynomial.X - Polynomial.C ((i : ℂ) * α)) *
          (Polynomial.X - Polynomial.C (i : ℂ)) ^ k) :
    ∃ β : ℂ, ∀ (i : ℤ) (m : ℕ),
      φ ⁅WAlg.gen .minus i m, φ.symm 1⁆ =
        Polynomial.C (lam ^ i * β ^ m) *
          (Polynomial.X - Polynomial.C ((i : ℂ) * α + (m : ℂ) * α * β)) := by
  have hle2 : (wMinusY φ lam 0 1).natDegree ≤ 2 := claim_4_2 M φ lam α hlam hVir
  have hne2 : (wMinusY φ lam 0 1).natDegree ≠ 2 := fun h2 ↦ by
    rw [wMinusY_apply] at h2
    exact claim_4_3 M φ lam α hlam hVir h2
  have hle1 : (lam ^ (-0 : ℤ) • φ ⁅WAlg.gen .minus 0 1, φ.symm 1⁆).natDegree ≤ 1 := by
    rw [← wMinusY_apply]
    omega
  obtain ⟨β_seq, γ_seq, hβ0, hγ0, h44⟩ := claim_4_4 M φ lam α hlam hVir hle1
  obtain ⟨hβm, hγm⟩ := claim_4_5 M φ lam α hlam hVir β_seq γ_seq hβ0 hγ0 h44
  refine ⟨β_seq 1, fun i m ↦ ?_⟩
  have hm := h44 m i
  rw [hβm m, hγm m] at hm
  have hmul := congrArg (fun p : Polynomial ℂ ↦ lam ^ i • p) hm
  rw [smul_smul, ← zpow_add₀ hlam, add_neg_cancel, zpow_zero, one_smul] at hmul
  rw [hmul, Polynomial.smul_eq_C_mul]
  simp only [map_add, map_mul, map_neg, pow_succ]
  ring

/-! ### `thm_2`: Classification of free rank-one `U(𝔥)`-modules over `WMinus` -/

private lemma wMinus_exists_vir_model
    (M : Type*) [AddCommGroup M] [Module ℂ M]
    [LieRingModule WMinus M] [LieModule ℂ WMinus M]
    (hfree : IsFreeRankOne WMinus WAlg.cartanWMinus M) :
    ∃ (lam α : ℂ), lam ≠ 0 ∧ ∃ (φ : M ≃ₗ[ℂ] Polynomial ℂ),
      ∀ (i : ℤ) (k : ℕ),
        φ ⁅WAlg.gen .minus i 0, φ.symm (Polynomial.X ^ k)⁆ =
          Polynomial.C (lam ^ i) * (Polynomial.X - Polynomial.C ((i : ℂ) * α)) *
            (Polynomial.X - Polynomial.C (i : ℂ)) ^ k := by
  obtain ⟨φ₀, hX₀⟩ := exists_polynomial_model_of_isFreeRankOne WAlg.cartanWMinus
    (WAlg.gen .minus 0 0) WAlg.gen_zero_mem_cartanWMinus (WAlg.gen_ne_zero (ε := .minus) 0 0)
    WAlg.cartanWMinus_toSubmodule M hfree
  let : LieRingModule Vir M := LieRingModule.compLieHom M WAlg.virToWMinus
  let : LieModule ℂ Vir M := LieModule.compLieHom M WAlg.virToWMinus
  have hXVir : ∀ f : Polynomial ℂ, φ₀ ⁅Vir.gen 0, φ₀.symm f⁆ = Polynomial.X * f := fun f ↦ by
    change φ₀ ⁅WAlg.virToWMinus (Vir.gen 0), φ₀.symm f⁆ = _
    rw [WAlg.virToWMinus_gen]
    exact hX₀ f
  have hfreeVir : IsFreeRankOne Vir Vir.cartanVir M :=
    isFreeRankOne_of_polynomial_model Vir.cartanVir (Vir.gen 0) Vir.gen_zero_mem_cartanVir
      (Vir.gen_ne_zero 0) Vir.cartanVir_toSubmodule M φ₀ hXVir
  obtain ⟨lam, α, hlam, ⟨ψVir⟩⟩ := lemm_12 M hfreeVir
  let φ : M ≃ₗ[ℂ] Polynomial ℂ := ψVir.toLinearEquiv.trans OmegaVir.toPolyLinearEquiv
  refine ⟨lam, α, hlam, φ, fun i k ↦ ?_⟩
  have hgen : ⁅WAlg.gen .minus i 0, φ.symm (Polynomial.X ^ k)⁆ =
      ⁅Vir.gen i, ψVir.symm (⟨Polynomial.X ^ k⟩ : OmegaVir lam α hlam)⁆ := by
    change ⁅WAlg.gen .minus i 0, ψVir.symm (OmegaVir.ofPoly (Polynomial.X ^ k))⁆ =
      ⁅WAlg.virToWMinus (Vir.gen i), ψVir.symm ⟨Polynomial.X ^ k⟩⁆
    rw [WAlg.virToWMinus_gen]
    rfl
  rw [hgen]
  have hmap : φ ⁅Vir.gen i, ψVir.symm (⟨Polynomial.X ^ k⟩ : OmegaVir lam α hlam)⁆ =
      (ψVir ⁅Vir.gen i, ψVir.symm (⟨Polynomial.X ^ k⟩ : OmegaVir lam α hlam)⁆).toPoly := rfl
  have hlie : ψVir ⁅Vir.gen i, ψVir.symm (⟨Polynomial.X ^ k⟩ : OmegaVir lam α hlam)⁆ =
      ⁅Vir.gen i, ψVir (ψVir.symm (⟨Polynomial.X ^ k⟩ : OmegaVir lam α hlam))⁆ :=
    ψVir.map_lie'
  rw [hmap, hlie, ψVir.apply_symm_apply, OmegaVir.toPoly_bracket_gen_X_pow]

/-- Any free $\mathcal{U}(\mathfrak{h})$-module of rank one over $\mathcal{W}(-1)$ is isomorphic
to $\Omega_{\mathcal{W}(-1)}(\lambda, \alpha, \beta)$ for some $\lambda \in \mathbb{C}^*$ and
$\alpha, \beta \in \mathbb{C}$. -/
theorem thm_2
    (M : Type*) [AddCommGroup M] [Module ℂ M]
    [LieRingModule WMinus M] [LieModule ℂ WMinus M]
    (hfree : IsFreeRankOne WMinus WAlg.cartanWMinus M) :
    ∃ (lam α β : ℂ) (hlam : lam ≠ 0),
      Nonempty (M ≃ₗ⁅ℂ,WMinus⁆ OmegaWMinus lam α β hlam) := by
  obtain ⟨lam, α, hlam, φ, hVir⟩ := wMinus_exists_vir_model M hfree
  obtain ⟨β, h1⟩ := lemma_wMinus_action_on_1 M φ lam α hlam hVir
  have hgen_pow : ∀ (i : ℤ) (m k : ℕ),
      φ ⁅WAlg.gen .minus i m, φ.symm (Polynomial.X ^ k)⁆ =
        (⁅WAlg.gen .minus i m, (⟨Polynomial.X ^ k⟩ : OmegaWMinus lam α β hlam)⁆).toPoly := by
    intro i m k
    rw [lemma_wMinus_action_on_tk_of_vir M φ lam α hVir i m k,
      OmegaWMinus.toPoly_bracket_gen_X_pow]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [h1 i (m + s)]
    simp only [Polynomial.smul_eq_C_mul, Nat.cast_add, map_mul]
    ring
  have hgen : ∀ (i : ℤ) (m : ℕ) (f : Polynomial ℂ),
      φ ⁅WAlg.gen .minus i m, φ.symm f⁆ =
        (⁅WAlg.gen .minus i m, (⟨f⟩ : OmegaWMinus lam α β hlam)⁆).toPoly := by
    intro i m f
    induction f using Polynomial.induction_on' with
    | add p q hp hq =>
      have hadd : (⟨p + q⟩ : OmegaWMinus lam α β hlam) = ⟨p⟩ + ⟨q⟩ := rfl
      rw [map_add, lie_add, map_add, hp, hq, hadd, lie_add, OmegaWMinus.toPoly_add]
    | monomial k c =>
      have hm : Polynomial.monomial k c = c • Polynomial.X ^ k := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.smul_eq_C_mul]
      have hsm : (⟨c • Polynomial.X ^ k⟩ : OmegaWMinus lam α β hlam) =
          c • ⟨Polynomial.X ^ k⟩ := rfl
      rw [hm, map_smul, lie_smul, map_smul, hgen_pow i m k, hsm, lie_smul,
        OmegaWMinus.toPoly_smul]
  let eqLin : M ≃ₗ[ℂ] OmegaWMinus lam α β hlam :=
    φ.trans (OmegaWMinus.toPolyLinearEquiv (lam := lam) (α := α) (β := β) (hlam := hlam)).symm
  refine ⟨lam, α, β, hlam, ⟨{
    toFun := eqLin
    invFun := eqLin.symm
    left_inv := eqLin.left_inv
    right_inv := eqLin.right_inv
    map_add' := eqLin.map_add'
    map_smul' := eqLin.map_smul'
    map_lie' := fun {x u} ↦ ?_
  }⟩⟩
  have hu : u = φ.symm (φ u) := (φ.symm_apply_apply u).symm
  have hx : x = Finsupp.linearCombination ℂ (WAlg.basis .minus) ((WAlg.basis .minus).repr x) :=
    ((WAlg.basis .minus).linearCombination_repr x).symm
  rw [hx]
  induction ((WAlg.basis .minus).repr x) using Finsupp.induction_linear with
  | zero => simp [zero_lie]
  | add a b ha hb =>
    simp only [map_add, add_lie]
    rw [ha, hb]
  | single p c =>
    rcases p with ⟨i, m⟩
    simp only [Finsupp.linearCombination_single, WAlg.basis_apply, smul_lie, map_smul]
    congr 1
    apply OmegaWMinus.ext
    change φ ⁅WAlg.gen .minus i m, u⁆ =
      (⁅WAlg.gen .minus i m, (⟨φ u⟩ : OmegaWMinus lam α β hlam)⁆).toPoly
    conv_lhs => rw [hu, hgen i m (φ u)]

/-! ### `thm_wMinus_simplicity`: Simplicity and unique submodule of `OmegaWMinus` -/

private lemma wMinus_virToWMinus_action_toPoly {lam α β : ℂ} {hlam : lam ≠ 0}
    (x : Vir) (w : OmegaVir lam α hlam) :
    (⁅WAlg.virToWMinus x, (⟨w.toPoly⟩ : OmegaWMinus lam α β hlam)⁆).toPoly =
      (⁅x, w⁆).toPoly := by
  have hx : x = Finsupp.linearCombination ℂ Vir.basis (Vir.basis.repr x) :=
    (Vir.basis.linearCombination_repr x).symm
  rw [hx]
  induction (Vir.basis.repr x) using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add, add_lie, OmegaWMinus.toPoly_add, OmegaVir.toPoly_add, ha, hb]
  | single i c =>
    simp only [Finsupp.linearCombination_single, Vir.basis_apply, map_smul, smul_lie,
      OmegaWMinus.toPoly_smul, OmegaVir.toPoly_smul, WAlg.virToWMinus_gen]
    congr 1
    rw [OmegaWMinus.toPoly_bracket_gen_zero, OmegaVir.toPoly_bracket_gen, virGenEnd_apply]

private def wMinusSubmoduleToVir {lam α β : ℂ} {hlam : lam ≠ 0}
    (S : LieSubmodule ℂ WMinus (OmegaWMinus lam α β hlam)) :
    LieSubmodule ℂ Vir (OmegaVir lam α hlam) where
  carrier := {w : OmegaVir lam α hlam | (⟨w.toPoly⟩ : OmegaWMinus lam α β hlam) ∈ S}
  add_mem' {x y} hx hy := S.add_mem hx hy
  zero_mem' := S.zero_mem
  smul_mem' c {x} hx := S.smul_mem c hx
  lie_mem {x w} hw := by
    change (⟨(⁅x, w⁆).toPoly⟩ : OmegaWMinus lam α β hlam) ∈ S
    have heq : (⟨(⁅x, w⁆).toPoly⟩ : OmegaWMinus lam α β hlam) =
        ⁅WAlg.virToWMinus x, (⟨w.toPoly⟩ : OmegaWMinus lam α β hlam)⁆ :=
      OmegaWMinus.ext (wMinus_virToWMinus_action_toPoly x w).symm
    rw [heq]
    exact S.lie_mem hw

private lemma wMinusSubmoduleToVir_ne_bot {lam α β : ℂ} {hlam : lam ≠ 0}
    {S : LieSubmodule ℂ WMinus (OmegaWMinus lam α β hlam)} (hS : S ≠ ⊥) :
    wMinusSubmoduleToVir S ≠ ⊥ := by
  intro hbot
  apply hS
  rw [eq_bot_iff]
  intro v hv
  have hmem : (⟨v.toPoly⟩ : OmegaVir lam α hlam) ∈ wMinusSubmoduleToVir S := hv
  rw [hbot, LieSubmodule.mem_bot] at hmem
  exact OmegaWMinus.ext (congrArg (fun u : OmegaVir lam α hlam ↦ u.toPoly) hmem)

private lemma wMinusSubmoduleToVir_ne_top {lam α β : ℂ} {hlam : lam ≠ 0}
    {S : LieSubmodule ℂ WMinus (OmegaWMinus lam α β hlam)} (hS : S ≠ ⊤) :
    wMinusSubmoduleToVir S ≠ ⊤ := by
  intro htop
  apply hS
  rw [eq_top_iff]
  intro v _
  have hmem : (⟨v.toPoly⟩ : OmegaVir lam α hlam) ∈ wMinusSubmoduleToVir S := by
    rw [htop]; trivial
  exact hmem

private lemma omegaWMinus_irreducible_of_ne_zero (lam α β : ℂ) (hlam : lam ≠ 0) (hα : α ≠ 0) :
    LieModule.IsIrreducible ℂ WMinus (OmegaWMinus lam α β hlam) := by
  apply LieModule.IsIrreducible.mk
  intro S hSbot
  have hSVir_bot : wMinusSubmoduleToVir S ≠ ⊥ := wMinusSubmoduleToVir_ne_bot hSbot
  have : LieModule.IsIrreducible ℂ Vir (OmegaVir lam α hlam) := (lemm_13.1 lam α hlam).mpr hα
  have hSVir_top : wMinusSubmoduleToVir S = ⊤ :=
    (IsSimpleOrder.eq_bot_or_eq_top (wMinusSubmoduleToVir S)).resolve_left hSVir_bot
  rw [eq_top_iff]
  intro v _
  have hmem : (⟨v.toPoly⟩ : OmegaVir lam α hlam) ∈ wMinusSubmoduleToVir S := by
    rw [hSVir_top]; trivial
  exact hmem

private lemma omegaWMinus_unique_submodule_zero (lam β : ℂ) (hlam : lam ≠ 0) :
    ∃! N : LieSubmodule ℂ WMinus (OmegaWMinus lam 0 β hlam), N ≠ ⊥ ∧ N ≠ ⊤ := by
  let N0 := OmegaWMinus.tSubmodule lam β hlam
  have hN0_bot : N0 ≠ ⊥ := OmegaWMinus.tSubmodule_ne_bot lam β hlam
  have hN0_top : N0 ≠ ⊤ := OmegaWMinus.tSubmodule_ne_top lam β hlam
  refine ⟨N0, ⟨hN0_bot, hN0_top⟩, ?_⟩
  intro S ⟨hSbot, hStop⟩
  have hSVir_bot : wMinusSubmoduleToVir S ≠ ⊥ := wMinusSubmoduleToVir_ne_bot hSbot
  have hSVir_top : wMinusSubmoduleToVir S ≠ ⊤ := wMinusSubmoduleToVir_ne_top hStop
  have hNVir_bot : wMinusSubmoduleToVir N0 ≠ ⊥ := wMinusSubmoduleToVir_ne_bot hN0_bot
  have hNVir_top : wMinusSubmoduleToVir N0 ≠ ⊤ := wMinusSubmoduleToVir_ne_top hN0_top
  obtain ⟨_, _, huniq⟩ := lemm_13.2.1 lam hlam
  have hSU := huniq (wMinusSubmoduleToVir S) ⟨hSVir_bot, hSVir_top⟩
  have hNU := huniq (wMinusSubmoduleToVir N0) ⟨hNVir_bot, hNVir_top⟩
  have hSN : wMinusSubmoduleToVir S = wMinusSubmoduleToVir N0 := hSU.trans hNU.symm
  ext v
  exact SetLike.ext_iff.mp hSN (⟨v.toPoly⟩ : OmegaVir lam 0 hlam)

private lemma factorial_succ_mul_binWMinus_succ (m s : ℕ) :
    ((s + 1).factorial : ℂ) * (binWMinus m (s + 1) : ℂ) =
      (s.factorial : ℂ) * (binWMinus m s : ℂ) * ((m + s : ℕ) : ℂ) := by
  have hnat : (s + 1).factorial * binWMinus m (s + 1) =
      s.factorial * binWMinus m s * (m + s) := by
    calc (s + 1).factorial * binWMinus m (s + 1)
        = s.factorial * ((s + 1) * binWMinus m (s + 1)) := by rw [Nat.factorial_succ]; ring
      _ = s.factorial * ((m + s) * binWMinus m s) := by
          rw [succ_mul_binWMinus_succ, ← add_mul_binWMinus]
      _ = s.factorial * binWMinus m s * (m + s) := by ring
  exact_mod_cast hnat

private lemma omegaWMinus_zero_X_mul_bracket_gen_X_pow (lam β : ℂ) (hlam : lam ≠ 0)
    (i : ℤ) (m k : ℕ) :
    (⁅WAlg.gen .minus i m,
        (⟨Polynomial.X * Polynomial.X ^ k⟩ : OmegaWMinus lam 0 β hlam)⁆).toPoly =
      Polynomial.X *
        (⁅WAlg.gen .minus i m, (⟨Polynomial.X ^ k⟩ : OmegaWMinus lam 1 β hlam)⁆).toPoly := by
  let T : ℕ → Polynomial ℂ := fun s ↦
    Polynomial.C (lam ^ i * β ^ (m + s)) * (Polynomial.X - Polynomial.C (i : ℂ)) ^ (k + 1 - s)
  let A : ℕ → ℕ → ℂ := fun s j ↦
    (-1 : ℂ) ^ s * (s.factorial : ℂ) * (binWMinus m s : ℂ) * (j.choose s : ℂ)
  let B : ℕ → ℂ := fun s ↦
    (-1 : ℂ) ^ (s + 1) * ((s + 1).factorial : ℂ) * (binWMinus m (s + 1) : ℂ) * (k.choose s : ℂ)
  have hlhs :
      (⁅WAlg.gen .minus i m,
          (⟨Polynomial.X * Polynomial.X ^ k⟩ : OmegaWMinus lam 0 β hlam)⁆).toPoly =
        Polynomial.X * ∑ s ∈ Finset.range (k + 2), A s (k + 1) • T s := by
    have hpow : (Polynomial.X : Polynomial ℂ) * (Polynomial.X : Polynomial ℂ) ^ k =
        (Polynomial.X : Polynomial ℂ) ^ (k + 1) :=
      (pow_succ' (Polynomial.X : Polynomial ℂ) k).symm
    rw [hpow, OmegaWMinus.toPoly_bracket_gen_X_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [A, T, Polynomial.smul_eq_C_mul, mul_zero, zero_mul, add_zero, map_zero,
      sub_zero, map_mul]
    ring
  have hrhs_term : ∀ s ∈ Finset.range (k + 1),
      ((-1 : ℂ) ^ s * (s.factorial : ℂ) * (binWMinus m s : ℂ) * (k.choose s : ℂ) *
          lam ^ i * β ^ (m + s)) •
        ((Polynomial.X - Polynomial.C ((i : ℂ) * 1 + ((m + s : ℕ) : ℂ) * 1 * β)) *
          (Polynomial.X - Polynomial.C (i : ℂ)) ^ (k - s)) =
      A s k • T s + B s • T (s + 1) := by
    intro s hs
    have hsk : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hpow1 : (Polynomial.X - Polynomial.C (i : ℂ)) *
        (Polynomial.X - Polynomial.C (i : ℂ)) ^ (k - s) =
        (Polynomial.X - Polynomial.C (i : ℂ)) ^ (k + 1 - s) := by
      rw [← pow_succ', show k - s + 1 = k + 1 - s by omega]
    have hk1 : k - s = k + 1 - (s + 1) := by omega
    have hsplit : Polynomial.X - Polynomial.C ((i : ℂ) * 1 + ((m + s : ℕ) : ℂ) * 1 * β) =
        (Polynomial.X - Polynomial.C (i : ℂ)) - Polynomial.C (((m + s : ℕ) : ℂ) * β) := by
      simp only [mul_one, map_add]; ring
    rw [hsplit, sub_mul, smul_sub, sub_eq_add_neg]
    congr 1
    · dsimp [A, T]
      rw [← hpow1]
      simp only [Polynomial.smul_eq_C_mul, map_mul]
      ring
    · dsimp [B, T]
      rw [← neg_smul, hk1]
      simp only [Polynomial.smul_eq_C_mul, ← mul_assoc, ← map_mul]
      congr 2
      have hfac := factorial_succ_mul_binWMinus_succ m s
      rw [pow_succ (-1 : ℂ) s, show m + (s + 1) = m + s + 1 by omega, pow_succ β (m + s),
        show -((-1 : ℂ) ^ s * (s.factorial : ℂ) * (binWMinus m s : ℂ) * (k.choose s : ℂ) *
            lam ^ i * β ^ (m + s)) * ((m + s : ℕ) : ℂ) * β =
          (-1 : ℂ) ^ s * -1 * ((s.factorial : ℂ) * (binWMinus m s : ℂ) * ((m + s : ℕ) : ℂ)) *
            (k.choose s : ℂ) * lam ^ i * (β ^ (m + s) * β) from by ring, ← hfac]; ring
  have hrhs_sum :
      (∑ s ∈ Finset.range (k + 1),
        ((-1 : ℂ) ^ s * (s.factorial : ℂ) * (binWMinus m s : ℂ) * (k.choose s : ℂ) *
            lam ^ i * β ^ (m + s)) •
          ((Polynomial.X - Polynomial.C ((i : ℂ) * 1 + ((m + s : ℕ) : ℂ) * 1 * β)) *
            (Polynomial.X - Polynomial.C (i : ℂ)) ^ (k - s))) =
      ∑ s ∈ Finset.range (k + 2), A s (k + 1) • T s := by
    rw [Finset.sum_congr rfl hrhs_term, Finset.sum_add_distrib]
    have hcomb : ∀ s : ℕ, A (s + 1) k • T (s + 1) + B s • T (s + 1) =
        A (s + 1) (k + 1) • T (s + 1) := fun s ↦ by
      rw [← add_smul]
      congr 1
      have hch : (k.choose (s + 1) : ℂ) + (k.choose s : ℂ) = ((k + 1).choose (s + 1) : ℂ) := by
        exact_mod_cast (add_comm (k.choose s) (k.choose (s + 1)) ▸
          (Nat.choose_succ_succ' k s).symm)
      dsimp [A, B]
      calc
        (-1 : ℂ) ^ (s + 1) * ((s + 1).factorial : ℂ) * (binWMinus m (s + 1) : ℂ) *
            (k.choose (s + 1) : ℂ) +
          (-1 : ℂ) ^ (s + 1) * ((s + 1).factorial : ℂ) * (binWMinus m (s + 1) : ℂ) *
            (k.choose s : ℂ)
            = (-1 : ℂ) ^ (s + 1) * ((s + 1).factorial : ℂ) * (binWMinus m (s + 1) : ℂ) *
                ((k.choose (s + 1) : ℂ) + (k.choose s : ℂ)) := by ring
        _ = _ := by rw [hch]
    have hmain :
        (∑ s ∈ Finset.range k, A (s + 1) k • T (s + 1)) +
          ∑ s ∈ Finset.range k, B s • T (s + 1) =
        ∑ s ∈ Finset.range k, A (s + 1) (k + 1) • T (s + 1) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ hcomb s
    have h0 : A 0 k • T 0 = A 0 (k + 1) • T 0 := by simp [A]
    have htop : B k • T (k + 1) = A (k + 1) (k + 1) • T (k + 1) := by simp [A, B]
    rw [Finset.sum_range_succ' (fun s ↦ A s k • T s) k,
      Finset.sum_range_succ (fun s ↦ B s • T (s + 1)) k,
      Finset.sum_range_succ (fun s ↦ A s (k + 1) • T s) (k + 1),
      Finset.sum_range_succ' (fun s ↦ A s (k + 1) • T s) k,
      h0, htop, ← hmain]
    abel
  rw [hlhs, OmegaWMinus.toPoly_bracket_gen_X_pow, hrhs_sum]

private lemma omegaWMinus_zero_sub_iso_one (lam β : ℂ) (hlam : lam ≠ 0) :
    let N := OmegaWMinus.tSubmodule lam β hlam
    Nonempty (N ≃ₗ⁅ℂ,WMinus⁆ OmegaWMinus lam 1 β hlam) ∧
      Module.rank ℂ (OmegaWMinus lam 0 β hlam ⧸ N) = 1 ∧
      LieModule.IsTrivial WMinus (OmegaWMinus lam 0 β hlam ⧸ N) := by
  intro N
  have hmem : ∀ f : Polynomial ℂ,
      (⟨Polynomial.X * f⟩ : OmegaWMinus lam 0 β hlam) ∈ N := fun f ↦
    OmegaWMinus.mem_tSubmodule_iff.mpr (dvd_mul_right _ _)
  let eInv : OmegaWMinus lam 1 β hlam ≃ₗ[ℂ] N :=
    { toFun := fun w ↦ ⟨⟨Polynomial.X * w.toPoly⟩, hmem w.toPoly⟩
      invFun := fun v ↦ ⟨v.1.toPoly.divX⟩
      left_inv := fun w ↦ by
        apply OmegaWMinus.ext
        change (Polynomial.X * w.toPoly).divX = w.toPoly
        have hm := Polynomial.divX_mul_X_add (Polynomial.X * w.toPoly)
        have hc0 : (Polynomial.X * w.toPoly).coeff 0 = 0 := Polynomial.coeff_X_mul_zero _
        rw [hc0, map_zero, add_zero] at hm
        have hm' : Polynomial.X * (Polynomial.X * w.toPoly).divX = Polynomial.X * w.toPoly := by
          rw [mul_comm Polynomial.X]; exact hm
        exact mul_left_cancel₀ Polynomial.X_ne_zero hm'
      right_inv := fun v ↦ by
        apply Subtype.ext; apply OmegaWMinus.ext
        change Polynomial.X * v.1.toPoly.divX = v.1.toPoly
        have hm := Polynomial.divX_mul_X_add v.1.toPoly
        have hc0 : v.1.toPoly.coeff 0 = 0 :=
          Polynomial.X_dvd_iff.mp (OmegaWMinus.mem_tSubmodule_iff.mp v.2)
        rw [hc0, map_zero, add_zero, mul_comm v.1.toPoly.divX Polynomial.X] at hm
        exact hm
      map_add' := fun _ _ ↦ by apply Subtype.ext; apply OmegaWMinus.ext; simp [mul_add]
      map_smul' := fun c x ↦ by
        apply Subtype.ext; apply OmegaWMinus.ext
        change Polynomial.X * (c • x).toPoly =
          (c • (⟨⟨Polynomial.X * x.toPoly⟩, hmem x.toPoly⟩ : N)).1.toPoly
        rw [OmegaWMinus.toPoly_smul, LieSubmodule.coe_smul, OmegaWMinus.toPoly_smul,
          Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul]
        ring }
  have hgen_poly : ∀ (i : ℤ) (m : ℕ) (f : Polynomial ℂ),
      (⁅WAlg.gen .minus i m, (⟨Polynomial.X * f⟩ : OmegaWMinus lam 0 β hlam)⁆).toPoly =
        Polynomial.X * (⁅WAlg.gen .minus i m, (⟨f⟩ : OmegaWMinus lam 1 β hlam)⁆).toPoly := by
    intro i m f
    induction f using Polynomial.induction_on' with
    | add p q hp hq =>
      have hl : (⟨Polynomial.X * (p + q)⟩ : OmegaWMinus lam 0 β hlam) =
          ⟨Polynomial.X * p⟩ + ⟨Polynomial.X * q⟩ := by
        apply OmegaWMinus.ext; simp [mul_add]
      have hr : (⟨p + q⟩ : OmegaWMinus lam 1 β hlam) = ⟨p⟩ + ⟨q⟩ := rfl
      rw [hl, hr, lie_add, lie_add, OmegaWMinus.toPoly_add, OmegaWMinus.toPoly_add, hp, hq, mul_add]
    | monomial k c =>
      have hl : (⟨Polynomial.X * Polynomial.monomial k c⟩ : OmegaWMinus lam 0 β hlam) =
          c • ⟨Polynomial.X * Polynomial.X ^ k⟩ := by
        apply OmegaWMinus.ext
        rw [OmegaWMinus.toPoly_smul, ← Polynomial.C_mul_X_pow_eq_monomial,
          Polynomial.smul_eq_C_mul]
        ring
      have hr : (⟨Polynomial.monomial k c⟩ : OmegaWMinus lam 1 β hlam) =
          c • ⟨Polynomial.X ^ k⟩ := by
        apply OmegaWMinus.ext
        rw [OmegaWMinus.toPoly_smul, ← Polynomial.C_mul_X_pow_eq_monomial,
          Polynomial.smul_eq_C_mul]
      rw [hl, hr, lie_smul, lie_smul, OmegaWMinus.toPoly_smul, OmegaWMinus.toPoly_smul,
        omegaWMinus_zero_X_mul_bracket_gen_X_pow lam β hlam i m k, Polynomial.smul_eq_C_mul,
        Polynomial.smul_eq_C_mul]
      ring
  have heIso : N ≃ₗ⁅ℂ,WMinus⁆ OmegaWMinus lam 1 β hlam :=
    { toFun := eInv.symm
      invFun := eInv
      left_inv := eInv.symm.left_inv
      right_inv := eInv.symm.right_inv
      map_add' := eInv.symm.map_add'
      map_smul' := eInv.symm.map_smul'
      map_lie' := fun {x v} ↦ by
        apply eInv.injective
        simp only [LinearEquiv.apply_symm_apply]
        have hv : v = eInv (eInv.symm v) := (eInv.apply_symm_apply v).symm
        conv_lhs => rw [hv]
        set w := eInv.symm v
        have hx : x = Finsupp.linearCombination ℂ (WAlg.basis .minus)
            ((WAlg.basis .minus).repr x) :=
          ((WAlg.basis .minus).linearCombination_repr x).symm
        rw [hx]
        induction ((WAlg.basis .minus).repr x) using Finsupp.induction_linear with
        | zero => simp [zero_lie]
        | add a b ha hb =>
          simp only [map_add, add_lie]
          rw [ha, hb]
        | single p c =>
          rcases p with ⟨i, m⟩
          simp only [Finsupp.linearCombination_single, WAlg.basis_apply, smul_lie, map_smul]
          congr 1
          apply Subtype.ext; apply OmegaWMinus.ext
          change (⁅WAlg.gen .minus i m, (eInv w : OmegaWMinus lam 0 β hlam)⁆).toPoly =
            Polynomial.X * (⁅WAlg.gen .minus i m, w⁆).toPoly
          have he : (eInv w : OmegaWMinus lam 0 β hlam) = ⟨Polynomial.X * w.toPoly⟩ := rfl
          have hw : w = ⟨w.toPoly⟩ := rfl
          rw [he, hgen_poly i m w.toPoly, ← hw] }
  refine ⟨⟨heIso⟩, ?_, ?_⟩
  · let eval0 : OmegaWMinus lam 0 β hlam →ₗ[ℂ] ℂ :=
      { toFun := fun v ↦ v.toPoly.coeff 0
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun c v ↦ by simp [Polynomial.smul_eq_C_mul] }
    have hker : LinearMap.ker eval0 = (N : Submodule ℂ (OmegaWMinus lam 0 β hlam)) := by
      ext v
      change v.toPoly.coeff 0 = 0 ↔ v ∈ OmegaWMinus.tSubmodule lam β hlam
      rw [OmegaWMinus.mem_tSubmodule_iff]
      exact Polynomial.X_dvd_iff.symm
    have hsurj : Function.Surjective eval0 := fun c ↦ ⟨⟨Polynomial.C c⟩, Polynomial.coeff_C_zero⟩
    have hquot : (OmegaWMinus lam 0 β hlam ⧸ N) ≃ₗ[ℂ] ℂ :=
      (Submodule.quotEquivOfEq _ _ hker.symm).trans
        (LinearMap.quotKerEquivOfSurjective eval0 hsurj)
    rw [hquot.rank_eq]
    exact CommSemiring.rank_self ℂ
  · constructor
    intro x q
    induction q using Quotient.inductionOn' with
    | h v =>
      rw [LieSubmodule.Quotient.is_quotient_mk]
      exact LieSubmodule.Quotient.mk_eq_zero'.mpr (OmegaWMinus.bracket_mem_tSubmodule x v)

/-- Simplicity criterion ($\alpha \ne 0$), unique proper submodule
$t\,\Omega_{\mathcal{W}(-1)}(\lambda, 0, \beta) \cong
\Omega_{\mathcal{W}(-1)}(\lambda, 1, \beta)$, and one-dimensional trivial quotient for
$\Omega_{\mathcal{W}(-1)}(\lambda, \alpha, \beta)$. -/
theorem thm_wMinus_simplicity :
    (∀ (lam α β : ℂ) (hlam : lam ≠ 0),
      LieModule.IsIrreducible ℂ WMinus (OmegaWMinus lam α β hlam) ↔ α ≠ 0) ∧
    (∀ (lam β : ℂ) (hlam : lam ≠ 0),
      ∃! N : LieSubmodule ℂ WMinus (OmegaWMinus lam 0 β hlam), N ≠ ⊥ ∧ N ≠ ⊤) ∧
    (∀ (lam β : ℂ) (hlam : lam ≠ 0),
      let N := OmegaWMinus.tSubmodule lam β hlam
      Nonempty (N ≃ₗ⁅ℂ,WMinus⁆ OmegaWMinus lam 1 β hlam) ∧
        Module.rank ℂ (OmegaWMinus lam 0 β hlam ⧸ N) = 1 ∧
        LieModule.IsTrivial WMinus (OmegaWMinus lam 0 β hlam ⧸ N)) := by
  refine ⟨fun lam α β hlam ↦ ⟨fun hirr h0 ↦ ?_, omegaWMinus_irreducible_of_ne_zero lam α β hlam⟩,
    omegaWMinus_unique_submodule_zero, fun lam β hlam ↦ omegaWMinus_zero_sub_iso_one lam β hlam⟩
  subst h0
  obtain ⟨N, ⟨hbot, htop⟩, _⟩ := omegaWMinus_unique_submodule_zero lam β hlam
  rcases IsSimpleOrder.eq_bot_or_eq_top N with rfl | rfl
  · exact hbot rfl
  · exact htop rfl

/-! ### `thm_42`: Isomorphism classification of `OmegaWMinus` -/

/-- Two modules $\Omega_{\mathcal{W}(-1)}(\lambda_1, \alpha_1, \beta_1)$ and
$\Omega_{\mathcal{W}(-1)}(\lambda_2, \alpha_2, \beta_2)$ are isomorphic if and only if
$\lambda_1 = \lambda_2$, $\alpha_1 = \alpha_2$, and $\beta_1 = \beta_2$. -/
theorem thm_42
    (lam₁ α₁ β₁ lam₂ α₂ β₂ : ℂ) (h₁ : lam₁ ≠ 0) (h₂ : lam₂ ≠ 0) :
    Nonempty (OmegaWMinus lam₁ α₁ β₁ h₁ ≃ₗ⁅ℂ,WMinus⁆ OmegaWMinus lam₂ α₂ β₂ h₂) ↔
      lam₁ = lam₂ ∧ α₁ = α₂ ∧ β₁ = β₂ := by
  constructor
  · rintro ⟨ψ⟩
    let u := MvPolynomial.uniqueAlgEquiv ℂ Unit
    let e₁ : OmegaWMinus lam₁ α₁ β₁ h₁ ≃ₗ[ℂ] MvPolynomial Unit ℂ :=
      OmegaWMinus.toPolyLinearEquiv.trans u.symm.toLinearEquiv
    let e₂ : OmegaWMinus lam₂ α₂ β₂ h₂ ≃ₗ[ℂ] MvPolynomial Unit ℂ :=
      OmegaWMinus.toPolyLinearEquiv.trans u.symm.toLinearEquiv
    have hXu : u.symm Polynomial.X = MvPolynomial.X () := by
      apply u.injective; simp [u]
    have he₁ : ∀ (k : Unit) (x : OmegaWMinus lam₁ α₁ β₁ h₁),
        e₁ ⁅WAlg.gen .minus 0 0, x⁆ = MvPolynomial.X k * e₁ x := fun k x ↦ by
      cases k
      have h0 : (⁅WAlg.gen .minus 0 0, x⁆).toPoly = Polynomial.X * x.toPoly :=
        OmegaWMinus.toPoly_bracket_gen_zero_zero x
      change u.symm (⁅WAlg.gen .minus 0 0, x⁆).toPoly = MvPolynomial.X () * u.symm x.toPoly
      rw [h0, map_mul, hXu]
    have he₂ : ∀ (k : Unit) (x : OmegaWMinus lam₂ α₂ β₂ h₂),
        e₂ ⁅WAlg.gen .minus 0 0, x⁆ = MvPolynomial.X k * e₂ x := fun k x ↦ by
      cases k
      have h0 : (⁅WAlg.gen .minus 0 0, x⁆).toPoly = Polynomial.X * x.toPoly :=
        OmegaWMinus.toPoly_bracket_gen_zero_zero x
      change u.symm (⁅WAlg.gen .minus 0 0, x⁆).toPoly = MvPolynomial.X () * u.symm x.toPoly
      rw [h0, map_mul, hXu]
    obtain ⟨c, -, hc⟩ := LieModule.exists_units_eq_smul_of_lieModuleEquiv he₁ he₂ ψ
    have hpoly : ∀ p : Polynomial ℂ,
        (ψ (⟨p⟩ : OmegaWMinus lam₁ α₁ β₁ h₁)).toPoly = (c : ℂ) • p := fun p ↦ by
      have hcp := hc (u.symm p)
      have hsym : e₁.symm (u.symm p) = (⟨p⟩ : OmegaWMinus lam₁ α₁ β₁ h₁) := by
        change OmegaWMinus.ofPoly (u (u.symm p)) = ⟨p⟩
        rw [u.apply_symm_apply]; rfl
      rw [hsym] at hcp
      change u.symm (ψ ⟨p⟩).toPoly = (c : ℂ) • u.symm p at hcp
      rw [← map_smul] at hcp
      exact u.symm.injective hcp
    have hpsi1 : ψ (⟨1⟩ : OmegaWMinus lam₁ α₁ β₁ h₁) =
        (c : ℂ) • (⟨1⟩ : OmegaWMinus lam₂ α₂ β₂ h₂) := by
      apply OmegaWMinus.ext
      rw [hpoly 1, OmegaWMinus.toPoly_smul]
    have hgen_one : ∀ (i : ℤ) (m : ℕ),
        (⁅WAlg.gen .minus i m, (⟨1⟩ : OmegaWMinus lam₁ α₁ β₁ h₁)⁆).toPoly =
          (⁅WAlg.gen .minus i m, (⟨1⟩ : OmegaWMinus lam₂ α₂ β₂ h₂)⁆).toPoly := by
      intro i m
      have hlie := congrArg OmegaWMinus.toPoly
        (ψ.map_lie' (x := WAlg.gen .minus i m) (m := (⟨1⟩ : OmegaWMinus lam₁ α₁ β₁ h₁)))
      have hbr1 : ⁅WAlg.gen .minus i m, (⟨1⟩ : OmegaWMinus lam₁ α₁ β₁ h₁)⁆ =
          ⟨(⁅WAlg.gen .minus i m, (⟨1⟩ : OmegaWMinus lam₁ α₁ β₁ h₁)⁆).toPoly⟩ := rfl
      change (ψ ⁅WAlg.gen .minus i m, (⟨1⟩ : OmegaWMinus lam₁ α₁ β₁ h₁)⁆).toPoly =
        (⁅WAlg.gen .minus i m, ψ (⟨1⟩ : OmegaWMinus lam₁ α₁ β₁ h₁)⁆).toPoly at hlie
      rw [hbr1, hpoly, hpsi1, lie_smul, OmegaWMinus.toPoly_smul, Polynomial.smul_eq_C_mul,
        Polynomial.smul_eq_C_mul] at hlie
      exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr c.ne_zero) hlie
    have h10 := hgen_one 1 0
    have h10' : Polynomial.C lam₁ * (Polynomial.X - Polynomial.C α₁) =
        Polynomial.C lam₂ * (Polynomial.X - Polynomial.C α₂) := by
      have hp1 : (⁅WAlg.gen .minus 1 0, (⟨1⟩ : OmegaWMinus lam₁ α₁ β₁ h₁)⁆).toPoly =
          Polynomial.C lam₁ * (Polynomial.X - Polynomial.C α₁) := by
        simp [Polynomial.smul_eq_C_mul]
      have hp2 : (⁅WAlg.gen .minus 1 0, (⟨1⟩ : OmegaWMinus lam₂ α₂ β₂ h₂)⁆).toPoly =
          Polynomial.C lam₂ * (Polynomial.X - Polynomial.C α₂) := by
        simp [Polynomial.smul_eq_C_mul]
      rwa [hp1, hp2] at h10
    have hlam_eq : lam₁ = lam₂ := by
      simpa [mul_sub] using congrArg (fun p : Polynomial ℂ ↦ p.coeff 1) h10'
    have hα_eq : α₁ = α₂ := by
      have hc0 := congrArg (fun p : Polynomial ℂ ↦ p.coeff 0) h10'
      simp only [mul_sub, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_zero,
        mul_zero, zero_sub, ← map_mul, Polynomial.coeff_C_zero, neg_inj] at hc0
      rw [← hlam_eq] at hc0
      exact mul_left_cancel₀ h₁ hc0
    have h01 := hgen_one 0 1
    have h01' : Polynomial.C β₁ * (Polynomial.X - Polynomial.C (α₁ * β₁)) =
        Polynomial.C β₂ * (Polynomial.X - Polynomial.C (α₂ * β₂)) := by
      have hp1 : (⁅WAlg.gen .minus 0 1, (⟨1⟩ : OmegaWMinus lam₁ α₁ β₁ h₁)⁆).toPoly =
          Polynomial.C β₁ * (Polynomial.X - Polynomial.C (α₁ * β₁)) := by
        simp [Polynomial.smul_eq_C_mul]
      have hp2 : (⁅WAlg.gen .minus 0 1, (⟨1⟩ : OmegaWMinus lam₂ α₂ β₂ h₂)⁆).toPoly =
          Polynomial.C β₂ * (Polynomial.X - Polynomial.C (α₂ * β₂)) := by
        simp [Polynomial.smul_eq_C_mul]
      rwa [hp1, hp2] at h01
    have hβ_eq : β₁ = β₂ := by
      simpa [mul_sub] using congrArg (fun p : Polynomial ℂ ↦ p.coeff 1) h01'
    exact ⟨hlam_eq, hα_eq, hβ_eq⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨LieModuleEquiv.refl⟩

/-- Non-degenerate concrete witness for `OmegaWMinus`: for `(λ, α, β) = (2, 3, 5)` and `(2, 0, 5)`,
`OmegaWMinus 2 3 5 _` is free of rank `1` over `U(cartanWMinus)`, irreducible over `WMinus`, has
nontrivial `WMinus`-action (`⁅WAlg.gen .minus 1 1, ⟨1⟩⁆ ≠ 0`), and at `α = 0` has the nontrivial
proper submodule `OmegaWMinus.tSubmodule 2 5 _` (`¬ LieModule.IsIrreducible ℂ WMinus
(OmegaWMinus 2 0 5 _)`). -/
theorem omegaWMinus_witness :
    let h2 : (2 : ℂ) ≠ 0 := by norm_num
    IsFreeRankOne WMinus WAlg.cartanWMinus (OmegaWMinus 2 3 5 h2) ∧
      LieModule.IsIrreducible ℂ WMinus (OmegaWMinus 2 3 5 h2) ∧
      ⁅WAlg.gen .minus 1 1, (⟨1⟩ : OmegaWMinus 2 3 5 h2)⁆ ≠ 0 ∧
      (OmegaWMinus.tSubmodule 2 5 h2 ≠ ⊥ ∧ OmegaWMinus.tSubmodule 2 5 h2 ≠ ⊤) ∧
      ¬ LieModule.IsIrreducible ℂ WMinus (OmegaWMinus 2 0 5 h2) := by
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  refine ⟨OmegaWMinus.isFreeRankOne, (thm_wMinus_simplicity.1 2 3 5 h2).mpr (by norm_num), ?_,
    ⟨OmegaWMinus.tSubmodule_ne_bot 2 5 h2, OmegaWMinus.tSubmodule_ne_top 2 5 h2⟩, ?_⟩
  · intro h0
    have hev := congrArg (fun v : OmegaWMinus 2 3 5 h2 ↦ v.toPoly.eval 0) h0
    simp only [OmegaWMinus.toPoly_bracket, wMinusModuleMap_gen, wMinusGenEnd_apply,
      Polynomial.natDegree_one, zero_add, Finset.sum_range_one, pow_zero, one_mul,
      binWMinus_zero_right, Nat.cast_one, mul_one, zpow_one, pow_one, Int.cast_one, add_zero,
      Polynomial.smul_eq_C_mul, OmegaWMinus.toPoly_zero, Polynomial.eval_zero, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X] at hev
    norm_num at hev
  · rw [thm_wMinus_simplicity.1]
    simp

end Papers.arxiv_2403_04213
