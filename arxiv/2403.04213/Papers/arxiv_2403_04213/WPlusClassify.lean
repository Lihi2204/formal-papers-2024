module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunguang Xia, Tianyu Ma, Xiao Dong,
   Mingjing Zhang, "Representations of non-finitely graded Lie algebras related to Virasoro
   algebra", arXiv:2403.04213 (v2), https://arxiv.org/abs/2403.04213, DOI:
   https://doi.org/10.1515/forum-2023-0320. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04213.VirClassification
public import Papers.arxiv_2403_04213.WPlusModule
public import Papers.arxiv_2403_04213.WPlusActions
import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Classification and Simplicity of Rank-One $\mathcal{W}(1)$-Modules

Formalization of Theorems 3.4, 3.5, and 3.6 from Section 3 of Chunguang Xia, Tianyu Ma, Xiao Dong,
and Mingjing Zhang, *Representations of non-finitely graded Lie algebras related to Virasoro
algebra* (`arXiv:2403.04213v2`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.«arxiv-2403.04213».thm_1`: classification of free
  $\mathcal{U}(\mathfrak{h})$-modules of rank one over $\mathcal{W}(1)$ (`\label{thm-1}`).
- `Papers.«arxiv-2403.04213».thm_w1_simplicity`: simplicity iff $\alpha \ne 0$, unique proper
  submodule $t\,\Omega_{\mathcal{W}(1)}(\lambda, 0, \beta) \cong
  \Omega_{\mathcal{W}(1)}(\lambda, 1, \beta)$, and one-dimensional trivial quotient
  (`\label{w1-simplicity}`).
- `Papers.«arxiv-2403.04213».thm_w1_iso_classification`: isomorphism criterion
  $\Omega_{\mathcal{W}(1)}(\lambda_1, \alpha_1, \beta_1) \cong
  \Omega_{\mathcal{W}(1)}(\lambda_2, \alpha_2, \beta_2)$ iff
  $(\lambda_1, \alpha_1, \beta_1) = (\lambda_2, \alpha_2, \beta_2)$
  (`\label{w1-iso-classification}`).
- `Papers.«arxiv-2403.04213».omegaWPlus_witness`: concrete non-degenerate joint-hypothesis witness.

## Source correspondence

- `main.tex`: Sections 3.1–3.2 (`L357–L584`), `\label{thm-1}`,
  `\label{w1-simplicity}`, `\label{w1-iso-classification}`.
-/

public section

namespace Papers.arxiv_2403_04213

open Module

/-! ### `thm_1`: Classification of free rank-one `U(𝔥)`-modules over `WPlus` -/

private lemma wPlus_exists_vir_model
    (M : Type*) [AddCommGroup M] [Module ℂ M]
    [LieRingModule WPlus M] [LieModule ℂ WPlus M]
    (hfree : IsFreeRankOne WPlus WAlg.cartanWPlus M) :
    ∃ (lam α : ℂ), lam ≠ 0 ∧ ∃ (φ : M ≃ₗ[ℂ] Polynomial ℂ),
      ∀ (i : ℤ) (k : ℕ),
        φ ⁅WAlg.gen .plus i 0, φ.symm (Polynomial.X ^ k)⁆ =
          Polynomial.C (lam ^ i) * (Polynomial.X - Polynomial.C ((i : ℂ) * α)) *
            (Polynomial.X - Polynomial.C (i : ℂ)) ^ k := by
  obtain ⟨φ₀, hX₀⟩ := exists_polynomial_model_of_isFreeRankOne WAlg.cartanWPlus
    (WAlg.gen .plus 0 0) WAlg.gen_zero_mem_cartanWPlus (WAlg.gen_ne_zero 0 0)
    WAlg.cartanWPlus_toSubmodule M hfree
  let : LieRingModule Vir M := LieRingModule.compLieHom M WAlg.virToWPlus
  let : LieModule ℂ Vir M := LieModule.compLieHom M WAlg.virToWPlus
  have hXVir : ∀ f : Polynomial ℂ, φ₀ ⁅Vir.gen 0, φ₀.symm f⁆ = Polynomial.X * f := fun f ↦ by
    change φ₀ ⁅WAlg.virToWPlus (Vir.gen 0), φ₀.symm f⁆ = _
    rw [WAlg.virToWPlus_gen]
    exact hX₀ f
  have hfreeVir : IsFreeRankOne Vir Vir.cartanVir M :=
    isFreeRankOne_of_polynomial_model Vir.cartanVir (Vir.gen 0) Vir.gen_zero_mem_cartanVir
      (Vir.gen_ne_zero 0) Vir.cartanVir_toSubmodule M φ₀ hXVir
  obtain ⟨lam, α, hlam, ⟨ψVir⟩⟩ := lemm_12 M hfreeVir
  let φ : M ≃ₗ[ℂ] Polynomial ℂ := ψVir.toLinearEquiv.trans OmegaVir.toPolyLinearEquiv
  refine ⟨lam, α, hlam, φ, fun i k ↦ ?_⟩
  have hgen : ⁅WAlg.gen .plus i 0, φ.symm (Polynomial.X ^ k)⁆ =
      ⁅Vir.gen i, ψVir.symm (⟨Polynomial.X ^ k⟩ : OmegaVir lam α hlam)⁆ := by
    change ⁅WAlg.gen .plus i 0, ψVir.symm (OmegaVir.ofPoly (Polynomial.X ^ k))⁆ =
      ⁅WAlg.virToWPlus (Vir.gen i), ψVir.symm ⟨Polynomial.X ^ k⟩⁆
    rw [WAlg.virToWPlus_gen]
    rfl
  rw [hgen]
  have hmap : φ ⁅Vir.gen i, ψVir.symm (⟨Polynomial.X ^ k⟩ : OmegaVir lam α hlam)⁆ =
      (ψVir ⁅Vir.gen i, ψVir.symm (⟨Polynomial.X ^ k⟩ : OmegaVir lam α hlam)⁆).toPoly := rfl
  have hlie : ψVir ⁅Vir.gen i, ψVir.symm (⟨Polynomial.X ^ k⟩ : OmegaVir lam α hlam)⁆ =
      ⁅Vir.gen i, ψVir (ψVir.symm (⟨Polynomial.X ^ k⟩ : OmegaVir lam α hlam))⁆ :=
    ψVir.map_lie'
  rw [hmap, hlie, ψVir.apply_symm_apply, OmegaVir.toPoly_bracket_gen_X_pow]

private lemma wPlusBetaFactor_eq_action_on_one (α β : ℂ) (i : ℤ) {m s : ℕ} (hs : s ≤ m) :
    (if m - s = 0 then (Polynomial.X - Polynomial.C ((i : ℂ) * α))
      else Polynomial.C (β ^ (m - s - 1)) *
        (Polynomial.C (((m - s : ℕ) : ℂ) * α - (i : ℂ) * α * β) +
          Polynomial.C β * Polynomial.X)) =
      wPlusBetaFactor α β i m s := by
  by_cases hsm : s = m
  · subst hsm
    simp [wPlusBetaFactor_self]
  · have hne : m - s ≠ 0 := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), wPlusBetaFactor_of_ne α β i hsm]

/-- Any free $\mathcal{U}(\mathfrak{h})$-module of rank one over $\mathcal{W}(1)$ is isomorphic
to $\Omega_{\mathcal{W}(1)}(\lambda, \alpha, \beta)$ for some $\lambda \in \mathbb{C}^*$ and
$\alpha, \beta \in \mathbb{C}$. -/
theorem thm_1
    (M : Type*) [AddCommGroup M] [Module ℂ M]
    [LieRingModule WPlus M] [LieModule ℂ WPlus M]
    (hfree : IsFreeRankOne WPlus WAlg.cartanWPlus M) :
    ∃ (lam α β : ℂ) (hlam : lam ≠ 0),
      Nonempty (M ≃ₗ⁅ℂ,WPlus⁆ OmegaWPlus lam α β hlam) := by
  obtain ⟨lam, α, hlam, φ, hVir⟩ := wPlus_exists_vir_model M hfree
  obtain ⟨β, h1⟩ := lemma_w1_action_on_1 M φ lam α hlam hVir
  have hgen_pow : ∀ (i : ℤ) (m k : ℕ),
      φ ⁅WAlg.gen .plus i m, φ.symm (Polynomial.X ^ k)⁆ =
        (⁅WAlg.gen .plus i m, (⟨Polynomial.X ^ k⟩ : OmegaWPlus lam α β hlam)⁆).toPoly := by
    intro i m k
    rw [lemma_w1_action_on_tk M φ lam α hVir i m k, OmegaWPlus.toPoly_bracket_gen_X_pow]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Finset.mem_range] at hs
    have hsm : s ≤ m := by omega
    rw [h1 i (m - s), wPlusBetaFactor_eq_action_on_one α β i hsm]
    congr 2
    ring
  have hgen : ∀ (i : ℤ) (m : ℕ) (f : Polynomial ℂ),
      φ ⁅WAlg.gen .plus i m, φ.symm f⁆ =
        (⁅WAlg.gen .plus i m, (⟨f⟩ : OmegaWPlus lam α β hlam)⁆).toPoly := by
    intro i m f
    induction f using Polynomial.induction_on' with
    | add p q hp hq =>
      have hadd : (⟨p + q⟩ : OmegaWPlus lam α β hlam) = ⟨p⟩ + ⟨q⟩ := rfl
      rw [map_add, lie_add, map_add, hp, hq, hadd, lie_add, OmegaWPlus.toPoly_add]
    | monomial k c =>
      have hm : Polynomial.monomial k c = c • Polynomial.X ^ k := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.smul_eq_C_mul]
      have hsm : (⟨c • Polynomial.X ^ k⟩ : OmegaWPlus lam α β hlam) = c • ⟨Polynomial.X ^ k⟩ :=
        rfl
      rw [hm, map_smul, lie_smul, map_smul, hgen_pow i m k, hsm, lie_smul,
        OmegaWPlus.toPoly_smul]
  let eqLin : M ≃ₗ[ℂ] OmegaWPlus lam α β hlam :=
    φ.trans (OmegaWPlus.toPolyLinearEquiv (lam := lam) (α := α) (β := β) (hlam := hlam)).symm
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
  have hx : x = Finsupp.linearCombination ℂ (WAlg.basis .plus) ((WAlg.basis .plus).repr x) :=
    ((WAlg.basis .plus).linearCombination_repr x).symm
  rw [hx]
  induction ((WAlg.basis .plus).repr x) using Finsupp.induction_linear with
  | zero => simp [zero_lie]
  | add a b ha hb =>
    simp only [map_add, add_lie]
    rw [ha, hb]
  | single p c =>
    rcases p with ⟨i, m⟩
    simp only [Finsupp.linearCombination_single, WAlg.basis_apply, smul_lie, map_smul]
    congr 1
    apply OmegaWPlus.ext
    change φ ⁅WAlg.gen .plus i m, u⁆ =
      (⁅WAlg.gen .plus i m, (⟨φ u⟩ : OmegaWPlus lam α β hlam)⁆).toPoly
    conv_lhs => rw [hu, hgen i m (φ u)]

/-! ### `thm_w1_simplicity`: Simplicity and unique submodule of `OmegaWPlus` -/

private lemma wPlus_virToWPlus_action_toPoly {lam α β : ℂ} {hlam : lam ≠ 0}
    (x : Vir) (w : OmegaVir lam α hlam) :
    (⁅WAlg.virToWPlus x, (⟨w.toPoly⟩ : OmegaWPlus lam α β hlam)⁆).toPoly = (⁅x, w⁆).toPoly := by
  have hx : x = Finsupp.linearCombination ℂ Vir.basis (Vir.basis.repr x) :=
    (Vir.basis.linearCombination_repr x).symm
  rw [hx]
  induction (Vir.basis.repr x) using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add, add_lie, OmegaWPlus.toPoly_add, OmegaVir.toPoly_add, ha, hb]
  | single i c =>
    simp only [Finsupp.linearCombination_single, Vir.basis_apply, map_smul, smul_lie,
      OmegaWPlus.toPoly_smul, OmegaVir.toPoly_smul, WAlg.virToWPlus_gen]
    congr 1
    rw [OmegaWPlus.toPoly_bracket_gen, wPlusGenEnd_zero, OmegaVir.toPoly_bracket_gen,
      virGenEnd_apply]

private def wPlusSubmoduleToVir {lam α β : ℂ} {hlam : lam ≠ 0}
    (S : LieSubmodule ℂ WPlus (OmegaWPlus lam α β hlam)) :
    LieSubmodule ℂ Vir (OmegaVir lam α hlam) where
  carrier := {w : OmegaVir lam α hlam | (⟨w.toPoly⟩ : OmegaWPlus lam α β hlam) ∈ S}
  add_mem' {x y} hx hy := S.add_mem hx hy
  zero_mem' := S.zero_mem
  smul_mem' c {x} hx := S.smul_mem c hx
  lie_mem {x w} hw := by
    change (⟨(⁅x, w⁆).toPoly⟩ : OmegaWPlus lam α β hlam) ∈ S
    have heq : (⟨(⁅x, w⁆).toPoly⟩ : OmegaWPlus lam α β hlam) =
        ⁅WAlg.virToWPlus x, (⟨w.toPoly⟩ : OmegaWPlus lam α β hlam)⁆ :=
      OmegaWPlus.ext (wPlus_virToWPlus_action_toPoly x w).symm
    rw [heq]
    exact S.lie_mem hw

private lemma wPlusSubmoduleToVir_ne_bot {lam α β : ℂ} {hlam : lam ≠ 0}
    {S : LieSubmodule ℂ WPlus (OmegaWPlus lam α β hlam)} (hS : S ≠ ⊥) :
    wPlusSubmoduleToVir S ≠ ⊥ := by
  intro hbot
  apply hS
  rw [eq_bot_iff]
  intro v hv
  have hmem : (⟨v.toPoly⟩ : OmegaVir lam α hlam) ∈ wPlusSubmoduleToVir S := hv
  rw [hbot, LieSubmodule.mem_bot] at hmem
  have hv0 : v.toPoly = 0 := congrArg (fun w : OmegaVir lam α hlam ↦ w.toPoly) hmem
  exact OmegaWPlus.ext hv0

private lemma wPlusSubmoduleToVir_ne_top {lam α β : ℂ} {hlam : lam ≠ 0}
    {S : LieSubmodule ℂ WPlus (OmegaWPlus lam α β hlam)} (hS : S ≠ ⊤) :
    wPlusSubmoduleToVir S ≠ ⊤ := by
  intro htop
  apply hS
  rw [eq_top_iff]
  intro v _
  have hmem : (⟨v.toPoly⟩ : OmegaVir lam α hlam) ∈ wPlusSubmoduleToVir S := by
    rw [htop]; trivial
  exact hmem

private lemma omegaWPlus_irreducible_of_ne_zero (lam α β : ℂ) (hlam : lam ≠ 0) (hα : α ≠ 0) :
    LieModule.IsIrreducible ℂ WPlus (OmegaWPlus lam α β hlam) := by
  apply LieModule.IsIrreducible.mk
  intro S hSbot
  have hSVir_bot : wPlusSubmoduleToVir S ≠ ⊥ := wPlusSubmoduleToVir_ne_bot hSbot
  have hirr : LieModule.IsIrreducible ℂ Vir (OmegaVir lam α hlam) :=
    (lemm_13.1 lam α hlam).mpr hα
  have hSVir_top : wPlusSubmoduleToVir S = ⊤ :=
    (IsSimpleOrder.eq_bot_or_eq_top (wPlusSubmoduleToVir S)).resolve_left hSVir_bot
  rw [eq_top_iff]
  intro v _
  have hmem : (⟨v.toPoly⟩ : OmegaVir lam α hlam) ∈ wPlusSubmoduleToVir S := by
    rw [hSVir_top]; trivial
  exact hmem

private lemma omegaWPlus_unique_submodule_zero (lam β : ℂ) (hlam : lam ≠ 0) :
    ∃! N : LieSubmodule ℂ WPlus (OmegaWPlus lam 0 β hlam), N ≠ ⊥ ∧ N ≠ ⊤ := by
  let N0 := OmegaWPlus.tSubmodule lam β hlam
  refine ⟨N0, ⟨OmegaWPlus.tSubmodule_ne_bot lam β hlam,
    OmegaWPlus.tSubmodule_ne_top lam β hlam⟩, ?_⟩
  intro S ⟨hSbot, hStop⟩
  have hSVir_bot : wPlusSubmoduleToVir S ≠ ⊥ := wPlusSubmoduleToVir_ne_bot hSbot
  have hSVir_top : wPlusSubmoduleToVir S ≠ ⊤ := wPlusSubmoduleToVir_ne_top hStop
  have hNVir_bot : wPlusSubmoduleToVir N0 ≠ ⊥ :=
    wPlusSubmoduleToVir_ne_bot (OmegaWPlus.tSubmodule_ne_bot lam β hlam)
  have hNVir_top : wPlusSubmoduleToVir N0 ≠ ⊤ :=
    wPlusSubmoduleToVir_ne_top (OmegaWPlus.tSubmodule_ne_top lam β hlam)
  obtain ⟨U, _, huniq⟩ := lemm_13.2.1 lam hlam
  have hSU := huniq (wPlusSubmoduleToVir S) ⟨hSVir_bot, hSVir_top⟩
  have hNU := huniq (wPlusSubmoduleToVir N0) ⟨hNVir_bot, hNVir_top⟩
  have hSN : wPlusSubmoduleToVir S = wPlusSubmoduleToVir N0 := hSU.trans hNU.symm
  ext v
  exact SetLike.ext_iff.mp hSN (⟨v.toPoly⟩ : OmegaVir lam 0 hlam)

private lemma wPlusBetaFactor_zero_eq (β : ℂ) (i : ℤ) {m s : ℕ} (hs : s ≤ m) :
    wPlusBetaFactor 0 β i m s = Polynomial.C (β ^ (m - s)) * Polynomial.X := by
  by_cases hsm : s = m
  · subst hsm
    simp [wPlusBetaFactor_self]
  · have hpos : m - s = (m - s - 1) + 1 := by omega
    have hpow : β ^ (m - s) = β ^ (m - s - 1) * β := by
      conv_lhs => rw [hpos, pow_succ]
    rw [wPlusBetaFactor_of_ne 0 β i hsm, hpow]
    simp only [mul_zero, sub_zero, zero_mul, map_zero, zero_add, map_mul]
    ring

private lemma wPlusBetaFactor_one_eq (β : ℂ) (i : ℤ) {m s : ℕ} (hs : s ≤ m) :
    wPlusBetaFactor 1 β i m s =
      Polynomial.C (β ^ (m - s)) * (Polynomial.X - Polynomial.C (i : ℂ)) +
        Polynomial.C (((m - s : ℕ) : ℂ) * β ^ (m - s - 1)) := by
  by_cases hsm : s = m
  · subst hsm
    simp [wPlusBetaFactor_self]
  · have hpos : m - s = (m - s - 1) + 1 := by omega
    have hpow : β ^ (m - s) = β ^ (m - s - 1) * β := by
      conv_lhs => rw [hpos, pow_succ]
    rw [wPlusBetaFactor_of_ne 1 β i hsm, hpow]
    simp only [mul_one, map_mul, map_sub]
    ring

private lemma choose_succ_mul_sub (m s : ℕ) :
    ((s + 1).factorial : ℂ) * (m.choose (s + 1) : ℂ) =
      (s.factorial : ℂ) * (m.choose s : ℂ) * ((m - s : ℕ) : ℂ) := by
  have hnat : (s + 1).factorial * m.choose (s + 1) = s.factorial * m.choose s * (m - s) := by
    calc (s + 1).factorial * m.choose (s + 1)
        = s.factorial * (s + 1) * m.choose (s + 1) := by rw [Nat.factorial_succ]; ring
      _ = s.factorial * (m.choose (s + 1) * (s + 1)) := by ring
      _ = s.factorial * (m.choose s * (m - s)) := by rw [Nat.choose_succ_right_eq]
      _ = s.factorial * m.choose s * (m - s) := by ring
  exact_mod_cast hnat

private lemma omegaWPlus_zero_X_mul_bracket_gen_X_pow (lam β : ℂ) (hlam : lam ≠ 0)
    (i : ℤ) (m k : ℕ) :
    (⁅WAlg.gen .plus i m,
        (⟨Polynomial.X * Polynomial.X ^ k⟩ : OmegaWPlus lam 0 β hlam)⁆).toPoly =
      Polynomial.X *
        (⁅WAlg.gen .plus i m, (⟨Polynomial.X ^ k⟩ : OmegaWPlus lam 1 β hlam)⁆).toPoly := by
  let T : ℕ → Polynomial ℂ := fun s ↦
    Polynomial.C (lam ^ i) * Polynomial.C (β ^ (m - s)) *
      (Polynomial.X - Polynomial.C (i : ℂ)) ^ (k + 1 - s)
  let A : ℕ → ℕ → ℂ := fun s j ↦ (s.factorial : ℂ) * (m.choose s : ℂ) * (j.choose s : ℂ)
  have hlhs :
      (⁅WAlg.gen .plus i m,
          (⟨Polynomial.X * Polynomial.X ^ k⟩ : OmegaWPlus lam 0 β hlam)⁆).toPoly =
        Polynomial.X * ∑ s ∈ Finset.range (min m (k + 1) + 1), A s (k + 1) • T s := by
    have hpow : (Polynomial.X : Polynomial ℂ) * (Polynomial.X : Polynomial ℂ) ^ k =
        (Polynomial.X : Polynomial ℂ) ^ (k + 1) :=
      (pow_succ' (Polynomial.X : Polynomial ℂ) k).symm
    rw [hpow, OmegaWPlus.toPoly_bracket_gen_X_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Finset.mem_range] at hs
    rw [wPlusBetaFactor_zero_eq β i (by omega : s ≤ m)]
    simp only [A, T, Polynomial.smul_eq_C_mul, map_mul]
    ring
  have hrhs_term : ∀ s ∈ Finset.range (min m k + 1),
      (s.factorial : ℂ) • (((m.choose s : ℂ) * (k.choose s : ℂ)) •
        (Polynomial.C (lam ^ i) * wPlusBetaFactor 1 β i m s *
          (Polynomial.X - Polynomial.C (i : ℂ)) ^ (k - s))) =
      A s k • T s +
        (((s + 1).factorial : ℂ) * (m.choose (s + 1) : ℂ) * (k.choose s : ℂ)) • T (s + 1) := by
    intro s hs
    rw [Finset.mem_range] at hs
    have hsm : s ≤ m := by omega
    have hsk : s ≤ k := by omega
    rw [wPlusBetaFactor_one_eq β i hsm]
    have hpow1 : (Polynomial.X - Polynomial.C (i : ℂ)) *
        (Polynomial.X - Polynomial.C (i : ℂ)) ^ (k - s) =
        (Polynomial.X - Polynomial.C (i : ℂ)) ^ (k + 1 - s) := by
      rw [← pow_succ', show k - s + 1 = k + 1 - s by omega]
    have hterm1 :
        Polynomial.C (lam ^ i) *
            (Polynomial.C (β ^ (m - s)) * (Polynomial.X - Polynomial.C (i : ℂ))) *
            (Polynomial.X - Polynomial.C (i : ℂ)) ^ (k - s) = T s := by
      dsimp [T]; rw [← hpow1]; ring
    have hterm2 :
        (s.factorial : ℂ) • (((m.choose s : ℂ) * (k.choose s : ℂ)) •
          (Polynomial.C (lam ^ i) * Polynomial.C (((m - s : ℕ) : ℂ) * β ^ (m - s - 1)) *
            (Polynomial.X - Polynomial.C (i : ℂ)) ^ (k - s))) =
        (((s + 1).factorial : ℂ) * (m.choose (s + 1) : ℂ) * (k.choose s : ℂ)) • T (s + 1) := by
      by_cases hlt : s < m
      · have hm1 : m - s - 1 = m - (s + 1) := by omega
        have hk1 : k - s = k + 1 - (s + 1) := by omega
        dsimp [T]
        rw [hm1, hk1]
        simp only [Polynomial.smul_eq_C_mul, map_mul]
        have hch := congrArg Polynomial.C (choose_succ_mul_sub m s)
        simp only [map_mul] at hch
        calc
          Polynomial.C (s.factorial : ℂ) *
              (Polynomial.C (m.choose s : ℂ) * Polynomial.C (k.choose s : ℂ) *
                (Polynomial.C (lam ^ i) *
                  (Polynomial.C ((m - s : ℕ) : ℂ) * Polynomial.C (β ^ (m - (s + 1)))) *
                  (Polynomial.X - Polynomial.C (i : ℂ)) ^ (k + 1 - (s + 1))))
              = (Polynomial.C (s.factorial : ℂ) * Polynomial.C (m.choose s : ℂ) *
                  Polynomial.C ((m - s : ℕ) : ℂ)) * Polynomial.C (k.choose s : ℂ) *
                  (Polynomial.C (lam ^ i) * Polynomial.C (β ^ (m - (s + 1))) *
                    (Polynomial.X - Polynomial.C (i : ℂ)) ^ (k + 1 - (s + 1))) := by ring
          _ = _ := by rw [← hch]
      · have hsm_eq : s = m := by omega
        subst hsm_eq; simp
    have hsplit :
        (s.factorial : ℂ) • (((m.choose s : ℂ) * (k.choose s : ℂ)) •
          (Polynomial.C (lam ^ i) *
            (Polynomial.C (β ^ (m - s)) * (Polynomial.X - Polynomial.C (i : ℂ)) +
              Polynomial.C (((m - s : ℕ) : ℂ) * β ^ (m - s - 1))) *
            (Polynomial.X - Polynomial.C (i : ℂ)) ^ (k - s))) =
          (s.factorial : ℂ) • (((m.choose s : ℂ) * (k.choose s : ℂ)) •
            (Polynomial.C (lam ^ i) *
              (Polynomial.C (β ^ (m - s)) * (Polynomial.X - Polynomial.C (i : ℂ))) *
              (Polynomial.X - Polynomial.C (i : ℂ)) ^ (k - s))) +
          (s.factorial : ℂ) • (((m.choose s : ℂ) * (k.choose s : ℂ)) •
            (Polynomial.C (lam ^ i) * Polynomial.C (((m - s : ℕ) : ℂ) * β ^ (m - s - 1)) *
              (Polynomial.X - Polynomial.C (i : ℂ)) ^ (k - s))) := by
      simp only [mul_add, add_mul, smul_add]
    rw [hsplit, hterm1, hterm2, smul_smul]
    dsimp [A]
    rw [← mul_assoc]
  have hrhs_sum :
      (∑ s ∈ Finset.range (min m k + 1),
        (s.factorial : ℂ) • (((m.choose s : ℂ) * (k.choose s : ℂ)) •
          (Polynomial.C (lam ^ i) * wPlusBetaFactor 1 β i m s *
            (Polynomial.X - Polynomial.C (i : ℂ)) ^ (k - s)))) =
      ∑ s ∈ Finset.range (min m (k + 1) + 1), A s (k + 1) • T s := by
    rw [Finset.sum_congr rfl hrhs_term, Finset.sum_add_distrib]
    have hcomb : ∀ s : ℕ,
        A (s + 1) k • T (s + 1) +
          (((s + 1).factorial : ℂ) * (m.choose (s + 1) : ℂ) * (k.choose s : ℂ)) • T (s + 1) =
        A (s + 1) (k + 1) • T (s + 1) := by
      intro s
      rw [← add_smul]
      congr 1
      have hch : (k.choose (s + 1) : ℂ) + (k.choose s : ℂ) = ((k + 1).choose (s + 1) : ℂ) := by
        exact_mod_cast (add_comm (k.choose s) (k.choose (s + 1)) ▸
          (Nat.choose_succ_succ' k s).symm)
      dsimp [A]
      calc
        ((s + 1).factorial : ℂ) * (m.choose (s + 1) : ℂ) * (k.choose (s + 1) : ℂ) +
            ((s + 1).factorial : ℂ) * (m.choose (s + 1) : ℂ) * (k.choose s : ℂ)
            = ((s + 1).factorial : ℂ) * (m.choose (s + 1) : ℂ) *
                ((k.choose (s + 1) : ℂ) + (k.choose s : ℂ)) := by ring
        _ = _ := by rw [hch]
    have hmain : ∀ N : ℕ,
        (∑ s ∈ Finset.range N, A (s + 1) k • T (s + 1)) +
          ∑ s ∈ Finset.range N,
            (((s + 1).factorial : ℂ) * (m.choose (s + 1) : ℂ) * (k.choose s : ℂ)) • T (s + 1) =
          ∑ s ∈ Finset.range N, A (s + 1) (k + 1) • T (s + 1) := fun N ↦ by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ hcomb s
    have h0 : A 0 k • T 0 = A 0 (k + 1) • T 0 := by simp [A]
    by_cases hmk : m ≤ k
    · rw [min_eq_left hmk, min_eq_left (by omega : m ≤ k + 1)]
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      have hm_zero : (((m + 1).factorial : ℂ) * (m.choose (m + 1) : ℂ) *
          (k.choose m : ℂ)) • T (m + 1) = 0 := by simp
      conv_rhs => rw [Finset.sum_range_succ']
      rw [hm_zero, add_zero, ← hmain m, h0]
      abel
    · have hkm : k < m := by omega
      rw [min_eq_right (by omega : k ≤ m), min_eq_right (by omega : k + 1 ≤ m)]
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      have htop :
          (((k + 1).factorial : ℂ) * (m.choose (k + 1) : ℂ) * (k.choose k : ℂ)) • T (k + 1) =
            A (k + 1) (k + 1) • T (k + 1) := by simp [A]
      conv_rhs => rw [Finset.sum_range_succ, Finset.sum_range_succ']
      rw [htop, ← hmain k, h0]
      abel
  rw [hlhs, OmegaWPlus.toPoly_bracket_gen_X_pow, hrhs_sum]

private lemma omegaWPlus_zero_sub_iso_one (lam β : ℂ) (hlam : lam ≠ 0) :
    let N := OmegaWPlus.tSubmodule lam β hlam
    Nonempty (N ≃ₗ⁅ℂ,WPlus⁆ OmegaWPlus lam 1 β hlam) ∧
      Module.rank ℂ (OmegaWPlus lam 0 β hlam ⧸ N) = 1 ∧
      LieModule.IsTrivial WPlus (OmegaWPlus lam 0 β hlam ⧸ N) := by
  intro N
  have hmem : ∀ f : Polynomial ℂ,
      (⟨Polynomial.X * f⟩ : OmegaWPlus lam 0 β hlam) ∈ N := fun f ↦
    OmegaWPlus.mem_tSubmodule_iff.mpr (dvd_mul_right _ _)
  let eInv : OmegaWPlus lam 1 β hlam ≃ₗ[ℂ] N :=
    { toFun := fun w ↦ ⟨⟨Polynomial.X * w.toPoly⟩, hmem w.toPoly⟩
      invFun := fun v ↦ ⟨v.1.toPoly.divX⟩
      left_inv := fun w ↦ by
        apply OmegaWPlus.ext
        change (Polynomial.X * w.toPoly).divX = w.toPoly
        have hm := Polynomial.divX_mul_X_add (Polynomial.X * w.toPoly)
        have hc0 : (Polynomial.X * w.toPoly).coeff 0 = 0 := Polynomial.coeff_X_mul_zero _
        rw [hc0, map_zero, add_zero] at hm
        have hm' : Polynomial.X * (Polynomial.X * w.toPoly).divX = Polynomial.X * w.toPoly := by
          rw [mul_comm Polynomial.X]
          exact hm
        exact mul_left_cancel₀ Polynomial.X_ne_zero hm'
      right_inv := fun v ↦ by
        apply Subtype.ext
        apply OmegaWPlus.ext
        change Polynomial.X * v.1.toPoly.divX = v.1.toPoly
        have hm := Polynomial.divX_mul_X_add v.1.toPoly
        have hc0 : v.1.toPoly.coeff 0 = 0 :=
          Polynomial.X_dvd_iff.mp (OmegaWPlus.mem_tSubmodule_iff.mp v.2)
        rw [hc0, map_zero, add_zero, mul_comm v.1.toPoly.divX Polynomial.X] at hm
        exact hm
      map_add' := fun x y ↦ by
        apply Subtype.ext; apply OmegaWPlus.ext; simp [mul_add]
      map_smul' := fun c x ↦ by
        apply Subtype.ext; apply OmegaWPlus.ext
        change Polynomial.X * (c • x).toPoly = (c • (⟨⟨Polynomial.X * x.toPoly⟩,
          hmem x.toPoly⟩ : N)).1.toPoly
        rw [OmegaWPlus.toPoly_smul, LieSubmodule.coe_smul, OmegaWPlus.toPoly_smul,
          Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul]
        ring }
  have hgen_poly : ∀ (i : ℤ) (m : ℕ) (f : Polynomial ℂ),
      (⁅WAlg.gen .plus i m, (⟨Polynomial.X * f⟩ : OmegaWPlus lam 0 β hlam)⁆).toPoly =
        Polynomial.X * (⁅WAlg.gen .plus i m, (⟨f⟩ : OmegaWPlus lam 1 β hlam)⁆).toPoly := by
    intro i m f
    induction f using Polynomial.induction_on' with
    | add p q hp hq =>
      have hl : (⟨Polynomial.X * (p + q)⟩ : OmegaWPlus lam 0 β hlam) =
          ⟨Polynomial.X * p⟩ + ⟨Polynomial.X * q⟩ := by
        apply OmegaWPlus.ext; simp [mul_add]
      have hr : (⟨p + q⟩ : OmegaWPlus lam 1 β hlam) = ⟨p⟩ + ⟨q⟩ := rfl
      rw [hl, hr, lie_add, lie_add, OmegaWPlus.toPoly_add, OmegaWPlus.toPoly_add, hp, hq, mul_add]
    | monomial k c =>
      have hl : (⟨Polynomial.X * Polynomial.monomial k c⟩ : OmegaWPlus lam 0 β hlam) =
          c • ⟨Polynomial.X * Polynomial.X ^ k⟩ := by
        apply OmegaWPlus.ext
        rw [OmegaWPlus.toPoly_smul, ← Polynomial.C_mul_X_pow_eq_monomial,
          Polynomial.smul_eq_C_mul]
        ring
      have hr : (⟨Polynomial.monomial k c⟩ : OmegaWPlus lam 1 β hlam) =
          c • ⟨Polynomial.X ^ k⟩ := by
        apply OmegaWPlus.ext
        rw [OmegaWPlus.toPoly_smul, ← Polynomial.C_mul_X_pow_eq_monomial,
          Polynomial.smul_eq_C_mul]
      rw [hl, hr, lie_smul, lie_smul, OmegaWPlus.toPoly_smul, OmegaWPlus.toPoly_smul,
        omegaWPlus_zero_X_mul_bracket_gen_X_pow lam β hlam i m k, Polynomial.smul_eq_C_mul,
        Polynomial.smul_eq_C_mul]
      ring
  have heIso : N ≃ₗ⁅ℂ,WPlus⁆ OmegaWPlus lam 1 β hlam :=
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
        have hx : x = Finsupp.linearCombination ℂ (WAlg.basis .plus) ((WAlg.basis .plus).repr x) :=
          ((WAlg.basis .plus).linearCombination_repr x).symm
        rw [hx]
        induction ((WAlg.basis .plus).repr x) using Finsupp.induction_linear with
        | zero => simp [zero_lie]
        | add a b ha hb =>
          simp only [map_add, add_lie]
          rw [ha, hb]
        | single p c =>
          rcases p with ⟨i, m⟩
          simp only [Finsupp.linearCombination_single, WAlg.basis_apply, smul_lie, map_smul]
          congr 1
          apply Subtype.ext
          apply OmegaWPlus.ext
          change (⁅WAlg.gen .plus i m, (eInv w : OmegaWPlus lam 0 β hlam)⁆).toPoly =
            Polynomial.X * (⁅WAlg.gen .plus i m, w⁆).toPoly
          have he : (eInv w : OmegaWPlus lam 0 β hlam) = ⟨Polynomial.X * w.toPoly⟩ := rfl
          have hw : w = ⟨w.toPoly⟩ := rfl
          rw [he, hgen_poly i m w.toPoly, ← hw] }
  refine ⟨⟨heIso⟩, ?_, ?_⟩
  · let eval0 : OmegaWPlus lam 0 β hlam →ₗ[ℂ] ℂ :=
      { toFun := fun v ↦ v.toPoly.coeff 0
        map_add' := fun u v ↦ by simp
        map_smul' := fun c v ↦ by simp [Polynomial.smul_eq_C_mul] }
    have hker : LinearMap.ker eval0 = (N : Submodule ℂ (OmegaWPlus lam 0 β hlam)) := by
      ext v
      change v.toPoly.coeff 0 = 0 ↔ v ∈ OmegaWPlus.tSubmodule lam β hlam
      rw [OmegaWPlus.mem_tSubmodule_iff]
      exact Polynomial.X_dvd_iff.symm
    have hsurj : Function.Surjective eval0 := fun c ↦
      ⟨⟨Polynomial.C c⟩, Polynomial.coeff_C_zero⟩
    have hquot : (OmegaWPlus lam 0 β hlam ⧸ N) ≃ₗ[ℂ] ℂ :=
      (Submodule.quotEquivOfEq _ _ hker.symm).trans
        (LinearMap.quotKerEquivOfSurjective eval0 hsurj)
    rw [hquot.rank_eq]
    exact CommSemiring.rank_self ℂ
  · constructor
    intro x q
    induction q using Quotient.inductionOn' with
    | h v =>
      rw [LieSubmodule.Quotient.is_quotient_mk]
      exact LieSubmodule.Quotient.mk_eq_zero'.mpr (OmegaWPlus.lie_mem_tSubmodule x v)

/-- Simplicity criterion ($\alpha \ne 0$), unique proper submodule
$t\,\Omega_{\mathcal{W}(1)}(\lambda, 0, \beta) \cong \Omega_{\mathcal{W}(1)}(\lambda, 1, \beta)$,
and one-dimensional trivial quotient for $\Omega_{\mathcal{W}(1)}(\lambda, \alpha, \beta)$. -/
theorem thm_w1_simplicity :
    (∀ (lam α β : ℂ) (hlam : lam ≠ 0),
      LieModule.IsIrreducible ℂ WPlus (OmegaWPlus lam α β hlam) ↔ α ≠ 0) ∧
    (∀ (lam β : ℂ) (hlam : lam ≠ 0),
      ∃! N : LieSubmodule ℂ WPlus (OmegaWPlus lam 0 β hlam), N ≠ ⊥ ∧ N ≠ ⊤) ∧
    (∀ (lam β : ℂ) (hlam : lam ≠ 0),
      let N := OmegaWPlus.tSubmodule lam β hlam
      Nonempty (N ≃ₗ⁅ℂ,WPlus⁆ OmegaWPlus lam 1 β hlam) ∧
        Module.rank ℂ (OmegaWPlus lam 0 β hlam ⧸ N) = 1 ∧
        LieModule.IsTrivial WPlus (OmegaWPlus lam 0 β hlam ⧸ N)) := by
  refine ⟨fun lam α β hlam ↦ ⟨fun hirr h0 ↦ ?_, omegaWPlus_irreducible_of_ne_zero lam α β hlam⟩,
    omegaWPlus_unique_submodule_zero, fun lam β hlam ↦ omegaWPlus_zero_sub_iso_one lam β hlam⟩
  subst h0
  obtain ⟨N, ⟨hbot, htop⟩, _⟩ := omegaWPlus_unique_submodule_zero lam β hlam
  rcases IsSimpleOrder.eq_bot_or_eq_top N with rfl | rfl
  · exact hbot rfl
  · exact htop rfl

/-! ### `thm_w1_iso_classification`: Isomorphism classification of `OmegaWPlus` -/

/-- Two modules $\Omega_{\mathcal{W}(1)}(\lambda_1, \alpha_1, \beta_1)$ and
$\Omega_{\mathcal{W}(1)}(\lambda_2, \alpha_2, \beta_2)$ are isomorphic if and only if
$\lambda_1 = \lambda_2$, $\alpha_1 = \alpha_2$, and $\beta_1 = \beta_2$. -/
theorem thm_w1_iso_classification
    (lam₁ α₁ β₁ lam₂ α₂ β₂ : ℂ) (h₁ : lam₁ ≠ 0) (h₂ : lam₂ ≠ 0) :
    Nonempty (OmegaWPlus lam₁ α₁ β₁ h₁ ≃ₗ⁅ℂ,WPlus⁆ OmegaWPlus lam₂ α₂ β₂ h₂) ↔
      lam₁ = lam₂ ∧ α₁ = α₂ ∧ β₁ = β₂ := by
  constructor
  · rintro ⟨ψ⟩
    let u := MvPolynomial.uniqueAlgEquiv ℂ Unit
    let e₁ : OmegaWPlus lam₁ α₁ β₁ h₁ ≃ₗ[ℂ] MvPolynomial Unit ℂ :=
      OmegaWPlus.toPolyLinearEquiv.trans u.symm.toLinearEquiv
    let e₂ : OmegaWPlus lam₂ α₂ β₂ h₂ ≃ₗ[ℂ] MvPolynomial Unit ℂ :=
      OmegaWPlus.toPolyLinearEquiv.trans u.symm.toLinearEquiv
    have hXu : u.symm Polynomial.X = MvPolynomial.X () := by
      apply u.injective; simp [u]
    have he₁ : ∀ (k : Unit) (x : OmegaWPlus lam₁ α₁ β₁ h₁),
        e₁ ⁅WAlg.gen .plus 0 0, x⁆ = MvPolynomial.X k * e₁ x := fun k x ↦ by
      cases k
      have h0 : (⁅WAlg.gen .plus 0 0, x⁆).toPoly = Polynomial.X * x.toPoly := by
        rw [OmegaWPlus.toPoly_bracket_gen_zero_apply]; simp
      change u.symm (⁅WAlg.gen .plus 0 0, x⁆).toPoly = MvPolynomial.X () * u.symm x.toPoly
      rw [h0, map_mul, hXu]
    have he₂ : ∀ (k : Unit) (x : OmegaWPlus lam₂ α₂ β₂ h₂),
        e₂ ⁅WAlg.gen .plus 0 0, x⁆ = MvPolynomial.X k * e₂ x := fun k x ↦ by
      cases k
      have h0 : (⁅WAlg.gen .plus 0 0, x⁆).toPoly = Polynomial.X * x.toPoly := by
        rw [OmegaWPlus.toPoly_bracket_gen_zero_apply]; simp
      change u.symm (⁅WAlg.gen .plus 0 0, x⁆).toPoly = MvPolynomial.X () * u.symm x.toPoly
      rw [h0, map_mul, hXu]
    obtain ⟨c, -, hc⟩ := LieModule.exists_units_eq_smul_of_lieModuleEquiv he₁ he₂ ψ
    have hpoly : ∀ p : Polynomial ℂ,
        (ψ (⟨p⟩ : OmegaWPlus lam₁ α₁ β₁ h₁)).toPoly = (c : ℂ) • p := fun p ↦ by
      have hcp := hc (u.symm p)
      have hsym : e₁.symm (u.symm p) = (⟨p⟩ : OmegaWPlus lam₁ α₁ β₁ h₁) := by
        change OmegaWPlus.ofPoly (u (u.symm p)) = ⟨p⟩
        rw [u.apply_symm_apply]; rfl
      rw [hsym] at hcp
      change u.symm (ψ ⟨p⟩).toPoly = (c : ℂ) • u.symm p at hcp
      rw [← map_smul] at hcp
      exact u.symm.injective hcp
    have hpsi1 : ψ (⟨1⟩ : OmegaWPlus lam₁ α₁ β₁ h₁) =
        (c : ℂ) • (⟨1⟩ : OmegaWPlus lam₂ α₂ β₂ h₂) := by
      apply OmegaWPlus.ext
      rw [hpoly 1, OmegaWPlus.toPoly_smul]
    have hgen_one : ∀ (i : ℤ) (m : ℕ),
        (⁅WAlg.gen .plus i m, (⟨1⟩ : OmegaWPlus lam₁ α₁ β₁ h₁)⁆).toPoly =
          (⁅WAlg.gen .plus i m, (⟨1⟩ : OmegaWPlus lam₂ α₂ β₂ h₂)⁆).toPoly := by
      intro i m
      have hlie := congrArg OmegaWPlus.toPoly
        (ψ.map_lie' (x := WAlg.gen .plus i m) (m := (⟨1⟩ : OmegaWPlus lam₁ α₁ β₁ h₁)))
      have hbr1 : ⁅WAlg.gen .plus i m, (⟨1⟩ : OmegaWPlus lam₁ α₁ β₁ h₁)⁆ =
          ⟨(⁅WAlg.gen .plus i m, (⟨1⟩ : OmegaWPlus lam₁ α₁ β₁ h₁)⁆).toPoly⟩ := rfl
      change (ψ ⁅WAlg.gen .plus i m, (⟨1⟩ : OmegaWPlus lam₁ α₁ β₁ h₁)⁆).toPoly =
        (⁅WAlg.gen .plus i m, ψ (⟨1⟩ : OmegaWPlus lam₁ α₁ β₁ h₁)⁆).toPoly at hlie
      rw [hbr1, hpoly, hpsi1, lie_smul, OmegaWPlus.toPoly_smul, Polynomial.smul_eq_C_mul,
        Polynomial.smul_eq_C_mul] at hlie
      exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr c.ne_zero) hlie
    have h10 := hgen_one 1 0
    have h10' : Polynomial.C lam₁ * (Polynomial.X - Polynomial.C α₁) =
        Polynomial.C lam₂ * (Polynomial.X - Polynomial.C α₂) := by
      have hp1 := OmegaWPlus.toPoly_bracket_gen_zero (lam := lam₁) (α := α₁) (β := β₁)
        (hlam := h₁) 1 0
      have hp2 := OmegaWPlus.toPoly_bracket_gen_zero (lam := lam₂) (α := α₂) (β := β₂)
        (hlam := h₂) 1 0
      simp only [pow_zero, mul_one, zpow_one, Int.cast_one, one_mul] at hp1 hp2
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
    have h01' : Polynomial.C α₁ + Polynomial.C β₁ * Polynomial.X =
        Polynomial.C α₂ + Polynomial.C β₂ * Polynomial.X := by
      have hp1 := OmegaWPlus.toPoly_bracket_gen_one (lam := lam₁) (α := α₁) (β := β₁)
        (hlam := h₁) 0 0
      have hp2 := OmegaWPlus.toPoly_bracket_gen_one (lam := lam₂) (α := α₂) (β := β₂)
        (hlam := h₂) 0 0
      simp only [pow_zero, ↓reduceIte, zpow_zero, map_one, one_mul, Int.cast_zero, zero_mul,
        sub_zero] at hp1 hp2
      rwa [hp1, hp2] at h01
    have hβ_eq : β₁ = β₂ := by
      simpa using congrArg (fun p : Polynomial ℂ ↦ p.coeff 1) h01'
    exact ⟨hlam_eq, hα_eq, hβ_eq⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨LieModuleEquiv.refl⟩

/-- Non-degenerate concrete witness for `OmegaWPlus`: for `(λ, α, β) = (2, 3, 5)` and
`(2, 0, 5)`, `OmegaWPlus 2 3 5 _` is free of rank `1` over `U(cartanWPlus)`, irreducible over
`WPlus`, has nontrivial `WPlus`-action (`⁅WAlg.gen .plus 1 1, ⟨1⟩⁆ ≠ 0`), and at `α = 0` has
the nontrivial proper submodule `OmegaWPlus.tSubmodule 2 5 _`
(`¬ LieModule.IsIrreducible ℂ WPlus (OmegaWPlus 2 0 5 _)`). -/
theorem omegaWPlus_witness :
    let h2 : (2 : ℂ) ≠ 0 := by norm_num
    IsFreeRankOne WPlus WAlg.cartanWPlus (OmegaWPlus 2 3 5 h2) ∧
      LieModule.IsIrreducible ℂ WPlus (OmegaWPlus 2 3 5 h2) ∧
      ⁅WAlg.gen .plus 1 1, (⟨1⟩ : OmegaWPlus 2 3 5 h2)⁆ ≠ 0 ∧
      (OmegaWPlus.tSubmodule 2 5 h2 ≠ ⊥ ∧ OmegaWPlus.tSubmodule 2 5 h2 ≠ ⊤) ∧
      ¬ LieModule.IsIrreducible ℂ WPlus (OmegaWPlus 2 0 5 h2) := by
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  refine ⟨OmegaWPlus.isFreeRankOne, (thm_w1_simplicity.1 2 3 5 h2).mpr (by norm_num), ?_,
    ⟨OmegaWPlus.tSubmodule_ne_bot 2 5 h2, OmegaWPlus.tSubmodule_ne_top 2 5 h2⟩, ?_⟩
  · intro h0
    have hev := congrArg (fun v : OmegaWPlus 2 3 5 h2 ↦ v.toPoly.eval 0) h0
    have h11 := OmegaWPlus.toPoly_bracket_gen_one (lam := 2) (α := 3) (β := 5) (hlam := h2) 1 0
    simp only [pow_zero, ↓reduceIte, zpow_one, Int.cast_one, one_mul] at h11
    rw [h11] at hev
    simp only [OmegaWPlus.toPoly_zero, Polynomial.eval_zero, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, mul_zero, add_zero] at hev
    norm_num at hev
  · rw [thm_w1_simplicity.1]
    simp

end Papers.arxiv_2403_04213
