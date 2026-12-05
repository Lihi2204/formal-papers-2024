module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kexiang Cao, Fangyang Zheng, "Streets-Tian
   Conjecture on Lie algebras with codimension $2$ abelian ideals", arXiv:2410.04791 (v1),
   https://arxiv.org/abs/2410.04791. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Complex.BottChernPositivity
public import PaperLib.Geometry.Lie.BiInvariant
public import PaperLib.LinearAlgebra.Alternating.DividedPower
public import Papers.arxiv_2410_04791.HermitianLieAlgebra
public import TauCeti.Algebra.Lie.Cohomology.ChevalleyEilenberg

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Unimodular Lie-Algebraic Vanishing of Exact Positive $(1,1)$-Forms

Formalization under standard Lean axioms of the Chevalley–Eilenberg unimodular vanishing
obstruction — the Lie-algebraic analogue of Lemma 2 used to rule out
`d`-exact diagonal positive `(1,1)`-forms $i \varphi_{i_0} \wedge \bar\varphi_{i_0}$ on
unimodular Hermitian-symplectic Lie algebras in Kexiang Cao and Fangyang Zheng,
*"Streets-Tian Conjecture on Lie algebras with codimension $2$ abelian ideals"*
(`arXiv:2410.04791v1`).

## Main declarations

- `Papers.arxiv_2410_04791.chevalley_d_pairedWedge`,
  `Papers.arxiv_2410_04791.chevalley_d_wedge`,
  `Papers.arxiv_2410_04791.chevalley_d_wedgePow_eq_zero`: graded Leibniz rule for the
  Chevalley–Eilenberg differential on exterior products and closure of exterior powers of closed
  `2`-forms.
- `Papers.arxiv_2410_04791.chevalley_d_top_eq_zero`: top-degree Chevalley–Eilenberg exact forms
  vanish identically on finite-dimensional unimodular real Lie algebras.
- `Papers.arxiv_2410_04791.not_exact_diag_oneOne_of_isUnimodular_isHermitianSymplectic`:
  obstruction ruling out a unitary coframe element whose Maurer–Cartan differential is a nonzero
  multiple of $\varphi_{i_0} \wedge \bar\varphi_{i_0}$ on a unimodular Hermitian-symplectic Lie
  algebra.

## Source correspondence

In `main.tex` (`arXiv:2410.04791v1`):
- Section 2, Lemma 2 (`\label{lemma1b}`, lines 253–263) and Section 4 (lines 469–476):
  `chevalley_d_wedge`, `chevalley_d_wedgePow_eq_zero`, `chevalley_d_top_eq_zero`, and
  `not_exact_diag_oneOne_of_isUnimodular_isHermitianSymplectic`.

## Formalization Notes

None.
-/

@[expose] public section

open AlternatingMap TauCeti
open scoped TensorProduct

namespace Papers.arxiv_2410_04791

noncomputable section

/-! ### 1. Chevalley–Eilenberg Graded Leibniz Rule on Exterior Products -/

section LeibnizRule

private lemma d_domDomCongr_finCongr
    {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
    {a b : ℕ} (h : a = b) (ω : L [⋀^Fin a]→ₗ[R] M) :
    TauCeti.LieModule.Cohomology.d R L M b (ω.domDomCongr (finCongr h)) =
      (TauCeti.LieModule.Cohomology.d R L M a ω).domDomCongr (finCongr (by omega)) := by
  subst h; rfl

private lemma domDomCongr_sub'
    {R M N ι ι' : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [AddCommGroup N] [Module R N] (e : ι ≃ ι') (φ ψ : M [⋀^ι]→ₗ[R] N) :
    (φ - ψ).domDomCongr e = φ.domDomCongr e - ψ.domDomCongr e := by
  ext v; rfl

section PairedHelpers

variable {R M N₁ N₂ N₃ : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₂] [Module R N₂] [AddCommGroup N₃] [Module R N₃]

private lemma curryLeft_pairedWedge_zero_left'
    {l : ℕ} (B : N₁ →ₗ[R] N₂ →ₗ[R] N₃)
    (φ : M [⋀^Fin 0]→ₗ[R] N₁) (ψ : M [⋀^Fin (l + 1)]→ₗ[R] N₂) (x : M) :
    (pairedWedge B φ ψ).curryLeft x = pairedWedge B φ (ψ.curryLeft x) := by
  ext w
  rw [curryLeft_apply_apply, pairedWedge_zero_deg_left_apply, pairedWedge_zero_deg_left_apply,
    curryLeft_apply_apply]
  congr 2; ext i; cases i using Fin.cases <;> rfl

private lemma curryLeft_zsmul {k : ℕ} (c : ℤ) (ω : M [⋀^Fin (k + 1)]→ₗ[R] N₁) (x : M) :
    (c • ω).curryLeft x = c • ω.curryLeft x := by
  ext v; simp

end PairedHelpers

/-- **Chevalley–Eilenberg graded Leibniz rule** on paired exterior products: whenever `L` acts as
a derivation across `B : N₁ →ₗ[R] N₂ →ₗ[R] N₃`, the Chevalley–Eilenberg differential satisfies
`d (φ ∧_B ψ) = (d φ) ∧_B ψ + (-1)^k • (φ ∧_B d ψ)`. -/
theorem chevalley_d_pairedWedge
    {R L N₁ N₂ N₃ : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup N₁] [Module R N₁] [LieRingModule L N₁] [LieModule R L N₁]
    [AddCommGroup N₂] [Module R N₂] [LieRingModule L N₂] [LieModule R L N₂]
    [AddCommGroup N₃] [Module R N₃] [LieRingModule L N₃] [LieModule R L N₃]
    {B : N₁ →ₗ[R] N₂ →ₗ[R] N₃}
    (hB : ∀ (x : L) (a : N₁) (b : N₂), ⁅x, B a b⁆ = B ⁅x, a⁆ b + B a ⁅x, b⁆)
    {k l : ℕ} (φ : L [⋀^Fin k]→ₗ[R] N₁) (ψ : L [⋀^Fin l]→ₗ[R] N₂) :
    TauCeti.LieModule.Cohomology.d R L N₃ (k + l) (pairedWedge B φ ψ) =
      (pairedWedge B (TauCeti.LieModule.Cohomology.d R L N₁ k φ) ψ).domDomCongr
          (finCongr (by omega)) +
        (-1 : ℤ) ^ k • pairedWedge B φ (TauCeti.LieModule.Cohomology.d R L N₂ l ψ) := by
  suffices h : ∀ (n : ℕ) {a b : ℕ}, a + b = n →
      ∀ (φ' : L [⋀^Fin a]→ₗ[R] N₁) (ψ' : L [⋀^Fin b]→ₗ[R] N₂),
      TauCeti.LieModule.Cohomology.d R L N₃ (a + b) (pairedWedge B φ' ψ') =
        (pairedWedge B (TauCeti.LieModule.Cohomology.d R L N₁ a φ') ψ').domDomCongr
            (finCongr (by omega)) +
          (-1 : ℤ) ^ a • pairedWedge B φ' (TauCeti.LieModule.Cohomology.d R L N₂ b ψ') from
    h (k + l) rfl φ ψ
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b hab φ' ψ'
    apply curryLeft_injective
    ext x : 1
    cases a with
    | zero =>
      cases b with
      | zero =>
        rw [curryLeft_add, LinearMap.add_apply, TauCeti.LieModule.Cohomology.curryLeft_d_zero,
          lie_pairedWedge x (hB x), curryLeft_domDomCongr_finCongr,
          curryLeft_pairedWedge_zero_right, TauCeti.LieModule.Cohomology.curryLeft_d_zero,
          pow_zero, one_smul, curryLeft_pairedWedge_zero_left',
          TauCeti.LieModule.Cohomology.curryLeft_d_zero, finCongr_refl, domDomCongr_refl]
      | succ b =>
        have hih := ih (0 + b) (by omega) rfl φ' (ψ'.curryLeft x)
        change (TauCeti.LieModule.Cohomology.d R L N₃ ((0 + b) + 1)
          (pairedWedge (k := 0) (l := b + 1) B φ' ψ')).curryLeft x = _
        rw [curryLeft_add, LinearMap.add_apply, TauCeti.LieModule.Cohomology.curryLeft_d_succ,
          lie_pairedWedge x (hB x), curryLeft_pairedWedge_zero_left', hih,
          curryLeft_domDomCongr_finCongr, curryLeft_pairedWedge,
          TauCeti.LieModule.Cohomology.curryLeft_d_zero, pow_zero, one_smul, one_smul,
          curryLeft_pairedWedge_zero_left', TauCeti.LieModule.Cohomology.curryLeft_d_succ,
          pairedWedge_sub_right, domDomCongr_add, domDomCongr_smul, domDomCongr_finCongr_trans,
          finCongr_refl, domDomCongr_refl, pow_one, neg_one_smul]
        abel
    | succ a =>
      cases b with
      | zero =>
        have hih := ih (a + 0) (by omega) rfl (φ'.curryLeft x) ψ'
        simp only [Nat.add_zero] at hih
        rw [curryLeft_add, LinearMap.add_apply, TauCeti.LieModule.Cohomology.curryLeft_d_succ,
          lie_pairedWedge x (hB x), curryLeft_pairedWedge_zero_right, hih,
          curryLeft_domDomCongr_finCongr, curryLeft_pairedWedge_zero_right,
          TauCeti.LieModule.Cohomology.curryLeft_d_succ, pairedWedge_sub_left,
          curryLeft_zsmul, curryLeft_pairedWedge,
          TauCeti.LieModule.Cohomology.curryLeft_d_zero, smul_add, smul_smul,
          ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul, domDomCongr_sub',
          pow_succ', neg_one_mul, neg_smul]
        simp only [finCongr_refl, domDomCongr_refl]
        abel
      | succ b =>
        have hih1 := ih (a + (b + 1)) (by omega) rfl (φ'.curryLeft x) ψ'
        have hih2 := ih ((a + 1) + b) (by omega) rfl φ' (ψ'.curryLeft x)
        have hneg_a : (-1 : ℤ) ^ a * (-1 : ℤ) ^ a = 1 := by
          rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
        have hpow2 : (-1 : ℤ) ^ (a + 1 + 1) = (-1 : ℤ) ^ a := by
          rw [pow_succ', pow_succ', neg_one_mul, neg_one_mul, neg_neg]
        have hpow1 : (-1 : ℤ) ^ (a + 1) = -(-1 : ℤ) ^ a := by
          rw [pow_succ', neg_one_mul]
        change (TauCeti.LieModule.Cohomology.d R L N₃ (((a + 1) + b) + 1)
          (pairedWedge (k := a + 1) (l := b + 1) B φ' ψ')).curryLeft x = _
        rw [curryLeft_add, LinearMap.add_apply, TauCeti.LieModule.Cohomology.curryLeft_d_succ,
          lie_pairedWedge x (hB x), curryLeft_pairedWedge, map_add, map_zsmul,
          d_domDomCongr_finCongr, hih1, hih2, curryLeft_domDomCongr_finCongr,
          curryLeft_pairedWedge, TauCeti.LieModule.Cohomology.curryLeft_d_succ,
          pairedWedge_sub_left, curryLeft_zsmul, curryLeft_pairedWedge,
          TauCeti.LieModule.Cohomology.curryLeft_d_succ, pairedWedge_sub_right]
        simp only [domDomCongr_add, domDomCongr_sub', domDomCongr_smul,
          domDomCongr_finCongr_trans, finCongr_refl, domDomCongr_refl, smul_add, smul_sub,
          hpow2, hpow1, neg_smul, smul_neg, smul_smul, neg_mul, hneg_a, neg_neg, one_smul]
        abel

/-- **Chevalley–Eilenberg graded Leibniz rule on `AlternatingMap.wedge`** for `ℂ`-valued
cochains with trivial Lie module action (`TrivialLieModule ℝ L ℂ`). -/
theorem chevalley_d_wedge
    {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {k l : ℕ} (φ : L [⋀^Fin k]→ₗ[ℝ] ℂ) (ψ : L [⋀^Fin l]→ₗ[ℝ] ℂ) :
    (TauCeti.LieModule.Cohomology.d ℝ L (TrivialLieModule ℝ L ℂ) (k + l) (wedge φ ψ) :
        L [⋀^Fin (k + l + 1)]→ₗ[ℝ] ℂ) =
      (wedge (TauCeti.LieModule.Cohomology.d ℝ L (TrivialLieModule ℝ L ℂ) k φ :
          L [⋀^Fin (k + 1)]→ₗ[ℝ] ℂ) ψ).domDomCongr (finCongr (by omega)) +
        (-1 : ℤ) ^ k •
          wedge φ (TauCeti.LieModule.Cohomology.d ℝ L (TrivialLieModule ℝ L ℂ) l ψ :
            L [⋀^Fin (l + 1)]→ₗ[ℝ] ℂ) := by
  let B : TrivialLieModule ℝ L ℂ →ₗ[ℝ] TrivialLieModule ℝ L ℂ →ₗ[ℝ] TrivialLieModule ℝ L ℂ :=
    LinearMap.mul ℝ ℂ
  have h := chevalley_d_pairedWedge (B := B) (fun x a b ↦ by simp [trivial_lie_zero])
    (φ : L [⋀^Fin k]→ₗ[ℝ] TrivialLieModule ℝ L ℂ)
    (ψ : L [⋀^Fin l]→ₗ[ℝ] TrivialLieModule ℝ L ℂ)
  have hw0 : (wedge φ ψ : L [⋀^Fin (k + l)]→ₗ[ℝ] TrivialLieModule ℝ L ℂ) =
      pairedWedge B (φ : L [⋀^Fin k]→ₗ[ℝ] TrivialLieModule ℝ L ℂ)
        (ψ : L [⋀^Fin l]→ₗ[ℝ] TrivialLieModule ℝ L ℂ) := wedge_def φ ψ
  have hw1 : wedge (TauCeti.LieModule.Cohomology.d ℝ L (TrivialLieModule ℝ L ℂ) k φ :
        L [⋀^Fin (k + 1)]→ₗ[ℝ] ℂ) ψ =
      pairedWedge (LinearMap.mul ℝ ℂ)
        (TauCeti.LieModule.Cohomology.d ℝ L (TrivialLieModule ℝ L ℂ) k φ :
          L [⋀^Fin (k + 1)]→ₗ[ℝ] ℂ) ψ := wedge_def _ _
  have hw2 : wedge φ (TauCeti.LieModule.Cohomology.d ℝ L (TrivialLieModule ℝ L ℂ) l ψ :
        L [⋀^Fin (l + 1)]→ₗ[ℝ] ℂ) =
      pairedWedge (LinearMap.mul ℝ ℂ) φ
        (TauCeti.LieModule.Cohomology.d ℝ L (TrivialLieModule ℝ L ℂ) l ψ :
          L [⋀^Fin (l + 1)]→ₗ[ℝ] ℂ) := wedge_def _ _
  have h' : (TauCeti.LieModule.Cohomology.d ℝ L (TrivialLieModule ℝ L ℂ) (k + l) (wedge φ ψ) :
      L [⋀^Fin (k + l + 1)]→ₗ[ℝ] ℂ) =
      (pairedWedge (LinearMap.mul ℝ ℂ)
        (TauCeti.LieModule.Cohomology.d ℝ L (TrivialLieModule ℝ L ℂ) k φ :
          L [⋀^Fin (k + 1)]→ₗ[ℝ] ℂ) ψ).domDomCongr (finCongr (by omega)) +
      (-1 : ℤ) ^ k • pairedWedge (LinearMap.mul ℝ ℂ) φ
        (TauCeti.LieModule.Cohomology.d ℝ L (TrivialLieModule ℝ L ℂ) l ψ :
          L [⋀^Fin (l + 1)]→ₗ[ℝ] ℂ) :=
    (congrArg (TauCeti.LieModule.Cohomology.d ℝ L (TrivialLieModule ℝ L ℂ) (k + l)) hw0).trans h
  rwa [← hw1, ← hw2] at h'

/-- Exterior powers of a `d`-closed `ℂ`-valued `2`-cochain are `d`-closed. -/
theorem chevalley_d_wedgePow_eq_zero
    {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {Ω : L [⋀^Fin 2]→ₗ[ℝ] ℂ}
    (hΩ : TauCeti.LieModule.Cohomology.d ℝ L (TrivialLieModule ℝ L ℂ) 2 Ω = 0)
    (m : ℕ) :
    TauCeti.LieModule.Cohomology.d ℝ L (TrivialLieModule ℝ L ℂ) (2 * m) (wedgePow Ω m) = 0 := by
  induction m with
  | zero =>
    let ω0 : L [⋀^Fin 0]→ₗ[ℝ] TrivialLieModule ℝ L ℂ := wedgePow Ω 0
    change TauCeti.LieModule.Cohomology.d ℝ L (TrivialLieModule ℝ L ℂ) 0 ω0 = 0
    ext v
    rw [TauCeti.LieModule.Cohomology.d_zero_apply, trivial_lie_zero]
    rfl
  | succ m ih =>
    let w0 : L [⋀^Fin (2 + 2 * m)]→ₗ[ℝ] TrivialLieModule ℝ L ℂ := wedge Ω (wedgePow Ω m)
    have hw : (wedgePow Ω (m + 1) : L [⋀^Fin (2 * (m + 1))]→ₗ[ℝ] TrivialLieModule ℝ L ℂ) =
        w0.domDomCongr (finCongr (by ring)) := wedgePow_succ Ω m
    have hstep := (congrArg
      (TauCeti.LieModule.Cohomology.d ℝ L (TrivialLieModule ℝ L ℂ) (2 * (m + 1))) hw).trans
      (d_domDomCongr_finCongr (by ring) w0)
    have hleib := chevalley_d_wedge Ω (wedgePow Ω m)
    have h1 : (TauCeti.LieModule.Cohomology.d ℝ L (TrivialLieModule ℝ L ℂ) 2 Ω :
        L [⋀^Fin 3]→ₗ[ℝ] ℂ) = 0 := hΩ
    have h2 : (TauCeti.LieModule.Cohomology.d ℝ L (TrivialLieModule ℝ L ℂ) (2 * m)
        (wedgePow Ω m) : L [⋀^Fin (2 * m + 1)]→ₗ[ℝ] ℂ) = 0 := ih
    have h0 : (wedge (0 : L [⋀^Fin 3]→ₗ[ℝ] ℂ) (wedgePow Ω m)).domDomCongr (finCongr (by omega)) +
        (-1 : ℤ) ^ 2 • wedge Ω (0 : L [⋀^Fin (2 * m + 1)]→ₗ[ℝ] ℂ) = 0 := by
      rw [wedge_zero_left, wedge_zero_right, domDomCongr_zero, smul_zero, add_zero]
    have hleibT : TauCeti.LieModule.Cohomology.d ℝ L (TrivialLieModule ℝ L ℂ) (2 + 2 * m) w0 = 0 :=
      hleib.trans ((congrArg₂ (fun a b ↦
        (wedge a (wedgePow Ω m)).domDomCongr (finCongr (by omega)) +
          (-1 : ℤ) ^ 2 • wedge Ω b) h1 h2).trans h0)
    exact hstep.trans (by rw [hleibT, domDomCongr_zero])

end LeibnizRule

/-! ### 2. Top-Degree Vanishing on Unimodular Lie Algebras -/

section TopDegreeVanishing

section BasisHelpers

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

private lemma alternatingMap_eq_zero_of_apply_basis_comp
    {d k : ℕ} (b : Module.Basis (Fin d) ℝ V) {η : V [⋀^Fin k]→ₗ[ℝ] W}
    (hη : ∀ g : Fin k → Fin d, Function.Injective g → η (b ∘ g) = 0) : η = 0 := by
  ext v
  have hv : v = fun a ↦ ∑ j : Fin d, b.repr (v a) j • b j :=
    funext fun a ↦ (b.sum_repr (v a)).symm
  rw [hv]
  have hexp := η.toMultilinearMap.map_sum (fun a j ↦ b.repr (v a) j • b j)
  change η (fun a ↦ ∑ j : Fin d, b.repr (v a) j • b j) = _ at hexp
  rw [hexp, zero_apply]
  refine Finset.sum_eq_zero fun g _ ↦ ?_
  have hterm : η (b ∘ g) = 0 := by
    by_cases hg : Function.Injective g
    · exact hη g hg
    · rw [Function.Injective] at hg; push Not at hg
      obtain ⟨i, j, hgi, hij⟩ := hg
      exact η.map_eq_zero_of_eq (b ∘ g) (congrArg b hgi) hij
  exact (η.toMultilinearMap.map_smul_univ (fun a ↦ b.repr (v a) (g a)) (b ∘ g)).trans
    (by change _ • η (b ∘ g) = 0; rw [hterm, smul_zero])

private lemma alternatingMap_eq_zero_of_finrank_lt [FiniteDimensional ℝ V]
    {k : ℕ} (hk : Module.finrank ℝ V < k) (η : V [⋀^Fin k]→ₗ[ℝ] W) : η = 0 :=
  alternatingMap_eq_zero_of_apply_basis_comp (Module.finBasis ℝ V) fun g hg ↦
    absurd (Fintype.card_le_of_injective g hg) (by simp; omega)

private lemma alternatingMap_eq_zero_of_apply_basis
    {d : ℕ} (b : Module.Basis (Fin d) ℝ V) {η : V [⋀^Fin d]→ₗ[ℝ] W} (hη : η b = 0) : η = 0 :=
  alternatingMap_eq_zero_of_apply_basis_comp b fun g hg ↦ by
    let σ : Equiv.Perm (Fin d) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg)
    rw [show b ∘ g = b ∘ σ from rfl, η.map_perm b σ, hη, smul_zero]

private lemma alternatingDerivation_apply_basis
    {d : ℕ} (b : Module.Basis (Fin d) ℝ V) (f : V →ₗ[ℝ] V) (η : V [⋀^Fin d]→ₗ[ℝ] W) :
    f.alternatingDerivation η b = (LinearMap.trace ℝ V f) • η b := by
  rw [LinearMap.alternatingDerivation_apply, LinearMap.trace_eq_matrix_trace ℝ b f,
    Matrix.trace, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfb : f (b i) = ∑ j : Fin d, b.repr (f (b i)) j • b j := (b.sum_repr (f (b i))).symm
  rw [hfb, η.map_update_sum, Finset.sum_eq_single i]
  · rw [η.map_update_smul, Function.update_eq_self]
    simp [Matrix.diag_apply, LinearMap.toMatrix_apply]
  · intro j _ hji
    rw [η.map_update_smul, η.map_eq_zero_of_eq _ (by simp [hji]) hji.symm, smul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma eq_zero_of_apply_succAbove
    {m : ℕ} (b : Module.Basis (Fin (m + 1)) ℝ V) {η : V [⋀^Fin m]→ₗ[ℝ] W}
    (hη : ∀ j : Fin (m + 1), η (b ∘ j.succAbove) = 0) : η = 0 :=
  alternatingMap_eq_zero_of_apply_basis_comp b fun g hg ↦ by
    have hcard : (Finset.univ.image g).card < (Finset.univ : Finset (Fin (m + 1))).card := by
      rw [Finset.card_image_of_injective _ hg, Finset.card_univ, Finset.card_univ,
        Fintype.card_fin, Fintype.card_fin]; omega
    obtain ⟨j, _, hj_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    have hj_ne : ∀ a : Fin m, g a ≠ j := fun a ha ↦
      hj_not (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩)
    let h : Fin m → Fin m := fun a ↦ (Fin.exists_succAbove_eq (hj_ne a)).choose
    have hcomp : ∀ a, j.succAbove (h a) = g a :=
      fun a ↦ (Fin.exists_succAbove_eq (hj_ne a)).choose_spec
    have hh_inj : Function.Injective h := fun a₁ a₂ ha ↦
      hg (by rw [← hcomp a₁, ← hcomp a₂, ha])
    let σ : Equiv.Perm (Fin m) := Equiv.ofBijective h (Finite.injective_iff_bijective.mp hh_inj)
    have hbg : b ∘ g = (b ∘ j.succAbove) ∘ σ := by
      ext a; simp only [Function.comp_apply, σ, Equiv.ofBijective_apply, hcomp]
    rw [hbg, η.map_perm (b ∘ j.succAbove) σ, hη j, smul_zero]

end BasisHelpers

private lemma d_curryLeft_top_eq_zero
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [LieAlgebra.IsUnimodular ℝ L] {m : ℕ} (hd : Module.finrank ℝ L = m + 1)
    (vol : L [⋀^Fin (m + 1)]→ₗ[ℝ] TrivialLieModule ℝ L ℂ) (x : L) :
    TauCeti.LieModule.Cohomology.d ℝ L (TrivialLieModule ℝ L ℂ) m (vol.curryLeft x) = 0 := by
  have hd_top : TauCeti.LieModule.Cohomology.d ℝ L (TrivialLieModule ℝ L ℂ) (m + 1) vol = 0 :=
    alternatingMap_eq_zero_of_finrank_lt (by omega) _
  have hcartan := TauCeti.LieModule.Cohomology.curryLeft_d_succ (R := ℝ) (L := L)
    (M := TrivialLieModule ℝ L ℂ) vol x
  rw [hd_top, curryLeft_zero, LinearMap.zero_apply] at hcartan
  rw [(sub_eq_zero.mp hcartan.symm).symm]
  let b : Module.Basis (Fin (m + 1)) ℝ L := Module.finBasisOfFinrankEq ℝ L hd
  refine alternatingMap_eq_zero_of_apply_basis b ?_
  rw [lie_apply, trivial_lie_zero, zero_sub, neg_eq_zero]
  have hder : ∑ i : Fin (m + 1), vol (Function.update b i ⁅x, b i⁆) =
      (LieAlgebra.ad ℝ L x).alternatingDerivation vol b := by
    rw [LinearMap.alternatingDerivation_apply]; rfl
  rw [hder, alternatingDerivation_apply_basis b (LieAlgebra.ad ℝ L x) vol,
    LieAlgebra.trace_ad_eq_zero ℝ L x, zero_smul]

/-- **Top-degree vanishing on unimodular Lie algebras**: on any finite-dimensional unimodular real
Lie algebra $L$ of dimension $m + 1$, every Chevalley–Eilenberg exact top-degree complex form
vanishes identically (`d m ω = 0`). -/
theorem chevalley_d_top_eq_zero
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [LieAlgebra.IsUnimodular ℝ L] {m : ℕ} (hd : Module.finrank ℝ L = m + 1)
    (ω : L [⋀^Fin m]→ₗ[ℝ] ℂ) :
    TauCeti.LieModule.Cohomology.d ℝ L (TrivialLieModule ℝ L ℂ) m ω = 0 := by
  let ωT : L [⋀^Fin m]→ₗ[ℝ] TrivialLieModule ℝ L ℂ := ω
  let b : Module.Basis (Fin (m + 1)) ℝ L := Module.finBasisOfFinrankEq ℝ L hd
  let vol (k : Fin (m + 1)) : L [⋀^Fin (m + 1)]→ₗ[ℝ] TrivialLieModule ℝ L ℂ :=
    (LinearMap.toSpanSingleton ℝ (TrivialLieModule ℝ L ℂ)
      ((-1 : ℤ) ^ (k : ℕ) • ωT (b ∘ k.succAbove))).compAlternatingMap b.det
  have hdecomp : ωT = ∑ k : Fin (m + 1), (vol k).curryLeft (b k) := by
    apply sub_eq_zero.mp
    refine eq_zero_of_apply_succAbove b fun j ↦ ?_
    rw [sub_apply, sum_apply, Finset.sum_eq_single j]
    · rw [curryLeft_apply_apply]
      have hins : j.insertNth (b j) (b ∘ j.succAbove) = b := by
        ext r; rcases eq_or_ne r j with rfl | hrj
        · simp
        · obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq hrj; simp
      have hmap := (vol j).map_insertNth j (b j) (b ∘ j.succAbove)
      rw [hins] at hmap
      have hvol_b : (vol j) b = (-1 : ℤ) ^ (j : ℕ) • ωT (b ∘ j.succAbove) := by
        simp [vol, Module.Basis.det_self]
      have hval : (vol j) (Matrix.vecCons (b j) (b ∘ j.succAbove)) = ωT (b ∘ j.succAbove) := by
        have hmul := congrArg (fun z : TrivialLieModule ℝ L ℂ ↦ (-1 : ℤ) ^ (j : ℕ) • z) hmap.symm
        rw [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul, hvol_b,
          smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul] at hmul
        exact hmul
      rw [hval, sub_self]
    · intro k _ hkj
      rw [curryLeft_apply_apply]
      obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hkj
      exact (vol k).map_eq_zero_of_eq (Matrix.vecCons (b k) (b ∘ j.succAbove))
        (i := 0) (j := r.succ) (by simp [hr]) (Fin.succ_ne_zero r).symm
    · intro hj; exact absurd (Finset.mem_univ j) hj
  change TauCeti.LieModule.Cohomology.d ℝ L (TrivialLieModule ℝ L ℂ) m ωT = 0
  rw [hdecomp, map_sum]
  exact Finset.sum_eq_zero fun k _ ↦ d_curryLeft_top_eq_zero hd (vol k) (b k)

end TopDegreeVanishing

/-! ### 3. Pointwise Positivity Bridge on `Fin n → ℂ` -/

section PointwiseBridge

private lemma wedgePow_compLinearMap
    {R M M' A : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid M'] [Module R M'] [Ring A] [Algebra R A]
    {k : ℕ} (φ : M [⋀^Fin k]→ₗ[R] A) (g : M' →ₗ[R] M) (m : ℕ) :
    (wedgePow φ m).compLinearMap g = wedgePow (φ.compLinearMap g) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    ext v
    simp only [wedgePow_succ, compLinearMap_apply, domDomCongr_apply]
    have hw := congr($(wedge_compLinearMap φ (wedgePow φ m) g) (v ∘ finCongr (by ring)))
    rw [ih] at hw; exact hw

section GeneralV

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]

private lemma toAlternatingMap_wedgeC {k l : ℕ} (φ : V [⋀^Fin k]→L[ℝ] ℂ) (ψ : V [⋀^Fin l]→L[ℝ] ℂ) :
    (wedgeC φ ψ).toAlternatingMap = wedge φ.toAlternatingMap ψ.toAlternatingMap := by
  ext v
  have h1 := nsmul_factorial_pairedWedge_apply (LinearMap.mul ℝ ℂ)
    φ.toAlternatingMap ψ.toAlternatingMap v
  rw [← wedge_def, smul_apply] at h1
  change wedgeC φ ψ v = wedge φ.toAlternatingMap ψ.toAlternatingMap v
  rw [wedgeC_def, ContinuousAlternatingMap.pairedWedge_apply]
  have hsum :
      (∑ σ : Equiv.Perm (Fin (k + l)), Equiv.Perm.sign σ •
        (ContinuousLinearMap.mul ℝ ℂ) (φ fun i ↦ v (σ (Fin.castAdd l i)))
          (ψ fun j ↦ v (σ (Fin.natAdd k j)))) =
      (k.factorial * l.factorial) • wedge φ.toAlternatingMap ψ.toAlternatingMap v := h1.symm
  rw [hsum, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_mul,
    inv_mul_cancel₀ (by positivity), one_smul]

private lemma single_eq_single_castForm {a b : ℕ} (h : a = b) (φ : V [⋀^Fin (2 * a)]→L[ℝ] ℂ) :
    GradedEvenForm.single a φ = GradedEvenForm.single b (castForm (by omega) φ) := by
  subst h; simp

private lemma single_one_pow_eq_single_wedgePow (β : V [⋀^Fin 2]→L[ℝ] ℂ) :
    ∀ k : ℕ, ∃ γ : V [⋀^Fin (2 * k)]→L[ℝ] ℂ,
      (GradedEvenForm.single 1 β) ^ k = GradedEvenForm.single k γ ∧
      γ.toAlternatingMap = wedgePow β.toAlternatingMap k
  | 0 => ⟨constForm 1, rfl, by ext v; simp [constForm_apply, wedgePow_zero, unitForm_apply]⟩
  | k + 1 => by
    obtain ⟨γ, hpow, halt⟩ := single_one_pow_eq_single_wedgePow β k
    refine ⟨castForm (by omega) (wedgeC β γ), ?_, ?_⟩
    · rw [pow_succ', hpow, GradedEvenForm.single_mul_single,
        single_eq_single_castForm (Nat.add_comm 1 k), castForm_castForm]
    · ext v
      have hcast : (castForm (show 2 + 2 * k = 2 * (k + 1) by omega)
          (wedgeC β γ)).toAlternatingMap =
          (wedgeC β γ).toAlternatingMap.domDomCongr (finCongr (by omega)) := rfl
      rw [hcast, toAlternatingMap_wedgeC, halt, wedgePow_succ]

private lemma toAlternatingMap_single_mul_pow_coeff {p k n : ℕ} (hpkn : p + k = n)
    (Φ : V [⋀^Fin (2 * p)]→L[ℝ] ℂ) (β : V [⋀^Fin 2]→L[ℝ] ℂ) :
    ((GradedEvenForm.single p Φ * (GradedEvenForm.single 1 β) ^ k).coeff n).toAlternatingMap =
      (wedge Φ.toAlternatingMap (wedgePow β.toAlternatingMap k)).domDomCongr
        (finCongr (by omega)) := by
  subst hpkn
  obtain ⟨γ, hpow, halt⟩ := single_one_pow_eq_single_wedgePow β k
  rw [hpow, GradedEvenForm.single_mul_single, GradedEvenForm.single_coeff_self]
  ext v
  change (wedgeC Φ γ).toAlternatingMap (v ∘ finCongr (by omega)) = _
  rw [toAlternatingMap_wedgeC, halt]; rfl

private lemma alternatingDerivation_apply_interleaveJ_eq_zero
    {J : V →L[ℝ] V} (hJ : ∀ w, J (J w) = -w) {n : ℕ}
    (ζ : V [⋀^Fin (2 * n)]→L[ℝ] ℂ) (v : Fin n → V) :
    J.alternatingDerivation ζ (interleaveJ J v) = 0 := by
  rw [ContinuousLinearMap.alternatingDerivation_apply]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  by_cases hm : m.1 % 2 = 0
  · let m' : Fin (2 * n) := ⟨m.1 + 1, by omega⟩
    have hne : m ≠ m' := fun h ↦ by have := congrArg Fin.val h; dsimp [m'] at this; omega
    refine ζ.toAlternatingMap.map_eq_zero_of_eq _ (i := m) (j := m') ?_ hne
    simp only [Function.update_self, Function.update_of_ne hne.symm, interleaveJ_apply, hm,
      ↓reduceIte, show m'.1 % 2 ≠ 0 by dsimp [m']; omega]
    congr 2; ext; dsimp [m']; omega
  · let m' : Fin (2 * n) := ⟨m.1 - 1, by omega⟩
    have hne : m ≠ m' := fun h ↦ by have := congrArg Fin.val h; dsimp [m'] at this; omega
    have hneg : J (interleaveJ J v m) = -v ⟨m.1 / 2, by omega⟩ := by
      simp [interleaveJ_apply, hm, hJ]
    change ζ.toAlternatingMap (Function.update (interleaveJ J v) m (J (interleaveJ J v m))) = 0
    rw [hneg, ζ.toAlternatingMap.map_update_neg, neg_eq_zero]
    refine ζ.toAlternatingMap.map_eq_zero_of_eq _ (i := m) (j := m') ?_ hne
    simp only [Function.update_self, Function.update_of_ne hne.symm, interleaveJ_apply,
      show m'.1 % 2 = 0 by dsimp [m']; omega, ↓reduceIte]
    congr 1; ext; dsimp [m']; omega

private lemma apply_interleaveJ_eq_zero_of_deriv {J : V →L[ℝ] V} (hJ : ∀ w, J (J w) = -w)
    {n : ℕ} {ζ : V [⋀^Fin (2 * n)]→L[ℝ] ℂ} {c : ℂ} (hc : c ≠ 0)
    (hζ : J.alternatingDerivation ζ = c • ζ) (v : Fin n → V) : ζ (interleaveJ J v) = 0 := by
  have h0 := alternatingDerivation_apply_interleaveJ_eq_zero hJ ζ v
  rw [hζ, ContinuousAlternatingMap.smul_apply, smul_eq_mul] at h0
  exact (mul_eq_zero.mp h0).resolve_left hc

private def IsHomogEven (J : V →L[ℝ] V) (d P Q : ℕ) (g : GradedEvenForm V) : Prop :=
  (g.coeff d).IsOfType J P Q ∧ ∀ q, q ≠ d → g.coeff q = 0

private lemma isHomogEven_single {J : V →L[ℝ] V} {d P Q : ℕ} {η : V [⋀^Fin (2 * d)]→L[ℝ] ℂ}
    (hη : η.IsOfType J P Q) : IsHomogEven J d P Q (GradedEvenForm.single d η) :=
  ⟨by simpa using hη, fun _ hq ↦ GradedEvenForm.single_coeff_of_ne hq.symm η⟩

private lemma IsHomogEven.eq_single {J : V →L[ℝ] V} {d P Q : ℕ} {g : GradedEvenForm V}
    (hg : IsHomogEven J d P Q g) : g = GradedEvenForm.single d (g.coeff d) := by
  ext q : 1
  by_cases h : d = q
  · subst h; simp
  · rw [GradedEvenForm.single_coeff_of_ne h, hg.2 q (Ne.symm h)]

private lemma IsHomogEven.mul {J : V →L[ℝ] V} {d₁ P₁ Q₁ d₂ P₂ Q₂ : ℕ} {g₁ g₂ : GradedEvenForm V}
    (hg₁ : IsHomogEven J d₁ P₁ Q₁ g₁) (hg₂ : IsHomogEven J d₂ P₂ Q₂ g₂) :
    IsHomogEven J (d₁ + d₂) (P₁ + P₂) (Q₁ + Q₂) (g₁ * g₂) := by
  rw [hg₁.eq_single, hg₂.eq_single, GradedEvenForm.single_mul_single]
  exact isHomogEven_single ((isOfType_castForm_iff _ _).mpr (isOfType_wedgeC hg₁.1 hg₂.1))

private lemma IsHomogEven.pow {J : V →L[ℝ] V} {d P Q : ℕ} {g : GradedEvenForm V}
    (hg : IsHomogEven J d P Q g) : ∀ t : ℕ, IsHomogEven J (t * d) (t * P) (t * Q) (g ^ t)
  | 0 => by
    simp only [pow_zero, Nat.zero_mul]
    exact isHomogEven_single (ContinuousAlternatingMap.isOfType_zero_zero _ _)
  | t + 1 => by
    rw [pow_succ, Nat.succ_mul, Nat.succ_mul, Nat.succ_mul]; exact (hg.pow t).mul hg

private lemma IsHomogEven.mul_natCast {J : V →L[ℝ] V} {d P Q : ℕ} {g : GradedEvenForm V}
    (hg : IsHomogEven J d P Q g) (m : ℕ) : IsHomogEven J d P Q (g * (m : GradedEvenForm V)) := by
  have heq : g * (m : GradedEvenForm V) = (m : ℂ) • g := by
    rw [← map_natCast (algebraMap ℂ (GradedEvenForm V)) m, mul_comm, Algebra.smul_def]
  rw [heq]
  exact ⟨hg.1.smul (m : ℂ), fun q hq ↦ by
    rw [GradedEvenForm.smul_coeff, hg.2 q hq]; ext v; simp⟩

private lemma gradedEvenForm_coeff_sum {ι : Type*} (s : Finset ι)
    (f : ι → GradedEvenForm V) (n : ℕ) : (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma gradedEvenForm_hs_le {J : V →L[ℝ] V} (hJ : ∀ w, J (J w) = -w) {p k n : ℕ}
    (hpkn : p + k = n) {φ : V [⋀^Fin (2 * p)]→L[ℝ] ℂ} (hφ : IsStrongNonnegPPForm J p φ)
    {σℂ α : V [⋀^Fin 2]→L[ℝ] ℂ} (hσℂ : IsStrongNonnegPPForm J 1 σℂ) (hα : α.IsOfType J 2 0)
    (v : Fin n → V) :
    (((GradedEvenForm.single p φ * (GradedEvenForm.single 1 σℂ) ^ k).coeff n)
        (interleaveJ J v)).re ≤
      (((GradedEvenForm.single p φ *
        (GradedEvenForm.single 1 (α + σℂ + conjForm α)) ^ k).coeff n)
        (interleaveJ J v)).re := by
  let F := GradedEvenForm.single p φ
  let W := GradedEvenForm.single 1 σℂ
  let A := GradedEvenForm.single 1 α
  let B := GradedEvenForm.single 1 (conjForm α)
  have hF_mem : F ∈ strongNonnegEvenSubsemiring J :=
    (single_mem_strongNonnegEvenSubsemiring_iff J p φ).mpr hφ
  have hW_mem : W ∈ strongNonnegEvenSubsemiring J :=
    (single_mem_strongNonnegEvenSubsemiring_iff J 1 σℂ).mpr hσℂ
  have hAB_mem : A * B ∈ strongNonnegEvenSubsemiring J := by
    rw [GradedEvenForm.single_mul_single]
    have hI4 : Complex.I ^ (2 ^ 2) = 1 := by
      rw [show (2 : ℕ) ^ 2 = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num
    have h2 : strongPPAtom α = castForm (two_mul 2).symm (wedgeC α (conjForm α)) := by
      rw [strongPPAtom_def, hI4, one_smul]
    change GradedEvenForm.single 2 (castForm (two_mul 2).symm (wedgeC α (conjForm α))) ∈ _
    rw [← h2]
    exact (single_mem_strongNonnegEvenSubsemiring_iff J 2 _).mpr
      (isStrongNonnegPPForm_strongPPAtom hα)
  have hsplit : GradedEvenForm.single 1 (α + σℂ + conjForm α) = (A + B) + W := by
    rw [GradedEvenForm.single_add, GradedEvenForm.single_add]; abel
  rw [hsplit, add_pow (A + B) W k, Finset.sum_range_succ', pow_zero, Nat.sub_zero,
    Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one, mul_add, Finset.mul_sum,
    GradedEvenForm.add_coeff, ContinuousAlternatingMap.add_apply, Complex.add_re]
  suffices hsum : 0 ≤ ((∑ m ∈ Finset.range k,
      (F * ((A + B) ^ (m + 1) * W ^ (k - (m + 1)) *
        (k.choose (m + 1) : GradedEvenForm V)))).coeff n (interleaveJ J v)).re by linarith
  rw [gradedEvenForm_coeff_sum, ContinuousAlternatingMap.sum_apply, Complex.re_sum]
  refine Finset.sum_nonneg fun m hm ↦ ?_
  set t := m + 1
  have hterm : F * ((A + B) ^ t * W ^ (k - t) * (k.choose t : GradedEvenForm V)) =
      ∑ r ∈ Finset.range (t + 1),
        (F * W ^ (k - t) * (A ^ r * B ^ (t - r))) *
          ((t.choose r * k.choose t : ℕ) : GradedEvenForm V) := by
    rw [add_pow A B t, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by push_cast; ring
  rw [hterm, gradedEvenForm_coeff_sum, ContinuousAlternatingMap.sum_apply, Complex.re_sum]
  refine Finset.sum_nonneg fun r hr ↦ ?_
  have hrt : r ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have htk : t ≤ k := Finset.mem_range.mp hm
  by_cases hbal : r = t - r
  · rw [show A ^ r * B ^ (t - r) = (A * B) ^ r by rw [← hbal, mul_pow]]
    have hmem : (F * W ^ (k - t) * (A * B) ^ r) *
        ((t.choose r * k.choose t : ℕ) : GradedEvenForm V) ∈ strongNonnegEvenSubsemiring J :=
      mul_mem (mul_mem (mul_mem hF_mem (pow_mem hW_mem (k - t))) (pow_mem hAB_mem r))
        (natCast_mem (strongNonnegEvenSubsemiring J) _)
    exact ((((mem_strongNonnegEvenSubsemiring_iff J _).mp hmem n).isWeaklyNonnegPPForm hJ).2 v).2
  · have hconj_α : (conjForm α).IsOfType J 0 2 := isOfType_conjForm (p := 2) (q := 0) hα
    have htot := (((isHomogEven_single hφ.isOfType).mul
      ((isHomogEven_single (d := 1) hσℂ.isOfType).pow (k - t))).mul
      (((isHomogEven_single (d := 1) hα).pow r).mul
        ((isHomogEven_single (d := 1) hconj_α).pow (t - r)))).mul_natCast
      (t.choose r * k.choose t)
    have hdeg : p + (k - t) * 1 + (r * 1 + (t - r) * 1) = n := by omega
    rw [hdeg] at htot
    have hPQ_ne : p + (k - t) * 1 + (r * 2 + (t - r) * 0) ≠
        p + (k - t) * 1 + (r * 0 + (t - r) * 2) := by omega
    have hc : (((p + (k - t) * 1 + (r * 2 + (t - r) * 0) : ℕ) : ℂ) -
        ((p + (k - t) * 1 + (r * 0 + (t - r) * 2) : ℕ) : ℂ)) * Complex.I ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr (Nat.cast_injective.ne hPQ_ne)) Complex.I_ne_zero
    rw [apply_interleaveJ_eq_zero_of_deriv hJ hc htot.1.alternatingDerivation_eq v, Complex.zero_re]

private def wedgeOneProdRight :
    ∀ {k : ℕ}, (Fin k → V [⋀^Fin 1]→L[ℝ] ℂ) → V [⋀^Fin k]→L[ℝ] ℂ
  | 0, _ => constForm 1
  | k + 1, α => castForm (Nat.add_comm 1 k) (wedgeC (α 0) (wedgeOneProdRight (α ∘ Fin.succ)))

private lemma isOfType_wedgeOneProdRight {J : V →L[ℝ] V} :
    ∀ {k : ℕ} {α : Fin k → V [⋀^Fin 1]→L[ℝ] ℂ},
      (∀ j, (α j).IsOfType J 1 0) → (wedgeOneProdRight α).IsOfType J k 0
  | 0, _, _ => ContinuousAlternatingMap.isOfType_zero_zero _ _
  | k + 1, α, hα => by
    rw [wedgeOneProdRight, isOfType_castForm_iff]
    have h := isOfType_wedgeC (hα 0)
      (isOfType_wedgeOneProdRight (α := α ∘ Fin.succ) fun j ↦ hα j.succ)
    rw [ContinuousAlternatingMap.isOfType_iff] at h ⊢
    refine ⟨by omega, ?_⟩
    simpa [Nat.add_comm 1 k] using h.2

private lemma castForm_wedgeC_four_swap_local {k₁ k₂ k₃ k₄ m : ℕ}
    (φ₁ : V [⋀^Fin k₁]→L[ℝ] ℂ) (φ₂ : V [⋀^Fin k₂]→L[ℝ] ℂ)
    (φ₃ : V [⋀^Fin k₃]→L[ℝ] ℂ) (φ₄ : V [⋀^Fin k₄]→L[ℝ] ℂ)
    (h₁ : (k₁ + k₂) + (k₃ + k₄) = m) (h₂ : (k₁ + k₃) + (k₂ + k₄) = m) :
    castForm h₁ (wedgeC (wedgeC φ₁ φ₂) (wedgeC φ₃ φ₄)) =
      (-1 : ℂ) ^ (k₂ * k₃) • castForm h₂ (wedgeC (wedgeC φ₁ φ₃) (wedgeC φ₂ φ₄)) := by
  have hassoc {a b c : ℕ} (α : V [⋀^Fin a]→L[ℝ] ℂ) (β : V [⋀^Fin b]→L[ℝ] ℂ)
      (γ : V [⋀^Fin c]→L[ℝ] ℂ) :
      castForm (Nat.add_assoc a b c) (wedgeC (wedgeC α β) γ) = wedgeC α (wedgeC β γ) := by
    ext v; rw [castForm_apply, wedgeC_assoc]; rfl
  have ha {a b c : ℕ} (α : V [⋀^Fin a]→L[ℝ] ℂ) (β : V [⋀^Fin b]→L[ℝ] ℂ)
      (γ : V [⋀^Fin c]→L[ℝ] ℂ) :
      wedgeC (wedgeC α β) γ = castForm (Nat.add_assoc a b c).symm (wedgeC α (wedgeC β γ)) := by
    rw [← hassoc, castForm_castForm, castForm_refl]
  have hcomm (α : V [⋀^Fin k₂]→L[ℝ] ℂ) (β : V [⋀^Fin k₃]→L[ℝ] ℂ) :
      castForm (Nat.add_comm k₂ k₃) (wedgeC α β) = (-1 : ℂ) ^ (k₂ * k₃) • wedgeC β α := by
    ext v; rw [castForm_apply, wedgeC_comm]; simp [Function.comp_def]
  have hc : wedgeC φ₂ φ₃ =
      (-1 : ℂ) ^ (k₂ * k₃) • castForm (Nat.add_comm k₃ k₂) (wedgeC φ₃ φ₂) := by
    have h := congrArg (castForm (Nat.add_comm k₃ k₂)) (hcomm φ₂ φ₃)
    rwa [castForm_castForm, castForm_refl, castForm_smul] at h
  have hwl {a a' b : ℕ} (h : a = a') (α : V [⋀^Fin a]→L[ℝ] ℂ) (β : V [⋀^Fin b]→L[ℝ] ℂ) :
      wedgeC (castForm h α) β = castForm (by omega) (wedgeC α β) := by subst h; simp
  have hwr {a b b' : ℕ} (h : b = b') (α : V [⋀^Fin a]→L[ℝ] ℂ) (β : V [⋀^Fin b]→L[ℝ] ℂ) :
      wedgeC α (castForm h β) = castForm (by omega) (wedgeC α β) := by subst h; simp
  rw [ha φ₁ φ₂ (wedgeC φ₃ φ₄), castForm_castForm, ← hassoc φ₂ φ₃ φ₄, hwr, castForm_castForm,
    hc, wedgeC_smul_left, wedgeC_smul_right, castForm_smul, hwl, hwr, castForm_castForm,
    ha φ₃ φ₂ φ₄, hwr, castForm_castForm, ← hassoc φ₁ φ₃ _, castForm_castForm]

private lemma wedgeC_strongPPAtom_local {p q : ℕ}
    (ψ : V [⋀^Fin p]→L[ℝ] ℂ) (η : V [⋀^Fin q]→L[ℝ] ℂ) :
    castForm (by omega) (wedgeC (strongPPAtom ψ) (strongPPAtom η)) = strongPPAtom (wedgeC ψ η) := by
  have hwl {a a' b : ℕ} (h : a = a') (α : V [⋀^Fin a]→L[ℝ] ℂ) (β : V [⋀^Fin b]→L[ℝ] ℂ) :
      wedgeC (castForm h α) β = castForm (by omega) (wedgeC α β) := by subst h; simp
  have hwr {a b b' : ℕ} (h : b = b') (α : V [⋀^Fin a]→L[ℝ] ℂ) (β : V [⋀^Fin b]→L[ℝ] ℂ) :
      wedgeC α (castForm h β) = castForm (by omega) (wedgeC α β) := by subst h; simp
  simp only [strongPPAtom_def, wedgeC_smul_left, wedgeC_smul_right, castForm_smul, smul_smul,
    conjForm_wedgeC]
  rw [hwl, hwr, castForm_castForm, castForm_castForm,
    castForm_wedgeC_four_swap_local _ _ _ _ _ (two_mul (p + q)).symm, smul_smul]
  congr 1
  rw [show (-1 : ℂ) ^ (p * q) = Complex.I ^ (2 * p * q) by
    rw [show (-1 : ℂ) = Complex.I ^ 2 from Complex.I_sq.symm, ← pow_mul]; congr 1; ring,
    ← pow_add, ← pow_add]
  congr 1; ring

private lemma prod_single_strongPPAtom :
    ∀ {k : ℕ} (α : Fin k → V [⋀^Fin 1]→L[ℝ] ℂ),
      (∏ j : Fin k, GradedEvenForm.single 1 (strongPPAtom (α j))) =
        GradedEvenForm.single k (strongPPAtom (wedgeOneProdRight α))
  | 0, _ => by
    change GradedEvenForm.single 0 (constForm 1) =
      GradedEvenForm.single 0 (strongPPAtom (constForm 1))
    congr 1; ext v; simp [strongPPAtom_def]
  | k + 1, α => by
    rw [Fin.prod_univ_succ]
    change GradedEvenForm.single 1 (strongPPAtom (α 0)) *
      (∏ j : Fin k, GradedEvenForm.single 1 (strongPPAtom ((α ∘ Fin.succ) j))) = _
    rw [prod_single_strongPPAtom (α ∘ Fin.succ), GradedEvenForm.single_mul_single,
      wedgeC_strongPPAtom_local, single_eq_single_castForm (Nat.add_comm 1 k)]
    congr 1
    have hcast {a b : ℕ} (h : a = b) (ψ : V [⋀^Fin a]→L[ℝ] ℂ) :
        castForm (by omega) (strongPPAtom ψ) = strongPPAtom (castForm h ψ) := by subst h; simp
    exact hcast (Nat.add_comm 1 k) (wedgeC (α 0) (wedgeOneProdRight (α ∘ Fin.succ)))

private lemma pow_sum_eq_prod_add_mem {J : V →L[ℝ] V} {n : ℕ}
    (a : Fin n → GradedEvenForm V) (ha : ∀ j, a j ∈ strongNonnegEvenSubsemiring J)
    (t : Finset (Fin n)) :
    ∃ R ∈ strongNonnegEvenSubsemiring J,
      (∑ j : Fin n, a j) ^ t.card = (∏ j ∈ t, a j) + R := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨0, zero_mem _, by simp⟩
  | insert j s hj ih =>
    obtain ⟨R, hR, heq⟩ := ih
    let W := ∑ m : Fin n, a m
    let W' := ∑ m ∈ Finset.univ.erase j, a m
    have hW_eq : W = a j + W' := (Finset.add_sum_erase Finset.univ a (Finset.mem_univ j)).symm
    have hW'_mem : W' ∈ strongNonnegEvenSubsemiring J := sum_mem fun m _ ↦ ha m
    have hprod_mem : (∏ m ∈ s, a m) ∈ strongNonnegEvenSubsemiring J := prod_mem fun m _ ↦ ha m
    refine ⟨a j * R + W' * (∏ m ∈ s, a m) + W' * R,
      add_mem (add_mem (mul_mem (ha j) hR) (mul_mem hW'_mem hprod_mem)) (mul_mem hW'_mem hR), ?_⟩
    rw [Finset.card_insert_of_notMem hj, Finset.prod_insert hj, pow_succ', heq]
    change W * ((∏ m ∈ s, a m) + R) = _
    rw [hW_eq]; ring

end GeneralV

private def coordOneForm {n : ℕ} (i : Fin n) : (Fin n → ℂ) [⋀^Fin 1]→L[ℝ] ℂ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (Fin n → ℂ) ℂ (0 : Fin 1)
    (ContinuousLinearMap.proj (R := ℝ) i)

@[simp]
private lemma coordOneForm_apply {n : ℕ} (i : Fin n) (u : Fin n → ℂ) :
    coordOneForm i ![u] = u i := rfl

private lemma isOfType_coordOneForm {n : ℕ} (i : Fin n) :
    (coordOneForm i).IsOfType (Complex.I • ContinuousLinearMap.id ℝ (Fin n → ℂ)) 1 0 := by
  rw [ContinuousAlternatingMap.isOfType_one_zero_iff]; intro u; simp [coordOneForm_apply]

private lemma strongPPAtom_coordOneForm_apply {n : ℕ} (i : Fin n) (u v : Fin n → ℂ) :
    strongPPAtom (coordOneForm i) ![u, v] =
      Complex.I * (u i * star (v i) - v i * star (u i)) := by
  rw [strongPPAtom_def, one_pow, pow_one, ContinuousAlternatingMap.smul_apply, castForm_apply]
  have hvec : (![u, v] ∘ Fin.cast (two_mul 1).symm) = ![u, v] := by ext m; fin_cases m <;> rfl
  rw [hvec, wedgeC_apply_one_one, conjForm_apply, conjForm_apply, coordOneForm_apply,
    coordOneForm_apply, smul_eq_mul]

private lemma wedgeOneProdRight_coordOneForm_single {n : ℕ} :
    ∀ {k : ℕ} (f : Fin k → Fin n), Function.Injective f →
      wedgeOneProdRight (fun j : Fin k ↦ coordOneForm (f j))
        (fun j : Fin k ↦ Pi.single (f j) (1 : ℂ)) = 1
  | 0, _, _ => rfl
  | k + 1, f, hf => by
    rw [wedgeOneProdRight, castForm_apply, wedgeC_def]
    have hvec : (fun j : Fin (k + 1) ↦ Pi.single (f j) (1 : ℂ)) =
        Matrix.vecCons (Pi.single (f 0) (1 : ℂ))
          (fun j : Fin k ↦ Pi.single (f j.succ) (1 : ℂ)) := by
      ext j r; cases j using Fin.cases <;> rfl
    rw [hvec, ContinuousAlternatingMap.pairedWedge_apply_vecCons_of_forall]
    · have hih := wedgeOneProdRight_coordOneForm_single (f ∘ Fin.succ)
        (hf.comp (Fin.succ_injective k))
      simp only [ContinuousLinearMap.mul_apply', coordOneForm_apply, Pi.single_eq_same, one_mul]
      exact hih
    · intro i; simp only [coordOneForm_apply]
      exact Pi.single_eq_of_ne (hf.ne (Fin.succ_ne_zero i).symm) _

private lemma finset_prod_smul_const {ι A : Type*} [CommRing A] [Algebra ℂ A]
    (t : Finset ι) (c : ℂ) (f : ι → A) :
    (∏ j ∈ t, c • f j) = c ^ t.card • (∏ j ∈ t, f j) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha, ih,
      smul_mul_smul_comm, pow_succ']

private lemma diag_atom_mul_sum_pow_pos {n : ℕ} (i₀ : Fin n) :
    let L_J : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) := Complex.I • ContinuousLinearMap.id ℝ (Fin n → ℂ)
    let σℂ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ :=
      ∑ j : Fin n, (4⁻¹ : ℝ) • strongPPAtom (coordOneForm j)
    let Φ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ := strongPPAtom (coordOneForm i₀)
    0 < (((GradedEvenForm.single 1 Φ * (GradedEvenForm.single 1 σℂ) ^ (n - 1)).coeff n)
      (interleaveJ L_J (fun j : Fin n ↦ Pi.single j (1 : ℂ)))).re := by
  intro L_J σℂ Φ
  have hLJ : ∀ w : Fin n → ℂ, L_J (L_J w) = -w := fun w ↦ by simp [L_J, smul_smul]
  let atom (j : Fin n) : GradedEvenForm (Fin n → ℂ) :=
    GradedEvenForm.single 1 (strongPPAtom (coordOneForm j))
  let a (j : Fin n) : GradedEvenForm (Fin n → ℂ) := ((4⁻¹ : ℝ) : ℂ) • atom j
  have ha_eq (j : Fin n) :
      a j = GradedEvenForm.single 1 ((4⁻¹ : ℝ) • strongPPAtom (coordOneForm j)) := by
    dsimp only [a, atom]; rw [← GradedEvenForm.single_smul]; congr 1
  have hatom_mem (j : Fin n) : atom j ∈ strongNonnegEvenSubsemiring L_J :=
    (single_mem_strongNonnegEvenSubsemiring_iff L_J 1 _).mpr
      (isStrongNonnegPPForm_strongPPAtom (isOfType_coordOneForm j))
  have ha_mem (j : Fin n) : a j ∈ strongNonnegEvenSubsemiring L_J := by
    rw [ha_eq j]
    exact (single_mem_strongNonnegEvenSubsemiring_iff L_J 1 _).mpr
      ((isStrongNonnegPPForm_strongPPAtom (isOfType_coordOneForm j)).smul_nonneg (by norm_num))
  have hσ_eq : GradedEvenForm.single 1 σℂ = ∑ j : Fin n, a j := by
    rw [GradedEvenForm.single_sum]; exact Finset.sum_congr rfl fun j _ ↦ (ha_eq j).symm
  let t : Finset (Fin n) := Finset.univ.erase i₀
  have ht_card : t.card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
  obtain ⟨R, hR_mem, hsplit⟩ := pow_sum_eq_prod_add_mem a ha_mem t
  rw [ht_card] at hsplit
  rw [hσ_eq, hsplit, mul_add, GradedEvenForm.add_coeff, ContinuousAlternatingMap.add_apply,
    Complex.add_re]
  have hrest_nonneg : 0 ≤ (((atom i₀ * R).coeff n)
      (interleaveJ L_J (fun j : Fin n ↦ Pi.single j (1 : ℂ)))).re :=
    ((((mem_strongNonnegEvenSubsemiring_iff L_J _).mp (mul_mem (hatom_mem i₀) hR_mem)
      n).isWeaklyNonnegPPForm hLJ).2 _).2
  have hprod_eq : atom i₀ * (∏ j ∈ t, a j) =
      ((4⁻¹ : ℝ) : ℂ) ^ (n - 1) • (∏ j : Fin n, atom j) := by
    have hscal : (∏ j ∈ t, a j) = ((4⁻¹ : ℝ) : ℂ) ^ (n - 1) • (∏ j ∈ t, atom j) := by
      rw [← ht_card]; exact finset_prod_smul_const t ((4⁻¹ : ℝ) : ℂ) atom
    rw [hscal, mul_smul_comm, Finset.mul_prod_erase Finset.univ atom (Finset.mem_univ i₀)]
  have hmain_pos : 0 < (((atom i₀ * (∏ j ∈ t, a j)).coeff n)
      (interleaveJ L_J (fun j : Fin n ↦ Pi.single j (1 : ℂ)))).re := by
    rw [hprod_eq]
    have hpa : (∏ j : Fin n, atom j) =
        GradedEvenForm.single n (strongPPAtom (wedgeOneProdRight coordOneForm)) :=
      prod_single_strongPPAtom coordOneForm
    rw [hpa, GradedEvenForm.smul_coeff, GradedEvenForm.single_coeff_self,
      ContinuousAlternatingMap.smul_apply,
      strongPPAtom_apply_interleaveJ hLJ (isOfType_wedgeOneProdRight isOfType_coordOneForm)]
    have hw1 : wedgeOneProdRight coordOneForm (fun j : Fin n ↦ Pi.single j (1 : ℂ)) = 1 :=
      wedgeOneProdRight_coordOneForm_single id Function.injective_id
    rw [hw1]
    simp only [smul_eq_mul, norm_one, one_pow, mul_one, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      Complex.ofReal_re]
    positivity
  exact add_pos_of_pos_of_nonneg hmain_pos hrest_nonneg

end PointwiseBridge

/-! ### 4. Unimodular Lie-Algebraic Vanishing Theorem -/

section UnimodularObstruction

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- Real-linear isomorphism `L ≃ₗ[ℝ] (Fin n → ℂ)` induced by a frame `e` of `(L, J)` via
`x ↦ (φ_i(iotaOneZero J x))_i`. -/
private def frameEquiv {n : ℕ} {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id)
    {e : Fin n → ℂ ⊗[ℝ] L} (he : IsFrame J e) : L ≃ₗ[ℝ] (Fin n → ℂ) :=
  (oneZeroEquiv hJ2).trans (he.oneZeroBasis.equivFun.restrictScalars ℝ)

private lemma frameEquiv_apply_J {n : ℕ} {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id)
    {e : Fin n → ℂ ⊗[ℝ] L} (he : IsFrame J e) (x : L) :
    frameEquiv hJ2 he (J x) = Complex.I • frameEquiv hJ2 he x := by
  have h1 : oneZeroEquiv hJ2 (J x) =
      Complex.I • (⟨iotaOneZero J x, iotaOneZero_mem_eigenspace hJ2 x⟩ :
        Module.End.eigenspace (J.baseChange ℂ) Complex.I) :=
    Subtype.ext (iotaOneZero_apply_J hJ2 x)
  change he.oneZeroBasis.equivFun (oneZeroEquiv hJ2 (J x)) = _
  rw [h1, map_smul]; rfl

private lemma frameEquiv_symm_smul_I {n : ℕ} {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id)
    {e : Fin n → ℂ ⊗[ℝ] L} (he : IsFrame J e) (v : Fin n → ℂ) :
    (frameEquiv hJ2 he).symm (Complex.I • v) = J ((frameEquiv hJ2 he).symm v) := by
  apply (frameEquiv hJ2 he).injective
  rw [LinearEquiv.apply_symm_apply, frameEquiv_apply_J, LinearEquiv.apply_symm_apply]

private lemma coframe_apply_iotaZeroOne_eq_zero {n : ℕ} {J : Module.End ℝ L}
    (hJ2 : J ∘ₗ J = -LinearMap.id) {e : Fin n → ℂ ⊗[ℝ] L} (he : IsFrame J e) (i : Fin n) (x : L) :
    coframe hJ2 he i (iotaZeroOne J x) = 0 := by
  have hmem := iotaZeroOne_mem_eigenspace hJ2 x
  have hval := congrArg Subtype.val (he.zeroOneBasis.sum_repr ⟨iotaZeroOne J x, hmem⟩).symm
  simp only [Submodule.coe_sum, SetLike.val_smul, IsFrame.zeroOneBasis_apply] at hval
  rw [hval, map_sum]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [map_smul, coframe_apply_conjFrame, smul_zero]

private lemma coframe_apply_iotaOneZero {n : ℕ} {J : Module.End ℝ L}
    (hJ2 : J ∘ₗ J = -LinearMap.id) {e : Fin n → ℂ ⊗[ℝ] L} (he : IsFrame J e) (i : Fin n) (x : L) :
    coframe hJ2 he i (iotaOneZero J x) = frameEquiv hJ2 he x i := by
  have hval := congrArg Subtype.val
    (he.oneZeroBasis.sum_repr ⟨iotaOneZero J x, iotaOneZero_mem_eigenspace hJ2 x⟩).symm
  simp only [Submodule.coe_sum, SetLike.val_smul, IsFrame.oneZeroBasis_apply] at hval
  rw [hval, map_sum]
  simp only [map_smul, smul_eq_mul, coframe_apply_frame, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rfl

private lemma coframe_one_tmul_eq_half_frameEquiv {n : ℕ} {J : Module.End ℝ L}
    (hJ2 : J ∘ₗ J = -LinearMap.id) {e : Fin n → ℂ ⊗[ℝ] L} (he : IsFrame J e) (i : Fin n) (x : L) :
    coframe hJ2 he i ((1 : ℂ) ⊗ₜ[ℝ] x) = (2 : ℂ)⁻¹ * frameEquiv hJ2 he x i := by
  rw [one_tmul_eq_half_iotaOneZero_add_iotaZeroOne J x, map_add, map_smul, map_smul,
    coframe_apply_iotaOneZero, coframe_apply_iotaZeroOne_eq_zero, smul_zero, add_zero, smul_eq_mul]

private lemma conjCoframe_one_tmul_eq_half_star_frameEquiv {n : ℕ} {J : Module.End ℝ L}
    (hJ2 : J ∘ₗ J = -LinearMap.id) {e : Fin n → ℂ ⊗[ℝ] L} (he : IsFrame J e) (i : Fin n) (x : L) :
    conjCoframe hJ2 he i ((1 : ℂ) ⊗ₜ[ℝ] x) = (2 : ℂ)⁻¹ * star (frameEquiv hJ2 he x i) := by
  rw [conjCoframe_apply, TauCeti.tmulConj_tmul, map_one, coframe_one_tmul_eq_half_frameEquiv,
    star_mul']
  simp

/-- **Unimodular Lie-algebraic obstruction to an exact diagonal positive `(1,1)`-form**:
on a finite-dimensional unimodular real Lie algebra `L` admitting an integrable complex structure
`J` and a Hermitian-symplectic metric `g`, no unitary frame element `i₁` can satisfy
`d φ_{i₁} = - star (D^{i₀}_{i₁ i₀}) • (φ_{i₀} ∧ \bar{φ}_{i₀})` with `D^{i₀}_{i₁ i₀} ≠ 0`. -/
theorem not_exact_diag_oneOne_of_isUnimodular_isHermitianSymplectic
    [FiniteDimensional ℝ L] [LieAlgebra.IsUnimodular ℝ L]
    {n : ℕ} {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    {g : LinearMap.BilinForm ℝ L} (hg : IsHermitianMetric J g)
    (hHS : IsHermitianSymplecticMetric J g)
    {e : Fin n → ℂ ⊗[ℝ] L} (he : IsUnitaryFrame J g e)
    {i₀ i₁ : Fin n}
    (hC : ∀ j k : Fin n, structC hJ.1 he.isFrame i₁ j k = 0)
    (hD_zero : ∀ j k : Fin n, (j ≠ i₀ ∨ k ≠ i₀) → structD hJ.1 he.isFrame j i₁ k = 0)
    (hD_ne : structD hJ.1 he.isFrame i₀ i₁ i₀ ≠ 0) :
    False := by
  have hn1 : 1 ≤ n := by have := i₀.isLt; omega
  let fe : L ≃ₗ[ℝ] (Fin n → ℂ) := frameEquiv hJ.1 he.isFrame
  have hdim : Module.finrank ℝ L = 2 * n := by
    rw [fe.finrank_eq]
    have h1 := Module.finrank_mul_finrank ℝ ℂ (Fin n → ℂ)
    rw [Complex.finrank_real_complex, Module.finrank_fin_fun] at h1; exact h1.symm
  let L_J : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) := Complex.I • ContinuousLinearMap.id ℝ (Fin n → ℂ)
  have hLJ : ∀ w : Fin n → ℂ, L_J (L_J w) = -w := fun w ↦ by simp [L_J, smul_smul]
  have : FiniteDimensional ℝ (Fin n → ℂ) := FiniteDimensional.trans ℝ ℂ (Fin n → ℂ)
  -- Step 1: Extract the complex `(2,0)`-form `αC` such that `αC + ωC + conj αC` is a 2-cocycle.
  obtain ⟨αC, hαC_tz, hΩC_coc⟩ :=
    (isHermitianSymplecticMetric_iff_exists_complexTwoZeroForm hJ hg).mp hHS
  -- Step 2: Transport `αC` and `ω` to continuous alternating forms `α`, `σℂ` on `Fin n → ℂ`.
  let ι : L →ₗ[ℝ] ℂ ⊗[ℝ] L := TensorProduct.mk ℝ ℂ L 1
  let αBilin : L →ₗ[ℝ] L →ₗ[ℝ] ℂ :=
    { toFun := fun x ↦ (αC (ι x)).restrictScalars ℝ ∘ₗ ι
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by simp
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by
        change αC (ι (r • x)) (ι y) = r • αC (ι x) (ι y)
        rw [map_smul, show r • ι x = (r : ℂ) • ι x from (Complex.coe_smul r (ι x)).symm,
          map_smul, LinearMap.smul_apply, Complex.coe_smul] }
  let αL : L [⋀^Fin 2]→ₗ[ℝ] ℂ :=
    (TauCeti.LieModule.Cohomology.twoCochainEquiv ℝ L ℂ).symm
      ⟨αBilin, fun x ↦ hαC_tz.1.self_eq_zero (ι x)⟩
  let α : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ :=
    AlternatingMap.toContinuousAlternatingMap (αL.compLinearMap fe.symm.toLinearMap)
  have hα_eval (u v : Fin n → ℂ) : α ![u, v] = αC (ι (fe.symm u)) (ι (fe.symm v)) := by
    simp only [α, AlternatingMap.coe_toContinuousAlternatingMap,
      AlternatingMap.compLinearMap_apply, αL,
      TauCeti.LieModule.Cohomology.twoCochainEquiv_symm_apply]; rfl
  have hα_type : α.IsOfType L_J 2 0 := by
    rw [ContinuousAlternatingMap.isOfType_iff]; refine ⟨rfl, ?_⟩; ext w
    have hw : w = ![w 0, w 1] := (FinVec.etaExpand_eq w).symm
    rw [hw, ContinuousLinearMap.alternatingDerivation_apply_vecCons_fin_two,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    change α ![Complex.I • w 0, w 1] + α ![w 0, Complex.I • w 1] = _
    rw [hα_eval, hα_eval, hα_eval, frameEquiv_symm_smul_I, frameEquiv_symm_smul_I]
    set x := fe.symm (w 0); set y := fe.symm (w 1)
    have hleft : αC (ι (J x)) (ι y) = Complex.I * αC (ι x) (ι y) := by
      change αC ((1 : ℂ) ⊗ₜ[ℝ] J x) (ι y) = Complex.I * αC ((1 : ℂ) ⊗ₜ[ℝ] x) (ι y)
      rw [one_tmul_J_eq_half_I_iotaOneZero_sub_iotaZeroOne hJ.1 x,
        one_tmul_eq_half_iotaOneZero_add_iotaZeroOne J x]
      simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.smul_apply, smul_eq_mul,
        hαC_tz.apply_zeroOne_left (iotaZeroOne_mem_eigenspace hJ.1 x), mul_zero, sub_zero, add_zero]
      ring
    have hright : αC (ι x) (ι (J y)) = Complex.I * αC (ι x) (ι y) := by
      change αC (ι x) ((1 : ℂ) ⊗ₜ[ℝ] J y) = Complex.I * αC (ι x) ((1 : ℂ) ⊗ₜ[ℝ] y)
      rw [one_tmul_J_eq_half_I_iotaOneZero_sub_iotaZeroOne hJ.1 y,
        one_tmul_eq_half_iotaOneZero_add_iotaZeroOne J y]
      simp only [map_sub, map_add, map_smul, smul_eq_mul,
        hαC_tz.2 _ _ (iotaZeroOne_mem_eigenspace hJ.1 y), mul_zero, sub_zero, add_zero]
      ring
    rw [hleft, hright]; norm_num; ring
  let σℂ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ :=
    ∑ j : Fin n, (4⁻¹ : ℝ) • strongPPAtom (coordOneForm j)
  have hσℂ_pos : IsStrongNonnegPPForm L_J 1 σℂ :=
    IsStrongNonnegPPForm.sum _ fun j _ ↦
      (isStrongNonnegPPForm_strongPPAtom (isOfType_coordOneForm j)).smul_nonneg (by norm_num)
  have hσℂ_eval (x y : L) :
      σℂ ![fe x, fe y] = (fundamentalForm J g).baseChange ℂ (ι x) (ι y) := by
    rw [he.fundamentalForm_baseChange_eq hJ.1 hg (ι x) (ι y)]
    simp only [σℂ, ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
      strongPPAtom_coordOneForm_apply, ι, TensorProduct.mk_apply]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [coframe_one_tmul_eq_half_frameEquiv hJ.1 he.isFrame,
      coframe_one_tmul_eq_half_frameEquiv hJ.1 he.isFrame,
      conjCoframe_one_tmul_eq_half_star_frameEquiv hJ.1 he.isFrame,
      conjCoframe_one_tmul_eq_half_star_frameEquiv hJ.1 he.isFrame]
    simp only [Complex.real_smul]; push_cast; ring
  -- Step 3: Pull back `ΩE = α + σℂ + conjForm α` to `L` and verify `d ΩL = 0`.
  let ΩE : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ := α + σℂ + conjForm α
  let ΩL : L [⋀^Fin 2]→ₗ[ℝ] ℂ := ΩE.toAlternatingMap.compLinearMap fe.toLinearMap
  have hΩL_eval (x y : L) :
      ΩL ![x, y] = (αC + (fundamentalForm J g).baseChange ℂ + conjBilinForm αC) (ι x) (ι y) := by
    have hfe : fe ∘ ![x, y] = ![fe x, fe y] := by ext k; fin_cases k <;> rfl
    have h1 : ΩL ![x, y] = α ![fe x, fe y] + σℂ ![fe x, fe y] + star (α ![fe x, fe y]) := by
      change ΩE (fe ∘ ![x, y]) = _; rw [hfe]; rfl
    rw [h1, hα_eval, hσℂ_eval, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    simp only [LinearMap.add_apply, conjBilinForm_apply, ι, TensorProduct.mk_apply,
      TauCeti.tmulConj_tmul, map_one]
  have hdΩL : TauCeti.LieModule.Cohomology.d ℝ L (TrivialLieModule ℝ L ℂ) 2 ΩL = 0 := by
    let ΩLT : L [⋀^Fin 2]→ₗ[ℝ] TrivialLieModule ℝ L ℂ := ΩL
    change TauCeti.LieModule.Cohomology.d ℝ L (TrivialLieModule ℝ L ℂ) 2 ΩLT = 0
    ext v
    have hv : v = ![v 0, v 1, v 2] := (FinVec.etaExpand_eq v).symm
    rw [hv, ← TauCeti.LieModule.Cohomology.d₂₃_twoCochainEquiv]
    simp only [LieModule.Cohomology.d₂₃_apply, trivial_lie_zero, sub_self, add_zero, zero_sub,
      TauCeti.LieModule.Cohomology.twoCochainEquiv_apply, zero_apply]
    change -ΩL ![⁅v 0, v 1⁆, v 2] + ΩL ![⁅v 0, v 2⁆, v 1] - ΩL ![⁅v 1, v 2⁆, v 0] = 0
    have hskew : ΩL ![⁅v 0, v 2⁆, v 1] = -ΩL ![⁅v 2, v 0⁆, v 1] := by
      have hupd : Function.update (![⁅v 2, v 0⁆, v 1] : Fin 2 → L) 0 (-⁅v 2, v 0⁆) =
          ![⁅v 0, v 2⁆, v 1] := by ext k; fin_cases k <;> simp [lie_skew]
      rw [← hupd, ΩL.map_update_neg,
        show Function.update (![⁅v 2, v 0⁆, v 1] : Fin 2 → L) 0 ⁅v 2, v 0⁆ = ![⁅v 2, v 0⁆, v 1] by
          ext k; fin_cases k <;> rfl]
    rw [hskew, hΩL_eval, hΩL_eval, hΩL_eval]
    have hc := LinearMap.BilinForm.isLieTwoCocycle_iff.mp hΩC_coc (ι (v 0)) (ι (v 1)) (ι (v 2))
    simp only [ι, TensorProduct.mk_apply, LieAlgebra.ExtendScalars.bracket_tmul, one_mul] at hc ⊢
    linear_combination -hc
  -- Step 4: Express `ΦL` (pullback of `strongPPAtom (coordOneForm i₀)`) as `d η`.
  let ΦE : (Fin n → ℂ) [⋀^Fin (2 * 1)]→L[ℝ] ℂ := strongPPAtom (coordOneForm i₀)
  let ΦL : L [⋀^Fin 2]→ₗ[ℝ] ℂ := ΦE.toAlternatingMap.compLinearMap fe.toLinearMap
  have hstar_ne : star (structD hJ.1 he.isFrame i₀ i₁ i₀) ≠ 0 := star_ne_zero.mpr hD_ne
  let c₀ : ℂ := -(4 * Complex.I) / star (structD hJ.1 he.isFrame i₀ i₁ i₀)
  let η : L [⋀^Fin 1]→ₗ[ℝ] ℂ :=
    ofSubsingleton ℝ L ℂ (0 : Fin 1)
      ((LinearMap.mul ℝ ℂ c₀).comp ((coframe hJ.1 he.isFrame i₁).restrictScalars ℝ ∘ₗ ι))
  have hdη : TauCeti.LieModule.Cohomology.d ℝ L (TrivialLieModule ℝ L ℂ) 1 η = ΦL := by
    let ηT : L [⋀^Fin 1]→ₗ[ℝ] TrivialLieModule ℝ L ℂ := η
    change TauCeti.LieModule.Cohomology.d ℝ L (TrivialLieModule ℝ L ℂ) 1 ηT = ΦL
    ext v
    have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm
    rw [hv]
    have hΦL_eval : ΦL ![v 0, v 1] = ΦE ![fe (v 0), fe (v 1)] := by
      change ΦE (fe ∘ ![v 0, v 1]) = _; congr 1; ext k; fin_cases k <;> rfl
    have hd1 := congrArg (fun f : LieModule.Cohomology.twoCochain ℝ L (TrivialLieModule ℝ L ℂ) ↦
      f (v 0) (v 1)) (TauCeti.LieModule.Cohomology.twoCochainEquiv_d_one (R := ℝ) (L := L)
        (M := TrivialLieModule ℝ L ℂ) ηT)
    rw [TauCeti.LieModule.Cohomology.twoCochainEquiv_apply,
      LieModule.Cohomology.d₁₂_apply_apply_ofTrivial,
      TauCeti.LieModule.Cohomology.oneCochainEquiv_apply] at hd1
    change (TauCeti.LieModule.Cohomology.d ℝ L (TrivialLieModule ℝ L ℂ) 1 ηT) ![v 0, v 1] =
      ΦL ![v 0, v 1]
    rw [hd1, hΦL_eval]
    have hη_eq : -(ηT ![⁅v 0, v 1⁆] : ℂ) =
        c₀ * (-coframe hJ.1 he.isFrame i₁ ⁅ι (v 0), ι (v 1)⁆) := by
      change -(c₀ * coframe hJ.1 he.isFrame i₁ ((1 : ℂ) ⊗ₜ[ℝ] ⁅v 0, v 1⁆)) = _
      simp only [ι, TensorProduct.mk_apply, LieAlgebra.ExtendScalars.bracket_tmul, one_mul]; ring
    change -(ηT ![⁅v 0, v 1⁆] : ℂ) = ΦE ![fe (v 0), fe (v 1)]
    rw [hη_eq, chevalleyDerivOne_coframe hJ he.isFrame i₁ (ι (v 0)) (ι (v 1))]
    have hC0 : ∑ j : Fin n, ∑ k : Fin n,
        (2 : ℂ)⁻¹ * structC hJ.1 he.isFrame i₁ j k *
          (coframe hJ.1 he.isFrame j (ι (v 0)) * coframe hJ.1 he.isFrame k (ι (v 1)) -
            coframe hJ.1 he.isFrame j (ι (v 1)) * coframe hJ.1 he.isFrame k (ι (v 0))) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ by rw [hC j k]; ring
    have hD1 : ∑ j : Fin n, ∑ k : Fin n,
        star (structD hJ.1 he.isFrame j i₁ k) *
          (coframe hJ.1 he.isFrame j (ι (v 0)) * conjCoframe hJ.1 he.isFrame k (ι (v 1)) -
            coframe hJ.1 he.isFrame j (ι (v 1)) * conjCoframe hJ.1 he.isFrame k (ι (v 0))) =
        star (structD hJ.1 he.isFrame i₀ i₁ i₀) *
          (coframe hJ.1 he.isFrame i₀ (ι (v 0)) * conjCoframe hJ.1 he.isFrame i₀ (ι (v 1)) -
            coframe hJ.1 he.isFrame i₀ (ι (v 1)) * conjCoframe hJ.1 he.isFrame i₀ (ι (v 0))) := by
      rw [Finset.sum_eq_single i₀]
      · rw [Finset.sum_eq_single i₀]
        · intro k _ hki; rw [hD_zero i₀ k (Or.inr hki), star_zero, zero_mul]
        · intro hi; exact absurd (Finset.mem_univ i₀) hi
      · intro j _ hji
        exact Finset.sum_eq_zero fun k _ ↦ by rw [hD_zero j k (Or.inl hji), star_zero, zero_mul]
      · intro hi; exact absurd (Finset.mem_univ i₀) hi
    rw [hC0, neg_zero, zero_sub, hD1, show ΦE ![fe (v 0), fe (v 1)] =
        Complex.I * (fe (v 0) i₀ * star (fe (v 1) i₀) - fe (v 1) i₀ * star (fe (v 0) i₀)) from
      strongPPAtom_coordOneForm_apply i₀ (fe (v 0)) (fe (v 1))]
    simp only [ι, TensorProduct.mk_apply]
    rw [coframe_one_tmul_eq_half_frameEquiv hJ.1 he.isFrame,
      coframe_one_tmul_eq_half_frameEquiv hJ.1 he.isFrame,
      conjCoframe_one_tmul_eq_half_star_frameEquiv hJ.1 he.isFrame,
      conjCoframe_one_tmul_eq_half_star_frameEquiv hJ.1 he.isFrame]
    dsimp only [c₀]; field_simp [hstar_ne]; ring
  -- Step 5: Show `ΦL ∧ ΩL^(n - 1) = 0` via unimodular top-degree vanishing.
  have htop_zero : wedge ΦL (wedgePow ΩL (n - 1)) = 0 := by
    have hd_pow : TauCeti.LieModule.Cohomology.d ℝ L (TrivialLieModule ℝ L ℂ) (2 * (n - 1))
        (wedgePow ΩL (n - 1)) = 0 := chevalley_d_wedgePow_eq_zero hdΩL (n - 1)
    have hleib := chevalley_d_wedge η (wedgePow ΩL (n - 1))
    have hzero_top : (TauCeti.LieModule.Cohomology.d ℝ L (TrivialLieModule ℝ L ℂ)
        (1 + 2 * (n - 1)) (wedge η (wedgePow ΩL (n - 1))) :
        L [⋀^Fin (1 + 2 * (n - 1) + 1)]→ₗ[ℝ] ℂ) = 0 :=
      chevalley_d_top_eq_zero (by omega) _
    have h1 : (TauCeti.LieModule.Cohomology.d ℝ L (TrivialLieModule ℝ L ℂ) 1 η :
        L [⋀^Fin 2]→ₗ[ℝ] ℂ) = ΦL := hdη
    have h2 : (TauCeti.LieModule.Cohomology.d ℝ L (TrivialLieModule ℝ L ℂ) (2 * (n - 1))
        (wedgePow ΩL (n - 1)) : L [⋀^Fin (2 * (n - 1) + 1)]→ₗ[ℝ] ℂ) = 0 := hd_pow
    have h0 : (wedge ΦL (wedgePow ΩL (n - 1))).domDomCongr
          (finCongr (show 2 + 2 * (n - 1) = 1 + 2 * (n - 1) + 1 by omega)) +
        (-1 : ℤ) ^ 1 • wedge η (0 : L [⋀^Fin (2 * (n - 1) + 1)]→ₗ[ℝ] ℂ) =
        (wedge ΦL (wedgePow ΩL (n - 1))).domDomCongr
          (finCongr (show 2 + 2 * (n - 1) = 1 + 2 * (n - 1) + 1 by omega)) := by
      rw [wedge_zero_right, smul_zero, add_zero]
    have hrhs := (congrArg₂ (fun a b ↦
      (wedge a (wedgePow ΩL (n - 1))).domDomCongr
          (finCongr (show 2 + 2 * (n - 1) = 1 + 2 * (n - 1) + 1 by omega)) +
        (-1 : ℤ) ^ 1 • wedge η b) h1 h2).trans h0
    have hdom0 : (wedge ΦL (wedgePow ΩL (n - 1))).domDomCongr
        (finCongr (show 2 + 2 * (n - 1) = 1 + 2 * (n - 1) + 1 by omega)) = 0 :=
      hrhs.symm.trans (hleib.symm.trans hzero_top)
    exact (domDomCongrEquiv
      (finCongr (show 2 + 2 * (n - 1) = 1 + 2 * (n - 1) + 1 by omega))).injective
      (hdom0.trans (domDomCongr_zero _).symm)
  -- Step 6: Contradict strict pointwise positivity on `Fin n → ℂ`.
  let e_std : Fin n → (Fin n → ℂ) := fun j ↦ Pi.single j (1 : ℂ)
  have hpos : 0 < (((GradedEvenForm.single 1 ΦE *
      (GradedEvenForm.single 1 ΩE) ^ (n - 1)).coeff n) (interleaveJ L_J e_std)).re :=
    lt_of_lt_of_le (diag_atom_mul_sum_pow_pos i₀)
      (gradedEvenForm_hs_le hLJ (by omega)
        (isStrongNonnegPPForm_strongPPAtom (isOfType_coordOneForm i₀)) hσℂ_pos hα_type e_std)
  have hval_zero :
      ((GradedEvenForm.single 1 ΦE * (GradedEvenForm.single 1 ΩE) ^ (n - 1)).coeff n)
        (interleaveJ L_J e_std) = 0 := by
    have hbridge := toAlternatingMap_single_mul_pow_coeff (p := 1) (k := n - 1) (n := n)
      (by omega) ΦE ΩE
    have hpull := congrArg (fun f : (Fin n → ℂ) [⋀^Fin (2 * n)]→ₗ[ℝ] ℂ ↦
      f (fe ∘ (fe.symm ∘ interleaveJ L_J e_std))) hbridge
    have hcomp_id : fe ∘ (fe.symm ∘ interleaveJ L_J e_std) = interleaveJ L_J e_std := by
      ext j; simp
    rw [hcomp_id] at hpull
    change ((GradedEvenForm.single 1 ΦE * (GradedEvenForm.single 1 ΩE) ^ (n - 1)).coeff n)
      (interleaveJ L_J e_std) = _ at hpull
    rw [hpull, domDomCongr_apply]
    have hw_pull : wedge ΦE.toAlternatingMap (wedgePow ΩE.toAlternatingMap (n - 1))
        ((fe ∘ (fe.symm ∘ interleaveJ L_J e_std)) ∘ finCongr (by omega)) =
        (wedge ΦL (wedgePow ΩL (n - 1)))
          ((fe.symm ∘ interleaveJ L_J e_std) ∘ finCongr (by omega)) := by
      have h1 : (wedge ΦE.toAlternatingMap (wedgePow ΩE.toAlternatingMap (n - 1))).compLinearMap
          fe.toLinearMap = wedge ΦL (wedgePow ΩL (n - 1)) := by
        rw [wedge_compLinearMap, wedgePow_compLinearMap]
      rw [← h1]; rfl
    rw [← hcomp_id, hw_pull, htop_zero, zero_apply]
  rw [hval_zero, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

end UnimodularObstruction

end
end Papers.arxiv_2410_04791
