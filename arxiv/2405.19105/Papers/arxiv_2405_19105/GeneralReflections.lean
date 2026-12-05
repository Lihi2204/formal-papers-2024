module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Albano, Marzia Mazzotta, Paola
   Stefanelli, "Reflections to set-theoretic solutions of the Yang-Baxter equation",
   arXiv:2405.19105, https://arxiv.org/abs/2405.19105, DOI:
   https://doi.org/10.1016/j.jalgebra.2025.03.034. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19105.BijectiveNondegenerate
public import Papers.arxiv_2405_19105.DihedralIdempotent

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases

/-!
# General Reflection Conjugations and Section 4 Closing Examples

This module formalizes the second half of Section 4 of Andrea Albano, Marzia Mazzotta, and Paola
Stefanelli, *Reflections to set-theoretic solutions of the Yang-Baxter equation*
(`arXiv:2405.19105`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

It covers the general sandwich construction $\varphi \circ \kappa \circ \psi$
(`\label{prop:gen_caseLV22}`), its involutive specialization recovering `[LeVe22, Proposition 3.5]`,
the eight-element `GAP` example (`128` reflections in total, `64` neither $\lambda$-centralizing
nor $\rho$-invariant and all recovered via `\label{prop:gen_caseLV22}` with repaired
$\kappa' = 12665522$), and the twisted rack-automorphism solution class
$r(x, y) = (\varphi(y), L_y(\varphi^{-1}(x)))$ together with its dihedral quandle witness.

## Main declarations

- `Papers.«arxiv-2405.19105».r_comp_prodMap_id_eq_iff`,
  `Papers.«arxiv-2405.19105».prodMap_id_comp_r_eq_iff`,
  `Papers.«arxiv-2405.19105».isReflection_comp_of_centralizing_invariant`:
  Theorem `\label{prop:gen_caseLV22}` and its involutive remark.
- `Papers.«arxiv-2405.19105».ex8Sol`, `Papers.«arxiv-2405.19105».isNondegenerateYBESolution_ex8Sol`,
  `Papers.«arxiv-2405.19105».isReflection_ex8Sol_iff`,
  `Papers.«arxiv-2405.19105».card_reflectionSet_ex8Sol`,
  `Papers.«arxiv-2405.19105».card_neither_reflection_ex8Sol`:
  the eight-element Section 4 example, exact 128/64 counts, and `\label{prop:gen_caseLV22}`
  recovery.
- `Papers.«arxiv-2405.19105».rackAutTwistSol`,
  `Papers.«arxiv-2405.19105».isNondegenerateYBESolution_rackAutTwistSol`,
  `Papers.«arxiv-2405.19105».isReflection_rackAutTwistSol_iff`,
  `Papers.«arxiv-2405.19105».dihedralShiftAut`:
  rack automorphism twist solutions and dihedral quandle example.

## Source notes

In the Section 4 eight-element example, the printed recovery formula uses $\kappa = 12556611$
(`![0, 1, 4, 4, 5, 5, 0, 0]`, equal to $\kappa_4$), for which $\varphi \circ \kappa_4 \circ
\varphi = 12665522 \neq \kappa_4$; taking $\kappa' = 12665522$ (`![0, 1, 5, 5, 4, 4, 1, 1]`)
gives $\varphi \circ \kappa' \circ \varphi = \kappa_4$.
-/

@[expose] public section

namespace Papers.arxiv_2405_19105

open YangBaxter
open scoped Quandles
open scoped Papers.arxiv_2405_19105

/-! ### General Sandwich Construction (`prop:gen_caseLV22`) and Involutive Remark -/

section GeneralCaseLV22
variable {X : Type*}

/-- A map $\varphi : X \to X$ satisfies $r \circ (\mathrm{id}_X \times \varphi) =
(\varphi \times \mathrm{id}_X) \circ r$ iff $\varphi$ is $\lambda$-centralizing and
$\rho$-invariant (`\label{prop:gen_caseLV22}`). -/
theorem r_comp_prodMap_id_eq_iff (r : X × X → X × X) (φ : X → X) :
    r ∘ Prod.map id φ = Prod.map φ id ∘ r ↔
      IsLambdaCentralizing r φ ∧ IsRhoInvariant r φ := by
  constructor
  · intro h
    refine ⟨fun x y ↦ ?_, fun y x ↦ ?_⟩
    · simpa only [Function.comp_apply, Prod.map_apply, Prod.map_fst, id_eq, ybeLeft_apply] using
        congr_arg Prod.fst (congr_fun h (x, y))
    · simpa only [Function.comp_apply, Prod.map_apply, Prod.map_snd, id_eq, ybeRight_apply] using
        congr_arg Prod.snd (congr_fun h (x, y))
  · rintro ⟨hlam, hrho⟩
    funext ⟨x, y⟩
    simp only [Function.comp_apply, Prod.map_apply, id_eq]
    exact Prod.ext (hlam x y) (hrho y x)

/-- A map $\varphi : X \to X$ satisfies $(\mathrm{id}_X \times \varphi) \circ r =
r \circ (\varphi \times \mathrm{id}_X)$ iff $\varphi$ is $\rho$-centralizing and
$\lambda$-invariant (`\label{prop:gen_caseLV22}`). -/
theorem prodMap_id_comp_r_eq_iff (r : X × X → X × X) (φ : X → X) :
    Prod.map id φ ∘ r = r ∘ Prod.map φ id ↔
      IsRhoCentralizing r φ ∧ IsLambdaInvariant r φ := by
  constructor
  · intro h
    refine ⟨fun y x ↦ ?_, fun x y ↦ ?_⟩
    · simpa only [Function.comp_apply, Prod.map_apply, Prod.map_snd, id_eq, ybeRight_apply] using
        (congr_arg Prod.snd (congr_fun h (x, y))).symm
    · simpa only [Function.comp_apply, Prod.map_apply, Prod.map_fst, id_eq, ybeLeft_apply] using
        (congr_arg Prod.fst (congr_fun h (x, y))).symm
  · rintro ⟨hrho, hlam⟩
    funext ⟨x, y⟩
    simp only [Function.comp_apply, Prod.map_apply, id_eq]
    exact Prod.ext (hlam x y).symm (hrho y x).symm

/-- Left and right reflection composition factorizations from `\label{prop:gen_caseLV22}`. -/
theorem comp_reflection_factorizations {r : X × X → X × X} {φ ψ : X → X}
    (hφ1 : IsLambdaCentralizing r φ) (hφ2 : IsRhoCentralizing r φ)
    (hφ3 : IsLambdaInvariant r φ) (hφ4 : IsRhoInvariant r φ)
    (hψ1 : IsLambdaCentralizing r ψ) (hψ2 : IsRhoCentralizing r ψ)
    (hψ3 : IsLambdaInvariant r ψ) (hψ4 : IsRhoInvariant r ψ)
    (κ : X → X) :
    (r ∘ Prod.map id (φ ∘ κ ∘ ψ) ∘ r ∘ Prod.map id (φ ∘ κ ∘ ψ) =
      Prod.map φ φ ∘ (r ∘ Prod.map id κ ∘ r ∘ Prod.map id κ) ∘ Prod.map ψ ψ) ∧
    (Prod.map id (φ ∘ κ ∘ ψ) ∘ r ∘ Prod.map id (φ ∘ κ ∘ ψ) ∘ r =
      Prod.map φ φ ∘ (Prod.map id κ ∘ r ∘ Prod.map id κ ∘ r) ∘ Prod.map ψ ψ) := by
  have hφL : r ∘ Prod.map id φ = Prod.map φ id ∘ r :=
    (r_comp_prodMap_id_eq_iff r φ).mpr ⟨hφ1, hφ4⟩
  have hφR : Prod.map id φ ∘ r = r ∘ Prod.map φ id :=
    (prodMap_id_comp_r_eq_iff r φ).mpr ⟨hφ2, hφ3⟩
  have hψL : r ∘ Prod.map id ψ = Prod.map ψ id ∘ r :=
    (r_comp_prodMap_id_eq_iff r ψ).mpr ⟨hψ1, hψ4⟩
  have hψR : Prod.map id ψ ∘ r = r ∘ Prod.map ψ id :=
    (prodMap_id_comp_r_eq_iff r ψ).mpr ⟨hψ2, hψ3⟩
  have hφ_diag' : Prod.map id φ ∘ Prod.map φ id = Prod.map φ φ := rfl
  have hψ_diag : Prod.map ψ id ∘ Prod.map id ψ = Prod.map ψ ψ := rfl
  have hψ_diag' : Prod.map id ψ ∘ Prod.map ψ id = Prod.map ψ ψ := rfl
  have hκ_ψL : Prod.map id κ ∘ Prod.map ψ id = Prod.map ψ id ∘ Prod.map id κ := rfl
  have hκ_φR : Prod.map id κ ∘ Prod.map φ id = Prod.map φ id ∘ Prod.map id κ := rfl
  refine ⟨?_, ?_⟩
  · calc r ∘ Prod.map id (φ ∘ κ ∘ ψ) ∘ r ∘ Prod.map id (φ ∘ κ ∘ ψ)
        = (r ∘ Prod.map id φ) ∘ Prod.map id κ ∘ (Prod.map id ψ ∘ r) ∘
            Prod.map id φ ∘ Prod.map id κ ∘ Prod.map id ψ := rfl
      _ = (Prod.map φ id ∘ r) ∘ Prod.map id κ ∘ (r ∘ Prod.map ψ id) ∘
            Prod.map id φ ∘ Prod.map id κ ∘ Prod.map id ψ := by rw [hφL, hψR]
      _ = Prod.map φ id ∘ r ∘ Prod.map id κ ∘ (r ∘ Prod.map id φ) ∘
            Prod.map ψ id ∘ Prod.map id κ ∘ Prod.map id ψ := rfl
      _ = Prod.map φ id ∘ r ∘ Prod.map id κ ∘ (Prod.map φ id ∘ r) ∘
            Prod.map ψ id ∘ Prod.map id κ ∘ Prod.map id ψ := by rw [hφL]
      _ = Prod.map φ id ∘ r ∘ (Prod.map id κ ∘ Prod.map φ id) ∘ r ∘
            (Prod.map ψ id ∘ Prod.map id κ) ∘ Prod.map id ψ := rfl
      _ = Prod.map φ id ∘ r ∘ (Prod.map φ id ∘ Prod.map id κ) ∘ r ∘
            (Prod.map id κ ∘ Prod.map ψ id) ∘ Prod.map id ψ := by rw [hκ_φR, ← hκ_ψL]
      _ = Prod.map φ id ∘ (r ∘ Prod.map φ id) ∘ Prod.map id κ ∘ r ∘
            Prod.map id κ ∘ (Prod.map ψ id ∘ Prod.map id ψ) := rfl
      _ = Prod.map φ id ∘ (Prod.map id φ ∘ r) ∘ Prod.map id κ ∘ r ∘
            Prod.map id κ ∘ Prod.map ψ ψ := by rw [← hφR, hψ_diag]
      _ = Prod.map φ φ ∘ (r ∘ Prod.map id κ ∘ r ∘ Prod.map id κ) ∘ Prod.map ψ ψ := rfl
  · calc Prod.map id (φ ∘ κ ∘ ψ) ∘ r ∘ Prod.map id (φ ∘ κ ∘ ψ) ∘ r
        = Prod.map id φ ∘ Prod.map id κ ∘ (Prod.map id ψ ∘ r) ∘
            Prod.map id φ ∘ Prod.map id κ ∘ (Prod.map id ψ ∘ r) := rfl
      _ = Prod.map id φ ∘ Prod.map id κ ∘ (r ∘ Prod.map ψ id) ∘
            Prod.map id φ ∘ Prod.map id κ ∘ (r ∘ Prod.map ψ id) := by rw [hψR]
      _ = Prod.map id φ ∘ Prod.map id κ ∘ (r ∘ Prod.map id φ) ∘
            (Prod.map ψ id ∘ Prod.map id κ) ∘ r ∘ Prod.map ψ id := rfl
      _ = Prod.map id φ ∘ Prod.map id κ ∘ (Prod.map φ id ∘ r) ∘
            (Prod.map id κ ∘ Prod.map ψ id) ∘ r ∘ Prod.map ψ id := by rw [hφL, ← hκ_ψL]
      _ = Prod.map id φ ∘ (Prod.map id κ ∘ Prod.map φ id) ∘ r ∘
            Prod.map id κ ∘ (Prod.map ψ id ∘ r) ∘ Prod.map ψ id := rfl
      _ = Prod.map id φ ∘ (Prod.map φ id ∘ Prod.map id κ) ∘ r ∘
            Prod.map id κ ∘ (r ∘ Prod.map id ψ) ∘ Prod.map ψ id := by rw [hκ_φR, ← hψL]
      _ = (Prod.map id φ ∘ Prod.map φ id) ∘ (Prod.map id κ ∘ r ∘ Prod.map id κ ∘ r) ∘
            (Prod.map id ψ ∘ Prod.map ψ id) := rfl
      _ = Prod.map φ φ ∘ (Prod.map id κ ∘ r ∘ Prod.map id κ ∘ r) ∘ Prod.map ψ ψ := by
            rw [hφ_diag', hψ_diag']

/-- Theorem `\label{prop:gen_caseLV22}`: if $\kappa$ is a reflection for $r$ and $\varphi, \psi$
are $\lambda,\rho$-centralizing and $\lambda,\rho$-invariant, then $\varphi \circ \kappa \circ
\psi$ is a reflection for $r$. -/
theorem isReflection_comp_of_centralizing_invariant {r : X × X → X × X} {κ φ ψ : X → X}
    (hκ : IsReflection r κ)
    (hφ1 : IsLambdaCentralizing r φ) (hφ2 : IsRhoCentralizing r φ)
    (hφ3 : IsLambdaInvariant r φ) (hφ4 : IsRhoInvariant r φ)
    (hψ1 : IsLambdaCentralizing r ψ) (hψ2 : IsRhoCentralizing r ψ)
    (hψ3 : IsLambdaInvariant r ψ) (hψ4 : IsRhoInvariant r ψ) :
    IsReflection r (φ ∘ κ ∘ ψ) := by
  have ⟨hL, hR⟩ := comp_reflection_factorizations hφ1 hφ2 hφ3 hφ4 hψ1 hψ2 hψ3 hψ4 κ
  rw [isReflection_iff] at hκ ⊢
  rw [hL, hR, hκ]

/-- Remark after `\label{prop:gen_caseLV22}`: for an involutive map $r$,
$r \circ (\mathrm{id} \times \varphi) = (\varphi \times \mathrm{id}) \circ r$ iff
$(\mathrm{id} \times \varphi) \circ r = r \circ (\varphi \times \mathrm{id})$. -/
theorem r_comp_prodMap_id_iff_prodMap_id_comp_r_of_involutive {r : X × X → X × X}
    (hinv : Function.Involutive r) (φ : X → X) :
    (r ∘ Prod.map id φ = Prod.map φ id ∘ r) ↔
      (Prod.map id φ ∘ r = r ∘ Prod.map φ id) := by
  have hrr : r ∘ r = id := funext hinv
  constructor
  · intro h
    calc Prod.map id φ ∘ r
        = (r ∘ r) ∘ Prod.map id φ ∘ r := by rw [hrr, Function.id_comp]
      _ = r ∘ (r ∘ Prod.map id φ) ∘ r := rfl
      _ = r ∘ (Prod.map φ id ∘ r) ∘ r := by rw [h]
      _ = r ∘ Prod.map φ id ∘ (r ∘ r) := rfl
      _ = r ∘ Prod.map φ id := by rw [hrr, Function.comp_id]
  · intro h
    calc r ∘ Prod.map id φ
        = r ∘ Prod.map id φ ∘ (r ∘ r) := by rw [hrr, Function.comp_id]
      _ = r ∘ (Prod.map id φ ∘ r) ∘ r := rfl
      _ = r ∘ (r ∘ Prod.map φ id) ∘ r := by rw [h]
      _ = (r ∘ r) ∘ Prod.map φ id ∘ r := rfl
      _ = Prod.map φ id ∘ r := by rw [hrr, Function.id_comp]

/-- Remark after `\label{prop:gen_caseLV22}`: for an involutive solution, $\lambda$-centralizing
and $\rho$-invariance is equivalent to $\rho$-centralizing and $\lambda$-invariance (without
requiring non-degeneracy). -/
theorem isLambdaCentralizing_and_isRhoInvariant_iff_of_involutive {r : X × X → X × X}
    (hinv : IsInvolutiveYBESolution r) (φ : X → X) :
    (IsLambdaCentralizing r φ ∧ IsRhoInvariant r φ) ↔
      (IsRhoCentralizing r φ ∧ IsLambdaInvariant r φ) := by
  rw [← r_comp_prodMap_id_eq_iff, ← prodMap_id_comp_r_eq_iff]
  exact r_comp_prodMap_id_iff_prodMap_id_comp_r_of_involutive hinv.2 φ

/-- Involutive specialization of `\label{prop:gen_caseLV22}` (`[LeVe22, Proposition 3.5]`):
for an involutive solution, $\lambda$-centralizing and $\rho$-invariance of $\varphi, \psi$
suffice. -/
theorem isReflection_comp_of_involutive {r : X × X → X × X}
    (hinv : IsInvolutiveYBESolution r) {κ φ ψ : X → X} (hκ : IsReflection r κ)
    (hφ1 : IsLambdaCentralizing r φ) (hφ4 : IsRhoInvariant r φ)
    (hψ1 : IsLambdaCentralizing r ψ) (hψ4 : IsRhoInvariant r ψ) :
    IsReflection r (φ ∘ κ ∘ ψ) := by
  have ⟨hφ2, hφ3⟩ :=
    (isLambdaCentralizing_and_isRhoInvariant_iff_of_involutive hinv φ).mp ⟨hφ1, hφ4⟩
  have ⟨hψ2, hψ3⟩ :=
    (isLambdaCentralizing_and_isRhoInvariant_iff_of_involutive hinv ψ).mp ⟨hψ1, hψ4⟩
  exact isReflection_comp_of_centralizing_invariant hκ hφ1 hφ2 hφ3 hφ4 hψ1 hψ2 hψ3 hψ4

end GeneralCaseLV22

/-! ### Eight-Element `GAP` Example (Section 4) -/

section EightElementExample

/-- Permutation `(2 4)(3 5)(6 7)` on `Fin 8` (corresponding to `(35)(46)(78)` on `{1, ..., 8}`). -/
def ex8LamEven : Equiv.Perm (Fin 8) :=
  ⟨![0, 1, 4, 5, 2, 3, 7, 6], ![0, 1, 4, 5, 2, 3, 7, 6], by decide, by decide⟩

/-- Permutation `(2 5 3 4)` on `Fin 8` (corresponding to `(3645)` on `{1, ..., 8}`). -/
def ex8Rho34 : Equiv.Perm (Fin 8) :=
  ⟨![0, 1, 5, 4, 2, 3, 6, 7], ![0, 1, 4, 5, 3, 2, 6, 7], by decide, by decide⟩

/-- Permutation `(2 4 3 5)` on `Fin 8` (corresponding to `(3546)` on `{1, ..., 8}`). -/
def ex8Rho56 : Equiv.Perm (Fin 8) :=
  ⟨![0, 1, 4, 5, 3, 2, 6, 7], ![0, 1, 5, 4, 2, 3, 6, 7], by decide, by decide⟩

/-- Permutation `(2 3)(4 5)` on `Fin 8` (corresponding to `(34)(56)` on `{1, ..., 8}`). -/
def ex8Rho78 : Equiv.Perm (Fin 8) :=
  ⟨![0, 1, 3, 2, 5, 4, 6, 7], ![0, 1, 3, 2, 5, 4, 6, 7], by decide, by decide⟩

/-- Left translation permutations $\lambda_x \in \mathrm{Sym}(\mathrm{Fin}\ 8)$ for the Section 4
eight-element example ($0, \dots, 7$ correspond to $1, \dots, 8$). -/
def ex8Lam : Fin 8 → Equiv.Perm (Fin 8)
  | 0 | 1 | 6 | 7 => 1
  | 2 | 3 | 4 | 5 => ex8LamEven

/-- Right translation permutations $\rho_y \in \mathrm{Sym}(\mathrm{Fin}\ 8)$ for the Section 4
eight-element example. -/
def ex8Rho : Fin 8 → Equiv.Perm (Fin 8)
  | 0 | 1 => 1
  | 2 | 3 => ex8Rho34
  | 4 | 5 => ex8Rho56
  | 6 | 7 => ex8Rho78

/-- The eight-element bijective non-degenerate solution from Section 4. -/
def ex8Sol (p : Fin 8 × Fin 8) : Fin 8 × Fin 8 :=
  (ex8Lam p.1 p.2, ex8Rho p.2 p.1)

lemma ex8Sol_def (p : Fin 8 × Fin 8) : ex8Sol p = (ex8Lam p.1 p.2, ex8Rho p.2 p.1) := rfl
@[simp, grind =] lemma ex8Sol_apply (x y : Fin 8) :
    ex8Sol (x, y) = (ex8Lam x y, ex8Rho y x) := rfl
@[grind =] lemma ybeLeft_ex8Sol (x y : Fin 8) : ybeLeft ex8Sol x y = ex8Lam x y := rfl
@[grind =] lemma ybeRight_ex8Sol (y x : Fin 8) : ybeRight ex8Sol y x = ex8Rho y x := rfl

/-- `ex8Sol` is a Yang--Baxter solution. -/
theorem isYBESolution_ex8Sol : IsYBESolution ex8Sol := by
  rw [isYBESolution_iff_forall]
  decide

/-- `ex8Sol` is a non-degenerate Yang--Baxter solution. -/
theorem isNondegenerateYBESolution_ex8Sol : IsNondegenerateYBESolution ex8Sol :=
  ⟨isYBESolution_ex8Sol, fun x ↦ (ex8Lam x).bijective, fun y ↦ (ex8Rho y).bijective⟩

/-- `ex8Sol` is bijective on `Fin 8 × Fin 8`. -/
theorem bijective_ex8Sol : Function.Bijective ex8Sol := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨by decide, rfl⟩

/-- $\kappa_1 = 21222211$ (`![1, 0, 1, 1, 1, 1, 0, 0]`). -/
def ex8Kappa1 : Fin 8 → Fin 8 := ![1, 0, 1, 1, 1, 1, 0, 0]
/-- $\kappa_2 = 11346578$ (`![0, 0, 2, 3, 5, 4, 6, 7]`). -/
def ex8Kappa2 : Fin 8 → Fin 8 := ![0, 0, 2, 3, 5, 4, 6, 7]
/-- $\kappa_3 = 21436578$ (`![1, 0, 3, 2, 5, 4, 6, 7]`). -/
def ex8Kappa3 : Fin 8 → Fin 8 := ![1, 0, 3, 2, 5, 4, 6, 7]
/-- $\kappa_4 = 12556611$ (`![0, 1, 4, 4, 5, 5, 0, 0]`). -/
def ex8Kappa4 : Fin 8 → Fin 8 := ![0, 1, 4, 4, 5, 5, 0, 0]
/-- $\varphi = 21436587$ (`![1, 0, 3, 2, 5, 4, 7, 6]`). -/
def ex8Phi : Fin 8 → Fin 8 := ![1, 0, 3, 2, 5, 4, 7, 6]
/-- Repaired preimage $\kappa' = 12665522$ (`![0, 1, 5, 5, 4, 4, 1, 1]`). -/
def ex8KappaPrime : Fin 8 → Fin 8 := ![0, 1, 5, 5, 4, 4, 1, 1]

lemma ex8Kappa1_def : ex8Kappa1 = ![1, 0, 1, 1, 1, 1, 0, 0] := rfl
lemma ex8Kappa2_def : ex8Kappa2 = ![0, 0, 2, 3, 5, 4, 6, 7] := rfl
lemma ex8Kappa3_def : ex8Kappa3 = ![1, 0, 3, 2, 5, 4, 6, 7] := rfl
lemma ex8Kappa4_def : ex8Kappa4 = ![0, 1, 4, 4, 5, 5, 0, 0] := rfl
lemma ex8Phi_def : ex8Phi = ![1, 0, 3, 2, 5, 4, 7, 6] := rfl
lemma ex8KappaPrime_def : ex8KappaPrime = ![0, 1, 5, 5, 4, 4, 1, 1] := rfl

/-- Verification of the four named reflections $\kappa_1, \kappa_2, \kappa_3, \kappa_4$ in the
Section 4 eight-element example. -/
theorem ex8_named_reflections_properties :
    (IsReflection ex8Sol ex8Kappa1 ∧
      IsLambdaCentralizing ex8Sol ex8Kappa1 ∧ ¬ IsRhoInvariant ex8Sol ex8Kappa1) ∧
    (IsReflection ex8Sol ex8Kappa2 ∧
      ¬ IsLambdaCentralizing ex8Sol ex8Kappa2 ∧ IsRhoInvariant ex8Sol ex8Kappa2) ∧
    (IsReflection ex8Sol ex8Kappa3 ∧
      IsLambdaCentralizing ex8Sol ex8Kappa3 ∧ IsRhoInvariant ex8Sol ex8Kappa3) ∧
    (IsReflection ex8Sol ex8Kappa4 ∧
      ¬ IsLambdaCentralizing ex8Sol ex8Kappa4 ∧ ¬ IsRhoInvariant ex8Sol ex8Kappa4) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [isReflection_iff_forall]; decide
  · rw [isLambdaCentralizing_iff]; decide
  · rw [isRhoInvariant_iff]; decide
  · rw [isReflection_iff_forall]; decide
  · rw [isLambdaCentralizing_iff]; decide
  · rw [isRhoInvariant_iff]; decide
  · rw [isReflection_iff_forall]; decide
  · rw [isLambdaCentralizing_iff]; decide
  · rw [isRhoInvariant_iff]; decide
  · rw [isReflection_iff_forall]; decide
  · rw [isLambdaCentralizing_iff]; decide
  · rw [isRhoInvariant_iff]; decide

/-- `ex8Phi` (`![1, 0, 3, 2, 5, 4, 7, 6]`) is non-identity, involutive,
$\lambda,\rho$-centralizing, $\lambda,\rho$-invariant, and recovers `ex8Kappa4` from
`ex8KappaPrime = ![0, 1, 5, 5, 4, 4, 1, 1]`. -/
theorem ex8Phi_recovery :
    ex8Phi ≠ id ∧
    Function.Involutive ex8Phi ∧
    IsLambdaCentralizing ex8Sol ex8Phi ∧
    IsRhoCentralizing ex8Sol ex8Phi ∧
    IsLambdaInvariant ex8Sol ex8Phi ∧
    IsRhoInvariant ex8Sol ex8Phi ∧
    IsReflection ex8Sol ex8KappaPrime ∧
    ex8Phi ∘ ex8KappaPrime ∘ ex8Phi = ex8Kappa4 := by
  refine ⟨by decide, fun x ↦ by revert x; decide,
    (isLambdaCentralizing_iff _ _).mpr (by decide),
    (isRhoCentralizing_iff _ _).mpr (by decide),
    (isLambdaInvariant_iff _ _).mpr (by decide),
    (isRhoInvariant_iff _ _).mpr (by decide),
    (isReflection_iff_forall _ _).mpr (by decide),
    by decide⟩

/-- Explicit parameter family for all 128 reflections of `ex8Sol`.
Branch A (`κ 6 = κ 7 ∈ {0, 1}`): 12 middle pairs `(κ 2, κ 4)` with `κ 2 = κ 3`, `κ 4 = κ 5`.
Branch B (`(κ 6, κ 7) ∈ {(6, 7), (7, 6)}`): 4 middle pairs `(κ 2, κ 4) ∈ {2, 3} × {4, 5}` with
`κ 3 = ex8Rho 6 (κ 2)` and `κ 5 = ex8Rho 6 (κ 4)`. -/
def isEx8ReflParam (κ : Fin 8 → Fin 8) : Prop :=
  (κ 0 = 0 ∨ κ 0 = 1) ∧ (κ 1 = 0 ∨ κ 1 = 1) ∧
  (((κ 6 = 0 ∧ κ 7 = 0) ∨ (κ 6 = 1 ∧ κ 7 = 1)) ∧
    κ 2 = κ 3 ∧ κ 4 = κ 5 ∧
    ((κ 2 = 0 ∧ κ 4 = 0) ∨ (κ 2 = 1 ∧ κ 4 = 1) ∨
     ((κ 2 = 2 ∨ κ 2 = 3) ∧ (κ 4 = 2 ∨ κ 4 = 3)) ∨
     ((κ 2 = 4 ∨ κ 2 = 5) ∧ (κ 4 = 4 ∨ κ 4 = 5)) ∨
     (κ 2 = 6 ∧ κ 4 = 7) ∨ (κ 2 = 7 ∧ κ 4 = 6))
  ∨
   ((κ 6 = 6 ∧ κ 7 = 7) ∨ (κ 6 = 7 ∧ κ 7 = 6)) ∧
    (κ 2 = 2 ∨ κ 2 = 3) ∧ (κ 4 = 4 ∨ κ 4 = 5) ∧
    κ 3 = ex8Rho 6 (κ 2) ∧ κ 5 = ex8Rho 6 (κ 4))

private lemma ex8_vector_eq (κ : Fin 8 → Fin 8) :
    κ = ![κ 0, κ 1, κ 2, κ 3, κ 4, κ 5, κ 6, κ 7] := by
  funext i; fin_cases i <;> rfl

private lemma ex8_diag_cases :
    ∀ x : Fin 8, ex8Sol (x, x) = (x, x) → x = 0 ∨ x = 1 ∨ x = 6 ∨ x = 7 := by decide

private lemma ex8_rho_zero (z : Fin 8) : ex8Rho z 0 = 0 := by revert z; decide
private lemma ex8_rho_one (z : Fin 8) : ex8Rho z 1 = 1 := by revert z; decide
private lemma ex8_rho_six (z : Fin 8) : ex8Rho z 6 = 6 := by revert z; decide
private lemma ex8_rho_seven (z : Fin 8) : ex8Rho z 7 = 7 := by revert z; decide

private lemma ex8Sol_zero_right (y : Fin 8) : ex8Sol (0, y) = (y, 0) :=
  Prod.ext rfl (ex8_rho_zero y)

private lemma ex8Sol_one_right (y : Fin 8) : ex8Sol (1, y) = (y, 1) :=
  Prod.ext rfl (ex8_rho_one y)

private lemma ex8Sol_six_right (y : Fin 8) : ex8Sol (6, y) = (y, 6) :=
  Prod.ext rfl (ex8_rho_six y)

private lemma ex8Sol_seven_right (y : Fin 8) : ex8Sol (7, y) = (y, 7) :=
  Prod.ext rfl (ex8_rho_seven y)

private lemma ex8_lhs_snd (κ : Fin 8 → Fin 8) (x y : Fin 8) :
    (ex8Sol (Prod.map id κ (ex8Sol (x, κ y)))).2 =
      ex8Rho (κ (ex8Rho (κ y) x)) (ex8Lam x (κ y)) := rfl

private lemma ex8_rhs_snd (κ : Fin 8 → Fin 8) (x y : Fin 8) :
    (Prod.map id κ (ex8Sol (Prod.map id κ (ex8Sol (x, y))))).2 =
      κ (ex8Rho (κ (ex8Rho y x)) (ex8Lam x y)) := rfl

private theorem ex8_refl_k01 {κ : Fin 8 → Fin 8} (hκ : IsReflection ex8Sol κ) :
    (κ 0 = 0 ∨ κ 0 = 1) ∧ (κ 1 = 0 ∨ κ 1 = 1) := by
  have hr := (isReflection_iff_forall ex8Sol κ).mp hκ
  have hk0 : κ 0 = 0 ∨ κ 0 = 1 := by
    have h00 := hr 0 0
    simp only [ex8Sol_zero_right, Prod.map_apply, id_eq] at h00
    have hs := congrArg Prod.snd (hr 2 0)
    rw [ex8_lhs_snd, ex8_rhs_snd] at hs
    rcases ex8_diag_cases (κ 0) h00 with h0 | h0 | h0 | h0
    · exact Or.inl h0
    · exact Or.inr h0
    · exfalso
      rw [h0] at hs
      change ex8Rho (κ (ex8Rho 6 2)) (ex8Lam 2 6) = κ (ex8Rho (κ 2) 0) at hs
      rw [show ex8Lam 2 6 = 7 from rfl, ex8_rho_seven, ex8_rho_zero, h0] at hs
      exact absurd hs (by decide)
    · exfalso
      rw [h0] at hs
      change ex8Rho (κ (ex8Rho 7 2)) (ex8Lam 2 7) = κ (ex8Rho (κ 2) 0) at hs
      rw [show ex8Lam 2 7 = 6 from rfl, ex8_rho_six, ex8_rho_zero, h0] at hs
      exact absurd hs (by decide)
  have hk1 : κ 1 = 0 ∨ κ 1 = 1 := by
    have h11 := hr 1 1
    simp only [ex8Sol_one_right, Prod.map_apply, id_eq] at h11
    have hs := congrArg Prod.snd (hr 2 1)
    rw [ex8_lhs_snd, ex8_rhs_snd] at hs
    rcases ex8_diag_cases (κ 1) h11 with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr h1
    · exfalso
      rw [h1] at hs
      change ex8Rho (κ (ex8Rho 6 2)) (ex8Lam 2 6) = κ (ex8Rho (κ 2) 1) at hs
      rw [show ex8Lam 2 6 = 7 from rfl, ex8_rho_seven, ex8_rho_one, h1] at hs
      exact absurd hs (by decide)
    · exfalso
      rw [h1] at hs
      change ex8Rho (κ (ex8Rho 7 2)) (ex8Lam 2 7) = κ (ex8Rho (κ 2) 1) at hs
      rw [show ex8Lam 2 7 = 6 from rfl, ex8_rho_six, ex8_rho_one, h1] at hs
      exact absurd hs (by decide)
  exact ⟨hk0, hk1⟩

private theorem ex8_refl_k67 {κ : Fin 8 → Fin 8} (hκ : IsReflection ex8Sol κ) :
    (κ 6 = 0 ∧ κ 7 = 0) ∨ (κ 6 = 1 ∧ κ 7 = 1) ∨
    (κ 6 = 6 ∧ κ 7 = 7) ∨ (κ 6 = 7 ∧ κ 7 = 6) := by
  have hr := (isReflection_iff_forall ex8Sol κ).mp hκ
  have h66 := hr 6 6
  simp only [ex8Sol_six_right, Prod.map_apply, id_eq] at h66
  have hs := congrArg Prod.snd (hr 2 6)
  rw [ex8_lhs_snd, ex8_rhs_snd] at hs
  change ex8Rho (κ (ex8Rho (κ 6) 2)) (ex8Lam 2 (κ 6)) =
      κ (ex8Rho (κ (ex8Rho 6 2)) (ex8Lam 2 6)) at hs
  rw [show ex8Lam 2 6 = 7 from rfl, ex8_rho_seven] at hs
  rcases ex8_diag_cases (κ 6) h66 with h6 | h6 | h6 | h6
  · rw [h6, show ex8Lam 2 0 = 0 from rfl, ex8_rho_zero] at hs
    exact Or.inl ⟨h6, hs.symm⟩
  · rw [h6, show ex8Lam 2 1 = 1 from rfl, ex8_rho_one] at hs
    exact Or.inr (Or.inl ⟨h6, hs.symm⟩)
  · rw [h6, show ex8Lam 2 6 = 7 from rfl, ex8_rho_seven] at hs
    exact Or.inr (Or.inr (Or.inl ⟨h6, hs.symm⟩))
  · rw [h6, show ex8Lam 2 7 = 6 from rfl, ex8_rho_six] at hs
    exact Or.inr (Or.inr (Or.inr ⟨h6, hs.symm⟩))

private lemma ex8_rho_24 (y : Fin 8) {x : Fin 8} (hx : x = 2 ∨ x = 4) :
    ex8Rho y x = 2 ∨ ex8Rho y x = 3 ∨ ex8Rho y x = 4 ∨ ex8Rho y x = 5 := by
  rcases hx with rfl | rfl <;> revert y <;> decide

private lemma ex8_lam_24 {x y : Fin 8} (hx : x = 2 ∨ x = 4) (hy : y = 2 ∨ y = 4) :
    ex8Lam x y = 2 ∨ ex8Lam x y = 4 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide

private lemma ex8_refl_pair_24_congr (κ₁ κ₂ : Fin 8 → Fin 8)
    (hagree : ∀ i : Fin 8, (i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) → κ₁ i = κ₂ i)
    {x y : Fin 8} (hx : x = 2 ∨ x = 4) (hy : y = 2 ∨ y = 4) :
    (ex8Sol (Prod.map id κ₁ (ex8Sol (x, κ₁ y))) =
      Prod.map id κ₁ (ex8Sol (Prod.map id κ₁ (ex8Sol (x, y))))) ↔
    (ex8Sol (Prod.map id κ₂ (ex8Sol (x, κ₂ y))) =
      Prod.map id κ₂ (ex8Sol (Prod.map id κ₂ (ex8Sol (x, y))))) := by
  have hy' : κ₁ y = κ₂ y := hagree y (by rcases hy with rfl | rfl <;> simp)
  have hlhs_snd : (ex8Sol (x, κ₁ y)).2 = 2 ∨ (ex8Sol (x, κ₁ y)).2 = 3 ∨
      (ex8Sol (x, κ₁ y)).2 = 4 ∨ (ex8Sol (x, κ₁ y)).2 = 5 :=
    ex8_rho_24 (κ₁ y) hx
  have hmid1 : (ex8Sol (x, y)).2 = 2 ∨ (ex8Sol (x, y)).2 = 3 ∨
      (ex8Sol (x, y)).2 = 4 ∨ (ex8Sol (x, y)).2 = 5 :=
    ex8_rho_24 y hx
  have hlam : (ex8Sol (x, y)).1 = 2 ∨ (ex8Sol (x, y)).1 = 4 := ex8_lam_24 hx hy
  have hlhs : Prod.map id κ₁ (ex8Sol (x, κ₁ y)) = Prod.map id κ₂ (ex8Sol (x, κ₂ y)) := by
    have heq2 : κ₁ (ex8Sol (x, κ₁ y)).2 = κ₂ (ex8Sol (x, κ₁ y)).2 := hagree _ hlhs_snd
    rw [Prod.map_apply, id_eq, Prod.map_apply, id_eq, heq2, hy']
  have hrmid : Prod.map id κ₁ (ex8Sol (x, y)) = Prod.map id κ₂ (ex8Sol (x, y)) :=
    Prod.ext rfl (hagree _ hmid1)
  have hrhs_snd : (ex8Sol (Prod.map id κ₂ (ex8Sol (x, y)))).2 = 2 ∨
      (ex8Sol (Prod.map id κ₂ (ex8Sol (x, y)))).2 = 3 ∨
      (ex8Sol (Prod.map id κ₂ (ex8Sol (x, y)))).2 = 4 ∨
      (ex8Sol (Prod.map id κ₂ (ex8Sol (x, y)))).2 = 5 :=
    ex8_rho_24 _ hlam
  have hrhs : Prod.map id κ₁ (ex8Sol (Prod.map id κ₁ (ex8Sol (x, y)))) =
      Prod.map id κ₂ (ex8Sol (Prod.map id κ₂ (ex8Sol (x, y)))) := by
    rw [hrmid]
    exact Prod.ext rfl (hagree _ hrhs_snd)
  rw [hlhs, hrhs]

private lemma ex8_branchA_cond (u v : Fin 8) :
    (let κ : Fin 8 → Fin 8 := ![0, 0, u, u, v, v, 0, 0]
     ex8Sol (Prod.map id κ (ex8Sol (2, κ 2))) =
       Prod.map id κ (ex8Sol (Prod.map id κ (ex8Sol (2, 2)))) ∧
     ex8Sol (Prod.map id κ (ex8Sol (2, κ 4))) =
       Prod.map id κ (ex8Sol (Prod.map id κ (ex8Sol (2, 4)))) ∧
     ex8Sol (Prod.map id κ (ex8Sol (4, κ 2))) =
       Prod.map id κ (ex8Sol (Prod.map id κ (ex8Sol (4, 2)))) ∧
     ex8Sol (Prod.map id κ (ex8Sol (4, κ 4))) =
       Prod.map id κ (ex8Sol (Prod.map id κ (ex8Sol (4, 4))))) →
    ((u = 0 ∧ v = 0) ∨ (u = 1 ∧ v = 1) ∨
     ((u = 2 ∨ u = 3) ∧ (v = 2 ∨ v = 3)) ∨
     ((u = 4 ∨ u = 5) ∧ (v = 4 ∨ v = 5)) ∨
     (u = 6 ∧ v = 7) ∨ (u = 7 ∧ v = 6)) := by
  revert u v; decide

private lemma ex8_branchB_lam6_cond (z : Fin 8) :
    ex8Lam z 6 = 7 → z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 := by
  revert z; decide

private lemma ex8_branchB_lam7_cond (z : Fin 8) :
    ex8Lam z 7 = 6 → z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 := by
  revert z; decide

private lemma ex8_branchB_cond (u v : Fin 8) (hu : u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5)
    (hv : v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5) :
    (let κ : Fin 8 → Fin 8 := ![0, 0, u, ex8Rho 6 u, v, ex8Rho 6 v, 6, 7]
     ex8Sol (Prod.map id κ (ex8Sol (2, κ 2))) =
       Prod.map id κ (ex8Sol (Prod.map id κ (ex8Sol (2, 2)))) ∧
     ex8Sol (Prod.map id κ (ex8Sol (4, κ 4))) =
       Prod.map id κ (ex8Sol (Prod.map id κ (ex8Sol (4, 4))))) →
    (u = 2 ∨ u = 3) ∧ (v = 4 ∨ v = 5) := by
  rcases hu with rfl | rfl | rfl | rfl <;>
    rcases hv with rfl | rfl | rfl | rfl <;> decide

private def ex8PairAPoint : Fin 12 → Fin 8 × Fin 8
  | 0 => (0, 0) | 1 => (1, 1) | 2 => (2, 2) | 3 => (2, 3)
  | 4 => (3, 2) | 5 => (3, 3) | 6 => (4, 4) | 7 => (4, 5)
  | 8 => (5, 4) | 9 => (5, 5) | 10 => (6, 7) | 11 => (7, 6)

private def ex8PairAIdx (u v : Fin 8) : Fin 12 :=
  if u = 0 then 0 else if u = 1 then 1
  else if u = 2 then (if v = 2 then 2 else 3)
  else if u = 3 then (if v = 2 then 4 else 5)
  else if u = 4 then (if v = 4 then 6 else 7)
  else if u = 5 then (if v = 4 then 8 else 9)
  else if u = 6 then 10 else 11

private lemma ex8PairA_cond (i : Fin 12) :
    let p := ex8PairAPoint i
    (p.1 = 0 ∧ p.2 = 0) ∨ (p.1 = 1 ∧ p.2 = 1) ∨
      ((p.1 = 2 ∨ p.1 = 3) ∧ (p.2 = 2 ∨ p.2 = 3)) ∨
      ((p.1 = 4 ∨ p.1 = 5) ∧ (p.2 = 4 ∨ p.2 = 5)) ∨
      (p.1 = 6 ∧ p.2 = 7) ∨ (p.1 = 7 ∧ p.2 = 6) := by
  fin_cases i <;> decide

private lemma ex8PairAIdx_point (i : Fin 12) :
    ex8PairAIdx (ex8PairAPoint i).1 (ex8PairAPoint i).2 = i := by
  fin_cases i <;> decide

private lemma ex8PairAPoint_idx {u v : Fin 8}
    (huv : (u = 0 ∧ v = 0) ∨ (u = 1 ∧ v = 1) ∨
      ((u = 2 ∨ u = 3) ∧ (v = 2 ∨ v = 3)) ∨
      ((u = 4 ∨ u = 5) ∧ (v = 4 ∨ v = 5)) ∨
      (u = 6 ∧ v = 7) ∨ (u = 7 ∧ v = 6)) :
    ex8PairAPoint (ex8PairAIdx u v) = (u, v) := by
  rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h23u, h23v⟩ |
      ⟨h45u, h45v⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · rfl
  · rcases h23u with rfl | rfl <;> rcases h23v with rfl | rfl <;> rfl
  · rcases h45u with rfl | rfl <;> rcases h45v with rfl | rfl <;> rfl
  · rfl
  · rfl

private lemma ex8_branchA_refl_idx (a b c : Bool) (i : Fin 12) :
    let a' : Fin 8 := if a then 0 else 1
    let b' : Fin 8 := if b then 0 else 1
    let c' : Fin 8 := if c then 0 else 1
    let uv := ex8PairAPoint i
    IsReflection ex8Sol ![a', b', uv.1, uv.1, uv.2, uv.2, c', c'] := by
  rw [isReflection_iff_forall]
  cases a <;> cases b <;> cases c <;> revert i <;> decide

private lemma ex8_branchA_refl (a b c : Fin 8) (ha : a = 0 ∨ a = 1)
    (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1) (u v : Fin 8)
    (huv : (u = 0 ∧ v = 0) ∨ (u = 1 ∧ v = 1) ∨
      ((u = 2 ∨ u = 3) ∧ (v = 2 ∨ v = 3)) ∨
      ((u = 4 ∨ u = 5) ∧ (v = 4 ∨ v = 5)) ∨
      (u = 6 ∧ v = 7) ∨ (u = 7 ∧ v = 6)) :
    IsReflection ex8Sol ![a, b, u, u, v, v, c, c] := by
  have h := ex8_branchA_refl_idx (a == 0) (b == 0) (c == 0) (ex8PairAIdx u v)
  have ha' : (if (a == 0) = true then (0 : Fin 8) else 1) = a := by
    rcases ha with rfl | rfl <;> rfl
  have hb' : (if (b == 0) = true then (0 : Fin 8) else 1) = b := by
    rcases hb with rfl | rfl <;> rfl
  have hc' : (if (c == 0) = true then (0 : Fin 8) else 1) = c := by
    rcases hc with rfl | rfl <;> rfl
  have hp := ex8PairAPoint_idx huv
  dsimp only at h
  rw [ha', hb', hc', hp] at h
  exact h

private lemma ex8_branchB_refl_bool (a b c6 u2 v4 : Bool) :
    let a' : Fin 8 := if a then 0 else 1
    let b' : Fin 8 := if b then 0 else 1
    let c6' : Fin 8 := if c6 then 6 else 7
    let c7' : Fin 8 := if c6 then 7 else 6
    let u : Fin 8 := if u2 then 2 else 3
    let v : Fin 8 := if v4 then 4 else 5
    IsReflection ex8Sol ![a', b', u, ex8Rho 6 u, v, ex8Rho 6 v, c6', c7'] := by
  rw [isReflection_iff_forall]
  cases a <;> cases b <;> cases c6 <;> revert u2 v4 <;> decide

private lemma ex8_branchB_refl (a b c6 c7 : Fin 8) (ha : a = 0 ∨ a = 1)
    (hb : b = 0 ∨ b = 1) (hc67 : (c6 = 6 ∧ c7 = 7) ∨ (c6 = 7 ∧ c7 = 6)) (u v : Fin 8)
    (hu : u = 2 ∨ u = 3) (hv : v = 4 ∨ v = 5) :
    IsReflection ex8Sol ![a, b, u, ex8Rho 6 u, v, ex8Rho 6 v, c6, c7] := by
  have h := ex8_branchB_refl_bool (a == 0) (b == 0) (c6 == 6) (u == 2) (v == 4)
  have ha' : (if (a == 0) = true then (0 : Fin 8) else 1) = a := by
    rcases ha with rfl | rfl <;> rfl
  have hb' : (if (b == 0) = true then (0 : Fin 8) else 1) = b := by
    rcases hb with rfl | rfl <;> rfl
  have hc6' : (if (c6 == 6) = true then (6 : Fin 8) else 7) = c6 := by
    rcases hc67 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hc7' : (if (c6 == 6) = true then (7 : Fin 8) else 6) = c7 := by
    rcases hc67 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hu' : (if (u == 2) = true then (2 : Fin 8) else 3) = u := by
    rcases hu with rfl | rfl <;> rfl
  have hv' : (if (v == 4) = true then (4 : Fin 8) else 5) = v := by
    rcases hv with rfl | rfl <;> rfl
  dsimp only at h
  rw [ha', hb', hc6', hc7', hu', hv'] at h
  exact h

private lemma ex8_rho_six_eq_seven : ex8Rho 6 = ex8Rho 7 := by ext x; revert x; decide

private lemma ex8_branchA_pair_eq (κ : Fin 8 → Fin 8)
    (hr : ∀ x y : Fin 8, ex8Sol (Prod.map id κ (ex8Sol (x, κ y))) =
      Prod.map id κ (ex8Sol (Prod.map id κ (ex8Sol (x, y)))))
    {c : Fin 8} (hc : c = 0 ∨ c = 1) (h6 : κ 6 = c) :
    κ 2 = κ 3 ∧ κ 4 = κ 5 := by
  have h26 := congrArg Prod.fst (hr 2 6)
  have h46 := congrArg Prod.fst (hr 4 6)
  change ex8Lam (ex8Lam 2 (κ 6)) (κ (ex8Rho (κ 6) 2)) =
      ex8Lam (ex8Lam 2 6) (κ (ex8Rho 6 2)) at h26
  change ex8Lam (ex8Lam 4 (κ 6)) (κ (ex8Rho (κ 6) 4)) =
      ex8Lam (ex8Lam 4 6) (κ (ex8Rho 6 4)) at h46
  rw [h6] at h26 h46
  rcases hc with rfl | rfl
  · rw [show ex8Lam 2 0 = 0 from rfl, show ex8Rho 0 2 = 2 from rfl,
      show ex8Lam 2 6 = 7 from rfl, show ex8Rho 6 2 = 3 from rfl] at h26
    rw [show ex8Lam 4 0 = 0 from rfl, show ex8Rho 0 4 = 4 from rfl,
      show ex8Lam 4 6 = 7 from rfl, show ex8Rho 6 4 = 5 from rfl] at h46
    exact ⟨h26, h46⟩
  · rw [show ex8Lam 2 1 = 1 from rfl, show ex8Rho 1 2 = 2 from rfl,
      show ex8Lam 2 6 = 7 from rfl, show ex8Rho 6 2 = 3 from rfl] at h26
    rw [show ex8Lam 4 1 = 1 from rfl, show ex8Rho 1 4 = 4 from rfl,
      show ex8Lam 4 6 = 7 from rfl, show ex8Rho 6 4 = 5 from rfl] at h46
    exact ⟨h26, h46⟩

private lemma ex8_branchB_mid_eq (κ : Fin 8 → Fin 8)
    (hr : ∀ x y : Fin 8, ex8Sol (Prod.map id κ (ex8Sol (x, κ y))) =
      Prod.map id κ (ex8Sol (Prod.map id κ (ex8Sol (x, y)))))
    (hc67 : (κ 6 = 6 ∧ κ 7 = 7) ∨ (κ 6 = 7 ∧ κ 7 = 6)) :
    (κ 2 = 2 ∨ κ 2 = 3 ∨ κ 2 = 4 ∨ κ 2 = 5) ∧
      (κ 4 = 2 ∨ κ 4 = 3 ∨ κ 4 = 4 ∨ κ 4 = 5) ∧
      κ 3 = ex8Rho 6 (κ 2) ∧ κ 5 = ex8Rho 6 (κ 4) := by
  have h62 := hr 6 2
  have h64 := hr 6 4
  simp only [ex8Sol_six_right, Prod.map_apply, id_eq] at h62 h64
  rcases hc67 with ⟨h6, _⟩ | ⟨h6, _⟩
  · rw [h6, show ex8Sol (2, 6) = (7, 3) from rfl] at h62
    rw [h6, show ex8Sol (4, 6) = (7, 5) from rfl] at h64
    change (ex8Lam (κ 2) 6, ex8Rho 6 (κ 2)) = (7, κ 3) at h62
    change (ex8Lam (κ 4) 6, ex8Rho 6 (κ 4)) = (7, κ 5) at h64
    exact ⟨ex8_branchB_lam6_cond _ (congrArg Prod.fst h62),
      ex8_branchB_lam6_cond _ (congrArg Prod.fst h64),
      (congrArg Prod.snd h62).symm, (congrArg Prod.snd h64).symm⟩
  · rw [h6, show ex8Sol (2, 7) = (6, 3) from rfl] at h62
    rw [h6, show ex8Sol (4, 7) = (6, 5) from rfl] at h64
    change (ex8Lam (κ 2) 7, ex8Rho 7 (κ 2)) = (6, κ 3) at h62
    change (ex8Lam (κ 4) 7, ex8Rho 7 (κ 4)) = (6, κ 5) at h64
    rw [← ex8_rho_six_eq_seven] at h62 h64
    exact ⟨ex8_branchB_lam7_cond _ (congrArg Prod.fst h62),
      ex8_branchB_lam7_cond _ (congrArg Prod.fst h64),
      (congrArg Prod.snd h62).symm, (congrArg Prod.snd h64).symm⟩

/-- Complete classification of all 128 reflections of `ex8Sol`. -/
theorem isReflection_ex8Sol_iff (κ : Fin 8 → Fin 8) :
    IsReflection ex8Sol κ ↔ isEx8ReflParam κ := by
  constructor
  · intro hκ
    obtain ⟨hk0, hk1⟩ := ex8_refl_k01 hκ
    have hk67 := ex8_refl_k67 hκ
    refine ⟨hk0, hk1, ?_⟩
    have hr := (isReflection_iff_forall ex8Sol κ).mp hκ
    rcases hk67 with ⟨h6, h7⟩ | ⟨h6, h7⟩ | hc67
    · left
      obtain ⟨h23, h45⟩ := ex8_branchA_pair_eq κ hr (c := 0) (Or.inl rfl) h6
      refine ⟨Or.inl ⟨h6, h7⟩, h23, h45, ex8_branchA_cond (κ 2) (κ 4) ?_⟩
      have hag : ∀ i : Fin 8, (i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) →
          κ i = ![0, 0, κ 2, κ 2, κ 4, κ 4, 0, 0] i := fun i hi ↦ by
        rcases hi with rfl | rfl | rfl | rfl <;> simp [h23, h45]
      refine ⟨(ex8_refl_pair_24_congr κ _ hag (Or.inl rfl) (Or.inl rfl)).mp (hr 2 2),
        (ex8_refl_pair_24_congr κ _ hag (Or.inl rfl) (Or.inr rfl)).mp (hr 2 4),
        (ex8_refl_pair_24_congr κ _ hag (Or.inr rfl) (Or.inl rfl)).mp (hr 4 2),
        (ex8_refl_pair_24_congr κ _ hag (Or.inr rfl) (Or.inr rfl)).mp (hr 4 4)⟩
    · left
      obtain ⟨h23, h45⟩ := ex8_branchA_pair_eq κ hr (c := 1) (Or.inr rfl) h6
      refine ⟨Or.inr ⟨h6, h7⟩, h23, h45, ex8_branchA_cond (κ 2) (κ 4) ?_⟩
      have hag : ∀ i : Fin 8, (i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) →
          κ i = ![0, 0, κ 2, κ 2, κ 4, κ 4, 0, 0] i := fun i hi ↦ by
        rcases hi with rfl | rfl | rfl | rfl <;> simp [h23, h45]
      refine ⟨(ex8_refl_pair_24_congr κ _ hag (Or.inl rfl) (Or.inl rfl)).mp (hr 2 2),
        (ex8_refl_pair_24_congr κ _ hag (Or.inl rfl) (Or.inr rfl)).mp (hr 2 4),
        (ex8_refl_pair_24_congr κ _ hag (Or.inr rfl) (Or.inl rfl)).mp (hr 4 2),
        (ex8_refl_pair_24_congr κ _ hag (Or.inr rfl) (Or.inr rfl)).mp (hr 4 4)⟩
    · right
      obtain ⟨hk2, hk4, h3, h5⟩ := ex8_branchB_mid_eq κ hr hc67
      have hag : ∀ i : Fin 8, (i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) →
          κ i = ![0, 0, κ 2, ex8Rho 6 (κ 2), κ 4, ex8Rho 6 (κ 4), 6, 7] i := fun i hi ↦ by
        rcases hi with rfl | rfl | rfl | rfl <;> simp [h3, h5]
      obtain ⟨hu, hv⟩ := ex8_branchB_cond (κ 2) (κ 4) hk2 hk4
        ⟨(ex8_refl_pair_24_congr κ _ hag (Or.inl rfl) (Or.inl rfl)).mp (hr 2 2),
          (ex8_refl_pair_24_congr κ _ hag (Or.inr rfl) (Or.inr rfl)).mp (hr 4 4)⟩
      exact ⟨hc67, hu, hv, h3, h5⟩
  · rintro ⟨hk0, hk1, ⟨hc67, h23, h45, huv⟩ | ⟨hc67, hu, hv, h3, h5⟩⟩
    · rcases hc67 with ⟨h6, h7⟩ | ⟨h6, h7⟩
      · have hvec : κ = ![κ 0, κ 1, κ 2, κ 2, κ 4, κ 4, 0, 0] := by
          conv_lhs => rw [ex8_vector_eq κ]
          rw [← h23, ← h45, h6, h7]
        rw [hvec]
        exact ex8_branchA_refl (κ 0) (κ 1) 0 hk0 hk1 (Or.inl rfl) (κ 2) (κ 4) huv
      · have hvec : κ = ![κ 0, κ 1, κ 2, κ 2, κ 4, κ 4, 1, 1] := by
          conv_lhs => rw [ex8_vector_eq κ]
          rw [← h23, ← h45, h6, h7]
        rw [hvec]
        exact ex8_branchA_refl (κ 0) (κ 1) 1 hk0 hk1 (Or.inr rfl) (κ 2) (κ 4) huv
    · have hvec : κ = ![κ 0, κ 1, κ 2, ex8Rho 6 (κ 2), κ 4, ex8Rho 6 (κ 4), κ 6, κ 7] := by
        conv_lhs => rw [ex8_vector_eq κ]
        rw [h3, h5]
      rw [hvec]
      exact ex8_branchB_refl (κ 0) (κ 1) (κ 6) (κ 7) hk0 hk1 hc67 (κ 2) (κ 4) hu hv

private lemma ex8_branchA_rho_false {κ : Fin 8 → Fin 8}
    (hc : (κ 6 = 0 ∧ κ 7 = 0) ∨ (κ 6 = 1 ∧ κ 7 = 1)) :
    ¬ IsRhoInvariant ex8Sol κ := by
  intro h
  have h62 := (isRhoInvariant_iff ex8Sol κ).mp h 6 2
  change ex8Rho (κ 6) 2 = ex8Rho 6 2 at h62
  rcases hc with ⟨h6, _⟩ | ⟨h6, _⟩ <;> rw [h6] at h62 <;> exact absurd h62 (by decide)

private lemma ex8_branchB_rho_bool (a b c6 u2 v4 : Bool) :
    let a' : Fin 8 := if a then 0 else 1
    let b' : Fin 8 := if b then 0 else 1
    let c6' : Fin 8 := if c6 then 6 else 7
    let c7' : Fin 8 := if c6 then 7 else 6
    let u : Fin 8 := if u2 then 2 else 3
    let v : Fin 8 := if v4 then 4 else 5
    IsRhoInvariant ex8Sol ![a', b', u, ex8Rho 6 u, v, ex8Rho 6 v, c6', c7'] := by
  rw [isRhoInvariant_iff]
  cases a <;> cases b <;> cases c6 <;> revert u2 v4 <;> decide

private lemma ex8_branchB_rho_true {κ : Fin 8 → Fin 8}
    (hk0 : κ 0 = 0 ∨ κ 0 = 1) (hk1 : κ 1 = 0 ∨ κ 1 = 1)
    (hc : (κ 6 = 6 ∧ κ 7 = 7) ∨ (κ 6 = 7 ∧ κ 7 = 6))
    (hu : κ 2 = 2 ∨ κ 2 = 3) (hv : κ 4 = 4 ∨ κ 4 = 5)
    (h3 : κ 3 = ex8Rho 6 (κ 2)) (h5 : κ 5 = ex8Rho 6 (κ 4)) :
    IsRhoInvariant ex8Sol κ := by
  have h := ex8_branchB_rho_bool (κ 0 == 0) (κ 1 == 0) (κ 6 == 6) (κ 2 == 2) (κ 4 == 4)
  have ha' : (if (κ 0 == 0) = true then (0 : Fin 8) else 1) = κ 0 := by
    rcases hk0 with h0 | h0 <;> simp [h0]
  have hb' : (if (κ 1 == 0) = true then (0 : Fin 8) else 1) = κ 1 := by
    rcases hk1 with h1 | h1 <;> simp [h1]
  have hc6' : (if (κ 6 == 6) = true then (6 : Fin 8) else 7) = κ 6 := by
    rcases hc with ⟨h6, _⟩ | ⟨h6, _⟩ <;> simp [h6]
  have hc7' : (if (κ 6 == 6) = true then (7 : Fin 8) else 6) = κ 7 := by
    rcases hc with ⟨h6, h7⟩ | ⟨h6, h7⟩ <;> simp [h6, h7]
  have hu' : (if (κ 2 == 2) = true then (2 : Fin 8) else 3) = κ 2 := by
    rcases hu with h2 | h2 <;> simp [h2]
  have hv' : (if (κ 4 == 4) = true then (4 : Fin 8) else 5) = κ 4 := by
    rcases hv with h4 | h4 <;> simp [h4]
  dsimp only at h
  rw [ha', hb', hc6', hc7', hu', hv'] at h
  have hvec : κ = ![κ 0, κ 1, κ 2, ex8Rho 6 (κ 2), κ 4, ex8Rho 6 (κ 4), κ 6, κ 7] := by
    conv_lhs => rw [ex8_vector_eq κ]
    rw [h3, h5]
  rwa [← hvec] at h

private lemma ex8_branchA_lam_iff {κ : Fin 8 → Fin 8}
    (hk0 : κ 0 = 0 ∨ κ 0 = 1) (hk1 : κ 1 = 0 ∨ κ 1 = 1)
    (hc : (κ 6 = 0 ∧ κ 7 = 0) ∨ (κ 6 = 1 ∧ κ 7 = 1))
    (h23 : κ 2 = κ 3) (h45 : κ 4 = κ 5)
    (huv : (κ 2 = 0 ∧ κ 4 = 0) ∨ (κ 2 = 1 ∧ κ 4 = 1) ∨
      ((κ 2 = 2 ∨ κ 2 = 3) ∧ (κ 4 = 2 ∨ κ 4 = 3)) ∨
      ((κ 2 = 4 ∨ κ 2 = 5) ∧ (κ 4 = 4 ∨ κ 4 = 5)) ∨
      (κ 2 = 6 ∧ κ 4 = 7) ∨ (κ 2 = 7 ∧ κ 4 = 6)) :
    ¬ IsLambdaCentralizing ex8Sol κ ↔
      (((κ 2 = 2 ∨ κ 2 = 3) ∧ (κ 4 = 2 ∨ κ 4 = 3)) ∨
       ((κ 2 = 4 ∨ κ 2 = 5) ∧ (κ 4 = 4 ∨ κ 4 = 5))) := by
  constructor
  · intro hnlam
    rcases huv with ⟨h2, h4⟩ | ⟨h2, h4⟩ | hmid | hmid | ⟨h2, h4⟩ | ⟨h2, h4⟩
    · exfalso; apply hnlam
      have hvec : κ = ![κ 0, κ 1, 0, 0, 0, 0, κ 6, κ 6] := by
        conv_lhs => rw [ex8_vector_eq κ]
        rw [← h23, ← h45, h2, h4]
        rcases hc with ⟨h6, h7⟩ | ⟨h6, h7⟩ <;> rw [h6, h7]
      rw [hvec, isLambdaCentralizing_iff]
      rcases hk0 with h0 | h0 <;> rcases hk1 with h1 | h1 <;>
        rcases hc with ⟨h6, _⟩ | ⟨h6, _⟩ <;> rw [h0, h1, h6] <;> decide
    · exfalso; apply hnlam
      have hvec : κ = ![κ 0, κ 1, 1, 1, 1, 1, κ 6, κ 6] := by
        conv_lhs => rw [ex8_vector_eq κ]
        rw [← h23, ← h45, h2, h4]
        rcases hc with ⟨h6, h7⟩ | ⟨h6, h7⟩ <;> rw [h6, h7]
      rw [hvec, isLambdaCentralizing_iff]
      rcases hk0 with h0 | h0 <;> rcases hk1 with h1 | h1 <;>
        rcases hc with ⟨h6, _⟩ | ⟨h6, _⟩ <;> rw [h0, h1, h6] <;> decide
    · exact Or.inl hmid
    · exact Or.inr hmid
    · exfalso; apply hnlam
      have hvec : κ = ![κ 0, κ 1, 6, 6, 7, 7, κ 6, κ 6] := by
        conv_lhs => rw [ex8_vector_eq κ]
        rw [← h23, ← h45, h2, h4]
        rcases hc with ⟨h6, h7⟩ | ⟨h6, h7⟩ <;> rw [h6, h7]
      rw [hvec, isLambdaCentralizing_iff]
      rcases hk0 with h0 | h0 <;> rcases hk1 with h1 | h1 <;>
        rcases hc with ⟨h6, _⟩ | ⟨h6, _⟩ <;> rw [h0, h1, h6] <;> decide
    · exfalso; apply hnlam
      have hvec : κ = ![κ 0, κ 1, 7, 7, 6, 6, κ 6, κ 6] := by
        conv_lhs => rw [ex8_vector_eq κ]
        rw [← h23, ← h45, h2, h4]
        rcases hc with ⟨h6, h7⟩ | ⟨h6, h7⟩ <;> rw [h6, h7]
      rw [hvec, isLambdaCentralizing_iff]
      rcases hk0 with h0 | h0 <;> rcases hk1 with h1 | h1 <;>
        rcases hc with ⟨h6, _⟩ | ⟨h6, _⟩ <;> rw [h0, h1, h6] <;> decide
  · rintro hmid hlam
    have h22 := (isLambdaCentralizing_iff ex8Sol κ).mp hlam 2 2
    change ex8Lam 2 (κ 2) = κ (ex8Lam 2 2) at h22
    rw [show ex8Lam 2 2 = 4 from rfl] at h22
    rcases hmid with ⟨h2 | h2, h4 | h4⟩ | ⟨h2 | h2, h4 | h4⟩ <;>
      rw [h2, h4] at h22 <;> exact absurd h22 (by decide)

private def ex8ReflEquiv :
    {κ : Fin 8 → Fin 8 // IsReflection ex8Sol κ} ≃
      (Bool × Bool) × ((Bool × Fin 12) ⊕ (Bool × Bool × Bool)) where
  toFun k :=
    let κ := k.1
    ((κ 0 == 0, κ 1 == 0),
      if κ 6 == 0 || κ 6 == 1 then Sum.inl (κ 6 == 0, ex8PairAIdx (κ 2) (κ 4))
      else Sum.inr (κ 6 == 6, κ 2 == 2, κ 4 == 4))
  invFun := fun ⟨⟨a0, b0⟩, s⟩ ↦
    let a : Fin 8 := if a0 then 0 else 1
    let b : Fin 8 := if b0 then 0 else 1
    match s with
    | Sum.inl (c0, idx) =>
      let c : Fin 8 := if c0 then 0 else 1
      let uv := ex8PairAPoint idx
      ⟨![a, b, uv.1, uv.1, uv.2, uv.2, c, c], (isReflection_ex8Sol_iff _).mpr <| by
        refine ⟨by cases a0 <;> simp [a], by cases b0 <;> simp [b], Or.inl ?_⟩
        refine ⟨by cases c0 <;> simp [c], rfl, rfl, ex8PairA_cond idx⟩⟩
    | Sum.inr (c6b, u2b, v4b) =>
      let c6 : Fin 8 := if c6b then 6 else 7
      let c7 : Fin 8 := if c6b then 7 else 6
      let u : Fin 8 := if u2b then 2 else 3
      let v : Fin 8 := if v4b then 4 else 5
      ⟨![a, b, u, ex8Rho 6 u, v, ex8Rho 6 v, c6, c7], (isReflection_ex8Sol_iff _).mpr <| by
        refine ⟨by cases a0 <;> simp [a], by cases b0 <;> simp [b], Or.inr ?_⟩
        refine ⟨by cases c6b <;> simp [c6, c7], by cases u2b <;> simp [u],
          by cases v4b <;> simp [v], rfl, rfl⟩⟩
  left_inv k := Subtype.ext <| by
    obtain ⟨hk0, hk1, ⟨hc67, h23, h45, huv⟩ | ⟨hc67, hu, hv, h3, h5⟩⟩ :=
      (isReflection_ex8Sol_iff k.1).mp k.2
    · have hc01 : (k.1 6 == 0 || k.1 6 == 1) = true := by
        rcases hc67 with ⟨h6, _⟩ | ⟨h6, _⟩ <;> simp [h6]
      simp only [hc01, ↓reduceIte]
      have ha : (if (k.1 0 == 0) = true then (0 : Fin 8) else 1) = k.1 0 := by
        rcases hk0 with h0 | h0 <;> simp [h0]
      have hb : (if (k.1 1 == 0) = true then (0 : Fin 8) else 1) = k.1 1 := by
        rcases hk1 with h1 | h1 <;> simp [h1]
      have hc : (if (k.1 6 == 0) = true then (0 : Fin 8) else 1) = k.1 6 := by
        rcases hc67 with ⟨h6, _⟩ | ⟨h6, _⟩ <;> simp [h6]
      have h67 : k.1 6 = k.1 7 := by
        rcases hc67 with ⟨h6, h7⟩ | ⟨h6, h7⟩ <;> rw [h6, h7]
      have hp := ex8PairAPoint_idx huv
      rw [ha, hb, hc, hp]
      conv_rhs => rw [ex8_vector_eq k.1]
      rw [← h23, ← h45, ← h67]
    · have hc67' : (k.1 6 == 0 || k.1 6 == 1) = false := by
        rcases hc67 with ⟨h6, _⟩ | ⟨h6, _⟩ <;> rw [h6] <;> decide
      simp only [hc67', Bool.false_eq_true, ↓reduceIte]
      have ha : (if (k.1 0 == 0) = true then (0 : Fin 8) else 1) = k.1 0 := by
        rcases hk0 with h0 | h0 <;> simp [h0]
      have hb : (if (k.1 1 == 0) = true then (0 : Fin 8) else 1) = k.1 1 := by
        rcases hk1 with h1 | h1 <;> simp [h1]
      have hu' : (if (k.1 2 == 2) = true then (2 : Fin 8) else 3) = k.1 2 := by
        rcases hu with h2 | h2 <;> simp [h2]
      have hv' : (if (k.1 4 == 4) = true then (4 : Fin 8) else 5) = k.1 4 := by
        rcases hv with h4 | h4 <;> simp [h4]
      have hc6 : (if (k.1 6 == 6) = true then (6 : Fin 8) else 7) = k.1 6 := by
        rcases hc67 with ⟨h6, _⟩ | ⟨h6, _⟩ <;> simp [h6]
      have hc7 : (if (k.1 6 == 6) = true then (7 : Fin 8) else 6) = k.1 7 := by
        rcases hc67 with ⟨h6, h7⟩ | ⟨h6, h7⟩ <;> simp [h6, h7]
      rw [ha, hb, hu', hv', hc6, hc7]
      conv_rhs => rw [ex8_vector_eq k.1]
      rw [h3, h5]
  right_inv := fun ⟨⟨a0, b0⟩, s⟩ ↦ by
    rcases s with ⟨c0, idx⟩ | ⟨c6b, u2b, v4b⟩
    · cases a0 <;> cases b0 <;> cases c0 <;> fin_cases idx <;> rfl
    · cases a0 <;> cases b0 <;> cases c6b <;> cases u2b <;> cases v4b <;> rfl

/-- Decidability of `IsReflection ex8Sol` via finite pointwise quantification on `Fin 8`. -/
instance instDecidablePredIsReflectionEx8Sol : DecidablePred (IsReflection ex8Sol) :=
  fun κ ↦ decidable_of_iff _ (isReflection_iff_forall ex8Sol κ).symm

/-- Exact total count of reflections for `ex8Sol`: `128` (Section 4 eight-element example). -/
theorem card_reflectionSet_ex8Sol :
    Fintype.card {κ : Fin 8 → Fin 8 // IsReflection ex8Sol κ} = 128 := by
  rw [Fintype.card_congr ex8ReflEquiv]
  simp

private theorem ex8_neither_iff (κ : Fin 8 → Fin 8) :
    (IsReflection ex8Sol κ ∧ ¬ IsLambdaCentralizing ex8Sol κ ∧ ¬ IsRhoInvariant ex8Sol κ) ↔
      ((κ 0 = 0 ∨ κ 0 = 1) ∧ (κ 1 = 0 ∨ κ 1 = 1) ∧
       ((κ 6 = 0 ∧ κ 7 = 0) ∨ (κ 6 = 1 ∧ κ 7 = 1)) ∧
       κ 2 = κ 3 ∧ κ 4 = κ 5 ∧
       (((κ 2 = 2 ∨ κ 2 = 3) ∧ (κ 4 = 2 ∨ κ 4 = 3)) ∨
        ((κ 2 = 4 ∨ κ 2 = 5) ∧ (κ 4 = 4 ∨ κ 4 = 5)))) := by
  constructor
  · rintro ⟨hκ, hnlam, hnrho⟩
    obtain ⟨hk0, hk1, ⟨hc67, h23, h45, huv⟩ | ⟨hc67, hu, hv, h3, h5⟩⟩ :=
      (isReflection_ex8Sol_iff κ).mp hκ
    · exact ⟨hk0, hk1, hc67, h23, h45,
        (ex8_branchA_lam_iff hk0 hk1 hc67 h23 h45 huv).mp hnlam⟩
    · exact False.elim (hnrho (ex8_branchB_rho_true hk0 hk1 hc67 hu hv h3 h5))
  · rintro ⟨hk0, hk1, hc67, h23, h45, hmid⟩
    have huv : (κ 2 = 0 ∧ κ 4 = 0) ∨ (κ 2 = 1 ∧ κ 4 = 1) ∨
        ((κ 2 = 2 ∨ κ 2 = 3) ∧ (κ 4 = 2 ∨ κ 4 = 3)) ∨
        ((κ 2 = 4 ∨ κ 2 = 5) ∧ (κ 4 = 4 ∨ κ 4 = 5)) ∨
        (κ 2 = 6 ∧ κ 4 = 7) ∨ (κ 2 = 7 ∧ κ 4 = 6) :=
      Or.inr (Or.inr (by
        rcases hmid with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)))
    exact ⟨(isReflection_ex8Sol_iff κ).mpr ⟨hk0, hk1, Or.inl ⟨hc67, h23, h45, huv⟩⟩,
      (ex8_branchA_lam_iff hk0 hk1 hc67 h23 h45 huv).mpr hmid,
      ex8_branchA_rho_false hc67⟩

/-- Decidability of `IsLambdaCentralizing ex8Sol` on `Fin 8 → Fin 8`. -/
instance instDecidablePredIsLambdaCentralizingEx8Sol :
    DecidablePred (IsLambdaCentralizing ex8Sol) :=
  fun κ ↦ decidable_of_iff _ (isLambdaCentralizing_iff ex8Sol κ).symm

/-- Decidability of `IsRhoInvariant ex8Sol` on `Fin 8 → Fin 8`. -/
instance instDecidablePredIsRhoInvariantEx8Sol :
    DecidablePred (IsRhoInvariant ex8Sol) :=
  fun κ ↦ decidable_of_iff _ (isRhoInvariant_iff ex8Sol κ).symm

private def ex8NeitherEquiv :
    {κ : Fin 8 → Fin 8 // IsReflection ex8Sol κ ∧
      ¬ IsLambdaCentralizing ex8Sol κ ∧ ¬ IsRhoInvariant ex8Sol κ} ≃
      Bool × Bool × Bool × Bool × Bool × Bool where
  toFun k :=
    let κ := k.1
    (κ 0 == 0, κ 1 == 0, κ 6 == 0, κ 2 == 2 || κ 2 == 3,
      κ 2 == 2 || κ 2 == 4, κ 4 == 2 || κ 4 == 4)
  invFun := fun ⟨b0, b1, b6, bt, bu, bv⟩ ↦
    let a : Fin 8 := if b0 then 0 else 1
    let b : Fin 8 := if b1 then 0 else 1
    let c : Fin 8 := if b6 then 0 else 1
    let u : Fin 8 := if bt then (if bu then 2 else 3) else (if bu then 4 else 5)
    let v : Fin 8 := if bt then (if bv then 2 else 3) else (if bv then 4 else 5)
    ⟨![a, b, u, u, v, v, c, c], (ex8_neither_iff _).mpr <| by
      refine ⟨by cases b0 <;> simp [a], by cases b1 <;> simp [b],
        by cases b6 <;> simp [c], rfl, rfl, ?_⟩
      cases bt
      · right
        exact ⟨by cases bu <;> simp [u], by cases bv <;> simp [v]⟩
      · left
        exact ⟨by cases bu <;> simp [u], by cases bv <;> simp [v]⟩⟩
  left_inv k := Subtype.ext <| by
    obtain ⟨hk0, hk1, hc67, h23, h45, hmid⟩ := (ex8_neither_iff k.1).mp k.2
    simp only
    have ha : (if (k.1 0 == 0) = true then (0 : Fin 8) else 1) = k.1 0 := by
      rcases hk0 with h0 | h0 <;> simp [h0]
    have hb : (if (k.1 1 == 0) = true then (0 : Fin 8) else 1) = k.1 1 := by
      rcases hk1 with h1 | h1 <;> simp [h1]
    have hc : (if (k.1 6 == 0) = true then (0 : Fin 8) else 1) = k.1 6 := by
      rcases hc67 with ⟨h6, _⟩ | ⟨h6, _⟩ <;> simp [h6]
    have h67 : k.1 6 = k.1 7 := by
      rcases hc67 with ⟨h6, h7⟩ | ⟨h6, h7⟩ <;> rw [h6, h7]
    have huv :
        (if (k.1 2 == 2 || k.1 2 == 3) = true then
          (if (k.1 2 == 2 || k.1 2 == 4) = true then (2 : Fin 8) else 3)
        else (if (k.1 2 == 2 || k.1 2 == 4) = true then 4 else 5)) = k.1 2 ∧
        (if (k.1 2 == 2 || k.1 2 == 3) = true then
          (if (k.1 4 == 2 || k.1 4 == 4) = true then (2 : Fin 8) else 3)
        else (if (k.1 4 == 2 || k.1 4 == 4) = true then 4 else 5)) = k.1 4 := by
      rcases hmid with ⟨h2 | h2, h4 | h4⟩ | ⟨h2 | h2, h4 | h4⟩ <;>
        simp [h2, h4]
    rw [ha, hb, hc, huv.1, huv.2]
    conv_rhs => rw [ex8_vector_eq k.1]
    rw [← h23, ← h45, ← h67]
  right_inv := fun ⟨a, b, c, t, u0, v0⟩ ↦ by
    cases a <;> cases b <;> cases c <;> cases t <;> cases u0 <;> cases v0 <;> rfl

/-- Exact count of reflections for `ex8Sol` that are neither $\lambda$-centralizing nor
$\rho$-invariant: `64` (Section 4 eight-element example). -/
theorem card_neither_reflection_ex8Sol :
    Fintype.card {κ : Fin 8 → Fin 8 // IsReflection ex8Sol κ ∧
      ¬ IsLambdaCentralizing ex8Sol κ ∧ ¬ IsRhoInvariant ex8Sol κ} = 64 := by
  rw [Fintype.card_congr ex8NeitherEquiv]
  simp

/-- Recovery of all 64 neither-$\lambda$-centralizing-nor-$\rho$-invariant reflections of
`ex8Sol` via `\label{prop:gen_caseLV22}` using $\varphi = \psi = \mathrm{ex8Phi} \neq \mathrm{id}$
and $\kappa' = \varphi \circ \kappa \circ \varphi$. -/
theorem exists_decomposition_of_neither_reflection_ex8Sol {κ : Fin 8 → Fin 8}
    (hκ : IsReflection ex8Sol κ)
    (hnlam : ¬ IsLambdaCentralizing ex8Sol κ)
    (hnrho : ¬ IsRhoInvariant ex8Sol κ) :
    ∃ φ ψ κ' : Fin 8 → Fin 8,
      φ ≠ id ∧ ψ ≠ id ∧
      IsLambdaCentralizing ex8Sol φ ∧ IsRhoCentralizing ex8Sol φ ∧
      IsLambdaInvariant ex8Sol φ ∧ IsRhoInvariant ex8Sol φ ∧
      IsLambdaCentralizing ex8Sol ψ ∧ IsRhoCentralizing ex8Sol ψ ∧
      IsLambdaInvariant ex8Sol ψ ∧ IsRhoInvariant ex8Sol ψ ∧
      IsReflection ex8Sol κ' ∧
      ¬ IsLambdaCentralizing ex8Sol κ' ∧ ¬ IsRhoInvariant ex8Sol κ' ∧
      κ = φ ∘ κ' ∘ ψ := by
  obtain ⟨hne, hinv, h1, h2, h3, h4, _, _⟩ := ex8Phi_recovery
  let κ' : Fin 8 → Fin 8 := ex8Phi ∘ κ ∘ ex8Phi
  have hκ' : IsReflection ex8Sol κ' :=
    isReflection_comp_of_centralizing_invariant hκ h1 h2 h3 h4 h1 h2 h3 h4
  have heq : κ = ex8Phi ∘ κ' ∘ ex8Phi := by
    funext x
    simp only [κ', Function.comp_apply]
    rw [hinv x, hinv (κ x)]
  have hnlam' : ¬ IsLambdaCentralizing ex8Sol κ' := fun hlam' ↦ by
    apply hnlam
    rw [heq]
    intro x y
    simp only [Function.comp_apply]
    rw [h1 x (κ' (ex8Phi y)), hlam' x (ex8Phi y), h1 x y]
  have hnrho' : ¬ IsRhoInvariant ex8Sol κ' := fun hrho' ↦ by
    apply hnrho
    rw [heq]
    intro y x
    simp only [Function.comp_apply]
    rw [h4 (κ' (ex8Phi y)) x, hrho' (ex8Phi y) x, h4 y x]
  exact ⟨ex8Phi, ex8Phi, κ', hne, hne, h1, h2, h3, h4, h1, h2, h3, h4, hκ', hnlam', hnrho', heq⟩

end EightElementExample

/-! ### Rack Automorphism Twist Solutions and Dihedral Quandle Example (Section 4) -/

section RackAutTwistExample

/-- Twisted map $r(x, y) = (\varphi(y), y \triangleright \varphi^{-1}(x))$ associated to a left
rack `R` and a shelf automorphism `φ : R ≃◃ R` (Section 4 closing example,
`[DoRySt24x, Theorem 2.15]`). -/
def rackAutTwistSol (R : Type*) [Rack R] (φ : R ≃◃ R) (p : R × R) : R × R :=
  (φ p.2, p.2 ◃ φ.symm p.1)

lemma rackAutTwistSol_def (R : Type*) [Rack R] (φ : R ≃◃ R) (p : R × R) :
    rackAutTwistSol R φ p = (φ p.2, p.2 ◃ φ.symm p.1) := rfl

@[simp, grind =] lemma rackAutTwistSol_apply (R : Type*) [Rack R] (φ : R ≃◃ R) (x y : R) :
    rackAutTwistSol R φ (x, y) = (φ y, y ◃ φ.symm x) := rfl

@[grind =] lemma ybeLeft_rackAutTwistSol (R : Type*) [Rack R] (φ : R ≃◃ R) (x y : R) :
    ybeLeft (rackAutTwistSol R φ) x y = φ y := rfl

@[grind =] lemma ybeRight_rackAutTwistSol (R : Type*) [Rack R] (φ : R ≃◃ R) (y x : R) :
    ybeRight (rackAutTwistSol R φ) y x = y ◃ φ.symm x := rfl

/-- `rackAutTwistSol R φ` is bijective on `R × R`. -/
theorem bijective_rackAutTwistSol (R : Type*) [Rack R] (φ : R ≃◃ R) :
    Function.Bijective (rackAutTwistSol R φ) := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun q ↦ (φ (φ.symm q.1 ◃⁻¹ q.2), φ.symm q.1), ?_, ?_⟩
  · intro ⟨x, y⟩
    simp only [rackAutTwistSol_apply, φ.symm_apply_apply, Rack.invAct_act_eq, φ.apply_symm_apply]
  · intro ⟨u, v⟩
    simp only [rackAutTwistSol_apply, φ.symm_apply_apply, Rack.act_invAct_eq, φ.apply_symm_apply]

/-- `rackAutTwistSol R φ` is a bijective non-degenerate Yang--Baxter solution
(`[DoRySt24x, Theorem 2.15]`, Section 4 closing example). -/
theorem isNondegenerateYBESolution_rackAutTwistSol (R : Type*) [Rack R] (φ : R ≃◃ R) :
    IsNondegenerateYBESolution (rackAutTwistSol R φ) := by
  refine ⟨(isYBESolution_iff_y1_y2_y3 _).mpr ⟨fun _ _ _ ↦ rfl, fun x y z ↦ ?_, fun x y z ↦ ?_⟩,
    fun _ ↦ φ.bijective, fun y ↦ (Rack.act' y).bijective.comp φ.symm.bijective⟩
  · simp only [ybeLeft_rackAutTwistSol, ybeRight_rackAutTwistSol, φ.symm_apply_apply, φ.map_act,
      φ.apply_symm_apply]
  · simp only [ybeRight_rackAutTwistSol, ybeLeft_rackAutTwistSol, φ.symm.map_act,
      φ.symm_apply_apply]
    exact Shelf.self_distrib

/-- Characterization of reflections for `rackAutTwistSol R φ` (Section 4 closing example):
`κ ∈ K(R, r)` iff `κ ∈ End(R, ▷)` and `∀ x y, κ (x ▷ y) = κ (κ x ▷ y)`. -/
theorem isReflection_rackAutTwistSol_iff (R : Type*) [Rack R] (φ : R ≃◃ R) (κ : R → R) :
    IsReflection (rackAutTwistSol R φ) κ ↔
      (∀ x y : R, κ (x ◃ y) = κ x ◃ κ y) ∧ (∀ x y : R, κ (x ◃ y) = κ (κ x ◃ y)) := by
  rw [isReflection_iff_reflT_reflQ]
  have hT_iff :
      (∀ x y : R, reflT (rackAutTwistSol R φ) κ x (κ y) = reflT (rackAutTwistSol R φ) κ x y) ↔
        (∀ x y : R, κ (x ◃ y) = κ (κ x ◃ y)) := by
    have hstep : ∀ x y : R,
        reflT (rackAutTwistSol R φ) κ x y = φ (κ (y ◃ φ.symm x)) := fun x y ↦ rfl
    constructor
    · intro hT x y
      have heq := hT (φ y) x
      rw [hstep, hstep, φ.symm_apply_apply] at heq
      exact (φ.injective heq).symm
    · intro h x y
      rw [hstep, hstep]
      exact congrArg φ (h y (φ.symm x)).symm
  constructor
  · rintro ⟨hT, hQ⟩
    have hT' := hT_iff.mp hT
    refine ⟨fun x y ↦ ?_, hT'⟩
    have hq := hQ (φ (y ◃⁻¹ x)) y
    simp only [reflQ_apply, ybeLeft_rackAutTwistSol, ybeRight_rackAutTwistSol,
      φ.symm_apply_apply] at hq
    rw [← hT' y (y ◃⁻¹ x), Rack.act_invAct_eq, ← hT' x y] at hq
    exact hq.symm
  · rintro ⟨hend, hT'⟩
    refine ⟨hT_iff.mpr hT', fun x y ↦ ?_⟩
    simp only [reflQ_apply, ybeLeft_rackAutTwistSol, ybeRight_rackAutTwistSol, φ.symm_apply_apply]
    rw [← hT' y (φ.symm x), ← hend (y ◃ φ.symm x) y, hT' (y ◃ φ.symm x) y]

/-- `κ` is $\lambda$-centralizing for `rackAutTwistSol R φ` iff `κ ∘ φ = φ ∘ κ`. -/
theorem isLambdaCentralizing_rackAutTwistSol_iff (R : Type*) [Rack R] (φ : R ≃◃ R) (κ : R → R) :
    IsLambdaCentralizing (rackAutTwistSol R φ) κ ↔ κ ∘ φ = φ ∘ κ := by
  rw [isLambdaCentralizing_iff]
  constructor
  · intro h
    funext y
    exact (h y y).symm
  · intro h x y
    exact (congrFun h y).symm

/-- `κ` is $\rho$-invariant for `rackAutTwistSol R φ` iff `κ` is $L$-invariant
(`∀ y z, κ y ◃ z = y ◃ z`). -/
theorem isRhoInvariant_rackAutTwistSol_iff (R : Type*) [Rack R] (φ : R ≃◃ R) (κ : R → R) :
    IsRhoInvariant (rackAutTwistSol R φ) κ ↔ ∀ y z : R, κ y ◃ z = y ◃ z := by
  rw [isRhoInvariant_iff]
  constructor
  · intro h y z
    simpa only [ybeRight_rackAutTwistSol, φ.symm_apply_apply] using h y (φ z)
  · intro h y x
    exact h y (φ.symm x)

/-- Translation automorphism $x \mapsto x + 1$ of the dihedral quandle `Quandle.Dihedral n`. -/
def dihedralShiftAut (n : ℕ) : Quandle.Dihedral n ≃◃ Quandle.Dihedral n where
  toFun x := .ofZMod (x.toZMod + 1)
  invFun x := .ofZMod (x.toZMod - 1)
  left_inv x := Quandle.Dihedral.ext <| by simp
  right_inv x := Quandle.Dihedral.ext <| by simp
  map_act' {x y} := Quandle.Dihedral.ext <| by
    simp only [Quandle.Dihedral.toZMod_ofZMod, Quandle.Dihedral.toZMod_act]
    ring

lemma dihedralShiftAut_def (n : ℕ) (x : Quandle.Dihedral n) :
    dihedralShiftAut n x = .ofZMod (x.toZMod + 1) := rfl

@[simp, grind =] lemma dihedralShiftAut_apply (n : ℕ) (x : Quandle.Dihedral n) :
    dihedralShiftAut n x = .ofZMod (x.toZMod + 1) := rfl

/-- Constant zero map on `Quandle.Dihedral n` is always a reflection for
`rackAutTwistSol (Quandle.Dihedral n) φ`, fails $\rho$-invariance iff $n \notin \{1, 2\}$, and
fails $\lambda$-centralizing whenever `φ (.ofZMod 0) ≠ .ofZMod 0` (in particular for
`φ = dihedralShiftAut n` when $n \neq 1, 2$). -/
theorem dihedral_rackAutTwistSol_const_zero (n : ℕ) (hn1 : n ≠ 1) (hn2 : n ≠ 2) :
    let κ : Quandle.Dihedral n → Quandle.Dihedral n := fun _ ↦ .ofZMod 0
    (∀ φ : Quandle.Dihedral n ≃◃ Quandle.Dihedral n,
      IsReflection (rackAutTwistSol (Quandle.Dihedral n) φ) κ ∧
      ¬ IsRhoInvariant (rackAutTwistSol (Quandle.Dihedral n) φ) κ) ∧
    (∀ φ : Quandle.Dihedral n ≃◃ Quandle.Dihedral n,
      ¬ IsLambdaCentralizing (rackAutTwistSol (Quandle.Dihedral n) φ) κ ↔
        φ (.ofZMod 0) ≠ .ofZMod 0) ∧
    (IsReflection (rackAutTwistSol (Quandle.Dihedral n) (dihedralShiftAut n)) κ ∧
      ¬ IsLambdaCentralizing (rackAutTwistSol (Quandle.Dihedral n) (dihedralShiftAut n)) κ ∧
      ¬ IsRhoInvariant (rackAutTwistSol (Quandle.Dihedral n) (dihedralShiftAut n)) κ) := by
  intro κ
  have htwo : (2 : ZMod n) ≠ 0 := by
    rcases n with _ | _ | _ | n
    · decide
    · exact absurd rfl hn1
    · exact absurd rfl hn2
    · intro h
      change ((2 : ℕ) : ZMod (n + 3)) = 0 at h
      have hdvd : n + 3 ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (n + 3)).mp h
      have hle : n + 3 ≤ 2 := Nat.le_of_dvd (by decide) hdvd
      omega
  have hone : (1 : ZMod n) ≠ 0 := fun h ↦ hn1 (ZMod.one_eq_zero_iff.mp h)
  have hmain : ∀ φ : Quandle.Dihedral n ≃◃ Quandle.Dihedral n,
      IsReflection (rackAutTwistSol (Quandle.Dihedral n) φ) κ ∧
      ¬ IsRhoInvariant (rackAutTwistSol (Quandle.Dihedral n) φ) κ := fun φ ↦ by
    refine ⟨(isReflection_rackAutTwistSol_iff _ φ κ).mpr
        ⟨fun _ _ ↦ Quandle.Dihedral.ext (by simp [κ]), fun _ _ ↦ rfl⟩, fun hrho ↦ ?_⟩
    have hact := (isRhoInvariant_rackAutTwistSol_iff _ φ κ).mp hrho (.ofZMod 1) (.ofZMod 0)
    have h0 := congrArg Quandle.Dihedral.toZMod hact
    simp only [κ, Quandle.Dihedral.toZMod_act, Quandle.Dihedral.toZMod_ofZMod] at h0
    have h2 : (2 : ZMod n) = 0 := by
      calc (2 : ZMod n) = 2 * 1 - 0 := by ring
        _ = 2 * 0 - 0 := h0.symm
        _ = 0 := by ring
    exact htwo h2
  have hlam_iff : ∀ φ : Quandle.Dihedral n ≃◃ Quandle.Dihedral n,
      ¬ IsLambdaCentralizing (rackAutTwistSol (Quandle.Dihedral n) φ) κ ↔
        φ (.ofZMod 0) ≠ .ofZMod 0 := fun φ ↦ by
    rw [isLambdaCentralizing_rackAutTwistSol_iff]
    constructor
    · intro hne heq
      apply hne
      funext x
      exact heq.symm
    · intro hne heq
      exact hne (congrFun heq (.ofZMod 0)).symm
  have hshift_ne : dihedralShiftAut n (.ofZMod 0) ≠ .ofZMod 0 := fun h ↦ by
    have h0 := congrArg Quandle.Dihedral.toZMod h
    simp only [dihedralShiftAut_apply, Quandle.Dihedral.toZMod_ofZMod, zero_add] at h0
    exact hone h0
  exact ⟨hmain, hlam_iff,
    ⟨(hmain (dihedralShiftAut n)).1, (hlam_iff (dihedralShiftAut n)).mpr hshift_ne,
      (hmain (dihedralShiftAut n)).2⟩⟩

end RackAutTwistExample

end Papers.arxiv_2405_19105


