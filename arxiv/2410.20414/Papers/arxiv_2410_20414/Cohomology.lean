module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen Xiong, "Skew-Hom-Lie algebras in
   Semi-Euclidean spaces", arXiv:2410.20414 (v1), https://arxiv.org/abs/2410.20414. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_20414.Coboundary
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Abel

/-!
# Cochain Complex and Nilpotency of Skew-Hom-Lie Coboundary Operators

Formalization of Proposition 3.1 (`d^s ∘ d^s = 0`) and the associated cochain complex of
Zhen Xiong, *"Skew-Hom-Lie algebras in Semi-Euclidean spaces"* (`arXiv:2410.20414v1`, Section 3).

Using the twisted Cartan decomposition established in `Papers.arxiv_2410_20414.Coboundary`, we
prove:
1. Twisting compatibility `(d^s ω).compLinearMap β = -d^{s + 1} (ω.compLinearMap β)`
   (`compLinearMap_twist_coboundary`).
2. Intertwining `L^{s, k + 1}_x (d^s k η) = d^{s + 1} k (L^{s, k}_{β x} η)`
   (`twistedLieDeriv_coboundary`), derived from the commutator identity for `twistedLieDeriv`
   together with the skew-Hom-Jacobi identity and representation bracket compatibility.
3. `d^s (k + 1) (d^s k η) = 0` (`coboundary_coboundary` and `coboundary_comp_coboundary`), packaged
   into `skewHomLieCochainComplex : CochainComplex (ModuleCat R) ℕ`, along with the non-abelian
   real non-vacuity witness `exists_skewHomLie_coboundary_ne_zero`.

## Main declarations

- `Papers.arxiv_2410_20414.compLinearMap_twist_coboundary`: twisting compatibility
  `(d^s ω).compLinearMap β = -d^{s + 1} (ω.compLinearMap β)`.
- `Papers.arxiv_2410_20414.twistedLieDeriv_coboundary`: intertwining of `twistedLieDeriv` and
  `coboundary` in all degrees `k` and shifts `s`.
- `Papers.arxiv_2410_20414.coboundary_coboundary`,
  `Papers.arxiv_2410_20414.coboundary_comp_coboundary`: `d^s (k + 1) (d^s k η) = 0` and
  `d^s (k + 1) ∘ₗ d^s k = 0` for all `s, k : ℕ`.
- `Papers.arxiv_2410_20414.skewHomLieCochainComplex`,
  `Papers.arxiv_2410_20414.skewHomLieCochainComplex_X`,
  `Papers.arxiv_2410_20414.skewHomLieCochainComplex_d_succ`: the cochain complex
  `(C^•(𝔤; V), d^s)` in `ModuleCat R`.
- `Papers.arxiv_2410_20414.exists_skewHomLie_coboundary_ne_zero`: non-abelian real witness with
  `d^0 0 η ≠ 0` and `d^0 1 (d^0 0 η) = 0`.

## Source correspondence

- `main.tex` (`arXiv:2410.20414v1`):
  - Section 3, Proposition 3.1 (L504–554) — `compLinearMap_twist_coboundary`,
    `twistedLieDeriv_coboundary`, `coboundary_coboundary`, `coboundary_comp_coboundary`,
    `skewHomLieCochainComplex`, `exists_skewHomLie_coboundary_ne_zero`
-/

public section

universe u v w

namespace Papers.arxiv_2410_20414

open Fin AlternatingMap

section Cohomology

variable {R : Type u} [CommRing R] {L : Type v} [AddCommGroup L] [Module R L]
variable {V : Type w} [AddCommGroup V] [Module R V]

/-! ### 1. Twisting Compatibility and Lie Derivative Commutator -/

/-- Basic conjugation identity `φ (ρ x (φ⁻¹ v)) = -ρ (β x) v` from `ρ (β x) ∘ φ = -φ ∘ ρ x`. -/
private theorem phi_rho_phi_inv (𝔤 : SkewHomLieAlgebra R L) (φ : V ≃ₗ[R] V)
    (ρ : SkewHomLieRep 𝔤 V (φ : Module.End R V)) (x : L) (v : V) :
    φ (ρ x (φ.symm v)) = -ρ (𝔤.twist x) v := by
  have h := ρ.map_twist_apply x (φ.symm v)
  simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h
  exact neg_eq_iff_eq_neg.mp h.symm

/-- Key `zpow` identity:
`(φ ^ (n + 1)) (ρ x ((φ ^ (m - 1)) v)) = -(φ ^ n) (ρ (β x) ((φ ^ m) v))`. -/
private theorem zpow_succ_rho_zpow_sub_one (𝔤 : SkewHomLieAlgebra R L) (φ : V ≃ₗ[R] V)
    (ρ : SkewHomLieRep 𝔤 V (φ : Module.End R V)) (n m : ℤ) (x : L) (v : V) :
    (φ ^ (n + 1)) (ρ x ((φ ^ (m - 1)) v)) = -(φ ^ n) (ρ (𝔤.twist x) ((φ ^ m) v)) := by
  have h1 : (φ ^ (n + 1)) (ρ x ((φ ^ (m - 1)) v)) =
      (φ ^ n) (φ (ρ x (φ.symm ((φ ^ m) v)))) := by
    have hn : φ ^ (n + 1) = (φ ^ n) * φ := zpow_add_one φ n
    have hm : φ ^ (m - 1) = φ⁻¹ * (φ ^ m) := by
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one]
    rw [hn, hm]
    rfl
  rw [h1, phi_rho_phi_inv, map_neg]

/-- Key `zpow` identity in the opposite direction:
`(φ ^ (n - 1)) (ρ (β x) ((φ ^ (m + 1)) v)) = -(φ ^ n) (ρ x ((φ ^ m) v))`. -/
private theorem zpow_sub_one_rho_twist_zpow_succ (𝔤 : SkewHomLieAlgebra R L) (φ : V ≃ₗ[R] V)
    (ρ : SkewHomLieRep 𝔤 V (φ : Module.End R V)) (n m : ℤ) (x : L) (v : V) :
    (φ ^ (n - 1)) (ρ (𝔤.twist x) ((φ ^ (m + 1)) v)) = -(φ ^ n) (ρ x ((φ ^ m) v)) := by
  have h := zpow_succ_rho_zpow_sub_one 𝔤 φ ρ (n - 1) (m + 1) x v
  simpa [sub_add_cancel, add_sub_cancel_right] using neg_eq_iff_eq_neg.mp h.symm

private theorem curryLeft_compLinearMap_twist (𝔤 : SkewHomLieAlgebra R L) {m : ℕ}
    (ω : L [⋀^Fin (m + 1)]→ₗ[R] V) (x : L) :
    (ω.compLinearMap 𝔤.twist).curryLeft x = (ω.curryLeft (𝔤.twist x)).compLinearMap 𝔤.twist := by
  ext r
  simp only [curryLeft_apply_apply, compLinearMap_apply]
  congr 1
  ext i; cases i using Fin.cases <;> rfl

private theorem compLinearMap_twist_twistedLieDeriv (𝔤 : SkewHomLieAlgebra R L) (φ : V ≃ₗ[R] V)
    (ρ : SkewHomLieRep 𝔤 V (φ : Module.End R V)) (s k : ℕ) (x : L)
    (ω : L [⋀^Fin k]→ₗ[R] V) :
    (twistedLieDeriv 𝔤 φ ρ s k (𝔤.twist x) ω).compLinearMap 𝔤.twist =
      -twistedLieDeriv 𝔤 φ ρ (s + 1) k x (ω.compLinearMap 𝔤.twist) := by
  ext r
  have hcomp (u : Fin k → L) : (ω.compLinearMap 𝔤.twist) u = ω (𝔤.twist ∘ u) := rfl
  simp only [compLinearMap_apply, neg_apply, twistedLieDeriv_apply, hcomp]
  have hfun : (fun i : Fin k ↦ 𝔤.twist (r i)) = 𝔤.twist ∘ r := rfl
  rw [hfun]
  have h1 : (φ ^ ((k + 1 + s : ℕ) : ℤ))
      (ρ (𝔤.twist x) ((φ ^ (-((k + 2 + s : ℕ) : ℤ))) (ω (𝔤.twist ∘ (𝔤.twist ∘ r))))) =
      -(φ ^ ((k + 1 + (s + 1) : ℕ) : ℤ))
        (ρ x ((φ ^ (-((k + 2 + (s + 1) : ℕ) : ℤ))) (ω (𝔤.twist ∘ (𝔤.twist ∘ r))))) := by
    have h := zpow_succ_rho_zpow_sub_one 𝔤 φ ρ
      ((k + 1 + s : ℕ) : ℤ) (-((k + 2 + s : ℕ) : ℤ)) x (ω (𝔤.twist ∘ (𝔤.twist ∘ r)))
    have hex1 : (((k + 1 + s : ℕ) : ℤ) + 1) = ((k + 1 + (s + 1) : ℕ) : ℤ) := by omega
    have hex2 : (-((k + 2 + s : ℕ) : ℤ) - 1) = -((k + 2 + (s + 1) : ℕ) : ℤ) := by omega
    rw [hex1, hex2] at h
    exact neg_eq_iff_eq_neg.mp h.symm
  have hsum : (∑ j : Fin k,
      ω (Function.update (𝔤.twist ∘ (𝔤.twist ∘ r)) j (𝔤.bracket (𝔤.twist x) (𝔤.twist (r j))))) =
      -∑ j : Fin k,
        ω (𝔤.twist ∘ Function.update (𝔤.twist ∘ r) j (𝔤.bracket x (r j))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hupd : 𝔤.twist ∘ Function.update (𝔤.twist ∘ r) j (𝔤.bracket x (r j)) =
        Function.update (𝔤.twist ∘ (𝔤.twist ∘ r)) j
          ((-1 : R) • 𝔤.bracket (𝔤.twist x) (𝔤.twist (r j))) := by
      ext i
      by_cases hi : i = j
      · subst hi; simp [𝔤.map_bracket]
      · simp [hi]
    rw [hupd, ω.map_update_smul, neg_one_smul, neg_neg]
  rw [h1, hsum]
  abel

/-- Precomposing `d^s ω` with the twisting endomorphism `β` shifts `s` by `+1` with a minus sign:
`(d^s ω).compLinearMap β = -d^{s + 1} (ω.compLinearMap β)`. -/
theorem compLinearMap_twist_coboundary (𝔤 : SkewHomLieAlgebra R L) (φ : V ≃ₗ[R] V)
    (ρ : SkewHomLieRep 𝔤 V (φ : Module.End R V)) (k s : ℕ)
    (ω : L [⋀^Fin k]→ₗ[R] V) :
    (coboundary 𝔤 φ ρ s k ω).compLinearMap 𝔤.twist =
      -coboundary 𝔤 φ ρ (s + 1) k (ω.compLinearMap 𝔤.twist) := by
  induction k generalizing s with
  | zero =>
    ext v
    have h0 : (ω.compLinearMap 𝔤.twist) ![] = ω ![] := by
      change ω (𝔤.twist ∘ ![]) = ω ![]
      rw [Subsingleton.elim (𝔤.twist ∘ ![]) ![]]
    simp only [compLinearMap_apply, neg_apply, coboundary_zero_apply, h0]
    have h := zpow_succ_rho_zpow_sub_one 𝔤 φ ρ
      ((1 + s : ℕ) : ℤ) (-((2 + s : ℕ) : ℤ)) (v 0) (ω ![])
    have hex1 : (((1 + s : ℕ) : ℤ) + 1) = ((1 + (s + 1) : ℕ) : ℤ) := by omega
    have hex2 : (-((2 + s : ℕ) : ℤ) - 1) = -((2 + (s + 1) : ℕ) : ℤ) := by omega
    rw [hex1, hex2] at h
    exact neg_eq_iff_eq_neg.mp h.symm
  | succ m ih =>
    refine curryLeft_injective (LinearMap.ext fun x ↦ ?_)
    have hsub (a b : L [⋀^Fin (m + 1)]→ₗ[R] V) :
        (a - b).compLinearMap 𝔤.twist = a.compLinearMap 𝔤.twist - b.compLinearMap 𝔤.twist := by
      ext r; rfl
    have hneg_cur (a : L [⋀^Fin (m + 2)]→ₗ[R] V) : (-a).curryLeft x = -(a.curryLeft x) :=
      congr($(map_neg curryLeftLinearMap a) x)
    rw [curryLeft_compLinearMap_twist, curryLeft_coboundary_succ, hsub,
      compLinearMap_twist_twistedLieDeriv, ih (s + 1) (ω.curryLeft (𝔤.twist (𝔤.twist x))),
      hneg_cur, curryLeft_coboundary_succ, curryLeft_compLinearMap_twist]
    abel

private theorem zpow_zpow_apply (φ : V ≃ₗ[R] V) (a b : ℤ) (v : V) :
    (φ ^ a) ((φ ^ b) v) = (φ ^ (a + b)) v := by
  change (φ ^ a * φ ^ b) v = _
  rw [← zpow_add]

private theorem zpow_succ_apply (φ : V ≃ₗ[R] V) (a : ℤ) (v : V) :
    (φ ^ (a + 1)) v = φ ((φ ^ a) v) := by
  rw [add_comm, zpow_add, zpow_one]; rfl

private theorem zpow_zero_apply (φ : V ≃ₗ[R] V) (v : V) :
    (φ ^ (0 : ℤ)) v = v := by
  rw [zpow_zero]; rfl

/-- Commutator identity for the twisted Lie derivatives:
`L^{s + 1}_x (L^s_{β y} η) - L^{s + 1}_y (L^s_{β x} η) = (L^s_{[x, y]} η).compLinearMap β`. -/
private theorem twistedLieDeriv_comm (𝔤 : SkewHomLieAlgebra R L) (φ : V ≃ₗ[R] V)
    (ρ : SkewHomLieRep 𝔤 V (φ : Module.End R V)) (s k : ℕ) (x y : L)
    (η : L [⋀^Fin k]→ₗ[R] V) (w : Fin k → L) :
    twistedLieDeriv 𝔤 φ ρ (s + 1) k x (twistedLieDeriv 𝔤 φ ρ s k (𝔤.twist y) η) w -
      twistedLieDeriv 𝔤 φ ρ (s + 1) k y (twistedLieDeriv 𝔤 φ ρ s k (𝔤.twist x) η) w =
      twistedLieDeriv 𝔤 φ ρ s k (𝔤.bracket x y) η (𝔤.twist ∘ w) := by
  simp only [twistedLieDeriv_apply, map_sub, Finset.sum_sub_distrib, Function.comp_apply]
  have hrep_term (u v : L) :
      (φ ^ ((k + 1 + (s + 1) : ℕ) : ℤ))
        (ρ u ((φ ^ (-((k + 2 + (s + 1) : ℕ) : ℤ)))
          ((φ ^ ((k + 1 + s : ℕ) : ℤ))
            (ρ (𝔤.twist v) ((φ ^ (-((k + 2 + s : ℕ) : ℤ))) (η (𝔤.twist ∘ (𝔤.twist ∘ w)))))))) =
      (φ ^ ((k + 1 + s : ℕ) : ℤ))
        (ρ (𝔤.twist u) (ρ v ((φ ^ (-((k + 3 + s : ℕ) : ℤ))) (η (𝔤.twist ∘ (𝔤.twist ∘ w)))))) := by
    have hz : (φ ^ (-((k + 2 + (s + 1) : ℕ) : ℤ)))
        ((φ ^ ((k + 1 + s : ℕ) : ℤ))
          (ρ (𝔤.twist v) ((φ ^ (-((k + 2 + s : ℕ) : ℤ))) (η (𝔤.twist ∘ (𝔤.twist ∘ w)))))) =
        (φ ^ (-2 : ℤ))
          (ρ (𝔤.twist v) ((φ ^ (-((k + 2 + s : ℕ) : ℤ))) (η (𝔤.twist ∘ (𝔤.twist ∘ w))))) := by
      rw [zpow_zpow_apply]; congr 2; omega
    rw [hz]
    have hz2 : (φ ^ (-2 : ℤ))
        (ρ (𝔤.twist v) ((φ ^ (-((k + 2 + s : ℕ) : ℤ))) (η (𝔤.twist ∘ (𝔤.twist ∘ w))))) =
        (φ ^ (-1 : ℤ)) ((φ ^ (-1 : ℤ)) (ρ (𝔤.twist v)
          ((φ ^ ((-((k + 3 + s : ℕ) : ℤ)) + 1)) (η (𝔤.twist ∘ (𝔤.twist ∘ w)))))) := by
      have hexp_in : (-((k + 3 + s : ℕ) : ℤ)) + 1 = -((k + 2 + s : ℕ) : ℤ) := by omega
      rw [hexp_in, zpow_zpow_apply]; congr 2
    rw [hz2]
    have hinner := zpow_sub_one_rho_twist_zpow_succ 𝔤 φ ρ 0 (-((k + 3 + s : ℕ) : ℤ)) v
      (η (𝔤.twist ∘ (𝔤.twist ∘ w)))
    simp only [zero_sub, zpow_zero_apply] at hinner
    rw [hinner, map_neg, map_neg, map_neg]
    have houter := zpow_succ_rho_zpow_sub_one 𝔤 φ ρ ((k + 1 + s : ℕ) : ℤ) 0 u
      (ρ v ((φ ^ (-((k + 3 + s : ℕ) : ℤ))) (η (𝔤.twist ∘ (𝔤.twist ∘ w)))))
    have hexp : (((k + 1 + s : ℕ) : ℤ) + 1) = ((k + 1 + (s + 1) : ℕ) : ℤ) := by omega
    simp only [zero_sub, zpow_zero_apply, hexp] at houter
    rw [houter, neg_neg]
  have hrep_rhs :
      (φ ^ ((k + 1 + s : ℕ) : ℤ))
        (ρ (𝔤.bracket x y) ((φ ^ (-((k + 2 + s : ℕ) : ℤ))) (η (𝔤.twist ∘ (𝔤.twist ∘ w))))) =
      (φ ^ ((k + 1 + s : ℕ) : ℤ))
        (ρ (𝔤.twist x) (ρ y ((φ ^ (-((k + 3 + s : ℕ) : ℤ))) (η (𝔤.twist ∘ (𝔤.twist ∘ w)))))) -
      (φ ^ ((k + 1 + s : ℕ) : ℤ))
        (ρ (𝔤.twist y) (ρ x ((φ ^ (-((k + 3 + s : ℕ) : ℤ))) (η (𝔤.twist ∘ (𝔤.twist ∘ w)))))) := by
    have hm : (φ ^ (-((k + 2 + s : ℕ) : ℤ))) (η (𝔤.twist ∘ (𝔤.twist ∘ w))) =
        φ ((φ ^ (-((k + 3 + s : ℕ) : ℤ))) (η (𝔤.twist ∘ (𝔤.twist ∘ w)))) := by
      have : -((k + 2 + s : ℕ) : ℤ) = (-((k + 3 + s : ℕ) : ℤ)) + 1 := by omega
      rw [this, zpow_succ_apply]
    rw [hm]
    have hrep := ρ.map_bracket_apply x y
      ((φ ^ (-((k + 3 + s : ℕ) : ℤ))) (η (𝔤.twist ∘ (𝔤.twist ∘ w))))
    simp only [LinearEquiv.coe_coe] at hrep
    rw [hrep, map_sub]
  have hcross (u v : L) :
      (φ ^ ((k + 1 + (s + 1) : ℕ) : ℤ))
        (ρ u ((φ ^ (-((k + 2 + (s + 1) : ℕ) : ℤ)))
          (∑ j : Fin k, η (Function.update (𝔤.twist ∘ (𝔤.twist ∘ w)) j
            (𝔤.bracket (𝔤.twist v) (𝔤.twist (w j))))))) =
      ∑ j : Fin k, (φ ^ ((k + 1 + s : ℕ) : ℤ))
        (ρ (𝔤.twist u) ((φ ^ (-((k + 2 + s : ℕ) : ℤ)))
          (η (𝔤.twist ∘ Function.update (𝔤.twist ∘ w) j (𝔤.bracket v (w j)))))) := by
    rw [map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hupd : 𝔤.twist ∘ Function.update (𝔤.twist ∘ w) j (𝔤.bracket v (w j)) =
        Function.update (𝔤.twist ∘ (𝔤.twist ∘ w)) j
          ((-1 : R) • 𝔤.bracket (𝔤.twist v) (𝔤.twist (w j))) := by
      ext m
      by_cases hm : m = j
      · subst hm; simp [𝔤.map_bracket]
      · simp [hm]
    rw [hupd, η.map_update_smul, neg_one_smul, map_neg, map_neg, map_neg]
    have hconj := zpow_succ_rho_zpow_sub_one 𝔤 φ ρ
      ((k + 1 + s : ℕ) : ℤ) (-((k + 2 + s : ℕ) : ℤ)) u
      (η (Function.update (𝔤.twist ∘ (𝔤.twist ∘ w)) j (𝔤.bracket (𝔤.twist v) (𝔤.twist (w j)))))
    have hex1 : (((k + 1 + s : ℕ) : ℤ) + 1) = ((k + 1 + (s + 1) : ℕ) : ℤ) := by omega
    have hex2 : (-((k + 2 + s : ℕ) : ℤ) - 1) = -((k + 2 + (s + 1) : ℕ) : ℤ) := by omega
    rw [hex1, hex2] at hconj
    exact hconj
  have hbr_double :
      (∑ m : Fin k, ∑ j : Fin k,
          η (Function.update (𝔤.twist ∘ Function.update (𝔤.twist ∘ w) m (𝔤.bracket x (w m))) j
            (𝔤.bracket (𝔤.twist y) (Function.update (𝔤.twist ∘ w) m (𝔤.bracket x (w m)) j)))) -
      (∑ m : Fin k, ∑ j : Fin k,
          η (Function.update (𝔤.twist ∘ Function.update (𝔤.twist ∘ w) m (𝔤.bracket y (w m))) j
            (𝔤.bracket (𝔤.twist x) (Function.update (𝔤.twist ∘ w) m (𝔤.bracket y (w m)) j)))) =
      -∑ j : Fin k, η (Function.update (𝔤.twist ∘ (𝔤.twist ∘ w)) j
        (𝔤.bracket (𝔤.bracket x y) (𝔤.twist (w j)))) := by
    have hsplit (a b : L) :
        (∑ m : Fin k, ∑ j : Fin k,
          η (Function.update (𝔤.twist ∘ Function.update (𝔤.twist ∘ w) m (𝔤.bracket a (w m))) j
            (𝔤.bracket (𝔤.twist b) (Function.update (𝔤.twist ∘ w) m (𝔤.bracket a (w m)) j)))) =
        (∑ j : Fin k, η (Function.update (𝔤.twist ∘ (𝔤.twist ∘ w)) j
          (𝔤.bracket (𝔤.twist b) (𝔤.bracket a (w j))))) +
        ∑ m : Fin k, ∑ j ∈ Finset.univ.erase m,
          η (Function.update (Function.update (𝔤.twist ∘ (𝔤.twist ∘ w)) m
              (-𝔤.bracket (𝔤.twist a) (𝔤.twist (w m)))) j
            (𝔤.bracket (𝔤.twist b) (𝔤.twist (w j)))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m)]
      congr 1
      · congr 1
        ext r; by_cases hr : r = m <;> simp [hr]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjm : j ≠ m := Finset.ne_of_mem_erase hj
        congr 1
        ext r
        by_cases hrj : r = j
        · subst hrj; simp [hjm]
        · by_cases hrm : r = m
          · subst hrm; simp [hjm.symm, 𝔤.map_bracket]
          · simp [hrj, hrm]
    simp only [hsplit]
    have h_erase (f : Fin k → Fin k → V) :
        (∑ m : Fin k, ∑ j ∈ Finset.univ.erase m, f m j) =
          ∑ m : Fin k, ∑ j : Fin k, if j = m then 0 else f m j := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      symm
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m)]
      simp only [↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp [Finset.ne_of_mem_erase hj]
    have hoff :
        (∑ m : Fin k, ∑ j ∈ Finset.univ.erase m,
          η (Function.update (Function.update (𝔤.twist ∘ (𝔤.twist ∘ w)) m
              (-𝔤.bracket (𝔤.twist x) (𝔤.twist (w m)))) j
            (𝔤.bracket (𝔤.twist y) (𝔤.twist (w j))))) =
        ∑ m : Fin k, ∑ j ∈ Finset.univ.erase m,
          η (Function.update (Function.update (𝔤.twist ∘ (𝔤.twist ∘ w)) m
              (-𝔤.bracket (𝔤.twist y) (𝔤.twist (w m)))) j
            (𝔤.bracket (𝔤.twist x) (𝔤.twist (w j)))) := by
      rw [h_erase, h_erase, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hmj : m = j
      · subst hmj; simp
      · have hjm : j ≠ m := Ne.symm hmj
        simp only [hmj, hjm, ↓reduceIte]
        have hupd1 :
            Function.update (Function.update (𝔤.twist ∘ (𝔤.twist ∘ w)) m
                (-𝔤.bracket (𝔤.twist x) (𝔤.twist (w m)))) j
              (𝔤.bracket (𝔤.twist y) (𝔤.twist (w j))) =
            Function.update (Function.update (Function.update (𝔤.twist ∘ (𝔤.twist ∘ w)) m
                (𝔤.bracket (𝔤.twist x) (𝔤.twist (w m)))) j
              (𝔤.bracket (𝔤.twist y) (𝔤.twist (w j)))) m
              ((-1 : R) • 𝔤.bracket (𝔤.twist x) (𝔤.twist (w m))) := by
          ext r
          by_cases hrj : r = j
          · subst hrj; simp [hjm]
          · by_cases hrm : r = m
            · subst hrm; simp [hmj]
            · simp [hrj, hrm]
        have hupd2 :
            Function.update (Function.update (𝔤.twist ∘ (𝔤.twist ∘ w)) j
                (-𝔤.bracket (𝔤.twist y) (𝔤.twist (w j)))) m
              (𝔤.bracket (𝔤.twist x) (𝔤.twist (w m))) =
            Function.update (Function.update (Function.update (𝔤.twist ∘ (𝔤.twist ∘ w)) m
                (𝔤.bracket (𝔤.twist x) (𝔤.twist (w m)))) j
              (𝔤.bracket (𝔤.twist y) (𝔤.twist (w j)))) j
              ((-1 : R) • 𝔤.bracket (𝔤.twist y) (𝔤.twist (w j))) := by
          ext r
          by_cases hrm : r = m
          · subst hrm; simp [hmj]
          · by_cases hrj : r = j
            · subst hrj; simp [hjm]
            · simp [hrm, hrj]
        rw [hupd1, hupd2, η.map_update_smul, η.map_update_smul, neg_one_smul, neg_one_smul]
        congr 2
        ext r
        by_cases hrm : r = m
        · subst hrm; simp [hmj]
        · by_cases hrj : r = j
          · subst hrj; simp [hjm]
          · simp [hrm, hrj]
    rw [hoff]
    have hdiag :
        (∑ j : Fin k, η (Function.update (𝔤.twist ∘ (𝔤.twist ∘ w)) j
          (𝔤.bracket (𝔤.twist y) (𝔤.bracket x (w j))))) -
        (∑ j : Fin k, η (Function.update (𝔤.twist ∘ (𝔤.twist ∘ w)) j
          (𝔤.bracket (𝔤.twist x) (𝔤.bracket y (w j))))) =
        -∑ j : Fin k, η (Function.update (𝔤.twist ∘ (𝔤.twist ∘ w)) j
          (𝔤.bracket (𝔤.bracket x y) (𝔤.twist (w j)))) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hneg :
          -η (Function.update (𝔤.twist ∘ (𝔤.twist ∘ w)) j
            (𝔤.bracket (𝔤.twist x) (𝔤.bracket y (w j)))) =
          η (Function.update (𝔤.twist ∘ (𝔤.twist ∘ w)) j
            (-𝔤.bracket (𝔤.twist x) (𝔤.bracket y (w j)))) := by
        rw [← neg_one_smul R (𝔤.bracket (𝔤.twist x) (𝔤.bracket y (w j))), η.map_update_smul,
          neg_one_smul]
      rw [sub_eq_add_neg, hneg, ← η.map_update_add]
      have hj : 𝔤.bracket (𝔤.twist y) (𝔤.bracket x (w j)) +
          -𝔤.bracket (𝔤.twist x) (𝔤.bracket y (w j)) =
          -𝔤.bracket (𝔤.bracket x y) (𝔤.twist (w j)) := by
        have hjac := 𝔤.hom_jacobi x y (w j)
        rw [𝔤.bracket_skew (𝔤.bracket y (w j)) (𝔤.twist x),
          𝔤.bracket_skew (w j) x, ← neg_one_smul R (𝔤.bracket x (w j)), map_smul,
          LinearMap.smul_apply, neg_one_smul,
          𝔤.bracket_skew (𝔤.bracket x (w j)) (𝔤.twist y), neg_neg] at hjac
        rw [← sub_eq_zero]
        have h1 : 𝔤.bracket (𝔤.twist y) (𝔤.bracket x (w j)) +
            -𝔤.bracket (𝔤.twist x) (𝔤.bracket y (w j)) -
            -𝔤.bracket (𝔤.bracket x y) (𝔤.twist (w j)) =
            -(𝔤.bracket (𝔤.twist x) (𝔤.bracket y (w j))) +
            𝔤.bracket (𝔤.twist y) (𝔤.bracket x (w j)) +
            𝔤.bracket (𝔤.bracket x y) (𝔤.twist (w j)) := by abel
        rw [h1, hjac]
      rw [hj, ← neg_one_smul R (𝔤.bracket (𝔤.bracket x y) (𝔤.twist (w j))), η.map_update_smul,
        neg_one_smul]
    rw [add_sub_add_right_eq_sub, hdiag]
  rw [hrep_term x y, hrep_term y x, hrep_rhs, hcross x y, hcross y x,
    sub_eq_iff_eq_add.mp hbr_double]
  abel

/-! ### 2. Intertwining, `d^s ∘ d^s = 0`, and Cochain Complex -/

/-- Intertwining of `twistedLieDeriv` and `coboundary` in all degrees `k` and shifts `s`. -/
theorem twistedLieDeriv_coboundary (𝔤 : SkewHomLieAlgebra R L) (φ : V ≃ₗ[R] V)
    (ρ : SkewHomLieRep 𝔤 V (φ : Module.End R V)) (k s : ℕ) (x : L)
    (η : L [⋀^Fin k]→ₗ[R] V) :
    twistedLieDeriv 𝔤 φ ρ s (k + 1) x (coboundary 𝔤 φ ρ s k η) =
      coboundary 𝔤 φ ρ (s + 1) k (twistedLieDeriv 𝔤 φ ρ s k (𝔤.twist x) η) := by
  induction k generalizing s x with
  | zero =>
    refine curryLeft_injective (LinearMap.ext fun y ↦ ?_)
    ext w
    have hw : w = ![] := Subsingleton.elim w ![]
    subst hw
    have h0 := twistedLieDeriv_comm 𝔤 φ ρ s 0 x y η ![]
    simp only [curryLeft_apply_apply, curryLeft_coboundary_zero]
    rw [twistedLieDeriv_apply 𝔤 φ ρ s 1 x (coboundary 𝔤 φ ρ s 0 η) ![y]]
    simp only [Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero]
    have hcomp : (𝔤.twist ∘ ![y]) = ![𝔤.twist y] := by ext i; fin_cases i; rfl
    have hupd : Function.update ![𝔤.twist y] 0 (𝔤.bracket x y) = ![𝔤.bracket x y] := by
      ext i; fin_cases i; rfl
    rw [hcomp, hupd]
    simp only [coboundary_zero_apply, Matrix.cons_val_zero]
    have htw0 : (𝔤.twist ∘ (![] : Fin 0 → L)) = ![] := Subsingleton.elim _ ![]
    simp only [twistedLieDeriv_apply, Nat.zero_add, Finset.univ_eq_empty, Finset.sum_empty,
      sub_zero, htw0] at h0 ⊢
    have he1 : 1 + 1 + s = 1 + (s + 1) := by omega
    have he2 : 1 + 2 + s = 2 + (s + 1) := by omega
    simp only [he1, he2] at h0 ⊢
    rw [← h0]
    abel
  | succ k ih =>
    refine curryLeft_injective (LinearMap.ext fun y ↦ ?_)
    ext w
    rw [curryLeft_twistedLieDeriv 𝔤 φ ρ s (k + 1) x y (coboundary 𝔤 φ ρ s (k + 1) η),
      curryLeft_coboundary_succ, curryLeft_coboundary_succ, twistedLieDeriv_sub,
      curryLeft_twistedLieDeriv 𝔤 φ ρ s k (𝔤.twist x) (𝔤.twist y) η, map_sub]
    simp only [sub_apply, curryLeftTwistTail_apply]
    have htail_d :
        coboundary 𝔤 φ ρ s (k + 1) η (Matrix.vecCons (𝔤.bracket x y) (𝔤.twist ∘ w)) =
        twistedLieDeriv 𝔤 φ ρ s (k + 1) (𝔤.bracket x y) η (𝔤.twist ∘ w) -
          coboundary 𝔤 φ ρ (s + 1) k (η.curryLeft (𝔤.twist (𝔤.bracket x y))) (𝔤.twist ∘ w) := by
      rw [← curryLeft_apply_apply, curryLeft_coboundary_succ, sub_apply]
    have hcomp_tw :
        coboundary 𝔤 φ ρ (s + 1) k (η.curryLeft (𝔤.bracket (𝔤.twist x) (𝔤.twist y)))
          (𝔤.twist ∘ w) =
        -coboundary 𝔤 φ ρ (s + 2) k
          (curryLeftTwistTail 𝔤 (𝔤.bracket (𝔤.twist x) (𝔤.twist y)) η) w := by
      have h := congrFun (congrArg DFunLike.coe
        (compLinearMap_twist_coboundary 𝔤 φ ρ k (s + 1)
          (η.curryLeft (𝔤.bracket (𝔤.twist x) (𝔤.twist y))))) w
      rw [← curryLeftTwistTail_def] at h
      exact h
    have hcur_neg : η.curryLeft (-𝔤.bracket (𝔤.twist x) (𝔤.twist y)) =
        -η.curryLeft (𝔤.bracket (𝔤.twist x) (𝔤.twist y)) :=
      (curryLeftLinearMap η).map_neg _
    rw [htail_d, 𝔤.map_bracket, hcur_neg, map_neg, neg_apply, hcomp_tw,
      ih (s + 1) x (η.curryLeft (𝔤.twist (𝔤.twist y))),
      ← twistedLieDeriv_comm 𝔤 φ ρ s (k + 1) x y η w]
    abel

/-- The coboundary operator `d^s` squares to zero (`d^s (k + 1) (d^s k η) = 0`) for every
`s, k : ℕ` and every `k`-cochain `η`. -/
theorem coboundary_coboundary (𝔤 : SkewHomLieAlgebra R L) (φ : V ≃ₗ[R] V)
    (ρ : SkewHomLieRep 𝔤 V (φ : Module.End R V)) (s k : ℕ) (η : L [⋀^Fin k]→ₗ[R] V) :
    coboundary 𝔤 φ ρ s (k + 1) (coboundary 𝔤 φ ρ s k η) = 0 := by
  induction k generalizing s with
  | zero =>
    refine curryLeft_injective (LinearMap.ext fun x ↦ ?_)
    rw [curryLeft_coboundary_succ, curryLeft_coboundary_zero, twistedLieDeriv_coboundary,
      sub_self]
    ext w; rfl
  | succ k ih =>
    refine curryLeft_injective (LinearMap.ext fun x ↦ ?_)
    rw [curryLeft_coboundary_succ, curryLeft_coboundary_succ, map_sub,
      twistedLieDeriv_coboundary, ih (s + 1) (η.curryLeft (𝔤.twist (𝔤.twist x))), sub_zero,
      sub_self]
    ext w; rfl

/-- Operator-composition form of `coboundary_coboundary`: `d^s (k + 1) ∘ₗ d^s k = 0`. -/
@[simp, grind =]
theorem coboundary_comp_coboundary (𝔤 : SkewHomLieAlgebra R L) (φ : V ≃ₗ[R] V)
    (ρ : SkewHomLieRep 𝔤 V (φ : Module.End R V)) (s k : ℕ) :
    coboundary 𝔤 φ ρ s (k + 1) ∘ₗ coboundary 𝔤 φ ρ s k = 0 :=
  LinearMap.ext (coboundary_coboundary 𝔤 φ ρ s k)

/-- Cochain complex `(C^•(𝔤; V), d^s)` in `ModuleCat R` induced by `coboundary 𝔤 φ ρ s`. -/
@[expose] noncomputable def skewHomLieCochainComplex (𝔤 : SkewHomLieAlgebra R L) (φ : V ≃ₗ[R] V)
    (ρ : SkewHomLieRep 𝔤 V (φ : Module.End R V)) (s : ℕ) :
    CochainComplex (ModuleCat R) ℕ :=
  CochainComplex.of (fun k ↦ ModuleCat.of R (L [⋀^Fin k]→ₗ[R] V))
    (fun k ↦ ModuleCat.ofHom (coboundary 𝔤 φ ρ s k)) fun k ↦ by
      rw [← ModuleCat.ofHom_comp, coboundary_comp_coboundary, ModuleCat.ofHom_zero]

/-- Degree-`k` object of `skewHomLieCochainComplex 𝔤 φ ρ s`. -/
@[simp, grind =]
theorem skewHomLieCochainComplex_X (𝔤 : SkewHomLieAlgebra R L) (φ : V ≃ₗ[R] V)
    (ρ : SkewHomLieRep 𝔤 V (φ : Module.End R V)) (s k : ℕ) :
    (skewHomLieCochainComplex 𝔤 φ ρ s).X k = ModuleCat.of R (L [⋀^Fin k]→ₗ[R] V) := by rfl

/-- Differential `k → k + 1` of `skewHomLieCochainComplex 𝔤 φ ρ s`. -/
@[simp, grind =]
theorem skewHomLieCochainComplex_d_succ (𝔤 : SkewHomLieAlgebra R L) (φ : V ≃ₗ[R] V)
    (ρ : SkewHomLieRep 𝔤 V (φ : Module.End R V)) (s k : ℕ) :
    (skewHomLieCochainComplex 𝔤 φ ρ s).d k (k + 1) = ModuleCat.ofHom (coboundary 𝔤 φ ρ s k) := by
  simp [skewHomLieCochainComplex]

end Cohomology

/-- Non-vacuity witness over `ℝ`: there exist a non-abelian real skew-Hom-Lie algebra `𝔤`, an
invertible endomorphism `φ : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ)`, a representation `ρ` of `𝔤` with
respect to `φ`, and a `0`-cochain `η` such that `coboundary 𝔤 φ ρ 0 0 η ≠ 0` while
`coboundary 𝔤 φ ρ 0 1 (coboundary 𝔤 φ ρ 0 0 η) = 0`. -/
theorem exists_skewHomLie_coboundary_ne_zero :
    ∃ (𝔤 : SkewHomLieAlgebra ℝ (Module.End ℝ (Fin 2 → ℝ)))
      (φ : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ))
      (ρ : SkewHomLieRep 𝔤 (Fin 2 → ℝ) (φ : Module.End ℝ (Fin 2 → ℝ)))
      (η : (Module.End ℝ (Fin 2 → ℝ)) [⋀^Fin 0]→ₗ[ℝ] (Fin 2 → ℝ)),
      𝔤.bracket ≠ 0 ∧ coboundary 𝔤 φ ρ 0 0 η ≠ 0 ∧
        coboundary 𝔤 φ ρ 0 1 (coboundary 𝔤 φ ρ 0 0 η) = 0 := by
  let e : Matrix (Fin 2) (Fin 2) ℝ ≃ₐ[ℝ] Module.End ℝ (Fin 2 → ℝ) := Matrix.toLinAlgEquiv'
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![-1, 0]]
  let MA : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
  let MB : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
  have hM : M * M = -1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.neg_apply, Matrix.one_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> norm_num [M]
  have hα : e M * e M = -1 := by
    rw [← map_mul, hM, map_neg, map_one]
  let 𝔤 := glSkewHomLieAlgebra (e M) hα
  let φ := endTwistEquiv (e M) hα
  let ρ : SkewHomLieRep 𝔤 (Fin 2 → ℝ) (φ : Module.End ℝ (Fin 2 → ℝ)) :=
    endSkewHomLieRep (e M) hα
  let η : (Module.End ℝ (Fin 2 → ℝ)) [⋀^Fin 0]→ₗ[ℝ] (Fin 2 → ℝ) :=
    AlternatingMap.constOfIsEmpty ℝ (Module.End ℝ (Fin 2 → ℝ)) (Fin 0) ![1, 0]
  refine ⟨𝔤, φ, ρ, η, ?_, ?_, coboundary_coboundary 𝔤 φ ρ 0 0 η⟩
  · intro hbr
    have hAB := LinearMap.congr_fun (LinearMap.congr_fun hbr (e MA)) (e MB)
    rw [glSkewHomLieAlgebra_bracket, glSkewBracket_apply, LinearMap.zero_apply,
      LinearMap.zero_apply] at hAB
    have hmat := congrArg e.symm hAB
    simp only [map_sub, map_mul, AlgEquiv.symm_apply_apply] at hmat
    have h11 := congrFun (congrFun hmat 1) 1
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two] at h11
    norm_num [M, MA, MB] at h11
  · intro hd
    have hv := congrFun (congrArg (fun ω ↦ ω ![1]) hd) 1
    simp only [coboundary_zero_apply, zero_apply, Pi.zero_apply, Nat.add_zero, Nat.cast_one,
      Nat.cast_ofNat, zpow_one, Matrix.cons_val_zero] at hv
    have hinv2 : (φ ^ (-2 : ℤ)) (η ![]) = -![1, 0] := by
      have hz : (φ ^ (-2 : ℤ)) (η ![]) = φ.symm (φ.symm ![1, 0]) := by
        change ((φ ^ (-1 : ℤ)) * (φ ^ (-1 : ℤ))) ![1, 0] = _
        rw [zpow_neg_one]
        rfl
      have hsymm (u : Fin 2 → ℝ) : φ.symm u = -(e M u) := endTwistEquiv_symm_apply (e M) hα u
      rw [hz, hsymm, hsymm, map_neg, neg_neg]
      have hmul : (e M * e M) ![1, 0] = (-1 : Module.End ℝ (Fin 2 → ℝ)) ![1, 0] :=
        congrArg (· ![1, 0]) hα
      exact hmul
    rw [hinv2] at hv
    simp only [ρ, φ, endSkewHomLieRep_apply, LinearMap.neg_apply, one_apply_eq_self, neg_neg,
      endTwistEquiv_apply, e, Matrix.toLinAlgEquiv'_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, M, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hv
    norm_num at hv

end Papers.arxiv_2410_20414
