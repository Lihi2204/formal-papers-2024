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

public import Papers.arxiv_2410_20414.Representation
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import TauCeti.Data.Fin.Tuple.Basic
public import TauCeti.LinearAlgebra.Alternating.Curry

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Shifted Coboundary Operators of Skew-Hom-Lie Algebras

Construction and explicit alternating-sum formulas for the `s`-shifted coboundary operators
`d^s : C^k(𝔤; V) →ₗ[R] C^{k+1}(𝔤; V)` from Section 3 of Zhen Xiong, *"Skew-Hom-Lie algebras in
Semi-Euclidean spaces"* (`arXiv:2410.20414v1`).

For a skew-Hom-Lie algebra `(𝔤, [·, ·], β)` over a commutative ring `R`, a representation
`ρ : 𝔤 →ₗ[R] Module.End R V` with respect to an invertible linear automorphism `φ : V ≃ₗ[R] V`,
and any degree shift `s : ℕ`, the `k`-cochains `C^k(𝔤; V) := L [⋀^Fin k]→ₗ[R] V` carry the
coboundary operator `d^s : C^k(𝔤; V) →ₗ[R] C^{k+1}(𝔤; V)` given by
```
(d^s η)(x₀, …, xₖ)
  = ∑ i, (-1)^i • φ^(k + 1 + s) (ρ xᵢ (φ^(-(k + 2 + s)) (η (β ∘ i.removeNth x))))
  + ∑_{i < j} (-1)^(i + j) • η ([xᵢ, xⱼ], β(…))
```
constructed inductively via twisted Lie derivatives and `AlternatingMap.uncurryLeft`.

## Main declarations

- `Papers.arxiv_2410_20414.twistedLieDeriv`,
  `Papers.arxiv_2410_20414.curryLeft_twistedLieDeriv`: the twisted Lie derivative `L^{s, k}_x η`
  on `k`-cochains and its Cartan interior-product identity.
- `Papers.arxiv_2410_20414.coboundary`: the shifted coboundary linear map
  `d^s : (L [⋀^Fin k]→ₗ[R] V) →ₗ[R] (L [⋀^Fin (k + 1)]→ₗ[R] V)`.
- `Papers.arxiv_2410_20414.curryLeft_coboundary_zero`,
  `Papers.arxiv_2410_20414.curryLeft_coboundary_succ`: twisted Cartan formulas relating
  `(d^s η).curryLeft x` to `twistedLieDeriv` and `d^{s + 1} (η.curryLeft (β x))`.
- `Papers.arxiv_2410_20414.coboundary_zero_apply`,
  `Papers.arxiv_2410_20414.coboundary_one_apply`,
  `Papers.arxiv_2410_20414.coboundary_succ_apply`: explicit alternating-sum formulas in degree
  `0`, degree `1`, and general positive degree `n + 1`.

## Source correspondence

- `main.tex` (`arXiv:2410.20414v1`):
  - Section 3, setup (L485–503) — `twistedLieDeriv`, `coboundary`, `curryLeft_coboundary_zero`,
    `curryLeft_coboundary_succ`, `coboundary_zero_apply`, `coboundary_one_apply`,
    `coboundary_succ_apply`
-/

public section

universe u v w

namespace Papers.arxiv_2410_20414

open Fin AlternatingMap

section Coboundary

variable {R : Type u} [CommRing R] {L : Type v} [AddCommGroup L] [Module R L]
variable {V : Type w} [AddCommGroup V] [Module R V]

/-! ### 1. Twisted Lie Derivative and Inductive Construction of `d^s` -/

/-- Prepend `a : L` to `β ∘ w` inside an alternating map `ω : L [⋀^Fin (m + 1)]→ₗ[R] V`. -/
def curryLeftTwistTail (𝔤 : SkewHomLieAlgebra R L) {m : ℕ} (a : L)
    (ω : L [⋀^Fin (m + 1)]→ₗ[R] V) : L [⋀^Fin m]→ₗ[R] V :=
  (ω.curryLeft a).compLinearMap 𝔤.twist

/-- Unfolded characterization of `curryLeftTwistTail`. -/
theorem curryLeftTwistTail_def (𝔤 : SkewHomLieAlgebra R L) {m : ℕ} (a : L)
    (ω : L [⋀^Fin (m + 1)]→ₗ[R] V) :
    curryLeftTwistTail 𝔤 a ω = (ω.curryLeft a).compLinearMap 𝔤.twist := by rfl

/-- Evaluation of `curryLeftTwistTail 𝔤 a ω` on an `m`-tuple `w`. -/
@[simp, grind =]
theorem curryLeftTwistTail_apply (𝔤 : SkewHomLieAlgebra R L) {m : ℕ} (a : L)
    (ω : L [⋀^Fin (m + 1)]→ₗ[R] V) (w : Fin m → L) :
    curryLeftTwistTail 𝔤 a ω w = ω (Matrix.vecCons a (𝔤.twist ∘ w)) := by rfl

/-- Evaluating `curryLeftTwistTail` at `0 : L` yields the zero alternating map. -/
@[simp, grind =]
theorem curryLeftTwistTail_zero (𝔤 : SkewHomLieAlgebra R L) {m : ℕ}
    (ω : L [⋀^Fin (m + 1)]→ₗ[R] V) :
    curryLeftTwistTail 𝔤 0 ω = 0 := by
  ext w
  have h0 : ω.curryLeft 0 = 0 := (curryLeftLinearMap ω).map_zero
  change (ω.curryLeft 0) (𝔤.twist ∘ w) = 0
  rw [h0, zero_apply]

/-- Twisted Lie derivative `L^{s, k}_x η` appearing in the Cartan decomposition of `d^s`:
`(L^{s, k}_x η)(w) = φ^(k + 1 + s) (ρ x (φ^(-(k + 2 + s)) (η (β ∘ w))))`
`  - ∑ j : Fin k, η (Function.update (β ∘ w) j [x, w j])`. -/
def twistedLieDeriv (𝔤 : SkewHomLieAlgebra R L) (φ : V ≃ₗ[R] V)
    (ρ : SkewHomLieRep 𝔤 V (φ : Module.End R V)) (s k : ℕ) (x : L)
    (η : L [⋀^Fin k]→ₗ[R] V) : L [⋀^Fin k]→ₗ[R] V where
  toFun w :=
    (φ ^ ((k + 1 + s : ℕ) : ℤ))
        (ρ x ((φ ^ (-((k + 2 + s : ℕ) : ℤ))) (η (𝔤.twist ∘ w)))) -
      ∑ j : Fin k, η (Function.update (𝔤.twist ∘ w) j (𝔤.bracket x (w j)))
  map_update_add' w i a b := by
    have hcomp (u : L) : 𝔤.twist ∘ Function.update w i u =
        Function.update (𝔤.twist ∘ w) i (𝔤.twist u) := by
      ext m; by_cases hm : m = i <;> simp [hm]
    have hsum : (∑ j : Fin k, η (Function.update (𝔤.twist ∘ Function.update w i (a + b)) j
          (𝔤.bracket x (Function.update w i (a + b) j)))) =
        (∑ j : Fin k, η (Function.update (𝔤.twist ∘ Function.update w i a) j
          (𝔤.bracket x (Function.update w i a j)))) +
          ∑ j : Fin k, η (Function.update (𝔤.twist ∘ Function.update w i b) j
            (𝔤.bracket x (Function.update w i b j))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hji : j = i
      · subst hji
        have hupd : Function.update (𝔤.twist ∘ Function.update w j (a + b)) j
            (𝔤.bracket x (Function.update w j (a + b) j)) =
            Function.update (𝔤.twist ∘ w) j (𝔤.bracket x a + 𝔤.bracket x b) := by
          ext m; by_cases hm : m = j <;> simp [hm]
        have hupd1 : Function.update (𝔤.twist ∘ w) j (𝔤.bracket x a) =
            Function.update (𝔤.twist ∘ Function.update w j a) j
              (𝔤.bracket x (Function.update w j a j)) := by
          ext m; by_cases hm : m = j <;> simp [hm]
        have hupd2 : Function.update (𝔤.twist ∘ w) j (𝔤.bracket x b) =
            Function.update (𝔤.twist ∘ Function.update w j b) j
              (𝔤.bracket x (Function.update w j b j)) := by
          ext m; by_cases hm : m = j <;> simp [hm]
        rw [hupd, η.map_update_add, hupd1, hupd2]
      · have hupd : Function.update (𝔤.twist ∘ Function.update w i (a + b)) j
            (𝔤.bracket x (Function.update w i (a + b) j)) =
            Function.update (Function.update (𝔤.twist ∘ w) j (𝔤.bracket x (w j))) i
              (𝔤.twist a + 𝔤.twist b) := by
          ext m; by_cases hmj : m = j
          · subst hmj; simp [hji]
          · by_cases hmi : m = i
            · subst hmi; simp [hmj]
            · simp [hmj, hmi]
        have hupda : Function.update (𝔤.twist ∘ Function.update w i a) j
            (𝔤.bracket x (Function.update w i a j)) =
            Function.update (Function.update (𝔤.twist ∘ w) j (𝔤.bracket x (w j))) i
              (𝔤.twist a) := by
          ext m; by_cases hmj : m = j
          · subst hmj; simp [hji]
          · by_cases hmi : m = i
            · subst hmi; simp [hmj]
            · simp [hmj, hmi]
        have hupdb : Function.update (𝔤.twist ∘ Function.update w i b) j
            (𝔤.bracket x (Function.update w i b j)) =
            Function.update (Function.update (𝔤.twist ∘ w) j (𝔤.bracket x (w j))) i
              (𝔤.twist b) := by
          ext m; by_cases hmj : m = j
          · subst hmj; simp [hji]
          · by_cases hmi : m = i
            · subst hmi; simp [hmj]
            · simp [hmj, hmi]
        rw [hupd, hupda, hupdb, η.map_update_add]
    rw [sub_add_sub_comm]
    congr 1
    · rw [hcomp (a + b), hcomp a, hcomp b, map_add, η.map_update_add, map_add, map_add, map_add]
    · convert hsum
  map_update_smul' w i c a := by
    have hcomp (u : L) : 𝔤.twist ∘ Function.update w i u =
        Function.update (𝔤.twist ∘ w) i (𝔤.twist u) := by
      ext m; by_cases hm : m = i <;> simp [hm]
    have hsum : (∑ j : Fin k, η (Function.update (𝔤.twist ∘ Function.update w i (c • a)) j
          (𝔤.bracket x (Function.update w i (c • a) j)))) =
        c • ∑ j : Fin k, η (Function.update (𝔤.twist ∘ Function.update w i a) j
          (𝔤.bracket x (Function.update w i a j))) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hji : j = i
      · subst hji
        have hupd : Function.update (𝔤.twist ∘ Function.update w j (c • a)) j
            (𝔤.bracket x (Function.update w j (c • a) j)) =
            Function.update (𝔤.twist ∘ w) j (c • 𝔤.bracket x a) := by
          ext m; by_cases hm : m = j <;> simp [hm]
        have hupda : Function.update (𝔤.twist ∘ Function.update w j a) j
            (𝔤.bracket x (Function.update w j a j)) =
            Function.update (𝔤.twist ∘ w) j (𝔤.bracket x a) := by
          ext m; by_cases hm : m = j <;> simp [hm]
        rw [hupd, hupda, η.map_update_smul]
      · have hupd : Function.update (𝔤.twist ∘ Function.update w i (c • a)) j
            (𝔤.bracket x (Function.update w i (c • a) j)) =
            Function.update (Function.update (𝔤.twist ∘ w) j (𝔤.bracket x (w j))) i
              (c • 𝔤.twist a) := by
          ext m; by_cases hmj : m = j
          · subst hmj; simp [hji]
          · by_cases hmi : m = i
            · subst hmi; simp [hmj]
            · simp [hmj, hmi]
        have hupda : Function.update (𝔤.twist ∘ Function.update w i a) j
            (𝔤.bracket x (Function.update w i a j)) =
            Function.update (Function.update (𝔤.twist ∘ w) j (𝔤.bracket x (w j))) i
              (𝔤.twist a) := by
          ext m; by_cases hmj : m = j
          · subst hmj; simp [hji]
          · by_cases hmi : m = i
            · subst hmi; simp [hmj]
            · simp [hmj, hmi]
        rw [hupd, hupda, η.map_update_smul]
    rw [smul_sub]
    congr 1
    · rw [hcomp (c • a), hcomp a, map_smul, η.map_update_smul, map_smul, map_smul, map_smul,
        RingHom.id_apply]
    · convert hsum
  map_eq_zero_of_eq' w p q hpq hne := by
    have h1 : η (𝔤.twist ∘ w) = 0 :=
      η.map_eq_zero_of_eq (𝔤.twist ∘ w) (congrArg 𝔤.twist hpq) hne
    have hsum : (∑ j : Fin k, η (Function.update (𝔤.twist ∘ w) j (𝔤.bracket x (w j)))) = 0 := by
      have hother : ∀ j ∈ Finset.univ, j ≠ p → j ≠ q →
          η (Function.update (𝔤.twist ∘ w) j (𝔤.bracket x (w j))) = 0 := by
        intro j _ hjp hjq
        refine η.map_eq_zero_of_eq _ ?_ hne
        simp [hjp.symm, hjq.symm, hpq]
      rw [← Finset.sum_subset (Finset.subset_univ ({p, q} : Finset (Fin k)))
        (fun j hj hnot ↦ hother j hj (fun h ↦ hnot (by simp [h])) (fun h ↦ hnot (by simp [h])))]
      rw [Finset.sum_pair hne]
      have hswap : Function.update (𝔤.twist ∘ w) q (𝔤.bracket x (w q)) =
          Function.update (𝔤.twist ∘ w) p (𝔤.bracket x (w p)) ∘ Equiv.swap p q := by
        ext m
        simp only [Function.comp_apply]
        by_cases hmp : m = p
        · subst hmp; simp [hne, hne.symm, hpq]
        · by_cases hmq : m = q
          · subst hmq; simp [hpq]
          · simp [hmp, hmq, Equiv.swap_apply_of_ne_of_ne hmp hmq]
      rw [hswap, η.map_swap _ hne, add_neg_cancel]
    simp [h1, hsum]

/-- Evaluation of `twistedLieDeriv 𝔤 φ ρ s k x η` on a `k`-tuple `w`. -/
@[simp, grind =]
theorem twistedLieDeriv_apply (𝔤 : SkewHomLieAlgebra R L) (φ : V ≃ₗ[R] V)
    (ρ : SkewHomLieRep 𝔤 V (φ : Module.End R V)) (s k : ℕ) (x : L)
    (η : L [⋀^Fin k]→ₗ[R] V) (w : Fin k → L) :
    twistedLieDeriv 𝔤 φ ρ s k x η w =
      (φ ^ ((k + 1 + s : ℕ) : ℤ))
          (ρ x ((φ ^ (-((k + 2 + s : ℕ) : ℤ))) (η (𝔤.twist ∘ w)))) -
        ∑ j : Fin k, η (Function.update (𝔤.twist ∘ w) j (𝔤.bracket x (w j))) := by rfl

/-- Additivity of `twistedLieDeriv` with respect to subtraction of cochains. -/
theorem twistedLieDeriv_sub (𝔤 : SkewHomLieAlgebra R L) (φ : V ≃ₗ[R] V)
    (ρ : SkewHomLieRep 𝔤 V (φ : Module.End R V)) (s k : ℕ) (x : L)
    (η₁ η₂ : L [⋀^Fin k]→ₗ[R] V) :
    twistedLieDeriv 𝔤 φ ρ s k x (η₁ - η₂) =
      twistedLieDeriv 𝔤 φ ρ s k x η₁ - twistedLieDeriv 𝔤 φ ρ s k x η₂ := by
  ext w
  simp only [twistedLieDeriv_apply, sub_apply, map_sub, Finset.sum_sub_distrib]
  abel

/-- Interior product of `twistedLieDeriv` with `y`. -/
theorem curryLeft_twistedLieDeriv (𝔤 : SkewHomLieAlgebra R L) (φ : V ≃ₗ[R] V)
    (ρ : SkewHomLieRep 𝔤 V (φ : Module.End R V)) (s m : ℕ) (a y : L)
    (ω : L [⋀^Fin (m + 1)]→ₗ[R] V) :
    (twistedLieDeriv 𝔤 φ ρ s (m + 1) a ω).curryLeft y =
      twistedLieDeriv 𝔤 φ ρ (s + 1) m a (ω.curryLeft (𝔤.twist y)) -
        curryLeftTwistTail 𝔤 (𝔤.bracket a y) ω := by
  ext w
  simp only [curryLeft_apply_apply, twistedLieDeriv_apply, sub_apply,
    Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]
  have harg : (𝔤.twist ∘ Matrix.vecCons y w) = Matrix.vecCons (𝔤.twist y) (𝔤.twist ∘ w) := by
    ext j; cases j using Fin.cases <;> rfl
  have hsucc : ∀ j : Fin m,
      ω (Function.update (𝔤.twist ∘ Matrix.vecCons y w) j.succ (𝔤.bracket a (w j))) =
      ω (Matrix.vecCons (𝔤.twist y)
        (Function.update (𝔤.twist ∘ w) j (𝔤.bracket a (w j)))) := by
    intro j
    congr 1
    ext r; cases r using Fin.cases with
    | zero => rw [Function.update_of_ne (Fin.succ_ne_zero j).symm]; rfl
    | succ r' => by_cases hr : r' = j <;> simp [hr]
  have h0 : Function.update (𝔤.twist ∘ Matrix.vecCons y w) 0 (𝔤.bracket a y) =
      Matrix.vecCons (𝔤.bracket a y) (𝔤.twist ∘ w) := by
    ext r; cases r using Fin.cases <;> simp
  have he1 : m + 1 + 1 + s = m + 1 + (s + 1) := by omega
  have he2 : m + 1 + 2 + s = m + 2 + (s + 1) := by omega
  simp only [hsucc]
  rw [h0, harg, he1, he2, curryLeftTwistTail_apply]
  abel

private structure CoboundaryPack (𝔤 : SkewHomLieAlgebra R L) (φ : V ≃ₗ[R] V)
    (ρ : SkewHomLieRep 𝔤 V (φ : Module.End R V)) (k : ℕ) where
  hom : ℕ → ((L [⋀^Fin k]→ₗ[R] V) →ₗ[R] L [⋀^Fin (k + 1)]→ₗ[R] V)
  diag_cartan : ∀ (s : ℕ) (ω : L [⋀^Fin (k + 1)]→ₗ[R] V) (x : L),
    (hom s (ω.curryLeft (𝔤.twist x))).curryLeft x =
      twistedLieDeriv 𝔤 φ ρ s k x (ω.curryLeft (𝔤.twist x))

private def coboundaryZeroAlt (𝔤 : SkewHomLieAlgebra R L) (φ : V ≃ₗ[R] V)
    (ρ : SkewHomLieRep 𝔤 V (φ : Module.End R V)) (s : ℕ)
    (η : L [⋀^Fin 0]→ₗ[R] V) : L [⋀^Fin 1]→ₗ[R] V where
  toFun v := (φ ^ ((1 + s : ℕ) : ℤ)) (ρ (v 0) ((φ ^ (-((2 + s : ℕ) : ℤ))) (η ![])))
  map_update_add' v i a b := by
    fin_cases i
    simp only [Fin.zero_eta, Fin.isValue, Function.update_self, map_add, LinearMap.add_apply]
  map_update_smul' v i c a := by
    fin_cases i
    simp only [Fin.zero_eta, Fin.isValue, Function.update_self, map_smul, LinearMap.smul_apply,
      RingHom.id_apply]
  map_eq_zero_of_eq' _ i j _ hij := absurd (Subsingleton.elim i j) hij

@[simp]
private theorem coboundaryZeroAlt_apply (𝔤 : SkewHomLieAlgebra R L) (φ : V ≃ₗ[R] V)
    (ρ : SkewHomLieRep 𝔤 V (φ : Module.End R V)) (s : ℕ)
    (η : L [⋀^Fin 0]→ₗ[R] V) (v : Fin 1 → L) :
    coboundaryZeroAlt 𝔤 φ ρ s η v =
      (φ ^ ((1 + s : ℕ) : ℤ)) (ρ (v 0) ((φ ^ (-((2 + s : ℕ) : ℤ))) (η ![]))) := rfl

private def coboundaryZeroPack (𝔤 : SkewHomLieAlgebra R L) (φ : V ≃ₗ[R] V)
    (ρ : SkewHomLieRep 𝔤 V (φ : Module.End R V)) : CoboundaryPack 𝔤 φ ρ 0 where
  hom s :=
    { toFun := coboundaryZeroAlt 𝔤 φ ρ s
      map_add' η₁ η₂ := by
        ext v
        simp [coboundaryZeroAlt_apply]
      map_smul' c η := by
        ext v
        simp [coboundaryZeroAlt_apply] }
  diag_cartan s ω x := by
    ext w
    simp only [LinearMap.coe_mk, AddHom.coe_mk, curryLeft_apply_apply, coboundaryZeroAlt_apply,
      Matrix.cons_val_zero, twistedLieDeriv_apply, Nat.zero_add, Finset.univ_eq_empty,
      Finset.sum_empty, sub_zero, Subsingleton.elim (𝔤.twist ∘ w) ![]]

private def coboundarySuccFamily (𝔤 : SkewHomLieAlgebra R L) (φ : V ≃ₗ[R] V)
    (ρ : SkewHomLieRep 𝔤 V (φ : Module.End R V)) (n : ℕ) (P : CoboundaryPack 𝔤 φ ρ n)
    (s : ℕ) (η : L [⋀^Fin (n + 1)]→ₗ[R] V) :
    L →ₗ[R] L [⋀^Fin (n + 1)]→ₗ[R] V where
  toFun x := twistedLieDeriv 𝔤 φ ρ s (n + 1) x η - P.hom (s + 1) (η.curryLeft (𝔤.twist x))
  map_add' x₁ x₂ := by
    have hcur : η.curryLeft (𝔤.twist (x₁ + x₂)) =
        η.curryLeft (𝔤.twist x₁) + η.curryLeft (𝔤.twist x₂) := by
      rw [map_add]; exact (curryLeftLinearMap η).map_add _ _
    ext w
    rw [hcur]
    simp only [sub_apply, add_apply, twistedLieDeriv_apply, LinearMap.add_apply, map_add,
      η.map_update_add, Finset.sum_add_distrib]
    abel
  map_smul' c x := by
    have hcur : η.curryLeft (𝔤.twist (c • x)) = c • η.curryLeft (𝔤.twist x) := by
      rw [map_smul]; exact (curryLeftLinearMap η).map_smul _ _
    ext w
    rw [hcur]
    simp only [sub_apply, smul_apply, RingHom.id_apply, twistedLieDeriv_apply,
      LinearMap.smul_apply, map_smul, η.map_update_smul, Finset.smul_sum, smul_sub]

private theorem coboundarySuccFamily_same (𝔤 : SkewHomLieAlgebra R L) (φ : V ≃ₗ[R] V)
    (ρ : SkewHomLieRep 𝔤 V (φ : Module.End R V)) (n : ℕ) (P : CoboundaryPack 𝔤 φ ρ n)
    (s : ℕ) (η : L [⋀^Fin (n + 1)]→ₗ[R] V) (x : L) :
    (coboundarySuccFamily 𝔤 φ ρ n P s η x).curryLeft x = 0 := by
  have hsub (a b : L [⋀^Fin (n + 1)]→ₗ[R] V) :
      (a - b).curryLeft x = a.curryLeft x - b.curryLeft x :=
    congr($(map_sub curryLeftLinearMap a b) x)
  change (twistedLieDeriv 𝔤 φ ρ s (n + 1) x η -
    P.hom (s + 1) (η.curryLeft (𝔤.twist x))).curryLeft x = 0
  rw [hsub, curryLeft_twistedLieDeriv, P.diag_cartan, 𝔤.bracket_self, curryLeftTwistTail_zero,
    sub_zero, sub_self]

private def coboundarySuccHom (𝔤 : SkewHomLieAlgebra R L) (φ : V ≃ₗ[R] V)
    (ρ : SkewHomLieRep 𝔤 V (φ : Module.End R V)) (n : ℕ) (P : CoboundaryPack 𝔤 φ ρ n) (s : ℕ) :
    (L [⋀^Fin (n + 1)]→ₗ[R] V) →ₗ[R] L [⋀^Fin (n + 2)]→ₗ[R] V where
  toFun η := uncurryLeft (coboundarySuccFamily 𝔤 φ ρ n P s η)
    (coboundarySuccFamily_same 𝔤 φ ρ n P s η)
  map_add' η₁ η₂ := by
    ext v
    have hcur : (η₁ + η₂).curryLeft (𝔤.twist (v 0)) =
        η₁.curryLeft (𝔤.twist (v 0)) + η₂.curryLeft (𝔤.twist (v 0)) := rfl
    simp only [uncurryLeft_apply, add_apply, coboundarySuccFamily, LinearMap.coe_mk,
      AddHom.coe_mk, sub_apply, twistedLieDeriv_apply, map_add, Finset.sum_add_distrib, hcur]
    abel
  map_smul' c η := by
    ext v
    have hcur : (c • η).curryLeft (𝔤.twist (v 0)) = c • η.curryLeft (𝔤.twist (v 0)) := rfl
    simp only [uncurryLeft_apply, smul_apply, RingHom.id_apply, coboundarySuccFamily,
      LinearMap.coe_mk, AddHom.coe_mk, sub_apply, twistedLieDeriv_apply, map_smul,
      Finset.smul_sum, hcur, smul_sub]

private theorem curryLeft_coboundarySuccHom (𝔤 : SkewHomLieAlgebra R L) (φ : V ≃ₗ[R] V)
    (ρ : SkewHomLieRep 𝔤 V (φ : Module.End R V)) (n : ℕ) (P : CoboundaryPack 𝔤 φ ρ n)
    (s : ℕ) (η : L [⋀^Fin (n + 1)]→ₗ[R] V) (x : L) :
    (coboundarySuccHom 𝔤 φ ρ n P s η).curryLeft x =
      twistedLieDeriv 𝔤 φ ρ s (n + 1) x η - P.hom (s + 1) (η.curryLeft (𝔤.twist x)) := by
  change (uncurryLeft (coboundarySuccFamily 𝔤 φ ρ n P s η) _).curryLeft x = _
  rw [curryLeft_uncurryLeft]
  rfl

private def coboundarySuccPack (𝔤 : SkewHomLieAlgebra R L) (φ : V ≃ₗ[R] V)
    (ρ : SkewHomLieRep 𝔤 V (φ : Module.End R V)) (n : ℕ) (P : CoboundaryPack 𝔤 φ ρ n) :
    CoboundaryPack 𝔤 φ ρ (n + 1) where
  hom := coboundarySuccHom 𝔤 φ ρ n P
  diag_cartan s ω x := by
    rw [curryLeft_coboundarySuccHom, ω.curryLeft_same (𝔤.twist x), (P.hom (s + 1)).map_zero,
      sub_zero]

private def coboundaryPack (𝔤 : SkewHomLieAlgebra R L) (φ : V ≃ₗ[R] V)
    (ρ : SkewHomLieRep 𝔤 V (φ : Module.End R V)) : ∀ k : ℕ, CoboundaryPack 𝔤 φ ρ k
  | 0 => coboundaryZeroPack 𝔤 φ ρ
  | n + 1 => coboundarySuccPack 𝔤 φ ρ n (coboundaryPack 𝔤 φ ρ n)

/-- The `s`-shifted coboundary operator `d^s : C^k(𝔤; V) →ₗ[R] C^{k+1}(𝔤; V)` of a skew-Hom-Lie
algebra `𝔤` with coefficients in a representation `ρ` with respect to `φ : V ≃ₗ[R] V`. -/
def coboundary (𝔤 : SkewHomLieAlgebra R L) (φ : V ≃ₗ[R] V)
    (ρ : SkewHomLieRep 𝔤 V (φ : Module.End R V)) (s k : ℕ) :
    (L [⋀^Fin k]→ₗ[R] V) →ₗ[R] L [⋀^Fin (k + 1)]→ₗ[R] V :=
  (coboundaryPack 𝔤 φ ρ k).hom s

/-- Twisted Cartan formula in degree `0`: `(d^s η).curryLeft x = L^{s, 0}_x η`. -/
@[simp, grind =]
theorem curryLeft_coboundary_zero (𝔤 : SkewHomLieAlgebra R L) (φ : V ≃ₗ[R] V)
    (ρ : SkewHomLieRep 𝔤 V (φ : Module.End R V)) (s : ℕ) (η : L [⋀^Fin 0]→ₗ[R] V) (x : L) :
    (coboundary 𝔤 φ ρ s 0 η).curryLeft x = twistedLieDeriv 𝔤 φ ρ s 0 x η := by
  ext w
  simp only [coboundary, coboundaryPack, coboundaryZeroPack, LinearMap.coe_mk, AddHom.coe_mk,
    curryLeft_apply_apply, coboundaryZeroAlt_apply, Matrix.cons_val_zero, twistedLieDeriv_apply,
    Nat.zero_add, Finset.univ_eq_empty, Finset.sum_empty, sub_zero,
    Subsingleton.elim (𝔤.twist ∘ w) ![]]

/-- Twisted Cartan formula in positive degree:
`(d^s η).curryLeft x = L^{s, k + 1}_x η - d^{s + 1} (η.curryLeft (β x))`. -/
@[simp, grind =]
theorem curryLeft_coboundary_succ (𝔤 : SkewHomLieAlgebra R L) (φ : V ≃ₗ[R] V)
    (ρ : SkewHomLieRep 𝔤 V (φ : Module.End R V)) (s k : ℕ) (η : L [⋀^Fin (k + 1)]→ₗ[R] V)
    (x : L) :
    (coboundary 𝔤 φ ρ s (k + 1) η).curryLeft x =
      twistedLieDeriv 𝔤 φ ρ s (k + 1) x η -
        coboundary 𝔤 φ ρ (s + 1) k (η.curryLeft (𝔤.twist x)) :=
  curryLeft_coboundarySuccHom 𝔤 φ ρ k (coboundaryPack 𝔤 φ ρ k) s η x

/-! ### 2. Explicit Alternating-Sum Formulas for `d^s` -/

/-- Explicit formula for `d^s` in degree `0`:
`(d^s η)(x₀) = φ^(1 + s) (ρ x₀ (φ^(-(2 + s)) (η ![])))`. -/
@[simp, grind =]
theorem coboundary_zero_apply (𝔤 : SkewHomLieAlgebra R L) (φ : V ≃ₗ[R] V)
    (ρ : SkewHomLieRep 𝔤 V (φ : Module.End R V)) (s : ℕ) (η : L [⋀^Fin 0]→ₗ[R] V)
    (v : Fin 1 → L) :
    coboundary 𝔤 φ ρ s 0 η v =
      (φ ^ ((1 + s : ℕ) : ℤ)) (ρ (v 0) ((φ ^ (-((2 + s : ℕ) : ℤ))) (η ![]))) := by rfl

private theorem sum_rho_vecCons (𝔤 : SkewHomLieAlgebra R L) (φ : V ≃ₗ[R] V)
    (ρ : SkewHomLieRep 𝔤 V (φ : Module.End R V)) (s n : ℕ)
    (η : L [⋀^Fin (n + 2)]→ₗ[R] V) (x : L) (w : Fin (n + 2) → L) :
    (∑ i : Fin (n + 3), (-1 : ℤ) ^ (i : ℕ) •
        (φ ^ ((n + 3 + s : ℕ) : ℤ))
          (ρ (Matrix.vecCons x w i)
            ((φ ^ (-((n + 4 + s : ℕ) : ℤ)))
              (η (𝔤.twist ∘ i.removeNth (Matrix.vecCons x w)))))) =
      (φ ^ ((n + 3 + s : ℕ) : ℤ))
          (ρ x ((φ ^ (-((n + 4 + s : ℕ) : ℤ))) (η (𝔤.twist ∘ w)))) -
        ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
          (φ ^ ((n + 2 + (s + 1) : ℕ) : ℤ))
            (ρ (w i) ((φ ^ (-((n + 3 + (s + 1) : ℕ) : ℤ)))
              ((η.curryLeft (𝔤.twist x)) (𝔤.twist ∘ i.removeNth w)))) := by
  have he1 : n + 3 + s = n + 2 + (s + 1) := by omega
  have he2 : n + 4 + s = n + 3 + (s + 1) := by omega
  have hcomp_succ (i : Fin (n + 2)) :
      (𝔤.twist ∘ i.succ.removeNth (Matrix.vecCons x w)) =
        Matrix.vecCons (𝔤.twist x) (𝔤.twist ∘ i.removeNth w) := by
    rw [show Matrix.vecCons x w = cons x w from rfl, removeNth_succ_cons]
    ext r; cases r using Fin.cases <;> rfl
  have h0 : (0 : Fin (n + 3)).removeNth (Matrix.vecCons x w) = w := rfl
  rw [Fin.sum_univ_succ, h0, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simp only [Fin.val_zero, pow_zero, one_smul, Matrix.cons_val_zero, he1, he2]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hcomp_succ i, ← curryLeft_apply_apply, Matrix.cons_val_succ, val_succ, pow_succ]
  simp [neg_smul]

private theorem sum_bracket_vecCons_zero (𝔤 : SkewHomLieAlgebra R L) {n : ℕ}
    (η : L [⋀^Fin (n + 2)]→ₗ[R] V) (x : L) (w : Fin (n + 2) → L) :
    (∑ j ≥ (0 : Fin (n + 2)), (-1 : ℤ) ^ ((0 : Fin (n + 2)) + j + 1 : ℕ) •
        η (Matrix.vecCons
          (𝔤.bracket (Matrix.vecCons x w (0 : Fin (n + 2)).castSucc)
            (Matrix.vecCons x w j.succ))
          (𝔤.twist ∘ j.removeNth ((0 : Fin (n + 2)).castSucc.removeNth (Matrix.vecCons x w))))) =
      -∑ j : Fin (n + 2), η (Function.update (𝔤.twist ∘ w) j (𝔤.bracket x (w j))) := by
  have htwist_rem (j : Fin (n + 2)) :
      (𝔤.twist ∘ j.removeNth ((0 : Fin (n + 2)).castSucc.removeNth (Matrix.vecCons x w))) =
        j.removeNth (𝔤.twist ∘ w) := rfl
  simp only [htwist_rem, ← insertNth_removeNth, map_insertNth]
  simp [Matrix.vecCons, pow_succ, Finset.sum_neg_distrib]

private theorem sum_bracket_vecCons (𝔤 : SkewHomLieAlgebra R L) {n : ℕ}
    (η : L [⋀^Fin (n + 2)]→ₗ[R] V) (x : L) (w : Fin (n + 2) → L) :
    (∑ i : Fin (n + 2), ∑ j ≥ i, (-1 : ℤ) ^ (i + j + 1 : ℕ) •
        η (Matrix.vecCons
          (𝔤.bracket (Matrix.vecCons x w i.castSucc) (Matrix.vecCons x w j.succ))
          (𝔤.twist ∘ j.removeNth (i.castSucc.removeNth (Matrix.vecCons x w))))) =
      -∑ k : Fin (n + 2), η (Function.update (𝔤.twist ∘ w) k (𝔤.bracket x (w k))) -
        ∑ i : Fin (n + 1), ∑ j ≥ i, (-1 : ℤ) ^ (i + j + 1 : ℕ) •
          (η.curryLeft (𝔤.twist x))
            (Matrix.vecCons (𝔤.bracket (w i.castSucc) (w j.succ))
              (𝔤.twist ∘ j.removeNth (i.castSucc.removeNth w))) := by
  have hsign (a b : ℕ) : (-1 : ℤ) ^ (a + 1 + (b + 1) + 1) = (-1) ^ (a + b + 1) := by ring
  conv_lhs => rw [Fin.sum_univ_succ, sum_bracket_vecCons_zero]
  rw [sub_eq_add_neg]
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_Ici_succ, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcomp :
      (𝔤.twist ∘ j.succ.removeNth (i.succ.castSucc.removeNth (Matrix.vecCons x w))) =
        cons (𝔤.twist x) (𝔤.twist ∘ j.removeNth (i.castSucc.removeNth w)) := by
    rw [← succ_castSucc, show Matrix.vecCons x w = cons x w from rfl,
      removeNth_succ_cons, removeNth_succ_cons]
    ext r; cases r using Fin.cases <;> rfl
  have hη (a : L) (r : Fin n → L) :
      η (Matrix.vecCons a (cons (𝔤.twist x) r)) =
        -(η.curryLeft (𝔤.twist x)) (Matrix.vecCons a r) := by
    have h := congr($(curryLeft_curryLeft_eq_neg η a (𝔤.twist x)) r)
    simpa [curryLeft_apply_apply, Matrix.vecCons] using h
  rw [hcomp, ← succ_castSucc]
  simp only [Matrix.cons_val_succ, val_succ, hsign, hη, smul_neg]

/-- Explicit alternating-sum formula for `d^s` in positive degree `n + 1`, where ordered pairs
`0 ≤ p < q ≤ n + 1` in `Fin (n + 2)` are parameterized as `(i.castSucc, j.succ)` with `j ≥ i`. -/
theorem coboundary_succ_apply (𝔤 : SkewHomLieAlgebra R L) (φ : V ≃ₗ[R] V)
    (ρ : SkewHomLieRep 𝔤 V (φ : Module.End R V)) (s n : ℕ)
    (η : L [⋀^Fin (n + 1)]→ₗ[R] V) (v : Fin (n + 2) → L) :
    coboundary 𝔤 φ ρ s (n + 1) η v =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
          (φ ^ ((n + 2 + s : ℕ) : ℤ))
            (ρ (v i) ((φ ^ (-((n + 3 + s : ℕ) : ℤ))) (η (𝔤.twist ∘ i.removeNth v)))) +
        ∑ i : Fin (n + 1), ∑ j ≥ i, (-1 : ℤ) ^ (i + j + 1 : ℕ) •
          η (Matrix.vecCons (𝔤.bracket (v i.castSucc) (v j.succ))
            (𝔤.twist ∘ j.removeNth (i.castSucc.removeNth v))) := by
  induction n generalizing s with
  | zero =>
    obtain ⟨x, y, rfl⟩ : ∃ x y, v = ![x, y] := ⟨v 0, v 1, by ext i; fin_cases i <;> rfl⟩
    rw [← curryLeft_apply_apply, curryLeft_coboundary_succ, sub_apply, coboundary_zero_apply,
      twistedLieDeriv_apply, Fin.sum_univ_one]
    have h1 : Function.update (𝔤.twist ∘ ![y]) 0 (𝔤.bracket x y) = ![𝔤.bracket x y] := by
      ext i; fin_cases i; rfl
    have h2 : (𝔤.twist ∘ removeNth 1 ![x, y]) = ![𝔤.twist x] := by
      ext i; fin_cases i; rfl
    have h3 : (𝔤.twist ∘ removeNth 0 ![x, y]) = (𝔤.twist ∘ ![y]) := rfl
    have h4 : Matrix.vecCons (𝔤.bracket x y)
        (𝔤.twist ∘ removeNth 0 (removeNth 0 ![x, y])) = ![𝔤.bracket x y] := by
      ext i; fin_cases i; rfl
    have hIci : Finset.Ici (0 : Fin 1) = {0} := by ext j; fin_cases j; simp
    have hs1 : 1 + (s + 1) = 2 + s := by omega
    have hs2 : 2 + (s + 1) = 3 + s := by omega
    rw [Fin.sum_univ_two, Fin.sum_univ_one, hIci, Finset.sum_singleton]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Nat.zero_add, pow_zero, pow_one,
      one_smul, neg_one_smul, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.castSucc_zero,
      Fin.succ_zero_eq_one, curryLeft_apply_apply, h1, h2, h3, h4, hs1, hs2]
    have h5 : Matrix.vecCons (𝔤.twist x) ![] = ![𝔤.twist x] := rfl
    rw [h5]
    abel
  | succ m ih =>
    obtain ⟨x, w, rfl⟩ : ∃ x w, v = Matrix.vecCons x w := ⟨v 0, tail v, (cons_self_tail v).symm⟩
    rw [← curryLeft_apply_apply, curryLeft_coboundary_succ, sub_apply, twistedLieDeriv_apply,
      ih (s + 1) (η.curryLeft (𝔤.twist x)) w, sum_rho_vecCons 𝔤 φ ρ s m η x w,
      sum_bracket_vecCons 𝔤 η x w]
    have hn1 : m + 1 + 1 + 1 + s = m + 3 + s := by omega
    have hn2 : m + 1 + 1 + 2 + s = m + 4 + s := by omega
    rw [hn1, hn2]
    abel

/-- Explicit degree-`1` formula for `coboundary 𝔤 φ ρ s 1 η` on `![x, y]`. -/
theorem coboundary_one_apply (𝔤 : SkewHomLieAlgebra R L) (φ : V ≃ₗ[R] V)
    (ρ : SkewHomLieRep 𝔤 V (φ : Module.End R V)) (s : ℕ)
    (η : L [⋀^Fin 1]→ₗ[R] V) (x y : L) :
    coboundary 𝔤 φ ρ s 1 η ![x, y] =
      (φ ^ ((2 + s : ℕ) : ℤ)) (ρ x ((φ ^ (-((3 + s : ℕ) : ℤ))) (η ![𝔤.twist y]))) -
        (φ ^ ((2 + s : ℕ) : ℤ)) (ρ y ((φ ^ (-((3 + s : ℕ) : ℤ))) (η ![𝔤.twist x]))) -
        η ![𝔤.bracket x y] := by
  rw [← curryLeft_apply_apply, curryLeft_coboundary_succ, sub_apply, coboundary_zero_apply,
    twistedLieDeriv_apply, Fin.sum_univ_one]
  have h1 : (𝔤.twist ∘ ![y]) = ![𝔤.twist y] := by ext i; fin_cases i; rfl
  have h2 : Function.update ![𝔤.twist y] 0 (𝔤.bracket x y) = ![𝔤.bracket x y] := by
    ext i; fin_cases i; rfl
  have hs1 : 1 + (s + 1) = 2 + s := by omega
  have hs2 : 2 + (s + 1) = 3 + s := by omega
  simp only [Nat.zero_add, h1, h2, Matrix.cons_val_zero, curryLeft_apply_apply, hs1, hs2]
  have h3 : Matrix.vecCons (𝔤.twist x) ![] = ![𝔤.twist x] := rfl
  rw [h3]
  abel

end Coboundary

end Papers.arxiv_2410_20414
