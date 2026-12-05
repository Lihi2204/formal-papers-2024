module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Xu, Haibin Kan, Guangyue Han,
   "$r$-Minimal Codes with Respect to Rank Metric", arXiv:2408.15592 (v1),
   https://arxiv.org/abs/2408.15592, DOI:
   https://doi.org/10.1109/tit.2025.3585604. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Papers.arxiv_2408_15592.EvasiveSubspaces

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.AdjoinRoot

/-!
# Dimension Bounds for Evasive Subspaces and Minimal-Length Parameters

This module formalizes Section 5.1 (lines 1000–1092) of Xu–Kan–Han, *"$r$-Minimal Codes with
Respect to Rank Metric"* (`arXiv:2408.15592` v1), establishing asymptotic and explicit upper
bounds on the $\mathbb{F}$-dimension of $(h, r)$-evasive subspaces over a finite-dimensional
field extension $\mathbb{E}/\mathbb{F}$ under standard Lean axioms.

## Main declarations

* `HasEvasiveDimBound`, `hasEvasiveDimBound_def`, `hasEvasiveDimBound_iff`,
  `hasEvasiveDimBound_iff_int`, `HasEvasiveDimBound.finrank_le`: the uniform asymptotic bound
  $k \leftrightarrow (\lambda, a, u)$ of Notation 5.1(1).
* `EvasiveTripleLe`, `evasiveTripleLe_def`, `evasiveTripleLe_iff`, `evasiveTripleLe_refl`,
  `EvasiveTripleLe.trans`: the preorder $(\lambda, a, u) \curlyeqprec (\varepsilon, b, v)$ of
  Notation 5.1(2).
* `IsEvasive.map_linearEquiv`, `isEvasive_map_linearEquiv_iff`, `finrank_map_linearEquiv`:
  invariance of evasiveness and $\mathbb{F}$-dimension under $\mathbb{E}$-linear equivalences.
* `isEvasive_finrank_le_max_of_pair`, `isEvasive_finrank_le_max_of_sub`: inductive quotient
  dimension bounds (Proposition 5.2(1)–(2)).
* `hasEvasiveDimBound_zero_of_sq_sub_le`, `evasiveTripleLe_add_sub_one_add_one`: quadratic
  criteria over $\mathbb{Z}$ for `HasEvasiveDimBound` and `EvasiveTripleLe` (Lemma 5.2(1)–(2)).
* `hasEvasiveDimBound_of_seq`, `hasEvasiveDimBound_add_add_one`: sequence criterion and small
  extension degrees $m \in \{2, 3, 4\}$ (Theorem 5.1(1)–(2)).
* `isEvasive_finrank_le_of_finrank_eq_two`, `isEvasive_finrank_le_of_finrank_eq_three`,
  `isEvasive_finrank_le_of_finrank_eq_three_div`, `isEvasive_finrank_le_of_finrank_eq_four`:
  explicit upper bounds for $(k - \lambda, 2k - \lambda - s)$-evasive subspaces (Corollary 5.2).
* `hasEvasiveDimBound_gf4_witness`: concrete non-vacuity and sharpness witness over
  $\mathbb{F}_4 / \mathbb{F}_2$.

## Source correspondence

* `main.tex`:
  * Section 5.1 (lines 1000–1092): Notation 5.1, Proposition 5.2, Lemma 5.2, Theorem 5.1, and
    Corollary 5.2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_15592

/-! ### Notation for asymptotic evasive dimension bounds -/

section Notation51

/-- Uniform evasive dimension bound `k ↔ (lam, a, u)` over `E / F`: `lam ≤ k` and every
`(n - lam, n - lam + a)`-evasive `F`-subspace `U` of `Fin n → E` with `k ≤ n` satisfies
`Module.finrank F U ≤ n + a + u`. -/
def HasEvasiveDimBound (F E : Type*) [Field F] [Field E] [Algebra F E]
    (k lam a u : ℕ) : Prop :=
  lam ≤ k ∧
    ∀ n : ℕ, k ≤ n → ∀ U : Submodule F (Fin n → E),
      IsEvasive E U (n - lam) ((n - lam + a : ℕ) : ℤ) → Module.finrank F U ≤ n + a + u

/-- Definitional expansion of `HasEvasiveDimBound`. -/
theorem hasEvasiveDimBound_def (F E : Type*) [Field F] [Field E] [Algebra F E]
    (k lam a u : ℕ) :
    HasEvasiveDimBound F E k lam a u =
      (lam ≤ k ∧
        ∀ n : ℕ, k ≤ n → ∀ U : Submodule F (Fin n → E),
          IsEvasive E U (n - lam) ((n - lam + a : ℕ) : ℤ) → Module.finrank F U ≤ n + a + u) := by
  rfl

/-- Unfolding characterization of `HasEvasiveDimBound`. -/
@[simp, grind =]
theorem hasEvasiveDimBound_iff {F E : Type*} [Field F] [Field E] [Algebra F E]
    {k lam a u : ℕ} :
    HasEvasiveDimBound F E k lam a u ↔
      lam ≤ k ∧
        ∀ n : ℕ, k ≤ n → ∀ U : Submodule F (Fin n → E),
          IsEvasive E U (n - lam) ((n - lam + a : ℕ) : ℤ) → Module.finrank F U ≤ n + a + u :=
  Iff.rfl

/-- Integer-subtraction form of `HasEvasiveDimBound`. -/
theorem hasEvasiveDimBound_iff_int {F E : Type*} [Field F] [Field E] [Algebra F E]
    {k lam a u : ℕ} :
    HasEvasiveDimBound F E k lam a u ↔
      lam ≤ k ∧
        ∀ n : ℕ, k ≤ n → ∀ U : Submodule F (Fin n → E),
          IsEvasive E U (n - lam) ((n : ℤ) - lam + a) → Module.finrank F U ≤ n + a + u := by
  rw [hasEvasiveDimBound_iff]
  constructor <;> rintro ⟨hlk, h⟩ <;> refine ⟨hlk, fun n hn U hU ↦ h n hn U ?_⟩
  · have hln : lam ≤ n := hlk.trans hn
    have heq : ((n - lam + a : ℕ) : ℤ) = (n : ℤ) - lam + a := by omega
    rwa [heq]
  · have hln : lam ≤ n := hlk.trans hn
    have heq : ((n - lam + a : ℕ) : ℤ) = (n : ℤ) - lam + a := by omega
    rwa [← heq]

/-- Monotonicity of `HasEvasiveDimBound` in the threshold dimension `k`. -/
theorem HasEvasiveDimBound.mono {F E : Type*} [Field F] [Field E] [Algebra F E]
    {k₁ k₂ lam a u : ℕ} (hk : k₁ ≤ k₂) (h : HasEvasiveDimBound F E k₁ lam a u) :
    HasEvasiveDimBound F E k₂ lam a u :=
  ⟨h.1.trans hk, fun n hn ↦ h.2 n (hk.trans hn)⟩

/-- Preorder `(lam, a, u) ≼ (eps, b, v)` on asymptotic evasive dimension triples. -/
def EvasiveTripleLe (F E : Type*) [Field F] [Field E] [Algebra F E]
    (lam a u eps b v : ℕ) : Prop :=
  ∀ k : ℕ, HasEvasiveDimBound F E k lam a u → HasEvasiveDimBound F E k eps b v

/-- Definitional expansion of `EvasiveTripleLe`. -/
theorem evasiveTripleLe_def (F E : Type*) [Field F] [Field E] [Algebra F E]
    (lam a u eps b v : ℕ) :
    EvasiveTripleLe F E lam a u eps b v =
      (∀ k : ℕ, HasEvasiveDimBound F E k lam a u → HasEvasiveDimBound F E k eps b v) := by
  rfl

/-- Unfolding characterization of `EvasiveTripleLe`. -/
@[simp, grind =]
theorem evasiveTripleLe_iff {F E : Type*} [Field F] [Field E] [Algebra F E]
    {lam a u eps b v : ℕ} :
    EvasiveTripleLe F E lam a u eps b v ↔
      ∀ k : ℕ, HasEvasiveDimBound F E k lam a u → HasEvasiveDimBound F E k eps b v :=
  Iff.rfl

/-- Reflexivity of `EvasiveTripleLe`. -/
theorem evasiveTripleLe_refl (F E : Type*) [Field F] [Field E] [Algebra F E]
    (lam a u : ℕ) : EvasiveTripleLe F E lam a u lam a u :=
  fun _ h ↦ h

/-- Transitivity of `EvasiveTripleLe`. -/
theorem EvasiveTripleLe.trans {F E : Type*} [Field F] [Field E] [Algebra F E]
    {lam₁ a₁ u₁ lam₂ a₂ u₂ lam₃ a₃ u₃ : ℕ}
    (h₁₂ : EvasiveTripleLe F E lam₁ a₁ u₁ lam₂ a₂ u₂)
    (h₂₃ : EvasiveTripleLe F E lam₂ a₂ u₂ lam₃ a₃ u₃) :
    EvasiveTripleLe F E lam₁ a₁ u₁ lam₃ a₃ u₃ :=
  fun k hk ↦ h₂₃ k (h₁₂ k hk)

/-- Applying `EvasiveTripleLe` to a `HasEvasiveDimBound` witness. -/
theorem EvasiveTripleLe.apply {F E : Type*} [Field F] [Field E] [Algebra F E]
    {k lam a u eps b v : ℕ} (hle : EvasiveTripleLe F E lam a u eps b v)
    (h : HasEvasiveDimBound F E k lam a u) :
    HasEvasiveDimBound F E k eps b v :=
  hle k h

end Notation51

/-! ### Invariance of evasiveness under `E`-linear equivalences -/

section LinearEquivInvariance

/-- `Module.finrank F` of an `F`-submodule is preserved under mapping along an `E`-linear
equivalence `e : X ≃ₗ[E] Y`. -/
theorem finrank_map_linearEquiv {E F X Y : Type*} [Field F] [Field E] [Algebra F E]
    [AddCommGroup X] [Module F X] [Module E X] [IsScalarTower F E X]
    [AddCommGroup Y] [Module F Y] [Module E Y] [IsScalarTower F E Y]
    (e : X ≃ₗ[E] Y) (U : Submodule F X) :
    Module.finrank F ↥(U.map ((e : X →ₗ[E] Y).restrictScalars F)) = Module.finrank F U :=
  (Submodule.equivMapOfInjective ((e : X →ₗ[E] Y).restrictScalars F) e.injective U).finrank_eq.symm

/-- Evasiveness is preserved forward along an `E`-linear equivalence `e : X ≃ₗ[E] Y`. -/
theorem IsEvasive.map_linearEquiv {E F X Y : Type*} [Field F] [Field E] [Algebra F E]
    [AddCommGroup X] [Module F X] [Module E X] [IsScalarTower F E X]
    [AddCommGroup Y] [Module F Y] [Module E Y] [IsScalarTower F E Y]
    {U : Submodule F X} {h : ℕ} {r : ℤ} (hU : IsEvasive E U h r) (e : X ≃ₗ[E] Y) :
    IsEvasive E (U.map ((e : X →ₗ[E] Y).restrictScalars F)) h r := by
  let f : X →ₗ[F] Y := (e : X →ₗ[E] Y).restrictScalars F
  refine ⟨?_, fun M hM ↦ ?_⟩
  · have hcoe : ((U.map f : Submodule F Y) : Set Y) = (e : X →ₗ[E] Y) '' (U : Set X) := by
      ext y; simp [f]
    rw [hcoe, Submodule.span_image, hU.1, Submodule.map_top,
      LinearMap.range_eq_top.mpr e.surjective]
  · let N : Submodule E X := M.comap (e : X →ₗ[E] Y)
    let eNM : N ≃ₗ[E] M :=
      { toFun := fun x ↦ ⟨e x.1, x.2⟩
        invFun := fun y ↦ ⟨e.symm y.1, by change e (e.symm y.1) ∈ M; simp⟩
        map_add' := fun _ _ ↦ Subtype.ext (e.map_add _ _)
        map_smul' := fun c x ↦ Subtype.ext (e.map_smul c x.1)
        left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
    have hN : Module.finrank E N = h := by rw [eNM.finrank_eq, hM]
    have hinter : (U.map f) ⊓ M.restrictScalars F = (U ⊓ N.restrictScalars F).map f := by
      ext y
      simp only [Submodule.mem_inf, Submodule.mem_map, Submodule.restrictScalars_mem]
      constructor
      · rintro ⟨⟨x, hxU, rfl⟩, hyM⟩; exact ⟨x, ⟨hxU, hyM⟩, rfl⟩
      · rintro ⟨x, ⟨hxU, hxN⟩, rfl⟩; exact ⟨⟨x, hxU, rfl⟩, hxN⟩
    rw [hinter, finrank_map_linearEquiv e (U ⊓ N.restrictScalars F)]
    exact hU.2 N hN

/-- Evasiveness is invariant under `E`-linear equivalences `e : X ≃ₗ[E] Y`. -/
theorem isEvasive_map_linearEquiv_iff {E F X Y : Type*} [Field F] [Field E] [Algebra F E]
    [AddCommGroup X] [Module F X] [Module E X] [IsScalarTower F E X]
    [AddCommGroup Y] [Module F Y] [Module E Y] [IsScalarTower F E Y]
    (e : X ≃ₗ[E] Y) (U : Submodule F X) (h : ℕ) (r : ℤ) :
    IsEvasive E (U.map ((e : X →ₗ[E] Y).restrictScalars F)) h r ↔ IsEvasive E U h r := by
  refine ⟨fun hmap ↦ ?_, fun hU ↦ hU.map_linearEquiv e⟩
  have hback := hmap.map_linearEquiv e.symm
  have hUeq : (U.map ((e : X →ₗ[E] Y).restrictScalars F)).map
      ((e.symm : Y →ₗ[E] X).restrictScalars F) = U := by
    rw [← Submodule.map_comp]
    convert Submodule.map_id U
    ext x; simp
  rwa [hUeq] at hback

/-- Applying `HasEvasiveDimBound` to an arbitrary `n`-dimensional `E`-vector space `X`. -/
theorem HasEvasiveDimBound.finrank_le {F E X : Type*} [Field F] [Field E] [Algebra F E]
    [AddCommGroup X] [Module F X] [Module E X] [IsScalarTower F E X] [FiniteDimensional E X]
    {k lam a u n : ℕ} (hbound : HasEvasiveDimBound F E k lam a u) (hkn : k ≤ n)
    (hX : Module.finrank E X = n) {U : Submodule F X}
    (hU : IsEvasive E U (n - lam) ((n - lam + a : ℕ) : ℤ)) :
    Module.finrank F U ≤ n + a + u := by
  let e : X ≃ₗ[E] (Fin n → E) := (Module.finBasisOfFinrankEq E X hX).equivFun
  rw [← finrank_map_linearEquiv e U]
  exact hbound.2 n hkn _ (hU.map_linearEquiv e)

end LinearEquivInvariance

/-! ### Inductive dimension bounds via quotients -/

section Proposition52

/-- If `U` is `(a, v)`- and `(b, w)`-evasive in a `k`-dimensional `E`-space `X` with `a ≤ b`,
then `dim_F U ≤ max g₁ (g₂ + v)` whenever `g₁` bounds `(a, v - 1)`-evasive subspaces of `E^k`
and `g₂` bounds `(b - a, w - v)`-evasive subspaces of `E^(k - a)`. -/
theorem isEvasive_finrank_le_max_of_pair {F E X : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [AddCommGroup X] [Module F X] [Module E X] [IsScalarTower F E X]
    [FiniteDimensional E X] {k a v b w : ℕ} (hk : Module.finrank E X = k) (hab : a ≤ b)
    {U : Submodule F X} (hUa : IsEvasive E U a (v : ℤ))
    (hUb : IsEvasive E U b (w : ℤ)) {g₁ g₂ : ℝ}
    (hg₁ : ∀ I : Submodule F (Fin k → E),
      IsEvasive E I a ((v : ℤ) - 1) → (Module.finrank F I : ℝ) ≤ g₁)
    (hg₂ : ∀ J : Submodule F (Fin (k - a) → E),
      IsEvasive E J (b - a) ((w : ℤ) - v) → (Module.finrank F J : ℝ) ≤ g₂) :
    (Module.finrank F U : ℝ) ≤ max g₁ (g₂ + v) := by
  by_cases h1 : IsEvasive E U a ((v : ℤ) - 1)
  · let e : X ≃ₗ[E] (Fin k → E) := (Module.finBasisOfFinrankEq E X hk).equivFun
    have hle := hg₁ (U.map ((e : X →ₗ[E] (Fin k → E)).restrictScalars F)) (h1.map_linearEquiv e)
    rw [finrank_map_linearEquiv] at hle
    exact hle.trans (le_max_left _ _)
  · have hnot : ¬ ∀ M : Submodule E X, Module.finrank E M = a →
        (Module.finrank F ↥(U ⊓ M.restrictScalars F) : ℤ) ≤ (v : ℤ) - 1 := fun hM ↦
      h1 ⟨hUa.1, hM⟩
    push Not at hnot
    obtain ⟨A, hA_dim, hA_int⟩ := hnot
    have hA_le : (Module.finrank F ↥(U ⊓ A.restrictScalars F) : ℤ) ≤ v := hUa.2 A hA_dim
    have hUA_dim : Module.finrank F ↥(U ⊓ A.restrictScalars F) = v := by omega
    have hQ_ev : IsEvasive E (U.map (A.mkQ.restrictScalars F)) (b - a) ((w : ℤ) - v) := by
      have hq := hUb.map_mkQ A (hA_dim ▸ hab)
      rwa [hA_dim, hUA_dim] at hq
    have hQ_dim : Module.finrank E (X ⧸ A) = k - a := by
      have hadd := Submodule.finrank_quotient_add_finrank A
      omega
    let eQ : (X ⧸ A) ≃ₗ[E] (Fin (k - a) → E) :=
      (Module.finBasisOfFinrankEq E (X ⧸ A) hQ_dim).equivFun
    have hJ_le := hg₂ _ (hQ_ev.map_linearEquiv eQ)
    rw [finrank_map_linearEquiv] at hJ_le
    have hFX : FiniteDimensional F X := FiniteDimensional.trans F E X
    let φ : U →ₗ[F] (X ⧸ A) := (A.mkQ.restrictScalars F).domRestrict U
    have hrange_φ : LinearMap.range φ = U.map (A.mkQ.restrictScalars F) := by
      ext q; simp [φ, Submodule.mem_map]
    let eker : LinearMap.ker φ ≃ₗ[F] ↥(U ⊓ A.restrictScalars F) :=
      { toFun := fun x ↦ ⟨x.1.1, x.1.2, by
          have hx := x.2; rw [LinearMap.mem_ker] at hx
          change A.mkQ x.1.1 = 0 at hx
          rwa [A.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx⟩
        invFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, by
          change A.mkQ x.1 = 0
          rw [A.mkQ_apply, (Submodule.Quotient.mk_eq_zero A).mpr x.2.2]⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hrn := φ.finrank_range_add_finrank_ker
    rw [hrange_φ, eker.finrank_eq, hUA_dim] at hrn
    have hU_real : (Module.finrank F U : ℝ) =
        (Module.finrank F ↥(U.map (A.mkQ.restrictScalars F)) : ℝ) + v := by
      exact_mod_cast hrn.symm
    exact (by linarith : (Module.finrank F U : ℝ) ≤ g₂ + v).trans (le_max_right _ _)

/-- If `U` is `(b, w)`-evasive in a `k`-dimensional `E`-space `X` with `t ≤ b ≤ k`, then
`dim_F U ≤ max g₁ (max (k - b + w) ((k - b + t) * m / (t + 1) + w - t))` whenever `g₁` bounds
`(b - t, w - t - 1)`-evasive subspaces of `E^k`. -/
theorem isEvasive_finrank_le_max_of_sub {F E X : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [AddCommGroup X] [Module F X] [Module E X] [IsScalarTower F E X]
    [FiniteDimensional E X] {k b w t : ℕ} (hk : Module.finrank E X = k) (hb : b ≤ k)
    (ht : t ≤ b) {U : Submodule F X} (hU : IsEvasive E U b (w : ℤ)) {g₁ : ℝ}
    (hg₁ : ∀ I : Submodule F (Fin k → E),
      IsEvasive E I (b - t) ((w : ℤ) - t - 1) → (Module.finrank F I : ℝ) ≤ g₁) :
    (Module.finrank F U : ℝ) ≤
      max g₁ (max ((k : ℝ) - b + w)
        (((k - b + t : ℕ) * Module.finrank F E : ℝ) / (t + 1 : ℝ) + w - t)) := by
  have hbw : b ≤ w := by have h := hU.le_of_le_finrank (hk ▸ hb); omega
  have htw : t ≤ w := ht.trans hbw
  have hUsub : IsEvasive E U (b - t) ((w - t : ℕ) : ℤ) := by
    have hs := hU.sub (hk ▸ hb) ht
    have heq : (w : ℤ) - t = ((w - t : ℕ) : ℤ) := by omega
    rwa [← heq]
  let g₂ : ℝ :=
    max ((k - b + t : ℕ) : ℝ) (((k - b + t : ℕ) * Module.finrank F E : ℝ) / (t + 1 : ℝ))
  have hg₁' : ∀ I : Submodule F (Fin k → E),
      IsEvasive E I (b - t) (((w - t : ℕ) : ℤ) - 1) → (Module.finrank F I : ℝ) ≤ g₁ := by
    intro I hI
    have heq : (((w - t : ℕ) : ℤ) - 1) = (w : ℤ) - t - 1 := by omega
    rw [heq] at hI
    exact hg₁ I hI
  have hg₂ : ∀ J : Submodule F (Fin (k - (b - t)) → E),
      IsEvasive E J (b - (b - t)) ((w : ℤ) - (w - t : ℕ)) → (Module.finrank F J : ℝ) ≤ g₂ := by
    intro J hJ
    have hdim_eq : k - (b - t) = k - b + t := by omega
    have hbt : b - (b - t) = t := by omega
    have hwt : (w : ℤ) - (w - t : ℕ) = (t : ℤ) := by omega
    rw [hbt, hwt] at hJ
    by_cases hJle : Module.finrank F J ≤ k - b + t
    · exact (by exact_mod_cast hJle : (Module.finrank F J : ℝ) ≤ (k - b + t : ℕ)).trans
        (le_max_left _ _)
    · have hJbig : Module.finrank E (Fin (k - (b - t)) → E) + 1 ≤ Module.finrank F J := by
        rw [Module.finrank_fin_fun]; omega
      have ht_le : t ≤ Module.finrank E (Fin (k - (b - t)) → E) := by
        rw [Module.finrank_fin_fun]; omega
      have hdiv := hJ.finrank_le_div ht_le hJbig
      rw [Module.finrank_fin_fun] at hdiv
      have hdiv' : (Module.finrank F J : ℝ) ≤
          ((k - b + t : ℕ) * Module.finrank F E : ℝ) / (t + 1 : ℝ) := by
        rwa [← hdim_eq]
      exact hdiv'.trans (le_max_right _ _)
  have hmain := isEvasive_finrank_le_max_of_pair hk (Nat.sub_le b t) hUsub hU hg₁' hg₂
  have hwt_real : ((w - t : ℕ) : ℝ) = (w : ℝ) - t := Nat.cast_sub htw
  have hkbt_real : ((k - b + t : ℕ) : ℝ) = (k : ℝ) - b + t := by
    rw [Nat.cast_add, Nat.cast_sub hb]
  have hrhs : max g₁ (g₂ + ((w - t : ℕ) : ℝ)) =
      max g₁ (max ((k : ℝ) - b + w)
        (((k - b + t : ℕ) * Module.finrank F E : ℝ) / (t + 1 : ℝ) + w - t)) := by
    dsimp [g₂]
    rw [← max_add_add_right, hwt_real, hkbt_real]
    congr 1; congr 1 <;> ring
  rwa [hrhs] at hmain

end Proposition52

/-! ### Quadratic criteria over `ℤ` -/

section Lemma52

/-- Quadratic criterion over `ℤ` for `HasEvasiveDimBound F E k lam 0 u`. -/
theorem hasEvasiveDimBound_zero_of_sq_sub_le {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] {k lam u : ℕ} (hlk : lam ≤ k)
    (hineq : ((lam : ℤ) - 1) * u + lam ≤
      (k : ℤ) ^ 2 - ((Module.finrank F E : ℤ) + lam - u - 2) * k) :
    HasEvasiveDimBound F E k lam 0 u := by
  refine ⟨hlk, fun n hn U hU ↦ ?_⟩
  by_cases hlam0 : lam = 0
  · subst hlam0
    have hev := hU.2 ⊤ (by rw [finrank_top, Module.finrank_fin_fun, Nat.sub_zero])
    rw [Submodule.restrictScalars_top, inf_top_eq] at hev
    omega
  · have hlam1 : 1 ≤ lam := Nat.pos_of_ne_zero hlam0
    by_contra hbad
    have hUbig : Module.finrank E (Fin n → E) + 1 ≤ Module.finrank F U := by
      rw [Module.finrank_fin_fun]; omega
    have hnl : n - lam ≤ Module.finrank E (Fin n → E) := by
      rw [Module.finrank_fin_fun]; exact Nat.sub_le n lam
    have hmul := (by simpa using hU : IsEvasive E U (n - lam) ((n - lam : ℕ) : ℤ)).mul_finrank_le
      hnl hUbig
    rw [Module.finrank_fin_fun] at hmul
    set m : ℕ := Module.finrank F E
    have hln : lam ≤ n := hlk.trans hn
    have hprod : (n - lam + 1) * (n + u + 1) ≤ n * m :=
      (Nat.mul_le_mul_left (n - lam + 1) (by omega : n + u + 1 ≤ Module.finrank F U)).trans hmul
    have hprodZ : ((n : ℤ) - lam + 1) * ((n : ℤ) + u + 1) ≤ (n : ℤ) * m := by
      have hz : ((n - lam + 1 : ℕ) : ℤ) * ((n + u + 1 : ℕ) : ℤ) ≤ (n : ℤ) * m := by
        exact_mod_cast hprod
      have h1 : ((n - lam + 1 : ℕ) : ℤ) = (n : ℤ) - lam + 1 := by omega
      have h2 : ((n + u + 1 : ℕ) : ℤ) = (n : ℤ) + u + 1 := by omega
      rwa [h1, h2] at hz
    let f : ℤ → ℤ := fun x ↦
      x ^ 2 - ((m : ℤ) + lam - u - 2) * x - (((lam : ℤ) - 1) * u + lam)
    have hfk : 0 ≤ f k := by dsimp [f]; linarith
    have hfn : f n ≤ -1 := by dsimp [f]; nlinarith
    have hf0 : f 0 ≤ -1 := by
      dsimp [f]
      have : (0 : ℤ) ≤ ((lam : ℤ) - 1) * u := mul_nonneg (by omega) (Int.natCast_nonneg u)
      have : (1 : ℤ) ≤ lam := by exact_mod_cast hlam1
      linarith
    have hid : (n : ℤ) * f k = (k : ℤ) * f n + ((n : ℤ) - k) * f 0 -
        (k : ℤ) * n * ((n : ℤ) - k) := by dsimp [f]; ring
    have hknZ : (k : ℤ) ≤ n := by exact_mod_cast hn
    by_cases hk0 : k = 0
    · rw [hk0] at hfk; omega
    · have hk1Z : (1 : ℤ) ≤ k := by omega
      have hn1Z : (1 : ℤ) ≤ n := by omega
      have h1 : (k : ℤ) * f n ≤ -1 := by nlinarith
      have h2 : ((n : ℤ) - k) * f 0 ≤ 0 := by nlinarith
      have h3 : (0 : ℤ) ≤ (k : ℤ) * n * ((n : ℤ) - k) := by positivity
      have hnfk_nonneg : 0 ≤ (n : ℤ) * f k := by positivity
      linarith

/-- Quadratic shift criterion over `ℤ` for `EvasiveTripleLe`. -/
theorem evasiveTripleLe_add_sub_one_add_one {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] {lam u t a : ℕ}
    (hineq : ((Module.finrank F E : ℤ) - 1) * lam - u ≤
      (t : ℤ) ^ 2 + ((lam : ℤ) + u + 2 - Module.finrank F E) * t)
    (ha : 1 ≤ a) :
    EvasiveTripleLe F E (lam + t) (a - 1) (u + 1) lam a u := by
  intro k hk
  refine ⟨by have := hk.1; omega, fun n hn U hU ↦ ?_⟩
  have hlt_n : lam + t ≤ n := hk.1.trans hn
  have hln : lam ≤ n := by omega
  have ht_le : t ≤ n - lam := by omega
  have hg₁ : ∀ I : Submodule F (Fin n → E),
      IsEvasive E I (n - lam - t) (((n - lam + a : ℕ) : ℤ) - t - 1) →
        (Module.finrank F I : ℝ) ≤ (n + a + u : ℕ) := by
    intro I hI
    have hsub : n - lam - t = n - (lam + t) := by omega
    have hval : (((n - lam + a : ℕ) : ℤ) - t - 1) = ((n - (lam + t) + (a - 1) : ℕ) : ℤ) := by
      omega
    rw [hsub, hval] at hI
    have hle := hk.2 n hn I hI
    have heq : n + (a - 1) + (u + 1) = n + a + u := by omega
    rw [heq] at hle
    exact_mod_cast hle
  have hprop := isEvasive_finrank_le_max_of_sub (Module.finrank_fin_fun E) (Nat.sub_le n lam)
    ht_le hU hg₁
  by_contra hbad
  have hU_ge : (n + a + u + 1 : ℝ) ≤ (Module.finrank F U : ℝ) := by
    exact_mod_cast (by omega : n + a + u + 1 ≤ Module.finrank F U)
  have hle_max := hU_ge.trans hprop
  have hnot1 : ¬ (n + a + u + 1 : ℝ) ≤ (n + a + u : ℕ) := by push_cast; linarith
  have hnot2 : ¬ (n + a + u + 1 : ℝ) ≤ (n : ℝ) - (n - lam : ℕ) + (n - lam + a : ℕ) := by
    have h1 : ((n - lam : ℕ) : ℝ) = (n : ℝ) - lam := Nat.cast_sub hln
    have h2 : ((n - lam + a : ℕ) : ℝ) = (n : ℝ) - lam + a := by
      rw [Nat.cast_add, Nat.cast_sub hln]
    linarith
  have hle3 : (n + a + u + 1 : ℝ) ≤
      ((n - (n - lam) + t : ℕ) * Module.finrank F E : ℝ) / (t + 1 : ℝ) +
        (n - lam + a : ℕ) - t := by
    rcases le_max_iff.mp hle_max with h1 | h23
    · exact absurd h1 hnot1
    · rcases le_max_iff.mp h23 with h2 | h3
      · exact absurd h2 hnot2
      · exact h3
  have hdim_eq : n - (n - lam) + t = lam + t := by omega
  have hcast1 : ((n - lam + a : ℕ) : ℝ) = (n : ℝ) - lam + a := by
    rw [Nat.cast_add, Nat.cast_sub hln]
  rw [hdim_eq, hcast1] at hle3
  have hstep1 : (u + 1 + lam + t : ℝ) ≤
      ((lam + t : ℕ) * Module.finrank F E : ℝ) / (t + 1 : ℝ) := by linarith
  have hstep2 : (u + 1 + lam + t : ℝ) * (t + 1 : ℝ) ≤
      ((lam + t : ℕ) * Module.finrank F E : ℝ) := (le_div_iff₀ (by positivity)).mp hstep1
  have hstepZ : ((u : ℤ) + 1 + lam + t) * ((t : ℤ) + 1) ≤
      ((lam : ℤ) + t) * Module.finrank F E := by
    push_cast at hstep2
    exact_mod_cast hstep2
  nlinarith

end Lemma52

/-! ### Main theorem and small-degree bounds -/

section Theorem51

/-- Sequence criterion over `ℤ` for `HasEvasiveDimBound F E k lam a u`. -/
theorem hasEvasiveDimBound_of_seq {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] {lam u a k : ℕ} {g : ℕ → ℕ}
    (hg : ∀ s : ℕ,
      ((Module.finrank F E : ℤ) - 1) * lam +
        ((Module.finrank F E : ℤ) - 1) * (∑ i ∈ Finset.Icc 1 s, (g i : ℤ)) - u - s ≤
      (g (s + 1) : ℤ) ^ 2 +
        ((lam : ℤ) + u + 2 - Module.finrank F E +
          (∑ i ∈ Finset.Icc 1 s, (g i : ℤ)) + s) * g (s + 1))
    (hk : lam + ∑ i ∈ Finset.Icc 1 a, g i ≤ k)
    (hineq : ((lam : ℤ) + (∑ i ∈ Finset.Icc 1 a, (g i : ℤ)) - 1) * ((u : ℤ) + a) +
        lam + ∑ i ∈ Finset.Icc 1 a, (g i : ℤ) ≤
      (k : ℤ) ^ 2 -
        ((Module.finrank F E : ℤ) + lam - u +
          (∑ i ∈ Finset.Icc 1 a, (g i : ℤ)) - a - 2) * k) :
    HasEvasiveDimBound F E k lam a u := by
  have hbase : HasEvasiveDimBound F E k (lam + ∑ i ∈ Finset.Icc 1 a, g i) 0 (u + a) := by
    refine hasEvasiveDimBound_zero_of_sq_sub_le hk ?_
    have hcast : ((lam + ∑ i ∈ Finset.Icc 1 a, g i : ℕ) : ℤ) =
        (lam : ℤ) + ∑ i ∈ Finset.Icc 1 a, (g i : ℤ) := by push_cast; rfl
    have hcastu : ((u + a : ℕ) : ℤ) = (u : ℤ) + a := by push_cast; rfl
    rw [hcast, hcastu]
    linarith
  have hind : ∀ d c : ℕ,
      HasEvasiveDimBound F E k (lam + ∑ i ∈ Finset.Icc 1 (c + d), g i) 0 (u + (c + d)) →
        HasEvasiveDimBound F E k (lam + ∑ i ∈ Finset.Icc 1 c, g i) d (u + c) := by
    intro d
    induction d with
    | zero => intro c h; simpa using h
    | succ d ih =>
      intro c h
      rw [show c + (d + 1) = (c + 1) + d from by omega] at h
      have hmid := ih (c + 1) h
      have hIcc : Finset.Icc 1 (c + 1) = insert (c + 1) (Finset.Icc 1 c) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hsum_succ : ∑ i ∈ Finset.Icc 1 (c + 1), g i =
          (∑ i ∈ Finset.Icc 1 c, g i) + g (c + 1) := by
        rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_comm]
      have hstep : EvasiveTripleLe F E
          (lam + ∑ i ∈ Finset.Icc 1 c, g i + g (c + 1)) (d + 1 - 1) (u + c + 1)
          (lam + ∑ i ∈ Finset.Icc 1 c, g i) (d + 1) (u + c) := by
        refine evasiveTripleLe_add_sub_one_add_one ?_ (by omega : 1 ≤ d + 1)
        have hgs := hg c
        have hsumZ : ((lam + ∑ i ∈ Finset.Icc 1 c, g i : ℕ) : ℤ) =
            (lam : ℤ) + ∑ i ∈ Finset.Icc 1 c, (g i : ℤ) := by push_cast; rfl
        have huZ : ((u + c : ℕ) : ℤ) = (u : ℤ) + c := by push_cast; rfl
        rw [hsumZ, huZ]
        linarith
      rw [add_assoc lam _ (g (c + 1)), ← hsum_succ, Nat.add_sub_cancel, add_assoc u c 1] at hstep
      exact hstep.apply hmid
  simpa using hind a 0 (by simpa using hbase)

/-- Explicit threshold `k = a + lam + 1` for extension degrees `m ∈ {2, 3, 4}`. -/
theorem hasEvasiveDimBound_add_add_one {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] {lam u : ℕ}
    (hm : Module.finrank F E = 2 ∨ (Module.finrank F E = 3 ∧ lam ≤ 2 * u) ∨
      (Module.finrank F E = 4 ∧ lam + 1 ≤ u))
    (a : ℕ) :
    HasEvasiveDimBound F E (a + lam + 1) lam a u := by
  let g : ℕ → ℕ := fun _ ↦ 1
  have hsumZ : ∀ s : ℕ, ∑ i ∈ Finset.Icc 1 s, (g i : ℤ) = s := fun s ↦ by simp [g, Nat.card_Icc]
  have hsumN : ∀ s : ℕ, ∑ i ∈ Finset.Icc 1 s, g i = s := fun s ↦ by simp [g, Nat.card_Icc]
  refine hasEvasiveDimBound_of_seq (g := g) ?_ (by rw [hsumN a]; omega) ?_
  · intro s
    rw [hsumZ s]
    simp only [g, Nat.cast_one, one_pow, mul_one]
    rcases hm with hm2 | ⟨hm3, hlam3⟩ | ⟨hm4, hlam4⟩
    · rw [hm2]; norm_num; linarith
    · rw [hm3]
      have : (lam : ℤ) ≤ 2 * u := by exact_mod_cast hlam3
      norm_num; linarith
    · rw [hm4]
      have : (lam : ℤ) + 1 ≤ u := by exact_mod_cast hlam4
      norm_num; linarith
  · rw [hsumZ a]
    rcases hm with hm2 | ⟨hm3, hlam3⟩ | ⟨hm4, hlam4⟩
    · rw [hm2]; push_cast; norm_num; nlinarith
    · rw [hm3]; have : (lam : ℤ) ≤ 2 * u := by exact_mod_cast hlam3
      push_cast; norm_num; nlinarith
    · rw [hm4]; have : (lam : ℤ) + 1 ≤ u := by exact_mod_cast hlam4
      push_cast; norm_num; nlinarith

end Theorem51

/-! ### Explicit bounds for `(k - lam, 2k - lam - s)`-evasive subspaces -/

section Corollary52

private lemma nat_add_one_div_two_eq_ceil_half (lam : ℕ) :
    (lam + 1) / 2 = ⌈(lam : ℝ) / 2⌉₊ := by
  by_cases h0 : lam = 0
  · subst h0; simp
  · symm
    rw [Nat.ceil_eq_iff (by omega : (lam + 1) / 2 ≠ 0)]
    have hltR : (((lam + 1) / 2 - 1 : ℕ) : ℝ) * 2 < (lam : ℝ) := by
      exact_mod_cast (by omega : ((lam + 1) / 2 - 1) * 2 < lam)
    have hleR : (lam : ℝ) ≤ (((lam + 1) / 2 : ℕ) : ℝ) * 2 := by
      exact_mod_cast (by omega : lam ≤ ((lam + 1) / 2) * 2)
    constructor <;> linarith

/-- Degree-`2` bound for `(k - lam, 2k - lam - s)`-evasive subspaces. -/
theorem isEvasive_finrank_le_of_finrank_eq_two {F E X : Type*} [Field F] [Field E] [Algebra F E]
    [AddCommGroup X] [Module F X] [Module E X] [IsScalarTower F E X]
    {lam s k : ℕ} (hls : lam + 1 ≤ s) (hsk : s ≤ k) (hk : Module.finrank E X = k)
    (hm : Module.finrank F E = 2) {J : Submodule F X}
    (hJ : IsEvasive E J (k - lam) ((2 * k - lam - s : ℕ) : ℤ)) :
    Module.finrank F J ≤ 2 * k - s := by
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (by omega)
  have : FiniteDimensional E X := Module.finite_of_finrank_pos (by omega)
  have hbound := hasEvasiveDimBound_add_add_one (F := F) (E := E) (lam := lam) (u := 0)
    (Or.inl hm) (k - s)
  have hJ' : IsEvasive E J (k - lam) ((k - lam + (k - s) : ℕ) : ℤ) := by
    have heq : k - lam + (k - s) = 2 * k - lam - s := by omega
    rwa [heq]
  have hle := hbound.finrank_le (by omega : k - s + lam + 1 ≤ k) hk hJ'
  omega

/-- Degree-`3` ceiling bound for `(k - lam, 2k - lam - s)`-evasive subspaces. -/
theorem isEvasive_finrank_le_of_finrank_eq_three {F E X : Type*} [Field F] [Field E]
    [Algebra F E] [AddCommGroup X] [Module F X] [Module E X] [IsScalarTower F E X]
    {lam s k : ℕ} (hls : lam + 1 ≤ s) (hsk : s ≤ k) (hk : Module.finrank E X = k)
    (hm : Module.finrank F E = 3) {J : Submodule F X}
    (hJ : IsEvasive E J (k - lam) ((2 * k - lam - s : ℕ) : ℤ)) :
    Module.finrank F J ≤ 2 * k - s + ⌈(lam : ℝ) / 2⌉₊ := by
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (by omega)
  have : FiniteDimensional E X := Module.finite_of_finrank_pos (by omega)
  have hlam_u : lam ≤ 2 * ⌈(lam : ℝ) / 2⌉₊ := by
    rw [← nat_add_one_div_two_eq_ceil_half]
    omega
  have hbound := hasEvasiveDimBound_add_add_one (F := F) (E := E) (lam := lam)
    (u := ⌈(lam : ℝ) / 2⌉₊) (Or.inr (Or.inl ⟨hm, hlam_u⟩)) (k - s)
  have hJ' : IsEvasive E J (k - lam) ((k - lam + (k - s) : ℕ) : ℤ) := by
    have heq : k - lam + (k - s) = 2 * k - lam - s := by omega
    rwa [heq]
  have hle := hbound.finrank_le (by omega : k - s + lam + 1 ≤ k) hk hJ'
  omega

/-- Degree-`3` integer-division bound for `(k - lam, 2k - lam - s)`-evasive subspaces. -/
theorem isEvasive_finrank_le_of_finrank_eq_three_div {F E X : Type*} [Field F] [Field E]
    [Algebra F E] [AddCommGroup X] [Module F X] [Module E X] [IsScalarTower F E X]
    {lam s k : ℕ} (hls : lam + 1 ≤ s) (hsk : s ≤ k) (hk : Module.finrank E X = k)
    (hm : Module.finrank F E = 3) {J : Submodule F X}
    (hJ : IsEvasive E J (k - lam) ((2 * k - lam - s : ℕ) : ℤ)) :
    Module.finrank F J ≤ 2 * k - s + (lam + 1) / 2 := by
  rw [nat_add_one_div_two_eq_ceil_half]
  exact isEvasive_finrank_le_of_finrank_eq_three hls hsk hk hm hJ

/-- Degree-`4` bound for `(k - lam, 2k - lam - s)`-evasive subspaces. -/
theorem isEvasive_finrank_le_of_finrank_eq_four {F E X : Type*} [Field F] [Field E] [Algebra F E]
    [AddCommGroup X] [Module F X] [Module E X] [IsScalarTower F E X]
    {lam s k : ℕ} (hls : lam + 1 ≤ s) (hsk : s ≤ k) (hk : Module.finrank E X = k)
    (hm : Module.finrank F E = 4) {J : Submodule F X}
    (hJ : IsEvasive E J (k - lam) ((2 * k - lam - s : ℕ) : ℤ)) :
    Module.finrank F J ≤ 2 * k - s + lam + 1 := by
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (by omega)
  have : FiniteDimensional E X := Module.finite_of_finrank_pos (by omega)
  have hbound := hasEvasiveDimBound_add_add_one (F := F) (E := E) (lam := lam) (u := lam + 1)
    (Or.inr (Or.inr ⟨hm, le_rfl⟩)) (k - s)
  have hJ' : IsEvasive E J (k - lam) ((k - lam + (k - s) : ℕ) : ℤ) := by
    have heq : k - lam + (k - s) = 2 * k - lam - s := by omega
    rwa [heq]
  have hle := hbound.finrank_le (by omega : k - s + lam + 1 ≤ k) hk hJ'
  omega

end Corollary52

/-! ### Non-vacuity and sharpness witness over $\mathbb{F}_4 / \mathbb{F}_2$ -/

section GF4Witness

open Polynomial

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma irr_X_sq_add_X_add_one_zmod2 : Irreducible (X ^ 2 + X + 1 : (ZMod 2)[X]) := by
  have hdeg : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by compute_degree!
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; simp) ?_
  intro x hx
  rcases zmod2_cases x with rfl | rfl
  · simp [IsRoot] at hx
  · rw [IsRoot, eval_add, eval_add, eval_pow, eval_X, eval_one] at hx
    exact absurd hx (by decide)

private abbrev GF4 : Type := AdjoinRoot (X ^ 2 + X + 1 : (ZMod 2)[X])

private local instance gf4_irred_fact : Fact (Irreducible (X ^ 2 + X + 1 : (ZMod 2)[X])) :=
  ⟨irr_X_sq_add_X_add_one_zmod2⟩

private lemma gf4_poly_monic : (X ^ 2 + X + 1 : (ZMod 2)[X]).Monic := by
  rw [show (X ^ 2 + X + 1 : (ZMod 2)[X]) = X ^ 2 + (X + 1) by ring]
  exact Polynomial.monic_X_pow_add (by compute_degree!)

private lemma gf4_finrank_eq_two : Module.finrank (ZMod 2) GF4 = 2 := by
  rw [(AdjoinRoot.powerBasis' gf4_poly_monic).finrank]
  dsimp [AdjoinRoot.powerBasis']
  compute_degree!

/-- Concrete non-vacuity and sharpness witness over $\mathbb{F}_4 / \mathbb{F}_2$:
`HasEvasiveDimBound (ZMod 2) GF4 2 1 0 0` holds, and there exists a `(1, 1)`-evasive
`ZMod 2`-subspace `J` of `Fin 2 → GF4` attaining the degree-`2` bound
`Module.finrank (ZMod 2) J = 2`. -/
theorem hasEvasiveDimBound_gf4_witness :
    ∃ (E : Type) (_ : Field E) (_ : Algebra (ZMod 2) E) (_ : FiniteDimensional (ZMod 2) E)
      (J : Submodule (ZMod 2) (Fin 2 → E)),
      Module.finrank (ZMod 2) E = 2 ∧
        HasEvasiveDimBound (ZMod 2) E 2 1 0 0 ∧
        IsEvasive E J 1 1 ∧
        Module.finrank (ZMod 2) J = 2 := by
  have hfin : FiniteDimensional (ZMod 2) GF4 :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis' gf4_poly_monic).basis
  let ω : GF4 := AdjoinRoot.root (X ^ 2 + X + 1 : (ZMod 2)[X])
  have hω0 : ω ≠ 0 := fun h0 ↦ by
    have hr := AdjoinRoot.eval₂_root (X ^ 2 + X + 1 : (ZMod 2)[X])
    have h0' : ω ^ 2 + ω + 1 = 0 := by
      simpa [ω, eval₂_add, eval₂_pow, eval₂_X, eval₂_one] using hr
    rw [h0] at h0'; simp at h0'
  let v₀ : Fin 2 → GF4 := ![1, 0]
  let v₁ : Fin 2 → GF4 := ![0, ω]
  let J : Submodule (ZMod 2) (Fin 2 → GF4) := Submodule.span (ZMod 2) {v₀, v₁}
  have hdimE : Module.finrank (ZMod 2) GF4 = 2 := gf4_finrank_eq_two
  have hbound : HasEvasiveDimBound (ZMod 2) GF4 2 1 0 0 :=
    hasEvasiveDimBound_add_add_one (F := ZMod 2) (E := GF4) (lam := 1) (u := 0) (Or.inl hdimE) 0
  have hJev : IsEvasive GF4 J 1 1 := by
    refine ⟨eq_top_iff.mpr fun x _ ↦ ?_, fun M hM ↦ ?_⟩
    · have hv0 : v₀ ∈ J := Submodule.subset_span (by simp)
      have hv1 : v₁ ∈ J := Submodule.subset_span (by simp)
      rw [show x = x 0 • v₀ + (x 1 * ω⁻¹) • v₁ by ext i; fin_cases i <;> simp [v₀, v₁, hω0]]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span hv0))
        (Submodule.smul_mem _ _ (Submodule.subset_span hv1))
    · have hpair : ∀ x y : Fin 2 → GF4, x ∈ J ⊓ M.restrictScalars (ZMod 2) →
          y ∈ J ⊓ M.restrictScalars (ZMod 2) → x ≠ 0 → y ≠ 0 → x = y := by
        intro x y ⟨hxJ, hxM⟩ ⟨hyJ, hyM⟩ hx0 hy0
        have hform : ∀ z ∈ J, ∃ a b : ZMod 2,
            z = ![algebraMap (ZMod 2) GF4 a, algebraMap (ZMod 2) GF4 b * ω] := by
          intro z hz
          change z ∈ Submodule.span (ZMod 2) (insert v₀ {v₁}) at hz
          rw [Submodule.mem_span_insert] at hz
          obtain ⟨a, w, hw, hzw⟩ := hz
          obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hw
          exact ⟨a, b, by rw [hzw]; ext i; fin_cases i <;> simp [v₀, v₁, Algebra.smul_def]⟩
        obtain ⟨a₁, b₁, hx_eq⟩ := hform x hxJ
        obtain ⟨a₂, b₂, hy_eq⟩ := hform y hyJ
        obtain ⟨v, _, hvspan⟩ := finrank_eq_one_iff'.mp hM
        obtain ⟨cx, hcx⟩ := hvspan ⟨_, hxM⟩
        obtain ⟨cy, hcy⟩ := hvspan ⟨_, hyM⟩
        have hcx0 : cx ≠ 0 := fun hc ↦ hx0 (by
          have h := congrArg Subtype.val hcx; rw [hc, zero_smul] at h; exact h.symm)
        have hxs : cx • v.1 = x := congrArg Subtype.val hcx
        have hys' : cy • v.1 = y := congrArg Subtype.val hcy
        have hys : y = (cy * cx⁻¹) • x := by
          rw [← hys', ← hxs, smul_smul, inv_mul_cancel_right₀ hcx0]
        rcases zmod2_cases a₁ with rfl | rfl
        · have hx0z : x 0 = 0 := by rw [hx_eq]; simp
          have hy0z : y 0 = 0 := by rw [hys]; simp [hx0z]
          have ha2 : a₂ = 0 := (algebraMap (ZMod 2) GF4).injective (by
            have h0 := congrFun hy_eq 0; rw [hy0z] at h0; simpa using h0.symm)
          have hb1 : b₁ = 1 := by
            rcases zmod2_cases b₁ with rfl | rfl <;> [exfalso; rfl]; apply hx0; rw [hx_eq]; simp
          have hb2 : b₂ = 1 := by
            rcases zmod2_cases b₂ with rfl | rfl <;> [exfalso; rfl]
            apply hy0; rw [hy_eq, ha2]; simp
          rw [hx_eq, hy_eq, ha2, hb1, hb2]
        · have hc : cy * cx⁻¹ = algebraMap (ZMod 2) GF4 a₂ := by
            have h0 := congrFun hys 0
            have hx0_one : x 0 = 1 := by rw [hx_eq]; simp
            have hy0_val : y 0 = algebraMap (ZMod 2) GF4 a₂ := by rw [hy_eq]; simp
            rw [Pi.smul_apply, smul_eq_mul, hx0_one, hy0_val, mul_one] at h0
            exact h0.symm
          have ha2 : a₂ = 1 := by
            rcases zmod2_cases a₂ with rfl | rfl <;> [exfalso; rfl]
            apply hy0; rw [hys, hc]; simp
          rw [hys, hc, ha2, map_one, one_smul]
      by_cases hbot : J ⊓ M.restrictScalars (ZMod 2) = ⊥
      · rw [hbot, finrank_bot]; simp
      · rw [eq_bot_iff] at hbot
        obtain ⟨x₀, hx₀mem, hx₀ne⟩ := IsConcreteLE.not_le_iff_exists.mp hbot
        have hle : J ⊓ M.restrictScalars (ZMod 2) ≤ Submodule.span (ZMod 2) {x₀} := fun y hy ↦ by
          by_cases hy0 : y = 0
          · simp [hy0]
          · rw [hpair y x₀ hy hx₀mem hy0 hx₀ne]; exact Submodule.subset_span rfl
        exact_mod_cast (Submodule.finrank_mono hle).trans (finrank_span_singleton hx₀ne).le
  have hJdim : Module.finrank (ZMod 2) J = 2 := by
    have hli : LinearIndependent (ZMod 2) ![v₀, v₁] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hc' : c 0 • v₀ + c 1 • v₁ = 0 := by simpa [Fin.sum_univ_two] using hc
      have hc0 : c 0 = 0 := (algebraMap (ZMod 2) GF4).injective (by
        have h := congrFun hc' 0; simpa [v₀, v₁, Algebra.smul_def] using h)
      have h1 : algebraMap (ZMod 2) GF4 (c 1) * ω = 0 := by
        have h := congrFun hc' 1; simpa [v₀, v₁, Algebra.smul_def] using h
      have hc1 : c 1 = 0 := (algebraMap (ZMod 2) GF4).injective
        (by simpa using (mul_eq_zero.mp h1).resolve_right hω0)
      fin_cases i <;> assumption
    have hset : ({v₀, v₁} : Set (Fin 2 → GF4)) = Set.range ![v₀, v₁] := by
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two]
      tauto
    have hge : 2 ≤ Module.finrank (ZMod 2) J := by
      change 2 ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {v₀, v₁})
      rw [hset, finrank_span_eq_card hli, Fintype.card_fin]
    have hle : Module.finrank (ZMod 2) J ≤ 2 :=
      isEvasive_finrank_le_of_finrank_eq_two (k := 2) (lam := 1) (s := 2)
        (by omega) le_rfl (Module.finrank_fin_fun GF4) hdimE (by simpa using hJev)
    omega
  exact ⟨GF4, inferInstance, inferInstance, hfin, J, hdimE, hbound, hJev, hJdim⟩

end GF4Witness

end Papers.arxiv_2408_15592
