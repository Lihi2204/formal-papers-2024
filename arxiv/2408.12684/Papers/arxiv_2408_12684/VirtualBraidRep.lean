module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Egorov, "Virtual Braids and Cluster
   Algebras", arXiv:2408.12684v1 (https://arxiv.org/abs/2408.12684). Copyright © 2024 Andrey
   Egorov, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import PaperLib.GroupTheory.Braid.VirtualBraid.Basic
public import Papers.arxiv_2408_12684.RatFunBirational

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Birational Representations of Virtual Braid Groups

This module formalizes Section 3 of Andrey Egorov, *"Virtual braids and cluster algebras"*
(`arXiv:2408.12684v1`), constructing the $4$-variable and $2n$-variable birational operators
$S, S^{-1}, T, S_i, T_i$, the generated subgroup $\Theta_n$, the surjective homomorphism
$F : VB_n \to \Theta_n$, the $(-1, \dots, -1)$ regularity and non-vanishing invariant, and the
explicit non-triviality witnesses in $VB_2$ and $VB_3$ under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2408_12684.opSFour`, `Papers.arxiv_2408_12684.opTFour`,
  `Papers.arxiv_2408_12684.opS`, `Papers.arxiv_2408_12684.opT`: birational crossing and swap
  operators on $4$ and $2n$ rational coordinates.
- `Papers.arxiv_2408_12684.ThetaGroup`, `Papers.arxiv_2408_12684.vbRepHom`,
  `Papers.arxiv_2408_12684.vbThetaHom`: $\Theta_n$ and the surjective representation $F$.
- `Papers.arxiv_2408_12684.mapsPoint_vbRepHom_negOne`,
  `Papers.arxiv_2408_12684.vbRepHom_coord_ne_zero_and_regular`: regularity at $(-1, \dots, -1)$
  and coordinate non-vanishing.
- `Papers.arxiv_2408_12684.exampleBraidW1`, `Papers.arxiv_2408_12684.exampleBraidW2`,
  `Papers.arxiv_2408_12684.exampleBraidW3`: virtual braids distinguished from `1` by $F$.

## Source correspondence

- Section 3 (`arXiv:2408.12684v1`, lines 389–535): Equations `(S-eqn)`, `(T-eqn)`, `(map)`,
  Lemma 3.1, Theorem 3.1, and Examples 3.1–3.3.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_12684

open PaperLib

namespace Braid
export PaperLib.Group (VirtualBraidGroup)
namespace VirtualBraidGroup
export PaperLib.Group.VirtualBraidGroup (sigma rho lift lift_sigma lift_rho gen_induction_on)
end VirtualBraidGroup
end Braid

section BlockMachinery

private lemma ratFun_algHom_ext {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] {r : ℕ}
    {φ₁ φ₂ : RatFun K r →ₐ[K] Ω} (h : ∀ a : Fin r, φ₁ (rfX K r a) = φ₂ (rfX K r a)) :
    φ₁ = φ₂ := by ext a; exact h a

private noncomputable def permOp (K : Type*) [Field K] {m : ℕ}
    (π : Equiv.Perm (Fin m)) : BirationalOp K m :=
  BirationalOp.ofInverseFractions
    (fun k ↦ MvPolynomial.X (π k)) (fun _ ↦ 1) (fun k ↦ MvPolynomial.X (π.symm k)) (fun _ ↦ 1)
    (fun _ ↦ one_ne_zero) (fun _ ↦ one_ne_zero) (fun k ↦ rfX K m (π k))
    (fun k ↦ rfX K m (π.symm k)) (fun _ ↦ by simp [rfX_def, MvPolynomial.fractionRingX_apply])
    (fun _ ↦ by simp [rfX_def, MvPolynomial.fractionRingX_apply])
    (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp)

private lemma permOp_coord (K : Type*) [Field K] {m : ℕ} (π : Equiv.Perm (Fin m)) (k : Fin m) :
    (permOp K π).coord k = rfX K m (π k) :=
  BirationalOp.ofInverseFractions_coord _ _ _ _ _ _ _ _ _ _ _ _ _ _ k

private lemma permOp_inv_coord (K : Type*) [Field K] {m : ℕ} (π : Equiv.Perm (Fin m)) (k : Fin m) :
    (permOp K π)⁻¹.coord k = rfX K m (π.symm k) :=
  BirationalOp.ofInverseFractions_inv_coord _ _ _ _ _ _ _ _ _ _ _ _ _ _ k

private lemma permOp_mul (K : Type*) [Field K] {m : ℕ} (π₁ π₂ : Equiv.Perm (Fin m)) :
    permOp K π₁ * permOp K π₂ = permOp K (π₂ * π₁) := by
  ext k; rw [BirationalOp.coord_mul, permOp_coord, ← BirationalOp.coord_def, permOp_coord,
    permOp_coord, Equiv.Perm.mul_apply]

private lemma permOp_one (K : Type*) [Field K] {m : ℕ} : permOp K (1 : Equiv.Perm (Fin m)) = 1 := by
  ext k; rw [permOp_coord, Equiv.Perm.one_apply, BirationalOp.coord_one]

private lemma mapsPoint_permOp {K L : Type*} [Field K] [Field L] [Algebra K L] {m : ℕ}
    (π : Equiv.Perm (Fin m)) {u v : Fin m → L} (h : ∀ k, v k = u (π k)) :
    MapsPoint (permOp K π) u v := by
  rw [mapsPoint_def]; intro k; rw [permOp_coord, h k]; exact evalAt_rfX u (π k)

private noncomputable def blockRatHom (K : Type*) [Field K] {r m : ℕ}
    (e : Fin r ↪ Fin m) : RatFun K r →ₐ[K] RatFun K m :=
  MvPolynomial.fractionRingLiftOfAlgIndep ((algebraicIndependent_rfX K m).comp e e.injective)

private lemma blockRatHom_rfX (K : Type*) [Field K] {r m : ℕ} (e : Fin r ↪ Fin m) (a : Fin r) :
    blockRatHom K e (rfX K r a) = rfX K m (e a) := by
  rw [blockRatHom, rfX_def, MvPolynomial.fractionRingLiftOfAlgIndep_fractionRingX]; rfl

private lemma blockRatHom_algebraMap (K : Type*) [Field K] {r m : ℕ}
    (e : Fin r ↪ Fin m) (P : MvPolynomial (Fin r) K) :
    blockRatHom K e (algebraMap (MvPolynomial (Fin r) K) (RatFun K r) P) =
      algebraMap (MvPolynomial (Fin m) K) (RatFun K m) (MvPolynomial.rename e P) := by
  rw [blockRatHom, MvPolynomial.fractionRingLiftOfAlgIndep_algebraMap, ← aeval_rfX,
    MvPolynomial.aeval_rename]

private lemma evalAt_blockRatHom {K L : Type*} [Field K] [Field L] [Algebra K L] {r m : ℕ}
    (e : Fin r ↪ Fin m) {u : Fin m → L} {f : RatFun K r} {val : L}
    (hf : EvalAt (fun a ↦ u (e a)) f val) : EvalAt u (blockRatHom K e f) val := by
  rw [evalAt_def] at hf; rcases hf with ⟨P, Q, rfl, hQu, hPu⟩
  rw [map_div₀, blockRatHom_algebraMap, blockRatHom_algebraMap, evalAt_def]
  exact ⟨MvPolynomial.rename e P, MvPolynomial.rename e Q, rfl,
    by rwa [MvPolynomial.aeval_rename],
    by rwa [MvPolynomial.aeval_rename, MvPolynomial.aeval_rename]⟩

private noncomputable def embedCoord (K : Type*) [Field K] {r m : ℕ}
    (e : Fin r ↪ Fin m) (Φ : BirationalOp K r) (k : Fin m) : RatFun K m :=
  if h : ∃ a : Fin r, e a = k then blockRatHom K e (Φ.coord h.choose) else rfX K m k

private lemma embedCoord_apply (K : Type*) [Field K] {r m : ℕ}
    (e : Fin r ↪ Fin m) (Φ : BirationalOp K r) (a : Fin r) :
    embedCoord K e Φ (e a) = blockRatHom K e (Φ.coord a) := by
  dsimp only [embedCoord]; split_ifs with hex
  · rw [e.injective hex.choose_spec]
  · exact absurd ⟨a, rfl⟩ hex

private lemma embedCoord_of_ne (K : Type*) [Field K] {r m : ℕ}
    (e : Fin r ↪ Fin m) (Φ : BirationalOp K r) {k : Fin m} (hk : ∀ a : Fin r, e a ≠ k) :
    embedCoord K e Φ k = rfX K m k := by
  dsimp only [embedCoord]; split_ifs with hex
  · exact absurd hex.choose_spec (hk hex.choose)
  · rfl

private lemma embedCoord_ratPresentation (K : Type*) [Field K] {r m : ℕ}
    (e : Fin r ↪ Fin m) (Φ : BirationalOp K r) :
    ∃ N D : Fin m → MvPolynomial (Fin m) K, (∀ k, D k ≠ 0) ∧
      (∀ k, embedCoord K e Φ k = algebraMap (MvPolynomial (Fin m) K) (RatFun K m) (N k) /
        algebraMap (MvPolynomial (Fin m) K) (RatFun K m) (D k)) ∧
      (∀ k, MvPolynomial.aeval (embedCoord K e Φ⁻¹) (D k) ≠ 0) ∧
      (∀ k, MvPolynomial.aeval (embedCoord K e Φ⁻¹) (N k) /
        MvPolynomial.aeval (embedCoord K e Φ⁻¹) (D k) = rfX K m k) := by
  let sec := fun a : Fin r ↦
    (IsLocalization.surj (nonZeroDivisors (MvPolynomial (Fin r) K)) (Φ.coord a)).choose
  have hsurj (a : Fin r) : Φ.coord a = algebraMap _ _ (sec a).1 / algebraMap _ _ (sec a).2.1 :=
    eq_div_of_mul_eq ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp (sec a).2.2))
      (IsLocalization.surj (nonZeroDivisors (MvPolynomial (Fin r) K)) (Φ.coord a)).choose_spec
  let N : Fin m → MvPolynomial (Fin m) K := fun k ↦
    if h : ∃ a, e a = k then MvPolynomial.rename e (sec h.choose).1 else MvPolynomial.X k
  let D : Fin m → MvPolynomial (Fin m) K := fun k ↦
    if h : ∃ a, e a = k then MvPolynomial.rename e (sec h.choose).2.1 else 1
  have haev (P : MvPolynomial (Fin r) K) :
      MvPolynomial.aeval (embedCoord K e Φ⁻¹) (MvPolynomial.rename e P) =
        blockRatHom K e (Φ⁻¹.toEquiv (algebraMap _ _ P)) := by
    rw [MvPolynomial.aeval_rename, BirationalOp.apply_algebraMap]
    exact DFunLike.congr_fun (MvPolynomial.algHom_ext
      (f := MvPolynomial.aeval (embedCoord K e Φ⁻¹ ∘ e))
      (g := (blockRatHom K e).comp (MvPolynomial.aeval Φ⁻¹.coord)) fun b ↦ by
        simp [Function.comp_apply, embedCoord_apply]) P
  refine ⟨N, D, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · dsimp only [D]; split_ifs with h
    · exact (map_ne_zero_iff _ (MvPolynomial.rename_injective _ e.injective)).mpr
        (mem_nonZeroDivisors_iff_ne_zero.mp (sec h.choose).2.2)
    · exact one_ne_zero
  · dsimp only [embedCoord, N, D]; split_ifs with h
    · rw [hsurj h.choose, map_div₀, blockRatHom_algebraMap, blockRatHom_algebraMap]
    · simp [rfX_def, MvPolynomial.fractionRingX_apply]
  · dsimp only [D]; split_ifs with h
    · rw [haev]
      exact (map_ne_zero_iff (blockRatHom K e) (MvPolynomial.fractionRingLiftOfAlgIndep_injective
        ((algebraicIndependent_rfX K m).comp e e.injective))).mpr
        ((map_ne_zero_iff _ Φ⁻¹.toEquiv.injective).mpr
          ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
            (mem_nonZeroDivisors_iff_ne_zero.mp (sec h.choose).2.2)))
    · simp
  · dsimp only [N, D]; split_ifs with h
    · rw [haev, haev, ← map_div₀, ← map_div₀, ← hsurj h.choose,
        BirationalOp.inv_apply_coord, blockRatHom_rfX, h.choose_spec]
    · rw [MvPolynomial.aeval_X, map_one, div_one, embedCoord_of_ne K e Φ⁻¹ fun a ha ↦ h ⟨a, ha⟩]

private lemma algebraicIndependent_embedCoord (K : Type*) [Field K] {r m : ℕ}
    (e : Fin r ↪ Fin m) (Φ : BirationalOp K r) : AlgebraicIndependent K (embedCoord K e Φ) := by
  rcases embedCoord_ratPresentation K e Φ with ⟨N, D, hD, hF, hDG, hFG⟩
  exact BirationalOp.algebraicIndependent_of_rational_left_inv _ _ N D hD hF hDG hFG

private noncomputable def embedOp (K : Type*) [Field K] {r m : ℕ}
    (e : Fin r ↪ Fin m) (Φ : BirationalOp K r) : BirationalOp K m :=
  BirationalOp.ofAlgIndepPair (embedCoord K e Φ) (embedCoord K e Φ⁻¹)
    (algebraicIndependent_embedCoord K e Φ) (algebraicIndependent_embedCoord K e Φ⁻¹)
    (fun k ↦ by
      rcases embedCoord_ratPresentation K e Φ with ⟨N, D, _, hFk, _, hFGk⟩
      rw [hFk k, map_div₀, MvPolynomial.fractionRingLiftOfAlgIndep_algebraMap,
        MvPolynomial.fractionRingLiftOfAlgIndep_algebraMap, hFGk k])
    (fun k ↦ by
      rcases embedCoord_ratPresentation K e Φ⁻¹ with ⟨N, D, _, hGk, _, hGFk⟩
      rw [inv_inv] at hGFk
      rw [hGk k, map_div₀, MvPolynomial.fractionRingLiftOfAlgIndep_algebraMap,
        MvPolynomial.fractionRingLiftOfAlgIndep_algebraMap, hGFk k])

private lemma embedOp_coord_apply (K : Type*) [Field K] {r m : ℕ}
    (e : Fin r ↪ Fin m) (Φ : BirationalOp K r) (a : Fin r) :
    (embedOp K e Φ).coord (e a) = blockRatHom K e (Φ.coord a) := by
  dsimp only [embedOp]; rw [BirationalOp.ofAlgIndepPair_coord, embedCoord_apply]

private lemma embedOp_coord_of_ne (K : Type*) [Field K] {r m : ℕ}
    (e : Fin r ↪ Fin m) (Φ : BirationalOp K r) {k : Fin m} (hk : ∀ a : Fin r, e a ≠ k) :
    (embedOp K e Φ).coord k = rfX K m k := by
  dsimp only [embedOp]; rw [BirationalOp.ofAlgIndepPair_coord, embedCoord_of_ne K e Φ hk]

private lemma embedOp_inv (K : Type*) [Field K] {r m : ℕ}
    (e : Fin r ↪ Fin m) (Φ : BirationalOp K r) : (embedOp K e Φ)⁻¹ = embedOp K e Φ⁻¹ := by
  ext k; dsimp only [embedOp]
  rw [BirationalOp.ofAlgIndepPair_inv_coord, BirationalOp.ofAlgIndepPair_coord]

private lemma embedOp_mul (K : Type*) [Field K] {r m : ℕ}
    (e : Fin r ↪ Fin m) (Φ Ψ : BirationalOp K r) :
    embedOp K e (Φ * Ψ) = embedOp K e Φ * embedOp K e Ψ := by
  have hcomp (f : RatFun K r) :
      (embedOp K e Ψ).toEquiv (blockRatHom K e f) = blockRatHom K e (Ψ.toEquiv f) :=
    DFunLike.congr_fun (ratFun_algHom_ext
      (φ₁ := (embedOp K e Ψ).toEquiv.toAlgHom.comp (blockRatHom K e))
      (φ₂ := (blockRatHom K e).comp Ψ.toEquiv.toAlgHom) fun a ↦ by
        simp [AlgEquiv.coe_toAlgHom, blockRatHom_rfX, ← BirationalOp.coord_def,
          embedOp_coord_apply]) f
  ext k; by_cases hk : ∃ a : Fin r, e a = k
  · rcases hk with ⟨a, rfl⟩
    rw [embedOp_coord_apply, BirationalOp.coord_mul, BirationalOp.coord_mul,
      embedOp_coord_apply, hcomp]
  · have hne : ∀ a : Fin r, e a ≠ k := fun a ha ↦ hk ⟨a, ha⟩
    rw [embedOp_coord_of_ne K e _ hne, BirationalOp.coord_mul, embedOp_coord_of_ne K e Φ hne,
      ← BirationalOp.coord_def, embedOp_coord_of_ne K e Ψ hne]

private lemma embedOp_trans (K : Type*) [Field K] {r₁ r₂ m : ℕ}
    (e₁ : Fin r₁ ↪ Fin r₂) (e₂ : Fin r₂ ↪ Fin m) (Φ : BirationalOp K r₁) :
    embedOp K (e₁.trans e₂) Φ = embedOp K e₂ (embedOp K e₁ Φ) := by
  have hrat (f : RatFun K r₁) :
      blockRatHom K (e₁.trans e₂) f = blockRatHom K e₂ (blockRatHom K e₁ f) :=
    DFunLike.congr_fun (ratFun_algHom_ext (φ₁ := blockRatHom K (e₁.trans e₂))
      (φ₂ := (blockRatHom K e₂).comp (blockRatHom K e₁)) fun a ↦ by simp [blockRatHom_rfX]) f
  ext k; by_cases hk₂ : ∃ b : Fin r₂, e₂ b = k
  · rcases hk₂ with ⟨b, rfl⟩; rw [embedOp_coord_apply]
    by_cases hk₁ : ∃ a : Fin r₁, e₁ a = b
    · rcases hk₁ with ⟨a, rfl⟩
      change (embedOp K (e₁.trans e₂) Φ).coord ((e₁.trans e₂) a) = _
      rw [embedOp_coord_apply, embedOp_coord_apply, hrat]
    · have hne₁ : ∀ a, e₁ a ≠ b := fun a ha ↦ hk₁ ⟨a, ha⟩
      rw [embedOp_coord_of_ne K _ Φ fun a ha ↦ hne₁ a (e₂.injective ha),
        embedOp_coord_of_ne K e₁ Φ hne₁, blockRatHom_rfX]
  · have hne₂ : ∀ b, e₂ b ≠ k := fun b hb ↦ hk₂ ⟨b, hb⟩
    rw [embedOp_coord_of_ne K _ Φ fun a ha ↦ hne₂ (e₁ a) ha, embedOp_coord_of_ne K e₂ _ hne₂]

private lemma embedOp_comm_of_disjoint (K : Type*) [Field K] {r₁ r₂ m : ℕ}
    (e₁ : Fin r₁ ↪ Fin m) (e₂ : Fin r₂ ↪ Fin m) (hdisj : ∀ a b, e₁ a ≠ e₂ b)
    (Φ₁ : BirationalOp K r₁) (Φ₂ : BirationalOp K r₂) :
    embedOp K e₁ Φ₁ * embedOp K e₂ Φ₂ = embedOp K e₂ Φ₂ * embedOp K e₁ Φ₁ := by
  have hdisj_act {s₁ s₂ : ℕ} (i₁ : Fin s₁ ↪ Fin m) (i₂ : Fin s₂ ↪ Fin m)
      (hd : ∀ a b, i₂ b ≠ i₁ a) (Ψ : BirationalOp K s₂) (f : RatFun K s₁) :
      (embedOp K i₂ Ψ).toEquiv (blockRatHom K i₁ f) = blockRatHom K i₁ f :=
    DFunLike.congr_fun (ratFun_algHom_ext
      (φ₁ := (embedOp K i₂ Ψ).toEquiv.toAlgHom.comp (blockRatHom K i₁)) (φ₂ := blockRatHom K i₁)
      fun a ↦ by simp [AlgEquiv.coe_toAlgHom, blockRatHom_rfX, ← BirationalOp.coord_def,
        embedOp_coord_of_ne K i₂ Ψ (hd a)]) f
  ext k; by_cases hk₁ : ∃ a, e₁ a = k
  · rcases hk₁ with ⟨a, rfl⟩
    rw [BirationalOp.coord_mul, embedOp_coord_apply, hdisj_act e₁ e₂ (fun x y ↦ (hdisj x y).symm),
      BirationalOp.coord_mul, embedOp_coord_of_ne K e₂ Φ₂ fun b ↦ (hdisj a b).symm,
      ← BirationalOp.coord_def, embedOp_coord_apply]
  · by_cases hk₂ : ∃ b, e₂ b = k
    · rcases hk₂ with ⟨b, rfl⟩
      rw [BirationalOp.coord_mul, embedOp_coord_of_ne K e₁ Φ₁ fun a ↦ hdisj a b,
        ← BirationalOp.coord_def, embedOp_coord_apply, BirationalOp.coord_mul,
        embedOp_coord_apply, hdisj_act e₂ e₁ fun x y ↦ hdisj y x]
    · have hne₁ : ∀ a, e₁ a ≠ k := fun a ha ↦ hk₁ ⟨a, ha⟩
      have hne₂ : ∀ b, e₂ b ≠ k := fun b hb ↦ hk₂ ⟨b, hb⟩
      rw [BirationalOp.coord_mul, embedOp_coord_of_ne K e₁ Φ₁ hne₁, ← BirationalOp.coord_def,
        embedOp_coord_of_ne K e₂ Φ₂ hne₂, BirationalOp.coord_mul,
        embedOp_coord_of_ne K e₂ Φ₂ hne₂, ← BirationalOp.coord_def,
        embedOp_coord_of_ne K e₁ Φ₁ hne₁]

private lemma permOp_conj_embedOp (K : Type*) [Field K] {r m : ℕ}
    (π : Equiv.Perm (Fin m)) (e : Fin r ↪ Fin m) (Φ : BirationalOp K r) :
    permOp K π * embedOp K e Φ * (permOp K π)⁻¹ =
      embedOp K (e.trans π.symm.toEmbedding) Φ := by
  have hact (f : RatFun K r) :
      (permOp K π)⁻¹.toEquiv (blockRatHom K e f) =
        blockRatHom K (e.trans π.symm.toEmbedding) f :=
    DFunLike.congr_fun (ratFun_algHom_ext
      (φ₁ := (permOp K π)⁻¹.toEquiv.toAlgHom.comp (blockRatHom K e))
      (φ₂ := blockRatHom K (e.trans π.symm.toEmbedding)) fun a ↦ by
        simp [AlgEquiv.coe_toAlgHom, blockRatHom_rfX, ← BirationalOp.coord_def, permOp_inv_coord]) f
  ext k; rw [BirationalOp.coord_mul, BirationalOp.coord_mul, permOp_coord, ← BirationalOp.coord_def]
  by_cases hk : ∃ a : Fin r, (e.trans π.symm.toEmbedding) a = k
  · rcases hk with ⟨a, rfl⟩
    change (permOp K π)⁻¹.toEquiv ((embedOp K e Φ).coord (π (π.symm (e a)))) = _
    rw [π.apply_symm_apply, embedOp_coord_apply, hact, embedOp_coord_apply]
  · have hne : ∀ a : Fin r, (e.trans π.symm.toEmbedding) a ≠ k := fun a ha ↦ hk ⟨a, ha⟩
    rw [embedOp_coord_of_ne K e Φ fun a ha ↦ hne a (by simpa using congrArg π.symm ha),
      ← BirationalOp.coord_def, permOp_inv_coord, π.symm_apply_apply, embedOp_coord_of_ne K _ Φ hne]

private lemma mapsPoint_embedOp {K L : Type*} [Field K] [Field L] [Algebra K L] {r m : ℕ}
    (e : Fin r ↪ Fin m) {Φ : BirationalOp K r} {u v : Fin m → L} {v₀ : Fin r → L}
    (hΦ : MapsPoint Φ (fun a ↦ u (e a)) v₀) (hin : ∀ a : Fin r, v (e a) = v₀ a)
    (hout : ∀ k : Fin m, (∀ a : Fin r, e a ≠ k) → v k = u k) :
    MapsPoint (embedOp K e Φ) u v := by
  rw [mapsPoint_def] at hΦ ⊢; intro k; by_cases hk : ∃ a : Fin r, e a = k
  · rcases hk with ⟨a, rfl⟩; rw [embedOp_coord_apply, hin a]; exact evalAt_blockRatHom e (hΦ a)
  · have hne : ∀ a : Fin r, e a ≠ k := fun a ha ↦ hk ⟨a, ha⟩
    rw [embedOp_coord_of_ne K e Φ hne, hout k hne]; exact evalAt_rfX u k

/-- Canonical embedding of `Fin 4` onto `(2 * i.1, …, 2 * i.1 + 3)` in `Fin (2 * n)`. -/
def blockFourEmb {n : ℕ} (i : Fin (n - 1)) : Fin 4 ↪ Fin (2 * n) where
  toFun a := ⟨2 * i.1 + a.1, by have := i.2; have := a.2; omega⟩
  inj' a b h := Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)

/-- Underlying natural-number index of `blockFourEmb i a`. -/
@[simp, grind =] theorem blockFourEmb_val {n : ℕ} (i : Fin (n - 1)) (a : Fin 4) :
    (blockFourEmb i a : ℕ) = 2 * i.1 + a.1 := by rfl

/-- Canonical embedding of `Fin 6` onto `2 * i.1 + 0, …, 2 * i.1 + 5` when `i.1 + 1 = j.1`. -/
def blockSixEmb {n : ℕ} {i j : Fin (n - 1)} (hij : i.1 + 1 = j.1) : Fin 6 ↪ Fin (2 * n) where
  toFun a := ⟨2 * i.1 + a.1, by have := j.2; have := a.2; omega⟩
  inj' a b h := Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)

/-- Underlying natural-number index of `blockSixEmb hij a`. -/
@[simp, grind =] theorem blockSixEmb_val {n : ℕ} {i j : Fin (n - 1)} (hij : i.1 + 1 = j.1)
    (a : Fin 6) : (blockSixEmb hij a : ℕ) = 2 * i.1 + a.1 := by rfl

end BlockMachinery

section Operators

private lemma evalAt_one_ratFun {K L : Type*} [Field K] [Field L] [Algebra K L] {m : ℕ}
    (u : Fin m → L) : EvalAt u (1 : RatFun K m) (1 : L) := by
  simpa using evalAt_scalar (K := K) (L := L) u 1

private noncomputable def sFourNumF (K : Type*) [Field K] : Fin 4 → MvPolynomial (Fin 4) K :=
  let X : Fin 4 → MvPolynomial (Fin 4) K := MvPolynomial.X
  ![-(X 0 * X 2 * X 3), -(1 + X 0 + X 3), -(1 + X 0 + X 3), -(X 0 * X 1 * X 3)]

private noncomputable def sFourDenF (K : Type*) [Field K] : Fin 4 → MvPolynomial (Fin 4) K :=
  let X : Fin 4 → MvPolynomial (Fin 4) K := MvPolynomial.X
  ![1 + X 0 + X 3, X 0, X 3, 1 + X 0 + X 3]

private noncomputable def sFourNumG (K : Type*) [Field K] : Fin 4 → MvPolynomial (Fin 4) K :=
  let X : Fin 4 → MvPolynomial (Fin 4) K := MvPolynomial.X
  ![-X 2, -((X 1 + X 2 + X 1 * X 2) * X 3), -(X 0 * (X 1 + X 2 + X 1 * X 2)), -X 1]

private noncomputable def sFourDenG (K : Type*) [Field K] : Fin 4 → MvPolynomial (Fin 4) K :=
  let X : Fin 4 → MvPolynomial (Fin 4) K := MvPolynomial.X
  ![X 1 + X 2 + X 1 * X 2, 1, 1, X 1 + X 2 + X 1 * X 2]

private noncomputable def sFourCoordF (K : Type*) [Field K] : Fin 4 → RatFun K 4 :=
  let x := rfX K 4
  ![-(x 0 * x 2 * x 3) / (1 + x 0 + x 3), -(1 + x 0 + x 3) / x 0,
    -(1 + x 0 + x 3) / x 3, -(x 0 * x 1 * x 3) / (1 + x 0 + x 3)]

private noncomputable def sFourCoordG (K : Type*) [Field K] : Fin 4 → RatFun K 4 :=
  let x := rfX K 4
  ![-x 2 / (x 1 + x 2 + x 1 * x 2), -((x 1 + x 2 + x 1 * x 2) * x 3),
    -(x 0 * (x 1 + x 2 + x 1 * x 2)), -x 1 / (x 1 + x 2 + x 1 * x 2)]

/-- The four-variable birational crossing operator $S$ on `RatFun K 4`. -/
noncomputable def opSFour (K : Type*) [Field K] : BirationalOp K 4 :=
  let u : Fin 4 → K := fun _ ↦ -1
  have hneg : (-1 : K) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hz0 := rfX_ne_zero K 4 0; have hz1 := rfX_ne_zero K 4 1
  have hz2 := rfX_ne_zero K 4 2; have hz3 := rfX_ne_zero K 4 3
  have hU : 1 + rfX K 4 0 + rfX K 4 3 ≠ 0 :=
    ne_zero_of_evalAt_ne_zero (((evalAt_one_ratFun u).add (evalAt_rfX u 0)).add (evalAt_rfX u 3))
      (by grind)
  have hW : rfX K 4 1 + rfX K 4 2 + rfX K 4 1 * rfX K 4 2 ≠ 0 :=
    ne_zero_of_evalAt_ne_zero
      (((evalAt_rfX u 1).add (evalAt_rfX u 2)).add ((evalAt_rfX u 1).mul (evalAt_rfX u 2)))
      (by grind)
  have hsumG : 1 + sFourCoordG K 0 + sFourCoordG K 3 =
      rfX K 4 1 * rfX K 4 2 / (rfX K 4 1 + rfX K 4 2 + rfX K 4 1 * rfX K 4 2) := by
    dsimp only [sFourCoordG, Matrix.cons_val_zero, Matrix.cons_val]; field_simp (disch := grind)
    ring
  have hsumF : sFourCoordF K 1 + sFourCoordF K 2 + sFourCoordF K 1 * sFourCoordF K 2 =
      (1 + rfX K 4 0 + rfX K 4 3) / (rfX K 4 0 * rfX K 4 3) := by
    dsimp only [sFourCoordF, Matrix.cons_val_one, Matrix.cons_val]; field_simp (disch := grind)
    ring
  BirationalOp.ofInverseFractions (sFourNumF K) (sFourDenF K) (sFourNumG K) (sFourDenG K)
    (fun i h0 ↦ by
      have h1 := congrArg (MvPolynomial.aeval u) h0; fin_cases i <;> simp [sFourDenF, u] at h1)
    (fun i h0 ↦ by
      have h1 := congrArg (MvPolynomial.aeval u) h0; fin_cases i <;> simp [sFourDenG, u] at h1)
    (sFourCoordF K) (sFourCoordG K)
    (fun i ↦ by fin_cases i <;>
      simp [sFourCoordF, sFourNumF, sFourDenF, rfX_def, MvPolynomial.fractionRingX_apply])
    (fun i ↦ by fin_cases i <;>
      simp [sFourCoordG, sFourNumG, sFourDenG, rfX_def, MvPolynomial.fractionRingX_apply])
    (fun i ↦ by
      fin_cases i <;> simp only [sFourDenF, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_add, map_one,
        MvPolynomial.aeval_X, hsumG]
      · exact div_ne_zero (mul_ne_zero hz1 hz2) hW
      · exact div_ne_zero (neg_ne_zero.mpr hz2) hW
      · exact div_ne_zero (neg_ne_zero.mpr hz1) hW
      · exact div_ne_zero (mul_ne_zero hz1 hz2) hW)
    (fun i ↦ by
      fin_cases i <;> simp only [sFourDenG, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_add, map_mul, map_one,
        MvPolynomial.aeval_X, hsumF]
      · exact div_ne_zero hU (mul_ne_zero hz0 hz3)
      · exact one_ne_zero
      · exact one_ne_zero
      · exact div_ne_zero hU (mul_ne_zero hz0 hz3))
    (fun i ↦ by
      fin_cases i <;> simp only [sFourNumF, sFourDenF, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_neg, map_mul, map_add,
        map_one, MvPolynomial.aeval_X, hsumG] <;>
        dsimp only [sFourCoordG, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
        field_simp (disch := grind))
    (fun i ↦ by
      fin_cases i <;> simp only [sFourNumG, sFourDenG, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_neg, map_mul, map_add,
        map_one, MvPolynomial.aeval_X, div_one, hsumF] <;>
        dsimp only [sFourCoordF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
        field_simp (disch := grind))

/-- Explicit coordinate formulas for `opSFour K`. -/
@[simp] theorem opSFour_coord (K : Type*) [Field K] :
    (opSFour K).coord 0 = -(rfX K 4 0 * rfX K 4 2 * rfX K 4 3) / (1 + rfX K 4 0 + rfX K 4 3) ∧
    (opSFour K).coord 1 = -(1 + rfX K 4 0 + rfX K 4 3) / rfX K 4 0 ∧
    (opSFour K).coord 2 = -(1 + rfX K 4 0 + rfX K 4 3) / rfX K 4 3 ∧
    (opSFour K).coord 3 = -(rfX K 4 0 * rfX K 4 1 * rfX K 4 3) / (1 + rfX K 4 0 + rfX K 4 3) :=
  ⟨BirationalOp.ofInverseFractions_coord _ _ _ _ _ _ _ _ _ _ _ _ _ _ 0,
   BirationalOp.ofInverseFractions_coord _ _ _ _ _ _ _ _ _ _ _ _ _ _ 1,
   BirationalOp.ofInverseFractions_coord _ _ _ _ _ _ _ _ _ _ _ _ _ _ 2,
   BirationalOp.ofInverseFractions_coord _ _ _ _ _ _ _ _ _ _ _ _ _ _ 3⟩

/-- Explicit coordinate formulas for `(opSFour K)⁻¹`. -/
@[simp] theorem opSFour_inv_coord (K : Type*) [Field K] :
    (opSFour K)⁻¹.coord 0 = -rfX K 4 2 / (rfX K 4 1 + rfX K 4 2 + rfX K 4 1 * rfX K 4 2) ∧
    (opSFour K)⁻¹.coord 1 = -((rfX K 4 1 + rfX K 4 2 + rfX K 4 1 * rfX K 4 2) * rfX K 4 3) ∧
    (opSFour K)⁻¹.coord 2 = -(rfX K 4 0 * (rfX K 4 1 + rfX K 4 2 + rfX K 4 1 * rfX K 4 2)) ∧
    (opSFour K)⁻¹.coord 3 = -rfX K 4 1 / (rfX K 4 1 + rfX K 4 2 + rfX K 4 1 * rfX K 4 2) :=
  ⟨BirationalOp.ofInverseFractions_inv_coord _ _ _ _ _ _ _ _ _ _ _ _ _ _ 0,
   BirationalOp.ofInverseFractions_inv_coord _ _ _ _ _ _ _ _ _ _ _ _ _ _ 1,
   BirationalOp.ofInverseFractions_inv_coord _ _ _ _ _ _ _ _ _ _ _ _ _ _ 2,
   BirationalOp.ofInverseFractions_inv_coord _ _ _ _ _ _ _ _ _ _ _ _ _ _ 3⟩

/-- Point specialization of `opSFour K` on a regular 4-tuple `u`. -/
theorem mapsPoint_opSFour {K L : Type*} [Field K] [Field L] [Algebra K L]
    {u : Fin 4 → L} (hu0 : u 0 ≠ 0) (hu3 : u 3 ≠ 0) (hden : 1 + u 0 + u 3 ≠ 0) :
    MapsPoint (opSFour K) u
      ![-(u 0 * u 2 * u 3) / (1 + u 0 + u 3), -(1 + u 0 + u 3) / u 0,
        -(1 + u 0 + u 3) / u 3, -(u 0 * u 1 * u 3) / (1 + u 0 + u 3)] := by
  have hev : EvalAt u (1 + rfX K 4 0 + rfX K 4 3) (1 + u 0 + u 3) :=
    ((evalAt_one_ratFun u).add (evalAt_rfX u 0)).add (evalAt_rfX u 3)
  rcases opSFour_coord K with ⟨c0, c1, c2, c3⟩; rw [mapsPoint_def]; intro a; fin_cases a
  · rw [Fin.zero_eta, c0]
    exact ((((evalAt_rfX u 0).mul (evalAt_rfX u 2)).mul (evalAt_rfX u 3)).neg).div hev hden
  · rw [Fin.mk_one, c1]; exact hev.neg.div (evalAt_rfX u 0) hu0
  · change EvalAt u ((opSFour K).coord 2) _; rw [c2]; exact hev.neg.div (evalAt_rfX u 3) hu3
  · change EvalAt u ((opSFour K).coord 3) _; rw [c3]
    exact ((((evalAt_rfX u 0).mul (evalAt_rfX u 1)).mul (evalAt_rfX u 3)).neg).div hev hden

/-- Point specialization of `(opSFour K)⁻¹` on a regular 4-tuple `u`. -/
theorem mapsPoint_opSFour_inv {K L : Type*} [Field K] [Field L] [Algebra K L]
    {u : Fin 4 → L} (hden : u 1 + u 2 + u 1 * u 2 ≠ 0) :
    MapsPoint (opSFour K)⁻¹ u
      ![-u 2 / (u 1 + u 2 + u 1 * u 2), -((u 1 + u 2 + u 1 * u 2) * u 3),
        -(u 0 * (u 1 + u 2 + u 1 * u 2)), -u 1 / (u 1 + u 2 + u 1 * u 2)] := by
  have hev : EvalAt u (rfX K 4 1 + rfX K 4 2 + rfX K 4 1 * rfX K 4 2) (u 1 + u 2 + u 1 * u 2) :=
    ((evalAt_rfX u 1).add (evalAt_rfX u 2)).add ((evalAt_rfX u 1).mul (evalAt_rfX u 2))
  rcases opSFour_inv_coord K with ⟨c0, c1, c2, c3⟩; rw [mapsPoint_def]; intro a; fin_cases a
  · rw [Fin.zero_eta, c0]; exact (evalAt_rfX u 2).neg.div hev hden
  · rw [Fin.mk_one, c1]; exact (hev.mul (evalAt_rfX u 3)).neg
  · change EvalAt u ((opSFour K)⁻¹.coord 2) _; rw [c2]; exact ((evalAt_rfX u 0).mul hev).neg
  · change EvalAt u ((opSFour K)⁻¹.coord 3) _; rw [c3]; exact (evalAt_rfX u 1).neg.div hev hden

private def fourSwapPerm : Equiv.Perm (Fin 4) :=
  ⟨![2, 3, 0, 1], ![2, 3, 0, 1], fun a ↦ by fin_cases a <;> rfl, fun a ↦ by fin_cases a <;> rfl⟩

/-- The four-variable birational involution $T$ swapping `(0, 1) ↔ (2, 3)`. -/
noncomputable def opTFour (K : Type*) [Field K] : BirationalOp K 4 := permOp K fourSwapPerm

/-- Explicit coordinate formulas for `opTFour K`. -/
@[simp] theorem opTFour_coord (K : Type*) [Field K] :
    (opTFour K).coord 0 = rfX K 4 2 ∧ (opTFour K).coord 1 = rfX K 4 3 ∧
    (opTFour K).coord 2 = rfX K 4 0 ∧ (opTFour K).coord 3 = rfX K 4 1 :=
  ⟨permOp_coord K fourSwapPerm 0, permOp_coord K fourSwapPerm 1,
   permOp_coord K fourSwapPerm 2, permOp_coord K fourSwapPerm 3⟩

/-- `opTFour K` is an involution (`opTFour K * opTFour K = 1`). -/
@[simp, grind =] theorem opTFour_mul_self (K : Type*) [Field K] : opTFour K * opTFour K = 1 := by
  rw [opTFour, permOp_mul, show fourSwapPerm * fourSwapPerm = 1 by ext a; fin_cases a <;> rfl,
    permOp_one]

/-- The inverse of `opTFour K` is `opTFour K`. -/
@[simp, grind =] theorem opTFour_inv (K : Type*) [Field K] : (opTFour K)⁻¹ = opTFour K :=
  inv_eq_of_mul_eq_one_right (opTFour_mul_self K)

/-- Point specialization of `opTFour K` on any 4-tuple `u`. -/
theorem mapsPoint_opTFour {K L : Type*} [Field K] [Field L] [Algebra K L] (u : Fin 4 → L) :
    MapsPoint (opTFour K) u ![u 2, u 3, u 0, u 1] :=
  mapsPoint_permOp fourSwapPerm fun a ↦ by fin_cases a <;> rfl

/-- The $2n$-variable birational operator $S_i$ acting as `opSFour K` on coordinates
`(2 * i.1, 2 * i.1 + 1, 2 * i.1 + 2, 2 * i.1 + 3)` and fixing all other coordinates. -/
noncomputable def opS (K : Type*) [Field K] (n : ℕ) (i : Fin (n - 1)) : BirationalOp K (2 * n) :=
  embedOp K (blockFourEmb i) (opSFour K)

/-- Explicit active coordinate formulas for `opS K n i`. -/
@[simp] theorem opS_coord (K : Type*) [Field K] {n : ℕ} (i : Fin (n - 1)) :
    (opS K n i).coord (blockFourEmb i 0) = -(rfX K (2 * n) (blockFourEmb i 0) *
      rfX K (2 * n) (blockFourEmb i 2) * rfX K (2 * n) (blockFourEmb i 3)) /
        (1 + rfX K (2 * n) (blockFourEmb i 0) + rfX K (2 * n) (blockFourEmb i 3)) ∧
    (opS K n i).coord (blockFourEmb i 1) =
      -(1 + rfX K (2 * n) (blockFourEmb i 0) + rfX K (2 * n) (blockFourEmb i 3)) /
        rfX K (2 * n) (blockFourEmb i 0) ∧
    (opS K n i).coord (blockFourEmb i 2) =
      -(1 + rfX K (2 * n) (blockFourEmb i 0) + rfX K (2 * n) (blockFourEmb i 3)) /
        rfX K (2 * n) (blockFourEmb i 3) ∧
    (opS K n i).coord (blockFourEmb i 3) = -(rfX K (2 * n) (blockFourEmb i 0) *
      rfX K (2 * n) (blockFourEmb i 1) * rfX K (2 * n) (blockFourEmb i 3)) /
        (1 + rfX K (2 * n) (blockFourEmb i 0) + rfX K (2 * n) (blockFourEmb i 3)) := by
  rcases opSFour_coord K with ⟨c0, c1, c2, c3⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [opS, embedOp_coord_apply, c0, c1, c2, c3, blockRatHom_rfX]

/-- Inactive coordinates of `opS K n i` outside `[2 * i.1, 2 * i.1 + 3]` are fixed. -/
theorem opS_coord_of_other (K : Type*) [Field K] {n : ℕ} (i : Fin (n - 1)) {k : Fin (2 * n)}
    (hk : k.1 < 2 * i.1 ∨ 2 * i.1 + 3 < k.1) : (opS K n i).coord k = rfX K (2 * n) k :=
  embedOp_coord_of_ne K (blockFourEmb i) (opSFour K) fun a ha ↦ by
    have hv := congrArg Fin.val ha; rw [blockFourEmb_val] at hv; have := a.2; omega

/-- Explicit active coordinate formulas for `(opS K n i)⁻¹`. -/
@[simp] theorem opS_inv_coord (K : Type*) [Field K] {n : ℕ} (i : Fin (n - 1)) :
    (opS K n i)⁻¹.coord (blockFourEmb i 0) = -rfX K (2 * n) (blockFourEmb i 2) /
      (rfX K (2 * n) (blockFourEmb i 1) + rfX K (2 * n) (blockFourEmb i 2) +
        rfX K (2 * n) (blockFourEmb i 1) * rfX K (2 * n) (blockFourEmb i 2)) ∧
    (opS K n i)⁻¹.coord (blockFourEmb i 1) = -((rfX K (2 * n) (blockFourEmb i 1) +
      rfX K (2 * n) (blockFourEmb i 2) + rfX K (2 * n) (blockFourEmb i 1) *
        rfX K (2 * n) (blockFourEmb i 2)) * rfX K (2 * n) (blockFourEmb i 3)) ∧
    (opS K n i)⁻¹.coord (blockFourEmb i 2) = -(rfX K (2 * n) (blockFourEmb i 0) *
      (rfX K (2 * n) (blockFourEmb i 1) + rfX K (2 * n) (blockFourEmb i 2) +
        rfX K (2 * n) (blockFourEmb i 1) * rfX K (2 * n) (blockFourEmb i 2))) ∧
    (opS K n i)⁻¹.coord (blockFourEmb i 3) = -rfX K (2 * n) (blockFourEmb i 1) /
      (rfX K (2 * n) (blockFourEmb i 1) + rfX K (2 * n) (blockFourEmb i 2) +
        rfX K (2 * n) (blockFourEmb i 1) * rfX K (2 * n) (blockFourEmb i 2)) := by
  rcases opSFour_inv_coord K with ⟨c0, c1, c2, c3⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [opS, embedOp_inv, embedOp_coord_apply, c0, c1, c2, c3, blockRatHom_rfX]

/-- Inactive coordinates of `(opS K n i)⁻¹` outside `[2 * i.1, 2 * i.1 + 3]` are fixed. -/
theorem opS_inv_coord_of_other (K : Type*) [Field K] {n : ℕ} (i : Fin (n - 1)) {k : Fin (2 * n)}
    (hk : k.1 < 2 * i.1 ∨ 2 * i.1 + 3 < k.1) : (opS K n i)⁻¹.coord k = rfX K (2 * n) k := by
  rw [opS, embedOp_inv]
  exact embedOp_coord_of_ne K (blockFourEmb i) (opSFour K)⁻¹ fun a ha ↦ by
    have hv := congrArg Fin.val ha; rw [blockFourEmb_val] at hv; have := a.2; omega

/-- Point specialization step lemma for `opS K n i` on `2 * n`-tuples. -/
theorem mapsPoint_opS {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    (i : Fin (n - 1)) {u v : Fin (2 * n) → L}
    (hu0 : u (blockFourEmb i 0) ≠ 0) (hu3 : u (blockFourEmb i 3) ≠ 0)
    (hden : 1 + u (blockFourEmb i 0) + u (blockFourEmb i 3) ≠ 0)
    (hv0 : v (blockFourEmb i 0) = -(u (blockFourEmb i 0) * u (blockFourEmb i 2) *
      u (blockFourEmb i 3)) / (1 + u (blockFourEmb i 0) + u (blockFourEmb i 3)))
    (hv1 : v (blockFourEmb i 1) =
      -(1 + u (blockFourEmb i 0) + u (blockFourEmb i 3)) / u (blockFourEmb i 0))
    (hv2 : v (blockFourEmb i 2) =
      -(1 + u (blockFourEmb i 0) + u (blockFourEmb i 3)) / u (blockFourEmb i 3))
    (hv3 : v (blockFourEmb i 3) = -(u (blockFourEmb i 0) * u (blockFourEmb i 1) *
      u (blockFourEmb i 3)) / (1 + u (blockFourEmb i 0) + u (blockFourEmb i 3)))
    (hvo : ∀ k : Fin (2 * n), k.1 < 2 * i.1 ∨ 2 * i.1 + 3 < k.1 → v k = u k) :
    MapsPoint (opS K n i) u v := by
  refine mapsPoint_embedOp (blockFourEmb i) (mapsPoint_opSFour (K := K) hu0 hu3 hden)
    (fun a ↦ by fin_cases a <;> assumption) (fun k hk ↦ hvo k ?_)
  by_contra hmid
  exact hk ⟨k.1 - 2 * i.1, by omega⟩ (Fin.ext (by rw [blockFourEmb_val]; dsimp; omega))

/-- Point specialization step lemma for `(opS K n i)⁻¹` on `2 * n`-tuples. -/
theorem mapsPoint_opS_inv {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    (i : Fin (n - 1)) {u v : Fin (2 * n) → L}
    (hden : u (blockFourEmb i 1) + u (blockFourEmb i 2) +
      u (blockFourEmb i 1) * u (blockFourEmb i 2) ≠ 0)
    (hv0 : v (blockFourEmb i 0) = -u (blockFourEmb i 2) /
      (u (blockFourEmb i 1) + u (blockFourEmb i 2) + u (blockFourEmb i 1) * u (blockFourEmb i 2)))
    (hv1 : v (blockFourEmb i 1) = -((u (blockFourEmb i 1) + u (blockFourEmb i 2) +
      u (blockFourEmb i 1) * u (blockFourEmb i 2)) * u (blockFourEmb i 3)))
    (hv2 : v (blockFourEmb i 2) = -(u (blockFourEmb i 0) * (u (blockFourEmb i 1) +
      u (blockFourEmb i 2) + u (blockFourEmb i 1) * u (blockFourEmb i 2))))
    (hv3 : v (blockFourEmb i 3) = -u (blockFourEmb i 1) /
      (u (blockFourEmb i 1) + u (blockFourEmb i 2) + u (blockFourEmb i 1) * u (blockFourEmb i 2)))
    (hvo : ∀ k : Fin (2 * n), k.1 < 2 * i.1 ∨ 2 * i.1 + 3 < k.1 → v k = u k) :
    MapsPoint (opS K n i)⁻¹ u v := by
  rw [opS, embedOp_inv]
  refine mapsPoint_embedOp (blockFourEmb i) (mapsPoint_opSFour_inv (K := K) hden)
    (fun a ↦ by fin_cases a <;> assumption) (fun k hk ↦ hvo k ?_)
  by_contra hmid
  exact hk ⟨k.1 - 2 * i.1, by omega⟩ (Fin.ext (by rw [blockFourEmb_val]; dsimp; omega))

private def tSwapFun {n : ℕ} (i : Fin (n - 1)) (k : Fin (2 * n)) : Fin (2 * n) :=
  if k.1 = 2 * i.1 then ⟨2 * i.1 + 2, by have := i.2; omega⟩
  else if k.1 = 2 * i.1 + 1 then ⟨2 * i.1 + 3, by have := i.2; omega⟩
  else if k.1 = 2 * i.1 + 2 then ⟨2 * i.1, by have := i.2; omega⟩
  else if k.1 = 2 * i.1 + 3 then ⟨2 * i.1 + 1, by have := i.2; omega⟩ else k

private lemma tSwapFun_val {n : ℕ} (i : Fin (n - 1)) (k : Fin (2 * n)) :
    (tSwapFun i k : ℕ) =
      if k.1 = 2 * i.1 then 2 * i.1 + 2 else if k.1 = 2 * i.1 + 1 then 2 * i.1 + 3
      else if k.1 = 2 * i.1 + 2 then 2 * i.1 else if k.1 = 2 * i.1 + 3 then 2 * i.1 + 1 else k.1 :=
  by dsimp only [tSwapFun]; split_ifs <;> rfl

private lemma tSwapFun_block0 {n : ℕ} (i : Fin (n - 1)) :
    tSwapFun i (blockFourEmb i 0) = blockFourEmb i 2 :=
  Fin.ext (by rw [tSwapFun_val]; simp [blockFourEmb_val])

private lemma tSwapFun_block1 {n : ℕ} (i : Fin (n - 1)) :
    tSwapFun i (blockFourEmb i 1) = blockFourEmb i 3 :=
  Fin.ext (by rw [tSwapFun_val]; simp [blockFourEmb_val])

private lemma tSwapFun_block2 {n : ℕ} (i : Fin (n - 1)) :
    tSwapFun i (blockFourEmb i 2) = blockFourEmb i 0 :=
  Fin.ext (by rw [tSwapFun_val]; simp [blockFourEmb_val])

private lemma tSwapFun_block3 {n : ℕ} (i : Fin (n - 1)) :
    tSwapFun i (blockFourEmb i 3) = blockFourEmb i 1 :=
  Fin.ext (by rw [tSwapFun_val]; simp [blockFourEmb_val])

private lemma tSwapFun_of_other {n : ℕ} (i : Fin (n - 1)) {k : Fin (2 * n)}
    (hk : k.1 < 2 * i.1 ∨ 2 * i.1 + 3 < k.1) : tSwapFun i k = k :=
  Fin.ext (by rw [tSwapFun_val]; split_ifs <;> omega)

private lemma tSwapFun_cases {n : ℕ} (i : Fin (n - 1)) (k : Fin (2 * n)) :
    k = blockFourEmb i 0 ∨ k = blockFourEmb i 1 ∨ k = blockFourEmb i 2 ∨
      k = blockFourEmb i 3 ∨ (k.1 < 2 * i.1 ∨ 2 * i.1 + 3 < k.1) := by
  by_cases h0 : k.1 = 2 * i.1
  · left; exact Fin.ext (by simpa using h0)
  by_cases h1 : k.1 = 2 * i.1 + 1
  · right; left; exact Fin.ext (by simpa using h1)
  by_cases h2 : k.1 = 2 * i.1 + 2
  · right; right; left; exact Fin.ext (by simpa using h2)
  by_cases h3 : k.1 = 2 * i.1 + 3
  · right; right; right; left; exact Fin.ext (by simpa using h3)
  right; right; right; right; omega

private lemma tSwapFun_involutive {n : ℕ} (i : Fin (n - 1)) (k : Fin (2 * n)) :
    tSwapFun i (tSwapFun i k) = k := by
  rcases tSwapFun_cases i k with rfl | rfl | rfl | rfl | hk
  · rw [tSwapFun_block0, tSwapFun_block2]
  · rw [tSwapFun_block1, tSwapFun_block3]
  · rw [tSwapFun_block2, tSwapFun_block0]
  · rw [tSwapFun_block3, tSwapFun_block1]
  · rw [tSwapFun_of_other i hk, tSwapFun_of_other i hk]

private def blockSwapPerm {n : ℕ} (i : Fin (n - 1)) : Equiv.Perm (Fin (2 * n)) :=
  ⟨tSwapFun i, tSwapFun i, tSwapFun_involutive i, tSwapFun_involutive i⟩

/-- The $2n$-variable birational swap operator $T_i$ exchanging
`2 * i.1 ↔ 2 * i.1 + 2` and `2 * i.1 + 1 ↔ 2 * i.1 + 3` while fixing all other coordinates. -/
noncomputable def opT (K : Type*) [Field K] (n : ℕ) (i : Fin (n - 1)) : BirationalOp K (2 * n) :=
  permOp K (blockSwapPerm i)

/-- Explicit active coordinate formulas for `opT K n i`. -/
@[simp] theorem opT_coord (K : Type*) [Field K] {n : ℕ} (i : Fin (n - 1)) :
    (opT K n i).coord (blockFourEmb i 0) = rfX K (2 * n) (blockFourEmb i 2) ∧
    (opT K n i).coord (blockFourEmb i 1) = rfX K (2 * n) (blockFourEmb i 3) ∧
    (opT K n i).coord (blockFourEmb i 2) = rfX K (2 * n) (blockFourEmb i 0) ∧
    (opT K n i).coord (blockFourEmb i 3) = rfX K (2 * n) (blockFourEmb i 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (rw [opT, permOp_coord]; change rfX K (2 * n) (tSwapFun i _) = _)
  · rw [tSwapFun_block0]
  · rw [tSwapFun_block1]
  · rw [tSwapFun_block2]
  · rw [tSwapFun_block3]

/-- Inactive coordinates of `opT K n i` outside `[2 * i.1, 2 * i.1 + 3]` are fixed. -/
theorem opT_coord_of_other (K : Type*) [Field K] {n : ℕ} (i : Fin (n - 1)) {k : Fin (2 * n)}
    (hk : k.1 < 2 * i.1 ∨ 2 * i.1 + 3 < k.1) : (opT K n i).coord k = rfX K (2 * n) k := by
  rw [opT, permOp_coord]; change rfX K (2 * n) (tSwapFun i k) = _; rw [tSwapFun_of_other i hk]

/-- Point specialization step lemma for `opT K n i` on `2 * n`-tuples. -/
theorem mapsPoint_opT {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    (i : Fin (n - 1)) {u v : Fin (2 * n) → L}
    (hv0 : v (blockFourEmb i 0) = u (blockFourEmb i 2))
    (hv1 : v (blockFourEmb i 1) = u (blockFourEmb i 3))
    (hv2 : v (blockFourEmb i 2) = u (blockFourEmb i 0))
    (hv3 : v (blockFourEmb i 3) = u (blockFourEmb i 1))
    (hvo : ∀ k : Fin (2 * n), k.1 < 2 * i.1 ∨ 2 * i.1 + 3 < k.1 → v k = u k) :
    MapsPoint (opT K n i) u v :=
  mapsPoint_permOp (blockSwapPerm i) fun k ↦ by
    change v k = u (tSwapFun i k)
    rcases tSwapFun_cases i k with rfl | rfl | rfl | rfl | hk
    · rw [tSwapFun_block0, hv0]
    · rw [tSwapFun_block1, hv1]
    · rw [tSwapFun_block2, hv2]
    · rw [tSwapFun_block3, hv3]
    · rw [tSwapFun_of_other i hk, hvo k hk]

end Operators

section RepresentationAndRegularity

private lemma six_denom_ne_zero (K : Type*) [Field K] :
    (1 + rfX K 6 0 + rfX K 6 3 ≠ 0) ∧ (1 + rfX K 6 2 + rfX K 6 5 ≠ 0) ∧
    (1 + rfX K 6 0 - rfX K 6 3 * rfX K 6 5 ≠ 0) ∧ (1 - rfX K 6 0 * rfX K 6 2 + rfX K 6 5 ≠ 0) := by
  let u : Fin 6 → K := fun _ ↦ -1
  have _ : (-1 : K) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  exact ⟨ne_zero_of_evalAt_ne_zero
      (((evalAt_one_ratFun u).add (evalAt_rfX u 0)).add (evalAt_rfX u 3)) (by grind),
    ne_zero_of_evalAt_ne_zero
      (((evalAt_one_ratFun u).add (evalAt_rfX u 2)).add (evalAt_rfX u 5)) (by grind),
    ne_zero_of_evalAt_ne_zero
      (((evalAt_one_ratFun u).add (evalAt_rfX u 0)).sub ((evalAt_rfX u 3).mul (evalAt_rfX u 5)))
      (by grind),
    ne_zero_of_evalAt_ne_zero
      (((evalAt_one_ratFun u).sub ((evalAt_rfX u 0).mul (evalAt_rfX u 2))).add (evalAt_rfX u 5))
      (by grind)⟩

private lemma opS3_0_coord (K : Type*) [Field K] :
    let x := rfX K 6
    (opS K 3 0).coord 0 = -(x 0 * x 2 * x 3) / (1 + x 0 + x 3) ∧
    (opS K 3 0).coord 1 = -(1 + x 0 + x 3) / x 0 ∧
    (opS K 3 0).coord 2 = -(1 + x 0 + x 3) / x 3 ∧
    (opS K 3 0).coord 3 = -(x 0 * x 1 * x 3) / (1 + x 0 + x 3) ∧
    (opS K 3 0).coord 4 = x 4 ∧ (opS K 3 0).coord 5 = x 5 :=
  let ⟨c0, c1, c2, c3⟩ := opS_coord K (n := 3) 0
  ⟨c0, c1, c2, c3, opS_coord_of_other K 0 (by decide), opS_coord_of_other K 0 (by decide)⟩

private lemma opS3_1_coord (K : Type*) [Field K] :
    let x := rfX K 6
    (opS K 3 1).coord 0 = x 0 ∧ (opS K 3 1).coord 1 = x 1 ∧
    (opS K 3 1).coord 2 = -(x 2 * x 4 * x 5) / (1 + x 2 + x 5) ∧
    (opS K 3 1).coord 3 = -(1 + x 2 + x 5) / x 2 ∧
    (opS K 3 1).coord 4 = -(1 + x 2 + x 5) / x 5 ∧
    (opS K 3 1).coord 5 = -(x 2 * x 3 * x 5) / (1 + x 2 + x 5) :=
  let ⟨c2, c3, c4, c5⟩ := opS_coord K (n := 3) 1
  ⟨opS_coord_of_other K 1 (by decide), opS_coord_of_other K 1 (by decide), c2, c3, c4, c5⟩

private lemma opS3_1_mul_0_coord (K : Type*) [Field K] :
    let x := rfX K 6
    (opS K 3 1 * opS K 3 0).coord 0 = -(x 0 * x 2 * x 3) / (1 + x 0 + x 3) ∧
    (opS K 3 1 * opS K 3 0).coord 1 = -(1 + x 0 + x 3) / x 0 ∧
    (opS K 3 1 * opS K 3 0).coord 2 = -((1 + x 0 + x 3) * x 4 * x 5) / (1 + x 0 - x 3 * x 5) ∧
    (opS K 3 1 * opS K 3 0).coord 3 = -(1 + x 0 - x 3 * x 5) / (1 + x 0 + x 3) ∧
    (opS K 3 1 * opS K 3 0).coord 4 = (1 + x 0 - x 3 * x 5) / (x 3 * x 5) ∧
    (opS K 3 1 * opS K 3 0).coord 5 = x 0 * x 1 * x 3 * x 5 / (1 + x 0 - x 3 * x 5) := by
  rcases opS3_0_coord K with ⟨h00, h01, h02, h03, h04, h05⟩
  rcases opS3_1_coord K with ⟨h10, h11, h12, h13, h14, h15⟩
  rcases six_denom_ne_zero K with ⟨h103, _, hA, _⟩
  have hx3 := rfX_ne_zero K 6 3; have hx5 := rfX_ne_zero K 6 5
  have hsub : 1 + (opS K 3 0).coord 2 + (opS K 3 0).coord 5 =
      -(1 + rfX K 6 0 - rfX K 6 3 * rfX K 6 5) / rfX K 6 3 := by
    rw [h02, h05]; field_simp (disch := grind); ring
  refine ⟨by rw [BirationalOp.coord_mul, h10, ← BirationalOp.coord_def, h00],
    by rw [BirationalOp.coord_mul, h11, ← BirationalOp.coord_def, h01], ?_, ?_, ?_, ?_⟩
  · rw [BirationalOp.coord_mul, h12]; simp only [map_div₀, map_neg, map_mul, map_add, map_one,
      ← BirationalOp.coord_def]; rw [hsub, h02, h04, h05]; field_simp (disch := grind)
  · rw [BirationalOp.coord_mul, h13]; simp only [map_div₀, map_neg, map_add, map_one,
      ← BirationalOp.coord_def]; rw [hsub, h02]; field_simp (disch := grind)
  · rw [BirationalOp.coord_mul, h14]; simp only [map_div₀, map_neg, map_add, map_one,
      ← BirationalOp.coord_def]; rw [hsub, h05]; field_simp (disch := grind)
  · rw [BirationalOp.coord_mul, h15]; simp only [map_div₀, map_neg, map_mul, map_add, map_one,
      ← BirationalOp.coord_def]; rw [hsub, h02, h03, h05]; field_simp (disch := grind)

private lemma opS3_0_mul_1_coord (K : Type*) [Field K] :
    let x := rfX K 6
    (opS K 3 0 * opS K 3 1).coord 0 = x 0 * x 2 * x 4 * x 5 / (1 - x 0 * x 2 + x 5) ∧
    (opS K 3 0 * opS K 3 1).coord 1 = (1 - x 0 * x 2 + x 5) / (x 0 * x 2) ∧
    (opS K 3 0 * opS K 3 1).coord 2 = -(1 - x 0 * x 2 + x 5) / (1 + x 2 + x 5) ∧
    (opS K 3 0 * opS K 3 1).coord 3 = -(x 0 * x 1 * (1 + x 2 + x 5)) / (1 - x 0 * x 2 + x 5) ∧
    (opS K 3 0 * opS K 3 1).coord 4 = -(1 + x 2 + x 5) / x 5 ∧
    (opS K 3 0 * opS K 3 1).coord 5 = -(x 2 * x 3 * x 5) / (1 + x 2 + x 5) := by
  rcases opS3_0_coord K with ⟨h00, h01, h02, h03, h04, h05⟩
  rcases opS3_1_coord K with ⟨h10, h11, h12, h13, h14, h15⟩
  rcases six_denom_ne_zero K with ⟨_, h125, _, hB⟩
  have hx0 := rfX_ne_zero K 6 0; have hx2 := rfX_ne_zero K 6 2
  have hsub : 1 + (opS K 3 1).coord 0 + (opS K 3 1).coord 3 =
      -(1 - rfX K 6 0 * rfX K 6 2 + rfX K 6 5) / rfX K 6 2 := by
    rw [h10, h13]; field_simp (disch := grind); ring
  refine ⟨?_, ?_, ?_, ?_,
    by rw [BirationalOp.coord_mul, h04, ← BirationalOp.coord_def, h14],
    by rw [BirationalOp.coord_mul, h05, ← BirationalOp.coord_def, h15]⟩
  · rw [BirationalOp.coord_mul, h00]; simp only [map_div₀, map_neg, map_mul, map_add, map_one,
      ← BirationalOp.coord_def]; rw [hsub, h10, h12, h13]; field_simp (disch := grind)
  · rw [BirationalOp.coord_mul, h01]; simp only [map_div₀, map_neg, map_add, map_one,
      ← BirationalOp.coord_def]; rw [hsub, h10]; field_simp (disch := grind)
  · rw [BirationalOp.coord_mul, h02]; simp only [map_div₀, map_neg, map_add, map_one,
      ← BirationalOp.coord_def]; rw [hsub, h13]; field_simp (disch := grind)
  · rw [BirationalOp.coord_mul, h03]; simp only [map_div₀, map_neg, map_mul, map_add, map_one,
      ← BirationalOp.coord_def]; rw [hsub, h10, h11, h13]; field_simp (disch := grind)

private lemma opS3_braid (K : Type*) [Field K] :
    opS K 3 0 * opS K 3 1 * opS K 3 0 = opS K 3 1 * opS K 3 0 * opS K 3 1 := by
  rcases opS3_0_coord K with ⟨h00, h01, h02, h03, h04, h05⟩
  rcases opS3_1_coord K with ⟨h10, h11, h12, h13, h14, h15⟩
  rcases opS3_1_mul_0_coord K with ⟨p0, p1, p2, p3, p4, p5⟩
  rcases opS3_0_mul_1_coord K with ⟨q0, q1, q2, q3, q4, q5⟩
  rcases six_denom_ne_zero K with ⟨h103, h125, hA, hB⟩
  have hx0 := rfX_ne_zero K 6 0; have hx2 := rfX_ne_zero K 6 2
  have hx3 := rfX_ne_zero K 6 3; have hx5 := rfX_ne_zero K 6 5
  have hL : 1 + (opS K 3 1 * opS K 3 0).coord 0 + (opS K 3 1 * opS K 3 0).coord 3 =
      rfX K 6 3 * (1 - rfX K 6 0 * rfX K 6 2 + rfX K 6 5) / (1 + rfX K 6 0 + rfX K 6 3) := by
    rw [p0, p3]; field_simp [hx0, hx2, hx3, h103]; ring
  have hR : 1 + (opS K 3 0 * opS K 3 1).coord 2 + (opS K 3 0 * opS K 3 1).coord 5 =
      rfX K 6 2 * (1 + rfX K 6 0 - rfX K 6 3 * rfX K 6 5) / (1 + rfX K 6 2 + rfX K 6 5) := by
    rw [q2, q5]; field_simp [hx2, hx3, hx5, h125]; ring
  rw [mul_assoc, mul_assoc]; ext k; fin_cases k
  · rw [Fin.zero_eta, BirationalOp.coord_mul, h00, BirationalOp.coord_mul, h10]
    simp only [map_div₀, map_neg, map_mul, map_add, map_one, ← BirationalOp.coord_def]
    rw [hL, p0, p2, p3, q0]; field_simp [hx0, hx2, hx3, hx5, h103, hA, hB]
  · rw [Fin.mk_one, BirationalOp.coord_mul, h01, BirationalOp.coord_mul, h11]
    simp only [map_div₀, map_neg, map_add, map_one, ← BirationalOp.coord_def]
    rw [hL, p0, q1]; field_simp [hx0, hx2, hx3, h103]
  · change (opS K 3 0 * _).coord 2 = (opS K 3 1 * _).coord 2
    rw [BirationalOp.coord_mul, h02, BirationalOp.coord_mul, h12]
    simp only [map_div₀, map_neg, map_mul, map_add, map_one, ← BirationalOp.coord_def]
    rw [hL, hR, p3, q2, q4, q5]; field_simp [hx0, hx2, hx3, hx5, h103, h125, hA, hB]
  · change (opS K 3 0 * _).coord 3 = (opS K 3 1 * _).coord 3
    rw [BirationalOp.coord_mul, h03, BirationalOp.coord_mul, h13]
    simp only [map_div₀, map_neg, map_mul, map_add, map_one, ← BirationalOp.coord_def]
    rw [hL, hR, p0, p1, p3, q2]; field_simp [hx0, hx2, hx3, hx5, h103, h125, hA, hB]
  · change (opS K 3 0 * _).coord 4 = (opS K 3 1 * _).coord 4
    rw [BirationalOp.coord_mul, h04, BirationalOp.coord_mul, h14]
    simp only [map_div₀, map_neg, map_add, map_one, ← BirationalOp.coord_def]
    rw [hR, p4, q5]; field_simp [hx2, hx3, hx5, h125]
  · change (opS K 3 0 * _).coord 5 = (opS K 3 1 * _).coord 5
    rw [BirationalOp.coord_mul, h05, BirationalOp.coord_mul, h15]
    simp only [map_div₀, map_neg, map_mul, map_add, map_one, ← BirationalOp.coord_def]
    rw [hR, p5, q2, q3, q5]; field_simp [hx0, hx2, hx3, hx5, h103, h125, hA, hB]

private lemma opS_eq_embedOp_six (K : Type*) [Field K] {n : ℕ} {i j : Fin (n - 1)}
    (hij : i.1 + 1 = j.1) :
    embedOp K (blockSixEmb hij) (opS K 3 0) = opS K n i ∧
    embedOp K (blockSixEmb hij) (opS K 3 1) = opS K n j := by
  have h0 : (blockFourEmb (0 : Fin (3 - 1))).trans (blockSixEmb hij) = blockFourEmb i := by
    ext a; simp only [Function.Embedding.trans_apply]
    change 2 * i.1 + (2 * 0 + a.1) = 2 * i.1 + a.1; omega
  have h1 : (blockFourEmb (1 : Fin (3 - 1))).trans (blockSixEmb hij) = blockFourEmb j := by
    ext a; simp only [Function.Embedding.trans_apply]
    change 2 * i.1 + (2 * 1 + a.1) = 2 * j.1 + a.1; omega
  exact ⟨by rw [opS, ← embedOp_trans, h0, ← opS], by rw [opS, ← embedOp_trans, h1, ← opS]⟩

/-- Explicit 6-coordinate formulas for `opS K n j * opS K n i` when `i.1 + 1 = j.1`. -/
theorem opS_adj_mul_opS_coord (K : Type*) [Field K] {n : ℕ} {i j : Fin (n - 1)}
    (hij : i.1 + 1 = j.1) :
    let z := fun a : Fin 6 ↦ rfX K (2 * n) (blockSixEmb hij a)
    (opS K n j * opS K n i).coord (blockSixEmb hij 0) = -(z 0 * z 2 * z 3) / (1 + z 0 + z 3) ∧
    (opS K n j * opS K n i).coord (blockSixEmb hij 1) = -(1 + z 0 + z 3) / z 0 ∧
    (opS K n j * opS K n i).coord (blockSixEmb hij 2) =
      -((1 + z 0 + z 3) * z 4 * z 5) / (1 + z 0 - z 3 * z 5) ∧
    (opS K n j * opS K n i).coord (blockSixEmb hij 3) = -(1 + z 0 - z 3 * z 5) / (1 + z 0 + z 3) ∧
    (opS K n j * opS K n i).coord (blockSixEmb hij 4) = (1 + z 0 - z 3 * z 5) / (z 3 * z 5) ∧
    (opS K n j * opS K n i).coord (blockSixEmb hij 5) =
      z 0 * z 1 * z 3 * z 5 / (1 + z 0 - z 3 * z 5) ∧
    (∀ k : Fin (2 * n), k.1 < 2 * i.1 ∨ 2 * i.1 + 5 < k.1 →
      (opS K n j * opS K n i).coord k = rfX K (2 * n) k) := by
  rcases opS_eq_embedOp_six K hij with ⟨e0, e1⟩
  rcases opS3_1_mul_0_coord K with ⟨p0, p1, p2, p3, p4, p5⟩
  rw [← e0, ← e1, ← embedOp_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun k hk ↦ embedOp_coord_of_ne K _ _ fun a ha ↦ by
    have hv := congrArg Fin.val ha; rw [blockSixEmb_val] at hv; have := a.2; omega⟩ <;>
    simp [embedOp_coord_apply, p0, p1, p2, p3, p4, p5, blockRatHom_rfX]

/-- Explicit 6-coordinate formulas for `opS K n i * opS K n j` when `i.1 + 1 = j.1`. -/
theorem opS_mul_opS_adj_coord (K : Type*) [Field K] {n : ℕ} {i j : Fin (n - 1)}
    (hij : i.1 + 1 = j.1) :
    let z := fun a : Fin 6 ↦ rfX K (2 * n) (blockSixEmb hij a)
    (opS K n i * opS K n j).coord (blockSixEmb hij 0) =
      z 0 * z 2 * z 4 * z 5 / (1 - z 0 * z 2 + z 5) ∧
    (opS K n i * opS K n j).coord (blockSixEmb hij 1) = (1 - z 0 * z 2 + z 5) / (z 0 * z 2) ∧
    (opS K n i * opS K n j).coord (blockSixEmb hij 2) = -(1 - z 0 * z 2 + z 5) / (1 + z 2 + z 5) ∧
    (opS K n i * opS K n j).coord (blockSixEmb hij 3) =
      -(z 0 * z 1 * (1 + z 2 + z 5)) / (1 - z 0 * z 2 + z 5) ∧
    (opS K n i * opS K n j).coord (blockSixEmb hij 4) = -(1 + z 2 + z 5) / z 5 ∧
    (opS K n i * opS K n j).coord (blockSixEmb hij 5) = -(z 2 * z 3 * z 5) / (1 + z 2 + z 5) ∧
    (∀ k : Fin (2 * n), k.1 < 2 * i.1 ∨ 2 * i.1 + 5 < k.1 →
      (opS K n i * opS K n j).coord k = rfX K (2 * n) k) := by
  rcases opS_eq_embedOp_six K hij with ⟨e0, e1⟩
  rcases opS3_0_mul_1_coord K with ⟨q0, q1, q2, q3, q4, q5⟩
  rw [← e0, ← e1, ← embedOp_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun k hk ↦ embedOp_coord_of_ne K _ _ fun a ha ↦ by
    have hv := congrArg Fin.val ha; rw [blockSixEmb_val] at hv; have := a.2; omega⟩ <;>
    simp [embedOp_coord_apply, q0, q1, q2, q3, q4, q5, blockRatHom_rfX]

/-- Adjacent braid relation $S_i S_{i+1} S_i = S_{i+1} S_i S_{i+1}$ when `i.1 + 1 = j.1`. -/
theorem opS_braid (K : Type*) [Field K] {n : ℕ} {i j : Fin (n - 1)} (hij : i.1 + 1 = j.1) :
    opS K n i * opS K n j * opS K n i = opS K n j * opS K n i * opS K n j := by
  rcases opS_eq_embedOp_six K hij with ⟨e0, e1⟩
  rw [← e0, ← e1, ← embedOp_mul, ← embedOp_mul, opS3_braid, embedOp_mul, embedOp_mul]

/-- Far-commutation relation $S_i S_j = S_j S_i$ when `i.1 + 1 < j.1`. -/
theorem opS_comm (K : Type*) [Field K] {n : ℕ} {i j : Fin (n - 1)} (hij : i.1 + 1 < j.1) :
    opS K n i * opS K n j = opS K n j * opS K n i :=
  embedOp_comm_of_disjoint K _ _ (fun a b h ↦ by
    have hv := congrArg Fin.val h; rw [blockFourEmb_val, blockFourEmb_val] at hv
    have := a.2; have := b.2; omega) _ _

/-- Adjacent braid relation $T_i T_{i+1} T_i = T_{i+1} T_i T_{i+1}$ when `i.1 + 1 = j.1`. -/
theorem opT_braid (K : Type*) [Field K] {n : ℕ} {i j : Fin (n - 1)} (hij : i.1 + 1 = j.1) :
    opT K n i * opT K n j * opT K n i = opT K n j * opT K n i * opT K n j := by
  have he2 : blockFourEmb i 2 = blockFourEmb j 0 := Fin.ext (by simp; omega)
  have he3 : blockFourEmb i 3 = blockFourEmb j 1 := Fin.ext (by simp; omega)
  have hlt0 : (blockFourEmb i 0 : ℕ) < 2 * j.1 := by simp; omega
  have hlt1 : (blockFourEmb i 1 : ℕ) < 2 * j.1 := by simp; omega
  have hgt2 : 2 * i.1 + 3 < (blockFourEmb j 2 : ℕ) := by simp; omega
  have hgt3 : 2 * i.1 + 3 < (blockFourEmb j 3 : ℕ) := by simp; omega
  simp only [opT, permOp_mul]; congr 1; ext k
  change (tSwapFun i (tSwapFun j (tSwapFun i k)) : ℕ) =
    (tSwapFun j (tSwapFun i (tSwapFun j k)) : ℕ)
  apply congrArg Fin.val
  rcases tSwapFun_cases i k with rfl | rfl | rfl | rfl | hki
  · rw [tSwapFun_block0, he2, tSwapFun_block0, tSwapFun_of_other i (Or.inr hgt2),
      tSwapFun_of_other j (Or.inl hlt0), tSwapFun_block0, he2, tSwapFun_block0]
  · rw [tSwapFun_block1, he3, tSwapFun_block1, tSwapFun_of_other i (Or.inr hgt3),
      tSwapFun_of_other j (Or.inl hlt1), tSwapFun_block1, he3, tSwapFun_block1]
  · rw [tSwapFun_block2, tSwapFun_of_other j (Or.inl hlt0), tSwapFun_block0, he2,
      tSwapFun_block0, tSwapFun_of_other i (Or.inr hgt2), tSwapFun_block2, ← he2]
  · rw [tSwapFun_block3, tSwapFun_of_other j (Or.inl hlt1), tSwapFun_block1, he3,
      tSwapFun_block1, tSwapFun_of_other i (Or.inr hgt3), tSwapFun_block3, ← he3]
  · rcases tSwapFun_cases j k with rfl | rfl | rfl | rfl | hkj
    · exfalso; simp [blockFourEmb_val] at hki; omega
    · exfalso; simp [blockFourEmb_val] at hki; omega
    · rw [tSwapFun_of_other i (Or.inr hgt2), tSwapFun_block2, ← he2, tSwapFun_block2,
        tSwapFun_of_other j (Or.inl hlt0)]
    · rw [tSwapFun_of_other i (Or.inr hgt3), tSwapFun_block3, ← he3, tSwapFun_block3,
        tSwapFun_of_other j (Or.inl hlt1)]
    · simp only [tSwapFun_of_other i hki, tSwapFun_of_other j hkj]

/-- Far-commutation relation $T_i T_j = T_j T_i$ when `i.1 + 1 < j.1`. -/
theorem opT_comm (K : Type*) [Field K] {n : ℕ} {i j : Fin (n - 1)} (hij : i.1 + 1 < j.1) :
    opT K n i * opT K n j = opT K n j * opT K n i := by
  have hlt (a : Fin 4) : (blockFourEmb i a : ℕ) < 2 * j.1 := by
    rw [blockFourEmb_val]; have := a.2; omega
  have hgt (a : Fin 4) : 2 * i.1 + 3 < (blockFourEmb j a : ℕ) := by
    rw [blockFourEmb_val]; omega
  simp only [opT, permOp_mul]; congr 1; ext k
  change (tSwapFun j (tSwapFun i k) : ℕ) = (tSwapFun i (tSwapFun j k) : ℕ)
  apply congrArg Fin.val
  rcases tSwapFun_cases i k with rfl | rfl | rfl | rfl | hki
  · rw [tSwapFun_block0, tSwapFun_of_other j (Or.inl (hlt 2)),
      tSwapFun_of_other j (Or.inl (hlt 0)), tSwapFun_block0]
  · rw [tSwapFun_block1, tSwapFun_of_other j (Or.inl (hlt 3)),
      tSwapFun_of_other j (Or.inl (hlt 1)), tSwapFun_block1]
  · rw [tSwapFun_block2, tSwapFun_of_other j (Or.inl (hlt 0)),
      tSwapFun_of_other j (Or.inl (hlt 2)), tSwapFun_block2]
  · rw [tSwapFun_block3, tSwapFun_of_other j (Or.inl (hlt 1)),
      tSwapFun_of_other j (Or.inl (hlt 3)), tSwapFun_block3]
  · rcases tSwapFun_cases j k with rfl | rfl | rfl | rfl | hkj
    · rw [tSwapFun_of_other i (Or.inr (hgt 0)), tSwapFun_block0,
        tSwapFun_of_other i (Or.inr (hgt 2))]
    · rw [tSwapFun_of_other i (Or.inr (hgt 1)), tSwapFun_block1,
        tSwapFun_of_other i (Or.inr (hgt 3))]
    · rw [tSwapFun_of_other i (Or.inr (hgt 2)), tSwapFun_block2,
        tSwapFun_of_other i (Or.inr (hgt 0))]
    · rw [tSwapFun_of_other i (Or.inr (hgt 3)), tSwapFun_block3,
        tSwapFun_of_other i (Or.inr (hgt 1))]
    · simp only [tSwapFun_of_other i hki, tSwapFun_of_other j hkj]

/-- Involution relation $T_i^2 = 1$. -/
@[simp, grind =] theorem opT_mul_self (K : Type*) [Field K] {n : ℕ} (i : Fin (n - 1)) :
    opT K n i * opT K n i = 1 := by
  rw [opT, permOp_mul, show blockSwapPerm i * blockSwapPerm i = 1 by
    ext k; exact congrArg Fin.val (tSwapFun_involutive i k), permOp_one]

/-- The inverse of `opT K n i` is `opT K n i`. -/
@[simp, grind =] theorem opT_inv (K : Type*) [Field K] {n : ℕ} (i : Fin (n - 1)) :
    (opT K n i)⁻¹ = opT K n i := inv_eq_of_mul_eq_one_right (opT_mul_self K i)

/-- Mixed braid relation $T_i T_{i+1} S_i = S_{i+1} T_i T_{i+1}$ when `i.1 + 1 = j.1`. -/
theorem opT_opS_mixed (K : Type*) [Field K] {n : ℕ} {i j : Fin (n - 1)} (hij : i.1 + 1 = j.1) :
    opT K n i * opT K n j * opS K n i = opS K n j * opT K n i * opT K n j := by
  let π : Equiv.Perm (Fin (2 * n)) := blockSwapPerm j * blockSwapPerm i
  have hT : opT K n i * opT K n j = permOp K π := permOp_mul K (blockSwapPerm i) (blockSwapPerm j)
  have hemb : (blockFourEmb i).trans π.symm.toEmbedding = blockFourEmb j := by
    ext a; have := a.2
    change (tSwapFun i (tSwapFun j (blockFourEmb i a)) : ℕ) = (blockFourEmb j a : ℕ)
    rw [tSwapFun_val, tSwapFun_val, blockFourEmb_val, blockFourEmb_val]; split_ifs <;> omega
  have hconj : permOp K π * opS K n i * (permOp K π)⁻¹ = opS K n j := by
    rw [opS, permOp_conj_embedOp, hemb, ← opS]
  calc opT K n i * opT K n j * opS K n i
      = (permOp K π * opS K n i * (permOp K π)⁻¹) * permOp K π := by rw [hT]; group
    _ = opS K n j * opT K n i * opT K n j := by rw [hconj, ← hT, mul_assoc]

/-- Distant mixed commutation $S_i T_j = T_j S_i$ when `|i - j| ≥ 2`. -/
theorem opS_opT_comm (K : Type*) [Field K] {n : ℕ} {i j : Fin (n - 1)}
    (hij : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1) : opS K n i * opT K n j = opT K n j * opS K n i := by
  have hemb : (blockFourEmb i).trans (blockSwapPerm j).symm.toEmbedding = blockFourEmb i := by
    ext a; have := a.2
    change (tSwapFun j (blockFourEmb i a) : ℕ) = (blockFourEmb i a : ℕ)
    rw [tSwapFun_val, blockFourEmb_val]; split_ifs <;> omega
  have hconj : permOp K (blockSwapPerm j) * opS K n i * (permOp K (blockSwapPerm j))⁻¹ =
      opS K n i := by rw [opS, permOp_conj_embedOp, hemb]
  calc opS K n i * opT K n j = (permOp K (blockSwapPerm j) * opS K n i *
        (permOp K (blockSwapPerm j))⁻¹) * permOp K (blockSwapPerm j) := by rw [hconj]; rfl
    _ = opT K n j * opS K n i := by rw [opT]; group

/-- The birational subgroup $\Theta_n \le \mathrm{BirationalOp}\;K\;(2n)$ generated by all
$S_i$ and $T_i$. -/
noncomputable def ThetaGroup (K : Type*) [Field K] (n : ℕ) : Subgroup (BirationalOp K (2 * n)) :=
  Subgroup.closure (Set.range (opS K n) ∪ Set.range (opT K n))

/-- Definitional formula for `ThetaGroup K n`. -/
lemma thetaGroup_def (K : Type*) [Field K] (n : ℕ) :
    ThetaGroup K n = Subgroup.closure (Set.range (opS K n) ∪ Set.range (opT K n)) := by rfl

/-- Every generator `opS K n i` belongs to `ThetaGroup K n`. -/
theorem opS_mem_thetaGroup (K : Type*) [Field K] (n : ℕ) (i : Fin (n - 1)) :
    opS K n i ∈ ThetaGroup K n := Subgroup.subset_closure (Or.inl ⟨i, rfl⟩)

/-- Every generator `opT K n i` belongs to `ThetaGroup K n`. -/
theorem opT_mem_thetaGroup (K : Type*) [Field K] (n : ℕ) (i : Fin (n - 1)) :
    opT K n i ∈ ThetaGroup K n := Subgroup.subset_closure (Or.inr ⟨i, rfl⟩)

/-- Virtual braid group representation `Braid.VirtualBraidGroup n →* BirationalOp K (2 * n)`
sending `sigma i ↦ opS K n i` and `rho i ↦ opT K n i`. -/
noncomputable def vbRepHom (K : Type*) [Field K] (n : ℕ) :
    Braid.VirtualBraidGroup n →* BirationalOp K (2 * n) :=
  Braid.VirtualBraidGroup.lift (opS K n) (opT K n) (fun h ↦ opS_comm K h) (fun h ↦ opS_braid K h)
    (fun i ↦ opT_mul_self K i) (fun h ↦ opT_comm K h) (fun h ↦ opT_braid K h)
    (fun h ↦ opS_opT_comm K h) (fun h ↦ opT_opS_mixed K h)

/-- `vbRepHom K n` maps `sigma i` to `opS K n i`. -/
@[simp, grind =] theorem vbRepHom_sigma (K : Type*) [Field K] {n : ℕ} (i : Fin (n - 1)) :
    vbRepHom K n (Braid.VirtualBraidGroup.sigma i) = opS K n i := by
  rw [vbRepHom, Braid.VirtualBraidGroup.lift_sigma]

/-- `vbRepHom K n` maps `rho i` to `opT K n i`. -/
@[simp, grind =] theorem vbRepHom_rho (K : Type*) [Field K] {n : ℕ} (i : Fin (n - 1)) :
    vbRepHom K n (Braid.VirtualBraidGroup.rho i) = opT K n i := by
  rw [vbRepHom, Braid.VirtualBraidGroup.lift_rho]

/-- Every image `vbRepHom K n w` lies in `ThetaGroup K n`. -/
theorem vbRepHom_mem_thetaGroup (K : Type*) [Field K] (n : ℕ) (w : Braid.VirtualBraidGroup n) :
    vbRepHom K n w ∈ ThetaGroup K n := by
  induction w using Braid.VirtualBraidGroup.gen_induction_on with
  | one => rw [map_one]; exact OneMemClass.one_mem _
  | sigma i => rw [vbRepHom_sigma]; exact opS_mem_thetaGroup K n i
  | rho i => rw [vbRepHom_rho]; exact opT_mem_thetaGroup K n i
  | mul a b ha hb => rw [map_mul]; exact Subgroup.mul_mem _ ha hb
  | inv a ha => rw [map_inv]; exact Subgroup.inv_mem _ ha

/-- Surjective group homomorphism $F : VB_n \to \Theta_n$ induced by $\sigma_i \mapsto S_i$ and
$\rho_i \mapsto T_i$. -/
noncomputable def vbThetaHom (K : Type*) [Field K] (n : ℕ) :
    Braid.VirtualBraidGroup n →* ThetaGroup K n :=
  (vbRepHom K n).codRestrict (ThetaGroup K n) (vbRepHom_mem_thetaGroup K n)

/-- Coercing `vbThetaHom K n w` to `BirationalOp K (2 * n)` recovers `vbRepHom K n w`. -/
@[simp, grind =] theorem coe_vbThetaHom (K : Type*) [Field K] {n : ℕ}
    (w : Braid.VirtualBraidGroup n) : (vbThetaHom K n w : BirationalOp K (2 * n)) =
    vbRepHom K n w := by rfl

/-- `vbThetaHom K n` sends `sigma i` to `⟨opS K n i, opS_mem_thetaGroup K n i⟩`. -/
@[simp, grind =] theorem vbThetaHom_sigma (K : Type*) [Field K] {n : ℕ} (i : Fin (n - 1)) :
    vbThetaHom K n (Braid.VirtualBraidGroup.sigma i) = ⟨opS K n i, opS_mem_thetaGroup K n i⟩ :=
  Subtype.ext (vbRepHom_sigma K i)

/-- `vbThetaHom K n` sends `rho i` to `⟨opT K n i, opT_mem_thetaGroup K n i⟩`. -/
@[simp, grind =] theorem vbThetaHom_rho (K : Type*) [Field K] {n : ℕ} (i : Fin (n - 1)) :
    vbThetaHom K n (Braid.VirtualBraidGroup.rho i) = ⟨opT K n i, opT_mem_thetaGroup K n i⟩ :=
  Subtype.ext (vbRepHom_rho K i)

/-- The homomorphism `vbThetaHom K n : Braid.VirtualBraidGroup n →* ThetaGroup K n` is
surjective. -/
theorem vbThetaHom_surjective (K : Type*) [Field K] (n : ℕ) :
    Function.Surjective (vbThetaHom K n) := by
  have hle : ThetaGroup K n ≤ (vbRepHom K n).range := by
    rw [thetaGroup_def, Subgroup.closure_le]; rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨Braid.VirtualBraidGroup.sigma i, vbRepHom_sigma K i⟩
    · exact ⟨Braid.VirtualBraidGroup.rho i, vbRepHom_rho K i⟩
  rintro ⟨g, hg⟩; rcases hle hg with ⟨w, rfl⟩; exact ⟨w, rfl⟩

/-- `opS K n i` fixes the all-`(-1)` point `fun _ ↦ (-1 : K)`. -/
theorem mapsPoint_opS_negOne (K : Type*) [Field K] {n : ℕ} (i : Fin (n - 1)) :
    MapsPoint (opS K n i) (fun _ ↦ (-1 : K)) (fun _ ↦ (-1 : K)) := by
  have hneg : (-1 : K) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  refine mapsPoint_opS i hneg hneg (by grind) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl) <;> grind

/-- `(opS K n i)⁻¹` fixes the all-`(-1)` point `fun _ ↦ (-1 : K)`. -/
theorem mapsPoint_opS_inv_negOne (K : Type*) [Field K] {n : ℕ} (i : Fin (n - 1)) :
    MapsPoint (opS K n i)⁻¹ (fun _ ↦ (-1 : K)) (fun _ ↦ (-1 : K)) := by
  have _ : (-1 : K) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  refine mapsPoint_opS_inv i (by grind) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl) <;> grind

/-- `opT K n i` fixes the all-`(-1)` point `fun _ ↦ (-1 : K)`. -/
theorem mapsPoint_opT_negOne (K : Type*) [Field K] {n : ℕ} (i : Fin (n - 1)) :
    MapsPoint (opT K n i) (fun _ ↦ (-1 : K)) (fun _ ↦ (-1 : K)) :=
  mapsPoint_opT i rfl rfl rfl rfl (fun _ _ ↦ rfl)

/-- Every virtual braid word `w` acts regularly at `(-1, …, -1)` and fixes `(-1, …, -1)`. -/
theorem mapsPoint_vbRepHom_negOne (K : Type*) [Field K] {n : ℕ} (w : Braid.VirtualBraidGroup n) :
    MapsPoint (vbRepHom K n w) (fun _ ↦ (-1 : K)) (fun _ ↦ (-1 : K)) := by
  have hboth : MapsPoint (vbRepHom K n w) (fun _ ↦ (-1 : K)) (fun _ ↦ (-1 : K)) ∧
      MapsPoint (vbRepHom K n w)⁻¹ (fun _ ↦ (-1 : K)) (fun _ ↦ (-1 : K)) := by
    induction w using Braid.VirtualBraidGroup.gen_induction_on with
    | one => simp only [map_one, inv_one]; exact ⟨MapsPoint.one _, MapsPoint.one _⟩
    | sigma i => rw [vbRepHom_sigma]; exact ⟨mapsPoint_opS_negOne K i, mapsPoint_opS_inv_negOne K i⟩
    | rho i =>
      rw [vbRepHom_rho, opT_inv]; exact ⟨mapsPoint_opT_negOne K i, mapsPoint_opT_negOne K i⟩
    | mul a b ha hb => rw [map_mul, mul_inv_rev]; exact ⟨ha.1.mul_self hb.1, hb.2.mul_self ha.2⟩
    | inv a ha => rw [map_inv, inv_inv]; exact ⟨ha.2, ha.1⟩
  exact hboth.1

/-- For every virtual braid `w`, `vbRepHom K n w` is regular and fixed at `(-1, …, -1)`, has no
coordinate equal to `0`, and has algebraically independent coordinates. -/
theorem vbRepHom_coord_ne_zero_and_regular (K : Type*) [Field K] {n : ℕ}
    (w : Braid.VirtualBraidGroup n) :
    MapsPoint (vbRepHom K n w) (fun _ ↦ (-1 : K)) (fun _ ↦ (-1 : K)) ∧
      (∀ j : Fin (2 * n), (vbRepHom K n w).coord j ≠ 0) ∧
      AlgebraicIndependent K (vbRepHom K n w).coord := by
  have hreg := mapsPoint_vbRepHom_negOne K w
  have hreg' := hreg; rw [mapsPoint_def] at hreg'
  refine ⟨hreg, fun j ↦ ne_zero_of_evalAt_ne_zero (hreg' j) (neg_ne_zero.mpr one_ne_zero), ?_⟩
  rw [algebraicIndependent_iff_injective_aeval]; intro P Q hPQ
  exact IsFractionRing.injective (MvPolynomial (Fin (2 * n)) K) (RatFun K (2 * n))
    ((vbRepHom K n w).toEquiv.injective
      (by rwa [BirationalOp.apply_algebraMap, BirationalOp.apply_algebraMap]))

end RepresentationAndRegularity

section Examples

private lemma step4_S {K : Type*} [Field K] {Φ : BirationalOp K (2 * 2)}
    {w : Fin (2 * 2) → K} {a b c d : K} (a' b' c' d' : K) (hΦ : MapsPoint Φ ![a', b', c', d'] w)
    (ha : a ≠ 0 := by norm_num) (hd : d ≠ 0 := by norm_num) (hden : 1 + a + d ≠ 0 := by norm_num)
    (h0 : -(a * c * d) / (1 + a + d) = a' := by norm_num)
    (h1 : -(1 + a + d) / a = b' := by norm_num) (h2 : -(1 + a + d) / d = c' := by norm_num)
    (h3 : -(a * b * d) / (1 + a + d) = d' := by norm_num) :
    MapsPoint (Φ * opS K 2 0) ![a, b, c, d] w :=
  hΦ.mul (mapsPoint_opS 0 ha hd hden h0.symm h1.symm h2.symm h3.symm fun k hk ↦
    absurd hk (by fin_cases k <;> decide))

private lemma step4_S_inv {K : Type*} [Field K] {Φ : BirationalOp K (2 * 2)}
    {w : Fin (2 * 2) → K} {a b c d : K} (a' b' c' d' : K) (hΦ : MapsPoint Φ ![a', b', c', d'] w)
    (hden : b + c + b * c ≠ 0 := by norm_num) (h0 : -c / (b + c + b * c) = a' := by norm_num)
    (h1 : -((b + c + b * c) * d) = b' := by norm_num)
    (h2 : -(a * (b + c + b * c)) = c' := by norm_num)
    (h3 : -b / (b + c + b * c) = d' := by norm_num) :
    MapsPoint (Φ * (opS K 2 0)⁻¹) ![a, b, c, d] w :=
  hΦ.mul (mapsPoint_opS_inv 0 hden h0.symm h1.symm h2.symm h3.symm fun k hk ↦
    absurd hk (by fin_cases k <;> decide))

private lemma step4_T {K : Type*} [Field K] {Φ : BirationalOp K (2 * 2)}
    {w : Fin (2 * 2) → K} {a b c d : K} (hΦ : MapsPoint Φ ![c, d, a, b] w) :
    MapsPoint (Φ * opT K 2 0) ![a, b, c, d] w :=
  hΦ.mul (mapsPoint_opT 0 rfl rfl rfl rfl fun k hk ↦ absurd hk (by fin_cases k <;> decide))

private lemma step6_S0 {K : Type*} [Field K] {Φ : BirationalOp K (2 * 3)}
    {w : Fin (2 * 3) → K} {a b c d e f : K} (a' b' c' d' : K)
    (hΦ : MapsPoint Φ ![a', b', c', d', e, f] w)
    (ha : a ≠ 0 := by norm_num) (hd : d ≠ 0 := by norm_num) (hden : 1 + a + d ≠ 0 := by norm_num)
    (h0 : -(a * c * d) / (1 + a + d) = a' := by norm_num)
    (h1 : -(1 + a + d) / a = b' := by norm_num) (h2 : -(1 + a + d) / d = c' := by norm_num)
    (h3 : -(a * b * d) / (1 + a + d) = d' := by norm_num) :
    MapsPoint (Φ * opS K 3 0) ![a, b, c, d, e, f] w :=
  hΦ.mul (mapsPoint_opS 0 ha hd hden h0.symm h1.symm h2.symm h3.symm fun k hk ↦ by
    fin_cases k <;> first | rfl | exact absurd hk (by decide))

private lemma step6_S0_inv {K : Type*} [Field K] {Φ : BirationalOp K (2 * 3)}
    {w : Fin (2 * 3) → K} {a b c d e f : K} (a' b' c' d' : K)
    (hΦ : MapsPoint Φ ![a', b', c', d', e, f] w)
    (hden : b + c + b * c ≠ 0 := by norm_num) (h0 : -c / (b + c + b * c) = a' := by norm_num)
    (h1 : -((b + c + b * c) * d) = b' := by norm_num)
    (h2 : -(a * (b + c + b * c)) = c' := by norm_num)
    (h3 : -b / (b + c + b * c) = d' := by norm_num) :
    MapsPoint (Φ * (opS K 3 0)⁻¹) ![a, b, c, d, e, f] w :=
  hΦ.mul (mapsPoint_opS_inv 0 hden h0.symm h1.symm h2.symm h3.symm fun k hk ↦ by
    fin_cases k <;> first | rfl | exact absurd hk (by decide))

private lemma step6_S1 {K : Type*} [Field K] {Φ : BirationalOp K (2 * 3)}
    {w : Fin (2 * 3) → K} {a b c d e f : K} (c' d' e' f' : K)
    (hΦ : MapsPoint Φ ![a, b, c', d', e', f'] w)
    (hc : c ≠ 0 := by norm_num) (hf : f ≠ 0 := by norm_num) (hden : 1 + c + f ≠ 0 := by norm_num)
    (h0 : -(c * e * f) / (1 + c + f) = c' := by norm_num)
    (h1 : -(1 + c + f) / c = d' := by norm_num) (h2 : -(1 + c + f) / f = e' := by norm_num)
    (h3 : -(c * d * f) / (1 + c + f) = f' := by norm_num) :
    MapsPoint (Φ * opS K 3 1) ![a, b, c, d, e, f] w :=
  hΦ.mul (mapsPoint_opS 1 hc hf hden h0.symm h1.symm h2.symm h3.symm fun k hk ↦ by
    fin_cases k <;> first | rfl | exact absurd hk (by decide))

private lemma step6_S1_inv {K : Type*} [Field K] {Φ : BirationalOp K (2 * 3)}
    {w : Fin (2 * 3) → K} {a b c d e f : K} (c' d' e' f' : K)
    (hΦ : MapsPoint Φ ![a, b, c', d', e', f'] w)
    (hden : d + e + d * e ≠ 0 := by norm_num) (h0 : -e / (d + e + d * e) = c' := by norm_num)
    (h1 : -((d + e + d * e) * f) = d' := by norm_num)
    (h2 : -(c * (d + e + d * e)) = e' := by norm_num)
    (h3 : -d / (d + e + d * e) = f' := by norm_num) :
    MapsPoint (Φ * (opS K 3 1)⁻¹) ![a, b, c, d, e, f] w :=
  hΦ.mul (mapsPoint_opS_inv 1 hden h0.symm h1.symm h2.symm h3.symm fun k hk ↦ by
    fin_cases k <;> first | rfl | exact absurd hk (by decide))

private lemma step6_T0 {K : Type*} [Field K] {Φ : BirationalOp K (2 * 3)}
    {w : Fin (2 * 3) → K} {a b c d e f : K} (hΦ : MapsPoint Φ ![c, d, a, b, e, f] w) :
    MapsPoint (Φ * opT K 3 0) ![a, b, c, d, e, f] w :=
  hΦ.mul (mapsPoint_opT 0 rfl rfl rfl rfl fun k hk ↦ by
    fin_cases k <;> first | rfl | exact absurd hk (by decide))

private lemma step6_T1 {K : Type*} [Field K] {Φ : BirationalOp K (2 * 3)}
    {w : Fin (2 * 3) → K} {a b c d e f : K} (hΦ : MapsPoint Φ ![a, b, e, f, c, d] w) :
    MapsPoint (Φ * opT K 3 1) ![a, b, c, d, e, f] w :=
  hΦ.mul (mapsPoint_opT 1 rfl rfl rfl rfl fun k hk ↦ by
    fin_cases k <;> first | rfl | exact absurd hk (by decide))

/-- The virtual braid word $w_1 = \sigma_1 \rho_1 \sigma_1 \in VB_2$. -/
def exampleBraidW1 : Braid.VirtualBraidGroup 2 :=
  Braid.VirtualBraidGroup.sigma 0 * Braid.VirtualBraidGroup.rho 0 *
    Braid.VirtualBraidGroup.sigma 0

/-- Specialization of $F(w_1)$ at $(1, 2, 2, 1)$. -/
theorem mapsPoint_exampleBraidW1 (K : Type*) [Field K] [CharZero K] :
    MapsPoint (vbRepHom K 2 exampleBraidW1)
      (![1, 2, 2, 1] : Fin (2 * 2) → K) ![-6 / 5, -5 / 3, -5 / 3, -6 / 5] := by
  let expr : BirationalOp K (2 * 2) := ((1 * opS K 2 0) * opT K 2 0) * opS K 2 0
  have heq : vbRepHom K 2 exampleBraidW1 = expr := by
    simp only [exampleBraidW1, expr, map_mul, vbRepHom_sigma, vbRepHom_rho, one_mul]
  rw [heq]
  exact step4_S (-2 / 3) (-3) (-3) (-2 / 3)
    (step4_T (step4_S (-6 / 5) (-5 / 3) (-5 / 3) (-6 / 5) (MapsPoint.one _)))

/-- $F(w_1) \ne 1$ in $\Theta_2$ over any characteristic-zero field. -/
theorem vbThetaHom_exampleBraidW1_ne_one (K : Type*) [Field K] [CharZero K] :
    vbThetaHom K 2 exampleBraidW1 ≠ 1 := fun h ↦
  (mapsPoint_exampleBraidW1 K).ne_of_coord_ne (i := 0) (MapsPoint.one _) (by norm_num)
    (congrArg Subtype.val h)

/-- $w_1 \ne 1$ in `Braid.VirtualBraidGroup 2`. -/
theorem exampleBraidW1_ne_one : exampleBraidW1 ≠ 1 := fun h ↦
  vbThetaHom_exampleBraidW1_ne_one ℚ (by rw [h, map_one])

/-- The virtual braid word
$w_2 = (\sigma_1^2 \rho_1 \sigma_1^{-1} \rho_1 \sigma_1^{-1} \rho_1)^2 \in VB_2$. -/
def exampleBraidW2 : Braid.VirtualBraidGroup 2 :=
  (Braid.VirtualBraidGroup.sigma 0 ^ 2 * Braid.VirtualBraidGroup.rho 0 *
    (Braid.VirtualBraidGroup.sigma 0)⁻¹ * Braid.VirtualBraidGroup.rho 0 *
    (Braid.VirtualBraidGroup.sigma 0)⁻¹ * Braid.VirtualBraidGroup.rho 0) ^ 2

/-- Specialization of $F(w_2)$ at $(1, 2, 2, 1)$. -/
theorem mapsPoint_exampleBraidW2 (K : Type*) [Field K] [CharZero K] :
    MapsPoint (vbRepHom K 2 exampleBraidW2)
      (![1, 2, 2, 1] : Fin (2 * 2) → K) ![-44 / 19, -19 / 22, -19 / 22, -44 / 19] := by
  let half : BirationalOp K (2 * 2) :=
    (((((1 * opS K 2 0) * opS K 2 0) * opT K 2 0) * (opS K 2 0)⁻¹) * opT K 2 0) *
      (opS K 2 0)⁻¹ * opT K 2 0
  have heq : vbRepHom K 2 exampleBraidW2 = half * half := by
    simp only [exampleBraidW2, half, pow_two, map_mul, map_inv, vbRepHom_sigma, vbRepHom_rho,
      one_mul, mul_assoc]
  have h1 : MapsPoint half (![1, 2, 2, 1] : Fin (2 * 2) → K)
      ![-40 / 23, -23 / 20, -23 / 20, -40 / 23] :=
    step4_T (step4_S_inv (-1 / 3) (-6) (-6) (-1 / 3)
      (step4_T (step4_S_inv (-3 / 5) (-10 / 3) (-10 / 3) (-3 / 5)
        (step4_T (step4_S (-20 / 17) (-17 / 10) (-17 / 10) (-20 / 17)
          (step4_S (-40 / 23) (-23 / 20) (-23 / 20) (-40 / 23) (MapsPoint.one _)))))))
  have h2 : MapsPoint half (![-40 / 23, -23 / 20, -23 / 20, -40 / 23] : Fin (2 * 2) → K)
      ![-44 / 19, -19 / 22, -19 / 22, -44 / 19] :=
    step4_T (step4_S_inv (-23 / 6) (-12 / 23) (-12 / 23) (-23 / 6)
      (step4_T (step4_S_inv (6 / 11) (11 / 3) (11 / 3) (6 / 11)
        (step4_T (step4_S (-22 / 25) (-25 / 11) (-25 / 11) (-22 / 25)
          (step4_S (-44 / 19) (-19 / 22) (-19 / 22) (-44 / 19) (MapsPoint.one _)))))))
  rw [heq]; exact h2.mul h1

/-- $F(w_2) \ne 1$ in $\Theta_2$ over any characteristic-zero field. -/
theorem vbThetaHom_exampleBraidW2_ne_one (K : Type*) [Field K] [CharZero K] :
    vbThetaHom K 2 exampleBraidW2 ≠ 1 := fun h ↦
  (mapsPoint_exampleBraidW2 K).ne_of_coord_ne (i := 0) (MapsPoint.one _) (by norm_num)
    (congrArg Subtype.val h)

/-- $w_2 \ne 1$ in `Braid.VirtualBraidGroup 2`. -/
theorem exampleBraidW2_ne_one : exampleBraidW2 ≠ 1 := fun h ↦
  vbThetaHom_exampleBraidW2_ne_one ℚ (by rw [h, map_one])

/-- The 20-letter virtual braid word $w_3 \in VB_3$. -/
def exampleBraidW3 : Braid.VirtualBraidGroup 3 :=
  let s0 := Braid.VirtualBraidGroup.sigma 0; let s1 := Braid.VirtualBraidGroup.sigma 1
  let r0 := Braid.VirtualBraidGroup.rho 0; let r1 := Braid.VirtualBraidGroup.rho 1
  s0 * r1 * s0 * s1⁻¹ * s0 * s1 * s0⁻¹ * r0 * s1 * r0 *
    s0 * r1 * s0⁻¹ * r1 * s1⁻¹ * s0⁻¹ * s1 * s0⁻¹ * r1 * s0⁻¹

/-- Specialization of $F(w_3)$ at $(1, 2, 2, 1, 1, 2)$. -/
theorem mapsPoint_exampleBraidW3 (K : Type*) [Field K] [CharZero K] :
    MapsPoint (vbRepHom K 3 exampleBraidW3) (![1, 2, 2, 1, 1, 2] : Fin (2 * 3) → K)
      ![2488285076682521504 / 1290542656863845663, 1290542656863845663 / 1244142538341260752,
        1290542656863845663 / 563568067426145589, 1127136134852291178 / 1290542656863845663,
        574648281 / 1268603408, 2537206816 / 574648281] := by
  let S0 := opS K 3 0; let S1 := opS K 3 1; let T0 := opT K 3 0; let T1 := opT K 3 1
  have heq : vbRepHom K 3 exampleBraidW3 =
      (((((((((((((((((((1 * S0) * T1) * S0) * S1⁻¹) * S0) * S1) * S0⁻¹) * T0) * S1) * T0) *
        S0) * T1) * S0⁻¹) * T1) * S1⁻¹) * S0⁻¹) * S1) * S0⁻¹) * T1) * S0⁻¹ := by
    simp only [exampleBraidW3, S0, S1, T0, T1, map_mul, map_inv, vbRepHom_sigma, vbRepHom_rho,
      one_mul]
  rw [heq]
  refine step6_S0_inv (-1 / 4) (-8) (-8) (-1 / 4) (step6_T1 ?_)
  refine step6_S0_inv (1 / 15) 30 (-15 / 4) (-8 / 15)
    (step6_S1 (-5 / 2) (-4 / 5) (-12) (-1 / 6) ?_)
  refine step6_S0_inv (-1 / 19) (-38) (19 / 6) (12 / 19)
    (step6_S1_inv (-19 / 30) (-60 / 19) 60 (1 / 30) (step6_T1 ?_))
  refine step6_S0_inv (30 / 1129) (1129 / 15) (-2258 / 19) (-19 / 1129) (step6_T1 ?_)
  refine step6_S0 (1140 / 45719) (45719 / 570) (-45719 / 67740) (-135480 / 45719) (step6_T0 ?_)
  refine step6_S1 (-85804 / 1734505) (-1734505 / 42902)
    (52035150 / 868661) (868661 / 26017575) (step6_T0 ?_)
  refine step6_S0_inv (-103233502 / 2113524797) (-2113524797 / 51616751)
    (-40156971143 / 58747684350) (-117495368700 / 40156971143) ?_
  refine step6_S1 (80313942286 / 20552149745) (20552149745 / 40156971143)
    (-20552149745 / 1961436538) (-3922873076 / 20552149745) ?_
  refine step6_S0 (1737322 / 26017575) (26017575 / 868661) (-33870 / 11849) (-11849 / 16935) ?_
  refine step6_S1_inv (-29373842175 / 10783128968) (-21566257936 / 29373842175)
    (-10783128968 / 980718269) (-980718269 / 5391564484) ?_
  refine step6_S0 (-3922873076 / 9769020777) (-9769020777 / 1961436538)
    (574648281 / 1268603408) (2537206816 / 574648281) (step6_T1 ?_)
  exact step6_S0
    (2488285076682521504 / 1290542656863845663) (1290542656863845663 / 1244142538341260752)
    (1290542656863845663 / 563568067426145589) (1127136134852291178 / 1290542656863845663)
    (MapsPoint.one _)

/-- $F(w_3) \ne 1$ in $\Theta_3$ over any characteristic-zero field. -/
theorem vbThetaHom_exampleBraidW3_ne_one (K : Type*) [Field K] [CharZero K] :
    vbThetaHom K 3 exampleBraidW3 ≠ 1 := fun h ↦
  (mapsPoint_exampleBraidW3 K).ne_of_coord_ne (i := 0) (MapsPoint.one _) (by norm_num)
    (congrArg Subtype.val h)

/-- $w_3 \ne 1$ in `Braid.VirtualBraidGroup 3`. -/
theorem exampleBraidW3_ne_one : exampleBraidW3 ≠ 1 := fun h ↦
  vbThetaHom_exampleBraidW3_ne_one ℚ (by rw [h, map_one])

end Examples

end Papers.arxiv_2408_12684
