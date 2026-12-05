module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nil Mansuroglu, Bouzid Mosbahi,
   "Generalized derivations of BiHom-supertrialgebras", arXiv:2404.12112 (v1),
   https://arxiv.org/abs/2404.12112v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2404_12112.Derivations
public import Papers.arxiv_2404_12112.Witnesses

/-!
# Section 3 Structural Propositions on Derivations, Centroids, and Non-Vacuity Witnesses

Structural inclusions, supercommutator and composition closures, intersections, direct-sum
relations under trivial center, and joint non-vacuity and sharpness witnesses for
BiHom-supertrialgebras (`main.tex:570-733`).

## Main declarations

- `zderSubmodule_le_derSubmodule`, `supercommutator_mem_zderPiece_left`,
  `supercommutator_mem_zderPiece_right`, `bracket_mem_zderSubmodule_left`,
  `bracket_mem_zderSubmodule_right`, `derLieSuperalgebra_bracket_mem_zder_left`,
  `derLieSuperalgebra_bracket_mem_zder_right`: `ZD(S)` as a graded Lie super-ideal of `D(S)`.
- `zderPiece_eq_derPiece_inf_centroidPiece`, `zderFixed_eq_derFixed_inf_centroidFixed`:
  characteristic-free identification `ZD_{(γ^s ξ^r)}(S) = D_{(γ^s ξ^r)}(S) ∩ C_{(γ^s ξ^r)}(S)`.
- `supercommutator_mem_centroidPiece_of_der_centroid`, `bracket_mem_centroidSubmodule_left`,
  `bracket_mem_centroidSubmodule_right`, `comp_mem_derPiece_of_centroid_der`,
  `comp_mem_derSubmodule_of_centroid_der`: `[D(S), C(S)] ≤ C(S)` and `C(S) · D(S) ≤ D(S)`.
- `centroidSubmodule_le_qcentroidSubmodule`, `bracket_mem_qcentroidSubmodule_left`,
  `centroidSubmodule_le_qderSubmodule`, `bracket_mem_qderSubmodule_of_qcentroid`,
  `qderSubmodule_sup_qcentroidSubmodule_le_gderSubmodule`: quasicentroid and quasiderivation
  inclusions and superbracket closures.
- `disjoint_derFixed_centroidFixed_zero_zero`, `disjoint_derFixed_centroidFixed`,
  `disjoint_derFixed_centroidFixed_of_bihomCenter_eq_bot`,
  `disjoint_derSubmodule_centroidSubmodule_of_id`: direct-sum inclusions under trivial center.
- `dualNumEvenDeriv`, `dualNumOddDeriv`, `centerSubmodule_twistDualNumTrialgebra_eq_bot`,
  `disjoint_and_le_qderFixed_twistDualNumTrialgebra`,
  `not_disjoint_derSubmodule_centroidSubmodule_twistDualNumTrialgebra`,
  `derLieSuperalgebra_bracket_evenWitness_oddWitness`, `strict_tower_orthogNilpotentTrialgebra`:
  joint non-vacuity and sharpness witnesses.

## Source correspondence

- `main.tex` (`arXiv:2404.12112v1`), Section 3:
  Proposition 3.5 (L570–574), Proposition 3.8 (L610–633), Lemma 3.9 (L635–666),
  Lemma 3.11 (L675–722), and Proposition 3.12 (L723–733).

## Formalization Notes

- In Lemma 3.9 `(ii)` (`main.tex:638, 665`), `C(S) ⊕ D(S) ⊆ D(S)` is a notation typo for operator
  composition `C(S) · D(S) ⊆ D(S)`, as shown by the proof (`main.tex:654-664`).
- In Proposition 3.12 (`main.tex:723-733`), the proof invokes `D ∩ C = ZD` (Proposition 3.8),
  which holds at each fixed twist weight `(s, r)` (and globally when `γ = ξ = id`), whereas the
  total summed intersection `D(S) ∩ C(S)` can be nonzero even when `Z(S) = Z_S(S) = 0`
  (`not_disjoint_derSubmodule_centroidSubmodule_twistDualNumTrialgebra`). Moreover, for `(s, r)`
  beyond `(0, 0)`, concluding `δ(d) ∈ Z(S)` from `δ(d) ∘ γ^s ξ^r(v) = 0` requires surjectivity
  of `γ` and `ξ`.
-/

public section

namespace Papers.arxiv_2404_12112

open Superalgebra
open TauCeti.LinearMap (IsHomogeneous isHomogeneous_zero isHomogeneous_id
  homogeneousSubmodule mem_homogeneousSubmodule)

/-! ### Private unit-action, twist-power, and graded-bracket helpers -/

section Helpers
variable {R S : Type*} [CommRing R] [AddCommGroup S] [Module R S] {𝒮 : ZMod 2 → Submodule R S}

private lemma map_units_smul (f : S →ₗ[R] S) (u : ℤˣ) (x : S) : f (u • x) = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp
private lemma op_units_smul_left (op : S →ₗ[R] S →ₗ[R] S) (u : ℤˣ) (x y : S) :
    op (u • x) y = u • op x y := by rcases Int.units_eq_one_or u with rfl | rfl <;> simp
private lemma op_units_smul_right (op : S →ₗ[R] S →ₗ[R] S) (u : ℤˣ) (x y : S) :
    op x (u • y) = u • op x y := by rcases Int.units_eq_one_or u with rfl | rfl <;> simp
private lemma units_smul_eq_zero_iff {u : ℤˣ} {x : S} : u • x = 0 ↔ x = 0 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma koszul_cancel_right (k₁ k₂ i : ZMod 2) :
    koszulSign k₁ k₂ * koszulSign k₂ (i + k₁) = koszulSign k₂ i := by
  rcases eq_zero_or_eq_one k₁ with rfl | rfl <;> rcases eq_zero_or_eq_one k₂ with rfl | rfl <;>
    rcases eq_zero_or_eq_one i with rfl | rfl <;> decide

private lemma koszul_cancel_swap (k₁ k₂ i : ZMod 2) :
    koszulSign k₁ k₂ * koszulSign k₂ (i + k₁) * koszulSign k₁ i = koszulSign (k₁ + k₂) i := by
  rcases eq_zero_or_eq_one k₁ with rfl | rfl <;> rcases eq_zero_or_eq_one k₂ with rfl | rfl <;>
    rcases eq_zero_or_eq_one i with rfl | rfl <;> decide

private lemma twistPow_add_apply (T : BiHomSuperTrialgebra R 𝒮) (s₁ r₁ s₂ r₂ : ℕ) (x : S) :
    twistPow T (s₁ + s₂) (r₁ + r₂) x = twistPow T s₁ r₁ (twistPow T s₂ r₂ x) := by
  simpa only [LinearMap.comp_apply] using LinearMap.congr_fun (twistPow_add T s₁ r₁ s₂ r₂) x

private lemma twistPow_add_apply_swap (T : BiHomSuperTrialgebra R 𝒮) (s₁ r₁ s₂ r₂ : ℕ) (x : S) :
    twistPow T (s₁ + s₂) (r₁ + r₂) x = twistPow T s₂ r₂ (twistPow T s₁ r₁ x) := by
  rw [add_comm s₁ s₂, add_comm r₁ r₂, twistPow_add_apply]

private lemma supercommutator_mem_of_swap {N : Submodule R (S →ₗ[R] S)} {k₁ k₂ : ZMod 2}
    {f g : S →ₗ[R] S} (h : supercommutator k₂ k₁ g f ∈ N) : supercommutator k₁ k₂ f g ∈ N := by
  rw [supercommutator_skew k₁ k₂ f g]
  rcases Int.units_eq_one_or (koszulSign k₁ k₂) with hu | hu
  · rw [hu, one_smul]; exact neg_mem h
  · rw [hu, Units.neg_smul, one_smul, neg_neg]; exact h

private lemma bracket_mem_sup_biSup_of_pieces [DirectSum.Decomposition 𝒮]
    {P Q U : ℕ → ℕ → ZMod 2 → Submodule R (S →ₗ[R] S)}
    (hP : ∀ s r k, P s r k ≤ homogeneousSubmodule (R := R) (S := R) 𝒮 𝒮 k)
    (hQ : ∀ s r k, Q s r k ≤ homogeneousSubmodule (R := R) (S := R) 𝒮 𝒮 k)
    (hbr : ∀ s₁ r₁ k₁ s₂ r₂ k₂, ∀ x ∈ P s₁ r₁ k₁, ∀ y ∈ Q s₂ r₂ k₂,
      supercommutator k₁ k₂ x y ∈ U (s₁ + s₂) (r₁ + r₂) (k₁ + k₂)) :
    ∀ x ∈ sup_biSup P, ∀ y ∈ sup_biSup Q,
      (LieSuperalgebra.ofGradedAlgebra
        (homogeneousSubmodule (R := R) (S := R) 𝒮 𝒮)).bracket x y ∈ sup_biSup U :=
  bilinear_mem_sup_biSup_of_pieces fun _ _ _ _ _ _ x hx y hy ↦ by
    rw [LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem _ (hP _ _ _ hx) (hQ _ _ _ hy)]
    exact mem_sup_biSup_of_mem U (hbr _ _ _ _ _ _ x hx y hy)

private lemma piece_sup_inf_piece_sup {M : Type*} [AddCommGroup M] [Module R M]
    (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ]
    {P Q : ZMod 2 → Submodule R M} (hP : ∀ k, P k ≤ ℳ k) (hQ : ∀ k, Q k ≤ ℳ k) :
    (P 0 ⊔ P 1) ⊓ (Q 0 ⊔ Q 1) = (P 0 ⊓ Q 0) ⊔ (P 1 ⊓ Q 1) := by
  refine le_antisymm (fun x ⟨hxP, hxQ⟩ ↦ ?_)
    (sup_le (inf_le_inf le_sup_left le_sup_left) (inf_le_inf le_sup_right le_sup_right))
  rcases Submodule.mem_sup.mp hxP with ⟨p₀, hp₀, p₁, hp₁, rfl⟩
  rcases Submodule.mem_sup.mp hxQ with ⟨q₀, hq₀, q₁, hq₁, hq⟩
  have h0 : q₀ = p₀ := by
    have h := congrArg (proj ℳ 0) hq
    rwa [map_add, map_add, proj_of_mem_same ℳ (hQ 0 hq₀), proj_of_mem_ne ℳ (hQ 1 hq₁) (by decide),
      proj_of_mem_same ℳ (hP 0 hp₀), proj_of_mem_ne ℳ (hP 1 hp₁) (by decide),
      add_zero, add_zero] at h
  have h1 : q₁ = p₁ := by
    have h := congrArg (proj ℳ 1) hq
    rwa [map_add, map_add, proj_of_mem_ne ℳ (hQ 0 hq₀) (by decide), proj_of_mem_same ℳ (hQ 1 hq₁),
      proj_of_mem_ne ℳ (hP 0 hp₀) (by decide), proj_of_mem_same ℳ (hP 1 hp₁),
      zero_add, zero_add] at h
  exact Submodule.add_mem_sup ⟨hp₀, h0 ▸ hq₀⟩ ⟨hp₁, h1 ▸ hq₁⟩

end Helpers

/-! ### Central derivations `ZD(S)` form a graded Lie super-ideal of `D(S)` -/

section CentralDerIdeal
variable {R S : Type*} [CommRing R] [AddCommGroup S] [Module R S] {𝒮 : ZMod 2 → Submodule R S}
variable (T : BiHomSuperTrialgebra R 𝒮)

theorem IsCentralBiHomDer.toBiHomDer {T : BiHomSuperTrialgebra R 𝒮} {s r : ℕ} {k : ZMod 2}
    {δ : S →ₗ[R] S} (h : IsCentralBiHomDer T s r k δ) : IsBiHomDer T s r k δ := by
  rw [isCentralBiHomDer_def] at h; rw [isBiHomDer_def]
  refine ⟨h.1, h.2.1, fun _ d _ v j ↦ ?_⟩
  rcases h.2.2 d v j with ⟨h1, h2, h3⟩; rw [h1, h2, h3, smul_zero, add_zero]

theorem zderPiece_le_derPiece (s r : ℕ) (k : ZMod 2) : zderPiece T s r k ≤ derPiece T s r k :=
  fun _ h ↦ mem_derPiece_iff.mpr (mem_zderPiece_iff.mp h).toBiHomDer
theorem zderFixed_le_derFixed (s r : ℕ) : zderFixed T s r ≤ derFixed T s r := by
  rw [zderFixed_def, derFixed_def]
  exact sup_le_sup (zderPiece_le_derPiece T s r 0) (zderPiece_le_derPiece T s r 1)
/-- `ZD(S)` is a submodule of `D(S)`. -/
theorem zderSubmodule_le_derSubmodule : zderSubmodule T ≤ derSubmodule T := by
  rw [zderSubmodule_eq_sup_biSup, derSubmodule_eq_sup_biSup]
  exact sup_biSup_mono (zderPiece_le_derPiece T)

section WithDecomposition
variable [DirectSum.Decomposition 𝒮]
local notation "ℰ" => homogeneousSubmodule (R := R) (S := R) 𝒮 𝒮

/-- Left ideal closure of central derivations under `supercommutator` with derivations. -/
theorem supercommutator_mem_zderPiece_left {s₁ r₁ s₂ r₂ : ℕ} {k₁ k₂ : ZMod 2} {δ₁ δ₂ : S →ₗ[R] S}
    (h₁ : δ₁ ∈ zderPiece T s₁ r₁ k₁) (h₂ : δ₂ ∈ derPiece T s₂ r₂ k₂) :
    supercommutator k₁ k₂ δ₁ δ₂ ∈ zderPiece T (s₁ + s₂) (r₁ + r₂) (k₁ + k₂) := by
  rw [mem_zderPiece_iff, isCentralBiHomDer_def] at h₁ ⊢
  rw [mem_derPiece_iff, isBiHomDer_def] at h₂
  rcases h₁ with ⟨hd₁, hc₁, hz₁⟩; rcases h₂ with ⟨hd₂, hc₂, hl₂⟩
  have hhom : ∀ {i : ZMod 2} {d : S}, d ∈ 𝒮 i → ∀ v : S, ∀ j : Fin 3,
      supercommutator k₁ k₂ δ₁ δ₂ (triOp T j d v) = 0 ∧
      triOp T j (supercommutator k₁ k₂ δ₁ δ₂ d) (twistPow T (s₁ + s₂) (r₁ + r₂) v) = 0 ∧
      triOp T j (twistPow T (s₁ + s₂) (r₁ + r₂) d) (supercommutator k₁ k₂ δ₁ δ₂ v) = 0 := by
    intro i d hd v j; refine ⟨?_, ?_, ?_⟩
    · rw [supercommutator_linearMap_apply, hl₂ hd v j, map_add, (hz₁ _ _ j).1, map_units_smul,
        (hz₁ _ _ j).1, (hz₁ d v j).1, map_zero, smul_zero, add_zero, smul_zero, sub_self]
    · have h21 : triOp T j (δ₂ (δ₁ d)) (twistPow T (s₁ + s₂) (r₁ + r₂) v) = 0 := by
        have hL := hl₂ (hd₁.map_mem hd) (twistPow T s₁ r₁ v) j
        rw [(hz₁ d v j).2.1, map_zero, ← twistPow_add_apply_swap T s₁ r₁ s₂ r₂ v,
          hc₁.twistPow_apply, ← hc₂.twistPow_apply, (hz₁ _ _ j).2.1, smul_zero, add_zero] at hL
        exact hL.symm
      rw [supercommutator_linearMap_apply, map_sub, LinearMap.sub_apply,
        twistPow_add_apply T s₁ r₁ s₂ r₂ v, (hz₁ (δ₂ d) _ j).2.1,
        ← twistPow_add_apply T s₁ r₁ s₂ r₂ v, op_units_smul_left, h21, smul_zero, sub_self]
    · have h21 : triOp T j (twistPow T (s₁ + s₂) (r₁ + r₂) d) (δ₂ (δ₁ v)) = 0 := by
        have hL := hl₂ (twistPow_mem T s₁ r₁ hd) (δ₁ v) j
        rw [(hz₁ d v j).2.2, map_zero, ← hc₂.twistPow_apply, hc₁.twistPow_apply,
          (hz₁ _ _ j).2.2, zero_add, ← twistPow_add_apply_swap T s₁ r₁ s₂ r₂ d] at hL
        exact units_smul_eq_zero_iff.mp hL.symm
      rw [supercommutator_linearMap_apply, map_sub, twistPow_add_apply T s₁ r₁ s₂ r₂ d,
        (hz₁ _ (δ₂ v) j).2.2, ← twistPow_add_apply T s₁ r₁ s₂ r₂ d, op_units_smul_right,
        h21, smul_zero, sub_self]
  refine ⟨isHomogeneous_supercommutator hd₁ hd₂, hc₁.supercommutator hc₂ k₁ k₂, fun d v j ↦ ?_⟩
  rw [← proj_zero_add_proj_one 𝒮 d]
  rcases hhom (proj_mem 𝒮 0 d) v j with ⟨a0, b0, c0⟩
  rcases hhom (proj_mem 𝒮 1 d) v j with ⟨a1, b1, c1⟩
  simp only [map_add, LinearMap.add_apply, a0, a1, b0, b1, c0, c1, add_zero, and_self]

/-- Right ideal closure of central derivations under `supercommutator` with derivations. -/
theorem supercommutator_mem_zderPiece_right {s₁ r₁ s₂ r₂ : ℕ} {k₁ k₂ : ZMod 2} {δ₁ δ₂ : S →ₗ[R] S}
    (h₁ : δ₁ ∈ derPiece T s₁ r₁ k₁) (h₂ : δ₂ ∈ zderPiece T s₂ r₂ k₂) :
    supercommutator k₁ k₂ δ₁ δ₂ ∈ zderPiece T (s₁ + s₂) (r₁ + r₂) (k₁ + k₂) := by
  have hswap := supercommutator_mem_zderPiece_left T h₂ h₁
  rw [add_comm s₂ s₁, add_comm r₂ r₁, add_comm k₂ k₁] at hswap
  exact supercommutator_mem_of_swap hswap

/-- Left ideal closure `[ZD(S), D(S)] ⊆ ZD(S)` under the graded endomorphism Lie superbracket. -/
theorem bracket_mem_zderSubmodule_left : ∀ x ∈ zderSubmodule T, ∀ y ∈ derSubmodule T,
    (LieSuperalgebra.ofGradedAlgebra ℰ).bracket x y ∈ zderSubmodule T := by
  rw [zderSubmodule_eq_sup_biSup, derSubmodule_eq_sup_biSup]
  exact bracket_mem_sup_biSup_of_pieces (zderPiece_le_homogeneousSubmodule T)
    (derPiece_le_homogeneousSubmodule T) fun _ _ _ _ _ _ _ hx _ hy ↦
      supercommutator_mem_zderPiece_left T hx hy

/-- Right ideal closure `[D(S), ZD(S)] ⊆ ZD(S)` under the graded endomorphism Lie superbracket. -/
theorem bracket_mem_zderSubmodule_right : ∀ x ∈ derSubmodule T, ∀ y ∈ zderSubmodule T,
    (LieSuperalgebra.ofGradedAlgebra ℰ).bracket x y ∈ zderSubmodule T := by
  rw [derSubmodule_eq_sup_biSup, zderSubmodule_eq_sup_biSup]
  exact bracket_mem_sup_biSup_of_pieces (derPiece_le_homogeneousSubmodule T)
    (zderPiece_le_homogeneousSubmodule T) fun _ _ _ _ _ _ _ hx _ hy ↦
      supercommutator_mem_zderPiece_right T hx hy

/-- The pullback of `ZD(S)` inside `D(S)` is a graded submodule of `derLieSuperalgebra T`. -/
theorem isGradedSubmodule_zderComap_derSubmodule :
    let _ := decompositionSubGrading ℰ (isGradedSubmodule_derSubmodule T)
    IsGradedSubmodule (subGrading ℰ (derSubmodule T))
      ((zderSubmodule T).comap (derSubmodule T).subtype) := by
  let _ := decompositionSubGrading ℰ (isGradedSubmodule_derSubmodule T)
  dsimp only; rw [isGradedSubmodule_iff]; intro i x hx
  rw [Submodule.mem_comap, Submodule.coe_subtype, coe_proj_subGrading]
  exact isGradedSubmodule_zderSubmodule T i (x : S →ₗ[R] S) hx

/-- Subtype-level left Lie ideal property of `ZD(S)` inside `derLieSuperalgebra T`. -/
theorem derLieSuperalgebra_bracket_mem_zder_left {x y : ↥(derSubmodule T)}
    (hx : x ∈ (zderSubmodule T).comap (derSubmodule T).subtype) :
    (derLieSuperalgebra T).bracket x y ∈ (zderSubmodule T).comap (derSubmodule T).subtype := by
  rw [Submodule.mem_comap, Submodule.coe_subtype, coe_derLieSuperalgebra_bracket]
  exact bracket_mem_zderSubmodule_left T (x : S →ₗ[R] S) hx (y : S →ₗ[R] S) y.2

/-- Subtype-level right Lie ideal property of `ZD(S)` inside `derLieSuperalgebra T`. -/
theorem derLieSuperalgebra_bracket_mem_zder_right {x y : ↥(derSubmodule T)}
    (hy : y ∈ (zderSubmodule T).comap (derSubmodule T).subtype) :
    (derLieSuperalgebra T).bracket x y ∈ (zderSubmodule T).comap (derSubmodule T).subtype := by
  rw [Submodule.mem_comap, Submodule.coe_subtype, coe_derLieSuperalgebra_bracket]
  exact bracket_mem_zderSubmodule_right T (x : S →ₗ[R] S) x.2 (y : S →ₗ[R] S) hy

/-- The graded Lie superalgebra structure on `ZD(S)` (`subGrading ℰ (zderSubmodule T)`). -/
@[instance_reducible] def zderLieSuperalgebra :
    let _ := decompositionSubGrading ℰ (isGradedSubmodule_zderSubmodule T)
    LieSuperalgebra R (subGrading ℰ (zderSubmodule T)) :=
  let _ := LieSuperalgebra.ofGradedAlgebra ℰ
  LieSuperalgebra.subalgebra ℰ (isGradedSubmodule_zderSubmodule T)
    fun x hx y hy ↦ bracket_mem_zderSubmodule_left T x hx y (zderSubmodule_le_derSubmodule T hy)

end WithDecomposition
end CentralDerIdeal

/-! ### Identification `ZD_{(γ^s ξ^r)}(S) = D_{(γ^s ξ^r)}(S) ∩ C_{(γ^s ξ^r)}(S)` -/

section CentralDerInter
variable {R S : Type*} [CommRing R] [AddCommGroup S] [Module R S] {𝒮 : ZMod 2 → Submodule R S}
variable (T : BiHomSuperTrialgebra R 𝒮)

theorem IsCentralBiHomDer.toBiHomCentroid {T : BiHomSuperTrialgebra R 𝒮} {s r : ℕ} {k : ZMod 2}
    {δ : S →ₗ[R] S} (h : IsCentralBiHomDer T s r k δ) : IsBiHomCentroid T s r k δ := by
  rw [isCentralBiHomDer_def] at h; rw [isBiHomCentroid_def]
  refine ⟨h.1, h.2.1, fun _ d _ v j ↦ ?_⟩
  rcases h.2.2 d v j with ⟨h1, h2, h3⟩; rw [h1, h2, h3, smul_zero]; exact ⟨rfl, rfl⟩

theorem zderPiece_le_centroidPiece (s r : ℕ) (k : ZMod 2) :
    zderPiece T s r k ≤ centroidPiece T s r k :=
  fun _ h ↦ mem_centroidPiece_iff.mpr (mem_zderPiece_iff.mp h).toBiHomCentroid
theorem zderFixed_le_centroidFixed (s r : ℕ) : zderFixed T s r ≤ centroidFixed T s r := by
  rw [zderFixed_def, centroidFixed_def]
  exact sup_le_sup (zderPiece_le_centroidPiece T s r 0) (zderPiece_le_centroidPiece T s r 1)
theorem zderSubmodule_le_centroidSubmodule : zderSubmodule T ≤ centroidSubmodule T := by
  rw [zderSubmodule_eq_sup_biSup, centroidSubmodule_eq_sup_biSup]
  exact sup_biSup_mono (zderPiece_le_centroidPiece T)

section WithDecomposition
variable [DirectSum.Decomposition 𝒮]

/-- Characteristic-free equality `zderPiece T s r k = derPiece T s r k ⊓ centroidPiece T s r k`. -/
theorem zderPiece_eq_derPiece_inf_centroidPiece (s r : ℕ) (k : ZMod 2) :
    zderPiece T s r k = derPiece T s r k ⊓ centroidPiece T s r k := by
  ext δ; simp only [Submodule.mem_inf, mem_zderPiece_iff, mem_derPiece_iff, mem_centroidPiece_iff]
  refine ⟨fun h ↦ ⟨h.toBiHomDer, h.toBiHomCentroid⟩, fun ⟨hD, hC⟩ ↦ ?_⟩
  rw [isBiHomDer_def] at hD; rw [isBiHomCentroid_def] at hC; rw [isCentralBiHomDer_def]
  have hhom : ∀ {i : ZMod 2} {d : S}, d ∈ 𝒮 i → ∀ v : S, ∀ j : Fin 3,
      δ (triOp T j d v) = 0 ∧ triOp T j (δ d) (twistPow T s r v) = 0 ∧
        triOp T j (twistPow T s r d) (δ v) = 0 := by
    intro i d hd v j; have hl := hD.2.2 hd v j; rcases hC.2.2 hd v j with ⟨hc₁, hc₂⟩
    have hB : koszulSign k i • triOp T j (twistPow T s r d) (δ v) = 0 :=
      add_left_cancel (a := triOp T j (δ d) (twistPow T s r v))
        (by rw [add_zero]; exact hl.symm.trans hc₁)
    have hA : triOp T j (δ d) (twistPow T s r v) = 0 :=
      add_right_cancel (b := koszulSign k i • triOp T j (twistPow T s r d) (δ v))
        (by rw [zero_add]; exact hl.symm.trans hc₂)
    exact ⟨hc₁.trans hA, hA, units_smul_eq_zero_iff.mp hB⟩
  refine ⟨hD.1, hD.2.1, fun d v j ↦ ?_⟩
  rw [← proj_zero_add_proj_one 𝒮 d]
  rcases hhom (proj_mem 𝒮 0 d) v j with ⟨a0, b0, c0⟩
  rcases hhom (proj_mem 𝒮 1 d) v j with ⟨a1, b1, c1⟩
  simp only [map_add, LinearMap.add_apply, a0, a1, b0, b1, c0, c1, add_zero, and_self]

/-- Characteristic-free equality `ZD_{(γ^s ξ^r)}(S) = D_{(γ^s ξ^r)}(S) ∩ C_{(γ^s ξ^r)}(S)`. -/
theorem zderFixed_eq_derFixed_inf_centroidFixed (s r : ℕ) :
    zderFixed T s r = derFixed T s r ⊓ centroidFixed T s r := by
  rw [zderFixed_def, derFixed_def, centroidFixed_def,
    piece_sup_inf_piece_sup (homogeneousSubmodule (R := R) (S := R) 𝒮 𝒮)
      (derPiece_le_homogeneousSubmodule T s r) (centroidPiece_le_homogeneousSubmodule T s r),
    ← zderPiece_eq_derPiece_inf_centroidPiece, ← zderPiece_eq_derPiece_inf_centroidPiece]

end WithDecomposition
end CentralDerInter

/-! ### `[D(S), C(S)] ⊆ C(S)` and `C(S) · D(S) ⊆ D(S)` -/

section DerCentroidAction
variable {R S : Type*} [CommRing R] [AddCommGroup S] [Module R S] {𝒮 : ZMod 2 → Submodule R S}
variable (T : BiHomSuperTrialgebra R 𝒮)

/-- `supercommutator` maps `derPiece × centroidPiece` into `centroidPiece`. -/
theorem supercommutator_mem_centroidPiece_of_der_centroid
    {s₁ r₁ s₂ r₂ : ℕ} {k₁ k₂ : ZMod 2} {δ c : S →ₗ[R] S}
    (hδ : δ ∈ derPiece T s₁ r₁ k₁) (hc : c ∈ centroidPiece T s₂ r₂ k₂) :
    supercommutator k₁ k₂ δ c ∈ centroidPiece T (s₁ + s₂) (r₁ + r₂) (k₁ + k₂) := by
  rw [mem_derPiece_iff, isBiHomDer_def] at hδ
  rw [mem_centroidPiece_iff, isBiHomCentroid_def] at hc ⊢
  rcases hδ with ⟨hd₁, htw₁, hl⟩; rcases hc with ⟨hd₂, htw₂, hcent⟩
  refine ⟨isHomogeneous_supercommutator hd₁ hd₂, htw₁.supercommutator htw₂ k₁ k₂,
    fun i d hd v j ↦ ⟨?_, ?_⟩⟩
  · have h1 : δ (c (triOp T j d v)) = triOp T j (δ (c d)) (twistPow T (s₁ + s₂) (r₁ + r₂) v) +
        (koszulSign k₁ k₂ * koszulSign k₁ i) • c (triOp T j (twistPow T s₁ r₁ d) (δ v)) := by
      rw [(hcent hd v j).1, hl (hd₂.map_mem hd) _ j, ← twistPow_add_apply T s₁ r₁ s₂ r₂ v,
        htw₂.twistPow_apply, ← htw₁.twistPow_apply, ← (hcent (twistPow_mem T s₁ r₁ hd) (δ v) j).1,
        koszulSign_add_right, mul_comm (koszulSign k₁ i)]
    have h2 : koszulSign k₁ k₂ • c (δ (triOp T j d v)) =
        koszulSign k₁ k₂ • triOp T j (c (δ d)) (twistPow T (s₁ + s₂) (r₁ + r₂) v) +
          (koszulSign k₁ k₂ * koszulSign k₁ i) • c (triOp T j (twistPow T s₁ r₁ d) (δ v)) := by
      rw [hl hd v j, map_add, (hcent (hd₁.map_mem hd) _ j).1,
        ← twistPow_add_apply_swap T s₁ r₁ s₂ r₂ v, map_units_smul, smul_add, smul_smul]
    rw [supercommutator_linearMap_apply, h1, h2, add_sub_add_right_eq_sub,
      supercommutator_linearMap_apply, map_sub, LinearMap.sub_apply, op_units_smul_left]
  · have hc' := congrArg (fun z ↦ koszulSign k₁ k₂ • z)
      (hcent (hd₁.map_mem hd) (twistPow T s₁ r₁ v) j).2
    rw [smul_smul, koszul_cancel_right] at hc'
    have h1 : δ (c (triOp T j d v)) = koszulSign k₁ k₂ • c (triOp T j (δ d) (twistPow T s₁ r₁ v)) +
        koszulSign (k₁ + k₂) i • triOp T j (twistPow T (s₁ + s₂) (r₁ + r₂) d) (δ (c v)) := by
      rw [(hcent hd v j).2, map_units_smul, hl (twistPow_mem T s₂ r₂ hd) (c v) j, smul_add,
        ← twistPow_add_apply T s₁ r₁ s₂ r₂ d, ← htw₁.twistPow_apply, htw₂.twistPow_apply,
        ← hc', smul_smul, mul_comm (koszulSign k₂ i), ← koszulSign_add_left]
    have h2 : koszulSign k₁ k₂ • c (δ (triOp T j d v)) =
        koszulSign k₁ k₂ • c (triOp T j (δ d) (twistPow T s₁ r₁ v)) +
          koszulSign (k₁ + k₂) i • (koszulSign k₁ k₂ •
            triOp T j (twistPow T (s₁ + s₂) (r₁ + r₂) d) (c (δ v))) := by
      rw [hl hd v j, map_add, map_units_smul, (hcent (twistPow_mem T s₁ r₁ hd) (δ v) j).2,
        ← twistPow_add_apply_swap T s₁ r₁ s₂ r₂ d, smul_add, smul_smul, smul_smul, smul_smul,
        koszulSign_add_left]
      congr 1; congr 1; ac_rfl
    rw [supercommutator_linearMap_apply, h1, h2,
      show ∀ x y z : S, (x + y) - (x + z) = y - z from fun _ _ _ ↦ by abel,
      ← smul_sub, supercommutator_linearMap_apply, map_sub, op_units_smul_right]

/-- `supercommutator` maps `centroidPiece × derPiece` into `centroidPiece`. -/
theorem supercommutator_mem_centroidPiece_of_centroid_der
    {s₁ r₁ s₂ r₂ : ℕ} {k₁ k₂ : ZMod 2} {c δ : S →ₗ[R] S}
    (hc : c ∈ centroidPiece T s₁ r₁ k₁) (hδ : δ ∈ derPiece T s₂ r₂ k₂) :
    supercommutator k₁ k₂ c δ ∈ centroidPiece T (s₁ + s₂) (r₁ + r₂) (k₁ + k₂) := by
  have hswap := supercommutator_mem_centroidPiece_of_der_centroid T hδ hc
  rw [add_comm s₂ s₁, add_comm r₂ r₁, add_comm k₂ k₁] at hswap
  exact supercommutator_mem_of_swap hswap

/-- Composition maps `centroidPiece × derPiece` into `derPiece`. -/
theorem comp_mem_derPiece_of_centroid_der {s₁ r₁ s₂ r₂ : ℕ} {k₁ k₂ : ZMod 2} {c δ : S →ₗ[R] S}
    (hc : c ∈ centroidPiece T s₁ r₁ k₁) (hδ : δ ∈ derPiece T s₂ r₂ k₂) :
    c.comp δ ∈ derPiece T (s₁ + s₂) (r₁ + r₂) (k₁ + k₂) := by
  rw [mem_centroidPiece_iff, isBiHomCentroid_def] at hc
  rw [mem_derPiece_iff, isBiHomDer_def] at hδ ⊢
  rcases hc with ⟨hd₁, htw₁, hcent⟩; rcases hδ with ⟨hd₂, htw₂, hl⟩
  refine ⟨by simpa only [add_comm k₂ k₁] using hd₁.comp hd₂, htw₁.comp htw₂, fun i d hd v j ↦ ?_⟩
  simp only [LinearMap.comp_apply]
  rw [hl hd v j, map_add, (hcent (hd₂.map_mem hd) _ j).1, map_units_smul,
    (hcent (twistPow_mem T s₂ r₂ hd) (δ v) j).2, ← twistPow_add_apply T s₁ r₁ s₂ r₂ v,
    ← twistPow_add_apply T s₁ r₁ s₂ r₂ d, smul_smul, mul_comm (koszulSign k₂ i),
    ← koszulSign_add_left]

private def compBilin : (S →ₗ[R] S) →ₗ[R] (S →ₗ[R] S) →ₗ[R] (S →ₗ[R] S) :=
  LinearMap.mk₂ R LinearMap.comp
    (fun _ _ _ ↦ LinearMap.add_comp _ _ _) (fun _ _ _ ↦ LinearMap.smul_comp _ _ _)
    (fun _ _ _ ↦ LinearMap.comp_add _ _ _) (fun _ _ _ ↦ LinearMap.comp_smul _ _ _)

/-- Composition closure `C(S) · D(S) ⊆ D(S)`. -/
theorem comp_mem_derSubmodule_of_centroid_der :
    ∀ c ∈ centroidSubmodule T, ∀ δ ∈ derSubmodule T, c.comp δ ∈ derSubmodule T := by
  rw [centroidSubmodule_eq_sup_biSup, derSubmodule_eq_sup_biSup]
  exact bilinear_mem_sup_biSup_of_pieces (F := compBilin) fun _ _ _ _ _ _ _ hc _ hδ ↦
    mem_sup_biSup_of_mem (derPiece T) (comp_mem_derPiece_of_centroid_der T hc hδ)

section WithDecomposition
variable [DirectSum.Decomposition 𝒮]
local notation "ℰ" => homogeneousSubmodule (R := R) (S := R) 𝒮 𝒮

/-- Superbracket closure `[D(S), C(S)] ⊆ C(S)`. -/
theorem bracket_mem_centroidSubmodule_left : ∀ x ∈ derSubmodule T, ∀ y ∈ centroidSubmodule T,
    (LieSuperalgebra.ofGradedAlgebra ℰ).bracket x y ∈ centroidSubmodule T := by
  rw [derSubmodule_eq_sup_biSup, centroidSubmodule_eq_sup_biSup]
  exact bracket_mem_sup_biSup_of_pieces (derPiece_le_homogeneousSubmodule T)
    (centroidPiece_le_homogeneousSubmodule T) fun _ _ _ _ _ _ _ hx _ hy ↦
      supercommutator_mem_centroidPiece_of_der_centroid T hx hy

/-- Symmetric superbracket closure `[C(S), D(S)] ⊆ C(S)`. -/
theorem bracket_mem_centroidSubmodule_right : ∀ x ∈ centroidSubmodule T, ∀ y ∈ derSubmodule T,
    (LieSuperalgebra.ofGradedAlgebra ℰ).bracket x y ∈ centroidSubmodule T := by
  rw [centroidSubmodule_eq_sup_biSup, derSubmodule_eq_sup_biSup]
  exact bracket_mem_sup_biSup_of_pieces (centroidPiece_le_homogeneousSubmodule T)
    (derPiece_le_homogeneousSubmodule T) fun _ _ _ _ _ _ _ hx _ hy ↦
      supercommutator_mem_centroidPiece_of_centroid_der T hx hy

end WithDecomposition
end DerCentroidAction

/-! ### Quasicentroid and quasiderivation inclusions and supercommutator relations -/

section QuasiCentroidRelations
variable {R S : Type*} [CommRing R] [AddCommGroup S] [Module R S] {𝒮 : ZMod 2 → Submodule R S}
variable (T : BiHomSuperTrialgebra R 𝒮)

theorem centroidPiece_le_qcentroidPiece (s r : ℕ) (k : ZMod 2) :
    centroidPiece T s r k ≤ qcentroidPiece T s r k := fun _ h ↦ by
  rw [mem_centroidPiece_iff, isBiHomCentroid_def] at h
  rw [mem_qcentroidPiece_iff, isBiHomQuasiCentroid_def]
  exact ⟨h.1, h.2.1, fun _ _ hd v j ↦ (h.2.2 hd v j).1.symm.trans (h.2.2 hd v j).2⟩
theorem centroidFixed_le_qcentroidFixed (s r : ℕ) : centroidFixed T s r ≤ qcentroidFixed T s r := by
  rw [centroidFixed_def, qcentroidFixed_def]
  exact sup_le_sup (centroidPiece_le_qcentroidPiece T s r 0)
    (centroidPiece_le_qcentroidPiece T s r 1)
/-- `C(S) ⊆ QC(S)`. -/
theorem centroidSubmodule_le_qcentroidSubmodule : centroidSubmodule T ≤ qcentroidSubmodule T := by
  rw [centroidSubmodule_eq_sup_biSup, qcentroidSubmodule_eq_sup_biSup]
  exact sup_biSup_mono (centroidPiece_le_qcentroidPiece T)

/-- `supercommutator` maps `qderPiece × qcentroidPiece` into `qcentroidPiece`. -/
theorem supercommutator_mem_qcentroidPiece_of_qder_qcentroid
    {s₁ r₁ s₂ r₂ : ℕ} {k₁ k₂ : ZMod 2} {δ c : S →ₗ[R] S}
    (hδ : δ ∈ qderPiece T s₁ r₁ k₁) (hc : c ∈ qcentroidPiece T s₂ r₂ k₂) :
    supercommutator k₁ k₂ δ c ∈ qcentroidPiece T (s₁ + s₂) (r₁ + r₂) (k₁ + k₂) := by
  rw [mem_qderPiece_iff, isQuasiBiHomDer_def] at hδ
  rw [mem_qcentroidPiece_iff, isBiHomQuasiCentroid_def] at hc ⊢
  rcases hδ with ⟨hd₁, htw₁, δ', _, _, hqd⟩; rcases hc with ⟨hd₂, htw₂, hqc⟩
  refine ⟨isHomogeneous_supercommutator hd₁ hd₂, htw₁.supercommutator htw₂ k₁ k₂,
    fun i d hd v j ↦ ?_⟩
  have eq1 : δ' (triOp T j (c d) (twistPow T s₂ r₂ v)) =
      triOp T j (δ (c d)) (twistPow T (s₁ + s₂) (r₁ + r₂) v) +
        (koszulSign (k₁ + k₂) i * koszulSign k₁ k₂) •
          triOp T j (twistPow T (s₁ + s₂) (r₁ + r₂) d) (c (δ v)) := by
    rw [hqd (hd₂.map_mem hd) _ j, ← twistPow_add_apply T s₁ r₁ s₂ r₂ v, htw₂.twistPow_apply,
      ← htw₁.twistPow_apply, hqc (twistPow_mem T s₁ r₁ hd) (δ v) j,
      ← twistPow_add_apply_swap T s₁ r₁ s₂ r₂ d, smul_smul, koszulSign_add_right,
      koszulSign_add_left]
    congr 1; congr 1; ac_rfl
  have eq2 : koszulSign k₂ i • δ' (triOp T j (twistPow T s₂ r₂ d) (c v)) =
      koszulSign k₁ k₂ • triOp T j (c (δ d)) (twistPow T (s₁ + s₂) (r₁ + r₂) v) +
        koszulSign (k₁ + k₂) i • triOp T j (twistPow T (s₁ + s₂) (r₁ + r₂) d) (δ (c v)) := by
    have hc' := congrArg (fun z ↦ koszulSign k₁ k₂ • z)
      (hqc (hd₁.map_mem hd) (twistPow T s₁ r₁ v) j)
    rw [← twistPow_add_apply_swap T s₁ r₁ s₂ r₂ v, smul_smul, koszul_cancel_right] at hc'
    rw [hqd (twistPow_mem T s₂ r₂ hd) (c v) j, smul_add, ← htw₁.twistPow_apply,
      htw₂.twistPow_apply, ← hc', ← twistPow_add_apply T s₁ r₁ s₂ r₂ d, smul_smul,
      mul_comm (koszulSign k₂ i), ← koszulSign_add_left]
  have heq : δ' (triOp T j (c d) (twistPow T s₂ r₂ v)) =
      koszulSign k₂ i • δ' (triOp T j (twistPow T s₂ r₂ d) (c v)) := by
    rw [hqc hd v j, map_units_smul]
  rw [eq1, eq2] at heq
  have hsub : triOp T j (δ (c d)) (twistPow T (s₁ + s₂) (r₁ + r₂) v) -
        koszulSign k₁ k₂ • triOp T j (c (δ d)) (twistPow T (s₁ + s₂) (r₁ + r₂) v) =
      koszulSign (k₁ + k₂) i • triOp T j (twistPow T (s₁ + s₂) (r₁ + r₂) d) (δ (c v)) -
        (koszulSign (k₁ + k₂) i * koszulSign k₁ k₂) •
          triOp T j (twistPow T (s₁ + s₂) (r₁ + r₂) d) (c (δ v)) :=
    sub_eq_zero.mp (by convert sub_eq_zero.mpr heq using 1; abel)
  simpa only [supercommutator_linearMap_apply, map_sub, LinearMap.sub_apply, op_units_smul_left,
    op_units_smul_right, smul_sub, smul_smul] using hsub

/-- `supercommutator` maps `qcentroidPiece × qderPiece` into `qcentroidPiece`. -/
theorem supercommutator_mem_qcentroidPiece_of_qcentroid_qder
    {s₁ r₁ s₂ r₂ : ℕ} {k₁ k₂ : ZMod 2} {c δ : S →ₗ[R] S}
    (hc : c ∈ qcentroidPiece T s₁ r₁ k₁) (hδ : δ ∈ qderPiece T s₂ r₂ k₂) :
    supercommutator k₁ k₂ c δ ∈ qcentroidPiece T (s₁ + s₂) (r₁ + r₂) (k₁ + k₂) := by
  have hswap := supercommutator_mem_qcentroidPiece_of_qder_qcentroid T hδ hc
  rw [add_comm s₂ s₁, add_comm r₂ r₁, add_comm k₂ k₁] at hswap
  exact supercommutator_mem_of_swap hswap

/-- Every `(γ^s ξ^r)`-centroid element `c` lies in `qderPiece` with companion `δ' = (2 : R) • c`. -/
theorem centroidPiece_le_qderPiece (s r : ℕ) (k : ZMod 2) :
    centroidPiece T s r k ≤ qderPiece T s r k := fun c hc ↦ by
  rw [mem_centroidPiece_iff, isBiHomCentroid_def] at hc
  rw [mem_qderPiece_iff, isQuasiBiHomDer_def]
  refine ⟨hc.1, hc.2.1, (2 : R) • c, hc.1.smul (2 : R), hc.2.1.smul (2 : R), fun _ _ hd v j ↦ ?_⟩
  rw [LinearMap.smul_apply, two_smul]
  exact congrArg₂ (· + ·) (hc.2.2 hd v j).1 (hc.2.2 hd v j).2
theorem centroidFixed_le_qderFixed (s r : ℕ) : centroidFixed T s r ≤ qderFixed T s r := by
  rw [centroidFixed_def, qderFixed_def]
  exact sup_le_sup (centroidPiece_le_qderPiece T s r 0) (centroidPiece_le_qderPiece T s r 1)
/-- `C(S) ⊆ QD(S)`. -/
theorem centroidSubmodule_le_qderSubmodule : centroidSubmodule T ≤ qderSubmodule T := by
  rw [centroidSubmodule_eq_sup_biSup, qderSubmodule_eq_sup_biSup]
  exact sup_biSup_mono (centroidPiece_le_qderPiece T)

/-- `supercommutator` maps `qcentroidPiece × qcentroidPiece` into `qderPiece` (with `δ' = 0`). -/
theorem supercommutator_mem_qderPiece_of_qcentroid
    {s₁ r₁ s₂ r₂ : ℕ} {k₁ k₂ : ZMod 2} {c₁ c₂ : S →ₗ[R] S}
    (hc₁ : c₁ ∈ qcentroidPiece T s₁ r₁ k₁) (hc₂ : c₂ ∈ qcentroidPiece T s₂ r₂ k₂) :
    supercommutator k₁ k₂ c₁ c₂ ∈ qderPiece T (s₁ + s₂) (r₁ + r₂) (k₁ + k₂) := by
  rw [mem_qcentroidPiece_iff, isBiHomQuasiCentroid_def] at hc₁ hc₂
  rw [mem_qderPiece_iff, isQuasiBiHomDer_def]
  rcases hc₁ with ⟨hd₁, htw₁, hqc₁⟩; rcases hc₂ with ⟨hd₂, htw₂, hqc₂⟩
  refine ⟨isHomogeneous_supercommutator hd₁ hd₂, htw₁.supercommutator htw₂ k₁ k₂,
    0, isHomogeneous_zero 𝒮 𝒮 (k₁ + k₂), commutesTwists_zero T, fun i d hd v j ↦ ?_⟩
  have h12 : triOp T j (c₁ (c₂ d)) (twistPow T (s₁ + s₂) (r₁ + r₂) v) =
      (koszulSign (k₁ + k₂) i * koszulSign k₁ k₂) •
        triOp T j (twistPow T (s₁ + s₂) (r₁ + r₂) d) (c₂ (c₁ v)) := by
    rw [twistPow_add_apply T s₁ r₁ s₂ r₂ v, hqc₁ (hd₂.map_mem hd) _ j, htw₂.twistPow_apply,
      ← htw₁.twistPow_apply, hqc₂ (twistPow_mem T s₁ r₁ hd) (c₁ v) j,
      ← twistPow_add_apply_swap T s₁ r₁ s₂ r₂ d, smul_smul, koszulSign_add_right,
      koszulSign_add_left]
    congr 1; ac_rfl
  have h21 : koszulSign k₁ k₂ • triOp T j (c₂ (c₁ d)) (twistPow T (s₁ + s₂) (r₁ + r₂) v) =
      koszulSign (k₁ + k₂) i • triOp T j (twistPow T (s₁ + s₂) (r₁ + r₂) d) (c₁ (c₂ v)) := by
    rw [twistPow_add_apply_swap T s₁ r₁ s₂ r₂ v, hqc₂ (hd₁.map_mem hd) _ j, htw₁.twistPow_apply,
      ← htw₂.twistPow_apply, hqc₁ (twistPow_mem T s₂ r₂ hd) (c₂ v) j,
      ← twistPow_add_apply T s₁ r₁ s₂ r₂ d, smul_smul, smul_smul, koszul_cancel_swap]
  rw [LinearMap.zero_apply, supercommutator_linearMap_apply, map_sub, LinearMap.sub_apply,
    op_units_smul_left, h12, h21, supercommutator_linearMap_apply, map_sub, op_units_smul_right,
    smul_sub, smul_smul]
  abel

/-- Every `(γ^s ξ^r)`-quasicentroid element `c` lies in `gderPiece` (`δ' = -c`, `δ'' = 0`). -/
theorem qcentroidPiece_le_gderPiece (s r : ℕ) (k : ZMod 2) :
    qcentroidPiece T s r k ≤ gderPiece T s r k := fun c hc ↦ by
  rw [mem_qcentroidPiece_iff, isBiHomQuasiCentroid_def] at hc
  rw [mem_gderPiece_iff, isGenBiHomDer_def]
  refine ⟨hc.1, hc.2.1, -c, 0, hc.1.neg, hc.2.1.neg, isHomogeneous_zero 𝒮 𝒮 k,
    commutesTwists_zero T, fun _ _ hd v j ↦ ?_⟩
  rw [LinearMap.zero_apply, LinearMap.neg_apply, map_neg, smul_neg, hc.2.2 hd v j, add_neg_cancel]
theorem qcentroidFixed_le_gderFixed (s r : ℕ) : qcentroidFixed T s r ≤ gderFixed T s r := by
  rw [qcentroidFixed_def, gderFixed_def]
  exact sup_le_sup (qcentroidPiece_le_gderPiece T s r 0) (qcentroidPiece_le_gderPiece T s r 1)
theorem qcentroidSubmodule_le_gderSubmodule : qcentroidSubmodule T ≤ gderSubmodule T := by
  rw [qcentroidSubmodule_eq_sup_biSup, gderSubmodule_eq_sup_biSup]
  exact sup_biSup_mono (qcentroidPiece_le_gderPiece T)
theorem qderFixed_sup_qcentroidFixed_le_gderFixed (s r : ℕ) :
    qderFixed T s r ⊔ qcentroidFixed T s r ≤ gderFixed T s r :=
  sup_le (qderFixed_le_gderFixed T s r) (qcentroidFixed_le_gderFixed T s r)
/-- `QD(S) + QC(S) ⊆ GD(S)`. -/
theorem qderSubmodule_sup_qcentroidSubmodule_le_gderSubmodule :
    qderSubmodule T ⊔ qcentroidSubmodule T ≤ gderSubmodule T :=
  sup_le (qderSubmodule_le_gderSubmodule T) (qcentroidSubmodule_le_gderSubmodule T)

section WithDecomposition
variable [DirectSum.Decomposition 𝒮]
local notation "ℰ" => homogeneousSubmodule (R := R) (S := R) 𝒮 𝒮

/-- Superbracket closure `[QD(S), QC(S)] ⊆ QC(S)`. -/
theorem bracket_mem_qcentroidSubmodule_left : ∀ x ∈ qderSubmodule T, ∀ y ∈ qcentroidSubmodule T,
    (LieSuperalgebra.ofGradedAlgebra ℰ).bracket x y ∈ qcentroidSubmodule T := by
  rw [qderSubmodule_eq_sup_biSup, qcentroidSubmodule_eq_sup_biSup]
  exact bracket_mem_sup_biSup_of_pieces (qderPiece_le_homogeneousSubmodule T)
    (qcentroidPiece_le_homogeneousSubmodule T) fun _ _ _ _ _ _ _ hx _ hy ↦
      supercommutator_mem_qcentroidPiece_of_qder_qcentroid T hx hy

/-- Symmetric superbracket closure `[QC(S), QD(S)] ⊆ QC(S)`. -/
theorem bracket_mem_qcentroidSubmodule_right : ∀ x ∈ qcentroidSubmodule T, ∀ y ∈ qderSubmodule T,
    (LieSuperalgebra.ofGradedAlgebra ℰ).bracket x y ∈ qcentroidSubmodule T := by
  rw [qcentroidSubmodule_eq_sup_biSup, qderSubmodule_eq_sup_biSup]
  exact bracket_mem_sup_biSup_of_pieces (qcentroidPiece_le_homogeneousSubmodule T)
    (qderPiece_le_homogeneousSubmodule T) fun _ _ _ _ _ _ _ hx _ hy ↦
      supercommutator_mem_qcentroidPiece_of_qcentroid_qder T hx hy

/-- Superbracket closure `[QC(S), QC(S)] ⊆ QD(S)`. -/
theorem bracket_mem_qderSubmodule_of_qcentroid :
    ∀ x ∈ qcentroidSubmodule T, ∀ y ∈ qcentroidSubmodule T,
      (LieSuperalgebra.ofGradedAlgebra ℰ).bracket x y ∈ qderSubmodule T := by
  rw [qcentroidSubmodule_eq_sup_biSup, qderSubmodule_eq_sup_biSup]
  exact bracket_mem_sup_biSup_of_pieces (qcentroidPiece_le_homogeneousSubmodule T)
    (qcentroidPiece_le_homogeneousSubmodule T) fun _ _ _ _ _ _ _ hx _ hy ↦
      supercommutator_mem_qderPiece_of_qcentroid T hx hy

end WithDecomposition
end QuasiCentroidRelations

/-! ### Direct sum `D_{(γ^s ξ^r)}(S) ⊕ C_{(γ^s ξ^r)}(S) ⊆ QD_{(γ^s ξ^r)}(S)` for trivial center -/

section TrivialCenterDirectSum
variable {R S : Type*} [CommRing R] [AddCommGroup S] [Module R S] {𝒮 : ZMod 2 → Submodule R S}

private lemma surjective_pow {f : S →ₗ[R] S} (hf : Function.Surjective f) (n : ℕ) :
    Function.Surjective (f ^ n) := by
  induction n with
  | zero => rw [pow_zero, Module.End.one_eq_id]; exact Function.surjective_id
  | succ n ih => rw [pow_succ, Module.End.mul_eq_comp]; exact ih.comp hf

theorem surjective_twistPow {T : BiHomSuperTrialgebra R 𝒮}
    (hγ : Function.Surjective T.gamma) (hξ : Function.Surjective T.xi) (s r : ℕ) :
    Function.Surjective (twistPow T s r) := by
  rw [twistPow_def, Module.End.mul_eq_comp]; exact (surjective_pow hγ s).comp (surjective_pow hξ r)

theorem zderPiece_eq_bot_of_center_eq_bot {T : BiHomSuperTrialgebra R 𝒮} {s r : ℕ} (k : ZMod 2)
    (hZ : centerSubmodule T = ⊥) (hτ : Function.Surjective (twistPow T s r)) :
    zderPiece T s r k = ⊥ := by
  rw [eq_bot_iff]; intro δ hδ; rw [Submodule.mem_bot]; ext x; simp only [LinearMap.zero_apply]
  have hmem : δ x ∈ centerSubmodule T := by
    rw [mem_centerSubmodule_iff]; intro a; rcases hτ a with ⟨b, rfl⟩
    rw [mem_zderPiece_iff, isCentralBiHomDer_iff] at hδ
    exact ⟨(hδ.2.2.2 x b).1.2.1, (hδ.2.2.2 b x).1.2.2, (hδ.2.2.2 x b).2.1.2.1,
      (hδ.2.2.2 b x).2.1.2.2, (hδ.2.2.2 x b).2.2.2.1, (hδ.2.2.2 b x).2.2.2.2⟩
  rwa [hZ, Submodule.mem_bot] at hmem

theorem zderFixed_eq_bot_of_center_eq_bot {T : BiHomSuperTrialgebra R 𝒮} {s r : ℕ}
    (hZ : centerSubmodule T = ⊥) (hτ : Function.Surjective (twistPow T s r)) :
    zderFixed T s r = ⊥ := by
  rw [zderFixed_def, zderPiece_eq_bot_of_center_eq_bot 0 hZ hτ,
    zderPiece_eq_bot_of_center_eq_bot 1 hZ hτ, bot_sup_eq]

theorem injective_gamma_of_bihomCenterSubmodule_eq_bot {T : BiHomSuperTrialgebra R 𝒮}
    (hZ : bihomCenterSubmodule T = ⊥) : Function.Injective T.gamma :=
  LinearMap.ker_eq_bot.mp <| eq_bot_iff.mpr fun x hx ↦ by
    have h0 : T.gamma (T.xi x) = 0 := by rw [T.gamma_xi_apply, LinearMap.mem_ker.mp hx, map_zero]
    have hm : x ∈ bihomCenterSubmodule T := mem_bihomCenterSubmodule_iff.mpr fun _ ↦ by simp [h0]
    rwa [hZ] at hm

theorem injective_xi_of_bihomCenterSubmodule_eq_bot {T : BiHomSuperTrialgebra R 𝒮}
    (hZ : bihomCenterSubmodule T = ⊥) : Function.Injective T.xi :=
  LinearMap.ker_eq_bot.mp <| eq_bot_iff.mpr fun x hx ↦ by
    have h0 : T.gamma (T.xi x) = 0 := by rw [LinearMap.mem_ker.mp hx, map_zero]
    have hm : x ∈ bihomCenterSubmodule T := mem_bihomCenterSubmodule_iff.mpr fun _ ↦ by simp [h0]
    rwa [hZ] at hm

section WithDecomposition
variable [DirectSum.Decomposition 𝒮]

theorem disjoint_derFixed_centroidFixed_of_surjective_twistPow {T : BiHomSuperTrialgebra R 𝒮}
    {s r : ℕ} (hZ : centerSubmodule T = ⊥) (hτ : Function.Surjective (twistPow T s r)) :
    Disjoint (derFixed T s r) (centroidFixed T s r) ∧
      derFixed T s r ⊔ centroidFixed T s r ≤ qderFixed T s r :=
  ⟨disjoint_iff.mpr <| by
      rw [← zderFixed_eq_derFixed_inf_centroidFixed, zderFixed_eq_bot_of_center_eq_bot hZ hτ],
   sup_le (derFixed_le_qderFixed T s r) (centroidFixed_le_qderFixed T s r)⟩

/-- At weight `(0, 0)`, `Z(S) = ⊥` implies `Disjoint (derFixed T 0 0) (centroidFixed T 0 0)` and
`derFixed T 0 0 ⊔ centroidFixed T 0 0 ≤ qderFixed T 0 0`. -/
theorem disjoint_derFixed_centroidFixed_zero_zero {T : BiHomSuperTrialgebra R 𝒮}
    (hZ : centerSubmodule T = ⊥) : Disjoint (derFixed T 0 0) (centroidFixed T 0 0) ∧
      derFixed T 0 0 ⊔ centroidFixed T 0 0 ≤ qderFixed T 0 0 :=
  disjoint_derFixed_centroidFixed_of_surjective_twistPow hZ
    (by rw [twistPow_zero_zero]; exact Function.surjective_id)

/-- For any `(s, r)`, if `Z(S) = ⊥` and `T.gamma`, `T.xi` are surjective, then `derFixed T s r`
and `centroidFixed T s r` are disjoint and their sum lies in `qderFixed T s r`. -/
theorem disjoint_derFixed_centroidFixed {T : BiHomSuperTrialgebra R 𝒮} (s r : ℕ)
    (hZ : centerSubmodule T = ⊥) (hγ : Function.Surjective T.gamma)
    (hξ : Function.Surjective T.xi) : Disjoint (derFixed T s r) (centroidFixed T s r) ∧
      derFixed T s r ⊔ centroidFixed T s r ≤ qderFixed T s r :=
  disjoint_derFixed_centroidFixed_of_surjective_twistPow hZ (surjective_twistPow hγ hξ s r)

/-- BiHom-center version at weight `(0, 0)` for multiplicative `T` with surjective twists. -/
theorem disjoint_derFixed_centroidFixed_zero_zero_of_bihomCenter_eq_bot
    {T : BiHomSuperTrialgebra R 𝒮} (hT : T.IsMultiplicative) (hγ : Function.Surjective T.gamma)
    (hξ : Function.Surjective T.xi) (hZ : bihomCenterSubmodule T = ⊥) :
    Disjoint (derFixed T 0 0) (centroidFixed T 0 0) ∧
      derFixed T 0 0 ⊔ centroidFixed T 0 0 ≤ qderFixed T 0 0 :=
  disjoint_derFixed_centroidFixed_zero_zero
    ((bihomCenterSubmodule_eq_centerSubmodule_of_bijective hT
      ⟨injective_gamma_of_bihomCenterSubmodule_eq_bot hZ, hγ⟩
      ⟨injective_xi_of_bihomCenterSubmodule_eq_bot hZ, hξ⟩).symm.trans hZ)

/-- BiHom-center version at arbitrary weight `(s, r)` for multiplicative `T` with surjective
twists. -/
theorem disjoint_derFixed_centroidFixed_of_bihomCenter_eq_bot
    {T : BiHomSuperTrialgebra R 𝒮} (s r : ℕ) (hT : T.IsMultiplicative)
    (hγ : Function.Surjective T.gamma) (hξ : Function.Surjective T.xi)
    (hZ : bihomCenterSubmodule T = ⊥) : Disjoint (derFixed T s r) (centroidFixed T s r) ∧
      derFixed T s r ⊔ centroidFixed T s r ≤ qderFixed T s r :=
  disjoint_derFixed_centroidFixed s r
    ((bihomCenterSubmodule_eq_centerSubmodule_of_bijective hT
      ⟨injective_gamma_of_bihomCenterSubmodule_eq_bot hZ, hγ⟩
      ⟨injective_xi_of_bihomCenterSubmodule_eq_bot hZ, hξ⟩).symm.trans hZ)
    hγ hξ

/-- When `T.gamma = LinearMap.id` and `T.xi = LinearMap.id`, `Z(S) = ⊥` implies global
disjointness `Disjoint (derSubmodule T) (centroidSubmodule T)` and
`derSubmodule T ⊔ centroidSubmodule T ≤ qderSubmodule T`. -/
theorem disjoint_derSubmodule_centroidSubmodule_of_id {T : BiHomSuperTrialgebra R 𝒮}
    (hγ : T.gamma = LinearMap.id) (hξ : T.xi = LinearMap.id) (hZ : centerSubmodule T = ⊥) :
    Disjoint (derSubmodule T) (centroidSubmodule T) ∧
      derSubmodule T ⊔ centroidSubmodule T ≤ qderSubmodule T := by
  have htw : ∀ s r, twistPow T s r = twistPow T 0 0 := fun s r ↦ by
    rw [twistPow_def, hγ, hξ, ← Module.End.one_eq_id, one_pow, one_pow, mul_one,
      twistPow_zero_zero, Module.End.one_eq_id]
  have hd : derSubmodule T ≤ derFixed T 0 0 :=
    derSubmodule_le_iff.mpr fun s r k δ hδ ↦ derPiece_le_derFixed T 0 0 k <| by
      rw [mem_derPiece_iff, isBiHomDer_def] at hδ ⊢; rwa [htw s r] at hδ
  have hc : centroidSubmodule T ≤ centroidFixed T 0 0 :=
    centroidSubmodule_le_iff.mpr fun s r k δ hδ ↦ centroidPiece_le_centroidFixed T 0 0 k <| by
      rw [mem_centroidPiece_iff, isBiHomCentroid_def] at hδ ⊢; rwa [htw s r] at hδ
  exact ⟨(disjoint_derFixed_centroidFixed_zero_zero hZ).1.mono hd hc,
    sup_le (derSubmodule_le_qderSubmodule T) (centroidSubmodule_le_qderSubmodule T)⟩

end WithDecomposition
end TrivialCenterDirectSum

/-! ### Section 3 Joint Non-Vacuity and Sharpness Witnesses -/

section Witnesses

section GeneralCentroid
variable {R S : Type*} [CommRing R] [AddCommGroup S] [Module R S] {𝒮 : ZMod 2 → Submodule R S}

theorem id_mem_centroidPiece_zero_zero (T : BiHomSuperTrialgebra R 𝒮) :
    LinearMap.id ∈ centroidPiece T 0 0 0 := by
  rw [mem_centroidPiece_iff, isBiHomCentroid_def]
  refine ⟨isHomogeneous_id 𝒮, commutesTwists_id T, fun _ _ _ _ _ ↦ ?_⟩
  simp only [LinearMap.id_apply, twistPow_zero_zero, koszulSign_zero_left, one_smul, and_self]

theorem gamma_mem_centroidPiece_one_zero {T : BiHomSuperTrialgebra R 𝒮} (hT : T.IsMultiplicative) :
    T.gamma ∈ centroidPiece T 1 0 0 := by
  have htw : twistPow T 1 0 = T.gamma := by rw [twistPow_def, pow_one, pow_zero, mul_one]
  rw [mem_centroidPiece_iff, isBiHomCentroid_iff]
  refine ⟨T.even_gamma, rfl, T.gamma_comp_xi.symm, fun _ _ _ _ ↦ ?_⟩
  simp only [htw, koszulSign_zero_left, one_smul, hT.gamma_dashv, hT.gamma_vdash, hT.gamma_botOp,
    and_self]
end GeneralCentroid

section DualNumDerivations
variable (R : Type*) [CommRing R]

/-- Even `(0, 0)`-derivation projecting onto the odd dual-number coordinates
`((a₀, a₁), (b₀, b₁)) ↦ ((0, a₁), (0, b₁))`. -/
def dualNumEvenDeriv : ((R × R) × (R × R)) →ₗ[R] ((R × R) × (R × R)) where
  toFun x := ((0, x.1.2), (0, x.2.2))
  map_add' _ _ := Prod.ext (Prod.ext (add_zero 0).symm rfl) (Prod.ext (add_zero 0).symm rfl)
  map_smul' r _ := Prod.ext (Prod.ext (smul_zero r).symm rfl) (Prod.ext (smul_zero r).symm rfl)
@[simp, grind =] theorem dualNumEvenDeriv_apply (x : (R × R) × (R × R)) :
    dualNumEvenDeriv R x = ((0, x.1.2), (0, x.2.2)) := by rfl

theorem isHomogeneous_zero_dualNumEvenDeriv : IsHomogeneous (dualNumEvenDeriv R)
    (directProdGrading R (prodGrading R R R) (prodGrading R R R))
    (directProdGrading R (prodGrading R R R) (prodGrading R R R)) 0 :=
  TauCeti.LinearMap.isHomogeneous_def.mpr fun i _ hx ↦ by
    rw [mem_directProdGrading_iff] at hx; rw [add_zero, mem_directProdGrading_iff]
    rcases eq_zero_or_eq_one i with rfl | rfl <;> simp_all

theorem commutesTwists_dualNumEvenDeriv (u v : R) :
    CommutesTwists (twistDualNumTrialgebra R u v) (dualNumEvenDeriv R) :=
  commutesTwists_iff.mpr ⟨LinearMap.ext fun _ ↦ by ext <;> simp,
    LinearMap.ext fun _ ↦ by ext <;> simp⟩

private lemma dualNumEven_pair_leibniz (u v : R) (a b : R × R) :
    ((0 : R), (dualNumMul R (a.1, u • a.2) (b.1, v • b.2)).2) =
      dualNumMul R (0, u • a.2) (b.1, v • b.2) + dualNumMul R (a.1, u • a.2) (0, v • b.2) :=
  Prod.ext (by simp) (by simp only [dualNumMul_apply, Prod.snd_add, smul_eq_mul]; ring)

/-- `dualNumEvenDeriv R` is an even `(0, 0)`-derivation of `twistDualNumTrialgebra R u v`. -/
theorem dualNumEvenDeriv_mem_derPiece (u v : R) :
    dualNumEvenDeriv R ∈ derPiece (twistDualNumTrialgebra R u v) 0 0 0 := by
  rw [mem_derPiece_iff, isBiHomDer_iff]
  have hc := commutesTwists_iff.mp (commutesTwists_dualNumEvenDeriv R u v)
  refine ⟨isHomogeneous_zero_dualNumEvenDeriv R, hc.1, hc.2, fun _ d _ w ↦ ?_⟩
  simp only [twistPow_zero_zero, LinearMap.id_apply, koszulSign_zero_left, one_smul,
    twistDualNumTrialgebra_dashv_apply, twistDualNumTrialgebra_vdash_apply,
    twistDualNumTrialgebra_botOp_apply, stdDualNumTrialgebra_dashv_apply,
    stdDualNumTrialgebra_vdash_apply, stdDualNumTrialgebra_botOp_apply, dualNumScale_apply,
    dualNumEvenDeriv_apply]
  have hp := fun a b ↦ by simpa only [smul_zero] using dualNumEven_pair_leibniz R u v a b
  exact ⟨Prod.ext (hp d.1 w.1) (hp d.2 w.1), Prod.ext (hp d.1 w.1) (hp d.1 w.2),
    Prod.ext (hp d.1 w.1) (hp d.2 w.2)⟩

theorem dualNumEvenDeriv_mem_derPiece_stdDualNumTrialgebra :
    dualNumEvenDeriv R ∈ derPiece (stdDualNumTrialgebra R).toBiHomSuperTrialgebra 0 0 0 := by
  rw [mem_derPiece_iff, isBiHomDer_iff]
  refine ⟨isHomogeneous_zero_dualNumEvenDeriv R, by simp, by simp, fun _ d _ w ↦ ?_⟩
  have hp := fun a b : R × R ↦ by simpa only [one_smul] using dualNumEven_pair_leibniz R 1 1 a b
  simp only [twistPow_zero_zero, LinearMap.id_apply, koszulSign_zero_left, one_smul,
    AssocSuperTrialgebra.toBiHomSuperTrialgebra_dashv,
    AssocSuperTrialgebra.toBiHomSuperTrialgebra_vdash,
    AssocSuperTrialgebra.toBiHomSuperTrialgebra_botOp, stdDualNumTrialgebra_dashv_apply,
    stdDualNumTrialgebra_vdash_apply, stdDualNumTrialgebra_botOp_apply, dualNumEvenDeriv_apply]
  exact ⟨Prod.ext (hp d.1 w.1) (hp d.2 w.1), Prod.ext (hp d.1 w.1) (hp d.1 w.2),
    Prod.ext (hp d.1 w.1) (hp d.2 w.2)⟩

theorem dualNumEvenDeriv_ne_zero [Nontrivial R] : dualNumEvenDeriv R ≠ 0 := fun h ↦
  one_ne_zero (congrArg (fun z ↦ z.1.2) (LinearMap.congr_fun h (((0 : R), 1), (0, 0))))

/-- Odd `(0, 0)`-superderivation `((a₀, a₁), (b₀, b₁)) ↦ ((a₁, 0), (b₁, 0))` on
`stdDualNumTrialgebra R`. -/
def dualNumOddDeriv : ((R × R) × (R × R)) →ₗ[R] ((R × R) × (R × R)) where
  toFun x := ((x.1.2, 0), (x.2.2, 0))
  map_add' _ _ := Prod.ext (Prod.ext rfl (add_zero 0).symm) (Prod.ext rfl (add_zero 0).symm)
  map_smul' r _ := Prod.ext (Prod.ext rfl (smul_zero r).symm) (Prod.ext rfl (smul_zero r).symm)
@[simp, grind =] theorem dualNumOddDeriv_apply (x : (R × R) × (R × R)) :
    dualNumOddDeriv R x = ((x.1.2, 0), (x.2.2, 0)) := by rfl

theorem isHomogeneous_one_dualNumOddDeriv : IsHomogeneous (dualNumOddDeriv R)
    (directProdGrading R (prodGrading R R R) (prodGrading R R R))
    (directProdGrading R (prodGrading R R R) (prodGrading R R R)) 1 :=
  TauCeti.LinearMap.isHomogeneous_def.mpr fun i _ hx ↦ by
    rw [mem_directProdGrading_iff] at hx ⊢
    rcases eq_zero_or_eq_one i with rfl | rfl
    · simp_all
    · rw [show (1 : ZMod 2) + 1 = 0 by decide]; simp

private lemma dualNumOdd_pair_leibniz {i : ZMod 2} {a : R × R}
    (ha : a ∈ prodGrading R R R i) (b : R × R) : ((dualNumMul R a b).2, (0 : R)) =
      dualNumMul R (a.2, 0) b + koszulSign 1 i • dualNumMul R a (b.2, 0) := by
  rcases eq_zero_or_eq_one i with rfl | rfl
  · rw [mem_prodGrading_zero_iff] at ha; ext <;> simp [ha, koszulSign_zero_right]
  · rw [mem_prodGrading_one_iff] at ha; ext <;> simp [ha, koszulSign_one_one]

/-- `dualNumOddDeriv R` is an odd `(0, 0)`-derivation of
`(stdDualNumTrialgebra R).toBiHomSuperTrialgebra`. -/
theorem dualNumOddDeriv_mem_derPiece :
    dualNumOddDeriv R ∈ derPiece (stdDualNumTrialgebra R).toBiHomSuperTrialgebra 0 0 1 := by
  rw [mem_derPiece_iff, isBiHomDer_iff]
  refine ⟨isHomogeneous_one_dualNumOddDeriv R, by simp, by simp, fun _ d hd w ↦ ?_⟩
  rcases (mem_directProdGrading_iff R).mp hd with ⟨hd₁, hd₂⟩
  simp only [twistPow_zero_zero, LinearMap.id_apply,
    AssocSuperTrialgebra.toBiHomSuperTrialgebra_dashv,
    AssocSuperTrialgebra.toBiHomSuperTrialgebra_vdash,
    AssocSuperTrialgebra.toBiHomSuperTrialgebra_botOp, stdDualNumTrialgebra_dashv_apply,
    stdDualNumTrialgebra_vdash_apply, stdDualNumTrialgebra_botOp_apply, dualNumOddDeriv_apply]
  exact ⟨Prod.ext (dualNumOdd_pair_leibniz R hd₁ w.1) (dualNumOdd_pair_leibniz R hd₂ w.1),
    Prod.ext (dualNumOdd_pair_leibniz R hd₁ w.1) (dualNumOdd_pair_leibniz R hd₁ w.2),
    Prod.ext (dualNumOdd_pair_leibniz R hd₁ w.1) (dualNumOdd_pair_leibniz R hd₂ w.2)⟩

theorem dualNumOddDeriv_ne_zero [Nontrivial R] : dualNumOddDeriv R ≠ 0 := fun h ↦
  one_ne_zero (congrArg (fun z ↦ z.1.1) (LinearMap.congr_fun h (((0 : R), 1), (0, 0))))

theorem supercommutator_dualNumEvenDeriv_dualNumOddDeriv :
    supercommutator 0 1 (dualNumEvenDeriv R) (dualNumOddDeriv R) = -dualNumOddDeriv R :=
  LinearMap.ext fun _ ↦ by
    rw [supercommutator_linearMap_apply, koszulSign_zero_left, one_smul]; ext <;> simp

theorem supercommutator_dualNumEvenDeriv_dualNumOddDeriv_ne_zero [Nontrivial R] :
    supercommutator 0 1 (dualNumEvenDeriv R) (dualNumOddDeriv R) ≠ 0 := by
  rw [supercommutator_dualNumEvenDeriv_dualNumOddDeriv, neg_ne_zero]
  exact dualNumOddDeriv_ne_zero R
end DualNumDerivations

section RationalNonVacuity

/-- The untwisted center of `twistDualNumTrialgebra ℚ 2 3` is trivial (`⊥`). -/
theorem centerSubmodule_twistDualNumTrialgebra_eq_bot :
    centerSubmodule (twistDualNumTrialgebra ℚ 2 3) = ⊥ := by
  rw [eq_bot_iff]; intro x hx; rw [Submodule.mem_bot]
  exact eq_zero_of_botOp_one_zero_twistDualNumTrialgebra
    ((mem_centerSubmodule_iff.mp hx (((1 : ℚ), 0), (1, 0))).2.2.2.2.1)

/-- The BiHom-twisted center of `twistDualNumTrialgebra ℚ 2 3` is trivial (`⊥`). -/
theorem bihomCenterSubmodule_twistDualNumTrialgebra_eq_bot :
    bihomCenterSubmodule (twistDualNumTrialgebra ℚ 2 3) = ⊥ := by
  rw [bihomCenterSubmodule_eq_centerSubmodule_of_bijective
    isMultiplicative_twistDualNumTrialgebra_rat bijective_gamma_twistDualNumTrialgebra
    bijective_xi_twistDualNumTrialgebra]
  exact centerSubmodule_twistDualNumTrialgebra_eq_bot

theorem id_mem_centroidPiece_twistDualNumTrialgebra :
    (LinearMap.id : ((ℚ × ℚ) × (ℚ × ℚ)) →ₗ[ℚ] ((ℚ × ℚ) × (ℚ × ℚ))) ∈
      centroidPiece (twistDualNumTrialgebra ℚ 2 3) 0 0 0 ∧
    (LinearMap.id : ((ℚ × ℚ) × (ℚ × ℚ)) →ₗ[ℚ] ((ℚ × ℚ) × (ℚ × ℚ))) ≠ 0 :=
  ⟨id_mem_centroidPiece_zero_zero (twistDualNumTrialgebra ℚ 2 3), fun h ↦ by
    have h1 := congrArg (fun z ↦ z.1.1) (LinearMap.congr_fun h (((1 : ℚ), 0), (0, 0)))
    norm_num at h1⟩

theorem derFixed_zero_zero_twistDualNumTrialgebra_ne_bot :
    derFixed (twistDualNumTrialgebra ℚ 2 3) 0 0 ≠ ⊥ := fun h ↦ by
  have hmem : dualNumEvenDeriv ℚ ∈ derFixed (twistDualNumTrialgebra ℚ 2 3) 0 0 :=
    derPiece_le_derFixed _ 0 0 0 (dualNumEvenDeriv_mem_derPiece ℚ 2 3)
  rw [h, Submodule.mem_bot] at hmem; exact dualNumEvenDeriv_ne_zero ℚ hmem

theorem centroidFixed_zero_zero_twistDualNumTrialgebra_ne_bot :
    centroidFixed (twistDualNumTrialgebra ℚ 2 3) 0 0 ≠ ⊥ := fun h ↦ by
  have hmem : LinearMap.id ∈ centroidFixed (twistDualNumTrialgebra ℚ 2 3) 0 0 :=
    centroidPiece_le_centroidFixed _ 0 0 0 id_mem_centroidPiece_twistDualNumTrialgebra.1
  rw [h, Submodule.mem_bot] at hmem; exact id_mem_centroidPiece_twistDualNumTrialgebra.2 hmem

/-- Joint non-vacuity of `disjoint_derFixed_centroidFixed` on `twistDualNumTrialgebra ℚ 2 3`,
with both summands `derFixed _ 0 0 ≠ ⊥` and `centroidFixed _ 0 0 ≠ ⊥`. -/
theorem disjoint_and_le_qderFixed_twistDualNumTrialgebra (s r : ℕ) :
    Disjoint (derFixed (twistDualNumTrialgebra ℚ 2 3) s r)
      (centroidFixed (twistDualNumTrialgebra ℚ 2 3) s r) ∧
    derFixed (twistDualNumTrialgebra ℚ 2 3) s r ⊔
      centroidFixed (twistDualNumTrialgebra ℚ 2 3) s r ≤
      qderFixed (twistDualNumTrialgebra ℚ 2 3) s r :=
  disjoint_derFixed_centroidFixed s r centerSubmodule_twistDualNumTrialgebra_eq_bot
    surjective_gamma_twistDualNumTrialgebra surjective_xi_twistDualNumTrialgebra

/-- Real-carrier counterexample showing `derSubmodule T` and `centroidSubmodule T` need not be
disjoint when `centerSubmodule T = ⊥` and `bihomCenterSubmodule T = ⊥`. -/
theorem not_disjoint_derSubmodule_centroidSubmodule_twistDualNumTrialgebra :
    ¬ Disjoint (derSubmodule (twistDualNumTrialgebra ℚ 2 3))
      (centroidSubmodule (twistDualNumTrialgebra ℚ 2 3)) := by
  rw [disjoint_iff]; intro h
  have hEq : (twistDualNumTrialgebra ℚ 2 3).gamma - LinearMap.id = dualNumEvenDeriv ℚ :=
    LinearMap.ext fun _ ↦ by ext <;> simp <;> ring
  have hD : dualNumEvenDeriv ℚ ∈ derSubmodule (twistDualNumTrialgebra ℚ 2 3) :=
    derPiece_le_derSubmodule _ 0 0 0 (dualNumEvenDeriv_mem_derPiece ℚ 2 3)
  have hC : dualNumEvenDeriv ℚ ∈ centroidSubmodule (twistDualNumTrialgebra ℚ 2 3) := by
    rw [← hEq]; exact sub_mem
      (centroidPiece_le_centroidSubmodule _ 1 0 0
        (gamma_mem_centroidPiece_one_zero isMultiplicative_twistDualNumTrialgebra_rat))
      (centroidPiece_le_centroidSubmodule _ 0 0 0 (id_mem_centroidPiece_zero_zero _))
  have hbot : dualNumEvenDeriv ℚ ∈ (⊥ : Submodule ℚ _) := h ▸ ⟨hD, hC⟩
  rw [Submodule.mem_bot] at hbot; exact dualNumEvenDeriv_ne_zero ℚ hbot

/-- Nonzero even element of `derLieSuperalgebra (stdDualNumTrialgebra ℚ).toBiHomSuperTrialgebra`. -/
def evenWitness_derLieSuperalgebra :
    ↥(derSubmodule (stdDualNumTrialgebra ℚ).toBiHomSuperTrialgebra) :=
  ⟨dualNumEvenDeriv ℚ,
    derPiece_le_derSubmodule _ 0 0 0 (dualNumEvenDeriv_mem_derPiece_stdDualNumTrialgebra ℚ)⟩
@[simp, grind =] theorem coe_evenWitness_derLieSuperalgebra :
    ((evenWitness_derLieSuperalgebra :
        ↥(derSubmodule (stdDualNumTrialgebra ℚ).toBiHomSuperTrialgebra)) :
      ((ℚ × ℚ) × (ℚ × ℚ)) →ₗ[ℚ] ((ℚ × ℚ) × (ℚ × ℚ))) = dualNumEvenDeriv ℚ := by rfl

/-- Nonzero odd element of `derLieSuperalgebra (stdDualNumTrialgebra ℚ).toBiHomSuperTrialgebra`. -/
def oddWitness_derLieSuperalgebra :
    ↥(derSubmodule (stdDualNumTrialgebra ℚ).toBiHomSuperTrialgebra) :=
  ⟨dualNumOddDeriv ℚ, derPiece_le_derSubmodule _ 0 0 1 (dualNumOddDeriv_mem_derPiece ℚ)⟩
@[simp, grind =] theorem coe_oddWitness_derLieSuperalgebra :
    ((oddWitness_derLieSuperalgebra :
        ↥(derSubmodule (stdDualNumTrialgebra ℚ).toBiHomSuperTrialgebra)) :
      ((ℚ × ℚ) × (ℚ × ℚ)) →ₗ[ℚ] ((ℚ × ℚ) × (ℚ × ℚ))) = dualNumOddDeriv ℚ := by rfl

/-- In `derLieSuperalgebra (stdDualNumTrialgebra ℚ).toBiHomSuperTrialgebra`, `evenWitness` has
degree `0`, `oddWitness` has degree `1`, and `[evenWitness, oddWitness] = -oddWitness ≠ 0`. -/
theorem derLieSuperalgebra_bracket_evenWitness_oddWitness :
    let T₀ := (stdDualNumTrialgebra ℚ).toBiHomSuperTrialgebra
    let ℰ := homogeneousSubmodule (R := ℚ) (S := ℚ)
      (directProdGrading ℚ (prodGrading ℚ ℚ ℚ) (prodGrading ℚ ℚ ℚ))
      (directProdGrading ℚ (prodGrading ℚ ℚ ℚ) (prodGrading ℚ ℚ ℚ))
    evenWitness_derLieSuperalgebra ∈ subGrading ℰ (derSubmodule T₀) 0 ∧
    oddWitness_derLieSuperalgebra ∈ subGrading ℰ (derSubmodule T₀) 1 ∧
    (derLieSuperalgebra T₀).bracket evenWitness_derLieSuperalgebra
      oddWitness_derLieSuperalgebra = -oddWitness_derLieSuperalgebra ∧
    (derLieSuperalgebra T₀).bracket evenWitness_derLieSuperalgebra
      oddWitness_derLieSuperalgebra ≠ 0 := by
  have he : ((evenWitness_derLieSuperalgebra :
        ↥(derSubmodule (stdDualNumTrialgebra ℚ).toBiHomSuperTrialgebra)) :
      ((ℚ × ℚ) × (ℚ × ℚ)) →ₗ[ℚ] ((ℚ × ℚ) × (ℚ × ℚ))) ∈
      homogeneousSubmodule (R := ℚ) (S := ℚ)
        (directProdGrading ℚ (prodGrading ℚ ℚ ℚ) (prodGrading ℚ ℚ ℚ))
        (directProdGrading ℚ (prodGrading ℚ ℚ ℚ) (prodGrading ℚ ℚ ℚ)) 0 := by
    rw [coe_evenWitness_derLieSuperalgebra]
    exact mem_homogeneousSubmodule.mpr (isHomogeneous_zero_dualNumEvenDeriv ℚ)
  have ho : ((oddWitness_derLieSuperalgebra :
        ↥(derSubmodule (stdDualNumTrialgebra ℚ).toBiHomSuperTrialgebra)) :
      ((ℚ × ℚ) × (ℚ × ℚ)) →ₗ[ℚ] ((ℚ × ℚ) × (ℚ × ℚ))) ∈
      homogeneousSubmodule (R := ℚ) (S := ℚ)
        (directProdGrading ℚ (prodGrading ℚ ℚ ℚ) (prodGrading ℚ ℚ ℚ))
        (directProdGrading ℚ (prodGrading ℚ ℚ ℚ) (prodGrading ℚ ℚ ℚ)) 1 := by
    rw [coe_oddWitness_derLieSuperalgebra]
    exact mem_homogeneousSubmodule.mpr (isHomogeneous_one_dualNumOddDeriv ℚ)
  have hbr : (derLieSuperalgebra (stdDualNumTrialgebra ℚ).toBiHomSuperTrialgebra).bracket
      evenWitness_derLieSuperalgebra oddWitness_derLieSuperalgebra =
      -oddWitness_derLieSuperalgebra := Subtype.ext <| by
    rw [coe_derLieSuperalgebra_bracket,
      LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem _ he ho,
      Submodule.coe_neg, coe_evenWitness_derLieSuperalgebra, coe_oddWitness_derLieSuperalgebra]
    exact supercommutator_dualNumEvenDeriv_dualNumOddDeriv ℚ
  refine ⟨mem_subGrading_iff.mpr he, mem_subGrading_iff.mpr ho, hbr, ?_⟩
  rw [hbr]; intro h0; have hval := congrArg Subtype.val h0
  rw [Submodule.coe_neg, coe_oddWitness_derLieSuperalgebra, Submodule.coe_zero,
    neg_eq_zero] at hval
  exact dualNumOddDeriv_ne_zero ℚ hval

private def orthogNilpotentMul : ((ℚ × ℚ) × ℚ) →ₗ[ℚ] ((ℚ × ℚ) × ℚ) →ₗ[ℚ] ((ℚ × ℚ) × ℚ) :=
  LinearMap.mk₂ ℚ (fun x y ↦ ((0, 0), x.1.1 * y.1.1 + x.1.2 * y.1.2))
    (fun _ _ _ ↦ by ext <;> simp; ring) (fun _ _ _ ↦ by ext <;> simp; ring)
    (fun _ _ _ ↦ by ext <;> simp; ring) (fun _ _ _ ↦ by ext <;> simp; ring)

/-- Three-dimensional commutative two-step nilpotent `BiHomSuperTrialgebra` over `ℚ` with
`x ∘ y = ((0, 0), x.1.1 * y.1.1 + x.1.2 * y.1.2)` and `γ = ξ = id`. -/
def orthogNilpotentTrialgebra :
    BiHomSuperTrialgebra ℚ (purelyEvenGrading ℚ ((ℚ × ℚ) × ℚ)) where
  dashv := orthogNilpotentMul; vdash := orthogNilpotentMul; botOp := orthogNilpotentMul
  even_dashv i j _ _ hx hy := by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      simp_all
  even_vdash i j _ _ hx hy := by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      simp_all
  even_botOp i j _ _ hx hy := by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      simp_all
  gamma := LinearMap.id; xi := LinearMap.id
  even_gamma := isHomogeneous_id _; even_xi := isHomogeneous_id _; gamma_comp_xi := rfl
  dashv_dashv_eq_dashv_dashv _ _ _ := by ext <;> simp [orthogNilpotentMul]
  dashv_dashv_eq_dashv_vdash _ _ _ := by ext <;> simp [orthogNilpotentMul]
  dashv_dashv_eq_dashv_botOp _ _ _ := by ext <;> simp [orthogNilpotentMul]
  vdash_dashv_eq_vdash_dashv _ _ _ := by ext <;> simp [orthogNilpotentMul]
  botOp_dashv_eq_botOp_dashv _ _ _ := by ext <;> simp [orthogNilpotentMul]
  dashv_vdash_eq_vdash_vdash _ _ _ := by ext <;> simp [orthogNilpotentMul]
  vdash_vdash_eq_vdash_vdash _ _ _ := by ext <;> simp [orthogNilpotentMul]
  botOp_vdash_eq_vdash_vdash _ _ _ := by ext <;> simp [orthogNilpotentMul]
  dashv_botOp_eq_botOp_vdash _ _ _ := by ext <;> simp [orthogNilpotentMul]
  vdash_botOp_eq_vdash_botOp _ _ _ := by ext <;> simp [orthogNilpotentMul]
  botOp_botOp_eq_botOp_botOp _ _ _ := by ext <;> simp [orthogNilpotentMul]

/-- Simultaneous strictness `⊥ < D(S) < QD(S) < GD(S)` on `orthogNilpotentTrialgebra`. -/
theorem strict_tower_orthogNilpotentTrialgebra :
    let T := orthogNilpotentTrialgebra
    ⊥ < derSubmodule T ∧ derSubmodule T < qderSubmodule T ∧ qderSubmodule T < gderSubmodule T := by
  let T := orthogNilpotentTrialgebra
  have htw : ∀ s r, twistPow T s r = LinearMap.id := fun s r ↦ by
    rw [twistPow_def, show T.gamma = LinearMap.id from rfl, show T.xi = LinearMap.id from rfl,
      ← Module.End.one_eq_id, one_pow, one_pow, one_mul]
  have hpure : ∀ {f : ((ℚ × ℚ) × ℚ) →ₗ[ℚ] ((ℚ × ℚ) × ℚ)},
      IsHomogeneous f (purelyEvenGrading ℚ ((ℚ × ℚ) × ℚ))
        (purelyEvenGrading ℚ ((ℚ × ℚ) × ℚ)) 0 := fun {f} ↦
    TauCeti.LinearMap.isHomogeneous_def.mpr fun i x hx ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl
      · simp
      · rw [mem_purelyEvenGrading_one_iff] at hx; simp [hx]
  let d : ((ℚ × ℚ) × ℚ) →ₗ[ℚ] ((ℚ × ℚ) × ℚ) :=
    { toFun := fun x ↦ (x.1, 2 * x.2)
      map_add' := fun _ _ ↦ Prod.ext rfl (mul_add 2 _ _)
      map_smul' := fun _ _ ↦ Prod.ext rfl (by simp [smul_eq_mul]; ring) }
  let c : ((ℚ × ℚ) × ℚ) →ₗ[ℚ] ((ℚ × ℚ) × ℚ) :=
    { toFun := fun x ↦ ((x.1.2, x.1.1), 0)
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp }
  have hd_mem : d ∈ derSubmodule T := derPiece_le_derSubmodule T 0 0 0 <| by
    rw [mem_derPiece_iff, isBiHomDer_iff]
    refine ⟨hpure, rfl, rfl, fun i x hx y ↦ ?_⟩
    rcases eq_zero_or_eq_one i with rfl | rfl
    · simp only [twistPow_zero_zero, LinearMap.id_apply, koszulSign_zero_left, one_smul]
      exact ⟨by ext <;> simp [T, orthogNilpotentTrialgebra, orthogNilpotentMul, d]; ring,
        by ext <;> simp [T, orthogNilpotentTrialgebra, orthogNilpotentMul, d]; ring,
        by ext <;> simp [T, orthogNilpotentTrialgebra, orthogNilpotentMul, d]; ring⟩
    · rw [mem_purelyEvenGrading_one_iff] at hx; subst hx; simp
  have hid_qd : LinearMap.id ∈ qderSubmodule T :=
    centroidSubmodule_le_qderSubmodule T
      (centroidPiece_le_centroidSubmodule T 0 0 0 (id_mem_centroidPiece_zero_zero T))
  have hid_not_der : (LinearMap.id : ((ℚ × ℚ) × ℚ) →ₗ[ℚ] ((ℚ × ℚ) × ℚ)) ∉ derSubmodule T := by
    intro hmem; rw [derSubmodule_eq_sup_biSup] at hmem
    let L : (((ℚ × ℚ) × ℚ) →ₗ[ℚ] ((ℚ × ℚ) × ℚ)) →ₗ[ℚ] ℚ :=
      (LinearMap.snd ℚ (ℚ × ℚ) ℚ).comp (LinearMap.applyₗ (((0 : ℚ), 0), 1)) -
        (2 : ℚ) • ((LinearMap.fst ℚ ℚ ℚ).comp
          ((LinearMap.fst ℚ (ℚ × ℚ) ℚ).comp (LinearMap.applyₗ (((1 : ℚ), 0), 0))))
    have h0 : L LinearMap.id = 0 := (sup_biSup_le_iff (N := LinearMap.ker L)).mpr
      (fun s r k f hf ↦ by
        change L f = 0
        rcases eq_zero_or_eq_one k with rfl | rfl
        · have hx : (((1 : ℚ), 0), (0 : ℚ)) ∈ purelyEvenGrading ℚ ((ℚ × ℚ) × ℚ) 0 := by simp
          have h1 := congrArg Prod.snd
            (((isBiHomDer_iff.mp (mem_derPiece_iff.mp hf)).2.2.2 0 _ hx (((1 : ℚ), 0), 0)).1)
          rw [htw s r] at h1
          simp only [T, orthogNilpotentTrialgebra, orthogNilpotentMul, LinearMap.mk₂_apply,
            LinearMap.id_apply, koszulSign_zero_left, one_smul, mul_one, mul_zero, add_zero,
            Prod.snd_add] at h1
          simp only [L, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
            LinearMap.applyₗ_apply_apply, LinearMap.fst_apply, LinearMap.snd_apply, smul_eq_mul]
          linarith
        · have hf1 := (isBiHomDer_iff.mp (mem_derPiece_iff.mp hf)).1
          have hf0 : ∀ x, f x = 0 := fun x ↦ (mem_purelyEvenGrading_one_iff ℚ _).mp
            (by simpa using TauCeti.LinearMap.isHomogeneous_def.mp hf1 0 x (by simp))
          simp [L, hf0]) hmem
    norm_num [L] at h0
  have hc_gd : c ∈ gderSubmodule T := qcentroidSubmodule_le_gderSubmodule T <|
    qcentroidPiece_le_qcentroidSubmodule T 0 0 0 <| by
      rw [mem_qcentroidPiece_iff, isBiHomQuasiCentroid_iff]
      refine ⟨hpure, rfl, rfl, fun i x hx y ↦ ?_⟩
      rcases eq_zero_or_eq_one i with rfl | rfl
      · simp only [twistPow_zero_zero, LinearMap.id_apply, koszulSign_zero_left, one_smul]
        exact ⟨by ext <;> simp [T, orthogNilpotentTrialgebra, orthogNilpotentMul, c]; ring,
          by ext <;> simp [T, orthogNilpotentTrialgebra, orthogNilpotentMul, c]; ring,
          by ext <;> simp [T, orthogNilpotentTrialgebra, orthogNilpotentMul, c]; ring⟩
      · rw [mem_purelyEvenGrading_one_iff] at hx; subst hx; simp
  have hc_not_qd : c ∉ qderSubmodule T := by
    intro hmem; rw [qderSubmodule_eq_sup_biSup] at hmem
    let L : (((ℚ × ℚ) × ℚ) →ₗ[ℚ] ((ℚ × ℚ) × ℚ)) →ₗ[ℚ] ℚ :=
      (LinearMap.snd ℚ ℚ ℚ).comp ((LinearMap.fst ℚ (ℚ × ℚ) ℚ).comp
        (LinearMap.applyₗ (((1 : ℚ), 0), 0))) +
      (LinearMap.fst ℚ ℚ ℚ).comp ((LinearMap.fst ℚ (ℚ × ℚ) ℚ).comp
        (LinearMap.applyₗ (((0 : ℚ), 1), 0)))
    have h0 : L c = 0 := (sup_biSup_le_iff (N := LinearMap.ker L)).mpr
      (fun s r k f hf ↦ by
        change L f = 0
        rcases eq_zero_or_eq_one k with rfl | rfl
        · rcases (isQuasiBiHomDer_iff.mp (mem_qderPiece_iff.mp hf)).2.2.2 with
            ⟨δ', _, _, _, hrule⟩
          have hx : (((1 : ℚ), 0), (0 : ℚ)) ∈ purelyEvenGrading ℚ ((ℚ × ℚ) × ℚ) 0 := by simp
          have h1 := congrArg Prod.snd ((hrule 0 _ hx (((0 : ℚ), 1), 0)).1)
          rw [htw s r] at h1
          have hzero : T.dashv (((1 : ℚ), 0), 0) (((0 : ℚ), 1), 0) = 0 := by
            ext <;> simp [T, orthogNilpotentTrialgebra, orthogNilpotentMul]
          rw [hzero, map_zero] at h1
          simp only [T, orthogNilpotentTrialgebra, orthogNilpotentMul, LinearMap.mk₂_apply,
            LinearMap.id_apply, koszulSign_zero_left, one_smul, Prod.snd_zero, Prod.snd_add,
            mul_zero, mul_one, one_mul, zero_add] at h1
          simp only [L, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply,
            LinearMap.fst_apply, LinearMap.snd_apply]
          linarith
        · have hf1 := (isQuasiBiHomDer_iff.mp (mem_qderPiece_iff.mp hf)).1
          have hf0 : ∀ x, f x = 0 := fun x ↦ (mem_purelyEvenGrading_one_iff ℚ _).mp
            (by simpa using TauCeti.LinearMap.isHomogeneous_def.mp hf1 0 x (by simp))
          simp [L, hf0]) hmem
    norm_num [L, c] at h0
  refine ⟨lt_of_le_of_ne bot_le fun h ↦ ?_,
    lt_of_le_of_ne (derSubmodule_le_qderSubmodule T) fun h ↦ hid_not_der (h ▸ hid_qd),
    lt_of_le_of_ne (qderSubmodule_le_gderSubmodule T) fun h ↦ hc_not_qd (h ▸ hc_gd)⟩
  have hbot : d ∈ (⊥ : Submodule ℚ _) := h ▸ hd_mem
  rw [Submodule.mem_bot] at hbot
  have h1 := congrArg Prod.snd (LinearMap.congr_fun hbot (((0 : ℚ), 0), 1))
  norm_num [d] at h1

/-- Non-vacuity witness on `orthogNilpotentTrialgebra`: `⊥ < ZD(S) < D(S)` with a nonzero
ideal supercommutator `[d, z] = z ≠ 0` inside `ZD(S)`. -/
theorem zderSubmodule_orthogNilpotentTrialgebra_nontrivial :
    let T := orthogNilpotentTrialgebra
    ⊥ < zderSubmodule T ∧ zderSubmodule T < derSubmodule T ∧
      ∃ d ∈ derPiece T 0 0 0, ∃ z ∈ zderPiece T 0 0 0,
        supercommutator 0 0 d z = z ∧ supercommutator 0 0 d z ≠ 0 := by
  let T := orthogNilpotentTrialgebra
  have hpure : ∀ {f : ((ℚ × ℚ) × ℚ) →ₗ[ℚ] ((ℚ × ℚ) × ℚ)},
      IsHomogeneous f (purelyEvenGrading ℚ ((ℚ × ℚ) × ℚ))
        (purelyEvenGrading ℚ ((ℚ × ℚ) × ℚ)) 0 := fun {f} ↦
    TauCeti.LinearMap.isHomogeneous_def.mpr fun i x hx ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl
      · simp
      · rw [mem_purelyEvenGrading_one_iff] at hx; simp [hx]
  let d : ((ℚ × ℚ) × ℚ) →ₗ[ℚ] ((ℚ × ℚ) × ℚ) :=
    { toFun := fun x ↦ (x.1, 2 * x.2)
      map_add' := fun _ _ ↦ Prod.ext rfl (mul_add 2 _ _)
      map_smul' := fun _ _ ↦ Prod.ext rfl (by simp [smul_eq_mul]; ring) }
  let z : ((ℚ × ℚ) × ℚ) →ₗ[ℚ] ((ℚ × ℚ) × ℚ) :=
    { toFun := fun x ↦ ((0, 0), x.1.1)
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp }
  have hd : d ∈ derPiece T 0 0 0 := by
    rw [mem_derPiece_iff, isBiHomDer_iff]
    refine ⟨hpure, rfl, rfl, fun i x hx y ↦ ?_⟩
    rcases eq_zero_or_eq_one i with rfl | rfl
    · simp only [twistPow_zero_zero, LinearMap.id_apply, koszulSign_zero_left, one_smul]
      exact ⟨by ext <;> simp [T, orthogNilpotentTrialgebra, orthogNilpotentMul, d]; ring,
        by ext <;> simp [T, orthogNilpotentTrialgebra, orthogNilpotentMul, d]; ring,
        by ext <;> simp [T, orthogNilpotentTrialgebra, orthogNilpotentMul, d]; ring⟩
    · rw [mem_purelyEvenGrading_one_iff] at hx; subst hx; simp
  have hz : z ∈ zderPiece T 0 0 0 := by
    rw [mem_zderPiece_iff, isCentralBiHomDer_iff]
    refine ⟨hpure, rfl, rfl, fun x y ↦ ?_⟩
    simp only [twistPow_zero_zero, LinearMap.id_apply]
    exact ⟨⟨by ext <;> simp [T, orthogNilpotentTrialgebra, orthogNilpotentMul, z],
      by ext <;> simp [T, orthogNilpotentTrialgebra, orthogNilpotentMul, z],
      by ext <;> simp [T, orthogNilpotentTrialgebra, orthogNilpotentMul, z]⟩,
      ⟨by ext <;> simp [T, orthogNilpotentTrialgebra, orthogNilpotentMul, z],
      by ext <;> simp [T, orthogNilpotentTrialgebra, orthogNilpotentMul, z],
      by ext <;> simp [T, orthogNilpotentTrialgebra, orthogNilpotentMul, z]⟩,
      ⟨by ext <;> simp [T, orthogNilpotentTrialgebra, orthogNilpotentMul, z],
      by ext <;> simp [T, orthogNilpotentTrialgebra, orthogNilpotentMul, z],
      by ext <;> simp [T, orthogNilpotentTrialgebra, orthogNilpotentMul, z]⟩⟩
  have hzne : z ≠ 0 := fun h0 ↦ by
    have h1 := congrArg Prod.snd (LinearMap.congr_fun h0 (((1 : ℚ), 0), 0))
    norm_num [z] at h1
  have hbr : supercommutator 0 0 d z = z := LinearMap.ext fun x ↦ by
    rw [supercommutator_linearMap_apply, koszulSign_zero_left, one_smul]
    ext <;> simp only [LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_sub, Prod.snd_sub, d, z] <;> ring
  have hd_not_zder : d ∉ zderSubmodule T := fun hmem ↦ by
    rw [zderSubmodule_eq_sup_biSup] at hmem
    let L : (((ℚ × ℚ) × ℚ) →ₗ[ℚ] ((ℚ × ℚ) × ℚ)) →ₗ[ℚ] ℚ :=
      (LinearMap.snd ℚ (ℚ × ℚ) ℚ).comp (LinearMap.applyₗ (((0 : ℚ), 0), 1))
    have h0 : L d = 0 := (sup_biSup_le_iff (N := LinearMap.ker L)).mpr (fun s r k f hf ↦ by
      have h1 := congrArg Prod.snd
        (((isCentralBiHomDer_iff.mp (mem_zderPiece_iff.mp hf)).2.2.2
          (((1 : ℚ), 0), 0) (((1 : ℚ), 0), 0)).1.1)
      simpa [L, T, orthogNilpotentTrialgebra, orthogNilpotentMul] using h1) hmem
    norm_num [L, d] at h0
  refine ⟨lt_of_le_of_ne bot_le fun hbot ↦ hzne ?_,
    lt_of_le_of_ne (zderSubmodule_le_derSubmodule T) fun heq ↦
      hd_not_zder (heq ▸ derPiece_le_derSubmodule T 0 0 0 hd),
    d, hd, z, hz, hbr, by rwa [hbr]⟩
  have hmem : z ∈ (⊥ : Submodule ℚ _) := hbot ▸ zderPiece_le_zderSubmodule T 0 0 0 hz
  rwa [Submodule.mem_bot] at hmem

end RationalNonVacuity
end Witnesses

end Papers.arxiv_2404_12112
