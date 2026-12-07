module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sami Mabrouk, Othmen Ncib, "Superalgebras
   with Homogeneous structures of Lie type", arXiv:2407.00618, https://arxiv.org/abs/2407.00618.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2407_00618.Defs

/-!
# Representations and Derivations of Super-Lie Superalgebras

Formalization of Section 4 of Mabrouk and Ncib (`arXiv:2407.00618v1`) under standard Lean axioms:
representations of Super-Lie superalgebras (Definition 4.1), the
adjoint representation (Example 4.1), the semidirect product `g ⋉_ρ V` (Proposition 4.1), the
dual representation `ρ*` (Proposition 4.2),
left and right derivations and their derivation Lie superalgebras (Definitions 4.2–4.3,
Lemmas 4.1–4.2, Examples 4.2–4.3), and invertible derivation / Rota–Baxter duality (Theorem 4.1).
-/

public section

namespace Papers.arxiv_2407_00618

open Superalgebra
section Helpers
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
private lemma zmod2_add_add_self (a b : ZMod 2) : a + b + b = a := by revert a b; decide
private lemma zmod2_add_one_add_self (a b : ZMod 2) : a + b + 1 + b = a + 1 := by revert a b; decide
private lemma zmod2_add_add_add_self (a b c : ZMod 2) : a + b + b + c = a + c := by
  revert a b c; decide
private lemma zmod2_eq_of_add_eq (i j k γ : ZMod 2) (h : i + j + γ = k) : j = i + k + γ := by
  subst h; revert i j γ; decide
private lemma shiftedKoszulSign_jacobi_1 (i j k γ : ZMod 2) :
    shiftedKoszulSign γ i k * (shiftedKoszulSign γ j i * shiftedKoszulSign γ k i) =
      shiftedKoszulSign γ i j := by simp only [shiftedKoszulSign_def]; revert i j k γ; decide
private lemma shiftedKoszulSign_jacobi_2 (i j k γ : ZMod 2) :
    shiftedKoszulSign γ i k * (shiftedKoszulSign γ k j * shiftedKoszulSign γ k (i + j + γ)) =
      1 := by simp only [shiftedKoszulSign_def]; revert i j k γ; decide
private lemma shiftedKoszulSign_jacobi_3 (i j k γ : ZMod 2) :
    shiftedKoszulSign γ k j * shiftedKoszulSign γ k (i + j + γ) = shiftedKoszulSign γ i k := by
  simp only [shiftedKoszulSign_def]; revert i j k γ; decide
private lemma shiftedKoszulSign_jacobi_4 (i j k γ : ZMod 2) :
    shiftedKoszulSign γ i k * shiftedKoszulSign γ i j =
      shiftedKoszulSign γ j i * shiftedKoszulSign γ k i := by
  simp only [shiftedKoszulSign_def]; revert i j k γ; decide
private lemma shiftedKoszulSign_right_leibniz (i j k γ : ZMod 2) :
    shiftedKoszulSign γ i j * shiftedKoszulSign γ j (i + k + γ) = shiftedKoszulSign γ j k := by
  simp only [shiftedKoszulSign_def]; revert i j k γ; decide
private lemma koszulSign_dual_1 (i j k γ : ZMod 2) :
    koszulSign k (i + j + γ + γ) =
      shiftedKoszulSign γ i j * (koszulSign (i + k + γ) (j + γ) * koszulSign k (i + γ)) := by
  simp only [shiftedKoszulSign_def]; revert i j k γ; decide
private lemma koszulSign_dual_2 (i j k γ : ZMod 2) :
    koszulSign k (i + j + γ + γ) * shiftedKoszulSign γ i j =
      koszulSign (j + k + γ) (i + γ) * koszulSign k (j + γ) := by
  simp only [shiftedKoszulSign_def]; revert i j k γ; decide
private lemma koszulSign_comm_twist_1 (d₁ d₂ i γ : ZMod 2) :
    koszulSign d₁ d₂ * koszulSign d₂ (i + d₁ + γ) = koszulSign d₂ (i + γ) := by
  revert d₁ d₂ i γ; decide
private lemma koszulSign_comm_twist_2 (d₁ d₂ i γ : ZMod 2) :
    koszulSign d₁ d₂ * koszulSign d₁ (i + γ) = koszulSign d₁ (i + d₂ + γ) := by
  revert d₁ d₂ i γ; decide
private lemma map_units_smul_linear {N : Type*} [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (u : ℤˣ) (x : M) : f (u • x) = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp
private lemma proj_indicator {ℱ : ZMod 2 → Submodule R M} [DirectSum.Decomposition ℱ]
    {i a : ZMod 2} {x : M} (hx : x ∈ ℱ i) : proj ℱ a x = if a = i then x else 0 := by
  split_ifs with h
  · subst h; exact proj_of_mem_same ℱ hx
  · exact proj_of_mem_ne ℱ hx (Ne.symm h)
/-- Construct a `ZMod 2`-graded decomposition from complementary projections onto `ℱ 0` and
`ℱ 1`. -/
@[instance_reducible]
def decompositionOfProj (ℱ : ZMod 2 → Submodule R M) (p₀ p₁ : M →ₗ[R] M)
    (hm₀ : ∀ x, p₀ x ∈ ℱ 0) (hm₁ : ∀ x, p₁ x ∈ ℱ 1) (hsum : ∀ x, p₀ x + p₁ x = x)
    (hsame₀ : ∀ x ∈ ℱ 0, p₀ x = x) (hne₀ : ∀ x ∈ ℱ 0, p₁ x = 0)
    (hne₁ : ∀ x ∈ ℱ 1, p₀ x = 0) (hsame₁ : ∀ x ∈ ℱ 1, p₁ x = x) :
    DirectSum.Decomposition ℱ :=
  let q₀ : M →ₗ[R] ↥(ℱ 0) := p₀.codRestrict (ℱ 0) hm₀
  let q₁ : M →ₗ[R] ↥(ℱ 1) := p₁.codRestrict (ℱ 1) hm₁
  DirectSum.Decomposition.ofLinearMap ℱ
    ((DirectSum.lof R (ZMod 2) (fun i ↦ ↥(ℱ i)) 0).comp q₀ +
      (DirectSum.lof R (ZMod 2) (fun i ↦ ↥(ℱ i)) 1).comp q₁)
    (LinearMap.ext fun x ↦ by simp [q₀, q₁, hsum])
    (DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      rcases eq_zero_or_eq_one i with rfl | rfl
      · rw [show q₀ (y : M) = y from Subtype.ext (hsame₀ y y.2),
          show q₁ (y : M) = 0 from Subtype.ext (hne₀ y y.2), map_zero, add_zero]
      · rw [show q₀ (y : M) = 0 from Subtype.ext (hne₁ y y.2),
          show q₁ (y : M) = y from Subtype.ext (hsame₁ y y.2), map_zero, zero_add])
private lemma isSuperLieSuperalgebra_left_leibniz {ℳ : ZMod 2 → Submodule R M}
    [DirectSum.Decomposition ℳ] {γ : ZMod 2} {br : M →ₗ[R] M →ₗ[R] M}
    (hbr : IsSuperLieSuperalgebra ℳ γ br) {i j : ZMod 2} {x y : M}
    (hx : x ∈ ℳ i) (hy : y ∈ ℳ j) (z : M) :
    br (br x y) z = br x (br y z) - shiftedKoszulSign γ i j • br y (br x z) := by
  have hfun : br (br x y) =
      (br x).comp (br y) - shiftedKoszulSign γ i j • (br y).comp (br x) := by
    refine linearMap_ext_of_mem ℳ fun k w hw ↦ ?_
    have hjac := hbr.2.2 hx hy hw
    rw [hbr.2.1 hw (hbr.1 hx hy), hbr.2.1 hw hx] at hjac
    have hmul := congrArg (fun u : M ↦ shiftedKoszulSign γ i k • u) hjac
    simp only [smul_add, smul_neg, smul_smul, map_neg, smul_zero] at hmul
    rw [map_units_smul_linear (br y), smul_smul, shiftedKoszulSign_mul_self, one_smul,
      mul_assoc (shiftedKoszulSign γ i k), shiftedKoszulSign_jacobi_1,
      shiftedKoszulSign_jacobi_2, one_smul] at hmul
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply]
    rw [← add_zero (br (br x y) w), ← hmul]; abel
  exact LinearMap.congr_fun hfun z
private lemma isSuperLieSuperalgebra_right_leibniz {ℳ : ZMod 2 → Submodule R M}
    [DirectSum.Decomposition ℳ] {γ : ZMod 2} {br : M →ₗ[R] M →ₗ[R] M}
    (hbr : IsSuperLieSuperalgebra ℳ γ br) (x : M) {j k : ZMod 2} {y z : M}
    (hy : y ∈ ℳ j) (hz : z ∈ ℳ k) :
    br (br x y) z = br x (br y z) + shiftedKoszulSign γ j k • br (br x z) y := by
  have hfun : (br.flip z).comp (br.flip y) =
      br.flip (br y z) + shiftedKoszulSign γ j k • (br.flip y).comp (br.flip z) := by
    refine linearMap_ext_of_mem ℳ fun i u hu ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.add_apply,
      LinearMap.smul_apply]
    rw [isSuperLieSuperalgebra_left_leibniz hbr hu hy z, hbr.2.1 hy (hbr.1 hu hz),
      smul_neg, smul_smul, sub_neg_eq_add, shiftedKoszulSign_right_leibniz]
  exact LinearMap.congr_fun hfun x
end Helpers

/-! ### Section 4.1: Representations of Super-Lie superalgebras -/
section RepresentationDefs
variable {R M V : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup V] [Module R V]
variable (ℳ : ZMod 2 → Submodule R M) (γ : ZMod 2) (br : M →ₗ[R] M →ₗ[R] M)
  (𝒱 : ZMod 2 → Submodule R V)
/-- Definition 4.1: a linear map `ρ : M →ₗ[R] (V →ₗ[R] V)` is a
*representation* of `(M, br)` of parity `γ` on `(V, 𝒱)` if `ρ` maps `ℳ i × 𝒱 j` into
`𝒱 (i + j + γ)` and satisfies
`ρ [x, y] = ρ x ∘ ρ y - (-1)^((i + γ)(j + γ)) • (ρ y ∘ ρ x)` for `x ∈ ℳ i`, `y ∈ ℳ j`. -/
def IsSuperLieRepresentation (ρ : M →ₗ[R] (V →ₗ[R] V)) : Prop :=
  (∀ ⦃i j : ZMod 2⦄ ⦃x : M⦄ ⦃v : V⦄, x ∈ ℳ i → v ∈ 𝒱 j → ρ x v ∈ 𝒱 (i + j + γ)) ∧
    ∀ ⦃i j : ZMod 2⦄ ⦃x y : M⦄, x ∈ ℳ i → y ∈ ℳ j →
      ρ (br x y) = (ρ x).comp (ρ y) - shiftedKoszulSign γ i j • (ρ y).comp (ρ x)
@[simp]
theorem isSuperLieRepresentation_iff {ρ : M →ₗ[R] (V →ₗ[R] V)} :
    IsSuperLieRepresentation ℳ γ br 𝒱 ρ ↔
      (∀ (i j : ZMod 2) (x : M) (v : V), x ∈ ℳ i → v ∈ 𝒱 j → ρ x v ∈ 𝒱 (i + j + γ)) ∧
        ∀ (i j : ZMod 2) (x y : M), x ∈ ℳ i → y ∈ ℳ j →
          ρ (br x y) = (ρ x).comp (ρ y) - shiftedKoszulSign γ i j • (ρ y).comp (ρ x) :=
  ⟨fun h ↦ ⟨fun _ _ _ _ hx hv ↦ h.1 hx hv, fun _ _ _ _ hx hy ↦ h.2 hx hy⟩,
   fun h ↦ ⟨fun _ _ _ _ hx hv ↦ h.1 _ _ _ _ hx hv, fun _ _ _ _ hx hy ↦ h.2 _ _ _ _ hx hy⟩⟩
/-- Example 4.1: for a Super-Lie superalgebra `(M, br)` of parity `γ`, `br` (`ad x y = [x, y]`)
is a representation on `(M, ℳ)`. -/
theorem isSuperLieRepresentation_br [DirectSum.Decomposition ℳ]
    (hbr : IsSuperLieSuperalgebra ℳ γ br) : IsSuperLieRepresentation ℳ γ br ℳ br :=
  ⟨fun _ _ _ _ hx hy ↦ hbr.1 hx hy, fun _ _ _ _ hx hy ↦ LinearMap.ext fun z ↦
    isSuperLieSuperalgebra_left_leibniz hbr hx hy z⟩
end RepresentationDefs

/-! ### Semidirect product Super-Lie superalgebra (Proposition 4.1) -/
section SemidirectProduct
variable {R M V : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup V] [Module R V]
/-- The componentwise `ZMod 2`-grading `(ℳ i).prod (𝒱 i)` on `M × V`. -/
@[expose]
def directSumGrading (ℳ : ZMod 2 → Submodule R M) (𝒱 : ZMod 2 → Submodule R V)
    (i : ZMod 2) : Submodule R (M × V) := (ℳ i).prod (𝒱 i)
@[simp]
theorem mem_directSumGrading_iff {ℳ : ZMod 2 → Submodule R M} {𝒱 : ZMod 2 → Submodule R V}
    {i : ZMod 2} {p : M × V} : p ∈ directSumGrading ℳ 𝒱 i ↔ p.1 ∈ ℳ i ∧ p.2 ∈ 𝒱 i :=
  Submodule.mem_prod
/-- Computable `ZMod 2`-superspace decomposition on `M × V` along `directSumGrading ℳ 𝒱`. -/
scoped instance instDecompositionDirectSumGrading (ℳ : ZMod 2 → Submodule R M)
    (𝒱 : ZMod 2 → Submodule R V) [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒱] :
    DirectSum.Decomposition (directSumGrading ℳ 𝒱) :=
  decompositionOfProj (directSumGrading ℳ 𝒱)
    ((proj ℳ 0).prodMap (proj 𝒱 0)) ((proj ℳ 1).prodMap (proj 𝒱 1))
    (fun x ↦ ⟨proj_mem ℳ 0 x.1, proj_mem 𝒱 0 x.2⟩) (fun x ↦ ⟨proj_mem ℳ 1 x.1, proj_mem 𝒱 1 x.2⟩)
    (fun x ↦ Prod.ext (proj_zero_add_proj_one ℳ x.1) (proj_zero_add_proj_one 𝒱 x.2))
    (fun _ h ↦ Prod.ext (proj_of_mem_same ℳ h.1) (proj_of_mem_same 𝒱 h.2))
    (fun _ h ↦ Prod.ext (proj_of_mem_ne ℳ h.1 (by decide : (0 : ZMod 2) ≠ 1))
      (proj_of_mem_ne 𝒱 h.2 (by decide : (0 : ZMod 2) ≠ 1)))
    (fun _ h ↦ Prod.ext (proj_of_mem_ne ℳ h.1 (by decide : (1 : ZMod 2) ≠ 0))
      (proj_of_mem_ne 𝒱 h.2 (by decide : (1 : ZMod 2) ≠ 0)))
    (fun _ h ↦ Prod.ext (proj_of_mem_same ℳ h.1) (proj_of_mem_same 𝒱 h.2))
/-- The semidirect product bracket `[(x, u), (y, v)] = ([x, y], ρ x v - (-1)^((i+γ)(j+γ)) ρ y u)`
(Eq. (4.2)) on `M × V`, extended bilinearly via homogeneous projections. -/
def semidirectSuperLieBracket (ℳ : ZMod 2 → Submodule R M) (𝒱 : ZMod 2 → Submodule R V)
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒱] (γ : ZMod 2)
    (br : M →ₗ[R] M →ₗ[R] M) (ρ : M →ₗ[R] (V →ₗ[R] V)) :
    (M × V) →ₗ[R] (M × V) →ₗ[R] (M × V) :=
  LinearMap.mk₂ R
    (fun p q ↦ (br p.1 q.1, ρ p.1 q.2 -
      (shiftedKoszulSign γ 0 0 • ρ (proj ℳ 0 q.1) (proj 𝒱 0 p.2) +
       shiftedKoszulSign γ 0 1 • ρ (proj ℳ 1 q.1) (proj 𝒱 0 p.2) +
       shiftedKoszulSign γ 1 0 • ρ (proj ℳ 0 q.1) (proj 𝒱 1 p.2) +
       shiftedKoszulSign γ 1 1 • ρ (proj ℳ 1 q.1) (proj 𝒱 1 p.2))))
    (fun p₁ p₂ q ↦ Prod.ext (map_add (br.flip q.1) p₁.1 p₂.1) <| by
      simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply, smul_add]; abel)
    (fun r p q ↦ Prod.ext (map_smul (br.flip q.1) r p.1) <| by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_add, smul_sub,
        smul_comm _ r])
    (fun p q₁ q₂ ↦ Prod.ext (map_add (br p.1) q₁.1 q₂.1) <| by
      simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply, smul_add]; abel)
    (fun r p q ↦ Prod.ext (map_smul (br p.1) r q.1) <| by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_add, smul_sub,
        smul_comm _ r])
theorem semidirectSuperLieBracket_apply_of_mem (ℳ : ZMod 2 → Submodule R M)
    (𝒱 : ZMod 2 → Submodule R V) [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒱]
    (γ : ZMod 2) (br : M →ₗ[R] M →ₗ[R] M) (ρ : M →ₗ[R] (V →ₗ[R] V))
    {i j : ZMod 2} {p q : M × V}
    (hp : p ∈ directSumGrading ℳ 𝒱 i) (hq : q ∈ directSumGrading ℳ 𝒱 j) :
    semidirectSuperLieBracket ℳ 𝒱 γ br ρ p q =
      (br p.1 q.1, ρ p.1 q.2 - shiftedKoszulSign γ i j • ρ q.1 p.2) := by
  simp only [semidirectSuperLieBracket, LinearMap.mk₂_apply,
    proj_indicator (mem_directSumGrading_iff.mp hq).1,
    proj_indicator (mem_directSumGrading_iff.mp hp).2]
  refine Prod.ext rfl (congrArg (ρ p.1 q.2 - ·) ?_)
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;> simp
private lemma semidirect_jacobi_term_cancel {ℳ : ZMod 2 → Submodule R M} {γ : ZMod 2}
    {br : M →ₗ[R] M →ₗ[R] M} {ρ : M →ₗ[R] (V →ₗ[R] V)}
    (hrep : ∀ ⦃i j : ZMod 2⦄ ⦃x y : M⦄, x ∈ ℳ i → y ∈ ℳ j →
      ρ (br x y) = (ρ x).comp (ρ y) - shiftedKoszulSign γ i j • (ρ y).comp (ρ x))
    {i j k : ZMod 2} {x y : M} (hx : x ∈ ℳ i) (hy : y ∈ ℳ j) (w : V) :
    shiftedKoszulSign γ i k • ρ x (ρ y w) -
      (shiftedKoszulSign γ j i * shiftedKoszulSign γ k i) • ρ y (ρ x w) -
      (shiftedKoszulSign γ k j * shiftedKoszulSign γ k (i + j + γ)) • ρ (br x y) w = 0 := by
  have hrw := LinearMap.congr_fun (hrep hx hy) w
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at hrw
  rw [hrw, shiftedKoszulSign_jacobi_3, smul_sub, smul_smul, shiftedKoszulSign_jacobi_4]; abel
/-- Proposition 4.1: for a Super-Lie superalgebra `(M, br)` of parity `γ` and a linear map
`ρ : M →ₗ[R] (V →ₗ[R] V)`, `(V, ρ)` is a representation of `(M, br)` iff
`(M × V, semidirectSuperLieBracket ℳ 𝒱 γ br ρ)` is a Super-Lie superalgebra of parity `γ`. -/
theorem isSuperLieRepresentation_iff_isSuperLieSuperalgebra_semidirect
    (ℳ : ZMod 2 → Submodule R M) (𝒱 : ZMod 2 → Submodule R V)
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒱] (γ : ZMod 2)
    (br : M →ₗ[R] M →ₗ[R] M) (ρ : M →ₗ[R] (V →ₗ[R] V))
    (hbr : IsSuperLieSuperalgebra ℳ γ br) :
    IsSuperLieRepresentation ℳ γ br 𝒱 ρ ↔
      IsSuperLieSuperalgebra (directSumGrading ℳ 𝒱) γ
        (semidirectSuperLieBracket ℳ 𝒱 γ br ρ) := by
  constructor
  · intro hρ
    have hhom : IsHomogeneousBilinearMap (directSumGrading ℳ 𝒱) γ
        (semidirectSuperLieBracket ℳ 𝒱 γ br ρ) := by
      intro i j p q hp hq
      let ⟨hp₁, hp₂⟩ := mem_directSumGrading_iff.mp hp
      let ⟨hq₁, hq₂⟩ := mem_directSumGrading_iff.mp hq
      rw [semidirectSuperLieBracket_apply_of_mem ℳ 𝒱 γ br ρ hp hq, mem_directSumGrading_iff]
      refine ⟨hbr.1 hp₁ hq₁, ?_⟩
      have h1 := hρ.1 hp₁ hq₂; have h2 := hρ.1 hq₁ hp₂; rw [add_comm j i] at h2
      rcases Int.units_eq_one_or (shiftedKoszulSign γ i j) with hs | hs <;>
        simp [hs, Submodule.sub_mem, Submodule.add_mem, h1, h2]
    refine ⟨hhom, ?_, ?_⟩
    · intro i j p q hp hq
      let ⟨hp₁, _⟩ := mem_directSumGrading_iff.mp hp
      let ⟨hq₁, _⟩ := mem_directSumGrading_iff.mp hq
      rw [semidirectSuperLieBracket_apply_of_mem ℳ 𝒱 γ br ρ hp hq,
        semidirectSuperLieBracket_apply_of_mem ℳ 𝒱 γ br ρ hq hp]
      refine Prod.ext (hbr.2.1 hp₁ hq₁) ?_
      simp only [Prod.snd_neg, Prod.smul_snd, smul_sub, smul_smul, neg_sub]
      rw [shiftedKoszulSign_comm γ i j, shiftedKoszulSign_mul_self, one_smul, sub_eq_add_neg,
        add_comm]
    · intro i j k p q r hp hq hr
      let ⟨hp₁, _⟩ := mem_directSumGrading_iff.mp hp
      let ⟨hq₁, _⟩ := mem_directSumGrading_iff.mp hq
      let ⟨hr₁, _⟩ := mem_directSumGrading_iff.mp hr
      rw [semidirectSuperLieBracket_apply_of_mem ℳ 𝒱 γ br ρ hp (hhom hq hr),
        semidirectSuperLieBracket_apply_of_mem ℳ 𝒱 γ br ρ hq (hhom hr hp),
        semidirectSuperLieBracket_apply_of_mem ℳ 𝒱 γ br ρ hr (hhom hp hq),
        semidirectSuperLieBracket_apply_of_mem ℳ 𝒱 γ br ρ hq hr]
      rw [semidirectSuperLieBracket_apply_of_mem ℳ 𝒱 γ br ρ hr hp,
        semidirectSuperLieBracket_apply_of_mem ℳ 𝒱 γ br ρ hp hq]
      refine Prod.ext (hbr.2.2 hp₁ hq₁ hr₁) ?_
      simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_zero, map_sub, smul_sub, smul_smul,
        map_units_smul_linear]
      have hsum := congrArg₂ (· + ·)
        (congrArg₂ (· + ·) (semidirect_jacobi_term_cancel hρ.2 hp₁ hq₁ (k := k) r.2)
          (semidirect_jacobi_term_cancel hρ.2 hq₁ hr₁ (k := i) p.2))
        (semidirect_jacobi_term_cancel hρ.2 hr₁ hp₁ (k := j) q.2)
      rw [add_zero, add_zero] at hsum; rw [← hsum]; abel
  · intro hsemi
    have hρ_hom : ∀ ⦃i j : ZMod 2⦄ ⦃x : M⦄ ⦃v : V⦄,
        x ∈ ℳ i → v ∈ 𝒱 j → ρ x v ∈ 𝒱 (i + j + γ) := by
      intro i j x v hx hv
      have hp : (x, (0 : V)) ∈ directSumGrading ℳ 𝒱 i := ⟨hx, zero_mem _⟩
      have hq : ((0 : M), v) ∈ directSumGrading ℳ 𝒱 j := ⟨zero_mem _, hv⟩
      have hm := hsemi.1 hp hq
      simp only [semidirectSuperLieBracket_apply_of_mem ℳ 𝒱 γ br ρ hp hq,
        mem_directSumGrading_iff, map_zero, smul_zero, sub_zero] at hm
      exact hm.2
    refine ⟨hρ_hom, fun i j x y hx hy ↦ linearMap_ext_of_mem 𝒱 fun k w hw ↦ ?_⟩
    have hp : (x, (0 : V)) ∈ directSumGrading ℳ 𝒱 i := ⟨hx, zero_mem _⟩
    have hq : (y, (0 : V)) ∈ directSumGrading ℳ 𝒱 j := ⟨hy, zero_mem _⟩
    have hr : ((0 : M), w) ∈ directSumGrading ℳ 𝒱 k := ⟨zero_mem _, hw⟩
    have hjac := congrArg Prod.snd (hsemi.2.2 hp hq hr)
    rw [semidirectSuperLieBracket_apply_of_mem ℳ 𝒱 γ br ρ hp (hsemi.1 hq hr),
      semidirectSuperLieBracket_apply_of_mem ℳ 𝒱 γ br ρ hq (hsemi.1 hr hp),
      semidirectSuperLieBracket_apply_of_mem ℳ 𝒱 γ br ρ hr (hsemi.1 hp hq),
      semidirectSuperLieBracket_apply_of_mem ℳ 𝒱 γ br ρ hq hr,
      semidirectSuperLieBracket_apply_of_mem ℳ 𝒱 γ br ρ hr hp,
      semidirectSuperLieBracket_apply_of_mem ℳ 𝒱 γ br ρ hp hq] at hjac
    simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_zero, map_zero, LinearMap.zero_apply,
      smul_zero, sub_zero, zero_sub, map_neg, smul_neg, smul_smul, map_units_smul_linear] at hjac
    have hmul := congrArg (fun u : V ↦ shiftedKoszulSign γ i k • u) hjac
    simp only [smul_add, smul_neg, smul_smul, smul_zero] at hmul
    rw [shiftedKoszulSign_mul_self, one_smul, shiftedKoszulSign_jacobi_1,
      shiftedKoszulSign_jacobi_2, one_smul] at hmul
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply]
    rw [← add_zero (ρ (br x y) w), ← hmul]; abel
end SemidirectProduct

/-! ### Dual representation (Proposition 4.2) -/
section DualRepresentation
variable {R M V : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup V] [Module R V]
/-- The induced `ZMod 2`-grading on `V →ₗ[R] R`, where degree-`i` forms vanish on `𝒱 j`
(`j ≠ i`). -/
@[expose]
def dualGrading (𝒱 : ZMod 2 → Submodule R V) (i : ZMod 2) : Submodule R (V →ₗ[R] R) where
  carrier := {ξ : V →ₗ[R] R | ∀ j, ∀ v ∈ 𝒱 j, j ≠ i → ξ v = 0}
  zero_mem' _ _ _ _ := rfl
  add_mem' h₁ h₂ j v hv hji := by simp [h₁ j v hv hji, h₂ j v hv hji]
  smul_mem' r _ h j v hv hji := by simp [h j v hv hji]
@[simp]
theorem mem_dualGrading_iff {𝒱 : ZMod 2 → Submodule R V} {i : ZMod 2} {ξ : V →ₗ[R] R} :
    ξ ∈ dualGrading 𝒱 i ↔ ∀ j, ∀ v ∈ 𝒱 j, j ≠ i → ξ v = 0 := Iff.rfl
/-- Precomposition with `proj 𝒱 i` on the dual module `V →ₗ[R] R`. -/
@[expose]
def dualPrecomp (𝒱 : ZMod 2 → Submodule R V) [DirectSum.Decomposition 𝒱]
    (i : ZMod 2) : (V →ₗ[R] R) →ₗ[R] (V →ₗ[R] R) where
  toFun ξ := ξ.comp (proj 𝒱 i)
  map_add' _ _ := LinearMap.ext fun _ ↦ rfl
  map_smul' _ _ := LinearMap.ext fun _ ↦ rfl
/-- Computable `ZMod 2`-superspace decomposition on `V →ₗ[R] R` along `dualGrading 𝒱`. -/
scoped instance instDecompositionDualGrading (𝒱 : ZMod 2 → Submodule R V)
    [DirectSum.Decomposition 𝒱] : DirectSum.Decomposition (dualGrading 𝒱) :=
  decompositionOfProj (dualGrading 𝒱) (dualPrecomp 𝒱 0) (dualPrecomp 𝒱 1)
    (fun _ j v hv hji ↦ by simp [dualPrecomp, proj_of_mem_ne 𝒱 hv hji])
    (fun _ j v hv hji ↦ by simp [dualPrecomp, proj_of_mem_ne 𝒱 hv hji])
    (fun ξ ↦ LinearMap.ext fun v ↦ by simp [dualPrecomp, ← map_add, proj_zero_add_proj_one])
    (fun ξ hξ ↦ LinearMap.ext fun v ↦ by
      simp only [dualPrecomp, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply]
      conv_rhs => rw [← proj_zero_add_proj_one 𝒱 v, map_add]
      rw [mem_dualGrading_iff.mp hξ 1 (proj 𝒱 1 v) (proj_mem 𝒱 1 v) (by decide), add_zero])
    (fun ξ hξ ↦ LinearMap.ext fun v ↦
      mem_dualGrading_iff.mp hξ 1 (proj 𝒱 1 v) (proj_mem 𝒱 1 v) (by decide))
    (fun ξ hξ ↦ LinearMap.ext fun v ↦
      mem_dualGrading_iff.mp hξ 0 (proj 𝒱 0 v) (proj_mem 𝒱 0 v) (by decide))
    (fun ξ hξ ↦ LinearMap.ext fun v ↦ by
      simp only [dualPrecomp, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply]
      conv_rhs => rw [← proj_zero_add_proj_one 𝒱 v, map_add]
      rw [mem_dualGrading_iff.mp hξ 0 (proj 𝒱 0 v) (proj_mem 𝒱 0 v) (by decide), zero_add])
/-- Homogeneous `(i, k)` component of the dual representation `ρ*`. -/
def dualRepCell (ℳ : ZMod 2 → Submodule R M) (𝒱 : ZMod 2 → Submodule R V)
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒱] (γ i k : ZMod 2)
    (ρ : M →ₗ[R] (V →ₗ[R] V)) : M →ₗ[R] ((V →ₗ[R] R) →ₗ[R] (V →ₗ[R] R)) :=
  -(koszulSign k (i + γ)) • LinearMap.mk₂ R
    (fun x ξ ↦ (proj (dualGrading 𝒱) k ξ).comp (ρ (proj ℳ i x)))
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp)
private lemma dualRepCell_apply (ℳ : ZMod 2 → Submodule R M) (𝒱 : ZMod 2 → Submodule R V)
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒱] (γ i k : ZMod 2)
    (ρ : M →ₗ[R] (V →ₗ[R] V)) (x : M) (ξ : V →ₗ[R] R) (v : V) :
    dualRepCell ℳ 𝒱 γ i k ρ x ξ v =
      -(koszulSign k (i + γ) • (proj (dualGrading 𝒱) k ξ) (ρ (proj ℳ i x) v)) := by
  rcases Int.units_eq_one_or (koszulSign k (i + γ)) with hs | hs <;> simp [dualRepCell, hs]
/-- The dual representation `ρ*(x)(ξ)(v) = -(-1)^(k(i+γ)) ξ(ρ(x)(v))` (Eq. (4.3))
for `x ∈ ℳ i` and `ξ ∈ dualGrading 𝒱 k`, extended linearly via homogeneous projections. -/
noncomputable def dualSuperLieRepresentation (ℳ : ZMod 2 → Submodule R M)
    (𝒱 : ZMod 2 → Submodule R V) [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒱]
    (γ : ZMod 2) (ρ : M →ₗ[R] (V →ₗ[R] V)) :
    M →ₗ[R] ((V →ₗ[R] R) →ₗ[R] (V →ₗ[R] R)) :=
  dualRepCell ℳ 𝒱 γ 0 0 ρ + dualRepCell ℳ 𝒱 γ 1 0 ρ +
    dualRepCell ℳ 𝒱 γ 0 1 ρ + dualRepCell ℳ 𝒱 γ 1 1 ρ
theorem dualSuperLieRepresentation_apply_of_mem (ℳ : ZMod 2 → Submodule R M)
    (𝒱 : ZMod 2 → Submodule R V) [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒱]
    (γ : ZMod 2) (ρ : M →ₗ[R] (V →ₗ[R] V)) {i k : ZMod 2} {x : M} {ξ : V →ₗ[R] R}
    (hx : x ∈ ℳ i) (hξ : ξ ∈ dualGrading 𝒱 k) (v : V) :
    dualSuperLieRepresentation ℳ 𝒱 γ ρ x ξ v = -(koszulSign k (i + γ) • ξ (ρ x v)) := by
  simp only [dualSuperLieRepresentation, LinearMap.add_apply, dualRepCell_apply,
    proj_indicator hx, proj_indicator hξ]
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one k with rfl | rfl <;> simp
/-- Proposition 4.2: if `(V, ρ)` is a representation of `(M, br)` of parity `γ`,
then `(V →ₗ[R] R, dualSuperLieRepresentation ℳ 𝒱 γ ρ)` is a representation of `(M, br)`. -/
theorem IsSuperLieRepresentation.dual {ℳ : ZMod 2 → Submodule R M}
    {𝒱 : ZMod 2 → Submodule R V} [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒱]
    {γ : ZMod 2} {br : M →ₗ[R] M →ₗ[R] M} {ρ : M →ₗ[R] (V →ₗ[R] V)}
    (hbr : IsHomogeneousBilinearMap ℳ γ br) (hρ : IsSuperLieRepresentation ℳ γ br 𝒱 ρ) :
    IsSuperLieRepresentation ℳ γ br (dualGrading 𝒱) (dualSuperLieRepresentation ℳ 𝒱 γ ρ) := by
  have hhom : ∀ ⦃i k : ZMod 2⦄ ⦃x : M⦄ ⦃ξ : V →ₗ[R] R⦄,
      x ∈ ℳ i → ξ ∈ dualGrading 𝒱 k →
        dualSuperLieRepresentation ℳ 𝒱 γ ρ x ξ ∈ dualGrading 𝒱 (i + k + γ) := by
    intro i k x ξ hx hξ j v hv hj
    rw [dualSuperLieRepresentation_apply_of_mem ℳ 𝒱 γ ρ hx hξ v]
    have hne : i + j + γ ≠ k := fun heq ↦ hj (zmod2_eq_of_add_eq i j k γ heq)
    rw [mem_dualGrading_iff.mp hξ (i + j + γ) (ρ x v) (hρ.1 hx hv) hne, smul_zero, neg_zero]
  refine ⟨hhom, fun i j x y hx hy ↦ linearMap_ext_of_mem (dualGrading 𝒱) fun k ξ hξ ↦
    LinearMap.ext fun v ↦ ?_⟩
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    dualSuperLieRepresentation_apply_of_mem ℳ 𝒱 γ ρ (hbr hx hy) hξ v,
    dualSuperLieRepresentation_apply_of_mem ℳ 𝒱 γ ρ hx (hhom hy hξ) v,
    dualSuperLieRepresentation_apply_of_mem ℳ 𝒱 γ ρ hy hξ (ρ x v),
    dualSuperLieRepresentation_apply_of_mem ℳ 𝒱 γ ρ hy (hhom hx hξ) v,
    dualSuperLieRepresentation_apply_of_mem ℳ 𝒱 γ ρ hx hξ (ρ y v)]
  have hrep := LinearMap.congr_fun (hρ.2 hx hy) v
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at hrep
  rw [hrep, map_sub, map_units_smul_linear ξ]
  simp only [smul_neg, smul_sub, smul_smul, neg_neg]
  rw [koszulSign_dual_2, koszulSign_dual_1]; abel
end DualRepresentation

/-! ### Section 4.2: Left and right derivations of Super-Lie superalgebras -/
section Derivations
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable (ℳ : ZMod 2 → Submodule R M) (γ : ZMod 2) (br : M →ₗ[R] M →ₗ[R] M)
/-- Definition 4.2: `D : M →ₗ[R] M` of parity `d` is a
*left derivation* of `(M, br)` of parity `γ` if
`D [x, y] = [D x, y] + (-1)^(d(i + γ)) • [x, D y]` for `x ∈ ℳ i`, `y : M`. -/
def IsLeftSuperLieDerivation (d : ZMod 2) (D : M →ₗ[R] M) : Prop :=
  TauCeti.LinearMap.IsHomogeneous D ℳ ℳ d ∧
    ∀ ⦃i : ZMod 2⦄ ⦃x : M⦄ (y : M), x ∈ ℳ i →
      D (br x y) = br (D x) y + koszulSign d (i + γ) • br x (D y)
@[simp]
theorem isLeftSuperLieDerivation_iff {d : ZMod 2} {D : M →ₗ[R] M} :
    IsLeftSuperLieDerivation ℳ γ br d D ↔
      TauCeti.LinearMap.IsHomogeneous D ℳ ℳ d ∧
        ∀ (i : ZMod 2) (x y : M), x ∈ ℳ i →
          D (br x y) = br (D x) y + koszulSign d (i + γ) • br x (D y) :=
  ⟨fun h ↦ ⟨h.1, fun _ _ y hx ↦ h.2 y hx⟩, fun h ↦ ⟨h.1, fun _ _ y hx ↦ h.2 _ _ y hx⟩⟩
/-- Definition 4.3: `D : M →ₗ[R] M` of parity `d` is a *right derivation* of `(M, br)` of
parity `γ` if `D [x, y] = [x, D y] + (-1)^(d(j + γ)) • [D x, y]` for `x : M`, `y ∈ ℳ j`. -/
def IsRightSuperLieDerivation (d : ZMod 2) (D : M →ₗ[R] M) : Prop :=
  TauCeti.LinearMap.IsHomogeneous D ℳ ℳ d ∧
    ∀ ⦃j : ZMod 2⦄ (x : M) ⦃y : M⦄, y ∈ ℳ j →
      D (br x y) = br x (D y) + koszulSign d (j + γ) • br (D x) y
@[simp]
theorem isRightSuperLieDerivation_iff {d : ZMod 2} {D : M →ₗ[R] M} :
    IsRightSuperLieDerivation ℳ γ br d D ↔
      TauCeti.LinearMap.IsHomogeneous D ℳ ℳ d ∧
        ∀ (j : ZMod 2) (x y : M), y ∈ ℳ j →
          D (br x y) = br x (D y) + koszulSign d (j + γ) • br (D x) y :=
  ⟨fun h ↦ ⟨h.1, fun _ x _ hy ↦ h.2 x hy⟩, fun h ↦ ⟨h.1, fun _ x _ hy ↦ h.2 _ x _ hy⟩⟩
/-- Equivalence between right derivations of `br` and left derivations of `br.flip`. -/
theorem isRightSuperLieDerivation_iff_left_flip {d : ZMod 2} {D : M →ₗ[R] M} :
    IsRightSuperLieDerivation ℳ γ br d D ↔ IsLeftSuperLieDerivation ℳ γ br.flip d D :=
  ⟨fun h ↦ ⟨h.1, fun _ _ x hy ↦ h.2 x hy⟩, fun h ↦ ⟨h.1, fun _ x _ hy ↦ h.2 x hy⟩⟩
/-- Lemma 4.1 (supercommutator closure): the supercommutator of left derivations of parities
`d₁` and `d₂` is a left derivation of parity `d₁ + d₂`. -/
theorem IsLeftSuperLieDerivation.supercommutator {ℳ : ZMod 2 → Submodule R M} {γ : ZMod 2}
    {br : M →ₗ[R] M →ₗ[R] M} {d₁ d₂ : ZMod 2} {D₁ D₂ : M →ₗ[R] M}
    (hD₁ : IsLeftSuperLieDerivation ℳ γ br d₁ D₁)
    (hD₂ : IsLeftSuperLieDerivation ℳ γ br d₂ D₂) :
    IsLeftSuperLieDerivation ℳ γ br (d₁ + d₂) (Superalgebra.supercommutator d₁ d₂ D₁ D₂) := by
  rw [isLeftSuperLieDerivation_iff]
  refine ⟨isHomogeneous_supercommutator hD₁.1 hD₂.1, fun i x y hx ↦ ?_⟩
  have h12 : D₁ (D₂ (br x y)) =
      br (D₁ (D₂ x)) y + koszulSign d₁ (i + d₂ + γ) • br (D₂ x) (D₁ y) +
        koszulSign d₂ (i + γ) • br (D₁ x) (D₂ y) +
        koszulSign (d₁ + d₂) (i + γ) • br x (D₁ (D₂ y)) := by
    rw [hD₂.2 y hx, map_add, map_units_smul_linear D₁, hD₁.2 y (hD₂.1.map_mem hx),
      hD₁.2 (D₂ y) hx, smul_add, smul_smul, ← koszulSign_add_left, add_comm d₂ d₁]; abel
  have h21 : koszulSign d₁ d₂ • D₂ (D₁ (br x y)) =
      koszulSign d₁ d₂ • br (D₂ (D₁ x)) y + koszulSign d₂ (i + γ) • br (D₁ x) (D₂ y) +
        koszulSign d₁ (i + d₂ + γ) • br (D₂ x) (D₁ y) +
        koszulSign (d₁ + d₂) (i + γ) • br x (koszulSign d₁ d₂ • D₂ (D₁ y)) := by
    rw [hD₁.2 y hx, map_add, map_units_smul_linear D₂, hD₂.2 y (hD₁.1.map_mem hx),
      hD₂.2 (D₁ y) hx]
    simp only [smul_add, smul_smul]
    have hs3 : (koszulSign d₁ d₂ * (koszulSign d₁ (i + γ) * koszulSign d₂ (i + γ))) •
        br x (D₂ (D₁ y)) = koszulSign (d₁ + d₂) (i + γ) • br x (koszulSign d₁ d₂ • D₂ (D₁ y)) := by
      rw [← koszulSign_add_left, mul_comm (koszulSign d₁ d₂), ← smul_smul,
        map_units_smul_linear (br x)]
    rw [koszulSign_comm_twist_1, koszulSign_comm_twist_2, hs3]; abel
  have hsub : br (D₁ (D₂ x) - koszulSign d₁ d₂ • D₂ (D₁ x)) y =
      br (D₁ (D₂ x)) y - koszulSign d₁ d₂ • br (D₂ (D₁ x)) y := by
    change br.flip y (D₁ (D₂ x) - koszulSign d₁ d₂ • D₂ (D₁ x)) = _
    rw [map_sub, map_units_smul_linear (br.flip y)]; rfl
  rw [supercommutator_linearMap_apply, supercommutator_linearMap_apply,
    supercommutator_linearMap_apply, h12, h21, hsub, map_sub (br x), smul_sub]; abel
/-- Lemma 4.2 (supercommutator closure): the supercommutator of right derivations of parities
`d₁` and `d₂` is a right derivation of parity `d₁ + d₂`. -/
theorem IsRightSuperLieDerivation.supercommutator {ℳ : ZMod 2 → Submodule R M} {γ : ZMod 2}
    {br : M →ₗ[R] M →ₗ[R] M} {d₁ d₂ : ZMod 2} {D₁ D₂ : M →ₗ[R] M}
    (hD₁ : IsRightSuperLieDerivation ℳ γ br d₁ D₁)
    (hD₂ : IsRightSuperLieDerivation ℳ γ br d₂ D₂) :
    IsRightSuperLieDerivation ℳ γ br (d₁ + d₂) (Superalgebra.supercommutator d₁ d₂ D₁ D₂) :=
  (isRightSuperLieDerivation_iff_left_flip ℳ γ br).mpr <|
    ((isRightSuperLieDerivation_iff_left_flip ℳ γ br).mp hD₁).supercommutator
      ((isRightSuperLieDerivation_iff_left_flip ℳ γ br).mp hD₂)
/-- The `R`-submodule of parity-`d` left derivations of `(M, br)`. -/
def leftSuperLieDerivationSubmodule (d : ZMod 2) : Submodule R (M →ₗ[R] M) where
  carrier := {D | IsLeftSuperLieDerivation ℳ γ br d D}
  zero_mem' := ⟨TauCeti.LinearMap.isHomogeneous_zero ℳ ℳ d, fun _ _ _ _ ↦ by simp⟩
  add_mem' h₁ h₂ := ⟨h₁.1.add h₂.1, fun _ x y hx ↦ by
    simp only [LinearMap.add_apply, h₁.2 y hx, h₂.2 y hx, map_add, smul_add]; abel⟩
  smul_mem' r _ h := ⟨h.1.smul r, fun i x y hx ↦ by
    simp only [LinearMap.smul_apply, h.2 y hx, map_smul, smul_add]
    rcases Int.units_eq_one_or (koszulSign d (i + γ)) with hs | hs <;> simp [hs]⟩
/-- The total `R`-submodule `Der^L₀(M) ⊔ Der^L₁(M)` of left derivations of `(M, br)`. -/
def totalLeftSuperLieDerivationSubmodule : Submodule R (M →ₗ[R] M) :=
  leftSuperLieDerivationSubmodule ℳ γ br 0 ⊔ leftSuperLieDerivationSubmodule ℳ γ br 1
/-- The `R`-submodule of parity-`d` right derivations of `(M, br)`. -/
def rightSuperLieDerivationSubmodule (d : ZMod 2) : Submodule R (M →ₗ[R] M) :=
  (leftSuperLieDerivationSubmodule ℳ γ br.flip d).copy {D | IsRightSuperLieDerivation ℳ γ br d D}
    (Set.ext fun _ ↦ isRightSuperLieDerivation_iff_left_flip ℳ γ br)
/-- The total `R`-submodule `Der^R₀(M) ⊔ Der^R₁(M)` of right derivations of `(M, br)`. -/
def totalRightSuperLieDerivationSubmodule : Submodule R (M →ₗ[R] M) :=
  rightSuperLieDerivationSubmodule ℳ γ br 0 ⊔ rightSuperLieDerivationSubmodule ℳ γ br 1
/-- Endomorphism homogeneous grading `TauCeti.LinearMap.homogeneousSubmodule ℳ ℳ`. -/
abbrev endHomSubmodule : ZMod 2 → Submodule R (M →ₗ[R] M) :=
  TauCeti.LinearMap.homogeneousSubmodule (R := R) (S := R) ℳ ℳ
private lemma isGradedSubmodule_sup_hom [DirectSum.Decomposition ℳ]
    {S₀ S₁ : Submodule R (M →ₗ[R] M)}
    (hS₀ : ∀ D ∈ S₀, TauCeti.LinearMap.IsHomogeneous D ℳ ℳ 0)
    (hS₁ : ∀ D ∈ S₁, TauCeti.LinearMap.IsHomogeneous D ℳ ℳ 1) :
    IsGradedSubmodule (endHomSubmodule ℳ) (S₀ ⊔ S₁) := by
  intro d D hD
  rcases Submodule.mem_sup.mp hD with ⟨D₀, hD₀, D₁, hD₁, rfl⟩
  have hpart : homogeneousPart ℳ ℳ d (D₀ + D₁) =
      homogeneousPart ℳ ℳ d D₀ + homogeneousPart ℳ ℳ d D₁ :=
    linearMap_ext_of_mem ℳ fun i x hx ↦ by
      simp only [LinearMap.add_apply, homogeneousPart_apply_of_mem ℳ ℳ d _ hx, map_add]
  rw [proj_homogeneousSubmodule_apply, hpart]
  rcases eq_zero_or_eq_one d with rfl | rfl
  · rw [homogeneousPart_of_isHomogeneous ℳ ℳ (hS₀ D₀ hD₀),
      homogeneousPart_eq_zero_of_isHomogeneous_ne ℳ ℳ (hS₁ D₁ hD₁) (by decide), add_zero]
    exact Submodule.mem_sup_left hD₀
  · rw [homogeneousPart_eq_zero_of_isHomogeneous_ne ℳ ℳ (hS₀ D₀ hD₀) (by decide),
      homogeneousPart_of_isHomogeneous ℳ ℳ (hS₁ D₁ hD₁), zero_add]
    exact Submodule.mem_sup_right hD₁
/-- Closedness of `S 0 ⊔ S 1` under the endomorphism supercommutator. -/
theorem bracket_mem_sup_hom [DirectSum.Decomposition ℳ]
    {S : ZMod 2 → Submodule R (M →ₗ[R] M)}
    (hShom : ∀ d, ∀ D ∈ S d, TauCeti.LinearMap.IsHomogeneous D ℳ ℳ d)
    (hScomm : ∀ a b, ∀ F ∈ S a, ∀ G ∈ S b, supercommutator a b F G ∈ S (a + b))
    {D E : M →ₗ[R] M} (hD : D ∈ S 0 ⊔ S 1) (hE : E ∈ S 0 ⊔ S 1) :
    (LieSuperalgebra.ofGradedAlgebra (endHomSubmodule ℳ)).bracket D E ∈ S 0 ⊔ S 1 := by
  have hpair : ∀ (a b : ZMod 2) (F G : M →ₗ[R] M), F ∈ S a → G ∈ S b →
      (LieSuperalgebra.ofGradedAlgebra (endHomSubmodule ℳ)).bracket F G ∈ S 0 ⊔ S 1 := by
    intro a b F G hF hG
    rw [LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem (endHomSubmodule ℳ)
      (TauCeti.LinearMap.mem_homogeneousSubmodule.mpr (hShom a F hF))
      (TauCeti.LinearMap.mem_homogeneousSubmodule.mpr (hShom b G hG))]
    have hFG := hScomm a b F hF G hG
    rcases eq_zero_or_eq_one (a + b) with hab | hab
    · rw [hab] at hFG; exact Submodule.mem_sup_left hFG
    · rw [hab] at hFG; exact Submodule.mem_sup_right hFG
  rcases Submodule.mem_sup.mp hD with ⟨D₀, hD₀, D₁, hD₁, rfl⟩
  rcases Submodule.mem_sup.mp hE with ⟨E₀, hE₀, E₁, hE₁, rfl⟩
  simp only [map_add, LinearMap.add_apply]
  exact add_mem (add_mem (hpair 0 0 D₀ E₀ hD₀ hE₀) (hpair 1 0 D₁ E₀ hD₁ hE₀))
    (add_mem (hpair 0 1 D₀ E₁ hD₀ hE₁) (hpair 1 1 D₁ E₁ hD₁ hE₁))
private lemma lieSuperalgebra_to_isSuperLieSuperalgebra {L : Type*} [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] (hL : LieSuperalgebra R ℒ) :
    IsSuperLieSuperalgebra ℒ 0 hL.bracket :=
  ⟨fun _ _ _ _ hx hy ↦ by simpa only [add_zero] using LieSuperalgebra.bracket_mem_grading hx hy,
   fun _ _ _ _ hx hy ↦ by
     simpa only [shiftedKoszulSign_zero] using LieSuperalgebra.bracket_skew hx hy,
   fun _ _ _ _ _ _ hx hy hz ↦ by
     simpa only [shiftedKoszulSign_zero] using LieSuperalgebra.bracket_jacobi_cyclic ℒ hx hy hz⟩
/-- Lemma 4.1 (`IsGradedSubmodule`): the total left-derivation submodule is graded. -/
theorem isGradedSubmodule_totalLeftSuperLieDerivationSubmodule [DirectSum.Decomposition ℳ] :
    IsGradedSubmodule (endHomSubmodule ℳ) (totalLeftSuperLieDerivationSubmodule ℳ γ br) :=
  isGradedSubmodule_sup_hom ℳ (S₀ := leftSuperLieDerivationSubmodule ℳ γ br 0)
    (S₁ := leftSuperLieDerivationSubmodule ℳ γ br 1) (fun _ h ↦ h.1) (fun _ h ↦ h.1)
/-- Lemma 4.1 (`LieSuperalgebra`): left derivations form a `LieSuperalgebra`. -/
@[instance_reducible]
def leftSuperLieDerivationLieSuperalgebra [DirectSum.Decomposition ℳ] :
    let _ := decompositionSubGrading (endHomSubmodule ℳ)
      (isGradedSubmodule_totalLeftSuperLieDerivationSubmodule ℳ γ br)
    LieSuperalgebra R (subGrading (endHomSubmodule ℳ)
      (totalLeftSuperLieDerivationSubmodule ℳ γ br)) :=
  let _ := LieSuperalgebra.ofGradedAlgebra (endHomSubmodule ℳ)
  LieSuperalgebra.subalgebra (endHomSubmodule ℳ)
    (isGradedSubmodule_totalLeftSuperLieDerivationSubmodule ℳ γ br)
    (fun _ hD _ hE ↦ bracket_mem_sup_hom ℳ (S := leftSuperLieDerivationSubmodule ℳ γ br)
      (fun _ _ h ↦ h.1) (fun _ _ _ hF _ hG ↦ hF.supercommutator hG) hD hE)
/-- Lemma 4.1 (`IsSuperLieSuperalgebra`): left derivations form an even Super-Lie superalgebra. -/
theorem isSuperLieSuperalgebra_leftSuperLieDerivation [DirectSum.Decomposition ℳ] :
    let _ := decompositionSubGrading (endHomSubmodule ℳ)
      (isGradedSubmodule_totalLeftSuperLieDerivationSubmodule ℳ γ br)
    IsSuperLieSuperalgebra (subGrading (endHomSubmodule ℳ)
      (totalLeftSuperLieDerivationSubmodule ℳ γ br)) 0
      (leftSuperLieDerivationLieSuperalgebra ℳ γ br).bracket := by
  let _ := decompositionSubGrading (endHomSubmodule ℳ)
    (isGradedSubmodule_totalLeftSuperLieDerivationSubmodule ℳ γ br)
  exact lieSuperalgebra_to_isSuperLieSuperalgebra _ (leftSuperLieDerivationLieSuperalgebra ℳ γ br)
/-- Example 4.2: for `x ∈ ℳ i`, `adLeft br x` is a left derivation of parity `i + γ`. -/
theorem isLeftSuperLieDerivation_adLeft [DirectSum.Decomposition ℳ]
    (hbr : IsSuperLieSuperalgebra ℳ γ br) {i : ZMod 2} {x : M} (hx : x ∈ ℳ i) :
    IsLeftSuperLieDerivation ℳ γ br (i + γ) (adLeft br x) := by
  refine ⟨TauCeti.LinearMap.isHomogeneous_def.mpr fun j y hy ↦ ?_, fun j y z hy ↦ ?_⟩
  · have hmem := hbr.1 hx hy; rwa [add_comm i j, add_assoc] at hmem
  · simp only [adLeft_apply]
    exact eq_add_of_sub_eq (isSuperLieSuperalgebra_left_leibniz hbr hx hy z).symm
/-- Lemma 4.2 (`IsGradedSubmodule`): the total right-derivation submodule is graded. -/
theorem isGradedSubmodule_totalRightSuperLieDerivationSubmodule [DirectSum.Decomposition ℳ] :
    IsGradedSubmodule (endHomSubmodule ℳ) (totalRightSuperLieDerivationSubmodule ℳ γ br) :=
  isGradedSubmodule_sup_hom ℳ (S₀ := rightSuperLieDerivationSubmodule ℳ γ br 0)
    (S₁ := rightSuperLieDerivationSubmodule ℳ γ br 1) (fun _ h ↦ h.1) (fun _ h ↦ h.1)
/-- Lemma 4.2 (`LieSuperalgebra`): right derivations form a `LieSuperalgebra`. -/
@[instance_reducible]
def rightSuperLieDerivationLieSuperalgebra [DirectSum.Decomposition ℳ] :
    let _ := decompositionSubGrading (endHomSubmodule ℳ)
      (isGradedSubmodule_totalRightSuperLieDerivationSubmodule ℳ γ br)
    LieSuperalgebra R (subGrading (endHomSubmodule ℳ)
      (totalRightSuperLieDerivationSubmodule ℳ γ br)) :=
  let _ := LieSuperalgebra.ofGradedAlgebra (endHomSubmodule ℳ)
  LieSuperalgebra.subalgebra (endHomSubmodule ℳ)
    (isGradedSubmodule_totalRightSuperLieDerivationSubmodule ℳ γ br)
    (fun _ hD _ hE ↦ bracket_mem_sup_hom ℳ (S := rightSuperLieDerivationSubmodule ℳ γ br)
      (fun _ _ h ↦ h.1) (fun _ _ _ hF _ hG ↦ hF.supercommutator hG) hD hE)
/-- Lemma 4.2 (`IsSuperLieSuperalgebra`): right derivations form an even Super-Lie superalgebra. -/
theorem isSuperLieSuperalgebra_rightSuperLieDerivation [DirectSum.Decomposition ℳ] :
    let _ := decompositionSubGrading (endHomSubmodule ℳ)
      (isGradedSubmodule_totalRightSuperLieDerivationSubmodule ℳ γ br)
    IsSuperLieSuperalgebra (subGrading (endHomSubmodule ℳ)
      (totalRightSuperLieDerivationSubmodule ℳ γ br)) 0
      (rightSuperLieDerivationLieSuperalgebra ℳ γ br).bracket := by
  let _ := decompositionSubGrading (endHomSubmodule ℳ)
    (isGradedSubmodule_totalRightSuperLieDerivationSubmodule ℳ γ br)
  exact lieSuperalgebra_to_isSuperLieSuperalgebra _ (rightSuperLieDerivationLieSuperalgebra ℳ γ br)
/-- Example 4.3: for `x ∈ ℳ i`, `adRight br x` is a right derivation of parity `i + γ`. -/
theorem isRightSuperLieDerivation_adRight [DirectSum.Decomposition ℳ]
    (hbr : IsSuperLieSuperalgebra ℳ γ br) {i : ZMod 2} {x : M} (hx : x ∈ ℳ i) :
    IsRightSuperLieDerivation ℳ γ br (i + γ) (adRight br x) := by
  refine ⟨TauCeti.LinearMap.isHomogeneous_def.mpr fun j y hy ↦ ?_, fun j y z hy ↦ ?_⟩
  · have hmem := hbr.1 hy hx; rwa [add_assoc] at hmem
  · simp only [adRight_apply]
    rw [isSuperLieSuperalgebra_right_leibniz hbr y hy hx, shiftedKoszulSign_comm γ j i,
      shiftedKoszulSign_def]
/-- The inverse of a homogeneous linear equivalence `D : M ≃ₗ[R] M` of parity `d : ZMod 2` is
also homogeneous of parity `d`. -/
theorem isHomogeneous_symm_of_isHomogeneous [DirectSum.Decomposition ℳ]
    {d : ZMod 2} {D : M ≃ₗ[R] M} (hD : TauCeti.LinearMap.IsHomogeneous D.toLinearMap ℳ ℳ d) :
    TauCeti.LinearMap.IsHomogeneous D.symm.toLinearMap ℳ ℳ d := by
  refine TauCeti.LinearMap.isHomogeneous_def.mpr fun i X hX ↦ ?_
  have hdecomp : proj ℳ (i + d) (D.symm X) + proj ℳ (i + d + 1) (D.symm X) = D.symm X := by
    rcases eq_zero_or_eq_one (i + d) with hid | hid
    · rw [hid, zero_add]; exact proj_zero_add_proj_one ℳ (D.symm X)
    · rw [hid, show (1 : ZMod 2) + 1 = 0 by decide, add_comm]
      exact proj_zero_add_proj_one ℳ (D.symm X)
  set z := proj ℳ (i + d + 1) (D.symm X)
  have hz1 : D z ∈ ℳ (i + 1) := by
    have hm := hD.map_mem (proj_mem ℳ (i + d + 1) (D.symm X))
    rwa [zmod2_add_one_add_self i d] at hm
  have hz2 : D z ∈ ℳ i := by
    have hap : D (proj ℳ (i + d) (D.symm X)) + D z = X := by
      rw [← map_add, hdecomp, D.apply_symm_apply]
    have hm : D (proj ℳ (i + d) (D.symm X)) ∈ ℳ i := by
      have hm' := hD.map_mem (proj_mem ℳ (i + d) (D.symm X))
      rwa [zmod2_add_add_self i d] at hm'
    rw [eq_sub_of_add_eq' hap]; exact Submodule.sub_mem _ hX hm
  have hz0 : z = 0 := D.injective (by
    rw [map_zero]; exact eq_zero_of_mem_of_mem_add_one ℳ hz2 hz1)
  have hgoal : proj ℳ (i + d) (D.symm X) + z = D.symm X := hdecomp
  rw [hz0, add_zero] at hgoal
  have hmem : proj ℳ (i + d) (D.symm X) ∈ ℳ (i + d) := proj_mem ℳ (i + d) (D.symm X)
  rwa [hgoal] at hmem
/-- Theorem 4.1(1): a homogeneous linear equivalence `D : M ≃ₗ[R] M` of parity `d` is a left
derivation iff `D.symm` is a right Rota–Baxter operator of parity `d`. -/
theorem isLeftSuperLieDerivation_iff_rightRotaBaxter [DirectSum.Decomposition ℳ]
    {d : ZMod 2} {D : M ≃ₗ[R] M} (hD : TauCeti.LinearMap.IsHomogeneous D.toLinearMap ℳ ℳ d) :
    IsLeftSuperLieDerivation ℳ γ br d D.toLinearMap ↔
      (TauCeti.LinearMap.IsHomogeneous D.symm.toLinearMap ℳ ℳ d ∧
        ∀ ⦃i j : ZMod 2⦄ ⦃X Y : M⦄, X ∈ ℳ i → Y ∈ ℳ j →
          br (D.symm X) (D.symm Y) =
            D.symm (koszulSign d (i + d + γ) • br (D.symm X) Y + br X (D.symm Y))) := by
  have hDsymm := isHomogeneous_symm_of_isHomogeneous ℳ hD
  constructor
  · intro hLD
    refine ⟨hDsymm, fun i j X Y hX hY ↦ ?_⟩
    have heq := hLD.2 (D.symm Y) (hDsymm.map_mem hX)
    simp only [LinearEquiv.coe_coe, D.apply_symm_apply] at heq
    apply D.injective; rw [D.apply_symm_apply, heq, add_comm]
  · rintro ⟨_, hRB⟩
    refine ⟨hD, fun i x y hx ↦ ?_⟩
    have hfun : D.toLinearMap.comp (br x) =
        br (D x) + koszulSign d (i + γ) • (br x).comp D.toLinearMap := by
      refine linearMap_ext_of_mem ℳ fun j w hw ↦ ?_
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.add_apply,
        LinearMap.smul_apply]
      have hr' := congrArg D (hRB (hD.map_mem hx) (hD.map_mem hw))
      simp only [LinearEquiv.coe_coe, D.apply_symm_apply, D.symm_apply_apply] at hr'
      rw [zmod2_add_add_add_self i d γ, add_comm] at hr'; exact hr'
    exact LinearMap.congr_fun hfun y
/-- Theorem 4.1(2): a homogeneous linear equivalence `D : M ≃ₗ[R] M` of parity `d` is a right
derivation iff `D.symm` is a left Rota–Baxter operator of parity `d`. -/
theorem isRightSuperLieDerivation_iff_leftRotaBaxter [DirectSum.Decomposition ℳ]
    {d : ZMod 2} {D : M ≃ₗ[R] M} (hD : TauCeti.LinearMap.IsHomogeneous D.toLinearMap ℳ ℳ d) :
    IsRightSuperLieDerivation ℳ γ br d D.toLinearMap ↔
      (TauCeti.LinearMap.IsHomogeneous D.symm.toLinearMap ℳ ℳ d ∧
        ∀ ⦃i j : ZMod 2⦄ ⦃X Y : M⦄, X ∈ ℳ i → Y ∈ ℳ j →
          br (D.symm X) (D.symm Y) =
            D.symm (br (D.symm X) Y + koszulSign d (j + d + γ) • br X (D.symm Y))) := by
  refine (isRightSuperLieDerivation_iff_left_flip ℳ γ br).trans ?_
  refine (isLeftSuperLieDerivation_iff_rightRotaBaxter ℳ γ br.flip hD).trans ?_
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun i j X Y hX hY ↦ by
      simpa only [LinearMap.flip_apply, add_comm] using h₂ hY hX⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun i j X Y hX hY ↦ by
      simpa only [LinearMap.flip_apply, add_comm] using h₂ hY hX⟩⟩
end Derivations
end Papers.arxiv_2407_00618
