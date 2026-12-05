module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nil Mansuroglu, Bouzid Mosbahi,
   "Generalized derivations of BiHom-supertrialgebras", arXiv:2404.12112 (v1),
   https://arxiv.org/abs/2404.12112v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2404_12112.Morphisms

/-!
# Section 3 Derivations, Generalized Derivations, Centroids, Centralizers, and `D(S)`

Untwisted and `(γ^s ξ^r)`-twisted derivations, quasiderivations, generalized derivations, central
derivations, centroids, quasicentroids, centralizers, and centers (`main.tex:505-673`), with
`D ≤ QD ≤ GD` and the Lie superalgebra structure on `D(S)`.

## Main declarations

- `sup_biSup`, `sup_biSup_induction`, `bilinear_mem_sup_biSup_of_pieces`,
  `isGradedSubmodule_sup_biSup`: graded `(s, r, k)` lattice and extraction helpers.
- `triOp`, `twistPow`, `CommutesTwists`: operation selector, `γ^s ∘ ξ^r`, twist commutation.
- `IsSuperTrialgebraDer`, `IsBiHomDer`, `IsQuasiBiHomDer`, `IsGenBiHomDer`, `IsCentralBiHomDer`,
  `IsBiHomCentroid`, `IsBiHomQuasiCentroid`, and their `*Piece`, `*Fixed`, `*Submodule` submodules.
- `centralizerSet`, `bihomCentralizerSet`, `centerSubmodule`, `bihomCenterSubmodule`,
  `bihomCentralizerSet_eq_centralizerSet_of_bijective`,
  `bihomCenterSubmodule_eq_centerSubmodule_of_bijective`.
- `derSubmodule_le_qderSubmodule`, `qderSubmodule_le_gderSubmodule`,
  `supercommutator_mem_derPiece`, `bracket_mem_derSubmodule`, `derLieSuperalgebra`.

## Source correspondence

- `main.tex` (`arXiv:2404.12112v1`), Section 3:
  Definition 3.1 (L506–522) and Lie superalgebra construction on `D(S)` (L523–526),
  Definition 3.2 (L527–540), Definition 3.3 (L542–554), Remark 3.1 (L555–558),
  Definition 3.4 (L560–569), Definition 3.6 (L590–601), Definition 3.7 (L602–609), and
  Definition 3.10 (L668–673).

## Formalization Notes

- Definitions 3.1–3.3, 3.6, and 3.10 (`L517–519`, `L532–534`, `L547–549`, `L594–596`, `L670`)
  omit the Koszul sign `(-1)^{|δ||d|}` required for odd supercommutator closure; `L519` writes
  `γ^s ξ^r(p)`; `L594–596` writes quadratic `δ(d) ∘ δ(v)` with fixed `γξ` instead of `δ(d ∘ v)`
  with `γ^s ξ^r`; `L670` omits twist commutation and `γ^s ξ^r`.
- `L524–525` writes `[δ, δ'] = δ ⊥ δ' - (-1)^{|δ||δ'|} δ ⊥ δ'` instead of the composition
  supercommutator `δ ∘ δ' - (-1)^{|δ||δ'|} δ' ∘ δ` and calls `D(S)` a Lie supertrialgebra instead
  of a Lie superalgebra.
- Definition 3.2 (`L532–534`) writes uncoupled `δ^{(i)}` instead of companion maps `(δ, δ', δ'')`;
  Definition 3.4 (`L564–565`) omits twists, `γ^s ξ^r(d) ∘ δ(v) = 0`, and writes `δ g(d) ⊥ v = 0`.
-/

public section

namespace Papers.arxiv_2404_12112

open Superalgebra
open TauCeti.LinearMap (IsHomogeneous isHomogeneous_zero isHomogeneous_id
  homogeneousSubmodule mem_homogeneousSubmodule)

/-! ### Graded lattice and bilinear extraction helpers -/

section LatticeHelpers
section
variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

private def mkSubmoduleOfPred {C : M → Prop} (h0 : C 0)
    (hadd : ∀ a b, C a → C b → C (a + b)) (hsmul : ∀ (c : R) a, C a → C (c • a)) :
    Submodule R M where
  carrier := {x | C x}
  zero_mem' := h0
  add_mem' ha hb := hadd _ _ ha hb
  smul_mem' c _ h := hsmul c _ h

/-- Internal sum `(⨆ s, ⨆ r, P s r 0) ⊔ (⨆ s, ⨆ r, P s r 1)` over `(s, r, k)`. -/
def sup_biSup (P : ℕ → ℕ → ZMod 2 → Submodule R M) : Submodule R M :=
  (⨆ s, ⨆ r, P s r 0) ⊔ (⨆ s, ⨆ r, P s r 1)
theorem sup_biSup_def (P : ℕ → ℕ → ZMod 2 → Submodule R M) :
    sup_biSup P = (⨆ s, ⨆ r, P s r 0) ⊔ (⨆ s, ⨆ r, P s r 1) := by rfl
theorem piece_le_sup_biSup (P : ℕ → ℕ → ZMod 2 → Submodule R M) (s r : ℕ) (k : ZMod 2) :
    P s r k ≤ sup_biSup P := by
  rw [sup_biSup_def]; rcases eq_zero_or_eq_one k with rfl | rfl
  · exact le_trans (le_iSup (fun r ↦ P s r 0) r)
      (le_trans (le_iSup (fun s ↦ ⨆ r, P s r 0) s) le_sup_left)
  · exact le_trans (le_iSup (fun r ↦ P s r 1) r)
      (le_trans (le_iSup (fun s ↦ ⨆ r, P s r 1) s) le_sup_right)
theorem mem_sup_biSup_of_mem (P : ℕ → ℕ → ZMod 2 → Submodule R M) {s r : ℕ} {k : ZMod 2} {x : M}
    (hx : x ∈ P s r k) : x ∈ sup_biSup P := piece_le_sup_biSup P s r k hx
@[simp, grind =] theorem sup_biSup_le_iff {P : ℕ → ℕ → ZMod 2 → Submodule R M}
    {N : Submodule R M} : sup_biSup P ≤ N ↔ ∀ s r k, P s r k ≤ N := by
  refine ⟨fun h s r k ↦ (piece_le_sup_biSup P s r k).trans h, fun h ↦ ?_⟩
  rw [sup_biSup_def]
  exact sup_le (iSup_le fun s ↦ iSup_le fun r ↦ h s r 0) (iSup_le fun s ↦ iSup_le fun r ↦ h s r 1)
theorem sup_biSup_mono {P Q : ℕ → ℕ → ZMod 2 → Submodule R M} (h : ∀ s r k, P s r k ≤ Q s r k) :
    sup_biSup P ≤ sup_biSup Q :=
  sup_biSup_le_iff.mpr fun s r k ↦ (h s r k).trans (piece_le_sup_biSup Q s r k)
theorem sup_biSup_induction {P : ℕ → ℕ → ZMod 2 → Submodule R M} {C : M → Prop} (h0 : C 0)
    (hadd : ∀ a b, C a → C b → C (a + b)) (hsmul : ∀ (c : R) a, C a → C (c • a))
    (hp : ∀ s r k, ∀ x ∈ P s r k, C x) {x : M} (hx : x ∈ sup_biSup P) : C x :=
  (sup_biSup_le_iff (N := mkSubmoduleOfPred h0 hadd hsmul)).mpr
    (fun s r k z hz ↦ hp s r k z hz) hx
section
variable (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ]
theorem isGradedSubmodule_sup_of_le {P₀ P₁ : Submodule R M} (h0 : P₀ ≤ ℳ 0) (h1 : P₁ ≤ ℳ 1) :
    IsGradedSubmodule ℳ (P₀ ⊔ P₁) := by
  rw [isGradedSubmodule_iff]; intro i x hx
  refine (sup_le (fun y hy ↦ ?_) (fun y hy ↦ ?_) : P₀ ⊔ P₁ ≤ (P₀ ⊔ P₁).comap (proj ℳ i)) hx
  · change proj ℳ i y ∈ P₀ ⊔ P₁; rcases eq_zero_or_eq_one i with rfl | rfl
    · rw [proj_of_mem_same ℳ (h0 hy)]; exact Submodule.mem_sup_left hy
    · rw [proj_of_mem_ne ℳ (h0 hy) (by decide)]; exact zero_mem _
  · change proj ℳ i y ∈ P₀ ⊔ P₁; rcases eq_zero_or_eq_one i with rfl | rfl
    · rw [proj_of_mem_ne ℳ (h1 hy) (by decide)]; exact zero_mem _
    · rw [proj_of_mem_same ℳ (h1 hy)]; exact Submodule.mem_sup_right hy
theorem isGradedSubmodule_piece_sup {P : ZMod 2 → Submodule R M} (hP : ∀ k, P k ≤ ℳ k) :
    IsGradedSubmodule ℳ (P 0 ⊔ P 1) := isGradedSubmodule_sup_of_le ℳ (hP 0) (hP 1)
theorem isGradedSubmodule_sup_biSup {P : ℕ → ℕ → ZMod 2 → Submodule R M}
    (hP : ∀ s r k, P s r k ≤ ℳ k) : IsGradedSubmodule ℳ (sup_biSup P) := by
  rw [sup_biSup_def]; exact isGradedSubmodule_sup_of_le ℳ
    (iSup_le fun s ↦ iSup_le fun r ↦ hP s r 0) (iSup_le fun s ↦ iSup_le fun r ↦ hP s r 1)
end
end
theorem bilinear_mem_sup_biSup_of_pieces {R M₁ M₂ M₃ : Type*} [CommSemiring R]
    [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂] [AddCommMonoid M₃]
    [Module R M₃] {P : ℕ → ℕ → ZMod 2 → Submodule R M₁} {Q : ℕ → ℕ → ZMod 2 → Submodule R M₂}
    {F : M₁ →ₗ[R] M₂ →ₗ[R] M₃} {N : Submodule R M₃}
    (h : ∀ s₁ r₁ k₁ s₂ r₂ k₂, ∀ x ∈ P s₁ r₁ k₁, ∀ y ∈ Q s₂ r₂ k₂, F x y ∈ N) :
    ∀ x ∈ sup_biSup P, ∀ y ∈ sup_biSup Q, F x y ∈ N := by
  intro x hx; change sup_biSup Q ≤ N.comap (F x); rw [sup_biSup_le_iff]
  intro s₂ r₂ k₂ y hy
  exact (sup_biSup_le_iff (N := N.comap (F.flip y))).mpr
    (fun s₁ r₁ k₁ z hz ↦ h s₁ r₁ k₁ s₂ r₂ k₂ z hz y hy) hx
end LatticeHelpers

/-! ### Twist power endomorphisms, commutation with `γ, ξ`, and `triOp` -/

section TwistPow
variable {R S : Type*} [CommRing R] [AddCommGroup S] [Module R S] {𝒮 : ZMod 2 → Submodule R S}
variable (T : BiHomSuperTrialgebra R 𝒮)

/-- Selector over `T.dashv`, `T.vdash`, and `T.botOp`. -/
def triOp : Fin 3 → S →ₗ[R] S →ₗ[R] S | 0 => T.dashv | 1 => T.vdash | 2 => T.botOp
@[simp, grind =] theorem triOp_zero : triOp T 0 = T.dashv := by rfl
@[simp, grind =] theorem triOp_one : triOp T 1 = T.vdash := by rfl
@[simp, grind =] theorem triOp_two : triOp T 2 = T.botOp := by rfl

/-- The `(s, r)`-fold twist endomorphism `γ^s ∘ ξ^r` of a `BiHomSuperTrialgebra`. -/
def twistPow (s r : ℕ) : S →ₗ[R] S := T.gamma ^ s * T.xi ^ r
theorem twistPow_def (s r : ℕ) : twistPow T s r = T.gamma ^ s * T.xi ^ r := by rfl
@[simp, grind =] theorem twistPow_zero_zero : twistPow T 0 0 = LinearMap.id := by
  rw [twistPow_def, pow_zero, pow_zero, mul_one, Module.End.one_eq_id]
theorem twistPow_add (s₁ r₁ s₂ r₂ : ℕ) :
    twistPow T (s₁ + s₂) (r₁ + r₂) = (twistPow T s₁ r₁).comp (twistPow T s₂ r₂) := by
  rw [twistPow_def, twistPow_def, twistPow_def, pow_add, pow_add, ← Module.End.mul_eq_comp,
    mul_assoc, ← mul_assoc (T.gamma ^ s₂), (Commute.pow_pow T.gamma_comp_xi s₂ r₁).eq,
    mul_assoc, ← mul_assoc (T.gamma ^ s₁)]
theorem twistPow_comm (s₁ r₁ s₂ r₂ : ℕ) :
    (twistPow T s₁ r₁).comp (twistPow T s₂ r₂) = (twistPow T s₂ r₂).comp (twistPow T s₁ r₁) := by
  rw [← twistPow_add, ← twistPow_add, add_comm s₁ s₂, add_comm r₁ r₂]
private lemma isHomogeneous_zero_pow {f : S →ₗ[R] S} (hf : IsHomogeneous f 𝒮 𝒮 0) (n : ℕ) :
    IsHomogeneous (f ^ n) 𝒮 𝒮 0 := by
  induction n with
  | zero => rw [pow_zero, Module.End.one_eq_id]; exact isHomogeneous_id 𝒮
  | succ n ih => rw [pow_succ, Module.End.mul_eq_comp]; simpa only [add_zero] using ih.comp hf
theorem isHomogeneous_zero_twistPow (s r : ℕ) : IsHomogeneous (twistPow T s r) 𝒮 𝒮 0 := by
  rw [twistPow_def, Module.End.mul_eq_comp]
  simpa only [add_zero] using
    (isHomogeneous_zero_pow T.even_gamma s).comp (isHomogeneous_zero_pow T.even_xi r)
theorem twistPow_mem (s r : ℕ) {i : ZMod 2} {x : S} (hx : x ∈ 𝒮 i) : twistPow T s r x ∈ 𝒮 i := by
  simpa only [add_zero] using (isHomogeneous_zero_twistPow T s r).map_mem hx
theorem twistPow_comm_of_comm {T : BiHomSuperTrialgebra R 𝒮} {δ : S →ₗ[R] S}
    (hγ : T.gamma.comp δ = δ.comp T.gamma) (hξ : T.xi.comp δ = δ.comp T.xi) (s r : ℕ) :
    (twistPow T s r).comp δ = δ.comp (twistPow T s r) := by
  rw [twistPow_def, ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp]
  exact (Commute.pow_left hγ s).mul_left (Commute.pow_left hξ r)
theorem twistPow_apply_of_comm {T : BiHomSuperTrialgebra R 𝒮} {δ : S →ₗ[R] S}
    (hγ : T.gamma.comp δ = δ.comp T.gamma) (hξ : T.xi.comp δ = δ.comp T.xi) (s r : ℕ) (x : S) :
    twistPow T s r (δ x) = δ (twistPow T s r x) :=
  LinearMap.congr_fun (twistPow_comm_of_comm hγ hξ s r) x

/-- Commutation of an endomorphism `δ` with both twisting maps `T.gamma` and `T.xi`. -/
def CommutesTwists (δ : S →ₗ[R] S) : Prop :=
  T.gamma.comp δ = δ.comp T.gamma ∧ T.xi.comp δ = δ.comp T.xi
theorem commutesTwists_def (δ : S →ₗ[R] S) :
    CommutesTwists T δ = (T.gamma.comp δ = δ.comp T.gamma ∧ T.xi.comp δ = δ.comp T.xi) := by rfl
@[simp, grind =] theorem commutesTwists_iff {T : BiHomSuperTrialgebra R 𝒮} {δ : S →ₗ[R] S} :
    CommutesTwists T δ ↔ T.gamma.comp δ = δ.comp T.gamma ∧ T.xi.comp δ = δ.comp T.xi := by rfl
theorem commutesTwists_zero : CommutesTwists T (0 : S →ₗ[R] S) :=
  ⟨by simp only [LinearMap.comp_zero, LinearMap.zero_comp],
   by simp only [LinearMap.comp_zero, LinearMap.zero_comp]⟩
theorem commutesTwists_id : CommutesTwists T (LinearMap.id : S →ₗ[R] S) :=
  ⟨by simp only [LinearMap.comp_id, LinearMap.id_comp],
   by simp only [LinearMap.comp_id, LinearMap.id_comp]⟩

namespace CommutesTwists
variable {T : BiHomSuperTrialgebra R 𝒮} {δ δ₁ δ₂ : S →ₗ[R] S}
theorem twistPow_comm (h : CommutesTwists T δ) (s r : ℕ) :
    (twistPow T s r).comp δ = δ.comp (twistPow T s r) := twistPow_comm_of_comm h.1 h.2 s r
theorem twistPow_apply (h : CommutesTwists T δ) (s r : ℕ) (x : S) :
    twistPow T s r (δ x) = δ (twistPow T s r x) := LinearMap.congr_fun (h.twistPow_comm s r) x
theorem add (h₁ : CommutesTwists T δ₁) (h₂ : CommutesTwists T δ₂) : CommutesTwists T (δ₁ + δ₂) :=
  ⟨by simp only [LinearMap.comp_add, LinearMap.add_comp, h₁.1, h₂.1],
   by simp only [LinearMap.comp_add, LinearMap.add_comp, h₁.2, h₂.2]⟩
theorem neg (h : CommutesTwists T δ) : CommutesTwists T (-δ) :=
  ⟨by simp only [LinearMap.comp_neg, LinearMap.neg_comp, h.1],
   by simp only [LinearMap.comp_neg, LinearMap.neg_comp, h.2]⟩
theorem sub (h₁ : CommutesTwists T δ₁) (h₂ : CommutesTwists T δ₂) : CommutesTwists T (δ₁ - δ₂) :=
  sub_eq_add_neg δ₁ δ₂ ▸ h₁.add h₂.neg
theorem smul (h : CommutesTwists T δ) (c : R) : CommutesTwists T (c • δ) :=
  ⟨by simp only [LinearMap.comp_smul, LinearMap.smul_comp, h.1],
   by simp only [LinearMap.comp_smul, LinearMap.smul_comp, h.2]⟩
theorem comp (h₁ : CommutesTwists T δ₁) (h₂ : CommutesTwists T δ₂) :
    CommutesTwists T (δ₁.comp δ₂) :=
  ⟨by rw [← LinearMap.comp_assoc, h₁.1, LinearMap.comp_assoc, h₂.1, ← LinearMap.comp_assoc],
   by rw [← LinearMap.comp_assoc, h₁.2, LinearMap.comp_assoc, h₂.2, ← LinearMap.comp_assoc]⟩
theorem supercommutator (h₁ : CommutesTwists T δ₁) (h₂ : CommutesTwists T δ₂) (k₁ k₂ : ZMod 2) :
    CommutesTwists T (Superalgebra.supercommutator k₁ k₂ δ₁ δ₂) := by
  rw [supercommutator_def, Module.End.mul_eq_comp, Module.End.mul_eq_comp]
  rcases Int.units_eq_one_or (koszulSign k₁ k₂) with hu | hu
  · rw [hu, one_smul]; exact (h₁.comp h₂).sub (h₂.comp h₁)
  · rw [hu, Units.neg_smul, one_smul, sub_neg_eq_add]; exact (h₁.comp h₂).add (h₂.comp h₁)
end CommutesTwists
end TwistPow

/-! ### Private operation-wise helpers -/

section PrivateHelpers
variable {R S : Type*} [CommRing R] [AddCommGroup S] [Module R S] {𝒮 : ZMod 2 → Submodule R S}

private lemma forall_fin_three {P : Fin 3 → Prop} : (∀ j : Fin 3, P j) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ j ↦ by fin_cases j <;> assumption⟩
private lemma units_smul_smul_comm (u : ℤˣ) (c : R) (x : S) : c • (u • x) = u • (c • x) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp
private lemma map_units_smul_apply (f : S →ₗ[R] S) (u : ℤˣ) (x : S) : f (u • x) = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp
private lemma op_units_smul_left (op : S →ₗ[R] S →ₗ[R] S) (u : ℤˣ) (x y : S) :
    op (u • x) y = u • op x y := by rcases Int.units_eq_one_or u with rfl | rfl <;> simp
private lemma piece_le_sup (P : ZMod 2 → Submodule R (S →ₗ[R] S)) (k : ZMod 2) :
    P k ≤ P 0 ⊔ P 1 := by rcases eq_zero_or_eq_one k with rfl | rfl <;> simp
private def DerRule (T : BiHomSuperTrialgebra R 𝒮) (s r : ℕ) (k : ZMod 2)
    (δ δ' δ'' : S →ₗ[R] S) : Prop :=
  ∀ ⦃i : ZMod 2⦄ ⦃d : S⦄, d ∈ 𝒮 i → ∀ v : S, ∀ j : Fin 3, δ'' (triOp T j d v) =
    triOp T j (δ d) (twistPow T s r v) + koszulSign k i • triOp T j (twistPow T s r d) (δ' v)
private lemma derRule_add {T : BiHomSuperTrialgebra R 𝒮} {s r : ℕ} {k : ZMod 2}
    {δ₁ δ₂ δ₁' δ₂' δ₁'' δ₂'' : S →ₗ[R] S}
    (h₁ : DerRule T s r k δ₁ δ₁' δ₁'') (h₂ : DerRule T s r k δ₂ δ₂' δ₂'') :
    DerRule T s r k (δ₁ + δ₂) (δ₁' + δ₂') (δ₁'' + δ₂'') := fun _ _ hd v j ↦ by
  simp only [LinearMap.add_apply, map_add, h₁ hd v j, h₂ hd v j, smul_add]
  exact add_add_add_comm _ _ _ _
private lemma derRule_neg {T : BiHomSuperTrialgebra R 𝒮} {s r : ℕ} {k : ZMod 2}
    {δ δ' δ'' : S →ₗ[R] S} (h : DerRule T s r k δ δ' δ'') :
    DerRule T s r k (-δ) (-δ') (-δ'') := fun _ _ hd v j ↦ by
  simp only [LinearMap.neg_apply, map_neg, h hd v j, neg_add, smul_neg]
private lemma derRule_smul {T : BiHomSuperTrialgebra R 𝒮} {s r : ℕ} {k : ZMod 2}
    {δ δ' δ'' : S →ₗ[R] S} (h : DerRule T s r k δ δ' δ'') (c : R) :
    DerRule T s r k (c • δ) (c • δ') (c • δ'') := fun _ _ hd v j ↦ by
  simp only [LinearMap.smul_apply, map_smul, h hd v j, smul_add, units_smul_smul_comm]
private lemma comp_triOp_expand {T : BiHomSuperTrialgebra R 𝒮} {s₁ r₁ s₂ r₂ : ℕ}
    {k₁ k₂ : ZMod 2} {δ₁ δ₂ : S →ₗ[R] S} (hl₁ : DerRule T s₁ r₁ k₁ δ₁ δ₁ δ₁)
    (hd₂ : IsHomogeneous δ₂ 𝒮 𝒮 k₂) (hl₂ : DerRule T s₂ r₂ k₂ δ₂ δ₂ δ₂)
    {i : ZMod 2} {d : S} (hd : d ∈ 𝒮 i) (v : S) (j : Fin 3) :
    δ₁ (δ₂ (triOp T j d v)) = triOp T j (δ₁ (δ₂ d)) (twistPow T (s₁ + s₂) (r₁ + r₂) v) +
      koszulSign k₁ (i + k₂) • triOp T j (twistPow T s₁ r₁ (δ₂ d)) (δ₁ (twistPow T s₂ r₂ v)) +
      koszulSign k₂ i • triOp T j (δ₁ (twistPow T s₂ r₂ d)) (twistPow T s₁ r₁ (δ₂ v)) +
      koszulSign (k₁ + k₂) i • triOp T j (twistPow T (s₁ + s₂) (r₁ + r₂) d) (δ₁ (δ₂ v)) := by
  have htw : ∀ x, twistPow T s₁ r₁ (twistPow T s₂ r₂ x) = twistPow T (s₁ + s₂) (r₁ + r₂) x :=
    fun x ↦ LinearMap.congr_fun (twistPow_add T s₁ r₁ s₂ r₂).symm x
  rw [hl₂ hd v j, map_add, hl₁ (hd₂.map_mem hd) _ j, map_units_smul_apply,
    hl₁ (twistPow_mem T s₂ r₂ hd) _ j, smul_add, smul_smul, mul_comm (koszulSign k₂ i),
    ← koszulSign_add_left, htw v, htw d, ← add_assoc]
private lemma derRule_supercommutator {T : BiHomSuperTrialgebra R 𝒮} {s₁ r₁ s₂ r₂ : ℕ}
    {k₁ k₂ : ZMod 2} {δ₁ δ₂ : S →ₗ[R] S} (hd₁ : IsHomogeneous δ₁ 𝒮 𝒮 k₁)
    (hc₁ : CommutesTwists T δ₁) (hl₁ : DerRule T s₁ r₁ k₁ δ₁ δ₁ δ₁)
    (hd₂ : IsHomogeneous δ₂ 𝒮 𝒮 k₂) (hc₂ : CommutesTwists T δ₂)
    (hl₂ : DerRule T s₂ r₂ k₂ δ₂ δ₂ δ₂) :
    DerRule T (s₁ + s₂) (r₁ + r₂) (k₁ + k₂) (supercommutator k₁ k₂ δ₁ δ₂)
      (supercommutator k₁ k₂ δ₁ δ₂) (supercommutator k₁ k₂ δ₁ δ₂) := fun i _ hd v j ↦ by
  have h12 := comp_triOp_expand hl₁ hd₂ hl₂ hd v j
  have h21 := comp_triOp_expand hl₂ hd₁ hl₁ hd v j
  rw [add_comm s₂ s₁, add_comm r₂ r₁, add_comm k₂ k₁] at h21
  have hsA : koszulSign k₁ k₂ * koszulSign k₁ i = koszulSign k₁ (i + k₂) := by
    rw [koszulSign_add_right, mul_comm]
  have hsB : koszulSign k₁ k₂ * koszulSign k₂ (i + k₁) = koszulSign k₂ i := by
    rw [koszulSign_add_right, koszulSign_comm k₂ k₁, mul_left_comm, koszulSign_mul_self, mul_one]
  rw [supercommutator_linearMap_apply, h12, h21, smul_add, smul_add, smul_add, smul_smul,
    smul_smul, smul_smul, hsA, hsB, hc₂.twistPow_apply, hc₁.twistPow_apply, hc₁.twistPow_apply,
    hc₂.twistPow_apply, show ∀ a b c d' e f : S, (a + b + c + d') - (e + c + b + f) =
      (a - e) + (d' - f) from fun _ _ _ _ _ _ ↦ by abel]
  simp only [supercommutator_linearMap_apply, map_sub, LinearMap.sub_apply, op_units_smul_left,
    map_units_smul_apply, smul_sub, smul_smul, mul_comm (koszulSign k₁ k₂)]
end PrivateHelpers

/-! ### Homogeneous `(γ^s ξ^r)`-derivations, generalized derivations, and centroids -/

section Predicates
variable {R S : Type*} [CommRing R] [AddCommGroup S] [Module R S] {𝒮 : ZMod 2 → Submodule R S}
variable (T : BiHomSuperTrialgebra R 𝒮)

/-- Untwisted homogeneous superderivation predicate on `T` of parity `k` across all three
supertrialgebra operations `dashv`, `vdash`, and `botOp`. -/
def IsSuperTrialgebraDer (k : ZMod 2) (δ : S →ₗ[R] S) : Prop :=
  IsHomogeneous δ 𝒮 𝒮 k ∧
    ∀ ⦃i : ZMod 2⦄ ⦃d : S⦄, d ∈ 𝒮 i → ∀ v : S, ∀ j : Fin 3,
      δ (triOp T j d v) = triOp T j (δ d) v + koszulSign k i • triOp T j d (δ v)
theorem isSuperTrialgebraDer_def (k : ZMod 2) (δ : S →ₗ[R] S) :
    IsSuperTrialgebraDer T k δ = (IsHomogeneous δ 𝒮 𝒮 k ∧
      ∀ ⦃i : ZMod 2⦄ ⦃d : S⦄, d ∈ 𝒮 i → ∀ v : S, ∀ j : Fin 3,
        δ (triOp T j d v) = triOp T j (δ d) v + koszulSign k i • triOp T j d (δ v)) := by rfl
@[simp, grind =] theorem isSuperTrialgebraDer_iff {T : BiHomSuperTrialgebra R 𝒮} {k δ} :
    IsSuperTrialgebraDer T k δ ↔ IsHomogeneous δ 𝒮 𝒮 k ∧
      ∀ (i : ZMod 2) (d : S), d ∈ 𝒮 i → ∀ v : S,
        (δ (T.dashv d v) = T.dashv (δ d) v + koszulSign k i • T.dashv d (δ v)) ∧
        (δ (T.vdash d v) = T.vdash (δ d) v + koszulSign k i • T.vdash d (δ v)) ∧
        (δ (T.botOp d v) = T.botOp (δ d) v + koszulSign k i • T.botOp d (δ v)) := by
  simp only [isSuperTrialgebraDer_def, forall_fin_three, triOp_zero, triOp_one, triOp_two]

/-- Homogeneous `(γ^s ξ^r)`-derivation predicate on `T` of parity `k`. -/
def IsBiHomDer (s r : ℕ) (k : ZMod 2) (δ : S →ₗ[R] S) : Prop :=
  IsHomogeneous δ 𝒮 𝒮 k ∧ CommutesTwists T δ ∧
    ∀ ⦃i : ZMod 2⦄ ⦃d : S⦄, d ∈ 𝒮 i → ∀ v : S, ∀ j : Fin 3, δ (triOp T j d v) =
      triOp T j (δ d) (twistPow T s r v) + koszulSign k i • triOp T j (twistPow T s r d) (δ v)
theorem isBiHomDer_def (s r : ℕ) (k : ZMod 2) (δ : S →ₗ[R] S) :
    IsBiHomDer T s r k δ = (IsHomogeneous δ 𝒮 𝒮 k ∧ CommutesTwists T δ ∧
      ∀ ⦃i : ZMod 2⦄ ⦃d : S⦄, d ∈ 𝒮 i → ∀ v : S, ∀ j : Fin 3, δ (triOp T j d v) =
        triOp T j (δ d) (twistPow T s r v) +
          koszulSign k i • triOp T j (twistPow T s r d) (δ v)) := by rfl
/-- At weight `(0, 0)`, a `(γ^0 ξ^0)`-derivation is an untwisted superderivation commuting with
`gamma` and `xi`. -/
theorem isBiHomDer_zero_zero_iff {T : BiHomSuperTrialgebra R 𝒮} {k δ} :
    IsBiHomDer T 0 0 k δ ↔ CommutesTwists T δ ∧ IsSuperTrialgebraDer T k δ := by
  simp only [isBiHomDer_def, isSuperTrialgebraDer_def, twistPow_zero_zero, LinearMap.id_apply]
  tauto
@[simp, grind =] theorem isBiHomDer_iff {T : BiHomSuperTrialgebra R 𝒮} {s r k δ} :
    IsBiHomDer T s r k δ ↔ IsHomogeneous δ 𝒮 𝒮 k ∧
      T.gamma.comp δ = δ.comp T.gamma ∧ T.xi.comp δ = δ.comp T.xi ∧
      ∀ (i : ZMod 2) (d : S), d ∈ 𝒮 i → ∀ v : S,
        (δ (T.dashv d v) = T.dashv (δ d) (twistPow T s r v) +
          koszulSign k i • T.dashv (twistPow T s r d) (δ v)) ∧
        (δ (T.vdash d v) = T.vdash (δ d) (twistPow T s r v) +
          koszulSign k i • T.vdash (twistPow T s r d) (δ v)) ∧
        (δ (T.botOp d v) = T.botOp (δ d) (twistPow T s r v) +
          koszulSign k i • T.botOp (twistPow T s r d) (δ v)) := by
  simp only [isBiHomDer_def, commutesTwists_iff, forall_fin_three,
    triOp_zero, triOp_one, triOp_two, and_assoc]
theorem isBiHomDer_zero (s r : ℕ) (k : ZMod 2) : IsBiHomDer T s r k (0 : S →ₗ[R] S) :=
  ⟨isHomogeneous_zero 𝒮 𝒮 k, commutesTwists_zero T, fun _ _ _ _ _ ↦ by simp⟩
namespace IsBiHomDer
variable {T : BiHomSuperTrialgebra R 𝒮} {s r : ℕ} {k : ZMod 2} {δ δ₁ δ₂ : S →ₗ[R] S}
theorem isHomogeneous (h : IsBiHomDer T s r k δ) : IsHomogeneous δ 𝒮 𝒮 k := h.1
theorem commutesTwists (h : IsBiHomDer T s r k δ) : CommutesTwists T δ := h.2.1
theorem leibniz_triOp (h : IsBiHomDer T s r k δ) {i : ZMod 2} {d : S} (hd : d ∈ 𝒮 i) (v : S)
    (j : Fin 3) : δ (triOp T j d v) = triOp T j (δ d) (twistPow T s r v) +
      koszulSign k i • triOp T j (twistPow T s r d) (δ v) := h.2.2 hd v j
theorem leibniz_dashv (h : IsBiHomDer T s r k δ) {i : ZMod 2} {d : S} (hd : d ∈ 𝒮 i) (v : S) :
    δ (T.dashv d v) = T.dashv (δ d) (twistPow T s r v) +
      koszulSign k i • T.dashv (twistPow T s r d) (δ v) := h.leibniz_triOp hd v 0
theorem leibniz_vdash (h : IsBiHomDer T s r k δ) {i : ZMod 2} {d : S} (hd : d ∈ 𝒮 i) (v : S) :
    δ (T.vdash d v) = T.vdash (δ d) (twistPow T s r v) +
      koszulSign k i • T.vdash (twistPow T s r d) (δ v) := h.leibniz_triOp hd v 1
theorem leibniz_botOp (h : IsBiHomDer T s r k δ) {i : ZMod 2} {d : S} (hd : d ∈ 𝒮 i) (v : S) :
    δ (T.botOp d v) = T.botOp (δ d) (twistPow T s r v) +
      koszulSign k i • T.botOp (twistPow T s r d) (δ v) := h.leibniz_triOp hd v 2
theorem add (h₁ : IsBiHomDer T s r k δ₁) (h₂ : IsBiHomDer T s r k δ₂) :
    IsBiHomDer T s r k (δ₁ + δ₂) := ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, derRule_add h₁.2.2 h₂.2.2⟩
theorem neg (h : IsBiHomDer T s r k δ) : IsBiHomDer T s r k (-δ) :=
  ⟨h.1.neg, h.2.1.neg, derRule_neg h.2.2⟩
theorem sub (h₁ : IsBiHomDer T s r k δ₁) (h₂ : IsBiHomDer T s r k δ₂) :
    IsBiHomDer T s r k (δ₁ - δ₂) := sub_eq_add_neg δ₁ δ₂ ▸ h₁.add h₂.neg
theorem smul (h : IsBiHomDer T s r k δ) (c : R) : IsBiHomDer T s r k (c • δ) :=
  ⟨h.1.smul c, h.2.1.smul c, derRule_smul h.2.2 c⟩
theorem supercommutator {s₁ r₁ s₂ r₂ : ℕ} {k₁ k₂ : ZMod 2}
    (h₁ : IsBiHomDer T s₁ r₁ k₁ δ₁) (h₂ : IsBiHomDer T s₂ r₂ k₂ δ₂) :
    IsBiHomDer T (s₁ + s₂) (r₁ + r₂) (k₁ + k₂) (Superalgebra.supercommutator k₁ k₂ δ₁ δ₂) :=
  ⟨isHomogeneous_supercommutator h₁.1 h₂.1, h₁.2.1.supercommutator h₂.2.1 k₁ k₂,
    derRule_supercommutator h₁.1 h₁.2.1 h₁.2.2 h₂.1 h₂.2.1 h₂.2.2⟩
end IsBiHomDer

/-- Homogeneous `(γ^s ξ^r)`-quasiderivation predicate on `T` of parity `k`. -/
def IsQuasiBiHomDer (s r : ℕ) (k : ZMod 2) (δ : S →ₗ[R] S) : Prop :=
  IsHomogeneous δ 𝒮 𝒮 k ∧ CommutesTwists T δ ∧
    ∃ δ' : S →ₗ[R] S, IsHomogeneous δ' 𝒮 𝒮 k ∧ CommutesTwists T δ' ∧
      ∀ ⦃i : ZMod 2⦄ ⦃d : S⦄, d ∈ 𝒮 i → ∀ v : S, ∀ j : Fin 3, δ' (triOp T j d v) =
        triOp T j (δ d) (twistPow T s r v) + koszulSign k i • triOp T j (twistPow T s r d) (δ v)
theorem isQuasiBiHomDer_def (s r : ℕ) (k : ZMod 2) (δ : S →ₗ[R] S) :
    IsQuasiBiHomDer T s r k δ = (IsHomogeneous δ 𝒮 𝒮 k ∧ CommutesTwists T δ ∧
      ∃ δ' : S →ₗ[R] S, IsHomogeneous δ' 𝒮 𝒮 k ∧ CommutesTwists T δ' ∧
        ∀ ⦃i : ZMod 2⦄ ⦃d : S⦄, d ∈ 𝒮 i → ∀ v : S, ∀ j : Fin 3, δ' (triOp T j d v) =
          triOp T j (δ d) (twistPow T s r v) +
            koszulSign k i • triOp T j (twistPow T s r d) (δ v)) := by rfl
@[simp, grind =] theorem isQuasiBiHomDer_iff {T : BiHomSuperTrialgebra R 𝒮} {s r k δ} :
    IsQuasiBiHomDer T s r k δ ↔ IsHomogeneous δ 𝒮 𝒮 k ∧
      T.gamma.comp δ = δ.comp T.gamma ∧ T.xi.comp δ = δ.comp T.xi ∧
      ∃ δ' : S →ₗ[R] S, IsHomogeneous δ' 𝒮 𝒮 k ∧
        T.gamma.comp δ' = δ'.comp T.gamma ∧ T.xi.comp δ' = δ'.comp T.xi ∧
        ∀ (i : ZMod 2) (d : S), d ∈ 𝒮 i → ∀ v : S,
          (δ' (T.dashv d v) = T.dashv (δ d) (twistPow T s r v) +
            koszulSign k i • T.dashv (twistPow T s r d) (δ v)) ∧
          (δ' (T.vdash d v) = T.vdash (δ d) (twistPow T s r v) +
            koszulSign k i • T.vdash (twistPow T s r d) (δ v)) ∧
          (δ' (T.botOp d v) = T.botOp (δ d) (twistPow T s r v) +
            koszulSign k i • T.botOp (twistPow T s r d) (δ v)) := by
  simp only [isQuasiBiHomDer_def, commutesTwists_iff, forall_fin_three,
    triOp_zero, triOp_one, triOp_two, and_assoc]
theorem isQuasiBiHomDer_zero (s r : ℕ) (k : ZMod 2) : IsQuasiBiHomDer T s r k (0 : S →ₗ[R] S) :=
  ⟨isHomogeneous_zero 𝒮 𝒮 k, commutesTwists_zero T, 0,
    isHomogeneous_zero 𝒮 𝒮 k, commutesTwists_zero T, fun _ _ _ _ _ ↦ by simp⟩
namespace IsQuasiBiHomDer
variable {T : BiHomSuperTrialgebra R 𝒮} {s r : ℕ} {k : ZMod 2} {δ δ₁ δ₂ : S →ₗ[R] S}
theorem isHomogeneous (h : IsQuasiBiHomDer T s r k δ) : IsHomogeneous δ 𝒮 𝒮 k := h.1
theorem commutesTwists (h : IsQuasiBiHomDer T s r k δ) : CommutesTwists T δ := h.2.1
theorem add : IsQuasiBiHomDer T s r k δ₁ → IsQuasiBiHomDer T s r k δ₂ →
    IsQuasiBiHomDer T s r k (δ₁ + δ₂)
  | ⟨hd₁, hc₁, δ₁', hd₁', hc₁', hr₁⟩, ⟨hd₂, hc₂, δ₂', hd₂', hc₂', hr₂⟩ =>
    ⟨hd₁.add hd₂, hc₁.add hc₂, δ₁' + δ₂', hd₁'.add hd₂', hc₁'.add hc₂', derRule_add hr₁ hr₂⟩
theorem neg : IsQuasiBiHomDer T s r k δ → IsQuasiBiHomDer T s r k (-δ)
  | ⟨hd, hc, δ', hd', hc', hr⟩ => ⟨hd.neg, hc.neg, -δ', hd'.neg, hc'.neg, derRule_neg hr⟩
theorem sub (h₁ : IsQuasiBiHomDer T s r k δ₁) (h₂ : IsQuasiBiHomDer T s r k δ₂) :
    IsQuasiBiHomDer T s r k (δ₁ - δ₂) := sub_eq_add_neg δ₁ δ₂ ▸ h₁.add h₂.neg
theorem smul : IsQuasiBiHomDer T s r k δ → (c : R) → IsQuasiBiHomDer T s r k (c • δ)
  | ⟨hd, hc, δ', hd', hc', hr⟩, c =>
    ⟨hd.smul c, hc.smul c, c • δ', hd'.smul c, hc'.smul c, derRule_smul hr c⟩
end IsQuasiBiHomDer
theorem IsBiHomDer.toQuasiBiHomDer {T : BiHomSuperTrialgebra R 𝒮} {s r : ℕ} {k : ZMod 2}
    {δ : S →ₗ[R] S} (h : IsBiHomDer T s r k δ) : IsQuasiBiHomDer T s r k δ :=
  ⟨h.1, h.2.1, δ, h.1, h.2.1, h.2.2⟩

/-- Homogeneous generalized `(γ^s ξ^r)`-derivation predicate on `T` of parity `k`. -/
def IsGenBiHomDer (s r : ℕ) (k : ZMod 2) (δ : S →ₗ[R] S) : Prop :=
  IsHomogeneous δ 𝒮 𝒮 k ∧ CommutesTwists T δ ∧ ∃ δ' δ'' : S →ₗ[R] S,
    IsHomogeneous δ' 𝒮 𝒮 k ∧ CommutesTwists T δ' ∧
    IsHomogeneous δ'' 𝒮 𝒮 k ∧ CommutesTwists T δ'' ∧
    ∀ ⦃i : ZMod 2⦄ ⦃d : S⦄, d ∈ 𝒮 i → ∀ v : S, ∀ j : Fin 3, δ'' (triOp T j d v) =
      triOp T j (δ d) (twistPow T s r v) + koszulSign k i • triOp T j (twistPow T s r d) (δ' v)
theorem isGenBiHomDer_def (s r : ℕ) (k : ZMod 2) (δ : S →ₗ[R] S) :
    IsGenBiHomDer T s r k δ = (IsHomogeneous δ 𝒮 𝒮 k ∧ CommutesTwists T δ ∧
      ∃ δ' δ'' : S →ₗ[R] S, IsHomogeneous δ' 𝒮 𝒮 k ∧ CommutesTwists T δ' ∧
        IsHomogeneous δ'' 𝒮 𝒮 k ∧ CommutesTwists T δ'' ∧
        ∀ ⦃i : ZMod 2⦄ ⦃d : S⦄, d ∈ 𝒮 i → ∀ v : S, ∀ j : Fin 3, δ'' (triOp T j d v) =
          triOp T j (δ d) (twistPow T s r v) +
            koszulSign k i • triOp T j (twistPow T s r d) (δ' v)) := by rfl
@[simp, grind =] theorem isGenBiHomDer_iff {T : BiHomSuperTrialgebra R 𝒮} {s r k δ} :
    IsGenBiHomDer T s r k δ ↔ IsHomogeneous δ 𝒮 𝒮 k ∧
      T.gamma.comp δ = δ.comp T.gamma ∧ T.xi.comp δ = δ.comp T.xi ∧
      ∃ δ' δ'' : S →ₗ[R] S, IsHomogeneous δ' 𝒮 𝒮 k ∧
        T.gamma.comp δ' = δ'.comp T.gamma ∧ T.xi.comp δ' = δ'.comp T.xi ∧
        IsHomogeneous δ'' 𝒮 𝒮 k ∧ T.gamma.comp δ'' = δ''.comp T.gamma ∧
        T.xi.comp δ'' = δ''.comp T.xi ∧ ∀ (i : ZMod 2) (d : S), d ∈ 𝒮 i → ∀ v : S,
          (δ'' (T.dashv d v) = T.dashv (δ d) (twistPow T s r v) +
            koszulSign k i • T.dashv (twistPow T s r d) (δ' v)) ∧
          (δ'' (T.vdash d v) = T.vdash (δ d) (twistPow T s r v) +
            koszulSign k i • T.vdash (twistPow T s r d) (δ' v)) ∧
          (δ'' (T.botOp d v) = T.botOp (δ d) (twistPow T s r v) +
            koszulSign k i • T.botOp (twistPow T s r d) (δ' v)) := by
  simp only [isGenBiHomDer_def, commutesTwists_iff, forall_fin_three,
    triOp_zero, triOp_one, triOp_two, and_assoc]
theorem isGenBiHomDer_zero (s r : ℕ) (k : ZMod 2) : IsGenBiHomDer T s r k (0 : S →ₗ[R] S) :=
  ⟨isHomogeneous_zero 𝒮 𝒮 k, commutesTwists_zero T, 0, 0, isHomogeneous_zero 𝒮 𝒮 k,
    commutesTwists_zero T, isHomogeneous_zero 𝒮 𝒮 k, commutesTwists_zero T,
    fun _ _ _ _ _ ↦ by simp⟩
namespace IsGenBiHomDer
variable {T : BiHomSuperTrialgebra R 𝒮} {s r : ℕ} {k : ZMod 2} {δ δ₁ δ₂ : S →ₗ[R] S}
theorem isHomogeneous (h : IsGenBiHomDer T s r k δ) : IsHomogeneous δ 𝒮 𝒮 k := h.1
theorem commutesTwists (h : IsGenBiHomDer T s r k δ) : CommutesTwists T δ := h.2.1
theorem add : IsGenBiHomDer T s r k δ₁ → IsGenBiHomDer T s r k δ₂ →
    IsGenBiHomDer T s r k (δ₁ + δ₂)
  | ⟨hd₁, hc₁, δ₁', δ₁'', hd₁', hc₁', hd₁'', hc₁'', hr₁⟩,
    ⟨hd₂, hc₂, δ₂', δ₂'', hd₂', hc₂', hd₂'', hc₂'', hr₂⟩ =>
    ⟨hd₁.add hd₂, hc₁.add hc₂, δ₁' + δ₂', δ₁'' + δ₂'',
      hd₁'.add hd₂', hc₁'.add hc₂', hd₁''.add hd₂'', hc₁''.add hc₂'', derRule_add hr₁ hr₂⟩
theorem neg : IsGenBiHomDer T s r k δ → IsGenBiHomDer T s r k (-δ)
  | ⟨hd, hc, δ', δ'', hd', hc', hd'', hc'', hr⟩ =>
    ⟨hd.neg, hc.neg, -δ', -δ'', hd'.neg, hc'.neg, hd''.neg, hc''.neg, derRule_neg hr⟩
theorem sub (h₁ : IsGenBiHomDer T s r k δ₁) (h₂ : IsGenBiHomDer T s r k δ₂) :
    IsGenBiHomDer T s r k (δ₁ - δ₂) := sub_eq_add_neg δ₁ δ₂ ▸ h₁.add h₂.neg
theorem smul : IsGenBiHomDer T s r k δ → (c : R) → IsGenBiHomDer T s r k (c • δ)
  | ⟨hd, hc, δ', δ'', hd', hc', hd'', hc'', hr⟩, c =>
    ⟨hd.smul c, hc.smul c, c • δ', c • δ'',
      hd'.smul c, hc'.smul c, hd''.smul c, hc''.smul c, derRule_smul hr c⟩
end IsGenBiHomDer
theorem IsQuasiBiHomDer.toGenBiHomDer {T : BiHomSuperTrialgebra R 𝒮} {s r : ℕ} {k : ZMod 2}
    {δ : S →ₗ[R] S} : IsQuasiBiHomDer T s r k δ → IsGenBiHomDer T s r k δ
  | ⟨h1, h2, δ', h3, h4, h5⟩ => ⟨h1, h2, δ, δ', h1, h2, h3, h4, h5⟩

/-- Homogeneous central `(γ^s ξ^r)`-derivation predicate on `T` of parity `k`. -/
def IsCentralBiHomDer (s r : ℕ) (k : ZMod 2) (δ : S →ₗ[R] S) : Prop :=
  IsHomogeneous δ 𝒮 𝒮 k ∧ CommutesTwists T δ ∧
    ∀ d v : S, ∀ j : Fin 3, δ (triOp T j d v) = 0 ∧
      triOp T j (δ d) (twistPow T s r v) = 0 ∧ triOp T j (twistPow T s r d) (δ v) = 0
theorem isCentralBiHomDer_def (s r : ℕ) (k : ZMod 2) (δ : S →ₗ[R] S) :
    IsCentralBiHomDer T s r k δ = (IsHomogeneous δ 𝒮 𝒮 k ∧ CommutesTwists T δ ∧
      ∀ d v : S, ∀ j : Fin 3, δ (triOp T j d v) = 0 ∧
        triOp T j (δ d) (twistPow T s r v) = 0 ∧ triOp T j (twistPow T s r d) (δ v) = 0) := by rfl
@[simp, grind =] theorem isCentralBiHomDer_iff {T : BiHomSuperTrialgebra R 𝒮} {s r k δ} :
    IsCentralBiHomDer T s r k δ ↔ IsHomogeneous δ 𝒮 𝒮 k ∧
      T.gamma.comp δ = δ.comp T.gamma ∧ T.xi.comp δ = δ.comp T.xi ∧ ∀ d v : S,
        (δ (T.dashv d v) = 0 ∧ T.dashv (δ d) (twistPow T s r v) = 0 ∧
          T.dashv (twistPow T s r d) (δ v) = 0) ∧
        (δ (T.vdash d v) = 0 ∧ T.vdash (δ d) (twistPow T s r v) = 0 ∧
          T.vdash (twistPow T s r d) (δ v) = 0) ∧
        (δ (T.botOp d v) = 0 ∧ T.botOp (δ d) (twistPow T s r v) = 0 ∧
          T.botOp (twistPow T s r d) (δ v) = 0) := by
  simp only [isCentralBiHomDer_def, commutesTwists_iff, forall_fin_three,
    triOp_zero, triOp_one, triOp_two, and_assoc]
theorem isCentralBiHomDer_zero (s r : ℕ) (k : ZMod 2) :
    IsCentralBiHomDer T s r k (0 : S →ₗ[R] S) :=
  ⟨isHomogeneous_zero 𝒮 𝒮 k, commutesTwists_zero T, fun _ _ _ ↦ by simp⟩
namespace IsCentralBiHomDer
variable {T : BiHomSuperTrialgebra R 𝒮} {s r : ℕ} {k : ZMod 2} {δ δ₁ δ₂ : S →ₗ[R] S}
theorem isHomogeneous (h : IsCentralBiHomDer T s r k δ) : IsHomogeneous δ 𝒮 𝒮 k := h.1
theorem commutesTwists (h : IsCentralBiHomDer T s r k δ) : CommutesTwists T δ := h.2.1
theorem add (h₁ : IsCentralBiHomDer T s r k δ₁) (h₂ : IsCentralBiHomDer T s r k δ₂) :
    IsCentralBiHomDer T s r k (δ₁ + δ₂) :=
  ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun d v j ↦ by
    have a1 := h₁.2.2 d v j; have a2 := h₂.2.2 d v j
    simp only [LinearMap.add_apply, map_add, a1.1, a2.1, a1.2.1, a2.2.1, a1.2.2, a2.2.2,
      add_zero, and_self]⟩
theorem neg (h : IsCentralBiHomDer T s r k δ) : IsCentralBiHomDer T s r k (-δ) :=
  ⟨h.1.neg, h.2.1.neg, fun d v j ↦ by
    simpa only [LinearMap.neg_apply, map_neg, neg_eq_zero] using h.2.2 d v j⟩
theorem sub (h₁ : IsCentralBiHomDer T s r k δ₁) (h₂ : IsCentralBiHomDer T s r k δ₂) :
    IsCentralBiHomDer T s r k (δ₁ - δ₂) := sub_eq_add_neg δ₁ δ₂ ▸ h₁.add h₂.neg
theorem smul (h : IsCentralBiHomDer T s r k δ) (c : R) : IsCentralBiHomDer T s r k (c • δ) :=
  ⟨h.1.smul c, h.2.1.smul c, fun d v j ↦ by
    have a := h.2.2 d v j
    simp only [LinearMap.smul_apply, map_smul, a.1, a.2.1, a.2.2, smul_zero, and_self]⟩
end IsCentralBiHomDer

/-- Homogeneous `(γ^s ξ^r)`-centroid predicate on `T` of parity `k`. -/
def IsBiHomCentroid (s r : ℕ) (k : ZMod 2) (δ : S →ₗ[R] S) : Prop :=
  IsHomogeneous δ 𝒮 𝒮 k ∧ CommutesTwists T δ ∧
    ∀ ⦃i : ZMod 2⦄ ⦃d : S⦄, d ∈ 𝒮 i → ∀ v : S, ∀ j : Fin 3,
      δ (triOp T j d v) = triOp T j (δ d) (twistPow T s r v) ∧
        δ (triOp T j d v) = koszulSign k i • triOp T j (twistPow T s r d) (δ v)
theorem isBiHomCentroid_def (s r : ℕ) (k : ZMod 2) (δ : S →ₗ[R] S) :
    IsBiHomCentroid T s r k δ = (IsHomogeneous δ 𝒮 𝒮 k ∧ CommutesTwists T δ ∧
      ∀ ⦃i : ZMod 2⦄ ⦃d : S⦄, d ∈ 𝒮 i → ∀ v : S, ∀ j : Fin 3,
        δ (triOp T j d v) = triOp T j (δ d) (twistPow T s r v) ∧
          δ (triOp T j d v) = koszulSign k i • triOp T j (twistPow T s r d) (δ v)) := by rfl
@[simp, grind =] theorem isBiHomCentroid_iff {T : BiHomSuperTrialgebra R 𝒮} {s r k δ} :
    IsBiHomCentroid T s r k δ ↔ IsHomogeneous δ 𝒮 𝒮 k ∧
      T.gamma.comp δ = δ.comp T.gamma ∧ T.xi.comp δ = δ.comp T.xi ∧
      ∀ (i : ZMod 2) (d : S), d ∈ 𝒮 i → ∀ v : S,
        (δ (T.dashv d v) = T.dashv (δ d) (twistPow T s r v) ∧
          δ (T.dashv d v) = koszulSign k i • T.dashv (twistPow T s r d) (δ v)) ∧
        (δ (T.vdash d v) = T.vdash (δ d) (twistPow T s r v) ∧
          δ (T.vdash d v) = koszulSign k i • T.vdash (twistPow T s r d) (δ v)) ∧
        (δ (T.botOp d v) = T.botOp (δ d) (twistPow T s r v) ∧
          δ (T.botOp d v) = koszulSign k i • T.botOp (twistPow T s r d) (δ v)) := by
  simp only [isBiHomCentroid_def, commutesTwists_iff, forall_fin_three,
    triOp_zero, triOp_one, triOp_two, and_assoc]
theorem isBiHomCentroid_zero (s r : ℕ) (k : ZMod 2) : IsBiHomCentroid T s r k (0 : S →ₗ[R] S) :=
  ⟨isHomogeneous_zero 𝒮 𝒮 k, commutesTwists_zero T, fun _ _ _ _ _ ↦ by simp⟩
namespace IsBiHomCentroid
variable {T : BiHomSuperTrialgebra R 𝒮} {s r : ℕ} {k : ZMod 2} {δ δ₁ δ₂ : S →ₗ[R] S}
theorem isHomogeneous (h : IsBiHomCentroid T s r k δ) : IsHomogeneous δ 𝒮 𝒮 k := h.1
theorem commutesTwists (h : IsBiHomCentroid T s r k δ) : CommutesTwists T δ := h.2.1
theorem add (h₁ : IsBiHomCentroid T s r k δ₁) (h₂ : IsBiHomCentroid T s r k δ₂) :
    IsBiHomCentroid T s r k (δ₁ + δ₂) :=
  ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun _ _ hd v j ↦
    ⟨by simp only [LinearMap.add_apply, map_add, (h₁.2.2 hd v j).1, (h₂.2.2 hd v j).1],
     by simp only [LinearMap.add_apply, map_add, smul_add,
       (h₁.2.2 hd v j).2, (h₂.2.2 hd v j).2]⟩⟩
theorem neg (h : IsBiHomCentroid T s r k δ) : IsBiHomCentroid T s r k (-δ) :=
  ⟨h.1.neg, h.2.1.neg, fun _ _ hd v j ↦ by
    have a := h.2.2 hd v j; simp only [LinearMap.neg_apply, map_neg, smul_neg]
    exact ⟨congrArg Neg.neg a.1, congrArg Neg.neg a.2⟩⟩
theorem sub (h₁ : IsBiHomCentroid T s r k δ₁) (h₂ : IsBiHomCentroid T s r k δ₂) :
    IsBiHomCentroid T s r k (δ₁ - δ₂) := sub_eq_add_neg δ₁ δ₂ ▸ h₁.add h₂.neg
theorem smul (h : IsBiHomCentroid T s r k δ) (c : R) : IsBiHomCentroid T s r k (c • δ) :=
  ⟨h.1.smul c, h.2.1.smul c, fun _ _ hd v j ↦ by
    have a := h.2.2 hd v j; simp only [LinearMap.smul_apply, map_smul]
    exact ⟨congrArg (c • ·) a.1, by rw [a.2, units_smul_smul_comm]⟩⟩
end IsBiHomCentroid

/-- Homogeneous `(γ^s ξ^r)`-quasicentroid predicate on `T` of parity `k`. -/
def IsBiHomQuasiCentroid (s r : ℕ) (k : ZMod 2) (δ : S →ₗ[R] S) : Prop :=
  IsHomogeneous δ 𝒮 𝒮 k ∧ CommutesTwists T δ ∧
    ∀ ⦃i : ZMod 2⦄ ⦃d : S⦄, d ∈ 𝒮 i → ∀ v : S, ∀ j : Fin 3,
      triOp T j (δ d) (twistPow T s r v) = koszulSign k i • triOp T j (twistPow T s r d) (δ v)
theorem isBiHomQuasiCentroid_def (s r : ℕ) (k : ZMod 2) (δ : S →ₗ[R] S) :
    IsBiHomQuasiCentroid T s r k δ = (IsHomogeneous δ 𝒮 𝒮 k ∧ CommutesTwists T δ ∧
      ∀ ⦃i : ZMod 2⦄ ⦃d : S⦄, d ∈ 𝒮 i → ∀ v : S, ∀ j : Fin 3,
        triOp T j (δ d) (twistPow T s r v) =
          koszulSign k i • triOp T j (twistPow T s r d) (δ v)) := by rfl
@[simp, grind =] theorem isBiHomQuasiCentroid_iff {T : BiHomSuperTrialgebra R 𝒮} {s r k δ} :
    IsBiHomQuasiCentroid T s r k δ ↔ IsHomogeneous δ 𝒮 𝒮 k ∧
      T.gamma.comp δ = δ.comp T.gamma ∧ T.xi.comp δ = δ.comp T.xi ∧
      ∀ (i : ZMod 2) (d : S), d ∈ 𝒮 i → ∀ v : S,
        T.dashv (δ d) (twistPow T s r v) = koszulSign k i • T.dashv (twistPow T s r d) (δ v) ∧
        T.vdash (δ d) (twistPow T s r v) = koszulSign k i • T.vdash (twistPow T s r d) (δ v) ∧
        T.botOp (δ d) (twistPow T s r v) = koszulSign k i • T.botOp (twistPow T s r d) (δ v) := by
  simp only [isBiHomQuasiCentroid_def, commutesTwists_iff, forall_fin_three,
    triOp_zero, triOp_one, triOp_two, and_assoc]
theorem isBiHomQuasiCentroid_zero (s r : ℕ) (k : ZMod 2) :
    IsBiHomQuasiCentroid T s r k (0 : S →ₗ[R] S) :=
  ⟨isHomogeneous_zero 𝒮 𝒮 k, commutesTwists_zero T, fun _ _ _ _ _ ↦ by simp⟩
namespace IsBiHomQuasiCentroid
variable {T : BiHomSuperTrialgebra R 𝒮} {s r : ℕ} {k : ZMod 2} {δ δ₁ δ₂ : S →ₗ[R] S}
theorem isHomogeneous (h : IsBiHomQuasiCentroid T s r k δ) : IsHomogeneous δ 𝒮 𝒮 k := h.1
theorem commutesTwists (h : IsBiHomQuasiCentroid T s r k δ) : CommutesTwists T δ := h.2.1
theorem add (h₁ : IsBiHomQuasiCentroid T s r k δ₁) (h₂ : IsBiHomQuasiCentroid T s r k δ₂) :
    IsBiHomQuasiCentroid T s r k (δ₁ + δ₂) :=
  ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun _ _ hd v j ↦ by
    simp only [LinearMap.add_apply, map_add, smul_add, h₁.2.2 hd v j, h₂.2.2 hd v j]⟩
theorem neg (h : IsBiHomQuasiCentroid T s r k δ) : IsBiHomQuasiCentroid T s r k (-δ) :=
  ⟨h.1.neg, h.2.1.neg, fun _ _ hd v j ↦ by
    simpa only [LinearMap.neg_apply, map_neg, smul_neg] using congrArg Neg.neg (h.2.2 hd v j)⟩
theorem sub (h₁ : IsBiHomQuasiCentroid T s r k δ₁) (h₂ : IsBiHomQuasiCentroid T s r k δ₂) :
    IsBiHomQuasiCentroid T s r k (δ₁ - δ₂) := sub_eq_add_neg δ₁ δ₂ ▸ h₁.add h₂.neg
theorem smul (h : IsBiHomQuasiCentroid T s r k δ) (c : R) :
    IsBiHomQuasiCentroid T s r k (c • δ) :=
  ⟨h.1.smul c, h.2.1.smul c, fun _ _ hd v j ↦ by
    simp only [LinearMap.smul_apply, map_smul]; rw [h.2.2 hd v j, units_smul_smul_comm]⟩
end IsBiHomQuasiCentroid
end Predicates

/-! ### Submodules of derivations, generalized derivations, and centroids -/

section Submodules
variable {R S : Type*} [CommRing R] [AddCommGroup S] [Module R S] {𝒮 : ZMod 2 → Submodule R S}
variable (T : BiHomSuperTrialgebra R 𝒮)

/-- Parity-`k` `(γ^s ξ^r)`-derivations of `T`. -/
def derPiece (s r : ℕ) (k : ZMod 2) : Submodule R (S →ₗ[R] S) :=
  mkSubmoduleOfPred (isBiHomDer_zero T s r k) (fun _ _ h₁ h₂ ↦ h₁.add h₂) (fun c _ h ↦ h.smul c)
@[simp, grind =] theorem mem_derPiece_iff {T : BiHomSuperTrialgebra R 𝒮} {s r k δ} :
    δ ∈ derPiece T s r k ↔ IsBiHomDer T s r k δ := by rfl
theorem derPiece_le_homogeneousSubmodule (s r : ℕ) (k : ZMod 2) :
    derPiece T s r k ≤ homogeneousSubmodule (R := R) (S := R) 𝒮 𝒮 k :=
  fun _ h ↦ mem_homogeneousSubmodule.mpr (mem_derPiece_iff.mp h).isHomogeneous
/-- `(γ^s ξ^r)`-derivations `D_{(γ^s ξ^r)}(S)`. -/
def derFixed (s r : ℕ) : Submodule R (S →ₗ[R] S) := derPiece T s r 0 ⊔ derPiece T s r 1
theorem derFixed_def (s r : ℕ) : derFixed T s r = derPiece T s r 0 ⊔ derPiece T s r 1 := by rfl
theorem mem_derFixed_iff {T : BiHomSuperTrialgebra R 𝒮} {s r δ} :
    δ ∈ derFixed T s r ↔ ∃ δ₀ ∈ derPiece T s r 0, ∃ δ₁ ∈ derPiece T s r 1, δ₀ + δ₁ = δ :=
  Submodule.mem_sup
theorem derPiece_le_derFixed (s r : ℕ) (k : ZMod 2) : derPiece T s r k ≤ derFixed T s r :=
  piece_le_sup (derPiece T s r) k
/-- Total `(γ^s ξ^r)`-derivations `D(S)`. -/
def derSubmodule : Submodule R (S →ₗ[R] S) := sup_biSup (derPiece T)
theorem derSubmodule_def : derSubmodule T =
    (⨆ s, ⨆ r, derPiece T s r 0) ⊔ (⨆ s, ⨆ r, derPiece T s r 1) := sup_biSup_def _
theorem derSubmodule_eq_sup_biSup : derSubmodule T = sup_biSup (derPiece T) := by rfl
theorem derPiece_le_derSubmodule (s r : ℕ) (k : ZMod 2) :
    derPiece T s r k ≤ derSubmodule T := piece_le_sup_biSup _ s r k
theorem derFixed_le_derSubmodule (s r : ℕ) : derFixed T s r ≤ derSubmodule T :=
  sup_le (piece_le_sup_biSup _ s r 0) (piece_le_sup_biSup _ s r 1)
@[simp, grind =] theorem derSubmodule_le_iff {T : BiHomSuperTrialgebra R 𝒮} {N} :
    derSubmodule T ≤ N ↔ ∀ s r k, derPiece T s r k ≤ N := sup_biSup_le_iff

/-- Parity-`k` `(γ^s ξ^r)`-quasiderivations of `T`. -/
def qderPiece (s r : ℕ) (k : ZMod 2) : Submodule R (S →ₗ[R] S) :=
  mkSubmoduleOfPred (isQuasiBiHomDer_zero T s r k)
    (fun _ _ h₁ h₂ ↦ h₁.add h₂) (fun c _ h ↦ h.smul c)
@[simp, grind =] theorem mem_qderPiece_iff {T : BiHomSuperTrialgebra R 𝒮} {s r k δ} :
    δ ∈ qderPiece T s r k ↔ IsQuasiBiHomDer T s r k δ := by rfl
theorem qderPiece_le_homogeneousSubmodule (s r : ℕ) (k : ZMod 2) :
    qderPiece T s r k ≤ homogeneousSubmodule (R := R) (S := R) 𝒮 𝒮 k :=
  fun _ h ↦ mem_homogeneousSubmodule.mpr (mem_qderPiece_iff.mp h).isHomogeneous
/-- Graded `(γ^s ξ^r)`-quasiderivation submodule `qderPiece T s r 0 ⊔ qderPiece T s r 1`. -/
def qderFixed (s r : ℕ) : Submodule R (S →ₗ[R] S) := qderPiece T s r 0 ⊔ qderPiece T s r 1
theorem qderFixed_def (s r : ℕ) :
    qderFixed T s r = qderPiece T s r 0 ⊔ qderPiece T s r 1 := by rfl
theorem mem_qderFixed_iff {T : BiHomSuperTrialgebra R 𝒮} {s r δ} :
    δ ∈ qderFixed T s r ↔ ∃ δ₀ ∈ qderPiece T s r 0, ∃ δ₁ ∈ qderPiece T s r 1, δ₀ + δ₁ = δ :=
  Submodule.mem_sup
theorem qderPiece_le_qderFixed (s r : ℕ) (k : ZMod 2) : qderPiece T s r k ≤ qderFixed T s r :=
  piece_le_sup (qderPiece T s r) k
/-- Total quasiderivation submodule `QD(S)` summed over all `(s, r)` and parities. -/
def qderSubmodule : Submodule R (S →ₗ[R] S) := sup_biSup (qderPiece T)
theorem qderSubmodule_def : qderSubmodule T =
    (⨆ s, ⨆ r, qderPiece T s r 0) ⊔ (⨆ s, ⨆ r, qderPiece T s r 1) := sup_biSup_def _
theorem qderSubmodule_eq_sup_biSup : qderSubmodule T = sup_biSup (qderPiece T) := by rfl
theorem qderPiece_le_qderSubmodule (s r : ℕ) (k : ZMod 2) :
    qderPiece T s r k ≤ qderSubmodule T := piece_le_sup_biSup _ s r k
theorem qderFixed_le_qderSubmodule (s r : ℕ) : qderFixed T s r ≤ qderSubmodule T :=
  sup_le (piece_le_sup_biSup _ s r 0) (piece_le_sup_biSup _ s r 1)
@[simp, grind =] theorem qderSubmodule_le_iff {T : BiHomSuperTrialgebra R 𝒮} {N} :
    qderSubmodule T ≤ N ↔ ∀ s r k, qderPiece T s r k ≤ N := sup_biSup_le_iff

/-- Parity-`k` generalized `(γ^s ξ^r)`-derivations of `T`. -/
def gderPiece (s r : ℕ) (k : ZMod 2) : Submodule R (S →ₗ[R] S) :=
  mkSubmoduleOfPred (isGenBiHomDer_zero T s r k)
    (fun _ _ h₁ h₂ ↦ h₁.add h₂) (fun c _ h ↦ h.smul c)
@[simp, grind =] theorem mem_gderPiece_iff {T : BiHomSuperTrialgebra R 𝒮} {s r k δ} :
    δ ∈ gderPiece T s r k ↔ IsGenBiHomDer T s r k δ := by rfl
theorem gderPiece_le_homogeneousSubmodule (s r : ℕ) (k : ZMod 2) :
    gderPiece T s r k ≤ homogeneousSubmodule (R := R) (S := R) 𝒮 𝒮 k :=
  fun _ h ↦ mem_homogeneousSubmodule.mpr (mem_gderPiece_iff.mp h).isHomogeneous
/-- Graded generalized `(γ^s ξ^r)`-derivation submodule `gderPiece T s r 0 ⊔ gderPiece T s r 1`. -/
def gderFixed (s r : ℕ) : Submodule R (S →ₗ[R] S) := gderPiece T s r 0 ⊔ gderPiece T s r 1
theorem gderFixed_def (s r : ℕ) :
    gderFixed T s r = gderPiece T s r 0 ⊔ gderPiece T s r 1 := by rfl
theorem mem_gderFixed_iff {T : BiHomSuperTrialgebra R 𝒮} {s r δ} :
    δ ∈ gderFixed T s r ↔ ∃ δ₀ ∈ gderPiece T s r 0, ∃ δ₁ ∈ gderPiece T s r 1, δ₀ + δ₁ = δ :=
  Submodule.mem_sup
theorem gderPiece_le_gderFixed (s r : ℕ) (k : ZMod 2) : gderPiece T s r k ≤ gderFixed T s r :=
  piece_le_sup (gderPiece T s r) k
/-- Total generalized derivation submodule `GD(S)` summed over all `(s, r)` and parities. -/
def gderSubmodule : Submodule R (S →ₗ[R] S) := sup_biSup (gderPiece T)
theorem gderSubmodule_def : gderSubmodule T =
    (⨆ s, ⨆ r, gderPiece T s r 0) ⊔ (⨆ s, ⨆ r, gderPiece T s r 1) := sup_biSup_def _
theorem gderSubmodule_eq_sup_biSup : gderSubmodule T = sup_biSup (gderPiece T) := by rfl
theorem gderPiece_le_gderSubmodule (s r : ℕ) (k : ZMod 2) :
    gderPiece T s r k ≤ gderSubmodule T := piece_le_sup_biSup _ s r k
theorem gderFixed_le_gderSubmodule (s r : ℕ) : gderFixed T s r ≤ gderSubmodule T :=
  sup_le (piece_le_sup_biSup _ s r 0) (piece_le_sup_biSup _ s r 1)
@[simp, grind =] theorem gderSubmodule_le_iff {T : BiHomSuperTrialgebra R 𝒮} {N} :
    gderSubmodule T ≤ N ↔ ∀ s r k, gderPiece T s r k ≤ N := sup_biSup_le_iff

/-- Parity-`k` central `(γ^s ξ^r)`-derivations of `T`. -/
def zderPiece (s r : ℕ) (k : ZMod 2) : Submodule R (S →ₗ[R] S) :=
  mkSubmoduleOfPred (isCentralBiHomDer_zero T s r k)
    (fun _ _ h₁ h₂ ↦ h₁.add h₂) (fun c _ h ↦ h.smul c)
@[simp, grind =] theorem mem_zderPiece_iff {T : BiHomSuperTrialgebra R 𝒮} {s r k δ} :
    δ ∈ zderPiece T s r k ↔ IsCentralBiHomDer T s r k δ := by rfl
theorem zderPiece_le_homogeneousSubmodule (s r : ℕ) (k : ZMod 2) :
    zderPiece T s r k ≤ homogeneousSubmodule (R := R) (S := R) 𝒮 𝒮 k :=
  fun _ h ↦ mem_homogeneousSubmodule.mpr (mem_zderPiece_iff.mp h).isHomogeneous
/-- Graded central `(γ^s ξ^r)`-derivation submodule `zderPiece T s r 0 ⊔ zderPiece T s r 1`. -/
def zderFixed (s r : ℕ) : Submodule R (S →ₗ[R] S) := zderPiece T s r 0 ⊔ zderPiece T s r 1
theorem zderFixed_def (s r : ℕ) :
    zderFixed T s r = zderPiece T s r 0 ⊔ zderPiece T s r 1 := by rfl
theorem mem_zderFixed_iff {T : BiHomSuperTrialgebra R 𝒮} {s r δ} :
    δ ∈ zderFixed T s r ↔ ∃ δ₀ ∈ zderPiece T s r 0, ∃ δ₁ ∈ zderPiece T s r 1, δ₀ + δ₁ = δ :=
  Submodule.mem_sup
theorem zderPiece_le_zderFixed (s r : ℕ) (k : ZMod 2) : zderPiece T s r k ≤ zderFixed T s r :=
  piece_le_sup (zderPiece T s r) k
/-- Total central derivation submodule `ZD(S)` summed over all `(s, r)` and parities. -/
def zderSubmodule : Submodule R (S →ₗ[R] S) := sup_biSup (zderPiece T)
theorem zderSubmodule_def : zderSubmodule T =
    (⨆ s, ⨆ r, zderPiece T s r 0) ⊔ (⨆ s, ⨆ r, zderPiece T s r 1) := sup_biSup_def _
theorem zderSubmodule_eq_sup_biSup : zderSubmodule T = sup_biSup (zderPiece T) := by rfl
theorem zderPiece_le_zderSubmodule (s r : ℕ) (k : ZMod 2) :
    zderPiece T s r k ≤ zderSubmodule T := piece_le_sup_biSup _ s r k
theorem zderFixed_le_zderSubmodule (s r : ℕ) : zderFixed T s r ≤ zderSubmodule T :=
  sup_le (piece_le_sup_biSup _ s r 0) (piece_le_sup_biSup _ s r 1)
@[simp, grind =] theorem zderSubmodule_le_iff {T : BiHomSuperTrialgebra R 𝒮} {N} :
    zderSubmodule T ≤ N ↔ ∀ s r k, zderPiece T s r k ≤ N := sup_biSup_le_iff

/-- Parity-`k` `(γ^s ξ^r)`-centroid elements of `T`. -/
def centroidPiece (s r : ℕ) (k : ZMod 2) : Submodule R (S →ₗ[R] S) :=
  mkSubmoduleOfPred (isBiHomCentroid_zero T s r k)
    (fun _ _ h₁ h₂ ↦ h₁.add h₂) (fun c _ h ↦ h.smul c)
@[simp, grind =] theorem mem_centroidPiece_iff {T : BiHomSuperTrialgebra R 𝒮} {s r k δ} :
    δ ∈ centroidPiece T s r k ↔ IsBiHomCentroid T s r k δ := by rfl
theorem centroidPiece_le_homogeneousSubmodule (s r : ℕ) (k : ZMod 2) :
    centroidPiece T s r k ≤ homogeneousSubmodule (R := R) (S := R) 𝒮 𝒮 k :=
  fun _ h ↦ mem_homogeneousSubmodule.mpr (mem_centroidPiece_iff.mp h).isHomogeneous
/-- Graded `(γ^s ξ^r)`-centroid submodule `centroidPiece T s r 0 ⊔ centroidPiece T s r 1`. -/
def centroidFixed (s r : ℕ) : Submodule R (S →ₗ[R] S) :=
  centroidPiece T s r 0 ⊔ centroidPiece T s r 1
theorem centroidFixed_def (s r : ℕ) :
    centroidFixed T s r = centroidPiece T s r 0 ⊔ centroidPiece T s r 1 := by rfl
theorem mem_centroidFixed_iff {T : BiHomSuperTrialgebra R 𝒮} {s r δ} :
    δ ∈ centroidFixed T s r ↔ ∃ δ₀ ∈ centroidPiece T s r 0,
      ∃ δ₁ ∈ centroidPiece T s r 1, δ₀ + δ₁ = δ := Submodule.mem_sup
theorem centroidPiece_le_centroidFixed (s r : ℕ) (k : ZMod 2) :
    centroidPiece T s r k ≤ centroidFixed T s r := piece_le_sup (centroidPiece T s r) k
/-- Total centroid submodule `C(S)` summed over all `(s, r)` and parities. -/
def centroidSubmodule : Submodule R (S →ₗ[R] S) := sup_biSup (centroidPiece T)
theorem centroidSubmodule_def : centroidSubmodule T =
    (⨆ s, ⨆ r, centroidPiece T s r 0) ⊔ (⨆ s, ⨆ r, centroidPiece T s r 1) := sup_biSup_def _
theorem centroidSubmodule_eq_sup_biSup :
    centroidSubmodule T = sup_biSup (centroidPiece T) := by rfl
theorem centroidPiece_le_centroidSubmodule (s r : ℕ) (k : ZMod 2) :
    centroidPiece T s r k ≤ centroidSubmodule T := piece_le_sup_biSup _ s r k
theorem centroidFixed_le_centroidSubmodule (s r : ℕ) :
    centroidFixed T s r ≤ centroidSubmodule T :=
  sup_le (piece_le_sup_biSup _ s r 0) (piece_le_sup_biSup _ s r 1)
@[simp, grind =] theorem centroidSubmodule_le_iff {T : BiHomSuperTrialgebra R 𝒮} {N} :
    centroidSubmodule T ≤ N ↔ ∀ s r k, centroidPiece T s r k ≤ N := sup_biSup_le_iff

/-- Parity-`k` `(γ^s ξ^r)`-quasicentroid elements of `T`. -/
def qcentroidPiece (s r : ℕ) (k : ZMod 2) : Submodule R (S →ₗ[R] S) :=
  mkSubmoduleOfPred (isBiHomQuasiCentroid_zero T s r k)
    (fun _ _ h₁ h₂ ↦ h₁.add h₂) (fun c _ h ↦ h.smul c)
@[simp, grind =] theorem mem_qcentroidPiece_iff {T : BiHomSuperTrialgebra R 𝒮} {s r k δ} :
    δ ∈ qcentroidPiece T s r k ↔ IsBiHomQuasiCentroid T s r k δ := by rfl
theorem qcentroidPiece_le_homogeneousSubmodule (s r : ℕ) (k : ZMod 2) :
    qcentroidPiece T s r k ≤ homogeneousSubmodule (R := R) (S := R) 𝒮 𝒮 k :=
  fun _ h ↦ mem_homogeneousSubmodule.mpr (mem_qcentroidPiece_iff.mp h).isHomogeneous
/-- Graded `(γ^s ξ^r)`-quasicentroid submodule `qcentroidPiece T s r 0 ⊔ qcentroidPiece T s r 1`. -/
def qcentroidFixed (s r : ℕ) : Submodule R (S →ₗ[R] S) :=
  qcentroidPiece T s r 0 ⊔ qcentroidPiece T s r 1
theorem qcentroidFixed_def (s r : ℕ) :
    qcentroidFixed T s r = qcentroidPiece T s r 0 ⊔ qcentroidPiece T s r 1 := by rfl
theorem mem_qcentroidFixed_iff {T : BiHomSuperTrialgebra R 𝒮} {s r δ} :
    δ ∈ qcentroidFixed T s r ↔ ∃ δ₀ ∈ qcentroidPiece T s r 0,
      ∃ δ₁ ∈ qcentroidPiece T s r 1, δ₀ + δ₁ = δ := Submodule.mem_sup
theorem qcentroidPiece_le_qcentroidFixed (s r : ℕ) (k : ZMod 2) :
    qcentroidPiece T s r k ≤ qcentroidFixed T s r := piece_le_sup (qcentroidPiece T s r) k
/-- Total quasicentroid submodule `QC(S)` summed over all `(s, r)` and parities. -/
def qcentroidSubmodule : Submodule R (S →ₗ[R] S) := sup_biSup (qcentroidPiece T)
theorem qcentroidSubmodule_def : qcentroidSubmodule T =
    (⨆ s, ⨆ r, qcentroidPiece T s r 0) ⊔ (⨆ s, ⨆ r, qcentroidPiece T s r 1) := sup_biSup_def _
theorem qcentroidSubmodule_eq_sup_biSup :
    qcentroidSubmodule T = sup_biSup (qcentroidPiece T) := by rfl
theorem qcentroidPiece_le_qcentroidSubmodule (s r : ℕ) (k : ZMod 2) :
    qcentroidPiece T s r k ≤ qcentroidSubmodule T := piece_le_sup_biSup _ s r k
theorem qcentroidFixed_le_qcentroidSubmodule (s r : ℕ) :
    qcentroidFixed T s r ≤ qcentroidSubmodule T :=
  sup_le (piece_le_sup_biSup _ s r 0) (piece_le_sup_biSup _ s r 1)
@[simp, grind =] theorem qcentroidSubmodule_le_iff {T : BiHomSuperTrialgebra R 𝒮} {N} :
    qcentroidSubmodule T ≤ N ↔ ∀ s r k, qcentroidPiece T s r k ≤ N := sup_biSup_le_iff

section Gradedness
variable [DirectSum.Decomposition 𝒮]
local notation "ℰ" => homogeneousSubmodule (R := R) (S := R) 𝒮 𝒮
theorem isGradedSubmodule_derFixed (s r : ℕ) : IsGradedSubmodule ℰ (derFixed T s r) :=
  isGradedSubmodule_piece_sup _ (derPiece_le_homogeneousSubmodule T s r)
theorem isGradedSubmodule_derSubmodule : IsGradedSubmodule ℰ (derSubmodule T) :=
  isGradedSubmodule_sup_biSup _ (derPiece_le_homogeneousSubmodule T)
theorem isGradedSubmodule_qderFixed (s r : ℕ) : IsGradedSubmodule ℰ (qderFixed T s r) :=
  isGradedSubmodule_piece_sup _ (qderPiece_le_homogeneousSubmodule T s r)
theorem isGradedSubmodule_qderSubmodule : IsGradedSubmodule ℰ (qderSubmodule T) :=
  isGradedSubmodule_sup_biSup _ (qderPiece_le_homogeneousSubmodule T)
theorem isGradedSubmodule_gderFixed (s r : ℕ) : IsGradedSubmodule ℰ (gderFixed T s r) :=
  isGradedSubmodule_piece_sup _ (gderPiece_le_homogeneousSubmodule T s r)
theorem isGradedSubmodule_gderSubmodule : IsGradedSubmodule ℰ (gderSubmodule T) :=
  isGradedSubmodule_sup_biSup _ (gderPiece_le_homogeneousSubmodule T)
theorem isGradedSubmodule_zderFixed (s r : ℕ) : IsGradedSubmodule ℰ (zderFixed T s r) :=
  isGradedSubmodule_piece_sup _ (zderPiece_le_homogeneousSubmodule T s r)
theorem isGradedSubmodule_zderSubmodule : IsGradedSubmodule ℰ (zderSubmodule T) :=
  isGradedSubmodule_sup_biSup _ (zderPiece_le_homogeneousSubmodule T)
theorem isGradedSubmodule_centroidFixed (s r : ℕ) : IsGradedSubmodule ℰ (centroidFixed T s r) :=
  isGradedSubmodule_piece_sup _ (centroidPiece_le_homogeneousSubmodule T s r)
theorem isGradedSubmodule_centroidSubmodule : IsGradedSubmodule ℰ (centroidSubmodule T) :=
  isGradedSubmodule_sup_biSup _ (centroidPiece_le_homogeneousSubmodule T)
theorem isGradedSubmodule_qcentroidFixed (s r : ℕ) : IsGradedSubmodule ℰ (qcentroidFixed T s r) :=
  isGradedSubmodule_piece_sup _ (qcentroidPiece_le_homogeneousSubmodule T s r)
theorem isGradedSubmodule_qcentroidSubmodule : IsGradedSubmodule ℰ (qcentroidSubmodule T) :=
  isGradedSubmodule_sup_biSup _ (qcentroidPiece_le_homogeneousSubmodule T)
end Gradedness
end Submodules

/-! ### Centralizers and centers -/

section CentralizerAndCenter
variable {R S : Type*} [CommRing R] [AddCommGroup S] [Module R S] {𝒮 : ZMod 2 → Submodule R S}
variable (T : BiHomSuperTrialgebra R 𝒮)

/-- The untwisted centralizer of a subset `A ⊆ S` in `T`. -/
def centralizerSet (A : Set S) : Set S := {u ∈ A | ∀ a ∈ A, T.dashv u a = 0 ∧ T.dashv a u = 0 ∧
  T.vdash u a = 0 ∧ T.vdash a u = 0 ∧ T.botOp u a = 0 ∧ T.botOp a u = 0}
theorem centralizerSet_def (A : Set S) : centralizerSet T A = {u ∈ A | ∀ a ∈ A,
    T.dashv u a = 0 ∧ T.dashv a u = 0 ∧ T.vdash u a = 0 ∧ T.vdash a u = 0 ∧
    T.botOp u a = 0 ∧ T.botOp a u = 0} := by rfl
@[simp, grind =] theorem mem_centralizerSet_iff {T : BiHomSuperTrialgebra R 𝒮} {A : Set S}
    {u} : u ∈ centralizerSet T A ↔ u ∈ A ∧ ∀ a ∈ A, T.dashv u a = 0 ∧ T.dashv a u = 0 ∧
      T.vdash u a = 0 ∧ T.vdash a u = 0 ∧ T.botOp u a = 0 ∧ T.botOp a u = 0 := by
  rw [centralizerSet_def]; exact Iff.rfl

/-- The BiHom-twisted centralizer `Z_S(A)` of a subset `A ⊆ S` in `T`. -/
def bihomCentralizerSet (A : Set S) : Set S := {u ∈ A | ∀ a ∈ A,
  T.dashv (T.gamma (T.xi u)) a = 0 ∧ T.dashv a (T.gamma (T.xi u)) = 0 ∧
  T.vdash (T.gamma (T.xi u)) a = 0 ∧ T.vdash a (T.gamma (T.xi u)) = 0 ∧
  T.botOp (T.gamma (T.xi u)) a = 0 ∧ T.botOp a (T.gamma (T.xi u)) = 0}
theorem bihomCentralizerSet_def (A : Set S) : bihomCentralizerSet T A = {u ∈ A | ∀ a ∈ A,
    T.dashv (T.gamma (T.xi u)) a = 0 ∧ T.dashv a (T.gamma (T.xi u)) = 0 ∧
    T.vdash (T.gamma (T.xi u)) a = 0 ∧ T.vdash a (T.gamma (T.xi u)) = 0 ∧
    T.botOp (T.gamma (T.xi u)) a = 0 ∧ T.botOp a (T.gamma (T.xi u)) = 0} := by rfl
@[simp, grind =] theorem mem_bihomCentralizerSet_iff {T : BiHomSuperTrialgebra R 𝒮} {A : Set S}
    {u} : u ∈ bihomCentralizerSet T A ↔ u ∈ A ∧ ∀ a ∈ A,
      T.dashv (T.gamma (T.xi u)) a = 0 ∧ T.dashv a (T.gamma (T.xi u)) = 0 ∧
      T.vdash (T.gamma (T.xi u)) a = 0 ∧ T.vdash a (T.gamma (T.xi u)) = 0 ∧
      T.botOp (T.gamma (T.xi u)) a = 0 ∧ T.botOp a (T.gamma (T.xi u)) = 0 := by
  rw [bihomCentralizerSet_def]; exact Iff.rfl

private def mkCenterSubmodule (φ : S →ₗ[R] S) : Submodule R S where
  carrier := {u : S | ∀ a : S, T.dashv (φ u) a = 0 ∧ T.dashv a (φ u) = 0 ∧
    T.vdash (φ u) a = 0 ∧ T.vdash a (φ u) = 0 ∧ T.botOp (φ u) a = 0 ∧ T.botOp a (φ u) = 0}
  zero_mem' _ := by simp
  add_mem' hx hy a := by
    rcases hx a with ⟨h1, h2, h3, h4, h5, h6⟩; rcases hy a with ⟨g1, g2, g3, g4, g5, g6⟩
    simp [h1, h2, h3, h4, h5, h6, g1, g2, g3, g4, g5, g6]
  smul_mem' c _ hx a := by
    rcases hx a with ⟨h1, h2, h3, h4, h5, h6⟩; simp [h1, h2, h3, h4, h5, h6]

/-- The untwisted center `Z(S)` of `T` as an `R`-submodule of `S`. -/
def centerSubmodule : Submodule R S := mkCenterSubmodule T LinearMap.id
@[simp, grind =] theorem mem_centerSubmodule_iff {T : BiHomSuperTrialgebra R 𝒮} {u} :
    u ∈ centerSubmodule T ↔ ∀ a : S, T.dashv u a = 0 ∧ T.dashv a u = 0 ∧
      T.vdash u a = 0 ∧ T.vdash a u = 0 ∧ T.botOp u a = 0 ∧ T.botOp a u = 0 := by rfl
theorem coe_centerSubmodule_eq_centralizerSet :
    (centerSubmodule T : Set S) = centralizerSet T Set.univ := by ext u; simp

/-- The BiHom-twisted center `Z_S(S)` of `T` as an `R`-submodule of `S`. -/
def bihomCenterSubmodule : Submodule R S := mkCenterSubmodule T (T.gamma.comp T.xi)
@[simp, grind =] theorem mem_bihomCenterSubmodule_iff {T : BiHomSuperTrialgebra R 𝒮} {u} :
    u ∈ bihomCenterSubmodule T ↔ ∀ a : S,
      T.dashv (T.gamma (T.xi u)) a = 0 ∧ T.dashv a (T.gamma (T.xi u)) = 0 ∧
      T.vdash (T.gamma (T.xi u)) a = 0 ∧ T.vdash a (T.gamma (T.xi u)) = 0 ∧
      T.botOp (T.gamma (T.xi u)) a = 0 ∧ T.botOp a (T.gamma (T.xi u)) = 0 := by rfl
theorem coe_bihomCenterSubmodule_eq_bihomCentralizerSet :
    (bihomCenterSubmodule T : Set S) = bihomCentralizerSet T Set.univ := by ext u; simp

theorem bihomCentralizerSet_eq_centralizerSet_of_bijective {T : BiHomSuperTrialgebra R 𝒮}
    {A : Set S} (hT : T.IsMultiplicative) (hγ : Function.Bijective T.gamma)
    (hξ : Function.Bijective T.xi) (hA : ∀ x : S, T.gamma (T.xi x) ∈ A ↔ x ∈ A) :
    bihomCentralizerSet T A = centralizerSet T A := by
  have hφ : Function.Bijective (fun x ↦ T.gamma (T.xi x)) := hγ.comp hξ
  have hd : ∀ x y, T.gamma (T.xi (T.dashv x y)) = T.dashv (T.gamma (T.xi x)) (T.gamma (T.xi y)) :=
    fun x y ↦ by rw [hT.xi_dashv, hT.gamma_dashv]
  have hv : ∀ x y, T.gamma (T.xi (T.vdash x y)) = T.vdash (T.gamma (T.xi x)) (T.gamma (T.xi y)) :=
    fun x y ↦ by rw [hT.xi_vdash, hT.gamma_vdash]
  have hb : ∀ x y, T.gamma (T.xi (T.botOp x y)) = T.botOp (T.gamma (T.xi x)) (T.gamma (T.xi y)) :=
    fun x y ↦ by rw [hT.xi_botOp, hT.gamma_botOp]
  have h0 : T.gamma (T.xi 0) = 0 := by simp
  ext u; simp only [mem_bihomCentralizerSet_iff, mem_centralizerSet_iff]
  refine and_congr_right fun _ ↦ ⟨fun hu a ha ↦ ?_, fun hu a ha ↦ ?_⟩
  · have hfa := hu (T.gamma (T.xi a)) ((hA a).mpr ha)
    exact ⟨hφ.injective (by rw [hd, hfa.1, h0]), hφ.injective (by rw [hd, hfa.2.1, h0]),
      hφ.injective (by rw [hv, hfa.2.2.1, h0]), hφ.injective (by rw [hv, hfa.2.2.2.1, h0]),
      hφ.injective (by rw [hb, hfa.2.2.2.2.1, h0]), hφ.injective (by rw [hb, hfa.2.2.2.2.2, h0])⟩
  · rcases hφ.surjective a with ⟨b, rfl⟩; have hfb := hu b ((hA b).mp ha)
    exact ⟨by rw [← hd, hfb.1, h0], by rw [← hd, hfb.2.1, h0], by rw [← hv, hfb.2.2.1, h0],
      by rw [← hv, hfb.2.2.2.1, h0], by rw [← hb, hfb.2.2.2.2.1, h0],
      by rw [← hb, hfb.2.2.2.2.2, h0]⟩

theorem bihomCenterSubmodule_eq_centerSubmodule_of_bijective {T : BiHomSuperTrialgebra R 𝒮}
    (hT : T.IsMultiplicative) (hγ : Function.Bijective T.gamma) (hξ : Function.Bijective T.xi) :
    bihomCenterSubmodule T = centerSubmodule T := by
  apply SetLike.coe_injective
  rw [coe_bihomCenterSubmodule_eq_bihomCentralizerSet, coe_centerSubmodule_eq_centralizerSet]
  exact bihomCentralizerSet_eq_centralizerSet_of_bijective hT hγ hξ fun _ ↦ Iff.rfl

end CentralizerAndCenter

/-! ### Inclusion tower `D ≤ QD ≤ GD` and Lie superalgebra structure on `D(S)` -/

section TowerAndLieSuperalgebra
variable {R S : Type*} [CommRing R] [AddCommGroup S] [Module R S] {𝒮 : ZMod 2 → Submodule R S}
variable (T : BiHomSuperTrialgebra R 𝒮)

theorem derPiece_le_qderPiece (s r : ℕ) (k : ZMod 2) : derPiece T s r k ≤ qderPiece T s r k :=
  fun _ h ↦ (mem_derPiece_iff.mp h).toQuasiBiHomDer
theorem derFixed_le_qderFixed (s r : ℕ) : derFixed T s r ≤ qderFixed T s r :=
  sup_le_sup (derPiece_le_qderPiece T s r 0) (derPiece_le_qderPiece T s r 1)
theorem derSubmodule_le_qderSubmodule : derSubmodule T ≤ qderSubmodule T :=
  sup_biSup_mono (derPiece_le_qderPiece T)
theorem qderPiece_le_gderPiece (s r : ℕ) (k : ZMod 2) : qderPiece T s r k ≤ gderPiece T s r k :=
  fun _ h ↦ (mem_qderPiece_iff.mp h).toGenBiHomDer
theorem qderFixed_le_gderFixed (s r : ℕ) : qderFixed T s r ≤ gderFixed T s r :=
  sup_le_sup (qderPiece_le_gderPiece T s r 0) (qderPiece_le_gderPiece T s r 1)
theorem qderSubmodule_le_gderSubmodule : qderSubmodule T ≤ gderSubmodule T :=
  sup_biSup_mono (qderPiece_le_gderPiece T)
theorem supercommutator_mem_derPiece {s₁ r₁ s₂ r₂ : ℕ} {k₁ k₂ : ZMod 2} {δ₁ δ₂ : S →ₗ[R] S}
    (h₁ : δ₁ ∈ derPiece T s₁ r₁ k₁) (h₂ : δ₂ ∈ derPiece T s₂ r₂ k₂) :
    Superalgebra.supercommutator k₁ k₂ δ₁ δ₂ ∈ derPiece T (s₁ + s₂) (r₁ + r₂) (k₁ + k₂) :=
  (mem_derPiece_iff.mp h₁).supercommutator (mem_derPiece_iff.mp h₂)

section LieSuperalgebra
variable [DirectSum.Decomposition 𝒮]
local notation "ℰ" => homogeneousSubmodule (R := R) (S := R) 𝒮 𝒮
theorem bracket_mem_derSubmodule : ∀ x ∈ derSubmodule T, ∀ y ∈ derSubmodule T,
    (LieSuperalgebra.ofGradedAlgebra ℰ).bracket x y ∈ derSubmodule T := by
  refine bilinear_mem_sup_biSup_of_pieces fun s₁ r₁ k₁ s₂ r₂ k₂ x hx y hy ↦ ?_
  rw [LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem _
    (derPiece_le_homogeneousSubmodule T s₁ r₁ k₁ hx)
    (derPiece_le_homogeneousSubmodule T s₂ r₂ k₂ hy)]
  exact mem_sup_biSup_of_mem (derPiece T) (supercommutator_mem_derPiece T hx hy)

/-- The Lie superalgebra structure on `D(S)` (`subGrading ℰ (derSubmodule T)`). -/
@[instance_reducible] def derLieSuperalgebra :
    let _ := decompositionSubGrading ℰ (isGradedSubmodule_derSubmodule T)
    LieSuperalgebra R (subGrading ℰ (derSubmodule T)) :=
  let _ := LieSuperalgebra.ofGradedAlgebra ℰ
  LieSuperalgebra.subalgebra ℰ (isGradedSubmodule_derSubmodule T) (bracket_mem_derSubmodule T)

@[simp, grind =] theorem coe_derLieSuperalgebra_bracket (x y : ↥(derSubmodule T)) :
    ((derLieSuperalgebra T).bracket x y : S →ₗ[R] S) =
      (LieSuperalgebra.ofGradedAlgebra ℰ).bracket (x : S →ₗ[R] S) (y : S →ₗ[R] S) := by rfl
end LieSuperalgebra
end TowerAndLieSuperalgebra

end Papers.arxiv_2404_12112
