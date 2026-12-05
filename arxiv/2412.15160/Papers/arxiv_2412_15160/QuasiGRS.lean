module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Couvreur, Rakhi Pratihar, Nihan
   Tanısalı, Ilaria Zappatore, "On the structure of the Schur squares of Twisted Generalized
   Reed-Solomon codes and application to cryptanalysis", arXiv:2412.15160 (v2),
   https://arxiv.org/abs/2412.15160v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.TwistedReedSolomonExt
public import TauCeti.InformationTheory.Coding.EuclideanDual

/-!
# Quasi-Generalized Reed–Solomon Codes

This module formalizes Section 3 of Couvreur, Pratihar, Tanısalı, and Zappatore,
"On the structure of the Schur squares of Twisted Generalized Reed-Solomon codes and
application to cryptanalysis" (`arXiv:2412.15160`, v2), introducing `ℓ`-quasi-GRS codes and
establishing their connection to Twisted Generalized Reed–Solomon (TGRS) codes as well as closure
under Euclidean duality and under shortening, all verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_15160.IsQuasiGRS`, `isQuasiGRS_def`, `IsQuasiGRS.finrank_eq`,
  `IsQuasiGRS.codim_le`, `IsQuasiGRS.add_le_card`, `isQuasiGRS_zero_iff`:
  code-level `ℓ`-quasi-GRS predicate, uniqueness of the twist parameter `ℓ`, dimension `k`
  and length bound `k + ℓ ≤ Fintype.card ι`, and the `0`-qGRS characterization.
* `Papers.arxiv_2412_15160.IsPolyQuasiGRS`, `isPolyQuasiGRS_def`,
  `isQuasiGRS_map_grsFullEvalLinearMap_iff`:
  polynomial-level `ℓ`-quasi-GRS predicate and exact evaluation bridge below `Fintype.card ι`.
* `Papers.arxiv_2412_15160.isQuasiGRS_tgrsCode_of_injective`,
  `Papers.arxiv_2412_15160.exists_isQuasiGRS_tgrsCode`:
  exact `Fintype.card κ`-qGRS characterization of TGRS codes when hooks and twists are injective
  and twist coefficients are nonzero, together with the general bound `∃ ℓ' ≤ Fintype.card κ`
  without injectivity or nonvanishing assumptions.
* `Papers.arxiv_2412_15160.isQuasiGRS_euclideanDual`:
  the Euclidean dual of an `ℓ`-qGRS code of dimension `k` is an `ℓ`-qGRS code of
  dimension `n - k`.
* `Papers.arxiv_2412_15160.lem_short_superGRS`,
  `Papers.arxiv_2412_15160.prop_shorten_qGRS`:
  shortening of supercodes `GRS_k(α, v) ⊕ D₁` at `|I| ≤ k` positions and closure of quasi-GRS
  codes under shortening to dimension `k - |I|`.
* `Papers.arxiv_2412_15160.isQuasiGRS_trsCode_zmod13_eta_two`,
  `Papers.arxiv_2412_15160.isQuasiGRS_euclideanDual_trsCode_zmod13_eta_two`,
  `Papers.arxiv_2412_15160.isQuasiGRS_shorten_trsCode_zmod13_eta_two`:
  joint non-vacuity checks on the `[6, 3, 4]_{13}` MDS `1`-TGRS code over `ZMod 13`, its dual,
  and its shortening.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_15160

open TauCeti CodingTheory Polynomial

/-! ### Helper lemmas on submodule complements and direct intersections -/

private theorem exists_submodule_isCompl_of_le {F E : Type*} [Field F] [AddCommGroup E]
    [Module F E] {A B : Submodule F E} (hAB : A ≤ B) :
    ∃ C : Submodule F E, B = A ⊔ C ∧ C ⊓ A = ⊥ := by
  obtain ⟨K, hK⟩ := (A.comap B.subtype).exists_isCompl
  refine ⟨K.map B.subtype, ?_, ?_⟩
  · have hsup := congrArg (Submodule.map B.subtype) hK.codisjoint.eq_top
    rw [Submodule.map_sup, Submodule.map_comap_subtype, inf_of_le_right hAB,
      Submodule.map_top, Submodule.range_subtype] at hsup
    exact hsup.symm
  · have hinf := congrArg (Submodule.map B.subtype) hK.disjoint.eq_bot
    rw [Submodule.map_inf B.subtype B.subtype_injective, Submodule.map_comap_subtype,
      inf_of_le_right hAB, Submodule.map_bot] at hinf
    rw [inf_comm]
    exact hinf

private theorem eq_inf_of_sup_of_le_of_inf_bot {F E : Type*} [Field F] [AddCommGroup E]
    [Module F E] {A B C G : Submodule F E} (hC : C = A ⊔ B) (hAG : A ≤ G) (hBG : B ⊓ G = ⊥) :
    A = C ⊓ G := by
  refine le_antisymm (le_inf (hC ▸ le_sup_left) hAG) ?_
  intro x ⟨hxC, hxG⟩
  rw [hC, SetLike.mem_coe, Submodule.mem_sup] at hxC
  obtain ⟨a, ha, b, hb, rfl⟩ := hxC
  have hbG : b ∈ G := by
    have hsub : (a + b) - a ∈ G := G.sub_mem hxG (hAG ha)
    rwa [add_sub_cancel_left] at hsub
  have hb0 : b = 0 := (Submodule.mem_bot F).mp (hBG ▸ Submodule.mem_inf.mpr ⟨hb, hbG⟩)
  rw [hb0, add_zero]
  exact ha

private theorem finrank_map_of_injOn {F E₁ E₂ : Type*} [Field F]
    [AddCommGroup E₁] [Module F E₁] [AddCommGroup E₂] [Module F E₂]
    {f : E₁ →ₗ[F] E₂} {V Q : Submodule F E₁} (hinj : Set.InjOn f V) (hQ : Q ≤ V) :
    Module.finrank F (Q.map f) = Module.finrank F Q := by
  rw [← LinearMap.range_domRestrict]
  apply LinearMap.finrank_range_of_inj
  intro x y hxy
  exact Subtype.ext (hinj (hQ x.2) (hQ y.2) hxy)

private theorem map_inf_eq_bot_iff_of_injOn {F E₁ E₂ : Type*} [Field F]
    [AddCommGroup E₁] [Module F E₁] [AddCommGroup E₂] [Module F E₂]
    {f : E₁ →ₗ[F] E₂} {V Q₁ Q₂ : Submodule F E₁}
    (hinj : Set.InjOn f V) (hQ₁ : Q₁ ≤ V) (hQ₂ : Q₂ ≤ V) :
    Q₁.map f ⊓ Q₂.map f = ⊥ ↔ Q₁ ⊓ Q₂ = ⊥ := by
  constructor
  · intro h
    rw [eq_bot_iff]
    intro x ⟨hx₁, hx₂⟩
    have hfx : f x ∈ Q₁.map f ⊓ Q₂.map f :=
      ⟨Submodule.mem_map_of_mem hx₁, Submodule.mem_map_of_mem hx₂⟩
    rw [h, Submodule.mem_bot] at hfx
    exact hinj (hQ₁ hx₁) V.zero_mem (hfx.trans (map_zero f).symm)
  · intro h
    rw [eq_bot_iff]
    intro y ⟨hy₁, hy₂⟩
    obtain ⟨x₁, hx₁, rfl⟩ := Submodule.mem_map.mp hy₁
    obtain ⟨x₂, hx₂, hx₂eq⟩ := Submodule.mem_map.mp hy₂
    have hx : x₂ = x₁ := hinj (hQ₂ hx₂) (hQ₁ hx₁) hx₂eq
    have hxinf : x₁ ∈ Q₁ ⊓ Q₂ := ⟨hx₁, hx ▸ hx₂⟩
    rw [h, Submodule.mem_bot] at hxinf
    simp [hxinf]

private theorem finset_sum_coeff_poly {R ι : Type*} [Semiring R] (s : Finset ι) (g : ι → R[X])
    (m : ℕ) : (∑ i ∈ s, g i).coeff m = ∑ i ∈ s, (g i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

private theorem coeff_eq_zero_of_mem_degreeLT {R : Type*} [Semiring R] {k m : ℕ} {f : R[X]}
    (hf : f ∈ Polynomial.degreeLT R k) (hm : k ≤ m) : f.coeff m = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | _
  · rw [Polynomial.mem_degreeLT, Nat.cast_zero] at hf
    have hf0 : f = 0 := Polynomial.degree_eq_bot.mp (by
      cases hdeg : f.degree with
      | bot => rfl
      | coe d =>
        rw [hdeg] at hf
        exact absurd hf (not_lt.mpr (WithBot.coe_le_coe.mpr (Nat.zero_le d))))
    simp [hf0]
  · exact Polynomial.coeff_eq_zero_of_degree_lt
      ((Polynomial.mem_degreeLT.mp hf).trans_le (Nat.cast_le.mpr hm))

private theorem mem_tgrsPolySubspace_of_degreeLT_of_coeff_zero {F κ : Type*} [Field F] [Fintype κ]
    {k : ℕ} {h : κ → Fin k} (t : κ → ℕ) (η : κ → F) {p : F[X]}
    (hpdeg : p ∈ Polynomial.degreeLT F k) (hcoeff : ∀ r : κ, p.coeff (h r : ℕ) = 0) :
    p ∈ tgrsPolySubspace h t η := by
  rw [mem_tgrsPolySubspace]
  refine ⟨fun j ↦ p.coeff (j : ℕ), ?_⟩
  rw [tgrsTwistedPoly_apply]
  have h2 : (∑ r : κ,
      Polynomial.monomial (k - 1 + t r) (η r * p.coeff (h r : ℕ))) = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    simp [hcoeff r]
  rw [h2, add_zero]
  ext m
  rw [finset_sum_coeff_poly]
  simp only [Polynomial.coeff_monomial]
  by_cases hmk : m < k
  · rw [Finset.sum_eq_single (⟨m, hmk⟩ : Fin k)]
    · simp
    · intro j _ hne
      have hval : (j : ℕ) ≠ m := fun hv ↦ hne (Fin.ext hv)
      simp [hval]
    · intro hm; exact absurd (Finset.mem_univ (⟨m, hmk⟩ : Fin k)) hm
  · rw [Finset.sum_eq_zero]
    · exact (coeff_eq_zero_of_mem_degreeLT hpdeg (Nat.le_of_not_lt hmk)).symm
    · intro j _
      have hval : (j : ℕ) ≠ m := Nat.ne_of_lt (lt_of_lt_of_le j.isLt (Nat.le_of_not_lt hmk))
      simp [hval]

/-! ### Quasi-Generalized Reed–Solomon codes -/

section QuasiGRSDefinitions

variable {F ι : Type*} [Field F]

/-- A linear code `C : LinearCode F ι` is an **ℓ-quasi-GRS code** with respect to `(α, v, k)`
if `C = C₀ ⊔ C₁` where `C₀ ≤ grsCode α v k` has codimension `ℓ` in `grsCode α v k`,
`C₁` is finite-dimensional with `Module.finrank F C₁ = ℓ`, and `C₁ ⊓ grsCode α v k = ⊥`. -/
def IsQuasiGRS (α : ι → F) (v : ι → Fˣ) (k ℓ : ℕ) (C : LinearCode F ι) : Prop :=
  ∃ C₀ C₁ : LinearCode F ι,
    C = C₀ ⊔ C₁ ∧
    C₀ ≤ grsCode α v k ∧
    Module.finrank F C₀ + ℓ = Module.finrank F (grsCode α v k) ∧
    FiniteDimensional F C₁ ∧
    Module.finrank F C₁ = ℓ ∧
    C₁ ⊓ grsCode α v k = ⊥

/-- Explicit decomposition characterization of `IsQuasiGRS`. -/
theorem isQuasiGRS_def (α : ι → F) (v : ι → Fˣ) (k ℓ : ℕ) (C : LinearCode F ι) :
    IsQuasiGRS α v k ℓ C ↔
      ∃ C₀ C₁ : LinearCode F ι,
        C = C₀ ⊔ C₁ ∧
        C₀ ≤ grsCode α v k ∧
        Module.finrank F C₀ + ℓ = Module.finrank F (grsCode α v k) ∧
        FiniteDimensional F C₁ ∧
        Module.finrank F C₁ = ℓ ∧
        C₁ ⊓ grsCode α v k = ⊥ := Iff.rfl

/-- In any `IsQuasiGRS α v k ℓ C` decomposition `C = C₀ ⊔ C₁`, the GRS subcode `C₀` is
necessarily `C ⊓ grsCode α v k`, so `finrank F (C ⊓ grsCode α v k) + ℓ` equals
`finrank F (grsCode α v k)`. -/
theorem IsQuasiGRS.finrank_inf_grsCode_add {α : ι → F} {v : ι → Fˣ} {k ℓ : ℕ}
    {C : LinearCode F ι} (hC : IsQuasiGRS α v k ℓ C) :
    Module.finrank F (C ⊓ grsCode α v k : Submodule F (ι → F)) + ℓ =
      Module.finrank F (grsCode α v k) := by
  obtain ⟨C₀, C₁, hsum, hC₀le, hdim₀, _, _, hinf⟩ := hC
  have hC₀eq : C₀ = C ⊓ grsCode α v k :=
    eq_inf_of_sup_of_le_of_inf_bot hsum hC₀le hinf
  rwa [← hC₀eq]

/-- The twist parameter `ℓ` of an `ℓ`-quasi-GRS code is uniquely determined by `(α, v, k, C)`. -/
theorem IsQuasiGRS.unique_twist {α : ι → F} {v : ι → Fˣ} {k ℓ₁ ℓ₂ : ℕ}
    {C : LinearCode F ι} (h₁ : IsQuasiGRS α v k ℓ₁ C) (h₂ : IsQuasiGRS α v k ℓ₂ C) :
    ℓ₁ = ℓ₂ := by
  have hdim₁ := h₁.finrank_inf_grsCode_add
  have hdim₂ := h₂.finrank_inf_grsCode_add
  omega

/-- The twist parameter `ℓ` is bounded by `Module.finrank F (grsCode α v k)`. -/
theorem IsQuasiGRS.codim_le_finrank_grsCode {α : ι → F} {v : ι → Fˣ} {k ℓ : ℕ}
    {C : LinearCode F ι} (hC : IsQuasiGRS α v k ℓ C) :
    ℓ ≤ Module.finrank F (grsCode α v k) := by
  obtain ⟨C₀, _, _, _, hdim₀, _, _, _⟩ := hC
  omega

/-- Every Generalized Reed–Solomon code `grsCode α v k` is `0`-quasi-GRS. -/
theorem isQuasiGRS_grsCode (α : ι → F) (v : ι → Fˣ) (k : ℕ) :
    IsQuasiGRS α v k 0 (grsCode α v k) :=
  ⟨grsCode α v k, ⊥, (sup_bot_eq _).symm, le_rfl, add_zero _, inferInstance,
    finrank_bot F _, bot_inf_eq _⟩

end QuasiGRSDefinitions

section QuasiGRSFintype

variable {F ι : Type*} [Field F] [Fintype ι]

/-- For injective `α` and `k ≤ Fintype.card ι`, an `ℓ`-quasi-GRS code satisfies `ℓ ≤ k`. -/
theorem IsQuasiGRS.codim_le {α : ι → F} {v : ι → Fˣ} {k ℓ : ℕ} {C : LinearCode F ι}
    (hC : IsQuasiGRS α v k ℓ C) (hα : Function.Injective α) (hk : k ≤ Fintype.card ι) :
    ℓ ≤ k := by
  have hle := hC.codim_le_finrank_grsCode
  rwa [finrank_grsCode hα v hk] at hle

/-- For injective `α` and `k ≤ Fintype.card ι`, an `ℓ`-quasi-GRS code has dimension `k`. -/
theorem IsQuasiGRS.finrank_eq {α : ι → F} {v : ι → Fˣ} {k ℓ : ℕ} {C : LinearCode F ι}
    (hC : IsQuasiGRS α v k ℓ C) (hα : Function.Injective α) (hk : k ≤ Fintype.card ι) :
    Module.finrank F C = k := by
  obtain ⟨C₀, C₁, rfl, hC₀le, hdim₀, _, hdim₁, hinf⟩ := hC
  have hC₀C₁ : C₀ ⊓ C₁ = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hx₀, hx₁⟩
    exact hinf ▸ Submodule.mem_inf.mpr ⟨hx₁, hC₀le hx₀⟩
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq C₀ C₁
  rw [hC₀C₁, finrank_bot, add_zero, hdim₁] at hsum
  rw [hsum, hdim₀, finrank_grsCode hα v hk]

/-- For injective `α` and `k ≤ Fintype.card ι`, an `ℓ`-quasi-GRS code satisfies
`k + ℓ ≤ Fintype.card ι` because `grsCode α v k ⊔ C₁` embeds inside `ι → F`. -/
theorem IsQuasiGRS.add_le_card {α : ι → F} {v : ι → Fˣ} {k ℓ : ℕ} {C : LinearCode F ι}
    (hC : IsQuasiGRS α v k ℓ C) (hα : Function.Injective α) (hk : k ≤ Fintype.card ι) :
    k + ℓ ≤ Fintype.card ι := by
  obtain ⟨_, C₁, _, _, _, _, hdim₁, hinf⟩ := hC
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (grsCode α v k) C₁
  rw [inf_comm, hinf, finrank_bot, add_zero, finrank_grsCode hα v hk, hdim₁] at hsum
  have hle : Module.finrank F ((grsCode α v k ⊔ C₁ : Submodule F (ι → F))) ≤
      Module.finrank F (ι → F) := Submodule.finrank_le _
  rwa [hsum, Module.finrank_fintype_fun_eq_card] at hle

end QuasiGRSFintype

section QuasiGRSFinite

variable {F ι : Type*} [Field F] [Finite ι]

/-- Over a finite coordinate index type, a code is `0`-quasi-GRS with respect to `(α, v, k)`
if and only if it equals `grsCode α v k`. -/
@[simp]
theorem isQuasiGRS_zero_iff (α : ι → F) (v : ι → Fˣ) (k : ℕ) (C : LinearCode F ι) :
    IsQuasiGRS α v k 0 C ↔ C = grsCode α v k := by
  constructor
  · rintro ⟨C₀, C₁, rfl, hC₀le, hdim₀, _, hdim₁, _⟩
    have hC₁bot : C₁ = ⊥ := Submodule.finrank_eq_zero.mp hdim₁
    have hC₀eq : C₀ = grsCode α v k :=
      Submodule.eq_of_le_of_finrank_eq hC₀le (by rwa [add_zero] at hdim₀)
    simp [hC₀eq, hC₁bot]
  · rintro rfl
    exact isQuasiGRS_grsCode α v k

end QuasiGRSFinite

/-! ### Polynomial-level quasi-GRS subspaces and evaluation bridge -/

section PolyQuasiGRS

variable {F : Type*} [Field F]

/-- Polynomial-level `ℓ`-quasi-GRS property: a polynomial subspace `P ≤ F[X]` decomposes as
`P = P₀ ⊔ P₁` where `P₀ ≤ Polynomial.degreeLT F k` has codimension `ℓ` in
`Polynomial.degreeLT F k`, `P₁` is finite-dimensional of dimension `ℓ`, and
`P₁ ⊓ Polynomial.degreeLT F k = ⊥`. -/
def IsPolyQuasiGRS (k ℓ : ℕ) (P : Submodule F F[X]) : Prop :=
  ∃ P₀ P₁ : Submodule F F[X],
    P = P₀ ⊔ P₁ ∧
    P₀ ≤ Polynomial.degreeLT F k ∧
    Module.finrank F P₀ + ℓ = Module.finrank F (Polynomial.degreeLT F k) ∧
    FiniteDimensional F P₁ ∧
    Module.finrank F P₁ = ℓ ∧
    P₁ ⊓ Polynomial.degreeLT F k = ⊥

/-- Explicit decomposition characterization of `IsPolyQuasiGRS`. -/
theorem isPolyQuasiGRS_def (k ℓ : ℕ) (P : Submodule F F[X]) :
    IsPolyQuasiGRS k ℓ P ↔
      ∃ P₀ P₁ : Submodule F F[X],
        P = P₀ ⊔ P₁ ∧
        P₀ ≤ Polynomial.degreeLT F k ∧
        Module.finrank F P₀ + ℓ = Module.finrank F (Polynomial.degreeLT F k) ∧
        FiniteDimensional F P₁ ∧
        Module.finrank F P₁ = ℓ ∧
        P₁ ⊓ Polynomial.degreeLT F k = ⊥ := Iff.rfl

/-- In a polynomial-level `ℓ`-quasi-GRS subspace of parameter `k`, we have `ℓ ≤ k`. -/
theorem IsPolyQuasiGRS.codim_le {k ℓ : ℕ} {P : Submodule F F[X]} (hP : IsPolyQuasiGRS k ℓ P) :
    ℓ ≤ k := by
  obtain ⟨P₀, _, _, _, hdim₀, _, _, _⟩ := hP
  rw [Polynomial.finrank_degreeLT] at hdim₀
  omega

/-- A polynomial-level `ℓ`-quasi-GRS subspace is finite-dimensional over `F`. -/
theorem IsPolyQuasiGRS.finiteDimensional {k ℓ : ℕ} {P : Submodule F F[X]}
    (hP : IsPolyQuasiGRS k ℓ P) : FiniteDimensional F P := by
  obtain ⟨P₀, P₁, rfl, hP₀le, _, hfin₁, _, _⟩ := hP
  have hfin₀ : FiniteDimensional F P₀ := Submodule.finiteDimensional_of_le hP₀le
  exact Submodule.finiteDimensional_sup P₀ P₁

/-- A polynomial-level `ℓ`-quasi-GRS subspace of parameter `k` has dimension `k`. -/
theorem IsPolyQuasiGRS.finrank_eq {k ℓ : ℕ} {P : Submodule F F[X]}
    (hP : IsPolyQuasiGRS k ℓ P) : Module.finrank F P = k := by
  obtain ⟨P₀, P₁, rfl, hP₀le, hdim₀, hfin₁, hdim₁, hinf⟩ := hP
  have hfin₀ : FiniteDimensional F P₀ := Submodule.finiteDimensional_of_le hP₀le
  have hP₀P₁ : P₀ ⊓ P₁ = ⊥ := by
    rw [eq_bot_iff]
    intro p ⟨hp₀, hp₁⟩
    exact hinf ▸ Submodule.mem_inf.mpr ⟨hp₁, hP₀le hp₀⟩
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq P₀ P₁
  rw [hP₀P₁, finrank_bot, add_zero, hdim₁] at hsum
  rw [hsum, hdim₀, Polynomial.finrank_degreeLT]

/-- A polynomial subspace satisfies `IsPolyQuasiGRS k 0 P` if and only if
`P = Polynomial.degreeLT F k`. -/
@[simp]
theorem isPolyQuasiGRS_zero_iff {k : ℕ} {P : Submodule F F[X]} :
    IsPolyQuasiGRS k 0 P ↔ P = Polynomial.degreeLT F k := by
  constructor
  · rintro ⟨P₀, P₁, rfl, hP₀le, hdim₀, hfin₁, hdim₁, _⟩
    have hP₁bot : P₁ = ⊥ := Submodule.finrank_eq_zero.mp hdim₁
    have hP₀eq : P₀ = Polynomial.degreeLT F k :=
      Submodule.eq_of_le_of_finrank_eq hP₀le (by rwa [add_zero] at hdim₀)
    simp [hP₀eq, hP₁bot]
  · rintro rfl
    exact ⟨Polynomial.degreeLT F k, ⊥, (sup_bot_eq _).symm, le_rfl, add_zero _,
      inferInstance, finrank_bot F _, bot_inf_eq _⟩

/-- **Code-to-polynomial quasi-GRS bridge**: when `α` is injective, `k ≤ Fintype.card ι`, and
`P ≤ Polynomial.degreeLT F (Fintype.card ι)`, the evaluation code
`P.map (grsFullEvalLinearMap α v)` is `ℓ`-quasi-GRS if and only if `P` is polynomial `ℓ`-quasi-GRS
of parameter `k`. -/
theorem isQuasiGRS_map_grsFullEvalLinearMap_iff {ι : Type*} [Fintype ι]
    {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ) {k ℓ : ℕ}
    (hk : k ≤ Fintype.card ι) {P : Submodule F F[X]}
    (hP : P ≤ Polynomial.degreeLT F (Fintype.card ι)) :
    IsQuasiGRS α v k ℓ (P.map (grsFullEvalLinearMap α v)) ↔ IsPolyQuasiGRS k ℓ P := by
  let ev := grsFullEvalLinearMap α v
  let V := Polynomial.degreeLT F (Fintype.card ι)
  have hinj : Set.InjOn ev V := injectiveOn_degreeLT_grsFullEvalLinearMap hα v
  have hkV : Polynomial.degreeLT F k ≤ V := Polynomial.degreeLT_mono (R := F) hk
  constructor
  · rintro ⟨C₀, C₁, hsum, hC₀le, hdim₀, _, hdim₁, hinf⟩
    let P₀ : Submodule F F[X] := P ⊓ C₀.comap ev
    let P₁ : Submodule F F[X] := P ⊓ C₁.comap ev
    have hC₀sub : C₀ ≤ P.map ev := hsum ▸ le_sup_left
    have hC₁sub : C₁ ≤ P.map ev := hsum ▸ le_sup_right
    have hP₀map : P₀.map ev = C₀ := by
      refine le_antisymm (Submodule.map_le_iff_le_comap.mpr inf_le_right) fun x hx ↦ ?_
      obtain ⟨p, hpP, rfl⟩ := Submodule.mem_map.mp (hC₀sub hx)
      exact Submodule.mem_map_of_mem ⟨hpP, hx⟩
    have hP₁map : P₁.map ev = C₁ := by
      refine le_antisymm (Submodule.map_le_iff_le_comap.mpr inf_le_right) fun x hx ↦ ?_
      obtain ⟨p, hpP, rfl⟩ := Submodule.mem_map.mp (hC₁sub hx)
      exact Submodule.mem_map_of_mem ⟨hpP, hx⟩
    have hP₀V : P₀ ≤ V := inf_le_left.trans hP
    have hP₁V : P₁ ≤ V := inf_le_left.trans hP
    refine ⟨P₀, P₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine le_antisymm (fun p hp ↦ ?_) (sup_le inf_le_left inf_le_left)
      have hev : ev p ∈ C₀ ⊔ C₁ := hsum ▸ Submodule.mem_map_of_mem hp
      rw [Submodule.mem_sup, ← hP₀map, ← hP₁map] at hev
      obtain ⟨y₀, hy₀, y₁, hy₁, hy⟩ := hev
      obtain ⟨p₀, hp₀, rfl⟩ := Submodule.mem_map.mp hy₀
      obtain ⟨p₁, hp₁, rfl⟩ := Submodule.mem_map.mp hy₁
      have hpeq : p = p₀ + p₁ := by
        refine hinj (hP hp) (hP (add_mem hp₀.1 hp₁.1)) ?_
        rw [map_add, hy]
      exact hpeq ▸ Submodule.add_mem _ (Submodule.mem_sup_left hp₀) (Submodule.mem_sup_right hp₁)
    · intro p hp₀
      have hev : ev p ∈ grsCode α v k := hC₀le (hP₀map ▸ Submodule.mem_map_of_mem hp₀)
      rw [grsCode_eq_map_degreeLT, Submodule.mem_map] at hev
      obtain ⟨q, hq, hqp⟩ := hev
      have hpq : p = q := hinj (hP₀V hp₀) (hkV hq) hqp.symm
      exact hpq ▸ hq
    · rw [← finrank_map_of_injOn hinj hP₀V, hP₀map, hdim₀,
        finrank_grsCode hα v hk, Polynomial.finrank_degreeLT]
    · exact Submodule.finiteDimensional_of_le hP₁V
    · rw [← finrank_map_of_injOn hinj hP₁V, hP₁map, hdim₁]
    · rw [← map_inf_eq_bot_iff_of_injOn hinj hP₁V hkV, hP₁map, ← grsCode_eq_map_degreeLT]
      exact hinf
  · rintro ⟨P₀, P₁, hsum, hP₀le, hdim₀, _, hdim₁, hinf⟩
    have hP₀V : P₀ ≤ V := hP₀le.trans hkV
    have hP₁V : P₁ ≤ V := (hsum ▸ le_sup_right).trans hP
    refine ⟨P₀.map ev, P₁.map ev, ?_, ?_, ?_, inferInstance, ?_, ?_⟩
    · rw [hsum, Submodule.map_sup]
    · rw [grsCode_eq_map_degreeLT]
      exact Submodule.map_mono hP₀le
    · rw [finrank_map_of_injOn hinj hP₀V, finrank_grsCode hα v hk,
        ← Polynomial.finrank_degreeLT (F := F) k, hdim₀]
    · rw [finrank_map_of_injOn hinj hP₁V, hdim₁]
    · rw [grsCode_eq_map_degreeLT, map_inf_eq_bot_iff_of_injOn hinj hP₁V hkV]
      exact hinf

end PolyQuasiGRS

/-! ### Twisted Generalized Reed–Solomon codes as quasi-GRS codes -/

section TGRSToQuasiGRS

variable {F κ : Type*} [Field F] [Fintype κ]

private theorem coeff_sum_smul_twist_basis {k : ℕ} {h : κ → Fin k} {t : κ → ℕ}
    (ht_inj : Function.Injective t) (ht1 : ∀ r, 1 ≤ t r) (η : κ → F) (c : κ → F) (r : κ) :
    (∑ s : κ, c s • ((X : F[X]) ^ (h s : ℕ) +
        Polynomial.C (η s) * (X : F[X]) ^ (k - 1 + t s))).coeff (k - 1 + t r) =
      c r * η r := by
  classical
  rw [finset_sum_coeff_poly]
  have hk1 : 1 ≤ k := Nat.one_le_of_lt (h r).isLt
  have htr1 : 1 ≤ t r := ht1 r
  rw [Finset.sum_eq_single r]
  · rw [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_add,
      Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow]
    have hne : k - 1 + t r ≠ (h r : ℕ) := by have := (h r).isLt; omega
    simp [hne]
  · intro s _ hs
    rw [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_add,
      Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow]
    have hne₁ : k - 1 + t r ≠ (h s : ℕ) := by have := (h s).isLt; omega
    have htr : t r ≠ t s := fun heq ↦ hs (ht_inj heq).symm
    simp [hne₁, htr]
  · intro hr
    exact absurd (Finset.mem_univ r) hr

/-- **Polynomial-level TGRS-to-qGRS characterization**: when hooks `h` and twists `t` are
injective, all twists are positive (`1 ≤ t r`), and all twist coefficients are nonzero
(`η r ≠ 0`), `tgrsPolySubspace h t η` is polynomial `Fintype.card κ`-quasi-GRS of
parameter `k`. -/
theorem isPolyQuasiGRS_tgrsPolySubspace_of_injective {k : ℕ} {h : κ → Fin k}
    (hh_inj : Function.Injective h) {t : κ → ℕ} (ht_inj : Function.Injective t)
    (ht1 : ∀ r, 1 ≤ t r) {η : κ → F} (hη : ∀ r, η r ≠ 0) :
    IsPolyQuasiGRS k (Fintype.card κ) (tgrsPolySubspace h t η) := by
  classical
  let b : κ → F[X] := fun r ↦
    (X : F[X]) ^ (h r : ℕ) + Polynomial.C (η r) * (X : F[X]) ^ (k - 1 + t r)
  let P₀ : Submodule F F[X] := Polynomial.monomialOmit F k (Fin.val '' Set.range h)
  let P₁ : Submodule F F[X] := Submodule.span F (Set.range b)
  have hP₀le : P₀ ≤ Polynomial.degreeLT F k := Polynomial.monomialOmit_le_degreeLT k _
  have hcard_omit :
      ((Finset.range k).filter (· ∈ (Fin.val '' Set.range h))).card = Fintype.card κ := by
    rw [← Finset.card_univ]
    symm
    refine Finset.card_bij (fun (r : κ) _ ↦ (h r : ℕ))
      (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (h r).isLt, ⟨h r, ⟨r, rfl⟩, rfl⟩⟩)
      (fun _ _ _ _ heq ↦ hh_inj (Fin.ext heq))
      (fun m hm ↦ by
        obtain ⟨_, ⟨_, ⟨r, rfl⟩, rfl⟩⟩ := Finset.mem_filter.mp hm
        exact ⟨r, Finset.mem_univ r, rfl⟩)
  have hP₀dim : Module.finrank F P₀ + Fintype.card κ =
      Module.finrank F (Polynomial.degreeLT F k) := by
    rw [Polynomial.finrank_monomialOmit, hcard_omit, Polynomial.finrank_degreeLT]
    have hkle : Fintype.card κ ≤ k := by
      have hle := Fintype.card_le_of_injective h hh_inj
      rwa [Fintype.card_fin] at hle
    omega
  have hP₁inf : P₁ ⊓ Polynomial.degreeLT F k = ⊥ := by
    rw [eq_bot_iff]
    intro p ⟨hp₁, hpdeg⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hp₁
    have hc0 : ∀ r : κ, c r = 0 := by
      intro r
      have hk1 : 1 ≤ k := Nat.one_le_of_lt (h r).isLt
      have htr1 : 1 ≤ t r := ht1 r
      have hcoeff0 :
          (∑ s : κ, c s • b s).coeff (k - 1 + t r) = 0 :=
        coeff_eq_zero_of_mem_degreeLT hpdeg (by omega)
      rw [coeff_sum_smul_twist_basis ht_inj ht1 η c r] at hcoeff0
      exact (mul_eq_zero.mp hcoeff0).resolve_right (hη r)
    simp [hc0]
  have hbli : LinearIndependent F b := by
    rw [Fintype.linearIndependent_iff]
    intro c hsum r
    have hcoeff0 : (∑ s : κ, c s • b s).coeff (k - 1 + t r) = 0 := by
      rw [hsum, Polynomial.coeff_zero]
    rw [coeff_sum_smul_twist_basis ht_inj ht1 η c r] at hcoeff0
    exact (mul_eq_zero.mp hcoeff0).resolve_right (hη r)
  have hP₁fin : FiniteDimensional F P₁ := Module.Finite.span_of_finite F (Set.finite_range b)
  have hP₁dim : Module.finrank F P₁ = Fintype.card κ := by
    rw [finrank_span_eq_card hbli]
  have hP₀sub : P₀ ≤ tgrsPolySubspace h t η := by
    dsimp only [P₀]
    rw [← tgrsPolySubspace_inf_degreeLT ht_inj ht1 hη]
    exact inf_le_left
  have hP₁sub : P₁ ≤ tgrsPolySubspace h t η := by
    rw [Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    change _ ∈ tgrsPolySubspace h t η
    rw [mem_tgrsPolySubspace]
    let f : Fin k → F := Pi.single (h r) 1
    refine ⟨f, ?_⟩
    rw [tgrsTwistedPoly_apply]
    have h1 : (∑ j : Fin k, Polynomial.monomial (j : ℕ) (f j)) =
        (X : F[X]) ^ (h r : ℕ) := by
      rw [Finset.sum_eq_single (h r)]
      · simp [f, Polynomial.monomial_one_right_eq_X_pow]
      · intro j _ hj
        simp [f, Pi.single_eq_of_ne hj]
      · intro hmem
        exact absurd (Finset.mem_univ (h r)) hmem
    have h2 : (∑ s : κ, Polynomial.monomial (k - 1 + t s) (η s * f (h s))) =
        Polynomial.C (η r) * (X : F[X]) ^ (k - 1 + t r) := by
      rw [Finset.sum_eq_single r]
      · simp [f, Polynomial.C_mul_X_pow_eq_monomial]
      · intro s _ hs
        have hne : h s ≠ h r := fun heq ↦ hs (hh_inj heq)
        simp [f, Pi.single_eq_of_ne hne]
      · intro hmem
        exact absurd (Finset.mem_univ r) hmem
    rw [h1, h2]
  have hsup_eq : tgrsPolySubspace h t η = P₀ ⊔ P₁ := by
    have hfin₀ : FiniteDimensional F P₀ := Submodule.finiteDimensional_of_le hP₀le
    have hfinT : FiniteDimensional F (tgrsPolySubspace h t η) :=
      Module.Finite.equiv (tgrsPolyEncodingEquiv ht1 η)
    have hP₀P₁ : P₀ ⊓ P₁ = ⊥ := by
      rw [eq_bot_iff]
      intro p ⟨hp₀, hp₁⟩
      exact hP₁inf ▸ Submodule.mem_inf.mpr ⟨hp₁, hP₀le hp₀⟩
    have hsum_dim := Submodule.finrank_sup_add_finrank_inf_eq P₀ P₁
    rw [hP₀P₁, finrank_bot, add_zero, hP₁dim] at hsum_dim
    rw [Polynomial.finrank_degreeLT] at hP₀dim
    have hdim_sub : Module.finrank F (P₀ ⊔ P₁ : Submodule F F[X]) =
        Module.finrank F (tgrsPolySubspace h t η) := by
      rw [finrank_tgrsPolySubspace ht1 η, hsum_dim, hP₀dim]
    exact (Submodule.eq_of_le_of_finrank_eq (sup_le hP₀sub hP₁sub) hdim_sub).symm
  exact ⟨P₀, P₁, hsup_eq, hP₀le, hP₀dim, hP₁fin, hP₁dim, hP₁inf⟩

/-- **Exact TGRS-to-qGRS theorem**: when `α`, `h`, and `t` are injective, `k ≤ Fintype.card ι`,
`1 ≤ t r ≤ Fintype.card ι - k`, and `η r ≠ 0` for all `r`, the TGRS code `tgrsCode α v h t η`
is a `Fintype.card κ`-quasi-GRS code with respect to `(α, v, k)`. -/
theorem isQuasiGRS_tgrsCode_of_injective {ι : Type*} [Fintype ι] {k : ℕ}
    {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ) (hk : k ≤ Fintype.card ι)
    {h : κ → Fin k} (hh_inj : Function.Injective h)
    {t : κ → ℕ} (ht_inj : Function.Injective t) (ht1 : ∀ r, 1 ≤ t r)
    (htn : ∀ r, t r ≤ Fintype.card ι - k) {η : κ → F} (hη : ∀ r, η r ≠ 0) :
    IsQuasiGRS α v k (Fintype.card κ) (tgrsCode α v h t η) := by
  rw [tgrsCode_def, isQuasiGRS_map_grsFullEvalLinearMap_iff hα v hk
    (tgrsPolySubspace_le_degreeLT_card hk ht1 htn η)]
  exact isPolyQuasiGRS_tgrsPolySubspace_of_injective hh_inj ht_inj ht1 hη

/-- **General polynomial TGRS-to-qGRS bound**: without assuming injectivity of `h` or `t` or
nonvanishing of `η`, assuming only positive twists `∀ r, 1 ≤ t r`, `tgrsPolySubspace h t η` is
polynomial `ℓ'`-quasi-GRS for some `ℓ' ≤ Fintype.card κ`. -/
theorem exists_isPolyQuasiGRS_tgrsPolySubspace {k : ℕ} {h : κ → Fin k} {t : κ → ℕ}
    (ht1 : ∀ r, 1 ≤ t r) (η : κ → F) :
    ∃ ℓ' ≤ Fintype.card κ, IsPolyQuasiGRS k ℓ' (tgrsPolySubspace h t η) := by
  classical
  let P := tgrsPolySubspace h t η
  let P₀ := P ⊓ Polynomial.degreeLT F k
  obtain ⟨P₁, hsum, hP₁P₀⟩ := exists_submodule_isCompl_of_le (inf_le_left : P₀ ≤ P)
  have hP₁inf : P₁ ⊓ Polynomial.degreeLT F k = ⊥ := by
    rw [eq_bot_iff]
    intro p ⟨hp₁, hpdeg⟩
    have hpP : p ∈ P := (hsum ▸ le_sup_right) hp₁
    exact hP₁P₀ ▸ Submodule.mem_inf.mpr ⟨hp₁, ⟨hpP, hpdeg⟩⟩
  have hPfin : FiniteDimensional F P := Module.Finite.equiv (tgrsPolyEncodingEquiv ht1 η)
  have hP₁le : P₁ ≤ P := hsum ▸ le_sup_right
  have hP₁fin : FiniteDimensional F P₁ := Submodule.finiteDimensional_of_le hP₁le
  have hP₀fin : FiniteDimensional F P₀ := Submodule.finiteDimensional_of_le inf_le_left
  let ℓ' := Module.finrank F P₁
  have hsum_dim := Submodule.finrank_sup_add_finrank_inf_eq P₀ P₁
  rw [inf_comm, hP₁P₀, finrank_bot, add_zero, ← hsum,
    finrank_tgrsPolySubspace ht1 η] at hsum_dim
  let M : Submodule F F[X] := Polynomial.monomialOmit F k (Fin.val '' Set.range h)
  have hMP₀ : M ≤ P₀ := by
    intro p hpM
    rw [Polynomial.mem_monomialOmit] at hpM
    refine ⟨mem_tgrsPolySubspace_of_degreeLT_of_coeff_zero t η hpM.1 fun r ↦ ?_, hpM.1⟩
    exact hpM.2 (h r : ℕ) ⟨h r, ⟨r, rfl⟩, rfl⟩
  have hMle : k - Fintype.card κ ≤ Module.finrank F P₀ := by
    have hsub : (Finset.range k).filter (· ∈ (Fin.val '' Set.range h)) ⊆
        Finset.univ.image (fun r : κ ↦ (h r : ℕ)) := by
      intro m hm
      obtain ⟨_, ⟨_, ⟨r, rfl⟩, rfl⟩⟩ := Finset.mem_filter.mp hm
      exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩
    have hcard : ((Finset.range k).filter (· ∈ (Fin.val '' Set.range h))).card ≤
        Fintype.card κ :=
      (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq Finset.card_univ)
    have hMdim : Module.finrank F M =
        k - ((Finset.range k).filter (· ∈ (Fin.val '' Set.range h))).card :=
      Polynomial.finrank_monomialOmit k _
    have hMleP₀ := Submodule.finrank_mono hMP₀
    omega
  refine ⟨ℓ', by omega, P₀, P₁, hsum, inf_le_right, ?_, hP₁fin, rfl, hP₁inf⟩
  rw [Polynomial.finrank_degreeLT]
  exact hsum_dim.symm

/-- **General TGRS-to-qGRS bound**: for any TGRS code `tgrsCode α v h t η` with `α` injective,
`k ≤ Fintype.card ι`, and `1 ≤ t r ≤ Fintype.card ι - k` (without requiring injectivity of `h`
or `t` or nonvanishing of `η`), there exists `ℓ' ≤ Fintype.card κ` such that
`tgrsCode α v h t η` is `ℓ'`-quasi-GRS. -/
theorem exists_isQuasiGRS_tgrsCode {ι : Type*} [Fintype ι] {k : ℕ}
    {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ) (hk : k ≤ Fintype.card ι)
    (h : κ → Fin k) {t : κ → ℕ} (ht1 : ∀ r, 1 ≤ t r) (htn : ∀ r, t r ≤ Fintype.card ι - k)
    (η : κ → F) :
    ∃ ℓ' ≤ Fintype.card κ, IsQuasiGRS α v k ℓ' (tgrsCode α v h t η) := by
  obtain ⟨ℓ', hℓ', hP⟩ := exists_isPolyQuasiGRS_tgrsPolySubspace ht1 η
  refine ⟨ℓ', hℓ', ?_⟩
  rw [tgrsCode_def, isQuasiGRS_map_grsFullEvalLinearMap_iff hα v hk
    (tgrsPolySubspace_le_degreeLT_card hk ht1 htn η)]
  exact hP

/-- When `η = 0`, `tgrsCode α v h t 0` equals `grsCode α v k` and is therefore `0`-quasi-GRS;
in particular, when `κ` is nonempty, it cannot be `Fintype.card κ`-quasi-GRS. -/
theorem not_isQuasiGRS_tgrsCode_zero_eta_of_nonempty [Nonempty κ] {ι : Type*} {k : ℕ}
    (α : ι → F) (v : ι → Fˣ) (h : κ → Fin k) (t : κ → ℕ) :
    ¬ IsQuasiGRS α v k (Fintype.card κ) (tgrsCode α v h t 0) := by
  intro hq
  rw [tgrsCode_zero_eta] at hq
  have heq := hq.unique_twist (isQuasiGRS_grsCode α v k)
  exact Fintype.card_ne_zero heq

end TGRSToQuasiGRS

/-! ### Closure of quasi-GRS codes under Euclidean duality -/

section QuasiGRSDuality

variable {F ι : Type*} [Field F] [Fintype ι]

/-- **Euclidean dual of an `ℓ`-quasi-GRS code**: if `C` is an `ℓ`-quasi-GRS code with respect to
`(α, v, k)` where `α` is injective and `k ≤ Fintype.card ι`, then `Submodule.euclideanDual C` is
an `ℓ`-quasi-GRS code with respect to `(α, grsDualMultiplier hα v, Fintype.card ι - k)`. -/
theorem isQuasiGRS_euclideanDual {α : ι → F} (hα : Function.Injective α) {v : ι → Fˣ}
    {k ℓ : ℕ} {C : LinearCode F ι} (hC : IsQuasiGRS α v k ℓ C) (hk : k ≤ Fintype.card ι) :
    IsQuasiGRS α (grsDualMultiplier hα v) (Fintype.card ι - k) ℓ
      (Submodule.euclideanDual C) := by
  have hadd : k + ℓ ≤ Fintype.card ι := hC.add_le_card hα hk
  have hdimC : Module.finrank F C = k := hC.finrank_eq hα hk
  obtain ⟨C₀, C₁, hsum, hC₀le, _, _, hdim₁, hinf⟩ := hC
  let G := grsCode α v k
  let Gdual := grsCode α (grsDualMultiplier hα v) (Fintype.card ι - k)
  have hGdual : Submodule.euclideanDual G = Gdual := euclideanDual_grsCode hα v hk
  let D := G ⊔ C₁
  have hCD : C ≤ D := by
    rw [hsum]
    exact sup_le (hC₀le.trans le_sup_left) le_sup_right
  have hCG_eq_D : C ⊔ G = D := by
    refine le_antisymm (sup_le hCD le_sup_left) ?_
    rw [hsum]
    exact sup_le le_sup_right (le_sup_right.trans le_sup_left)
  have hDdim : Module.finrank F D = k + ℓ := by
    have hsumD := Submodule.finrank_sup_add_finrank_inf_eq G C₁
    rw [inf_comm, hinf, finrank_bot, add_zero, finrank_grsCode hα v hk, hdim₁] at hsumD
    exact hsumD
  let C₀' : LinearCode F ι := Submodule.euclideanDual G ⊓ Submodule.euclideanDual C₁
  have hC₀'eq : C₀' = Submodule.euclideanDual D := (Submodule.euclideanDual_sup G C₁).symm
  have hC₀'le : C₀' ≤ Submodule.euclideanDual C := by
    rw [hC₀'eq]
    exact Submodule.euclideanDual_antitone hCD
  obtain ⟨C₁', hdual_sum, hC₁'C₀'⟩ := exists_submodule_isCompl_of_le hC₀'le
  have hC₀'dim : Module.finrank F C₀' + ℓ = Module.finrank F Gdual := by
    have hdualD := Submodule.finrank_add_finrank_euclideanDual D
    rw [← hC₀'eq, hDdim] at hdualD
    rw [finrank_grsCode hα _ (Nat.sub_le _ _)]
    omega
  have hC₁'dim : Module.finrank F C₁' = ℓ := by
    have hsum' := Submodule.finrank_sup_add_finrank_inf_eq C₀' C₁'
    rw [inf_comm, hC₁'C₀', finrank_bot, add_zero, ← hdual_sum] at hsum'
    have hdualC := Submodule.finrank_add_finrank_euclideanDual C
    rw [hdimC] at hdualC
    have hGdual_dim : Module.finrank F Gdual = Fintype.card ι - k :=
      finrank_grsCode hα _ (Nat.sub_le _ _)
    omega
  have hC₁'inf : C₁' ⊓ Gdual = ⊥ := by
    rw [← hGdual]
    have hC₁'le : C₁' ≤ Submodule.euclideanDual C := hdual_sum ▸ le_sup_right
    have hC₀'dual : C₀' = Submodule.euclideanDual C ⊓ Submodule.euclideanDual G := by
      rw [hC₀'eq, ← Submodule.euclideanDual_sup, hCG_eq_D]
    rw [eq_bot_iff]
    intro y ⟨hy₁, hyG⟩
    have hyC₀' : y ∈ C₀' := by
      rw [hC₀'dual]
      exact ⟨hC₁'le hy₁, hyG⟩
    exact hC₁'C₀' ▸ Submodule.mem_inf.mpr ⟨hy₁, hyC₀'⟩
  have hC₀'Gdual : C₀' ≤ Gdual := by
    rw [← hGdual]
    exact inf_le_left
  exact ⟨C₀', C₁', hdual_sum, hC₀'Gdual, hC₀'dim, inferInstance, hC₁'dim, hC₁'inf⟩

end QuasiGRSDuality

/-! ### Shortening of super-GRS codes and quasi-GRS codes -/

section QuasiGRSShortening

variable {F ι : Type*} [Field F] [Fintype ι]

/-- **Lemma `lem:short_superGRS`**: Let `D = grsCode α v k ⊔ D₁` with `D₁ ⊓ grsCode α v k = ⊥`
and `Module.finrank F D₁ = ℓ`, where `α` is injective and `k ≤ Fintype.card ι`. For any
`I : Finset ι` with `I.card ≤ k`, shortening `D` at `I` drops the dimension by `I.card`, and
`shorten D {x | x ∉ I}` splits as a direct sum of the shortened GRS code
`grsCode (fun j ↦ α j.1) (shortenGRSMultiplier hα v I) (k - I.card)` and an `ℓ`-dimensional
complement `D₁'`. -/
theorem lem_short_superGRS {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ)
    {k ℓ : ℕ} (hk : k ≤ Fintype.card ι) {D D₁ : LinearCode F ι}
    (hD : D = grsCode α v k ⊔ D₁) (hinf : D₁ ⊓ grsCode α v k = ⊥)
    (hD₁ : Module.finrank F D₁ = ℓ) {I : Finset ι} (hI : I.card ≤ k) :
    Module.finrank F (shorten D {x | x ∉ I}) = Module.finrank F D - I.card ∧
    ∃ D₁' : LinearCode F ({x | x ∉ I} : Set ι),
      shorten D {x | x ∉ I} =
        grsCode (fun j ↦ α j.1) (shortenGRSMultiplier hα v I) (k - I.card) ⊔ D₁' ∧
      Module.finrank F D₁' = ℓ ∧
      D₁' ⊓ grsCode (fun j ↦ α j.1) (shortenGRSMultiplier hα v I) (k - I.card) = ⊥ := by
  classical
  let s : Set ι := {x | x ∉ I}
  let G := grsCode α v k
  have hGD : G ≤ D := hD ▸ le_sup_left
  have hGdim : Module.finrank F G = k := finrank_grsCode hα v hk
  have hDdim : Module.finrank F D = k + ℓ := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq G D₁
    rw [inf_comm, hinf, finrank_bot, add_zero, ← hD, hGdim, hD₁] at hsum
    exact hsum
  have hGsh_dim : Module.finrank F (shorten G s) = k - I.card :=
    finrank_shorten_grsCode hα v I hk
  have hGrn := finrank_shorten_add_finrank_puncture_compl G s
  rw [hGdim, hGsh_dim] at hGrn
  have hGpunc_dim : Module.finrank F (puncture G sᶜ) = I.card := by omega
  have hcard_compl : Fintype.card ↥sᶜ = I.card := by
    rw [Fintype.card_congr
      (Equiv.subtypeEquivRight fun x ↦ by simp [s] : ↥sᶜ ≃ {x // x ∈ I}),
      Fintype.card_coe]
  have hDpunc_dim : Module.finrank F (puncture D sᶜ) = I.card := by
    have hle₁ : I.card ≤ Module.finrank F (puncture D sᶜ) := by
      rw [← hGpunc_dim]
      exact Submodule.finrank_mono (puncture_mono hGD sᶜ)
    have hle₂ : Module.finrank F (puncture D sᶜ) ≤ I.card := by
      calc
        Module.finrank F (puncture D sᶜ) ≤ Module.finrank F (↥sᶜ → F) :=
          Submodule.finrank_le _
        _ = Fintype.card ↥sᶜ := Module.finrank_fintype_fun_eq_card F
        _ = I.card := hcard_compl
    omega
  have hDrn := finrank_shorten_add_finrank_puncture_compl D s
  rw [hDpunc_dim] at hDrn
  have hDsh_dim : Module.finrank F (shorten D s) = Module.finrank F D - I.card := by omega
  have hGsh_le : shorten G s ≤ shorten D s := shorten_mono hGD s
  obtain ⟨D₁', hDsh_sum, hD₁'inf⟩ := exists_submodule_isCompl_of_le hGsh_le
  have hD₁'dim : Module.finrank F D₁' = ℓ := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq (shorten G s) D₁'
    rw [inf_comm, hD₁'inf, finrank_bot, add_zero, ← hDsh_sum, hDsh_dim, hDdim, hGsh_dim] at hsum
    omega
  have hGsh_eq : shorten G s =
      grsCode (fun j ↦ α j.1) (shortenGRSMultiplier hα v I) (k - I.card) :=
    shorten_grsCode hα v I k
  exact ⟨hDsh_dim, D₁', hGsh_eq ▸ hDsh_sum, hD₁'dim, hGsh_eq ▸ hD₁'inf⟩

/-- Sharper form of `prop:shorten_qGRS` requiring only `I.card ≤ k`: if `C` is `ℓ`-quasi-GRS
with respect to `(α, v, k)` (`α` injective, `k ≤ Fintype.card ι`) and shortening `C` at `I`
preserves the expected dimension `k - I.card`, then `shorten C {x | x ∉ I}` is `ℓ'`-quasi-GRS
for some `ℓ' ≤ ℓ`. -/
theorem isQuasiGRS_shorten_of_card_le {α : ι → F} (hα : Function.Injective α) {v : ι → Fˣ}
    {k ℓ : ℕ} (hk : k ≤ Fintype.card ι) {C : LinearCode F ι} (hC : IsQuasiGRS α v k ℓ C)
    {I : Finset ι} (hI : I.card ≤ k)
    (hdim : Module.finrank F (shorten C {x | x ∉ I}) = k - I.card) :
    ∃ ℓ' ≤ ℓ, IsQuasiGRS (fun j ↦ α j.1) (shortenGRSMultiplier hα v I)
      (k - I.card) ℓ' (shorten C {x | x ∉ I}) := by
  let s : Set ι := {x | x ∉ I}
  obtain ⟨C₀, C₁, hCsum, hC₀le, _, _, hC₁dim, hC₁inf⟩ := hC
  let G := grsCode α v k
  let D := G ⊔ C₁
  have hCD : C ≤ D := by
    rw [hCsum]
    exact sup_le (hC₀le.trans le_sup_left) le_sup_right
  have hDdim : Module.finrank F D = k + ℓ := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq G C₁
    rw [inf_comm, hC₁inf, finrank_bot, add_zero, finrank_grsCode hα v hk, hC₁dim] at hsum
    exact hsum
  obtain ⟨hDsh_dim, _, hDsh_sum, _, _⟩ :=
    lem_short_superGRS hα v hk rfl hC₁inf hC₁dim hI
  let G' := grsCode (fun j ↦ α j.1) (shortenGRSMultiplier hα v I) (k - I.card)
  have hG'eq : G' = shorten G s := (shorten_grsCode hα v I k).symm
  have hG'dim : Module.finrank F G' = k - I.card := by
    rw [hG'eq]
    exact finrank_shorten_grsCode hα v I hk
  let C_I := shorten C s
  have hC_Ile : C_I ≤ shorten D s := shorten_mono hCD s
  have hG'le : G' ≤ shorten D s := hDsh_sum ▸ le_sup_left
  let C₀' := C_I ⊓ G'
  obtain ⟨C₁', hC_Isum, hC₁'C₀'⟩ := exists_submodule_isCompl_of_le (inf_le_left : C₀' ≤ C_I)
  have hC₀'lb : k - I.card ≤ Module.finrank F C₀' + ℓ := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq C_I G'
    change Module.finrank F (C_I ⊔ G' : Submodule F (s → F)) + Module.finrank F C₀' =
        Module.finrank F C_I + Module.finrank F G' at hsum
    have hsup_le : Module.finrank F (C_I ⊔ G' : Submodule F (s → F)) ≤
        Module.finrank F (shorten D s) := Submodule.finrank_mono (sup_le hC_Ile hG'le)
    rw [hdim, hG'dim] at hsum
    dsimp only [D] at hDdim
    rw [hDsh_dim, hDdim] at hsup_le
    omega
  have hC₀'ub : Module.finrank F C₀' ≤ Module.finrank F G' := Submodule.finrank_mono inf_le_right
  rw [hG'dim] at hC₀'ub
  let ℓ' := Module.finrank F G' - Module.finrank F C₀'
  have hℓ'le : ℓ' ≤ ℓ := by
    dsimp only [ℓ']
    rw [hG'dim]
    omega
  have hC₀'add : Module.finrank F C₀' + ℓ' = Module.finrank F G' := by
    dsimp only [ℓ']
    rw [hG'dim]
    omega
  have hC₁'dim : Module.finrank F C₁' = ℓ' := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq C₀' C₁'
    rw [inf_comm, hC₁'C₀', finrank_bot, add_zero, ← hC_Isum, hdim, ← hG'dim] at hsum
    omega
  have hC₁'inf : C₁' ⊓ G' = ⊥ := by
    rw [eq_bot_iff]
    intro y ⟨hy₁, hyG'⟩
    have hyC_I : y ∈ C_I := (hC_Isum ▸ le_sup_right) hy₁
    exact hC₁'C₀' ▸ Submodule.mem_inf.mpr ⟨hy₁, ⟨hyC_I, hyG'⟩⟩
  exact ⟨ℓ', hℓ'le, C₀', C₁', hC_Isum, inf_le_right, hC₀'add, inferInstance, hC₁'dim, hC₁'inf⟩

/-- **Proposition `prop:shorten_qGRS`**: Let `C` be an `ℓ`-quasi-GRS code of dimension `k`
(`α` injective, `k ≤ Fintype.card ι`), and let `I : Finset ι` satisfy `I.card ≤ k - ℓ`.
If `Module.finrank F (shorten C {x | x ∉ I}) = k - I.card`, then `shorten C {x | x ∉ I}` is an
`ℓ'`-quasi-GRS code for some `ℓ' ≤ ℓ`. -/
theorem prop_shorten_qGRS {α : ι → F} (hα : Function.Injective α) {v : ι → Fˣ}
    {k ℓ : ℕ} (hk : k ≤ Fintype.card ι) {C : LinearCode F ι} (hC : IsQuasiGRS α v k ℓ C)
    {I : Finset ι} (hI : I.card ≤ k - ℓ)
    (hdim : Module.finrank F (shorten C {x | x ∉ I}) = k - I.card) :
    ∃ ℓ' ≤ ℓ, IsQuasiGRS (fun j ↦ α j.1) (shortenGRSMultiplier hα v I)
      (k - I.card) ℓ' (shorten C {x | x ∉ I}) :=
  isQuasiGRS_shorten_of_card_le hα hk hC (hI.trans (Nat.sub_le k ℓ)) hdim

end QuasiGRSShortening

/-! ### Joint non-vacuity checks over `ZMod 13` and `ZMod 5` -/

section ConcreteWitnesses

local instance instFactPrimeThirteen : Fact (Nat.Prime 13) :=
  ⟨by decide⟩

local instance instFactPrimeFive : Fact (Nat.Prime 5) :=
  ⟨Nat.prime_five⟩

/-- Order-`6` subgroup `{1, 3, 4, 9, 10, 12}` of nonzero squares in `ZMod 13`, reproducing
`CodingTheory.zmod13Squares` transparently for decidable evaluation in concrete witnesses. -/
def zmod13SquaresSet : Finset (ZMod 13) := {1, 3, 4, 9, 10, 12}

/-- Defining element list of `zmod13SquaresSet`. -/
theorem zmod13SquaresSet_def :
    zmod13SquaresSet = ({1, 3, 4, 9, 10, 12} : Finset (ZMod 13)) := (rfl)

/-- `1` belongs to `zmod13SquaresSet`. -/
theorem one_mem_zmod13SquaresSet : (1 : ZMod 13) ∈ zmod13SquaresSet := by decide

private theorem card_zmod13SquaresSet : zmod13SquaresSet.card = 6 := by decide

/-- Joint non-vacuity check: the `[6, 3, 4]_{13}` `1`-TGRS code on `zmod13SquaresSet`
(with `η = 2`, matching `trsCode_zmod13_eta_two`) is a `1`-quasi-GRS code of dimension `3` over
`ZMod 13`. -/
theorem isQuasiGRS_trsCode_zmod13_eta_two :
    IsQuasiGRS (Subtype.val : zmod13SquaresSet → ZMod 13) 1 3 1
      (trsCode (Subtype.val : zmod13SquaresSet → ZMod 13)
        (![0] : Fin 1 → Fin 3) (![1] : Fin 1 → ℕ) (![2] : Fin 1 → ZMod 13)) := by
  have hcard : Fintype.card zmod13SquaresSet = 6 := by
    rw [Fintype.card_coe]; exact card_zmod13SquaresSet
  rw [trsCode_def]
  exact isQuasiGRS_tgrsCode_of_injective (F := ZMod 13)
    (Subtype.val_injective : Function.Injective (Subtype.val : zmod13SquaresSet → ZMod 13))
    (1 : zmod13SquaresSet → (ZMod 13)ˣ) (k := 3) (by omega)
    (h := (![0] : Fin 1 → Fin 3)) (fun _ _ _ ↦ Subsingleton.elim _ _)
    (t := (![1] : Fin 1 → ℕ)) (fun _ _ _ ↦ Subsingleton.elim _ _)
    (fun r ↦ by fin_cases r; simp)
    (fun r ↦ by fin_cases r; simp [hcard])
    (η := (![2] : Fin 1 → ZMod 13)) (fun r ↦ by fin_cases r; decide)

/-- The Euclidean dual of the `[6, 3, 4]_{13}` `1`-TGRS code on `zmod13SquaresSet` is a
`1`-quasi-GRS code of dimension `3` over `ZMod 13`. -/
theorem isQuasiGRS_euclideanDual_trsCode_zmod13_eta_two :
    IsQuasiGRS (Subtype.val : zmod13SquaresSet → ZMod 13)
      (grsDualMultiplier Subtype.val_injective 1) 3 1
      (Submodule.euclideanDual
        (trsCode (Subtype.val : zmod13SquaresSet → ZMod 13)
          (![0] : Fin 1 → Fin 3) (![1] : Fin 1 → ℕ) (![2] : Fin 1 → ZMod 13))) := by
  have hcard : Fintype.card zmod13SquaresSet = 6 := by
    rw [Fintype.card_coe]; exact card_zmod13SquaresSet
  have hdual := isQuasiGRS_euclideanDual Subtype.val_injective
    isQuasiGRS_trsCode_zmod13_eta_two (by omega)
  rwa [hcard] at hdual

/-- Shortening the `[6, 3, 4]_{13}` `1`-TGRS code on `zmod13SquaresSet` at the single coordinate
`1` has dimension `2 = 3 - 1` and is `ℓ'`-quasi-GRS for some `ℓ' ≤ 1`. -/
theorem isQuasiGRS_shorten_trsCode_zmod13_eta_two :
    let I : Finset zmod13SquaresSet := {⟨1, one_mem_zmod13SquaresSet⟩}
    Module.finrank (ZMod 13)
      (shorten
        (trsCode (Subtype.val : zmod13SquaresSet → ZMod 13)
          (![0] : Fin 1 → Fin 3) (![1] : Fin 1 → ℕ) (![2] : Fin 1 → ZMod 13))
        {x | x ∉ I}) = 2 ∧
    ∃ ℓ' ≤ 1,
      IsQuasiGRS (fun j : ({x | x ∉ I} : Set zmod13SquaresSet) ↦ (j.1 : ZMod 13))
        (shortenGRSMultiplier Subtype.val_injective 1 I) 2 ℓ'
        (shorten
          (trsCode (Subtype.val : zmod13SquaresSet → ZMod 13)
            (![0] : Fin 1 → Fin 3) (![1] : Fin 1 → ℕ) (![2] : Fin 1 → ZMod 13))
          {x | x ∉ I}) := by
  classical
  let i₁ : zmod13SquaresSet := ⟨1, one_mem_zmod13SquaresSet⟩
  let I : Finset zmod13SquaresSet := {i₁}
  let s : Set zmod13SquaresSet := {x | x ∉ I}
  let C := trsCode (Subtype.val : zmod13SquaresSet → ZMod 13)
    (![0] : Fin 1 → Fin 3) (![1] : Fin 1 → ℕ) (![2] : Fin 1 → ZMod 13)
  have hcard : Fintype.card zmod13SquaresSet = 6 := by
    rw [Fintype.card_coe]; exact card_zmod13SquaresSet
  have hCdim : Module.finrank (ZMod 13) C = 3 :=
    isQuasiGRS_trsCode_zmod13_eta_two.finrank_eq Subtype.val_injective (by omega)
  have hex : ∃ x ∈ C, x i₁ ≠ 0 := by
    refine ⟨grsFullEvalLinearMap Subtype.val 1 (tgrsTwistedPoly ![0] ![1] ![2] ![0, 1, 0]),
      ?_, ?_⟩
    · dsimp only [C]
      rw [trsCode_def, mem_tgrsCode]
      exact ⟨![0, 1, 0], rfl⟩
    · simp only [i₁, grsFullEvalLinearMap_apply, Pi.one_apply, Units.val_one, one_mul,
        eval_tgrsTwistedPoly, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, zero_mul, zero_add]
      decide
  have hIcard : I.card = 1 := Finset.card_singleton i₁
  have hcard_compl : Fintype.card ↥sᶜ = 1 := by
    rw [Fintype.card_congr
      (Equiv.subtypeEquivRight fun x ↦ by simp [s] : ↥sᶜ ≃ {x // x ∈ I}),
      Fintype.card_coe, hIcard]
  have hpunc_ne : puncture C sᶜ ≠ ⊥ := by
    obtain ⟨x, hxC, hxi⟩ := hex
    intro hbot
    have hi_mem : i₁ ∈ sᶜ := by simp [s, I]
    have hmem : (fun j : ↥sᶜ ↦ x j.1) ∈ puncture C sᶜ := mem_puncture.mpr ⟨x, hxC, fun _ ↦ rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact hxi (congrFun hmem ⟨i₁, hi_mem⟩)
  have hpunc_pos : 0 < Module.finrank (ZMod 13) (puncture C sᶜ) :=
    Nat.pos_of_ne_zero fun h0 ↦ hpunc_ne (Submodule.finrank_eq_zero.mp h0)
  have hpunc_le : Module.finrank (ZMod 13) (puncture C sᶜ) ≤ 1 := by
    calc
      Module.finrank (ZMod 13) (puncture C sᶜ) ≤ Module.finrank (ZMod 13) (↥sᶜ → ZMod 13) :=
        Submodule.finrank_le _
      _ = Fintype.card ↥sᶜ := Module.finrank_fintype_fun_eq_card (ZMod 13)
      _ = 1 := hcard_compl
  have hrn := finrank_shorten_add_finrank_puncture_compl C s
  have hsh_dim : Module.finrank (ZMod 13) (shorten C s) = 2 := by omega
  have hq := prop_shorten_qGRS Subtype.val_injective (by omega)
    isQuasiGRS_trsCode_zmod13_eta_two (I := I) (by omega) (by rw [hIcard]; exact hsh_dim)
  rw [hIcard] at hq
  exact ⟨hsh_dim, hq⟩

/-- Evaluation locus `{0, 1, 2, 3}` inside `ZMod 5` for the strict twist-drop witness. -/
def zmod5Loc : Fin 4 → ZMod 5 := fun i ↦ (i : ZMod 5)

private theorem zmod5Loc_apply (i : Fin 4) : zmod5Loc i = (i : ZMod 5) := (rfl)

/-- `zmod5Loc` is injective. -/
theorem zmod5Loc_injective : Function.Injective zmod5Loc := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> revert hij <;> decide

/-- Strict twist-drop witness for `prop:shorten_qGRS`: shortening a `[4, 3]` `1`-TGRS code over
`ZMod 5` at `{0, 1}` reduces the twist parameter from `ℓ = 1` strictly down to `ℓ' = 0`. -/
theorem exists_shorten_twist_drop_zmod5 :
    let C := trsCode zmod5Loc (![0] : Fin 1 → Fin 3) (![1] : Fin 1 → ℕ) (![1] : Fin 1 → ZMod 5)
    let I : Finset (Fin 4) := {0, 1}
    IsQuasiGRS zmod5Loc 1 3 1 C ∧
    Module.finrank (ZMod 5) (shorten C {x | x ∉ I}) = 1 ∧
    IsQuasiGRS (fun j : ({x | x ∉ I} : Set (Fin 4)) ↦ zmod5Loc j.1)
      (shortenGRSMultiplier zmod5Loc_injective 1 I) 1 0 (shorten C {x | x ∉ I}) := by
  classical
  let C := trsCode zmod5Loc (![0] : Fin 1 → Fin 3) (![1] : Fin 1 → ℕ) (![1] : Fin 1 → ZMod 5)
  let I : Finset (Fin 4) := {0, 1}
  have hC : IsQuasiGRS zmod5Loc 1 3 1 C := by
    dsimp only [C]
    rw [trsCode_def]
    exact isQuasiGRS_tgrsCode_of_injective (F := ZMod 5)
      zmod5Loc_injective (1 : Fin 4 → (ZMod 5)ˣ) (k := 3) (by simp)
      (h := (![0] : Fin 1 → Fin 3)) (fun _ _ _ ↦ Subsingleton.elim _ _)
      (t := (![1] : Fin 1 → ℕ)) (fun _ _ _ ↦ Subsingleton.elim _ _)
      (fun r ↦ by fin_cases r; simp)
      (fun r ↦ by fin_cases r; simp)
      (η := (![1] : Fin 1 → ZMod 5)) (fun r ↦ by fin_cases r; decide)
  have hsh_eq : shorten C {x | x ∉ I} =
      grsCode (fun j : ({x | x ∉ I} : Set (Fin 4)) ↦ zmod5Loc j.1)
        (shortenGRSMultiplier zmod5Loc_injective 1 I) 1 := by
    ext y
    dsimp only [C]
    rw [trsCode_def, tgrsCode_def, mem_shorten_map_grsFullEvalLinearMap_iff zmod5Loc_injective,
      grsCode_eq_map_degreeLT, Submodule.mem_map]
    constructor
    · rintro ⟨g, hgP, rfl⟩
      obtain ⟨f, hfg⟩ := mem_tgrsPolySubspace.mp hgP
      have hvan0 : (vanishingPoly zmod5Loc I * g).eval (zmod5Loc 0) = 0 := by
        rw [Polynomial.eval_mul,
          (eval_vanishingPoly_eq_zero_iff zmod5Loc_injective I 0).mpr (by simp [I]), zero_mul]
      have hf0 : f 0 = 0 := by
        have hev0 :
            (tgrsTwistedPoly (![0] : Fin 1 → Fin 3) ![1] ![1] f).eval (zmod5Loc 0) = f 0 := by
          rw [eval_tgrsTwistedPoly]
          simp [zmod5Loc_apply, Fin.sum_univ_three]
        rw [← hev0, hfg, hvan0]
      have hdeg3 : tgrsTwistedPoly (![0] : Fin 1 → Fin 3) ![1] ![1] f ∈
          Polynomial.degreeLT (ZMod 5) 3 := by
        rw [tgrsTwistedPoly_apply]
        refine Submodule.add_mem _ (Submodule.sum_mem _ fun j _ ↦ ?_) ?_
        · rw [Polynomial.mem_degreeLT]
          exact (Polynomial.degree_monomial_le _ _).trans_lt (Nat.cast_lt.mpr j.isLt)
        · rw [Fin.sum_univ_one]
          simp [hf0]
      have hgdeg : g ∈ Polynomial.degreeLT (ZMod 5) 1 := by
        rw [hfg] at hdeg3
        have hIcard : I.card = 2 := by decide
        have hmul := (vanishingPoly_mul_mem_degreeLT_iff zmod5Loc I 3 g).mp hdeg3
        rwa [hIcard] at hmul
      exact ⟨g, hgdeg, rfl⟩
    · rintro ⟨g, hgdeg, rfl⟩
      refine ⟨g, ?_, rfl⟩
      have hIcard : I.card = 2 := by decide
      have hvmem : vanishingPoly zmod5Loc I * g ∈ Polynomial.degreeLT (ZMod 5) 3 := by
        rw [vanishingPoly_mul_mem_degreeLT_iff, hIcard]
        exact hgdeg
      have hvan0 : (vanishingPoly zmod5Loc I * g).coeff 0 = 0 := by
        rw [Polynomial.coeff_zero_eq_eval_zero]
        have hα0 : (0 : ZMod 5) = zmod5Loc 0 := by
          rw [zmod5Loc_apply, Fin.val_zero, Nat.cast_zero]
        have hev : (vanishingPoly zmod5Loc I * g).eval (zmod5Loc 0) = 0 := by
          rw [Polynomial.eval_mul,
            (eval_vanishingPoly_eq_zero_iff zmod5Loc_injective I 0).mpr (by simp [I]), zero_mul]
        rwa [hα0]
      refine mem_tgrsPolySubspace_of_degreeLT_of_coeff_zero ![1] ![1] hvmem fun r ↦ ?_
      fin_cases r
      exact hvan0
  have hsh_dim : Module.finrank (ZMod 5) (shorten C {x | x ∉ I}) = 1 := by
    rw [hsh_eq]
    refine finrank_grsCode (fun a b hab ↦ Subtype.ext (zmod5Loc_injective hab)) _ ?_
    have hne : Nonempty ({x | x ∉ I} : Set (Fin 4)) := ⟨⟨2, by simp [I]⟩⟩
    exact Nat.succ_le_of_lt Fintype.card_pos
  refine ⟨hC, hsh_dim, ?_⟩
  rw [hsh_eq]
  exact isQuasiGRS_grsCode _ _ 1

end ConcreteWitnesses

end Papers.arxiv_2412_15160
