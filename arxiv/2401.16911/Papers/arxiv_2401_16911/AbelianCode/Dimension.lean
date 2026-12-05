module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   José Joaquín Bernal, "Generalized Reed-Muller codes: A new construction of information sets",
   arXiv:2401.16911 (v1), https://arxiv.org/abs/2401.16911. Original paper copyright (c) 2024
   José Joaquín Bernal, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2401_16911.AbelianCode.Basic

/-!
# Abelian Code Dimension, Defining-Set Recovery, and Representative Sets

Continuation of Section II (`\label{preliminaries}`) of José Joaquín Bernal,
*"Generalized Reed-Muller codes: A new construction of information sets"* (`arXiv:2401.16911v1`):
exact dimension and defining-set determination for two-dimensional abelian codes
(`finrank_abelianCodeOfDefiningSet`, `abelianDefiningSet_abelianCodeOfDefiningSet`), uniqueness
of defining sets (`main.tex` lines 147 and 163), $q$-orbit and $q$-cyclotomic coset
representatives (`IsQOrbitRepresentatives`, `IsCyclotomicCosetRepresentatives`), restricted
representatives (`IsRestrictedRepresentatives`, Definition 5 `\label{restricted representatives}`),
and check-position sets (`IsCheckPositions`, Definition 6).

## Main declarations

* `Papers.«arxiv-2401.16911».finrank_abelianCodeOfDefiningSet`,
  `Papers.«arxiv-2401.16911».abelianDefiningSet_abelianCodeOfDefiningSet`,
  `Papers.«arxiv-2401.16911».abelianCodeOfDefiningSet_injOn`.
* `Papers.«arxiv-2401.16911».IsQOrbitRepresentatives`,
  `Papers.«arxiv-2401.16911».IsCyclotomicCosetRepresentatives`,
  `Papers.«arxiv-2401.16911».exists_isCyclotomicCosetRepresentatives`,
  `Papers.«arxiv-2401.16911».IsRestrictedRepresentatives`.
* `Papers.«arxiv-2401.16911».IsCheckPositions`,
  `Papers.«arxiv-2401.16911».IsCheckPositions.ncard_add_finrank`,
  `Papers.«arxiv-2401.16911».isCheckPositions_reindex_iff`.

## Source correspondence

* `main.tex`: lines 147, 163, Definition 5
  (`\label{restricted representatives}`, lines 167–169), and Definition 6 (lines 173–177).
-/

public section

namespace Papers.arxiv_2401_16911

open Finset

/-! ### 1. Exact dimension and defining-set recovery for 2D abelian codes -/

section AbelianDimension

variable {F E : Type*} {q r₁ r₂ : ℕ}

private lemma pow_val_add_zmod {m : ℕ} [CommMonoid E] [NeZero m] {β : E} (hβ : β ^ m = 1)
    (x y : ZMod m) : β ^ x.val * β ^ y.val = β ^ (x + y).val := by
  rw [← pow_add, ← Nat.div_add_mod (x.val + y.val) m, ← ZMod.val_add, pow_add, pow_mul, hβ,
    one_pow, one_mul]

private lemma sum_pow_mul_val_eq_ite_abelian [Field E] {m : ℕ} [NeZero m] {β : E}
    (hβ : IsPrimitiveRoot β m) (d : ZMod m) :
    (∑ t : ZMod m, β ^ (d * t).val) = if d = 0 then (m : E) else 0 := by
  split_ifs with hd
  · subst hd; simp [ZMod.card]
  · have hshift : β ^ d.val * (∑ t : ZMod m, β ^ (d * t).val) =
        ∑ t : ZMod m, β ^ (d * t).val := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod m)) _ _ fun t ↦ ?_
      change β ^ d.val * β ^ (d * t).val = β ^ (d * (t + 1)).val
      rw [pow_val_add_zmod hβ.pow_eq_one]
      congr 2; ring
    have hne1 : β ^ d.val ≠ 1 :=
      hβ.pow_ne_one_of_pos_of_lt (ZMod.val_pos.mpr hd).ne' d.val_lt
    have hmul0 : (β ^ d.val - 1) * (∑ t : ZMod m, β ^ (d * t).val) = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hne1)

private lemma natCast_mul_ne_zero_of_coprime [Field F] [Fintype F] [Field E] [Algebra F E]
    (h₁ : Nat.Coprime (Fintype.card F) r₁) (h₂ : Nat.Coprime (Fintype.card F) r₂) :
    ((r₁ * r₂ : ℕ) : E) ≠ 0 := by
  have hr₁ : (r₁ : E) ≠ 0 := by
    have := natCast_ne_zero_of_coprime_card h₁
    rwa [← map_natCast (algebraMap F E), ne_eq, map_eq_zero]
  have hr₂ : (r₂ : E) ≠ 0 := by
    have := natCast_ne_zero_of_coprime_card h₂
    rwa [← map_natCast (algebraMap F E), ne_eq, map_eq_zero]
  rw [Nat.cast_mul]
  exact mul_ne_zero hr₁ hr₂

private lemma pow_val_neg_mul_pow_val_eq [CommMonoid E] {m : ℕ} [NeZero m] {β : E}
    (hβ : β ^ m = 1) (x y z : ZMod m) :
    (β ^ (-x).val) ^ z.val * (β ^ y.val) ^ z.val = β ^ ((y - x) * z).val := by
  rw [pow_val_pow_eq_pow_val_mul_natCast hβ (-x) z.val,
    pow_val_pow_eq_pow_val_mul_natCast hβ y z.val, ZMod.natCast_zmod_val,
    pow_val_add_zmod hβ]
  congr 2; ring

private lemma sum_prod_fourier_kernel [Field E] [NeZero r₁] [NeZero r₂] {β₁ β₂ : E}
    (hβ₁ : IsPrimitiveRoot β₁ r₁) (hβ₂ : IsPrimitiveRoot β₂ r₂)
    (a b : ZMod r₁ × ZMod r₂) :
    (∑ i : ZMod r₁ × ZMod r₂,
      (β₁ ^ (-b.1).val) ^ i.1.val * (β₂ ^ (-b.2).val) ^ i.2.val *
        ((β₁ ^ a.1.val) ^ i.1.val * (β₂ ^ a.2.val) ^ i.2.val)) =
      if b = a then ((r₁ * r₂ : ℕ) : E) else 0 := by
  have hterm : ∀ i : ZMod r₁ × ZMod r₂,
      (β₁ ^ (-b.1).val) ^ i.1.val * (β₂ ^ (-b.2).val) ^ i.2.val *
        ((β₁ ^ a.1.val) ^ i.1.val * (β₂ ^ a.2.val) ^ i.2.val) =
      β₁ ^ ((a.1 - b.1) * i.1).val * β₂ ^ ((a.2 - b.2) * i.2).val := fun i ↦ by
    calc (β₁ ^ (-b.1).val) ^ i.1.val * (β₂ ^ (-b.2).val) ^ i.2.val *
          ((β₁ ^ a.1.val) ^ i.1.val * (β₂ ^ a.2.val) ^ i.2.val) =
        ((β₁ ^ (-b.1).val) ^ i.1.val * (β₁ ^ a.1.val) ^ i.1.val) *
          ((β₂ ^ (-b.2).val) ^ i.2.val * (β₂ ^ a.2.val) ^ i.2.val) := by ring
      _ = β₁ ^ ((a.1 - b.1) * i.1).val * β₂ ^ ((a.2 - b.2) * i.2).val := by
        rw [pow_val_neg_mul_pow_val_eq hβ₁.pow_eq_one,
          pow_val_neg_mul_pow_val_eq hβ₂.pow_eq_one]
  simp_rw [hterm, Fintype.sum_prod_type]
  have hfac : (∑ x : ZMod r₁, ∑ y : ZMod r₂,
        β₁ ^ ((a.1 - b.1) * x).val * β₂ ^ ((a.2 - b.2) * y).val) =
      (∑ x : ZMod r₁, β₁ ^ ((a.1 - b.1) * x).val) *
        (∑ y : ZMod r₂, β₂ ^ ((a.2 - b.2) * y).val) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hfac, sum_pow_mul_val_eq_ite_abelian hβ₁, sum_pow_mul_val_eq_ite_abelian hβ₂]
  by_cases h1 : a.1 - b.1 = 0 <;> by_cases h2 : a.2 - b.2 = 0
  · have hba : b = a := Prod.ext (sub_eq_zero.mp h1).symm (sub_eq_zero.mp h2).symm
    rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left hba, Nat.cast_mul]
  · have hba : b ≠ a := fun h ↦ h2 (by rw [h, sub_self])
    rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right hba, mul_zero]
  · have hba : b ≠ a := fun h ↦ h1 (by rw [h, sub_self])
    rw [ite_eq_right h1, ite_eq_right hba, zero_mul]
  · have hba : b ≠ a := fun h ↦ h1 (by rw [h, sub_self])
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right hba, zero_mul]

private noncomputable def abelianEvalLinearEquivE [Field F] [Fintype F] [Field E] [Algebra F E]
    [NeZero r₁] [NeZero r₂] (h₁ : Nat.Coprime (Fintype.card F) r₁)
    (h₂ : Nat.Coprime (Fintype.card F) r₂) {β₁ β₂ : E} (hβ₁ : IsPrimitiveRoot β₁ r₁)
    (hβ₂ : IsPrimitiveRoot β₂ r₂) :
    (ZMod r₁ × ZMod r₂ → E) ≃ₗ[E] (ZMod r₁ × ZMod r₂ → E) :=
  let fwd : (ZMod r₁ × ZMod r₂ → E) →ₗ[E] (ZMod r₁ × ZMod r₂ → E) :=
    { toFun := fun w a ↦ ∑ i : ZMod r₁ × ZMod r₂,
        w i * (β₁ ^ a.1.val) ^ i.1.val * (β₂ ^ a.2.val) ^ i.2.val
      map_add' := fun w₁ w₂ ↦ by ext a; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c w ↦ by
        ext a; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; ring }
  let inv : (ZMod r₁ × ZMod r₂ → E) →ₗ[E] (ZMod r₁ × ZMod r₂ → E) :=
    { toFun := fun u i ↦ ((r₁ * r₂ : ℕ) : E)⁻¹ * ∑ a : ZMod r₁ × ZMod r₂,
        u a * (β₁ ^ (-a.1).val) ^ i.1.val * (β₂ ^ (-a.2).val) ^ i.2.val
      map_add' := fun u₁ u₂ ↦ by
        ext i; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
      map_smul' := fun c u ↦ by
        ext i
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_; ring }
  have hr₁₂E : ((r₁ * r₂ : ℕ) : E) ≠ 0 := natCast_mul_ne_zero_of_coprime (F := F) h₁ h₂
  LinearEquiv.ofLinearMap fwd inv
    (LinearMap.ext fun u ↦ funext fun a ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk,
        fwd, inv]
      have hswap : (∑ i : ZMod r₁ × ZMod r₂,
          (((r₁ * r₂ : ℕ) : E)⁻¹ * ∑ b : ZMod r₁ × ZMod r₂,
            u b * (β₁ ^ (-b.1).val) ^ i.1.val * (β₂ ^ (-b.2).val) ^ i.2.val) *
              (β₁ ^ a.1.val) ^ i.1.val * (β₂ ^ a.2.val) ^ i.2.val) =
          ((r₁ * r₂ : ℕ) : E)⁻¹ * ∑ b : ZMod r₁ × ZMod r₂, u b *
            ∑ i : ZMod r₁ × ZMod r₂,
              (β₁ ^ (-b.1).val) ^ i.1.val * (β₂ ^ (-b.2).val) ^ i.2.val *
                ((β₁ ^ a.1.val) ^ i.1.val * (β₂ ^ a.2.val) ^ i.2.val) := by
        simp_rw [mul_assoc (((r₁ * r₂ : ℕ) : E)⁻¹), ← Finset.mul_sum, Finset.sum_mul]
        congr 1; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ ?_; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
      rw [hswap]
      simp_rw [sum_prod_fourier_kernel hβ₁ hβ₂]
      rw [Finset.sum_eq_single a (fun b _ hba ↦ by rw [ite_eq_right hba, mul_zero])
        (fun ha ↦ absurd (Finset.mem_univ a) ha), ite_eq_left rfl, mul_left_comm,
        inv_mul_cancel₀ hr₁₂E, mul_one])
    (LinearMap.ext fun w ↦ funext fun i ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk,
        fwd, inv]
      have hswap : ((r₁ * r₂ : ℕ) : E)⁻¹ * (∑ a : ZMod r₁ × ZMod r₂,
          (∑ j : ZMod r₁ × ZMod r₂, w j * (β₁ ^ a.1.val) ^ j.1.val * (β₂ ^ a.2.val) ^ j.2.val) *
            (β₁ ^ (-a.1).val) ^ i.1.val * (β₂ ^ (-a.2).val) ^ i.2.val) =
          ((r₁ * r₂ : ℕ) : E)⁻¹ * ∑ j : ZMod r₁ × ZMod r₂, w j *
            ∑ a : ZMod r₁ × ZMod r₂,
              (β₁ ^ (-i.1).val) ^ a.1.val * (β₂ ^ (-i.2).val) ^ a.2.val *
                ((β₁ ^ j.1.val) ^ a.1.val * (β₂ ^ j.2.val) ^ a.2.val) := by
        congr 1; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have h1 : (β₁ ^ a.1.val) ^ j.1.val = (β₁ ^ j.1.val) ^ a.1.val := by
          rw [← pow_mul, ← pow_mul, mul_comm]
        have h2 : (β₂ ^ a.2.val) ^ j.2.val = (β₂ ^ j.2.val) ^ a.2.val := by
          rw [← pow_mul, ← pow_mul, mul_comm]
        have h3 : (β₁ ^ (-a.1).val) ^ i.1.val = (β₁ ^ (-i.1).val) ^ a.1.val := by
          rw [pow_val_pow_eq_pow_val_mul_natCast hβ₁.pow_eq_one,
            pow_val_pow_eq_pow_val_mul_natCast hβ₁.pow_eq_one, ZMod.natCast_zmod_val,
            ZMod.natCast_zmod_val]
          congr 2; ring
        have h4 : (β₂ ^ (-a.2).val) ^ i.2.val = (β₂ ^ (-i.2).val) ^ a.2.val := by
          rw [pow_val_pow_eq_pow_val_mul_natCast hβ₂.pow_eq_one,
            pow_val_pow_eq_pow_val_mul_natCast hβ₂.pow_eq_one, ZMod.natCast_zmod_val,
            ZMod.natCast_zmod_val]
          congr 2; ring
        rw [h1, h2, h3, h4]; ring
      rw [hswap]
      simp_rw [sum_prod_fourier_kernel hβ₁ hβ₂]
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [ite_eq_right hji.symm, mul_zero])
        (fun hi ↦ absurd (Finset.mem_univ i) hi), ite_eq_left rfl, mul_left_comm,
        inv_mul_cancel₀ hr₁₂E, mul_one])

/-- Upper dimension bound for a two-dimensional abelian code
`abelianCodeOfDefiningSet F β₁ β₂ D`: $\dim_F \mathcal{C} \le r_1 r_2 - |D|$. -/
theorem finrank_abelianCodeOfDefiningSet_le [Field F] [Fintype F] [Field E] [Algebra F E]
    [NeZero r₁] [NeZero r₂] (hq₁ : Nat.Coprime (Fintype.card F) r₁)
    (hq₂ : Nat.Coprime (Fintype.card F) r₂) {β₁ β₂ : E}
    (hβ₁ : IsPrimitiveRoot β₁ r₁) (hβ₂ : IsPrimitiveRoot β₂ r₂)
    (D : Finset (ZMod r₁ × ZMod r₂)) :
    Module.finrank F (abelianCodeOfDefiningSet F β₁ β₂ D) ≤ r₁ * r₂ - D.card := by
  classical
  let C := abelianCodeOfDefiningSet F β₁ β₂ D
  let Φ := abelianEvalLinearEquivE (F := F) hq₁ hq₂ hβ₁ hβ₂
  let L : (ZMod r₁ × ZMod r₂ → E) →ₗ[E] (D → E) :=
    (LinearMap.funLeft E E (Subtype.val : D → ZMod r₁ × ZMod r₂)).comp Φ.toLinearMap
  let W := LinearMap.ker L
  let resW : W →ₗ[E] ((Dᶜ : Finset (ZMod r₁ × ZMod r₂)) → E) :=
    ((LinearMap.funLeft E E (Subtype.val : (Dᶜ : Finset _) → ZMod r₁ × ZMod r₂)).comp
      Φ.toLinearMap).domRestrict W
  have hinjW : Function.Injective resW := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw
    ext x
    have hΦw : Φ w.1 = 0 := by
      ext a
      by_cases ha : a ∈ D
      · exact congrFun w.2 ⟨a, ha⟩
      · exact congrFun hw ⟨a, Finset.mem_compl.mpr ha⟩
    exact congrFun (Φ.injective (hΦw.trans (map_zero Φ).symm)) x
  have hfinW : Module.finrank E W ≤ r₁ * r₂ - D.card := by
    have hle := LinearMap.finrank_le_finrank_of_injective hinjW
    rw [Module.finrank_pi, Fintype.card_coe, Finset.card_compl, Fintype.card_prod, ZMod.card,
      ZMod.card] at hle
    exact hle
  let b := Module.finBasis F C
  let ιMap : C → W := fun P ↦ ⟨fun i ↦ algebraMap F E ((P : ZMod r₁ × ZMod r₂ → F) i), by
    rw [LinearMap.mem_ker]; ext ⟨a, ha⟩
    dsimp only [L, Φ, abelianEvalLinearEquivE, LinearMap.funLeft_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap]
    change ∑ i : ZMod r₁ × ZMod r₂,
        algebraMap F E ((P : ZMod r₁ × ZMod r₂ → F) i) * (β₁ ^ a.1.val) ^ i.1.val *
          (β₂ ^ a.2.val) ^ i.2.val = 0
    have hP := (mem_abelianCodeOfDefiningSet_iff.mp P.2) a ha
    rw [evalAbelianWord_def] at hP
    exact hP⟩
  let f : (Fin (Module.finrank F C) → F) →ₗ[F] (ZMod r₁ × ZMod r₂ → F) :=
    Fintype.linearCombination F (fun k ↦ ((b k : C) : ZMod r₁ × ZMod r₂ → F))
  have hker : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    exact fun x y hxy ↦ (linearIndependent_iff_injective_fintypeLinearCombination.mp
      ((Submodule.coe_subtype C).symm ▸ (b.linearIndependent.map' C.subtype
        (Submodule.ker_subtype C)))) hxy
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective f hker
  have hliE : LinearIndependent E (fun k ↦ ιMap (b k)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k₀
    have heval_i : ∀ i : ZMod r₁ × ZMod r₂,
        ∑ k, c k * algebraMap F E (((b k : C) : ZMod r₁ × ZMod r₂ → F) i) = 0 := fun i ↦ by
      have hi := congrArg (fun w : W ↦ w.1 i) hc
      simpa [ιMap, Finset.sum_apply, mul_comm] using hi
    have hkill : ∑ i : ZMod r₁ × ZMod r₂,
        algebraMap F E (g (Pi.single i 1) k₀) *
          (∑ k, c k * algebraMap F E (((b k : C) : ZMod r₁ × ZMod r₂ → F) i)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [heval_i i, mul_zero]
    have hdelta : ∀ k, (∑ i : ZMod r₁ × ZMod r₂,
        ((b k : C) : ZMod r₁ × ZMod r₂ → F) i * g (Pi.single i 1) k₀) =
          if k = k₀ then 1 else 0 := fun k ↦ by
      have hvec : (∑ i : ZMod r₁ × ZMod r₂,
          (((b k : C) : ZMod r₁ × ZMod r₂ → F) i) • Pi.single i (1 : F)) =
            f (Pi.single k (1 : F)) := by
        ext j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, f,
          Fintype.linearCombination_apply]
        rw [Fintype.sum_eq_single j (fun x hxj ↦ by rw [Pi.single_eq_of_ne hxj.symm, mul_zero]),
          Fintype.sum_eq_single k (fun x hxk ↦ by rw [Pi.single_eq_of_ne hxk, zero_mul])]
        simp
      have hgf := congrArg (fun u ↦ g u k₀) hvec
      rw [map_sum] at hgf
      simp_rw [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hgf
      have hid : g (f (Pi.single k (1 : F))) k₀ = (Pi.single (M := fun _ ↦ F) k 1) k₀ := by
        simpa using congrFun (LinearMap.congr_fun hg (Pi.single k (1 : F))) k₀
      rw [hgf, hid, Pi.single_apply]
      by_cases hk : k = k₀
      · subst hk; simp
      · simp [hk, Ne.symm hk]
    have hrearr : ∑ k, c k * algebraMap F E
        (∑ i : ZMod r₁ × ZMod r₂,
          ((b k : C) : ZMod r₁ × ZMod r₂ → F) i * g (Pi.single i 1) k₀) = 0 := by
      rw [← hkill]; simp_rw [Finset.mul_sum, map_sum, map_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    simp_rw [hdelta] at hrearr
    simpa using hrearr
  have hcard : Module.finrank F C ≤ r₁ * r₂ - D.card :=
    ((hliE.fintype_card_le_finrank).trans hfinW).trans' (by simp)
  exact hcard

private lemma exists_fourier_idempotent_word_abelian [Field F] [Fintype F] [Field E] [Algebra F E]
    [NeZero r₁] [NeZero r₂] (hq₁ : Nat.Coprime (Fintype.card F) r₁)
    (hq₂ : Nat.Coprime (Fintype.card F) r₂) {β₁ β₂ : E} (hβ₁ : IsPrimitiveRoot β₁ r₁)
    (hβ₂ : IsPrimitiveRoot β₂ r₂) (S : Finset (ZMod r₁ × ZMod r₂))
    (hS : IsQOrbitClosed (Fintype.card F) r₁ r₂ S) :
    ∃ d : ZMod r₁ × ZMod r₂ → F,
      ∀ z : ZMod r₁ × ZMod r₂, evalAbelianWord (β₁ ^ z.1.val) (β₂ ^ z.2.val) d =
        if z ∈ S then 1 else 0 := by
  classical
  let q := Fintype.card F
  have hr₁₂E : ((r₁ * r₂ : ℕ) : E) ≠ 0 := natCast_mul_ne_zero_of_coprime (F := F) hq₁ hq₂
  let dE : ZMod r₁ × ZMod r₂ → E := fun i ↦ ((r₁ * r₂ : ℕ) : E)⁻¹ * ∑ a ∈ S,
    (β₁ ^ (-a.1).val) ^ i.1.val * (β₂ ^ (-a.2).val) ^ i.2.val
  have hdE_mem : ∀ i, dE i ∈ Set.range (algebraMap F E) := fun i ↦ by
    rw [mem_range_algebraMap_iff_pow_card_eq, ← frobeniusCardHom_apply (F := F) (E := E)]
    dsimp only [dE]
    rw [map_mul, map_inv₀, map_natCast, map_sum]
    congr 1
    have hterm : ∀ a : ZMod r₁ × ZMod r₂,
        frobeniusCardHom F E ((β₁ ^ (-a.1).val) ^ i.1.val * (β₂ ^ (-a.2).val) ^ i.2.val) =
          (β₁ ^ (-(a.1 * (q : ZMod r₁))).val) ^ i.1.val *
            (β₂ ^ (-(a.2 * (q : ZMod r₂))).val) ^ i.2.val := fun a ↦ by
      rw [map_mul, frobeniusCardHom_apply, frobeniusCardHom_apply]
      congr 1
      · rw [← pow_mul, mul_comm i.1.val q, pow_mul,
          pow_val_pow_eq_pow_val_mul_natCast hβ₁.pow_eq_one, neg_mul]
      · rw [← pow_mul, mul_comm i.2.val q, pow_mul,
          pow_val_pow_eq_pow_val_mul_natCast hβ₂.pow_eq_one, neg_mul]
    simp_rw [hterm]
    obtain ⟨k, hk₁, hk₂⟩ := exists_joint_pow_mul_eq_one_of_coprime hq₁ hq₂ 1
    rw [pow_one] at hk₁ hk₂
    refine Finset.sum_bij (fun a _ ↦ (a.1 * (q : ZMod r₁), a.2 * (q : ZMod r₂)))
      (fun a ha ↦ isQOrbitClosed_iff.mp hS a ha)
      (fun a₁ _ a₂ _ h ↦ by
        have h1 : (a₁.1 * (q : ZMod r₁)) * (q : ZMod r₁) ^ k =
            (a₂.1 * (q : ZMod r₁)) * (q : ZMod r₁) ^ k := congrArg (·.1 * (q : ZMod r₁) ^ k) h
        have h2 : (a₁.2 * (q : ZMod r₂)) * (q : ZMod r₂) ^ k =
            (a₂.2 * (q : ZMod r₂)) * (q : ZMod r₂) ^ k := congrArg (·.2 * (q : ZMod r₂) ^ k) h
        rw [mul_assoc, mul_assoc, hk₁, mul_one, mul_one] at h1
        rw [mul_assoc, mul_assoc, hk₂, mul_one, mul_one] at h2
        exact Prod.ext h1 h2)
      (fun b hb ↦ ⟨(b.1 * (q : ZMod r₁) ^ k, b.2 * (q : ZMod r₂) ^ k),
        isQOrbitClosed_iff_qOrbit_subset.mp hS b hb (by
          rw [mem_qOrbit_iff]; exact ⟨k, rfl⟩),
        Prod.ext (by dsimp; rw [mul_assoc, mul_comm ((q : ZMod r₁) ^ k), hk₁, mul_one])
          (by dsimp; rw [mul_assoc, mul_comm ((q : ZMod r₂) ^ k), hk₂, mul_one])⟩)
      (fun _ _ ↦ rfl)
  let d : ZMod r₁ × ZMod r₂ → F := fun i ↦ (hdE_mem i).choose
  refine ⟨d, fun z ↦ ?_⟩
  have hd_spec : ∀ i, algebraMap F E (d i) = dE i := fun i ↦ (hdE_mem i).choose_spec
  rw [evalAbelianWord_def]
  simp_rw [hd_spec, dE]
  have hswap : (∑ i : ZMod r₁ × ZMod r₂,
      (((r₁ * r₂ : ℕ) : E)⁻¹ * ∑ a ∈ S,
        (β₁ ^ (-a.1).val) ^ i.1.val * (β₂ ^ (-a.2).val) ^ i.2.val) *
          (β₁ ^ z.1.val) ^ i.1.val * (β₂ ^ z.2.val) ^ i.2.val) =
      ((r₁ * r₂ : ℕ) : E)⁻¹ * ∑ a ∈ S, ∑ i : ZMod r₁ × ZMod r₂,
        (β₁ ^ (-a.1).val) ^ i.1.val * (β₂ ^ (-a.2).val) ^ i.2.val *
          ((β₁ ^ z.1.val) ^ i.1.val * (β₂ ^ z.2.val) ^ i.2.val) := by
    simp_rw [mul_assoc (((r₁ * r₂ : ℕ) : E)⁻¹), ← Finset.mul_sum, Finset.sum_mul]
    congr 1; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_; ring
  rw [hswap]
  simp_rw [sum_prod_fourier_kernel hβ₁ hβ₂]
  split_ifs with hz
  · rw [Finset.sum_eq_single z]
    · rw [ite_eq_left rfl, inv_mul_cancel₀ hr₁₂E]
    · intro a _ haz; simp [haz]
    · exact fun h ↦ absurd hz h
  · rw [Finset.sum_eq_zero]
    · simp
    · intro a ha; have hne : a ≠ z := fun h ↦ hz (h ▸ ha); simp [hne]

private lemma evalAbelianWord_conv [CommSemiring F] [CommSemiring E] [Algebra F E]
    [NeZero r₁] [NeZero r₂] {β₁ β₂ : E} (hβ₁ : IsPrimitiveRoot β₁ r₁)
    (hβ₂ : IsPrimitiveRoot β₂ r₂) (c d : ZMod r₁ × ZMod r₂ → F) (z : ZMod r₁ × ZMod r₂) :
    evalAbelianWord (β₁ ^ z.1.val) (β₂ ^ z.2.val)
        (fun k : ZMod r₁ × ZMod r₂ ↦ ∑ i : ZMod r₁ × ZMod r₂, c i * d (k - i)) =
      evalAbelianWord (β₁ ^ z.1.val) (β₂ ^ z.2.val) c *
        evalAbelianWord (β₁ ^ z.1.val) (β₂ ^ z.2.val) d := by
  simp only [evalAbelianWord_def, map_sum, map_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.subRight i) _ _ fun k ↦ ?_
  have hp1 : (β₁ ^ z.1.val) ^ k.1.val =
      (β₁ ^ z.1.val) ^ i.1.val * (β₁ ^ z.1.val) ^ (k - i).1.val := by
    have hζ : (β₁ ^ z.1.val) ^ r₁ = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hβ₁.pow_eq_one, one_pow]
    rw [pow_val_add_zmod hζ]; congr 2; simp
  have hp2 : (β₂ ^ z.2.val) ^ k.2.val =
      (β₂ ^ z.2.val) ^ i.2.val * (β₂ ^ z.2.val) ^ (k - i).2.val := by
    have hζ : (β₂ ^ z.2.val) ^ r₂ = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hβ₂.pow_eq_one, one_pow]
    rw [pow_val_add_zmod hζ]; congr 2; simp
  simp only [Equiv.subRight_apply, Prod.fst_sub, Prod.snd_sub]
  rw [hp1, hp2]; simp only [Prod.fst_sub, Prod.snd_sub]; ring

/-- Over a finite field $F$ of size $q$ with $\gcd(q, r_1) = \gcd(q, r_2) = 1$, for primitive
$r_1$-th and $r_2$-th roots of unity $\beta_1, \beta_2 \in E$ and any $q$-orbit-closed defining
set $D \subseteq \mathbb{Z}_{r_1} \times \mathbb{Z}_{r_2}$, the two-dimensional abelian code
`abelianCodeOfDefiningSet F β₁ β₂ D` has dimension $r_1 r_2 - |D|$. -/
theorem finrank_abelianCodeOfDefiningSet [Field F] [Fintype F] [Field E] [Algebra F E]
    [NeZero r₁] [NeZero r₂] (hq₁ : Nat.Coprime (Fintype.card F) r₁)
    (hq₂ : Nat.Coprime (Fintype.card F) r₂) {β₁ β₂ : E}
    (hβ₁ : IsPrimitiveRoot β₁ r₁) (hβ₂ : IsPrimitiveRoot β₂ r₂)
    (D : Finset (ZMod r₁ × ZMod r₂)) (hD : IsQOrbitClosed (Fintype.card F) r₁ r₂ D) :
    Module.finrank F (abelianCodeOfDefiningSet F β₁ β₂ D) = r₁ * r₂ - D.card := by
  classical
  have hle_D := finrank_abelianCodeOfDefiningSet_le (F := F) hq₁ hq₂ hβ₁ hβ₂ D
  have hle_Dc := finrank_abelianCodeOfDefiningSet_le (F := F) hq₁ hq₂ hβ₁ hβ₂ Dᶜ
  rw [Finset.card_compl, Fintype.card_prod, ZMod.card, ZMod.card] at hle_Dc
  have hD_le : D.card ≤ r₁ * r₂ := by
    simpa [Fintype.card_prod, ZMod.card] using Finset.card_le_univ D
  rw [Nat.sub_sub_self hD_le] at hle_Dc
  obtain ⟨d, hd⟩ :=
    exists_fourier_idempotent_word_abelian (F := F) hq₁ hq₂ hβ₁ hβ₂ Dᶜ (hD.compl hq₁ hq₂)
  have hsup : abelianCodeOfDefiningSet F β₁ β₂ D ⊔ abelianCodeOfDefiningSet F β₁ β₂ Dᶜ = ⊤ := by
    rw [eq_top_iff]; intro c _
    let c₁ : ZMod r₁ × ZMod r₂ → F := fun k ↦ ∑ i, c i * d (k - i)
    let c₂ : ZMod r₁ × ZMod r₂ → F := c + (-1 : F) • c₁
    have hc₁ : c₁ ∈ abelianCodeOfDefiningSet F β₁ β₂ D :=
      mem_abelianCodeOfDefiningSet_iff.mpr fun a ha ↦ by
        have ha' : a ∉ Dᶜ := by simpa using ha
        rw [evalAbelianWord_conv hβ₁ hβ₂, hd a]; simp [ha']
    have hc₂ : c₂ ∈ abelianCodeOfDefiningSet F β₁ β₂ Dᶜ :=
      mem_abelianCodeOfDefiningSet_iff.mpr fun a ha ↦ by
        change evalAbelianWord (β₁ ^ a.1.val) (β₂ ^ a.2.val) (c + (-1 : F) • c₁) = 0
        rw [evalAbelianWord_add, evalAbelianWord_smul, evalAbelianWord_conv hβ₁ hβ₂, hd a]
        simp [ha]
    have hsum : c₁ + c₂ = c := by ext k; simp [c₂]
    rw [← hsum]; exact Submodule.add_mem_sup hc₁ hc₂
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq
    (abelianCodeOfDefiningSet F β₁ β₂ D) (abelianCodeOfDefiningSet F β₁ β₂ Dᶜ)
  rw [hsup, finrank_top, Module.finrank_pi, Fintype.card_prod, ZMod.card, ZMod.card] at h1
  omega

/-- The defining set of `abelianCodeOfDefiningSet F β₁ β₂ D` with respect to $(\beta_1, \beta_2)$
equals $D$ whenever $D$ is closed under $q$-orbits. -/
theorem abelianDefiningSet_abelianCodeOfDefiningSet [Field F] [Fintype F] [Field E] [Algebra F E]
    [NeZero r₁] [NeZero r₂] (hq₁ : Nat.Coprime (Fintype.card F) r₁)
    (hq₂ : Nat.Coprime (Fintype.card F) r₂) {β₁ β₂ : E}
    (hβ₁ : IsPrimitiveRoot β₁ r₁) (hβ₂ : IsPrimitiveRoot β₂ r₂)
    (D : Finset (ZMod r₁ × ZMod r₂)) (hD : IsQOrbitClosed (Fintype.card F) r₁ r₂ D) :
    abelianDefiningSet β₁ β₂ (abelianCodeOfDefiningSet F β₁ β₂ D) =
      (D : Set (ZMod r₁ × ZMod r₂)) := by
  classical
  refine Set.Subset.antisymm (fun b hb ↦ ?_)
    (coe_subset_abelianDefiningSet_abelianCodeOfDefiningSet β₁ β₂ D)
  by_contra hbD
  have heq : abelianCodeOfDefiningSet F β₁ β₂ (insert b D) =
      abelianCodeOfDefiningSet F β₁ β₂ D := by
    ext P; simp only [mem_abelianCodeOfDefiningSet_iff, Finset.mem_insert, forall_eq_or_imp]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨(mem_abelianDefiningSet_iff.mp hb) P
      (mem_abelianCodeOfDefiningSet_iff.mpr h), h⟩⟩
  have hle := finrank_abelianCodeOfDefiningSet_le (F := F) hq₁ hq₂ hβ₁ hβ₂ (insert b D)
  have hdim := finrank_abelianCodeOfDefiningSet (F := F) hq₁ hq₂ hβ₁ hβ₂ D hD
  rw [heq, hdim, Finset.card_insert_of_notMem hbD] at hle
  have hlt : D.card < r₁ * r₂ := by
    calc D.card < (Finset.univ : Finset (ZMod r₁ × ZMod r₂)).card :=
        Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun h ↦ hbD (h ▸ Finset.mem_univ b))
      _ = r₁ * r₂ := by simp [ZMod.card]
  omega

/-- Any $q$-orbit-closed defining set determines a distinct two-dimensional abelian code. -/
theorem abelianCodeOfDefiningSet_injOn [Field F] [Fintype F] [Field E] [Algebra F E]
    [NeZero r₁] [NeZero r₂] (hq₁ : Nat.Coprime (Fintype.card F) r₁)
    (hq₂ : Nat.Coprime (Fintype.card F) r₂) {β₁ β₂ : E}
    (hβ₁ : IsPrimitiveRoot β₁ r₁) (hβ₂ : IsPrimitiveRoot β₂ r₂)
    {D₁ D₂ : Finset (ZMod r₁ × ZMod r₂)}
    (hD₁ : IsQOrbitClosed (Fintype.card F) r₁ r₂ D₁)
    (hD₂ : IsQOrbitClosed (Fintype.card F) r₁ r₂ D₂)
    (heq : abelianCodeOfDefiningSet F β₁ β₂ D₁ = abelianCodeOfDefiningSet F β₁ β₂ D₂) :
    D₁ = D₂ := by
  have hset : (D₁ : Set (ZMod r₁ × ZMod r₂)) = (D₂ : Set (ZMod r₁ × ZMod r₂)) := by
    rw [← abelianDefiningSet_abelianCodeOfDefiningSet hq₁ hq₂ hβ₁ hβ₂ D₁ hD₁,
      ← abelianDefiningSet_abelianCodeOfDefiningSet hq₁ hq₂ hβ₁ hβ₂ D₂ hD₂, heq]
  exact Finset.coe_injective hset

end AbelianDimension

/-! ### 2. Representatives and check positions -/

section RepresentativesAndCheckPositions

variable {q r r₁ r₂ : ℕ}

/-- A subset $\overline{D} \subseteq D \subseteq \mathbb{Z}_{r_1} \times \mathbb{Z}_{r_2}$ is a
complete set of representatives of the $q$-orbits in $D$ if every element of $D$ belongs to the
$q$-orbit of a unique element of $\overline{D}$. -/
def IsQOrbitRepresentatives (q r₁ r₂ : ℕ) (D Dbar : Finset (ZMod r₁ × ZMod r₂)) : Prop :=
  Dbar ⊆ D ∧ (∀ x ∈ D, ∃ y ∈ Dbar, x ∈ qOrbit q r₁ r₂ y) ∧
    (∀ x ∈ Dbar, ∀ y ∈ Dbar, x ∈ qOrbit q r₁ r₂ y → x = y)

theorem isQOrbitRepresentatives_def (q r₁ r₂ : ℕ) (D Dbar : Finset (ZMod r₁ × ZMod r₂)) :
    IsQOrbitRepresentatives q r₁ r₂ D Dbar ↔
      Dbar ⊆ D ∧ (∀ x ∈ D, ∃ y ∈ Dbar, x ∈ qOrbit q r₁ r₂ y) ∧
        (∀ x ∈ Dbar, ∀ y ∈ Dbar, x ∈ qOrbit q r₁ r₂ y → x = y) :=
  Iff.rfl

@[simp, grind =]
theorem isQOrbitRepresentatives_iff {D Dbar : Finset (ZMod r₁ × ZMod r₂)} :
    IsQOrbitRepresentatives q r₁ r₂ D Dbar ↔
      Dbar ⊆ D ∧ (∀ x ∈ D, ∃ y ∈ Dbar, x ∈ qOrbit q r₁ r₂ y) ∧
        (∀ x ∈ Dbar, ∀ y ∈ Dbar, x ∈ qOrbit q r₁ r₂ y → x = y) :=
  Iff.rfl

/-- A subset $\overline{S} \subseteq S \subseteq \mathbb{Z}_r$ is a complete set of
representatives of the $q$-cyclotomic cosets in $S$ if every element of $S$ belongs to
`ZMod.cyclotomicCoset r q y` for a unique $y \in \overline{S}$. -/
def IsCyclotomicCosetRepresentatives (q r : ℕ) (S Sbar : Finset (ZMod r)) : Prop :=
  Sbar ⊆ S ∧ (∀ x ∈ S, ∃ y ∈ Sbar, x ∈ ZMod.cyclotomicCoset r q y) ∧
    (∀ x ∈ Sbar, ∀ y ∈ Sbar, x ∈ ZMod.cyclotomicCoset r q y → x = y)

theorem isCyclotomicCosetRepresentatives_def (q r : ℕ) (S Sbar : Finset (ZMod r)) :
    IsCyclotomicCosetRepresentatives q r S Sbar ↔
      Sbar ⊆ S ∧ (∀ x ∈ S, ∃ y ∈ Sbar, x ∈ ZMod.cyclotomicCoset r q y) ∧
        (∀ x ∈ Sbar, ∀ y ∈ Sbar, x ∈ ZMod.cyclotomicCoset r q y → x = y) :=
  Iff.rfl

@[simp, grind =]
theorem isCyclotomicCosetRepresentatives_iff {S Sbar : Finset (ZMod r)} :
    IsCyclotomicCosetRepresentatives q r S Sbar ↔
      Sbar ⊆ S ∧ (∀ x ∈ S, ∃ y ∈ Sbar, x ∈ ZMod.cyclotomicCoset r q y) ∧
        (∀ x ∈ Sbar, ∀ y ∈ Sbar, x ∈ ZMod.cyclotomicCoset r q y → x = y) :=
  Iff.rfl

lemma exists_rel_representatives {α : Type*} (R : α → α → Prop) (hrefl : ∀ x, R x x)
    (hsymm : ∀ {x y}, R x y → R y x) (S : Finset α) :
    ∃ Sbar ⊆ S, (∀ x ∈ S, ∃ y ∈ Sbar, R x y) ∧ (∀ x ∈ Sbar, ∀ y ∈ Sbar, R x y → x = y) := by
  classical
  induction S using Finset.cons_induction with
  | empty => exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
  | cons b S _ ih =>
    obtain ⟨Sbar, hsub, hcov, hind⟩ := ih
    rw [Finset.cons_eq_insert]
    by_cases hex : ∃ y ∈ Sbar, R b y
    · refine ⟨Sbar, hsub.trans (Finset.subset_insert b S), fun x hx ↦ ?_, hind⟩
      rcases Finset.mem_insert.mp hx with rfl | hxS
      · exact hex
      · exact hcov x hxS
    · refine ⟨insert b Sbar, Finset.insert_subset_insert b hsub, fun x hx ↦ ?_,
        fun x hx y hy hxy ↦ ?_⟩
      · rcases Finset.mem_insert.mp hx with rfl | hxS
        · exact ⟨x, Finset.mem_insert_self x Sbar, hrefl x⟩
        · obtain ⟨y, hy, hxy⟩ := hcov x hxS
          exact ⟨y, Finset.mem_insert_of_mem hy, hxy⟩
      · rcases Finset.mem_insert.mp hx with rfl | hxS <;>
          rcases Finset.mem_insert.mp hy with rfl | hyS
        · rfl
        · exact False.elim (hex ⟨y, hyS, hxy⟩)
        · exact False.elim (hex ⟨x, hxS, hsymm hxy⟩)
        · exact hind x hxS y hyS hxy

/-- When $\gcd(q, r) = 1$, every finite subset $S \subseteq \mathbb{Z}_r$ admits a complete set
of $q$-cyclotomic coset representatives $\overline{S} \subseteq S$. -/
theorem exists_isCyclotomicCosetRepresentatives [NeZero r] (hq : Nat.Coprime q r)
    (S : Finset (ZMod r)) :
    ∃ Sbar : Finset (ZMod r), IsCyclotomicCosetRepresentatives q r S Sbar :=
  exists_rel_representatives (fun x y ↦ x ∈ ZMod.cyclotomicCoset r q y)
    (ZMod.self_mem_cyclotomicCoset r q) (fun h ↦ (ZMod.mem_cyclotomicCoset_comm hq).mp h) S

/-- A subset $\overline{D} \subseteq D \subseteq \mathbb{Z}_{r_1} \times \mathbb{Z}_{r_2}$ is a
set of restricted representatives if $\overline{D}$ is a complete set of $q$-orbit representatives
of $D$ and its first-coordinate projection $\pi_1(\overline{D})$ is a complete set of $q$-cyclotomic
coset representatives of $\pi_1(D)$ modulo $r_1$. -/
def IsRestrictedRepresentatives (q r₁ r₂ : ℕ) (D Dbar : Finset (ZMod r₁ × ZMod r₂)) : Prop :=
  IsQOrbitRepresentatives q r₁ r₂ D Dbar ∧
    IsCyclotomicCosetRepresentatives q r₁ (D.image Prod.fst) (Dbar.image Prod.fst)

theorem isRestrictedRepresentatives_def (q r₁ r₂ : ℕ) (D Dbar : Finset (ZMod r₁ × ZMod r₂)) :
    IsRestrictedRepresentatives q r₁ r₂ D Dbar ↔
      IsQOrbitRepresentatives q r₁ r₂ D Dbar ∧
        IsCyclotomicCosetRepresentatives q r₁ (D.image Prod.fst) (Dbar.image Prod.fst) :=
  Iff.rfl

@[simp, grind =]
theorem isRestrictedRepresentatives_iff {D Dbar : Finset (ZMod r₁ × ZMod r₂)} :
    IsRestrictedRepresentatives q r₁ r₂ D Dbar ↔
      IsQOrbitRepresentatives q r₁ r₂ D Dbar ∧
        IsCyclotomicCosetRepresentatives q r₁ (D.image Prod.fst) (Dbar.image Prod.fst) :=
  Iff.rfl

/-- A set of coordinates $\Gamma \subseteq \iota$ is a set of check positions for a linear code
$C$ if its complement $\Gamma^c$ is an information set for $C$. -/
def IsCheckPositions {F ι : Type*} [Field F] (C : TauCeti.LinearCode F ι) (Γ : Set ι) : Prop :=
  TauCeti.IsInformationSet C Γᶜ

theorem isCheckPositions_def {F ι : Type*} [Field F] (C : TauCeti.LinearCode F ι) (Γ : Set ι) :
    IsCheckPositions C Γ ↔ TauCeti.IsInformationSet C Γᶜ :=
  Iff.rfl

@[simp, grind =]
theorem isCheckPositions_iff {F ι : Type*} [Field F] {C : TauCeti.LinearCode F ι}
    {Γ : Set ι} :
    IsCheckPositions C Γ ↔ TauCeti.IsInformationSet C Γᶜ :=
  Iff.rfl

/-- On a finite coordinate type $\iota$, the cardinality of a set of check positions plus the
dimension of the code equals $|\iota|$. -/
theorem IsCheckPositions.ncard_add_finrank {F ι : Type*} [Field F] [Finite ι]
    {C : TauCeti.LinearCode F ι} {Γ : Set ι} (h : IsCheckPositions C Γ) :
    Γ.ncard + Module.finrank F C = Nat.card ι := by
  rw [← h.ncard_eq_finrank, Set.ncard_add_ncard_compl]

/-- Being a set of check positions is invariant under coordinate reindexing. -/
theorem isCheckPositions_reindex_iff {F ι κ : Type*} [Field F] {C : TauCeti.LinearCode F ι}
    {Γ : Set ι} (e : κ ≃ ι) :
    IsCheckPositions (TauCeti.reindex C e) (e ⁻¹' Γ) ↔ IsCheckPositions C Γ := by
  rw [isCheckPositions_iff, isCheckPositions_iff, ← Set.preimage_compl,
    TauCeti.isInformationSet_reindex_iff]

end RepresentativesAndCheckPositions

end Papers.arxiv_2401_16911
