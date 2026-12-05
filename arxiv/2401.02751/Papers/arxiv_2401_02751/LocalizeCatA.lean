module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tony J. Puthenpurakal,
"A convenient category to study asymptotic primes and related questions",
arXiv:2401.02751 (v1), https://arxiv.org/abs/2401.02751.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Algebra.Module.LocalizedModule.Exact
public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.RingTheory.Localization.Finiteness
public import Papers.arxiv_2401_02751.CategoryA

/-!
# Localization Stability of the Category `𝔄(ℛ)` (Section 6 Preliminaries)

This module proves that standard `ℕ`-graded `A`-algebras and the module categories `gmod(ℛ)`,
`𝔄(ℛ)(1)`, and `𝔄(ℛ)` localize cleanly at any multiplicative submonoid `p : Submonoid A` (in
particular at `P.primeCompl` for any prime ideal `P` of `A`), as invoked in the proof of
**Theorem 6.1(2)** (`\label{main-body}`) of Tony J. Puthenpurakal,
*"A convenient category to study asymptotic primes and related questions"* (`arXiv:2401.02751`).

## Main declarations

* `LocAlg`: nominal wrapper around `LocalizedModule p B` carrying `CommRing` and
  `Algebra (Localization p)` without instance diamonds against `LocalizedModule p E`.
* `locAlgGrade`: localized `ℕ`-grading on `LocAlg p B`.
* `isStandardGraded_locAlgGrade`: localization preserves `IsStandardGraded`.
* `inGMod_localized`, `inCatA1_localized`, `inCatA_localized`: localization preserves `InGMod`,
  `InCatA1`, and `InCatA`, with degree-`n` pieces `(𝒳 n).localized p ≃ₗ[Localization p]
  LocalizedModule p (𝒳 n)`.

## Source correspondence

* `main.tex`:
  * Section 6, Proof of Theorem 6.1(2) (`\label{main-body}`, lines 632–645): localization of
    `X ∈ 𝔄(ℛ)` at `P ∈ Ass_A(X)` produces `X_P ∈ 𝔄(ℛ_P)` over `(A_P, 𝔪_P)`.

## Formalization notes

None in the localization reduction itself.
-/

public section

namespace Papers.arxiv_2401_02751

open DirectSum
open scoped Papers.arxiv_2401_02751

universe u

/-- Nominal wrapper around `LocalizedModule p B` equipping localized `A`-algebras with a canonical
`Localization p`-algebra structure free of `Module` diamonds against localized modules. -/
@[ext]
structure LocAlg {A : Type u} [CommRing A] (p : Submonoid A)
    (B : Type u) [CommRing B] [Algebra A B] where
  /-- Underlying element of `LocalizedModule p B`. -/
  raw : LocalizedModule p B

section LocAlgInstances

variable {A : Type u} [CommRing A] (p : Submonoid A) (B : Type u) [CommRing B] [Algebra A B]

noncomputable instance instCommRingLocAlg : CommRing (LocAlg p B) where
  zero := ⟨0⟩
  one := ⟨1⟩
  add x y := ⟨x.raw + y.raw⟩
  neg x := ⟨-x.raw⟩
  sub x y := ⟨x.raw - y.raw⟩
  nsmul k x := ⟨k • x.raw⟩
  zsmul k x := ⟨k • x.raw⟩
  mul x y := ⟨x.raw * y.raw⟩
  natCast k := ⟨k⟩
  intCast z := ⟨z⟩
  add_assoc _ _ _ := LocAlg.ext (add_assoc _ _ _)
  zero_add _ := LocAlg.ext (zero_add _)
  add_zero _ := LocAlg.ext (add_zero _)
  nsmul_zero _ := LocAlg.ext (zero_smul ℕ _)
  nsmul_succ _ _ := LocAlg.ext (succ_nsmul _ _)
  sub_eq_add_neg _ _ := LocAlg.ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := LocAlg.ext (zero_smul ℤ _)
  zsmul_succ' _ _ := LocAlg.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := LocAlg.ext (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := LocAlg.ext (neg_add_cancel _)
  add_comm _ _ := LocAlg.ext (add_comm _ _)
  left_distrib _ _ _ := LocAlg.ext (mul_add _ _ _)
  right_distrib _ _ _ := LocAlg.ext (add_mul _ _ _)
  zero_mul _ := LocAlg.ext (zero_mul _)
  mul_zero _ := LocAlg.ext (mul_zero _)
  mul_assoc _ _ _ := LocAlg.ext (mul_assoc _ _ _)
  one_mul _ := LocAlg.ext (one_mul _)
  mul_one _ := LocAlg.ext (mul_one _)
  natCast_zero := LocAlg.ext Nat.cast_zero
  natCast_succ n := LocAlg.ext (Nat.cast_succ n)
  intCast_ofNat n := LocAlg.ext (Int.cast_natCast n)
  intCast_negSucc n := LocAlg.ext (Int.cast_negSucc n)
  mul_comm _ _ := LocAlg.ext (mul_comm _ _)

noncomputable instance instSMulLocAlg : SMul (Localization p) (LocAlg p B) where
  smul c x := ⟨c • x.raw⟩

noncomputable instance instModuleLocAlg : Module (Localization p) (LocAlg p B) where
  one_smul x := LocAlg.ext (one_smul (Localization p) x.raw)
  mul_smul c₁ c₂ x := LocAlg.ext (mul_smul c₁ c₂ x.raw)
  smul_zero c := LocAlg.ext (smul_zero c)
  smul_add c x y := LocAlg.ext (smul_add c x.raw y.raw)
  add_smul c₁ c₂ x := LocAlg.ext (add_smul c₁ c₂ x.raw)
  zero_smul x := LocAlg.ext (zero_smul (Localization p) x.raw)

theorem locAlg_smul_mul (c : Localization p) (x y : LocAlg p B) :
    (c • x) * y = c • (x * y) := by
  apply LocAlg.ext
  change (c • x.raw) * y.raw = c • (x.raw * y.raw)
  rcases x with ⟨u⟩
  rcases y with ⟨v⟩
  induction c using Localization.induction_on with
  | H q =>
    rcases q with ⟨a, s⟩
    dsimp only
    induction u, v using LocalizedModule.induction_on₂ with
    | h b₁ b₂ t₁ t₂ =>
      rw [LocalizedModule.mk_smul_mk, LocalizedModule.mk_mul_mk, LocalizedModule.mk_mul_mk,
        LocalizedModule.mk_smul_mk, smul_mul_assoc, mul_assoc]

theorem locAlg_mul_smul (c : Localization p) (x y : LocAlg p B) :
    x * (c • y) = c • (x * y) := by
  apply LocAlg.ext
  change x.raw * (c • y.raw) = c • (x.raw * y.raw)
  rcases x with ⟨u⟩
  rcases y with ⟨v⟩
  induction c using Localization.induction_on with
  | H q =>
    rcases q with ⟨a, s⟩
    dsimp only
    induction u, v using LocalizedModule.induction_on₂ with
    | h b₁ b₂ t₁ t₂ =>
      rw [LocalizedModule.mk_smul_mk, LocalizedModule.mk_mul_mk, LocalizedModule.mk_mul_mk,
        LocalizedModule.mk_smul_mk, mul_smul_comm, mul_left_comm]

noncomputable instance instAlgebraLocAlg : Algebra (Localization p) (LocAlg p B) :=
  Algebra.ofModule (locAlg_smul_mul p B) (locAlg_mul_smul p B)

/-- Canonical `Localization p`-linear equivalence `LocAlg p B ≃ₗ[Localization p]
LocalizedModule p B`. -/
@[expose]
def locAlgRawLinearEquiv : LocAlg p B ≃ₗ[Localization p] LocalizedModule p B where
  toFun := LocAlg.raw
  invFun := LocAlg.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end LocAlgInstances

section LocAlgMk

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] (p : Submonoid A)

/-- Fraction constructor `b / s` in `LocAlg p B`. -/
@[expose]
def locAlgMk (b : B) (s : p) : LocAlg p B :=
  ⟨LocalizedModule.mk b s⟩

@[simp]
theorem locAlgMk_raw (b : B) (s : p) :
    (locAlgMk p b s).raw = LocalizedModule.mk b s := by
  rfl

theorem locAlgMk_mul (b₁ b₂ : B) (s₁ s₂ : p) :
    locAlgMk p b₁ s₁ * locAlgMk p b₂ s₂ = locAlgMk p (b₁ * b₂) (s₁ * s₂) :=
  LocAlg.ext LocalizedModule.mk_mul_mk

end LocAlgMk

section LocAlgInstances

variable {A : Type u} [CommRing A] (p : Submonoid A) (B : Type u) [CommRing B] [Algebra A B]

theorem locAlg_one_eq_mk : (1 : LocAlg p B) = locAlgMk p 1 1 :=
  LocAlg.ext OreLocalization.one_def

theorem locAlg_algebraMap_mk (a : A) (s : p) :
    algebraMap (Localization p) (LocAlg p B) (Localization.mk a s) =
      locAlgMk p (algebraMap A B a) s := by
  rw [Algebra.algebraMap_eq_smul_one, locAlg_one_eq_mk]
  apply LocAlg.ext
  change Localization.mk a s • LocalizedModule.mk (1 : B) 1 =
    LocalizedModule.mk (algebraMap A B a) s
  rw [LocalizedModule.mk_smul_mk, Algebra.smul_def, mul_one, mul_one]

/-- Canonical ring homomorphism `B →+* LocAlg p B` sending `b ↦ b / 1`. -/
noncomputable def toLocAlg : B →+* LocAlg p B where
  toFun b := locAlgMk p b 1
  map_one' := (locAlg_one_eq_mk p B).symm
  map_mul' b₁ b₂ := by rw [locAlgMk_mul, one_mul]
  map_zero' := LocAlg.ext (LocalizedModule.zero_mk 1)
  map_add' b₁ b₂ := LocAlg.ext (by
    change LocalizedModule.mk (b₁ + b₂) 1 = LocalizedModule.mk b₁ 1 + LocalizedModule.mk b₂ 1
    rw [LocalizedModule.mk_add_mk, Submonoid.mk_smul, OneMemClass.coe_one, one_smul, one_smul,
      one_mul])

theorem toLocAlg_algebraMap (a : A) :
    toLocAlg p B (algebraMap A B a) =
      algebraMap (Localization p) (LocAlg p B) (Localization.mk a 1) :=
  (locAlg_algebraMap_mk p B a 1).symm

end LocAlgInstances

/-! ### Action of `LocAlg p B` on `LocalizedModule p E` -/

section LocModAction

variable {A : Type u} [CommRing A] (p : Submonoid A)
variable {B : Type u} [CommRing B] [Algebra A B]
variable {E : Type u} [AddCommGroup E] [Module B E] [Module A E] [IsScalarTower A B E]

private lemma prod_smul_smul (a₁ a₂ : A) (b : B) (e : E) :
    (a₁ * a₂) • (b • e) = (a₁ • b) • (a₂ • e) := by
  rw [mul_smul, smul_assoc a₁ b (a₂ • e)]
  congr 1
  rw [← algebraMap_smul B a₂ e, ← mul_smul, ← Algebra.commutes a₂ b, mul_smul,
    algebraMap_smul B a₂ (b • e)]

/-- Scalar action of `LocAlg p B` on `LocalizedModule p E` via two-stage
`LocalizedModule.liftOn`. -/
noncomputable def locModSMul (x : LocAlg p B) (m : LocalizedModule p E) :
    LocalizedModule p E :=
  LocalizedModule.liftOn x.raw
    (fun q₁ ↦
      LocalizedModule.liftOn m (fun q₂ ↦ LocalizedModule.mk (q₁.1 • q₂.1) (q₁.2 * q₂.2))
        (by
          rintro ⟨e₁, t₁⟩ ⟨e₂, t₂⟩ ⟨u₂, h₂⟩
          rw [LocalizedModule.mk_eq]
          refine ⟨u₂, ?_⟩
          simp only [Submonoid.smul_def, Submonoid.coe_mul] at h₂ ⊢
          simp_rw [← mul_smul] at h₂ ⊢
          have hc₁ : ((u₂ : A) * ((q₁.2 : A) * (t₂ : A))) • (q₁.1 • e₁) =
              ((q₁.2 : A) • q₁.1) • (((u₂ : A) * (t₂ : A)) • e₁) := by
            have hr : (u₂ : A) * ((q₁.2 : A) * (t₂ : A)) =
                (q₁.2 : A) * ((u₂ : A) * (t₂ : A)) := by ring
            rw [hr]; exact prod_smul_smul (q₁.2 : A) ((u₂ : A) * (t₂ : A)) q₁.1 e₁
          have hc₂ : ((u₂ : A) * ((q₁.2 : A) * (t₁ : A))) • (q₁.1 • e₂) =
              ((q₁.2 : A) • q₁.1) • (((u₂ : A) * (t₁ : A)) • e₂) := by
            have hr : (u₂ : A) * ((q₁.2 : A) * (t₁ : A)) =
                (q₁.2 : A) * ((u₂ : A) * (t₁ : A)) := by ring
            rw [hr]; exact prod_smul_smul (q₁.2 : A) ((u₂ : A) * (t₁ : A)) q₁.1 e₂
          rw [hc₁, hc₂, h₂]))
    (by
      rintro ⟨b₁, s₁⟩ ⟨b₂, s₂⟩ ⟨u₁, h₁⟩
      induction m using LocalizedModule.induction_on with
      | h e t =>
        rw [LocalizedModule.liftOn_mk, LocalizedModule.liftOn_mk, LocalizedModule.mk_eq]
        refine ⟨u₁, ?_⟩
        simp only [Submonoid.smul_def, Submonoid.coe_mul] at h₁ ⊢
        simp_rw [← mul_smul] at h₁ ⊢
        have hc₁ : ((u₁ : A) * ((s₂ : A) * (t : A))) • (b₁ • e) =
            (((u₁ : A) * (s₂ : A)) • b₁) • ((t : A) • e) := by
          have hr : (u₁ : A) * ((s₂ : A) * (t : A)) = ((u₁ : A) * (s₂ : A)) * (t : A) := by ring
          rw [hr]; exact prod_smul_smul ((u₁ : A) * (s₂ : A)) (t : A) b₁ e
        have hc₂ : ((u₁ : A) * ((s₁ : A) * (t : A))) • (b₂ • e) =
            (((u₁ : A) * (s₁ : A)) • b₂) • ((t : A) • e) := by
          have hr : (u₁ : A) * ((s₁ : A) * (t : A)) = ((u₁ : A) * (s₁ : A)) * (t : A) := by ring
          rw [hr]; exact prod_smul_smul ((u₁ : A) * (s₁ : A)) (t : A) b₂ e
        rw [hc₁, hc₂, h₁])

noncomputable instance instSMulLocAlgLocalizedModule :
    SMul (LocAlg p B) (LocalizedModule p E) where
  smul := locModSMul p

@[simp]
theorem locAlgMk_smul_mk (b : B) (s : p) (e : E) (t : p) :
    locAlgMk p b s • LocalizedModule.mk e t = LocalizedModule.mk (b • e) (s * t) := by
  change locModSMul p (locAlgMk p b s) (LocalizedModule.mk e t) = _
  unfold locModSMul
  rw [locAlgMk_raw, LocalizedModule.liftOn_mk, LocalizedModule.liftOn_mk]

noncomputable instance instModuleLocAlgLocalizedModule :
    Module (LocAlg p B) (LocalizedModule p E) where
  one_smul m := by
    induction m using LocalizedModule.induction_on with
    | h e t =>
      rw [locAlg_one_eq_mk, locAlgMk_smul_mk, one_smul B e, one_mul]
  mul_smul x y m := by
    rcases x with ⟨u⟩; rcases y with ⟨v⟩
    induction u, v using LocalizedModule.induction_on₂ with
    | h b₁ b₂ s₁ s₂ =>
      induction m using LocalizedModule.induction_on with
      | h e t =>
        change (locAlgMk p b₁ s₁ * locAlgMk p b₂ s₂) • LocalizedModule.mk e t =
          locAlgMk p b₁ s₁ • (locAlgMk p b₂ s₂ • LocalizedModule.mk e t)
        rw [locAlgMk_mul, locAlgMk_smul_mk, locAlgMk_smul_mk, locAlgMk_smul_mk,
          mul_smul, mul_assoc]
  smul_zero x := by
    rcases x with ⟨u⟩
    induction u using LocalizedModule.induction_on with
    | h b s =>
      rw [← LocalizedModule.zero_mk (R := A) (M := E) (1 : p)]
      change locAlgMk p b s • LocalizedModule.mk (0 : E) (1 : p) =
        LocalizedModule.mk (0 : E) (1 : p)
      rw [locAlgMk_smul_mk, smul_zero (b : B), LocalizedModule.zero_mk, LocalizedModule.zero_mk]
  smul_add x m₁ m₂ := by
    rcases x with ⟨u⟩
    induction u using LocalizedModule.induction_on with
    | h b s =>
      induction m₁, m₂ using LocalizedModule.induction_on₂ with
      | h e₁ e₂ t₁ t₂ =>
        change locAlgMk p b s • (LocalizedModule.mk e₁ t₁ + LocalizedModule.mk e₂ t₂) =
          locAlgMk p b s • LocalizedModule.mk e₁ t₁ + locAlgMk p b s • LocalizedModule.mk e₂ t₂
        rw [LocalizedModule.mk_add_mk, locAlgMk_smul_mk, locAlgMk_smul_mk, locAlgMk_smul_mk,
          LocalizedModule.mk_add_mk, LocalizedModule.mk_eq]
        refine ⟨1, ?_⟩
        simp only [Submonoid.smul_def, Submonoid.coe_mul, one_smul, smul_add]
        have hc₁ : b • ((t₂ : A) • e₁) = (t₂ : A) • (b • e₁) := by
          simpa using (prod_smul_smul (1 : A) (t₂ : A) b e₁).symm
        have hc₂ : b • ((t₁ : A) • e₂) = (t₁ : A) • (b • e₂) := by
          simpa using (prod_smul_smul (1 : A) (t₁ : A) b e₂).symm
        simp_rw [hc₁, hc₂, ← mul_smul]
        have hr₁ : (s : A) * (t₁ : A) * ((s : A) * (t₂ : A)) * (t₂ : A) =
            (s : A) * ((t₁ : A) * (t₂ : A)) * ((s : A) * (t₂ : A)) := by ring
        have hr₂ : (s : A) * (t₁ : A) * ((s : A) * (t₂ : A)) * (t₁ : A) =
            (s : A) * ((t₁ : A) * (t₂ : A)) * ((s : A) * (t₁ : A)) := by ring
        rw [hr₁, hr₂]
  add_smul x y m := by
    rcases x with ⟨u⟩; rcases y with ⟨v⟩
    induction u, v using LocalizedModule.induction_on₂ with
    | h b₁ b₂ s₁ s₂ =>
      induction m using LocalizedModule.induction_on with
      | h e t =>
        change (locAlgMk p b₁ s₁ + locAlgMk p b₂ s₂) • LocalizedModule.mk e t =
          locAlgMk p b₁ s₁ • LocalizedModule.mk e t + locAlgMk p b₂ s₂ • LocalizedModule.mk e t
        have hadd_b : locAlgMk p b₁ s₁ + locAlgMk p b₂ s₂ =
            locAlgMk p ((s₂ : A) • b₁ + (s₁ : A) • b₂) (s₁ * s₂) :=
          LocAlg.ext LocalizedModule.mk_add_mk
        rw [hadd_b, locAlgMk_smul_mk, locAlgMk_smul_mk, locAlgMk_smul_mk,
          LocalizedModule.mk_add_mk, LocalizedModule.mk_eq]
        refine ⟨1, ?_⟩
        simp only [Submonoid.smul_def, Submonoid.coe_mul, one_smul, add_smul, smul_add, smul_assoc]
        rw [← mul_smul, ← mul_smul, ← mul_smul, ← mul_smul]
        have hr₁ : (s₁ : A) * (t : A) * ((s₂ : A) * (t : A)) * (s₂ : A) =
            (s₁ : A) * (s₂ : A) * (t : A) * ((s₂ : A) * (t : A)) := by ring
        have hr₂ : (s₁ : A) * (t : A) * ((s₂ : A) * (t : A)) * (s₁ : A) =
            (s₁ : A) * (s₂ : A) * (t : A) * ((s₁ : A) * (t : A)) := by ring
        rw [hr₁, hr₂]
  zero_smul m := by
    induction m using LocalizedModule.induction_on with
    | h e t =>
      have h0 : (0 : LocAlg p B) = locAlgMk p 0 1 := LocAlg.ext (LocalizedModule.zero_mk 1).symm
      rw [h0, locAlgMk_smul_mk, zero_smul B e, LocalizedModule.zero_mk]

instance instIsScalarTowerLocAlgLocalizedModule :
    IsScalarTower (Localization p) (LocAlg p B) (LocalizedModule p E) where
  smul_assoc c x m := by
    rcases x with ⟨u⟩
    induction c using Localization.induction_on with
    | H q =>
      rcases q with ⟨a, s⟩
      dsimp only
      induction u using LocalizedModule.induction_on with
      | h b r =>
        induction m using LocalizedModule.induction_on with
        | h e t =>
          have hsm : Localization.mk a s • locAlgMk p b r = locAlgMk p (a • b) (s * r) :=
            LocAlg.ext (LocalizedModule.mk_smul_mk a b s r)
          change (Localization.mk a s • locAlgMk p b r) • LocalizedModule.mk e t =
            Localization.mk a s • (locAlgMk p b r • LocalizedModule.mk e t)
          rw [hsm, locAlgMk_smul_mk, locAlgMk_smul_mk, LocalizedModule.mk_smul_mk,
            smul_assoc, mul_assoc]

/-- Localize an `A`-algebra homomorphism `φ : R →ₐ[A] S` to `LocAlg p R →ₐ[Localization p]
LocAlg p S`. -/
noncomputable def locAlgHom {R S : Type u} [CommRing R] [CommRing S] [Algebra A R] [Algebra A S]
    (φ : R →ₐ[A] S) : LocAlg p R →ₐ[Localization p] LocAlg p S where
  toFun x := ⟨IsLocalizedModule.map p
    (LocalizedModule.mkLinearMap p R) (LocalizedModule.mkLinearMap p S) φ.toLinearMap x.raw⟩
  map_one' := by
    rw [locAlg_one_eq_mk, locAlg_one_eq_mk]
    apply LocAlg.ext
    rw [locAlgMk_raw, IsLocalizedModule.map_LocalizedModules]
    exact congrArg (fun z ↦ LocalizedModule.mk z 1) (map_one φ)
  map_mul' x y := by
    rcases x with ⟨u⟩; rcases y with ⟨v⟩
    induction u, v using LocalizedModule.induction_on₂ with
    | h r₁ r₂ s₁ s₂ =>
      apply LocAlg.ext
      change IsLocalizedModule.map p _ _ φ.toLinearMap
          (LocalizedModule.mk r₁ s₁ * LocalizedModule.mk r₂ s₂) =
        IsLocalizedModule.map p _ _ φ.toLinearMap (LocalizedModule.mk r₁ s₁) *
          IsLocalizedModule.map p _ _ φ.toLinearMap (LocalizedModule.mk r₂ s₂)
      rw [LocalizedModule.mk_mul_mk, IsLocalizedModule.map_LocalizedModules,
        IsLocalizedModule.map_LocalizedModules, IsLocalizedModule.map_LocalizedModules,
        LocalizedModule.mk_mul_mk]
      exact congrArg (fun z ↦ LocalizedModule.mk z (s₁ * s₂)) (map_mul φ r₁ r₂)
  map_zero' := LocAlg.ext (map_zero _)
  map_add' x y := LocAlg.ext (map_add _ x.raw y.raw)
  commutes' c := by
    induction c using Localization.induction_on with
    | H q =>
      rcases q with ⟨a, s⟩
      dsimp only
      rw [locAlg_algebraMap_mk, locAlg_algebraMap_mk]
      apply LocAlg.ext
      change IsLocalizedModule.map p _ _ φ.toLinearMap
          (LocalizedModule.mk (algebraMap A R a) s) =
        LocalizedModule.mk (algebraMap A S a) s
      rw [IsLocalizedModule.map_LocalizedModules]
      exact congrArg (fun z ↦ LocalizedModule.mk z s) (φ.commutes a)

@[simp]
theorem locAlgHom_mk {R S : Type u} [CommRing R] [CommRing S] [Algebra A R] [Algebra A S]
    (φ : R →ₐ[A] S) (r : R) (s : p) :
    locAlgHom p φ (locAlgMk p r s) = locAlgMk p (φ r) s :=
  LocAlg.ext (IsLocalizedModule.map_LocalizedModules p φ.toLinearMap r s)

theorem injective_locAlgHom {R S : Type u} [CommRing R] [CommRing S] [Algebra A R] [Algebra A S]
    {φ : R →ₐ[A] S} (hφ : Function.Injective φ) :
    Function.Injective (locAlgHom p φ) := by
  intro x y hxy
  apply LocAlg.ext
  exact IsLocalizedModule.map_injective p
    (LocalizedModule.mkLinearMap p R) (LocalizedModule.mkLinearMap p S)
    φ.toLinearMap hφ (congrArg LocAlg.raw hxy)

/-- Localize a `B`-linear map `f : E₁ →ₗ[B] E₂` to `LocalizedModule p E₁ →ₗ[LocAlg p B]
LocalizedModule p E₂`. -/
noncomputable def locModLinearMap {E₁ E₂ : Type u}
    [AddCommGroup E₁] [Module B E₁] [Module A E₁] [IsScalarTower A B E₁]
    [AddCommGroup E₂] [Module B E₂] [Module A E₂] [IsScalarTower A B E₂]
    (f : E₁ →ₗ[B] E₂) : LocalizedModule p E₁ →ₗ[LocAlg p B] LocalizedModule p E₂ where
  toFun := IsLocalizedModule.map p
    (LocalizedModule.mkLinearMap p E₁) (LocalizedModule.mkLinearMap p E₂) (f.restrictScalars A)
  map_add' := map_add _
  map_smul' x m := by
    rcases x with ⟨u⟩
    induction u using LocalizedModule.induction_on with
    | h b s =>
      induction m using LocalizedModule.induction_on with
      | h e t =>
        rw [RingHom.id_apply]
        change IsLocalizedModule.map p _ _ (f.restrictScalars A)
            (locAlgMk p b s • LocalizedModule.mk e t) =
          locAlgMk p b s •
            IsLocalizedModule.map p _ _ (f.restrictScalars A) (LocalizedModule.mk e t)
        rw [locAlgMk_smul_mk, IsLocalizedModule.map_LocalizedModules,
          IsLocalizedModule.map_LocalizedModules, locAlgMk_smul_mk]
        exact congrArg (fun z ↦ LocalizedModule.mk z (s * t)) (f.map_smul b e)

@[simp]
theorem locModLinearMap_mk {E₁ E₂ : Type u}
    [AddCommGroup E₁] [Module B E₁] [Module A E₁] [IsScalarTower A B E₁]
    [AddCommGroup E₂] [Module B E₂] [Module A E₂] [IsScalarTower A B E₂]
    (f : E₁ →ₗ[B] E₂) (e : E₁) (s : p) :
    locModLinearMap p f (LocalizedModule.mk e s) = LocalizedModule.mk (f e) s :=
  IsLocalizedModule.map_LocalizedModules p (f.restrictScalars A) e s

end LocModAction

/-! ### Localization of internal direct sums, standard graded algebras, and `𝔄(ℛ)` -/

section LocalizeGraded

variable {A : Type u} [CommRing A] (p : Submonoid A)

theorem mem_localized_iff_exists_mk {E : Type u} [AddCommGroup E] [Module A E]
    (M' : Submodule A E) (z : LocalizedModule p E) :
    z ∈ M'.localized p ↔ ∃ m ∈ M', ∃ s : p, LocalizedModule.mk m s = z := by
  rw [Submodule.mem_localized']
  refine exists_congr fun m ↦ and_congr_right fun _ ↦ exists_congr fun s ↦ ?_
  rw [← IsLocalizedModule.mk_eq_mk']

theorem isInternal_localized {ι : Type*} [DecidableEq ι] {E : Type u}
    [AddCommGroup E] [Module A E] {ℱ : ι → Submodule A E} (h : DirectSum.IsInternal ℱ) :
    DirectSum.IsInternal (fun i ↦ (ℱ i).localized p) := by
  classical
  let _ : DirectSum.Decomposition ℱ := h.chooseDecomposition
  let P : ∀ i : ι, E →ₗ[A] E := fun i ↦
    (ℱ i).subtype.comp ((DirectSum.component A ι (fun j ↦ ℱ j) i).comp
      (DirectSum.decomposeLinearEquiv ℱ).toLinearMap)
  let P_loc : ∀ i : ι, LocalizedModule p E →ₗ[A] LocalizedModule p E := fun i ↦
    IsLocalizedModule.map p (LocalizedModule.mkLinearMap p E) (LocalizedModule.mkLinearMap p E)
      (P i)
  have hP_mem : ∀ (i j : ι) (z : (ℱ j).localized p),
      P_loc i z.1 = if j = i then z.1 else 0 := by
    intro i j z
    rcases (mem_localized_iff_exists_mk p (ℱ j) z.1).mp z.2 with ⟨e, he, s, hmk⟩
    rw [← hmk, IsLocalizedModule.map_LocalizedModules]
    by_cases hji : j = i
    · subst hji; rw [ite_eq_left rfl]
      have hPe : P j e = e := DirectSum.decompose_of_mem_same ℱ he
      rw [hPe]
    · rw [ite_eq_right hji]
      have hPe : P i e = 0 := DirectSum.decompose_of_mem_ne ℱ he hji
      rw [hPe, LocalizedModule.zero_mk]
  refine ⟨fun u v huv ↦ ?_, fun z ↦ ?_⟩
  · refine DFinsupp.ext fun i ↦ Subtype.ext ?_
    have heval : ∀ w : ⨁ j : ι, (ℱ j).localized p,
        P_loc i (DirectSum.coeAddMonoidHom (fun j ↦ (ℱ j).localized p) w) = (w i).1 := by
      intro w
      induction w using DirectSum.induction_on with
      | zero => simp
      | of j x =>
        rw [DirectSum.coeAddMonoidHom_of, hP_mem]
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hji)]
      | add w₁ w₂ h₁ h₂ =>
        rw [map_add, map_add, h₁, h₂, DirectSum.add_apply, Submodule.coe_add]
    have hi := congrArg (P_loc i) huv
    rwa [heval, heval] at hi
  · induction z using LocalizedModule.induction_on with
    | h e s =>
      let mkS : E →ₗ[A] LocalizedModule p E :=
        (LocalizedModule.divBy s).comp (LocalizedModule.mkLinearMap p E)
      have hmkS : ∀ x : E, mkS x = LocalizedModule.mk x s := by
        intro x
        change LocalizedModule.divBy s (LocalizedModule.mk x 1) = LocalizedModule.mk x s
        rw [LocalizedModule.divBy_apply, LocalizedModule.liftOn_mk, one_mul]
      refine ⟨∑ i ∈ (DirectSum.decompose ℱ e).support,
        DirectSum.lof (Localization p) ι (fun j ↦ (ℱ j).localized p) i
          ⟨mkS (DirectSum.decompose ℱ e i : E),
            (mem_localized_iff_exists_mk p (ℱ i) _).mpr
              ⟨(DirectSum.decompose ℱ e i : E), (DirectSum.decompose ℱ e i).2, s,
                (hmkS _).symm⟩⟩, ?_⟩
      rw [map_sum]
      simp only [DirectSum.lof_eq_of, DirectSum.coeAddMonoidHom_of, ← hmkS e]
      conv_rhs => rw [← DirectSum.sum_support_decompose ℱ e, map_sum]

/-- Localized `ℕ`-grading on `LocAlg p B`. -/
@[expose]
noncomputable def locAlgGrade {B : Type u} [CommRing B] [Algebra A B]
    (ℬ : ℕ → Submodule A B) : ℕ → Submodule (Localization p) (LocAlg p B) :=
  fun n ↦ ((ℬ n).localized p).comap (locAlgRawLinearEquiv p B).toLinearMap

theorem mem_locAlgGrade {B : Type u} [CommRing B] [Algebra A B]
    (ℬ : ℕ → Submodule A B) (n : ℕ) (x : LocAlg p B) :
    x ∈ locAlgGrade p ℬ n ↔ ∃ b ∈ ℬ n, ∃ s : p, locAlgMk p b s = x := by
  change x.raw ∈ (ℬ n).localized p ↔ _
  rw [mem_localized_iff_exists_mk]
  refine exists_congr fun b ↦ and_congr_right fun _ ↦ exists_congr fun s ↦ ?_
  exact LocAlg.ext_iff.symm

/-- Canonical `GradedAlgebra` instance on `locAlgGrade p ℬ`. -/
noncomputable instance instGradedAlgebraLocAlgGrade {B : Type u} [CommRing B] [Algebra A B]
    (ℬ : ℕ → Submodule A B) [GradedAlgebra ℬ] : GradedAlgebra (locAlgGrade p ℬ) := by
  have hInt_raw : DirectSum.IsInternal (fun n ↦ (ℬ n).localized p) :=
    isInternal_localized p (DirectSum.Decomposition.isInternal ℬ)
  have hInt : DirectSum.IsInternal (locAlgGrade p ℬ) := by
    let toRaw : (⨁ n : ℕ, locAlgGrade p ℬ n) →+ (⨁ n : ℕ, (ℬ n).localized p) :=
      DirectSum.toAddMonoid fun n ↦
        (DirectSum.lof (Localization p) ℕ (fun m ↦ (ℬ m).localized p) n).toAddMonoidHom.comp
          { toFun z := ⟨z.1.raw, z.2⟩
            map_zero' := rfl
            map_add' _ _ := rfl }
    have hcoe_to : ∀ w : ⨁ n : ℕ, locAlgGrade p ℬ n,
        (DirectSum.coeAddMonoidHom (locAlgGrade p ℬ) w).raw =
          DirectSum.coeAddMonoidHom (fun n ↦ (ℬ n).localized p) (toRaw w) := by
      intro w
      induction w using DirectSum.induction_on with
      | zero => rfl
      | of n z => simp [toRaw, DirectSum.lof_eq_of]
      | add w₁ w₂ h₁ h₂ =>
        rw [map_add, map_add, map_add]
        exact congrArg₂ (· + ·) h₁ h₂
    refine ⟨fun u v huv ↦ ?_, fun x ↦ ?_⟩
    · have hraw_eq : toRaw u = toRaw v :=
        hInt_raw.1 (by rw [← hcoe_to, ← hcoe_to]; exact congrArg LocAlg.raw huv)
      refine DFinsupp.ext fun n ↦ Subtype.ext (LocAlg.ext ?_)
      have heval : ∀ w : ⨁ m : ℕ, locAlgGrade p ℬ m,
          ((toRaw w) n : LocalizedModule p B) = (w n).1.raw := by
        intro w
        induction w using DirectSum.induction_on with
        | zero => rfl
        | of m z =>
          simp only [toRaw, DirectSum.toAddMonoid_of, AddMonoidHom.comp_apply,
            AddMonoidHom.coe_mk, ZeroHom.coe_mk, LinearMap.toAddMonoidHom_coe,
            DirectSum.lof_eq_of]
          by_cases hmn : m = n
          · subst hmn; simp
          · simp [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hmn)]; rfl
        | add w₁ w₂ h₁ h₂ =>
          rw [map_add, DirectSum.add_apply, Submodule.coe_add, h₁, h₂]
          rfl
      have hn := congrArg (fun d : ⨁ m : ℕ, (ℬ m).localized p ↦ (d n).1) hraw_eq
      rwa [heval, heval] at hn
    · obtain ⟨w, hw⟩ := hInt_raw.2 x.raw
      let fromRaw : (⨁ n : ℕ, (ℬ n).localized p) →+ (⨁ n : ℕ, locAlgGrade p ℬ n) :=
        DirectSum.toAddMonoid fun n ↦
          (DirectSum.lof (Localization p) ℕ (fun m ↦ locAlgGrade p ℬ m) n).toAddMonoidHom.comp
            { toFun z := ⟨⟨z.1⟩, z.2⟩
              map_zero' := rfl
              map_add' _ _ := rfl }
      refine ⟨fromRaw w, LocAlg.ext ?_⟩
      have hcoe_from : ∀ d : ⨁ n : ℕ, (ℬ n).localized p,
          (DirectSum.coeAddMonoidHom (locAlgGrade p ℬ) (fromRaw d)).raw =
            DirectSum.coeAddMonoidHom (fun n ↦ (ℬ n).localized p) d := by
        intro d
        induction d using DirectSum.induction_on with
        | zero => rfl
        | of n z => simp [fromRaw, DirectSum.lof_eq_of]
        | add d₁ d₂ h₁ h₂ =>
          rw [map_add, map_add, map_add]
          exact congrArg₂ (· + ·) h₁ h₂
      rw [hcoe_from, hw]
  let _ : SetLike.GradedMonoid (locAlgGrade p ℬ) :=
    { one_mem := (mem_locAlgGrade p ℬ 0 1).mpr
        ⟨1, SetLike.GradedOne.one_mem, 1, (locAlg_one_eq_mk p B).symm⟩
      mul_mem := fun m n x y hx hy ↦ by
        rcases (mem_locAlgGrade p ℬ m x).mp hx with ⟨b₁, hb₁, s₁, rfl⟩
        rcases (mem_locAlgGrade p ℬ n y).mp hy with ⟨b₂, hb₂, s₂, rfl⟩
        exact (mem_locAlgGrade p ℬ (m + n) _).mpr
          ⟨b₁ * b₂, SetLike.GradedMul.mul_mem hb₁ hb₂, s₁ * s₂, (locAlgMk_mul p b₁ b₂ s₁ s₂).symm⟩ }
  exact DirectSum.IsInternal.gradedAlgebra hInt

/-- Localization of a standard `ℕ`-graded `A`-algebra at `p : Submonoid A` is standard graded over
`Localization p`. -/
theorem isStandardGraded_locAlgGrade {B : Type u} [CommRing B] [Algebra A B]
    (ℬ : ℕ → Submodule A B) [GradedAlgebra ℬ] [hSG : IsStandardGraded A ℬ] :
    IsStandardGraded (Localization p) (locAlgGrade p ℬ) := by
  refine (isStandardGraded_iff (locAlgGrade p ℬ)).mpr ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases (mem_locAlgGrade p ℬ 0 x).mp hx with ⟨b, hb, s, rfl⟩
    obtain ⟨a, ha⟩ := Algebra.mem_bot.mp (hSG.grade_zero_le b hb)
    rw [← ha, ← locAlg_algebraMap_mk]
    exact Algebra.mem_bot.mpr ⟨Localization.mk a s, rfl⟩
  · suffices hzero : ∀ c : Localization p,
        algebraMap (Localization p) (LocAlg p B) c = 0 → c = 0 by
      intro c₁ c₂ hc
      exact sub_eq_zero.mp (hzero (c₁ - c₂) (by rw [map_sub, hc, sub_self]))
    intro c
    induction c using Localization.induction_on with
    | H q =>
      rcases q with ⟨a, s⟩
      dsimp only
      intro hc0
      rw [locAlg_algebraMap_mk] at hc0
      have hmk0 : LocalizedModule.mk (algebraMap A B a) s = LocalizedModule.mk 0 1 := by
        rw [LocalizedModule.zero_mk]
        exact congrArg LocAlg.raw hc0
      obtain ⟨u, hu⟩ := LocalizedModule.mk_eq.mp hmk0
      simp only [Submonoid.smul_def, one_smul, smul_zero] at hu
      have hua : algebraMap A B ((u : A) * a) = algebraMap A B 0 := by
        rw [map_mul, map_zero, ← Algebra.smul_def]
        exact hu
      have hmul0 : (u : A) * a = 0 := hSG.injective_algebraMap hua
      have hzero_loc : (0 : Localization p) = Localization.mk 0 1 :=
        (Localization.mk_zero 1).symm
      rw [hzero_loc, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨u, by simp [hmul0]⟩
  · rw [eq_top_iff]
    rintro ⟨w⟩ -
    induction w using LocalizedModule.induction_on with
    | h b s =>
      have hsplit : (⟨LocalizedModule.mk b s⟩ : LocAlg p B) =
          algebraMap (Localization p) (LocAlg p B) (Localization.mk 1 s) * toLocAlg p B b := by
        rw [locAlg_algebraMap_mk, map_one]
        change locAlgMk p b s = locAlgMk p 1 s * locAlgMk p b 1
        rw [locAlgMk_mul, one_mul, mul_one]
      rw [hsplit]
      refine mul_mem (Subalgebra.algebraMap_mem _ _) ?_
      have hb_top : b ∈ Algebra.adjoin A (ℬ 1 : Set B) :=
        hSG.adjoin_grade_one ▸ Algebra.mem_top
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hb_top
      · intro y hy
        exact Algebra.subset_adjoin ((mem_locAlgGrade p ℬ 1 (toLocAlg p B y)).mpr ⟨y, hy, 1, rfl⟩)
      · intro a
        rw [toLocAlg_algebraMap]
        exact Subalgebra.algebraMap_mem _ _
      · intro y₁ y₂ _ _ h₁ h₂; rw [map_add]; exact add_mem h₁ h₂
      · intro y₁ y₂ _ _ h₁ h₂; rw [map_mul]; exact mul_mem h₁ h₂
  · have := hSG.finite_grade_one
    let e_sub : locAlgGrade p ℬ 1 ≃ₗ[Localization p] (ℬ 1).localized p :=
      { toFun z := ⟨z.1.raw, z.2⟩
        invFun z := ⟨⟨z.1⟩, z.2⟩
        left_inv _ := rfl
        right_inv _ := rfl
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
    exact Module.Finite.equiv (e_sub.trans ((ℬ 1).localizedEquiv p)).symm

/-- Localization preserves `InGMod`: if `E ∈ gmod(ℬ)`, then `LocalizedModule p E ∈
gmod(locAlgGrade p ℬ)`. -/
theorem inGMod_localized {B E : Type u} [CommRing B] [Algebra A B]
    {ℬ : ℕ → Submodule A B} [GradedAlgebra ℬ]
    [AddCommGroup E] [Module B E] [Module A E] [IsScalarTower A B E]
    {ℰ : ℤ → Submodule A E} (hE : InGMod ℬ ℰ) :
    InGMod (locAlgGrade p ℬ) (fun n ↦ (ℰ n).localized p) := by
  classical
  have hMod : IsGradedMod (locAlgGrade p ℬ) (fun n ↦ (ℰ n).localized p) := by
    refine (isGradedMod_iff _ _).mpr ⟨isInternal_localized p hE.isGradedMod.isInternal, ⟨?_⟩⟩
    intro m n r' x' hr' hx'
    rcases (mem_locAlgGrade p ℬ m r').mp hr' with ⟨b, hb, s, rfl⟩
    rcases (mem_localized_iff_exists_mk p (ℰ n) x').mp hx' with ⟨e, he, t, rfl⟩
    rw [nat_vadd_int, locAlgMk_smul_mk]
    exact (mem_localized_iff_exists_mk p (ℰ ((m : ℤ) + n)) _).mpr
      ⟨b • e, @SetLike.GradedSMul.smul_mem _ _ _ _ _ _ _ _ _ _ ℬ ℰ
        hE.isGradedMod.graded_smul m n b e hb he, s * t, rfl⟩
  have hFin : Module.Finite (LocAlg p B) (LocalizedModule p E) := by
    have := hE.finite
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := B) (M := E)
    refine ⟨⟨s.image (LocalizedModule.mkLinearMap p E), ?_⟩⟩
    rw [Finset.coe_image, eq_top_iff]
    rintro z -
    induction z using LocalizedModule.induction_on with
    | h e t =>
      have hsplit : LocalizedModule.mk e t =
          locAlgMk p (1 : B) t • LocalizedModule.mkLinearMap p E e := by
        change LocalizedModule.mk e t = locAlgMk p (1 : B) t • LocalizedModule.mk e 1
        rw [locAlgMk_smul_mk, one_smul B e, mul_one]
      rw [hsplit]
      clear hsplit
      refine Submodule.smul_mem _ _ ?_
      have he_mem : e ∈ Submodule.span B (s : Set E) := hs ▸ Submodule.mem_top
      induction he_mem using Submodule.span_induction with
      | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
      | smul b x _ hx =>
        have hsm : LocalizedModule.mkLinearMap p E (b • x) =
            toLocAlg p B b • LocalizedModule.mkLinearMap p E x := by
          change LocalizedModule.mk (b • x) 1 = locAlgMk p b 1 • LocalizedModule.mk x 1
          rw [locAlgMk_smul_mk (E := E), one_mul]
        rw [hsm]
        exact Submodule.smul_mem (Submodule.span (LocAlg p B) _) (toLocAlg p B b) hx
  exact InGMod.mk hMod hFin

/-- Localization preserves `IsGradedHom`. -/
theorem isGradedHom_locModLinearMap {B E₁ E₂ : Type u} [CommRing B] [Algebra A B]
    [AddCommGroup E₁] [Module B E₁] [Module A E₁] [IsScalarTower A B E₁]
    [AddCommGroup E₂] [Module B E₂] [Module A E₂] [IsScalarTower A B E₂]
    {ℰ₁ : ℤ → Submodule A E₁} {ℰ₂ : ℤ → Submodule A E₂}
    {f : E₁ →ₗ[B] E₂} (hf : IsGradedHom ℰ₁ ℰ₂ f) :
    IsGradedHom (fun n ↦ (ℰ₁ n).localized p) (fun n ↦ (ℰ₂ n).localized p)
      (locModLinearMap p f) := by
  rw [isGradedHom_iff]
  intro n z hz
  rcases (mem_localized_iff_exists_mk p (ℰ₁ n) z).mp hz with ⟨e, he, s, rfl⟩
  rw [locModLinearMap_mk]
  exact (mem_localized_iff_exists_mk p (ℰ₂ n) _).mpr
    ⟨f e, (isGradedHom_iff _ _ _).mp hf n e he, s, rfl⟩

/-- Localization preserves `InCatA1`. -/
theorem inCatA1_localized {R Y : Type u} [CommRing R] [Algebra A R]
    {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ]
    [AddCommGroup Y] [Module R Y] [Module A Y] [IsScalarTower A R Y]
    {𝒴 : ℤ → Submodule A Y} (hY : InCatA1 ℛ 𝒴) :
    InCatA1 (locAlgGrade p ℛ) (fun n ↦ (𝒴 n).localized p) := by
  rcases inCatA1_iff.mp hY with
    ⟨hY_mod, S, hCR_S, hAlg_S, 𝒮, hGA_S, hSG_S, φ, hφ_inj, hφ_gr,
      M, hACG_M, hMod_M, hModA_M, hST_M, ℳ,
      N, hACG_N, hMod_N, hModA_N, hST_N, 𝒩,
      hM, hN, ι, hι_inj, hι_gr, e, he⟩
  have hmaps_A :
      ∃ (ιA : M →ₗ[A] N) (qA : N →ₗ[A] Y),
        Function.Injective ιA ∧
        Function.Surjective qA ∧
        Function.Exact ιA qA ∧
        (∀ n : ℤ, ∀ m ∈ ℳ n, ιA m ∈ 𝒩 n) ∧
        (∀ n : ℤ, ∀ v ∈ 𝒩 n, qA v ∈ 𝒴 n) ∧
        (∀ (r : R) (m : M), ιA (r • m) = φ r • ιA m) ∧
        (∀ (r : R) (v : N), qA (φ r • v) = r • qA v) := by
    let _ : Module R N := Module.compHom N φ.toRingHom
    have _ : IsScalarTower A R N :=
      ⟨fun a r v ↦ by change φ (a • r) • v = a • (φ r • v); rw [map_smul, smul_assoc]⟩
    have _ : IsGradedMod ℛ ℳ := hM.isGradedMod
    have _ : IsGradedMod ℛ 𝒩 :=
      ⟨hN.isGradedMod.isInternal, ⟨fun m n r v hr hv ↦
        @SetLike.GradedSMul.smul_mem _ _ _ _ _ _ _ _ _ _ 𝒮 𝒩 hN.isGradedMod.graded_smul m n
          (φ r) v (hφ_gr m r hr) hv⟩⟩
    have _ : IsGradedMod ℛ (quotientGrade 𝒩 (LinearMap.range ι)) :=
      isGradedMod_quotientGrade (IsHomogeneousSubmodule.range hι_gr)
    let q : N →ₗ[R] Y := e.toLinearMap.comp (LinearMap.range ι).mkQ
    have hq_gr : IsGradedHom 𝒩 𝒴 q :=
      he.toGradedHom.comp (isGradedHom_mkQ 𝒩 (LinearMap.range ι))
    exact ⟨ι.restrictScalars A, q.restrictScalars A, hι_inj,
      e.surjective.comp (Submodule.mkQ_surjective _),
      LinearMap.exact_iff.mpr (by ext v; simp [q]; rfl),
      (isGradedHom_iff ℳ 𝒩 ι).mp hι_gr,
      (isGradedHom_iff 𝒩 𝒴 q).mp hq_gr,
      fun r m ↦ ι.map_smul r m,
      fun r v ↦ q.map_smul r v⟩
  obtain ⟨ιA, qA, hι_inj', hq_surj, hιq_ex, hι_gr', hq_gr', hι_smul, hq_smul⟩ := hmaps_A
  have hModY_p : IsGradedMod (locAlgGrade p ℛ) (fun n ↦ (𝒴 n).localized p) := by
    refine (isGradedMod_iff _ _).mpr ⟨isInternal_localized p hY_mod.isInternal, ⟨?_⟩⟩
    intro m n r' y' hr' hy'
    rcases (mem_locAlgGrade p ℛ m r').mp hr' with ⟨r, hr, s, rfl⟩
    rcases (mem_localized_iff_exists_mk p (𝒴 n) y').mp hy' with ⟨y, hy, t, rfl⟩
    rw [nat_vadd_int, locAlgMk_smul_mk]
    exact (mem_localized_iff_exists_mk p (𝒴 ((m : ℤ) + n)) _).mpr
      ⟨r • y, @SetLike.GradedSMul.smul_mem _ _ _ _ _ _ _ _ _ _ ℛ 𝒴
        hY_mod.graded_smul m n r y hr hy, s * t, rfl⟩
  have hM_p : InGMod (locAlgGrade p ℛ) (fun n ↦ (ℳ n).localized p) := inGMod_localized p hM
  have hN_p : InGMod (locAlgGrade p 𝒮) (fun n ↦ (𝒩 n).localized p) := inGMod_localized p hN
  let φ_p : LocAlg p R →ₐ[Localization p] LocAlg p S := locAlgHom p φ
  have hφ_p_inj : Function.Injective φ_p := injective_locAlgHom p hφ_inj
  have hφ_p_gr : ∀ m : ℕ, ∀ r' ∈ locAlgGrade p ℛ m, φ_p r' ∈ locAlgGrade p 𝒮 m := by
    intro m r' hr'
    rcases (mem_locAlgGrade p ℛ m r').mp hr' with ⟨r, hr, s, rfl⟩
    rw [locAlgHom_mk]
    exact (mem_locAlgGrade p 𝒮 m _).mpr ⟨φ r, hφ_gr m r hr, s, rfl⟩
  let _ : Module (LocAlg p R) (LocalizedModule p N) :=
    Module.compHom (LocalizedModule p N) φ_p.toRingHom
  have hcomp_smul : ∀ (r' : LocAlg p R) (z : LocalizedModule p N),
      r' • z = (φ_p r') • z := fun _ _ ↦ rfl
  have _ : IsScalarTower (Localization p) (LocAlg p R) (LocalizedModule p N) :=
    ⟨fun c r' z ↦ by rw [hcomp_smul, hcomp_smul, map_smul, smul_assoc]⟩
  let ι_p : LocalizedModule p M →ₗ[LocAlg p R] LocalizedModule p N :=
    { toFun := IsLocalizedModule.map p
        (LocalizedModule.mkLinearMap p M) (LocalizedModule.mkLinearMap p N) ιA
      map_add' := map_add _
      map_smul' := fun x m ↦ by
        rcases x with ⟨u⟩
        induction u using LocalizedModule.induction_on with
        | h r s =>
          induction m using LocalizedModule.induction_on with
          | h v t =>
            rw [RingHom.id_apply, hcomp_smul]
            change IsLocalizedModule.map p _ _ ιA (locAlgMk p r s • LocalizedModule.mk v t) =
              (φ_p (locAlgMk p r s)) • IsLocalizedModule.map p _ _ ιA (LocalizedModule.mk v t)
            rw [locAlgHom_mk, locAlgMk_smul_mk, IsLocalizedModule.map_LocalizedModules,
              IsLocalizedModule.map_LocalizedModules, locAlgMk_smul_mk]
            exact congrArg (fun z ↦ LocalizedModule.mk z (s * t)) (hι_smul r v) }
  have hι_p_inj : Function.Injective ι_p :=
    IsLocalizedModule.map_injective p _ _ ιA hι_inj'
  have hι_p_gr : IsGradedHom (fun n ↦ (ℳ n).localized p) (fun n ↦ (𝒩 n).localized p) ι_p := by
    rw [isGradedHom_iff]
    intro n z hz
    rcases (mem_localized_iff_exists_mk p (ℳ n) z).mp hz with ⟨m, hm, s, rfl⟩
    change IsLocalizedModule.map p _ _ ιA (LocalizedModule.mk m s) ∈ _
    rw [IsLocalizedModule.map_LocalizedModules]
    exact (mem_localized_iff_exists_mk p (𝒩 n) _).mpr ⟨ιA m, hι_gr' n m hm, s, rfl⟩
  let q_p : LocalizedModule p N →ₗ[LocAlg p R] LocalizedModule p Y :=
    { toFun := IsLocalizedModule.map p
        (LocalizedModule.mkLinearMap p N) (LocalizedModule.mkLinearMap p Y) qA
      map_add' := map_add _
      map_smul' := fun x z ↦ by
        rcases x with ⟨u⟩
        induction u using LocalizedModule.induction_on with
        | h r s =>
          induction z using LocalizedModule.induction_on with
          | h v t =>
            rw [RingHom.id_apply, hcomp_smul]
            change IsLocalizedModule.map p _ _ qA
                ((φ_p (locAlgMk p r s)) • LocalizedModule.mk v t) =
              locAlgMk p r s • IsLocalizedModule.map p _ _ qA (LocalizedModule.mk v t)
            rw [locAlgHom_mk, locAlgMk_smul_mk, IsLocalizedModule.map_LocalizedModules,
              IsLocalizedModule.map_LocalizedModules, locAlgMk_smul_mk]
            exact congrArg (fun w ↦ LocalizedModule.mk w (s * t)) (hq_smul r v) }
  have hq_p_surj : Function.Surjective q_p :=
    IsLocalizedModule.map_surjective p _ _ qA hq_surj
  have hker_eq : LinearMap.ker q_p = LinearMap.range ι_p := by
    have hex_p := LocalizedModule.map_exact p ιA qA hιq_ex
    ext z
    exact hex_p z
  let e_p : (LocalizedModule p N ⧸ LinearMap.range ι_p) ≃ₗ[LocAlg p R] LocalizedModule p Y :=
    (Submodule.quotEquivOfEq _ _ hker_eq.symm).trans
      (LinearMap.quotKerEquivOfSurjective q_p hq_p_surj)
  have _ : IsGradedMod (locAlgGrade p ℛ) (fun n ↦ (ℳ n).localized p) := hM_p.isGradedMod
  have _ : IsGradedMod (locAlgGrade p ℛ) (fun n ↦ (𝒩 n).localized p) :=
    ⟨hN_p.isGradedMod.isInternal, ⟨fun m n r' v' hr' hv' ↦
      @SetLike.GradedSMul.smul_mem _ _ _ _ _ _ _ _ _ _ (locAlgGrade p 𝒮)
        (fun k ↦ (𝒩 k).localized p) hN_p.isGradedMod.graded_smul m n
        (φ_p r') v' (hφ_p_gr m r' hr') hv'⟩⟩
  have _ : IsGradedMod (locAlgGrade p ℛ)
      (quotientGrade (fun n ↦ (𝒩 n).localized p) (LinearMap.range ι_p)) :=
    isGradedMod_quotientGrade (IsHomogeneousSubmodule.range hι_p_gr)
  have he_p_gr : IsGradedHom (quotientGrade (fun n ↦ (𝒩 n).localized p) (LinearMap.range ι_p))
      (fun n ↦ (𝒴 n).localized p) e_p.toLinearMap := by
    rw [isGradedHom_iff]
    rintro n w hw
    rcases mem_quotientGrade.mp hw with ⟨z, hz, rfl⟩
    rcases (mem_localized_iff_exists_mk p (𝒩 n) z).mp hz with ⟨v, hv, s, rfl⟩
    change IsLocalizedModule.map p _ _ qA (LocalizedModule.mk v s) ∈ _
    rw [IsLocalizedModule.map_LocalizedModules]
    exact (mem_localized_iff_exists_mk p (𝒴 n) _).mpr ⟨qA v, hq_gr' n v hv, s, rfl⟩
  rw [inCatA1_iff]
  exact ⟨hModY_p, LocAlg p S, inferInstance, inferInstance, locAlgGrade p 𝒮,
    inferInstance, isStandardGraded_locAlgGrade p 𝒮, φ_p, hφ_p_inj, hφ_p_gr,
    LocalizedModule p M, inferInstance, inferInstance, inferInstance, inferInstance,
    fun n ↦ (ℳ n).localized p,
    LocalizedModule p N, inferInstance, inferInstance, inferInstance, inferInstance,
    fun n ↦ (𝒩 n).localized p,
    hM_p, hN_p, ι_p, hι_p_inj, hι_p_gr, e_p,
    IsGradedEquiv.of_linearEquiv (ℛ := locAlgGrade p ℛ) e_p he_p_gr⟩

/-- Localization preserves `InCatA`: if `X ∈ 𝔄(ℛ)`, then `LocalizedModule p X ∈
𝔄(locAlgGrade p ℛ)`. -/
theorem inCatA_localized {R X : Type u} [CommRing R] [Algebra A R]
    {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    {𝒳 : ℤ → Submodule A X} (hX : InCatA ℛ 𝒳) :
    InCatA (locAlgGrade p ℛ) (fun n ↦ (𝒳 n).localized p) := by
  rcases inCatA2_iff.mp (inCatA_iff.mp hX) with
    ⟨hX_mod, Y, _, _, _, _, 𝒴, D, _, _, _, _, 𝒟, hY, hD, f, g, hf_gr, hg_gr,
      hf_inj, hg_surj, hfg_ex⟩
  have hModX_p : IsGradedMod (locAlgGrade p ℛ) (fun n ↦ (𝒳 n).localized p) := by
    refine (isGradedMod_iff _ _).mpr ⟨isInternal_localized p hX_mod.isInternal, ⟨?_⟩⟩
    intro m n r' x' hr' hx'
    rcases (mem_locAlgGrade p ℛ m r').mp hr' with ⟨r, hr, s, rfl⟩
    rcases (mem_localized_iff_exists_mk p (𝒳 n) x').mp hx' with ⟨x, hx, t, rfl⟩
    rw [nat_vadd_int, locAlgMk_smul_mk]
    exact (mem_localized_iff_exists_mk p (𝒳 ((m : ℤ) + n)) _).mpr
      ⟨r • x, @SetLike.GradedSMul.smul_mem _ _ _ _ _ _ _ _ _ _ ℛ 𝒳
        hX_mod.graded_smul m n r x hr hx, s * t, rfl⟩
  let f_p := locModLinearMap p f
  let g_p := locModLinearMap p g
  have hf_p_inj : Function.Injective f_p :=
    IsLocalizedModule.map_injective p _ _ (f.restrictScalars A) hf_inj
  have hg_p_surj : Function.Surjective g_p :=
    IsLocalizedModule.map_surjective p _ _ (g.restrictScalars A) hg_surj
  have hfg_p_ex : Function.Exact f_p g_p :=
    LocalizedModule.map_exact p (f.restrictScalars A) (g.restrictScalars A) hfg_ex
  rw [inCatA_iff, inCatA2_iff]
  exact ⟨hModX_p,
    LocalizedModule p Y, inferInstance, inferInstance, inferInstance, inferInstance,
    fun n ↦ (𝒴 n).localized p,
    LocalizedModule p D, inferInstance, inferInstance, inferInstance, inferInstance,
    fun n ↦ (𝒟 n).localized p,
    inCatA1_localized p hY, inGMod_localized p hD, f_p, g_p,
    isGradedHom_locModLinearMap p hf_gr, isGradedHom_locModLinearMap p hg_gr,
    hf_p_inj, hg_p_surj, hfg_p_ex⟩

end LocalizeGraded

end Papers.arxiv_2401_02751
