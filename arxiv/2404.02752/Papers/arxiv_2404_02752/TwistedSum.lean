module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinxiu Sun, Qianwen Zhu, "Non-abelian
   extensions of relative Rota-Baxter Lie algebras and Wells type exact sequences",
   arXiv:2404.02752, https://arxiv.org/abs/2404.02752. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02752.NonAbelianCocycle

/-!
# Twisted Sums of Relative Rota–Baxter Lie Algebras

This module formalizes the twisted semidirect relative Rota–Baxter Lie algebra
`𝒜 ⊕_{(ω, ϖ, χ)} ℬ` (`Ws.tex:560-589`, `arXiv:2404.02752`): Proposition `LY` characterizing
when the twisted bracket `[·, ·]_ω`, twisted module action `ρ_ϖ`, and twisted operator `T_χ`
form a relative Rota–Baxter Lie algebra (`twisted_isRelRotaBaxter_iff`), the bundled Lie algebra,
Lie module, and operator `TwistedAlg`, `TwistedMod`, `twistedOp` attached to any
`NonAbelianTwoCocycle`, and the isomorphism induced by an equivalence of non-abelian `2`-cocycles
(`twistedEquivOfCocycleEquiv`).

## Main declarations

* `Papers.arxiv_2404_02752.RawTwistedAlg`, `RawTwistedMod`, `rawTwistedOp`: unbundled twisted
  sum carriers carrying the twisted bracket, action, and operator.
* `Papers.arxiv_2404_02752.twisted_isRelRotaBaxter_iff`: Proposition `LY` proving equivalence
  with `IsNonAbelianTwoCocycle`.
* `Papers.arxiv_2404_02752.TwistedAlg`, `TwistedMod`, `twistedOp`: bundled relative
  Rota–Baxter Lie algebra attached to a `NonAbelianTwoCocycle`.
* `Papers.arxiv_2404_02752.twistedEquivOfCocycleEquiv`: isomorphism of twisted sums induced by
  an equivalence of non-abelian `2`-cocycles.

## Source correspondence

In `Ws.tex`:
* `NLts0`–`NLts2`, `LY`: `RawTwistedAlg`, `RawTwistedMod`, `rawTwistedOp`,
  `twisted_isRelRotaBaxter_iff`, `TwistedAlg`, `TwistedMod`, `twistedOp`.
* `Ws.tex:793-796`: `twistedEquivOfCocycleEquiv`.

## Formalization Notes

* `Ws.tex:569-576`: Proposition `LY` holds under the repaired cocycle axioms
  `IsNonAbelianTwoCocycle`, which include `ω x x = 0`, `ρ_B x ∈ Der(B)`, and `μ v ∈ Z¹(B, M)`.
-/

public section

namespace Papers.arxiv_2404_02752

open LieAlgebra.RelRotaBaxter

section RawTwisted

section RawTwistedCarrier

variable {R A V B M : Type*} [CommRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V]
  [AddCommGroup B] [Module R B] [AddCommGroup M] [Module R M]

/-- Underlying carrier `A ⊕ B` equipped with the raw twisted bracket `[·, ·]_ω`. -/
@[ext]
structure RawTwistedAlg (ω : A →ₗ[R] A →ₗ[R] B) (ρB : A →ₗ[R] Module.End R B) where
  /-- Base coordinate in `A`. -/
  fst : A
  /-- Fiber coordinate in `B`. -/
  snd : B

namespace RawTwistedAlg

variable {ω : A →ₗ[R] A →ₗ[R] B} {ρB : A →ₗ[R] Module.End R B}

/-- Underlying product equivalence for `RawTwistedAlg`. -/
@[expose] def toEquiv (ω : A →ₗ[R] A →ₗ[R] B) (ρB : A →ₗ[R] Module.End R B) :
    RawTwistedAlg ω ρB ≃ A × B where
  toFun u := (u.fst, u.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instAddCommGroup : AddCommGroup (RawTwistedAlg ω ρB) := (toEquiv ω ρB).addCommGroup

instance instModule : Module R (RawTwistedAlg ω ρB) :=
  { toEquiv ω ρB with map_add' := fun _ _ ↦ rfl : RawTwistedAlg ω ρB ≃+ A × B }.module R

@[simp, grind =] theorem zero_fst : (0 : RawTwistedAlg ω ρB).fst = 0 := by rfl
@[simp, grind =] theorem zero_snd : (0 : RawTwistedAlg ω ρB).snd = 0 := by rfl
@[simp, grind =] theorem add_fst (u v : RawTwistedAlg ω ρB) :
    (u + v).fst = u.fst + v.fst := by rfl
@[simp, grind =] theorem add_snd (u v : RawTwistedAlg ω ρB) :
    (u + v).snd = u.snd + v.snd := by rfl
@[simp, grind =] theorem neg_fst (u : RawTwistedAlg ω ρB) : (-u).fst = -u.fst := by rfl
@[simp, grind =] theorem neg_snd (u : RawTwistedAlg ω ρB) : (-u).snd = -u.snd := by rfl
@[simp, grind =] theorem sub_fst (u v : RawTwistedAlg ω ρB) :
    (u - v).fst = u.fst - v.fst := by rfl
@[simp, grind =] theorem sub_snd (u v : RawTwistedAlg ω ρB) :
    (u - v).snd = u.snd - v.snd := by rfl
@[simp, grind =] theorem smul_fst (r : R) (u : RawTwistedAlg ω ρB) :
    (r • u).fst = r • u.fst := by rfl
@[simp, grind =] theorem smul_snd (r : R) (u : RawTwistedAlg ω ρB) :
    (r • u).snd = r • u.snd := by rfl

end RawTwistedAlg

/-- Underlying carrier `V ⊕ M` equipped with the raw twisted action `ρ_ϖ`. -/
@[ext]
structure RawTwistedMod (ϖ : A →ₗ[R] V →ₗ[R] M) (μ : V →ₗ[R] B →ₗ[R] M)
    (ρM : A →ₗ[R] Module.End R M) where
  /-- Base coordinate in `V`. -/
  fst : V
  /-- Fiber coordinate in `M`. -/
  snd : M

namespace RawTwistedMod

variable {ϖ : A →ₗ[R] V →ₗ[R] M} {μ : V →ₗ[R] B →ₗ[R] M} {ρM : A →ₗ[R] Module.End R M}

/-- Underlying product equivalence for `RawTwistedMod`. -/
@[expose] def toEquiv (ϖ : A →ₗ[R] V →ₗ[R] M) (μ : V →ₗ[R] B →ₗ[R] M)
    (ρM : A →ₗ[R] Module.End R M) : RawTwistedMod ϖ μ ρM ≃ V × M where
  toFun u := (u.fst, u.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instAddCommGroup : AddCommGroup (RawTwistedMod ϖ μ ρM) := (toEquiv ϖ μ ρM).addCommGroup

instance instModule : Module R (RawTwistedMod ϖ μ ρM) :=
  { toEquiv ϖ μ ρM with map_add' := fun _ _ ↦ rfl : RawTwistedMod ϖ μ ρM ≃+ V × M }.module R

@[simp, grind =] theorem zero_fst : (0 : RawTwistedMod ϖ μ ρM).fst = 0 := by rfl
@[simp, grind =] theorem zero_snd : (0 : RawTwistedMod ϖ μ ρM).snd = 0 := by rfl
@[simp, grind =] theorem add_fst (u v : RawTwistedMod ϖ μ ρM) :
    (u + v).fst = u.fst + v.fst := by rfl
@[simp, grind =] theorem add_snd (u v : RawTwistedMod ϖ μ ρM) :
    (u + v).snd = u.snd + v.snd := by rfl
@[simp, grind =] theorem neg_fst (u : RawTwistedMod ϖ μ ρM) : (-u).fst = -u.fst := by rfl
@[simp, grind =] theorem neg_snd (u : RawTwistedMod ϖ μ ρM) : (-u).snd = -u.snd := by rfl
@[simp, grind =] theorem sub_fst (u v : RawTwistedMod ϖ μ ρM) :
    (u - v).fst = u.fst - v.fst := by rfl
@[simp, grind =] theorem sub_snd (u v : RawTwistedMod ϖ μ ρM) :
    (u - v).snd = u.snd - v.snd := by rfl
@[simp, grind =] theorem smul_fst (r : R) (u : RawTwistedMod ϖ μ ρM) :
    (r • u).fst = r • u.fst := by rfl
@[simp, grind =] theorem smul_snd (r : R) (u : RawTwistedMod ϖ μ ρM) :
    (r • u).snd = r • u.snd := by rfl

end RawTwistedMod

/-- The raw twisted operator `T_χ(v + m) = T v + (S m + χ v)`. -/
def rawTwistedOp (T : V →ₗ[R] A) (S : M →ₗ[R] B)
    (ω : A →ₗ[R] A →ₗ[R] B) (ρB : A →ₗ[R] Module.End R B)
    (ϖ : A →ₗ[R] V →ₗ[R] M) (μ : V →ₗ[R] B →ₗ[R] M) (ρM : A →ₗ[R] Module.End R M)
    (χ : V →ₗ[R] B) : RawTwistedMod ϖ μ ρM →ₗ[R] RawTwistedAlg ω ρB where
  toFun u := ⟨T u.fst, S u.snd + χ u.fst⟩
  map_add' _ _ := RawTwistedAlg.ext (map_add T _ _) (by simp [map_add]; abel)
  map_smul' _ _ := RawTwistedAlg.ext (map_smul T _ _) (by simp [map_smul, smul_add])

@[simp, grind =]
theorem rawTwistedOp_fst (T : V →ₗ[R] A) (S : M →ₗ[R] B)
    (ω : A →ₗ[R] A →ₗ[R] B) (ρB : A →ₗ[R] Module.End R B)
    (ϖ : A →ₗ[R] V →ₗ[R] M) (μ : V →ₗ[R] B →ₗ[R] M) (ρM : A →ₗ[R] Module.End R M)
    (χ : V →ₗ[R] B) (u : RawTwistedMod ϖ μ ρM) :
    (rawTwistedOp T S ω ρB ϖ μ ρM χ u).fst = T u.fst := by rfl

@[simp, grind =]
theorem rawTwistedOp_snd (T : V →ₗ[R] A) (S : M →ₗ[R] B)
    (ω : A →ₗ[R] A →ₗ[R] B) (ρB : A →ₗ[R] Module.End R B)
    (ϖ : A →ₗ[R] V →ₗ[R] M) (μ : V →ₗ[R] B →ₗ[R] M) (ρM : A →ₗ[R] Module.End R M)
    (χ : V →ₗ[R] B) (u : RawTwistedMod ϖ μ ρM) :
    (rawTwistedOp T S ω ρB ϖ μ ρM χ u).snd = S u.snd + χ u.fst := by rfl

end RawTwistedCarrier

section RawTwistedBracket

variable {R A V B M : Type*} [CommRing R]
  [LieRing A] [LieAlgebra R A] [AddCommGroup V] [Module R V]
  [LieRing B] [LieAlgebra R B] [AddCommGroup M] [Module R M]

namespace RawTwistedAlg

variable {ω : A →ₗ[R] A →ₗ[R] B} {ρB : A →ₗ[R] Module.End R B}

/-- The raw twisted bracket `[x + a, y + b]_ω`. -/
instance instBracket : Bracket (RawTwistedAlg ω ρB) (RawTwistedAlg ω ρB) where
  bracket u v :=
    ⟨⁅u.fst, v.fst⁆, ω u.fst v.fst + ρB u.fst v.snd - ρB v.fst u.snd + ⁅u.snd, v.snd⁆⟩

@[simp, grind =]
theorem lie_fst (u v : RawTwistedAlg ω ρB) : ⁅u, v⁆.fst = ⁅u.fst, v.fst⁆ := by rfl

@[simp, grind =]
theorem lie_snd (u v : RawTwistedAlg ω ρB) :
    ⁅u, v⁆.snd =
      ω u.fst v.fst + ρB u.fst v.snd - ρB v.fst u.snd + ⁅u.snd, v.snd⁆ := by rfl

theorem add_lie_raw (u v w : RawTwistedAlg ω ρB) : ⁅u + v, w⁆ = ⁅u, w⁆ + ⁅v, w⁆ := by
  ext
  · simp [add_lie]
  · simp; abel

theorem lie_add_raw (u v w : RawTwistedAlg ω ρB) : ⁅u, v + w⁆ = ⁅u, v⁆ + ⁅u, w⁆ := by
  ext
  · simp [lie_add]
  · simp; abel

theorem lie_smul_raw (r : R) (u v : RawTwistedAlg ω ρB) : ⁅u, r • v⁆ = r • ⁅u, v⁆ := by
  ext <;> simp [lie_smul, smul_add, smul_sub]

end RawTwistedAlg

namespace RawTwistedMod

variable {ω : A →ₗ[R] A →ₗ[R] B} {ρB : A →ₗ[R] Module.End R B}
  {ϖ : A →ₗ[R] V →ₗ[R] M} {μ : V →ₗ[R] B →ₗ[R] M} {ρM : A →ₗ[R] Module.End R M}
  [LieRingModule A V] [LieRingModule B M]

/-- The raw twisted action `ρ_ϖ(x + a)(v + m)`. -/
instance instBracket : Bracket (RawTwistedAlg ω ρB) (RawTwistedMod ϖ μ ρM) where
  bracket x v :=
    ⟨⁅x.fst, v.fst⁆, ρM x.fst v.snd - μ v.fst x.snd + ϖ x.fst v.fst + ⁅x.snd, v.snd⁆⟩

@[simp, grind =]
theorem lie_fst (x : RawTwistedAlg ω ρB) (v : RawTwistedMod ϖ μ ρM) :
    ⁅x, v⁆.fst = ⁅x.fst, v.fst⁆ := by rfl

@[simp, grind =]
theorem lie_snd (x : RawTwistedAlg ω ρB) (v : RawTwistedMod ϖ μ ρM) :
    ⁅x, v⁆.snd =
      ρM x.fst v.snd - μ v.fst x.snd + ϖ x.fst v.fst + ⁅x.snd, v.snd⁆ := by rfl

theorem add_lie_raw (x y : RawTwistedAlg ω ρB) (v : RawTwistedMod ϖ μ ρM) :
    ⁅x + y, v⁆ = ⁅x, v⁆ + ⁅y, v⁆ := by
  ext
  · simp [add_lie]
  · simp; abel

theorem lie_add_raw (x : RawTwistedAlg ω ρB) (u v : RawTwistedMod ϖ μ ρM) :
    ⁅x, u + v⁆ = ⁅x, u⁆ + ⁅x, v⁆ := by
  ext
  · simp [lie_add]
  · simp; abel

theorem smul_lie_raw [LieModule R A V] [LieModule R B M]
    (r : R) (x : RawTwistedAlg ω ρB) (v : RawTwistedMod ϖ μ ρM) :
    ⁅r • x, v⁆ = r • ⁅x, v⁆ := by
  ext <;> simp [smul_lie, smul_add, smul_sub]

theorem lie_smul_raw [LieModule R A V] [LieModule R B M]
    (r : R) (x : RawTwistedAlg ω ρB) (v : RawTwistedMod ϖ μ ρM) :
    ⁅x, r • v⁆ = r • ⁅x, v⁆ := by
  ext <;> simp [lie_smul, smul_add, smul_sub]

end RawTwistedMod

end RawTwistedBracket

end RawTwisted

section TwistedEquivProps

variable {R A V B M : Type*} [CommRing R]
  [LieRing A] [LieAlgebra R A] [AddCommGroup V] [Module R V] [LieRingModule A V]
  [LieRing B] [LieAlgebra R B] [AddCommGroup M] [Module R M] [LieRingModule B M]

private lemma twistedAlg_lie_iff (ω : A →ₗ[R] A →ₗ[R] B) (ρB : A →ₗ[R] Module.End R B) :
    ((∀ u : RawTwistedAlg ω ρB, ⁅u, u⁆ = 0) ∧
      (∀ u v w : RawTwistedAlg ω ρB, ⁅u, ⁅v, w⁆⁆ = ⁅⁅u, v⁆, w⁆ + ⁅v, ⁅u, w⁆⁆)) ↔
      (∀ x : A, ω x x = 0) ∧
      (∀ (x y : A) (a : B), ρB x (ρB y a) - ρB y (ρB x a) - ρB ⁅x, y⁆ a = ⁅ω x y, a⁆) ∧
      (∀ x y z : A,
        ρB x (ω y z) + ρB y (ω z x) + ρB z (ω x y) =
          ω ⁅x, y⁆ z + ω ⁅y, z⁆ x + ω ⁅z, x⁆ y) ∧
      (∀ (x : A) (a b : B), ρB x ⁅a, b⁆ = ⁅ρB x a, b⁆ + ⁅a, ρB x b⁆) := by
  constructor
  · rintro ⟨hself, hjac⟩
    have h1 : ∀ x : A, ω x x = 0 := fun x ↦ by
      simpa using congrArg RawTwistedAlg.snd (hself ⟨x, 0⟩)
    have hskew : ∀ x y : A, ω x y = -ω y x := fun x y ↦ by
      have ha := h1 (x + y)
      simp only [map_add, LinearMap.add_apply, h1, zero_add, add_zero] at ha
      rw [add_comm] at ha
      exact eq_neg_of_add_eq_zero_left ha
    refine ⟨h1, ?_, ?_, ?_⟩
    · intro x y a
      have h := congrArg RawTwistedAlg.snd (hjac ⟨x, 0⟩ ⟨y, 0⟩ ⟨0, a⟩)
      simp only [RawTwistedAlg.lie_fst, RawTwistedAlg.lie_snd, RawTwistedAlg.add_snd,
        map_zero, LinearMap.zero_apply, lie_zero, zero_lie, add_zero, sub_zero, zero_add] at h
      rw [h]; abel
    · intro x y z
      have h := congrArg RawTwistedAlg.snd (hjac ⟨x, 0⟩ ⟨y, 0⟩ ⟨z, 0⟩)
      simp only [RawTwistedAlg.lie_fst, RawTwistedAlg.lie_snd, RawTwistedAlg.add_snd,
        map_zero, lie_zero, zero_lie, add_zero, sub_zero] at h
      have s1 : ω x ⁅y, z⁆ = -ω ⁅y, z⁆ x := hskew _ _
      have s2 : ω y ⁅x, z⁆ = ω ⁅z, x⁆ y := by
        rw [← lie_skew x z, map_neg, hskew y ⁅z, x⁆, neg_neg]
      have s3 : ω x z = -ω z x := hskew x z
      rw [s1, s2, s3, map_neg] at h
      rw [← sub_eq_zero] at h
      exact eq_of_sub_eq_zero (by convert h using 1; abel)
    · intro x a b
      have h := congrArg RawTwistedAlg.snd (hjac ⟨x, 0⟩ ⟨0, a⟩ ⟨0, b⟩)
      simp only [RawTwistedAlg.lie_fst, RawTwistedAlg.lie_snd, RawTwistedAlg.add_snd,
        map_zero, LinearMap.zero_apply, lie_zero, zero_lie, add_zero, sub_zero, zero_add] at h
      exact h
  · rintro ⟨h1, h2, h3, hder⟩
    have hskew_ω : ∀ x y : A, ω x y = -ω y x := fun x y ↦ by
      have ha := h1 (x + y)
      simp only [map_add, LinearMap.add_apply, h1, zero_add, add_zero] at ha
      rw [add_comm] at ha
      exact eq_neg_of_add_eq_zero_left ha
    have hskew_raw : ∀ u v : RawTwistedAlg ω ρB, ⁅u, v⁆ = -⁅v, u⁆ := fun u v ↦ by
      refine RawTwistedAlg.ext (lie_skew u.fst v.fst).symm ?_
      simp only [RawTwistedAlg.lie_snd, RawTwistedAlg.neg_snd, hskew_ω u.fst v.fst,
        ← lie_skew u.snd v.snd]
      abel
    have hself : ∀ u : RawTwistedAlg ω ρB, ⁅u, u⁆ = 0 := fun u ↦
      RawTwistedAlg.ext (lie_self u.fst) <| by
        simp only [RawTwistedAlg.lie_snd, h1, lie_self, zero_add, sub_self, add_zero,
          RawTwistedAlg.zero_snd]
    refine ⟨hself, fun u v w ↦ ?_⟩
    let J (p q r : RawTwistedAlg ω ρB) : RawTwistedAlg ω ρB :=
      ⁅p, ⁅q, r⁆⁆ + ⁅q, ⁅r, p⁆⁆ + ⁅r, ⁅p, q⁆⁆
    have hJ_iff : ∀ p q r, (⁅p, ⁅q, r⁆⁆ = ⁅⁅p, q⁆, r⁆ + ⁅q, ⁅p, r⁆⁆) ↔ J p q r = 0 := by
      intro p q r
      have h1' : ⁅⁅p, q⁆, r⁆ = -⁅r, ⁅p, q⁆⁆ := hskew_raw _ _
      have h2' : ⁅q, ⁅p, r⁆⁆ = -⁅q, ⁅r, p⁆⁆ := by
        rw [hskew_raw p r]
        simpa only [neg_one_smul] using RawTwistedAlg.lie_smul_raw (-1 : R) q ⁅r, p⁆
      simp only [J, h1', h2']
      constructor <;> intro h
      · rw [h]; abel
      · rw [← sub_eq_zero]; convert h using 1; abel
    rw [hJ_iff]
    have hJ_cyc : ∀ p q r, J q r p = J p q r := fun p q r ↦ by simp only [J]; abel
    have hJ_add₁ : ∀ p₁ p₂ q r, J (p₁ + p₂) q r = J p₁ q r + J p₂ q r := fun p₁ p₂ q r ↦ by
      simp only [J, RawTwistedAlg.add_lie_raw, RawTwistedAlg.lie_add_raw]; abel
    have hJ_add₂ : ∀ p q₁ q₂ r, J p (q₁ + q₂) r = J p q₁ r + J p q₂ r := fun p q₁ q₂ r ↦ by
      simp only [J, RawTwistedAlg.add_lie_raw, RawTwistedAlg.lie_add_raw]; abel
    have hJ_add₃ : ∀ p q r₁ r₂, J p q (r₁ + r₂) = J p q r₁ + J p q r₂ := fun p q r₁ r₂ ↦ by
      simp only [J, RawTwistedAlg.add_lie_raw, RawTwistedAlg.lie_add_raw]; abel
    have hAAA : ∀ x y z : A, J ⟨x, 0⟩ ⟨y, 0⟩ ⟨z, 0⟩ = 0 := fun x y z ↦
      RawTwistedAlg.ext
        (by
          simp only [J, RawTwistedAlg.add_fst, RawTwistedAlg.lie_fst, RawTwistedAlg.zero_fst]
          rw [leibniz_lie x y z, ← lie_skew ⁅x, y⁆ z, ← lie_skew x z, lie_neg]
          abel)
        (by
          simp only [J, RawTwistedAlg.add_snd, RawTwistedAlg.lie_snd, RawTwistedAlg.lie_fst,
            map_zero, lie_zero, zero_lie, add_zero, sub_zero, RawTwistedAlg.zero_snd]
          rw [hskew_ω x ⁅y, z⁆, hskew_ω y ⁅z, x⁆, hskew_ω z ⁅x, y⁆]
          have h3' := sub_eq_zero.mpr (h3 x y z)
          rw [← h3']; abel)
    have hAAB : ∀ (x y : A) (c : B), J ⟨x, 0⟩ ⟨y, 0⟩ ⟨0, c⟩ = 0 := fun x y c ↦
      RawTwistedAlg.ext (by simp [J]) <| by
        simp only [J, RawTwistedAlg.add_snd, RawTwistedAlg.lie_snd, RawTwistedAlg.lie_fst,
          map_zero, LinearMap.zero_apply, lie_zero, zero_lie, add_zero, sub_zero, zero_sub,
          map_neg, zero_add, RawTwistedAlg.zero_snd]
        rw [← lie_skew c (ω x y)]
        have h2' := sub_eq_zero.mpr (h2 x y c)
        rw [← h2']; abel
    have hABB : ∀ (x : A) (b c : B), J ⟨x, 0⟩ ⟨0, b⟩ ⟨0, c⟩ = 0 := fun x b c ↦
      RawTwistedAlg.ext (by simp [J]) <| by
        simp only [J, RawTwistedAlg.add_snd, RawTwistedAlg.lie_snd, RawTwistedAlg.lie_fst,
          map_zero, LinearMap.zero_apply, lie_zero, zero_lie, add_zero, sub_zero, zero_sub,
          lie_neg, zero_add, RawTwistedAlg.zero_snd]
        rw [← lie_skew c (ρB x b)]
        have hder' := sub_eq_zero.mpr (hder x b c)
        rw [← hder']; abel
    have hBBB : ∀ a b c : B, J ⟨0, a⟩ ⟨0, b⟩ ⟨0, c⟩ = 0 := fun a b c ↦
      RawTwistedAlg.ext (by simp [J]) <| by
        simp only [J, RawTwistedAlg.add_snd, RawTwistedAlg.lie_snd, RawTwistedAlg.lie_fst,
          map_zero, LinearMap.zero_apply, lie_self, add_zero, sub_zero, zero_add,
          RawTwistedAlg.zero_snd]
        rw [leibniz_lie a b c, ← lie_skew ⁅a, b⁆ c, ← lie_skew a c, lie_neg]
        abel
    have hABA : ∀ (x : A) (b : B) (z : A), J ⟨x, 0⟩ ⟨0, b⟩ ⟨z, 0⟩ = 0 := fun x b z ↦ by
      rw [← hJ_cyc, ← hJ_cyc, hAAB]
    have hBAA : ∀ (a : B) (y z : A), J ⟨0, a⟩ ⟨y, 0⟩ ⟨z, 0⟩ = 0 := fun a y z ↦ by
      rw [← hJ_cyc, hAAB]
    have hBAB : ∀ (a : B) (y : A) (c : B), J ⟨0, a⟩ ⟨y, 0⟩ ⟨0, c⟩ = 0 := fun a y c ↦ by
      rw [← hJ_cyc, hABB]
    have hBBA : ∀ (a b : B) (z : A), J ⟨0, a⟩ ⟨0, b⟩ ⟨z, 0⟩ = 0 := fun a b z ↦ by
      rw [← hJ_cyc, ← hJ_cyc, hABB]
    have hu : u = ⟨u.fst, 0⟩ + ⟨0, u.snd⟩ :=
      RawTwistedAlg.ext (add_zero _).symm (zero_add _).symm
    have hv : v = ⟨v.fst, 0⟩ + ⟨0, v.snd⟩ :=
      RawTwistedAlg.ext (add_zero _).symm (zero_add _).symm
    have hw : w = ⟨w.fst, 0⟩ + ⟨0, w.snd⟩ :=
      RawTwistedAlg.ext (add_zero _).symm (zero_add _).symm
    rw [hu, hv, hw, hJ_add₁, hJ_add₂, hJ_add₂, hJ_add₃, hJ_add₃, hJ_add₃, hJ_add₃]
    rw [hAAA, hAAB, hABA, hABB, hBAA, hBAB, hBBA, hBBB]
    abel

private lemma twistedMod_lie_iff (ω : A →ₗ[R] A →ₗ[R] B) (ϖ : A →ₗ[R] V →ₗ[R] M)
    (μ : V →ₗ[R] B →ₗ[R] M) (ρB : A →ₗ[R] Module.End R B) (ρM : A →ₗ[R] Module.End R M) :
    (∀ (u v : RawTwistedAlg ω ρB) (z : RawTwistedMod ϖ μ ρM),
      ⁅u, ⁅v, z⁆⁆ = ⁅⁅u, v⁆, z⁆ + ⁅v, ⁅u, z⁆⁆) ↔
      (∀ (x y : A) (v : V),
        ϖ x ⁅y, v⁆ - ϖ y ⁅x, v⁆ - ϖ ⁅x, y⁆ v = ρM y (ϖ x v) - ρM x (ϖ y v) - μ v (ω x y)) ∧
      (∀ (x y : A) (m : M),
        ρM x (ρM y m) - ρM y (ρM x m) = ρM ⁅x, y⁆ m + ⁅ω x y, m⁆) ∧
      (∀ (x : A) (a : B) (v : V),
        ρM x (μ v a) - μ ⁅x, v⁆ a + ⁅a, ϖ x v⁆ = μ v (ρB x a)) ∧
      (∀ (x : A) (a : B) (m : M), ρM x ⁅a, m⁆ - ⁅a, ρM x m⁆ = ⁅ρB x a, m⁆) ∧
      (∀ (v : V) (a b : B), μ v ⁅a, b⁆ = ⁅a, μ v b⁆ - ⁅b, μ v a⁆) := by
  constructor
  · intro hmod
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x y v
      have h := congrArg RawTwistedMod.snd (hmod ⟨x, 0⟩ ⟨y, 0⟩ ⟨v, 0⟩)
      simp only [RawTwistedMod.lie_fst, RawTwistedMod.lie_snd, RawTwistedAlg.lie_fst,
        RawTwistedAlg.lie_snd, RawTwistedMod.add_snd, map_zero, lie_zero, zero_lie, add_zero,
        sub_zero, zero_add] at h
      rw [← sub_eq_zero] at h
      exact eq_of_sub_eq_zero (by convert h using 1; abel)
    · intro x y m
      have h := congrArg RawTwistedMod.snd (hmod ⟨x, 0⟩ ⟨y, 0⟩ ⟨0, m⟩)
      simp only [RawTwistedMod.lie_fst, RawTwistedMod.lie_snd, RawTwistedAlg.lie_fst,
        RawTwistedAlg.lie_snd, RawTwistedMod.add_snd, map_zero, LinearMap.zero_apply,
        lie_zero, zero_lie, add_zero, sub_zero] at h
      rw [h]; abel
    · intro x a v
      have h := congrArg RawTwistedMod.snd (hmod ⟨x, 0⟩ ⟨0, a⟩ ⟨v, 0⟩)
      simp only [RawTwistedMod.lie_fst, RawTwistedMod.lie_snd, RawTwistedAlg.lie_fst,
        RawTwistedAlg.lie_snd, RawTwistedMod.add_snd, map_zero, LinearMap.zero_apply,
        lie_zero, zero_lie, add_zero, sub_zero, zero_add, zero_sub, map_neg] at h
      rw [← sub_eq_zero] at h
      have h' := neg_eq_zero.mpr h
      rw [← sub_eq_zero, ← h']; abel
    · intro x a m
      have h := congrArg RawTwistedMod.snd (hmod ⟨x, 0⟩ ⟨0, a⟩ ⟨0, m⟩)
      simp only [RawTwistedMod.lie_fst, RawTwistedMod.lie_snd, RawTwistedAlg.lie_fst,
        RawTwistedAlg.lie_snd, RawTwistedMod.add_snd, map_zero, LinearMap.zero_apply,
        lie_zero, zero_lie, add_zero, sub_zero, zero_add] at h
      rw [h]; abel
    · intro v a b
      have h := congrArg RawTwistedMod.snd (hmod ⟨0, a⟩ ⟨0, b⟩ ⟨v, 0⟩)
      simp only [RawTwistedMod.lie_fst, RawTwistedMod.lie_snd, RawTwistedAlg.lie_fst,
        RawTwistedAlg.lie_snd, RawTwistedMod.add_snd, map_zero, LinearMap.zero_apply,
        lie_zero, zero_lie, add_zero, sub_zero, zero_add, zero_sub, lie_neg] at h
      rw [← sub_eq_zero] at h
      exact eq_of_sub_eq_zero (by convert h using 1; abel)
  · rintro ⟨h4, h5, h6, h7, hmu⟩ u v z
    let L (p q : RawTwistedAlg ω ρB) (r : RawTwistedMod ϖ μ ρM) : RawTwistedMod ϖ μ ρM :=
      ⁅p, ⁅q, r⁆⁆ - (⁅⁅p, q⁆, r⁆ + ⁅q, ⁅p, r⁆⁆)
    suffices h : L u v z = 0 from sub_eq_zero.mp h
    have hL_add₁ : ∀ p₁ p₂ q r, L (p₁ + p₂) q r = L p₁ q r + L p₂ q r := fun p₁ p₂ q r ↦ by
      simp only [L, RawTwistedAlg.add_lie_raw, RawTwistedMod.add_lie_raw,
        RawTwistedMod.lie_add_raw]; abel
    have hL_add₂ : ∀ p q₁ q₂ r, L p (q₁ + q₂) r = L p q₁ r + L p q₂ r := fun p q₁ q₂ r ↦ by
      simp only [L, RawTwistedAlg.lie_add_raw, RawTwistedMod.add_lie_raw,
        RawTwistedMod.lie_add_raw]; abel
    have hL_add₃ : ∀ p q r₁ r₂, L p q (r₁ + r₂) = L p q r₁ + L p q r₂ := fun p q r₁ r₂ ↦ by
      simp only [L, RawTwistedMod.lie_add_raw]; abel
    have hAAV : ∀ (x y : A) (w : V), L ⟨x, 0⟩ ⟨y, 0⟩ ⟨w, 0⟩ = 0 := fun x y w ↦
      RawTwistedMod.ext
        (by
          simp only [L, RawTwistedMod.sub_fst, RawTwistedMod.add_fst,
            RawTwistedMod.lie_fst, RawTwistedAlg.lie_fst, RawTwistedMod.zero_fst]
          rw [leibniz_lie]; abel)
        (by
          simp only [L, RawTwistedMod.sub_snd, RawTwistedMod.add_snd, RawTwistedMod.lie_snd,
            RawTwistedMod.lie_fst, RawTwistedAlg.lie_fst, RawTwistedAlg.lie_snd, map_zero,
            lie_zero, zero_lie, add_zero, sub_zero, zero_add, zero_sub, RawTwistedMod.zero_snd]
          have h4' := sub_eq_zero.mpr (h4 x y w)
          rw [← h4']; abel)
    have hAAM : ∀ (x y : A) (m : M), L ⟨x, 0⟩ ⟨y, 0⟩ ⟨0, m⟩ = 0 := fun x y m ↦
      RawTwistedMod.ext (by simp [L]) <| by
        simp only [L, RawTwistedMod.sub_snd, RawTwistedMod.add_snd, RawTwistedMod.lie_snd,
          RawTwistedMod.lie_fst, RawTwistedAlg.lie_fst, RawTwistedAlg.lie_snd, map_zero,
          LinearMap.zero_apply, lie_zero, zero_lie, add_zero, sub_zero, RawTwistedMod.zero_snd]
        calc ρM x (ρM y m) - (ρM ⁅x, y⁆ m + ⁅ω x y, m⁆ + ρM y (ρM x m))
            = (ρM x (ρM y m) - ρM y (ρM x m)) - (ρM ⁅x, y⁆ m + ⁅ω x y, m⁆) := by abel
          _ = 0 := sub_eq_zero.mpr (h5 x y m)
    have hABV : ∀ (x : A) (b : B) (w : V), L ⟨x, 0⟩ ⟨0, b⟩ ⟨w, 0⟩ = 0 := fun x b w ↦
      RawTwistedMod.ext (by simp [L]) <| by
        simp only [L, RawTwistedMod.sub_snd, RawTwistedMod.add_snd, RawTwistedMod.lie_snd,
          RawTwistedMod.lie_fst, RawTwistedAlg.lie_fst, RawTwistedAlg.lie_snd, map_zero,
          LinearMap.zero_apply, lie_zero, zero_lie, add_zero, sub_zero, zero_add, zero_sub,
          map_neg, RawTwistedMod.zero_snd]
        calc -(ρM x (μ w b)) - (-(μ w (ρB x b)) + (-(μ ⁅x, w⁆ b) + ⁅b, ϖ x w⁆))
            = -(ρM x (μ w b) - μ ⁅x, w⁆ b + ⁅b, ϖ x w⁆ - μ w (ρB x b)) := by abel
          _ = 0 := by rw [sub_eq_zero.mpr (h6 x b w), neg_zero]
    have hABM : ∀ (x : A) (b : B) (m : M), L ⟨x, 0⟩ ⟨0, b⟩ ⟨0, m⟩ = 0 := fun x b m ↦
      RawTwistedMod.ext (by simp [L]) <| by
        simp only [L, RawTwistedMod.sub_snd, RawTwistedMod.add_snd, RawTwistedMod.lie_snd,
          RawTwistedMod.lie_fst, RawTwistedAlg.lie_fst, RawTwistedAlg.lie_snd, map_zero,
          LinearMap.zero_apply, lie_zero, zero_lie, add_zero, sub_zero, zero_add,
          RawTwistedMod.zero_snd]
        calc ρM x ⁅b, m⁆ - (⁅ρB x b, m⁆ + ⁅b, ρM x m⁆)
            = (ρM x ⁅b, m⁆ - ⁅b, ρM x m⁆) - ⁅ρB x b, m⁆ := by abel
          _ = 0 := sub_eq_zero.mpr (h7 x b m)
    have hBAV : ∀ (a : B) (y : A) (w : V), L ⟨0, a⟩ ⟨y, 0⟩ ⟨w, 0⟩ = 0 := fun a y w ↦
      RawTwistedMod.ext (by simp [L]) <| by
        simp only [L, RawTwistedMod.sub_snd, RawTwistedMod.add_snd, RawTwistedMod.lie_snd,
          RawTwistedMod.lie_fst, RawTwistedAlg.lie_fst, RawTwistedAlg.lie_snd, map_zero,
          LinearMap.zero_apply, lie_zero, zero_lie, add_zero, sub_zero, zero_add, zero_sub,
          map_neg, RawTwistedMod.zero_snd]
        have h6' := sub_eq_zero.mpr (h6 y a w)
        rw [← h6']; abel
    have hBAM : ∀ (a : B) (y : A) (m : M), L ⟨0, a⟩ ⟨y, 0⟩ ⟨0, m⟩ = 0 := fun a y m ↦
      RawTwistedMod.ext (by simp [L]) <| by
        simp only [L, RawTwistedMod.sub_snd, RawTwistedMod.add_snd, RawTwistedMod.lie_snd,
          RawTwistedMod.lie_fst, RawTwistedAlg.lie_fst, RawTwistedAlg.lie_snd, map_zero,
          LinearMap.zero_apply, lie_zero, zero_lie, add_zero, sub_zero, zero_add, zero_sub,
          neg_lie, RawTwistedMod.zero_snd]
        calc ⁅a, ρM y m⁆ - (-(⁅ρB y a, m⁆) + ρM y ⁅a, m⁆)
            = -(ρM y ⁅a, m⁆ - ⁅a, ρM y m⁆ - ⁅ρB y a, m⁆) := by abel
          _ = 0 := by rw [sub_eq_zero.mpr (h7 y a m), neg_zero]
    have hBBV : ∀ (a b : B) (w : V), L ⟨0, a⟩ ⟨0, b⟩ ⟨w, 0⟩ = 0 := fun a b w ↦
      RawTwistedMod.ext (by simp [L]) <| by
        simp only [L, RawTwistedMod.sub_snd, RawTwistedMod.add_snd, RawTwistedMod.lie_snd,
          RawTwistedMod.lie_fst, RawTwistedAlg.lie_fst, RawTwistedAlg.lie_snd, map_zero,
          LinearMap.zero_apply, lie_zero, zero_lie, add_zero, sub_zero, zero_add, zero_sub,
          lie_neg, RawTwistedMod.zero_snd]
        calc -(⁅a, μ w b⁆) - (-(μ w ⁅a, b⁆) + -(⁅b, μ w a⁆))
            = μ w ⁅a, b⁆ - (⁅a, μ w b⁆ - ⁅b, μ w a⁆) := by abel
          _ = 0 := sub_eq_zero.mpr (hmu w a b)
    have hBBM : ∀ (a b : B) (m : M), L ⟨0, a⟩ ⟨0, b⟩ ⟨0, m⟩ = 0 := fun a b m ↦
      RawTwistedMod.ext (by simp [L]) <| by
        simp only [L, RawTwistedMod.sub_snd, RawTwistedMod.add_snd, RawTwistedMod.lie_snd,
          RawTwistedMod.lie_fst, RawTwistedAlg.lie_fst, RawTwistedAlg.lie_snd, map_zero,
          LinearMap.zero_apply, lie_zero, add_zero, sub_zero, zero_add,
          RawTwistedMod.zero_snd]
        rw [leibniz_lie]
        abel
    have hu : u = ⟨u.fst, 0⟩ + ⟨0, u.snd⟩ :=
      RawTwistedAlg.ext (add_zero _).symm (zero_add _).symm
    have hv : v = ⟨v.fst, 0⟩ + ⟨0, v.snd⟩ :=
      RawTwistedAlg.ext (add_zero _).symm (zero_add _).symm
    have hz : z = ⟨z.fst, 0⟩ + ⟨0, z.snd⟩ :=
      RawTwistedMod.ext (add_zero _).symm (zero_add _).symm
    rw [hu, hv, hz, hL_add₁, hL_add₂, hL_add₂, hL_add₃, hL_add₃, hL_add₃, hL_add₃,
      hAAV, hAAM, hABV, hABM, hBAV, hBAM, hBBV, hBBM]
    abel

private lemma twistedOp_rb_iff (T : V →ₗ[R] A) (S : M →ₗ[R] B)
    [hT : LieModule.IsRelRotaBaxterOp T] [hS : LieModule.IsRelRotaBaxterOp S]
    (ω : A →ₗ[R] A →ₗ[R] B) (ϖ : A →ₗ[R] V →ₗ[R] M) (χ : V →ₗ[R] B)
    (μ : V →ₗ[R] B →ₗ[R] M) (ρB : A →ₗ[R] Module.End R B) (ρM : A →ₗ[R] Module.End R M) :
    (∀ u v : RawTwistedMod ϖ μ ρM,
      ⁅rawTwistedOp T S ω ρB ϖ μ ρM χ u, rawTwistedOp T S ω ρB ϖ μ ρM χ v⁆ =
        rawTwistedOp T S ω ρB ϖ μ ρM χ
          (⁅rawTwistedOp T S ω ρB ϖ μ ρM χ u, v⁆ -
            ⁅rawTwistedOp T S ω ρB ϖ μ ρM χ v, u⁆)) ↔
      (∀ (v : V) (m : M),
        ρB (T v) (S m) + ⁅χ v, S m⁆ = S (ρM (T v) m + ⁅χ v, m⁆ + μ v (S m))) ∧
      (∀ v₁ v₂ : V,
        ρB (T v₁) (χ v₂) - ρB (T v₂) (χ v₁) + ⁅χ v₁, χ v₂⁆ + ω (T v₁) (T v₂) =
          S (ϖ (T v₁) v₂ - ϖ (T v₂) v₁) + χ (⁅T v₁, v₂⁆ - ⁅T v₂, v₁⁆) +
            S (μ v₁ (χ v₂) - μ v₂ (χ v₁))) := by
  constructor
  · intro hrb
    refine ⟨?_, ?_⟩
    · intro v m
      have h := congrArg RawTwistedAlg.snd (hrb ⟨v, 0⟩ ⟨0, m⟩)
      simp only [rawTwistedOp_fst, rawTwistedOp_snd, RawTwistedAlg.lie_snd,
        RawTwistedMod.sub_fst, RawTwistedMod.sub_snd, RawTwistedMod.lie_fst,
        RawTwistedMod.lie_snd, map_zero, add_zero, zero_add, LinearMap.zero_apply, lie_zero,
        zero_lie, sub_zero, zero_sub, sub_neg_eq_add] at h
      exact h
    · intro v₁ v₂
      have h := congrArg RawTwistedAlg.snd (hrb ⟨v₁, 0⟩ ⟨v₂, 0⟩)
      simp only [rawTwistedOp_fst, rawTwistedOp_snd, RawTwistedAlg.lie_snd, map_sub,
        RawTwistedAlg.sub_snd, RawTwistedMod.lie_fst, RawTwistedMod.lie_snd, map_zero,
        lie_zero, add_zero, zero_add, zero_sub, map_add, map_neg] at h
      rw [← sub_eq_zero] at h ⊢
      simp only [map_sub]
      rw [← h]; abel
  · rintro ⟨h8, h9⟩ u v
    refine RawTwistedAlg.ext (hT.map_lie_relRotaBaxter u.fst v.fst) ?_
    have h8a := h8 u.fst v.snd
    have h8b := h8 v.fst u.snd
    have h9' := h9 u.fst v.fst
    have hs := hS.map_lie_relRotaBaxter u.snd v.snd
    simp only [rawTwistedOp_fst, rawTwistedOp_snd, RawTwistedAlg.lie_snd, map_sub,
      RawTwistedAlg.sub_snd, RawTwistedMod.lie_fst, RawTwistedMod.lie_snd, map_add, lie_add,
      add_lie]
    rw [hs, map_sub, ← lie_skew (S u.snd) (χ v.fst)]
    have hsum :
        (ρB (T u.fst) (S v.snd) + ⁅χ u.fst, S v.snd⁆) -
          (ρB (T v.fst) (S u.snd) + ⁅χ v.fst, S u.snd⁆) +
        (ρB (T u.fst) (χ v.fst) - ρB (T v.fst) (χ u.fst) + ⁅χ u.fst, χ v.fst⁆ +
          ω (T u.fst) (T v.fst)) =
        S (ρM (T u.fst) v.snd + ⁅χ u.fst, v.snd⁆ + μ u.fst (S v.snd)) -
          S (ρM (T v.fst) u.snd + ⁅χ v.fst, u.snd⁆ + μ v.fst (S u.snd)) +
        (S (ϖ (T u.fst) v.fst - ϖ (T v.fst) u.fst) + χ (⁅T u.fst, v.fst⁆ - ⁅T v.fst, u.fst⁆) +
          S (μ u.fst (χ v.fst) - μ v.fst (χ u.fst))) := by
      rw [h8a, h8b, h9']
    simp only [map_add, map_sub] at hsum
    have hsum' := sub_eq_zero.mpr hsum
    rw [← sub_eq_zero, ← hsum']; abel

/-- The twisted sum `(RawTwistedAlg ω ρB, RawTwistedMod ϖ μ ρM, rawTwistedOp ...)` is a
relative Rota–Baxter Lie algebra if and only if `(ω, ϖ, χ, μ, ρ_B, ρ_M)` satisfies
`IsNonAbelianTwoCocycle T S ω ϖ χ μ ρB ρM`. -/
theorem twisted_isRelRotaBaxter_iff (T : V →ₗ[R] A) (S : M →ₗ[R] B)
    [LieModule.IsRelRotaBaxterOp T] [LieModule.IsRelRotaBaxterOp S]
    (ω : A →ₗ[R] A →ₗ[R] B) (ϖ : A →ₗ[R] V →ₗ[R] M) (χ : V →ₗ[R] B)
    (μ : V →ₗ[R] B →ₗ[R] M) (ρB : A →ₗ[R] Module.End R B) (ρM : A →ₗ[R] Module.End R M) :
    ((∀ u : RawTwistedAlg ω ρB, ⁅u, u⁆ = 0) ∧
      (∀ u v w : RawTwistedAlg ω ρB, ⁅u, ⁅v, w⁆⁆ = ⁅⁅u, v⁆, w⁆ + ⁅v, ⁅u, w⁆⁆) ∧
      (∀ (u v : RawTwistedAlg ω ρB) (z : RawTwistedMod ϖ μ ρM),
        ⁅u, ⁅v, z⁆⁆ = ⁅⁅u, v⁆, z⁆ + ⁅v, ⁅u, z⁆⁆) ∧
      (∀ u v : RawTwistedMod ϖ μ ρM,
        ⁅rawTwistedOp T S ω ρB ϖ μ ρM χ u, rawTwistedOp T S ω ρB ϖ μ ρM χ v⁆ =
          rawTwistedOp T S ω ρB ϖ μ ρM χ
            (⁅rawTwistedOp T S ω ρB ϖ μ ρM χ u, v⁆ -
              ⁅rawTwistedOp T S ω ρB ϖ μ ρM χ v, u⁆))) ↔
      IsNonAbelianTwoCocycle T S ω ϖ χ μ ρB ρM := by
  have ha := twistedAlg_lie_iff ω ρB
  have hm := twistedMod_lie_iff ω ϖ μ ρB ρM
  have hr := twistedOp_rb_iff T S ω ϖ χ μ ρB ρM
  rw [isNonAbelianTwoCocycle_def]
  constructor
  · rintro ⟨hs, hj, hmod, hrb⟩
    obtain ⟨h1, h2, h3, hder⟩ := ha.mp ⟨hs, hj⟩
    obtain ⟨h4, h5, h6, h7, hmu⟩ := hm.mp hmod
    obtain ⟨h8, h9⟩ := hr.mp hrb
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hder, hmu⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hder, hmu⟩
    obtain ⟨hs, hj⟩ := ha.mpr ⟨h1, h2, h3, hder⟩
    exact ⟨hs, hj, hm.mpr ⟨h4, h5, h6, h7, hmu⟩, hr.mpr ⟨h8, h9⟩⟩

end TwistedEquivProps

section BundledTwisted

variable {R A V B M : Type*} [CommRing R]
  [LieRing A] [LieAlgebra R A] [AddCommGroup V] [Module R V] [LieRingModule A V]
  [LieRing B] [LieAlgebra R B] [AddCommGroup M] [Module R M] [LieRingModule B M]
  {T : V →ₗ[R] A} {S : M →ₗ[R] B}

/-- The twisted Lie algebra `A ⊕_ω B` attached to a non-abelian `2`-cocycle `c`. -/
@[ext]
structure TwistedAlg (c : NonAbelianTwoCocycle T S) where
  /-- Base coordinate in `A`. -/
  fst : A
  /-- Fiber coordinate in `B`. -/
  snd : B

namespace TwistedAlg

variable {c : NonAbelianTwoCocycle T S}

/-- Equivalence identifying `TwistedAlg c` with `RawTwistedAlg c.omega c.rhoB`. -/
@[expose] def toRawEquiv (c : NonAbelianTwoCocycle T S) :
    TwistedAlg c ≃ RawTwistedAlg c.omega c.rhoB where
  toFun u := ⟨u.fst, u.snd⟩
  invFun u := ⟨u.fst, u.snd⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instAddCommGroup : AddCommGroup (TwistedAlg c) := (toRawEquiv c).addCommGroup

instance instModule : Module R (TwistedAlg c) :=
  { toRawEquiv c with map_add' := fun _ _ ↦ rfl : TwistedAlg c ≃+ _ }.module R

@[simp, grind =] theorem zero_fst : (0 : TwistedAlg c).fst = 0 := by rfl
@[simp, grind =] theorem zero_snd : (0 : TwistedAlg c).snd = 0 := by rfl
@[simp, grind =] theorem add_fst (u v : TwistedAlg c) : (u + v).fst = u.fst + v.fst := by rfl
@[simp, grind =] theorem add_snd (u v : TwistedAlg c) : (u + v).snd = u.snd + v.snd := by rfl
@[simp, grind =] theorem neg_fst (u : TwistedAlg c) : (-u).fst = -u.fst := by rfl
@[simp, grind =] theorem neg_snd (u : TwistedAlg c) : (-u).snd = -u.snd := by rfl
@[simp, grind =] theorem sub_fst (u v : TwistedAlg c) : (u - v).fst = u.fst - v.fst := by rfl
@[simp, grind =] theorem sub_snd (u v : TwistedAlg c) : (u - v).snd = u.snd - v.snd := by rfl
@[simp, grind =] theorem smul_fst (r : R) (u : TwistedAlg c) :
    (r • u).fst = r • u.fst := by rfl
@[simp, grind =] theorem smul_snd (r : R) (u : TwistedAlg c) :
    (r • u).snd = r • u.snd := by rfl

instance instBracket : Bracket (TwistedAlg c) (TwistedAlg c) where
  bracket u v :=
    ⟨⁅u.fst, v.fst⁆,
      c.omega u.fst v.fst + c.rhoB u.fst v.snd - c.rhoB v.fst u.snd + ⁅u.snd, v.snd⁆⟩

@[simp, grind =]
theorem lie_fst (u v : TwistedAlg c) : ⁅u, v⁆.fst = ⁅u.fst, v.fst⁆ := by rfl

@[simp, grind =]
theorem lie_snd (u v : TwistedAlg c) :
    ⁅u, v⁆.snd =
      c.omega u.fst v.fst + c.rhoB u.fst v.snd - c.rhoB v.fst u.snd + ⁅u.snd, v.snd⁆ := by
  rfl

instance instLieRing : LieRing (TwistedAlg c) where
  add_lie u v w := TwistedAlg.ext (add_lie _ _ _) <| by
    simp only [lie_snd, add_fst, add_snd, map_add, LinearMap.add_apply, add_lie]; abel
  lie_add u v w := TwistedAlg.ext (lie_add _ _ _) <| by
    simp only [lie_snd, add_fst, add_snd, map_add, LinearMap.add_apply, lie_add]; abel
  lie_self u := by
    have h := (twistedAlg_lie_iff c.omega c.rhoB).mpr
      ⟨c.omega_self', c.l2', c.l3', c.rhoB_der'⟩
    exact congrArg (toRawEquiv c).symm (h.1 (toRawEquiv c u))
  leibniz_lie u v w := by
    have h := (twistedAlg_lie_iff c.omega c.rhoB).mpr
      ⟨c.omega_self', c.l2', c.l3', c.rhoB_der'⟩
    exact congrArg (toRawEquiv c).symm
      (h.2 (toRawEquiv c u) (toRawEquiv c v) (toRawEquiv c w))

instance instLieAlgebra : LieAlgebra R (TwistedAlg c) where
  lie_smul r u v := TwistedAlg.ext (lie_smul _ _ _) <| by
    simp only [lie_snd, smul_fst, smul_snd, map_smul, LinearMap.smul_apply, lie_smul,
      smul_add, smul_sub]

end TwistedAlg

/-- The twisted Lie module `V ⊕_ϖ M` over `TwistedAlg c`. -/
@[ext]
structure TwistedMod (c : NonAbelianTwoCocycle T S) where
  /-- Base coordinate in `V`. -/
  fst : V
  /-- Fiber coordinate in `M`. -/
  snd : M

namespace TwistedMod

variable {c : NonAbelianTwoCocycle T S}

/-- Equivalence identifying `TwistedMod c` with `RawTwistedMod c.varpi c.mu c.rhoM`. -/
@[expose] def toRawEquiv (c : NonAbelianTwoCocycle T S) :
    TwistedMod c ≃ RawTwistedMod c.varpi c.mu c.rhoM where
  toFun u := ⟨u.fst, u.snd⟩
  invFun u := ⟨u.fst, u.snd⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instAddCommGroup : AddCommGroup (TwistedMod c) := (toRawEquiv c).addCommGroup

instance instModule : Module R (TwistedMod c) :=
  { toRawEquiv c with map_add' := fun _ _ ↦ rfl : TwistedMod c ≃+ _ }.module R

@[simp, grind =] theorem zero_fst : (0 : TwistedMod c).fst = 0 := by rfl
@[simp, grind =] theorem zero_snd : (0 : TwistedMod c).snd = 0 := by rfl
@[simp, grind =] theorem add_fst (u v : TwistedMod c) : (u + v).fst = u.fst + v.fst := by rfl
@[simp, grind =] theorem add_snd (u v : TwistedMod c) : (u + v).snd = u.snd + v.snd := by rfl
@[simp, grind =] theorem neg_fst (u : TwistedMod c) : (-u).fst = -u.fst := by rfl
@[simp, grind =] theorem neg_snd (u : TwistedMod c) : (-u).snd = -u.snd := by rfl
@[simp, grind =] theorem sub_fst (u v : TwistedMod c) : (u - v).fst = u.fst - v.fst := by rfl
@[simp, grind =] theorem sub_snd (u v : TwistedMod c) : (u - v).snd = u.snd - v.snd := by rfl
@[simp, grind =] theorem smul_fst (r : R) (u : TwistedMod c) :
    (r • u).fst = r • u.fst := by rfl
@[simp, grind =] theorem smul_snd (r : R) (u : TwistedMod c) :
    (r • u).snd = r • u.snd := by rfl

instance instBracket : Bracket (TwistedAlg c) (TwistedMod c) where
  bracket x v :=
    ⟨⁅x.fst, v.fst⁆,
      c.rhoM x.fst v.snd - c.mu v.fst x.snd + c.varpi x.fst v.fst + ⁅x.snd, v.snd⁆⟩

@[simp, grind =]
theorem lie_fst (x : TwistedAlg c) (v : TwistedMod c) : ⁅x, v⁆.fst = ⁅x.fst, v.fst⁆ := by rfl

@[simp, grind =]
theorem lie_snd (x : TwistedAlg c) (v : TwistedMod c) :
    ⁅x, v⁆.snd =
      c.rhoM x.fst v.snd - c.mu v.fst x.snd + c.varpi x.fst v.fst + ⁅x.snd, v.snd⁆ := by
  rfl

instance instLieRingModule : LieRingModule (TwistedAlg c) (TwistedMod c) where
  add_lie x y v := TwistedMod.ext (add_lie _ _ _) <| by
    simp only [lie_snd, TwistedAlg.add_fst, TwistedAlg.add_snd, add_snd, map_add,
      LinearMap.add_apply, add_lie]; abel
  lie_add x u v := TwistedMod.ext (lie_add _ _ _) <| by
    simp only [lie_snd, add_fst, add_snd, map_add, LinearMap.add_apply, lie_add]; abel
  leibniz_lie x y v := by
    have h := (twistedMod_lie_iff c.omega c.varpi c.mu c.rhoB c.rhoM).mpr
      ⟨c.l4', c.l5', c.l6', c.l7', c.mu_cocycle'⟩
    exact congrArg (toRawEquiv c).symm
      (h (TwistedAlg.toRawEquiv c x) (TwistedAlg.toRawEquiv c y) (toRawEquiv c v))

instance instLieModule [LieModule R A V] [LieModule R B M] :
    LieModule R (TwistedAlg c) (TwistedMod c) where
  smul_lie r x v := TwistedMod.ext (smul_lie _ _ _) <| by
    simp only [lie_snd, TwistedAlg.smul_fst, TwistedAlg.smul_snd, smul_snd, map_smul,
      LinearMap.smul_apply, smul_lie, smul_add, smul_sub]
  lie_smul r x v := TwistedMod.ext (lie_smul _ _ _) <| by
    simp only [lie_snd, smul_fst, smul_snd, map_smul, LinearMap.smul_apply, lie_smul,
      smul_add, smul_sub]

end TwistedMod

/-- The twisted relative Rota–Baxter operator `T_χ : TwistedMod c →ₗ[R] TwistedAlg c`. -/
def twistedOp (c : NonAbelianTwoCocycle T S) : TwistedMod c →ₗ[R] TwistedAlg c where
  toFun u := ⟨T u.fst, S u.snd + c.chi u.fst⟩
  map_add' _ _ := TwistedAlg.ext (map_add T _ _) (by simp [map_add]; abel)
  map_smul' _ _ := TwistedAlg.ext (map_smul T _ _) (by simp [map_smul, smul_add])

@[simp, grind =]
theorem twistedOp_fst (c : NonAbelianTwoCocycle T S) (u : TwistedMod c) :
    (twistedOp c u).fst = T u.fst := by rfl

@[simp, grind =]
theorem twistedOp_snd (c : NonAbelianTwoCocycle T S) (u : TwistedMod c) :
    (twistedOp c u).snd = S u.snd + c.chi u.fst := by rfl

instance instIsRelRotaBaxterOpTwistedOp (c : NonAbelianTwoCocycle T S)
    [LieModule.IsRelRotaBaxterOp T] [LieModule.IsRelRotaBaxterOp S] :
    LieModule.IsRelRotaBaxterOp (twistedOp c) where
  map_lie_relRotaBaxter u v := by
    have h := (twistedOp_rb_iff T S c.omega c.varpi c.chi c.mu c.rhoB c.rhoM).mpr
      ⟨c.l8', c.l9'⟩ (TwistedMod.toRawEquiv c u) (TwistedMod.toRawEquiv c v)
    exact congrArg (TwistedAlg.toRawEquiv c).symm h

/-- An equivalence of non-abelian `2`-cocycles `(ζ, η)` induces an isomorphism between the
corresponding twisted relative Rota–Baxter Lie algebras `(twistedOp c) ≃ (twistedOp c')`. -/
def twistedEquivOfCocycleEquiv {c c' : NonAbelianTwoCocycle T S}
    {ζ : A →ₗ[R] B} {η : V →ₗ[R] M} (h : c.IsEquivBy c' ζ η) :
    Equiv (twistedOp c) (twistedOp c') where
  toLieEquiv :=
    { toFun := fun u ↦ ⟨u.fst, u.snd + ζ u.fst⟩
      invFun := fun u ↦ ⟨u.fst, u.snd - ζ u.fst⟩
      left_inv := fun u ↦ TwistedAlg.ext rfl (add_sub_cancel_right u.snd (ζ u.fst))
      right_inv := fun u ↦ TwistedAlg.ext rfl (sub_add_cancel u.snd (ζ u.fst))
      map_add' := fun u v ↦ TwistedAlg.ext rfl (by simp; abel)
      map_smul' := fun r u ↦ TwistedAlg.ext rfl (by simp [smul_add])
      map_lie' := fun {u v} ↦ TwistedAlg.ext rfl <| by
        obtain ⟨h1, h2, _, _, _, _⟩ := (NonAbelianTwoCocycle.isEquivBy_def c c' ζ η).mp h
        have h1' := h1 u.fst v.fst
        have h2a := h2 u.fst v.snd
        have h2b := h2 v.fst u.snd
        simp only [TwistedAlg.lie_fst, TwistedAlg.lie_snd, map_add, add_lie, lie_add]
        rw [← lie_skew u.snd (ζ v.fst)]
        calc c.omega u.fst v.fst + c.rhoB u.fst v.snd - c.rhoB v.fst u.snd + ⁅u.snd, v.snd⁆ +
              ζ ⁅u.fst, v.fst⁆
            = (c.omega u.fst v.fst - c'.omega u.fst v.fst) +
                (c.rhoB u.fst v.snd - c'.rhoB u.fst v.snd) -
                (c.rhoB v.fst u.snd - c'.rhoB v.fst u.snd) +
                ζ ⁅u.fst, v.fst⁆ +
                (c'.omega u.fst v.fst + c'.rhoB u.fst v.snd - c'.rhoB v.fst u.snd +
                  ⁅u.snd, v.snd⁆) := by abel
          _ = (c'.rhoB u.fst (ζ v.fst) - c'.rhoB v.fst (ζ u.fst) - ζ ⁅u.fst, v.fst⁆ +
                  ⁅ζ u.fst, ζ v.fst⁆) +
                ⁅ζ u.fst, v.snd⁆ - ⁅ζ v.fst, u.snd⁆ + ζ ⁅u.fst, v.fst⁆ +
                (c'.omega u.fst v.fst + c'.rhoB u.fst v.snd - c'.rhoB v.fst u.snd +
                  ⁅u.snd, v.snd⁆) := by rw [h1', h2a, h2b]
          _ = c'.omega u.fst v.fst + (c'.rhoB u.fst v.snd + c'.rhoB u.fst (ζ v.fst)) -
                (c'.rhoB v.fst u.snd + c'.rhoB v.fst (ζ u.fst)) +
                (⁅u.snd, v.snd⁆ + ⁅ζ u.fst, v.snd⁆ +
                  (-⁅ζ v.fst, u.snd⁆ + ⁅ζ u.fst, ζ v.fst⁆)) := by
              abel }
  toLinearEquiv :=
    { toFun := fun u ↦ ⟨u.fst, u.snd + η u.fst⟩
      invFun := fun u ↦ ⟨u.fst, u.snd - η u.fst⟩
      left_inv := fun u ↦ TwistedMod.ext rfl (add_sub_cancel_right u.snd (η u.fst))
      right_inv := fun u ↦ TwistedMod.ext rfl (sub_add_cancel u.snd (η u.fst))
      map_add' := fun u v ↦ TwistedMod.ext rfl (by simp; abel)
      map_smul' := fun r u ↦ TwistedMod.ext rfl (by simp [smul_add]) }
  map_op' v := TwistedAlg.ext rfl <| by
    obtain ⟨_, _, _, _, h5, _⟩ := (NonAbelianTwoCocycle.isEquivBy_def c c' ζ η).mp h
    have h5' := neg_eq_zero.mpr (sub_eq_zero.mpr (h5 v.fst))
    change S (v.snd + η v.fst) + c'.chi v.fst =
      (twistedOp c v).snd + ζ (twistedOp c v).fst
    simp only [twistedOp_fst, twistedOp_snd, map_add]
    rw [← sub_eq_zero, ← h5']; abel
  map_lie_mod' x v := TwistedMod.ext rfl <| by
    obtain ⟨_, _, h3, h4, _, h6⟩ := (NonAbelianTwoCocycle.isEquivBy_def c c' ζ η).mp h
    have h3' := h3 x.fst v.snd
    have h4' := h4 v.fst x.snd
    have h6' := h6 x.fst v.fst
    change ⁅x, v⁆.snd + η ⁅x, v⁆.fst =
      ⁅(⟨x.fst, x.snd + ζ x.fst⟩ : TwistedAlg c'),
        (⟨v.fst, v.snd + η v.fst⟩ : TwistedMod c')⁆.snd
    simp only [TwistedMod.lie_fst, TwistedMod.lie_snd, add_lie, lie_add]
    rw [← sub_eq_zero]
    calc (c.rhoM x.fst v.snd - c.mu v.fst x.snd + c.varpi x.fst v.fst + ⁅x.snd, v.snd⁆ +
            η ⁅x.fst, v.fst⁆) -
          (c'.rhoM x.fst (v.snd + η v.fst) - c'.mu v.fst (x.snd + ζ x.fst) +
            c'.varpi x.fst v.fst +
            (⁅x.snd, v.snd⁆ + ⁅ζ x.fst, v.snd⁆ + (⁅x.snd, η v.fst⁆ + ⁅ζ x.fst, η v.fst⁆)))
        = (c.rhoM x.fst v.snd - c'.rhoM x.fst v.snd - ⁅ζ x.fst, v.snd⁆) -
            (c.mu v.fst x.snd - c'.mu v.fst x.snd + ⁅x.snd, η v.fst⁆) +
            ((c.varpi x.fst v.fst - c'.varpi x.fst v.fst) -
              (c'.rhoM x.fst (η v.fst) + ⁅ζ x.fst, η v.fst⁆ - c'.mu v.fst (ζ x.fst) -
                η ⁅x.fst, v.fst⁆)) := by
            simp only [map_add]; abel
      _ = 0 := by rw [h3', h4', h6']; abel

@[simp]
theorem twistedEquivOfCocycleEquiv_lieEquiv_apply {c c' : NonAbelianTwoCocycle T S}
    {ζ : A →ₗ[R] B} {η : V →ₗ[R] M} (h : c.IsEquivBy c' ζ η) (u : TwistedAlg c) :
    (twistedEquivOfCocycleEquiv h).toLieEquiv u = ⟨u.fst, u.snd + ζ u.fst⟩ := by
  rfl

@[simp]
theorem twistedEquivOfCocycleEquiv_linearEquiv_apply {c c' : NonAbelianTwoCocycle T S}
    {ζ : A →ₗ[R] B} {η : V →ₗ[R] M} (h : c.IsEquivBy c' ζ η) (u : TwistedMod c) :
    (twistedEquivOfCocycleEquiv h).toLinearEquiv u = ⟨u.fst, u.snd + η u.fst⟩ := by
  rfl

end BundledTwisted

end Papers.arxiv_2404_02752
