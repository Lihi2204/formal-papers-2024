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

/-!
# Polynomial Subspace Dimensions and Pivot Reduction for Single-Twist TGRS Codes

This module formalizes the deterministic polynomial-subspace results from Sections 5 and 6 of
Couvreur–Pratihar–Tanısalı–Zappatore (`arXiv:2412.15160v2`), under standard Lean axioms:

1. **Algorithm 1 upper bound (`subspace_mul_triple_finrank_le`, `prop_algorithm1_tgrs`,
   `prop_algorithm1_shorten`)**: if `E ≤ Polynomial.degreeLT F k`, `R = E ⊔ Submodule.span F {c}`,
   and `f₁, f₂, f₃ ∈ E`, then `mulSubspace (span {f₁, f₂, f₃}) R` has dimension at most
   `2 * k + 2`, together with its single-twist TGRS and shortened ideal specializations.
2. **High-degree product subspace and lower bound (`highDegreeMulSubspace`,
   `finrank_triple_mul_E_ge`)**: dimension characterization of `(f₁ E)_l` modulo
   `Polynomial.degreeLT F (2 * k - 1)` and the lower bound on `dim (f₁ E + f₂ E + f₃ E)`.
3. **Two-polynomial degree-bounded sum (`finrank_mul_degreeLT_sup_eq`,
   `finrank_mul_span_pair_degreeLT_eq`, `finrank_mul_subspace_sup_ge`)**: exact dimension
   `k + max (deg f) (deg g) - deg (gcd f g)` of `f F[X]_{<k} + g F[X]_{<k}` and codimension-one
   transfer to `E`.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_15160

open CodingTheory Polynomial

/-! ### Section 5: Upper bound for Algorithm 1 and TGRS / shortened specializations -/

section Algorithm1UpperBound

private theorem finite_of_le_degreeLT {F : Type*} [Field F] {k : ℕ} {E : Submodule F F[X]}
    (hE : E ≤ Polynomial.degreeLT F k) : FiniteDimensional F E :=
  Module.Finite.of_injective (Submodule.inclusion hE) (Submodule.inclusion_injective hE)

private theorem finite_sup_of_finite {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (A B : Submodule F V) [FiniteDimensional F A] [FiniteDimensional F B] :
    FiniteDimensional F (A ⊔ B : Submodule F V) := by
  let φ : A × B →ₗ[F] (A ⊔ B : Submodule F V) :=
    { toFun := fun p ↦ ⟨p.1.1 + p.2.1, Submodule.add_mem _
        (Submodule.mem_sup_left p.1.2) (Submodule.mem_sup_right p.2.2)⟩
      map_add' := fun p q ↦ by ext; simp [add_add_add_comm]
      map_smul' := fun r p ↦ by ext; simp [smul_add] }
  refine Module.Finite.of_surjective φ ?_
  rintro ⟨x, hx⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
  exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩

private theorem finrank_sup_le_add {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (A B : Submodule F V) [FiniteDimensional F A] [FiniteDimensional F B] :
    Module.finrank F (A ⊔ B : Submodule F V) ≤ Module.finrank F A + Module.finrank F B := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq A B
  omega

private theorem finrank_comap_subtype {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {A B : Submodule F V} (hAB : A ≤ B) :
    Module.finrank F (A.comap B.subtype : Submodule F B) = Module.finrank F A := by
  let eIso : (A.comap B.subtype : Submodule F B) ≃ₗ[F] A :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun y ↦ ⟨⟨y.1, hAB y.2⟩, y.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  exact eIso.finrank_eq

private theorem degreeLT_zero_eq_bot {R : Type*} [Semiring R] :
    Polynomial.degreeLT R 0 = ⊥ := by
  ext p
  rw [Polynomial.mem_degreeLT, Nat.cast_zero, Submodule.mem_bot]
  constructor
  · intro hp
    exact Polynomial.degree_eq_bot.mp (by
      cases hd : p.degree with
      | bot => rfl
      | coe d =>
        rw [hd] at hp
        exact absurd hp (not_lt.mpr (WithBot.coe_le_coe.mpr (Nat.zero_le d))))
  · rintro rfl; simp

private theorem mulSubspace_span_singleton_left {R : Type*} [CommSemiring R]
    (f : R[X]) (Q : Submodule R R[X]) :
    Polynomial.mulSubspace (Submodule.span R {f}) Q = Q.map (LinearMap.mulLeft R f) := by
  refine le_antisymm ?_ ?_
  · rw [Polynomial.mulSubspace_def, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp ha
    exact ⟨r • b, Submodule.smul_mem _ r hb, by simp [LinearMap.mulLeft_apply]⟩
  · rw [Submodule.map_le_iff_le_comap]
    exact fun b hb ↦ Polynomial.mul_mem_mulSubspace (Submodule.subset_span rfl) hb

private theorem mulSubspace_span_singleton_right {R : Type*} [CommSemiring R]
    (S : Submodule R R[X]) (c : R[X]) :
    Polynomial.mulSubspace S (Submodule.span R {c}) = S.map (LinearMap.mulRight R c) := by
  refine le_antisymm ?_ ?_
  · rw [Polynomial.mulSubspace_def, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hb
    exact ⟨r • a, Submodule.smul_mem _ r ha, by simp [LinearMap.mulRight_apply]⟩
  · rw [Submodule.map_le_iff_le_comap]
    exact fun a ha ↦ Polynomial.mul_mem_mulSubspace ha (Submodule.subset_span rfl)

/-- **Proposition (`prop:algorithm1`, general polynomial form)**: if `E ≤ Polynomial.degreeLT F k`,
`R = E ⊔ Submodule.span F {c}`, and `f₁, f₂, f₃ ∈ E`, then the polynomial product subspace
`mulSubspace (Submodule.span F {f₁, f₂, f₃}) R` has dimension at most `2 * k + 2`. -/
theorem subspace_mul_triple_finrank_le {F : Type*} [Field F] {k : ℕ}
    {E : Submodule F F[X]} (hE : E ≤ Polynomial.degreeLT F k) (c : F[X])
    {f₁ f₂ f₃ : F[X]} (hf₁ : f₁ ∈ E) (hf₂ : f₂ ∈ E) (hf₃ : f₃ ∈ E) :
    Module.finrank F
      (Polynomial.mulSubspace (Submodule.span F {f₁, f₂, f₃}) (E ⊔ Submodule.span F {c})) ≤
      2 * k + 2 := by
  have : FiniteDimensional F E := finite_of_le_degreeLT hE
  have : FiniteDimensional F (Submodule.span F ({c} : Set F[X])) :=
    FiniteDimensional.span_of_finite F (Set.finite_singleton c)
  have : FiniteDimensional F ((E ⊔ Submodule.span F {c} : Submodule F F[X])) :=
    finite_sup_of_finite _ _
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hEbot : E = ⊥ := eq_bot_iff.mpr (hE.trans degreeLT_zero_eq_bot.le)
    rw [hEbot] at hf₁ hf₂ hf₃
    rw [Submodule.mem_bot] at hf₁ hf₂ hf₃
    subst hf₁; subst hf₂; subst hf₃
    have hsp : Submodule.span F ({(0 : F[X]), 0, 0} : Set F[X]) = ⊥ := by
      rw [eq_bot_iff, Submodule.span_le]
      intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl <;> simp
    rw [hsp, Polynomial.mulSubspace_bot_left, finrank_bot]
    omega
  · have hspanE : Submodule.span F ({f₁, f₂, f₃} : Set F[X]) ≤ E := by
      rw [Submodule.span_le]
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hsub1 : Polynomial.mulSubspace (Submodule.span F {f₁, f₂, f₃}) E ≤
        Polynomial.degreeLT F (2 * k - 1) := by
      refine (Polynomial.mulSubspace_mono (hspanE.trans hE) hE).trans_eq ?_
      rw [← Polynomial.squareSubspace_def]
      exact Polynomial.squareSubspace_degreeLT hk
    have hfinS : Set.Finite ({f₁, f₂, f₃} : Set F[X]) :=
      ((Set.finite_singleton _).insert _).insert _
    have : FiniteDimensional F (Submodule.span F ({f₁, f₂, f₃} : Set F[X])) :=
      FiniteDimensional.span_of_finite F hfinS
    have hsub2_fin : FiniteDimensional F
        (Polynomial.mulSubspace (Submodule.span F {f₁, f₂, f₃}) (Submodule.span F {c})) := by
      rw [mulSubspace_span_singleton_right]
      exact Module.Finite.map _ _
    have hsub1_fin : FiniteDimensional F
        (Polynomial.mulSubspace (Submodule.span F {f₁, f₂, f₃}) E) :=
      Submodule.finiteDimensional_of_le hsub1
    have h1 : Module.finrank F
        (Polynomial.mulSubspace (Submodule.span F {f₁, f₂, f₃}) (E ⊔ Submodule.span F {c})) ≤
        Module.finrank F (Polynomial.degreeLT F (2 * k - 1)) +
          Module.finrank F
            (Polynomial.mulSubspace (Submodule.span F {f₁, f₂, f₃}) (Submodule.span F {c})) := by
      rw [Polynomial.mulSubspace_sup_right]
      exact (finrank_sup_le_add _ _).trans (Nat.add_le_add_right (Submodule.finrank_mono hsub1) _)
    have h2 : Module.finrank F
        (Polynomial.mulSubspace (Submodule.span F {f₁, f₂, f₃}) (Submodule.span F {c})) ≤ 3 := by
      rw [mulSubspace_span_singleton_right]
      refine (Submodule.finrank_map_le _ _).trans ?_
      classical
      have hs : Module.finrank F (Submodule.span F ({f₁, f₂, f₃} : Set F[X])) ≤
          ({f₁, f₂, f₃} : Set F[X]).toFinset.card :=
        finrank_span_le_card ({f₁, f₂, f₃} : Set F[X])
      have hcard : ({f₁, f₂, f₃} : Set F[X]).toFinset.card ≤ 3 := by
        simpa [Set.toFinset_insert, Set.toFinset_singleton] using
          (Finset.card_insert_le f₁ {f₂, f₃}).trans
            (Nat.succ_le_succ (Finset.card_insert_le f₂ {f₃}))
      exact hs.trans hcard
    rw [Polynomial.finrank_degreeLT] at h1
    omega

/-- A single-twist TGRS polynomial subspace decomposes as `monomialOmit F k {↑h}` joined with
the span of the single twisted monomial `X ^ (h : ℕ) + C η * X ^ (k - 1 + t)`. -/
theorem tgrsPolySubspace_singleton_eq_monomialOmit_sup {F : Type*} [Field F] {k : ℕ}
    (h : Fin k) (t : ℕ) (η : F) :
    tgrsPolySubspace (![h] : Fin 1 → Fin k) ![t] ![η] =
      Polynomial.monomialOmit F k {(h : ℕ)} ⊔
        Submodule.span F
          {Polynomial.X ^ (h : ℕ) + Polynomial.C η * Polynomial.X ^ (k - 1 + t)} := by
  let c : F[X] := Polynomial.X ^ (h : ℕ) + Polynomial.C η * Polynomial.X ^ (k - 1 + t)
  refine le_antisymm ?_ ?_
  · intro p hp
    rw [mem_tgrsPolySubspace] at hp
    obtain ⟨f, rfl⟩ := hp
    have hsplit : (∑ j : Fin k, Polynomial.monomial (j : ℕ) (f j)) =
        (∑ j ∈ Finset.univ.erase h, Polynomial.monomial (j : ℕ) (f j)) +
          Polynomial.monomial (h : ℕ) (f h) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ h), add_comm]
    have heq : tgrsTwistedPoly (![h] : Fin 1 → Fin k) ![t] ![η] f =
        (∑ j ∈ Finset.univ.erase h, Polynomial.monomial (j : ℕ) (f j)) + f h • c := by
      rw [tgrsTwistedPoly_apply, Fin.sum_univ_one, hsplit]
      simp only [Matrix.cons_val_zero, c, Algebra.smul_def, Polynomial.algebraMap_eq]
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul]
      ring
    rw [heq]
    refine Submodule.add_mem _ (Submodule.mem_sup_left ?_)
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
    refine Submodule.sum_mem _ fun j hj ↦ ?_
    have hjh : j ≠ h := (Finset.mem_erase.mp hj).1
    rw [← Polynomial.smul_X_eq_monomial]
    refine Submodule.smul_mem _ _ ?_
    rw [Polynomial.X_pow_mem_monomialOmit_iff]
    exact ⟨j.isLt, fun hmem ↦ hjh (Fin.ext (Set.mem_singleton_iff.mp hmem))⟩
  · refine sup_le ?_ ?_
    · intro p hp
      rw [Polynomial.mem_monomialOmit] at hp
      rw [mem_tgrsPolySubspace]
      refine ⟨fun j ↦ p.coeff (j : ℕ), ?_⟩
      rw [tgrsTwistedPoly_apply, Fin.sum_univ_one]
      simp only [Matrix.cons_val_zero, hp.2 _ rfl, mul_zero, map_zero, add_zero]
      ext m
      have hcoeff : (∑ j : Fin k, Polynomial.monomial (j : ℕ) (p.coeff (j : ℕ))).coeff m =
          ∑ j : Fin k, (Polynomial.monomial (j : ℕ) (p.coeff (j : ℕ))).coeff m := by
        classical
        induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
        | empty => simp
        | insert a s ha _ => simp [Finset.sum_insert ha]
      rw [hcoeff]
      by_cases hmk : m < k
      · rw [Finset.sum_eq_single (⟨m, hmk⟩ : Fin k)]
        · simp
        · intro j _ hne
          have hval : (j : ℕ) ≠ m := fun hv ↦ hne (Fin.ext hv)
          simp [Polynomial.coeff_monomial, hval]
        · intro hm; exact absurd (Finset.mem_univ (⟨m, hmk⟩ : Fin k)) hm
      · have hp0 : p.coeff m = 0 := Polynomial.coeff_eq_zero_of_degree_lt
          ((Polynomial.mem_degreeLT.mp hp.1).trans_le (Nat.cast_le.mpr (Nat.le_of_not_lt hmk)))
        rw [hp0, Finset.sum_eq_zero]
        intro j _
        have hval : (j : ℕ) ≠ m := Nat.ne_of_lt (lt_of_lt_of_le j.isLt (Nat.le_of_not_lt hmk))
        simp [Polynomial.coeff_monomial, hval]
    · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, mem_tgrsPolySubspace]
      refine ⟨fun j ↦ if j = h then 1 else 0, ?_⟩
      rw [tgrsTwistedPoly_apply, Fin.sum_univ_one]
      simp only [Matrix.cons_val_zero, ↓reduceIte, mul_one]
      have hsum : (∑ j : Fin k, Polynomial.monomial (j : ℕ) (if j = h then (1 : F) else 0)) =
          Polynomial.X ^ (h : ℕ) := by
        rw [Finset.sum_eq_single h]
        · simp [← Polynomial.C_mul_X_pow_eq_monomial]
        · intro j _ hne; simp [hne]
        · intro hh; exact absurd (Finset.mem_univ h) hh
      rw [hsum, ← Polynomial.C_mul_X_pow_eq_monomial]

/-- **Proposition (`prop:algorithm1`, single-twist TGRS specialization)**: if `f₁, f₂, f₃` belong
to `Polynomial.monomialOmit F k {(h : ℕ)}`, then `mulSubspace (span {f₁, f₂, f₃}) P` has
dimension at most `2 * k + 2` for `P = tgrsPolySubspace ![h] ![t] ![η]`. -/
theorem prop_algorithm1_tgrs {F : Type*} [Field F] {k : ℕ} (h : Fin k) (t : ℕ) (η : F)
    {f₁ f₂ f₃ : F[X]}
    (hf₁ : f₁ ∈ Polynomial.monomialOmit F k {(h : ℕ)})
    (hf₂ : f₂ ∈ Polynomial.monomialOmit F k {(h : ℕ)})
    (hf₃ : f₃ ∈ Polynomial.monomialOmit F k {(h : ℕ)}) :
    Module.finrank F
      (Polynomial.mulSubspace (Submodule.span F {f₁, f₂, f₃})
        (tgrsPolySubspace (![h] : Fin 1 → Fin k) ![t] ![η])) ≤ 2 * k + 2 := by
  rw [tgrsPolySubspace_singleton_eq_monomialOmit_sup]
  exact subspace_mul_triple_finrank_le (Polynomial.monomialOmit_le_degreeLT k {(h : ℕ)})
    _ hf₁ hf₂ hf₃

/-- The polynomial subspace shortened by divisibility by `p : F[X]`, corresponding to
`P ∩ (p)` in the paper. -/
def shortenedPolySubspace {R : Type*} [CommSemiring R] (p : R[X]) (P : Submodule R R[X]) :
    Submodule R R[X] :=
  P ⊓ LinearMap.range (LinearMap.mulLeft R p)

/-- Defining ideal-intersection presentation of `shortenedPolySubspace`. -/
theorem shortenedPolySubspace_def {R : Type*} [CommSemiring R] (p : R[X])
    (P : Submodule R R[X]) :
    shortenedPolySubspace p P = P ⊓ LinearMap.range (LinearMap.mulLeft R p) := (rfl)

/-- Membership in `shortenedPolySubspace p P` holds iff `f ∈ P` and `p ∣ f`. -/
@[simp, grind =]
theorem mem_shortenedPolySubspace {R : Type*} [CommSemiring R] {p : R[X]}
    {P : Submodule R R[X]} {f : R[X]} :
    f ∈ shortenedPolySubspace p P ↔ f ∈ P ∧ p ∣ f := by
  rw [shortenedPolySubspace_def, Submodule.mem_inf, LinearMap.mem_range]
  exact and_congr_right fun _ ↦ ⟨fun ⟨g, hg⟩ ↦ ⟨g, hg.symm⟩, fun ⟨g, hg⟩ ↦ ⟨g, hg.symm⟩⟩

private theorem shortenedPolySubspace_eq_map_comap {R : Type*} [CommSemiring R]
    (p : R[X]) (P : Submodule R R[X]) :
    shortenedPolySubspace p P = (P.comap (LinearMap.mulLeft R p)).map (LinearMap.mulLeft R p) := by
  ext f
  rw [mem_shortenedPolySubspace, Submodule.mem_map]
  constructor
  · rintro ⟨hf, g, rfl⟩
    exact ⟨g, hf, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨hg, g, rfl⟩

private theorem mulSubspace_map_mulLeft {R : Type*} [CommSemiring R] (p : R[X])
    (A B : Submodule R R[X]) :
    Polynomial.mulSubspace (A.map (LinearMap.mulLeft R p)) (B.map (LinearMap.mulLeft R p)) =
      (Polynomial.mulSubspace A B).map (LinearMap.mulLeft R (p * p)) := by
  refine le_antisymm ?_ ?_
  · rw [Polynomial.mulSubspace_def, Submodule.span_le]
    rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    refine ⟨a * b, Polynomial.mul_mem_mulSubspace ha hb, ?_⟩
    simp only [LinearMap.mulLeft_apply]
    ring
  · rw [Submodule.map_le_iff_le_comap, Polynomial.mulSubspace_def, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    change (p * p) * (a * b) ∈
      Polynomial.mulSubspace (A.map (LinearMap.mulLeft R p)) (B.map (LinearMap.mulLeft R p))
    have hmul : (p * p) * (a * b) = (p * a) * (p * b) := by ring
    rw [hmul]
    exact Polynomial.mul_mem_mulSubspace (Submodule.mem_map_of_mem ha)
      (Submodule.mem_map_of_mem hb)

private theorem comap_sup_singleton_eq {F : Type*} [Field F] (p c : F[X])
    (E : Submodule F F[X]) :
    ∃ c' : F[X],
      (E ⊔ Submodule.span F {c}).comap (LinearMap.mulLeft F p) =
        E.comap (LinearMap.mulLeft F p) ⊔ Submodule.span F {c'} := by
  let E' := E.comap (LinearMap.mulLeft F p)
  let R' := (E ⊔ Submodule.span F {c}).comap (LinearMap.mulLeft F p)
  by_cases hsub : R' ≤ E'
  · refine ⟨0, le_antisymm ?_ ?_⟩
    · exact hsub.trans le_sup_left
    · simp only [Submodule.span_zero_singleton, sup_bot_eq]
      exact Submodule.comap_mono le_sup_left
  · obtain ⟨c', hc'R, hc'E⟩ := IsConcreteLE.not_le_iff_exists.mp hsub
    refine ⟨c', le_antisymm ?_ ?_⟩
    · intro g hgR
      have hgc' : p * c' ∈ E ⊔ Submodule.span F {c} := hc'R
      have hgg : p * g ∈ E ⊔ Submodule.span F {c} := hgR
      obtain ⟨e₀, he₀, s₀, hs₀, heqc'⟩ := Submodule.mem_sup.mp hgc'
      obtain ⟨e₁, he₁, s₁, hs₁, heqg⟩ := Submodule.mem_sup.mp hgg
      obtain ⟨a₀, ha₀⟩ := Submodule.mem_span_singleton.mp hs₀
      obtain ⟨a₁, ha₁⟩ := Submodule.mem_span_singleton.mp hs₁
      have ha₀_ne : a₀ ≠ 0 := by
        intro h0
        rw [h0, zero_smul] at ha₀
        rw [← ha₀, add_zero] at heqc'
        exact hc'E (by change p * c' ∈ E; rw [← heqc']; exact he₀)
      let lam : F := a₁ / a₀
      have hdiff : p * (g - lam • c') ∈ E := by
        have h1 : p * (g - lam • c') = p * g - lam • (p * c') := by
          simp only [mul_sub, mul_smul_comm]
        rw [h1, ← heqg, ← heqc', ← ha₀, ← ha₁]
        have hcancel : (e₁ + a₁ • c) - lam • (e₀ + a₀ • c) = e₁ - lam • e₀ := by
          have hlam : lam * a₀ = a₁ := div_mul_cancel₀ a₁ ha₀_ne
          calc
            (e₁ + a₁ • c) - lam • (e₀ + a₀ • c) =
                (e₁ - lam • e₀) + (a₁ - lam * a₀) • c := by
              rw [smul_add, smul_smul, sub_smul]; abel
            _ = e₁ - lam • e₀ := by rw [hlam, sub_self, zero_smul, add_zero]
        rw [hcancel]
        exact Submodule.sub_mem _ he₁ (Submodule.smul_mem _ _ he₀)
      have hdecomp : g = (g - lam • c') + lam • c' := by abel
      rw [hdecomp]
      exact Submodule.add_mem _ (Submodule.mem_sup_left hdiff)
        (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
    · refine sup_le (Submodule.comap_mono le_sup_left) ?_
      rw [Submodule.span_le, Set.singleton_subset_iff]
      exact hc'R

/-- **Proposition (`prop:algorithm1`, shortened polynomial space specialization)**: for any
`E ≤ Polynomial.degreeLT F k`, `R = E ⊔ Submodule.span F {c}`, and deleted set `I : Finset ι`,
elements `f₁, f₂, f₃` in `shortenedPolySubspace (vanishingPoly α I) E` satisfy
`finrank F (mulSubspace (span {f₁, f₂, f₃}) (shortenedPolySubspace (vanishingPoly α I) R)) ≤`
`2 * (k - I.card) + 2`. -/
theorem prop_algorithm1_shorten {F ι : Type*} [Field F] {k : ℕ}
    (α : ι → F) (I : Finset ι) {E : Submodule F F[X]} (hE : E ≤ Polynomial.degreeLT F k)
    (c : F[X]) {f₁ f₂ f₃ : F[X]}
    (hf₁ : f₁ ∈ shortenedPolySubspace (vanishingPoly α I) E)
    (hf₂ : f₂ ∈ shortenedPolySubspace (vanishingPoly α I) E)
    (hf₃ : f₃ ∈ shortenedPolySubspace (vanishingPoly α I) E) :
    Module.finrank F
      (Polynomial.mulSubspace (Submodule.span F {f₁, f₂, f₃})
        (shortenedPolySubspace (vanishingPoly α I) (E ⊔ Submodule.span F {c}))) ≤
      2 * (k - I.card) + 2 := by
  let p := vanishingPoly α I
  obtain ⟨hf₁E, g₁, hg₁eq⟩ := mem_shortenedPolySubspace.mp hf₁
  obtain ⟨hf₂E, g₂, hg₂eq⟩ := mem_shortenedPolySubspace.mp hf₂
  obtain ⟨hf₃E, g₃, hg₃eq⟩ := mem_shortenedPolySubspace.mp hf₃
  have hg₁ : g₁ ∈ E.comap (LinearMap.mulLeft F p) := by
    change p * g₁ ∈ E; rw [← hg₁eq]; exact hf₁E
  have hg₂ : g₂ ∈ E.comap (LinearMap.mulLeft F p) := by
    change p * g₂ ∈ E; rw [← hg₂eq]; exact hf₂E
  have hg₃ : g₃ ∈ E.comap (LinearMap.mulLeft F p) := by
    change p * g₃ ∈ E; rw [← hg₃eq]; exact hf₃E
  have hsp : Submodule.span F ({f₁, f₂, f₃} : Set F[X]) =
      (Submodule.span F {g₁, g₂, g₃}).map (LinearMap.mulLeft F p) := by
    rw [Submodule.map_span]
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, LinearMap.mulLeft_apply]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨g₁, Or.inl rfl, hg₁eq.symm⟩
      · exact ⟨g₂, Or.inr (Or.inl rfl), hg₂eq.symm⟩
      · exact ⟨g₃, Or.inr (Or.inr rfl), hg₃eq.symm⟩
    · rintro ⟨y, (rfl | rfl | rfl), rfl⟩
      · exact Or.inl hg₁eq.symm
      · exact Or.inr (Or.inl hg₂eq.symm)
      · exact Or.inr (Or.inr hg₃eq.symm)
  have hR_eq : shortenedPolySubspace p (E ⊔ Submodule.span F {c}) =
      ((E ⊔ Submodule.span F {c}).comap (LinearMap.mulLeft F p)).map (LinearMap.mulLeft F p) :=
    shortenedPolySubspace_eq_map_comap p (E ⊔ Submodule.span F {c})
  rw [hsp, hR_eq, mulSubspace_map_mulLeft]
  obtain ⟨c', hc'⟩ := comap_sup_singleton_eq p c E
  rw [hc']
  have hE' : E.comap (LinearMap.mulLeft F p) ≤ Polynomial.degreeLT F (k - I.card) := by
    intro g hg
    rw [← vanishingPoly_mul_mem_degreeLT_iff α I k g]
    exact hE hg
  have : FiniteDimensional F (E.comap (LinearMap.mulLeft F p)) := finite_of_le_degreeLT hE'
  have : FiniteDimensional F (Submodule.span F ({c'} : Set F[X])) :=
    FiniteDimensional.span_of_finite F (Set.finite_singleton c')
  have : FiniteDimensional F
      ((E.comap (LinearMap.mulLeft F p) ⊔ Submodule.span F {c'} : Submodule F F[X])) :=
    finite_sup_of_finite _ _
  have : FiniteDimensional F (Submodule.span F ({g₁, g₂, g₃} : Set F[X])) :=
    FiniteDimensional.span_of_finite F (((Set.finite_singleton _).insert _).insert _)
  exact (Submodule.finrank_map_le _ _).trans
    (subspace_mul_triple_finrank_le hE' c' hg₁ hg₂ hg₃)

/-- **Proposition (`prop:algorithm1`, shortened single-twist TGRS specialization)**: for
`E = Polynomial.monomialOmit F k {(h : ℕ)}` and `R = tgrsPolySubspace ![h] ![t] ![η]`,
elements in `shortenedPolySubspace (vanishingPoly α I) E` satisfy the bound
`2 * (k - I.card) + 2`. -/
theorem prop_algorithm1_shorten_tgrs {F ι : Type*} [Field F] {k : ℕ} (h : Fin k) (t : ℕ)
    (η : F) (α : ι → F) (I : Finset ι) {f₁ f₂ f₃ : F[X]}
    (hf₁ : f₁ ∈ shortenedPolySubspace (vanishingPoly α I) (Polynomial.monomialOmit F k {(h : ℕ)}))
    (hf₂ : f₂ ∈ shortenedPolySubspace (vanishingPoly α I) (Polynomial.monomialOmit F k {(h : ℕ)}))
    (hf₃ : f₃ ∈ shortenedPolySubspace (vanishingPoly α I) (Polynomial.monomialOmit F k {(h : ℕ)})) :
    Module.finrank F
      (Polynomial.mulSubspace (Submodule.span F {f₁, f₂, f₃})
        (shortenedPolySubspace (vanishingPoly α I)
          (tgrsPolySubspace (![h] : Fin 1 → Fin k) ![t] ![η]))) ≤
      2 * (k - I.card) + 2 := by
  rw [tgrsPolySubspace_singleton_eq_monomialOmit_sup]
  exact prop_algorithm1_shorten α I (Polynomial.monomialOmit_le_degreeLT k {(h : ℕ)})
    _ hf₁ hf₂ hf₃

end Algorithm1UpperBound

/-! ### Section 6: High-degree product subspace `(f₁ E)_l` and triple product lower bound -/

section HighDegreeSetup

/-- Linear projection on `R[X]` extracting the degree-`≥ n` part `X ^ n * (f /ₘ X ^ n)`, whose
kernel is `Polynomial.degreeLT R n`. -/
def highDegreeProj (R : Type*) [CommRing R] (n : ℕ) : R[X] →ₗ[R] R[X] :=
  (LinearMap.mulLeft R (Polynomial.X ^ n)).comp (Polynomial.divByMonicHom (Polynomial.X ^ n))

/-- Defining formula for `highDegreeProj`. -/
theorem highDegreeProj_def (R : Type*) [CommRing R] (n : ℕ) :
    highDegreeProj R n =
      (LinearMap.mulLeft R (Polynomial.X ^ n)).comp
        (Polynomial.divByMonicHom (Polynomial.X ^ n)) := (rfl)

/-- Pointwise evaluation formula for `highDegreeProj`. -/
@[simp]
theorem highDegreeProj_apply (R : Type*) [CommRing R] (n : ℕ) (f : R[X]) :
    highDegreeProj R n f = Polynomial.X ^ n * (f /ₘ Polynomial.X ^ n) := (rfl)

/-- Over an integral domain, the kernel of `highDegreeProj R n` is `Polynomial.degreeLT R n`. -/
@[simp]
theorem ker_highDegreeProj (R : Type*) [CommRing R] [IsDomain R] (n : ℕ) :
    LinearMap.ker (highDegreeProj R n) = Polynomial.degreeLT R n := by
  ext f
  rw [LinearMap.mem_ker, highDegreeProj_apply, mul_eq_zero]
  have hXn : (Polynomial.X : R[X]) ^ n ≠ 0 := pow_ne_zero n Polynomial.X_ne_zero
  simp only [hXn, false_or]
  rw [Polynomial.divByMonic_eq_zero_iff (Polynomial.monic_X_pow n), Polynomial.mem_degreeLT,
    Polynomial.degree_X_pow]

/-- The **high-degree product subspace** `highDegreeMulSubspace F k f₁ E` representing `(f₁ E)_l`:
the projection of `f₁ • E` onto degrees `≥ 2 * k - 1`, canonically realized via
`highDegreeProj F (2 * k - 1)`. -/
def highDegreeMulSubspace (F : Type*) [Field F] (k : ℕ) (f₁ : F[X]) (E : Submodule F F[X]) :
    Submodule F F[X] :=
  (E.map (LinearMap.mulLeft F f₁)).map (highDegreeProj F (2 * k - 1))

/-- Defining presentation of `highDegreeMulSubspace`. -/
theorem highDegreeMulSubspace_def (F : Type*) [Field F] (k : ℕ) (f₁ : F[X])
    (E : Submodule F F[X]) :
    highDegreeMulSubspace F k f₁ E =
      (E.map (LinearMap.mulLeft F f₁)).map (highDegreeProj F (2 * k - 1)) := (rfl)

/-- Membership characterization for `highDegreeMulSubspace`. -/
@[simp, grind =]
theorem mem_highDegreeMulSubspace {F : Type*} [Field F] {k : ℕ} {f₁ : F[X]}
    {E : Submodule F F[X]} {y : F[X]} :
    y ∈ highDegreeMulSubspace F k f₁ E ↔
      ∃ e ∈ E, highDegreeProj F (2 * k - 1) (f₁ * e) = y := by
  rw [highDegreeMulSubspace_def, Submodule.mem_map]
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
    exact ⟨e, he, rfl⟩
  · rintro ⟨e, he, rfl⟩
    exact ⟨f₁ * e, ⟨e, he, rfl⟩, rfl⟩

private theorem natDegree_lt_of_mem_degreeLT {F : Type*} [Field F] {k : ℕ} {f : F[X]}
    (hf : f ∈ Polynomial.degreeLT F k) (hf0 : f ≠ 0) : f.natDegree < k :=
  (Polynomial.natDegree_lt_iff_degree_lt hf0).mpr (Polynomial.mem_degreeLT.mp hf)

private theorem mem_degreeLT_of_natDegree_lt {F : Type*} [Field F] {k : ℕ} {f : F[X]}
    (hdeg : f.natDegree < k) : f ∈ Polynomial.degreeLT F k := by
  by_cases hf0 : f = 0
  · subst hf0; exact Submodule.zero_mem _
  · exact Polynomial.mem_degreeLT.mpr ((Polynomial.natDegree_lt_iff_degree_lt hf0).mp hdeg)

private theorem natDegree_of_mem_sup_not_mem {F : Type*} [Field F] {k t : ℕ} (ht : 1 ≤ t)
    {E : Submodule F F[X]} (hE : E ≤ Polynomial.degreeLT F k) {c f₁ : F[X]}
    (hc0 : c ≠ 0) (hcdeg : c.natDegree = k - 1 + t)
    (hf₁R : f₁ ∈ E ⊔ Submodule.span F {c}) (hf₁E : f₁ ∉ E) :
    f₁ ≠ 0 ∧ f₁.natDegree = k - 1 + t := by
  obtain ⟨e, he, s, hs, rfl⟩ := Submodule.mem_sup.mp hf₁R
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hs
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0, zero_smul, add_zero] at hf₁E
    exact hf₁E he
  have hac0 : a • c ≠ 0 := smul_ne_zero ha0 hc0
  have hac_deg : (a • c).natDegree = k - 1 + t := by
    rw [Algebra.smul_def, Polynomial.algebraMap_eq, Polynomial.natDegree_C_mul ha0, hcdeg]
  by_cases he0 : e = 0
  · subst he0; rw [zero_add]; exact ⟨hac0, hac_deg⟩
  · have hed : e.natDegree < k := natDegree_lt_of_mem_degreeLT (hE he) he0
    have hlt : e.degree < (a • c).degree := by
      rw [Polynomial.degree_eq_natDegree he0, Polynomial.degree_eq_natDegree hac0, Nat.cast_lt]
      omega
    have hne : e + a • c ≠ 0 := by
      intro h0
      have hdeg := Polynomial.natDegree_add_eq_right_of_degree_lt hlt
      rw [h0, Polynomial.natDegree_zero] at hdeg
      omega
    exact ⟨hne, (Polynomial.natDegree_add_eq_right_of_degree_lt hlt).trans hac_deg⟩

/-- When `k ≤ t`, `highDegreeMulSubspace F k f₁ E` has exact dimension `k - 1`. -/
theorem finrank_highDegreeMulSubspace_of_le {F : Type*} [Field F] {k t : ℕ}
    {E : Submodule F F[X]} (hE : E ≤ Polynomial.degreeLT F k)
    (hEdim : Module.finrank F E = k - 1) {f₁ : F[X]} (hf₁0 : f₁ ≠ 0)
    (hf₁deg : f₁.natDegree = k - 1 + t) (hkt : k ≤ t) :
    Module.finrank F (highDegreeMulSubspace F k f₁ E) = k - 1 := by
  have : FiniteDimensional F E := finite_of_le_degreeLT hE
  let φ : E →ₗ[F] F[X] :=
    (highDegreeProj F (2 * k - 1)).comp ((LinearMap.mulLeft F f₁).comp E.subtype)
  have hrange : LinearMap.range φ = highDegreeMulSubspace F k f₁ E := by
    rw [highDegreeMulSubspace_def, LinearMap.range_comp, LinearMap.range_comp,
      Submodule.range_subtype]
  have hrank := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange, hEdim] at hrank
  have hker : LinearMap.ker φ = ⊥ := by
    rw [eq_bot_iff]
    intro e he
    rw [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
      LinearMap.mulLeft_apply, ← LinearMap.mem_ker, ker_highDegreeProj] at he
    rw [Submodule.mem_bot]
    by_contra he0
    have he1 : (e : F[X]) ≠ 0 := fun h ↦ he0 (Subtype.ext h)
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hbot : E = ⊥ := eq_bot_iff.mpr (hE.trans degreeLT_zero_eq_bot.le)
      have hemem : (e : F[X]) ∈ (⊥ : Submodule F F[X]) := hbot ▸ e.2
      exact he1 ((Submodule.mem_bot F).mp hemem)
    · have hmul0 : f₁ * (e : F[X]) ≠ 0 := mul_ne_zero hf₁0 he1
      have hlt := natDegree_lt_of_mem_degreeLT he hmul0
      rw [Polynomial.natDegree_mul hf₁0 he1, hf₁deg] at hlt
      omega
  rw [hker, finrank_bot, add_zero] at hrank
  exact hrank

/-- When `t < k`, `highDegreeMulSubspace F k f₁ E` has dimension `t - 1` if
`Polynomial.degreeLT F (k - t) ≤ E`, and `t` otherwise. -/
theorem finrank_highDegreeMulSubspace_of_lt {F : Type*} [Field F] {k t : ℕ} (ht : 1 ≤ t)
    {E : Submodule F F[X]} (hE : E ≤ Polynomial.degreeLT F k)
    (hEdim : Module.finrank F E = k - 1) {f₁ : F[X]} (hf₁0 : f₁ ≠ 0)
    (hf₁deg : f₁.natDegree = k - 1 + t) (htk : t < k) :
    (Polynomial.degreeLT F (k - t) ≤ E →
      Module.finrank F (highDegreeMulSubspace F k f₁ E) = t - 1) ∧
    (¬ Polynomial.degreeLT F (k - t) ≤ E →
      Module.finrank F (highDegreeMulSubspace F k f₁ E) = t) := by
  have : FiniteDimensional F E := finite_of_le_degreeLT hE
  let φ : E →ₗ[F] F[X] :=
    (highDegreeProj F (2 * k - 1)).comp ((LinearMap.mulLeft F f₁).comp E.subtype)
  have hrange : LinearMap.range φ = highDegreeMulSubspace F k f₁ E := by
    rw [highDegreeMulSubspace_def, LinearMap.range_comp, LinearMap.range_comp,
      Submodule.range_subtype]
  have hrank := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange, hEdim] at hrank
  have hker_eq : LinearMap.ker φ = (E ⊓ Polynomial.degreeLT F (k - t)).comap E.subtype := by
    ext e
    rw [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
      LinearMap.mulLeft_apply, ← LinearMap.mem_ker, ker_highDegreeProj,
      Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_inf]
    simp only [e.2, true_and]
    by_cases he0 : (e : F[X]) = 0
    · simp [he0]
    · have hmul0 : f₁ * (e : F[X]) ≠ 0 := mul_ne_zero hf₁0 he0
      constructor
      · intro hlt
        have hnd := natDegree_lt_of_mem_degreeLT hlt hmul0
        rw [Polynomial.natDegree_mul hf₁0 he0, hf₁deg] at hnd
        exact mem_degreeLT_of_natDegree_lt (by omega)
      · intro hlt
        have hnd := natDegree_lt_of_mem_degreeLT hlt he0
        refine mem_degreeLT_of_natDegree_lt ?_
        rw [Polynomial.natDegree_mul hf₁0 he0, hf₁deg]
        omega
  have hker_dim : Module.finrank F (LinearMap.ker φ) =
      Module.finrank F (E ⊓ Polynomial.degreeLT F (k - t) : Submodule F F[X]) := by
    rw [hker_eq]
    let eIso : ((E ⊓ Polynomial.degreeLT F (k - t)).comap E.subtype : Submodule F E) ≃ₗ[F]
        (E ⊓ Polynomial.degreeLT F (k - t) : Submodule F F[X]) :=
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, y.2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    exact eIso.finrank_eq
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq E (Polynomial.degreeLT F (k - t))
  rw [hEdim, Polynomial.finrank_degreeLT] at hgrass
  constructor
  · intro hsub
    have hsup : E ⊔ Polynomial.degreeLT F (k - t) = E := sup_eq_left.mpr hsub
    rw [hsup, hEdim] at hgrass
    rw [hker_dim] at hrank
    omega
  · intro hsub
    have hlt_sup : E < E ⊔ Polynomial.degreeLT F (k - t) := lt_of_le_of_ne le_sup_left
      fun heq ↦ hsub (le_sup_right.trans_eq heq.symm)
    have hle_deg : E ⊔ Polynomial.degreeLT F (k - t) ≤ Polynomial.degreeLT F k :=
      sup_le hE (Polynomial.degreeLT_mono (by omega))
    have : FiniteDimensional F ((E ⊔ Polynomial.degreeLT F (k - t) : Submodule F F[X])) :=
      finite_of_le_degreeLT hle_deg
    have h1 : k - 1 <
        Module.finrank F ((E ⊔ Polynomial.degreeLT F (k - t) : Submodule F F[X])) := by
      simpa [hEdim] using Submodule.finrank_lt_finrank_of_lt hlt_sup
    have h2 : Module.finrank F ((E ⊔ Polynomial.degreeLT F (k - t) : Submodule F F[X])) ≤ k := by
      simpa [Polynomial.finrank_degreeLT] using Submodule.finrank_mono hle_deg
    have hsup_dim :
        Module.finrank F ((E ⊔ Polynomial.degreeLT F (k - t) : Submodule F F[X])) = k := by
      omega
    rw [hsup_dim] at hgrass
    rw [hker_dim] at hrank
    omega

/-- **Exact `One_file.tex:L1506-1511` characterization of `(f₁ E)_l`**:
`dim (highDegreeMulSubspace F k f₁ E)` is `k - 1` when `k ≤ t`, and `t - 1` or `t` when `t < k`. -/
theorem finrank_highDegreeMulSubspace_cases {F : Type*} [Field F] {k t : ℕ} (ht : 1 ≤ t)
    {E : Submodule F F[X]} (hE : E ≤ Polynomial.degreeLT F k)
    (hEdim : Module.finrank F E = k - 1) {f₁ : F[X]} (hf₁0 : f₁ ≠ 0)
    (hf₁deg : f₁.natDegree = k - 1 + t) :
    (k ≤ t → Module.finrank F (highDegreeMulSubspace F k f₁ E) = k - 1) ∧
      (t < k → Module.finrank F (highDegreeMulSubspace F k f₁ E) = t - 1 ∨
        Module.finrank F (highDegreeMulSubspace F k f₁ E) = t) := by
  refine ⟨fun hkt ↦ finrank_highDegreeMulSubspace_of_le hE hEdim hf₁0 hf₁deg hkt,
    fun htk ↦ ?_⟩
  have hlt := finrank_highDegreeMulSubspace_of_lt ht hE hEdim hf₁0 hf₁deg htk
  by_cases hsub : Polynomial.degreeLT F (k - t) ≤ E
  · exact Or.inl (hlt.1 hsub)
  · exact Or.inr (hlt.2 hsub)

private theorem finrank_mul_triple_E_le_mul_triple_R {F : Type*} [Field F] {k : ℕ}
    {E : Submodule F F[X]} (hE : E ≤ Polynomial.degreeLT F k) (c : F[X]) (f₁ f₂ f₃ : F[X]) :
    Module.finrank F (Polynomial.mulSubspace (Submodule.span F {f₁, f₂, f₃}) E) ≤
      Module.finrank F
        (Polynomial.mulSubspace (Submodule.span F {f₁, f₂, f₃}) (E ⊔ Submodule.span F {c})) := by
  have : FiniteDimensional F E := finite_of_le_degreeLT hE
  have : FiniteDimensional F (Submodule.span F ({c} : Set F[X])) :=
    FiniteDimensional.span_of_finite F (Set.finite_singleton c)
  have : FiniteDimensional F ((E ⊔ Submodule.span F {c} : Submodule F F[X])) :=
    finite_sup_of_finite _ _
  have : FiniteDimensional F (Submodule.span F ({f₁, f₂, f₃} : Set F[X])) :=
    FiniteDimensional.span_of_finite F (((Set.finite_singleton _).insert _).insert _)
  exact Submodule.finrank_mono (Polynomial.mulSubspace_mono le_rfl le_sup_left)

/-- For any `E ≤ Polynomial.degreeLT F k`, `f₁ : F[X]`, and `f₂, f₃ ∈ E`,
`finrank (highDegreeMulSubspace F k f₁ E) + finrank (mulSubspace (span {f₂, f₃}) E) ≤`
`finrank (mulSubspace (span {f₁, f₂, f₃}) E)`. -/
theorem finrank_highDegree_add_pair_le_triple_E {F : Type*} [Field F] {k : ℕ}
    {E : Submodule F F[X]} (hE : E ≤ Polynomial.degreeLT F k)
    (f₁ : F[X]) {f₂ f₃ : F[X]} (hf₂ : f₂ ∈ E) (hf₃ : f₃ ∈ E) :
    Module.finrank F (highDegreeMulSubspace F k f₁ E) +
        Module.finrank F (Polynomial.mulSubspace (Submodule.span F {f₂, f₃}) E) ≤
      Module.finrank F (Polynomial.mulSubspace (Submodule.span F {f₁, f₂, f₃}) E) := by
  have : FiniteDimensional F E := finite_of_le_degreeLT hE
  have : FiniteDimensional F (Submodule.span F ({f₁, f₂, f₃} : Set F[X])) :=
    FiniteDimensional.span_of_finite F (((Set.finite_singleton _).insert _).insert _)
  let W := Polynomial.mulSubspace (Submodule.span F {f₁, f₂, f₃}) E
  let V := Polynomial.mulSubspace (Submodule.span F {f₂, f₃}) E
  let φ : W →ₗ[F] F[X] := (highDegreeProj F (2 * k - 1)).comp W.subtype
  have hrank := LinearMap.finrank_range_add_finrank_ker φ
  have hVW : V ≤ W := by
    refine Polynomial.mulSubspace_mono ?_ le_rfl
    rw [Submodule.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)
  have hVdeg : V ≤ Polynomial.degreeLT F (2 * k - 1) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hEbot : E = ⊥ := eq_bot_iff.mpr (hE.trans degreeLT_zero_eq_bot.le)
      have hVbot : V = ⊥ := by
        dsimp only [V]; rw [hEbot, Polynomial.mulSubspace_bot_right]
      rw [hVbot]; exact bot_le
    · have hsp : Submodule.span F ({f₂, f₃} : Set F[X]) ≤ E := by
        rw [Submodule.span_le]
        intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl <;> assumption
      refine (Polynomial.mulSubspace_mono (hsp.trans hE) hE).trans_eq ?_
      rw [← Polynomial.squareSubspace_def]
      exact Polynomial.squareSubspace_degreeLT hk
  have hV_ker : V.comap W.subtype ≤ LinearMap.ker φ := by
    intro w hw
    rw [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
      ← LinearMap.mem_ker, ker_highDegreeProj]
    exact hVdeg hw
  have hV_dim : Module.finrank F V ≤ Module.finrank F (LinearMap.ker φ) := by
    have heq : Module.finrank F V = Module.finrank F (V.comap W.subtype : Submodule F W) := by
      let eIso : (V.comap W.subtype : Submodule F W) ≃ₗ[F] V :=
        { toFun := fun x ↦ ⟨x.1.1, x.2⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          invFun := fun y ↦ ⟨⟨y.1, hVW y.2⟩, y.2⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      exact eIso.finrank_eq.symm
    rw [heq]
    exact Submodule.finrank_mono hV_ker
  have hH_range : highDegreeMulSubspace F k f₁ E ≤ LinearMap.range φ := by
    intro y hy
    obtain ⟨e, he, rfl⟩ := mem_highDegreeMulSubspace.mp hy
    have hmemW : f₁ * e ∈ W :=
      Polynomial.mul_mem_mulSubspace (Submodule.subset_span (by simp)) he
    exact ⟨⟨f₁ * e, hmemW⟩, rfl⟩
  have hH_dim : Module.finrank F (highDegreeMulSubspace F k f₁ E) ≤
      Module.finrank F (LinearMap.range φ) :=
    Submodule.finrank_mono hH_range
  change Module.finrank F (highDegreeMulSubspace F k f₁ E) + Module.finrank F V ≤ Module.finrank F W
  omega

/-- **Lower bound on `dim (f₁ E + f₂ E + f₃ E)` (`One_file.tex:L1514-1528`)**: when `1 ≤ t`,
`E ≤ degreeLT F k` with `finrank F E = k - 1`, `c ≠ 0` of degree `k - 1 + t`,
`f₁ ∈ (E ⊔ span {c}) \ E`, and `f₂, f₃ ∈ E`,
`k - 1 + finrank (mulSubspace {f₂, f₃} E) ≤ finrank (mulSubspace {f₁, f₂, f₃} E)` if `k ≤ t`,
and `t - 1 + finrank (mulSubspace {f₂, f₃} E) ≤ finrank (mulSubspace {f₁, f₂, f₃} E)`
if `t < k`. -/
theorem finrank_triple_mul_E_ge {F : Type*} [Field F] {k t : ℕ} (ht : 1 ≤ t)
    {E : Submodule F F[X]} (hE : E ≤ Polynomial.degreeLT F k)
    (hEdim : Module.finrank F E = k - 1) {c : F[X]} (hc0 : c ≠ 0)
    (hcdeg : c.natDegree = k - 1 + t) {f₁ f₂ f₃ : F[X]}
    (hf₁R : f₁ ∈ E ⊔ Submodule.span F {c}) (hf₁E : f₁ ∉ E)
    (hf₂ : f₂ ∈ E) (hf₃ : f₃ ∈ E) :
    (k ≤ t →
      k - 1 + Module.finrank F (Polynomial.mulSubspace (Submodule.span F {f₂, f₃}) E) ≤
        Module.finrank F (Polynomial.mulSubspace (Submodule.span F {f₁, f₂, f₃}) E)) ∧
    (t < k →
      t - 1 + Module.finrank F (Polynomial.mulSubspace (Submodule.span F {f₂, f₃}) E) ≤
        Module.finrank F (Polynomial.mulSubspace (Submodule.span F {f₁, f₂, f₃}) E)) := by
  obtain ⟨hf₁0, hf₁deg⟩ := natDegree_of_mem_sup_not_mem ht hE hc0 hcdeg hf₁R hf₁E
  have hbase := finrank_highDegree_add_pair_le_triple_E hE f₁ hf₂ hf₃
  have hcases := finrank_highDegreeMulSubspace_cases ht hE hEdim hf₁0 hf₁deg
  constructor
  · intro hkt
    rw [hcases.1 hkt] at hbase
    exact hbase
  · intro htk
    rcases hcases.2 htk with h1 | h2
    · rw [h1] at hbase; exact hbase
    · rw [h2] at hbase; omega

private theorem exists_basis_strictMono_natDegree :
    ∀ (k : ℕ) {F : Type*} [Field F] (E : Submodule F F[X]),
      E ≤ Polynomial.degreeLT F k →
      ∃ (m : ℕ) (e : Fin m → F[X]),
        m = Module.finrank F E ∧
        (∀ i, e i ∈ E) ∧ (∀ i, e i ≠ 0) ∧
        StrictMono (fun i ↦ (e i).natDegree) ∧
        Submodule.span F (Set.range e) = E := by
  intro k
  induction k with
  | zero =>
    intro F _ E hE
    have hEbot : E = ⊥ := eq_bot_iff.mpr (hE.trans degreeLT_zero_eq_bot.le)
    subst hEbot
    rw [finrank_bot]
    exact ⟨0, Fin.elim0, rfl, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, by simp⟩
  | succ k ih =>
    intro F _ E hE
    let E₀ := E ⊓ Polynomial.degreeLT F k
    have hE₀ : E₀ ≤ Polynomial.degreeLT F k := inf_le_right
    obtain ⟨m₀, e₀, hm₀, he₀E, he₀0, he₀mono, he₀span⟩ := ih E₀ hE₀
    have : FiniteDimensional F E := finite_of_le_degreeLT hE
    have : FiniteDimensional F E₀ := finite_of_le_degreeLT hE₀
    by_cases hsub : E ≤ Polynomial.degreeLT F k
    · have hEeq : E₀ = E := inf_eq_left.mpr hsub
      exact ⟨m₀, e₀, by rw [hm₀, hEeq], fun i ↦ (he₀E i).1, he₀0, he₀mono,
        he₀span.trans hEeq⟩
    · obtain ⟨p, hpE, hpdeg⟩ := IsConcreteLE.not_le_iff_exists.mp hsub
      have hp0 : p ≠ 0 := by
        intro h0; rw [h0] at hpdeg; exact hpdeg (Submodule.zero_mem _)
      have hp_lt : p.natDegree < k + 1 := natDegree_lt_of_mem_degreeLT (hE hpE) hp0
      have hp_ge : k ≤ p.natDegree := by
        by_contra hlt
        exact hpdeg (mem_degreeLT_of_natDegree_lt (by omega))
      have hp_deg : p.natDegree = k := by omega
      have hEeq : E₀ ⊔ Submodule.span F {p} = E := by
        refine le_antisymm (sup_le inf_le_left (Submodule.span_le.mpr (by simpa))) ?_
        intro q hq
        let a : F := q.coeff k / p.coeff k
        have hpk0 : p.coeff k ≠ 0 := by
          rw [← hp_deg]; exact Polynomial.leadingCoeff_ne_zero.mpr hp0
        have hqdiff_coeff : (q - a • p).coeff k = 0 := by
          simp only [Polynomial.coeff_sub, Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, a]
          rw [div_mul_cancel₀ _ hpk0, sub_self]
        have hqdiff_lt : q - a • p ∈ Polynomial.degreeLT F k := by
          by_cases h0 : q - a • p = 0
          · rw [h0]; exact Submodule.zero_mem _
          · have hmemE := Submodule.sub_mem _ hq (Submodule.smul_mem _ a hpE)
            have hd := natDegree_lt_of_mem_degreeLT (hE hmemE) h0
            have hne : (q - a • p).natDegree ≠ k := by
              intro heq
              apply Polynomial.leadingCoeff_ne_zero.mpr h0
              rw [Polynomial.leadingCoeff, heq, hqdiff_coeff]
            exact mem_degreeLT_of_natDegree_lt (by omega)
        have hqdiff : q - a • p ∈ E₀ :=
          ⟨Submodule.sub_mem _ hq (Submodule.smul_mem _ a hpE), hqdiff_lt⟩
        have hdecomp : q = (q - a • p) + a • p := by abel
        rw [hdecomp]
        exact Submodule.add_mem _ (Submodule.mem_sup_left hqdiff)
          (Submodule.mem_sup_right (Submodule.smul_mem _ a (Submodule.subset_span rfl)))
      have hp_not_E₀ : p ∉ E₀ := fun h ↦ hpdeg h.2
      have hlt_dim : Module.finrank F E₀ < Module.finrank F E := by
        have hlt : E₀ < E := lt_of_le_of_ne inf_le_left fun heq ↦ hp_not_E₀ (heq ▸ hpE)
        exact Submodule.finrank_lt_finrank_of_lt hlt
      have hle_dim : Module.finrank F E ≤ Module.finrank F E₀ + 1 := by
        rw [← hEeq]
        have : FiniteDimensional F (Submodule.span F ({p} : Set F[X])) :=
          FiniteDimensional.span_of_finite F (Set.finite_singleton p)
        have h1 := finrank_sup_le_add E₀ (Submodule.span F {p})
        have h2 : Module.finrank F (Submodule.span F ({p} : Set F[X])) ≤ 1 := by
          classical
          exact (finrank_span_le_card ({p} : Set F[X])).trans (by simp)
        omega
      have hdim_eq : m₀ + 1 = Module.finrank F E := by omega
      refine ⟨m₀ + 1, Fin.snoc e₀ p, hdim_eq, ?_, ?_, ?_, ?_⟩
      · intro i
        exact Fin.lastCases (by simpa using hpE) (fun j ↦ by simpa using (he₀E j).1) i
      · intro i
        exact Fin.lastCases (by simpa using hp0) (fun j ↦ by simpa using he₀0 j) i
      · intro i j hij
        refine Fin.lastCases ?_ (fun j₀ hj₀ ↦ ?_) j hij
        · intro hi_lt
          rcases Fin.eq_castSucc_of_ne_last (Fin.ne_of_lt hi_lt) with ⟨i₀, rfl⟩
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          have hi₀_lt : (e₀ i₀).natDegree < k :=
            natDegree_lt_of_mem_degreeLT (he₀E i₀).2 (he₀0 i₀)
          omega
        · rcases Fin.eq_castSucc_of_ne_last
            (Fin.ne_of_lt (lt_trans hj₀ (Fin.castSucc_lt_last j₀))) with ⟨i₀, rfl⟩
          simp only [Fin.snoc_castSucc]
          exact he₀mono (Fin.castSucc_lt_castSucc_iff.mp hj₀)
      · have hrange : Set.range (Fin.snoc e₀ p) = Set.range e₀ ∪ {p} := by
          ext x
          simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
          constructor
          · rintro ⟨i, rfl⟩
            refine Fin.lastCases (Or.inr (by simp)) (fun j ↦ Or.inl ⟨j, by simp⟩) i
          · rintro (⟨j, rfl⟩ | hxp)
            · exact ⟨j.castSucc, by simp⟩
            · exact ⟨Fin.last m₀, by simp [hxp]⟩
        rw [hrange, Submodule.span_union, he₀span, hEeq]

private theorem natDegree_mem_range_of_mem_span {F : Type*} [Field F] {m : ℕ}
    {e : Fin m → F[X]} (he0 : ∀ i, e i ≠ 0) (hemono : StrictMono (fun i ↦ (e i).natDegree))
    {x : F[X]} (hx : x ∈ Submodule.span F (Set.range e)) (hx0 : x ≠ 0) :
    ∃ i : Fin m, x.natDegree = (e i).natDegree := by
  classical
  rw [Submodule.mem_span_range_iff_exists_fun] at hx
  obtain ⟨c, rfl⟩ := hx
  let S : Finset (Fin m) := Finset.univ.filter fun i ↦ c i ≠ 0
  have hSne : S.Nonempty := by
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    apply hx0
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi : i ∉ S := hEmpty ▸ Finset.notMem_empty i
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    rw [hi, zero_smul]
  let i₀ : Fin m := S.max' hSne
  have hi₀S : i₀ ∈ S := S.max'_mem hSne
  have hci₀ : c i₀ ≠ 0 := (Finset.mem_filter.mp hi₀S).2
  have hsum_eq : (∑ i : Fin m, c i • e i) =
      (∑ i ∈ S.erase i₀, c i • e i) + c i₀ • e i₀ := by
    have hsplit : (∑ i : Fin m, c i • e i) = ∑ i ∈ S, c i • e i := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
      rw [hi, zero_smul]
    rw [hsplit, ← Finset.add_sum_erase S _ hi₀S, add_comm]
  have hdeg_max : (c i₀ • e i₀).degree = ((e i₀).natDegree : WithBot ℕ) := by
    have hne : c i₀ • e i₀ ≠ 0 := smul_ne_zero hci₀ (he0 i₀)
    rw [Polynomial.degree_eq_natDegree hne, Algebra.smul_def, Polynomial.algebraMap_eq,
      Polynomial.natDegree_C_mul hci₀]
  have hdeg_rest : (∑ i ∈ S.erase i₀, c i • e i).degree < (c i₀ • e i₀).degree := by
    rw [hdeg_max]
    refine (Polynomial.degree_sum_le (S.erase i₀) _).trans_lt ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro i hi
    have hiS : i ∈ S := (Finset.mem_erase.mp hi).2
    have hine : i ≠ i₀ := (Finset.mem_erase.mp hi).1
    have hilt : i < i₀ := lt_of_le_of_ne (S.le_max' i hiS) hine
    have hci : c i ≠ 0 := (Finset.mem_filter.mp hiS).2
    have hne : c i • e i ≠ 0 := smul_ne_zero hci (he0 i)
    rw [Polynomial.degree_eq_natDegree hne, Algebra.smul_def, Polynomial.algebraMap_eq,
      Polynomial.natDegree_C_mul hci, Nat.cast_lt]
    exact hemono hilt
  refine ⟨i₀, ?_⟩
  rw [hsum_eq, Polynomial.natDegree_add_eq_right_of_degree_lt hdeg_rest,
    Algebra.smul_def, Polynomial.algebraMap_eq, Polynomial.natDegree_C_mul hci₀]

/-- **Missing exponent characterization (`One_file.tex:L1513`)**: if `1 ≤ k`,
`E ≤ Polynomial.degreeLT F k`, and `Module.finrank F E = k - 1`, there is a unique missing exponent
`t₁ < k` absent from the degrees of all nonzero elements of `E`, and for `1 ≤ t < k` we have
`Polynomial.degreeLT F (k - t) ≤ E ↔ 2 * k - 1 ≤ k - 1 + t + t₁`. -/
theorem exists_missing_natDegree {F : Type*} [Field F] {k : ℕ} (hk : 1 ≤ k)
    {E : Submodule F F[X]} (hE : E ≤ Polynomial.degreeLT F k)
    (hEdim : Module.finrank F E = k - 1) :
    ∃ t₁ : ℕ, t₁ < k ∧ (∀ x ∈ E, x ≠ 0 → x.natDegree ≠ t₁) ∧
      ∀ (t : ℕ), 1 ≤ t → t < k →
        (Polynomial.degreeLT F (k - t) ≤ E ↔ 2 * k - 1 ≤ k - 1 + t + t₁) := by
  classical
  obtain ⟨m, e, hm, heE, he0, hemono, hespan⟩ :=
    exists_basis_strictMono_natDegree k E hE
  have hm_eq : m = k - 1 := by rw [hm, hEdim]
  let D : Finset ℕ := Finset.univ.image fun i : Fin m ↦ (e i).natDegree
  have hD_card : D.card = k - 1 := by
    rw [Finset.card_image_of_injective _ hemono.injective, Finset.card_fin, hm_eq]
  have hD_sub : D ⊆ Finset.range k := by
    intro d hd
    rw [Finset.mem_image] at hd
    obtain ⟨i, _, rfl⟩ := hd
    exact Finset.mem_range.mpr (natDegree_lt_of_mem_degreeLT (hE (heE i)) (he0 i))
  have hdiff_card : (Finset.range k \ D).card = 1 := by
    rw [Finset.card_sdiff_of_subset hD_sub, Finset.card_range, hD_card]
    omega
  obtain ⟨t₁, ht₁_mem⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.range k \ D).card)
  rw [Finset.mem_sdiff, Finset.mem_range] at ht₁_mem
  rcases ht₁_mem with ⟨ht₁_lt, ht₁_not_D⟩
  have hno_t₁ : ∀ x ∈ E, x ≠ 0 → x.natDegree ≠ t₁ := by
    intro x hx hx0 heq
    rw [← hespan] at hx
    obtain ⟨i, hi⟩ := natDegree_mem_range_of_mem_span he0 hemono hx hx0
    apply ht₁_not_D
    rw [Finset.mem_image]
    exact ⟨i, Finset.mem_univ i, by rw [← hi, heq]⟩
  refine ⟨t₁, ht₁_lt, hno_t₁, fun t ht1 htk ↦ ?_⟩
  constructor
  · intro hsub
    by_contra hlt
    have ht₁_lt_kt : t₁ < k - t := by omega
    have hXmem : (Polynomial.X : F[X]) ^ t₁ ∈ E := by
      apply hsub
      rw [Polynomial.mem_degreeLT, Polynomial.degree_X_pow]
      exact Nat.cast_lt.mpr ht₁_lt_kt
    exact hno_t₁ (Polynomial.X ^ t₁) hXmem (pow_ne_zero t₁ Polynomial.X_ne_zero)
      (Polynomial.natDegree_X_pow t₁)
  · intro hineq
    have hkt_le_t₁ : k - t ≤ t₁ := by omega
    have hD_eq : D = (Finset.range k).erase t₁ := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro d hd
        exact Finset.mem_erase.mpr ⟨fun heq ↦ ht₁_not_D (heq ▸ hd), hD_sub hd⟩
      · rw [Finset.card_erase_of_mem (Finset.mem_range.mpr ht₁_lt), Finset.card_range, hD_card]
    have hstep : ∀ d : ℕ, d ≤ k - t → Polynomial.degreeLT F d ≤ E := by
      intro d
      induction d with
      | zero =>
        intro _
        rw [degreeLT_zero_eq_bot]
        exact bot_le
      | succ d ihd =>
        intro hd f hf
        by_cases hf0 : f = 0
        · rw [hf0]; exact Submodule.zero_mem _
        · have hfnat := natDegree_lt_of_mem_degreeLT hf hf0
          by_cases hlt : f.natDegree < d
          · exact ihd (by omega) (mem_degreeLT_of_natDegree_lt hlt)
          · have hfdeg : f.natDegree = d := by omega
            have hdD : d ∈ D := by
              rw [hD_eq, Finset.mem_erase, Finset.mem_range]
              exact ⟨by omega, by omega⟩
            rw [Finset.mem_image] at hdD
            obtain ⟨i, _, hi⟩ := hdD
            let a : F := f.coeff d / (e i).coeff d
            have heid : (e i).coeff d ≠ 0 := by
              rw [← hi]; exact Polynomial.leadingCoeff_ne_zero.mpr (he0 i)
            have hdiff_coeff : (f - a • e i).coeff d = 0 := by
              simp only [Polynomial.coeff_sub, Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, a]
              rw [div_mul_cancel₀ _ heid, sub_self]
            have hdiff_lt : f - a • e i ∈ Polynomial.degreeLT F d := by
              by_cases h0 : f - a • e i = 0
              · rw [h0]; exact Submodule.zero_mem _
              · have hdeg1 : (f - a • e i).natDegree < d + 1 := by
                  refine natDegree_lt_of_mem_degreeLT (sub_mem hf ?_) h0
                  have he_deg : a • e i ∈ Polynomial.degreeLT F (d + 1) := by
                    refine Submodule.smul_mem _ a (mem_degreeLT_of_natDegree_lt ?_)
                    omega
                  exact he_deg
                have hne : (f - a • e i).natDegree ≠ d := by
                  intro heq
                  apply Polynomial.leadingCoeff_ne_zero.mpr h0
                  rw [Polynomial.leadingCoeff, heq, hdiff_coeff]
                exact mem_degreeLT_of_natDegree_lt (by omega)
            have hdecomp : f = (f - a • e i) + a • e i := by abel
            rw [hdecomp]
            exact Submodule.add_mem _ (ihd (by omega) hdiff_lt)
              (Submodule.smul_mem _ a (heE i))
    exact hstep (k - t) le_rfl

end HighDegreeSetup

/-! ### Section 6: Exact dimension of `f F[X]_{<k} + g F[X]_{<k}` (Lemma `sum`) -/

section SumLemma

private theorem natDegree_gcd_comm {F : Type*} [Field F] [DecidableEq F] (f g : F[X]) :
    (EuclideanDomain.gcd f g).natDegree = (EuclideanDomain.gcd g f).natDegree := by
  have hd12 : EuclideanDomain.gcd f g ∣ EuclideanDomain.gcd g f :=
    EuclideanDomain.dvd_gcd (EuclideanDomain.gcd_dvd_right f g) (EuclideanDomain.gcd_dvd_left f g)
  have hd21 : EuclideanDomain.gcd g f ∣ EuclideanDomain.gcd f g :=
    EuclideanDomain.dvd_gcd (EuclideanDomain.gcd_dvd_right g f) (EuclideanDomain.gcd_dvd_left g f)
  by_cases h1 : EuclideanDomain.gcd f g = 0
  · have h2 : EuclideanDomain.gcd g f = 0 := zero_dvd_iff.mp (h1 ▸ hd12)
    rw [h1, h2]
  · have h2 : EuclideanDomain.gcd g f ≠ 0 := by
      intro h0
      rw [h0] at hd21
      exact h1 (zero_dvd_iff.mp hd21)
    exact le_antisymm (Polynomial.natDegree_le_of_dvd hd12 h2)
      (Polynomial.natDegree_le_of_dvd hd21 h1)

private theorem finrank_mul_degreeLT_sup_eq_of_ne_zero {F : Type*} [Field F] [DecidableEq F]
    {k : ℕ} {f g : F[X]} (hf : f ∈ Polynomial.degreeLT F k)
    (hf0 : f ≠ 0) (hle : g.natDegree ≤ f.natDegree) :
    Module.finrank F
      ((Polynomial.mulSubspace (Submodule.span F {f}) (Polynomial.degreeLT F k) ⊔
        Polynomial.mulSubspace (Submodule.span F {g}) (Polynomial.degreeLT F k) :
          Submodule F F[X])) =
      k + f.natDegree - (EuclideanDomain.gcd f g).natDegree := by
  let h := EuclideanDomain.gcd f g
  have hh0 : h ≠ 0 := fun h0 ↦
    hf0 (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left f g))
  let f₁ := f / h
  let g₁ := g / h
  have hf_eq : h * f₁ = f := EuclideanDomain.mul_div_cancel' hh0 (EuclideanDomain.gcd_dvd_left f g)
  have hg_eq : h * g₁ = g := EuclideanDomain.mul_div_cancel' hh0 (EuclideanDomain.gcd_dvd_right f g)
  have hf₁0 : f₁ ≠ 0 := fun h0 ↦ hf0 (by rw [← hf_eq, h0, mul_zero])
  have hcop : IsCoprime f₁ g₁ := by
    refine ⟨EuclideanDomain.gcdA f g, EuclideanDomain.gcdB f g, ?_⟩
    apply mul_left_cancel₀ hh0
    have hab : h = f * EuclideanDomain.gcdA f g + g * EuclideanDomain.gcdB f g :=
      EuclideanDomain.gcd_eq_gcd_ab f g
    calc
      h * (EuclideanDomain.gcdA f g * f₁ + EuclideanDomain.gcdB f g * g₁) =
          (h * f₁) * EuclideanDomain.gcdA f g + (h * g₁) * EuclideanDomain.gcdB f g := by ring
      _ = f * EuclideanDomain.gcdA f g + g * EuclideanDomain.gcdB f g := by rw [hf_eq, hg_eq]
      _ = h := hab.symm
      _ = h * 1 := (mul_one h).symm
  have hf_deg : f.natDegree = h.natDegree + f₁.natDegree := by
    rw [← hf_eq, Polynomial.natDegree_mul hh0 hf₁0]
  have hd_le_s : h.natDegree ≤ f.natDegree := by omega
  have hf₁_deg : f₁.natDegree = f.natDegree - h.natDegree := by omega
  have hg₁_deg : g₁ = 0 ∨ g₁.natDegree ≤ f₁.natDegree := by
    by_cases hg0 : g = 0
    · left; simp [g₁, hg0]
    · right
      have hg₁0 : g₁ ≠ 0 := fun h0 ↦ hg0 (by rw [← hg_eq, h0, mul_zero])
      have hg_deg : g.natDegree = h.natDegree + g₁.natDegree := by
        rw [← hg_eq, Polynomial.natDegree_mul hh0 hg₁0]
      omega
  have hsk : f.natDegree < k := natDegree_lt_of_mem_degreeLT hf hf0
  let m : ℕ := k - (f.natDegree - h.natDegree)
  let φ : (Polynomial.degreeLT F k × Polynomial.degreeLT F k) →ₗ[F] F[X] :=
    { toFun := fun p ↦ p.1.1 * f + p.2.1 * g
      map_add' := fun p q ↦ by simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]; ring
      map_smul' := fun r p ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, RingHom.id_apply]
        simp only [Algebra.smul_def, Polynomial.algebraMap_eq]; ring }
  have hrange : LinearMap.range φ =
      Polynomial.mulSubspace (Submodule.span F {f}) (Polynomial.degreeLT F k) ⊔
        Polynomial.mulSubspace (Submodule.span F {g}) (Polynomial.degreeLT F k) := by
    rw [mulSubspace_span_singleton_left, mulSubspace_span_singleton_left]
    refine le_antisymm ?_ ?_
    · rintro _ ⟨⟨a, b⟩, rfl⟩
      have ha : f * a.1 ∈ (Polynomial.degreeLT F k).map (LinearMap.mulLeft F f) :=
        ⟨a.1, a.2, rfl⟩
      have hb : g * b.1 ∈ (Polynomial.degreeLT F k).map (LinearMap.mulLeft F g) :=
        ⟨b.1, b.2, rfl⟩
      have heq : φ (a, b) = f * a.1 + g * b.1 := by
        change a.1 * f + b.1 * g = f * a.1 + g * b.1
        ring
      rw [heq]
      exact Submodule.add_mem _ (Submodule.mem_sup_left ha) (Submodule.mem_sup_right hb)
    · refine sup_le ?_ ?_
      · rintro _ ⟨a, ha, rfl⟩
        exact ⟨(⟨a, ha⟩, 0), by simp [φ, mul_comm]⟩
      · rintro _ ⟨b, hb, rfl⟩
        exact ⟨(0, ⟨b, hb⟩), by simp [φ, mul_comm]⟩
  have hg₁_mul_mem :
      ∀ {p : F[X]}, p ∈ Polynomial.degreeLT F m → g₁ * p ∈ Polynomial.degreeLT F k := by
    intro p hp
    by_cases hp0 : p = 0
    · simp [hp0]
    · by_cases hg₁0 : g₁ = 0
      · simp [hg₁0]
      · have hpdeg : p.natDegree < m := natDegree_lt_of_mem_degreeLT hp hp0
        have hg₁le : g₁.natDegree ≤ f₁.natDegree := hg₁_deg.resolve_left hg₁0
        refine mem_degreeLT_of_natDegree_lt ?_
        rw [Polynomial.natDegree_mul hg₁0 hp0]
        omega
  have hf₁_mul_mem :
      ∀ {p : F[X]}, p ∈ Polynomial.degreeLT F m → -f₁ * p ∈ Polynomial.degreeLT F k := by
    intro p hp
    by_cases hp0 : p = 0
    · simp [hp0]
    · have hpdeg : p.natDegree < m := natDegree_lt_of_mem_degreeLT hp hp0
      have hneg0 : -f₁ ≠ 0 := neg_ne_zero.mpr hf₁0
      refine mem_degreeLT_of_natDegree_lt ?_
      rw [Polynomial.natDegree_mul hneg0 hp0, Polynomial.natDegree_neg]
      omega
  let ψ : Polynomial.degreeLT F m →ₗ[F] LinearMap.ker φ :=
    { toFun := fun p ↦ ⟨(⟨g₁ * p.1, hg₁_mul_mem p.2⟩, ⟨-f₁ * p.1, hf₁_mul_mem p.2⟩), by
        rw [LinearMap.mem_ker]
        dsimp only [φ]
        change (g₁ * p.1) * f + (-f₁ * p.1) * g = 0
        rw [← hf_eq, ← hg_eq]
        ring⟩
      map_add' := fun p q ↦ by
        apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext <;>
          simp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add, mul_add]
      map_smul' := fun r p ↦ by
        apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext <;>
          simp only [SetLike.val_smul, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply,
            Algebra.smul_def, Polynomial.algebraMap_eq] <;> ring }
  have hψ_bij : Function.Bijective ψ := by
    constructor
    · intro p q hpq
      have h2 := congrArg (fun x : LinearMap.ker φ ↦ x.1.2.1) hpq
      dsimp only [ψ] at h2
      have hmul := mul_left_cancel₀ (neg_ne_zero.mpr hf₁0) h2
      exact Subtype.ext hmul
    · rintro ⟨⟨a, b⟩, hab⟩
      rw [LinearMap.mem_ker] at hab
      dsimp only [φ] at hab
      have hzero : h * (a.1 * f₁ + b.1 * g₁) = 0 := by
        calc
          h * (a.1 * f₁ + b.1 * g₁) = a.1 * (h * f₁) + b.1 * (h * g₁) := by ring
          _ = a.1 * f + b.1 * g := by rw [hf_eq, hg_eq]
          _ = 0 := hab
      have hrel : a.1 * f₁ + b.1 * g₁ = 0 := (mul_eq_zero.mp hzero).resolve_left hh0
      have hdvd : f₁ ∣ (-b.1) * g₁ := ⟨a.1, by
        calc
          -b.1 * g₁ = -(b.1 * g₁) := by ring
          _ = a.1 * f₁ := (eq_neg_of_add_eq_zero_left hrel).symm
          _ = f₁ * a.1 := by ring⟩
      obtain ⟨p, hp⟩ := hcop.dvd_of_dvd_mul_right hdvd
      have hbp : b.1 = -f₁ * p := by
        calc
          b.1 = -(-b.1) := (neg_neg _).symm
          _ = -(f₁ * p) := congrArg Neg.neg hp
          _ = -f₁ * p := by ring
      have hap : a.1 = g₁ * p := by
        apply mul_right_cancel₀ hf₁0
        calc
          a.1 * f₁ = -(b.1 * g₁) := eq_neg_of_add_eq_zero_left hrel
          _ = -((-f₁ * p) * g₁) := by rw [hbp]
          _ = (g₁ * p) * f₁ := by ring
      have hpm : p ∈ Polynomial.degreeLT F m := by
        by_cases hp0 : p = 0
        · rw [hp0]; exact Submodule.zero_mem _
        · have hb0 : b.1 ≠ 0 := by rw [hbp]; exact mul_ne_zero (neg_ne_zero.mpr hf₁0) hp0
          have hbdeg : b.1.natDegree < k := natDegree_lt_of_mem_degreeLT b.2 hb0
          rw [hbp, Polynomial.natDegree_mul (neg_ne_zero.mpr hf₁0) hp0,
            Polynomial.natDegree_neg] at hbdeg
          exact mem_degreeLT_of_natDegree_lt (by omega)
      refine ⟨⟨p, hpm⟩, ?_⟩
      apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext
      · exact hap.symm
      · exact hbp.symm
  have hker_dim : Module.finrank F (LinearMap.ker φ) = m := by
    rw [← (LinearEquiv.ofBijective ψ hψ_bij).finrank_eq, Polynomial.finrank_degreeLT]
  have hrank := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange, hker_dim, Module.finrank_prod, Polynomial.finrank_degreeLT] at hrank
  have hrank' : Module.finrank F
      ((Polynomial.mulSubspace (Submodule.span F {f}) (Polynomial.degreeLT F k) ⊔
        Polynomial.mulSubspace (Submodule.span F {g}) (Polynomial.degreeLT F k) :
          Submodule F F[X])) + (k - (f.natDegree - h.natDegree)) = k + k := hrank
  have heq_rhs : k + f.natDegree - h.natDegree = k + (f.natDegree - h.natDegree) := by omega
  have hle_k : f.natDegree - h.natDegree ≤ k := by omega
  change _ = k + f.natDegree - h.natDegree
  omega

/-- **Lemma `sum` (`One_file.tex:L1536-1561`)**: for `f, g ∈ Polynomial.degreeLT F k` not both
zero, `finrank F (mulSubspace (span {f}) (degreeLT F k) ⊔ mulSubspace (span {g}) (degreeLT F k))`
`= k + max f.natDegree g.natDegree - (EuclideanDomain.gcd f g).natDegree`. -/
theorem finrank_mul_degreeLT_sup_eq {F : Type*} [Field F] [DecidableEq F] {k : ℕ}
    {f g : F[X]} (hf : f ∈ Polynomial.degreeLT F k) (hg : g ∈ Polynomial.degreeLT F k)
    (hfg : f ≠ 0 ∨ g ≠ 0) :
    Module.finrank F
      ((Polynomial.mulSubspace (Submodule.span F {f}) (Polynomial.degreeLT F k) ⊔
        Polynomial.mulSubspace (Submodule.span F {g}) (Polynomial.degreeLT F k) :
          Submodule F F[X])) =
      k + max f.natDegree g.natDegree - (EuclideanDomain.gcd f g).natDegree := by
  rcases hfg with hf0 | hg0
  · rcases le_or_gt g.natDegree f.natDegree with hle | hlt
    · rw [max_eq_left hle]
      exact finrank_mul_degreeLT_sup_eq_of_ne_zero hf hf0 hle
    · have hg0 : g ≠ 0 := by
        intro h0; rw [h0, Polynomial.natDegree_zero] at hlt; omega
      rw [sup_comm, max_comm, max_eq_left hlt.le, natDegree_gcd_comm]
      exact finrank_mul_degreeLT_sup_eq_of_ne_zero hg hg0 hlt.le
  · rcases le_or_gt f.natDegree g.natDegree with hle | hlt
    · rw [sup_comm, max_comm, max_eq_left hle, natDegree_gcd_comm]
      exact finrank_mul_degreeLT_sup_eq_of_ne_zero hg hg0 hle
    · have hf0 : f ≠ 0 := by
        intro h0; rw [h0, Polynomial.natDegree_zero] at hlt; omega
      rw [max_eq_left hlt.le]
      exact finrank_mul_degreeLT_sup_eq_of_ne_zero hf hf0 hlt.le

/-- Variant of `finrank_mul_degreeLT_sup_eq` written with `Submodule.span F {f, g}`. -/
theorem finrank_mul_span_pair_degreeLT_eq {F : Type*} [Field F] [DecidableEq F] {k : ℕ}
    {f g : F[X]} (hf : f ∈ Polynomial.degreeLT F k) (hg : g ∈ Polynomial.degreeLT F k)
    (hfg : f ≠ 0 ∨ g ≠ 0) :
    Module.finrank F
      (Polynomial.mulSubspace (Submodule.span F {f, g}) (Polynomial.degreeLT F k)) =
      k + max f.natDegree g.natDegree - (EuclideanDomain.gcd f g).natDegree := by
  have hsp : Submodule.span F ({f, g} : Set F[X]) =
      Submodule.span F {f} ⊔ Submodule.span F {g} := by
    rw [show ({f, g} : Set F[X]) = {f} ∪ {g} by ext; simp [or_comm], Submodule.span_union]
  rw [hsp, Polynomial.mulSubspace_sup_left]
  exact finrank_mul_degreeLT_sup_eq hf hg hfg

/-- **Codimension-one transfer (`One_file.tex:L1596`)**: if `E ≤ Polynomial.degreeLT F k` has
dimension `k - 1`, then for any `f₂, f₃ : F[X]`,
`finrank (mulSubspace {f₂, f₃} (degreeLT F k)) ≤ finrank (mulSubspace {f₂, f₃} E) + 2`. -/
theorem finrank_mul_subspace_sup_ge {F : Type*} [Field F] {k : ℕ}
    {E : Submodule F F[X]} (hE : E ≤ Polynomial.degreeLT F k)
    (hEdim : Module.finrank F E = k - 1) (f₂ f₃ : F[X]) :
    Module.finrank F
        (Polynomial.mulSubspace (Submodule.span F {f₂, f₃}) (Polynomial.degreeLT F k)) ≤
      Module.finrank F (Polynomial.mulSubspace (Submodule.span F {f₂, f₃}) E) + 2 := by
  have : FiniteDimensional F E := finite_of_le_degreeLT hE
  have : FiniteDimensional F (Submodule.span F ({f₂, f₃} : Set F[X])) :=
    FiniteDimensional.span_of_finite F ((Set.finite_singleton f₃).insert f₂)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [degreeLT_zero_eq_bot, Polynomial.mulSubspace_bot_right, finrank_bot]
    omega
  · obtain ⟨c₀, hc₀⟩ : ∃ c₀ ∈ Polynomial.degreeLT F k,
        E ⊔ Submodule.span F {c₀} = Polynomial.degreeLT F k := by
      have hlt : E < Polynomial.degreeLT F k := by
        refine lt_of_le_of_ne hE ?_
        intro heq
        have hdim := congrArg (fun M : Submodule F F[X] ↦ Module.finrank F M) heq
        rw [hEdim, Polynomial.finrank_degreeLT] at hdim
        omega
      obtain ⟨c₀, hc₀deg, hc₀E⟩ := IsConcreteLE.not_le_iff_exists.mp (not_le_of_gt hlt)
      refine ⟨c₀, hc₀deg, ?_⟩
      have hle : E ⊔ Submodule.span F {c₀} ≤ Polynomial.degreeLT F k :=
        sup_le hE (Submodule.span_le.mpr (by simpa))
      have hlt_sup : E < E ⊔ Submodule.span F {c₀} := lt_of_le_of_ne le_sup_left
        fun heq ↦ hc₀E ((heq.symm ▸ Submodule.mem_sup_right (Submodule.subset_span rfl)))
      have : FiniteDimensional F ((E ⊔ Submodule.span F {c₀} : Submodule F F[X])) :=
        finite_of_le_degreeLT hle
      have h1 : k - 1 < Module.finrank F ((E ⊔ Submodule.span F {c₀} : Submodule F F[X])) := by
        simpa [hEdim] using Submodule.finrank_lt_finrank_of_lt hlt_sup
      have h2 : Module.finrank F ((E ⊔ Submodule.span F {c₀} : Submodule F F[X])) ≤ k := by
        simpa [Polynomial.finrank_degreeLT] using Submodule.finrank_mono hle
      have heq_dim :
          Module.finrank F ((E ⊔ Submodule.span F {c₀} : Submodule F F[X])) =
            Module.finrank F (Polynomial.degreeLT F k) := by
        rw [Polynomial.finrank_degreeLT]; omega
      have htop : (E ⊔ Submodule.span F {c₀}).comap (Polynomial.degreeLT F k).subtype = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by
          let eIso : ((E ⊔ Submodule.span F {c₀}).comap
              (Polynomial.degreeLT F k).subtype :
                Submodule F (Polynomial.degreeLT F k)) ≃ₗ[F]
              (E ⊔ Submodule.span F {c₀} : Submodule F F[X]) :=
            { toFun := fun x ↦ ⟨x.1.1, x.2⟩
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl
              invFun := fun y ↦ ⟨⟨y.1, hle y.2⟩, y.2⟩
              left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
              right_inv := fun ⟨_, _⟩ ↦ rfl }
          rw [eIso.finrank_eq]; exact heq_dim)
      refine le_antisymm hle fun x hx ↦ ?_
      have hx' : (⟨x, hx⟩ : Polynomial.degreeLT F k) ∈
          (E ⊔ Submodule.span F {c₀}).comap (Polynomial.degreeLT F k).subtype :=
        htop ▸ Submodule.mem_top
      exact hx'
    rw [← hc₀.2, Polynomial.mulSubspace_sup_right]
    have hpair_le :
        Polynomial.mulSubspace (Submodule.span F {f₂, f₃}) (Submodule.span F {c₀}) ≤
          Submodule.span F {f₂ * c₀, f₃ * c₀} := by
      rw [Polynomial.mulSubspace_def, Submodule.span_le]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hb
      have hsp : Submodule.span F ({f₂, f₃} : Set F[X]) =
          Submodule.span F {f₂} ⊔ Submodule.span F {f₃} := by
        rw [show ({f₂, f₃} : Set F[X]) = {f₂} ∪ {f₃} by ext; simp [or_comm],
          Submodule.span_union]
      rw [hsp] at ha
      obtain ⟨a₂, ha₂, a₃, ha₃, rfl⟩ := Submodule.mem_sup.mp ha
      obtain ⟨r₂, rfl⟩ := Submodule.mem_span_singleton.mp ha₂
      obtain ⟨r₃, rfl⟩ := Submodule.mem_span_singleton.mp ha₃
      have hlin : (r₂ • f₂ + r₃ • f₃) * (r • c₀) =
          (r₂ * r) • (f₂ * c₀) + (r₃ * r) • (f₃ * c₀) := by
        simp only [add_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, mul_comm r]
      rw [hlin]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    have : FiniteDimensional F (Submodule.span F ({f₂ * c₀, f₃ * c₀} : Set F[X])) :=
      FiniteDimensional.span_of_finite F ((Set.finite_singleton _).insert _)
    have : FiniteDimensional F
        (Polynomial.mulSubspace (Submodule.span F {f₂, f₃}) (Submodule.span F {c₀})) :=
      Submodule.finiteDimensional_of_le hpair_le
    have h1 := finrank_sup_le_add
      (Polynomial.mulSubspace (Submodule.span F {f₂, f₃}) E)
      (Polynomial.mulSubspace (Submodule.span F {f₂, f₃}) (Submodule.span F {c₀}))
    have h2 : Module.finrank F
        (Polynomial.mulSubspace (Submodule.span F {f₂, f₃}) (Submodule.span F {c₀})) ≤ 2 := by
      classical
      refine (Submodule.finrank_mono hpair_le).trans ?_
      have hs : Module.finrank F (Submodule.span F ({f₂ * c₀, f₃ * c₀} : Set F[X])) ≤
          ({f₂ * c₀, f₃ * c₀} : Set F[X]).toFinset.card :=
        finrank_span_le_card ({f₂ * c₀, f₃ * c₀} : Set F[X])
      have hc : ({f₂ * c₀, f₃ * c₀} : Set F[X]).toFinset.card ≤ 2 := by
        simpa [Set.toFinset_insert, Set.toFinset_singleton] using
          Finset.card_insert_le (f₂ * c₀) {f₃ * c₀}
      exact hs.trans hc
    omega

end SumLemma

end Papers.arxiv_2412_15160

end


