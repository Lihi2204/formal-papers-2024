module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dali Zangurashvili, "The criteria for the
   uniqueness of a weight homomorphism of a baric algebra", arXiv:2412.04612,
   https://arxiv.org/abs/2412.04612v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssociative.BaricAlgebra
import Mathlib.Tactic.Ring

/-!
# Weight Homomorphisms and Etherington's System of Equations

This module formalizes the general results of Section 2 of Dali Zangurashvili, *"The criteria
for the uniqueness of a weight homomorphism of a baric algebra"* (`arXiv:2412.04612`),
establishing the bijection between weight homomorphisms and nontrivial solutions of Etherington's
system, Schafer's semi-natural basis criterion, and uniqueness criteria via Etherington's system.

## Main declarations

* `Papers.arxiv_2412_04612.proposition_2_1`: bijection
  `weightHomSet K A ≃ b.etheringtonSolutions`.
* `Papers.arxiv_2412_04612.proposition_2_2`: Etherington's criterion for baric algebras.
* `Papers.arxiv_2412_04612.corollary_2_3`: basis-invariance of `b.etheringtonSolutions` up to
  bijection.
* `Papers.arxiv_2412_04612.theorem_2_4`: Schafer's characterization via semi-natural bases.
* `Papers.arxiv_2412_04612.lemma_2_5`: semi-naturality of `b` iff
  `(1, ..., 1) ∈ b.etheringtonSolutions`.
* `Papers.arxiv_2412_04612.theorem_2_6`: uniqueness of weight homomorphism iff Etherington's
  system has a unique nontrivial solution.
* `Papers.arxiv_2412_04612.lemma_2_8`, `Papers.arxiv_2412_04612.lemma_2_9`,
  `Papers.arxiv_2412_04612.corollary_2_10`, `Papers.arxiv_2412_04612.remark_2_11_ker_sq_zero`:
  constant-solution and column-independent structure-constant uniqueness criteria.

## Source correspondence

* `main.tex` (`arXiv:2412.04612`), Section 2:
  - Proposition 2.1 (lines 102–107) -> `proposition_2_1`
  - Proposition 2.2 (lines 111–113) -> `proposition_2_2`
  - Corollary 2.3 (lines 117–119) -> `corollary_2_3`
  - Theorem 2.4 (lines 124–130) -> `theorem_2_4`
  - Lemma 2.5 (lines 134–136) -> `lemma_2_5`
  - Theorem 2.6 (lines 141–143) -> `theorem_2_6`
  - Lemma 2.8 (lines 171–179) -> `lemma_2_8`
  - Lemma 2.9 (lines 183–187) -> `lemma_2_9`
  - Corollary 2.10 (lines 189–196) -> `corollary_2_10`
  - Remark 2.11 (lines 199–204) -> `remark_2_11_ker_sq_zero`

## Formalization Notes

None in Section 2.
-/

public section

namespace Papers.arxiv_2412_04612

section GeneralCriteria

variable {ι K A : Type*} [Fintype ι] [Field K]
  [NonUnitalNonAssocRing A] [Module K A] [SMulCommClass K A A] [IsScalarTower K A A]

/-- **Proposition 2.1**: For any finite basis `b` of `A`, the set `NonAssocRing.weightHomSet K A`
of weight homomorphisms of `A` is in bijection with `b.etheringtonSolutions`. -/
noncomputable def proposition_2_1 (b : Module.Basis ι K A) :
    NonAssocRing.weightHomSet K A ≃ b.etheringtonSolutions :=
  b.weightHomEquivEtherington

@[simp]
lemma proposition_2_1_apply (b : Module.Basis ι K A) (w : NonAssocRing.weightHomSet K A) (i : ι) :
    (proposition_2_1 b w).1 i = w.1 (b i) := by
  simp [proposition_2_1]

/-- **Proposition 2.2 (Etherington)**: An algebra `A` admitting a finite basis `b` is baric if
and only if Etherington's system with respect to `b` has a nontrivial solution. -/
theorem proposition_2_2 (b : Module.Basis ι K A) :
    NonAssocRing.IsBaric K A ↔ b.etheringtonSolutions.Nonempty := by
  rw [NonAssocRing.isBaric_iff_nonempty_weightHomSet]
  exact ⟨fun ⟨ω, hω⟩ => ⟨(proposition_2_1 b ⟨ω, hω⟩).1, (proposition_2_1 b ⟨ω, hω⟩).2⟩,
    fun ⟨x, hx⟩ => ⟨((proposition_2_1 b).symm ⟨x, hx⟩).1, ((proposition_2_1 b).symm ⟨x, hx⟩).2⟩⟩

/-- **Corollary 2.3**: For any two finite bases `b` and `b'` of `A`, the sets of nontrivial
solutions of Etherington's system with respect to `b` and `b'` are in bijection. -/
noncomputable def corollary_2_3 (b b' : Module.Basis ι K A) :
    b.etheringtonSolutions ≃ b'.etheringtonSolutions :=
  (proposition_2_1 b).symm.trans (proposition_2_1 b')

/-- **Theorem 2.4 (Schafer)**: An algebra `A` of positive finite dimension (`[Nonempty ι]`) over
a field `K` is baric if and only if it admits a semi-natural basis. -/
theorem theorem_2_4 [Nonempty ι] (b₀ : Module.Basis ι K A) :
    NonAssocRing.IsBaric K A ↔ ∃ b : Module.Basis ι K A, b.IsSemiNatural :=
  NonAssocRing.isBaric_iff_exists_isSemiNatural b₀

omit [SMulCommClass K A A] [IsScalarTower K A A] in
/-- **Lemma 2.5**: A nonempty finite basis `b` of `A` is semi-natural if and only if the
all-ones tuple `(1, ..., 1)` is a nontrivial solution of Etherington's system. -/
lemma lemma_2_5 [Nonempty ι] (b : Module.Basis ι K A) :
    b.IsSemiNatural ↔ (fun _ : ι => (1 : K)) ∈ b.etheringtonSolutions := by
  rw [Module.Basis.mem_etheringtonSolutions, Module.Basis.isSemiNatural_iff]
  constructor
  · intro hb
    refine ⟨?_, ?_⟩
    · intro hzero
      obtain ⟨i₀⟩ := ‹Nonempty ι›
      exact one_ne_zero (congrFun hzero i₀)
    · intro i j
      simp only [mul_one]
      exact (hb i j).symm
  · rintro ⟨_, hsol⟩ i j
    simpa only [mul_one] using (hsol i j).symm

/-- **Theorem 2.6**: A finite-dimensional algebra `A` has a unique weight homomorphism if and
only if Etherington's system with respect to a basis `b` has a unique nontrivial solution. -/
theorem theorem_2_6 (b : Module.Basis ι K A) :
    (∃! ω : A →ₙₐ[K] K, ω ≠ 0) ↔ ∃! x : ι → K, x ∈ b.etheringtonSolutions := by
  constructor
  · rintro ⟨ω, hω, huniq⟩
    let x := proposition_2_1 b ⟨ω, (NonAssocRing.mem_weightHomSet K A).mpr hω⟩
    refine ⟨x.1, x.2, fun x' hx' => ?_⟩
    let ω' := (proposition_2_1 b).symm ⟨x', hx'⟩
    have hω'_eq : ω'.1 = ω := huniq ω'.1 ((NonAssocRing.mem_weightHomSet K A).mp ω'.2)
    have hsub : ω' = ⟨ω, (NonAssocRing.mem_weightHomSet K A).mpr hω⟩ := Subtype.ext hω'_eq
    have hx_eq := congrArg (fun w => (proposition_2_1 b w).1) hsub
    simpa [ω', x] using hx_eq
  · rintro ⟨x, hx, huniq⟩
    let ω := (proposition_2_1 b).symm ⟨x, hx⟩
    refine ⟨ω.1, (NonAssocRing.mem_weightHomSet K A).mp ω.2, fun ω' hω' => ?_⟩
    let x' := proposition_2_1 b ⟨ω', (NonAssocRing.mem_weightHomSet K A).mpr hω'⟩
    have hx'_eq : x'.1 = x := huniq x'.1 x'.2
    have hsub : x' = ⟨x, hx⟩ := Subtype.ext hx'_eq
    have hω_eq := congrArg (fun z => ((proposition_2_1 b).symm z).1) hsub
    simpa [x', ω] using hω_eq

omit [SMulCommClass K A A] [IsScalarTower K A A] in
/-- **Lemma 2.8**: For a nonempty finite basis `b` of `A` and any nonzero scalar `α : K`, the
constant tuple `(α, ..., α)` belongs to `b.etheringtonSolutions` if and only if
`∑ k, b.structureConstants i j k = α` for all `i, j`. -/
lemma lemma_2_8 [Nonempty ι] (b : Module.Basis ι K A) {α : K} (hα : α ≠ 0) :
    (fun _ : ι => α) ∈ b.etheringtonSolutions ↔
      ∀ i j : ι, ∑ k : ι, b.structureConstants i j k = α := by
  rw [Module.Basis.mem_etheringtonSolutions]
  constructor
  · rintro ⟨_, hsol⟩ i j
    have hij := hsol i j
    rw [← Finset.sum_mul] at hij
    exact mul_right_cancel₀ hα hij.symm
  · intro hsum
    refine ⟨?_, ?_⟩
    · intro hzero
      obtain ⟨i₀⟩ := ‹Nonempty ι›
      exact hα (congrFun hzero i₀)
    · intro i j
      rw [← Finset.sum_mul, hsum i j]

/-- **Lemma 2.9**: If every solution `x` of Etherington's system with respect to `b` satisfies
`x i = x j` for all `i, j`, then `A` has at most one weight homomorphism. -/
lemma lemma_2_9 (b : Module.Basis ι K A)
    (hconst : ∀ x : ι → K, (∀ i j : ι, x i * x j = ∑ k : ι, b.structureConstants i j k * x k) →
      ∀ i j : ι, x i = x j) :
    Set.Subsingleton (NonAssocRing.weightHomSet K A) := by
  intro ω₁ hω₁ ω₂ hω₂
  by_cases hne : Nonempty ι
  · obtain ⟨i₀⟩ := hne
    let x₁ := proposition_2_1 b ⟨ω₁, hω₁⟩
    let x₂ := proposition_2_1 b ⟨ω₂, hω₂⟩
    have hx₁_sol := Module.Basis.mem_etheringtonSolutions.mp x₁.2
    have hx₂_sol := Module.Basis.mem_etheringtonSolutions.mp x₂.2
    have hx₁_eq : ∀ i : ι, x₁.1 i = x₁.1 i₀ := fun i => hconst x₁.1 hx₁_sol.2 i i₀
    have hx₂_eq : ∀ i : ι, x₂.1 i = x₂.1 i₀ := fun i => hconst x₂.1 hx₂_sol.2 i i₀
    have hx₁_ne : x₁.1 i₀ ≠ 0 := by
      intro h0
      apply hx₁_sol.1
      ext i
      rw [hx₁_eq i, h0, Pi.zero_apply]
    have hx₂_ne : x₂.1 i₀ ≠ 0 := by
      intro h0
      apply hx₂_sol.1
      ext i
      rw [hx₂_eq i, h0, Pi.zero_apply]
    have hfun₁ : x₁.1 = fun _ : ι => x₁.1 i₀ := funext hx₁_eq
    have hfun₂ : x₂.1 = fun _ : ι => x₂.1 i₀ := funext hx₂_eq
    have hmem₁ : (fun _ : ι => x₁.1 i₀) ∈ b.etheringtonSolutions := by
      rw [← hfun₁]
      exact x₁.2
    have hmem₂ : (fun _ : ι => x₂.1 i₀) ∈ b.etheringtonSolutions := by
      rw [← hfun₂]
      exact x₂.2
    have hα : x₁.1 i₀ = x₂.1 i₀ := by
      have hne_i : Nonempty ι := ⟨i₀⟩
      rw [← (@lemma_2_8 _ _ _ _ _ _ _ hne_i b _ hx₁_ne).mp hmem₁ i₀ i₀,
        ← (@lemma_2_8 _ _ _ _ _ _ _ hne_i b _ hx₂_ne).mp hmem₂ i₀ i₀]
    have hsub : x₁ = x₂ := Subtype.ext (by rw [hfun₁, hfun₂, hα])
    have hinj := (proposition_2_1 b).injective hsub
    exact congrArg Subtype.val hinj
  · have hemp : IsEmpty ι := not_nonempty_iff.mp hne
    exfalso
    apply (NonAssocRing.mem_weightHomSet K A).mp hω₁
    ext a
    rw [← b.sum_repr a, map_sum, NonUnitalAlgHom.zero_apply]
    simp

end GeneralCriteria

section FiniteCriteria

variable {ι K A : Type*} [Finite ι] [Field K]
  [NonUnitalNonAssocRing A] [Module K A] [SMulCommClass K A A] [IsScalarTower K A A]

/-- **Corollary 2.10**: Let `A` be a baric algebra with a finite basis `b` whose structure
constants satisfy `γ i j k = γ i j' k` for all `i, j, j', k`. Then `A` has a unique weight
homomorphism. -/
theorem corollary_2_10 (b : Module.Basis ι K A) (hbaric : NonAssocRing.IsBaric K A)
    (hindep : ∀ i j j' k : ι, b.structureConstants i j k = b.structureConstants i j' k) :
    ∃! ω : A →ₙₐ[K] K, ω ≠ 0 := by
  cases nonempty_fintype ι
  obtain ⟨ω₀, hω₀⟩ := (NonAssocRing.isBaric_iff K A).mp hbaric
  refine ⟨ω₀, hω₀, fun ω hω => ?_⟩
  refine lemma_2_9 b ?_ ((NonAssocRing.mem_weightHomSet K A).mpr hω)
    ((NonAssocRing.mem_weightHomSet K A).mpr hω₀)
  intro x hx i j
  by_cases hxi : x i = 0
  · by_cases hxj : x j = 0
    · rw [hxi, hxj]
    · exfalso
      have hjj := hx j j
      have hji := hx j i
      rw [hxi, mul_zero] at hji
      have hsum : ∑ k : ι, b.structureConstants j j k * x k =
          ∑ k : ι, b.structureConstants j i k * x k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hindep j j i k]
      rw [hsum, ← hji] at hjj
      exact hxj (mul_self_eq_zero.mp hjj)
  · have hii := hx i i
    have hij := hx i j
    have hsum : ∑ k : ι, b.structureConstants i i k * x k =
        ∑ k : ι, b.structureConstants i j k * x k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hindep i i j k]
    rw [hsum, ← hij] at hii
    exact mul_left_cancel₀ hxi hii

/-- **Remark 2.11**: If `b` is a semi-natural basis whose structure constants all equal a single
scalar `γ : K`, and `ω : A →ₙₐ[K] K` sends every `b i` to `1`, then every element `a` in the
kernel of `ω` satisfies `a * a = 0` (so the kernel is nil). -/
lemma remark_2_11_ker_sq_zero (b : Module.Basis ι K A) (γ : K)
    (hconst : ∀ i j k : ι, b.structureConstants i j k = γ)
    (ω : A →ₙₐ[K] K) (hωb : ∀ i : ι, ω (b i) = 1)
    {a : A} (hker : ω a = 0) : a * a = 0 := by
  classical
  cases nonempty_fintype ι
  have hsum_α : ∑ i : ι, b.repr a i = 0 := by
    have h1 := hker
    conv_lhs at h1 => rw [← b.sum_repr a, map_sum]
    simpa [map_smul, smul_eq_mul, hωb] using h1
  have ha : a = ∑ i : ι, b.repr a i • b i := (b.sum_repr a).symm
  have hdouble :
      (∑ i : ι, ∑ j : ι, b.repr a i * b.repr a j) =
        (∑ i : ι, b.repr a i) * (∑ j : ι, b.repr a j) := by
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Finset.mul_sum]
  have hpull : ∀ (s : Finset ι) (f : ι → K) (v : A), (∑ i ∈ s, f i • v) = (∑ i ∈ s, f i) • v := by
    intro s f v
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, add_smul, ih]
  calc
    a * a = (∑ i : ι, b.repr a i • b i) * (∑ j : ι, b.repr a j • b j) := by
          conv_lhs => rw [ha]
    _ = ∑ i : ι, ∑ j : ι, (b.repr a i * b.repr a j) • (b i * b j) := by
          simp only [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Finset.mul_sum, smul_mul_smul_comm]
    _ = ∑ i : ι, ∑ j : ι, (γ * (b.repr a i * b.repr a j)) • (∑ k : ι, b k) := by
          refine Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun j _ => ?_
          rw [b.mul_eq_sum_structureConstants i j, Finset.smul_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hconst i j k, smul_smul]
          congr 1
          ring
    _ = (γ * ((∑ i : ι, b.repr a i) * (∑ j : ι, b.repr a j))) • (∑ k : ι, b k) := by
          have h1 :
              (∑ i : ι, ∑ j : ι, (γ * (b.repr a i * b.repr a j)) • (∑ k : ι, b k)) =
                (∑ i : ι, ∑ j : ι, γ * (b.repr a i * b.repr a j)) • (∑ k : ι, b k) := by
            conv_lhs =>
              arg 2
              ext i
              rw [hpull]
            rw [hpull]
          rw [h1]
          conv_lhs =>
            arg 1
            arg 2
            ext i
            rw [← Finset.mul_sum]
          rw [← Finset.mul_sum, hdouble]
    _ = 0 := by
          rw [hsum_α, zero_mul, mul_zero, zero_smul]

end FiniteCriteria

end Papers.arxiv_2412_04612
