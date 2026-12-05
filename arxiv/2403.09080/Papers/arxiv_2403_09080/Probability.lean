module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shyam Murthy, Santosh Kumar Upadhyaya,
   Srinivas Vivek, "Ciphertext-Only Attack on a Secure $k$-NN Computation on Cloud",
   arXiv:2403.09080, https://arxiv.org/abs/2403.09080. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2403_09080/README.md.
-/

public import Papers.arxiv_2403_09080.Attack
import CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Finite-Set Uniform Probability Bounds for the COA Attack

This module formalizes the probabilistic linear-independence analysis underlying Section 3.2
(`main.tex:189-214`) and the finite-set uniform sampling model (`main.tex:83`) of
Shyam Murthy, Santosh Kumar Upadhyaya, and Srinivas Vivek, *Ciphertext-Only Attack on a Secure
$k$-NN Computation on Cloud* (`arXiv:2403.09080`).

## Main definitions

- `Papers.arxiv_2403_09080.tupleVecFinset`: finite product `(S^k)^m` of length-`m` tuples of
  vectors with entries in a finite subset `S ⊆ K`.
- `Papers.arxiv_2403_09080.distinctMsgFinset`: finite set of pairwise-distinct message tuples
  in `(S^d)^m` (`main.tex:153`).

## Main results

- `Papers.arxiv_2403_09080.card_filter_linearFunctional_add_eq_zero_le`:
  a nonzero affine functional on `K^k` vanishes on at most `|S|^{k-1}` points of `S^k`.
- `Papers.arxiv_2403_09080.card_filter_diffActive_functional_eq_zero_le`:
  via the Schwartz–Zippel lemma (`MvPolynomial.schwartz_zippel_totalDegree_fintype`), any nonzero
  linear functional on the active difference space vanishes on at most `2 |S|^{d+ε-1}` pairs
  `(m_{i+1}, z_{i+1}) ∈ S^d × S^ε`.
- `Papers.arxiv_2403_09080.card_dependent_random_firstDiffs_le`:
  when messages `b` and nonces `z` are sampled uniformly from `S`, the first `k ≤ d + 1 + ε`
  ciphertext differences fail to be linearly independent on at most a `2k / |S|` fraction.
- `Papers.arxiv_2403_09080.card_dependent_fixedMsg_firstDiffs_le`:
  for the fixed pairwise-distinct message tuple `canonicalDistinctMultiMsg` and uniform nonces on
  `S`, the first `k ≤ d + 1 + ε` differences fail to be linearly independent on at most a
  `(k - (d + 1)) / |S|` fraction (giving `(2ε - d) / |S|` for Algorithm 1 when `ε ≤ d`, and
  `(ε - d) / |S| ≤ ε / |S|` for `rankAttack` for ALL `d, ε ≥ 1`).
- `Papers.arxiv_2403_09080.card_distinctMsgFinset`:
  exact cardinality `(|S|^d).descFactorial m` of the distinct-message pool.
-/

public section

namespace Papers.arxiv_2403_09080

open Finset MvPolynomial

/-- Finite set `(S^k)^m` of `m`-tuples of `k`-dimensional vectors with entries in `S ⊆ K`. -/
def tupleVecFinset {K : Type*} (S : Finset K) (m k : ℕ) : Finset (Fin m → Fin k → K) :=
  Fintype.piFinset fun _ : Fin m ↦ vecFinset S k

/-- Membership in `tupleVecFinset S m k` holds iff each entry lies in `vecFinset S k`. -/
theorem mem_tupleVecFinset {K : Type*} {S : Finset K} {m k : ℕ}
    {f : Fin m → Fin k → K} :
    f ∈ tupleVecFinset S m k ↔ ∀ i : Fin m, f i ∈ vecFinset S k :=
  Fintype.mem_piFinset

/-- `tupleVecFinset S m k` is nonempty whenever `S` is nonempty. -/
theorem tupleVecFinset_nonempty {K : Type*} {S : Finset K} (hS : S.Nonempty) (m k : ℕ) :
    (tupleVecFinset S m k).Nonempty := by
  rcases vecFinset_nonempty hS k with ⟨v, hv⟩
  exact ⟨fun _ ↦ v, mem_tupleVecFinset.mpr fun _ ↦ hv⟩

/-- Cardinality of `tupleVecFinset S m k` is `#S ^ (m * k)`. -/
@[simp]
theorem card_tupleVecFinset {K : Type*} (S : Finset K) (m k : ℕ) :
    (tupleVecFinset S m k).card = S.card ^ (m * k) := by
  simp only [tupleVecFinset, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, card_vecFinset, ← pow_mul, mul_comm]

/-- Finite set of pairwise-distinct `m`-tuples of messages in `S^d` (`main.tex:153`). -/
noncomputable def distinctMsgFinset {K : Type*} (S : Finset K) (m d : ℕ) :
    Finset (Fin m → Fin d → K) := by
  classical
  exact (tupleVecFinset S m d).filter Function.Injective

/-- Membership in `distinctMsgFinset S m d` holds iff the tuple lies in `tupleVecFinset S m d`
and is injective. -/
theorem mem_distinctMsgFinset {K : Type*} {S : Finset K} {m d : ℕ}
    {f : Fin m → Fin d → K} :
    f ∈ distinctMsgFinset S m d ↔ f ∈ tupleVecFinset S m d ∧ Function.Injective f := by
  classical
  simp [distinctMsgFinset]

/-- Exact cardinality of `distinctMsgFinset S m d`: `(#S ^ d).descFactorial m`. -/
theorem card_distinctMsgFinset {K : Type*} (S : Finset K) (m d : ℕ) :
    (distinctMsgFinset S m d).card = (S.card ^ d).descFactorial m := by
  classical
  have hbij : (distinctMsgFinset S m d).card =
      Fintype.card (Fin m ↪ {v : Fin d → K // v ∈ vecFinset S d}) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij
      (fun f hf ↦ ⟨fun i ↦ ⟨f i, mem_tupleVecFinset.mp (mem_distinctMsgFinset.mp hf).1 i⟩,
        fun i j h ↦ (mem_distinctMsgFinset.mp hf).2 (congrArg Subtype.val h)⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      ?_ ?_
    · intro f₁ _ f₂ _ hEq
      ext i j
      have hi := congrArg (fun e : Fin m ↪ {v : Fin d → K // v ∈ vecFinset S d} ↦ (e i).val) hEq
      exact congrFun hi j
    · intro e _
      refine ⟨fun i ↦ (e i).val, ?_, ?_⟩
      · rw [mem_distinctMsgFinset]
        exact ⟨mem_tupleVecFinset.mpr fun i ↦ (e i).property,
          fun i j h ↦ e.injective (Subtype.ext h)⟩
      · ext i j
        rfl
  rw [hbij, Fintype.card_embedding_eq, Fintype.card_coe, card_vecFinset, Fintype.card_fin]

/-- `distinctMsgFinset S m d` is nonempty whenever `m ≤ #S ^ d`. -/
theorem distinctMsgFinset_nonempty {K : Type*} {S : Finset K} {m d : ℕ}
    (hm : m ≤ S.card ^ d) : (distinctMsgFinset S m d).Nonempty := by
  rw [← Finset.card_pos, card_distinctMsgFinset]
  exact Nat.descFactorial_pos.mpr hm

section LinearHyperplaneCounting

variable {K : Type*} [Field K]

/-- Every nonzero linear functional on `K^k` is nonzero on some standard basis vector. -/
private theorem exists_single_apply_ne_zero {k : ℕ} {φ : (Fin k → K) →ₗ[K] K} (hφ : φ ≠ 0) :
    ∃ t : Fin k, φ (Pi.single t 1) ≠ 0 := by
  by_contra h
  push Not at h
  apply hφ
  apply LinearMap.ext
  intro y
  have hy : y = ∑ t : Fin k, y t • Pi.single t (1 : K) := by
    ext t
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hy]
  simp [map_sum, map_smul, h]

/-- **Affine hyperplane counting over a finite grid `S^k`**:
for any nonzero linear functional `φ : (Fin k → K) →ₗ[K] K` and any constant `c : K`,
the affine hyperplane `{y ∈ S^k | φ y + c = 0}` has cardinality at most `#S^(k-1)`, stated
division-free as `#zeros * #S ≤ #S^k`. -/
theorem card_filter_linearFunctional_add_eq_zero_le {k : ℕ} (S : Finset K)
    {φ : (Fin k → K) →ₗ[K] K} (hφ : φ ≠ 0) (c : K) :
    (by classical exact ((vecFinset S k).filter fun y ↦ φ y + c = 0).card) * S.card ≤
      S.card ^ k := by
  classical
  rcases exists_single_apply_ne_zero hφ with ⟨t₀, ht₀⟩
  have hk : 1 ≤ k := Nat.succ_le_of_lt ((Nat.zero_le t₀.val).trans_lt t₀.isLt)
  let rest : Finset ({t : Fin k // t ≠ t₀} → K) := Fintype.piFinset fun _ ↦ S
  let proj : (Fin k → K) → ({t : Fin k // t ≠ t₀} → K) := fun y t ↦ y t.val
  have hinj : Set.InjOn proj (((vecFinset S k).filter fun y ↦ φ y + c = 0) : Set (Fin k → K)) := by
    intro y₁ hy₁ y₂ hy₂ hEq
    simp only [Finset.mem_coe, Finset.mem_filter] at hy₁ hy₂
    have hdiff : y₁ - y₂ = (y₁ t₀ - y₂ t₀) • Pi.single t₀ (1 : K) := by
      ext t
      by_cases ht : t = t₀
      · subst ht; simp
      · have hrest : y₁ t = y₂ t := congrFun hEq ⟨t, ht⟩
        simp [Pi.single_eq_of_ne ht, hrest]
    have h0 : φ (y₁ - y₂) = 0 := by
      rw [map_sub]
      linear_combination hy₁.2 - hy₂.2
    rw [hdiff, map_smul, smul_eq_mul, mul_eq_zero] at h0
    have ht0eq : y₁ t₀ = y₂ t₀ := sub_eq_zero.mp (h0.resolve_right ht₀)
    ext t
    by_cases ht : t = t₀
    · subst ht; exact ht0eq
    · exact congrFun hEq ⟨t, ht⟩
  have hmaps : Set.MapsTo proj
      (((vecFinset S k).filter fun y ↦ φ y + c = 0) : Set (Fin k → K)) (rest : Set _) := by
    intro y hy
    simp only [Finset.mem_coe, Finset.mem_filter, mem_vecFinset] at hy
    exact Fintype.mem_piFinset.mpr fun t ↦ hy.1 t.val
  have hle : ((vecFinset S k).filter fun y ↦ φ y + c = 0).card ≤ rest.card :=
    Finset.card_le_card_of_injOn proj hmaps hinj
  have hcard_rest : rest.card = S.card ^ (k - 1) := by
    simp only [rest, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ]
    have hsub : Fintype.card {t : Fin k // t ≠ t₀} = k - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
    rw [hsub]
  rw [hcard_rest] at hle
  calc ((vecFinset S k).filter fun y ↦ φ y + c = 0).card * S.card
      ≤ S.card ^ (k - 1) * S.card := Nat.mul_le_mul_right S.card hle
    _ = S.card ^ ((k - 1) + 1) := (pow_succ S.card (k - 1)).symm
    _ = S.card ^ k := by rw [Nat.sub_add_cancel hk]

/-- Given a vector `v₀ ∉ W` in a `K`-vector space `V`, there exists a linear functional
`φ : V →ₗ[K] K` vanishing on `W` with `φ v₀ ≠ 0`. -/
private theorem exists_linearFunctional_annihilating_of_notMem {V : Type*}
    [AddCommGroup V] [Module K V] (W : Submodule K V) {v₀ : V} (hv₀ : v₀ ∉ W) :
    ∃ φ : V →ₗ[K] K, φ v₀ ≠ 0 ∧ ∀ v ∈ W, φ v = 0 := by
  let q₀ : V ⧸ W := W.mkQ v₀
  have hq₀ : q₀ ≠ 0 := by
    intro h
    exact hv₀ ((Submodule.Quotient.mk_eq_zero W).mp h)
  rcases Submodule.exists_isCompl (Submodule.span K {q₀}) with ⟨U, hU⟩
  let proj : (V ⧸ W) →ₗ[K] Submodule.span K {q₀} := Submodule.projectionOnto _ U hU
  let coord : Submodule.span K {q₀} ≃ₗ[K] K :=
    (LinearEquiv.toSpanNonzeroSingleton K (V ⧸ W) q₀ hq₀).symm
  let φ : V →ₗ[K] K := (coord.toLinearMap.comp proj).comp W.mkQ
  refine ⟨φ, ?_, ?_⟩
  · have hproj : proj q₀ = ⟨q₀, Submodule.subset_span (Set.mem_singleton q₀)⟩ :=
      Submodule.projectionOnto_apply_left hU ⟨q₀, Submodule.subset_span (Set.mem_singleton q₀)⟩
    have hcoord : coord ⟨q₀, Submodule.subset_span (Set.mem_singleton q₀)⟩ = 1 := by
      apply (LinearEquiv.toSpanNonzeroSingleton K (V ⧸ W) q₀ hq₀).injective
      simp [coord]
    change coord (proj q₀) ≠ 0
    rw [hproj, hcoord]
    exact one_ne_zero
  · intro v hv
    simp [φ, (Submodule.Quotient.mk_eq_zero W).mpr hv]

/-- If `finrank K W < finrank K V`, there exists a nonzero linear functional vanishing on `W`. -/
private theorem exists_ne_zero_linearFunctional_of_finrank_lt {V : Type*}
    [AddCommGroup V] [Module K V]
    (W : Submodule K V) (hlt : Module.finrank K W < Module.finrank K V) :
    ∃ φ : V →ₗ[K] K, φ ≠ 0 ∧ ∀ v ∈ W, φ v = 0 := by
  have hne : W ≠ ⊤ := by
    intro htop
    rw [htop, finrank_top] at hlt
    exact lt_irrefl _ hlt
  have hex : ∃ v₀ : V, v₀ ∉ W := by
    by_contra h
    push Not at h
    exact hne (eq_top_iff.mpr fun v _ ↦ h v)
  rcases hex with ⟨v₀, hv₀⟩
  rcases exists_linearFunctional_annihilating_of_notMem W hv₀ with ⟨φ, hφ0, hφW⟩
  exact ⟨φ, fun h ↦ hφ0 (by simp [h]), hφW⟩

/-- If `W ⊓ range(activeNonceIn)` has dimension strictly less than `ε`, there exists a linear
functional `φ : ActiveVec K d ε →ₗ[K] K` vanishing on `W` whose restriction to the nonce block
`φ ∘ activeNonceIn` is nonzero. -/
private theorem exists_linearFunctional_nonzero_on_nonce {d ε : ℕ}
    (W : Submodule K (ActiveVec K d ε))
    (hlt : Module.finrank K ↥(W ⊓ LinearMap.range (activeNonceIn K d ε)) < ε) :
    ∃ φ : ActiveVec K d ε →ₗ[K] K,
      φ.comp (activeNonceIn K d ε) ≠ 0 ∧ ∀ v ∈ W, φ v = 0 := by
  let N := LinearMap.range (activeNonceIn K d ε)
  have hfinN : Module.finrank K N = ε := by
    rw [LinearMap.finrank_range_of_inj (activeNonceIn_injective K d ε)]
    simp
  have hnotle : ¬ N ≤ W := by
    intro hle
    have hinf : W ⊓ N = N := inf_eq_right.mpr hle
    rw [hinf, hfinN] at hlt
    exact lt_irrefl _ hlt
  have hex : ∃ z : Fin ε → K, activeNonceIn K d ε z ∉ W := by
    by_contra h
    push Not at h
    apply hnotle
    rintro _ ⟨z, rfl⟩
    exact h z
  rcases hex with ⟨z, hz⟩
  rcases exists_linearFunctional_annihilating_of_notMem W hz with ⟨φ, hφz, hφW⟩
  refine ⟨φ, ?_, hφW⟩
  intro hcomp
  have : φ (activeNonceIn K d ε z) = 0 := by
    simpa [LinearMap.comp_apply] using congrArg (fun f : (Fin ε → K) →ₗ[K] K ↦ f z) hcomp
  exact hφz this

end LinearHyperplaneCounting

section QuadraticSchwartzZippel

variable {K : Type*} [Field K]

/-- Decomposition of any linear functional `φ : ActiveVec K d ε →ₗ[K] K` on a general vector
`(u, r, z)`. -/
private theorem linearFunctional_activeVec_expand {d ε : ℕ}
    (φ : ActiveVec K d ε →ₗ[K] K) (u : Fin d → K) (r : K) (z : Fin ε → K) :
    φ (u, r, z) =
      (∑ j : Fin d, u j * φ (Pi.single j 1, 0, 0)) +
      r * φ (0, 1, 0) +
      (∑ t : Fin ε, z t * φ (0, 0, Pi.single t 1)) := by
  have hu : u = ∑ j : Fin d, u j • Pi.single j (1 : K) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have hz : z = ∑ t : Fin ε, z t • Pi.single t (1 : K) := by
    ext t; simp [Finset.sum_apply, Pi.single_apply]
  have hdecomp : (u, r, z) =
      (∑ j : Fin d, u j • ((Pi.single j 1, 0, 0) : ActiveVec K d ε)) +
      r • ((0, 1, 0) : ActiveVec K d ε) +
      (∑ t : Fin ε, z t • ((0, 0, Pi.single t 1) : ActiveVec K d ε)) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_zero, Finset.sum_const_zero,
        add_zero]
      exact hu
    · simp [Prod.snd_add, Prod.fst_add, Prod.snd_sum, Prod.fst_sum]
    · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_zero, Finset.sum_const_zero,
        zero_add]
      exact hz
  conv_lhs => rw [hdecomp]
  simp only [map_add, map_sum, map_smul, smul_eq_mul]

/-- The quadratic-linear polynomial representing `φ (diffActive x m₀ y z₀)` in the variables
`x : Fin d → K` (`Sum.inl`) and `y : Fin ε → K` (`Sum.inr`). -/
private noncomputable def diffActivePoly {d ε : ℕ} (φ : ActiveVec K d ε →ₗ[K] K)
    (m₀ : Fin d → K) (z₀ : Fin ε → K) : MvPolynomial (Fin d ⊕ Fin ε) K :=
  (∑ j : Fin d, C (φ (Pi.single j 1, 0, 0)) * (C (-2) * X (Sum.inl j) + C (2 * m₀ j))) +
  C (φ (0, 1, 0)) * ((∑ j : Fin d, (X (Sum.inl j)) ^ 2) - C (sqNorm m₀)) +
  (∑ t : Fin ε, C (φ (0, 0, Pi.single t 1)) * (X (Sum.inr t) - C (z₀ t)))

private theorem eval_diffActivePoly {d ε : ℕ} (φ : ActiveVec K d ε →ₗ[K] K)
    (m₀ : Fin d → K) (z₀ : Fin ε → K) (x : Fin d → K) (y : Fin ε → K) :
    MvPolynomial.eval (Sum.elim x y) (diffActivePoly φ m₀ z₀) =
      φ (diffActive x m₀ y z₀) := by
  have hda : diffActive x m₀ y z₀ =
      ((diffActive x m₀ y z₀).1, (diffActive x m₀ y z₀).2.1, (diffActive x m₀ y z₀).2.2) := rfl
  rw [hda, linearFunctional_activeVec_expand φ, diffActivePoly]
  simp only [map_add, map_sub, map_mul, map_sum, map_pow, eval_C, eval_X, Sum.elim_inl,
    Sum.elim_inr, diffActive_fst, diffActive_norm, diffActive_nonce, sqNorm_eq_sum, Pi.sub_apply]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    · ring
  · refine Finset.sum_congr rfl fun t _ ↦ ?_
    ring

private theorem totalDegree_diffActivePoly_le_two {d ε : ℕ} (φ : ActiveVec K d ε →ₗ[K] K)
    (m₀ : Fin d → K) (z₀ : Fin ε → K) :
    (diffActivePoly φ m₀ z₀).totalDegree ≤ 2 := by
  rw [diffActivePoly]
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
  · refine totalDegree_finsetSum_le fun j _ ↦ ?_
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_add _ _).trans (max_le ?_ (by rw [totalDegree_C]; omega))
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add, totalDegree_X]
    omega
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_sub _ _).trans (max_le ?_ (by rw [totalDegree_C]; omega))
    refine totalDegree_finsetSum_le fun j _ ↦ ?_
    rw [totalDegree_X_pow]
  · refine totalDegree_finsetSum_le fun t _ ↦ ?_
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_sub _ _).trans (max_le ?_ (by rw [totalDegree_C]; omega))
    rw [totalDegree_X]
    omega

private theorem coeff_diffActivePoly {d ε : ℕ} (φ : ActiveVec K d ε →ₗ[K] K)
    (m₀ : Fin d → K) (z₀ : Fin ε → K) (m : (Fin d ⊕ Fin ε) →₀ ℕ) :
    (diffActivePoly φ m₀ z₀).coeff m =
      (∑ j : Fin d, φ (Pi.single j 1, 0, 0) *
        (-2 * (if Finsupp.single (Sum.inl j : Fin d ⊕ Fin ε) 1 = m then 1 else 0) +
          if 0 = m then 2 * m₀ j else 0)) +
      φ (0, 1, 0) *
        ((∑ j : Fin d, if Finsupp.single (Sum.inl j : Fin d ⊕ Fin ε) 2 = m then 1 else 0) -
          if 0 = m then sqNorm m₀ else 0) +
      (∑ t : Fin ε, φ (0, 0, Pi.single t 1) *
        ((if Finsupp.single (Sum.inr t : Fin d ⊕ Fin ε) 1 = m then 1 else 0) -
          if 0 = m then z₀ t else 0)) := by
  classical
  simp only [diffActivePoly, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub,
    Finsupp.add_apply, Finsupp.sub_apply, coeff_sum, coeff_C_mul, coeff_C, coeff_X, coeff_X_pow]

private theorem diffActivePoly_ne_zero [NeZero (2 : K)] {d ε : ℕ} (hd : 1 ≤ d)
    {φ : ActiveVec K d ε →ₗ[K] K} (hφ : φ ≠ 0) (m₀ : Fin d → K) (z₀ : Fin ε → K) :
    diffActivePoly φ m₀ z₀ ≠ 0 := by
  classical
  by_cases hβ : φ (0, 1, 0) ≠ 0
  · intro hzero
    let m : (Fin d ⊕ Fin ε) →₀ ℕ := Finsupp.single (Sum.inl ⟨0, hd⟩) 2
    have hm_ne0 : (0 : (Fin d ⊕ Fin ε) →₀ ℕ) ≠ m := by
      intro h
      have := congrArg (fun f : (Fin d ⊕ Fin ε) →₀ ℕ ↦ f (Sum.inl ⟨0, hd⟩)) h
      simp [m] at this
    have hm_ne1 : ∀ u : Fin d ⊕ Fin ε, Finsupp.single u 1 ≠ m := by
      intro u h
      have := congrArg (fun f : (Fin d ⊕ Fin ε) →₀ ℕ ↦ f.sum (fun _ e ↦ e)) h
      simp [m] at this
    have hcoeff : (diffActivePoly φ m₀ z₀).coeff m = φ (0, 1, 0) := by
      rw [coeff_diffActivePoly]
      simp only [hm_ne0, hm_ne1, ↓reduceIte, mul_zero, add_zero, zero_add, sub_zero,
        Finset.sum_const_zero]
      have hsum : (∑ j : Fin d, if Finsupp.single (Sum.inl j : Fin d ⊕ Fin ε) 2 = m then (1 : K)
          else 0) = 1 := by
        rw [Finset.sum_eq_single ⟨0, hd⟩]
        · simp [m]
        · intro j _ hj
          have hne : Finsupp.single (Sum.inl j : Fin d ⊕ Fin ε) 2 ≠ m := by
            intro h
            have := congrArg (fun f : (Fin d ⊕ Fin ε) →₀ ℕ ↦ f (Sum.inl j)) h
            have hj' : (Sum.inl j : Fin d ⊕ Fin ε) ≠ Sum.inl ⟨0, hd⟩ := fun h' ↦
              hj (Sum.inl.inj h')
            simp only [m, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hj'] at this
            omega
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum, mul_one]
    rw [hzero] at hcoeff
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
    exact hβ hcoeff.symm
  · push Not at hβ
    by_cases hα : ∃ j₀ : Fin d, φ (Pi.single j₀ 1, 0, 0) ≠ 0
    · rcases hα with ⟨j₀, hj₀⟩
      intro hzero
      let m : (Fin d ⊕ Fin ε) →₀ ℕ := Finsupp.single (Sum.inl j₀) 1
      have hm_ne0 : (0 : (Fin d ⊕ Fin ε) →₀ ℕ) ≠ m := by
        intro h
        have := congrArg (fun f : (Fin d ⊕ Fin ε) →₀ ℕ ↦ f (Sum.inl j₀)) h
        simp [m] at this
      have hm_ne_inr : ∀ t : Fin ε, Finsupp.single (Sum.inr t : Fin d ⊕ Fin ε) 1 ≠ m := by
        intro t h
        have := congrArg (fun f : (Fin d ⊕ Fin ε) →₀ ℕ ↦ f (Sum.inr t)) h
        simp [m] at this
      have hcoeff : (diffActivePoly φ m₀ z₀).coeff m = φ (Pi.single j₀ 1, 0, 0) * (-2) := by
        rw [coeff_diffActivePoly, hβ]
        simp only [hm_ne0, hm_ne_inr, ↓reduceIte, zero_mul, mul_zero, add_zero, sub_zero,
          Finset.sum_const_zero]
        rw [Finset.sum_eq_single j₀]
        · simp [m]
        · intro j _ hj
          have hne : Finsupp.single (Sum.inl j : Fin d ⊕ Fin ε) 1 ≠ m := by
            intro h
            have := congrArg (fun f : (Fin d ⊕ Fin ε) →₀ ℕ ↦ f (Sum.inl j)) h
            have hj' : (Sum.inl j : Fin d ⊕ Fin ε) ≠ Sum.inl j₀ := fun h' ↦ hj (Sum.inl.inj h')
            simp only [m, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hj'] at this
            omega
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hzero] at hcoeff
      simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
      have h2 : (-2 : K) ≠ 0 := neg_ne_zero.mpr (NeZero.ne 2)
      exact (mul_ne_zero hj₀ h2) hcoeff.symm
    · push Not at hα
      have hγ : ∃ t₀ : Fin ε, φ (0, 0, Pi.single t₀ 1) ≠ 0 := by
        by_contra h
        push Not at h
        apply hφ
        apply LinearMap.ext
        rintro ⟨u, r, z⟩
        rw [linearFunctional_activeVec_expand]
        simp [hα, hβ, h]
      rcases hγ with ⟨t₀, ht₀⟩
      intro hzero
      let m : (Fin d ⊕ Fin ε) →₀ ℕ := Finsupp.single (Sum.inr t₀) 1
      have hm_ne0 : (0 : (Fin d ⊕ Fin ε) →₀ ℕ) ≠ m := by
        intro h
        have := congrArg (fun f : (Fin d ⊕ Fin ε) →₀ ℕ ↦ f (Sum.inr t₀)) h
        simp [m] at this
      have hcoeff : (diffActivePoly φ m₀ z₀).coeff m = φ (0, 0, Pi.single t₀ 1) := by
        rw [coeff_diffActivePoly, hβ]
        simp only [hα, hm_ne0, ↓reduceIte, zero_mul, Finset.sum_const_zero, zero_add, sub_zero]
        rw [Finset.sum_eq_single t₀]
        · simp [m]
        · intro t _ ht
          have hne : Finsupp.single (Sum.inr t : Fin d ⊕ Fin ε) 1 ≠ m := by
            intro h
            have := congrArg (fun f : (Fin d ⊕ Fin ε) →₀ ℕ ↦ f (Sum.inr t)) h
            have ht' : (Sum.inr t : Fin d ⊕ Fin ε) ≠ Sum.inr t₀ := fun h' ↦ ht (Sum.inr.inj h')
            simp only [m, Finsupp.single_eq_same, Finsupp.single_eq_of_ne ht'] at this
            omega
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hzero] at hcoeff
      simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
      exact ht₀ hcoeff.symm

/-- **Schwartz–Zippel counting bound for one fresh random message-nonce step**:
for `1 ≤ d`, `NeZero (2 : K)`, fixed `(m₀, z₀)`, and ANY nonzero linear functional
`φ : ActiveVec K d ε →ₗ[K] K`, the set of pairs `(x, y) ∈ S^d × S^ε` satisfying
`φ (diffActive x m₀ y z₀) = 0` has size at most `2 * #S^(d + ε - 1)` (stated division-free as
`#zeros * #S ≤ 2 * #S^(d + ε)`). -/
theorem card_filter_diffActive_functional_eq_zero_le [NeZero (2 : K)] {d ε : ℕ} (hd : 1 ≤ d)
    (S : Finset K) {φ : ActiveVec K d ε →ₗ[K] K} (hφ : φ ≠ 0)
    (m₀ : Fin d → K) (z₀ : Fin ε → K) :
    (by classical exact
      ((vecFinset S d ×ˢ vecFinset S ε).filter fun p ↦ φ (diffActive p.1 m₀ p.2 z₀) = 0).card) *
        S.card ≤
      2 * S.card ^ (d + ε) := by
  classical
  by_cases hS : S.card = 0
  · simp [hS]
  · have hSpos : (0 : ℚ≥0) < (S.card : ℚ≥0) := by exact_mod_cast Nat.pos_of_ne_zero hS
    have hPne := diffActivePoly_ne_zero hd hφ m₀ z₀
    have hPdeg := totalDegree_diffActivePoly_le_two φ m₀ z₀
    have hsz := MvPolynomial.schwartz_zippel_totalDegree_fintype hPne S
    have hcard_eq :
        ((vecFinset S d ×ˢ vecFinset S ε).filter fun p ↦ φ (diffActive p.1 m₀ p.2 z₀) = 0).card =
          ((Fintype.piFinset fun _ : Fin d ⊕ Fin ε ↦ S).filter fun f ↦
            MvPolynomial.eval f (diffActivePoly φ m₀ z₀) = 0).card := by
      refine Finset.card_bij (fun p _ ↦ Sum.elim p.1 p.2) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, mem_vecFinset,
          Fintype.mem_piFinset] at hp ⊢
        refine ⟨fun u ↦ ?_, ?_⟩
        · cases u with
          | inl j => exact hp.1.1 j
          | inr t => exact hp.1.2 t
        · rw [eval_diffActivePoly]; exact hp.2
      · intro p₁ _ p₂ _ hEq
        refine Prod.ext ?_ ?_
        · ext j; exact congrFun hEq (Sum.inl j)
        · ext t; exact congrFun hEq (Sum.inr t)
      · intro f hf
        simp only [Finset.mem_filter, Fintype.mem_piFinset] at hf
        refine ⟨(f ∘ Sum.inl, f ∘ Sum.inr), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_product, mem_vecFinset]
          refine ⟨⟨fun j ↦ hf.1 (Sum.inl j), fun t ↦ hf.1 (Sum.inr t)⟩, ?_⟩
          rw [← eval_diffActivePoly]
          have hf_eq : Sum.elim (f ∘ Sum.inl) (f ∘ Sum.inr) = f := by
            ext u; cases u <;> rfl
          rw [hf_eq]
          exact hf.2
        · ext u; cases u <;> rfl
    have hcard_sum : Fintype.card (Fin d ⊕ Fin ε) = d + ε := by simp
    rw [hcard_sum, ← hcard_eq] at hsz
    rw [div_le_div_iff₀ (pow_pos hSpos (d + ε)) hSpos] at hsz
    have hdeg_le : ((diffActivePoly φ m₀ z₀).totalDegree : ℚ≥0) * (S.card : ℚ≥0) ^ (d + ε) ≤
        2 * (S.card : ℚ≥0) ^ (d + ε) := by
      gcongr
      exact_mod_cast hPdeg
    exact_mod_cast hsz.trans hdeg_le

end QuadraticSchwartzZippel

section SequentialDependenceBounds

variable {K : Type*} [Field K]

/-- Linear-independence step criterion: adding one vector `v_k` preserves linear independence iff
the first `k` vectors are linearly independent and `v_k` does not lie in their span. -/
private theorem linearIndependent_fin_succ_iff {V : Type*} [AddCommGroup V] [Module K V]
    {k : ℕ} (v : Fin (k + 1) → V) :
    LinearIndependent K v ↔
      LinearIndependent K (fun i : Fin k ↦ v i.castSucc) ∧
        v (Fin.last k) ∉ Submodule.span K (Set.range fun i : Fin k ↦ v i.castSucc) := by
  constructor
  · intro hli
    refine ⟨hli.comp Fin.castSucc (Fin.castSucc_injective k), ?_⟩
    intro hmem
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    rcases hmem with ⟨c, hc⟩
    let g : Fin (k + 1) → K := Fin.lastCases (-1) c
    have hsum : ∑ i : Fin (k + 1), g i • v i = 0 := by
      rw [Fin.sum_univ_castSucc]
      simp only [g, Fin.lastCases_castSucc, Fin.lastCases_last, hc, neg_one_smul, add_neg_cancel]
    have hglast : g (Fin.last k) = 0 := Fintype.linearIndependent_iff.mp hli g hsum (Fin.last k)
    simp [g] at hglast
  · rintro ⟨hli, hnot⟩
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_castSucc] at hg
    have hglast : g (Fin.last k) = 0 := by
      by_contra hne
      have hmem : v (Fin.last k) ∈ Submodule.span K (Set.range fun i : Fin k ↦ v i.castSucc) := by
        have hv : v (Fin.last k) =
            ∑ i : Fin k, (-(g (Fin.last k))⁻¹ * g i.castSucc) • v i.castSucc := by
          have h1 : g (Fin.last k) • v (Fin.last k) = -∑ i : Fin k, g i.castSucc • v i.castSucc :=
            eq_neg_of_add_eq_zero_right hg
          calc v (Fin.last k)
              = (g (Fin.last k))⁻¹ • (g (Fin.last k) • v (Fin.last k)) := by
                rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
            _ = (g (Fin.last k))⁻¹ • (-∑ i : Fin k, g i.castSucc • v i.castSucc) := by rw [h1]
            _ = ∑ i : Fin k, (-(g (Fin.last k))⁻¹ * g i.castSucc) • v i.castSucc := by
                rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [smul_smul, neg_mul, neg_smul]
        rw [hv]
        exact Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      exact hnot hmem
    rw [hglast, zero_smul, add_zero] at hg
    have hginit : ∀ i : Fin k, g i.castSucc = 0 :=
      Fintype.linearIndependent_iff.mp hli (fun i ↦ g i.castSucc) hg
    intro i
    exact Fin.lastCases hglast hginit i

omit [Field K] in
private theorem fin_snoc_mem_tupleVecFinset {S : Finset K} {k d : ℕ}
    {f : Fin (k + 1) → Fin d → K} {v : Fin d → K}
    (hf : f ∈ tupleVecFinset S (k + 1) d) (hv : v ∈ vecFinset S d) :
    Fin.snoc f v ∈ tupleVecFinset S (k + 2) d := by
  rw [mem_tupleVecFinset] at hf ⊢
  intro i
  refine Fin.lastCases ?_ (fun r ↦ ?_) i
  · simpa using hv
  · simpa using hf r

/-- **Random message + random nonce dependence count** (for `k ≤ d + 1 + ε`):
over all `(m, z) ∈ (S^d)^{k+1} × (S^ε)^{k+1}`, the number of pairs whose `k` consecutive active
differences are linearly dependent satisfies `#bad * #S ≤ 2 * k * #S^((k + 1) * (d + ε))`. -/
theorem card_dependent_random_diffs_le [NeZero (2 : K)] {d ε k : ℕ}
    (hd : 1 ≤ d) (hk : k ≤ d + 1 + ε) (S : Finset K) :
    (by classical exact
      ((tupleVecFinset S (k + 1) d ×ˢ tupleVecFinset S (k + 1) ε).filter
        fun p ↦ ¬ LinearIndependent K (activeDiffs p.1 p.2)).card) * S.card ≤
      2 * k * S.card ^ ((k + 1) * (d + ε)) := by
  classical
  induction k with
  | zero => simp
  | succ k ih =>
      have hk_le : k ≤ d + 1 + ε := by omega
      have hih := ih hk_le
      let B := (tupleVecFinset S (k + 2) d ×ˢ tupleVecFinset S (k + 2) ε).filter
        fun p ↦ ¬ LinearIndependent K (activeDiffs p.1 p.2)
      let B₁ := (tupleVecFinset S (k + 2) d ×ˢ tupleVecFinset S (k + 2) ε).filter fun p ↦
        ¬ LinearIndependent K (fun i : Fin k ↦ activeDiffs p.1 p.2 i.castSucc)
      let B₂ := (tupleVecFinset S (k + 2) d ×ˢ tupleVecFinset S (k + 2) ε).filter fun p ↦
        LinearIndependent K (fun i : Fin k ↦ activeDiffs p.1 p.2 i.castSucc) ∧
        activeDiffs p.1 p.2 (Fin.last k) ∈
          Submodule.span K (Set.range fun i : Fin k ↦ activeDiffs p.1 p.2 i.castSucc)
      have hsub : B ⊆ B₁ ∪ B₂ := by
        intro p hp
        simp only [B, B₁, B₂, Finset.mem_union, Finset.mem_filter] at hp ⊢
        rw [linearIndependent_fin_succ_iff] at hp
        by_cases h1 : LinearIndependent K (fun i : Fin k ↦ activeDiffs p.1 p.2 i.castSucc)
        · exact Or.inr ⟨hp.1, h1, by_contra fun hnot ↦ hp.2 ⟨h1, hnot⟩⟩
        · exact Or.inl ⟨hp.1, h1⟩
      have hB1_eq : B₁.card =
          ((tupleVecFinset S (k + 1) d ×ˢ tupleVecFinset S (k + 1) ε).filter
            fun q ↦ ¬ LinearIndependent K (activeDiffs q.1 q.2)).card *
            (vecFinset S d ×ˢ vecFinset S ε).card := by
        rw [← Finset.card_product]
        refine Finset.card_bij
          (fun p _ ↦ ((fun i ↦ p.1 i.castSucc, fun i ↦ p.2 i.castSucc),
            (p.1 (Fin.last (k + 1)), p.2 (Fin.last (k + 1)))))
          ?_ ?_ ?_
        · intro p hp
          simp only [B₁, Finset.mem_filter, Finset.mem_product, mem_tupleVecFinset] at hp ⊢
          refine ⟨⟨⟨fun i ↦ hp.1.1 i.castSucc, fun i ↦ hp.1.2 i.castSucc⟩, ?_⟩,
            ⟨hp.1.1 (Fin.last (k + 1)), hp.1.2 (Fin.last (k + 1))⟩⟩
          have hact : activeDiffs (fun i ↦ p.1 i.castSucc) (fun i ↦ p.2 i.castSucc) =
              fun i : Fin k ↦ activeDiffs p.1 p.2 i.castSucc := by
            ext i : 1; simp only [activeDiffs_apply]; rfl
          rw [hact]
          exact hp.2
        · intro p₁ _ p₂ _ hEq
          have h1 := congrArg (fun x ↦ x.1.1) hEq
          have h2 := congrArg (fun x ↦ x.1.2) hEq
          have h3 := congrArg (fun x ↦ x.2.1) hEq
          have h4 := congrArg (fun x ↦ x.2.2) hEq
          refine Prod.ext ?_ ?_
          · ext i j
            refine Fin.lastCases (congrFun h3 j) (fun r ↦ congrFun (congrFun h1 r) j) i
          · ext i t
            refine Fin.lastCases (congrFun h4 t) (fun r ↦ congrFun (congrFun h2 r) t) i
        · intro q hq
          simp only [Finset.mem_product, Finset.mem_filter] at hq
          refine ⟨(Fin.snoc q.1.1 q.2.1, Fin.snoc q.1.2 q.2.2), ?_, ?_⟩
          · simp only [B₁, Finset.mem_filter, Finset.mem_product]
            refine ⟨⟨fin_snoc_mem_tupleVecFinset hq.1.1.1 hq.2.1,
              fin_snoc_mem_tupleVecFinset hq.1.1.2 hq.2.2⟩, ?_⟩
            have hact : (fun i : Fin k ↦
                activeDiffs (Fin.snoc q.1.1 q.2.1) (Fin.snoc q.1.2 q.2.2) i.castSucc) =
                activeDiffs q.1.1 q.1.2 := by
              ext i : 1
              simp only [activeDiffs_apply]
              have hs : (i.castSucc : Fin (k + 1)).succ = i.succ.castSucc := rfl
              have hc : (i.castSucc : Fin (k + 1)).castSucc = i.castSucc.castSucc := rfl
              rw [hs, hc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
                Fin.snoc_castSucc]
            rw [hact]
            exact hq.1.2
          · refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> simp
      have hB1_bound : B₁.card * S.card ≤ 2 * k * S.card ^ ((k + 2) * (d + ε)) := by
        rw [hB1_eq, Finset.card_product, card_vecFinset, card_vecFinset, ← pow_add]
        calc ((tupleVecFinset S (k + 1) d ×ˢ tupleVecFinset S (k + 1) ε).filter
              fun q ↦ ¬ LinearIndependent K (activeDiffs q.1 q.2)).card *
              S.card ^ (d + ε) * S.card
            = (((tupleVecFinset S (k + 1) d ×ˢ tupleVecFinset S (k + 1) ε).filter
                fun q ↦ ¬ LinearIndependent K (activeDiffs q.1 q.2)).card * S.card) *
                S.card ^ (d + ε) := by ring
          _ ≤ (2 * k * S.card ^ ((k + 1) * (d + ε))) * S.card ^ (d + ε) :=
              Nat.mul_le_mul_right _ hih
          _ = 2 * k * S.card ^ ((k + 2) * (d + ε)) := by
              rw [mul_assoc, ← pow_add]; congr 2; ring
      have hB2_bound : B₂.card * S.card ≤ 2 * S.card ^ ((k + 2) * (d + ε)) := by
        let Pref := tupleVecFinset S (k + 1) d ×ˢ tupleVecFinset S (k + 1) ε
        let fiber (q : (Fin (k + 1) → Fin d → K) × (Fin (k + 1) → Fin ε → K)) :=
          (vecFinset S d ×ˢ vecFinset S ε).filter fun r ↦
            LinearIndependent K (activeDiffs q.1 q.2) ∧
            diffActive r.1 (q.1 (Fin.last k)) r.2 (q.2 (Fin.last k)) ∈
              Submodule.span K (Set.range (activeDiffs q.1 q.2))
        have hB2_eq : B₂.card = ∑ q ∈ Pref, (fiber q).card := by
          rw [← Finset.card_sigma]
          refine Finset.card_bij
            (fun p _ ↦ ⟨(fun i ↦ p.1 i.castSucc, fun i ↦ p.2 i.castSucc),
              (p.1 (Fin.last (k + 1)), p.2 (Fin.last (k + 1)))⟩)
            ?_ ?_ ?_
          · intro p hp
            simp only [B₂, Finset.mem_filter, Finset.mem_product, mem_tupleVecFinset] at hp
            simp only [Finset.mem_sigma, Pref, fiber, Finset.mem_filter, Finset.mem_product,
              mem_tupleVecFinset]
            have hact : activeDiffs (fun i ↦ p.1 i.castSucc) (fun i ↦ p.2 i.castSucc) =
                fun i : Fin k ↦ activeDiffs p.1 p.2 i.castSucc := by
              ext i : 1; simp only [activeDiffs_apply]; rfl
            have hlast : activeDiffs p.1 p.2 (Fin.last k) =
                diffActive (p.1 (Fin.last (k + 1))) (p.1 (Fin.last k).castSucc)
                  (p.2 (Fin.last (k + 1))) (p.2 (Fin.last k).castSucc) := by
              simp only [activeDiffs_apply]; rfl
            refine ⟨⟨fun i ↦ hp.1.1 i.castSucc, fun i ↦ hp.1.2 i.castSucc⟩,
              ⟨hp.1.1 (Fin.last (k + 1)), hp.1.2 (Fin.last (k + 1))⟩, ?_, ?_⟩
            · rw [hact]; exact hp.2.1
            · rw [hact, ← hlast]; exact hp.2.2
          · intro p₁ _ p₂ _ hEq
            have hfst := congrArg Sigma.fst hEq
            have hsnd : (p₁.1 (Fin.last (k + 1)), p₁.2 (Fin.last (k + 1))) =
                (p₂.1 (Fin.last (k + 1)), p₂.2 (Fin.last (k + 1))) := by
              simpa using eq_of_heq (Sigma.mk.inj_iff.mp hEq).2
            refine Prod.ext ?_ ?_
            · ext i j
              refine Fin.lastCases (congrFun (congrArg Prod.fst hsnd) j)
                (fun r ↦ congrFun (congrFun (congrArg Prod.fst hfst) r) j) i
            · ext i t
              refine Fin.lastCases (congrFun (congrArg Prod.snd hsnd) t)
                (fun r ↦ congrFun (congrFun (congrArg Prod.snd hfst) r) t) i
          · intro qr hqr
            simp only [Finset.mem_sigma, Pref, fiber, Finset.mem_filter, Finset.mem_product] at hqr
            refine ⟨(Fin.snoc qr.1.1 qr.2.1, Fin.snoc qr.1.2 qr.2.2), ?_, ?_⟩
            · simp only [B₂, Finset.mem_filter, Finset.mem_product]
              have hact : (fun i : Fin k ↦
                  activeDiffs (Fin.snoc qr.1.1 qr.2.1) (Fin.snoc qr.1.2 qr.2.2) i.castSucc) =
                  activeDiffs qr.1.1 qr.1.2 := by
                ext i : 1
                simp only [activeDiffs_apply]
                have hs : (i.castSucc : Fin (k + 1)).succ = i.succ.castSucc := rfl
                have hc : (i.castSucc : Fin (k + 1)).castSucc = i.castSucc.castSucc := rfl
                rw [hs, hc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
                  Fin.snoc_castSucc]
              have hlast : activeDiffs (Fin.snoc qr.1.1 qr.2.1) (Fin.snoc qr.1.2 qr.2.2)
                  (Fin.last k) =
                  diffActive qr.2.1 (qr.1.1 (Fin.last k)) qr.2.2 (qr.1.2 (Fin.last k)) := by
                simp only [activeDiffs_apply]
                have hs : (Fin.last k : Fin (k + 1)).succ = Fin.last (k + 1) := rfl
                rw [hs, Fin.snoc_last, Fin.snoc_last, Fin.snoc_castSucc, Fin.snoc_castSucc]
              refine ⟨⟨fin_snoc_mem_tupleVecFinset hqr.1.1 hqr.2.1.1,
                fin_snoc_mem_tupleVecFinset hqr.1.2 hqr.2.1.2⟩, ?_, ?_⟩
              · rw [hact]; exact hqr.2.2.1
              · rw [hact, hlast]; exact hqr.2.2.2
            · refine Sigma.ext (Prod.ext (by ext i; simp) (by ext i; simp)) ?_
              apply heq_of_eq
              refine Prod.ext ?_ ?_ <;> simp
        have hfiber_le : ∀ q ∈ Pref, (fiber q).card * S.card ≤ 2 * S.card ^ (d + ε) := by
          intro q _
          by_cases hli : LinearIndependent K (activeDiffs q.1 q.2)
          · let W := Submodule.span K (Set.range (activeDiffs q.1 q.2))
            have hfinW : Module.finrank K W = k := by
              rw [finrank_span_eq_card hli, Fintype.card_fin]
            have hfinV : Module.finrank K (ActiveVec K d ε) = d + 1 + ε := by
              simp [Module.finrank_prod, add_assoc]
            rcases exists_ne_zero_linearFunctional_of_finrank_lt W (by omega) with
              ⟨φ, hφ, hφW⟩
            have hsubf : fiber q ⊆ (vecFinset S d ×ˢ vecFinset S ε).filter
                fun r ↦ φ (diffActive r.1 (q.1 (Fin.last k)) r.2 (q.2 (Fin.last k))) = 0 := by
              intro r hr
              simp only [fiber, Finset.mem_filter] at hr ⊢
              exact ⟨hr.1, hφW _ hr.2.2⟩
            exact (Nat.mul_le_mul_right S.card (Finset.card_le_card hsubf)).trans
              (card_filter_diffActive_functional_eq_zero_le hd S hφ _ _)
          · have hempty : fiber q = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro r _ h; exact hli h.1
            simp [hempty]
        rw [hB2_eq, Finset.sum_mul]
        calc ∑ q ∈ Pref, (fiber q).card * S.card
            ≤ ∑ _q ∈ Pref, (2 * S.card ^ (d + ε)) := Finset.sum_le_sum hfiber_le
          _ = Pref.card * (2 * S.card ^ (d + ε)) := by simp
          _ = 2 * S.card ^ ((k + 2) * (d + ε)) := by
              simp only [Pref, Finset.card_product, card_tupleVecFinset]
              calc S.card ^ ((k + 1) * d) * S.card ^ ((k + 1) * ε) * (2 * S.card ^ (d + ε))
                  = 2 * (S.card ^ ((k + 1) * d) * S.card ^ ((k + 1) * ε) * S.card ^ (d + ε)) := by
                    ring
                _ = 2 * S.card ^ ((k + 1) * d + (k + 1) * ε + (d + ε)) := by
                    rw [← pow_add, ← pow_add]
                _ = 2 * S.card ^ ((k + 2) * (d + ε)) := by congr 2; ring
      have hcard_union : B.card ≤ B₁.card + B₂.card :=
        (Finset.card_le_card hsub).trans (Finset.card_union_le B₁ B₂)
      calc B.card * S.card
          ≤ (B₁.card + B₂.card) * S.card := Nat.mul_le_mul_right S.card hcard_union
        _ = B₁.card * S.card + B₂.card * S.card := Nat.add_mul _ _ _
        _ ≤ 2 * k * S.card ^ ((k + 2) * (d + ε)) + 2 * S.card ^ ((k + 2) * (d + ε)) :=
            Nat.add_le_add hB1_bound hB2_bound
        _ = 2 * (k + 1) * S.card ^ ((k + 2) * (d + ε)) := by ring

/-- **Random message + random nonce dependence count on an arbitrary length-`(n + 1)` tuple**:
for `1 ≤ d`, `k ≤ d + 1 + ε`, and `k ≤ n`, the fraction of pairs
`(m, z) ∈ (S^d)^{n+1} × (S^ε)^{n+1}` whose first `k` active differences are linearly dependent is
at most `2k / #S`. -/
theorem card_dependent_random_firstDiffs_le [NeZero (2 : K)] {d ε n k : ℕ}
    (hd : 1 ≤ d) (hk : k ≤ d + 1 + ε) (hn : k ≤ n) (S : Finset K) :
    (by classical exact
      ((tupleVecFinset S (n + 1) d ×ˢ tupleVecFinset S (n + 1) ε).filter fun p ↦
        ¬ LinearIndependent K (fun i : Fin k ↦ activeDiffs p.1 p.2 ⟨i.val, by omega⟩)).card) *
        S.card ≤
      2 * k * S.card ^ ((n + 1) * (d + ε)) := by
  classical
  have hbij :
      ((tupleVecFinset S (n + 1) d ×ˢ tupleVecFinset S (n + 1) ε).filter fun p ↦
        ¬ LinearIndependent K (fun i : Fin k ↦ activeDiffs p.1 p.2 ⟨i.val, by omega⟩)).card =
      ((tupleVecFinset S (k + 1) d ×ˢ tupleVecFinset S (k + 1) ε).filter fun q ↦
        ¬ LinearIndependent K (activeDiffs q.1 q.2)).card *
        (tupleVecFinset S (n - k) d ×ˢ tupleVecFinset S (n - k) ε).card := by
    rw [← Finset.card_product]
    refine Finset.card_bij
      (fun p _ ↦
        ((fun i : Fin (k + 1) ↦ p.1 ⟨i.val, by omega⟩,
          fun i : Fin (k + 1) ↦ p.2 ⟨i.val, by omega⟩),
         (fun j : Fin (n - k) ↦ p.1 ⟨k + 1 + j.val, by omega⟩,
          fun j : Fin (n - k) ↦ p.2 ⟨k + 1 + j.val, by omega⟩)))
      ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, mem_tupleVecFinset] at hp ⊢
      refine ⟨⟨⟨fun i ↦ hp.1.1 _, fun i ↦ hp.1.2 _⟩, ?_⟩, ⟨fun j ↦ hp.1.1 _, fun j ↦ hp.1.2 _⟩⟩
      have hact : activeDiffs (fun i : Fin (k + 1) ↦ p.1 ⟨i.val, by omega⟩)
          (fun i : Fin (k + 1) ↦ p.2 ⟨i.val, by omega⟩) =
          fun i : Fin k ↦ activeDiffs p.1 p.2 ⟨i.val, by omega⟩ := by
        ext i : 1; simp only [activeDiffs_apply]; rfl
      rw [hact]
      exact hp.2
    · intro p₁ _ p₂ _ hEq
      have h1 := congrArg (fun x ↦ x.1.1) hEq
      have h2 := congrArg (fun x ↦ x.1.2) hEq
      have h3 := congrArg (fun x ↦ x.2.1) hEq
      have h4 := congrArg (fun x ↦ x.2.2) hEq
      refine Prod.ext ?_ ?_
      · ext i j
        by_cases hi : i.val < k + 1
        · exact congrFun (congrFun h1 ⟨i.val, hi⟩) j
        · have hi' : i.val - (k + 1) < n - k := by omega
          have heq : (⟨k + 1 + (i.val - (k + 1)), by omega⟩ : Fin (n + 1)) = i := by
            ext; dsimp; omega
          have := congrFun (congrFun h3 ⟨i.val - (k + 1), hi'⟩) j
          simpa [heq] using this
      · ext i t
        by_cases hi : i.val < k + 1
        · exact congrFun (congrFun h2 ⟨i.val, hi⟩) t
        · have hi' : i.val - (k + 1) < n - k := by omega
          have heq : (⟨k + 1 + (i.val - (k + 1)), by omega⟩ : Fin (n + 1)) = i := by
            ext; dsimp; omega
          have := congrFun (congrFun h4 ⟨i.val - (k + 1), hi'⟩) t
          simpa [heq] using this
    · intro qt hqt
      simp only [Finset.mem_product, Finset.mem_filter, mem_tupleVecFinset] at hqt
      let m : Fin (n + 1) → Fin d → K := fun i ↦
        if hi : i.val < k + 1 then qt.1.1 ⟨i.val, hi⟩ else qt.2.1 ⟨i.val - (k + 1), by omega⟩
      let z : Fin (n + 1) → Fin ε → K := fun i ↦
        if hi : i.val < k + 1 then qt.1.2 ⟨i.val, hi⟩ else qt.2.2 ⟨i.val - (k + 1), by omega⟩
      refine ⟨(m, z), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_product, mem_tupleVecFinset]
        refine ⟨⟨fun i ↦ ?_, fun i ↦ ?_⟩, ?_⟩
        · dsimp only [m]; split_ifs with hi
          · exact hqt.1.1.1 _
          · exact hqt.2.1 _
        · dsimp only [z]; split_ifs with hi
          · exact hqt.1.1.2 _
          · exact hqt.2.2 _
        have hact : (fun i : Fin k ↦ activeDiffs m z ⟨i.val, by omega⟩) =
            activeDiffs qt.1.1 qt.1.2 := by
          ext i : 1
          simp only [activeDiffs_apply]
          have hs : (⟨i.val, by omega⟩ : Fin n).succ = ⟨i.succ.val, by omega⟩ := by ext; simp
          have hc : (⟨i.val, by omega⟩ : Fin n).castSucc = ⟨i.castSucc.val, by omega⟩ := by
            ext; simp
          rw [hs, hc]
          simp only [m, z, i.succ.isLt, i.castSucc.isLt, ↓reduceDIte]
        rw [hact]
        exact hqt.1.2
      · refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
        · ext i j; simp only [m, i.isLt, ↓reduceDIte]
        · ext i t; simp only [z, i.isLt, ↓reduceDIte]
        · ext j r
          have hnot : ¬ k + 1 + j.val < k + 1 := by omega
          simp only [m, hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
        · ext j t
          have hnot : ¬ k + 1 + j.val < k + 1 := by omega
          simp only [z, hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
  rw [hbij, Finset.card_product, card_tupleVecFinset, card_tupleVecFinset]
  have hbase := card_dependent_random_diffs_le (K := K) (d := d) (ε := ε) (k := k) hd hk S
  have hexp : (k + 1) * (d + ε) + ((n - k) * d + (n - k) * ε) = (n + 1) * (d + ε) := by
    have : k + 1 + (n - k) = n + 1 := by omega
    calc (k + 1) * (d + ε) + ((n - k) * d + (n - k) * ε)
        = (k + 1 + (n - k)) * (d + ε) := by ring
      _ = (n + 1) * (d + ε) := by rw [this]
  calc ((tupleVecFinset S (k + 1) d ×ˢ tupleVecFinset S (k + 1) ε).filter fun q ↦
          ¬ LinearIndependent K (activeDiffs q.1 q.2)).card *
          (S.card ^ ((n - k) * d) * S.card ^ ((n - k) * ε)) * S.card
      = (((tupleVecFinset S (k + 1) d ×ˢ tupleVecFinset S (k + 1) ε).filter fun q ↦
          ¬ LinearIndependent K (activeDiffs q.1 q.2)).card * S.card) *
          S.card ^ ((n - k) * d + (n - k) * ε) := by rw [pow_add]; ring
    _ ≤ (2 * k * S.card ^ ((k + 1) * (d + ε))) * S.card ^ ((n - k) * d + (n - k) * ε) :=
        Nat.mul_le_mul_right _ hbase
    _ = 2 * k * S.card ^ ((n + 1) * (d + ε)) := by
        rw [mul_assoc, ← pow_add, hexp]

/-- **Fixed distinct message (`canonicalDistinctMultiMsg`) + random nonce dependence count**:
for `1 ≤ d`, `k ≤ d + 1 + ε`, and uniform nonces `z ∈ (S^ε)^{k+1}`, the number of nonce tuples
where the `k` consecutive active differences of `canonicalDistinctMultiMsg` fail to be linearly
independent satisfies `#bad * #S ≤ (k - (d + 1)) * #S^((k + 1) * ε)`.
In particular:
- for `k ≤ d + 1`, `#bad = 0` (deterministic linear independence);
- for `k = 2ε + 1` with `ε ≤ d`, `#bad * #S ≤ (2ε - d) * #S^((2ε + 2) * ε)`;
- for `k = ε + 1` with ANY `d ≥ 1, ε ≥ 1`, `#bad * #S ≤ (ε - d) * #S^((ε + 2) * ε)`. -/
theorem card_dependent_fixedMsg_diffs_le [NeZero (2 : K)] {d ε k : ℕ}
    (hd : 1 ≤ d) (hk : k ≤ d + 1 + ε) (S : Finset K) :
    (by classical exact
      ((tupleVecFinset S (k + 1) ε).filter fun z ↦
        ¬ LinearIndependent K (activeDiffs (canonicalDistinctMultiMsg K d (k + 1)) z)).card) *
        S.card ≤
      (k - (d + 1)) * S.card ^ ((k + 1) * ε) := by
  classical
  induction k with
  | zero => simp
  | succ k ih =>
      by_cases hk1 : k + 1 ≤ d + 1
      · have hempty : ((tupleVecFinset S (k + 2) ε).filter fun z ↦
            ¬ LinearIndependent K
              (activeDiffs (canonicalDistinctMultiMsg K d (k + 2)) z)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro z _
          apply not_not.mpr
          have hli := canonicalDistinctMultiMsg_msgProj_linearIndependent (K := K) (ε := ε)
            (n := k + 1) (k := k + 1) hd hk1 le_rfl z
          exact hli.of_comp (activeMsgProj K d ε)
        simp [hempty]
      · have hkd : d + 1 ≤ k := by omega
        have hih := ih (by omega)
        let msg : Fin (k + 2) → Fin d → K := canonicalDistinctMultiMsg K d (k + 2)
        let msgPref : Fin (k + 1) → Fin d → K := canonicalDistinctMultiMsg K d (k + 1)
        have hmsg_cast : ∀ i : Fin (k + 1), msg i.castSucc = msgPref i := by
          intro i
          exact canonicalDistinctMultiMsg_cast_val K i (by omega)
        let B := (tupleVecFinset S (k + 2) ε).filter fun z ↦
          ¬ LinearIndependent K (activeDiffs msg z)
        let B₁ := (tupleVecFinset S (k + 2) ε).filter fun z ↦
          ¬ LinearIndependent K (fun i : Fin k ↦ activeDiffs msg z i.castSucc)
        let B₂ := (tupleVecFinset S (k + 2) ε).filter fun z ↦
          LinearIndependent K (fun i : Fin k ↦ activeDiffs msg z i.castSucc) ∧
          activeDiffs msg z (Fin.last k) ∈
            Submodule.span K (Set.range fun i : Fin k ↦ activeDiffs msg z i.castSucc)
        have hsub : B ⊆ B₁ ∪ B₂ := by
          intro z hz
          simp only [B, B₁, B₂, Finset.mem_union, Finset.mem_filter] at hz ⊢
          rw [linearIndependent_fin_succ_iff] at hz
          by_cases h1 : LinearIndependent K (fun i : Fin k ↦ activeDiffs msg z i.castSucc)
          · exact Or.inr ⟨hz.1, h1, by_contra fun hnot ↦ hz.2 ⟨h1, hnot⟩⟩
          · exact Or.inl ⟨hz.1, h1⟩
        have hB1_eq : B₁.card =
            ((tupleVecFinset S (k + 1) ε).filter fun z' ↦
              ¬ LinearIndependent K (activeDiffs msgPref z')).card * (vecFinset S ε).card := by
          rw [← Finset.card_product]
          refine Finset.card_bij
            (fun z _ ↦ (fun i ↦ z i.castSucc, z (Fin.last (k + 1)))) ?_ ?_ ?_
          · intro z hz
            simp only [B₁, Finset.mem_filter, Finset.mem_product, mem_tupleVecFinset] at hz ⊢
            refine ⟨⟨fun i ↦ hz.1 i.castSucc, ?_⟩, hz.1 (Fin.last (k + 1))⟩
            have hact : (fun i : Fin k ↦ activeDiffs msg z i.castSucc) =
                activeDiffs msgPref (fun i ↦ z i.castSucc) := by
              ext i : 1
              simp only [activeDiffs_apply]
              have hs : (i.castSucc : Fin (k + 1)).succ = i.succ.castSucc := rfl
              have hc : (i.castSucc : Fin (k + 1)).castSucc = i.castSucc.castSucc := rfl
              rw [hs, hc, hmsg_cast, hmsg_cast]
            rw [← hact]
            exact hz.2
          · intro z₁ _ z₂ _ hEq
            ext i t
            refine Fin.lastCases (congrFun (congrArg Prod.snd hEq) t)
              (fun r ↦ congrFun (congrFun (congrArg Prod.fst hEq) r) t) i
          · intro qp hqp
            simp only [Finset.mem_product, Finset.mem_filter] at hqp
            refine ⟨Fin.snoc qp.1 qp.2, ?_, ?_⟩
            · simp only [B₁, Finset.mem_filter]
              refine ⟨fin_snoc_mem_tupleVecFinset hqp.1.1 hqp.2, ?_⟩
              have hact : (fun i : Fin k ↦ activeDiffs msg (Fin.snoc qp.1 qp.2) i.castSucc) =
                  activeDiffs msgPref qp.1 := by
                ext i : 1
                simp only [activeDiffs_apply]
                have hs : (i.castSucc : Fin (k + 1)).succ = i.succ.castSucc := rfl
                have hc : (i.castSucc : Fin (k + 1)).castSucc = i.castSucc.castSucc := rfl
                rw [hs, hc, hmsg_cast, hmsg_cast, Fin.snoc_castSucc, Fin.snoc_castSucc]
              rw [hact]
              exact hqp.1.2
            · refine Prod.ext ?_ ?_ <;> simp
        have hB1_bound : B₁.card * S.card ≤ (k - (d + 1)) * S.card ^ ((k + 2) * ε) := by
          rw [hB1_eq, card_vecFinset]
          calc ((tupleVecFinset S (k + 1) ε).filter fun z' ↦
                ¬ LinearIndependent K (activeDiffs msgPref z')).card * S.card ^ ε * S.card
              = (((tupleVecFinset S (k + 1) ε).filter fun z' ↦
                  ¬ LinearIndependent K (activeDiffs msgPref z')).card * S.card) * S.card ^ ε := by
                ring
            _ ≤ ((k - (d + 1)) * S.card ^ ((k + 1) * ε)) * S.card ^ ε :=
                Nat.mul_le_mul_right _ hih
            _ = (k - (d + 1)) * S.card ^ ((k + 2) * ε) := by
                rw [mul_assoc, ← pow_add]; congr 2; ring
        have hB2_bound : B₂.card * S.card ≤ S.card ^ ((k + 2) * ε) := by
          let Pref := tupleVecFinset S (k + 1) ε
          let fiber (z' : Fin (k + 1) → Fin ε → K) :=
            (vecFinset S ε).filter fun y ↦
              LinearIndependent K (activeDiffs msgPref z') ∧
              diffActive (msg (Fin.last (k + 1))) (msg (Fin.last k).castSucc) y
                (z' (Fin.last k)) ∈ Submodule.span K (Set.range (activeDiffs msgPref z'))
          have hB2_eq : B₂.card = ∑ z' ∈ Pref, (fiber z').card := by
            rw [← Finset.card_sigma]
            refine Finset.card_bij
              (fun z _ ↦ ⟨fun i ↦ z i.castSucc, z (Fin.last (k + 1))⟩) ?_ ?_ ?_
            · intro z hz
              simp only [B₂, Finset.mem_filter, mem_tupleVecFinset] at hz
              simp only [Finset.mem_sigma, Pref, fiber, Finset.mem_filter, mem_tupleVecFinset]
              have hact : (fun i : Fin k ↦ activeDiffs msg z i.castSucc) =
                  activeDiffs msgPref (fun i ↦ z i.castSucc) := by
                ext i : 1
                simp only [activeDiffs_apply]
                have hs : (i.castSucc : Fin (k + 1)).succ = i.succ.castSucc := rfl
                have hc : (i.castSucc : Fin (k + 1)).castSucc = i.castSucc.castSucc := rfl
                rw [hs, hc, hmsg_cast, hmsg_cast]
              have hlast : activeDiffs msg z (Fin.last k) =
                  diffActive (msg (Fin.last (k + 1))) (msg (Fin.last k).castSucc)
                    (z (Fin.last (k + 1))) (z (Fin.last k).castSucc) := by
                simp only [activeDiffs_apply]; rfl
              refine ⟨fun i ↦ hz.1 i.castSucc, hz.1 (Fin.last (k + 1)), ?_, ?_⟩
              · rw [← hact]; exact hz.2.1
              · rw [← hact, ← hlast]; exact hz.2.2
            · intro z₁ _ z₂ _ hEq
              have hfst := congrArg Sigma.fst hEq
              have hsnd : z₁ (Fin.last (k + 1)) = z₂ (Fin.last (k + 1)) := by
                simpa using eq_of_heq (Sigma.mk.inj_iff.mp hEq).2
              ext i t
              refine Fin.lastCases (congrFun hsnd t)
                (fun r ↦ congrFun (congrFun hfst r) t) i
            · intro qp hqp
              simp only [Finset.mem_sigma, Pref, fiber, Finset.mem_filter] at hqp
              refine ⟨Fin.snoc qp.1 qp.2, ?_, ?_⟩
              · simp only [B₂, Finset.mem_filter]
                have hact : (fun i : Fin k ↦ activeDiffs msg (Fin.snoc qp.1 qp.2) i.castSucc) =
                    activeDiffs msgPref qp.1 := by
                  ext i : 1
                  simp only [activeDiffs_apply]
                  have hs : (i.castSucc : Fin (k + 1)).succ = i.succ.castSucc := rfl
                  have hc : (i.castSucc : Fin (k + 1)).castSucc = i.castSucc.castSucc := rfl
                  rw [hs, hc, hmsg_cast, hmsg_cast, Fin.snoc_castSucc, Fin.snoc_castSucc]
                have hlast : activeDiffs msg (Fin.snoc qp.1 qp.2) (Fin.last k) =
                    diffActive (msg (Fin.last (k + 1))) (msg (Fin.last k).castSucc)
                      qp.2 (qp.1 (Fin.last k)) := by
                  simp only [activeDiffs_apply]
                  have hs : (Fin.last k : Fin (k + 1)).succ = Fin.last (k + 1) := rfl
                  rw [hs, Fin.snoc_last, Fin.snoc_castSucc]
                refine ⟨fin_snoc_mem_tupleVecFinset hqp.1 hqp.2.1, ?_, ?_⟩
                · rw [hact]; exact hqp.2.2.1
                · rw [hact, hlast]; exact hqp.2.2.2
              · refine Sigma.ext (by ext i; simp) ?_
                apply heq_of_eq
                simp
          have hfiber_le : ∀ z' ∈ Pref, (fiber z').card * S.card ≤ S.card ^ ε := by
            intro z' _
            by_cases hli : LinearIndependent K (activeDiffs msgPref z')
            · let W := Submodule.span K (Set.range (activeDiffs msgPref z'))
              have hfinW : Module.finrank K W = k := by
                rw [finrank_span_eq_card hli, Fintype.card_fin]
              let projW : W →ₗ[K] (Fin d → K) × K := (activeMsgProj K d ε).domRestrict W
              have hrange_top : LinearMap.range projW = ⊤ := by
                apply Submodule.eq_top_of_finrank_eq
                have hli_proj := canonicalDistinctMultiMsg_msgProj_linearIndependent
                  (K := K) (ε := ε) (n := k) (k := d + 1) hd le_rfl hkd z'
                have hle_range :
                    Submodule.span K (Set.range fun i : Fin (d + 1) ↦
                      activeMsgProj K d ε (activeDiffs msgPref z' ⟨i.val, by omega⟩)) ≤
                      LinearMap.range projW := by
                  rw [Submodule.span_le]
                  rintro _ ⟨i, rfl⟩
                  exact ⟨⟨activeDiffs msgPref z' ⟨i.val, by omega⟩,
                    Submodule.subset_span ⟨⟨i.val, by omega⟩, rfl⟩⟩, rfl⟩
                have hge : d + 1 ≤ Module.finrank K (LinearMap.range projW) := by
                  have hcard : Module.finrank K ↥(Submodule.span K (Set.range fun i : Fin (d + 1) ↦
                      activeMsgProj K d ε (activeDiffs msgPref z' ⟨i.val, by omega⟩))) = d + 1 := by
                    rw [finrank_span_eq_card hli_proj, Fintype.card_fin]
                  exact hcard ▸ Submodule.finrank_mono hle_range
                have htop : Module.finrank K ((Fin d → K) × K) = d + 1 := by
                  simp [Module.finrank_prod]
                have hle : Module.finrank K (LinearMap.range projW) ≤ d + 1 :=
                  htop ▸ Submodule.finrank_le _
                omega
              have hrn := LinearMap.finrank_range_add_finrank_ker projW
              rw [hrange_top, finrank_top, hfinW] at hrn
              have hfin_cod : Module.finrank K ((Fin d → K) × K) = d + 1 := by
                simp [Module.finrank_prod]
              rw [hfin_cod] at hrn
              have hker_eq :
                  Module.finrank K ↥(W ⊓ LinearMap.range (activeNonceIn K d ε)) =
                    Module.finrank K (LinearMap.ker projW) := by
                rw [← ker_activeMsgProj_eq_range_activeNonceIn]
                have heq : (W ⊓ LinearMap.ker (activeMsgProj K d ε)) =
                    (LinearMap.ker projW).map W.subtype := by
                  ext x
                  simp only [Submodule.mem_inf, LinearMap.mem_ker, Submodule.mem_map,
                    Submodule.coe_subtype, projW, LinearMap.domRestrict_apply]
                  constructor
                  · rintro ⟨hxW, hxker⟩
                    exact ⟨⟨x, hxW⟩, hxker, rfl⟩
                  · rintro ⟨⟨x, hxW⟩, hxker, rfl⟩
                    exact ⟨hxW, hxker⟩
                rw [heq]
                exact (Submodule.equivMapOfInjective W.subtype
                  Subtype.val_injective _).finrank_eq.symm
              have hker_lt : Module.finrank K ↥(W ⊓ LinearMap.range (activeNonceIn K d ε)) < ε := by
                omega
              rcases exists_linearFunctional_nonzero_on_nonce W hker_lt with ⟨φ, hφ_nonce, hφW⟩
              let c₀ : K := φ (diffActive (msg (Fin.last (k + 1))) (msg (Fin.last k).castSucc)
                0 (z' (Fin.last k)))
              have hsubf : fiber z' ⊆ (vecFinset S ε).filter fun y ↦
                  (φ.comp (activeNonceIn K d ε)) y + c₀ = 0 := by
                intro y hy
                simp only [fiber, Finset.mem_filter] at hy ⊢
                refine ⟨hy.1, ?_⟩
                have hsplit : diffActive (msg (Fin.last (k + 1))) (msg (Fin.last k).castSucc)
                    y (z' (Fin.last k)) =
                    activeNonceIn K d ε y +
                      diffActive (msg (Fin.last (k + 1))) (msg (Fin.last k).castSucc)
                        0 (z' (Fin.last k)) := by
                  refine Prod.ext ?_ (Prod.ext ?_ ?_)
                  · simp
                  · simp
                  · ext t; simp [sub_eq_add_neg]
                have h0 : φ (diffActive (msg (Fin.last (k + 1))) (msg (Fin.last k).castSucc)
                    y (z' (Fin.last k))) = 0 := hφW _ hy.2.2
                rw [hsplit, map_add] at h0
                exact h0
              exact (Nat.mul_le_mul_right S.card (Finset.card_le_card hsubf)).trans
                (card_filter_linearFunctional_add_eq_zero_le S hφ_nonce c₀)
            · have hempty : fiber z' = ∅ := by
                rw [Finset.filter_eq_empty_iff]
                intro y _ h; exact hli h.1
              simp [hempty]
          rw [hB2_eq, Finset.sum_mul]
          calc ∑ z' ∈ Pref, (fiber z').card * S.card
              ≤ ∑ _z' ∈ Pref, S.card ^ ε := Finset.sum_le_sum hfiber_le
            _ = Pref.card * S.card ^ ε := by simp
            _ = S.card ^ ((k + 2) * ε) := by
                simp only [Pref, card_tupleVecFinset, ← pow_add]
                congr 1; ring
        have hcard_union : B.card ≤ B₁.card + B₂.card :=
          (Finset.card_le_card hsub).trans (Finset.card_union_le B₁ B₂)
        have hsub_step : k - (d + 1) + 1 = k + 1 - (d + 1) := by omega
        calc B.card * S.card
            ≤ (B₁.card + B₂.card) * S.card := Nat.mul_le_mul_right S.card hcard_union
          _ = B₁.card * S.card + B₂.card * S.card := Nat.add_mul _ _ _
          _ ≤ (k - (d + 1)) * S.card ^ ((k + 2) * ε) + S.card ^ ((k + 2) * ε) :=
              Nat.add_le_add hB1_bound hB2_bound
          _ = (k - (d + 1) + 1) * S.card ^ ((k + 2) * ε) := by ring
          _ = (k + 1 - (d + 1)) * S.card ^ ((k + 2) * ε) := by rw [hsub_step]

/-- **Fixed distinct message (`canonicalDistinctMultiMsg`) + random nonce dependence count on an
arbitrary length-`(n + 1)` tuple**: for `1 ≤ d`, `k ≤ d + 1 + ε`, and `k ≤ n`, the fraction of
nonce tuples `z ∈ (S^ε)^{n+1}` whose first `k` active differences are linearly dependent is at
most `(k - (d + 1)) / #S`. -/
theorem card_dependent_fixedMsg_firstDiffs_le [NeZero (2 : K)] {d ε n k : ℕ}
    (hd : 1 ≤ d) (hk : k ≤ d + 1 + ε) (hn : k ≤ n) (S : Finset K) :
    (by classical exact
      ((tupleVecFinset S (n + 1) ε).filter fun z ↦
        ¬ LinearIndependent K (fun i : Fin k ↦
          activeDiffs (canonicalDistinctMultiMsg K d (n + 1)) z ⟨i.val, by omega⟩)).card) *
        S.card ≤
      (k - (d + 1)) * S.card ^ ((n + 1) * ε) := by
  classical
  have hmsg_eq : ∀ i : Fin (k + 1),
      canonicalDistinctMultiMsg K d (n + 1) ⟨i.val, by omega⟩ =
        canonicalDistinctMultiMsg K d (k + 1) i := fun i ↦
    canonicalDistinctMultiMsg_cast_val K i (by omega)
  have hbij :
      ((tupleVecFinset S (n + 1) ε).filter fun z ↦
        ¬ LinearIndependent K (fun i : Fin k ↦
          activeDiffs (canonicalDistinctMultiMsg K d (n + 1)) z ⟨i.val, by omega⟩)).card =
      ((tupleVecFinset S (k + 1) ε).filter fun z' ↦
        ¬ LinearIndependent K (activeDiffs (canonicalDistinctMultiMsg K d (k + 1)) z')).card *
        (tupleVecFinset S (n - k) ε).card := by
    rw [← Finset.card_product]
    refine Finset.card_bij
      (fun z _ ↦
        (fun i : Fin (k + 1) ↦ z ⟨i.val, by omega⟩,
         fun j : Fin (n - k) ↦ z ⟨k + 1 + j.val, by omega⟩))
      ?_ ?_ ?_
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_product, mem_tupleVecFinset] at hz ⊢
      refine ⟨⟨fun i ↦ hz.1 _, ?_⟩, fun j ↦ hz.1 _⟩
      have hact : (fun i : Fin k ↦
          activeDiffs (canonicalDistinctMultiMsg K d (n + 1)) z ⟨i.val, by omega⟩) =
          activeDiffs (canonicalDistinctMultiMsg K d (k + 1))
            (fun i : Fin (k + 1) ↦ z ⟨i.val, by omega⟩) := by
        ext i : 1
        simp only [activeDiffs_apply]
        have hs : (⟨i.val, by omega⟩ : Fin n).succ = ⟨i.succ.val, by omega⟩ := by ext; simp
        have hc : (⟨i.val, by omega⟩ : Fin n).castSucc = ⟨i.castSucc.val, by omega⟩ := by
          ext; simp
        rw [hs, hc, hmsg_eq, hmsg_eq]
      rw [← hact]
      exact hz.2
    · intro z₁ _ z₂ _ hEq
      have h1 := congrArg Prod.fst hEq
      have h2 := congrArg Prod.snd hEq
      ext i t
      by_cases hi : i.val < k + 1
      · exact congrFun (congrFun h1 ⟨i.val, hi⟩) t
      · have hi' : i.val - (k + 1) < n - k := by omega
        have heq : (⟨k + 1 + (i.val - (k + 1)), by omega⟩ : Fin (n + 1)) = i := by
          ext; dsimp; omega
        have := congrFun (congrFun h2 ⟨i.val - (k + 1), hi'⟩) t
        simpa [heq] using this
    · intro qt hqt
      simp only [Finset.mem_product, Finset.mem_filter, mem_tupleVecFinset] at hqt
      let z : Fin (n + 1) → Fin ε → K := fun i ↦
        if hi : i.val < k + 1 then qt.1 ⟨i.val, hi⟩ else qt.2 ⟨i.val - (k + 1), by omega⟩
      refine ⟨z, ?_, ?_⟩
      · simp only [Finset.mem_filter, mem_tupleVecFinset]
        refine ⟨fun i ↦ ?_, ?_⟩
        · dsimp only [z]; split_ifs with hi
          · exact hqt.1.1 _
          · exact hqt.2 _
        have hact : (fun i : Fin k ↦
            activeDiffs (canonicalDistinctMultiMsg K d (n + 1)) z ⟨i.val, by omega⟩) =
            activeDiffs (canonicalDistinctMultiMsg K d (k + 1)) qt.1 := by
          ext i : 1
          simp only [activeDiffs_apply]
          have hs : (⟨i.val, by omega⟩ : Fin n).succ = ⟨i.succ.val, by omega⟩ := by ext; simp
          have hc : (⟨i.val, by omega⟩ : Fin n).castSucc = ⟨i.castSucc.val, by omega⟩ := by
            ext; simp
          rw [hs, hc, hmsg_eq, hmsg_eq]
          simp only [z, i.succ.isLt, i.castSucc.isLt, ↓reduceDIte]
        rw [hact]
        exact hqt.1.2
      · refine Prod.ext ?_ ?_
        · ext i t; simp only [z, i.isLt, ↓reduceDIte]
        · ext j t
          have hnot : ¬ k + 1 + j.val < k + 1 := by omega
          simp only [z, hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
  rw [hbij, card_tupleVecFinset]
  have hbase := card_dependent_fixedMsg_diffs_le (K := K) (d := d) (ε := ε) (k := k) hd hk S
  have hexp : (k + 1) * ε + (n - k) * ε = (n + 1) * ε := by
    have : k + 1 + (n - k) = n + 1 := by omega
    calc (k + 1) * ε + (n - k) * ε = (k + 1 + (n - k)) * ε := by ring
      _ = (n + 1) * ε := by rw [this]
  calc ((tupleVecFinset S (k + 1) ε).filter fun z' ↦
          ¬ LinearIndependent K (activeDiffs (canonicalDistinctMultiMsg K d (k + 1)) z')).card *
          S.card ^ ((n - k) * ε) * S.card
      = (((tupleVecFinset S (k + 1) ε).filter fun z' ↦
          ¬ LinearIndependent K (activeDiffs (canonicalDistinctMultiMsg K d (k + 1)) z')).card *
          S.card) * S.card ^ ((n - k) * ε) := by ring
    _ ≤ ((k - (d + 1)) * S.card ^ ((k + 1) * ε)) * S.card ^ ((n - k) * ε) :=
        Nat.mul_le_mul_right _ hbase
    _ = (k - (d + 1)) * S.card ^ ((n + 1) * ε) := by
        rw [mul_assoc, ← pow_add, hexp]

/-- **Random pairwise-distinct message + random nonce dependence count** (`main.tex:153`):
restricting the random message pool to `distinctMsgFinset S (n + 1) d` yields at most the same
absolute number of bad pairs, hence at most `2k * #S^((n+1)(d+ε) - 1)` bad pairs out of
`(#S^d).descFactorial (n + 1) * #S^((n+1)ε)`. -/
theorem card_dependent_random_distinct_firstDiffs_le [NeZero (2 : K)] {d ε n k : ℕ}
    (hd : 1 ≤ d) (hk : k ≤ d + 1 + ε) (hn : k ≤ n) (S : Finset K) :
    (by classical exact
      ((distinctMsgFinset S (n + 1) d ×ˢ tupleVecFinset S (n + 1) ε).filter fun p ↦
        ¬ LinearIndependent K (fun i : Fin k ↦ activeDiffs p.1 p.2 ⟨i.val, by omega⟩)).card) *
        S.card ≤
      2 * k * S.card ^ ((n + 1) * (d + ε)) := by
  classical
  have hsub :
      ((distinctMsgFinset S (n + 1) d ×ˢ tupleVecFinset S (n + 1) ε).filter fun p ↦
        ¬ LinearIndependent K (fun i : Fin k ↦ activeDiffs p.1 p.2 ⟨i.val, by omega⟩)) ⊆
      ((tupleVecFinset S (n + 1) d ×ˢ tupleVecFinset S (n + 1) ε).filter fun p ↦
        ¬ LinearIndependent K (fun i : Fin k ↦ activeDiffs p.1 p.2 ⟨i.val, by omega⟩)) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, mem_distinctMsgFinset] at hp ⊢
    exact ⟨⟨hp.1.1.1, hp.1.2⟩, hp.2⟩
  exact (Nat.mul_le_mul_right S.card (Finset.card_le_card hsub)).trans
    (card_dependent_random_firstDiffs_le hd hk hn S)

end SequentialDependenceBounds

end Papers.arxiv_2403_09080
