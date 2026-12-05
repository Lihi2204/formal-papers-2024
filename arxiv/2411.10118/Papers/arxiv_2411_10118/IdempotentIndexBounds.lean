module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Surender K. Jain, André Leroy, Ajit Iqbal
   Singh, "Products of Idempotents in Banach Algebras of Operators", arXiv:2411.10118
   (arXiv:2411.10118v1), https://arxiv.org/abs/2411.10118v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.BanachUniversality.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Papers.arxiv_2411_10118.RangeIndexedIdempotents

/-!
# Idempotent Index Strata, Upper-Triangular Bounds, and Lower-Range Idempotent Classification

This module formalizes Section 3.1 (Definition 3.4, Remarks 3.5, Theorem 3.6, Lemma 3.7,
Remark 3.8, and Remark 3.9) of Surender K. Jain, André Leroy, and Ajit Iqbal Singh,
*Products of Idempotents in Banach Algebras of Operators* (`arXiv:2411.10118v1`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2411_10118.exists_minimalIdempotentFactorization_of_mem_properIdempotentProducts`,
  `Papers.arxiv_2411_10118.idempotentIndexStratum_add_subset_mul`,
  `Papers.arxiv_2411_10118.orthogonal_projections_mem_idempotentPow_two_notMem_stratum`,
  `Papers.arxiv_2411_10118.ring_idempotent_complement_annihilator`,
  `Papers.arxiv_2411_10118.exists_counterexample_remark_complement_annihilator_index`, and
  `Papers.arxiv_2411_10118.exists_l2_counterexample_remark_complement_annihilator_index`:
  minimal idempotent factorizations, stratum submultiplicativity $\mathcal{S}_{s+t} \subseteq
  \mathcal{S}_s \mathcal{S}_t$, orthogonal-projection witness for $\mathcal{S}_2 \neq
  \mathcal{E}^2$, ring-level right-annihilator perturbation bounds, and counterexamples on
  $\mathbb{C}^3$ and $\ell^2(\mathbb{N})$ to $ii(a) \le 1 + ii(b - a)$.
* `Papers.arxiv_2411_10118.blockOp_upper_mem_idempotentPow`,
  `Papers.arxiv_2411_10118.idempotentIndex_blockOp_upper_le`,
  `Papers.arxiv_2411_10118.exists_finDim_idempotentIndex_strict_lt`,
  `Papers.arxiv_2411_10118.exists_finDim_finite_idempotentIndex_strict_lt`, and
  `Papers.arxiv_2411_10118.exists_hilbert_idempotentIndex_strict_lt`: Theorem 3.6(i) and all
  three strict-inequality regimes (a), (b), (c) of Theorem 3.6(ii).
* `Papers.arxiv_2411_10118.not_adjacent_mem_subsemigroup_of_minimal`,
  `Papers.arxiv_2411_10118.adjacent_ranges_incomparable_of_minimal`,
  `Papers.arxiv_2411_10118.remark_incomparable_ranges_blockOp_mul`, and
  `Papers.arxiv_2411_10118.exists_idempotents_incomparable_ranges_mul_idempotent`: adjacent-factor
  obstructions (Lemma 3.7) and parametric/concrete failure of the converse (Remark 3.8).
* `Papers.arxiv_2411_10118.isIdempotentElem_and_right_le_range_iff`,
  `Papers.arxiv_2411_10118.exists_counterexample_remark_lower_range_eqns`,
  `Papers.arxiv_2411_10118.mem_idempotentsRangeLe_right_iff_exists`,
  `Papers.arxiv_2411_10118.mem_idempotentsRangeLe_right_iff_exists_range_le`, and
  `Papers.arxiv_2411_10118.mem_idempotentsWithRange_right_iff_exists`: transposed lower-range
  idempotent classifications and $\mathcal{E}_L$ right-zero semigroup law (Remark 3.9).

## Source correspondence

* Section 3.1 (`\ref{subsec:2}`, lines 682–859): `\label{rem:2}` (Definition 3.4), Remarks 3.5,
  Theorem 3.6, Lemma 3.7, Remark 3.8, and `\label{rem:5}` (Remark 3.9).

## Formalization Notes

* Remarks 3.5(vi) (lines 722–723 in `arXiv:2411.10118v1`): for $0 \neq a \in R$, an idempotent
  $q \neq 1$ with $q a = 0$, $q' = 1 - q$, and $b \in R$ satisfying $a = q' b$ (equivalently
  $q' c = 0$ for $c = b - a$), the valid inequality is $ii(a) \le 1 + ii(b)$
  (`ring_idempotent_complement_annihilator`) rather than the printed $ii(a) \le 1 + ii(c)$;
  refuted on $\mathbb{C}^3$ with $a \in \mathcal{F}$, $ii(a) = 3$, and $ii(b - a) = 1$
  (`exists_counterexample_remark_complement_annihilator_index`), and on $\ell^2(\mathbb{N})$ with
  $ii(a) = \infty$ and $ii(b - a) = 1$
  (`exists_l2_counterexample_remark_complement_annihilator_index`).
* Remark 3.9(i) (`\label{rem:5}`, lines 824–827 in `arXiv:2411.10118v1`): omits $T_2 = 0$; refuted
  on $\mathbb{C}^2$ by $Q = \begin{bmatrix} 0 & 1 \\ 0 & 1 \end{bmatrix}$
  (`exists_counterexample_remark_lower_range_eqns`) and repaired in
  `isIdempotentElem_and_right_le_range_iff`.
-/

public section

universe u

namespace Papers.arxiv_2411_10118

open Set Submodule ContinuousLinearMap
open scoped InnerProductSpace Matrix

private lemma ne_bot_of_mem_ne_zero {M : Type*} [AddCommMonoid M] [Module ℂ M]
    {p : Submodule ℂ M} {x : M} (hx : x ∈ p) (hx0 : x ≠ 0) : p ≠ ⊥ :=
  fun h => hx0 ((Submodule.mem_bot ℂ).mp (h ▸ hx))

/-! ### 1. Two-Dimensional Coordinate Fixture -/

section FinTwoFixture

private noncomputable def coordCLM {n : ℕ} (i : Fin n) :
    EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj i).comp
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => ℂ)).toContinuousLinearMap

@[simp] private lemma coordCLM_apply {n : ℕ} (i : Fin n) (x : EuclideanSpace ℂ (Fin n)) :
    coordCLM i x = x i := rfl

private noncomputable def finTwoProj :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (coordCLM 0).smulRight (EuclideanSpace.single 0 (1 : ℂ))

private lemma isIdempotentElem_finTwoProj : IsIdempotentElem finTwoProj := by
  ext x j; fin_cases j <;> simp [finTwoProj]

private noncomputable def finTwoK : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) :=
  LinearMap.range (finTwoProj : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))

private noncomputable def finTwoL : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) :=
  LinearMap.ker (finTwoProj : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))

private lemma finTwo_isTopCompl : finTwoK.IsTopCompl finTwoL :=
  isIdempotentElem_finTwoProj.isTopCompl

private lemma mem_finTwoK_e0 : EuclideanSpace.single 0 (1 : ℂ) ∈ finTwoK :=
  ⟨EuclideanSpace.single 0 (1 : ℂ), by ext j; fin_cases j <;> simp [finTwoProj]⟩

private lemma mem_finTwoL_e1 : EuclideanSpace.single 1 (1 : ℂ) ∈ finTwoL := by
  change finTwoProj (EuclideanSpace.single 1 (1 : ℂ)) = 0
  ext j; fin_cases j <;> simp [finTwoProj]

private lemma finTwo_isProperTopCompl : IsProperTopCompl finTwoK finTwoL := by
  refine isProperTopCompl_iff_left_proper.mpr ⟨?_, ?_, finTwo_isTopCompl⟩
  · refine ne_bot_of_mem_ne_zero mem_finTwoK_e0 fun h0 => ?_
    have h10 : ((EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) 0 : ℂ) = 0 := by simp [h0]
    simp at h10
  · intro htop
    have he₁K : EuclideanSpace.single (1 : Fin 2) (1 : ℂ) ∈ finTwoK := by rw [htop]; trivial
    have h0 : EuclideanSpace.single (1 : Fin 2) (1 : ℂ) = 0 :=
      (Submodule.mem_bot ℂ).mp (finTwo_isTopCompl.isCompl.inf_eq_bot ▸ ⟨he₁K, mem_finTwoL_e1⟩)
    have h11 : ((EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) 1 : ℂ) = 0 := by simp [h0]
    simp at h11

private noncomputable def finTwoSwapB : finTwoL →L[ℂ] finTwoK :=
  ((coordCLM 1).comp finTwoL.subtypeL).smulRight ⟨EuclideanSpace.single 0 (1 : ℂ), mem_finTwoK_e0⟩

private lemma finTwoSwapB_ne_zero : finTwoSwapB ≠ 0 := by
  intro h0
  have h1 : (finTwoSwapB ⟨EuclideanSpace.single 1 (1 : ℂ), mem_finTwoL_e1⟩ :
      EuclideanSpace ℂ (Fin 2)) 0 = 0 := by simp [h0]
  simp [finTwoSwapB] at h1

private lemma finTwo_isComplementedSubspaceIso :
    ContinuousLinearMap.IsComplementedSubspaceIso ℂ finTwoK finTwoL := by
  let J : finTwoK →L[ℂ] finTwoL :=
    ((coordCLM 0).comp finTwoK.subtypeL).smulRight
      ⟨EuclideanSpace.single 1 (1 : ℂ), mem_finTwoL_e1⟩
  refine ContinuousLinearMap.isComplementedSubspaceIso_iff.mpr ⟨J, finTwoSwapB, ?_⟩
  ext ⟨x, y, rfl⟩ j; fin_cases j <;> simp [J, finTwoSwapB, finTwoProj]

end FinTwoFixture

/-! ### 2. Idempotent Index Strata and Upper-Triangular Bounds (Remarks 3.5 & Theorem 3.6) -/

section IndexStrataAndTheorem36

private lemma list_ofFn_add_split {α : Type*} {s t : ℕ} (f : Fin (s + t) → α) :
    List.ofFn f =
      List.ofFn (fun i : Fin s => f (Fin.castAdd t i)) ++
        List.ofFn (fun j : Fin t => f (Fin.natAdd s j)) := by
  apply List.ext_getElem (by simp); intro k hk₁ hk₂; rw [List.getElem_ofFn]
  by_cases hks : k < s
  · rw [List.getElem_append_left (by simpa using hks), List.getElem_ofFn]; rfl
  · rw [List.getElem_append_right (by simpa using Nat.not_lt.mp hks), List.getElem_ofFn]
    simp only [List.length_ofFn]; congr 1; ext; simp [Nat.add_sub_of_le (Nat.not_lt.mp hks)]

/-- Every non-idempotent element of `properIdempotentProducts` admits a minimal idempotent
factorization of length `t ≥ 2`. -/
theorem exists_minimalIdempotentFactorization_of_mem_properIdempotentProducts
    {R : Type*} [Semiring R] {a : R}
    (ha : a ∈ properIdempotentProducts R) (ha_idem : ¬ IsIdempotentElem a) :
    ∃ t : ℕ, 2 ≤ t ∧ ∃ Q : Fin t → R,
      IsMinimalIdempotentFactorization a Q ∧ a ∈ idempotentIndexStratum R t := by
  have hne_top := idempotentIndex_ne_top_iff.mpr (mem_properIdempotentProducts_iff.mp ha).1
  have h2 : 2 ≤ idempotentIndex a := two_le_idempotentIndex_iff.mpr ha_idem
  cases h_idx : idempotentIndex a with
  | top => exact absurd h_idx hne_top
  | coe t =>
    rw [h_idx] at h2
    have ht2 : 2 ≤ t := by exact_mod_cast h2
    have ht1 : 1 ≤ t := by omega
    obtain ⟨f, hf, hprod⟩ := mem_idempotentPow_iff.mp ((idempotentIndex_eq_nat_iff ht1).mp h_idx).1
    exact ⟨t, ht2, f, isMinimalIdempotentFactorization_iff.mpr ⟨ht1, hf, hprod, h_idx⟩,
      mem_idempotentIndexStratum_iff.mpr ⟨ht1, h_idx⟩⟩

/-- Submultiplicative decomposition $\mathcal{S}_{s + t} \subseteq \mathcal{S}_s \cdot
\mathcal{S}_t$ for `1 ≤ s` and `1 ≤ t`. -/
theorem idempotentIndexStratum_add_subset_mul {M : Type*} [Monoid M] {s t : ℕ}
    (hs : 1 ≤ s) (ht : 1 ≤ t) :
    idempotentIndexStratum M (s + t) ⊆
      Set.image2 (· * ·) (idempotentIndexStratum M s) (idempotentIndexStratum M t) := by
  intro a ha
  obtain ⟨-, ha_idx⟩ := mem_idempotentIndexStratum_iff.mp ha
  obtain ⟨f, hf, hprod⟩ :=
    mem_idempotentPow_iff.mp ((idempotentIndex_eq_nat_iff (by omega)).mp ha_idx).1
  let f₁ : Fin s → M := fun i => f (Fin.castAdd t i)
  let f₂ : Fin t → M := fun j => f (Fin.natAdd s j)
  let b : M := (List.ofFn f₁).prod; let c : M := (List.ofFn f₂).prod
  have hbc : b * c = a := by rw [← hprod, list_ofFn_add_split f, List.prod_append]
  have hb_le := idempotentIndex_le_of_mem_idempotentPow hs
    (mem_idempotentPow_iff.mpr ⟨f₁, fun _ => hf _, rfl⟩)
  have hc_le := idempotentIndex_le_of_mem_idempotentPow ht
    (mem_idempotentPow_iff.mpr ⟨f₂, fun _ => hf _, rfl⟩)
  have hsum_le : ((s + t : ℕ) : ℕ∞) ≤ idempotentIndex b + idempotentIndex c := by
    rw [← ha_idx, ← hbc]; exact idempotentIndex_mul_le b c
  cases hb_eq : idempotentIndex b with
  | top => rw [hb_eq] at hb_le; exact absurd hb_le (not_le_of_gt (ENat.natCast_lt_top s))
  | coe u =>
    cases hc_eq : idempotentIndex c with
    | top => rw [hc_eq] at hc_le; exact absurd hc_le (not_le_of_gt (ENat.natCast_lt_top t))
    | coe v =>
      rw [hb_eq] at hb_le hsum_le; rw [hc_eq] at hc_le hsum_le
      have hu : u ≤ s := Nat.cast_le.mp hb_le
      have hv : v ≤ t := Nat.cast_le.mp hc_le
      have huv : s + t ≤ u + v := by exact_mod_cast hsum_le
      obtain ⟨rfl, rfl⟩ : u = s ∧ v = t := by omega
      exact ⟨b, mem_idempotentIndexStratum_iff.mpr ⟨hs, hb_eq⟩,
        c, mem_idempotentIndexStratum_iff.mpr ⟨ht, hc_eq⟩, hbc⟩

/-- Two nonzero mutually orthogonal projections on a Hilbert space multiply to `0 ∈ ℰ² \ 𝒮₂`,
witnessing $\mathcal{S}_2 \neq \mathcal{E}^2$. -/
theorem orthogonal_projections_mem_idempotentPow_two_notMem_stratum {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {K₁ K₂ : Submodule ℂ H}
    [K₁.HasOrthogonalProjection] [K₂.HasOrthogonalProjection]
    (hK₁ : K₁ ≠ ⊥) (hK₂ : K₂ ≠ ⊥) (horth : K₁ ≤ K₂ᗮ) :
    K₁.starProjection ≠ 0 ∧ K₂.starProjection ≠ 0 ∧
      (K₁.starProjection * K₂.starProjection : H →L[ℂ] H) = 0 ∧
      (K₁.starProjection * K₂.starProjection : H →L[ℂ] H) ∈ idempotentPow (H →L[ℂ] H) 2 ∧
      (K₁.starProjection * K₂.starProjection : H →L[ℂ] H) ∉
        idempotentIndexStratum (H →L[ℂ] H) 2 := by
  obtain ⟨v₁, hv₁, hv₁0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK₁
  obtain ⟨v₂, hv₂, hv₂0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK₂
  have hP₁_ne : (K₁.starProjection : H →L[ℂ] H) ≠ 0 := fun h0 =>
    hv₁0 ((Submodule.starProjection_eq_self_iff.mpr hv₁).symm.trans (by simp [h0]))
  have hP₂_ne : (K₂.starProjection : H →L[ℂ] H) ≠ 0 := fun h0 =>
    hv₂0 ((Submodule.starProjection_eq_self_iff.mpr hv₂).symm.trans (by simp [h0]))
  have hmul : (K₁.starProjection * K₂.starProjection : H →L[ℂ] H) = 0 := by
    ext x
    change K₁.starProjection (K₂.starProjection x) = 0
    rw [Submodule.starProjection_apply_eq_zero_iff]
    intro y hy
    rw [← inner_conj_symm, horth hy _ (Submodule.starProjection_apply_mem K₂ x), map_zero]
  have hidem₁ : IsIdempotentElem (K₁.starProjection : H →L[ℂ] H) :=
    Submodule.isIdempotentElem_starProjection K₁
  have hidem₂ : IsIdempotentElem (K₂.starProjection : H →L[ℂ] H) :=
    Submodule.isIdempotentElem_starProjection K₂
  refine ⟨hP₁_ne, hP₂_ne, hmul, mem_idempotentPow_two_iff.mpr ⟨_, _, hidem₁, hidem₂, rfl⟩, ?_⟩
  rw [hmul, mem_idempotentIndexStratum_iff]
  rintro ⟨-, hidx⟩
  rw [IsIdempotentElem.idempotentIndex_eq_one IsIdempotentElem.zero] at hidx
  exact absurd hidx (by decide)

/-- Ring-theoretic right-annihilator perturbation identities for complementary idempotents `q` and
`1 - q`. -/
theorem ring_idempotent_complement_annihilator {R : Type*} [Ring R] {q : R}
    (hq : IsIdempotentElem q) (a b : R) :
    IsIdempotentElem (1 - q) ∧
      (q * a = 0 ↔ a = (1 - q) * a) ∧
      (q * a = 0 → (a = (1 - q) * b ↔ (1 - q) * (b - a) = 0)) ∧
      (a = (1 - q) * b → idempotentIndex a ≤ 1 + idempotentIndex b) := by
  have h1q : IsIdempotentElem (1 - q) := hq.one_sub
  have hqa : q * a = 0 ↔ a = (1 - q) * a := by
    rw [sub_mul, one_mul]; exact ⟨fun h => by rw [h, sub_zero], fun h => sub_eq_self.mp h.symm⟩
  refine ⟨h1q, hqa, fun hqa0 => ?_, fun hab => ?_⟩
  · rw [mul_sub, ← hqa.mp hqa0, sub_eq_zero, eq_comm]
  · rw [hab, ← IsIdempotentElem.idempotentIndex_eq_one h1q]; exact idempotentIndex_mul_le _ b

private noncomputable def finThreeNilpotent :
    EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
  (coordCLM (1 : Fin 3)).smulRight (EuclideanSpace.single 0 (1 : ℂ)) +
    (coordCLM 2).smulRight (EuclideanSpace.single 1 (1 : ℂ))

private lemma idempotentIndex_finThreeNilpotent : idempotentIndex finThreeNilpotent = 3 := by
  let e₀ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 0 (1 : ℂ)
  let e₁ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 1 (1 : ℂ)
  let e₂ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 2 (1 : ℂ)
  let F₀ : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
    (coordCLM (0 : Fin 3)).smulRight e₀ + (coordCLM 1).smulRight e₁
  let F₁ : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
    (coordCLM (0 : Fin 3)).smulRight e₀ + (coordCLM 2).smulRight (e₁ + e₂)
  let F₂ : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
    (coordCLM (1 : Fin 3)).smulRight (e₀ + e₁) + (coordCLM 2).smulRight e₂
  have hF₀ : IsIdempotentElem F₀ := by ext x j; fin_cases j <;> simp [F₀, e₀, e₁]
  have hF₁ : IsIdempotentElem F₁ := by ext x j; fin_cases j <;> simp [F₁, e₀, e₁, e₂]
  have hF₂ : IsIdempotentElem F₂ := by ext x j; fin_cases j <;> simp [F₂, e₀, e₁, e₂]
  have hN_pow3 :
      finThreeNilpotent ∈
        idempotentPow (EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) 3 := by
    refine mem_idempotentPow_iff.mpr ⟨![F₀, F₁, F₂], fun i => by fin_cases i <;> assumption, ?_⟩
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
    ext x j; fin_cases j <;> simp [F₀, F₁, F₂, finThreeNilpotent, e₀, e₁, e₂]
  have hN_not_idem : ¬ IsIdempotentElem finThreeNilpotent := fun hN => by
    have hk := congrArg (fun M : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) =>
      M e₂ 0) hN.eq
    simp [finThreeNilpotent, e₂] at hk
  have hN_not_pow2 :
      finThreeNilpotent ∉
        idempotentPow (EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) 2 := by
    rw [mem_idempotentPow_two_iff]
    rintro ⟨Q₁, Q₂, hQ₁, hQ₂, hmul⟩
    have hQ₂_ker : Q₂ (e₁ - Q₂ e₁) = 0 := by
      rw [map_sub]; change Q₂ e₁ - (Q₂ * Q₂) e₁ = 0; rw [hQ₂.eq, sub_self]
    have hN_ker : finThreeNilpotent (e₁ - Q₂ e₁) = 0 := by
      rw [← hmul]; change Q₁ (Q₂ (e₁ - Q₂ e₁)) = 0; rw [hQ₂_ker, map_zero]
    have hQ₂_1 : Q₂ e₁ 1 = 1 := by
      have h := congrArg (fun v : EuclideanSpace ℂ (Fin 3) => v 0) hN_ker
      simp [finThreeNilpotent, e₁] at h; linear_combination -h
    have hQ₂_2 : Q₂ e₁ 2 = 0 := by
      have h := congrArg (fun v : EuclideanSpace ℂ (Fin 3) => v 1) hN_ker
      simpa [finThreeNilpotent, e₁] using h
    have hQ₂_eq : Q₂ e₁ = (Q₂ e₁ 0) • e₀ + e₁ := by
      ext j; fin_cases j <;> simp [e₀, e₁, hQ₂_1, hQ₂_2]
    have hNe₁ : finThreeNilpotent e₁ = e₀ := by
      ext j; fin_cases j <;> simp [finThreeNilpotent, e₀, e₁]
    have hNe₂ : finThreeNilpotent e₂ = e₁ := by
      ext j; fin_cases j <;> simp [finThreeNilpotent, e₁, e₂]
    have hQ₁_e₀ : Q₁ e₀ = e₀ := by
      calc Q₁ e₀ = Q₁ (finThreeNilpotent e₁) := by rw [hNe₁]
        _ = (Q₁ * Q₁) (Q₂ e₁) := by rw [← hmul]; rfl
        _ = finThreeNilpotent e₁ := by rw [hQ₁.eq, ← hmul]; rfl
        _ = e₀ := hNe₁
    have hQ₁_e₁ : Q₁ e₁ = e₁ := by
      calc Q₁ e₁ = Q₁ (finThreeNilpotent e₂) := by rw [hNe₂]
        _ = (Q₁ * Q₁) (Q₂ e₂) := by rw [← hmul]; rfl
        _ = finThreeNilpotent e₂ := by rw [hQ₁.eq, ← hmul]; rfl
        _ = e₁ := hNe₂
    have heq : e₀ = (Q₂ e₁ 0) • e₀ + e₁ := by
      calc e₀ = finThreeNilpotent e₁ := hNe₁.symm
        _ = Q₁ (Q₂ e₁) := by rw [← hmul]; rfl
        _ = Q₁ ((Q₂ e₁ 0) • e₀ + e₁) := congrArg Q₁ hQ₂_eq
        _ = (Q₂ e₁ 0) • e₀ + e₁ := by rw [map_add, map_smul, hQ₁_e₀, hQ₁_e₁]
    have hbad := congrArg (fun v : EuclideanSpace ℂ (Fin 3) => v 1) heq
    simp [e₀, e₁] at hbad
  refine (idempotentIndex_eq_nat_iff (by decide : 1 ≤ 3)).mpr ⟨hN_pow3, fun s hs1 hst => ?_⟩
  have hs : s = 1 ∨ s = 2 := by omega
  rcases hs with rfl | rfl
  · rw [idempotentPow_one, mem_idempotents_iff]; exact hN_not_idem
  · exact hN_not_pow2

/-- Finite-dimensional counterexample on $\mathbb{C}^3$ showing that for $a \in \mathcal{F}$, a
nontrivial idempotent $q$ with $q a = 0$, and $b = a + q$, the identity $a = (1 - q) b$ with
$(1 - q)(b - a) = 0$ need not imply `idempotentIndex a ≤ 1 + idempotentIndex (b - a)`: here
`idempotentIndex a = 3` while `idempotentIndex (b - a) = 1`. -/
theorem exists_counterexample_remark_complement_annihilator_index :
    ∃ a q b : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3),
      a ≠ 0 ∧ a ∈ properIdempotentProducts _ ∧ IsIdempotentElem q ∧ q ≠ 0 ∧ q ≠ 1 ∧
        q * a = 0 ∧ b - a ≠ 0 ∧ (1 - q) * (b - a) = 0 ∧ a = (1 - q) * b ∧
        idempotentIndex a = 3 ∧ idempotentIndex (b - a) = 1 ∧
        ¬ (idempotentIndex a ≤ 1 + idempotentIndex (b - a)) := by
  let e₀ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 0 (1 : ℂ)
  let e₁ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 1 (1 : ℂ)
  let e₂ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 2 (1 : ℂ)
  let a := finThreeNilpotent
  let q : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
    (coordCLM (2 : Fin 3)).smulRight e₂
  let b := a + q
  have ha_idx : idempotentIndex a = 3 := idempotentIndex_finThreeNilpotent
  have ha_ne0 : a ≠ 0 := fun h0 => by
    have h := congrArg (fun M : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) =>
      M e₁ 0) h0
    simp [a, finThreeNilpotent, e₁] at h
  have ha_ne1 : a ≠ 1 := fun h1 => by
    have h := congrArg (fun M : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) =>
      M e₀ 0) h1
    simp [a, finThreeNilpotent, e₀] at h
  have ha_prop : a ∈ properIdempotentProducts _ :=
    mem_properIdempotentProducts_iff.mpr
      ⟨idempotentIndex_ne_top_iff.mp (by rw [ha_idx]; decide), ha_ne0, ha_ne1⟩
  have hq_idem : IsIdempotentElem q := by ext x j; fin_cases j <;> simp [q, e₂]
  have hq_ne0 : q ≠ 0 := fun h0 => by
    have h := congrArg (fun M : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) =>
      M e₂ 2) h0
    simp [q, e₂] at h
  have hq_ne1 : q ≠ 1 := fun h1 => by
    have h := congrArg (fun M : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) =>
      M e₀ 0) h1
    simp [q, e₀, e₂] at h
  have hqa : q * a = 0 := by
    ext x j; fin_cases j <;> simp [q, a, finThreeNilpotent, e₂]
  have hba : b - a = q := add_sub_cancel_left a q
  have h1q_ba : (1 - q) * (b - a) = 0 := by rw [hba, sub_mul, one_mul, hq_idem.eq, sub_self]
  have hab : a = (1 - q) * b :=
    ((ring_idempotent_complement_annihilator hq_idem a b).2.2.1 hqa).mpr h1q_ba
  have hba_idx : idempotentIndex (b - a) = 1 :=
    hba ▸ IsIdempotentElem.idempotentIndex_eq_one hq_idem
  refine ⟨a, q, b, ha_ne0, ha_prop, hq_idem, hq_ne0, hq_ne1, hqa, hba ▸ hq_ne0, h1q_ba, hab,
    ha_idx, hba_idx, ?_⟩
  rw [ha_idx, hba_idx]; decide

/-- Any injective continuous linear operator distinct from `1` has `idempotentIndex A = ⊤`. -/
theorem idempotentIndex_eq_top_of_injective_of_ne_one
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {A : X →L[ℂ] X}
    (h_inj : Function.Injective A) (h_ne_one : A ≠ 1) :
    idempotentIndex A = ⊤ := by
  rw [idempotentIndex_eq_top_iff]; intro hS
  have hA0 : A ≠ 0 := by
    rintro rfl; refine h_ne_one (ContinuousLinearMap.ext fun x => ?_)
    have hx0 : x = 0 := h_inj (show (0 : X →L[ℂ] X) x = (0 : X →L[ℂ] X) 0 by simp)
    simp [hx0]
  obtain ⟨p, hp, Q, hQ, hprod⟩ := exists_nontrivial_factors_of_mem_properIdempotentProducts
    (mem_properIdempotentProducts_iff.mpr ⟨hS, hA0, h_ne_one⟩)
  let L := List.ofFn Q
  have hL_ne : L ≠ [] := List.ne_nil_of_length_pos (by simp [L]; omega)
  let qLast : X →L[ℂ] X := L.getLast hL_ne
  obtain ⟨j, hj⟩ := List.mem_ofFn.mp (List.getLast_mem hL_ne)
  have hqj : qLast = Q j := hj.symm
  have hlast_idem : IsIdempotentElem qLast := hqj ▸ (hQ j).1
  have hlast_ne1 : qLast ≠ 1 := hqj ▸ (hQ j).2.2
  have hA_mul : L.dropLast.prod * qLast = A := by
    rw [← hprod, show List.ofFn Q = L from rfl]
    conv_rhs => rw [← List.dropLast_append_getLast hL_ne, List.prod_append, List.prod_singleton]
  have hex : ∃ v : X, qLast v ≠ v := by
    by_contra hall; push Not at hall; exact hlast_ne1 (ContinuousLinearMap.ext hall)
  obtain ⟨v, hv⟩ := hex
  let w : X := v - qLast v
  have hq2 : qLast (qLast v) = qLast v := DFunLike.congr_fun hlast_idem v
  have hqw : qLast w = 0 := by simp [w, map_sub, hq2]
  have hAw : A w = 0 := by
    rw [← hA_mul]; change L.dropLast.prod (qLast w) = 0; rw [hqw, map_zero]
  exact sub_ne_zero.mpr hv.symm (h_inj (hAw.trans (map_zero A).symm))

private noncomputable def unilateralRightShift :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  let bStd : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := default
  let hv := bStd.orthonormal.comp Nat.succ Nat.succ_injective
  hv.orthogonalFamily.linearIsometry.toContinuousLinearMap

private lemma unilateralRightShift_props :
    Function.Injective unilateralRightShift ∧ unilateralRightShift ≠ 1 := by
  let bStd : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := default
  have hv : Orthonormal ℂ (fun n : ℕ => bStd (n + 1)) :=
    bStd.orthonormal.comp Nat.succ Nat.succ_injective
  refine ⟨hv.orthogonalFamily.linearIsometry.injective, fun h1 => ?_⟩
  have h_e0 : unilateralRightShift (bStd 0) = bStd 1 := by
    have h0 : bStd 0 = lp.single 2 0 (1 : ℂ) := (bStd.repr_symm_single 0).symm
    rw [h0]; change hv.orthogonalFamily.linearIsometry (lp.single 2 0 (1 : ℂ)) = bStd 1
    rw [OrthogonalFamily.linearIsometry_apply_single]; simp
  exact bStd.orthonormal.linearIndependent.injective.ne (by decide : (1 : ℕ) ≠ 0)
    (h_e0 ▸ DFunLike.congr_fun h1 (bStd 0))

/-- Infinite-dimensional Hilbert-space counterexample on $\ell^2(\mathbb{N})$ via the unilateral
right shift $a$ and rank-one orthogonal projection $q$ onto the first basis vector: $q a = 0$,
$a = (1 - q) b$, and $(1 - q)(b - a) = 0$ for $b = a + q$, yet `idempotentIndex a = ⊤` while
`idempotentIndex (b - a) = 1`. -/
theorem exists_l2_counterexample_remark_complement_annihilator_index :
    ∃ a q b : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      a ≠ 0 ∧ a ≠ 1 ∧ IsIdempotentElem q ∧ q ≠ 0 ∧ q ≠ 1 ∧
        q * a = 0 ∧ b - a ≠ 0 ∧ (1 - q) * (b - a) = 0 ∧ a = (1 - q) * b ∧
        idempotentIndex a = ⊤ ∧ idempotentIndex (b - a) = 1 ∧
        ¬ (idempotentIndex a ≤ 1 + idempotentIndex (b - a)) := by
  let bStd : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := default
  have hv : Orthonormal ℂ (fun n : ℕ => bStd (n + 1)) :=
    bStd.orthonormal.comp Nat.succ Nat.succ_injective
  let a := unilateralRightShift
  let q : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := (ℂ ∙ bStd 0).starProjection
  let b := a + q
  have ⟨ha_inj, ha_ne1⟩ := unilateralRightShift_props
  have ha_idx : idempotentIndex a = ⊤ := idempotentIndex_eq_top_of_injective_of_ne_one ha_inj ha_ne1
  have hb0_ne : bStd 0 ≠ 0 := bStd.orthonormal.ne_zero 0
  have hb1_ne : bStd 1 ≠ 0 := bStd.orthonormal.ne_zero 1
  have ha_bstd : ∀ n : ℕ, a (bStd n) = bStd (n + 1) := fun n => by
    rw [(bStd.repr_symm_single n).symm]
    change hv.orthogonalFamily.linearIsometry (lp.single 2 n (1 : ℂ)) = bStd (n + 1)
    rw [OrthogonalFamily.linearIsometry_apply_single]; simp
  have ha_ne0 : a ≠ 0 := fun h0 =>
    hb1_ne ((ha_bstd 0).symm.trans (by change a (bStd 0) = 0; rw [h0, zero_apply]))
  have hq_idem : IsIdempotentElem q := Submodule.isIdempotentElem_starProjection _
  have hq_ne0 : q ≠ 0 := fun h0 => hb0_ne <|
    (Submodule.starProjection_eq_self_iff.mpr (Submodule.mem_span_singleton_self _)).symm.trans
      (by change q (bStd 0) = 0; rw [h0, zero_apply])
  have hq_b1 : q (bStd 1) = 0 := by
    rw [Submodule.starProjection_apply_eq_zero_iff]
    intro y hy
    rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
    rw [inner_smul_left, bStd.orthonormal.2 (by decide : (0 : ℕ) ≠ 1), mul_zero]
  have hq_ne1 : q ≠ 1 := fun h1 => hb1_ne (hq_b1 ▸ DFunLike.congr_fun h1 (bStd 1)).symm
  have hqa : q * a = 0 := by
    let f : StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := (innerSL ℂ (bStd 0)).comp a
    have hf_ker : LinearMap.ker (f : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] ℂ) = ⊤ := by
      rw [← top_le_iff, ← bStd.dense_span]
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) f.isClosed_ker
      rintro _ ⟨n, rfl⟩
      change ⟪bStd 0, a (bStd n)⟫_ℂ = 0
      rw [ha_bstd n, bStd.orthonormal.2 (Nat.zero_ne_add_one n)]
    apply ContinuousLinearMap.ext; intro x
    change q (a x) = 0
    rw [Submodule.starProjection_apply_eq_zero_iff]
    intro y hy
    rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
    have hfx : ⟪bStd 0, a x⟫_ℂ = 0 :=
      show x ∈ LinearMap.ker (f : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] ℂ) by rw [hf_ker]; trivial
    rw [inner_smul_left, hfx, mul_zero]
  have hba : b - a = q := add_sub_cancel_left a q
  have h1q_ba : (1 - q) * (b - a) = 0 := by rw [hba, sub_mul, one_mul, hq_idem.eq, sub_self]
  have hab : a = (1 - q) * b :=
    ((ring_idempotent_complement_annihilator hq_idem a b).2.2.1 hqa).mpr h1q_ba
  have hba_idx : idempotentIndex (b - a) = 1 :=
    hba ▸ IsIdempotentElem.idempotentIndex_eq_one hq_idem
  refine ⟨a, q, b, ha_ne0, ha_ne1, hq_idem, hq_ne0, hq_ne1, hqa, hba ▸ hq_ne0, h1q_ba, hab,
    ha_idx, hba_idx, ?_⟩
  rw [ha_idx, hba_idx]; simp

private lemma blockOp_diag_list_prod {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {K L : Submodule ℂ X} (hKL : K.IsTopCompl L) :
    ∀ l : List (K →L[ℂ] K),
      (l.map (fun A => blockOp hKL A 0 0 (.id ℂ L))).prod = blockOp hKL l.prod 0 0 (.id ℂ L)
  | [] => (blockOp_one hKL).symm
  | A :: as => by
    rw [List.map_cons, List.prod_cons, blockOp_diag_list_prod hKL as, blockOp_mul]; simp; rfl

/-- If `T₁ ∈ idempotentPow _ s`, then `blockOp hKL T₁ T₂ 0 0 ∈ idempotentPow _ (s + 1)`. -/
theorem blockOp_upper_mem_idempotentPow {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {K L : Submodule ℂ X} (hKL : K.IsTopCompl L) (T₁ : K →L[ℂ] K) (T₂ : L →L[ℂ] K) {s : ℕ}
    (hT₁ : T₁ ∈ idempotentPow (K →L[ℂ] K) s) :
    blockOp hKL T₁ T₂ 0 0 ∈ idempotentPow (X →L[ℂ] X) (s + 1) := by
  obtain ⟨E, hE_idem, hE_prod⟩ := mem_idempotentPow_iff.mp hT₁
  let Q : Fin s → (X →L[ℂ] X) := fun j => blockOp hKL (E j) 0 0 (.id ℂ L)
  have hQ_idem : ∀ j, IsIdempotentElem (Q j) := fun j => by
    rw [blockOp_isIdempotentElem_iff]; have hj : E j ∘L E j = E j := hE_idem j; simp [hj]
  have hQ_prod : (List.ofFn Q).prod = blockOp hKL T₁ 0 0 (.id ℂ L) := by
    rw [show List.ofFn Q = (List.ofFn E).map (fun A => blockOp hKL A 0 0 (.id ℂ L)) by
      simp [Q, List.ofFn_eq_map], blockOp_diag_list_prod hKL, hE_prod]
  rw [idempotentPow_succ]
  refine ⟨localBlockIdemp hKL T₂,
    mem_idempotents_iff.mpr (isIdempotentElem_localBlockIdemp hKL T₂),
    blockOp hKL T₁ 0 0 (.id ℂ L), mem_idempotentPow_iff.mpr ⟨Q, hQ_idem, hQ_prod⟩, ?_⟩
  rw [localBlockIdemp_def, blockOp_mul]; simp

/-- Upper-triangular idempotent index bound:
`idempotentIndex (blockOp hKL T₁ T₂ 0 0) ≤ idempotentIndex T₁ + 1`. -/
theorem idempotentIndex_blockOp_upper_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {K L : Submodule ℂ X} (hKL : K.IsTopCompl L) (T₁ : K →L[ℂ] K) (T₂ : L →L[ℂ] K) :
    idempotentIndex (blockOp hKL T₁ T₂ 0 0) ≤ idempotentIndex T₁ + 1 := by
  cases h_idx : idempotentIndex T₁ with
  | top => simp
  | coe s =>
    have hs1 : 1 ≤ s := by
      have h1 := one_le_idempotentIndex T₁; rw [h_idx] at h1; exact_mod_cast h1
    exact_mod_cast idempotentIndex_le_of_mem_idempotentPow (by omega)
      (blockOp_upper_mem_idempotentPow hKL T₁ T₂ (((idempotentIndex_eq_nat_iff hs1).mp h_idx).1))

/-- Whenever `K` embeds complementably into `L`, every non-idempotent `A : K →L[ℂ] K` lifts to
`blockOp hKL A 0 0 0` of idempotent index `2`. -/
theorem idempotentIndex_blockOp_upperLeft_eq_two_of_isComplementedSubspaceIso
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {K L : Submodule ℂ X}
    (hKL : K.IsTopCompl L) (hIso : ContinuousLinearMap.IsComplementedSubspaceIso ℂ K L)
    {A : K →L[ℂ] K} (hA : ¬ IsIdempotentElem A) :
    idempotentIndex (blockOp hKL A 0 0 0) = 2 := by
  obtain ⟨J, R, hRJ⟩ := ContinuousLinearMap.isComplementedSubspaceIso_iff.mp hIso
  let E₁ : X →L[ℂ] X := localBlockIdemp hKL ((A - .id ℂ K) ∘L R)
  let E₂ : X →L[ℂ] X := blockOp hKL (.id ℂ K) 0 J 0
  have hE₂ : IsIdempotentElem E₂ := by rw [blockOp_isIdempotentElem_iff]; simp
  have hmul : E₁ * E₂ = blockOp hKL A 0 0 0 := by
    change localBlockIdemp hKL ((A - .id ℂ K) ∘L R) * blockOp hKL (.id ℂ K) 0 J 0 = _
    rw [localBlockIdemp_def, blockOp_mul, ContinuousLinearMap.comp_assoc, hRJ, comp_id]; simp
  have hpow2 : blockOp hKL A 0 0 0 ∈ idempotentPow (X →L[ℂ] X) 2 :=
    mem_idempotentPow_two_iff.mpr ⟨E₁, E₂, isIdempotentElem_localBlockIdemp _ _, hE₂, hmul⟩
  have hnot_idem : ¬ IsIdempotentElem (blockOp hKL A 0 0 0) := by
    rw [blockOp_isIdempotentElem_iff]; rintro ⟨h1, -, -, -⟩
    rw [zero_comp, add_zero] at h1; exact hA h1
  exact le_antisymm (idempotentIndex_le_of_mem_idempotentPow (by decide : 1 ≤ 2) hpow2)
    (two_le_idempotentIndex_iff.mpr hnot_idem)

/-- Finite-dimensional strict-inequality witness on $\mathbb{C}^2$ with `idempotentIndex T₁ = ⊤`
and `idempotentIndex (blockOp hKL T₁ 0 0 0) = 2 < idempotentIndex T₁ + 1`. -/
theorem exists_finDim_idempotentIndex_strict_lt :
    ∃ (K L : Submodule ℂ (EuclideanSpace ℂ (Fin 2))) (hKL : K.IsTopCompl L) (T₁ : K →L[ℂ] K),
      IsProperTopCompl K L ∧ idempotentIndex T₁ = ⊤ ∧
        idempotentIndex (blockOp hKL T₁ 0 0 0) = 2 ∧
        idempotentIndex (blockOp hKL T₁ 0 0 0) < idempotentIndex T₁ + 1 := by
  let T₁ : finTwoK →L[ℂ] finTwoK := (2 : ℂ) • .id ℂ finTwoK
  have hT₁_inj : Function.Injective T₁ := fun _ _ huv =>
    smul_right_injective finTwoK (by norm_num : (2 : ℂ) ≠ 0) huv
  have hT₁_ne1 : T₁ ≠ 1 := fun h1 => by
    have hk := congrArg (fun M : finTwoK →L[ℂ] finTwoK =>
      (M ⟨EuclideanSpace.single 0 (1 : ℂ), mem_finTwoK_e0⟩ : EuclideanSpace ℂ (Fin 2)) 0) h1
    simp [T₁] at hk
  have hT₁_top := idempotentIndex_eq_top_of_injective_of_ne_one hT₁_inj hT₁_ne1
  have hT₁_not_idem : ¬ IsIdempotentElem T₁ := by
    rw [← idempotentIndex_eq_one_iff, hT₁_top]; exact ENat.top_ne_one
  have hT_two := idempotentIndex_blockOp_upperLeft_eq_two_of_isComplementedSubspaceIso
    finTwo_isTopCompl finTwo_isComplementedSubspaceIso hT₁_not_idem
  refine ⟨finTwoK, finTwoL, finTwo_isTopCompl, T₁, finTwo_isProperTopCompl, hT₁_top, hT_two, ?_⟩
  rw [hT_two, hT₁_top]; exact ENat.natCast_lt_top 2

/-- Strict inclusion $\mathcal{S}_3 \neq \mathcal{E}^3$ on $\mathbb{C}^2$. -/
theorem idempotentIndexStratum_three_ne_idempotentPow_finTwo :
    idempotentIndexStratum
        (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) 3 ≠
      idempotentPow (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) 3 := by
  obtain ⟨K, L, hKL, T₁, -, -, hidx2, -⟩ := exists_finDim_idempotentIndex_strict_lt
  have hmem2 := ((idempotentIndex_eq_nat_iff (by decide : 1 ≤ 2)).mp hidx2).1
  have hmem3 := idempotentPow_mono (by decide : 2 ≤ 3) hmem2
  intro heq
  have h3 := (mem_idempotentIndexStratum_iff.mp (heq.symm ▸ hmem3)).2
  rw [hidx2] at h3; exact absurd h3 (by decide)

private lemma mulEquiv_idempotentPow_iff {M N : Type*} [Monoid M] [Monoid N]
    (e : M ≃* N) {t : ℕ} {a : M} :
    e a ∈ idempotentPow N t ↔ a ∈ idempotentPow M t := by
  simp only [mem_idempotentPow_iff]
  constructor
  · rintro ⟨g, hg, hprod⟩
    refine ⟨fun i => e.symm (g i), fun i => (hg i).map e.symm, e.injective ?_⟩
    rw [← hprod, map_list_prod, List.map_ofFn]
    exact congrArg (fun h : Fin t → N => (List.ofFn h).prod) (funext fun i => e.apply_symm_apply _)
  · rintro ⟨f, hf, rfl⟩
    refine ⟨fun i => e (f i), fun i => (hf i).map e, ?_⟩
    rw [map_list_prod, List.map_ofFn]; rfl

private lemma idempotentIndex_map_mulEquiv {M N : Type*} [Monoid M] [Monoid N]
    (e : M ≃* N) (a : M) :
    idempotentIndex (e a) = idempotentIndex a := by
  simp only [idempotentIndex_def, mulEquiv_idempotentPow_iff]

/-- Finite-index strict-inequality witness on $\mathbb{C}^3 \oplus \mathbb{C}^3$ with
`idempotentIndex T₁ = 3 < ⊤` and `idempotentIndex (blockOp hKL T₁ 0 0 0) = 2 < 3 + 1`. -/
theorem exists_finDim_finite_idempotentIndex_strict_lt :
    ∃ (K L : Submodule ℂ (WithLp 2 (EuclideanSpace ℂ (Fin 3) × EuclideanSpace ℂ (Fin 3))))
      (hKL : K.IsTopCompl L) (T₁ : K →L[ℂ] K),
      IsProperTopCompl K L ∧ idempotentIndex T₁ = 3 ∧
        idempotentIndex (blockOp hKL T₁ 0 0 0) = 2 ∧
        idempotentIndex (blockOp hKL T₁ 0 0 0) < idempotentIndex T₁ + 1 := by
  let H := WithLp 2 (EuclideanSpace ℂ (Fin 3) × EuclideanSpace ℂ (Fin 3))
  let e₀ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 0 (1 : ℂ)
  let N := finThreeNilpotent
  have hN_idx : idempotentIndex N = 3 := idempotentIndex_finThreeNilpotent
  let ev : H ≃L[ℂ] EuclideanSpace ℂ (Fin 3) × EuclideanSpace ℂ (Fin 3) :=
    WithLp.prodContinuousLinearEquiv 2 ℂ (EuclideanSpace ℂ (Fin 3)) (EuclideanSpace ℂ (Fin 3))
  let P₁ : H →L[ℂ] H :=
    ev.symm.toContinuousLinearMap ∘L
      (ContinuousLinearMap.inl ℂ (EuclideanSpace ℂ (Fin 3)) (EuclideanSpace ℂ (Fin 3)) ∘L
        ContinuousLinearMap.fst ℂ (EuclideanSpace ℂ (Fin 3)) (EuclideanSpace ℂ (Fin 3))) ∘L
      ev.toContinuousLinearMap
  have hP₁ : IsIdempotentElem P₁ := by ext x; simp [P₁]
  let K : Submodule ℂ H := LinearMap.range (P₁ : H →ₗ[ℂ] H)
  let L : Submodule ℂ H := LinearMap.ker (P₁ : H →ₗ[ℂ] H)
  have hKL : K.IsTopCompl L := hP₁.isTopCompl
  let inK : EuclideanSpace ℂ (Fin 3) →L[ℂ] K :=
    (ev.symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.inl ℂ (EuclideanSpace ℂ (Fin 3)) (EuclideanSpace ℂ (Fin 3))).codRestrict
      K fun u => ⟨ev.symm (u, 0), by simp [P₁]⟩
  let outK : K →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
    ContinuousLinearMap.fst ℂ (EuclideanSpace ℂ (Fin 3)) (EuclideanSpace ℂ (Fin 3)) ∘L
      ev.toContinuousLinearMap ∘L K.subtypeL
  have hout_in : outK ∘L inK = .id ℂ (EuclideanSpace ℂ (Fin 3)) := by
    apply ContinuousLinearMap.ext; intro u; change (ev (ev.symm (u, 0))).1 = u; simp
  have hin_out : inK ∘L outK = .id ℂ K := by
    apply ContinuousLinearMap.ext; rintro ⟨_, y, rfl⟩; apply Subtype.ext
    change ev.symm ((ev (P₁ y)).1, 0) = P₁ y; simp [P₁]
  let inL : EuclideanSpace ℂ (Fin 3) →L[ℂ] L :=
    (ev.symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.inr ℂ (EuclideanSpace ℂ (Fin 3)) (EuclideanSpace ℂ (Fin 3))).codRestrict
      L fun u => by change P₁ (ev.symm (0, u)) = 0; simp [P₁]
  let outL : L →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
    ContinuousLinearMap.snd ℂ (EuclideanSpace ℂ (Fin 3)) (EuclideanSpace ℂ (Fin 3)) ∘L
      ev.toContinuousLinearMap ∘L L.subtypeL
  have houtL_inL : outL ∘L inL = .id ℂ (EuclideanSpace ℂ (Fin 3)) := by
    apply ContinuousLinearMap.ext; intro u; change (ev (ev.symm (0, u))).2 = u; simp
  have hIso : ContinuousLinearMap.IsComplementedSubspaceIso ℂ K L :=
    ContinuousLinearMap.isComplementedSubspaceIso_iff.mpr ⟨inL ∘L outK, inK ∘L outL, by
      rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc outL inL outK,
        houtL_inL, id_comp, hin_out]⟩
  let conjEquiv :
      (EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) ≃* (K →L[ℂ] K) :=
    { toFun := fun A => inK ∘L A ∘L outK
      invFun := fun B => outK ∘L B ∘L inK
      left_inv := fun A => by
        apply ContinuousLinearMap.ext; intro u
        have h1 := DFunLike.congr_fun hout_in u
        have h2 := DFunLike.congr_fun hout_in (A u)
        change outK (inK (A (outK (inK u)))) = A u
        simp only [comp_apply, id_apply] at h1 h2
        rw [h1, h2]
      right_inv := fun B => by
        apply ContinuousLinearMap.ext; intro u
        have h1 := DFunLike.congr_fun hin_out u
        have h2 := DFunLike.congr_fun hin_out (B u)
        change inK (outK (B (inK (outK u)))) = B u
        simp only [comp_apply, id_apply] at h1 h2
        rw [h1, h2]
      map_mul' := fun A B => by
        apply ContinuousLinearMap.ext; intro u
        have h1 := DFunLike.congr_fun hout_in (B (outK u))
        change inK (A (B (outK u))) = inK (A (outK (inK (B (outK u)))))
        simp only [comp_apply, id_apply] at h1
        rw [h1] }
  let T₁ : K →L[ℂ] K := conjEquiv N
  have hT₁_idx : idempotentIndex T₁ = 3 := (idempotentIndex_map_mulEquiv conjEquiv N).trans hN_idx
  have hT₁_not_idem : ¬ IsIdempotentElem T₁ := by
    rw [← idempotentIndex_eq_one_iff, hT₁_idx]; decide
  have he₀_ne : e₀ ≠ 0 := fun h0 => by
    have h := congrArg (fun v : EuclideanSpace ℂ (Fin 3) => v 0) h0; simp [e₀] at h
  have hK_bot : K ≠ ⊥ := ne_bot_of_mem_ne_zero (inK e₀).2 fun h0 => he₀_ne <| by
    have h := congrArg outK (Subtype.ext h0 : inK e₀ = 0)
    have h' : (outK ∘L inK) e₀ = 0 := by simpa using h
    simpa [hout_in] using h'
  have hK_top : K ≠ ⊤ := fun htop => he₀_ne <| by
    have hmemK : (inL e₀ : H) ∈ K := by rw [htop]; trivial
    have h0 : (inL e₀ : H) = 0 :=
      (Submodule.mem_bot ℂ).mp (hKL.isCompl.inf_eq_bot ▸ ⟨hmemK, (inL e₀).2⟩)
    have h := congrArg outL (Subtype.ext h0 : inL e₀ = 0)
    have h' : (outL ∘L inL) e₀ = 0 := by simpa using h
    simpa [houtL_inL] using h'
  have hT_two := idempotentIndex_blockOp_upperLeft_eq_two_of_isComplementedSubspaceIso
    hKL hIso hT₁_not_idem
  refine ⟨K, L, hKL, T₁, isProperTopCompl_iff_left_proper.mpr ⟨hK_bot, hK_top, hKL⟩,
    hT₁_idx, hT_two, ?_⟩
  rw [hT_two, hT₁_idx]; decide

private lemma exists_strict_lt_of_prod_equiv
    {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [Nontrivial G]
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (ev : H ≃L[ℂ] G × G) {S : G →L[ℂ] G} (hS_inj : Function.Injective S) (hS_ne1 : S ≠ 1) :
    ∃ (K L : Submodule ℂ H) (hKL : K.IsTopCompl L) (T₁ : K →L[ℂ] K),
      IsProperTopCompl K L ∧ idempotentIndex T₁ = ⊤ ∧
        idempotentIndex (blockOp hKL T₁ 0 0 0) = 2 ∧
        idempotentIndex (blockOp hKL T₁ 0 0 0) < idempotentIndex T₁ + 1 := by
  let P₁ : H →L[ℂ] H :=
    ev.symm.toContinuousLinearMap ∘L (ContinuousLinearMap.inl ℂ G G ∘L
      ContinuousLinearMap.fst ℂ G G) ∘L ev.toContinuousLinearMap
  have hP₁ : IsIdempotentElem P₁ := by ext x; simp [P₁]
  let K : Submodule ℂ H := LinearMap.range (P₁ : H →ₗ[ℂ] H)
  let L : Submodule ℂ H := LinearMap.ker (P₁ : H →ₗ[ℂ] H)
  have hKL : K.IsTopCompl L := hP₁.isTopCompl
  let inK : G →L[ℂ] K :=
    (ev.symm.toContinuousLinearMap ∘L ContinuousLinearMap.inl ℂ G G).codRestrict K fun u =>
      ⟨ev.symm (u, 0), by simp [P₁]⟩
  let outK : K →L[ℂ] G :=
    ContinuousLinearMap.fst ℂ G G ∘L ev.toContinuousLinearMap ∘L K.subtypeL
  have hout_in : outK ∘L inK = .id ℂ G := by ext u; change (ev (ev.symm (u, 0))).1 = u; simp
  have hin_out : inK ∘L outK = .id ℂ K := by
    apply ContinuousLinearMap.ext; rintro ⟨_, y, rfl⟩; apply Subtype.ext
    change ev.symm ((ev (P₁ y)).1, 0) = P₁ y; simp [P₁]
  let inL : G →L[ℂ] L :=
    (ev.symm.toContinuousLinearMap ∘L ContinuousLinearMap.inr ℂ G G).codRestrict L fun u => by
      change P₁ (ev.symm (0, u)) = 0; simp [P₁]
  let outL : L →L[ℂ] G :=
    ContinuousLinearMap.snd ℂ G G ∘L ev.toContinuousLinearMap ∘L L.subtypeL
  have houtL_inL : outL ∘L inL = .id ℂ G := by ext u; change (ev (ev.symm (0, u))).2 = u; simp
  have hIso : ContinuousLinearMap.IsComplementedSubspaceIso ℂ K L :=
    ContinuousLinearMap.isComplementedSubspaceIso_iff.mpr ⟨inL ∘L outK, inK ∘L outL, by
      rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc outL inL outK,
        houtL_inL, id_comp, hin_out]⟩
  let T₁ : K →L[ℂ] K := inK ∘L S ∘L outK
  have hT₁_inj : Function.Injective T₁ := fun u v huv => by
    have h1 := congrArg outK huv
    change (outK ∘L inK) (S (outK u)) = (outK ∘L inK) (S (outK v)) at h1; rw [hout_in] at h1
    have h3 := congrArg inK (hS_inj h1)
    change (inK ∘L outK) u = (inK ∘L outK) v at h3; rwa [hin_out] at h3
  have hT₁_ne1 : T₁ ≠ 1 := fun h1 => hS_ne1 <| ContinuousLinearMap.ext fun g => by
    have hk := congrArg (fun M : K →L[ℂ] K => outK (M (inK g))) h1
    change (outK ∘L inK) (S ((outK ∘L inK) g)) = (outK ∘L inK) g at hk; simpa [hout_in] using hk
  have hT₁_top := idempotentIndex_eq_top_of_injective_of_ne_one hT₁_inj hT₁_ne1
  have hT₁_not_idem : ¬ IsIdempotentElem T₁ := by
    rw [← idempotentIndex_eq_one_iff, hT₁_top]; exact ENat.top_ne_one
  obtain ⟨g₀, hg₀⟩ := exists_ne (0 : G)
  have hK_bot : K ≠ ⊥ := ne_bot_of_mem_ne_zero (inK g₀).2 fun h0 => hg₀ <| by
    have h := congrArg outK (Subtype.ext h0 : inK g₀ = 0)
    have h' : (outK ∘L inK) g₀ = 0 := by simpa using h
    simpa [hout_in] using h'
  have hK_top : K ≠ ⊤ := fun htop => hg₀ <| by
    have hmemK : (inL g₀ : H) ∈ K := by rw [htop]; trivial
    have h0 : (inL g₀ : H) = 0 :=
      (Submodule.mem_bot ℂ).mp (hKL.isCompl.inf_eq_bot ▸ ⟨hmemK, (inL g₀).2⟩)
    have h := congrArg outL (Subtype.ext h0 : inL g₀ = 0)
    have h' : (outL ∘L inL) g₀ = 0 := by simpa using h
    simpa [houtL_inL] using h'
  have hT_two := idempotentIndex_blockOp_upperLeft_eq_two_of_isComplementedSubspaceIso
    hKL hIso hT₁_not_idem
  refine ⟨K, L, hKL, T₁, isProperTopCompl_iff_left_proper.mpr ⟨hK_bot, hK_top, hKL⟩,
    hT₁_top, hT_two, ?_⟩
  rw [hT_two, hT₁_top]; exact ENat.natCast_lt_top 2

/-- Infinite-dimensional Hilbert strict-inequality witness on
`WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2)` via the unilateral right shift. -/
theorem exists_hilbert_idempotentIndex_strict_lt :
    ∃ (K L : Submodule ℂ (WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2)))
      (hKL : K.IsTopCompl L) (T₁ : K →L[ℂ] K),
      IsProperTopCompl K L ∧ idempotentIndex T₁ = ⊤ ∧
        idempotentIndex (blockOp hKL T₁ 0 0 0) = 2 ∧
        idempotentIndex (blockOp hKL T₁ 0 0 0) < idempotentIndex T₁ + 1 := by
  have ⟨hinj, hne1⟩ := unilateralRightShift_props
  have : Nontrivial (lp (fun _ : ℕ ↦ ℂ) 2) :=
    ⟨lp.single 2 0 (1 : ℂ), 0, fun h => by
      have h0 := congrArg (fun x : lp (fun _ : ℕ ↦ ℂ) 2 => x 0) h; simp at h0⟩
  exact exists_strict_lt_of_prod_equiv (WithLp.prodContinuousLinearEquiv 2 ℂ _ _) hinj hne1

/-- Infinite-dimensional Banach product witness on
`lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2` via the unilateral right shift. -/
theorem exists_prod_lp_idempotentIndex_strict_lt :
    ∃ (K L : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2))
      (hKL : K.IsTopCompl L) (T₁ : K →L[ℂ] K),
      IsProperTopCompl K L ∧ idempotentIndex T₁ = ⊤ ∧
        idempotentIndex (blockOp hKL T₁ 0 0 0) = 2 ∧
        idempotentIndex (blockOp hKL T₁ 0 0 0) < idempotentIndex T₁ + 1 := by
  have ⟨hinj, hne1⟩ := unilateralRightShift_props
  have : Nontrivial (lp (fun _ : ℕ ↦ ℂ) 2) :=
    ⟨lp.single 2 0 (1 : ℂ), 0, fun h => by
      have h0 := congrArg (fun x : lp (fun _ : ℕ ↦ ℂ) 2 => x 0) h; simp at h0⟩
  exact exists_strict_lt_of_prod_equiv (ContinuousLinearEquiv.refl ℂ _) hinj hne1

end IndexStrataAndTheorem36

/-! ### 3. Adjacent-Factor Obstructions and Lower-Range Idempotent Classification -/

section Lemma37AndRemark39

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- In any minimal idempotent factorization `Q : Fin t → M`, the product of two consecutive factors
`Q j * Q ⟨j.1 + 1, hj⟩` is never idempotent. -/
theorem not_isIdempotentElem_mul_succ_of_minimal {M : Type*} [Monoid M] {a : M} {t : ℕ}
    {Q : Fin t → M} (hQ : IsMinimalIdempotentFactorization a Q)
    {j : Fin t} (hj : j.1 + 1 < t) :
    ¬ IsIdempotentElem (Q j * Q ⟨j.1 + 1, hj⟩) := by
  obtain ⟨-, hQ_idem, hQ_prod, ha_idx⟩ := isMinimalIdempotentFactorization_iff.mp hQ
  intro hmul_idem
  let L : List M := List.ofFn Q
  have hL_len : L.length = t := List.length_ofFn
  have hj0 : j.1 < L.length := by rw [hL_len]; exact j.2
  have hj1 : j.1 + 1 < L.length := by rw [hL_len]; exact hj
  have hdrop0 : L.drop j.1 = Q j :: L.drop (j.1 + 1) := by
    rw [List.drop_eq_getElem_cons hj0]; simp [L]
  have hdrop1 : L.drop (j.1 + 1) = Q ⟨j.1 + 1, hj⟩ :: L.drop (j.1 + 2) := by
    rw [List.drop_eq_getElem_cons hj1]; simp [L]
  let L' : List M := L.take j.1 ++ [Q j * Q ⟨j.1 + 1, hj⟩] ++ L.drop (j.1 + 2)
  have hL'_prod : L'.prod = a := by
    have hsplit : L = L.take j.1 ++ (Q j :: Q ⟨j.1 + 1, hj⟩ :: L.drop (j.1 + 2)) := by
      conv_lhs => rw [← List.take_append_drop j.1 L, hdrop0, hdrop1]
    rw [← hQ_prod]; change L'.prod = L.prod; conv_rhs => rw [hsplit]
    simp [L', List.prod_append, mul_assoc]
  have hL'_len : L'.length = t - 1 := by
    simp only [L', List.length_append, List.length_take, List.length_singleton, List.length_drop,
      hL_len]; omega
  have hL'_idem : ∀ x ∈ L', IsIdempotentElem x := by
    intro x hx; simp only [L', List.mem_append, List.mem_singleton] at hx
    rcases hx with (hx_take | rfl) | hx_drop
    · rcases List.mem_ofFn.mp (List.mem_of_mem_take hx_take) with ⟨i, rfl⟩; exact hQ_idem i
    · exact hmul_idem
    · rcases List.mem_ofFn.mp (List.mem_of_mem_drop hx_drop) with ⟨i, rfl⟩; exact hQ_idem i
  have hpow : a ∈ idempotentPow M (t - 1) := by
    rw [← hL'_len]
    exact mem_idempotentPow_iff.mpr
      ⟨L'.get, fun i => hL'_idem (L'.get i) (List.get_mem L' i), by simp [hL'_prod]⟩
  have hle := idempotentIndex_le_of_mem_idempotentPow (by omega : 1 ≤ t - 1) hpow
  rw [ha_idx, Nat.cast_le] at hle; omega

/-- Adjacent factors in a minimal idempotent factorization cannot both belong to any subsemigroup
of idempotents. -/
theorem not_adjacent_mem_subsemigroup_of_minimal {T : X →L[ℂ] X} {t : ℕ}
    {Q : Fin t → (X →L[ℂ] X)} (hQ : IsMinimalIdempotentFactorization T Q)
    {j : Fin t} (hj : j.1 + 1 < t) (S' : Subsemigroup (X →L[ℂ] X))
    (hS' : (S' : Set (X →L[ℂ] X)) ⊆ idempotents (X →L[ℂ] X)) :
    ¬ (Q j ∈ S' ∧ Q ⟨j.1 + 1, hj⟩ ∈ S') :=
  fun ⟨h1, h2⟩ => not_isIdempotentElem_mul_succ_of_minimal hQ hj
    (mem_idempotents_iff.mp (hS' (S'.mul_mem h1 h2)))

/-- Adjacent factors in a minimal idempotent factorization have mutually incomparable ranges. -/
theorem adjacent_ranges_incomparable_of_minimal {T : X →L[ℂ] X} {t : ℕ}
    {Q : Fin t → (X →L[ℂ] X)} (hQ : IsMinimalIdempotentFactorization T Q)
    {j : Fin t} (hj : j.1 + 1 < t) :
    ((LinearMap.range (Q ⟨j.1 + 1, hj⟩ : X →ₗ[ℂ] X) : Set X) \
        (LinearMap.range (Q j : X →ₗ[ℂ] X) : Set X)).Nonempty ∧
      ((LinearMap.range (Q j : X →ₗ[ℂ] X) : Set X) \
        (LinearMap.range (Q ⟨j.1 + 1, hj⟩ : X →ₗ[ℂ] X) : Set X)).Nonempty := by
  obtain ⟨-, hQ_idem, -, -⟩ := isMinimalIdempotentFactorization_iff.mp hQ
  have hnot := not_isIdempotentElem_mul_succ_of_minimal hQ hj
  constructor
  · by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
    have hmul := mul_eq_right_of_mem_idempotentsWithRange
      (mem_idempotentsWithRange_iff.mpr ⟨hQ_idem j, rfl⟩) hempty
    exact hnot (hmul.symm ▸ hQ_idem ⟨j.1 + 1, hj⟩)
  · by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
    have hmem := mul_mem_idempotentsRangeLe_of_right
      (mem_idempotentsWithRange_iff.mpr ⟨hQ_idem ⟨j.1 + 1, hj⟩, rfl⟩)
      (mem_idempotentsRangeLe_iff.mpr ⟨hQ_idem j, hempty⟩)
    exact hnot (mem_idempotentsRangeLe_iff.mp hmem).1

/-- Parametric block-operator converse counterexample: whenever $a \circ_L b = I_K$ on a proper
topological direct sum $X = K \oplus L$, $Q_1 = \begin{bmatrix} I_K & a \\ 0 & 0 \end{bmatrix}$ and
$Q_2 = \begin{bmatrix} 0 & 0 \\ b & I_L \end{bmatrix}$ are idempotents with mutually incomparable
ranges `K` and `L`, yet $Q_1 Q_2 = Q_1$ is idempotent (`idempotentIndex (Q₁ * Q₂) = 1`). -/
theorem remark_incomparable_ranges_blockOp_mul {K L : Submodule ℂ X}
    (hKL : IsProperTopCompl K L) {a : L →L[ℂ] K} {b : K →L[ℂ] L} (hab : a ∘L b = .id ℂ K) :
    let Q₁ := blockOp hKL.isTopCompl (.id ℂ K) a 0 0
    let Q₂ := blockOp hKL.isTopCompl 0 0 b (.id ℂ L)
    IsIdempotentElem Q₁ ∧ IsIdempotentElem Q₂ ∧
      ((LinearMap.range (Q₂ : X →ₗ[ℂ] X) : Set X) \
        (LinearMap.range (Q₁ : X →ₗ[ℂ] X) : Set X)).Nonempty ∧
      ((LinearMap.range (Q₁ : X →ₗ[ℂ] X) : Set X) \
        (LinearMap.range (Q₂ : X →ₗ[ℂ] X) : Set X)).Nonempty ∧
      Q₁ * Q₂ = Q₁ ∧ IsIdempotentElem (Q₁ * Q₂) := by
  intro Q₁ Q₂
  have hQ₁ : Q₁ ∈ idempotentsWithRange K := by
    rw [mem_idempotentsWithRange_blockOp_iff]; exact ⟨rfl, rfl, rfl⟩
  obtain ⟨hQ₁_idem, hQ₁_range⟩ := mem_idempotentsWithRange_iff.mp hQ₁
  have hQ₂_idem : IsIdempotentElem Q₂ := by rw [blockOp_isIdempotentElem_iff]; simp
  have hQ₂_range : LinearMap.range (Q₂ : X →ₗ[ℂ] X) = L := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩; change Q₂ x ∈ L
      rw [blockOp_apply]; simp only [zero_apply, Submodule.coe_zero, add_zero, zero_add]
      exact add_mem (SetLike.coe_mem _) (SetLike.coe_mem _)
    · intro x hx; let l : L := ⟨x, hx⟩
      exact ⟨(l : X), by change Q₂ (l : X) = (l : X); simp [Q₂]⟩
  obtain ⟨k₀, hk₀K, hk₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKL.ne_bot_left
  obtain ⟨l₀, hl₀L, hl₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKL.ne_bot_right
  have hmul : Q₁ * Q₂ = Q₁ := by
    dsimp only [Q₁, Q₂]; rw [blockOp_mul]; simp [hab]
  refine ⟨hQ₁_idem, hQ₂_idem, ⟨l₀, hQ₂_range.symm ▸ hl₀L, fun hk => hl₀0 ?_⟩,
    ⟨k₀, hQ₁_range.symm ▸ hk₀K, fun hl => hk₀0 ?_⟩, hmul, hmul.symm ▸ hQ₁_idem⟩
  · exact (Submodule.mem_bot ℂ).mp
      (hKL.isTopCompl.isCompl.inf_eq_bot ▸ ⟨hQ₁_range ▸ hk, hl₀L⟩)
  · exact (Submodule.mem_bot ℂ).mp
      (hKL.isTopCompl.isCompl.inf_eq_bot ▸ ⟨hk₀K, hQ₂_range ▸ hl⟩)

/-- Witness on $\mathbb{C}^2$ where $Q_1$ and $Q_2$ have mutually incomparable ranges while
$Q_1 Q_2 = Q_1$ is idempotent. -/
theorem exists_idempotents_incomparable_ranges_mul_idempotent :
    ∃ Q₁ Q₂ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      IsIdempotentElem Q₁ ∧ IsIdempotentElem Q₂ ∧
        ((LinearMap.range (Q₂ : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) :
            Set (EuclideanSpace ℂ (Fin 2))) \
          (LinearMap.range (Q₁ : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) :
            Set (EuclideanSpace ℂ (Fin 2)))).Nonempty ∧
        ((LinearMap.range (Q₁ : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) :
            Set (EuclideanSpace ℂ (Fin 2))) \
          (LinearMap.range (Q₂ : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) :
            Set (EuclideanSpace ℂ (Fin 2)))).Nonempty ∧
        IsIdempotentElem (Q₁ * Q₂) := by
  obtain ⟨J, R, hRJ⟩ :=
    ContinuousLinearMap.isComplementedSubspaceIso_iff.mp finTwo_isComplementedSubspaceIso
  obtain ⟨hQ₁, hQ₂, h12, h21, -, hmul_idem⟩ :=
    remark_incomparable_ranges_blockOp_mul finTwo_isProperTopCompl hRJ
  exact ⟨_, _, hQ₁, hQ₂, h12, h21, hmul_idem⟩

/-- Exact characterization of idempotent operators `Q` on `X = K ⊕ L` satisfying `L ≤ range Q`. -/
theorem isIdempotentElem_and_right_le_range_iff {K L : Submodule ℂ X}
    (hKL : K.IsTopCompl L) (Q : X →L[ℂ] X) :
    IsIdempotentElem Q ∧ L ≤ LinearMap.range (Q : X →ₗ[ℂ] X) ↔
      IsIdempotentElem (block11 hKL Q) ∧ block12 hKL Q = 0 ∧
        block21 hKL Q ∘L block11 hKL Q = 0 ∧ block22 hKL Q = .id ℂ L := by
  constructor
  · rintro ⟨hidem, hL⟩
    have hfix : ∀ l : L, Q (l : X) = (l : X) := fun l => by
      rcases hL l.2 with ⟨x, hx⟩
      change Q x = (l : X) at hx; rw [← hx]; exact DFunLike.congr_fun hidem x
    have h12 : block12 hKL Q = 0 := by
      ext l; simp [block12_apply, hfix l, Submodule.projectionOntoL_apply_right hKL l]
    have h22 : block22 hKL Q = .id ℂ L := by ext l; simp [block22_apply, hfix l]
    obtain ⟨h1, -, h3, -⟩ := (isIdempotentElem_iff_blocks hKL Q).mp hidem
    rw [h12, zero_comp, add_zero] at h1; rw [h22, id_comp] at h3
    exact ⟨h1, h12, add_eq_right.mp h3, h22⟩
  · rintro ⟨h11, h12, h21_11, h22⟩
    have h11' : block11 hKL Q ∘L block11 hKL Q = block11 hKL Q := h11
    refine ⟨by rw [isIdempotentElem_iff_blocks hKL Q, h12, h22]; simp [h11', h21_11],
      fun x hx => ?_⟩
    let l : L := ⟨x, hx⟩
    refine ⟨(l : X), ?_⟩; change Q (l : X) = (l : X)
    conv_lhs => rw [← blockOp_blocks hKL Q, h12, h22]
    simp

/-- Forward block equations satisfied by any idempotent `Q` with `L ≤ range Q`. -/
theorem blocks_of_isIdempotentElem_of_right_le_range {K L : Submodule ℂ X}
    (hKL : K.IsTopCompl L) {Q : X →L[ℂ] X}
    (hQ : IsIdempotentElem Q) (hL : L ≤ LinearMap.range (Q : X →ₗ[ℂ] X)) :
    block22 hKL Q = .id ℂ L ∧
      block12 hKL Q ∘L block21 hKL Q = block11 hKL Q ∘L (.id ℂ K - block11 hKL Q) ∧
      block11 hKL Q ∘L (.id ℂ K - block11 hKL Q) = (.id ℂ K - block11 hKL Q) ∘L block11 hKL Q ∧
      block11 hKL Q ∘L block12 hKL Q = 0 ∧ block21 hKL Q ∘L block11 hKL Q = 0 ∧
      block21 hKL Q ∘L block12 hKL Q = 0 := by
  obtain ⟨h11, h12, h21_11, h22⟩ :=
    (isIdempotentElem_and_right_le_range_iff hKL Q).mp ⟨hQ, hL⟩
  have h11' : block11 hKL Q ∘L block11 hKL Q = block11 hKL Q := h11
  exact ⟨h22, by simp [h12, comp_sub, h11'], by simp [comp_sub, sub_comp, h11'],
    by simp [h12], h21_11, by simp [h12]⟩

/-- Counterexample on $\mathbb{C}^2$ showing that the six lower-range block equations alone do not
imply `L ≤ range Q` without `block12 = 0`. -/
theorem exists_counterexample_remark_lower_range_eqns :
    ∃ (K L : Submodule ℂ (EuclideanSpace ℂ (Fin 2))) (hKL : K.IsTopCompl L)
      (Q : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      IsProperTopCompl K L ∧ IsIdempotentElem Q ∧ block22 hKL Q = .id ℂ L ∧
        block12 hKL Q ∘L block21 hKL Q = block11 hKL Q ∘L (.id ℂ K - block11 hKL Q) ∧
        block11 hKL Q ∘L (.id ℂ K - block11 hKL Q) =
          (.id ℂ K - block11 hKL Q) ∘L block11 hKL Q ∧
        block11 hKL Q ∘L block12 hKL Q = 0 ∧ block21 hKL Q ∘L block11 hKL Q = 0 ∧
        block21 hKL Q ∘L block12 hKL Q = 0 ∧
        ¬ (L ≤ LinearMap.range
          (Q : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))) := by
  let Q := blockOp finTwo_isTopCompl 0 finTwoSwapB 0 (.id ℂ finTwoL)
  have hQ_idem : IsIdempotentElem Q := by rw [blockOp_isIdempotentElem_iff]; simp
  refine ⟨finTwoK, finTwoL, finTwo_isTopCompl, Q, finTwo_isProperTopCompl, hQ_idem,
    by simp [Q], by simp [Q], by simp [Q], by simp [Q], by simp [Q], by simp [Q], fun hL => ?_⟩
  have h12 := ((isIdempotentElem_and_right_le_range_iff finTwo_isTopCompl Q).mp ⟨hQ_idem, hL⟩).2.1
  exact finTwoSwapB_ne_zero (by simpa [Q] using h12)

/-- Block characterization of idempotent operators `Q` with `range Q ≤ L`. -/
theorem mem_idempotentsRangeLe_right_iff_blocks {K L : Submodule ℂ X}
    (hKL : K.IsTopCompl L) (Q : X →L[ℂ] X) :
    Q ∈ idempotentsRangeLe L ↔
      block11 hKL Q = 0 ∧ block12 hKL Q = 0 ∧
        IsIdempotentElem (block22 hKL Q) ∧
        block22 hKL Q ∘L block21 hKL Q = block21 hKL Q := by
  rw [mem_idempotentsRangeLe_iff, isIdempotentElem_iff_blocks hKL Q]
  have hrange : LinearMap.range (Q : X →ₗ[ℂ] X) ≤ L ↔ block11 hKL Q = 0 ∧ block12 hKL Q = 0 := by
    simpa [block11_def, block12_def, block21_def, block22_def, and_comm] using
      range_le_left_iff_blocks_eq_zero hKL.symm Q
  rw [hrange]
  constructor
  · rintro ⟨⟨-, -, h3, h4⟩, h11, h12⟩
    rw [h11, comp_zero, zero_add] at h3; rw [h12, comp_zero, zero_add] at h4
    exact ⟨h11, h12, h4, h3⟩
  · rintro ⟨h11, h12, h4, h3⟩
    have h4' : block22 hKL Q ∘L block22 hKL Q = block22 hKL Q := h4
    exact ⟨⟨by simp [h11, h12], by simp [h11, h12], by simp [h11, h3], by simp [h12, h4']⟩,
      h11, h12⟩

/-- Parametric characterization of `idempotentsRangeLe L` as `blockOp hKL 0 0 (D ∘L C) D`. -/
theorem mem_idempotentsRangeLe_right_iff_exists {K L : Submodule ℂ X}
    (hKL : K.IsTopCompl L) (Q : X →L[ℂ] X) :
    Q ∈ idempotentsRangeLe L ↔
      ∃ (C : K →L[ℂ] L) (D : L →L[ℂ] L),
        IsIdempotentElem D ∧ Q = blockOp hKL 0 0 (D ∘L C) D ∧
          LinearMap.range (Q : X →ₗ[ℂ] X) = (LinearMap.range (D : L →ₗ[ℂ] L)).map L.subtype := by
  rw [mem_idempotentsRangeLe_right_iff_blocks hKL Q]
  constructor
  · rintro ⟨h11, h12, hD, hDC⟩
    have hQ_eq : Q = blockOp hKL 0 0 (block22 hKL Q ∘L block21 hKL Q) (block22 hKL Q) := by
      conv_lhs => rw [← blockOp_blocks hKL Q, h11, h12, ← hDC]
    refine ⟨block21 hKL Q, block22 hKL Q, hD, hQ_eq, le_antisymm ?_ ?_⟩
    · rintro _ ⟨x, rfl⟩
      change Q x ∈ _
      rw [hQ_eq, blockOp_apply]; simp only [zero_apply, Submodule.coe_zero, add_zero, zero_add]
      refine ⟨_, ⟨block21 hKL Q (K.projectionOntoL L hKL x) +
        L.projectionOntoL K hKL.symm x, rfl⟩, ?_⟩
      simp [map_add]
    · rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
      exact ⟨(l : X), by change Q (l : X) = (block22 hKL Q l : X); rw [hQ_eq]; simp⟩
  · rintro ⟨C, D, hD, rfl, -⟩
    have hD' : D ∘L D = D := hD
    refine ⟨by simp, by simp, by simpa using hD, ?_⟩
    simp [← ContinuousLinearMap.comp_assoc, hD']

/-- Range-inclusion characterization of `idempotentsRangeLe L` as `blockOp hKL 0 0 C₁ D` with
idempotent `D` and `range C₁ ≤ range D`. -/
theorem mem_idempotentsRangeLe_right_iff_exists_range_le {K L : Submodule ℂ X}
    (hKL : K.IsTopCompl L) (Q : X →L[ℂ] X) :
    Q ∈ idempotentsRangeLe L ↔
      ∃ (C₁ : K →L[ℂ] L) (D : L →L[ℂ] L),
        IsIdempotentElem D ∧
          LinearMap.range (C₁ : K →ₗ[ℂ] L) ≤ LinearMap.range (D : L →ₗ[ℂ] L) ∧
          Q = blockOp hKL 0 0 C₁ D ∧
          LinearMap.range (Q : X →ₗ[ℂ] X) = (LinearMap.range (D : L →ₗ[ℂ] L)).map L.subtype := by
  rw [mem_idempotentsRangeLe_right_iff_exists hKL Q]
  constructor
  · rintro ⟨C, D, hD, hQ, hrange⟩
    exact ⟨D ∘L C, D, hD, by rintro _ ⟨k, rfl⟩; exact ⟨C k, rfl⟩, hQ, hrange⟩
  · rintro ⟨C₁, D, hD, hle, hQ, hrange⟩
    have hDC₁ : D ∘L C₁ = C₁ := ContinuousLinearMap.ext fun k => by
      rcases hle ⟨k, rfl⟩ with ⟨l, hl⟩
      change D (C₁ k) = C₁ k; change D l = C₁ k at hl
      rw [← hl]; exact DFunLike.congr_fun hD l
    exact ⟨C₁, D, hD, hDC₁.symm ▸ hQ, hrange⟩

/-- Block characterization of `idempotentsWithRange L` via `blockOp hKL 0 0 C (.id ℂ L)`. -/
theorem mem_idempotentsWithRange_right_iff_exists {K L : Submodule ℂ X}
    (hKL : K.IsTopCompl L) (Q : X →L[ℂ] X) :
    Q ∈ idempotentsWithRange L ↔ ∃ C : K →L[ℂ] L, Q = blockOp hKL 0 0 C (.id ℂ L) := by
  constructor
  · intro hQ
    obtain ⟨h11, h12, -, -⟩ := (mem_idempotentsRangeLe_right_iff_blocks hKL Q).mp
      (idempotentsWithRange_subset_idempotentsRangeLe L hQ)
    obtain ⟨hidem, hrange⟩ := mem_idempotentsWithRange_iff.mp hQ
    have h22 := ((isIdempotentElem_and_right_le_range_iff hKL Q).mp ⟨hidem, hrange.ge⟩).2.2.2
    exact ⟨block21 hKL Q, by conv_lhs => rw [← blockOp_blocks hKL Q, h11, h12, h22]⟩
  · rintro ⟨C, rfl⟩
    refine mem_idempotentsWithRange_iff.mpr ⟨by rw [blockOp_isIdempotentElem_iff]; simp, ?_⟩
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩; change blockOp hKL 0 0 C (.id ℂ L) x ∈ L
      rw [blockOp_apply]; simp only [zero_apply, Submodule.coe_zero, add_zero, zero_add]
      exact add_mem (SetLike.coe_mem _) (SetLike.coe_mem _)
    · intro x hx; let l : L := ⟨x, hx⟩
      exact ⟨(l : X), by change blockOp hKL 0 0 C (.id ℂ L) (l : X) = (l : X); simp⟩

theorem blockOp_lower_id_mul {K L : Submodule ℂ X} (hKL : K.IsTopCompl L) (C C' : K →L[ℂ] L) :
    blockOp hKL 0 0 C (.id ℂ L) * blockOp hKL 0 0 C' (.id ℂ L) =
      blockOp hKL 0 0 C' (.id ℂ L) := by rw [blockOp_mul]; simp

end Lemma37AndRemark39

end Papers.arxiv_2411_10118
