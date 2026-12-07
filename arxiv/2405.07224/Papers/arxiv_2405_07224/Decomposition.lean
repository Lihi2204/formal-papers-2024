module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Legacci, Panayotis Mertikopoulos,
   Bary Pradelski, "A geometric decomposition of finite games: Convergence vs. recurrence under
   exponential weights", arXiv:2405.07224, https://arxiv.org/abs/2405.07224v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07224.HarmonicEquivalence

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
# Strategic and Geometric Decompositions of Finite Games

This module formalizes the game decompositions and game-class comparisons in `arXiv:2405.07224v2`:

- Candogan et al. (2011) strategic decomposition (`eq:Candogan`) via the Hamming graph
  Laplacian on pure strategy profiles, with uniqueness up to strategic equivalence
  (`Body/Prelims.tex:135-150`);
- Theorem `thm:Hodge` (`eq:Hodge`, `eq:Hodge-vec`) decomposing any finite game into an exact
  potential game (whose effective replicator field is a Riemannian Shahshahani gradient) and a
  Shahshahani-incompressible game (`Body/Results.tex:16-34`, `App-Incompressible.tex:224-230`);
- Second part of Theorem `thm:harmonic` showing coincidence of `eq:Candogan` and `eq:Hodge` up to
  strategic equivalence (`Body/Results.tex:46-50`);
- Remark `rem:harmonic-vs-zero-sum` (`App-Incompressible.tex:283-299`), the $2 \times 3$ harmonic
  family `ex23Harmonic`, and the $2 \times 2 \times 2$ mixture tables (`App-Additional.tex`).

## Main declarations

- `Papers.arxiv_2405_07224.candoganDecomposition`: Candogan et al. decomposition into an exact
  potential game and a normalized harmonic game (`eq:Candogan`).
- `Papers.arxiv_2405_07224.candogan_unique_up_to_strategicEquivalence`,
  `Papers.arxiv_2405_07224.decomp_candogan_hodge_coincide`: uniqueness up to strategic
  equivalence (`thm:harmonic` Pt 2).
- `Papers.arxiv_2405_07224.hodgeGameDecomposition`: Theorem `thm:Hodge` (`eq:Hodge`,
  `eq:Hodge-vec`).
- `Papers.arxiv_2405_07224.isZeroSumGame_of_isNormalizedGame_of_isHarmonicGame`,
  `Papers.arxiv_2405_07224.isNonStrategic_of_isExactPotential_of_isHarmonicGame`,
  `Papers.arxiv_2405_07224.isMixedNashEquilibrium_barycenter_of_isHarmonicGame`,
  `Papers.arxiv_2405_07224.not_isStrictPureNashEquilibrium_of_isHarmonicGame`: structural
  properties in Remark `rem:harmonic-vs-zero-sum`.
- `Papers.arxiv_2405_07224.ex23Harmonic`, `Papers.arxiv_2405_07224.pot222Payoff`,
  `Papers.arxiv_2405_07224.harm222Payoff`: concrete $2 \times 3$ and $2 \times 2 \times 2$
  families.
-/

@[expose] public section

namespace Papers.arxiv_2405_07224

open scoped Manifold InnerProductSpace

section HammingLaplacianAndCandogan

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]

private def hammingSwap (i : ι) : ((∀ j, A j) × A i) ≃ ((∀ j, A j) × A i) where
  toFun p := (Function.update p.1 i p.2, p.1 i)
  invFun p := (Function.update p.1 i p.2, p.1 i)
  left_inv p := by
    ext j
    · by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    · simp
  right_inv p := by
    ext j
    · by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    · simp

/-- Graph Laplacian on the Hamming graph of pure action profiles $\mathcal{A} = \prod_i
\mathcal{A}_i$, mapping $\phi \mapsto \sum_{i, b} (\phi(a) - \phi(b; a_{-i}))$. -/
noncomputable def hammingLaplacian :
    EuclideanSpace ℝ (∀ j, A j) →ₗ[ℝ] EuclideanSpace ℝ (∀ j, A j) where
  toFun φ := WithLp.toLp 2 fun a ↦
    ∑ i : ι, ∑ b : A i, (φ a - φ (Function.update a i b))
  map_add' φ ψ := by
    ext a
    change (∑ i : ι, ∑ b : A i,
        ((φ a + ψ a) - (φ (Function.update a i b) + ψ (Function.update a i b)))) =
      (∑ i : ι, ∑ b : A i, (φ a - φ (Function.update a i b))) +
        ∑ i : ι, ∑ b : A i, (ψ a - ψ (Function.update a i b))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ ↦ by ring
  map_smul' c φ := by
    ext a
    change (∑ i : ι, ∑ b : A i, (c * φ a - c * φ (Function.update a i b))) =
      c * ∑ i : ι, ∑ b : A i, (φ a - φ (Function.update a i b))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by ring

private theorem hammingLaplacian_apply (φ : EuclideanSpace ℝ (∀ j, A j)) (a : ∀ j, A j) :
    hammingLaplacian φ a = ∑ i : ι, ∑ b : A i, (φ a - φ (Function.update a i b)) :=
  rfl

private theorem hammingLaplacian_symmetric (φ ψ : EuclideanSpace ℝ (∀ j, A j)) :
    ⟪hammingLaplacian φ, ψ⟫_ℝ = ⟪φ, hammingLaplacian ψ⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hammingLaplacian_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib]
  congr 1
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (hammingSwap (ι := ι) (A := A) i) _ _ fun p ↦ ?_
  have hfst : Function.update (hammingSwap (ι := ι) (A := A) i p).1 i
      (hammingSwap (ι := ι) (A := A) i p).2 = p.1 :=
    congrArg Prod.fst ((hammingSwap (ι := ι) (A := A) i).left_inv p)
  change ψ.ofLp p.1 * φ.ofLp (Function.update p.1 i p.2) =
    ψ.ofLp (Function.update (hammingSwap (ι := ι) (A := A) i p).1 i
      (hammingSwap (ι := ι) (A := A) i p).2) * φ.ofLp (hammingSwap (ι := ι) (A := A) i p).1
  rw [hfst]
  rfl

private theorem hammingLaplacian_inner_self (φ : EuclideanSpace ℝ (∀ j, A j)) :
    2 * ⟪hammingLaplacian φ, φ⟫_ℝ =
      ∑ i : ι, ∑ a : ∀ j, A j, ∑ b : A i, (φ a - φ (Function.update a i b)) ^ 2 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hammingLaplacian_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : (∑ a : ∀ j, A j, ∑ b : A i, φ a ^ 2) =
      ∑ a : ∀ j, A j, ∑ b : A i, φ (Function.update a i b) ^ 2 := by
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (hammingSwap (ι := ι) (A := A) i) _ _ fun p ↦ ?_
    have hfst : Function.update (hammingSwap (ι := ι) (A := A) i p).1 i
        (hammingSwap (ι := ι) (A := A) i p).2 = p.1 :=
      congrArg Prod.fst ((hammingSwap (ι := ι) (A := A) i).left_inv p)
    change φ.ofLp p.1 ^ 2 =
      φ.ofLp (Function.update (hammingSwap (ι := ι) (A := A) i p).1 i
        (hammingSwap (ι := ι) (A := A) i p).2) ^ 2
    rw [hfst]
  have hsq : (∑ a : ∀ j, A j, ∑ b : A i, (φ a - φ (Function.update a i b)) ^ 2) =
      (∑ a : ∀ j, A j, ∑ b : A i, φ a ^ 2) -
        2 * (∑ a : ∀ j, A j, ∑ b : A i, φ a * φ (Function.update a i b)) +
        ∑ a : ∀ j, A j, ∑ b : A i, φ (Function.update a i b) ^ 2 := by
    have hp (a : ∀ j, A j) (b : A i) :
        (φ a - φ (Function.update a i b)) ^ 2 =
          φ a ^ 2 - 2 * (φ a * φ (Function.update a i b)) + φ (Function.update a i b) ^ 2 := by
      ring
    simp_rw [hp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hlhs : 2 * (∑ a : ∀ j, A j, ∑ b : A i, φ a * (φ a - φ (Function.update a i b))) =
      2 * (∑ a : ∀ j, A j, ∑ b : A i, φ a ^ 2) -
        2 * (∑ a : ∀ j, A j, ∑ b : A i, φ a * φ (Function.update a i b)) := by
    have hsplit (a : ∀ j, A j) (b : A i) :
        φ a * (φ a - φ (Function.update a i b)) = φ a ^ 2 - φ a * φ (Function.update a i b) := by
      ring
    simp_rw [hsplit, Finset.sum_sub_distrib]
    ring
  have hlhs' : (∑ a : ∀ j, A j, ∑ b : A i, 2 * (φ a * (φ a - φ (Function.update a i b)))) =
      2 * ∑ a : ∀ j, A j, ∑ b : A i, φ a * (φ a - φ (Function.update a i b)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hlhs', hsq, ← h1, hlhs]
  ring

private theorem mem_ker_hammingLaplacian_iff (φ : EuclideanSpace ℝ (∀ j, A j)) :
    φ ∈ LinearMap.ker (hammingLaplacian (ι := ι) (A := A)) ↔
      ∀ (i : ι) (a : ∀ j, A j) (b : A i), φ (Function.update a i b) = φ a := by
  constructor
  · intro hφ i a b
    have h0 : ⟪hammingLaplacian φ, φ⟫_ℝ = 0 := by
      rw [LinearMap.mem_ker.mp hφ, inner_zero_left]
    have hsum : ∑ j : ι, ∑ c : ∀ k, A k, ∑ d : A j, (φ c - φ (Function.update c j d)) ^ 2 = 0 := by
      rw [← hammingLaplacian_inner_self φ, h0, mul_zero]
    have hnonneg : ∀ j ∈ Finset.univ,
        0 ≤ ∑ c : ∀ k, A k, ∑ d : A j, (φ c - φ (Function.update c j d)) ^ 2 := fun j _ ↦
      Finset.sum_nonneg fun c _ ↦ Finset.sum_nonneg fun d _ ↦ sq_nonneg _
    have hi := Finset.sum_eq_zero_iff_of_nonneg hnonneg |>.mp hsum i (Finset.mem_univ i)
    have ha := Finset.sum_eq_zero_iff_of_nonneg (fun c _ ↦
      Finset.sum_nonneg fun d _ ↦ sq_nonneg _) |>.mp hi a (Finset.mem_univ a)
    have hb := Finset.sum_eq_zero_iff_of_nonneg (fun d _ ↦ sq_nonneg _) |>.mp ha b
      (Finset.mem_univ b)
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hb)).symm
  · intro h
    rw [LinearMap.mem_ker]
    ext a
    simp only [hammingLaplacian_apply, h, sub_self, Finset.sum_const_zero, PiLp.zero_apply]

omit [Fintype ι] [∀ i, Fintype (A i)] in
private theorem eq_of_forall_update_eq [Finite ι] {φ : (∀ j, A j) → ℝ}
    (h : ∀ (i : ι) (a : ∀ j, A j) (b : A i), φ (Function.update a i b) = φ a)
    (a b : ∀ j, A j) :
    φ b = φ a := by
  let _ := Fintype.ofFinite ι
  let patch : Finset ι → (∀ j, A j) := fun s j ↦ if j ∈ s then b j else a j
  have hpatch : ∀ s : Finset ι, φ (patch s) = φ a := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have hp : patch ∅ = a := funext fun j ↦ by simp [patch]
      rw [hp]
    | @insert i s hi ih =>
      have hp : patch (insert i s) = Function.update (patch s) i (b i) := by
        ext j
        by_cases hji : j = i
        · subst hji; simp [patch]
        · simp [patch, hji]
      rw [hp, h i (patch s) (b i), ih]
  have huniv : patch Finset.univ = b := funext fun j ↦ by simp [patch]
  rw [← huniv, hpatch Finset.univ]

private theorem range_hammingLaplacian_eq_ker_orthogonal :
    LinearMap.range (hammingLaplacian (ι := ι) (A := A)) =
      (LinearMap.ker (hammingLaplacian (ι := ι) (A := A)))ᗮ := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rintro y ⟨φ, rfl⟩ z hz
    rw [real_inner_comm, hammingLaplacian_symmetric, LinearMap.mem_ker.mp hz, inner_zero_right]
  · have h1 := LinearMap.finrank_range_add_finrank_ker
      (hammingLaplacian (ι := ι) (A := A))
    have h2 := Submodule.finrank_add_finrank_orthogonal
      (LinearMap.ker (hammingLaplacian (ι := ι) (A := A)))
    omega

private theorem harmonicResidual_eq (u : ι → (∀ j, A j) → ℝ) (a : ∀ j, A j) :
    harmonicResidual u a =
      ∑ i : ι, ((∑ b : A i, u i (Function.update a i b)) - (Fintype.card (A i) : ℝ) * u i a) :=
  rfl

private theorem sum_harmonicResidual_eq_zero (u : ι → (∀ j, A j) → ℝ) :
    ∑ a : ∀ j, A j, harmonicResidual u a = 0 := by
  have heq : ∀ a : ∀ j, A j, harmonicResidual u a =
      ∑ i : ι, ((∑ b : A i, u i (Function.update a i b)) - ∑ _ : A i, u i a) := fun a ↦ by
    simp only [harmonicResidual_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp_rw [heq]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp_rw [Finset.sum_sub_distrib]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  have hswap := Fintype.sum_equiv (hammingSwap (ι := ι) (A := A) i)
    (fun p ↦ u i (hammingSwap (ι := ι) (A := A) i p).1) (fun p ↦ u i p.1) fun _ ↦ rfl
  change (∑ p : (∀ j, A j) × A i, u i (Function.update p.1 i p.2)) -
      ∑ p : (∀ j, A j) × A i, u i p.1 = 0
  have hl : (∑ p : (∀ j, A j) × A i, u i (Function.update p.1 i p.2)) =
      ∑ p : (∀ j, A j) × A i, u i p.1 := by
    simpa [hammingSwap] using hswap
  rw [hl, sub_self]

/-- Any game residual lies in the range of `hammingLaplacian`, yielding a pure-profile potential `φ`
such that `u - φ` is harmonic. -/
theorem exists_potential_sub_isHarmonicGame (u : ι → (∀ j, A j) → ℝ) :
    ∃ φ : (∀ j, A j) → ℝ, IsHarmonicGame (fun i a ↦ u i a - φ a) := by
  let f : EuclideanSpace ℝ (∀ j, A j) :=
    WithLp.toLp 2 fun a ↦ -harmonicResidual u a
  have hf_orth : f ∈ (LinearMap.ker (hammingLaplacian (ι := ι) (A := A)))ᗮ := by
    intro φ hφ
    have hconst := eq_of_forall_update_eq ((mem_ker_hammingLaplacian_iff φ).mp hφ)
    by_cases hne : Nonempty (∀ j, A j)
    · let a₀ : ∀ j, A j := Classical.arbitrary (∀ j, A j)
      have hf_eq : ⟪φ, f⟫_ℝ = ∑ a : ∀ j, A j, φ a * -harmonicResidual u a := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        refine Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
      have hterm : ∀ a : ∀ j, A j, φ a * -harmonicResidual u a =
          -(φ a₀ * harmonicResidual u a) := fun a ↦ by
        rw [hconst a a₀]; ring
      rw [hf_eq]
      simp_rw [hterm, Finset.sum_neg_distrib, ← Finset.mul_sum, sum_harmonicResidual_eq_zero,
        mul_zero, neg_zero]
    · let _ : IsEmpty (∀ j, A j) := not_nonempty_iff.mp hne
      simp [PiLp.inner_apply]
  rw [← range_hammingLaplacian_eq_ker_orthogonal] at hf_orth
  obtain ⟨φ, hφ⟩ := hf_orth
  refine ⟨fun a ↦ φ a, fun a ↦ ?_⟩
  have ha : ∑ i : ι, ∑ b : A i, (φ a - φ (Function.update a i b)) = -harmonicResidual u a :=
    congrArg (fun v : EuclideanSpace ℝ (∀ j, A j) ↦ v a) hφ
  have hres : (∑ i : ι, ∑ b : A i, ((u i (Function.update a i b) - φ (Function.update a i b)) -
        (u i a - φ a))) =
      harmonicResidual u a + ∑ i : ι, ∑ b : A i, (φ a - φ (Function.update a i b)) := by
    rw [harmonicResidual_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [hres, ha]
  ring

/-- **Candogan et al. (2011) strategic decomposition (`eq:Candogan`)**: every finite game decomposes
as `u = uPot + uHarm` where `uPot` is an exact potential game and `uHarm` is normalized harmonic. -/
theorem candoganDecomposition [∀ i, Nonempty (A i)] (u : ι → (∀ j, A j) → ℝ) :
    ∃ uPot uHarm : ι → (∀ j, A j) → ℝ,
      (∀ i a, u i a = uPot i a + uHarm i a) ∧
      (∃ φ : (∀ j, A j) → ℝ, GameTheory.IsExactPotential uPot φ) ∧
      IsHarmonicGame uHarm ∧ IsNormalizedGame uHarm := by
  obtain ⟨φ, hw_harm⟩ := exists_potential_sub_isHarmonicGame u
  let w : ι → (∀ j, A j) → ℝ := fun i a ↦ u i a - φ a
  let g : ι → (∀ j, A j) → ℝ := fun i a ↦
    (Fintype.card (A i) : ℝ)⁻¹ * ∑ b : A i, w i (Function.update a i b)
  let uPot : ι → (∀ j, A j) → ℝ := fun i a ↦ φ a + g i a
  let uHarm : ι → (∀ j, A j) → ℝ := fun i a ↦ w i a - g i a
  have hg_nonstrat : IsNonStrategic g := fun i a c ↦ by
    dsimp only [g]
    congr 1
    exact Finset.sum_congr rfl fun b _ ↦ by rw [Function.update_idem]
  refine ⟨uPot, uHarm, fun i a ↦ ?_, ⟨φ, fun a i b ↦ ?_⟩, ?_, fun i a ↦ ?_⟩
  · dsimp only [uPot, uHarm, w]; ring
  · have hg := hg_nonstrat i a b
    dsimp only [uPot]
    linarith
  · have hseq : IsStrategicallyEquivalent w uHarm :=
      (isStrategicallyEquivalent_iff_sub_isNonStrategic w uHarm).mpr (fun i a b ↦ by
        dsimp only [uHarm]
        have hg := hg_nonstrat i a b
        linarith)
    exact (isHarmonicGame_iff_of_isStrategicallyEquivalent hseq).mp hw_harm
  · have hcard : (Fintype.card (A i) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    dsimp only [uHarm]
    have hg_const : ∀ b : A i, g i (Function.update a i b) = g i a :=
      fun b ↦ hg_nonstrat i a b
    simp_rw [Finset.sum_sub_distrib, hg_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp only [g]
    field_simp [hcard]
    ring

/-- The only game that is both exact-potential and harmonic is non-strategic
(`rem:harmonic-vs-zero-sum`). -/
theorem isNonStrategic_of_isExactPotential_of_isHarmonicGame {d : ι → (∀ j, A j) → ℝ}
    {ψ : (∀ j, A j) → ℝ} (hpot : GameTheory.IsExactPotential d ψ) (hharm : IsHarmonicGame d) :
    IsNonStrategic d := by
  let ψE : EuclideanSpace ℝ (∀ j, A j) := WithLp.toLp 2 ψ
  have hker : ψE ∈ LinearMap.ker (hammingLaplacian (ι := ι) (A := A)) := by
    rw [LinearMap.mem_ker]
    ext a
    change ∑ i : ι, ∑ b : A i, (ψ a - ψ (Function.update a i b)) = 0
    have ha := hharm a
    have hcongr : (∑ i : ι, ∑ b : A i, (ψ a - ψ (Function.update a i b))) =
        -∑ i : ι, ∑ b : A i, (d i (Function.update a i b) - d i a) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [hpot a i b]
      ring
    rw [hcongr, ha, neg_zero]
  have hupd := (mem_ker_hammingLaplacian_iff ψE).mp hker
  intro i a b
  have heq := hpot a i b
  have hψ := hupd i a b
  change ψ (Function.update a i b) = ψ a at hψ
  linarith

/-- Uniqueness up to strategic equivalence of Candogan et al. (`eq:Candogan`). -/
theorem candogan_unique_up_to_strategicEquivalence {u p₁ h₁ p₂ h₂ : ι → (∀ j, A j) → ℝ}
    (hdec₁ : ∀ i a, u i a = p₁ i a + h₁ i a) (hdec₂ : ∀ i a, u i a = p₂ i a + h₂ i a)
    (hp₁ : ∃ φ₁ : (∀ j, A j) → ℝ, GameTheory.IsExactPotential p₁ φ₁)
    (hh₁ : IsHarmonicGame h₁)
    (hp₂ : ∃ φ₂ : (∀ j, A j) → ℝ, GameTheory.IsExactPotential p₂ φ₂)
    (hh₂ : IsHarmonicGame h₂) :
    IsStrategicallyEquivalent p₁ p₂ ∧ IsStrategicallyEquivalent h₁ h₂ := by
  obtain ⟨φ₁, hφ₁⟩ := hp₁
  obtain ⟨φ₂, hφ₂⟩ := hp₂
  let d : ι → (∀ j, A j) → ℝ := fun i a ↦ p₂ i a - p₁ i a
  have hd_pot : GameTheory.IsExactPotential d (fun a ↦ φ₂ a - φ₁ a) := fun a i b ↦ by
    dsimp only [d]
    have e1 := hφ₁ a i b
    have e2 := hφ₂ a i b
    linarith
  have hd_eq : d = fun i a ↦ h₁ i a - h₂ i a := by
    ext i a
    have e1 := hdec₁ i a
    have e2 := hdec₂ i a
    dsimp only [d]
    linarith
  have hd_harm : IsHarmonicGame d := hd_eq ▸ hh₁.sub hh₂
  have hd_ns : IsNonStrategic d :=
    isNonStrategic_of_isExactPotential_of_isHarmonicGame hd_pot hd_harm
  refine ⟨(isStrategicallyEquivalent_iff_sub_isNonStrategic p₁ p₂).mpr hd_ns, ?_⟩
  rw [isStrategicallyEquivalent_iff_sub_isNonStrategic]
  intro i a b
  have := hd_ns i a b
  have e1 := hdec₁ i a
  have e2 := hdec₂ i a
  have e1b := hdec₁ i (Function.update a i b)
  have e2b := hdec₂ i (Function.update a i b)
  dsimp only [d] at this
  linarith

end HammingLaplacianAndCandogan

section HodgeTheorem

open TauCeti.Manifold

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]

/-- **Theorem `thm:Hodge`** (`Body/Results.tex:16-34`, `App-Incompressible.tex:224-230`):
every finite game decomposes as
$\mathcal{G} = \mathcal{G}_{\mathrm{pot}} + \mathcal{G}_{\mathrm{inc}}$
where $\mathcal{G}_{\mathrm{pot}}$ is an exact potential game (with effective replicator field
equal to the Riemannian Shahshahani gradient of the potential) and $\mathcal{G}_{\mathrm{inc}}$ is
Shahshahani-incompressible (with vanishing `TauCeti.Manifold.divergence`). -/
theorem hodgeGameDecomposition (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i) :
    ∃ (uPot uInc : ι → (∀ j, A j) → ℝ) (φ : (∀ j, A j) → ℝ),
      (∀ i a, u i a = uPot i a + uInc i a) ∧
      GameTheory.IsExactPotential uPot φ ∧
      IsIncompressibleGame uInc a₀ ∧
      (∀ x : Weights ι A, repField u x = repField uPot x + repField uInc x) ∧
      (effRepField u a₀ = effRepField uPot a₀ + effRepField uInc a₀) ∧
      (∀ z : TauCeti.WithMetric (effProdShahMetric a₀), ∀ i μ,
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (z.ofWithMetric : EffWeights A a₀)
          (TauCeti.Manifold.tangentSpaceOpenEquiv z.ofWithMetric
            (mfderiv 𝓘(ℝ, EffWeights A a₀) 𝓘(ℝ, EffWeights A a₀)
              TauCeti.WithMetric.ofWithMetric z
              (mgradient 𝓘(ℝ, EffWeights A a₀)
                (fun w : TauCeti.WithMetric (effProdShahMetric a₀) ↦
                  effFun a₀ (multilinearExt φ) w.ofWithMetric.1) z)))) i μ =
          effRepField uPot a₀ z.ofWithMetric.1 i μ) ∧
      (∀ z : TauCeti.WithMetric (effProdShahMetric a₀),
        TauCeti.Manifold.divergence 𝓘(ℝ, EffWeights A a₀)
          (liftWithMetricField (effProdShahMetric a₀) (effRepField uInc a₀)) z = 0) := by
  have _ : ∀ i, Nonempty (A i) := fun i ↦ ⟨a₀ i⟩
  obtain ⟨uPot, uHarm, hdec, ⟨φ, hφ⟩, hharm, _⟩ := candoganDecomposition u
  have hinc : IsIncompressibleGame uHarm a₀ :=
    (isHarmonicGame_iff_isIncompressibleGame uHarm a₀).mp hharm
  have hdiv : ∀ z : TauCeti.WithMetric (effProdShahMetric a₀),
      TauCeti.Manifold.divergence 𝓘(ℝ, EffWeights A a₀)
        (liftWithMetricField (effProdShahMetric a₀) (effRepField uHarm a₀)) z = 0 :=
    (isHarmonicGame_iff_tauCeti_divergence_zero uHarm a₀).mp hharm
  refine ⟨uPot, uHarm, φ, hdec, hφ, hinc, fun x ↦ ?_, ?_, (kimuraMaximumPrinciple uPot a₀ φ).mp hφ,
    hdiv⟩
  · ext i a
    simp only [Pi.add_apply, repField_apply]
    have hv : payoffField u x = payoffField uPot x + payoffField uHarm x := by
      have hu : u = fun j b ↦ uPot j b + uHarm j b := by ext j b; exact hdec j b
      rw [hu, payoffField_add]
      rfl
    simp only [hv, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  · ext xe i μ
    simp only [Pi.add_apply, effRepField_apply]
    have hve : effPayoffField u a₀ xe = effPayoffField uPot a₀ xe + effPayoffField uHarm a₀ xe := by
      have hu : u = fun j b ↦ uPot j b + uHarm j b := by ext j b; exact hdec j b
      rw [hu, effPayoffField_add]
      rfl
    simp only [hve, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring

/-- **Theorem `thm:harmonic` (second statement)**: up to strategic equivalence, the strategic
decomposition (`eq:Candogan`) and the Riemannian Hodge decomposition (`eq:Hodge`) coincide. -/
theorem decomp_candogan_hodge_coincide {u p₁ h₁ p₂ h₂ : ι → (∀ j, A j) → ℝ} (a₀ : ∀ i, A i)
    (hdec₁ : ∀ i a, u i a = p₁ i a + h₁ i a) (hdec₂ : ∀ i a, u i a = p₂ i a + h₂ i a)
    (hp₁ : ∃ φ₁ : (∀ j, A j) → ℝ, GameTheory.IsExactPotential p₁ φ₁)
    (hh₁ : IsHarmonicGame h₁)
    (hp₂ : ∃ φ₂ : (∀ j, A j) → ℝ, GameTheory.IsExactPotential p₂ φ₂)
    (hinc₂ : IsIncompressibleGame h₂ a₀) :
    IsStrategicallyEquivalent p₁ p₂ ∧ IsStrategicallyEquivalent h₁ h₂ :=
  candogan_unique_up_to_strategicEquivalence hdec₁ hdec₂ hp₁ hh₁ hp₂
    ((isHarmonicGame_iff_isIncompressibleGame h₂ a₀).mpr hinc₂)

end HodgeTheorem

section HarmonicVsZeroSumRemark

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]

/-- **Remark `rem:harmonic-vs-zero-sum`**: a normalized harmonic game in which all players have the
same number of pure strategies is zero-sum. -/
theorem isZeroSumGame_of_isNormalizedGame_of_isHarmonicGame {u : ι → (∀ j, A j) → ℝ} {n : ℕ}
    (hnorm : IsNormalizedGame u) (hharm : IsHarmonicGame u) (hcard : ∀ i, Fintype.card (A i) = n) :
    IsZeroSumGame u := by
  intro a
  by_cases hι : IsEmpty ι
  · exact Finset.sum_eq_zero fun i _ ↦ (IsEmpty.false i).elim
  · obtain ⟨i₀⟩ := not_isEmpty_iff.mp hι
    have hnpos : 0 < n := by
      rw [← hcard i₀]
      exact Fintype.card_pos_iff.mpr ⟨a i₀⟩
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnpos.ne'
    have hres := (isHarmonicGame_iff_harmonicResidual_eq_zero u).mp hharm a
    have hres' : (n : ℝ) * ∑ i : ι, u i a = 0 := by
      have h1 : ∀ i : ι, ∑ b : A i, u i (Function.update a i b) = 0 := fun i ↦ hnorm i a
      simp_rw [harmonicResidual_eq, h1, hcard, zero_sub, Finset.sum_neg_distrib,
        ← Finset.mul_sum] at hres
      linarith
    exact (mul_eq_zero.mp hres').resolve_left hn0

/-- **Remark `rem:harmonic-vs-zero-sum`**: every harmonic game admits the barycenter profile as a
fully mixed Nash equilibrium. -/
theorem isMixedNashEquilibrium_barycenter_of_isHarmonicGame [∀ i, Nonempty (A i)]
    {u : ι → (∀ j, A j) → ℝ} (hharm : IsHarmonicGame u) :
    GameTheory.IsMixedNashEquilibrium u (barycenterProfile (ι := ι) (A := A)) := by
  classical
  rw [isMixedNashEquilibrium_iff_payoffField]
  let xb : Weights ι A := profileWeights (barycenterProfile (ι := ι) (A := A))
  have hconst_pay : ∀ i (c : A i),
      (Fintype.card (A i) : ℝ) * payoffField u xb i c =
        ∑ b : A i, payoffField u xb i b := by
    intro i c
    let C : ℝ := ∏ j ∈ Finset.univ.erase i, (Fintype.card (A j) : ℝ)⁻¹
    have hCpos : 0 < C := Finset.prod_pos fun j _ ↦
      inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
    have hpay_eq (d : A i) :
        payoffField u xb i d = C * ∑ a : (∀ j, A j) with a i = d, u i a := by
      rw [payoffField_eq_sum]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hprod : ∏ j ∈ Finset.univ.erase i, xb j (a j) = C :=
        Finset.prod_congr rfl fun j _ ↦ by simp [xb, barycenterProfile_weights_apply]
      rw [hprod, mul_comm]
    let Sc := {a : ∀ j, A j | a i = c}
    have hres_sum : ∑ a : ∀ j, A j with a i = c, harmonicResidual u a = 0 :=
      Finset.sum_eq_zero fun a _ ↦ (isHarmonicGame_iff_harmonicResidual_eq_zero u).mp hharm a
    have hsplit : (∑ a : ∀ j, A j with a i = c, harmonicResidual u a) =
        ∑ k : ι, ∑ a : ∀ j, A j with a i = c,
          ((∑ b : A k, u k (Function.update a k b)) - (Fintype.card (A k) : ℝ) * u k a) := by
      simp_rw [harmonicResidual_eq]
      exact Finset.sum_comm
    rw [hsplit] at hres_sum
    have hother (k : ι) (hki : k ≠ i) :
        (∑ a : ∀ j, A j with a i = c,
          ((∑ b : A k, u k (Function.update a k b)) - (Fintype.card (A k) : ℝ) * u k a)) = 0 := by
      have hterm : ∀ a : ∀ j, A j,
          ((∑ b : A k, u k (Function.update a k b)) - (Fintype.card (A k) : ℝ) * u k a) =
            (∑ b : A k, u k (Function.update a k b)) - ∑ _ : A k, u k a := fun a ↦ by
        simp
      simp_rw [hterm, Finset.sum_sub_distrib]
      let eSub : (↥(Finset.univ.filter fun a : ∀ j, A j ↦ a i = c) × A k) ≃
          (↥(Finset.univ.filter fun a : ∀ j, A j ↦ a i = c) × A k) :=
        { toFun := fun p ↦ (⟨Function.update p.1.1 k p.2, by
            have ha := p.1.2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
            rw [Function.update_of_ne hki.symm, ha]⟩, p.1.1 k)
          invFun := fun p ↦ (⟨Function.update p.1.1 k p.2, by
            have ha := p.1.2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
            rw [Function.update_of_ne hki.symm, ha]⟩, p.1.1 k)
          left_inv := fun p ↦ by
            apply Prod.ext
            · apply Subtype.ext; ext j
              by_cases hjk : j = k
              · subst hjk; simp
              · simp [hjk]
            · simp
          right_inv := fun p ↦ by
            apply Prod.ext
            · apply Subtype.ext; ext j
              by_cases hjk : j = k
              · subst hjk; simp
              · simp [hjk]
            · simp }
      have h1 : (∑ a ∈ Finset.univ.filter (fun a : ∀ j, A j ↦ a i = c),
            ∑ b : A k, u k (Function.update a k b)) =
          ∑ p : ↥(Finset.univ.filter fun a : ∀ j, A j ↦ a i = c) × A k,
            u k (eSub p).1.1 := by
        rw [Fintype.sum_prod_type]
        simp_rw [← Finset.sum_coe_sort (Finset.univ.filter fun a : ∀ j, A j ↦ a i = c)]
        rfl
      have h2 : (∑ a ∈ Finset.univ.filter (fun a : ∀ j, A j ↦ a i = c),
            ∑ _ : A k, u k a) =
          ∑ p : ↥(Finset.univ.filter fun a : ∀ j, A j ↦ a i = c) × A k, u k p.1.1 := by
        rw [Fintype.sum_prod_type]
        simp_rw [← Finset.sum_coe_sort (Finset.univ.filter fun a : ∀ j, A j ↦ a i = c)]
      rw [h1, h2, Fintype.sum_equiv eSub _ (fun p ↦ u k p.1.1) fun _ ↦ rfl, sub_self]
    rw [Finset.sum_eq_single i (fun k _ hki ↦ hother k hki)
      (fun hi ↦ (hi (Finset.mem_univ i)).elim)] at hres_sum
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hres_sum
    rw [Finset.sum_comm] at hres_sum
    have hfib (b : A i) :
        (∑ a ∈ Finset.univ.filter (fun a : ∀ j, A j ↦ a i = c), u i (Function.update a i b)) =
          ∑ a ∈ Finset.univ.filter (fun a : ∀ j, A j ↦ a i = b), u i a := by
      refine Finset.sum_bij (fun a _ ↦ Function.update a i b) ?_ ?_ ?_ ?_
      · intro a _; simp
      · intro a₁ ha₁ a₂ ha₂ heq
        have h1 : a₁ i = c := (Finset.mem_filter.mp ha₁).2
        have h2 : a₂ i = c := (Finset.mem_filter.mp ha₂).2
        ext j
        by_cases hji : j = i
        · subst hji; exact h1.trans h2.symm
        · have hj := congrFun heq j
          simpa [Function.update_of_ne hji] using hj
      · intro a ha
        have hab : a i = b := (Finset.mem_filter.mp ha).2
        refine ⟨Function.update a i c, by simp, ?_⟩
        ext j
        by_cases hji : j = i
        · subst hji; simp [hab]
        · simp [Function.update_of_ne hji]
      · intro _ _; rfl
    simp_rw [hfib] at hres_sum
    have hmulC := congrArg (C * ·) hres_sum
    rw [mul_zero, mul_sub, Finset.mul_sum] at hmulC
    simp_rw [← hpay_eq] at hmulC
    have hl : C * ((Fintype.card (A i) : ℝ) *
        ∑ a ∈ Finset.univ.filter (fun a : ∀ j, A j ↦ a i = c), u i a) =
        (Fintype.card (A i) : ℝ) * payoffField u xb i c := by
      rw [hpay_eq c]; ring
    rw [hl] at hmulC
    linarith
  intro i y hy
  have hcard : (Fintype.card (A i) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let avg : ℝ := (Fintype.card (A i) : ℝ)⁻¹ * ∑ b : A i, payoffField u xb i b
  have hpay_avg : ∀ c : A i, payoffField u xb i c = avg := fun c ↦ by
    have hc := hconst_pay i c
    dsimp only [avg]
    field_simp [hcard]
    linarith
  have hL : ∑ a : A i,
      payoffField u (profileWeights (barycenterProfile (ι := ι) (A := A))) i a * y i a = avg := by
    change ∑ a : A i, payoffField u xb i a * y i a = avg
    simp_rw [hpay_avg, ← Finset.mul_sum, (hy i).2, mul_one]
  have hR : ∑ a : A i,
      payoffField u (profileWeights (barycenterProfile (ι := ι) (A := A))) i a *
        (barycenterProfile (ι := ι) (A := A) i).weights a = avg := by
    change ∑ a : A i, payoffField u xb i a *
      (barycenterProfile (ι := ι) (A := A) i).weights a = avg
    simp_rw [hpay_avg, ← Finset.mul_sum, (barycenterProfile (ι := ι) (A := A) i).total_of_fintype,
      mul_one]
  rw [hL, hR]

/-- **Remark `rem:harmonic-vs-zero-sum`**: a harmonic game with at least one nontrivial player
action set cannot admit any strict pure-strategy Nash equilibrium. -/
theorem not_isStrictPureNashEquilibrium_of_isHarmonicGame {u : ι → (∀ j, A j) → ℝ}
    (hharm : IsHarmonicGame u) (hne : ∃ i : ι, Nontrivial (A i)) (a : ∀ j, A j) :
    ¬ IsStrictPureNashEquilibrium u a := by
  intro hstrict
  obtain ⟨i₀, hi₀⟩ := hne
  obtain ⟨b₀, hb₀⟩ := exists_ne (a i₀)
  have hle : ∀ (i : ι) (b : A i), u i (Function.update a i b) - u i a ≤ 0 := fun i b ↦ by
    by_cases hba : b = a i
    · subst hba; simp
    · exact (sub_neg.mpr (hstrict i b hba)).le
  have hneg : u i₀ (Function.update a i₀ b₀) - u i₀ a < 0 := sub_neg.mpr (hstrict i₀ b₀ hb₀)
  have hsum_neg : (∑ i : ι, ∑ b : A i, (u i (Function.update a i b) - u i a)) < 0 := by
    refine (Finset.sum_lt_sum (fun i _ ↦ Finset.sum_nonpos fun b _ ↦ hle i b) ?_).trans_eq
      (by simp)
    refine ⟨i₀, Finset.mem_univ i₀, ?_⟩
    exact (Finset.sum_lt_sum (fun b _ ↦ hle i₀ b) ⟨b₀, Finset.mem_univ b₀, hneg⟩).trans_eq
      (by simp)
  linarith [hharm a]

/-- Action sets for the minimal $2 \times 3$ harmonic family (`App-Incompressible.tex:289-296`):
`Fin 2` for player 0 and `Fin 3` for player 1. -/
abbrev Ex23Action : Fin 2 → Type
  | 0 => Fin 2
  | 1 => Fin 3

/-- `Fintype` instances on `Ex23Action`. -/
scoped instance instFintypeEx23Action : ∀ j : Fin 2, Fintype (Ex23Action j)
  | 0 => inferInstanceAs (Fintype (Fin 2))
  | 1 => inferInstanceAs (Fintype (Fin 3))

private theorem fin2_cases (k : Fin 2) : k = 0 ∨ k = 1 := by
  fin_cases k <;> simp

private theorem fin3_cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  fin_cases k <;> simp

private theorem sum_ex23_zero (f : Ex23Action 0 → ℝ) :
    ∑ x : Ex23Action 0, f x = f (0 : Fin 2) + f (1 : Fin 2) := by
  have h : (∑ x : Ex23Action 0, f x) = ∑ x : Fin 2, f x :=
    Fintype.sum_equiv (Equiv.refl (Fin 2)) _ _ fun _ ↦ rfl
  rw [h, Fin.sum_univ_two]

private theorem sum_ex23_one (f : Ex23Action 1 → ℝ) :
    ∑ x : Ex23Action 1, f x = f (0 : Fin 3) + f (1 : Fin 3) + f (2 : Fin 3) := by
  have h : (∑ x : Ex23Action 1, f x) = ∑ x : Fin 3, f x :=
    Fintype.sum_equiv (Equiv.refl (Fin 3)) _ _ fun _ ↦ rfl
  rw [h, Fin.sum_univ_three]

/-- Minimal $2 \times 3$ harmonic family from Remark `rem:harmonic-vs-zero-sum`
(`App-Incompressible.tex:289-296`), which is never zero-sum (and never strategically equivalent to
any zero-sum game) except when $a = b = 0$. -/
noncomputable def ex23Harmonic (a b : ℝ) : Fin 2 → (∀ j : Fin 2, Ex23Action j) → ℝ
  | 0, p =>
      let v : ℝ := match (p 1 : Fin 3) with | 0 => a | 1 => b | 2 => -a - b
      if (p 0 : Fin 2) = 0 then v else -v
  | 1, p =>
      let v : ℝ := match (p 1 : Fin 3) with | 0 => a | 1 => b | 2 => -a - b
      (-2 / 3 : ℝ) * (if (p 0 : Fin 2) = 0 then v else -v)

theorem ex23Harmonic_isHarmonicGame (a b : ℝ) : IsHarmonicGame (ex23Harmonic a b) := by
  intro p
  obtain h0 | h0 := fin2_cases (p 0) <;> obtain h1 | h1 | h1 := fin3_cases (p 1)
  all_goals
    rw [Fin.sum_univ_two, sum_ex23_zero, sum_ex23_one]
    simp only [ex23Harmonic, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), h0, h1]
    norm_num
    ring

theorem ex23Harmonic_isZeroSumGame_iff (a b : ℝ) :
    IsZeroSumGame (ex23Harmonic a b) ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro hz
    have h0 := hz (fun | 0 => (0 : Fin 2) | 1 => (0 : Fin 3))
    have h1 := hz (fun | 0 => (0 : Fin 2) | 1 => (1 : Fin 3))
    simp [Fin.sum_univ_two, ex23Harmonic] at h0 h1
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩ p
    obtain h0 | h0 := fin2_cases (p 0) <;> obtain h1 | h1 | h1 := fin3_cases (p 1)
    all_goals simp [Fin.sum_univ_two, ex23Harmonic, h0, h1]

theorem ex23Harmonic_strategicallyEquivalent_isZeroSumGame_iff (a b : ℝ) :
    (∃ u', IsStrategicallyEquivalent (ex23Harmonic a b) u' ∧ IsZeroSumGame u') ↔
      a = 0 ∧ b = 0 := by
  constructor
  · rintro ⟨u', hseq, hzs⟩
    have four_cycle (c₀ c₁ : Fin 3) :
        let p00 : ∀ j : Fin 2, Ex23Action j := fun | 0 => (0 : Fin 2) | 1 => c₀
        let p10 : ∀ j : Fin 2, Ex23Action j := fun | 0 => (1 : Fin 2) | 1 => c₀
        let p11 : ∀ j : Fin 2, Ex23Action j := fun | 0 => (1 : Fin 2) | 1 => c₁
        let p01 : ∀ j : Fin 2, Ex23Action j := fun | 0 => (0 : Fin 2) | 1 => c₁
        (ex23Harmonic a b 0 p10 - ex23Harmonic a b 0 p00) -
          (ex23Harmonic a b 1 p11 - ex23Harmonic a b 1 p10) -
          (ex23Harmonic a b 0 p11 - ex23Harmonic a b 0 p01) +
          (ex23Harmonic a b 1 p01 - ex23Harmonic a b 1 p00) = 0 := by
      intro p00 p10 p11 p01
      have e1 := hseq 0 p00 (1 : Fin 2)
      have e2 := hseq 1 p10 c₁
      have e3 := hseq 0 p01 (1 : Fin 2)
      have e4 := hseq 1 p00 c₁
      have hu00 := hzs p00
      have hu10 := hzs p10
      have hu11 := hzs p11
      have hu01 := hzs p01
      simp only [Fin.sum_univ_two] at hu00 hu10 hu11 hu01
      have up00_1 : Function.update p00 0 (1 : Fin 2) = p10 := by ext j; fin_cases j <;> rfl
      have up10_c1 : Function.update p10 1 c₁ = p11 := by ext j; fin_cases j <;> rfl
      have up01_1 : Function.update p01 0 (1 : Fin 2) = p11 := by ext j; fin_cases j <;> rfl
      have up00_c1 : Function.update p00 1 c₁ = p01 := by ext j; fin_cases j <;> rfl
      rw [up00_1] at e1; rw [up10_c1] at e2; rw [up01_1] at e3; rw [up00_c1] at e4
      linarith
    have hc01 := four_cycle 0 1
    have hc02 := four_cycle 0 2
    simp [ex23Harmonic] at hc01 hc02
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    exact ⟨ex23Harmonic 0 0, isStrategicallyEquivalent_refl _,
      (ex23Harmonic_isZeroSumGame_iff 0 0).mpr ⟨rfl, rfl⟩⟩

/-- $2 \times 2 \times 2$ potential game payoffs $u_p$ from Appendix `App-Additional.tex:19-53`. -/
def pot222Payoff : Fin 3 → (∀ _ : Fin 3, Fin 2) → ℝ
  | 0, a => match a 0, a 1, a 2 with
    | 0, 0, 0 => -14 | 1, 0, 0 => -8 | 0, 1, 0 => -18 | 1, 1, 0 => -7
    | 0, 0, 1 => 13  | 1, 0, 1 => 8  | 0, 1, 1 => -8  | 1, 1, 1 => 1
  | 1, a => match a 0, a 1, a 2 with
    | 0, 0, 0 => -16 | 1, 0, 0 => -16 | 0, 1, 0 => 2  | 1, 1, 0 => 7
    | 0, 0, 1 => 6   | 1, 0, 1 => 0   | 0, 1, 1 => -1 | 1, 1, 1 => 7
  | 2, a => match a 0, a 1, a 2 with
    | 0, 0, 0 => -7 | 1, 0, 0 => 0 | 0, 1, 0 => 2  | 1, 1, 0 => 8
    | 0, 0, 1 => 8  | 1, 0, 1 => 4 | 0, 1, 1 => -8 | 1, 1, 1 => -4

/-- Exact potential for `pot222Payoff`. -/
def pot222Potential : (∀ _ : Fin 3, Fin 2) → ℝ
  | a => match a 0, a 1, a 2 with
    | 0, 0, 0 => 0  | 1, 0, 0 => 6  | 0, 1, 0 => 18 | 1, 1, 0 => 29
    | 0, 0, 1 => 15 | 1, 0, 1 => 10 | 0, 1, 1 => 8  | 1, 1, 1 => 17

theorem pot222_isExactPotential : GameTheory.IsExactPotential pot222Payoff pot222Potential := by
  intro a i b
  fin_cases i
  all_goals
    obtain h0 | h0 := fin2_cases (a 0) <;> obtain h1 | h1 := fin2_cases (a 1) <;>
      obtain h2 | h2 := fin2_cases (a 2) <;> fin_cases b
    all_goals simp [pot222Payoff, pot222Potential, h0, h1, h2]
  all_goals norm_num

/-- $2 \times 2 \times 2$ harmonic game payoffs $u_h$ from Appendix `App-Additional.tex:55-88`. -/
def harm222Payoff : Fin 3 → (∀ _ : Fin 3, Fin 2) → ℝ
  | 0, a => match a 0, a 1, a 2 with
    | 0, 0, 0 => 7   | 1, 0, 0 => 2  | 0, 1, 0 => 1  | 1, 1, 0 => 7
    | 0, 0, 1 => -29 | 1, 0, 1 => -6 | 0, 1, 1 => 24 | 1, 1, 1 => 0
  | 1, a => match a 0, a 1, a 2 with
    | 0, 0, 0 => -15 | 1, 0, 0 => -3 | 0, 1, 0 => -10 | 1, 1, 0 => 2
    | 0, 0, 1 => 23  | 1, 0, 1 => -9 | 0, 1, 1 => 0   | 1, 1, 1 => 4
  | 2, a => match a 0, a 1, a 2 with
    | 0, 0, 0 => -8 | 1, 0, 0 => 4  | 0, 1, 0 => 1 | 1, 1, 0 => -6
    | 0, 0, 1 => -8 | 1, 0, 1 => -6 | 0, 1, 1 => 0 | 1, 1, 1 => 5

theorem harm222_isHarmonicGame : IsHarmonicGame harm222Payoff := by
  intro a
  obtain h0 | h0 := fin2_cases (a 0) <;> obtain h1 | h1 := fin2_cases (a 1) <;>
    obtain h2 | h2 := fin2_cases (a 2)
  all_goals simp [Fin.sum_univ_three, Fin.sum_univ_two, harm222Payoff, h0, h1, h2]
  all_goals norm_num

/-- Convex combination $u = \theta u_p + (1 - \theta) u_h$ from `App-Additional.tex:18`. -/
def mix222Payoff (θ : ℝ) : Fin 3 → (∀ _ : Fin 3, Fin 2) → ℝ :=
  fun i a ↦ θ * pot222Payoff i a + (1 - θ) * harm222Payoff i a

end HarmonicVsZeroSumRemark

end Papers.arxiv_2405_07224
