module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yury A. Neretin, "A Lie group corresponding
   to the free Lie algebra and its universality", arXiv:2411.11184,
   https://arxiv.org/abs/2411.11184. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Free
public import Papers.arxiv_2411_11184.Coproduct
public import TauCeti.Algebra.Lie.Free.Grading
public import TauCeti.Algebra.Lie.UniversalEnveloping.Bialgebra

import TauCeti.Algebra.Lie.UniversalEnveloping.Dynkin
import TauCeti.Algebra.Lie.UniversalEnveloping.HopfAlgebra
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Embedding

/-!
# Free Lie Algebras, Completed Free Lie Algebras, and Friedrichs' Theorem

This module formalizes §1.3 of Yury A. Neretin, *A Lie group corresponding to the free Lie algebra
and its universality* (`arXiv:2411.11184`): the free Lie algebra $\mathfrak{fr}_n$ and its
completion $\overline{\mathfrak{fr}}_n$, their canonical embeddings into $\mathrm{Afr}_n$ and
$\overline{\mathrm{Afr}}_n$, the identification $U(\mathfrak{fr}_n) \simeq \mathrm{Afr}_n$ with
the coproduct, and Friedrichs' theorem (Theorem 1.1 (a)–(d)).

## Main declarations

- `Papers.arxiv_2411_11184.frLie`, `Papers.arxiv_2411_11184.frHomog`,
  `Papers.arxiv_2411_11184.frToAfr`, `Papers.arxiv_2411_11184.frSubalgebra`:
  the free Lie algebra $\mathfrak{fr}_n$, its word-length grading, and its embedding into
  $\mathrm{Afr}_n$.
- `Papers.arxiv_2411_11184.frToAfr_injective`,
  `Papers.arxiv_2411_11184.universalEnvelopingEquivAfr`,
  `Papers.arxiv_2411_11184.coproductAfr_universalEnvelopingEquivAfr`,
  `Papers.arxiv_2411_11184.mem_frSubalgebra_iff_coproduct`: Theorem 1.1 (a)–(c).
- `Papers.arxiv_2411_11184.frCompleteSeries`,
  `Papers.arxiv_2411_11184.frCompleteSeriesToComplete`,
  `Papers.arxiv_2411_11184.frCompleteSeriesToComplete_injective`,
  `Papers.arxiv_2411_11184.frComplete`,
  `Papers.arxiv_2411_11184.mem_frComplete_iff_coproduct`: the completed free Lie algebra
  $\overline{\mathfrak{fr}}_n$ and Theorem 1.1 (d).

## Source correspondence

- §1.3 (`arXiv:2411.11184`, `main.tex:530-596`):
  `frLie`, `frHomog`, `frToAfr`, `frSubalgebra`, `frToAfr_injective`,
  `universalEnvelopingEquivAfr`, `coproductAfr_universalEnvelopingEquivAfr`,
  `mem_frSubalgebra_iff_coproduct`, `frCompleteSeries`, `frCompleteSeriesToComplete`,
  `frCompleteSeriesToComplete_injective`, `frComplete`, `mem_frComplete_iff_coproduct`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped TensorProduct Topology

namespace Papers.arxiv_2411_11184

@[instance_reducible]
private def decidableEqWordFL (n : ℕ) : DecidableEq (Word n) :=
  fun α β ↦ decidable_of_iff (α.toList = β.toList) FreeMonoid.ext_iff.symm

attribute [local instance] decidableEqWordFL

/-! ### Free Lie algebra $\mathfrak{fr}_n$ and Friedrichs' theorem (Theorem 1.1 (a)–(c)) -/

/-- The free real Lie algebra $\mathfrak{fr}_n$ on $n$ generators $\omega_1, \dots, \omega_n$. -/
abbrev frLie (n : ℕ) : Type := FreeLieAlgebra ℝ (Fin n)

/-- The $j$-th homogeneous component $\mathfrak{fr}_n^{[j]}$ of the free Lie algebra. -/
abbrev frHomog (n j : ℕ) : Submodule ℝ (frLie n) :=
  TauCeti.FreeLieAlgebra.homogeneousSubmodule ℝ (Fin n) j

/-- Theorem 1.1(b): $\mathrm{Afr}_n$ is canonically isomorphic to the universal enveloping algebra
of $\mathfrak{fr}_n$. -/
def universalEnvelopingEquivAfr (n : ℕ) :
    UniversalEnvelopingAlgebra ℝ (frLie n) ≃ₐ[ℝ] Afr n :=
  FreeLieAlgebra.universalEnvelopingEquivFreeAlgebra ℝ (Fin n)

/-- Canonical Lie-algebra-to-associative-algebra embedding $\mathfrak{fr}_n \to \mathrm{Afr}_n$
sending each Lie bracket $[a, b]$ to the associative commutator $ab - ba$. -/
def frToAfr (n : ℕ) : frLie n →ₗ[ℝ] Afr n :=
  let : LieRing (UniversalEnvelopingAlgebra ℝ (frLie n)) := LieRing.ofAssociativeRing
  let : LieAlgebra ℝ (UniversalEnvelopingAlgebra ℝ (frLie n)) := LieAlgebra.ofAssociativeAlgebra
  (universalEnvelopingEquivAfr n).toLinearMap.comp
    (UniversalEnvelopingAlgebra.ι ℝ :
      frLie n →ₗ⁅ℝ⁆ UniversalEnvelopingAlgebra ℝ (frLie n)).toLinearMap

@[simp]
theorem frToAfr_of (n : ℕ) (j : Fin n) :
    frToAfr n (FreeLieAlgebra.of ℝ j) = omegaAfr n j := by
  simp [frToAfr, universalEnvelopingEquivAfr, omegaAfr_def]

theorem frToAfr_lie {n : ℕ} (x y : frLie n) :
    frToAfr n ⁅x, y⁆ = frToAfr n x * frToAfr n y - frToAfr n y * frToAfr n x := by
  let : LieRing (UniversalEnvelopingAlgebra ℝ (frLie n)) := LieRing.ofAssociativeRing
  let : LieAlgebra ℝ (UniversalEnvelopingAlgebra ℝ (frLie n)) := LieAlgebra.ofAssociativeAlgebra
  change universalEnvelopingEquivAfr n (UniversalEnvelopingAlgebra.ι ℝ ⁅x, y⁆) =
    universalEnvelopingEquivAfr n (UniversalEnvelopingAlgebra.ι ℝ x) *
      universalEnvelopingEquivAfr n (UniversalEnvelopingAlgebra.ι ℝ y) -
    universalEnvelopingEquivAfr n (UniversalEnvelopingAlgebra.ι ℝ y) *
      universalEnvelopingEquivAfr n (UniversalEnvelopingAlgebra.ι ℝ x)
  rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, map_sub, map_mul, map_mul]

/-- Theorem 1.1(a): the canonical map $\mathfrak{fr}_n \to \mathrm{Afr}_n$ is an embedding. -/
theorem frToAfr_injective (n : ℕ) : Function.Injective (frToAfr n) :=
  (universalEnvelopingEquivAfr n).injective.comp
    (TauCeti.UniversalEnvelopingAlgebra.ι_injective ℝ (frLie n))

/-- The image of $\mathfrak{fr}_n$ inside $\mathrm{Afr}_n$. -/
def frSubalgebra (n : ℕ) : Submodule ℝ (Afr n) :=
  LinearMap.range (frToAfr n)

theorem omegaAfr_mem_frSubalgebra (n : ℕ) (j : Fin n) : omegaAfr n j ∈ frSubalgebra n :=
  ⟨FreeLieAlgebra.of ℝ j, frToAfr_of n j⟩

theorem lie_mem_frSubalgebra {n : ℕ} {x y : Afr n}
    (hx : x ∈ frSubalgebra n) (hy : y ∈ frSubalgebra n) :
    x * y - y * x ∈ frSubalgebra n := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  exact ⟨⁅u, v⁆, frToAfr_lie u v⟩

theorem frToAfr_mem_AfrHomog {n j : ℕ} {x : frLie n} (hx : x ∈ frHomog n j) :
    frToAfr n x ∈ AfrHomog n j := by
  dsimp only [frHomog] at hx
  rw [TauCeti.FreeLieAlgebra.homogeneousSubmodule_def] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, hw, rfl⟩ := hy
    have hlen : ∀ u : FreeMagma (Fin n),
        frToAfr n (TauCeti.FreeLieAlgebra.word ℝ u) ∈ AfrHomog n u.length := by
      intro u
      induction u with
      | ih1 a =>
        simp only [TauCeti.FreeLieAlgebra.word_of, frToAfr_of, FreeMagma.length]
        exact omegaAfr_mem_AfrHomog_one n a
      | ih2 u v hu hv =>
        simp only [TauCeti.FreeLieAlgebra.word_mul, frToAfr_lie, FreeMagma.length]
        refine Submodule.sub_mem _ (SetLike.GradedMul.mul_mem hu hv) ?_
        rw [add_comm]
        exact SetLike.GradedMul.mul_mem hv hu
    have hw' : w.length = j := hw
    exact hw' ▸ hlen w
  | zero => simp
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul r y _ hy => rw [map_smul]; exact Submodule.smul_mem _ r hy

theorem coeffAfr_one_eq_zero_of_mem_frSubalgebra {n : ℕ} {x : Afr n} (hx : x ∈ frSubalgebra n) :
    coeffAfr 1 x = 0 := by
  obtain ⟨u, rfl⟩ := hx
  have hspan : u ∈ Submodule.span ℝ (Set.range (TauCeti.FreeLieAlgebra.word ℝ :
      FreeMagma (Fin n) → frLie n)) := by
    rw [TauCeti.FreeLieAlgebra.span_range_word]
    trivial
  induction hspan using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, rfl⟩ := hy
    have hdeg : frToAfr n (TauCeti.FreeLieAlgebra.word ℝ w) ∈ AfrHomog n w.length :=
      frToAfr_mem_AfrHomog (TauCeti.FreeLieAlgebra.word_mem_homogeneousSubmodule ℝ w)
    exact coeffAfr_eq_zero_of_mem_AfrHomog hdeg
      (by rw [wordLength_one]; exact Nat.ne_of_lt w.length_pos)
  | zero => simp
  | add y z _ _ hy hz => simp [hy, hz]
  | smul r y _ hy => simp [hy]

/-- Compatibility of `universalEnvelopingEquivAfr` with the canonical bialgebra comultiplication
(Remark after Theorem 1.1). -/
theorem coproductAfr_universalEnvelopingEquivAfr (n : ℕ)
    (u : UniversalEnvelopingAlgebra ℝ (frLie n)) :
    coproductAfr n (universalEnvelopingEquivAfr n u) =
      Algebra.TensorProduct.map (universalEnvelopingEquivAfr n).toAlgHom
        (universalEnvelopingEquivAfr n).toAlgHom (Coalgebra.comul (R := ℝ) u) := by
  let e := universalEnvelopingEquivAfr n
  let : LieRing (Afr n ⊗[ℝ] Afr n) := LieRing.ofAssociativeRing
  let : LieAlgebra ℝ (Afr n ⊗[ℝ] Afr n) := LieAlgebra.ofAssociativeAlgebra
  have halg : (coproductAfr n).comp e.toAlgHom =
      (Algebra.TensorProduct.map e.toAlgHom e.toAlgHom).comp
        (Bialgebra.comulAlgHom ℝ (UniversalEnvelopingAlgebra ℝ (frLie n))) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply FreeLieAlgebra.hom_ext
    intro j
    have hι : e (UniversalEnvelopingAlgebra.ι ℝ (FreeLieAlgebra.of ℝ j)) = omegaAfr n j := by
      simp [e, universalEnvelopingEquivAfr, omegaAfr_def]
    change coproductAfr n (e (UniversalEnvelopingAlgebra.ι ℝ (FreeLieAlgebra.of ℝ j))) =
      Algebra.TensorProduct.map e.toAlgHom e.toAlgHom
        (Bialgebra.comulAlgHom ℝ (UniversalEnvelopingAlgebra ℝ (frLie n))
          (UniversalEnvelopingAlgebra.ι ℝ (FreeLieAlgebra.of ℝ j)))
    rw [hι, coproductAfr_omegaAfr, Bialgebra.comulAlgHom_apply,
      TauCeti.UniversalEnvelopingAlgebra.comul_ι, map_add, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul, map_one]
    exact congrArg₂ (· + ·) (congrArg (· ⊗ₜ[ℝ] 1) hι.symm) (congrArg (1 ⊗ₜ[ℝ] ·) hι.symm)
  exact DFunLike.congr_fun halg u

private theorem counit_universalEnvelopingEquivAfr_symm (n : ℕ) (x : Afr n) :
    Coalgebra.counit (R := ℝ) ((universalEnvelopingEquivAfr n).symm x) = coeffAfr 1 x := by
  let e := universalEnvelopingEquivAfr n
  have halg : (Bialgebra.counitAlgHom ℝ (UniversalEnvelopingAlgebra ℝ (frLie n))).comp
      e.symm.toAlgHom = constantTermAfr n := by
    apply FreeAlgebra.hom_ext
    ext j
    have hι : e.symm (FreeAlgebra.ι ℝ j) =
        UniversalEnvelopingAlgebra.ι ℝ (FreeLieAlgebra.of ℝ j) := by
      simp [e, universalEnvelopingEquivAfr]
    change Bialgebra.counitAlgHom ℝ (UniversalEnvelopingAlgebra ℝ (frLie n))
        (e.symm (FreeAlgebra.ι ℝ j)) = constantTermAfr n (FreeAlgebra.ι ℝ j)
    rw [hι, Bialgebra.counitAlgHom_apply, TauCeti.UniversalEnvelopingAlgebra.counit_ι,
      ← omegaAfr_def, constantTermAfr_omegaAfr]
  rw [← constantTermAfr_eq_coeffAfr_one, ← Bialgebra.counitAlgHom_apply (R := ℝ)]
  exact DFunLike.congr_fun halg x

/-- Euler derivation $D : \mathfrak{fr}_n \to \mathfrak{fr}_n$ scaling degree-$j$ homogeneous
elements by $j$. -/
private def eulerDerivation (n : ℕ) : LieDerivation ℝ (frLie n) (frLie n) :=
  let toLin : frLie n →ₗ[ℝ] frLie n :=
    (DirectSum.toModule ℝ ℕ (frLie n) fun j ↦ (j : ℝ) • (frHomog n j).subtype).comp
      (DirectSum.decomposeLinearEquiv (frHomog n)).toLinearMap
  have hhomog : ∀ (j : ℕ) (x : frLie n), x ∈ frHomog n j → toLin x = (j : ℝ) • x := by
    intro j x hx
    change (DirectSum.toModule ℝ ℕ (frLie n) fun k ↦ (k : ℝ) • (frHomog n k).subtype)
      (DirectSum.decompose (frHomog n) x) = (j : ℝ) • x
    rw [DirectSum.decompose_of_mem (frHomog n) hx]
    change (DirectSum.toModule ℝ ℕ (frLie n) fun k ↦ (k : ℝ) • (frHomog n k).subtype)
      (DirectSum.lof ℝ ℕ (fun k ↦ frHomog n k) j ⟨x, hx⟩) = (j : ℝ) • x
    rw [DirectSum.toModule_lof]
    rfl
  { toLinearMap := toLin
    leibniz' := fun a b ↦ by
      have hspan : ∀ x : frLie n, x ∈ Submodule.span ℝ (Set.range (TauCeti.FreeLieAlgebra.word ℝ :
          FreeMagma (Fin n) → frLie n)) := fun x ↦ by
        rw [TauCeti.FreeLieAlgebra.span_range_word]; trivial
      refine Submodule.span_induction (p := fun x _ ↦ toLin ⁅x, b⁆ = ⁅x, toLin b⁆ - ⁅b, toLin x⁆)
        ?_ ?_ ?_ ?_ (hspan a)
      · rintro _ ⟨u, rfl⟩
        refine Submodule.span_induction
          (p := fun y _ ↦ toLin ⁅TauCeti.FreeLieAlgebra.word ℝ u, y⁆ =
            ⁅TauCeti.FreeLieAlgebra.word ℝ u, toLin y⁆ -
              ⁅y, toLin (TauCeti.FreeLieAlgebra.word ℝ u)⁆)
          ?_ ?_ ?_ ?_ (hspan b)
        · rintro _ ⟨v, rfl⟩
          have hu := TauCeti.FreeLieAlgebra.word_mem_homogeneousSubmodule ℝ u
          have hv := TauCeti.FreeLieAlgebra.word_mem_homogeneousSubmodule ℝ v
          have huv : ⁅TauCeti.FreeLieAlgebra.word ℝ u, TauCeti.FreeLieAlgebra.word ℝ v⁆ ∈
              frHomog n (u.length + v.length) := SetLike.GradedBracket.bracket_mem hu hv
          rw [hhomog _ _ huv, hhomog _ _ hu, hhomog _ _ hv, lie_smul, lie_smul,
            ← lie_skew (TauCeti.FreeLieAlgebra.word ℝ v), smul_neg, sub_neg_eq_add,
            Nat.cast_add, add_smul, add_comm]
        · simp
        · intro y₁ y₂ _ _ h₁ h₂
          simp only [lie_add, add_lie, map_add, h₁, h₂]
          abel
        · intro r y _ hy
          simp only [lie_smul, smul_lie, map_smul, hy, smul_sub]
      · simp
      · intro x₁ x₂ _ _ h₁ h₂
        simp only [add_lie, lie_add, map_add, h₁, h₂]
        abel
      · intro r x _ hx
        simp only [smul_lie, lie_smul, map_smul, hx, smul_sub] }

private theorem eulerDerivation_of (n : ℕ) (j : Fin n) :
    eulerDerivation n (FreeLieAlgebra.of ℝ j) = FreeLieAlgebra.of ℝ j := by
  have h1 : FreeLieAlgebra.of ℝ j ∈ frHomog n 1 := by
    rw [← TauCeti.FreeLieAlgebra.word_of ℝ j]
    exact TauCeti.FreeLieAlgebra.word_mem_homogeneousSubmodule ℝ (FreeMagma.of j)
  change (DirectSum.toModule ℝ ℕ (frLie n) fun k ↦ (k : ℝ) • (frHomog n k).subtype)
      (DirectSum.decompose (frHomog n) (FreeLieAlgebra.of ℝ j)) = FreeLieAlgebra.of ℝ j
  rw [DirectSum.decompose_of_mem (frHomog n) h1]
  change (DirectSum.toModule ℝ ℕ (frLie n) fun k ↦ (k : ℝ) • (frHomog n k).subtype)
      (DirectSum.lof ℝ ℕ (fun k ↦ frHomog n k) 1 ⟨FreeLieAlgebra.of ℝ j, h1⟩) =
    FreeLieAlgebra.of ℝ j
  rw [DirectSum.toModule_lof]
  simp

private theorem envelopingDerivation_euler_monomialAfr (n : ℕ) (α : Word n) :
    (TauCeti.UniversalEnvelopingAlgebra.envelopingDerivation ℝ (frLie n) (eulerDerivation n) :
      Module.End ℝ (UniversalEnvelopingAlgebra ℝ (frLie n)))
        ((universalEnvelopingEquivAfr n).symm (monomialAfr α)) =
      (wordLength α : ℝ) • (universalEnvelopingEquivAfr n).symm (monomialAfr α) := by
  induction α using FreeMonoid.recOn with
  | ofList l =>
    induction l with
    | nil =>
      simp only [FreeMonoid.ofList_nil, monomialAfr_one, map_one, wordLength_one, Nat.cast_zero,
        zero_smul]
      exact TauCeti.derivationLieAlgebra.apply_one_eq_zero _
    | cons a l ih =>
      rw [FreeMonoid.ofList_cons, monomialAfr_mul, map_mul, monomialAfr_of, wordLength_mul,
        wordLength_of, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
      have ha : (universalEnvelopingEquivAfr n).symm (omegaAfr n a) =
          UniversalEnvelopingAlgebra.ι ℝ (FreeLieAlgebra.of ℝ a) := by
        simp [universalEnvelopingEquivAfr, omegaAfr_def]
      rw [TauCeti.UniversalEnvelopingAlgebra.envelopingDerivation_mul, ih, ha,
        TauCeti.UniversalEnvelopingAlgebra.envelopingDerivation_ι, eulerDerivation_of,
        mul_smul_comm]

private theorem envelopingDerivation_euler_mem_AfrHomog {n j : ℕ} {x : Afr n}
    (hx : x ∈ AfrHomog n j) :
    (TauCeti.UniversalEnvelopingAlgebra.envelopingDerivation ℝ (frLie n) (eulerDerivation n) :
      Module.End ℝ (UniversalEnvelopingAlgebra ℝ (frLie n)))
        ((universalEnvelopingEquivAfr n).symm x) =
      (j : ℝ) • (universalEnvelopingEquivAfr n).symm x := by
  have hx_eq : x = ∑ α ∈ finiteWordsOfLength n j, coeffAfr α x • monomialAfr α := by
    apply (FreeAlgebra.basisFreeMonoid ℝ (Fin n)).ext_elem
    intro β
    rw [← coeffAfr_apply, ← coeffAfr_apply, map_sum]
    simp_rw [map_smul, smul_eq_mul, coeffAfr_monomialAfr_eq_ite]
    by_cases hβ : wordLength β = j
    · rw [Finset.sum_eq_single β]
      · simp
      · intro α _ hαβ; rw [ite_eq_right (Ne.symm hαβ), mul_zero]
      · intro hnot; exact (hnot (mem_finiteWordsOfLength.mpr hβ)).elim
    · rw [coeffAfr_eq_zero_of_mem_AfrHomog hx hβ]
      symm
      refine Finset.sum_eq_zero fun α hα ↦ ?_
      have hne : β ≠ α := fun h ↦ hβ (h ▸ mem_finiteWordsOfLength.mp hα)
      rw [ite_eq_right hne, mul_zero]
  rw [hx_eq, map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [map_smul, map_smul, envelopingDerivation_euler_monomialAfr, mem_finiteWordsOfLength.mp hα,
    smul_comm]

private theorem eq_sum_homogPartAfr {n : ℕ} (x : Afr n) :
    ∃ N : ℕ, x = ∑ j ∈ Finset.range (N + 1), homogPartAfr n j x := by
  let b := FreeAlgebra.basisFreeMonoid ℝ (Fin n)
  let N : ℕ := (b.repr x).support.sup wordLength
  refine ⟨N, ?_⟩
  apply b.ext_elem
  intro α
  rw [← coeffAfr_apply, ← coeffAfr_apply, map_sum]
  simp_rw [coeffAfr_homogPartAfr]
  by_cases hα : wordLength α ≤ N
  · rw [Finset.sum_eq_single (wordLength α)]
    · simp
    · intro j _ hj; exact ite_eq_right (Ne.symm hj)
    · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
  · have hzero : coeffAfr α x = 0 := by
      by_contra hne
      rw [coeffAfr_apply] at hne
      have hmem : α ∈ (b.repr x).support := Finsupp.mem_support_iff.mpr hne
      exact hα (Finset.le_sup (f := wordLength) hmem)
    rw [hzero]
    symm
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    exact ite_eq_right (by omega)

/-- Theorem 1.1(c) (Friedrichs' theorem): an element $z \in \mathrm{Afr}_n$ lies in
$\mathfrak{fr}_n$ if and only if $\Delta(z) = z \otimes 1 + 1 \otimes z$. -/
theorem mem_frSubalgebra_iff_coproduct {n : ℕ} {z : Afr n} :
    z ∈ frSubalgebra n ↔ coproductAfr n z = z ⊗ₜ[ℝ] 1 + 1 ⊗ₜ[ℝ] z := by
  let e := universalEnvelopingEquivAfr n
  constructor
  · rintro ⟨x, rfl⟩
    change coproductAfr n (e (UniversalEnvelopingAlgebra.ι ℝ x)) = _
    rw [coproductAfr_universalEnvelopingEquivAfr, TauCeti.UniversalEnvelopingAlgebra.comul_ι,
      map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, map_one]
    rfl
  · intro hprim
    have hcomp : coproductComplete n (afrToComplete n z) =
        tmulComplete (afrToComplete n z) 1 + tmulComplete 1 (afrToComplete n z) := by
      rw [coproductComplete_afrToComplete, hprim, map_add, tensorToComplete_tmul,
        tensorToComplete_tmul, map_one]
    have hc1 : coeffAfr 1 z = 0 := by
      have h11 := congrArg (tensorCoeff (1 : Word n) 1) hcomp
      rw [tensorCoeff_coproductComplete, tensorCoeff_add, tensorCoeff_tmulComplete,
        tensorCoeff_tmulComplete, coeff_one_one, coeff_afrToComplete, mul_one, one_mul] at h11
      have hcard : Nat.card {I : Finset (Fin (wordLength (1 : Word n))) //
          subword (1 : Word n) I = 1 ∧ subword (1 : Word n) Iᶜ = 1} = 1 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_eq_one_iff]
        refine ⟨⟨∅, by simp⟩, fun ⟨I, _⟩ ↦ Subtype.ext (Finset.ext fun i ↦ ?_)⟩
        rw [wordLength_one] at i
        exact Fin.elim0 i
      have hsum : ∑ μ ∈ finiteWordsOfLength n (wordLength (1 : Word n) + wordLength (1 : Word n)),
          coeff μ (afrToComplete n z) *
            (Nat.card {I : Finset (Fin (wordLength μ)) //
              subword μ I = 1 ∧ subword μ Iᶜ = 1} : ℝ) = coeffAfr 1 z := by
        rw [Finset.sum_eq_single (1 : Word n)]
        · rw [coeff_afrToComplete, hcard, Nat.cast_one, mul_one]
        · intro μ hμ hne
          have hlen := mem_finiteWordsOfLength.mp hμ
          rw [wordLength_one] at hlen
          exact (hne (wordLength_eq_zero.mp hlen)).elim
        · intro hnot
          exact (hnot (mem_finiteWordsOfLength.mpr (by simp))).elim
      rw [hsum] at h11
      linarith
    have hpiece : ∀ j : ℕ, homogPartAfr n j z ∈ frSubalgebra n := by
      intro j
      cases j with
      | zero =>
        have hz0 : homogPartAfr n 0 z = 0 := by
          apply (FreeAlgebra.basisFreeMonoid ℝ (Fin n)).ext_elem
          intro α
          simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply, ← coeffAfr_apply,
            coeffAfr_homogPartAfr]
          split_ifs with hα
          · rw [wordLength_eq_zero.mp hα, hc1]
          · rfl
        rw [hz0]
        exact Submodule.zero_mem _
      | succ j =>
        let zj := homogPartAfr n (j + 1) z
        have hzj_homog : zj ∈ AfrHomog n (j + 1) := homogPartAfr_mem_AfrHomog n (j + 1) z
        have hzj_comp : afrToComplete n zj = homogPart (j + 1) (afrToComplete n z) := by
          ext α
          rw [coeff_afrToComplete, coeffAfr_homogPartAfr, coeff_homogPart, coeff_afrToComplete]
        have hzj_prim : coproductAfr n zj = zj ⊗ₜ[ℝ] 1 + 1 ⊗ₜ[ℝ] zj := by
          apply tensorToComplete_injective n
          rw [← coproductComplete_afrToComplete, hzj_comp, map_add, tensorToComplete_tmul,
            tensorToComplete_tmul, map_one, hzj_comp]
          ext α β
          rw [coproductComplete_homogPart, hcomp, tensorCoeff_add, tensorCoeff_tmulComplete,
            tensorCoeff_tmulComplete, tensorCoeff_add, tensorCoeff_tmulComplete,
            tensorCoeff_tmulComplete, coeff_homogPart, coeff_homogPart]
          by_cases hβ : β = 1
          · subst hβ
            by_cases hα : α = 1
            · subst hα; simp [wordLength_one]
            · simp [wordLength_one, coeff_one_of_ne hα]
          · by_cases hα : α = 1
            · subst hα; simp [wordLength_one, coeff_one_of_ne hβ]
            · simp [coeff_one_of_ne hα, coeff_one_of_ne hβ]
        let a := e.symm zj
        have hcomul : Coalgebra.comul (R := ℝ) a = 1 ⊗ₜ[ℝ] a + a ⊗ₜ[ℝ] 1 := by
          let f : UniversalEnvelopingAlgebra ℝ (frLie n) ⊗[ℝ]
              UniversalEnvelopingAlgebra ℝ (frLie n) ≃ₐ[ℝ] Afr n ⊗[ℝ] Afr n :=
            Algebra.TensorProduct.congr e e
          apply f.injective
          change Algebra.TensorProduct.map e.toAlgHom e.toAlgHom (Coalgebra.comul (R := ℝ) a) =
            Algebra.TensorProduct.map e.toAlgHom e.toAlgHom (1 ⊗ₜ[ℝ] a + a ⊗ₜ[ℝ] 1)
          rw [← coproductAfr_universalEnvelopingEquivAfr, map_add, Algebra.TensorProduct.map_tmul,
            Algebra.TensorProduct.map_tmul, map_one]
          change coproductAfr n (e (e.symm zj)) = 1 ⊗ₜ[ℝ] e (e.symm zj) + e (e.symm zj) ⊗ₜ[ℝ] 1
          rw [e.apply_symm_apply, hzj_prim, add_comm]
        have hcounit : Coalgebra.counit (R := ℝ) a = 0 := by
          rw [counit_universalEnvelopingEquivAfr_symm, coeffAfr_homogPartAfr, wordLength_one]
          simp
        have hprim_a : Bialgebra.IsPrimitiveElem ℝ a := ⟨hcounit, hcomul⟩
        have heig := envelopingDerivation_euler_mem_AfrHomog hzj_homog
        have hunit : IsUnit ((j + 1 : ℕ) : ℝ) :=
          Ne.isUnit (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j))
        have hmem :=
          (eulerDerivation n).mem_range_ι_of_isPrimitiveElem_of_envelopingDerivation_eq_smul
            hprim_a hunit heig
        obtain ⟨x, hx⟩ := hmem
        dsimp only [LieHom.coe_toLinearMap] at hx
        refine ⟨x, ?_⟩
        change e (UniversalEnvelopingAlgebra.ι ℝ x) = zj
        rw [hx]
        exact e.apply_symm_apply zj
    obtain ⟨N, hN⟩ := eq_sum_homogPartAfr z
    rw [hN]
    exact Submodule.sum_mem _ fun j _ ↦ hpiece j

/-! ### Completed free Lie algebra $\overline{\mathfrak{fr}}_n$ and Theorem 1.1(d) -/

/-- Formal series $\sum_{j=1}^\infty z^{[j]}$ of homogeneous elements
$z^{[j]} \in \mathfrak{fr}_n^{[j]}$ with its componentwise graded Lie bracket
(note $\mathfrak{fr}_n^{[0]} = 0$). -/
@[ext]
structure frCompleteSeries (n : ℕ) : Type where
  /-- The degree-$j$ homogeneous component $z^{[j]} \in \mathfrak{fr}_n^{[j]}$. -/
  component : ∀ j : ℕ, frHomog n j

instance instZeroFrCompleteSeries (n : ℕ) : Zero (frCompleteSeries n) where
  zero := ⟨0⟩

instance instAddFrCompleteSeries (n : ℕ) : Add (frCompleteSeries n) where
  add x y := ⟨x.component + y.component⟩

instance instNegFrCompleteSeries (n : ℕ) : Neg (frCompleteSeries n) where
  neg x := ⟨-x.component⟩

instance instSubFrCompleteSeries (n : ℕ) : Sub (frCompleteSeries n) where
  sub x y := ⟨x.component - y.component⟩

instance instSMulFrCompleteSeries (n : ℕ) : SMul ℝ (frCompleteSeries n) where
  smul r x := ⟨r • x.component⟩

@[simp]
theorem frCompleteSeries.component_zero {n : ℕ} (j : ℕ) :
    (0 : frCompleteSeries n).component j = 0 := by rfl

@[simp]
theorem frCompleteSeries.component_add {n : ℕ} (x y : frCompleteSeries n) (j : ℕ) :
    (x + y).component j = x.component j + y.component j := by rfl

@[simp]
theorem frCompleteSeries.component_neg {n : ℕ} (x : frCompleteSeries n) (j : ℕ) :
    (-x).component j = -x.component j := by rfl

@[simp]
theorem frCompleteSeries.component_sub {n : ℕ} (x y : frCompleteSeries n) (j : ℕ) :
    (x - y).component j = x.component j - y.component j := by rfl

@[simp]
theorem frCompleteSeries.component_smul {n : ℕ} (r : ℝ) (x : frCompleteSeries n) (j : ℕ) :
    (r • x).component j = r • x.component j := by rfl

instance instAddCommGroupFrCompleteSeries (n : ℕ) : AddCommGroup (frCompleteSeries n) where
  add_assoc a b c := by ext j; simp [add_assoc]
  zero_add a := by ext j; simp
  add_zero a := by ext j; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext j; simp
  add_comm a b := by ext j; simp [add_comm]
  sub_eq_add_neg a b := by ext j; simp [sub_eq_add_neg]

instance instModuleFrCompleteSeries (n : ℕ) : Module ℝ (frCompleteSeries n) where
  one_smul a := by ext j; simp
  mul_smul r s a := by ext j; simp [mul_smul]
  smul_zero r := by ext j; simp
  smul_add r a b := by ext j; simp [smul_add]
  add_smul r s a := by ext j; simp [add_smul]
  zero_smul a := by ext j; simp

instance instBracketFrCompleteSeries (n : ℕ) :
    Bracket (frCompleteSeries n) (frCompleteSeries n) where
  bracket x y :=
    ⟨fun j ↦ ⟨∑ pq ∈ Finset.antidiagonal j,
        ⁅(x.component pq.1 : frLie n), (y.component pq.2 : frLie n)⁆,
      Submodule.sum_mem _ fun pq hpq ↦ by
        rw [← Finset.mem_antidiagonal.mp hpq]
        exact SetLike.GradedBracket.bracket_mem (x.component pq.1).2 (y.component pq.2).2⟩⟩

theorem frCompleteSeries.component_bracket {n : ℕ} (x y : frCompleteSeries n) (j : ℕ) :
    ((⁅x, y⁆ : frCompleteSeries n).component j : frLie n) =
      ∑ pq ∈ Finset.antidiagonal j,
        ⁅(x.component pq.1 : frLie n), (y.component pq.2 : frLie n)⁆ := by rfl

instance instLieRingFrCompleteSeries (n : ℕ) : LieRing (frCompleteSeries n) where
  add_lie x y z := by
    ext j
    simp [frCompleteSeries.component_bracket, add_lie, Finset.sum_add_distrib]
  lie_add x y z := by
    ext j
    simp [frCompleteSeries.component_bracket, lie_add, Finset.sum_add_distrib]
  lie_self x := by
    ext j
    rw [frCompleteSeries.component_bracket, frCompleteSeries.component_zero, ZeroMemClass.coe_zero]
    have hswap : ∑ pq ∈ Finset.antidiagonal j,
        ⁅(x.component pq.1 : frLie n), (x.component pq.2 : frLie n)⁆ =
        -∑ pq ∈ Finset.antidiagonal j,
          ⁅(x.component pq.1 : frLie n), (x.component pq.2 : frLie n)⁆ := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_nbij' Prod.swap Prod.swap
        (fun pq hpq ↦ by rw [Finset.mem_antidiagonal] at hpq ⊢; dsimp; omega)
        (fun pq hpq ↦ by rw [Finset.mem_antidiagonal] at hpq ⊢; dsimp; omega)
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun pq _ ↦ by dsimp; rw [← lie_skew])
    have h2 : (2 : ℝ) • ∑ pq ∈ Finset.antidiagonal j,
        ⁅(x.component pq.1 : frLie n), (x.component pq.2 : frLie n)⁆ = 0 := by
      rw [two_smul]
      conv_rhs => rw [← add_neg_cancel (∑ pq ∈ Finset.antidiagonal j,
        ⁅(x.component pq.1 : frLie n), (x.component pq.2 : frLie n)⁆)]
      congr 1
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  leibniz_lie x y z := by
    ext k
    simp only [frCompleteSeries.component_add, Submodule.coe_add,
      frCompleteSeries.component_bracket, lie_sum, sum_lie]
    have hsum_eq : ∀ f : ℕ → ℕ → ℕ → frLie n,
        (∑ pq ∈ Finset.antidiagonal k, ∑ rs ∈ Finset.antidiagonal pq.2, f pq.1 rs.1 rs.2) =
        ∑ pq ∈ Finset.antidiagonal k, ∑ rs ∈ Finset.antidiagonal pq.1, f rs.1 rs.2 pq.2 := by
      intro f
      simp_rw [Finset.sum_sigma']
      refine Finset.sum_nbij'
        (fun s ↦ ⟨(s.1.1 + s.2.1, s.2.2), (s.1.1, s.2.1)⟩)
        (fun t ↦ ⟨(t.2.1, t.2.2 + t.1.2), (t.2.2, t.1.2)⟩)
        (fun s hs ↦ ?_) (fun t ht ↦ ?_) (fun s hs ↦ ?_) (fun t ht ↦ ?_) (fun _ _ ↦ rfl)
      · rcases s with ⟨⟨a, bc⟩, ⟨b, c⟩⟩
        simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hs ⊢
        exact ⟨by omega, trivial⟩
      · rcases t with ⟨⟨ab, c⟩, ⟨a, b⟩⟩
        simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at ht ⊢
        exact ⟨by omega, trivial⟩
      · rcases s with ⟨⟨a, bc⟩, ⟨b, c⟩⟩
        simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hs
        have hbc : b + c = bc := hs.2
        subst hbc; rfl
      · rcases t with ⟨⟨ab, c⟩, ⟨a, b⟩⟩
        simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at ht
        have hab : a + b = ab := ht.2
        subst hab; rfl
    have hsum_swap : ∀ f : ℕ → ℕ → ℕ → frLie n,
        (∑ pq ∈ Finset.antidiagonal k, ∑ rs ∈ Finset.antidiagonal pq.2, f pq.1 rs.1 rs.2) =
        ∑ pq ∈ Finset.antidiagonal k, ∑ rs ∈ Finset.antidiagonal pq.2, f rs.1 pq.1 rs.2 := by
      intro f
      simp_rw [Finset.sum_sigma']
      refine Finset.sum_nbij'
        (fun s ↦ ⟨(s.2.1, s.1.1 + s.2.2), (s.1.1, s.2.2)⟩)
        (fun t ↦ ⟨(t.2.1, t.1.1 + t.2.2), (t.1.1, t.2.2)⟩)
        (fun s hs ↦ ?_) (fun t ht ↦ ?_) (fun s hs ↦ ?_) (fun t ht ↦ ?_) (fun _ _ ↦ rfl)
      · rcases s with ⟨⟨a, bc⟩, ⟨b, c⟩⟩
        simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hs ⊢
        exact ⟨by omega, trivial⟩
      · rcases t with ⟨⟨b, ac⟩, ⟨a, c⟩⟩
        simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at ht ⊢
        exact ⟨by omega, trivial⟩
      · rcases s with ⟨⟨a, bc⟩, ⟨b, c⟩⟩
        simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hs
        have hbc : b + c = bc := hs.2
        subst hbc; rfl
      · rcases t with ⟨⟨b, ac⟩, ⟨a, c⟩⟩
        simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at ht
        have hac : a + c = ac := ht.2
        subst hac; rfl
    rw [← hsum_eq (fun a b c ↦
        ⁅⁅(x.component a : frLie n), (y.component b : frLie n)⁆, (z.component c : frLie n)⁆),
      hsum_swap (fun a b c ↦
        ⁅(y.component a : frLie n), ⁅(x.component b : frLie n), (z.component c : frLie n)⁆⁆),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun pq _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun rs _ ↦ ?_
    exact leibniz_lie (x.component pq.1 : frLie n) (y.component rs.1 : frLie n)
      (z.component rs.2 : frLie n)

instance instLieAlgebraFrCompleteSeries (n : ℕ) : LieAlgebra ℝ (frCompleteSeries n) where
  lie_smul r x y := by
    ext j
    simp [frCompleteSeries.component_bracket, lie_smul, Finset.smul_sum]

/-- Canonical Lie homomorphism from formal series $\sum_{j=1}^\infty z^{[j]}$ of homogeneous
elements of $\mathfrak{fr}_n$ into $\overline{\mathrm{Afr}}_n$. -/
def frCompleteSeriesToComplete (n : ℕ) : frCompleteSeries n →ₗ⁅ℝ⁆ AfrComplete n where
  toFun x := ofCoeff n fun α ↦ coeffAfr α (frToAfr n (x.component (wordLength α) : frLie n))
  map_add' x y := by ext α; simp
  map_smul' r x := by ext α; simp
  map_lie' {x y} := by
    ext α
    rw [coeff_ofCoeff, AfrComplete.lie_def, coeff_sub, coeff_mul, coeff_mul,
      frCompleteSeries.component_bracket, map_sum, map_sum]
    have hmul : ∀ u v : frCompleteSeries n,
        ∑ uv ∈ Finset.mulAntidiagonal α, coeff uv.1 (ofCoeff n fun β ↦
            coeffAfr β (frToAfr n (u.component (wordLength β) : frLie n))) *
          coeff uv.2 (ofCoeff n fun β ↦
            coeffAfr β (frToAfr n (v.component (wordLength β) : frLie n))) =
        ∑ pq ∈ Finset.antidiagonal (wordLength α),
          coeffAfr α (frToAfr n (u.component pq.1 : frLie n) *
            frToAfr n (v.component pq.2 : frLie n)) := by
      intro u v
      have hcomm_sum : ∑ pq ∈ Finset.antidiagonal (wordLength α),
            coeffAfr α (frToAfr n (u.component pq.1 : frLie n) *
              frToAfr n (v.component pq.2 : frLie n)) =
          ∑ uv ∈ Finset.mulAntidiagonal α,
            ∑ pq ∈ Finset.antidiagonal (wordLength α),
              coeffAfr uv.1 (frToAfr n (u.component pq.1 : frLie n)) *
                coeffAfr uv.2 (frToAfr n (v.component pq.2 : frLie n)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun pq _ ↦ ?_
        rw [← coeff_afrToComplete, map_mul, coeff_mul]
        refine Finset.sum_congr rfl fun uv _ ↦ by rw [coeff_afrToComplete, coeff_afrToComplete]
      rw [hcomm_sum]
      refine Finset.sum_congr rfl fun uv huv ↦ ?_
      have hlen : wordLength uv.1 + wordLength uv.2 = wordLength α := by
        rw [← wordLength_mul, Finset.mem_mulAntidiagonal.mp huv]
      rw [coeff_ofCoeff, coeff_ofCoeff, Finset.sum_eq_single (wordLength uv.1, wordLength uv.2)]
      · intro pq hpq hne
        by_cases h1 : wordLength uv.1 = pq.1
        · have h2 : wordLength uv.2 ≠ pq.2 := fun h2 ↦ hne (Prod.ext h1.symm h2.symm)
          rw [coeffAfr_eq_zero_of_mem_AfrHomog (frToAfr_mem_AfrHomog (v.component pq.2).2) h2,
            mul_zero]
        · rw [coeffAfr_eq_zero_of_mem_AfrHomog (frToAfr_mem_AfrHomog (u.component pq.1).2) h1,
            zero_mul]
      · intro hnot
        exact (hnot (Finset.mem_antidiagonal.mpr hlen)).elim
    have hswap : ∑ pq ∈ Finset.antidiagonal (wordLength α),
        coeffAfr α (frToAfr n (y.component pq.1 : frLie n) *
          frToAfr n (x.component pq.2 : frLie n)) =
        ∑ pq ∈ Finset.antidiagonal (wordLength α),
          coeffAfr α (frToAfr n (y.component pq.2 : frLie n) *
            frToAfr n (x.component pq.1 : frLie n)) :=
      Finset.sum_nbij' Prod.swap Prod.swap
        (fun pq hpq ↦ by rw [Finset.mem_antidiagonal] at hpq ⊢; dsimp; omega)
        (fun pq hpq ↦ by rw [Finset.mem_antidiagonal] at hpq ⊢; dsimp; omega)
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    rw [hmul x y, hmul y x, hswap, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun pq _ ↦ ?_
    rw [frToAfr_lie, map_sub]

/-- Theorem 1.1(d), part (a): the canonical Lie map $\overline{\mathfrak{fr}}_n \to
\overline{\mathrm{Afr}}_n$ is an embedding. -/
theorem frCompleteSeriesToComplete_injective (n : ℕ) :
    Function.Injective (frCompleteSeriesToComplete n) := by
  intro x y hxy
  ext j
  apply frToAfr_injective n
  apply (FreeAlgebra.basisFreeMonoid ℝ (Fin n)).ext_elem
  intro α
  simp only [← coeffAfr_apply]
  by_cases hα : wordLength α = j
  · subst hα
    have hc := congrArg (coeff α) hxy
    simpa only [frCompleteSeriesToComplete, LieHom.coe_mk, coeff_ofCoeff] using hc
  · rw [coeffAfr_eq_zero_of_mem_AfrHomog (frToAfr_mem_AfrHomog (x.component j).2) hα,
      coeffAfr_eq_zero_of_mem_AfrHomog (frToAfr_mem_AfrHomog (y.component j).2) hα]

/-- Completed free Lie algebra $\overline{\mathfrak{fr}}_n \subset \overline{\mathrm{Afr}}_n$
consisting of formal series whose homogeneous parts lie in $\mathfrak{fr}_n$. -/
def frComplete (n : ℕ) : LieSubalgebra ℝ (AfrComplete n) where
  carrier := {z | ∀ j : ℕ, ∃ y ∈ frSubalgebra n, homogPart j z = afrToComplete n y}
  zero_mem' j := ⟨0, Submodule.zero_mem _, by simp⟩
  add_mem' {x y} hx hy j := by
    obtain ⟨ux, hux, hxj⟩ := hx j
    obtain ⟨uy, huy, hyj⟩ := hy j
    exact ⟨ux + uy, Submodule.add_mem _ hux huy, by rw [map_add, map_add, hxj, hyj]⟩
  smul_mem' r {x} hx j := by
    obtain ⟨ux, hux, hxj⟩ := hx j
    exact ⟨r • ux, Submodule.smul_mem _ r hux, by rw [map_smul, map_smul, hxj]⟩
  lie_mem' {x y} hx hy j := by
    choose ux hux hxj using hx
    choose uy huy hyj using hy
    refine ⟨∑ pq ∈ Finset.antidiagonal j, (ux pq.1 * uy pq.2 - uy pq.2 * ux pq.1),
      Submodule.sum_mem _ fun pq _ ↦ lie_mem_frSubalgebra (hux pq.1) (huy pq.2), ?_⟩
    have hswap : ∑ pq ∈ Finset.antidiagonal j, homogPart pq.1 y * homogPart pq.2 x =
        ∑ pq ∈ Finset.antidiagonal j, homogPart pq.2 y * homogPart pq.1 x :=
      Finset.sum_nbij' Prod.swap Prod.swap
        (fun pq hpq ↦ by rw [Finset.mem_antidiagonal] at hpq ⊢; dsimp; omega)
        (fun pq hpq ↦ by rw [Finset.mem_antidiagonal] at hpq ⊢; dsimp; omega)
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    rw [AfrComplete.lie_def, map_sub, homogPart_mul, homogPart_mul, hswap,
      ← Finset.sum_sub_distrib, map_sum]
    refine Finset.sum_congr rfl fun pq _ ↦ ?_
    rw [hxj pq.1, hyj pq.2, map_sub, map_mul, map_mul]

/-- The subalgebra `frComplete n` coincides with the range of `frCompleteSeriesToComplete n`. -/
theorem frComplete_eq_range_frCompleteSeriesToComplete (n : ℕ) :
    (frComplete n : Set (AfrComplete n)) = Set.range (frCompleteSeriesToComplete n) := by
  classical
  ext z
  constructor
  · intro hz
    have hpiece : ∀ j : ℕ, ∃ w : frHomog n j,
        homogPart j z = afrToComplete n (frToAfr n w.1) := by
      intro j
      obtain ⟨y, ⟨u, rfl⟩, hy⟩ := hz j
      let uj := DirectSum.decompose (frHomog n) u j
      refine ⟨uj, ?_⟩
      ext α
      rw [hy, coeff_afrToComplete, coeff_afrToComplete]
      by_cases hα : wordLength α = j
      · have hdecomp : u = ∑ k ∈ (DirectSum.decompose (frHomog n) u).support,
            ((DirectSum.decompose (frHomog n) u k : frHomog n k) : frLie n) :=
          (DirectSum.sum_support_decompose (frHomog n) u).symm
        conv_lhs => rw [hdecomp, map_sum, map_sum]
        by_cases hj : j ∈ (DirectSum.decompose (frHomog n) u).support
        · rw [Finset.sum_eq_single j]
          · intro k _ hkj
            exact coeffAfr_eq_zero_of_mem_AfrHomog
              (frToAfr_mem_AfrHomog (DirectSum.decompose (frHomog n) u k).2) (by omega)
          · intro hnot; exact (hnot hj).elim
        · have hj0 : uj = 0 := by
            simpa [uj, DFinsupp.mem_support_iff] using hj
          rw [hj0, ZeroMemClass.coe_zero, map_zero, map_zero]
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hkj : k ≠ j := fun h ↦ hj (h ▸ hk)
          exact coeffAfr_eq_zero_of_mem_AfrHomog
            (frToAfr_mem_AfrHomog (DirectSum.decompose (frHomog n) u k).2) (by omega)
      · have hzero : coeff α (homogPart j z) = 0 := coeff_homogPart_of_ne hα z
        rw [hy, coeff_afrToComplete] at hzero
        rw [hzero, coeffAfr_eq_zero_of_mem_AfrHomog (frToAfr_mem_AfrHomog uj.2) hα]
    choose w hw using hpiece
    refine ⟨⟨w⟩, ?_⟩
    ext α
    have hc := congrArg (coeff α) (hw (wordLength α))
    rw [coeff_homogPart_of_eq rfl, coeff_afrToComplete] at hc
    simpa only [frCompleteSeriesToComplete, LieHom.coe_mk, coeff_ofCoeff] using hc.symm
  · rintro ⟨w, rfl⟩ j
    refine ⟨frToAfr n (w.component j).1, ⟨(w.component j).1, rfl⟩, ?_⟩
    ext α
    rw [coeff_homogPart, coeff_afrToComplete]
    split_ifs with hα
    · subst hα
      simp only [frCompleteSeriesToComplete, LieHom.coe_mk, coeff_ofCoeff]
    · exact (coeffAfr_eq_zero_of_mem_AfrHomog (frToAfr_mem_AfrHomog (w.component j).2) hα).symm

/-- Theorem 1.1(d), part (c) (completed Friedrichs' theorem): a formal series
$z \in \overline{\mathrm{Afr}}_n$ lies in $\overline{\mathfrak{fr}}_n$ if and only if
$\Delta(z) = z \otimes 1 + 1 \otimes z$. -/
theorem mem_frComplete_iff_coproduct {n : ℕ} {z : AfrComplete n} :
    z ∈ frComplete n ↔ coproductComplete n z = tmulComplete z 1 + tmulComplete 1 z := by
  constructor
  · intro hz
    ext α β
    let j := wordLength α + wordLength β
    obtain ⟨y, hy, hj⟩ := hz j
    have hy_prim := (mem_frSubalgebra_iff_coproduct.mp hy)
    have h1 := coproductComplete_homogPart j z α β
    rw [ite_eq_left rfl, hj, coproductComplete_afrToComplete, hy_prim, map_add,
      tensorToComplete_tmul, tensorToComplete_tmul, map_one, ← hj] at h1
    rw [← h1, tensorCoeff_add, tensorCoeff_tmulComplete, tensorCoeff_tmulComplete,
      tensorCoeff_add, tensorCoeff_tmulComplete, tensorCoeff_tmulComplete,
      coeff_homogPart, coeff_homogPart]
    by_cases hβ : β = 1
    · subst hβ
      by_cases hα : α = 1
      · subst hα; simp [j, wordLength_one]
      · simp [j, wordLength_one, coeff_one_of_ne hα]
    · by_cases hα : α = 1
      · subst hα; simp [j, wordLength_one, coeff_one_of_ne hβ]
      · simp [coeff_one_of_ne hα, coeff_one_of_ne hβ]
  · intro hprim j
    let y : Afr n := homogPartAfr n j (truncToAfr j z)
    have hy_eq : afrToComplete n y = homogPart j z := by
      ext α
      rw [coeff_afrToComplete, coeffAfr_homogPartAfr, coeff_homogPart]
      split_ifs with hα
      · exact coeffAfr_truncToAfr_of_le (by omega) z
      · rfl
    refine ⟨y, ?_, hy_eq.symm⟩
    rw [mem_frSubalgebra_iff_coproduct]
    apply tensorToComplete_injective n
    rw [← coproductComplete_afrToComplete, hy_eq, map_add, tensorToComplete_tmul,
      tensorToComplete_tmul, map_one, hy_eq]
    ext α β
    rw [coproductComplete_homogPart, hprim, tensorCoeff_add, tensorCoeff_tmulComplete,
      tensorCoeff_tmulComplete, tensorCoeff_add, tensorCoeff_tmulComplete,
      tensorCoeff_tmulComplete, coeff_homogPart, coeff_homogPart]
    by_cases hβ : β = 1
    · subst hβ
      by_cases hα : α = 1
      · subst hα
        simp only [wordLength_one, add_zero, coeff_one_one, mul_one, one_mul]
        split_ifs <;> ring
      · simp [wordLength_one, coeff_one_of_ne hα]
    · by_cases hα : α = 1
      · subst hα; simp [wordLength_one, coeff_one_of_ne hβ]
      · simp [coeff_one_of_ne hα, coeff_one_of_ne hβ]

theorem frComplete_le_AfrCompletePos {n : ℕ} {z : AfrComplete n} (hz : z ∈ frComplete n) :
    z ∈ AfrCompletePos n := by
  obtain ⟨y, hy, h0⟩ := hz 0
  rw [mem_AfrCompletePos]
  have hc := congrArg (coeff (1 : Word n)) h0
  rw [coeff_homogPart_of_eq (wordLength_one n), coeff_afrToComplete,
    coeffAfr_one_eq_zero_of_mem_frSubalgebra hy] at hc
  exact hc

theorem afrToComplete_mem_frComplete {n : ℕ} {z : Afr n} (hz : z ∈ frSubalgebra n) :
    afrToComplete n z ∈ frComplete n := by
  rw [mem_frComplete_iff_coproduct, coproductComplete_afrToComplete,
    mem_frSubalgebra_iff_coproduct.mp hz, map_add, tensorToComplete_tmul,
    tensorToComplete_tmul, map_one]

theorem omega_mem_frComplete (n : ℕ) (j : Fin n) : omega n j ∈ frComplete n := by
  rw [← afrToComplete_omegaAfr]
  exact afrToComplete_mem_frComplete (omegaAfr_mem_frSubalgebra n j)

/-- For every $x \in \overline{\mathfrak{fr}}_n$, $x^\circ = -x$. -/
theorem starCirc_eq_neg_of_mem_frComplete {n : ℕ} {x : AfrComplete n} (hx : x ∈ frComplete n) :
    starCirc x = -x := by
  have hfr : ∀ u : frLie n, starCircAfr n (frToAfr n u) = -frToAfr n u := by
    intro u
    have hspan : u ∈ Submodule.span ℝ (Set.range (TauCeti.FreeLieAlgebra.word ℝ :
        FreeMagma (Fin n) → frLie n)) := by
      rw [TauCeti.FreeLieAlgebra.span_range_word]; trivial
    induction hspan using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w, rfl⟩ := hy
      induction w with
      | ih1 a => simp
      | ih2 u v hu hv =>
        simp only [TauCeti.FreeLieAlgebra.word_mul, frToAfr_lie, map_sub, starCircAfr_mul, hu, hv,
          neg_mul, mul_neg, neg_neg, neg_sub]
    | zero => simp
    | add y z _ _ hy hz => rw [map_add, map_add, hy, hz, neg_add]
    | smul r y _ hy => simp [map_smul, hy]
  ext α
  obtain ⟨y, ⟨u, rfl⟩, hj⟩ := hx (wordLength α)
  have h1 := congrArg (coeff α) hj
  have h2 := congrArg (coeff (wordReverse α)) hj
  rw [coeff_homogPart_of_eq rfl] at h1
  rw [coeff_homogPart_of_eq (wordLength_wordReverse α)] at h2
  rw [coeff_starCirc, coeff_neg, h2, ← coeff_starCirc, starCirc_afrToComplete, hfr u, map_neg,
    coeff_neg, ← h1]

theorem dilation_mem_frComplete {n : ℕ} (ξ : ℝ) {x : AfrComplete n} (hx : x ∈ frComplete n) :
    dilation ξ x ∈ frComplete n := by
  rw [mem_frComplete_iff_coproduct] at hx ⊢
  ext α β
  rw [coproductComplete_dilation, tensorCoeff_ofTensorCoeff, hx, tensorCoeff_add,
    tensorCoeff_tmulComplete, tensorCoeff_tmulComplete, tensorCoeff_add,
    tensorCoeff_tmulComplete, tensorCoeff_tmulComplete, coeff_dilation, coeff_dilation]
  by_cases hβ : β = 1
  · subst hβ
    by_cases hα : α = 1
    · subst hα; simp [wordLength_one]
    · simp [wordLength_one, coeff_one_of_ne hα]
  · by_cases hα : α = 1
    · subst hα; simp [wordLength_one, coeff_one_of_ne hβ]
    · simp [coeff_one_of_ne hα, coeff_one_of_ne hβ]

theorem isClosed_frComplete (n : ℕ) : IsClosed (frComplete n : Set (AfrComplete n)) := by
  have heq : (frComplete n : Set (AfrComplete n)) =
      {z | coproductComplete n z = tmulComplete z 1 + tmulComplete 1 z} := by
    ext z; exact mem_frComplete_iff_coproduct
  rw [heq]
  exact isClosed_eq (continuous_coproductComplete n)
    ((continuous_tmulComplete.comp (continuous_id.prodMk continuous_const)).add
      (continuous_tmulComplete.comp (continuous_const.prodMk continuous_id)))

end Papers.arxiv_2411_11184
