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

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Homotopy.Contractible
public import Papers.arxiv_2411_11184.BanachAlgebras
public import Papers.arxiv_2411_11184.FormalGroup

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Algebra.Lie.UniversalEnveloping.Dynkin

/-!
# Completed Free Lie Algebras $\mathfrak{fr}_n^\xi, \mathfrak{fr}_n^\infty$ and Lie Groups
$\mathrm{Fr}_n^\xi, \mathrm{Fr}_n^\infty$

This module formalizes §2.2 of Yury A. Neretin, *A Lie group corresponding to the free Lie algebra
and its universality* (`arXiv:2411.11184`): the Banach–Lie algebras $\mathfrak{fr}_n^\xi$, the
Fréchet–Lie algebra $\mathfrak{fr}_n^\infty$, the Banach–Lie groups $\mathrm{Fr}_n^\xi$, the
Fréchet–Lie group $\mathrm{Fr}_n^\infty$, closedness and Polishness (Proposition 2.3),
contractibility and simple connectedness (Proposition 2.4), the exponential and logarithm maps,
generation of $\mathrm{Fr}_n^\xi$ by $\exp(\mathfrak{fr}_n^\xi)$ (Corollary 2.5, `cor:generated`),
and the failure of $\exp(\mathfrak{fr}_n^\infty)$ to contain a neighborhood of $1$ for $n \ge 2$
(Observation 2.6), together with the $n = 1$ counterexample where $\exp$ is surjective.

## Main declarations

- `Papers.arxiv_2411_11184.frXi`, `Papers.arxiv_2411_11184.frInfty`,
  `Papers.arxiv_2411_11184.denseRange_frToXi`: completed free Lie algebras
  $\mathfrak{fr}_n^\xi$ and $\mathfrak{fr}_n^\infty$.
- `Papers.arxiv_2411_11184.FrXiSet`, `Papers.arxiv_2411_11184.FrXi`,
  `Papers.arxiv_2411_11184.FrInftySet`, `Papers.arxiv_2411_11184.FrInfty`,
  `Papers.arxiv_2411_11184.FrXi.iso`, `Papers.arxiv_2411_11184.FrInfty.toFrXi`: the
  Banach–Lie groups $\mathrm{Fr}_n^\xi$ and Fréchet–Lie group $\mathrm{Fr}_n^\infty$.
- `Papers.arxiv_2411_11184.isClosed_FrXiSet`, `Papers.arxiv_2411_11184.isClosed_FrInftySet`,
  `Papers.arxiv_2411_11184.instPolishSpaceFrXi`,
  `Papers.arxiv_2411_11184.instPolishSpaceFrInfty`: Proposition 2.3.
- `Papers.arxiv_2411_11184.instContractibleSpaceFrXi`,
  `Papers.arxiv_2411_11184.instContractibleSpaceFrInfty`,
  `Papers.arxiv_2411_11184.simplyConnectedSpace_FrXi`,
  `Papers.arxiv_2411_11184.simplyConnectedSpace_FrInfty`: Proposition 2.4.
- `Papers.arxiv_2411_11184.expXi`, `Papers.arxiv_2411_11184.expInfty`,
  `Papers.arxiv_2411_11184.logAfrXi`, `Papers.arxiv_2411_11184.logXi`,
  `Papers.arxiv_2411_11184.evalBanachXi_expXi`,
  `Papers.arxiv_2411_11184.evalBanachInfty_expInfty`: exponential and logarithm maps.
- `Papers.arxiv_2411_11184.subgroup_closure_range_expXi_eq_top`: Corollary 2.5 (`cor:generated`).
- `Papers.arxiv_2411_11184.observation_2_6`,
  `Papers.arxiv_2411_11184.observation_2_6_counterexample_one`: Observation 2.6 for $n \ge 2$
  and its $n = 1$ counterexample.

## Source correspondence

- §2.2 (`arXiv:2411.11184`, `main.tex:955-1119`): `frXi`, `frInfty`,
  `FrXi`, `FrInfty`, `isClosed_FrXiSet`, `isClosed_FrInftySet`, `instPolishSpaceFrXi`,
  `instPolishSpaceFrInfty`, `instContractibleSpaceFrXi`, `instContractibleSpaceFrInfty`, `expXi`,
  `expInfty`, `logXi`, `subgroup_closure_range_expXi_eq_top`, `observation_2_6`.

## Formalization Notes

- §2.2, Observation 2.6 (`arXiv:2411.11184`, `main.tex:1082-1118`): the statement asserts for
  unspecified $n$ (whereas $n \ge 2$ is required, and $n \ge 2$ is only mentioned later in §2.4
  Remark (b), `main.tex:1392`) that $\exp(\mathfrak{fr}_n^\infty)$ does not contain a neighborhood
  of $1 \in \mathrm{Fr}_n^\infty$; for $n = 1$, $\mathrm{Afr}_1$ is commutative and
  $\exp : \mathfrak{fr}_1^\infty \to \mathrm{Fr}_1^\infty$ is surjective
  (`observation_2_6_counterexample_one`).
-/

public section

noncomputable section

open scoped Topology TensorProduct Matrix.Norms.Operator

namespace Papers.arxiv_2411_11184

@[instance_reducible]
private def decidableEqWordBG (n : ℕ) : DecidableEq (Word n) :=
  fun α β ↦ decidable_of_iff (α.toList = β.toList) FreeMonoid.ext_iff.symm

attribute [local instance] decidableEqWordBG

/-! ### Completed free Lie algebras $\mathfrak{fr}_n^\xi$ and $\mathfrak{fr}_n^\infty$ -/

/-- The Banach–Lie algebra $\mathfrak{fr}_n^\xi = \overline{\mathfrak{fr}}_n \cap
\mathrm{Afr}_n^\xi$ (`main.tex:958`). -/
def frXi (n : ℕ) (ξ : ℝ) (hξ : 0 < ξ) : LieSubalgebra ℝ (AfrXi n ξ hξ) where
  carrier := {x | x.val ∈ frComplete n}
  zero_mem' := (frComplete n).zero_mem
  add_mem' hx hy := (frComplete n).add_mem hx hy
  smul_mem' r {_} hx := (frComplete n).smul_mem r hx
  lie_mem' hx hy := (frComplete n).lie_mem hx hy

/-- The Fréchet–Lie algebra $\mathfrak{fr}_n^\infty = \overline{\mathfrak{fr}}_n \cap
\mathrm{Afr}_n^\infty$ (`main.tex:959`). -/
def frInfty (n : ℕ) : LieSubalgebra ℝ (AfrInfty n) where
  carrier := {x | x.val ∈ frComplete n}
  zero_mem' := (frComplete n).zero_mem
  add_mem' hx hy := (frComplete n).add_mem hx hy
  smul_mem' r {_} hx := (frComplete n).smul_mem r hx
  lie_mem' hx hy := (frComplete n).lie_mem hx hy

@[simp] theorem mem_frXi_iff {n : ℕ} {ξ : ℝ} {hξ : 0 < ξ} {x : AfrXi n ξ hξ} :
    x ∈ frXi n ξ hξ ↔ x.val ∈ frComplete n := by rfl

@[simp] theorem mem_frInfty_iff {n : ℕ} {x : AfrInfty n} :
    x ∈ frInfty n ↔ x.val ∈ frComplete n := by rfl

theorem isClosed_frXi (n : ℕ) (ξ : ℝ) (hξ : 0 < ξ) :
    IsClosed (frXi n ξ hξ : Set (AfrXi n ξ hξ)) := by
  have heq : (frXi n ξ hξ : Set (AfrXi n ξ hξ)) =
      (AfrXi.toAfrComplete n ξ hξ) ⁻¹' (frComplete n : Set (AfrComplete n)) := by
    ext x
    rw [SetLike.mem_coe, mem_frXi_iff, Set.mem_preimage, SetLike.mem_coe, AfrXi.toAfrComplete_apply]
  rw [heq]
  exact (isClosed_frComplete n).preimage (AfrXi.continuous_toAfrComplete n ξ hξ)

theorem isClosed_frInfty (n : ℕ) : IsClosed (frInfty n : Set (AfrInfty n)) := by
  have heq : (frInfty n : Set (AfrInfty n)) =
      (AfrInfty.toAfrComplete n) ⁻¹' (frComplete n : Set (AfrComplete n)) := by
    ext x
    rw [SetLike.mem_coe, mem_frInfty_iff, Set.mem_preimage, SetLike.mem_coe,
      AfrInfty.toAfrComplete_apply]
  rw [heq]
  exact (isClosed_frComplete n).preimage (AfrInfty.continuous_toAfrComplete n)

instance instCompleteSpaceFrLieXi (n : ℕ) (ξ : ℝ) (hξ : 0 < ξ) : CompleteSpace (frXi n ξ hξ) :=
  (isClosed_frXi n ξ hξ).completeSpace_coe

instance instPolishSpaceFrLieXi (n : ℕ) (ξ : ℝ) (hξ : 0 < ξ) : PolishSpace (frXi n ξ hξ) :=
  (isClosed_frXi n ξ hξ).polishSpace

instance instCompleteSpaceFrLieInfty (n : ℕ) : CompleteSpace (frInfty n) :=
  (isClosed_frInfty n).completeSpace_coe

instance instPolishSpaceFrLieInfty (n : ℕ) : PolishSpace (frInfty n) :=
  (isClosed_frInfty n).polishSpace

@[continuity, fun_prop]
theorem continuous_lie_frXi (n : ℕ) (ξ : ℝ) (hξ : 0 < ξ) :
    Continuous (fun p : frXi n ξ hξ × frXi n ξ hξ ↦ ⁅p.1, p.2⁆) :=
  Continuous.subtype_mk
    ((AfrXi.continuous_lie n ξ hξ).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))) _

@[continuity, fun_prop]
theorem continuous_lie_frInfty (n : ℕ) :
    Continuous (fun p : frInfty n × frInfty n ↦ ⁅p.1, p.2⁆) :=
  Continuous.subtype_mk
    ((AfrInfty.continuous_lie n).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))) _

private theorem frLie_induction {n : ℕ} {P : frLie n → Prop}
    (hword : ∀ w : FreeMagma (Fin n), P (TauCeti.FreeLieAlgebra.word ℝ w))
    (hzero : P 0)
    (hadd : ∀ x y : frLie n, P x → P y → P (x + y))
    (hsmul : ∀ (r : ℝ) (x : frLie n), P x → P (r • x))
    (u : frLie n) : P u := by
  have hspan : u ∈ Submodule.span ℝ (Set.range (TauCeti.FreeLieAlgebra.word ℝ :
      FreeMagma (Fin n) → frLie n)) := by
    rw [TauCeti.FreeLieAlgebra.span_range_word]; trivial
  induction hspan using Submodule.span_induction with
  | mem y hy => obtain ⟨w, rfl⟩ := hy; exact hword w
  | zero => exact hzero
  | add x y _ _ hx hy => exact hadd x y hx hy
  | smul r x _ hx => exact hsmul r x hx

private abbrev ueEquivAfr (n : ℕ) :
    UniversalEnvelopingAlgebra ℝ (frLie n) ≃ₐ[ℝ] Afr n :=
  FreeLieAlgebra.universalEnvelopingEquivFreeAlgebra ℝ (Fin n)

private theorem ueEquivAfr_iota {n : ℕ} (u : frLie n) :
    ueEquivAfr n (UniversalEnvelopingAlgebra.ι ℝ u) = frToAfr n u := by
  refine frLie_induction
    (P := fun u ↦ ueEquivAfr n (UniversalEnvelopingAlgebra.ι ℝ u) = frToAfr n u)
    (fun w ↦ ?_) (by simp)
    (fun x y hx hy ↦ by rw [map_add (UniversalEnvelopingAlgebra.ι ℝ), map_add, hx, hy, map_add])
    (fun r x hx ↦ by rw [map_smul (UniversalEnvelopingAlgebra.ι ℝ), map_smul, hx, map_smul]) u
  induction w with
  | ih1 j =>
    rw [TauCeti.FreeLieAlgebra.word_of, frToAfr_of]
    simp [ueEquivAfr, omegaAfr_def]
  | ih2 a b ha hb =>
    let : LieRing (UniversalEnvelopingAlgebra ℝ (frLie n)) := LieRing.ofAssociativeRing
    let : LieAlgebra ℝ (UniversalEnvelopingAlgebra ℝ (frLie n)) := LieAlgebra.ofAssociativeAlgebra
    rw [TauCeti.FreeLieAlgebra.word_mul, frToAfr_lie, LieHom.map_lie,
      LieRing.of_associative_ring_bracket, map_sub, map_mul, map_mul, ha, hb]

private theorem coproductAfr_ueEquivAfr (n : ℕ)
    (u : UniversalEnvelopingAlgebra ℝ (frLie n)) :
    coproductAfr n (ueEquivAfr n u) =
      Algebra.TensorProduct.map (ueEquivAfr n).toAlgHom
        (ueEquivAfr n).toAlgHom (Coalgebra.comul (R := ℝ) u) := by
  let e := ueEquivAfr n
  let : LieRing (Afr n ⊗[ℝ] Afr n) := LieRing.ofAssociativeRing
  let : LieAlgebra ℝ (Afr n ⊗[ℝ] Afr n) := LieAlgebra.ofAssociativeAlgebra
  have halg : (coproductAfr n).comp e.toAlgHom =
      (Algebra.TensorProduct.map e.toAlgHom e.toAlgHom).comp
        (Bialgebra.comulAlgHom ℝ (UniversalEnvelopingAlgebra ℝ (frLie n))) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply FreeLieAlgebra.hom_ext
    intro j
    have hι : e (UniversalEnvelopingAlgebra.ι ℝ (FreeLieAlgebra.of ℝ j)) = omegaAfr n j := by
      simp [e, ueEquivAfr, omegaAfr_def]
    change coproductAfr n (e (UniversalEnvelopingAlgebra.ι ℝ (FreeLieAlgebra.of ℝ j))) =
      Algebra.TensorProduct.map e.toAlgHom e.toAlgHom
        (Bialgebra.comulAlgHom ℝ (UniversalEnvelopingAlgebra ℝ (frLie n))
          (UniversalEnvelopingAlgebra.ι ℝ (FreeLieAlgebra.of ℝ j)))
    rw [hι, coproductAfr_omegaAfr, Bialgebra.comulAlgHom_apply,
      TauCeti.UniversalEnvelopingAlgebra.comul_ι, map_add, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul, map_one]
    exact congrArg₂ (· + ·) (congrArg (· ⊗ₜ[ℝ] 1) hι.symm) (congrArg (1 ⊗ₜ[ℝ] ·) hι.symm)
  exact DFunLike.congr_fun halg u

private def eulerDerivBG (n : ℕ) : LieDerivation ℝ (frLie n) (frLie n) :=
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
    rw [DirectSum.toModule_lof]; rfl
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
              ⁅y, toLin (TauCeti.FreeLieAlgebra.word ℝ u)⁆) ?_ ?_ ?_ ?_ (hspan b)
        · rintro _ ⟨v, rfl⟩
          have hu := TauCeti.FreeLieAlgebra.word_mem_homogeneousSubmodule ℝ u
          have hv := TauCeti.FreeLieAlgebra.word_mem_homogeneousSubmodule ℝ v
          have huv : ⁅TauCeti.FreeLieAlgebra.word ℝ u, TauCeti.FreeLieAlgebra.word ℝ v⁆ ∈
              frHomog n (u.length + v.length) := SetLike.GradedBracket.bracket_mem hu hv
          rw [hhomog _ _ huv, hhomog _ _ hu, hhomog _ _ hv, lie_smul, lie_smul,
            ← lie_skew (TauCeti.FreeLieAlgebra.word ℝ v), smul_neg, sub_neg_eq_add,
            Nat.cast_add, add_smul, add_comm]
        · simp
        · intro y₁ y₂ _ _ h₁ h₂; simp only [lie_add, add_lie, map_add, h₁, h₂]; abel
        · intro r y _ hy; simp only [lie_smul, smul_lie, map_smul, hy, smul_sub]
      · simp
      · intro x₁ x₂ _ _ h₁ h₂; simp only [add_lie, lie_add, map_add, h₁, h₂]; abel
      · intro r x _ hx; simp only [smul_lie, lie_smul, map_smul, hx, smul_sub] }

private theorem exists_homogPart_frLie_of_mem_frComplete {n : ℕ} {z : AfrComplete n}
    (hz : z ∈ frComplete n) (j : ℕ) :
    ∃ u : frLie n, homogPart j z = afrToComplete n (frToAfr n u) := by
  cases j with
  | zero =>
    refine ⟨0, ?_⟩
    ext α
    rw [map_zero, map_zero, coeff_zero, coeff_homogPart]
    split_ifs with hα
    · rw [wordLength_eq_zero.mp hα]
      exact mem_AfrCompletePos.mp (frComplete_le_AfrCompletePos hz)
    · rfl
  | succ k =>
    let zj : Afr n := ∑ α ∈ finiteWordsOfLength n (k + 1), coeff α z • monomialAfr α
    have hzj_comp : afrToComplete n zj = homogPart (k + 1) z := by
      ext α
      rw [coeff_afrToComplete, coeff_homogPart]
      dsimp [zj]; rw [map_sum]
      simp_rw [map_smul, smul_eq_mul, coeffAfr_monomialAfr_eq_ite]
      by_cases hα : wordLength α = k + 1
      · rw [ite_eq_left hα, Finset.sum_eq_single α]
        · simp
        · intro β _ hβα; rw [ite_eq_right (Ne.symm hβα), mul_zero]
        · intro hnot; exact (hnot (mem_finiteWordsOfLength.mpr hα)).elim
      · rw [ite_eq_right hα]
        refine Finset.sum_eq_zero fun β hβ ↦ ?_
        have hne : α ≠ β := fun h ↦ hα (h ▸ mem_finiteWordsOfLength.mp hβ)
        rw [ite_eq_right hne, mul_zero]
    have hprim_comp := mem_frComplete_iff_coproduct.mp hz
    have hzj_prim : coproductAfr n zj = zj ⊗ₜ[ℝ] 1 + 1 ⊗ₜ[ℝ] zj := by
      apply tensorToComplete_injective n
      rw [← coproductComplete_afrToComplete, hzj_comp, map_add, tensorToComplete_tmul,
        tensorToComplete_tmul, map_one, hzj_comp]
      ext α β
      rw [coproductComplete_homogPart, hprim_comp, tensorCoeff_add, tensorCoeff_tmulComplete,
        tensorCoeff_tmulComplete, tensorCoeff_add, tensorCoeff_tmulComplete,
        tensorCoeff_tmulComplete, coeff_homogPart, coeff_homogPart]
      by_cases hβ : β = 1
      · subst hβ; by_cases hα : α = 1
        · subst hα; simp [wordLength_one]
        · simp [wordLength_one, coeff_one_of_ne hα]
      · by_cases hα : α = 1
        · subst hα; simp [wordLength_one, coeff_one_of_ne hβ]
        · simp [coeff_one_of_ne hα, coeff_one_of_ne hβ]
    let e := ueEquivAfr n
    let a := e.symm zj
    have hcomul : Coalgebra.comul (R := ℝ) a = 1 ⊗ₜ[ℝ] a + a ⊗ₜ[ℝ] 1 := by
      let f : UniversalEnvelopingAlgebra ℝ (frLie n) ⊗[ℝ]
          UniversalEnvelopingAlgebra ℝ (frLie n) ≃ₐ[ℝ] Afr n ⊗[ℝ] Afr n :=
        Algebra.TensorProduct.congr e e
      apply f.injective
      change Algebra.TensorProduct.map e.toAlgHom e.toAlgHom (Coalgebra.comul (R := ℝ) a) =
        Algebra.TensorProduct.map e.toAlgHom e.toAlgHom (1 ⊗ₜ[ℝ] a + a ⊗ₜ[ℝ] 1)
      rw [← coproductAfr_ueEquivAfr, map_add, Algebra.TensorProduct.map_tmul,
        Algebra.TensorProduct.map_tmul, map_one]
      change coproductAfr n (e (e.symm zj)) = 1 ⊗ₜ[ℝ] e (e.symm zj) + e (e.symm zj) ⊗ₜ[ℝ] 1
      rw [e.apply_symm_apply, hzj_prim, add_comm]
    have hcounit : Coalgebra.counit (R := ℝ) a = 0 := by
      have halg : (Bialgebra.counitAlgHom ℝ (UniversalEnvelopingAlgebra ℝ (frLie n))).comp
          e.symm.toAlgHom = constantTermAfr n := by
        apply FreeAlgebra.hom_ext; ext i
        have hι : e.symm (FreeAlgebra.ι ℝ i) =
            UniversalEnvelopingAlgebra.ι ℝ (FreeLieAlgebra.of ℝ i) :=
          e.symm_apply_eq.mpr (by rw [ueEquivAfr_iota, frToAfr_of, omegaAfr_def])
        change Bialgebra.counitAlgHom ℝ (UniversalEnvelopingAlgebra ℝ (frLie n))
            (e.symm (FreeAlgebra.ι ℝ i)) = constantTermAfr n (FreeAlgebra.ι ℝ i)
        rw [hι, Bialgebra.counitAlgHom_apply, TauCeti.UniversalEnvelopingAlgebra.counit_ι,
          ← omegaAfr_def, constantTermAfr_omegaAfr]
      have hc0 := DFunLike.congr_fun halg zj
      rw [AlgHom.comp_apply, Bialgebra.counitAlgHom_apply, constantTermAfr_eq_coeffAfr_one] at hc0
      change Coalgebra.counit (R := ℝ) (e.symm.toAlgHom zj) = 0
      rw [hc0]; dsimp [zj]; rw [map_sum]
      refine Finset.sum_eq_zero fun α hα ↦ ?_
      rw [map_smul, coeffAfr_monomialAfr_of_ne (fun h ↦ by
        have := congrArg wordLength h
        rw [wordLength_one, mem_finiteWordsOfLength.mp hα] at this; omega), smul_zero]
    have heig : (TauCeti.UniversalEnvelopingAlgebra.envelopingDerivation ℝ (frLie n)
        (eulerDerivBG n) : Module.End ℝ (UniversalEnvelopingAlgebra ℝ (frLie n))) a =
        ((k + 1 : ℕ) : ℝ) • a := by
      dsimp [a, zj]; rw [map_sum, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      rw [map_smul, map_smul, smul_comm]
      congr 1
      have hlen : wordLength α = k + 1 := mem_finiteWordsOfLength.mp hα
      rw [← hlen]
      clear hα hlen
      induction α using FreeMonoid.recOn with
      | ofList l => induction l with
        | nil =>
          simp only [FreeMonoid.ofList_nil, monomialAfr_one, map_one, wordLength_one, Nat.cast_zero,
            zero_smul]
          exact TauCeti.derivationLieAlgebra.apply_one_eq_zero _
        | cons b l ih =>
          rw [FreeMonoid.ofList_cons, monomialAfr_mul, map_mul, monomialAfr_of, wordLength_mul,
            wordLength_of, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
          have hb : e.symm (omegaAfr n b) =
              UniversalEnvelopingAlgebra.ι ℝ (FreeLieAlgebra.of ℝ b) :=
            e.symm_apply_eq.mpr (by rw [ueEquivAfr_iota, frToAfr_of])
          rw [TauCeti.UniversalEnvelopingAlgebra.envelopingDerivation_mul, ih, hb,
            TauCeti.UniversalEnvelopingAlgebra.envelopingDerivation_ι]
          have heul : eulerDerivBG n (FreeLieAlgebra.of ℝ b) = FreeLieAlgebra.of ℝ b := by
            have h1 : FreeLieAlgebra.of ℝ b ∈ frHomog n 1 := by
              rw [← TauCeti.FreeLieAlgebra.word_of ℝ b]
              exact TauCeti.FreeLieAlgebra.word_mem_homogeneousSubmodule ℝ (FreeMagma.of b)
            change (DirectSum.toModule ℝ ℕ (frLie n) fun m ↦ (m : ℝ) • (frHomog n m).subtype)
                (DirectSum.decompose (frHomog n) (FreeLieAlgebra.of ℝ b)) = FreeLieAlgebra.of ℝ b
            rw [DirectSum.decompose_of_mem (frHomog n) h1]
            change (DirectSum.toModule ℝ ℕ (frLie n) fun m ↦ (m : ℝ) • (frHomog n m).subtype)
                (DirectSum.lof ℝ ℕ (fun m ↦ frHomog n m) 1 ⟨FreeLieAlgebra.of ℝ b, h1⟩) =
              FreeLieAlgebra.of ℝ b
            rw [DirectSum.toModule_lof]; simp
          rw [heul, mul_smul_comm]
    have hunit : IsUnit ((k + 1 : ℕ) : ℝ) :=
      Ne.isUnit (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
    obtain ⟨u, hu⟩ :=
      (eulerDerivBG n).mem_range_ι_of_isPrimitiveElem_of_envelopingDerivation_eq_smul
        ⟨hcounit, hcomul⟩ hunit heig
    dsimp only [LieHom.coe_toLinearMap] at hu
    refine ⟨u, ?_⟩
    rw [← hzj_comp]; congr 1
    rw [← ueEquivAfr_iota, hu]
    exact (e.apply_symm_apply zj).symm

private theorem frToAfr_mem_frSubalgebra {n : ℕ} (u : frLie n) :
    frToAfr n u ∈ frSubalgebra n := by
  refine frLie_induction (P := fun u ↦ frToAfr n u ∈ frSubalgebra n) (fun w ↦ ?_) (by simp)
    (fun x y hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
    (fun r x hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ r hx) u
  induction w with
  | ih1 j =>
    rw [TauCeti.FreeLieAlgebra.word_of, frToAfr_of]
    exact omegaAfr_mem_frSubalgebra n j
  | ih2 a b ha hb =>
    rw [TauCeti.FreeLieAlgebra.word_mul, frToAfr_lie]
    exact lie_mem_frSubalgebra ha hb

private theorem afrToComplete_frToAfr_mem_frComplete {n : ℕ} (u : frLie n) :
    afrToComplete n (frToAfr n u) ∈ frComplete n := by
  rw [mem_frComplete_iff_coproduct, coproductComplete_afrToComplete,
    mem_frSubalgebra_iff_coproduct.mp (frToAfr_mem_frSubalgebra u),
    map_add, tensorToComplete_tmul, tensorToComplete_tmul, map_one]

/-- Canonical inclusion of the polynomial free Lie algebra $\mathfrak{fr}_n$ into
$\mathfrak{fr}_n^\xi$. -/
def frToXi (n : ℕ) (ξ : ℝ) (hξ : 0 < ξ) : frLie n →ₗ[ℝ] frXi n ξ hξ where
  toFun u := ⟨afrToXi n ξ hξ (frToAfr n u), by
    rw [mem_frXi_iff, val_afrToXi]
    exact afrToComplete_frToAfr_mem_frComplete u⟩
  map_add' u v := Subtype.ext (by simp)
  map_smul' r u := Subtype.ext (by simp)

@[simp] theorem val_frToXi {n : ℕ} {ξ : ℝ} {hξ : 0 < ξ} (u : frLie n) :
    (frToXi n ξ hξ u).1 = afrToXi n ξ hξ (frToAfr n u) := by rfl

/-- Density of the polynomial free Lie algebra $\mathfrak{fr}_n$ inside $\mathfrak{fr}_n^\xi$. -/
theorem denseRange_frToXi (n : ℕ) (ξ : ℝ) (hξ : 0 < ξ) : DenseRange (frToXi n ξ hξ) := by
  intro z
  rw [mem_closure_iff_seq_limit]
  have hpiece : ∀ j : ℕ, ∃ u : frLie n, frToXi n ξ hξ u =
      ⟨homogPartXi j z.1, by
        obtain ⟨u, hj⟩ := exists_homogPart_frLie_of_mem_frComplete (mem_frXi_iff.mp z.2) j
        rw [mem_frXi_iff, val_homogPartXi, hj]
        exact afrToComplete_frToAfr_mem_frComplete u⟩ := by
    intro j
    obtain ⟨u, hj⟩ := exists_homogPart_frLie_of_mem_frComplete (mem_frXi_iff.mp z.2) j
    exact ⟨u, Subtype.ext (AfrXi.ext (by
      rw [val_frToXi, val_afrToXi, val_homogPartXi, hj]))⟩
  choose u hu using hpiece
  refine ⟨fun N ↦ frToXi n ξ hξ (∑ j ∈ Finset.range N, u j),
    fun N ↦ ⟨∑ j ∈ Finset.range N, u j, rfl⟩, ?_⟩
  rw [Topology.IsInducing.subtypeVal.tendsto_nhds_iff]
  have hsum : ∀ N : ℕ, ((frToXi n ξ hξ (∑ j ∈ Finset.range N, u j) : frXi n ξ hξ) : AfrXi n ξ hξ) =
      ∑ j ∈ Finset.range N, homogPartXi j z.1 := by
    intro N
    rw [map_sum, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun j _ ↦ congrArg Subtype.val (hu j)
  have htend : Filter.Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, homogPartXi j z.1)
      Filter.atTop (𝓝 z.1) := (hasSum_homogPartXi z.1).tendsto_sum_nat
  simpa only [Function.comp_def, hsum] using htend

/-! ### The Banach–Lie groups $\mathrm{Fr}_n^\xi$ and Fréchet–Lie group $\mathrm{Fr}_n^\infty$ -/

/-- Underlying subset $\mathrm{Fr}_n^\xi = \overline{\mathrm{Fr}}_n \cap \mathrm{Afr}_n^\xi$
(`main.tex:970`). -/
def FrXiSet (n : ℕ) (ξ : ℝ) (hξ : 0 < ξ) : Set (AfrXi n ξ hξ) :=
  {x | x.val ∈ FrCompleteSet n}

@[simp] theorem mem_FrXiSet {n : ℕ} {ξ : ℝ} {hξ : 0 < ξ} {x : AfrXi n ξ hξ} :
    x ∈ FrXiSet n ξ hξ ↔ x.val ∈ FrCompleteSet n := by rfl

/-- The Banach–Lie group $\mathrm{Fr}_n^\xi$ (`main.tex:970`). -/
abbrev FrXi (n : ℕ) (ξ : ℝ) (hξ : 0 < ξ) : Type := {x : AfrXi n ξ hξ // x ∈ FrXiSet n ξ hξ}

/-- Underlying subset $\mathrm{Fr}_n^\infty = \overline{\mathrm{Fr}}_n \cap \mathrm{Afr}_n^\infty$
(`main.tex:970`). -/
def FrInftySet (n : ℕ) : Set (AfrInfty n) :=
  {x | x.val ∈ FrCompleteSet n}

@[simp] theorem mem_FrInftySet {n : ℕ} {x : AfrInfty n} :
    x ∈ FrInftySet n ↔ x.val ∈ FrCompleteSet n := by rfl

/-- The Fréchet–Lie group $\mathrm{Fr}_n^\infty$ (`main.tex:970`). -/
abbrev FrInfty (n : ℕ) : Type := {x : AfrInfty n // x ∈ FrInftySet n}

instance instGroupFrXi (n : ℕ) (ξ : ℝ) (hξ : 0 < ξ) : Group (FrXi n ξ hξ) where
  one := ⟨1, mem_FrXiSet.mpr (by rw [AfrXi.val_one]; exact one_mem_FrCompleteSet n)⟩
  mul g h := ⟨g.1 * h.1, mem_FrXiSet.mpr (by
    rw [AfrXi.val_mul]; exact mul_mem_FrCompleteSet (mem_FrXiSet.mp g.2) (mem_FrXiSet.mp h.2))⟩
  inv g := ⟨starCircXi g.1, mem_FrXiSet.mpr (by
    rw [val_starCircXi]; exact starCirc_mem_FrCompleteSet (mem_FrXiSet.mp g.2))⟩
  mul_assoc a b c := Subtype.ext (mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (one_mul a.1)
  mul_one a := Subtype.ext (mul_one a.1)
  inv_mul_cancel a := Subtype.ext (AfrXi.ext <| by
    change (starCircXi a.1 * a.1).val = (1 : AfrXi n ξ hξ).val
    rw [AfrXi.val_mul, val_starCircXi, AfrXi.val_one]
    exact starCirc_mul_of_mem_FrCompleteSet (mem_FrXiSet.mp a.2))

@[simp] theorem FrXi.coe_one {n : ℕ} {ξ : ℝ} {hξ : 0 < ξ} :
    ((1 : FrXi n ξ hξ) : AfrXi n ξ hξ) = 1 := by
  change (instGroupFrXi n ξ hξ).one.1 = 1; rfl
@[simp] theorem FrXi.coe_mul {n : ℕ} {ξ : ℝ} {hξ : 0 < ξ} (g h : FrXi n ξ hξ) :
    ((g * h : FrXi n ξ hξ) : AfrXi n ξ hξ) = g.1 * h.1 := by
  change ((instGroupFrXi n ξ hξ).mul g h).1 = g.1 * h.1; rfl
@[simp] theorem inv_eq_starCircXi {n : ℕ} {ξ : ℝ} {hξ : 0 < ξ} (g : FrXi n ξ hξ) :
    ((g⁻¹ : FrXi n ξ hξ) : AfrXi n ξ hξ) = starCircXi g.1 := by
  change ((instGroupFrXi n ξ hξ).inv g).1 = starCircXi g.1; rfl

instance instIsTopologicalGroupFrXi (n : ℕ) (ξ : ℝ) (hξ : 0 < ξ) :
    IsTopologicalGroup (FrXi n ξ hξ) where
  continuous_mul := Continuous.subtype_mk
    ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)) _
  continuous_inv := by
    have hinv : (fun a : FrXi n ξ hξ ↦ a⁻¹) = fun a ↦ ⟨starCircXi a.1, mem_FrXiSet.mpr (by
        rw [val_starCircXi]; exact starCirc_mem_FrCompleteSet (mem_FrXiSet.mp a.2))⟩ :=
      funext fun a ↦ Subtype.ext (inv_eq_starCircXi a)
    rw [hinv]
    exact Continuous.subtype_mk (starCircXi.continuous.comp continuous_subtype_val) _

instance instGroupFrInfty (n : ℕ) : Group (FrInfty n) where
  one := ⟨1, mem_FrInftySet.mpr (by rw [AfrInfty.val_one]; exact one_mem_FrCompleteSet n)⟩
  mul g h := ⟨g.1 * h.1, mem_FrInftySet.mpr (by
    rw [AfrInfty.val_mul]
    exact mul_mem_FrCompleteSet (mem_FrInftySet.mp g.2) (mem_FrInftySet.mp h.2))⟩
  inv g := ⟨starCircInfty g.1, mem_FrInftySet.mpr (by
    rw [val_starCircInfty]; exact starCirc_mem_FrCompleteSet (mem_FrInftySet.mp g.2))⟩
  mul_assoc a b c := Subtype.ext (mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (one_mul a.1)
  mul_one a := Subtype.ext (mul_one a.1)
  inv_mul_cancel a := Subtype.ext (AfrInfty.ext <| by
    change (starCircInfty a.1 * a.1).val = (1 : AfrInfty n).val
    rw [AfrInfty.val_mul, val_starCircInfty, AfrInfty.val_one]
    exact starCirc_mul_of_mem_FrCompleteSet (mem_FrInftySet.mp a.2))

@[simp] theorem FrInfty.coe_one {n : ℕ} : ((1 : FrInfty n) : AfrInfty n) = 1 := by
  change (instGroupFrInfty n).one.1 = 1; rfl
@[simp] theorem FrInfty.coe_mul {n : ℕ} (g h : FrInfty n) :
    ((g * h : FrInfty n) : AfrInfty n) = g.1 * h.1 := by
  change ((instGroupFrInfty n).mul g h).1 = g.1 * h.1; rfl
@[simp] theorem inv_eq_starCircInfty {n : ℕ} (g : FrInfty n) :
    ((g⁻¹ : FrInfty n) : AfrInfty n) = starCircInfty g.1 := by
  change ((instGroupFrInfty n).inv g).1 = starCircInfty g.1; rfl

instance instIsTopologicalGroupFrInfty (n : ℕ) : IsTopologicalGroup (FrInfty n) where
  continuous_mul := Continuous.subtype_mk
    ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)) _
  continuous_inv := by
    have hinv : (fun a : FrInfty n ↦ a⁻¹) = fun a ↦ ⟨starCircInfty a.1, mem_FrInftySet.mpr (by
        rw [val_starCircInfty]; exact starCirc_mem_FrCompleteSet (mem_FrInftySet.mp a.2))⟩ :=
      funext fun a ↦ Subtype.ext (inv_eq_starCircInfty a)
    rw [hinv]
    exact Continuous.subtype_mk ((continuous_starCircInfty n).comp continuous_subtype_val) _

/-- Canonical continuous group isomorphism $\mathrm{Fr}_n^\xi \simeq \mathrm{Fr}_n^\eta$ for any
$\xi, \eta > 0$ (`main.tex:977`). -/
def FrXi.iso {n : ℕ} {ξ η : ℝ} (hξ : 0 < ξ) (hη : 0 < η) : FrXi n ξ hξ ≃ₜ* FrXi n η hη where
  toFun g := ⟨dilationXiIso hξ hη g.1, mem_FrXiSet.mpr (by
    rw [val_dilationXiIso]; exact dilation_mem_FrCompleteSet (ξ / η) (mem_FrXiSet.mp g.2))⟩
  invFun g := ⟨(dilationXiIso hξ hη).symm g.1, mem_FrXiSet.mpr (by
    rw [val_dilationXiIso_symm]
    exact dilation_mem_FrCompleteSet (η / ξ) (mem_FrXiSet.mp g.2))⟩
  left_inv g := Subtype.ext ((dilationXiIso hξ hη).symm_apply_apply g.1)
  right_inv g := Subtype.ext ((dilationXiIso hξ hη).apply_symm_apply g.1)
  map_mul' g h := Subtype.ext (by
    change dilationXiIso hξ hη (g * h).1 = dilationXiIso hξ hη g.1 * dilationXiIso hξ hη h.1
    rw [FrXi.coe_mul, map_mul])
  continuous_toFun := Continuous.subtype_mk
    ((continuous_dilationXiIso hξ hη).comp continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk
    ((continuous_dilationXiIso_symm hξ hη).comp continuous_subtype_val) _

/-- Canonical continuous group homomorphism $\mathrm{Fr}_n^\infty \hookrightarrow
\mathrm{Fr}_n^\xi$. -/
def FrInfty.toFrXi {n : ℕ} (ξ : ℝ) (hξ : 0 < ξ) : FrInfty n →ₜ* FrXi n ξ hξ where
  toFun g := ⟨AfrInfty.toAfrXi ξ hξ g.1, mem_FrXiSet.mpr (by
    rw [AfrInfty.val_toAfrXi]; exact mem_FrInftySet.mp g.2)⟩
  map_one' := Subtype.ext (by
    change AfrInfty.toAfrXi ξ hξ (1 : FrInfty n).1 = (1 : FrXi n ξ hξ).1
    rw [FrInfty.coe_one, FrXi.coe_one, map_one])
  map_mul' g h := Subtype.ext (by
    change AfrInfty.toAfrXi ξ hξ (g * h).1 =
      AfrInfty.toAfrXi ξ hξ g.1 * AfrInfty.toAfrXi ξ hξ h.1
    rw [FrInfty.coe_mul, map_mul])
  continuous_toFun := Continuous.subtype_mk
    ((AfrInfty.continuous_toAfrXi ξ hξ).comp continuous_subtype_val) _

@[simp] theorem FrInfty.coe_toFrXi {n : ℕ} (ξ : ℝ) (hξ : 0 < ξ) (g : FrInfty n) :
    (FrInfty.toFrXi ξ hξ g : AfrXi n ξ hξ) = AfrInfty.toAfrXi ξ hξ g.1 := by rfl

/-! ### Proposition 2.3 and Proposition 2.4 -/

/-- Proposition 2.3 (`main.tex:981-1002`), Banach case: $\mathrm{Fr}_n^\xi \subset
\mathrm{Afr}_n^\xi$ is closed. -/
theorem isClosed_FrXiSet (n : ℕ) (ξ : ℝ) (hξ : 0 < ξ) : IsClosed (FrXiSet n ξ hξ) := by
  have heq : FrXiSet n ξ hξ = (AfrXi.toAfrComplete n ξ hξ) ⁻¹' FrCompleteSet n := by
    ext x; rw [mem_FrXiSet, Set.mem_preimage, AfrXi.toAfrComplete_apply]
  rw [heq]
  exact (isClosed_FrCompleteSet n).preimage (AfrXi.continuous_toAfrComplete n ξ hξ)

/-- Proposition 2.3 (`main.tex:981-1002`), Fréchet case: $\mathrm{Fr}_n^\infty \subset
\mathrm{Afr}_n^\infty$ is closed. -/
theorem isClosed_FrInftySet (n : ℕ) : IsClosed (FrInftySet n) := by
  have heq : FrInftySet n = (AfrInfty.toAfrComplete n) ⁻¹' FrCompleteSet n := by
    ext x; rw [mem_FrInftySet, Set.mem_preimage, AfrInfty.toAfrComplete_apply]
  rw [heq]
  exact (isClosed_FrCompleteSet n).preimage (AfrInfty.continuous_toAfrComplete n)

/-- Proposition 2.3 (`main.tex:984`): $\mathrm{Fr}_n^\xi$ is a Polish group. -/
instance instPolishSpaceFrXi (n : ℕ) (ξ : ℝ) (hξ : 0 < ξ) : PolishSpace (FrXi n ξ hξ) :=
  (isClosed_FrXiSet n ξ hξ).polishSpace

/-- Proposition 2.3 (`main.tex:984`): $\mathrm{Fr}_n^\infty$ is a Polish group. -/
instance instPolishSpaceFrInfty (n : ℕ) : PolishSpace (FrInfty n) :=
  (isClosed_FrInftySet n).polishSpace

/-- Proposition 2.4 (`main.tex:1006-1022`), Banach case: $\mathrm{Fr}_n^\xi$ is contractible. -/
instance instContractibleSpaceFrXi (n : ℕ) (ξ : ℝ) (hξ : 0 < ξ) :
    ContractibleSpace (FrXi n ξ hξ) := by
  rw [contractible_iff_id_nullhomotopic]
  let rev : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 :=
    fun t ↦ ⟨1 - t.1, by linarith [t.2.1, t.2.2], by linarith [t.2.1]⟩
  have hrev : Continuous rev :=
    Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _
  refine ⟨1, ⟨⟨fun p ↦ ⟨dilationXi (1 - p.1.1)
      (abs_le.mpr ⟨by linarith [p.1.2.1, p.1.2.2], by linarith [p.1.2.1]⟩) p.2.1,
      mem_FrXiSet.mpr (by
        rw [val_dilationXi]
        exact dilation_mem_FrCompleteSet (1 - p.1.1) (mem_FrXiSet.mp p.2.2))⟩,
    Continuous.subtype_mk
      ((continuous_dilationXi_Icc n ξ hξ).comp
        ((hrev.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))) _⟩,
    fun g ↦ Subtype.ext (AfrXi.ext <| by
      change (dilationXi (1 - (0 : ℝ)) _ g.1).val = g.1.val
      rw [val_dilationXi, sub_zero, dilation_one_param]),
    fun g ↦ Subtype.ext (AfrXi.ext <| by
      change (dilationXi (1 - (1 : ℝ)) _ g.1).val = (1 : FrXi n ξ hξ).1.val
      rw [val_dilationXi, sub_self, FrXi.coe_one, AfrXi.val_one]
      ext α
      rw [coeff_dilation, coeff_one_eq_ite]
      split_ifs with hα
      · subst hα; simp [coeff_one_of_mem_FrCompleteSet (mem_FrXiSet.mp g.2)]
      · simp [wordLength_eq_zero.not.mpr hα])⟩⟩

/-- Proposition 2.4 (`main.tex:1006-1022`), Fréchet case: $\mathrm{Fr}_n^\infty$ is
contractible. -/
instance instContractibleSpaceFrInfty (n : ℕ) : ContractibleSpace (FrInfty n) := by
  rw [contractible_iff_id_nullhomotopic]
  let rev : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 :=
    fun t ↦ ⟨1 - t.1, by linarith [t.2.1, t.2.2], by linarith [t.2.1]⟩
  have hrev : Continuous rev :=
    Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _
  refine ⟨1, ⟨⟨fun p ↦ ⟨dilationInfty (1 - p.1.1) p.2.1,
      mem_FrInftySet.mpr (by
        rw [val_dilationInfty]
        exact dilation_mem_FrCompleteSet (1 - p.1.1) (mem_FrInftySet.mp p.2.2))⟩,
    Continuous.subtype_mk
      ((continuous_dilationInfty_Icc n).comp
        ((hrev.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))) _⟩,
    fun g ↦ Subtype.ext (AfrInfty.ext <| by
      change (dilationInfty (1 - (0 : ℝ)) g.1).val = g.1.val
      rw [val_dilationInfty, sub_zero, dilation_one_param]),
    fun g ↦ Subtype.ext (AfrInfty.ext <| by
      change (dilationInfty (1 - (1 : ℝ)) g.1).val = (1 : FrInfty n).1.val
      rw [val_dilationInfty, sub_self, FrInfty.coe_one, AfrInfty.val_one]
      ext α
      rw [coeff_dilation, coeff_one_eq_ite]
      split_ifs with hα
      · subst hα; simp [coeff_one_of_mem_FrCompleteSet (mem_FrInftySet.mp g.2)]
      · simp [wordLength_eq_zero.not.mpr hα])⟩⟩

/-- Proposition 2.4 (`main.tex:1008`): $\mathrm{Fr}_n^\xi$ is path-connected, connected, and
simply connected. -/
theorem simplyConnectedSpace_FrXi (n : ℕ) (ξ : ℝ) (hξ : 0 < ξ) :
    PathConnectedSpace (FrXi n ξ hξ) ∧ ConnectedSpace (FrXi n ξ hξ) ∧
      SimplyConnectedSpace (FrXi n ξ hξ) :=
  ⟨inferInstance, inferInstance, SimplyConnectedSpace.ofContractible (FrXi n ξ hξ)⟩

/-- Proposition 2.4 (`main.tex:1008`): $\mathrm{Fr}_n^\infty$ is path-connected, connected, and
simply connected. -/
theorem simplyConnectedSpace_FrInfty (n : ℕ) :
    PathConnectedSpace (FrInfty n) ∧ ConnectedSpace (FrInfty n) ∧
      SimplyConnectedSpace (FrInfty n) :=
  ⟨inferInstance, inferInstance, SimplyConnectedSpace.ofContractible (FrInfty n)⟩

/-! ### Exponential, logarithm, and Corollary 2.5 (`cor:generated`) -/

private theorem norm_pow_le_max_one {A : Type*} [NormedRing A] (x : A) (m : ℕ) :
    ‖x ^ m‖ ≤ max 1 ‖(1 : A)‖ * ‖x‖ ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc ‖x ^ (m + 1)‖ = ‖x ^ m * x‖ := by rw [pow_succ]
      _ ≤ ‖x ^ m‖ * ‖x‖ := norm_mul_le _ _
      _ ≤ (max 1 ‖(1 : A)‖ * ‖x‖ ^ m) * ‖x‖ :=
          mul_le_mul_of_nonneg_right ih (norm_nonneg x)
      _ = max 1 ‖(1 : A)‖ * ‖x‖ ^ (m + 1) := by rw [pow_succ]; ring

private theorem summable_exp_series {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (x : A) :
    Summable fun m : ℕ ↦ (m.factorial : ℝ)⁻¹ • x ^ m := by
  refine Summable.of_norm_bounded
    ((Real.summable_pow_div_factorial ‖x‖).mul_left (max 1 ‖(1 : A)‖)) fun m ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast]
  calc (m.factorial : ℝ)⁻¹ * ‖x ^ m‖
      ≤ (m.factorial : ℝ)⁻¹ * (max 1 ‖(1 : A)‖ * ‖x‖ ^ m) :=
        mul_le_mul_of_nonneg_left (norm_pow_le_max_one x m) (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = max 1 ‖(1 : A)‖ * (‖x‖ ^ m / (m.factorial : ℝ)) := by ring

private theorem seriesExp_mem_FrCompleteSet {n : ℕ} {x : AfrComplete n}
    (hx : x ∈ frComplete n) : seriesExp x ∈ FrCompleteSet n := by
  rw [mem_FrCompleteSet_iff_coeff_one_and_coproduct]
  exact ⟨coeff_one_seriesExp x,
    coproductComplete_seriesExp_of_primitive (frComplete_le_AfrCompletePos hx)
      (mem_frComplete_iff_coproduct.mp hx)⟩

/-- Agreement of the Banach exponential `NormedSpace.exp` on $\mathrm{Afr}_n^\xi$ with the
formal series exponential `seriesExp` on ${}^+\overline{\mathrm{Afr}}_n$. -/
theorem val_exp_eq_seriesExp {n : ℕ} {ξ : ℝ} {hξ : 0 < ξ} {x : AfrXi n ξ hξ}
    (hx : x.val ∈ AfrCompletePos n) :
    (NormedSpace.exp x).val = seriesExp x.val := by
  have h1 : HasSum (fun m : ℕ ↦ (m.factorial : ℝ)⁻¹ • x ^ m) (NormedSpace.exp x) := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
    exact (summable_exp_series x).hasSum
  have h2 := h1.map (AfrXi.toAfrComplete n ξ hξ).toAddMonoidHom
    (AfrXi.continuous_toAfrComplete n ξ hξ)
  have h2' : HasSum (fun m : ℕ ↦ (m.factorial : ℝ)⁻¹ • x.val ^ m) (NormedSpace.exp x).val := by
    simpa [Function.comp_def] using h2
  exact h2'.unique (hasSum_seriesExp hx)

/-- The exponential map $\exp : \mathfrak{fr}_n^\xi \to \mathrm{Fr}_n^\xi$ (`main.tex:1034`). -/
def expXi (n : ℕ) (ξ : ℝ) (hξ : 0 < ξ) (z : frXi n ξ hξ) : FrXi n ξ hξ :=
  ⟨NormedSpace.exp z.1, mem_FrXiSet.mpr (by
    rw [val_exp_eq_seriesExp (frComplete_le_AfrCompletePos (mem_frXi_iff.mp z.2))]
    exact seriesExp_mem_FrCompleteSet (mem_frXi_iff.mp z.2))⟩

@[simp] theorem val_expXi {n : ℕ} {ξ : ℝ} {hξ : 0 < ξ} (z : frXi n ξ hξ) :
    (expXi n ξ hξ z).1 = NormedSpace.exp z.1 := by rfl

@[continuity, fun_prop]
theorem continuous_expXi (n : ℕ) (ξ : ℝ) (hξ : 0 < ξ) : Continuous (expXi n ξ hξ) := by
  have hexp : Continuous (NormedSpace.exp : AfrXi n ξ hξ → AfrXi n ξ hξ) :=
    continuous_iff_continuousAt.mpr fun x ↦ (NormedSpace.exp_analytic (𝕂 := ℝ) x).continuousAt
  exact Continuous.subtype_mk (hexp.comp continuous_subtype_val) _

/-- The exponential map $\exp : \mathfrak{fr}_n^\infty \to \mathrm{Fr}_n^\infty$
(`main.tex:1035`). -/
def expInfty (n : ℕ) (z : frInfty n) : FrInfty n :=
  ⟨⟨seriesExp z.1.val, fun {ξ} hξ ↦ by
      rw [← AfrInfty.val_toAfrXi ξ hξ z.1,
        ← val_exp_eq_seriesExp (by
          rw [AfrInfty.val_toAfrXi]
          exact frComplete_le_AfrCompletePos (mem_frInfty_iff.mp z.2)) (hξ := hξ)]
      exact (NormedSpace.exp (AfrInfty.toAfrXi ξ hξ z.1)).summable⟩,
    mem_FrInftySet.mpr (seriesExp_mem_FrCompleteSet (mem_frInfty_iff.mp z.2))⟩

@[simp] theorem val_val_expInfty {n : ℕ} (z : frInfty n) :
    (expInfty n z).1.val = seriesExp z.1.val := by rfl

@[continuity, fun_prop]
theorem continuous_expInfty (n : ℕ) : Continuous (expInfty n) := by
  refine Continuous.subtype_mk ?_ _
  rw [AfrInfty.continuous_iff_forall_toSeq]; intro k
  let ξ : ℝ := (k : ℝ) + 1
  have hξ : 0 < ξ := by positivity
  have heq : (fun z : frInfty n ↦ AfrInfty.toAfrXi ξ hξ (expInfty n z).1) =
      fun z ↦ (expXi n ξ hξ
        ⟨AfrInfty.toAfrXi ξ hξ z.1, by
          rw [mem_frXi_iff, AfrInfty.val_toAfrXi]; exact mem_frInfty_iff.mp z.2⟩).1 := by
    funext z; apply AfrXi.ext
    rw [AfrInfty.val_toAfrXi, val_val_expInfty, val_expXi,
      val_exp_eq_seriesExp (by
        rw [AfrInfty.val_toAfrXi]
        exact frComplete_le_AfrCompletePos (mem_frInfty_iff.mp z.2)),
      AfrInfty.val_toAfrXi]
  change Continuous (fun z : frInfty n ↦ AfrInfty.toAfrXi ξ hξ (expInfty n z).1)
  rw [heq]
  exact continuous_subtype_val.comp ((continuous_expXi n ξ hξ).comp
    (Continuous.subtype_mk ((AfrInfty.continuous_toAfrXi ξ hξ).comp continuous_subtype_val) _))

/-- Naturality of `NormedSpace.exp` under continuous $\mathbb{R}$-algebra homomorphisms into
complete normed algebras. -/
theorem map_exp_of_continuous_algHom {A B : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
    {Φ : A →ₐ[ℝ] B} (hΦ : Continuous Φ) (x : A) :
    Φ (NormedSpace.exp x) = NormedSpace.exp (Φ x) := by
  have h1 : HasSum (fun m : ℕ ↦ (m.factorial : ℝ)⁻¹ • x ^ m) (NormedSpace.exp x) := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
    exact (summable_exp_series x).hasSum
  have h2 : HasSum (fun m : ℕ ↦ (m.factorial : ℝ)⁻¹ • Φ x ^ m) (NormedSpace.exp (Φ x)) := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
    exact (summable_exp_series (Φ x)).hasSum
  have h3 := h1.map Φ.toAddMonoidHom hΦ
  have h3' : HasSum (fun m : ℕ ↦ (m.factorial : ℝ)⁻¹ • Φ x ^ m) (Φ (NormedSpace.exp x)) := by
    simpa [Function.comp_def] using h3
  exact h3'.unique h2

theorem evalBanachXi_expXi {n : ℕ} {ξ : ℝ} {hξ : 0 < ξ} {B : Type*} [NormedRing B]
    [NormedAlgebra ℝ B] [CompleteSpace B] (b : Fin n → B) (hb : ∀ j, ‖b j‖ ≤ ξ)
    (z : frXi n ξ hξ) :
    evalBanachXi b hb (expXi n ξ hξ z).1 = NormedSpace.exp (evalBanachXi b hb z.1) :=
  map_exp_of_continuous_algHom (continuous_evalBanachXi b hb) z.1

theorem evalBanachInfty_expInfty {n : ℕ} {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    [CompleteSpace B] (b : Fin n → B) (z : frInfty n) :
    evalBanachInfty b (expInfty n z).1 = NormedSpace.exp (evalBanachInfty b z.1) := by
  let ξ : ℝ := (∑ j : Fin n, ‖b j‖) + 1
  have hξ : 0 < ξ := by positivity
  have hb : ∀ j : Fin n, ‖b j‖ ≤ ξ := fun j ↦
    le_add_of_le_of_nonneg
      (Finset.single_le_sum (fun i _ ↦ norm_nonneg (b i)) (Finset.mem_univ j)) zero_le_one
  have hfac : evalBanachInfty b =
      (evalBanachXi (hξ := hξ) b hb).comp (AfrInfty.toAfrXi ξ hξ) := by
    symm
    apply evalBanachInfty_unique
    · exact (continuous_evalBanachXi b hb).comp (AfrInfty.continuous_toAfrXi ξ hξ)
    · intro j
      have hgen : AfrInfty.toAfrXi ξ hξ (omegaInfty n j) = omegaXi n ξ hξ j :=
        AfrXi.ext (by simp)
      simp only [AlgHom.comp_apply, hgen, evalBanachXi_omegaXi]
  rw [hfac, AlgHom.comp_apply, AlgHom.comp_apply]
  have hexp : AfrInfty.toAfrXi ξ hξ (expInfty n z).1 =
      NormedSpace.exp (AfrInfty.toAfrXi ξ hξ z.1) := by
    apply AfrXi.ext
    rw [AfrInfty.val_toAfrXi, val_val_expInfty,
      val_exp_eq_seriesExp (by
        rw [AfrInfty.val_toAfrXi]
        exact frComplete_le_AfrCompletePos (mem_frInfty_iff.mp z.2)),
      AfrInfty.val_toAfrXi]
  rw [hexp, map_exp_of_continuous_algHom (continuous_evalBanachXi b hb)]

/-- Convergent logarithm $\ln(1 + y) = \sum_{m=0}^\infty \frac{(-1)^m}{m+1} y^{m+1}$ on the open
unit ball $\|y\|_\xi < 1$ of ${}^+\mathrm{Afr}_n^\xi$ (`main.tex:1043-1045`). -/
def logAfrXi {n : ℕ} {ξ : ℝ} {hξ : 0 < ξ} (y : AfrXi n ξ hξ) (_hy : ‖y‖ < 1) : AfrXi n ξ hξ :=
  ∑' m : ℕ, ((-1 : ℝ) ^ m / (m + 1 : ℝ)) • y ^ (m + 1)

private theorem summable_logAfrXi {n : ℕ} {ξ : ℝ} {hξ : 0 < ξ} {y : AfrXi n ξ hξ} (hy : ‖y‖ < 1) :
    Summable fun m : ℕ ↦ ((-1 : ℝ) ^ m / (m + 1 : ℝ)) • y ^ (m + 1) := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg y) hy).mul_left ‖y‖)
    fun m ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1), one_div]
  calc ((m : ℝ) + 1)⁻¹ * ‖y ^ (m + 1)‖
      ≤ 1 * ‖y‖ ^ (m + 1) := by
        refine mul_le_mul ?_ (norm_pow_le y (m + 1)) (norm_nonneg _) zero_le_one
        exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
    _ = ‖y‖ * ‖y‖ ^ m := by rw [one_mul, pow_succ']

theorem val_logAfrXi {n : ℕ} {ξ : ℝ} {hξ : 0 < ξ} {y : AfrXi n ξ hξ}
    (hy0 : y.val ∈ AfrCompletePos n) (hy : ‖y‖ < 1) :
    (logAfrXi y hy).val = seriesLog (1 + y.val) := by
  have h1 := ((summable_logAfrXi hy).hasSum).map (AfrXi.toAfrComplete n ξ hξ).toAddMonoidHom
    (AfrXi.continuous_toAfrComplete n ξ hξ)
  have h1' : HasSum (fun m : ℕ ↦ ((-1 : ℝ) ^ m / ((m + 1 : ℕ) : ℝ)) • y.val ^ (m + 1))
      (logAfrXi y hy).val := by
    convert h1 using 1
    · funext m; simp [AfrXi.toAfrComplete_apply]
    · simp [logAfrXi, AfrXi.toAfrComplete_apply]
  exact h1'.unique (hasSum_seriesLog_one_add hy0)

/-- Local inverse logarithm $\ln : \{g \in \mathrm{Fr}_n^\xi : \|g - 1\|_\xi < 1\} \to
\mathfrak{fr}_n^\xi$ (`main.tex:1047-1050`). -/
def logXi {n : ℕ} {ξ : ℝ} {hξ : 0 < ξ} (g : FrXi n ξ hξ) (hg : ‖g.1 - 1‖ < 1) :
    frXi n ξ hξ :=
  ⟨logAfrXi (g.1 - 1) hg, by
    have hy0 : (g.1 - 1).val ∈ AfrCompletePos n := by
      rw [mem_AfrCompletePos, AfrXi.val_sub, coeff_sub, AfrXi.val_one, coeff_one_one,
        coeff_one_of_mem_FrCompleteSet g.2, sub_self]
    rw [mem_frXi_iff, val_logAfrXi hy0 hg]
    have h1g : 1 + (g.1 - 1).val = g.1.val := by simp
    rw [h1g, mem_frComplete_iff_coproduct]
    have hgl := (mem_FrCompleteSet_iff_coeff_one_and_coproduct.mp g.2).2
    exact coproductComplete_seriesLog_of_grouplike (coeff_one_of_mem_FrCompleteSet g.2) hgl⟩

theorem expXi_logXi {n : ℕ} {ξ : ℝ} {hξ : 0 < ξ} (g : FrXi n ξ hξ) (hg : ‖g.1 - 1‖ < 1) :
    expXi n ξ hξ (logXi g hg) = g := by
  have hy0 : (g.1 - 1).val ∈ AfrCompletePos n := by
    rw [mem_AfrCompletePos, AfrXi.val_sub, coeff_sub, AfrXi.val_one, coeff_one_one,
      coeff_one_of_mem_FrCompleteSet g.2, sub_self]
  apply Subtype.ext; apply AfrXi.ext
  rw [val_expXi,
    val_exp_eq_seriesExp (frComplete_le_AfrCompletePos (mem_frXi_iff.mp (logXi g hg).2))]
  change seriesExp (logAfrXi (g.1 - 1) hg).val = g.1.val
  rw [val_logAfrXi hy0 hg]
  have h1g : 1 + (g.1 - 1).val = g.1.val := by simp
  rw [h1g, seriesExp_seriesLog (coeff_one_of_mem_FrCompleteSet g.2)]

theorem logXi_expXi {n : ℕ} {ξ : ℝ} {hξ : 0 < ξ} (z : frXi n ξ hξ)
    (hz : ‖(expXi n ξ hξ z).1 - 1‖ < 1) :
    logXi (expXi n ξ hξ z) hz = z := by
  apply Subtype.ext; apply AfrXi.ext
  have hy0 : ((expXi n ξ hξ z).1 - 1).val ∈ AfrCompletePos n := by
    rw [mem_AfrCompletePos, AfrXi.val_sub, coeff_sub, AfrXi.val_one, coeff_one_one,
      coeff_one_of_mem_FrCompleteSet (expXi n ξ hξ z).2, sub_self]
  change (logAfrXi ((expXi n ξ hξ z).1 - 1) hz).val = z.1.val
  rw [val_logAfrXi hy0 hz]
  have h1g : 1 + ((expXi n ξ hξ z).1 - 1).val = seriesExp z.1.val := by
    simp [val_expXi, val_exp_eq_seriesExp (frComplete_le_AfrCompletePos (mem_frXi_iff.mp z.2))]
  rw [h1g, seriesLog_seriesExp (frComplete_le_AfrCompletePos (mem_frXi_iff.mp z.2))]

theorem ball_subset_range_expXi (n : ℕ) (ξ : ℝ) (hξ : 0 < ξ) :
    Metric.ball (1 : FrXi n ξ hξ) 1 ⊆ Set.range (expXi n ξ hξ) := by
  intro g hg
  rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, FrXi.coe_one] at hg
  exact ⟨logXi g hg, expXi_logXi g hg⟩

/-- Corollary 2.5 (`cor:generated`, `main.tex:1051-1060`): the Banach–Lie group $\mathrm{Fr}_n^\xi$
is generated by $\exp(\mathfrak{fr}_n^\xi)$ (specifically, the subgroup generated by the image
equals $\mathrm{Fr}_n^\xi$). -/
theorem subgroup_closure_range_expXi_eq_top (n : ℕ) (ξ : ℝ) (hξ : 0 < ξ) :
    Subgroup.closure (Set.range (expXi n ξ hξ)) = ⊤ := by
  let H : Subgroup (FrXi n ξ hξ) := Subgroup.closure (Set.range (expXi n ξ hξ))
  have hnhds : (H : Set (FrXi n ξ hξ)) ∈ 𝓝 (1 : FrXi n ξ hξ) :=
    Filter.mem_of_superset (Metric.ball_mem_nhds (1 : FrXi n ξ hξ) zero_lt_one)
      ((ball_subset_range_expXi n ξ hξ).trans Subgroup.subset_closure)
  have hopen : IsOpen (H : Set (FrXi n ξ hξ)) := Subgroup.isOpen_of_mem_nhds H hnhds
  have hclopen : IsClopen (H : Set (FrXi n ξ hξ)) := ⟨Subgroup.isClosed_of_isOpen H hopen, hopen⟩
  have huniv : (H : Set (FrXi n ξ hξ)) = Set.univ :=
    (isClopen_iff.mp hclopen).resolve_left (Set.nonempty_iff_ne_empty.mp ⟨1, H.one_mem⟩)
  ext g
  refine ⟨fun _ ↦ Subgroup.mem_top g, fun _ ↦ ?_⟩
  have hmem : (g : FrXi n ξ hξ) ∈ (H : Set (FrXi n ξ hξ)) := huniv ▸ Set.mem_univ g
  exact hmem

/-! ### Observation 2.6 (`main.tex:1082-1118`) and the $n = 1$ counterexample -/

private theorem exp_sq_eq_zero {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    {X : B} (hX2 : X ^ 2 = 0) : NormedSpace.exp X = 1 + X := by
  have hpow : ∀ m : ℕ, 2 ≤ m → X ^ m = 0 := by
    intro m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [add_comm, pow_add, hX2, mul_zero]
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  dsimp only
  rw [tsum_eq_sum (s := Finset.range 2) (fun m hm ↦ by
    rw [Finset.mem_range, not_lt] at hm; simp [hpow m hm])]
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp

private theorem trace_exp_traceless_two_by_two (A : Matrix (Fin 2) (Fin 2) ℝ)
    (htr : Matrix.trace A = 0) : -2 ≤ Matrix.trace (NormedSpace.exp A) := by
  have h11 : A 1 1 = -A 0 0 := by
    have : A 0 0 + A 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using htr
    linarith
  let c : ℝ := A 0 0 ^ 2 + A 0 1 * A 1 0
  have hA2 : A ^ 2 = c • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [c, sq, Matrix.mul_apply, Fin.sum_univ_two, h11] <;> ring
  have hsum : HasSum (fun m : ℕ ↦ Matrix.trace ((m.factorial : ℝ)⁻¹ • A ^ m))
      (Matrix.trace (NormedSpace.exp A)) := by
    have hexp : HasSum (fun m : ℕ ↦ (m.factorial : ℝ)⁻¹ • A ^ m) (NormedSpace.exp A) := by
      rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
      exact (summable_exp_series A).hasSum
    exact hexp.map (Matrix.traceLinearMap (Fin 2) ℝ ℝ).toAddMonoidHom
      (Matrix.traceLinearMap (Fin 2) ℝ ℝ).continuous_of_finiteDimensional
  by_cases hc : 0 ≤ c
  · let θ : ℝ := Real.sqrt c
    have hθ2 : θ ^ 2 = c := Real.sq_sqrt hc
    have hpow_even : ∀ k : ℕ, A ^ (2 * k) = (θ ^ (2 * k)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.mul_succ, pow_add, ih, smul_mul_assoc, one_mul, hA2, smul_smul, ← hθ2, ← pow_add]
    have h0 : 0 ≤ Matrix.trace (NormedSpace.exp A) := by
      rw [← hsum.tsum_eq]
      refine tsum_nonneg fun m ↦ ?_
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [← two_mul, hpow_even k, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one,
          Fintype.card_fin]
        positivity
      · rw [pow_succ, hpow_even k, smul_mul_assoc, one_mul, Matrix.trace_smul,
          Matrix.trace_smul, htr]
        simp
    linarith
  · push Not at hc
    let θ : ℝ := Real.sqrt (-c)
    have hθ2 : -θ ^ 2 = c := by linarith [Real.sq_sqrt (by linarith : 0 ≤ -c)]
    have hpow_even : ∀ k : ℕ,
        A ^ (2 * k) = ((-1 : ℝ) ^ k * θ ^ (2 * k)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.mul_succ, pow_add, ih, smul_mul_assoc, one_mul, hA2, smul_smul]
        congr 1
        calc (-1 : ℝ) ^ k * θ ^ (2 * k) * c
            = (-1 : ℝ) ^ k * θ ^ (2 * k) * (-θ ^ 2) := by rw [hθ2]
          _ = (-1 : ℝ) ^ (k + 1) * θ ^ (2 * (k + 1)) := by
              rw [pow_succ, pow_add]; ring
    have heven : HasSum (fun k : ℕ ↦ Matrix.trace (((2 * k).factorial : ℝ)⁻¹ • A ^ (2 * k)))
        (2 * Real.cos θ) := by
      have heven_eq : (fun k : ℕ ↦ Matrix.trace (((2 * k).factorial : ℝ)⁻¹ • A ^ (2 * k))) =
          fun k : ℕ ↦ 2 * ((-1 : ℝ) ^ k * θ ^ (2 * k) / ((2 * k).factorial : ℝ)) := by
        funext k
        rw [hpow_even k, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
        simp only [Nat.cast_ofNat, smul_eq_mul, div_eq_inv_mul]
        ring
      exact Eq.subst (motive := fun f ↦ HasSum f (2 * Real.cos θ)) heven_eq.symm
        ((Real.hasSum_cos θ).mul_left 2)
    have hodd : HasSum (fun k : ℕ ↦ Matrix.trace (((2 * k + 1).factorial : ℝ)⁻¹ • A ^ (2 * k + 1)))
        0 := by
      have hzero : ∀ k : ℕ,
          Matrix.trace (((2 * k + 1).factorial : ℝ)⁻¹ • A ^ (2 * k + 1)) = 0 := by
        intro k
        rw [pow_succ, hpow_even k, smul_mul_assoc, one_mul, Matrix.trace_smul, Matrix.trace_smul,
          htr]
        simp
      simp_rw [hzero]; exact hasSum_zero
    have htr_eq : Matrix.trace (NormedSpace.exp A) = 2 * Real.cos θ := by
      have htot := HasSum.even_add_odd
        (f := fun m : ℕ ↦ Matrix.trace ((m.factorial : ℝ)⁻¹ • A ^ m)) heven hodd
      rw [add_zero] at htot
      exact hsum.unique htot
    linarith [Real.neg_one_le_cos θ]

private theorem trace_evalBanachInfty_eq_zero {n : ℕ}
    (B : Fin n → Matrix (Fin 2) (Fin 2) ℝ) (hB : ∀ j, Matrix.trace (B j) = 0)
    (z : frInfty n) :
    Matrix.trace (evalBanachInfty B z.1) = 0 := by
  have hfr : ∀ u : frLie n, Matrix.trace (evalBanachInfty B (afrToInfty n (frToAfr n u))) = 0 := by
    refine frLie_induction (fun w ↦ ?_) (by simp)
      (fun y w hy hw ↦ by simp [map_add, hy, hw])
      (fun r y hy ↦ by simp [map_smul, hy])
    induction w with
    | ih1 a => simp [hB a]
    | ih2 u v hu hv =>
      simp only [TauCeti.FreeLieAlgebra.word_mul, frToAfr_lie, map_sub, map_mul]
      rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
  have hsum := ((hasSum_homogPartInfty z.1).map (evalBanachInfty B).toAddMonoidHom
    (continuous_evalBanachInfty B)).map (Matrix.traceLinearMap (Fin 2) ℝ ℝ).toAddMonoidHom
    (Matrix.traceLinearMap (Fin 2) ℝ ℝ).continuous_of_finiteDimensional
  have hzero : ∀ j : ℕ, (Matrix.traceLinearMap (Fin 2) ℝ ℝ).toAddMonoidHom
      ((evalBanachInfty B).toAddMonoidHom (homogPartInfty j z.1)) = 0 := by
    intro j
    obtain ⟨u, hj⟩ := exists_homogPart_frLie_of_mem_frComplete (mem_frInfty_iff.mp z.2) j
    have heq : homogPartInfty j z.1 = afrToInfty n (frToAfr n u) := by
      apply AfrInfty.ext
      rw [val_homogPartInfty, val_afrToInfty, hj]
    rw [heq]; exact hfr u
  dsimp only [Function.comp_def] at hsum
  simp_rw [hzero] at hsum
  exact hsum.unique hasSum_zero

/-- Observation 2.6 (`main.tex:1082-1118`): for $n \ge 2$, the image of the exponential map
$\exp : \mathfrak{fr}_n^\infty \to \mathrm{Fr}_n^\infty$ does not contain a neighborhood of the
identity. -/
theorem observation_2_6 {n : ℕ} (hn : 2 ≤ n) :
    ¬ Set.range (expInfty n) ∈ 𝓝 (1 : FrInfty n) := by
  intro hnhds
  let j₀ : Fin n := ⟨0, by omega⟩
  let j₁ : Fin n := ⟨1, by omega⟩
  let x₀ : frInfty n := ⟨omegaInfty n j₀, by
    rw [mem_frInfty_iff, val_omegaInfty]; exact omega_mem_frComplete n j₀⟩
  let x₁ : frInfty n := ⟨omegaInfty n j₁, by
    rw [mem_frInfty_iff, val_omegaInfty]; exact omega_mem_frComplete n j₁⟩
  let μ : ℝ → FrInfty n := fun t ↦ expInfty n (t • x₀) * expInfty n (t • x₁)
  have hcont : Continuous μ :=
    ((continuous_expInfty n).comp (continuous_id.smul continuous_const)).mul
      ((continuous_expInfty n).comp (continuous_id.smul continuous_const))
  have hμ0 : μ 0 = 1 := by
    apply Subtype.ext; apply AfrInfty.ext
    simp [μ, seriesExp_zero]
  have hpre : μ ⁻¹' Set.range (expInfty n) ∈ 𝓝 (0 : ℝ) := by
    rw [← hμ0] at hnhds
    exact hcont.continuousAt hnhds
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hpre
  let t : ℝ := δ / 2
  have ht_pos : 0 < t := half_pos hδ
  have ht_mem : t ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]; dsimp [t]; linarith
  obtain ⟨z, hz⟩ := hball ht_mem
  let B₀ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 3 / t; 0, 0]
  let B₁ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; -3 / t, 0]
  let B : Fin n → Matrix (Fin 2) (Fin 2) ℝ :=
    fun j ↦ if j.1 = 0 then B₀ else if j.1 = 1 then B₁ else 0
  have hBtr : ∀ j : Fin n, Matrix.trace (B j) = 0 := by
    intro j; dsimp [B, B₀, B₁]; split_ifs <;> simp [Matrix.trace, Fin.sum_univ_two]
  have hBj₀ : B j₀ = B₀ := by simp [B, j₀]
  have hBj₁ : B j₁ = B₁ := by simp [B, j₁]
  have hΦ_mu : Matrix.trace (evalBanachInfty B (μ t).1) = -7 := by
    simp only [μ, FrInfty.coe_mul, map_mul, evalBanachInfty_expInfty]
    have hx₀ : evalBanachInfty B (t • x₀).1 = !![(0 : ℝ), 3; 0, 0] := by
      change evalBanachInfty B (t • omegaInfty n j₀) = _
      rw [map_smul, evalBanachInfty_omegaInfty, hBj₀]
      ext i j; fin_cases i <;> fin_cases j <;> simp [B₀, mul_div_cancel₀ _ ht_pos.ne']
    have hx₁ : evalBanachInfty B (t • x₁).1 = !![(0 : ℝ), 0; -3, 0] := by
      change evalBanachInfty B (t • omegaInfty n j₁) = _
      rw [map_smul, evalBanachInfty_omegaInfty, hBj₁]
      ext i j; fin_cases i <;> fin_cases j <;> simp [B₁, mul_div_cancel₀ _ ht_pos.ne']
    have hsq₀ : (!![(0 : ℝ), 3; 0, 0]) ^ 2 = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two]
    have hsq₁ : (!![(0 : ℝ), 0; -3, 0]) ^ 2 = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hx₀, hx₁, exp_sq_eq_zero hsq₀, exp_sq_eq_zero hsq₁]
    have hprod : (1 + !![(0 : ℝ), 3; 0, 0]) * (1 + !![(0 : ℝ), 0; -3, 0]) =
        !![(-8 : ℝ), 3; -3, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    rw [hprod]
    simp [Matrix.trace, Fin.sum_univ_two]; norm_num
  have hΦ_z : -2 ≤ Matrix.trace (evalBanachInfty B (expInfty n z).1) := by
    rw [evalBanachInfty_expInfty]
    exact trace_exp_traceless_two_by_two _ (trace_evalBanachInfty_eq_zero B hBtr z)
  rw [← hz] at hΦ_mu
  linarith

/-- Source erratum witness for Observation 2.6 (`arXiv:2411.11184`, `main.tex:1082-1118`):
when $n = 1$, $\mathrm{Afr}_1$ is commutative, $\mathfrak{fr}_1^\infty = \mathbb{R}\omega_0$, and
$\exp : \mathfrak{fr}_1^\infty \to \mathrm{Fr}_1^\infty$ is surjective, so its image is all of
$\mathrm{Fr}_1^\infty$ and therefore a neighborhood of the identity. -/
theorem observation_2_6_counterexample_one :
    Function.Surjective (expInfty 1) ∧ Set.range (expInfty 1) ∈ 𝓝 (1 : FrInfty 1) := by
  have hword1 : ∀ α : Word 1, α = (FreeMonoid.of (0 : Fin 1)) ^ wordLength α := by
    intro α; induction α using FreeMonoid.recOn with
    | ofList l => induction l with
      | nil => simp [FreeMonoid.ofList_nil, wordLength_one]
      | cons a l ih =>
        have ha : a = (0 : Fin 1) := Subsingleton.elim a 0
        subst ha
        have hcons : ({ toList := (0 : Fin 1) :: l } : Word 1) =
            FreeMonoid.of (0 : Fin 1) * { toList := l } := rfl
        rw [hcons, wordLength_mul, wordLength_of, pow_add, pow_one]
        exact congrArg (FreeMonoid.of (0 : Fin 1) * ·) ih
  have hfr1 : ∀ u : AfrComplete 1, u ∈ frComplete 1 →
      u = coeff (FreeMonoid.of (0 : Fin 1)) u • omega 1 0 := by
    intro u hu
    ext α
    by_cases hlen : wordLength α = 1
    · have hα : α = FreeMonoid.of (0 : Fin 1) := by
        rw [hword1 α, hlen, pow_one]
      subst hα; simp
    · have hne : α ≠ FreeMonoid.of (0 : Fin 1) := fun h ↦ hlen (by subst h; exact wordLength_of _)
      rw [coeff_smul, coeff_omega_of_ne hne, mul_zero]
      by_cases hlen0 : wordLength α = 0
      · have hα : α = 1 := wordLength_eq_zero.mp hlen0
        subst hα; exact mem_AfrCompletePos.mp (frComplete_le_AfrCompletePos hu)
      · let β : Word 1 := (FreeMonoid.of (0 : Fin 1)) ^ (wordLength α - 1)
        have hlenβ : wordLength β = wordLength α - 1 := by
          dsimp [β]; induction (wordLength α - 1) with
          | zero => simp [wordLength_one]
          | succ m ih => rw [pow_succ, wordLength_mul, wordLength_of, ih]
        have hprim2 := congrArg (tensorCoeff (FreeMonoid.of (0 : Fin 1)) β)
          (mem_frComplete_iff_coproduct.mp hu)
        rw [tensorCoeff_add, tensorCoeff_tmulComplete, tensorCoeff_tmulComplete,
          tensorCoeff_coproductComplete] at hprim2
        have hc1_β : coeff β 1 = 0 := coeff_one_of_ne (fun h ↦ by
          have := congrArg wordLength h; rw [hlenβ, wordLength_one] at this; omega)
        have hc1_o : coeff (FreeMonoid.of (0 : Fin 1)) (1 : AfrComplete 1) = 0 :=
          coeff_one_of_ne (fun h ↦ by
            have := congrArg wordLength h; rw [wordLength_of, wordLength_one] at this; omega)
        rw [hc1_β, hc1_o, mul_zero, zero_mul, add_zero] at hprim2
        have hsum2 : ∑ μ ∈ finiteWordsOfLength 1
              (wordLength (FreeMonoid.of (0 : Fin 1)) + wordLength β),
            coeff μ u * (Nat.card {I : Finset (Fin (wordLength μ)) //
              subword μ I = FreeMonoid.of (0 : Fin 1) ∧ subword μ Iᶜ = β} : ℝ) =
            coeff α u * (wordLength α : ℝ) := by
          rw [Finset.sum_eq_single α]
          · have hcard : Nat.card {I : Finset (Fin (wordLength α)) //
                subword α I = FreeMonoid.of (0 : Fin 1) ∧ subword α Iᶜ = β} = wordLength α := by
              rw [Nat.card_eq_fintype_card]
              refine (Fintype.card_eq.mpr ⟨({
                toFun := fun p ↦ (Finset.card_eq_one.mp
                  (by rw [← wordLength_subword α p.1, p.2.1, wordLength_of])).choose
                invFun := fun i ↦ ⟨{i}, ?_, ?_⟩
                left_inv := ?_
                right_inv := ?_ } :
                  {I : Finset (Fin (wordLength α)) //
                    subword α I = FreeMonoid.of (0 : Fin 1) ∧ subword α Iᶜ = β} ≃
                    Fin (wordLength α))⟩).trans (Fintype.card_fin (wordLength α))
              · rw [hword1 (subword α {i}), wordLength_subword, Finset.card_singleton, pow_one]
              · rw [hword1 (subword α {i}ᶜ), hword1 β, wordLength_subword, Finset.card_compl,
                  Fintype.card_fin, Finset.card_singleton, hlenβ]
              · rintro ⟨I, hI1, _⟩
                have h1 : I.card = 1 := by rw [← wordLength_subword α I, hI1, wordLength_of]
                apply Subtype.ext
                exact (Finset.card_eq_one.mp h1).choose_spec.symm
              · intro i
                have h1 : ({i} : Finset (Fin (wordLength α))).card = 1 := Finset.card_singleton i
                have hspec := (Finset.card_eq_one.mp h1).choose_spec
                rw [Finset.singleton_inj] at hspec
                exact hspec.symm
            rw [hcard]
          · intro μ hμ hne
            have hlenμ : wordLength μ = wordLength α := by
              have := mem_finiteWordsOfLength.mp hμ; rw [wordLength_of, hlenβ] at this; omega
            have hμα : μ = α := by rw [hword1 μ, hword1 α, hlenμ]
            exact (hne hμα).elim
          · intro hnot
            exact (hnot (mem_finiteWordsOfLength.mpr
              (by rw [wordLength_of, hlenβ]; omega))).elim
        rw [hsum2] at hprim2
        have hpos : (wordLength α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hlen0
        exact (mul_eq_zero.mp hprim2).resolve_right hpos
  have hsurj : Function.Surjective (expInfty 1) := by
    intro g
    let u : AfrComplete 1 := seriesLog g.1.val
    have hu : u ∈ frComplete 1 := mem_frComplete_iff_coproduct.mpr
      (coproductComplete_seriesLog_of_grouplike (coeff_one_of_mem_FrCompleteSet g.2)
        (mem_FrCompleteSet_iff_coeff_one_and_coproduct.mp g.2).2)
    have hgu : seriesExp u = g.1.val := seriesExp_seriesLog (coeff_one_of_mem_FrCompleteSet g.2)
    have hu1 := hfr1 u hu
    let c : ℝ := coeff (FreeMonoid.of (0 : Fin 1)) u
    let z : frInfty 1 := ⟨c • omegaInfty 1 0, by
      rw [mem_frInfty_iff, AfrInfty.val_smul, val_omegaInfty]
      exact (frComplete 1).smul_mem c (omega_mem_frComplete 1 0)⟩
    refine ⟨z, Subtype.ext (AfrInfty.ext ?_)⟩
    rw [val_val_expInfty, ← hgu, hu1]
    dsimp [z, c]
    rw [val_omegaInfty]
  exact ⟨hsurj, by rw [hsurj.range_eq]; exact Filter.univ_mem⟩

end Papers.arxiv_2411_11184
