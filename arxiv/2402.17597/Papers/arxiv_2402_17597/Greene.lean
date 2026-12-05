module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prairie Wentworth-Nice, "A duality for
   nonabelian group codes", arXiv:2402.17597, https://arxiv.org/abs/2402.17597. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.Representable
public import PaperLib.Combinatorics.Matroid.TuttePolynomial
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Papers.arxiv_2402_17597.Basic
public import Papers.arxiv_2402_17597.DualCode

import Mathlib.LinearAlgebra.Dual.Lemmas


/-!
# Greene's Theorems for Linear, Group, and Representation-Dual Codes

Formalizes Section 2.3's linear-code matroid bridge and Section 3's three Greene theorems from
*A duality for nonabelian group codes* (`arXiv:2402.17597v1`):
1. The matroid $M[\mathcal{C}]$ of an $\mathbb{F}$-linear code $\mathcal{C}$, identifying its
   rank function with $r_{\mathcal{C}}(S) = \log_{|\mathbb{F}|}|\pi_S(\mathcal{C})|$ and its
   Tutte polynomial with `polymatroidTutte`.
2. Greene's Theorem for linear codes (Theorem 3.1).
3. Xue's Greene's Theorem for group codes (Theorem 3.2) for $t \in (0, 1)$, together with an
   explicit witness on $A_3 \le S_3$ showing that the open-interval restriction $t \in (0, 1)$ is
   essential when the polymatroid rank takes non-integer values.
4. Greene's Theorem for the representation-based dual $\mathcal{R}(\mathcal{H})$ (Theorem 3.3)
   via double counting and Lemma 2.2.

## Main declarations

* `Papers.arxiv_2402_17597.evalCoord`, `Papers.arxiv_2402_17597.linearCodeMatroid`,
  `Papers.arxiv_2402_17597.codePolymatroidRank_linearCodeToGroupCode`,
  `Papers.arxiv_2402_17597.polymatroidTutte_linearCodeToGroupCode`: matroid $M[\mathcal{C}]$ and
  equivalence of its rank and Tutte polynomial with the embedded group-code polymatroid.
* `Papers.arxiv_2402_17597.greene_linear`: Theorem 3.1 (Greene's theorem for linear codes).
* `Papers.arxiv_2402_17597.greene_group`,
  `Papers.arxiv_2402_17597.greene_group_counterexample_outside_Ioo`: Theorem 3.2 (Greene's
  theorem for group codes on $(0, 1)$) and non-integer rank witness at $t = 2$.
* `Papers.arxiv_2402_17597.greene_dual`, `Papers.arxiv_2402_17597.greene_dual_of_ne`:
  Theorem 3.3 (Greene's theorem for $\mathcal{R}(\mathcal{H})$).

## Source correspondence

* `MacWilliamsPaper_V3.tex` (`arXiv:2402.17597v1`, Section 2.3
  and Section 3): associated matroid $M[\mathcal{C}]$, Theorem 3.1 (`\label{Greene}`), Theorem 3.2
  (`\label{GreeneGroup}`), and Theorem 3.3 (`\label{GreeneDual}`).

## Formalization notes

Theorem 3.2 (`\label{GreeneGroup}`, lines 228–232) omits the probability-interval restriction
$t \in (0, 1)$ (which appears explicitly in Theorem 3.3 on line 238 and is referenced on line 226).
When $r_{\mathcal{H}}(S) \notin \mathbb{Z}$ (e.g., $\mathcal{H} = A_3 \le S_3^1$), real powers of
negative bases $(1 - t)$ for $t > 1$ break the identity; see
`greene_group_counterexample_outside_Ioo` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2402_17597

open TauCeti

/-! ### Associated Matroid of a Linear Code (Section 2.3) -/

section LinearCodeMatroid

/-- Coordinate evaluation functional `c ↦ c i` on a linear code `C : LinearCode F ι`. -/
@[expose] def evalCoord {F ι : Type*} [Field F] (C : LinearCode F ι) (i : ι) :
    Module.Dual F C :=
  (LinearMap.proj i).comp C.subtype

/-- Evaluating `evalCoord C i` at `x : C` yields `x.1 i`. -/
@[simp]
theorem evalCoord_apply {F ι : Type*} [Field F] (C : LinearCode F ι) (i : ι) (x : C) :
    evalCoord C i x = x.1 i :=
  rfl

/-- The matroid `M[C]` associated to a linear code `C : LinearCode F ι`, realized on `Set.univ`
by the coordinate evaluation functionals `evalCoord C`. -/
@[expose] def linearCodeMatroid {F ι : Type*} [Field F] (C : LinearCode F ι) : Matroid ι :=
  Matroid.vectorMatroid F (evalCoord C) Set.univ

/-- Definitional unfolding of `linearCodeMatroid`. -/
theorem linearCodeMatroid_def {F ι : Type*} [Field F] (C : LinearCode F ι) :
    linearCodeMatroid C = Matroid.vectorMatroid F (evalCoord C) Set.univ :=
  rfl

/-- The ground set of `linearCodeMatroid C` is `Set.univ`. -/
@[simp]
theorem linearCodeMatroid_ground {F ι : Type*} [Field F] (C : LinearCode F ι) :
    (linearCodeMatroid C).E = Set.univ :=
  rfl

/-- When the coordinate type `ι` is finite, `linearCodeMatroid C` is a finite matroid. -/
instance instFiniteLinearCodeMatroid {F ι : Type*} [Field F] [Finite ι] (C : LinearCode F ι) :
    (linearCodeMatroid C).Finite :=
  ⟨Set.finite_univ⟩

/-- `linearCodeMatroid C` is linearly representable over `F`. -/
theorem linearCodeMatroid_isRepresentableOver {F ι : Type*} [Field F] (C : LinearCode F ι) :
    (linearCodeMatroid C).IsRepresentableOver F :=
  Matroid.vectorMatroid_isRepresentableOver F (evalCoord C) Set.univ

private def coordResMap {F ι : Type*} [Field F] (C : LinearCode F ι) (S : Set ι) :
    C →ₗ[F] (↥S → F) where
  toFun x i := x.1 i.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem mem_ker_coordResMap_iff {F ι : Type*} [Field F] (C : LinearCode F ι)
    (S : Set ι) (x : C) :
    x ∈ LinearMap.ker (coordResMap C S) ↔ ∀ i ∈ S, evalCoord C i x = 0 := by
  simp [coordResMap, LinearMap.mem_ker, funext_iff]

private theorem dualCoannihilator_span_evalCoord {F ι : Type*} [Field F] (C : LinearCode F ι)
    (S : Set ι) :
    (Submodule.span F (evalCoord C '' S)).dualCoannihilator = LinearMap.ker (coordResMap C S) := by
  ext x
  rw [Submodule.mem_dualCoannihilator, mem_ker_coordResMap_iff]
  refine ⟨fun h i hi ↦ h (evalCoord C i) (Submodule.subset_span (Set.mem_image_of_mem _ hi)),
    fun h φ hφ ↦ ?_⟩
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ h₁ h₂ ↦ by simp [h₁, h₂]) (fun _ _ _ h₁ ↦ by simp [h₁]) hφ
  rintro _ ⟨i, hi, rfl⟩
  exact h i hi

private def rangeCoordResEquivProjSubgroup {F ι : Type*} [Field F] (C : LinearCode F ι)
    (S : Set ι) :
    LinearMap.range (coordResMap C S) ≃ projSubgroup (linearCodeToGroupCode C) S where
  toFun y := ⟨fun i ↦ Multiplicative.ofAdd (y.1 i), by
    obtain ⟨x, hx⟩ := y.2
    refine (mem_projSubgroup_iff _ _ _).mpr ⟨fun i ↦ Multiplicative.ofAdd (x.1 i), x.2, fun i ↦ ?_⟩
    exact congrArg Multiplicative.ofAdd (congrFun hx i)⟩
  invFun y := ⟨fun i ↦ Multiplicative.toAdd (y.1 i), by
    obtain ⟨h, hh, hy⟩ := (mem_projSubgroup_iff _ _ _).mp y.2
    refine ⟨⟨fun i ↦ Multiplicative.toAdd (h i), hh⟩, funext fun i ↦ ?_⟩
    exact congrArg Multiplicative.toAdd (hy i)⟩
  left_inv y := by ext i; rfl
  right_inv y := by ext i; rfl

/-- The matroid rank `(linearCodeMatroid C).rk S` equals `Module.finrank F (range (coordRes C S))`.
-/
private theorem linearCodeMatroid_rk_eq_finrank_range {F ι : Type*} [Field F] [Finite ι]
    (C : LinearCode F ι) (S : Set ι) :
    (linearCodeMatroid C).rk S = Module.finrank F (LinearMap.range (coordResMap C S)) := by
  have hfin_dom : FiniteDimensional F (ι → F) := Module.Finite.pi
  have hfin_C : FiniteDimensional F C := inferInstance
  have hrk : (linearCodeMatroid C).rk S =
      Module.finrank F ↥(Submodule.span F (evalCoord C '' S)) := by
    have h := Matroid.vectorMatroid_rk_eq_finrank F (evalCoord C) Set.univ S
    rw [Set.inter_univ] at h
    exact h
  have hcoann := Subspace.finrank_add_finrank_dualCoannihilator_eq
    (Submodule.span F (evalCoord C '' S))
  have hker := LinearMap.finrank_range_add_finrank_ker (coordResMap C S)
  rw [dualCoannihilator_span_evalCoord] at hcoann
  omega

/-- The total matroid rank `(linearCodeMatroid C).rank` equals `Module.finrank F C`. -/
theorem linearCodeMatroid_rank {F ι : Type*} [Field F] [Finite ι] (C : LinearCode F ι) :
    (linearCodeMatroid C).rank = Module.finrank F C := by
  rw [← Matroid.rk_ground, linearCodeMatroid_ground, linearCodeMatroid_rk_eq_finrank_range]
  have hinj : Function.Injective (coordResMap C Set.univ) := by
    intro x y hxy
    ext i
    exact congrFun hxy ⟨i, Set.mem_univ i⟩
  exact (LinearEquiv.ofInjective (coordResMap C Set.univ) hinj).symm.finrank_eq

/-- For a linear code `C` over a finite field `F`, the polymatroid rank of `linearCodeToGroupCode C`
equals the matroid rank `(linearCodeMatroid C).rk (S : Set ι)`. -/
theorem codePolymatroidRank_linearCodeToGroupCode {F ι : Type*} [Field F] [Finite F] [Finite ι]
    (C : LinearCode F ι) (S : Finset ι) :
    codePolymatroidRank (linearCodeToGroupCode C) S =
      ((linearCodeMatroid C).rk (S : Set ι) : ℝ) := by
  have hcardF : Nat.card (Multiplicative F) = Nat.card F := Nat.card_congr Multiplicative.toAdd
  have hcard : Nat.card (projSubgroup (linearCodeToGroupCode C) (S : Set ι)) =
      Nat.card F ^ ((linearCodeMatroid C).rk (S : Set ι)) := by
    rw [← Nat.card_congr (rangeCoordResEquivProjSubgroup C (S : Set ι)),
      Module.natCard_eq_pow_finrank (K := F) (V := LinearMap.range (coordResMap C (S : Set ι))),
      linearCodeMatroid_rk_eq_finrank_range]
  have hF : (1 : ℝ) < (Nat.card F : ℝ) := by
    exact_mod_cast Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  rw [codePolymatroidRank_def, hcardF, hcard, Nat.cast_pow, ← Real.rpow_natCast,
    Real.logb_rpow (by positivity) hF.ne']

/-- The polymatroid Tutte function of `linearCodeToGroupCode C` agrees at every point `(x, y)`
with the real evaluation of `Matroid.tuttePoly (linearCodeMatroid C)`. -/
theorem polymatroidTutte_linearCodeToGroupCode {F ι : Type*} [Field F] [Finite F] [Fintype ι]
    (C : LinearCode F ι) (x y : ℝ) :
    polymatroidTutte (linearCodeToGroupCode C) x y =
      MvPolynomial.aeval ![x, y] (Matroid.tuttePoly (linearCodeMatroid C)) := by
  classical
  let M := linearCodeMatroid C
  have hE : M.E = Set.univ := rfl
  rw [polymatroidTutte_def, Matroid.tuttePoly_def, map_finsum]
  · rw [finsum_eq_sum_of_fintype]
    let e : Finset ι ≃ {A : Set ι // A ⊆ M.E} :=
      { toFun := fun S ↦ ⟨(S : Set ι), hE ▸ Set.subset_univ _⟩
        invFun := fun A ↦ A.1.toFinset
        left_inv := fun S ↦ Finset.coe_injective (by simp)
        right_inv := fun A ↦ Subtype.ext (by simp) }
    refine (Finset.sum_congr rfl fun S _ ↦ ?_).trans
      (Fintype.sum_equiv e
        (fun S : Finset ι ↦
          MvPolynomial.aeval ![x, y]
            (((MvPolynomial.X (0 : Fin 2) - 1 : MvPolynomial (Fin 2) ℤ)) ^ M.corank (S : Set ι) *
              ((MvPolynomial.X (1 : Fin 2) - 1 : MvPolynomial (Fin 2) ℤ)) ^ M.nullity (S : Set ι)))
        (fun A : {A : Set ι // A ⊆ M.E} ↦
          MvPolynomial.aeval ![x, y]
            (((MvPolynomial.X (0 : Fin 2) - 1 : MvPolynomial (Fin 2) ℤ)) ^ M.corank (A : Set ι) *
              ((MvPolynomial.X (1 : Fin 2) - 1 : MvPolynomial (Fin 2) ℤ)) ^ M.nullity (A : Set ι)))
        fun _ ↦ rfl)
    have hrk : M.rk (S : Set ι) ≤ M.rank := M.rk_le_rank (S : Set ι)
    have hnul : M.rk (S : Set ι) ≤ (S : Set ι).ncard := by
      have h := M.rk_add_nullity (X := (S : Set ι)) (Set.toFinite _)
      rw [hE, Set.inter_univ] at h
      omega
    have hcorank : (M.corank (S : Set ι) : ℝ) =
        codePolymatroidRank (linearCodeToGroupCode C) Finset.univ -
          codePolymatroidRank (linearCodeToGroupCode C) S := by
      have hc := M.rk_add_corank (S : Set ι)
      rw [codePolymatroidRank_univ, codeRate_linearCodeToGroupCode, ← linearCodeMatroid_rank C,
        codePolymatroidRank_linearCodeToGroupCode]
      change ((M.corank (S : Set ι) : ℕ) : ℝ) = (M.rank : ℝ) - (M.rk (S : Set ι) : ℝ)
      exact_mod_cast (by omega : (M.corank (S : Set ι) : ℤ) = (M.rank : ℤ) - (M.rk (S : Set ι) : ℤ))
    have hnullity : (M.nullity (S : Set ι) : ℝ) =
        (S.card : ℝ) - codePolymatroidRank (linearCodeToGroupCode C) S := by
      have hn := M.rk_add_nullity (X := (S : Set ι)) (Set.toFinite _)
      rw [hE, Set.inter_univ, Set.ncard_coe_finset] at hn
      rw [codePolymatroidRank_linearCodeToGroupCode]
      change ((M.nullity (S : Set ι) : ℕ) : ℝ) = (S.card : ℝ) - (M.rk (S : Set ι) : ℝ)
      exact_mod_cast
        (by omega : (M.nullity (S : Set ι) : ℤ) = (S.card : ℤ) - (M.rk (S : Set ι) : ℤ))
    simp only [map_mul, map_pow, map_sub, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, map_one, ← Real.rpow_natCast, hcorank, hnullity]
  · exact Set.toFinite _

end LinearCodeMatroid

/-! ### Double Counting for Group Code Weight Enumerators -/

section DoubleCounting

private theorem finset_sum_powerset_one_sub_mul_pow {ι R : Type*} [CommRing R]
    (A : Finset ι) (t : R) (m : ℕ) (hm : A.card ≤ m) :
    ∑ S ∈ A.powerset, t ^ (m - S.card) * (1 - t) ^ S.card = t ^ (m - A.card) := by
  classical
  have hbinom : ∑ S ∈ A.powerset, (1 - t) ^ S.card * t ^ (A.card - S.card) = (1 : R) := by
    have h := add_pow (1 - t) t A.card
    rw [sub_add_cancel, one_pow] at h
    conv_rhs => rw [h]
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (A.card + 1))
      fun S hS ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card
        (Finset.mem_powerset.mp hS)))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hinner :
        ∑ S ∈ A.powerset.filter (fun S : Finset ι ↦ S.card = k),
            (1 - t) ^ S.card * t ^ (A.card - S.card) =
          ∑ _S ∈ A.powerset.filter (fun S : Finset ι ↦ S.card = k),
            (1 - t) ^ k * t ^ (A.card - k) :=
      Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2]
    rw [hinner, Finset.sum_const, ← Finset.powersetCard_eq_filter, Finset.card_powersetCard,
      nsmul_eq_mul, mul_comm]
  calc
    ∑ S ∈ A.powerset, t ^ (m - S.card) * (1 - t) ^ S.card
      = ∑ S ∈ A.powerset, t ^ (m - A.card) * ((1 - t) ^ S.card * t ^ (A.card - S.card)) := by
          refine Finset.sum_congr rfl fun S hS ↦ ?_
          have hSA : S.card ≤ A.card := Finset.card_le_card (Finset.mem_powerset.mp hS)
          have hsub : m - A.card + (A.card - S.card) = m - S.card := by omega
          rw [mul_comm (t ^ (m - S.card)), mul_left_comm, ← pow_add, hsub]
    _ = t ^ (m - A.card) * ∑ S ∈ A.powerset, (1 - t) ^ S.card * t ^ (A.card - S.card) := by
          rw [Finset.mul_sum]
    _ = t ^ (m - A.card) := by rw [hbinom, mul_one]

/-- Universal double-counting expansion of `W_H(t)` in terms of projection kernel sizes `|K_S|`. -/
theorem codeWeightPoly_aeval_eq_sum_projKernel {ι Γ R : Type*} [Fintype ι]
    [Group Γ] [Finite Γ] [CommRing R] (H : Subgroup (ι → Γ)) (t : R) :
    Polynomial.aeval t (codeWeightPoly H) =
      ∑ S : Finset ι,
        (Nat.card (projKernel H (S : Set ι)) : R) * t ^ (Fintype.card ι - S.card) *
          (1 - t) ^ S.card := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  rw [codeWeightPoly_aeval]
  let Z : H → Finset ι := fun h ↦ Finset.univ.filter fun i : ι ↦ h.1 i = 1
  have hwt : ∀ h : H, codeWeight (h : ι → Γ) = Fintype.card ι - (Z h).card := fun h ↦ by
    rw [codeWeight_eq_card_sub_ncard_id]
    have hset : {i : ι | h.1 i = 1} = ((Z h : Finset ι) : Set ι) := by
      ext i
      simp [Z]
    rw [hset, Set.ncard_coe_finset]
  have hexp : ∀ h : H,
      t ^ codeWeight (h : ι → Γ) =
        ∑ S : Finset ι,
          if S ⊆ Z h then t ^ (Fintype.card ι - S.card) * (1 - t) ^ S.card else 0 := by
    intro h
    rw [hwt h, ← finset_sum_powerset_one_sub_mul_pow (Z h) t (Fintype.card ι)
      (Finset.card_le_univ (Z h))]
    have hpow : (Z h).powerset = Finset.univ.filter fun S : Finset ι ↦ S ⊆ Z h := by
      ext S
      simp
    rw [hpow, Finset.sum_filter]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hmem : ∀ h : H, S ⊆ Z h ↔ h ∈ projKernel H (S : Set ι) := fun h ↦ by
    simp [Z, Finset.subset_iff, mem_projKernel_iff]
  simp_rw [hmem]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_assoc]
  congr 2
  have hcard : Fintype.card (projKernel H (S : Set ι)) =
      (Finset.univ.filter fun h : H ↦ h ∈ projKernel H (S : Set ι)).card :=
    Fintype.card_of_subtype _ fun _ ↦ by simp
  rw [← hcard, Nat.card_eq_fintype_card]

/-- Universal double-counting expansion of `W_{R(H)}(z)` in terms of coset cardinalities
`|G_{Sᶜ} ⧸ π_{Sᶜ}(H)|`. -/
theorem dualWeightPoly_aeval_eq_sum_projSubgroup {ι Γ R : Type*} [Fintype ι] [DecidableEq ι]
    [Group Γ] [Finite Γ] [CommRing R] (H : Subgroup (ι → Γ)) (z : R) :
    Polynomial.aeval z (dualWeightPoly H) =
      ∑ S : Finset ι,
        (Nat.card ((↥((Sᶜ : Finset ι) : Set ι) → Γ) ⧸
          projSubgroup H ((Sᶜ : Finset ι) : Set ι)) : R) *
          (1 - z) ^ S.card * z ^ (Fintype.card ι - S.card) := by
  classical
  rw [dualWeightPoly_aeval]
  let triv : (ι → Fin (Nat.card (ConjClasses Γ))) → Finset ι :=
    fun j ↦ Finset.univ.filter fun m : ι ↦ j m = trivIndex Γ
  have hexp : ∀ j : ι → Fin (Nat.card (ConjClasses Γ)),
      z ^ dualWordWeight j =
        ∑ S : Finset ι,
          if S ⊆ triv j then z ^ (Fintype.card ι - S.card) * (1 - z) ^ S.card else 0 := by
    intro j
    have hwt : dualWordWeight j = Fintype.card ι - (triv j).card := by
      rw [dualWordWeight_eq_card_sub_triv]
    rw [hwt, ← finset_sum_powerset_one_sub_mul_pow (triv j) z (Fintype.card ι)
      (Finset.card_le_univ (triv j))]
    have hpow : (triv j).powerset = Finset.univ.filter fun S : Finset ι ↦ S ⊆ triv j := by
      ext S
      simp
    rw [hpow, Finset.sum_filter]
  simp_rw [hexp, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hmem : ∀ j : ι → Fin (Nat.card (ConjClasses Γ)),
      S ⊆ triv j ↔ ∀ m ∈ S, j m = trivIndex Γ := fun j ↦ by
    simp [triv, Finset.subset_iff]
  simp_rw [hmem, ← Finset.sum_filter, ← Finset.sum_mul, ← Nat.cast_mul, ← Nat.cast_sum,
    sum_dualMult_mul_dim_of_isTrivialOn H S]
  ring

end DoubleCounting

/-! ### Greene's Theorems (Section 3) -/

section GreeneTheorems

private theorem rpow_Ioo_group_term {q t : ℝ} (hq : 0 < q) (ht0 : 0 < t) (ht1 : t < 1)
    (n rE rS s : ℝ) :
    t ^ (n - rE) * (1 - t) ^ rE *
        (((1 + (q - 1) * t) / (1 - t) - 1) ^ (rE - rS) * (1 / t - 1) ^ (s - rS)) =
      q ^ (rE - rS) * t ^ (n - s) * (1 - t) ^ s := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hx : (1 + (q - 1) * t) / (1 - t) - 1 = (q * t) / (1 - t) := by
    field_simp
    ring
  have hy : 1 / t - 1 = (1 - t) / t := by
    field_simp
  rw [hx, hy, Real.div_rpow (mul_nonneg hq.le ht0.le) h1t.le, Real.div_rpow h1t.le ht0.le,
    Real.mul_rpow hq.le ht0.le]
  simp only [div_eq_mul_inv, ← Real.rpow_neg h1t.le, ← Real.rpow_neg ht0.le]
  calc
    t ^ (n - rE) * (1 - t) ^ rE *
        (q ^ (rE - rS) * t ^ (rE - rS) * (1 - t) ^ (-(rE - rS)) *
          ((1 - t) ^ (s - rS) * t ^ (-(s - rS))))
      = q ^ (rE - rS) *
          (t ^ (n - rE) * t ^ (rE - rS) * t ^ (-(s - rS))) *
          ((1 - t) ^ rE * (1 - t) ^ (-(rE - rS)) * (1 - t) ^ (s - rS)) := by ring
    _ = q ^ (rE - rS) * t ^ ((n - rE) + (rE - rS) + -(s - rS)) *
          (1 - t) ^ (rE + -(rE - rS) + (s - rS)) := by
          rw [← Real.rpow_add ht0, ← Real.rpow_add ht0,
            ← Real.rpow_add h1t, ← Real.rpow_add h1t]
    _ = q ^ (rE - rS) * t ^ (n - s) * (1 - t) ^ s := by
          congr 2 <;> congr 1 <;> ring

private theorem zpow_ne_group_term {q t : ℝ} (ht0 : t ≠ 0) (ht1 : t ≠ 1)
    (n rE rS s : ℤ) :
    t ^ (n - rE) * (1 - t) ^ rE *
        (((1 + (q - 1) * t) / (1 - t) - 1) ^ (rE - rS) * (1 / t - 1) ^ (s - rS)) =
      q ^ (rE - rS) * t ^ (n - s) * (1 - t) ^ s := by
  have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht1.symm
  have hx : (1 + (q - 1) * t) / (1 - t) - 1 = (q * t) / (1 - t) := by
    field_simp
    ring
  have hy : 1 / t - 1 = (1 - t) / t := by
    field_simp
  rw [hx, hy, div_zpow, div_zpow, mul_zpow]
  simp only [div_eq_mul_inv, ← zpow_neg]
  calc
    t ^ (n - rE) * (1 - t) ^ rE *
        (q ^ (rE - rS) * t ^ (rE - rS) * (1 - t) ^ (-(rE - rS)) *
          ((1 - t) ^ (s - rS) * t ^ (-(s - rS))))
      = q ^ (rE - rS) *
          (t ^ (n - rE) * t ^ (rE - rS) * t ^ (-(s - rS))) *
          ((1 - t) ^ rE * (1 - t) ^ (-(rE - rS)) * (1 - t) ^ (s - rS)) := by ring
    _ = q ^ (rE - rS) * t ^ ((n - rE) + (rE - rS) + -(s - rS)) *
          (1 - t) ^ (rE + -(rE - rS) + (s - rS)) := by
          rw [← zpow_add₀ ht0, ← zpow_add₀ ht0, ← zpow_add₀ h1t, ← zpow_add₀ h1t]
    _ = q ^ (rE - rS) * t ^ (n - s) * (1 - t) ^ s := by
          congr 2 <;> congr 1 <;> ring

/-- **Theorem 3.2 (Greene's theorem for group codes, Xue 2021)**: for any finite group code
`H ≤ Γ^ι` over a nontrivial finite group `Γ` and any `t ∈ (0, 1)`,
`W_H(t) = t^{n - r(E)} (1 - t)^{r(E)} T_{P(H)}((1 + (q - 1)t)/(1 - t), 1/t)`. -/
theorem greene_group {ι Γ : Type*} [Fintype ι] [Group Γ] [Finite Γ] [Nontrivial Γ]
    (H : Subgroup (ι → Γ)) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    Polynomial.aeval t (codeWeightPoly H) =
      t ^ ((Fintype.card ι : ℝ) - codePolymatroidRank H Finset.univ) *
        (1 - t) ^ codePolymatroidRank H Finset.univ *
        polymatroidTutte H ((1 + ((Nat.card Γ : ℝ) - 1) * t) / (1 - t)) (1 / t) := by
  classical
  have hq : (0 : ℝ) < (Nat.card Γ : ℝ) := by exact_mod_cast Nat.card_pos (α := Γ)
  rw [codeWeightPoly_aeval_eq_sum_projKernel, polymatroidTutte_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [rpow_Ioo_group_term hq ht0 ht1, rpow_codePolymatroidRank_univ_sub H S]
  have hsub : ((Fintype.card ι : ℝ) - (S.card : ℝ)) = ((Fintype.card ι - S.card : ℕ) : ℝ) := by
    rw [Nat.cast_sub (Finset.card_le_univ S)]
  rw [hsub, Real.rpow_natCast, Real.rpow_natCast]

/-- **Integral-rank extension of Theorem 3.2**: when every polymatroid rank `r_H(S)` is an integer
(as for all linear codes), Greene's identity for `W_H(t)` holds for all `t ≠ 0, 1`. -/
theorem greene_group_of_ne {ι Γ : Type*} [Fintype ι] [Group Γ] [Finite Γ] [Nontrivial Γ]
    (H : Subgroup (ι → Γ))
    (hInt : ∀ S : Finset ι, ∃ r : ℤ, codePolymatroidRank H S = r)
    {t : ℝ} (ht0 : t ≠ 0) (ht1 : t ≠ 1) :
    Polynomial.aeval t (codeWeightPoly H) =
      t ^ ((Fintype.card ι : ℝ) - codePolymatroidRank H Finset.univ) *
        (1 - t) ^ codePolymatroidRank H Finset.univ *
        polymatroidTutte H ((1 + ((Nat.card Γ : ℝ) - 1) * t) / (1 - t)) (1 / t) := by
  classical
  obtain ⟨rE, hrE⟩ := hInt Finset.univ
  rw [codeWeightPoly_aeval_eq_sum_projKernel, polymatroidTutte_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  obtain ⟨rS, hrS⟩ := hInt S
  have hnE : (Fintype.card ι : ℝ) - codePolymatroidRank H Finset.univ =
      (((Fintype.card ι : ℤ) - rE : ℤ) : ℝ) := by
    rw [hrE, Int.cast_sub, Int.cast_natCast]
  have hES : codePolymatroidRank H Finset.univ - codePolymatroidRank H S =
      ((rE - rS : ℤ) : ℝ) := by
    rw [hrE, hrS, Int.cast_sub]
  have hsS : (S.card : ℝ) - codePolymatroidRank H S = (((S.card : ℤ) - rS : ℤ) : ℝ) := by
    rw [hrS, Int.cast_sub, Int.cast_natCast]
  rw [hnE, hES, hsS, hrE, Real.rpow_intCast, Real.rpow_intCast, Real.rpow_intCast,
    Real.rpow_intCast, zpow_ne_group_term ht0 ht1]
  have hq_pow : (Nat.card Γ : ℝ) ^ (rE - rS) = (Nat.card Γ : ℝ) ^ ((rE - rS : ℤ) : ℝ) :=
    (Real.rpow_intCast _ _).symm
  rw [hq_pow, ← hES, rpow_codePolymatroidRank_univ_sub H S]
  have hsub : ((Fintype.card ι : ℤ) - (S.card : ℤ)) = ((Fintype.card ι - S.card : ℕ) : ℤ) := by
    rw [Nat.cast_sub (Finset.card_le_univ S)]
  rw [hsub, zpow_natCast, zpow_natCast]

/-- **Theorem 3.1 (Greene's theorem for linear codes, Greene 1976)**: for any linear code `C` over a
finite field `F` and any `t ≠ 0, 1`, `W_C(t)` equals
`(1 - t)^d t^{n - d} T_{M[C]}((1 + (q - 1)t)/(1 - t), 1/t)`. -/
theorem greene_linear {F ι : Type*} [Field F] [Finite F] [DecidableEq F] [Fintype ι]
    (C : LinearCode F ι) {t : ℝ} (ht0 : t ≠ 0) (ht1 : t ≠ 1) :
    Polynomial.aeval t (C : Set (ι → F)).weightPolynomial =
      (1 - t) ^ Module.finrank F C * t ^ (Fintype.card ι - Module.finrank F C) *
        MvPolynomial.aeval ![(1 + ((Nat.card F : ℝ) - 1) * t) / (1 - t), 1 / t]
          (Matroid.tuttePoly (linearCodeMatroid C)) := by
  have hInt : ∀ S : Finset ι,
      ∃ r : ℤ, codePolymatroidRank (linearCodeToGroupCode C) S = r := fun S ↦
    ⟨((linearCodeMatroid C).rk (S : Set ι) : ℤ), by
      rw [codePolymatroidRank_linearCodeToGroupCode, Int.cast_natCast]⟩
  rw [← codeWeightPoly_linearCodeToGroupCode C,
    greene_group_of_ne (linearCodeToGroupCode C) hInt ht0 ht1]
  have hcardF : Nat.card (Multiplicative F) = Nat.card F := Nat.card_congr Multiplicative.toAdd
  have hdim_le : Module.finrank F C ≤ Fintype.card ι := by
    have h := Submodule.finrank_le C
    rwa [Module.finrank_pi] at h
  have hsub : ((Fintype.card ι : ℝ) - (Module.finrank F C : ℝ)) =
      ((Fintype.card ι - Module.finrank F C : ℕ) : ℝ) := by
    rw [Nat.cast_sub hdim_le]
  rw [hcardF, codePolymatroidRank_univ, codeRate_linearCodeToGroupCode,
    polymatroidTutte_linearCodeToGroupCode, hsub, Real.rpow_natCast, Real.rpow_natCast,
    mul_comm (t ^ (Fintype.card ι - Module.finrank F C))]

private theorem rpow_Ioo_dual_term {q z : ℝ} (hq : 0 < q) (hz0 : 0 < z) (hz1 : z < 1)
    (n rE rS s : ℝ) :
    (1 - z) ^ (n - rE) * z ^ rE *
        ((1 / z - 1) ^ (rE - rS) * ((1 + (q - 1) * z) / (1 - z) - 1) ^ (s - rS)) =
      q ^ (s - rS) * (1 - z) ^ (n - s) * z ^ s := by
  have h1z : 0 < 1 - z := sub_pos.mpr hz1
  have hx : 1 / z - 1 = (1 - z) / z := by
    field_simp
  have hy : (1 + (q - 1) * z) / (1 - z) - 1 = (q * z) / (1 - z) := by
    field_simp
    ring
  rw [hx, hy, Real.div_rpow h1z.le hz0.le, Real.div_rpow (mul_nonneg hq.le hz0.le) h1z.le,
    Real.mul_rpow hq.le hz0.le]
  simp only [div_eq_mul_inv, ← Real.rpow_neg hz0.le, ← Real.rpow_neg h1z.le]
  calc
    (1 - z) ^ (n - rE) * z ^ rE *
        ((1 - z) ^ (rE - rS) * z ^ (-(rE - rS)) *
          (q ^ (s - rS) * z ^ (s - rS) * (1 - z) ^ (-(s - rS))))
      = q ^ (s - rS) *
          ((1 - z) ^ (n - rE) * (1 - z) ^ (rE - rS) * (1 - z) ^ (-(s - rS))) *
          (z ^ rE * z ^ (-(rE - rS)) * z ^ (s - rS)) := by ring
    _ = q ^ (s - rS) * (1 - z) ^ ((n - rE) + (rE - rS) + -(s - rS)) *
          z ^ (rE + -(rE - rS) + (s - rS)) := by
          rw [← Real.rpow_add h1z, ← Real.rpow_add h1z,
            ← Real.rpow_add hz0, ← Real.rpow_add hz0]
    _ = q ^ (s - rS) * (1 - z) ^ (n - s) * z ^ s := by
          congr 2 <;> congr 1 <;> ring

private theorem zpow_ne_dual_term {q z : ℝ} (hz0 : z ≠ 0) (hz1 : z ≠ 1)
    (n rE rS s : ℤ) :
    (1 - z) ^ (n - rE) * z ^ rE *
        ((1 / z - 1) ^ (rE - rS) * ((1 + (q - 1) * z) / (1 - z) - 1) ^ (s - rS)) =
      q ^ (s - rS) * (1 - z) ^ (n - s) * z ^ s := by
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  have hx : 1 / z - 1 = (1 - z) / z := by
    field_simp
  have hy : (1 + (q - 1) * z) / (1 - z) - 1 = (q * z) / (1 - z) := by
    field_simp
    ring
  rw [hx, hy, div_zpow, div_zpow, mul_zpow]
  simp only [div_eq_mul_inv, ← zpow_neg]
  calc
    (1 - z) ^ (n - rE) * z ^ rE *
        ((1 - z) ^ (rE - rS) * z ^ (-(rE - rS)) *
          (q ^ (s - rS) * z ^ (s - rS) * (1 - z) ^ (-(s - rS))))
      = q ^ (s - rS) *
          ((1 - z) ^ (n - rE) * (1 - z) ^ (rE - rS) * (1 - z) ^ (-(s - rS))) *
          (z ^ rE * z ^ (-(rE - rS)) * z ^ (s - rS)) := by ring
    _ = q ^ (s - rS) * (1 - z) ^ ((n - rE) + (rE - rS) + -(s - rS)) *
          z ^ (rE + -(rE - rS) + (s - rS)) := by
          rw [← zpow_add₀ h1z, ← zpow_add₀ h1z, ← zpow_add₀ hz0, ← zpow_add₀ hz0]
    _ = q ^ (s - rS) * (1 - z) ^ (n - s) * z ^ s := by
          congr 2 <;> congr 1 <;> ring

private theorem natCard_quotient_projSubgroup_compl {ι Γ : Type*} [Fintype ι] [DecidableEq ι]
    [Group Γ] [Finite Γ] [Nontrivial Γ] (H : Subgroup (ι → Γ)) (S : Finset ι) :
    (Nat.card Γ : ℝ) ^ (((Sᶜ : Finset ι).card : ℝ) - codePolymatroidRank H Sᶜ) =
      (Nat.card ((↥((Sᶜ : Finset ι) : Set ι) → Γ) ⧸
        projSubgroup H ((Sᶜ : Finset ι) : Set ι)) : ℝ) := by
  rw [rpow_card_sub_codePolymatroidRank]
  have hpi : Nat.card (↥((Sᶜ : Finset ι) : Set ι) → Γ) = Nat.card Γ ^ (Sᶜ : Finset ι).card := by
    rw [Nat.card_fun, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup
    (projSubgroup H ((Sᶜ : Finset ι) : Set ι))
  rw [hpi] at hlag
  have hpos : (Nat.card (projSubgroup H ((Sᶜ : Finset ι) : Set ι)) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := projSubgroup H ((Sᶜ : Finset ι) : Set ι))).ne'
  have hlag_real : (Nat.card Γ : ℝ) ^ (Sᶜ : Finset ι).card =
      (Nat.card ((↥((Sᶜ : Finset ι) : Set ι) → Γ) ⧸
        projSubgroup H ((Sᶜ : Finset ι) : Set ι)) : ℝ) *
        (Nat.card (projSubgroup H ((Sᶜ : Finset ι) : Set ι)) : ℝ) := by
    exact_mod_cast hlag
  rw [hlag_real, mul_div_cancel_right₀ _ hpos]

/-- **Theorem 3.3 (Greene's theorem for `R(H)`)**: for any finite group code `H ≤ Γ^ι` over a
nontrivial finite group `Γ` and any `z ∈ (0, 1)`,
`W_{R(H)}(z) = (1 - z)^{n - r'} z^{r'} T_{P(H)}(1 / z, (1 + (q - 1)z) / (1 - z))`. -/
theorem greene_dual {ι Γ : Type*} [Fintype ι] [Group Γ] [Finite Γ] [Nontrivial Γ]
    (H : Subgroup (ι → Γ)) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    Polynomial.aeval z (dualWeightPoly H) =
      (1 - z) ^ ((Fintype.card ι : ℝ) - codeRate H) * z ^ codeRate H *
        polymatroidTutte H (1 / z) ((1 + ((Nat.card Γ : ℝ) - 1) * z) / (1 - z)) := by
  classical
  have hq : (0 : ℝ) < (Nat.card Γ : ℝ) := by exact_mod_cast Nat.card_pos (α := Γ)
  let e : Finset ι ≃ Finset ι :=
    { toFun := compl, invFun := compl, left_inv := compl_compl, right_inv := compl_compl }
  rw [dualWeightPoly_aeval_eq_sum_projSubgroup, polymatroidTutte_def, codePolymatroidRank_univ,
    Finset.mul_sum]
  conv_rhs =>
    rw [← Fintype.sum_equiv e
      (fun S : Finset ι ↦
        (1 - z) ^ ((Fintype.card ι : ℝ) - codeRate H) * z ^ codeRate H *
          ((1 / z - 1) ^ (codeRate H - codePolymatroidRank H Sᶜ) *
            ((1 + ((Nat.card Γ : ℝ) - 1) * z) / (1 - z) - 1) ^
              (((Sᶜ : Finset ι).card : ℝ) - codePolymatroidRank H Sᶜ)))
      (fun S : Finset ι ↦
        (1 - z) ^ ((Fintype.card ι : ℝ) - codeRate H) * z ^ codeRate H *
          ((1 / z - 1) ^ (codeRate H - codePolymatroidRank H S) *
            ((1 + ((Nat.card Γ : ℝ) - 1) * z) / (1 - z) - 1) ^
              ((S.card : ℝ) - codePolymatroidRank H S)))
      fun _ ↦ rfl]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [rpow_Ioo_dual_term hq hz0 hz1, natCard_quotient_projSubgroup_compl H S]
  have hc1 : ((Fintype.card ι : ℝ) - ((Sᶜ : Finset ι).card : ℝ)) = (S.card : ℝ) := by
    rw [Finset.card_compl, Nat.cast_sub (Finset.card_le_univ S)]
    ring
  have hc2 : ((Sᶜ : Finset ι).card : ℝ) = ((Fintype.card ι - S.card : ℕ) : ℝ) := by
    rw [Finset.card_compl, Nat.cast_sub (Finset.card_le_univ S)]
  rw [hc1, hc2, Real.rpow_natCast, Real.rpow_natCast]

/-- **Integral-rank extension of Theorem 3.3**: when every polymatroid rank `r_H(S)` is an integer,
Greene's identity for `W_{R(H)}(z)` holds for all `z ≠ 0, 1`. -/
theorem greene_dual_of_ne {ι Γ : Type*} [Fintype ι] [Group Γ] [Finite Γ] [Nontrivial Γ]
    (H : Subgroup (ι → Γ))
    (hInt : ∀ S : Finset ι, ∃ r : ℤ, codePolymatroidRank H S = r)
    {z : ℝ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    Polynomial.aeval z (dualWeightPoly H) =
      (1 - z) ^ ((Fintype.card ι : ℝ) - codeRate H) * z ^ codeRate H *
        polymatroidTutte H (1 / z) ((1 + ((Nat.card Γ : ℝ) - 1) * z) / (1 - z)) := by
  classical
  obtain ⟨rE, hrE⟩ := hInt Finset.univ
  rw [codePolymatroidRank_univ] at hrE
  let e : Finset ι ≃ Finset ι :=
    { toFun := compl, invFun := compl, left_inv := compl_compl, right_inv := compl_compl }
  rw [dualWeightPoly_aeval_eq_sum_projSubgroup, polymatroidTutte_def, codePolymatroidRank_univ,
    Finset.mul_sum]
  conv_rhs =>
    rw [← Fintype.sum_equiv e
      (fun S : Finset ι ↦
        (1 - z) ^ ((Fintype.card ι : ℝ) - codeRate H) * z ^ codeRate H *
          ((1 / z - 1) ^ (codeRate H - codePolymatroidRank H Sᶜ) *
            ((1 + ((Nat.card Γ : ℝ) - 1) * z) / (1 - z) - 1) ^
              (((Sᶜ : Finset ι).card : ℝ) - codePolymatroidRank H Sᶜ)))
      (fun S : Finset ι ↦
        (1 - z) ^ ((Fintype.card ι : ℝ) - codeRate H) * z ^ codeRate H *
          ((1 / z - 1) ^ (codeRate H - codePolymatroidRank H S) *
            ((1 + ((Nat.card Γ : ℝ) - 1) * z) / (1 - z) - 1) ^
              ((S.card : ℝ) - codePolymatroidRank H S)))
      fun _ ↦ rfl]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  obtain ⟨rS, hrS⟩ := hInt Sᶜ
  have hnE : (Fintype.card ι : ℝ) - codeRate H = (((Fintype.card ι : ℤ) - rE : ℤ) : ℝ) := by
    rw [hrE, Int.cast_sub, Int.cast_natCast]
  have hES : codeRate H - codePolymatroidRank H Sᶜ = ((rE - rS : ℤ) : ℝ) := by
    rw [hrE, hrS, Int.cast_sub]
  have hsS : ((Sᶜ : Finset ι).card : ℝ) - codePolymatroidRank H Sᶜ =
      ((((Sᶜ : Finset ι).card : ℤ) - rS : ℤ) : ℝ) := by
    rw [hrS, Int.cast_sub, Int.cast_natCast]
  rw [hnE, hES, hsS, hrE, Real.rpow_intCast, Real.rpow_intCast, Real.rpow_intCast,
    Real.rpow_intCast, zpow_ne_dual_term hz0 hz1]
  have hq_pow : (Nat.card Γ : ℝ) ^ ((Sᶜ : Finset ι).card - rS) =
      (Nat.card Γ : ℝ) ^ ((((Sᶜ : Finset ι).card : ℤ) - rS : ℤ) : ℝ) :=
    (Real.rpow_intCast _ _).symm
  rw [hq_pow, ← hsS, natCard_quotient_projSubgroup_compl H S]
  have hc1 : ((Fintype.card ι : ℤ) - ((Sᶜ : Finset ι).card : ℤ)) = (S.card : ℤ) := by
    rw [Finset.card_compl, Nat.cast_sub (Finset.card_le_univ S)]
    ring
  have hc2 : ((Sᶜ : Finset ι).card : ℤ) = ((Fintype.card ι - S.card : ℕ) : ℤ) := by
    rw [Finset.card_compl, Nat.cast_sub (Finset.card_le_univ S)]
  rw [hc1, hc2, zpow_natCast, zpow_natCast]

end GreeneTheorems

/-! ### Non-Integer Rank Counterexample Outside `(0, 1)` (Erratum Witness) -/

section CounterexampleOutsideIoo

/-- Witness showing that Theorem 3.2 fails outside `t ∈ (0, 1)` when `r_H(S) ∉ ℤ`: for
`H = A₃^1 ≤ S₃^1` at `t = 2`, `W_H(2) = 5`, whereas the real-power Tutte formula evaluates to
`5 * cos(π * log_6 3)^2 ≠ 5`. -/
theorem greene_group_counterexample_outside_Ioo :
    let H : Subgroup (Fin 1 → Equiv.Perm (Fin 3)) :=
      Subgroup.pi Set.univ fun _ ↦ alternatingGroup (Fin 3)
    let t : ℝ := 2
    Polynomial.aeval t (codeWeightPoly H) ≠
      t ^ ((Fintype.card (Fin 1) : ℝ) - codePolymatroidRank H Finset.univ) *
        (1 - t) ^ codePolymatroidRank H Finset.univ *
        polymatroidTutte H ((1 + ((Nat.card (Equiv.Perm (Fin 3)) : ℝ) - 1) * t) / (1 - t))
          (1 / t) := by
  intro H t
  have hcardG : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card]
    decide
  have hcardA : Nat.card (alternatingGroup (Fin 3)) = 3 := by
    rw [Nat.card_eq_fintype_card]
    decide
  have hcardH : Nat.card H = 3 := by
    let e : H ≃ alternatingGroup (Fin 3) :=
      { toFun := fun f ↦ ⟨f.1 0, f.2 0 trivial⟩
        invFun := fun σ ↦ ⟨fun _ ↦ σ.1, fun _ _ ↦ σ.2⟩
        left_inv := fun f ↦ Subtype.ext (funext fun i ↦ by fin_cases i; rfl)
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e, hcardA]
  have hker_empty : Nat.card (projKernel H ((∅ : Finset (Fin 1)) : Set (Fin 1))) = 3 := by
    have hmul := natCard_projSubgroup_mul_natCard_projKernel H ((∅ : Finset (Fin 1)) : Set (Fin 1))
    rw [Finset.coe_empty, natCard_projSubgroup_empty, one_mul, hcardH] at hmul
    rw [Finset.coe_empty]
    exact hmul
  have hker_univ : Nat.card (projKernel H ((Finset.univ : Finset (Fin 1)) : Set (Fin 1))) = 1 := by
    have hmul := natCard_projSubgroup_mul_natCard_projKernel H
      ((Finset.univ : Finset (Fin 1)) : Set (Fin 1))
    rw [Finset.coe_univ, natCard_projSubgroup_univ, hcardH] at hmul
    rw [Finset.coe_univ]
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) (hmul.trans (mul_one 3).symm)
  have hlhs : Polynomial.aeval t (codeWeightPoly H) = 5 := by
    rw [codeWeightPoly_aeval_eq_sum_projKernel]
    have huniv : (Finset.univ : Finset (Finset (Fin 1))) = {∅, Finset.univ} := by decide
    rw [huniv, Finset.sum_pair (by decide), hker_empty, hker_univ]
    norm_num [t]
  have hrE : codePolymatroidRank H Finset.univ = Real.logb 6 3 := by
    rw [codePolymatroidRank_univ, codeRate_def, hcardG, hcardH]
    norm_num
  have hr0 : codePolymatroidRank H (∅ : Finset (Fin 1)) = 0 := codePolymatroidRank_empty H
  set r : ℝ := Real.logb 6 3
  have hr_pos : 0 < r := Real.logb_pos (by norm_num) (by norm_num)
  have hr_lt : r < 1 := (Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)).mpr (by norm_num)
  have hr_rpow6 : (6 : ℝ) ^ r = 3 := Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)
  have hrhs :
      t ^ ((Fintype.card (Fin 1) : ℝ) - codePolymatroidRank H Finset.univ) *
        (1 - t) ^ codePolymatroidRank H Finset.univ *
        polymatroidTutte H ((1 + ((Nat.card (Equiv.Perm (Fin 3)) : ℝ) - 1) * t) / (1 - t))
          (1 / t) =
      5 * Real.cos (r * Real.pi) ^ 2 := by
    rw [polymatroidTutte_def]
    have huniv : (Finset.univ : Finset (Finset (Fin 1))) = {∅, Finset.univ} := by decide
    rw [huniv, Finset.sum_pair (by decide), hrE, hr0, hcardG]
    have hcard1 : (Fintype.card (Fin 1) : ℝ) = 1 := by norm_num
    have hsub0 : (Finset.univ : Finset (Fin 1)).card = 1 := by norm_num
    rw [hcard1, hsub0]
    have hx : (1 + (((6 : ℕ) : ℝ) - 1) * t) / (1 - t) - 1 = -12 := by norm_num [t]
    have hy : 1 / t - 1 = -(1 / 2) := by norm_num [t]
    rw [hx, hy]
    have hneg1 : (1 - t) ^ r = Real.cos (r * Real.pi) := by
      have h1t : 1 - t = -1 := by norm_num [t]
      rw [h1t, Real.rpow_def_of_neg (by norm_num)]
      simp
    have hneg12 : (-12 : ℝ) ^ r = (12 : ℝ) ^ r * Real.cos (r * Real.pi) := by
      rw [Real.rpow_def_of_neg (by norm_num), Real.rpow_def_of_pos (by norm_num)]
      have hlog : Real.log (-12) = Real.log 12 := by
        rw [← Real.log_neg_eq_log]
        norm_num
      rw [hlog]
    have hneg_half : (-(1 / 2 : ℝ)) ^ ((1 : ℝ) - r) =
        (1 / 2 : ℝ) ^ ((1 : ℝ) - r) * (-Real.cos (r * Real.pi)) := by
      rw [Real.rpow_def_of_neg (by norm_num), Real.rpow_def_of_pos (by norm_num)]
      have hlog : Real.log (-(1 / 2)) = Real.log (1 / 2) := by
        rw [← Real.log_neg_eq_log]
        norm_num
      have hcos : Real.cos (((1 : ℝ) - r) * Real.pi) = -Real.cos (r * Real.pi) := by
        have hpi : ((1 : ℝ) - r) * Real.pi = Real.pi - r * Real.pi := by ring
        rw [hpi, Real.cos_pi_sub]
      rw [hlog, hcos]
    have h12 : (12 : ℝ) ^ r = (2 : ℝ) ^ r * 3 := by
      have h12_eq : (12 : ℝ) = 2 * 6 := by norm_num
      rw [h12_eq, Real.mul_rpow (by norm_num) (by norm_num), hr_rpow6]
    have h2_mul : (2 : ℝ) ^ ((1 : ℝ) - r) * (2 : ℝ) ^ r = 2 := by
      rw [← Real.rpow_add (by norm_num)]
      norm_num
    have hhalf_mul : (2 : ℝ) ^ ((1 : ℝ) - r) * (1 / 2 : ℝ) ^ ((1 : ℝ) - r) = 1 := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]
      norm_num
    simp only [Finset.card_empty, sub_zero, sub_self, Real.rpow_zero, Nat.cast_zero, Nat.cast_one]
    rw [hneg1, hneg12, hneg_half, h12]
    dsimp only [t]
    calc
      (2 : ℝ) ^ ((1 : ℝ) - r) * Real.cos (r * Real.pi) *
          ((2 : ℝ) ^ r * 3 * Real.cos (r * Real.pi) * 1 +
            1 * ((1 / 2 : ℝ) ^ ((1 : ℝ) - r) * -Real.cos (r * Real.pi)))
        = 3 * ((2 : ℝ) ^ ((1 : ℝ) - r) * (2 : ℝ) ^ r) * Real.cos (r * Real.pi) ^ 2 -
            ((2 : ℝ) ^ ((1 : ℝ) - r) * (1 / 2 : ℝ) ^ ((1 : ℝ) - r)) *
              Real.cos (r * Real.pi) ^ 2 := by ring
      _ = 3 * 2 * Real.cos (r * Real.pi) ^ 2 - 1 * Real.cos (r * Real.pi) ^ 2 := by
            rw [h2_mul, hhalf_mul]
      _ = 5 * Real.cos (r * Real.pi) ^ 2 := by ring
  rw [hlhs, hrhs]
  have hsin : 0 < Real.sin (r * Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hr_pos Real.pi_pos)
      (mul_lt_of_lt_one_left Real.pi_pos hr_lt)
  have hcos_sq : Real.cos (r * Real.pi) ^ 2 < 1 := by
    have h1 := Real.sin_sq_add_cos_sq (r * Real.pi)
    nlinarith [sq_pos_of_pos hsin]
  linarith

end CounterexampleOutsideIoo

end Papers.arxiv_2402_17597
