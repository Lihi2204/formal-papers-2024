module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Kuznetsov, Nikolay Poluyanenko,
   Emanuele Frontoni, Marco Arnesano, Oleksii Smirnov, "Evolutionary Approach to S-box
   Generation: Optimizing Nonlinear Substitutions in Symmetric Ciphers", arXiv:2407.03510,
   https://arxiv.org/abs/2407.03510. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.MvPolynomial.MonomialOrder
public import Papers.arxiv_2407_03510.CryptographicProperties
public import TauCeti.Data.Finsupp.MonomialOrder.DegRevLex
public import TauCeti.RingTheory.MvPolynomial.Groebner.Reduced

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Algebraic Immunity, DegRevLex Reduced Gröbner Bases, and Source Discrepancy Witnesses

Formalizes the algebraic-immunity theory from Section 3.1 (`paper.md:89-121`) and Section 3.2
(`paper.md:127`) of `arXiv:2407.03510`, reusing `TauCeti.MonomialOrder.degRevLex`,
`MonomialOrder.IsReducedGroebnerBasis`, and `Cslib.BitString.boolIdeal`.

## Main results

- `Papers.arxiv_2407_03510.sboxBooleanIdeal_eq_annihilatorIdeal` and
  `Papers.arxiv_2407_03510.algebraicImmunity_eq_minAnnihilatorDegree`: proves that the Boolean
  ideal `I(S) = ⟨y_j - f_j(x)⟩` in `𝔽₂[x, y] / ⟨x_i² - x_i, y_j² - y_j⟩` equals the annihilator
  ideal `Ann(f_S)` of the graph indicator `f_S(x, y) = 1 ↔ S(x) = y`, so
  `AI(S) = min {deg(g) : g ∈ Ann(f_S) \ {0}}` (`paper.md:107-121`, [40, 41]).
- `Papers.arxiv_2407_03510.algebraicImmunity_eq_degRevLex_reducedGroebnerBasis`: proves that
  `AI(S)` equals the minimum total degree among non-field-equation elements of the unique reduced
  monic `degRevLex` Gröbner basis of `sboxLiftedIdeal S` (`paper.md:103`, [39]).
- `Papers.arxiv_2407_03510.invSBox_algebraicImmunity_le_two`: proves that every finite-field
  inversion S-box over `K ≅ 𝔽₂ⁿ` (`n ≥ 1`, including AES at `n = 8`) satisfies `AI(S) ≤ 2`
  (`paper.md:127`).
- `Papers.arxiv_2407_03510.cubicSBox3`: concrete bijective `3 × 3` cubic power S-box
  (`x ↦ x³` in `𝔽₈`) with `NL = 2`, `δ = 2`, `deg = 2`, and `AI = 2`.
- `Papers.arxiv_2407_03510.literalGraphIndicator_annihilator_counterexample`: compiling
  counterexample showing the literal `∀ i, j` quantifier printed in `paper.md:111` gives minimum
  annihilator degree `1 ≠ 2 = AI(cubicSBox3)`.
- `Papers.arxiv_2407_03510.rawPolyIdeal_degree_counterexample`: compiling counterexample on
  `and3SBox : SBox 3 1` showing that omitting the field equations `x_i² - x_i, y_j² - y_j` from
  `I(S)` (`paper.md:95-100`) yields minimum polynomial degree `3 ≠ 2 = AI(and3SBox)`.
-/

public section

namespace Papers.arxiv_2407_03510

open Finset MvPolynomial
open scoped MonomialOrder

private theorem totalDegree_sum_le' {σ R ι : Type*} [CommSemiring R] {s : Finset ι}
    {f : ι → MvPolynomial σ R} {d : ℕ} (hf : ∀ i ∈ s, (f i).totalDegree ≤ d) :
    (∑ i ∈ s, f i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private theorem charTwo_two_eq_zero' {K : Type*} [Semiring K] [Algebra (ZMod 2) K] :
    (2 : K) = 0 := by
  have hchar : (2 : ZMod 2) = 0 := by decide
  calc
    (2 : K) = algebraMap (ZMod 2) K 2 := (map_ofNat (algebraMap (ZMod 2) K) 2).symm
    _ = algebraMap (ZMod 2) K 0 := by rw [hchar]
    _ = 0 := map_zero _

/-! ### 1. Evaluation Algebra Homomorphism and Lifted Ideal Preimage -/

/-- Evaluation `𝔽₂`-algebra homomorphism from `𝔽₂[x₁, ..., xₖ]` to Boolean functions
`(Fin k → ZMod 2) → ZMod 2`. -/
noncomputable def evalBoolHom (k : ℕ) :
    MvPolynomial (Fin k) (ZMod 2) →ₐ[ZMod 2] ((Fin k → ZMod 2) → ZMod 2) :=
  MvPolynomial.aeval fun i (x : Fin k → ZMod 2) ↦ x i

/-- Pointwise evaluation of `evalBoolHom`. -/
@[simp]
theorem evalBoolHom_apply {k : ℕ} (p : MvPolynomial (Fin k) (ZMod 2)) (x : Fin k → ZMod 2) :
    evalBoolHom k p x = MvPolynomial.eval x p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [evalBoolHom]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Pi.mul_apply, hp, MvPolynomial.eval_mul, MvPolynomial.eval_X]
    simp [evalBoolHom]

/-- `evalBoolHom k` is surjective, with right inverse `anfPoly`. -/
theorem evalBoolHom_surjective (k : ℕ) : Function.Surjective (evalBoolHom k) := by
  intro f
  refine ⟨anfPoly f, ?_⟩
  ext x
  simp

/-- The kernel of `evalBoolHom k` equals `fieldIdeal k` (`Cslib.BitString.boolIdeal`). -/
theorem ker_evalBoolHom_eq_fieldIdeal (k : ℕ) :
    RingHom.ker (evalBoolHom k).toRingHom = fieldIdeal k := by
  ext p
  change p ∈ RingHom.ker (evalBoolHom k).toRingHom ↔
    p ∈ Cslib.BitString.boolIdeal (Fin k) (ZMod 2)
  rw [RingHom.mem_ker, ← Cslib.BitString.ker_evalCubeHom, RingHom.mem_ker]
  constructor
  · intro hp
    ext y
    have hx : evalBoolHom k p ((f2EquivBitString k).symm y) = 0 := by
      simpa using congrFun hp ((f2EquivBitString k).symm y)
    rw [evalBoolHom_apply] at hx
    simpa [Cslib.BitString.evalCubeHom_apply, bitPoint_eq_f2EquivBitString_symm] using hx
  · intro hp
    ext x
    have hy := congrFun hp (f2EquivBitString k x)
    rw [Cslib.BitString.evalCubeHom_apply, bitPoint_f2EquivBitString] at hy
    simpa [evalBoolHom_apply] using hy

/-- Evaluating the `j`-th polynomial generator `sboxGenPoly S j` produces `sboxRelationFunc S j`.
-/
theorem evalBoolHom_sboxGenPoly {n m : ℕ} (S : SBox n m) (j : Fin m) :
    evalBoolHom (n + m) (sboxGenPoly S j) = sboxRelationFunc S j := by
  ext z
  rw [evalBoolHom_apply, sboxGenPoly_eq, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_rename,
    eval_anfPoly, sboxRelationFunc_apply, splitInputOutput_snd]
  have h1 : z ∘ Fin.castAdd m = (splitInputOutput n m z).1 := by
    ext i
    simp
  rw [h1]

/-- A polynomial `p ∈ 𝔽₂[x, y]` lies in `sboxLiftedIdeal S` if and only if its Boolean function
evaluation lies in `sboxBooleanIdeal S`. -/
theorem mem_sboxLiftedIdeal_iff_eval_mem {n m : ℕ} (S : SBox n m)
    {p : MvPolynomial (Fin (n + m)) (ZMod 2)} :
    p ∈ sboxLiftedIdeal S ↔ evalBoolHom (n + m) p ∈ sboxBooleanIdeal S := by
  have hmap : Ideal.map (evalBoolHom (n + m)).toRingHom (sboxPolyIdeal S) = sboxBooleanIdeal S := by
    rw [sboxPolyIdeal_eq_span, sboxBooleanIdeal_eq_span, Ideal.map_span]
    congr 1
    ext f
    simp only [Set.mem_image, Set.mem_range, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    constructor
    · rintro ⟨q, ⟨j, rfl⟩, rfl⟩
      exact ⟨j, (evalBoolHom_sboxGenPoly S j).symm⟩
    · rintro ⟨j, rfl⟩
      exact ⟨sboxGenPoly S j, ⟨j, rfl⟩, evalBoolHom_sboxGenPoly S j⟩
  rw [sboxLiftedIdeal_eq_sup]
  constructor
  · intro hp
    rcases Submodule.mem_sup.mp hp with ⟨p₁, hp₁, p₂, hp₂, rfl⟩
    rw [map_add]
    have h1 : evalBoolHom (n + m) p₁ ∈ sboxBooleanIdeal S := by
      rw [← hmap]
      exact Ideal.mem_map_of_mem _ hp₁
    have h2 : evalBoolHom (n + m) p₂ = 0 := by
      rw [← ker_evalBoolHom_eq_fieldIdeal] at hp₂
      exact hp₂
    rw [h2, add_zero]
    exact h1
  · intro hp
    rw [← hmap] at hp
    have hsurj : Function.Surjective (evalBoolHom (n + m)).toRingHom :=
      evalBoolHom_surjective (n + m)
    obtain ⟨q, hq, hqp⟩ := (Ideal.mem_map_iff_of_surjective _ hsurj).mp hp
    have hsub : p - q ∈ fieldIdeal (n + m) := by
      rw [← ker_evalBoolHom_eq_fieldIdeal, RingHom.mem_ker]
      change evalBoolHom (n + m) (p - q) = 0
      rw [map_sub]
      have hqp' : evalBoolHom (n + m) q = evalBoolHom (n + m) p := hqp
      rw [hqp', sub_self]
    have hdecomp : p = q + (p - q) := by ring
    rw [hdecomp]
    exact Submodule.add_mem_sup hq hsub

/-! ### 2. Ideal–Annihilator Bridge Theorem (`paper.md:107-121`) -/

/-- `graphIndicator S` factors as `∏ j : Fin m, (1 - sboxRelationFunc S j)` in the Boolean ring.
-/
theorem graphIndicator_eq_prod {n m : ℕ} (S : SBox n m) :
    graphIndicator S = ∏ j : Fin m, (1 - sboxRelationFunc S j) := by
  ext z
  rw [graphIndicator_apply, Finset.prod_apply]
  by_cases h : S (splitInputOutput n m z).1 = (splitInputOutput n m z).2
  · rw [ite_eq_left h]
    symm
    refine Finset.prod_eq_one fun j _ ↦ ?_
    simp [sboxRelationFunc_apply, h]
  · rw [ite_eq_right h]
    have hex : ∃ j : Fin m, S (splitInputOutput n m z).1 j ≠ (splitInputOutput n m z).2 j := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    obtain ⟨j, hj⟩ := hex
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    simp only [Pi.sub_apply, Pi.one_apply, sboxRelationFunc_apply]
    rcases zmod2_eq_zero_or_one (S (splitInputOutput n m z).1 j) with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one ((splitInputOutput n m z).2 j) with h2 | h2
    · exact absurd (h1.trans h2.symm) hj
    · simp [h1, h2]
    · simp [h1, h2]
    · exact absurd (h1.trans h2.symm) hj

/-- **Ideal–Annihilator Bridge (`paper.md:107-121`, [40, 41])**: the Boolean ideal `I(S)`
generated by `{y_j - f_j(x)}` equals the annihilator ideal `Ann(f_S)` of the graph indicator
`f_S(x, y) = 1 ↔ S(x) = y`. -/
theorem sboxBooleanIdeal_eq_annihilatorIdeal {n m : ℕ} (S : SBox n m) :
    sboxBooleanIdeal S = annihilatorIdeal (graphIndicator S) := by
  apply le_antisymm
  · rw [sboxBooleanIdeal_eq_span, Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, mem_annihilatorIdeal_iff]
    ext z
    simp only [Pi.mul_apply, sboxRelationFunc_apply, graphIndicator_apply, Pi.zero_apply]
    by_cases h : S (splitInputOutput n m z).1 = (splitInputOutput n m z).2
    · simp [h]
    · simp [h]
  · intro g hg
    rw [mem_annihilatorIdeal_iff] at hg
    have hprod_mem : ∀ s : Finset (Fin m),
        1 - ∏ j ∈ s, (1 - sboxRelationFunc S j) ∈ sboxBooleanIdeal S := by
      intro s
      induction s using Finset.cons_induction with
      | empty =>
        simp
      | cons j s hjs ih =>
        rw [Finset.prod_cons]
        have hrj : sboxRelationFunc S j ∈ sboxBooleanIdeal S := by
          rw [sboxBooleanIdeal_eq_span]
          exact Ideal.subset_span ⟨j, rfl⟩
        have hdecomp :
            1 - (1 - sboxRelationFunc S j) * (∏ k ∈ s, (1 - sboxRelationFunc S k)) =
              sboxRelationFunc S j * (∏ k ∈ s, (1 - sboxRelationFunc S k)) +
                (1 - ∏ k ∈ s, (1 - sboxRelationFunc S k)) := by ring
        rw [hdecomp]
        exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hrj) ih
    have h1sub : 1 - graphIndicator S ∈ sboxBooleanIdeal S := by
      rw [graphIndicator_eq_prod]
      exact hprod_mem Finset.univ
    have hgeq : g = g * (1 - graphIndicator S) := by
      calc
        g = g * 1 - g * graphIndicator S := by rw [mul_one, hg, sub_zero]
        _ = g * (1 - graphIndicator S) := by ring
    rw [hgeq]
    exact Ideal.mul_mem_left _ g h1sub

/-- **Algebraic Immunity Bridge (`paper.md:116-120`, [40, 41])**: `AI(S)` equals the minimum
algebraic degree of nonzero annihilators of the graph indicator `f_S`. -/
theorem algebraicImmunity_eq_minAnnihilatorDegree {n m : ℕ} (S : SBox n m) :
    algebraicImmunity S = minAnnihilatorDegree (graphIndicator S) := by
  rw [algebraicImmunity_eq_minIdealBoolDegree, minAnnihilatorDegree_eq_minIdealBoolDegree,
    sboxBooleanIdeal_eq_annihilatorIdeal]

/-- For `1 ≤ m`, `sboxBooleanIdeal S` contains a nonzero element (`y_0 - f_0(x)`). -/
theorem exists_ne_zero_mem_sboxBooleanIdeal {n m : ℕ} (hm : 1 ≤ m) (S : SBox n m) :
    ∃ g ∈ sboxBooleanIdeal S, g ≠ 0 := by
  let j₀ : Fin m := ⟨0, hm⟩
  refine ⟨sboxRelationFunc S j₀, ?_, ?_⟩
  · rw [sboxBooleanIdeal_eq_span]
    exact Ideal.subset_span ⟨j₀, rfl⟩
  · intro h0
    let z := (splitInputOutput n m).symm (0, fun j ↦ S 0 j + 1)
    have hz := congrFun h0 z
    simp only [sboxRelationFunc_apply, Equiv.apply_symm_apply, Pi.zero_apply, z] at hz
    have h1 : (1 : ZMod 2) = 0 := by
      have : S 0 j₀ + 1 - S 0 j₀ = 1 := by ring
      rwa [this] at hz
    exact one_ne_zero h1

/-- Every nonzero Boolean function in `sboxBooleanIdeal S` upper-bounds `algebraicImmunity S`. -/
theorem algebraicImmunity_le_of_mem {n m : ℕ} {S : SBox n m}
    {g : (Fin (n + m) → ZMod 2) → ZMod 2} (hg : g ∈ sboxBooleanIdeal S) (hg0 : g ≠ 0) :
    algebraicImmunity S ≤ boolAlgDegree g := by
  rw [algebraicImmunity_eq_minIdealBoolDegree, minIdealBoolDegree_eq_sInf]
  exact Nat.sInf_le ⟨g, hg, hg0, rfl⟩

/-- For `1 ≤ m`, `algebraicImmunity S` is attained by some nonzero element of `sboxBooleanIdeal S`.
-/
theorem exists_mem_sboxBooleanIdeal_boolAlgDegree_eq {n m : ℕ} (hm : 1 ≤ m) (S : SBox n m) :
    ∃ g ∈ sboxBooleanIdeal S, g ≠ 0 ∧ boolAlgDegree g = algebraicImmunity S := by
  obtain ⟨g₀, hg₀, hg₀0⟩ := exists_ne_zero_mem_sboxBooleanIdeal hm S
  have hne : {d : ℕ | ∃ g ∈ sboxBooleanIdeal S, g ≠ 0 ∧ boolAlgDegree g = d}.Nonempty :=
    ⟨boolAlgDegree g₀, g₀, hg₀, hg₀0, rfl⟩
  rw [algebraicImmunity_eq_minIdealBoolDegree, minIdealBoolDegree_eq_sInf]
  exact Nat.sInf_mem hne

/-- For every `n × m` S-box with `1 ≤ m`, `1 ≤ AI(S)`. -/
theorem one_le_algebraicImmunity {n m : ℕ} (hm : 1 ≤ m) (S : SBox n m) :
    1 ≤ algebraicImmunity S := by
  obtain ⟨g, hg, hg0, hdeg⟩ := exists_mem_sboxBooleanIdeal_boolAlgDegree_eq hm S
  rw [← hdeg]
  by_contra hlt
  have h0 : (anfPoly g).totalDegree = 0 := by
    rw [← boolAlgDegree_eq_totalDegree]
    omega
  have hconst : anfPoly g = MvPolynomial.C ((anfPoly g).coeff 0) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
  let c := (anfPoly g).coeff 0
  have hgeval : ∀ z, g z = c := fun z ↦ by
    rw [← eval_anfPoly g z, hconst, MvPolynomial.eval_C]
  rw [sboxBooleanIdeal_eq_annihilatorIdeal, mem_annihilatorIdeal_iff] at hg
  let z₀ := (splitInputOutput n m).symm (0, S 0)
  have hz₀ := congrFun hg z₀
  simp only [Pi.mul_apply, graphIndicator_apply, Equiv.apply_symm_apply, ite_true, mul_one,
    Pi.zero_apply, z₀] at hz₀
  have hc0 : c = 0 := by rw [← hgeval z₀, hz₀]
  apply hg0
  ext z
  rw [hgeval z, hc0, Pi.zero_apply]

/-! ### 3. Low Algebraic Immunity of Finite-Field Inversion S-Boxes (`paper.md:127`) -/

/-- Every finite-field inversion S-box over `K ≅ 𝔽₂ⁿ` (including AES at `n = 8`) has
algebraic immunity at most `2`, witnessed by the Frobenius-quadratic relation `x² · y + x = 0`
(`paper.md:127`). -/
theorem invSBox_algebraicImmunity_le_two {n : ℕ} {K : Type*} [Field K]
    [Algebra (ZMod 2) K] (e : K ≃ₗ[ZMod 2] (Fin n → ZMod 2)) :
    algebraicImmunity (invSBox e) ≤ 2 := by
  have he1 : e 1 ≠ 0 := by
    intro h
    have h1 := e.injective (h.trans (map_zero e).symm)
    exact one_ne_zero h1
  obtain ⟨j₀, hj₀ne⟩ : ∃ j₀ : Fin n, e 1 j₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact he1 (funext hall)
  let g : (Fin (n + n) → ZMod 2) → ZMod 2 := fun z ↦
    e ((e.symm (splitInputOutput n n z).1) ^ 2 * e.symm (splitInputOutput n n z).2 +
      e.symm (splitInputOutput n n z).1) j₀
  have hadd_self : ∀ u : K, u + u = 0 := fun u ↦ by
    have := mul_eq_zero_of_left (charTwo_two_eq_zero' (K := K)) u
    rwa [two_mul] at this
  have hmem : g ∈ sboxBooleanIdeal (invSBox e) := by
    rw [sboxBooleanIdeal_eq_annihilatorIdeal, mem_annihilatorIdeal_iff]
    ext z
    simp only [Pi.mul_apply, graphIndicator_apply, Pi.zero_apply]
    by_cases h : invSBox e (splitInputOutput n n z).1 = (splitInputOutput n n z).2
    · rw [ite_eq_left h, mul_one]
      simp only [g, ← h, invSBox_apply, LinearEquiv.symm_apply_apply]
      set u : K := e.symm (splitInputOutput n n z).1
      have hrel : u ^ 2 * u⁻¹ + u = 0 := by
        by_cases hu : u = 0
        · simp [hu]
        · rw [sq, mul_assoc, mul_inv_cancel₀ hu, mul_one, hadd_self]
      rw [hrel, map_zero, Pi.zero_apply]
    · rw [ite_eq_right h, mul_zero]
  have hg0 : g ≠ 0 := by
    intro h0
    let z₀ := (splitInputOutput n n).symm (e 1, 0)
    have hz₀ := congrFun h0 z₀
    simp only [g, Equiv.apply_symm_apply, LinearEquiv.symm_apply_apply, map_zero, mul_zero,
      zero_add, Pi.zero_apply, z₀] at hz₀
    exact hj₀ne hz₀
  have hdeg : boolAlgDegree g ≤ 2 := by
    rw [boolAlgDegree_le_iff_mem_reedMuller, Cslib.Code.mem_reedMuller]
    let b : Fin n → K := fun i ↦ e.symm (Pi.single i 1)
    let P : MvPolynomial (Fin (n + n)) (ZMod 2) :=
      (∑ i : Fin n, ∑ j : Fin n,
          MvPolynomial.C (e (b i ^ 2 * b j) j₀) *
            MvPolynomial.X (Fin.castAdd n i) * MvPolynomial.X (Fin.natAdd n j)) +
        ∑ i : Fin n, MvPolynomial.C (e (b i) j₀) * MvPolynomial.X (Fin.castAdd n i)
    refine ⟨P, ?_, ?_⟩
    · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine totalDegree_sum_le' fun i _ ↦ totalDegree_sum_le' fun j _ ↦ ?_
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have h1 : (MvPolynomial.C (e (b i ^ 2 * b j) j₀) *
            MvPolynomial.X (Fin.castAdd n i) :
              MvPolynomial (Fin (n + n)) (ZMod 2)).totalDegree ≤ 1 :=
          (MvPolynomial.totalDegree_mul _ _).trans (by simp)
        have h2 : (MvPolynomial.X (Fin.natAdd n j) :
            MvPolynomial (Fin (n + n)) (ZMod 2)).totalDegree = 1 := MvPolynomial.totalDegree_X _
        omega
      · refine totalDegree_sum_le' fun i _ ↦ ?_
        exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
    · ext z
      have hexp : ∀ v : Fin n → ZMod 2, e.symm v = ∑ i : Fin n, v i • b i := by
        intro v
        have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : ZMod 2) := by
          ext k
          simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hv]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul]
      have hsq_add : ∀ u v : K, (u + v) ^ 2 = u ^ 2 + v ^ 2 := fun u v ↦ by
        calc
          (u + v) ^ 2 = u ^ 2 + (u * v + u * v) + v ^ 2 := by ring
          _ = u ^ 2 + v ^ 2 := by rw [hadd_self, add_zero]
      have hsq_sum : ∀ (s : Finset (Fin n)) (f : Fin n → K),
          (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, f i ^ 2 := by
        intro s f
        induction s using Finset.cons_induction with
        | empty => simp
        | cons i s his ih =>
          rw [Finset.sum_cons, hsq_add, ih, Finset.sum_cons]
      have hsq_smul : ∀ (c : ZMod 2) (u : K), (c • u) ^ 2 = c • u ^ 2 := by
        intro c u
        rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp
      have hsq_x : (e.symm (splitInputOutput n n z).1) ^ 2 =
          ∑ i : Fin n, (splitInputOutput n n z).1 i • b i ^ 2 := by
        rw [hexp, hsq_sum]
        refine Finset.sum_congr rfl fun i _ ↦ hsq_smul _ _
      have hprod_xy :
          (e.symm (splitInputOutput n n z).1) ^ 2 * e.symm (splitInputOutput n n z).2 =
            ∑ i : Fin n, ∑ j : Fin n,
              ((splitInputOutput n n z).1 i * (splitInputOutput n n z).2 j) • (b i ^ 2 * b j) := by
        rw [hsq_x, hexp (splitInputOutput n n z).2, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_mul_smul_comm]
      have hg_eq : g z =
          (∑ i : Fin n, ∑ j : Fin n,
            ((splitInputOutput n n z).1 i * (splitInputOutput n n z).2 j) * e (b i ^ 2 * b j) j₀) +
          ∑ i : Fin n, (splitInputOutput n n z).1 i * e (b i) j₀ := by
        change e ((e.symm (splitInputOutput n n z).1) ^ 2 * e.symm (splitInputOutput n n z).2 +
          e.symm (splitInputOutput n n z).1) j₀ = _
        rw [hprod_xy, hexp (splitInputOutput n n z).1, map_add, map_sum, map_sum,
          Pi.add_apply, Finset.sum_apply, Finset.sum_apply]
        congr 1
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_sum, Finset.sum_apply]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_smul, Pi.smul_apply, smul_eq_mul]
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul, Pi.smul_apply, smul_eq_mul]
      rw [hg_eq]
      simp only [P, map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
        splitInputOutput_fst, splitInputOutput_snd]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
  exact (algebraicImmunity_le_of_mem hmem hg0).trans hdeg

/-! ### 4. DegRevLex Reduced Gröbner Basis Theorem (`paper.md:103`) -/

/-- For the graded reverse lexicographic monomial order `TauCeti.MonomialOrder.degRevLex`, the
total degree of any nonzero polynomial equals the degree of its leading monomial. -/
theorem totalDegree_eq_degRevLex_degree {k : ℕ} {p : MvPolynomial (Fin k) (ZMod 2)}
    (hp : p ≠ 0) :
    p.totalDegree = (TauCeti.MonomialOrder.degRevLex.degree p).degree := by
  apply le_antisymm
  · rw [MvPolynomial.totalDegree]
    refine Finset.sup_le fun d hd ↦ ?_
    have hle : d ≼[TauCeti.MonomialOrder.degRevLex] TauCeti.MonomialOrder.degRevLex.degree p :=
      TauCeti.MonomialOrder.degRevLex.le_degree hd
    rw [TauCeti.MonomialOrder.degRevLex_le_iff] at hle
    exact TauCeti.DegRevLex.monotone_degree hle
  · have hmem := TauCeti.MonomialOrder.degRevLex.degree_mem_support hp
    exact Finset.le_sup (f := fun s : Fin k →₀ ℕ ↦ s.sum fun _ e ↦ e) hmem

/-- For any nonzero ideal `I ⊆ 𝔽₂[x₁, ..., xₖ]` and any `degRevLex` Gröbner basis `G` of `I`,
the minimum total degree of nonzero elements of `I` equals the minimum total degree of nonzero
elements of `G`. -/
theorem min_totalDegree_eq_min_degRevLex_groebner {k : ℕ}
    {I : Ideal (MvPolynomial (Fin k) (ZMod 2))} {G : Set (MvPolynomial (Fin k) (ZMod 2))}
    (hG : TauCeti.MonomialOrder.degRevLex.IsGroebnerBasis G I) :
    sInf {d : ℕ | ∃ p ∈ I, p ≠ 0 ∧ p.totalDegree = d} =
      sInf {d : ℕ | ∃ g ∈ G, g ≠ 0 ∧ g.totalDegree = d} := by
  by_cases hI : ∃ p ∈ I, p ≠ 0
  · obtain ⟨p₀, hp₀, hp₀0⟩ := hI
    obtain ⟨g₀, hg₀, hg₀0, _⟩ := hG.exists_degree_le_degree hp₀ hp₀0
    have hneI : {d : ℕ | ∃ p ∈ I, p ≠ 0 ∧ p.totalDegree = d}.Nonempty :=
      ⟨p₀.totalDegree, p₀, hp₀, hp₀0, rfl⟩
    have hneG : {d : ℕ | ∃ g ∈ G, g ≠ 0 ∧ g.totalDegree = d}.Nonempty :=
      ⟨g₀.totalDegree, g₀, hg₀, hg₀0, rfl⟩
    apply le_antisymm
    · obtain ⟨g, hg, hg0, hdg⟩ := Nat.sInf_mem hneG
      rw [← hdg]
      exact Nat.sInf_le ⟨g, hG.subset hg, hg0, rfl⟩
    · obtain ⟨p, hp, hp0, hdp⟩ := Nat.sInf_mem hneI
      obtain ⟨g, hg, hg0, hle⟩ := hG.exists_degree_le_degree hp hp0
      have hdeg_le : g.totalDegree ≤ p.totalDegree := by
        rw [totalDegree_eq_degRevLex_degree hg0, totalDegree_eq_degRevLex_degree hp0]
        exact Finsupp.degree_mono hle
      rw [← hdp]
      have hmem : g.totalDegree ∈ {d : ℕ | ∃ g ∈ G, g ≠ 0 ∧ g.totalDegree = d} :=
        ⟨g, hg, hg0, rfl⟩
      exact (Nat.sInf_le hmem).trans hdeg_le
  · push Not at hI
    have h1 : {d : ℕ | ∃ p ∈ I, p ≠ 0 ∧ p.totalDegree = d} = ∅ := by
      ext d; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro p hp hp0 _; exact hp0 (hI p hp)
    have h2 : {d : ℕ | ∃ g ∈ G, g ≠ 0 ∧ g.totalDegree = d} = ∅ := by
      ext d; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro g hg hg0 _; exact hg0 (hI g (hG.subset hg))
    rw [h1, h2]

private theorem X_sq_eq_monomial_two {k : ℕ} (i : Fin k) :
    ((MvPolynomial.X i : MvPolynomial (Fin k) (ZMod 2)) ^ 2) =
      MvPolynomial.monomial (Finsupp.single i 2) 1 := by
  rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Leading monomial of the field equation `X i ^ 2 - X i` under `degRevLex` is `single i 2`. -/
private theorem degRevLex_degree_fieldPoly {k : ℕ} (i : Fin k) :
    TauCeti.MonomialOrder.degRevLex.degree
      ((MvPolynomial.X i : MvPolynomial (Fin k) (ZMod 2)) ^ 2 - MvPolynomial.X i) =
      Finsupp.single i 2 := by
  have h1 := X_sq_eq_monomial_two i
  have h2 : (MvPolynomial.X i : MvPolynomial (Fin k) (ZMod 2)) =
      MvPolynomial.monomial (Finsupp.single i 1) 1 := rfl
  have hlt : Finsupp.single i 1 ≺[TauCeti.MonomialOrder.degRevLex] Finsupp.single i 2 := by
    rw [TauCeti.MonomialOrder.degRevLex_lt_iff, TauCeti.DegRevLex.lt_iff]
    left
    simp
  have hsub :
      ((MvPolynomial.X i : MvPolynomial (Fin k) (ZMod 2)) ^ 2 - MvPolynomial.X i) =
        MvPolynomial.monomial (Finsupp.single i 2) 1 +
          (-MvPolynomial.monomial (Finsupp.single i 1) 1) := by
    rw [h1, h2, sub_eq_add_neg]
  rw [hsub, MonomialOrder.degree_add_of_lt]
  · simp [MonomialOrder.degree_monomial]
  · simp only [MonomialOrder.degree_neg, MonomialOrder.degree_monomial, one_ne_zero, ite_false]
    exact hlt

/-- Every element of a reduced monic `degRevLex` Gröbner basis of `sboxLiftedIdeal S` other than
the field polynomials `X i ^ 2 - X i` is square-free (lies in `restrictDegree _ 1`). -/
theorem mem_restrictDegree_of_mem_reducedGroebnerBasis {n m : ℕ} (S : SBox n m)
    {G : Set (MvPolynomial (Fin (n + m)) (ZMod 2))}
    (hG : TauCeti.MonomialOrder.degRevLex.IsReducedGroebnerBasis G (sboxLiftedIdeal S))
    {g : MvPolynomial (Fin (n + m)) (ZMod 2)} (hg : g ∈ G)
    (hnotField : ∀ i : Fin (n + m), g ≠ MvPolynomial.X i ^ 2 - MvPolynomial.X i) :
    g ∈ MvPolynomial.restrictDegree (Fin (n + m)) (ZMod 2) 1 := by
  rw [MvPolynomial.mem_restrictDegree]
  intro c hc i
  by_contra hgt
  have h2le : 2 ≤ c i := by omega
  have hsingle2_le : Finsupp.single i 2 ≤ c := by
    intro j
    by_cases hji : j = i
    · subst hji; simpa using h2le
    · rw [Finsupp.single_eq_of_ne hji]
      exact Nat.zero_le _
  let fᵢ : MvPolynomial (Fin (n + m)) (ZMod 2) := MvPolynomial.X i ^ 2 - MvPolynomial.X i
  have hfᵢ_mem : fᵢ ∈ sboxLiftedIdeal S := by
    rw [sboxLiftedIdeal_eq_sup]
    exact Ideal.mem_sup_right (Cslib.BitString.X_sq_sub_X_mem_boolIdeal (Fin (n + m)) (ZMod 2) i)
  have hfᵢ_coeff : fᵢ.coeff (Finsupp.single i 2) = 1 := by
    change (MvPolynomial.X i ^ 2 - MvPolynomial.X i :
      MvPolynomial (Fin (n + m)) (ZMod 2)).coeff (Finsupp.single i 2) = 1
    rw [MvPolynomial.coeff_sub, X_sq_eq_monomial_two i, MvPolynomial.coeff_monomial,
      ite_eq_left rfl, MvPolynomial.X, MvPolynomial.coeff_monomial, ite_eq_right (by
        intro heq; have := DFunLike.congr_fun heq i; simp at this), sub_zero]
  have hfᵢ_ne : fᵢ ≠ 0 := by
    intro h0
    have hcoeff : fᵢ.coeff (Finsupp.single i 2) = 0 := by rw [h0]; simp
    rw [hfᵢ_coeff] at hcoeff
    exact one_ne_zero hcoeff
  have hfᵢ_deg : TauCeti.MonomialOrder.degRevLex.degree fᵢ = Finsupp.single i 2 :=
    degRevLex_degree_fieldPoly i
  obtain ⟨h, hh, _, hdeg_le⟩ := hG.isGroebnerBasis.exists_degree_le_degree hfᵢ_mem hfᵢ_ne
  rw [hfᵢ_deg] at hdeg_le
  by_cases hhg : h = g
  · subst hhg
    by_cases heq_deg : TauCeti.MonomialOrder.degRevLex.degree h = Finsupp.single i 2
    · let q := h - fᵢ
      have hq_mem : q ∈ sboxLiftedIdeal S :=
        Ideal.sub_mem _ (hG.isGroebnerBasis.subset hg) hfᵢ_mem
      have hq_zero : q = 0 := by
        by_contra hq0
        obtain ⟨b, hb, _, hb_le⟩ := hG.isGroebnerBasis.exists_degree_le_degree hq_mem hq0
        have hq_deg_mem : TauCeti.MonomialOrder.degRevLex.degree q ∈ q.support :=
          TauCeti.MonomialOrder.degRevLex.degree_mem_support hq0
        have hq_ne_top : TauCeti.MonomialOrder.degRevLex.degree q ≠ Finsupp.single i 2 := by
          intro htop
          have hcoeff : q.coeff (Finsupp.single i 2) = 0 := by
            rw [MvPolynomial.coeff_sub]
            have hhc : h.coeff (Finsupp.single i 2) = 1 := by
              rw [← heq_deg]
              exact (hG.monic h hg).coeff_degree
            rw [hhc, hfᵢ_coeff, sub_self]
          exact (MvPolynomial.mem_support_iff.mp (htop ▸ hq_deg_mem)) hcoeff
        rcases Finset.mem_union.mp (MvPolynomial.support_sub _ h fᵢ hq_deg_mem) with hmem_h | hmem_f
        · have hbh : b ≠ h := by
            intro hbh
            subst hbh
            have hle1 : TauCeti.MonomialOrder.degRevLex.toSyn (Finsupp.single i 2) ≤
                TauCeti.MonomialOrder.degRevLex.toSyn (TauCeti.MonomialOrder.degRevLex.degree q) :=
              heq_deg ▸ TauCeti.MonomialOrder.degRevLex.toSyn_monotone hb_le
            have hle2 : TauCeti.MonomialOrder.degRevLex.toSyn
                (TauCeti.MonomialOrder.degRevLex.degree q) ≤
                TauCeti.MonomialOrder.degRevLex.toSyn (Finsupp.single i 2) :=
              heq_deg ▸ TauCeti.MonomialOrder.degRevLex.le_degree hmem_h
            exact hq_ne_top
              (TauCeti.MonomialOrder.degRevLex.toSyn.injective (le_antisymm hle2 hle1))
          exact hG.not_degree_le h hg _ hmem_h b hb hbh hb_le
        · have hfsupp : fᵢ.support ⊆ {Finsupp.single i 2, Finsupp.single i 1} := by
            intro d hd
            have hf_eq : fᵢ = MvPolynomial.monomial (Finsupp.single i 2) 1 -
                MvPolynomial.monomial (Finsupp.single i 1) 1 := by
              change MvPolynomial.X i ^ 2 - MvPolynomial.X i = _
              rw [X_sq_eq_monomial_two i]
              rfl
            rw [hf_eq] at hd
            rcases Finset.mem_union.mp (MvPolynomial.support_sub _ _ _ hd) with hd1 | hd2
            · exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp
                (MvPolynomial.support_monomial_subset hd1)))
            · exact Finset.mem_insert.mpr (Or.inr (MvPolynomial.support_monomial_subset hd2))
          have hq1 : TauCeti.MonomialOrder.degRevLex.degree q = Finsupp.single i 1 := by
            have := hfsupp hmem_f
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            exact this.resolve_left hq_ne_top
          rw [hq1] at hb_le
          have h12 : Finsupp.single i 1 ≤ Finsupp.single i 2 := by
            intro j
            by_cases hji : j = i
            · subst hji; simp
            · rw [Finsupp.single_eq_of_ne hji]; exact Nat.zero_le _
          have hbh := hG.eq_of_degree_le hg hb (hb_le.trans (h12.trans heq_deg.symm.le))
          subst hbh
          have h2le1 := heq_deg ▸ hb_le
          have := h2le1 i
          simp at this
      exact hnotField i (sub_eq_zero.mp hq_zero)
    · have hstrict : TauCeti.MonomialOrder.degRevLex.degree h < Finsupp.single i 2 :=
        lt_of_le_of_ne hdeg_le heq_deg
      have hlt_c : TauCeti.MonomialOrder.degRevLex.degree h < c :=
        lt_of_lt_of_le hstrict hsingle2_le
      have hsyn_lt : TauCeti.MonomialOrder.degRevLex.toSyn
          (TauCeti.MonomialOrder.degRevLex.degree h) <
          TauCeti.MonomialOrder.degRevLex.toSyn c :=
        TauCeti.MonomialOrder.degRevLex.toSyn_strictMono hlt_c
      have hsyn_le := TauCeti.MonomialOrder.degRevLex.le_degree hc
      exact not_lt_of_ge hsyn_le hsyn_lt
  · exact hG.not_degree_le g hg c hc h hh hhg (hdeg_le.trans hsingle2_le)

/-- **Existence and uniqueness of the reduced `degRevLex` Gröbner basis of `sboxLiftedIdeal S`**
(`paper.md:103`), directly from `TauCeti.RingTheory.MvPolynomial.Groebner.Reduced`. -/
theorem existsUnique_degRevLex_reducedGroebnerBasis {n m : ℕ} (S : SBox n m) :
    ∃! G : Set (MvPolynomial (Fin (n + m)) (ZMod 2)),
      TauCeti.MonomialOrder.degRevLex.IsReducedGroebnerBasis G (sboxLiftedIdeal S) :=
  TauCeti.MonomialOrder.degRevLex.existsUnique_isReducedGroebnerBasis (sboxLiftedIdeal S)

/-- **DegRevLex Reduced Gröbner Basis Theorem for Algebraic Immunity (`paper.md:103`, [39])**:
For every S-box `S : 𝔽₂ⁿ → 𝔽₂ᵐ` (`1 ≤ m`) and the unique reduced monic `degRevLex` Gröbner basis
`G` of `sboxLiftedIdeal S = ⟨y_j - f_j(x), x_i² - x_i, y_j² - y_j⟩`, the algebraic immunity
`AI(S)` equals the minimum total degree among non-field-equation elements of `G`. -/
theorem algebraicImmunity_eq_degRevLex_reducedGroebnerBasis {n m : ℕ} (hm : 1 ≤ m) (S : SBox n m)
    {G : Set (MvPolynomial (Fin (n + m)) (ZMod 2))}
    (hG : TauCeti.MonomialOrder.degRevLex.IsReducedGroebnerBasis G (sboxLiftedIdeal S)) :
    algebraicImmunity S =
      sInf {d : ℕ | ∃ g ∈ G,
        (∀ i : Fin (n + m), g ≠ MvPolynomial.X i ^ 2 - MvPolynomial.X i) ∧ g.totalDegree = d} := by
  let T : Set ℕ := {d : ℕ | ∃ g ∈ G,
    (∀ i : Fin (n + m), g ≠ MvPolynomial.X i ^ 2 - MvPolynomial.X i) ∧ g.totalDegree = d}
  obtain ⟨f₀, hf₀, hf₀0, hf₀deg⟩ := exists_mem_sboxBooleanIdeal_boolAlgDegree_eq hm S
  have hp₀_mem : anfPoly f₀ ∈ sboxLiftedIdeal S := by
    rw [mem_sboxLiftedIdeal_iff_eval_mem]
    have hev : evalBoolHom (n + m) (anfPoly f₀) = f₀ := by ext z; simp
    rwa [hev]
  have hp₀_ne : anfPoly f₀ ≠ 0 := by
    intro h; exact hf₀0 (anfPoly_eq_zero_iff.mp h)
  obtain ⟨g₀, hg₀, hg₀0, hdeg_le₀⟩ := hG.isGroebnerBasis.exists_degree_le_degree hp₀_mem hp₀_ne
  have hg₀_notField : ∀ i : Fin (n + m), g₀ ≠ MvPolynomial.X i ^ 2 - MvPolynomial.X i := by
    intro i hi
    rw [hi, degRevLex_degree_fieldPoly] at hdeg_le₀
    have hmem_supp := TauCeti.MonomialOrder.degRevLex.degree_mem_support hp₀_ne
    have hred_all := anfPoly_mem_restrictDegree f₀
    rw [MvPolynomial.mem_restrictDegree] at hred_all
    have hred := hred_all _ hmem_supp i
    have h2le := hdeg_le₀ i
    simp at h2le
    omega
  have hT_ne : T.Nonempty := ⟨g₀.totalDegree, g₀, hg₀, hg₀_notField, rfl⟩
  apply le_antisymm
  · obtain ⟨g, hg, hnotF, hdg⟩ := Nat.sInf_mem hT_ne
    have hg_red : g ∈ MvPolynomial.restrictDegree (Fin (n + m)) (ZMod 2) 1 :=
      mem_restrictDegree_of_mem_reducedGroebnerBasis S hG hg hnotF
    let f : (Fin (n + m) → ZMod 2) → ZMod 2 := evalBoolHom (n + m) g
    have hf_mem : f ∈ sboxBooleanIdeal S :=
      (mem_sboxLiftedIdeal_iff_eval_mem S).mp (hG.isGroebnerBasis.subset hg)
    have hganf : g = anfPoly f :=
      eq_anfPoly_of_mem_restrictDegree hg_red (fun z ↦ (evalBoolHom_apply g z).symm)
    have hf0 : f ≠ 0 := by
      intro h0
      rw [h0, anfPoly_zero] at hganf
      exact hG.ne_zero g hg hganf
    have hdeg_f : boolAlgDegree f = g.totalDegree := by
      rw [boolAlgDegree_eq_totalDegree, ← hganf]
    rw [← hdg, ← hdeg_f]
    exact algebraicImmunity_le_of_mem hf_mem hf0
  · have hdeg_le : g₀.totalDegree ≤ (anfPoly f₀).totalDegree := by
      rw [totalDegree_eq_degRevLex_degree hg₀0, totalDegree_eq_degRevLex_degree hp₀_ne]
      exact Finsupp.degree_mono hdeg_le₀
    rw [← hf₀deg, boolAlgDegree_eq_totalDegree]
    have hmem : g₀.totalDegree ∈ T := ⟨g₀, hg₀, hg₀_notField, rfl⟩
    exact (Nat.sInf_le hmem).trans hdeg_le

/-! ### 5. Concrete Bijective `3 × 3` S-Box Witness & Source-Discrepancy Counterexamples -/

/-- Concrete bijective `3 × 3` cubic power S-box `x ↦ x³` over `𝔽₈ = 𝔽₂[t] / (t³ + t + 1)`.
Used both as a non-degenerate intended-domain witness (`NL = 2, δ = 2, deg = 2, AI = 2`) and as a
bijective counterexample to the literal `∀ i, j` quantifier printed in `paper.md:111`. -/
def cubicSBox3 : SBox 3 3 := fun x j ↦
  match j with
  | ⟨0, _⟩ => x 0 + x 1 + x 2 + x 1 * x 2
  | ⟨1, _⟩ => x 1 + x 0 * x 1 + x 0 * x 2
  | ⟨2, _⟩ => x 2 + x 0 * x 1

/-- `cubicSBox3` is bijective on `𝔽₂³`. -/
theorem cubicSBox3_bijective : Function.Bijective cubicSBox3 := by
  have hinj : Function.Injective cubicSBox3 := by
    decide
  exact hinj.bijective_of_finite

/-- `cubicSBox3` is balanced. -/
theorem cubicSBox3_isBalanced : IsBalanced cubicSBox3 :=
  (isBalanced_iff_bijective cubicSBox3).mpr cubicSBox3_bijective

/-- `cubicSBox3` has optimal `3 × 3` nonlinearity `NL(cubicSBox3) = 2`. -/
theorem cubicSBox3_nonlinearity : nonlinearity cubicSBox3 = 2 := by
  have hmax : maxAbsWalsh cubicSBox3 = 4 := by
    apply le_antisymm
    · rw [maxAbsWalsh_le_iff]
      intro b hb a
      rw [walshHadamard_eq_sum]
      revert b hb a
      decide
    · have h1 : (walshHadamard cubicSBox3 ![1, 0, 0] ![1, 0, 0]).natAbs = 4 := by
        rw [walshHadamard_eq_sum]
        decide
      rw [← h1]
      exact walshHadamard_natAbs_le_maxAbsWalsh cubicSBox3 (by decide) ![1, 0, 0]
  rw [nonlinearity_eq_sub, hmax]
  norm_num

/-- `cubicSBox3` is Almost Perfect Nonlinear (APN): `δ(cubicSBox3) = 2`. -/
theorem cubicSBox3_differentialUniformity : differentialUniformity cubicSBox3 = 2 := by
  apply le_antisymm
  · rw [differentialUniformity_le_iff]
    intro a ha b
    rw [diffCount_eq_card]
    revert a ha b
    decide
  · exact two_le_differentialUniformity (by decide) cubicSBox3

/-- `cubicSBox3` has algebraic immunity `AI(cubicSBox3) = 2`. -/
theorem cubicSBox3_algebraicImmunity : algebraicImmunity cubicSBox3 = 2 := by
  apply le_antisymm
  · have hmem : sboxRelationFunc cubicSBox3 ⟨2, by decide⟩ ∈ sboxBooleanIdeal cubicSBox3 := by
      rw [sboxBooleanIdeal_eq_span]
      exact Ideal.subset_span ⟨⟨2, by decide⟩, rfl⟩
    have hne : sboxRelationFunc cubicSBox3 ⟨2, by decide⟩ ≠ 0 := by
      intro h0
      have hz := congrFun h0 ![0, 0, 0, 0, 0, 1]
      rw [sboxRelationFunc_apply, splitInputOutput_snd] at hz
      have hfst : (splitInputOutput 3 3 ![0, 0, 0, 0, 0, 1]).1 = ![0, 0, 0] := by
        ext i
        rw [splitInputOutput_fst]
        fin_cases i <;> decide
      rw [hfst] at hz
      revert hz
      decide
    have hdeg : boolAlgDegree (sboxRelationFunc cubicSBox3 ⟨2, by decide⟩) ≤ 2 := by
      rw [boolAlgDegree_le_iff_mem_reedMuller, Cslib.Code.mem_reedMuller]
      refine ⟨MvPolynomial.X 5 - MvPolynomial.X 2 - MvPolynomial.X 0 * MvPolynomial.X 1, ?_, ?_⟩
      · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
        · exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) (by simp))
        · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
      · ext z
        have hval : (MvPolynomial.eval z
            (MvPolynomial.X 5 - MvPolynomial.X 2 -
              MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 6) (ZMod 2))) =
            z 5 - z 2 - z 0 * z 1 := by simp
        rw [hval, sboxRelationFunc_apply, splitInputOutput_snd]
        have hc : cubicSBox3 (splitInputOutput 3 3 z).1 ⟨2, by decide⟩ = z 2 + z 0 * z 1 := by
          change (splitInputOutput 3 3 z).1 2 +
            (splitInputOutput 3 3 z).1 0 * (splitInputOutput 3 3 z).1 1 = z 2 + z 0 * z 1
          rw [splitInputOutput_fst, splitInputOutput_fst, splitInputOutput_fst]
          rfl
        rw [hc]
        change z 5 - z 2 - z 0 * z 1 = z 5 - (z 2 + z 0 * z 1)
        ring
    exact (algebraicImmunity_le_of_mem hmem hne).trans hdeg
  · obtain ⟨g, hg, hg0, hdeg⟩ := exists_mem_sboxBooleanIdeal_boolAlgDegree_eq (by decide) cubicSBox3
    rw [← hdeg]
    by_contra hlt
    have hle1 : boolAlgDegree g ≤ 1 := by omega
    obtain ⟨a, c, haff⟩ := mem_reedMuller_one_iff_affine.mp
      ((boolAlgDegree_le_iff_mem_reedMuller g 1).mp hle1)
    rw [sboxBooleanIdeal_eq_annihilatorIdeal, mem_annihilatorIdeal_iff] at hg
    have hsymm_eq : ∀ x : Fin 3 → ZMod 2,
        (splitInputOutput 3 3).symm (x, cubicSBox3 x) = Fin.append x (cubicSBox3 x) := by
      intro x
      ext k
      by_cases hk : k.val < 3
      · have hkeq : k = Fin.castAdd 3 ⟨k.val, hk⟩ := by ext; rfl
        rw [hkeq, splitInputOutput_symm_castAdd, Fin.append_left]
      · have hkeq : k = Fin.natAdd 3 ⟨k.val - 3, by omega⟩ := by ext; simp; omega
        rw [hkeq, splitInputOutput_symm_natAdd, Fin.append_right]
    have hgraph : ∀ x : Fin 3 → ZMod 2,
        a ⬝ᵥ Fin.append x (cubicSBox3 x) + c = 0 := by
      intro x
      have hz := congrFun hg ((splitInputOutput 3 3).symm (x, cubicSBox3 x))
      simp only [Pi.mul_apply, graphIndicator_apply, Equiv.apply_symm_apply, ite_true, mul_one,
        Pi.zero_apply] at hz
      rw [haff, hsymm_eq] at hz
      exact hz
    have hall0_dec : ∀ (a : Fin 6 → ZMod 2) (c : ZMod 2),
        (∀ x : Fin 3 → ZMod 2, a ⬝ᵥ Fin.append x (cubicSBox3 x) + c = 0) →
          a = 0 ∧ c = 0 := by
      decide
    have hall0 := hall0_dec a c hgraph
    apply hg0
    rw [haff, hall0.1, hall0.2]
    ext z
    simp

/-- **Counterexample 1 (`paper.md:111` literal quantifier discrepancy)**: For ANY S-box
`S : 𝔽₂ⁿ → 𝔽₂ᵐ` with `2 ≤ m`, the degree-1 nonzero Boolean function `y₀ + y₁` annihilates the
literal `∀ i, j` formula `literalGraphIndicator S` printed in `paper.md:111`, forcing
`minAnnihilatorDegree (literalGraphIndicator S) ≤ 1`. -/
theorem literalGraphIndicator_minAnnihilatorDegree_le_one {n m : ℕ} (hm : 2 ≤ m) (S : SBox n m) :
    minAnnihilatorDegree (literalGraphIndicator S) ≤ 1 := by
  let g : (Fin (n + m) → ZMod 2) → ZMod 2 := fun z ↦
    z (Fin.natAdd n ⟨0, by omega⟩) + z (Fin.natAdd n ⟨1, hm⟩)
  have hmem : g ∈ annihilatorIdeal (literalGraphIndicator S) := by
    rw [mem_annihilatorIdeal_iff]
    ext z
    simp only [Pi.mul_apply, literalGraphIndicator_apply, Pi.zero_apply]
    by_cases h : ∀ (i j : Fin m), S (splitInputOutput n m z).1 i = (splitInputOutput n m z).2 j
    · rw [ite_eq_left h, mul_one]
      have h0 : S (splitInputOutput n m z).1 ⟨0, by omega⟩ = z (Fin.natAdd n ⟨0, by omega⟩) := by
        have h' := h ⟨0, by omega⟩ ⟨0, by omega⟩
        rw [splitInputOutput_snd] at h'
        exact h'
      have h1 : S (splitInputOutput n m z).1 ⟨0, by omega⟩ = z (Fin.natAdd n ⟨1, hm⟩) := by
        have h' := h ⟨0, by omega⟩ ⟨1, hm⟩
        rw [splitInputOutput_snd] at h'
        exact h'
      have heq : z (Fin.natAdd n ⟨0, by omega⟩) = z (Fin.natAdd n ⟨1, hm⟩) := h0.symm.trans h1
      change z (Fin.natAdd n ⟨0, by omega⟩) + z (Fin.natAdd n ⟨1, hm⟩) = 0
      rw [heq]
      rcases zmod2_eq_zero_or_one (z (Fin.natAdd n ⟨1, hm⟩)) with hval | hval
      · rw [hval]; decide
      · rw [hval]; decide
    · rw [ite_eq_right h, mul_zero]
  have hg0 : g ≠ 0 := by
    intro h0
    let z₀ : Fin (n + m) → ZMod 2 := Pi.single (Fin.natAdd n ⟨0, by omega⟩) 1
    have hz₀ := congrFun h0 z₀
    have hne_idx : (Fin.natAdd n (⟨1, hm⟩ : Fin m)) ≠ Fin.natAdd n ⟨0, by omega⟩ := by
      intro heq
      have hval := congrArg Fin.val heq
      simp at hval
    have hval1 : z₀ (Fin.natAdd n ⟨0, by omega⟩) = 1 := Pi.single_eq_same _ _
    have hval2 : z₀ (Fin.natAdd n ⟨1, hm⟩) = 0 := Pi.single_eq_of_ne hne_idx _
    change z₀ (Fin.natAdd n ⟨0, by omega⟩) + z₀ (Fin.natAdd n ⟨1, hm⟩) = 0 at hz₀
    rw [hval1, hval2, add_zero] at hz₀
    exact one_ne_zero hz₀
  have hdeg : boolAlgDegree g ≤ 1 := by
    rw [boolAlgDegree_le_iff_mem_reedMuller, Cslib.Code.mem_reedMuller]
    refine ⟨MvPolynomial.X (Fin.natAdd n ⟨0, by omega⟩) +
      MvPolynomial.X (Fin.natAdd n ⟨1, hm⟩), ?_, ?_⟩
    · exact (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) (by simp))
    · ext z
      simp [g]
  rw [minAnnihilatorDegree_eq_minIdealBoolDegree, minIdealBoolDegree_eq_sInf]
  have hmem_set : boolAlgDegree g ∈
      {d : ℕ | ∃ g ∈ annihilatorIdeal (literalGraphIndicator S), g ≠ 0 ∧ boolAlgDegree g = d} :=
    ⟨g, hmem, hg0, rfl⟩
  exact (Nat.sInf_le hmem_set).trans hdeg

/-- Concrete bijective `3 × 3` counterexample showing that the literal `∀ i, j` quantifier printed
in `paper.md:111` gives `minAnnihilatorDegree (literalGraphIndicator cubicSBox3) ≤ 1 < 2 =
algebraicImmunity cubicSBox3`. -/
theorem literalGraphIndicator_annihilator_counterexample :
    minAnnihilatorDegree (literalGraphIndicator cubicSBox3) < algebraicImmunity cubicSBox3 := by
  have hle := literalGraphIndicator_minAnnihilatorDegree_le_one (by decide) cubicSBox3
  rw [cubicSBox3_algebraicImmunity]
  omega

/-- Concrete `3 × 1` S-box `S(x₀, x₁, x₂) = (x₀ x₁ x₂)` witnessing the necessity of including
field equations `x_i² - x_i, y_j² - y_j` in `I(S)` (`paper.md:95-100`). -/
def and3SBox : SBox 3 1 := fun x _ ↦ x 0 * x 1 * x 2

/-- **Counterexample 2 (`paper.md:95-100` omitted field equations)**: For `and3SBox : SBox 3 1`,
every nonzero polynomial in the raw polynomial ideal `sboxPolyIdeal and3SBox` (without field
equations) has `totalDegree ≥ 3`, whereas `algebraicImmunity and3SBox ≤ 2` (and in fact `= 2`).
-/
theorem rawPolyIdeal_degree_counterexample :
    algebraicImmunity and3SBox ≤ 2 ∧
      ∀ p ∈ sboxPolyIdeal and3SBox, p ≠ 0 → 3 ≤ p.totalDegree := by
  constructor
  · let g : (Fin (3 + 1) → ZMod 2) → ZMod 2 := fun z ↦ (1 + z 0) * z 3
    have hmem : g ∈ sboxBooleanIdeal and3SBox := by
      rw [sboxBooleanIdeal_eq_annihilatorIdeal, mem_annihilatorIdeal_iff]
      ext z
      simp only [Pi.mul_apply, graphIndicator_apply, Pi.zero_apply]
      by_cases h : and3SBox (splitInputOutput 3 1 z).1 = (splitInputOutput 3 1 z).2
      · rw [ite_eq_left h, mul_one]
        have hz3 : z 3 = z 0 * z 1 * z 2 := by
          have h0 := congrFun h 0
          have hl : and3SBox (splitInputOutput 3 1 z).1 0 = z 0 * z 1 * z 2 := by
            change (splitInputOutput 3 1 z).1 0 * (splitInputOutput 3 1 z).1 1 *
              (splitInputOutput 3 1 z).1 2 = z 0 * z 1 * z 2
            rw [splitInputOutput_fst, splitInputOutput_fst, splitInputOutput_fst]
            rfl
          have hr : (splitInputOutput 3 1 z).2 0 = z 3 := by
            rw [splitInputOutput_snd]
            rfl
          rw [hl, hr] at h0
          exact h0.symm
        change (1 + z 0) * z 3 = 0
        rw [hz3]
        rcases zmod2_eq_zero_or_one (z 0) with h0 | h1
        · rw [h0]; simp
        · rw [h1]
          have h11 : (1 + 1 : ZMod 2) = 0 := by decide
          rw [h11, zero_mul]
      · rw [ite_eq_right h, mul_zero]
    have hg0 : g ≠ 0 := by
      intro h0
      have := congrFun h0 ![0, 0, 0, 1]
      revert this
      decide
    have hdeg : boolAlgDegree g ≤ 2 := by
      rw [boolAlgDegree_le_iff_mem_reedMuller, Cslib.Code.mem_reedMuller]
      refine ⟨(1 + MvPolynomial.X 0) * MvPolynomial.X 3, ?_, ?_⟩
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have h1 : (1 + MvPolynomial.X 0 : MvPolynomial (Fin 4) (ZMod 2)).totalDegree ≤ 1 :=
          (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) (by simp))
        have h2 : (MvPolynomial.X 3 : MvPolynomial (Fin 4) (ZMod 2)).totalDegree = 1 :=
          MvPolynomial.totalDegree_X _
        omega
      · ext z
        simp [g]
    exact (algebraicImmunity_le_of_mem hmem hg0).trans hdeg
  · intro p hp hp0
    have hgen : sboxGenPoly and3SBox 0 =
        MvPolynomial.X 3 - MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 := by
      rw [sboxGenPoly_eq]
      have hanf : anfPoly (fun x : Fin 3 → ZMod 2 ↦ and3SBox x 0) =
          MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 := by
        symm
        refine eq_anfPoly_of_mem_restrictDegree ?_ (fun x ↦ by simp [and3SBox])
        rw [MvPolynomial.mem_restrictDegree]
        intro c hc j
        have hmon : (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 :
            MvPolynomial (Fin 3) (ZMod 2)) =
            MvPolynomial.monomial
              (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1) 1 := by
          simp [MvPolynomial.X]
        rw [hmon] at hc
        have hceq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hc)
        rw [hceq]
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
        fin_cases j <;> decide
      rw [hanf]
      simp
    have hspan : sboxPolyIdeal and3SBox = Ideal.span {sboxGenPoly and3SBox 0} := by
      rw [sboxPolyIdeal_eq_span]
      congr 1
      ext q
      simp only [Set.mem_range, Set.mem_singleton_iff]
      exact ⟨fun ⟨j, hj⟩ ↦ by fin_cases j; exact hj.symm, fun h ↦ ⟨0, h.symm⟩⟩
    rw [hspan, Ideal.mem_span_singleton] at hp
    obtain ⟨q, rfl⟩ := hp
    have hq0 : q ≠ 0 := fun h ↦ hp0 (by simp [h])
    have hg0 : sboxGenPoly and3SBox 0 ≠ 0 := fun h ↦ hp0 (by simp [h])
    have hdeg_gen : (sboxGenPoly and3SBox 0).totalDegree = 3 := by
      rw [hgen]
      have hmon : (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 :
          MvPolynomial (Fin 4) (ZMod 2)) =
          MvPolynomial.monomial
            (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1) 1 := by
        simp [MvPolynomial.X]
      apply le_antisymm
      · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have h01 : (MvPolynomial.X 0 * MvPolynomial.X 1 :
            MvPolynomial (Fin 4) (ZMod 2)).totalDegree ≤ 2 :=
          (MvPolynomial.totalDegree_mul _ _).trans (by simp)
        have h2 : (MvPolynomial.X 2 : MvPolynomial (Fin 4) (ZMod 2)).totalDegree = 1 :=
          MvPolynomial.totalDegree_X _
        omega
      · let d : Fin 4 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1
        have hd_mem : d ∈ (MvPolynomial.X 3 -
            MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 :
            MvPolynomial (Fin 4) (ZMod 2)).support := by
          rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, hmon,
            MvPolynomial.coeff_monomial, ite_eq_left rfl, MvPolynomial.X,
            MvPolynomial.coeff_monomial, ite_eq_right]
          · decide
          · intro heq
            have := DFunLike.congr_fun heq 3
            simp [d] at this
        have hle := Finset.le_sup (f := fun s : Fin 4 →₀ ℕ ↦ s.sum fun _ e ↦ e) hd_mem
        have hd_sum : d.sum (fun _ e ↦ e) = 3 := by
          have : d = Finsupp.single 0 1 + (Finsupp.single 1 1 + Finsupp.single 2 1) := by
            simp [d, add_assoc]
          rw [this, Finsupp.sum_add_index' (by simp) (by simp),
            Finsupp.sum_add_index' (by simp) (by simp)]
          simp
        rw [hd_sum] at hle
        exact hle
    have hdeg_mul : (sboxGenPoly and3SBox 0 * q).totalDegree =
        (sboxGenPoly and3SBox 0).totalDegree + q.totalDegree := by
      rw [totalDegree_eq_degRevLex_degree hp0, totalDegree_eq_degRevLex_degree hg0,
        totalDegree_eq_degRevLex_degree hq0,
        TauCeti.MonomialOrder.degRevLex.degree_mul hg0 hq0, map_add]
    rw [hdeg_mul, hdeg_gen]
    omega

end Papers.arxiv_2407_03510

end
