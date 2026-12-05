module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Calderini, Alessio Caminata, Irene
   Villa, "A new multivariate primitive from CCZ equivalence", arXiv:2405.20968,
   https://arxiv.org/abs/2405.20968. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finsupp.Weight
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2405_20968.Twisting

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.RestrictSupport
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# The `Pesto` Scheme and Monomial Structure

This module formalizes Section 3.2.2–3.2.3 and
Section 4.1 of Calderini, Caminata, and Villa,
*A new multivariate primitive from CCZ equivalence* (`arXiv:2405.20968`):

- Oil and Vinegar (OV) polynomials `ovPolySubmodule` (Equation `(4)`),
  affineness in the oil variables when vinegar variables are fixed (`ovPoly_eval_affine_in_oil`),
  and exact dimension `finrank_ovPolySubmodule`.
- Definition 3: the `PestoScheme` construction, its embedding into
  `GenericCCZScheme`, polynomial-level `twistedPoly` and `publicPoly`, signing reduction to an
  affine system in the oil variables, and Remark on the role of `s` (`linearSystem_shape_iff`,
  determined / overdetermined / underdetermined linear systems).
- Section 4.1 Remark: exact monomial support of `G` (first `t` coordinates of degree $\le 2$
  with no $x_i x_j$ or $x_i y_j$ terms; last $m - t$ coordinates satisfying weighted degree
  $2 \deg_x + \deg_y \le 4$ even for dense quadratic $U$) and component-degree lower bound
  $q^t - 1$.
-/

public section

namespace Papers.arxiv_2405_20968

open MvPolynomial

section OVPolynomials

/-- The degree of a monomial `d : Fin n →₀ ℕ` in the first `k` coordinates (`i.1 < k`). -/
def headDegree {n : ℕ} (k : ℕ) (d : Fin n →₀ ℕ) : ℕ :=
  ∑ i : Fin n, if i.1 < k then d i else 0

/-- The degree of a monomial `d : Fin n →₀ ℕ` in the last `n - k` coordinates (`k ≤ i.1`). -/
def tailDegree {n : ℕ} (k : ℕ) (d : Fin n →₀ ℕ) : ℕ :=
  ∑ i : Fin n, if k ≤ i.1 then d i else 0

/-- Expansion of `headDegree` as a finite sum over `Fin n`. -/
theorem headDegree_eq_sum {n : ℕ} (k : ℕ) (d : Fin n →₀ ℕ) :
    headDegree k d = ∑ i : Fin n, if i.1 < k then d i else 0 := by
  rfl

/-- Expansion of `tailDegree` as a finite sum over `Fin n`. -/
theorem tailDegree_eq_sum {n : ℕ} (k : ℕ) (d : Fin n →₀ ℕ) :
    tailDegree k d = ∑ i : Fin n, if k ≤ i.1 then d i else 0 := by
  rfl

private lemma finsupp_degree_eq_sum {n : ℕ} (d : Fin n →₀ ℕ) :
    d.degree = ∑ i : Fin n, d i :=
  Finsupp.sum_fintype d (fun _ e ↦ e) (fun _ ↦ rfl)

private lemma finsupp_degree_single {n : ℕ} (i : Fin n) :
    (Finsupp.single i 1).degree = 1 := by
  rw [finsupp_degree_eq_sum, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Ne.symm hj]
  · intro h; exact (h (Finset.mem_univ i)).elim

private lemma finsupp_degree_mapDomain {a b : ℕ} (f : Fin a → Fin b) (d : Fin a →₀ ℕ) :
    (Finsupp.mapDomain f d).degree = d.degree := by
  change (Finsupp.mapDomain f d).sum (fun _ e ↦ e) = d.sum (fun _ e ↦ e)
  rw [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]

private lemma mvpoly_support_sub {K : Type*} [CommRing K] {σ : Type*}
    {a b : MvPolynomial σ K} {d : σ →₀ ℕ} (hd : d ∈ (a - b).support) :
    d ∈ a.support ∨ d ∈ b.support := by
  classical
  rw [sub_eq_add_neg] at hd
  have h := MvPolynomial.support_add hd
  rw [Finset.mem_union, MvPolynomial.support_neg] at h
  exact h

/-- `headDegree` and `tailDegree` partition the total degree `d.degree`. -/
theorem headDegree_add_tailDegree {n : ℕ} (k : ℕ) (d : Fin n →₀ ℕ) :
    headDegree k d + tailDegree k d = d.degree := by
  unfold headDegree tailDegree
  rw [← Finset.sum_add_distrib, finsupp_degree_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : i.1 < k
  · have hn : ¬ (k ≤ i.1) := by omega
    simp [h, hn]
  · have hge : k ≤ i.1 := by omega
    simp [h, hge]

/-- `headDegree` is additive in the exponent vector. -/
theorem headDegree_add {n : ℕ} (k : ℕ) (d₁ d₂ : Fin n →₀ ℕ) :
    headDegree k (d₁ + d₂) = headDegree k d₁ + headDegree k d₂ := by
  unfold headDegree
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp

/-- `tailDegree` is additive in the exponent vector. -/
theorem tailDegree_add {n : ℕ} (k : ℕ) (d₁ d₂ : Fin n →₀ ℕ) :
    tailDegree k (d₁ + d₂) = tailDegree k d₁ + tailDegree k d₂ := by
  unfold tailDegree
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp

/-- Predicate selecting Oil-and-Vinegar monomials in `n` variables with `v` vinegar variables
(`i.1 < v`) and `n - v` oil variables (`v ≤ i.1`): total degree `≤ 2` and oil degree `≤ 1`
(Equation `(4)`). -/
def IsOVMonomial {n : ℕ} (v : ℕ) (d : Fin n →₀ ℕ) : Prop :=
  d.degree ≤ 2 ∧ tailDegree v d ≤ 1

/-- The `K`-submodule of Oil-and-Vinegar polynomials in `n` variables with `v` vinegar variables
and `n - v` oil variables (Equation `(4)`). -/
noncomputable def ovPolySubmodule (K : Type*) [CommSemiring K] (n v : ℕ) :
    Submodule K (MvPolynomial (Fin n) K) :=
  MvPolynomial.restrictSupport K { d : Fin n →₀ ℕ | IsOVMonomial v d }

/-- Membership characterization of `ovPolySubmodule`. -/
theorem mem_ovPolySubmodule_iff {K : Type*} [CommSemiring K] {n v : ℕ}
    (p : MvPolynomial (Fin n) K) :
    p ∈ ovPolySubmodule K n v ↔ ∀ d ∈ p.support, d.degree ≤ 2 ∧ tailDegree v d ≤ 1 := by
  rw [ovPolySubmodule, MvPolynomial.mem_restrictSupport_iff]
  rfl

/-- Every OV polynomial has total degree at most `2`. -/
theorem ovPolySubmodule_le_restrictTotalDegree (K : Type*) [CommSemiring K] (n v : ℕ) :
    ovPolySubmodule K n v ≤ MvPolynomial.restrictTotalDegree (Fin n) K 2 := by
  intro p hp
  rw [MvPolynomial.mem_restrictTotalDegree, MvPolynomial.totalDegree]
  rw [mem_ovPolySubmodule_iff] at hp
  exact Finset.sup_le fun d hd ↦ (hp d hd).1

/-- Fixing the `v` vinegar variables, every OV polynomial evaluates to an affine function of the
`n - v` oil variables (Section 3.2.2). -/
theorem ovPoly_eval_affine_in_oil {K : Type*} [Field K] {n v : ℕ} (hv : v ≤ n)
    (p : MvPolynomial (Fin n) K) (hp : p ∈ ovPolySubmodule K n v) (x_vin : Fin v → K) :
    ∃ A : (Fin (n - v) → K) →ᵃ[K] K,
      ∀ y_oil : Fin (n - v) → K,
        A y_oil = MvPolynomial.eval ((splitVecEquiv K hv).symm (x_vin, y_oil)) p := by
  classical
  rw [mem_ovPolySubmodule_iff] at hp
  have hmono : ∀ d : Fin n →₀ ℕ, tailDegree v d ≤ 1 →
      ∃ A : (Fin (n - v) → K) →ᵃ[K] K, ∀ y_oil : Fin (n - v) → K,
        A y_oil = MvPolynomial.eval ((splitVecEquiv K hv).symm (x_vin, y_oil))
          (MvPolynomial.monomial d (p.coeff d)) := by
    intro d htail
    let headProd : K := ∏ i : Fin v, x_vin i ^ d ⟨i.1, Nat.lt_of_lt_of_le i.2 hv⟩
    have hsplit_eval : ∀ y_oil : Fin (n - v) → K,
        MvPolynomial.eval ((splitVecEquiv K hv).symm (x_vin, y_oil))
          (MvPolynomial.monomial d (p.coeff d)) =
        p.coeff d * headProd *
          ∏ j : Fin (n - v), y_oil j ^ d ⟨v + j.1, by omega⟩ := by
      intro y_oil
      rw [MvPolynomial.eval_monomial,
        Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
        mul_assoc]
      congr 1
      let e : Fin v ⊕ Fin (n - v) ≃ Fin n :=
        { toFun := Sum.elim (fun i ↦ ⟨i.1, Nat.lt_of_lt_of_le i.2 hv⟩)
            (fun j ↦ ⟨v + j.1, by omega⟩)
          invFun := fun k ↦ if h : k.1 < v then Sum.inl ⟨k.1, h⟩
            else Sum.inr ⟨k.1 - v, by omega⟩
          left_inv := fun s ↦ by
            cases s with
            | inl i => simp [i.2]
            | inr j =>
              have hn : ¬ (v + j.1 < v) := by omega
              simp only [Sum.elim_inr, hn, ↓reduceDIte]
              congr 1; exact Fin.ext (by dsimp only; omega)
          right_inv := fun k ↦ by
            dsimp only
            split_ifs with h
            · rfl
            · exact Fin.ext (by dsimp only [Sum.elim_inr]; omega) }
      rw [← Equiv.prod_comp e, Fintype.prod_sum_type]
      congr 1
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        change (splitVecEquiv K hv).symm (x_vin, y_oil) ⟨i.1, Nat.lt_of_lt_of_le i.2 hv⟩ ^ _ = _
        rw [splitVecEquiv_symm_apply_lt K hv (x_vin, y_oil) ⟨i.1, Nat.lt_of_lt_of_le i.2 hv⟩ i.2]
        rfl
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        change (splitVecEquiv K hv).symm (x_vin, y_oil) ⟨v + j.1, by omega⟩ ^ _ = _
        have hge : ¬ ((⟨v + j.1, by omega⟩ : Fin n).1 < v) := by dsimp only; omega
        rw [splitVecEquiv_symm_apply_ge K hv (x_vin, y_oil) ⟨v + j.1, by omega⟩ hge]
        congr 1
        exact congrArg y_oil (Fin.ext (by dsimp only; omega))
    by_cases hzero : tailDegree v d = 0
    · refine ⟨AffineMap.const K _ (p.coeff d * headProd), fun y_oil ↦ ?_⟩
      rw [AffineMap.const_apply, hsplit_eval]
      have hall : ∀ j : Fin (n - v), d ⟨v + j.1, by omega⟩ = 0 := by
        intro j
        have hle : d ⟨v + j.1, by omega⟩ ≤ tailDegree v d := by
          unfold tailDegree
          have hge : v ≤ (⟨v + j.1, by omega⟩ : Fin n).1 := by dsimp only; omega
          have h1 := Finset.single_le_sum (f := fun i : Fin n ↦ if v ≤ i.1 then d i else 0)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨v + j.1, by omega⟩ : Fin n))
          simpa [hge] using h1
        omega
      simp [hall]
    · have hone : tailDegree v d = 1 := by omega
      have hex : ∃ j₀ : Fin (n - v), d ⟨v + j₀.1, by omega⟩ = 1 := by
        by_contra hall
        push Not at hall
        have h0 : tailDegree v d = 0 := by
          unfold tailDegree
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          split_ifs with hge
          · have hj : i = ⟨v + (i.1 - v), by omega⟩ := Fin.ext (by dsimp only; omega)
            have hle : d i ≤ tailDegree v d := by
              unfold tailDegree
              have h1 := Finset.single_le_sum (f := fun k : Fin n ↦ if v ≤ k.1 then d k else 0)
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
              simpa [hge] using h1
            have hne1 : d i ≠ 1 := by
              have := hall ⟨i.1 - v, by omega⟩
              rw [← hj] at this
              exact this
            omega
          · rfl
        exact hzero h0
      rcases hex with ⟨j₀, hj₀⟩
      have hother : ∀ j : Fin (n - v), j ≠ j₀ → d ⟨v + j.1, by omega⟩ = 0 := by
        intro j hj
        have hne : (⟨v + j.1, by omega⟩ : Fin n) ≠ ⟨v + j₀.1, by omega⟩ := by
          intro heq
          apply hj
          exact Fin.ext (by
            have := congrArg Fin.val heq
            dsimp only at this; omega)
        have hadd : d ⟨v + j.1, by omega⟩ + d ⟨v + j₀.1, by omega⟩ ≤ tailDegree v d := by
          unfold tailDegree
          have h1 := Finset.add_le_sum (s := Finset.univ)
            (f := fun i : Fin n ↦ if v ≤ i.1 then d i else 0)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ⟨v + j.1, by omega⟩)
            (Finset.mem_univ ⟨v + j₀.1, by omega⟩) hne
          have hge1 : v ≤ (⟨v + j.1, by omega⟩ : Fin n).1 := by dsimp only; omega
          have hge2 : v ≤ (⟨v + j₀.1, by omega⟩ : Fin n).1 := by dsimp only; omega
          simpa [hge1, hge2] using h1
        omega
      let L : (Fin (n - v) → K) →ₗ[K] K := (p.coeff d * headProd) • LinearMap.proj j₀
      refine ⟨L.toAffineMap, fun y_oil ↦ ?_⟩
      rw [hsplit_eval, Finset.prod_eq_single j₀]
      · simp [L, hj₀]
      · intro j _ hj
        simp [hother j hj]
      · intro h; exact (h (Finset.mem_univ j₀)).elim
  choose A hA using fun (d : p.support) ↦ hmono d.1 (hp d.1 d.2).2
  refine ⟨∑ d : p.support, A d, fun y_oil ↦ ?_⟩
  have hsum_apply : (∑ d : p.support, A d) y_oil = ∑ d : p.support, A d y_oil := by
    induction (Finset.univ : Finset p.support) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [hsum_apply]
  conv_rhs => rw [MvPolynomial.as_sum p, map_sum]
  rw [← Finset.sum_coe_sort p.support]
  exact Finset.sum_congr rfl fun d _ ↦ hA d y_oil

/-- Exact cardinality of the OV monomial set `{ d : Fin n →₀ ℕ | IsOVMonomial v d }` when `v ≤ n`:
equals `Nat.choose (v + 2) 2 + (n - v) * (v + 1)`. -/
theorem natCard_ovMonomials {n v : ℕ} (hv : v ≤ n) :
    Nat.card { d : Fin n →₀ ℕ // IsOVMonomial v d } =
      (v + 2).choose 2 + (n - v) * (v + 1) := by
  classical
  let S₀ := { d : Fin v →₀ ℕ // d.degree ≤ 2 }
  let S₁ := Fin (n - v) × { d : Fin v →₀ ℕ // d.degree ≤ 1 }
  let embed : Fin v → Fin n := fun i ↦ ⟨i.1, Nat.lt_of_lt_of_le i.2 hv⟩
  have hembed_inj : Function.Injective embed := fun a b h ↦
    Fin.ext (by simpa [embed] using congrArg Fin.val h)
  let oilIdx : Fin (n - v) → Fin n := fun j ↦ ⟨v + j.1, by omega⟩
  have hnotmem_oil : ∀ j : Fin (n - v), oilIdx j ∉ Set.range embed := by
    rintro j ⟨i, hi⟩
    have := congrArg Fin.val hi
    dsimp only [embed, oilIdx] at this
    omega
  have hhead_map : ∀ d : Fin v →₀ ℕ,
      (Finsupp.mapDomain embed d).degree = d.degree ∧
      tailDegree v (Finsupp.mapDomain embed d) = 0 := by
    intro d
    refine ⟨finsupp_degree_mapDomain embed d, ?_⟩
    unfold tailDegree
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    split_ifs with hge
    · rw [Finsupp.mapDomain_of_notMem_range]
      rintro ⟨i, hi⟩
      have := congrArg Fin.val hi
      dsimp only [embed] at this
      omega
    · rfl
  let restrictVin (d : Fin n →₀ ℕ) : Fin v →₀ ℕ :=
    Finsupp.onFinset Finset.univ (fun i ↦ d (embed i)) (fun _ _ ↦ Finset.mem_univ _)
  have hrestrict_deg : ∀ d : Fin n →₀ ℕ, (restrictVin d).degree = headDegree v d := by
    intro d
    have h1 : (restrictVin d).degree = ∑ i : Fin v, d (embed i) :=
      Finsupp.sum_fintype (restrictVin d) (fun _ e ↦ e) (fun _ ↦ rfl)
    rw [h1, headDegree]
    let e : Fin v ⊕ Fin (n - v) ≃ Fin n :=
      { toFun := Sum.elim embed oilIdx
        invFun := fun k ↦ if h : k.1 < v then Sum.inl ⟨k.1, h⟩
          else Sum.inr ⟨k.1 - v, by omega⟩
        left_inv := fun s ↦ by
          cases s with
          | inl i => simp [embed, i.2]
          | inr j =>
            have hn : ¬ (v + j.1 < v) := by omega
            simp only [Sum.elim_inr, oilIdx, hn, ↓reduceDIte]
            congr 1; exact Fin.ext (by dsimp only; omega)
        right_inv := fun k ↦ by
          dsimp only
          split_ifs with h
          · rfl
          · exact Fin.ext (by dsimp only [Sum.elim_inr, oilIdx]; omega) }
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    have hzero : ∑ j : Fin (n - v), (if (oilIdx j).1 < v then d (oilIdx j) else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hn : ¬ (v + j.1 < v) := by omega
      simp [oilIdx, hn]
    rw [show (∑ x : Fin (n - v), if (e (Sum.inr x)).1 < v then d (e (Sum.inr x)) else 0) = 0
      from hzero, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [e, embed, i.2]
  have hmap_restrict_of_tail0 : ∀ d : Fin n →₀ ℕ, tailDegree v d = 0 →
      Finsupp.mapDomain embed (restrictVin d) = d := by
    intro d htail
    ext k
    by_cases hk : k.1 < v
    · have hk_eq : k = embed ⟨k.1, hk⟩ := rfl
      rw [hk_eq, Finsupp.mapDomain_apply_of_injective hembed_inj]
      rfl
    · rw [Finsupp.mapDomain_of_notMem_range]
      · symm
        have hge : v ≤ k.1 := by omega
        have hle : d k ≤ tailDegree v d := by
          unfold tailDegree
          have h1 := Finset.single_le_sum (f := fun i : Fin n ↦ if v ≤ i.1 then d i else 0)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
          simpa [hge] using h1
        omega
      · rintro ⟨i, hi⟩
        have := congrArg Fin.val hi
        dsimp only [embed] at this
        omega
  have hrestrict_map : ∀ d : Fin v →₀ ℕ, restrictVin (Finsupp.mapDomain embed d) = d := by
    intro d
    ext i
    change (Finsupp.mapDomain embed d) (embed i) = d i
    exact Finsupp.mapDomain_apply_of_injective hembed_inj d i
  have htail_single : ∀ j : Fin (n - v), tailDegree v (Finsupp.single (oilIdx j) 1) = 1 := by
    intro j
    unfold tailDegree
    rw [Finset.sum_eq_single (oilIdx j)]
    · have hge : v ≤ (oilIdx j).1 := by dsimp only [oilIdx]; omega
      simp [hge]
    · intro k _ hk
      simp [Ne.symm hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hdeg_add : ∀ (a b : Fin n →₀ ℕ), (a + b).degree = a.degree + b.degree :=
    fun a b ↦ map_add Finsupp.degree a b
  have hrestrict_single : ∀ j : Fin (n - v), restrictVin (Finsupp.single (oilIdx j) 1) = 0 := by
    intro j
    ext i
    change Finsupp.single (oilIdx j) 1 (embed i) = 0
    have hne : oilIdx j ≠ embed i := fun h ↦ hnotmem_oil j ⟨i, h.symm⟩
    simp [hne]
  have hex_unique_oil : ∀ d : Fin n →₀ ℕ, tailDegree v d = 1 →
      ∃! j : Fin (n - v), d (oilIdx j) = 1 := by
    intro d htail
    have hex : ∃ j : Fin (n - v), d (oilIdx j) = 1 := by
      by_contra hall
      push Not at hall
      have h0 : tailDegree v d = 0 := by
        unfold tailDegree
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        split_ifs with hge
        · have hk : k = oilIdx ⟨k.1 - v, by omega⟩ := Fin.ext (by dsimp only [oilIdx]; omega)
          have hle : d k ≤ tailDegree v d := by
            unfold tailDegree
            have h1 := Finset.single_le_sum (f := fun i : Fin n ↦ if v ≤ i.1 then d i else 0)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
            simpa [hge] using h1
          have hne1 : d k ≠ 1 := by
            have := hall ⟨k.1 - v, by omega⟩
            rwa [← hk] at this
          omega
        · rfl
      omega
    rcases hex with ⟨j₀, hj₀⟩
    refine ⟨j₀, hj₀, fun j hj ↦ ?_⟩
    by_contra hne
    have hne' : oilIdx j ≠ oilIdx j₀ := fun h ↦ hne (Fin.ext (by
      have := congrArg Fin.val h; dsimp only [oilIdx] at this; omega))
    have hsum : d (oilIdx j) + d (oilIdx j₀) ≤ tailDegree v d := by
      unfold tailDegree
      have h1 := Finset.add_le_sum (s := Finset.univ)
        (f := fun i : Fin n ↦ if v ≤ i.1 then d i else 0)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (oilIdx j))
        (Finset.mem_univ (oilIdx j₀)) hne'
      have hg1 : v ≤ (oilIdx j).1 := by dsimp only [oilIdx]; omega
      have hg2 : v ≤ (oilIdx j₀).1 := by dsimp only [oilIdx]; omega
      simpa [hg1, hg2] using h1
    omega
  let e : (S₀ ⊕ S₁) ≃ { d : Fin n →₀ ℕ // IsOVMonomial v d } :=
    { toFun := fun s ↦ match s with
        | Sum.inl ⟨d, hd⟩ =>
          ⟨Finsupp.mapDomain embed d,
           ⟨by rw [(hhead_map d).1]; exact hd, by rw [(hhead_map d).2]; omega⟩⟩
        | Sum.inr ⟨j, ⟨d, hd⟩⟩ =>
          ⟨Finsupp.mapDomain embed d + Finsupp.single (oilIdx j) 1,
           ⟨by rw [hdeg_add, (hhead_map d).1, finsupp_degree_single]; omega,
            by rw [tailDegree_add, (hhead_map d).2, htail_single]⟩⟩
      invFun := fun ⟨d, hd⟩ ↦
        if h0 : tailDegree v d = 0 then
          Sum.inl ⟨restrictVin d, by
            have := headDegree_add_tailDegree v d
            rw [hrestrict_deg]; have := hd.1; omega⟩
        else
          have h1 : tailDegree v d = 1 := by have := hd.2; omega
          let j := (hex_unique_oil d h1).choose
          Sum.inr ⟨j, ⟨restrictVin d, by
            have := headDegree_add_tailDegree v d
            rw [hrestrict_deg]; have := hd.1; omega⟩⟩
      left_inv := fun s ↦ by
        cases s with
        | inl x =>
          rcases x with ⟨d, hd⟩
          dsimp only
          simp only [(hhead_map d).2, ↓reduceDIte]
          congr 1; exact Subtype.ext (hrestrict_map d)
        | inr y =>
          rcases y with ⟨j, ⟨d, hd⟩⟩
          dsimp only
          have htail : tailDegree v (Finsupp.mapDomain embed d + Finsupp.single (oilIdx j) 1) = 1 :=
            by rw [tailDegree_add, (hhead_map d).2, htail_single]
          have hne0 : tailDegree v (Finsupp.mapDomain embed d + Finsupp.single (oilIdx j) 1) ≠ 0 :=
            by omega
          simp only [hne0, ↓reduceDIte]
          congr 1
          have hj_eq : (hex_unique_oil _ htail).choose = j := by
            have hspec := (hex_unique_oil _ htail).choose_spec
            apply (hspec.2 j ?_).symm
            simp only [Finsupp.add_apply, Finsupp.single_eq_same]
            rw [Finsupp.mapDomain_of_notMem_range]
            exact hnotmem_oil j
          refine Prod.ext hj_eq (Subtype.ext ?_)
          dsimp only
          have hres_add : restrictVin (Finsupp.mapDomain embed d + Finsupp.single (oilIdx j) 1) =
              restrictVin (Finsupp.mapDomain embed d) +
                restrictVin (Finsupp.single (oilIdx j) 1) := by
            ext i; rfl
          rw [hres_add, hrestrict_map, hrestrict_single, add_zero]
      right_inv := fun ⟨d, hd⟩ ↦ by
        dsimp only
        by_cases h0 : tailDegree v d = 0
        · simp only [h0, ↓reduceDIte]
          exact Subtype.ext (hmap_restrict_of_tail0 d h0)
        · simp only [h0, ↓reduceDIte]
          have h1 : tailDegree v d = 1 := by have := hd.2; omega
          set j₀ := (hex_unique_oil d h1).choose
          have hj₀ : d (oilIdx j₀) = 1 := (hex_unique_oil d h1).choose_spec.1
          apply Subtype.ext
          ext k
          by_cases hk : k.1 < v
          · have hk_eq : k = embed ⟨k.1, hk⟩ := rfl
            have hne : oilIdx j₀ ≠ k := by
              intro h; have := congrArg Fin.val h; dsimp only [oilIdx] at this; omega
            rw [Finsupp.add_apply, Finsupp.single_apply,
              ite_eq_right_iff.mpr (fun h ↦ (hne h).elim),
              add_zero, hk_eq, Finsupp.mapDomain_apply_of_injective hembed_inj]
            rfl
          · have hnotk : k ∉ Set.range embed := by
              rintro ⟨i, hi⟩
              have := congrArg Fin.val hi; dsimp only [embed] at this; omega
            have hzero_k : Finsupp.mapDomain embed (restrictVin d) k = 0 := by
              rw [Finsupp.mapDomain_of_notMem_range]
              exact hnotk
            rw [Finsupp.add_apply, hzero_k, zero_add]
            by_cases hkj : oilIdx j₀ = k
            · subst hkj; simp [hj₀]
            · rw [Finsupp.single_apply, ite_eq_right_iff.mpr (fun h ↦ (hkj h).elim)]
              symm
              have hge : v ≤ k.1 := by omega
              have hsum : d k + d (oilIdx j₀) ≤ tailDegree v d := by
                unfold tailDegree
                have h1' := Finset.add_le_sum (s := Finset.univ)
                  (f := fun i : Fin n ↦ if v ≤ i.1 then d i else 0)
                  (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
                  (Finset.mem_univ (oilIdx j₀)) (Ne.symm hkj)
                have hg2 : v ≤ (oilIdx j₀).1 := by dsimp only [oilIdx]; omega
                simpa [hge, hg2] using h1'
              dsimp only
              omega }
  have hcard_le : ∀ r : ℕ, Nat.card { d : Fin v →₀ ℕ // d.degree ≤ r } = (v + r).choose r := by
    intro r
    have h1 := TauCeti.finrank_restrictTotalDegree (Fin v) ℚ r
    have h2 : Module.finrank ℚ (MvPolynomial.restrictTotalDegree (Fin v) ℚ r) =
        Nat.card { d : Fin v →₀ ℕ // d.degree ≤ r } := by
      rw [MvPolynomial.restrictTotalDegree_eq_restrictSupport, MvPolynomial.finrank_restrictSupport]
      rfl
    rw [← h2, h1, Fintype.card_fin, add_comm, Nat.choose_symm_add]
  have : Finite S₀ := by
    have _ : Module.Finite ℚ (MvPolynomial.restrictTotalDegree (Fin v) ℚ 2) :=
      Module.finite_of_finrank_pos (by
        rw [TauCeti.finrank_restrictTotalDegree, Fintype.card_fin]
        exact Nat.choose_pos (by omega))
    exact Module.Finite.finite_basis (MvPolynomial.basisRestrictTotalDegree (Fin v) ℚ 2)
  have : Finite { d : Fin v →₀ ℕ // d.degree ≤ 1 } := by
    have _ : Module.Finite ℚ (MvPolynomial.restrictTotalDegree (Fin v) ℚ 1) :=
      Module.finite_of_finrank_pos (by
        rw [TauCeti.finrank_restrictTotalDegree, Fintype.card_fin]
        exact Nat.choose_pos (by omega))
    exact Module.Finite.finite_basis (MvPolynomial.basisRestrictTotalDegree (Fin v) ℚ 1)
  rw [← Nat.card_congr e, Nat.card_sum, Nat.card_prod, Nat.card_eq_fintype_card (α := Fin (n - v)),
    Fintype.card_fin, hcard_le 2, hcard_le 1, Nat.choose_one_right]

/-- Exact `Module.finrank` of the OV polynomial space (used in Proposition 1):
`dim(ovPolySubmodule K n v) = C(v + 2, 2) + (n - v) * (v + 1)`. -/
theorem finrank_ovPolySubmodule (K : Type*) [Field K] {n v : ℕ} (hv : v ≤ n) :
    Module.finrank K (ovPolySubmodule K n v) = (v + 2).choose 2 + (n - v) * (v + 1) := by
  rw [ovPolySubmodule, MvPolynomial.finrank_restrictSupport]
  exact natCard_ovMonomials hv

end OVPolynomials

section PestoDefinition

/-- Polynomial representation of an affine map `A : (Fin n → K) →ᵃ[K] (Fin m → K)` in
`Fin m → MvPolynomial (Fin n) K`. -/
noncomputable def affinePoly {K : Type*} [Field K] {n m : ℕ}
    (A : (Fin n → K) →ᵃ[K] (Fin m → K)) (i : Fin m) : MvPolynomial (Fin n) K :=
  C (A 0 i) + ∑ j : Fin n, C (A.linear (Pi.single j 1) i) * X j

/-- Expansion of `affinePoly` into constant plus linear terms. -/
theorem affinePoly_eq {K : Type*} [Field K] {n m : ℕ}
    (A : (Fin n → K) →ᵃ[K] (Fin m → K)) (i : Fin m) :
    affinePoly A i = C (A 0 i) + ∑ j : Fin n, C (A.linear (Pi.single j 1) i) * X j := by
  rfl

/-- Evaluating `affinePoly A i` at `x` yields `A x i`. -/
theorem eval_affinePoly {K : Type*} [Field K] {n m : ℕ}
    (A : (Fin n → K) →ᵃ[K] (Fin m → K)) (i : Fin m) (x : Fin n → K) :
    MvPolynomial.eval x (affinePoly A i) = A x i := by
  classical
  have h1 : A x = A.linear x + A 0 := by simpa using A.map_vadd (0 : Fin n → K) x
  have hx : x = ∑ j : Fin n, x j • Pi.single j (1 : K) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  rw [affinePoly, map_add, map_sum, MvPolynomial.eval_C, h1, Pi.add_apply, add_comm]
  congr 1
  conv_rhs => rw [hx, map_sum]
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [map_smul, mul_comm]

/-- Every coordinate polynomial of an affine map has total degree at most `1`. -/
theorem totalDegree_affinePoly_le_one {K : Type*} [Field K] {n m : ℕ}
    (A : (Fin n → K) →ᵃ[K] (Fin m → K)) (i : Fin m) :
    (affinePoly A i).totalDegree ≤ 1 := by
  rw [affinePoly]
  refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
  · simp [MvPolynomial.totalDegree_C]
  · refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun j _ ↦ ?_)
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]

/-- Helper: weighted degree `2 * headDegree t + tailDegree t` bound under `aeval`. -/
private lemma weightedDeg_aeval_le {K : Type*} [Field K] {n t : ℕ}
    {p : MvPolynomial (Fin n) K} {D : ℕ}
    (hp : p.totalDegree ≤ D) (g : Fin n → MvPolynomial (Fin n) K) {B : ℕ}
    (hg : ∀ j, ∀ d ∈ (g j).support, 2 * headDegree t d + tailDegree t d ≤ B) :
    ∀ d ∈ (MvPolynomial.aeval g p).support, 2 * headDegree t d + tailDegree t d ≤ D * B := by
  classical
  have hone : ∀ d ∈ (1 : MvPolynomial (Fin n) K).support, d = 0 := by
    intro d hd
    rw [show (1 : MvPolynomial (Fin n) K) = MvPolynomial.monomial 0 1 from rfl] at hd
    exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)
  have hmul : ∀ (a b : MvPolynomial (Fin n) K) (B₁ B₂ : ℕ),
      (∀ d ∈ a.support, 2 * headDegree t d + tailDegree t d ≤ B₁) →
      (∀ d ∈ b.support, 2 * headDegree t d + tailDegree t d ≤ B₂) →
      ∀ d ∈ (a * b).support, 2 * headDegree t d + tailDegree t d ≤ B₁ + B₂ := by
    intro a b B₁ B₂ ha hb d hd
    have hmem := MvPolynomial.support_mul a b hd
    rw [Finset.mem_add] at hmem
    rcases hmem with ⟨d₁, hd₁, d₂, hd₂, rfl⟩
    rw [headDegree_add, tailDegree_add]
    have h1 := ha d₁ hd₁
    have h2 := hb d₂ hd₂
    omega
  have hpow : ∀ (a : MvPolynomial (Fin n) K) (e : ℕ) (B₀ : ℕ),
      (∀ d ∈ a.support, 2 * headDegree t d + tailDegree t d ≤ B₀) →
      ∀ d ∈ (a ^ e).support, 2 * headDegree t d + tailDegree t d ≤ e * B₀ := by
    intro a e B₀ ha
    induction e with
    | zero =>
      intro d hd
      rw [pow_zero] at hd
      have hd0 := hone d hd
      subst hd0
      simp [headDegree, tailDegree]
    | succ e ih =>
      rw [pow_succ]
      intro d hd
      have := hmul (a ^ e) a (e * B₀) B₀ ih ha d hd
      linarith
  have hprod : ∀ (s : Finset (Fin n)) (f : Fin n → MvPolynomial (Fin n) K) (deg : Fin n → ℕ),
      (∀ i ∈ s, ∀ d ∈ (f i).support, 2 * headDegree t d + tailDegree t d ≤ deg i) →
      ∀ d ∈ (∏ i ∈ s, f i).support, 2 * headDegree t d + tailDegree t d ≤ ∑ i ∈ s, deg i := by
    intro s f deg hf
    induction s using Finset.induction_on with
    | empty =>
      intro d hd
      rw [Finset.prod_empty] at hd
      have hd0 := hone d hd
      subst hd0
      simp [headDegree, tailDegree]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact hmul (f a) (∏ i ∈ s, f i) (deg a) (∑ i ∈ s, deg i)
        (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
  intro d hd
  rw [MvPolynomial.as_sum p, map_sum] at hd
  have hmem := MvPolynomial.support_sum hd
  rw [Finset.mem_biUnion] at hmem
  rcases hmem with ⟨s, hs, hsd⟩
  rw [MvPolynomial.aeval_monomial] at hsd
  have hC : ∀ μ ∈ (algebraMap K (MvPolynomial (Fin n) K) (p.coeff s)).support,
      2 * headDegree t μ + tailDegree t μ ≤ 0 := by
    intro μ hμ
    rw [MvPolynomial.algebraMap_eq, MvPolynomial.C_apply] at hμ
    have h0 : μ = 0 := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hμ)
    subst h0
    simp [headDegree, tailDegree]
  have hsp : ∀ μ ∈ (s.prod fun i e ↦ g i ^ e).support,
      2 * headDegree t μ + tailDegree t μ ≤ (s.sum fun _ e ↦ e) * B := by
    intro μ hμ
    rw [Finsupp.prod] at hμ
    have h1 := hprod s.support (fun i ↦ g i ^ s i) (fun i ↦ s i * B)
      (fun i _ ↦ hpow (g i) (s i) B (hg i)) μ hμ
    rw [← Finset.sum_mul] at h1
    exact h1
  have hle := hmul _ _ 0 ((s.sum fun _ e ↦ e) * B) hC hsp d hsd
  have hsD : (s.sum fun _ e ↦ e) ≤ D := le_trans (MvPolynomial.le_totalDegree hs) hp
  nlinarith

/-- Section 4.1 Remark (monomial structure of last `m - t` coordinates of `G`, valid for ANY
quadratic polynomial `U` of degree `≤ 2`): every monomial `d` in `U(x - q(y), y)` satisfies the
weighted degree bound `2 * deg_x(d) + deg_y(d) ≤ 4`. Consequently:
- `d.degree ≤ 4`;
- degree-4 terms involve only `y`-variables (`headDegree t d = 0`);
- degree-3 terms have at most one `x`-variable (`headDegree t d ≤ 1`). -/
theorem twisted_quad_weightedDegree_le_four {K : Type*} [Field K] {n t : ℕ}
    (q : Fin t → MvPolynomial.restrictTotalDegree (Fin (n - t)) K 2)
    (u : MvPolynomial (Fin n) K) (hu : u.totalDegree ≤ 2) :
    let liftY : Fin (n - t) → Fin n := fun j ↦ ⟨t + j.1, by have := j.2; omega⟩
    let qLifted : Fin t → MvPolynomial (Fin n) K := fun i ↦ MvPolynomial.rename liftY (q i).1
    let subst : Fin n → MvPolynomial (Fin n) K := fun j ↦
      if hj : j.1 < t then X j - qLifted ⟨j.1, hj⟩ else X j
    ∀ d ∈ (MvPolynomial.aeval subst u).support,
      2 * headDegree t d + tailDegree t d ≤ 4 ∧
      d.degree ≤ 4 ∧
      (d.degree = 4 → headDegree t d = 0) ∧
      (d.degree = 3 → headDegree t d ≤ 1) := by
  classical
  intro liftY qLifted subst d hd
  have hlift_inj : Function.Injective liftY := fun a b h ↦
    Fin.ext (by have := congrArg Fin.val h; dsimp only [liftY] at this; omega)
  have hsubst : ∀ j : Fin n, ∀ μ ∈ (subst j).support, 2 * headDegree t μ + tailDegree t μ ≤ 2 := by
    intro j μ hμ
    by_cases hj : j.1 < t
    · have hsub_eq : subst j = X j - qLifted ⟨j.1, hj⟩ := by simp [subst, hj]
      rw [hsub_eq] at hμ
      rcases mvpoly_support_sub hμ with hX | hq
      · rw [MvPolynomial.support_X, Finset.mem_singleton] at hX
        subst hX
        have hh : headDegree t (Finsupp.single j 1) = 1 := by
          unfold headDegree
          rw [Finset.sum_eq_single j]
          · simp [hj]
          · intro k _ hk; simp [Ne.symm hk]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have hdeg := finsupp_degree_single j
        have hsum := headDegree_add_tailDegree t (Finsupp.single j 1)
        omega
      · rw [show qLifted ⟨j.1, hj⟩ = MvPolynomial.rename liftY (q ⟨j.1, hj⟩).1 from rfl,
          MvPolynomial.support_rename_of_injective hlift_inj, Finset.mem_image] at hq
        rcases hq with ⟨ν, hν, rfl⟩
        have hdegν : ν.degree ≤ 2 := by
          have hq2 := (q ⟨j.1, hj⟩).2
          rw [MvPolynomial.mem_restrictTotalDegree] at hq2
          exact le_trans (MvPolynomial.le_totalDegree hν) hq2
        have hdeg := finsupp_degree_mapDomain liftY ν
        have hh : headDegree t (Finsupp.mapDomain liftY ν) = 0 := by
          unfold headDegree
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          split_ifs with hk
          · rw [Finsupp.mapDomain_of_notMem_range]
            rintro ⟨l, hl⟩
            have := congrArg Fin.val hl; dsimp only [liftY] at this; omega
          · rfl
        have hsum := headDegree_add_tailDegree t (Finsupp.mapDomain liftY ν)
        omega
    · have hsub_eq : subst j = X j := by simp [subst, hj]
      rw [hsub_eq] at hμ
      rw [MvPolynomial.support_X, Finset.mem_singleton] at hμ
      subst hμ
      have hh : headDegree t (Finsupp.single j 1) = 0 := by
        unfold headDegree
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        split_ifs with hk
        · have hne : j ≠ k := fun h ↦ hj (h ▸ hk)
          simp [hne]
        · rfl
      have hdeg := finsupp_degree_single j
      have hsum := headDegree_add_tailDegree t (Finsupp.single j 1)
      omega
  have hw := weightedDeg_aeval_le (K := K) (t := t) hu subst hsubst d hd
  have hsum := headDegree_add_tailDegree t d
  refine ⟨by omega, by omega, fun h4 ↦ by omega, fun h3 ↦ by omega⟩

/-- Definition 3: The `Pesto` multivariate CCZ scheme with parameters
`n, m, t, s` satisfying `t ≤ n`, `t ≤ m`, and `t + s ≤ n`. -/
structure PestoScheme (K : Type*) [Field K] (n m t s : ℕ)
    (htn : t ≤ n) (htm : t ≤ m) (hs : t + s ≤ n) where
  /-- Quadratic map `q : K^{n-t} → K^t` (stored as `t` polynomials of total degree `≤ 2`). -/
  qPoly : Fin t → MvPolynomial.restrictTotalDegree (Fin (n - t)) K 2
  /-- OV polynomial system `U : K^n → K^{m-t}` with `t + s` vinegar and `n - t - s` oil vars. -/
  uPoly : Fin (m - t) → ovPolySubmodule K n (t + s)
  /-- Outer affine bijection `A₁ : K^m ≃ᵃ[K] K^m`. -/
  A₁ : (Fin m → K) ≃ᵃ[K] (Fin m → K)
  /-- Inner affine bijection `A₂ : K^n ≃ᵃ[K] K^n`. -/
  A₂ : (Fin n → K) ≃ᵃ[K] (Fin n → K)

namespace PestoScheme

variable {K : Type*} [Field K] {n m t s : ℕ} {htn : t ≤ n} {htm : t ≤ m} {hs : t + s ≤ n}

/-- The evaluated quadratic map `q : K^{n-t} → K^t`. -/
def qMap (S : PestoScheme K n m t s htn htm hs) (y : Fin (n - t) → K) : Fin t → K :=
  fun i ↦ MvPolynomial.eval y (S.qPoly i).1

/-- Coordinate evaluation formula for `qMap`. -/
theorem qMap_apply (S : PestoScheme K n m t s htn htm hs) (y : Fin (n - t) → K) (i : Fin t) :
    S.qMap y i = MvPolynomial.eval y (S.qPoly i).1 := by
  rfl

/-- The evaluated OV map `U : K^t × K^{n-t} → K^{m-t}`. -/
def uMap (S : PestoScheme K n m t s htn htm hs)
    (x : Fin t → K) (y : Fin (n - t) → K) : Fin (m - t) → K :=
  fun i ↦ MvPolynomial.eval ((splitVecEquiv K htn).symm (x, y)) (S.uPoly i).1

/-- Coordinate evaluation formula for `uMap`. -/
theorem uMap_apply (S : PestoScheme K n m t s htn htm hs)
    (x : Fin t → K) (y : Fin (n - t) → K) (i : Fin (m - t)) :
    S.uMap x y i = MvPolynomial.eval ((splitVecEquiv K htn).symm (x, y)) (S.uPoly i).1 := by
  rfl

/-- The underlying `GenericCCZScheme` with `T(x, y) = x + q(y)` and `U`. -/
def toGenericCCZScheme (S : PestoScheme K n m t s htn htm hs) :
    GenericCCZScheme K n m t htn htm where
  T := fun x y ↦ x + S.qMap y
  U := S.uMap
  T_bijective := quadTwist_bijective (LinearEquiv.refl K _) S.qMap
  A₁ := S.A₁
  A₂ := S.A₂

/-- The secret central map `F(x, y) = (x + q(y), U(x, y))`. -/
def centralMap (S : PestoScheme K n m t s htn htm hs) : (Fin n → K) → (Fin m → K) :=
  S.toGenericCCZScheme.centralMap

/-- The $t$-twisted map `G(x, y) = (x - q(y), U(x - q(y), y))`. -/
def twistedMap (S : PestoScheme K n m t s htn htm hs) : (Fin n → K) → (Fin m → K) :=
  combineMap htn htm (fun x y ↦ x - S.qMap y) (fun x y ↦ S.uMap (x - S.qMap y) y)

/-- Evaluation formula for `twistedMap`. -/
theorem twistedMap_apply (S : PestoScheme K n m t s htn htm hs) (z : Fin n → K) :
    S.twistedMap z =
      combineMap htn htm (fun x y ↦ x - S.qMap y) (fun x y ↦ S.uMap (x - S.qMap y) y) z := by
  rfl

/-- `twistedMap` coincides with `toGenericCCZScheme.twistedMap`. -/
theorem twistedMap_eq_generic (S : PestoScheme K n m t s htn htm hs) :
    S.twistedMap = S.toGenericCCZScheme.twistedMap := by
  ext z i
  rw [twistedMap, GenericCCZScheme.twistedMap_apply, combineMap_apply, combineMap_apply]
  dsimp only [toGenericCCZScheme]
  have hsym := quadTwist_symm_apply (LinearEquiv.refl K (Fin t → K)) S.qMap
    (splitVecEquiv K htn z).1 (splitVecEquiv K htn z).2
  simp only [LinearEquiv.refl_symm, LinearEquiv.refl_apply] at hsym
  rw [hsym]

/-- The public map `G_pub = A₁ ∘ G ∘ A₂`. -/
def publicMap (S : PestoScheme K n m t s htn htm hs) : (Fin n → K) → (Fin m → K) :=
  S.A₁ ∘ S.twistedMap ∘ S.A₂

/-- Evaluation formula for `publicMap`. -/
theorem publicMap_apply (S : PestoScheme K n m t s htn htm hs) (z : Fin n → K) :
    S.publicMap z = S.A₁ (S.twistedMap (S.A₂ z)) := by
  rfl

/-- `publicMap` coincides with `toGenericCCZScheme.publicMap`. -/
theorem publicMap_eq_generic (S : PestoScheme K n m t s htn htm hs) :
    S.publicMap = S.toGenericCCZScheme.publicMap := by
  ext z i
  rw [publicMap, Function.comp_apply, Function.comp_apply, GenericCCZScheme.publicMap_apply,
    S.twistedMap_eq_generic]
  rfl

/-- `S.publicMap` is CCZ-equivalent to `S.centralMap`. -/
theorem publicMap_isCCZEquiv_centralMap (S : PestoScheme K n m t s htn htm hs) :
    IsCCZEquiv S.publicMap S.centralMap := by
  rw [S.publicMap_eq_generic, centralMap]
  exact isCCZEquiv_symm S.toGenericCCZScheme.publicMap_isCCZEquiv_centralMap

/-- Section 3.2.2–3.2.3 (signing reduction to an affine system): for any target `w : Fin m → K`
and any choice of the `s` extra vinegar variables `y_vin : Fin s → K`, the remaining `m - t`
equations in the `n - t - s` oil variables form an affine system `L : K^{n - t - s} →ᵃ[K] K^{m - t}`
whose solutions yield valid preimages `z` with `S.publicMap z = w`. -/
theorem signing_reduces_to_affine_system (S : PestoScheme K n m t s htn htm hs)
    (w : Fin m → K) (y_vin : Fin s → K) :
    let w' := splitVecEquiv K htm (S.A₁.symm w)
    let x_vin : Fin (t + s) → K :=
      fun i ↦ if h : i.1 < t then w'.1 ⟨i.1, h⟩ else y_vin ⟨i.1 - t, by omega⟩
    ∃ L : (Fin (n - (t + s)) → K) →ᵃ[K] (Fin (m - t) → K),
      ∀ y_oil : Fin (n - (t + s)) → K,
        L y_oil = w'.2 →
        let z_vin_oil : Fin n → K := (splitVecEquiv K hs).symm (x_vin, y_oil)
        let y : Fin (n - t) → K := (splitVecEquiv K htn z_vin_oil).2
        let x : Fin t → K := w'.1 + S.qMap y
        S.publicMap (S.A₂.symm ((splitVecEquiv K htn).symm (x, y))) = w := by
  intro w' x_vin
  choose A hA using fun i : Fin (m - t) ↦
    ovPoly_eval_affine_in_oil hs (S.uPoly i).1 (S.uPoly i).2 x_vin
  refine ⟨AffineMap.pi A, fun y_oil hsol ↦ ?_⟩
  intro z_vin_oil y x
  have hfst : (splitVecEquiv K htn z_vin_oil).1 = w'.1 := by
    ext i
    rw [splitVecEquiv_apply_fst]
    have hlt : (⟨i.1, Nat.lt_of_lt_of_le i.2 htn⟩ : Fin n).1 < t + s := by dsimp only; omega
    dsimp only [z_vin_oil]
    rw [splitVecEquiv_symm_apply_lt K hs (x_vin, y_oil) _ hlt]
    simp only [x_vin, i.2, ↓reduceDIte]
  have hrecon : (splitVecEquiv K htn).symm (w'.1, y) = z_vin_oil := by
    rw [← hfst]
    exact (splitVecEquiv K htn).symm_apply_apply z_vin_oil
  have hu : S.uMap w'.1 y = w'.2 := by
    ext i
    rw [uMap_apply, hrecon]
    have hi := congrFun hsol i
    rw [AffineMap.pi_apply, hA i y_oil] at hi
    exact hi
  rw [publicMap_apply, AffineEquiv.apply_symm_apply, twistedMap_apply, combineMap_apply,
    LinearEquiv.apply_symm_apply]
  dsimp only
  have hsub : x - S.qMap y = w'.1 := add_sub_cancel_right w'.1 (S.qMap y)
  rw [hsub, hu]
  dsimp only [w']
  rw [LinearEquiv.symm_apply_apply, AffineEquiv.apply_symm_apply]

/-- Polynomial representation of the $t$-twisted map `G(x, y) = (x - q(y), U(x - q(y), y))` in
`MvPolynomial (Fin n) K`. -/
noncomputable def twistedPoly (S : PestoScheme K n m t s htn htm hs) (k : Fin m) :
    MvPolynomial (Fin n) K :=
  let liftY : Fin (n - t) → Fin n := fun j ↦ ⟨t + j.1, by omega⟩
  let qLifted : Fin t → MvPolynomial (Fin n) K := fun i ↦ MvPolynomial.rename liftY (S.qPoly i).1
  let subst : Fin n → MvPolynomial (Fin n) K := fun j ↦
    if hj : j.1 < t then X j - qLifted ⟨j.1, hj⟩ else X j
  if hk : k.1 < t then
    X ⟨k.1, Nat.lt_of_lt_of_le hk htn⟩ - qLifted ⟨k.1, hk⟩
  else
    MvPolynomial.aeval subst (S.uPoly ⟨k.1 - t, by omega⟩).1

/-- Formula for the first `t` coordinates of `twistedPoly`. -/
theorem twistedPoly_apply_lt (S : PestoScheme K n m t s htn htm hs)
    (k : Fin m) (hk : k.1 < t) :
    S.twistedPoly k =
      X ⟨k.1, Nat.lt_of_lt_of_le hk htn⟩ -
        MvPolynomial.rename (fun j : Fin (n - t) ↦ (⟨t + j.1, by omega⟩ : Fin n))
          (S.qPoly ⟨k.1, hk⟩).1 := by
  rw [twistedPoly]
  simp only [hk, ↓reduceDIte]

/-- Formula for the last `m - t` coordinates of `twistedPoly`. -/
theorem twistedPoly_apply_ge (S : PestoScheme K n m t s htn htm hs)
    (k : Fin m) (hk : ¬ k.1 < t) :
    S.twistedPoly k =
      MvPolynomial.aeval
        (fun j : Fin n ↦
          if hj : j.1 < t then
            X j - MvPolynomial.rename (fun l : Fin (n - t) ↦ (⟨t + l.1, by omega⟩ : Fin n))
              (S.qPoly ⟨j.1, hj⟩).1
          else X j)
        (S.uPoly ⟨k.1 - t, by omega⟩).1 := by
  rw [twistedPoly]
  simp only [hk, ↓reduceDIte]

private lemma eval_aeval_pesto {r : ℕ} (z : Fin n → K) (g : Fin r → MvPolynomial (Fin n) K)
    (p : MvPolynomial (Fin r) K) :
    MvPolynomial.eval z (MvPolynomial.aeval g p) =
      MvPolynomial.eval (fun i ↦ MvPolynomial.eval z (g i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]
  | mul_X p₁ i ih => rw [map_mul, map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, ih]

/-- Evaluating `S.twistedPoly k` at `z` yields `S.twistedMap z k`. -/
theorem eval_twistedPoly (S : PestoScheme K n m t s htn htm hs) (k : Fin m) (z : Fin n → K) :
    MvPolynomial.eval z (S.twistedPoly k) = S.twistedMap z k := by
  rw [twistedPoly, twistedMap, combineMap_apply]
  dsimp only
  set p := splitVecEquiv K htn z
  have hq : ∀ i : Fin t,
      MvPolynomial.eval z (MvPolynomial.rename (fun j : Fin (n - t) ↦ (⟨t + j.1, by omega⟩ : Fin n))
        (S.qPoly i).1) = S.qMap p.2 i := by
    intro i
    rw [MvPolynomial.eval_rename]
    unfold qMap
    refine congrArg (fun v ↦ MvPolynomial.eval v (S.qPoly i).1) ?_
    ext j
    simp only [p, Function.comp_apply, splitVecEquiv_apply_snd]
  by_cases hk : k.1 < t
  · simp only [hk, ↓reduceDIte]
    rw [splitVecEquiv_symm_apply_lt K htm _ k hk, map_sub, MvPolynomial.eval_X, hq]
    simp only [p, Pi.sub_apply, splitVecEquiv_apply_fst]
  · simp only [hk, ↓reduceDIte]
    rw [splitVecEquiv_symm_apply_ge K htm _ k hk, eval_aeval_pesto]
    unfold uMap
    refine congrArg (fun v ↦ MvPolynomial.eval v (S.uPoly ⟨k.1 - t, by omega⟩).1) ?_
    ext j
    by_cases hj : j.1 < t
    · simp only [hj, ↓reduceDIte]
      rw [splitVecEquiv_symm_apply_lt K htn _ j hj, map_sub, MvPolynomial.eval_X, hq]
      simp only [p, Pi.sub_apply, splitVecEquiv_apply_fst]
    · simp only [hj, ↓reduceDIte]
      rw [splitVecEquiv_symm_apply_ge K htn _ j hj, MvPolynomial.eval_X]
      simp only [p, splitVecEquiv_apply_snd]
      exact congrArg z (Fin.ext (by dsimp only; omega))

/-- Polynomial representation of the public map `G_pub = A₁ ∘ G ∘ A₂` in `MvPolynomial (Fin n) K`.
-/
noncomputable def publicPoly (S : PestoScheme K n m t s htn htm hs) (i : Fin m) :
    MvPolynomial (Fin n) K :=
  MvPolynomial.aeval (affinePoly S.A₂.toAffineMap)
    (MvPolynomial.aeval S.twistedPoly (affinePoly S.A₁.toAffineMap i))

/-- Expansion of `S.publicPoly i`. -/
theorem publicPoly_eq (S : PestoScheme K n m t s htn htm hs) (i : Fin m) :
    S.publicPoly i =
      MvPolynomial.aeval (affinePoly S.A₂.toAffineMap)
        (MvPolynomial.aeval S.twistedPoly (affinePoly S.A₁.toAffineMap i)) := by
  rfl

/-- Evaluating `S.publicPoly i` at `z` yields `S.publicMap z i`. -/
theorem eval_publicPoly (S : PestoScheme K n m t s htn htm hs) (i : Fin m) (z : Fin n → K) :
    MvPolynomial.eval z (S.publicPoly i) = S.publicMap z i := by
  rw [publicPoly, eval_aeval_pesto]
  have hA₂ : (fun j ↦ MvPolynomial.eval z (affinePoly S.A₂.toAffineMap j)) = S.A₂ z :=
    funext fun j ↦ eval_affinePoly S.A₂.toAffineMap j z
  rw [hA₂, eval_aeval_pesto]
  have hG : (fun k ↦ MvPolynomial.eval (S.A₂ z) (S.twistedPoly k)) = S.twistedMap (S.A₂ z) :=
    funext fun k ↦ S.eval_twistedPoly k (S.A₂ z)
  rw [hG, eval_affinePoly]
  rfl

/-- Section 4.1 Remark (monomial structure of first `t` coordinates of `G`): every monomial in the
first `t` coordinates of `G` has total degree `≤ 2`, `x`-degree `≤ 1`, and if `x`-degree is `1`
then `y`-degree is `0` (so only constant, `x_i`, `y_i`, `y_i y_j` terms appear). -/
theorem twistedPoly_head_monomials (S : PestoScheme K n m t s htn htm hs)
    (k : Fin m) (hk : k.1 < t) {d : Fin n →₀ ℕ} (hd : d ∈ (S.twistedPoly k).support) :
    d.degree ≤ 2 ∧ headDegree t d ≤ 1 ∧ (headDegree t d = 1 → tailDegree t d = 0) := by
  classical
  rw [twistedPoly] at hd
  simp only [hk, ↓reduceDIte] at hd
  rcases mvpoly_support_sub hd with hX | hq
  · rw [MvPolynomial.support_X, Finset.mem_singleton] at hX
    subst hX
    have hh : headDegree t (Finsupp.single (⟨k.1, Nat.lt_of_lt_of_le hk htn⟩ : Fin n) 1) = 1 := by
      unfold headDegree
      rw [Finset.sum_eq_single ⟨k.1, Nat.lt_of_lt_of_le hk htn⟩]
      · simp [hk]
      · intro j _ hj; simp [Ne.symm hj]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hdeg := finsupp_degree_single (⟨k.1, Nat.lt_of_lt_of_le hk htn⟩ : Fin n)
    have hsum :=
      headDegree_add_tailDegree t (Finsupp.single (⟨k.1, Nat.lt_of_lt_of_le hk htn⟩ : Fin n) 1)
    omega
  · let liftY : Fin (n - t) → Fin n := fun j ↦ ⟨t + j.1, by omega⟩
    have hlift_inj : Function.Injective liftY := fun a b h ↦
      Fin.ext (by have := congrArg Fin.val h; dsimp only [liftY] at this; omega)
    rw [MvPolynomial.support_rename_of_injective hlift_inj, Finset.mem_image] at hq
    rcases hq with ⟨μ, hμ, rfl⟩
    have hdegμ : μ.degree ≤ 2 := by
      have hq2 := (S.qPoly ⟨k.1, hk⟩).2
      rw [MvPolynomial.mem_restrictTotalDegree] at hq2
      exact le_trans (MvPolynomial.le_totalDegree hμ) hq2
    have hdeg := finsupp_degree_mapDomain liftY μ
    have hhead : headDegree t (Finsupp.mapDomain liftY μ) = 0 := by
      unfold headDegree
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      split_ifs with hj
      · rw [Finsupp.mapDomain_of_notMem_range]
        rintro ⟨l, hl⟩
        have := congrArg Fin.val hl; dsimp only [liftY] at this; omega
      · rfl
    omega

/-- Every coordinate of `S.twistedPoly` has total degree at most `4` (and the first `t` have
total degree at most `2`). -/
theorem twistedPoly_totalDegree_le_four (S : PestoScheme K n m t s htn htm hs) (k : Fin m) :
    (S.twistedPoly k).totalDegree ≤ 4 := by
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun d hd ↦ ?_
  by_cases hk : k.1 < t
  · have h := (S.twistedPoly_head_monomials k hk hd).1
    exact le_trans h (by decide)
  · have hu : (S.uPoly ⟨k.1 - t, by omega⟩).1.totalDegree ≤ 2 := by
      have hmem :=
        ovPolySubmodule_le_restrictTotalDegree K n (t + s) (S.uPoly ⟨k.1 - t, by omega⟩).2
      rw [MvPolynomial.mem_restrictTotalDegree] at hmem
      exact hmem
    rw [twistedPoly] at hd
    simp only [hk, ↓reduceDIte] at hd
    exact (twisted_quad_weightedDegree_le_four S.qPoly _ hu d hd).2.1

/-- Every coordinate among the first `t` of `S.twistedPoly` has total degree at most `2`. -/
theorem twistedPoly_head_totalDegree_le_two (S : PestoScheme K n m t s htn htm hs)
    (k : Fin m) (hk : k.1 < t) :
    (S.twistedPoly k).totalDegree ≤ 2 := by
  rw [MvPolynomial.totalDegree]
  exact Finset.sup_le fun d hd ↦ (S.twistedPoly_head_monomials k hk hd).1

/-- Every coordinate of `S.publicPoly` has total degree at most `4`. -/
theorem publicPoly_mem_restrictTotalDegree_four (S : PestoScheme K n m t s htn htm hs)
    (i : Fin m) :
    S.publicPoly i ∈ MvPolynomial.restrictTotalDegree (Fin n) K 4 := by
  rw [MvPolynomial.mem_restrictTotalDegree, publicPoly]
  have h1 : (MvPolynomial.aeval S.twistedPoly (affinePoly S.A₁.toAffineMap i)).totalDegree ≤ 4 := by
    calc
      (MvPolynomial.aeval S.twistedPoly (affinePoly S.A₁.toAffineMap i)).totalDegree
          ≤ (affinePoly S.A₁.toAffineMap i).totalDegree * 4 :=
            totalDegree_aeval_le _ S.twistedPoly 4 S.twistedPoly_totalDegree_le_four
      _ ≤ 1 * 4 := Nat.mul_le_mul_right 4 (totalDegree_affinePoly_le_one S.A₁.toAffineMap i)
      _ = 4 := Nat.one_mul 4
  calc
    (MvPolynomial.aeval (affinePoly S.A₂.toAffineMap)
        (MvPolynomial.aeval S.twistedPoly (affinePoly S.A₁.toAffineMap i))).totalDegree
        ≤ (MvPolynomial.aeval S.twistedPoly (affinePoly S.A₁.toAffineMap i)).totalDegree * 1 :=
          totalDegree_aeval_le _ _ 1 (totalDegree_affinePoly_le_one S.A₂.toAffineMap)
    _ ≤ 4 * 1 := Nat.mul_le_mul_right 1 h1
    _ = 4 := Nat.mul_one 4

/-- The public map `G_pub` of a `Pesto` scheme has algebraic degree at most `4`. -/
theorem publicMap_algDeg_le_four [Finite K] (S : PestoScheme K n m t s htn htm hs) :
    algDeg S.publicMap ≤ 4 := by
  rw [algDeg_le_iff]
  intro i
  have hc : coord S.publicMap i = fun z ↦ MvPolynomial.eval z (S.publicPoly i) :=
    funext fun z ↦ (S.eval_publicPoly i z).symm
  rw [hc]
  have h4 := S.publicPoly_mem_restrictTotalDegree_four i
  rw [MvPolynomial.mem_restrictTotalDegree] at h4
  exact le_trans (algDegScalar_eval_le (S.publicPoly i)) h4

/-- Section 4.1 (component degree lower bound): `G_pub` has at least `q^t - 1` nonzero components
of algebraic degree at most `2` (and of exact degree `2` whenever every nonzero linear combination
of `q` has degree `2`). -/
theorem card_nonzero_components_deg_le_two_ge [Finite K]
    (S : PestoScheme K n m t s htn htm hs) :
    Nat.card K ^ t - 1 ≤
      Nat.card { lam : Fin m → K // lam ≠ 0 ∧ algDegScalar (component S.publicMap lam) ≤ 2 } := by
  classical
  have hinv := card_nonzero_components_algDeg_eq_affineEquiv S.twistedMap S.A₁ S.A₂ (fun d ↦ d ≤ 2)
  change Nat.card { lam : Fin m → K // lam ≠ 0 ∧ algDegScalar (component S.publicMap lam) ≤ 2 } =
    Nat.card { lam : Fin m → K // lam ≠ 0 ∧ algDegScalar (component S.twistedMap lam) ≤ 2 } at hinv
  rw [hinv]
  let f : { v : Fin t → K // v ≠ 0 } →
      { lam : Fin m → K // lam ≠ 0 ∧ algDegScalar (component S.twistedMap lam) ≤ 2 } :=
    fun ⟨v, hv⟩ ↦
      ⟨(splitVecEquiv K htm).symm (v, 0),
       ⟨fun h0 ↦ hv (by
          have := congrArg (fun u ↦ (splitVecEquiv K htm u).1) h0
          simpa using this),
        by
          let P : MvPolynomial (Fin n) K :=
            ∑ i : Fin t, C (v i) * S.twistedPoly ⟨i.1, Nat.lt_of_lt_of_le i.2 htm⟩
          have hcomp : component S.twistedMap ((splitVecEquiv K htm).symm (v, 0)) =
              fun z ↦ MvPolynomial.eval z P := by
            ext z
            simp only [component_apply, dotProduct, P, map_sum, map_mul, MvPolynomial.eval_C,
              S.eval_twistedPoly]
            let e : Fin t ⊕ Fin (m - t) ≃ Fin m :=
              { toFun := Sum.elim (fun i ↦ ⟨i.1, Nat.lt_of_lt_of_le i.2 htm⟩)
                  (fun j ↦ ⟨t + j.1, by omega⟩)
                invFun := fun k ↦ if h : k.1 < t then Sum.inl ⟨k.1, h⟩
                  else Sum.inr ⟨k.1 - t, by omega⟩
                left_inv := fun u ↦ by
                  cases u with
                  | inl i => simp [i.2]
                  | inr j =>
                    have hn : ¬ (t + j.1 < t) := by omega
                    simp only [Sum.elim_inr, hn, ↓reduceDIte]
                    congr 1; exact Fin.ext (by dsimp only; omega)
                right_inv := fun k ↦ by
                  dsimp only
                  split_ifs with h
                  · rfl
                  · exact Fin.ext (by dsimp only [Sum.elim_inr]; omega) }
            rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
            have hzero : ∑ j : Fin (m - t),
                (splitVecEquiv K htm).symm (v, 0) (e (Sum.inr j)) *
                  S.twistedMap z (e (Sum.inr j)) = 0 := by
              refine Finset.sum_eq_zero fun j _ ↦ ?_
              change (splitVecEquiv K htm).symm (v, 0) ⟨t + j.1, by omega⟩ * _ = 0
              have hn : ¬ ((⟨t + j.1, by omega⟩ : Fin m).1 < t) := by dsimp only; omega
              rw [splitVecEquiv_symm_apply_ge K htm (v, 0) ⟨t + j.1, by omega⟩ hn]
              simp
            rw [hzero, add_zero]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            change (splitVecEquiv K htm).symm (v, 0) ⟨i.1, Nat.lt_of_lt_of_le i.2 htm⟩ * _ = _
            rw [splitVecEquiv_symm_apply_lt K htm (v, 0) ⟨i.1, Nat.lt_of_lt_of_le i.2 htm⟩ i.2]
            rfl
          rw [hcomp]
          refine le_trans (algDegScalar_eval_le P) ?_
          refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun i _ ↦ ?_)
          refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
          rw [MvPolynomial.totalDegree_C, zero_add]
          exact S.twistedPoly_head_totalDegree_le_two ⟨i.1, Nat.lt_of_lt_of_le i.2 htm⟩ i.2⟩⟩
  have hfinj : Function.Injective f := by
    rintro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ h
    have h1 := congrArg Subtype.val h
    have h2 := congrArg (fun u ↦ (splitVecEquiv K htm u).1) h1
    exact Subtype.ext (by simpa [f] using h2)
  have hcard_dom : Nat.card { v : Fin t → K // v ≠ 0 } = Nat.card K ^ t - 1 := by
    let : Fintype K := Fintype.ofFinite K
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card (α := K)]
    have h1 : Fintype.card { v : Fin t → K // v ≠ 0 } =
        (Finset.univ.erase (0 : Fin t → K)).card := by
      rw [Fintype.card_subtype]
      congr 1
      ext v
      simp
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin]
  rw [← hcard_dom]
  exact Nat.card_le_card_of_injective f hfinj

end PestoScheme

/-- Remark (Section 3.2.3): Equivalence between the shape of the linear system (`m - t` equations
in `n - t - s` oil variables) and the relation between `s` and `n - m`. -/
theorem linearSystem_shape_iff {n m t s : ℕ} (htm : t ≤ m) (hs : t + s ≤ n) :
    ((m - t = n - t - s) ↔ (s + m = n)) ∧
    ((m - t > n - t - s) ↔ (s + m > n)) ∧
    ((m - t < n - t - s) ↔ (s + m < n)) := by
  omega

end PestoDefinition

end Papers.arxiv_2405_20968
