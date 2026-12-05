module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ling Long, Yifan Yang, "Hodge numbers of
   hypergeometric data", arXiv:2404.02834v1, https://arxiv.org/abs/2404.02834v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2404_02834.Defs
public import Papers.arxiv_2404_02834.SubconeSeries
public import Papers.arxiv_2404_02834.ZigZagWeights

import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Rat.Lemmas
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generating Series of Simplicial Subcones

This module formalizes Section 5.4 (`lemma: f(x;T)`, `eq: f(x;T)`) of Ling Long and Yifan Yang,
*Hodge numbers of hypergeometric data* (`arXiv:2404.02834`), defining the numerator polynomial
`subconePoly` (`f(x; T)`) and `T`-primitive lattice points `isTPrimitive`, establishing unique
primitive decomposition and the bijection with `Fin d_T`, and proving
`(1 - x)^|T| * g(x; T) = f(x; T)` (`subconeGenSeries_mul_one_sub_pow`).

## Source correspondence

- `Hodge-arxiv.tex` (Section 5, lines 799–920):
  - `lemma: f(x;T)`, `eq: f(x;T)`: `subconePoly`, `isTPrimitive`,
    `subconeGenSeries_mul_one_sub_pow`.
-/

public section

open scoped BigOperators Pointwise

namespace Papers.arxiv_2404_02834

/-! ### 4. Generating Series of Simplicial Subcones (`lemma: f(x;T)`) -/

/-- The numerator polynomial `f(x; T) = ∑_{c=0}^{d_T - 1} x^{w(c / d_T)}`. -/
noncomputable def subconePoly (γ : GammaVec) (T : Finset (Fin (γ.dim + 1))) : Polynomial ℤ :=
  ∑ c ∈ Finset.range (subconeDenom γ T),
    Polynomial.X ^ (fracWeightInt γ.p γ.q ((c : ℚ) / (subconeDenom γ T : ℚ))).toNat

/-- Definitional unfolding of `subconePoly`. -/
theorem subconePoly_def (γ : GammaVec) (T : Finset (Fin (γ.dim + 1))) :
    subconePoly γ T = ∑ c ∈ Finset.range (subconeDenom γ T),
      Polynomial.X ^ (fracWeightInt γ.p γ.q ((c : ℚ) / (subconeDenom γ T : ℚ))).toNat := by rfl

private theorem fracWeightInt_add_one {r s : ℕ} {p : Fin r → ℕ} {q : Fin s → ℕ}
    (h_sum : ∑ i : Fin r, p i = ∑ j : Fin s, q j) (t : ℚ) :
    fracWeightInt p q (t + 1) = fracWeightInt p q t := by
  have hq : (fracWeightInt p q (t + 1) : ℚ) = (fracWeightInt p q t : ℚ) := by
    rw [← fracWeight_eq_fracWeightInt h_sum, ← fracWeight_eq_fracWeightInt h_sum,
      fracWeight_def, fracWeight_def]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have harg : -(p i : ℚ) * (t + 1) = -(p i : ℚ) * t + ((-(p i : ℤ) : ℤ) : ℚ) := by
        push_cast; ring
      rw [harg, Int.fract_add_intCast]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have harg : (q j : ℚ) * (t + 1) = (q j : ℚ) * t + ((q j : ℤ) : ℚ) := by push_cast; ring
      rw [harg, Int.fract_add_intCast]
  exact_mod_cast hq

private theorem fracWeightInt_zero {r s : ℕ} (p : Fin r → ℕ) (q : Fin s → ℕ)
    (h_sum : ∑ i : Fin r, p i = ∑ j : Fin s, q j) : fracWeightInt p q 0 = 0 := by
  have h1 := fracWeightInt_add_one h_sum (0 : ℚ)
  rw [zero_add, fracWeightInt_one p q h_sum] at h1; exact h1.symm

/-- Equivalent `1..d_T` summation form of `subconePoly γ T` using 1-periodicity of `w(t)`. -/
theorem subconePoly_eq_sum_Icc (γ : GammaVec) {T : Finset (Fin (γ.dim + 1))}
    (hT : T ≠ Finset.univ) :
    subconePoly γ T = ∑ c ∈ Finset.Icc 1 (subconeDenom γ T),
      Polynomial.X ^ (fracWeightInt γ.p γ.q ((c : ℚ) / (subconeDenom γ T : ℚ))).toNat := by
  have hd : 0 < subconeDenom γ T := subconeDenom_pos γ hT
  have h0 : fracWeightInt γ.p γ.q ((0 : ℚ) / (subconeDenom γ T : ℚ)) = 0 := by
    rw [zero_div]; exact fracWeightInt_zero γ.p γ.q γ.h_sum
  have hd_val :
      fracWeightInt γ.p γ.q (((subconeDenom γ T : ℕ) : ℚ) / (subconeDenom γ T : ℚ)) = 0 := by
    rw [div_self (Nat.cast_ne_zero.mpr hd.ne')]; exact fracWeightInt_one γ.p γ.q γ.h_sum
  rw [subconePoly_def, ← Finset.add_sum_erase (Finset.range (subconeDenom γ T)) _
    (Finset.mem_range.mpr hd)]
  have h_erase : (Finset.range (subconeDenom γ T)).erase 0 = Finset.Ioo 0 (subconeDenom γ T) := by
    ext c; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ioo]; omega
  have h_icc : insert (subconeDenom γ T) (Finset.Ioo 0 (subconeDenom γ T)) =
      Finset.Icc 1 (subconeDenom γ T) := by
    ext c; simp only [Finset.mem_insert, Finset.mem_Ioo, Finset.mem_Icc]; omega
  rw [h_erase, ← h_icc, Finset.sum_insert (by simp), Nat.cast_zero, h0, hd_val]

/-- When `Fin.last γ.dim ∉ T`, `subconePoly γ T = 1`. -/
theorem subconePoly_eq_one_of_notMem_last (γ : GammaVec) {T : Finset (Fin (γ.dim + 1))}
    (hlast : Fin.last γ.dim ∉ T) : subconePoly γ T = 1 := by
  rw [subconePoly_def, subconeDenom_eq_one_of_notMem_last γ hlast]
  simp [fracWeightInt_zero γ.p γ.q γ.h_sum]

/-- `u ∈ subconePoints γ T` is `T`-primitive if `u - vertexVec γ j ∉ subconePoints γ T` for
all `j ∈ T`. -/
def isTPrimitive (γ : GammaVec) (T : Finset (Fin (γ.dim + 1))) (u : Fin γ.dim → ℤ) : Prop :=
  u ∈ subconePoints γ T ∧ ∀ j ∈ T, u - vertexVec γ j ∉ subconePoints γ T

/-- Definitional unfolding of `isTPrimitive`. -/
theorem isTPrimitive_def (γ : GammaVec) (T : Finset (Fin (γ.dim + 1))) (u : Fin γ.dim → ℤ) :
    isTPrimitive γ T u ↔
      u ∈ subconePoints γ T ∧ ∀ j ∈ T, u - vertexVec γ j ∉ subconePoints γ T := by rfl

private noncomputable def subconeCoords (γ : GammaVec) {T : Finset (Fin (γ.dim + 1))}
    (hT : T ≠ Finset.univ) (v : Fin γ.dim → ℤ) : Fin (γ.dim + 1) → ℝ := by
  classical
  exact if hv : v ∈ subconePoints γ T then
    fun j ↦ if hj : j ∈ T then
      ((linearIndependent_vertexVecR_of_ne_univ γ hT).repr
        ⟨intEmbed γ.dim v, by
          rw [mem_subconePoints_iff, subconeT_def] at hv
          have hspan : Submodule.span ℝ (Set.range fun a : T ↦ vertexVecR γ a.1) =
              Submodule.span ℝ (vertexVecR γ '' (T : Set (Fin (γ.dim + 1)))) := by
            congr 1; ext x; simp
          rw [hspan]
          exact PointedCone.hull_le_span (R := ℝ) (s := vertexVecR γ '' (T : Set _)) hv⟩) ⟨j, hj⟩
    else 0
  else 0

private theorem subconeCoords_spec (γ : GammaVec) {T : Finset (Fin (γ.dim + 1))}
    (hT : T ≠ Finset.univ) {v : Fin γ.dim → ℤ} (hv : v ∈ subconePoints γ T) :
    (∀ j, 0 ≤ subconeCoords γ hT v j) ∧
    (∀ j ∉ T, subconeCoords γ hT v j = 0) ∧
    (∑ j ∈ T, subconeCoords γ hT v j • vertexVecR γ j) = intEmbed γ.dim v := by
  classical
  have hli := linearIndependent_vertexVecR_of_ne_univ γ hT
  have hv_cone : intEmbed γ.dim v ∈ subconeT γ T := (mem_subconePoints_iff γ T v).mp hv
  rw [mem_subconeT_iff] at hv_cone
  obtain ⟨c, hc0, hczero, hcsum⟩ := hv_cone
  have hrepr : ∀ j : Fin (γ.dim + 1), subconeCoords γ hT v j = c j := fun j ↦ by
    by_cases hj : j ∈ T
    · have hsum_T : (∑ a : T, c a.1 • vertexVecR γ a.1) = intEmbed γ.dim v := by
        rw [← hcsum]; exact Finset.sum_coe_sort T fun a ↦ c a • vertexVecR γ a
      let f : T →₀ ℝ :=
        Finsupp.onFinset Finset.univ (fun a : T ↦ c a.1) fun _ _ ↦ Finset.mem_univ _
      have hf_comb : Finsupp.linearCombination ℝ (fun a : T ↦ vertexVecR γ a.1) f =
          intEmbed γ.dim v := by
        rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
        simpa [f] using hsum_T
      let xmem : Submodule.span ℝ (Set.range fun a : T ↦ vertexVecR γ a.1) :=
        ⟨intEmbed γ.dim v, by
          rw [← hcsum]
          exact Submodule.sum_mem _ fun k hk ↦
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩)⟩
      have huniq : hli.repr xmem = f := hli.repr_eq hf_comb
      have hval := congrArg (fun g : T →₀ ℝ ↦ g ⟨j, hj⟩) huniq
      simp only [subconeCoords, hv, ↓reduceDIte, hj]
      exact hval.trans (by simp [f])
    · simp [subconeCoords, hv, hj, hczero j hj]
  refine ⟨fun j ↦ ?_, fun j hj ↦ ?_, ?_⟩
  · rw [hrepr j]; exact hc0 j
  · rw [hrepr j]; exact hczero j hj
  · rw [← hcsum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hrepr j]

private theorem subconeCoords_unique (γ : GammaVec) {T : Finset (Fin (γ.dim + 1))}
    (hT : T ≠ Finset.univ) {v : Fin γ.dim → ℤ} (hv : v ∈ subconePoints γ T)
    {a : Fin (γ.dim + 1) → ℝ} (ha_zero : ∀ j ∉ T, a j = 0)
    (ha_sum : (∑ j ∈ T, a j • vertexVecR γ j) = intEmbed γ.dim v) :
    a = subconeCoords γ hT v := by
  have ⟨_, hbzero, hbsum⟩ := subconeCoords_spec γ hT hv
  have hdiff : (∑ j : T, (a j.1 - subconeCoords γ hT v j.1) • vertexVecR γ j.1) = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib,
      Finset.sum_coe_sort T fun j ↦ a j • vertexVecR γ j,
      Finset.sum_coe_sort T fun j ↦ subconeCoords γ hT v j • vertexVecR γ j,
      ha_sum, hbsum, sub_self]
  have hli := (Fintype.linearIndependent_iff.mp
    (linearIndependent_vertexVecR_of_ne_univ γ hT)) _ hdiff
  ext j
  by_cases hj : j ∈ T
  · have h := hli ⟨j, hj⟩; linarith
  · rw [ha_zero j hj, hbzero j hj]

private theorem subconeCoords_add (γ : GammaVec) {T : Finset (Fin (γ.dim + 1))}
    (hT : T ≠ Finset.univ) {u v : Fin γ.dim → ℤ}
    (hu : u ∈ subconePoints γ T) (hv : v ∈ subconePoints γ T) :
    subconeCoords γ hT (u + v) = subconeCoords γ hT u + subconeCoords γ hT v := by
  have ⟨_, huzero, husum⟩ := subconeCoords_spec γ hT hu
  have ⟨_, hvzero, hvsum⟩ := subconeCoords_spec γ hT hv
  symm
  refine subconeCoords_unique γ hT ((subconePoints γ T).add_mem hu hv)
    (fun j hj ↦ by simp [huzero j hj, hvzero j hj]) ?_
  simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, husum, hvsum, map_add]

private theorem subconeCoords_vertexVec (γ : GammaVec) {T : Finset (Fin (γ.dim + 1))}
    (hT : T ≠ Finset.univ) {j : Fin (γ.dim + 1)} (hj : j ∈ T) :
    subconeCoords γ hT (vertexVec γ j) = fun i ↦ if i = j then 1 else 0 := by
  symm
  refine subconeCoords_unique γ hT (vertexVec_mem_subconePoints γ hj)
    (fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hj) hi) ?_
  rw [Finset.sum_eq_single j]
  · simp only [↓reduceIte, one_smul]; ext k; simp [vertexVecR_apply]
  · intro i _ hij; simp [hij]
  · intro h; exact absurd hj h

private theorem subconeCoords_nsmul (γ : GammaVec) {T : Finset (Fin (γ.dim + 1))}
    (hT : T ≠ Finset.univ) {u : Fin γ.dim → ℤ} (hu : u ∈ subconePoints γ T) (n : ℕ) :
    subconeCoords γ hT (n • u) = (n : ℝ) • subconeCoords γ hT u := by
  have ⟨_, huzero, husum⟩ := subconeCoords_spec γ hT hu
  symm
  refine subconeCoords_unique γ hT (nsmul_mem hu n) (fun j hj ↦ by simp [huzero j hj]) ?_
  have hns : (n : ℝ) • intEmbed γ.dim u = intEmbed γ.dim (n • u) := by
    ext k; simp [intEmbed_apply, nsmul_eq_mul]
  rw [← hns, ← husum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [smul_smul]

private theorem subconeCoords_sum_nsmul (γ : GammaVec) {T : Finset (Fin (γ.dim + 1))}
    (hT : T ≠ Finset.univ) (b : T → ℕ) :
    subconeCoords γ hT (∑ i : T, b i • vertexVec γ i.1) =
      ∑ i : T, (b i : ℝ) • subconeCoords γ hT (vertexVec γ i.1) := by
  classical
  induction (Finset.univ : Finset T) using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]; symm
    exact subconeCoords_unique γ hT (subconePoints γ T).zero_mem (fun _ _ ↦ rfl) (by simp)
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      subconeCoords_add γ hT (nsmul_mem (vertexVec_mem_subconePoints γ a.2) _)
        (sum_mem fun i _ ↦ nsmul_mem (vertexVec_mem_subconePoints γ i.2) _),
      ih, subconeCoords_nsmul γ hT (vertexVec_mem_subconePoints γ a.2)]

private theorem isTPrimitive_iff_subconeCoords_lt_one (γ : GammaVec) {T : Finset (Fin (γ.dim + 1))}
    (hT : T ≠ Finset.univ) {u : Fin γ.dim → ℤ} (hu : u ∈ subconePoints γ T) :
    isTPrimitive γ T u ↔ ∀ j ∈ T, subconeCoords γ hT u j < 1 := by
  have ⟨hu0, huzero, husum⟩ := subconeCoords_spec γ hT hu
  constructor
  · intro hprim j hj; by_contra! hge
    have hmem : u - vertexVec γ j ∈ subconePoints γ T := by
      rw [mem_subconePoints_iff, mem_subconeT_iff]
      let a : Fin (γ.dim + 1) → ℝ :=
        fun i ↦ if i = j then subconeCoords γ hT u i - 1 else subconeCoords γ hT u i
      refine ⟨a, fun i ↦ by by_cases hij : i = j <;> simp [a, hij, hu0 i, hge],
        fun i hi ↦ by
          by_cases hij : i = j <;> [exact absurd (hij ▸ hj) hi; simp [a, hij, huzero i hi]], ?_⟩
      have hdiff : (∑ i ∈ T, a i • vertexVecR γ i) =
          (∑ i ∈ T, subconeCoords γ hT u i • vertexVecR γ i) - vertexVecR γ j := by
        have ha_split : ∀ i ∈ T, a i • vertexVecR γ i =
            subconeCoords γ hT u i • vertexVecR γ i - (if i = j then vertexVecR γ i else 0) :=
          fun i _ ↦ by
            by_cases hij : i = j
            · subst hij; simp [a, sub_smul]
            · simp [a, hij]
        rw [Finset.sum_congr rfl ha_split, Finset.sum_sub_distrib,
          Finset.sum_ite_eq' T j (fun i ↦ vertexVecR γ i),
          ite_eq_left_iff.mpr fun h ↦ absurd hj h]
      rw [hdiff, husum, map_sub]; congr 1; ext k; simp [vertexVecR_apply]
    exact hprim.2 j hj hmem
  · intro hlt; refine ⟨hu, fun j hj hmem ↦ ?_⟩
    have hcoord := congrArg (fun f ↦ f j)
      (subconeCoords_add γ hT hmem (vertexVec_mem_subconePoints γ hj))
    rw [show (u - vertexVec γ j) + vertexVec γ j = u by abel,
      subconeCoords_vertexVec γ hT hj] at hcoord
    simp only [Pi.add_apply, ↓reduceIte] at hcoord
    linarith [(subconeCoords_spec γ hT hmem).1 j, hlt j hj]

private theorem existsUnique_primitive_decomp (γ : GammaVec) {T : Finset (Fin (γ.dim + 1))}
    (hT : T ≠ Finset.univ) {v : Fin γ.dim → ℤ} (hv : v ∈ subconePoints γ T) :
    ∃! p : {u : Fin γ.dim → ℤ // isTPrimitive γ T u} × (T → ℕ),
      v = p.1.1 + ∑ j : T, p.2 j • vertexVec γ j.1 := by
  let b : T → ℕ := fun j ↦ Int.toNat ⌊subconeCoords γ hT v j.1⌋
  let u : Fin γ.dim → ℤ := v - ∑ j : T, b j • vertexVec γ j.1
  have hsum_b : (∑ j ∈ T, (if hj : j ∈ T then ((b ⟨j, hj⟩ : ℕ) : ℝ) else 0) •
        vertexVecR γ j) = intEmbed γ.dim (∑ j : T, b j • vertexVec γ j.1) := by
    let g : Fin (γ.dim + 1) → Fin γ.dim → ℝ :=
      fun j ↦ (if hj : j ∈ T then ((b ⟨j, hj⟩ : ℕ) : ℝ) else 0) • vertexVecR γ j
    have h1 : (∑ j ∈ T, g j) = ∑ j : T, ((b j : ℕ) : ℝ) • vertexVecR γ j.1 := by
      rw [← Finset.sum_coe_sort T g]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [g, j.2]
    rw [h1, map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ext k; simp [vertexVecR_apply]
  have hc_sum_eq :
      (∑ i ∈ T, (if i ∈ T then Int.fract (subconeCoords γ hT v i) else 0) • vertexVecR γ i) =
      intEmbed γ.dim u := by
    have hsum_v := (subconeCoords_spec γ hT hv).2.2
    have hc_eq :
        (∑ i ∈ T, (if i ∈ T then Int.fract (subconeCoords γ hT v i) else 0) • vertexVecR γ i) =
        (∑ i ∈ T, subconeCoords γ hT v i • vertexVecR γ i) -
          ∑ i ∈ T, (if hi : i ∈ T then ((b ⟨i, hi⟩ : ℕ) : ℝ) else 0) • vertexVecR γ i := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hfl0 : (0 : ℤ) ≤ ⌊subconeCoords γ hT v i⌋ :=
        Int.floor_nonneg.mpr ((subconeCoords_spec γ hT hv).1 i)
      have hb_eq : ((b ⟨i, hi⟩ : ℕ) : ℝ) = (⌊subconeCoords γ hT v i⌋ : ℝ) := by
        dsimp only [b]; exact_mod_cast Int.toNat_of_nonneg hfl0
      simp only [hi, ↓reduceIte, ↓reduceDIte]; rw [Int.fract, hb_eq, sub_smul]
    rw [hc_eq, hsum_v, hsum_b, ← map_sub]
  have hu_mem : u ∈ subconePoints γ T := (mem_subconePoints_iff γ T u).mpr
    ((mem_subconeT_iff γ T _).mpr ⟨fun i ↦ if i ∈ T then Int.fract (subconeCoords γ hT v i) else 0,
      fun i ↦ by by_cases hi : i ∈ T <;> simp [hi, Int.fract_nonneg],
      fun i hi ↦ by simp [hi], hc_sum_eq⟩)
  have hu_coord_eq : ∀ i, subconeCoords γ hT u i =
      if i ∈ T then Int.fract (subconeCoords γ hT v i) else 0 := fun i ↦
    congrArg (fun f ↦ f i) (subconeCoords_unique γ hT hu_mem
      (fun j hj ↦ by simp [hj]) hc_sum_eq).symm
  have hu_prim : isTPrimitive γ T u := (isTPrimitive_iff_subconeCoords_lt_one γ hT hu_mem).mpr
    fun j hj ↦ by
      rw [hu_coord_eq j, ite_eq_left_iff.mpr fun h ↦ absurd hj h]; exact Int.fract_lt_one _
  refine ⟨(⟨u, hu_prim⟩, b), by dsimp only [u]; abel, ?_⟩
  rintro ⟨⟨u', hu'⟩, b'⟩ hdecomp
  have hu'_coords := (isTPrimitive_iff_subconeCoords_lt_one γ hT hu'.1).mp hu'
  have hu'_coord0 := (subconeCoords_spec γ hT hu'.1).1
  have hsum_coord : ∀ j : T,
      subconeCoords γ hT v j.1 = subconeCoords γ hT u' j.1 + (b' j : ℝ) := by
    intro j; have h1 := congrArg (subconeCoords γ hT) hdecomp
    rw [subconeCoords_add γ hT hu'.1
        (sum_mem fun i _ ↦ nsmul_mem (vertexVec_mem_subconePoints γ i.2) _),
      subconeCoords_sum_nsmul γ hT b'] at h1
    have hval := congrArg (fun f ↦ f j.1) h1
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hval
    have hsingle :
        (∑ i : T, (b' i : ℝ) * subconeCoords γ hT (vertexVec γ i.1) j.1) = (b' j : ℝ) := by
      rw [Finset.sum_eq_single j]
      · rw [subconeCoords_vertexVec γ hT j.2]; simp
      · intro i _ hij; rw [subconeCoords_vertexVec γ hT i.2]
        simp [show j.1 ≠ i.1 from fun h ↦ hij (Subtype.ext h.symm)]
      · intro hj'; exact absurd (Finset.mem_univ j) hj'
    rw [hsingle] at hval; exact hval
  have hb'_eq : b' = b := funext fun j ↦ by
    have h0 : ((b' j : ℤ) : ℝ) ≤ (b' j : ℝ) + subconeCoords γ hT u' j.1 := by
      rw [Int.cast_natCast]; linarith [hu'_coord0 j.1]
    have h1 : (b' j : ℝ) + subconeCoords γ hT u' j.1 < ((b' j : ℤ) : ℝ) + 1 := by
      rw [Int.cast_natCast]; linarith [hu'_coords j.1 j.2]
    have hfl : ⌊subconeCoords γ hT v j.1⌋ = (b' j : ℤ) := by
      rw [hsum_coord j, add_comm, Int.floor_eq_iff]; exact ⟨h0, h1⟩
    dsimp only [b]; rw [hfl]; simp
  have hu'_eq : u' = u := by rw [hb'_eq] at hdecomp; exact eq_sub_of_add_eq hdecomp.symm
  exact Prod.ext (Subtype.ext hu'_eq) hb'_eq

private theorem weight_vertexVec_sum (γ : GammaVec) {T : Finset (Fin (γ.dim + 1))} (b : T → ℕ) :
    weight (∑ j : T, b j • vertexVec γ j.1) = ∑ j : T, (b j : ℤ) := by
  classical
  induction (Finset.univ : Finset T) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, weight_add, weight_nsmul,
      weight_vertexVec, mul_one, ih]

private theorem prim_unique_of_notMem_last (γ : GammaVec) {T : Finset (Fin (γ.dim + 1))}
    (hT : T ≠ Finset.univ) (hlast : Fin.last γ.dim ∉ T) {u : Fin γ.dim → ℤ}
    (hu : isTPrimitive γ T u) : u = 0 := by
  have hlt := (isTPrimitive_iff_subconeCoords_lt_one γ hT hu.1).mp hu
  have hspec := subconeCoords_spec γ hT hu.1
  have hzero_coeff : ∀ j ∈ T, subconeCoords γ hT u j = 0 := fun j hj ↦ by
    obtain ⟨m, hm⟩ := subconePoints_coeff_mul_denom_mem_int γ hT hspec.2.1 hspec.2.2 j hj
    rw [subconeDenom_eq_one_of_notMem_last γ hlast, Nat.cast_one, one_mul] at hm
    have hm0 : (0 : ℤ) ≤ m := by exact_mod_cast hm ▸ hspec.1 j
    have hm1 : m < (1 : ℤ) := by exact_mod_cast hm ▸ hlt j hj
    rw [hm, show m = 0 by omega, Int.cast_zero]
  have hemb : intEmbed γ.dim u = 0 := by
    rw [← hspec.2.2]; exact Finset.sum_eq_zero fun j hj ↦ by rw [hzero_coeff j hj, zero_smul]
  exact funext fun k ↦ Int.cast_injective (α := ℝ) (by
    simpa using congrArg (fun f : Fin γ.dim → ℝ ↦ f k) hemb)

private theorem prim_eq_of_coeff_last_eq (γ : GammaVec) {T : Finset (Fin (γ.dim + 1))}
    (hT : T ≠ Finset.univ) {u₁ u₂ : Fin γ.dim → ℤ}
    (hu₁ : isTPrimitive γ T u₁) (hu₂ : isTPrimitive γ T u₂)
    (hlast : subconeCoords γ hT u₁ (Fin.last γ.dim) = subconeCoords γ hT u₂ (Fin.last γ.dim)) :
    u₁ = u₂ := by
  let a₁ := subconeCoords γ hT u₁; let a₂ := subconeCoords γ hT u₂
  have hspec₁ := subconeCoords_spec γ hT hu₁.1; have hspec₂ := subconeCoords_spec γ hT hu₂.1
  have hlt₁ := (isTPrimitive_iff_subconeCoords_lt_one γ hT hu₁.1).mp hu₁
  have hlt₂ := (isTPrimitive_iff_subconeCoords_lt_one γ hT hu₂.1).mp hu₂
  have hdiff_sum : (∑ j ∈ T, (a₁ j - a₂ j) • vertexVecR γ j) = intEmbed γ.dim (u₁ - u₂) := by
    simp only [sub_smul, Finset.sum_sub_distrib, map_sub]
    change (∑ x ∈ T, a₁ x • vertexVecR γ x) - ∑ x ∈ T, a₂ x • vertexVecR γ x = _
    rw [hspec₁.2.2, hspec₂.2.2]
  have hcoord_eq_of_bounds : ∀ {j : Fin (γ.dim + 1)} {z : ℤ}, j ∈ T →
      a₁ j - a₂ j = (z : ℝ) → a₁ j = a₂ j := fun {j z} hj hcz ↦ by
    have hz1 : ((z : ℤ) : ℝ) < 1 := by rw [← hcz]; linarith [hspec₂.1 j, hlt₁ j hj]
    have hz2 : (-1 : ℝ) < ((z : ℤ) : ℝ) := by rw [← hcz]; linarith [hspec₁.1 j, hlt₂ j hj]
    have hltz : z < 1 := by exact_mod_cast hz1
    have hgtz : (-1 : ℤ) < z := by exact_mod_cast hz2
    have hz0 : z = 0 := by omega
    rw [hz0, Int.cast_zero] at hcz; linarith
  have hk_eq : ∀ k : Fin γ.dim, k.1 ≠ 0 → a₁ ⟨k.1, Nat.lt_succ_of_lt k.isLt⟩ =
      a₂ ⟨k.1, Nat.lt_succ_of_lt k.isLt⟩ := fun k hk0 ↦ by
    let kFin : Fin (γ.dim + 1) := ⟨k.1, Nat.lt_succ_of_lt k.isLt⟩
    have hcoord := congrArg (fun f : Fin γ.dim → ℝ ↦ f k) hdiff_sum
    have hsum_k : (∑ j ∈ T, (a₁ j - a₂ j) * (vertexVec γ j k : ℝ)) =
        (if kFin ∈ T then a₁ kFin - a₂ kFin else 0) := by
      have hterm : ∀ j ∈ T, (a₁ j - a₂ j) * (vertexVec γ j k : ℝ) =
          if j = kFin then a₁ j - a₂ j else 0 := fun j _ ↦ by
        by_cases hj_last : j = Fin.last γ.dim
        · subst hj_last
          have hj_ne : Fin.last γ.dim ≠ kFin := fun h ↦ k.isLt.ne (congrArg Fin.val h).symm
          rw [show a₁ (Fin.last γ.dim) = a₂ (Fin.last γ.dim) from hlast, sub_self, zero_mul,
            ite_eq_right_iff.mpr fun h ↦ absurd h hj_ne]
        · by_cases hj0 : j.1 = 0
          · have hj_ne : j ≠ kFin := fun h ↦
              hk0 (by have := congrArg Fin.val h; dsimp [kFin] at this; omega)
            rw [show j = 0 from Fin.ext hj0, vertexVec_zero_apply]
            simp [hk0, show (0 : Fin (γ.dim + 1)) ≠ kFin from fun h ↦
              hk0 (congrArg Fin.val h).symm]
          · have hj_lt : j.1 < γ.dim := by
              have := j.isLt; have : j.1 ≠ γ.dim := fun h ↦ hj_last (Fin.ext h); omega
            rw [vertexVec_mid_apply γ (Nat.pos_of_ne_zero hj0) hj_lt]
            by_cases hjk : j = kFin
            · subst hjk; simp [kFin, hk0]
            · simp [hk0, show k.1 ≠ j.1 from fun h ↦ hjk (Fin.ext h.symm), hjk]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vertexVecR_apply, intEmbed_apply,
      Pi.sub_apply] at hcoord
    rw [hsum_k] at hcoord
    by_cases hkT : kFin ∈ T
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hkT h] at hcoord
      exact hcoord_eq_of_bounds hkT hcoord
    · exact (hspec₁.2.1 kFin hkT).trans (hspec₂.2.1 kFin hkT).symm
  have hdiff0 : ∀ j ∈ T, j ≠ 0 → a₁ j = a₂ j := fun j hj hj0 ↦ by
    by_cases hj_last : j = Fin.last γ.dim
    · subst hj_last; exact hlast
    · have hj_lt : j.1 < γ.dim := by
        have := j.isLt; have : j.1 ≠ γ.dim := fun h ↦ hj_last (Fin.ext h); omega
      exact hk_eq ⟨j.1, hj_lt⟩ fun h ↦ hj0 (Fin.ext h)
  have h0_eq : a₁ 0 = a₂ 0 := by
    by_cases h0T : (0 : Fin (γ.dim + 1)) ∈ T
    · have h0coord := congrArg (fun f : Fin γ.dim → ℝ ↦ f ⟨0, γ.dim_pos⟩) hdiff_sum
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vertexVecR_apply,
        vertexVec_coord_zero, Int.cast_one, mul_one, intEmbed_apply, Pi.sub_apply] at h0coord
      have hsum_single : ∑ j ∈ T, (a₁ j - a₂ j) = a₁ 0 - a₂ 0 := by
        rw [Finset.sum_eq_single 0]
        · intro j hj hj0; rw [hdiff0 j hj hj0, sub_self]
        · intro h; exact absurd h0T h
      rw [hsum_single] at h0coord
      exact hcoord_eq_of_bounds h0T h0coord
    · exact (hspec₁.2.1 0 h0T).trans (hspec₂.2.1 0 h0T).symm
  have ha_eq : ∀ j ∈ T, a₁ j = a₂ j := fun j hj ↦ by
    by_cases hj0 : j = 0
    · subst hj0; exact h0_eq
    · exact hdiff0 j hj hj0
  have hemb : intEmbed γ.dim u₁ = intEmbed γ.dim u₂ := by
    rw [← hspec₁.2.2, ← hspec₂.2.2]
    exact Finset.sum_congr rfl fun j hj ↦ congrArg (· • vertexVecR γ j) (ha_eq j hj)
  exact funext fun k ↦ Int.cast_injective (α := ℝ) (by
    simpa using congrArg (fun f : Fin γ.dim → ℝ ↦ f k) hemb)

private theorem exists_primitive_of_coeff_last (γ : GammaVec) {T : Finset (Fin (γ.dim + 1))}
    (hT : T ≠ Finset.univ) (hlast : Fin.last γ.dim ∈ T) (c : Fin (subconeDenom γ T)) :
    ∃! u : {u : Fin γ.dim → ℤ // isTPrimitive γ T u},
      subconeCoords γ hT u.1 (Fin.last γ.dim) = (c.1 : ℝ) / (subconeDenom γ T : ℝ) ∧
      weight u.1 = fracWeightInt γ.p γ.q ((c.1 : ℚ) / (subconeDenom γ T : ℚ)) := by
  let d : ℕ := subconeDenom γ T
  have hd_pos : 0 < d := subconeDenom_pos γ hT
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  let t : ℚ := (c.1 : ℚ) / (d : ℚ)
  let num0Z : ℤ := (∑ i ∈ T.filter (fun i ↦ i ≠ 0 ∧ i.1 < γ.r), (c.1 : ℤ) * (coeffWeight γ i : ℤ)) -
    ∑ l ∈ T.filter (fun l ↦ γ.r ≤ l.1), (c.1 : ℤ) * (coeffWeight γ l : ℤ)
  let a : Fin (γ.dim + 1) → ℝ := fun j ↦
    if j ∉ T then 0
    else if j = 0 then ((num0Z % (d : ℤ) : ℤ) : ℝ) / (d : ℝ)
    else if j.1 < γ.r then ((-((c.1 : ℤ) * (coeffWeight γ j : ℤ)) % (d : ℤ) : ℤ) : ℝ) / (d : ℝ)
    else ((((c.1 : ℤ) * (coeffWeight γ j : ℤ)) % (d : ℤ) : ℤ) : ℝ) / (d : ℝ)
  have hmod_b : ∀ x : ℤ,
      0 ≤ ((x % (d : ℤ) : ℤ) : ℝ) / (d : ℝ) ∧ ((x % (d : ℤ) : ℤ) : ℝ) / (d : ℝ) < 1 := fun x ↦
    ⟨div_nonneg (by exact_mod_cast Int.emod_nonneg x (Int.natCast_ne_zero.mpr hd_pos.ne'))
      (Nat.cast_nonneg d),
     (div_lt_one (Nat.cast_pos.mpr hd_pos)).mpr
      (by exact_mod_cast Int.emod_lt_of_pos x (Int.natCast_pos.mpr hd_pos))⟩
  have ha_last : a (Fin.last γ.dim) = (c.1 : ℝ) / (d : ℝ) := by
    have hnot0 : Fin.last γ.dim ≠ 0 := by simpa [Fin.ext_iff] using γ.dim_pos.ne'
    have hnotr : ¬ (Fin.last γ.dim).1 < γ.r := by simpa using γ.r_le_dim
    simp only [a, hlast, not_true_eq_false, ↓reduceIte, hnot0, hnotr, coeffWeight_last]
    have hmod' : ((c.1 : ℤ) * ((1 : ℕ) : ℤ)) % (d : ℤ) = (c.1 : ℤ) := by
      simpa using Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast c.isLt)
    rw [hmod']; norm_cast
  have ha_bounds : ∀ j ∈ T, 0 ≤ a j ∧ a j < 1 := fun j hj ↦ by
    dsimp only [a]; rw [ite_eq_right_iff.mpr fun h ↦ absurd hj h]
    split_ifs <;> exact hmod_b _
  have hmiss_dvd : ∀ U : Finset (Fin (γ.dim + 1)),
      (∀ j ∈ U, j ∉ T) → (d : ℤ) ∣ ∑ j ∈ U, (coeffWeight γ j : ℤ) := fun U hU ↦
    Finset.dvd_sum fun j hj ↦ Int.natCast_dvd_natCast.mpr (subconeDenom_dvd_coeffWeight γ (hU j hj))
  have hS_cw_eq :
      (∑ j ∈ indexSPlus γ, (coeffWeight γ j : ℤ)) = ∑ j ∈ indexSMinus γ, (coeffWeight γ j : ℤ) := by
    have h3 := congrArg (Nat.cast (R := ℤ))
      ((sum_coeffWeight_lt_r γ).trans (sum_coeffWeight_ge_r γ).symm)
    push_cast at h3; rw [indexSPlus_def, indexSMinus_def]; exact h3
  have hmiss1 : (d : ℤ) ∣ ∑ j ∈ indexSPlus γ \ (T ∩ indexSPlus γ), (coeffWeight γ j : ℤ) :=
    hmiss_dvd _ fun j hj hjT ↦
      (Finset.mem_sdiff.mp hj).2 (Finset.mem_inter.mpr ⟨hjT, (Finset.mem_sdiff.mp hj).1⟩)
  have hmiss2 : (d : ℤ) ∣ ∑ j ∈ indexSMinus γ \ (T ∩ indexSMinus γ), (coeffWeight γ j : ℤ) :=
    hmiss_dvd _ fun j hj hjT ↦
      (Finset.mem_sdiff.mp hj).2 (Finset.mem_inter.mpr ⟨hjT, (Finset.mem_sdiff.mp hj).1⟩)
  have h1 : (∑ x ∈ indexSPlus γ \ (T ∩ indexSPlus γ), (coeffWeight γ x : ℤ)) +
      ∑ x ∈ T ∩ indexSPlus γ, (coeffWeight γ x : ℤ) =
      ∑ x ∈ indexSPlus γ, (coeffWeight γ x : ℤ) := by
    exact_mod_cast Finset.sum_sdiff
      (Finset.inter_subset_right : T ∩ indexSPlus γ ⊆ indexSPlus γ) (f := coeffWeight γ)
  have h2 : (∑ x ∈ indexSMinus γ \ (T ∩ indexSMinus γ), (coeffWeight γ x : ℤ)) +
      ∑ x ∈ T ∩ indexSMinus γ, (coeffWeight γ x : ℤ) =
      ∑ x ∈ indexSMinus γ, (coeffWeight γ x : ℤ) := by
    exact_mod_cast Finset.sum_sdiff
      (Finset.inter_subset_right : T ∩ indexSMinus γ ⊆ indexSMinus γ) (f := coeffWeight γ)
  have ha_sum0_eq :
      (∑ j ∈ T, a j) =
        ((∑ j ∈ T ∩ indexSPlus γ, ((-((c.1 : ℤ) * (coeffWeight γ j : ℤ)) % (d : ℤ) : ℤ) : ℝ)) +
         ∑ j ∈ T ∩ indexSMinus γ, ((((c.1 : ℤ) * (coeffWeight γ j : ℤ)) % (d : ℤ) : ℤ) : ℝ)) /
        (d : ℝ) := by
    have hpart : (T ∩ indexSPlus γ) ∪ (T ∩ indexSMinus γ) = T := by
      rw [← Finset.inter_union_distrib_left, indexSPlus_union_indexSMinus, Finset.inter_univ]
    have hdisj : Disjoint (T ∩ indexSPlus γ) (T ∩ indexSMinus γ) :=
      (disjoint_indexSPlus_indexSMinus γ).mono Finset.inter_subset_right Finset.inter_subset_right
    by_cases h0T : (0 : Fin (γ.dim + 1)) ∈ T
    · have h0_in_plus : (0 : Fin (γ.dim + 1)) ∈ T ∩ indexSPlus γ :=
        Finset.mem_inter.mpr ⟨h0T, zero_mem_indexSPlus γ⟩
      let S_plus := T.filter fun j ↦ j ≠ 0 ∧ j.1 < γ.r
      let S_minus := T.filter fun j ↦ γ.r ≤ j.1
      have hSp_eq : (T ∩ indexSPlus γ).erase 0 = S_plus := by
        ext j; simp only [Finset.mem_erase, Finset.mem_inter, mem_indexSPlus_iff,
          Finset.mem_filter, S_plus]; tauto
      have hSm_eq : T ∩ indexSMinus γ = S_minus := by
        ext j; simp only [Finset.mem_inter, mem_indexSMinus_iff, Finset.mem_filter, S_minus]
      have hplus0 : ∑ j ∈ T ∩ indexSPlus γ, (coeffWeight γ j : ℤ) =
          (coeffWeight γ 0 : ℤ) + ∑ j ∈ S_plus, (coeffWeight γ j : ℤ) := by
        rw [← Finset.add_sum_erase (T ∩ indexSPlus γ) _ h0_in_plus, hSp_eq]
      have h0dvd : (d : ℤ) ∣ num0Z + (c.1 : ℤ) * (coeffWeight γ 0 : ℤ) := by
        have hs1 : (∑ i ∈ S_plus, (c.1 : ℤ) * (coeffWeight γ i : ℤ)) =
            (c.1 : ℤ) * ∑ i ∈ S_plus, (coeffWeight γ i : ℤ) := (Finset.mul_sum _ _ _).symm
        have hs2 : (∑ l ∈ S_minus, (c.1 : ℤ) * (coeffWeight γ l : ℤ)) =
            (c.1 : ℤ) * ∑ l ∈ S_minus, (coeffWeight γ l : ℤ) := (Finset.mul_sum _ _ _).symm
        have hid : num0Z + (c.1 : ℤ) * (coeffWeight γ 0 : ℤ) = (c.1 : ℤ) *
            ((∑ j ∈ indexSMinus γ \ (T ∩ indexSMinus γ), (coeffWeight γ j : ℤ)) -
             (∑ j ∈ indexSPlus γ \ (T ∩ indexSPlus γ), (coeffWeight γ j : ℤ))) := by
          change (∑ i ∈ S_plus, (c.1 : ℤ) * (coeffWeight γ i : ℤ)) -
            (∑ l ∈ S_minus, (c.1 : ℤ) * (coeffWeight γ l : ℤ)) +
            (c.1 : ℤ) * (coeffWeight γ 0 : ℤ) = _
          rw [hs1, hs2, ← hSm_eq]
          have hsum_eq : (∑ x ∈ S_plus, (coeffWeight γ x : ℤ)) + (coeffWeight γ 0 : ℤ) -
              ∑ x ∈ T ∩ indexSMinus γ, (coeffWeight γ x : ℤ) =
              (∑ j ∈ indexSMinus γ \ (T ∩ indexSMinus γ), (coeffWeight γ j : ℤ)) -
              ∑ j ∈ indexSPlus γ \ (T ∩ indexSPlus γ), (coeffWeight γ j : ℤ) := by
            linarith [hS_cw_eq, h1, h2, hplus0]
          rw [← hsum_eq]; ring
        rw [hid]; exact dvd_mul_of_dvd_right (dvd_sub hmiss2 hmiss1) _
      have ha0_eq :
          a 0 = (((-((c.1 : ℤ) * (coeffWeight γ 0 : ℤ)) % (d : ℤ) : ℤ)) : ℝ) / (d : ℝ) := by
        have hmod_eq : num0Z % (d : ℤ) = (-((c.1 : ℤ) * (coeffWeight γ 0 : ℤ))) % (d : ℤ) :=
          Int.ModEq.eq (Int.modEq_iff_dvd.mpr (by convert dvd_neg.mpr h0dvd using 1; ring))
        have ha0_raw : a 0 = ((num0Z % (d : ℤ) : ℤ) : ℝ) / (d : ℝ) := by
          simp only [a, h0T, not_true_eq_false, ↓reduceIte]
        rw [ha0_raw, hmod_eq]
      have hp_sum : ∑ j ∈ S_plus, a j =
          ∑ j ∈ S_plus, (((-((c.1 : ℤ) * (coeffWeight γ j : ℤ)) % (d : ℤ) : ℤ) : ℝ) / (d : ℝ)) :=
        Finset.sum_congr rfl fun j hj ↦ by
          have h := Finset.mem_filter.mp hj; simp [a, h.1, h.2.1, h.2.2]
      have hq_sum : ∑ j ∈ S_minus, a j =
          ∑ j ∈ S_minus, (((((c.1 : ℤ) * (coeffWeight γ j : ℤ)) % (d : ℤ) : ℤ) : ℝ) / (d : ℝ)) :=
        Finset.sum_congr rfl fun j hj ↦ by
          have h := Finset.mem_filter.mp hj
          have hj0 : j ≠ 0 := fun h0 ↦ by have := γ.hr; rw [h0] at h; simp at h; omega
          simp [a, h.1, hj0, show ¬ j.1 < γ.r by omega]
      conv_lhs => rw [← hpart, Finset.sum_union hdisj,
        ← Finset.add_sum_erase (T ∩ indexSPlus γ) a h0_in_plus, hSp_eq, hSm_eq]
      rw [ha0_eq, hp_sum, hq_sum, ← Finset.add_sum_erase (T ∩ indexSPlus γ)
        (fun j ↦ ((-((c.1 : ℤ) * (coeffWeight γ j : ℤ)) % (d : ℤ) : ℤ) : ℝ)) h0_in_plus,
        hSp_eq, hSm_eq]
      simp only [Finset.sum_div, add_div]
    · conv_lhs => rw [← hpart, Finset.sum_union hdisj]
      rw [add_div, Finset.sum_div, Finset.sum_div]
      congr 1
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have h := Finset.mem_inter.mp hj
        simp [a, h.1, show j ≠ 0 from fun h0 ↦ h0T (h0 ▸ h.1), (mem_indexSPlus_iff γ j).mp h.2]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have h := Finset.mem_inter.mp hj; have hjr := (mem_indexSMinus_iff γ j).mp h.2
        simp [a, h.1, show j ≠ 0 from fun h0 ↦ h0T (h0 ▸ h.1), show ¬ j.1 < γ.r by omega]
  have hsum_int : ∃ v : Fin γ.dim → ℤ, (∑ j ∈ T, a j • vertexVecR γ j) = intEmbed γ.dim v := by
    have hcoord_int : ∀ k : Fin γ.dim, ∃ z : ℤ, (∑ j ∈ T, a j • vertexVecR γ j) k = (z : ℝ) := by
      intro k; rw [Finset.sum_apply]; simp only [Pi.smul_apply, smul_eq_mul, vertexVecR_apply]
      by_cases hk0 : k.1 = 0
      · have hk_eq : k = ⟨0, γ.dim_pos⟩ := Fin.ext hk0
        subst hk_eq; simp_rw [vertexVec_coord_zero, Int.cast_one, mul_one]; rw [ha_sum0_eq]
        let S1 := T ∩ indexSPlus γ; let S2 := T ∩ indexSMinus γ
        let totalZ : ℤ := (∑ j ∈ S1, -((c.1 : ℤ) * (coeffWeight γ j : ℤ)) % (d : ℤ)) +
          ∑ j ∈ S2, ((c.1 : ℤ) * (coeffWeight γ j : ℤ)) % (d : ℤ)
        have hs1 : (∑ j ∈ S1, -((c.1 : ℤ) * (coeffWeight γ j : ℤ)) % (d : ℤ)) ≡
            -(c.1 : ℤ) * (∑ j ∈ S1, (coeffWeight γ j : ℤ)) [ZMOD (d : ℤ)] := by
          have hlin : (∑ x ∈ S1, -((c.1 : ℤ) * (coeffWeight γ x : ℤ))) =
              -(c.1 : ℤ) * ∑ j ∈ S1, (coeffWeight γ j : ℤ) := by
            rw [Finset.sum_neg_distrib, ← Finset.mul_sum, neg_mul]
          exact hlin ▸ Int.ModEq.sum fun j _ ↦ Int.mod_modEq _ (d : ℤ)
        have hs2 : (∑ j ∈ S2, ((c.1 : ℤ) * (coeffWeight γ j : ℤ)) % (d : ℤ)) ≡
            (c.1 : ℤ) * (∑ j ∈ S2, (coeffWeight γ j : ℤ)) [ZMOD (d : ℤ)] := by
          have hlin : (∑ x ∈ S2, (c.1 : ℤ) * (coeffWeight γ x : ℤ)) =
              (c.1 : ℤ) * ∑ j ∈ S2, (coeffWeight γ j : ℤ) := (Finset.mul_sum _ _ _).symm
          exact hlin ▸ Int.ModEq.sum fun j _ ↦ Int.mod_modEq _ (d : ℤ)
        have hdvd_diff : (d : ℤ) ∣ -(c.1 : ℤ) * (∑ j ∈ S1, (coeffWeight γ j : ℤ)) +
            (c.1 : ℤ) * (∑ j ∈ S2, (coeffWeight γ j : ℤ)) := by
          have hsum_diff : -(∑ j ∈ S1, (coeffWeight γ j : ℤ)) + ∑ j ∈ S2, (coeffWeight γ j : ℤ) =
              (∑ j ∈ indexSPlus γ \ S1, (coeffWeight γ j : ℤ)) -
              ∑ j ∈ indexSMinus γ \ S2, (coeffWeight γ j : ℤ) := by
            change -(∑ j ∈ T ∩ indexSPlus γ, (coeffWeight γ j : ℤ)) +
              ∑ j ∈ T ∩ indexSMinus γ, (coeffWeight γ j : ℤ) = _
            linarith [hS_cw_eq, h1, h2]
          have heq : -(c.1 : ℤ) * (∑ j ∈ S1, (coeffWeight γ j : ℤ)) +
              (c.1 : ℤ) * (∑ j ∈ S2, (coeffWeight γ j : ℤ)) = (c.1 : ℤ) *
              ((∑ j ∈ indexSPlus γ \ S1, (coeffWeight γ j : ℤ)) -
               (∑ j ∈ indexSMinus γ \ S2, (coeffWeight γ j : ℤ))) := by
            rw [← hsum_diff]; ring
          rw [heq]; exact dvd_mul_of_dvd_right (dvd_sub hmiss1 hmiss2) _
        obtain ⟨z, hz⟩ := Int.modEq_zero_iff_dvd.mp
          ((hs1.add hs2).trans (Int.modEq_zero_iff_dvd.mpr hdvd_diff))
        refine ⟨z, ?_⟩
        have hnum : ((∑ j ∈ S1, ((-((c.1 : ℤ) * (coeffWeight γ j : ℤ)) % (d : ℤ) : ℤ) : ℝ)) +
            ∑ j ∈ S2, ((((c.1 : ℤ) * (coeffWeight γ j : ℤ)) % (d : ℤ) : ℤ) : ℝ)) =
            (totalZ : ℝ) := by
          push_cast [totalZ]; rfl
        have hzR : (totalZ : ℝ) = (d : ℝ) * (z : ℝ) := by dsimp only [totalZ]; exact_mod_cast hz
        rw [hnum, hzR, mul_div_cancel_left₀ _ hd_ne]
      · have hk_pos : 1 ≤ k.1 := Nat.pos_of_ne_zero hk0
        let kFin : Fin (γ.dim + 1) := ⟨k.1, Nat.lt_succ_of_lt k.isLt⟩
        have hk_ne_last : kFin ≠ Fin.last γ.dim := fun h ↦ k.isLt.ne (congrArg Fin.val h)
        have h0_ne_k : (0 : Fin (γ.dim + 1)) ≠ kFin := fun h ↦ hk0 (congrArg Fin.val h).symm
        have hlast_coord : vertexVec γ (Fin.last γ.dim) k = coeffSign γ kFin := by
          rw [vertexVec_last_apply, coeffSign_def, coeffWeight_def]
          split_ifs with hr <;> simp [kFin]
        have hrest_zero : ∀ j ∈ T, j ≠ kFin → j ≠ Fin.last γ.dim →
            a j * (vertexVec γ j k : ℝ) = 0 := fun j _ hjk hjlast ↦ by
          have hj_lt : j.1 < γ.dim := by
            have := j.isLt; have : j.1 ≠ γ.dim := fun h ↦ hjlast (Fin.ext h); omega
          by_cases hj0 : j.1 = 0
          · rw [show j = 0 from Fin.ext hj0, vertexVec_zero_apply]; simp [hk0]
          · rw [vertexVec_mid_apply γ (Nat.pos_of_ne_zero hj0) hj_lt]
            simp [hk0, show k.1 ≠ j.1 from fun h ↦ hjk (Fin.ext h.symm)]
        have hk_sum : (∑ j ∈ T, a j * (vertexVec γ j k : ℝ)) =
            (if kFin ∈ T then a kFin else 0) + a (Fin.last γ.dim) * (coeffSign γ kFin : ℝ) := by
          by_cases hkT : kFin ∈ T
          · have hT_sub : {kFin, Fin.last γ.dim} ⊆ T := fun x hx ↦
              (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ hkT)
                (fun h ↦ (Finset.mem_singleton.mp h) ▸ hlast)
            rw [← Finset.sum_sdiff hT_sub]
            have hrest : ∑ j ∈ T \ {kFin, Fin.last γ.dim}, a j * (vertexVec γ j k : ℝ) = 0 :=
              Finset.sum_eq_zero fun j hj ↦ by
                have := (Finset.mem_sdiff.mp hj).2
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this
                exact hrest_zero j (Finset.mem_sdiff.mp hj).1 this.1 this.2
            have hpair : ∑ j ∈ {kFin, Fin.last γ.dim}, a j * (vertexVec γ j k : ℝ) =
                a kFin + a (Fin.last γ.dim) * (coeffSign γ kFin : ℝ) := by
              rw [Finset.sum_pair hk_ne_last, vertexVec_mid_apply γ hk_pos k.isLt]
              simp [kFin, hlast_coord]
            rw [hrest, zero_add, hpair, ite_eq_left_iff.mpr fun h ↦ absurd hkT h]
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkT, zero_add,
              ← Finset.add_sum_erase T _ hlast]
            have hrest : ∑ j ∈ T.erase (Fin.last γ.dim), a j * (vertexVec γ j k : ℝ) = 0 :=
              Finset.sum_eq_zero fun j hj ↦ hrest_zero j (Finset.mem_erase.mp hj).2
                (fun h ↦ hkT (h ▸ (Finset.mem_erase.mp hj).2)) (Finset.mem_erase.mp hj).1
            rw [hrest, add_zero, hlast_coord]
        rw [hk_sum, ha_last]
        by_cases hkT : kFin ∈ T
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hkT h]
          have h0 : kFin ≠ 0 := h0_ne_k.symm
          by_cases hkr : kFin.1 < γ.r
          · have ha_k : a kFin =
                ((-((c.1 : ℤ) * (coeffWeight γ kFin : ℤ)) % (d : ℤ) : ℤ) : ℝ) / (d : ℝ) := by
              simp [a, hkT, h0, hkr]
            have hcs : (coeffSign γ kFin : ℝ) = (coeffWeight γ kFin : ℝ) := by
              rw [coeffSign_def]; simp [hkr]
            obtain ⟨z, hz⟩ := Int.modEq_zero_iff_dvd.mp (by
              simpa [add_neg_cancel] using
                (Int.mod_modEq (-((c.1 : ℤ) * (coeffWeight γ kFin : ℤ)))
                (d : ℤ)).add_right ((c.1 : ℤ) * (coeffWeight γ kFin : ℤ)))
            refine ⟨z, ?_⟩
            have hzR : ((-((c.1 : ℤ) * (coeffWeight γ kFin : ℤ)) % (d : ℤ) : ℤ) : ℝ) +
                (c.1 : ℝ) * (coeffWeight γ kFin : ℝ) = (d : ℝ) * (z : ℝ) := by exact_mod_cast hz
            rw [ha_k, hcs]; calc _ =
                (((-((c.1 : ℤ) * (coeffWeight γ kFin : ℤ)) % (d : ℤ) : ℤ) : ℝ) +
                (c.1 : ℝ) * (coeffWeight γ kFin : ℝ)) / (d : ℝ) := by ring
              _ = (z : ℝ) := by rw [hzR, mul_div_cancel_left₀ _ hd_ne]
          · have ha_k : a kFin =
                ((((c.1 : ℤ) * (coeffWeight γ kFin : ℤ)) % (d : ℤ) : ℤ) : ℝ) / (d : ℝ) := by
              simp [a, hkT, h0, hkr]
            have hcs : (coeffSign γ kFin : ℝ) = -(coeffWeight γ kFin : ℝ) := by
              rw [coeffSign_def]; simp [hkr]
            obtain ⟨z, hz⟩ := Int.modEq_zero_iff_dvd.mp (by
              simpa [sub_self] using (Int.mod_modEq ((c.1 : ℤ) * (coeffWeight γ kFin : ℤ))
                (d : ℤ)).sub_right ((c.1 : ℤ) * (coeffWeight γ kFin : ℤ)))
            refine ⟨z, ?_⟩
            have hzR : (((((c.1 : ℤ) * (coeffWeight γ kFin : ℤ)) % (d : ℤ) : ℤ) : ℝ) -
                (c.1 : ℝ) * (coeffWeight γ kFin : ℝ)) = (d : ℝ) * (z : ℝ) := by exact_mod_cast hz
            rw [ha_k, hcs]; calc _ =
                (((((c.1 : ℤ) * (coeffWeight γ kFin : ℤ)) % (d : ℤ) : ℤ) : ℝ) -
                (c.1 : ℝ) * (coeffWeight γ kFin : ℝ)) / (d : ℝ) := by ring
              _ = (z : ℝ) := by rw [hzR, mul_div_cancel_left₀ _ hd_ne]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkT, zero_add]
          have hcw_dvd : (d : ℤ) ∣ coeffSign γ kFin := by
            have hdvd_nat := Int.natCast_dvd_natCast.mpr (subconeDenom_dvd_coeffWeight γ hkT)
            rw [coeffSign_def]; split_ifs <;> [exact hdvd_nat; exact dvd_neg.mpr hdvd_nat]
          obtain ⟨z, hz⟩ := dvd_mul_of_dvd_right hcw_dvd (c.1 : ℤ)
          have hzR : (c.1 : ℝ) * (coeffSign γ kFin : ℝ) = (d : ℝ) * (z : ℝ) := by exact_mod_cast hz
          exact ⟨z, by rw [div_mul_eq_mul_div, hzR, mul_div_cancel_left₀ _ hd_ne]⟩
    choose v hv_coord using hcoord_int
    exact ⟨v, funext fun k ↦ (hv_coord k).trans (by simp)⟩
  obtain ⟨u, hu_sum⟩ := hsum_int
  have hu_mem : u ∈ subconePoints γ T := (mem_subconePoints_iff γ T u).mpr
    ((mem_subconeT_iff γ T _).mpr ⟨a, fun j ↦ by
      by_cases hj : j ∈ T <;> [exact (ha_bounds j hj).1; simp [a, hj]],
      fun j hj ↦ by simp [a, hj], hu_sum⟩)
  have hu_coords : a = subconeCoords γ hT u :=
    subconeCoords_unique γ hT hu_mem (fun j hj ↦ by simp [a, hj]) hu_sum
  have hu_prim : isTPrimitive γ T u := (isTPrimitive_iff_subconeCoords_lt_one γ hT hu_mem).mpr
    fun j hj ↦ hu_coords ▸ (ha_bounds j hj).2
  have hu_weight : weight u = fracWeightInt γ.p γ.q t := by
    have hfract_neg_eq : ∀ m : ℕ, Int.fract (-(m : ℚ) * t) =
        (((-((c.1 : ℤ) * (m : ℤ)) % (d : ℤ) : ℤ) : ℚ) / (d : ℚ)) := fun m ↦ by
      rw [show -(m : ℚ) * t = ((-((c.1 : ℤ) * (m : ℤ)) : ℤ) : ℚ) / (d : ℚ) by
        dsimp only [t]; push_cast; ring, Int.fract_div_intCast_eq_div_intCast_mod]
    have hfract_pos_eq : ∀ m : ℕ, Int.fract ((m : ℚ) * t) =
        (((((c.1 : ℤ) * (m : ℤ)) % (d : ℤ) : ℤ) : ℚ) / (d : ℚ)) := fun m ↦ by
      rw [show (m : ℚ) * t = ((((c.1 : ℤ) * (m : ℤ) : ℤ) : ℚ) / (d : ℚ)) by
        dsimp only [t]; push_cast; ring, Int.fract_div_intCast_eq_div_intCast_mod]
    have hmod_zero_of_notMem : ∀ j ∉ T, (((c.1 : ℤ) * (coeffWeight γ j : ℤ)) % (d : ℤ) = 0) ∧
        ((-((c.1 : ℤ) * (coeffWeight γ j : ℤ))) % (d : ℤ) = 0) := fun j hj ↦ by
      have hdvd := Int.natCast_dvd_natCast.mpr (subconeDenom_dvd_coeffWeight γ hj)
      exact ⟨Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdvd _),
        Int.emod_eq_zero_of_dvd (dvd_neg.mpr (dvd_mul_of_dvd_right hdvd _))⟩
    have hp_sum : ∑ i : Fin γ.r, Int.fract (-(γ.p i : ℚ) * t) =
        ∑ j ∈ indexSPlus γ, (((-((c.1 : ℤ) * (coeffWeight γ j : ℤ)) % (d : ℤ) : ℤ) : ℚ) /
          (d : ℚ)) := by
      refine sum_indexSPlus_eq γ _ _ ?_ ?_
      · rw [hfract_neg_eq]; congr 3; rw [coeffWeight_def]; simp
      · intro i hi; rw [hfract_neg_eq, coeffWeight_SPlus_succ i hi]
    have hq_sum : ∑ l : Fin γ.s, Int.fract ((γ.q l : ℚ) * t) =
        ∑ j ∈ indexSMinus γ, (((((c.1 : ℤ) * (coeffWeight γ j : ℤ)) % (d : ℤ) : ℤ) : ℚ) /
          (d : ℚ)) := sum_indexSMinus_eq γ _ _ fun l ↦ by rw [hfract_pos_eq, coeffWeight_SMinus]
    have hplus_T : (∑ j ∈ indexSPlus γ,
          (((-((c.1 : ℤ) * (coeffWeight γ j : ℤ)) % (d : ℤ) : ℤ) : ℚ) / (d : ℚ))) =
        ∑ j ∈ T ∩ indexSPlus γ,
          (((-((c.1 : ℤ) * (coeffWeight γ j : ℤ)) % (d : ℤ) : ℤ) : ℚ) / (d : ℚ)) := by
      symm; refine Finset.sum_subset Finset.inter_subset_right fun j hj1 hj2 ↦ ?_
      rw [(hmod_zero_of_notMem j fun h ↦ hj2 (Finset.mem_inter.mpr ⟨h, hj1⟩)).2]; simp
    have hminus_T : (∑ j ∈ indexSMinus γ,
          (((((c.1 : ℤ) * (coeffWeight γ j : ℤ)) % (d : ℤ) : ℤ) : ℚ) / (d : ℚ))) =
        ∑ j ∈ T ∩ indexSMinus γ,
          (((((c.1 : ℤ) * (coeffWeight γ j : ℤ)) % (d : ℤ) : ℤ) : ℚ) / (d : ℚ)) := by
      symm; refine Finset.sum_subset Finset.inter_subset_right fun j hj1 hj2 ↦ ?_
      rw [(hmod_zero_of_notMem j fun h ↦ hj2 (Finset.mem_inter.mpr ⟨h, hj1⟩)).1]; simp
    have hw0 : (weight u : ℝ) = ∑ j ∈ T, a j := by
      rw [weight_of_pos γ.dim_pos]
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
        (congrArg (fun f : Fin γ.dim → ℝ ↦ f ⟨0, γ.dim_pos⟩) hu_sum).symm
    have hw_R : (weight u : ℝ) = ((fracWeightInt γ.p γ.q t : ℤ) : ℝ) := by
      have hq : (fracWeightInt γ.p γ.q t : ℚ) =
          (∑ j ∈ T ∩ indexSPlus γ,
              (((-((c.1 : ℤ) * (coeffWeight γ j : ℤ)) % (d : ℤ) : ℤ) : ℚ) / (d : ℚ))) +
          ∑ j ∈ T ∩ indexSMinus γ,
              (((((c.1 : ℤ) * (coeffWeight γ j : ℤ)) % (d : ℤ) : ℤ) : ℚ) / (d : ℚ)) := by
        rw [← fracWeight_eq_fracWeightInt γ.h_sum, fracWeight_def, hp_sum, hq_sum, hplus_T,
          hminus_T]
      have hR := congrArg (Rat.cast (K := ℝ)) hq; push_cast at hR
      rw [hw0, ha_sum0_eq, add_div, Finset.sum_div, Finset.sum_div]; exact hR.symm
    exact_mod_cast hw_R
  refine ⟨⟨u, hu_prim⟩, ⟨(congrArg (fun f ↦ f (Fin.last γ.dim)) hu_coords).symm.trans ha_last,
    hu_weight⟩, ?_⟩
  rintro ⟨u', hu'⟩ ⟨hlast', _⟩
  exact Subtype.ext (prim_eq_of_coeff_last_eq γ hT hu' hu_prim
    (hlast'.trans (ha_last.symm.trans (congrArg (fun f ↦ f (Fin.last γ.dim)) hu_coords))))

private noncomputable def finToPrimLast (γ : GammaVec) {T : Finset (Fin (γ.dim + 1))}
    (hT : T ≠ Finset.univ) (hlast : Fin.last γ.dim ∈ T) (c : Fin (subconeDenom γ T)) :
    {u : Fin γ.dim → ℤ // isTPrimitive γ T u} :=
  Classical.choose (exists_primitive_of_coeff_last γ hT hlast c)

private theorem finToPrimLast_bijective (γ : GammaVec) {T : Finset (Fin (γ.dim + 1))}
    (hT : T ≠ Finset.univ) (hlast : Fin.last γ.dim ∈ T) :
    Function.Bijective (finToPrimLast γ hT hlast) := by
  refine ⟨fun c₁ c₂ heq ↦ ?_, fun u ↦ ?_⟩
  · have h1 := (Classical.choose_spec (exists_primitive_of_coeff_last γ hT hlast c₁)).1.1
    have h2 := (Classical.choose_spec (exists_primitive_of_coeff_last γ hT hlast c₂)).1.1
    have h1' : subconeCoords γ hT (finToPrimLast γ hT hlast c₂).1 (Fin.last γ.dim) =
        (c₁.1 : ℝ) / (subconeDenom γ T : ℝ) := by
      have hc := congrArg (fun u : {u : Fin γ.dim → ℤ // isTPrimitive γ T u} ↦
        subconeCoords γ hT u.1 (Fin.last γ.dim)) heq
      exact hc.symm.trans h1
    have hd_ne : (subconeDenom γ T : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (subconeDenom_pos γ hT).ne'
    exact Fin.ext (Nat.cast_injective ((div_left_inj₀ hd_ne).mp (h1'.symm.trans h2)))
  · have hspec := subconeCoords_spec γ hT u.2.1
    have hlt := (isTPrimitive_iff_subconeCoords_lt_one γ hT u.2.1).mp u.2
    obtain ⟨m, hm⟩ := subconePoints_coeff_mul_denom_mem_int γ hT
      hspec.2.1 hspec.2.2 (Fin.last γ.dim) hlast
    have hm0 : (0 : ℤ) ≤ m := by
      exact_mod_cast hm ▸ mul_nonneg (Nat.cast_nonneg _) (hspec.1 (Fin.last γ.dim))
    have hmd : m < (subconeDenom γ T : ℤ) := by
      have hd_pos : (0 : ℝ) < (subconeDenom γ T : ℝ) :=
        Nat.cast_pos.mpr (subconeDenom_pos γ hT)
      exact_mod_cast (show (m : ℝ) < (subconeDenom γ T : ℝ) from
        hm ▸ mul_lt_of_lt_one_right hd_pos (hlt (Fin.last γ.dim) hlast))
    let c : Fin (subconeDenom γ T) := ⟨m.toNat, by omega⟩
    refine ⟨c, ?_⟩
    have hclast : subconeCoords γ hT u.1 (Fin.last γ.dim) =
        (c.1 : ℝ) / (subconeDenom γ T : ℝ) := by
      have hd_ne : (subconeDenom γ T : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (subconeDenom_pos γ hT).ne'
      have hcR : (c.1 : ℝ) = (m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hm0
      rw [hcR, ← hm, mul_div_cancel_left₀ _ hd_ne]
    have hch := Classical.choose_spec (exists_primitive_of_coeff_last γ hT hlast c)
    exact Subtype.ext (prim_eq_of_coeff_last_eq γ hT (finToPrimLast γ hT hlast c).2 u.2
      (hch.1.1.trans hclast.symm))

private noncomputable def primEquivFin (γ : GammaVec) {T : Finset (Fin (γ.dim + 1))}
    (hT : T ≠ Finset.univ) :
    {u : Fin γ.dim → ℤ // isTPrimitive γ T u} ≃ Fin (subconeDenom γ T) := by
  classical
  by_cases hlast : Fin.last γ.dim ∈ T
  · exact (Equiv.ofBijective _ (finToPrimLast_bijective γ hT hlast)).symm
  · have huniq : Unique {u : Fin γ.dim → ℤ // isTPrimitive γ T u} :=
      { default := ⟨0, (subconePoints γ T).zero_mem, fun j _ hmem ↦ by
          have h0 : weight (0 - vertexVec γ j) = -1 := by
            rw [zero_sub, weight_of_pos γ.dim_pos]; simp [vertexVec_coord_zero]
          have hnn := weight_nonneg_of_mem_conePoints γ (subconePoints_le_conePoints γ T hmem)
          omega⟩
        uniq := fun u ↦ Subtype.ext (prim_unique_of_notMem_last γ hT hlast u.2) }
    have hfin : Unique (Fin (subconeDenom γ T)) := by
      rw [subconeDenom_eq_one_of_notMem_last γ hlast]; exact inferInstance
    exact Equiv.ofUnique _ _

private theorem primEquivFin_weight (γ : GammaVec) {T : Finset (Fin (γ.dim + 1))}
    (hT : T ≠ Finset.univ) (u : {u : Fin γ.dim → ℤ // isTPrimitive γ T u}) :
    weight u.1 = fracWeightInt γ.p γ.q
      (((primEquivFin γ hT u).1 : ℚ) / (subconeDenom γ T : ℚ)) := by
  classical
  by_cases hlast : Fin.last γ.dim ∈ T
  · have heq_fn : primEquivFin γ hT u =
        (Equiv.ofBijective _ (finToPrimLast_bijective γ hT hlast)).symm u := by
      simp [primEquivFin, hlast]
    rw [heq_fn]
    set c := (Equiv.ofBijective _ (finToPrimLast_bijective γ hT hlast)).symm u
    have hc_eq : finToPrimLast γ hT hlast c = u :=
      (Equiv.ofBijective _ (finToPrimLast_bijective γ hT hlast)).apply_symm_apply u
    have hspec := (Classical.choose_spec (exists_primitive_of_coeff_last γ hT hlast c)).1.2
    rw [← hc_eq]; exact hspec
  · have hu0 : u.1 = 0 := prim_unique_of_notMem_last γ hT hlast u.2
    have hzero : (primEquivFin γ hT u).1 = 0 := by
      have hd1 : subconeDenom γ T = 1 := subconeDenom_eq_one_of_notMem_last γ hlast
      have hlt := (primEquivFin γ hT u).isLt
      omega
    rw [hu0, weight_zero, hzero, Nat.cast_zero, zero_div, fracWeightInt_zero γ.p γ.q γ.h_sum]

private theorem card_tuples_sum_eq (n k : ℕ) :
    (Nat.card {b : Fin n → ℕ // ∑ i, b i = k} : ℤ) =
      PowerSeries.coeff k ((PowerSeries.mk 1 : PowerSeries ℤ) ^ n) := by
  induction n generalizing k with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one]
    rcases eq_or_ne k 0 with rfl | hk
    · have hu : Unique {b : Fin 0 → ℕ // ∑ i, b i = 0} :=
        { default := ⟨Fin.elim0, by simp⟩
          uniq := fun ⟨b, _⟩ ↦ Subtype.ext (funext fun i ↦ Fin.elim0 i) }
      simp
    · have hempty : IsEmpty {b : Fin 0 → ℕ // ∑ i, b i = k} :=
        ⟨fun ⟨_, hb⟩ ↦ hk (by simpa using hb.symm)⟩
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk, Nat.card_of_isEmpty, Nat.cast_zero]
  | succ n ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    have hpart : {b : Fin (n + 1) → ℕ // ∑ i, b i = k} ≃
        Σ p : {p : ℕ × ℕ // p ∈ Finset.antidiagonal k},
          {b : Fin n → ℕ // ∑ i, b i = p.1.1} :=
      { toFun := fun ⟨b, hb⟩ ↦
          ⟨⟨(∑ i : Fin n, b i.castSucc, b (Fin.last n)),
            Finset.mem_antidiagonal.mpr (by rw [← Fin.sum_univ_castSucc]; exact hb)⟩,
            ⟨fun i ↦ b i.castSucc, rfl⟩⟩
        invFun := fun ⟨⟨⟨s, t⟩, hst⟩, ⟨b, hb⟩⟩ ↦
          ⟨Fin.snoc b t, by
            rw [Fin.sum_univ_castSucc]
            simp only [Fin.snoc_castSucc, Fin.snoc_last, hb]
            exact Finset.mem_antidiagonal.mp hst⟩
        left_inv := fun ⟨b, _⟩ ↦ Subtype.ext (Fin.snoc_init_self b)
        right_inv := fun ⟨⟨⟨s, t⟩, _⟩, ⟨b, hb⟩⟩ ↦ by
          have hs_eq : (∑ i : Fin n, Fin.snoc (α := fun _ ↦ ℕ) b t i.castSucc) = s := by
            simpa [Fin.snoc_castSucc] using hb
          have ht_eq : Fin.snoc (α := fun _ ↦ ℕ) b t (Fin.last n) = t := by
            simp only [Fin.snoc_last]
          refine Sigma.ext (Subtype.ext (Prod.ext hs_eq ht_eq)) ?_
          refine (Subtype.heq_iff_coe_eq (fun _ ↦ by dsimp only; rw [hs_eq])).mpr ?_
          ext i; simp [Fin.snoc_castSucc] }
    have hfin : ∀ p : {p : ℕ × ℕ // p ∈ Finset.antidiagonal k},
        Finite {b : Fin n → ℕ // ∑ i, b i = p.1.1} := fun p ↦
      Finite.of_injective (fun b i ↦ (⟨b.1 i, by
        have hle := Finset.single_le_sum (f := b.1) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        omega⟩ : Fin (p.1.1 + 1))) fun a b hab ↦ Subtype.ext (funext fun i ↦
        congrArg Fin.val (congrFun hab i))
    have hcard : Nat.card {b : Fin (n + 1) → ℕ // ∑ i, b i = k} =
        ∑ p ∈ Finset.antidiagonal k, Nat.card {b : Fin n → ℕ // ∑ i, b i = p.1} := by
      rw [Nat.card_congr hpart, Nat.card_sigma]
      exact Finset.sum_coe_sort (Finset.antidiagonal k)
        (fun p ↦ Nat.card {b : Fin n → ℕ // ∑ i, b i = p.1})
    rw [hcard, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [ih p.1, PowerSeries.coeff_mk, Pi.one_apply, mul_one]

/-- Key generating-series identity `lemma: f(x; T)`: for every proper subset `T ⊂ S`,
`(1 - x)^|T| * g(x; T) = f(x; T)`. -/
theorem subconeGenSeries_mul_one_sub_pow (γ : GammaVec) {T : Finset (Fin (γ.dim + 1))}
    (hT : T ≠ Finset.univ) :
    (1 - PowerSeries.X : PowerSeries ℤ) ^ T.card * subconeGenSeries γ T =
      (subconePoly γ T : PowerSeries ℤ) := by
  classical
  let instFin : Fintype {u : Fin γ.dim → ℤ // isTPrimitive γ T u} :=
    Fintype.ofEquiv (Fin (subconeDenom γ T)) (primEquivFin γ hT).symm
  have hg : subconeGenSeries γ T =
      ((∑ u : {u : Fin γ.dim → ℤ // isTPrimitive γ T u},
        (Polynomial.X : Polynomial ℤ) ^ (weight u.1).toNat : Polynomial ℤ) : PowerSeries ℤ) *
      (PowerSeries.mk 1 : PowerSeries ℤ) ^ T.card := by
    ext m
    rw [coeff_subconeGenSeries, subconeWeightCount_def, PowerSeries.coeff_mul]
    let V := {v : Fin γ.dim → ℤ // v ∈ subconePoints γ T ∧ weight v = (m : ℤ)}
    let P := Σ u : {u : Fin γ.dim → ℤ // isTPrimitive γ T u},
      {b : T → ℕ // (weight u.1).toNat + ∑ j : T, b j = m}
    have heqv : V ≃ P :=
      { toFun := fun ⟨v, hv, hw⟩ ↦
          let p := Classical.choose (existsUnique_primitive_decomp γ hT hv)
          let hp := (Classical.choose_spec (existsUnique_primitive_decomp γ hT hv)).1
          ⟨p.1, ⟨p.2, by
            have hwt : weight v = weight p.1.1 + ∑ j : T, (p.2 j : ℤ) := by
              rw [hp, weight_add, weight_vertexVec_sum]
            have hu_nn : 0 ≤ weight p.1.1 :=
              weight_nonneg_of_mem_conePoints γ (subconePoints_le_conePoints γ T p.1.2.1)
            have hsum_cast : ((∑ j : T, p.2 j : ℕ) : ℤ) = ∑ j : T, (p.2 j : ℤ) := by
              push_cast; rfl
            omega⟩⟩
        invFun := fun ⟨u, ⟨b, hb⟩⟩ ↦
          ⟨u.1 + ∑ j : T, b j • vertexVec γ j.1,
            (subconePoints γ T).add_mem u.2.1
              (sum_mem fun j _ ↦ nsmul_mem (vertexVec_mem_subconePoints γ j.2) _),
            by
              have hu_nn : 0 ≤ weight u.1 :=
                weight_nonneg_of_mem_conePoints γ (subconePoints_le_conePoints γ T u.2.1)
              have hsum_cast : ((∑ j : T, b j : ℕ) : ℤ) = ∑ j : T, (b j : ℤ) := by
                push_cast; rfl
              rw [weight_add, weight_vertexVec_sum]; omega⟩
        left_inv := fun ⟨_, hv, _⟩ ↦
          Subtype.ext (Classical.choose_spec (existsUnique_primitive_decomp γ hT hv)).1.symm
        right_inv := fun ⟨u, ⟨b, hb⟩⟩ ↦ by
          have hv_mem : u.1 + ∑ j : T, b j • vertexVec γ j.1 ∈ subconePoints γ T :=
            (subconePoints γ T).add_mem u.2.1
              (sum_mem fun j _ ↦ nsmul_mem (vertexVec_mem_subconePoints γ j.2) _)
          have huniq := (Classical.choose_spec
            (existsUnique_primitive_decomp γ hT hv_mem)).2 (u, b) rfl
          have hu_eq : (Classical.choose (existsUnique_primitive_decomp γ hT hv_mem)).1 = u :=
            congrArg Prod.fst huniq.symm
          refine Sigma.ext hu_eq ?_
          refine (Subtype.heq_iff_coe_eq (fun b' ↦ ?_)).mpr
            (funext fun j ↦ congrFun (congrArg Prod.snd huniq.symm) j)
          dsimp only; rw [hu_eq] }
    have hcard_V : (Nat.card V : ℤ) =
        ∑ u : {u : Fin γ.dim → ℤ // isTPrimitive γ T u},
          (Nat.card {b : T → ℕ // (weight u.1).toNat + ∑ j : T, b j = m} : ℤ) := by
      have hfin : ∀ u : {u : Fin γ.dim → ℤ // isTPrimitive γ T u},
          Finite {b : T → ℕ // (weight u.1).toNat + ∑ j : T, b j = m} := fun u ↦
        Finite.of_injective (fun b j ↦ (⟨b.1 j, by
          have hle := Finset.single_le_sum (f := b.1) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
          omega⟩ : Fin (m + 1))) fun a b hab ↦ Subtype.ext (funext fun j ↦
          congrArg Fin.val (congrFun hab j))
      rw [Nat.card_congr heqv, Nat.card_sigma, Nat.cast_sum]
    rw [hcard_V]
    have hsum_coe :
        (((∑ u : {u : Fin γ.dim → ℤ // isTPrimitive γ T u},
            (Polynomial.X : Polynomial ℤ) ^ (weight u.1).toNat : Polynomial ℤ) : PowerSeries ℤ)) =
          ∑ u : {u : Fin γ.dim → ℤ // isTPrimitive γ T u},
            (((Polynomial.X : Polynomial ℤ) ^ (weight u.1).toNat : Polynomial ℤ) :
              PowerSeries ℤ) := by
      rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
      exact Finset.sum_congr rfl fun u _ ↦ Polynomial.coeToPowerSeries.ringHom_apply
    have hsum_rhs : ∑ p ∈ Finset.antidiagonal m,
        PowerSeries.coeff p.1
          (((∑ u : {u : Fin γ.dim → ℤ // isTPrimitive γ T u},
            (Polynomial.X : Polynomial ℤ) ^ (weight u.1).toNat : Polynomial ℤ) : PowerSeries ℤ)) *
          PowerSeries.coeff p.2 ((PowerSeries.mk 1 : PowerSeries ℤ) ^ T.card) =
        ∑ u : {u : Fin γ.dim → ℤ // isTPrimitive γ T u},
          if (weight u.1).toNat ≤ m then
            PowerSeries.coeff (m - (weight u.1).toNat)
              ((PowerSeries.mk 1 : PowerSeries ℤ) ^ T.card)
          else 0 := by
      rw [hsum_coe]
      simp only [map_sum, Finset.sum_mul, Finset.sum_comm (s := Finset.antidiagonal m)]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp only [Polynomial.coeff_coe, Polynomial.coeff_X_pow, ite_mul, one_mul, zero_mul]
      by_cases hu_le : (weight u.1).toNat ≤ m
      · have hmem : ((weight u.1).toNat, m - (weight u.1).toNat) ∈ Finset.antidiagonal m :=
          Finset.mem_antidiagonal.mpr (Nat.add_sub_cancel' hu_le)
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hu_le h,
          Finset.sum_eq_single ((weight u.1).toNat, m - (weight u.1).toNat)]
        · simp
        · intro x hx hne; split_ifs with hx1
          · exfalso; apply hne; ext
            · exact hx1
            · have := Finset.mem_antidiagonal.mp hx; omega
          · rfl
        · intro h; exact absurd hmem h
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu_le]
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        split_ifs with hx1
        · exfalso; have := Finset.mem_antidiagonal.mp hx; omega
        · rfl
    rw [hsum_rhs]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hu_le : (weight u.1).toNat ≤ m
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hu_le h,
        ← card_tuples_sum_eq T.card (m - (weight u.1).toNat)]
      congr 1
      have heq_b : {b : T → ℕ // (weight u.1).toNat + ∑ j : T, b j = m} ≃
          {b : Fin T.card → ℕ // ∑ i, b i = m - (weight u.1).toNat} :=
        Equiv.subtypeEquiv (Equiv.arrowCongr (Finset.equivFin T) (Equiv.refl ℕ)) fun b ↦ by
          have hsum : (∑ i : Fin T.card, b ((Finset.equivFin T).symm i)) = ∑ j : T, b j :=
            Fintype.sum_equiv (Finset.equivFin T).symm _ b fun _ ↦ rfl
          simpa using (show (weight u.1).toNat + ∑ j : T, b j = m ↔
            ∑ i : Fin T.card, b ((Finset.equivFin T).symm i) = m - (weight u.1).toNat by
              rw [hsum]; omega)
      exact congrArg Nat.cast (Nat.card_congr heq_b)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu_le]
      have hempty : IsEmpty {b : T → ℕ // (weight u.1).toNat + ∑ j : T, b j = m} :=
        ⟨fun ⟨_, hb⟩ ↦ hu_le (by omega)⟩
      rw [Nat.card_of_isEmpty, Nat.cast_zero]
  have hpoly_eq : (∑ u : {u : Fin γ.dim → ℤ // isTPrimitive γ T u},
      (Polynomial.X : Polynomial ℤ) ^ (weight u.1).toNat) = subconePoly γ T := by
    rw [subconePoly_def, ← Fin.sum_univ_eq_sum_range]
    exact Fintype.sum_equiv (primEquivFin γ hT) _ _ fun u ↦ by
      rw [primEquivFin_weight γ hT u]
  have hinv : (1 - PowerSeries.X : PowerSeries ℤ) * (PowerSeries.mk 1 : PowerSeries ℤ) = 1 := by
    rw [mul_comm]; exact PowerSeries.mk_one_mul_one_sub_eq_one ℤ
  rw [hg, hpoly_eq, mul_left_comm, ← mul_pow, hinv, one_pow, mul_one]

end Papers.arxiv_2404_02834
