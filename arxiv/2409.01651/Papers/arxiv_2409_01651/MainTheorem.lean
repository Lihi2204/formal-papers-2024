module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boulos El Hilany, Sébastien Tavenas,
   "Improved fewnomial upper bounds from Wronskians and dessins d'enfant", arXiv:2409.01651,
   https://arxiv.org/abs/2409.01651v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01651.FewnomialReduction
public import Papers.arxiv_2409_01651.RationalDessinExtract

import Mathlib.Analysis.Analytic.Order
import Mathlib.Tactic.FinCases
import Papers.arxiv_2409_01651.MultiplicityUnfolding

/-!
# Main Theorems of `arXiv:2409.01651v1`

Proves the two main theorems of Boulos El Hilany and Sébastien Tavenas, *"Improved fewnomial upper
bounds from Wronskians and dessins d'enfant"* (`arXiv:2409.01651v1`, `trinomial_t-nomial.tex`),
together with joint non-vacuity and sharpness witnesses, under standard Lean axioms:

* **Theorem 1.2**: `ncard_twoTermFun_le`, `ncard_phi_sub_one_le`,
  `ncard_phi_sub_one_le_of_ne_one`, `ncard_phiParam_sub_one_le`,
  `multiplicitySumOnIoo_twoTermFun_le`, and sharpness witness
  `exists_twoTermFun_sharpness_witness`.
* **Theorem 1.1**: `multiplicitySumOnIoo_betaSum_le`, `ncard_zeros_betaSum_le`,
  `ncard_posSolSetGen_le`, `ncard_posSolSetMvPoly_le`, and joint non-vacuity witnesses
  `exists_posSolSetGen_nonvacuity_witness`, `exists_posSolSetMvPoly_nonvacuity_witness`.
-/

public noncomputable section

namespace Papers.arxiv_2409_01651

open Polynomial Set
open scoped Topology

/-! ### 1. Theorem 1.2: Two-Term Root and Multiplicity Bounds on `]0, 1[` -/

private lemma ncard_poly_roots_on_Ioo_le {R : Polynomial ℝ} (hR : R ≠ 0) :
    {x ∈ Set.Ioo (0 : ℝ) 1 | R.eval x = 0}.Finite ∧
      {x ∈ Set.Ioo (0 : ℝ) 1 | R.eval x = 0}.ncard ≤ R.natDegree := by
  classical
  have hsub : {x ∈ Set.Ioo (0 : ℝ) 1 | R.eval x = 0} ⊆ (R.roots.toFinset : Set ℝ) := fun x hx ↦
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hR).mpr hx.2)
  refine ⟨R.roots.toFinset.finite_toSet.subset hsub, ?_⟩
  calc {x ∈ Set.Ioo (0 : ℝ) 1 | R.eval x = 0}.ncard
    _ ≤ (R.roots.toFinset : Set ℝ).ncard :=
        Set.ncard_le_ncard hsub R.roots.toFinset.finite_toSet
    _ = R.roots.toFinset.card := Set.ncard_coe_finset _
    _ ≤ R.roots.card := Multiset.toFinset_card_le _
    _ ≤ R.natDegree := Polynomial.card_roots' _

private lemma twoTermFun_mul_left (D P Q : Polynomial ℝ) (α β x : ℝ) :
    twoTermFun (D * P) (D * Q) α β x = D.eval x * twoTermFun P Q α β x := by
  simp only [twoTermFun_def, Polynomial.eval_mul]
  ring

/-- **Theorem 1.2:** for any `P, Q : ℝ[X]` and `α, β : ℝ` such that
`x^α (1 - x)^β P(x) - Q(x)` does not vanish identically on `]0, 1[`, its set of roots in
`]0, 1[` is finite of cardinality at most `P.natDegree + Q.natDegree + 2`.
(Note: the non-identically-zero hypothesis is required; see `README.md#formalization-notes`.) -/
theorem ncard_twoTermFun_le (P Q : Polynomial ℝ) (α β : ℝ)
    (hNeZero : ∃ x ∈ Set.Ioo (0 : ℝ) 1, twoTermFun P Q α β x ≠ 0) :
    {x ∈ Set.Ioo (0 : ℝ) 1 | twoTermFun P Q α β x = 0}.Finite ∧
      {x ∈ Set.Ioo (0 : ℝ) 1 | twoTermFun P Q α β x = 0}.ncard ≤
        P.natDegree + Q.natDegree + 2 := by
  classical
  refine ⟨finite_twoTermFun_zero_set hNeZero, ?_⟩
  by_cases hP : P = 0
  · subst hP
    have hQ : Q ≠ 0 := by
      rintro rfl; obtain ⟨_, _, hne⟩ := hNeZero; simp [twoTermFun_def] at hne
    have hset : {x ∈ Set.Ioo (0 : ℝ) 1 | twoTermFun 0 Q α β x = 0} =
        {x ∈ Set.Ioo (0 : ℝ) 1 | Q.eval x = 0} := by
      ext x; simp [twoTermFun_def]
    rw [hset]
    exact (ncard_poly_roots_on_Ioo_le hQ).2.trans (by omega)
  · by_cases hQ : Q = 0
    · subst hQ
      have hset : {x ∈ Set.Ioo (0 : ℝ) 1 | twoTermFun P 0 α β x = 0} =
          {x ∈ Set.Ioo (0 : ℝ) 1 | P.eval x = 0} := by
        ext x
        refine and_congr_right fun hx ↦ ?_
        have hw : x ^ α * (1 - x) ^ β ≠ 0 := mul_ne_zero
          (Real.rpow_pos_of_pos hx.1 α).ne' (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) β).ne'
        simp [twoTermFun_def, hw]
      rw [hset]
      exact (ncard_poly_roots_on_Ioo_le hP).2.trans (by omega)
    · obtain ⟨cP, hcP⟩ := exists_polyFromCoeffs_eq_of_natDegree_le (le_refl P.natDegree)
      obtain ⟨cQ, hcQ⟩ := exists_polyFromCoeffs_eq_of_natDegree_le (le_refl Q.natDegree)
      have hcP_ne : cP ≠ 0 := fun h0 ↦ hP (by rw [← hcP, h0, polyFromCoeffs_zero])
      have hcQ_ne : cQ ≠ 0 := fun h0 ↦ hQ (by rw [← hcQ, h0, polyFromCoeffs_zero])
      let p : (Fin (P.natDegree + 1) → ℝ) × (Fin (Q.natDegree + 1) → ℝ) × ℝ × ℝ :=
        (cP, cQ, α, β)
      have hp : p ∈ ParamSpace P.natDegree Q.natDegree :=
        (mem_ParamSpace_iff p).mpr ⟨hcP_ne, hcQ_ne⟩
      have hNe_p : ∃ x ∈ Set.Ioo (0 : ℝ) 1,
          twoTermFun (polyFromCoeffs p.1) (polyFromCoeffs p.2.1) p.2.2.1 p.2.2.2 x ≠ 0 := by
        simpa [p, hcP, hcQ] using hNeZero
      obtain ⟨q_rat, _, hα_odd, hβ_odd, _, _, _, hnc_le_q, _, hPq0, hPq1, hQq0, hQq1, hNe_q⟩ :=
        analytic_to_rational hp hNe_p
      let q := ratToRealParam q_rat
      let Pq := polyFromCoeffs q.1
      let Qq := polyFromCoeffs q.2.1
      change Pq.eval 0 ≠ 0 at hPq0
      change Pq.eval 1 ≠ 0 at hPq1
      change Qq.eval 0 ≠ 0 at hQq0
      change Qq.eval 1 ≠ 0 at hQq1
      change ∃ x ∈ Set.Ioo (0 : ℝ) 1, twoTermFun Pq Qq q.2.2.1 q.2.2.2 x ≠ 0 at hNe_q
      have hPq_deg : Pq.natDegree ≤ P.natDegree := natDegree_polyFromCoeffs_le _
      have hQq_deg : Qq.natDegree ≤ Q.natDegree := natDegree_polyFromCoeffs_le _
      have hPq_ne : Pq ≠ 0 := fun h0 ↦ hPq0 (by rw [h0, Polynomial.eval_zero])
      have hQq_ne : Qq ≠ 0 := fun h0 ↦ hQq0 (by rw [h0, Polynomial.eval_zero])
      let A₀ := EuclideanDomain.gcdA Pq Qq
      let B₀ := EuclideanDomain.gcdB Pq Qq
      set D := EuclideanDomain.gcd Pq Qq with hD_def
      obtain ⟨P₁, hPP₁⟩ := EuclideanDomain.gcd_dvd_left Pq Qq
      obtain ⟨Q₁, hQQ₁⟩ := EuclideanDomain.gcd_dvd_right Pq Qq
      rw [← hD_def] at hPP₁ hQQ₁
      have hbez : D = Pq * A₀ + Qq * B₀ := EuclideanDomain.gcd_eq_gcd_ab Pq Qq
      have hD_ne : D ≠ 0 := fun h0 ↦ hPq_ne (hPP₁.trans (by rw [h0, zero_mul]))
      have hP₁_ne : P₁ ≠ 0 := fun h0 ↦ hPq_ne (hPP₁.trans (by rw [h0, mul_zero]))
      have hQ₁_ne : Q₁ ≠ 0 := fun h0 ↦ hQq_ne (hQQ₁.trans (by rw [h0, mul_zero]))
      have hCop₁ : IsCoprime P₁ Q₁ := ⟨A₀, B₀, mul_left_cancel₀ hD_ne (by
        rw [mul_one]; conv_rhs => rw [hbez, hPP₁, hQQ₁]
        ring)⟩
      have hP₁0 : P₁.eval 0 ≠ 0 := fun h0 ↦ hPq0 (by rw [hPP₁, Polynomial.eval_mul, h0, mul_zero])
      have hP₁1 : P₁.eval 1 ≠ 0 := fun h0 ↦ hPq1 (by rw [hPP₁, Polynomial.eval_mul, h0, mul_zero])
      have hQ₁0 : Q₁.eval 0 ≠ 0 := fun h0 ↦ hQq0 (by rw [hQQ₁, Polynomial.eval_mul, h0, mul_zero])
      have hQ₁1 : Q₁.eval 1 ≠ 0 := fun h0 ↦ hQq1 (by rw [hQQ₁, Polynomial.eval_mul, h0, mul_zero])
      have hNe_q1 : ∃ x ∈ Set.Ioo (0 : ℝ) 1, twoTermFun P₁ Q₁ q.2.2.1 q.2.2.2 x ≠ 0 := by
        obtain ⟨x, hx, hnx⟩ := hNe_q
        refine ⟨x, hx, fun h0 ↦ hnx ?_⟩
        rw [hPP₁, hQQ₁, twoTermFun_mul_left, h0, mul_zero]
      obtain ⟨hα_num, ⟨kα, hkα⟩⟩ := (isOddFraction_iff_odd_num_odd_den q_rat.2.2.1).mp hα_odd
      obtain ⟨hβ_num, ⟨kβ, hkβ⟩⟩ := (isOddFraction_iff_odd_num_odd_den q_rat.2.2.2).mp hβ_odd
      have hα_den : Odd q_rat.2.2.1.den := ⟨kα, hkα⟩
      have hβ_den : Odd q_rat.2.2.2.den := ⟨kβ, hkβ⟩
      let a : ℤ := q_rat.2.2.1.num * (q_rat.2.2.2.den : ℤ)
      let b : ℤ := q_rat.2.2.2.num * (q_rat.2.2.1.den : ℤ)
      let m : ℕ := q_rat.2.2.1.den * q_rat.2.2.2.den
      have ha_odd : Odd a := hα_num.mul ⟨(kβ : ℤ), by exact_mod_cast hkβ⟩
      have hb_odd : Odd b := hβ_num.mul ⟨(kα : ℤ), by exact_mod_cast hkα⟩
      have hm_odd : Odd m := hα_den.mul hβ_den
      have hα_eq : q.2.2.1 = (a : ℝ) / (m : ℝ) := by
        have hqα : q.2.2.1 = (q_rat.2.2.1 : ℝ) := by dsimp only [q]; rw [ratToRealParam_def]
        have hd1 : (q_rat.2.2.1.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q_rat.2.2.1.den_nz
        have hd2 : (q_rat.2.2.2.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q_rat.2.2.2.den_nz
        calc q.2.2.1
          _ = (q_rat.2.2.1 : ℝ) := hqα
          _ = ((q_rat.2.2.1.num : ℝ) / (q_rat.2.2.1.den : ℝ)) := by rw [Rat.cast_def]
          _ = ((a : ℝ) / (m : ℝ)) := by
              dsimp only [a, m]; push_cast; field_simp [hd1, hd2]
      have hβ_eq : q.2.2.2 = (b : ℝ) / (m : ℝ) := by
        have hqβ : q.2.2.2 = (q_rat.2.2.2 : ℝ) := by dsimp only [q]; rw [ratToRealParam_def]
        have hd1 : (q_rat.2.2.1.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q_rat.2.2.1.den_nz
        have hd2 : (q_rat.2.2.2.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q_rat.2.2.2.den_nz
        calc q.2.2.2
          _ = (q_rat.2.2.2 : ℝ) := hqβ
          _ = ((q_rat.2.2.2.num : ℝ) / (q_rat.2.2.2.den : ℝ)) := by rw [Rat.cast_def]
          _ = ((b : ℝ) / (m : ℝ)) := by
              dsimp only [b, m]; push_cast; field_simp [hd1, hd2]
      have hnc₁ : {x ∈ Set.Ioo (0 : ℝ) 1 | twoTermFun P₁ Q₁ q.2.2.1 q.2.2.2 x = 0}.ncard ≤
          P₁.natDegree + Q₁.natDegree + 2 := by
        rw [hα_eq, hβ_eq]
        exact ncard_odd_rational_twoTermFun_le hP₁_ne hQ₁_ne hCop₁ hP₁0 hP₁1 hQ₁0 hQ₁1
          ha_odd hb_odd hm_odd
      have hsub_q : {x ∈ Set.Ioo (0 : ℝ) 1 | twoTermFun Pq Qq q.2.2.1 q.2.2.2 x = 0} ⊆
          {x ∈ Set.Ioo (0 : ℝ) 1 | D.eval x = 0} ∪
            {x ∈ Set.Ioo (0 : ℝ) 1 | twoTermFun P₁ Q₁ q.2.2.1 q.2.2.2 x = 0} := by
        intro x ⟨hx, hx0⟩
        rw [hPP₁, hQQ₁, twoTermFun_mul_left, mul_eq_zero] at hx0
        rcases hx0 with hDx | h1x
        · exact Or.inl ⟨hx, hDx⟩
        · exact Or.inr ⟨hx, h1x⟩
      have hfin_D := (ncard_poly_roots_on_Ioo_le hD_ne).1
      have hfin_1 := finite_twoTermFun_zero_set hNe_q1
      have hnc_q_le :
          {x ∈ Set.Ioo (0 : ℝ) 1 | twoTermFun Pq Qq q.2.2.1 q.2.2.2 x = 0}.ncard ≤
            P₁.natDegree + Q₁.natDegree + D.natDegree + 2 := by
        calc {x ∈ Set.Ioo (0 : ℝ) 1 | twoTermFun Pq Qq q.2.2.1 q.2.2.2 x = 0}.ncard
          _ ≤ ({x ∈ Set.Ioo (0 : ℝ) 1 | D.eval x = 0} ∪
                {x ∈ Set.Ioo (0 : ℝ) 1 | twoTermFun P₁ Q₁ q.2.2.1 q.2.2.2 x = 0}).ncard :=
              Set.ncard_le_ncard hsub_q (hfin_D.union hfin_1)
          _ ≤ {x ∈ Set.Ioo (0 : ℝ) 1 | D.eval x = 0}.ncard +
                {x ∈ Set.Ioo (0 : ℝ) 1 | twoTermFun P₁ Q₁ q.2.2.1 q.2.2.2 x = 0}.ncard :=
              Set.ncard_union_le _ _
          _ ≤ D.natDegree + (P₁.natDegree + Q₁.natDegree + 2) :=
              Nat.add_le_add (ncard_poly_roots_on_Ioo_le hD_ne).2 hnc₁
          _ = P₁.natDegree + Q₁.natDegree + D.natDegree + 2 := by ring
      have hdeg_Pq : Pq.natDegree = D.natDegree + P₁.natDegree :=
        hPP₁ ▸ Polynomial.natDegree_mul hD_ne hP₁_ne
      have hdeg_Qq : Qq.natDegree = D.natDegree + Q₁.natDegree :=
        hQQ₁ ▸ Polynomial.natDegree_mul hD_ne hQ₁_ne
      have hsub_phi := phiOne_subset_twoTermFun_zero_set Pq Qq q.2.2.1 q.2.2.2
      have hnc_phi_le : {x ∈ Set.Ioo (0 : ℝ) 1 | phiParam q x - 1 = 0}.ncard ≤
          {x ∈ Set.Ioo (0 : ℝ) 1 | twoTermFun Pq Qq q.2.2.1 q.2.2.2 x = 0}.ncard :=
        Set.ncard_le_ncard (by simpa [phiParam_def, Pq, Qq] using hsub_phi)
          (finite_twoTermFun_zero_set hNe_q)
      have hnc_p_eq :
          {x ∈ Set.Ioo (0 : ℝ) 1 |
            twoTermFun (polyFromCoeffs p.1) (polyFromCoeffs p.2.1) p.2.2.1 p.2.2.2 x = 0} =
          {x ∈ Set.Ioo (0 : ℝ) 1 | twoTermFun P Q α β x = 0} := by
        simp [p, hcP, hcQ]
      rw [hnc_p_eq] at hnc_le_q
      have := hnc_le_q.trans (hnc_phi_le.trans hnc_q_le)
      omega

/-- Ratio formulation of Theorem 1.2: for any `P, Q : ℝ[X]` and `α, β : ℝ`
with `x^α (1 - x)^β P(x) - Q(x) ≢ 0` on `]0, 1[`, the set `{x ∈ ]0, 1[ | x^α (1 - x)^β P(x) /
Q(x) - 1 = 0}` is finite of cardinality at most `P.natDegree + Q.natDegree + 2`. -/
theorem ncard_phi_sub_one_le (P Q : Polynomial ℝ) (α β : ℝ)
    (hNeZero : ∃ x ∈ Set.Ioo (0 : ℝ) 1, twoTermFun P Q α β x ≠ 0) :
    {x ∈ Set.Ioo (0 : ℝ) 1 | x ^ α * (1 - x) ^ β * P.eval x / Q.eval x - 1 = 0}.Finite ∧
      {x ∈ Set.Ioo (0 : ℝ) 1 | x ^ α * (1 - x) ^ β * P.eval x / Q.eval x - 1 = 0}.ncard ≤
        P.natDegree + Q.natDegree + 2 := by
  have ⟨hfin, hnc⟩ := ncard_twoTermFun_le P Q α β hNeZero
  have hsub := phiOne_subset_twoTermFun_zero_set P Q α β
  exact ⟨hfin.subset hsub, (Set.ncard_le_ncard hsub hfin).trans hnc⟩

/-- Ratio formulation of Theorem 1.2 from a non-constancy witness
`x ∈ ]0, 1[` where `Q.eval x ≠ 0` and `x^α (1 - x)^β P(x) / Q(x) ≠ 1`. -/
theorem ncard_phi_sub_one_le_of_ne_one (P Q : Polynomial ℝ) (α β : ℝ)
    (hNeOne : ∃ x ∈ Set.Ioo (0 : ℝ) 1,
      Q.eval x ≠ 0 ∧ x ^ α * (1 - x) ^ β * P.eval x / Q.eval x ≠ 1) :
    {x ∈ Set.Ioo (0 : ℝ) 1 | x ^ α * (1 - x) ^ β * P.eval x / Q.eval x - 1 = 0}.Finite ∧
      {x ∈ Set.Ioo (0 : ℝ) 1 | x ^ α * (1 - x) ^ β * P.eval x / Q.eval x - 1 = 0}.ncard ≤
        P.natDegree + Q.natDegree + 2 := by
  obtain ⟨x, hx, hQx, hphi⟩ := hNeOne
  exact ncard_phi_sub_one_le P Q α β ⟨x, hx, fun h0 ↦ hphi (by
    rw [twoTermFun_def, sub_eq_zero] at h0; rw [div_eq_iff hQx, one_mul]; exact h0)⟩

/-- `ParamSpace` formulation of Theorem 1.2 for `phiParam p`: for any
`p ∈ ParamSpace r s` with `twoTermFun ≠ 0` on `]0, 1[`, `{x ∈ ]0, 1[ | phiParam p x - 1 = 0}` is
finite of cardinality at most `r + s + 2`. -/
theorem ncard_phiParam_sub_one_le {r s : ℕ}
    {p : (Fin (r + 1) → ℝ) × (Fin (s + 1) → ℝ) × ℝ × ℝ} (_hp : p ∈ ParamSpace r s)
    (hNeZero : ∃ x ∈ Set.Ioo (0 : ℝ) 1,
      twoTermFun (polyFromCoeffs p.1) (polyFromCoeffs p.2.1) p.2.2.1 p.2.2.2 x ≠ 0) :
    {x ∈ Set.Ioo (0 : ℝ) 1 | phiParam p x - 1 = 0}.Finite ∧
      {x ∈ Set.Ioo (0 : ℝ) 1 | phiParam p x - 1 = 0}.ncard ≤ r + s + 2 := by
  have ⟨hfin, hnc⟩ := ncard_phi_sub_one_le (polyFromCoeffs p.1) (polyFromCoeffs p.2.1)
    p.2.2.1 p.2.2.2 hNeZero
  have hr := natDegree_polyFromCoeffs_le p.1
  have hs := natDegree_polyFromCoeffs_le p.2.1
  refine ⟨by simpa [phiParam_def] using hfin, ?_⟩
  have hle : {x ∈ Set.Ioo (0 : ℝ) 1 | phiParam p x - 1 = 0}.ncard ≤
      (polyFromCoeffs p.1).natDegree + (polyFromCoeffs p.2.1).natDegree + 2 := by
    simpa [phiParam_def] using hnc
  omega

/-- **Multiplicity bound for Theorem 1.2 (`\label{Main.Th}`, Section 2 line 274):** for any
`P, Q : ℝ[X]` and `α, β : ℝ` with `x^α (1 - x)^β P(x) - Q(x) ≢ 0` on `]0, 1[`, the sum of
analytic vanishing orders in `]0, 1[` is at most `P.natDegree + Q.natDegree + 2`. -/
theorem multiplicitySumOnIoo_twoTermFun_le (P Q : Polynomial ℝ) (α β : ℝ)
    (hNeZero : ∃ x ∈ Set.Ioo (0 : ℝ) 1, twoTermFun P Q α β x ≠ 0) :
    multiplicitySumOnIoo (twoTermFun P Q α β) ≤ P.natDegree + Q.natDegree + 2 := by
  by_contra hlt
  push Not at hlt
  rw [multiplicitySumOnIoo_def] at hlt
  obtain ⟨P', Q', _, _, hPdeg, hQdeg, hNe', hnc'⟩ :=
    exists_distinct_roots_of_multiplicitySum_gt P Q α β hNeZero hlt
  have hbd := (ncard_twoTermFun_le P' Q' α β hNe').2
  omega

/-- Joint non-vacuity and sharpness witness for Theorem 1.2: `x(1-x) - 3/16`
(`P = 1`, `Q = C (3 / 16)`, `α = β = 1`) does not vanish identically on `]0, 1[` (e.g. at `1/2`)
and attains exact equality `2 = P.natDegree + Q.natDegree + 2` with distinct roots `1/4` and
`3/4` in `]0, 1[`. -/
theorem exists_twoTermFun_sharpness_witness :
    ∃ (P Q : Polynomial ℝ) (α β : ℝ),
      (∃ x ∈ Set.Ioo (0 : ℝ) 1, twoTermFun P Q α β x ≠ 0) ∧
      {x ∈ Set.Ioo (0 : ℝ) 1 | twoTermFun P Q α β x = 0}.Finite ∧
      {x ∈ Set.Ioo (0 : ℝ) 1 | twoTermFun P Q α β x = 0}.ncard =
        P.natDegree + Q.natDegree + 2 := by
  let P : Polynomial ℝ := 1
  let Q : Polynomial ℝ := Polynomial.C (3 / 16 : ℝ)
  have hset : {x ∈ Set.Ioo (0 : ℝ) 1 | twoTermFun P Q 1 1 x = 0} =
      ({(1 / 4 : ℝ), (3 / 4 : ℝ)} : Set ℝ) := by
    ext x
    simp only [Set.mem_ofPred_eq, twoTermFun_def, P, Q, Polynomial.eval_one, Polynomial.eval_C,
      Real.rpow_one, mul_one, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, hx⟩
      have hfac : (x - 1 / 4) * (x - 3 / 4) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    · rintro (rfl | rfl)
      · exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
      · exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
  refine ⟨P, Q, 1, 1, ⟨(1 / 2 : ℝ), ⟨by norm_num, by norm_num⟩, ?_⟩, ?_, ?_⟩
  · simp [P, Q, twoTermFun_def]; norm_num
  · rw [hset]; exact Set.toFinite _
  · rw [hset, Set.ncard_pair (by norm_num : (1 / 4 : ℝ) ≠ 3 / 4)]
    simp [P, Q]

/-! ### 2. Theorem 1.1: Bivariate Trinomial + `t`-Nomial Bound -/

private lemma two_mul_choose_two_nat (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih, Nat.add_sub_cancel]
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel]; ring

/-- Multiplicity and distinct-zero bound on `]0, 1[` for any `t`-term `betaSum c k l` (`1 ≤ t`)
whose terms are linearly independent on `]0, 1[`. -/
theorem multiplicitySumOnIoo_betaSum_le_of_linearIndependent {t : ℕ} (ht : 1 ≤ t)
    {c k l : Fin t → ℝ}
    (hlin : LinearIndependent ℝ
      (fun (i : Fin t) (x : Set.Ioo (0 : ℝ) 1) ↦ betaTerm (c i) (k i) (l i) x)) :
    {x ∈ Set.Ioo (0 : ℝ) 1 | betaSum c k l x = 0}.Finite ∧
      multiplicitySumOnIoo (betaSum c k l) ≤ fewnomialUpperBoundNat t ∧
      (multiplicitySumOnIoo (betaSum c k l) : ℝ) ≤
        (t : ℝ) ^ 3 / 3 - 3 * (t : ℝ) ^ 2 / 2 + 25 * (t : ℝ) / 6 - 3 := by
  by_cases ht2 : t ≤ 2
  · obtain ⟨hfin, hmult⟩ := multiplicitySumOnIoo_betaSum_le_of_le_two ht ht2 hlin
    have hnat := hmult.trans (two_mul_sub_two_le_fewnomialUpperBoundNat ht)
    refine ⟨hfin, hnat, ?_⟩
    rw [← fewnomialUpperBound_def t, ← cast_fewnomialUpperBoundNat ht]
    exact_mod_cast hnat
  · have ht3 : 3 ≤ t := by omega
    obtain ⟨γ₁, δ₁, γ₂, δ₂, P₁, P₂, hdeg1, hdeg2, hRt1_eq⟩ :=
      exists_wronskianR_sub_one_two_terms c k l (by omega : 2 ≤ t)
    have hRt1_id : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        wronskianR c k l (t - 1) (by omega) (by omega) x =
          betaTerm 1 γ₂ δ₂ x * twoTermFun P₁ (-P₂) (γ₁ - γ₂) (δ₁ - δ₂) x := by
      intro x hx
      rw [hRt1_eq x hx, betaTerm_apply, twoTermFun_def, Polynomial.eval_neg, one_mul]
      have h1 : x ^ (γ₁ - γ₂) * x ^ γ₂ = x ^ γ₁ := by
        rw [← Real.rpow_add hx.1]; ring_nf
      have h2 : (1 - x) ^ (δ₁ - δ₂) * (1 - x) ^ δ₂ = (1 - x) ^ δ₁ := by
        rw [← Real.rpow_add (sub_pos.mpr hx.2)]; ring_nf
      calc x ^ γ₁ * (1 - x) ^ δ₁ * P₁.eval x + x ^ γ₂ * (1 - x) ^ δ₂ * P₂.eval x
        _ = (x ^ (γ₁ - γ₂) * x ^ γ₂) * ((1 - x) ^ (δ₁ - δ₂) * (1 - x) ^ δ₂) * P₁.eval x -
              x ^ γ₂ * (1 - x) ^ δ₂ * (-P₂.eval x) := by
            rw [h1, h2]; ring
        _ = x ^ γ₂ * (1 - x) ^ δ₂ *
              (x ^ (γ₁ - γ₂) * (1 - x) ^ (δ₁ - δ₂) * P₁.eval x - -P₂.eval x) := by ring
    obtain ⟨x₀, hx₀, hRx₀⟩ := exists_wronskianR_ne_zero hlin (t - 1) (by omega) (by omega)
    have hNe_two : ∃ x ∈ Set.Ioo (0 : ℝ) 1,
        twoTermFun P₁ (-P₂) (γ₁ - γ₂) (δ₁ - δ₂) x ≠ 0 := by
      refine ⟨x₀, hx₀, fun h0 ↦ hRx₀ ?_⟩
      rw [hRt1_id x₀ hx₀, h0, mul_zero]
    have hcongr : Set.EqOn
        (fun x ↦ analyticOrderNatAt (wronskianR c k l (t - 1) (by omega) (by omega)) x)
        (fun x ↦ analyticOrderNatAt (twoTermFun P₁ (-P₂) (γ₁ - γ₂) (δ₁ - δ₂)) x)
        (Set.Ioo (0 : ℝ) 1) := fun x hx ↦ by
      dsimp only [analyticOrderNatAt]
      have hev : wronskianR c k l (t - 1) (by omega) (by omega) =ᶠ[𝓝 x]
          (fun y ↦ betaTerm 1 γ₂ δ₂ y) * twoTermFun P₁ (-P₂) (γ₁ - γ₂) (δ₁ - δ₂) :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy ↦ hRt1_id y hy
      have hb_an : AnalyticAt ℝ (fun y ↦ betaTerm 1 γ₂ δ₂ y) x := analyticAt_betaTerm 1 γ₂ δ₂ hx
      have hb_ne : betaTerm 1 γ₂ δ₂ x ≠ 0 := betaTerm_ne_zero_of_mem_Ioo one_ne_zero γ₂ δ₂ hx
      have hord : analyticOrderAt (wronskianR c k l (t - 1) (by omega) (by omega)) x =
          analyticOrderAt (twoTermFun P₁ (-P₂) (γ₁ - γ₂) (δ₁ - δ₂)) x := by
        rw [analyticOrderAt_congr hev,
          analyticOrderAt_mul hb_an (analyticOnNhd_twoTermFun P₁ (-P₂) (γ₁ - γ₂) (δ₁ - δ₂) x hx),
          hb_an.analyticOrderAt_eq_zero.mpr hb_ne, zero_add]
      rw [hord]
    have hRt1_le : multiplicitySumOnIoo (wronskianR c k l (t - 1) (by omega) (by omega)) ≤
        (t - 1) * (t - 2) + 2 := by
      calc multiplicitySumOnIoo (wronskianR c k l (t - 1) (by omega) (by omega))
        _ = multiplicitySumOnIoo (twoTermFun P₁ (-P₂) (γ₁ - γ₂) (δ₁ - δ₂)) := by
            rw [multiplicitySumOnIoo_def, multiplicitySumOnIoo_def]
            exact finsum_mem_congr rfl hcongr
        _ ≤ P₁.natDegree + (-P₂).natDegree + 2 :=
            multiplicitySumOnIoo_twoTermFun_le P₁ (-P₂) (γ₁ - γ₂) (δ₁ - δ₂) hNe_two
        _ = P₁.natDegree + P₂.natDegree + 2 := by rw [Polynomial.natDegree_neg]
        _ ≤ (t - 1).choose 2 + (t - 1).choose 2 + 2 := by omega
        _ = (t - 1) * (t - 2) + 2 := by
            have hc := two_mul_choose_two_nat (t - 1)
            rw [show t - 1 - 1 = t - 2 by omega] at hc
            omega
    obtain ⟨hfin, hnat_raw, hreal⟩ :=
      multiplicitySumOnIoo_betaSum_le_of_wronskianR_sub_one_le ht3 hlin hRt1_le
    rw [← fewnomialUpperBoundNat_eq_recursion_bound ht3] at hnat_raw
    exact ⟨hfin, hnat_raw, hreal⟩

/-- Multiplicity bound on `]0, 1[` for any `t`-term `betaSum c k l` (`1 ≤ t`) not identically
zero on `]0, 1[`. -/
theorem multiplicitySumOnIoo_betaSum_le {t : ℕ} (ht : 1 ≤ t) (c k l : Fin t → ℝ)
    (hNeZero : ∃ x ∈ Set.Ioo (0 : ℝ) 1, betaSum c k l x ≠ 0) :
    {x ∈ Set.Ioo (0 : ℝ) 1 | betaSum c k l x = 0}.Finite ∧
      multiplicitySumOnIoo (betaSum c k l) ≤ fewnomialUpperBoundNat t ∧
      (multiplicitySumOnIoo (betaSum c k l) : ℝ) ≤
        (t : ℝ) ^ 3 / 3 - 3 * (t : ℝ) ^ 2 / 2 + 25 * (t : ℝ) / 6 - 3 := by
  obtain ⟨s, emb, c', hst, _, hlin, hsum_eq⟩ := exists_linearIndependent_betaSum_eq c k l
  have hs1 : 1 ≤ s := by
    by_contra hs0
    have hs_eq : s = 0 := by omega
    subst hs_eq
    obtain ⟨x, hx, hnx⟩ := hNeZero
    apply hnx
    rw [hsum_eq x hx, betaSum_apply]
    exact Finset.sum_empty
  obtain ⟨hfin', hnat', _⟩ := multiplicitySumOnIoo_betaSum_le_of_linearIndependent hs1 hlin
  have hset : {x ∈ Set.Ioo (0 : ℝ) 1 | betaSum c k l x = 0} =
      {x ∈ Set.Ioo (0 : ℝ) 1 | betaSum c' (fun j ↦ k (emb j)) (fun j ↦ l (emb j)) x = 0} := by
    ext x; refine and_congr_right fun hx ↦ ?_; rw [hsum_eq x hx]
  have hcongr : Set.EqOn (fun x ↦ analyticOrderNatAt (betaSum c k l) x)
      (fun x ↦ analyticOrderNatAt
        (betaSum c' (fun j ↦ k (emb j)) (fun j ↦ l (emb j))) x)
      (Set.Ioo (0 : ℝ) 1) := fun x hx ↦ by
    dsimp only [analyticOrderNatAt]
    have hev : betaSum c k l =ᶠ[𝓝 x]
        betaSum c' (fun j ↦ k (emb j)) (fun j ↦ l (emb j)) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy ↦ hsum_eq y hy
    rw [analyticOrderAt_congr hev]
  have hmult_eq : multiplicitySumOnIoo (betaSum c k l) =
      multiplicitySumOnIoo (betaSum c' (fun j ↦ k (emb j)) (fun j ↦ l (emb j))) := by
    rw [multiplicitySumOnIoo_def, multiplicitySumOnIoo_def]
    exact finsum_mem_congr rfl hcongr
  have hnat : multiplicitySumOnIoo (betaSum c k l) ≤ fewnomialUpperBoundNat t :=
    hmult_eq ▸ hnat'.trans (fewnomialUpperBoundNat_mono hs1 hst)
  refine ⟨hset ▸ hfin', hnat, ?_⟩
  rw [← fewnomialUpperBound_def t, ← cast_fewnomialUpperBoundNat ht]
  exact_mod_cast hnat

/-- Distinct zero bound on `]0, 1[` for any `t`-term `betaSum c k l` (`1 ≤ t`) not identically
zero on `]0, 1[`. -/
theorem ncard_zeros_betaSum_le {t : ℕ} (ht : 1 ≤ t) (c k l : Fin t → ℝ)
    (hNeZero : ∃ x ∈ Set.Ioo (0 : ℝ) 1, betaSum c k l x ≠ 0) :
    {x ∈ Set.Ioo (0 : ℝ) 1 | betaSum c k l x = 0}.Finite ∧
      {x ∈ Set.Ioo (0 : ℝ) 1 | betaSum c k l x = 0}.ncard ≤ fewnomialUpperBoundNat t ∧
      ({x ∈ Set.Ioo (0 : ℝ) 1 | betaSum c k l x = 0}.ncard : ℝ) ≤
        (t : ℝ) ^ 3 / 3 - 3 * (t : ℝ) ^ 2 / 2 + 25 * (t : ℝ) / 6 - 3 := by
  obtain ⟨hfin, hnat, hreal⟩ := multiplicitySumOnIoo_betaSum_le ht c k l hNeZero
  have hnc_le := (ncard_zeros_le_multiplicitySumOnIoo (analyticOnNhd_betaSum c k l)
    hNeZero hfin).trans hnat
  refine ⟨hfin, hnc_le, ?_⟩
  rw [← fewnomialUpperBound_def t, ← cast_fewnomialUpperBoundNat ht]
  exact_mod_cast hnc_le

/-- **Theorem 1.1:** any generalized bivariate polynomial system
`∑ i : Fin t, a_i u^{α_i} v^{β_i} = ∑ j : Fin 3, b_j u^{γ_j} v^{δ_j} = 0` (`1 ≤ t`) whose
trinomial is not identically zero on `ℝ_{>0}^2` and whose positive solution set is finite has at
most `fewnomialUpperBoundNat t` (equivalently `t^3 / 3 - 3 * t^2 / 2 + 25 * t / 6 - 3`) solutions
in the positive quadrant `ℝ_{>0}^2`. -/
theorem ncard_posSolSetGen_le {t : ℕ} (ht : 1 ≤ t)
    {a α β : Fin t → ℝ} {b γ δ : Fin 3 → ℝ}
    (hNeZero : ∃ z, Fewnomial.IsPositiveVec z ∧ bivariateGenPoly b γ δ z ≠ 0)
    (hFin : (posSolSetGen a α β b γ δ).Finite) :
    (posSolSetGen a α β b γ δ).ncard ≤ fewnomialUpperBoundNat t ∧
      ((posSolSetGen a α β b γ δ).ncard : ℝ) ≤
        (t : ℝ) ^ 3 / 3 - 3 * (t : ℝ) ^ 2 / 2 + 25 * (t : ℝ) / 6 - 3 := by
  have hnat : (posSolSetGen a α β b γ δ).ncard ≤ fewnomialUpperBoundNat t := by
    rcases ncard_posSolSetGen_le_or_exists_betaSum ht hNeZero hFin with hcol |
        ⟨c, k, l, hne_b, _, hnc_eq⟩
    · exact hcol.trans (two_mul_sub_two_le_fewnomialUpperBoundNat ht)
    · rw [hnc_eq]
      exact (ncard_zeros_betaSum_le ht c k l hne_b).2.1
  refine ⟨hnat, ?_⟩
  rw [← fewnomialUpperBound_def t, ← cast_fewnomialUpperBoundNat ht]
  exact_mod_cast hnat

/-- **Theorem 1.1, `MvPolynomial (Fin 2) ℝ` formulation:** for any sparse
bivariate polynomials `f, g : MvPolynomial (Fin 2) ℝ` with `f.support.card ≤ t` (`1 ≤ t`),
`g ≠ 0`, `g.support.card ≤ 3`, and finite positive-quadrant common zero set `posSolSetMvPoly f g`,
the number of positive solutions is at most `t^3 / 3 - 3 * t^2 / 2 + 25 * t / 6 - 3`. -/
theorem ncard_posSolSetMvPoly_le {t : ℕ} (ht : 1 ≤ t) {f g : MvPolynomial (Fin 2) ℝ}
    (hf : f.support.card ≤ t) (hg_ne : g ≠ 0) (hg_card : g.support.card ≤ 3)
    (hFin : (posSolSetMvPoly f g).Finite) :
    (posSolSetMvPoly f g).ncard ≤ fewnomialUpperBoundNat t ∧
      ((posSolSetMvPoly f g).ncard : ℝ) ≤
        (t : ℝ) ^ 3 / 3 - 3 * (t : ℝ) ^ 2 / 2 + 25 * (t : ℝ) / 6 - 3 := by
  obtain ⟨a, α, β, b, γ, δ, hNeZero, heq⟩ :=
    exists_posSolSetGen_eq_posSolSetMvPoly hf hg_ne hg_card
  rw [heq] at hFin ⊢
  exact ncard_posSolSetGen_le ht hNeZero hFin

/-- Joint non-vacuity witness for `ncard_posSolSetGen_le` at `t = 3`: the system
`u^2 + v^2 - 1 / 2 = -1 + u + v = 0` has non-identically-zero trinomial, finite nonempty
positive-quadrant zero set `{![1/2, 1/2]}`, and satisfies `ncard = 1 ≤ 5`. -/
theorem exists_posSolSetGen_nonvacuity_witness :
    ∃ (a α β b γ δ : Fin 3 → ℝ),
      (∃ z, Fewnomial.IsPositiveVec z ∧ bivariateGenPoly b γ δ z ≠ 0) ∧
      (posSolSetGen a α β b γ δ).Finite ∧
      (posSolSetGen a α β b γ δ).Nonempty ∧
      (posSolSetGen a α β b γ δ).ncard ≤ fewnomialUpperBoundNat 3 := by
  let a : Fin 3 → ℝ := ![1, 1, -(1 / 2 : ℝ)]
  let α : Fin 3 → ℝ := ![2, 0, 0]
  let β : Fin 3 → ℝ := ![0, 2, 0]
  let b : Fin 3 → ℝ := ![-1, 1, 1]
  let γ : Fin 3 → ℝ := ![0, 1, 0]
  let δ : Fin 3 → ℝ := ![0, 0, 1]
  have hsol : posSolSetGen a α β b γ δ = {![(1 / 2 : ℝ), (1 / 2 : ℝ)]} := by
    ext z
    simp only [mem_posSolSetGen_iff, bivariateGenPoly_apply, Fin.sum_univ_three,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨hz, hf0, hg0⟩
      have hz0 : 0 < z 0 := hz 0
      have hz1 : 0 < z 1 := hz 1
      have hrf : z 0 ^ (2 : ℝ) = z 0 ^ (2 : ℕ) := by norm_cast
      have hrg : z 1 ^ (2 : ℝ) = z 1 ^ (2 : ℕ) := by norm_cast
      have hr0 : ∀ i : Fin 2, z i ^ (0 : ℝ) = 1 := fun i ↦ Real.rpow_zero (z i)
      have hr1 : ∀ i : Fin 2, z i ^ (1 : ℝ) = z i := fun i ↦ Real.rpow_one (z i)
      simp only [a, α, β, b, γ, δ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        hrf, hrg, hr0, hr1, mul_one, one_mul] at hf0 hg0
      have hz1_sub : z 1 = 1 - z 0 := by linarith
      rw [hz1_sub] at hf0
      have hsq : (z 0 - 1 / 2) ^ 2 = 0 := by linear_combination hf0 / 2
      have hz0_eq : z 0 = 1 / 2 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      have hz1_eq : z 1 = 1 / 2 := by rw [hz1_sub, hz0_eq]; norm_num
      ext i; fin_cases i <;> simp [hz0_eq, hz1_eq]
    · rintro rfl
      refine ⟨fun i ↦ by fin_cases i <;> norm_num, ?_, ?_⟩
      · norm_num [a, α, β, Fin.sum_univ_three]
      · norm_num [b, γ, δ, Fin.sum_univ_three]
  have hne_g : ∃ z, Fewnomial.IsPositiveVec z ∧ bivariateGenPoly b γ δ z ≠ 0 := by
    refine ⟨![1, 1], fun i ↦ by fin_cases i <;> norm_num, ?_⟩
    norm_num [bivariateGenPoly_apply, Fin.sum_univ_three, b, γ, δ]
  have hfin : (posSolSetGen a α β b γ δ).Finite := by rw [hsol]; exact Set.finite_singleton _
  refine ⟨a, α, β, b, γ, δ, hne_g, hfin, ?_, (ncard_posSolSetGen_le (by norm_num) hne_g hfin).1⟩
  rw [hsol]; exact Set.singleton_nonempty _

/-- Joint non-vacuity witness for `ncard_posSolSetMvPoly_le` at `t = 3`: the `MvPolynomial (Fin 2)
ℝ` system `u^2 + v^2 - 1 / 2 = u + v - 1 = 0` has `f.support.card ≤ 3`, `g ≠ 0`, `g.support.card
≤ 3`, finite nonempty positive solution set `{![1/2, 1/2]}`, and satisfies `ncard = 1 ≤ 5`. -/
theorem exists_posSolSetMvPoly_nonvacuity_witness :
    ∃ f g : MvPolynomial (Fin 2) ℝ,
      f.support.card ≤ 3 ∧ g ≠ 0 ∧ g.support.card ≤ 3 ∧
      (posSolSetMvPoly f g).Finite ∧ (posSolSetMvPoly f g).Nonempty ∧
      (posSolSetMvPoly f g).ncard ≤ fewnomialUpperBoundNat 3 := by
  let m00 : Fin 2 →₀ ℕ := 0
  let m10 : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let m01 : Fin 2 →₀ ℕ := Finsupp.single 1 1
  let m20 : Fin 2 →₀ ℕ := Finsupp.single 0 2
  let m02 : Fin 2 →₀ ℕ := Finsupp.single 1 2
  let f : MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.monomial m20 1 + MvPolynomial.monomial m02 1 +
      MvPolynomial.monomial m00 (-(1 / 2 : ℝ))
  let g : MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.monomial m10 1 + MvPolynomial.monomial m01 1 +
      MvPolynomial.monomial m00 (-1 : ℝ)
  have hf_card : f.support.card ≤ 3 := by
    have hsub : f.support ⊆ {m20, m02, m00} := by
      refine Finset.Subset.trans MvPolynomial.support_add ?_
      refine Finset.union_subset ?_ (Finset.Subset.trans MvPolynomial.support_monomial_subset ?_)
      · refine Finset.Subset.trans MvPolynomial.support_add ?_
        refine Finset.union_subset ?_ ?_ <;>
          refine Finset.Subset.trans MvPolynomial.support_monomial_subset ?_ <;>
          simp
      · simp
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_singleton m00).le))))
  have hg_card : g.support.card ≤ 3 := by
    have hsub : g.support ⊆ {m10, m01, m00} := by
      refine Finset.Subset.trans MvPolynomial.support_add ?_
      refine Finset.union_subset ?_ (Finset.Subset.trans MvPolynomial.support_monomial_subset ?_)
      · refine Finset.Subset.trans MvPolynomial.support_add ?_
        refine Finset.union_subset ?_ ?_ <;>
          refine Finset.Subset.trans MvPolynomial.support_monomial_subset ?_ <;>
          simp
      · simp
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_singleton m00).le))))
  have heval_f : ∀ z : Fin 2 → ℝ, MvPolynomial.eval z f = z 0 ^ 2 + z 1 ^ 2 - 1 / 2 := fun z ↦ by
    simp only [f, map_add, MvPolynomial.eval_monomial, m20, m02, m00, Finsupp.prod_zero_index,
      Finsupp.prod_single_index, pow_zero]
    ring
  have heval_g : ∀ z : Fin 2 → ℝ, MvPolynomial.eval z g = z 0 + z 1 - 1 := fun z ↦ by
    simp only [g, map_add, MvPolynomial.eval_monomial, m10, m01, m00, Finsupp.prod_zero_index,
      Finsupp.prod_single_index, pow_zero, pow_one]
    ring
  have hg_ne : g ≠ 0 := fun hg0 ↦ by
    have hev := congrArg (MvPolynomial.eval ![1, 1]) hg0
    rw [heval_g, map_zero] at hev
    norm_num at hev
  have hsol : posSolSetMvPoly f g = {![(1 / 2 : ℝ), (1 / 2 : ℝ)]} := by
    ext z
    simp only [mem_posSolSetMvPoly_iff, heval_f, heval_g, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, hf0, hg0⟩
      have hz1_sub : z 1 = 1 - z 0 := by linarith
      rw [hz1_sub] at hf0
      have hsq : (z 0 - 1 / 2) ^ 2 = 0 := by linear_combination hf0 / 2
      have hz0 : z 0 = 1 / 2 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      have hz1 : z 1 = 1 / 2 := by rw [hz1_sub, hz0]; norm_num
      ext i; fin_cases i <;> simp [hz0, hz1]
    · rintro rfl
      refine ⟨fun i ↦ by fin_cases i <;> norm_num, by norm_num, by norm_num⟩
  have hfin : (posSolSetMvPoly f g).Finite := by rw [hsol]; exact Set.finite_singleton _
  refine ⟨f, g, hf_card, hg_ne, hg_card, hfin, ?_,
    (ncard_posSolSetMvPoly_le (by norm_num) hf_card hg_ne hg_card hfin).1⟩
  rw [hsol]; exact Set.singleton_nonempty _

end Papers.arxiv_2409_01651
