module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omkar Baraskar, Agrim Dewan, Chandan Saha,
   Pulkit Sinha, "NP-hardness of testing equivalence to sparse polynomials and to
   constant-support polynomials", arXiv:2410.12251, https://arxiv.org/abs/2410.12251. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12251.ETSupportDefs
import Papers.arxiv_2410_12251.PrelimsBounds
import Mathlib.Algebra.CharP.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Algebraic Core of Constant-Support Equivalence Testing ($\mathrm{ETsupport}$, Section 5 & Appendix
D)

This module proves Observations 5.2–5.3, Proposition 5.1 (forward direction), Lemmas 5.1–5.2
(`P1Sep`, `P2Sep`), and Proposition 5.2 (reverse direction) of Section 5 (`ETCSP.tex`) and
Appendix D (`Appendix.tex` §D) for **every** constant support bound `σ ≥ 5` (both even and odd)
and **every** field `F` with `ringChar F = 0 ∨ σ + 1 < ringChar F`.
-/

public section

namespace Papers.arxiv_2410_12251

open MvPolynomial

section ETSupportAnalysis

variable {F : Type*} [Field F]

/-- **Observation 5.3 (`ETCSP.tex:32-35`)**: for any `A ∈ GL(N, F)` and `σ ≥ 5`,
`polySupport (linearSubst A (etSupPoly ...))` equals the maximum of the supports of all
transformed `P ⊔ Q` terms and the transformed clause sum `∑ R_k(Aw)`. -/
theorem etSupPoly_linearSubst_support_eq {p σ : ℕ} (hσ : 5 ≤ σ)
    (hp : p = 0 ∨ σ + 1 < p) {ψ : Norm3CNF}
    (hψ : ∀ c ∈ ψ.clauses, c.WellFormed ψ.numVars)
    (A : Matrix (Fin (2 * ψ.numVars + (σ - 5))) (Fin (2 * ψ.numVars + (σ - 5))) F) :
    polySupport (linearSubst A (etSupPoly (R := F) p σ ψ hψ)) =
      max ((Finset.univ : Finset (Fin (etSupPQSets ψ.numVars σ).length)).sup fun t =>
          polySupport (linearSubst A
            (etSupPQTerm ψ.numVars σ ((etSupPQSets ψ.numVars σ)[t.1]'t.2) (etSupDeg p σ t.1))))
        (polySupport (∑ k : Fin ψ.clauses.length,
          linearSubst A (etSupR ψ.numVars σ (ψ.clauses[k.1]'k.2)
            (hψ _ (List.getElem_mem k.2))))) := by
  classical
  have hp_mono : StrictMono (etSupDeg p σ) := etSupDeg_strictMono (hp.imp_right fun h => by omega)
  have hpq_hom : ∀ t : Fin (etSupPQSets ψ.numVars σ).length,
      (linearSubst A (etSupPQTerm (R := F) ψ.numVars σ
        ((etSupPQSets ψ.numVars σ)[t.1]'t.2) (etSupDeg p σ t.1))).IsHomogeneous
        (σ * etSupDeg p σ t.1) := by
    intro t
    have hprop := etSupPQSets_prop (List.getElem_mem t.2)
    have hhom := etSupPQTerm_isHomogeneous (R := F) hprop.2.1 hprop.2.2 (etSupDeg p σ t.1)
    rw [hprop.1] at hhom
    exact linearSubst_isHomogeneous A hhom
  have hpq_disj : Set.PairwiseDisjoint
      ((Finset.univ : Finset (Fin (etSupPQSets ψ.numVars σ).length)) :
        Set (Fin (etSupPQSets ψ.numVars σ).length))
      (fun t : Fin (etSupPQSets ψ.numVars σ).length =>
        (linearSubst A (etSupPQTerm (R := F) ψ.numVars σ
          ((etSupPQSets ψ.numVars σ)[t.1]'t.2) (etSupDeg p σ t.1))).support) := by
    intro t₁ _ t₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro m hm1 hm2
    have h1 := hpq_hom t₁ (MvPolynomial.mem_support_iff.1 hm1)
    have h2 := hpq_hom t₂ (MvPolynomial.mem_support_iff.1 hm2)
    have hdeg_eq : σ * etSupDeg p σ t₁.1 = σ * etSupDeg p σ t₂.1 := h1.symm.trans h2
    have hdt : etSupDeg p σ t₁.1 = etSupDeg p σ t₂.1 :=
      Nat.eq_of_mul_eq_mul_left (by omega : 0 < σ) hdeg_eq
    exact hne (Fin.ext (hp_mono.injective hdt))
  have hR_deg : ∀ m ∈ (∑ k : Fin ψ.clauses.length,
      linearSubst A (etSupR (R := F) ψ.numVars σ (ψ.clauses[k.1]'k.2)
        (hψ _ (List.getElem_mem k.2)))).support,
      Finsupp.weight 1 m ≤ σ + 4 := by
    intro m hm
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum hm)
    have htd : (linearSubst A (etSupR (R := F) ψ.numVars σ (ψ.clauses[k.1]'k.2)
        (hψ _ (List.getElem_mem k.2)))).totalDegree ≤ σ + 4 :=
      (totalDegree_linearSubst_le A _).trans (etSupR_totalDegree_le hσ _ _)
    have hle := MvPolynomial.le_totalDegree hk
    rw [Finsupp.weight_apply]
    simp only [Pi.one_apply, smul_eq_mul, mul_one]
    exact hle.trans htd
  have hdisj_PQ_R : Disjoint
      (∑ t : Fin (etSupPQSets ψ.numVars σ).length,
        linearSubst A (etSupPQTerm (R := F) ψ.numVars σ
          ((etSupPQSets ψ.numVars σ)[t.1]'t.2) (etSupDeg p σ t.1))).support
      (∑ k : Fin ψ.clauses.length,
        linearSubst A (etSupR (R := F) ψ.numVars σ (ψ.clauses[k.1]'k.2)
          (hψ _ (List.getElem_mem k.2)))).support := by
    rw [Finset.disjoint_left]
    intro m hmPQ hmR
    obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum hmPQ)
    have h1 : Finsupp.weight 1 m = σ * etSupDeg p σ t.1 :=
      hpq_hom t (MvPolynomial.mem_support_iff.1 ht)
    have h2 : Finsupp.weight 1 m ≤ σ + 4 := hR_deg m hmR
    have hge : σ + 1 ≤ etSupDeg p σ t.1 := etSupDeg_ge hp t.1
    have hbig : σ + 4 < σ * (σ + 1) := by nlinarith
    have hmul : σ * (σ + 1) ≤ σ * etSupDeg p σ t.1 := Nat.mul_le_mul_left σ hge
    omega
  rw [etSupPoly_eq, map_add, map_sum, map_sum,
    polySupport_add_eq_max_of_disjoint hdisj_PQ_R,
    polySupport_sum_of_pairwise_disjoint Finset.univ _ hpq_disj]

/-- **Observation 5.2 (`ETCSP.tex:29-31`)**: for any `σ ≥ 5`, `p = 0 ∨ σ + 1 < p`, `char F ≠ 2, 3`,
and well-formed `ψ`, `polySupport (etSupPoly ...) = σ + 1`. -/
theorem etSupPoly_support_eq {p σ : ℕ} (hσ : 5 ≤ σ)
    (hp : p = 0 ∨ σ + 1 < p) (hchar2 : (2 : F) ≠ 0) (hchar3 : (3 : F) ≠ 0)
    {ψ : Norm3CNF} (hψ : ψ.WellFormed (σ + 4)) :
    polySupport (etSupPoly (R := F) p σ ψ hψ.2.2.1) = σ + 1 := by
  classical
  let I : Matrix (Fin (2 * ψ.numVars + (σ - 5))) (Fin (2 * ψ.numVars + (σ - 5))) F := 1
  have hid := etSupPoly_linearSubst_support_eq (F := F) hσ hp hψ.2.2.1 I
  rw [show linearSubst I (etSupPoly (R := F) p σ ψ hψ.2.2.1) =
    etSupPoly (R := F) p σ ψ hψ.2.2.1 from linearSubst_one _] at hid
  rw [hid]
  have hPQ_le : (Finset.univ : Finset (Fin (etSupPQSets ψ.numVars σ).length)).sup (fun t =>
      polySupport (linearSubst I
        (etSupPQTerm ψ.numVars σ ((etSupPQSets ψ.numVars σ)[t.1]'t.2) (etSupDeg p σ t.1)))) ≤
          σ := by
    refine Finset.sup_le fun t _ => ?_
    rw [show linearSubst I _ = _ from linearSubst_one _, etSupPQTerm_eq_monomial,
      polySupport_eq_sup, MvPolynomial.support_monomial]
    simp only [one_ne_zero, ↓reduceIte, Finset.sup_singleton, monomialSupport_eq_card_support]
    have hprop := etSupPQSets_prop (List.getElem_mem t.2)
    have hsub : (∑ v ∈ listToFinsetFin (2 * ψ.numVars + (σ - 5))
        ((etSupPQSets ψ.numVars σ)[t.1]'t.2), Finsupp.single v (etSupDeg p σ t.1)).support ⊆
        listToFinsetFin (2 * ψ.numVars + (σ - 5)) ((etSupPQSets ψ.numVars σ)[t.1]'t.2) := by
      intro w hw
      by_contra hnot
      have h0 : (∑ v ∈ listToFinsetFin (2 * ψ.numVars + (σ - 5))
          ((etSupPQSets ψ.numVars σ)[t.1]'t.2), Finsupp.single v (etSupDeg p σ t.1)) w = 0 := by
        rw [finsupp_sum_apply]
        exact Finset.sum_eq_zero fun v hv => Finsupp.single_eq_of_ne (fun h => hnot (h ▸ hv))
      exact Finsupp.mem_support_iff.1 hw h0
    calc _ ≤ (listToFinsetFin (2 * ψ.numVars + (σ - 5))
            ((etSupPQSets ψ.numVars σ)[t.1]'t.2)).card := Finset.card_le_card hsub
      _ = ((etSupPQSets ψ.numVars σ)[t.1]'t.2).length :=
          card_listToFinsetFin hprop.2.1 hprop.2.2
      _ = σ := hprop.1
  have hR_disj : Set.PairwiseDisjoint
      ((Finset.univ : Finset (Fin ψ.clauses.length)) : Set (Fin ψ.clauses.length))
      (fun k : Fin ψ.clauses.length =>
        (linearSubst I (etSupR ψ.numVars σ (ψ.clauses[k.1]'k.2)
          (hψ.2.2.1 _ (List.getElem_mem k.2)))).support) := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun]
    have hcl_ne : ψ.clauses[k₁.1]'k₁.2 ≠ ψ.clauses[k₂.1]'k₂.2 := by
      intro heq
      exact hne (Fin.ext ((List.Nodup.getElem_inj_iff hψ.2.2.2.1).1 heq))
    exact etSupR_disjoint_support_of_structured
      (vx := etSupIdxX ψ.numVars σ) (vy := etSupIdxY ψ.numVars σ) (vz := etSupIdxZ ψ.numVars σ)
      (α := fun _ => 1) (β := fun _ => 1) (γ := fun _ => 0) (δ := fun _ => 1)
      (etSupIdxX_injective _ _) (etSupIdxY_injective _ _)
      (etSupIdxY_ne_X _ _) (etSupIdxX_ne_Z _ _) (etSupIdxY_ne_Z _ _)
      (fun i => by simp [I, linearSubst_one])
      (fun i => by simp [I, linearSubst_one])
      (fun t => by simp [I, linearSubst_one])
      _ _ hcl_ne
  have hR_sup : polySupport (∑ k : Fin ψ.clauses.length,
      linearSubst I (etSupR ψ.numVars σ (ψ.clauses[k.1]'k.2)
        (hψ.2.2.1 _ (List.getElem_mem k.2)))) = σ + 1 := by
    rw [polySupport_sum_of_pairwise_disjoint Finset.univ _ hR_disj]
    have hR_each : ∀ k : Fin ψ.clauses.length,
        polySupport (linearSubst I (etSupR ψ.numVars σ (ψ.clauses[k.1]'k.2)
          (hψ.2.2.1 _ (List.getElem_mem k.2)))) =
        (if (ψ.clauses[k.1]'k.2).l1.2 then 2 else 1) +
        (if (ψ.clauses[k.1]'k.2).l2.2 then 2 else 1) +
        (if (ψ.clauses[k.1]'k.2).l3.2 then 2 else 1) + (σ - 5) := by
      intro k
      have h := polySupport_structured_etSupR (F := F)
        (A := I) (vx := etSupIdxX ψ.numVars σ) (vy := etSupIdxY ψ.numVars σ)
        (vz := etSupIdxZ ψ.numVars σ)
        (α := fun _ => 1) (β := fun _ => 1) (γ := fun _ => 0) (δ := fun _ => 1)
        (etSupIdxX_injective _ _) (etSupIdxY_injective _ _) (etSupIdxZ_injective _ _)
        (etSupIdxY_ne_X _ _) (etSupIdxX_ne_Z _ _) (etSupIdxY_ne_Z _ _)
        (fun _ => one_ne_zero) (fun _ => one_ne_zero)
        (fun i => by simp [I, linearSubst_one]) (fun i => by simp [I, linearSubst_one])
        (fun t => by simp [I, linearSubst_one]) hchar2 hchar3
        (hψ.2.2.1 _ (List.getElem_mem k.2))
      rw [h]
      have hneg1 : (-1 : F) ≠ 0 := neg_ne_zero.2 one_ne_zero
      cases (ψ.clauses[k.1]'k.2).l1.2 <;> cases (ψ.clauses[k.1]'k.2).l2.2 <;>
        cases (ψ.clauses[k.1]'k.2).l3.2 <;> simp [hneg1]
    apply le_antisymm
    · refine Finset.sup_le fun k _ => ?_
      rw [hR_each k]
      split_ifs <;> omega
    · obtain ⟨c₀, rest, hcl_eq, hc₀⟩ := hψ.2.2.2.2
      have h0lt : 0 < ψ.clauses.length := hψ.2.1
      have h0eq : ψ.clauses[0]'h0lt = c₀ := by simp [hcl_eq]
      have hle := Finset.le_sup
        (f := fun k : Fin ψ.clauses.length =>
          polySupport (linearSubst I (etSupR ψ.numVars σ (ψ.clauses[k.1]'k.2)
            (hψ.2.2.1 _ (List.getElem_mem k.2)))))
        (Finset.mem_univ (⟨0, h0lt⟩ : Fin ψ.clauses.length))
      rw [hR_each ⟨0, h0lt⟩] at hle
      simp only [h0eq, hc₀.1, hc₀.2.1, hc₀.2.2, ↓reduceIte] at hle
      omega
  rw [hR_sup]; omega

/-! ### Forward direction (Proposition 5.1) -/

/-- Forward triangular linear transform `A_u` (`ETCSP.tex:54`):
`z_t ↦ z_t`, `x_i ↦ x_i`, `y_i ↦ y_i + (if u i then 0 else 1) * x_i`. -/
def etSupFwdMatrix {n σ : ℕ} (u : Fin n → Bool) :
    Matrix (Fin (2 * n + (σ - 5))) (Fin (2 * n + (σ - 5))) F :=
  Matrix.of fun r c =>
    if r = c then 1
    else if h : r.1 < 2 * n ∧ r.1 % 2 = 0 ∧ c.1 = r.1 + 1 then
      if u ⟨r.1 / 2, by omega⟩ then 0 else 1
    else 0

theorem etSupFwdMatrix_det {n σ : ℕ} (u : Fin n → Bool) :
    (etSupFwdMatrix (F := F) (σ := σ) u).det = 1 := by
  have htri : (etSupFwdMatrix (F := F) (σ := σ) u).BlockTriangular id := by
    intro r c hlt
    have hne : r ≠ c := ne_of_gt hlt
    have hgt : c.1 < r.1 := hlt
    simp only [etSupFwdMatrix, Matrix.of_apply, hne, ↓reduceIte]
    have hnot : ¬ (r.1 < 2 * n ∧ r.1 % 2 = 0 ∧ c.1 = r.1 + 1) := by omega
    simp only [hnot, ↓reduceDIte]
  rw [Matrix.det_of_isUpperTriangular htri]
  refine Finset.prod_eq_one fun i _ => ?_
  simp [etSupFwdMatrix]

theorem linearSubst_etSupFwdMatrix_X {n σ : ℕ} (u : Fin n → Bool) (i : Fin n) :
    linearSubst (etSupFwdMatrix (F := F) (σ := σ) u) (X (etSupIdxX n σ i)) =
      X (etSupIdxX n σ i) := by
  rw [linearSubst_X_eq, Finset.sum_eq_single (etSupIdxX n σ i)]
  · simp [etSupFwdMatrix]
  · intro j _ hne
    have hnot : ¬ ((etSupIdxX n σ i).1 < 2 * n ∧ (etSupIdxX n σ i).1 % 2 = 0 ∧
        j.1 = (etSupIdxX n σ i).1 + 1) := by
      rw [etSupIdxX_val]; omega
    simp [etSupFwdMatrix, hne.symm, hnot]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem linearSubst_etSupFwdMatrix_Z {n σ : ℕ} (u : Fin n → Bool) (t : Fin (σ - 5)) :
    linearSubst (etSupFwdMatrix (F := F) (σ := σ) u) (X (etSupIdxZ n σ t)) =
      X (etSupIdxZ n σ t) := by
  rw [linearSubst_X_eq, Finset.sum_eq_single (etSupIdxZ n σ t)]
  · simp [etSupFwdMatrix]
  · intro j _ hne
    have hnot : ¬ ((etSupIdxZ n σ t).1 < 2 * n ∧ (etSupIdxZ n σ t).1 % 2 = 0 ∧
        j.1 = (etSupIdxZ n σ t).1 + 1) := by
      rw [etSupIdxZ_val]; omega
    simp [etSupFwdMatrix, hne.symm, hnot]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem linearSubst_etSupFwdMatrix_Y {n σ : ℕ} (u : Fin n → Bool) (i : Fin n) :
    linearSubst (etSupFwdMatrix (F := F) (σ := σ) u) (X (etSupIdxY n σ i)) =
      X (etSupIdxY n σ i) + C (if u i then (0 : F) else 1) * X (etSupIdxX n σ i) := by
  rw [linearSubst_X_eq, ← Finset.sum_subset
    (Finset.subset_univ ({etSupIdxY n σ i, etSupIdxX n σ i} : Finset _))]
  · rw [Finset.sum_pair (etSupIdxY_ne_X n σ i i)]
    have h1 : etSupFwdMatrix (F := F) (σ := σ) u (etSupIdxY n σ i) (etSupIdxY n σ i) = 1 := by
      simp [etSupFwdMatrix]
    have h2 : etSupFwdMatrix (F := F) (σ := σ) u (etSupIdxY n σ i) (etSupIdxX n σ i) =
        if u i then 0 else 1 := by
      simp only [etSupFwdMatrix, Matrix.of_apply, etSupIdxY_ne_X, ↓reduceIte]
      have hcond : (etSupIdxY n σ i).1 < 2 * n ∧ (etSupIdxY n σ i).1 % 2 = 0 ∧
          (etSupIdxX n σ i).1 = (etSupIdxY n σ i).1 + 1 := by
        rw [etSupIdxY_val, etSupIdxX_val]; omega
      simp only [hcond, and_self, ↓reduceDIte]
      have hdiv : (⟨(etSupIdxY n σ i).1 / 2, by rw [etSupIdxY_val]; omega⟩ : Fin n) = i := by
        apply Fin.ext; dsimp only; rw [etSupIdxY_val]; omega
      rw [hdiv]
    rw [h1, h2, map_one, one_mul]
  · intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    have hne1 : etSupIdxY n σ i ≠ j := Ne.symm hj.1
    have hnot : ¬ ((etSupIdxY n σ i).1 < 2 * n ∧ (etSupIdxY n σ i).1 % 2 = 0 ∧
        j.1 = (etSupIdxY n σ i).1 + 1) := fun h =>
      hj.2 (Fin.ext (by rw [etSupIdxY_val] at h; rw [etSupIdxX_val]; exact h.2.2))
    simp [etSupFwdMatrix, hne1, hnot]

/-- **Proposition 5.1 (`ETCSP.tex:50-65`)**: if `u` satisfies `ψ`, then
`polySupport (linearSubst (etSupFwdMatrix u) (etSupPoly ...)) ≤ σ`. -/
theorem etSup_fwd_support_le {p σ : ℕ} (hσ : 5 ≤ σ) (hp : p = 0 ∨ σ + 1 < p)
    (hchar2 : (2 : F) ≠ 0) (hchar3 : (3 : F) ≠ 0)
    {ψ : Norm3CNF} (hψ : ∀ c ∈ ψ.clauses, c.WellFormed ψ.numVars)
    {u : Fin ψ.numVars → Bool} (hu : ψ.eval u) :
    polySupport (linearSubst (etSupFwdMatrix (F := F) (σ := σ) u)
      (etSupPoly p σ ψ hψ)) ≤ σ := by
  classical
  let n := ψ.numVars
  let N := 2 * n + (σ - 5)
  let A := etSupFwdMatrix (F := F) (σ := σ) u
  rw [etSupPoly_linearSubst_support_eq hσ hp hψ A]
  refine max_le ?_ ?_
  · refine Finset.sup_le fun t _ => ?_
    let S := (etSupPQSets n σ)[t.1]'t.2
    have hmem : S ∈ etSupPQSets n σ := List.getElem_mem t.2
    have hprop := etSupPQSets_prop hmem
    have hclosed : ∀ v ∈ listToFinsetFin N S,
        (linearSubst A (X v)).vars ⊆ listToFinsetFin N S := by
      intro v hv
      have hvS : v.1 ∈ S := mem_listToFinsetFin_iff.1 hv
      by_cases hlt : v.1 < 2 * n
      · by_cases hev : v.1 % 2 = 0
        · let i : Fin n := ⟨v.1 / 2, by omega⟩
          have hveq : v = etSupIdxY n σ i := Fin.ext (by rw [etSupIdxY_val]; dsimp only [i]; omega)
          rw [hveq, linearSubst_etSupFwdMatrix_Y]
          have hx_in : (etSupIdxX n σ i).1 ∈ S := by
            rcases List.mem_append.1 hmem with hP | hQ
            · exfalso
              rw [etSupPSets_eq, List.mem_map] at hP
              obtain ⟨l, _, hSeq⟩ := hP
              rw [← hSeq] at hvS
              obtain ⟨j, _, hj⟩ := List.mem_map.1 hvS
              rw [etSupXZVal_eq] at hj; split_ifs at hj <;> omega
            · rw [etSupQSets_eq] at hQ
              split_ifs at hQ
              · obtain ⟨l, _, hSeq⟩ := List.mem_map.1 hQ
                rw [← hSeq] at hvS ⊢
                obtain ⟨i', hi', hvi'⟩ := List.mem_flatMap.1 hvS
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hvi'
                have hi_eq : i' = i.1 := by dsimp only [i]; rcases hvi' with h | h <;> omega
                refine List.mem_flatMap.2 ⟨i', hi', ?_⟩
                simp [etSupIdxX_val, hi_eq]
              · obtain ⟨s, _, hr⟩ := List.mem_flatMap.1 hQ
                obtain ⟨r, _, hSeq⟩ := List.mem_map.1 hr
                rw [← hSeq] at hvS ⊢
                obtain ⟨i', hi', hvi'⟩ := List.mem_flatMap.1 hvS
                split_ifs at hvi' with hir
                · simp only [List.mem_singleton] at hvi'; omega
                · simp only [List.mem_cons, List.not_mem_nil, or_false] at hvi'
                  have hi_eq : i' = i.1 := by dsimp only [i]; rcases hvi' with h | h <;> omega
                  refine List.mem_flatMap.2 ⟨i', hi', ?_⟩
                  simp only [hir, ↓reduceIte, etSupIdxX_val, List.mem_cons, List.not_mem_nil,
                    or_false]
                  exact Or.inr (by omega)
          intro w hw
          rcases Finset.mem_union.1 (MvPolynomial.vars_add_subset _ _ hw) with hY | hX
          · simp only [MvPolynomial.vars_X, Finset.mem_singleton] at hY
            rw [hY, ← hveq]; exact hv
          · rcases Finset.mem_union.1 (MvPolynomial.vars_mul _ _ hX) with hC | hX'
            · split_ifs at hC <;> simp at hC
            · simp only [MvPolynomial.vars_X, Finset.mem_singleton] at hX'
              rw [hX']; exact mem_listToFinsetFin_iff.2 hx_in
        · let i : Fin n := ⟨v.1 / 2, by omega⟩
          have hveq : v = etSupIdxX n σ i := Fin.ext (by rw [etSupIdxX_val]; dsimp only [i]; omega)
          rw [hveq, linearSubst_etSupFwdMatrix_X]
          intro w hw; simp only [MvPolynomial.vars_X, Finset.mem_singleton] at hw
          rw [hw, ← hveq]; exact hv
      · let tZ : Fin (σ - 5) := ⟨v.1 - 2 * n, by omega⟩
        have hveq : v = etSupIdxZ n σ tZ := Fin.ext (by rw [etSupIdxZ_val]; dsimp only [tZ]; omega)
        rw [hveq, linearSubst_etSupFwdMatrix_Z]
        intro w hw; simp only [MvPolynomial.vars_X, Finset.mem_singleton] at hw
        rw [hw, ← hveq]; exact hv
    have hvars_prod : (linearSubst A (etSupPQTerm (R := F) n σ S (etSupDeg p σ t.1))).vars ⊆
        listToFinsetFin N S := by
      rw [etSupPQTerm_eq, map_prod]
      have hgen : ∀ s : Finset (Fin N), s ⊆ listToFinsetFin N S →
          (∏ v ∈ s, linearSubst A ((X v : MvPolynomial (Fin N) F) ^ etSupDeg p σ t.1)).vars ⊆
            listToFinsetFin N S := by
        intro s hs
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          intro w hw
          rw [Finset.prod_insert ha] at hw
          rcases Finset.mem_union.1 (MvPolynomial.vars_mul _ _ hw) with h1 | h2
          · rw [map_pow] at h1
            exact hclosed a (hs (Finset.mem_insert_self a s)) (MvPolynomial.vars_pow _ _ h1)
          · exact ih (Finset.Subset.trans (Finset.subset_insert a s) hs) h2
      exact hgen _ Finset.Subset.rfl
    rw [polySupport_eq_sup]
    refine Finset.sup_le fun m hm => ?_
    rw [monomialSupport_eq_card_support]
    have hsub : m.support ⊆ listToFinsetFin N S := fun w hw =>
      hvars_prod ((MvPolynomial.mem_vars_iff_mem_support w).2 ⟨m, hm, hw⟩)
    calc m.support.card ≤ (listToFinsetFin N S).card := Finset.card_le_card hsub
      _ = S.length := card_listToFinsetFin hprop.2.1 hprop.2.2
      _ = σ := hprop.1
  · rw [polySupport_le_iff]
    intro m hm
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum hm)
    refine (monomialSupport_le_polySupport hk).trans ?_
    have hc := hψ _ (List.getElem_mem k.2)
    have hsp := polySupport_structured_etSupR (F := F) (A := A)
      (vx := etSupIdxX n σ) (vy := etSupIdxY n σ) (vz := etSupIdxZ n σ)
      (α := fun _ => 1) (β := fun _ => 1) (γ := fun i => if u i then 0 else 1) (δ := fun _ => 1)
      (etSupIdxX_injective _ _) (etSupIdxY_injective _ _) (etSupIdxZ_injective _ _)
      (etSupIdxY_ne_X _ _) (etSupIdxX_ne_Z _ _) (etSupIdxY_ne_Z _ _)
      (fun _ => one_ne_zero) (fun _ => one_ne_zero)
      (fun i => by rw [map_one, one_mul]; exact linearSubst_etSupFwdMatrix_X (F := F) (σ := σ) u i)
      (fun i => by rw [map_one, one_mul]; exact linearSubst_etSupFwdMatrix_Y (F := F) (σ := σ) u i)
      (fun t => by rw [map_one, one_mul]; exact linearSubst_etSupFwdMatrix_Z (F := F) (σ := σ) u t)
      hchar2 hchar3 hc
    rw [hsp]
    have hsat_zero : ∀ (j : Fin n) (a : Bool), u j ≠ a →
        (if a then (if u j then (0 : F) else 1) - 1 else (if u j then 0 else 1)) = 0 := by
      intro j a hne; cases huj : u j <;> cases ha : a <;> simp_all
    have hev := hu _ (List.getElem_mem k.2)
    rcases hev with ⟨_, hs1⟩ | ⟨_, hs2⟩ | ⟨_, hs3⟩
    · rw [hsat_zero _ _ hs1]; simp only [↓reduceIte]; split_ifs <;> omega
    · rw [hsat_zero _ _ hs2]; simp only [↓reduceIte]; split_ifs <;> omega
    · rw [hsat_zero _ _ hs3]; simp only [↓reduceIte]; split_ifs <;> omega

/-! ### Linear-algebra span intersection and Lemmas 5.1 & 5.2 (`P1Sep`, `P2Sep`) -/

private theorem mem_span_X_iff {N : ℕ} {B : Finset (Fin N)} {p : MvPolynomial (Fin N) F} :
    p ∈ Submodule.span F ((X : Fin N → MvPolynomial (Fin N) F) '' (B : Set (Fin N))) ↔
      IsLinearForm p ∧ p.vars ⊆ B := by
  classical
  constructor
  · intro hp
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨w, hw, rfl⟩
      refine ⟨(isLinearForm_iff_isHomogeneous _).2 (MvPolynomial.isHomogeneous_X F w), ?_⟩
      intro v hv; simp only [MvPolynomial.vars_X, Finset.mem_singleton] at hv
      exact hv ▸ hw
    · exact ⟨(isLinearForm_iff_isHomogeneous _).2 (MvPolynomial.isHomogeneous_zero (Fin N) F 1),
        by simp⟩
    · intro x y _ _ hx hy
      exact ⟨(isLinearForm_iff_isHomogeneous _).2
        (((isLinearForm_iff_isHomogeneous x).1 hx.1).add
          ((isLinearForm_iff_isHomogeneous y).1 hy.1)),
        (MvPolynomial.vars_add_subset x y).trans (Finset.union_subset hx.2 hy.2)⟩
    · intro a x _ hx
      refine ⟨?_, ?_⟩
      · rw [smul_eq_C_mul]
        exact (isLinearForm_iff_isHomogeneous _).2
          (by simpa [zero_add] using
            (MvPolynomial.isHomogeneous_C _ a).mul ((isLinearForm_iff_isHomogeneous x).1 hx.1))
      · rw [smul_eq_C_mul]
        exact (MvPolynomial.vars_mul _ _).trans
          (Finset.union_subset (by simp) hx.2)
  · rintro ⟨hlin, hvars⟩
    rw [hlin.eq_sum_vars]
    refine Submodule.sum_mem _ fun w hw => ?_
    rw [← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, hvars hw, rfl⟩)

private theorem finrank_span_X {N : ℕ} (B : Finset (Fin N)) :
    Module.finrank F
      (Submodule.span F ((X : Fin N → MvPolynomial (Fin N) F) '' (B : Set (Fin N)))) = B.card := by
  have h1 : IsUnit (1 : Matrix (Fin N) (Fin N) F).det := by simp
  have hli : LinearIndependent F (fun i : Fin N => (X i : MvPolynomial (Fin N) F)) := by
    simpa [linearSubst_one] using linearIndependent_linearSubst_X h1
  have hliB : LinearIndependent F (fun i : B => (X i.1 : MvPolynomial (Fin N) F)) :=
    hli.comp Subtype.val Subtype.val_injective
  have hrange : Set.range (fun i : B => (X i.1 : MvPolynomial (Fin N) F)) =
      (X : Fin N → MvPolynomial (Fin N) F) '' (B : Set (Fin N)) := by
    ext p; simp
  rw [← hrange, finrank_span_eq_card hliB, Fintype.card_coe]

/-- Core consequence of Claim 2.2: if `S` has size `σ` and `polySupport (A (∏_{v ∈ S} v^d)) ≤ σ`,
then `B := ⋃_{v ∈ S} vars(A v)` has size `σ` and `span (A '' (X '' S)) = span (X '' B)`. -/
private theorem span_linearSubst_eq_span_vars_of_polySupport_le {N σ d : ℕ}
    {A : Matrix (Fin N) (Fin N) F} (hA : IsUnit A.det)
    {S : Finset (Fin N)} (hScard : S.card = σ) (hd : σ + 1 ≤ d)
    (hchar : CharZero F ∨ ∃ p : ℕ, CharP F p ∧ p.Prime ∧
      (d < p ∨ (σ + 1 < p ∧ ∃ k : ℕ, d = p ^ k - 1)))
    (hle : polySupport (linearSubst A (∏ v ∈ S, (X v : MvPolynomial (Fin N) F) ^ d)) ≤ σ) :
    let B : Finset (Fin N) := S.biUnion fun v => (linearSubst A (X v)).vars
    B.card = σ ∧
    Submodule.span F (linearSubst A '' ((X : Fin N →
      MvPolynomial (Fin N) F) '' (S : Set (Fin N)))) =
      Submodule.span F ((X : Fin N → MvPolynomial (Fin N) F) '' (B : Set (Fin N))) := by
  classical
  dsimp only
  let B : Finset (Fin N) := S.biUnion fun v => (linearSubst A (X v)).vars
  let e : Fin σ ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hScard])).symm
  let ℓ : Fin σ → MvPolynomial (Fin N) F := fun r => linearSubst A (X (e r).1)
  have hlin : ∀ r, IsLinearForm (ℓ r) := fun r => isLinearForm_linearSubst_X A _
  have hli_all := linearIndependent_linearSubst_X hA
  have hli : LinearIndependent F ℓ :=
    hli_all.comp (fun r : Fin σ => (e r).1) (Subtype.val_injective.comp e.injective)
  have hB_eq : (Finset.univ.biUnion fun r : Fin σ => (ℓ r).vars) = B := by
    ext w
    simp only [B, ℓ, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨r, hr⟩; exact ⟨(e r).1, (e r).2, hr⟩
    · rintro ⟨v, hv, hw⟩; exact ⟨e.symm ⟨v, hv⟩, by simpa using hw⟩
  have hB_le : B.card ≤ σ := by
    by_contra hgt
    push Not at hgt
    have hprod_eq : linearSubst A (∏ v ∈ S, (X v : MvPolynomial (Fin N) F) ^ d) =
        ∏ r : Fin σ, ℓ r ^ d := by
      rw [map_prod, ← Finset.prod_coe_sort S]
      refine Fintype.prod_equiv e.symm _ _ fun v => ?_
      simp [ℓ, map_pow]
    have hge := polySupport_prod_linearForm_pow_ge hd ℓ hlin hli (hB_eq.symm ▸ hgt) hchar
    rw [← hprod_eq] at hge; omega
  let W₁ := Submodule.span F
    (linearSubst A '' ((X : Fin N → MvPolynomial (Fin N) F) '' (S : Set (Fin N))))
  let W₂ := Submodule.span F ((X : Fin N → MvPolynomial (Fin N) F) '' (B : Set (Fin N)))
  have hsub : W₁ ≤ W₂ := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact mem_span_X_iff.2 ⟨isLinearForm_linearSubst_X A v,
      Finset.subset_biUnion_of_mem (fun u => (linearSubst A (X u)).vars) hv⟩
  have hrange1 : Set.range ℓ =
      linearSubst A '' ((X : Fin N → MvPolynomial (Fin N) F) '' (S : Set (Fin N))) := by
    ext p
    simp only [Set.mem_range, Set.mem_image, Finset.mem_coe, ℓ]
    constructor
    · rintro ⟨r, rfl⟩; exact ⟨X (e r).1, ⟨(e r).1, (e r).2, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨e.symm ⟨v, hv⟩, by simp⟩
  have hfd2 : FiniteDimensional F W₂ := by
    have : Set.Finite ((X : Fin N → MvPolynomial (Fin N) F) '' (B : Set (Fin N))) :=
      B.finite_toSet.image _
    exact FiniteDimensional.span_of_finite F this
  have hfr1 : Module.finrank F W₁ = σ := by
    change Module.finrank F (Submodule.span F _) = σ
    rw [← hrange1, finrank_span_eq_card hli, Fintype.card_fin]
  have hfr2 : Module.finrank F W₂ = B.card := finrank_span_X (F := F) B
  have hle_fr : σ ≤ B.card := by
    rw [← hfr1, ← hfr2]
    exact Submodule.finrank_mono hsub
  have hB_eq_σ : B.card = σ := le_antisymm hB_le hle_fr
  exact ⟨hB_eq_σ, Submodule.eq_of_le_of_finrank_eq hsub (by rw [hfr1, hfr2, hB_eq_σ])⟩

/-- Subspace intersection consequence for two `PQ`-sets `S₁, S₂`: `(B₁ ∩ B₂).card = (S₁ ∩ S₂).card`
and every `v ∈ S₁ ∩ S₂` has `(linearSubst A (X v)).vars ⊆ B₁ ∩ B₂`. -/
private theorem inter_vars_of_span_eq {N : ℕ}
    {A : Matrix (Fin N) (Fin N) F} (hA : IsUnit A.det)
    {S₁ S₂ B₁ B₂ : Finset (Fin N)}
    (h1 : Submodule.span F
      (linearSubst A '' ((X : Fin N → MvPolynomial (Fin N) F) '' (S₁ : Set (Fin N)))) =
      Submodule.span F ((X : Fin N → MvPolynomial (Fin N) F) '' (B₁ : Set (Fin N))))
    (h2 : Submodule.span F
      (linearSubst A '' ((X : Fin N → MvPolynomial (Fin N) F) '' (S₂ : Set (Fin N)))) =
      Submodule.span F ((X : Fin N → MvPolynomial (Fin N) F) '' (B₂ : Set (Fin N)))) :
    (B₁ ∩ B₂).card = (S₁ ∩ S₂).card ∧
    ∀ v ∈ S₁ ∩ S₂, (linearSubst A (X v)).vars ⊆ B₁ ∩ B₂ := by
  classical
  have hinter_X : ∀ U V : Finset (Fin N),
      Submodule.span F ((X : Fin N → MvPolynomial (Fin N) F) '' (U : Set (Fin N))) ⊓
      Submodule.span F ((X : Fin N → MvPolynomial (Fin N) F) '' (V : Set (Fin N))) =
      Submodule.span F ((X : Fin N →
        MvPolynomial (Fin N) F) '' ((U ∩ V : Finset (Fin N)) : Set (Fin N))) := by
    intro U V
    ext p
    simp only [Submodule.mem_inf, mem_span_X_iff, Finset.subset_inter_iff]
    tauto
  have hmap_inf :
      Submodule.span F
        (linearSubst A '' ((X : Fin N → MvPolynomial (Fin N) F) '' (S₁ : Set (Fin N)))) ⊓
      Submodule.span F
        (linearSubst A '' ((X : Fin N → MvPolynomial (Fin N) F) '' (S₂ : Set (Fin N)))) =
      Submodule.span F
        (linearSubst A '' ((X : Fin N → MvPolynomial (Fin N) F) ''
          ((S₁ ∩ S₂ : Finset (Fin N)) : Set (Fin N)))) := by
    let fL : MvPolynomial (Fin N) F →ₗ[F] MvPolynomial (Fin N) F := (linearSubst A).toLinearMap
    have hfinj : Function.Injective fL := linearSubst_injective hA
    have hrew : ∀ U : Finset (Fin N),
        Submodule.span F
          (linearSubst A '' ((X : Fin N → MvPolynomial (Fin N) F) '' (U : Set (Fin N)))) =
        Submodule.map fL
          (Submodule.span F ((X : Fin N → MvPolynomial (Fin N) F) '' (U : Set (Fin N)))) := fun U =>
      (Submodule.map_span fL _).symm
    rw [hrew S₁, hrew S₂, hrew (S₁ ∩ S₂), ← Submodule.map_inf _ hfinj, hinter_X]
  have heq_sub :
      Submodule.span F
        (linearSubst A '' ((X : Fin N → MvPolynomial (Fin N) F) ''
          ((S₁ ∩ S₂ : Finset (Fin N)) : Set (Fin N)))) =
      Submodule.span F ((X : Fin N → MvPolynomial (Fin N) F) ''
        ((B₁ ∩ B₂ : Finset (Fin N)) : Set (Fin N))) := by
    rw [← hmap_inf, h1, h2, hinter_X]
  have hli_all := linearIndependent_linearSubst_X hA
  have hliI : LinearIndependent F (fun v : (S₁ ∩ S₂ : Finset (Fin N)) => linearSubst A (X v.1)) :=
    hli_all.comp Subtype.val Subtype.val_injective
  have hrangeI : Set.range (fun v : (S₁ ∩ S₂ : Finset (Fin N)) => linearSubst A (X v.1)) =
      linearSubst A '' ((X : Fin N → MvPolynomial (Fin N) F) ''
        ((S₁ ∩ S₂ : Finset (Fin N)) : Set (Fin N))) := by
    ext p; simp
  have hcard : (B₁ ∩ B₂).card = (S₁ ∩ S₂).card := by
    rw [← finrank_span_X (F := F) (B₁ ∩ B₂), ← heq_sub, ← hrangeI, finrank_span_eq_card hliI,
      Fintype.card_coe]
  refine ⟨hcard, fun v hv => ?_⟩
  have hmem : linearSubst A (X v) ∈
      Submodule.span F ((X : Fin N → MvPolynomial (Fin N) F) ''
        ((B₁ ∩ B₂ : Finset (Fin N)) : Set (Fin N))) := by
    rw [← heq_sub]
    exact Submodule.subset_span ⟨X v, ⟨v, hv, rfl⟩, rfl⟩
  exact (mem_span_X_iff.1 hmem).2

private theorem finset_to_rangeKSubsets {k hi : ℕ} {T : Finset ℕ}
    (hcard : T.card = k) (hbd : ∀ x ∈ T, x < hi) :
    T.sort (· ≤ ·) ∈ rangeKSubsets k 0 hi ∧
    ∀ x, x ∈ T.sort (· ≤ ·) ↔ x ∈ T := by
  have hmem : ∀ x, x ∈ T.sort (· ≤ ·) ↔ x ∈ T := fun x => Finset.mem_sort (· ≤ ·)
  have hlen : (T.sort (· ≤ ·)).length = k := by rw [Finset.length_sort, hcard]
  have hnd : (T.sort (· ≤ ·)).Nodup := Finset.sort_nodup T (· ≤ ·)
  have hle : (T.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort T (· ≤ ·)
  have hlt : (T.sort (· ≤ ·)).Pairwise (· < ·) :=
    (hle.and hnd).imp fun h => lt_of_le_of_ne h.1 h.2
  exact ⟨mem_rangeKSubsets_iff.2 ⟨hlen, hlt, fun x hx => ⟨Nat.zero_le _, hbd x ((hmem x).1 hx)⟩⟩,
    hmem⟩

/-- **Lemma 5.1 (`ETCSP.tex:71-73`, `P1Sep`)**: if
`polySupport (linearSubst A (etSupPoly ...)) ≤ σ`, then for every `v ∈ x ⊔ z`,
`linearSubst A (X v)` is a nonzero scalar multiple of a single variable. -/
theorem etSup_P1Sep {σ : ℕ} (hσ : 5 ≤ σ)
    (hchar : ringChar F = 0 ∨ σ + 1 < ringChar F)
    {ψ : Norm3CNF} (hψ : ψ.WellFormed (σ + 4))
    {A : Matrix (Fin (2 * ψ.numVars + (σ - 5))) (Fin (2 * ψ.numVars + (σ - 5))) F}
    (hA : IsUnit A.det)
    (hle : polySupport (linearSubst A (etSupPoly (ringChar F) σ ψ hψ.2.2.1)) ≤ σ) :
    ∀ j : Fin (ψ.numVars + (σ - 5)),
      ∃ (w : Fin (2 * ψ.numVars + (σ - 5))) (c : F),
        c ≠ 0 ∧ linearSubst A (X (etSupXZ ψ.numVars σ j)) = C c * X w := by
  classical
  let p := ringChar F
  let n := ψ.numVars
  let N := 2 * n + (σ - 5)
  have hclauses := hψ.2.2.1
  have hsup := etSupPoly_linearSubst_support_eq (F := F) hσ hchar hclauses A
  rw [hsup] at hle
  have hpq_le : ∀ S ∈ etSupPQSets n σ,
      let SF := listToFinsetFin N S
      let B := SF.biUnion fun v => (linearSubst A (X v)).vars
      B.card = σ ∧
      Submodule.span F (linearSubst A '' ((X : Fin N →
        MvPolynomial (Fin N) F) '' (SF : Set (Fin N)))) =
        Submodule.span F ((X : Fin N → MvPolynomial (Fin N) F) '' (B : Set (Fin N))) := by
    intro S hS
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.1 hS
    have hprop := etSupPQSets_prop (List.getElem_mem ht)
    have htle : polySupport (linearSubst A (etSupPQTerm (R := F) n σ
        ((etSupPQSets n σ)[t]'ht) (etSupDeg p σ t))) ≤ σ := by
      have h1 := Finset.le_sup
        (f := fun k : Fin (etSupPQSets n σ).length =>
          polySupport (linearSubst A (etSupPQTerm (R := F) n σ
            ((etSupPQSets n σ)[k.1]'k.2) (etSupDeg p σ k.1))))
        (Finset.mem_univ (⟨t, ht⟩ : Fin (etSupPQSets n σ).length))
      exact h1.trans (le_trans (le_max_left _ _) hle)
    rw [etSupPQTerm_eq] at htle
    exact span_linearSubst_eq_span_vars_of_polySupport_le hA
      (by rw [card_listToFinsetFin hprop.2.1 hprop.2.2, hprop.1])
      (etSupDeg_ge hchar t) (etSupDeg_claim22 hchar t) htle
  intro j
  let U : Finset ℕ := (Finset.range (n + (σ - 5))).erase j.1
  have hU_card : 2 * (σ - 1) ≤ U.card := by
    have hj_mem : j.1 ∈ Finset.range (n + (σ - 5)) := Finset.mem_range.2 j.2
    rw [Finset.card_erase_of_mem hj_mem, Finset.card_range]
    have := hψ.1; omega
  obtain ⟨T₁, hT₁U, hT₁card⟩ :=
    Finset.exists_subset_card_eq (le_trans (by omega : σ - 1 ≤ 2 * (σ - 1)) hU_card)
  have hU1_card : σ - 1 ≤ (U \ T₁).card := by
    rw [Finset.card_sdiff_of_subset hT₁U, hT₁card]; omega
  obtain ⟨T₂, hT₂U, hT₂card⟩ := Finset.exists_subset_card_eq hU1_card
  let P₁ : Finset ℕ := insert j.1 T₁
  let P₂ : Finset ℕ := insert j.1 T₂
  have hj1 : j.1 ∉ T₁ := fun h => (Finset.mem_erase.1 (hT₁U h)).1 rfl
  have hj2 : j.1 ∉ T₂ := fun h => (Finset.mem_erase.1 ((Finset.mem_sdiff.1 (hT₂U h)).1)).1 rfl
  have hP1_card : P₁.card = σ := by rw [Finset.card_insert_of_notMem hj1, hT₁card]; omega
  have hP2_card : P₂.card = σ := by rw [Finset.card_insert_of_notMem hj2, hT₂card]; omega
  have hP1_bd : ∀ x ∈ P₁, x < n + (σ - 5) := fun x hx => by
    rcases Finset.mem_insert.1 hx with rfl | hx1
    · exact j.2
    · exact Finset.mem_range.1 (Finset.mem_erase.1 (hT₁U hx1)).2
  have hP2_bd : ∀ x ∈ P₂, x < n + (σ - 5) := fun x hx => by
    rcases Finset.mem_insert.1 hx with rfl | hx2
    · exact j.2
    · exact Finset.mem_range.1 (Finset.mem_erase.1 (Finset.mem_sdiff.1 (hT₂U hx2)).1).2
  have hL1 := finset_to_rangeKSubsets hP1_card hP1_bd
  have hL2 := finset_to_rangeKSubsets hP2_card hP2_bd
  let S₁ : List ℕ := (P₁.sort (· ≤ ·)).map (etSupXZVal n)
  let S₂ : List ℕ := (P₂.sort (· ≤ ·)).map (etSupXZVal n)
  have hS1_mem : S₁ ∈ etSupPQSets n σ :=
    List.mem_append_left _ (List.mem_map.2 ⟨_, hL1.1, rfl⟩)
  have hS2_mem : S₂ ∈ etSupPQSets n σ :=
    List.mem_append_left _ (List.mem_map.2 ⟨_, hL2.1, rfl⟩)
  have hSF_inter : listToFinsetFin N S₁ ∩ listToFinsetFin N S₂ = {etSupXZ n σ j} := by
    ext v
    simp only [Finset.mem_inter, mem_listToFinsetFin_iff, Finset.mem_singleton, S₁, S₂,
      List.mem_map, hL1.2, hL2.2]
    constructor
    · rintro ⟨⟨a, ha, hav⟩, ⟨b, hb, hbv⟩⟩
      have hab : a = b := (etSupXZVal_strictMono n).injective (hav.trans hbv.symm)
      subst hab
      rcases Finset.mem_insert.1 ha with rfl | ha1
      · exact Fin.ext hav.symm
      · rcases Finset.mem_insert.1 hb with rfl | ha2
        · exact Fin.ext hav.symm
        · exact absurd ha1 (Finset.mem_sdiff.1 (hT₂U ha2)).2
    · rintro rfl
      exact ⟨⟨j.1, Finset.mem_insert_self _ _, rfl⟩, ⟨j.1, Finset.mem_insert_self _ _, rfl⟩⟩
  have hsp1 := (hpq_le S₁ hS1_mem).2
  have hsp2 := (hpq_le S₂ hS2_mem).2
  have hinter := inter_vars_of_span_eq hA hsp1 hsp2
  rw [hSF_inter, Finset.card_singleton] at hinter
  have hvars_le1 : (linearSubst A (X (etSupXZ n σ j))).vars.card ≤ 1 := by
    have hsub := hinter.2 (etSupXZ n σ j) (Finset.mem_singleton_self _)
    exact (Finset.card_le_card hsub).trans hinter.1.le
  have hlin := isLinearForm_linearSubst_X A (etSupXZ n σ j)
  have hne := (linearIndependent_linearSubst_X hA).ne_zero (etSupXZ n σ j)
  have hsp1_eq : polySparsity (linearSubst A (X (etSupXZ n σ j))) = 1 := by
    rw [hlin.polySparsity_eq_card_vars]
    have hpos : 1 ≤ (linearSubst A (X (etSupXZ n σ j))).vars.card := by
      rw [← hlin.polySparsity_eq_card_vars, polySparsity_eq_card_support]
      exact Finset.card_pos.2 (MvPolynomial.support_nonempty.2 hne)
    omega
  exact hlin.eq_C_mul_X_of_polySparsity_eq_one hsp1_eq

/-- **Lemma 5.2 (`ETCSP.tex:74-76`, `P2Sep`)**: for any `σ ≥ 5` (both even and odd) and any
`A ∈ GL(N, F)` with `polySupport (linearSubst A (etSupPoly ...)) ≤ σ`, there exist pairwise
disjoint injections `vx, vy, vz` and scalars `α, β, γ, δ` (`α i ≠ 0`, `β i ≠ 0`, `δ t ≠ 0`)
such that `A(x_i) = α_i X_{vx_i}`, `A(z_t) = δ_t X_{vz_t}`, and
`A(y_i) = β_i X_{vy_i} + γ_i X_{vx_i}`. -/
theorem etSup_P2Sep {σ : ℕ} (hσ : 5 ≤ σ)
    (hchar : ringChar F = 0 ∨ σ + 1 < ringChar F)
    {ψ : Norm3CNF} (hψ : ψ.WellFormed (σ + 4))
    {A : Matrix (Fin (2 * ψ.numVars + (σ - 5))) (Fin (2 * ψ.numVars + (σ - 5))) F}
    (hA : IsUnit A.det)
    (hle : polySupport (linearSubst A (etSupPoly (ringChar F) σ ψ hψ.2.2.1)) ≤ σ) :
    ∃ (vx vy : Fin ψ.numVars → Fin (2 * ψ.numVars + (σ - 5)))
      (vz : Fin (σ - 5) → Fin (2 * ψ.numVars + (σ - 5)))
      (α β γ : Fin ψ.numVars → F) (δ : Fin (σ - 5) → F),
      Function.Injective vx ∧ Function.Injective vy ∧ Function.Injective vz ∧
      (∀ i j, vy i ≠ vx j) ∧ (∀ i t, vx i ≠ vz t) ∧ (∀ i t, vy i ≠ vz t) ∧
      (∀ i, α i ≠ 0) ∧ (∀ i, β i ≠ 0) ∧ (∀ t, δ t ≠ 0) ∧
      (∀ i, linearSubst A (X (etSupIdxX ψ.numVars σ i)) = C (α i) * X (vx i)) ∧
      (∀ i, linearSubst A (X (etSupIdxY ψ.numVars σ i)) = C (β i) * X (vy i) + C (γ i) * X (vx i)) ∧
      (∀ t, linearSubst A (X (etSupIdxZ ψ.numVars σ t)) = C (δ t) * X (vz t)) := by
  classical
  let p := ringChar F
  let n := ψ.numVars
  let N := 2 * n + (σ - 5)
  have hP1 := etSup_P1Sep hσ hchar hψ hA hle
  let exX := fun i : Fin n => hP1 ⟨i.1, by omega⟩
  let vx : Fin n → Fin N := fun i => Classical.choose (exX i)
  let α : Fin n → F := fun i => Classical.choose (Classical.choose_spec (exX i))
  have hα : ∀ i, α i ≠ 0 := fun i => (Classical.choose_spec (Classical.choose_spec (exX i))).1
  have hAx : ∀ i, linearSubst A (X (etSupIdxX n σ i)) = C (α i) * X (vx i) := fun i => by
    have hidx : etSupXZ n σ ⟨i.1, by omega⟩ = etSupIdxX n σ i := by
      apply Fin.ext; simp [etSupXZ_val, etSupXZVal_eq, etSupIdxX_val, i.2]
    rw [← hidx]
    exact (Classical.choose_spec (Classical.choose_spec (exX i))).2
  let exZ := fun t : Fin (σ - 5) => hP1 ⟨n + t.1, by omega⟩
  let vz : Fin (σ - 5) → Fin N := fun t => Classical.choose (exZ t)
  let δ : Fin (σ - 5) → F := fun t => Classical.choose (Classical.choose_spec (exZ t))
  have hδ : ∀ t, δ t ≠ 0 := fun t => (Classical.choose_spec (Classical.choose_spec (exZ t))).1
  have hAz : ∀ t, linearSubst A (X (etSupIdxZ n σ t)) = C (δ t) * X (vz t) := fun t => by
    have hidx : etSupXZ n σ ⟨n + t.1, by omega⟩ = etSupIdxZ n σ t := by
      apply Fin.ext; simp [etSupXZ_val, etSupXZVal_eq, etSupIdxZ_val]
    rw [← hidx]
    exact (Classical.choose_spec (Classical.choose_spec (exZ t))).2
  have hclauses := hψ.2.2.1
  have hsup := etSupPoly_linearSubst_support_eq (F := F) hσ hchar hclauses A
  rw [hsup] at hle
  have hpq_le : ∀ S ∈ etSupPQSets n σ,
      let SF := listToFinsetFin N S
      let B := SF.biUnion fun v => (linearSubst A (X v)).vars
      B.card = σ ∧
      Submodule.span F (linearSubst A '' ((X : Fin N →
        MvPolynomial (Fin N) F) '' (SF : Set (Fin N)))) =
        Submodule.span F ((X : Fin N → MvPolynomial (Fin N) F) '' (B : Set (Fin N))) := by
    intro S hS
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.1 hS
    have hprop := etSupPQSets_prop (List.getElem_mem ht)
    have htle : polySupport (linearSubst A (etSupPQTerm (R := F) n σ
        ((etSupPQSets n σ)[t]'ht) (etSupDeg p σ t))) ≤ σ := by
      have h1 := Finset.le_sup
        (f := fun k : Fin (etSupPQSets n σ).length =>
          polySupport (linearSubst A (etSupPQTerm (R := F) n σ
            ((etSupPQSets n σ)[k.1]'k.2) (etSupDeg p σ k.1))))
        (Finset.mem_univ (⟨t, ht⟩ : Fin (etSupPQSets n σ).length))
      exact h1.trans (le_trans (le_max_left _ _) hle)
    rw [etSupPQTerm_eq] at htle
    exact span_linearSubst_eq_span_vars_of_polySupport_le hA
      (by rw [card_listToFinsetFin hprop.2.1 hprop.2.2, hprop.1])
      (etSupDeg_ge hchar t) (etSupDeg_claim22 hchar t) htle
  have hQ_pair : ∀ i : Fin n,
      ∃ (w : Fin N) (β γ : F), β ≠ 0 ∧ w ≠ vx i ∧
        linearSubst A (X (etSupIdxY n σ i)) = C β * X w + C γ * X (vx i) := by
    intro i
    have hexS : ∃ S₁ ∈ etSupQSets n σ, ∃ S₂ ∈ etSupQSets n σ,
        listToFinsetFin N S₁ ∩ listToFinsetFin N S₂ = {etSupIdxY n σ i, etSupIdxX n σ i} := by
      let U : Finset ℕ := (Finset.range n).erase i.1
      have hU_card : n - 1 = U.card := by
        rw [Finset.card_erase_of_mem (Finset.mem_range.2 i.2), Finset.card_range]
      have hn_ge : σ + 4 ≤ n := hψ.1
      by_cases hev : σ % 2 = 0
      · let h := σ / 2
        obtain ⟨T₁, hT₁U, hT₁card⟩ := Finset.exists_subset_card_eq (by omega : h - 1 ≤ U.card)
        have hU1 : h - 1 ≤ (U \ T₁).card := by
          rw [Finset.card_sdiff_of_subset hT₁U, hT₁card]; omega
        obtain ⟨T₂, hT₂U, hT₂card⟩ := Finset.exists_subset_card_eq hU1
        let Q₁ := insert i.1 T₁
        let Q₂ := insert i.1 T₂
        have hi1 : i.1 ∉ T₁ := fun hm => (Finset.mem_erase.1 (hT₁U hm)).1 rfl
        have hi2 : i.1 ∉ T₂ := fun hm => (Finset.mem_erase.1 (Finset.mem_sdiff.1 (hT₂U hm)).1).1 rfl
        have hQ1c : Q₁.card = h := by rw [Finset.card_insert_of_notMem hi1, hT₁card]; omega
        have hQ2c : Q₂.card = h := by rw [Finset.card_insert_of_notMem hi2, hT₂card]; omega
        have hQ1b : ∀ x ∈ Q₁, x < n := fun x hx => by
          rcases Finset.mem_insert.1 hx with rfl | hx1
          · exact i.2
          · exact Finset.mem_range.1 (Finset.mem_erase.1 (hT₁U hx1)).2
        have hQ2b : ∀ x ∈ Q₂, x < n := fun x hx => by
          rcases Finset.mem_insert.1 hx with rfl | hx2
          · exact i.2
          · exact Finset.mem_range.1 (Finset.mem_erase.1 (Finset.mem_sdiff.1 (hT₂U hx2)).1).2
        have hL1 := finset_to_rangeKSubsets hQ1c hQ1b
        have hL2 := finset_to_rangeKSubsets hQ2c hQ2b
        let S₁ := (Q₁.sort (· ≤ ·)).flatMap fun a => [2 * a, 2 * a + 1]
        let S₂ := (Q₂.sort (· ≤ ·)).flatMap fun a => [2 * a, 2 * a + 1]
        refine ⟨S₁, ?_, S₂, ?_, ?_⟩
        · rw [etSupQSets_eq]; simp only [hev, ↓reduceIte]
          exact List.mem_map.2 ⟨_, hL1.1, rfl⟩
        · rw [etSupQSets_eq]; simp only [hev, ↓reduceIte]
          exact List.mem_map.2 ⟨_, hL2.1, rfl⟩
        · ext v
          simp only [Finset.mem_inter, mem_listToFinsetFin_iff, Finset.mem_insert,
            Finset.mem_singleton, S₁, S₂, List.mem_flatMap, hL1.2, hL2.2, List.mem_cons,
            List.not_mem_nil, or_false]
          constructor
          · rintro ⟨⟨a, ha, hva⟩, ⟨b, hb, hvb⟩⟩
            have hab : a = b := by rcases hva with h | h <;> rcases hvb with h' | h' <;> omega
            subst hab
            have hai : a = i.1 := by
              rcases Finset.mem_insert.1 ha with rfl | ha1
              · rfl
              · rcases Finset.mem_insert.1 hb with rfl | ha2
                · rfl
                · exact absurd ha1 (Finset.mem_sdiff.1 (hT₂U ha2)).2
            subst hai
            rcases hva with h | h
            · left; exact Fin.ext h
            · right; exact Fin.ext h
          · rintro (rfl | rfl)
            · exact ⟨⟨i.1, Finset.mem_insert_self _ _, Or.inl rfl⟩,
                ⟨i.1, Finset.mem_insert_self _ _, Or.inl rfl⟩⟩
            · exact ⟨⟨i.1, Finset.mem_insert_self _ _, Or.inr rfl⟩,
                ⟨i.1, Finset.mem_insert_self _ _, Or.inr rfl⟩⟩
      · let h := σ / 2
        obtain ⟨T₁, hT₁U, hT₁card⟩ := Finset.exists_subset_card_eq (by omega : h ≤ U.card)
        have hU1 : h ≤ (U \ T₁).card := by
          rw [Finset.card_sdiff_of_subset hT₁U, hT₁card]; omega
        obtain ⟨T₂, hT₂U, hT₂card⟩ := Finset.exists_subset_card_eq hU1
        have hT₁_ne : T₁.Nonempty := Finset.card_pos.1 (by omega)
        have hT₂_ne : T₂.Nonempty := Finset.card_pos.1 (by omega)
        obtain ⟨r₁, hr₁⟩ := hT₁_ne
        obtain ⟨r₂, hr₂⟩ := hT₂_ne
        let Q₁ := insert i.1 T₁
        let Q₂ := insert i.1 T₂
        have hi1 : i.1 ∉ T₁ := fun hm => (Finset.mem_erase.1 (hT₁U hm)).1 rfl
        have hi2 : i.1 ∉ T₂ := fun hm => (Finset.mem_erase.1 (Finset.mem_sdiff.1 (hT₂U hm)).1).1 rfl
        have hr1_ne : i.1 ≠ r₁ := fun heq => hi1 (heq ▸ hr₁)
        have hr2_ne : i.1 ≠ r₂ := fun heq => hi2 (heq ▸ hr₂)
        have hQ1c : Q₁.card = h + 1 := by rw [Finset.card_insert_of_notMem hi1, hT₁card]
        have hQ2c : Q₂.card = h + 1 := by rw [Finset.card_insert_of_notMem hi2, hT₂card]
        have hQ1b : ∀ x ∈ Q₁, x < n := fun x hx => by
          rcases Finset.mem_insert.1 hx with rfl | hx1
          · exact i.2
          · exact Finset.mem_range.1 (Finset.mem_erase.1 (hT₁U hx1)).2
        have hQ2b : ∀ x ∈ Q₂, x < n := fun x hx => by
          rcases Finset.mem_insert.1 hx with rfl | hx2
          · exact i.2
          · exact Finset.mem_range.1 (Finset.mem_erase.1 (Finset.mem_sdiff.1 (hT₂U hx2)).1).2
        have hL1 := finset_to_rangeKSubsets hQ1c hQ1b
        have hL2 := finset_to_rangeKSubsets hQ2c hQ2b
        let S₁ := (Q₁.sort (· ≤ ·)).flatMap fun a => if a =
          r₁ then [2 * a + 1] else [2 * a, 2 * a + 1]
        let S₂ := (Q₂.sort (· ≤ ·)).flatMap fun a => if a =
          r₂ then [2 * a + 1] else [2 * a, 2 * a + 1]
        refine ⟨S₁, ?_, S₂, ?_, ?_⟩
        · rw [etSupQSets_eq]; simp only [hev, ↓reduceIte]
          exact List.mem_flatMap.2 ⟨_, hL1.1, List.mem_map.2
            ⟨r₁, (hL1.2 r₁).2 (Finset.mem_insert_of_mem hr₁), rfl⟩⟩
        · rw [etSupQSets_eq]; simp only [hev, ↓reduceIte]
          exact List.mem_flatMap.2 ⟨_, hL2.1, List.mem_map.2
            ⟨r₂, (hL2.2 r₂).2 (Finset.mem_insert_of_mem hr₂), rfl⟩⟩
        · ext v
          simp only [Finset.mem_inter, mem_listToFinsetFin_iff, Finset.mem_insert,
            Finset.mem_singleton, S₁, S₂, List.mem_flatMap, hL1.2, hL2.2]
          constructor
          · rintro ⟨⟨a, ha, hva⟩, ⟨b, hb, hvb⟩⟩
            have hva' : v.1 = 2 * a ∨ v.1 = 2 * a + 1 := by
              split_ifs at hva <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hva
              · exact Or.inr hva
              · exact hva
            have hvb' : v.1 = 2 * b ∨ v.1 = 2 * b + 1 := by
              split_ifs at hvb <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hvb
              · exact Or.inr hvb
              · exact hvb
            have hab : a = b := by rcases hva' with h | h <;> rcases hvb' with h' | h' <;> omega
            subst hab
            have hai : a = i.1 := by
              rcases Finset.mem_insert.1 ha with rfl | ha1
              · rfl
              · rcases Finset.mem_insert.1 hb with rfl | ha2
                · rfl
                · exact absurd ha1 (Finset.mem_sdiff.1 (hT₂U ha2)).2
            subst hai
            rcases hva' with h | h
            · left; exact Fin.ext h
            · right; exact Fin.ext h
          · rintro (rfl | rfl)
            · exact ⟨⟨i.1, Finset.mem_insert_self _ _, by simp [hr1_ne, etSupIdxY_val]⟩,
                ⟨i.1, Finset.mem_insert_self _ _, by simp [hr2_ne, etSupIdxY_val]⟩⟩
            · exact ⟨⟨i.1, Finset.mem_insert_self _ _, by simp [hr1_ne, etSupIdxX_val]⟩,
                ⟨i.1, Finset.mem_insert_self _ _, by simp [hr2_ne, etSupIdxX_val]⟩⟩
    obtain ⟨S₁, hS1, S₂, hS2, hinterS⟩ := hexS
    have hsp1 := (hpq_le S₁ (List.mem_append_right _ hS1)).2
    have hsp2 := (hpq_le S₂ (List.mem_append_right _ hS2)).2
    have hinter := inter_vars_of_span_eq hA hsp1 hsp2
    rw [hinterS, Finset.card_pair (etSupIdxY_ne_X n σ i i)] at hinter
    let B := (listToFinsetFin N S₁).biUnion (fun v => (linearSubst A (X v)).vars) ∩
      (listToFinsetFin N S₂).biUnion (fun v => (linearSubst A (X v)).vars)
    have hB_card : B.card = 2 := hinter.1
    have hvx_inB : vx i ∈ B := by
      have hsub := hinter.2 (etSupIdxX n σ i) (by simp)
      have hvx_mem : vx i ∈ (linearSubst A (X (etSupIdxX n σ i))).vars := by
        rw [hAx i]
        exact (MvPolynomial.mem_vars_iff_mem_support (vx i)).2
          ⟨Finsupp.single (vx i) 1, by
            rw [MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.mem_support_iff,
              MvPolynomial.coeff_monomial]; simp [hα i], by simp⟩
      exact hsub hvx_mem
    have hBe_card : (B.erase (vx i)).card = 1 := by
      rw [Finset.card_erase_of_mem hvx_inB, hB_card]
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.1 hBe_card
    have hw_mem : w ∈ B.erase (vx i) := by rw [hw_eq]; simp
    have hw_ne : w ≠ vx i := (Finset.mem_erase.1 hw_mem).1
    have hB_pair : B = {w, vx i} := by
      rw [← Finset.insert_erase hvx_inB, hw_eq, Finset.pair_comm]
    have hAy_vars : (linearSubst A (X (etSupIdxY n σ i))).vars ⊆ {w, vx i} :=
      hB_pair ▸ hinter.2 (etSupIdxY n σ i) (by simp)
    have hAy_lin := isLinearForm_linearSubst_X A (etSupIdxY n σ i)
    let β := (linearSubst A (X (etSupIdxY n σ i))).coeff (Finsupp.single w 1)
    let γ := (linearSubst A (X (etSupIdxY n σ i))).coeff (Finsupp.single (vx i) 1)
    have hAy_eq : linearSubst A (X (etSupIdxY n σ i)) = C β * X w + C γ * X (vx i) := by
      rw [hAy_lin.eq_sum_vars, Finset.sum_subset hAy_vars, Finset.sum_pair hw_ne]
      intro v _ hnv
      have h0 : (linearSubst A (X (etSupIdxY n σ i))).coeff (Finsupp.single v 1) = 0 := by
        by_contra hne0
        exact hnv ((MvPolynomial.mem_vars_iff_mem_support v).2
          ⟨Finsupp.single v 1, MvPolynomial.mem_support_iff.2 hne0, by simp⟩)
      simp [h0]
    have hβ_ne : β ≠ 0 := by
      intro hβ0
      have hdep : (α i) • linearSubst A (X (etSupIdxY n σ i)) +
          (-γ) • linearSubst A (X (etSupIdxX n σ i)) = 0 := by
        rw [hAy_eq, hβ0, map_zero, zero_mul, zero_add, hAx i, smul_eq_C_mul, smul_eq_C_mul,
          map_neg]; ring
      have hli := linearIndependent_linearSubst_X hA
      have hzero := (Fintype.linearIndependent_iff.1 hli)
        (fun k => if k = etSupIdxY n σ i then α i else if k = etSupIdxX n σ i then -γ else 0)
        (by
          rw [← Finset.sum_subset
            (Finset.subset_univ ({etSupIdxY n σ i, etSupIdxX n σ i} : Finset _))]
          · rw [Finset.sum_pair (etSupIdxY_ne_X n σ i i)]
            simpa [etSupIdxY_ne_X, (etSupIdxY_ne_X n σ i i).symm] using hdep
          · intro k _ hk; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            simp [hk.1, hk.2]) (etSupIdxY n σ i)
      simp [hα i] at hzero
    exact ⟨w, β, γ, hβ_ne, hw_ne, hAy_eq⟩
  let vy : Fin n → Fin N := fun i => Classical.choose (hQ_pair i)
  let β : Fin n → F := fun i => Classical.choose (Classical.choose_spec (hQ_pair i))
  let γ : Fin n → F := fun i =>
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hQ_pair i)))
  have hβ : ∀ i, β i ≠ 0 := fun i =>
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hQ_pair i)))).1
  have hAy : ∀ i, linearSubst A (X (etSupIdxY n σ i)) = C (β i) * X (vy i) + C (γ i) * X (vx i) :=
    fun i => (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hQ_pair i)))).2.2
  let g : Fin N → Fin N := fun r =>
    if hlt : r.1 < 2 * n then
      if r.1 % 2 = 0 then vy ⟨r.1 / 2, by omega⟩ else vx ⟨r.1 / 2, by omega⟩
    else vz ⟨r.1 - 2 * n, by omega⟩
  have hg_x : ∀ i : Fin n, g (etSupIdxX n σ i) = vx i := fun i => by
    have hlt : (etSupIdxX n σ i).1 < 2 * n := by rw [etSupIdxX_val]; omega
    have hodd : (etSupIdxX n σ i).1 % 2 ≠ 0 := by rw [etSupIdxX_val]; omega
    simp only [g, hlt, ↓reduceDIte, hodd, ↓reduceIte]
    congr 1; apply Fin.ext; dsimp only; rw [etSupIdxX_val]; omega
  have hg_y : ∀ i : Fin n, g (etSupIdxY n σ i) = vy i := fun i => by
    have hlt : (etSupIdxY n σ i).1 < 2 * n := by rw [etSupIdxY_val]; omega
    have hev : (etSupIdxY n σ i).1 % 2 = 0 := by rw [etSupIdxY_val]; omega
    simp only [g, hlt, ↓reduceDIte, hev, ↓reduceIte]
    congr 1; apply Fin.ext; dsimp only; rw [etSupIdxY_val]; omega
  have hg_z : ∀ t : Fin (σ - 5), g (etSupIdxZ n σ t) = vz t := fun t => by
    have hge : ¬ ((etSupIdxZ n σ t).1 < 2 * n) := by rw [etSupIdxZ_val]; omega
    simp only [g, hge, ↓reduceDIte]
    congr 1; apply Fin.ext; dsimp only; rw [etSupIdxZ_val]; omega
  have hginj : Function.Injective g := by
    refine injective_of_linearSubst_span hA g fun r => ?_
    by_cases hlt : r.1 < 2 * n
    · by_cases hev : r.1 % 2 = 0
      · let i : Fin n := ⟨r.1 / 2, by omega⟩
        have hr : r = etSupIdxY n σ i := Fin.ext (by rw [etSupIdxY_val]; dsimp only [i]; omega)
        rw [hr, hAy i, ← smul_eq_C_mul, ← smul_eq_C_mul]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨etSupIdxY n σ i, congrArg X (hg_y i)⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨etSupIdxX n σ i, congrArg X (hg_x i)⟩))
      · let i : Fin n := ⟨r.1 / 2, by omega⟩
        have hr : r = etSupIdxX n σ i := Fin.ext (by rw [etSupIdxX_val]; dsimp only [i]; omega)
        rw [hr, hAx i, ← smul_eq_C_mul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨etSupIdxX n σ i, congrArg X (hg_x i)⟩)
    · let t : Fin (σ - 5) := ⟨r.1 - 2 * n, by omega⟩
      have hr : r = etSupIdxZ n σ t := Fin.ext (by rw [etSupIdxZ_val]; dsimp only [t]; omega)
      rw [hr, hAz t, ← smul_eq_C_mul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨etSupIdxZ n σ t, congrArg X (hg_z t)⟩)
  refine ⟨vx, vy, vz, α, β, γ, δ,
    fun i j h => etSupIdxX_injective n σ (hginj (by rw [hg_x, hg_x, h])),
    fun i j h => etSupIdxY_injective n σ (hginj (by rw [hg_y, hg_y, h])),
    fun t₁ t₂ h => etSupIdxZ_injective n σ (hginj (by rw [hg_z, hg_z, h])),
    fun i j h => etSupIdxY_ne_X n σ i j (hginj (by rw [hg_y, hg_x, h])),
    fun i t h => etSupIdxX_ne_Z n σ i t (hginj (by rw [hg_x, hg_z, h])),
    fun i t h => etSupIdxY_ne_Z n σ i t (hginj (by rw [hg_y, hg_z, h])),
    hα, hβ, hδ, hAx, hAy, hAz⟩

/-- **Proposition 5.2 (`ETCSP.tex:77-84`)**: if `σ ≥ 5`, `ringChar F = 0 ∨ σ + 1 < ringChar F`,
`ψ` is well-formed (`n ≥ σ + 4`), and `polySupport (linearSubst A (etSupPoly ...)) ≤ σ` for some
`A ∈ GL(N, F)`, then `ψ` is satisfiable. -/
theorem etSup_bwd_satisfiable {σ : ℕ} (hσ : 5 ≤ σ)
    (hchar : ringChar F = 0 ∨ σ + 1 < ringChar F)
    {ψ : Norm3CNF} (hψ : ψ.WellFormed (σ + 4))
    {A : Matrix (Fin (2 * ψ.numVars + (σ - 5))) (Fin (2 * ψ.numVars + (σ - 5))) F}
    (hA : IsUnit A.det)
    (hle : polySupport (linearSubst A (etSupPoly (ringChar F) σ ψ hψ.2.2.1)) ≤ σ) :
    ψ.Satisfiable := by
  classical
  have hchar2 : (2 : F) ≠ 0 := by
    intro h2
    have hdvd : ringChar F ∣ 2 := (ringChar.spec F 2).1 (by simpa using h2)
    rcases hchar with h0 | hgt
    · rw [h0] at hdvd; norm_num at hdvd
    · have := Nat.le_of_dvd (by decide) hdvd; omega
  have hchar3 : (3 : F) ≠ 0 := by
    intro h3
    have hdvd : ringChar F ∣ 3 := (ringChar.spec F 3).1 (by simpa using h3)
    rcases hchar with h0 | hgt
    · rw [h0] at hdvd; norm_num at hdvd
    · have := Nat.le_of_dvd (by decide) hdvd; omega
  obtain ⟨vx, vy, vz, α, β, γ, δ, hvx_inj, hvy_inj, hvz_inj, hvxy, hvx_z, hvy_z,
    hα, hβ, hδ, hAx, hAy, hAz⟩ := etSup_P2Sep hσ hchar hψ hA hle
  have hclauses := hψ.2.2.1
  have hsup := etSupPoly_linearSubst_support_eq (F := F) hσ hchar hclauses A
  rw [hsup] at hle
  have hR_sum_le : polySupport (∑ k : Fin ψ.clauses.length,
      linearSubst A (etSupR (R := F) ψ.numVars σ (ψ.clauses[k.1]'k.2)
        (hclauses _ (List.getElem_mem k.2)))) ≤ σ :=
    (le_max_right _ _).trans hle
  have hR_disj : Set.PairwiseDisjoint
      ((Finset.univ : Finset (Fin ψ.clauses.length)) : Set (Fin ψ.clauses.length))
      (fun k : Fin ψ.clauses.length =>
        (linearSubst A (etSupR (R := F) ψ.numVars σ (ψ.clauses[k.1]'k.2)
          (hclauses _ (List.getElem_mem k.2)))).support) := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun]
    have hcl_ne : ψ.clauses[k₁.1]'k₁.2 ≠ ψ.clauses[k₂.1]'k₂.2 := fun heq =>
      hne (Fin.ext ((List.Nodup.getElem_inj_iff hψ.2.2.2.1).1 heq))
    exact etSupR_disjoint_support_of_structured hvx_inj hvy_inj hvxy hvx_z hvy_z hAx hAy hAz
      _ _ hcl_ne
  rw [polySupport_sum_of_pairwise_disjoint Finset.univ _ hR_disj] at hR_sum_le
  let u : Fin ψ.numVars → Bool := fun i => decide (γ i = 0)
  refine ⟨u, ?_⟩
  intro c hc
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hc
  by_contra hunsat
  have hwf := hclauses _ (List.getElem_mem hk)
  let j₁ : Fin ψ.numVars := ⟨(ψ.clauses[k]'hk).l1.1, lt_trans hwf.1 (lt_trans hwf.2.1 hwf.2.2)⟩
  let j₂ : Fin ψ.numVars := ⟨(ψ.clauses[k]'hk).l2.1, lt_trans hwf.2.1 hwf.2.2⟩
  let j₃ : Fin ψ.numVars := ⟨(ψ.clauses[k]'hk).l3.1, hwf.2.2⟩
  have hu1 : u j₁ = (ψ.clauses[k]'hk).l1.2 := by
    by_contra hne; exact hunsat (Or.inl ⟨j₁.2, hne⟩)
  have hu2 : u j₂ = (ψ.clauses[k]'hk).l2.2 := by
    by_contra hne; exact hunsat (Or.inr (Or.inl ⟨j₂.2, hne⟩))
  have hu3 : u j₃ = (ψ.clauses[k]'hk).l3.2 := by
    by_contra hne; exact hunsat (Or.inr (Or.inr ⟨j₃.2, hne⟩))
  have hne0 : ∀ (j : Fin ψ.numVars) (a : Bool), u j = a →
      (if a then γ j - α j else γ j) ≠ 0 := by
    intro j a hua
    cases a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact of_decide_eq_false (by simpa [u] using hua)
    · simp only [↓reduceIte]
      have hγ0 : γ j = 0 := of_decide_eq_true (by simpa [u] using hua)
      rw [hγ0, zero_sub]; exact neg_ne_zero.2 (hα j)
  have hRk_le : polySupport (linearSubst A (etSupR (R :=
    F) ψ.numVars σ (ψ.clauses[k]'hk) hwf)) ≤ σ :=
    (Finset.le_sup (f := fun l : Fin ψ.clauses.length =>
      polySupport (linearSubst A (etSupR (R := F) ψ.numVars σ (ψ.clauses[l.1]'l.2)
        (hclauses _ (List.getElem_mem l.2)))))
      (Finset.mem_univ (⟨k, hk⟩ : Fin ψ.clauses.length))).trans hR_sum_le
  have hRk_eq := polySupport_structured_etSupR (F := F) hvx_inj hvy_inj hvz_inj hvxy hvx_z hvy_z
    hβ hδ hAx hAy hAz hchar2 hchar3 hwf
  rw [hRk_eq] at hRk_le
  have h1 := hne0 j₁ _ hu1
  have h2 := hne0 j₂ _ hu2
  have h3 := hne0 j₃ _ hu3
  dsimp only [j₁, j₂, j₃] at h1 h2 h3
  simp only [h1, h2, h3, ↓reduceIte] at hRk_le
  omega

end ETSupportAnalysis

end Papers.arxiv_2410_12251
