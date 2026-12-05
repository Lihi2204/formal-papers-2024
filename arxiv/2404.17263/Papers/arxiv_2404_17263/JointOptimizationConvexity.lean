module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Elfiatoure, Mohammadali Mohammadi,
   Hien Quoc Ngo, Hyundong Shin, Michail Matthaiou, "Multiple-Target Detection in Cell-Free
   Massive MIMO-Assisted ISAC", arXiv:2404.17263 (v1), https://arxiv.org/abs/2404.17263.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_17263.JointOptimizationSCA
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Analysis.Convex.Mul
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# JAP-OPA Convexity of `(P3)` and Variable Dimension

Convexity of the feasible set `p3FeasibleSet` of the SCA subproblem `(P3)`, concavity (affinity)
of the penalized objective `p2PenaltyObj`, and the real scalar variable count `A_v = M + 2 M K + 1`.

## Main declarations

- `Papers.arxiv_2404_17263.p3FeasibleSet`,
  `Papers.arxiv_2404_17263.mem_p3FeasibleSet_iff`: ambient feasible set of `(P3)`.
- `Papers.arxiv_2404_17263.convex_p3FeasibleSet`: convexity of `p3FeasibleSet`.
- `Papers.arxiv_2404_17263.concaveOn_p2PenaltyObj`: concavity of `p2PenaltyObj`.
- `Papers.arxiv_2404_17263.finrank_p3Space`,
  `Papers.arxiv_2404_17263.finrank_p3Space_self`: real variable dimension `A_v = M + 2 M K + 1`.

## Source correspondence

- `Final.tex` (`arXiv:2404.17263v1`, Section IV-A):
  - Eq. `(53)`: `p3FeasibleSet`, `convex_p3FeasibleSet`,
    `concaveOn_p2PenaltyObj`.
  - Complexity paragraph (`L1272`): `finrank_p3Space`, `finrank_p3Space_self`.
-/

public section

namespace Papers.arxiv_2404_17263

open scoped BigOperators

/-! ### Section 4: Convexity of `(P3)` Feasible Set, Objective Concavity, and Dimension -/

/-- Feasible set of problem `(P3)` in the ambient real vector space
`(Fin M → ℝ) × (Fin M → Fin K → ℝ) × (Fin M → Fin L → ℝ) × ℝ`. -/
def p3FeasibleSet {M K L : ℕ} (d lam : ℝ) (S W : Fin M → Finset (Fin K)) (N : ℕ)
    (ρ : ℝ) (θ : Fin M → Fin L → ℝ) (β γ : Fin M → Fin K → ℝ)
    (ϱ : Fin M → Fin K → Fin K → ℝ) (κ : ℝ)
    (a₀ : Fin M → ℝ) (ηc₀ : Fin M → Fin K → ℝ) (ηs₀ : Fin M → Fin L → ℝ) (t₀ : ℝ) :
    Set ((Fin M → ℝ) × (Fin M → Fin K → ℝ) × (Fin M → Fin L → ℝ) × ℝ) :=
  {x | IsP3Feasible d lam S W N ρ θ β γ ϱ κ a₀ ηc₀ ηs₀ t₀ x.1 x.2.1 x.2.2.1 x.2.2.2}

lemma p3FeasibleSet_def {M K L : ℕ} (d lam : ℝ) (S W : Fin M → Finset (Fin K)) (N : ℕ)
    (ρ : ℝ) (θ : Fin M → Fin L → ℝ) (β γ : Fin M → Fin K → ℝ)
    (ϱ : Fin M → Fin K → Fin K → ℝ) (κ : ℝ)
    (a₀ : Fin M → ℝ) (ηc₀ : Fin M → Fin K → ℝ) (ηs₀ : Fin M → Fin L → ℝ) (t₀ : ℝ) :
    p3FeasibleSet d lam S W N ρ θ β γ ϱ κ a₀ ηc₀ ηs₀ t₀ =
      {x | IsP3Feasible d lam S W N ρ θ β γ ϱ κ a₀ ηc₀ ηs₀ t₀ x.1 x.2.1 x.2.2.1 x.2.2.2} :=
  (rfl)

@[simp]
theorem mem_p3FeasibleSet_iff {M K L : ℕ} {d lam : ℝ} {S W : Fin M → Finset (Fin K)} {N : ℕ}
    {ρ : ℝ} {θ : Fin M → Fin L → ℝ} {β γ : Fin M → Fin K → ℝ}
    {ϱ : Fin M → Fin K → Fin K → ℝ} {κ : ℝ}
    {a₀ : Fin M → ℝ} {ηc₀ : Fin M → Fin K → ℝ} {ηs₀ : Fin M → Fin L → ℝ} {t₀ : ℝ}
    {x : (Fin M → ℝ) × (Fin M → Fin K → ℝ) × (Fin M → Fin L → ℝ) × ℝ} :
    x ∈ p3FeasibleSet d lam S W N ρ θ β γ ϱ κ a₀ ηc₀ ηs₀ t₀ ↔
      IsP3Feasible d lam S W N ρ θ β γ ϱ κ a₀ ηc₀ ηs₀ t₀ x.1 x.2.1 x.2.2.1 x.2.2.2 :=
  (Iff.rfl)

private lemma convexOn_finset_sum {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    {s : Set E} (hs : Convex ℝ s) (I : Finset ι) (f : ι → E → ℝ)
    (hf : ∀ i ∈ I, ConvexOn ℝ s (f i)) :
    ConvexOn ℝ s (fun x ↦ ∑ i ∈ I, f i x) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
      simpa using (convexOn_const (0 : ℝ) hs : ConvexOn ℝ s fun _ : E ↦ (0 : ℝ))
  | @insert a I ha ih =>
      have hsum :
          (fun x ↦ ∑ i ∈ insert a I, f i x) = f a + (fun x ↦ ∑ i ∈ I, f i x) := by
        ext x
        simp [Finset.sum_insert ha]
      rw [hsum]
      exact (hf a (Finset.mem_insert_self a I)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma concaveOn_finset_sum {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    {s : Set E} (hs : Convex ℝ s) (I : Finset ι) (f : ι → E → ℝ)
    (hf : ∀ i ∈ I, ConcaveOn ℝ s (f i)) :
    ConcaveOn ℝ s (fun x ↦ ∑ i ∈ I, f i x) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
      simpa using (concaveOn_const (0 : ℝ) hs : ConcaveOn ℝ s fun _ : E ↦ (0 : ℝ))
  | @insert a I ha ih =>
      have hsum :
          (fun x ↦ ∑ i ∈ insert a I, f i x) = f a + (fun x ↦ ∑ i ∈ I, f i x) := by
        ext x
        simp [Finset.sum_insert ha]
      rw [hsum]
      exact (hf a (Finset.mem_insert_self a I)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private noncomputable def aEntryLM {M K L : ℕ} (m : Fin M) :
    ((Fin M → ℝ) × (Fin M → Fin K → ℝ) × (Fin M → Fin L → ℝ) × ℝ) →ₗ[ℝ] ℝ where
  toFun x := x.1 m
  map_add' _x _y := rfl
  map_smul' _c _x := rfl

private noncomputable def ηcEntryLM {M K L : ℕ} (m : Fin M) (k : Fin K) :
    ((Fin M → ℝ) × (Fin M → Fin K → ℝ) × (Fin M → Fin L → ℝ) × ℝ) →ₗ[ℝ] ℝ where
  toFun x := x.2.1 m k
  map_add' _x _y := rfl
  map_smul' _c _x := rfl

private noncomputable def ηsEntryLM {M K L : ℕ} (m : Fin M) (l : Fin L) :
    ((Fin M → ℝ) × (Fin M → Fin K → ℝ) × (Fin M → Fin L → ℝ) × ℝ) →ₗ[ℝ] ℝ where
  toFun x := x.2.2.1 m l
  map_add' _x _y := rfl
  map_smul' _c _x := rfl

private noncomputable def tEntryLM {M K L : ℕ} :
    ((Fin M → ℝ) × (Fin M → Fin K → ℝ) × (Fin M → Fin L → ℝ) × ℝ) →ₗ[ℝ] ℝ where
  toFun x := x.2.2.2
  map_add' _x _y := rfl
  map_smul' _c _x := rfl

private noncomputable def pairACLM {M K L : ℕ} (m : Fin M) (k : Fin K) :
    ((Fin M → ℝ) × (Fin M → Fin K → ℝ) × (Fin M → Fin L → ℝ) × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun x := (x.1 m, x.2.1 m k)
  map_add' _x _y := rfl
  map_smul' _c _x := rfl

private noncomputable def μCoeffLM {M K L : ℕ} (ϱ : Fin M → Fin K → Fin K → ℝ)
    (β γ : Fin M → Fin K → ℝ) (N : ℕ) (m : Fin M) (k : Fin K) :
    ((Fin M → ℝ) × (Fin M → Fin K → ℝ) × (Fin M → Fin L → ℝ) × ℝ) →ₗ[ℝ] ℝ where
  toFun x := μCoeff ϱ β γ N x.2.1 x.2.2.1 m k
  map_add' x y := by
    simp only [μCoeff_def, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul,
      Finset.sum_add_distrib]
    ring
  map_smul' c x := by
    simp only [μCoeff_def, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      mul_assoc, ← Finset.mul_sum, ← mul_sub, RingHom.id_apply]

private noncomputable def ωCoeffLM {M K L : ℕ} (d lam : ℝ) (S W : Fin M → Finset (Fin K))
    (N : ℕ) (θ : Fin M → Fin L → ℝ) (γ : Fin M → Fin K → ℝ) (κ : ℝ) (m : Fin M) (l : Fin L) :
    ((Fin M → ℝ) × (Fin M → Fin K → ℝ) × (Fin M → Fin L → ℝ) × ℝ) →ₗ[ℝ] ℝ where
  toFun x := ωCoeff d lam S W N θ γ κ x.2.1 x.2.2.1 m l
  map_add' x y := by
    simp only [ωCoeff_def, Prod.snd_add, Prod.fst_add, Pi.add_apply, mul_add, add_mul,
      Finset.sum_add_distrib]
    ring
  map_smul' c x := by
    simp only [ωCoeff_def, Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, mul_assoc,
      ← Finset.mul_sum, RingHom.id_apply]
    ring

/-- Convexity of the feasible set `p3FeasibleSet` of problem `(P3)`. -/
theorem convex_p3FeasibleSet {M K L : ℕ} {d lam : ℝ} {S W : Fin M → Finset (Fin K)} {N : ℕ}
    {ρ : ℝ} {θ : Fin M → Fin L → ℝ} {β γ : Fin M → Fin K → ℝ}
    {ϱ : Fin M → Fin K → Fin K → ℝ} {κ : ℝ}
    {a₀ : Fin M → ℝ} {ηc₀ : Fin M → Fin K → ℝ} {ηs₀ : Fin M → Fin L → ℝ} {t₀ : ℝ}
    (ht₀ : 0 ≤ t₀) (hγ : ∀ m k, 0 ≤ γ m k) :
    Convex ℝ (p3FeasibleSet d lam S W N ρ θ β γ ϱ κ a₀ ηc₀ ηs₀ t₀) := by
  let E := (Fin M → ℝ) × (Fin M → Fin K → ℝ) × (Fin M → Fin L → ℝ) × ℝ
  let B : Set E :=
    (⋂ m : Fin M, (aEntryLM m) ⁻¹' Set.Icc 0 1) ∩
      (⋂ m : Fin M, ⋂ k : Fin K, (ηcEntryLM m k) ⁻¹' Set.Ici 0) ∩
      (⋂ m : Fin M, ⋂ l : Fin L, (ηsEntryLM m l) ⁻¹' Set.Ici 0) ∩
      ((tEntryLM : E →ₗ[ℝ] ℝ) ⁻¹' Set.Ioi 0)
  have hB : Convex ℝ B :=
    (((convex_iInter fun m ↦ (convex_Icc 0 1).linear_preimage (aEntryLM m)).inter
      (convex_iInter fun m ↦ convex_iInter fun k ↦
        (convex_Ici 0).linear_preimage (ηcEntryLM m k))).inter
      (convex_iInter fun m ↦ convex_iInter fun l ↦
        (convex_Ici 0).linear_preimage (ηsEntryLM m l))).inter
      ((convex_Ioi 0).linear_preimage tEntryLM)
  have hsqConv : ConvexOn ℝ Set.univ (fun z : ℝ ↦ z ^ 2) :=
    Even.convexOn_pow (𝕜 := ℝ) (by decide : Even 2)
  have hP4a :
      ∀ k : Fin K,
        Convex ℝ {x ∈ B | sinrSCAConstraint S W N ρ β γ ϱ a₀ ηc₀ ηs₀ t₀ x.1 x.2.1 x.2.2.1
          x.2.2.2 k} := by
    intro k
    let q := qCoeff S W N γ a₀ ηc₀ t₀ k
    have hq0 : 0 ≤ q := by
      dsimp only [q]
      rw [qCoeff_def]
      refine div_nonneg (mul_nonneg (by norm_num) ?_) ht₀
      exact Finset.sum_nonneg fun m _ ↦
        mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hγ m k)) (fCoeff_nonneg S W N m k)
    let lhsFn : E → ℝ := fun x ↦
      ∑ m : Fin M, (x.1 m + μCoeff ϱ β γ N x.2.1 x.2.2.1 m k) ^ 2 +
        4 * ∑ m : Fin M, ∑ l : Fin L, x.2.2.1 m l * (N : ℝ) * β m k + 4 / ρ
    have hlhs : ConvexOn ℝ B lhsFn := by
      have h1 :
          ConvexOn ℝ B (fun x : E ↦
            ∑ m : Fin M, (x.1 m + μCoeff ϱ β γ N x.2.1 x.2.2.1 m k) ^ 2) := by
        refine convexOn_finset_sum hB Finset.univ _ fun m _ ↦ ?_
        have hcomp := hsqConv.comp_linearMap (aEntryLM (L := L) m + μCoeffLM (L := L) ϱ β γ N m k)
        exact hcomp.subset (Set.subset_univ _) hB
      let linS : E →ₗ[ℝ] ℝ :=
        (4 : ℝ) • ∑ m : Fin M, ∑ l : Fin L, ((N : ℝ) * β m k) • (ηsEntryLM m l)
      have hlinS : ∀ x : E,
          linS x = 4 * ∑ m : Fin M, ∑ l : Fin L, x.2.2.1 m l * (N : ℝ) * β m k := by
        intro x
        simp only [linS, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul, ηsEntryLM,
          LinearMap.coe_mk, AddHom.coe_mk]
        congr 1
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
      have h2 := ((linS.convexOn hB).congr fun x _ ↦ hlinS x).add_const (4 / ρ)
      have hadd := h1.add h2
      refine hadd.congr fun x _ ↦ ?_
      simp [lhsFn, add_assoc]
    let rhsFn : E → ℝ := fun x ↦
      q * (4 * ∑ m : Fin M, Real.sqrt (x.1 m * x.2.1 m k) * γ m k * fCoeff S W N m k -
          q * x.2.2.2) +
        ∑ m : Fin M,
          (a₀ m - μCoeff ϱ β γ N ηc₀ ηs₀ m k) *
            (2 * (x.1 m - μCoeff ϱ β γ N x.2.1 x.2.2.1 m k) -
              (a₀ m - μCoeff ϱ β γ N ηc₀ ηs₀ m k))
    have hrhs : ConcaveOn ℝ B rhsFn := by
      have hsqrtSum :
          ConcaveOn ℝ B (fun x : E ↦
            ∑ m : Fin M, Real.sqrt (x.1 m * x.2.1 m k) * γ m k * fCoeff S W N m k) := by
        refine concaveOn_finset_sum hB Finset.univ _ fun m _ ↦ ?_
        have hcomp :
            ConcaveOn ℝ ((pairACLM m k) ⁻¹' (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)))
              (fun x : E ↦ Real.sqrt (x.1 m * x.2.1 m k)) :=
          sqrt_mul_concaveOn.comp_linearMap (pairACLM m k)
        have hsub : B ⊆ (pairACLM m k) ⁻¹' (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) := by
          intro x hx
          simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ici, pairACLM, LinearMap.coe_mk,
            AddHom.coe_mk]
          have ha0 : (0 : ℝ) ≤ x.1 m := by
            have hx1 : x ∈ ⋂ m : Fin M, (aEntryLM m) ⁻¹' Set.Icc 0 1 := hx.1.1.1
            exact (Set.mem_iInter.mp hx1 m).1
          have hη0 : (0 : ℝ) ≤ x.2.1 m k := by
            have hx2 : x ∈ ⋂ m : Fin M, ⋂ k : Fin K, (ηcEntryLM m k) ⁻¹' Set.Ici 0 := hx.1.1.2
            exact Set.mem_iInter.mp (Set.mem_iInter.mp hx2 m) k
          exact ⟨ha0, hη0⟩
        have hsc := (hcomp.subset hsub hB).smul
          (mul_nonneg (hγ m k) (fCoeff_nonneg S W N m k))
        exact hsc.congr fun x _ ↦ by
          simp only [smul_eq_mul]
          ring
      have hqt : ConcaveOn ℝ B (fun x : E ↦
          q * (4 * ∑ m : Fin M, Real.sqrt (x.1 m * x.2.1 m k) * γ m k * fCoeff S W N m k -
            q * x.2.2.2)) := by
        have h4 := (hsqrtSum.smul (by norm_num : (0 : ℝ) ≤ 4)).sub
          (((q • (tEntryLM : E →ₗ[ℝ] ℝ)).convexOn hB))
        have hqsm := h4.smul hq0
        exact hqsm.congr fun x _ ↦ by
          simp only [Pi.sub_apply, smul_eq_mul, LinearMap.smul_apply, tEntryLM, LinearMap.coe_mk,
            AddHom.coe_mk]
      have haff : ConcaveOn ℝ B (fun x : E ↦
          ∑ m : Fin M,
            (a₀ m - μCoeff ϱ β γ N ηc₀ ηs₀ m k) *
              (2 * (x.1 m - μCoeff ϱ β γ N x.2.1 x.2.2.1 m k) -
                (a₀ m - μCoeff ϱ β γ N ηc₀ ηs₀ m k))) := by
        refine concaveOn_finset_sum hB Finset.univ _ fun m _ ↦ ?_
        let lm : E →ₗ[ℝ] ℝ :=
          (2 * (a₀ m - μCoeff ϱ β γ N ηc₀ ηs₀ m k)) • (aEntryLM m - μCoeffLM ϱ β γ N m k)
        have hlm := (lm.concaveOn hB).add_const (-((a₀ m - μCoeff ϱ β γ N ηc₀ ηs₀ m k) ^ 2))
        exact hlm.congr fun x _ ↦ by
          simp only [lm, Pi.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul,
            aEntryLM, μCoeffLM, LinearMap.coe_mk, AddHom.coe_mk]
          ring
      exact hqt.add haff
    have heq :
        {x ∈ B | sinrSCAConstraint S W N ρ β γ ϱ a₀ ηc₀ ηs₀ t₀ x.1 x.2.1 x.2.2.1 x.2.2.2 k} =
          {x ∈ B | (lhsFn - rhsFn) x ≤ 0} := by
      ext x
      simp only [Set.mem_ofPred_eq, Pi.sub_apply, sub_nonpos, lhsFn, rhsFn, sinrSCAConstraint_iff,
        q]
    rw [heq]
    exact (hlhs.sub hrhs).convex_le 0
  have hP4b :
      ∀ l : Fin L,
        Convex ℝ {x ∈ B | masrSCAConstraint d lam S W N θ γ κ a₀ ηc₀ ηs₀ x.1 x.2.1
          x.2.2.1 l} := by
    intro l
    let lhsFn : E → ℝ := fun x ↦
      ∑ m : Fin M, (x.1 m + ωCoeff d lam S W N θ γ κ x.2.1 x.2.2.1 m l) ^ 2 +
        4 * κ * ∑ m : Fin M, ∑ l' ∈ Finset.univ.erase l,
          x.2.2.1 m l' *
            ‖star (ulaResponse d lam (θ m l) N) ⬝ᵥ ulaResponse d lam (θ m l') N‖ ^ 2
    have hlhs : ConvexOn ℝ B lhsFn := by
      have h1 :
          ConvexOn ℝ B (fun x : E ↦
            ∑ m : Fin M, (x.1 m + ωCoeff d lam S W N θ γ κ x.2.1 x.2.2.1 m l) ^ 2) := by
        refine convexOn_finset_sum hB Finset.univ _ fun m _ ↦ ?_
        have hcomp := hsqConv.comp_linearMap (aEntryLM m + ωCoeffLM d lam S W N θ γ κ m l)
        exact hcomp.subset (Set.subset_univ _) hB
      let linS : E →ₗ[ℝ] ℝ :=
        (4 * κ) • ∑ m : Fin M, ∑ l' ∈ Finset.univ.erase l,
          (‖star (ulaResponse d lam (θ m l) N) ⬝ᵥ
            ulaResponse d lam (θ m l') N‖ ^ 2) • (ηsEntryLM m l')
      have hlinS : ∀ x : E,
          linS x = 4 * κ * ∑ m : Fin M, ∑ l' ∈ Finset.univ.erase l,
            x.2.2.1 m l' *
              ‖star (ulaResponse d lam (θ m l) N) ⬝ᵥ ulaResponse d lam (θ m l') N‖ ^ 2 := by
        intro x
        simp only [linS, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul, ηsEntryLM,
          LinearMap.coe_mk, AddHom.coe_mk]
        congr 1
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l' _ ↦ by ring
      exact (h1.add ((linS.convexOn hB).congr fun x _ ↦ hlinS x)).congr fun x _ ↦ rfl
    let rhsFn : E → ℝ := fun x ↦
      4 * ∑ m : Fin M, (N : ℝ) ^ 2 * x.2.2.1 m l +
        ∑ m : Fin M,
          (a₀ m - ωCoeff d lam S W N θ γ κ ηc₀ ηs₀ m l) *
            (2 * (x.1 m - ωCoeff d lam S W N θ γ κ x.2.1 x.2.2.1 m l) -
              (a₀ m - ωCoeff d lam S W N θ γ κ ηc₀ ηs₀ m l))
    have hrhs : ConcaveOn ℝ B rhsFn := by
      let linM : E →ₗ[ℝ] ℝ := (4 * (N : ℝ) ^ 2) • ∑ m : Fin M, (ηsEntryLM m l)
      have hlinM : ∀ x : E, linM x = 4 * ∑ m : Fin M, (N : ℝ) ^ 2 * x.2.2.1 m l := by
        intro x
        simp only [linM, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul, ηsEntryLM,
          LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ by ring
      have h1 : ConcaveOn ℝ B (fun x : E ↦ 4 * ∑ m : Fin M, (N : ℝ) ^ 2 * x.2.2.1 m l) :=
        (linM.concaveOn hB).congr fun x _ ↦ hlinM x
      have h2 :
          ConcaveOn ℝ B (fun x : E ↦
            ∑ m : Fin M,
              (a₀ m - ωCoeff d lam S W N θ γ κ ηc₀ ηs₀ m l) *
                (2 * (x.1 m - ωCoeff d lam S W N θ γ κ x.2.1 x.2.2.1 m l) -
                  (a₀ m - ωCoeff d lam S W N θ γ κ ηc₀ ηs₀ m l))) := by
        refine concaveOn_finset_sum hB Finset.univ _ fun m _ ↦ ?_
        let lm : E →ₗ[ℝ] ℝ :=
          (2 * (a₀ m - ωCoeff d lam S W N θ γ κ ηc₀ ηs₀ m l)) •
            (aEntryLM m - ωCoeffLM d lam S W N θ γ κ m l)
        have hlm := (lm.concaveOn hB).add_const
          (-((a₀ m - ωCoeff d lam S W N θ γ κ ηc₀ ηs₀ m l) ^ 2))
        exact hlm.congr fun x _ ↦ by
          simp only [lm, Pi.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul,
            aEntryLM, ωCoeffLM, LinearMap.coe_mk, AddHom.coe_mk]
          ring
      exact h1.add h2
    have heq :
        {x ∈ B | masrSCAConstraint d lam S W N θ γ κ a₀ ηc₀ ηs₀ x.1 x.2.1 x.2.2.1 l} =
          {x ∈ B | (lhsFn - rhsFn) x ≤ 0} := by
      ext x
      simp only [Set.mem_ofPred_eq, Pi.sub_apply, sub_nonpos, lhsFn, rhsFn, masrSCAConstraint_iff]
    rw [heq]
    exact (hlhs.sub hrhs).convex_le 0
  have hP4c :
      ∀ m : Fin M,
        Convex ℝ {x ∈ B | cAPPowerSum S W N x.2.1 γ m ≤ a₀ m * (2 * x.1 m - a₀ m)} := by
    intro m
    let lm : E →ₗ[ℝ] ℝ :=
      (∑ k : Fin K, (γ m k * νCoeff S W N m k) • (ηcEntryLM m k)) - (2 * a₀ m) • (aEntryLM m)
    have hlm :
        ∀ x : E,
          lm x + a₀ m ^ 2 = cAPPowerSum S W N x.2.1 γ m - a₀ m * (2 * x.1 m - a₀ m) := by
      intro x
      simp only [lm, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        ηcEntryLM, aEntryLM, LinearMap.coe_mk, AddHom.coe_mk, cAPPowerSum_def]
      have hs :
          ∑ k : Fin K, γ m k * νCoeff S W N m k * x.2.1 m k =
            ∑ k : Fin K, x.2.1 m k * γ m k * νCoeff S W N m k :=
        Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hs]
      ring
    have heq :
        {x ∈ B | cAPPowerSum S W N x.2.1 γ m ≤ a₀ m * (2 * x.1 m - a₀ m)} =
          {x ∈ B | (fun y : E ↦ lm y + a₀ m ^ 2) x ≤ 0} := by
      ext x
      simp only [Set.mem_ofPred_eq, hlm, sub_nonpos]
    rw [heq]
    exact ((lm.convexOn hB).add_const (a₀ m ^ 2)).convex_le 0
  have hP4d :
      ∀ m : Fin M,
        Convex ℝ {x ∈ B | sAPPowerSum x.2.2.1 m ≤ (1 - x.1 m ^ 2) / (N : ℝ)} := by
    intro m
    let linL : E →ₗ[ℝ] ℝ := ∑ l : Fin L, (ηsEntryLM m l)
    have hlinL : ∀ x : E, linL x = sAPPowerSum x.2.2.1 m := by
      intro x
      simp only [linL, LinearMap.sum_apply, ηsEntryLM, LinearMap.coe_mk, AddHom.coe_mk,
        sAPPowerSum_def]
    have h1 : ConvexOn ℝ B (fun x : E ↦ sAPPowerSum x.2.2.1 m) :=
      (linL.convexOn hB).congr fun x _ ↦ hlinL x
    have h2 : ConvexOn ℝ B (fun x : E ↦ (N : ℝ)⁻¹ * x.1 m ^ 2) :=
      ((hsqConv.comp_linearMap (aEntryLM m)).subset (Set.subset_univ _) hB).smul (by positivity)
    have h3 := (h1.add h2).add_const (-(N : ℝ)⁻¹)
    have heq :
        {x ∈ B | sAPPowerSum x.2.2.1 m ≤ (1 - x.1 m ^ 2) / (N : ℝ)} =
          {x ∈ B |
            (((fun y : E ↦ sAPPowerSum y.2.2.1 m) +
              (fun y : E ↦ (N : ℝ)⁻¹ * y.1 m ^ 2)) + (fun _ : E ↦ -(N : ℝ)⁻¹)) x ≤ 0} := by
      ext x
      simp only [Set.mem_ofPred_eq, Pi.add_apply, div_eq_inv_mul, mul_sub, mul_one]
      exact and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [heq]
    exact h3.convex_le 0
  have hset :
      p3FeasibleSet d lam S W N ρ θ β γ ϱ κ a₀ ηc₀ ηs₀ t₀ =
        B ∩
          (⋂ k : Fin K,
            {x ∈ B | sinrSCAConstraint S W N ρ β γ ϱ a₀ ηc₀ ηs₀ t₀ x.1 x.2.1 x.2.2.1
              x.2.2.2 k}) ∩
          (⋂ l : Fin L,
            {x ∈ B | masrSCAConstraint d lam S W N θ γ κ a₀ ηc₀ ηs₀ x.1 x.2.1 x.2.2.1 l}) ∩
          (⋂ m : Fin M,
            {x ∈ B | cAPPowerSum S W N x.2.1 γ m ≤ a₀ m * (2 * x.1 m - a₀ m)}) ∩
          (⋂ m : Fin M,
            {x ∈ B | sAPPowerSum x.2.2.1 m ≤ (1 - x.1 m ^ 2) / (N : ℝ)}) := by
    ext x
    dsimp only [E]
    simp only [mem_p3FeasibleSet_iff, isP3Feasible_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ici, Set.mem_Ioi, B,
      aEntryLM, ηcEntryLM, ηsEntryLM, tEntryLM, LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      have hBm := And.intro (And.intro (And.intro h5 h6) h7) h8
      exact ⟨⟨⟨⟨hBm, fun k ↦ ⟨hBm, h1 k⟩⟩, fun l ↦ ⟨hBm, h2 l⟩⟩, fun m ↦ ⟨hBm, h3 m⟩⟩,
        fun m ↦ ⟨hBm, h4 m⟩⟩
    · rintro ⟨⟨⟨⟨⟨⟨⟨h5, h6⟩, h7⟩, h8⟩, h1⟩, h2⟩, h3⟩, h4⟩
      exact ⟨fun k ↦ (h1 k).2, fun l ↦ (h2 l).2, fun m ↦ (h3 m).2, fun m ↦ (h4 m).2,
        h5, h6, h7, h8⟩
  rw [hset]
  exact (((hB.inter (convex_iInter hP4a)).inter (convex_iInter hP4b)).inter
    (convex_iInter hP4c)).inter (convex_iInter hP4d)

/-- Concavity (in fact affinity) of the `(P2)` / `(P3)` penalized objective `p2PenaltyObj`. -/
theorem concaveOn_p2PenaltyObj {M K L : ℕ} (pen : ℝ) (a₀ : Fin M → ℝ)
    {s : Set ((Fin M → ℝ) × (Fin M → Fin K → ℝ) × (Fin M → Fin L → ℝ) × ℝ)}
    (hs : Convex ℝ s) :
    ConcaveOn ℝ s
      (fun x : (Fin M → ℝ) × (Fin M → Fin K → ℝ) × (Fin M → Fin L → ℝ) × ℝ ↦
        p2PenaltyObj pen a₀ x.1 x.2.2.2) := by
  let E := (Fin M → ℝ) × (Fin M → Fin K → ℝ) × (Fin M → Fin L → ℝ) × ℝ
  let lm : E →ₗ[ℝ] ℝ :=
    tEntryLM - pen • ∑ m : Fin M, (1 - 2 * a₀ m) • (aEntryLM m)
  have hcon :
      ∀ x : E, lm x + (-pen * ∑ m : Fin M, a₀ m ^ 2) = p2PenaltyObj pen a₀ x.1 x.2.2.2 := by
    intro x
    simp only [lm, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul,
      tEntryLM, aEntryLM, LinearMap.coe_mk, AddHom.coe_mk, p2PenaltyObj_def]
    have hsum :
        ∑ m : Fin M, (x.1 m - a₀ m * (2 * x.1 m - a₀ m)) =
          (∑ m : Fin M, (1 - 2 * a₀ m) * x.1 m) + ∑ m : Fin M, a₀ m ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hsum]
    ring
  exact ((lm.concaveOn hs).add_const (-pen * ∑ m : Fin M, a₀ m ^ 2)).congr fun x _ ↦ hcon x

/-- Real scalar variable dimension of problem `(P3)` for general `(M, K, L)`:
`M + M * K + M * L + 1`. -/
theorem finrank_p3Space (M K L : ℕ) :
    Module.finrank ℝ ((Fin M → ℝ) × (Fin M → Fin K → ℝ) × (Fin M → Fin L → ℝ) × ℝ) =
      M + M * K + M * L + 1 := by
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod]
  rw [Module.finrank_fin_fun, Module.finrank_self]
  have hK : Module.finrank ℝ (Fin M → Fin K → ℝ) = M * K := by
    rw [Module.finrank_pi_fintype]
    simp
  have hL : Module.finrank ℝ (Fin M → Fin L → ℝ) = M * L := by
    rw [Module.finrank_pi_fintype]
    simp
  rw [hK, hL]
  ring

/-- Scalar variable count `A_v = M + 2 M K + 1` for `K = L`, from Section IV-A (`L1272`). -/
theorem finrank_p3Space_self (M K : ℕ) :
    Module.finrank ℝ ((Fin M → ℝ) × (Fin M → Fin K → ℝ) × (Fin M → Fin K → ℝ) × ℝ) =
      M + 2 * M * K + 1 := by
  rw [finrank_p3Space]
  ring

end Papers.arxiv_2404_17263
