module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Bérczi, Boglárka Gehér, András
   Imolay, László Lovász, Balázs Maga, Tamás Schwarcz, "Matroid products via submodular
   coupling", arXiv:2411.02197, https://arxiv.org/abs/2411.02197, DOI:
   https://doi.org/10.19086/aic.2026.11. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.BasisExchange
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Data.Fintype.Powerset
public import Papers.arxiv_2411_02197.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Coverage Functions, $k$-Alternating Inequalities, and Tensor Products

Coverage and $k$-alternating set functions on finite ground sets, Boolean Möbius reconstruction,
Choquet's extreme-point theorem (Proposition 2.3), and Section 3.4 tensor products and sharpness
counterexamples (Theorem 3.18, Corollaries 3.19 and 3.21, Remarks 3.20 and 3.22) from Bérczi et
al., *Matroid Products via Submodular Coupling* (`arXiv:2411.02197v3`). See
`README.md#formalization-notes` on
$\varphi_2(\emptyset) = 0$ in Corollary 3.19 (`\label{cor:inftens}`).
-/

public section

namespace Papers.arxiv_2411_02197

open Set Function

/-! ### 1. Recurrence and Characterizations of $k$-Alternating Inequalities -/

section KAlternating
variable {S : Type*}

private lemma sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] (s : Finset α) :
    ∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card = if s = ∅ then 1 else 0 := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha _ =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image]
    · rw [show ∑ x ∈ s.powerset, (-1 : ℝ) ^ (insert a x).card =
          - ∑ x ∈ s.powerset, (-1 : ℝ) ^ x.card by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [Finset.card_insert_of_notMem fun h ↦ ha (Finset.mem_powerset.mp hx h), pow_succ,
          mul_neg_one],
        add_neg_cancel, ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.insert_ne_empty a s)]
    · intro x hx y hy hxy; simpa [Finset.erase_insert (fun h ↦ ha (Finset.mem_powerset.mp hx h)),
        Finset.erase_insert (fun h ↦ ha (Finset.mem_powerset.mp hy h))] using
        congrArg (Finset.erase · a) hxy
    · rw [Finset.disjoint_left]; rintro t ht1 ht2; rcases Finset.mem_image.mp ht2 with ⟨u, _, rfl⟩
      exact ha (Finset.mem_powerset.mp ht1 (Finset.mem_insert_self a u))
private lemma kAltSum_zero (φ : Set S → ℝ) (A₀ : Set S) (A : Fin 0 → Set S) :
    kAltSum φ 0 A₀ A = φ A₀ := by
  rw [kAltSum_def, Fintype.sum_unique]
  simp [show (default : Finset (Fin 0)) = ∅ from Finset.eq_empty_of_isEmpty _]
private lemma kAltSum_succ (φ : Set S → ℝ) (k : ℕ) (A₀ : Set S) (A : Fin (k + 1) → Set S) :
    kAltSum φ (k + 1) A₀ A = kAltSum φ k A₀ (A ∘ Fin.castSucc) -
      kAltSum φ k (A₀ ∪ A (Fin.last k)) (A ∘ Fin.castSucc) := by
  rw [kAltSum_def, kAltSum_def, kAltSum_def, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun K : Finset (Fin (k + 1)) ↦ Fin.last k ∈ K), add_comm, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1 <;> symm
  · refine Finset.sum_nbij (·.map Fin.castSuccEmb) (fun _ _ ↦ by simp)
      (fun _ _ _ _ h ↦ Finset.map_inj.mp h) (fun K hK ↦ ⟨K.preimage Fin.castSucc
        (Fin.castSucc_injective k).injOn, Finset.mem_univ _, by
        ext x; simp only [Finset.mem_map, Finset.mem_preimage, Fin.castSuccEmb_apply]
        exact ⟨fun ⟨i, hi, hix⟩ ↦ hix ▸ hi, fun hxK ↦ (Fin.eq_castSucc_or_eq_last x).elim
          (fun ⟨i, hi⟩ ↦ ⟨i, hi ▸ hxK, hi.symm⟩)
          fun hl ↦ absurd (hl ▸ hxK) (Finset.mem_filter.mp hK).2⟩⟩)
      (fun _ _ ↦ by rw [Finset.card_map]; congr 2; ext x; simp)
  · refine Finset.sum_nbij (fun K ↦ insert (Fin.last k) (K.map Fin.castSuccEmb))
      (fun _ _ ↦ by simp) (fun _ _ _ _ h ↦ by
        have he := congrArg (Finset.erase · (Fin.last k)) h
        rw [Finset.erase_insert (by simp), Finset.erase_insert (by simp)] at he
        exact Finset.map_inj.mp he)
      (fun K hK ↦ ⟨(K.erase (Fin.last k)).preimage Fin.castSucc (Fin.castSucc_injective k).injOn,
        Finset.mem_univ _, by
        ext x; simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_preimage,
          Finset.mem_erase, Fin.castSuccEmb_apply]
        exact ⟨fun hx ↦ hx.elim (· ▸ (Finset.mem_filter.mp hK).2) fun ⟨i, hi, hix⟩ ↦ hix ▸ hi.2,
          fun hxK ↦ (Fin.eq_castSucc_or_eq_last x).elim
            (fun ⟨i, hi⟩ ↦ Or.inr ⟨i, ⟨Fin.castSucc_ne_last i, hi ▸ hxK⟩, hi.symm⟩) Or.inl⟩⟩)
      fun K _ ↦ by
        rw [Finset.card_insert_of_notMem (by simp), Finset.card_map, pow_succ, mul_neg_one,
          neg_mul, show A₀ ∪ (⋃ i ∈ insert (Fin.last k) (K.map Fin.castSuccEmb), A i) =
            (A₀ ∪ A (Fin.last k)) ∪ ⋃ i ∈ K, (A ∘ Fin.castSucc) i by ext x; simp [or_assoc]]
private lemma kAltSum_one (φ : Set S → ℝ) (A₀ : Set S) (A : Fin 1 → Set S) :
    kAltSum φ 1 A₀ A = φ A₀ - φ (A₀ ∪ A 0) := by
  rw [kAltSum_succ, kAltSum_zero, kAltSum_zero]; rfl
private lemma kAltSum_two (φ : Set S → ℝ) (A₀ : Set S) (A : Fin 2 → Set S) :
    kAltSum φ 2 A₀ A = φ A₀ - φ (A₀ ∪ A 0) - φ (A₀ ∪ A 1) + φ (A₀ ∪ A 0 ∪ A 1) := by
  rw [kAltSum_succ, kAltSum_one, kAltSum_one]
  change φ A₀ - φ (A₀ ∪ A 0) - (φ (A₀ ∪ A 1) - φ (A₀ ∪ A 1 ∪ A 0)) = _
  rw [show A₀ ∪ A 1 ∪ A 0 = A₀ ∪ A 0 ∪ A 1 by ext x; simp only [mem_union]; tauto]; ring
/-- Downward monotonicity of the $k$-alternating inequality for $1 \le m \le k$. -/
theorem satisfiesKAlt_mono {φ : Set S → ℝ} {m k : ℕ} (hm : 1 ≤ m) (hmk : m ≤ k)
    (h : SatisfiesKAlt φ k) : SatisfiesKAlt φ m := by
  induction k, hmk using Nat.le_induction with
  | base => exact h
  | succ n hmn ih =>
    apply ih; rcases Nat.exists_eq_add_of_le' (hm.trans hmn) with ⟨d, rfl⟩
    rw [satisfiesKAlt_iff] at h ⊢; intro A₀ A
    have hstep := h A₀ (Fin.snoc A (A (Fin.last d)))
    have hzero : kAltSum φ (d + 1) (A₀ ∪ A (Fin.last d)) A = 0 := by
      rw [kAltSum_succ, union_eq_self_of_subset_right subset_union_right, sub_self]
    rwa [kAltSum_succ, show Fin.snoc A (A (Fin.last d)) ∘ Fin.castSucc = A by ext i; simp,
      Fin.snoc_last, hzero, sub_zero] at hstep
/-- A set function satisfies the $1$-alternating inequality if and only if it is monotone. -/
theorem satisfiesKAlt_one_iff_monotone {φ : Set S → ℝ} : SatisfiesKAlt φ 1 ↔ Monotone φ := by
  rw [satisfiesKAlt_iff]; refine ⟨fun h X Y hXY ↦ ?_, fun hmono A₀ A ↦ ?_⟩
  · have h1 := h X (fun _ ↦ Y); rw [kAltSum_one, union_eq_self_of_subset_left hXY] at h1; linarith
  · rw [kAltSum_one]; linarith [hmono (subset_union_left : A₀ ⊆ A₀ ∪ A 0)]
/-- A set function satisfies the $2$-alternating inequality iff it is monotone and submodular. -/
theorem satisfiesKAlt_two_iff_monotone_submodular {φ : Set S → ℝ} :
    SatisfiesKAlt φ 2 ↔ Monotone φ ∧ TauCeti.IsSubmodular φ := by
  refine ⟨fun h ↦ ⟨satisfiesKAlt_one_iff_monotone.mp (satisfiesKAlt_mono le_rfl (by decide) h),
      (TauCeti.isSubmodular_def φ).mpr fun X Y ↦ ?_⟩, fun ⟨hmono, hsub⟩ ↦ ?_⟩
  · have h2 := satisfiesKAlt_iff.mp h (X ∩ Y) ![X, Y]
    rw [kAltSum_two, show X ∩ Y ∪ ![X, Y] 0 = X from
        union_eq_self_of_subset_left inter_subset_left,
      show X ∩ Y ∪ ![X, Y] 1 = Y from union_eq_self_of_subset_left inter_subset_right,
      show X ∪ ![X, Y] 1 = X ∪ Y from rfl] at h2; linarith
  · rw [satisfiesKAlt_iff]; intro A₀ A; rw [kAltSum_two]
    have h1 := hmono (subset_inter subset_union_left subset_union_left :
      A₀ ⊆ (A₀ ∪ A 0) ∩ (A₀ ∪ A 1))
    have h2 := (TauCeti.isSubmodular_def φ).mp hsub (A₀ ∪ A 0) (A₀ ∪ A 1)
    rw [show (A₀ ∪ A 0) ∪ (A₀ ∪ A 1) = A₀ ∪ A 0 ∪ A 1 by
      ext x; simp only [mem_union]; tauto] at h2; linarith
/-- A set function is $2$-alternating if and only if it is a polymatroid set function. -/
theorem isKAlternating_two_iff_polymatroid {φ : Set S → ℝ} :
    IsKAlternating φ 2 ↔ IsPolymatroidSetFn φ := by
  rw [isKAlternating_iff, isPolymatroidSetFn_iff, satisfiesKAlt_two_iff_monotone_submodular]
  exact ⟨fun ⟨_, h0, hm, hs⟩ ↦ ⟨h0, hm, hs⟩,
    fun ⟨h0, hm, hs⟩ ↦ ⟨(isPolymatroidSetFn_iff.mpr ⟨h0, hm, hs⟩).nonneg, h0, hm, hs⟩⟩
end KAlternating

/-! ### 2. Extremal Coverage Functions, Möbius Reconstruction, and Choquet's Theorem -/

section CoverageAndChoquet
universe u

/-- Scoped finite enumeration of `{A : Set S // A.Nonempty}` on `[Fintype S]`. -/
noncomputable scoped instance instFintypeNonemptySet {S : Type*} [Fintype S] :
    Fintype {A : Set S // A.Nonempty} :=
  @Subtype.fintype (Set S) Set.Nonempty (fun _ ↦ Classical.propDecidable _) inferInstance
lemma isNormalized_extremalCoverage {S : Type u} {A : Set S} (hA : A.Nonempty) :
    IsNormalized (extremalCoverage A) := by
  rw [isNormalized_iff, extremalCoverage_of_nonempty (by simpa using hA)]
/-- Every indicator coverage function $\varphi_A$ is a coverage function. -/
theorem isCoverageFn_extremalCoverage {S : Type u} (A : Set S) :
    IsCoverageFn (extremalCoverage A) := by
  refine (isCoverageFn_def _).mpr ⟨ULift.{u} Unit, inferInstance, (fun s _ ↦ s ∈ A), (fun _ ↦ 1),
    fun _ ↦ zero_le_one, fun X ↦ ?_⟩
  by_cases h : (X ∩ A).Nonempty
  · rcases h with ⟨s, hsX, hsA⟩
    rw [extremalCoverage_of_nonempty ⟨s, hsX, hsA⟩, show {t : ULift.{u} Unit | ∃ s ∈ X, s ∈ A} =
      univ by ext ⟨⟨⟩⟩; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨s, hsX, hsA⟩⟩, weightSum_univ]; simp
  · rw [not_nonempty_iff_eq_empty] at h
    rw [extremalCoverage_of_disjoint h, show {t : ULift.{u} Unit | ∃ s ∈ X, s ∈ A} = ∅ by
      ext ⟨⟨⟩⟩; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
      exact fun s hsX hsA ↦ absurd (⟨s, hsX, hsA⟩ : (X ∩ A).Nonempty) (by simp [h]),
      weightSum_empty]
lemma satisfiesKAlt_extremalCoverage {S : Type u} (A : Set S) {k : ℕ} (hk : 0 < k) :
    SatisfiesKAlt (extremalCoverage A) k := by
  classical
  rw [satisfiesKAlt_iff]; intro A₀ B; rw [kAltSum_def]
  have hk_ne : (Finset.univ : Finset (Fin k)) ≠ ∅ :=
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk)).ne_empty
  by_cases h0 : (A₀ ∩ A).Nonempty
  · simp_rw [show ∀ K : Finset (Fin k), extremalCoverage A (A₀ ∪ ⋃ i ∈ K, B i) = 1 from fun _ ↦
      extremalCoverage_of_nonempty (h0.mono (inter_subset_inter_left A subset_union_left)),
      mul_one, ← Finset.powerset_univ, sum_powerset_neg_one_pow,
      ite_eq_right_iff.mpr fun he ↦ absurd he hk_ne]; exact le_rfl
  · rw [not_nonempty_iff_eq_empty] at h0
    let M : Finset (Fin k) := Finset.univ.filter fun i ↦ B i ∩ A = ∅
    have hval : ∀ K : Finset (Fin k),
        extremalCoverage A (A₀ ∪ ⋃ i ∈ K, B i) = 1 - if K ⊆ M then 1 else 0 := fun K ↦ by
      split_ifs with hKM
      · rw [extremalCoverage_of_disjoint (by
          rw [union_inter_distrib_right, h0, empty_union, iUnion₂_inter]
          ext x; simp only [mem_iUnion, mem_empty_iff_false, iff_false, not_exists]
          intro i hiK hx; rw [(Finset.mem_filter.mp (hKM hiK)).2] at hx; exact hx), sub_self]
      · obtain ⟨i, hiK, hiM⟩ := Finset.not_subset.mp hKM
        obtain ⟨x, hxB, hxA⟩ := nonempty_iff_ne_empty.mpr fun he ↦
          hiM (Finset.mem_filter.mpr ⟨Finset.mem_univ i, he⟩)
        rw [extremalCoverage_of_nonempty ⟨x, Or.inr (mem_biUnion hiK hxB), hxA⟩, sub_zero]
    simp_rw [hval, mul_sub, mul_one, Finset.sum_sub_distrib, ← Finset.powerset_univ,
      sum_powerset_neg_one_pow, ite_eq_right_iff.mpr fun he ↦ absurd he hk_ne, zero_sub]
    rw [Finset.powerset_univ, ← Finset.sum_subset (Finset.subset_univ M.powerset)
        (fun K _ hK ↦ by simp [show ¬ K ⊆ M from fun h ↦ hK (Finset.mem_powerset.mpr h)]),
      Finset.sum_congr rfl (fun K hK ↦ show (-1 : ℝ) ^ K.card * (if K ⊆ M then 1 else 0) =
        (-1 : ℝ) ^ K.card by simp [Finset.mem_powerset.mp hK]), sum_powerset_neg_one_pow]
    split_ifs <;> linarith
lemma IsCoverageFn.map_empty {S : Type u} {φ : Set S → ℝ} (hφ : IsCoverageFn φ) : φ ∅ = 0 := by
  rcases (isCoverageFn_def φ).mp hφ with ⟨T, _, adj, w, _, hrep⟩
  rw [hrep ∅, show {t : T | ∃ s ∈ (∅ : Set S), adj s t} = ∅ by ext; simp, weightSum_empty]
lemma IsCoverageFn.satisfiesKAlt {S : Type u} {φ : Set S → ℝ} (hφ : IsCoverageFn φ)
    {k : ℕ} (hk : 0 < k) : SatisfiesKAlt φ k := by
  rcases (isCoverageFn_def φ).mp hφ with ⟨T, _, adj, w, hw, hrep⟩
  rw [satisfiesKAlt_iff]; intro A₀ B
  have hpt : ∀ X : Set S, φ X = ∑ t : T, w t * extremalCoverage {s : S | adj s t} X := fun X ↦ by
    rw [hrep X, weightSum_def]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases ht : ∃ s ∈ X, adj s t
    · rcases ht with ⟨s, hsX, hst⟩
      rw [indicator_of_mem (show t ∈ {t' : T | ∃ s ∈ X, adj s t'} from ⟨s, hsX, hst⟩),
        extremalCoverage_of_nonempty ⟨s, hsX, hst⟩, mul_one]
    · rw [indicator_of_notMem ht, extremalCoverage_of_disjoint (by
        ext s; simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun ⟨hsX, hst⟩ ↦ ht ⟨s, hsX, hst⟩), mul_zero]
  rw [show kAltSum φ k A₀ B =
      ∑ t : T, w t * kAltSum (extremalCoverage {s : S | adj s t}) k A₀ B by
    simp only [kAltSum_def, hpt, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
  exact Finset.sum_nonpos fun t _ ↦ mul_nonpos_of_nonneg_of_nonpos (hw t)
    (satisfiesKAlt_iff.mp (satisfiesKAlt_extremalCoverage _ hk) A₀ B)
/-- Möbius coefficient $-\sum_{K \subseteq A} (-1)^{|K|} \varphi((S \setminus A) \cup K)$. -/
noncomputable def coverageCoeff {S : Type*} [Fintype S] (φ : Set S → ℝ) (A : Set S) : ℝ := by
  classical exact - ∑ K ∈ A.toFinset.powerset, (-1 : ℝ) ^ K.card * φ ((univ \ A) ∪ (K : Set S))
lemma coverageCoeff_coe {S : Type*} [Fintype S] (φ : Set S → ℝ) (A : Finset S) :
    coverageCoeff φ (A : Set S) =
      - ∑ K ∈ A.powerset, (-1 : ℝ) ^ K.card * φ ((univ \ (A : Set S)) ∪ (K : Set S)) := by
  classical dsimp only [coverageCoeff]; congr 1
  exact Finset.sum_congr (by congr 1; ext x; simp) fun _ _ ↦ rfl
private lemma coverageCoeff_add {S : Type*} [Fintype S] (φ ψ : Set S → ℝ) (A : Set S) :
    coverageCoeff (fun X ↦ φ X + ψ X) A = coverageCoeff φ A + coverageCoeff ψ A := by
  classical rw [← A.coe_toFinset, coverageCoeff_coe, coverageCoeff_coe, coverageCoeff_coe]
  simp only [mul_add, Finset.sum_add_distrib]; ring
private lemma coverageCoeff_smul {S : Type*} [Fintype S] (c : ℝ) (φ : Set S → ℝ) (A : Set S) :
    coverageCoeff (fun X ↦ c * φ X) A = c * coverageCoeff φ A := by
  classical rw [← A.coe_toFinset, coverageCoeff_coe, coverageCoeff_coe, mul_neg, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma sum_coverageCoeff_powerset {S : Type*} [Fintype S] (Y : Finset S) (φ : Set S → ℝ) :
    ∑ A ∈ Y.powerset, coverageCoeff φ (A : Set S) = - φ (univ \ (Y : Set S)) := by
  classical
  simp_rw [coverageCoeff_coe]; rw [Finset.sum_neg_distrib, neg_inj, Finset.sum_sigma']
  have hbij : ∑ p ∈ Y.powerset.sigma (fun A ↦ A.powerset),
        (-1 : ℝ) ^ p.2.card * φ ((univ \ (p.1 : Set S)) ∪ (p.2 : Set S)) =
      ∑ q ∈ Y.powerset.sigma (fun D ↦ (Y \ D).powerset),
        (-1 : ℝ) ^ q.2.card * φ (univ \ (q.1 : Set S)) :=
    Finset.sum_nbij (fun p ↦ ⟨p.1 \ p.2, p.2⟩)
      (fun p hp ↦ by
        rcases Finset.mem_sigma.mp hp with ⟨hAY, hKA⟩
        exact Finset.mem_sigma.mpr ⟨Finset.mem_powerset.mpr
          (Finset.sdiff_subset.trans (Finset.mem_powerset.mp hAY)), Finset.mem_powerset.mpr
          fun x hx ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_powerset.mp hAY
            (Finset.mem_powerset.mp hKA hx), fun h ↦ (Finset.mem_sdiff.mp h).2 hx⟩⟩)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ by
        have h1 : p₁.1 \ p₁.2 = p₂.1 \ p₂.2 := congrArg Sigma.fst heq
        have h2 : p₁.2 = p₂.2 := congrArg Sigma.snd heq
        exact Sigma.ext (by
          rw [← Finset.sdiff_union_of_subset (Finset.mem_powerset.mp (Finset.mem_sigma.mp hp₁).2),
            h1, h2,
            Finset.sdiff_union_of_subset (Finset.mem_powerset.mp (Finset.mem_sigma.mp hp₂).2)])
          (heq_of_eq h2))
      (fun q hq ↦ by
        rcases Finset.mem_sigma.mp (Finset.mem_coe.mp hq) with ⟨hDY, hK⟩
        have hs := Finset.mem_powerset.mp hK
        exact ⟨⟨q.1 ∪ q.2, q.2⟩, Finset.mem_coe.mpr (Finset.mem_sigma.mpr
          ⟨Finset.mem_powerset.mpr (Finset.union_subset (Finset.mem_powerset.mp hDY)
            (hs.trans Finset.sdiff_subset)),
            Finset.mem_powerset.mpr Finset.subset_union_right⟩),
          Sigma.ext (Finset.union_sdiff_cancel_right (Finset.disjoint_left.mpr fun _ hxD hxK ↦
            (Finset.mem_sdiff.mp (hs hxK)).2 hxD)) HEq.rfl⟩)
      fun p hp ↦ congrArg ((-1 : ℝ) ^ p.2.card * φ ·) (ext fun x ↦ by
        have hs : (p.2 : Set S) ⊆ (p.1 : Set S) :=
          Finset.coe_subset.mpr (Finset.mem_powerset.mp (Finset.mem_sigma.mp hp).2)
        if hx : x ∈ (p.2 : Set S) then simp [hx, hs hx] else simp [hx])
  rw [hbij, (Finset.sum_sigma' Y.powerset (fun D ↦ (Y \ D).powerset)
    (fun D K ↦ (-1 : ℝ) ^ K.card * φ (univ \ (D : Set S)))).symm]
  rw [Finset.sum_congr rfl fun D hD ↦ show
      ∑ K ∈ (Y \ D).powerset, (-1 : ℝ) ^ K.card * φ (univ \ (D : Set S)) =
        if D = Y then φ (univ \ (Y : Set S)) else 0 by
    rw [← Finset.sum_mul, sum_powerset_neg_one_pow]
    have hiff : Y \ D = ∅ ↔ D = Y := ⟨fun h ↦ Finset.Subset.antisymm (Finset.mem_powerset.mp hD)
      (Finset.sdiff_eq_empty_iff_subset.mp h), fun h ↦ h ▸ Finset.sdiff_self Y⟩
    if hDY : D = Y then subst hDY; simp
    else rw [ite_eq_right (hDY ∘ hiff.mp), ite_eq_right hDY, zero_mul],
    Finset.sum_ite_eq' Y.powerset Y]; simp
/-- Boolean Möbius reconstruction of $\varphi$ when $\varphi(\emptyset) = 0$. -/
theorem sum_coverageCoeff_extremalCoverage {S : Type*} [Fintype S] {φ : Set S → ℝ}
    (h0 : φ ∅ = 0) (X : Set S) :
    φ X = ∑ A : {A : Set S // A.Nonempty}, coverageCoeff φ A.1 * extremalCoverage A.1 X := by
  classical
  have hbij : ∑ A : {A : Set S // A.Nonempty}, coverageCoeff φ A.1 * extremalCoverage A.1 X =
      ∑ A : Finset S, coverageCoeff φ (A : Set S) * extremalCoverage (A : Set S) X := by
    let s := (Finset.univ : Finset (Finset S)).erase ∅
    rw [← Finset.sum_subset (Finset.subset_univ s) fun A _ hA ↦ by
      have hA0 : A = ∅ := by_contra fun hne ↦ hA (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
      rw [hA0, Finset.coe_empty, extremalCoverage_of_disjoint (inter_empty X), mul_zero]]
    exact Finset.sum_nbij (·.1.toFinset)
      (fun A _ ↦ Finset.mem_erase.mpr ⟨(Set.toFinset_nonempty.mpr A.2).ne_empty, by simp⟩)
      (fun A _ B _ h ↦ Subtype.ext (by
        dsimp at h; rw [← A.1.coe_toFinset, ← B.1.coe_toFinset, h]))
      (fun A hA ↦ ⟨⟨A, Finset.coe_nonempty.mpr (Finset.nonempty_iff_ne_empty.mpr
        (Finset.ne_of_mem_erase hA))⟩, Finset.mem_univ _, by ext x; simp⟩)
      fun A _ ↦ by rw [A.1.coe_toFinset]
  rw [hbij]; let Y : Finset S := (univ \ X).toFinset
  have hterm : ∀ A : Finset S, coverageCoeff φ (A : Set S) * extremalCoverage (A : Set S) X =
      coverageCoeff φ (A : Set S) - if A ⊆ Y then coverageCoeff φ (A : Set S) else 0 := fun A ↦ by
    split_ifs with hAY
    · rw [extremalCoverage_of_disjoint (by
        ext x; simp only [mem_inter_iff, Finset.mem_coe, mem_empty_iff_false, iff_false]
        exact fun ⟨hxX, hxA⟩ ↦ (Set.mem_toFinset.mp (hAY hxA)).2 hxX), mul_zero, sub_self]
    · obtain ⟨x, hxA, hxY⟩ := Finset.not_subset.mp hAY
      have hxX : x ∈ X := by by_contra hnx; exact hxY (Set.mem_toFinset.mpr ⟨trivial, hnx⟩)
      rw [extremalCoverage_of_nonempty ⟨x, hxX, hxA⟩, mul_one, sub_zero]
  simp_rw [hterm, Finset.sum_sub_distrib]
  rw [show ∑ A : Finset S, coverageCoeff φ (A : Set S) = - φ ∅ by
      simpa using sum_coverageCoeff_powerset (Finset.univ : Finset S) φ,
    ← Finset.sum_subset (Finset.subset_univ Y.powerset)
      (fun A _ hA ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_powerset.mpr h) hA),
    Finset.sum_congr rfl fun A hA ↦ ite_eq_left_iff.mpr (absurd (Finset.mem_powerset.mp hA)),
    sum_coverageCoeff_powerset, show univ \ (Y : Set S) = X by ext x; simp [Y], h0]; ring
lemma coverageCoeff_extremalCoverage {S : Type*} [Fintype S] {B A : Set S}
    (_hB : B.Nonempty) (hA : A.Nonempty) : coverageCoeff (extremalCoverage B) A =
      @ite ℝ (A = B) (Classical.propDecidable _) 1 0 := by
  classical
  let AF := A.toFinset; have hAF : (AF : Set S) = A := A.coe_toFinset
  have hAF_ne : AF ≠ ∅ := (Set.toFinset_nonempty.mpr hA).ne_empty
  let D : Finset S := AF.filter (· ∉ B); conv_lhs => rw [← hAF, coverageCoeff_coe]
  have hval : ∀ K ∈ AF.powerset, extremalCoverage B ((univ \ (AF : Set S)) ∪ (K : Set S)) =
      1 - if B ⊆ A ∧ K ⊆ D then 1 else 0 := fun K hK ↦ by
    rw [Finset.mem_powerset] at hK; split_ifs with hBD
    · rw [extremalCoverage_of_disjoint (by
        ext x; simp only [mem_inter_iff, mem_union, mem_sdiff, mem_univ, Finset.mem_coe, true_and,
          mem_empty_iff_false, iff_false, hAF]
        exact fun ⟨hx, hxB⟩ ↦ hx.elim (· (hBD.1 hxB))
          fun hxK ↦ (Finset.mem_filter.mp (hBD.2 hxK)).2 hxB), sub_self]
    · by_cases hBA : B ⊆ A
      · obtain ⟨x, hxK, hxD⟩ := Finset.not_subset.mp (fun hKD ↦ hBD ⟨hBA, hKD⟩)
        have hxB : x ∈ B := by by_contra hnx; exact hxD (Finset.mem_filter.mpr ⟨hK hxK, hnx⟩)
        rw [extremalCoverage_of_nonempty ⟨x, Or.inr hxK, hxB⟩, sub_zero]
      · obtain ⟨b, hbB, hbA⟩ := not_subset.mp hBA
        rw [extremalCoverage_of_nonempty ⟨b, Or.inl ⟨trivial, hAF.symm ▸ hbA⟩, hbB⟩, sub_zero]
  rw [Finset.sum_congr rfl fun K hK ↦ by rw [hval K hK]]
  simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, sum_powerset_neg_one_pow AF,
    ite_eq_right_iff.mpr fun h ↦ absurd h hAF_ne, zero_sub, neg_neg]
  by_cases hBA : B ⊆ A
  · have hDsub : D.powerset ⊆ AF.powerset := Finset.powerset_mono.mpr (Finset.filter_subset _ _)
    rw [← Finset.sum_subset hDsub
        (fun K _ hK ↦ by simp [show ¬ K ⊆ D from fun h ↦ hK (Finset.mem_powerset.mpr h)]),
      Finset.sum_congr rfl (fun K hK ↦ show (-1 : ℝ) ^ K.card *
        (if B ⊆ A ∧ K ⊆ D then (1 : ℝ) else 0) = (-1 : ℝ) ^ K.card by
          simp [hBA, Finset.mem_powerset.mp hK]), sum_powerset_neg_one_pow D]
    have hDeq : (D = ∅) ↔ A = B := by
      simp only [D, Finset.filter_eq_empty_iff, not_not, AF, Set.mem_toFinset]
      exact ⟨fun h ↦ Subset.antisymm h hBA, fun h _ hx ↦ h ▸ hx⟩
    split_ifs with h1 h2 <;> simp_all
  · have hne : A ≠ B := fun h ↦ hBA (h ▸ Subset.rfl)
    rw [Finset.sum_eq_zero (fun K _ ↦ by simp [hBA])]; split_ifs with h2 <;> simp_all
/-- Uniqueness of the Choquet–Möbius expansion in terms of extremal coverage functions. -/
theorem coverageCoeff_eq_of_sum_extremalCoverage {S : Type*} [Fintype S] {φ : Set S → ℝ}
    {c : {A : Set S // A.Nonempty} → ℝ}
    (hrep : ∀ X : Set S, φ X = ∑ B : {B : Set S // B.Nonempty}, c B * extremalCoverage B.1 X)
    (A : {A : Set S // A.Nonempty}) : c A = coverageCoeff φ A.1 := by
  classical
  rw [funext hrep]
  have hlin : ∀ s : Finset {B : Set S // B.Nonempty},
      coverageCoeff (fun X ↦ ∑ B ∈ s, c B * extremalCoverage B.1 X) A.1 =
        ∑ B ∈ s, c B * coverageCoeff (extremalCoverage B.1) A.1 := fun s ↦ by
    induction s using Finset.induction with
    | empty => simpa using coverageCoeff_smul 0 (fun _ : Set S ↦ (0 : ℝ)) A.1
    | insert B s hBs ih =>
      simp_rw [Finset.sum_insert hBs]; rw [coverageCoeff_add, coverageCoeff_smul, ih]
  rw [hlin Finset.univ, Finset.sum_congr rfl fun B _ ↦ show
      c B * coverageCoeff (extremalCoverage B.1) A.1 = if B = A then c A else 0 by
    rw [coverageCoeff_extremalCoverage B.2 A.2]
    if hBA : B = A then subst hBA; simp
    else simp [hBA, show A.1 ≠ B.1 from fun h ↦ hBA (Subtype.ext h.symm)]]; simp
lemma coverageCoeff_nonneg_of_forall_kAlt {S : Type*} [Fintype S] {φ : Set S → ℝ}
    (h : ∀ k : ℕ, 0 < k → SatisfiesKAlt φ k) {A : Set S} (hA : A.Nonempty) :
    0 ≤ coverageCoeff φ A := by
  classical
  let AF := A.toFinset; have hAF : (AF : Set S) = A := A.coe_toFinset
  let k := AF.card; have hk : 0 < k := Finset.card_pos.mpr (Set.toFinset_nonempty.mpr hA)
  let σ : Fin k ≃ ↥AF := AF.equivFin.symm
  let f : Fin k ↪ S := ⟨fun i ↦ (σ i : S), fun _ _ he ↦ σ.injective (Subtype.ext he)⟩
  let B : Fin k → Set S := fun i ↦ {f i}
  have hsum : kAltSum φ k (univ \ A) B = - coverageCoeff φ A := by
    conv_rhs => rw [← hAF, coverageCoeff_coe, neg_neg]
    rw [kAltSum_def]; refine Finset.sum_nbij (·.map f)
      (fun K _ ↦ Finset.mem_powerset.mpr fun x hx ↦ by
        rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩; exact (σ i).2)
      (fun _ _ _ _ hm ↦ Finset.map_inj.mp hm)
      (fun L hL ↦ ⟨L.preimage f f.injective.injOn, Finset.mem_univ _, by
        ext x; simp only [Finset.mem_map, Finset.mem_preimage]
        refine ⟨fun ⟨i, hi, h⟩ ↦ h ▸ hi, fun hxL ↦ ?_⟩
        have hxAF : x ∈ AF := Finset.mem_powerset.mp (Finset.mem_coe.mp hL) hxL
        have hfx : f (σ.symm ⟨x, hxAF⟩) = x := by change (σ (σ.symm ⟨x, hxAF⟩) : S) = x; simp
        exact ⟨σ.symm ⟨x, hxAF⟩, hfx.symm ▸ hxL, hfx⟩⟩)
      fun K _ ↦ Finset.card_map f ▸ congrArg ((-1 : ℝ) ^ K.card * φ ·)
        (by ext x; simp [B, hAF, eq_comm])
  linarith [satisfiesKAlt_iff.mp (h k hk) (univ \ A) B]
/-- Equivalence between finite coverage functions and nonnegatively Möbius-weighted sums. -/
theorem isCoverageFn_iff_coverageCoeff_nonneg {S : Type u} [Fintype S] {φ : Set S → ℝ} :
    IsCoverageFn φ ↔ φ ∅ = 0 ∧ ∀ A : Set S, A.Nonempty → 0 ≤ coverageCoeff φ A := by
  refine ⟨fun hφ ↦ ⟨hφ.map_empty, fun A hA ↦
      coverageCoeff_nonneg_of_forall_kAlt (fun _ hk ↦ hφ.satisfiesKAlt hk) hA⟩,
    fun ⟨h0, hnn⟩ ↦ (isCoverageFn_def _).mpr ⟨{A : Set S // A.Nonempty}, inferInstance,
      (fun s A ↦ s ∈ A.1), (fun A ↦ coverageCoeff φ A.1), (fun A ↦ hnn A.1 A.2), fun X ↦ ?_⟩⟩
  rw [sum_coverageCoeff_extremalCoverage h0 X, weightSum_def]
  refine Finset.sum_congr rfl fun A _ ↦ ?_; dsimp only
  if hXA : (X ∩ A.1).Nonempty then
    rcases hXA with ⟨s, hsX, hsA⟩
    rw [extremalCoverage_of_nonempty ⟨s, hsX, hsA⟩, mul_one,
      indicator_of_mem (show A ∈ {t : {A : Set S // A.Nonempty} | ∃ s ∈ X, s ∈ t.1} from
        ⟨s, hsX, hsA⟩)]
  else rw [extremalCoverage_of_disjoint (not_nonempty_iff_eq_empty.mp hXA), mul_zero,
    indicator_of_notMem (s := {t : {A : Set S // A.Nonempty} | ∃ s ∈ X, s ∈ t.1})
      fun ⟨s, hsX, hsA⟩ ↦ hXA ⟨s, hsX, hsA⟩]
/-- On finite `S`, $\varphi$ is coverage iff $\varphi(\emptyset) = 0$ and `($k$-Alt)` holds. -/
theorem isCoverageFn_iff_forall_kAlternating {S : Type u} [Finite S] {φ : Set S → ℝ} :
    IsCoverageFn φ ↔ φ ∅ = 0 ∧ ∀ k : ℕ, 0 < k → SatisfiesKAlt φ k := by
  cases nonempty_fintype S
  exact ⟨fun hφ ↦ ⟨hφ.map_empty, fun _ hk ↦ hφ.satisfiesKAlt hk⟩, fun ⟨h0, hk⟩ ↦
    isCoverageFn_iff_coverageCoeff_nonneg.mpr
      ⟨h0, fun _ ↦ coverageCoeff_nonneg_of_forall_kAlt hk⟩⟩
/-- On `(S, univ)` for finite `S`, `IsSetAlgCoverage univ φ` coincides with `IsCoverageFn φ`. -/
theorem isSetAlgCoverage_univ_iff {S : Type u} [Finite S] {φ : Set S → ℝ} :
    IsSetAlgCoverage univ φ ↔ IsCoverageFn φ := by
  rw [isSetAlgCoverage_iff, isCoverageFn_iff_forall_kAlternating]
  exact and_congr_right' (forall₂_congr fun _ _ ↦ by simp)
lemma coverageCoeff_nat_of_isIntValued {S : Type u} [Fintype S] {φ : Set S → ℝ}
    (hcov : IsCoverageFn φ) (hint : IsIntValued φ) {A : Set S} (hA : A.Nonempty) :
    ∃ n : ℕ, coverageCoeff φ A = n := by
  classical
  have hnn := (isCoverageFn_iff_coverageCoeff_nonneg.mp hcov).2 A hA
  choose g hg using isIntValued_iff.mp hint
  let z : ℤ := - ∑ K ∈ A.toFinset.powerset,
    (-1 : ℤ) ^ K.card * g ((univ \ (A.toFinset : Set S)) ∪ (K : Set S))
  have hz : coverageCoeff φ A = z := by
    rw [← A.coe_toFinset, coverageCoeff_coe]; dsimp only [z]; push_cast; congr 1
    exact Finset.sum_congr rfl fun K _ ↦ by rw [hg]
  exact ⟨z.toNat,
    by rw [hz, ← Int.cast_natCast, Int.toNat_of_nonneg (by exact_mod_cast hz ▸ hnn)]⟩
/-- Choquet's extreme-point characterization of normalized finite coverage functions. -/
theorem extremePoints_coverage_normalized {S : Type u} [Finite S] :
    {φ : Set S → ℝ | IsCoverageFn φ ∧ IsNormalized φ}.extremePoints ℝ =
      {extremalCoverage A | (A : Set S) (_ : A.Nonempty)} := by
  cases nonempty_fintype S; have : DecidableEq {B : Set S // B.Nonempty} := Classical.decEq _
  let C : Set (Set S → ℝ) := {φ | IsCoverageFn φ ∧ IsNormalized φ}
  have hsum_univ : ∀ φ ∈ C, ∑ B : {B : Set S // B.Nonempty}, coverageCoeff φ B.1 = 1 := by
    rintro φ ⟨hcov, hnorm⟩; have h1 := sum_coverageCoeff_extremalCoverage hcov.map_empty univ
    rw [isNormalized_iff.mp hnorm] at h1
    exact (Finset.sum_congr rfl fun B _ ↦ by
      rw [extremalCoverage_of_nonempty (by simpa using B.2), mul_one]).trans h1.symm
  have heq_ext : ∀ {φ} (hφ : φ ∈ C) (A₀ : {B : Set S // B.Nonempty}),
      (∀ B ∈ (Finset.univ : Finset {B : Set S // B.Nonempty}).erase A₀, coverageCoeff φ B.1 = 0) →
      φ = extremalCoverage A₀.1 := fun hφ A₀ hzero ↦ by
    have hs := hsum_univ _ hφ
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ A₀),
      Finset.sum_eq_zero hzero, add_zero] at hs
    ext X; rw [sum_coverageCoeff_extremalCoverage hφ.1.map_empty X,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ A₀),
      Finset.sum_eq_zero fun B hB ↦ by rw [hzero B hB, zero_mul], add_zero, hs, one_mul]
  ext φ; simp only [mem_extremePoints_iff_left, mem_ofPred_eq]
  refine ⟨fun ⟨hφC, hext⟩ ↦ ?_, fun ⟨A, hA, hφA⟩ ↦ hφA ▸ ?_⟩
  · have hsum1 := hsum_univ φ hφC
    have hnn : ∀ B : {B : Set S // B.Nonempty}, 0 ≤ coverageCoeff φ B.1 :=
      fun B ↦ (isCoverageFn_iff_coverageCoeff_nonneg.mp hφC.1).2 B.1 B.2
    obtain ⟨B₀, _, hB₀_pos⟩ := Finset.exists_lt_of_sum_lt
      (show ∑ _ : {B : Set S // B.Nonempty}, (0 : ℝ) < ∑ B, coverageCoeff φ B.1 by
        rw [Finset.sum_const_zero, hsum1]; exact zero_lt_one)
    refine ⟨B₀.1, B₀.2, ?_⟩; let t : ℝ := coverageCoeff φ B₀.1
    have ht_le : t ≤ 1 := hsum1 ▸ Finset.single_le_sum (fun B _ ↦ hnn B) (Finset.mem_univ B₀)
    have hadd := Finset.add_sum_erase Finset.univ
      (fun B : {B : Set S // B.Nonempty} ↦ coverageCoeff φ B.1) (Finset.mem_univ B₀)
    rcases eq_or_lt_of_le ht_le with ht_eq | ht_lt
    · exact (heq_ext hφC B₀ ((Finset.sum_eq_zero_iff_of_nonneg fun B _ ↦ hnn B).mp
        (by dsimp only [t] at ht_eq; linarith))).symm
    · let ψ : Set S → ℝ := fun X ↦ (1 - t)⁻¹ *
        ∑ B ∈ Finset.univ.erase B₀, coverageCoeff φ B.1 * extremalCoverage B.1 X
      have h1mt : 0 < 1 - t := sub_pos.mpr ht_lt
      have hψ_cov : IsCoverageFn ψ := isCoverageFn_iff_forall_kAlternating.mpr
        ⟨by simp [ψ], fun k hk ↦ satisfiesKAlt_iff.mpr fun A₀ D ↦ by
          rw [show kAltSum ψ k A₀ D = (1 - t)⁻¹ * ∑ B ∈ Finset.univ.erase B₀,
              coverageCoeff φ B.1 * kAltSum (extremalCoverage B.1) k A₀ D by
            simp only [kAltSum_def, ψ, Finset.mul_sum]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
          exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr h1mt.le)
            (Finset.sum_nonpos fun B _ ↦ mul_nonpos_of_nonneg_of_nonpos (hnn B)
              (satisfiesKAlt_iff.mp (satisfiesKAlt_extremalCoverage B.1 hk) A₀ D))⟩
      have hψ_norm : IsNormalized ψ := by
        rw [isNormalized_iff]; dsimp only [ψ]
        rw [(Finset.sum_congr rfl fun B _ ↦ by
          rw [extremalCoverage_of_nonempty (by simpa using B.2), mul_one]).trans
          (show ∑ B ∈ Finset.univ.erase B₀, coverageCoeff φ B.1 = 1 - t by
            dsimp only [t]; linarith), inv_mul_cancel₀ h1mt.ne']
      refine hext (extremalCoverage B₀.1)
        ⟨isCoverageFn_extremalCoverage B₀.1, isNormalized_extremalCoverage B₀.2⟩
        ψ ⟨hψ_cov, hψ_norm⟩ ⟨t, 1 - t, hB₀_pos, h1mt, by ring, ?_⟩
      ext X; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ψ]
      rw [← mul_assoc, mul_inv_cancel₀ h1mt.ne', one_mul,
        sum_coverageCoeff_extremalCoverage hφC.1.map_empty X,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ B₀)]
  · refine ⟨⟨isCoverageFn_extremalCoverage A, isNormalized_extremalCoverage hA⟩,
      fun φ₁ hφ₁ φ₂ hφ₂ ⟨a, b, ha, hb, _, hcomb⟩ ↦ heq_ext hφ₁ ⟨A, hA⟩ fun B hB ↦ ?_⟩
    have hc : a * coverageCoeff φ₁ B.1 + b * coverageCoeff φ₂ B.1 =
        coverageCoeff (extremalCoverage A) B.1 := by
      have h1 := congrArg (coverageCoeff · B.1) hcomb
      rwa [show (a • φ₁ + b • φ₂ : Set S → ℝ) = fun X ↦ a * φ₁ X + b * φ₂ X from rfl,
        coverageCoeff_add, coverageCoeff_smul, coverageCoeff_smul] at h1
    rw [coverageCoeff_extremalCoverage hA B.2] at hc; split_ifs at hc with heq
    · exact absurd (Subtype.ext heq) (Finset.ne_of_mem_erase hB)
    · nlinarith [(isCoverageFn_iff_coverageCoeff_nonneg.mp hφ₁.1).2 B.1 B.2,
        (isCoverageFn_iff_coverageCoeff_nonneg.mp hφ₂.1).2 B.1 B.2]
end CoverageAndChoquet

/-! ### 3. Tensor Products with Coverage Functions and Sharpness Counterexamples -/

section CoverageTensorProducts
universe u
variable {S₁ S₂ : Type*}

/-- Extremal factor $(\varphi_A \otimes \varphi_2)(X)$ via second-coordinate projection. -/
def extremalTensorProduct (A : Set S₁) (φ₂ : Set S₂ → ℝ) (X : Set (S₁ × S₂)) : ℝ :=
  φ₂ (proj₂ ((A ×ˢ univ) ∩ X))
lemma extremalTensorProduct_def (A : Set S₁) (φ₂ : Set S₂ → ℝ) :
    extremalTensorProduct A φ₂ = fun X ↦ φ₂ (proj₂ ((A ×ˢ univ) ∩ X)) := by rfl
@[simp] lemma extremalTensorProduct_apply (A : Set S₁) (φ₂ : Set S₂ → ℝ) (X : Set (S₁ × S₂)) :
    extremalTensorProduct A φ₂ X = φ₂ (proj₂ ((A ×ˢ univ) ∩ X)) := by rfl
/-- Möbius-weighted coverage tensor product of $\varphi_1$ and $\varphi_2$. -/
noncomputable def coverageTensorProduct [Fintype S₁] (φ₁ : Set S₁ → ℝ) (φ₂ : Set S₂ → ℝ)
    (X : Set (S₁ × S₂)) : ℝ :=
  ∑ A : {A : Set S₁ // A.Nonempty}, coverageCoeff φ₁ A.1 * extremalTensorProduct A.1 φ₂ X
lemma coverageTensorProduct_def [Fintype S₁] (φ₁ : Set S₁ → ℝ) (φ₂ : Set S₂ → ℝ) :
    coverageTensorProduct φ₁ φ₂ = fun X ↦ ∑ A : {A : Set S₁ // A.Nonempty},
      coverageCoeff φ₁ A.1 * extremalTensorProduct A.1 φ₂ X := by rfl
@[simp] lemma coverageTensorProduct_apply [Fintype S₁] (φ₁ : Set S₁ → ℝ) (φ₂ : Set S₂ → ℝ)
    (X : Set (S₁ × S₂)) : coverageTensorProduct φ₁ φ₂ X = ∑ A : {A : Set S₁ // A.Nonempty},
      coverageCoeff φ₁ A.1 * extremalTensorProduct A.1 φ₂ X := by rfl
private lemma proj₂_empty : proj₂ (∅ : Set (S₁ × S₂)) = ∅ := by ext y; simp
private lemma proj₂_cyl_inter_prod (A Y₁ : Set S₁) (Y₂ : Set S₂) :
    proj₂ ((A ×ˢ (univ : Set S₂)) ∩ (Y₁ ×ˢ Y₂)) =
      @ite (Set S₂) (Y₁ ∩ A).Nonempty (Classical.propDecidable _) Y₂ ∅ := by
  split_ifs with h
  · rcases h with ⟨x₀, hxY₁, hxA⟩; ext y
    simp only [mem_proj₂_iff, mem_inter_iff, mem_prod, mem_univ, and_true]
    exact ⟨fun ⟨_, _, _, hy⟩ ↦ hy, fun hy ↦ ⟨x₀, hxA, hxY₁, hy⟩⟩
  · ext y; simp only [mem_proj₂_iff, mem_inter_iff, mem_prod, mem_univ, and_true,
      mem_empty_iff_false, iff_false, not_exists]
    exact fun x ⟨hxA, hxY₁, _⟩ ↦ h ⟨x, hxY₁, hxA⟩
private lemma proj₂_cyl_inter_kAltUnion (A : Set S₁) {k : ℕ} (X₀ : Set (S₁ × S₂))
    (X : Fin k → Set (S₁ × S₂)) (K : Finset (Fin k)) :
    proj₂ ((A ×ˢ (univ : Set S₂)) ∩ (X₀ ∪ ⋃ i ∈ K, X i)) =
      proj₂ ((A ×ˢ univ) ∩ X₀) ∪ ⋃ i ∈ K, proj₂ ((A ×ˢ univ) ∩ X i) := by
  ext y; simp only [mem_proj₂_iff, mem_inter_iff, mem_prod, mem_univ, and_true, mem_union,
    mem_iUnion]
  exact ⟨fun ⟨x, hxA, hx⟩ ↦ hx.elim (fun h0 ↦ Or.inl ⟨x, hxA, h0⟩)
      fun ⟨i, hi, hxi⟩ ↦ Or.inr ⟨i, hi, x, hxA, hxi⟩,
    fun hy ↦ hy.elim (fun ⟨x, hxA, h0⟩ ↦ ⟨x, hxA, Or.inl h0⟩)
      fun ⟨i, hi, x, hxA, hxi⟩ ↦ ⟨x, hxA, Or.inr ⟨i, hi, hxi⟩⟩⟩
private lemma isTensorProduct_coverageTensorProduct [Fintype S₁] {φ₁ : Set S₁ → ℝ}
    {φ₂ : Set S₂ → ℝ} (hφ₁0 : φ₁ ∅ = 0) (hφ₂0 : φ₂ ∅ = 0) :
    IsTensorProduct (coverageTensorProduct φ₁ φ₂) φ₁ φ₂ := by
  rw [isTensorProduct_iff]; intro Y₁ Y₂
  rw [coverageTensorProduct_apply, sum_coverageCoeff_extremalCoverage hφ₁0 Y₁, Finset.sum_mul]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [extremalTensorProduct_apply, proj₂_cyl_inter_prod, mul_assoc]; congr 1; split_ifs with h
  · rw [extremalCoverage_of_nonempty h, one_mul]
  · rw [not_nonempty_iff_eq_empty] at h; rw [extremalCoverage_of_disjoint h, zero_mul, hφ₂0]
private lemma satisfiesKAlt_coverageTensorProduct [Fintype S₁] {φ₁ : Set S₁ → ℝ}
    {φ₂ : Set S₂ → ℝ} (hcov₁ : IsCoverageFn φ₁) {k : ℕ} (hφ₂ : SatisfiesKAlt φ₂ k) :
    SatisfiesKAlt (coverageTensorProduct φ₁ φ₂) k := by
  rw [satisfiesKAlt_iff]; intro X₀ X
  rw [show kAltSum (coverageTensorProduct φ₁ φ₂) k X₀ X =
      ∑ A : {A : Set S₁ // A.Nonempty}, coverageCoeff φ₁ A.1 *
        kAltSum φ₂ k (proj₂ ((A.1 ×ˢ univ) ∩ X₀)) (fun i ↦ proj₂ ((A.1 ×ˢ univ) ∩ X i)) by
    simp only [kAltSum_def, coverageTensorProduct_apply, extremalTensorProduct_apply,
      proj₂_cyl_inter_kAltUnion, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
  exact Finset.sum_nonpos fun A _ ↦
    mul_nonpos_of_nonneg_of_nonpos ((isCoverageFn_iff_coverageCoeff_nonneg.mp hcov₁).2 A.1 A.2)
      (satisfiesKAlt_iff.mp hφ₂ _ _)
/-- Coverage $\varphi_1$ over finite $S_1$ and $k$-alternating $\varphi_2$ admit a $k$-alternating
tensor product preserving integer-valuedness. -/
theorem exists_kAlternating_tensorProduct_of_coverage [Finite S₁]
    {k : ℕ} (hk : 0 < k) {φ₁ : Set S₁ → ℝ} {φ₂ : Set S₂ → ℝ}
    (hφ₁ : IsCoverageFn φ₁) (hφ₂ : IsKAlternating φ₂ k) :
    ∃ φ : Set (S₁ × S₂) → ℝ, IsKAlternating φ k ∧ IsTensorProduct φ φ₁ φ₂ ∧
      (IsIntValued φ₁ → IsIntValued φ₂ → IsIntValued φ) := by
  let _ := hk; cases nonempty_fintype S₁
  rcases isKAlternating_iff.mp hφ₂ with ⟨hφ₂_nn, hφ₂0, hφ₂_kalt⟩
  have hnn : ∀ A : {A : Set S₁ // A.Nonempty}, 0 ≤ coverageCoeff φ₁ A.1 :=
    fun A ↦ (isCoverageFn_iff_coverageCoeff_nonneg.mp hφ₁).2 A.1 A.2
  refine ⟨coverageTensorProduct φ₁ φ₂, isKAlternating_iff.mpr
      ⟨fun _ ↦ Finset.sum_nonneg fun A _ ↦ mul_nonneg (hnn A) (hφ₂_nn _),
        by simp [coverageTensorProduct_apply, proj₂_empty, hφ₂0],
        satisfiesKAlt_coverageTensorProduct hφ₁ hφ₂_kalt⟩,
    isTensorProduct_coverageTensorProduct hφ₁.map_empty hφ₂0,
    fun hint₁ hint₂ ↦ isIntValued_iff.mpr fun X ↦ ?_⟩
  choose c hc_eq using fun A : {A : Set S₁ // A.Nonempty} ↦
    coverageCoeff_nat_of_isIntValued hφ₁ hint₁ A.2
  choose g hg_eq using isIntValued_iff.mp hint₂
  refine ⟨∑ A : {A : Set S₁ // A.Nonempty}, (c A : ℤ) * g (proj₂ ((A.1 ×ˢ univ) ∩ X)), ?_⟩
  rw [coverageTensorProduct_apply]; push_cast
  exact Finset.sum_congr rfl fun A _ ↦ by rw [hc_eq A, extremalTensorProduct_apply, hg_eq]
/-- Coverage $\varphi_1$ over finite $S_1$ and monotone submodular $\varphi_2$ with
$\varphi_2(\emptyset) = 0$ admit a monotone submodular tensor product. -/
theorem exists_monotone_submodular_tensorProduct_of_coverage [Finite S₁]
    {φ₁ : Set S₁ → ℝ} {φ₂ : Set S₂ → ℝ} (hφ₁ : IsCoverageFn φ₁)
    (hmono₂ : Monotone φ₂) (hsub₂ : TauCeti.IsSubmodular φ₂) (hφ₂0 : φ₂ ∅ = 0) :
    ∃ φ : Set (S₁ × S₂) → ℝ,
      Monotone φ ∧ TauCeti.IsSubmodular φ ∧ φ ∅ = 0 ∧ IsTensorProduct φ φ₁ φ₂ := by
  obtain ⟨φ, hφ_k2, htp, _⟩ := exists_kAlternating_tensorProduct_of_coverage (by decide : 0 < 2)
    hφ₁ (isKAlternating_two_iff_polymatroid.mpr <|
      isPolymatroidSetFn_iff.mpr ⟨hφ₂0, hmono₂, hsub₂⟩)
  rcases isPolymatroidSetFn_iff.mp (isKAlternating_two_iff_polymatroid.mp hφ_k2) with ⟨h0, hm, hs⟩
  exact ⟨φ, hm, hs, h0, htp⟩
/-- Counterexample on `Fin 2` showing the necessity of $\varphi_2(\emptyset) = 0$. -/
theorem not_exists_tensorProduct_of_coverage_when_empty_ne_zero :
    let φ₁ : Set (Fin 2) → ℝ := extremalCoverage univ
    let φ₂ : Set (Fin 2) → ℝ := fun Y ↦ (Y.ncard : ℝ) + 1
    IsCoverageFn φ₁ ∧ (∀ Y, 0 < φ₂ Y) ∧ Monotone φ₂ ∧ TauCeti.IsSubmodular φ₂ ∧
      ¬ ∃ φ : Set (Fin 2 × Fin 2) → ℝ, IsTensorProduct φ φ₁ φ₂ := by
  dsimp only; refine ⟨isCoverageFn_extremalCoverage univ, fun _ ↦ by positivity,
    fun X Y hXY ↦ add_le_add_left (Nat.cast_le.mpr (ncard_le_ncard hXY Y.toFinite)) 1,
    (TauCeti.isSubmodular_def _).mpr fun X Y ↦ ?_, fun ⟨φ, htp⟩ ↦ ?_⟩
  · have hr : ((X ∪ Y).ncard : ℝ) + ((X ∩ Y).ncard : ℝ) = (X.ncard : ℝ) + (Y.ncard : ℝ) := by
      exact_mod_cast ncard_union_add_ncard_inter X Y X.toFinite Y.toFinite
    linarith
  · rw [isTensorProduct_iff] at htp; have h1 := htp ∅ univ; have h2 := htp univ ∅
    rw [show ((∅ : Set (Fin 2)) ×ˢ (univ : Set (Fin 2))) = univ ×ˢ ∅ by simp,
      extremalCoverage_empty_right, zero_mul] at h1
    rw [extremalCoverage_of_nonempty (by simp), ncard_empty] at h2; linarith
private lemma eq_cases_fin_two (X : Set (Fin 2)) : X = ∅ ∨ X = {0} ∨ X = {1} ∨ X = univ := by
  by_cases h0 : (0 : Fin 2) ∈ X <;> by_cases h1 : (1 : Fin 2) ∈ X
  exacts [.inr (.inr (.inr (by ext x; fin_cases x <;> simp [h0, h1]))),
    .inr (.inl (by ext x; fin_cases x <;> simp [h0, h1])),
    .inr (.inr (.inl (by ext x; fin_cases x <;> simp [h0, h1]))),
    .inl (by ext x; fin_cases x <;> simp [h0, h1])]
/-- Without monotonicity of $\varphi_2$, a coverage function and a nonnegative submodular function
with $\varphi_2(\emptyset) = 0$ need not admit a submodular tensor product. -/
theorem not_exists_submodular_tensorProduct_coverage_cut :
    let φ₁ : Set (Fin 2) → ℝ := extremalCoverage univ
    let φ₂ : Set (Fin 2) → ℝ := fun Y ↦ if Y.ncard = 1 then 1 else 0
    IsCoverageFn φ₁ ∧ (∀ Y, 0 ≤ φ₂ Y) ∧ φ₂ ∅ = 0 ∧ TauCeti.IsSubmodular φ₂ ∧ ¬ Monotone φ₂ ∧
      ¬ ∃ φ : Set (Fin 2 × Fin 2) → ℝ, TauCeti.IsSubmodular φ ∧ IsTensorProduct φ φ₁ φ₂ := by
  dsimp only
  have hc0 : ({(0 : Fin 2)} : Set (Fin 2)).ncard = 1 := ncard_singleton 0
  have hc1 : ({(1 : Fin 2)} : Set (Fin 2)).ncard = 1 := ncard_singleton 1
  have hcu : (univ : Set (Fin 2)).ncard = 2 := by simp
  refine ⟨isCoverageFn_extremalCoverage univ, fun _ ↦ by split_ifs <;> norm_num, by simp, ?_,
    fun hmono ↦ by
      have h := hmono (subset_univ {(0 : Fin 2)}); dsimp only at h; rw [hc0, hcu] at h
      norm_num at h, fun ⟨φ, hsub, htp⟩ ↦ ?_⟩
  · rw [TauCeti.isSubmodular_def]; intro X Y
    have hu01 : ({(0 : Fin 2)} ∪ {1} : Set (Fin 2)) = univ := by ext x; fin_cases x <;> simp
    have hi01 : ({(0 : Fin 2)} ∩ {1} : Set (Fin 2)) = ∅ := by ext x; fin_cases x <;> simp
    rcases eq_cases_fin_two X with rfl | rfl | rfl | rfl <;>
      rcases eq_cases_fin_two Y with rfl | rfl | rfl | rfl <;>
      simp [hc0, hc1, hcu, hu01, union_comm {(1 : Fin 2)} {0}, hi01, inter_comm {(1 : Fin 2)} {0}]
  · rw [TauCeti.isSubmodular_def] at hsub; rw [isTensorProduct_iff] at htp
    let W : Set (Fin 2 × Fin 2) := {(0, 0), (0, 1), (1, 0)}
    have eqP (P Q : Set (Fin 2 × Fin 2)) (h : ∀ i j : Fin 2, (i, j) ∈ P ↔ (i, j) ∈ Q := by
        intro i j; fin_cases i <;> fin_cases j <;> simp [W]) : P = Q := by ext ⟨i, j⟩; exact h i j
    have hle1 := hsub {(0, 0), (0, 1)} {(0, 0), (1, 0)}; have hle2 := hsub W {(1, 0), (1, 1)}
    rw [eqP ({(0, 0), (0, 1)} ∪ {(0, 0), (1, 0)}) W,
      eqP ({(0, 0), (0, 1)} ∩ {(0, 0), (1, 0)}) ({0} ×ˢ {0}),
      eqP {(0, 0), (0, 1)} ({0} ×ˢ univ), eqP {(0, 0), (1, 0)} (univ ×ˢ {0}),
      htp, htp, htp, extremalCoverage_of_nonempty (by simp),
      extremalCoverage_of_nonempty (by simp), hc0, hcu] at hle1
    rw [eqP (W ∪ {(1, 0), (1, 1)}) (univ ×ˢ univ), eqP (W ∩ {(1, 0), (1, 1)}) ({1} ×ˢ {0}),
      eqP {(1, 0), (1, 1)} ({1} ×ˢ univ),
      htp, htp, htp, extremalCoverage_of_nonempty (by simp), hc0, hcu] at hle2
    norm_num at hle1 hle2; linarith
/-- Any two coverage functions over finite ground sets admit a coverage tensor product. -/
theorem exists_coverage_tensorProduct [Finite S₁] [Finite S₂]
    {φ₁ : Set S₁ → ℝ} {φ₂ : Set S₂ → ℝ} (hφ₁ : IsCoverageFn φ₁) (hφ₂ : IsCoverageFn φ₂) :
    ∃ φ : Set (S₁ × S₂) → ℝ, IsCoverageFn φ ∧ IsTensorProduct φ φ₁ φ₂ := by
  cases nonempty_fintype S₁
  exact ⟨coverageTensorProduct φ₁ φ₂, isCoverageFn_iff_forall_kAlternating.mpr
    ⟨by simp [coverageTensorProduct_apply, proj₂_empty, hφ₂.map_empty],
      fun _ hk ↦ satisfiesKAlt_coverageTensorProduct hφ₁ (hφ₂.satisfiesKAlt hk)⟩,
    isTensorProduct_coverageTensorProduct hφ₁.map_empty hφ₂.map_empty⟩
/-- The rank function of the uniform matroid $U_{2,3}$ on `Fin 3` is not a coverage function. -/
theorem not_isCoverageFn_unif_two_three :
    ¬ IsCoverageFn (fun X : Set (Fin 3) ↦ ((Matroid.unif 2 3).rk X : ℝ)) := by
  intro hcov
  have h3 := satisfiesKAlt_iff.mp (hcov.satisfiesKAlt (by decide : 0 < 3)) ∅ (fun i : Fin 3 ↦ {i})
  rw [kAltSum_def] at h3; simp_rw [show ∀ K : Finset (Fin 3),
      ((Matroid.unif 2 3).rk (∅ ∪ ⋃ i ∈ K, ({i} : Set (Fin 3))) : ℝ) = (min K.card 2 : ℕ) from
    fun K ↦ by rw [show (∅ ∪ ⋃ i ∈ K, ({i} : Set (Fin 3))) = (K : Set (Fin 3)) by ext x; simp,
      Matroid.unif_rk_eq, ncard_coe_finset]] at h3
  have hr : (∑ K : Finset (Fin 3), (-1 : ℝ) ^ K.card * (min K.card 2 : ℕ)) = 1 := by
    exact_mod_cast
      (by decide : (∑ K : Finset (Fin 3), (-1 : ℤ) ^ K.card * (min K.card 2 : ℕ)) = 1)
  linarith
/-- Every unit-capacity finite partition matroid has a coverage rank function. -/
theorem isCoverageFn_partitionMatroid_unit {α ι : Type u} [Finite ι]
    (E : Set α) (P : ι → Set α) (hP : Pairwise (Disjoint on P)) :
    IsCoverageFn (fun X : Set α ↦ ((Matroid.partitionMatroid E P (fun _ ↦ 1) hP).rk X : ℝ)) := by
  cases nonempty_fintype ι; classical
  let M := Matroid.partitionMatroid E P (fun _ ↦ 1) hP
  refine (isCoverageFn_def _).mpr ⟨ι, inferInstance, (fun x i ↦ x ∈ E ∧ x ∈ P i), (fun _ ↦ 1),
    fun _ ↦ zero_le_one, fun X ↦ ?_⟩
  let N : Finset ι := Finset.univ.filter fun i ↦ ∃ x ∈ X, x ∈ E ∧ x ∈ P i
  rw [show {i : ι | ∃ x ∈ X, x ∈ E ∧ x ∈ P i} = (N : Set ι) by ext i; simp [N],
    weightSum_coe_finset, Finset.sum_const, nsmul_eq_mul, mul_one]
  suffices hrk : M.rk X = N.card by exact_mod_cast hrk
  have heRk : M.eRk X = N.card := by
    refine le_antisymm (Matroid.eRk_le_iff.mpr fun I hIX hI ↦ ?_) ?_
    · rcases Matroid.partitionMatroid_indep_iff.mp hI with ⟨hIE, hIU, hcap⟩
      have hsub : I ⊆ ⋃ i ∈ N, I ∩ P i := fun x hxI ↦ let ⟨i, hxP⟩ := mem_iUnion.mp (hIU hxI)
        mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ i, x, hIX hxI, hIE hxI, hxP⟩)
          ⟨hxI, hxP⟩
      have hbi : ∀ S : Finset ι, (⋃ i ∈ S, I ∩ P i).encard ≤ S.card := fun S ↦ by
        induction S using Finset.induction with
        | empty => simp
        | insert a S ha ih =>
          rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem ha, Nat.cast_add,
            Nat.cast_one]
          exact (encard_union_le _ _).trans
            (by rw [add_comm]; exact add_le_add ih (by simpa using hcap a))
      exact (encard_mono hsub).trans (hbi N)
    · choose f hf using fun i : ↥N ↦ (Finset.mem_filter.mp i.2).2
      have hfinj : Function.Injective f := fun i j hij ↦ by
        by_contra hne; exact (hP (show i.1 ≠ j.1 from fun h ↦ hne (Subtype.ext h))).le_bot
          ⟨(hf i).2.2, hij ▸ (hf j).2.2⟩
      refine Matroid.le_eRk_iff.mpr ⟨range f, by rintro _ ⟨i, rfl⟩; exact (hf i).1,
        Matroid.partitionMatroid_indep_iff.mpr ⟨by rintro _ ⟨i, rfl⟩; exact (hf i).2.1,
          by rintro _ ⟨i, rfl⟩; exact mem_iUnion.mpr ⟨i.1, (hf i).2.2⟩, fun k ↦ ?_⟩,
        by rw [hfinj.encard_range]; simp⟩
      rw [Nat.cast_one, encard_le_one_iff]; rintro _ _ ⟨⟨i, rfl⟩, hiP⟩ ⟨⟨j, rfl⟩, hjP⟩
      have hik : i.1 = k := by by_contra hne; exact (hP hne).le_bot ⟨(hf i).2.2, hiP⟩
      have hjk : j.1 = k := by by_contra hne; exact (hP hne).le_bot ⟨(hf j).2.2, hjP⟩
      exact congrArg f (Subtype.ext (hik.trans hjk.symm))
  rw [Matroid.rk_def, heRk, ENat.toNat_natCast]
end CoverageTensorProducts
end Papers.arxiv_2411_02197
