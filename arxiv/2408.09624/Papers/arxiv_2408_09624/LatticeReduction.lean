module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zehua Lai, Lek-Heng Lim, Yucong Liu,
   "Attention is a smoothed cubic spline", arXiv:2408.09624 (v1),
   https://arxiv.org/abs/2408.09624v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.PierceBirkhoff
public import PaperLib.NumericalAnalysis.Approximation.SemialgebraicSpline

import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Lattice Inclusion–Exclusion and `(n + 1)`-Ary Affine Reduction (`arXiv:2408.09624v1`, Section 4.1)

This module supplies the combinatorial-geometric reduction used in the proof of Theorem
`thm:relulinear` (Arora, Basu, Mianjy, and Mukherjee, 2018):

1. **Min–max lattice inclusion–exclusion (`inf'_eq_alternating_sum_sup'`,
   `sup'_eq_alternating_sum_inf'`)**: dual identities expressing finite minima and maxima over
   `(ℝ, ≤)` as alternating sums over nonempty subsets.
2. **Radon / linear-dependence cancellation (`exists_radon_sets_of_card_ge`)**: any `≥ n + 2`
   affine functionals on `ℝ^n` split into disjoint nonempty subsets `A, B` with
   `max_{j ∈ A} a_j(x) ≥ min_{j ∈ B} a_j(x)` for all `x ∈ ℝ^n`.
3. **`(n + 1)`-ary max-affine decomposition (`isSemialgebraicSpline_one_isLinCombSmallMax`)**:
   every degree-`1` semialgebraic spline `ℓ : (Fin n → ℝ) → ℝ` is a finite linear combination of
   maxima of at most `n + 1` affine functionals.
-/

@[expose] public section

namespace Papers.arxiv_2408_09624

open NumericalAnalysis PaperLib.NumericalAnalysis

/-- Min–max lattice inclusion–exclusion identity on `(ℝ, ≤)`: for any nonempty finite index set
`T`, `min_{t ∈ T} y_t = ∑_{∅ ≠ U ⊆ T} (-1)^{|U| + 1} max_{u ∈ U} y_u`. -/
theorem inf'_eq_alternating_sum_sup' {ι : Type*}
    {T : Finset ι} (hT : T.Nonempty) (y : ι → ℝ) :
    T.inf' hT y =
      ∑ U ∈ T.powerset.filter Finset.Nonempty,
        if hU : U.Nonempty then (-1 : ℝ) ^ (U.card + 1) * U.sup' hU y else 0 := by
  classical
  induction T using Finset.induction_on generalizing y with
  | empty => exact absurd hT Finset.not_nonempty_empty
  | @insert a S ha ih =>
    by_cases hS : S.Nonempty
    · rw [Finset.inf'_insert (H := hS)]
      have hsplit : (insert a S).powerset.filter Finset.Nonempty =
          (S.powerset.filter Finset.Nonempty) ∪
            insert {a} ((S.powerset.filter Finset.Nonempty).image (insert a)) := by
        ext U
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_union,
          Finset.mem_insert, Finset.mem_image]
        constructor
        · rintro ⟨hUS, hUne⟩
          by_cases haU : a ∈ U
          · right
            by_cases hUa : U = {a}
            · exact Or.inl hUa
            · right
              refine ⟨U.erase a, ⟨?_, ?_⟩, Finset.insert_erase haU⟩
              · intro z hz
                rcases Finset.mem_insert.mp (hUS (Finset.mem_of_mem_erase hz)) with hza | hzS
                · exact absurd hza (Finset.ne_of_mem_erase hz)
                · exact hzS
              · rcases hUne with ⟨z, hz⟩
                by_cases hza : z = a
                · subst z
                  by_contra hemp
                  rw [Finset.not_nonempty_iff_eq_empty] at hemp
                  apply hUa
                  ext w
                  simp only [Finset.mem_singleton]
                  refine ⟨fun hw ↦ ?_, fun hw ↦ hw ▸ haU⟩
                  by_contra hwa
                  have : w ∈ U.erase a := Finset.mem_erase.mpr ⟨hwa, hw⟩
                  rw [hemp] at this
                  exact Finset.notMem_empty w this
                · exact ⟨z, Finset.mem_erase.mpr ⟨hza, hz⟩⟩
          · left
            refine ⟨fun z hz ↦ ?_, hUne⟩
            rcases Finset.mem_insert.mp (hUS hz) with rfl | hzS
            · exact absurd hz haU
            · exact hzS
        · rintro (⟨hUS, hUne⟩ | rfl | ⟨V, ⟨hVS, _⟩, rfl⟩)
          · exact ⟨hUS.trans (Finset.subset_insert a S), hUne⟩
          · exact ⟨Finset.singleton_subset_iff.mpr (Finset.mem_insert_self a S),
              Finset.singleton_nonempty a⟩
          · exact ⟨Finset.insert_subset_insert a hVS, Finset.insert_nonempty a V⟩
      have hdisj : Disjoint (S.powerset.filter Finset.Nonempty)
          (insert {a} ((S.powerset.filter Finset.Nonempty).image (insert a))) := by
        rw [Finset.disjoint_left]
        intro U hU1 hU2
        have hUS : U ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hU1).1
        simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter] at hU2
        rcases hU2 with rfl | ⟨V, _, rfl⟩
        · exact ha (hUS (Finset.mem_singleton_self a))
        · exact ha (hUS (Finset.mem_insert_self a V))
      have hnotmem : ({a} : Finset ι) ∉
          (S.powerset.filter Finset.Nonempty).image (insert a) := by
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_powerset, not_exists, not_and]
        rintro V ⟨hVS, hVne⟩ hVeq
        rcases hVne with ⟨z, hz⟩
        have hz_in : z ∈ insert a V := Finset.mem_insert_of_mem hz
        have hza : z = a := by simpa [hVeq] using hz_in
        exact ha (hza ▸ hVS hz)
      have hinj : Set.InjOn (insert a) (S.powerset.filter Finset.Nonempty : Set (Finset ι)) := by
        intro V₁ hV₁ V₂ hV₂ hEq
        have haV₁ : a ∉ V₁ := fun h ↦ ha (Finset.mem_powerset.mp (Finset.mem_filter.mp hV₁).1 h)
        have haV₂ : a ∉ V₂ := fun h ↦ ha (Finset.mem_powerset.mp (Finset.mem_filter.mp hV₂).1 h)
        ext z
        by_cases hza : z = a
        · subst z; simp [haV₁, haV₂]
        · have hmem := Finset.ext_iff.mp hEq z
          simpa [hza] using hmem
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_insert hnotmem, Finset.sum_image hinj]
      have hsingle : (if h : ({a} : Finset ι).Nonempty then
          (-1 : ℝ) ^ (({a} : Finset ι).card + 1) * ({a} : Finset ι).sup' h y else 0) = y a := by
        simp [Finset.singleton_nonempty]
      have himg : (∑ V ∈ S.powerset.filter Finset.Nonempty,
          if h : (insert a V).Nonempty then
            (-1 : ℝ) ^ ((insert a V).card + 1) * (insert a V).sup' h y
          else 0) =
          -(∑ V ∈ S.powerset.filter Finset.Nonempty,
            if hV : V.Nonempty then
              (-1 : ℝ) ^ (V.card + 1) * V.sup' hV (fun u ↦ max (y a) (y u))
            else 0) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun V hV ↦ ?_
        have hVS : V ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hV).1
        have hVne : V.Nonempty := (Finset.mem_filter.mp hV).2
        have haV : a ∉ V := fun h ↦ ha (hVS h)
        simp only [Finset.insert_nonempty, hVne, ↓reduceDIte, Finset.card_insert_of_notMem haV,
          Finset.sup'_insert]
        have hsup_eq : max (y a) (V.sup' hVne y) = V.sup' hVne (fun u ↦ max (y a) (y u)) := by
          refine le_antisymm ?_ ?_
          · refine max_le ?_ ?_
            · rcases hVne with ⟨u₀, hu₀⟩
              exact (le_max_left (y a) (y u₀)).trans
                (Finset.le_sup' (fun u ↦ max (y a) (y u)) hu₀)
            · refine Finset.sup'_le hVne _ fun u hu ↦ ?_
              exact (le_max_right (y a) (y u)).trans
                (Finset.le_sup' (fun w ↦ max (y a) (y w)) hu)
          · refine Finset.sup'_le hVne _ fun u hu ↦ ?_
            exact max_le_max_left (y a) (Finset.le_sup' y hu)
        rw [hsup_eq, pow_succ]
        ring
      rw [hsingle, himg, ← ih hS y, ← ih hS (fun u ↦ max (y a) (y u))]
      have hmin_eq : S.inf' hS (fun u ↦ max (y a) (y u)) = max (y a) (S.inf' hS y) := by
        refine le_antisymm ?_ ?_
        · rcases Finset.exists_mem_eq_inf' hS y with ⟨u₀, hu₀, hmin_u₀⟩
          exact (Finset.inf'_le (fun u ↦ max (y a) (y u)) hu₀).trans (by rw [← hmin_u₀])
        · refine max_le ?_ ?_
          · refine Finset.le_inf' hS _ fun u _ ↦ le_max_left _ _
          · refine Finset.le_inf' hS _ fun u hu ↦ ?_
            exact (Finset.inf'_le y hu).trans (le_max_right _ _)
      rw [hmin_eq]
      by_cases hle : y a ≤ S.inf' hS y
      · rw [min_eq_left hle, max_eq_right hle]; ring
      · push Not at hle
        rw [min_eq_right hle.le, max_eq_left hle.le]; ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      subst S
      have hpow : (insert a (∅ : Finset ι)).powerset.filter Finset.Nonempty = {{a}} := by
        ext U
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
        constructor
        · rintro ⟨hU, hUne⟩
          rcases hUne with ⟨z, hz⟩
          have hza : z = a := by simpa using hU hz
          subst z
          ext w
          simp only [Finset.mem_singleton]
          exact ⟨fun hw ↦ by simpa using hU hw, fun hw ↦ hw ▸ hz⟩
        · rintro rfl
          exact ⟨Finset.Subset.refl _, Finset.singleton_nonempty a⟩
      rw [hpow, Finset.sum_singleton]
      simp [Finset.singleton_nonempty]

/-- Dual max–min lattice inclusion–exclusion identity on `(ℝ, ≤)`. -/
theorem sup'_eq_alternating_sum_inf' {ι : Type*}
    {T : Finset ι} (hT : T.Nonempty) (y : ι → ℝ) :
    T.sup' hT y =
      ∑ U ∈ T.powerset.filter Finset.Nonempty,
        if hU : U.Nonempty then (-1 : ℝ) ^ (U.card + 1) * U.inf' hU y else 0 := by
  classical
  have h := inf'_eq_alternating_sum_sup' hT (fun i ↦ -y i)
  have hneg_lhs : -(T.inf' hT (fun i ↦ -y i)) = T.sup' hT y := by
    refine le_antisymm ?_ ?_
    · rw [neg_le]
      refine Finset.le_inf' hT _ fun i hi ↦ ?_
      rw [neg_le, neg_neg]
      exact Finset.le_sup' y hi
    · refine Finset.sup'_le hT _ fun i hi ↦ ?_
      rw [le_neg]
      exact Finset.inf'_le (fun r ↦ -y r) hi
  rw [← hneg_lhs, h, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  by_cases hU : U.Nonempty
  · simp only [hU, ↓reduceDIte]
    have hneg_sup : -(U.sup' hU (fun i ↦ -y i)) = U.inf' hU y := by
      refine le_antisymm ?_ ?_
      · refine Finset.le_inf' hU _ fun i hi ↦ ?_
        rw [neg_le]
        exact Finset.le_sup' (fun r ↦ -y r) hi
      · rw [le_neg]
        refine Finset.sup'_le hU _ fun i hi ↦ ?_
        rw [le_neg, neg_neg]
        exact Finset.inf'_le y hi
    rw [← hneg_sup]
    ring
  · simp [hU]

/-- Predicate that `f : (Fin n → ℝ) → ℝ` is a finite real linear combination of maxima of at most
`n + 1` affine functionals on `Fin n → ℝ`. -/
def IsLinCombSmallMax (n : ℕ) (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ (K : ℕ) (c : Fin K → ℝ) (m : Fin K → ℕ)
    (a : ∀ k : Fin K, Fin (m k + 1) → (Fin n → ℝ) →ᵃ[ℝ] ℝ),
    (∀ k, m k + 1 ≤ n + 1) ∧
    ∀ x : Fin n → ℝ, f x =
      ∑ k : Fin K, c k * Finset.univ.sup' Finset.univ_nonempty (fun j ↦ a k j x)

private lemma isLinCombSmallMax_zero (n : ℕ) : IsLinCombSmallMax n (fun _ ↦ 0) :=
  ⟨0, Fin.elim0, Fin.elim0, fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k, fun _ ↦ by simp⟩

private lemma isLinCombSmallMax_smul {n : ℕ} (r : ℝ) {f : (Fin n → ℝ) → ℝ}
    (hf : IsLinCombSmallMax n f) : IsLinCombSmallMax n (fun x ↦ r * f x) := by
  rcases hf with ⟨K, c, m, a, hm, hrep⟩
  refine ⟨K, fun k ↦ r * c k, m, a, hm, fun x ↦ ?_⟩
  dsimp only
  rw [hrep x, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma isLinCombSmallMax_neg {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : IsLinCombSmallMax n f) : IsLinCombSmallMax n (fun x ↦ -f x) := by
  simpa using isLinCombSmallMax_smul (-1) hf

private lemma isLinCombSmallMax_add {n : ℕ} {f g : (Fin n → ℝ) → ℝ}
    (hf : IsLinCombSmallMax n f) (hg : IsLinCombSmallMax n g) :
    IsLinCombSmallMax n (fun x ↦ f x + g x) := by
  rcases hf with ⟨K₁, c₁, m₁, a₁, hm₁, hrep₁⟩
  rcases hg with ⟨K₂, c₂, m₂, a₂, hm₂, hrep₂⟩
  let m' : Fin (K₁ + K₂) → ℕ := Fin.append m₁ m₂
  let a' : ∀ k : Fin (K₁ + K₂), Fin (m' k + 1) → (Fin n → ℝ) →ᵃ[ℝ] ℝ :=
    Fin.addCases
      (motive := fun k ↦ Fin (m' k + 1) → (Fin n → ℝ) →ᵃ[ℝ] ℝ)
      (fun k₁ j ↦ a₁ k₁ (j.cast (by simp [m', Fin.append_left])))
      (fun k₂ j ↦ a₂ k₂ (j.cast (by simp [m', Fin.append_right])))
  refine ⟨K₁ + K₂, Fin.append c₁ c₂, m', a',
    fun k ↦ Fin.addCases (fun k₁ ↦ by simpa [m', Fin.append_left] using hm₁ k₁)
      (fun k₂ ↦ by simpa [m', Fin.append_right] using hm₂ k₂) k,
    fun x ↦ ?_⟩
  dsimp only
  rw [hrep₁ x, hrep₂ x, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    simp only [Fin.append_left, a', Fin.addCases_left]
    congr 1
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
      let j' : Fin (m' (Fin.castAdd K₂ k₁) + 1) := j.cast (by simp [m', Fin.append_left])
      exact Finset.le_sup' (fun r ↦ a₁ k₁ (r.cast (by simp [m', Fin.append_left])) x)
        (Finset.mem_univ j')
    · refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
      exact Finset.le_sup' (fun r ↦ a₁ k₁ r x) (Finset.mem_univ _)
  · refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    simp only [Fin.append_right, a', Fin.addCases_right]
    congr 1
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
      let j' : Fin (m' (Fin.natAdd K₁ k₂) + 1) := j.cast (by simp [m', Fin.append_right])
      exact Finset.le_sup' (fun r ↦ a₂ k₂ (r.cast (by simp [m', Fin.append_right])) x)
        (Finset.mem_univ j')
    · refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
      exact Finset.le_sup' (fun r ↦ a₂ k₂ r x) (Finset.mem_univ _)

private lemma isLinCombSmallMax_sum {n : ℕ} {ι : Type*} (S : Finset ι)
    (f : ι → (Fin n → ℝ) → ℝ) (hf : ∀ i ∈ S, IsLinCombSmallMax n (f i)) :
    IsLinCombSmallMax n (fun x ↦ ∑ i ∈ S, f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using isLinCombSmallMax_zero n
  | @insert a S' ha ih =>
    have hrew : (fun x : Fin n → ℝ ↦ ∑ i ∈ insert a S', f i x) =
        fun x ↦ f a x + ∑ i ∈ S', f i x := by
      funext x
      exact Finset.sum_insert ha
    rw [hrew]
    exact isLinCombSmallMax_add (hf a (Finset.mem_insert_self a S'))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma exists_radon_sets_of_card_ge {n : ℕ} {ι : Type*}
    (U : Finset ι) (hUcard : n + 2 ≤ U.card) (a : ι → (Fin n → ℝ) →ᵃ[ℝ] ℝ) :
    ∃ (A B : Finset ι) (hAne : A.Nonempty), B.Nonempty ∧
      A ⊆ U ∧ B ⊆ U ∧ Disjoint A B ∧
      ∀ x : Fin n → ℝ, ∃ b₀ ∈ B, a b₀ x ≤ A.sup' hAne (fun j ↦ a j x) := by
  classical
  let v : U → Fin (n + 1) → ℝ := fun u ↦
    Fin.cases (1 : ℝ) (fun i : Fin n ↦ (a u.1).linear (Pi.single i 1))
  have hnot_lin : ¬ LinearIndependent ℝ v := by
    intro hlin
    let toLin : (U → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) :=
      { toFun := fun c k ↦ ∑ u : U, c u * v u k
        map_add' := fun c₁ c₂ ↦ by
          ext k; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun r c ↦ by
          ext k; simp [mul_assoc, Finset.mul_sum] }
    let toLinFinsupp : (U →₀ ℝ) →ₗ[ℝ] (Fin (n + 1) →₀ ℝ) :=
      { toFun := fun c ↦ Finsupp.equivFunOnFinite.symm (toLin (Finsupp.equivFunOnFinite c))
        map_add' := fun c₁ c₂ ↦ by ext k; simp [toLin, add_mul, Finset.sum_add_distrib]
        map_smul' := fun r c ↦ by ext k; simp [toLin, mul_assoc, Finset.mul_sum] }
    have hle : Fintype.card U ≤ Fintype.card (Fin (n + 1)) := by
      refine card_le_of_injective' ℝ toLinFinsupp ?_
      intro c₁ c₂ h
      have h' : toLin (Finsupp.equivFunOnFinite c₁) = toLin (Finsupp.equivFunOnFinite c₂) :=
        Finsupp.equivFunOnFinite.symm.injective h
      have hlin' := Fintype.linearIndependent_iff.mp hlin
        (Finsupp.equivFunOnFinite c₁ - Finsupp.equivFunOnFinite c₂) (by
          ext k
          have hk := congrFun h' k
          simp only [toLin, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib] at hk ⊢
          exact sub_eq_zero.mpr hk)
      ext u
      exact sub_eq_zero.mp (hlin' u)
    rw [Fintype.card_coe, Fintype.card_fin] at hle
    omega
  rw [Fintype.not_linearIndependent_iff] at hnot_lin
  rcases hnot_lin with ⟨w, hw_lin, u₀, hwu₀⟩
  let c : ι → ℝ := fun j ↦ if hj : j ∈ U then w ⟨j, hj⟩ else 0
  have hc_U : ∑ j ∈ U, c j = 0 := by
    have h1 : ∑ j ∈ U, c j = ∑ u : U, w u := by
      rw [← Finset.sum_coe_sort U]
      refine Finset.sum_congr rfl fun u _ ↦ by simp [c, u.2]
    have h2 := congrFun hw_lin 0
    simpa [v, h1] using h2
  have hc_lin : ∑ j ∈ U, c j • (a j).linear = 0 := by
    refine LinearMap.ext fun vec ↦ ?_
    have hx : vec = ∑ i : Fin n, vec i • Pi.single i (1 : ℝ) := by
      ext r; simp [Finset.sum_apply, Pi.single_apply]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
    have h1 : ∀ j ∈ U, c j * (a j).linear vec =
        ∑ i : Fin n, vec i * (c j * (a j).linear (Pi.single i 1)) := by
      intro j _
      conv_lhs => rw [hx]
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul]
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← Finset.mul_sum]
    have hi2 := congrFun hw_lin i.succ
    have hsum_i : ∑ j ∈ U, c j * (a j).linear (Pi.single i 1) =
        ∑ u : U, w u * (a u.1).linear (Pi.single i 1) := by
      rw [← Finset.sum_coe_sort U]
      refine Finset.sum_congr rfl fun u _ ↦ by simp [c, u.2]
    rw [hsum_i]
    have hhi : (∑ u : U, w u * (a u.1).linear (Pi.single i 1)) = 0 := by
      simpa [v] using hi2
    rw [hhi, mul_zero]
  have hc_ne : ∃ j ∈ U, c j ≠ 0 :=
    ⟨u₀.1, u₀.2, by simp [c, u₀.2, hwu₀]⟩
  let β : ℝ := ∑ j ∈ U, c j * a j 0
  let sgn : ℝ := if 0 ≤ β then 1 else -1
  let d : ι → ℝ := fun j ↦ sgn * c j
  have hd_sum : ∑ j ∈ U, d j = 0 := by
    simp only [d, ← Finset.mul_sum, hc_U, mul_zero]
  have hd_lin : ∑ j ∈ U, d j • (a j).linear = 0 := by
    simp only [d, mul_smul, ← Finset.smul_sum, hc_lin, smul_zero]
  have hd_const : 0 ≤ ∑ j ∈ U, d j * a j 0 := by
    have hrew : ∑ j ∈ U, d j * a j 0 = sgn * β := by
      simp only [d, β, mul_assoc, ← Finset.mul_sum]
    rw [hrew]
    dsimp only [sgn]
    split_ifs with hβ <;> linarith
  have hd_ne : ∃ j ∈ U, d j ≠ 0 := by
    rcases hc_ne with ⟨j, hj, hcj⟩
    refine ⟨j, hj, ?_⟩
    dsimp only [d, sgn]
    split_ifs <;> simp [hcj]
  let A : Finset ι := U.filter (fun j ↦ 0 < d j)
  let B : Finset ι := U.filter (fun j ↦ d j < 0)
  have hAU : A ⊆ U := Finset.filter_subset _ _
  have hBU : B ⊆ U := Finset.filter_subset _ _
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro j hjA hjB
    linarith [(Finset.mem_filter.mp hjA).2, (Finset.mem_filter.mp hjB).2]
  have hsplit_sum : ∑ j ∈ U, d j = (∑ j ∈ A, d j) + (∑ j ∈ B, d j) := by
    have hU_eq : U = (A ∪ B) ∪ U.filter (fun j ↦ d j = 0) := by
      ext j
      simp only [A, B, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hj
        rcases lt_trichotomy (d j) 0 with hlt | heq | hgt
        · exact Or.inl (Or.inr ⟨hj, hlt⟩)
        · exact Or.inr ⟨hj, heq⟩
        · exact Or.inl (Or.inl ⟨hj, hgt⟩)
      · rintro ((⟨hj, _⟩ | ⟨hj, _⟩) | ⟨hj, _⟩) <;> exact hj
    have hdisj0 : Disjoint (A ∪ B) (U.filter (fun j ↦ d j = 0)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      have h0 := (Finset.mem_filter.mp hj2).2
      rcases Finset.mem_union.mp hj1 with hjA | hjB
      · linarith [(Finset.mem_filter.mp hjA).2]
      · linarith [(Finset.mem_filter.mp hjB).2]
    conv_lhs => rw [hU_eq]
    rw [Finset.sum_union hdisj0, Finset.sum_union hAB]
    have hzero : ∑ j ∈ U.filter (fun j ↦ d j = 0), d j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ (Finset.mem_filter.mp hj).2
    linarith
  have hAB_sum_eq : ∑ j ∈ A, d j = ∑ j ∈ B, (-d j) := by
    rw [Finset.sum_neg_distrib]
    linarith [hd_sum, hsplit_sum]
  have hAne : A.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hA0 : ∑ j ∈ A, d j = 0 := by simp [hemp]
    have hB0 : ∑ j ∈ B, (-d j) = 0 := by linarith
    rcases hd_ne with ⟨j, hjU, hdj⟩
    rcases lt_trichotomy (d j) 0 with hlt | heq | hgt
    · have hjB : j ∈ B := Finset.mem_filter.mpr ⟨hjU, hlt⟩
      have hle := Finset.single_le_sum (f := fun r ↦ -d r)
        (fun r hr ↦ by linarith [(Finset.mem_filter.mp hr).2]) hjB
      linarith
    · exact hdj heq
    · have hjA : j ∈ A := Finset.mem_filter.mpr ⟨hjU, hgt⟩
      rw [hemp] at hjA
      exact Finset.notMem_empty j hjA
  have hBne : B.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hB0 : ∑ j ∈ B, (-d j) = 0 := by simp [hemp]
    rcases hAne with ⟨j, hjA⟩
    have hle := Finset.single_le_sum (f := d)
      (fun r hr ↦ le_of_lt (Finset.mem_filter.mp hr).2) hjA
    linarith [(Finset.mem_filter.mp hjA).2, hAB_sum_eq]
  refine ⟨A, B, hAne, hBne, hAU, hBU, hAB, fun x ↦ ?_⟩
  let S : ℝ := ∑ j ∈ A, d j
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun j hj ↦ (Finset.mem_filter.mp hj).2) hAne
  have haff_rel : ∑ j ∈ U, d j * a j x = ∑ j ∈ U, d j * a j 0 := by
    have h1 : ∀ j, a j x = (a j).linear x + a j 0 := fun j ↦ by
      have hm := (a j).map_vadd 0 x
      rw [vadd_eq_add, add_zero] at hm
      exact hm
    simp_rw [h1, mul_add, Finset.sum_add_distrib]
    have hlin_x : ∑ j ∈ U, d j * (a j).linear x = 0 := by
      have heval := LinearMap.congr_fun hd_lin x
      simpa [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using heval
    linarith
  have hsplit_a : ∑ j ∈ U, d j * a j x =
      (∑ j ∈ A, d j * a j x) + (∑ j ∈ B, d j * a j x) := by
    have hU_eq : U = (A ∪ B) ∪ U.filter (fun j ↦ d j = 0) := by
      ext j
      simp only [A, B, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hj
        rcases lt_trichotomy (d j) 0 with hlt | heq | hgt
        · exact Or.inl (Or.inr ⟨hj, hlt⟩)
        · exact Or.inr ⟨hj, heq⟩
        · exact Or.inl (Or.inl ⟨hj, hgt⟩)
      · rintro ((⟨hj, _⟩ | ⟨hj, _⟩) | ⟨hj, _⟩) <;> exact hj
    have hdisj0 : Disjoint (A ∪ B) (U.filter (fun j ↦ d j = 0)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      have h0 := (Finset.mem_filter.mp hj2).2
      rcases Finset.mem_union.mp hj1 with hjA | hjB
      · linarith [(Finset.mem_filter.mp hjA).2]
      · linarith [(Finset.mem_filter.mp hjB).2]
    conv_lhs => rw [hU_eq]
    rw [Finset.sum_union hdisj0, Finset.sum_union hAB]
    have hzero : ∑ j ∈ U.filter (fun j ↦ d j = 0), d j * a j x = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
    linarith
  have hAB_ineq : ∑ j ∈ B, (-d j) * a j x ≤ ∑ j ∈ A, d j * a j x := by
    simp only [neg_mul, Finset.sum_neg_distrib]
    linarith [hd_const, haff_rel, hsplit_a]
  have hA_le_sup : ∑ j ∈ A, d j * a j x ≤ S * A.sup' hAne (fun j ↦ a j x) := by
    calc ∑ j ∈ A, d j * a j x
        ≤ ∑ j ∈ A, d j * A.sup' hAne (fun r ↦ a r x) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun r ↦ a r x) hj)
            (le_of_lt (Finset.mem_filter.mp hj).2)
      _ = S * A.sup' hAne (fun r ↦ a r x) := (Finset.sum_mul _ _ _).symm
  by_contra hnone
  push Not at hnone
  have hB_gt : S * A.sup' hAne (fun r ↦ a r x) < ∑ j ∈ B, (-d j) * a j x := by
    calc S * A.sup' hAne (fun r ↦ a r x)
        = (∑ j ∈ B, (-d j)) * A.sup' hAne (fun r ↦ a r x) := by rw [← hAB_sum_eq]
      _ = ∑ j ∈ B, (-d j) * A.sup' hAne (fun r ↦ a r x) := Finset.sum_mul _ _ _
      _ < ∑ j ∈ B, (-d j) * a j x := by
          refine Finset.sum_lt_sum_of_nonempty hBne fun j hj ↦ ?_
          have hneg_pos : 0 < -d j := by linarith [(Finset.mem_filter.mp hj).2]
          exact mul_lt_mul_of_pos_left (hnone j hj) hneg_pos
  linarith

private lemma finset_sup'_isLinCombSmallMax {n : ℕ} {ι : Type*}
    (U : Finset ι) (hU : U.Nonempty) (a : ι → (Fin n → ℝ) →ᵃ[ℝ] ℝ) :
    IsLinCombSmallMax n (fun x ↦ U.sup' hU (fun j ↦ a j x)) := by
  classical
  induction hcard : U.card using Nat.strong_induction_on generalizing U a with
  | ind c ih =>
    by_cases hle : c ≤ n + 1
    · let e := U.equivFin
      have hUpos : 0 < U.card := Finset.card_pos.mpr hU
      refine ⟨1, fun _ ↦ 1, fun _ ↦ U.card - 1,
        fun _ j ↦ a (e.symm (j.cast (Nat.sub_add_cancel hUpos))).1,
        fun _ ↦ by dsimp only; omega, fun x ↦ ?_⟩
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul]
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le hU _ fun u hu ↦ ?_
        let j : Fin (U.card - 1 + 1) := (e ⟨u, hu⟩).cast (Nat.sub_add_cancel hUpos).symm
        refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ j))
        have h : e.symm (j.cast (Nat.sub_add_cancel hUpos)) = ⟨u, hu⟩ := by simp [j]
        rw [h]
      · refine Finset.sup'_le _ _ fun j _ ↦ ?_
        exact Finset.le_sup' (fun u ↦ a u x) (e.symm _).2
    · push Not at hle
      let a' : ι → (Fin n → ℝ) →ᵃ[ℝ] ℝ := fun j ↦ -a j
      rcases exists_radon_sets_of_card_ge U (by omega) a' with
        ⟨A, B, hAne, hBne, hAU, hBU, hAB, hradon⟩
      let ℱ : Finset (Finset ι) :=
        (U.powerset.filter Finset.Nonempty).filter (fun V ↦ ¬ A ⊆ V)
      have hterm_ih : ∀ V ∈ ℱ,
          IsLinCombSmallMax n (fun x ↦
            if hV : V.Nonempty then (-1 : ℝ) ^ (V.card + 1) * V.sup' hV (fun j ↦ a' j x)
            else 0) := by
        intro V hV
        have hVmem := (Finset.mem_filter.mp hV).1
        have hnotA := (Finset.mem_filter.mp hV).2
        have hVU : V ⊆ U := Finset.mem_powerset.mp (Finset.mem_filter.mp hVmem).1
        have hVne : V.Nonempty := (Finset.mem_filter.mp hVmem).2
        have hVlt : V.card < c := by
          rw [← hcard]
          refine Finset.card_lt_card ⟨hVU, fun hUV ↦ hnotA (hAU.trans hUV)⟩
        have hihV := ih V.card hVlt V hVne a' rfl
        have hrew : (fun x : Fin n → ℝ ↦
              if h : V.Nonempty then (-1 : ℝ) ^ (V.card + 1) * V.sup' h (fun j ↦ a' j x) else 0) =
            fun x ↦ (-1 : ℝ) ^ (V.card + 1) * V.sup' hVne (fun j ↦ a' j x) := by
          funext x; simp [hVne]
        rw [hrew]
        exact isLinCombSmallMax_smul _ hihV
      have hsum_lc := isLinCombSmallMax_sum ℱ _ hterm_ih
      have hinf_eq : (fun x : Fin n → ℝ ↦ U.inf' hU (fun j ↦ a' j x)) =
          fun x ↦ ∑ V ∈ ℱ,
            if hV : V.Nonempty then (-1 : ℝ) ^ (V.card + 1) * V.sup' hV (fun j ↦ a' j x)
            else 0 := by
        funext x
        rw [inf'_eq_alternating_sum_sup' hU]
        let 𝒢 : Finset (Finset ι) :=
          (U.powerset.filter Finset.Nonempty).filter (fun V ↦ A ⊆ V)
        have hpart : U.powerset.filter Finset.Nonempty = 𝒢 ∪ ℱ := by
          ext V; simp only [𝒢, ℱ, Finset.mem_union, Finset.mem_filter]; tauto
        have hdisj : Disjoint 𝒢 ℱ := by
          rw [Finset.disjoint_left]
          intro V hG hF; exact (Finset.mem_filter.mp hF).2 (Finset.mem_filter.mp hG).2
        rw [hpart, Finset.sum_union hdisj]
        rcases hradon x with ⟨b₀, hb₀B, hb₀_le⟩
        have hb₀U : b₀ ∈ U := hBU hb₀B
        have hb₀A : b₀ ∉ A := fun h ↦ Finset.disjoint_left.mp hAB h hb₀B
        let 𝒢₀ : Finset (Finset ι) := 𝒢.filter (fun V ↦ b₀ ∉ V)
        let 𝒢₁ : Finset (Finset ι) := 𝒢.filter (fun V ↦ b₀ ∈ V)
        have h𝒢_split : 𝒢 = 𝒢₀ ∪ 𝒢₁ := by
          ext V; simp only [𝒢₀, 𝒢₁, Finset.mem_union, Finset.mem_filter]; tauto
        have h𝒢_disj : Disjoint 𝒢₀ 𝒢₁ := by
          rw [Finset.disjoint_left]
          intro V h0 h1; exact (Finset.mem_filter.mp h0).2 (Finset.mem_filter.mp h1).2
        have h𝒢₁_img : 𝒢₁ = 𝒢₀.image (insert b₀) := by
          ext V
          simp only [𝒢₀, 𝒢₁, 𝒢, Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
          constructor
          · rintro ⟨⟨⟨hVU, _⟩, hAV⟩, hb₀V⟩
            refine ⟨V.erase b₀, ⟨⟨⟨(Finset.erase_subset _ _).trans hVU,
              hAne.mono (fun z hz ↦ Finset.mem_erase.mpr ⟨fun h ↦ hb₀A (h ▸ hz), hAV hz⟩)⟩,
              fun z hz ↦ Finset.mem_erase.mpr ⟨fun h ↦ hb₀A (h ▸ hz), hAV hz⟩⟩,
              Finset.notMem_erase b₀ V⟩, Finset.insert_erase hb₀V⟩
          · rintro ⟨W, ⟨⟨⟨hWU, _⟩, hAW⟩, _⟩, rfl⟩
            exact ⟨⟨⟨Finset.insert_subset hb₀U hWU, Finset.insert_nonempty b₀ W⟩,
              hAW.trans (Finset.subset_insert b₀ W)⟩, Finset.mem_insert_self b₀ W⟩
        have hinj : Set.InjOn (insert b₀) (𝒢₀ : Set (Finset ι)) := by
          intro V₁ hV₁ V₂ hV₂ hEq
          have hb₁ : b₀ ∉ V₁ := (Finset.mem_filter.mp hV₁).2
          have hb₂ : b₀ ∉ V₂ := (Finset.mem_filter.mp hV₂).2
          ext z
          by_cases hzb : z = b₀
          · subst z; simp [hb₁, hb₂]
          · have hmem := Finset.ext_iff.mp hEq z
            simpa [hzb] using hmem
        have h𝒢_zero : (∑ V ∈ 𝒢,
            if hV : V.Nonempty then (-1 : ℝ) ^ (V.card + 1) * V.sup' hV (fun j ↦ a' j x)
            else 0) = 0 := by
          rw [h𝒢_split, Finset.sum_union h𝒢_disj, h𝒢₁_img, Finset.sum_image hinj,
            ← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun V hV ↦ ?_
          have hVmem := (Finset.mem_filter.mp hV).1
          have hb₀V : b₀ ∉ V := (Finset.mem_filter.mp hV).2
          have hVne : V.Nonempty := (Finset.mem_filter.mp (Finset.mem_filter.mp hVmem).1).2
          have hAV : A ⊆ V := (Finset.mem_filter.mp hVmem).2
          have hsup_ins : (insert b₀ V).sup' (Finset.insert_nonempty b₀ V) (fun j ↦ a' j x) =
              V.sup' hVne (fun j ↦ a' j x) := by
            rw [Finset.sup'_insert, max_eq_right]
            exact hb₀_le.trans (Finset.sup'_le hAne _ fun z hz ↦
              Finset.le_sup' (fun r ↦ a' r x) (hAV hz))
          simp only [hVne, Finset.insert_nonempty, ↓reduceDIte, Finset.card_insert_of_notMem hb₀V,
            hsup_ins, pow_succ]
          ring
        rw [h𝒢_zero, zero_add]
      have hsup_neg : (fun x : Fin n → ℝ ↦ U.sup' hU (fun j ↦ a j x)) =
          fun x ↦ -(U.inf' hU (fun j ↦ a' j x)) := by
        funext x
        refine le_antisymm ?_ ?_
        · refine Finset.sup'_le hU _ fun j hj ↦ ?_
          rw [le_neg]
          have h := Finset.inf'_le (fun r ↦ a' r x) hj
          simp only [a', FunLike.coe_neg, Pi.neg_apply] at h
          exact h
        · rw [neg_le]
          refine Finset.le_inf' hU _ fun j hj ↦ ?_
          rw [neg_le]
          have h := Finset.le_sup' (fun r ↦ a r x) hj
          simp only [a', FunLike.coe_neg, Pi.neg_apply]
          rw [neg_neg]
          exact h
      rw [hsup_neg]
      simp_rw [congrFun hinf_eq]
      exact isLinCombSmallMax_neg hsum_lc

private lemma finset_inf'_isLinCombSmallMax {n : ℕ} {ι : Type*}
    (U : Finset ι) (hU : U.Nonempty) (a : ι → (Fin n → ℝ) →ᵃ[ℝ] ℝ) :
    IsLinCombSmallMax n (fun x ↦ U.inf' hU (fun j ↦ a j x)) := by
  have hrew : (fun x : Fin n → ℝ ↦ U.inf' hU (fun j ↦ a j x)) =
      fun x ↦ -(U.sup' hU (fun j ↦ (-a j) x)) := by
    funext x
    refine le_antisymm ?_ ?_
    · rw [le_neg]
      refine Finset.sup'_le hU _ fun j hj ↦ ?_
      rw [le_neg]
      have h := Finset.inf'_le (fun r ↦ a r x) hj
      simp only [FunLike.coe_neg, Pi.neg_apply]
      rw [neg_neg]
      exact h
    · refine Finset.le_inf' hU _ fun j hj ↦ ?_
      rw [neg_le]
      have h := Finset.le_sup' (fun r ↦ (-a r) x) hj
      simp only [FunLike.coe_neg, Pi.neg_apply] at h
      exact h
  rw [hrew]
  exact isLinCombSmallMax_neg (finset_sup'_isLinCombSmallMax U hU (fun j ↦ -a j))

private lemma inf'_product_isLinCombSmallMax {n m p : ℕ}
    (I : Finset (Fin (m + 1))) (hI : I.Nonempty)
    (a : Fin (m + 1) → Fin (p + 1) → (Fin n → ℝ) →ᵃ[ℝ] ℝ) :
    IsLinCombSmallMax n (fun x ↦
      (I ×ˢ (Finset.univ : Finset (Fin (p + 1)))).inf'
        (hI.product Finset.univ_nonempty) (fun ij ↦ a ij.1 ij.2 x)) :=
  finset_inf'_isLinCombSmallMax _ (hI.product Finset.univ_nonempty) (fun ij ↦ a ij.1 ij.2)

private noncomputable def linearMvPolyToAffine {n : ℕ}
    (p : MvPolynomial (Fin n) ℝ) : (Fin n → ℝ) →ᵃ[ℝ] ℝ :=
  let c₀ := MvPolynomial.eval 0 p
  let lin : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ ∑ s : Fin n, (MvPolynomial.eval (Pi.single s 1) p - c₀) * x s
      map_add' := fun x y ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r x ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ by ring }
  lin.toAffineMap + AffineMap.const ℝ (Fin n → ℝ) c₀

private lemma eval_linearMvPolyToAffine {n : ℕ}
    (p : MvPolynomial (Fin n) ℝ) (hp : p.totalDegree ≤ 1) (x : Fin n → ℝ) :
    MvPolynomial.eval x p = linearMvPolyToAffine p x := by
  dsimp only [linearMvPolyToAffine]
  change MvPolynomial.eval x p =
    (∑ s : Fin n, (MvPolynomial.eval (Pi.single s 1) p - MvPolynomial.eval 0 p) * x s) +
      MvPolynomial.eval 0 p
  rw [p.as_sum]
  simp only [map_sum, MvPolynomial.eval_monomial]
  have hterm : ∀ s ∈ p.support,
      (p.coeff s * s.prod fun r e ↦ x r ^ e) =
        (p.coeff s * s.prod fun r e ↦ (0 : Fin n → ℝ) r ^ e) +
          ∑ q : Fin n, ((p.coeff s * s.prod fun r e ↦
              (Pi.single (M := fun _ : Fin n ↦ ℝ) q (1 : ℝ)) r ^ e) -
            (p.coeff s * s.prod fun r e ↦ (0 : Fin n → ℝ) r ^ e)) * x q := by
    intro s hs
    have hsdeg : ∑ z ∈ s.support, s z ≤ 1 := (MvPolynomial.le_totalDegree hs).trans hp
    by_cases hs0 : s = 0
    · subst hs0; simp
    · rcases Finsupp.support_nonempty_iff.mpr hs0 with ⟨q₀, hq₀⟩
      have hsq₀_pos : 1 ≤ s q₀ := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hq₀)
      have hsq₀_eq : s q₀ = 1 := by
        have hle : s q₀ ≤ ∑ z ∈ s.support, s z :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hq₀
        omega
      have hsingle : s = Finsupp.single q₀ 1 := by
        ext r
        by_cases hr : r = q₀
        · subst hr; simp [hsq₀_eq]
        · have hsr : s r = 0 := by
            by_contra hne
            have hr_mem : r ∈ s.support := Finsupp.mem_support_iff.mpr hne
            have hsub : ({q₀, r} : Finset (Fin n)) ⊆ s.support := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl <;> assumption
            have hsum_ge : s q₀ + s r ≤ ∑ z ∈ s.support, s z := by
              calc s q₀ + s r = ∑ z ∈ ({q₀, r} : Finset (Fin n)), s z := by
                    rw [Finset.sum_pair (Ne.symm hr)]
                _ ≤ ∑ z ∈ s.support, s z := Finset.sum_le_sum_of_subset hsub
            omega
          simp [Finsupp.single_eq_of_ne hr, hsr]
      subst hsingle
      rw [Finsupp.prod_single_index (by simp), pow_one]
      have h0 : (Finsupp.single q₀ 1).prod (fun r e ↦ (0 : Fin n → ℝ) r ^ e) = 0 := by
        rw [Finsupp.prod_single_index (by simp), Pi.zero_apply, pow_one]
      rw [h0, mul_zero, zero_add, Finset.sum_eq_single q₀]
      · simp
      · intro q _ hq
        rw [Finsupp.prod_single_index (by simp), pow_one,
          Pi.single_eq_of_ne (Ne.symm hq) (M := fun _ : Fin n ↦ ℝ)]
        ring
      · intro hq₀_not
        exact absurd (Finset.mem_univ q₀) hq₀_not
  calc ∑ s ∈ p.support, p.coeff s * s.prod (fun r e ↦ x r ^ e)
      = ∑ s ∈ p.support,
          ((p.coeff s * s.prod fun r e ↦ (0 : Fin n → ℝ) r ^ e) +
            ∑ q : Fin n, ((p.coeff s * s.prod fun r e ↦
                (Pi.single (M := fun _ : Fin n ↦ ℝ) q (1 : ℝ)) r ^ e) -
              (p.coeff s * s.prod fun r e ↦ (0 : Fin n → ℝ) r ^ e)) * x q) :=
        Finset.sum_congr rfl hterm
    _ = (∑ q : Fin n, ((∑ s ∈ p.support, p.coeff s * s.prod fun r e ↦
            (Pi.single (M := fun _ : Fin n ↦ ℝ) q (1 : ℝ)) r ^ e) -
          (∑ s ∈ p.support, p.coeff s * s.prod fun r e ↦
            (0 : Fin n → ℝ) r ^ e)) * x q) +
        (∑ s ∈ p.support, p.coeff s * s.prod fun r e ↦ (0 : Fin n → ℝ) r ^ e) := by
        rw [Finset.sum_add_distrib, add_comm]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [← Finset.sum_mul, Finset.sum_sub_distrib]

private lemma maxMin_eq_alternating_sum_inf' {n m p : ℕ}
    (a : Fin (m + 1) → Fin (p + 1) → (Fin n → ℝ) →ᵃ[ℝ] ℝ) (x : Fin n → ℝ) :
    (Finset.univ.sup' Finset.univ_nonempty fun i : Fin (m + 1) ↦
      Finset.univ.inf' Finset.univ_nonempty fun j : Fin (p + 1) ↦ a i j x) =
      ∑ I ∈ (Finset.univ : Finset (Fin (m + 1))).powerset.filter Finset.Nonempty,
        if hI : I.Nonempty then
          (-1 : ℝ) ^ (I.card + 1) *
            (I ×ˢ (Finset.univ : Finset (Fin (p + 1)))).inf'
              (hI.product Finset.univ_nonempty) (fun ij ↦ a ij.1 ij.2 x)
        else 0 := by
  rw [sup'_eq_alternating_sum_inf' Finset.univ_nonempty]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  by_cases hI : I.Nonempty
  · simp only [hI, ↓reduceDIte]
    congr 1
    refine le_antisymm ?_ ?_
    · refine Finset.le_inf' (hI.product Finset.univ_nonempty) _ fun ij hij ↦ ?_
      rcases Finset.mem_product.mp hij with ⟨hiI, hjU⟩
      exact (Finset.inf'_le _ hiI).trans (Finset.inf'_le (fun j ↦ a ij.1 j x) hjU)
    · refine Finset.le_inf' hI _ fun i hiI ↦ ?_
      refine Finset.le_inf' Finset.univ_nonempty _ fun j hjU ↦ ?_
      have hij : (i, j) ∈ I ×ˢ (Finset.univ : Finset (Fin (p + 1))) :=
        Finset.mem_product.mpr ⟨hiI, hjU⟩
      exact Finset.inf'_le (fun ij : Fin (m + 1) × Fin (p + 1) ↦ a ij.1 ij.2 x) hij
  · simp [hI]

/-- Every degree-`1` semialgebraic spline `ℓ : (Fin n → ℝ) → ℝ` is a finite linear combination
of maxima of at most `n + 1` affine functionals (`\label{thm:relulinear}`, `(n + 1)`-ary
max-affine decomposition). -/
theorem isSemialgebraicSpline_one_isLinCombSmallMax {n : ℕ}
    {ℓ : (Fin n → ℝ) → ℝ} (hℓ : IsSemialgebraicSpline 1 ℓ) :
    IsLinCombSmallMax n ℓ := by
  rcases isSemialgebraicSpline_one_exists_max_min_linear hℓ with ⟨m, p, ξ, hξdeg, hξeq⟩
  let a : Fin (m + 1) → Fin (p + 1) → (Fin n → ℝ) →ᵃ[ℝ] ℝ :=
    fun i j ↦ linearMvPolyToAffine (ξ i j)
  have hℓ_ie : ℓ = fun x ↦
      ∑ I ∈ (Finset.univ : Finset (Fin (m + 1))).powerset.filter Finset.Nonempty,
        if hI : I.Nonempty then
          (-1 : ℝ) ^ (I.card + 1) *
            (I ×ˢ (Finset.univ : Finset (Fin (p + 1)))).inf'
              (hI.product Finset.univ_nonempty) (fun ij ↦ a ij.1 ij.2 x)
        else 0 := by
    funext x
    rw [hξeq x, ← maxMin_eq_alternating_sum_inf' a x]
    refine Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ ?_
    refine Finset.inf'_congr Finset.univ_nonempty rfl fun j _ ↦ ?_
    exact eval_linearMvPolyToAffine (ξ i j) (hξdeg i j) x
  rw [hℓ_ie]
  refine isLinCombSmallMax_sum _ _ fun I _ ↦ ?_
  by_cases hI : I.Nonempty
  · have hrew : (fun x : Fin n → ℝ ↦
        if h : I.Nonempty then
          (-1 : ℝ) ^ (I.card + 1) *
            (I ×ˢ (Finset.univ : Finset (Fin (p + 1)))).inf'
              (h.product Finset.univ_nonempty) (fun ij ↦ a ij.1 ij.2 x)
        else 0) =
        fun x ↦ (-1 : ℝ) ^ (I.card + 1) *
          (I ×ˢ (Finset.univ : Finset (Fin (p + 1)))).inf'
            (hI.product Finset.univ_nonempty) (fun ij ↦ a ij.1 ij.2 x) := by
      funext x; simp [hI]
    rw [hrew]
    exact isLinCombSmallMax_smul _ (inf'_product_isLinCombSmallMax I hI a)
  · have hrew : (fun x : Fin n → ℝ ↦
        if h : I.Nonempty then
          (-1 : ℝ) ^ (I.card + 1) *
            (I ×ˢ (Finset.univ : Finset (Fin (p + 1)))).inf'
              (h.product Finset.univ_nonempty) (fun ij ↦ a ij.1 ij.2 x)
        else 0) = fun _ ↦ 0 := by
      funext x; simp [hI]
    rw [hrew]
    exact isLinCombSmallMax_zero n

end Papers.arxiv_2408_09624
