module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Aurzada, Leif Döring, Helmut H.
   Pitters, "Occupation times and areas derived from random sampling", arXiv:2406.09886,
   https://arxiv.org/abs/2406.09886, DOI: https://doi.org/10.1214/25-aihp1561. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_09886.SphericalCoordinates
public import Papers.arxiv_2406_09886.SphericalUniform
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Probability.Distributions.UniformSphere
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Uniform.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Cyclic Ordering and Shift-Invariant Distances on $\mathbb{S}^{d-1}$

Formalization of the relative-angle cyclic ordering `(V_0, …, V_m)` on $\mathbb{S}^{d-1}$ and
the repaired general-dimension (`d ≥ 2`) form of Proposition
`prop:cyclically_exchangeable_distances` (cyclic shift invariance of the ordered points, Gram
matrix `(⟪V_i, V_j⟫)`, and consecutive geodesic distances) from Aurzada–Döring–Pitters
(`arXiv:2406.09886`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Metric Set Finset Real TauCeti TauCeti.Probability
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2406_09886

local notation:max "Euc " d:arg => EuclideanSpace ℝ (Fin d)
local notation:max "Sph " d:arg => sphere (0 : EuclideanSpace ℝ (Fin d)) 1

/-! ### Relative-angle cyclic ordering and cyclic shift invariance (`d ≥ 2`) -/

section SphericalCyclicOrder

/-- Relative angle `(β - α) mod 2π` in `[0, 2π)` for `α, β ∈ [0, 2π)`. -/
noncomputable def relAngleModTwoPi (α β : ℝ) : ℝ :=
  if α ≤ β then β - α else β - α + 2 * Real.pi

theorem relAngleModTwoPi_def (α β : ℝ) :
    relAngleModTwoPi α β = if α ≤ β then β - α else β - α + 2 * Real.pi := rfl

theorem relAngleModTwoPi_mem_Ico {α β : ℝ} (hα : α ∈ Set.Ico 0 (2 * Real.pi))
    (hβ : β ∈ Set.Ico 0 (2 * Real.pi)) : relAngleModTwoPi α β ∈ Set.Ico 0 (2 * Real.pi) := by
  unfold relAngleModTwoPi; split_ifs <;>
    exact ⟨by linarith [hα.1, hα.2, hβ.1, hβ.2], by linarith [hα.1, hα.2, hβ.1, hβ.2]⟩

theorem relAngleModTwoPi_pos_iff {α β : ℝ} (hα : α ∈ Set.Ico 0 (2 * Real.pi))
    (hβ : β ∈ Set.Ico 0 (2 * Real.pi)) : 0 < relAngleModTwoPi α β ↔ α ≠ β := by
  unfold relAngleModTwoPi; split_ifs with h
  · exact ⟨fun h' ↦ ne_of_lt (by linarith), fun h' ↦ sub_pos.mpr (lt_of_le_of_ne h h')⟩
  · exact ⟨fun _ ↦ ne_of_gt (not_le.mp h), fun _ ↦ by linarith [hβ.1, hα.2]⟩

theorem relAngleModTwoPi_inj {α β₁ β₂ : ℝ} (h1 : β₁ ∈ Set.Ico 0 (2 * Real.pi))
    (h2 : β₂ ∈ Set.Ico 0 (2 * Real.pi)) (h : relAngleModTwoPi α β₁ = relAngleModTwoPi α β₂) :
    β₁ = β₂ := by unfold relAngleModTwoPi at h; split_ifs at h <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem relAngleModTwoPi_relAngle {a b c : ℝ} (ha : a ∈ Set.Ico 0 (2 * Real.pi))
    (hb : b ∈ Set.Ico 0 (2 * Real.pi)) (hc : c ∈ Set.Ico 0 (2 * Real.pi)) :
    relAngleModTwoPi (relAngleModTwoPi a b) (relAngleModTwoPi a c) = relAngleModTwoPi b c := by
  unfold relAngleModTwoPi; split_ifs <;> linarith [ha.1, ha.2, hb.1, hb.2, hc.1, hc.2]

/-- Relative-angle cyclic ordering `(V_0, …, V_m)` of `m + 1` points `(u_0, …, u_m)` on `S^{d-1}`:
`V_0 = u_0`, and `V_1, …, V_m` are `u_1, …, u_m` ordered by `(θ(u_j) - θ(u_0)) mod 2π`. -/
noncomputable def sphereCyclicOrder (d : ℕ) (hd : 2 ≤ d) {m : ℕ}
    (u : Fin (m + 1) → sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    Fin (m + 1) → sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  Fin.cons (u 0) fun k : Fin m ↦
    u (Tuple.sort (fun j : Fin m ↦
      relAngleModTwoPi (sphericalTheta d hd (u 0)) (sphericalTheta d hd (u j.succ))) k).succ

theorem sphereCyclicOrder_def (d : ℕ) (hd : 2 ≤ d) {m : ℕ}
    (u : Fin (m + 1) → sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    sphereCyclicOrder d hd u =
      Fin.cons (u 0) fun k : Fin m ↦
        u (Tuple.sort (fun j : Fin m ↦
          relAngleModTwoPi (sphericalTheta d hd (u 0)) (sphericalTheta d hd (u j.succ))) k).succ :=
  rfl

theorem measurable_relAngleModTwoPi :
    Measurable (fun p : ℝ × ℝ ↦ relAngleModTwoPi p.1 p.2) :=
  Measurable.ite (measurableSet_le measurable_fst measurable_snd)
    (measurable_snd.sub measurable_fst) ((measurable_snd.sub measurable_fst).add measurable_const)

theorem tuple_sort_eq_iff {m : ℕ} {α : Type*} [LinearOrder α]
    (f : Fin m → α) (τ : Equiv.Perm (Fin m)) :
    Tuple.sort f = τ ↔
      ∀ i j : Fin m, i < j → f (τ i) < f (τ j) ∨ (f (τ i) = f (τ j) ∧ τ i < τ j) := by
  constructor
  · rintro rfl i j hij
    have hlt := (Tuple.graphEquiv₂ f).strictMono hij
    rw [Tuple.graphEquiv₂_apply, Tuple.graphEquiv₂_apply] at hlt; exact (Prod.Lex.lt_iff).mp hlt
  · intro h
    have hmono : Monotone (Tuple.graphEquiv₁ f ∘ Tuple.sort f) := by
      have : Tuple.graphEquiv₁ f ∘ Tuple.sort f = Tuple.graphEquiv₂ f :=
        funext fun i ↦ (Tuple.graphEquiv₂_apply f i).symm
      rw [this]; exact (Tuple.graphEquiv₂ f).monotone
    exact Equiv.ext fun i ↦ (Tuple.graphEquiv₁ f).injective (congrFun (Tuple.unique_monotone hmono
      (show StrictMono (Tuple.graphEquiv₁ f ∘ τ) from fun i j hij ↦ (Prod.Lex.lt_iff).mpr
        (h i j hij)).monotone) i)

theorem tuple_sort_comp_strictMono {m : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} (hf : StrictMono f) (g : Fin m → α) : Tuple.sort (f ∘ g) = Tuple.sort g := by
  rw [tuple_sort_eq_iff]; intro i j hij
  rcases (tuple_sort_eq_iff g (Tuple.sort g)).mp rfl i j hij with hlt | ⟨heq, hτ⟩
  · exact Or.inl (hf hlt)
  · exact Or.inr ⟨congrArg f heq, hτ⟩

theorem measurableSet_tupleSort_eq {α : Type*} [MeasurableSpace α] {m : ℕ}
    (g : α → Fin m → ℝ) (hg : ∀ j, Measurable fun a ↦ g a j) (τ : Equiv.Perm (Fin m)) :
    MeasurableSet {a | Tuple.sort (g a) = τ} := by
  simp_rw [tuple_sort_eq_iff, Set.ofPred_forall]
  refine MeasurableSet.iInter fun i : Fin m ↦ MeasurableSet.iInter fun j : Fin m ↦ ?_
  by_cases hij : i < j
  · simp only [hij]
    by_cases hτ : τ i < τ j
    · simpa [hτ, Set.ofPred_or] using (measurableSet_lt (hg (τ i)) (hg (τ j))).union
        (measurableSet_eq_fun (hg (τ i)) (hg (τ j)))
    · simpa [hτ] using measurableSet_lt (hg (τ i)) (hg (τ j))
  · simp [hij]

theorem measurable_theta_eval (d : ℕ) (hd : 2 ≤ d) {n : ℕ} (i : Fin n) :
    Measurable (fun u : Fin n → Sph d ↦ sphericalTheta d hd (u i : Euc d)) :=
  ((measurable_sphericalTheta d hd).comp measurable_subtype_coe).comp (measurable_pi_apply i)

theorem measurable_sphereCyclicOrder (d : ℕ) (hd : 2 ≤ d) {m : ℕ} :
    Measurable (sphereCyclicOrder d hd (m := m)) := by
  let g (u : Fin (m + 1) → Sph d) (j : Fin m) : ℝ :=
    relAngleModTwoPi (sphericalTheta d hd (u 0)) (sphericalTheta d hd (u j.succ))
  have hg (j : Fin m) : Measurable (fun u ↦ g u j) :=
    measurable_relAngleModTwoPi.comp
      ((measurable_theta_eval d hd 0).prodMk (measurable_theta_eval d hd j.succ))
  refine Measurable.of_eval fun r ↦ ?_
  induction r using Fin.cases with
  | zero => exact measurable_pi_apply 0
  | succ k =>
    intro s hs
    rw [show (fun u ↦ sphereCyclicOrder d hd u k.succ) ⁻¹' s =
        ⋃ τ : Equiv.Perm (Fin m), {u | Tuple.sort (g u) = τ} ∩ {u | u (τ k).succ ∈ s} by
      ext u; simp [sphereCyclicOrder, g]]
    exact MeasurableSet.iUnion fun τ ↦
      (measurableSet_tupleSort_eq g hg τ).inter ((measurable_pi_apply (τ k).succ) hs)

private def IsCyclicCCW (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (v : Fin (m + 1) → Sph d) : Prop :=
  (∀ k : Fin m, 0 < relAngleModTwoPi (sphericalTheta d hd (v 0)) (sphericalTheta d hd (v k.succ))) ∧
    StrictMono fun k : Fin m ↦
      relAngleModTwoPi (sphericalTheta d hd (v 0)) (sphericalTheta d hd (v k.succ))

private lemma measurableSet_isCyclicCCW (d : ℕ) (hd : 2 ≤ d) {m : ℕ} :
    MeasurableSet {v : Fin (m + 1) → Sph d | IsCyclicCCW d hd v} := by
  let g (v : Fin (m + 1) → Sph d) (k : Fin m) : ℝ :=
    relAngleModTwoPi (sphericalTheta d hd (v 0)) (sphericalTheta d hd (v k.succ))
  have hg (k : Fin m) : Measurable (fun v ↦ g v k) :=
    measurable_relAngleModTwoPi.comp
      ((measurable_theta_eval d hd 0).prodMk (measurable_theta_eval d hd k.succ))
  have h1 : MeasurableSet {v | ∀ k : Fin m, 0 < g v k} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun k ↦ measurableSet_lt measurable_const (hg k)
  have h2 : MeasurableSet {v | StrictMono (g v)} := by
    rw [show {v | StrictMono (g v)} = ⋂ i : Fin m, ⋂ j : Fin m, {v | i < j → g v i < g v j} by
      ext v; simp [StrictMono]]
    refine MeasurableSet.iInter fun i : Fin m ↦ MeasurableSet.iInter fun j : Fin m ↦ ?_
    by_cases hij : i < j
    · simpa [hij] using measurableSet_lt (hg i) (hg j)
    · simp [hij]
  exact h1.inter h2

private lemma isCyclicCCW_shift_imp (d : ℕ) (hd : 2 ≤ d) {m : ℕ}
    {v : Fin (m + 1) → Sph d} (hv : IsCyclicCCW d hd v) (r : Fin (m + 1)) :
    IsCyclicCCW d hd (fun k ↦ v (k + r)) := by
  let α (j : Fin (m + 1)) : ℝ :=
    relAngleModTwoPi (sphericalTheta d hd (v 0)) (sphericalTheta d hd (v j))
  have hα_mem (j : Fin (m + 1)) : α j ∈ Set.Ico 0 (2 * Real.pi) :=
    relAngleModTwoPi_mem_Ico (sphericalTheta_mem_Ico d hd _) (sphericalTheta_mem_Ico d hd _)
  have hα_strict : StrictMono α := fun i j hij ↦ by
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact (lt_irrefl _ hij).elim
      | succ j => simpa [α, relAngleModTwoPi] using hv.1 j
    | succ i =>
      induction j using Fin.cases with
      | zero => exact (Fin.not_lt_zero _ hij).elim
      | succ j => exact hv.2 (Fin.succ_lt_succ_iff.mp hij)
  have hrel (j : Fin (m + 1)) :
      relAngleModTwoPi (sphericalTheta d hd (v (0 + r))) (sphericalTheta d hd (v (j + r))) =
        relAngleModTwoPi (α r) (α (j + r)) := by
    rw [zero_add]
    exact (relAngleModTwoPi_relAngle (sphericalTheta_mem_Ico d hd _)
      (sphericalTheta_mem_Ico d hd _) (sphericalTheta_mem_Ico d hd _)).symm
  refine ⟨fun k ↦ ?_, fun k₁ k₂ hk ↦ ?_⟩
  · dsimp only; rw [hrel k.succ, relAngleModTwoPi_pos_iff (hα_mem r) (hα_mem (k.succ + r))]
    intro heq
    exact Fin.succ_ne_zero k (add_right_cancel (b := r)
      ((hα_strict.injective heq).symm.trans (zero_add r).symm))
  · dsimp only; rw [hrel k₁.succ, hrel k₂.succ]
    have hval (k : Fin m) : (k.succ + r).1 =
        if k.succ.1 + r.1 < m + 1 then k.succ.1 + r.1 else k.succ.1 + r.1 - (m + 1) := by
      rw [Fin.val_add]; split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · rw [Nat.mod_eq_sub_mod (not_lt.mp h), Nat.mod_eq_of_lt (by omega)]
    have hk1 : 0 < k₁.succ.1 := Fin.succ_pos k₁
    have hlt12 : k₁.succ.1 < k₂.succ.1 := Fin.succ_lt_succ_iff.mpr hk
    by_cases c1 : k₁.succ.1 + r.1 < m + 1 <;> by_cases c2 : k₂.succ.1 + r.1 < m + 1
    · have ha1 := hα_strict (show r < k₁.succ + r by
        rw [Fin.lt_def, hval]; simp only [c1, ↓reduceIte]; omega)
      have ha2 := hα_strict (show k₁.succ + r < k₂.succ + r by
        rw [Fin.lt_def, hval, hval]; simp only [c1, c2, ↓reduceIte]; omega)
      unfold relAngleModTwoPi; split_ifs <;> linarith
    · have ha1 := hα_strict (show r < k₁.succ + r by
        rw [Fin.lt_def, hval]; simp only [c1, ↓reduceIte]; omega)
      have ha2 := hα_strict (show k₂.succ + r < r by
        rw [Fin.lt_def, hval]; simp only [c2, ↓reduceIte]; omega)
      unfold relAngleModTwoPi
      split_ifs <;> linarith [(hα_mem (k₁.succ + r)).2, (hα_mem (k₂.succ + r)).1]
    · omega
    · have ha12 := hα_strict (show k₁.succ + r < k₂.succ + r by
        rw [Fin.lt_def, hval, hval]; simp only [c1, c2, ↓reduceIte]; omega)
      have ha2 := hα_strict (show k₂.succ + r < r by
        rw [Fin.lt_def, hval]; simp only [c2, ↓reduceIte]; omega)
      unfold relAngleModTwoPi; split_ifs <;> linarith

theorem ae_injective_theta_pi (d : ℕ) (hd : 2 ≤ d) (n : ℕ) :
    ∀ᵐ u ∂Measure.pi (fun _ : Fin n ↦ uniformSphereMeasure (Euc d)),
      Function.Injective fun j : Fin n ↦ sphericalTheta d hd (u j : Euc d) := by
  have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  have : IsProbabilityMeasure (uniformMeasure 0 (2 * Real.pi)) :=
    isProbabilityMeasure_uniformMeasure Real.two_pi_pos
  have : NullSingletonClass (uniformMeasure 0 (2 * Real.pi)) := by
    have := ProbabilityTheory.isAtomless_uniformMeasure Real.two_pi_pos; infer_instance
  have hθ_map : (uniformSphereMeasure (Euc d)).map (fun u : Sph d ↦ sphericalTheta d hd u) =
      uniformMeasure 0 (2 * Real.pi) :=
    (hasLaw_sphericalTheta_uniformSphere d hd (HasLaw.mk aemeasurable_id Measure.map_id)).map_eq
  have hmap_pi : (Measure.pi fun _ : Fin n ↦ uniformSphereMeasure (Euc d)).map
      (fun u j ↦ sphericalTheta d hd (u j : Euc d)) =
      Measure.pi fun _ : Fin n ↦ uniformMeasure 0 (2 * Real.pi) := by
    rw [Measure.pi_map_pi (f := fun _ (u : Sph d) ↦ sphericalTheta d hd u) fun _ ↦
      ((measurable_sphericalTheta d hd).comp measurable_subtype_coe).aemeasurable]
    simp_rw [hθ_map]
  have hne : ∀ᵐ t ∂Measure.pi (fun _ : Fin n ↦ uniformMeasure 0 (2 * Real.pi)),
      Function.Injective t := by
    simp_rw [Function.injective_iff_pairwise_ne]
    refine ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ?_
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ h ↦ (h hij).elim
    · simpa only [Measure.infinitePi_eq_pi] using
        (ae_eval_ne_eval_infinitePi (fun _ : Fin n ↦ uniformMeasure 0 (2 * Real.pi)) hij).mono
          fun _ hx _ ↦ hx
  rw [← hmap_pi] at hne
  exact ae_of_ae_map (Measurable.of_eval (measurable_theta_eval d hd)).aemeasurable hne

/-- Extension of a permutation of `Fin m` to `Fin (m + 1)` fixing `0`. -/
def extPerm {m : ℕ} (σ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) where
  toFun := Fin.cases 0 fun k ↦ (σ k).succ
  invFun := Fin.cases 0 fun k ↦ (σ.symm k).succ
  left_inv i := by induction i using Fin.cases with | zero => simp | succ k => simp
  right_inv i := by induction i using Fin.cases with | zero => simp | succ k => simp

@[simp]
theorem extPerm_zero {m : ℕ} (σ : Equiv.Perm (Fin m)) : extPerm σ 0 = 0 := rfl

@[simp]
theorem extPerm_succ {m : ℕ} (σ : Equiv.Perm (Fin m)) (k : Fin m) :
    extPerm σ k.succ = (σ k).succ := rfl

private lemma map_sphereCyclicOrder_pi (d : ℕ) (hd : 2 ≤ d) (m : ℕ) :
    (Measure.pi fun _ : Fin (m + 1) ↦ uniformSphereMeasure (Euc d)).map (sphereCyclicOrder d hd) =
      (m.factorial : ℝ≥0∞) •
        (Measure.pi fun _ : Fin (m + 1) ↦ uniformSphereMeasure (Euc d)).restrict
          {v | IsCyclicCCW d hd v} := by
  have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  let μ := uniformSphereMeasure (Euc d)
  let ρ := Measure.pi fun _ : Fin (m + 1) ↦ μ
  let C (σ : Equiv.Perm (Fin m)) : Set (Fin (m + 1) → Sph d) :=
    {u | IsCyclicCCW d hd (u ∘ extPerm σ)}
  have hCCW := measurableSet_isCyclicCCW d hd (m := m)
  have hC (σ) : MeasurableSet (C σ) :=
    hCCW.preimage (Measurable.of_eval fun i ↦ measurable_pi_apply (extPerm σ i))
  have hdis : Pairwise (Function.onFun Disjoint C) := fun σ τ hστ ↦
    disjoint_left.mpr fun u huσ huτ ↦ hστ <| by
      let g : Fin m → ℝ := fun j ↦
        relAngleModTwoPi (sphericalTheta d hd (u 0)) (sphericalTheta d hd (u j.succ))
      exact (tuple_sort_eq_of_strictMono (u := g) fun _ _ hij ↦ huσ.2 hij).symm.trans
        (tuple_sort_eq_of_strictMono (u := g) fun _ _ hij ↦ huτ.2 hij)
  have hcover : ∀ᵐ u ∂ρ, u ∈ ⋃ σ, C σ := by
    filter_upwards [ae_injective_theta_pi d hd (m + 1)] with u hinj
    let g : Fin m → ℝ := fun j ↦
      relAngleModTwoPi (sphericalTheta d hd (u 0)) (sphericalTheta d hd (u j.succ))
    refine mem_iUnion.mpr ⟨Tuple.sort g, fun k ↦ ?_, ?_⟩
    · rw [show (u ∘ extPerm (Tuple.sort g)) 0 = u 0 from rfl,
        show (u ∘ extPerm (Tuple.sort g)) k.succ = u (Tuple.sort g k).succ from rfl,
        relAngleModTwoPi_pos_iff (sphericalTheta_mem_Ico d hd _) (sphericalTheta_mem_Ico d hd _)]
      exact fun heq ↦ Fin.succ_ne_zero _ (hinj heq).symm
    · have hg_inj : Function.Injective g := fun _ _ heq ↦ Fin.succ_injective _ <| hinj <|
        relAngleModTwoPi_inj (sphericalTheta_mem_Ico d hd _) (sphericalTheta_mem_Ico d hd _) heq
      exact (Tuple.monotone_sort g).strictMono_of_injective (hg_inj.comp (Tuple.sort g).injective)
  have hmap (σ : Equiv.Perm (Fin m)) :
      (ρ.restrict (C σ)).map (sphereCyclicOrder d hd) = ρ.restrict {v | IsCyclicCCW d hd v} := by
    have hperm : MeasurePreserving (fun u ↦ u ∘ extPerm σ) ρ ρ :=
      measurePreserving_pi_comp_equiv μ (extPerm σ)
    conv_rhs => rw [← hperm.map_eq, Measure.restrict_map hperm.measurable hCCW]
    refine Measure.map_congr ?_
    filter_upwards [ae_restrict_mem (hC σ)] with u hu
    have hsort : Tuple.sort (fun j : Fin m ↦
        relAngleModTwoPi (sphericalTheta d hd (u 0)) (sphericalTheta d hd (u j.succ))) = σ :=
      tuple_sort_eq_of_strictMono fun _ _ hij ↦ hu.2 hij
    ext i; induction i using Fin.cases with
    | zero => rfl
    | succ k => simp [sphereCyclicOrder, extPerm, hsort]
  calc ρ.map (sphereCyclicOrder d hd)
      = (Measure.sum fun σ ↦ ρ.restrict (C σ)).map (sphereCyclicOrder d hd) :=
          congrArg (Measure.map _) (by rw [← Measure.restrict_iUnion hdis hC,
            Measure.restrict_eq_self_of_ae_mem hcover])
    _ = Measure.sum fun _ : Equiv.Perm (Fin m) ↦ ρ.restrict {v | IsCyclicCCW d hd v} := by
          rw [Measure.map_sum (measurable_sphereCyclicOrder d hd).aemeasurable]; simp_rw [hmap]
    _ = (m.factorial : ℝ≥0∞) • ρ.restrict {v | IsCyclicCCW d hd v} := by
          rw [Measure.sum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
            Fintype.card_fin, Nat.cast_smul_eq_nsmul]

/-- **Repaired cyclic-shift invariance of `(V_0, …, V_m)`**: for `d ≥ 2` and `m + 1` i.i.d. uniform
points on `S^{d-1}`, the cyclic ordering `(V_0, …, V_m)` is invariant under `k ↦ k + r`. -/
theorem sphere_cyclicOrder_shiftInvariant {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (d : ℕ) (hd : 2 ≤ d) {m : ℕ}
    {U : Fin (m + 1) → Ω → sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) P)
    (r : Fin (m + 1)) :
    P.map (fun ω k ↦ sphereCyclicOrder d hd (fun j ↦ U j ω) (k + r)) =
      P.map (fun ω ↦ sphereCyclicOrder d hd (fun j ↦ U j ω)) := by
  have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  let μ := uniformSphereMeasure (Euc d)
  let ρ := Measure.pi fun _ : Fin (m + 1) ↦ μ
  let sh : (Fin (m + 1) → Sph d) → (Fin (m + 1) → Sph d) := fun v ↦ v ∘ Equiv.addRight r
  have hmp := measurePreserving_pi_comp_equiv μ (Equiv.addRight r)
  have hpi := hindep.hasLaw_pi hlaw
  have hmV : AEMeasurable (fun ω ↦ sphereCyclicOrder d hd (fun j ↦ U j ω)) P :=
    (measurable_sphereCyclicOrder d hd).comp_aemeasurable hpi.aemeasurable
  have hcyc : P.map (fun ω ↦ sphereCyclicOrder d hd (fun j ↦ U j ω)) =
      ρ.map (sphereCyclicOrder d hd) :=
    ((HasLaw.mk (measurable_sphereCyclicOrder d hd).aemeasurable rfl).fun_comp hpi).map_eq
  change P.map (sh ∘ fun ω ↦ sphereCyclicOrder d hd (fun j ↦ U j ω)) = _
  rw [← AEMeasurable.map_map_of_aemeasurable hmp.measurable.aemeasurable hmV, hcyc,
    map_sphereCyclicOrder_pi d hd m, Measure.map_smul _ hmp.measurable.aemeasurable]
  congr 1
  have hpre : sh ⁻¹' {v | IsCyclicCCW d hd v} = {v | IsCyclicCCW d hd v} := by
    ext v; refine ⟨fun h ↦ ?_, fun h ↦ isCyclicCCW_shift_imp d hd h r⟩
    simpa [sh, add_assoc] using isCyclicCCW_shift_imp d hd h (-r)
  conv_lhs => rw [← hpre]
  rw [← Measure.restrict_map hmp.measurable (measurableSet_isCyclicCCW d hd), hmp.map_eq]

theorem sphere_cyclicOrder_shiftInvariant_comp {Ω β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] {P : Measure Ω} (d : ℕ) (hd : 2 ≤ d) {m : ℕ}
    {U : Fin (m + 1) → Ω → Sph d} (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) (uniformSphereMeasure (Euc d)) P) (r : Fin (m + 1))
    {F : (Fin (m + 1) → Sph d) → β} (hF : Measurable F) :
    P.map (fun ω ↦ F fun k ↦ sphereCyclicOrder d hd (fun j ↦ U j ω) (k + r)) =
      P.map (fun ω ↦ F (sphereCyclicOrder d hd fun j ↦ U j ω)) := by
  have hmV : AEMeasurable (fun ω ↦ sphereCyclicOrder d hd (fun j ↦ U j ω)) P :=
    (measurable_sphereCyclicOrder d hd).comp_aemeasurable (hindep.hasLaw_pi hlaw).aemeasurable
  have hmVr : AEMeasurable (fun ω k ↦ sphereCyclicOrder d hd (fun j ↦ U j ω) (k + r)) P :=
    (Measurable.of_eval fun k ↦ measurable_pi_apply (k + r)).comp_aemeasurable hmV
  change P.map (F ∘ _) = P.map (F ∘ _)
  rw [← AEMeasurable.map_map_of_aemeasurable hF.aemeasurable hmVr,
    ← AEMeasurable.map_map_of_aemeasurable hF.aemeasurable hmV,
    sphere_cyclicOrder_shiftInvariant d hd hindep hlaw r]

/-- **Proposition `prop:cyclically_exchangeable_distances` (repaired `d ≥ 2`, Gram matrix)**:
the `(m + 1) × (m + 1)` matrix `(⟪V_i, V_j⟫)` is invariant under every cyclic shift `k ↦ k + r`. -/
theorem sphere_cyclic_inner_shiftInvariant {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (d : ℕ) (hd : 2 ≤ d) {m : ℕ}
    {U : Fin (m + 1) → Ω → sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) P)
    (r : Fin (m + 1)) :
    P.map (fun ω i j ↦
        ⟪(sphereCyclicOrder d hd (fun k ↦ U k ω) (i + r) : EuclideanSpace ℝ (Fin d)),
          (sphereCyclicOrder d hd (fun k ↦ U k ω) (j + r) : EuclideanSpace ℝ (Fin d))⟫_ℝ) =
      P.map (fun ω i j ↦
        ⟪(sphereCyclicOrder d hd (fun k ↦ U k ω) i : EuclideanSpace ℝ (Fin d)),
          (sphereCyclicOrder d hd (fun k ↦ U k ω) j : EuclideanSpace ℝ (Fin d))⟫_ℝ) :=
  sphere_cyclicOrder_shiftInvariant_comp d hd hindep hlaw r
    (F := fun v i j ↦ ⟪(v i : Euc d), (v j : Euc d)⟫_ℝ)
    (Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ continuous_inner.measurable.comp
      ((measurable_subtype_coe.comp (measurable_pi_apply i)).prodMk
        (measurable_subtype_coe.comp (measurable_pi_apply j))))

/-- **Proposition `prop:cyclically_exchangeable_distances` (repaired `d ≥ 2`, consecutive
distances)**: `(d(V_{k+1}, V_k))_{k : Fin (m + 1)}` is invariant under every cyclic shift. -/
theorem sphere_cyclic_distances_shiftInvariant {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (d : ℕ) (hd : 2 ≤ d) {m : ℕ}
    {U : Fin (m + 1) → Ω → sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) P)
    (r : Fin (m + 1)) :
    P.map (fun ω k ↦
        sphereDist
          (sphereCyclicOrder d hd (fun j ↦ U j ω) (k + r + 1))
          (sphereCyclicOrder d hd (fun j ↦ U j ω) (k + r))) =
      P.map (fun ω k ↦
        sphereDist
          (sphereCyclicOrder d hd (fun j ↦ U j ω) (k + 1))
          (sphereCyclicOrder d hd (fun j ↦ U j ω) k)) := by
  simpa only [add_right_comm] using
    sphere_cyclicOrder_shiftInvariant_comp d hd hindep hlaw r
      (F := fun v k ↦ sphereDist (v (k + 1)) (v k))
      (Measurable.of_eval fun k ↦
        @Measurable.comp (Fin (m + 1) → Sph d) (Sph d × Sph d) ℝ _ _ _
          (fun p ↦ sphereDist p.1 p.2) (fun v ↦ (v (k + 1), v k))
          continuous_sphereDist.measurable
          ((measurable_pi_apply (k + 1)).prodMk (measurable_pi_apply k)))

end SphericalCyclicOrder

end Papers.arxiv_2406_09886
