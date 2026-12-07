module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Abdalla, Shahar Mendelson,
   "Covariance estimation with direction dependence accuracy", arXiv:2402.08288,
   https://arxiv.org/abs/2402.08288, DOI: https://doi.org/10.1007/s00440-025-01376-7. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2402_08288.Defs
public import Papers.arxiv_2402_08288.DistanceOracle
public import Papers.arxiv_2402_08288.VCRelativeDeviation

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Moments.CovarianceBilin
import Papers.arxiv_2402_08288.Chaining
import Papers.arxiv_2402_08288.SmallBall
import Papers.arxiv_2402_08288.Spectral
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Sample Splitting, Countable Quadratic Proxies, and Weighted PSD Projection

Helper infrastructure for assembling Theorem `thm:main_result` in `MainResult.lean`:

* `split4`, `measurePreserving_split4`: four-way independent sample splitting on `(ℝ^d)^N` into
  blocks of size `N / 4`.
* `ratMatrixEnum`, `ratQuadStd`, `proxyIdx`, `measurable_proxyIdx`, `ratQuadStd_sandwich_of_good`:
  countable rational-matrix quantization of the empirical `L₂` seminorm proxy on a subspace `E`,
  enabling elementary countable conditioning between independent sample blocks.
* `weightedPsdProject`, `posSemidef_weightedPsdProject`,
  `abs_quadForm_weightedPsdProject_sub_le`: data-dependent weighted projection of a directional
  variance estimate `ν̂` onto positive semi-definite matrices.
* `satisfiesL4L2Equiv_map_starProjection`, `covMatrix_map_starProjection`: `L₄–L₂` equivalence
  and covariance matrix of the orthogonal projection `P_{E^⊥} X`.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Set
open scoped RealInnerProductSpace BigOperators ENNReal NNReal

namespace Papers.arxiv_2402_08288

/-! ### 1. Four-Way Independent Sample Splitting -/

/-- Index map embedding four disjoint blocks of size `N / 4` into `Fin N`. -/
def split4Idx {N : ℕ} (b : Fin 4) (i : Fin (N / 4)) : Fin N :=
  ⟨b.1 * (N / 4) + i.1, by
    have h1 : b.1 * (N / 4) + i.1 < (b.1 + 1) * (N / 4) := by
      rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_left i.2 _
    have h2 : (b.1 + 1) * (N / 4) ≤ 4 * (N / 4) := Nat.mul_le_mul_right _ b.2
    exact lt_of_lt_of_le h1 (h2.trans (Nat.mul_div_le N 4))⟩

lemma split4Idx_def {N : ℕ} (b : Fin 4) (i : Fin (N / 4)) :
    (split4Idx (N := N) b i).1 = b.1 * (N / 4) + i.1 := by
  unfold split4Idx; rfl

lemma split4Idx_injective {N : ℕ} :
    Function.Injective (fun p : Fin 4 × Fin (N / 4) ↦ split4Idx (N := N) p.1 p.2) := by
  intro p q hpq
  have hval : p.1.1 * (N / 4) + p.2.1 = q.1.1 * (N / 4) + q.2.1 := congrArg Fin.val hpq
  have hp2 := p.2.2; have hq2 := q.2.2
  have hb : p.1.1 = q.1.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := Nat.mul_le_mul_right (N / 4) hlt; rw [Nat.succ_mul] at this; omega
    · have := Nat.mul_le_mul_right (N / 4) hgt; rw [Nat.succ_mul] at this; omega
  exact Prod.ext (Fin.ext hb) (Fin.ext (by rw [hb] at hval; omega))

/-- Four-way sample split extracting four disjoint sub-samples of size `N / 4`. -/
@[expose]
def split4 {α : Type*} {N : ℕ} (x : Fin N → α) :
    ((Fin (N / 4) → α) × (Fin (N / 4) → α)) × ((Fin (N / 4) → α) × (Fin (N / 4) → α)) :=
  ((fun i ↦ x (split4Idx 0 i), fun i ↦ x (split4Idx 1 i)),
   (fun i ↦ x (split4Idx 2 i), fun i ↦ x (split4Idx 3 i)))

lemma split4_def {α : Type*} {N : ℕ} (x : Fin N → α) :
    split4 x =
      ((fun i ↦ x (split4Idx 0 i), fun i ↦ x (split4Idx 1 i)),
       (fun i ↦ x (split4Idx 2 i), fun i ↦ x (split4Idx 3 i))) := rfl

lemma measurePreserving_split4 {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (N : ℕ) :
    MeasurePreserving (split4 (α := α) (N := N))
      (Measure.pi fun _ : Fin N ↦ μ)
      (((Measure.pi fun _ : Fin (N / 4) ↦ μ).prod (Measure.pi fun _ : Fin (N / 4) ↦ μ)).prod
       ((Measure.pi fun _ : Fin (N / 4) ↦ μ).prod (Measure.pi fun _ : Fin (N / 4) ↦ μ))) := by
  let emb : (Σ _ : Fin 4, Fin (N / 4)) ↪ Fin N :=
    ⟨fun p ↦ split4Idx p.1 p.2, fun p q hpq ↦ by
      have h : (p.1, p.2) = (q.1, q.2) := split4Idx_injective hpq
      exact Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h))⟩
  set P := Measure.pi (fun _ : Fin (N / 4) ↦ μ)
  have hcur : MeasurePreserving
      (fun (x : Fin N → α) (b : Fin 4) (i : Fin (N / 4)) ↦ x (split4Idx b i))
      (Measure.pi fun _ : Fin N ↦ μ) (Measure.pi fun _ : Fin 4 ↦ P) :=
    (TauCeti.measurePreserving_piCurry (fun (_ : Fin 4) (_ : Fin (N / 4)) ↦ μ)).comp
      (TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin N ↦ μ) emb)
  let e4 : (Fin 4 → (Fin (N / 4) → α)) ≃ᵐ
      (((Fin (N / 4) → α) × (Fin (N / 4) → α)) × ((Fin (N / 4) → α) × (Fin (N / 4) → α))) :=
    { toFun := fun f ↦ ((f 0, f 1), (f 2, f 3))
      invFun := fun p b ↦ match b with
        | ⟨0, _⟩ => p.1.1
        | ⟨1, _⟩ => p.1.2
        | ⟨2, _⟩ => p.2.1
        | ⟨3, _⟩ => p.2.2
      left_inv := fun f ↦ by
        ext b i
        fin_cases b <;> rfl
      right_inv := fun p ↦ by rfl
      measurable_toFun :=
        ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)).prodMk
          ((measurable_pi_apply 2).prodMk (measurable_pi_apply 3))
      measurable_invFun := measurable_pi_iff.mpr fun b ↦ by
        fin_cases b
        · exact measurable_fst.comp measurable_fst
        · exact measurable_snd.comp measurable_fst
        · exact measurable_fst.comp measurable_snd
        · exact measurable_snd.comp measurable_snd }
  have he4_mp : MeasurePreserving e4 (Measure.pi fun _ : Fin 4 ↦ P)
      ((P.prod P).prod (P.prod P)) := by
    refine ⟨e4.measurable, ?_⟩
    symm
    refine Measure.prod_eq fun A B hA hB ↦ ?_
    rw [Measure.map_apply e4.measurable (hA.prod hB)]
    have hpre : e4 ⁻¹' (A ×ˢ B) =
        (fun f : Fin 4 → (Fin (N / 4) → α) ↦ (f 0, f 1)) ⁻¹' A ∩
        (fun f : Fin 4 → (Fin (N / 4) → α) ↦ (f 2, f 3)) ⁻¹' B := by
      ext f; simp [e4]
    rw [hpre]
    let g₁ : (Fin 4 → (Fin (N / 4) → α)) → (Fin (N / 4) → α) × (Fin (N / 4) → α) :=
      fun f ↦ (f 0, f 1)
    let g₂ : (Fin 4 → (Fin (N / 4) → α)) → (Fin (N / 4) → α) × (Fin (N / 4) → α) :=
      fun f ↦ (f 2, f 3)
    have hpair : ∀ (i j : Fin 4), i ≠ j →
        Measure.map (fun f : Fin 4 → (Fin (N / 4) → α) ↦ (f i, f j))
          (Measure.pi fun _ : Fin 4 ↦ P) = P.prod P := fun i j hij ↦ by
      symm
      refine Measure.prod_eq fun U V hU hV ↦ ?_
      rw [Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) (hU.prod hV)]
      have hind := (iIndepFun_pi (μ := fun _ : Fin 4 ↦ P) (X := fun _ z ↦ z)
        fun _ ↦ aemeasurable_id).indepFun hij
      rw [show (fun f : Fin 4 → (Fin (N / 4) → α) ↦ (f i, f j)) ⁻¹' (U ×ˢ V) =
          (Function.eval i ⁻¹' U) ∩ (Function.eval j ⁻¹' V) from rfl,
        indepFun_iff_measure_inter_preimage_eq_mul.mp hind U V hU hV,
        (measurePreserving_eval (fun _ : Fin 4 ↦ P) i).measure_preimage hU.nullMeasurableSet,
        (measurePreserving_eval (fun _ : Fin 4 ↦ P) j).measure_preimage hV.nullMeasurableSet]
    have hblock_indep : IndepFun g₁ g₂ (Measure.pi fun _ : Fin 4 ↦ P) := by
      let S₁ : Finset (Fin 4) := {0, 1}
      let S₂ : Finset (Fin 4) := {2, 3}
      have hdisj : Disjoint S₁ S₂ := by decide
      have hind_pi := (iIndepFun_pi (μ := fun _ : Fin 4 ↦ P) (X := fun _ z ↦ z)
        fun _ ↦ aemeasurable_id).indepFun_finset S₁ S₂ hdisj
        (fun i ↦ measurable_pi_apply i)
      exact hind_pi.comp ((measurable_pi_apply ⟨0, by decide⟩).prodMk
          (measurable_pi_apply ⟨1, by decide⟩))
        ((measurable_pi_apply ⟨2, by decide⟩).prodMk
          (measurable_pi_apply ⟨3, by decide⟩))
    rw [indepFun_iff_measure_inter_preimage_eq_mul.mp hblock_indep A B hA hB,
      ← Measure.map_apply ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)) hA,
      ← Measure.map_apply ((measurable_pi_apply 2).prodMk (measurable_pi_apply 3)) hB,
      hpair 0 1 (by decide), hpair 2 3 (by decide)]
  exact he4_mp.comp hcur

/-- Exact preimage measure identity for `split4` holding for **every** target set `G` (no
measurability hypothesis on `G`), obtained by factoring `split4` through a measurable equivalence
with the remainder coordinates `Fin (N % 4)`. -/
lemma measureReal_split4_preimage {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (N : ℕ)
    (G : Set (((Fin (N / 4) → α) × (Fin (N / 4) → α)) ×
      ((Fin (N / 4) → α) × (Fin (N / 4) → α)))) :
    (Measure.pi fun _ : Fin N ↦ μ).real (split4 ⁻¹' G) =
      (((Measure.pi fun _ : Fin (N / 4) ↦ μ).prod
          (Measure.pi fun _ : Fin (N / 4) ↦ μ)).prod
       ((Measure.pi fun _ : Fin (N / 4) ↦ μ).prod
          (Measure.pi fun _ : Fin (N / 4) ↦ μ))).real G := by
  let m := N / 4
  let r := N % 4
  have hdiv : 4 * m + r = N := by omega
  let eFin : ((Fin 4 × Fin m) ⊕ Fin r) ≃ Fin N :=
    { toFun := fun s ↦ match s with
        | Sum.inl (b, i) => split4Idx b i
        | Sum.inr j => ⟨4 * m + j.1, by omega⟩
      invFun := fun k ↦
        if hk : k.1 < 4 * m then
          Sum.inl (⟨k.1 / m, by
            have hm_pos : 0 < m := by
              by_contra h0; push Not at h0
              have hm0 : m = 0 := Nat.le_zero.mp h0
              rw [hm0, mul_zero] at hk; exact Nat.not_lt_zero _ hk
            exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩,
            ⟨k.1 % m, by
              have hm_pos : 0 < m := by
                by_contra h0; push Not at h0
                have hm0 : m = 0 := Nat.le_zero.mp h0
                rw [hm0, mul_zero] at hk; exact Nat.not_lt_zero _ hk
              exact Nat.mod_lt _ hm_pos⟩)
        else Sum.inr ⟨k.1 - 4 * m, by omega⟩
      left_inv := fun s ↦ by
        cases s with
        | inl p =>
          rcases p with ⟨b, i⟩
          have hm_pos : 0 < m := lt_of_le_of_lt (Nat.zero_le _) i.2
          have hlt : b.1 * m + i.1 < 4 * m := by
            have h1 : b.1 * m + i.1 < (b.1 + 1) * m := by
              rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_left i.2 _
            exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right m b.2)
          dsimp only [split4Idx]
          rw [dite_eq_left_of_eq_true (eq_true hlt)]
          have hq : (b.1 * m + i.1) / m = b.1 := by
            rw [mul_comm b.1 m, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt i.2, add_zero]
          have hr' : (b.1 * m + i.1) % m = i.1 := by
            rw [mul_comm b.1 m, Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]
          exact congrArg Sum.inl (Prod.ext (Fin.ext hq) (Fin.ext hr'))
        | inr j =>
          have hnot : ¬ (4 * m + j.1 < 4 * m) := by omega
          dsimp only
          rw [dite_eq_right_of_eq_false (eq_false hnot)]
          exact congrArg Sum.inr (Fin.ext (Nat.add_sub_cancel_left (4 * m) j.1))
      right_inv := fun k ↦ by
        by_cases hk : k.1 < 4 * m
        · dsimp only
          rw [dite_eq_left_of_eq_true (eq_true hk)]
          dsimp only [split4Idx]
          apply Fin.ext
          dsimp only [Fin.val_mk]
          have h := Nat.div_add_mod k.1 m
          rw [mul_comm] at h
          exact h
        · dsimp only
          rw [dite_eq_right_of_eq_false (eq_false hk)]
          apply Fin.ext
          dsimp only [Fin.val_mk]
          omega }
  let eSum : (Fin N → α) ≃ᵐ ((Fin 4 × Fin m → α) × (Fin r → α)) :=
    (MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ α) eFin).symm.trans
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : (Fin 4 × Fin m) ⊕ Fin r ↦ α))
  let e4 : (Fin 4 × Fin m → α) ≃ᵐ
      (((Fin m → α) × (Fin m → α)) × ((Fin m → α) × (Fin m → α))) :=
    { toFun := fun f ↦ ((fun i ↦ f (0, i), fun i ↦ f (1, i)),
        (fun i ↦ f (2, i), fun i ↦ f (3, i)))
      invFun := fun p q ↦ match q.1 with
        | ⟨0, _⟩ => p.1.1 q.2
        | ⟨1, _⟩ => p.1.2 q.2
        | ⟨2, _⟩ => p.2.1 q.2
        | ⟨3, _⟩ => p.2.2 q.2
      left_inv := fun f ↦ by
        ext ⟨b, i⟩; fin_cases b <;> rfl
      right_inv := fun p ↦ by rfl
      measurable_toFun :=
        ((measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (0, i)).prodMk
          (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (1, i))).prodMk
        ((measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (2, i)).prodMk
          (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (3, i)))
      measurable_invFun := measurable_pi_iff.mpr fun ⟨b, i⟩ ↦ by
        fin_cases b
        · exact (measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)
        · exact (measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)
        · exact (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
        · exact (measurable_pi_apply i).comp (measurable_snd.comp measurable_snd) }
  let eAll : (Fin N → α) ≃ᵐ
      ((((Fin m → α) × (Fin m → α)) × ((Fin m → α) × (Fin m → α))) × (Fin r → α)) :=
    eSum.trans (e4.prodCongr (MeasurableEquiv.refl (Fin r → α)))
  let P := Measure.pi (fun _ : Fin m ↦ μ)
  let Q := ((P.prod P).prod (P.prod P))
  let R := Measure.pi (fun _ : Fin r ↦ μ)
  have hmp_eSum : MeasurePreserving eSum (Measure.pi fun _ : Fin N ↦ μ)
      ((Measure.pi fun _ : Fin 4 × Fin m ↦ μ).prod R) := by
    have h1 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ α) eFin).symm
        (Measure.pi fun _ : Fin N ↦ μ)
        (Measure.pi fun _ : (Fin 4 × Fin m) ⊕ Fin r ↦ μ) :=
      (MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin N ↦ μ) eFin).symm
    have h2 : MeasurePreserving
        (MeasurableEquiv.sumPiEquivProdPi (fun _ : (Fin 4 × Fin m) ⊕ Fin r ↦ α))
        (Measure.pi fun _ : (Fin 4 × Fin m) ⊕ Fin r ↦ μ)
        ((Measure.pi fun _ : Fin 4 × Fin m ↦ μ).prod R) := by
      refine ⟨(MeasurableEquiv.sumPiEquivProdPi _).measurable, ?_⟩
      symm
      refine Measure.prod_eq fun A B hA hB ↦ ?_
      rw [Measure.map_apply (MeasurableEquiv.sumPiEquivProdPi _).measurable (hA.prod hB)]
      let S₁ : Finset ((Fin 4 × Fin m) ⊕ Fin r) := Finset.univ.image Sum.inl
      let S₂ : Finset ((Fin 4 × Fin m) ⊕ Fin r) := Finset.univ.image Sum.inr
      have hdisj : Disjoint S₁ S₂ := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_image] at hx1 hx2
        obtain ⟨_, _, rfl⟩ := hx1; obtain ⟨_, _, h⟩ := hx2; cases h
      have hind := (iIndepFun_pi (μ := fun _ : (Fin 4 × Fin m) ⊕ Fin r ↦ μ) (X := fun _ z ↦ z)
        fun _ ↦ aemeasurable_id).indepFun_finset S₁ S₂ hdisj (fun i ↦ measurable_pi_apply i)
      let φ₁ : (∀ i : S₁, α) → (Fin 4 × Fin m → α) :=
        fun f p ↦ f ⟨Sum.inl p, Finset.mem_image_of_mem _ (Finset.mem_univ p)⟩
      let φ₂ : (∀ i : S₂, α) → (Fin r → α) :=
        fun f j ↦ f ⟨Sum.inr j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
      have hφ₁ : Measurable φ₁ := measurable_pi_iff.mpr fun p ↦ measurable_pi_apply _
      have hφ₂ : Measurable φ₂ := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply _
      have hind' : IndepFun
          (fun (g : (Fin 4 × Fin m) ⊕ Fin r → α) p ↦ g (Sum.inl p))
          (fun (g : (Fin 4 × Fin m) ⊕ Fin r → α) j ↦ g (Sum.inr j))
          (Measure.pi fun _ : (Fin 4 × Fin m) ⊕ Fin r ↦ μ) := hind.comp hφ₁ hφ₂
      have hpre : (MeasurableEquiv.sumPiEquivProdPi
            (fun _ : (Fin 4 × Fin m) ⊕ Fin r ↦ α)) ⁻¹' (A ×ˢ B) =
          ((fun (g : (Fin 4 × Fin m) ⊕ Fin r → α) p ↦ g (Sum.inl p)) ⁻¹' A) ∩
            ((fun (g : (Fin 4 × Fin m) ⊕ Fin r → α) j ↦ g (Sum.inr j)) ⁻¹' B) := by
        ext g; rfl
      rw [hpre, indepFun_iff_measure_inter_preimage_eq_mul.mp hind' A B hA hB]
      have hemb₁ : MeasurePreserving (fun (g : (Fin 4 × Fin m) ⊕ Fin r → α) p ↦ g (Sum.inl p))
          (Measure.pi fun _ : (Fin 4 × Fin m) ⊕ Fin r ↦ μ)
          (Measure.pi fun _ : Fin 4 × Fin m ↦ μ) :=
        TauCeti.measurePreserving_pi_comp_embedding _ ⟨Sum.inl, Sum.inl_injective⟩
      have hemb₂ : MeasurePreserving (fun (g : (Fin 4 × Fin m) ⊕ Fin r → α) j ↦ g (Sum.inr j))
          (Measure.pi fun _ : (Fin 4 × Fin m) ⊕ Fin r ↦ μ) R :=
        TauCeti.measurePreserving_pi_comp_embedding _ ⟨Sum.inr, Sum.inr_injective⟩
      rw [hemb₁.measure_preimage hA.nullMeasurableSet, hemb₂.measure_preimage hB.nullMeasurableSet]
    exact h2.comp h1
  have hmp_e4 : MeasurePreserving e4 (Measure.pi fun _ : Fin 4 × Fin m ↦ μ) Q := by
    have he4_eq : (e4 : (Fin 4 × Fin m → α) → _) =
        (fun f : Fin 4 → (Fin m → α) ↦ ((f 0, f 1), (f 2, f 3))) ∘
          (fun (g : Fin 4 × Fin m → α) (b : Fin 4) (i : Fin m) ↦ g (b, i)) := rfl
    have hcur : MeasurePreserving
        (fun (g : Fin 4 × Fin m → α) (b : Fin 4) (i : Fin m) ↦ g (b, i))
        (Measure.pi fun _ : Fin 4 × Fin m ↦ μ) (Measure.pi fun _ : Fin 4 ↦ P) := by
      let eProd : (Fin 4 × Fin m) ≃ (Σ _ : Fin 4, Fin m) :=
        (Equiv.sigmaEquivProd (Fin 4) (Fin m)).symm
      have h1 : MeasurePreserving
          (MeasurableEquiv.piCongrLeft (fun _ : (Σ _ : Fin 4, Fin m) ↦ α) eProd)
          (Measure.pi fun _ : Fin 4 × Fin m ↦ μ)
          (Measure.pi fun _ : (Σ _ : Fin 4, Fin m) ↦ μ) :=
        MeasureTheory.measurePreserving_piCongrLeft (fun _ : (Σ _ : Fin 4, Fin m) ↦ μ) eProd
      exact (TauCeti.measurePreserving_piCurry (fun (_ : Fin 4) (_ : Fin m) ↦ μ)).comp h1
    have hsplit4_4 : MeasurePreserving
        (fun f : Fin 4 → (Fin m → α) ↦ ((f 0, f 1), (f 2, f 3)))
        (Measure.pi fun _ : Fin 4 ↦ P) Q := by
      refine ⟨((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)).prodMk
        ((measurable_pi_apply 2).prodMk (measurable_pi_apply 3)), ?_⟩
      symm
      refine Measure.prod_eq fun A B hA hB ↦ ?_
      rw [Measure.map_apply (((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)).prodMk
        ((measurable_pi_apply 2).prodMk (measurable_pi_apply 3))) (hA.prod hB)]
      have hpair : ∀ (i j : Fin 4), i ≠ j →
          Measure.map (fun f : Fin 4 → (Fin m → α) ↦ (f i, f j))
            (Measure.pi fun _ : Fin 4 ↦ P) = P.prod P := fun i j hij ↦ by
        symm
        refine Measure.prod_eq fun U V hU hV ↦ ?_
        rw [Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) (hU.prod hV)]
        have hind := (iIndepFun_pi (μ := fun _ : Fin 4 ↦ P) (X := fun _ z ↦ z)
          fun _ ↦ aemeasurable_id).indepFun hij
        rw [show (fun f : Fin 4 → (Fin m → α) ↦ (f i, f j)) ⁻¹' (U ×ˢ V) =
            (Function.eval i ⁻¹' U) ∩ (Function.eval j ⁻¹' V) from rfl,
          indepFun_iff_measure_inter_preimage_eq_mul.mp hind U V hU hV,
          (measurePreserving_eval (fun _ : Fin 4 ↦ P) i).measure_preimage hU.nullMeasurableSet,
          (measurePreserving_eval (fun _ : Fin 4 ↦ P) j).measure_preimage hV.nullMeasurableSet]
      have hblock_indep : IndepFun
          (fun f : Fin 4 → (Fin m → α) ↦ (f 0, f 1))
          (fun f : Fin 4 → (Fin m → α) ↦ (f 2, f 3)) (Measure.pi fun _ : Fin 4 ↦ P) := by
        let S₁ : Finset (Fin 4) := {0, 1}
        let S₂ : Finset (Fin 4) := {2, 3}
        have hdisj : Disjoint S₁ S₂ := by decide
        have hind_pi := (iIndepFun_pi (μ := fun _ : Fin 4 ↦ P) (X := fun _ z ↦ z)
          fun _ ↦ aemeasurable_id).indepFun_finset S₁ S₂ hdisj (fun i ↦ measurable_pi_apply i)
        exact hind_pi.comp ((measurable_pi_apply ⟨0, by decide⟩).prodMk
            (measurable_pi_apply ⟨1, by decide⟩))
          ((measurable_pi_apply ⟨2, by decide⟩).prodMk
            (measurable_pi_apply ⟨3, by decide⟩))
      rw [show (fun f : Fin 4 → (Fin m → α) ↦ ((f 0, f 1), (f 2, f 3))) ⁻¹' (A ×ˢ B) =
          ((fun f ↦ (f 0, f 1)) ⁻¹' A) ∩ ((fun f ↦ (f 2, f 3)) ⁻¹' B) from rfl,
        indepFun_iff_measure_inter_preimage_eq_mul.mp hblock_indep A B hA hB,
        ← Measure.map_apply ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)) hA,
        ← Measure.map_apply ((measurable_pi_apply 2).prodMk (measurable_pi_apply 3)) hB,
        hpair 0 1 (by decide), hpair 2 3 (by decide)]
    rw [he4_eq]; exact hsplit4_4.comp hcur
  have hmp_eAll : MeasurePreserving eAll (Measure.pi fun _ : Fin N ↦ μ) (Q.prod R) :=
    (hmp_e4.prod (MeasurePreserving.id R)).comp hmp_eSum
  have hsplit_eq : ∀ x : Fin N → α, split4 x = (eAll x).1 := fun x ↦ by
    have hcomp : ∀ (b : Fin 4) (i : Fin m),
        ((MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ α) eFin).symm x) (Sum.inl (b, i)) =
          x (split4Idx b i) := fun _ _ ↦ rfl
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
      funext i <;>
      exact (hcomp _ i).symm
  have hpre : split4 (α := α) (N := N) ⁻¹' G = eAll ⁻¹' (G ×ˢ Set.univ) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true, hsplit_eq x]
  rw [measureReal_def, measureReal_def, hpre, hmp_eAll.measure_preimage_equiv (G ×ˢ Set.univ),
    Measure.prod_prod, measure_univ, mul_one]

/-! ### 2. Countable Product Conditioning Helpers -/

/-- Countable lower-bound conditioning inequality on a product probability space requiring **no
measurability** on `Good₁` or `Good₂ k` (only `Measurable idx`). -/
lemma measureReal_prod_countable_good {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P₁ : Measure α) (P₂ : Measure β) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {Good₁ : Set α} {idx : α → ℕ} (hidx : Measurable idx)
    {Good₂ : ℕ → Set β} {ε₁ ε₂ : ℝ} (hε₁_nn : 0 ≤ ε₁) (hε₂_nn : 0 ≤ ε₂) (hε₂_le1 : ε₂ ≤ 1)
    (hGood₁ : 1 - ε₁ ≤ P₁.real Good₁)
    (hGood₂ : ∀ k : ℕ, (∃ a ∈ Good₁, idx a = k) → 1 - ε₂ ≤ P₂.real (Good₂ k)) :
    1 - ε₁ - ε₂ ≤ (P₁.prod P₂).real {p : α × β | p.1 ∈ Good₁ ∧ p.2 ∈ Good₂ (idx p.1)} := by
  set S : Set (α × β) := {p | p.1 ∈ Good₁ ∧ p.2 ∈ Good₂ (idx p.1)}
  set U : ℕ → Set (α × β) := fun k ↦ (idx ⁻¹' {k}) ×ˢ Set.univ
  have hU_meas : ∀ k : ℕ, MeasurableSet (U k) := fun k ↦
    (hidx (measurableSet_singleton k)).prod MeasurableSet.univ
  have hU_disj : Pairwise fun j k : ℕ ↦ Disjoint (U j) (U k) := fun j k hjk ↦
    Set.disjoint_left.mpr fun p hj hk ↦ hjk (hj.1.symm.trans hk.1)
  have hfin_le : ∀ n : ℕ,
      (∑ k ∈ Finset.range n, (P₁.prod P₂) (S ∩ U k)) ≤ (P₁.prod P₂) S := fun n ↦ by
    have hcar : ∀ m : ℕ,
        (P₁.prod P₂) S = (∑ k ∈ Finset.range m, (P₁.prod P₂) (S ∩ U k)) +
          (P₁.prod P₂) (S \ ⋃ k < m, U k) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, add_assoc]
        have hstep := measure_inter_add_sdiff (μ := P₁.prod P₂) (S \ ⋃ k < m, U k) (hU_meas m)
        have hinter : (S \ ⋃ k < m, U k) ∩ U m = S ∩ U m := by
          ext p; simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_iUnion]
          constructor
          · exact fun ⟨⟨hS, _⟩, hUm⟩ ↦ ⟨hS, hUm⟩
          · intro ⟨hS, hUm⟩
            refine ⟨⟨hS, ?_⟩, hUm⟩
            rintro ⟨k, hkm, hUk⟩
            exact Set.disjoint_left.mp (hU_disj (Nat.ne_of_lt hkm)) hUk hUm
        have hdiff : (S \ ⋃ k < m, U k) \ U m = S \ ⋃ k < m + 1, U k := by
          ext p; simp only [Set.mem_sdiff, Set.mem_iUnion]
          constructor
          · rintro ⟨⟨hS, hlt⟩, hnm⟩
            refine ⟨hS, ?_⟩
            rintro ⟨k, hk, hUk⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h1 | rfl
            · exact hlt ⟨k, h1, hUk⟩
            · exact hnm hUk
          · rintro ⟨hS, hlt⟩
            exact ⟨⟨hS, fun ⟨k, hkm, hUk⟩ ↦ hlt ⟨k, Nat.lt_succ_of_lt hkm, hUk⟩⟩,
              fun hUm ↦ hlt ⟨m, Nat.lt_succ_self m, hUm⟩⟩
        rw [hinter, hdiff] at hstep
        rw [ih, ← hstep]
    rw [hcar n]; exact le_self_add
  have htsum_le : (∑' k : ℕ, (P₁.prod P₂) (S ∩ U k)) ≤ (P₁.prod P₂) S :=
    ENNReal.tsum_le_of_sum_range_le hfin_le
  have hterm_ge : ∀ k : ℕ,
      P₁ (Good₁ ∩ idx ⁻¹' {k}) * ENNReal.ofReal (1 - ε₂) ≤ (P₁.prod P₂) (S ∩ U k) := fun k ↦ by
    have hrect : S ∩ U k = (Good₁ ∩ idx ⁻¹' {k}) ×ˢ Good₂ k := by
      ext ⟨a, b⟩
      simp only [S, U, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_preimage,
        Set.mem_singleton_iff, Set.mem_univ, and_true]
      constructor
      · rintro ⟨⟨ha, hb⟩, hk⟩; exact ⟨⟨ha, hk⟩, hk ▸ hb⟩
      · rintro ⟨⟨ha, hk⟩, hb⟩; exact ⟨⟨ha, hk.symm ▸ hb⟩, hk⟩
    rw [hrect, Measure.prod_prod]
    by_cases hne : ∃ a ∈ Good₁, idx a = k
    · refine mul_le_mul' le_rfl ?_
      have h2 := hGood₂ k hne
      rw [measureReal_def] at h2
      rw [← ENNReal.ofReal_toReal (measure_ne_top P₂ (Good₂ k))]
      exact ENNReal.ofReal_le_ofReal h2
    · have hempty : Good₁ ∩ idx ⁻¹' {k} = ∅ := by
        ext a; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false]
        intro ⟨ha, hk⟩; exact hne ⟨a, ha, hk⟩
      rw [hempty, measure_empty, zero_mul, zero_mul]
  have hG1_le_tsum : P₁ Good₁ ≤ ∑' k : ℕ, P₁ (Good₁ ∩ idx ⁻¹' {k}) := by
    have hcov : Good₁ ⊆ ⋃ k : ℕ, Good₁ ∩ idx ⁻¹' {k} := fun a ha ↦
      Set.mem_iUnion.mpr ⟨idx a, ha, rfl⟩
    exact (measure_mono hcov).trans (measure_iUnion_le _)
  have hprod_ge : P₁ Good₁ * ENNReal.ofReal (1 - ε₂) ≤ (P₁.prod P₂) S :=
    calc P₁ Good₁ * ENNReal.ofReal (1 - ε₂)
        ≤ (∑' k : ℕ, P₁ (Good₁ ∩ idx ⁻¹' {k})) * ENNReal.ofReal (1 - ε₂) :=
          mul_le_mul' hG1_le_tsum le_rfl
      _ = ∑' k : ℕ, (P₁ (Good₁ ∩ idx ⁻¹' {k}) * ENNReal.ofReal (1 - ε₂)) :=
          ENNReal.tsum_mul_right.symm
      _ ≤ ∑' k : ℕ, (P₁.prod P₂) (S ∩ U k) := tsum_le_tsum hterm_ge
      _ ≤ (P₁.prod P₂) S := htsum_le
  have hreal : P₁.real Good₁ * (1 - ε₂) ≤ (P₁.prod P₂).real S := by
    have h1 := ENNReal.toReal_mono (measure_ne_top _ _) hprod_ge
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at h1
    exact h1
  have hmul : (1 - ε₁) * (1 - ε₂) ≤ P₁.real Good₁ * (1 - ε₂) :=
    mul_le_mul_of_nonneg_right hGood₁ (by linarith)
  nlinarith

/-- Countable conditioning inequality on a product probability space: if `idx : α → ℕ` is
measurable and for every `k` satisfying `Good₁ a ∧ idx a = k` the conditional bad set `Bad₂ k`
has measure at most `ε₂`, then the joint bad event has measure at most `P₁(Good₁ᶜ) + ε₂`. -/
lemma measureReal_prod_countable_cond {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P₁ : Measure α) (P₂ : Measure β) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {Good₁ : Set α} {idx : α → ℕ} (hidx : Measurable idx)
    {Bad₂ : ℕ → Set β} {ε₂ : ℝ} (hε₂_nn : 0 ≤ ε₂)
    (hBad₂ : ∀ k : ℕ, (∃ a ∈ Good₁, idx a = k) → P₂.real (Bad₂ k) ≤ ε₂) :
    (P₁.prod P₂).real {p : α × β | ¬ (p.1 ∈ Good₁ ∧ p.2 ∉ Bad₂ (idx p.1))} ≤
      P₁.real Good₁ᶜ + ε₂ := by
  have hsub : {p : α × β | ¬ (p.1 ∈ Good₁ ∧ p.2 ∉ Bad₂ (idx p.1))} ⊆
      (Good₁ᶜ ×ˢ Set.univ) ∪ ⋃ k : ℕ, ((Good₁ ∩ (idx ⁻¹' {k})) ×ˢ Bad₂ k) := by
    intro p hp
    simp only [Set.mem_ofPred_eq, not_and, Classical.not_not] at hp
    by_cases h1 : p.1 ∈ Good₁
    · exact Or.inr (Set.mem_iUnion.mpr ⟨idx p.1, ⟨⟨h1, rfl⟩, hp h1⟩⟩)
    · exact Or.inl ⟨h1, trivial⟩
  have hle1 : (P₁.prod P₂).real {p : α × β | ¬ (p.1 ∈ Good₁ ∧ p.2 ∉ Bad₂ (idx p.1))} ≤
      (P₁.prod P₂).real (Good₁ᶜ ×ˢ Set.univ) +
        (P₁.prod P₂).real (⋃ k : ℕ, ((Good₁ ∩ (idx ⁻¹' {k})) ×ˢ Bad₂ k)) :=
    (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  have hterm1 : (P₁.prod P₂).real (Good₁ᶜ ×ˢ Set.univ) = P₁.real Good₁ᶜ := by
    rw [measureReal_def, Measure.prod_prod, measure_univ, mul_one, measureReal_def]
  have hpiece : ∀ k : ℕ,
      (P₁.prod P₂) ((Good₁ ∩ (idx ⁻¹' {k})) ×ˢ Bad₂ k) ≤
        P₁ (idx ⁻¹' {k}) * ENNReal.ofReal ε₂ := fun k ↦ by
    rw [Measure.prod_prod]
    by_cases hne : ∃ a ∈ Good₁, idx a = k
    · refine mul_le_mul' (measure_mono Set.inter_subset_right) ?_
      have hle := hBad₂ k hne
      rw [measureReal_def] at hle
      rw [← ENNReal.ofReal_toReal (measure_ne_top P₂ (Bad₂ k))]
      exact ENNReal.ofReal_le_ofReal hle
    · have hempty : Good₁ ∩ (idx ⁻¹' {k}) = ∅ := by
        ext a; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false]
        intro ⟨ha, hk⟩; exact hne ⟨a, ha, hk⟩
      rw [hempty, measure_empty, zero_mul]; exact zero_le
  have hsum_disj : (∑' k : ℕ, P₁ (idx ⁻¹' {k})) = 1 := by
    have hdisj : Pairwise fun j k : ℕ ↦ Disjoint (idx ⁻¹' {j}) (idx ⁻¹' {k}) := fun j k hjk ↦
      Set.disjoint_left.mpr fun a hj hk ↦ hjk (hj.symm.trans hk)
    rw [← measure_iUnion hdisj fun k ↦ hidx (measurableSet_singleton k),
      show (⋃ k : ℕ, idx ⁻¹' {k}) = Set.univ by
        ext a; simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ,
          iff_true]; exact ⟨idx a, rfl⟩,
      measure_univ]
  have hterm2 : (P₁.prod P₂).real (⋃ k : ℕ, ((Good₁ ∩ (idx ⁻¹' {k})) ×ˢ Bad₂ k)) ≤ ε₂ := by
    rw [measureReal_def]
    refine ENNReal.toReal_le_of_le_ofReal hε₂_nn ?_
    calc (P₁.prod P₂) (⋃ k : ℕ, ((Good₁ ∩ (idx ⁻¹' {k})) ×ˢ Bad₂ k))
        ≤ ∑' k : ℕ, (P₁.prod P₂) ((Good₁ ∩ (idx ⁻¹' {k})) ×ˢ Bad₂ k) := measure_iUnion_le _
      _ ≤ ∑' k : ℕ, (P₁ (idx ⁻¹' {k}) * ENNReal.ofReal ε₂) := tsum_le_tsum hpiece
      _ = (∑' k : ℕ, P₁ (idx ⁻¹' {k})) * ENNReal.ofReal ε₂ := ENNReal.tsum_mul_right
      _ = ENNReal.ofReal ε₂ := by rw [hsum_disj, one_mul]
  linarith

/-! ### 3. Countable Rational-Matrix Quantization of the `E`-Subspace Proxy -/

/-- Surjective enumeration of all `d × d` rational matrices. -/
noncomputable def ratMatrixEnum (d : ℕ) : ℕ → Matrix (Fin d) (Fin d) ℚ :=
  fun n ↦ Matrix.of (Classical.choose (exists_surjective_nat (Fin d → Fin d → ℚ)) n)

lemma ratMatrixEnum_def (d n : ℕ) :
    ratMatrixEnum d n =
      Matrix.of (Classical.choose (exists_surjective_nat (Fin d → Fin d → ℚ)) n) := by
  unfold ratMatrixEnum; rfl

lemma ratMatrixEnum_surjective (d : ℕ) : Function.Surjective (ratMatrixEnum d) := by
  intro M
  obtain ⟨n, hn⟩ :=
    Classical.choose_spec (exists_surjective_nat (Fin d → Fin d → ℚ)) (fun i j ↦ M i j)
  refine ⟨n, ?_⟩
  ext i j
  exact congrFun (congrFun hn i) j

/-- Real matrix obtained by casting entries of `Q : Matrix (Fin d) (Fin d) ℚ` to `ℝ`. -/
@[expose]
def ratMatrixReal {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℚ) : Matrix (Fin d) (Fin d) ℝ :=
  Q.map (Rat.cast : ℚ → ℝ)

lemma ratMatrixReal_def {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℚ) :
    ratMatrixReal Q = Q.map (Rat.cast : ℚ → ℝ) := rfl

/-- Symmetric 1-homogeneous seminorm proxy `u ↦ √(max 0 (uᵀ Q u))` induced by a rational matrix. -/
@[expose]
noncomputable def ratQuadStd {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℚ)
    (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (max 0 (quadForm (ratMatrixReal Q) u))

lemma ratQuadStd_def {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℚ) (u : EuclideanSpace ℝ (Fin d)) :
    ratQuadStd Q u = Real.sqrt (max 0 (quadForm (ratMatrixReal Q) u)) := rfl

lemma ratQuadStd_smul {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℚ) {c : ℝ} (hc : 0 ≤ c)
    (u : EuclideanSpace ℝ (Fin d)) :
    ratQuadStd Q (c • u) = c * ratQuadStd Q u := by
  rw [ratQuadStd_def, ratQuadStd_def, quadForm_smul]
  have hmax : max 0 (c ^ 2 * quadForm (ratMatrixReal Q) u) =
      c ^ 2 * max 0 (quadForm (ratMatrixReal Q) u) := by
    rw [mul_max_of_nonneg _ _ (sq_nonneg c), mul_zero]
  rw [hmax, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

lemma ratQuadStd_neg {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℚ) (u : EuclideanSpace ℝ (Fin d)) :
    ratQuadStd Q (-u) = ratQuadStd Q u := by
  rw [ratQuadStd_def, ratQuadStd_def, show -u = (-1 : ℝ) • u by simp, quadForm_smul]
  norm_num

/-- Countable dense subset of `subspaceUnitSphere E` for measurable testing on `E ∩ S^{d-1}`. -/
noncomputable def subspaceSphereDense {d : ℕ}
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)) :=
  Classical.choose (exists_countable_dense_subset (subspaceUnitSphere E))

lemma subspaceSphereDense_def {d : ℕ} (E : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    subspaceSphereDense E =
      Classical.choose (exists_countable_dense_subset (subspaceUnitSphere E)) := by
  unfold subspaceSphereDense; rfl

lemma subspaceSphereDense_subset {d : ℕ} (E : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    subspaceSphereDense E ⊆ subspaceUnitSphere E :=
  (Classical.choose_spec (exists_countable_dense_subset (subspaceUnitSphere E))).1

lemma subspaceSphereDense_countable {d : ℕ} (E : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    (subspaceSphereDense E).Countable :=
  (Classical.choose_spec (exists_countable_dense_subset (subspaceUnitSphere E))).2.1

lemma subspaceSphereDense_dense {d : ℕ} (E : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    subspaceUnitSphere E ⊆ closure (subspaceSphereDense E) :=
  (Classical.choose_spec (exists_countable_dense_subset (subspaceUnitSphere E))).2.2

/-- Compatibility predicate testing whether `ratMatrixEnum d j` matches `momVarianceEst` within
factors `[3/4, 5/4]` on the countable dense set `subspaceSphereDense E`. -/
@[expose]
def IsGoodRatProxy {d N n m : ℕ} [NeZero n] (hnm : n * m ≤ N)
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (j : ℕ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ u ∈ subspaceSphereDense E,
    (3 / 4 : ℝ) * momVarianceEst hnm x u ≤ quadForm (ratMatrixReal (ratMatrixEnum d j)) u ∧
      quadForm (ratMatrixReal (ratMatrixEnum d j)) u ≤ (5 / 4 : ℝ) * momVarianceEst hnm x u

lemma isGoodRatProxy_def {d N n m : ℕ} [NeZero n] (hnm : n * m ≤ N)
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (j : ℕ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    IsGoodRatProxy hnm E j x =
      ∀ u ∈ subspaceSphereDense E,
        (3 / 4 : ℝ) * momVarianceEst hnm x u ≤ quadForm (ratMatrixReal (ratMatrixEnum d j)) u ∧
          quadForm (ratMatrixReal (ratMatrixEnum d j)) u ≤
            (5 / 4 : ℝ) * momVarianceEst hnm x u := rfl

lemma measurableSet_isGoodRatProxy {d N n m : ℕ} [NeZero n] (hnm : n * m ≤ N)
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (j : ℕ) :
    MeasurableSet {x : Fin N → EuclideanSpace ℝ (Fin d) | IsGoodRatProxy hnm E j x} := by
  have hmom_meas : ∀ u : EuclideanSpace ℝ (Fin d),
      Measurable (fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦ momVarianceEst hnm x u) := fun u ↦ by
    have hmap : Measurable (fun (x : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin n) (i : Fin m) ↦
        ⟪x (varBlockIdx hnm b i), u⟫ ^ 2) :=
      measurable_pi_iff.mpr fun b ↦ measurable_pi_iff.mpr fun i ↦
        ((continuous_id.inner continuous_const).pow 2).measurable.comp (measurable_pi_apply _)
    have heq : (fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦ momVarianceEst hnm x u) =
        fun x ↦ ProbabilityTheory.medianOfMeans (fun b i ↦ ⟪x (varBlockIdx hnm b i), u⟫ ^ 2) :=
      funext fun x ↦ momVarianceEst_def hnm x u
    rw [heq]; exact ProbabilityTheory.measurable_medianOfMeans.comp hmap
  have heq : {x : Fin N → EuclideanSpace ℝ (Fin d) | IsGoodRatProxy hnm E j x} =
      ⋂ u ∈ subspaceSphereDense E,
        ({x | (3 / 4 : ℝ) * momVarianceEst hnm x u ≤
            quadForm (ratMatrixReal (ratMatrixEnum d j)) u} ∩
         {x | quadForm (ratMatrixReal (ratMatrixEnum d j)) u ≤
            (5 / 4 : ℝ) * momVarianceEst hnm x u}) := by
    ext x; simp [isGoodRatProxy_def]
  rw [heq]
  exact MeasurableSet.biInter (subspaceSphereDense_countable E) fun u _ ↦
    (measurableSet_le (measurable_const.mul (hmom_meas u)) measurable_const).inter
      (measurableSet_le measurable_const (measurable_const.mul (hmom_meas u)))

/-- Measurable selector choosing the least rational matrix index `j` satisfying `IsGoodRatProxy`
(or `0` if none exists). -/
@[expose]
noncomputable def proxyIdx {d N n m : ℕ} [NeZero n] (hnm : n * m ≤ N)
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (x : Fin N → EuclideanSpace ℝ (Fin d)) : ℕ :=
  @dite _ (∃ j : ℕ, IsGoodRatProxy hnm E j x) (Classical.propDecidable _)
    (fun h ↦ @Nat.find (fun j ↦ IsGoodRatProxy hnm E j x) (Classical.decPred _) h)
    (fun _ ↦ 0)

lemma proxyIdx_def {d N n m : ℕ} [NeZero n] (hnm : n * m ≤ N)
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    proxyIdx hnm E x =
      @dite _ (∃ j : ℕ, IsGoodRatProxy hnm E j x) (Classical.propDecidable _)
        (fun h ↦ @Nat.find (fun j ↦ IsGoodRatProxy hnm E j x) (Classical.decPred _) h)
        (fun _ ↦ 0) := rfl

lemma proxyIdx_spec_of_exists {d N n m : ℕ} [NeZero n] (hnm : n * m ≤ N)
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    {x : Fin N → EuclideanSpace ℝ (Fin d)}
    (hex : ∃ j : ℕ, IsGoodRatProxy hnm E j x) :
    IsGoodRatProxy hnm E (proxyIdx hnm E x) x ∧
      ∀ j < proxyIdx hnm E x, ¬ IsGoodRatProxy hnm E j x := by
  classical
  have hval : proxyIdx hnm E x = Nat.find hex := by
    rw [proxyIdx_def, dite_eq_left_of_eq_true (eq_true hex)]
  rw [hval]
  exact ⟨Nat.find_spec hex, fun j hj ↦ Nat.find_min hex hj⟩

lemma proxyIdx_eq_zero_of_not_exists {d N n m : ℕ} [NeZero n] (hnm : n * m ≤ N)
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    {x : Fin N → EuclideanSpace ℝ (Fin d)}
    (hnone : ¬ ∃ j : ℕ, IsGoodRatProxy hnm E j x) :
    proxyIdx hnm E x = 0 := by
  classical
  rw [proxyIdx_def, dite_eq_right_of_eq_false (eq_false hnone)]

lemma measurable_proxyIdx {d N n m : ℕ} [NeZero n] (hnm : n * m ≤ N)
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    Measurable (proxyIdx hnm E) := by
  intro s _hs
  rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
  refine MeasurableSet.biUnion (Set.to_countable s) fun k _ ↦ ?_
  have hS : ∀ j : ℕ, MeasurableSet {x | IsGoodRatProxy hnm E j x} :=
    measurableSet_isGoodRatProxy hnm E
  by_cases hk : k = 0
  · subst hk
    have hpre : proxyIdx hnm E ⁻¹' {0} =
        {x | IsGoodRatProxy hnm E 0 x} ∪ (⋂ j : ℕ, {x | IsGoodRatProxy hnm E j x}ᶜ) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_ofPred_eq,
        Set.mem_iInter, Set.mem_compl_iff]
      constructor
      · intro h
        by_cases hex : ∃ j : ℕ, IsGoodRatProxy hnm E j x
        · exact Or.inl (h ▸ (proxyIdx_spec_of_exists hnm E hex).1)
        · exact Or.inr fun j hj ↦ hex ⟨j, hj⟩
      · rintro (h0 | hnone)
        · have hex : ∃ j : ℕ, IsGoodRatProxy hnm E j x := ⟨0, h0⟩
          by_contra hne
          exact (proxyIdx_spec_of_exists hnm E hex).2 0 (Nat.pos_of_ne_zero hne) h0
        · exact proxyIdx_eq_zero_of_not_exists hnm E fun ⟨j, hj⟩ ↦ hnone j hj
    rw [hpre]
    exact (hS 0).union (MeasurableSet.iInter fun j ↦ (hS j).compl)
  · have hpre : proxyIdx hnm E ⁻¹' {k} =
        {x | IsGoodRatProxy hnm E k x} ∩ ⋂ j < k, {x | IsGoodRatProxy hnm E j x}ᶜ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_iInter, Set.mem_compl_iff]
      constructor
      · intro h
        by_cases hex : ∃ j : ℕ, IsGoodRatProxy hnm E j x
        · have hsp := proxyIdx_spec_of_exists hnm E hex
          rw [h] at hsp
          exact hsp
        · have h0 := proxyIdx_eq_zero_of_not_exists hnm E hex
          exact absurd (h0.symm.trans h) (Ne.symm hk)
      · rintro ⟨hk_good, hprev⟩
        have hex : ∃ j : ℕ, IsGoodRatProxy hnm E j x := ⟨k, hk_good⟩
        have hsp := proxyIdx_spec_of_exists hnm E hex
        refine le_antisymm ?_ ?_
        · by_contra hgt; push Not at hgt
          exact hsp.2 k hgt hk_good
        · by_contra hlt; push Not at hlt
          exact hprev (proxyIdx hnm E x) hlt hsp.1
    rw [hpre]
    exact (hS k).inter (MeasurableSet.biInter (Set.to_countable _) fun j _ ↦ (hS j).compl)

private lemma continuous_quadForm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (fun u : EuclideanSpace ℝ (Fin d) ↦ quadForm A u) := by
  have heq : (fun u : EuclideanSpace ℝ (Fin d) ↦ quadForm A u) =
      fun u ↦ ⟪u, (Matrix.toEuclideanCLM (𝕜 := ℝ) A) u⟫ := by
    ext u; rw [quadForm_def, ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]; rfl
  rw [heq]
  exact continuous_id.inner (Matrix.toEuclideanCLM (𝕜 := ℝ) A).continuous

/-- Existence of a rational matrix approximating a positive definite matrix `S` within relative
factor `[9/10, 11/10]` on quadratic forms. -/
lemma exists_ratMatrix_approx_posDef {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    ∃ j : ℕ, ∀ u : EuclideanSpace ℝ (Fin d),
      (9 / 10 : ℝ) * quadForm S u ≤ quadForm (ratMatrixReal (ratMatrixEnum d j)) u ∧
        quadForm (ratMatrixReal (ratMatrixEnum d j)) u ≤ (11 / 10 : ℝ) * quadForm S u := by
  by_cases hd : d = 0
  · subst hd
    refine ⟨0, fun u ↦ ?_⟩
    have hu : u = 0 := Subsingleton.elim u 0
    subst hu; simp [quadForm_def]
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
  have hcomp : IsCompact (unitSphere d) := by rw [unitSphere_def]; exact isCompact_sphere 0 1
  have hne : (unitSphere d).Nonempty := ⟨EuclideanSpace.single ⟨0, hd_pos⟩ 1, by simp⟩
  obtain ⟨u₀, hu₀, hmin⟩ := hcomp.exists_isMinOn hne (continuous_quadForm S).continuousOn
  have hu₀_ne : u₀ ≠ 0 := by
    intro h; have := mem_unitSphere_iff.mp hu₀; rw [h, norm_zero] at this; norm_num at this
  have hm_pos : 0 < quadForm S u₀ := quadForm_pos_of_posDef hS hu₀_ne
  set ε : ℝ := quadForm S u₀ / (10 * (d : ℝ))
  have hε_pos : 0 < ε := by positivity
  have hex : ∀ i k : Fin d, ∃ q : ℚ, |(q : ℝ) - S i k| < ε := fun i k ↦ by
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (sub_lt_self (S i k) hε_pos)
    exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose Q hQ using hex
  let Qm : Matrix (Fin d) (Fin d) ℚ := Matrix.of Q
  obtain ⟨j, hj⟩ := ratMatrixEnum_surjective d Qm
  refine ⟨j, fun u ↦ ?_⟩
  by_cases hu : u = 0
  · subst hu; simp [quadForm_def]
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
  set v : EuclideanSpace ℝ (Fin d) := ‖u‖⁻¹ • u
  have hv : v ∈ unitSphere d := by
    rw [mem_unitSphere_iff, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hun.ne']
  have hdiff_v : |quadForm (ratMatrixReal (ratMatrixEnum d j)) v - quadForm S v| ≤
      (1 / 10 : ℝ) * quadForm S v := by
    have hrew : quadForm (ratMatrixReal (ratMatrixEnum d j)) v - quadForm S v =
        ∑ i : Fin d, ∑ k : Fin d, v.ofLp i * ((Q i k : ℝ) - S i k) * v.ofLp k := by
      rw [hj, quadForm_eq_dotProduct, quadForm_eq_dotProduct, ratMatrixReal_def]
      simp only [dotProduct, Matrix.mulVec, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Matrix.map_apply, Qm, Matrix.of_apply]; ring
    rw [hrew]
    have hsum_le : |∑ i : Fin d, ∑ k : Fin d, v.ofLp i * ((Q i k : ℝ) - S i k) * v.ofLp k| ≤
        (d : ℝ) * ε := by
      calc |∑ i : Fin d, ∑ k : Fin d, v.ofLp i * ((Q i k : ℝ) - S i k) * v.ofLp k|
          ≤ ∑ i : Fin d, |∑ k : Fin d, v.ofLp i * ((Q i k : ℝ) - S i k) * v.ofLp k| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin d, ∑ k : Fin d, |v.ofLp i * ((Q i k : ℝ) - S i k) * v.ofLp k| :=
            Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin d, ∑ k : Fin d, (|v.ofLp i| * |v.ofLp k|) * ε :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ by
              rw [abs_mul, abs_mul]
              calc |v.ofLp i| * |(Q i k : ℝ) - S i k| * |v.ofLp k|
                  = (|v.ofLp i| * |v.ofLp k|) * |(Q i k : ℝ) - S i k| := by ring
                _ ≤ (|v.ofLp i| * |v.ofLp k|) * ε :=
                    mul_le_mul_of_nonneg_left (hQ i k).le (by positivity)
        _ = (∑ i : Fin d, |v.ofLp i|) ^ 2 * ε := by
            rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_mul]
        _ ≤ (d : ℝ) * ε := by
            have hcs : (∑ i : Fin d, |v.ofLp i|) ^ 2 ≤ (d : ℝ) * ∑ i : Fin d, |v.ofLp i| ^ 2 := by
              have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
                (fun _ ↦ (1 : ℝ)) (fun i ↦ |v.ofLp i|)
              simpa [Finset.card_fin] using h
            have hnorm_sq : ∑ i : Fin d, |v.ofLp i| ^ 2 = 1 := by
              have hn := mem_unitSphere_iff.mp hv
              have hsq : ‖v‖ ^ 2 = 1 := by rw [hn, one_pow]
              rw [EuclideanSpace.norm_sq_eq] at hsq
              simpa [Real.norm_eq_abs] using hsq
            rw [hnorm_sq, mul_one] at hcs
            exact mul_le_mul_of_nonneg_right hcs hε_pos.le
    have hde : (d : ℝ) * ε = (1 / 10 : ℝ) * quadForm S u₀ := by
      have hd_rpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
      simp only [ε]; field_simp [hd_rpos.ne']
    have hmin_v : quadForm S u₀ ≤ quadForm S v := hmin hv
    linarith
  have hv_bds := abs_le.mp hdiff_v
  have hu_eq : u = ‖u‖ • v := by simp [v, smul_smul, mul_inv_cancel₀ hun.ne']
  have hq_u : ∀ A : Matrix (Fin d) (Fin d) ℝ, quadForm A u = ‖u‖ ^ 2 * quadForm A v := fun A ↦ by
    conv_lhs => rw [hu_eq]
    exact quadForm_smul A ‖u‖ v
  rw [hq_u S, hq_u (ratMatrixReal (ratMatrixEnum d j))]
  constructor
  · calc (9 / 10 : ℝ) * (‖u‖ ^ 2 * quadForm S v)
        = ‖u‖ ^ 2 * ((9 / 10 : ℝ) * quadForm S v) := by ring
      _ ≤ ‖u‖ ^ 2 * quadForm (ratMatrixReal (ratMatrixEnum d j)) v :=
          mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  · calc ‖u‖ ^ 2 * quadForm (ratMatrixReal (ratMatrixEnum d j)) v
        ≤ ‖u‖ ^ 2 * ((11 / 10 : ℝ) * quadForm S v) :=
          mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      _ = (11 / 10 : ℝ) * (‖u‖ ^ 2 * quadForm S v) := by ring

/-- On the good estimation event on `E` (relative error `≤ 1/10`), `proxyIdx hnm E x` selects a
rational matrix whose `ratQuadStd` proxy is sandwiched in `[1/2, 3/2] * marginalStd μ` on `E`. -/
lemma ratQuadStd_sandwich_of_good {d N n m : ℕ} [NeZero n] (hnm : n * m ≤ N)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ2 : MemLp id 2 μ) (hmean : ∫ x, x ∂μ = 0) (hpos : (TauCeti.covMatrix μ).PosDef)
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    {x : Fin N → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ u ∈ E, |momVarianceEst hnm x u - marginalVar μ u| ≤ (1 / 10 : ℝ) * marginalVar μ u) :
    ∀ u ∈ E,
      (1 / 2 : ℝ) * marginalStd μ u ≤ ratQuadStd (ratMatrixEnum d (proxyIdx hnm E x)) u ∧
        ratQuadStd (ratMatrixEnum d (proxyIdx hnm E x)) u ≤ (3 / 2 : ℝ) * marginalStd μ u := by
  obtain ⟨j₀, hj₀⟩ := exists_ratMatrix_approx_posDef hpos
  have hj₀_good : IsGoodRatProxy hnm E j₀ x := fun u hu ↦ by
    have huE : u ∈ E := (mem_subspaceUnitSphere_iff.mp (subspaceSphereDense_subset E hu)).2
    have hxu := abs_le.mp (hx u huE)
    have hqv := hj₀ u
    rw [← marginalVar_eq_quadForm_covMatrix hμ2 hmean u] at hqv
    have hmv_nn := marginalVar_nonneg μ u
    exact ⟨by linarith, by linarith⟩
  have hex : ∃ j : ℕ, IsGoodRatProxy hnm E j x := ⟨j₀, hj₀_good⟩
  set j := proxyIdx hnm E x
  have hj_good : IsGoodRatProxy hnm E j x := (proxyIdx_spec_of_exists hnm E hex).1
  have hdense_bds : ∀ u ∈ subspaceSphereDense E,
      (27 / 40 : ℝ) * quadForm (TauCeti.covMatrix μ) u ≤
          quadForm (ratMatrixReal (ratMatrixEnum d j)) u ∧
        quadForm (ratMatrixReal (ratMatrixEnum d j)) u ≤
          (55 / 40 : ℝ) * quadForm (TauCeti.covMatrix μ) u := fun u hu ↦ by
    have huE : u ∈ E := (mem_subspaceUnitSphere_iff.mp (subspaceSphereDense_subset E hu)).2
    have hxu := abs_le.mp (hx u huE)
    have hju := hj_good u hu
    rw [marginalVar_eq_quadForm_covMatrix hμ2 hmean u] at hxu
    exact ⟨by linarith, by linarith⟩
  have hsphere_bds : ∀ u ∈ subspaceUnitSphere E,
      (27 / 40 : ℝ) * quadForm (TauCeti.covMatrix μ) u ≤
          quadForm (ratMatrixReal (ratMatrixEnum d j)) u ∧
        quadForm (ratMatrixReal (ratMatrixEnum d j)) u ≤
          (55 / 40 : ℝ) * quadForm (TauCeti.covMatrix μ) u := fun u hu ↦ by
    have hu_cl : u ∈ closure (subspaceSphereDense E) := subspaceSphereDense_dense E hu
    have hcl_lo : IsClosed {v : EuclideanSpace ℝ (Fin d) |
        (27 / 40 : ℝ) * quadForm (TauCeti.covMatrix μ) v ≤
          quadForm (ratMatrixReal (ratMatrixEnum d j)) v} :=
      isClosed_le (continuous_const.mul (continuous_quadForm _)) (continuous_quadForm _)
    have hcl_hi : IsClosed {v : EuclideanSpace ℝ (Fin d) |
        quadForm (ratMatrixReal (ratMatrixEnum d j)) v ≤
          (55 / 40 : ℝ) * quadForm (TauCeti.covMatrix μ) v} :=
      isClosed_le (continuous_quadForm _) (continuous_const.mul (continuous_quadForm _))
    exact ⟨closure_minimal (fun v hv ↦ (hdense_bds v hv).1) hcl_lo hu_cl,
      closure_minimal (fun v hv ↦ (hdense_bds v hv).2) hcl_hi hu_cl⟩
  intro u hu
  by_cases hu0 : u = 0
  · subst hu0; simp [ratQuadStd_def, quadForm_def, marginalStd_def, marginalVar_def]
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  set v : EuclideanSpace ℝ (Fin d) := ‖u‖⁻¹ • u
  have hv : v ∈ subspaceUnitSphere E := mem_subspaceUnitSphere_iff.mpr
    ⟨by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hun.ne'], E.smul_mem _ hu⟩
  have hvb := hsphere_bds v hv
  have hu_eq : u = ‖u‖ • v := by simp [v, smul_smul, mul_inv_cancel₀ hun.ne']
  have hq_u : ∀ A : Matrix (Fin d) (Fin d) ℝ, quadForm A u = ‖u‖ ^ 2 * quadForm A v := fun A ↦ by
    conv_lhs => rw [hu_eq]
    exact quadForm_smul A ‖u‖ v
  have hub_lo :
      (27 / 40 : ℝ) * marginalVar μ u ≤ quadForm (ratMatrixReal (ratMatrixEnum d j)) u := by
    rw [marginalVar_eq_quadForm_covMatrix hμ2 hmean u, hq_u _, hq_u _]
    calc (27 / 40 : ℝ) * (‖u‖ ^ 2 * quadForm (TauCeti.covMatrix μ) v)
        = ‖u‖ ^ 2 * ((27 / 40 : ℝ) * quadForm (TauCeti.covMatrix μ) v) := by ring
      _ ≤ ‖u‖ ^ 2 * quadForm (ratMatrixReal (ratMatrixEnum d j)) v :=
          mul_le_mul_of_nonneg_left hvb.1 (sq_nonneg _)
  have hub_hi :
      quadForm (ratMatrixReal (ratMatrixEnum d j)) u ≤ (55 / 40 : ℝ) * marginalVar μ u := by
    rw [marginalVar_eq_quadForm_covMatrix hμ2 hmean u, hq_u _, hq_u _]
    calc ‖u‖ ^ 2 * quadForm (ratMatrixReal (ratMatrixEnum d j)) v
        ≤ ‖u‖ ^ 2 * ((55 / 40 : ℝ) * quadForm (TauCeti.covMatrix μ) v) :=
          mul_le_mul_of_nonneg_left hvb.2 (sq_nonneg _)
      _ = (55 / 40 : ℝ) * (‖u‖ ^ 2 * quadForm (TauCeti.covMatrix μ) v) := by ring
  have hmv_nn := marginalVar_nonneg μ u
  have hq_nn : 0 ≤ quadForm (ratMatrixReal (ratMatrixEnum d j)) u := by linarith
  rw [ratQuadStd_def, max_eq_right hq_nn, marginalStd_def]
  constructor
  · calc (1 / 2 : ℝ) * Real.sqrt (marginalVar μ u)
        = Real.sqrt ((1 / 4 : ℝ) * marginalVar μ u) := by
          rw [Real.sqrt_mul (by norm_num), show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by
            rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num]
      _ ≤ Real.sqrt (quadForm (ratMatrixReal (ratMatrixEnum d j)) u) :=
          Real.sqrt_le_sqrt (by linarith)
  · calc Real.sqrt (quadForm (ratMatrixReal (ratMatrixEnum d j)) u)
        ≤ Real.sqrt ((9 / 4 : ℝ) * marginalVar μ u) := Real.sqrt_le_sqrt (by linarith)
      _ = (3 / 2 : ℝ) * Real.sqrt (marginalVar μ u) := by
          rw [Real.sqrt_mul (by norm_num), show Real.sqrt (9 / 4 : ℝ) = 3 / 2 by
            rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num]

/-! ### 4. Data-Dependent Weighted PSD Matrix Projection -/

/-- Weighted positive semi-definite matrix projection: given a data-dependent directional
variance estimate `νHat` and weight `wHat`, returns a PSD matrix `M` satisfying
`∀ u ∈ unitSphere d, |quadForm M u - νHat u| ≤ wHat u` whenever one exists, and `0` otherwise. -/
@[expose]
noncomputable def weightedPsdProject {d : ℕ}
    (νHat wHat : EuclideanSpace ℝ (Fin d) → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  @dite _ (∃ M : Matrix (Fin d) (Fin d) ℝ, M.PosSemidef ∧
      ∀ u ∈ unitSphere d, |quadForm M u - νHat u| ≤ wHat u) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ 0)

lemma weightedPsdProject_def {d : ℕ} (νHat wHat : EuclideanSpace ℝ (Fin d) → ℝ) :
    weightedPsdProject νHat wHat =
      @dite _ (∃ M : Matrix (Fin d) (Fin d) ℝ, M.PosSemidef ∧
          ∀ u ∈ unitSphere d, |quadForm M u - νHat u| ≤ wHat u) (Classical.propDecidable _)
        (fun h ↦ Classical.choose h) (fun _ ↦ 0) := rfl

lemma posSemidef_weightedPsdProject {d : ℕ} (νHat wHat : EuclideanSpace ℝ (Fin d) → ℝ) :
    (weightedPsdProject νHat wHat).PosSemidef := by
  classical
  rw [weightedPsdProject_def]
  split_ifs with h
  · exact (Classical.choose_spec h).1
  · exact Matrix.PosSemidef.zero

lemma abs_quadForm_weightedPsdProject_sub_le {d : ℕ}
    {νHat wHat : EuclideanSpace ℝ (Fin d) → ℝ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    (hfeas : ∀ u ∈ unitSphere d, |quadForm S u - νHat u| ≤ wHat u)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ unitSphere d) :
    |quadForm (weightedPsdProject νHat wHat - S) u| ≤ 2 * wHat u := by
  classical
  have hex : ∃ M : Matrix (Fin d) (Fin d) ℝ, M.PosSemidef ∧
      ∀ v ∈ unitSphere d, |quadForm M v - νHat v| ≤ wHat v := ⟨S, hS, hfeas⟩
  have hM : ∀ v ∈ unitSphere d, |quadForm (weightedPsdProject νHat wHat) v - νHat v| ≤ wHat v := by
    rw [weightedPsdProject_def, dite_eq_left_of_eq_true (eq_true hex)]
    exact (Classical.choose_spec hex).2
  have hdiff : quadForm (weightedPsdProject νHat wHat - S) u =
      (quadForm (weightedPsdProject νHat wHat) u - νHat u) - (quadForm S u - νHat u) := by
    rw [quadForm_def, quadForm_def, quadForm_def, map_sub, LinearMap.sub_apply, inner_sub_right]
    ring
  rw [hdiff]
  calc |(quadForm (weightedPsdProject νHat wHat) u - νHat u) - (quadForm S u - νHat u)|
      ≤ |quadForm (weightedPsdProject νHat wHat) u - νHat u| + |quadForm S u - νHat u| :=
        abs_sub _ _
    _ ≤ wHat u + wHat u := add_le_add (hM u hu) (hfeas u hu)
    _ = 2 * wHat u := by ring

/-! ### 5. Orthogonal Projection Pushforward Properties -/

/-- Orthogonal projection `P_W X` of an `L₄–L₂` random vector preserves `SatisfiesL4L2Equiv` with
the same constant `κ`. -/
lemma satisfiesL4L2Equiv_map_starProjection {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {κ : ℝ} (hL4 : SatisfiesL4L2Equiv μ κ)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    SatisfiesL4L2Equiv (μ.map W.starProjection) κ := by
  have : IsProbabilityMeasure μ := hL4.1
  have hP_meas : Measurable W.starProjection := W.starProjection.continuous.measurable
  have hprob : IsProbabilityMeasure (μ.map W.starProjection) :=
    ⟨by rw [Measure.map_apply hP_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hmem4 : MemLp id 4 (μ.map W.starProjection) := by
    rw [memLp_map_measure_iff (aestronglyMeasurable_id) hP_meas.aemeasurable]
    exact W.starProjection.comp_memLp' hL4.2.1
  have hmean : ∫ y, y ∂(μ.map W.starProjection) = 0 := by
    change ∫ y, id y ∂(μ.map W.starProjection) = 0
    rw [integral_map hP_meas.aemeasurable aestronglyMeasurable_id]
    change ∫ x, W.starProjection (id x) ∂μ = 0
    rw [W.starProjection.integral_comp_comm (hL4.memLp_two.integrable one_le_two)]
    change W.starProjection (∫ x, x ∂μ) = 0
    rw [hL4.2.2.1, map_zero]
  refine ⟨hprob, hmem4, hmean, hL4.2.2.2.1, fun u _ ↦ ?_⟩
  have hsym_inner : ∀ x : EuclideanSpace ℝ (Fin d),
      ⟪W.starProjection x, u⟫ = ⟪x, W.starProjection u⟫ := fun x ↦ W.starProjection_isSymmetric x u
  have h4 : ∫ y, ⟪y, u⟫ ^ 4 ∂(μ.map W.starProjection) =
      ∫ x, ⟪x, W.starProjection u⟫ ^ 4 ∂μ := by
    rw [integral_map hP_meas.aemeasurable
      ((continuous_id.inner continuous_const).pow 4).aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all μ fun x ↦ by dsimp only; rw [hsym_inner x])
  have h2 : marginalVar (μ.map W.starProjection) u = marginalVar μ (W.starProjection u) := by
    rw [marginalVar_def, marginalVar_def,
      integral_map hP_meas.aemeasurable
        ((continuous_id.inner continuous_const).pow 2).aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all μ fun x ↦ by dsimp only; rw [hsym_inner x])
  rw [h4, marginalStd_def, h2]
  have hpow4 := hL4.fourth_moment_le (W.starProjection u)
  have hnn_int : 0 ≤ ∫ x, ⟪x, W.starProjection u⟫ ^ 4 ∂μ := integral_nonneg fun _ ↦ by positivity
  have hmv_nn := marginalVar_nonneg μ (W.starProjection u)
  have hκ_nn := hL4.2.2.2.1
  calc (∫ x, ⟪x, W.starProjection u⟫ ^ 4 ∂μ) ^ (1 / 4 : ℝ)
      ≤ (κ ^ 4 * (marginalVar μ (W.starProjection u)) ^ 2) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow hnn_int hpow4 (by norm_num)
    _ = κ * Real.sqrt (marginalVar μ (W.starProjection u)) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          show (κ ^ 4) ^ (1 / 4 : ℝ) = κ by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hκ_nn]; norm_num,
          show (marginalVar μ (W.starProjection u) ^ 2) ^ (1 / 4 : ℝ) =
              Real.sqrt (marginalVar μ (W.starProjection u)) by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hmv_nn, Real.sqrt_eq_rpow]; norm_num]

/-- Covariance matrix of the orthogonal projection `P_W X` equals `P_W Σ_X P_W`. -/
lemma covMatrix_map_starProjection {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {κ : ℝ} (hL4 : SatisfiesL4L2Equiv μ κ)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    TauCeti.covMatrix (μ.map W.starProjection) =
      orthProjMatrix W * TauCeti.covMatrix μ * orthProjMatrix W := by
  have : IsProbabilityMeasure μ := hL4.1
  have hL4_ν := satisfiesL4L2Equiv_map_starProjection hL4 W
  have : IsProbabilityMeasure (μ.map W.starProjection) := hL4_ν.1
  have hS_psd := TauCeti.posSemidef_covMatrix μ hL4.memLp_two
  have hν_psd := TauCeti.posSemidef_covMatrix (μ.map W.starProjection) hL4_ν.memLp_two
  have hP_herm := orthProjMatrix_isHermitian W
  have hRHS_herm : (orthProjMatrix W * TauCeti.covMatrix μ * orthProjMatrix W).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      hP_herm.eq, hS_psd.isHermitian.eq, Matrix.mul_assoc]
  have hdiff_herm :
      (TauCeti.covMatrix (μ.map W.starProjection) -
        orthProjMatrix W * TauCeti.covMatrix μ * orthProjMatrix W).IsHermitian :=
    hν_psd.isHermitian.sub hRHS_herm
  have hmul_lin : ∀ (A B : Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)),
      (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := fun A B v ↦ by
    simp only [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, map_mul]; rfl
  have hquad_zero : ∀ u ∈ unitSphere d,
      |quadForm (TauCeti.covMatrix (μ.map W.starProjection) -
        orthProjMatrix W * TauCeti.covMatrix μ * orthProjMatrix W) u| ≤ 0 := fun u _ ↦ by
    have hq_eq : quadForm (TauCeti.covMatrix (μ.map W.starProjection)) u =
        quadForm (orthProjMatrix W * TauCeti.covMatrix μ * orthProjMatrix W) u := by
      rw [← marginalVar_eq_quadForm_covMatrix hL4_ν.memLp_two hL4_ν.2.2.1 u, marginalVar_def,
        integral_map W.starProjection.continuous.measurable.aemeasurable
          ((continuous_id.inner continuous_const).pow 2).aestronglyMeasurable]
      have hsym_int : ∫ x, ⟪W.starProjection x, u⟫ ^ 2 ∂μ =
          ∫ x, ⟪x, W.starProjection u⟫ ^ 2 ∂μ :=
        integral_congr_ae (ae_of_all μ fun x ↦ by
          dsimp only; rw [show ⟪W.starProjection x, u⟫ = ⟪x, W.starProjection u⟫ from
            W.starProjection_isSymmetric x u])
      rw [hsym_int, ← marginalVar_def, marginalVar_eq_quadForm_covMatrix hL4.memLp_two hL4.2.2.1,
        quadForm_def, quadForm_def, hmul_lin, hmul_lin, orthProjMatrix_toEuclideanLin,
        orthProjMatrix_toEuclideanLin]
      exact W.starProjection_isSymmetric u
        ((TauCeti.covMatrix μ).toEuclideanLin (W.starProjection u))
    have hsub : quadForm (TauCeti.covMatrix (μ.map W.starProjection) -
        orthProjMatrix W * TauCeti.covMatrix μ * orthProjMatrix W) u = 0 := by
      rw [quadForm_def, map_sub, LinearMap.sub_apply, inner_sub_right,
        ← quadForm_def, ← quadForm_def, hq_eq, sub_self]
    rw [hsub, abs_zero]
  have hop0 : opNorm (TauCeti.covMatrix (μ.map W.starProjection) -
      orthProjMatrix W * TauCeti.covMatrix μ * orthProjMatrix W) = 0 :=
    le_antisymm (opNorm_le_of_forall_quadForm hdiff_herm le_rfl hquad_zero) (opNorm_nonneg _)
  have hclm0 : Matrix.toEuclideanCLM (𝕜 := ℝ)
      (TauCeti.covMatrix (μ.map W.starProjection) -
        orthProjMatrix W * TauCeti.covMatrix μ * orthProjMatrix W) = 0 :=
    norm_eq_zero.mp (by rw [← opNorm_def]; exact hop0)
  exact sub_eq_zero.mp ((Matrix.toEuclideanCLM (𝕜 := ℝ)).injective (by rw [map_zero]; exact hclm0))

end Papers.arxiv_2402_08288
