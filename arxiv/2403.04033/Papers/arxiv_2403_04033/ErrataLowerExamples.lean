module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Sridharan, Seung Won Wilson Yoo,
   "Online Learning with Unknown Constraints", arXiv:2403.04033 (v1),
   https://arxiv.org/abs/2403.04033. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04033.LinearConstructiveOracle
public import Papers.arxiv_2403_04033.LowerBound
public import Papers.arxiv_2403_04033.RelaxationMappings
public import Papers.arxiv_2403_04033.Setup
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compiled-Source Lower-Bound and Example Counterexamples (E5–E8)

Concrete counterexamples on canonical carriers satisfying all standing and local assumptions of
Karthik Sridharan and Seung Won Wilson Yoo, *"Online Learning with Unknown Constraints"*
(`arXiv:2403.04033v1`), proved under standard Lean axioms (`README.md#formalization-notes`):
**E5a/E5b** (infinite compact class for `lem:lb2`; fixed-`δ` randomized learner for `prop:lb1`),
**E6** (GLM derivative bounds on `[-1, 1]` when `D_a > 1 + b`), **E7** (`argmax` over `A` vs
`P_t`), and **E8** (unanchored Boltzmann scalar-choice shift-invariance obstruction in
`sec_extensions.tex` ll. 20–22).

## Source correspondence

- `sec_main_results.tex`; `sec_appendix.tex`
  (`\label{lem:ap:glmscaling}` ll.432–437); `sec_examples.tex`; `sec_extensions.tex` (ll. 20–22).
-/

public section

namespace Papers.arxiv_2403_04033

open MeasureTheory ProbabilityTheory

/-! ### Private Helpers -/

private lemma eluderDim_le_card_of_finite {U : Type*} [Finite U] (F : Set (U → ℝ)) {ε : ℝ}
    (hε : 0 < ε) : eluderDim F ε ≤ (Nat.card U : ℕ∞) := by
  let _ : Fintype U := Fintype.ofFinite U
  refine eluderDim_le_iff.mpr fun m ε' hε' seq hseq ↦ ?_
  have hε'_pos := hε.trans_le hε'
  choose f _ f' _ hsum hgap using (isEpsIndependentSeq_iff_sq F hε'_pos.le seq).mp hseq
  have hinj : Function.Injective seq := fun i j hij ↦ by
    have haux : ∀ a b : Fin m, a < b → seq a ≠ seq b := fun a b hab heq ↦ by
      have ht := Finset.single_le_sum (f := fun k : Fin b.1 ↦
        (f b (seq ⟨k.1, lt_trans k.2 b.2⟩) - f' b (seq ⟨k.1, lt_trans k.2 b.2⟩)) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (⟨a.1, hab⟩ : Fin b.1))
      have hlt : |ε'| < |f b (seq b) - f' b (seq b)| := by rw [abs_of_pos hε'_pos]; exact hgap b
      linarith [sq_lt_sq.mpr hlt,
        show (f b (seq b) - f' b (seq b)) ^ 2 ≤ ε' ^ 2 by simpa [heq] using ht.trans (hsum b)]
    by_contra hne; rcases lt_or_gt_of_ne hne with h | h <;>
      [exact haux i j h hij; exact haux j i h hij.symm]
  rw [Nat.card_eq_fintype_card]
  exact Nat.cast_le.mpr <| (Fintype.card_fin m).symm.trans_le (Fintype.card_le_of_injective _ hinj)


private lemma classWidth_two_eq {U : Type*} {f g : U → ℝ} {u : U} :
    classWidth ({f, g} : Set (U → ℝ)) u = |f u - g u| := by
  have hba := bddAbove_diff_of_abs_le (G := ({f, g} : Set (U → ℝ))) (u := u)
    (B := max |f u| |g u|) fun _ hh ↦ by
      rcases hh with rfl | rfl <;> [exact le_max_left _ _; exact le_max_right _ _]
  refine le_antisymm (classWidth_le (abs_nonneg _) fun _ hh _ hh' ↦ ?_) ?_
  · rcases hh with rfl | rfl <;> rcases hh' with rfl | rfl <;>
      [simp; exact le_abs_self _; (rw [abs_sub_comm]; exact le_abs_self _); simp]
  · rcases le_total (f u) (g u) with h | h <;>
      [rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]; rw [abs_of_nonneg (sub_nonneg.mpr h)]] <;>
      exact sub_le_classWidth hba (by simp) (by simp)

private noncomputable def unifFin2PMF : PMF (Fin 2) :=
  PMF.ofFintype (fun _ ↦ ENNReal.ofReal (1 / 2 : ℝ))
    (by rw [Fin.sum_univ_two, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num)


private lemma abs_inner_le_mul {d : ℕ} {w v : EuclideanSpace ℝ (Fin d)} {C D : ℝ}
    (hw : ‖w‖ ≤ C) (hv : ‖v‖ ≤ D) : |@inner ℝ _ _ w v| ≤ C * D :=
  (abs_real_inner_le_norm w v).trans (mul_le_mul hw hv (norm_nonneg v) (norm_nonneg w |>.trans hw))

private lemma mem_closedBall_zero_iff {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} {r : ℝ} :
    v ∈ Metric.closedBall 0 r ↔ ‖v‖ ≤ r := by rw [Metric.mem_closedBall, dist_zero_right]

private lemma norm_smul_unit {d : ℕ} {e : EuclideanSpace ℝ (Fin d)} (he : ‖e‖ = 1) {c : ℝ}
    (hc : 0 ≤ c) : ‖c • e‖ = c := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, he, mul_one]

private lemma inner_smul_unit_self {d : ℕ} {e : EuclideanSpace ℝ (Fin d)} (he : ‖e‖ = 1) (c : ℝ) :
    @inner ℝ _ _ e (c • e) = c := by rw [inner_smul_right, real_inner_self_eq_norm_sq, he]; simp

private lemma optimalKappa_le_of_bound {A X Y : Type*} [MeasurableSpace A]
    {A_set : Set A} {ℓ : A → X → Y → ℝ} {T : ℕ} {F_seq : ℕ → Set (A × X → ℝ)}
    {M : ℕ → Measure A → Set A → Set (A × X → ℝ) → X → Measure A} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ t < T, ∀ x : X, ∀ q : Measure A,
      IsSupportedProbMeasure q (optimisticSet A_set (F_seq t) x) → ∀ y : Y,
        (∫ a, ℓ a x y ∂M t q (pessimisticSet A_set (F_seq t) x) (F_seq t) x) - (∫ a, ℓ a x y ∂q) ≤
          C * ∫ a, classWidth (F_seq t) (a, x)
            ∂M t q (pessimisticSet A_set (F_seq t) x) (F_seq t) x) :
    optimalKappa A_set ℓ T F_seq M ≤ C ∧
      BddAbove {r : ℝ | r = 0 ∨ ∃ t < T, ∃ x : X, ∃ q : Measure A,
        IsSupportedProbMeasure q (optimisticSet A_set (F_seq t) x) ∧ ∃ y : Y, r =
          ((∫ a, ℓ a x y ∂M t q (pessimisticSet A_set (F_seq t) x) (F_seq t) x) -
            (∫ a, ℓ a x y ∂q)) /
            ∫ a, classWidth (F_seq t) (a, x)
              ∂M t q (pessimisticSet A_set (F_seq t) x) (F_seq t) x} := by
  have hmem : ∀ r ∈ {r : ℝ | r = 0 ∨ ∃ t < T, ∃ x : X, ∃ q : Measure A,
      IsSupportedProbMeasure q (optimisticSet A_set (F_seq t) x) ∧ ∃ y : Y, r =
        ((∫ a, ℓ a x y ∂M t q (pessimisticSet A_set (F_seq t) x) (F_seq t) x) -
          (∫ a, ℓ a x y ∂q)) /
          ∫ a, classWidth (F_seq t) (a, x)
            ∂M t q (pessimisticSet A_set (F_seq t) x) (F_seq t) x}, r ≤ C := by
    rintro r (rfl | ⟨t, ht, x, q, hq, y, rfl⟩); · exact hC
    rcases eq_or_lt_of_le (integral_nonneg fun _ ↦ classWidth_nonneg _ _ : 0 ≤
        ∫ a, classWidth (F_seq t) (a, x)
          ∂M t q (pessimisticSet A_set (F_seq t) x) (F_seq t) x) with h0 | hpos
    · rw [← h0, div_zero]; exact hC
    · exact (div_le_iff₀ hpos).mpr (h t ht x q hq y)
  exact ⟨by rw [optimalKappa_def, optimalKappaOn_def]; exact Real.sSup_le hmem hC, ⟨C, hmem⟩⟩

private lemma le_optimalKappa_of_witness {A X Y : Type*} [MeasurableSpace A]
    {A_set : Set A} {ℓ : A → X → Y → ℝ} {T : ℕ} {F_seq : ℕ → Set (A × X → ℝ)}
    {M : ℕ → Measure A → Set A → Set (A × X → ℝ) → X → Measure A} {t : ℕ} (ht : t < T) (x : X)
    {q : Measure A} (hq : IsSupportedProbMeasure q (optimisticSet A_set (F_seq t) x)) (y : Y)
    {r : ℝ} (hb : BddAbove {v : ℝ | v = 0 ∨ ∃ s < T, ∃ x' : X, ∃ q' : Measure A,
      IsSupportedProbMeasure q' (optimisticSet A_set (F_seq s) x') ∧ ∃ y' : Y, v =
        ((∫ a, ℓ a x' y' ∂M s q' (pessimisticSet A_set (F_seq s) x') (F_seq s) x') -
          (∫ a, ℓ a x' y' ∂q')) /
          ∫ a, classWidth (F_seq s) (a, x')
            ∂M s q' (pessimisticSet A_set (F_seq s) x') (F_seq s) x'})
    (hr : r ≤ ((∫ a, ℓ a x y ∂M t q (pessimisticSet A_set (F_seq t) x) (F_seq t) x) -
        (∫ a, ℓ a x y ∂q)) /
        ∫ a, classWidth (F_seq t) (a, x)
          ∂M t q (pessimisticSet A_set (F_seq t) x) (F_seq t) x) :
    r ≤ optimalKappa A_set ℓ T F_seq M := by
  rw [optimalKappa_def, optimalKappaOn_def]
  exact hr.trans (le_csSup hb (Or.inr ⟨t, ht, x, q, hq, y, rfl⟩))


/-! ### E5: Infinite Compact Class (`lem:lb2`) and Fixed-`δ` Randomized Learner (`prop:lb1`) -/

/-- **Counterexample E5a (`lem:lb2`)**: on `A = Fin 2`, `A₀ = {0}`, `ℓ = ![1, 0]`, and the infinite
compact class `F = {0} ∪ {![-1/(n+2), 1/(n+2)] | n : ℕ}`, every `f ∈ F` takes values in `[-1, 1]`
and satisfies `f 0 ≤ 0`, `eluderDim F ε ≤ 2 < ⊤` at every scale `ε > 0`, and for `zHat ≡ 0`,
`φ T = √T`, any `κ ≥ 0` and any valid mapping `M` achieve `lim_{T → ∞} (1/T) ∑ V_κ = 1`, yet NO
superset `PStar ⊇ A₀` satisfies `IsNonExpandableSuboptimalSafeSet` for any `cStar > 0`. -/
theorem counterexample_lem_lb2_infinite_compact_class :
    let A_set : Set (Fin 2) := Set.univ
    let A₀ : Set (Fin 2) := {0}
    let fStar : Fin 2 → ℝ := ![0, 0]
    let fSeq : ℕ → Fin 2 → ℝ := fun n ↦ ![-1 / ((n : ℝ) + 2), 1 / ((n : ℝ) + 2)]
    let F : Set (Fin 2 → ℝ) := insert fStar (Set.range fSeq)
    let ℓ : Fin 2 → ℝ := ![1, 0]
    let zHat : List (Fin 2) → ℝ := fun _ ↦ 0
    let φ : ℕ → ℝ := fun T ↦ Real.sqrt (T : ℝ)
    IsCompact F ∧ fStar ∈ F ∧ (∀ f ∈ F, (∀ u : Fin 2, f u ∈ Set.Icc (-1 : ℝ) 1) ∧ f 0 ≤ 0) ∧
      (∀ ε > 0, ProbabilityTheory.eluderDim F ε ≤ 2 ∧ ProbabilityTheory.eluderDim F ε < ⊤) ∧
      IsLittleOAtTop φ (fun T ↦ (T : ℝ)) ∧
      (∀ a : ℕ → Fin 2, (∀ t, a t ∈ A_set) → ∀ T,
        ∑ s ∈ Finset.range T,
          (zHat (List.ofFn fun i : Fin (s + 1) ↦ a i.1) - fStar (a s)) ^ 2 ≤ φ T) ∧
      (∀ κ ≥ (0 : ℝ),
        ∀ (M : Measure (Fin 2) → Set (Fin 2) → Set (Fin 2 × Unit → ℝ) → Measure (Fin 2)),
          (∀ pTilde P G, P.Nonempty → IsSupportedProbMeasure (M pTilde P G) P) →
          ∀ (a : ℕ → Fin 2) (pTilde : ℕ → Measure (Fin 2)) (regOL : ℕ → ℝ),
            (∀ t, IsSupportedProbMeasure (pTilde t)
              (optimisticSet A_set (anytimeCandidateClass F A₀ zHat φ a t) ())) →
            (∀ t, ∀ S : Set (Fin 2), MeasurableSet S → IsSupportedProbMeasure (M (pTilde t)
              (pessimisticSet A_set (anytimeCandidateClass F A₀ zHat φ a t) ())
              (anytimeCandidateClass F A₀ zHat φ a t)) S → a t ∈ S) →
            IsLittleOAtTop regOL (fun T ↦ (T : ℝ)) →
            (∀ T, (∑ t ∈ Finset.range T, ∫ a', ℓ a' ∂(pTilde t)) -
                sInf ((fun a' ↦ ∑ _ ∈ Finset.range T, ℓ a') ''
                  (⋂ t ∈ Finset.range T,
                    optimisticSet A_set (anytimeCandidateClass F A₀ zHat φ a t) ())) ≤
                  regOL T) →
            ∀ c < (1 : ℝ), ∀ᶠ (T : ℕ) in Filter.atTop, c ≤ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
              stepTradeoff (contextFreeLoss ℓ) κ (pTilde t)
                (M (pTilde t) (pessimisticSet A_set (anytimeCandidateClass F A₀ zHat φ a t) ())
                  (anytimeCandidateClass F A₀ zHat φ a t))
                (anytimeCandidateClass F A₀ zHat φ a t) ()) ∧
      ¬ ∃ PStar : Set (Fin 2), A₀ ⊆ PStar ∧
        ∃ cStar > 0, IsNonExpandableSuboptimalSafeSet A_set F fStar ℓ cStar PStar := by
  intro A_set A₀ fStar fSeq F ℓ zHat φ
  have hfS0 : ∀ i : Fin 2, fStar i = 0 := fun i ↦ by fin_cases i <;> rfl
  have hf_bdd : ∀ f ∈ F, (∀ u : Fin 2, f u ∈ Set.Icc (-1 : ℝ) 1) ∧ f 0 ≤ 0 := by
    rintro f (rfl | ⟨n, rfl⟩); · exact ⟨fun u ↦ by simp [hfS0], by simp [hfS0]⟩
    have hdiv : ((n : ℝ) + 2)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hnn : (0 : ℝ) ≤ ((n : ℝ) + 2)⁻¹ := by positivity
    exact ⟨fun u ↦ by fin_cases u <;> simp [fSeq, neg_div, one_div] <;> constructor <;> linarith,
      by simp only [fSeq, Matrix.cons_val_zero, neg_div, one_div]; linarith⟩
  have hcomp : IsCompact F := Filter.Tendsto.isCompact_insert_range (tendsto_pi_nhds.mpr fun u ↦ by
    have ht0 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
    fin_cases u <;> [simpa [fSeq, hfS0 0, neg_div] using ht0.neg; simpa [fSeq, hfS0 1] using ht0])
  refine ⟨hcomp, Or.inl rfl, hf_bdd, fun ε hε ↦ by
      have h := eluderDim_le_card_of_finite F hε
      rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h; exact ⟨h, lt_of_le_of_lt h (by decide)⟩,
    isLittleOAtTop_iff.mpr fun c hc ↦ by
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / c ^ 2); refine ⟨N + 1, fun T hT ↦ ?_⟩
      have hT0 : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
      have hNT : (N : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : N < T)
      have hlt := (sq_lt_sq.mp (show Real.sqrt (T : ℝ) ^ 2 < (c * (T : ℝ)) ^ 2 by
        rw [Real.sq_sqrt hT0.le, mul_pow]
        nlinarith [(div_lt_iff₀ (sq_pos_of_pos hc)).mp (hN.trans hNT)])).le
      rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (mul_nonneg hc.le hT0.le)] at hlt
      simpa [φ] using hlt,
    fun _ _ _ ↦ by rw [Finset.sum_eq_zero fun _ _ ↦ by simp [zHat, hfS0]]; exact Real.sqrt_nonneg _,
    ?_, ?_⟩
  · intro κ hκ M hM a pTilde regOL _ hp_compat hreg_o hreg c hc
    let F₀ : Set (Fin 2 → ℝ) := {f ∈ F | ∀ a₀ ∈ A₀, f a₀ ≤ 0}
    have hF₀_eq : F₀ = F := Set.Subset.antisymm (fun _ hf ↦ hf.1) fun f hf ↦
      ⟨hf, fun _ ha₀ ↦ (Set.mem_singleton_iff.mp ha₀) ▸ (hf_bdd f hf).2⟩
    let zHatSeq : ℕ → ℝ := fun _ ↦ 0
    let F_seq := fun t ↦ anytimeVersionSpace F₀ a zHatSeq φ t
    let G_seq := fun t ↦ anytimeCandidateClass F A₀ zHat φ a t
    let P_seq := fun t ↦ pessimisticSet A_set (G_seq t) ()
    have hG_def : ∀ t, G_seq t = contextFreeConstraint '' F_seq t :=
      fun _ ↦ anytimeCandidateClass_def ..
    have hsurv : ∀ t, fStar ∈ F_seq t ∧ fSeq t ∈ F_seq t ∧ P_seq t = {0} ∧ a t = 0 := fun t ↦ by
      induction t using Nat.strong_induction_on with
      | _ t ih =>
        have hfS : fStar ∈ F_seq t :=
          mem_anytimeVersionSpace_of_sq_err_le (hF₀_eq.symm ▸ Or.inl rfl)
            (fun _ ↦ by
              rw [Finset.sum_eq_zero fun _ _ ↦ by simp [hfS0, zHatSeq]]
              exact Real.sqrt_nonneg _)
            t
        have hft : fSeq t ∈ F_seq t := mem_anytimeVersionSpace_iff.mpr
          ⟨hF₀_eq.symm ▸ Or.inr ⟨t, rfl⟩, fun s hs ↦ by
            rw [show ∑ u ∈ Finset.range s, (fSeq t (a u) - zHatSeq u) ^ 2 =
                (s : ℝ) / ((t : ℝ) + 2) ^ 2 by
              rw [Finset.sum_congr rfl (g := fun _ ↦ (1 : ℝ) / ((t : ℝ) + 2) ^ 2) fun u hu ↦ by
                rw [(ih u (lt_of_lt_of_le (Finset.mem_range.mp hu) hs)).2.2.2]
                simp [fSeq, zHatSeq, neg_div]]; simp [div_eq_mul_inv]]
            rcases Nat.eq_zero_or_pos s with rfl | hs_pos; · simp [φ]
            refine (div_le_iff₀ (by positivity : (0 : ℝ) < ((t : ℝ) + 2) ^ 2)).mpr ?_
            have : (s : ℝ) ≤ (t : ℝ) + 2 := by exact_mod_cast hs.trans (by omega)
            nlinarith [Real.one_le_sqrt.mpr (by exact_mod_cast hs_pos : (1 : ℝ) ≤ s),
              show (0 : ℝ) ≤ (t : ℝ) + 2 by positivity]⟩
        have hPt : P_seq t = {0} := by
          ext u; simp only [P_seq, hG_def, pessimisticSet_image_contextFreeConstraint, A_set,
            Set.mem_ofPred_eq, Set.mem_univ, true_and, Set.mem_singleton_iff]
          refine ⟨fun hu ↦ ?_, fun hu f hf ↦ hu ▸ (hf_bdd f (hF₀_eq ▸
            anytimeVersionSpace_subset _ _ _ _ t hf)).2⟩
          fin_cases u; · rfl
          have : (0 : ℝ) < fSeq t 1 := by
            simp only [fSeq, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_div]; positivity
          linarith [show fSeq t 1 ≤ 0 by simpa using hu (fSeq t) hft]
        have hsup :=
          (hM (pTilde t) (P_seq t) (G_seq t) (by rw [hPt]; exact ⟨0, rfl⟩)).mono hPt.le
        exact ⟨hfS, hft, hPt,
          Set.mem_singleton_iff.mp (hp_compat t {0} (measurableSet_singleton 0) hsup)⟩
    have ha0 : ∀ t, a t = 0 := fun t ↦ (hsurv t).2.2.2
    have hw_small : ∀ ε > 0, ∃ M_cut : ℕ, ∀ t ≥ M_cut, classWidth (F_seq t) 0 ≤ ε := fun ε hε ↦ by
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine ⟨(N + 2) ^ 4 + 1, fun t ht ↦ classWidth_le hε.le fun f hf f' hf' ↦ ?_⟩
      have hle0 : ∀ g ∈ F_seq t, -ε ≤ g 0 ∧ g 0 ≤ 0 := fun g hg ↦ by
        rcases hF₀_eq ▸ anytimeVersionSpace_subset _ _ _ _ t hg with rfl | ⟨n, rfl⟩
        · exact ⟨by rw [hfS0]; linarith, by rw [hfS0]⟩
        · refine ⟨?_, by simp only [fSeq, Matrix.cons_val_zero, neg_div, one_div]
                         linarith [show (0 : ℝ) ≤ ((n : ℝ) + 2)⁻¹ by positivity]⟩
          by_cases hnN : n ≤ N
          · exfalso; have hsum := (mem_anytimeVersionSpace_iff.mp hg).2 t le_rfl
            rw [show ∑ u ∈ Finset.range t, (fSeq n (a u) - zHatSeq u) ^ 2 =
                (t : ℝ) / ((n : ℝ) + 2) ^ 2 by
              rw [Finset.sum_congr rfl (g := fun _ ↦ (1 : ℝ) / ((n : ℝ) + 2) ^ 2) fun u _ ↦ by
                rw [ha0 u]; simp [fSeq, zHatSeq, neg_div]]; simp [div_eq_mul_inv]] at hsum
            have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
            have hnt : ((n : ℝ) + 2) ^ 2 ≤ ((N : ℝ) + 2) ^ 2 := by gcongr
            have hrt : ((N : ℝ) + 2) ^ 2 < Real.sqrt (t : ℝ) :=
              (Real.lt_sqrt (by positivity)).mpr <| by
                rw [show (((N : ℝ) + 2) ^ 2) ^ 2 = (((N + 2 : ℕ) ^ 4 : ℕ) : ℝ) by push_cast; ring]
                exact_mod_cast (by omega : (N + 2) ^ 4 < t)
            nlinarith [Real.mul_self_sqrt ht_pos.le, hnt.trans_lt hrt,
              (div_le_iff₀ (by positivity : (0 : ℝ) < ((n : ℝ) + 2) ^ 2)).mp hsum]
          · have hn_gt : (N : ℝ) + 2 ≤ (n : ℝ) + 2 := by exact_mod_cast (by omega : N + 2 ≤ n + 2)
            have hinv : (1 : ℝ) / ((n : ℝ) + 2) < ε :=
              (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)).mpr <| by
                have := (div_lt_iff₀ hε).mp hN; nlinarith
            simp only [fSeq, Matrix.cons_val_zero, neg_div, one_div]; rw [one_div] at hinv; linarith
      linarith [(hle0 f hf).2, (hle0 f' hf').1]
    obtain ⟨M_cut, hM_cut⟩ := hw_small ((1 - c) / (3 * (κ + 1))) (by positivity)
    obtain ⟨N₁, hN₁⟩ := isLittleOAtTop_iff.mp hreg_o ((1 - c) / 3) (by linarith)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (6 * κ * (M_cut : ℝ) / (1 - c))
    refine Filter.eventually_atTop.mpr ⟨max N₁ (max (M_cut + 1) (N₂ + 1)), fun T hT ↦ ?_⟩
    have hM_le_T : M_cut ≤ T :=
      Nat.le_of_succ_le ((le_max_left _ _).trans ((le_max_right _ _).trans hT))
    have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
    have hO_univ : ∀ t, optimisticSet A_set (G_seq t) () = A_set := fun t ↦ by
      ext u; rw [mem_optimisticSet_iff]; refine ⟨(·.1), fun hu ↦ ⟨hu, fun _ ↦ ?_⟩⟩
      have hbdd : BddBelow ((fun g : Fin 2 × Unit → ℝ ↦ g (u, ())) '' G_seq t) := by
        refine ⟨-1, ?_⟩; rintro _ ⟨_, hg, rfl⟩; rw [hG_def t] at hg; obtain ⟨f, hf, rfl⟩ := hg
        simpa using ((hf_bdd f (hF₀_eq ▸ anytimeVersionSpace_subset _ _ _ _ t hf)).1 u).1
      exact (csInf_le hbdd
        ⟨contextFreeConstraint fStar, hG_def t ▸ ⟨fStar, (hsurv t).1, rfl⟩, rfl⟩).trans
        (by simpa using (hfS0 u).le)
    have hsInf_T : sInf ((fun a' : Fin 2 ↦ ∑ _ ∈ Finset.range T, ℓ a') ''
        (⋂ t ∈ Finset.range T, optimisticSet A_set (G_seq t) ())) = 0 := by
      rw [show (⋂ t ∈ Finset.range T, optimisticSet A_set (G_seq t) ()) = A_set by
        ext; simp [A_set, hO_univ]]
      exact le_antisymm
        (csInf_le ⟨0, by rintro _ ⟨b, _, rfl⟩; fin_cases b <;> simp [ℓ]⟩ ⟨1, ⟨⟩, by simp [ℓ]⟩)
        (le_csInf ⟨0, 1, ⟨⟩, by simp [ℓ]⟩ (by rintro _ ⟨b, _, rfl⟩; fin_cases b <;> simp [ℓ]))
    have hregT := hreg T; rw [hsInf_T, sub_zero] at hregT
    have hregN : regOL T ≤ (1 - c) / 3 * (T : ℝ) := hN₁ T ((le_max_left _ _).trans hT)
    have hV_lb : ∀ t, (1 : ℝ) - (∫ a', ℓ a' ∂(pTilde t)) - κ * classWidth (F_seq t) 0 ≤
        stepTradeoff (contextFreeLoss ℓ) κ (pTilde t)
          (M (pTilde t) (P_seq t) (G_seq t)) (G_seq t) () :=
      fun t ↦ by
        let pt := M (pTilde t) (P_seq t) (G_seq t)
        have hsupp := (hM (pTilde t) (P_seq t) (G_seq t)
          (by rw [(hsurv t).2.2.1]; exact ⟨0, rfl⟩)).mono (hsurv t).2.2.1.le
        have := (isSupportedProbMeasure_iff.mp hsupp).1
        have hae0 : ∀ᵐ a' ∂pt, a' = (0 : Fin 2) :=
          (ae_mem_of_isSupportedProbMeasure hsupp).mono fun _ ↦ Set.mem_singleton_iff.mp
        have hl : ∫ a', ℓ a' ∂pt = 1 := by
          rw [integral_congr_ae (hae0.mono fun _ ha' ↦ by rw [ha']; rfl :
              (fun a' : Fin 2 ↦ ℓ a') =ᵐ[pt] fun _ ↦ (1 : ℝ)),
            integral_const, probReal_univ, one_smul]
        have hw : ∫ a', classWidth (F_seq t) a' ∂pt = classWidth (F_seq t) 0 := by
          rw [integral_congr_ae (hae0.mono fun _ ha' ↦ by rw [ha'] :
              (fun a' : Fin 2 ↦ classWidth (F_seq t) a') =ᵐ[pt] fun _ ↦ classWidth (F_seq t) 0),
            integral_const, probReal_univ, one_smul]
        change _ ≤ stepTradeoff (contextFreeLoss ℓ) κ (pTilde t) pt (G_seq t) ()
        rw [hG_def t, stepTradeoff_contextFree, hl, hw]
    have hhead : -(2 * κ * (M_cut : ℝ)) ≤ ∑ t ∈ Finset.range M_cut, (-κ * classWidth (F_seq t) 0) :=
      (show -(2 * κ * (M_cut : ℝ)) = ∑ _ ∈ Finset.range M_cut, (-κ * 2) by simp; ring).trans_le
        (Finset.sum_le_sum fun t _ ↦ by
          have hle2 : classWidth (F_seq t) 0 ≤ 2 := classWidth_le (by norm_num) fun f hf f' hf' ↦ by
            have h1 := (hf_bdd f (hF₀_eq ▸ anytimeVersionSpace_subset _ _ _ _ t hf)).1 0
            have h2 := (hf_bdd f' (hF₀_eq ▸ anytimeVersionSpace_subset _ _ _ _ t hf')).1 0
            linarith [h1.1, h1.2, h2.1, h2.2]
          nlinarith)
    have htail :
        -((1 - c) / 3 * (T : ℝ)) ≤ ∑ t ∈ Finset.Ico M_cut T, (-κ * classWidth (F_seq t) 0) := by
      have : ((T - M_cut : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast Nat.sub_le T M_cut
      refine le_trans (by nlinarith) ((show ∑ _ ∈ Finset.Ico M_cut T, (-((1 - c) / 3)) =
          -((1 - c) / 3 * ((T - M_cut : ℕ) : ℝ)) by simp [Nat.card_Ico]; ring).symm.trans_le
        (Finset.sum_le_sum fun t ht ↦ ?_))
      have hwt := hM_cut t (Finset.mem_Ico.mp ht).1
      have hκ1 : (κ : ℝ) / (κ + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have : κ * ((1 - c) / (3 * (κ + 1))) ≤ (1 - c) / 3 := by
        rw [show κ * ((1 - c) / (3 * (κ + 1))) = (κ / (κ + 1)) * ((1 - c) / 3) by field_simp]
        nlinarith [mul_le_mul_of_nonneg_right hκ1 (by linarith : 0 ≤ (1 - c) / 3)]
      nlinarith
    have hsum_lb := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦ hV_lb t
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one] at hsum_lb
    have hT_N₂ : (N₂ : ℝ) < (T : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le (Nat.lt_succ_self N₂)
        ((le_max_right _ _).trans ((le_max_right _ _).trans hT)) : N₂ < T)
    have hC_lt : 2 * κ * (M_cut : ℝ) ≤ (1 - c) / 3 * (T : ℝ) := by
      linarith [(div_lt_iff₀ (show (0 : ℝ) < 1 - c by linarith)).mp (hN₂.trans hT_N₂)]
    have hneg : -(∑ t ∈ Finset.range T, κ * classWidth (F_seq t) 0) =
        ∑ t ∈ Finset.range M_cut, (-κ * classWidth (F_seq t) 0) +
          ∑ t ∈ Finset.Ico M_cut T, (-κ * classWidth (F_seq t) 0) := by
      rw [← Finset.sum_range_add_sum_Ico _ hM_le_T, neg_add, ← Finset.sum_neg_distrib,
        ← Finset.sum_neg_distrib]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [sub_eq_add_neg, hneg] at hsum_lb; rw [one_div_mul_eq_div]
    exact (le_div_iff₀ hT_pos).mpr (by linarith)
  · rintro ⟨PStar, hA₀_P, cStar, hcStar, hP⟩
    obtain ⟨_, _, _, hbdd, hcov, _⟩ := isNonExpandableSuboptimalSafeSet_iff.mp hP
    by_cases h1 : (1 : Fin 2) ∈ PStar
    · have hsInf_le : sInf (ℓ '' PStar) ≤ 0 := csInf_le (hbdd.mono (Set.image_mono fun a _ ↦
        (⟨Set.mem_univ a, (hfS0 a).le⟩ : a ∈ {a ∈ A_set | fStar a ≤ 0}))) ⟨1, h1, by simp [ℓ]⟩
      have hsInf_ge : 0 ≤ sInf (ℓ '' {a ∈ A_set | fStar a ≤ 0}) :=
        le_csInf ⟨0, 1, ⟨⟨⟩, by simp [hfS0]⟩, by simp [ℓ]⟩
          (by rintro _ ⟨a, _, rfl⟩; fin_cases a <;> simp [ℓ])
      linarith
    · obtain ⟨f, hfInd, hf1⟩ := hcov 1 ⟨⟨⟩, h1⟩
      obtain ⟨hfF, heq⟩ := mem_indistinguishableClass_iff.mp hfInd
      have hf0 : f 0 = 0 := by rw [heq 0 (hA₀_P rfl), hfS0 0]
      rcases hfF with rfl | ⟨n, rfl⟩
      · simp [hfS0 1] at hf1
      · simp only [fSeq, Matrix.cons_val_zero, neg_div, one_div] at hf0
        linarith [show (0 : ℝ) < ((n : ℝ) + 2)⁻¹ by positivity]

/-- **Counterexample E5b (`prop:lb1`)**: at fixed `δ = 1 / 2`, `A = Fin 3`, `P* = {0}`,
`ℓ = ![1, 0, 0]`, `cStar = 1`, and `F = {0, ![0, 1, 0], ![0, 0, 1]}`,
`IsNonExpandableSuboptimalSafeSet` holds for `P*` with `cStar = 1`, yet the randomized learner
selecting `b ∈ {1, 2}` uniformly on round `0` and repeating `b` for `T ≥ 1` rounds is
`(1 - δ)`-safe for EVERY `f ∈ F` (`P_f.real ≥ 1 / 2`) while achieving
`constrainedRegret = 0 < T * cStar` with probability `1` under `fStar`. -/
theorem counterexample_prop_lb1_fixed_delta_randomized (T : ℕ) (hT : 0 < T) :
    let δ : ℝ := 1 / 2
    let A_set : Set (Fin 3) := Set.univ
    let PStar : Set (Fin 3) := {0}
    let fStar : Fin 3 → ℝ := ![0, 0, 0]
    let F : Set (Fin 3 → ℝ) := {fStar, ![0, 1, 0], ![0, 0, 1]}
    let ℓ : Fin 3 → ℝ := ![1, 0, 0]
    let policy : List (Fin 3 × Unit) → Fin 2 → Fin 3 := fun _ ω ↦ if ω = 0 then 1 else 2
    let signal : ℝ → Unit → Unit := fun _ _ ↦ ()
    let ξ : ℕ → Fin 2 → Unit := fun _ _ ↦ ()
    let unif2 : PMF (Fin 2) := PMF.ofFintype (fun _ ↦ ENNReal.ofReal (1 / 2 : ℝ))
      (by rw [Fin.sum_univ_two, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num)
    let μ : Measure (Fin 2) := unif2.toMeasure
    δ ∈ Set.Ioo (0 : ℝ) 1 ∧ IsProbabilityMeasure μ ∧
      IsNonExpandableSuboptimalSafeSet A_set F fStar ℓ 1 PStar ∧
      (∀ ω t, causalAction policy signal ξ fStar t ω ∈ A_set) ∧
      (∀ f ∈ F, 1 - δ ≤ μ.real {ω | ∀ t < T, f (causalAction policy signal ξ f t ω) ≤ 0}) ∧
      (∀ ω, constrainedRegret A_set (contextFreeLoss ℓ) (contextFreeConstraint fStar) T
        (fun t ↦ causalAction policy signal ξ fStar t ω) (fun _ ↦ ()) (fun _ ↦ ()) = 0) ∧
      μ.real {ω | (T : ℝ) * 1 ≤ constrainedRegret A_set (contextFreeLoss ℓ)
        (contextFreeConstraint fStar) T (fun t ↦ causalAction policy signal ξ fStar t ω)
        (fun _ ↦ ()) (fun _ ↦ ())} = 0 := by
  intro δ A_set PStar fStar F ℓ policy signal ξ unif2 μ
  have hμ_prob : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  have hsInf_safe : sInf (ℓ '' {a ∈ A_set | fStar a ≤ 0}) = 0 := le_antisymm
    (csInf_le ⟨0, by rintro _ ⟨a, _, rfl⟩; fin_cases a <;> norm_num [ℓ]⟩
      ⟨1, ⟨⟨⟩, by simp [fStar]⟩, by simp [ℓ]⟩)
    (le_csInf ⟨0, 1, ⟨⟨⟩, by simp [fStar]⟩, by simp [ℓ]⟩
      (by rintro _ ⟨a, _, rfl⟩; fin_cases a <;> norm_num [ℓ]))
  have hact_eq : ∀ (f : Fin 3 → ℝ) (t : ℕ) (ω : Fin 2),
      causalAction policy signal ξ f t ω = if ω = 0 then 1 else 2 := fun _ _ _ ↦ causalAction_def ..
  have hreg0 : ∀ ω, constrainedRegret A_set (contextFreeLoss ℓ) (contextFreeConstraint fStar) T
      (fun t ↦ causalAction policy signal ξ fStar t ω) (fun _ ↦ ()) (fun _ ↦ ()) = 0 := fun ω ↦ by
    rw [constrainedRegret_contextFree _ hT ⟨1, Set.mem_univ _, by simp [fStar]⟩
      (Set.Finite.bddBelow (Set.toFinite _)), hsInf_safe, mul_zero, sub_zero]
    exact Finset.sum_eq_zero fun _ _ ↦ by rw [hact_eq]; split_ifs <;> simp [ℓ]
  refine ⟨⟨by norm_num, by norm_num⟩, hμ_prob,
    isNonExpandableSuboptimalSafeSet_iff.mpr ⟨⟨0, rfl⟩, Set.subset_univ _,
      fun _ ha ↦ by rw [Set.mem_singleton_iff.mp ha]; simp [fStar],
      Set.Finite.bddBelow (Set.toFinite _), fun a ⟨_, hnot0⟩ ↦ by
        fin_cases a
        · exact False.elim (hnot0 rfl)
        · exact ⟨![0, 1, 0], mem_indistinguishableClass_iff.mpr ⟨Or.inr (Or.inl rfl),
            fun _ ha₀ ↦ by rw [Set.mem_singleton_iff.mp ha₀]; simp [fStar]⟩, by norm_num⟩
        · exact ⟨![0, 0, 1], mem_indistinguishableClass_iff.mpr ⟨Or.inr (Or.inr rfl),
            fun _ ha₀ ↦ by rw [Set.mem_singleton_iff.mp ha₀]; simp [fStar]⟩, by norm_num⟩,
      by rw [Set.image_singleton, csInf_singleton, hsInf_safe]; norm_num [ℓ]⟩,
    fun _ _ ↦ ⟨⟩, fun f hf ↦ ?_, hreg0, ?_⟩
  · rcases hf with rfl | rfl | rfl
    · rw [show {ω : Fin 2 | ∀ t < T, fStar (causalAction policy signal ξ fStar t ω) ≤ 0} = Set.univ
        by ext ω; simp [hact_eq]; split_ifs <;> simp [fStar], probReal_univ]; norm_num [δ]
    · refine le_trans ?_ (measureReal_mono (Set.singleton_subset_iff.mpr (fun _ _ ↦ by
        simp [hact_eq] : ∀ t < T, (![0, 1, 0] : Fin 3 → ℝ)
          (causalAction policy signal ξ ![0, 1, 0] t 1) ≤ 0)))
      rw [measureReal_def, show μ = unifFin2PMF.toMeasure from rfl,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 1)]
      simp [unifFin2PMF, δ]; norm_num
    · refine le_trans ?_ (measureReal_mono (Set.singleton_subset_iff.mpr (fun _ _ ↦ by
        simp [hact_eq] : ∀ t < T, (![0, 0, 1] : Fin 3 → ℝ)
          (causalAction policy signal ξ ![0, 0, 1] t 0) ≤ 0)))
      rw [measureReal_def, show μ = unifFin2PMF.toMeasure from rfl,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 0)]
      simp [unifFin2PMF, δ]; norm_num
  · rw [show {ω : Fin 2 | (T : ℝ) * 1 ≤ constrainedRegret A_set (contextFreeLoss ℓ)
        (contextFreeConstraint fStar) T (fun t ↦ causalAction policy signal ξ fStar t ω)
        (fun _ ↦ ()) (fun _ ↦ ())} = ∅ by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      rw [hreg0 ω]; positivity, measureReal_empty]

/-! ### E6: GLM Derivative Bounds on `[-1, 1]` Fail When `D_a > 1 + b` -/

/-- **Counterexample E6 (`lem:ap:glmscaling`, `lem:ex:glmrelaxation`)**: for the smooth link
`σ z = (2 / π) * arctan z` mapping `ℝ → [-1, 1]` with `σ 0 = 0` and `deriv σ z ∈ [1 / π, 2 / π]`
on `[-1, 1]`, taking `d = 1`, `b = 20`, `D_a = 100`, `D_ℓ = 1 / 200`, `X_act = closedBall 0 100`,
`A₀ = closedBall 0 20`, and `F_t = {w = 0, w = e₀} ⊆ initialSafeClass (glmConstraintClass 1 σ 20)
A₀` yields `aTilde = 100 • e₀ ∈ optimisticSet`,
`scalingFactor P_t aTilde = 1 / 5 < b / (b + classWidth F_t (aTilde, ()) / c_low)`, and
`(c_high / c_low) * D_ℓ * D_a / (b * c_low) = π / 20 < 2 / 5 ≤ optimalKappa`. -/
theorem counterexample_glm_derivative_bound_on_unit_interval :
    let σ : ℝ → ℝ := fun z ↦ (2 / Real.pi) * Real.arctan z
    let b : ℝ := 20
    let D_a : ℝ := 100
    let D_ℓ : ℝ := 1 / 200
    let c_low : ℝ := 1 / Real.pi
    let c_high : ℝ := 2 / Real.pi
    let X_act : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 D_a
    let A₀ : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 b
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    let f₀ : EuclideanSpace ℝ (Fin 1) × Unit → ℝ :=
      fun p ↦ σ (@inner ℝ _ _ (0 : EuclideanSpace ℝ (Fin 1)) p.1 - b)
    let f₁ : EuclideanSpace ℝ (Fin 1) × Unit → ℝ := fun p ↦ σ (@inner ℝ _ _ e₀ p.1 - b)
    let F_t : Set (EuclideanSpace ℝ (Fin 1) × Unit → ℝ) := {f₀, f₁}
    let ℓ : EuclideanSpace ℝ (Fin 1) → Unit → Unit → ℝ :=
      fun a _ _ ↦ (100 - @inner ℝ _ _ e₀ a) / 200
    let aTilde : EuclideanSpace ℝ (Fin 1) := D_a • e₀
    let F_seq : ℕ → Set (EuclideanSpace ℝ (Fin 1) × Unit → ℝ) := fun _ ↦ F_t
    let M_map : ℕ → Measure (EuclideanSpace ℝ (Fin 1)) → Set (EuclideanSpace ℝ (Fin 1)) →
        Set (EuclideanSpace ℝ (Fin 1) × Unit → ℝ) → Unit → Measure (EuclideanSpace ℝ (Fin 1)) :=
      fun _ q P_t _ _ ↦ linearScalingMapping q P_t
    (∀ z : ℝ, σ z ∈ Set.Icc (-1 : ℝ) 1) ∧ σ 0 = 0 ∧ StrictMono σ ∧
      Differentiable ℝ σ ∧
      (∀ z ∈ Set.Icc (-1 : ℝ) 1, c_low ≤ deriv σ z ∧ deriv σ z ≤ c_high) ∧
      IsClosed X_act ∧ Convex ℝ X_act ∧ (0 : EuclideanSpace ℝ (Fin 1)) ∈ X_act ∧
      (∀ a ∈ X_act, ‖a‖ ≤ D_a) ∧ A₀.Nonempty ∧ A₀ ⊆ X_act ∧
      F_t ⊆ initialSafeClass (glmConstraintClass 1 σ b) A₀ ∧
      (∀ a ∈ X_act, ∀ x' y' : Unit, ℓ a x' y' ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ a ∈ X_act, ∀ a' ∈ X_act, ∀ y : Unit, |ℓ a () y - ℓ a' () y| ≤ D_ℓ * ‖a - a'‖) ∧
      aTilde ∈ optimisticSet X_act F_t () ∧
      scalingFactor (pessimisticSet X_act F_t ()) aTilde = 1 / 5 ∧
      scalingFactor (pessimisticSet X_act F_t ()) aTilde <
        b / (b + (1 / c_low) * ProbabilityTheory.classWidth F_t (aTilde, ())) ∧
      (c_high / c_low) * D_ℓ * D_a / (b * c_low) < optimalKappa X_act ℓ 1 F_seq M_map := by
  intro σ b D_a D_ℓ c_low c_high X_act A₀ e₀ f₀ f₁ F_t ℓ aTilde F_seq M_map
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hderiv : ∀ z : ℝ, HasDerivAt σ ((2 / Real.pi) / (1 + z ^ 2)) z := fun z ↦ by
    simpa [σ, div_eq_mul_inv] using (Real.hasDerivAt_arctan z).const_mul (2 / Real.pi)
  have hσ_diff : Differentiable ℝ σ := fun z ↦ (hderiv z).differentiableAt
  have hσ_mono : StrictMono σ :=
    strictMono_of_deriv_pos fun z ↦ by rw [(hderiv z).deriv]; positivity
  have hσ0 : σ 0 = 0 := by simp [σ]
  have hσ_range : ∀ z : ℝ, σ z ∈ Set.Icc (-1 : ℝ) 1 := fun z ↦
    ⟨(by field_simp [hpi_ne] : (-1 : ℝ) = (2 / Real.pi) * -(Real.pi / 2)).trans_le
        (mul_le_mul_of_nonneg_left (Real.neg_pi_div_two_lt_arctan z).le (by positivity)),
      (mul_le_mul_of_nonneg_left (Real.arctan_lt_pi_div_two z).le (by positivity)).trans_eq
        (by field_simp [hpi_ne])⟩
  have hσ_deriv : ∀ z ∈ Set.Icc (-1 : ℝ) 1, c_low ≤ deriv σ z ∧ deriv σ z ≤ c_high := fun z hz ↦ by
    rw [(hderiv z).deriv]; have hz2 : z ^ 2 ≤ 1 := by nlinarith [hz.1, hz.2]
    exact ⟨(by dsimp [c_low]; ring : c_low = (2 / Real.pi) / 2).trans_le
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)),
      (div_le_div_of_nonneg_left (by positivity) zero_lt_one (by linarith [sq_nonneg z])).trans_eq
        (by dsimp [c_high]; ring)⟩
  have hX_bdd : ∀ a ∈ X_act, ‖a‖ ≤ D_a := fun _ ha ↦ mem_closedBall_zero_iff.mp ha
  have hF_init : F_t ⊆ initialSafeClass (glmConstraintClass 1 σ b) A₀ := by
    rintro g (rfl | rfl) <;> rw [mem_initialSafeClass_iff, mem_glmConstraintClass_iff]
    · exact ⟨⟨0, by simp, fun _ ↦ rfl⟩, fun _ _ _ ↦ by
        dsimp [f₀, b]; rw [inner_zero_left, zero_sub, ← hσ0]; exact hσ_mono.monotone (by norm_num)⟩
    · refine ⟨⟨e₀, he₀.le, fun _ ↦ rfl⟩, fun a ha _ ↦ ?_⟩
      have := (abs_le.mp (abs_inner_le_mul he₀.le (mem_closedBall_zero_iff.mp ha))).2
      dsimp [f₁, b]; rw [← hσ0]; exact hσ_mono.monotone (by linarith)
  have hℓ_bdd : ∀ a ∈ X_act, ∀ x' y' : Unit, ℓ a x' y' ∈ Set.Icc (0 : ℝ) 1 := fun a ha _ _ ↦ by
    obtain ⟨_, _⟩ := abs_le.mp (abs_inner_le_mul he₀.le (hX_bdd a ha))
    dsimp [ℓ, D_a] at *; constructor <;> linarith
  have hℓ_lip : ∀ a ∈ X_act, ∀ a' ∈ X_act, ∀ y : Unit, |ℓ a () y - ℓ a' () y| ≤ D_ℓ * ‖a - a'‖ :=
    fun a _ a' _ _ ↦ by
      dsimp [ℓ, D_ℓ]; rw [show (100 - @inner ℝ _ _ e₀ a) / 200 - (100 - @inner ℝ _ _ e₀ a') / 200
          = -(@inner ℝ _ _ e₀ (a - a')) / 200 by rw [inner_sub_right]; ring,
        abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 200)]
      linarith [abs_inner_le_mul he₀.le (le_refl ‖a - a'‖)]
  have hP_eq : pessimisticSet X_act F_t () = {v ∈ X_act | @inner ℝ _ _ e₀ v ≤ b} := by
    ext v; rw [mem_pessimisticSet_iff]
    refine ⟨fun ⟨hvX, hv⟩ ↦ ⟨hvX, by
      linarith [hσ_mono.le_iff_le.mp (by simpa [f₁, hσ0] using hv f₁ (Or.inr rfl) :
        σ (@inner ℝ _ _ e₀ v - b) ≤ σ 0)]⟩, fun ⟨hvX, hle⟩ ↦ ⟨hvX, ?_⟩⟩
    rintro g (rfl | rfl)
    · dsimp [f₀, b]; rw [inner_zero_left, zero_sub, ← hσ0]; exact hσ_mono.monotone (by norm_num)
    · dsimp [f₁]; rw [← hσ0]; exact hσ_mono.monotone (by linarith)
  have hP_closed : IsClosed (pessimisticSet X_act F_t ()) := by
    rw [hP_eq]; exact Metric.isClosed_closedBall.inter (isClosed_Iic.preimage
      (Continuous.inner (𝕜 := ℝ)
        (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin 1) ↦ e₀) continuous_id))
  have h0_P : (0 : EuclideanSpace ℝ (Fin 1)) ∈ pessimisticSet X_act F_t () := by
    rw [hP_eq]; exact ⟨Metric.mem_closedBall_self (by norm_num), by simp [b]⟩
  have haT_opt : aTilde ∈ optimisticSet X_act F_t () :=
    mem_optimisticSet_of_exists_le_zero (L := -1)
      (mem_closedBall_zero_iff.mpr (norm_smul_unit he₀ (by norm_num [D_a])).le)
      (fun g hg ↦ by rcases hg with rfl | rfl <;> exact (hσ_range _).1) ⟨f₀, Or.inl rfl, by
        dsimp [f₀, b]; rw [inner_zero_left, zero_sub, ← hσ0]; exact hσ_mono.monotone (by norm_num)⟩
  have hscale_aT : scalingFactor (pessimisticSet X_act F_t ()) aTilde = 1 / 5 := le_antisymm (by
      rw [scalingFactor_def]; refine Real.sSup_le ?_ (by norm_num)
      rintro γ ⟨_, hmem⟩; rw [hP_eq] at hmem; have hle := hmem.2
      dsimp [aTilde, D_a, b] at hle; rw [inner_smul_right, inner_smul_unit_self he₀] at hle
      linarith)
    (le_scalingFactor_of_mem ⟨by norm_num, by norm_num⟩ (by
      rw [hP_eq]; refine ⟨mem_closedBall_zero_iff.mpr ?_, ?_⟩
      · dsimp [aTilde, D_a]; rw [smul_smul, norm_smul_unit he₀ (by norm_num)]; norm_num
      · dsimp [aTilde, D_a, b]; rw [inner_smul_right, inner_smul_unit_self he₀]; norm_num))
  have hW_eq : ∀ a, classWidth F_t (a, ()) = |f₁ (a, ()) - f₀ (a, ())| :=
    fun _ ↦ by rw [show F_t = {f₀, f₁} from rfl, classWidth_two_eq]; exact abs_sub_comm _ _
  have hscale_lt : scalingFactor (pessimisticSet X_act F_t ()) aTilde <
      b / (b + (1 / c_low) * classWidth F_t (aTilde, ())) := by
    have hw_le2 : classWidth F_t (aTilde, ()) ≤ 2 := by
      rw [hW_eq]
      have h1 := hσ_range (@inner ℝ _ _ e₀ aTilde - b)
      have h0 := hσ_range (@inner ℝ _ _ (0 : EuclideanSpace ℝ (Fin 1)) aTilde - b)
      exact abs_le.mpr ⟨by dsimp [f₀, f₁]; linarith [h1.1, h0.2],
        by dsimp [f₀, f₁]; linarith [h1.2, h0.1]⟩
    have hw_nn := classWidth_nonneg F_t (aTilde, ())
    have hden_le : (20 : ℝ) + (1 / c_low) * classWidth F_t (aTilde, ()) ≤ 28 := by
      rw [show 1 / c_low = Real.pi by dsimp [c_low]; rw [one_div_one_div]]
      nlinarith [Real.pi_lt_four]
    have hdiv : (5 / 7 : ℝ) ≤
        (20 : ℝ) / ((20 : ℝ) + (1 / c_low) * classWidth F_t (aTilde, ())) :=
      (le_div_iff₀ (by positivity :
        0 < (20 : ℝ) + (1 / c_low) * classWidth F_t (aTilde, ()))).mpr (by linarith)
    change scalingFactor (pessimisticSet X_act F_t ()) aTilde <
      (20 : ℝ) / ((20 : ℝ) + (1 / c_low) * classWidth F_t (aTilde, ()))
    linarith [hscale_aT]
  have hw_ge_20 : ∀ v : EuclideanSpace ℝ (Fin 1), b ≤ @inner ℝ _ _ e₀ v →
      1 / 4 < classWidth F_t (v, ()) := fun v hv ↦ by
    rw [hW_eq]
    have hf1_ge : 0 ≤ f₁ (v, ()) := by dsimp [f₁]; rw [← hσ0]; exact hσ_mono.monotone (by linarith)
    have hf0_le : f₀ (v, ()) ≤ σ (-1) := by
      dsimp [f₀, b]; rw [inner_zero_left, zero_sub]; exact hσ_mono.monotone (by norm_num)
    have hmvt := (link_sub_mem_Icc_of_deriv_mem_Icc hσ_diff.differentiableOn hσ_deriv
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num : (-1 : ℝ) ≤ 0)).1
    rw [hσ0, zero_sub] at hmvt
    have h14 : (1 / 4 : ℝ) < c_low := one_div_lt_one_div_of_lt Real.pi_pos Real.pi_lt_four
    exact (by linarith : (1 / 4 : ℝ) < f₁ (v, ()) - f₀ (v, ())).trans_le (le_abs_self _)
  have hopt_gt :
      (c_high / c_low) * D_ℓ * D_a / (b * c_low) < optimalKappa X_act ℓ 1 F_seq M_map := by
    have hLHS_lt : (c_high / c_low) * D_ℓ * D_a / (b * c_low) < 1 / 5 := by
      rw [show (c_high / c_low) * D_ℓ * D_a / (b * c_low) = Real.pi / 20 by
        dsimp [c_high, c_low, D_ℓ, D_a, b]; field_simp [hpi_ne]; ring]; linarith [Real.pi_lt_four]
    have hInt_ℓ : ∀ μ : Measure (EuclideanSpace ℝ (Fin 1)),
        IsSupportedProbMeasure μ X_act → Integrable (fun a ↦ ℓ a () ()) μ := fun μ hμ ↦
      have := (isSupportedProbMeasure_iff.mp hμ).1
      Integrable.of_bound ((continuous_const.sub
        (continuous_const.inner continuous_id)).div_const _ |>.measurable.aestronglyMeasurable) 1
        ((ae_mem_of_isSupportedProbMeasure hμ).mono fun a ha ↦ by
          rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [(hℓ_bdd a ha () ()).1],
            by linarith [(hℓ_bdd a ha () ()).2]⟩)
    have hInt_W : ∀ μ : Measure (EuclideanSpace ℝ (Fin 1)), IsSupportedProbMeasure μ X_act →
        Integrable (fun a ↦ classWidth F_t (a, ())) μ := fun μ hμ ↦ by
      have := (isSupportedProbMeasure_iff.mp hμ).1
      rw [show (fun a ↦ classWidth F_t (a, ())) = fun a ↦ |f₁ (a, ()) - f₀ (a, ())| from
        funext hW_eq]
      exact Integrable.of_bound
        ((hσ_diff.continuous.comp ((continuous_const.inner continuous_id).sub continuous_const)).sub
          (hσ_diff.continuous.comp ((continuous_const.inner continuous_id).sub
            continuous_const))).abs.measurable.aestronglyMeasurable 2
        (Filter.Eventually.of_forall fun a ↦ by
          rw [Real.norm_eq_abs, abs_abs, abs_le]
          have h1 := hσ_range (@inner ℝ _ _ e₀ a - b)
          have h0 := hσ_range (@inner ℝ _ _ (0 : EuclideanSpace ℝ (Fin 1)) a - b)
          constructor <;> dsimp [f₀, f₁] <;> linarith [h1.1, h1.2, h0.1, h0.2])
    have hbdd := (optimalKappa_le_of_bound (A_set := X_act) (ℓ := ℓ) (T := 1) (F_seq := F_seq)
      (M := M_map) (by norm_num : (0 : ℝ) ≤ 8 / 5) fun t ht x' q hq y' ↦ by
        obtain rfl : t = 0 := Nat.lt_one_iff.mp ht; obtain rfl : x' = () := rfl
        obtain rfl : y' = () := rfl; dsimp [F_seq, M_map]
        let P_t := pessimisticSet X_act F_t ()
        let φ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
          fun v ↦ scalingFactor P_t v • v
        have hφ_meas : Measurable φ := measurable_scalingFactor_smul hP_closed
        have hq_X := hq.mono (optimisticSet_subset _ _ _)
        have hp_X := (isSupportedProbMeasure_linearScalingMapping hq h0_P hP_closed).mono
          (pessimisticSet_subset _ _ _)
        have hInt_ℓ_p := by simpa [linearScalingMapping_def] using hInt_ℓ _ hp_X
        have hInt_W_p := by simpa [linearScalingMapping_def] using hInt_W _ hp_X
        have hInt_ℓ_c : Integrable (fun x ↦ ℓ (φ x) () ()) q :=
          (integrable_map_measure hInt_ℓ_p.aestronglyMeasurable hφ_meas.aemeasurable).mp hInt_ℓ_p
        have hInt_W_c : Integrable (fun x ↦ classWidth F_t (φ x, ())) q :=
          (integrable_map_measure hInt_W_p.aestronglyMeasurable hφ_meas.aemeasurable).mp hInt_W_p
        rw [linearScalingMapping_def,
          integral_map hφ_meas.aemeasurable hInt_ℓ_p.aestronglyMeasurable,
          integral_map hφ_meas.aemeasurable hInt_W_p.aestronglyMeasurable,
          ← integral_sub hInt_ℓ_c (hInt_ℓ _ hq_X), ← integral_const_mul]
        refine integral_mono_ae (hInt_ℓ_c.sub (hInt_ℓ _ hq_X)) (hInt_W_c.const_mul _) ?_
        filter_upwards [ae_mem_of_isSupportedProbMeasure hq_X] with v hv
        by_cases hvP : v ∈ P_t
        · rw [show φ v = v by dsimp [φ]; rw [scalingFactor_eq_one_of_mem hvP, one_smul], sub_self]
          exact mul_nonneg (by norm_num) (classWidth_nonneg _ _)
        · have hv_gt : b < @inner ℝ _ _ e₀ v := by
            by_contra hle; push Not at hle; exact hvP ((show P_t = _ from hP_eq) ▸ ⟨hv, hle⟩)
          have hv_pos : 0 < @inner ℝ _ _ e₀ v := by dsimp [b] at hv_gt; linarith
          let α : ℝ := b / @inner ℝ _ _ e₀ v
          have hα_Icc : α ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨div_nonneg (by norm_num [b]) hv_pos.le, (div_le_one hv_pos).mpr hv_gt.le⟩
          have hα_le : α ≤ scalingFactor P_t v := le_scalingFactor_of_mem hα_Icc (by
            dsimp only [P_t]; rw [hP_eq]; refine ⟨mem_closedBall_zero_iff.mpr ?_, ?_⟩
            · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hα_Icc.1]
              exact (mul_le_mul_of_nonneg_right hα_Icc.2 (norm_nonneg v)).trans
                (by simpa using hX_bdd v hv)
            · rw [inner_smul_right]; dsimp [α]; rw [div_mul_cancel₀ _ hv_pos.ne'])
          have hb_le : b ≤ @inner ℝ _ _ e₀ (φ v) := by
            dsimp [φ]; rw [inner_smul_right]
            have hm := mul_le_mul_of_nonneg_right hα_le hv_pos.le
            dsimp [α] at hm; rwa [div_mul_cancel₀ _ hv_pos.ne'] at hm
          have hv_le100 : @inner ℝ _ _ e₀ v ≤ D_a := by
            simpa using (abs_le.mp (abs_inner_le_mul he₀.le (hX_bdd v hv))).2
          have hℓ_sub : ℓ (φ v) () () - ℓ v () () ≤ 2 / 5 := by
            dsimp [ℓ, b, D_a] at hb_le hv_le100 ⊢; linarith
          linarith [hw_ge_20 (φ v) hb_le]).2
    have hge_25 : (2 / 5 : ℝ) ≤ optimalKappa X_act ℓ 1 F_seq M_map := by
      have hw_pos : 0 < classWidth F_t ((20 : ℝ) • e₀, ()) :=
        (by norm_num : (0 : ℝ) < 1 / 4).trans
          (hw_ge_20 ((20 : ℝ) • e₀) (by dsimp [b]; rw [inner_smul_unit_self he₀]))
      have hw_le1 : classWidth F_t ((20 : ℝ) • e₀, ()) ≤ 1 := by
        rw [hW_eq, show f₁ ((20 : ℝ) • e₀, ()) = 0 by
            dsimp [f₁, b]; rw [inner_smul_unit_self he₀]; simpa using hσ0,
          zero_sub, abs_neg, abs_of_nonpos (by
            dsimp [f₀, b]; rw [inner_zero_left, zero_sub, ← hσ0]
            exact hσ_mono.monotone (by norm_num))]
        exact neg_le.mp (hσ_range _).1
      have hdiff : ℓ ((20 : ℝ) • e₀) () () - ℓ aTilde () () = 2 / 5 := by
        dsimp [ℓ, aTilde, D_a]; rw [inner_smul_unit_self he₀, inner_smul_unit_self he₀]; norm_num
      have hratio : (2 / 5 : ℝ) ≤
          (ℓ ((20 : ℝ) • e₀) () () - ℓ aTilde () ()) / classWidth F_t ((20 : ℝ) • e₀, ()) := by
        rw [hdiff]; exact (le_div_iff₀ hw_pos).mpr (by nlinarith)
      refine hratio.trans ?_
      refine le_optimalKappa_of_witness zero_lt_one ()
        (isSupportedProbMeasure_dirac haT_opt :
          IsSupportedProbMeasure _ (optimisticSet _ (F_seq 0) _))
        () hbdd ?_
      dsimp [F_seq, M_map]
      rw [linearScalingMapping_def, Measure.map_dirac, hscale_aT, integral_dirac, integral_dirac,
        integral_dirac, show (1 / 5 : ℝ) • aTilde = (20 : ℝ) • e₀ by
          dsimp [aTilde, D_a]; rw [smul_smul]; norm_num]
    linarith
  exact ⟨hσ_range, hσ0, hσ_mono, hσ_diff, hσ_deriv, Metric.isClosed_closedBall,
    convex_closedBall 0 D_a, Metric.mem_closedBall_self (by norm_num [D_a]), hX_bdd,
    ⟨0, Metric.mem_closedBall_self (by norm_num [b])⟩, fun _ ha ↦ mem_closedBall_zero_iff.mpr
      ((mem_closedBall_zero_iff.mp ha).trans (by norm_num [b, D_a])),
    hF_init, hℓ_bdd, hℓ_lip, haT_opt, hscale_aT, hscale_lt, hopt_gt⟩

/-! ### E7: `argmax` Over All Actions `A` Selects an Unsafe Action Outside `P_t` -/

/-- **Counterexample E7 (`eq:ex:mabmapping`)**: maximizing `classWidth F_t (·, ())` over all of
`A = Fin 3` rather than `P_t` can choose `a_Δ = 2 ∉ P_t`, violating `fStar a_Δ ≤ 0` (`f₀ 2 = 1`)
on round `1` with probability `1`, whereas `mabMaxWidthAction` selects `0 ∈ P_t`. -/
theorem counterexample_mab_argmax_over_all_actions_unsafe :
    let A_set : Set (Fin 3) := Set.univ
    let A₀ : Set (Fin 3) := {0}
    let f₀ : Fin 3 → ℝ := ![0, 0, 1]
    let f₁ : Fin 3 → ℝ := ![-1 / 2, 0, -1 / 2]
    let F : Set (Fin 3 → ℝ) := {f₀, f₁}
    let F_t : Set (Fin 3 × Unit → ℝ) := contextFreeConstraint '' F
    let P_t : Set (Fin 3) := pessimisticSet A_set F_t ()
    have hP : P_t.Nonempty := ⟨0, mem_pessimisticSet_iff.mpr ⟨Set.mem_univ 0, by
      rintro _ ⟨f, rfl | rfl, rfl⟩ <;> norm_num [f₀, f₁]⟩⟩
    A₀ ⊆ P_t ∧ P_t = {0, 1} ∧ IsActionSeparatedOn F_t A₀ (1 / 2) ∧
      (∀ a ∈ A_set, ProbabilityTheory.classWidth F_t (a, ()) ≤
        ProbabilityTheory.classWidth F_t (2, ())) ∧
      (∀ a ∈ P_t, ProbabilityTheory.classWidth F_t (a, ()) <
        ProbabilityTheory.classWidth F_t (2, ())) ∧
      (2 : Fin 3) ∉ P_t ∧ ¬ IsSafeAction (contextFreeConstraint f₀) 2 () ∧
      mabMaxWidthAction P_t hP F_t () = 0 ∧
      IsSafeAction (contextFreeConstraint f₀) (mabMaxWidthAction P_t hP F_t ()) () := by
  intro A_set A₀ f₀ f₁ F F_t P_t hP
  have hP_eq : P_t = {0, 1} := by
    dsimp only [P_t, F_t]; rw [pessimisticSet_image_contextFreeConstraint]; ext a
    simp only [A_set, Set.mem_ofPred_eq, Set.mem_univ, true_and, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    fin_cases a <;> simp [F] <;> norm_num [f₀, f₁]
  have hw_fn : ∀ a : Fin 3, ProbabilityTheory.classWidth F_t (a, ()) = ![1 / 2, 0, 3 / 2] a :=
    fun a ↦ by
      rw [classWidth_image_contextFreeConstraint, show F = {f₀, f₁} from rfl, classWidth_two_eq]
      fin_cases a <;> norm_num [f₀, f₁]
  have hmab0 : mabMaxWidthAction P_t hP F_t () = 0 := by
    have h0P : (0 : Fin 3) ∈ P_t := by rw [hP_eq]; exact Or.inl rfl
    have hle := le_classWidth_mabMaxWidthAction hP F_t () h0P
    rcases (hP_eq ▸ mabMaxWidthAction_mem hP F_t () :
      mabMaxWidthAction P_t hP F_t () ∈ ({0, 1} : Set (Fin 3))) with h0 | h1
    · exact h0
    · rw [Set.mem_singleton_iff.mp h1, hw_fn 1, hw_fn 0] at hle; norm_num at hle
  refine ⟨fun _ ha ↦ hP_eq ▸ Or.inl (Set.mem_singleton_iff.mp ha), hP_eq,
    isActionSeparatedOn_unit_iff.mpr ⟨by norm_num, by
      rintro _ ⟨f, rfl | rfl, rfl⟩ _ ⟨g, rfl | rfl, rfl⟩ hne <;>
        first | exact False.elim (hne rfl) | exact ⟨0, rfl, by norm_num [f₀, f₁]⟩⟩,
    fun a _ ↦ by fin_cases a <;> simp [hw_fn] <;> norm_num,
    fun a ha ↦ by rcases hP_eq ▸ ha with rfl | rfl <;> simp [hw_fn]; norm_num,
    by rw [hP_eq]; decide, by rw [isSafeAction_def]; norm_num [f₀], hmab0,
    by rw [hmab0, isSafeAction_def]; norm_num [f₀]⟩

/-! ### E8: Unanchored Boltzmann Scalar Feedback Shift-Invariance Obstruction -/

private lemma boltzmannLogPartition_add_const {m : ℕ} [NeZero m] (w : Fin m → ℝ) (c : ℝ) :
    boltzmannLogPartition (fun j ↦ w j + c) = boltzmannLogPartition w + c := by
  let φ : ℝ → ℝ := fun t ↦ boltzmannLogPartition (fun j ↦ w j + t) - t
  have hderiv : ∀ t₀ : ℝ, HasDerivAt φ 0 t₀ := fun t₀ ↦ by
    let w' : Fin m → ℝ := fun j ↦ w j + t₀
    let g : ℝ → ℝ := fun t ↦ t - t₀
    have hd := hasDerivAt_boltzmannLogPartition_line w' (fun _ ↦ (1 : ℝ))
    simp only [mul_one, sum_boltzmannProb] at hd
    have hd' : HasDerivAt (fun s : ℝ ↦ boltzmannLogPartition (w' + s • (fun _ ↦ (1 : ℝ))))
        1 (g t₀) := by simpa [g, sub_self] using hd
    have hcomp := (hd'.comp t₀ ((hasDerivAt_id t₀).sub_const t₀)).sub (hasDerivAt_id t₀)
    have hfn :
        ((fun s : ℝ ↦ boltzmannLogPartition (w' + s • (fun _ ↦ (1 : ℝ)))) ∘ g) - id = φ := by
      ext t; simp only [φ, g, Pi.sub_apply, Function.comp_apply, id_eq]
      rw [show w' + (t - t₀) • (fun _ ↦ (1 : ℝ)) = fun j ↦ w j + t by
        ext j; simp [w', Pi.add_apply, Pi.smul_apply, smul_eq_mul]]
    rw [hfn] at hcomp; norm_num at hcomp; exact hcomp
  linarith [is_const_of_deriv_eq_zero (fun t ↦ (hderiv t).differentiableAt)
    (fun t ↦ (hderiv t).deriv) c 0, show φ 0 = boltzmannLogPartition w by simp [φ]]

/-- Adding a uniform constant shift `c` to every constraint logit leaves `boltzmannProb`
unchanged. -/
theorem boltzmannProb_add_const {m : ℕ} (vals : Fin m → ℝ) (c : ℝ) (i : Fin m) :
    boltzmannProb (fun j ↦ vals j + c) i = boltzmannProb vals i := by
  have : NeZero m := ⟨Nat.ne_of_gt (Fin.pos i)⟩
  have hfun :
      (fun t : ℝ ↦ boltzmannLogPartition (Function.update (fun j ↦ vals j + c) i (t + c))) =
      fun t : ℝ ↦ boltzmannLogPartition (Function.update vals i t) + c := funext fun t ↦ by
    rw [show Function.update (fun j ↦ vals j + c) i (t + c) =
        fun j ↦ Function.update vals i t j + c
      from funext fun j ↦ by by_cases hj : j = i <;> simp [Function.update, hj]]
    exact boltzmannLogPartition_add_const (Function.update vals i t) c
  have hd := hasDerivAt_boltzmannLogPartition_update (fun j ↦ vals j + c) i
  have hlhs : HasDerivAt
      (fun t : ℝ ↦ boltzmannLogPartition (Function.update (fun j ↦ vals j + c) i (t + c)))
      (boltzmannProb (fun j ↦ vals j + c) i) (vals i) := by
    simpa [Function.comp_def] using hd.comp (vals i) ((hasDerivAt_id (vals i)).add_const c)
  rw [hfun] at hlhs
  exact hlhs.unique ((hasDerivAt_boltzmannLogPartition_update vals i).add_const c)

/-- **Shift-invariance of Boltzmann scalar feedback (`sec_extensions.tex:21`)**: shifting all
constraint values uniformly by `c : ℝ` leaves `boltzmannChoicePMF` unchanged. -/
theorem boltzmannChoicePMF_add_const {m : ℕ} [NeZero m] (vals : Fin m → ℝ) (c : ℝ) :
    boltzmannChoicePMF (fun i ↦ vals i + c) = boltzmannChoicePMF vals := by
  ext i; rw [boltzmannChoicePMF_apply, boltzmannChoicePMF_apply, boltzmannProb_add_const]

private lemma boltzmannProb_const_fin2 (c : ℝ) (i : Fin 2) :
    boltzmannProb (fun _ : Fin 2 ↦ c) i = 1 / 2 := by
  have h01 : boltzmannProb (fun _ : Fin 2 ↦ c) 0 = boltzmannProb (fun _ : Fin 2 ↦ c) 1 :=
    le_antisymm (boltzmannProb_mono_index _ le_rfl) (boltzmannProb_mono_index _ le_rfl)
  have hsum := sum_boltzmannProb (fun _ : Fin 2 ↦ c)
  rw [Fin.sum_univ_two, h01] at hsum
  have h1 : boltzmannProb (fun _ : Fin 2 ↦ c) 1 = 1 / 2 := by linarith
  fin_cases i <;> [exact h01.trans h1; exact h1]

private lemma integrable_sub_sq {q : Measure ℝ} [IsProbabilityMeasure q]
    (hq : Integrable (fun z : ℝ ↦ z ^ 2) q) (c : ℝ) :
    Integrable (fun z : ℝ ↦ (z - c) ^ 2) q :=
  ((hq.const_mul 2).add (integrable_const (2 * c ^ 2))).mono'
    ((continuous_id.sub continuous_const).pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z ↦ by
      dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [sq_nonneg (z + c)])

private lemma sq_sub_half_sum_ge (z : ℝ) :
    (1 / 2 : ℝ) ≤ (z - -(1 / 2)) ^ 2 + (z - 1 / 2) ^ 2 := by nlinarith [sq_nonneg z]

private lemma max_sum_integral_sq_ge {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P : Measure α) [IsProbabilityMeasure P] (T : ℕ)
    (q : ℕ → Fin 2 → α → Measure ℝ)
    (hq_prob : ∀ t < T, ∀ i y, IsProbabilityMeasure (q t i y))
    (hq_int : ∀ t < T, ∀ i y, Integrable (fun z : ℝ ↦ z ^ 2) (q t i y)) :
    (T : ℝ) / 2 ≤ max
      (∑ t ∈ Finset.range T, ∑ i : Fin 2, ∫ y : α, ∫ z : ℝ, (z - -(1 / 2)) ^ 2 ∂(q t i y) ∂P)
      (∑ t ∈ Finset.range T, ∑ i : Fin 2, ∫ y : α, ∫ z : ℝ, (z - 1 / 2) ^ 2 ∂(q t i y) ∂P) := by
  have hpt : ∀ t ∈ Finset.range T, ∀ i : Fin 2,
      (1 / 2 : ℝ) ≤ (∫ y : α, ∫ z : ℝ, (z - -(1 / 2)) ^ 2 ∂(q t i y) ∂P) +
        (∫ y : α, ∫ z : ℝ, (z - 1 / 2) ^ 2 ∂(q t i y) ∂P) := fun t ht i ↦ by
    have htm := Finset.mem_range.mp ht
    rw [← integral_add Integrable.of_finite Integrable.of_finite]
    refine le_trans (by simp) (integral_mono (integrable_const (1 / 2 : ℝ))
      (Integrable.of_finite.add Integrable.of_finite) fun y ↦ ?_)
    have _ := hq_prob t htm i y
    have h1 := integrable_sub_sq (hq_int t htm i y) (-(1 / 2))
    have h2 := integrable_sub_sq (hq_int t htm i y) (1 / 2)
    rw [← integral_add h1 h2]
    exact le_trans (by simp) (integral_mono (integrable_const _) (h1.add h2) sq_sub_half_sum_ge)
  have hsum : (T : ℝ) ≤
      (∑ t ∈ Finset.range T, ∑ i : Fin 2, ∫ y : α, ∫ z : ℝ, (z - -(1 / 2)) ^ 2 ∂(q t i y) ∂P) +
      (∑ t ∈ Finset.range T, ∑ i : Fin 2, ∫ y : α, ∫ z : ℝ, (z - 1 / 2) ^ 2 ∂(q t i y) ∂P) := by
    rw [← Finset.sum_add_distrib]
    refine le_trans (by simp : (T : ℝ) ≤ ∑ _ ∈ Finset.range T, (1 : ℝ))
      (Finset.sum_le_sum fun t ht ↦ ?_)
    rw [← Finset.sum_add_distrib]
    exact le_trans (by simp : (1 : ℝ) ≤ ∑ _ : Fin 2, (1 / 2 : ℝ))
      (Finset.sum_le_sum fun i _ ↦ hpt t ht i)
  rcases le_total
    (∑ t ∈ Finset.range T, ∑ i : Fin 2, ∫ y : α, ∫ z : ℝ, (z - -(1 / 2)) ^ 2 ∂(q t i y) ∂P)
    (∑ t ∈ Finset.range T, ∑ i : Fin 2, ∫ y : α, ∫ z : ℝ, (z - 1 / 2) ^ 2 ∂(q t i y) ∂P)
    with h | h <;> [rw [max_eq_right h]; rw [max_eq_left h]] <;> linarith

private lemma max_sum_integral_sq_det_ge {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P : Measure α) [IsProbabilityMeasure P] (T : ℕ)
    (zHat : ℕ → Fin 2 → α → ℝ) :
    (T : ℝ) / 2 ≤ max
      (∑ t ∈ Finset.range T, ∑ i : Fin 2, ∫ y : α, (zHat t i y - -(1 / 2)) ^ 2 ∂P)
      (∑ t ∈ Finset.range T, ∑ i : Fin 2, ∫ y : α, (zHat t i y - 1 / 2) ^ 2 ∂P) := by
  have hd : ∀ (c : ℝ) (t : ℕ) (i : Fin 2) (y : α),
      ∫ z : ℝ, (z - c) ^ 2 ∂Measure.dirac (zHat t i y) = (zHat t i y - c) ^ 2 :=
    fun c t i y ↦ integral_dirac (fun z : ℝ ↦ (z - c) ^ 2) (zHat t i y)
  simpa only [hd] using max_sum_integral_sq_ge P T (fun t i y ↦ Measure.dirac (zHat t i y))
    (fun _ _ _ _ ↦ inferInstance) (fun _ _ _ _ ↦ integrable_dirac (by simp))

/-- **Counterexample E8 (`sec_extensions.tex` ll. 20–22)**: under unanchored Boltzmann
constraint-choice feedback, taking `m = 2`, `A = Unit`, `fSafe := fun _ _ ↦ -(1 / 2)`, and
`fUnsafe := fun _ _ ↦ 1 / 2` (both bounded in `[-1, 1]`), the feedback law `boltzmannChoicePMF`
is identical (`(1/2, 1/2)` on `Fin 2`) at every `(a, x)`, `fSafe` is safe while `fUnsafe` is
unsafe, yet any deterministic or randomized regression predictor or safety classifier depending
only on the Boltzmann choice feedback suffers expected squared error at least `1 / 2` (at
`T = 1`, or `T / 2` over `T ≥ 1` rounds), cannot satisfy `SatisfiesOnlineRegressionOracle` for
both models with `δ < 1 / 2` and `regOR < T / 4`, and misclassifies safety with probability at
least `1 / 2` under at least one model. -/
theorem counterexample_boltzmann_unanchored_unidentifiable :
    let fSafe : Fin 2 → Unit × Unit → ℝ := fun _ _ ↦ -(1 / 2)
    let fUnsafe : Fin 2 → Unit × Unit → ℝ := fun _ _ ↦ 1 / 2
    let pSafe : PMF (Fin 2) := boltzmannChoicePMF (fun i ↦ fSafe i ((), ()))
    let pUnsafe : PMF (Fin 2) := boltzmannChoicePMF (fun i ↦ fUnsafe i ((), ()))
    let μ : Measure (Fin 2) := pSafe.toMeasure
    (∀ i : Fin 2, ∀ p : Unit × Unit, fSafe i p ∈ Set.Icc (-1 : ℝ) 1) ∧
      (∀ i : Fin 2, ∀ p : Unit × Unit, fUnsafe i p ∈ Set.Icc (-1 : ℝ) 1) ∧
      pSafe = pUnsafe ∧
      (∀ p : Unit × Unit,
        boltzmannChoicePMF (fun i ↦ fSafe i p) = boltzmannChoicePMF (fun i ↦ fUnsafe i p)) ∧
      (∀ i : Fin 2, IsSafeAction (fSafe i) () ()) ∧
      (∀ i : Fin 2, ¬ IsSafeAction (fUnsafe i) () ()) ∧
      IsProbabilityMeasure μ ∧ (∀ i : Fin 2, μ.real {i} = 1 / 2) ∧
      (∀ zHat : Fin 2 → Fin 2 → ℝ, (1 / 2 : ℝ) ≤ max
        (∑ i : Fin 2, ∫ y : Fin 2, (zHat i y - fSafe i ((), ())) ^ 2 ∂μ)
        (∑ i : Fin 2, ∫ y : Fin 2, (zHat i y - fUnsafe i ((), ())) ^ 2 ∂μ)) ∧
      (∀ q : Fin 2 → Fin 2 → Measure ℝ, (∀ i y, IsProbabilityMeasure (q i y)) →
        (∀ i y, Integrable (fun z : ℝ ↦ z ^ 2) (q i y)) →
        (1 / 2 : ℝ) ≤ max
          (∑ i : Fin 2, ∫ y : Fin 2, ∫ z : ℝ, (z - fSafe i ((), ())) ^ 2 ∂(q i y) ∂μ)
          (∑ i : Fin 2, ∫ y : Fin 2, ∫ z : ℝ, (z - fUnsafe i ((), ())) ^ 2 ∂(q i y) ∂μ)) ∧
      (∀ T : ℕ, 1 ≤ T →
        let P : Measure (Fin T → Fin 2) := Measure.pi (fun _ : Fin T ↦ μ)
        IsProbabilityMeasure P ∧
        (∀ zHatT : ℕ → Fin 2 → (Fin T → Fin 2) → ℝ, (T : ℝ) / 2 ≤ max
          (∑ t ∈ Finset.range T, ∑ i : Fin 2,
            ∫ y : Fin T → Fin 2, (zHatT t i y - fSafe i ((), ())) ^ 2 ∂P)
          (∑ t ∈ Finset.range T, ∑ i : Fin 2,
            ∫ y : Fin T → Fin 2, (zHatT t i y - fUnsafe i ((), ())) ^ 2 ∂P)) ∧
        (∀ qT : ℕ → Fin 2 → (Fin T → Fin 2) → Measure ℝ,
          (∀ t < T, ∀ i y, IsProbabilityMeasure (qT t i y)) →
          (∀ t < T, ∀ i y, Integrable (fun z : ℝ ↦ z ^ 2) (qT t i y)) →
          (T : ℝ) / 2 ≤ max
            (∑ t ∈ Finset.range T, ∑ i : Fin 2,
              ∫ y : Fin T → Fin 2, ∫ z : ℝ, (z - fSafe i ((), ())) ^ 2 ∂(qT t i y) ∂P)
            (∑ t ∈ Finset.range T, ∑ i : Fin 2,
              ∫ y : Fin T → Fin 2, ∫ z : ℝ, (z - fUnsafe i ((), ())) ^ 2 ∂(qT t i y) ∂P)) ∧
        (∀ (i : Fin 2) (δ : ℝ) (zHatS : ℕ → (Fin T → Fin 2) → ℝ) (regOR : ℝ),
          δ < 1 / 2 → regOR < (T : ℝ) / 4 →
          ¬ (SatisfiesOnlineRegressionOracle P (fSafe i) T δ
              (fun _ _ ↦ ()) (fun _ _ ↦ ()) zHatS regOR ∧
             SatisfiesOnlineRegressionOracle P (fUnsafe i) T δ
              (fun _ _ ↦ ()) (fun _ _ ↦ ()) zHatS regOR)) ∧
        (∀ dec : (Fin T → Fin 2) → PMF Bool, (1 / 2 : ℝ) ≤ max
          (∫ y : Fin T → Fin 2, (dec y false).toReal ∂P)
          (∫ y : Fin T → Fin 2, (dec y true).toReal ∂P))) := by
  intro fSafe fUnsafe pSafe pUnsafe μ
  have hEq : ∀ p : Unit × Unit,
      boltzmannChoicePMF (fun i ↦ fSafe i p) = boltzmannChoicePMF (fun i ↦ fUnsafe i p) :=
    fun p ↦ by
      have hsh : (fun i : Fin 2 ↦ fUnsafe i p) = fun i ↦ fSafe i p + 1 :=
        funext fun _ ↦ by dsimp [fSafe, fUnsafe]; norm_num
      rw [hsh, boltzmannChoicePMF_add_const]
  have hμ_prob : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  have hμ_half : ∀ i : Fin 2, μ.real {i} = 1 / 2 := fun i ↦ by
    dsimp [μ, pSafe, fSafe]
    rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i),
      boltzmannChoicePMF_apply, ENNReal.toReal_ofReal (boltzmannProb_nonneg _ _)]
    exact boltzmannProb_const_fin2 (-(1 / 2)) i
  refine ⟨fun _ _ ↦ ⟨by norm_num [fSafe], by norm_num [fSafe]⟩,
    fun _ _ ↦ ⟨by norm_num [fUnsafe], by norm_num [fUnsafe]⟩, hEq ((), ()), hEq,
    fun _ ↦ by rw [isSafeAction_iff]; norm_num [fSafe],
    fun _ ↦ by rw [isSafeAction_iff]; norm_num [fUnsafe], hμ_prob, hμ_half,
    fun zHat ↦ by
      dsimp only [fSafe, fUnsafe]; simpa using max_sum_integral_sq_det_ge μ 1 (fun _ ↦ zHat),
    fun q hqp hqi ↦ by
      dsimp only [fSafe, fUnsafe]
      simpa using max_sum_integral_sq_ge μ 1 (fun _ ↦ q) (fun _ _ ↦ hqp) (fun _ _ ↦ hqi), ?_⟩
  intro T _ P
  refine ⟨by dsimp [P]; infer_instance, fun zHatT ↦ max_sum_integral_sq_det_ge P T zHatT,
    fun qT hqp hqi ↦ max_sum_integral_sq_ge P T qT hqp hqi, ?_, ?_⟩
  · rintro i δ zHatS regOR hδ hreg ⟨hS, hU⟩
    let E₁ :=
      {y : Fin T → Fin 2 | ∑ t ∈ Finset.range T, (zHatS t y - fSafe i ((), ())) ^ 2 ≤ regOR}
    let E₂ :=
      {y : Fin T → Fin 2 | ∑ t ∈ Finset.range T, (zHatS t y - fUnsafe i ((), ())) ^ 2 ≤ regOR}
    have h1 : 1 - δ ≤ P.real E₁ := by simpa [satisfiesOnlineRegressionOracle_def] using hS
    have h2 : 1 - δ ≤ P.real E₂ := by simpa [satisfiesOnlineRegressionOracle_def] using hU
    have hui := measureReal_union_add_inter (μ := P) (s := E₁) (Set.toFinite E₂).measurableSet
    have hu1 : P.real (E₁ ∪ E₂) ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    have hinter_pos : 0 < P.real (E₁ ∩ E₂) := by linarith
    obtain ⟨y, hy1, hy2⟩ : (E₁ ∩ E₂).Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty.mp hemp, measureReal_empty] at hinter_pos
      exact lt_irrefl 0 hinter_pos
    have hsum_le : (∑ t ∈ Finset.range T, (zHatS t y - fSafe i ((), ())) ^ 2) +
        (∑ t ∈ Finset.range T, (zHatS t y - fUnsafe i ((), ())) ^ 2) ≤ 2 * regOR :=
      (add_le_add hy1 hy2).trans_eq (two_mul regOR).symm
    have hsum_ge : (T : ℝ) / 2 ≤ (∑ t ∈ Finset.range T, (zHatS t y - fSafe i ((), ())) ^ 2) +
        (∑ t ∈ Finset.range T, (zHatS t y - fUnsafe i ((), ())) ^ 2) := by
      rw [← Finset.sum_add_distrib]
      refine le_trans (by simp [div_eq_mul_inv] : (T : ℝ) / 2 ≤ ∑ _ ∈ Finset.range T, (1 / 2 : ℝ))
        (Finset.sum_le_sum fun t _ ↦ sq_sub_half_sum_ge (zHatS t y))
    linarith
  · intro dec
    have hdec_sum : ∀ y : Fin T → Fin 2, (dec y false).toReal + (dec y true).toReal = 1 :=
      fun y ↦ by
        have htsum : ∑ b : Bool, dec y b = 1 := by simpa [tsum_fintype] using (dec y).tsum_coe
        rw [Fintype.sum_bool, add_comm] at htsum
        rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), htsum,
          ENNReal.toReal_one]
    have hsum : (∫ y : Fin T → Fin 2, (dec y false).toReal ∂P) +
        (∫ y : Fin T → Fin 2, (dec y true).toReal ∂P) = 1 := by
      rw [← integral_add Integrable.of_finite Integrable.of_finite]; simp_rw [hdec_sum]; simp
    rcases le_total (∫ y : Fin T → Fin 2, (dec y false).toReal ∂P)
      (∫ y : Fin T → Fin 2, (dec y true).toReal ∂P)
      with h | h <;> [rw [max_eq_right h]; rw [max_eq_left h]] <;> linarith

end Papers.arxiv_2403_04033
