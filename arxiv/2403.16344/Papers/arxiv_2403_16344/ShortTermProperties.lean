module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Ali Khan, Raviraj Adve, "Percentile
   Optimization in Wireless Networks- Part I: Power Control for Max-Min-Rate to Sum-Rate
   Maximization (and Everything in Between)", arXiv:2403.16344 (v1),
   https://arxiv.org/abs/2403.16344v1, DOI: https://doi.org/10.1109/TSP.2024.3372250. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_16344.PercentileProperties

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Convexity, Non-Smoothness, and Smoothed Hypograph Reformulation (Section IV-A)

Formalizes Section IV-A (Remark 7 and the smoothed hypograph reformulation in Eqs. (14)–(15)) of
`arXiv:2403.16344v1` under standard Lean axioms: failure of concavity, convexity, and $C^1$ /
Fréchet smoothness for `shortTermSLqPObj` when $K_q \notin \{1, K\}$, together with the
$\binom{K}{K_q}$-constraint smoothed slack-variable reformulation and its exact equivalence to
Problem (13).

## Main declarations

- **Remark 7 (Section IV-A, non-concavity, non-convexity, and non-smoothness)**:
  `Papers.arxiv_2403_16344.exists_not_concaveOn_and_not_convexOn_shortTermSLqPObj`,
  `Papers.arxiv_2403_16344.unitDiagChannel`,
  `Papers.arxiv_2403_16344.interfRate_unitDiagChannel`,
  `Papers.arxiv_2403_16344.not_differentiableAt_midpoint_shortTermSLqPObj`,
  `Papers.arxiv_2403_16344.not_differentiableOn_shortTermSLqPObj_unitDiag`,
  `Papers.arxiv_2403_16344.not_contDiffOn_shortTermSLqPObj_unitDiag`.
- **Smoothed hypograph reformulation (Section IV-A, Eqs. (14)–(15))**:
  `Papers.arxiv_2403_16344.smoothHypographSet`,
  `Papers.arxiv_2403_16344.card_smoothHypograph_constraints`,
  `Papers.arxiv_2403_16344.card_smoothHypograph_constraints_four_two`,
  `Papers.arxiv_2403_16344.contDiffOn_subsetSum_interfRate_of_order`,
  `Papers.arxiv_2403_16344.contDiffOn_infty_subsetSum_interfRate`,
  `Papers.arxiv_2403_16344.contDiffOn_subsetSum_interfRate`,
  `Papers.arxiv_2403_16344.exists_isMaxOn_shortTermSLqPObj`,
  `Papers.arxiv_2403_16344.mem_smoothHypographSet_iff_le_shortTermSLqPObj`,
  `Papers.arxiv_2403_16344.isMaxOn_smoothHypographSet_iff`,
  `Papers.arxiv_2403_16344.sSup_smoothHypographSet_eq`.

## Source correspondence

- `bare_jrnl.tex` (`arXiv:2403.16344v1`, Section IV-A, lines
  523–564): Remark 7 (lines 523–529), and `\label{smoothed_SLqP}`.

## Formalization Notes

None in Section IV-A.
-/

public section

namespace Papers.arxiv_2403_16344

open scoped ContDiff

/-! ### 1. Remark 7: Non-Concavity, Non-Convexity, and Non-Smoothness -/

private lemma card_filter_lt_fin {K m : ℕ} (hm : m ≤ K) :
    (Finset.univ.filter fun i : Fin K ↦ i.val < m).card = m := by
  have hbij : (Finset.univ.filter fun i : Fin K ↦ i.val < m) =
      Finset.univ.map (Fin.castLEEmb hm) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
    exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [hbij, Finset.card_map, Finset.card_fin]

private lemma slqp_eq_sum_of_forall_le_aux {K m : ℕ} {x : Fin K → ℝ} {S : Finset (Fin K)}
    (hS : S.card = m) (hle : ∀ i ∈ S, ∀ j ∉ S, x i ≤ x j) :
    slqp m x = ∑ i ∈ S, x i := by
  classical
  have hmK : m ≤ K := by simpa [hS] using S.card_le_univ
  refine le_antisymm (hS ▸ slqp_le_sum_subset x S) ?_
  obtain ⟨T, hT, hTsum⟩ := exists_subset_sum_eq_slqp hmK x
  rw [← hTsum]
  have hScard_split : (S ∩ T).card + (S \ T).card = m := by simp [hS]
  have hTcard_split : (T ∩ S).card + (T \ S).card = m := by simp [hT]
  have hinter : S ∩ T = T ∩ S := Finset.inter_comm S T
  have hdiff_card : (S \ T).card = (T \ S).card := by rw [← hinter] at hTcard_split; omega
  have hS_decomp : ∑ i ∈ S, x i = (∑ i ∈ S \ T, x i) + ∑ i ∈ S ∩ T, x i := by
    conv_lhs => rw [← Finset.sdiff_union_inter S T]
    exact Finset.sum_union (Finset.disjoint_sdiff_inter S T)
  have hT_decomp : ∑ i ∈ T, x i = (∑ i ∈ T \ S, x i) + ∑ i ∈ S ∩ T, x i := by
    conv_lhs => rw [← Finset.sdiff_union_inter T S]
    rw [Finset.sum_union (Finset.disjoint_sdiff_inter T S), hinter]
  rw [hS_decomp, hT_decomp]
  suffices hsub : ∑ i ∈ S \ T, x i ≤ ∑ i ∈ T \ S, x i by linarith
  rcases (S \ T).eq_empty_or_nonempty with hemp | hne
  · simp [hemp, Finset.card_eq_zero.mp (by simpa [hemp] using hdiff_card.symm : (T \ S).card = 0)]
  · let M := (S \ T).sup' hne x
    have hle_M : ∑ i ∈ S \ T, x i ≤ ((S \ T).card : ℝ) * M := by
      simpa [Finset.sum_const, nsmul_eq_mul] using
        Finset.sum_le_sum (f := x) (g := fun _ ↦ M) fun i hi ↦ Finset.le_sup' x hi
    have hge_M : ((T \ S).card : ℝ) * M ≤ ∑ j ∈ T \ S, x j := by
      simpa [Finset.sum_const, nsmul_eq_mul] using
        Finset.sum_le_sum (f := fun _ ↦ M) (g := x) fun j hj ↦ Finset.sup'_le hne x fun i hi ↦
          hle i (Finset.mem_sdiff.mp hi).1 j (Finset.mem_sdiff.mp hj).2
    rw [hdiff_card] at hle_M; exact hle_M.trans hge_M

private noncomputable def remark7Channel (K : ℕ) (σSq Pmax : ℝ) (j k : Fin K) : ℂ :=
  let s := Real.sqrt (σSq / Pmax)
  if j = k then (if k.val < 2 then ((s : ℝ) : ℂ) else ((2 * s : ℝ) : ℂ))
  else if (j.val = 0 ∧ k.val = 1) ∨ (j.val = 1 ∧ k.val = 0) then ((2 * s : ℝ) : ℂ) else 0

private def remark7Profile (K : ℕ) (Pmax a b c : ℝ) (k : Fin K) : ℝ :=
  Pmax * (if k.val = 0 then a else if k.val = 1 then b else c)

private lemma remark7Profile_mem {K : ℕ} {Pmax a b c : ℝ} (hP : 0 ≤ Pmax)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    remark7Profile K Pmax a b c ∈ shortTermFeasibleSet K Pmax := by
  rw [mem_shortTermFeasibleSet_iff]
  intro k; simp only [remark7Profile]; split_ifs <;> exact ⟨by positivity, by nlinarith⟩

private lemma norm_sq_ofReal_mul_sqrt (c : ℝ) {σSq Pmax : ℝ} (hσ : 0 < σSq) (hP : 0 < Pmax) :
    ‖((c * Real.sqrt (σSq / Pmax) : ℝ) : ℂ)‖ ^ 2 = c ^ 2 * (σSq / Pmax) := by
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (div_nonneg hσ.le hP.le)]

private lemma interfRate_remark7_zero {K : ℕ} {σSq Pmax : ℝ} (a b c : ℝ)
    (hK : 3 ≤ K) (hσ : 0 < σSq) (hP : 0 < Pmax) (hb : 0 ≤ b) :
    interfRate (remark7Channel K σSq Pmax) σSq (remark7Profile K Pmax a b c) ⟨0, by omega⟩ =
      Real.log (1 + a / (4 * b + 1)) := by
  let k0 : Fin K := ⟨0, by omega⟩; let j1 : Fin K := ⟨1, by omega⟩
  have hσ_ne := hσ.ne'; have hP_ne := hP.ne'
  have hsig : signalPower (remark7Channel K σSq Pmax) (remark7Profile K Pmax a b c) k0 =
      σSq * a := by
    have h1 := norm_sq_ofReal_mul_sqrt 1 hσ hP; simp only [one_mul, one_pow] at h1
    have hch : remark7Channel K σSq Pmax k0 k0 = ((Real.sqrt (σSq / Pmax) : ℝ) : ℂ) := by
      simp [remark7Channel, k0]
    rw [signalPower_apply, hch, show remark7Profile K Pmax a b c k0 = Pmax * a by
      simp [remark7Profile, k0], h1]; field_simp [hP_ne]
  have hinterf : interfNoisePower (remark7Channel K σSq Pmax) σSq
      (remark7Profile K Pmax a b c) k0 = σSq * (4 * b + 1) := by
    rw [interfNoisePower_apply]
    have hsum : ∑ j ∈ Finset.univ.erase k0,
        remark7Profile K Pmax a b c j * ‖remark7Channel K σSq Pmax j k0‖ ^ 2 =
        remark7Profile K Pmax a b c j1 * ‖remark7Channel K σSq Pmax j1 k0‖ ^ 2 := by
      refine Finset.sum_eq_single j1 ?_ (fun h ↦ (h (by simp [j1, k0, Fin.ext_iff])).elim)
      intro j hj hj_ne
      have hj0 : j.val ≠ 0 := fun hv ↦ (Finset.mem_erase.mp hj).1 (Fin.ext hv)
      have hj1 : j.val ≠ 1 := fun hv ↦ hj_ne (Fin.ext hv)
      simp [remark7Channel, k0, Fin.ext_iff, hj0, hj1]
    have hch1 : remark7Channel K σSq Pmax j1 k0 = ((2 * Real.sqrt (σSq / Pmax) : ℝ) : ℂ) := by
      simp [remark7Channel, j1, k0, Fin.ext_iff]
    rw [hsum, hch1, show remark7Profile K Pmax a b c j1 = Pmax * b by simp [remark7Profile, j1],
      norm_sq_ofReal_mul_sqrt 2 hσ hP]; field_simp [hP_ne]; ring
  rw [interfRate_apply, hsig, hinterf]
  congr 1; field_simp [hσ_ne, show 4 * b + 1 ≠ 0 by linarith]

private lemma interfRate_remark7Channel_profile {K : ℕ} {σSq Pmax : ℝ} (a b c : ℝ)
    (hK : 3 ≤ K) (hσ : 0 < σSq) (hP : 0 < Pmax) (hb : 0 ≤ b) (ha : 0 ≤ a) (k : Fin K) :
    interfRate (remark7Channel K σSq Pmax) σSq (remark7Profile K Pmax a b c) k =
      if k.val = 0 then Real.log (1 + a / (4 * b + 1))
      else if k.val = 1 then Real.log (1 + b / (4 * a + 1))
      else Real.log (1 + 4 * c) := by
  by_cases hk0 : k.val = 0
  · have hk_eq : k = ⟨0, by omega⟩ := Fin.ext hk0
    rw [hk_eq]; simpa using interfRate_remark7_zero a b c hK hσ hP hb
  · by_cases hk1 : k.val = 1
    · let τ : Equiv.Perm (Fin K) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
      have hτ0 : τ ⟨0, by omega⟩ = k := by simp [τ, Equiv.swap_apply_left, Fin.ext_iff, hk1]
      have hch_symm : ∀ i j, remark7Channel K σSq Pmax (τ i) (τ j) =
          remark7Channel K σSq Pmax i j := fun i j ↦ by
        by_cases hij : i = j
        · subst hij
          by_cases hi0 : i = ⟨0, by omega⟩
          · subst hi0; simp [τ, remark7Channel]
          · by_cases hi1 : i = ⟨1, by omega⟩
            · subst hi1; simp [τ, remark7Channel]
            · simp [τ, Equiv.swap_apply_of_ne_of_ne hi0 hi1]
        · have hne' : τ i ≠ τ j := τ.injective.ne hij
          by_cases hi0 : i = ⟨0, by omega⟩ <;> by_cases hi1 : i = ⟨1, by omega⟩ <;>
            by_cases hj0 : j = ⟨0, by omega⟩ <;> by_cases hj1 : j = ⟨1, by omega⟩
          all_goals try subst hi0
          all_goals try subst hi1
          all_goals try subst hj0
          all_goals try subst hj1
          all_goals simp_all [τ, Equiv.swap_apply_of_ne_of_ne, remark7Channel, Fin.ext_iff]
      have hprof_symm : ∀ j, remark7Profile K Pmax a b c (τ j) =
          remark7Profile K Pmax b a c j := fun j ↦ by
        by_cases hj0 : j = ⟨0, by omega⟩
        · subst hj0; simp [τ, remark7Profile]
        · by_cases hj1 : j = ⟨1, by omega⟩
          · subst hj1; simp [τ, remark7Profile]
          · simp [τ, Equiv.swap_apply_of_ne_of_ne hj0 hj1, remark7Profile,
              show j.val ≠ 0 from fun h ↦ hj0 (Fin.ext h),
              show j.val ≠ 1 from fun h ↦ hj1 (Fin.ext h)]
      have hB_eq : interfNoisePower (remark7Channel K σSq Pmax) σSq
          (remark7Profile K Pmax a b c) (τ ⟨0, by omega⟩) =
          interfNoisePower (remark7Channel K σSq Pmax) σSq
            (remark7Profile K Pmax b a c) ⟨0, by omega⟩ := by
        rw [interfNoisePower_apply, interfNoisePower_apply]; congr 1
        refine Finset.sum_bij (fun j _ ↦ τ.symm j)
          (fun j hj ↦ by
            simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj ⊢
            exact fun h ↦ hj (by simpa using congrArg τ h))
          (fun _ _ _ _ h ↦ τ.symm.injective h)
          (fun j hj ↦ ⟨τ j, by
            simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj ⊢
            exact τ.injective.ne hj, by simp⟩)
          fun j _ ↦ ?_
        have h1 := hprof_symm (τ.symm j); have h2 := hch_symm (τ.symm j) ⟨0, by omega⟩
        simp only [Equiv.apply_symm_apply] at h1 h2; rw [h1, h2]
      have hA_eq : signalPower (remark7Channel K σSq Pmax) (remark7Profile K Pmax a b c)
          (τ ⟨0, by omega⟩) = signalPower (remark7Channel K σSq Pmax)
            (remark7Profile K Pmax b a c) ⟨0, by omega⟩ := by
        rw [signalPower_apply, signalPower_apply, hprof_symm, hch_symm]
      rw [← hτ0, interfRate_apply, hA_eq, hB_eq, ← interfRate_apply,
        interfRate_remark7_zero b a c hK hσ hP ha, hτ0]; simp [hk1]
    · have hk2 : ¬ k.val < 2 := by omega
      have hsig : signalPower (remark7Channel K σSq Pmax) (remark7Profile K Pmax a b c) k =
          σSq * (4 * c) := by
        have hch : remark7Channel K σSq Pmax k k = ((2 * Real.sqrt (σSq / Pmax) : ℝ) : ℂ) := by
          simp [remark7Channel, hk2]
        rw [signalPower_apply, hch, show remark7Profile K Pmax a b c k = Pmax * c by
          simp [remark7Profile, hk0, hk1], norm_sq_ofReal_mul_sqrt 2 hσ hP]
        field_simp [hP.ne']; ring
      have hinterf : interfNoisePower (remark7Channel K σSq Pmax) σSq
          (remark7Profile K Pmax a b c) k = σSq := by
        rw [interfNoisePower_apply]
        have hsum : ∑ j ∈ Finset.univ.erase k,
            remark7Profile K Pmax a b c j * ‖remark7Channel K σSq Pmax j k‖ ^ 2 = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            simp [remark7Channel, (Finset.mem_erase.mp hj).1, hk0, hk1]
        linarith
      simp only [interfRate_apply, hsig, hinterf, hk0, hk1, ↓reduceIte]
      congr 1; field_simp [hσ.ne']

private lemma shortTermSLqPObj_remark7Channel_profile {K m : ℕ} {σSq Pmax : ℝ} (a b c : ℝ)
    (hm1 : 1 < m) (hmK : m < K) (hσ : 0 < σSq) (hP : 0 < Pmax)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hac : a / (4 * b + 1) ≤ 4 * c)
    (hbc : b / (4 * a + 1) ≤ 4 * c) :
    shortTermSLqPObj m (remark7Channel K σSq Pmax) σSq (remark7Profile K Pmax a b c) =
      Real.log (1 + a / (4 * b + 1)) + Real.log (1 + b / (4 * a + 1)) +
        ((m - 2 : ℕ) : ℝ) * Real.log (1 + 4 * c) := by
  have hK : 3 ≤ K := by omega
  let S : Finset (Fin K) := Finset.univ.filter fun i : Fin K ↦ i.val < m
  have hScard : S.card = m := card_filter_lt_fin hmK.le
  rw [shortTermSLqPObj_apply, slqp_eq_sum_of_forall_le_aux hScard]
  · let i0 : Fin K := ⟨0, by omega⟩; let i1 : Fin K := ⟨1, by omega⟩
    have hi0 : i0 ∈ S := by simp [S, i0]; omega
    have hi1 : i1 ∈ S.erase i0 := by simp [S, i0, i1, Fin.ext_iff]; omega
    rw [← Finset.add_sum_erase S _ hi0, ← Finset.add_sum_erase (S.erase i0) _ hi1]
    have hr0 := interfRate_remark7Channel_profile a b c hK hσ hP hb ha i0
    have hr1 := interfRate_remark7Channel_profile a b c hK hσ hP hb ha i1
    simp only [i0, i1, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega] at hr0 hr1
    have hconst : ∀ i ∈ (S.erase i0).erase i1,
        interfRate (remark7Channel K σSq Pmax) σSq (remark7Profile K Pmax a b c) i =
        Real.log (1 + 4 * c) := fun i hi ↦ by
      have hi1' : i.val ≠ 1 := fun hv ↦ (Finset.mem_erase.mp hi).1 (Fin.ext hv)
      have hi0' : i.val ≠ 0 :=
        fun hv ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext hv)
      simpa [hi0', hi1'] using interfRate_remark7Channel_profile a b c hK hσ hP hb ha i
    have hcard : ((S.erase i0).erase i1).card = m - 2 := by
      rw [Finset.card_erase_of_mem hi1, Finset.card_erase_of_mem hi0, hScard]; omega
    rw [hr0, hr1, Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hcard, add_assoc]
  · intro i _ j hj
    have hj_ge : m ≤ j.val := by simpa [S] using hj
    have hrj : interfRate (remark7Channel K σSq Pmax) σSq (remark7Profile K Pmax a b c) j =
        Real.log (1 + 4 * c) := by
      simpa [show j.val ≠ 0 by omega, show j.val ≠ 1 by omega] using
        interfRate_remark7Channel_profile a b c hK hσ hP hb ha j
    rw [hrj, interfRate_remark7Channel_profile a b c hK hσ hP hb ha i]
    split_ifs
    · exact Real.log_le_log (by positivity) (by linarith)
    · exact Real.log_le_log (by positivity) (by linarith)
    · exact le_rfl

/-- For every $m \notin \{1, K\}$ ($1 < m < K$) and any $\sigma^2 > 0$, $P_{\max} > 0$, there
exists a complex channel matrix $h$ such that `shortTermSLqPObj m h σSq` is neither concave nor
convex on the power box `shortTermFeasibleSet K Pmax`. -/
theorem exists_not_concaveOn_and_not_convexOn_shortTermSLqPObj {K m : ℕ} {σSq Pmax : ℝ}
    (hm1 : 1 < m) (hmK : m < K) (hσ : 0 < σSq) (hP : 0 < Pmax) :
    ∃ h : Fin K → Fin K → ℂ,
      ¬ ConcaveOn ℝ (shortTermFeasibleSet K Pmax) (shortTermSLqPObj m h σSq) ∧
        ¬ ConvexOn ℝ (shortTermFeasibleSet K Pmax) (shortTermSLqPObj m h σSq) := by
  refine ⟨remark7Channel K σSq Pmax, fun hconc ↦ ?_, fun hconv ↦ ?_⟩
  · let p₁ := remark7Profile K Pmax 1 0 1; let p₂ := remark7Profile K Pmax 0 1 1
    have hp₁ := remark7Profile_mem (K := K) hP.le zero_le_one le_rfl le_rfl zero_le_one
      zero_le_one le_rfl
    have hp₂ := remark7Profile_mem (K := K) hP.le le_rfl zero_le_one zero_le_one le_rfl
      zero_le_one le_rfl
    have hmid_eq : (1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂ =
        remark7Profile K Pmax (1 / 2) (1 / 2) 1 := by
      ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, p₁, p₂, remark7Profile]
      split_ifs <;> ring
    have hineq := hconc.2 hp₁ hp₂ (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [hmid_eq] at hineq
    change (1 / 2 : ℝ) * shortTermSLqPObj m (remark7Channel K σSq Pmax) σSq p₁ +
        (1 / 2 : ℝ) * shortTermSLqPObj m (remark7Channel K σSq Pmax) σSq p₂ ≤
      shortTermSLqPObj m (remark7Channel K σSq Pmax) σSq
        (remark7Profile K Pmax (1 / 2) (1 / 2) 1) at hineq
    rw [shortTermSLqPObj_remark7Channel_profile 1 0 1 hm1 hmK hσ hP zero_le_one le_rfl
        (by norm_num) (by norm_num),
      shortTermSLqPObj_remark7Channel_profile 0 1 1 hm1 hmK hσ hP le_rfl zero_le_one
        (by norm_num) (by norm_num),
      shortTermSLqPObj_remark7Channel_profile (1 / 2) (1 / 2) 1 hm1 hmK hσ hP (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)] at hineq
    rw [show (1 : ℝ) + (1 / 2) / (4 * (1 / 2) + 1) = 7 / 6 by norm_num,
      show (1 : ℝ) + 1 / (4 * (0 : ℝ) + 1) = 2 by norm_num,
      show Real.log ((1 : ℝ) + 0 / (4 * (1 : ℝ) + 1)) = 0 by simp] at hineq
    have hlog_add : Real.log (7 / 6 : ℝ) + Real.log (7 / 6 : ℝ) = Real.log (49 / 36 : ℝ) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    linarith [Real.log_lt_log (by norm_num : (0 : ℝ) < 49 / 36) (by norm_num : (49 / 36 : ℝ) < 2)]
  · let p₀ := remark7Profile K Pmax 0 0 0; let p₁ := remark7Profile K Pmax 1 0 1
    have hp₀ := remark7Profile_mem (K := K) hP.le le_rfl zero_le_one le_rfl zero_le_one
      le_rfl zero_le_one
    have hp₁ := remark7Profile_mem (K := K) hP.le zero_le_one le_rfl le_rfl zero_le_one
      zero_le_one le_rfl
    have hmid_eq : (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • p₁ =
        remark7Profile K Pmax (1 / 2) 0 (1 / 2) := by
      ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, p₀, p₁, remark7Profile]
      split_ifs <;> ring
    have hineq := hconv.2 hp₀ hp₁ (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [hmid_eq] at hineq
    change shortTermSLqPObj m (remark7Channel K σSq Pmax) σSq
        (remark7Profile K Pmax (1 / 2) 0 (1 / 2)) ≤
      (1 / 2 : ℝ) * shortTermSLqPObj m (remark7Channel K σSq Pmax) σSq p₀ +
        (1 / 2 : ℝ) * shortTermSLqPObj m (remark7Channel K σSq Pmax) σSq p₁ at hineq
    rw [shortTermSLqPObj_remark7Channel_profile 0 0 0 hm1 hmK hσ hP le_rfl le_rfl
        (by norm_num) (by norm_num),
      shortTermSLqPObj_remark7Channel_profile 1 0 1 hm1 hmK hσ hP zero_le_one le_rfl
        (by norm_num) (by norm_num),
      shortTermSLqPObj_remark7Channel_profile (1 / 2) 0 (1 / 2) hm1 hmK hσ hP (by norm_num)
        le_rfl (by norm_num) (by norm_num)] at hineq
    rw [show (1 : ℝ) + (1 / 2) / (4 * (0 : ℝ) + 1) = 3 / 2 by norm_num,
      show (1 : ℝ) + 1 / (4 * (0 : ℝ) + 1) = 2 by norm_num,
      show (1 : ℝ) + 4 * (1 / 2 : ℝ) = 3 by norm_num,
      show (1 : ℝ) + 4 * (1 : ℝ) = 5 by norm_num] at hineq
    simp only [zero_div, add_zero, Real.log_one, mul_zero] at hineq
    have hlog32 : Real.log 2 < 2 * Real.log (3 / 2 : ℝ) := by
      rw [two_mul, ← Real.log_mul (by norm_num) (by norm_num)]
      exact Real.log_lt_log (by norm_num) (by norm_num)
    have hlog35 : Real.log 5 ≤ 2 * Real.log 3 := by
      rw [two_mul, ← Real.log_mul (by norm_num) (by norm_num)]
      exact Real.log_le_log (by norm_num) (by norm_num)
    nlinarith [Nat.cast_nonneg (α := ℝ) (m - 2)]

/-- Unit-diagonal interference-free channel matrix $h_{j \to k} = \delta_{j k}$. -/
def unitDiagChannel (K : ℕ) (j k : Fin K) : ℂ :=
  if j = k then 1 else 0

lemma unitDiagChannel_def (K : ℕ) :
    unitDiagChannel K = fun j k ↦ if j = k then (1 : ℂ) else 0 := by rfl

@[simp]
theorem unitDiagChannel_apply (K : ℕ) (j k : Fin K) :
    unitDiagChannel K j k = if j = k then 1 else 0 := by rfl

/-- Evaluation of `interfRate` on `unitDiagChannel K`, yielding $\log(1 + p_k / \sigma^2)$. -/
theorem interfRate_unitDiagChannel {K : ℕ} (σSq : ℝ) (p : Fin K → ℝ) (k : Fin K) :
    interfRate (unitDiagChannel K) σSq p k = Real.log (1 + p k / σSq) := by
  have hB : interfNoisePower (unitDiagChannel K) σSq p k = σSq := by
    rw [interfNoisePower_apply]
    have hsum : ∑ j ∈ Finset.univ.erase k, p j * ‖unitDiagChannel K j k‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
    linarith
  rw [interfRate_apply, signalPower_apply, hB]; simp

private lemma slqp_add_const {K m : ℕ} (hm : m ≤ K) (c : ℝ) (x : Fin K → ℝ) :
    slqp m (fun k ↦ c + x k) = (m : ℝ) * c + slqp m x := by
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hScard, hSsum⟩ := exists_subset_sum_eq_slqp hm x
    have hle := hScard ▸ slqp_le_sum_subset (fun k ↦ c + x k) S
    simpa [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hScard, hSsum] using hle
  · obtain ⟨S, hScard, hSsum⟩ := exists_subset_sum_eq_slqp hm (fun k ↦ c + x k)
    have hle := hScard ▸ slqp_le_sum_subset x S
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hScard] at hSsum
    linarith

private lemma shortTermFeasibleSet_mem_nhds_midpoint (K : ℕ) {Pmax : ℝ} (hP : 0 < Pmax) :
    shortTermFeasibleSet K Pmax ∈ nhds (fun _ : Fin K ↦ Pmax / 2) := by
  let U : Set (Fin K → ℝ) := Set.pi Set.univ fun _ : Fin K ↦ Set.Ioo (0 : ℝ) Pmax
  have hU : U ∈ nhds (fun _ : Fin K ↦ Pmax / 2) :=
    (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).mem_nhds
      fun _ _ ↦ ⟨by linarith, by linarith⟩
  exact Filter.mem_of_superset hU fun p hp ↦ mem_shortTermFeasibleSet_iff.mpr fun k ↦
    ⟨(hp k (Set.mem_univ k)).1.le, (hp k (Set.mem_univ k)).2.le⟩

/-- For $1 \le m < K$, $\sigma^2 > 0$, and $P_{\max} > 0$,
`shortTermSLqPObj m (unitDiagChannel K) σSq` is not differentiable at the interior point
$(P_{\max}/2, \ldots, P_{\max}/2)$ of `shortTermFeasibleSet K Pmax`. -/
theorem not_differentiableAt_midpoint_shortTermSLqPObj {K m : ℕ} {σSq Pmax : ℝ}
    (hm1 : 1 ≤ m) (hmK : m < K) (hσ : 0 < σSq) (hP : 0 < Pmax) :
    (fun _ : Fin K ↦ Pmax / 2) ∈ shortTermFeasibleSet K Pmax ∧
      ¬ DifferentiableAt ℝ (shortTermSLqPObj m (unitDiagChannel K) σSq)
        (fun _ : Fin K ↦ Pmax / 2) := by
  refine ⟨mem_shortTermFeasibleSet_iff.mpr fun _ ↦ ⟨by linarith, by linarith⟩, fun hdiff ↦ ?_⟩
  let r₀ : ℝ := Real.log (1 + (Pmax / 2) / σSq)
  let Ψ : (Fin K → ℝ) → (Fin K → ℝ) := fun x k ↦ σSq * (Real.exp (r₀ + x k) - 1)
  have hΨ0 : Ψ 0 = fun _ : Fin K ↦ Pmax / 2 := by
    ext k; simp only [Ψ, Pi.zero_apply, add_zero, r₀]; rw [Real.exp_log (by positivity)]
    field_simp [hσ.ne']; ring
  have hΨ_diff : DifferentiableAt ℝ Ψ 0 := differentiableAt_pi.mpr fun k ↦
    ((Real.differentiable_exp.differentiableAt.comp 0
      ((differentiableAt_const r₀).add (differentiableAt_pi.mp differentiableAt_id k))).sub
      (differentiableAt_const 1)).const_mul σSq
  have hcomp_diff : DifferentiableAt ℝ
      ((shortTermSLqPObj m (unitDiagChannel K) σSq) ∘ Ψ) 0 :=
    DifferentiableAt.comp 0 (by simpa [hΨ0] using hdiff) hΨ_diff
  have hcomp_eq : ((shortTermSLqPObj m (unitDiagChannel K) σSq) ∘ Ψ) =
      fun x : Fin K → ℝ ↦ (m : ℝ) * r₀ + slqp m x := by
    ext x; simp only [Function.comp_apply, shortTermSLqPObj_apply]
    have hrate : interfRate (unitDiagChannel K) σSq (Ψ x) = fun k ↦ r₀ + x k := by
      ext k; rw [interfRate_unitDiagChannel, show 1 + Ψ x k / σSq = Real.exp (r₀ + x k) by
        simp only [Ψ]; field_simp [hσ.ne']; ring, Real.log_exp]
    rw [hrate, slqp_add_const hmK.le]
  rw [hcomp_eq] at hcomp_diff
  exact not_differentiableAt_zero_slqp hm1 hmK
    (by simpa using hcomp_diff.sub (differentiableAt_const ((m : ℝ) * r₀)))

/-- Non-differentiability of `shortTermSLqPObj m (unitDiagChannel K) σSq` on
`shortTermFeasibleSet K Pmax` for $1 \le m < K$, $\sigma^2 > 0$, and $P_{\max} > 0$. -/
theorem not_differentiableOn_shortTermSLqPObj_unitDiag {K m : ℕ} {σSq Pmax : ℝ}
    (hm1 : 1 ≤ m) (hmK : m < K) (hσ : 0 < σSq) (hP : 0 < Pmax) :
    ¬ DifferentiableOn ℝ (shortTermSLqPObj m (unitDiagChannel K) σSq)
      (shortTermFeasibleSet K Pmax) := fun hdiffOn ↦
  (not_differentiableAt_midpoint_shortTermSLqPObj hm1 hmK hσ hP).2
    (hdiffOn.differentiableAt (shortTermFeasibleSet_mem_nhds_midpoint K hP))

/-- Failure of $C^1$ smoothness of `shortTermSLqPObj m (unitDiagChannel K) σSq` on
`shortTermFeasibleSet K Pmax` for $1 \le m < K$, $\sigma^2 > 0$, and $P_{\max} > 0$. -/
theorem not_contDiffOn_shortTermSLqPObj_unitDiag {K m : ℕ} {σSq Pmax : ℝ}
    (hm1 : 1 ≤ m) (hmK : m < K) (hσ : 0 < σSq) (hP : 0 < Pmax) :
    ¬ ContDiffOn ℝ 1 (shortTermSLqPObj m (unitDiagChannel K) σSq)
      (shortTermFeasibleSet K Pmax) := fun hcd ↦
  (not_differentiableAt_midpoint_shortTermSLqPObj hm1 hmK hσ hP).2
    ((hcd.contDiffAt (shortTermFeasibleSet_mem_nhds_midpoint K hP)).differentiableAt one_ne_zero)

/-! ### 2. Smoothed Hypograph Reformulation (Section IV-A, Eqs. (14)–(15)) -/

/-- Feasible region of the smoothed hypograph reformulation, pairing a feasible power vector
$p \in [0, P_{\max}]^K$ with a slack variable $t \in \mathbb{R}$ bounded above by every
$m$-element subset sum of user rates. -/
def smoothHypographSet (K m : ℕ) (h : Fin K → Fin K → ℂ) (σSq Pmax : ℝ) :
    Set ((Fin K → ℝ) × ℝ) :=
  {pt | pt.1 ∈ shortTermFeasibleSet K Pmax ∧
    ∀ S ∈ Finset.univ.powersetCard m, pt.2 ≤ ∑ i ∈ S, interfRate h σSq pt.1 i}

lemma smoothHypographSet_def (K m : ℕ) (h : Fin K → Fin K → ℂ) (σSq Pmax : ℝ) :
    smoothHypographSet K m h σSq Pmax =
      {pt | pt.1 ∈ shortTermFeasibleSet K Pmax ∧
        ∀ S ∈ Finset.univ.powersetCard m, pt.2 ≤ ∑ i ∈ S, interfRate h σSq pt.1 i} := by rfl

@[simp]
theorem mem_smoothHypographSet_iff {K m : ℕ} {h : Fin K → Fin K → ℂ} {σSq Pmax : ℝ}
    {pt : (Fin K → ℝ) × ℝ} :
    pt ∈ smoothHypographSet K m h σSq Pmax ↔
      pt.1 ∈ shortTermFeasibleSet K Pmax ∧
        ∀ S ∈ Finset.univ.powersetCard m, pt.2 ≤ ∑ i ∈ S, interfRate h σSq pt.1 i := by rfl

/-- The number of $m$-subset rate constraints over $K$ users equals $\binom{K}{m}$. -/
theorem card_smoothHypograph_constraints (K m : ℕ) :
    ((Finset.univ : Finset (Fin K)).powersetCard m).card = K.choose m := by
  simp [Finset.card_powersetCard]

/-- Four-user median ($K = 4$, $m = 2$) subset constraint count $\binom{4}{2} = 6$. -/
theorem card_smoothHypograph_constraints_four_two :
    ((Finset.univ : Finset (Fin 4)).powersetCard 2).card = 6 ∧ (4 : ℕ).choose 2 = 6 := by
  rw [card_smoothHypograph_constraints]
  decide

/-- For $\sigma^2 > 0$ and any $S \subseteq \mathrm{Fin}\,K$, the subset-sum rate function
$p \mapsto \sum_{i \in S} r_i(p)$ is smooth of every order $n \in \mathbb{N}_\infty^\omega$ on
`shortTermFeasibleSet K Pmax`. -/
theorem contDiffOn_subsetSum_interfRate_of_order {K : ℕ} {n : WithTop ℕ∞}
    (h : Fin K → Fin K → ℂ) {σSq : ℝ} (hσ : 0 < σSq) (Pmax : ℝ) (S : Finset (Fin K)) :
    ContDiffOn ℝ n (fun p : Fin K → ℝ ↦ ∑ i ∈ S, interfRate h σSq p i)
      (shortTermFeasibleSet K Pmax) := by
  intro p hp
  have hp_mem := (mem_shortTermFeasibleSet_iff.mp hp)
  have hp_nonneg : ∀ k, 0 ≤ p k := fun k ↦ (hp_mem k).1
  have hcdAt : ContDiffAt ℝ n (fun q : Fin K → ℝ ↦ ∑ i ∈ S, interfRate h σSq q i) p := by
    refine ContDiffAt.sum fun i _ ↦ ?_
    let proj_i : (Fin K → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have hA : ContDiffAt ℝ n (fun q : Fin K → ℝ ↦ signalPower h q i) p := by
      simp only [signalPower_apply]
      exact (proj_i.contDiff.contDiffAt).mul contDiffAt_const
    have hB : ContDiffAt ℝ n (fun q : Fin K → ℝ ↦ interfNoisePower h σSq q i) p := by
      simp only [interfNoisePower_apply]
      have hsum : ContDiffAt ℝ n
          (fun q : Fin K → ℝ ↦ ∑ j ∈ Finset.univ.erase i, q j * ‖h j i‖ ^ 2) p :=
        ContDiffAt.sum fun j _ ↦
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) j).contDiff.contDiffAt).mul
            contDiffAt_const
      exact hsum.add contDiffAt_const
    have hB_pos : 0 < interfNoisePower h σSq p i := interfNoisePower_pos h hσ hp_nonneg i
    have hA_nonneg : 0 ≤ signalPower h p i := signalPower_nonneg h (hp_nonneg i)
    have hinner : ContDiffAt ℝ n
        (fun q : Fin K → ℝ ↦ 1 + signalPower h q i / interfNoisePower h σSq q i) p :=
      contDiffAt_const.add (hA.div hB hB_pos.ne')
    have hinner_pos : 0 < 1 + signalPower h p i / interfNoisePower h σSq p i := by
      linarith [div_nonneg hA_nonneg hB_pos.le]
    simp only [interfRate_apply]
    exact hinner.log hinner_pos.ne'
  exact hcdAt.contDiffWithinAt

/-- $C^\infty$ smoothness of each subset-sum rate function on `shortTermFeasibleSet K Pmax` when
$\sigma^2 > 0$. -/
theorem contDiffOn_infty_subsetSum_interfRate {K : ℕ} (h : Fin K → Fin K → ℂ) {σSq : ℝ}
    (hσ : 0 < σSq) (Pmax : ℝ) (S : Finset (Fin K)) :
    ContDiffOn ℝ ∞ (fun p : Fin K → ℝ ↦ ∑ i ∈ S, interfRate h σSq p i)
      (shortTermFeasibleSet K Pmax) :=
  contDiffOn_subsetSum_interfRate_of_order h hσ Pmax S

/-- Real-analytic smoothness of each subset-sum rate function on `shortTermFeasibleSet K Pmax` when
$\sigma^2 > 0$. -/
theorem contDiffOn_subsetSum_interfRate {K : ℕ} (h : Fin K → Fin K → ℂ) {σSq : ℝ}
    (hσ : 0 < σSq) (Pmax : ℝ) (S : Finset (Fin K)) :
    ContDiffOn ℝ ⊤ (fun p : Fin K → ℝ ↦ ∑ i ∈ S, interfRate h σSq p i)
      (shortTermFeasibleSet K Pmax) :=
  contDiffOn_subsetSum_interfRate_of_order h hσ Pmax S

private lemma continuousOn_shortTermSLqPObj_aux {K : ℕ} (m : ℕ) (h : Fin K → Fin K → ℂ) {σSq : ℝ}
    (hσ : 0 < σSq) (Pmax : ℝ) :
    ContinuousOn (shortTermSLqPObj m h σSq) (shortTermFeasibleSet K Pmax) := by
  have hrate : ContinuousOn (interfRate h σSq) (shortTermFeasibleSet K Pmax) :=
    continuousOn_pi.mpr fun i ↦ by
      simpa using (contDiffOn_infty_subsetSum_interfRate h hσ Pmax {i}).continuousOn
  rw [show shortTermSLqPObj m h σSq = (slqp m : (Fin K → ℝ) → ℝ) ∘ interfRate h σSq by
    ext p; simp [shortTermSLqPObj_apply]]
  exact (continuous_slqp m).comp_continuousOn hrate

/-- Existence of a global maximizer of `shortTermSLqPObj m h σSq` on `shortTermFeasibleSet K Pmax`
for $\sigma^2 > 0$ and $P_{\max} \ge 0$. -/
theorem exists_isMaxOn_shortTermSLqPObj {K : ℕ} (m : ℕ) (h : Fin K → Fin K → ℂ)
    {σSq Pmax : ℝ} (hσ : 0 < σSq) (hP : 0 ≤ Pmax) :
    ∃ p ∈ shortTermFeasibleSet K Pmax,
      IsMaxOn (shortTermSLqPObj m h σSq) (shortTermFeasibleSet K Pmax) p :=
  (isCompact_shortTermFeasibleSet K Pmax).exists_isMaxOn
    (nonempty_shortTermFeasibleSet K hP) (continuousOn_shortTermSLqPObj_aux m h hσ Pmax)

/-- Characterization of `smoothHypographSet` membership as the hypograph of `shortTermSLqPObj`
when $m \le K$. -/
theorem mem_smoothHypographSet_iff_le_shortTermSLqPObj {K m : ℕ} (hm : m ≤ K)
    (h : Fin K → Fin K → ℂ) (σSq Pmax : ℝ) {p : Fin K → ℝ} {t : ℝ} :
    (p, t) ∈ smoothHypographSet K m h σSq Pmax ↔
      p ∈ shortTermFeasibleSet K Pmax ∧ t ≤ shortTermSLqPObj m h σSq p := by
  rw [mem_smoothHypographSet_iff, shortTermSLqPObj_apply]
  refine and_congr_right fun _ ↦ ⟨fun hall ↦ ?_, fun hle S hS ↦ ?_⟩
  · obtain ⟨S, hScard, hSsum⟩ := exists_subset_sum_eq_slqp hm (interfRate h σSq p)
    exact hSsum ▸ hall S (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩)
  · exact hle.trans ((Finset.mem_powersetCard.mp hS).2 ▸ slqp_le_sum_subset (interfRate h σSq p) S)

/-- Equivalence of maximizing the slack variable $t$ over `smoothHypographSet K m h σSq Pmax` and
maximizing `shortTermSLqPObj m h σSq` over `shortTermFeasibleSet K Pmax` for feasible pairs
$(p, t)$ when $m \le K$. -/
theorem isMaxOn_smoothHypographSet_iff {K m : ℕ} (hm : m ≤ K) (h : Fin K → Fin K → ℂ)
    (σSq Pmax : ℝ) {p : Fin K → ℝ} {t : ℝ}
    (hpt : (p, t) ∈ smoothHypographSet K m h σSq Pmax) :
    IsMaxOn Prod.snd (smoothHypographSet K m h σSq Pmax) (p, t) ↔
      IsMaxOn (shortTermSLqPObj m h σSq) (shortTermFeasibleSet K Pmax) p ∧
        t = shortTermSLqPObj m h σSq p := by
  obtain ⟨hp, ht_le⟩ := (mem_smoothHypographSet_iff_le_shortTermSLqPObj hm h σSq Pmax).mp hpt
  refine ⟨fun hmax ↦ ?_, ?_⟩
  · have ht_eq : t = shortTermSLqPObj m h σSq p := le_antisymm ht_le
      (hmax ((mem_smoothHypographSet_iff_le_shortTermSLqPObj hm h σSq Pmax).mpr ⟨hp, le_rfl⟩))
    exact ⟨fun q hq ↦ (hmax ((mem_smoothHypographSet_iff_le_shortTermSLqPObj hm h σSq Pmax).mpr
      ⟨hq, le_rfl⟩)).trans_eq ht_eq, ht_eq⟩
  · rintro ⟨hmax, rfl⟩ ⟨q, s⟩ hqs
    obtain ⟨hq, hs_le⟩ := (mem_smoothHypographSet_iff_le_shortTermSLqPObj hm h σSq Pmax).mp hqs
    exact hs_le.trans (hmax hq)

/-- Optimal value equality between the smoothed hypograph reformulation and `shortTermSLqPObj`
for $m \le K$, $\sigma^2 > 0$, and $P_{\max} \ge 0$. -/
theorem sSup_smoothHypographSet_eq {K m : ℕ} (hm : m ≤ K) (h : Fin K → Fin K → ℂ)
    {σSq Pmax : ℝ} (hσ : 0 < σSq) (hP : 0 ≤ Pmax) :
    sSup (Prod.snd '' smoothHypographSet K m h σSq Pmax) =
      sSup (shortTermSLqPObj m h σSq '' shortTermFeasibleSet K Pmax) := by
  obtain ⟨p, hp, hmax⟩ := exists_isMaxOn_shortTermSLqPObj m h hσ hP
  let v := shortTermSLqPObj m h σSq p
  have hg1 : IsGreatest (Prod.snd '' smoothHypographSet K m h σSq Pmax) v :=
    ⟨⟨(p, v), (mem_smoothHypographSet_iff_le_shortTermSLqPObj hm h σSq Pmax).mpr ⟨hp, le_rfl⟩, rfl⟩,
      by rintro _ ⟨⟨q, s⟩, hqs, rfl⟩
         exact ((mem_smoothHypographSet_iff_le_shortTermSLqPObj hm h σSq Pmax).mp hqs).2.trans
           (hmax ((mem_smoothHypographSet_iff_le_shortTermSLqPObj hm h σSq Pmax).mp hqs).1)⟩
  have hg2 : IsGreatest (shortTermSLqPObj m h σSq '' shortTermFeasibleSet K Pmax) v :=
    ⟨⟨p, hp, rfl⟩, by rintro _ ⟨q, hq, rfl⟩; exact hmax hq⟩
  rw [hg1.csSup_eq, hg2.csSup_eq]

end Papers.arxiv_2403_16344
