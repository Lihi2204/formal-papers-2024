module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan P Williams, Yang Liu, "Decision
   theory via model-free generalized fiducial inference", arXiv:2405.10458v1,
   https://arxiv.org/abs/2405.10458. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.Basic
public import Papers.arxiv_2405_10458.CredalUpperRisk
import Papers.arxiv_2405_10458.ConvexEndpoint

/-!
# Dempster–Hill Upper Risk Reduction and Deterministic Deviation Bounds

Formalization of the true risk (Eq. (5), `manuscript_mfgf_risk.tex:165-167`), empirical risk,
Dempster–Hill boundary excess `M(\vartheta)` and upper risk (Eq. (9),
`manuscript_mfgf_risk.tex:207-211`), the exact bridge from `mfgfUpperRisk` to `dhUpperRisk` for
distinct interior samples on `[a, b]`, and the deterministic three-term deviation inequality
(Eq. (11), `manuscript_mfgf_risk.tex:254-256`, and Eq. (12), `manuscript_mfgf_risk.tex:258-263`)
in Section 3.1 of `manuscript_mfgf_risk.tex`.

## Main declarations

- `trueRisk`, `empiricalRisk`, `empiricalRisk_eq_empiricalExpectation`: true risk
  `\risk(\vartheta) := \int \ell(\vartheta, y) dP(y)` (Eq. (5)) and empirical risk
  `\risk_n(\vartheta) := n⁻¹ \sum_{i=1}^n \ell(\vartheta, y_i)`.
- `dhBoundaryExcess`, `dhUpperRisk`, `boundarySupConst`, `lossOscillation`: boundary excess
  `M(\vartheta)`, Dempster–Hill upper risk `\risk_\mu(\vartheta)` (Eq. (9)), uniform endpoint
  constant `M`, and loss oscillation `L(\vartheta)` on `[a, b]`.
- `dhNonconformityIcc`, `mfgfUpperRisk_dhNonconformityIcc_eq_dhUpperRisk`: bridge proving that on
  `[a, b]` under the Dempster–Hill identity nonconformity measure with distinct interior
  observations, the general focal-set MFGF upper risk (`mfgfUpperRisk`) equals `dhUpperRisk`.
- `dhUpperRisk_sub_scaled_empiricalRisk_bounds`, `empiricalRisk_div_add_one_bounds`,
  `abs_dhUpperRisk_sub_trueRisk_le`: deterministic bounds (Eq. (11), Eq. (12)) and the
  three-term deviation bound `|\risk_\mu(\vartheta) - \risk(\vartheta)| ≤ 2 M / (n + 1)` plus
  `|\risk_n(\vartheta) - \risk(\vartheta)|`.

## Source correspondence

- `manuscript_mfgf_risk.tex` (`arXiv:2405.10458v1`):
  - Eq. (5) (`manuscript_mfgf_risk.tex:165-167`): `trueRisk`, `empiricalRisk`.
  - Eq. (8) (`manuscript_mfgf_risk.tex:203-205`), Eq. (9) (`manuscript_mfgf_risk.tex:207-211`):
    `dhBoundaryExcess`, `dhUpperRisk`, `mfgfUpperRisk_dhNonconformityIcc_eq_dhUpperRisk`.
  - Eq. (11) (`manuscript_mfgf_risk.tex:254-256`), Eq. (12) (`manuscript_mfgf_risk.tex:258-263`),
    and Section 3.1 triangle decomposition: `dhUpperRisk_sub_scaled_empiricalRisk_bounds`,
    `empiricalRisk_div_add_one_bounds`, `abs_dhUpperRisk_sub_trueRisk_le`.
-/

public section

namespace Papers.arxiv_2405_10458

open ProbabilityTheory MeasureTheory Set Finset

section DempsterHillRiskDefinitions

/-- **True risk (Eq. (5), `manuscript_mfgf_risk.tex:165-167`).**
`\risk(\vartheta) := \int \ell(\vartheta, y) dP(y)`. -/
@[expose] noncomputable def trueRisk {Θ 𝒴 : Type*} [MeasurableSpace 𝒴]
    (P : Measure 𝒴) (ℓ : Θ → 𝒴 → ℝ) (ϑ : Θ) : ℝ :=
  ∫ y, ℓ ϑ y ∂P

/-- Definitional unfolding of `trueRisk`. -/
lemma trueRisk_def {Θ 𝒴 : Type*} [MeasurableSpace 𝒴]
    (P : Measure 𝒴) (ℓ : Θ → 𝒴 → ℝ) (ϑ : Θ) :
    trueRisk P ℓ ϑ = ∫ y, ℓ ϑ y ∂P := rfl

/-- **Empirical risk (Section 3).**
`\risk_n(\vartheta) := n⁻¹ \sum_{i=1}^n \ell(\vartheta, y_i)`. -/
@[expose] noncomputable def empiricalRisk {n : ℕ} {Θ 𝒴 : Type*}
    (ℓ : Θ → 𝒴 → ℝ) (y : Fin n → 𝒴) (ϑ : Θ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ ϑ (y i)

/-- Definitional unfolding of `empiricalRisk`. -/
lemma empiricalRisk_def {n : ℕ} {Θ 𝒴 : Type*}
    (ℓ : Θ → 𝒴 → ℝ) (y : Fin n → 𝒴) (ϑ : Θ) :
    empiricalRisk ℓ y ϑ = (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ ϑ (y i) := rfl

/-- `empiricalRisk ℓ y ϑ` coincides with `ProbabilityTheory.empiricalExpectation y (ℓ ϑ)`. -/
lemma empiricalRisk_eq_empiricalExpectation {n : ℕ} {Θ 𝒴 : Type*}
    (ℓ : Θ → 𝒴 → ℝ) (y : Fin n → 𝒴) (ϑ : Θ) :
    empiricalRisk ℓ y ϑ = empiricalExpectation y (ℓ ϑ) := by
  rw [empiricalRisk_def, empiricalExpectation_def, Fintype.card_fin]

/-- **Boundary excess `M(\vartheta)` (Eq. (9), `manuscript_mfgf_risk.tex:207-211`).**
`M(\vartheta) := \ell(\vartheta, a) + \ell(\vartheta, b)` minus
`\min_{0 \le j \le n + 1} \ell(\vartheta, Y_j)`, where `Y_0 := a` and `Y_{n+1} := b`. -/
@[expose] noncomputable def dhBoundaryExcess {n : ℕ} (a b : ℝ) {Θ : Type*}
    (ℓ : Θ → ℝ → ℝ) (y : Fin n → ℝ) (ϑ : Θ) : ℝ :=
  ℓ ϑ a + ℓ ϑ b -
    Finset.univ.inf' Finset.univ_nonempty
      (fun j ↦ ℓ ϑ ((Fin.cons a (Fin.snoc y b) : Fin (n + 2) → ℝ) j))

/-- Definitional unfolding of `dhBoundaryExcess`. -/
lemma dhBoundaryExcess_def {n : ℕ} (a b : ℝ) {Θ : Type*}
    (ℓ : Θ → ℝ → ℝ) (y : Fin n → ℝ) (ϑ : Θ) :
    dhBoundaryExcess a b ℓ y ϑ =
      ℓ ϑ a + ℓ ϑ b -
        Finset.univ.inf' Finset.univ_nonempty
          (fun j ↦ ℓ ϑ ((Fin.cons a (Fin.snoc y b) : Fin (n + 2) → ℝ) j)) := rfl

/-- **Dempster–Hill MFGF upper risk (Eq. (9), `manuscript_mfgf_risk.tex:207-211`).**
`\risk_\mu(\vartheta) = (n + 1)⁻¹ (n \risk_n(\vartheta) + M(\vartheta))`. -/
@[expose] noncomputable def dhUpperRisk {n : ℕ} (a b : ℝ) {Θ : Type*}
    (ℓ : Θ → ℝ → ℝ) (y : Fin n → ℝ) (ϑ : Θ) : ℝ :=
  ((n : ℝ) + 1)⁻¹ * ((n : ℝ) * empiricalRisk ℓ y ϑ + dhBoundaryExcess a b ℓ y ϑ)

/-- Definitional unfolding of `dhUpperRisk`. -/
lemma dhUpperRisk_def {n : ℕ} (a b : ℝ) {Θ : Type*}
    (ℓ : Θ → ℝ → ℝ) (y : Fin n → ℝ) (ϑ : Θ) :
    dhUpperRisk a b ℓ y ϑ =
      ((n : ℝ) + 1)⁻¹ * ((n : ℝ) * empiricalRisk ℓ y ϑ + dhBoundaryExcess a b ℓ y ϑ) := rfl

/-- **Uniform endpoint constant `M` (Section 3.1).**
`M := \sup_{\vartheta \in \Theta} \ell(\vartheta, a)` plus
`\sup_{\vartheta \in \Theta} \ell(\vartheta, b)`. -/
@[expose] noncomputable def boundarySupConst (a b : ℝ) {Θ : Type*} (ℓ : Θ → ℝ → ℝ) : ℝ :=
  (⨆ ϑ : Θ, ℓ ϑ a) + (⨆ ϑ : Θ, ℓ ϑ b)

/-- Definitional unfolding of `boundarySupConst`. -/
lemma boundarySupConst_def (a b : ℝ) {Θ : Type*} (ℓ : Θ → ℝ → ℝ) :
    boundarySupConst a b ℓ = (⨆ ϑ : Θ, ℓ ϑ a) + (⨆ ϑ : Θ, ℓ ϑ b) := rfl

/-- **Loss oscillation `L(\vartheta)` on `[a, b]` (Section 3.1).**
`L(\vartheta) := \sup_{y \in [a, b]} \ell(\vartheta, y) - \inf_{y \in [a, b]} \ell(\vartheta, y)`.
-/
@[expose] noncomputable def lossOscillation (a b : ℝ) {Θ : Type*} (ℓ : Θ → ℝ → ℝ) (ϑ : Θ) : ℝ :=
  sSup (ℓ ϑ '' Icc a b) - sInf (ℓ ϑ '' Icc a b)

/-- Definitional unfolding of `lossOscillation`. -/
lemma lossOscillation_def (a b : ℝ) {Θ : Type*} (ℓ : Θ → ℝ → ℝ) (ϑ : Θ) :
    lossOscillation a b ℓ ϑ = sSup (ℓ ϑ '' Icc a b) - sInf (ℓ ϑ '' Icc a b) := rfl

end DempsterHillRiskDefinitions

section DempsterHillFocalBridge

/-- Dempster–Hill identity nonconformity measure restricted to `Icc a b`: `Ψ(u, y) := (y : ℝ)`. -/
@[expose] def dhNonconformityIcc (n : ℕ) {a b : ℝ} (_ : Fin n → Icc a b) (y : Icc a b) : ℝ :=
  (y : ℝ)

private lemma count_lt_eq_count_orderStatistic_lt {n : ℕ} (y : Fin n → ℝ) (z : ℝ) :
    (Finset.univ.filter fun i : Fin n ↦ y i < z).card =
      (Finset.univ.filter fun i : Fin n ↦ TauCeti.orderStatistic i y < z).card := by
  simp_rw [TauCeti.orderStatistic_def]
  exact (Finset.card_equiv (Tuple.sort y) fun i ↦ by simp).symm

private lemma strictMono_orderStatistic_of_injective {n : ℕ} {y : Fin n → ℝ}
    (hy : Function.Injective y) :
    StrictMono (fun i : Fin n ↦ TauCeti.orderStatistic i y) := by
  intro i j hij
  have hle : TauCeti.orderStatistic i y ≤ TauCeti.orderStatistic j y := by
    simp only [TauCeti.orderStatistic_def]
    exact Tuple.monotone_sort y hij.le
  refine lt_of_le_of_ne hle fun heq ↦ hij.ne ?_
  simp only [TauCeti.orderStatistic_def] at heq
  exact (Tuple.sort y).injective (hy heq)

private lemma card_filter_lt_eq_iff_of_strictMono {n : ℕ} {s : Fin n → ℝ} (hs : StrictMono s)
    (z : ℝ) (v : Fin (n + 1)) :
    (Finset.univ.filter fun i : Fin n ↦ s i < z).card = v.val ↔
      (∀ (hv0 : 0 < v.val), s ⟨v.val - 1, by omega⟩ < z) ∧
        (∀ (hvn : v.val < n), z ≤ s ⟨v.val, hvn⟩) := by
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ s i < z
  have hdown : ∀ i j : Fin n, j ∈ S → i ≤ j → i ∈ S := by
    intro i j hj hij
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨Finset.mem_univ i, (hs.monotone hij).trans_lt hj.2⟩
  constructor
  · intro hcard
    change S.card = v.val at hcard
    refine ⟨fun hv0 ↦ ?_, fun hvn ↦ ?_⟩
    · by_contra hnot
      have hle : z ≤ s ⟨v.val - 1, by omega⟩ := le_of_not_gt hnot
      have hsub : S ⊆ Finset.univ.filter fun i : Fin n ↦ i.val < v.val - 1 := by
        intro i hi
        rw [Finset.mem_filter] at hi ⊢
        refine ⟨Finset.mem_univ i, ?_⟩
        by_contra hge
        have hidx : (⟨v.val - 1, by omega⟩ : Fin n) ≤ i := by
          simpa [Fin.le_def] using Nat.le_of_not_lt hge
        exact not_lt_of_ge (hle.trans (hs.monotone hidx)) hi.2
      have hle_card : S.card ≤ v.val - 1 := by
        calc S.card ≤ (Finset.univ.filter fun i : Fin n ↦ i.val < v.val - 1).card :=
              Finset.card_le_card hsub
          _ ≤ v.val - 1 := by
              have hinj : Set.InjOn (fun i : Fin n ↦ i.val)
                  ↑(Finset.univ.filter fun i : Fin n ↦ i.val < v.val - 1) :=
                fun _ _ _ _ h ↦ Fin.ext h
              have himg : (Finset.univ.filter fun i : Fin n ↦ i.val < v.val - 1).image
                  (fun i : Fin n ↦ i.val) ⊆ Finset.range (v.val - 1) := by
                intro m hm
                obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
                exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
              calc (Finset.univ.filter fun i : Fin n ↦ i.val < v.val - 1).card
                  = ((Finset.univ.filter fun i : Fin n ↦ i.val < v.val - 1).image
                      (fun i : Fin n ↦ i.val)).card := (Finset.card_image_of_injOn hinj).symm
                _ ≤ (Finset.range (v.val - 1)).card := Finset.card_le_card himg
                _ = v.val - 1 := Finset.card_range _
      omega
    · by_contra hnot
      have hlt : s ⟨v.val, hvn⟩ < z := lt_of_not_ge hnot
      have hmem : (⟨v.val, hvn⟩ : Fin n) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      have hsup : (Finset.univ.filter fun i : Fin n ↦ i.val ≤ v.val) ⊆ S := by
        intro i hi
        exact hdown i ⟨v.val, hvn⟩ hmem (by simpa [Fin.le_def] using (Finset.mem_filter.mp hi).2)
      have hge_card : v.val + 1 ≤ S.card := by
        have hbij : (Finset.univ.filter fun i : Fin n ↦ i.val ≤ v.val).card = v.val + 1 := by
          have hinj : Set.InjOn (fun i : Fin n ↦ i.val)
              ↑(Finset.univ.filter fun i : Fin n ↦ i.val ≤ v.val) :=
            fun _ _ _ _ h ↦ Fin.ext h
          have himg : (Finset.univ.filter fun i : Fin n ↦ i.val ≤ v.val).image
              (fun i : Fin n ↦ i.val) = Finset.range (v.val + 1) := by
            ext m
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_range]
            constructor
            · rintro ⟨i, hi, rfl⟩; omega
            · intro hm
              have hmn : m < n := by omega
              exact ⟨⟨m, hmn⟩, by dsimp; omega, rfl⟩
          rw [← Finset.card_image_of_injOn hinj, himg, Finset.card_range]
        calc v.val + 1 = (Finset.univ.filter fun i : Fin n ↦ i.val ≤ v.val).card := hbij.symm
          _ ≤ S.card := Finset.card_le_card hsup
      omega
  · rintro ⟨hlo, hhi⟩
    have hEq : S = Finset.univ.filter fun i : Fin n ↦ i.val < v.val := by
      ext i
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hlt
        by_contra hge
        have hvn : v.val < n := lt_of_le_of_lt (Nat.le_of_not_lt hge) i.isLt
        have hidx : (⟨v.val, hvn⟩ : Fin n) ≤ i := by
          simpa [Fin.le_def] using Nat.le_of_not_lt hge
        exact not_lt_of_ge ((hhi hvn).trans (hs.monotone hidx)) hlt
      · intro hiv
        have hv0 : 0 < v.val := Nat.zero_lt_of_lt hiv
        have hidx : i ≤ ⟨v.val - 1, by omega⟩ := by
          simpa [Fin.le_def] using Nat.le_pred_of_lt hiv
        exact (hs.monotone hidx).trans_lt (hlo hv0)
    change S.card = v.val
    rw [hEq]
    have hinj : Set.InjOn (fun i : Fin n ↦ i.val)
        ↑(Finset.univ.filter fun i : Fin n ↦ i.val < v.val) :=
      fun _ _ _ _ h ↦ Fin.ext h
    have himg : (Finset.univ.filter fun i : Fin n ↦ i.val < v.val).image
        (fun i : Fin n ↦ i.val) = Finset.range v.val := by
      ext m
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hm
        have hmn : m < n := lt_of_lt_of_le hm (Nat.le_of_lt_succ v.isLt)
        exact ⟨⟨m, hmn⟩, hm, rfl⟩
    rw [← Finset.card_image_of_injOn hinj, himg, Finset.card_range]

private lemma mfgfCandidateRank_dhNonconformityIcc_eq {n : ℕ} {a b : ℝ}
    (yObs : Fin n → Icc a b) (y : Icc a b) :
    mfgfCandidateRank (dhNonconformityIcc n) yObs y =
      1 + (Finset.univ.filter fun i : Fin n ↦ (yObs i : ℝ) < (y : ℝ)).card := by
  rw [mfgfCandidateRank_def, mfgfRank_def]
  congr 1
  have hsub :
      (Finset.univ.filter fun j : Fin (n + 1) ↦
          leaveOneOutScore (dhNonconformityIcc n) (mfgfAugment yObs y) j <
            leaveOneOutScore (dhNonconformityIcc n) (mfgfAugment yObs y) (Fin.last n)) =
        (Finset.univ.filter fun i : Fin n ↦ (yObs i : ℝ) < (y : ℝ)).image Fin.castSucc := by
    ext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, leaveOneOutScore_apply,
        dhNonconformityIcc, mfgfAugment_castSucc, mfgfAugment_last, Finset.mem_image]
      constructor
      · intro hlt; exact ⟨i, hlt, rfl⟩
      · rintro ⟨i', hi', hEq⟩
        exact Fin.castSucc_injective _ hEq ▸ hi'
  rw [hsub, Finset.card_image_of_injective _ (Fin.castSucc_injective n)]

private lemma image_mfgfFocalSet_dhNonconformityIcc_zero {n : ℕ} {a b : ℝ} (hab : a ≤ b)
    {yObs : Fin n → Icc a b} (hy_inj : Function.Injective yObs) :
    Subtype.val '' mfgfFocalSet (dhNonconformityIcc n) yObs 1 =
      Icc a (paddedOrderStats a b (fun i ↦ (yObs i : ℝ)) (1 : Fin (n + 2))) := by
  let y' : Fin n → ℝ := fun i ↦ (yObs i : ℝ)
  have hy'_inj : Function.Injective y' := fun i j h ↦ hy_inj (Subtype.ext h)
  have hs_mono : StrictMono (fun i : Fin n ↦ TauCeti.orderStatistic i y') :=
    strictMono_orderStatistic_of_injective hy'_inj
  ext z
  simp only [Set.mem_image, mem_mfgfFocalSet_iff, mfgfCandidateRank_dhNonconformityIcc_eq,
    Subtype.exists, Set.mem_Icc]
  constructor
  · rintro ⟨w, ⟨hwa, hwb⟩, hcard, rfl⟩
    change 1 + (Finset.univ.filter fun i : Fin n ↦ y' i < w).card = 1 at hcard
    have hcard0 : (Finset.univ.filter fun i : Fin n ↦ TauCeti.orderStatistic i y' < w).card =
        (0 : Fin (n + 1)).val := by
      rw [← count_lt_eq_count_orderStatistic_lt]; dsimp; omega
    have hiff := (card_filter_lt_eq_iff_of_strictMono hs_mono w (0 : Fin (n + 1))).mp hcard0
    refine ⟨hwa, ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h1 : (1 : Fin (0 + 2)) = Fin.last (0 + 1) := rfl
      rw [h1, paddedOrderStats_last]
      exact hwb
    · have h1 : (1 : Fin (n + 2)) = (⟨0, hn⟩ : Fin n).castSucc.succ := rfl
      rw [h1, paddedOrderStats_succ_castSucc]
      exact hiff.2 hn
  · rintro ⟨hza, hzu⟩
    refine ⟨z, ⟨hza, ?_⟩, ?_, rfl⟩
    · exact hzu.trans ((paddedOrderStats_mem_Icc hab (fun i ↦ (yObs i).2) (1 : Fin (n + 2))).2)
    · have hiff : (Finset.univ.filter fun i : Fin n ↦ TauCeti.orderStatistic i y' < z).card =
          (0 : Fin (n + 1)).val := by
        rw [card_filter_lt_eq_iff_of_strictMono hs_mono z (0 : Fin (n + 1))]
        refine ⟨fun h ↦ False.elim (Nat.not_lt_zero _ h), fun hn ↦ ?_⟩
        have h1 : (1 : Fin (n + 2)) = (⟨0, hn⟩ : Fin n).castSucc.succ := rfl
        rw [h1, paddedOrderStats_succ_castSucc] at hzu
        exact hzu
      rw [count_lt_eq_count_orderStatistic_lt, hiff]
      rfl

private lemma image_mfgfFocalSet_dhNonconformityIcc_succ {n : ℕ} {a b : ℝ} (hab : a ≤ b)
    {yObs : Fin n → Icc a b} (hy_inj : Function.Injective yObs) (k : Fin n) :
    Subtype.val '' mfgfFocalSet (dhNonconformityIcc n) yObs (k.val + 2) =
      Ioc (paddedOrderStats a b (fun i ↦ (yObs i : ℝ)) k.succ.castSucc)
        (paddedOrderStats a b (fun i ↦ (yObs i : ℝ)) k.succ.succ) := by
  let y' : Fin n → ℝ := fun i ↦ (yObs i : ℝ)
  have hy'_inj : Function.Injective y' := fun i j h ↦ hy_inj (Subtype.ext h)
  have hs_mono : StrictMono (fun i : Fin n ↦ TauCeti.orderStatistic i y') :=
    strictMono_orderStatistic_of_injective hy'_inj
  have hlo_eq : paddedOrderStats a b y' k.succ.castSucc = TauCeti.orderStatistic k y' :=
    paddedOrderStats_succ_castSucc a b y' k
  ext z
  simp only [Set.mem_image, mem_mfgfFocalSet_iff, mfgfCandidateRank_dhNonconformityIcc_eq,
    Subtype.exists, Set.mem_Ioc]
  constructor
  · rintro ⟨w, ⟨_, hwb⟩, hcard, rfl⟩
    change 1 + (Finset.univ.filter fun i : Fin n ↦ y' i < w).card = k.val + 2 at hcard
    have hcardk : (Finset.univ.filter fun i : Fin n ↦ TauCeti.orderStatistic i y' < w).card =
        k.succ.val := by
      rw [← count_lt_eq_count_orderStatistic_lt]; dsimp [Fin.succ]; omega
    have hiff := (card_filter_lt_eq_iff_of_strictMono hs_mono w k.succ).mp hcardk
    refine ⟨?_, ?_⟩
    · rw [hlo_eq]
      exact hiff.1 (Nat.succ_pos _)
    · by_cases hkn : k.val + 1 < n
      · have hidx : k.succ.succ = (⟨k.val + 1, hkn⟩ : Fin n).castSucc.succ := rfl
        rw [hidx, paddedOrderStats_succ_castSucc]
        exact hiff.2 hkn
      · have hlast : k.succ.succ = Fin.last (n + 1) := by
          ext; dsimp; omega
        rw [hlast, paddedOrderStats_last]
        exact hwb
  · rintro ⟨hzlo, hzhi⟩
    have hlo_mem := paddedOrderStats_mem_Icc hab (fun i ↦ (yObs i).2) k.succ.castSucc
    have hhi_mem := paddedOrderStats_mem_Icc hab (fun i ↦ (yObs i).2) k.succ.succ
    refine ⟨z, ⟨hlo_mem.1.trans hzlo.le, hzhi.trans hhi_mem.2⟩, ?_, rfl⟩
    have hiff : (Finset.univ.filter fun i : Fin n ↦ TauCeti.orderStatistic i y' < z).card =
        k.succ.val := by
      rw [card_filter_lt_eq_iff_of_strictMono hs_mono z k.succ]
      refine ⟨fun _ ↦ ?_, fun hkn ↦ ?_⟩
      · rw [hlo_eq] at hzlo
        exact hzlo
      · have hidx : k.succ.succ = (⟨k.val + 1, hkn⟩ : Fin n).castSucc.succ := rfl
        rw [hidx, paddedOrderStats_succ_castSucc] at hzhi
        exact hzhi
    rw [count_lt_eq_count_orderStatistic_lt, hiff]
    dsimp [Fin.succ]
    omega

/-- **Exact bridge from `mfgfUpperRisk` to `dhUpperRisk`** (Eq. (9),
`manuscript_mfgf_risk.tex:207-211`).
When `a < b`, `yObs : Fin n → Icc a b` has pairwise distinct interior entries (`a < yObs i < b`),
and `ℓ ϑ` is convex on `[a, b]`, the general focal-set MFGF upper risk `mfgfUpperRisk` under
`dhNonconformityIcc` coincides identically with `dhUpperRisk`. -/
theorem mfgfUpperRisk_dhNonconformityIcc_eq_dhUpperRisk {n : ℕ} {Θ : Type*} {a b : ℝ}
    (hab : a < b) {yObs : Fin n → Icc a b} (hy_inj : Function.Injective yObs)
    (hy_int : ∀ i : Fin n, (yObs i : ℝ) ∈ Ioo a b)
    {ℓ : Θ → ℝ → ℝ} (ϑ : Θ) (hℓ_conv : ConvexOn ℝ (Icc a b) (ℓ ϑ)) :
    mfgfUpperRisk (dhNonconformityIcc n) (fun θ (y : Icc a b) ↦ ℓ θ (y : ℝ)) yObs ϑ =
      dhUpperRisk a b ℓ (fun i ↦ (yObs i : ℝ)) ϑ := by
  let y' : Fin n → ℝ := fun i ↦ (yObs i : ℝ)
  have hy'_inj : Function.Injective y' := fun i j h ↦ hy_inj (Subtype.ext h)
  have hs_mono : StrictMono (fun i : Fin n ↦ TauCeti.orderStatistic i y') :=
    strictMono_orderStatistic_of_injective hy'_inj
  have hs_int : ∀ i : Fin n, TauCeti.orderStatistic i y' ∈ Ioo a b := fun i ↦ by
    rw [TauCeti.orderStatistic_def]
    exact hy_int (Tuple.sort y' i)
  have hterm : ∀ v : Fin (n + 1),
      sSup ((fun y : Icc a b ↦ ℓ ϑ (y : ℝ)) ''
        mfgfFocalSet (dhNonconformityIcc n) yObs (v.val + 1)) =
        max (ℓ ϑ (paddedOrderStats a b y' v.castSucc)) (ℓ ϑ (paddedOrderStats a b y' v.succ)) := by
    intro v
    have himg_eq :
        ((fun y : Icc a b ↦ ℓ ϑ (y : ℝ)) ''
          mfgfFocalSet (dhNonconformityIcc n) yObs (v.val + 1)) =
          ℓ ϑ '' (Subtype.val '' mfgfFocalSet (dhNonconformityIcc n) yObs (v.val + 1)) := by
      ext r; simp
    rw [himg_eq]
    refine Fin.cases ?_ (fun k ↦ ?_) v
    · simp only [Fin.val_zero, zero_add]
      rw [image_mfgfFocalSet_dhNonconformityIcc_zero hab.le hy_inj]
      have hmem1 := paddedOrderStats_mem_Icc hab.le (fun i ↦ (yObs i).2) (1 : Fin (n + 2))
      exact sSup_image_Icc_eq_max hℓ_conv (left_mem_Icc.mpr hab.le) hmem1 hmem1.1
    · simp only [Fin.val_succ]
      rw [image_mfgfFocalSet_dhNonconformityIcc_succ hab.le hy_inj k]
      have hmem_lo := paddedOrderStats_mem_Icc hab.le (fun i ↦ (yObs i).2) k.succ.castSucc
      have hmem_hi := paddedOrderStats_mem_Icc hab.le (fun i ↦ (yObs i).2) k.succ.succ
      have hlo_eq : paddedOrderStats a b y' k.succ.castSucc = TauCeti.orderStatistic k y' :=
        paddedOrderStats_succ_castSucc a b y' k
      have hlt : paddedOrderStats a b y' k.succ.castSucc <
          paddedOrderStats a b y' k.succ.succ := by
        by_cases hkn : k.val + 1 < n
        · have hidx : k.succ.succ = (⟨k.val + 1, hkn⟩ : Fin n).castSucc.succ := rfl
          rw [hlo_eq, hidx, paddedOrderStats_succ_castSucc]
          exact hs_mono (by simp [Fin.lt_def])
        · have hlast : k.succ.succ = Fin.last (n + 1) := by ext; dsimp; omega
          rw [hlo_eq, hlast, paddedOrderStats_last]
          exact (hs_int k).2
      have hcont := (continuousWithinAt_of_convexOn_Icc hℓ_conv
        (hlo_eq ▸ (hs_int k).1) (hlo_eq ▸ (hs_int k).2)).1
      exact sSup_image_Ioc_eq_max hℓ_conv hmem_lo hmem_hi hlt hcont
  rw [mfgfUpperRisk_def, dhUpperRisk_def, empiricalRisk_def, dhBoundaryExcess_def]
  simp_rw [hterm]
  rw [sum_max_adj_paddedOrderStats hab.le hℓ_conv (fun i ↦ (yObs i).2)]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    congr 1
    rw [mul_inv_cancel_left₀ hn_ne]

/-- **Exact bridge from `mfgfCredalUpperRisk` to `dhUpperRisk`.**
When `a < b`, `yObs : Fin n → Icc a b` has pairwise distinct interior entries (`a < yObs i < b`),
and `ℓ ϑ` is convex, nonnegative, and measurable on `[a, b]`, the credal upper risk
`mfgfCredalUpperRisk` under `dhNonconformityIcc` coincides identically with `dhUpperRisk`. -/
theorem mfgfCredalUpperRisk_dhNonconformityIcc_eq_dhUpperRisk {n : ℕ} {Θ : Type*} {a b : ℝ}
    (hab : a < b) {yObs : Fin n → Icc a b} (hy_inj : Function.Injective yObs)
    (hy_int : ∀ i : Fin n, (yObs i : ℝ) ∈ Ioo a b)
    {ℓ : Θ → ℝ → ℝ} (ϑ : Θ) (hℓ_conv : ConvexOn ℝ (Icc a b) (ℓ ϑ))
    (hℓ_nonneg : ∀ z ∈ Icc a b, 0 ≤ ℓ ϑ z) (hℓ_meas : Measurable (ℓ ϑ)) :
    mfgfCredalUpperRisk (dhNonconformityIcc n) (fun θ (y : Icc a b) ↦ ℓ θ (y : ℝ)) yObs ϑ =
      dhUpperRisk a b ℓ (fun i ↦ (yObs i : ℝ)) ϑ := by
  have hΨ : Measurable (Function.uncurry (dhNonconformityIcc n (a := a) (b := b))) :=
    measurable_subtype_coe.comp measurable_snd
  have hne : ∀ k ∈ Finset.Icc 1 (n + 1),
      (mfgfFocalSet (dhNonconformityIcc n) yObs k).Nonempty := by
    intro k hk
    have hk' := Finset.mem_Icc.mp hk
    rcases eq_or_lt_of_le hk'.1 with rfl | hk_gt
    · have himg : (Subtype.val '' mfgfFocalSet (dhNonconformityIcc n) yObs 1).Nonempty := by
        rw [image_mfgfFocalSet_dhNonconformityIcc_zero hab.le hy_inj]
        exact Set.nonempty_Icc.mpr
          (paddedOrderStats_mem_Icc hab.le (fun i ↦ (yObs i).2) (1 : Fin (n + 2))).1
      obtain ⟨_, y, hy, rfl⟩ := himg
      exact ⟨y, hy⟩
    · let j : Fin n := ⟨k - 2, by omega⟩
      have hj_eq : j.val + 2 = k := by dsimp [j]; omega
      have himg :
          (Subtype.val '' mfgfFocalSet (dhNonconformityIcc n) yObs (j.val + 2)).Nonempty := by
        rw [image_mfgfFocalSet_dhNonconformityIcc_succ hab.le hy_inj j]
        let y' : Fin n → ℝ := fun i ↦ (yObs i : ℝ)
        have hy'_inj : Function.Injective y' := fun i₁ i₂ h ↦ hy_inj (Subtype.ext h)
        have hs_mono : StrictMono (fun i : Fin n ↦ TauCeti.orderStatistic i y') :=
          strictMono_orderStatistic_of_injective hy'_inj
        have hs_int : ∀ i : Fin n, TauCeti.orderStatistic i y' ∈ Ioo a b := fun i ↦ by
          rw [TauCeti.orderStatistic_def]
          exact hy_int (Tuple.sort y' i)
        have hlo_eq : paddedOrderStats a b y' j.succ.castSucc = TauCeti.orderStatistic j y' :=
          paddedOrderStats_succ_castSucc a b y' j
        have hlt : paddedOrderStats a b y' j.succ.castSucc <
            paddedOrderStats a b y' j.succ.succ := by
          by_cases hjn : j.val + 1 < n
          · have hidx : j.succ.succ = (⟨j.val + 1, hjn⟩ : Fin n).castSucc.succ := rfl
            rw [hlo_eq, hidx, paddedOrderStats_succ_castSucc]
            exact hs_mono (by simp [Fin.lt_def])
          · have hlast : j.succ.succ = Fin.last (n + 1) := by ext; dsimp; omega
            rw [hlo_eq, hlast, paddedOrderStats_last]
            exact (hs_int j).2
        exact Set.nonempty_Ioc.mpr hlt
      rw [← hj_eq]
      obtain ⟨_, y, hy, rfl⟩ := himg
      exact ⟨y, hy⟩
  have hbdd : BddAbove (Set.range fun y : Icc a b ↦ ℓ ϑ (y : ℝ)) := by
    obtain ⟨B, hB⟩ := convexOn_bddAbove_Icc hℓ_conv (left_mem_Icc.mpr hab.le)
      (right_mem_Icc.mpr hab.le)
    refine ⟨B, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact hB ⟨(y : ℝ), y.2, rfl⟩
  rw [mfgfCredalUpperRisk_eq_mfgfUpperRisk hΨ yObs hne ϑ
    (hℓ_meas.comp measurable_subtype_coe) (fun y ↦ hℓ_nonneg (y : ℝ) y.2) hbdd]
  exact mfgfUpperRisk_dhNonconformityIcc_eq_dhUpperRisk hab hy_inj hy_int ϑ hℓ_conv

end DempsterHillFocalBridge

section DeterministicDeviationBounds

/-- Nonnegativity of `dhBoundaryExcess a b ℓ y ϑ` when `0 ≤ ℓ ϑ a`. -/
lemma dhBoundaryExcess_nonneg {n : ℕ} {a b : ℝ} {Θ : Type*} {ℓ : Θ → ℝ → ℝ}
    (y : Fin n → ℝ) (ϑ : Θ) (hℓa : 0 ≤ ℓ ϑ a) :
    0 ≤ dhBoundaryExcess a b ℓ y ϑ :=
  hℓa.trans ((le_max_left (ℓ ϑ a) (ℓ ϑ b)).trans (max_endpoints_le_boundaryExcess a b y (ℓ ϑ)))

/-- Upper bound `dhBoundaryExcess a b ℓ y ϑ ≤ boundarySupConst a b ℓ` on `[a, b]`. -/
lemma dhBoundaryExcess_le_boundarySupConst {n : ℕ} {a b : ℝ} (hab : a ≤ b) {Θ : Type*}
    {ℓ : Θ → ℝ → ℝ} (hℓ_nonneg : ∀ (ϑ : Θ) (z : ℝ), z ∈ Icc a b → 0 ≤ ℓ ϑ z)
    (hℓ_bdd_a : BddAbove (Set.range fun ϑ : Θ ↦ ℓ ϑ a))
    (hℓ_bdd_b : BddAbove (Set.range fun ϑ : Θ ↦ ℓ ϑ b))
    {y : Fin n → ℝ} (hy : ∀ i, y i ∈ Icc a b) (ϑ : Θ) :
    dhBoundaryExcess a b ℓ y ϑ ≤ boundarySupConst a b ℓ := by
  have h1 : dhBoundaryExcess a b ℓ y ϑ ≤ ℓ ϑ a + ℓ ϑ b :=
    boundaryExcess_le_add_endpoints (hℓ_nonneg ϑ) hab hy
  have ha : ℓ ϑ a ≤ ⨆ θ : Θ, ℓ θ a := le_ciSup hℓ_bdd_a ϑ
  have hb : ℓ ϑ b ≤ ⨆ θ : Θ, ℓ θ b := le_ciSup hℓ_bdd_b ϑ
  rw [boundarySupConst_def]
  linarith

/-- Nonnegativity of `boundarySupConst a b ℓ` when `[Nonempty Θ]` and `ℓ ϑ a ≥ 0`, `ℓ ϑ b ≥ 0`. -/
lemma boundarySupConst_nonneg {a b : ℝ} (hab : a ≤ b) {Θ : Type*} [Nonempty Θ]
    {ℓ : Θ → ℝ → ℝ} (hℓ_nonneg : ∀ (ϑ : Θ) (z : ℝ), z ∈ Icc a b → 0 ≤ ℓ ϑ z)
    (hℓ_bdd_a : BddAbove (Set.range fun ϑ : Θ ↦ ℓ ϑ a))
    (hℓ_bdd_b : BddAbove (Set.range fun ϑ : Θ ↦ ℓ ϑ b)) :
    0 ≤ boundarySupConst a b ℓ := by
  obtain ⟨ϑ₀⟩ := ‹Nonempty Θ›
  have ha : 0 ≤ ⨆ ϑ : Θ, ℓ ϑ a :=
    (hℓ_nonneg ϑ₀ a (left_mem_Icc.mpr hab)).trans (le_ciSup hℓ_bdd_a ϑ₀)
  have hb : 0 ≤ ⨆ ϑ : Θ, ℓ ϑ b :=
    (hℓ_nonneg ϑ₀ b (right_mem_Icc.mpr hab)).trans (le_ciSup hℓ_bdd_b ϑ₀)
  rw [boundarySupConst_def]
  linarith

/-- First-term deterministic bound (Eq. (11), `manuscript_mfgf_risk.tex:254-256`):
`0 ≤ dhUpperRisk a b ℓ y ϑ - n * empiricalRisk ℓ y ϑ / (n + 1) ≤ boundarySupConst a b ℓ / (n + 1)`.
-/
lemma dhUpperRisk_sub_scaled_empiricalRisk_bounds {n : ℕ} {a b : ℝ} (hab : a ≤ b) {Θ : Type*}
    {ℓ : Θ → ℝ → ℝ} (hℓ_nonneg : ∀ (ϑ : Θ) (z : ℝ), z ∈ Icc a b → 0 ≤ ℓ ϑ z)
    (hℓ_bdd_a : BddAbove (Set.range fun ϑ : Θ ↦ ℓ ϑ a))
    (hℓ_bdd_b : BddAbove (Set.range fun ϑ : Θ ↦ ℓ ϑ b))
    {y : Fin n → ℝ} (hy : ∀ i, y i ∈ Icc a b) (ϑ : Θ) :
    0 ≤ dhUpperRisk a b ℓ y ϑ - (n : ℝ) * empiricalRisk ℓ y ϑ / ((n : ℝ) + 1) ∧
      dhUpperRisk a b ℓ y ϑ - (n : ℝ) * empiricalRisk ℓ y ϑ / ((n : ℝ) + 1) ≤
        boundarySupConst a b ℓ / ((n : ℝ) + 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hdiff : dhUpperRisk a b ℓ y ϑ - (n : ℝ) * empiricalRisk ℓ y ϑ / ((n : ℝ) + 1) =
      dhBoundaryExcess a b ℓ y ϑ / ((n : ℝ) + 1) := by
    rw [dhUpperRisk_def]
    ring
  rw [hdiff]
  refine ⟨div_nonneg (dhBoundaryExcess_nonneg y ϑ (hℓ_nonneg ϑ a (left_mem_Icc.mpr hab)))
      hn_pos.le, ?_⟩
  exact div_le_div_of_nonneg_right
    (dhBoundaryExcess_le_boundarySupConst hab hℓ_nonneg hℓ_bdd_a hℓ_bdd_b hy ϑ) hn_pos.le

/-- Second-term deterministic bound (Eq. (12), `manuscript_mfgf_risk.tex:258-263`):
`0 ≤ empiricalRisk ℓ y ϑ / (n + 1) ≤ boundarySupConst a b ℓ / (n + 1)`. -/
lemma empiricalRisk_div_add_one_bounds {n : ℕ} (hn : 0 < n) {a b : ℝ} (hab : a ≤ b) {Θ : Type*}
    {ℓ : Θ → ℝ → ℝ} (hℓ_conv : ∀ ϑ : Θ, ConvexOn ℝ (Icc a b) (ℓ ϑ))
    (hℓ_nonneg : ∀ (ϑ : Θ) (z : ℝ), z ∈ Icc a b → 0 ≤ ℓ ϑ z)
    (hℓ_bdd_a : BddAbove (Set.range fun ϑ : Θ ↦ ℓ ϑ a))
    (hℓ_bdd_b : BddAbove (Set.range fun ϑ : Θ ↦ ℓ ϑ b))
    {y : Fin n → ℝ} (hy : ∀ i, y i ∈ Icc a b) (ϑ : Θ) :
    0 ≤ empiricalRisk ℓ y ϑ / ((n : ℝ) + 1) ∧
      empiricalRisk ℓ y ϑ / ((n : ℝ) + 1) ≤ boundarySupConst a b ℓ / ((n : ℝ) + 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hemp_nonneg : 0 ≤ empiricalRisk ℓ y ϑ := by
    rw [empiricalRisk_def]
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ ↦ hℓ_nonneg ϑ (y i) (hy i))
  have hemp_le : empiricalRisk ℓ y ϑ ≤ boundarySupConst a b ℓ := by
    calc empiricalRisk ℓ y ϑ
        ≤ max (ℓ ϑ a) (ℓ ϑ b) := empiricalMean_le_max_endpoints hn (hℓ_conv ϑ) hy
      _ ≤ dhBoundaryExcess a b ℓ y ϑ := max_endpoints_le_boundaryExcess a b y (ℓ ϑ)
      _ ≤ boundarySupConst a b ℓ :=
          dhBoundaryExcess_le_boundarySupConst hab hℓ_nonneg hℓ_bdd_a hℓ_bdd_b hy ϑ
  exact ⟨div_nonneg hemp_nonneg hn_pos.le, div_le_div_of_nonneg_right hemp_le hn_pos.le⟩

/-- **Deterministic three-term deviation bound (Section 3.1).**
For any sample `y : Fin n → ℝ` in `[a, b]` (`0 < n`),
`|\risk_\mu(\vartheta) - \risk(\vartheta)| \le 2 M / (n + 1)` plus
`|\risk_n(\vartheta) - \risk(\vartheta)|`. -/
theorem abs_dhUpperRisk_sub_trueRisk_le {n : ℕ} (hn : 0 < n) {a b : ℝ} (hab : a ≤ b)
    {Θ : Type*} (P : Measure ℝ) {ℓ : Θ → ℝ → ℝ}
    (hℓ_conv : ∀ ϑ : Θ, ConvexOn ℝ (Icc a b) (ℓ ϑ))
    (hℓ_nonneg : ∀ (ϑ : Θ) (z : ℝ), z ∈ Icc a b → 0 ≤ ℓ ϑ z)
    (hℓ_bdd_a : BddAbove (Set.range fun ϑ : Θ ↦ ℓ ϑ a))
    (hℓ_bdd_b : BddAbove (Set.range fun ϑ : Θ ↦ ℓ ϑ b))
    {y : Fin n → ℝ} (hy : ∀ i, y i ∈ Icc a b) (ϑ : Θ) :
    |dhUpperRisk a b ℓ y ϑ - trueRisk P ℓ ϑ| ≤
      2 * boundarySupConst a b ℓ / ((n : ℝ) + 1) + |empiricalRisk ℓ y ϑ - trueRisk P ℓ ϑ| := by
  have h1 := dhUpperRisk_sub_scaled_empiricalRisk_bounds hab hℓ_nonneg hℓ_bdd_a hℓ_bdd_b hy ϑ
  have h2 := empiricalRisk_div_add_one_bounds hn hab hℓ_conv hℓ_nonneg hℓ_bdd_a hℓ_bdd_b hy ϑ
  have hsplit : dhUpperRisk a b ℓ y ϑ - trueRisk P ℓ ϑ =
      (dhUpperRisk a b ℓ y ϑ - (n : ℝ) * empiricalRisk ℓ y ϑ / ((n : ℝ) + 1)) -
        empiricalRisk ℓ y ϑ / ((n : ℝ) + 1) +
        (empiricalRisk ℓ y ϑ - trueRisk P ℓ ϑ) := by
    have hn_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  have habs1 : |dhUpperRisk a b ℓ y ϑ - (n : ℝ) * empiricalRisk ℓ y ϑ / ((n : ℝ) + 1)| ≤
      boundarySupConst a b ℓ / ((n : ℝ) + 1) := by
    rw [abs_of_nonneg h1.1]; exact h1.2
  have habs2 : |empiricalRisk ℓ y ϑ / ((n : ℝ) + 1)| ≤
      boundarySupConst a b ℓ / ((n : ℝ) + 1) := by
    rw [abs_of_nonneg h2.1]; exact h2.2
  calc |dhUpperRisk a b ℓ y ϑ - trueRisk P ℓ ϑ|
      = |(dhUpperRisk a b ℓ y ϑ - (n : ℝ) * empiricalRisk ℓ y ϑ / ((n : ℝ) + 1)) -
          empiricalRisk ℓ y ϑ / ((n : ℝ) + 1) +
          (empiricalRisk ℓ y ϑ - trueRisk P ℓ ϑ)| := by rw [hsplit]
    _ ≤ |(dhUpperRisk a b ℓ y ϑ - (n : ℝ) * empiricalRisk ℓ y ϑ / ((n : ℝ) + 1)) -
          empiricalRisk ℓ y ϑ / ((n : ℝ) + 1)| +
          |empiricalRisk ℓ y ϑ - trueRisk P ℓ ϑ| := abs_add_le _ _
    _ ≤ |dhUpperRisk a b ℓ y ϑ - (n : ℝ) * empiricalRisk ℓ y ϑ / ((n : ℝ) + 1)| +
          |empiricalRisk ℓ y ϑ / ((n : ℝ) + 1)| +
          |empiricalRisk ℓ y ϑ - trueRisk P ℓ ϑ| := by
        linarith [abs_sub (dhUpperRisk a b ℓ y ϑ - (n : ℝ) * empiricalRisk ℓ y ϑ / ((n : ℝ) + 1))
          (empiricalRisk ℓ y ϑ / ((n : ℝ) + 1))]
    _ ≤ boundarySupConst a b ℓ / ((n : ℝ) + 1) + boundarySupConst a b ℓ / ((n : ℝ) + 1) +
          |empiricalRisk ℓ y ϑ - trueRisk P ℓ ϑ| := by linarith
    _ = 2 * boundarySupConst a b ℓ / ((n : ℝ) + 1) +
          |empiricalRisk ℓ y ϑ - trueRisk P ℓ ϑ| := by ring

end DeterministicDeviationBounds

end Papers.arxiv_2405_10458
