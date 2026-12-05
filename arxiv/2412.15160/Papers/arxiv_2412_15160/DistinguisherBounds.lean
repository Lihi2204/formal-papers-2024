module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Couvreur, Rakhi Pratihar, Nihan
   Tanısalı, Ilaria Zappatore, "On the structure of the Schur squares of Twisted Generalized
   Reed-Solomon codes and application to cryptanalysis", arXiv:2412.15160 (v2),
   https://arxiv.org/abs/2412.15160v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_15160.DistinguisherPoly
public import Papers.arxiv_2412_15160.DistinguisherSchur

/-!
# Distinguisher Parameter Ranges for General and Single-Twist Quasi-GRS Codes

Formalization of the repaired general distinguisher range (`thm_distinguisher_range_repaired`)
and the single-twist (`ℓ = 1`) bounds and range (`lem_one_twist_sq_bound`,
`thm_one_twist_distinguisher_range`) from Sections 4.1–4.2 of `arXiv:2412.15160v2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_15160

open TauCeti CodingTheory Polynomial

/-! ### General distinguisher range theorem -/

section DistinguisherRange

private theorem eq_map_degreeLT_comap_grsFullEvalLinearMap {F ι : Type*} [Field F] [Fintype ι]
    {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ) (C : LinearCode F ι) :
    let P := C.comap (grsFullEvalLinearMap α v) ⊓ Polynomial.degreeLT F (Fintype.card ι)
    P ≤ Polynomial.degreeLT F (Fintype.card ι) ∧ P.map (grsFullEvalLinearMap α v) = C := by
  let P := C.comap (grsFullEvalLinearMap α v) ⊓ Polynomial.degreeLT F (Fintype.card ι)
  refine ⟨inf_le_right, le_antisymm (Submodule.map_le_iff_le_comap.mpr inf_le_left) ?_⟩
  intro x hxC
  have hxtop : x ∈ grsCode α v (Fintype.card ι) := by
    rw [grsCode_eq_top_of_card_le hα v le_rfl]
    trivial
  obtain ⟨f, hfdeg, hfx⟩ := mem_grsCode.mp hxtop
  have hfev : grsFullEvalLinearMap α v f = x := by
    ext i
    rw [grsFullEvalLinearMap_apply]
    exact hfx i
  exact Submodule.mem_map.mpr ⟨f, ⟨by simpa [hfev] using hxC, hfdeg⟩, hfev⟩

private theorem two_mul_choose_two_succ (ℓ : ℕ) :
    2 * (ℓ + 1).choose 2 = ℓ * (ℓ + 1) := by
  rw [Nat.choose_two_right, Nat.add_sub_cancel]
  have hdvd : 2 ∣ (ℓ + 1) * ℓ := by
    rcases Nat.even_or_odd ℓ with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨(m + m + 1) * m, by ring⟩
    · exact ⟨(m + 1) * (2 * m + 1), by ring⟩
  rw [mul_comm (ℓ + 1) ℓ] at hdvd ⊢
  omega

private theorem two_dvd_mul_pred (ℓ : ℕ) : 2 ∣ ℓ * (ℓ - 1) := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · simp
  · rcases Nat.even_or_odd ℓ with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m * (m + m - 1), by ring⟩
    · refine ⟨(2 * m + 1) * m, ?_⟩
      rw [Nat.add_sub_cancel]
      ring

private theorem natCast_mul_pred_int (m : ℕ) :
    ((m * (m - 1) : ℕ) : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
  cases m <;> simp

private theorem two_mul_div_two_mul_pred_int (m : ℕ) :
    ((m * (m - 1) / 2 : ℕ) : ℤ) * 2 = (m : ℤ) * ((m : ℤ) - 1) := by
  rw [← natCast_mul_pred_int m]
  exact_mod_cast Nat.div_mul_cancel (two_dvd_mul_pred m)

private theorem div_two_mul_pred_le {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : ℓ ≤ k) :
    ℓ * (ℓ - 1) / 2 ≤ (ℓ + 2) * k - 1 := by
  have h1 : 1 ≤ (ℓ + 2) * k := by nlinarith
  have hdiv : ((ℓ * (ℓ - 1) / 2 : ℕ) : ℤ) * 2 = (ℓ : ℤ) * ((ℓ : ℤ) - 1) :=
    two_mul_div_two_mul_pred_int ℓ
  have h2 : (ℓ : ℤ) * ((ℓ : ℤ) - 1) ≤ 2 * (((ℓ + 2) * k - 1 : ℕ) : ℤ) := by
    zify [h1]
    nlinarith [show (ℓ : ℤ) ≤ (k : ℤ) from by exact_mod_cast hℓ,
      show (1 : ℤ) ≤ (k : ℤ) from by exact_mod_cast hk]
  omega

private theorem bound1_mono_twist {k ℓ' ℓ : ℕ} (hk : 1 ≤ k) (hℓ' : ℓ' ≤ ℓ) (hℓk : ℓ ≤ k) :
    (ℓ' + 2) * k - 1 - ℓ' * (ℓ' - 1) / 2 ≤
      (ℓ + 2) * k - 1 - ℓ * (ℓ - 1) / 2 := by
  set q := ℓ * (ℓ - 1) / 2
  set q' := ℓ' * (ℓ' - 1) / 2
  have h1 : 1 ≤ (ℓ + 2) * k := by nlinarith
  have h1' : 1 ≤ (ℓ' + 2) * k := by nlinarith
  have hdiv : q ≤ (ℓ + 2) * k - 1 := div_two_mul_pred_le hk hℓk
  have hdiv' : q' ≤ (ℓ' + 2) * k - 1 := div_two_mul_pred_le hk (hℓ'.trans hℓk)
  have hq : (q : ℤ) * 2 = (ℓ : ℤ) * ((ℓ : ℤ) - 1) := two_mul_div_two_mul_pred_int ℓ
  have hq' : (q' : ℤ) * 2 = (ℓ' : ℤ) * ((ℓ' : ℤ) - 1) := two_mul_div_two_mul_pred_int ℓ'
  have hdiff : (0 : ℤ) ≤
      ((ℓ : ℤ) - (ℓ' : ℤ)) * (2 * (k : ℤ) - (ℓ : ℤ) - (ℓ' : ℤ) + 1) :=
    mul_nonneg (by omega) (by omega)
  have hz : 2 * (((ℓ' + 2) * k - 1 - q' : ℕ) : ℤ) ≤
      2 * (((ℓ + 2) * k - 1 - q : ℕ) : ℤ) := by
    zify [h1, h1', hdiv, hdiv']
    linarith
  omega

private theorem card_compl_finset {ι : Type*} [Fintype ι] (I : Finset ι)
    [Fintype ({x : ι | x ∉ I} : Set ι)] :
    Fintype.card ({x : ι | x ∉ I} : Set ι) = Fintype.card ι - I.card := by
  classical
  convert Fintype.card_compl_set (I : Set ι)
  exact (Fintype.card_coe I).symm

private theorem distinguisher_bound_arith (n k ℓ : ℕ) (hk : 2 * (ℓ + 2) ≤ k)
    (hnk : 3 * ℓ ^ 2 + 13 * ℓ + 8 ≤ 2 * (n - k)) :
    (ℓ + 2) * (2 * (ℓ + 2)) - 1 - ℓ * (ℓ - 1) / 2 <
      min (n - (k - 2 * (ℓ + 2))) ((2 * (ℓ + 2) + 1).choose 2) := by
  set q := ℓ * (ℓ - 1) / 2
  set c := (2 * (ℓ + 2) + 1).choose 2
  have hk_le : k ≤ n := by
    have h8 : 8 ≤ 3 * ℓ ^ 2 + 13 * ℓ + 8 := by omega
    omega
  have h1 : 1 ≤ (ℓ + 2) * (2 * (ℓ + 2)) := by nlinarith
  have hdiv : q ≤ (ℓ + 2) * (2 * (ℓ + 2)) - 1 :=
    div_two_mul_pred_le (by omega : 1 ≤ 2 * (ℓ + 2)) (by omega : ℓ ≤ 2 * (ℓ + 2))
  have hq : (q : ℤ) * 2 = (ℓ : ℤ) * ((ℓ : ℤ) - 1) := two_mul_div_two_mul_pred_int ℓ
  have hc : (2 : ℤ) * (c : ℤ) = (2 * (ℓ : ℤ) + 4) * (2 * (ℓ : ℤ) + 5) := by
    have hz : ((2 * c : ℕ) : ℤ) = ((2 * (ℓ + 2) * (2 * (ℓ + 2) + 1) : ℕ) : ℤ) := by
      exact_mod_cast two_mul_choose_two_succ (2 * (ℓ + 2))
    push_cast at hz
    linarith
  have hlt1 : (ℓ + 2) * (2 * (ℓ + 2)) - 1 - q < n - (k - 2 * (ℓ + 2)) := by
    have hnk_z : 3 * (ℓ : ℤ) * (ℓ : ℤ) + 13 * (ℓ : ℤ) + 8 ≤ 2 * ((n : ℤ) - (k : ℤ)) := by
      zify [hk_le] at hnk
      nlinarith [show (ℓ : ℤ) ^ 2 = (ℓ : ℤ) * (ℓ : ℤ) from sq _]
    have hsub_le : k - 2 * (ℓ + 2) ≤ n := by omega
    have hz : 2 * (((ℓ + 2) * (2 * (ℓ + 2)) - 1 - q : ℕ) : ℤ) <
        2 * ((n - (k - 2 * (ℓ + 2)) : ℕ) : ℤ) := by
      zify [h1, hdiv, hk, hsub_le]
      nlinarith
    omega
  have hlt2 : (ℓ + 2) * (2 * (ℓ + 2)) - 1 - q < c := by
    have hz : 2 * (((ℓ + 2) * (2 * (ℓ + 2)) - 1 - q : ℕ) : ℤ) < 2 * (c : ℤ) := by
      zify [h1, hdiv]
      nlinarith [show (0 : ℤ) ≤ (ℓ : ℤ) from Int.natCast_nonneg ℓ]
    omega
  exact lt_min hlt1 hlt2

/-- **Distinguisher Range Theorem (repaired)**: let `C` be an `ℓ`-quasi-GRS code (`α` injective)
with `2 * (ℓ + 2) ≤ k` and `3 * ℓ ^ 2 + 13 * ℓ + 8 ≤ 2 * (Fintype.card ι - k)`. For any
`I : Finset ι` of size `I.card = k - 2 * (ℓ + 2)` such that
`Module.finrank F (shorten C {x | x ∉ I}) = k - I.card`, the Schur square of
`shorten C {x | x ∉ I}` has strictly smaller dimension than
`min (Fintype.card ι - I.card) ((k - I.card + 1).choose 2)`. -/
theorem thm_distinguisher_range_repaired {F ι : Type*} [Field F] [Fintype ι]
    {α : ι → F} (hα : Function.Injective α) {v : ι → Fˣ} {k ℓ : ℕ} {C : LinearCode F ι}
    (hC : IsQuasiGRS α v k ℓ C) (hk : 2 * (ℓ + 2) ≤ k)
    (hnk : 3 * ℓ ^ 2 + 13 * ℓ + 8 ≤ 2 * (Fintype.card ι - k)) {I : Finset ι}
    (hIcard : I.card = k - 2 * (ℓ + 2))
    (hdim : Module.finrank F (shorten C {x | x ∉ I}) = k - I.card) :
    Module.finrank F (schurSquare (shorten C {x | x ∉ I})) <
      min (Fintype.card ι - I.card) ((k - I.card + 1).choose 2) := by
  classical
  have hk_le : k ≤ Fintype.card ι := by
    have h8 : 8 ≤ 3 * ℓ ^ 2 + 13 * ℓ + 8 := by omega
    omega
  have hI : I.card ≤ k - ℓ := by omega
  let s : Set ι := {x | x ∉ I}
  let α' : s → F := fun j ↦ α j.1
  let v' : s → Fˣ := shortenGRSMultiplier hα v I
  have hα' : Function.Injective α' := fun a b hab ↦ Subtype.ext (hα hab)
  obtain ⟨ℓ', hℓ'le, hC_I⟩ := prop_shorten_qGRS hα hk_le hC hI hdim
  obtain ⟨hP'deg, hP'eq⟩ := eq_map_degreeLT_comap_grsFullEvalLinearMap hα' v' (shorten C s)
  have hcard_s : Fintype.card s = Fintype.card ι - I.card := card_compl_finset I
  have hk'1 : 1 ≤ k - I.card := by omega
  have hk' : k - I.card ≤ Fintype.card s := by omega
  rw [← hP'eq] at hC_I
  have hsq := prop_dim_sq_qGRS hα' v' hk'1 hk' hP'deg hC_I
  rw [hP'eq] at hsq
  have hb1_le : Module.finrank F (schurSquare (shorten C s)) ≤
      (ℓ + 2) * (k - I.card) - 1 - ℓ * (ℓ - 1) / 2 :=
    (hsq.trans (min_le_left _ _)).trans (bound1_mono_twist hk'1 hℓ'le (by omega))
  have hk_sub : k - I.card = 2 * (ℓ + 2) := by omega
  have harith := distinguisher_bound_arith (Fintype.card ι) k ℓ hk hnk
  have hsub_eq : Fintype.card ι - I.card = Fintype.card ι - (k - 2 * (ℓ + 2)) := by
    rw [hIcard]
  rw [← hsub_eq, ← hk_sub] at harith
  exact hb1_le.trans_lt harith

/-- Sharpness check for the `3 * ℓ ^ 2 + 13 * ℓ + 8` repair: at `ℓ = 1`, `k = 6`, `n = 14`,
the un-repaired paper condition `3 * ℓ ^ 2 + 5 * ℓ + 8 ≤ 2 * (n - k)` holds (`16 ≤ 16`), yet
no `a < 6` satisfies
`(ℓ + 2) * (k - a) - 1 - ℓ * (ℓ - 1) / 2 < min (n - a) ((k - a + 1).choose 2)`. -/
theorem paper_distinguisher_range_typo_counterexample :
    3 * 1 ^ 2 + 5 * 1 + 8 ≤ 2 * (14 - 6) ∧
      ∀ a < 6,
        min (14 - a) ((6 - a + 1).choose 2) ≤ (1 + 2) * (6 - a) - 1 - 1 * (1 - 1) / 2 := by
  refine ⟨by decide, fun a ha ↦ ?_⟩
  interval_cases a <;> decide

end DistinguisherRange

/-! ### Section 4.2: The single-twist case `ℓ = 1` -/

section OneTwist

private theorem lem_one_twist_sq_bound_min {F ι : Type*} [Field F] [Fintype ι]
    {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : k ≤ Fintype.card ι) (h : Fin k) (t : ℕ) (ht1 : 1 ≤ t) (htn : t ≤ Fintype.card ι - k)
    (η : F) {I : Finset ι} (hIk : I.card < k)
    (hdim : Module.finrank F (shorten (tgrsCode α v (![h]) (![t]) (![η])) {x | x ∉ I}) =
      k - I.card) :
    Module.finrank F (schurSquare (tgrsCode α v (![h]) (![t]) (![η]))) ≤
        min (3 * k - 1) (2 * k + t) ∧
      Module.finrank F (schurSquare (shorten (tgrsCode α v (![h]) (![t]) (![η])) {x | x ∉ I})) ≤
        min (3 * (k - I.card) - 1) (2 * (k - I.card) + t) := by
  have hsup : Finset.univ.sup (![t] : Fin 1 → ℕ) = t := by
    rw [Finset.univ_unique]
    simp
  have ht_all :
      ∀ r : Fin 1, 1 ≤ (![t] : Fin 1 → ℕ) r ∧ (![t] : Fin 1 → ℕ) r ≤ Fintype.card ι - k :=
    fun r ↦ by fin_cases r; exact ⟨ht1, htn⟩
  have hℓk : Fintype.card (Fin 1) ≤ k := by
    rw [Fintype.card_fin]
    exact hk1
  have hC_bound :
      Module.finrank F (schurSquare (tgrsCode α v (![h]) (![t]) (![η]))) ≤
        min (3 * k - 1) (2 * k + t) := by
    let C := tgrsCode α v (![h]) (![t]) (![η])
    have hdim0 :
        Module.finrank F (shorten C {x | x ∉ (∅ : Finset ι)}) = k - (∅ : Finset ι).card := by
      rw [finrank_shorten_empty, Finset.card_empty, Nat.sub_zero]
      exact finrank_tgrsCode hα v hk (fun r ↦ (ht_all r).1) (fun r ↦ (ht_all r).2) _
    have hcor0 := cor_sq_TGRS_repaired hα v hk1 hk hℓk (![h]) ht_all (![η])
      (I := ∅) (by simp) (by rw [Finset.card_empty]; omega) hdim0
    rw [finrank_schurSquare_shorten_empty, Fintype.card_fin, Finset.card_empty, hsup] at hcor0
    simp only [Nat.sub_zero, mul_zero] at hcor0
    have hmin : min ((1 + 2) * k - 1 - 1 * (1 - 1) / 2)
        (min (2 * k + t - 1 + 1 * (1 + 1) / 2) (2 * (k + t) - 1)) ≤
        min (3 * k - 1) (2 * k + t) := by
      apply min_le_min (by omega)
      exact (min_le_left _ _).trans (by omega)
    exact hcor0.trans hmin
  have hI_bound :
      Module.finrank F (schurSquare (shorten (tgrsCode α v (![h]) (![t]) (![η])) {x | x ∉ I})) ≤
        min (3 * (k - I.card) - 1) (2 * (k - I.card) + t) := by
    have hcorI := cor_sq_TGRS_repaired hα v hk1 hk hℓk (![h]) ht_all (![η])
      (I := I) (by rw [Fintype.card_fin]; omega) hIk hdim
    rw [Fintype.card_fin, hsup] at hcorI
    have hmin : min ((1 + 2) * (k - I.card) - 1 - 1 * (1 - 1) / 2)
        (min (2 * k + t - 1 - 2 * I.card + 1 * (1 + 1) / 2) (2 * (k + t - I.card) - 1)) ≤
        min (3 * (k - I.card) - 1) (2 * (k - I.card) + t) := by
      apply min_le_min (by omega)
      exact (min_le_left _ _).trans (by omega)
    exact hcorI.trans hmin
  exact ⟨hC_bound, hI_bound⟩

/-- **Lemma `3k bound` / `2k+t bound`**: for a `1`-TGRS code
`C = tgrsCode α v (![h]) (![t]) (![η])` with `1 ≤ k ≤ Fintype.card ι`,
`1 ≤ t ≤ Fintype.card ι - k`, and a shortening set `I : Finset ι` with `I.card < k` and
`dim C_I = k - I.card`, both `dim (C²)` and `dim (C_I²)` satisfy the piecewise `3k - 1` / `2k + t`
upper bounds. -/
theorem lem_one_twist_sq_bound {F ι : Type*} [Field F] [Fintype ι]
    {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : k ≤ Fintype.card ι) (h : Fin k) (t : ℕ) (ht1 : 1 ≤ t) (htn : t ≤ Fintype.card ι - k)
    (η : F) {I : Finset ι} (hIk : I.card < k)
    (hdim : Module.finrank F (shorten (tgrsCode α v (![h]) (![t]) (![η])) {x | x ∉ I}) =
      k - I.card) :
    Module.finrank F (schurSquare (tgrsCode α v (![h]) (![t]) (![η]))) ≤
        (if t ≥ k then 3 * k - 1 else 2 * k + t) ∧
      Module.finrank F (schurSquare (shorten (tgrsCode α v (![h]) (![t]) (![η])) {x | x ∉ I})) ≤
        (if t ≥ k - I.card then 3 * (k - I.card) - 1 else 2 * (k - I.card) + t) := by
  obtain ⟨hC, hI⟩ := lem_one_twist_sq_bound_min hα v hk1 hk h t ht1 htn η hIk hdim
  refine ⟨?_, ?_⟩
  · split_ifs with htk
    · exact hC.trans (min_le_left _ _)
    · exact hC.trans (min_le_right _ _)
  · split_ifs with htk
    · exact hI.trans (min_le_left _ _)
    · exact hI.trans (min_le_right _ _)

/-- Sharper `1`-quasi-GRS distinguisher interval `(3k - n)/2 ≤ |I| ≤ k - 5`: whenever
`5 ≤ k`, `3 * k ≤ Fintype.card ι + 2 * I.card`, `I.card ≤ k - 5`, and
`Module.finrank F (shorten C {x | x ∉ I}) = k - I.card`, the shortened code is distinguishable
from random by its Schur-square dimension. -/
theorem thm_one_twist_distinguisher_interval {F ι : Type*} [Field F] [Fintype ι]
    {α : ι → F} (hα : Function.Injective α) {v : ι → Fˣ} {k : ℕ} {C : LinearCode F ι}
    (hC : IsQuasiGRS α v k 1 C) (hk5 : 5 ≤ k) {I : Finset ι}
    (hIlow : 3 * k ≤ Fintype.card ι + 2 * I.card) (hIhigh : I.card ≤ k - 5)
    (hdim : Module.finrank F (shorten C {x | x ∉ I}) = k - I.card) :
    Module.finrank F (schurSquare (shorten C {x | x ∉ I})) <
      min (Fintype.card ι - I.card) ((k - I.card + 1).choose 2) := by
  classical
  have hk_le : k ≤ Fintype.card ι := by omega
  have hI : I.card ≤ k - 1 := by omega
  let s : Set ι := {x | x ∉ I}
  let α' : s → F := fun j ↦ α j.1
  let v' : s → Fˣ := shortenGRSMultiplier hα v I
  have hα' : Function.Injective α' := fun a b hab ↦ Subtype.ext (hα hab)
  obtain ⟨ℓ', hℓ'le, hC_I⟩ := prop_shorten_qGRS hα hk_le hC hI hdim
  obtain ⟨hP'deg, hP'eq⟩ := eq_map_degreeLT_comap_grsFullEvalLinearMap hα' v' (shorten C s)
  have hcard_s : Fintype.card s = Fintype.card ι - I.card := card_compl_finset I
  have hk'1 : 1 ≤ k - I.card := by omega
  have hk' : k - I.card ≤ Fintype.card s := by omega
  rw [← hP'eq] at hC_I
  have hsq := prop_dim_sq_qGRS hα' v' hk'1 hk' hP'deg hC_I
  rw [hP'eq] at hsq
  have h3k' : Module.finrank F (schurSquare (shorten C s)) ≤ 3 * (k - I.card) - 1 := by
    have hb1 := hsq.trans (min_le_left _ _)
    have hmono := bound1_mono_twist hk'1 hℓ'le (by omega)
    exact hb1.trans (by omega)
  have hlt1 : 3 * (k - I.card) - 1 < Fintype.card ι - I.card := by omega
  have hlt2 : 3 * (k - I.card) - 1 < (k - I.card + 1).choose 2 := by
    have hch : 2 * (k - I.card + 1).choose 2 = (k - I.card + 1) * (k - I.card) := by
      have h := two_mul_choose_two_succ (k - I.card)
      rwa [mul_comm (k - I.card) (k - I.card + 1)] at h
    have hk'5 : 5 ≤ k - I.card := by omega
    zify [hk'5, show 1 ≤ 3 * (k - I.card) by omega] at hch ⊢
    nlinarith
  exact lt_min (h3k'.trans_lt hlt1) (h3k'.trans_lt hlt2)

/-- **Single-twist distinguisher range (`Section 4.2`)**: a `1`-quasi-GRS code of dimension
`k ≥ 5` with `10 ≤ Fintype.card ι - k` is distinguishable from random upon shortening at any
`I : Finset ι` of size `I.card = k - 5` satisfying `dim C_I = 5`. -/
theorem thm_one_twist_distinguisher_range {F ι : Type*} [Field F] [Fintype ι]
    {α : ι → F} (hα : Function.Injective α) {v : ι → Fˣ} {k : ℕ} {C : LinearCode F ι}
    (hC : IsQuasiGRS α v k 1 C) (hk5 : 5 ≤ k) (hnk : 10 ≤ Fintype.card ι - k)
    {I : Finset ι} (hIcard : I.card = k - 5)
    (hdim : Module.finrank F (shorten C {x | x ∉ I}) = 5) :
    Module.finrank F (schurSquare (shorten C {x | x ∉ I})) <
      min (Fintype.card ι - I.card) ((5 + 1).choose 2) := by
  have hsub : k - I.card = 5 := by omega
  have hdim' : Module.finrank F (shorten C {x | x ∉ I}) = k - I.card := by omega
  have hres := thm_one_twist_distinguisher_interval hα hC hk5 (by omega) (by omega) hdim'
  rwa [hsub] at hres

end OneTwist


end Papers.arxiv_2412_15160
