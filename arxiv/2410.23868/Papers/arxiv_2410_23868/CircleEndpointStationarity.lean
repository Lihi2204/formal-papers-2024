module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sylwia Antoniuk and Christian Reiher,
"Sets and partitions minimising small differences", arXiv:2410.23868 (v1),
https://arxiv.org/abs/2410.23868. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See Papers/arxiv_2410_23868/README.md.
-/

public import Papers.arxiv_2410_23868.CircleVariationalClaims

/-!
# First-Order Boundary Stationarity at Minimizer Endpoints (Claim 3.3)

Proves Claim 3.3 (`\label{claim:1}` and `\label{eq:1959}`) of Antoniuk and Reiher: at a
minimizer $p_\star = (a_0, \dots, a_{2n-1}, L) \in \Delta_n$ of the excess functional
$\eta(A^p)$ with strict interior separation $0 < a_0 < a_1 < \dots < a_{2n-1} < L$,
the symmetric unit-arc density satisfies
$$g_{A^{p_\star}}(\pi_L(a_j)) = 1 + \frac{2\xi - 1}{W(\xi)} \qquad (j < 2n),$$
where $\xi = \lambda(A^{p_\star}) / L$.

## Main declarations

* `claim1_symmUnitDensity_endpoint`: first-order boundary stationarity at all $2n$ endpoints
  (Claim 3.3, `\label{claim:1}`).

## Source correspondence

Formalizes Claim 3.3 (`\label{claim:1}`, `\label{eq:1959}`) in
`main.tex` (lines 1061–1154).
-/

@[expose] public section

namespace Papers.arxiv_2410_23868

open MeasureTheory MeasureTheory.Measure Set AddCircle Function
open scoped ENNReal NNReal Pointwise symmDiff

section BoundaryStationarity

private lemma volume_singleton_circle_zero {L : ℝ} [Fact (0 < L)] (x : AddCircle L) :
    volume ({x} : Set (AddCircle L)) = 0 := by
  have hpos : 0 < L := Fact.out
  rw [← Metric.closedBall_zero, AddCircle.volume_closedBall, mul_zero,
    min_eq_right hpos.le, ENNReal.ofReal_zero]

private lemma measureReal_coe_image_Ico {L : ℝ} [Fact (0 < L)] {u v : ℝ}
    (huv : u ≤ v) (huvL : v - u ≤ L) :
    volume.real (((↑) : ℝ → AddCircle L) '' Set.Ico u v) = v - u := by
  let π : ℝ → AddCircle L := (↑)
  let I_ico := π '' Set.Ico u v
  let I_ioc := π '' Set.Ioc u v
  have hI_ioc_meas : MeasurableSet I_ioc :=
    IsCircleInterval.measurableSet ⟨Set.Ioc u v, Set.ordConnected_Ioc, rfl⟩
  have hdiff1 : I_ico \ I_ioc ⊆ {π u} := by
    rintro _ ⟨⟨t, ⟨hut, htv⟩, rfl⟩, hnot⟩
    rcases eq_or_lt_of_le hut with rfl | hut'
    · exact mem_singleton _
    · exact (hnot ⟨t, ⟨hut', htv.le⟩, rfl⟩).elim
  have hdiff2 : I_ioc \ I_ico ⊆ {π v} := by
    rintro _ ⟨⟨t, ⟨hut, htv⟩, rfl⟩, hnot⟩
    rcases eq_or_lt_of_le htv with rfl | htv'
    · exact mem_singleton _
    · exact (hnot ⟨t, ⟨hut.le, htv'⟩, rfl⟩).elim
  have hae : I_ico =ᵐ[volume] I_ioc :=
    ae_eq_set.mpr ⟨measure_mono_null hdiff1 (volume_singleton_circle_zero _),
      measure_mono_null hdiff2 (volume_singleton_circle_zero _)⟩
  have hpre : (π ⁻¹' I_ioc) ∩ Set.Ioc u (u + L) = Set.Ioc u v := by
    ext t
    simp only [I_ioc, mem_inter_iff, mem_preimage, mem_image, mem_Ioc]
    constructor
    · rintro ⟨⟨s, ⟨hus, hsv⟩, hst⟩, hut, htL⟩
      have hst_eq : s = t :=
        (AddCircle.coe_eq_coe_iff_of_mem_Ioc ⟨hus, by linarith⟩ ⟨hut, htL⟩).mp hst
      exact hst_eq ▸ ⟨hus, hsv⟩
    · rintro ⟨hut, htv⟩
      exact ⟨⟨t, ⟨hut, htv⟩, rfl⟩, hut, by linarith⟩
  rw [measureReal_congr hae, measureReal_def,
    AddCircle.add_projection_respects_measure L u hI_ioc_meas,
    hpre, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr huv)]

private lemma nonpos_of_mul_le_sq {d C δ₀ : ℝ} (hC : 0 ≤ C) (hδ₀ : 0 < δ₀)
    (hbound : ∀ δ, 0 < δ → δ < δ₀ → δ * d ≤ C * δ ^ 2) : d ≤ 0 := by
  by_contra hpos
  push Not at hpos
  let δ := min (δ₀ / 2) (d / (2 * (C + 1)))
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀) (div_pos hpos (by linarith))
  have hδ_lt : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀)
  have h1 : δ * d ≤ C * δ ^ 2 := hbound δ hδ_pos hδ_lt
  have h2 : δ * (2 * (C + 1)) ≤ d := (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
  nlinarith [mul_pos hδ_pos hpos]

private lemma linear_bound_of_excess_le {L : ℝ} [Fact (0 < L)] (hL : 1 ≤ L)
    {A A' : Set (AddCircle L)} {σ δ : ℝ} (hσ : σ ^ 2 = 1) (_hδ : 0 ≤ δ)
    (hvol : volume.real A' - volume.real A = σ * δ)
    (hex : smallDiffExcess L A ≤ smallDiffExcess L A') :
    σ * δ * (1 + (2 * (volume.real A / L) - 1) / smallDiffWeight (volume.real A / L)) -
        3 * δ ^ 2 ≤
      smallDiffMeasure A' - smallDiffMeasure A := by
  have hLpos : 0 < L := by linarith
  let ξ := volume.real A / L
  let ξ' := volume.real A' / L
  have hξ_diff : ξ' - ξ = σ * δ / L := by
    dsimp only [ξ, ξ']
    rw [← sub_div, hvol]
  have hξ_mul : (ξ' - ξ) * L = σ * δ := by
    rw [hξ_diff, div_mul_cancel₀ _ hLpos.ne']
  have hξ_sq_mul : (ξ' - ξ) ^ 2 * L ≤ δ ^ 2 := by
    have heq : (ξ' - ξ) ^ 2 * L = δ ^ 2 / L := by
      calc
        (ξ' - ξ) ^ 2 * L = (σ * δ / L) ^ 2 * L := by rw [hξ_diff]
        _ = σ ^ 2 * (δ ^ 2 / L) := by field_simp
        _ = δ ^ 2 / L := by rw [hσ, one_mul]
    rw [heq]
    exact div_le_self (sq_nonneg δ) hL
  have htay := abs_smallDiffWeight_sub_linear_le ξ ξ'
  have htayL : |(smallDiffWeight ξ' - smallDiffWeight ξ) * L -
      (2 * ξ - 1) / smallDiffWeight ξ * (σ * δ)| ≤ 3 * δ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right htay hLpos.le
    rw [← abs_of_pos hLpos, ← abs_mul] at hmul
    have hlin : (smallDiffWeight ξ' - smallDiffWeight ξ -
        (2 * ξ - 1) / smallDiffWeight ξ * (ξ' - ξ)) * L =
        (smallDiffWeight ξ' - smallDiffWeight ξ) * L -
          (2 * ξ - 1) / smallDiffWeight ξ * (σ * δ) := by
      calc
        (smallDiffWeight ξ' - smallDiffWeight ξ -
            (2 * ξ - 1) / smallDiffWeight ξ * (ξ' - ξ)) * L
            = (smallDiffWeight ξ' - smallDiffWeight ξ) * L -
                (2 * ξ - 1) / smallDiffWeight ξ * ((ξ' - ξ) * L) := by ring
        _ = (smallDiffWeight ξ' - smallDiffWeight ξ) * L -
              (2 * ξ - 1) / smallDiffWeight ξ * (σ * δ) := by rw [hξ_mul]
    rw [hlin, abs_of_pos hLpos] at hmul
    linarith
  rw [abs_le] at htayL
  simp only [smallDiffExcess_def] at hex
  have hex' : (ξ' - ξ) * L + (smallDiffWeight ξ' - smallDiffWeight ξ) * L ≤
      smallDiffMeasure A' - smallDiffMeasure A := by
    dsimp only [ξ, ξ'] at hex ⊢
    linarith
  linarith [htayL.1, hξ_mul]

private lemma configCircleSet_disjoint_Ico_of_subset_compl {n : ℕ} {L : ℝ} [Fact (0 < L)]
    {a : Fin (2 * n) → ℝ} (ha0 : ∀ j, 0 ≤ a j) (haL : ∀ j, a j ≤ L)
    {u v : ℝ} (hu0 : 0 ≤ u) (hvL : v ≤ L)
    (hdisjR : ∀ k : Fin n,
      Disjoint (Set.Ico (a ⟨2 * k.val, by omega⟩) (a ⟨2 * k.val + 1, by omega⟩)) (Set.Ico u v)) :
    Disjoint (configCircleSet L a) (((↑) : ℝ → AddCircle L) '' Set.Ico u v) := by
  rw [Set.disjoint_left]
  rintro _ ⟨s, hsB, rfl⟩ ⟨t, ht, hst⟩
  have hsQ : s ∈ Set.Ico 0 (0 + L) := by
    rw [zero_add]; exact configRealSet_subset_Ico ha0 haL hsB
  have htQ : t ∈ Set.Ico 0 (0 + L) := by
    rw [zero_add]; exact ⟨hu0.trans ht.1, lt_of_lt_of_le ht.2 hvL⟩
  have hst_eq : t = s := (AddCircle.coe_eq_coe_iff_of_mem_Ico htQ hsQ).mp hst
  subst hst_eq
  rw [configRealSet_def, mem_iUnion] at hsB
  obtain ⟨k, hsk⟩ := hsB
  exact Set.disjoint_left.mp (hdisjR k) hsk ht

private lemma configCircleSet_update_left_expand {n : ℕ} {L : ℝ} [Fact (0 < L)]
    {a : Fin (2 * n) → ℝ} (hp : (a, L) ∈ ConfigDomain n) (iv : ℕ) (hiv : iv < n)
    {δ : ℝ} (hδ0 : 0 < δ)
    (hδ_left : ∀ (hpos : 0 < iv), δ ≤ a ⟨2 * iv, by omega⟩ - a ⟨2 * iv - 1, by omega⟩)
    (hδ_zero : ∀ (hzero : iv = 0), δ ≤ a ⟨0, by omega⟩) :
    let a' : Fin (2 * n) → ℝ := Function.update a ⟨2 * iv, by omega⟩
      (a ⟨2 * iv, by omega⟩ - δ)
    (a', L) ∈ ConfigDomain n ∧
    configCircleSet L a' =
      configCircleSet L a ∪
        (((↑) : ℝ → AddCircle L) '' Set.Ico (a ⟨2 * iv, by omega⟩ - δ)
          (a ⟨2 * iv, by omega⟩)) ∧
    Disjoint (configCircleSet L a)
      (((↑) : ℝ → AddCircle L) '' Set.Ico (a ⟨2 * iv, by omega⟩ - δ)
        (a ⟨2 * iv, by omega⟩)) := by
  intro a'
  let idx : Fin (2 * n) := ⟨2 * iv, by omega⟩
  have ha'_mono : Monotone a' := by
    intro j₁ j₂ hj
    simp only [a', Function.update_apply]
    split_ifs with h1 h2 h2'
    · exact le_rfl
    · have hle : a ⟨2 * iv, by omega⟩ ≤ a j₂ := hp.1 (h1 ▸ hj)
      linarith
    · have hlt_idx : j₁.val < 2 * iv := by
        have hval_ne : j₁.val ≠ 2 * iv := fun hv ↦ h1 (Fin.ext hv)
        have hle' : j₁.val ≤ j₂.val := hj
        have hj2 : j₂.val = 2 * iv := congrArg Fin.val h2'
        omega
      rcases Nat.eq_zero_or_pos iv with hi0 | hipos
      · exfalso; omega
      · have hle1 : j₁ ≤ ⟨2 * iv - 1, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
        have h1' : a j₁ ≤ a ⟨2 * iv - 1, by omega⟩ := hp.1 hle1
        have h2'' := hδ_left hipos
        linarith
    · exact hp.1 hj
  have ha'_0 : ∀ j, 0 ≤ a' j := by
    intro j; simp only [a', Function.update_apply]; split_ifs with h
    · rcases Nat.eq_zero_or_pos iv with hi0 | hipos
      · have heq : a ⟨2 * iv, by omega⟩ = a ⟨0, by omega⟩ := by
          congr 1; exact Fin.ext (by dsimp; omega)
        have hz := hδ_zero hi0
        linarith
      · have h1 : a ⟨2 * iv - 1, by omega⟩ ≤ a ⟨2 * iv, by omega⟩ - δ := by
          linarith [hδ_left hipos]
        exact (hp.2.1 _).trans h1
    · exact hp.2.1 j
  have ha'_L : ∀ j, a' j ≤ L := by
    intro j; simp only [a', Function.update_apply]; split_ifs with h
    · linarith [hp.2.2.1 ⟨2 * iv, by omega⟩]
    · exact hp.2.2.1 j
  refine ⟨⟨ha'_mono, ha'_0, ha'_L, hp.2.2.2.1, hp.2.2.2.2⟩, ?_, ?_⟩
  · have hB'_eq : configRealSet a' =
        configRealSet a ∪ Set.Ico (a ⟨2 * iv, by omega⟩ - δ) (a ⟨2 * iv, by omega⟩) := by
      have hico_eq : Set.Ico (a ⟨2 * iv, by omega⟩ - δ) (a ⟨2 * iv + 1, by omega⟩) =
          Set.Ico (a ⟨2 * iv, by omega⟩ - δ) (a ⟨2 * iv, by omega⟩) ∪
            Set.Ico (a ⟨2 * iv, by omega⟩) (a ⟨2 * iv + 1, by omega⟩) :=
        (Set.Ico_union_Ico_eq_Ico (by linarith)
          (hp.1 (Fin.mk_le_mk.mpr (by omega)))).symm
      ext t
      rw [configRealSet_def, configRealSet_def]
      simp only [mem_iUnion, mem_union]
      constructor
      · rintro ⟨k, htk⟩
        by_cases hki : k.val = iv
        · have hk_eq : k = ⟨iv, hiv⟩ := Fin.ext hki
          subst hk_eq
          have h0 : a' ⟨2 * iv, by omega⟩ = a ⟨2 * iv, by omega⟩ - δ :=
            Function.update_self idx _ a
          have h1 : a' ⟨2 * iv + 1, by omega⟩ = a ⟨2 * iv + 1, by omega⟩ :=
            Function.update_of_ne (Fin.ne_of_val_ne (by dsimp [idx]; omega)) _ a
          rw [h0, h1, hico_eq, mem_union] at htk
          rcases htk with hL | hR
          · exact Or.inr hL
          · exact Or.inl ⟨⟨iv, hiv⟩, hR⟩
        · have h0 : a' ⟨2 * k.val, by omega⟩ = a ⟨2 * k.val, by omega⟩ :=
            Function.update_of_ne (Fin.ne_of_val_ne (by dsimp [idx]; omega)) _ a
          have h1 : a' ⟨2 * k.val + 1, by omega⟩ = a ⟨2 * k.val + 1, by omega⟩ :=
            Function.update_of_ne (Fin.ne_of_val_ne (by dsimp [idx]; omega)) _ a
          rw [h0, h1] at htk
          exact Or.inl ⟨k, htk⟩
      · rintro (⟨k, htk⟩ | htK)
        · refine ⟨k, ?_⟩
          by_cases hki : k.val = iv
          · have hk_eq : k = ⟨iv, hiv⟩ := Fin.ext hki
            subst hk_eq
            have h0 : a' ⟨2 * iv, by omega⟩ = a ⟨2 * iv, by omega⟩ - δ :=
              Function.update_self idx _ a
            have h1 : a' ⟨2 * iv + 1, by omega⟩ = a ⟨2 * iv + 1, by omega⟩ :=
              Function.update_of_ne (Fin.ne_of_val_ne (by dsimp [idx]; omega)) _ a
            rw [h0, h1, hico_eq, mem_union]
            exact Or.inr htk
          · have h0 : a' ⟨2 * k.val, by omega⟩ = a ⟨2 * k.val, by omega⟩ :=
              Function.update_of_ne (Fin.ne_of_val_ne (by dsimp [idx]; omega)) _ a
            have h1 : a' ⟨2 * k.val + 1, by omega⟩ = a ⟨2 * k.val + 1, by omega⟩ :=
              Function.update_of_ne (Fin.ne_of_val_ne (by dsimp [idx]; omega)) _ a
            rw [h0, h1]
            exact htk
        · refine ⟨⟨iv, hiv⟩, ?_⟩
          have h0 : a' ⟨2 * iv, by omega⟩ = a ⟨2 * iv, by omega⟩ - δ :=
            Function.update_self idx _ a
          have h1 : a' ⟨2 * iv + 1, by omega⟩ = a ⟨2 * iv + 1, by omega⟩ :=
            Function.update_of_ne (Fin.ne_of_val_ne (by dsimp [idx]; omega)) _ a
          rw [h0, h1, hico_eq, mem_union]
          exact Or.inl htK
    rw [configCircleSet_def, configCircleSet_def, hB'_eq, image_union]
  · have hidx0 : 0 ≤ a ⟨2 * iv, by omega⟩ - δ := by
      have h := ha'_0 idx
      dsimp only [a'] at h
      rw [Function.update_self] at h
      exact h
    refine configCircleSet_disjoint_Ico_of_subset_compl hp.2.1 hp.2.2.1
      hidx0 (by linarith [hp.2.2.1 idx]) fun k ↦ ?_
    rw [Set.disjoint_left]
    rintro t ⟨hk1, hk2⟩ ⟨ht1, ht2⟩
    rcases lt_or_ge k.val iv with hlt | hge
    · have hipos : 0 < iv := by omega
      have hle1 : a ⟨2 * k.val + 1, by omega⟩ ≤ a ⟨2 * iv - 1, by omega⟩ :=
        hp.1 (Fin.mk_le_mk.mpr (by omega))
      have hle2 := hδ_left hipos
      linarith
    · have hle : a ⟨2 * iv, by omega⟩ ≤ a ⟨2 * k.val, by omega⟩ :=
        hp.1 (Fin.mk_le_mk.mpr (by omega))
      linarith

private lemma configCircleSet_update_right_expand {n : ℕ} {L : ℝ} [Fact (0 < L)]
    {a : Fin (2 * n) → ℝ} (hp : (a, L) ∈ ConfigDomain n) (iv : ℕ) (hiv : iv < n)
    {δ : ℝ} (hδ0 : 0 < δ)
    (hδ_right : ∀ (hlt : iv + 1 < n),
      δ ≤ a ⟨2 * iv + 2, by omega⟩ - a ⟨2 * iv + 1, by omega⟩)
    (hδ_last : δ ≤ L - a ⟨2 * iv + 1, by omega⟩) :
    let a' : Fin (2 * n) → ℝ := Function.update a ⟨2 * iv + 1, by omega⟩
      (a ⟨2 * iv + 1, by omega⟩ + δ)
    (a', L) ∈ ConfigDomain n ∧
    configCircleSet L a' =
      configCircleSet L a ∪
        (((↑) : ℝ → AddCircle L) '' Set.Ico (a ⟨2 * iv + 1, by omega⟩)
          (a ⟨2 * iv + 1, by omega⟩ + δ)) ∧
    Disjoint (configCircleSet L a)
      (((↑) : ℝ → AddCircle L) '' Set.Ico (a ⟨2 * iv + 1, by omega⟩)
        (a ⟨2 * iv + 1, by omega⟩ + δ)) := by
  intro a'
  let idx : Fin (2 * n) := ⟨2 * iv + 1, by omega⟩
  have ha'_mono : Monotone a' := by
    intro j₁ j₂ hj
    simp only [a', Function.update_apply]
    split_ifs with h1 h2 h2'
    · exact le_rfl
    · have hgt_idx : 2 * iv + 1 < j₂.val := by
        have hval_ne : j₂.val ≠ 2 * iv + 1 := fun hv ↦ h2 (Fin.ext hv)
        have hle' : j₁.val ≤ j₂.val := hj
        have hj1 : j₁.val = 2 * iv + 1 := congrArg Fin.val h1
        omega
      have hilt : iv + 1 < n := by omega
      have hle2 : a ⟨2 * iv + 2, by omega⟩ ≤ a j₂ := hp.1 (Fin.mk_le_mk.mpr (by omega))
      have h2'' := hδ_right hilt
      linarith
    · have hle : a j₁ ≤ a ⟨2 * iv + 1, by omega⟩ := hp.1 (h2' ▸ hj)
      linarith
    · exact hp.1 hj
  have ha'_0 : ∀ j, 0 ≤ a' j := by
    intro j; simp only [a', Function.update_apply]; split_ifs with h
    · linarith [hp.2.1 idx]
    · exact hp.2.1 j
  have ha'_L : ∀ j, a' j ≤ L := by
    intro j; simp only [a', Function.update_apply]; split_ifs with h
    · linarith [hδ_last]
    · exact hp.2.2.1 j
  refine ⟨⟨ha'_mono, ha'_0, ha'_L, hp.2.2.2.1, hp.2.2.2.2⟩, ?_, ?_⟩
  · have hB'_eq : configRealSet a' =
        configRealSet a ∪ Set.Ico (a ⟨2 * iv + 1, by omega⟩) (a ⟨2 * iv + 1, by omega⟩ + δ) := by
      have hico_eq : Set.Ico (a ⟨2 * iv, by omega⟩) (a ⟨2 * iv + 1, by omega⟩ + δ) =
          Set.Ico (a ⟨2 * iv, by omega⟩) (a ⟨2 * iv + 1, by omega⟩) ∪
            Set.Ico (a ⟨2 * iv + 1, by omega⟩) (a ⟨2 * iv + 1, by omega⟩ + δ) :=
        (Set.Ico_union_Ico_eq_Ico
          (hp.1 (Fin.mk_le_mk.mpr (by omega))) (by linarith)).symm
      ext t
      rw [configRealSet_def, configRealSet_def]
      simp only [mem_iUnion, mem_union]
      constructor
      · rintro ⟨k, htk⟩
        by_cases hki : k.val = iv
        · have hk_eq : k = ⟨iv, hiv⟩ := Fin.ext hki
          subst hk_eq
          have h0 : a' ⟨2 * iv, by omega⟩ = a ⟨2 * iv, by omega⟩ :=
            Function.update_of_ne (Fin.ne_of_val_ne (by dsimp [idx]; omega)) _ a
          have h1 : a' ⟨2 * iv + 1, by omega⟩ = a ⟨2 * iv + 1, by omega⟩ + δ :=
            Function.update_self idx _ a
          rw [h0, h1, hico_eq, mem_union] at htk
          rcases htk with hL | hR
          · exact Or.inl ⟨⟨iv, hiv⟩, hL⟩
          · exact Or.inr hR
        · have h0 : a' ⟨2 * k.val, by omega⟩ = a ⟨2 * k.val, by omega⟩ :=
            Function.update_of_ne (Fin.ne_of_val_ne (by dsimp [idx]; omega)) _ a
          have h1 : a' ⟨2 * k.val + 1, by omega⟩ = a ⟨2 * k.val + 1, by omega⟩ :=
            Function.update_of_ne (Fin.ne_of_val_ne (by dsimp [idx]; omega)) _ a
          rw [h0, h1] at htk
          exact Or.inl ⟨k, htk⟩
      · rintro (⟨k, htk⟩ | htK)
        · refine ⟨k, ?_⟩
          by_cases hki : k.val = iv
          · have hk_eq : k = ⟨iv, hiv⟩ := Fin.ext hki
            subst hk_eq
            have h0 : a' ⟨2 * iv, by omega⟩ = a ⟨2 * iv, by omega⟩ :=
              Function.update_of_ne (Fin.ne_of_val_ne (by dsimp [idx]; omega)) _ a
            have h1 : a' ⟨2 * iv + 1, by omega⟩ = a ⟨2 * iv + 1, by omega⟩ + δ :=
              Function.update_self idx _ a
            rw [h0, h1, hico_eq, mem_union]
            exact Or.inl htk
          · have h0 : a' ⟨2 * k.val, by omega⟩ = a ⟨2 * k.val, by omega⟩ :=
              Function.update_of_ne (Fin.ne_of_val_ne (by dsimp [idx]; omega)) _ a
            have h1 : a' ⟨2 * k.val + 1, by omega⟩ = a ⟨2 * k.val + 1, by omega⟩ :=
              Function.update_of_ne (Fin.ne_of_val_ne (by dsimp [idx]; omega)) _ a
            rw [h0, h1]
            exact htk
        · refine ⟨⟨iv, hiv⟩, ?_⟩
          have h0 : a' ⟨2 * iv, by omega⟩ = a ⟨2 * iv, by omega⟩ :=
            Function.update_of_ne (Fin.ne_of_val_ne (by dsimp [idx]; omega)) _ a
          have h1 : a' ⟨2 * iv + 1, by omega⟩ = a ⟨2 * iv + 1, by omega⟩ + δ :=
            Function.update_self idx _ a
          rw [h0, h1, hico_eq, mem_union]
          exact Or.inr htK
    rw [configCircleSet_def, configCircleSet_def, hB'_eq, image_union]
  · refine configCircleSet_disjoint_Ico_of_subset_compl hp.2.1 hp.2.2.1
      (hp.2.1 idx) (by linarith [hδ_last]) fun k ↦ ?_
    rw [Set.disjoint_left]
    rintro t ⟨hk1, hk2⟩ ⟨ht1, ht2⟩
    rcases le_or_gt k.val iv with hle | hgt
    · have hle1 : a ⟨2 * k.val + 1, by omega⟩ ≤ a ⟨2 * iv + 1, by omega⟩ :=
        hp.1 (Fin.mk_le_mk.mpr (by omega))
      linarith
    · have hilt : iv + 1 < n := by omega
      have hle1 : a ⟨2 * iv + 2, by omega⟩ ≤ a ⟨2 * k.val, by omega⟩ :=
        hp.1 (Fin.mk_le_mk.mpr (by omega))
      have hle2 := hδ_right hilt
      linarith

private lemma claim1_even_endpoint {n : ℕ} {L : ℝ} [Fact (0 < L)]
    {a : Fin (2 * n) → ℝ} (hp : (a, L) ∈ ConfigDomain n) (hstrict : StrictMono a)
    (ha0 : ∀ j, 0 < a j)
    (hmin : ∀ a' : Fin (2 * n) → ℝ, (a', L) ∈ ConfigDomain n →
      smallDiffExcess L (configCircleSet L a) ≤ smallDiffExcess L (configCircleSet L a'))
    (iv : ℕ) (hiv : iv < n) :
    symmUnitDensity (configCircleSet L a) (a ⟨2 * iv, by omega⟩ : AddCircle L) =
      1 + (2 * (volume.real (configCircleSet L a) / L) - 1) /
        smallDiffWeight (volume.real (configCircleSet L a) / L) := by
  let A := configCircleSet L a
  have hA_meas : MeasurableSet A := by
    dsimp only [A]
    rw [configCircleSet_eq_iUnion]
    exact MeasurableSet.iUnion fun k ↦ (isCircleInterval_configCircleInterval L a k).measurableSet
  let ξ := volume.real A / L
  let target := 1 + (2 * ξ - 1) / smallDiffWeight ξ
  let g := symmUnitDensity A (a ⟨2 * iv, by omega⟩ : AddCircle L)
  have hL : 1 ≤ L := hp.2.2.2.1
  have h_ge : target ≤ g := by
    suffices h : target - g ≤ 0 by linarith
    let δ_gap := if hi : 0 < iv then
      a ⟨2 * iv, by omega⟩ - a ⟨2 * iv - 1, by omega⟩ else a ⟨0, by omega⟩
    have hδ_gap_pos : 0 < δ_gap := by
      dsimp only [δ_gap]; split_ifs with hi
      · exact sub_pos.mpr (hstrict (Fin.mk_lt_mk.mpr (by omega)))
      · exact ha0 _
    refine nonpos_of_mul_le_sq (by positivity : (0 : ℝ) ≤ 6) (lt_min zero_lt_one hδ_gap_pos) ?_
    intro δ hδ0 hδ_lt
    have hδ1 : δ ≤ 1 := (lt_of_lt_of_le hδ_lt (min_le_left _ _)).le
    have hδg : δ ≤ δ_gap := (lt_of_lt_of_le hδ_lt (min_le_right _ _)).le
    have hδ_left : ∀ (hpos : 0 < iv),
        δ ≤ a ⟨2 * iv, by omega⟩ - a ⟨2 * iv - 1, by omega⟩ := by
      intro hpos; dsimp only [δ_gap] at hδg; simp only [hpos, ↓reduceDIte] at hδg; exact hδg
    have hδ_zero : ∀ (hzero : iv = 0), δ ≤ a ⟨0, by omega⟩ := by
      intro hzero; dsimp only [δ_gap] at hδg; simp only [hzero, lt_irrefl, ↓reduceDIte] at hδg
      exact hδg
    obtain ⟨hp', hA'_eq, hdisj⟩ :=
      configCircleSet_update_left_expand hp iv hiv hδ0 hδ_left hδ_zero
    let A' := configCircleSet L
      (Function.update a ⟨2 * iv, by omega⟩ (a ⟨2 * iv, by omega⟩ - δ))
    let K : Set (AddCircle L) :=
      ((↑) : ℝ → AddCircle L) '' Set.Ico (a ⟨2 * iv, by omega⟩ - δ) (a ⟨2 * iv, by omega⟩)
    have hK_meas : MeasurableSet K :=
      IsCircleInterval.measurableSet ⟨Set.Ico _ _, Set.ordConnected_Ico, rfl⟩
    have hK_vol : volume.real K = δ := by
      rw [measureReal_coe_image_Ico (by linarith) (by linarith [hδ1.trans hL])]
      ring
    have hvol_diff : volume.real A' - volume.real A = 1 * δ := by
      dsimp only [A']
      rw [hA'_eq, measureReal_union hdisj hK_meas (measure_ne_top _ _) (measure_ne_top _ _),
        hK_vol]
      ring
    have hlin := linear_bound_of_excess_le hL (by norm_num : (1 : ℝ) ^ 2 = 1) hδ0.le hvol_diff
      (hmin _ hp')
    have hpert := abs_smallDiffMeasure_union_left_sub_le hL hA_meas hδ0.le hδ1 hdisj
    rw [abs_le] at hpert
    have hlin' : δ * target - 3 * δ ^ 2 ≤ smallDiffMeasure A' - smallDiffMeasure A := by
      simpa only [one_mul] using hlin
    have hpert' : smallDiffMeasure A' - smallDiffMeasure A ≤ δ * g + 3 * δ ^ 2 := by
      have h1 : smallDiffMeasure (A ∪ K) - smallDiffMeasure A - δ * g ≤ 3 * δ ^ 2 := hpert.2
      rw [← hA'_eq] at h1
      linarith
    nlinarith
  have h_le : g ≤ target := by
    suffices h : g - target ≤ 0 by linarith
    let δ_len := a ⟨2 * iv + 1, by omega⟩ - a ⟨2 * iv, by omega⟩
    have hδ_len_pos : 0 < δ_len := sub_pos.mpr (hstrict (Fin.mk_lt_mk.mpr (by omega)))
    refine nonpos_of_mul_le_sq (by positivity : (0 : ℝ) ≤ 8) (lt_min zero_lt_one hδ_len_pos) ?_
    intro δ hδ0 hδ_lt
    have hδ1 : δ ≤ 1 := (lt_of_lt_of_le hδ_lt (min_le_left _ _)).le
    have hδl : δ < δ_len := lt_of_lt_of_le hδ_lt (min_le_right _ _)
    let a' : Fin (2 * n) → ℝ :=
      Function.update a ⟨2 * iv, by omega⟩ (a ⟨2 * iv, by omega⟩ + δ)
    have ha'_strict : StrictMono a' := by
      intro j₁ j₂ hj
      simp only [a', Function.update_apply]
      split_ifs with h1 h2 h2'
      · exact False.elim (lt_irrefl _ (h1 ▸ h2 ▸ hj))
      · have hlt2 : 2 * iv < j₂.val := by
          have hval_ne : j₂.val ≠ 2 * iv := fun hv ↦ h2 (Fin.ext hv)
          have hle' : j₁.val ≤ j₂.val := hj.le
          have hj1 : j₁.val = 2 * iv := congrArg Fin.val h1
          omega
        have hnat2 : 2 * iv + 1 ≤ j₂.val := by omega
        have hle2 : a ⟨2 * iv + 1, by omega⟩ ≤ a j₂ := hp.1 (Fin.mk_le_mk.mpr hnat2)
        dsimp only [δ_len] at hδl
        linarith
      · exact lt_of_lt_of_le (hstrict (h2' ▸ hj)) (by linarith)
      · exact hstrict hj
    have ha'_0 : ∀ j, 0 < a' j := by
      intro j; simp only [a', Function.update_apply]; split_ifs with h
      · linarith [ha0 ⟨2 * iv, by omega⟩]
      · exact ha0 j
    have ha'_L : ∀ j, a' j ≤ L := by
      intro j; simp only [a', Function.update_apply]; split_ifs with h
      · dsimp only [δ_len] at hδl; linarith [hp.2.2.1 ⟨2 * iv + 1, by omega⟩]
      · exact hp.2.2.1 j
    have hp' : (a', L) ∈ ConfigDomain n :=
      ⟨ha'_strict.monotone, fun j ↦ (ha'_0 j).le, ha'_L, hp.2.2.2.1, hp.2.2.2.2⟩
    have hδ_left' : ∀ (hpos : 0 < iv),
        δ ≤ a' ⟨2 * iv, by omega⟩ - a' ⟨2 * iv - 1, by omega⟩ := by
      intro hpos
      have h0 : a' ⟨2 * iv, by omega⟩ = a ⟨2 * iv, by omega⟩ + δ :=
        Function.update_self _ _ a
      have hne1 : (⟨2 * iv - 1, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * iv, by omega⟩ :=
        Fin.ne_of_val_ne (by dsimp; omega)
      have h1 : a' ⟨2 * iv - 1, by omega⟩ = a ⟨2 * iv - 1, by omega⟩ :=
        Function.update_of_ne hne1 _ a
      have hnat1 : 2 * iv - 1 ≤ 2 * iv := by omega
      have hle : a ⟨2 * iv - 1, by omega⟩ ≤ a ⟨2 * iv, by omega⟩ :=
        hp.1 (Fin.mk_le_mk.mpr hnat1)
      linarith
    have hδ_zero' : ∀ (hzero : iv = 0), δ ≤ a' ⟨0, by omega⟩ := by
      intro hzero
      have h0 : a' ⟨0, by omega⟩ = a ⟨2 * iv, by omega⟩ + δ := by
        convert Function.update_self (⟨2 * iv, by omega⟩ : Fin (2 * n))
          (a ⟨2 * iv, by omega⟩ + δ) a using 2
        exact Fin.ext (by dsimp; omega)
      linarith [ha0 ⟨2 * iv, by omega⟩]
    obtain ⟨_, hA_eq_raw, hdisj_raw⟩ :=
      configCircleSet_update_left_expand hp' iv hiv hδ0 hδ_left' hδ_zero'
    have ha_back : Function.update a' ⟨2 * iv, by omega⟩
        (a' ⟨2 * iv, by omega⟩ - δ) = a := by
      ext j; simp only [a', Function.update_apply]; split_ifs with h
      · subst h; ring
      · rfl
    have ha'_idx : a' ⟨2 * iv, by omega⟩ - δ = a ⟨2 * iv, by omega⟩ := by
      dsimp only [a']; rw [Function.update_self]; ring
    have ha'_idx2 : a' ⟨2 * iv, by omega⟩ = a ⟨2 * iv, by omega⟩ + δ :=
      Function.update_self _ _ a
    let A' := configCircleSet L a'
    let K : Set (AddCircle L) :=
      ((↑) : ℝ → AddCircle L) '' Set.Ico (a ⟨2 * iv, by omega⟩) (a ⟨2 * iv, by omega⟩ + δ)
    have hIco_eq :
        Set.Ico (a' ⟨2 * iv, by omega⟩ - δ) (a' ⟨2 * iv, by omega⟩) =
          Set.Ico (a ⟨2 * iv, by omega⟩) (a ⟨2 * iv, by omega⟩ + δ) := by
      rw [ha'_idx, ha'_idx2]
    have hA_eq : A = A' ∪ K := by
      rw [ha_back] at hA_eq_raw
      dsimp only [A, A', K]
      rw [hA_eq_raw, hIco_eq]
    have hdisj : Disjoint A' K := by
      dsimp only [A', K]
      rw [← hIco_eq]
      exact hdisj_raw
    have hK_meas : MeasurableSet K :=
      IsCircleInterval.measurableSet ⟨Set.Ico _ _, Set.ordConnected_Ico, rfl⟩
    have hA'_meas : MeasurableSet A' := by
      dsimp only [A']
      rw [configCircleSet_eq_iUnion]
      exact MeasurableSet.iUnion fun k ↦
        (isCircleInterval_configCircleInterval L a' k).measurableSet
    have hK_vol : volume.real K = δ := by
      rw [measureReal_coe_image_Ico (by linarith) (by linarith [hδ1.trans hL])]
      ring
    have hvol_diff : volume.real A' - volume.real A = (-1) * δ := by
      rw [hA_eq, measureReal_union hdisj hK_meas (measure_ne_top _ _) (measure_ne_top _ _), hK_vol]
      ring
    have hlin := linear_bound_of_excess_le hL (by norm_num : (-1 : ℝ) ^ 2 = 1) hδ0.le hvol_diff
      (hmin a' hp')
    have hpert := abs_smallDiffMeasure_union_right_sub_le hL hA'_meas hδ0.le hδ1 hdisj
    rw [abs_le] at hpert
    have hsd_eq : symmDiff A' A = K := by
      ext x; simp only [hA_eq, mem_symmDiff, mem_union]
      have hx : x ∈ A' → x ∉ K := fun hx1 hx2 ↦ Set.disjoint_left.mp hdisj hx1 hx2
      tauto
    have hg_lip := abs_symmUnitDensity_sub_le hA'_meas hA_meas (a ⟨2 * iv, by omega⟩ : AddCircle L)
    rw [hsd_eq, hK_vol, abs_le] at hg_lip
    have hg_mul : -2 * δ ^ 2 ≤
        δ * symmUnitDensity A' (a ⟨2 * iv, by omega⟩ : AddCircle L) -
          δ * symmUnitDensity A (a ⟨2 * iv, by omega⟩ : AddCircle L) := by
      nlinarith [hg_lip.1, hδ0]
    have h1 : δ * symmUnitDensity A' (a ⟨2 * iv, by omega⟩ : AddCircle L) - 3 * δ ^ 2 ≤
        smallDiffMeasure A - smallDiffMeasure A' := by
      have h' := hpert.1
      rw [← hA_eq] at h'
      linarith
    have hlin' : -(δ * target) - 3 * δ ^ 2 ≤ smallDiffMeasure A' - smallDiffMeasure A := by
      have htmp : -1 * δ * target = -(δ * target) := by ring
      linarith
    dsimp only [g]
    rw [mul_sub] at *
    linarith
  exact le_antisymm h_le h_ge

private lemma claim1_odd_endpoint {n : ℕ} {L : ℝ} [Fact (0 < L)]
    {a : Fin (2 * n) → ℝ} (hp : (a, L) ∈ ConfigDomain n) (hstrict : StrictMono a)
    (haL : ∀ j, a j < L)
    (hmin : ∀ a' : Fin (2 * n) → ℝ, (a', L) ∈ ConfigDomain n →
      smallDiffExcess L (configCircleSet L a) ≤ smallDiffExcess L (configCircleSet L a'))
    (iv : ℕ) (hiv : iv < n) :
    symmUnitDensity (configCircleSet L a) (a ⟨2 * iv + 1, by omega⟩ : AddCircle L) =
      1 + (2 * (volume.real (configCircleSet L a) / L) - 1) /
        smallDiffWeight (volume.real (configCircleSet L a) / L) := by
  let A := configCircleSet L a
  have hA_meas : MeasurableSet A := by
    dsimp only [A]
    rw [configCircleSet_eq_iUnion]
    exact MeasurableSet.iUnion fun k ↦ (isCircleInterval_configCircleInterval L a k).measurableSet
  let ξ := volume.real A / L
  let target := 1 + (2 * ξ - 1) / smallDiffWeight ξ
  let g := symmUnitDensity A (a ⟨2 * iv + 1, by omega⟩ : AddCircle L)
  have hL : 1 ≤ L := hp.2.2.2.1
  have h_ge : target ≤ g := by
    suffices h : target - g ≤ 0 by linarith
    let δ_gap := if hlt : iv + 1 < n then
      a ⟨2 * iv + 2, by omega⟩ - a ⟨2 * iv + 1, by omega⟩
    else L - a ⟨2 * iv + 1, by omega⟩
    have hδ_gap_pos : 0 < δ_gap := by
      dsimp only [δ_gap]; split_ifs with hlt
      · exact sub_pos.mpr (hstrict (Fin.mk_lt_mk.mpr (by omega)))
      · exact sub_pos.mpr (haL _)
    refine nonpos_of_mul_le_sq (by positivity : (0 : ℝ) ≤ 6) (lt_min zero_lt_one hδ_gap_pos) ?_
    intro δ hδ0 hδ_lt
    have hδ1 : δ ≤ 1 := (lt_of_lt_of_le hδ_lt (min_le_left _ _)).le
    have hδg : δ ≤ δ_gap := (lt_of_lt_of_le hδ_lt (min_le_right _ _)).le
    have hδ_right : ∀ (hlt : iv + 1 < n),
        δ ≤ a ⟨2 * iv + 2, by omega⟩ - a ⟨2 * iv + 1, by omega⟩ := by
      intro hlt; dsimp only [δ_gap] at hδg; simp only [hlt, ↓reduceDIte] at hδg; exact hδg
    have hδ_last : δ ≤ L - a ⟨2 * iv + 1, by omega⟩ := by
      by_cases hlt : iv + 1 < n
      · have hle : a ⟨2 * iv + 2, by omega⟩ ≤ L := hp.2.2.1 _
        linarith [hδ_right hlt]
      · dsimp only [δ_gap] at hδg; simp only [hlt, ↓reduceDIte] at hδg; exact hδg
    obtain ⟨hp', hA'_eq, hdisj⟩ :=
      configCircleSet_update_right_expand hp iv hiv hδ0 hδ_right hδ_last
    let A' := configCircleSet L
      (Function.update a ⟨2 * iv + 1, by omega⟩ (a ⟨2 * iv + 1, by omega⟩ + δ))
    let K : Set (AddCircle L) :=
      ((↑) : ℝ → AddCircle L) '' Set.Ico (a ⟨2 * iv + 1, by omega⟩)
        (a ⟨2 * iv + 1, by omega⟩ + δ)
    have hK_meas : MeasurableSet K :=
      IsCircleInterval.measurableSet ⟨Set.Ico _ _, Set.ordConnected_Ico, rfl⟩
    have hK_vol : volume.real K = δ := by
      rw [measureReal_coe_image_Ico (by linarith) (by linarith [hδ1.trans hL])]
      ring
    have hvol_diff : volume.real A' - volume.real A = 1 * δ := by
      dsimp only [A']
      rw [hA'_eq, measureReal_union hdisj hK_meas (measure_ne_top _ _) (measure_ne_top _ _),
        hK_vol]
      ring
    have hlin := linear_bound_of_excess_le hL (by norm_num : (1 : ℝ) ^ 2 = 1) hδ0.le hvol_diff
      (hmin _ hp')
    have hpert := abs_smallDiffMeasure_union_right_sub_le hL hA_meas hδ0.le hδ1 hdisj
    rw [abs_le] at hpert
    have hlin' : δ * target - 3 * δ ^ 2 ≤ smallDiffMeasure A' - smallDiffMeasure A := by
      simpa only [one_mul] using hlin
    have hpert' : smallDiffMeasure A' - smallDiffMeasure A ≤ δ * g + 3 * δ ^ 2 := by
      have h1 : smallDiffMeasure (A ∪ K) - smallDiffMeasure A - δ * g ≤ 3 * δ ^ 2 := hpert.2
      rw [← hA'_eq] at h1
      linarith
    nlinarith
  have h_le : g ≤ target := by
    suffices h : g - target ≤ 0 by linarith
    let δ_len := a ⟨2 * iv + 1, by omega⟩ - a ⟨2 * iv, by omega⟩
    have hδ_len_pos : 0 < δ_len := sub_pos.mpr (hstrict (Fin.mk_lt_mk.mpr (by omega)))
    refine nonpos_of_mul_le_sq (by positivity : (0 : ℝ) ≤ 8) (lt_min zero_lt_one hδ_len_pos) ?_
    intro δ hδ0 hδ_lt
    have hδ1 : δ ≤ 1 := (lt_of_lt_of_le hδ_lt (min_le_left _ _)).le
    have hδl : δ < δ_len := lt_of_lt_of_le hδ_lt (min_le_right _ _)
    let a' : Fin (2 * n) → ℝ :=
      Function.update a ⟨2 * iv + 1, by omega⟩ (a ⟨2 * iv + 1, by omega⟩ - δ)
    have ha'_mono : Monotone a' := by
      intro j₁ j₂ hj
      simp only [a', Function.update_apply]
      split_ifs with h1 h2 h2'
      · exact le_rfl
      · have hle : a ⟨2 * iv + 1, by omega⟩ ≤ a j₂ := hp.1 (h1 ▸ hj)
        linarith
      · have hlt1 : j₁.val < 2 * iv + 1 := by
          have hval_ne : j₁.val ≠ 2 * iv + 1 := fun hv ↦ h1 (Fin.ext hv)
          have hle' : j₁.val ≤ j₂.val := hj
          have hj2 : j₂.val = 2 * iv + 1 := congrArg Fin.val h2'
          omega
        have hnat1 : j₁.val ≤ 2 * iv := by omega
        have hle1 : a j₁ ≤ a ⟨2 * iv, by omega⟩ := hp.1 (Fin.mk_le_mk.mpr hnat1)
        dsimp only [δ_len] at hδl
        linarith
      · exact hp.1 hj
    have ha'_0 : ∀ j, 0 ≤ a' j := by
      intro j; simp only [a', Function.update_apply]; split_ifs with h
      · dsimp only [δ_len] at hδl; linarith [hp.2.1 ⟨2 * iv, by omega⟩]
      · exact hp.2.1 j
    have ha'_L : ∀ j, a' j ≤ L := by
      intro j; simp only [a', Function.update_apply]; split_ifs with h
      · linarith [hp.2.2.1 ⟨2 * iv + 1, by omega⟩]
      · exact hp.2.2.1 j
    have hp' : (a', L) ∈ ConfigDomain n :=
      ⟨ha'_mono, ha'_0, ha'_L, hp.2.2.2.1, hp.2.2.2.2⟩
    have hδ_right' : ∀ (hlt : iv + 1 < n),
        δ ≤ a' ⟨2 * iv + 2, by omega⟩ - a' ⟨2 * iv + 1, by omega⟩ := by
      intro hlt
      have h0 : a' ⟨2 * iv + 1, by omega⟩ = a ⟨2 * iv + 1, by omega⟩ - δ :=
        Function.update_self _ _ a
      have hne2 : (⟨2 * iv + 2, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * iv + 1, by omega⟩ :=
        Fin.ne_of_val_ne (by dsimp; omega)
      have h1 : a' ⟨2 * iv + 2, by omega⟩ = a ⟨2 * iv + 2, by omega⟩ :=
        Function.update_of_ne hne2 _ a
      have hnat2 : 2 * iv + 1 ≤ 2 * iv + 2 := by omega
      have hle : a ⟨2 * iv + 1, by omega⟩ ≤ a ⟨2 * iv + 2, by omega⟩ :=
        hp.1 (Fin.mk_le_mk.mpr hnat2)
      linarith
    have hδ_last' : δ ≤ L - a' ⟨2 * iv + 1, by omega⟩ := by
      have h0 : a' ⟨2 * iv + 1, by omega⟩ = a ⟨2 * iv + 1, by omega⟩ - δ :=
        Function.update_self _ _ a
      linarith [hp.2.2.1 ⟨2 * iv + 1, by omega⟩]
    obtain ⟨_, hA_eq_raw, hdisj_raw⟩ :=
      configCircleSet_update_right_expand hp' iv hiv hδ0 hδ_right' hδ_last'
    have ha_back : Function.update a' ⟨2 * iv + 1, by omega⟩
        (a' ⟨2 * iv + 1, by omega⟩ + δ) = a := by
      ext j; simp only [a', Function.update_apply]; split_ifs with h
      · subst h; ring
      · rfl
    have ha'_idx : a' ⟨2 * iv + 1, by omega⟩ = a ⟨2 * iv + 1, by omega⟩ - δ :=
      Function.update_self _ _ a
    have ha'_idx2 : a' ⟨2 * iv + 1, by omega⟩ + δ = a ⟨2 * iv + 1, by omega⟩ := by
      dsimp only [a']; rw [Function.update_self]; ring
    let A' := configCircleSet L a'
    let K : Set (AddCircle L) :=
      ((↑) : ℝ → AddCircle L) '' Set.Ico (a ⟨2 * iv + 1, by omega⟩ - δ)
        (a ⟨2 * iv + 1, by omega⟩)
    have hIco_eq :
        Set.Ico (a' ⟨2 * iv + 1, by omega⟩) (a' ⟨2 * iv + 1, by omega⟩ + δ) =
          Set.Ico (a ⟨2 * iv + 1, by omega⟩ - δ) (a ⟨2 * iv + 1, by omega⟩) := by
      rw [ha'_idx]; ring_nf
    have hA_eq : A = A' ∪ K := by
      rw [ha_back] at hA_eq_raw
      dsimp only [A, A', K]
      rw [hA_eq_raw, hIco_eq]
    have hdisj : Disjoint A' K := by
      dsimp only [A', K]
      rw [← hIco_eq]
      exact hdisj_raw
    have hK_meas : MeasurableSet K :=
      IsCircleInterval.measurableSet ⟨Set.Ico _ _, Set.ordConnected_Ico, rfl⟩
    have hA'_meas : MeasurableSet A' := by
      dsimp only [A']
      rw [configCircleSet_eq_iUnion]
      exact MeasurableSet.iUnion fun k ↦
        (isCircleInterval_configCircleInterval L a' k).measurableSet
    have hK_vol : volume.real K = δ := by
      rw [measureReal_coe_image_Ico (by linarith) (by linarith [hδ1.trans hL])]
      ring
    have hvol_diff : volume.real A' - volume.real A = (-1) * δ := by
      rw [hA_eq, measureReal_union hdisj hK_meas (measure_ne_top _ _) (measure_ne_top _ _), hK_vol]
      ring
    have hlin := linear_bound_of_excess_le hL (by norm_num : (-1 : ℝ) ^ 2 = 1) hδ0.le hvol_diff
      (hmin a' hp')
    have hpert := abs_smallDiffMeasure_union_left_sub_le hL hA'_meas hδ0.le hδ1 hdisj
    rw [abs_le] at hpert
    have hsd_eq : symmDiff A' A = K := by
      ext x; simp only [hA_eq, mem_symmDiff, mem_union]
      have hx : x ∈ A' → x ∉ K := fun hx1 hx2 ↦ Set.disjoint_left.mp hdisj hx1 hx2
      tauto
    have hg_lip :=
      abs_symmUnitDensity_sub_le hA'_meas hA_meas (a ⟨2 * iv + 1, by omega⟩ : AddCircle L)
    rw [hsd_eq, hK_vol, abs_le] at hg_lip
    have hg_mul : -2 * δ ^ 2 ≤
        δ * symmUnitDensity A' (a ⟨2 * iv + 1, by omega⟩ : AddCircle L) -
          δ * symmUnitDensity A (a ⟨2 * iv + 1, by omega⟩ : AddCircle L) := by
      nlinarith [hg_lip.1, hδ0]
    have h1 : δ * symmUnitDensity A' (a ⟨2 * iv + 1, by omega⟩ : AddCircle L) - 3 * δ ^ 2 ≤
        smallDiffMeasure A - smallDiffMeasure A' := by
      have h' := hpert.1
      rw [← hA_eq] at h'
      linarith
    have hlin' : -(δ * target) - 3 * δ ^ 2 ≤ smallDiffMeasure A' - smallDiffMeasure A := by
      have htmp : -1 * δ * target = -(δ * target) := by ring
      linarith
    dsimp only [g]
    rw [mul_sub] at *
    linarith
  exact le_antisymm h_le h_ge

/-- Claim 3.3 (`\label{claim:1}`): if $p_\star = (a, L) \in \mathrm{ConfigDomain}\ n$ minimizes
$\eta(A^{p'})$ over all $(a', L) \in \mathrm{ConfigDomain}\ n$ and satisfies strict interior
separation $0 < a_0 < a_1 < \dots < a_{2n-1} < L$, then at every endpoint $a_j$ ($j < 2n$),
$$g_{A^{p_\star}}(\pi_L(a_j)) = 1 + \frac{2\xi - 1}{W(\xi)},$$
where $\xi = \lambda(A^{p_\star}) / L$. -/
theorem claim1_symmUnitDensity_endpoint {n : ℕ} {L : ℝ} [Fact (0 < L)]
    {a : Fin (2 * n) → ℝ} (hp : (a, L) ∈ ConfigDomain n) (hstrict : StrictMono a)
    (ha0 : ∀ j, 0 < a j) (haL : ∀ j, a j < L)
    (hmin : ∀ a' : Fin (2 * n) → ℝ, (a', L) ∈ ConfigDomain n →
      smallDiffExcess L (configCircleSet L a) ≤ smallDiffExcess L (configCircleSet L a'))
    (j : Fin (2 * n)) :
    symmUnitDensity (configCircleSet L a) (a j : AddCircle L) =
      1 + (2 * (volume.real (configCircleSet L a) / L) - 1) /
        smallDiffWeight (volume.real (configCircleSet L a) / L) := by
  rcases Nat.even_or_odd j.val with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hm_lt : m < n := by omega
    have hj_eq : j = ⟨2 * m, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hj_eq]
    exact claim1_even_endpoint hp hstrict ha0 hmin m hm_lt
  · have hm_lt : m < n := by omega
    have hj_eq : j = ⟨2 * m + 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hj_eq]
    exact claim1_odd_endpoint hp hstrict haL hmin m hm_lt

end BoundaryStationarity

end Papers.arxiv_2410_23868
