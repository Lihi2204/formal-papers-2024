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

public import Papers.arxiv_2410_23868.CircleVariational

/-!
# Excess Nonnegativity on Finite Unions of Circle Intervals

Proves Proposition 3.2 (`\label{prop:32}`) of Antoniuk and Reiher (`arXiv:2410.23868`): for every
$L \ge 1$ and every finite union $A \subseteq \mathrm{AddCircle}\ L$ of circle intervals,
$$\eta(A) = \Phi(A) - (\xi + W(\xi) - 1)L \ge 0, \qquad \xi = \frac{\lambda(A)}{L}.$$

## Main declarations

* `smallDiffExcess_nonneg_of_iUnion_isCircleInterval`: $\eta_L(\bigcup_{i < n} I_i) \ge 0$ for any
  $n$ circle intervals $I_0, \dots, I_{n-1}$ on $\mathrm{AddCircle}\ L$ ($L \ge 1$).
* `smallDiffExcess_nonneg_of_isFiniteCircleIntervalUnion`: $\eta_L(A) \ge 0$ for every finite union
  $A$ of circle intervals on $\mathrm{AddCircle}\ L$ ($L \ge 1$).

## Source correspondence

Formalizes Proposition 3.2 (`\label{prop:32}`) of `main.tex`
(`arXiv:2410.23868`, lines 1017–1290) by induction on the number of intervals $n$, combining the
compactness of `ConfigDomain n`, continuity of $p \mapsto \eta(A^p)$, complementation symmetry,
endpoint reduction, Claim 3.3 (`claim1_symmUnitDensity_endpoint`), Claim 3.4
(`claim2_symmUnitDensity_mem`), Lemma 3.1 (`smallDiffExcess_nonneg_of_frontier_eq`), and Lemma 2.4
(`smallDiffExcess_nonneg_of_disjoint_union_of_large`).
-/

@[expose] public section

namespace Papers.arxiv_2410_23868

open MeasureTheory MeasureTheory.Measure Set AddCircle Function
open scoped ENNReal NNReal Pointwise symmDiff

/-! ### Merging intersecting circle intervals and basic excess values -/

private lemma isCircleInterval_union_of_not_disjoint {L : ℝ}
    {I₁ I₂ : Set (AddCircle L)} (hI₁ : IsCircleInterval I₁) (hI₂ : IsCircleInterval I₂)
    (hnd : ¬ Disjoint I₁ I₂) :
    IsCircleInterval (I₁ ∪ I₂) := by
  rw [Set.not_disjoint_iff] at hnd
  obtain ⟨x, hx₁, hx₂⟩ := hnd
  obtain ⟨J₁, hJ₁, rfl⟩ := hI₁
  obtain ⟨J₂, hJ₂, rfl⟩ := hI₂
  obtain ⟨s₁, hs₁, rfl⟩ := hx₁
  obtain ⟨s₂, hs₂, hs₂_eq⟩ := hx₂
  have hzero : ((s₂ - s₁ : ℝ) : AddCircle L) = 0 := by
    rw [AddCircle.coe_sub L, hs₂_eq, sub_self]
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff L).mp hzero
  rw [zsmul_eq_mul] at hk
  let J₂' : Set ℝ := (fun t : ℝ ↦ t - (k : ℝ) * L) '' J₂
  have hJ₂'_ord : J₂'.OrdConnected := by
    refine ⟨fun u hu v hv w hw ↦ ?_⟩
    obtain ⟨u₀, hu₀, rfl⟩ := hu
    obtain ⟨v₀, hv₀, rfl⟩ := hv
    refine ⟨w + (k : ℝ) * L, hJ₂.out hu₀ hv₀ ⟨by linarith [hw.1], by linarith [hw.2]⟩, ?_⟩
    ring
  have hJ₂'_img : ((↑) : ℝ → AddCircle L) '' J₂' = ((↑) : ℝ → AddCircle L) '' J₂ := by
    ext y
    simp only [J₂', mem_image]
    have hper : (((k : ℝ) * L : ℝ) : AddCircle L) = 0 :=
      (AddCircle.coe_eq_zero_iff L).mpr ⟨k, by simp [zsmul_eq_mul]⟩
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      refine ⟨t, ht, ?_⟩
      rw [AddCircle.coe_sub L, hper, sub_zero]
    · rintro ⟨t, ht, rfl⟩
      refine ⟨t - (k : ℝ) * L, ⟨t, ht, rfl⟩, ?_⟩
      rw [AddCircle.coe_sub L, hper, sub_zero]
  have hs₁_in_J₂' : s₁ ∈ J₂' := ⟨s₂, hs₂, by linarith⟩
  have hunion_ord : (J₁ ∪ J₂').OrdConnected := by
    refine ⟨fun u hu v hv w hw ↦ ?_⟩
    rcases hu with hu1 | hu2 <;> rcases hv with hv1 | hv2
    · exact Or.inl (hJ₁.out hu1 hv1 hw)
    · rcases le_or_gt w s₁ with hws | hsw
      · exact Or.inl (hJ₁.out hu1 hs₁ ⟨hw.1, hws⟩)
      · exact Or.inr (hJ₂'_ord.out hs₁_in_J₂' hv2 ⟨hsw.le, hw.2⟩)
    · rcases le_or_gt w s₁ with hws | hsw
      · exact Or.inr (hJ₂'_ord.out hu2 hs₁_in_J₂' ⟨hw.1, hws⟩)
      · exact Or.inl (hJ₁.out hs₁ hv1 ⟨hsw.le, hw.2⟩)
    · exact Or.inr (hJ₂'_ord.out hu2 hv2 hw)
  refine ⟨J₁ ∪ J₂', hunion_ord, ?_⟩
  rw [image_union, hJ₂'_img]

private lemma smallDiffExcess_univ {L : ℝ} [Fact (0 < L)] (hL : 1 ≤ L) :
    smallDiffExcess L (Set.univ : Set (AddCircle L)) = 0 := by
  have heq := smallDiffExcess_eq_of_partition hL MeasurableSet.univ MeasurableSet.empty
    (Set.disjoint_empty _) (union_empty _)
  rwa [smallDiffExcess_empty] at heq

private lemma false_of_strict_half_minimizer {m : ℕ} {L : ℝ} [Fact (0 < L)]
    {a : Fin (2 * (m + 1)) → ℝ} (hp : (a, L) ∈ ConfigDomain (m + 1))
    (hstrict : StrictMono a) (ha0 : ∀ j, 0 < a j) (haL : ∀ j, a j < L)
    (hvol_half : volume.real (configCircleSet L a) ≤ L / 2)
    (hex_lt : smallDiffExcess L (configCircleSet L a) < 0)
    (hmin : ∀ (a' : Fin (2 * (m + 1)) → ℝ) (L' : ℝ),
      (a', L') ∈ ConfigDomain (m + 1) → ∀ [Fact (0 < L')],
      smallDiffExcess L (configCircleSet L a) ≤ smallDiffExcess L' (configCircleSet L' a')) :
    False := by
  have hL1 : 1 ≤ L := hp.2.2.2.1
  have hL_pos : 0 < L := Fact.out
  let A := configCircleSet L a
  have hprops := strict_configCircleSet_properties hstrict ha0 haL
  have hvol_pos : 0 < volume.real A := by
    by_contra hle0
    have hvol0 : volume.real A = 0 := le_antisymm (not_lt.mp hle0) measureReal_nonneg
    have hmeas0 : volume A = 0 := by
      rw [measureReal_def] at hvol0
      exact ((ENNReal.toReal_eq_zero_iff _).mp hvol0).resolve_right (measure_ne_top _ _)
    have hae_emp : A =ᵐ[volume] (∅ : Set (AddCircle L)) :=
      ae_eq_set.mpr ⟨by simpa using hmeas0, by simp⟩
    have hex0 : smallDiffExcess L A = 0 := by
      rw [smallDiffExcess_congr_ae hae_emp, smallDiffExcess_empty]
    linarith
  have hL_le_12 : L ≤ 12 * ((m + 1 : ℕ) : ℝ) := by
    by_contra hgt12
    push Not at hgt12
    have hnonneg : 0 ≤ smallDiffExcess L A := by
      dsimp only [A]
      rw [configCircleSet_eq_iUnion]
      exact smallDiffExcess_nonneg_of_disjoint_union_of_large (by omega) hgt12.le
        (isCircleInterval_configCircleInterval L a) hprops.1
    linarith
  let ξ := volume.real A / L
  have hξ_mem : ξ ∈ Set.Ioc (0 : ℝ) (1 / 2) :=
    ⟨div_pos hvol_pos hL_pos, (div_le_iff₀ hL_pos).mpr (by linarith)⟩
  have hbdry : ∀ x ∈ frontier A,
      symmUnitDensity A x = 1 + (2 * ξ - 1) / smallDiffWeight ξ := by
    intro x hx
    obtain ⟨j, rfl⟩ := mem_iUnion.mp (hprops.2.2 hx)
    exact claim1_symmUnitDensity_endpoint hp hstrict ha0 haL
      (fun a' ha' ↦ hmin a' L ha') j
  have hint : ∀ x ∈ A, ξ / smallDiffWeight ξ ≤ symmUnitDensity A x :=
    fun x hx ↦ claim2_symmUnitDensity_mem hp hL_le_12 hmin hx
  have hnonneg : 0 ≤ smallDiffExcess L A := by
    have hvol_eq : volume.real (⋃ k : Fin (m + 1), configCircleInterval L a k) = ξ * L := by
      rw [← configCircleSet_eq_iUnion]
      dsimp only [A, ξ]
      exact (div_mul_cancel₀ _ hL_pos.ne').symm
    have hA_eq : A = ⋃ k : Fin (m + 1), configCircleInterval L a k :=
      configCircleSet_eq_iUnion L a
    rw [hA_eq] at hbdry hint ⊢
    exact smallDiffExcess_nonneg_of_frontier_eq hL1
      (isCircleInterval_configCircleInterval L a)
      hprops.1 hprops.2.1 hξ_mem hvol_eq hbdry hint
  linarith

/-! ### Induction on the number of circle intervals (Proposition 3.2) -/

/-- For every $L \ge 1$ and every family of $n$ circle intervals $I_0, \dots, I_{n-1}$ on
$\mathrm{AddCircle}\ L$, the excess $\eta_L(\bigcup_{i < n} I_i)$ is nonnegative. -/
theorem smallDiffExcess_nonneg_of_iUnion_isCircleInterval :
    ∀ (n : ℕ) {L : ℝ} [Fact (0 < L)],
      1 ≤ L → ∀ {I : Fin n → Set (AddCircle L)}, (∀ i, IsCircleInterval (I i)) →
      0 ≤ smallDiffExcess L (⋃ i, I i) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro L _ hL I hI
    rcases n with _ | m
    · have hemp : (⋃ i : Fin 0, I i) = ∅ := iUnion_of_empty _
      rw [hemp, smallDiffExcess_empty]
    · by_cases huniv : (⋃ i, I i) = Set.univ
      · rw [huniv, smallDiffExcess_univ hL]
      · by_cases hdisj : Pairwise (Disjoint on I)
        · rcases lt_or_ge (12 * ((m + 1 : ℕ) : ℝ) + 1) L with hL_huge | hL_bound
          · exact smallDiffExcess_nonneg_of_disjoint_union_of_large (by omega)
              (by linarith) hI hdisj
          · obtain ⟨c, a₀, ha₀_dom, ha₀_ae⟩ :=
              exists_configDomain_ae_eq hL hL_bound hI huniv
            have hex_init : smallDiffExcess L (⋃ i, I i) =
                smallDiffExcess L (configCircleSet L a₀) := by
              rw [← smallDiffExcess_vadd c (⋃ i, I i)]
              exact smallDiffExcess_congr_ae ha₀_ae
            rw [hex_init]
            by_contra hlt_zero
            push Not at hlt_zero
            let excessFn : (Fin (2 * (m + 1)) → ℝ) × ℝ → ℝ := fun p ↦
              if h : 0 < p.2 then
                have : Fact (0 < p.2) := ⟨h⟩
                smallDiffExcess p.2 (configCircleSet p.2 p.1)
              else 0
            have hL_pos : 0 < L := Fact.out
            have hex_a₀ : excessFn (a₀, L) = smallDiffExcess L (configCircleSet L a₀) := by
              simp only [excessFn, hL_pos, ↓reduceDIte]
            obtain ⟨p_star, hp_star_mem, hp_star_min⟩ :=
              (isCompact_configDomain (m + 1)).exists_isMinOn ⟨(a₀, L), ha₀_dom⟩
                (continuousOn_smallDiffExcess_configCircleSet (m + 1))
            rw [isMinOn_iff] at hp_star_min
            let L_star := p_star.2
            have hL_star1 : 1 ≤ L_star := hp_star_mem.2.2.2.1
            have hL_star_pos : 0 < L_star := by linarith
            have : Fact (0 < L_star) := ⟨hL_star_pos⟩
            have hex_star_lt : smallDiffExcess L_star (configCircleSet L_star p_star.1) < 0 := by
              have hle := hp_star_min (a₀, L) ha₀_dom
              dsimp only [excessFn] at hle
              split_ifs at hle
              · exact lt_of_le_of_lt hle hlt_zero
              · linarith
            have hmin_all : ∀ (a' : Fin (2 * (m + 1)) → ℝ) (L' : ℝ),
                (a', L') ∈ ConfigDomain (m + 1) → ∀ [Fact (0 < L')],
                smallDiffExcess L_star (configCircleSet L_star p_star.1) ≤
                  smallDiffExcess L' (configCircleSet L' a') := by
              intro a' L' hp' _
              have hL'_pos : 0 < L' := Fact.out
              have hle := hp_star_min (a', L') hp'
              dsimp only [excessFn] at hle
              split_ifs at hle
              · exact hle
              · linarith
            obtain ⟨a_half, ha_half_dom, hex_half_eq, hvol_half⟩ :
                ∃ a_half : Fin (2 * (m + 1)) → ℝ,
                  (a_half, L_star) ∈ ConfigDomain (m + 1) ∧
                  smallDiffExcess L_star (configCircleSet L_star a_half) =
                    smallDiffExcess L_star (configCircleSet L_star p_star.1) ∧
                  volume.real (configCircleSet L_star a_half) ≤ L_star / 2 := by
              rcases le_or_gt (volume.real (configCircleSet L_star p_star.1)) (L_star / 2) with
                hle | hgt
              · exact ⟨p_star.1, hp_star_mem, rfl, hle⟩
              · obtain ⟨a_c, ha_c_dom, hex_c, hvol_c⟩ :=
                  exists_compl_configDomain (by omega : 1 ≤ m + 1) hp_star_mem
                exact ⟨a_c, ha_c_dom, hex_c, by linarith⟩
            by_cases hstrict :
                StrictMono a_half ∧ (∀ j, 0 < a_half j) ∧ (∀ j, a_half j < L_star)
            · exact false_of_strict_half_minimizer ha_half_dom hstrict.1 hstrict.2.1 hstrict.2.2
                hvol_half (by linarith) fun a' L' hp' _ ↦
                  (hex_half_eq.symm ▸ hmin_all a' L' hp')
            · rcases exists_reduction_of_not_strict_endpoints ha_half_dom hstrict with
                huniv' | ⟨I', hI', hae'⟩ |
                  ⟨a', ha'_dom, ha'_strict, ha'0, ha'L, hex'_eq, hvol'_eq⟩
              · have hex0 : smallDiffExcess L_star (configCircleSet L_star a_half) = 0 := by
                  rw [huniv', smallDiffExcess_univ hL_star1]
                linarith
              · have hnonneg : 0 ≤ smallDiffExcess L_star (configCircleSet L_star a_half) := by
                  rw [smallDiffExcess_congr_ae hae']
                  exact ih m (Nat.lt_succ_self m) hL_star1 hI'
                linarith
              · exact false_of_strict_half_minimizer ha'_dom ha'_strict ha'0 ha'L
                  (hvol'_eq ▸ hvol_half) (by linarith) fun a'' L'' hp'' _ ↦
                    ((hex'_eq.trans hex_half_eq).symm ▸ hmin_all a'' L'' hp'')
        · unfold Pairwise at hdisj
          push Not at hdisj
          obtain ⟨i, j, hij, hnd⟩ := hdisj
          let merged : Set (AddCircle L) := I i ∪ I j
          have hmerged : IsCircleInterval merged :=
            isCircleInterval_union_of_not_disjoint (hI i) (hI j) hnd
          let f : Fin (m + 1) → Fin m := fun k ↦
            if hk : k.val < j.val then ⟨k.val, by omega⟩
            else if hk' : j.val < k.val then ⟨k.val - 1, by omega⟩
            else if hi : i.val < j.val then ⟨i.val, by omega⟩
            else ⟨i.val - 1, by omega⟩
          have hsucc_fi : j.succAbove (f i) = i := by
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
            · have hfi : f i = ⟨i.val, by omega⟩ := by
                dsimp only [f]; split_ifs <;> exact Fin.ext (by omega)
              rw [hfi, Fin.succAbove_of_castSucc_lt j _ (by simp [Fin.lt_def, hlt])]
              ext; rfl
            · have hfi : f i = ⟨i.val - 1, by omega⟩ := by
                dsimp only [f]; split_ifs <;> exact Fin.ext (by omega)
              rw [hfi, Fin.succAbove_of_le_castSucc j _ (by simp [Fin.le_def]; omega)]
              ext; dsimp; omega
          let J : Fin m → Set (AddCircle L) := fun r ↦
            if r = f i then merged else I (j.succAbove r)
          have hJ_int : ∀ r, IsCircleInterval (J r) := by
            intro r; dsimp only [J]; split_ifs
            · exact hmerged
            · exact hI _
          have hunion_eq : (⋃ k, I k) = ⋃ r, J r := by
            ext x
            simp only [mem_iUnion, J, merged]
            constructor
            · rintro ⟨k, hkx⟩
              by_cases hkj : k = j
              · subst hkj
                refine ⟨f i, ?_⟩
                simp only [↓reduceIte, mem_union]
                exact Or.inr hkx
              · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hkj
                by_cases hri : r = f i
                · refine ⟨f i, ?_⟩
                  simp only [↓reduceIte, mem_union]
                  rw [hri, hsucc_fi] at hkx
                  exact Or.inl hkx
                · refine ⟨r, ?_⟩
                  simp only [hri, ↓reduceIte]
                  exact hkx
            · rintro ⟨r, hxr⟩
              split_ifs at hxr with hri
              · rcases hxr with hxi | hxj
                · exact ⟨i, hxi⟩
                · exact ⟨j, hxj⟩
              · exact ⟨j.succAbove r, hxr⟩
          rw [hunion_eq]
          exact ih m (Nat.lt_succ_self m) hL hJ_int

/-- Proposition 3.2 (`\label{prop:32}`): for every $L \ge 1$ and every finite union
$A \subseteq \mathrm{AddCircle}\ L$ of circle intervals, $\eta_L(A) \ge 0$. -/
theorem smallDiffExcess_nonneg_of_isFiniteCircleIntervalUnion {L : ℝ} [Fact (0 < L)]
    (hL : 1 ≤ L) {A : Set (AddCircle L)} (hA : IsFiniteCircleIntervalUnion A) :
    0 ≤ smallDiffExcess L A := by
  obtain ⟨n, I, hI, rfl⟩ := hA
  exact smallDiffExcess_nonneg_of_iUnion_isCircleInterval n hL hI

end Papers.arxiv_2410_23868
