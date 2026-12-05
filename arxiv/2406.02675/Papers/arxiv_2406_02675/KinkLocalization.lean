module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masataka Watanabe, "On perturbation around
   closed exclusion processes", arXiv:2406.02675 (v1), https://arxiv.org/abs/2406.02675v1, DOI:
   https://doi.org/10.21468/SciPostPhys.17.3.092. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_02675.PerturbationExpansion
public import Papers.arxiv_2406_02675.PhaseDiagram

/-!
# Open ASEP Density Limits, Closed ASEP Kink Localization, and Eq. (4.26) (`arXiv:2406.02675v1`)

Direct thermodynamic-limit theorems for the open ASEP (Section 4.1, eqs. (4.19)--(4.21)),
exponential kink-localization bounds for the closed ASEP Bethe-ansatz stationary state for all
$0 \le q < 1$, and strict positivity plus $O(L^{-1})$ consecutive sector-weight ratio asymptotics
for the open ASEP with Langmuir kinetics (Section 4.2, eq. (4.26)):

- Direct `siteOccupation` limits for the $q = 0$ open ASEP across the low-density, coexistence,
  and high-density phases (both boundary layers and bulk).
- Exponential kink-localization bounds `siteOccupation_closedASEPStationary_le` and
  `one_sub_siteOccupation_closedASEPStationary_le`, plus particle-hole reflection symmetry
  `one_sub_siteOccupation_closedASEPStationary`, for all $0 \le q < 1$.
- Strict positivity of open ASEP-LK sector weights (`openASEPLK_sectorWeight_pos`,
  `openASEPLK_sectorWeight_pos_of_pos`), exact thermodynamic limit of the consecutive weight ratio
  `tendsto_openASEPLK_weight_stepRatio`, and its $+ O(L^{-1})$ asymptotic expansion
  `openASEPLK_weight_stepRatio_sub_isBigO` (eq. (4.26)).
-/

namespace Papers.arxiv_2406_02675

public section

/-! ### Section 4.1: Direct `siteOccupation` thermodynamic limits for the open ASEP at $q = 0$ -/

/-- Direct thermodynamic limit of the single-site particle number density $\langle \tau_i \rangle$
of the $q = 0$ open ASEP in the low-density phase ($0 \le \alpha < \beta$) at fixed distance
$k \ge 1$ from the right boundary: $\langle \tau_{L - k + 1} \rangle \to (\alpha / \beta)^k$
(Section 4.1, eq. (4.19)). -/
theorem tendsto_siteOccupation_openASEP_zero_lowDensity_boundary {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hαβ : α < β) {k : ℕ} (hk : 1 ≤ k) :
    Filter.Tendsto
      (fun L : ℕ ↦
        siteOccupation (⟨L + 1, by omega⟩ : Fin (L + k + 1))
          (leadingStationaryState (L + k + 1) (closedASEPStationary (L + k + 1) 0)
            (openASEPLKAlpha (L + k + 1) α 0 0) (openASEPLKBeta (L + k + 1) 0 0 β)))
      Filter.atTop (nhds ((α / β) ^ k)) := by
  have hr0 : 0 ≤ α / β := div_nonneg hα hβ.le
  have hr1 : α / β < 1 := (div_lt_one hβ).mpr hαβ
  have hlim :=
    (tendsto_openASEPDensityZero_lowDensity_boundary hr0 hr1 k).comp
      (Filter.tendsto_add_atTop_nat (k + 1))
  refine hlim.congr fun L ↦ ?_
  dsimp only [Function.comp_apply]
  rw [siteOccupation_openASEP_zero (by omega) hβ.ne' hr1.ne]
  have hsub : L + k + 1 - (L + 1) = k := by omega
  have hadd : L + (k + 1) + 1 = L + k + 1 + 1 := by omega
  rw [hsub, hadd]

/-- Direct thermodynamic limit of the single-site particle number density $\langle \tau_i \rangle$
of the $q = 0$ open ASEP in the low-density phase ($0 \le \alpha < \beta$) in the bulk
($L - i(L) \to \infty$): $\langle \tau_{i(L)} \rangle \to 0$ (Section 4.1, eq. (4.19)). -/
theorem tendsto_siteOccupation_openASEP_zero_lowDensity_bulk {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hαβ : α < β) {site : ∀ L : ℕ, Fin (L + 2)}
    (hbulk : Filter.Tendsto (fun L : ℕ ↦ (L + 2) - (site L).1) Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun L : ℕ ↦
        siteOccupation (site L)
          (leadingStationaryState (L + 2) (closedASEPStationary (L + 2) 0)
            (openASEPLKAlpha (L + 2) α 0 0) (openASEPLKBeta (L + 2) 0 0 β)))
      Filter.atTop (nhds 0) := by
  have hr0 : 0 ≤ α / β := div_nonneg hα hβ.le
  have hr1 : α / β < 1 := (div_lt_one hβ).mpr hαβ
  have hpow1 : Filter.Tendsto (fun L : ℕ ↦ (α / β) ^ ((L + 2) - (site L).1))
      Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp hbulk
  have hpow2 : Filter.Tendsto (fun L : ℕ ↦ (α / β) ^ (L + 2 + 1))
      Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp (Filter.tendsto_add_atTop_nat 3)
  have hlim : Filter.Tendsto
      (fun L : ℕ ↦ ((α / β) ^ ((L + 2) - (site L).1) - (α / β) ^ (L + 2 + 1)) /
        (1 - (α / β) ^ (L + 2 + 1))) Filter.atTop (nhds 0) := by
    have hq := (hpow1.sub hpow2).div ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow2) (by norm_num)
    rwa [sub_self, sub_zero, zero_div] at hq
  refine hlim.congr fun L ↦ ?_
  rw [siteOccupation_openASEP_zero (by omega) hβ.ne' hr1.ne]

/-- Direct thermodynamic limit of the single-site particle number density $\langle \tau_i \rangle$
of the $q = 0$ open ASEP on the coexistence line ($\alpha = \beta > 0$) along any macroscopic
coordinate $(i(L) + 1) / (L + 1) \to x$: $\langle \tau_{i(L)} \rangle \to x$
(Section 4.1, eq. (4.20)). -/
theorem tendsto_siteOccupation_openASEP_zero_coexistence {α β x : ℝ}
    (hβ : 0 < β) (hαβ : α = β) {site : ∀ L : ℕ, Fin (L + 2)}
    (hx : Filter.Tendsto (fun L : ℕ ↦ (((site L).1 + 1 : ℕ) : ℝ) / ((L + 3 : ℕ) : ℝ))
      Filter.atTop (nhds x)) :
    Filter.Tendsto
      (fun L : ℕ ↦
        siteOccupation (site L)
          (leadingStationaryState (L + 2) (closedASEPStationary (L + 2) 0)
            (openASEPLKAlpha (L + 2) α 0 0) (openASEPLKBeta (L + 2) 0 0 β)))
      Filter.atTop (nhds x) := by
  have hr : α / β = 1 := by rw [hαβ, div_self hβ.ne']
  refine hx.congr fun L ↦ ?_
  rw [siteOccupation_openASEP_zero_of_eq (by omega) hβ.ne' hr]

/-- Direct thermodynamic limit of the single-site particle number density $\langle \tau_i \rangle$
of the $q = 0$ open ASEP in the high-density phase ($0 < \beta < \alpha$) at a fixed 1-indexed
site $m \ge 1$ from the left boundary: $\langle \tau_m \rangle \to 1 - (\alpha / \beta)^{-m}$
(Section 4.1, eq. (4.21)). -/
theorem tendsto_siteOccupation_openASEP_zero_highDensity_boundary {α β : ℝ}
    (hβ : 0 < β) (hβα : β < α) {m : ℕ} (hm : 1 ≤ m) :
    Filter.Tendsto
      (fun L : ℕ ↦
        siteOccupation (⟨m - 1, by omega⟩ : Fin (L + m + 1))
          (leadingStationaryState (L + m + 1) (closedASEPStationary (L + m + 1) 0)
            (openASEPLKAlpha (L + m + 1) α 0 0) (openASEPLKBeta (L + m + 1) 0 0 β)))
      Filter.atTop (nhds (1 - (α / β) ^ (-(m : ℤ)))) := by
  have hr1 : 1 < α / β := (one_lt_div hβ).mpr hβα
  have hlim :=
    (tendsto_openASEPDensityZero_highDensity_boundary hr1 m hm).comp
      (Filter.tendsto_add_atTop_nat (m + 1))
  refine hlim.congr fun L ↦ ?_
  dsimp only [Function.comp_apply]
  rw [siteOccupation_openASEP_zero (by omega) hβ.ne' hr1.ne']
  have h1 : L + (m + 1) - (m - 1) = L + m + 1 - (m - 1) := by omega
  have h2 : L + (m + 1) + 1 = L + m + 1 + 1 := by omega
  rw [h1, h2]

/-- Direct thermodynamic limit of the single-site particle number density $\langle \tau_i \rangle$
of the $q = 0$ open ASEP in the high-density phase ($0 < \beta < \alpha$) in the bulk
($i(L) \to \infty$): $\langle \tau_{i(L)} \rangle \to 1$ (Section 4.1, eq. (4.21)). -/
theorem tendsto_siteOccupation_openASEP_zero_highDensity_bulk {α β : ℝ}
    (hβ : 0 < β) (hβα : β < α) {site : ∀ L : ℕ, Fin (L + 2)}
    (hbulk : Filter.Tendsto (fun L : ℕ ↦ (site L).1) Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun L : ℕ ↦
        siteOccupation (site L)
          (leadingStationaryState (L + 2) (closedASEPStationary (L + 2) 0)
            (openASEPLKAlpha (L + 2) α 0 0) (openASEPLKBeta (L + 2) 0 0 β)))
      Filter.atTop (nhds 1) := by
  have hr1 : 1 < α / β := (one_lt_div hβ).mpr hβα
  have hr0 : 0 < α / β := zero_lt_one.trans hr1
  have hrinv0 : 0 ≤ (α / β)⁻¹ := inv_nonneg.mpr hr0.le
  have hrinv1 : (α / β)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr1
  have hpow1 : Filter.Tendsto (fun L : ℕ ↦ ((α / β)⁻¹) ^ ((site L).1 + 1))
      Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hrinv0 hrinv1).comp
      ((Filter.tendsto_add_atTop_nat 1).comp hbulk)
  have hpow2 : Filter.Tendsto (fun L : ℕ ↦ ((α / β)⁻¹) ^ (L + 2 + 1))
      Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hrinv0 hrinv1).comp (Filter.tendsto_add_atTop_nat 3)
  have hlim : Filter.Tendsto
      (fun L : ℕ ↦ (1 - ((α / β)⁻¹) ^ ((site L).1 + 1)) / (1 - ((α / β)⁻¹) ^ (L + 2 + 1)))
      Filter.atTop (nhds 1) := by
    have hq := ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow1).div
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow2) (by norm_num)
    rwa [sub_zero, div_one] at hq
  refine hlim.congr fun L ↦ ?_
  rw [siteOccupation_openASEP_zero (by omega) hβ.ne' hr1.ne']
  have hL1 : L + 2 + 1 = ((L + 2) - (site L).1) + ((site L).1 + 1) := by
    have hlt := (site L).2; omega
  have hr_ne : α / β ≠ 0 := hr0.ne'
  have hrm : ((α / β)⁻¹) ^ ((site L).1 + 1) * (α / β) ^ (L + 2 + 1) =
      (α / β) ^ ((L + 2) - (site L).1) := by
    rw [hL1, pow_add (α / β) ((L + 2) - (site L).1) ((site L).1 + 1),
      mul_comm ((α / β) ^ ((L + 2) - (site L).1)), ← mul_assoc, ← mul_pow,
      inv_mul_cancel₀ hr_ne, one_pow, one_mul]
  have hrL : ((α / β)⁻¹) ^ (L + 2 + 1) * (α / β) ^ (L + 2 + 1) = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hr_ne, one_pow]
  have hne : -(α / β) ^ (L + 2 + 1) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ hr_ne)
  have hnum_eq :
      (1 - ((α / β)⁻¹) ^ ((site L).1 + 1)) * (-(α / β) ^ (L + 2 + 1)) =
        (α / β) ^ ((L + 2) - (site L).1) - (α / β) ^ (L + 2 + 1) := by
    calc
      (1 - ((α / β)⁻¹) ^ ((site L).1 + 1)) * (-(α / β) ^ (L + 2 + 1))
        = ((α / β)⁻¹) ^ ((site L).1 + 1) * (α / β) ^ (L + 2 + 1) -
            (α / β) ^ (L + 2 + 1) := by ring
      _ = (α / β) ^ ((L + 2) - (site L).1) - (α / β) ^ (L + 2 + 1) := by rw [hrm]
  have hden_eq :
      (1 - ((α / β)⁻¹) ^ (L + 2 + 1)) * (-(α / β) ^ (L + 2 + 1)) =
        1 - (α / β) ^ (L + 2 + 1) := by
    calc
      (1 - ((α / β)⁻¹) ^ (L + 2 + 1)) * (-(α / β) ^ (L + 2 + 1))
        = ((α / β)⁻¹) ^ (L + 2 + 1) * (α / β) ^ (L + 2 + 1) - (α / β) ^ (L + 2 + 1) := by ring
      _ = 1 - (α / β) ^ (L + 2 + 1) := by rw [hrL]
  rw [← hnum_eq, ← hden_eq, mul_div_mul_right _ _ hne]

/-! ### Exponential kink-localization bounds for the closed ASEP for all $0 \le q < 1$ -/

private theorem card_choose_two_le_sum_nat (A : Finset ℕ) :
    A.card.choose 2 ≤ ∑ x ∈ A, x := by
  induction A using Finset.induction_on_max with
  | empty => simp
  | insert m A hmax ih =>
    have hm_not : m ∉ A := fun hm ↦ lt_irrefl m (hmax m hm)
    have hsub : A ⊆ Finset.range m := fun x hx ↦ Finset.mem_range.mpr (hmax x hx)
    have hcard_le : A.card ≤ m := (Finset.card_le_card hsub).trans (by simp)
    rw [Finset.card_insert_of_notMem hm_not, Finset.sum_insert hm_not, Nat.choose_succ_succ,
      Nat.choose_one_right]
    change A.card + A.card.choose 2 ≤ m + ∑ x ∈ A, x
    omega

private theorem card_choose_two_le_sum_rev {L : ℕ} (s : Finset (Fin L)) :
    s.card.choose 2 ≤ ∑ j ∈ s, (L - 1 - j.1) := by
  have hinj : Set.InjOn (fun j : Fin L ↦ L - 1 - j.1) (s : Set (Fin L)) := by
    intro a _ b _ hab
    dsimp only at hab
    have ha := a.2; have hb := b.2
    exact Fin.ext (by omega)
  have hcard : (s.image (fun j : Fin L ↦ L - 1 - j.1)).card = s.card :=
    Finset.card_image_of_injOn hinj
  have hsum : (∑ x ∈ s.image (fun j : Fin L ↦ L - 1 - j.1), x) = ∑ j ∈ s, (L - 1 - j.1) :=
    Finset.sum_image hinj
  rw [← hcard, ← hsum]
  exact card_choose_two_le_sum_nat _

private def shiftDropMin {L : ℕ} (hL : 1 ≤ L) (x₀ : Fin L) (s : Finset (Fin L)) :
    Finset (Fin L) :=
  insert ⟨L - 1, by omega⟩
    ((s.erase x₀).image (fun j : Fin L ↦ ⟨j.1 - 1, by have := j.2; omega⟩))

private theorem shiftDropMin_mem_sectorFinset {L N : ℕ} (hL : 1 ≤ L) {x₀ : Fin L}
    {s : Finset (Fin L)} (hs : s ∈ sectorFinset L N) (hx₀ : x₀ ∈ s)
    (hmin : ∀ j ∈ s, x₀ ≤ j) :
    shiftDropMin hL x₀ s ∈ sectorFinset L N := by
  rw [mem_sectorFinset] at hs ⊢
  have hnotmem : (⟨L - 1, by omega⟩ : Fin L) ∉
      (s.erase x₀).image (fun j : Fin L ↦ ⟨j.1 - 1, by have := j.2; omega⟩) := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨j, hj, hjeq⟩
    have hj_lt : j.1 < L := j.2
    have hj_gt : x₀.1 < j.1 := lt_of_le_of_ne (hmin j (Finset.mem_of_mem_erase hj))
      (fun h ↦ (Finset.ne_of_mem_erase hj) (Fin.ext h.symm))
    have heq : j.1 - 1 = L - 1 := congrArg Fin.val hjeq
    omega
  have hinj : Set.InjOn (fun j : Fin L ↦ (⟨j.1 - 1, by have := j.2; omega⟩ : Fin L))
      (s.erase x₀ : Set (Fin L)) := by
    intro a ha b hb hab
    have ha_gt : x₀.1 < a.1 := lt_of_le_of_ne (hmin a (Finset.mem_of_mem_erase ha))
      (fun h ↦ (Finset.ne_of_mem_erase ha) (Fin.ext h.symm))
    have hb_gt : x₀.1 < b.1 := lt_of_le_of_ne (hmin b (Finset.mem_of_mem_erase hb))
      (fun h ↦ (Finset.ne_of_mem_erase hb) (Fin.ext h.symm))
    have heq : a.1 - 1 = b.1 - 1 := congrArg Fin.val hab
    exact Fin.ext (by omega)
  rw [shiftDropMin, Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injOn hinj,
    Finset.card_erase_of_mem hx₀]
  have hNpos : 1 ≤ N := by
    rw [← hs]; exact Finset.card_pos.mpr ⟨x₀, hx₀⟩
  omega

private theorem shiftDropMin_inj {L : ℕ} (hL : 1 ≤ L) (x₀ : Fin L)
    {s t : Finset (Fin L)} (hsx : x₀ ∈ s) (htx : x₀ ∈ t)
    (hsmin : ∀ j ∈ s, x₀ ≤ j) (htmin : ∀ j ∈ t, x₀ ≤ j)
    (heq : shiftDropMin hL x₀ s = shiftDropMin hL x₀ t) : s = t := by
  have hnotmem_s : (⟨L - 1, by omega⟩ : Fin L) ∉
      (s.erase x₀).image (fun j : Fin L ↦ ⟨j.1 - 1, by have := j.2; omega⟩) := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨j, hj, hjeq⟩
    have hj_lt := j.2
    have hj_gt : x₀.1 < j.1 := lt_of_le_of_ne (hsmin j (Finset.mem_of_mem_erase hj))
      (fun h ↦ (Finset.ne_of_mem_erase hj) (Fin.ext h.symm))
    have hval : j.1 - 1 = L - 1 := congrArg Fin.val hjeq
    omega
  have hnotmem_t : (⟨L - 1, by omega⟩ : Fin L) ∉
      (t.erase x₀).image (fun j : Fin L ↦ ⟨j.1 - 1, by have := j.2; omega⟩) := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨j, hj, hjeq⟩
    have hj_lt := j.2
    have hj_gt : x₀.1 < j.1 := lt_of_le_of_ne (htmin j (Finset.mem_of_mem_erase hj))
      (fun h ↦ (Finset.ne_of_mem_erase hj) (Fin.ext h.symm))
    have hval : j.1 - 1 = L - 1 := congrArg Fin.val hjeq
    omega
  have himg_eq :
      (s.erase x₀).image (fun j : Fin L ↦ (⟨j.1 - 1, by have := j.2; omega⟩ : Fin L)) =
        (t.erase x₀).image (fun j : Fin L ↦ (⟨j.1 - 1, by have := j.2; omega⟩ : Fin L)) := by
    have h1 := congrArg (fun u ↦ u.erase (⟨L - 1, by omega⟩ : Fin L)) heq
    simpa [shiftDropMin, Finset.erase_insert hnotmem_s, Finset.erase_insert hnotmem_t] using h1
  ext j
  by_cases hj : j = x₀
  · subst hj; exact ⟨fun _ ↦ htx, fun _ ↦ hsx⟩
  · constructor
    · intro hjs
      have hje : j ∈ s.erase x₀ := Finset.mem_erase.mpr ⟨hj, hjs⟩
      have hj_gt : x₀.1 < j.1 := lt_of_le_of_ne (hsmin j hjs) (fun h ↦ hj (Fin.ext h.symm))
      have hmem : (⟨j.1 - 1, by have := j.2; omega⟩ : Fin L) ∈
          (t.erase x₀).image (fun k : Fin L ↦ (⟨k.1 - 1, by have := k.2; omega⟩ : Fin L)) := by
        rw [← himg_eq]; exact Finset.mem_image_of_mem _ hje
      rcases Finset.mem_image.mp hmem with ⟨k, hkt, hkeq⟩
      have hk_gt : x₀.1 < k.1 := lt_of_le_of_ne (htmin k (Finset.mem_of_mem_erase hkt))
        (fun h ↦ (Finset.ne_of_mem_erase hkt) (Fin.ext h.symm))
      have hval : k.1 - 1 = j.1 - 1 := congrArg Fin.val hkeq
      have hjk : j = k := Fin.ext (by omega)
      rw [hjk]; exact Finset.mem_of_mem_erase hkt
    · intro hjt
      have hje : j ∈ t.erase x₀ := Finset.mem_erase.mpr ⟨hj, hjt⟩
      have hj_gt : x₀.1 < j.1 := lt_of_le_of_ne (htmin j hjt) (fun h ↦ hj (Fin.ext h.symm))
      have hmem : (⟨j.1 - 1, by have := j.2; omega⟩ : Fin L) ∈
          (s.erase x₀).image (fun k : Fin L ↦ (⟨k.1 - 1, by have := k.2; omega⟩ : Fin L)) := by
        rw [himg_eq]; exact Finset.mem_image_of_mem _ hje
      rcases Finset.mem_image.mp hmem with ⟨k, hks, hkeq⟩
      have hk_gt : x₀.1 < k.1 := lt_of_le_of_ne (hsmin k (Finset.mem_of_mem_erase hks))
        (fun h ↦ (Finset.ne_of_mem_erase hks) (Fin.ext h.symm))
      have hval : k.1 - 1 = j.1 - 1 := congrArg Fin.val hkeq
      have hjk : j = k := Fin.ext (by omega)
      rw [hjk]; exact Finset.mem_of_mem_erase hks

private theorem asepExponent_eq_shiftDropMin_add {L N : ℕ} (hL : 1 ≤ L) {x₀ : Fin L}
    {s : Finset (Fin L)} (hs : s ∈ sectorFinset L N) (hx₀ : x₀ ∈ s)
    (hmin : ∀ j ∈ s, x₀ ≤ j) :
    asepExponent L s = asepExponent L (shiftDropMin hL x₀ s) + (L - N - x₀.1) := by
  have hs_card : s.card = N := mem_sectorFinset.mp hs
  have ht_card : (shiftDropMin hL x₀ s).card = N :=
    mem_sectorFinset.mp (shiftDropMin_mem_sectorFinset hL hs hx₀ hmin)
  have hnotmem : (⟨L - 1, by omega⟩ : Fin L) ∉
      (s.erase x₀).image (fun j : Fin L ↦ ⟨j.1 - 1, by have := j.2; omega⟩) := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨j, hj, hjeq⟩
    have hj_lt := j.2
    have hj_gt : x₀.1 < j.1 := lt_of_le_of_ne (hmin j (Finset.mem_of_mem_erase hj))
      (fun h ↦ (Finset.ne_of_mem_erase hj) (Fin.ext h.symm))
    have hval : j.1 - 1 = L - 1 := congrArg Fin.val hjeq
    omega
  have hinj : Set.InjOn (fun j : Fin L ↦ (⟨j.1 - 1, by have := j.2; omega⟩ : Fin L))
      (s.erase x₀ : Set (Fin L)) := by
    intro a ha b hb hab
    have ha_gt : x₀.1 < a.1 := lt_of_le_of_ne (hmin a (Finset.mem_of_mem_erase ha))
      (fun h ↦ (Finset.ne_of_mem_erase ha) (Fin.ext h.symm))
    have hb_gt : x₀.1 < b.1 := lt_of_le_of_ne (hmin b (Finset.mem_of_mem_erase hb))
      (fun h ↦ (Finset.ne_of_mem_erase hb) (Fin.ext h.symm))
    have hval : a.1 - 1 = b.1 - 1 := congrArg Fin.val hab
    exact Fin.ext (by omega)
  have hsum_t :
      (∑ j ∈ shiftDropMin hL x₀ s, (L - 1 - j.1)) =
        (∑ j ∈ s.erase x₀, (L - 1 - j.1)) + (N - 1) := by
    rw [shiftDropMin, Finset.sum_insert hnotmem, Nat.sub_self, zero_add,
      Finset.sum_image hinj]
    have hpt : ∑ j ∈ s.erase x₀, (L - 1 - (j.1 - 1)) =
        ∑ j ∈ s.erase x₀, ((L - 1 - j.1) + 1) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt := j.2
      have hj_gt : x₀.1 < j.1 := lt_of_le_of_ne (hmin j (Finset.mem_of_mem_erase hj))
        (fun h ↦ (Finset.ne_of_mem_erase hj) (Fin.ext h.symm))
      omega
    rw [hpt, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_erase_of_mem hx₀, hs_card]
  have hsum_s :
      (∑ j ∈ s, (L - 1 - j.1)) = (L - 1 - x₀.1) + ∑ j ∈ s.erase x₀, (L - 1 - j.1) := by
    rw [← Finset.add_sum_erase _ _ hx₀]
  have hx₀_le : x₀.1 + N ≤ L := by
    have hsub : s ⊆ Finset.univ.filter (fun j : Fin L ↦ x₀.1 ≤ j.1) := fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hmin j hj⟩
    have hcard_le := Finset.card_le_card hsub
    have hfilt_card : (Finset.univ.filter (fun j : Fin L ↦ x₀.1 ≤ j.1)).card = L - x₀.1 := by
      have heq : (Finset.univ.filter (fun j : Fin L ↦ x₀.1 ≤ j.1)).card =
          (Finset.Ico x₀.1 L).card := by
        refine Finset.card_bij (fun j _ ↦ j.1) ?_ ?_ ?_
        · intro j hj
          rw [Finset.mem_filter] at hj
          exact Finset.mem_Ico.mpr ⟨hj.2, j.2⟩
        · intro a _ b _ h; exact Fin.ext h
        · intro k hk
          rw [Finset.mem_Ico] at hk
          exact ⟨⟨k, hk.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.1⟩, rfl⟩
      rw [heq, Nat.card_Ico]
    rw [hs_card, hfilt_card] at hcard_le
    have := x₀.2; omega
  have hNpos : 1 ≤ N := by rw [← hs_card]; exact Finset.card_pos.mpr ⟨x₀, hx₀⟩
  have htri_le : N.choose 2 ≤ ∑ j ∈ shiftDropMin hL x₀ s, (L - 1 - j.1) := by
    have hge := card_choose_two_le_sum_rev (shiftDropMin hL x₀ s)
    rwa [ht_card] at hge
  rw [asepExponent_def, asepExponent_def, hs_card, ht_card]
  omega

/-- Exponential decay of the single-site occupation expectation $\langle \tau_i \rangle_{S_N}$ to
the left of the closed-ASEP kink ($i < L - N$) for all $0 \le q < 1$:
$\langle \tau_i \rangle_{S_N} \le q^{L - N - i} / (1 - q)$. -/
theorem siteOccupation_closedASEPStationary_le {L N : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (i : Fin L) (hi : i.1 < L - N) :
    siteOccupation i (closedASEPStationary L q N) ≤ q ^ (L - N - i.1) / (1 - q) := by
  have hL : 1 ≤ L := by have := i.2; omega
  have hNL : N ≤ L := by omega
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hqB_pos : 0 < QAnalogue.qBinom q L N := qBinom_pos_of_nonneg hq0 hNL
  have hocc_eq :
      siteOccupation i (closedASEPStationary L q N) =
        (∑ s ∈ (sectorFinset L N).filter (fun s ↦ i ∈ s), asepUnnormWeight L q s) /
          QAnalogue.qBinom q L N := by
    rw [siteOccupation_def, div_eq_inv_mul, Finset.mul_sum]
    have hsub : (sectorFinset L N).filter (fun s ↦ i ∈ s) ⊆
        Finset.univ.filter (fun s : Finset (Fin L) ↦ i ∈ s) := by
      intro s hs
      rw [Finset.mem_filter] at hs ⊢
      exact ⟨Finset.mem_univ _, hs.2⟩
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [Finset.mem_filter] at hs
      rw [closedASEPStationary_apply,
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h (mem_sectorFinset.mp hs.1)))]
    · intro s hs hnot
      rw [Finset.mem_filter] at hs
      have hcard : s.card ≠ N := fun h ↦ hnot (Finset.mem_filter.mpr ⟨mem_sectorFinset.mpr h, hs.2⟩)
      rw [closedASEPStationary_apply, ite_eq_right_iff.mpr (fun h ↦ False.elim (hcard h))]
  rw [hocc_eq, div_le_iff₀ hqB_pos]
  let S_i := (sectorFinset L N).filter (fun s ↦ i ∈ s)
  have hpart :
      ∑ s ∈ S_i, asepUnnormWeight L q s ≤
        ∑ x₀ ∈ Finset.univ.filter (fun j : Fin L ↦ j.1 ≤ i.1),
          ∑ s ∈ (sectorFinset L N).filter (fun s ↦ x₀ ∈ s ∧ ∀ j ∈ s, x₀ ≤ j),
            asepUnnormWeight L q s := by
    have hsub :
        S_i ⊆ (Finset.univ.filter (fun j : Fin L ↦ j.1 ≤ i.1)).biUnion
          (fun x₀ ↦ (sectorFinset L N).filter (fun s ↦ x₀ ∈ s ∧ ∀ j ∈ s, x₀ ≤ j)) := by
      intro s hs
      rw [Finset.mem_filter] at hs
      have hne : s.Nonempty := ⟨i, hs.2⟩
      let x₀ := s.min' hne
      refine Finset.mem_biUnion.mpr ⟨x₀, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.min'_le s i hs.2⟩
      · exact Finset.mem_filter.mpr ⟨hs.1, Finset.min'_mem s hne, fun j hj ↦ Finset.min'_le s j hj⟩
    calc
      ∑ s ∈ S_i, asepUnnormWeight L q s
        ≤ ∑ s ∈ (Finset.univ.filter (fun j : Fin L ↦ j.1 ≤ i.1)).biUnion
            (fun x₀ ↦ (sectorFinset L N).filter (fun s ↦ x₀ ∈ s ∧ ∀ j ∈ s, x₀ ≤ j)),
            asepUnnormWeight L q s :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun s _ _ ↦ by
            rw [asepUnnormWeight_def]; exact pow_nonneg hq0 _
      _ = ∑ x₀ ∈ Finset.univ.filter (fun j : Fin L ↦ j.1 ≤ i.1),
            ∑ s ∈ (sectorFinset L N).filter (fun s ↦ x₀ ∈ s ∧ ∀ j ∈ s, x₀ ≤ j),
              asepUnnormWeight L q s := by
          refine Finset.sum_biUnion ?_
          intro x₁ _ x₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro s hs1 hs2
          rw [Finset.mem_filter] at hs1 hs2
          exact hne (le_antisymm (hs1.2.2 x₂ hs2.2.1) (hs2.2.2 x₁ hs1.2.1))
  have hfiber :
      ∀ x₀ : Fin L, x₀.1 ≤ i.1 →
        ∑ s ∈ (sectorFinset L N).filter (fun s ↦ x₀ ∈ s ∧ ∀ j ∈ s, x₀ ≤ j),
            asepUnnormWeight L q s ≤
          q ^ (L - N - x₀.1) * QAnalogue.qBinom q L N := by
    intro x₀ _
    rw [← sum_asepUnnormWeight_eq_qBinom (L := L) (N := N) q, Finset.mul_sum]
    let F := (sectorFinset L N).filter (fun s ↦ x₀ ∈ s ∧ ∀ j ∈ s, x₀ ≤ j)
    have hinj : Set.InjOn (shiftDropMin hL x₀) (F : Set (Finset (Fin L))) := by
      intro s hs t ht hst
      rw [Finset.mem_coe, Finset.mem_filter] at hs ht
      exact shiftDropMin_inj hL x₀ hs.2.1 ht.2.1 hs.2.2 ht.2.2 hst
    have hsub : F.image (shiftDropMin hL x₀) ⊆ sectorFinset L N := by
      intro t ht
      rcases Finset.mem_image.mp ht with ⟨s, hs, rfl⟩
      rw [Finset.mem_filter] at hs
      exact shiftDropMin_mem_sectorFinset hL hs.1 hs.2.1 hs.2.2
    have heq_f :
        ∑ s ∈ F, asepUnnormWeight L q s =
          ∑ t ∈ F.image (shiftDropMin hL x₀), q ^ (L - N - x₀.1) * asepUnnormWeight L q t := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [Finset.mem_filter] at hs
      rw [asepUnnormWeight_def, asepUnnormWeight_def,
        asepExponent_eq_shiftDropMin_add hL hs.1 hs.2.1 hs.2.2, pow_add, mul_comm]
    rw [heq_f]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ ↦ by
      rw [asepUnnormWeight_def]
      exact mul_nonneg (pow_nonneg hq0 _) (pow_nonneg hq0 _)
  have hsum_q :
      (∑ x₀ ∈ Finset.univ.filter (fun j : Fin L ↦ j.1 ≤ i.1), q ^ (L - N - x₀.1)) ≤
        q ^ (L - N - i.1) / (1 - q) := by
    have hbij :
        (∑ x₀ ∈ Finset.univ.filter (fun j : Fin L ↦ j.1 ≤ i.1), q ^ (L - N - x₀.1)) =
          ∑ k ∈ Finset.range (i.1 + 1), q ^ (L - N - i.1 + k) := by
      refine Finset.sum_bij (fun x₀ _ ↦ i.1 - x₀.1) ?_ ?_ ?_ ?_
      · intro x₀ hx₀
        rw [Finset.mem_filter] at hx₀
        exact Finset.mem_range.mpr (by omega)
      · intro a ha b hb hab
        rw [Finset.mem_filter] at ha hb
        exact Fin.ext (by omega)
      · intro k hk
        rw [Finset.mem_range] at hk
        refine ⟨⟨i.1 - k, by have := i.2; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
          by dsimp; omega⟩
      · intro x₀ hx₀
        rw [Finset.mem_filter] at hx₀
        congr 1; omega
    rw [hbij]
    have hfac :
        (∑ k ∈ Finset.range (i.1 + 1), q ^ (L - N - i.1 + k)) =
          q ^ (L - N - i.1) * ∑ k ∈ Finset.range (i.1 + 1), q ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ pow_add q (L - N - i.1) k
    rw [hfac, geom_sum_eq hq1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
    have hnum_le : 1 - q ^ (i.1 + 1) ≤ 1 := sub_le_self 1 (pow_nonneg hq0 _)
    calc
      q ^ (L - N - i.1) * ((1 - q ^ (i.1 + 1)) / (1 - q))
        ≤ q ^ (L - N - i.1) * (1 / (1 - q)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum_le h1q.le) (pow_nonneg hq0 _)
      _ = q ^ (L - N - i.1) / (1 - q) := by ring
  calc
    ∑ s ∈ S_i, asepUnnormWeight L q s
      ≤ ∑ x₀ ∈ Finset.univ.filter (fun j : Fin L ↦ j.1 ≤ i.1),
          ∑ s ∈ (sectorFinset L N).filter (fun s ↦ x₀ ∈ s ∧ ∀ j ∈ s, x₀ ≤ j),
            asepUnnormWeight L q s := hpart
    _ ≤ ∑ x₀ ∈ Finset.univ.filter (fun j : Fin L ↦ j.1 ≤ i.1),
          q ^ (L - N - x₀.1) * QAnalogue.qBinom q L N :=
        Finset.sum_le_sum fun x₀ hx₀ ↦ hfiber x₀ (Finset.mem_filter.mp hx₀).2
    _ = (∑ x₀ ∈ Finset.univ.filter (fun j : Fin L ↦ j.1 ≤ i.1), q ^ (L - N - x₀.1)) *
          QAnalogue.qBinom q L N := by rw [Finset.sum_mul]
    _ ≤ (q ^ (L - N - i.1) / (1 - q)) * QAnalogue.qBinom q L N :=
        mul_le_mul_of_nonneg_right hsum_q hqB_pos.le

private def reflectCompl {L : ℕ} (s : Finset (Fin L)) : Finset (Fin L) :=
  sᶜ.map ⟨Fin.rev, Fin.rev_injective⟩

private theorem reflectCompl_involutive {L : ℕ} (s : Finset (Fin L)) :
    reflectCompl (reflectCompl s) = s := by
  ext j
  simp only [reflectCompl, Finset.mem_map, Finset.mem_compl, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨a, ha, rfl⟩
    by_contra hj
    exact ha ⟨a.rev, hj, Fin.rev_rev a⟩
  · intro hj
    refine ⟨Fin.rev j, ?_, Fin.rev_rev j⟩
    rintro ⟨b, hbn, hbj⟩
    have : b = j := by
      have := congrArg Fin.rev hbj
      simpa using this
    exact hbn (this ▸ hj)

private theorem reflectCompl_mem_sectorFinset {L N : ℕ} {s : Finset (Fin L)}
    (hs : s ∈ sectorFinset L N) :
    reflectCompl s ∈ sectorFinset L (L - N) := by
  rw [mem_sectorFinset] at hs ⊢
  rw [reflectCompl, Finset.card_map, Finset.card_compl, Fintype.card_fin, hs]

private theorem asepExponent_reflectCompl {L N : ℕ} {s : Finset (Fin L)}
    (hs : s ∈ sectorFinset L N) :
    asepExponent L (reflectCompl s) = asepExponent L s := by
  have hs_card : s.card = N := mem_sectorFinset.mp hs
  have hNL : N ≤ L := by rw [← hs_card]; exact Finset.card_le_univ s |>.trans (by simp)
  have ht_card : (reflectCompl s).card = L - N :=
    mem_sectorFinset.mp (reflectCompl_mem_sectorFinset hs)
  have hsum_t : ∑ j ∈ reflectCompl s, (L - 1 - j.1) = ∑ j ∈ sᶜ, j.1 := by
    rw [reflectCompl, Finset.sum_map]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Function.Embedding.coeFn_mk, Fin.val_rev]
    have := j.2; omega
  have hsum_univ : (∑ j : Fin L, j.1) = L * (L - 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k) L, Finset.sum_range_id]
  have hsum_compl : (∑ j ∈ sᶜ, j.1) + (∑ j ∈ s, j.1) = L * (L - 1) / 2 := by
    rw [Finset.sum_compl_add_sum, hsum_univ]
  have hsum_s_flip : (∑ j ∈ s, (L - 1 - j.1)) + (∑ j ∈ s, j.1) = N * (L - 1) := by
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ j ∈ s, (L - 1 - j.1) + j.1 = L - 1 := fun j _ ↦ by
      have := j.2; omega
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, hs_card]
  have htri_s : N.choose 2 ≤ ∑ j ∈ s, (L - 1 - j.1) := by
    have := card_choose_two_le_sum_rev s; rwa [hs_card] at this
  have htri_t : (L - N).choose 2 ≤ ∑ j ∈ reflectCompl s, (L - 1 - j.1) := by
    have := card_choose_two_le_sum_rev (reflectCompl s); rwa [ht_card] at this
  have h2_id :
      2 * (L * (L - 1) / 2) + 2 * N.choose 2 =
        2 * (N * (L - 1)) + 2 * (L - N).choose 2 := by
    rw [Nat.choose_two_right, Nat.choose_two_right]
    have he1 : 2 ∣ L * (L - 1) := (Nat.even_mul_pred_self L).two_dvd
    have he2 : 2 ∣ N * (N - 1) := (Nat.even_mul_pred_self N).two_dvd
    have he3 : 2 ∣ (L - N) * (L - N - 1) := (Nat.even_mul_pred_self (L - N)).two_dvd
    rw [Nat.mul_div_cancel' he1, Nat.mul_div_cancel' he2, Nat.mul_div_cancel' he3]
    rcases Nat.eq_zero_or_pos L with rfl | hLpos
    · have : N = 0 := by omega
      subst this; simp
    · rcases Nat.eq_zero_or_pos N with rfl | hNpos
      · simp
      · rcases eq_or_lt_of_le hNL with rfl | hNlt
        · simp; omega
        · zify [hLpos, hNpos, hNL, show 1 ≤ L - N by omega]
          ring
  rw [asepExponent_def, asepExponent_def, hs_card, ht_card]
  omega

/-- Particle-hole reflection symmetry of single-site density in the closed ASEP stationary state:
$1 - \langle \tau_i \rangle_{S_N} = \langle \tau_{L - 1 - i} \rangle_{S_{L - N}}$ for all
$q \ge 0$ and $N \le L$. -/
theorem one_sub_siteOccupation_closedASEPStationary {L N : ℕ} (hNL : N ≤ L) {q : ℝ} (hq0 : 0 ≤ q)
    (i : Fin L) :
    1 - siteOccupation i (closedASEPStationary L q N) =
      siteOccupation (Fin.rev i) (closedASEPStationary L q (L - N)) := by
  have hqB_pos : 0 < QAnalogue.qBinom q L N := qBinom_pos_of_nonneg hq0 hNL
  have hqB_symm : QAnalogue.qBinom q L (L - N) = QAnalogue.qBinom q L N := by
    rw [← sum_asepUnnormWeight_eq_qBinom, ← sum_asepUnnormWeight_eq_qBinom]
    refine Finset.sum_bij (fun s _ ↦ reflectCompl s) ?_ ?_ ?_ ?_
    · intro s hs; simpa [Nat.sub_sub_self hNL] using reflectCompl_mem_sectorFinset hs
    · intro a _ b _ hab
      have := congrArg reflectCompl hab
      simpa [reflectCompl_involutive] using this
    · intro t ht
      refine ⟨reflectCompl t, reflectCompl_mem_sectorFinset ht, reflectCompl_involutive t⟩
    · intro s hs
      rw [asepUnnormWeight_def, asepUnnormWeight_def, asepExponent_reflectCompl hs]
  have hnorm : totalProb (closedASEPStationary L q N) = 1 := by
    rw [totalProb_def]
    have hsub : sectorFinset L N ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · have h1 :
          (∑ s ∈ sectorFinset L N, closedASEPStationary L q N s) =
            (QAnalogue.qBinom q L N)⁻¹ * ∑ s ∈ sectorFinset L N, asepUnnormWeight L q s := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        rw [closedASEPStationary_apply,
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h (mem_sectorFinset.mp hs)))]
      rw [h1, sum_asepUnnormWeight_eq_qBinom, inv_mul_cancel₀ hqB_pos.ne']
    · intro s _ hs
      rw [closedASEPStationary_apply,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hs (mem_sectorFinset.mpr h)))]
  have h1sub :
      1 - siteOccupation i (closedASEPStationary L q N) =
        ∑ s ∈ (sectorFinset L N).filter (fun s ↦ i ∉ s),
          (QAnalogue.qBinom q L N)⁻¹ * asepUnnormWeight L q s := by
    rw [← hnorm, totalProb_def, siteOccupation_def]
    have hpart :
        (∑ s ∈ Finset.univ.filter (fun s : Finset (Fin L) ↦ i ∈ s),
            closedASEPStationary L q N s) +
          (∑ s ∈ Finset.univ.filter (fun s : Finset (Fin L) ↦ i ∉ s),
            closedASEPStationary L q N s) =
        ∑ s : Finset (Fin L), closedASEPStationary L q N s :=
      Finset.sum_filter_add_sum_filter_not _ _ _
    rw [← eq_sub_of_add_eq' hpart]
    have hsub : (sectorFinset L N).filter (fun s ↦ i ∉ s) ⊆
        Finset.univ.filter (fun s : Finset (Fin L) ↦ i ∉ s) := by
      intro s hs; rw [Finset.mem_filter] at hs ⊢; exact ⟨Finset.mem_univ _, hs.2⟩
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [Finset.mem_filter] at hs
      rw [closedASEPStationary_apply,
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h (mem_sectorFinset.mp hs.1)))]
    · intro s hs hnot
      rw [Finset.mem_filter] at hs
      have hcard : s.card ≠ N := fun h ↦ hnot (Finset.mem_filter.mpr ⟨mem_sectorFinset.mpr h, hs.2⟩)
      rw [closedASEPStationary_apply, ite_eq_right_iff.mpr (fun h ↦ False.elim (hcard h))]
  have hrhs :
      siteOccupation (Fin.rev i) (closedASEPStationary L q (L - N)) =
        ∑ t ∈ (sectorFinset L (L - N)).filter (fun t ↦ Fin.rev i ∈ t),
          (QAnalogue.qBinom q L (L - N))⁻¹ * asepUnnormWeight L q t := by
    rw [siteOccupation_def]
    have hsub : (sectorFinset L (L - N)).filter (fun t ↦ Fin.rev i ∈ t) ⊆
        Finset.univ.filter (fun t : Finset (Fin L) ↦ Fin.rev i ∈ t) := by
      intro t ht; rw [Finset.mem_filter] at ht ⊢; exact ⟨Finset.mem_univ _, ht.2⟩
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [Finset.mem_filter] at ht
      rw [closedASEPStationary_apply,
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h (mem_sectorFinset.mp ht.1)))]
    · intro t ht hnot
      rw [Finset.mem_filter] at ht
      have hcard : t.card ≠ L - N :=
        fun h ↦ hnot (Finset.mem_filter.mpr ⟨mem_sectorFinset.mpr h, ht.2⟩)
      rw [closedASEPStationary_apply, ite_eq_right_iff.mpr (fun h ↦ False.elim (hcard h))]
  rw [h1sub, hrhs, hqB_symm]
  refine Finset.sum_bij (fun s _ ↦ reflectCompl s) ?_ ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_filter] at hs ⊢
    refine ⟨reflectCompl_mem_sectorFinset hs.1, ?_⟩
    simp only [reflectCompl, Finset.mem_map, Finset.mem_compl, Function.Embedding.coeFn_mk]
    exact ⟨i, hs.2, rfl⟩
  · intro a _ b _ hab
    have := congrArg reflectCompl hab
    simpa [reflectCompl_involutive] using this
  · intro t ht
    rw [Finset.mem_filter] at ht
    refine ⟨reflectCompl t, ?_, reflectCompl_involutive t⟩
    rw [Finset.mem_filter]
    refine ⟨by simpa [Nat.sub_sub_self hNL] using reflectCompl_mem_sectorFinset ht.1, ?_⟩
    simp only [reflectCompl, Finset.mem_map, Finset.mem_compl, Function.Embedding.coeFn_mk]
    rintro ⟨k, hkc, hki⟩
    have : k = Fin.rev i := by
      have := congrArg Fin.rev hki
      simpa using this
    exact hkc (this ▸ ht.2)
  · intro s hs
    rw [Finset.mem_filter] at hs
    rw [asepUnnormWeight_def, asepUnnormWeight_def, asepExponent_reflectCompl hs.1]

/-- Exponential approach of the single-site occupation expectation $\langle \tau_i \rangle_{S_N}$
to $1$ to the right of the closed-ASEP kink ($L - N \le i$) for all $0 \le q < 1$:
$1 - \langle \tau_i \rangle_{S_N} \le q^{i - (L - N) + 1} / (1 - q)$. -/
theorem one_sub_siteOccupation_closedASEPStationary_le {L N : ℕ} (hNL : N ≤ L) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (i : Fin L) (hi : L - N ≤ i.1) :
    1 - siteOccupation i (closedASEPStationary L q N) ≤ q ^ (i.1 - (L - N) + 1) / (1 - q) := by
  rw [one_sub_siteOccupation_closedASEPStationary hNL hq0 i]
  have hrev_lt : (Fin.rev i).1 < L - (L - N) := by
    rw [Fin.val_rev]; have := i.2; omega
  have hle := siteOccupation_closedASEPStationary_le hq0 hq1 (Fin.rev i) hrev_lt
  have hexp : L - (L - N) - (Fin.rev i).1 = i.1 - (L - N) + 1 := by
    rw [Fin.val_rev]; have := i.2; omega
  rwa [hexp] at hle

/-- Convex-combination identity expressing `siteOccupation i` of `leadingStationaryState` as the
sector-weight average of `siteOccupation i (S N)`. -/
theorem siteOccupation_leadingStationaryState_eq_sum_div (L : ℕ) (S : ℕ → StateSpace L)
    (α β : Fin L → ℝ) (i : Fin L) :
    siteOccupation i (leadingStationaryState L S α β) =
      (∑ N ∈ Finset.range (L + 1), sectorWeight L S α β N * siteOccupation i (S N)) /
        (∑ N ∈ Finset.range (L + 1), sectorWeight L S α β N) := by
  rw [siteOccupation_def, leadingStationaryState_def, div_eq_inv_mul, Finset.mul_sum]
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  calc
    (∑ s ∈ Finset.univ.filter (fun s : Finset (Fin L) ↦ i ∈ s),
        (∑ M ∈ Finset.range (L + 1), sectorWeight L S α β M)⁻¹ *
          ∑ N ∈ Finset.range (L + 1), sectorWeight L S α β N * S N s)
      = ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin L) ↦ i ∈ s),
          ∑ N ∈ Finset.range (L + 1),
            (∑ M ∈ Finset.range (L + 1), sectorWeight L S α β M)⁻¹ *
              (sectorWeight L S α β N * S N s) := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.mul_sum]
    _ = ∑ N ∈ Finset.range (L + 1),
          ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin L) ↦ i ∈ s),
            (∑ M ∈ Finset.range (L + 1), sectorWeight L S α β M)⁻¹ *
              (sectorWeight L S α β N * S N s) :=
        Finset.sum_comm
    _ = ∑ N ∈ Finset.range (L + 1),
          (∑ M ∈ Finset.range (L + 1), sectorWeight L S α β M)⁻¹ *
            (sectorWeight L S α β N * siteOccupation i (S N)) := by
        refine Finset.sum_congr rfl fun N _ ↦ ?_
        rw [siteOccupation_def, ← Finset.mul_sum, ← Finset.mul_sum]

/-! ### Section 4.2: General-$q$ weight positivity and $O(L^{-1})$ ratio asymptotics (eq. (4.26)) -/

/-- Strict positivity of every open ASEP-LK sector weight $p_N > 0$ for $0 \le N \le L - 1$ when
$L \ge 3$, $q \ge 0$, $\alpha, a, b \ge 0$, $\alpha + a > 0$, and $\beta > 0$. -/
theorem openASEPLK_sectorWeight_pos {L N : ℕ} (hL : 3 ≤ L) (hN : N ≤ L - 1) {q α a b β : ℝ}
    (hq0 : 0 ≤ q) (hα : 0 ≤ α) (ha : 0 ≤ a) (hαa : 0 < α + a) (hb : 0 ≤ b) (hβ : 0 < β) :
    0 < sectorWeight L (closedASEPStationary L q)
      (openASEPLKAlpha L α a 0) (openASEPLKBeta L 0 b β) N := by
  rw [sectorWeight_def]
  refine Finset.prod_pos fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  have hBpos : 0 < sectorDesorptionRate L (closedASEPStationary L q) (openASEPLKBeta L 0 b β) i :=
    openASEPLK_sectorDesorptionRate_pos (by omega) (Finset.mem_Icc.mpr ⟨hi.1, by omega⟩) hq0 hb hβ
  have hS := closedASEPStationary_isSectorStationaryFamily_of_nonneg (L := L) hq0
  have hi1 : i - 1 ≤ L := by omega
  have hnorm := hS.normalized (i - 1) hi1
  rw [stateInner_leftSectorVec] at hnorm
  have hnum_eq :
      sectorAdsorptionRate L (closedASEPStationary L q) (openASEPLKAlpha L α a 0) L -
        sectorAdsorptionRate L (closedASEPStationary L q) (openASEPLKAlpha L α a 0) (i - 1) =
      ∑ s ∈ sectorFinset L (i - 1),
        closedASEPStationary L q (i - 1) s * ∑ j ∈ sᶜ, openASEPLKAlpha L α a 0 j := by
    rw [sectorAdsorptionRate_top hS, sectorAdsorptionRate_def]
    have h1 : (∑ j : Fin L, openASEPLKAlpha L α a 0 j) =
        ∑ s ∈ sectorFinset L (i - 1),
          closedASEPStationary L q (i - 1) s * ∑ j : Fin L, openASEPLKAlpha L α a 0 j := by
      rw [← Finset.sum_mul, hnorm, one_mul]
    rw [h1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← mul_sub, eq_sub_of_add_eq' (Finset.sum_add_sum_compl s (openASEPLKAlpha L α a 0))]
  have halpha_nonneg : ∀ j : Fin L, 0 ≤ openASEPLKAlpha L α a 0 j := fun j ↦ by
    rw [openASEPLKAlpha_apply]; split_ifs <;> linarith
  have hnum_pos : 0 <
      sectorAdsorptionRate L (closedASEPStationary L q) (openASEPLKAlpha L α a 0) L -
        sectorAdsorptionRate L (closedASEPStationary L q) (openASEPLKAlpha L α a 0) (i - 1) := by
    rw [hnum_eq]
    refine Finset.sum_pos' (fun s hs ↦ mul_nonneg ?_ (Finset.sum_nonneg fun j _ ↦ halpha_nonneg j))
      ⟨rightStepConfig L (i - 1), rightStepConfig_mem_sectorFinset hi1, ?_⟩
    · rw [closedASEPStationary_apply,
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h (mem_sectorFinset.mp hs)))]
      exact mul_nonneg (inv_nonneg.mpr (qBinom_pos_of_nonneg hq0 hi1).le)
        (by rw [asepUnnormWeight_def]; exact pow_nonneg hq0 _)
    · have hS_pos : 0 < closedASEPStationary L q (i - 1) (rightStepConfig L (i - 1)) := by
        rw [closedASEPStationary_apply,
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h (card_rightStepConfig hi1))),
          asepUnnormWeight_def, asepExponent_rightStepConfig hi1, pow_zero, mul_one]
        exact inv_pos.mpr (qBinom_pos_of_nonneg hq0 hi1)
      have h0_mem : (⟨0, by omega⟩ : Fin L) ∈ (rightStepConfig L (i - 1))ᶜ := by
        simp only [Finset.mem_compl, mem_rightStepConfig]
        omega
      have h1_mem : (⟨1, by omega⟩ : Fin L) ∈ (rightStepConfig L (i - 1))ᶜ := by
        simp only [Finset.mem_compl, mem_rightStepConfig]
        omega
      have h0_val : openASEPLKAlpha L α a 0 ⟨0, by omega⟩ = α := by
        rw [openASEPLKAlpha_apply]; simp
      have h1_val : openASEPLKAlpha L α a 0 ⟨1, by omega⟩ = a := by
        rw [openASEPLKAlpha_apply]
        have hne : (1 : ℕ) + 1 ≠ L := by omega
        simp [hne]
      have hsub : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin L)) ⊆
          (rightStepConfig L (i - 1))ᶜ := by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · exact h0_mem
        · rw [Finset.mem_singleton.mp hj']; exact h1_mem
      have hpair_pos : 0 < ∑ j ∈ (rightStepConfig L (i - 1))ᶜ, openASEPLKAlpha L α a 0 j := by
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ halpha_nonneg j
        have hne01 : (⟨0, by omega⟩ : Fin L) ≠ ⟨1, by omega⟩ := by simp
        rw [Finset.sum_pair hne01, h0_val, h1_val] at hle
        exact lt_of_lt_of_le hαa hle
      exact mul_pos hS_pos hpair_pos
  exact div_pos hnum_pos hBpos

/-- Strict positivity of every open ASEP-LK sector weight $p_N > 0$ for all $0 \le N \le L$ when
$L \ge 2$, $q \ge 0$, $\alpha > 0$, $a, b \ge 0$, and $\beta > 0$. -/
theorem openASEPLK_sectorWeight_pos_of_pos {L N : ℕ} (hL : 2 ≤ L) (hN : N ≤ L) {q α a b β : ℝ}
    (hq0 : 0 ≤ q) (hα : 0 < α) (ha : 0 ≤ a) (hb : 0 ≤ b) (hβ : 0 < β) :
    0 < sectorWeight L (closedASEPStationary L q)
      (openASEPLKAlpha L α a 0) (openASEPLKBeta L 0 b β) N := by
  rw [sectorWeight_def]
  refine Finset.prod_pos fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  have hBpos : 0 < sectorDesorptionRate L (closedASEPStationary L q) (openASEPLKBeta L 0 b β) i :=
    openASEPLK_sectorDesorptionRate_pos hL (Finset.mem_Icc.mpr ⟨hi.1, hi.2.trans hN⟩) hq0 hb hβ
  have hS := closedASEPStationary_isSectorStationaryFamily_of_nonneg (L := L) hq0
  have hi1 : i - 1 ≤ L := by omega
  have hnorm := hS.normalized (i - 1) hi1
  rw [stateInner_leftSectorVec] at hnorm
  have hnum_eq :
      sectorAdsorptionRate L (closedASEPStationary L q) (openASEPLKAlpha L α a 0) L -
        sectorAdsorptionRate L (closedASEPStationary L q) (openASEPLKAlpha L α a 0) (i - 1) =
      ∑ s ∈ sectorFinset L (i - 1),
        closedASEPStationary L q (i - 1) s * ∑ j ∈ sᶜ, openASEPLKAlpha L α a 0 j := by
    rw [sectorAdsorptionRate_top hS, sectorAdsorptionRate_def]
    have h1 : (∑ j : Fin L, openASEPLKAlpha L α a 0 j) =
        ∑ s ∈ sectorFinset L (i - 1),
          closedASEPStationary L q (i - 1) s * ∑ j : Fin L, openASEPLKAlpha L α a 0 j := by
      rw [← Finset.sum_mul, hnorm, one_mul]
    rw [h1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← mul_sub, eq_sub_of_add_eq' (Finset.sum_add_sum_compl s (openASEPLKAlpha L α a 0))]
  have halpha_nonneg : ∀ j : Fin L, 0 ≤ openASEPLKAlpha L α a 0 j := fun j ↦ by
    rw [openASEPLKAlpha_apply]; split_ifs <;> linarith
  have hnum_pos : 0 <
      sectorAdsorptionRate L (closedASEPStationary L q) (openASEPLKAlpha L α a 0) L -
        sectorAdsorptionRate L (closedASEPStationary L q) (openASEPLKAlpha L α a 0) (i - 1) := by
    rw [hnum_eq]
    refine Finset.sum_pos' (fun s hs ↦ mul_nonneg ?_ (Finset.sum_nonneg fun j _ ↦ halpha_nonneg j))
      ⟨rightStepConfig L (i - 1), rightStepConfig_mem_sectorFinset hi1, ?_⟩
    · rw [closedASEPStationary_apply,
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h (mem_sectorFinset.mp hs)))]
      exact mul_nonneg (inv_nonneg.mpr (qBinom_pos_of_nonneg hq0 hi1).le)
        (by rw [asepUnnormWeight_def]; exact pow_nonneg hq0 _)
    · have hS_pos : 0 < closedASEPStationary L q (i - 1) (rightStepConfig L (i - 1)) := by
        rw [closedASEPStationary_apply,
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h (card_rightStepConfig hi1))),
          asepUnnormWeight_def, asepExponent_rightStepConfig hi1, pow_zero, mul_one]
        exact inv_pos.mpr (qBinom_pos_of_nonneg hq0 hi1)
      have h0_mem : (⟨0, by omega⟩ : Fin L) ∈ (rightStepConfig L (i - 1))ᶜ := by
        simp only [Finset.mem_compl, mem_rightStepConfig]
        omega
      have h0_val : openASEPLKAlpha L α a 0 ⟨0, by omega⟩ = α := by
        rw [openASEPLKAlpha_apply]; simp
      have hsum_pos : 0 < ∑ j ∈ (rightStepConfig L (i - 1))ᶜ, openASEPLKAlpha L α a 0 j :=
        Finset.sum_pos' (fun j _ ↦ halpha_nonneg j)
          ⟨⟨0, by omega⟩, h0_mem, by rw [h0_val]; exact hα⟩
      exact mul_pos hS_pos hsum_pos
  exact div_pos hnum_pos hBpos

/-- Exact thermodynamic limit of the genuine consecutive sector-weight ratio
$p_{L - i(L) + 1} / p_{L - i(L)} \to (\Omega_a x + \alpha) / (\Omega_b (1 - x) + \beta)$ for the
open ASEP-LK at any $0 \le q < 1$ along $i(L) / L \to x \in (0, 1)$ (Section 4.2, eq. (4.26)). -/
theorem tendsto_openASEPLK_weight_stepRatio {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {Ωa Ωb α β x : ℝ} (hΩa : 0 ≤ Ωa) (hΩb : 0 ≤ Ωb) (hα : 0 ≤ α) (hβ : 0 < β)
    (hαΩa : 0 < α + Ωa) (hx0 : 0 < x) (hx1 : x < 1) {i : ℕ → ℕ}
    (hx : Filter.Tendsto (fun L : ℕ ↦ (i L : ℝ) / (L : ℝ)) Filter.atTop (nhds x)) :
    Filter.Tendsto
      (fun L : ℕ ↦
        sectorWeight L (closedASEPStationary L q)
          (openASEPLKAlpha L α (Ωa / (L : ℝ)) 0) (openASEPLKBeta L 0 (Ωb / (L : ℝ)) β)
          (L - i L + 1) /
        sectorWeight L (closedASEPStationary L q)
          (openASEPLKAlpha L α (Ωa / (L : ℝ)) 0) (openASEPLKBeta L 0 (Ωb / (L : ℝ)) β)
          (L - i L))
      Filter.atTop (nhds (openASEPLKAsymptoticRatio Ωa Ωb α β x)) := by
  have hden : 0 < Ωb * (1 - x) + β := by nlinarith
  have hi_ge : ∀ᶠ L : ℕ in Filter.atTop, (x / 2) * (L : ℝ) ≤ (i L : ℝ) := by
    filter_upwards [hx.eventually (Ioi_mem_nhds (by linarith : x / 2 < x)),
      Filter.eventually_ge_atTop 1] with L hL hL1
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    exact (le_div_iff₀ hLpos).mp hL.le
  have hi_le : ∀ᶠ L : ℕ in Filter.atTop, (i L : ℝ) ≤ ((1 + x) / 2) * (L : ℝ) := by
    filter_upwards [hx.eventually (Iio_mem_nhds (by linarith : x < (1 + x) / 2)),
      Filter.eventually_ge_atTop 1] with L hL hL1
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    exact (div_le_iff₀ hLpos).mp hL.le
  have hi_top : Filter.Tendsto i Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro b
    have hlim : Filter.Tendsto (fun L : ℕ ↦ (x / 2) * (L : ℝ)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by linarith) tendsto_natCast_atTop_atTop
    filter_upwards [hi_ge, hlim.eventually_ge_atTop (b : ℝ)] with L h1 h2
    exact Nat.cast_le.mp (h2.trans h1)
  have hLi_top : Filter.Tendsto (fun L : ℕ ↦ L - i L) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro b
    have hlim : Filter.Tendsto (fun L : ℕ ↦ ((1 - x) / 2) * (L : ℝ)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by linarith) tendsto_natCast_atTop_atTop
    filter_upwards [hi_le, hlim.eventually_ge_atTop (b : ℝ)] with L h1 h2
    have hle : i L ≤ L := by
      have : (i L : ℝ) ≤ (L : ℝ) := h1.trans (by nlinarith)
      exact Nat.cast_le.mp this
    have hsub : (b : ℝ) ≤ ((L - i L : ℕ) : ℝ) := by
      rw [Nat.cast_sub hle]; linarith
    exact Nat.cast_le.mp hsub
  refine (tendsto_openASEPLK_sectorRate_stepRatio hq0 hq1 hden.ne' hx hi_top hLi_top).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 3, hi_top.eventually_ge_atTop 1,
    hLi_top.eventually_ge_atTop 1] with L hL hi1 hLi1
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have ha_nonneg : 0 ≤ Ωa / (L : ℝ) := div_nonneg hΩa hLpos.le
  have hb_nonneg : 0 ≤ Ωb / (L : ℝ) := div_nonneg hΩb hLpos.le
  have hαa_pos : 0 < α + Ωa / (L : ℝ) := by
    rcases eq_or_lt_of_le hα with rfl | hαpos
    · rw [zero_add] at hαΩa ⊢; exact div_pos hαΩa hLpos
    · linarith
  have hw_pos :
      0 < sectorWeight L (closedASEPStationary L q)
        (openASEPLKAlpha L α (Ωa / (L : ℝ)) 0) (openASEPLKBeta L 0 (Ωb / (L : ℝ)) β) (L - i L) :=
    openASEPLK_sectorWeight_pos hL (by omega) hq0 hα ha_nonneg hαa_pos hb_nonneg hβ
  rw [sectorWeight_succ, mul_div_cancel_left₀ _ hw_pos.ne']

private theorem pow_isBigO_inv_of_linear_lower {q c : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hc : 0 < c)
    {k : ℕ → ℕ} (hk : ∀ᶠ L : ℕ in Filter.atTop, c * (L : ℝ) ≤ (k L : ℝ)) :
    Asymptotics.IsBigO Filter.atTop (fun L : ℕ ↦ q ^ (k L)) (fun L : ℕ ↦ (L : ℝ)⁻¹) := by
  rcases eq_or_lt_of_le hq0 with rfl | hqpos
  · refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards [hk, Filter.eventually_ge_atTop 1] with L hL hL1
    have hk_pos : 0 < k L := by
      have : (0 : ℝ) < (k L : ℝ) := lt_of_lt_of_le (mul_pos hc (Nat.cast_pos.mpr (by omega))) hL
      exact Nat.cast_pos.mp this
    simp [zero_pow hk_pos.ne']
  · have hδ : 0 < q⁻¹ - 1 := sub_pos.mpr ((one_lt_inv₀ hqpos).mpr hq1)
    refine Asymptotics.IsBigO.of_bound ((c * (q⁻¹ - 1))⁻¹) ?_
    filter_upwards [hk, Filter.eventually_ge_atTop 1] with L hL hL1
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hbernoulli : 1 + (k L : ℝ) * (q⁻¹ - 1) ≤ (q⁻¹) ^ (k L) := by
      have h1 := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ q⁻¹ - 1) (k L)
      simpa [add_sub_cancel] using h1
    have hinv_le : q ^ (k L) ≤ (1 + (k L : ℝ) * (q⁻¹ - 1))⁻¹ := by
      have hden_pos : 0 < 1 + (k L : ℝ) * (q⁻¹ - 1) := by positivity
      have h1 := inv_anti₀ hden_pos hbernoulli
      rwa [← inv_pow, inv_inv] at h1
    have hlin_le : c * (q⁻¹ - 1) * (L : ℝ) ≤ 1 + (k L : ℝ) * (q⁻¹ - 1) := by nlinarith
    have hbound : q ^ (k L) ≤ (c * (q⁻¹ - 1))⁻¹ * (L : ℝ)⁻¹ := by
      have hpos : 0 < c * (q⁻¹ - 1) * (L : ℝ) := by positivity
      calc
        q ^ (k L) ≤ (1 + (k L : ℝ) * (q⁻¹ - 1))⁻¹ := hinv_le
        _ ≤ (c * (q⁻¹ - 1) * (L : ℝ))⁻¹ := inv_anti₀ hpos hlin_le
        _ = (c * (q⁻¹ - 1))⁻¹ * (L : ℝ)⁻¹ := mul_inv _ _
    rw [Real.norm_of_nonneg (pow_nonneg hq0 _), Real.norm_of_nonneg (inv_nonneg.mpr hLpos.le)]
    exact hbound

/-- Section 4.2, eq. (4.26) with explicit $+ O(L^{-1})$ asymptotic error for all $0 \le q < 1$:
when $i(L) / L - x = O(L^{-1})$ with $0 < x < 1$, the consecutive open ASEP-LK sector-weight ratio
satisfies
$$p_{L - i(L) + 1} / p_{L - i(L)} = \frac{\Omega_a x + \alpha}{\Omega_b (1 - x) + \beta} +
O(L^{-1}).$$ -/
theorem openASEPLK_weight_stepRatio_sub_isBigO {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {Ωa Ωb α β x : ℝ} (hΩa : 0 ≤ Ωa) (hΩb : 0 ≤ Ωb) (hα : 0 ≤ α) (hβ : 0 < β)
    (hαΩa : 0 < α + Ωa) (hx0 : 0 < x) (hx1 : x < 1) {i : ℕ → ℕ}
    (hxO : Asymptotics.IsBigO Filter.atTop
      (fun L : ℕ ↦ (i L : ℝ) / (L : ℝ) - x) (fun L : ℕ ↦ (L : ℝ)⁻¹)) :
    Asymptotics.IsBigO Filter.atTop
      (fun L : ℕ ↦
        sectorWeight L (closedASEPStationary L q)
          (openASEPLKAlpha L α (Ωa / (L : ℝ)) 0) (openASEPLKBeta L 0 (Ωb / (L : ℝ)) β)
          (L - i L + 1) /
        sectorWeight L (closedASEPStationary L q)
          (openASEPLKAlpha L α (Ωa / (L : ℝ)) 0) (openASEPLKBeta L 0 (Ωb / (L : ℝ)) β)
          (L - i L) -
        openASEPLKAsymptoticRatio Ωa Ωb α β x)
      (fun L : ℕ ↦ (L : ℝ)⁻¹) := by
  have hinv_zero : Filter.Tendsto (fun L : ℕ ↦ (L : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hx : Filter.Tendsto (fun L : ℕ ↦ (i L : ℝ) / (L : ℝ)) Filter.atTop (nhds x) := by
    have hdiff : Filter.Tendsto (fun L : ℕ ↦ (i L : ℝ) / (L : ℝ) - x) Filter.atTop (nhds 0) :=
      hxO.trans_tendsto hinv_zero
    have := hdiff.add (tendsto_const_nhds (x := x))
    simpa [sub_add_cancel] using this
  have hden_pos : 0 < Ωb * (1 - x) + β := by nlinarith
  have hi_ge : ∀ᶠ L : ℕ in Filter.atTop, (x / 2) * (L : ℝ) ≤ (i L : ℝ) := by
    filter_upwards [hx.eventually (Ioi_mem_nhds (by linarith : x / 2 < x)),
      Filter.eventually_ge_atTop 1] with L hL hL1
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    exact (le_div_iff₀ hLpos).mp hL.le
  have hi_le : ∀ᶠ L : ℕ in Filter.atTop, (i L : ℝ) ≤ ((1 + x) / 2) * (L : ℝ) := by
    filter_upwards [hx.eventually (Iio_mem_nhds (by linarith : x < (1 + x) / 2)),
      Filter.eventually_ge_atTop 1] with L hL hL1
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    exact (div_le_iff₀ hLpos).mp hL.le
  have hLi_ge : ∀ᶠ L : ℕ in Filter.atTop, ((1 - x) / 2) * (L : ℝ) ≤ ((L - i L : ℕ) : ℝ) := by
    filter_upwards [hi_le] with L h1
    have hle : i L ≤ L := Nat.cast_le.mp (h1.trans (by nlinarith))
    rw [Nat.cast_sub hle]; linarith
  have hi_top : Filter.Tendsto i Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]; intro b
    have hlim : Filter.Tendsto (fun L : ℕ ↦ (x / 2) * (L : ℝ)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by linarith) tendsto_natCast_atTop_atTop
    filter_upwards [hi_ge, hlim.eventually_ge_atTop (b : ℝ)] with L h1 h2
    exact Nat.cast_le.mp (h2.trans h1)
  have hLi_top : Filter.Tendsto (fun L : ℕ ↦ L - i L) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]; intro b
    have hlim : Filter.Tendsto (fun L : ℕ ↦ ((1 - x) / 2) * (L : ℝ)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by linarith) tendsto_natCast_atTop_atTop
    filter_upwards [hLi_ge, hlim.eventually_ge_atTop (b : ℝ)] with L h1 h2
    exact Nat.cast_le.mp (h2.trans h1)
  have hqL_O : Asymptotics.IsBigO Filter.atTop (fun L : ℕ ↦ q ^ L) (fun L : ℕ ↦ (L : ℝ)⁻¹) :=
    pow_isBigO_inv_of_linear_lower hq0 hq1 one_pos
      (Filter.Eventually.of_forall fun L ↦ by simp)
  have hqi_O : Asymptotics.IsBigO Filter.atTop (fun L : ℕ ↦ q ^ (i L)) (fun L : ℕ ↦ (L : ℝ)⁻¹) :=
    pow_isBigO_inv_of_linear_lower hq0 hq1 (by linarith) hi_ge
  have hqLi_O :
      Asymptotics.IsBigO Filter.atTop (fun L : ℕ ↦ q ^ (L - i L)) (fun L : ℕ ↦ (L : ℝ)⁻¹) :=
    pow_isBigO_inv_of_linear_lower hq0 hq1 (by linarith) hLi_ge
  have hqLi1_O :
      Asymptotics.IsBigO Filter.atTop (fun L : ℕ ↦ q ^ (L - i L + 1)) (fun L : ℕ ↦ (L : ℝ)⁻¹) := by
    simpa [pow_succ, mul_comm] using hqLi_O.const_mul_left q
  have hqi1_O :
      Asymptotics.IsBigO Filter.atTop (fun L : ℕ ↦ q ^ (i L - 1)) (fun L : ℕ ↦ (L : ℝ)⁻¹) := by
    refine pow_isBigO_inv_of_linear_lower hq0 hq1 (by linarith : 0 < x / 4) ?_
    filter_upwards [hi_ge, Filter.eventually_ge_atTop (Nat.ceil (4 / x) + 1)] with L h1 h2
    have hLbig : 4 / x ≤ (L : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : _ ≤ L))
    have hx4 : 1 ≤ (x / 4) * (L : ℝ) := by
      have : (x / 4) * (4 / x) = 1 := by field_simp [hx0.ne']
      nlinarith
    have hi1 : 1 ≤ i L := by
      exact_mod_cast (by nlinarith : (1 : ℝ) ≤ (i L : ℝ))
    rw [Nat.cast_sub hi1, Nat.cast_one]; linarith
  let numL : ℕ → ℝ := fun L ↦
    (1 - q ^ L) * (sectorAdsorptionRate L (closedASEPStationary L q)
        (openASEPLKAlpha L α (Ωa / (L : ℝ)) 0) L -
      sectorAdsorptionRate L (closedASEPStationary L q)
        (openASEPLKAlpha L α (Ωa / (L : ℝ)) 0) (L - i L))
  let denL : ℕ → ℝ := fun L ↦
    (1 - q ^ L) * sectorDesorptionRate L (closedASEPStationary L q)
      (openASEPLKBeta L 0 (Ωb / (L : ℝ)) β) (L - i L + 1)
  have hnum_O : Asymptotics.IsBigO Filter.atTop
      (fun L : ℕ ↦ numL L - (Ωa * x + α)) (fun L : ℕ ↦ (L : ℝ)⁻¹) := by
    have h1 : Asymptotics.IsBigO Filter.atTop
        (fun L : ℕ ↦ Ωa * ((i L : ℝ) / (L : ℝ) - x) - Ωa * (L : ℝ)⁻¹ -
          α * q ^ (i L) - (Ωa / (L : ℝ)) * q ^ (L - i L) + (Ωa / (L : ℝ)) * q ^ (i L) -
          (Ωa * ((i L : ℝ) / (L : ℝ)) - Ωa / (L : ℝ)) * q ^ L)
        (fun L : ℕ ↦ (L : ℝ)⁻¹) := by
      have h_lin := (hxO.const_mul_left Ωa).sub
        ((Asymptotics.isBigO_refl (fun L : ℕ ↦ (L : ℝ)⁻¹) Filter.atTop).const_mul_left Ωa)
      have h_qi := hqi_O.const_mul_left α
      have h_a_bound :
          Asymptotics.IsBigO Filter.atTop (fun L : ℕ ↦ Ωa / (L : ℝ)) (fun _ ↦ (1 : ℝ)) := by
        refine Asymptotics.IsBigO.of_bound Ωa ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with L hL
        have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
        rw [Real.norm_of_nonneg (div_nonneg hΩa (by linarith)), norm_one, mul_one]
        exact div_le_self hΩa hL1
      have h_qLi := (h_a_bound.mul hqLi_O).congr_right fun L ↦ one_mul _
      have h_aqi := (h_a_bound.mul hqi_O).congr_right fun L ↦ one_mul _
      have h_coef_bound :
          Asymptotics.IsBigO Filter.atTop
            (fun L : ℕ ↦ Ωa * ((i L : ℝ) / (L : ℝ)) - Ωa / (L : ℝ)) (fun _ ↦ (1 : ℝ)) := by
        refine Asymptotics.IsBigO.of_bound (2 * Ωa) ?_
        filter_upwards [hi_le, Filter.eventually_ge_atTop 1] with L h1 hL1
        have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
        have hL1' : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
        have hdiv_le : (i L : ℝ) / (L : ℝ) ≤ 1 := (div_le_one hLpos).mpr (h1.trans (by nlinarith))
        have hdiv_nn : 0 ≤ (i L : ℝ) / (L : ℝ) := by positivity
        have ha_le : Ωa / (L : ℝ) ≤ Ωa := div_le_self hΩa hL1'
        have ha_nn : 0 ≤ Ωa / (L : ℝ) := div_nonneg hΩa hLpos.le
        rw [Real.norm_eq_abs, norm_one, mul_one, abs_le]
        constructor <;> nlinarith
      have h_qL := (h_coef_bound.mul hqL_O).congr_right fun L ↦ one_mul _
      exact (((h_lin.sub h_qi).sub h_qLi).add h_aqi).sub h_qL
    refine h1.congr' ?_ (Filter.Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [Filter.eventually_ge_atTop 3, hi_top.eventually_ge_atTop 1,
      hLi_top.eventually_ge_atTop 1] with L hL hi1 hLi1
    have hqL : 1 - q ^ L ≠ 0 := sub_ne_zero.mpr (pow_lt_one₀ hq0 hq1 (by omega : L ≠ 0)).ne'
    have hLR : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hle : i L ≤ L := by omega
    have hsub_i : L - (L - i L) = i L := by omega
    have hcast : ((L - i L : ℕ) : ℝ) = (L : ℝ) - (i L : ℝ) := Nat.cast_sub hle
    dsimp only [numL]
    rw [openASEPLK_sectorAdsorptionRate (by omega) le_rfl (qBinom_pos_of_nonneg hq0 le_rfl).ne' hqL,
      openASEPLK_sectorAdsorptionRate (by omega) (Nat.sub_le _ _)
        (qBinom_pos_of_nonneg hq0 (Nat.sub_le _ _)).ne' hqL,
      Nat.sub_self, pow_zero, hsub_i, ← sub_div, mul_div_cancel₀ _ hqL, hcast]
    field_simp [hLR]; ring
  have hden_O : Asymptotics.IsBigO Filter.atTop
      (fun L : ℕ ↦ denL L - (Ωb * (1 - x) + β)) (fun L : ℕ ↦ (L : ℝ)⁻¹) := by
    have h1 : Asymptotics.IsBigO Filter.atTop
        (fun L : ℕ ↦ -(Ωb * ((i L : ℝ) / (L : ℝ) - x)) - β * q ^ (L - i L + 1) +
          (Ωb / (L : ℝ)) * q ^ (L - i L + 1) - (Ωb / (L : ℝ)) * q ^ (i L - 1) -
          (Ωb * (1 - (i L : ℝ) / (L : ℝ))) * q ^ L)
        (fun L : ℕ ↦ (L : ℝ)⁻¹) := by
      have h_lin := (hxO.const_mul_left Ωb).neg_left
      have h_b_bound :
          Asymptotics.IsBigO Filter.atTop (fun L : ℕ ↦ Ωb / (L : ℝ)) (fun _ ↦ (1 : ℝ)) := by
        refine Asymptotics.IsBigO.of_bound Ωb ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with L hL
        have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
        rw [Real.norm_of_nonneg (div_nonneg hΩb (by linarith)), norm_one, mul_one]
        exact div_le_self hΩb hL1
      have h_coef_bound :
          Asymptotics.IsBigO Filter.atTop
            (fun L : ℕ ↦ Ωb * (1 - (i L : ℝ) / (L : ℝ))) (fun _ ↦ (1 : ℝ)) := by
        refine Asymptotics.IsBigO.of_bound Ωb ?_
        filter_upwards [hi_le, Filter.eventually_ge_atTop 1] with L h1 hL1
        have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
        have hdiv_le : (i L : ℝ) / (L : ℝ) ≤ 1 := (div_le_one hLpos).mpr (h1.trans (by nlinarith))
        have hdiv_nn : 0 ≤ (i L : ℝ) / (L : ℝ) := by positivity
        rw [Real.norm_of_nonneg (by nlinarith), norm_one, mul_one]
        nlinarith
      exact ((((h_lin.sub (hqLi1_O.const_mul_left β)).add
        ((h_b_bound.mul hqLi1_O).congr_right fun _ ↦ one_mul _)).sub
        ((h_b_bound.mul hqi1_O).congr_right fun _ ↦ one_mul _)).sub
        ((h_coef_bound.mul hqL_O).congr_right fun _ ↦ one_mul _))
    refine h1.congr' ?_ (Filter.Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [Filter.eventually_ge_atTop 3, hi_top.eventually_ge_atTop 1,
      hLi_top.eventually_ge_atTop 1] with L hL hi1 hLi1
    have hqL : 1 - q ^ L ≠ 0 := sub_ne_zero.mpr (pow_lt_one₀ hq0 hq1 (by omega : L ≠ 0)).ne'
    have hLR : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hle : i L ≤ L := by omega
    have hle2 : L - i L + 1 ≤ L := by omega
    have hsub_i : L - (L - i L + 1) = i L - 1 := by omega
    have hcast : ((L - i L + 1 : ℕ) : ℝ) = (L : ℝ) - (i L : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub hle, Nat.cast_one]
    dsimp only [denL]
    rw [openASEPLK_sectorDesorptionRate (by omega) hle2
        (qBinom_pos_of_nonneg hq0 hle2).ne' hqL,
      hsub_i, mul_div_cancel₀ _ hqL, hcast]
    field_simp [hLR]; ring
  have hden_tendsto : Filter.Tendsto denL Filter.atTop (nhds (Ωb * (1 - x) + β)) := by
    have hdiff := hden_O.trans_tendsto hinv_zero
    have := hdiff.add (tendsto_const_nhds (x := Ωb * (1 - x) + β))
    simpa [sub_add_cancel] using this
  have hinv_den_bound :
      Asymptotics.IsBigO Filter.atTop (fun L : ℕ ↦ ((Ωb * (1 - x) + β) * denL L)⁻¹)
        (fun _ ↦ (1 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound (2 / (Ωb * (1 - x) + β) ^ 2) ?_
    filter_upwards
      [hden_tendsto.eventually (Ioi_mem_nhds (by linarith : (Ωb * (1 - x) + β) / 2 < _))]
      with L hL
    have hprod_pos : 0 < (Ωb * (1 - x) + β) * denL L := mul_pos hden_pos (by linarith)
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hprod_pos.le), norm_one, mul_one]
    have hge : (Ωb * (1 - x) + β) ^ 2 / 2 ≤ (Ωb * (1 - x) + β) * denL L := by nlinarith
    have := inv_anti₀ (by positivity : 0 < (Ωb * (1 - x) + β) ^ 2 / 2) hge
    simpa [inv_div] using this
  have hcomb :
      Asymptotics.IsBigO Filter.atTop
        (fun L : ℕ ↦ ((Ωb * (1 - x) + β) * denL L)⁻¹ *
          ((Ωb * (1 - x) + β) * (numL L - (Ωa * x + α)) -
            (Ωa * x + α) * (denL L - (Ωb * (1 - x) + β))))
        (fun L : ℕ ↦ (L : ℝ)⁻¹) := by
    have hmid := (hnum_O.const_mul_left (Ωb * (1 - x) + β)).sub
      (hden_O.const_mul_left (Ωa * x + α))
    exact (hinv_den_bound.mul hmid).congr_right fun _ ↦ one_mul _
  refine hcomb.congr' ?_ (Filter.Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [Filter.eventually_ge_atTop 3, hi_top.eventually_ge_atTop 1,
    hLi_top.eventually_ge_atTop 1,
    hden_tendsto.eventually (Ioi_mem_nhds (by linarith : (0 : ℝ) < Ωb * (1 - x) + β))]
    with L hL hi1 hLi1 hdenL_pos
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqL : 1 - q ^ L ≠ 0 := sub_ne_zero.mpr (pow_lt_one₀ hq0 hq1 (by omega : L ≠ 0)).ne'
  have ha_nn : 0 ≤ Ωa / (L : ℝ) := div_nonneg hΩa hLpos.le
  have hb_nn : 0 ≤ Ωb / (L : ℝ) := div_nonneg hΩb hLpos.le
  have hαa_pos : 0 < α + Ωa / (L : ℝ) := by
    rcases eq_or_lt_of_le hα with rfl | hαpos
    · rw [zero_add] at hαΩa ⊢; exact div_pos hαΩa hLpos
    · linarith
  have hw_pos :
      0 < sectorWeight L (closedASEPStationary L q)
        (openASEPLKAlpha L α (Ωa / (L : ℝ)) 0) (openASEPLKBeta L 0 (Ωb / (L : ℝ)) β) (L - i L) :=
    openASEPLK_sectorWeight_pos hL (by omega) hq0 hα ha_nn hαa_pos hb_nn hβ
  rw [sectorWeight_succ, mul_div_cancel_left₀ _ hw_pos.ne', openASEPLKAsymptoticRatio_def]
  have hratio_eq :
      (sectorAdsorptionRate L (closedASEPStationary L q) (openASEPLKAlpha L α (Ωa / (L : ℝ)) 0) L -
        sectorAdsorptionRate L (closedASEPStationary L q)
          (openASEPLKAlpha L α (Ωa / (L : ℝ)) 0) (L - i L)) /
      sectorDesorptionRate L (closedASEPStationary L q)
        (openASEPLKBeta L 0 (Ωb / (L : ℝ)) β) (L - i L + 1) = numL L / denL L := by
    dsimp only [numL, denL]
    rw [mul_div_mul_left _ _ hqL]
  rw [hratio_eq]
  have hdenL_ne : denL L ≠ 0 := hdenL_pos.ne'
  have hden_ne : Ωb * (1 - x) + β ≠ 0 := hden_pos.ne'
  field_simp [hdenL_ne, hden_ne]
  ring

end

end Papers.arxiv_2406_02675
