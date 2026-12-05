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

public import Papers.arxiv_2410_23868.CircleEndpointStationarity

/-!
# Interior Density Lower Bound on Minimal Configurations

Proves Claim 3.4 (`\label{claim:2}`) of Antoniuk and Reiher (`arXiv:2410.23868`): for a minimal
configuration $p_\star = (a, L) \in \mathrm{ConfigDomain}\ n$ with $L \le 12n$, every point
$x \in A^{p_\star}$ satisfies
$$g_{A^{p_\star}}(x) \ge \frac{\xi}{W(\xi)}, \qquad \xi = \frac{\lambda(A^{p_\star})}{L}.$$

## Main declarations

* `claim2_symmUnitDensity_mem`: lower bound $\xi / W(\xi) \le g_A(x)$ for $x \in A^{p_\star}$
  via interval stretching, rotation by $L - x$, perimeter perturbation $L \mapsto L + \delta$,
  and planar strip decomposition $D_1 \cup D_2$.

## Source correspondence

Formalizes Claim 3.4 (`\label{claim:2}`) of `main.tex`
(`arXiv:2410.23868`, lines 1156–1285).
-/

@[expose] public section

namespace Papers.arxiv_2410_23868

open MeasureTheory MeasureTheory.Measure Set AddCircle Function
open scoped ENNReal NNReal Pointwise symmDiff

/-! ### Algebraic perimeter-perturbation bound -/

/-- Algebraic lower bound on $\Phi(A') - \Phi(A)$ when $L' = L + \delta$ ($\delta \in (0, 1]$),
$\lambda(A') = \lambda(A) + \delta$, and $\eta_L(A) \le \eta_{L + \delta}(A')$. -/
private lemma perimeter_linear_bound_of_excess_le {L δ : ℝ} (hL : 1 ≤ L) (hδ0 : 0 ≤ δ)
    {vA vA' mA mA' : ℝ} (hvA0 : 0 ≤ vA) (hvAL : vA ≤ L)
    (hvdiff : vA' = vA + δ)
    (hex : mA - (vA / L + smallDiffWeight (vA / L) - 1) * L ≤
      mA' - (vA' / (L + δ) + smallDiffWeight (vA' / (L + δ)) - 1) * (L + δ)) :
    (vA / L) / smallDiffWeight (vA / L) * δ - 3 * δ ^ 2 ≤ mA' - mA := by
  have hLpos : 0 < L := by linarith
  have hLδ_pos : 0 < L + δ := by linarith
  let ξ := vA / L
  let ξ' := vA' / (L + δ)
  let W := smallDiffWeight ξ
  let W' := smallDiffWeight ξ'
  have hW_pos : 0 < W := smallDiffWeight_pos ξ
  have hW_ne : W ≠ 0 := hW_pos.ne'
  have hξ_diff : ξ' - ξ = (1 - ξ) * δ / (L + δ) := by
    dsimp only [ξ', ξ]
    rw [hvdiff]
    field_simp [hLpos.ne', hLδ_pos.ne']
    ring
  have hξ_nonneg : 0 ≤ ξ := div_nonneg hvA0 hLpos.le
  have hξ_le_one : ξ ≤ 1 := (div_le_one hLpos).mpr hvAL
  have hξ_abs : |ξ' - ξ| ≤ δ / (L + δ) := by
    rw [hξ_diff, abs_div, abs_mul, abs_of_nonneg (sub_nonneg.mpr hξ_le_one),
      abs_of_nonneg hδ0, abs_of_pos hLδ_pos]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left hδ0 (by linarith)) hLδ_pos.le
  have hW_taylor := abs_smallDiffWeight_sub_linear_le ξ ξ'
  rw [abs_le] at hW_taylor
  have hsq_le : (ξ' - ξ) ^ 2 ≤ δ ^ 2 / (L + δ) ^ 2 := by
    have h1 : (ξ' - ξ) ^ 2 = |ξ' - ξ| ^ 2 := (sq_abs _).symm
    rw [h1, ← div_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hξ_abs 2
  have hW'_low : W + (2 * ξ - 1) / W * (ξ' - ξ) - 3 * (δ ^ 2 / (L + δ) ^ 2) ≤ W' := by
    dsimp only [W', W]
    linarith [hW_taylor.1]
  have hmul_low :
      (L + δ) * (W + (2 * ξ - 1) / W * (ξ' - ξ) - 3 * (δ ^ 2 / (L + δ) ^ 2)) ≤
        (L + δ) * W' :=
    mul_le_mul_of_nonneg_left hW'_low hLδ_pos.le
  have hlhs_id :
      (L + δ) * (W + (2 * ξ - 1) / W * (ξ' - ξ) - 3 * (δ ^ 2 / (L + δ) ^ 2)) =
        (L + δ) * W + (2 * ξ - 1) * (1 - ξ) / W * δ - 3 * δ ^ 2 / (L + δ) := by
    rw [hξ_diff]
    field_simp [hLδ_pos.ne', hW_ne]
  have hquad_le : 3 * δ ^ 2 / (L + δ) ≤ 3 * δ ^ 2 :=
    div_le_self (by positivity) (by linarith)
  have hξ_mul : (L + δ) * (ξ' - ξ) = (1 - ξ) * δ := by
    rw [hξ_diff]; field_simp [hLδ_pos.ne']
  have hex_expand :
      (ξ' - ξ + W' - W) * (L + δ) + (ξ + W - 1) * δ ≤ mA' - mA := by
    dsimp only [ξ', ξ, W', W] at hex ⊢
    linarith [show (vA' / (L + δ) + smallDiffWeight (vA' / (L + δ)) - 1) * (L + δ) -
        (vA / L + smallDiffWeight (vA / L) - 1) * L =
        (vA' / (L + δ) - vA / L +
          (smallDiffWeight (vA' / (L + δ)) - smallDiffWeight (vA / L))) * (L + δ) +
        (vA / L + smallDiffWeight (vA / L) - 1) * δ by ring]
  have hslope_id :
      (1 - ξ) * δ + (2 * ξ - 1) * (1 - ξ) / W * δ + (ξ + W - 1) * δ = ξ / W * δ := by
    have hWsq : W ^ 2 = 2 * ξ ^ 2 - 2 * ξ + 1 := smallDiffWeight_sq ξ
    field_simp [hW_ne]
    linear_combination δ * hWsq
  have hmain : ξ / W * δ - 3 * δ ^ 2 ≤
      (ξ' - ξ + W' - W) * (L + δ) + (ξ + W - 1) * δ := by
    nlinarith [hlhs_id, hmul_low, hquad_le, hξ_mul, hslope_id]
  exact hmain.trans hex_expand

/-! ### Interval-stretching perturbation in `ConfigDomain n` -/

/-- Stretch the $i$-th interval $[a_{2i}, a_{2i+1})$ to $[a_{2i}, a_{2i+1} + \delta)$ by
shifting all endpoints with index $> 2i$ and the perimeter $L$ by $+\delta \in [0, 1]$. -/
private def stretchEndpoints {n : ℕ} (a : Fin (2 * n) → ℝ) (δ : ℝ) (i : Fin n)
    (j : Fin (2 * n)) : ℝ :=
  if 2 * i.val < j.val then a j + δ else a j

private lemma stretchEndpoints_in_configDomain {n : ℕ} {a : Fin (2 * n) → ℝ} {L δ : ℝ}
    (hp : (a, L) ∈ ConfigDomain n) (hL_upper : L ≤ 12 * (n : ℝ))
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (i : Fin n) :
    (stretchEndpoints a δ i, L + δ) ∈ ConfigDomain n := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j k hjk
    have hjk' : j.val ≤ k.val := hjk
    dsimp only [stretchEndpoints]
    split_ifs with hj hk hk'
    · linarith [hp.1 hjk]
    · omega
    · exact (hp.1 hjk).trans (le_add_of_nonneg_right hδ0)
    · exact hp.1 hjk
  · intro j; dsimp only [stretchEndpoints]; split_ifs
    · linarith [hp.2.1 j]
    · exact hp.2.1 j
  · intro j; dsimp only [stretchEndpoints]; split_ifs
    · linarith [hp.2.2.1 j]
    · exact (hp.2.2.1 j).trans (le_add_of_nonneg_right hδ0)
  · linarith [hp.2.2.2.1]
  · linarith [hL_upper, hδ1]

private lemma volume_real_configCircleSet_stretch {n : ℕ} {a : Fin (2 * n) → ℝ} {L δ : ℝ}
    [Fact (0 < L)] [Fact (0 < L + δ)] (hp : (a, L) ∈ ConfigDomain n) (hL_upper : L ≤ 12 * (n : ℝ))
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (i : Fin n) :
    volume.real (configCircleSet (L + δ) (stretchEndpoints a δ i)) =
      volume.real (configCircleSet L a) + δ := by
  have hp' := stretchEndpoints_in_configDomain hp hL_upper hδ0 hδ1 i
  rw [volume_real_configCircleSet hp'.1 hp'.2.1 hp'.2.2.1,
    volume_real_configCircleSet hp.1 hp.2.1 hp.2.2.1]
  have hterm : ∀ k : Fin n,
      (stretchEndpoints a δ i ⟨2 * k.val + 1, by omega⟩ -
        stretchEndpoints a δ i ⟨2 * k.val, by omega⟩) =
      (a ⟨2 * k.val + 1, by omega⟩ - a ⟨2 * k.val, by omega⟩) +
        if k = i then δ else 0 := by
    intro k
    dsimp only [stretchEndpoints]
    by_cases hki : k = i
    · subst hki
      have h1 : 2 * k.val < 2 * k.val + 1 := by omega
      have h2 : ¬ (2 * k.val < 2 * k.val) := by omega
      simp only [h1, h2, ↓reduceIte]; ring
    · have hk_ne : k.val ≠ i.val := Fin.val_ne_of_ne hki
      have h1 : 2 * i.val < 2 * k.val + 1 ↔ i.val < k.val := by omega
      have h2 : 2 * i.val < 2 * k.val ↔ i.val < k.val := by omega
      simp only [h1, h2, hki, ↓reduceIte]
      split_ifs <;> ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i (fun _ ↦ δ)]
  simp

private lemma rotated_stretch_eq {n : ℕ} {a : Fin (2 * n) → ℝ} {L δ t : ℝ}
    [Fact (0 < L)] [Fact (0 < L + δ)] (hp : (a, L) ∈ ConfigDomain n) (hL_upper : L ≤ 12 * (n : ℝ))
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (i : Fin n)
    (ht_lo : a ⟨2 * i.val, by omega⟩ ≤ t) (ht_hi : t < a ⟨2 * i.val + 1, by omega⟩) :
    let B : Set ℝ := {u ∈ Set.Ico 0 L | ((u + t : ℝ) : AddCircle L) ∈ configCircleSet L a}
    ((↑) : ℝ → AddCircle (L + δ)) '' (B ∪ Set.Ico L (L + δ)) =
      ((L - t : ℝ) : AddCircle (L + δ)) +ᵥ
        configCircleSet (L + δ) (stretchEndpoints a δ i) := by
  intro B
  have hp' := stretchEndpoints_in_configDomain hp hL_upper hδ0 hδ1 i
  have ht0 : 0 ≤ t := (hp.2.1 _).trans ht_lo
  have htL : t < L := lt_of_lt_of_le ht_hi (hp.2.2.1 _)
  have hmem_A : ∀ {s : ℝ}, s ∈ Set.Ico 0 L →
      (((s : ℝ) : AddCircle L) ∈ configCircleSet L a ↔ s ∈ configRealSet a) := by
    intro s hs
    refine ⟨?_, fun hsR ↦ ⟨s, hsR, rfl⟩⟩
    rintro ⟨r, hrR, hrs⟩
    have hrQ : r ∈ Set.Ico 0 (0 + L) := by
      simpa only [zero_add] using configRealSet_subset_Ico hp.2.1 hp.2.2.1 hrR
    have hsQ : s ∈ Set.Ico 0 (0 + L) := by simpa only [zero_add] using hs
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico hrQ hsQ).mp hrs ▸ hrR
  have hmem_A' : ∀ {s : ℝ}, s ∈ Set.Ico 0 (L + δ) →
      (((s : ℝ) : AddCircle (L + δ)) ∈ configCircleSet (L + δ) (stretchEndpoints a δ i) ↔
        s ∈ configRealSet (stretchEndpoints a δ i)) := by
    intro s hs
    refine ⟨?_, fun hsR ↦ ⟨s, hsR, rfl⟩⟩
    rintro ⟨r, hrR, hrs⟩
    have hrQ : r ∈ Set.Ico 0 (0 + (L + δ)) := by
      simpa only [zero_add] using configRealSet_subset_Ico hp'.2.1 hp'.2.2.1 hrR
    have hsQ : s ∈ Set.Ico 0 (0 + (L + δ)) := by simpa only [zero_add] using hs
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico hrQ hsQ).mp hrs ▸ hrR
  have hreal_equiv : ∀ {u : ℝ}, u ∈ Set.Ico 0 (L + δ) →
      (u ∈ B ∪ Set.Ico L (L + δ) ↔
        ((u - (L - t) : ℝ) : AddCircle (L + δ)) ∈
          configCircleSet (L + δ) (stretchEndpoints a δ i)) := by
    intro u hu
    by_cases hu1 : u < L - t
    · have hs_mem : u + t + δ ∈ Set.Ico 0 (L + δ) :=
        ⟨by linarith [hu.1, ht0, hδ0], by linarith⟩
      have hcoe : ((u - (L - t) : ℝ) : AddCircle (L + δ)) =
          ((u + t + δ : ℝ) : AddCircle (L + δ)) := by
        have h1 : u - (L - t) = (u + t + δ) - (L + δ) := by ring
        rw [h1, AddCircle.coe_sub (L + δ), AddCircle.coe_period, sub_zero]
      have hlhs_iff : u ∈ B ∪ Set.Ico L (L + δ) ↔ u + t ∈ configRealSet a := by
        have hnotL : u ∉ Set.Ico L (L + δ) := fun h ↦ by linarith [h.1]
        have huL : u ∈ Set.Ico 0 L := ⟨hu.1, by linarith⟩
        rw [mem_union, iff_false_intro hnotL, or_false]
        exact ⟨fun h ↦ (hmem_A ⟨by linarith [hu.1, ht0], by linarith⟩).mp h.2,
          fun h ↦ ⟨huL, (hmem_A ⟨by linarith [hu.1, ht0], by linarith⟩).mpr h⟩⟩
      rw [hcoe, hmem_A' hs_mem, hlhs_iff, configRealSet_def, configRealSet_def]
      simp only [mem_iUnion, Set.mem_Ico, stretchEndpoints]
      constructor
      · rintro ⟨k, hk1, hk2⟩
        have hki : i.val ≤ k.val := by
          by_contra hlt
          have hle : a ⟨2 * k.val + 1, by omega⟩ ≤ a ⟨2 * i.val, by omega⟩ :=
            hp.1 (Fin.mk_le_mk.mpr (by omega))
          linarith [hu.1, ht_lo]
        refine ⟨k, ?_, ?_⟩
        · split_ifs with h_if
          · linarith
          · have hkeq : k = i := Fin.ext (by omega)
            subst hkeq; linarith
        · have h_if : 2 * i.val < 2 * k.val + 1 := by omega
          simp only [h_if, ↓reduceIte]; linarith
      · rintro ⟨k, hk1, hk2⟩
        have hki : i.val ≤ k.val := by
          by_contra hlt
          have h_if : ¬ (2 * i.val < 2 * k.val + 1) := by omega
          simp only [h_if, ↓reduceIte] at hk2
          have hle : a ⟨2 * k.val + 1, by omega⟩ ≤ a ⟨2 * i.val, by omega⟩ :=
            hp.1 (Fin.mk_le_mk.mpr (by omega))
          linarith [hu.1, ht_lo]
        refine ⟨k, ?_, ?_⟩
        · by_cases hkeq : k = i
          · subst hkeq; linarith [hu.1, ht_lo]
          · have h_if : 2 * i.val < 2 * k.val := by
              have := Fin.val_ne_of_ne hkeq; omega
            simp only [h_if, ↓reduceIte] at hk1; linarith
        · have h_if : 2 * i.val < 2 * k.val + 1 := by omega
          simp only [h_if, ↓reduceIte] at hk2; linarith
    · by_cases hu2 : u < L
      · have hs_mem : u + t - L ∈ Set.Ico 0 (L + δ) := ⟨by linarith [not_lt.mp hu1], by linarith⟩
        have hcoe : ((u - (L - t) : ℝ) : AddCircle (L + δ)) =
            ((u + t - L : ℝ) : AddCircle (L + δ)) := by
          congr 1; ring
        have hshiftL : ((u + t : ℝ) : AddCircle L) = ((u + t - L : ℝ) : AddCircle L) := by
          have h1 : u + t = (u + t - L) + L := by ring
          calc
            ((u + t : ℝ) : AddCircle L) = (((u + t - L) + L : ℝ) : AddCircle L) := by
              conv_lhs => rw [h1]
            _ = ((u + t - L : ℝ) : AddCircle L) + (L : AddCircle L) :=
                  AddCircle.coe_add L (u + t - L) L
            _ = ((u + t - L : ℝ) : AddCircle L) := by rw [AddCircle.coe_period, add_zero]
        have hlhs_iff : u ∈ B ∪ Set.Ico L (L + δ) ↔ u + t - L ∈ configRealSet a := by
          have hnotL : u ∉ Set.Ico L (L + δ) := fun h ↦ by linarith [h.1]
          have huL : u ∈ Set.Ico 0 L := ⟨hu.1, hu2⟩
          rw [mem_union, iff_false_intro hnotL, or_false]
          refine ⟨fun h ↦ (hmem_A ⟨by linarith [not_lt.mp hu1], by linarith⟩).mp ?_,
            fun h ↦ ⟨huL, ?_⟩⟩
          · rw [← hshiftL]; exact h.2
          · rw [hshiftL]; exact (hmem_A ⟨by linarith [not_lt.mp hu1], by linarith⟩).mpr h
        rw [hcoe, hmem_A' hs_mem, hlhs_iff, configRealSet_def, configRealSet_def]
        simp only [mem_iUnion, Set.mem_Ico, stretchEndpoints]
        constructor
        · rintro ⟨k, hk1, hk2⟩
          have hki : k.val ≤ i.val := by
            by_contra hgt
            have hle : a ⟨2 * i.val + 1, by omega⟩ ≤ a ⟨2 * k.val, by omega⟩ :=
              hp.1 (Fin.mk_le_mk.mpr (by omega))
            linarith
          refine ⟨k, ?_, ?_⟩
          · have h_if : ¬ (2 * i.val < 2 * k.val) := by omega
            simp only [h_if, ↓reduceIte]; exact hk1
          · split_ifs with h_if
            · linarith
            · exact hk2
        · rintro ⟨k, hk1, hk2⟩
          have hki : k.val ≤ i.val := by
            by_contra hgt
            have h_if : 2 * i.val < 2 * k.val := by omega
            simp only [h_if, ↓reduceIte] at hk1
            have hle : a ⟨2 * i.val + 1, by omega⟩ ≤ a ⟨2 * k.val, by omega⟩ :=
              hp.1 (Fin.mk_le_mk.mpr (by omega))
            linarith
          refine ⟨k, ?_, ?_⟩
          · have h_if : ¬ (2 * i.val < 2 * k.val) := by omega
            simp only [h_if, ↓reduceIte] at hk1; exact hk1
          · by_cases hkeq : k = i
            · subst hkeq; linarith
            · have h_if : ¬ (2 * i.val < 2 * k.val + 1) := by
                have := Fin.val_ne_of_ne hkeq; omega
              simp only [h_if, ↓reduceIte] at hk2; exact hk2
      · have hs_mem : u + t - L ∈ Set.Ico 0 (L + δ) :=
          ⟨by linarith [not_lt.mp hu2, ht0], by linarith [hu.2, htL]⟩
        have hcoe : ((u - (L - t) : ℝ) : AddCircle (L + δ)) =
            ((u + t - L : ℝ) : AddCircle (L + δ)) := by
          congr 1; ring
        rw [hcoe, hmem_A' hs_mem]
        have hlhs : u ∈ B ∪ Set.Ico L (L + δ) := Or.inr ⟨not_lt.mp hu2, hu.2⟩
        have hrhs : u + t - L ∈ configRealSet (stretchEndpoints a δ i) := by
          refine mem_iUnion.mpr ⟨i, ?_, ?_⟩
          · dsimp only [stretchEndpoints]
            have h_if : ¬ (2 * i.val < 2 * i.val) := by omega
            simp only [h_if, ↓reduceIte]; linarith [not_lt.mp hu2]
          · dsimp only [stretchEndpoints]
            have h_if : 2 * i.val < 2 * i.val + 1 := by omega
            simp only [h_if, ↓reduceIte]; linarith [hu.2]
        exact iff_of_true hlhs hrhs
  ext y
  let e := AddCircle.measurableEquivIco (L + δ) 0 y
  have he_mem : e.1 ∈ Set.Ico 0 (L + δ) := by simpa only [zero_add] using e.2
  have he_eq : ((e : ℝ) : AddCircle (L + δ)) = y :=
    (AddCircle.measurableEquivIco (L + δ) 0).symm_apply_apply y
  rw [← he_eq]
  simp only [mem_image, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  have hsub_coe : -((L - t : ℝ) : AddCircle (L + δ)) + ((e : ℝ) : AddCircle (L + δ)) =
      (((e : ℝ) - (L - t) : ℝ) : AddCircle (L + δ)) := by
    have h1 : (e : ℝ) - (L - t) = -(L - t) + (e : ℝ) := by ring
    rw [h1, AddCircle.coe_add (L + δ), AddCircle.coe_neg]
  rw [hsub_coe, ← hreal_equiv he_mem]
  constructor
  · rintro ⟨u, huB, hue⟩
    have hu_sub : B ∪ Set.Ico L (L + δ) ⊆ Set.Ico 0 (0 + (L + δ)) := by
      rw [zero_add]
      rintro v (hv | hv)
      · exact ⟨hv.1.1, lt_of_lt_of_le hv.1.2 (by linarith)⟩
      · exact ⟨by linarith [hv.1], hv.2⟩
    have heQ : (e : ℝ) ∈ Set.Ico 0 (0 + (L + δ)) := by simpa only [zero_add] using he_mem
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (hu_sub huB) heQ).mp hue ▸ huB
  · intro heB
    exact ⟨(e : ℝ), heB, rfl⟩

/-! ### Planar strip perturbation upper bound -/

private lemma planar_rotated_perturbation_bound {L δ t : ℝ} [Fact (0 < L)] [Fact (0 < L + δ)]
    (hL : 1 ≤ L) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {A : Set (AddCircle L)} (hA : MeasurableSet A)
    {A' : Set (AddCircle (L + δ))}
    (hA'_eq :
      let B : Set ℝ := {u ∈ Set.Ico 0 L | ((u + t : ℝ) : AddCircle L) ∈ A}
      ((↑) : ℝ → AddCircle (L + δ)) '' (B ∪ Set.Ico L (L + δ)) =
        ((L - t : ℝ) : AddCircle (L + δ)) +ᵥ A') :
    smallDiffMeasure A' - smallDiffMeasure A ≤
      δ * symmUnitDensity A (t : AddCircle L) + δ ^ 2 := by
  let B : Set ℝ := {u ∈ Set.Ico 0 L | ((u + t : ℝ) : AddCircle L) ∈ A}
  let Bδ : Set ℝ := B ∪ Set.Ico L (L + δ)
  have hB_meas : MeasurableSet B :=
    measurableSet_Ico.inter ((AddCircle.measurable_mk'.comp (measurable_add_const t)) hA)
  have hB_sub : B ⊆ Set.Ico 0 L := fun _ h ↦ h.1
  have hBδ_meas : MeasurableSet Bδ := hB_meas.union measurableSet_Ico
  have hBδ_sub : Bδ ⊆ Set.Ico 0 (L + δ) := by
    rintro u (hu | hu)
    · exact ⟨hu.1.1, lt_of_lt_of_le hu.1.2 (by linarith)⟩
    · exact ⟨by linarith [hu.1], hu.2⟩
  have hπB_eq : ((↑) : ℝ → AddCircle L) '' B = (-(t : AddCircle L)) +ᵥ A := by
    ext y
    let e := AddCircle.measurableEquivIco L 0 y
    have he_mem : e.1 ∈ Set.Ico 0 L := by simpa only [zero_add] using e.2
    have he_eq : ((e : ℝ) : AddCircle L) = y :=
      (AddCircle.measurableEquivIco L 0).symm_apply_apply y
    rw [← he_eq]
    simp only [B, mem_image, mem_ofPred_eq, mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add]
    constructor
    · rintro ⟨u, ⟨huQ, huA⟩, hue⟩
      have huQ' : u ∈ Set.Ico 0 (0 + L) := by simpa only [zero_add] using huQ
      have heQ' : (e : ℝ) ∈ Set.Ico 0 (0 + L) := by simpa only [zero_add] using he_mem
      have hue' : u = (e : ℝ) := (AddCircle.coe_eq_coe_iff_of_mem_Ico huQ' heQ').mp hue
      subst hue'
      rw [← AddCircle.coe_add L, add_comm]
      exact huA
    · intro hyA
      refine ⟨(e : ℝ), ⟨he_mem, ?_⟩, rfl⟩
      rw [AddCircle.coe_add L, add_comm]
      exact hyA
  have hΦA : smallDiffMeasure A =
      volume.real ((B ×ˢ B) ∩ (planarMainStrip L ∪ planarWrapStrip L)) := by
    rw [← smallDiffMeasure_vadd (-(t : AddCircle L)) A, ← hπB_eq]
    exact smallDiffMeasure_coe_image_Ico_eq hL hB_meas hB_sub
  have hΦA' : smallDiffMeasure A' =
      volume.real ((Bδ ×ˢ Bδ) ∩ (planarMainStrip (L + δ) ∪ planarWrapStrip (L + δ))) := by
    rw [← smallDiffMeasure_vadd ((L - t : ℝ) : AddCircle (L + δ)) A', ← hA'_eq]
    exact smallDiffMeasure_coe_image_Ico_eq (by linarith) hBδ_meas hBδ_sub
  let E₁ := (B ×ˢ B) ∩ planarMainStrip L
  let E₂ := (B ×ˢ B) ∩ planarWrapStrip L
  let E'₁ := (Bδ ×ˢ Bδ) ∩ planarMainStrip (L + δ)
  let E'₂ := (Bδ ×ˢ Bδ) ∩ planarWrapStrip (L + δ)
  have hE₁_meas : MeasurableSet E₁ := (hB_meas.prod hB_meas).inter (measurableSet_planarMainStrip L)
  have hE₂_meas : MeasurableSet E₂ := (hB_meas.prod hB_meas).inter (measurableSet_planarWrapStrip L)
  have hE'₁_meas : MeasurableSet E'₁ :=
    (hBδ_meas.prod hBδ_meas).inter (measurableSet_planarMainStrip (L + δ))
  have hE'₂_meas : MeasurableSet E'₂ :=
    (hBδ_meas.prod hBδ_meas).inter (measurableSet_planarWrapStrip (L + δ))
  have hbox_fin : ∀ (M : ℝ), volume (Set.Icc 0 M ×ˢ Set.Icc 0 M) ≠ ⊤ := fun M ↦ by
    change (volume.prod volume) _ ≠ ⊤
    rw [prod_prod]; exact ENNReal.mul_ne_top measure_Icc_lt_top.ne measure_Icc_lt_top.ne
  have hE₁_fin : volume E₁ ≠ ⊤ := measure_ne_top_of_subset
    (by rintro ⟨x, y⟩ hp; exact ⟨⟨hp.2.1.1.1, hp.2.1.1.2.le⟩, ⟨hp.2.1.2.1, hp.2.1.2.2.le⟩⟩)
    (hbox_fin L)
  have hE₂_fin : volume E₂ ≠ ⊤ := measure_ne_top_of_subset
    (by rintro ⟨x, y⟩ hp
        exact ⟨⟨by linarith [hp.2.1.1.1, hL], hp.2.1.1.2.le⟩,
          ⟨hp.2.1.2.1, hp.2.1.2.2.trans hL⟩⟩) (hbox_fin L)
  have hE'₁_fin : volume E'₁ ≠ ⊤ := measure_ne_top_of_subset
    (by rintro ⟨x, y⟩ hp; exact ⟨⟨hp.2.1.1.1, hp.2.1.1.2.le⟩, ⟨hp.2.1.2.1, hp.2.1.2.2.le⟩⟩)
    (hbox_fin (L + δ))
  have hE'₂_fin : volume E'₂ ≠ ⊤ := measure_ne_top_of_subset
    (by rintro ⟨x, y⟩ hp
        exact ⟨⟨by linarith [hp.2.1.1.1, hL], hp.2.1.1.2.le⟩,
          ⟨hp.2.1.2.1, by linarith [hp.2.1.2.2, hL]⟩⟩) (hbox_fin (L + δ))
  have hunion_E : (B ×ˢ B) ∩ (planarMainStrip L ∪ planarWrapStrip L) = E₁ ∪ E₂ :=
    inter_union_distrib_left _ _ _
  have hunion_E' :
      (Bδ ×ˢ Bδ) ∩ (planarMainStrip (L + δ) ∪ planarWrapStrip (L + δ)) = E'₁ ∪ E'₂ :=
    inter_union_distrib_left _ _ _
  have hdiag : volume (E₁ ∩ E₂) = 0 := by
    change (volume.prod volume) (E₁ ∩ E₂) = 0
    rw [Measure.prod_apply (hE₁_meas.inter hE₂_meas)]
    refine (lintegral_eq_zero_iff
      (measurable_measure_prodMk_left (hE₁_meas.inter hE₂_meas))).mpr
      (Filter.Eventually.of_forall fun x ↦ ?_)
    have hpt : Prod.mk x ⁻¹' (E₁ ∩ E₂) ⊆ {x} :=
      fun y ⟨⟨_, _, hyx, _⟩, _, hyxL⟩ ↦ mem_singleton_iff.mpr (by linarith [hyx, hyxL.2, hL])
    exact measure_mono_null hpt (measure_singleton x)
  have hE_union_ge : volume.real E₁ + volume.real E₂ ≤ volume.real (E₁ ∪ E₂) := by
    have hadd := measureReal_union_add_inter hE₂_meas hE₁_fin hE₂_fin
    have hdiag_real : volume.real (E₁ ∩ E₂) = 0 := by simp [measureReal_def, hdiag]
    linarith
  have hE'_union_le : volume.real (E'₁ ∪ E'₂) ≤ volume.real E'₁ + volume.real E'₂ :=
    measureReal_union_le E'₁ E'₂
  have hE₁_sub : E₁ ⊆ E'₁ := by
    rintro ⟨x, y⟩ hp
    exact ⟨⟨Or.inl hp.1.1, Or.inl hp.1.2⟩,
      ⟨⟨hp.2.1.1.1, lt_of_lt_of_le hp.2.1.1.2 (by linarith)⟩,
       ⟨hp.2.1.2.1, lt_of_lt_of_le hp.2.1.2.2 (by linarith)⟩⟩, hp.2.2⟩
  have hdiff₁ : E'₁ \ E₁ ⊆
      ((B ∩ Set.Ico (L - 1) L) ×ˢ Set.Ico L (L + δ)) ∪
        (Set.Ico L (L + δ) ×ˢ Set.Ico L (L + δ)) := by
    rintro ⟨u, v⟩ ⟨⟨⟨huBδ, hvBδ⟩, ⟨⟨hu0, huLδ⟩, ⟨hv0, hvLδ⟩⟩, huv1, huv2⟩, hnot⟩
    by_cases hvL : v < L
    · exfalso
      have huL : u < L := lt_of_le_of_lt huv1 hvL
      have huB : u ∈ B := huBδ.elim id fun hu ↦ (not_lt_of_ge hu.1 huL).elim
      have hvB : v ∈ B := hvBδ.elim id fun hv ↦ (not_lt_of_ge hv.1 hvL).elim
      exact hnot ⟨⟨huB, hvB⟩, ⟨⟨hu0, huL⟩, ⟨hv0, hvL⟩⟩, huv1, huv2⟩
    · have hv_ico : v ∈ Set.Ico L (L + δ) := ⟨not_lt.mp hvL, hvLδ⟩
      by_cases huL : u < L
      · have huB : u ∈ B := huBδ.elim id fun hu ↦ (not_lt_of_ge hu.1 huL).elim
        exact Or.inl ⟨⟨huB, ⟨by linarith [hv_ico.1, huv2], huL⟩⟩, hv_ico⟩
      · exact Or.inr ⟨⟨not_lt.mp huL, huLδ⟩, hv_ico⟩
  have hdiff₂ : E'₂ \ E₂ ⊆ Set.Ico L (L + δ) ×ˢ ((B ∩ Set.Icc 0 1) ∪ {1}) := by
    rintro ⟨u, v⟩ ⟨⟨⟨huBδ, hvBδ⟩, ⟨⟨huLδ1, huLδ⟩, hv01⟩, hvu⟩, hnot⟩
    have hv_mem : v ∈ (B ∩ Set.Icc 0 1) ∪ {1} := by
      rcases eq_or_lt_of_le hv01.2 with rfl | hv1
      · exact Or.inr (mem_singleton 1)
      · have hvL : v < L := lt_of_lt_of_le hv1 hL
        have hvB : v ∈ B := hvBδ.elim id fun hv ↦ (not_lt_of_ge hv.1 hvL).elim
        exact Or.inl ⟨hvB, hv01⟩
    by_cases huL : u < L
    · exfalso
      have huB : u ∈ B := huBδ.elim id fun hu ↦ (not_lt_of_ge hu.1 huL).elim
      have hvL : v < L := by linarith [huL, hvu]
      have hvB : v ∈ B := hvBδ.elim id fun hv ↦ (not_lt_of_ge hv.1 hvL).elim
      exact hnot ⟨⟨huB, hvB⟩, ⟨⟨by linarith [hδ0], huL⟩, hv01⟩, by linarith⟩
    · exact ⟨⟨not_lt.mp huL, huLδ⟩, hv_mem⟩
  have h_ico_vol : volume.real (Set.Ico L (L + δ)) = δ := by
    rw [Real.volume_real_Ico_of_le (by linarith)]; ring
  have h_fin_Lδ : volume (Set.Ico L (L + δ)) ≠ ⊤ := measure_Ico_lt_top.ne
  have h_fin_B1 : volume (B ∩ Set.Ico (L - 1) L) ≠ ⊤ :=
    measure_ne_top_of_subset inter_subset_right measure_Ico_lt_top.ne
  have h_fin_B2 : volume ((B ∩ Set.Icc 0 1) ∪ {1}) ≠ ⊤ :=
    measure_union_ne_top (measure_ne_top_of_subset inter_subset_right measure_Icc_lt_top.ne)
      (measure_ne_top_of_subset
        (by rintro x hx; rw [mem_singleton_iff] at hx; subst hx; exact ⟨zero_le_one, le_rfl⟩)
        measure_Icc_lt_top.ne)
  have hd₁_bound : volume.real E'₁ - volume.real E₁ ≤
      δ * volume.real (B ∩ Set.Ico (L - 1) L) + δ ^ 2 := by
    rw [← measureReal_sdiff hE₁_sub hE₁_meas]
    have hfin_rhs :
        volume (((B ∩ Set.Ico (L - 1) L) ×ˢ Set.Ico L (L + δ)) ∪
          (Set.Ico L (L + δ) ×ˢ Set.Ico L (L + δ))) ≠ ⊤ :=
      measure_union_ne_top
        (by change (volume.prod volume) _ ≠ ⊤; rw [prod_prod]
            exact ENNReal.mul_ne_top h_fin_B1 h_fin_Lδ)
        (by change (volume.prod volume) _ ≠ ⊤; rw [prod_prod]
            exact ENNReal.mul_ne_top h_fin_Lδ h_fin_Lδ)
    calc
      volume.real (E'₁ \ E₁)
          ≤ volume.real (((B ∩ Set.Ico (L - 1) L) ×ˢ Set.Ico L (L + δ)) ∪
              (Set.Ico L (L + δ) ×ˢ Set.Ico L (L + δ))) :=
            measureReal_mono (h₂ := hfin_rhs) hdiff₁
      _ ≤ volume.real ((B ∩ Set.Ico (L - 1) L) ×ˢ Set.Ico L (L + δ)) +
            volume.real (Set.Ico L (L + δ) ×ˢ Set.Ico L (L + δ)) :=
            measureReal_union_le _ _
      _ = δ * volume.real (B ∩ Set.Ico (L - 1) L) + δ ^ 2 := by
            change (volume.prod volume).real _ + (volume.prod volume).real _ = _
            rw [measureReal_prod_prod, measureReal_prod_prod, h_ico_vol]
            ring
  have hd₂_bound : volume.real E'₂ - volume.real E₂ ≤
      δ * volume.real (B ∩ Set.Icc 0 1) := by
    have hm1 := measureReal_inter_add_sdiff hE₂_meas hE'₂_fin
    have hm2 := measureReal_inter_add_sdiff hE'₂_meas hE₂_fin
    rw [inter_comm E₂ E'₂] at hm2
    have hsub_le : volume.real E'₂ - volume.real E₂ ≤ volume.real (E'₂ \ E₂) := by
      have hnn : 0 ≤ volume.real (E₂ \ E'₂) := measureReal_nonneg
      linarith
    have hB2_vol : volume.real ((B ∩ Set.Icc 0 1) ∪ {1}) ≤ volume.real (B ∩ Set.Icc 0 1) := by
      calc
        volume.real ((B ∩ Set.Icc 0 1) ∪ {1})
            ≤ volume.real (B ∩ Set.Icc 0 1) + volume.real ({1} : Set ℝ) :=
              measureReal_union_le _ _
        _ = volume.real (B ∩ Set.Icc 0 1) := by simp [measureReal_def]
    have hfin_rhs : volume (Set.Ico L (L + δ) ×ˢ ((B ∩ Set.Icc 0 1) ∪ {1})) ≠ ⊤ := by
      change (volume.prod volume) _ ≠ ⊤
      rw [prod_prod]; exact ENNReal.mul_ne_top h_fin_Lδ h_fin_B2
    calc
      volume.real E'₂ - volume.real E₂
          ≤ volume.real (E'₂ \ E₂) := hsub_le
      _ ≤ volume.real (Set.Ico L (L + δ) ×ˢ ((B ∩ Set.Icc 0 1) ∪ {1})) :=
            measureReal_mono (h₂ := hfin_rhs) hdiff₂
      _ = δ * volume.real ((B ∩ Set.Icc 0 1) ∪ {1}) := by
            change (volume.prod volume).real _ = _
            rw [measureReal_prod_prod, h_ico_vol]
      _ ≤ δ * volume.real (B ∩ Set.Icc 0 1) :=
            mul_le_mul_of_nonneg_left hB2_vol hδ0.le
  have hf1 : volume.real (B ∩ Set.Ico (L - 1) L) =
      forwardUnitDensity A ((t : AddCircle L) - ((1 : ℝ) : AddCircle L)) := by
    have ht1 : ((t - 1 : ℝ) : AddCircle L) = (t : AddCircle L) - ((1 : ℝ) : AddCircle L) :=
      AddCircle.coe_sub L t 1
    rw [← ht1, forwardUnitDensity_coe_eq hL hA (t - 1)]
    have hset : B ∩ Set.Ico (L - 1) L =
        (fun u : ℝ ↦ u + (t - L)) ⁻¹'
          (Set.Ico (t - 1) t ∩ ((↑) : ℝ → AddCircle L) ⁻¹' A) := by
      ext u
      simp only [B, mem_inter_iff, mem_ofPred_eq, mem_Ico, mem_preimage]
      have hcoe : ((u + (t - L) : ℝ) : AddCircle L) = ((u + t : ℝ) : AddCircle L) := by
        have h1 : u + (t - L) = (u + t) - L := by ring
        rw [h1, AddCircle.coe_sub L, AddCircle.coe_period, sub_zero]
      rw [hcoe]
      exact ⟨fun ⟨⟨_, huA⟩, h1, h2⟩ ↦ ⟨⟨by linarith, by linarith⟩, huA⟩,
        fun ⟨⟨h1, h2⟩, huA⟩ ↦ ⟨⟨⟨by linarith [hL], by linarith⟩, huA⟩, ⟨by linarith, by linarith⟩⟩⟩
    have hmp : MeasurePreserving (fun u : ℝ ↦ u + (t - L)) volume volume :=
      measurePreserving_add_right volume (t - L)
    rw [hset, measureReal_def,
      hmp.measure_preimage
        (measurableSet_Ico.inter (hA.preimage AddCircle.measurable_mk')).nullMeasurableSet,
      ← measureReal_def]
    have hIco_eq : Set.Ico (t - 1) t =ᵐ[volume] Set.Icc (t - 1) (t - 1 + 1) := by
      have hsub : t - 1 + 1 = t := by ring
      rw [hsub]; exact Ico_ae_eq_Icc
    exact measureReal_congr (Filter.EventuallyEqSet.inter hIco_eq .rfl)
  have hf2 : volume.real (B ∩ Set.Icc 0 1) = forwardUnitDensity A (t : AddCircle L) := by
    rw [forwardUnitDensity_coe_eq hL hA t,
      ← measureReal_congr (Filter.EventuallyEqSet.inter Ico_ae_eq_Icc .rfl),
      ← measureReal_congr (Filter.EventuallyEqSet.inter .rfl Ico_ae_eq_Icc)]
    have hset : B ∩ Set.Ico 0 1 =
        (fun u : ℝ ↦ u + t) ⁻¹'
          (Set.Ico t (t + 1) ∩ ((↑) : ℝ → AddCircle L) ⁻¹' A) := by
      ext u
      simp only [B, mem_inter_iff, mem_ofPred_eq, mem_Ico, mem_preimage]
      exact ⟨fun ⟨⟨_, huA⟩, h1, h2⟩ ↦ ⟨⟨by linarith, by linarith⟩, huA⟩,
        fun ⟨⟨h1, h2⟩, huA⟩ ↦ ⟨⟨⟨by linarith, by linarith [hL]⟩, huA⟩, ⟨by linarith, by linarith⟩⟩⟩
    have hmp : MeasurePreserving (fun u : ℝ ↦ u + t) volume volume :=
      measurePreserving_add_right volume t
    rw [hset, measureReal_def,
      hmp.measure_preimage
        (measurableSet_Ico.inter (hA.preimage AddCircle.measurable_mk')).nullMeasurableSet,
      ← measureReal_def]
  rw [hΦA, hΦA', hunion_E, hunion_E', symmUnitDensity_def]
  nlinarith [hE_union_ge, hE'_union_le, hd₁_bound, hd₂_bound, hf1, hf2]

/-! ### Claim 3.4: Interior density lower bound -/

/-- Claim 3.4 (`\label{claim:2}`): if $p_\star = (a, L) \in \mathrm{ConfigDomain}\ n$ satisfies
$L \le 12n$ and minimizes $\eta(A^{p'})$ over $\mathrm{ConfigDomain}\ n$, then for every
$x \in A^{p_\star}$,
$$g_{A^{p_\star}}(x) \ge \frac{\xi}{W(\xi)}, \qquad \xi = \frac{\lambda(A^{p_\star})}{L}.$$ -/
theorem claim2_symmUnitDensity_mem {n : ℕ} {L : ℝ} [Fact (0 < L)]
    {a : Fin (2 * n) → ℝ} (hp : (a, L) ∈ ConfigDomain n) (hL_upper : L ≤ 12 * (n : ℝ))
    (hmin : ∀ (a' : Fin (2 * n) → ℝ) (L' : ℝ),
      (a', L') ∈ ConfigDomain n → ∀ [Fact (0 < L')],
      smallDiffExcess L (configCircleSet L a) ≤ smallDiffExcess L' (configCircleSet L' a'))
    {x : AddCircle L} (hx : x ∈ configCircleSet L a) :
    volume.real (configCircleSet L a) / L /
      smallDiffWeight (volume.real (configCircleSet L a) / L) ≤
      symmUnitDensity (configCircleSet L a) x := by
  let A := configCircleSet L a
  have hA_meas : MeasurableSet A := by
    dsimp only [A]
    rw [configCircleSet_eq_iUnion]
    exact MeasurableSet.iUnion fun k ↦ (isCircleInterval_configCircleInterval L a k).measurableSet
  obtain ⟨t, ht_mem, rfl⟩ := hx
  obtain ⟨i, ht_lo, ht_hi⟩ := mem_iUnion.mp ht_mem
  have hL : 1 ≤ L := hp.2.2.2.1
  let ξ := volume.real A / L
  let target := ξ / smallDiffWeight ξ
  let g := symmUnitDensity A (t : AddCircle L)
  by_contra hlt
  push Not at hlt
  let ε := target - g
  have hε : 0 < ε := sub_pos.mpr hlt
  let δ := min (1 / 2 : ℝ) (ε / 8)
  have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδ_eps : δ ≤ ε / 8 := min_le_right _ _
  have hLδ_pos : 0 < L + δ := by linarith
  have : Fact (0 < L + δ) := ⟨hLδ_pos⟩
  let a' := stretchEndpoints a δ i
  have ha'_dom : (a', L + δ) ∈ ConfigDomain n :=
    stretchEndpoints_in_configDomain hp hL_upper hδ0.le hδ1.le i
  let A' := configCircleSet (L + δ) a'
  have hvol_A : volume.real A ≤ L := by
    rw [measureReal_def]
    calc
      (volume A).toReal ≤ (volume (Set.univ : Set (AddCircle L))).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ A))
      _ = L := by
        have hpos : 0 < L := Fact.out
        rw [AddCircle.measure_univ, ENNReal.toReal_ofReal hpos.le]
  have hvol_A' : volume.real A' = volume.real A + δ :=
    volume_real_configCircleSet_stretch hp hL_upper hδ0.le hδ1.le i
  have hlin : target * δ - 3 * δ ^ 2 ≤ smallDiffMeasure A' - smallDiffMeasure A :=
    perimeter_linear_bound_of_excess_le hL hδ0.le measureReal_nonneg hvol_A hvol_A'
      (hmin a' (L + δ) ha'_dom)
  have hrot := rotated_stretch_eq hp hL_upper hδ0.le hδ1.le i ht_lo ht_hi
  have hpert := planar_rotated_perturbation_bound hL hδ0 hδ1 hA_meas hrot
  have hquad : 4 * δ ^ 2 < δ * ε := by
    have h1 : 8 * δ ≤ ε := by linarith
    nlinarith [sq_pos_of_pos hδ0]
  dsimp only [ε, target, g, ξ] at hlin hpert hquad
  rw [mul_sub] at hquad
  linarith

end Papers.arxiv_2410_23868
